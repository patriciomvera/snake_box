import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2261234 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 131951865233436) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005338443943) (lf 14832771277) (lf 112434528969722038816768052)) (node (node (lf 25839664226311) (lf 123157516910646) (lf 25839664226311) (lf 25839664226311)) (lf 792729753094504590) (lf 14295916691) (lf 3440927)) (node (node (lf 15944596496403) (lf 16643981413) (lf 15944596496403) (lf 15944596496403)) (lf 1396146674501828646) (lf 68725987057693) (lf 3211601)) (node (lf 10478164998020038606868) (lf 1646787) (lf 66528037642281) (lf 3441021))) (node (node (node (lf 2617434119) (lf 10604068894) (lf 2617434119) (lf 2617434119)) (lf 11879653543) (lf 12322848423038629232654) (lf 136905573990584)) (node (node (lf 113809185431687) (lf 868410) (lf 113809185431687) (lf 113809185431687)) (lf 11879702701) (lf 16443416725) (lf 3359023)) (node (node (lf 30238650327059) (lf 16643981426) (lf 30238650327059) (lf 30238650327059)) (lf 66524279136281) (lf 53332690018385) (lf 3539297)) (node (lf 10671546511) (lf 127007486189767) (lf 59930565173323) (lf 10939924496))) (node (node (node (lf 1006739467) (lf 15033720928) (lf 1006739467) (lf 1006739467)) (lf 90068884478223274941366282) (lf 62127843434513) (lf 8658067553)) (node (node (lf 7600842271574514024582) (lf 16107724912) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 32439284441139) (lf 53332287234073) (lf 3506487)) (node (lf 1253401) (lf 33539064422427) (lf 106994141352965631956762658) (lf 3539307)) (node (lf 1843353) (lf 99135754527527676485877768) (lf 132507057627309) (lf 86871619387416))) (node (node (node (lf 13624500363) (lf 11677491246) (lf 13624500363) (lf 13624500363)) (lf 12685025453) (lf 123709085573265) (lf 3482023)) (node (node (lf 1812111379) (lf 15033213024) (lf 1812111379) (lf 1812111379)) (lf 7852171315) (lf 136904298930377) (lf 3293509)) (node (lf 32437539397643) (lf 12684992669) (lf 1612345848116068390) (lf 3539315)) (node (lf 1876137) (lf 13893214411) (lf 132506990543024) (lf 136349643374616)))) (node (node (node (node (lf 1597575) (lf 10603487262) (lf 1597575) (lf 1597575)) (lf 127005875364007) (lf 14832738445) (lf 134705476960436)) (node (node (lf 43433863553039) (lf 12214681654) (lf 43433863553039) (lf 43433863553039)) (lf 96768768655502) (lf 7852433491) (lf 3178789)) (node (node (lf 86321931657363) (lf 15435907174) (lf 86321931657363) (lf 86321931657363)) (lf 101717107957911) (lf 15101305045) (lf 3211609)) (node (lf 14832345229) (lf 1745097) (lf 136905372803303) (lf 3359103))) (node (node (node (lf 10134610055) (lf 10604216350) (lf 10134610055) (lf 10134610055)) (lf 12416589993) (lf 113813078204559) (lf 68727329366109)) (node (node (lf 96217938911371) (lf 1015866) (lf 96217938911371) (lf 96217938911371)) (lf 11879702673) (lf 14564253847) (lf 3506479)) (node (lf 10268893331) (lf 12416639157) (lf 12987084341976450695256) (lf 3359079)) (node (lf 1302685) (lf 13893165191) (lf 1630362445917470762) (lf 9664225296))) (node (node (node (lf 2885902347) (lf 868387) (lf 2885902347) (lf 2885902347)) (lf 94569476931722) (lf 62128917192777) (lf 14167680481138641338464)) (node (node (lf 10035244958226898321416) (lf 16644595832) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 32439284424723) (lf 12691900403601361141784) (lf 3391803)) (node (lf 10330573011789929414664) (lf 1414163272302936090) (lf 827491) (lf 3285391)) (node (lf 352291) (lf 13490512009) (lf 62129722695761) (lf 100065759117336))) (node (node (node (lf 24740957921293) (lf 11677769774) (lf 24740957921293) (lf 24740957921293)) (lf 15906349229) (lf 132505178579089) (lf 3244303)) (node (node (lf 5570256915) (lf 131956428636256) (lf 5570256915) (lf 5570256915)) (lf 12416622771) (lf 1810643) (lf 3424585)) (node (lf 87421711769747) (lf 1515697) (lf 127558852821190) (lf 3252619)) (node (lf 1026919682631073954) (lf 927853687049044106) (lf 1666395641519816786) (lf 10940022812)))) (node (node (node (node (lf 1335443) (lf 10603675678) (lf 1335443) (lf 1335443)) (lf 8486285992611741450374) (lf 44535523139655) (lf 13872528070710125199416)) (node (node (lf 25840603750407) (lf 12214829110) (lf 25840603750407) (lf 25840603750407)) (lf 62125695688749) (lf 7852433429) (lf 3326245)) (node (node (lf 810733705035423890) (lf 15436054630) (lf 810733705035423890) (lf 810733705035423890)) (lf 101167352135830) (lf 14832738461) (lf 3318163)) (node (lf 1288046537603203086) (lf 1876181) (lf 136904835915945) (lf 3473791))) (node (node (node (lf 13355901063) (lf 12215148598) (lf 13355901063) (lf 13355901063)) (lf 32438747504683) (lf 114363102445710) (lf 14020102025498824900700)) (node (node (lf 113810124955783) (lf 15033983072) (lf 113810124955783) (lf 113810124955783)) (lf 16174686381) (lf 14497235094) (lf 3244337)) (node (lf 100615985488019) (lf 16711622839) (lf 123709890961617) (lf 3506535)) (node (lf 1843359) (lf 1646665) (lf 68727060930667) (lf 9664503824))) (node (node (node (lf 10403029131) (lf 933923) (lf 10403029131) (lf 10403029131)) (lf 4094009387) (lf 101553901350691461298487368) (lf 3219847)) (node (node (lf 9731956877) (lf 13825253454) (lf 9731956877) (lf 9731956877)) (lf 92487031301390908245950482) (lf 15101272265) (lf 3522875)) (node (lf 14563877015) (lf 68723570860085) (lf 1876195) (lf 3457393)) (node (lf 1400995) (lf 15638143177) (lf 13577380161132188794928) (lf 113259898847256))) (node (node (node (lf 112710479126669) (lf 131953073193006) (lf 112710479126669) (lf 112710479126669)) (lf 26941189349415) (lf 8855446076609906966728) (lf 3211543)) (node (node (lf 10403111059) (lf 15435874405) (lf 10403111059) (lf 10403111059)) (lf 12685090997) (lf 14161633435) (lf 3293515)) (node (lf 10537361547) (lf 614467) (lf 127008761233574) (lf 3449251)) (node (lf 56628540153895) (lf 7315497035) (lf 2007157) (lf 10469531676)))) (node (node (node (node (lf 2617319431) (lf 123155906297886) (lf 2617319431) (lf 2617319431)) (lf 7046766631) (lf 12322848423588720623686) (lf 136905641238713)) (node (node (lf 87420906365067) (lf 15033172026) (lf 87420906365067) (lf 87420906365067)) (lf 62125695672337) (lf 14295916693) (lf 3162411)) (node (node (lf 30238247673875) (lf 1015914) (lf 30238247673875) (lf 30238247673875)) (lf 31339772813337) (lf 6375989279) (lf 3440993)) (node (lf 1288081172555022350) (lf 56630151012359) (lf 136904835670185) (lf 83572547584016))) (node (node (node (lf 40133852274697) (lf 1597603) (lf 40133852274697) (lf 40133852274697)) (lf 58827831894059) (lf 53331750412361) (lf 1056863)) (node (node (lf 7600770206283894702214) (lf 15436636262) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 132503030800529) (lf 66526963769429) (lf 3359031)) (node (lf 10671546503) (lf 16711622825) (lf 123709823844560) (lf 3359083)) (node (lf 15100780689) (lf 5973352521) (lf 68726792478765) (lf 9664610320))) (node (node (node (lf 11476787339) (lf 1015843) (lf 11476787339) (lf 11476787339)) (lf 11879686315) (lf 123709085573321) (lf 3326211)) (node (node (lf 14027202705) (lf 131955220676686) (lf 14027202705) (lf 14027202705)) (lf 98968060313746) (lf 14564270233) (lf 3178821)) (node (lf 17044376608787) (lf 68723570810909) (lf 1892455) (lf 3359091)) (node (lf 1417379) (lf 58829174317131) (lf 132507057660081) (lf 126454038577176))) (node (node (node (lf 1171471) (lf 12214288438) (lf 1171471) (lf 1171471)) (lf 1360112928808026126) (lf 1728595) (lf 3490077)) (node (node (lf 14161240211) (lf 16107044965) (lf 14161240211) (lf 14161240211)) (lf 16443154581) (lf 68725987057749) (lf 3457359)) (node (lf 1286173) (lf 1663171) (lf 62129454243881) (lf 3219847)) (node (lf 56628540137479) (lf 14027432139) (lf 68727329415253) (lf 10469810204))))) (node (node (node (node (node (lf 1138823) (lf 10469916700) (lf 1138823) (lf 1138823)) (lf 100616656707719) (lf 15906513101) (lf 112434676557187076642734132)) (node (node (lf 43431850270727) (lf 12214640694) (lf 43431850270727) (lf 43431850270727)) (lf 96768768688294) (lf 1728659) (lf 3473695)) (node (node (lf 29139004497941) (lf 16644874360) (lf 29139004497941) (lf 29139004497941)) (lf 1396146674501828630) (lf 68725718556701) (lf 3162451)) (node (lf 10478164998020038606860) (lf 1679555) (lf 108807456308923179341512744) (lf 3473789))) (node (node (node (lf 9597689991) (lf 131951999451166) (lf 9597689991) (lf 9597689991)) (lf 12416524455) (lf 114912858300615) (lf 1121530463204868280)) (node (node (lf 96217938927759) (lf 16107044922) (lf 96217938927759) (lf 96217938927759)) (lf 132503030849709) (lf 9003002018649834406036) (lf 3408175)) (node (node (lf 30238650327047) (lf 1015922) (lf 30238650327047) (lf 30238650327047)) (lf 66524279119897) (lf 53332555800657) (lf 3162467)) (node (lf 87421510402190) (lf 15503794375) (lf 59930565173291) (lf 95667175669776))) (node (node (node (lf 1812062219) (lf 1876003) (lf 1812062219) (lf 1812062219)) (lf 90068884532266470469812234) (lf 62128917192781) (lf 8658034801)) (node (node (lf 1187857) (lf 933955) (lf 1187857) (lf 1187857)) (lf 63225610018867) (lf 66526963769369) (lf 3522871)) (node (lf 31337759301641) (lf 32439015923739) (lf 1035953273856082082) (lf 3178861)) (node (lf 1843345) (lf 14027399367) (lf 131957302001836) (lf 10200834072))) (node (node (node (lf 7453250302387237781643) (lf 13087653934) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879686285) (lf 132505178595473) (lf 3514795)) (node (node (lf 1812127763) (lf 15369764960) (lf 1812127763) (lf 1812127763)) (lf 4094107701) (lf 136903761928345) (lf 3342661)) (node (lf 32437673615379) (lf 103915929829532) (lf 1612345298024710182) (lf 3178869)) (node (lf 1482925) (lf 113813212455051) (lf 132506722107568) (lf 10201563160)))) (node (node (node (node (lf 1204363) (lf 10940039198) (lf 1204363) (lf 1204363)) (lf 127005338427527) (lf 15906480269) (lf 2039929)) (node (node (lf 25840603750411) (lf 131953610063926) (lf 25840603750411) (lf 25840603750411)) (lf 96218677297294) (lf 6241853525) (lf 3227941)) (node (node (lf 99516339626131) (lf 131956831289446) (lf 99516339626131) (lf 99516339626131)) (lf 101717107859607) (lf 15101305037) (lf 3277145)) (node (lf 8117414155484147122316) (lf 1876169) (lf 132506789404873) (lf 3383707))) (node (node (node (lf 11208351879) (lf 11677319203) (lf 11208351879) (lf 11208351879)) (lf 15637815465) (lf 114363102478534) (lf 68727329366077)) (node (node (lf 113810124955787) (lf 13825065027) (lf 113810124955787) (lf 113810124955787)) (lf 16174686383) (lf 14161600663) (lf 3522863)) (node (lf 10671562903) (lf 136901614297269) (lf 12987084341976450695248) (lf 3408231)) (node (lf 1302681) (lf 127007486173319) (lf 1630362445917274154) (lf 13087408144))) (node (node (node (lf 5033385995) (lf 1335402) (lf 5033385995) (lf 5033385995)) (lf 95668988559498) (lf 53331750363153) (lf 3162371)) (node (node (lf 10035389073414974177288) (lf 1015875) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 63225878470707) (lf 15101272277) (lf 3440955)) (node (lf 10330573028832560988180) (lf 1414162721943142426) (lf 860261) (lf 3375473)) (node (lf 417827) (lf 14564335817) (lf 62129722695729) (lf 10201022488))) (node (node (node (lf 95117487743115) (lf 15369355310) (lf 95117487743115) (lf 95117487743115)) (lf 15906218125) (lf 132506252353737) (lf 3457297)) (node (node (lf 5570453523) (lf 15033319520) (lf 5570453523) (lf 5570453523)) (lf 12685058227) (lf 1810635) (lf 3162443)) (node (lf 87421711769739) (lf 12617973936) (lf 127558852821158) (lf 3375481)) (node (lf 1368103) (lf 1679437) (lf 1666395641519816754) (lf 95667980976156)))) (node (node (node (node (lf 1597587) (lf 10603749406) (lf 1597587) (lf 1597587)) (lf 8486322021408760414342) (lf 44535523106831) (lf 13872528070710125068344)) (node (node (lf 43432789794823) (lf 548922) (lf 43432789794823) (lf 43432789794823)) (lf 26941189333009) (lf 14564368595) (lf 3211559)) (node (node (lf 954862087519248530) (lf 16107044970) (lf 954862087519248530) (lf 954862087519248530)) (lf 101167352037526) (lf 1008927826794610844) (lf 3342687)) (node (lf 10551960965571011592206) (lf 1026937276964864194) (lf 136905372803273) (lf 3506559))) (node (node (node (lf 13356032135) (lf 475171) (lf 13356032135) (lf 13356032135)) (lf 58827026571307) (lf 113813011087502) (lf 14020102025498824900668)) (node (node (lf 113811198697607) (lf 1876035) (lf 113811198697607) (lf 113811198697607)) (lf 132503030833297) (lf 14497136790) (lf 3309875)) (node (lf 10671546515) (lf 136901614297241) (lf 15101305049) (lf 3539303)) (node (lf 10537345169) (lf 5436416071) (lf 62129722712141) (lf 126453501706256))) (node (node (node (lf 11476770955) (lf 1335410) (lf 11476770955) (lf 11476770955)) (lf 7315234859) (lf 123709085573325) (lf 3227907)) (node (node (lf 114908697059465) (lf 15369617486) (lf 114908697059465) (lf 114908697059465)) (lf 92487031319405306755432466) (lf 16711950553) (lf 3244349)) (node (lf 14564139161) (lf 33539064438813) (lf 1908965) (lf 3482023)) (node (lf 1466531) (lf 14564270217) (lf 13577380161131920359472) (lf 123155503644696))) (node (node (node (lf 774704907479523466) (lf 11677876270) (lf 774704907479523466) (lf 774704907479523466)) (lf 1360113478899417126) (lf 8265082710607389065360) (lf 3424537)) (node (node (lf 12013723795) (lf 15436914790) (lf 12013723795) (lf 12013723795)) (lf 12416622741) (lf 1728667) (lf 3342667)) (node (lf 10671579283) (lf 680003) (lf 1908841) (lf 3473785)) (node (lf 30239724199943) (lf 6241787981) (lf 68727597867123) (lf 13087506460)))) (node (node (node (node (lf 1543626759) (lf 10604027934) (lf 1543626759) (lf 1543626759)) (lf 3825606697) (lf 12322785372643846045710) (lf 136904835801273)) (node (node (lf 96216999387275) (lf 827450) (lf 96216999387275) (lf 96216999387275)) (lf 62125695639569) (lf 14832836821) (lf 3244331)) (node (node (lf 17044108140551) (lf 16107061360) (lf 17044108140551) (lf 17044108140551)) (lf 66524279136309) (lf 1576312652513787934) (lf 3473761)) (node (lf 10551960965571011592206) (lf 12027628456416746422278) (lf 8855486620552901755048) (lf 85771570872336))) (node (node (node (lf 900812294115631238) (lf 13825064995) (lf 900812294115631238) (lf 900812294115631238)) (lf 58827026554891) (lf 44535523123217) (lf 25636634718)) (node (node (lf 7600842263877932630150) (lf 868419) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 16174686353) (lf 53332287332377) (lf 3408183)) (node (lf 12282224791) (lf 16711622809) (lf 1859683) (lf 3391851)) (node (lf 1843357) (lf 7047094345) (lf 68727060930637) (lf 136349106503696))) (node (node (node (lf 13624270987) (lf 1335420) (lf 13624270987) (lf 13624270987)) (lf 12684992683) (lf 132505178595529) (lf 3350935)) (node (node (lf 7674638247921714299016) (lf 13825359950) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1482805) (lf 16711884953) (lf 3195205)) (node (lf 17044376608779) (lf 68723570745373) (lf 57731273482311) (lf 3391859)) (node (lf 1482915) (lf 58829174300683) (lf 132506789224625) (lf 10201415704))) (node (node (node (lf 17043571204107) (lf 12214362166) (lf 17043571204107) (lf 17043571204107)) (lf 97318524510375) (lf 63227623530515) (lf 3522845)) (node (node (lf 14161436819) (lf 16108003440) (lf 14161436819) (lf 14161436819)) (lf 9002857885867424759956) (lf 53332555767837) (lf 3490127)) (node (lf 51129237069837) (lf 1728707) (lf 66527500755017) (lf 3375485)) (node (lf 88859811084653856798556166) (lf 14832738507) (lf 68727329415221) (lf 15369207836))))) (node (node (node (node (node (lf 1204359) (lf 136349911810076) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 14027432077) (lf 136905641074869)) (node (node (lf 25840603766799) (lf 15369420854) (lf 25840603766799) (lf 25840603766799)) (lf 792729753094504590) (lf 1744981) (lf 3490079)) (node (node (lf 46731190542357) (lf 1015909) (lf 46731190542357) (lf 46731190542357)) (lf 1396146674501730326) (lf 68725718491165) (lf 3277139)) (node (lf 10537361549) (lf 1745091) (lf 108807751456828358694338600) (lf 3506557))) (node (node (node (lf 11208302727) (lf 10604134430) (lf 11208302727) (lf 11208302727)) (lf 11342766217) (lf 114912858300559) (lf 136904768684216)) (node (node (lf 113810124972175) (lf 933946) (lf 113810124972175) (lf 113810124972175)) (lf 11879702697) (lf 14564352199) (lf 3440943)) (node (node (lf 10256632912558071889926) (lf 16644014200) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 66524279021593) (lf 106390194929471084095537232) (lf 3309923)) (node (lf 10671595673) (lf 13490512007) (lf 58830516477995) (lf 100065222246416))) (node (node (node (lf 2885804043) (lf 1876131) (lf 2885804043) (lf 2885804043)) (lf 96218878664843) (lf 53331750395921) (lf 8658034785)) (node (node (lf 44533509398543) (lf 1597554) (lf 44533509398543) (lf 44533509398543)) (lf 63225878454323) (lf 66526426767385) (lf 3309881)) (node (lf 48929945346057) (lf 1414163272303001642) (lf 125359560868002) (lf 3244397)) (node (lf 1008893188419813520) (lf 14564270279) (lf 130307430383788) (lf 10939990040))) (node (node (node (lf 1155085) (lf 113261375242286) (lf 1155085) (lf 1155085)) (lf 15906250925) (lf 132506252353741) (lf 3547567)) (node (node (lf 5570224147) (lf 126458870415456) (lf 5570224147) (lf 5570224147)) (lf 7852204085) (lf 9150593986187708924056) (lf 3211591)) (node (lf 32437673615371) (lf 1548473) (lf 128108608413863) (lf 3277173)) (node (lf 1876141) (lf 13758980235) (lf 1085497268139327664) (lf 86871887822876)))) (node (node (node (node (lf 1335435) (lf 95668115193886) (lf 1335435) (lf 1335435)) (lf 127005875298439) (lf 8707854109071898132620) (lf 66528306077785)) (node (node (lf 43432789794827) (lf 12214747190) (lf 43432789794827) (lf 43432789794827)) (lf 1450033) (lf 7852499029) (lf 3260709)) (node (node (lf 117108525670547) (lf 15435972710) (lf 117108525670547) (lf 117108525670547)) (lf 100617327796375) (lf 15101304989) (lf 3244381)) (node (lf 1302559) (lf 1745101) (lf 132506789404841) (lf 3408255))) (node (node (node (lf 13355835527) (lf 11678277678) (lf 13355835527) (lf 13355835527)) (lf 15637881001) (lf 936862535504150670) (lf 68727329235005)) (node (node (lf 113811198697611) (lf 13826023502) (lf 113811198697611) (lf 113811198697611)) (lf 132503030849681) (lf 14497235142) (lf 3178801)) (node (lf 10268893319) (lf 12416639145) (lf 12987084341976450662480) (lf 3424615)) (node (lf 1302673) (lf 15503777927) (lf 1630361895557480490) (lf 113259361976336))) (node (node (node (lf 5033517067) (lf 16107044899) (lf 5033517067) (lf 5033517067)) (lf 1417261) (lf 62127843385361) (lf 3187075)) (node (node (lf 10035389090457605750796) (lf 1597564) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 63225610002451) (lf 16711885013) (lf 3473723)) (node (lf 10330573028832560988168) (lf 1548349) (lf 893029) (lf 3408241)) (node (lf 811043) (lf 15638077641) (lf 13577380161132188991568) (lf 10201096216))) (node (node (node (lf 112709673787531) (lf 126455514972206) (lf 112709673787531) (lf 112709673787531)) (lf 8707709976289488486540) (lf 132505178546321) (lf 3490065)) (node (node (lf 10134659219) (lf 136354475212896) (lf 10134659219) (lf 10134659219)) (lf 12148170901) (lf 1810587) (lf 3195211)) (node (lf 10671595675) (lf 1597507) (lf 1044962122311188646) (lf 3408249)) (node (lf 30239724216359) (lf 5436448843) (lf 1666395641519685682) (lf 100066027552796)))) (node (node (node (node (lf 873787397950750854) (lf 13087522846) (lf 873787397950750854) (lf 873787397950750854)) (lf 8486322024707295297670) (lf 52232104534087) (lf 13872528070709319761976)) (node (node (lf 43433863667727) (lf 1597498) (lf 43433863667727) (lf 43433863667727)) (lf 62125695688745) (lf 14832804051) (lf 3309863)) (node (node (lf 1237015) (lf 933994) (lf 1237015) (lf 1237015)) (lf 100617260679318) (lf 6510338127) (lf 3375457)) (node (lf 1288081172555055126) (lf 1630279) (lf 136905372803241) (lf 3539327))) (node (node (node (lf 13745036271623) (lf 1335354) (lf 13745036271623) (lf 13745036271623)) (lf 58827831877675) (lf 1712209) (lf 14020102025498824769596)) (node (node (lf 113811198828687) (lf 1876163) (lf 113811198828687) (lf 113811198828687)) (lf 11879653521) (lf 14094483606) (lf 3326259)) (node (lf 12282159251) (lf 12416622745) (lf 15101305041) (lf 3211625)) (node (lf 1286297) (lf 5973286983) (lf 62129722712109) (lf 9664544784))) (node (node (node (lf 13624254603) (lf 16643981347) (lf 13624254603) (lf 13624254603)) (lf 4094042157) (lf 132505178595533) (lf 3260675)) (node (node (lf 11879456911) (lf 126457662455886) (lf 11879456911) (lf 11879456911)) (lf 100617462112403) (lf 15101272217) (lf 3350935)) (node (lf 7969822186296669536392) (lf 68723570860077) (lf 1941733) (lf 3506545)) (node (lf 1859747) (lf 15638012041) (lf 132507057856721) (lf 10201374744))) (node (node (node (lf 918820095555379338) (lf 136351119769646) (lf 918820095555379338) (lf 918820095555379338)) (lf 1360113478899417102) (lf 8855378520966094717072) (lf 3244315)) (node (node (lf 14161207443) (lf 868453) (lf 14161207443) (lf 14161207443)) (lf 16443187381) (lf 120960373571738) (lf 3359055)) (node (lf 10671579275) (lf 811075) (lf 66528037642343) (lf 3539321)) (node (lf 56628540203047) (lf 5436448781) (lf 66528306159701) (lf 113260167282716)))) (node (node (node (node (lf 2617368583) (lf 15369224222) (lf 2617368583) (lf 2617368583)) (lf 7046832169) (lf 12322848423588720623630) (lf 136905574121688)) (node (node (lf 113809185431691) (lf 1876026) (lf 113809185431691) (lf 113809185431691)) (lf 11215841098488869093392) (lf 16443449557) (lf 3309867)) (node (node (lf 30238650343447) (lf 136355548954736) (lf 30238650343447) (lf 30238650343447)) (lf 31339772715033) (lf 1843297) (lf 3490145)) (node (lf 10671579287) (lf 12027736542807803314182) (lf 9150634525732254580904) (lf 86871082516496))) (node (node (node (lf 900812294652502150) (lf 13825761358) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827831861259) (lf 62128917192783) (lf 8658067577)) (node (node (lf 7600842271574581174410) (lf 1597546) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 8855234388183685070992) (lf 66526426865689) (lf 3424567)) (node (lf 12282159239) (lf 9150418326558640242840) (lf 63229100089443) (lf 3441003)) (node (lf 1253521) (lf 5436416009) (lf 68727060930605) (lf 9664692240))) (node (node (node (lf 11476885643) (lf 100067235512366) (lf 11476885643) (lf 11476885643)) (lf 11611234445) (lf 114912858284177) (lf 3416479)) (node (node (lf 1204243) (lf 136353267253326) (lf 1204243) (lf 1204243)) (lf 3825639475) (lf 136904298930389) (lf 3227973)) (node (lf 32437673631771) (lf 11658617006051033448476) (lf 1612345848116297798) (lf 3424627)) (node (lf 1417385) (lf 12175202411205714526218) (lf 132506990739664) (lf 131951596797976))) (node (node (node (lf 25839664226315) (lf 13087719478) (lf 25839664226315) (lf 25839664226315)) (lf 97318524477583) (lf 1522262859110170642) (lf 3359007)) (node (node (lf 7748434236364146507923) (lf 933989) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1499191) (lf 68725987057741) (lf 3539279)) (node (lf 51131384569883) (lf 1859779) (lf 66527500754985) (lf 3391869)) (node (lf 88859811120682653817520134) (lf 15906480331) (lf 68727597867093) (lf 126454307012636))))) (node (node (node (node (node (lf 1335431) (lf 10469998620) (lf 1335431) (lf 1335431)) (lf 100617059360903) (lf 15906611405) (lf 136355885383860)) (node (node (lf 43432789811215) (lf 126456051843126) (lf 43432789811215) (lf 43432789811215)) (lf 96768768688270) (lf 6241820755) (lf 3522847)) (node (node (lf 46732801187861) (lf 1876092) (lf 46732801187861) (lf 46732801187861)) (lf 1396146124410372118) (lf 12839492372788570325020) (lf 3342675)) (node (lf 12684861589) (lf 1679561) (lf 108807751488355205353373736) (lf 3539325))) (node (node (node (lf 13355786375) (lf 136350046027806) (lf 13355786375) (lf 13355786375)) (lf 15637749927) (lf 114912858267791) (lf 70926889492541)) (node (node (lf 113811198713999) (lf 16643981370) (lf 113811198713999) (lf 113811198713999)) (lf 132503030849705) (lf 14564352151) (lf 3457327)) (node (lf 100615582834835) (lf 11511025036863824265240) (lf 12986944728738600517712) (lf 3342691)) (node (lf 10671595665) (lf 15503843527) (lf 1630362445917470794) (lf 9664151568))) (node (node (node (lf 5033287691) (lf 15436374118) (lf 5033287691) (lf 5033287691)) (lf 95669055742114) (lf 62127843418129) (lf 8657969249)) (node (node (lf 44531361882121) (lf 16643981379) (lf 44531361882121) (lf 44531361882121)) (lf 63225475784723) (lf 12691900407449987481672) (lf 3359035)) (node (lf 48932092846103) (lf 1414163272303001626) (lf 1876069) (lf 3342701)) (node (lf 319523) (lf 15638012103) (lf 1974385) (lf 95667712540696))) (node (node (node (lf 15944059559947) (lf 123156980039726) (lf 15944059559947) (lf 15944059559947)) (lf 12684992653) (lf 123709085556881) (lf 3383707)) (node (node (lf 3422773267) (lf 15033253984) (lf 3422773267) (lf 3422773267)) (lf 93091568025198314593337364) (lf 14832787659) (lf 3342663)) (node (lf 10404224881745549475850) (lf 1548465) (lf 127008828350631) (lf 3342709)) (node (lf 1876149) (lf 13893197963) (lf 64329148555315) (lf 10469269532)))) (node (node (node (node (lf 1597579) (lf 100066161770526) (lf 1597579) (lf 1597579)) (lf 6715398561535624495238) (lf 1695823) (lf 13872528070710125199448)) (node (node (lf 43433863536651) (lf 136351656640566) (lf 43433863536651) (lf 43433863536651)) (lf 26941189365777) (lf 6241820693) (lf 3309861)) (node (node (lf 99516339658901) (lf 136354877866086) (lf 99516339658901) (lf 99516339658901)) (lf 101167352135846) (lf 14832803997) (lf 3342685)) (node (lf 17044242358287) (lf 1876173) (lf 136904835915977) (lf 3441023))) (node (node (node (lf 11208417415) (lf 12214255651) (lf 11208417415) (lf 11208417415)) (lf 1400875) (lf 114363102478478) (lf 68726792364093)) (node (node (lf 96217938911367) (lf 15033172035) (lf 96217938911367) (lf 96217938911367)) (lf 11879686289) (lf 118761350283414) (lf 3211569)) (node (lf 12282175639) (lf 12416639129) (lf 12987084341976316444752) (lf 3457383)) (node (lf 15100797073) (lf 8486430125394151096454) (lf 1941613) (lf 123154966773776))) (node (node (node (lf 9597722763) (lf 16107462768) (lf 9597722763) (lf 9597722763)) (lf 3288703019) (lf 62128917192721) (lf 3195139)) (node (node (lf 10035389090457605750792) (lf 123159127523406) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 63225878437907) (lf 14564368537) (lf 3506491)) (node (lf 101715094462613) (lf 33539064504349) (lf 958565) (lf 3441009)) (node (lf 1368227) (lf 14027399305) (lf 13577380161132188991536) (lf 13087473688))) (node (node (node (lf 112710479093899) (lf 11677810734) (lf 112710479093899) (lf 112710479093899)) (lf 1433647) (lf 132506252353681) (lf 3522833)) (node (node (lf 12013707411) (lf 15033401440) (lf 12013707411) (lf 12013707411)) (lf 16443154611) (lf 1728715) (lf 3244363)) (node (lf 10537361555) (lf 581699) (lf 127558852591782) (lf 3424633)) (node (lf 56628003282983) (lf 6241755211) (lf 1666395090623021106) (lf 10469457948)))) (node (node (node (node (lf 1105927) (lf 113260301500446) (lf 1105927) (lf 1105927)) (lf 3825541159) (lf 43435743043599) (lf 136905641238745)) (node (node (lf 81605370723237347941498886) (lf 13825065018) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 62125695688721) (lf 16443416787) (lf 3326247)) (node (node (lf 17044108140563) (lf 16643981418) (lf 17044108140563) (lf 17044108140563)) (lf 1515577) (lf 6510338079) (lf 3408225)) (node (lf 1288081172555055118) (lf 56630151028807) (lf 132506789159081) (lf 3309953))) (node (node (node (lf 22541666230281) (lf 1335363) (lf 22541666230281) (lf 22541666230281)) (lf 32438747488267) (lf 53331750412365) (lf 14020102025498287898684)) (node (node (lf 6420178585566483398790) (lf 15435874371) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 16174686377) (lf 1777753) (lf 3375413)) (node (lf 100615985488007) (lf 16711622837) (lf 15101272273) (lf 3309929)) (node (lf 1286289) (lf 7047028807) (lf 68726792478797) (lf 131951059927056))) (node (node (node (lf 10403045515) (lf 16644333688) (lf 10403045515) (lf 10403045515)) (lf 7315267629) (lf 114912858316945) (lf 3293443)) (node (node (lf 14026940559) (lf 13825294414) (lf 14026940559) (lf 14026940559)) (lf 100067639189666) (lf 16711885001) (lf 3547567)) (node (lf 1269787) (lf 68723570860061) (lf 2007269) (lf 3539313)) (node (lf 10773348927599370633250) (lf 1663051) (lf 132507057856689) (lf 15369175064))) (node (node (node (lf 918828891648401546) (lf 11677958190) (lf 918828891648401546) (lf 918828891648401546)) (lf 1360113478899384334) (lf 8855446076609772716176) (lf 3391773)) (node (node (lf 12013756563) (lf 1876074) (lf 12013756563) (lf 12013756563)) (lf 16443220149) (lf 1810525) (lf 3408207)) (node (lf 711654513434574986) (lf 1630403) (lf 62129454243913) (lf 3187075)) (node (lf 56628003266567) (lf 7315628109) (lf 66528306159669) (lf 123155772080156)))) (node (node (node (node (lf 4764852231) (lf 126454441230366) (lf 4764852231) (lf 4764852231)) (lf 7046897705) (lf 12322848423588720590862) (lf 136905574121656)) (node (node (lf 96216999387271) (lf 15435874362) (lf 96216999387271) (lf 96216999387271)) (lf 11216124826914660876304) (lf 16443482325) (lf 3326251)) (node (node (lf 30238247673863) (lf 16107143280) (lf 30238247673863) (lf 30238247673863)) (lf 66524279136297) (lf 53332690051161) (lf 3514795)) (node (lf 10671579279) (lf 13893181639) (lf 9150666052578913616040) (lf 9663963152))) (node (node (node (lf 1138699) (lf 15033172003) (lf 1138699) (lf 1138699)) (lf 90067113590792198824411146) (lf 53331750412305) (lf 8658067569)) (node (node (lf 7600842271574581174406) (lf 16107044931) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 1466419) (lf 66526963769417) (lf 3473719)) (node (lf 6715326495144419672198) (lf 33539064487979) (lf 106993846205060452603936802) (lf 3457387)) (node (lf 15100747921) (lf 7047159881) (lf 110016824881924623227781164) (lf 85772107743256))) (node (node (node (lf 13624369291) (lf 11677417518) (lf 13624369291) (lf 13624369291)) (lf 15906218155) (lf 132506252353743) (lf 3449251)) (node (node (lf 1543675923) (lf 13825441870) (lf 1543675923) (lf 1543675923)) (lf 4094074931) (lf 136903762026649) (lf 3260741)) (node (lf 32437539397651) (lf 12685058205) (lf 1612345848116297766) (lf 3473779)) (node (lf 1482921) (lf 12175328511995280900106) (lf 132506990739632) (lf 10201481240))) (node (node (node (lf 17043571204103) (lf 113261912113206) (lf 17043571204103) (lf 17043571204103)) (lf 96218744414351) (lf 1745107) (lf 3408159)) (node (node (lf 1220629) (lf 1876082) (lf 1220629) (lf 1220629)) (lf 30239992635415) (lf 53332555702301) (lf 3178833)) (node (lf 10478164980977407000588) (lf 11953940565911115726914) (lf 66528037642313) (lf 3416479)) (node (lf 100617059377319) (lf 13758980237) (lf 68727597867061) (lf 10469851164))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x249e3d7829710cd 0x10ba494c3cb0725 0x9d2495c4330786 0x1e2c394492d810a) (w 0x24c63c5867c925f 0x1cb4499c7710d49 0x23942ba88ec926b 0x24e626187d8926f)) (q (w 0x247447484c30fb9 0x29c22b842e9277 0x243c49c88e4927b 0x24fe3b8876e9273) (w 0x25063b787710e9d 0x1dd24a1c3cb09c9 0x251634386130cca 0x1a8226cc4d90725))) (q (q (w 0x1dc438c46a18f16 0x15d430749478ede 0x252e49887149293 0x1e2431d494d8332) (w 0x1e2c3b5494f8cce 0x197c3b7861292a3 0x254e3c587888edf 0x14b44aac63b0e2a)) (q (w 0x2566497876a92af 0x256e2ba89490aba 0x1eca363c78b0d8d 0x1e724aec90b089e) (w 0x1a3a4afc823089e 0xdfc0eb86e10e22 0x258e330872e92c3 0x259e3b989658ac6)))) (q (q (q (w 0x1daa4b4c2230621 0x25ae31d895392a6 0xc424a8c9510d71 0x89c2cf496d862e) (w 0x25c6014843092df 0x10c44b9c3f91251 0x25de3c5874a92eb 0x11741c949798f12)) (q (w 0x1994343497b88ae 0x19b638f866c8d0f 0x1d2a4bec1f504e5 0x1e4c31d497f8d42) (w 0x260e34286631303 0x261635387530d05 0x14b24c3c1150621 0x25d42194989889e))) (q (q (w 0x262e11c827492eb 0x68a4c6c80d1022 0x15942ce498f8276 0xf8c2154991878e) (w 0xd4431943e388aa 0x177a2ffc63d0bfe 0xf24c9c5e30806 0xf2c2594025804a)) (q (w 0xe8c10849958786 0x25dc39449978066 0x15d42b085cd0e53 0xe4a4ccc63d0b62) (w 0xf0c1d7899b88aa 0x267e4c28196933b 0x177a4d0c11d0331 0x8242b549a38b12))))) (q (q (q (q (w 0x269e26d8624934b 0x26a63be877f0e2d 0x132632887090991 0x194642e80b510fd) (w 0x1c72384c6670ef5 0x1d4c37c49ab8e3e 0x1bee38f86fa935b 0x14aa4d7c65f0d79)) (q (w 0x1dfc36449b19296 0x524dac67f1367 0x524dbc85b119a 0x524dcc8411162) (w 0x10aa41ac895106a 0x1e3c31d49bb874e 0x13624dec65f0f1f 0x198435344d9899e))) (q (q (w 0x26e405588ce937f 0x233c05a88669383 0x271618b83049387 0x5da4e3c4530725) (w 0x524e4c00f0026 0x1e2c35c4845908a 0x27364a883049397 0x1b024a2c9450321)) (q (w 0x1a1418289cf8cc6 0x19f64bb867c93a3 0x1d5a4bbc9af0d01 0xc1a4e9c5d30cca) (w 0x273e1658685139e 0x20c643e88310029 0x18ec35387530f21 0x1aaa4eac2770d4f)))) (q (q (q (w 0x91414349d78cca 0x276e104831493b3 0x1a124eec77f0ef9 0x136c31046638cc6) (w 0x278615081e893bf 0x278e483885b10ee 0x21da4f2c0b5050d 0xdfa4f1c9e3054a)) (q (w 0x216c0f449e78db2 0x196c348485b920e 0xa944f0465b83ae 0x278625584328d23) (w 0x27a613b86a10e29 0xc524f5c4830961 0x12d24f6c1cf03a6 0x68a4f7c37706f6))) (q (q (w 0xaac1b549f1816a 0x27d64d4852e93e7 0x20a237ac78b0de9 0x25dc0c849f78c7a) (w 0x24442c4891e93f3 0x27f61d3843093f7 0x21d24ffc6870321 0x18fc31e891d0556)) (q (w 0x21dc155891e9403 0x28164d686829407 0x18f44764a07883e 0x24cc35e4a098c82) (w 0x282e18b86209267 0x28363f1863f0fb9 0x13261bf84c90db5 0x2da507c4d30c49)))))) (q (q (q (q (q (w 0x2846218842b00b6 0x284e43285191019 0x28561bb837d0ae1 0xa8c2f0825f0505) (w 0x146446e4a1788be 0x218c00a4a19904e 0x27b400a482d905a 0x20f400a49ed93de)) (q (w 0x145c40f483d915a 0x14f44104a1b91ca 0x239a50fc825143b 0x145c4758a218a7a) (w 0xbb40894a23943e 0x207428b88e28227 0x210428b880a944b 0x9dc4c281989083))) (q (q (w 0x133c24084b0944f 0x8460e782109453 0x17842ef83cd0b39 0x28b617782d89457) (w 0x28be0ff82a50511 0x227c40f815d0ff9 0x1a1438f87929463 0x1e4e4c181988d0b)) (q (w 0x28ce2a985570c3d 0x28d61e583d10bc5 0x10cc1e583f908ed 0x19843a84a378862) (w 0xe241c684768ea3 0x28ee2f986129473 0x1dac39cc78b0e71 0xeae1d58430947b)))) (q (q (q (w 0x28fe1ab82390691 0x29060ee81e30679 0x1d72521c97f0b9d 0x1e2c3ac475d8ee2) (w 0x291e2d785de948b 0x178c2ef84030b89 0x1d82524c1e1045a 0x1ce43bd4a4b8cca)) (q (w 0x1d2a527c5a7149b 0x1dfc35d4a51948a 0x1c243ac4a538eb6 0xd5c2f586350e13) (w 0x18523acc6390596 0x10d42184a558ed6 0x29662f0891294af 0x1dea52dc5550b89))) (q (q (w 0x24cc1804a5d9396 0x297e165823904f2 0x1a24530c7770c95 0x8ec531c1d70002) (w 0x2943d3423b8466 0x184a532c8971022 0x17cc4134a678986 0x29ae3bf875a94d3)) (q (w 0xc0a536ca450ed5 0x1782537c5eb14a6 0x8e413c4a71851a 0x29d60f5856294e7) (w 0x29de0d583210fa5 0x29e62f58a53060d 0x29ee3ad877f0e55 0x1f4253bca7711d9))))) (q (q (q (q (w 0x29a44144a7d8356 0x29fe1eb85a694d3 0x192e326864b0001 0x14ba326c76f0f01) (w 0x26cc395476f8986 0x2a0e4ee874c9503 0x1852542c5f30bd9 0x922543c30512a2)) (q (w 0x1dfc351425984b2 0xdaa364c6c91513 0x2a3615b8a8b86c6 0x21d2547c1dd03be) (w 0x236a548c8a70472 0x21fa549c8eb0a2a 0x237254ac8810a2a 0x23ba54bc8ed0a2a))) (q (q (w 0xe4a54cc8df0a2a 0xb2c1a54a9b88b6 0x2a7e0fa8278953b 0x18d2332c6650da1) (w 0x1b4631c850106ae 0x68a533c32114cd 0x7d42b14aa1822a 0x7542a885429547)) (q (w 0x2a96363877a8a87 0x18ca553c6610d7d 0xa5c2e94aa98b5e 0x2ab631c8aab889e) (w 0x205a557c5750c29 0x2062558c5150a2e 0x2ac655888cf0a32 0x1f4a559c44f0ba5)))) (q (q (q (w 0x203a55ac7c10a2e 0x22b255bc8810a2e 0x9d255cc8b10a2a 0x18e443389271486) (w 0x26e428b88149487 0xc0a420c841002a 0x2aee190811d13f2 0x4c26c8129095d)) (q (w 0x1c0c3bb8688895f 0x2a243ad4abd83ae 0x219c28b880c8eb7 0x239c28b8820957f) (w 0x1cfe3a9873e9583 0x9841434ac38d9a 0x8841434ac584b6 0x2a9e553872e958f))) (q (q (w 0x2b262b18a811539 0x1cea565c2cb068d 0x2b3e35d8acd8efe 0x2b464dc85151079) (w 0x2b0e1a48ac30b51 0x9d2569c6650689 0x7ac2b6497f92fe 0x9d4544873a8adb)) (q (w 0x145444c4a898b5a 0x145446a4ad5912e 0x145453e4ad791ca 0x29f654b8a770642) (w 0x1b64381c7770e05 0x2b6e1bf847d15b3 0x1b64375c7770dd5 0x237a56ec37f07ba))))))) (q (q (q (q (q (q (w 0x117c29c4adf8be6 0x2c405a882c95c3 0x2abe31c8aae95c7 0x18da572c1eb0609) (w 0xafc1884ae78b62 0xe7c265839295d3 0x12ca575c4b50962 0x158a576c4d1073e)) (q (w 0x1cec39685ad082a 0x1a8c352865d0cbe 0x197629e823904f2 0x1cb239dc5b10ba1) (w 0x25a4108472d8ee2 0x2bbe1d3843292d3 0x1842578c50b0725 0xcc25a49cd939a))) (q (q (w 0x126c1c94af3805e 0x10044ca84b115eb 0x2be605a842e95ef 0x14f43618a4b0bdd) (w 0xe7c2154a4b860e 0xbc01984b295f7 0x2bfe1e284b095fb 0x173a580c1730345)) (q (w 0x168e139855f0b46 0x17742f0822b0b39 0x132c26883929607 0x2c1e1d484b4960b) (w 0x24ce182893304e5 0x29c2584c4e10725 0xafc18a4b0b8b5e 0x2c3e27981a2961b)))) (q (q (q (w 0x187431282f50c11 0x2c4e2848af09623 0x13d258ac5f30eb1 0x108c25649e193c2) (w 0x2c662b98624962f 0x1d2c352872f0b45 0x1afc333865f0cc2 0x15d418286b90d7a)) (q (w 0x168e0fa86390642 0x1874310822d0b35 0x174c39485608cbf 0xa5c2d146618c72) (w 0x18e452786368b47 0x1ae622c89c68ccf 0x10aa397c0b50865 0x274c35549c788be))) (q (q (w 0x274e11182108d57 0x524b4c9690629 0x1b623e2c7cf0f8a 0x1b661bf800114c2) (w 0x4140808039006a 0x298a527c14b029a 0xe4a530c2c10592 0x155c5884b1b88d6)) (q (w 0x8e45614b1d8c3a 0x2c862b9861e963f 0xc142af8b23862e 0x235c28a88e6964b) (w 0x219428a8866964f 0x1d5638f87549653 0x1e9257fcaff0969 0x36a595c85d010a))))) (q (q (q (q (w 0x150a204c4010812 0xca434845438ace 0x2cb616a83108acf 0x184a2b3c6910ace) (w 0x17cc348c63b12a6 0x2cbe4aa852892a7 0x2cc618189770331 0x17ba2e2c4070b89)) (q (w 0x128a599c5ad0686 0x169a59ac4ab0952 0xf2401e4b378b62 0x16242f14027804e) (w 0x2ce62b985e28793 0x13745844b3b851a 0x2c6e2328b1a9613 0x178c2ee82650b89))) (q (q (w 0x5412281e8967b 0xe4a100c20b0402 0x28d42ef8b3f8b82 0x252e4a5852c9683) (w 0x12d25a1c15d0329 0x2b1c1454b45874e 0x10c40158a10958f 0x17c02b842e968f)) (q (w 0x18ec342819680bf 0x1c763aa871c8d0b 0x1d562bb84490b99 0x1af618189bd0d79) (w 0xc0a4dec9830329 0x252c0ca4b4992ee 0x2d2e21e85cc9297 0x2d36102858d0ad5)))) (q (q (q (w 0x8425a7c4390a59 0x1e3431d4b518442 0x2d562808b2e96a7 0x18ec3be877f0f19) (w 0xdfa3c6c6310efb 0x1dec31946e38dc6 0x2d6621a853896af 0x6625adc0ab0345)) (q (w 0x10d42954b5d80f2 0x1734394855c96bf 0x2d8e332879496c3 0x17325b2c63b0696) (w 0x15d45b3c9491282 0x1b0e36b86c296d3 0x12c25b5c3570fd5 0x10aa018c4ad0062))) (q (q (w 0x10ca5b6c42f005a 0x2dbe58383a90052 0x12b25b8c45f16d9 0x12b25b9c031075e) (w 0x134c32f4b75896e 0x2de6269853896ef 0x8425bdc96b1291 0x2df61878311005e)) (q (w 0x2dfe20384030a71 0x2e0622081c30f45 0x15724bcc9790c75 0x3d41884b838aea) (w 0x15ac1118624970b 0x8142b54b878b22 0x1b7636e837e9713 0x2e2e2e68a830c61)))))) (q (q (q (q (q (w 0x25be2b4896f0ae1 0x14aa5c6c5890c39 0x18ec3c4878b0e2a 0x1e2e113859a8f13) (w 0x161a370c6e106fd 0x2e3e2ae85630432 0x1f1a5c8c4d316e5 0x12dc26184b10252)) (q (w 0x2b6656c837e9727 0x18ea5cac2bb0f45 0x15cc2ae4b6396c6 0x2d8e5b18346972f) (w 0x12b25ccc5730c1d 0x16242ee4b9b874e 0x2e7e0f5855e973b 0x65a5d0c0870f25))) (q (q (w 0xe5420f4ba3810e 0x1d4c25986f9174b 0x18ec3c98791022a 0x281c0cb46f9810e) (w 0x21c3d14a07810e 0x2ea61988620974f 0x44a012c2250049 0xddc2a140ef81de)) (q (w 0x8960e982d88227 0x852107c1cf041d 0x155c3044215839e 0x150e0ea854485b3) (w 0x922123c1d1048d 0x73c109424983a2 0x15162a989908427 0x181a1d7c377075d)))) (q (q (q (w 0x74c16b46078aae 0x92e0e8824a85af 0x25ca1f4c37907d1 0x154c2cd460986f2) (w 0x167e2a9859e8b37 0x16722e1c5550b85 0x74c516459d8aa6 0x26460558ae292e7)) (q (w 0x90212cc1d104b1 0x73c4cb42418392 0x25263218948932f 0xe722c1c54b0b05) (w 0xdc41ef439d86de 0xf761b883dc87bf 0x1612121c1c90485 0x152c2c345858a96))) (q (q (w 0x180e2a786028b0f 0xb4a300c54f0c01 0x72c16842d38396 0x16fe2a685be85a3) (w 0x8fa23ec37308f9 0x71c0fe423f8392 0x7ee0e381fa83fb 0x15021cdc36f0735)) (q (w 0x73429f4541839a 0x268628b89a08a7f 0x299a514c1291451 0x191c4c44a2d8c8a) (w 0x26761bb899c9313 0x2ac24adc64312b5 0x27bc57b4a6794fa 0x159e008856694fb))))) (q (q (q (q (w 0x2baa100c1d10401 0x72411d4ae393de 0x252e28b894a8477 0x2503c519140d) (w 0x196400046578cae 0x193e32780008cb3 0x2329c6530001 0x1a240eb40018caa)) (q (w 0x1a2634581d68cab 0x75a345c68d03ad 0x1adc17341d78d1e 0x1a3636d837e85cf) (w 0xf021bfc6df06fd 0x1c4c28d43c18dd2 0x1a3e3ca863a8a37 0x192231dc7910c75))) (q (q (w 0x1dfc33b46498f2e 0x19ce3b886728cef 0x19aa1e0c7710781 0x1c7c33c466b8ea6) (w 0x19be36b866e8cf3 0x1c8a33dc6d70cf5 0x1ddc34c46b78eee 0x1b5e3bc86ec8d33)) (q (w 0x1a32327c7790c9d 0x1da4329468d8ef2 0x1a263b486888ca7 0x236dc7690db9) (w 0x1d2434540018e92 0xdfe3a4837e8d17 0x195a36ec7110de1 0x1c4437046578e22)))) (q (q (q (w 0x1a5e36a86968dbf 0x1ad234fc6d50d3d 0x1b5432c46b58daa 0x73e0e780148cb3) (w 0x520edc1db0029 0x74400a41d583aa 0x74e0e9801483a3 0x520ecc1d90029)) (q (w 0x202c00a46d5906e 0x1ba642380148dc3 0x52376c8530029 0x1fa400a46f1909e) (w 0x1c4e42b80148e23 0x5238fc84b0029 0x1c0f440158f42 0x3600681e8800f))) (q (q (w 0x7a2008c01103d1 0xdd42a041e99072 0x14fe1ba853e8a83 0x14fa2a0c5490a81) (w 0x22d4422453f8a92 0x150e2a885428e47 0x7522a2c2270a89 0xdb436a41d586fa)) (q (w 0x7a645a81e88dab 0x1ba2370c8150dc1 0x231437646e99172 0x1bc646086f08ddb) (w 0x1c4a388c7f30e21 0x22f438f47139192 0x563d580148e3f 0x178a3a4c3950855)))))))) (q (q (q (q (q (q (q (w 0x296c13281dd0b3a 0x74a3b4cb030ea7 0x17823b8c00d000e 0x15f44b04777880e) (w 0x3d44b447798af6 0x25e42e8477f800a 0x1ace32b86b28f23 0x10843caca05032d)) (q (w 0x1e860cb880c8f2f 0x17742f1826514b5 0x2cdc39f863a8f57 0x10723f4c86f10e2) (w 0x1fce21a846f174e 0x1c1a405ca830c65 0x1c41648378cb2 0x107241cc00d0022))) (q (q (w 0x1e5604384410f2a 0x21c2422c5891679 0x16c43c848478b62 0x212e02683dc8f23) (w 0x21d2427c221061d 0x107a429c63d09a6 0x1caa041c0830732 0x14241c9485793ba)) (q (w 0x12ca45ac86310d6 0x9544b048b9822a 0x18cc2ff857f0b02 0x1d2c3bd85cd0ba2) (w 0x2bde01581ce95d7 0x17a24c3c2bf130d 0x1b7c39b4ba78be2 0x2eb602d882c9757)))) (q (q (q (w 0x14f44a48a3d166d 0x11fc5b94a3d8be6 0x2e8a5d8cae1175f 0x11bc3d187f3140a) (w 0x281600f8a628fe7 0x1fac406815d1745 0x70c0dd81b10f46 0x2ed634786871767)) (q (w 0x1dec0dd8b6b0c65 0x2b8443885b1129e 0x21dc2f98bb510ca 0x21d445a886f10be) (w 0x16ec4b04b6b90e6 0x5cc4164bb78b7a 0x132c5b54bb982ea 0x2dae431886b0726))) (q (q (w 0x16c42ba853d16c1 0x2b845cd887110da 0x12b41ca81b11426 0x132c29c843508fe) (w 0x21d45b5886f10ee 0x218c435839310e6 0x25e42e64b6b916a 0x2ef62d885cc9777)) (q (w 0x2ed642f8bb510c9 0xc5c5dfc5f10c41 0x12c25e1c6351783 0xb2c35e4bc58616) (w 0x1f1c406885d023a 0xc5c0e081b10662 0x2f2640585cc978f 0x18841ab85730be2))))) (q (q (q (q (w 0x6ec5e387eb0c4a 0x2ed457088710b62 0x10d4437885f10ee 0x137445a88730a72) (w 0x218c435839316d6 0x4ec107856a976b 0xc42a18589170e 0x11d423f8b730962)) (q (w 0x137429c8a13035e 0x6be431886b0726 0x4fc5e3c3310c49 0x13d45b080f10ae6) (w 0x21b41ca84230a7a 0x12c401881c10362 0x16c423f8b9b095a 0x14e421a886f10ee))) (q (q (w 0x6bc26e8ae110e2 0xe4c45a8b6b176a 0x6be439886310d6 0x12d23bfc0fb0efd) (w 0x15cc2ee48b5872a 0x2ed6372839c96d7 0x2f2e1ca84790959 0xe7241cc86b1071)) (q (w 0x7ac2b54bcd803e 0x87c2c14bcf8ae6 0x2f46348860f0b07 0x10d421f8b950bc1) (w 0x2f4e21e8788972b 0x20e23a3c65b0e8d 0x86c30848398566 0x18c25eac5810ba6)))) (q (q (q (w 0x162c2b44bd78b62 0x4bc1074bd98746 0x10fc0db87a297b7 0x2f7e1d1856897bb) (w 0x177a5f0cbd310e1 0x10625f1c5e1079a 0x178a5e6c41d179a 0x24fc5e84be58576)) (q (w 0x2f4634687350f1e 0x160e30785830c25 0x18ca39ac68d0e6a 0x75c2de85d104aa) (w 0x1c9429f85eb05ba 0x2f54307857f0dbe 0x24fc3ae85f312a6 0x1d445a989dd0f1e))) (q (q (w 0x9541ae4be78c76 0x254c3198aeb05c6 0x17fc11f435d8be6 0x1b6c386850695d7) (w 0x17a4075847c8e1b 0x5c44164be98bd6 0x2fb61af800c97d7 0x21a42f98b4f17a1)) (q (w 0x171c4c089ab10c2 0x13f443a88730ab2 0x2f743f54bef89f2 0x11c1ef4bdd8a02) (w 0x14f420cc41f0832 0x1c0c5ee8be90ab6 0x15ec36d89e70dde 0x218443485f30c1e)))))) (q (q (q (q (q (w 0x1bec3c7893f0eba 0x156e27c84fd1302 0x21a421c843d17a2 0x17cc27c84fd10c2) (w 0x2fbc2ad886c97a3 0x17422adc87310ea 0x1b6c2d886d306ba 0x21c44a4857f17ce)) (q (w 0x17cc3078bd10ab6 0x140427e84f910e6 0x21d4415886110d2 0x27743c7893f129e) (w 0x21dc31d875116a6 0x156e21e852c86bb 0x1faa369c4831059 0x130c3e38501036a))) (q (q (w 0xd7643a835d10ee 0x2f461fb83ef0b4d 0x2f325eec35d165d 0x1c0c5f485a1172a) (w 0x16dc34689e70dca 0x277437d86310b5e 0x1e3c5a989810eba 0x2184434855910de)) (q (w 0x21cc2f984b9097e 0x16dc56c8be88b43 0x2774318886f0a7a 0x21b43c78b530eba) (w 0x21a443985f30b42 0xd7425c84bf10c2 0x20da2d0c87517ba 0x17a42f58be901d6)))) (q (q (q (w 0x158c01f860d03f2 0xe54416885d0aba 0x12c42568031025e 0x12dc41588611726) (w 0x3ae26187c70972 0x2f5a2d0c5a110ed 0x16845f048378be6 0x3bc0aa435d86ba)) (q (w 0x15c41e3856a81df 0x2b665b5855c8b43 0xe4a5b5c3ad0965 0x26c40ca4b93874a) (w 0x4b4094882c9363 0x2e5607b8310825b 0x15025e6c3d10f55 0x162c3d54bd78d6e))) (q (q (w 0x11e42f6458b870e 0x198c5d9885e97bb 0xd761ae88671302 0xe4a5f0c5010a55) (w 0x187a5f3c5110a1e 0x4e45b54bef8be2 0x2fce09c84b297e3 0x16125fac6eb13cd)) (q (w 0xefc27c84fd1756 0x1744295852d043a 0x26043a889ab0b9a 0xcc41b54bf78c76) (w 0x2fee31485a697f3 0x10fc5fec1ad0f45 0x300625284f497ff 0x1eac1c683fd1622))))) (q (q (q (q (w 0x150c2c485690bba 0x14ac4d486369807 0x1faa602c50106ae 0x14ac2808c078352) (w 0x219c4c089ab17fe 0x83a5ffc877101a 0x30262b585690066 0xc5418982e90449)) (q (w 0x303609b820d1817 0x10d421e884510e1 0x135c2594c0f90d6 0x1e45d24c118746) (w 0x18225d2c1a30966 0x20e42394c138926 0x20e62ef85dd0452 0xe4a60ac3170c3d))) (q (q (w 0x13341c94c178b26 0x163c2b44c1989ae 0x2f7e2c78bde9837 0xe4a60ec13d16d5) (w 0x2c42271c4e309be 0x10044944c1f893e 0x164c58849298936 0x14a2611c3891843)) (q (w 0x10f44ab4c25896e 0x30a619d8624984f 0x15ac604847f1789 0x16245c38b110c4a) (w 0x21844348bf6978b 0x30ae2ac8bf78c16 0x30aa369c6d30959 0x21ac5e28871087a)))) (q (q (q (w 0x21c42d8835d10ee 0xd7443b886b178a 0x300c0b78bea985b 0x140429687eb086a) (w 0x21ac4a78b2f0e2a 0x16242b483ad10ee 0x12dc1ae88630a86 0x21bc4318543185a)) (q (w 0x15645fb887697d7 0x21c42d8843d06ba 0x2fae43b886f17d6 0x26f4073808d0c95) (w 0xcfc3194bf78f26 0x20e42f585af0b52 0x18941c686050be2 0x21dc4398b110c3a))) (q (q (w 0x2cca19fc86b1846 0x14f43c989bd082e 0x2d4c566878f0eba 0x12b42598479022a) (w 0xcfc2b9855d072a 0x14f41ae840f10be 0x1d74396894f0ef6 0x21b45a98acd0f1e)) (q (w 0x21bc439886717d6 0x17ec16285ea867f 0x21a434f865b047e 0x17e4318423f9056) (w 0x15e411f86e309f2 0x16a42e685d1049e 0x16c41ed83d90eaa 0x21a443887e9087a))))))) (q (q (q (q (q (q (w 0x1dec3a5853d10c2 0x2b343c7875d129e 0x2fa211fc86f16a6 0x105e5c7841117f6) (w 0x1b7c4f387370e06 0x2cbc21c843709f2 0x253c38a853d0a5a 0x2b343c7875d0e5a)) (q (w 0x171c19f84b716a6 0x21dc5f5886d047e 0xd74305886110d2 0x21bc5ff886710e6) (w 0x21c42d88c2a867f 0xd744358c0f178a 0x21dc43788630a86 0x12cc08a8bf68d3f))) (q (q (w 0x15744f383950732 0x17e42b983eb0872 0x17bc58883930a56 0x2dcc23c84950bd2) (w 0x1c54396875d1846 0x14f411f894f0f1e 0x21ac431869f10da 0x103c415886110d2)) (q (w 0x13dc437887306ba 0x12dc597423f90ee 0x219c19f84f7047e 0x1734438423f97fe) (w 0x2c4219fc5730b26 0x6ba34fc389079a 0x1be434f87a308ce 0x10d443581b1101a)))) (q (q (q (w 0x119e11f835d0a72 0xcfa37cc6590de5 0x308c4388b810b62 0x1d2c43b886f1622) (w 0x142428581af129e 0x21ac1ae823f08ce 0x1e3c3ae85e8867f 0x8fc269833e88cf)) (q (w 0x10f4295423f86ba 0xd762b98560867f 0x189241cc2f705b1 0xe340d74b338672) (w 0x77c16c4b818712 0x14a44334b8f8b36 0x2fae25b894f0e2a 0x30225fbc75d0f1d))) (q (q (w 0x4740ca4bfb970e 0x2ef621e8bbc97ff 0x2032601c9790ba5 0xf5c3a44c0f8352) (w 0x30b61d385689857 0x1e8256ec04d15b9 0x15723d0c0791322 0x26ec1ca886d0a7a)) (q (w 0x18143104c2f8856 0xea44b884b29863 0x16542c4821092e3 0x17bc17086029867) (w 0x2d7c6174c358bd2 0x15cc38a872d07c2 0x30b44a7878f0726 0x11fc437854317be))))) (q (q (q (q (w 0x21cc43588631736 0x2fac433823f10ca 0x18c43d58846986f 0x187458885f1071a) (w 0x211e43b886f10d6 0x15741f383950da5 0x1b4e4b8853d185e 0x21bc3698573108d)) (q (w 0x1cb4295843510e6 0x253c3c787150ef6 0x30dc436823f10ca 0x10c2423cbeb10ce) (w 0xe9c4dd8971175a 0x2fae38e85d0975b 0xe9c5d680f50965 0x4b43e34bad9736))) (q (q (w 0x4b625b84c30966 0x2f6a4d4c9a90c69 0x4b425987c70006 0x2d12096c4b70986) (w 0x20b4107847f026a 0xf841f3802b0726 0x2eb44dd843107a2 0x89c1d3886b10c6)) (q (w 0x183c2f98876975b 0x10d42928719127e 0x15cc113812d175a 0x219c1d38c2d0ae2) (w 0x150c439884710ea 0x1c6611f886510c6 0x14a25edc5f30c69 0x18343694947928e)))) (q (q (q (w 0x12dc07584790bd2 0x14f411f8865165e 0x21b43c7875d0e5a 0x1c545af887310ea) (w 0x1b92075c86f129e 0x1c6407546d38d1a 0x157a075c84710ce 0x10ba38cc57d03e2)) (q (w 0xf1c215484780f2 0x30de09a84b096bf 0x26ec61cc3fd0bb9 0x10aa61dc4550b12) (w 0x115454d4c3d894a 0x116c2c987aa9537 0x116c57d4c3f8726 0x1d4e1fe87529883))) (q (q (w 0x2c0a621cc390f55 0xf5c21947538ea6 0x173438e852c988b 0x15c42b98bad086a) (w 0x2b725d6c3a7185a 0x2b343a885a90eaa 0x14f45a9863b0fd2 0x16c411f886110d2)) (q (w 0x2d723f4c86f10e2 0x4543ab84330d0e 0x12b425985cd09de 0x2eb42b984b70a46) (w 0x3ac43383a7185a 0x65a56ec23f10ca 0x8f40b285ab008e 0x1fa456e886c96bb)))))) (q (q (q (q (q (w 0x13f427c88710b62 0x1fa643380eb10de 0x1eaa56ec5891859 0xf842ae8bad8ae6) (w 0x311e218842f072a 0x312625a842909e9 0x17bc31483430b51 0x55c62484790bd2)) (q (w 0x1e43c98197022a 0x2b74436853d188e 0x1a1c38a852d086a 0x253c5668a6b0e5a) (w 0x13dc5a9878f0d1e 0x150c3f4886f10be 0x218c43380eb10ee 0x18a611f886510e6))) (q (q (w 0x14f45ae83dd0b4d 0x279c39a85af0dd6 0x15cc1dd84350bba 0x1a1c38a860f0a5a) (w 0x1a3c4a78acd127e 0x17cc2e38b530f1e 0x2184434862910ea 0x21bc42f84fd09f2)) (q (w 0x3ac43b85430fd2 0x8fc439886310ce 0x11fc58b84f48c53 0x55c6238455187e) (w 0x1cb43c989bd00f2 0x15cc61747358f1e 0x13bc1d48b11133a 0x45425884b308fe)))) (q (q (q (w 0x21b4396853d0e6a 0x21bc4358add0f1e 0x219443988630a86 0x16340964735847e) (w 0x4b61d38c2d0ae2 0x21b429e8bf717d1 0x12fc4f38703025a 0x12dc39a88750be6)) (q (w 0x13dc43088690c52 0x8fc43284fd09f2 0x3ac2a187e910de 0x21dc439886310ce) (w 0x21dc28087eb181e 0x2e6a075c86701d6 0x4b61d384b301ea 0x18a607c80f11689))) (q (q (w 0x1cd62b483d112dd 0x306a3f4c76b0c1d 0x5cc40643a18742 0x1e40ab87a1032e) (w 0x262438e85d28f43 0x260c3d04b17889e 0x10ac21784a509ea 0x1ae4582850b07c2)) (q (w 0x8fc43280eb1702 0x12b23d0c86310d6 0x2fde2158b5d89ce 0x21945c086b9073e) (w 0x6bc431886b047e 0x1e8429c80eb0a16 0x218c4358b810d72 0x3ae075823f10ca))))) (q (q (q (q (w 0xc3a11fc39f0959 0x6c45a347a1857e 0x306e08e8b30981f 0xc1261fc6650691) (w 0x2a9c2ae4c4b8d86 0x2d1c2b84aa78606 0x190443b4c4d874e 0x15a2628c0eb189f)) (q (w 0x214c43b4c538b12 0x214e0758c5110ce 0x21da628c4531611 0x21d262ac8750c7a) (w 0x18fc31e88711842 0x142428588770726 0x218c62788670a72 0x315e42980eb10d6))) (q (q (w 0xd1c4f382cf0c95 0xe5c1cc83db07b2 0x281c3f9886d1366 0x2ecc0ae8bc50cfe) (w 0x217c437854306ae 0x2194415886110d2 0x11bc3d18485086a 0x20340dd87eb10e6)) (q (w 0x18fc4388b1b0362 0x214c62b886b10c6 0x3ac43b864110ce 0x21c21cbc0eb18aa) (w 0x21dc1c9863f1842 0x218c29c85090a16 0xf66627886710d6 0x117c438863f10ed)))) (q (q (q (w 0x3154627886707b2 0x3ae0758853072e 0xd341cbc28d06d5 0x1fce24e82d887b3) (w 0x2fac4c4480d8c3e 0xbdc30f482b889e 0x1de1ff807690a7 0x73a24cc49909e9)) (q (w 0x20c2431c02f01ea 0xd5c31b416982d2 0x2ece278843290cb 0x25d25f5cb070752) (w 0x2c1c1d484b30926 0x15fc2c08bb69843 0x5a60b58168989f 0x5ae0b181650cb1))) (q (q (w 0x2214008800d1061 0x315e21f87a498ab 0xa1a62ac00718a9 0xa8c1434c59855a) (w 0x3176056843298b7 0x2b1e56382130515 0x2bc262fc0330515 0x9641454af18936)) (q (w 0x17cc4d44c618512 0x318e12482829353 0x3152632c0b50861 0x31561b0835f110a) (w 0x256630a89590ac1 0x315a633c2270425 0x194642e86510146 0x1cea62bc5890add))))))))) (q (q (q (q (q (q (q (q (w 0xc5c3264c69851a 0x31ae15585e08c9b 0x1b3c33188470321 0xa2a423cab1068e) (w 0x31be55f8c6d83d6 0x2afa12cc2590511 0x13cc5b74c718516 0xe9c21980571082)) (q (w 0x2ada639cab10c52 0x1d4439d4b0d961a 0x31de18a8ab698eb 0x9dc2f781f51619) (w 0x1d5c3a589d7148a 0x25bc51e8a1a98f3 0x12b425b8c19104e 0x208c55883d70846))) (q (q (w 0x20a4512839308fe 0x20542a188251582 0x31cc5b48a1a92df 0x306427a882714d2) (w 0x289431c84b71252 0x2ada5b4c435102a 0x1f9428087590662 0x13d4078884102e2)) (q (w 0x197c31285f1093e 0x2d842b98575104e 0x2e6c1ca8a1b1446 0x2dbc5b484ad0962) (w 0x2b0441285b112de 0x208c23f88291022 0x115c22e84630726 0x2ac45128639086a)))) (q (q (q (w 0x21024b7c819102a 0x2745b4c4f501e2 0x289432f842f093e 0x12c40188ab11376) (w 0x256c2908b6098f7 0x15d431c853d14d2 0x16c44128521904e 0x286c40c8ac118fb)) (q (w 0x208c4b78ab11376 0x25bc2568c7b072a 0x205451283931052 0x2b043a48c7c98f7) (w 0x286c40c8c7b1832 0x208c4b78ab11376 0x1d2651288151052 0x5bc63dc3570fc9))) (q (q (w 0x16c411c88411586 0x2db402f88111446 0x286c27a8ac102ae 0x16a263ecab11376) (w 0x16c411c8ae7149a 0x20445608a2306ae 0xd5c58f4a4d8c72 0x28fc5528ae6963f)) (q (w 0x29343f24aa586ae 0x2afc63e84f717ce 0x28944148749127a 0x208c4dd8a1b102a) (w 0x2ac457d8ab112de 0x274217474992de 0x10b257dc96f1562 0x16a263ec3a90142))))) (q (q (q (q (w 0x275c56682751616 0x8e42ae87330e56 0x20445608a230ae6 0x26ec50d84f5167a) (w 0x10ac2178079072a 0x2b62585ca251562 0x2c7c36685af12c6 0x2b665608a23147e)) (q (w 0x55c0b788110fca 0x29c55f88291616 0x1d24215842f072a 0x2ac44dd8a1b0906) (w 0x2bec420474992de 0x25bc5588c7d0e92 0xea405084308e93 0x8bc11c8c7095f7))) (q (q (w 0x2b3409a85ad18ce 0x2044266872b0962 0x288c3a987ab188e 0xe9c1cf8a1b0726) (w 0xf5c40a8a250862 0x21042418ac107c2 0x1d241f3896f15f6 0x7ac2b84c719562)) (q (w 0x150c408875314be 0x2b045e68815104a 0xc840538abf00f2 0x20542568c19104e) (w 0x28941f084af156a 0x10a425a8135156e 0x2bec420848318e2 0x2ac43a483e712de)))) (q (q (q (w 0x297e0f58276895f 0x2f3609a813d1081 0x7d455f8259158d 0x2f342b18ab703d6) (w 0x133439e84b10e5a 0x20945118521166e 0x286c42083930906 0xe9c1d4839f0852)) (q (w 0x206440a8a25072a 0x2ac41f383e107ae 0x12bc41188290b62 0x209212cc7491582) (w 0x12dc60c8827147a 0x31c640a8483095a 0x28946388afb1081 0xf9c1f083d712de))) (q (q (w 0x208c3a48ac11562 0x31c612c8829095e 0x4b460c85430e69 0x2ac45128afb1082) (w 0x2bec6388a1a95f7 0xf841f384af04b2 0x2054558896f0e92 0x2ac45b78b6884b3)) (q (w 0x29a41658a6e895f 0xc844128a231022 0x12d408a8bcd156e 0x136455a8c19104e) (w 0x1d2640a8a25095a 0x10cc494805709e9 0x1d244b7c3e70856 0x12b440a8ab1144a)))))) (q (q (q (q (q (w 0x2bee49484ae8e93 0x1d241f0842b12de 0x2ac451284ad096a 0x27745734749902a) (w 0x115429788230e2e 0x27d45734b69886a 0x16bc20649f5889e 0x27740c1863700ca)) (q (w 0x18e439087170cf6 0x1034131807296df 0x8643444c718bc2 0x158c2ae86db020e) (w 0x19ec49786ef0302 0x8d43c3877b07ba 0x199c5618637047a 0x14bc2258c710b5e))) (q (q (w 0x103c1f58b6916de 0x208c40d88131012 0x1f941ab850113ea 0x29d2083c6390f3a) (w 0x2adc3bd8315125e 0x306453487590da2 0x288c3f28501020e 0x3dc0b78811104a)) (q (w 0x205451284f502ae 0x2b0441482591032 0x2ac41d48841072a 0x41e3a484a9096e) (w 0xd5c4fa8c6b1045 0x1f9405b84071022 0x126c5f3842f0726 0x12a408384f714fa)))) (q (q (q (w 0x20545128639096e 0x20a412c879d1032 0x1d241d4839f1582 0xc5c55341079562) (w 0x29a430e86210ae6 0x204416587590be2 0x2f9c3f288251446 0x2f342578ab709ee)) (q (w 0x289408384b1022a 0xe7c1ca8829102a 0x4fa083cab10e92 0x29a431083310676) (w 0x1cac4ee86d10be2 0x307c30e44af9052 0x10d43b78ab48cf7 0x1e1459e812f1356))) (q (q (w 0x1d643688823156e 0x19ec4138a690aea 0x12a4257855d0ae6 0xea41ca88290c72) (w 0xe7c5f387e509ee 0x206440a8a251562 0x2afa3c2ca23104a 0x27d405688231616)) (q (w 0x12c453e84b7085e 0x18e440883570f0a 0x41c0058ac11052 0xe7c5f387e509ee) (w 0x20545128ab10e92 0x13b412c879d1032 0x29d62f88b348f0b 0x1dec0c086d101fe))))) (q (q (q (q (w 0x1b3c363899d0cf2 0x2afc5268a3f1046 0x12bc2b181eb0516 0xe542ac8a250952) (w 0xd5c4128ab10752 0x206441485011022 0x277453486d0895f 0x14bc5b487171832)) (q (w 0x140425784b1096e 0x288c3f2843506ae 0x17402b8811104a 0x13d40ab817100be) (w 0x18e4083800b0f0a 0x206440a8ab1144a 0x41e3a48ac11052 0x27740768a750da1))) (q (q (w 0x311c60c872b0962 0x199c2d888230ea6 0x20a42ac850106ae 0xe4c214842307ae) (w 0x12be40a839f07c2 0x17c455b82cb0bd5 0x12c42518a6b179a 0x1d4c6238c190e56)) (q (w 0xf841c983e70ab2 0x2afa333ca251562 0xda40f582970512 0x1d2c31285630e76) (w 0x1ce42b98c190e5a 0x2cdc5b085210e7a 0x199c411844f0b62 0x288c25787e5021a)))) (q (q (q (w 0x21042758811104a 0xf9c21184290726 0xe7c08383d707c2 0x18e43a483950752) (w 0x206440a8ab1144a 0x2b0441482590f3a 0x2c445c7865e820f 0x17a452885cc821b)) (q (w 0x18e44138a690aea 0xafc1658c76895f 0x29142af85ef03d6 0x18e42e6874b125e) (w 0x17ec2fc89608a43 0x16a42f482350ccf 0x21023a4c739148a 0x2afc3c2c0ad0166))) (q (q (w 0x1d243a5873b052e 0x25d429085790aee 0xfac08684a5094e 0x2ac451286390726) (w 0x206c4098809102a 0x204423f84830ab2 0x2b0441485b1095e 0x206412c879d089e)) (q (w 0x11e44128a231046 0x1a7c2154749820e 0x12bc3a4839f09ae 0x2894411844f0b62) (w 0x9643ce88191562 0x209423c8ac11052 0x12be08384ef1446 0x1cb44c68b3b0ab9))))))) (q (q (q (q (q (q (w 0x1d263a0873d13ae 0x8e43a485af0b51 0x2b40278abf081a 0x2db41ca80791082) (w 0xe4c22a842b085e 0x13bc40884af1882 0x20545588a2509d2 0x288c23f84831582)) (q (w 0x17c43114107820e 0xd5c28089f4895f 0x1d264eb8a5e8c47 0xf7417086890ddd) (w 0x17bc0f785b30b6a 0x9cc2d485ad0bd2 0x1d2c4eb8739148a 0x294c1824a4d8eae))) (q (q (w 0x18942f883170bd2 0x2f6439a4a518c3a 0xf842a18c190726 0x207c1d38815144a) (w 0x294e23f8ab1020e 0x297e25688630965 0x2adc3ba83211895 0x2ad408a8bcd0c1e)) (q (w 0x13645a2882714d2 0x297c25b8a531832 0x15a42b8857303d6 0x289431c88250a86) (w 0x41c40f83a7102a 0x294e55883e707c2 0x24a4420848309e9 0x20545128a5f0056)))) (q (q (q (w 0x2ac41d384331376 0x41c40f8a5318e6 0x2a9e2a1857094eb 0x2ac41d3881514ea) (w 0x2a9a53ac107103e 0x41c40f83a7102a 0x2ab44114b0b9562 0x1a841c9874b07c6)) (q (w 0x15a413c8573079a 0x204456085430472 0x9643ce8815144a 0x2afc40c80791376) (w 0x294c2198a75015a 0x2ac4083881f074e 0x2e6a12ccb0b03d6 0x29d412c847f12de))) (q (q (w 0x2054083881f074e 0x2a1a083cab1144a 0x15a42b8857303d6 0x23b4190854304b3) (w 0x18e426784cd156a 0x2f3455b84b7022a 0x22c41d38b9b12de 0x2d1451281070a2e)) (q (w 0x2bec4dd43e39562 0x15a41e8839307c2 0x2e6c4b783e30a86 0x2ac451283a7168a) (w 0xf8e08385171162 0x25bc25a8afb0855 0x41c28b88b1095a 0x2262267ca251562))))) (q (q (q (q (w 0xc8408a83030596 0x2f3455b8c1911da 0x136455a84b512de 0x289455884cf07c2) (w 0x12b408385171162 0x184c2f988ee8d43 0x145c31c89cb0ed6 0xc8435084b7020e)) (q (w 0x2f3455b8c1911da 0x136455a84b512de 0x23ac25684cf07c2 0x2ac408385171162) (w 0x118c0e244cf944a 0x55c0b787f715b2 0x145c44c88ef1562 0x108c3a944d9820e))) (q (q (w 0x176412f82868d43 0xa8c51545d994b6 0x159c1434a5383ba 0x17645298249158e) (w 0x136455f8769084e 0x256c47486a109ea 0x306424d88ed0be6 0x22c451284b1096e)) (q (w 0xe34475839f072a 0x28a41f18a1b1446 0x2ac426783a91082 0x1366083851711de) (w 0x159e2f9832114dd 0x1afc30e8963172d 0x176653783030be2 0x17c42ae8a7b0bd5)))) (q (q (q (w 0xc5c31286210ae6 0xb2c2b388ed0bb2 0x4542548bcd156e 0x2ad4477889909b2) (w 0xea41ca88411452 0x145c4758ab1099e 0xf8c50d8a23020e 0x1a861ab87f689b3)) (q (w 0x28a627b850f0c6a 0x844537c5db050d 0x17c18782270f16 0x28a427a805700ba) (w 0x17ac15f82cb156e 0x23bc47583a90c72 0x2ac41cf84d907ce 0x29ac0838517144a))) (q (q (w 0x15cc2ae872b13ba 0x286c26783951446 0x13343128bbf07c6 0x8e41438abe94eb) (w 0x143c3fb4a7b845e 0x2a1e0ab815d09ea 0x19942d4862b0691 0x2ad63958acd0e66)) (q (w 0x2b421785db14f5 0x197c55a8239157e 0x286c51285730aba 0x29ee2f88ab107ce) (w 0x2afc3a88c69050d 0x16c43198b1f0f06 0x158a55ac3570c72 0x19944978a3f18de)))))) (q (q (q (q (q (w 0x3257dc7870ef6 0x16bc2ef82290562 0x2ad44748afb0c66 0x17c3fb843506ae) (w 0x13d402b805d02e2 0x187433d85f10c0a 0x286c51183950c72 0x2a1c26688ef07c6)) (q (w 0x2ac426783e714ea 0x136451281070a2e 0x53c08842299582 0x13d4251817105e6) (w 0x157439589dd1452 0x8a42b9861914f6 0xe5431c8a75150e 0xf8c50d8a231582))) (q (q (w 0x13641f388ef0016 0x145c55884cf073e 0x44626684b1020e 0x8d4162857d1579) (w 0xd241a3855d17d2 0xd5c332892f148a 0x28a43fb87870ef6 0x20fc47086390a1e)) (q (w 0x17cc24281070a2e 0x8e40428a88829f 0xa343758abf07ba 0x7ac2ef89e70516) (w 0x15742b185730af6 0x23844578ab1081e 0xa1a114c1070a2e 0x199451f8abf0556)))) (q (q (q (w 0xfdc2d782290e66 0x1ebc57d86350c66 0xd5c55a88e908c6 0x5c402f87f7086a) (w 0x53c27a805700ba 0x2a1c08888ed0be6 0xfc1f388ef1132 0x18e45608a2309b2)) (q (w 0x133c1ca83e31436 0x41c28b88eb1562 0xcc44764111890a 0x158c497876b155e) (w 0xc5418881eb062e 0x2b9a0a7c1070a2e 0x13d436384f70ef6 0x18e415f80f7068e))) (q (q (w 0x136c49b855c8453 0x47436687d312c6 0x2adc1658847068e 0x2b44208229029e) (w 0x23ac1d48395085e 0xf8c50d8a231582 0x22641ab84b1096e 0x4441c983e111de)) (q (w 0x22c451284cf073e 0x53e08385171562 0x2ad42bc85770ccd 0x53c21a842716c2) (w 0xd5c561822f046a 0x20fc47088af0c72 0x288c1f588eb072a 0x23bc2d888991436))))) (q (q (q (q (w 0xe7c08883931582 0x145c4588a25099e 0x53e55883e3020e 0x13d40b8816f1081) (w 0xe4c1f083a917ce 0x2894267839f0222 0x2ac408385171162 0x157442b86328453)) (q (w 0x43447689370be6 0x2c7c55f814f0952 0xe5431c88e90b62 0x286c5118ac111d6) (w 0x1fdc1ab815d07c6 0x44447788990452 0x289455884cf073e 0x211a0a7c1070a2e))) (q (q (w 0x4545e68ab70596 0x17cc47642f3820e 0x1f4c3ae84db0bd6 0x211c1a3811d0d96) (w 0x128e08385170596 0x2cf418a80f709e9 0x15742b1857303d6 0x264c30d859c89b3)) (q (w 0xc5418881ff04fa 0x1ccc3328347057e 0x12c42518ab709b2 0x2afc056884105e6) (w 0x53c22a842f15b2 0x8a43fb815d06ae 0xf844778a231132 0xe7c47581110726)))) (q (q (q (w 0x289426783950752 0x41c28b88b11562 0x16a2088c3e31436 0x1cfc2e7855f04e2) (w 0x53e31c875112c6 0x9da114c9d704e9 0xf8e31c82f38d56 0x2afa251c26f124e)) (q (w 0x115c21a84a3015a 0x306442083e10856 0x1cd42b981eb0056 0x25d403c85690ae2) (w 0x145c4588ab1144a 0x129423f8483020e 0x25d2251c5c70222 0x22c45588a250f0a))) (q (q (w 0x11fc24181070a2e 0x2932267c111094a 0x23bc44c873b0472 0x2742158927086a) (w 0x103c31c803f07ce 0x11e441f88e11562 0x133c55f84a511d6 0x128c50d8a231582)) (q (w 0x41c28b88b10a86 0x31e439d44d98222 0x23ac23c863911de 0x288c5608abf094e) (w 0x22c42a184a31436 0x145c26789270222 0x13bc21544a3820e 0xac05084a3086a)))))))) (q (q (q (q (q (q (q (w 0x120c55884d91082 0x25d403c8111094a 0x145c4588ab1144a 0x444252847f020e) (w 0x128e27781108143 0x133e2158c411335 0x129405088e90946 0x145c4588ab1144a)) (q (w 0x286088847f020e 0x136639d823912fd 0x249c56088ef1132 0xa442080ad157e) (w 0x18e4259843300f2 0x10d405081110906 0x2ac422a88e908ae 0x1482287c1070a2e))) (q (q (w 0x23bc44c89370b62 0x11fc23c8a25021a 0x145c474811111d6 0x2b045118a1b020e) (w 0x143c1d384ab1436 0x284558843508aa 0x2894088847f0726 0x143e08385171162)) (q (w 0x2a7c2f781eb1619 0x1cf44eb875d04f2 0x226411c85a90e82 0x10345608a230b5e) (w 0x1e4056804f157e 0x10bc42084ab1436 0x143c4b8842b1376 0x22c45588a250726)))) (q (q (q (w 0x23ac23f848308f2 0x28408385170222 0x16c411c8a428a1f 0x30b44778899126e) (w 0x2afc56085431622 0xf3422e8841015a 0x10ac47480790052 0xe7c62084b30866)) (q (w 0x22c45588a250a1e 0x11fc24181070a2e 0x13a425180a10222 0xc6453140a18222) (w 0xb2c1838301023e 0x8240d58a950fa6 0xa6c14c856b03d6 0x173439d83db0ae6))) (q (q (w 0x1b0c37a87510836 0x2b9c3c3877b0f06 0x22bc31c84410b62 0x270c03c883f11c2) (w 0xe5406e80a30f5e 0x2c9c54984f7075e 0x2a6444c83570a86 0x5cc27a8be70fee)) (q (w 0x4cc25884b5078a 0x2bc0548ad10906 0x238c05080b504de 0x31ac47441079162) (w 0x126c1c98407020e 0x22c40b984f514fa 0x12d425883c511c6 0x2a456884830266))))) (q (q (q (q (w 0x41e05080af016a 0xa0c1c6825f14b5 0x6ac15584e50bc2 0x1dac37a841b086a) (w 0x162454b8a770c2a 0x1e431c85730aca 0xebc25b83951386 0x4cc25884b5078a)) (q (w 0x2bc0548ad10906 0xf5c05080b504de 0x264c2394111820e 0x28c155829b8bc6) (w 0x4cc25884b5078a 0x2bc0548ad10906 0x11ca22ec0a1016a 0x54c18944a387f2))) (q (q (w 0x159408884e5152a 0x128c1d78c39173a 0xfa41fe838d0146 0x4cc25884b5078a) (w 0x2d40578ad10906 0x44608380a10152 0x18dc0a1817b0195 0xd5c1838301068e)) (q (w 0x2a543e987f70596 0x7ac10481ab0352 0x1cec117828d0506 0x2b344ee874b0b56) (w 0x1bd433786c30cca 0x16c420d86fd0dee 0x2a4c08888e90882 0x41c1eb8b271132)))) (q (q (q (w 0xe541e283af1532 0x4cc24184b50962 0x2bc05a8ad10f5e 0x1e405489c30146) (w 0x32e050826f0c72 0x2bca083c1331601 0x68c630811189e2 0x41c1f28ad10272)) (q (w 0x2bcc63041438142 0x284083817515a2 0x1fda287c4f30196 0x2a641ab85218352) (w 0x1cea333c0a10c33 0xa3415588e90882 0x26cc1a2822f050e 0x18e435f86bb0ea2))) (q (q (w 0x31d436646ab8196 0x8bc47483450882 0xa24145828d0556 0x2c9c355830703d6) (w 0x233c06586391532 0x28409d8a95022a 0x2a4c16581ad0f5e 0x1864050813b152a)) (q (w 0x32c050850f0346 0x3cc0e9450f9132 0x3641558a388c33 0x18742b388ec8d57) (w 0x239463382cb0a7a 0x4ec1d387d31102 0x127c35582890256 0x10044948be70a26)))))) (q (q (q (q (q (w 0x23ac47784ab09ea 0x1cbc57c83c311ce 0x2844dc83e702ea 0x143c06588b111c6) (w 0x282355c1151132 0x4cc35546f78272 0x1cba355c0a10dee 0x26e463080330222)) (q (w 0x1aac0d1817502e6 0x32e28780cb0142 0x12ca088c33109c9 0x1cbc287c4311826) (w 0x18ca355c3a9160e 0xf141d746fd8b72 0x120c39ec4b50962 0x31842798af28f07))) (q (q (w 0x2bc09c81a30006 0x2a0c57347858142 0x2a641ab873b0a02 0x1fd43d688d9089e) (w 0x2c9c0d481ad0556 0x28431c8289051a 0x2c9a420c0cb0a2a 0x18e415588d913ea)) (q (w 0x2840d487f50a02 0x1172423c0cb0a2a 0x17cc46c8a970b12 0x1dec29786d1089e) (w 0xd1436786c71356 0x14044238283045e 0x2a640d487f506ae 0x12c425b83c5075e)))) (q (q (q (w 0x2b443d68483096a 0x210405480a30342 0x145405086390596 0x225c54987850196) (w 0x2b4222ec0cb0a2a 0x2106050817502e6 0x18e40d486230fe9 0xa6c46c46238a2a)) (q (w 0x2a6444b8b270c46 0xf143d683af0aca 0x12c4051827d096e 0x4cc2418107096a) (w 0x32c28a80a1039e 0x28e3c2845d1572 0x18e454b8a671475 0x211463385dc8537))) (q (q (w 0x50c27a84070802 0x272c3b5829b1832 0x234c54982cb060e 0x11740f582fd1572) (w 0x145425384b7022a 0x28c05481a30196 0x50e3c288410142 0xa6e54b84c30535)) (q (w 0x1eac256856516e5 0x2ae41c9847308fe 0x2c442c48c66908b 0xa6c6118845071a) (w 0xb2c18389cb0ed6 0xbf446981431526 0x1f4408a845d03d6 0x28c05481a30256))))) (q (q (q (q (w 0x225c05087851082 0x2b9a0a1c0cb0a2a 0xb2c1ab830714ba 0x147c0d48a930fea) (w 0x1eb40a188d90c46 0x45422e81eb0c72 0x28405180a90346 0x145444b87851082)) (q (w 0x6b446f8b270196 0x28e06585150142 0x126c065c3e909e9 0x15ac30d84e5071a) (w 0xf141d782090626 0x27b424184b50962 0x4ec0d180a9015e 0x150c05080a3152a))) (q (q (w 0x81c63041439572 0x2840ba819f1082 0xc4a22ec0a3152a 0x54c1d7851f8412) (w 0x120c25a84b1078a 0x50c05480af13da 0x2a5409d845d0346 0x263a051c0a10146)) (q (w 0x50e05080a3016a 0x13d420082ab08ed 0x68c14480d90956 0x1cbc57c83c3016a) (w 0x117605080a307ce 0x88c311cbe71515 0x91413d81df03c2 0x12ac563821309ea)))) (q (q (q (w 0x3c05a81a3074e 0xf9c3978af90786 0x50c05080a308ba 0x7440e7828a8287) (w 0xddc1bc872e88bb 0x50c083845c8f0b 0x2840518785016a 0x28405a81a30272)) (q (w 0x13c439741438146 0x117437b83a9160e 0x2d40a1817502e6 0x28e05080a30f0a) (w 0x50e05a81390d55 0x83a088c1530221 0x54e2b48571044e 0x239a107c6c90691))) (q (q (w 0x15c2278c8990472 0x7ac0fa88e5075a 0xb2c18a8a948d57 0x1b241a246f7857e) (w 0x20d2397c2750d93 0xe9c2b848458596 0x215e1ab89b6908f 0x1c7a4bfc3a702a5)) (q (w 0x1b344b185630a7a 0x158a42bc857068e 0x14f4564499b9502 0xb2c42b4a1b8472) (w 0x2ecc25a485783ea 0xe9c42b86e89447 0x20c43768a23072a 0x2ee4388883513da))))))) (q (q (q (q (w 0x55c0b6817502e6 0x215e0fa8a1a82db 0x77c11182250621 0x249a50dcc0b0422) (w 0x288e05180a1035a 0x28960fb81ef14c5 0x2840ce80a302d9 0x1cec38e852e82db)) (q (w 0x28ee29e85e88e3b 0x1e9a521c5011549 0x2fac0b64a4d852e 0x25d20b6c0a1033a) (w 0x29d62548a5d899a 0x28253dc39f0219 0x173a540c16d0346 0x18842b985f11016))) (q (q (w 0xd6c2de8a750c4a 0x1f4c18e83190cb6 0xc5c53b8a810256 0x238445888e30c72) (w 0x146c4778a23107e 0x146e20780a1031a 0x68c08a84f11265 0x5b405081f50a36)) (q (w 0x1fdc51180a310ce 0x5b44c788810352 0x28cc481451b8142 0xd6434c86549017) (w 0x17c436886350486 0x16f403e84b70c3a 0x14bc2a585730af2 0x2ab439d85d104ee)))) (q (q (w 0x1d444df89ab13ba 0x72435f86c10d76 0x113c31c8933060a 0x1b4c1cd493383ea) (w 0x16ec04086d386de 0x2e2c1f186610a9a 0x188431285f10ae6 0x18e425b84c10976)) (w 0x3e3889e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(18,109962371203209),(19,109412682498185),(24,14497235079),(47,114363102093451),(59,914325292021031050),(65,100949106390483070995275783),(80,15033679967),(81,15033819231),(101,8117513261617339646090),(117,11677712430),(119,534854176828931903333271257224),(131,10671513742),(134,75264487744119319828267208),(136,8265118742702674354359),(137,15235342503),(150,127008090218643),(161,1026934526239301767),(167,8620303888645783627377463232553007),(169,8523413684433464967302),(180,6715331001493094449206),(181,123615100291544634567647238),(182,1008920126387503199),(215,8301953677456122576942),(231,873790146729820294),(232,873792345753075846),(233,873796743799586950),(234,124804368777350),(235,14905419600110310195234),(236,873793445264703622),(237,873797843311214726),(244,107214464712872),(253,10847144907794660253702),(254,10847144912192706764806),(256,571997214079711165617330774162),(263,1364623676401860634),(264,1035923583082487942),(265,1035927981128999046),(266,1035927981531652230),(274,12081062034),(276,1950085030084952078),(285,2170465435547780508135207559380998),(287,118761350357193),(288,10994736874783114616842),(289,10994736881380184383498),(291,11678351531),(292,11544125578),(293,11678343306),(300,4685796227187843842207020426387478),(333,62478746394132153532508573026025398297),(360,11289920813158069854226),(361,11289920815357093109778),(363,12215287987),(364,16443408564),(371,124523639335178673135697940),(377,316946806048744545341571121166),(415,106390195001530327535157327),(430,1612416766616059942),(447,14794739153262386675778),(459,12617973809),(461,1468216364308684806),(462,1468229558448218118),(464,1121523315976560841),(469,1040445877024571527),(471,1035941177416278150),(480,127243279833567804797796360),(484,1121528813870252208),(492,12348530737),(494,1486230763086635018),(495,1486246156249423882),(497,1526503255267916646590881788388472273637237502960665305105),(500,113263389532298),(516,8154384215269987958920),(523,1247046469598402444111371694857565554346160134192789567779444947017800),(524,827043686533885356516693344326),(558,7158124910807975280774),(563,4722888963654916227154),(574,185823102918674),(588,990909029567119509),(593,8265082710607321956496),(599,1121523865061097589),(612,297135835857880420980431011864),(615,72846193301955953345216706),(620,2596457948433337526999429979430926),(625,9187505488733100589209),(632,123151745146923),(647,68916557176389704973729934),(653,67707483490039025944494175),(655,1040432681274695830),(656,123155973406748),(671,194620672491619),(672,194621209362531),(673,1859778),(674,136355079839911),(685,106390195001530327535124559),(691,309521584070580931213920509974),(694,1044962122311188519),(705,7627077366491404415415201427030088),(706,13282196222757367775272),(707,13282196226605859799080),(709,132506654998729),(717,1080992019110232232),(718,1117020816129196200),(719,1117024664621220008),(720,127008761258150),(721,20106865613482366968483541180318138385),(735,13429788193594314162220),(737,16108069036),(738,130307430523052),(748,41376602654037237796312228496555786262),(767,14020088512500382261301),(768,13724918087124272185396),(769,13724936103172250435636),(771,16645005492),(772,1026940026280878283),(780,873796744135131270),(785,564567458445238542594584477868),(788,127007485812883),(797,28455207006),(804,14905550244087023403104),(805,14351864145614343323654),(806,14057252220474607173720),(807,14499438098204019736582),(808,55011991501149145550733358),(809,14647012050793696149510),(810,14315123789751604543522),(811,14942159955973048975366),(812,15089733908562725388294),(813,15089887040847405711394),(814,2332742054721694262400277683683342),(815,75264635363109006095352008),(816,279805884750263087619675389990),(817,3514655),(818,3547451),(819,8265069139328051421243),(821,3481873),(822,3514641),(823,3547409),(825,3449113),(827,3416349),(828,3514653),(829,1121523865866707160),(830,3023135),(834,576512431430516750),(835,3547423),(836,14647165183078376472610),(837,14794739135668052885538),(838,14499591248083033849922),(839,28992077918),(840,4722911482202540408888),(843,3350823),(844,3186987),(847,1121521666038046921),(848,8264843975289668608059),(851,20335034462),(853,68312573557610300194545703),(857,11326598117525976858630),(858,3350835),(859,3187043),(860,8412728724089973891266),(862,4722789852024635015190),(865,3547447),(867,3383611),(868,1364623676401926186),(872,114852565071879088449740829),(873,30226244894692669781499910),(874,80273610948675),(875,3219787),(876,2028448957264014187361744988487686),(877,14647165200672710262850),(878,3318091),(879,14942313105852063088706),(880,711649014735487006),(881,15052993570294320398402),(884,1035908187906162790),(885,3187019),(886,80273610948722),(888,1080944184179867760),(890,3383631),(891,554659403404555152201276153907),(892,12212041833064035336198),(893,3514703),(894,114852675792886373519163437),(897,3187027),(900,3121523),(902,307039356319737415769300418588),(904,702641815480746012),(905,1116972981198831736),(908,13208413748962376736809),(910,2596457948433337603578768271212592),(911,80273610948714),(913,125903880405126),(916,3023207),(918,3449191),(919,18136064235226508149735438),(922,74962256293719262833090758),(924,3383659),(925,111225898334040836727767088),(926,1035943376841785478),(927,3481963),(931,13466573562360965169186),(932,1950150451093954574),(936,3481969),(937,74962293182703809416749256),(938,111225898279994892151955529),(940,2535588437305806314868764947439645),(941,3039535),(942,3449203),(948,74962293182703809416757448),(951,106390195037559124419805209),(952,68915929865480813025755282),(955,1085489020191482032),(956,20106703344301110340738612848971055138),(958,25569525854),(959,1035943925054292115),(961,1035941174060408966),(962,113812541137055),(964,576514084926357584),(965,8855486620552901755047),(966,4722929496601989464156),(967,28186771550),(968,38690238422652149052342320),(969,576512431430483982),(970,34155622747824186154237969),(971,28412671679812289127727118),(976,101167352037427),(981,132506722107596),(994,684627416971264024),(1012,15200693644017212915800),(1017,16443449524),(1029,15369437304),(1030,1121523865128206516),(1045,316946806196395084416431816721),(1046,783706608773414958),(1048,819735405792378934),(1050,80273610948666),(1051,940873120095347694268727517276),(1052,16443408573),(1054,927821796849270862),(1056,1008919576631623775),(1058,5387070839946763231283),(1059,127008761307302),(1061,1486230763086635051),(1063,828762948696940713),(1065,1121523863249158325),(1067,284758551601656718154589921306),(1069,98967590600828),(1073,950366185211486346),(1074,114852675792881974466011165),(1114,14094090311),(1116,14497136663),(1171,8264925050529462878257),(1172,1026942225639678146),(1173,113813011112078),(1174,11142049619144025038865),(1175,3383655),(1176,3383583),(1177,186335339981716115085967977987150165305438618893074449),(1178,2941231),(1179,9150621011627119288416),(1180,9150621011629736509529),(1181,9150666047626010296409),(1182,932357836364963985),(1183,3449209),(1184,3088753),(1185,9150593986187708997784),(1186,2596448045819016524291616008224782),(1187,13909421545661928276056),(1188,13872496542763753201752),(1189,38689205292379182997913622),(1190,1589822347588845582),(1191,27717009502),(1192,3088695),(1193,38690238458685344117882936),(1194,23690477662),(1195,576514084926324816),(1196,316949223900487379383126261798),(1197,36574286196931022469922886),(1198,8855473062466563088465),(1199,8855148803293056737310),(1200,2028448957264014187371642338213922),(1201,3481959),(1202,1914086473058533414),(1203,1697913690944749606),(1204,8486326530506415587462),(1205,25301090398),(1206,100617260548153),(1207,68916778550831587394076811),(1208,118761216139399),(1209,16443138194),(1210,68916778559838786648817806),(1211,2547999),(1212,24764219486),(1213,8412670175645416308881),(1214,11142297321521979711530),(1215,8523413689381267292294),(1216,28723642462),(1217,19261292638),(1218,2482463),(1219,101167351095319),(1220,12987016787982040104977),(1221,11142315338119512449038),(1222,91280319559469721832374286),(1223,100615985512590),(1224,932332543839166510),(1225,132506722082992),(1226,14027399318),(1227,905332938186752167),(1228,309521583996834513706021339174),(1229,1418690514047778854),(1230,72846267160992591470190726),(1231,1364642366220353550),(1232,10551974489564368805902),(1233,1121528814205984944),(1234,1044962122311065775),(1235,136904768422041),(1236,106692426510490375906099260),(1237,3514721),(1238,3481935),(1239,3449143),(1240,316941969976585266137321914390),(1241,3416379),(1242,2580767),(1243,80273610948732),(1244,1008886590141939808),(1245,127007553347786),(1246,576512431430516758),(1247,3481903),(1248,67705712620638843091812430),(1249,8264857495984155508782),(1250,1396217593001721878),(1251,1085491219147604166),(1252,107212988186779),(1253,3383607),(1254,316949224343213723158590046230),(1255,10588949044705714552854),(1256,1292563883072208918),(1257,1035929630799093894),(1258,4722789847626051534862),(1259,3547439),(1260,792729753295634571),(1261,1040432131183337622),(1262,3416445),(1263,136905573728409),(1264,8117499748616078811278),(1265,98967925784622),(1266,932341891634380959),(1267,14315123807345938333762),(1268,1589797059895279630),(1269,14496743571),(1270,824241204979908742),(1271,1597590),(1272,932341340804694166),(1273,132503769120943),(1274,2596457948433337603578768271048721),(1275,86870076629022),(1276,1400636528287465486),(1277,1121524408642306150),(1278,127007553347726),(1279,1950075682826665998),(1280,1116990023025008686),(1281,97315101474862),(1282,16616790161817110524716516138742308874),(1283,2951834874649078087697),(1284,136354475286653),(1285,136905573990457),(1286,131951596937240),(1287,136904768757944),(1288,62871780463815627174445190),(1289,927837191353917486),(1290,15503745190),(1291,8892344067255361183910),(1292,1117005967889727583),(1293,8486326528305781686406),(1294,711631969956159518),(1295,86868331618334),(1296,1008869545362612320),(1298,17115838850114959986196219847254360074),(1299,28411527860064937010446350),(1300,7707870313326245034676252033417275),(1301,74962293209726508034556072),(1302,13872496542762679066649),(1303,100617059377294),(1304,1035914786183626779),(1305,16711983288),(1306,132505715417264),(1307,72543814295617704243101838),(1308,1080987070167130256),(1309,13651113095330943262802),(1310,309521584070648513799190675530),(1311,94905289007684416478355482),(1312,1116994424628682904),(1313,2596457948433337603560623577473050),(1314,3383667),(1315,132506721845357),(1316,1085469226834428073),(1317,284758551601710759150759493654),(1318,648580472641036335),(1319,3122240455364105195389349438561857214248787978),(1320,5050894460773731803735194545209366),(1321,74962293209726508034547885),(1322,15200693644016407478328),(1323,113812742193233),(1324,1062963873080803434),(1325,15906472108),(1326,75264044963703209563013262),(1327,972886384183664778),(1328,16616688732438838669006218255830958086),(1329,2028404384168011861222355525255174),(1330,644057631560024080),(1331,9150593980132542062647),(1332,1116979576859156510),(1333,3416435),(1334,3088755),(1335,8892380097151891751054),(1336,132506990542897),(1337,11142315338119445266446),(1339,9150593954294085918775),(1340,35063091961344202671177750),(1341,616566683599825468033165025479),(1342,1026942225169916054),(1343,1630414672786972770),(1345,3121521),(1346,13651153631026661179442),(1348,32342381569822541354450958),(1349,828761299295240348),(1350,8892159404827030659228),(1351,132503500562588),(1352,1116988373153439787),(1353,123159127670879),(1354,1008919578443243574),(1355,1117015866715603039),(1356,123159127752799),(1357,8892357580805304344770),(1358,11585073224686030372890),(1359,11142297321521912561678),(1360,87421510336535),(1361,13208332681418425950255),(1362,2596457948433337581042625440620570),(1363,127006882152614),(1364,14020592919508079771708),(1365,111225898279992692725637137),(1366,111225344837134236367839249),(1367,113643491664804369251631160),(1369,111225898279992692725645329),(1372,123159128334431),(1373,36572035410387666129330190),(1377,32644945174212514352021530),(1378,103915594293390),(1379,8486322025257252274310),(1381,11585073225236054728730),(1382,3416427),(1383,2974007),(1385,1950091627960090666),(1386,123159127515194),(1387,1035951073422786655),(1389,30226244917210667918311442),(1390,1121528813870399695),(1391,927808051544481870),(1392,1085491220020134095),(1393,8412728722990328021142),(1394,1396207697464320022),(1395,114852675792884724251983932),(1396,101167351906355),(1397,63144374267366975972841018894749884426),(1398,123708951306390),(1399,127007486197902),(1400,8412728729038313029826),(1401,14094229639),(1402,8412710712439907877058),(1403,873790146729861258),(1406,14496882823),(1407,14094508182),(1409,74962293209726508034818248),(1410,1026944424662892738),(1411,115462613680263),(1412,9187505493132019597506),(1415,116009148268686),(1416,1121523865866666196),(1417,1026944424931295426),(1418,2535600816706199168671513938681885),(1419,316946806048821131826755403793),(1420,136903694680169),(1421,8892357587952331268290),(1422,136904768684244),(1423,309517654766519280688571850778),(1424,136905573728361),(1425,136905573081145),(1426,7261870236196289693586831184281622),(1427,123159127605343),(1428,1008919577906372654),(1429,6715398548333900587023),(1430,828762948898046099),(1431,576514084926357592),(1432,28411823044005510452002830),(1433,136904768684201),(1434,9003002016999626956948),(1435,13356005721448725102666),(1436,132505111232617),(1438,1085495068847743184),(1439,72846525415409622799892653),(1440,596757225045783636285458874541),(1441,10551960980964509982742),(1442,127007687565462),(1443,62871780463815627778539664),(1444,1292563883072307222),(1445,111225898279994892219064399),(1446,1085494518957400233),(1447,106390194929471083827028041),(1448,1035925232752582790),(1449,27918336094),(1450,4722929486155689426973),(1451,15200693646216236204092),(1452,123709823844433),(1453,932332544376094859),(1454,121510532047046),(1455,1049453076279804105),(1456,316946806196426614562297086022),(1457,4722789854223926706202),(1458,4722789853673566847002),(1459,2596448045819939095722619451408464),(1461,127008089751687),(1462,114363102478471),(1464,1085491219147604103),(1465,8486475166888452751554),(1466,14094483545),(1467,75264635363109006095425736),(1468,136904298954960),(1469,38690090862213657397018712),(1470,8486331036855090659496),(1471,130307229155533),(1472,1013427025824710702),(1473,13208413754460270772294),(1474,950360688727310483),(1475,1121523315976634537),(1476,1044962122311065769),(1478,1121530463808970968),(1480,75264118786709951224545474),(1481,8412670172896100368519),(1482,828762947153215635),(1484,13873000952519625441368),(1485,127008090243279),(1487,1612380482799722594),(1488,4722789864667407892497),(1489,10551960991959626235921),(1490,827009234103651465859982557263),(1491,1666466560019808338),(1492,136905573990583),(1493,13318999627365622546498),(1494,132505111461993),(1495,8486475168537720193218),(1496,596756620472206877527794843842),(1498,1765467133854670854),(1499,20771479616325677961960456857401491490),(1501,4722875449008146071632),(1502,911162559152462534475478999119),(1504,136903694131257),(1505,940909693458729988909940834361),(1506,75264524642111067545862318),(1507,136904768684215),(1508,316950433269073898775002087484),(1509,14496194631),(1511,127008760471591),(1512,1630361895557636173),(1513,4722875442960161013839),(1514,931042135440921994812029796393),(1515,213862662848611),(1516,132506655146185),(1517,114852675792889122835365948),(1518,1666447868389384242),(1519,136904701657289),(1520,106390195055573523063504925),(1521,132506990485680),(1522,132506722107537),(1523,1026942224498704541),(1524,13652112894998512156756),(1526,8412566572510404124811),(1527,136904768422005),(1528,127008089825415),(1529,118760544657543),(1530,12212194982943049449538),(1531,995414278865019078),(1532,136901815623856),(1533,75264192600716640590938286),(1534,95668182302736),(1535,10551960978765486702617),(1536,990911228590743706),(1537,4722875446808451612720),(1538,316950432973853928303419154461),(1539,95668182302748),(1540,8560329705972183711912),(1541,100616455241874),(1542,1040432129908031623),(1543,68009752131211540445847696),(1544,136904701452438),(1546,136905574121529),(1547,75264524651118265860980930),(1548,1121521666105114818),(1549,28411823044005510452027406),(1550,127008090022023),(1552,8412647649397116616839),(1553,1121528813668991177),(1554,12987485179385918242908),(1555,4722875442960160981071),(1556,136904768684185),(1557,114363101438023),(1558,127558852821199),(1559,7261617683733005163319876708532270),(1560,1121515068766748853),(1561,9187564044322335940742),(1562,921139219441970303187357958226),(1563,118761350160531),(1565,1121528813870244045),(1566,977397131576467658),(1567,1950091627960025114),(1568,132505044336841),(1569,132506722107595),(1570,113812742193227),(1572,8117513262163739984015),(1574,69823804947928685181386896),(1575,20771641885508748347590385332159676450),(1576,75264044999737504878420162),(1577,1121528813870399686),(1578,851280396406726710),(1579,1121528813870170278),(1580,1085463728873414798),(1581,1085463729074946190),(1582,932356186829086859),(1583,896312544523829383),(1584,96218408665226),(1585,792729753228722314),(1586,936862535235526815),(1587,1049465169229701254),(1590,96218677100583),(1597,5829873757557658968094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2261234,get4 s2261234 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2261234 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a642f886d10485 0x15cc2de86550c3e 0x17440e4807d0a96 0x27741398277155a) (w 0x1c6c38b89d70ea2 0xf8c297871d0e42 0x24cc18b831d0632 0x90e227863903ea)) (q (w 0x277431b835710bd 0x16c439d871b8e9a 0x103c31c824310de 0x12dc30e4243889e) (w 0xd5c3ac89f50be2 0x17342b9885f0c72 0x16c4439853d0e36 0x18e4121829710de))) (q (q (w 0x90e22781150146 0x1d5c1f186c31389 0x6a43ff873b0e3a 0x90c60381f5052e) (w 0x103c0518639089e 0x1e9a121c0a1022a 0xb3450243e38472 0x158c148829505ba)) (q (w 0x9cc13c8307060a 0x2b3435186bb0e56 0x1ee429e83e30b52 0x5401f87b50b62) (w 0x6b43d487b10f3e 0x90c5fe83e383ea 0x4e409981150146 0x15cc2af42438142)))) (q (q (q (w 0x12dc18b892f0c4a 0x1c74499853d0e96 0x113c14b87db0e76 0x1f7c0d483e30f7e) (w 0x18e412187c703ea 0x4ac09981150146 0x1c42121c0a10272 0x14044f083e70352)) (q (w 0x4cc28d824309ee 0x2840b681a30272 0xe7c20084768487 0x6b41f1c433085e) (w 0x1c6e1f389e10a37 0x4e409985c7136e 0x1c76050816d0346 0x4cc2e3871b0e25))) (q (q (w 0x2840b681a30272 0x2782121c71d0486 0x168c00a471d87c6 0xf9c41687c50e3e) (w 0x171c05181ad0e3a 0x4e40958133022a 0x90c050816d0346 0x4e438d88308487)) (q (w 0x263c12185c70266 0x5b40d180a102da 0x29ac2f642438142 0x1c6e4eb82728b47) (w 0x23ca38ec2cb0601 0x1e7e2a88553185a 0x2bbc0a983e703a9 0x171c28d47a9874e))))) (q (q (q (q (w 0x1ea437483e713c2 0x41c09c80a3131e 0x5b405082430346 0x2bbc2878b448487) (w 0x12944ba450f874e 0x1be41ee49338926 0x15be1d3856e8df3 0x5b44f0851b0141)) (q (w 0xb2c4cd83448a37 0x248454883570a7a 0x28a24cdc925122e 0x1dbc47788eb0be6) (w 0x1b0435d89ab13ba 0x13dc31c8321060a 0x288e4cd890e940b 0xd5c11c82cb0689))) (q (q (w 0x21b44888909121a 0x1aec4b189b30ac2 0xc5c2b983050d7e 0x288e51186210c3a) (w 0x176631083170bb1 0x1ffc402853d0596 0x281451187fd1006 0x229a502c49f0146)) (q (w 0xc143b783170c42 0x1ccc39886c31356 0x2294450853d0ac6 0x127c5028899113e) (w 0x13dc31c899d17ce 0x267621a8377072a 0x91c289818900c5 0x62605181e50722)))) (q (q (q (w 0x1efc29e8b151445 0x1f2c3ef87e30fb6 0x45428d899d0fb2 0x4cc09c87a90256) (w 0x13dc05080a3131e 0x127c5f384a9072a 0xe7c21784010726 0x5b44f0843306ee)) (q (w 0x39c1628a628a37 0xd1414782930102 0x19941398279147e 0x1e942b1873313ae) (w 0x118c11c853d06ae 0x21e444688910fda 0x217444588871112 0x146c417887b1106))) (q (q (w 0x263c09981390f52 0x6245f3803f072a 0x28c121842f0802 0xe7c0b689e10142) (w 0x298a121c43306ee 0x16a407382c50b72 0x19945668a3f068a 0xd5c11c87330e56)) (q (w 0x223c4d4876e933b 0x26742ae85730cf6 0x7dc0f7853d06ae 0x21e444688910fda) (w 0x217444387c91112 0x18e4440887b1106 0x7be0e384f70146 0xb2c2b385d910e9)))))) (q (q (q (q (q (w 0x21bc43988770a7a 0x243a2b3c1f50f8e 0x26bc3b783031416 0xd1436786cb1356) (w 0x1ff411c82cb06ae 0x1f644888909121a 0x18e42b388e510da 0x7d444f45678146)) (q (w 0x90c0f7856710be 0x6245f38393093e 0x1ea40958115007e 0x28c4c781330272) (w 0xddc1ca84f70142 0x10d421984a9073e 0x5b44f0842f0802 0x1ba40fa851a8313))) (q (q (w 0x62441688310e46 0x263c09981390f52 0x62605180a102da 0xb2c2d68acf060d) (w 0x1bb411c81f50a7a 0x20c438f86e9106a 0x6241eb83e7105a 0x45409981390f52)) (q (w 0x284051816d131e 0x5b6050816d0346 0x626469851511c5 0x7be1e883c70965) (w 0x1aac1d6865d15ad 0x2c9c5498543096a 0x2ca455c808909e6 0x233c44c88410146)))) (q (q (q (w 0x90c0d687ae8487 0x2840b681a30142 0x13cc5798c0a8487 0x21041218a950a37) (w 0x90e0b680a10346 0x5b40d1851b1081 0x215c56b451b8142 0x2a4c25a8395075a)) (q (w 0x28c59484f3164e 0x146c54a884102ae 0x68c1218515112e 0x284083816d0142) (w 0x1f4428a87d28487 0x159e0fa8a4a8a37 0x17b22ecc3650c41 0x26bc3ae83031782))) (q (q (w 0xd5c28a87f48d57 0x54c56b46678cce 0x2ca423c84ab0ace 0x2c9c09c81150146) (w 0x2b541658ab90a86 0x90c09d8a951526 0xc0a2b3c16d0142 0x1b1c4d7877b1786)) (q (w 0x13dc33383450d96 0x2840d4863909ea 0x23a428a88d88ccf 0x173c18b83d88e47) (w 0x19943a58303068a 0x16ac3a087390d86 0x199c1eb87230b62 0x18e45e28bfb0ae6))))) (q (q (q (q (w 0x28c59482390312 0x2a5454982cb1532 0xd1414d86a087b3 0x1aec4e589b30ed6) (w 0xb2c0d48a670606 0x12a41ec429b8142 0x150c0ce813902a6 0x8e414d85671572)) (q (w 0x2a640518b29164e 0x4ac28d8ad51526 0x454050813b152a 0xd12095c16d0486) (w 0x26cc2d4819d8c56 0x29e435f86bb0e7e 0x2b5c0fa853d060e 0x2a6416582390256))) (q (q (w 0x2a5456a8b271526 0x2ca412181150276 0x4ae05180a102da 0x6a43fa85150fed) (w 0x17920b6c0a106ae 0x12c454b861b14fa 0x17cc18984f50e46 0xf5c2d785b108f2)) (q (w 0x17bc2f5828d03d6 0x9d413c85ad0b52 0x1b2c4df873f0eba 0x67c03c83450d9a) (w 0x624050812b0342 0x5b40518b290472 0x1bdc01589688487 0x6840518243057e)))) (q (q (q (w 0x2b5c29e80a10256 0x2a7c16586c88487 0x8e40b68243152a 0x28c594812b00f2) (w 0x2a645498ad515ae 0xac6054243964e 0x1b2413c429b9436 0x146e02c824a87b3)) (q (w 0x159e015802d0ae1 0x2a5c49f85f30c21 0x15cc2c48a670d96 0x1bdc2b58a95068a) (w 0x2840d086391816 0x199e56a816d1526 0x342f98aa904d9 0xda41948365152e))) (q (q (w 0x2a5410283110662 0x27741a282bf0596 0x7ac13c86a31366 0x2ec005804f0cce) (w 0x5b411c851b0ace 0x2b545938a930a86 0x1e431c81ad1532 0x28409581a113de)) (q (w 0x90c0c480a31652 0x1ebc28a87ac809f 0x27bc2a1856682db 0x113c22089c08313) (w 0x2c9c26c8a988a37 0x5b414b851b15aa 0x18e4001800b0132 0x2ca409580790142))))))) (q (q (q (q (q (q (w 0x13e02787230146 0x6840c481ad0175 0x90c05180a10256 0x8a4399404f809e) (w 0x1c441ab83448133 0x2a7c35181a91366 0x1bb44db82cb0472 0x20c4374871f106a)) (q (w 0x68403c89ed1322 0x4ac02780b10156 0x113c48d416d8142 0x1ee459e852f0313) (w 0x14f42b988ff11d6 0x1cb44d585630ac2 0x8e454f86a50d52 0x13c05280790c72))) (q (q (w 0x7d427b80a10256 0x17c4591899a8453 0x1b445ed83010ac2 0x1a944ee89af0e5a) (w 0xd5c16586390d46 0xa3414b8a588487 0x101c3ff824304ee 0x1ed448c839317ce)) (q (w 0x8a447b891511ce 0x6844f780790146 0x284095804f014a 0x228a114c1f509ee) (w 0x9dc14682970bc2 0x101c2b1873313ae 0x299445283930a7a 0x7d4114889d1142)))) (q (q (q (w 0x6844f78079031a 0x13c20780a10256 0x17bc2258ada8453 0x1cac4d58a6b0a5e) (w 0x2cf42b98c2f0e62 0xd5c2fc89f510e2 0xb2c1f587eb0eb2 0x1e8c1c98be70a7a)) (q (w 0x217c437887310ee 0x21a4430886710d6 0x27bc05186390452 0x4ac02780a50342) (w 0x8a627584f70142 0x27d43978a711215 0xb2c20387fd06ae 0x24341c98be70472))) (q (q (w 0x227c3d989091222 0x8a43cf88e510da 0x27bc03c80a30c72 0x126c27b80dd014a) (w 0xe7c1ca819f1892 0x12dc02784b5084e 0x6840b684830962 0x1572114c0a10256)) (q (w 0x17842b9828d0132 0xd5c4fa888b167a 0x8e429e84070fda 0x2234440839317ce) (w 0x221c444889110f2 0x18e4442885d0f4a 0x2944f780790146 0x67c624849b09ee))))) (q (q (q (q (w 0x12d4213839f072a 0x120c25884b7009e 0x28409581a102da 0x44418940998452) (w 0x12c424d839f0132 0x67c2418c49096a 0x284095804f0342 0xe5c13b409982da)) (q (w 0x2641d38aa6814b 0x4ac02781a113de 0x88431140998142 0xb540ee81e10446) (w 0x854108839f12d2 0x120c5a28c49096a 0x2ac0588099039e 0x67c0d089ef009e))) (q (q (w 0x13e05180a10256 0x9cc1a281eb0f41 0x186204cc9d70cca 0x286189830f026e) (w 0x116c3d583c70861 0x4462c4856a8147 0x4ae14681eb04e5 0x77c0ee82211515)) (q (w 0xc4418781370422 0x85621a8b3882db 0x8a616083510689 0x1142058c0b10755) (w 0x18ca121c68d0e02 0x1a453143ab8b62 0x14f42f5406980ce 0x22404a879c88b7)))) (q (q (q (w 0x205c04287ac8a37 0x284c075452f8a36 0x199e269804e8c47 0x9e2350c4410ba5) (w 0x2543c946c98d4e 0x1b460fa89d48d97 0x1fd22adc6470ab5 0x1bde44b881702ba)) (q (w 0x228c411815d1001 0x1cbe0ae87f68e47 0x1732398c5010a51 0x191c5a547398c7e) (w 0x1dbe569868e8eb3 0x1bb23d0c2a90f71 0x1e8e47f800d000e 0x1ea615282a1000d))) (q (q (w 0x1f1e15282a10ee1 0x1c0e881cf0505 0x2bda3f5c1e9001a 0x20b6143828300ae) (w 0x1b823f5c0110fd5 0x4440e8007001a 0x100c52d4841903a 0x184a42fc5df0bc6)) (q (w 0x2d41084867928e 0x113c46c48698056 0x115c60c486b887e 0x201426187be90db) (w 0x21c60f7859c90df 0x1a24a3cb1b0bc5 0x109c25a4069806e 0x4e405781a29323)))))) (q (q (q (q (q (w 0x266e52385a88273 0xc524cec13b13d9 0x2b7c46d49a9840e 0x1ef42f987b89383) (w 0x278629e88869397 0x4fa4fac5b11041 0xa22502c4b10062 0x288e2b38a0b8416)) (q (w 0x28a6014802f0511 0x187c31083d10f15 0xe243c586249497 0x296652582d9093a) (w 0x173a532c38d08e5 0x2c6c2c54a678aea 0xa1a2c5c3890702 0x16545994a7180f2))) (q (q (w 0x29e658d853894eb 0xe4a53ec43512ad 0x125c35c446d88da 0x18fc2d88bba9503) (w 0x2a4e11c85a8950f 0xe601c803712c1 0x282447786451249 0x2a56198830e9413)) (q (w 0x259629e89650c75 0x28aa54bc3cd0b3d 0x1f0254cc1e504d2 0x3ec1124a9f8986) (w 0x166a556c2ef154f 0x11d2537c3cd14de 0x73a558c389071a 0x12c255ac17302ea)))) (q (q (q (w 0xcc45d48311155a 0x2ae6177830e956f 0x18ca55ec1350dc1 0xf9427a4abf8e12) (w 0xf1c5b94ac18a16 0x3ec4f64ac9895a 0x4e425883110152 0x73a568c13b131e)) (q (w 0x1641414ad5801a 0xc3c079822495af 0x109c1d74ad98626 0x1f942278be095b7) (w 0x2b7e0de81b50f3a 0x2bde110812f0625 0x14ba56bcad70511 0x210257cc45f08de))) (q (q (w 0x28a57dc339066e 0x165442f40a3870e 0x12b41e386249603 0x222c21e887e9617) (w 0x2c5604a887e961b 0x3fc15f85f105f5 0x27740c083470c6a 0x2c8e1ab86771366)) (q (w 0x13a2a1c37d0a85 0xdec4314b278362 0x2ca624f883890c7 0x171202ac05500ed) (w 0x154c3c540778aaa 0x1cee31f873a8b8b 0x2f6a3b8c0110ee1 0x18fc573478b8c7a))))) (q (q (q (q (w 0x26a609e89a895cf 0x308a59cc5191745 0x13c0754b3b8716 0xcfe323833e9697) (w 0x3032585c4d71615 0x191c5de4b69800a 0x2a9631f8aa496df 0x24ca521c6471485)) (q (w 0x28cc525493386f6 0x2c060ee8b009497 0x254a5bdc64316f5 0x7945a049538c7a) (w 0x1e5628c87949683 0x2eda5c5c64317a9 0x191c4154b8f8a9a 0x2e5e2a58c4e9057))) (q (q (w 0x30824b7c00f12dd 0x71c5124b9d8012 0x1de62a58778944b 0x156a56fc64715bd) (w 0xc05f455b8a2a 0x7a43b840bd817a 0x1d563238754817f 0x20da19fc515067d)) (q (w 0x79452947718c86 0x294e3208c04906f 0x136256fc1ab15bd 0x19a404b44d98c7e) (w 0x81c60540978ca6 0xc00281768cd3 0x2ece30d85de9747 0x157a5dbc0791541)))) (q (q (q (w 0x29041b54bb98a7a 0x2ef62b28c669777 0x26ac2944bbf8066 0x10fc3de4bc18a02) (w 0x10fc3fa4bc391be 0x97c1244bc58f36 0x2f325eac061179b 0xdaa5edc28315ae)) (q (w 0xe1c52d4be18652 0x2fee0988b2c97d7 0x2ff611280050421 0x301e1758c0595b2) (w 0x30362a985550bbd 0x28aa609c99508e5 0xc4a60fc20903fe 0x2fac2ce4c218052))) (q (q (w 0x308e1048a4a97d7 0x30be00681e9039d 0x167a61cc05d1059 0x12d22cfc56b0b42) (w 0x70c3ce45a181f6 0x10f42208c479032 0x24442ba89249897 0x31a655a898e989f)) (q (w 0xe3424a84750a71 0x29c2184c6b8712 0x19545eb85a898df 0x31c62a1856897af) (w 0x73a639c5890c3d 0x117263ac0a1040e 0x233a63bc131026e 0x1b8263cc7af0882)))))))) (q (q (q (q (q (q (q (w 0xc4263ec0b3015a 0x2f1a63fc61f05de 0x15d44904c8189a6 0x15d448b4c83921a) (w 0x4422e4c859212 0xa940f487a9001a 0x443744c878542 0xa9415087a9001a)) (q (w 0x3400887128f53 0x2e52644c903000e 0x31d463b89f10262 0x1eaa63ac785016a) (w 0x4fa63bc5dd0816 0xd344f94c8b81e2 0x323e24b8ac8991b 0x3246231845f0389))) (q (q (w 0x324e14485450861 0x1f9264ac12f0621 0x10fc280879d036e 0x23fc2f98906992f) (w 0x17cc3d14c999206 0x340088713136e 0x9b264dcc99000e 0x440ea407580ea)) (q (w 0x32762a88007001a 0x73a64fc2090b3d 0x7a40068ca18022 0x329624b82d89947) (w 0x329e48f85f31235 0x2c12654c5f3111d 0xa941b54cab87c2 0x127c0864cad8672)))) (q (q (q (w 0x166c1e68b5e995f 0x32c62ba861096bf 0x1962659c0330861 0x19620acc15b02b2) (w 0x2a0c39d4cb58236 0x32de0da87c09507 0x4d41884cb98fca 0x32f625b8bc69977)) (q (w 0x12d44f783c515e9 0x26a455e4af58962 0x2af60158c209353 0x1e72610c5c10bc1) (w 0x2fac42f4cbf852e 0x3306104830e97d7 0x330e02c8061085d 0x331631e877d0f15))) (q (q (w 0x331e50f85750abd 0x1654406c80d178d 0x187c3f986249993 0x333619c85911997) (w 0x17aa667c2cb0605 0x125c0184abf957e 0x9d23f9c7f305b2 0x2d4649420f841e)) (q (w 0x3400887c49927 0x33463eb80070fae 0x4400680070e3d 0x1c0e84cd391ee) (w 0x1c41e41d18022 0x33564698011001a 0x335e46a81f510fd 0x9ca66cc5891811))))) (q (q (q (q (w 0x262a3adc5eb0eb6 0x15cc5f74cdb93ae 0xdec1bb84ac97df 0x2a4c567830099bb) (w 0x2b3e165853d03ea 0x161c1f884891755 0x17bc2f583b7043a 0x9cc2af85630b5a)) (q (w 0x26fc29e8239159e 0x29ac35f873f12c6 0x7d416583010d76 0x7641098ad68b0f) (w 0x7ac1178282959f 0x1d612580749757 0x2222125c08911b5 0x2cba66fc8790472))) (q (q (w 0x23ac3ef86450986 0x1c4dc4ce1809e 0x255a671c00d0022 0x9241434ce58c8a) (w 0x338a673c0030056 0x1c3744ce391c6 0x33a6479800d0022 0x1e8a675c1c10fb5)) (q (w 0x7043ef47a38022 0x33be09d831099db 0x178a38dc71b0d1d 0x2544a64cf188c6) (w 0x14643cb4cf3867e 0x33d631f863a8f2f 0x75a67bc15d17fd 0xb962a7821705ca)))) (q (q (q (w 0x233a2c8c5911665 0x2545134cf9812a 0x33f604487ae99f7 0xb4430086b50ecd) (w 0x17ec0eb42d185c2 0xf3c069803a85c3 0x155c2a9861c81a7 0x22240fa89088aaf)) (q (w 0x2a4a300c2771316 0x2b5c05046b58b62 0x18fc220879099ff 0x340e4b586109a03) (w 0x1b8a682c4f90dbd 0x2d3a683c4fd09f2 0x13f46824b4f897e 0x342639285409a0b))) (q (q (w 0x196a685c02103f5 0x18c218dc31f0636 0x1cfc2d44d0d9a0a 0x34461f388629a1f) (w 0x274689c3e7085d 0x345e0b2864a9a2b 0x217a68cc1150f25 0x33d268dc9a304be)) (q (w 0x1a3a68ec5b11a1e 0x1de42af4c3f987e 0x291e2b98a469a3f 0x66e1a489b50335) (w 0x192a690c75119e9 0xee436c4d238246 0x10424880df0036 0x14a4295863507ea)))))) (q (q (q (q (q (w 0x60c0c08197032a 0x19e433189ab0ef6 0x14041a386cf0d8e 0x190428b835702ba) (w 0xbac17489f28083 0xf541e785e281bf 0xf3e0158c668773 0x180a1eac1eb0505)) (q (w 0x17c45ee44918912 0x19e62c989468c07 0x2ce2363c3530ca9 0x101c1c94bdd9306) (w 0x2a4a203c5e1146a 0x33c2692c5b90a82 0x7b41804cf18576 0x63c1834d27863e))) (q (q (w 0x58c68b4d2984f2 0x7cc0f686551a2f 0xd141148d2906aa 0x199436189d716ca) (w 0x4846914d2b8d1e 0x7cc0f68a609a47 0x9d2696c231046e 0x8e43b74d2f851a)) (q (w 0x1c9e3938d248edf 0x12462f584910bdd 0x196c35b87670a7e 0x17dc2f54d258caa) (w 0x17de39281d70a7e 0x34c6048808b0cad 0x178a203c49b080d 0x261413a4d3388be)))) (q (q (q (w 0x34de15685e09a6b 0x17842f185c1182d 0x305c234846c982f 0x305e11c834488db) (w 0xc3c56b8a290c31 0x347269cc2090a3e 0xbbc52c4d3b8a7a 0x2b5c6314d3d9496)) (q (w 0x8b61168b8898c7 0xc3a3a3c7470b7d 0x262a5c4c2eb05e2 0x165c1c94d3f810a) (w 0x35060ff8ad88b2f 0x6640f581150625 0x8e41074d4384f2 0x16241558b7c841f))) (q (q (w 0x17cc4034d458662 0x1acc1694d479006 0x1ace4a6852c85a7 0x59a6a4c25d0315) (w 0x9e20b3c6530cea 0xb4a33ac199130a 0x282a169c1cb01ce 0x113c48f49858166)) (q (w 0x23404981669417 0x9a413089a29a97 0x3536042879a84c3 0x353e44385891115) (w 0x21ac3d6843d0f6d 0x3546227878890d7 0x178a6a9c63f11d1 0xae623185950572))))) (q (q (q (q (w 0x66258acb15101d 0x340e84d55812a 0x56437141d183d2 0x1e8e47f87a29aaf) (w 0x1b8a6acc1cf061d 0xc4a27dc4ff09f6 0x1e4c34781150e92 0x356e1028ad88e93)) (q (w 0x183a6aec239187d 0x18926afc54f0a96 0xddc2b44d618b12 0x14044014d6386fa) (w 0x359e1138ad89acb 0x35a60b8816f1079 0x245a6acc1d31ab1 0xf742d54d6b9522))) (q (q (w 0x49633881249adb 0x1ba2338c2cb16c5 0x23626b7c00f0026 0x1bc26b8c8d70b62) (w 0x35ce00680070022 0x213447c88bf12c1 0x177c134885e9aeb 0x35e613485de9aef)) (q (w 0x1c726bdc1f51771 0x5740cb4d7d83d6 0x209c53486109aff 0x269e19d89a69b03) (w 0x1ed24eac52f13a9 0x208a6c1c7a70472 0x9dc0cb8cbf997e 0x28fa6c2c9d70d0e)))) (q (q (q (w 0x20144138d8782ba 0x247a6c4c8a7124a 0x235a6c5c6470c82 0x244a6c6c8971316) (w 0x13626c7c8a30472 0x233c3d78c790112 0x4bc0778c949b23 0x1c8411c8ad281df)) (q (w 0x77c0f182bc95a7 0x235c67d88209b27 0x225c04a88109b2b 0x20a426c88229b2f) (w 0x8e41ec4d999022 0x293652688a287b3 0x1eb2679c50119e5 0x2ce26cdc8d9052e))) (q (q (w 0x1fdc40c8d9d82ba 0x1e6a6cfc1b50356 0xa5c6d0c7a702ba 0x1043fa4da38e46) (w 0x369645588d111be 0x2b9a57bcaf706d5 0x14f45494da78ef6 0x36ae08a8b429b53)) (q (w 0x36b61b582bb0389 0x23726b9c8fb1ae5 0x229a6d7c7d10986 0x130c6444db18986) (w 0x1eec26187989b67 0x14a42958daf087e 0x36de04287a69b6b 0x36e63f184c31249))))))) (q (q (q (q (q (q (w 0x20126d8cdb10f95 0x140446f4dbb8a02 0x14044004dbd8fea 0x36ec4924dbf923e) (w 0x37064a988249b77 0x24ea6e1cc910bc1 0x14a42958daf087a 0x254c3d14dc58a3a)) (q (w 0x37265c48ad89b8f 0x35b26e5c80b017d 0x263404c807d0c5e 0x103c13788210472) (w 0x2aa204cc9d71022 0x15cc3bc85dd06aa 0x21ac359462f8c1e 0x1bdc4de46b38a5e))) (q (q (w 0xcc39e4aa98d96 0x13626b6c313096a 0x3736042844f052e 0xd8c1b582b50389) (w 0x166a15ac1dd03be 0x2ea46e7c61f09ae 0x9941b54dd18662 0x3756133836a9ba7)) (q (w 0xe5a6ebc2af01b6 0x14bc0e28a2706c2 0x12b430b8568872f 0xac46bc836a8c2f) (w 0x12cc2b289929af3 0x2f6415884e50726 0xadc5804dd983ca 0xad60db82b49bb7)))) (q (q (q (w 0x24ec48b8dcd0f75 0x37766d88db90986 0x12ca617c35f185d 0x1e44a64ddf8e6a) (w 0x37861c684e4929b 0xaf40e2835f17c1 0xdf460c42bd83c6 0x162456e8c3b178e)) (q (w 0x314c2548bc686fb 0x25433a4c3b8b12 0x20d441e871f0472 0xaf41cb800c9bc7) (w 0x2a943fa4de584de 0x237c46c8dbd0dee 0x365467d8de7912e 0x244c67987fe99f7))) (q (q (w 0x252a679c91911ae 0x103427a843502ae 0x10244a685289b2b 0xf940368d9509ee) (w 0x2ea425b84a71832 0x78c2e18be105ee 0x22a2204c00f022a 0x9e46c7823916de)) (q (w 0x6643418751137e 0x20342b98de7012a 0x33ec1468cf30812 0x30ec6f18de5036e) (w 0x147465d8bdf007a 0xcc41378b7d1466 0x2a54017854303d6 0x129c4b74409822a))))) (q (q (q (q (w 0xe0c16c81cf1752 0x284415e84771472 0x5745524477805e 0x1c7c388894d8a02) (w 0x20d641a89b70de2 0x20d41f3809d15dd 0x30ec1d38477036e 0x150c20483a11976)) (q (w 0x9bc54a8b7d005e 0xcc451981410a3a 0x14b421f8d828813 0x1c546c6896f84ea) (w 0x6643418931137e 0xaec2ed8a110a5e 0x4f425485711ba2 0x187c14684b70a86))) (q (q (w 0xbac1778bf91752 0x1024079830d044a 0x102608a826f0662 0x28e642d8dc71911) (w 0x30ee0a086cb1b5d 0xdac0e2836117d9 0x14bc513828d181a 0x33ce6c4891697db)) (q (w 0x2fb467dc1b71551 0x50428e81351bc6 0xd846174bed822a 0x176c2ea836b1b86) (w 0xe9c616879f1422 0x150c0a0826f026a 0x10aa2eac559005e 0x15941348a5b07c2)))) (q (q (q (w 0xaec67885e106d6 0x7ac5f685d508c6 0xe5c6d945d5805e 0x147413782bd0d66) (w 0x102408a8cfb0282 0x2143c9439783d6 0x2a5c27789ba8d67 0x30b43cf8735095a)) (q (w 0x15642ea8397074e 0x1024137830f16fa 0x2cfc2f043978a86 0x3fc1588435166a) (w 0x4540a58a390a5a 0x148c20f45d58c0e 0x15c41ca85d51b5e 0x15ac5ec8553142a))) (q (q (w 0x12b22eac4f70282 0xf1c0c58a3509e6 0x28ac2f1826b0b3a 0x181e1b082b103ca) (w 0x10d45e18501178a 0x52c51c852d01fe 0x36d427b85d51876 0x24c433989ad0e2a)) (q (w 0x14bc0cc86810d06 0x150c20481150282 0xe5c1858329062e 0x296e2a188468bab) (w 0x3fc27b84350c0d 0x1c540a585290a5a 0x3fe34089310ce6 0x1ee43dd89530f79)))))) (q (q (q (q (q (w 0x3fc303c199010a 0x50428e8a39038a 0x130c35987ba81ff 0x175452d80ff0d67) (w 0xca418b8409022a 0x33ea07fc3970616 0x13bc25645d5822a 0x1674620839f146a)) (q (w 0xaec2ea8cf1108e 0xc2c2a1840901fe 0x14746ee40ff872e 0x260c30345d58282) (w 0x36a303c1150baa 0x255c21a842d004e 0x20d41f3809d00d6 0x1ae51c82af036e))) (q (q (w 0x248448b8a911a75 0x36e4261893b1272 0x4f467d884700d6 0xc2c07f8607026a) (w 0x150c1cb83170652 0x4540a0851d04de 0x10f46df406b8812 0x13d207fcdbd0a5a)) (q (w 0x30ec4b7439787ae 0x24c44df87151b1a 0x45429781990d06 0x25be0b884f48c0f) (w 0xe7c25581d30ea6 0x13dc21a8a1106ee 0x1acc07985290a5a 0x181c52d813d12aa)))) (q (q (q (w 0x14741378dad0576 0x79c18481150282 0xc345c48be1051a 0x2aa2184c0f3044a) (w 0x6dc09e88351a26 0xc2415e80d901aa 0xc341128b8917c2 0x454204806b01e6)) (q (w 0x1ae0a0851d04de 0x203411285650b41 0xc445198d3d057a 0x203206ac3310626) (w 0x1ee2184c33118fe 0x2752204c8db087e 0xa3415d85db168e 0xcc11282eb17f2))) (q (q (w 0x7ac1378c33000a 0x2fe406c840c8b43 0x1b40f182eb0b86 0x13a460c822513da) (w 0x12d425980fb09de 0x1594198831113de 0x168469e80d5041a 0x28cc18883130612)) (q (w 0x1b628e826f0662 0x2f640ed806f0725 0x31da037c1e7041a 0x8444388afd1286) (w 0x15427a847f00de 0x55c27b89ef0316 0x198c4d581971b6a 0x36b414682770d52))))) (q (q (q (q (w 0xbac16a82ed17c2 0xc4428e826f03c6 0x14bc2a1831303d6 0x35e41c880be80ab) (w 0x12c45ec856509ca 0x142418211096a 0x14741378055044a 0xc4c188814100da)) (q (w 0x30b202ac54300d6 0x27b41f389bb0bb6 0xa6c5ce406f841a 0xb545f0806f0422) (w 0x150c13781e705d6 0x120c5a2821080df 0x9bc0378225000a 0x177a06ac3110626))) (q (q (w 0x9a410884b50aca 0x8941b1800501f6 0xaec0db836b05d6 0xc4418980d500aa) (w 0x2a6a02ac06b04de 0x1e7c5a384b30926 0x27bc2ac8b45074e 0x150c42380ca81ab)) (q (w 0x178c21184f481b3 0xac406c873d10e2 0x126c1c8838d017e 0x12d425883c509ca) (w 0x1400580f701f6 0x28e206ccc0b062a 0x178a0edcc890986 0x11fc23984b50aca)))) (q (q (q (w 0x76c1588dd9071a 0x50428e826f01aa 0x3562a18bd913de 0x159425b8a7d17c9) (w 0x376423f84b50962 0x150c0a0851d03b6 0x36418b80d513de 0x35628e81410652)) (q (w 0xac425984931681 0x21c40ed803315e6 0x3644f780d50422 0x9bc02a83170652) (w 0x504035806d0a3a 0x2494020880480ab 0x229c46388551202 0x2fc2388dd681ab))) (q (q (w 0x265c2728391071a 0x30425a84b1004e 0xc44112800b01f6 0x247c4a9891a804f) (w 0x14b421e8dbc817f 0x7246d240c18a52 0x9dc13980951b2e 0x26ac07f852883b7)) (q (w 0x6dc14681db0d52 0xc4415f82eb06d6 0x14741378329057a 0x76e435895681ff) (w 0x14a406080bf1b75 0x1542ea81da8183 0x76e0a0806b00da 0x3fc26181b701a9))))))))) (q (q (q (q (q (q (q (q (w 0xafc0f5820d004e 0x9bc28e83110626 0x504035806d00aa 0x3042618dba804f) (w 0xc5c0db89551b8a 0x504035806d004e 0x377a013c1db00aa 0x9c060c3a70f3e)) (q (w 0x1b402a85430ab2 0x2ff2013c14100d6 0x3fe1888313057a 0x1eec48b8dcd1239) (w 0x272a0edc8a7124a 0x2fc4ab8691089e 0x175407f831703b6 0x504035806d0a3a))) (q (q (w 0x3fe013826f00aa 0x18546a38501189d 0x76e3c7893f0d22 0xe466a389490ff9) (w 0x11c645482391231 0x24fc6c783910a02 0x354294878f0e36 0xdac0db828d12aa)) (q (w 0x89425982eb096e 0x7ac10880050066 0x9bc1888313057e 0x36ec0ed80be8723) (w 0x2a9448b41db8a52 0x24ec437815d1b76 0x76c6d88db90986 0xe4418b81b712aa)))) (q (q (q (w 0x1b402a802701fe 0x9e0a0851d00d6 0x2a5c5cd8d111375 0xe9c3cf8c2d0e6a) (w 0x247202ac59f0ab2 0x243c48b8d6b1a76 0x302035c9251242 0x32cc50d406d8ab2)) (q (w 0x286a060cc0b0536 0x12cc3bf8c0b0066 0x356a0edc4b101ff 0x29f42f1439183be) (w 0xadc0ef8ad9044e 0x36a224dc027065a 0x1ee43de87a70b62 0x9e22d0c7b50f6e))) (q (q (w 0x168404289891b1e 0x25744d589d7159a 0x33944c0868f16a6 0x147415a8a5900d6) (w 0xe4424d81e10282 0x77c56c81eb04de 0x12c224dc027065a 0x1e4c08a8a1b0efe)) (q (w 0x89c5e387bb010a 0x77c1378ad90406 0xad425b832d0722 0x9c24d84c3065a) (w 0x2472013c1410a3a 0x272c4a440bf817e 0x126e3dd895d0f6e 0x33222d0c32d0721))))) (q (q (q (q (w 0x12ca2eac32d03be 0x1c6504607874e 0x2952003c00d03d2 0xf1427241e9929e) (w 0x7a21e2c4b1096a 0x8841b544e58aea 0x25d2359c30f16fa 0xe9c577873586f2)) (q (w 0x20d65e086ce8eff 0x20a44ab8c97165d 0x20324a1c027102e 0x2ab45b949558ae6) (w 0x16542c9858916fa 0x164c5e988228b27 0x209c1988bc70c42 0x20544a184b70986))) (q (q (w 0x260e013881704de 0x1f940db8cbf1805 0x15cc41489830a02 0x18842c98823087a) (w 0x130c4138331178e 0x9bc40a8943096e 0x2fd22c9c027102e 0xa343ce80990896)) (q (w 0x13f427c8acd036e 0x1a3c5a98dad17f2 0x2df46038957165e 0x1474137837d0baa) (w 0x206c409881d0282 0xcc42c980271052 0xaf44aa8b168133 0x14741378cbf0f3a)))) (q (q (q (w 0x9c41183310282 0x27745738820857b 0x14041ab85290e2e 0xe4415e81b70fca) (w 0x208c19888291022 0x1e7215ec0270132 0x17564118cbf1056 0x14041ab8ad30a51)) (q (w 0x6dc5be87e5057e 0x9bc2d885d5056a 0x204441481410a3a 0x9c04c88230662) (w 0x2660138821057a 0x2df45568c3712e5 0x18845e3837d0b2a 0x115c23b42bd8662))) (q (q (w 0x13bc54a83931376 0x2e6c4b984b308fe 0x4b42c8858f074e 0xaf41988621178e) (w 0x1e742278c0286fb 0x208c5e38573197e 0x164c04c84b7057a 0x115e013826f103a)) (q (w 0x2df42cd8aad1615 0xaf41be8457056a 0x26425b8bc70c42 0x50428e826f0662) (w 0x164c0138815103a 0xadc2c6885e8133 0x10d462642b583ba 0x130c137854319ca)))))) (q (q (q (q (q (w 0x164c0138099104e 0x29a44b5860e857b 0xaf46788573104a 0x26441384c30b26) (w 0x29a431742bd804e 0x1dec6e088250646 0x10d427e84f90ed6 0x207c6728b2f129e)) (q (w 0x20a44048813057a 0x26441384c31022 0xd540eb42bd804e 0x1dec6828b8f0c66) (w 0xc94191844909f2 0x254c6728b2f129e 0x206c404881314d2 0x209441384c31052))) (q (q (w 0x204404c82bd1046 0x6dc3df4027804e 0x1f746e68799129a 0x2663e587e30fb6) (w 0x1edc1ab8085041d 0x228c48987231002 0x25343cd42bd923e 0xdf62d8882b0f4e)) (q (w 0x1c8c4008835147d 0x247c4518913036a 0xc443438daa8893 0x10429482bf0e42) (w 0x23d40da87ff0a02 0x228448c88bb1092 0x1e9c521879a88af 0xdf61be82971b46)))) (q (q (q (w 0x5740428297041d 0xdf445488070f7a 0x262414b89e886fb 0x1cd42194477810a) (w 0x2f1c25483088b1b 0x15aa2c9cc530b12 0x15cc6bc885f0256 0x1a3c3b589d70c1e)) (q (w 0x164c3f085f3129e 0x1f8c3ef87db0472 0xc22095c5430f96 0x164e2c48bc702a2) (w 0x1e6c3ff8d3f0fdd 0x1a3c59789d70a02 0x18be04286848bab 0x22a440387bd02ba))) (q (q (w 0x2cba342c28d0baa 0x2e642f147179b76 0x1dac28084351a8e 0x1cd64a78b2f12ae) (w 0x201c11c815d187d 0x115c38b87351152 0x6f4342836b069a 0x9c0958593036a)) (q (w 0x1ef40f584768257 0x364c15e85d515b2 0x112215ec26f051a 0xdac1a6845706fa) (w 0x9c04c81b5057a 0x9c0958099037a 0x49e0938b2c8257 0x2f1a15ec2c50bed))))) (q (q (q (q (w 0x2146a1437d8b12 0x6dc6c3886e8893 0x275c33284490f32 0x8e44c0868f0cc6) (w 0x9c3e587e30fb6 0x115e09584b706fa 0x12c401d847f01dd 0x11de0978c1d17b2)) (q (w 0x164e33f89b3147d 0x115c0de81b508ed 0x4ac25b83910a86 0x11de0db879888af) (w 0x17566c982f717f1 0x24746dd8d510f75 0xec17681548e2f 0x37343cc42ed844a))) (q (q (w 0x1f2c3f187dd0fb6 0xe8c07d82ec8e6b 0x325460e84b30962 0xe4425b8735025e) (w 0xbb40de809885db 0x266013812b08ae 0x2b62095c36317f1 0x2aaa176ca3314b2)) (q (w 0x3ec50d44578aea 0x12cc25883130066 0x1cd625b812f192a 0x35fa41ac0330421) (w 0x261c5a14943810a 0x1f0c3ea87bf0082 0x30145be494d8f9a 0x25340ae859292ab)))) (q (q (q (w 0x112423b45938f7e 0x2604347866313ae 0x1f8c3ed82390b26 0x299a224c0270f96) (w 0x1ef43da87b70b62 0x164e0da844888ef 0x77c0ee836315ed 0x244c653845a929b)) (q (w 0x17cc1d5496b9236 0x244448689091307 0x1cd434249979216 0x2df44aa82eb17c2) (w 0x112404c826f129a 0x26622481bd0b26 0x112604c8027196d 0x209c2f88c251751))) (q (q (w 0x14041ab8cc50c6a 0x1c543bd84490fca 0x20444148825129e 0x7ac06c40998132) (w 0x8e44eb811504f2 0x2143ed868f0f26 0x1f0428e81b70f32 0xcbc19683290f96)) (q (w 0x112604c8331004e 0x18cc68282bd171d 0x253c3bd85f3198a 0x343215ecb5314d6) (w 0xaf22c9c1d7171e 0x164c1a885ff0b62 0x1dec30885750b02 0x253c25c84bf0ed6))))))) (q (q (q (q (q (q (w 0x17cc22487dd12a6 0x1f0c3ea83170fbe 0x93419887e10f9a 0x1f8c196832919a2) (w 0x9c04c832f0f96 0x1f6c1ab8d5c857b 0x1f8c15e87bf02ba 0x26419787c10f96)) (q (w 0xa5c58b4027804e 0xaf624b8b9a8133 0x1d22224c5b10f19 0x267c13a4593810a) (w 0x126c2278dbe8bff 0x253c3b58b2f12ae 0x1a160ee8a8c8937 0x1cd61bc83e71ab1))) (q (q (w 0x10ac05583771ab1 0x2924a6c735085e 0x894052c9d705d6 0x2ec6da800b0e42) (w 0x2a9a4cfc07904de 0x1be2d08b4500de 0x2c11280a50d1d 0x68c03c806f0176)) (q (w 0xc4c4f781eb156a 0x2da4137813b0622 0x14045e2406f804e 0x4dc4a640a59786) (w 0x2944ab41378182 0xa6c587494d965e 0x176c09b813b1ada 0xdac1778bfb0c3e)))) (q (q (q (w 0x5b4547895505d6 0x2756013826f0352 0x27a66dc850110dd 0x253c38a894d1b6a) (w 0x1e244f48956929b 0x27544a68137086a 0x6a4547895517f6 0x1be037802704de)) (q (w 0x200209bc1a9004d 0x2d544eac79b089e 0xbac1b549e992ae 0x5b6176816d1b26) (w 0x1d4426184570f31 0x1c5c51cc9391276 0x175430f47178c76 0x264400480d901a))) (q (q (w 0x26448f4a438f36 0x2665218b550f7a 0xb642b284970c2d 0x12dc31085d515b2) (w 0x9bc40685730132 0x26603781370a86 0x249448f844f19c9 0x31a230bc9e90f7a)) (q (w 0x12cc0f583a7133e 0x4ec188831313de 0x12dc6dc886f0a02 0x9c5b480990c2e) (w 0x18ea04cc06f026e 0x5b424d806b1472 0x9bc03781370132 0x1ef2037c0270a3a))))) (q (q (q (q (w 0x2664f489571416 0x6ac03781ad004d 0x16c05d406f804e 0x11fc57a8b4509ea) (w 0x120c56a40bb871a 0x68c05d83c51bb2 0x2da42a180d9156a 0x303405dc13b13de)) (q (w 0xcbc194851d04de 0x1bc1b4832d0662 0x1b44a64137804e 0x6a409b813b0a86) (w 0x9c037832f0662 0x21a44998afc826f 0x3644a689d315e6 0xcb4194851d04de))) (q (q (w 0x6a409b8c0d0276 0xda41978331004e 0x1c5c04c416d80de 0x14740d4813702da) (w 0x1bc198832f004e 0x2372013c027035a 0x1ee2037c7bb0112 0x8c06940998496)) (q (w 0x34e05a8c7c8047 0x162a09bc1c705c9 0x23cc3d4416d8716 0xb9628b8b428497) (w 0x33321e2c32b18fd 0x14545a7449b83be 0x162e09d89a88a2b 0x299a30bc5951a89)))) (q (q (q (w 0x190c22b47178c86 0x1ea66068a2a88af 0x31aa1c5c38b0d3d 0xe2433c44938926) (w 0x1a7e0e58d2c8cf3 0x1d1a406cda3197d 0x145c4d847478a9a 0x21a60e1804e8a2f)) (q (w 0x11b24a6c1cb14c1 0x1464365446d83ca 0x267e5198a588d97 0x34f24d4c1dd159d) (w 0x14645ee49b19466 0x1456322851493a7 0x19e21c5c3cb0715 0x18fc3c843cb8702))) (q (q (w 0x101e60684068cf3 0x367a159c2b308d9 0xe24532446d8382 0x24744b5890a8f23) (w 0x113c2d887b492d7 0x7424f4c5d30b9e 0xcb46b34a0b84be 0x239a515c87103be)) (q (w 0x16d40eb4a398b62 0x233c67887ae9487 0x18ca52ac095010a 0x29662d8877102fa) (w 0x83a52dc4f716b1 0xa5c3da4a6186ae 0x1c5a532c2391b1e 0x262a4bcc5b112f2)))))) (q (q (q (q (q (w 0x246c48a8cf5137e 0x13d2533c8a51246 0x254c6274a7d80b6 0x16c438b4a8d83d2) (w 0x136622084d89523 0x2a96473876f1131 0x250638b89411291 0x2a360f48a8d1905)) (q (w 0x2a9e4888357132d 0x2aae1048a151a71 0xea567cbeb0f51 0x13ac53c43b98772) (w 0xe041c48a35138e 0x32442f187690a8a 0x2a3405f4ad3981a 0x25740db87fc817f))) (q (q (w 0x2b9a4aec95716aa 0x239252dca8714b6 0x2b3a4aec91112ba 0xaac4f98a8f1532) (w 0x2a661138c62951b 0x2bde42f8ad5959e 0x23b4477897911cd 0x1ed2587c8e911ca)) (q (w 0x209a58bc749010a 0x1eda596c7bb0b26 0x207a59ac8230b26 0x208259fc7b30b26) (w 0x11dc2c9882912f2 0x1d2c5968b35167e 0x2c3c0d881c3129e 0x2e7c1874593804e)))) (q (q (q (w 0xda42c980ea92f3 0x249c4744b0f851a 0x2cd60d681b1165b 0x23a4477898311cd) (w 0xeac3da498391d6 0x2d0614b87bd1396 0xafc0428d190621 0x32fc5a0896b0f6e)) (q (w 0x164c01389830386 0x2d4c535894f0ef6 0x70c14b87ba9683 0x2cd45a088ed123a) (w 0x9c2c9836b069a 0x17cc49b8d028b27 0x23ac47488ed11de 0x1cec3948562926f))) (q (q (w 0x10bc2198435072a 0x17cc29e8abe8e53 0x334c5488d72957f 0x92e152828d0496) (w 0x2a464118cc7103d 0x33a2125c2a10495 0x35cc64d86110aea 0x22e61ca88b8966b)) (q (w 0x164e587859301d5 0x278c6b98d210495 0x92e15082a504de 0x28e24aec93912b9) (w 0x25742ba871713d2 0x1ff24aec94f0e96 0x20824f4c89f154e 0x16c445087ff1686))))) (q (q (q (q (w 0x25740dd89e90e2e 0x1dec3a5868f0d0e 0x17d43694aa7929e 0x157c2d9844d003a) (w 0x174c3c985eb1706 0x1ef429e87170d42 0x24644888c4f1052 0x4ec5538923120a)) (q (w 0x1cb44a7874b022a 0x2d4c535896b0f1e 0x35c421a8d12889b 0x15d438b86a10ba6) (w 0x25740dd89e908ee 0x25764a7877b0e96 0x24644888c4f1771 0x74c4ae8b0f9246))) (q (q (w 0x27bc0f5820704fa 0xb544b5844d1816 0x92c154828d057e 0x1e3c3968b5314d6) (w 0x1b9e373839a92bb 0x1fc0b5855f076e 0x228c29e89651742 0x22fc489890b0f6e)) (q (w 0x1e4c3c7872d1236 0x2a9c5874b41937a 0x7ac54881cb1682 0xc3c08a813b089a) (w 0x164c154895d0622 0x1136146878f0e5a 0x35c421a8d130e3d 0x1c5c35085d30b62)))) (q (q (q (w 0x14f448c47178aea 0x1c5c2af892312bb 0x1bbc1ee47178aea 0x8d411e85790d12) (w 0x1cfc2e785a7088e 0x340416d8d1d0e96 0x253c67a85b10cf2 0x245c64487bb0a7a)) (q (w 0x249448e890f114e 0x113449088551202 0xa3415282a90542 0x22d42b044478b26) (w 0x8940f5830d01f6 0x1ffa112c2eb15b2 0x22846698b4306c2 0xecc2fe86d2889b))) (q (q (w 0x2a1c31983f30826 0xece00f85b115ce 0x11345a1835f0ffd 0x1e4c2a483b31142) (w 0x7fc548855f0ac2 0xc3c08a813b03d6 0x1a1c2ba82250622 0x1cb44a7877b0d1e)) (q (w 0x347a1d9c34d0f1e 0x119c187848703d6 0x16e429e82bf058a 0x228c66286330b6e) (w 0x22fc653891312d6 0x265c1d9891b109a 0x1e3c3bd8a6b0e5a 0xece1a6894f16a6)))))))) (q (q (q (q (q (q (w 0x1e3c396822512f1 0x24644888c4f0a7a 0x2582112c923123e 0x7ac2af85790aee) (w 0x17e45e882351b92 0x18cc31b85a90bf6 0x14f43bd89630e7e 0x245c4a78cf50b62)) (q (w 0x240448e890f114e 0xecc4908855118e 0x164c1b5834d044a 0x25ac38b8476844b) (w 0x1dec535872d13d2 0x253c5a9878f0e96 0xa341258127036a 0x7ac64a82bf0552))) (q (q (w 0x4bc189827d040e 0x49e1128593088e 0x6d406a81c111d9 0xafc0d58127104e) (w 0x3561128447192a 0xd5c6a3412786d2 0x130c49b81bb14b6 0x17cc3ef8915114a)) (q (w 0x184405f84b70ef6 0x29a2112c94f0ed6 0x12cc08a813b1686 0x2e0c0dd83951a8e) (w 0x22a46dc853d126e 0x184411289231232 0x1a3c343832f0aea 0x1e3c396894f0ed6)))) (q (q (q (w 0x35418b80bf096e 0x24e40dd89e8844b 0x1e32125c94f0ef6 0x1de440085b70a0a) (w 0x184425e82c50376 0x1f744b588a31276 0x22fc48f8ca71226 0x92c112891b109a)) (q (w 0x1dac5358b35049a 0xc5c4a78b53017e 0x354196832f0652 0x12342fd8960817f) (w 0xd5c432863317a2 0x1c0c2fd8be8844b 0x2f4468289e703ae 0x262422784bb0f12))) (q (q (w 0x6dc3dd81bb11da 0x15e42bb8225100a 0x16c448088c710aa 0x1dec38a824d0a7a) (w 0x29ac67a873f129e 0xf542af424b96a6 0x1cfc2d4822f0496 0x33d42d8853d12c6)) (q (w 0x229c48b806b1912 0x249448e890f0fc2 0xcb409380bf1242 0x1ae06a8329065e) (w 0x4544148b43100d 0x7ac18981b10376 0x2fe34389d704e6 0x2fc14b81c30f79))))) (q (q (q (q (w 0x2fe454847111de 0x3562fe85030c61 0x209a093c86f0fed 0x2062125c0850362) (w 0x2ce43db43b38d96 0x33121eac8230e46 0x70c1ea444789ee 0x77c6a043d58362)) (q (w 0xd84150836a889b 0x1b411380548a93 0x205a02acc2d108e 0x208465f879d1a02) (w 0x164e297879300db 0x1ed44e58a590f35 0x1df44c145cf8f72 0x23bc3fb889906ae))) (q (q (w 0x361440687488bfb 0x7ac297868f00da 0x1c5e2c981150626 0x70c38b80bf0d1d) (w 0x150c02a85fd0362 0x2fe075806b004e 0x254c06781450fb5 0x173c53384411a02)) (q (w 0x1dec0cb880d0dee 0x253c03686870cde 0x1362036c52f0d1e 0x1b42c94145852e) (w 0x1ef40ae89d280db 0x22a440388df1052 0x70c2a1805500da 0xc5c19785fd0362)))) (q (q (q (w 0x1ac0758027017e 0x2fe2a18c9e80db 0x1b603585a100da 0x1c8c411862f0f6d) (w 0x9c47481b10386 0x168403680bf01d6 0x11046cc406d80d6 0x208465f879d102e)) (q (w 0x5741a344d98a5e 0x195c2fb459386ae 0x8dc11883430b02 0x262c13a81970c22) (w 0x29ac18b811b022e 0x1e4c4eb86870ed6 0x1a3c4a78b530e92 0x249c04288eb0be6))) (q (q (w 0x20fc47487d30f5e 0x23bc40c88e1115e 0x6dc0d481b51132 0x1b403585590376) (w 0x208a036c0eb004e 0x3644473423189b2 0xa9469c45cf9132 0x2fe05f85fd865a)) (q (w 0x1b40358209142a 0x92c6b585fe80db 0x209c3dd815d052e 0x6ec0d881c3100a) (w 0x9c47688a7123a 0x2fa317c06d10ea 0x1ac317806d1192 0x21dc01388ee80d7)))))) (q (q (q (q (q (w 0x89c52a819880db 0xc445be830f022a 0x55c23c8396817f 0x28fc23385ad0c5f) (w 0x1a3c332853d0472 0x239c337cb53159a 0x17cc1ab8cc509ee 0x1b447288eb0fee)) (q (w 0x9c0d881a91132 0x12f43bc471781d6 0xcbc4a986110fa6 0xafc16280bf062e) (w 0x16e42f585ad07e2 0x17cc29e82391526 0x22bc41f88eb11ce 0x226403688e51032))) (q (q (w 0x198c4a7876b004e 0x2d4c5358acd1302 0x14f458b40bf81d6 0x29ac2f985eb143e) (w 0x164c41244bd96a6 0x2cfc25e8803114a 0xafc175836b051a 0x19945478b7d12aa)) (q (w 0x19ba25ec0eb0d1e 0x1f944108357088e 0x111e2f98811103e 0x19be0cc8af90bc5) (w 0x111c337811503b5 0x254c30884b70ae6 0x198c4a7876b0be6 0x20920edc0eb1302)))) (q (q (q (w 0x200c45289151b0e 0xc5c1b481db088f 0x3ac3478665097a 0x76e05f81c30376) (w 0x201c41489430f79 0x6ec0e181db1152 0x3ac4c08663017e 0x245205fc06b0e2e)) (q (w 0x76e40188a51b0e 0x198c0cb815d114d 0x209c3dd89810496 0x6ec0d881c3100a) (w 0x2fc43a802711da 0x2be44fe852e817f 0x2ba4552424b80f2 0x2fc2d080bb0652))) (q (q (w 0x9c471813b00d6 0x1b43fb835701d6 0x6c40d681ab1132 0x30fa05dc0eb004e) (w 0xd5c0ae889909e2 0x226403688190fee 0xf02036c0eb004e 0x15cc1ca8035098a)) (q (w 0x15c432b86df086a 0x7ac0eb85e10bbe 0x58428185050b5e 0xa3c14980e7058a) (w 0x33143198279051a 0x8e44c5876f147e 0x1f04410879d06ae 0x1f9440d88091026))))) (q (q (q (q (w 0x253c3bd878f1022 0x17cc347866513ae 0x12d42b28d78806b 0x17b4175847906c6) (w 0xc4c14682bf06d6 0x2d4c53587490622 0x251a1e0c793022a 0x15cc25884bd88fe)) (q (w 0x1a443088c0d096e 0x27bc1e0831706d2 0x17cc01a8793022a 0x1dac0e1824b0382) (w 0x35fc4144035929e 0x111a1e0c8a9100e 0x1a3c3328543006a 0x92c4c086630782))) (q (q (w 0x2fc05d806d0386 0x7f201ac0eb00d6 0x9d413c86950526 0x65c0b284f10cae) (w 0x198c4eb81170236 0x22bc4c0868f0f26 0x1ebc3e98085107e 0x6a40da88991032)) (q (w 0x9c01a81bb036e 0x2fc2ac82fd01d6 0x19fc4d98cf2806b 0x229c0ae819700db) (w 0x70c40288270496 0x9c47681bb0362 0x1ac05f803510ea 0x142c0b68392806b)))) (q (q (w 0xcb434240bb8a12 0x1745e640bf83be 0x11cc4f880b5050e 0x28ac2f18993132a) (w 0xaac09d81b1035a 0x28ac06b85e283fb 0xcbc1858287038a 0x2bdc5468bdb04be)) (w 0xaac05f87a903fa 0x125c06b006a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073959),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(17,114910240563337),(18,109962371203209),(19,824229107063308335),(24,14497235079),(26,1116993324579815518),(28,16617053857904990317674203731435069449),(32,2535548817783202240660741470543901),(39,1835103),(42,1117024664487215311),(47,114363102093451),(52,136123913954110099019494177768791812939782),(53,1117024661265186910),(54,10589548077888759070767),(55,9150512881256066572303),(58,4787153802823830214726680507973770),(59,15906611372),(65,100949106390483070995275783),(75,1582191371073917348503010435743750),(76,927820695726317583),(80,7158165463547197513866),(81,132505044328590),(82,7600761199081552584785),(88,1040445877024710791),(93,8892371100401353334978),(94,927837191354318991),(95,132503433453724),(96,69520909405721580576882834),(101,8117513261617339646090),(105,932341339932188702),(106,114852675792889122365546525),(108,5030634336511148035921934220984470),(111,132503299317935),(117,11677712430),(119,65289816507440175504367752),(127,8486475167436664848534),(131,10671513742),(134,75264487744119319828267208),(136,1121528813870399654),(137,15235342503),(146,14462490561363849658374),(147,9150593952648576835612),(149,9187302806407024574620),(150,127008090218643),(155,1819518574713471015),(156,96217939001479),(161,1026934526239301767),(162,309519165923708230582120095758),(167,8620303888645783627377463232553007),(169,8523413684433464967302),(172,123615100178952994481725446),(179,163425615864559321056148537350),(180,6715331001493094449206),(181,123615100291544634567647238),(182,132506655137993),(196,1080926589241925649),(205,232750863449850680044907839502),(206,94905289052747901348233258),(215,8301953677456122576942),(231,873790146729820294),(232,1026919682631098536),(233,873796743799586950),(234,124804368777350),(235,14905419600110310195234),(236,873793445264703622),(237,11585257908558595743775),(244,4722911475605470642232),(247,15638012054),(253,10847144907794660253702),(254,74962293214230104642019487),(256,571997214079711165617330774162),(263,32340979549718945017839630),(264,1035923583082487942),(265,1035927981128999046),(266,132502963167313),(274,19084608424911073897227272737965378333444705984738815713230877),(276,11585118260682304167978),(278,1040455771153162409),(280,8855364983774905753630),(285,2170465435547780508135207559380998),(287,118761350357193),(288,10994736874783114616842),(289,2271877492634163252127011237855298),(291,11678351531),(292,11544125578),(293,74961887327287847540490334),(300,4685796227187843842207020426387478),(304,1121528813870096557),(333,8486326528305781686415),(345,9187564032778806075537),(346,16175128745),(348,1121528812259319953),(350,1103508916796039375),(360,36272091640008663909163026),(361,282270278373146871828672757766),(363,12215287987),(364,16443408564),(368,1000293334991506301463919132706),(370,10551974491763392094230),(371,124523639335178673135697940),(374,9187559539074112348340),(377,316946806048744545341571121166),(388,136904768413846),(397,123617129618052973334986786),(415,1585329197751697487),(430,1612416766616059942),(446,1121528813870317751),(447,14794739153262386675778),(453,16711819465),(456,127005942538409),(459,120960373178443),(461,1468216364308684806),(462,1468229558448218118),(464,1121523315976560841),(469,114852675792886373922201660),(471,1035941177416278150),(473,67705675646060060165398550),(476,8892123369431062618246),(482,1121523862846480534),(484,1121528813870252208),(485,9187564041576979701936),(487,1049465169229701263),(490,10552618597777960468559),(492,32340979549720044529565710),(494,1486230763086635018),(495,1486246156249423882),(497,72543814313632103021019278),(500,113263389532298),(515,8892326058356624605360),(516,927820695726727249),(523,1247046469598402444111371694857565554346160134192789567779444947017800),(524,827043686533885356516693344326),(548,38690238436166247341867100),(550,101167352111273),(555,111225640025575111036100625),(557,13651113095330943262770),(558,7158124910807975280774),(563,4722888963654916227154),(566,10552226713686711427089),(568,8321884203),(571,911196409776455580584258174992),(574,185823102918674),(584,921139219441970303187357696050),(585,8855450582408893153424),(588,990909029567119509),(589,16711999657),(593,8265082710607321956496),(599,1121523865061097589),(606,72846340947976033268154544),(612,297135835857880420980431011864),(615,72846193301955953345216706),(620,72543149947084032363061278),(625,9187505488733100589209),(626,38690090848697360352739384),(637,123314123386407213708361757),(647,1040456872140914830),(650,1585333595798102089),(651,38689205310393581507395606),(653,711647911263723535),(655,1040432681274695830),(656,123155973406748),(663,927828394320977935),(671,194620672491619),(672,194621209362531),(673,227),(674,136355079839911),(676,101166815223965),(683,16711983320),(685,1585329197751664719),(691,127008760782983),(694,1044962122311188519),(695,127558852665510),(705,7627077366491404415415201427030088),(706,13282196222757367775272),(707,163354646046384696539016463816118745096239),(709,6752310067928769839134),(710,8412692695292820635790),(712,136904701575337),(713,11585118260681968443421),(715,72846377841457033391915177),(717,1080992019110232232),(718,1117020816129196200),(719,9150666051479267508390),(720,15503646889),(721,1878064824006098994),(735,13429788193594314162220),(737,16108069036),(738,1080992019110232231),(743,554659402592785821867927011375),(746,75264672256571311836741776),(748,136905573990589),(763,549957784193497929607120731413282958934050),(766,1040438178832834729),(767,28411527860067136033734670),(768,91282385702865980080119822),(769,1666466566462398514),(771,127008090218646),(772,1026940026280878283),(779,9187564044322940010673),(780,873796744135131270),(785,113261375897646),(788,127007485812883),(791,120951849705499),(797,28455207006),(804,14905550244087023403104),(805,14351864145614343323654),(806,14057252220474607173720),(807,14499438098204019736582),(808,55011991501149145550733358),(809,14647012050793696149510),(810,14315123789751604543522),(811,14942159955973048975366),(812,15089733908562725388294),(813,15089887040847405711394),(814,2332742054721694262400277683683342),(815,75264635363109006095352008),(816,279805884750263087619675389990),(817,3514655),(818,3547451),(819,16711884895),(820,824254949143756935),(821,3481873),(822,3514641),(824,38689869402176441069002778),(825,3449113),(826,28411490944058791454490638),(827,3416349),(828,4612194984015461744688),(829,1121523865866707160),(830,3023135),(835,3547423),(836,14647165183078376472610),(837,14794739135668052885538),(838,14499591248083033849922),(839,28992077918),(840,4722911482202540408888),(843,3350823),(844,3186987),(847,247607957310063223079140941863),(848,111225898279992691517685777),(851,20335034462),(853,1042420776680072601014530097174),(857,8486349051803691532462),(858,109412398870107956040917039),(859,3187043),(860,8412728724089973891266),(862,4722789852024635015190),(865,3547447),(867,960671695881713977011655163933),(868,4722789847075960176654),(869,576504186167091222),(872,38689426680315922522431502),(873,30226244894692669781499910),(874,80273610948675),(875,3219787),(876,2028448957264014187361744988487686),(877,14647165200672710262850),(878,3318091),(879,14942313105852063088706),(880,711649014735487006),(881,15052993570294320398402),(883,1837511533753065478),(884,1035908187906162790),(885,3187019),(886,80273610948722),(888,1080944184179867760),(890,3383631),(891,927828395126538267),(892,193141618486400868163327705094),(893,3514703),(894,114852675792886373519163437),(897,3187027),(900,3121523),(902,307039356319737415769300418588),(904,702641815480746012),(905,1116972981198831736),(908,13208413748962376736809),(909,4722789847626051567654),(910,11437499272096421175334),(911,80273610948714),(913,1080950782457413659),(915,8276119424661462350836712159436845),(916,34397871789287390107168702712487739430),(918,3449191),(919,8264843959344266731547),(920,106390195055573523063570461),(922,7637866378407462453382),(924,13577366650333306880080),(925,13577366650333239574576),(926,1035943376841785478),(927,3481963),(931,307042983687456028022492430370),(936,3481969),(937,74962293182703809416749256),(938,13577312604388663763017),(940,13577312604388730871887),(941,287236849347309189185243791398),(942,3449203),(948,74962293182703809416757448),(951,38689574254271261716135983),(952,114852565094406983399596124),(955,1085489020191482032),(956,2454431560583041301546289728946210),(959,8523422702080093708430),(961,1035941174060408966),(962,113812541137055),(964,576514084926357584),(965,14020088512500852293692),(966,4722929496601989464156),(967,28186771550),(968,1008923428546789520),(969,576512431430483982),(970,4169319985712931749905),(971,2914918868503522131982),(975,15369625702),(976,97318524043280),(977,98967590600818),(980,9150670557827942449320),(981,132506722107596),(994,684627416971264024),(995,68915929865480813361356946),(1012,15200693644017212915800),(1013,8412526042313250930856),(1017,16443146375),(1029,15369437304),(1045,34156139337734042256015377),(1046,7158129430352400441490),(1048,819735405792378934),(1050,1035937327380496551),(1051,9150670557827942441133),(1052,16443408573),(1054,927821796849270862),(1056,810742502202261534),(1058,5387070839946763231283),(1059,127008761307302),(1061,1486230763086635051),(1063,828762948696940713),(1065,1121523863249158325),(1067,284758551601656718154589921306),(1069,98967590600828),(1071,132506721845420),(1073,116009685147786),(1074,114852675792881974466011165),(1075,316949224343182218854402818104),(1076,1187935),(1077,1080977169931051089),(1078,75264044963704309678620817),(1080,1117020816128934038),(1116,14496096279),(1171,8264925050529462878257),(1172,1026942225639678146),(1173,113813011112078),(1174,11142049619144025038865),(1175,3383655),(1176,3383583),(1177,1026940026213752974),(1178,2941231),(1180,9150621011629736509529),(1181,9150666047626010296409),(1182,932357836364963985),(1183,3449209),(1184,36574286196933771584536624),(1186,2596448045819016524291616008224782),(1187,72846340947976033335263408),(1188,13872496542763753201752),(1189,38689205292379182997913622),(1190,2028404386284037923462673126735878),(1191,27717009502),(1192,3088695),(1193,4612231017210527285304),(1194,8486331036855224877224),(1195,576514084926324816),(1196,316949223900487379383126261798),(1197,36574286196931022469922886),(1198,68177439285347),(1199,8855148803293056737310),(1201,3481959),(1202,38689869460746878073749542),(1203,1697913690944749606),(1204,8486326530506415587462),(1205,13651707639209487368242),(1206,100617260548153),(1207,990907380299702411),(1208,118761216139399),(1209,16443138194),(1210,68916778559838786648817806),(1211,2547999),(1213,8412670175645416308881),(1214,11142297321521979711530),(1215,8523413689381267292294),(1216,28723642462),(1218,1040445325188653191),(1219,101167351095319),(1220,12987016787982040104977),(1221,11142315338119512449038),(1222,91280319559469721832374286),(1223,100615985512590),(1224,945870834605670543),(1225,132506722082992),(1226,14027399318),(1228,309521583996834513706021339174),(1229,109416679050699346069438506),(1230,824246152782233734),(1231,9187559539074112323751),(1232,10551974489564368805902),(1233,1121528814205984944),(1234,1044962122311065775),(1235,16712007833),(1236,569511057688933808552142848134),(1237,3514721),(1238,3481935),(1239,3449143),(1240,9187559539074112315559),(1241,3416379),(1242,2580767),(1243,80273610948732),(1244,1008886590141939808),(1245,127007553347786),(1246,576512431430516758),(1247,3481903),(1248,113257818792014),(1249,8264857495984155508782),(1250,1396217593001721878),(1251,1085491219147604166),(1252,107212988186779),(1253,79172958330896),(1254,316949224343213723158590046230),(1255,10588949044705714552854),(1256,1292563883072208918),(1257,576504185093308433),(1258,8855139796093801996316),(1259,3547439),(1260,792729753295634571),(1261,1040432131183337622),(1262,3416445),(1263,136905573728409),(1264,8486321992267675230262),(1265,98967925784622),(1266,932341891634380959),(1267,14315123807345938333762),(1268,114856808336458836974968934),(1269,14496743571),(1270,824241204979908742),(1271,1597590),(1272,932341340804694166),(1273,132503769120943),(1274,711637468185468958),(1275,86870076629022),(1276,1400636528287465486),(1277,1121524408642306150),(1278,127007553347726),(1279,1950075682826665998),(1280,1116990023025008686),(1281,97315101474862),(1282,7969939295830436675730),(1283,2951834874649078087697),(1284,16644833409),(1285,1067478468093370536),(1286,131951596937240),(1287,136904768757944),(1288,62871780463815627174445190),(1289,927837191353917486),(1290,15503745190),(1291,8892344067255361183910),(1292,1117005967889727583),(1293,8486326528305781686406),(1294,711631969956159518),(1296,1008869545362612320),(1297,1040455770549117063),(1298,2089335797133173826439968242941962),(1299,28411527860064937010446350),(1300,96768768532615),(1301,1117020816129056918),(1302,13872496542762679066649),(1303,100617059377294),(1304,1035914786183626779),(1305,16711983288),(1306,132505715417264),(1307,72543814295617704243101838),(1308,1008875043591921760),(1309,13651113095330943262802),(1310,309521584070648513799190675530),(1311,94905289007684416478355482),(1312,1116994424628682904),(1313,1000289707918863523600560095266),(1314,3383667),(1315,132502963200105),(1316,1085469226834428073),(1317,9187577558973266985127),(1318,1080943079298834479),(1319,3122240455364105195389349438561857214248787978),(1320,5050894460773731803735194545209366),(1321,37782916796577929243353117),(1323,113812742193233),(1326,75264044963703209563013262),(1327,972886384183664778),(1328,309517350763951759375514943502),(1329,2028404384168011861222355525255174),(1330,8855085706165807865899),(1332,1116979576859156510),(1333,3416435),(1334,3088755),(1335,70428415436174596618125454),(1336,96768768688143),(1337,11142315338119445266446),(1338,136905372663977),(1339,9150593954294085918775),(1340,72846193360509896266252482),(1341,616566683599825468033165025479),(1342,990907377078362251),(1343,1630414672786972770),(1344,74055119180119577168830658),(1345,14056981996249687916592),(1346,13651153631026661179442),(1347,4612194984016132948048),(1348,32342381569822541354450958),(1349,828761299295240348),(1350,9150670554526320550044),(1351,132503500562588),(1353,13355929156955920621615),(1354,136901480038566),(1355,1117024664621293736),(1356,1049435481946030249),(1357,8892357580805304344770),(1358,11585073224686030372890),(1359,5829855740962542395422),(1360,87421510336535),(1361,13208332681418425950255),(1364,510079054511412114540724477974),(1365,1040432681274704047),(1366,16443400371),(1367,113643491664804369251631160),(1368,1080981022584717456),(1369,111225898279992692725645329),(1370,873790147602374790),(1371,136903694672022),(1372,1103483076057931942),(1373,36572035410387666129330190),(1374,101167351849095),(1375,2596457950851484440261049218203698),(1376,1013425378637856907),(1377,32644945174212514352021530),(1378,103915594293390),(1379,8486322025257252274310),(1380,8597218685024296616130),(1381,11585073225236054728730),(1382,3416427),(1383,9150670554525783654568),(1384,7969822202791021764762),(1385,337600155644455320773339685756064943538328),(1386,74962293196215705662775468),(1387,96768768655499),(1388,101167352152230),(1389,8486443636193032790150),(1390,1121528813870399695),(1391,106391117392786004835549214),(1392,1085491220020134095),(1393,8412728722990328021142),(1394,1396207697464320022),(1395,14020088508102268911676),(1397,63144374267366975972841018894749884426),(1398,123708951306390),(1399,127007486197902),(1400,8412728729038313029826),(1401,14094229639),(1402,1026942225169875094),(1403,9150670554525783679148),(1404,8892344068353730928655),(1405,1121498023584841758),(1406,14496882823),(1407,14094508182),(1408,136905372336297),(1409,74962293209726508034818248),(1410,1026944424662892738),(1411,115462613680263),(1412,9187505493132019597506),(1413,136903292166328),(1414,8855364996965891448886),(1416,1121523865866666196),(1417,1026944424931295426),(1418,7600878300365559554063),(1420,136903694680169),(1421,8892357587952331268290),(1422,136904768684244),(1423,309517654766519280688571850778),(1424,136905573728361),(1425,69289822828910869462437631637948964890),(1426,7261870236196289693586831184281622),(1427,1302623),(1428,16443482301),(1429,6715398548333900587023),(1430,8855446057364291846193),(1431,576514084926357592),(1432,28411823044005510452002830),(1433,136904768684201),(1435,13356005721448725102666),(1436,1288072926217846801),(1437,136905372664009),(1438,1085495068847743184),(1441,10551960980964509982742),(1442,127007687565462),(1443,62871780463815627778539664),(1444,1292563883072307222),(1445,15033810990),(1446,1085494518957400233),(1448,1035925232752582790),(1449,27918336094),(1450,4722929486155689426973),(1451,15200693646216236204092),(1453,932332544376094859),(1454,121510532047046),(1455,8855486620551492485288),(1456,316946806196426614562297086022),(1457,4722789854223926706202),(1458,4722789853673566847002),(1459,2596448045819939095722619451408464),(1461,127008089751687),(1462,114363102478471),(1463,111225787599529900205940815),(1464,1085491219147604103),(1465,8486475166888452751554),(1466,14094483545),(1467,75264635363109006095425736),(1468,136904298954960),(1469,4464634545523806421080),(1470,8486331036855090659496),(1471,130307229155533),(1472,1013427025824710702),(1473,13208413754460270772294),(1474,950360688727310483),(1475,1121523315976634537),(1476,103916131229862),(1477,113652604392412726822567977),(1478,1121530463808970968),(1479,2535581007851665260734022372622370),(1480,75264118786709951224545474),(1481,8412670172896100368519),(1482,828762947153215635),(1483,2535600816102142132265419658395682),(1485,127008090243279),(1486,1026934524561440903),(1488,4722789864667407892497),(1489,86871888846983),(1490,827009234103651465859982557263),(1491,1666466560019808338),(1492,136905573990583),(1493,96768767647783),(1494,132505111461993),(1495,8486475168537720193218),(1496,596756620472206877527794843842),(1497,9187564045974489211056),(1498,1765467133854670854),(1499,87421509361679),(1500,13208386729564038815782),(1501,9150431837357253959832),(1502,1049448126799470726),(1503,128106460790951),(1505,927820696397815889),(1507,136904768684215),(1508,316950433269073898775002087484),(1509,14496194631),(1510,15906201738),(1511,127008760471591),(1512,1630361895557636173),(1514,15906463915),(1515,492747810991224017340240771176099479879714),(1517,130303940485286),(1519,136904701657289),(1520,103366375415984),(1521,132506990485680),(1522,132506722107537),(1523,1026942224498704541),(1524,13652112894998512156756),(1527,136901546647657),(1528,127008089825415),(1529,118760544657543),(1531,995414278865019078),(1532,136901815623856),(1535,10551960978765486702617),(1536,990911228590743706),(1539,69520208325863988520140968),(1540,8560329705972183711912),(1541,100616455241874),(1542,16175112368),(1543,68009752131211540445847696),(1544,136904701452438),(1545,8265082710607388655760),(1546,136905574121529),(1547,11585037196439035723823),(1548,1121521666105114818),(1549,28411823044005510452027406),(1550,127008090022023),(1551,614091105974070521880817033383),(1552,1085481873164337325),(1553,75264635363083714307678375),(1555,4722875442960160981071),(1556,136904768684185),(1557,114363101438023),(1558,127558852821199),(1560,1121515068766748853),(1561,9187564044322335940742),(1562,921139219441970303187357958226),(1564,7158129430351393734795),(1566,977397131576467658),(1567,4722789854223926640666),(1568,132505044336841),(1569,132506722107595),(1570,113812742193227),(1571,86867861291024),(1572,8117513262163739984015),(1573,711630868967972894),(1575,1117019159747502185),(1576,75264044999737504878420162),(1578,851280396406726710),(1579,1121528813870170278),(1580,1085463728873414798),(1581,1085463729074946190),(1582,932356186829086859),(1583,896312544523829383),(1584,96218408665226),(1585,96768768704678),(1586,936862535235526815),(1587,1049465169229701254),(1590,96218677100583),(1591,936862535235526801),(1592,15571148998),(1593,1121530463808970936),(1594,7637780809464249835658),(1596,8265069165717538734161),(1597,5829873757557658968094),(1600,136904768757943),(1601,1117019159076413545),(1602,1117019159009247337),(1603,1026919682966675598),(1604,1116991675178483832),(1605,6715326496793754263686),(1606,132503500611645),(1607,74055303670081061448696002),(1608,8892272009660182266008),(1609,74961997935707891241967775),(1612,16644874357),(1614,124806650757288),(1615,74962256293718160435437736),(1617,8412526040113757872262),(1618,16443400372),(1619,131949516464240),(1620,9150404784419448447030),(1621,8412728726838618710210),(1622,136901815558313),(1623,616568195126043881590753001672),(1624,113643749955257346237980728),(1626,1012654900665982928595003260938),(1628,86863432089624),(1629,101167352135827),(1630,136904768413785),(1631,8855148803289835233310),(1632,1040432681274720431),(1633,114363102224523),(1634,4612231017210527318076),(1637,136904768422068),(1639,11437499272096421175318),(1642,927840490828922958),(1643,8486430115490425069607),(1644,75264524642109965081100456),(1645,15975362285431414972430),(1646,1769667),(1647,100059182391339),(1648,1008889887535808604),(1649,1008905284121591904),(1650,544988887534731344),(1651,792729753228730503),(1652,1035926881885814886),(1653,15100362776),(1654,15100428312),(1655,101167352135839),(1656,132506722099345),(1657,11585672257869074858031),(1659,86441664356074460052430873),(1660,8265069139324829949967),(1662,8264789916150080593935),(1663,58639691477384140665700511),(1664,37783101309054662545375249),(1666,122408351372412926619615298),(1667,123315045737123898500644930),(1668,222109000056931),(1669,10847144907794660253719),(1671,1914089222441812010),(1674,114363102011531),(1675,117570471193471488694116358),(1677,9187564043776405405867),(1678,4612194984015730294826),(1681,117570471175457090184601610),(1682,4125806661722910743014263376384913609589063714),(1683,11437526291494759424041),(1684,6288294709540321106910483858055195),(1685,1427417850506677007530128195947216313386287135),(1687,1360184397399408654),(1688,122406174417886809864421391),(1689,1085495068646301872),(1690,1292559484488859662),(1691,1085497266528444561),(1692,8523269561548874842287),(1700,66497856833793073716871316),(1701,1602473784304346536324238242103311),(1702,5756032695184325312527),(1703,9187527987483609186358),(1705,1080987064529297504),(1706,10551960991960700018710),(1707,16617053857906804222867422093791944710),(1708,7158165463545855164550),(1711,1693423836756484184),(1712,1121528813870317752),(1713,15571148995),(1714,702630268997738589),(1716,927827845304074318),(1717,136351119769643),(1719,126456924520550),(1721,1080962878159519856),(1722,594245071879327059109264850984),(1723,132506721951920),(1724,132506721910957),(1725,108203104088588605979025455),(1726,11437733490063571353655),(1728,931005868773169725006393311262),(1733,16107184225),(1735,131948911910955),(1737,1080963428250927248),(1739,927828388549615631),(1741,8855364976073895190575),(1742,10551893426970099425297),(1744,702640708787593232),(1747,15200680128819680215100),(1751,9150512885652569923662),(1754,7140022261010161706786314215211100),(1755,648550235332927503),(1756,1116976278793887833),(1757,1116978477548707933),(1758,927827291655610446),(1759,1080949679992873053),(1761,72846488427326089177825432),(1764,103916198355110),(1765,6789212565475876470904),(1767,75264635363109005356892328),(1769,130304745865389),(1770,101166882332813),(1773,16712081577),(1776,9150593986187239162008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2261234 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27bc51584bd0e79 0x1704103830b15a6 0x303457b8a8d17b6 0xaac05f87a903fa) (w 0xd412581fd8382 0x11fc4c8424b80d6 0x178c4ca839308e6 0xa1c18589ef1456)) (q (w 0x152412f85c117b6 0xaac6068af7106e 0x111e196844c8783 0x92c0dd81b70781) (w 0x362125c06b006a 0x159c05c813b0362 0x178406b8543108e 0x34e4194832f1416))) (q (q (w 0x28541448ad70bfa 0x303412582090506 0xd603580350556 0x2df2035c98d1041) (w 0x7ac63040d9909e 0xcbe0dd83d48497 0xf062ba8ab308ed 0x2e3a1eac13513d5)) (q (w 0x2b42226c8491176 0x1e1422e4477896e 0x4c609889f0897b 0x13c60e581cd0bdd) (w 0x3452282c0fb1709 0x134c60e45fd88c6 0x29e4086466f809e 0x11fc1d283930a16)))) (q (q (q (w 0x19bc25884b30aae 0x13c004813d09a6 0x2894167834a874b 0x1a8c1a9834f1366) (w 0x2a244c5820f07b6 0x83e32e82390a7a 0x10b232ec5b11281 0x1dca337c3e10536)) (q (w 0x252429e85b1029e 0x23ec4838c990aea 0x240c47988f711fe 0x13c31c8b05035e) (w 0x114c337414f896e 0xe940048005029e 0xea4259804f15da 0x2cc630414f827a))) (q (q (w 0x53e001814f040e 0x6be40e851911a5 0xc4259847f1725 0x19be004804f160a) (w 0x1a1640f851911a9 0x270446f8d9b0cb9 0x8c428c88d711b2 0x8c602784b70386)) (q (w 0x4f411880ff0061 0x284c34283a51432 0x4f4002814f0cd2 0x2084534845a81ff) (w 0x146446c414f904a 0x1433442319046 0x13cc4c7465d827a 0x14605829b15e6))))) (q (q (q (q (w 0x3fe07f865d027a 0x4f458384ef16e1 0x14643e8429b809e 0x28fc3fa46698f82) (w 0x235c44b88df0dee 0x26cc535814f0a32 0xc4413b82bf0d46 0x70c0dd83690a5e)) (q (w 0x21c44c9828d009e 0x1460581eb0406 0x4f433783a50d0a 0x3fc14d8a13035e) (w 0x3fe027865d0362 0xeb4101c5430ae1 0x2d6a07fc0ff041a 0x2d425e429b82ea))) (q (q (w 0x1b8428c883c874b 0x20a428c88de897b 0x12a435c842a8cdf 0x32370c04f0996) (w 0x2dd2006cc8713b2 0x28ec307839508f2 0x24bc522893f1706 0x14f431c877b0f02)) (q (w 0x1d263b887178aea 0x23dc4838c991206 0x18c23b9c8fb11fe 0x18e464c89030e2e) (w 0x1df648385b111fe 0x236a3d4c4d30aad 0x146446b480d8a32 0x2034412481d9042)))) (q (q (q (w 0x20de23c8a3a901b 0x2b5a427cbaf0219 0x29b44a4486f83d6 0x134c50c85f31476) (w 0x1d22438c04f096e 0x1c2451d47498be6 0x12b2318c6390c62 0x3dc4b64709906e)) (q (w 0x15c3b589ed155e 0x12945c184f5125e 0x10bc370842b072a 0x248c582853d07c2) (w 0x13c4668919120e 0x256241bc4b701fe 0xc4418a831703d6 0x13d402b89ed01ee))) (q (q (w 0x1b842158395094a 0x18e458283e1085e 0x21de25b80ff009e 0x14f451e8c2b12b5) (w 0x22d647f88f71932 0x234e1bb83790855 0x12dc41b88b510ee 0x16c45b348378aea)) (q (w 0x18e447b89071932 0x19f42e648778aea 0x16c403c81570322 0x233421984f5022a) (w 0xddc4f788bd102a 0x21dc35c860906f6 0x18e42ba8837086a 0x182602784cb096e)))))) (q (q (q (q (q (w 0x64459b811b0df1 0x1ccc3958687159a 0x7ac5618563047a 0x3dc402831506ae) (w 0x15c38980dd02de 0xe5425284f502ae 0x10bc370842b00f2 0x2c1429e83eb07c2)) (q (w 0x1f8445385b10d72 0x215446388c91242 0x240c4928917104e 0x135420780ff0c12) (w 0x240a08dc04f0996 0xddc5788907116a 0x46c27585310856 0x46e02784d1096e))) (q (q (w 0xc5c0f589670c25 0x27b407b8311062a 0xe542528c4900ae 0xf84217842b0dc2) (w 0x3fc0278639160a 0x1bc2298c8d3096e 0x14c2304c00f0026 0x14f43048af10d72)) (q (w 0x24744898ca71236 0x132c07f811b11f6 0xc4208dc04f09a2 0x5bc07b89e90c9a) (w 0x1294624805713da 0xf84217842b0dc2 0x3fc0278639160a 0x24342f988f3096e)))) (q (q (q (w 0x2bc435c88d31222 0x46c48788f31ade 0x3fc02784cb09a2 0x13c0dd81768237) (w 0x14c61438b8082ef 0x6442e98085051a 0x1ccc49786870e96 0x248c3de853d1706)) (q (w 0x15d402786391052 0x199451f8b808c13 0x1d5c14588a51006 0x2d842e681eb0a7a) (w 0x18e430485b11332 0x2f22304c575009e 0xa5c298464d8c72 0x14c60278639051a))) (q (q (w 0xa2c0c880851701 0x19843ab81eb0d0e 0x20843da85310ba6 0x13c31c85750c12) (w 0x13141928d748c13 0x184416e82530b6e 0x164c1a486330c1e 0x24bc33289dd0ed6)) (q (w 0x18e42ae87330e56 0x1c145f4425386ae 0x1dec11a868b148a 0x2afc3198ac3058a) (w 0xb9a192c53d0c72 0xb140818be9148a 0x279c6ba87030646 0x15ec19285b90b6e))))) (q (q (q (q (w 0xd5c29e82530afa 0x329c48f891b1146 0x23e43ee89131046 0x1824400884d117e) (w 0x55c0bb817100ba 0xe54211842709ea 0x12c42568115025e 0x10d41ea848508fe)) (q (w 0x46c027853908c2 0x5de0dd87fa825f 0x15d42d8864d06ae 0x23dc483889d1932) (w 0x1ae2129c04f11f6 0x14e421a8253025e 0xe4a097c11b009e 0x13a4256839f0ee6))) (q (q (w 0x13c27b850b0a12 0x31b45c042e799ba 0x20142988b1f0e52 0x6ec213815700ba) (w 0xf9c23f84ad09ea 0x1eec35c85b10a7a 0x245c49088a70e26 0x11844818925123a)) (q (w 0x18e41738539025e 0x33741ea80ff009e 0x14c4541412f8236 0x109c0b8805d13d2) (w 0x1ecc23f84ad09ea 0x14e421a84610d72 0x23cc66e804f0c72 0xf9c488890b1212)))) (q (q (q (w 0x13a411f839285cf 0x1ba4173850b0a12 0x3374097890f11e6 0x3fc027811b07aa) (w 0x35a41ab87f48237 0x10541eb84f5112e 0x21c44ad8a3d08f2 0x4be2f9853d096e)) (q (w 0x1d2c1ca8a450e11 0x14e421a85cd16c2 0x1c5c27b8633025e 0x14f42f987490b62) (w 0x20343378a190aea 0x46c3428231103a 0x46e07f804f0c72 0x1814097c33105d9))) (q (q (w 0x337422c86b916ee 0x13c2698b790aae 0x155c53d423f8236 0x142427484d3095a) (w 0x8fe08d804f047e 0x2b22173ccdd109d 0x2c4429c832389d2 0x337417383890716)) (q (w 0x46c11f81af0cce 0x14cc027411b809e 0x46e593811a847f 0x310a173c38b08e9) (w 0x2d72192c7530aa6 0xe2e1c98c41073e 0x10563d585530ed1 0x25a418a827d15ed))))))) (q (q (q (q (q (q (w 0x312402b89ed01ee 0x1b8458184a50b82 0xe0c28589c7085e 0x134420a8325071e) (w 0x13c22f80ff09a6 0x154c1c943258236 0x142427587ab1882 0xc945708cdd0a16)) (q (w 0xc9608d804f08be 0x1772077c33301dd 0x1e0a199c5530aaa 0x26d40c8438f826a) (w 0x225c37b8a3f08b3 0x18a230c8170fea 0x302c57b827b04fa 0xf9456084a71436))) (q (q (w 0x1f94107881088eb 0xa3428c881b1026 0x2fc2978acf08c2 0x1a14027811b0386) (w 0xc94406881d0cde 0x1cf408a81fd1426 0x11d40ab84f302e2 0x3c0d78b050236)) (q (w 0x13c07f838f097a 0x2c0c2e0840b064a 0x2de429c84d1160a 0x3c0d7804f0236) (w 0x3fc192838f097a 0x13a45648b3c83fb 0x3c0fe850b160a 0x3fc0d7838f097a)))) (q (q (q (w 0x2c9c192804f0236 0x2c6c5828bae83fb 0x6bc1c784bd001e 0x1194235832501fe) (w 0x83e027811b03fa 0x83c09d85370965 0xc940fe846b075e 0x46e07f804f0236)) (q (w 0x7f61f3805f09e9 0x4b452f81d5108d 0x16c655812d874e 0x26ec1d3843106f2) (w 0x156407f804f0f3e 0x298444b420f8236 0x146437b87f51b36 0x14bc40e823109b2))) (q (q (w 0x4c25e43258cde 0x327c311438f801e 0x70c2a185a1064a 0x83c08d804f0376) (w 0x225c28c8810875f 0x13c0d883ae88eb 0xe4c2c7867a875f 0x2de466e850b0a12)) (q (w 0x13c1d784d30aae 0x102c03143af8236 0x9e4146822f0bc2 0x183c3ba89d704ee) (w 0x2b0425285690ae6 0x12dc5bc8a190c72 0xe3c29c8b0507ca 0x46c027833301fe))))) (q (q (q (q (w 0x102e1078b27075e 0x205c3fa8593112d 0x146463d8810898b 0x26cc4ee8633098a) (w 0x9dc18886a3057e 0x16bc2f1828d06d2 0x14425a840d0aca 0x2f4297840b09e6)) (q (w 0x302c0f582091426 0x17cc31c800b07ca 0x70c2a1880d0cde 0x2de429c8b051432) (w 0x3fc1078b27071e 0x13c1d7811b0666 0xda45ca84f480a3 0x2f624185e31886))) (q (q (w 0xb541b48c210021 0x2f42b283150626 0x14425e8483096a 0x3fc1c78539160a) (w 0x13c2a18b4d0666 0xebc08d820f164e 0x8e44eb82788023 0x183c50987750a5e)) (q (w 0x15cc0f5820900a3 0x4425485690ae2 0x150c23a81bb0386 0x17cc25b8639103a) (w 0x286408d85390cde 0x83c406804f16f2 0x2c9c1c780bb164e 0x13c10783af0666)))) (q (q (q (w 0x1e2a008c11b01fe 0xd5c0668a3f02f6 0x1e744d989dd0cda 0x146435186a90fca) (w 0x8e4230828d04f2 0x284c6bc885f15f2 0x7ac104830b0aca 0x19bc08a84ad086a)) (q (w 0xdf450c881d08ea 0x11ac1c9847f0962 0xe3c2328b0508de 0x117c08d81af01fe) (w 0xe5a05ec011009e 0x1bd451f841b02ae 0x5ee3ba876b0cca 0xc5c107cdc906d5))) (q (q (w 0x14643f2817b1b02 0x2b5c5098af908c2 0x2f42b585730bb6 0x12f421a863906fa) (w 0x12c408a850907aa 0xe4c23f84ad072a 0xe3c2328b0508d6 0x19bc40681af01fe)) (q (w 0x46c2a1881d08ea 0x2f6008804f08be 0x5ee3d685190f39 0x2f602781bb0179) (w 0xda454a89730c41 0x269456b8447152e 0x46c19286230412 0xf5425e8543017a)))))) (q (q (q (q (q (w 0x3fc02780110a6e 0x3fe02788690376 0x337418ac47f0d71 0x150c02a84d31736) (w 0x1e7c05e8011009e 0x2c9c07f811b0ab2 0x2f611683908023 0x199454e8a3f0fd9)) (q (w 0x183c560877502ae 0x54c11c8573094a 0x4431c8a131812 0x2c1400185f3096e) (w 0x3fe0d7804f001e 0x18cc16583570fd9 0x11e452289dd150a 0x183c25a876b0eda))) (q (q (w 0x2b5c2d78573177e 0x3fc15585e10bc6 0x18e4001800b027e 0x13c26a84b70022) (w 0x2a743f640ff8be6 0x18cc27a835702ae 0xa342f085af07fa 0x275c33289dd1316)) (q (w 0x15cc30787750eda 0x284c604852f0472 0x70c0dd80110c72 0x28642f98539096e) (w 0x178208dc04f16f2 0x46c1558287179a 0x12f405c8b050906 0x3fc0e181af071e)))) (q (q (q (w 0x14e45bc8a190376 0x3fe23a881d009e 0x15cc0f5820b00a1 0x18e41d685690ae2) (w 0x14415a80fe80a3 0x12dc33785f30386 0x13c5bc8a190a72 0x21fa028c475103a)) (q (w 0x3fe008880f0a32 0x1441ab83ab0461 0x116c08e86850fca 0x1b0c52289dd199e) (w 0x6ec3ba876b0eda 0x17cc33483210c26 0x14e450c84b709aa 0x19bc027863916f2))) (q (q (w 0x11d407f82cb103a 0x2c07880ca80a3 0x46e0e0813e8197 0x11fc01884b10196) (w 0x4429b8cdd14f2 0x54e0278465035e 0x13d2116c009071d 0x281407880cb07f2)) (q (w 0x17321c7c0110962 0x1b0c3a88301179e 0xc8454287610ebe 0x91413643918c72) (w 0x2dac57d8369097a 0x1764310840516fe 0x4742f882e7022a 0x1d3c52286ab0bda))))) (q (q (q (q (w 0x2c742b985cd0e96 0x11e424183911432 0x2ac43348623071e 0x6ec0e181c1064a) (w 0x10d407f82cb0c72 0x11d40a982310b62 0x14429b866f103a 0x9b6027880d0a86)) (q (w 0x7241b882250fc9 0x87414c854b0aee 0x17342d48b370a32 0x1cfc3bd84c50e76) (w 0x1d7c52286650ea2 0xe3c23c85ef0ec2 0x6ec0e181c102f6 0x11d407f82cb0c72))) (q (q (w 0x207429e85b1086a 0x1a14118804f0a6e 0x150c028815304da 0x15b2028c80d0cde) (w 0x70433441538ae6 0x5ee07f804f0642 0x2bda112c3791955 0x1fb458f885d0556)) (q (w 0x20c4443853d02de 0x9b60ab80111112 0xb9e40f8abb0fb1 0x6ec0e18a8d016d) (w 0x4743ed4325862e 0x2914667845b029e 0x184c3ba876b0d86 0x9b416582e7064a)))) (q (q (q (w 0x1e402786390be6 0x27e4667414f82ae 0x209c3f08325023a 0x44027814f111e) (w 0x1de20a7c15700f2 0xd2406a8615046a 0xd5c4d989dd127e 0xb04401867f0d02)) (q (w 0x47455d816f0322 0x223449086ed0642 0x20944618851122a 0x18e40a7890d0fbe) (w 0x3560ab80790022 0xc942f9811d1289 0x229440888a70f96 0x13c31c80d510f2))) (q (q (w 0x3560ab80790022 0x24943f182cb1575 0x248c45488291122 0x7f427a815701aa) (w 0x1e40278b710022 0xfac2528051085e 0x2c0c20a85af0b82 0xccc11289bb0856)) (q (w 0x135426984b700a2 0x374a06ac04f09a2 0x442e182691482 0x29041318dd4829f) (w 0x10340c280d100e6 0x10ac27a8377160a 0x134c0088225085e 0x1ce0fe804f09aa)))))))) (q (q (q (q (q (q (q (w 0x1cc47988b511f5 0x15426a84b7029e 0x134c2a1805101aa 0x2f6c43a40d1809e) (w 0x77413288570426 0x13d42e1839502ae 0x8940398b6d0856 0x223c481890f122e)) (q (w 0x35402a801101a2 0x13c269854300a2 0x1e40ab89fe80e7 0x185421784f50eea) (w 0x24841128321023a 0x1f7c4128c83111a 0x4431c891b11fe 0x135426984b700a2))) (q (q (w 0xe544ad40d1809e 0x89429e85f30856 0x227c45088a71146 0x34425b8073113a) (w 0x134c2a1805100aa 0x2aba039c04f01aa 0xc8408e830312a2 0x24943f1891f0596)) (q (w 0x22a441488911222 0x12dc00880d100e6 0x14406a805509aa 0x1ce02784d30a86) (w 0x14403984ef1879 0x24009813e80e7 0x114c00886b915c6 0x13c35c837b009e)))) (q (q (q (w 0x23ec43b890281a3 0x132c02a80d111e6 0x12dc2a184d309aa 0x1cc027845f086a) (w 0x704502407380a2 0x12b421184f501e2 0x44068c47f0962 0x13c03980510a72)) (q (w 0x1ae412988f281ab 0x337429c843501aa 0x1cc570854300aa 0x1ae206ac04f00a2) (w 0x35448180d181a2 0x13c02885390022 0x34206ac07319ba 0x4466e80d50aae))) (q (q (w 0x13c03980510a72 0x1ce014811a80a3 0x163c2d886310d09 0x189411884790be2) (w 0x286459d8b0b0c42 0x203402884f702f6 0x1842068c3170cde 0x1b0c49f830502a6)) (q (w 0x1dc408a87870f02 0x5b41d182310966 0x14427b804f0c72 0x19bc2f9881d01fe) (w 0x2c1456487aa81ab 0x144285822d035e 0x2eb430840ff809e 0x11e451d8a450ed6))))) (q (q (q (q (w 0x18e43a4823101fe 0x19bc2f9850b09ee 0x20743428051009e 0x2c14284839301aa) (w 0x144285822d035e 0x163c19140d5809e 0x203406a8a191622 0xe4c40e80d10a86)) (q (w 0x8b40d78b050a12 0x346028804f0a16 0xccc2998cdd0715 0x35602785090a16) (w 0x3fe47b877d11e5 0x120c27380730859 0xe4c1cf8aed095a 0x53e11f805080e7))) (q (q (w 0x3fa0a9c3a717ed 0x54c03988fb0aae 0x13dc00880d519ba 0x3440a785090a16) (w 0x13a008c04f00a2 0x4600880510a6a 0x42028ccaf0cbd 0x512008c04f0362)) (q (w 0x16c4226404f8112 0x34638c81d680e7 0xe206ac4e70a71 0xe60a5814d0206) (w 0x21e207fc3a917e5 0x40e44487ed147e 0x16242b582211601 0xb0c531414599b2)))) (q (q (q (w 0x127c5cd8b76829f 0x54e2698557092a 0x253a0bdc3c30959 0x18f448f41858022) (w 0x2f6c2f041918c86 0xb401484b2835f 0x18f431f891c83fb 0x8b60088035044b)) (q (w 0x2602118c0870f79 0xc8412c423f8022 0xd6008803484a7 0x96600881f50d91) (w 0x197a131c4010eed 0x27d441142658aae 0xb9e008878884db 0x23a20c8c1911249))) (q (q (w 0x4459743239472 0xcce1568288864b 0xe2e00889d10329 0xe3e40b843d1045) (w 0x14a21c8c9b50695 0x6c440843978022 0x64611281908757 0x8963d981f50f49)) (q (w 0x237a1d7c0110d4d 0x15c21e1c8cf0c82 0x23ba105c3ad0416 0x1abc14e43ad8646) (w 0x242c0fa888a87ab 0x362c6a988ee87cb 0x102e008878e87fb 0x219a206c9c111b9)))))) (q (q (q (q (q (w 0x440ca44158022 0x6660088198832b 0x65a20dc0110a59 0x440c941978022) (w 0x108e00889888327 0x149a226c0110a55 0x4429244538022 0x1076008841c88b7)) (q (w 0x108220fc011083d 0x443c944218022 0x11d60088a2688c3 0x254a24ac0111661) (w 0x445a1449f8022 0x135600886bc897b 0x1a3a26cc0110d21 0x445a944e78022))) (q (q (w 0x1466008863a89e7 0x2d9220cc0110831 0x444de45258022 0x20e00880828a4f) (w 0x294a294c0111749 0x44075452b8022 0x14b6008882a81d7 0x2a1a298c01112ad)) (q (w 0x444b245338022 0x119e00884668a6b 0x2ffa2b6c01116f5 0x4456f457b8022) (w 0x1686008878c8afb 0x2d8a2dbc0111989 0x4467b45b98022 0x18260088d008bb3)))) (q (q (q (w 0x3472309c01119c9 0x443b746238022 0x18e600886788c63 0x66a31dc0111a55) (w 0x4438d419b8022 0x197e00886d08c9b 0x2e82330c011187d 0x446da46678022)) (q (w 0x19b60088c1a8cd3 0x17fa337c0110ce1 0x4401345ff8022 0x139600884e4804f) (w 0x19d2224c0110891 0x4439846718022 0x7a600881e88ceb 0x2d5233cc0111551))) (q (q (w 0x44613467b8022 0x460088d548cfb 0x2c4a342c6411245 0x2092345c8ff118a) (w 0x1a2c5bc468f8362 0x138459d468b88be 0x2cec589468b8d16 0x23fc269869196f2)) (q (w 0xcdc61846a7918a 0x231464786208d57 0x1a2c2ef836509ba 0x1aac3d1826104d2) (w 0x1a9c58d84dd14ea 0x1e8c15888c511fe 0x2c6c26e8a750d56 0x1abe46288ff0d4e))))) (q (q (q (q (w 0x12cc2408a29027d 0x24340fa80eb1722 0xe5444684dd118a 0x107c0f5839518ae) (w 0x1a0c4d789ad060a 0x209408e81990d02 0x2fe418b81b1111a 0x1aac3d182b106d6)) (q (w 0x7043ef846b14ea 0x231447f8b1b09ba 0x1abc34588db086a 0x21c34744818d4e) (w 0x1a9c23787b90902 0x3aa240c68b11b6 0xd5c44f468b8556 0x3374589468f8ffa))) (q (q (w 0x1abe6038b7c8d4f 0x84a35ec4d30c41 0x14dc31246c98056 0x14e2368c5db06d2) (w 0x1b442698b3b0d4e 0x2ec453c46d18f52 0xf2c2698cdd1626 0x1ea42a181450da2)) (q (w 0xd143138a928da3 0x262c35189b3159a 0x2552313c53d0472 0xdf45d48b7d05de) (w 0x376c36884d30662 0x134c5898ae08da3 0x1b861e5845f11a6 0x81c05c805714f9)))) (q (q (q (w 0x2ea456c8ac5092e 0xa2224bc33117f2 0x1be61098ad70172 0xfa4384c47f09e9) (w 0x125c37c80031746 0x70c1c686ab0fd6 0x2c4c53c81b10376 0xaac37083cb1bb6)) (q (w 0x134c66e87a90da2 0x6c40658a0487d3 0x251c584847f0962 0x8246b189931626) (w 0x1b841f485890ad6 0x1ea436882ab0796 0x1faa1e5c1c10a86 0xa1a1f4c339066e))) (q (q (w 0x216a1e7c283079e 0xcdc24bcd730c7e 0x21c0cc46ab8672 0x1c4e04281988da3) (w 0x4b238bc3e11375 0x22e420f47199832 0x358417a8ca48e37 0x13043714729971a)) (q (w 0x34e4075472b8976 0x1b42398c28d052e 0x2ae43104749822a 0x1d24189474f8656) (w 0xbcc3ab81eb0d0e 0x3202179c0950d42 0xbce17987498ae6 0x1d2c22683f70ba1))))))) (q (q (q (q (q (q (w 0x107a1fbc4430e2a 0x4d43764443812a 0x7bc2cd4753827a 0x9ae135818a8ebf) (w 0x19623b0c15d032d 0x34d40cc4769822e 0x31ca3b7c0850edb 0x1b623b8c32b1572)) (q (w 0x1b62074c48701d2 0x2d12070c48f01c2 0x1a1c273448f8906 0xc123b9c1930db3) (w 0x2f1c01a47758d3e 0x1de60548c5a8eef 0x19823bec00b1871 0xf4c01e4781845e))) (q (q (w 0xf4e11c8524807b 0x196a3c3c2971259 0x2b40e9478984aa 0x1e2e16588a283a7) (w 0x1d6e0fa82cb0eb5 0x1d6a3c6c5891ac5 0x2140cb478f8a7a 0x227c32f88788f27)) (q (w 0x26d41a446018c02 0x1d463a885188f53 0x13ca3d5c63f11bd 0x2b5c05c45a38b46) (w 0x1782406ca2f03fe 0xbc4429481388c6 0x207639f851885e3 0x16c431f818516ad)))) (q (q (q (w 0xa1c36482829057 0x20de227844c8d93 0x65c0cc812302b1 0x213e4fb882682b3) (w 0x1fb219ac33513e5 0x6ec40787a51b3a 0x2932429c1b10386 0x215613b827914ca)) (q (w 0x215e320850105cd 0x1682433c13313e1 0x54c0c845a18be6 0x23041fd839f0726) (w 0x134c0c8415391f6 0x10bc21881530a72 0x70c3db808711b2 0x1e421a81b11046))) (q (q (w 0xdc10d80c882a7 0xd6c0828d750072 0x22fc0c1817f06b2 0xdaa01bc8f9109a) (w 0xd5c45140399b26 0x13dc0c1c1830193 0x6c4411815b16f2 0x1edc0dd880100ce)) (q (w 0x19fc33b891f0386 0x54c21a815b032e 0x6ec40081b11046 0x60210dc19111d2) (w 0x32628181050192 0x7043ee81bb1002 0x54c0cb867f0cee 0x242a0c0c1b11046))))) (q (q (q (q (w 0x4042c786590732 0xc5c58981490c4a 0x45401b8a4f018e 0x2de426984b309ee) (w 0x23ec460884d098e 0x20040e187b7086a 0x182c0e087dd0376 0x19cc33f86770436)) (q (w 0x65c341866b0d02 0xe541bf870b0dc6 0x1a3438084510f2e 0x22fc0c8891f0302) (w 0x54c0d8882311f2 0x2c4c5bc403791d2 0x23ec46083b1018f 0xfd40c14101886a))) (q (q (w 0x247c080803707e6 0x54c0cb867f0cee 0x6ec40081b11046 0x6c4391819111d2) (w 0x1c8a01bc8e90376 0x40647481bb0362 0x15741ef853d1235 0x16645af88d90822)) (q (w 0x242c1f683d70ae6 0x6061c48b1c8293 0xdc0c0858f0291 0x4040cb86810e5a) (w 0x13840d8882302a6 0x31a0a4c8e90322 0x64421a88fb1182 0x2362063c14911d2)))) (q (q (q (w 0x10d421d81499376 0x32606486da8307 0x1edc47c88bf0306 0x1f740dd88010386) (w 0xdc1f683d70382 0x4040cb867f0cee 0x23a40d8882302a6 0x182c36e86490dde)) (q (w 0x10ec06441838322 0x19dc40088f9117e 0x3260a981970cfe 0xec45bc84d300a1) (w 0x1bfc0c180c908a2 0x1bbc36e86eb0c92 0x70c3db843511f6 0x182c0e087dd0376))) (q (q (w 0x40401b83ed0322 0x32647481b11046 0x41412183b100a1 0x2de426984f702fe) (w 0x1f7447d88f9117e 0x19dc1f681910382 0x54c08081970cfe 0x200403381b11046)) (q (w 0x32406387b70376 0xdc47481c3086a 0x19e1ed891280a3 0x324063803700a2) (w 0x144033814880a3 0xdc1eb80c9018e 0xfc43a34037886a 0x4d409e86f080a3)))))) (q (q (q (q (q (w 0xc4408a84bc80cf 0x31e45182f512e6 0x3261948a4b0459 0x1cb41fe87490abd) (w 0xc4434081150a4e 0xca406489b1018e 0x8b400581eb1216 0x25d458c40c7923e)) (q (w 0xe5439688d90abe 0x230429a840b0cce 0x19a064c53d11f6 0x6ec4008723018e) (w 0xaa43db80c907fa 0xbdc08a836b04fa 0x308c30289b10622 0x247c116833105da))) (q (q (w 0x7ac485891b0a7a 0x16b2033c913031a 0x9a403b40c7903a 0x326165852480ef) (w 0x4063cc83210f75 0x1764082c9b50b25 0x57422c41498596 0x17453741538b26)) (q (w 0x31d44c780b500be 0x17e0ef80b50656 0x187c0ef83d10b35 0x8e4326417f85da) (w 0x24820c1c8a5122a 0x18fc31e891b0902 0x8b667688ea8437 0x11d2121c0850bfd)))) (q (q (q (w 0xafc2dc432b810a 0x24a420343598622 0xe6621e863886b7 0x237a1d8ca2111c9) (w 0xf6e48f87bd0f2a 0xfb62188537146d 0xfd64358c7911d1 0x30321fdc5271031)) (q (w 0x1d8441444078556 0x1d82208c8a9100e 0xcaa21dc0790db2 0xf62195c7af124e) (w 0x22643d788e70112 0xd6608a835888a3 0x177222cc6411051 0x110420f44c79636))) (q (q (w 0x16663c688c089c3 0x26c22d6c4a907d9 0xcc418983110a3e 0x2aac17645dd806a) (w 0xcc40f186498542 0x21ac31c4677806a 0x1fd40dd88d7119e 0x198c46c8897097a)) (q (w 0x4ec40b46dd847e 0xa3415488df0dba 0x308c66a82f717c2 0x45401a833103fe) (w 0x166a33bc6770bba 0x12a430f83d10406 0xa943e3874f05de 0x3cc45683311466))))) (q (q (q (q (w 0x19dc1078035152a 0x83e2ee80350662 0xf463f581ff18c5 0x372461182f705d9) (w 0xd41988aab06d6 0x1ddc39a8b5e8cef 0x82413e8cbb0b5a 0xd4198802f061a)) (q (w 0xfb22d6c2a50552 0xa40e946dd874e 0xbbc0bf8a150dba 0x2a5456c80f30e9e) (w 0xaa401a83310b5a 0x74e2ee820f0cee 0x83e1bb83790865 0xdde21983f90861))) (q (q (w 0x2ea430f856507d9 0x1dfa1bcc0350662 0xaf41c943ed893a 0xaf62c7856506ee) (w 0xabc1bc83ed0eee 0x28cc06c82211946 0xc3401780350662 0x6c449343f9841e)) (q (w 0xaf45d4449d835a 0xcc41078a330eee 0xb641bc42bd806a 0xaf426ec1c309ba) (w 0x21b406d458f806a 0x9c2c788190656 0xdac133820f03d6 0x328c15e8151007a)))) (q (q (q (w 0xcc41fc81151466 0x3ac0178205006a 0x6b41f68378840b 0xcc451982bd040a) (w 0x13744744205806a 0x3ac01382bd040a 0x89c6654205806a 0xd4198820516fa)) (q (w 0x17541bc4205861a 0x159452e4267806a 0xcc45198ba90c3e 0x25ec4fe42bd841e) (w 0xcc451982bd0c0a 0x844133820f006a 0x816017820503be 0x22643fb815d07f5))) (q (q (w 0x6dc0d681c3188e 0x4ec40c42678186 0x3ac474832b057b 0x7741b181bb022a) (w 0x9c19886b316fa 0xcae18681eb01d6 0x23a449384751031 0x26ec5408b9a86f3)) (q (w 0x16c1bc84d30d7a 0x28cc0d080b7001e 0xbc0f581150662 0xbdc195437980f2) (w 0xcc41bc86b31496 0xcae18680eb004e 0x9c0e181351371 0xcac04e802f01d6))))))))) (q (q (q (q (q (q (q (q (w 0x99a102c035040a 0x12f2133c115004e 0x2142304105820a 0x1ef43b788288657) (w 0x25cc35e437988e2 0x2fe46c98ad887db 0x81413380350662 0xcc41f6426781d6)) (q (w 0x99a1f6c0f3006a 0x81401a83311b92 0xd42698ab6840b 0x23ba1fcc20504cf) (w 0x1a8c4d9834506ae 0x1fdc473823904e6 0x249c0d484dd804e 0xc4415f831303d6))) (q (q (w 0x226401a8331040a 0x3ac01383f911d2 0xabc6e5458f835a 0x143c4aa42af8442) (w 0x1b3c331819700f2 0xc4415f88ef0b26 0x226440c87f702ba 0x16b40ee83628b5b)) (q (w 0x28cc30582af06d6 0xc440db858f0626 0xfe401a8331040a 0x1372157c0eb004e) (w 0xabc1758bf9051a 0xafc18981eb036e 0xd419882050622 0x3ac01383f91132)))) (q (q (q (w 0x2141d78276855f 0x206415787af124e 0x7ac1fc88e90b1e 0xd419882050626) (w 0x235a102c0eb004e 0x1bdc29785ff0472 0x225c0dd81b1102e 0x8146cd8027119e)) (q (w 0x233c0e181d301d6 0x74c0758027040a 0x74c0e183fc83a7 0xdac0dd8362840b) (w 0xcb40ee81df0442 0x8840ef8ad88443 0xabe19681d307fa 0x74a1fcc7ab11b1))) (q (q (w 0x28fc48944dd8322 0x2140cb867f1366 0x192448f87b701d6 0x6c440088230e46) (w 0x228c19881e30376 0x824033458f87fa 0xafc08a810480cf 0x16b61988a950626)) (q (w 0x292c6288565168d 0x19c2ea8ba90c3e 0xcc451988230b5a 0x6ec400891f1182) (w 0xff42c78d730362 0x8140e988d91146 0x158a033c4dd055e 0x12f4340872d12ba))))) (q (q (q (q (w 0x6c42188829072a 0x2fe435c811504fa 0x26c417b86050622 0xcc451981eb1496) (w 0x6ec4038911119a 0xbbc0bf42af9246 0x4bc1578a950e9e 0x4be1fe88a90662)) (q (w 0x278c0bfc4d30e9d 0x9bc09782091556 0x17fa097c3fd0662 0x20a40ae808508e2) (w 0xa5c0dd81b1100e 0x22a43de812f01d6 0x19c31f83fd07f2 0x19e0e9820509ba))) (q (q (w 0x4be0d084a90861 0x2064042862711cd 0x1ebc44c88eb11ca 0xf2c09783790c82) (w 0x2fe414682bb0bb6 0x31cc08a82bf1712 0x3cc4b9861f1752 0x19c1988a950626)) (q (w 0x9a409d8dc283a7 0xdac0a8820586c2 0x2ea40e98dcb0562 0x2a5418980f312e6) (w 0x74e033860b0662 0x2014042806d0ec1 0x70c31e88a70f76 0x28240d8884f0376)))) (q (q (q (w 0xf5c4dd891080db 0x16bc54985ab0a7a 0x11c44c5828d0bc2 0x1a0c56689bf1232) (w 0x248c04284110cfe 0x213c03688a90f7a 0x117c0e181bb0362 0x18f442d406d9412)) (q (w 0x74c03642af9912 0x8145fc406d80ce 0xcc43058dcb0562 0x3cc4b98ba902a2) (w 0xcac40c41d3806a 0x176c09783ed0f5e 0x74c5c48bf90576 0x4544b98ba90c3e))) (q (q (w 0xcc454a831301e6 0x19c0368035004e 0x31cc2ed80c080db 0xc3416a82ef078a) (w 0x12a450840c18662 0xcc45198a9b0276 0x16641be8c730c0a 0x30418880d9005e)) (q (w 0x30619885c70576 0xbac17b8c7316f9 0x30619880c117f2 0x2df401782611945) (w 0x984357412f8622 0x182c5fc812f1b96 0x1a0e9c3311466 0xcc451981d30562)))))) (q (q (q (q (q (w 0x30b441a40c18182 0x6c45a381130a8a 0xd4504845f0576 0x70c60741138182) (w 0x117c0898d330a8a 0x1b406080351412 0x248a036c06701d6 0x282401a40c18436)) (q (w 0x2fc0dd8ddb0227 0x90a036c06700da 0x18f446e41d382ba 0x235a10dc035040b) (w 0x1d8433f89b3147e 0x1fd440b86f70a5e 0x237c0e181bb0362 0x90e036889701d6))) (q (q (w 0x90c46783c3004d 0x149a036c0eb00da 0x152442f424386b2 0x90c2af86f70ae6) (w 0x102c29e81eb0e5a 0xd340c688db1b92 0xcc455588d517f2 0x235c15583c3006a)) (q (w 0xb56033806d112e 0x22b433d8ab508ed 0x33fc3fa820711be 0x22b416a88170352) (w 0x1b41558331119e 0xb5603383c3006a 0x19c1e5821b11bd 0x28d4570421b85aa)))) (q (q (q (w 0x8244e3859d09d6 0xcc46998a170a8a 0x3034194832d0fd6 0xcc401a8a090556) (w 0x324463781c485ab 0x17c5d481510952 0xbc417b835f0622 0xb5455589f301be)) (q (w 0x13d202fc1130556 0x138c289837b1392 0x3c40aa432b89be 0x13d41c284a1105a) (w 0x2ea465282d91652 0xee422a84250656 0x29c05985e11b86 0x96c562826913ca))) (q (q (w 0x44c02f87eb0a92 0xaac16a89f3181a 0x77c0ee83d080bf 0x17e1558c0d00be) (w 0x9a405f86e1159d 0x17c22f81bb0bc2 0x86c16a89f31556 0x19c03682ab181a)) (q (w 0xd7c0db803880bf 0x15942e240398652 0x1b62cb894680cf 0x29e1c98a3514f1) (w 0x2ce05983a906ed 0x282a10dc5950bc5 0x190433a42d58aaa 0xcae007877c85b3))))) (q (q (q (q (w 0x20da196c2450ef1 0x337452f43598c8e 0xe1632383f686c3 0x2dca1adcc0d06b5) (w 0x337456443b999ba 0x3be26d80ee87a3 0x1052065c0f50195 0x18fc22443ed8c8a)) (q (w 0xfe6320867a87ef 0x432074c37301d1 0x19141e0410d8aae 0xf06355819086e7) (w 0x168220ac64309c9 0x191c33e44498c7a 0x1376152880c88ef 0xd8226fc58910bd))) (q (q (w 0x159c1d380030efe 0x1bf2272c97f108e 0x70c40c44eb86aa 0x1ea2289c0950a36) (w 0x144c28dc76102ba 0x151628e81b1109e 0x44c075805f069a 0xb3c0604555806a)) (q (w 0x248a2abc03f144a 0x1d42d78a930a7a 0x3ac285850d0aae 0x22a448288cb1232) (w 0x2f841a58279055e 0xa344d98acd137e 0x74c0ae867f0d06 0x1ef41a9834f0ec2)))) (q (q (q (w 0x70c2a2884f0a26 0x22a423885550362 0x3ac28e805f017e 0x5b4488850d100e) (w 0x142c28489070726 0xd40c8863d119a 0xd5c2a240758226 0x249440288a71ad6)) (q (w 0x143402f80eb00ea 0x7ba03ac113006a 0x1dc14189f30616 0x5b45f18acf04be) (w 0x1b6589894700da 0x303428585091192 0xd40c880750556 0x233403640778226))) (q (q (w 0xaac60680770c7a 0x644285850900ea 0xee2036c113006a 0x11fc053407588fe) (w 0xcac02d85c109ea 0x82460f80b9159e 0x8bc32e8283050e 0x33cc1a488751402)) (q (w 0x1d840ae867f1366 0x21c45380bf06ae 0x70c42788050f76 0x17c20781b10376) (w 0x44c01a819100da 0x1de49288c91206 0xac42f085c11609 0x29e31e88cd120e))))))) (q (q (q (q (q (q (w 0x2e6146898b1405 0xd3407584710691 0xca405c8be11556 0x26cc4df80a710b6) (w 0x1d840ae867f0d06 0x213c40387bd010e 0x6c40dd81c30a6e 0x246445485c700be)) (q (w 0x64415a80770c7a 0x9e2053c113006a 0x7ac10480eb08e2 0x281c4df83950ae2) (w 0x21c3b0815d0d06 0x6c440387bd109e 0x14e40dd843508de 0x17c4548543014e))) (q (q (w 0x1dc31e819100da 0x1d2053c113006a 0x17c2078a790712 0x1d631e88cd120e) (w 0x251a157c1bb0821 0x233448385c70172 0x2fc268859d0996 0x5740cb8683137e)) (q (w 0x21c45481bb100e 0x29c03a81c30f7a 0x1dc31e806d0322 0x2464089803500be) (w 0x1b601a80770c7a 0x1b441481b10225 0xd601a80770c7a 0x1b63de863d0f75)))) (q (q (q (w 0x1d6453863d1151 0x103c63c81b11895 0x372c003830e80ef 0xd4198860b1016) (w 0x19e1e38066814f 0x29bc03184ed16f1 0x194104827b04fa 0xa3413b80cd01d6)) (q (w 0x7ac113883906d6 0x124c5568d59061e 0x12cc2568135027a 0x19ac4df83d7072a) (w 0x2ea431283db140e 0x134c0ae84410d06 0x20a43de88a9055e 0xff40d881c3119a))) (q (q (w 0xd4198805f081e 0x8c441440658c7e 0x23bc0d881c30173 0x19431f864700be) (w 0x2fe197805e80cb 0xff40d881790e45 0x134c01a411380ca 0x3340418068826b)) (q (w 0xb3c146890b019e 0x1754060836b0412 0x22fc05382db05ee 0x7043ee884d11f2) (w 0x4d45d482210cd6 0x26cc45185930b5a 0x26b4198891f0cfe 0x1edc04380bf0d06))))) (q (q (q (q (w 0x17c0d888230386 0x1941fe8d8b006e 0x8244cf4037806a 0x3aa034c0350662) (w 0xdc0f180691b1e 0x228c1ab85ad0692 0x2fc33f89b30226 0xff448f81b11046)) (q (w 0x200201bc065006a 0x201a032c8070c7e 0xff431f80370376 0x20e0dd83fc80d3) (w 0xde01b80691002 0x103c55883cd0219 0xd4198862500be 0x2fe1ab824280d3))) (q (q (w 0x13a41e840cd82ba 0xcc4312840f16f2 0xd40e1813500d2 0x1c8c05f406980be) (w 0x2004451891f1046 0x6c401a80370662 0x9b431940bf8376 0x1b443f2882906ae)) (q (w 0x1d5c3a6868713ba 0x4542f885730d42 0x99c5d486250e62 0xcc402f84d319ba) (w 0x6ec0d88037006a 0x3aa067c0bf00d2 0x1cc4220803705e6 0xd419880bf112a)))) (q (q (q (w 0x17c0d8881100d2 0x3cc0bf87c6817f 0x824660851f1556 0x202c0678895017e) (w 0x1a401a83310c16 0x1ef40668c4680d3 0xcc4034879b0f4e 0x6c401a851d006e)) (q (w 0x267a034c1bb0386 0x2fe01a833103be 0x20d41868aad0969 0xcc452580bf16fa) (w 0x4541d940bf806a 0x17c05f83130142 0x9c45880350662 0x2fe03480371696))) (q (q (w 0x54c3fb803915b1 0x226408a8819012a 0x2a5418980a1057e 0x22c401a833100be) (w 0xdc5a5802711de 0x19c25a403980d2 0xcc4282830d0612 0x8344dc8cbb006a)) (q (w 0x2d2c01380bf0072 0x1a401b80350662 0x186455e8c608073 0x824660851f142a) (w 0x1d3a033c0350662 0xbb422382ef1b9e 0x2a5401c80670662 0x16c429540a1806a)))))) (q (q (q (q (q (w 0x432066c43d017f 0xe042d8852d096e 0x26dc378871f002a 0xaa465d81cf1372) (w 0xbdc302836b051a 0xcc4525899f1362 0x81c01a806900ce 0x292a00ac0390142)) (q (w 0xc44189873d155a 0xcc402f840f0276 0xe600a8003006a 0x118408a875f0789) (w 0xd419882ed03be 0x2064033c087006e 0xe402f80690f5e 0x19e033805e8143))) (q (q (w 0x14cc29885731979 0x21ac3da80cf806a 0xdc050805f081e 0x19e03387bd0f6e) (w 0x208c41480cf1041 0x21ac01c803700ce 0xe602f840f0142 0x292c0ff82f70019)) (q (w 0x5404d860b1016 0xd419882a917f2 0x9141b1400d8072 0x6dc0068b890502) (w 0xd4154809b17f2 0x1fda006c039002a 0x4540db8c47020a 0x2a5418981ad057e)))) (q (q (q (w 0x226406180350662 0x7740db812a80cf 0x19c1088b5103be 0x345a5802711de) (w 0x1a401b80350072 0x173a006c0150006 0x23bc0338039924e 0x103c5a5802711d2)) (q (w 0x286034803700be 0x1f1c3a784a90405 0x2a5418980a11556 0xd4198860b1016) (w 0x3400a800b001e 0x17c2078038802b 0x2d2c01388ef11d2 0xdc00680150412))) (q (q (w 0x179c168403980d2 0x2b9c319815f0a06 0x277451f8c170d6a 0x2861ab89b3159a) (w 0x9e424e80951031 0x8e405086a304e6 0x6dc3fb832311ce 0x182c17e88990072)) (q (w 0x23a402f81eb006a 0x8245a5802711de 0x1a401b800d002a 0x20a40d687bc801b) (w 0x33ba00ac0950112 0x246201bc0350662 0xd3401b82bf07b2 0xd400a88a917f2))))) (q (q (q (q (w 0x98426f403780be 0xf644c386708073 0xdc414891908e2 0xd3402f88a9002a) (w 0xde01a833117f2 0x30cc1788b01025d 0x182c4058311005e 0xd41988bf9001a)) (q (w 0x226404a83d8805f 0x190401340699032 0x239c0d680688143 0x17c01782bf08a2) (w 0xd45fc834d04de 0xbe0f580370142 0x185c1be84a918e1 0xd4198831101b2))) (q (q (w 0xec42af4037801a 0x23ac639857311ca 0xdc18682ef078a 0x22413b86a50e5a) (w 0x17c13783310f5e 0x29c15d828d03d6 0xbc00682b1056e 0x2ee44fd4069806a)) (q (w 0xc341e286850ae6 0x9bc2e38919006e 0x5413b86a50e5a 0xac415b80a70142) (w 0x7ac1468035001a 0xbc034805f004e 0xaec09d8378804f 0x4546e4836b051a)))) (q (q (q (w 0x3405083310626 0xeba017c027006a 0xa34472898b0c4e 0x2b64475836b0ee2) (w 0x2a5415f83311b92 0x19c3d780891132 0x9c01a800d11de 0xbc473805f005e)) (q (w 0x1a1c25e82bc804f 0x23ac1d8855f0e66 0x7ac3fb8573022a 0x2e241af82f10622) (w 0x239444c89f301be 0x3ac00682ab1556 0xbe01a8331004e 0xde0e7850509e9))) (q (q (w 0x2af4458832d033e 0x98c251825b0506 0x178406b8be308e6 0xbc0538ac504d2) (w 0xd419889f31602 0x3ac155805f081e 0x712033c00d004e 0x1e44033806981de)) (q (w 0x9a42f080d70046 0xbc0538549158a 0x27cc02f840f1602 0x3401380eb0556) (w 0x1a2017c0350662 0x178406b80230f22 0x7742a48ac504d2 0xaac4f9805f081e)))))))) (q (q (q (q (q (w 0xd4198802701d6 0xb643884023801a 0x24c438a8cbb136e 0x9c075858b0332) (w 0x45455e8079005e 0x26c01a83310622 0x2ea425b8151038a 0xd8c06f82f70622)) (q (w 0xcc401380eb13e6 0xbe011800d006a 0x6dc1af84dd014d 0x17c2078abd005e) (w 0x3401380eb13e6 0xbe01180350662 0x14c60c846901b5 0xf40e28249001e))) (q (q (w 0xbdc1888ba902a2 0x81c0e880df06be 0xbc1448287145e 0x27cc305880b0046) (w 0x3401380eb0556 0x33ba011c0350662 0xa1c56281d101be 0x2a3c4f9860b1016)) (q (w 0x3ac15580230352 0x3401a8331004e 0xe0c1318036805f 0x17845f184a308e6) (w 0xc4c06f80a704d2 0x6840cf80a90622 0x6a4547802f157a 0xaac4f98023035a)))) (q (q (q (w 0x17c207802701d6 0x8e01a800d0662 0x3401183cb0069 0x14c40528324801b) (w 0x9e10485708047 0xbe0aa81bd0075 0x19c201ac32109b1 0x1b640cb4037823a)) (q (w 0xf622c88188077 0xb9a029c11d0a4d 0x474230405f887e 0x1a667c881880cf) (w 0x30a204dc12901f9 0x136c25840a189c6 0x29e0498198814b 0x86a061c43d1145))) (q (q (w 0x10e468340cf854e 0x166a06cc3970836 0x1ce206fc3cd0bb6 0x273c25e40ef8b62) (w 0x4161f5837e81e7 0x4b2089c3cb00c9 0x25c44dd843100b6 0x4ae00687ec80b7)) (q (w 0x962096c7bf0642 0x157a047c237011e 0xf22097c21f042e 0x227a09ac9a30806) (w 0x222209dc8a10a7a 0x8e44be413d93c2 0x3861de80e082ab 0x174a0bfc43f0a61))))) (q (q (q (q (w 0x214411419f8ea2 0x190448c41c58f6e 0xc6338ad683a3 0x1b2412d824910be) (w 0x7fe4f982ab1602 0x1c5422d85c90891 0x6f44ea4207830a 0xb8c3c4420d8b8e)) (q (w 0x17da108c6330ba2 0x16c42de8b9705ba 0x341c682820d0422 0x15b4307821f0afe) (w 0x17cc3f887e70ff2 0x1dac3a5812d09f2 0x102c3ae81850ef6 0xc6c3f6420d8c86))) (q (q (w 0x8442de821b801a 0x12fc2918d071716 0x1d2c3b5877b041a 0x1fc43f387f9030a) (w 0x86a106c5f30c86 0x1f9c3fc87ef06aa 0x86e24f88048423 0x2a1418180e508f9)) (q (w 0x196c00682df0fda 0x14fc415863904aa 0x102c361875d17d2 0x1844658858109ce) (w 0x1c9438181850ed6 0x148c6838d0513ce 0x13f4106821b097e 0x1fc43f387f909f2)))) (q (q (w 0x1fdc40285f30c86 0x2e5c16f85f6841b 0x190c3088cb10b02 0x1b7c10885bd0be6) (w 0x11243ae85bb0dc6 0x1f9c3fc840b0b6e 0x17cc1fb86430fe2 0x12e425f81850ed6)) (q (w 0x8343fb88050c86 0x61410387e88423 0x190c3fb820d0422 0x704103c8050be6) (w 0x41b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073959),(6,183),(8,1288072927291629590),(10,68175022907407),(17,7600761199083632992344),(18,109962371203209),(19,1040455772025577647),(23,534850550051423518200377278598),(24,14497235079),(26,4722911482202137485337),(27,16624464202816157001129998),(28,1121528813870096560),(29,70370824765454),(30,123155906568222),(32,2535548817783202240660741470543901),(39,37783101309046414865981457),(40,307042983687451524422865059874),(41,576490990953775129),(42,1117024664487215311),(45,8523368653936427319490),(47,576514084792033297),(50,131951865372700),(51,576490990953766926),(52,8265069173412978876431),(53,11142617133720371707918),(54,136349106577424),(55,9150512881256066572303),(57,37783101318056363772248104),(58,16644055098),(59,5313171252768238329886),(65,16107413633),(71,38689426612764127604891659),(75,1582191371073917348503010435743750),(76,927820695726317583),(77,7748434236364347834515),(80,9187523509178924023961),(81,132505044328590),(82,136903291773078),(83,1288072926217814023),(88,1040445877024710791),(89,113813212225671),(92,711647914283884559),(93,8892371100401353334978),(94,127008761110697),(95,37783101309056311880015901),(96,15100551282),(97,1080917242319331386),(99,576519582752784426),(100,4722884429266077171738),(101,990905181410615443),(102,37783101309056311812907037),(103,1121528812326477993),(104,67133275189388981916361330632406958114),(105,932341339932188702),(106,1013428677575835851),(108,8276094666767776804783863443873858),(111,1049465171041722536),(112,136128400686889749762659555718424179056646),(116,2028471242300489109506482273075206),(117,1425454),(119,13577366650333239771216),(121,34758794277440158806810646),(127,118761148637319),(128,9150269686871960772624),(129,94907392157221485462020122),(130,14795212040019890470978),(131,10671513742),(134,9187559539076260069576),(136,1121528813870399654),(137,1121520012743417884),(141,8301854575173032886406),(146,14462490561363849658374),(147,9150593952648576835612),(149,10469425180),(150,702645112874147868),(151,1612345298024603689),(152,7637776301465502171283),(154,1121528813870227632),(155,1819518574713471015),(156,96217939001479),(157,126451555524666),(158,1035927977571672118),(161,1026934526239301767),(162,9187564043226314096814),(164,37783174879836731571675161),(167,156546505472354227302322950545310788698118),(169,37781108803954885181751310),(170,91277847448039477437923375),(172,1012721392766761445256419581966),(179,163425615864559321056148537350),(180,6715331001493094449206),(181,123615100291544634567647238),(182,132506655137993),(187,15369773084),(189,118761350373577),(191,576514084523597841),(192,136904768684233),(193,576523427687817254),(194,3383424),(196,1080926589241925649),(200,16644964481),(201,1288046537603203086),(202,157232243359766),(203,157232243359758),(204,157232243326990),(205,18136064199188363872485390),(206,94905289052747901348233258),(207,576522881690370096),(215,1085481871218172070),(226,8855148803294063091727),(231,873790146729820294),(232,8657911905),(233,17833426938439130755080209),(234,124804368777350),(235,14905419600110310195234),(236,873793445264703622),(237,11585257908558595743775),(244,576527279736946744),(247,15638012054),(253,10847144907794660253702),(254,14496686215),(255,9187564042673739710639),(256,571997214079711165617330774162),(257,15503769766),(258,1117005965943611470),(259,74961665660082299775885340),(261,127008761045127),(262,74959156889377476394754076),(263,13893132430),(265,1035927981128999046),(266,132502963167313),(274,8486322008206566809616),(276,11585118260682304167978),(278,7651196952),(285,2170465435547780508135207559380998),(287,3506304),(288,10994736874783114616842),(291,11678351531),(292,11544125578),(293,96216798019623),(297,4685796227187843842207020359032854),(300,4722830383870988599310),(304,1121528813870096557),(306,9187577558973267247304),(309,71636972226331059042861204),(310,1080950780377014302),(333,113810125013131),(345,9187564032778806075537),(346,16175128745),(348,1121528812259319953),(361,282270278373146871828672757766),(362,130304208887976),(363,12215287987),(368,1000293334991506301463919132706),(370,10551974491763392094230),(371,70375254491216),(376,136904768463029),(394,8412728723540218077378),(397,123617129618052973334986786),(402,70375254491224),(405,96768768565387),(406,1085463729074856075),(407,1288161449923706959),(409,1085463728604979342),(410,1085470876437438617),(415,1585329197751697487),(428,1585329197751697425),(429,1085489020795371696),(430,1612416766616059942),(432,118760544723082),(441,911196409776424050988820471856),(443,113813212414094),(447,14794739153262386675778),(450,1855545175393804336),(453,2066283055127776673814),(455,8855364983771751915550),(456,1292565532004139034),(459,1585337444088905816),(460,4612194984015663063088),(461,1468216364308684806),(462,1468229558448218118),(464,1121523315976560841),(466,7637740263871517638790),(469,15099969566),(470,131956428611680),(472,1035951067315855456),(476,1035946675645563080),(480,131953811882113),(481,123159127793742),(484,1121528813870252208),(485,16712081633),(487,8597218666330316988586),(488,1049465171511754958),(489,4722848400468722704410),(490,14462468055461750177808),(493,72543149884022639846219802),(494,1486230763086635018),(495,1486246156249423882),(497,72543814313632103021019278),(498,8855473083357954695207),(500,9187505471139035340972),(502,4464634536726975152184),(506,1080987069696835665),(507,563013732679901276),(508,68725987016733),(509,8264852984138190503958),(510,16107962497),(515,16175112367),(516,927820695726727249),(517,3440768),(518,136353267228750),(520,1288116365316554766),(522,544997684231733304),(523,1247046469598402444111371694857565554346160134192789567779444947017800),(524,100957481266335730660638790),(525,1585337444088873040),(526,1504246261309063182),(527,1504246261309030414),(528,1504245711217672206),(529,1585329197751664657),(541,644085119417835549),(545,12322785372643577421855),(550,1585337444088905808),(553,1585320401323098192),(555,111225640025575111036100625),(558,7158124910807975280774),(560,70370824732686),(563,576524531696156754),(566,10552226713686711427089),(568,8321884203),(570,1771099121151404851214),(571,62128917250127),(574,185823102918674),(576,136905372737650),(583,127007485771923),(584,921139219441970303187357696050),(586,2066283061724846407694),(587,1080962878159519873),(588,990909029567119509),(589,16711999657),(591,563016481593032760),(599,1121523865061097589),(606,1288061931101593622),(610,94908277609961269970452530),(611,72846488539944671661162690),(612,297135835857880420980431011864),(615,72846193301955953345216706),(618,576491542320398358),(624,12322933991431280402446),(626,69823878815972524306120878),(627,3539072),(629,114852675792886373519155245),(632,203417369329699),(633,3408000),(637,123314123386407213708361757),(647,1040456872140914830),(650,1585333595798102089),(651,38689205310393581507395606),(652,3473536),(653,2213875024314985848846),(656,123155973406748),(658,576493191252230170),(659,70370824765462),(660,100953275647418391828496463),(663,927828394320977935),(664,70375254458448),(665,563012083009781840),(666,4722884455657577693222),(672,194621209362531),(673,227),(676,101166815223965),(685,1585329197751664719),(695,127558852665510),(701,1288059732078313497),(702,12987196947361572855838),(705,7627077366491404415415201427030088),(706,13282196222757367775272),(707,163354646046384696539016463816118745096239),(710,8412692695292820635790),(712,136904701575337),(713,11585118260681968443421),(717,1080992019110232232),(718,1117020816129196200),(719,9150666051479267508390),(721,576524531696025650),(731,563016481593065532),(732,576493741612089370),(735,13429788193594314162220),(737,16108069036),(748,10551803352778528759833),(766,132505043869835),(768,91282385702903913231278094),(769,1666466566462398514),(771,127008090218646),(772,4612194984014454849553),(777,66526963761232),(780,873796744135131270),(785,563012083009732650),(788,127007485812883),(791,120951849705499),(792,4722848401019082522671),(796,563012083009585200),(797,174245343079359018887799839951105105870879),(805,14351864145614343323654),(806,576487143736950822),(807,14499438098204019736582),(808,55011991501149145550733358),(809,14647012050793696149510),(810,14315123789751604543522),(811,14942159955973048975366),(812,15089733908562725388294),(813,15089887040847405711394),(815,4722830383871055749134),(816,576493741612023834),(817,3514655),(818,3547451),(819,576504185093275665),(820,871584748658467005222938746972),(822,2066283061724846432270),(823,4722884429816101527578),(824,1734183115005848895502),(825,3449113),(828,62265509583912608484024342),(834,8657977441),(835,3547423),(836,14647165183078376472610),(837,16174686254),(838,14499591248083033849922),(839,1035913684591624253),(840,75264524628598618725155010),(843,3350823),(844,3186987),(847,247607957310063223079140941863),(851,1026944424931426504),(858,109412398870107956040917039),(859,3187043),(860,8412728724089973891266),(865,3547447),(867,960671695881713977011655163933),(868,8486322025807343861928),(869,576504186167091222),(872,1288072926217814033),(873,30226244894692669781499910),(874,80273610948675),(875,3219787),(876,2351232),(877,14647165200672710262850),(879,14942313105852063088706),(881,15052993570294320398402),(883,1837511533753065478),(884,1035908187906162790),(886,80273610948722),(888,1080944184179867760),(890,3383631),(891,927828395126538267),(892,4665464295148688608783003817214086),(893,3514703),(900,120960574898330),(902,307039356319737415769300418588),(904,702641815480746012),(905,1288055334031769617),(907,127007553347789),(908,616563963442849776632230658182),(909,12323397862743259406350),(910,11437499272096421175334),(911,80273610948714),(913,1080950782457413659),(915,8276119424661462350836712159436845),(916,1121528813870317779),(917,123314123386405014953541657),(918,3449191),(919,8264843959344266731547),(925,13577366650333239574576),(927,3481963),(931,307042983687456028022492430370),(935,1121515066753458342),(937,100615448510578),(938,13577312604388663763017),(940,13577312604388730871887),(941,2353044271366085089298874074783786),(942,3449203),(944,1288061931101593614),(948,1012654900665982928595003195398),(950,1771099123350428106766),(951,1771099123350428106769),(953,576477796478664718),(954,51509613241051774149857492653679403030),(960,770185909051547674),(961,1035941174060408966),(962,113812541137055),(963,11142342353119804121105),(965,1080927140004159539),(967,2353044272575195376354240345006122),(968,1008923428546789520),(969,1288055334031802385),(975,15369625702),(976,97318524043280),(977,98967590600818),(980,1292566082363932698),(994,684627416971264024),(1017,16443146375),(1029,15369437304),(1033,1085497266461343889),(1045,563013732679901244),(1046,7158129430352400441490),(1048,819735405792378934),(1054,927821796849270862),(1056,810742502202261534),(1058,5387070839946763231283),(1059,127008761307302),(1061,1486230763086635051),(1063,136350046101534),(1065,10552551020138882097206),(1066,11142914363599129722894),(1067,68725986951197),(1069,98967590600828),(1071,132506721845420),(1073,116009685147786),(1074,114852675792881974466011165),(1075,932341340804694163),(1079,96768768434215),(1172,1026942225639678146),(1173,113813011112078),(1176,3383583),(1177,1026940026213752974),(1178,2941231),(1180,9150621011629736509529),(1181,9150666047626010296409),(1182,932357836364963985),(1183,3449209),(1189,38689205292379182997913622),(1190,2028404386284037923462673126735878),(1199,8855148803293056737310),(1201,3481959),(1205,13651707639209487368242),(1207,990907380299702411),(1211,2547999),(1213,8412670175645416308881),(1214,11142297321521979711530),(1215,8523413689381267292294),(1218,1040445325188653191),(1221,11142315338119512449038),(1229,109416679050699346069438506),(1230,824246152782233734),(1231,9187559539074112323751),(1232,10551974489564368805902),(1233,1121528814205984944),(1234,1044962122311065775),(1235,16712007833),(1236,569511057688933808552142848134),(1237,3514721),(1238,3481935),(1239,3449143),(1241,3416379),(1242,2580767),(1243,80273610948732),(1245,127007553347786),(1247,3481903),(1249,8264857495984155508782),(1250,1396217593001721878),(1253,79172958330896),(1254,316949224343213723158590046230),(1256,1292563883072208918),(1257,576504185093308433),(1258,8855139796093801996316),(1259,3547439),(1261,1040432131183337622),(1262,3416445),(1263,136905573728409),(1266,932341891634380959),(1267,14315123807345938333762),(1271,1597590),(1273,132503769120943),(1282,7969939295830436675730),(1284,16644833409),(1286,131951596937240),(1287,136904768757944),(1294,711631969956159518),(1297,1040455770549117063),(1300,96768768532615),(1302,13872496542762679066649),(1304,1035914786183626779),(1312,1116994424628682904),(1313,1000289707918863523600560095266),(1315,132502963200105),(1316,1085469226834428073),(1318,1080943079298834479),(1320,5050894460773731803735194545209366),(1323,113812742193233),(1332,1116979576859156510),(1333,3416435),(1336,96768768688143),(1337,11142315338119445266446),(1338,136905372663977),(1339,9150593954294085918775),(1340,72846193360509896266252482),(1343,1630414672786972770),(1349,828761299295240348),(1351,132503500562588),(1353,13355929156955920621615),(1356,1049435481946030249),(1357,8892357580805304344770),(1359,5829855740962542395422),(1360,87421510336535),(1361,13208332681418425950255),(1378,103915594293390),(1379,8486322025257252274310),(1381,11585073225236054728730),(1382,3416427),(1386,74962293196215705662775468),(1387,96768768655499),(1389,8486443636193032790150),(1390,1121528813870399695),(1392,1085491220020134095),(1394,1396207697464320022),(1395,14020088508102268911676),(1397,63144374267366975972841018894749884426),(1399,127007486197902),(1402,1026942225169875094),(1406,14496882823),(1407,14094508182),(1408,136905372336297),(1410,1026944424662892738),(1413,136903292166328),(1414,8855364996965891448886),(1417,1026944424931295426),(1418,7600878300365559554063),(1420,136903694680169),(1421,8892357587952331268290),(1422,136904768684244),(1424,136905573728361),(1425,69289822828910869462437631637948964890),(1426,7261870236196289693586831184281622),(1429,6715398548333900587023),(1430,8855446057364291846193),(1433,136904768684201),(1435,13356005721448725102666),(1436,1288072926217846801),(1437,136905372664009),(1444,1292563883072307222),(1461,127008089751687),(1462,114363102478471),(1463,111225787599529900205940815),(1468,136904298954960),(1475,1121523315976634537),(1478,1121530463808970968),(1479,2535581007851665260734022372622370),(1483,2535600816102142132265419658395682),(1485,127008090243279),(1486,1026934524561440903),(1491,1666466560019808338),(1493,96768767647783),(1494,132505111461993),(1497,9187564045974489211056),(1498,1765467133854670854),(1499,87421509361679),(1500,13208386729564038815782),(1501,9150431837357253959832),(1502,1049448126799470726),(1503,128106460790951),(1505,927820696397815889),(1509,14496194631),(1512,1630361895557636173),(1514,15906463915),(1515,492747810991224017340240771176099479879714),(1519,136904701657289),(1521,132506990485680),(1522,132506722107537),(1523,1026942224498704541),(1524,13652112894998512156756),(1527,136901546647657),(1528,127008089825415),(1536,990911228590743706),(1540,8560329705972183711912),(1541,100616455241874),(1542,16175112368),(1544,136904701452438),(1545,8265082710607388655760),(1546,136905574121529),(1548,1121521666105114818),(1558,127558852821199),(1562,921139219441970303187357958226),(1568,132505044336841),(1569,132506722107595),(1570,113812742193227),(1571,86867861291024),(1572,8117513262163739984015),(1575,1117019159747502185),(1578,851280396406726710),(1580,1085463728873414798),(1581,1085463729074946190),(1582,932356186829086859),(1583,896312544523829383),(1584,96218408665226),(1585,96768768704678),(1586,936862535235526815),(1587,1049465169229701254),(1590,96218677100583),(1593,1121530463808970936),(1601,1117019159076413545),(1602,1117019159009247337),(1603,1026919682966675598),(1605,6715326496793754263686),(1606,132503500611645),(1609,74961997935707891241967775),(1614,124806650757288),(1615,74962256293718160435437736),(1618,16443400372),(1619,131949516464240),(1620,9150404784419448447030),(1622,136901815558313),(1624,113643749955257346237980728),(1626,1012654900665982928595003260938),(1628,86863432089624),(1631,8855148803289835233310),(1633,114363102224523),(1639,11437499272096421175318),(1643,8486430115490425069607),(1645,15975362285431414972430),(1646,1769667),(1647,100059182391339),(1648,1008889887535808604),(1649,1008905284121591904),(1651,792729753228730503),(1652,1035926881885814886),(1653,15100362776),(1656,132506722099345),(1657,11585672257869074858031),(1662,8264789916150080593935),(1666,122408351372412926619615298),(1667,123315045737123898500644930),(1668,222109000056931),(1669,10847144907794660253719),(1671,1914089222441812010),(1675,117570471193471488694116358),(1677,9187564043776405405867),(1681,117570471175457090184601610),(1682,4125806661722910743014263376384913609589063714),(1683,11437526291494759424041),(1684,6288294709540321106910483858055195),(1687,1360184397399408654),(1688,122406174417886809864421391),(1689,1085495068646301872),(1691,1085497266528444561),(1700,66497856833793073716871316),(1701,1602473784304346536324238242103311),(1702,5756032695184325312527),(1703,9187527987483609186358),(1707,16617053857906804222867422093791944710),(1711,1693423836756484184),(1712,1121528813870317752),(1714,702630268997738589),(1717,136351119769643),(1721,1080962878159519856),(1723,132506721951920),(1725,108203104088588605979025455),(1726,11437733490063571353655),(1735,131948911910955),(1737,1080963428250927248),(1739,927828388549615631),(1742,10551893426970099425297),(1744,702640708787593232),(1747,15200680128819680215100),(1751,9150512885652569923662),(1755,648550235332927503),(1756,1116976278793887833),(1757,1116978477548707933),(1758,927827291655610446),(1759,1080949679992873053),(1761,72846488427326089177825432),(1773,16712081577),(1776,9150593986187239162008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2261234 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b440f5856f0fe9 0x1f943cd811d060a 0x8fc33181b10386 0x32c43fe84e70d86) (w 0x6143b586110ae6 0x4b43df85f30c86 0x4ac1038805041a 0x25f46988d088257)) (q (w 0x1502096c2391316 0x75c35b8d3104b2 0x4b414882950caa 0x2012096c2390d6a) (w 0x190431e87f70902 0x5ac3938654840f 0x8a417f81931a2e 0x1cfc33286870c76))) (q (q (w 0x9e40f981ed0a32 0x208a0c9c4e713ae 0x442106c8290a66 0xe4a003c007193a) (w 0x5ec1dc421186ee 0xe9c3cf821082f7 0x65403f8d168423 0x2bac344421b8332)) (q (w 0x16a42d381c9009a 0x1ac435b86990a82 0x152c2ba829d0d5a 0x1cfc4ee8255043a) (w 0x146427986390a66 0x6d43ef42218b62 0x8c60d888ea844f 0x2d2211bc1bd0fbd)))) (q (q (q (w 0x90e08e857b0642 0x2232131c1ab1049 0x1ee2033c00d00ce 0x6dc4014267835a) (w 0x9de0e188ea84e7 0x200c20488571245 0x9f620781a9035a 0x19e04a868500cd)) (q (w 0x198c3b081b51005 0x25403387df047e 0x2294342827d104a 0x76c491406790e6) (w 0x200c3b0867f1366 0x6c40dd8099104a 0x103c03388eb0386 0x23aa033c8a510e6))) (q (q (w 0x139c04cc6850182 0x47404281990d0e 0x306006888d10e6 0x215c1fc84450e55) (w 0xa3c32d81a91006 0x23f446188510526 0x1a1427989b30452 0x223449181b111d6)) (q (w 0x209448a8239001a 0x76e43988a50182 0x5540f588471219 0x14644df81db0306) (w 0x22340d888eb0d0a 0x24542a188a5001a 0x19c46d80c1104a 0x1a1413b406790e6))))) (q (q (q (q (w 0x22342ec82728183 0x19c1334183801a 0x209436c818283b7 0x19c3dc80c103b6) (w 0x30611b8067914a 0x8e412c808504c5 0x2234439890d122a 0x19c3ef88a5001a)) (q (w 0x64a0c1c0c10f72 0x23f446188510472 0x6ac4128085122a 0x2294006888d10e6) (w 0x3043dc80670fbe 0x30649181830ab2 0x30434281c111d5 0x42033c0670fbe))) (q (q (w 0xaac14440c1823a 0x64e13d885e8307 0x76e2c989b50ec1 0xd5c0338781050d) (w 0x264401882502ba 0x8b2114c8a51246 0x223459185d90a02 0x34643836906ce)) (q (w 0x23fc27384f30d0e 0x248c114815d00ce 0x229440188250132 0x200c04c88250876) (w 0x215c4754229914a 0x2ef2116c43508be 0x1bb42f281570262 0x330c5ea80330cc2)))) (q (q (q (w 0x22941438289045e 0x2d421784310132 0x246c11682ab00ce 0x2294401835700ce) (w 0x369a098c2291246 0x23ac2808915030a 0xd5c04c81310362 0x8a449188a51006)) (q (w 0x2b9c28082308263 0x16bc69b422d9246 0x215c31b84350812 0x246c0d888eb0a02) (w 0x24540c2877b045a 0x8b604c892300ce 0x8b2118c43d10ad 0x200c1ab82290262))) (q (q (w 0x1bb2098c923114a 0x4c2116c16f02e2 0x14c41242378376 0x22340da81a90fbe) (w 0x14e04c8131001a 0x62204cc1dd1531 0x62603387a10556 0x1b22131c7690e55)) (q (w 0x1e8c1a6822d1a92 0xce4250882b0fe6 0x189458e85f105ea 0x182c2c285590c3a) (w 0x200c27b84b700ce 0x341439b857310ae 0xb9c29883bf001a 0x1cec299821d1186)))))) (q (q (q (q (q (w 0x245449181850e96 0x1382133c8fd0d0a 0x88446d8825010e 0x20ac1ca8c2d034a) (w 0x130c30685690fbe 0x15cc13389211906 0x248c42b85331006 0x19c1378543122a)) (q (w 0x1a142988519135a 0x8862c48d1a834b 0x99e2b0839506c1 0x97c12285df0ae6) (w 0xa1c14481eb096e 0x84a139c06700f2 0x9cc6738277801a 0xa1c1448221121a))) (q (q (w 0x14c4580872d00f2 0x69448d80670816 0x9dc56b42738d0a 0x9de03382490006) (w 0x102c39681eb04cd 0x1be2133c4b70d0a 0x7f43a981a11536 0xe5425984ad08fe)) (q (w 0x19c25b88c511fe 0x109424c40d781ae 0x35c20f88db1536 0x62c2b982670512) (w 0x91412e85e10bbe 0x55c13b825f04b6 0x26b446288ff00a6 0x200c58084f70a32)))) (q (q (q (w 0x246c033853110ae 0x1a141738923034a 0x1b22029c90d04e6 0x19c5808053001a) (w 0x9aa029c1a51236 0x8b46bb885f0942 0x16244d18b8d0726 0x2cec02981351446)) (q (w 0x13dc25b88c511fe 0x19c0d2891b0a62 0x248c42b88030a86 0x89a029c68505ce) (w 0x200c02989210986 0x1a14298892310ae 0x174416d8b9680a7 0xa9448d87a30ba6))) (q (q (w 0x230c42882ab0542 0x6143a5828d00ce 0x14c402982e70916 0x35e49089230d0a) (w 0x1e8c2e983371631 0xaac15082a51236 0x12dc0c2874b00ce 0x14c14686850a62)) (q (w 0x6b4114405381ae 0x4c206bc7b9036e 0xb541f489f306be 0xf242f083cf04be) (w 0x113c48d85e3019e 0x10d403388ff01ae 0x35e00680530312 0x6f40db8d6519c1))))) (q (q (q (q (w 0x248c06b89210a3a 0x69602984090263 0x10c2113c9a10fbd 0x2292114c289177e) (w 0x1e40da88030ec2 0x19c00685e30452 0x20941148079044e 0x113c48d85e31926)) (q (w 0x35c0d281310f72 0x10d40c4800d111a 0x19c11f866300a6 0x8a42f140538d0a) (w 0x1624213856880cf 0x8dc47540d78792 0x21c38d405380a6 0x18ac2f541318da2))) (q (q (w 0xb1c23d85ee8313 0x1d0c3a2864b0db6 0x8742e585bf0e8e 0xedc023801f04ae) (w 0x275c5dc82790c9a 0x29ac28c896309ce 0x14f406383f109e6 0x6960d887c0808f)) (q (w 0x131a113c1bb0f7d 0x18cc2b987dd0b5e 0x1f3c3eb860f1056 0x8b62f980528453) (w 0x1f8426584b70452 0x6143bd876b09a6 0xd5c11342298fb6 0x1f8c3e58229044f)))) (q (q (q (w 0x8a431e87e28453 0x16da114c4d30fc2 0x17cc415423786ae 0x16d411a85a884af) (w 0x89e113863484bb 0xaac6bb8bbb10bd 0x13dc1134267801a 0x1e646ce87c0844f)) (q (w 0x70c0d887d10f7e 0x1dec1138ae10376 0x8a427381850d0e 0x1f2c3f087e30c7a) (w 0x89e3f087e3045a 0x2de453c847f02f5 0x89c11487cf0fae 0x5ec59d86a682f7))) (q (q (w 0x5ee11382290fae 0x89c0bd845f0d21 0x5ee11487cf0fae 0x16e22f83a700b5) (w 0x5ec3eb80bb0a71 0x281205dc7cf0452 0xc2c6048007065a 0x2e340888b8705ea)) (q (w 0x89e25885891ac2 0x11bc3cc86670349 0x12c402d87d1022a 0x1f3c05d8b1b08fe) (w 0x18f43eb822902f6 0x32c3e282270fc2 0x119402d87e30a86 0xc4258846b1626))))))) (q (q (q (q (q (q (w 0x1f3c05d8b1b08fe 0x16e0bd82290fae 0x2ee31f83570b71 0x1f7402982cb0fc6) (w 0x57400687c900b6 0x6ec3df81b10f82 0x2eac1a2405b8f96 0x1b0c332817b8e3a)) (q (w 0x8e431d41a58596 0xb04164812c844f 0x89c4eb873f0596 0x1f8a096c4e70a32) (w 0x21c43f42298c82 0x21c46e426b8f4a 0x184c40c42738f76 0x8a43e94277904e))) (q (q (w 0x9f619b82fa8453 0x36da140c6450835 0x3534293846102ba 0x1dd4121429588c2) (w 0x239a121c15d0642 0xa7648981d10796 0x47434089af0485 0x6c43ff88210bb2)) (q (w 0x23d400688890376 0x33ac0e888e71176 0x9bc450829d1ad6 0x2462121c1d111ce) (w 0x11c2121c2430c7e 0x90c11c88990c82 0x81610288de853b 0xabe3de863f0f6d)))) (q (q (q (w 0x34448863f1115 0x338c320885a857b 0x23e431f89048583 0x20a431f8822858f) (w 0x363c31f84708593 0xa741e58074859f 0x90e16782430472 0xa7647286411221)) (q (w 0xf2c4658641115d 0x241432088e0859f 0x1f8c31e87e085a3 0x1eba16cca090382) (w 0xc1a16fc7bd0c82 0x74447342ed976e 0x25f449a8d7a83a3 0x2204320889085e7))) (q (q (w 0x2c8417942fb801a 0x31cc14e82fb00a6 0x2824160833705de 0x74415882b7051a) (w 0x18f444743098486 0x1dbc08e830b9122 0xf2c16c884f00da 0xc24186c00d0362)) (q (w 0xc2614682430576 0xc0c02dc11d00b5 0x21413a86a5135e 0x74c08e87ca84eb) (w 0x19416482af0ede 0x7040dd81b10386 0xa3412183fd057a 0x19b43ee43098612))))) (q (q (q (q (w 0x9d613a8085052e 0xb64042866d0615 0x6c4006884f00da 0x9d4157430f8386) (w 0xc3c1e582bd0592 0x9d60e081b10386 0x258c2b98d7b00a5 0xafc0fa83010d7e)) (q (w 0x14f4029430f862e 0xc3c2ef85af0b52 0x7d418086bf0e7e 0x7441fe82fb053a) (w 0xc241b5831704ea 0x512187c243057e 0x3418783118a86 0x9d450483fd04de))) (q (q (w 0xafc184836b062e 0x54c48f43098486 0x16c3b68297149a 0x6ec0e18113055e) (w 0xb2415e81910382 0xbac00682d682a7 0x3418543098612 0xc3e0d8884e8617)) (q (w 0xae440982690581 0x2141e182df0576 0x9a6504803d012a 0xae644c86411151) (w 0x282415a82610581 0x35ec2b98d7684c3 0xb2c1a286cd12c6 0x744121836700a6)))) (q (q (q (w 0xc4e15c82fb069a 0xa742c482f104c1 0xc42130ca090626 0x1d6c15c42f1801a) (w 0x14c29e861f0be2 0x9bc178829d03a2 0x282419b836b051a 0xc4612182fb04c2)) (q (w 0xc442b982f300a5 0xdac14682f1053a 0x744121826f066e 0xc4613082fb1412) (w 0x1f408c81cb029d 0xc14180807d8102 0x1ccc4eb86c304f2 0x14c1798d7b0526))) (q (q (w 0xb3c0d583170452 0xac40d6836b05be 0xa7416081f5049a 0x90c2b985890b2a) (w 0xbec1688a0903a2 0x7420a7c31104c2 0xa4c03e42f39336 0x25f413c83050602)) (q (w 0xbcc3a089d70d86 0xb3c0d583170452 0x7d429e836b05be 0xa7412682b1035a) (w 0x150c6ed81450582 0x744121826f001a 0x98450482fb05a2 0x1f6029814f0622)))))) (q (q (q (q (q (w 0xb3c18b85870571 0xb440e885c706d6 0x282402982fb0c16 0x81e1038806829f) (w 0x98640386410fed 0xb3e114811d08e9 0x9f42f8878f00a5 0x74c13082cf021e)) (q (w 0xb7c16080850572 0xa3415b82bb0562 0xc2412181f5029e 0xf417d8a0903a2) (w 0x9a4338410f80fa 0xbc414e810f03ea 0x47413782431412 0x1f401e82fb0452))) (q (q (w 0x5743d485d8829f 0xbec1af82b904c2 0x43c114814f069a 0x1f401e82f1053a) (w 0x53e13782431412 0x1e4c130815d0571 0x198c0de81b505be 0xc4413482790d52)) (q (w 0xa740fa810f029e 0xbec03e803d05e2 0x1f6121826f1412 0x213c0fa8085006d) (w 0xb640d8830b00da 0x18f448740378796 0xf2c03e410f9222 0x57408e819a829f)))) (q (q (q (w 0x20140e9c84f010a 0x18f40dd82d90362 0x1b4185834d0486 0x98603e814f00ea) (w 0xb640d881d3100d 0x146a0e9c30b0376 0x74c03a4269810a 0x90c0a7806d04c2)) (q (w 0x1f40e1834d00fa 0xf2c01b810e829f 0x1f412182b50386 0x24145eb8918821f) (w 0x1d467982cb0c7a 0x74e0e5830b0486 0x26cc149828f0b5e 0x4740cc867f159a))) (q (q (w 0x98642780850616 0x33cc0e9863d00a1 0x17841028435083a 0x2b344d682611b86) (w 0x66433f86831366 0xb6c042811d0396 0x213c147829304ea 0x1b401b830b067a)) (q (w 0xb640d8830d062e 0x7040dd81c30796 0x171c121800d06d6 0xde087814f00fa) (w 0xc32028c45f085d 0x1f401b828d0576 0x15cc67840378486 0x1d8431f88a280fb))))) (q (q (q (q (w 0x6ec16480650822 0x198c087c3fd0362 0xdc12182790d52 0x72e0d8880e829f) (w 0x74e15780850591 0x9a2130c15d0721 0x1e1c526891f06ae 0x1a0c17f89bf0ede)) (q (w 0xaf4121810f02a6 0xb240dd8065055e 0x70c0d881d3029e 0x22a201bc03707fa) (w 0xd1a087c8a30c7e 0x204a0a7c34f058a 0x190446641538576 0xcdc16041d39162))) (q (q (w 0x27440cc42438672 0x81422f806684d3 0x28240068079010e 0xdc07581910556) (w 0x9d61658052840b 0xaac14181eb060e 0x26bc01b80eb0322 0x1b410281990d02)) (q (w 0xc2c504805b0386 0x574165820684fb 0x6ec0c8819b068a 0x8140cc867f1366) (w 0x282402d81c300da 0x333c029419b8616 0xd344f98317040f 0x26bc11780750336)))) (q (q (q (w 0x64410281990d02 0x70c036803701d6 0x1b61858a0900b6 0x704036827d00e9) (w 0x1b6504830f1412 0x1d61fe81b10591 0x64601b80eb0556 0x1b409a8c130791)) (q (w 0x66c58086c88337 0xf40d681a113ca 0x64403a82870796 0x1b401b80eb001a) (w 0x1b240ee885e807b 0x3ac155800d079e 0xe41b54075806e 0x26bc18283170323))) (q (q (w 0x8a408e81990d02 0x1d42c481350142 0x7ac606803d00da 0xaac14380790506) (w 0x74c17d803701d6 0x43a03ac06d0796 0x1a044d7830704ea 0xa1c0f580790332)) (q (w 0x3ac0e0805b0506 0xaf41fe803d006e 0x283c03640a180ea 0x1d415083c107fa) (w 0x66e01b80eb0142 0xf20e9c4d307f9 0x43c03a82bd01e6 0x70402d81bb0226)))))))) (q (q (q (q (q (q (q (w 0xff401e81eb00a6 0x3ce0368075057a 0x150c2d2884707b5 0x196c69287670922) (w 0x524565834b06a6 0xb1c036860b02ba 0xa94150849705b6 0x43c16580f30ab2)) (q (w 0xaa450682bd00a6 0x1d401b80eb0142 0x20a102c1c7007a 0x85c102408380ea) (w 0x29ac1658495060e 0x26cc0e08681135e 0xa2c03c87610cfe 0x20c03282bd01e6))) (q (q (w 0xff4029803d021e 0x16c01b80eb00ea 0x1d415e83fd0382 0x13a4585403d807a) (w 0xf041fe806d16f2 0xa942cd80df0542 0xf401b80eb0142 0x12f201ec19b00ea)) (q (w 0xf411782cb04c2 0x6ec0898053021e 0x7040d882c900b6 0x19615e806d07fa) (w 0x1d60f881f91299 0x188453a82f70581 0x1b41e5824306d6 0xdc07580650556)))) (q (q (q (w 0x17ba041c03d04b6 0x258c535855d1796 0x177c2b986bf0d76 0x14f417d82b90596) (w 0xcdc16a89a3053a 0x27cc0e882ab195a 0xf401b80eb0106 0x28603680650796)) (q (w 0x12cc144802d15b5 0x333c180811503d6 0xc5c17d82cb0142 0xae44d18be30bc2) (w 0x32b419b82d50796 0x20c4f982ab007a 0x1b401b80eb00ca 0x2ecc4f9402d80a6))) (q (q (w 0xdc075825b04be 0xf6016803d00da 0x34032c03903fd 0x3ac01e824306d6) (w 0x74c03683cb006e 0x74a01ec02d00da 0x1b4016803d0556 0x2b1a016c03701d6)) (q (w 0xaa43dd403780f2 0xb404a803a807b 0x225c1cc88a28077 0x67a036c8a91142) (w 0x2f9c4b74083805a 0x22466b40a187ce 0x8c400a40df844a 0x205c41181c300d2))))) (q (q (q (q (w 0x355a079c1b70fca 0x149c25d84c1070a 0x237c01683f9030a 0x23643fa87d1023a) (w 0x24445588d11076 0x6f403480f3012a 0x6b458a81b70386 0x3ce146800d0576)) (q (w 0x2354087c35d0c49 0x11146b086d301be 0x12dc25d84c10e5a 0x23441fc840b10ae) (w 0xb43d680810fa2 0xcdc00687f511be 0x20629781ab0352 0x358406f810f0f65))) (q (q (w 0x215c25b872d0826 0x543cd83f90816 0xcdc00680810112 0x56016852f0352) (w 0x6c400a8cfd119d 0x3cc1378d930a5e 0x130c24f87bc802b 0x1e943d781010f32)) (q (w 0x206029800d0112 0xc842068dbd07d9 0x233c06fcdaf0fa2 0x6ac0d8808110fe) (w 0x34297806f0352 0x37c46e406f802a 0xe3c26182768103 0x20404a88270f82)))) (q (q (q (w 0x1a6034800d162a 0x1a2040ca9f104d 0x6b40db81c3037a 0x5603782bb002a) (w 0xe5a034c02d0835 0xb430a406f805a 0x3ce016860e81bf 0x1742089c02d0c21)) (q (w 0xb42e6419b805a 0x7460168632833f 0x174a0e9c02d0899 0xb42304205805a) (w 0x90e01683248453 0x252a130c02d09a9 0xb40c24277805a 0x9f60168582830b))) (q (q (w 0x102a147c02d09cd 0xb42794293805a 0x8fe016823e853b 0x1492150c02d0a31) (w 0xb429342a5805a 0xac60168530855f 0x119a15bc02d0a69 0xb417342b9805a)) (q (w 0xb060168516857b 0x18c2162c02d0b71 0xb44e942c7805a 0xb3e016864c8593) (w 0x197a168c02d1abd 0xb436542d9805a 0xb9e016866085bf 0x19a2179c02d0ccd)))))) (q (q (q (q (q (w 0xb433742f7805a 0x7a601681e885f7 0x19e2184c02d10c9 0xb412c430b805a) (w 0x94e016825284b3 0x322186c02d0c01 0xb44e640c9805a 0x31e01680c6861f)) (q (w 0xfea188c02d0ee5 0xb40114313805a 0xc8e01685a28047 0xf4a192c02d09d5) (w 0xb401a4329805a 0x36601680d8806b 0x17a047c02d011d 0xb40bf405f805a))) (q (q (w 0x11e016804682ff 0x4b2113c02d044d 0xb414a412d805a 0x4c0028718805b) (w 0x2d428742958016 0xaac01c89f2865b 0xcc64d782928073 0x14c16580bb11dd)) (q (w 0x22643fb815711d2 0x6a400688810272 0x14c11780c8866f 0x226419b82ab105a) (w 0x55c00688811162 0x77452441398272 0xce66dc88ee866f 0x20c219ec1850ef5)))) (q (q (q (w 0x2a841034347933a 0x81e083845d02ea 0x2bbc1d2806113c9 0xb2c1304061816a) (w 0xa8429e8d0e8693 0x2b5c633885e86bb 0xd86001800d0556 0x97c12482470b86)) (q (w 0x175c3a78c9e86c7 0xa2460584a905aa 0x8244d28027017a 0x91c02c800b0a86) (w 0xc5c646402784be 0x82638e8345017b 0x88216ac6c30cca 0x15aa13dc11104f6))) (q (q (w 0xb5414741938326 0xb5645488910596 0x742104c2cb0411 0x223c05ec113017a) (w 0x24fc3bd82091952 0xa4c0c286c30cca 0x1dec05e41d1851e 0xa4c0c285f3127e)) (q (w 0x7ac16a81d1114e 0x64c2b985d715ae 0x16bc2e1802704f6 0x91c1b18543045e) (w 0x14c12f824904be 0x228415b889e804f 0x20644af819a817b 0x287454941939046))))) (q (q (q (q (w 0x16a0e8c81f1042 0x15d45dc405b8382 0x26611580988413 0x11f460c81050e09) (w 0x8ae165813c820b 0x21e2123c07914ad 0x97e450889f1af6 0x225a16ac1b70fd9)) (q (w 0xd8e451889908ee 0xca21b3c47710fd 0x5fc3d243298596 0x4f411780c686d3) (w 0xea41eb8ac71112 0x2cac2878377085e 0x12f43b0811500f2 0x6c4429880f10fe))) (q (q (w 0x8fc33181c30a6e 0x1fb443e8885160a 0xe1c6f0437790f2 0x12dc1fc889086f3) (w 0xdde3f683771102 0xdf609a82ab0289 0xdda11bc501046d 0x1bd409843818376)) (q (w 0x21416c43839262 0xc0c6858300870b 0xe462698264871f 0x16c41ae89bb110d) (w 0x224442e888919be 0x5bc418439787c2 0x2db425280a109ea 0x14441f08455099e)))) (q (q (q (w 0x221443e8387071a 0x2eb4079439986ee 0x21f460c888f1952 0xa4c49f84b7110a) (w 0x9f21ccc399074b 0x3cc1dd86df0e6e 0xac41f984f9127e 0x223c65482430526)) (q (w 0x21ec4418559028a 0x222c1c08881096e 0x10d415843af8a86 0x12dc44583990767) (w 0xeca1ccc3811102 0xef61c08881096e 0x4f41ae884b0b4d 0x30621e0c889110e))) (q (q (w 0xc9a1e1c88510fa 0x1cdc13e825705c6 0xeec10f86df0d8a 0x13e4654849f01e6) (w 0x220425b887b1106 0x87e44783f30702 0x30b212bcbe50f49 0x32a407985730a86)) (q (w 0xa4c49f84b710fe 0x9f644883c3111e 0x1c3424684870571 0x222c13e813d074a) (w 0x1e94227843f0896 0x5e443d8883036e 0xac41f983bd06ee 0x12dc1c088810486))))))) (q (q (q (q (q (q (w 0x50429e821e82f3 0xdfc3828be906f2 0x223c49f80f30776 0x21ec1f588830562) (w 0x90c27c82930eba 0x5e425b88811952 0x3ce44888890702 0x10d40bc839706cd)) (q (w 0xe0444084b70562 0x22441d7813c843f 0x105c443427d843e 0x3cc3058889075e) (w 0x2b34149875d0e5a 0x341439b827d053a 0x21fc21c837f0e0a 0x220c158821f0732))) (q (q (w 0x220425b824309f2 0x5e41f588910702 0x2dbc6a740f390f6 0xab409a421f8ae6) (w 0x10f421f888b0f4a 0x5c4418413590fe 0x6cc3d2427d82de 0x6ce25b82b1087e)) (q (w 0x4d621a87170269 0x23432c80d91121 0x5c059811710fe 0x55c13e8197032a) (w 0xddc43d882f1106 0x1f2440780f302f2 0xe0444084b709b6 0x8fc33181850e2a)))) (q (q (q (w 0xa1401280da85c7 0x27c15682b30492 0x11dc3d2888b00e2 0xc059887f02fe) (w 0x10d41c6838710fa 0x84c0d740258562 0x24f2038c0cf055a 0x222c23b887f07c2)) (q (w 0x3004215407180e2 0x1e9421f887f07c2 0x4d4171802500e2 0x136c28882b1086a) (w 0xe044408377096e 0x3122012c0f302f2 0x10ac217827d094a 0x21fc0a883e10166))) (q (q (w 0xde407983770366 0x10d412184f702f2 0x220425b80250562 0x69c1b440258702) (w 0x221425b814310fe 0xe0407980251102 0x12a4632407186ee 0x10d4328887f0346)) (q (w 0x69c3d282b102fe 0x3cc1378881096e 0x9403881690702 0xbac16b402586ee) (w 0x225c11888a280e3 0x5ea04fc8a90fde 0xbd400340b38596 0xa9c1518d61171a))))) (q (q (q (q (w 0x33e19e8ae6800f 0x1fea06dc5b106b9 0xc8411b87d7036a 0x221442d83171016) (w 0x340f28053113a 0xb82079c1e103ce 0x1d5411a85eb1a0a 0x23dc2d880db0a7a)) (q (w 0x216c45988430a8e 0x22740c2874b0596 0x7c4149875d00a6 0x154c0f5856b19d2) (w 0x79c0f081e50aa2 0x195a09ac00d110a 0x8f42f781d701ca 0x36c29e85fb06aa))) (q (q (w 0x210c2a383f7019e 0x3444282cb1166 0x4d447b82930eba 0x7ac2b58ce903e2) (w 0x1c7401085510aa6 0x1b0c44280f3199e 0x22740068053051e 0x79c0f281e110b6)) (q (w 0x33a40aa88f6819f 0x101c14680eb1812 0x275c06788fb181a 0x154c2a8889d051e) (w 0x7940f0800d110a 0xa5c1c240cf83ce 0x19942c9817681cb 0x14c44e82cb051e)))) (q (q (q (w 0x33c471800d110a 0x79c0f281e11082 0x33c47181b1120e 0x2744bd842c819f) (w 0x4d6042822881e7 0x1ed2079c0cf01e5 0x50e3d287b31af6 0x5a641087130f69)) (q (w 0x208c106844f1031 0x34a0bbc8210f3a 0x17ba069c0790452 0x20c4374853d108a) (w 0x3d423c80290e3e 0x5ee2b98a5082f3 0xa4c3ae81790865 0x150c0068863108e))) (q (q (w 0x209a0bcc4ab00a6 0x20c29e81f502f6 0x257c65f881f08ae 0x20843ce88191046) (w 0x12bc3dd417b901e 0x14f410485730572 0x1cb407287b50286 0x6620a1c1f50526)) (q (w 0x27140a141a3838a 0x50e14786c303ea 0x8a209ac1350f65 0x68c09a81431656) (w 0x8fc3a5866302f6 0x3174075897f030a 0x133c0bc800301e6 0x3423c837b022a)))))) (q (q (q (q (q (w 0x150c23f84ab094e 0x4d627780cf00a6 0x34e07a811501a5 0xdec06983150861) (w 0x34e06781350956 0x11fc35c80d50859 0x2da06ac0cf06f6 0x354014813f037e)) (q (w 0x129c00680f501a6 0x46a014c1350956 0x3d400680290006 0x6842194029826a) (w 0xa601484ef0956 0x3400181b5027d 0xf941388786816f 0x356067839281a7))) (q (q (w 0x80207ac0cf0d71 0x33c2c6411b819e 0x50e0678c18826b 0x2f9a0bcc0cf1251) (w 0x33c5ce417b819e 0x69e067850e8347 0x2a6a0d9c0cf1265 0x33c64341c5819e)) (q (w 0x7960678af483c3 0x2c4a0f3c0cf099d 0x33c1f44201819e 0xa5e067897a850b) (w 0x282151c0cf09c9 0x33c14a40a1819e 0xa9e067832c852b 0x1a082c0cf0209)))) (q (q (q (w 0x6940294007819e 0xd5c13a82c6819f 0xab6477800d1102 0xaac07581a90fee) (w 0x1b1a159c89911ce 0x57c163864b069e 0x7cc19482cb02c2 0xab4075415f83da)) (q (w 0xa3a0b0c52111ce 0xd5c0068881019e 0xc5c0b088ef03e7 0x1645508ae4855b) (w 0xae6124832b15ae 0xb860f5871d00a5 0xae615c82e38506 0x22640d482ad0fed))) (q (q (w 0xd3406742ad8566 0x217c2c486c8819f 0xa3c0678a771602 0xab41b5800d1102) (w 0x33e44c82b302c2 0x3458082210425 0x26cc13a834485d7 0xbac53b83050d76)) (q (w 0x2b5c02c8aa103d6 0x8bc12480030656 0x5840068881019e 0xab41b5834d1132) (w 0x29dc0f940598566 0x96c36488ef0072 0xab41b5805903ba 0xacc0b081a90fee))))) (q (q (q (q (w 0x16600688811132 0x220414989af05c5 0x5cc55040cf801a 0x7ac13f811b060a) (w 0x46e00688811162 0x15c4477853b0c45 0xa2403c84e1072a 0x6b43d788cf0236)) (q (w 0xa4c4d7823f0df6 0xa9a08dc22f11d2 0xa240f58305022a 0xa4c4d7811b016a) (w 0x68a08dc00d1102 0x2d414482131452 0x6843c181d882c3 0x5841708289015e))) (q (q (w 0x22c406782450236 0x344408293135e 0x78c44c88e700b2 0x1d418240af83ba) (w 0x26bc05782b880eb 0x3444088990526 0x41c09c8206815f 0x3444088b11132)) (q (w 0x33e14989af016a 0x239c057828d0c11 0x33c46781ad0f5e 0x2be02c88ef11d2) (w 0x2a841178c6d060d 0x26bc3328157068a 0xb2c149828f05f6 0x34440889906ae)))) (q (q (q (w 0x270c0d487f711de 0x14ca067c05304de 0x23a41fa882b17de 0x239c44c805906ae) (w 0x1fdc0d688ef062e 0x344408a770352 0x2be067840f015e 0xabc4d7816500e9)) (q (w 0x239444c829304c2 0x93444088e1115e 0x1e40f5826880eb 0x1d41108c5b0506) (w 0xa1419d87d3023a 0x20640068881062e 0x27ca03ac2ab015e 0xaac006807500ca))) (q (q (w 0xaac56a8d7680cb 0x96c1e7407580ca 0x341558d7700ea 0x9d40ed407593e6) (w 0x22643fb80cf80f2 0x22042a48ac511de 0x27cc0578819001a 0x33e0678286820f)) (q (w 0x574067822f05cd 0x338c44c835f0fee 0x206444088ef056a 0xd3400682ab015e) (w 0x1d6083807513e6 0x1f4c08e822d061d 0x318c2b9833503d6 0x2064440885f19c6))))))))) (q (q (q (q (q (q (q (q (w 0x194476800d015e 0xcdc4778365062e 0x14a067c0750556 0xd5c0ae888105f6) (w 0x33c52081b50fee 0x2bc40c88ef1132 0x19603a800d00ca 0x7ec32a853d04b9)) (q (w 0x333c183831d0632 0x193c34980530596 0x1f4c3d7821b00fe 0x58c3fb81b5036e) (w 0xabc11484bd02ca 0x220447088af107e 0x8fc3318899001a 0xa745668293135e))) (q (q (w 0x124203ac8e711d2 0xec405d835301a2 0x20fc165814f05f6 0x14c472889911c2) (w 0x69c69186570ec6 0x5743b0807900f6 0x6d40de87f70f5e 0x48c090811d0fa6)) (q (w 0x1d743328075022a 0xa4c14786630e5a 0x2204457883f047e 0x9bc44c88e9001a) (w 0x1ee05780651032 0x1f4c0de846d0f5d 0x8fc03a8663023a 0x233c44c800d1102)))) (q (q (q (w 0x2bc40c826f00f6 0x3840a6406580ca 0x31a03ac3f30296 0xdd41b880eb0472) (w 0xa4303407b9126 0x94c46340af9736 0x13d41f085430286 0xa40a887cd1916)) (q (w 0xe9c17e836d022a 0x1b5205dc0af096e 0x2ec0d380ad091e 0xa9c09980608177) (w 0x2bc1ad80ba80c3 0xaac4c2806106da 0x8bc538842080c3 0x22ac11f80c70df6))) (q (q (w 0xdbc03d82ab00c2 0x2ba030c37506e2 0x18445d407b896e 0x2ee4b182a080c3) (w 0x177a067c1f50ac6 0x169c2b985af0556 0xa84396873f0aba 0xdd41b8836f0526)) (q (w 0x34603088b71176 0x22dc06880cf10c1 0x1861ba836f00c2 0x232a067c4d3015d) (w 0x22ec150873f166e 0x18445f837506e2 0x34627b845280c3 0x186030800d10f5))))) (q (q (q (q (w 0x38605781791375 0xe9c05784cb0269 0x46e1d180d4820f 0x45e03081171969) (w 0x7944f7847f01a9 0x4e63d48194826b 0x18401d80491a45 0x48c0fc8b248297)) (q (w 0xf243c88b1c82a3 0x193c21c8bb482c3 0x1bec091841d0842 0x5e6030823f0452) (w 0x68618189770329 0x68e05784db00a9 0x4740ecc00d1115 0x247a0edc823055e))) (q (q (w 0x228c40088230292 0x2ce424788d88293 0x1b3c33181bf0f6e 0x247c020859311d2) (w 0x208c07888f9109a 0x1f7445182cb1002 0x55c0b9816f0292 0x24720a4c88b00c2)) (q (w 0x7c438e831f014a 0x48c022864b0caa 0x15ec3ee82af0ec2 0x198c4d78353069e) (w 0x8fc14982c50192 0x23e442680dd0596 0x208c07c80f102ae 0x5bc40088a302e6)))) (q (q (q (w 0x184006888b1216 0x276c0a440a580a6 0x3c605280f701e2 0x3ac01d862911b1) (w 0x208c0ab805301e2 0x1a2052c173014a 0xaa425b88e907ea 0x198c1b584b1065e)) (q (w 0x23640c2823f0e2a 0x363c00a8d2e81e3 0x3c44df80eb06d6 0x1c416b82e90542) (w 0x2c0098619001a 0x13d200ac0fb000a 0x15741f083bb01a2 0x4141ca814311d2))) (q (q (w 0x12d44b58391096e 0x23e406e8aff0962 0xa844b181850e2a 0x14f42f585ef0912) (w 0xafc489848f1216 0x29400a829d14d6 0x2c009861901f6 0x1c60308053000a)) (q (w 0x21344118227123d 0x34603088a311f2 0x20040af82ed14e5 0x222c16580d10352) (w 0xa4c4df89af001a 0x23e442680eb0542 0x228c052891300a6 0x29443340d180c2)))))) (q (q (q (q (q (w 0xbbc16b40dd81a2 0xd24029407180e2 0x4243ee811d1146 0x120c17e807101fa) (w 0x3c606e8823014a 0x15246b981871959 0x3c418b8321123a 0x3f408581090fba)) (q (w 0xbf40388483014a 0x10a4563407181a2 0xf840a18295095a 0x15240bd824909ea) (w 0x1f74190891d1616 0x120c0058013000a 0xc5c06882fd014a 0x1c408a8349036a))) (q (q (w 0x76a038c8a300a6 0xdc3b040f18e46 0x8fc1528663045e 0xb2c17e85430346) (w 0x3c43ee88011146 0x37441180710e46 0x7640688053000a 0x1eda00ac015000b)) (q (w 0x17643688801036e 0x198c41187dd023a 0x1eda01bc88b047e 0x4243918b39037a) (w 0x198c00680370136 0x1446c80a5047e 0x120c00a88231146 0x247a01bc1a9002b)))) (q (q (q (w 0xcbc47483f510ae 0x8fc331800511b2 0x540d680371002 0x56030823a800b) (w 0x201bc0610ca5 0x18432b400180c2 0x26e030865880e3 0xdfa052c0610e19)) (q (w 0x1844f340d180c2 0x3c603086e281bb 0x193a07bc0610d19 0x1845c740f980c2) (w 0x3f6030816a81f7 0x102082c0611a0d 0x184691404180c2 0x42e0308d168213))) (q (q (w 0x13ea0a4c0610d3d 0x1840b3416b80c2 0x5ce03082d282cf 0x1caa0c3c0611a95) (w 0x1840ac41a380c2 0x6fe03084c882b3 0x36204bc061012d 0x18409640d980c2)) (q (w 0x11e0308046825b 0x89a0ecc06104c5 0x1840af41db80c2 0x186030807482bf) (w 0x2da03ac00d18a9 0x3442940b78016 0x1de21e807683c7 0xc2a0f2c5c706e5))))) (q (q (q (q (w 0x340ff41f3831a 0xc4c397889883f3 0x27442a41ff9032 0x774109420780f2) (w 0xc02e8ac683bb 0x3405683e715de 0x2b1c122836080bb 0xc1f38aef001a)) (q (w 0xaa41f1421b815a 0x1ff2110c0ad07ce 0x3214627889f017e 0x36fc6dd820503ca) (w 0x6143a58065057a 0x15dc2bc8072817f 0x24e419c819b040a 0xaf4034848b1276))) (q (q (w 0x7840da806505b6 0x1d2c11f89ab051a 0xa5c08680bf030a 0x88427a847f094a) (w 0x10d44958c5d0436 0xf9c02e8aef085e 0x1ce146800f015a 0x3c100870901e9)) (q (w 0x2b405fc42f1256 0xadc44440f587ce 0x1a41a289390596 0xdac03281b5069a) (w 0xa3c4d586651516 0x77c42f899f047e 0x84c5df8223017a 0x3d40398ad703d6)))) (q (q (q (w 0x14c563822f048a 0x31741ca800300ba 0xf9c577842f086a 0x217a02ec00d015a) (w 0x7fa039cad7177e 0x2b609a8115057a 0x3d65348787194d 0x29a407a87871239)) (q (w 0x3d44e587ba81eb 0x2fe1f380be81eb 0x17a4191822b0275 0x1d74031822f01ea) (w 0xa4c086840513ae 0x6cc0e280d5051e 0x1740758aef08fe 0x14c1f3892b085e))) (q (q (w 0x18e23c800f001a 0x28427b84010159 0x10d405f806309ea 0x3c1f3892b085e) (w 0xf8c15e805880c7 0x6c401484f509ee 0x10bc21a80630536 0xc2444c406387ce)) (q (w 0xaf41d688ef0fee 0x10bc21a81850ef6 0x13d405084f70402 0x3c03185fd07ce) (w 0x10bc23f82968143 0x284007806307ce 0xe241cf80f28143 0x18c1f3800f0142))))))) (q (q (q (q (q (q (w 0x7d42d5890880c7 0x26c37983c107ba 0x860e382710042 0x8453985611211) (w 0x744114819701c6 0x1cb411f866304be 0xc3414e8acd0526 0x892010c28f13ae)) (q (w 0x2741038cbf01a6 0xfac010409d8156 0xe5406a85af0ae6 0x79c62085e10bc6) (w 0xc34146809d038a 0x150c4bf828f13ae 0x3c001840f08fe 0x174075800d007e))) (q (q (w 0x14c03180ab00f2 0x744408402187ce 0x4542f081990b5e 0xd6c25684b1084e) (w 0x2b34186828d013a 0xa3c14e866313ae 0x8427a80e1047e 0x341f3800f00a6)) (q (w 0x2ac03c805d01d6 0xcdc547400f80c6 0x1f9442b88288043 0xadc3d940639032) (w 0x18c3c987b5044a 0x10d4029823f0cc6 0x10cc028842f072a 0x55c00683e70bfa)))) (q (q (q (w 0x3c0ba805702e2 0x1e9a028c05d01d6 0x1e4c59587b50652 0x3ac11f8663032e) (w 0x55c0068053013b 0x2242050c05d001e 0x19940b881570206 0x3ac006800f051e)) (q (w 0x1b9c15b40ab80ba 0x97c0fa809b0aee 0xca4451889f1066 0x2b40de87da815b) (w 0x6c0558121023a 0xabc331872d032e 0x284029823f0526 0x3ac0ab803f081e))) (q (q (w 0x34007805100ba 0x2044194805280a3 0x34028880f1042 0x5d40ab805d01d6) (w 0x3c02b8aef001e 0xbe4652400f87ce 0x15e05d8bb880a3 0x1e2c4800702c1)) (q (w 0x17646e83210fa1 0x3182050c04706b9 0x22a2055c24903ba 0x7a42b9856b1afa) (w 0xc842a18331093e 0x2ee3c5888a815b 0x2fe18b81eb0601 0xd34117836b0506))))) (q (q (q (q (w 0x1b043678acb0696 0xfbc15e40d38596 0x8fc37d8437083a 0x38e07c812481c3) (w 0x1b92079c5f30069 0x4ac40040f581f2 0x336c1474103900e 0x13d2086c8e71132)) (q (w 0x12d2092c48302de 0x1ffa095c4b30366 0x2dc3ff4135836a 0x45409484bd0e3e) (w 0xc8c23c84b10062 0x8fc33188a10596 0xcec4ef85f100a6 0x2084006888909b6))) (q (q (w 0x349c12040318356 0x42403886550d3a 0xbec0a7804506a6 0x57409181210192) (w 0x4d416582e50ec2 0x222447a88491142 0x1a1c0d58821001a 0x245c14786650d86)) (q (w 0x12c2018c0530062 0x3182084c4830266 0x4a60018afd03fa 0xabc078809301f9) (w 0x35446b83eb0452 0x4fc38f81ef001e 0x2124502847f163a 0x47445088bd11ea)))) (q (q (q (w 0x3563ed88891042 0x1b0c03c824b060d 0x2c099c28f0452 0x12ec410811d01aa) (w 0x14c45082cb0982 0x245c094800d1112 0x12dc01887db0986 0x1c109818281ab)) (q (w 0x8c448982ab0042 0x2a446b87ff035a 0x42438f800f0352 0x245c48c812901aa) (w 0x3428e84b70986 0x1ed2003c0310fb6 0x235c00381ad02fe 0x26a403940a9801e))) (q (q (w 0x11dc48982ab0e52 0x1c45e8a050966 0x2a409f800f11ae 0xc4005800d0006) (w 0x99c0568c6680e7 0x34155805315ae 0x11dc48940a98006 0xc43ed88890152)) (q (w 0x245c00788d7000e 0x1ce03980a9801a 0xaac1be89a906c1 0x50c2a184771226) (w 0xc003800d117a 0x1cc00788d70016 0x35c14340038152 0xac2005c2ab04f6)))))) (q (q (q (q (q (w 0xaa448987b5089e 0x6dc3da40738556 0xfe422780a98ffe 0x1c48c89130562) (w 0x2ac21384ac81ab 0x186c0e2812908fe 0x1b2401385df0bc2 0x150c0068add03f2)) (q (w 0x2a2013cddb0556 0x9c46b817f07f2 0x1c45e891901aa 0x8540f440038006) (w 0x105448980278562 0x245c190890900e6 0x3444480310fb6 0x14c05680070006))) (q (q (w 0x1f6c0018917000e 0xe00688890062 0x84a003c321004d 0x3457e8c671666) (w 0x13342a182a280e7 0x2a6001800d015e 0x12b418b8395021d 0xa608a8029060a)) (q (w 0x12cc24183a90e3d 0xa2056c00f0962 0xa3c14986c30e5a 0x49438f4029815a) (w 0x10d43ff84f716da 0xf8415883f90486 0x22f401484b70286 0x3ac054890903ea)))) (q (q (q (w 0x3c00688890006 0x36448c40299232 0x47c08c81470136 0x23c165871d060e) (w 0x2124484805303ea 0x1f6c006888911ea 0x1c5445088d70062 0xa414786c3030a)) (q (w 0x3492047c00301d6 0x1d6404180fb0522 0xc7418c86250ae6 0x4541658ccf062e) (w 0x1c7c0ba852900a6 0x12ec260810917e2 0x244c2ad843d096e 0x2084047855905e2))) (q (q (w 0x1bec53586c30182 0xa3c38a874b0cc6 0x21240c2823f053a 0x1f6c006888911ea) (w 0xa446b860b0062 0xa6450800301d6 0xeec1f9862d0149 0x28b406f806f091a)) (q (w 0x24c409c893f0e2a 0xe2c0ca81490d02 0x130c19082770342 0x64030408f823a) (w 0x534182828100de 0x24c433989af0e2a 0x6626183210d02 0x59400c81b702d1))))) (q (q (q (q (w 0x3ac47a8849011e 0x1ffc01489170006 0x344448821023a 0x6a445080310fb6) (w 0xfe448c40038ffe 0xc01489170986 0xada001c0310fb6 0x31a00cc01d003e)) (q (w 0x1a5200fc0490096 0xc42014c1fb00e2 0x1a4c07c808d02ca 0x333c183831f03f6) (w 0xc614786c30596 0x15a013c28d004d 0x8bc0f5835d148e 0x7240e382788093))) (q (q (w 0x2224066888a8097 0x15e43f88790fda 0x4c2030c2d11201 0x73c423406f896e) (w 0x2960dc852e811f 0x74a054c025015d 0x1ba056c43709fa 0x8fc15886870df6)) (q (w 0x1d62037c43f051e 0x362060c54b0a9a 0x2b428a80f10972 0x1c7410c838e815b) (w 0x2b434b831b0226 0xb2c2f9832503b6 0x3560ed80ea819b 0x7ca06bc1230331)))) (q (q (q (w 0x198c0c68199014a 0x9ac3b040a5847e 0x16cc1f9819e81bf 0x3040c2874a81f7) (w 0x3f408b80a68183 0x30c44b40a782ca 0xefc07784188187 0x3be36b80f7076a)) (q (w 0x66206bc09301ad 0x1bd439086870e36 0x13dc27a410f8e2a 0x46626b8b3a8227) (w 0x4fa08fc3d10c39 0x4c4f78cdd09b6 0x11e45d340098012 0x2162009c3b904ca))) (q (q (w 0x7240e688490c46 0x21fc0f188788263 0x85c0e38028826b 0xc1c04681630053) (w 0x29411482af199e 0x26bc165855900b6 0x8fc33180d70526 0xabc0dd86f6814b)) (q (w 0x296052818d00b6 0x21c09cc1c30f4d 0x29402d88970452 0x8fc33181e2814b) (w 0x34052887f10f2 0x6f43e540a580a6 0x10fc2c48256828f 0x3443f8435161a)))))))) (q (q (q (q (q (w 0x19406a88e68293 0x23bc16588e1107e 0x536052889901ab 0x9cc05c87b10199) (w 0xa1c34d82a90482 0x9440228079006e 0xbec0cb81c9045e 0x48c090818d0192)) (q (w 0x6143bd876b0e2a 0xa4c4d7823f0cc6 0x17e4492403781d6 0x153c21c80dd0bea) (w 0x13c42f6841f0216 0x12c42598479072a 0xa4c3ae823f0df6 0x1f9c0da87c2808b))) (q (q (w 0x17b42fa89248173 0x3f4074810501e2 0x90c03084390172 0x38402284b70562) (w 0xdc0b2818f02ba 0x47409181150ab2 0x6143b5806f0596 0x141a01bc2930eba)) (q (w 0x4b423b833f0916 0x7b412a829f0182 0xf7c1638a731316 0x1bcc38786ad02f2) (w 0x1d8407e810b02ca 0x254025803b01c2 0x198c4eb8037008b 0x8fc147806f0e2a)))) (q (q (q (w 0x4842ac82cb030a 0x6d43f740378246 0x2b404d808d02b2 0x198c419889b1152) (w 0x4840c2823f0e2a 0xdc3e588a70246 0x46a01bc11d029a 0x12e25884b308fe)) (q (w 0x71c14480310079 0x58c075830703d6 0x26bc03c80870126 0xa4c11482af05be) (w 0x51a018c5590596 0xa240f583050642 0x21c07587a70552 0x8a416f89af00f2))) (q (q (w 0xdc01888a70526 0x237c0da84c48063 0xa3c33288970596 0xc40c6811d0fa2) (w 0x1bdc0da805c806f 0xb2c01b82af04c2 0x14c0c68031112e 0x277c30184b08063)) (q (w 0xb2c01bc33b09b6 0x1e6201ec8990fa6 0x1efa02ec1b7036a 0x1f8c3ea87c30082) (w 0x12c4028802e8083 0x10419d84db13be 0x126c2a1820b00ba 0x114075402f9822))))) (q (q (q (q (w 0x1c542ac82cb005e 0x35c14789d7030a 0xbe037823f0cc6 0x1f2c020c1bd0f4d) (w 0x47401e806f005e 0x1d7405281150242 0xc1a017c0310526 0xb2c66781630052)) (q (w 0x2ec11881868053 0xc1c18b82cd0322 0xaa414481eb060a 0xa441987a71152) (w 0x1e404680eb00ca 0x8a415782df0da2 0x156400680d7005e 0x26bc11f8663014a))) (q (q (w 0x1f42017c0310526 0xb2c08a811d006e 0x6dc2974037912e 0x10c37b801d0052) (w 0xdc11482af060e 0x1d7401788970596 0x15640c68293135e 0xb52017c0530062)) (q (w 0x1e940068891046e 0x34447887f00de 0x34052888110f2 0xe0c3d24031805e) (w 0x2dbc56b874b0552 0x22442b98d4f0aca 0x15640068889163a 0x222410f8890806f)))) (q (q (w 0x110c37a874b163a 0x120c418803701d6 0x12cc258838d072a 0x21f42ac8b6b0096) (w 0xde0a4800d10fe 0x22040188025022a 0x10e017800d014a 0x1160ae85010581)) (q (w 0x49406583ff0315 0x5ec05b883101da 0x1143f6827d00ea 0x150c094889117be) (w 0x52443c887d031a 0x11600680250b22 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1805962143481282566),(1,868449),(2,16107331696),(3,72844274430684240670023705),(4,136902285377694),(5,9187564043226314301615),(6,183),(7,1695883),(8,1288072927291629590),(9,7505108120034717828279822248206434),(10,264949393471234821048244518918),(12,517972787932028935),(15,58830448975883),(16,132502963691676),(17,927827294809759832),(18,119309226369078),(19,8891875632415135694897),(20,421969244703354975981790823339307602886662),(22,702640709861367830),(23,127007417884703),(24,1117019715006259231),(26,544999332492271641),(27,616563963000123385570249850911),(28,1121528813870055599),(29,43433863667738),(30,916150892968269362285823582232),(32,10268131344),(33,1040444771338018839),(34,41376907115508142341618417398475644950),(35,168799163856272483143475468774585410043938),(36,72844274655902706757886055),(39,37783101309046414865981457),(41,114),(42,1117024664487215311),(43,72543150055177021295435830),(44,132506184835168),(45,123698749366295),(47,53332488609809),(49,1008893188419223582),(50,15033819232),(51,72845455409661261185933454),(52,193520556769360),(53,11142617133720371707918),(54,1080977166776614960),(56,1823976541990764550),(57,136904634466471),(59,648580474184785950),(61,15503843417),(62,132505043869801),(64,9150296712870456139806),(65,62129386946608),(71,69823804943417936849223814),(75,193132550029904561722414415878),(76,15637799081),(77,1841990940500246534),(78,6715398548337994227738),(79,1080977170736357434),(80,20605366676720917908702815054700265506),(81,132505044328590),(82,127008694190111),(83,1012721393246394805571377389593),(84,1040445325590814774),(85,69519950030907960386994310),(87,15503917263),(88,1040445877024710791),(89,6369444191570174390306302847287351),(92,2349039640),(94,1035891140911906854),(95,1396217600518053938),(96,62129185759311),(97,1080977166776803386),(99,58830449360938),(100,517946396431958042),(103,136904701649103),(104,1805998431794724936),(105,129361556740872428124037146),(106,8264659311759544737823),(108,123323420671525002857349199),(109,4612203994514123972650),(111,708163968866211064260631715869),(112,53331616178190),(113,16321753051493542756696070),(114,4169428061659701960721),(117,1425454),(119,534985032062155697479901878469187024314444),(121,4612231017210124361753),(122,1472695771055865862),(123,1769969634775760968),(124,1769933346462318598),(125,13577312603838975025229),(126,15089702383366206349318),(127,118761148637319),(128,9150269686871960772624),(129,1117024659453141020),(130,15053106169082507141192),(131,127008694198414),(132,14496817299),(134,1008859096310734862),(135,13024374137544222433294),(136,1121528813870399654),(137,115462278168669),(139,15089589791725851959306),(140,16712081609),(143,9187577553474769535182),(147,9150593952648576835612),(149,113812742258830),(151,1612345298024603689),(152,925731),(153,6456981952786845655062),(154,1288153202312003638),(155,1819518574713471015),(156,15099969552),(157,126451555524666),(158,1035927977571672118),(161,136903761952962),(162,9187564043226314096814),(163,9731260440),(164,9187518993477487173686),(165,963141228878316783730038136855),(168,7261870236196289693586831184224263),(169,132506990534801),(170,91277847448039477437923375),(175,2332742053813671624023010051375133),(179,17530678889124769464139782),(181,15052993577442286829597),(182,132506655137993),(185,34456525915544701768908806),(187,8855446048568198889502),(191,53332220174353),(192,136904768684233),(193,132502896558222),(194,413),(196,111830250518345513156714546),(201,911196412728069753011326812190),(203,157232243359758),(206,94905289052747901348233258),(209,15052993577442018426905),(210,1072109273214080734491128037431),(211,127007485771918),(215,1085481871218172070),(223,36271464338120168576712728),(226,1085484072456282306),(229,123707272380446),(232,896338107506932260831465168926),(233,193520556802128),(234,124804368777350),(235,14905419600110310195234),(236,16617317561419300461217300369379508230),(237,2535566149850188328264132368547871),(240,98967926202510),(256,123709890822338),(257,15503769766),(260,108203325485551235583762470),(262,8855148782952561377310),(263,13893132430),(264,69823288434587174737920102),(276,2080555022),(280,563012082338488349),(283,4612231017210728374301),(287,428),(289,6510313560),(291,113812741693455),(300,463901001343385614),(303,108207347177501578609770543),(307,1117025214309720216),(309,7600878292668978028559),(310,1080950780377014302),(314,3959873587),(327,432),(329,420),(334,416),(338,32438948806682),(343,2080587798),(344,6510280784),(347,517972787932479526),(350,6510313552),(355,481918149437308975),(356,43432789884945),(359,26391433527334),(364,463901001410535438),(367,43433863667734),(373,9187564012986053222534),(377,43432789852177),(379,106394622638973023098249308),(381,517946946456313882),(388,14020088505352482938909),(404,4243233054552609906714),(409,1085463728604979342),(415,1585329197751697487),(419,716152614362857526),(428,1585329197751697425),(430,517973337956999210),(433,1080987069696376890),(461,1468216364308684806),(462,1468229558448218118),(464,1121523315976560841),(469,15099969566),(473,14026547288),(476,1035946675645563080),(487,8597218666330316988586),(490,14462468055461750177808),(494,1486230763086635018),(506,1080987069696835665),(508,68725987016733),(526,1504246261309063182),(527,1504246261309030414),(529,1585329197751664657),(545,12322785372643577421855),(574,185823102918674),(583,127007485771923),(660,100953275647418391828496463),(663,927828394320977935),(665,563012083009781840),(673,227),(702,12987196947361572855838),(718,1117020816129196200),(719,9150666051479267508390),(772,4612194984014454849553),(785,563012083009732650),(791,120951849705499),(813,15089887040847405711394),(817,3514655),(818,3547451),(837,16174686254),(839,1035913684591624253),(865,3547447),(868,8486322025807343861928),(872,1288072926217814033),(873,30226244894692669781499910),(888,1080944184179867760),(891,927828395126538267),(893,3514703),(904,702641815480746012),(907,127007553347789),(910,11437499272096421175334),(918,3449191),(942,3449203),(944,1288061931101593614),(962,113812541137055),(963,11142342353119804121105),(1045,563013732679901244),(1054,927821796849270862),(1067,68725986951197),(1079,96768768434215),(1180,9150621011629736509529),(1205,13651707639209487368242),(1214,11142297321521979711530),(1215,8523413689381267292294),(1235,16712007833),(1237,3514721),(1238,3481935),(1239,3449143),(1243,80273610948732),(1258,8855139796093801996316),(1259,3547439),(1266,932341891634380959),(1271,1597590),(1294,711631969956159518),(1300,96768768532615),(1302,13872496542762679066649),(1304,1035914786183626779),(1313,1000289707918863523600560095266),(1315,132502963200105),(1332,1116979576859156510),(1337,11142315338119445266446),(1343,1630414672786972770),(1361,13208332681418425950255),(1379,8486322025257252274310),(1382,3416427),(1392,1085491220020134095),(1395,14020088508102268911676),(1408,136905372336297),(1418,7600878300365559554063),(1429,6715398548333900587023),(1430,8855446057364291846193),(1435,13356005721448725102666),(1436,1288072926217846801),(1463,111225787599529900205940815),(1500,13208386729564038815782),(1505,927820696397815889),(1512,1630361895557636173),(1528,127008089825415),(1546,136905574121529),(1562,921139219441970303187357958226),(1569,132506722107595),(1570,113812742193227),(1571,86867861291024),(1580,1085463728873414798),(1583,896312544523829383),(1584,96218408665226),(1628,86863432089624),(1631,8855148803289835233310),(1639,11437499272096421175318),(1647,100059182391339),(1656,132506722099345),(1684,6288294709540321106910483858055195),(1689,1085495068646301872),(1725,108203104088588605979025455),(1739,927828388549615631),(1744,702640708787593232),(1756,1116976278793887833),(1758,927827291655610446),(1759,1080949679992873053)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2261234 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x5041ce8017027d 0x3dc0df84830dca 0xe541da83ef095a 0x26b42458443083a) (w 0x43c34181d300d2 0x1140758b150022 0x21fc2ac818d006e 0x52430580251106)) (q (w 0x3405288810062 0x460298043005e 0x80a00bc1d5011d 0x3c24780170056) (w 0x4541d389ef034e 0xecc03240178022 0x8a403c81070862 0xae05784b7074e))) (q (q (w 0x1ebc2a1846300a9 0x1e404281070862 0xac2017c229074e 0x3ac0178229048e) (w 0x2bc1d384b70056 0x1c5a00bc0170022 0x134c0a1803d0766 0x4740578009096e)) (q (w 0x440c6800d022a 0x2600b82930eba 0x156405784cd0421 0x1e42a183a1041e) (w 0x4400b80090452 0x14c008800d0152 0x150c00581448013 0x188c448400b801a)))) (q (q (q (w 0x4f4444888b19be 0xe00188e68023 0x7d447881db1221 0xb2c1948d29038e) (w 0x26bc11c8011002f 0x3414789d70526 0x3ac02980030012 0x2b9c23c81128023)) (q (w 0xd0c1a083d70bde 0x221c09e80db166e 0x222c001805302ae 0xa4c3ae81850ef6) (w 0x2244004829d159a 0x317c563402b801a 0x6dc02b402f8866 0x8bc1eb802f04d6))) (q (q (w 0xc09e80db166e 0x222c443801100ca 0x2414e8acd001a 0xac0cb805300f2) (w 0x3411f86631122 0xbe0da87d88057 0x240c680319462 0x17ac244847c806f)) (q (w 0xdc29e803d8bde 0x48c08e80fd0e0e 0xb2c0b182930eba 0x8d41ae40378262) (w 0x14f42f581370b6a 0xc1c00e80710052 0x4c401b8229199e 0xa4c3ae89af04de))))) (q (q (q (q (w 0x76165816302ca 0x11f438281510001 0x17bc2f585f10912 0x242c426896b0a7a) (w 0x1cb44d782cb003a 0x59400482930eba 0x44001805302c6 0xbc34740118056)) (q (w 0x1c1401e853d1222 0x3240e4823d0002 0x1d7402982fb0596 0x484091811d0526) (w 0xac0018011055e 0xfc41ee40118012 0xf429e8030803b 0x47405c80fd0e0e))) (q (q (w 0xb2c004818d0246 0xc1a014c16302ba 0xa4015c13310de 0xaac14989af0eba) (w 0x4400180298596 0xc611782a4805f 0x198c0cb8079050e 0xaac165802f01a6)) (q (w 0x29c0d1402f8022 0x21fc13580e102fe 0x198c3d2882f1106 0x740634037847e) (w 0x1c1c01e834306ba 0xa4c3ae81170de6 0x31a00ec16302ca 0x2ac1178033188a)))) (q (q (q (w 0x8a403c82870512 0xdc207800f003a 0x5743f681b50f92 0x4f441788870556) (w 0x1b4a00ec009001a 0x2ee424283f1076e 0x7141ae80c7056e 0xa24033822f03d6)) (q (w 0x1e400d826b050e 0x7415781971672 0x8fc14986630e5a 0x21f4441813d0f4a) (w 0x24006802f110e 0x14c00882ab0006 0x1e40188c588037 0xa40698663032e))) (q (q (w 0xd7200ec2ab0596 0x12462c4029948e 0x1fb43b080790666 0x221c11f8663036e) (w 0xaac004800d003a 0xc008801b00a6 0x26bc11c80168037 0x2414789d70526)) (q (w 0x4aa00bc0eb00a6 0x1f4595401d872a 0x345398bb9162a 0x38a017c0eb031a) (w 0x224416f80d903b2 0x58c07e86f307ba 0x1c54417888302ca 0x221c1ae83f1030a)))))) (q (q (q (q (q (w 0xc6004800d0472 0xec04e815310fd 0x275c01781f70062 0xa3c06385af0e5a) (w 0x8e409e835d0526 0x2400b888701d6 0xc00d8053001a 0x26bc01540118022)) (q (w 0x35444040178526 0x460298011001a 0x59c20f83b502d5 0x225c0618363067e) (w 0x61438a88991136 0x63c451823f0df6 0x21e409081230136 0x20cc450813b003e))) (q (q (w 0x2ee41db839a8037 0xae450889f017a 0x103c01582ff0079 0x3e438286e50036) (w 0x20cc09181210002 0xa4c3ae872d10f2 0x6450813b003e 0x3bc127857907a9)) (q (w 0x22a403680db16de 0x6143a588a11136 0x225c451823f0df6 0xbcc2458bd10186) (w 0x226444b8363067e 0xa7456681850e2a 0x227c450813b1146 0x5aa00dc0090022)))) (q (q (q (w 0x2f45dc8359076e 0x7ac04b809b02ce 0x3c0998c61059a 0x61438a88331136) (w 0x7c13782930e5a 0x8a400c80790276 0x6c207889f1142 0x3444c88790002)) (q (w 0x9bc00888a30012 0xb24020400180a6 0xabc08e87cb112e 0x4400688790002) (w 0x6e00e80bc8033 0xb6c1ae80711485 0x31840f0822f007e 0x7ac0f882890516))) (q (q (w 0x20cc44d80190036 0x45445188a1113e 0x21e415781210246 0x198c000819700f2) (w 0x240068011047e 0x3d41cd400180a6 0x28200cc1230242 0xb0c00a401b81b6)) (q (w 0x8a41838091059a 0x1f2a00ac293135e 0x6c00a811d134e 0x8242b98579114e) (w 0x20cc44d825f017a 0x7d4149872d1142 0x2444f800d10f2 0x1e9c08e8146802b))))) (q (q (q (q (w 0x21e4004889f01ca 0x228c00080eb001a 0xb740b9401b8022 0xc1c18280910116) (w 0x5400d82af0452 0x227c00080eb03ea 0x3414989af10f2 0x600888a30012)) (q (w 0x33c400c801f0139 0x4ec4508833081e 0x2f41db857304de 0x97c44f887903ea) (w 0x2400682930e5a 0xa7c0b5805e802b 0x8740b3809b0d5a 0xb6400f82330296))) (q (q (w 0x225c6cb803b04b2 0x97c05e83b7002a 0x20cc44d818d03ea 0x1cb44508899113e) (w 0x4ec00085c70526 0x484091800900a6 0x56006801110f2 0x6bc21a88571151)) (q (w 0x5ac026809a8033 0x16bc15e835d0b4e 0x15cc2f185df086a 0x7ac05e8bb9076e) (w 0xaac0da87ef0032 0x4843e5801501d6 0x20cc44d8123023a 0x228444c8879113e)))) (q (q (q (w 0xa7456682930e5a 0x14c09d8001001a 0x1e9a00ac0110012 0x365c042857319e2) (w 0x240c6800d04be 0x8bc0148bb88033 0xaac144828703d6 0x8a403c801901d6)) (q (w 0x228444f8053002a 0x2400882930e5a 0x4602d80018002 0x4e200ac00d10f2) (w 0x1a3c48840198da2 0x1fb40e180de8037 0x1fd4368879a803b 0xb2c00b82a90376))) (q (q (w 0xabc0ae823f0cc6 0x7e0dd8000802f 0x75c21985b514fd 0x4ec05e812f072a) (w 0x1e9c03f807102e6 0x7ac18282dd0386 0x39c0ad807918c2 0x4409982af0452)) (q (w 0x1cb414786c3001e 0x414e8acd0526 0x2444f88331136 0xa6450800d10f2) (w 0xa444b80110031 0x21e4451801f0fde 0x4006823f0cc6 0x4413a81328033))))))) (q (q (q (q (q (q (w 0x8244474029801e 0x318401281eb00e6 0x1fb43b0807900a6 0xa444388891116) (w 0x1cb411f8663001e 0x6400680090526 0x5c0294025803e 0x9400c80010022)) (q (w 0x6400f8025003a 0x4006823f0cc6 0x337c3c387a4802f 0x70c01680111116) (w 0x414789d7003e 0x5e00b80eb001a 0x7c00081c30059 0x7600881348033))) (q (q (w 0x34cc033827f079d 0x2400682ab035e 0x1d82004c00108be 0x5400887ed1656) (w 0x3ac0e181bb0032 0x5c004823f0cc6 0x3682004c001001a 0x63415786f70da2)) (q (w 0x70c00e823f0cc6 0x34004823f0cc6 0x32e2000c01f0002 0x209c5348237145a) (w 0x14f40c440099052 0x90a008c81f03a2 0x11c551401580f6 0x207c0e8853d03ea)))) (q (q (q (w 0xa7456682930e5a 0x5e11c88091036 0x8e40aa80c504b1 0xe54621842a8033) (w 0x97c44f8aa30ae6 0x8c4388401d8276 0x7e4db86f1107a 0x11e42b985331869)) (q (w 0x96305811f0c3a 0xa62b580990b3d 0xb2c1638011002d 0xa7456682930eba) (w 0x1ebc044810c8023 0x206200bc0eb165a 0x24e2015c00100b2 0xc22016c4b7015e))) (q (q (w 0xc64059402f8a02 0x414075865b06a2 0xa3465f821d0532 0x64c1ac8423077e) (w 0x1f940db879d02ee 0x9b42be87c1005e 0x19943a5877b1052 0xa3c0c289ab0d86)) (q (w 0x204440c8823047e 0xc6000881b1012 0x215a017c5b1005d 0x22a43d387ef089e) (w 0xbc38840379146 0x3c08480ff136e 0x275428087bc805f 0x12dc15882430846))))) (q (q (q (q (w 0x1dec11f89ab005e 0x12dc07f402f830a 0x200448f86f107f2 0xdc007802f000a) (w 0xc40d481ad0006 0x8e40af82ce800b 0x1fdc03280eb165a 0x144708899107e)) (q (w 0xc01881ad0352 0x40c1188db8800b 0x15cc0c08012805f 0x201c3fe85330a7a) (w 0x1d942f880248027 0x130429e80d10bd6 0x215c27f87e31222 0x122c149875d0026))) (q (q (w 0xac46df802f096e 0x196a009c2bd1b7a 0x1ef414c81a30632 0x14cc04180fb0fc6) (w 0xc5c10b86250ae6 0x14a408a8ccf060e 0x4c5f8801f02ea 0x304098802f0212)) (q (w 0x27c6de8dbf0596 0x6ac15e82b1096e 0xc40d683f50352 0x1b0c11f86fb0006) (w 0x140c2874b051e 0x19400b88ce8027 0x1401881ad0026 0x204079400580a6)))) (q (q (q (w 0x60a009c7c1104e 0x6741ae4017816a 0x2458086c9045e 0xb2c07585eb0556) (w 0x207c0068011143a 0x6143b5828f0cca 0x14c41482930eba 0x400280031022)) (q (w 0x4615589e48013 0x3415580b500cd 0x40401387ba803f 0xac411c801912fa) (w 0x3aa00cc28f13ae 0x215c21a801d003e 0x1cb400688a90fde 0x28c2ce401d8526))) (q (q (w 0xaac05a82670042 0x17ac3158db8804b 0x1d7429e801906ba 0xb2c16382390526) (w 0x9407582c70036 0x12ca00cc01d0596 0x7145148033099a 0x5c008801f05d6)) (q (w 0x291a008c2ab0f0a 0x5546bd835d051a 0x3ac163801b0472 0x7416580190022) (w 0x6b40d580050006 0xa3c4eb80090352 0x4602982930e5a 0x6d43ce843f00c5)))))) (q (q (q (q (q (w 0x5fc3fa4017837a 0x215a00cc79b024e 0x1e9c3f78897087e 0x140417b401b9152) (w 0x6601180191b72 0x4642f784790771 0x7625b87fd0a7a 0xd5c0be8bc30579)) (q (w 0xa3c33280c9068a 0x8436440258596 0x8e407582ab001a 0x9400e4021845e) (w 0xa4c3ae80230596 0x6c00c802100a6 0x6b40d4823f1356 0x1400880090356))) (q (q (w 0x20400340038006 0x1e15d81bd0f82 0x1f940da801300a5 0xc41480150a02) (w 0x14001800b0002 0x2040bf879c8013 0xe2003c827000e 0xb2c0a28111017e)) (q (w 0x14c008c00d0a86 0x5c36180070027 0x20440048817051e 0x1e00280030002) (w 0x2c400f854312fd 0x3401682b1086a 0x6ac00280030ab2 0xc002800b000e)))) (q (q (q (w 0x8fc4d580188013 0x6c3618012802b 0x140048015051e 0x6a40d681ab0006) (w 0xe002802b000e 0xbec59b862f0bdd 0xa4c3ae8a1d0596 0x14c410829d159a)) (q (w 0x1f941ab830909ee 0x207c414826d0376 0x1dec00088111046 0x1600181b1030a) (w 0x208416580210689 0x1f941ab828f0cca 0x14c00088291022 0x14003c1b10376))) (q (q (w 0x14bc03540058006 0xd2004c0eb197e 0x29a4029401380f6 0x209c0e087c10026) (w 0x7ac01440138002 0x2402985430e3a 0x1b0c4eb88110026 0x1f0419081c3051e)) (q (w 0x2600088270382 0x3aa009c0050006 0x2cc0754015834a 0x42407f8346802f) (w 0x224400783f9096e 0x440781a90fda 0x3e00680031102 0x6a43f688571121))))) (q (q (q (w 0x1e94007887f087e 0x2204000880f035a 0x22001c00d0006 0x209a004c003019e) (w 0x14c0058a69006a 0x1f041008ae1096e 0x205400481c102da 0xc0d880030002)) (q (w 0x6c40094005800a 0x41d540098006 0x704001400b8006 0x57c3458014801f) (w 0xd5c02986c30e3a 0x1f0419081bb0fca 0x206c41088271052 0x40d8828f1012))) (q (q (w 0x3c00580030012 0x17c460a80168013 0x1b0c332828d0ae6 0xa3c304820d1056) (w 0x14c4118829009e 0x311c03b87e506ae 0x208c41481bb0386 0x44088821102e)) (q (w 0x2400180050a3a 0x2042002c0030362 0xa3c36181b10022 0x4002800700a6) (w 0xc0e580090006 0xd0002 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h31 h55 h59 h61 h80 h95 h96 h107 h109 h111 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u109 Z3153 109) 125) 127)
  have u121 := (R u127 (R u125 (R u109 Z3162 109) 125) 127)
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have u93 := (R u127 (R u125 (R u109 Z3166 109) 125) 127)
  have good : Claims4 f s2261234 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3957,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z950,(R u98 Z1942 98),Z2989⟩,⟨⟨Z306,Z4041,Z306,Z306⟩,(R Z1176 u95 95),(R u107 Z2094 107),Z3463⟩,⟨⟨Z460,Z4149,Z460,Z460⟩,(R (R Z1363 u31 31) u59 59),Z2345,Z3690⟩,⟨(R Z694 u16 16),(R u98 Z1730 98),Z2665,Z3876⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3976 u117 117),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z997 82),(R Z1984 u55 55),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z333,(R (R Z4060 u93 93) u117 117),Z333,Z333⟩,(R u96 Z1210 96),(R u98 Z2163 98),Z3536⟩,⟨⟨Z524,(R Z4165 u121 121),Z524,Z524⟩,Z1404,Z2440,Z3764⟩,⟨(R u80 Z755 80),Z1778,Z2706,Z3899⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4000,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1046,Z2021,(R u63 Z3267 63)⟩,⟨⟨Z352,Z4096,Z352,Z352⟩,Z1236,Z2241,Z3578⟩,⟨Z565,Z1455,Z2512,Z3809⟩,⟨(R u96 (R u80 Z822 80) 96),Z1824,Z2795,Z3919⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4020,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1113 82),Z2046,Z3335⟩,⟨⟨(R u1 Z411 1),Z4133,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1297 18),Z2266,Z3639⟩,⟨Z626,(R u96 Z1540 96),(R (R Z2619 u55 55) u59 59),Z3841⟩,⟨(R u82 Z909 82),(R u109 Z1880 109),(R (R Z2909 u119 119) u128 128),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3961,(R u65 Z27 65),(R u65 Z27 65)⟩,Z961,(R u98 Z1949 98),(R (R Z3016 u121 121) u126 126)⟩,⟨⟨Z310,(R Z4045 u117 117),Z310,Z310⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2125 34),Z3488⟩,⟨⟨Z486,(R Z4153 u117 117),Z486,Z486⟩,Z1370,(R u109 Z2356 109),Z3726⟩,⟨(R u80 Z712 80),(R u98 Z1736 98),Z2678,Z3880⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3980 u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1007 82),Z1997,Z3194⟩,⟨⟨Z340,(R (R Z4064 u93 93) u126 126),Z340,Z340⟩,(R u96 Z1216 96),(R u107 Z2205 107),Z3542⟩,⟨(R u107 Z542 107),(R u96 Z1421 96),(R Z2458 u16 16),Z3784⟩,⟨(R u96 (R u80 Z806 80) 96),(R u107 Z1790 107),(R (R Z2722 u55 55) u61 61),Z3904⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4007 u117 117),(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1074 u93 93) u117 117),Z2028,(R Z3290 u32 32)⟩,⟨⟨(R Z374 u16 16),Z4100,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1247,(R Z2247 u43 43),Z3591⟩,⟨(R Z587 u16 16),(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3823⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1829 98),Z2871,Z3923⟩⟩,⟨⟨⟨Z261,Z4026,Z261,Z261⟩,(R u82 Z1120 82),Z2053,Z3385⟩,⟨⟨(R u1 Z424 1),Z4137,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1316 82),(R u125 (R u109 Z2308 109) 125),Z3654⟩,⟨Z645,(R u96 (R u80 Z1649 80) 96),(R (R Z2641 u119 119) u123 123),Z3854⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1901 u117 117),(R (R Z2933 u59 59) u61 61),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3965 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,Z966,Z1959,(R Z3093 u59 59)⟩,⟨⟨Z317,(R Z4049 u126 126),Z317,Z317⟩,Z1186,(R u34 Z2137 34),Z3496⟩,⟨⟨(R Z506 u66 66),(R Z4157 u126 126),(R Z506 u66 66),(R Z506 u66 66)⟩,(R (R Z1390 u95 95) u123 123),(R u109 Z2364 109),Z3756⟩,⟨(R (R Z745 u16 16) u31 31),(R u98 Z1742 98),Z2682,Z3884⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3984,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1025,(R (R Z2009 u111 111) u119 119),(R Z3198 u61 61)⟩,⟨⟨Z344,Z4086,Z344,Z344⟩,(R u96 Z1223 96),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3547⟩,⟨Z550,(R u96 Z1427 96),Z2472,Z3791⟩,⟨(R u96 (R u80 Z813 80) 96),Z1799,Z2755,Z3910⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4011 u121 121),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1081 18),Z2032,Z3320⟩,⟨⟨(R u80 Z381 80),Z4106,(R u80 Z381 80),(R u80 Z381 80)⟩,Z1259,(R u107 Z2254 107),Z3596⟩,⟨(R u80 Z598 80),Z1507,(R u98 (R u82 Z2577 82) 98),Z3829⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1839 98),(R Z2883 u55 55),Z3928⟩⟩,⟨⟨⟨Z288,Z4030,Z288,Z288⟩,Z1130,Z2058,Z3424⟩,⟨⟨(R u65 Z443 65),Z4141,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1325 82),(R u109 Z2320 109),Z3668⟩,⟨(R u109 Z653 109),(R u34 (R u1 Z1666 1) 34),(R (R Z2646 u119 119) u123 123),Z3861⟩,⟨Z926,(R u34 Z1911 34),Z2965,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3972,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z974 18),(R Z1979 u55 55),Z3112⟩,⟨⟨Z328,(R Z4056 u93 93),Z328,Z328⟩,Z1198,(R u98 Z2152 98),Z3517⟩,⟨⟨Z515,(R (R Z4161 u117 117) u126 126),Z515,Z515⟩,Z1397,(R u63 Z2402 63),Z3760⟩,⟨(R (R Z749 u16 16) u31 31),Z1765,Z2693,Z3895⟩⟩,⟨⟨⟨Z159,Z3992,Z159,Z159⟩,Z1038,Z2016,(R u63 Z3235 63)⟩,⟨⟨Z348,Z4092,Z348,Z348⟩,Z1227,Z2235,Z3572⟩,⟨(R u107 Z556 107),(R u96 Z1438 96),(R (R Z2482 u111 111) u128 128),Z3801⟩,⟨(R u80 Z818 80),(R u34 Z1810 34),Z2762,(R Z3915 u121 121)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4015 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1103 82),Z2042,Z3327⟩,⟨⟨(R u80 Z399 80),Z4110,(R u80 Z399 80),(R u80 Z399 80)⟩,(R (R Z1286 u93 93) u121 121),(R u107 Z2258 107),Z3632⟩,⟨Z619,Z1519,Z2594,Z3833⟩,⟨(R u82 Z902 82),Z1855,Z2901,Z3934⟩⟩,⟨⟨⟨Z300,(R Z4034 u93 93),Z300,Z300⟩,(R (R Z1155 u31 31) u55 55),Z2064,Z3456⟩,⟨⟨(R u65 Z450 65),Z4145,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1334 82),Z2341,Z3684⟩,⟨Z671,(R u98 (R u65 Z1692 65) 98),Z2654,Z3868⟩,⟨Z937,(R u98 Z1932 98),Z2971,Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3958 u121 121),(R u65 Z24 65),(R u65 Z24 65)⟩,Z951,(R u98 Z1943 98),Z2991⟩,⟨⟨Z307,Z4042,Z307,Z307⟩,(R (R Z1177 u95 95) u119 119),(R u109 (R u107 Z2103 107) 109),Z3464⟩,⟨⟨Z471,Z4150,Z471,Z471⟩,(R (R Z1364 u31 31) u59 59),Z2348,Z3697⟩,⟨(R Z695 u16 16),(R u98 Z1731 98),Z2670,Z3877⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3977,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z998 82),Z1985,(R Z3121 u123 123)⟩,⟨⟨Z334,(R Z4061 u93 93),Z334,Z334⟩,Z1212,Z2166,Z3538⟩,⟨⟨Z529,(R (R Z4166 u121 121) u126 126),Z529,Z529⟩,Z1410,Z2446,Z3765⟩,⟨(R (R Z776 u95 95) u111 111),(R u107 Z1780 107),Z2707,Z3900⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4002,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1048,Z2025,(R u63 Z3269 63)⟩,⟨⟨Z353,(R Z4097 u121 121),Z353,Z353⟩,Z1239,Z2242,Z3579⟩,⟨Z573,Z1464,(R Z2538 u121 121),Z3810⟩,⟨(R u96 (R u80 Z823 80) 96),(R u98 Z1826 98),(R (R Z2801 u117 117) u126 126),Z3920⟩⟩,⟨⟨⟨Z244,Z4021,Z244,Z244⟩,(R u82 Z1114 82),Z2047,Z3337⟩,⟨⟨(R u1 Z417 1),Z4134,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1299 18),Z2269,Z3641⟩,⟨Z630,(R (R Z1551 u93 93) u126 126),(R (R Z2620 u55 55) u59 59),Z3842⟩,⟨(R u82 Z910 82),Z1882,(R (R Z2910 u119 119) u128 128),(R Z3939 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3962,(R u65 Z28 65),(R u65 Z28 65)⟩,Z962,(R u98 Z1950 98),Z3071⟩,⟨⟨Z314,Z4046,Z314,Z314⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2128 34),Z3491⟩,⟨⟨Z491,Z4154,Z491,Z491⟩,Z1375,(R u109 Z2357 109),Z3729⟩,⟨Z722,(R u98 Z1737 98),Z2679,Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3981,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1009 82),(R (R Z2005 u111 111) u119 119),Z3195⟩,⟨⟨Z341,Z4079,Z341,Z341⟩,(R u96 Z1217 96),(R u107 Z2211 107),Z3543⟩,⟨(R u107 Z545 107),Z1424,(R Z2459 u16 16),Z3786⟩,⟨(R u96 (R u80 Z809 80) 96),Z1791,(R (R Z2724 u55 55) u61 61),Z3905⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4008 u117 117),(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1075 u93 93) u117 117),Z2029,Z3317⟩,⟨⟨(R Z375 u16 16),(R Z4101 u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,Z1248,(R u107 Z2250 107),Z3593⟩,⟨(R Z588 u16 16),(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3826⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1836 98),Z2872,(R Z3924 u93 93)⟩⟩,⟨⟨⟨Z276,Z4027,Z276,Z276⟩,(R u82 Z1121 82),Z2054,Z3395⟩,⟨⟨(R u1 Z426 1),(R Z4138 u121 121),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1319 82),(R u125 (R u109 Z2310 109) 125),Z3661⟩,⟨Z646,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z2642 u119 119) u123 123),Z3858⟩,⟨Z917,Z1905,(R (R Z2934 u59 59) u61 61),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3967,(R u65 Z32 65),(R u65 Z32 65)⟩,Z967,Z1965,(R Z3094 u59 59)⟩,⟨⟨Z318,(R Z4051 u93 93),Z318,Z318⟩,Z1188,(R u98 Z2145 98),Z3500⟩,⟨⟨(R Z510 u66 66),(R Z4158 u117 117),(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1392 u95 95) u123 123),(R Z2381 u126 126),Z3757⟩,⟨(R Z746 u16 16),(R u98 (R Z1745 u66 66) 98),Z2690,Z3885⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3985 u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1027,(R (R Z2010 u111 111) u119 119),(R Z3199 u61 61)⟩,⟨⟨Z345,Z4088,Z345,Z345⟩,Z1224,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3560⟩,⟨(R u107 Z551 107),Z1430,(R u80 Z2474 80),Z3792⟩,⟨(R u80 Z814 80),(R u34 Z1800 34),Z2756,Z3912⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4012 u121 121),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1083 18),Z2039,Z3321⟩,⟨⟨Z386,Z4107,Z386,Z386⟩,Z1260,(R u107 Z2255 107),Z3601⟩,⟨(R u80 Z610 80),Z1508,(R u98 (R u82 Z2583 82) 98),Z3830⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1840 98),(R Z2884 u55 55),Z3931⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4031 u121 121),(R Z294 u66 66),(R Z294 u66 66)⟩,(R (R Z1151 u31 31) u55 55),Z2059,Z3434⟩,⟨⟨(R u65 Z446 65),Z4142,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1328 82),(R u125 (R u109 Z2321 109) 125),Z3670⟩,⟨(R u109 Z657 109),(R u34 (R u1 Z1668 1) 34),Z2647,Z3862⟩,⟨Z934,(R u34 Z1916 34),Z2966,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3973,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z981 18),(R Z1981 u55 55),Z3117⟩,⟨⟨Z329,(R Z4057 u93 93),Z329,Z329⟩,Z1201,(R u98 Z2154 98),Z3521⟩,⟨⟨Z517,(R Z4162 u121 121),Z517,Z517⟩,Z1398,(R (R Z2404 u43 43) u45 45),Z3761⟩,⟨(R Z750 u31 31),(R Z1768 u43 43),Z2696,Z3896⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3993,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1039,Z2018,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z349,(R Z4093 u117 117),Z349,Z349⟩,(R u96 Z1228 96),Z2236,Z3574⟩,⟨(R u107 Z557 107),(R u96 Z1439 96),Z2488,Z3803⟩,⟨(R u96 (R u80 Z819 80) 96),(R u34 Z1811 34),Z2767,Z3916⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4016 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1107 82),Z2043,Z3328⟩,⟨⟨Z402,(R Z4111 u121 121),Z402,Z402⟩,Z1288,(R u107 Z2259 107),Z3633⟩,⟨Z620,Z1520,Z2597,Z3835⟩,⟨(R u82 Z903 82),Z1868,Z2904,(R Z3935 u117 117)⟩⟩,⟨⟨⟨Z302,Z4036,Z302,Z302⟩,Z1156,Z2074,Z3458⟩,⟨⟨(R u65 Z452 65),Z4146,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1337,Z2342,Z3686⟩,⟨Z680,(R u98 (R u65 Z1694 65) 98),Z2655,Z3873⟩,⟨Z940,(R u98 Z1936 98),Z2972,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3959,(R u65 Z25 65),(R u65 Z25 65)⟩,Z952,(R u98 Z1944 98),Z3007⟩,⟨⟨Z308,Z4043,Z308,Z308⟩,(R Z1178 u119 119),Z2117,Z3465⟩,⟨⟨Z472,(R Z4151 u126 126),Z472,Z472⟩,(R (R Z1366 u31 31) u59 59),Z2349,Z3703⟩,⟨(R u80 Z699 80),(R u98 Z1732 98),Z2671,Z3878⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3978 u121 121),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z999 82),Z1988,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z335,(R (R Z4062 u93 93) u121 121),Z335,Z335⟩,(R u96 Z1213 96),(R u107 Z2198 107),Z3539⟩,⟨⟨(R Z536 u43 43),(R Z4167 u126 126),(R Z536 u43 43),(R Z536 u43 43)⟩,Z1414,Z2456,Z3773⟩,⟨(R u80 Z804 80),(R u107 Z1781 107),Z2719,Z3901⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4004,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1052,Z2026,(R u63 Z3270 63)⟩,⟨⟨Z363,(R Z4098 u121 121),Z363,Z363⟩,Z1242,Z2243,Z3586⟩,⟨Z574,(R (R Z1469 u31 31) u61 61),(R (R Z2539 u117 117) u121 121),Z3813⟩,⟨(R u80 Z825 80),(R u98 Z1827 98),(R (R Z2804 u117 117) u126 126),Z3921⟩⟩,⟨⟨⟨Z247,Z4022,Z247,Z247⟩,(R u82 Z1115 82),Z2051,Z3339⟩,⟨⟨(R u1 Z421 1),Z4135,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1303 18),Z2275,Z3644⟩,⟨Z632,(R u96 (R u80 Z1644 80) 96),Z2630,Z3847⟩,⟨(R u82 Z912 82),(R u109 Z1887 109),(R Z2911 u128 128),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3963,(R u65 Z29 65),(R u65 Z29 65)⟩,Z963,Z1955,Z3085⟩,⟨⟨Z315,(R Z4047 u121 121),Z315,Z315⟩,Z1182,(R u34 Z2134 34),Z3493⟩,⟨⟨Z492,(R Z4155 u121 121),Z492,Z492⟩,Z1381,(R u109 Z2359 109),Z3745⟩,⟨Z724,(R u98 Z1739 98),Z2680,Z3882⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3982,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1011 82),(R Z2006 u111 111),Z3196⟩,⟨⟨Z342,Z4080,Z342,Z342⟩,Z1218,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3545⟩,⟨(R u107 Z547 107),(R u96 Z1425 96),(R Z2460 u16 16),Z3787⟩,⟨(R u96 (R u80 Z811 80) 96),(R u107 Z1792 107),(R (R Z2726 u55 55) u61 61),Z3906⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4009,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1076,Z2030,Z3318⟩,⟨⟨(R Z377 u16 16),(R Z4102 u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1251,(R u107 Z2252 107),Z3594⟩,⟨(R Z590 u16 16),Z1500,(R u34 (R u18 Z2560 18) 34),Z3827⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1837 98),(R Z2880 u55 55),Z3926⟩⟩,⟨⟨⟨Z277,Z4028,Z277,Z277⟩,Z1126,Z2056,Z3397⟩,⟨⟨(R u65 Z434 65),Z4139,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1322 82),(R u125 (R u109 Z2312 109) 125),Z3663⟩,⟨(R u109 Z648 109),Z1659,(R Z2643 u119 119),Z3859⟩,⟨Z922,(R u34 Z1906 34),(R (R Z2935 u59 59) u61 61),Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3968,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z969,Z1969,(R Z3096 u59 59)⟩,⟨⟨Z320,(R Z4052 u93 93),Z320,Z320⟩,Z1189,(R u98 Z2148 98),Z3505⟩,⟨⟨Z512,(R (R Z4159 u117 117) u121 121),Z512,Z512⟩,(R (R Z1393 u95 95) u123 123),(R u63 Z2390 63),Z3758⟩,⟨(R (R Z747 u16 16) u31 31),Z1746,Z2691,Z3886⟩⟩,⟨⟨⟨Z146,(R Z3986 u93 93),Z146,Z146⟩,Z1032,Z2011,(R Z3200 u61 61)⟩,⟨⟨Z346,Z4090,Z346,Z346⟩,(R u96 Z1225 96),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3561⟩,⟨(R u107 Z554 107),(R u96 Z1432 96),(R u80 Z2476 80),Z3794⟩,⟨(R u96 (R u80 Z815 80) 96),(R u34 Z1801 34),Z2757,(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4013,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1087 18),Z2040,Z3323⟩,⟨⟨(R u80 Z387 80),Z4108,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1264,(R u107 Z2256 107),Z3613⟩,⟨Z615,Z1509,(R u98 (R u82 Z2586 82) 98),Z3831⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1841 98),Z2897,Z3932⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4032,(R Z295 u66 66),(R Z295 u66 66)⟩,(R (R Z1153 u31 31) u55 55),Z2060,Z3445⟩,⟨⟨(R u65 Z447 65),(R Z4143 u117 117),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1329 82),(R (R u109 Z2324 109) u111 111),Z3680⟩,⟨(R u109 Z659 109),(R u34 (R u1 Z1669 1) 34),Z2652,Z3864⟩,⟨Z935,(R u34 Z1918 34),Z2968,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3974,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z983 18),(R Z1982 u55 55),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z330,(R Z4058 u93 93),Z330,Z330⟩,(R Z1203 u32 32),(R u98 Z2157 98),Z3524⟩,⟨⟨Z518,Z4163,Z518,Z518⟩,Z1402,Z2435,Z3762⟩,⟨(R u80 Z751 80),(R Z1770 u43 43),Z2697,Z3897⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3994,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1043,Z2019,(R u63 Z3265 63)⟩,⟨⟨Z350,(R Z4094 u117 117),Z350,Z350⟩,Z1231,Z2239,Z3575⟩,⟨(R u107 Z558 107),Z1444,Z2499,Z3805⟩,⟨(R u96 (R u80 Z820 80) 96),(R u34 Z1812 34),Z2768,(R Z3917 u126 126)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4017,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1108 82),Z2044,Z3331⟩,⟨⟨Z406,Z4112,Z406,Z406⟩,(R u18 Z1290 18),Z2261,Z3635⟩,⟨Z621,(R Z1521 u32 32),(R (R Z2615 u55 55) u59 59),Z3837⟩,⟨(R u82 Z906 82),(R Z1874 u45 45),(R (R Z2906 u119 119) u128 128),Z3936⟩⟩,⟨⟨⟨Z303,Z4037,Z303,Z303⟩,Z1161,(R (R Z2086 u43 43) u45 45),Z3460⟩,⟨⟨Z455,(R Z4147 u121 121),Z455,Z455⟩,Z1341,Z2343,Z3688⟩,⟨Z681,(R u98 (R u65 Z1695 65) 98),Z2656,Z3874⟩,⟨Z941,(R u98 Z1937 98),Z2977,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z3960 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,Z960,(R u98 Z1948 98),(R (R Z3013 u121 121) u126 126)⟩,⟨⟨Z309,Z4044,Z309,Z309⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2122 34),Z3467⟩,⟨⟨Z478,(R Z4152 u126 126),Z478,Z478⟩,(R (R Z1367 u31 31) u59 59),(R Z2354 u45 45),Z3706⟩,⟨(R u80 Z709 80),(R u98 Z1735 98),Z2673,Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3979,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1000 82),Z1991,Z3192⟩,⟨⟨Z336,(R Z4063 u93 93),Z336,Z336⟩,Z1215,(R u107 Z2200 107),Z3540⟩,⟨Z541,(R Z1415 u32 32),(R Z2457 u16 16),Z3774⟩,⟨(R u80 Z805 80),(R u107 Z1789 107),(R (R Z2721 u55 55) u61 61),(R Z3902 u93 93)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4006,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1071 u93 93) u117 117),Z2027,(R u63 Z3272 63)⟩,⟨⟨Z366,Z4099,Z366,Z366⟩,Z1245,(R Z2244 u43 43),Z3589⟩,⟨Z575,(R (R Z1470 u31 31) u61 61),Z2541,Z3817⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1828 98),Z2859,Z3922⟩⟩,⟨⟨⟨Z249,Z4025,Z249,Z249⟩,(R u82 Z1119 82),Z2052,Z3341⟩,⟨⟨(R u1 Z423 1),(R Z4136 u117 117),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1311,(R u109 Z2307 109),Z3651⟩,⟨(R Z643 u45 45),(R u96 (R u80 Z1646 80) 96),Z2636,Z3849⟩,⟨(R u82 Z914 82),(R u109 Z1893 109),Z2921,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3964,(R u65 Z30 65),(R u65 Z30 65)⟩,Z964,Z1958,(R Z3092 u59 59)⟩,⟨⟨Z316,Z4048,Z316,Z316⟩,Z1185,(R u34 Z2135 34),Z3495⟩,⟨⟨Z497,Z4156,Z497,Z497⟩,(R (R Z1389 u95 95) u123 123),(R u109 Z2362 109),Z3749⟩,⟨Z735,(R u98 Z1740 98),Z2681,Z3883⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3983,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1023,(R (R Z2008 u111 111) u119 119),Z3197⟩,⟨⟨Z343,Z4085,Z343,Z343⟩,(R u96 Z1222 96),(R (R u107 Z2218 107) u111 111),Z3546⟩,⟨(R u107 Z548 107),(R u96 Z1426 96),(R Z2461 u16 16),Z3789⟩,⟨(R u80 Z812 80),Z1795,Z2753,Z3909⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4010,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1077 18),Z2031,Z3319⟩,⟨⟨(R Z378 u16 16),Z4105,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1254,(R u107 Z2253 107),Z3595⟩,⟨Z594,Z1506,(R u34 (R u18 Z2561 18) 34),Z3828⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1838 98),(R Z2881 u55 55),Z3927⟩⟩,⟨⟨⟨Z282,(R Z4029 u117 117),Z282,Z282⟩,Z1129,Z2057,Z3399⟩,⟨⟨(R u65 Z440 65),(R Z4140 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1323 82),(R u125 (R u109 Z2319 109) 125),Z3665⟩,⟨(R u109 Z651 109),(R u34 (R u1 Z1663 1) 34),(R (R Z2645 u119 119) u123 123),Z3860⟩,⟨Z924,(R u34 Z1910 34),(R (R Z2938 u59 59) u61 61),(R Z3945 u93 93)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3969,Z88,Z88⟩,(R u18 Z972 18),Z1971,Z3111⟩,⟨⟨Z323,(R Z4053 u93 93),Z323,Z323⟩,Z1192,(R u98 Z2151 98),Z3506⟩,⟨⟨Z513,(R Z4160 u117 117),Z513,Z513⟩,Z1394,(R u63 Z2392 63),Z3759⟩,⟨(R (R Z748 u16 16) u31 31),Z1752,Z2692,Z3891⟩⟩,⟨⟨⟨Z158,Z3991,Z158,Z158⟩,Z1037,Z2013,(R Z3201 u61 61)⟩,⟨⟨Z347,Z4091,Z347,Z347⟩,(R u96 Z1226 96),Z2223,Z3563⟩,⟨Z555,(R u96 Z1433 96),(R u80 Z2479 80),Z3799⟩,⟨(R u96 (R u80 Z817 80) 96),(R u34 Z1802 34),Z2761,Z3914⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4014,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1089 18),Z2041,Z3325⟩,⟨⟨(R u80 Z388 80),(R Z4109 u117 117),(R u80 Z388 80),(R u80 Z388 80)⟩,(R (R Z1283 u93 93) u121 121),(R u107 Z2257 107),Z3620⟩,⟨Z618,Z1510,(R u98 (R u82 Z2587 82) 98),Z3832⟩,⟨(R u18 (R Z900 u2 2) 18),Z1852,Z2898,Z3933⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4033 u126 126),(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1154 u31 31) u55 55),Z2063,Z3452⟩,⟨⟨(R u65 Z449 65),(R Z4144 u117 117),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1332 82),Z2329,Z3682⟩,⟨(R Z665 u93 93),(R u98 (R u65 Z1689 65) 98),Z2653,Z3866⟩,⟨Z936,(R u34 Z1922 34),Z2969,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3975,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z985 18),(R Z1983 u55 55),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z332,(R Z4059 u93 93),Z332,Z332⟩,(R Z1208 u32 32),(R u98 Z2160 98),Z3525⟩,⟨⟨Z520,(R Z4164 u126 126),Z520,Z520⟩,Z1403,Z2436,Z3763⟩,⟨(R u80 Z752 80),(R u107 Z1777 107),Z2699,Z3898⟩⟩,⟨⟨⟨Z194,Z3999,Z194,Z194⟩,Z1044,Z2020,(R u63 Z3266 63)⟩,⟨⟨Z351,Z4095,Z351,Z351⟩,Z1235,Z2240,Z3577⟩,⟨Z559,Z1452,Z2511,Z3806⟩,⟨(R u80 Z821 80),(R u34 Z1813 34),Z2779,Z3918⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4018 u93 93),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1109 82),Z2045,Z3333⟩,⟨⟨(R u1 Z408 1),(R Z4113 u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1293 18),Z2265,Z3637⟩,⟨Z624,(R u96 Z1538 96),(R (R Z2616 u55 55) u59 59),Z3839⟩,⟨(R u82 Z907 82),(R Z1877 u45 45),(R (R Z2907 u119 119) u128 128),(R Z3937 u121 121)⟩⟩,⟨⟨⟨Z305,Z4038,Z305,Z305⟩,Z1167,(R u109 (R u107 Z2091 107) 109),Z3462⟩,⟨⟨Z459,(R Z4148 u121 121),Z459,Z459⟩,Z1355,Z2344,Z3689⟩,⟨(R Z693 u16 16),(R u34 (R Z1729 u2 2) 34),Z2664,Z3875⟩,⟨Z948,(R u98 Z1938 98),Z2978,(R Z3956 u117 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
