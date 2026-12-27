import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2577825 : Store4 := (node (node (node (node (node (lf 155655) (lf 8855234388183685070992) (lf 139103322218709) (lf 3162467)) (node (lf 3422773267) (lf 68723839311931) (lf 110016824868412175078228012) (lf 11677319192)) (node (lf 18143888220177) (lf 7047028807) (lf 9298262528114529304756) (lf 16107044899)) (node (lf 58827831894059) (lf 132505178595473) (lf 3195173) (lf 16913031292))) (node (node (lf 9597722763) (lf 7852171285) (lf 1585320401323032608) (lf 3342701)) (node (lf 32437539397651) (lf 139100906021037) (lf 1657386792527921232) (lf 10940022812)) (node (lf 123158188531868) (lf 113813212455051) (lf 16846315739) (lf 15369355310)) (node (lf 15906218155) (lf 7852433491) (lf 3277107) (lf 136354072559706))) (node (node (lf 95118293082253) (lf 66524816023605) (lf 1941733) (lf 3449251)) (node (lf 119859250954395) (lf 1441187618913452064) (lf 7852679219) (lf 1335326)) (node (lf 1417385) (lf 15906480269) (lf 1139548161054572732) (lf 136351925076026)) (node (lf 1071953480082866318) (lf 1558296054712647754) (lf 3547567) (lf 16912449637))) (node (node (lf 113261375774858) (lf 1414163272303001626) (lf 16175145129) (lf 105562780467216)) (node (lf 1288047087694594062) (lf 1663171) (lf 2007157) (lf 11677319203)) (node (lf 3825606697) (lf 62127843434569) (lf 3383707) (lf 14630469699)) (node (lf 132503030849709) (lf 51133398229021) (lf 3162451) (lf 132503030849709)))) (node (node (node (lf 1597579) (lf 12550840499) (lf 139103322218653) (lf 3178857)) (node (lf 15944596496403) (lf 68723570860061) (lf 139104127393965) (lf 1597464)) (node (lf 53328528777233) (lf 15638077641) (lf 2039929) (lf 16643981347)) (node (lf 102815948431499) (lf 132506252353737) (lf 3326245) (lf 15369617486))) (node (node (lf 10403045515) (lf 16443154611) (lf 15101206689) (lf 3457393)) (node (lf 50029859659795) (lf 106115557073053) (lf 132507192107185) (lf 10469531676)) (node (lf 417827) (lf 981896882577490058) (lf 2072701) (lf 136351119769646)) (node (lf 12684992653) (lf 1745045) (lf 3359035) (lf 15033253984))) (node (node (lf 17043571204103) (lf 11511308765289616048152) (lf 16040927399) (lf 3391869)) (node (lf 85837127663781805736280084) (lf 106115288670369) (lf 7718330419) (lf 548894)) (node (lf 1876141) (lf 1504246261309063182) (lf 2048238) (lf 113262583201856)) (node (lf 35737416622125) (lf 137453719216330) (lf 3293509) (lf 16643981418))) (node (node (lf 97317584773263) (lf 103916399648923) (lf 136905372803241) (lf 119856431841296)) (node (lf 157232243359758) (lf 1646787) (lf 68727597867093) (lf 12886237248)) (node (lf 11879653543) (lf 62127843434513) (lf 3375385) (lf 1876035)) (node (lf 106114751783057) (lf 68725987057741) (lf 3359067) (lf 106114751783057)))) (node (node (node (lf 4764852231) (lf 3825639475) (lf 8265136760400524181660) (lf 3359083)) (node (lf 14228357269) (lf 68723839311901) (lf 1135037413527748780) (lf 827416)) (node (lf 53330676293657) (lf 15638012041) (lf 1693419988130267192) (lf 102266258800686)) (node (lf 837764100167843978) (lf 8855446076609906966728) (lf 3244331) (lf 136353267253326))) (node (node (lf 13624369291) (lf 16443220149) (lf 1089996469384528034) (lf 3277173)) (node (lf 50031738707987) (lf 139100905906333) (lf 1085498367919587536) (lf 123155772080156)) (node (lf 1466531) (lf 14027432139) (lf 1711436585126035516) (lf 13087752250)) (node (lf 1433647) (lf 2040021) (lf 3522875) (lf 138553498501216))) (node (node (lf 25840603750407) (lf 16711688377) (lf 15571108006) (lf 3539325)) (node (lf 121508719763613) (lf 106115489988768) (lf 138005152948403) (lf 15033171998)) (node (lf 1324080283297005574) (lf 1071971074416656526) (lf 3260675) (lf 15369502784)) (node (lf 35737416622097) (lf 137453651968154) (lf 3342663) (lf 138554572243056))) (node (node (lf 6493974569610265067656) (lf 1126003273486450858) (lf 1630362445917470762) (lf 131951059927056)) (node (lf 35736342749213) (lf 1745097) (lf 136905641320629) (lf 13825761358)) (node (lf 12416589993) (lf 123709085573325) (lf 3522845) (lf 1597546)) (node (lf 132504104607917) (lf 123709890977997) (lf 3539291) (lf 132504104607917)))) (node (node (node (lf 13423149193) (lf 3825639445) (lf 9298167940976408625308) (lf 3539307)) (node (lf 1261038684137005064) (lf 139101174472891) (lf 1958095) (lf 16241279000)) (node (lf 123708011454621) (lf 58829174300683) (lf 136905574121656) (lf 113261375242286)) (node (lf 4094042157) (lf 63228026183699) (lf 3457327) (lf 15369715802))) (node (node (lf 95117487743115) (lf 1466535) (lf 893029) (lf 3211639)) (node (lf 120409073885339) (lf 9298023808193998979228) (lf 1085497268139327664) (lf 133051376877596)) (node (lf 10773348927599370633250) (lf 15906513101) (lf 139104664395965) (lf 15369453626)) (node (lf 1360112928808026126) (lf 16711950549) (lf 3440961) (lf 16241279077))) (node (node (lf 113809185431691) (lf 1116998273120764072) (lf 66528037642281) (lf 9663922192)) (node (lf 8117414157133615939724) (lf 581699) (lf 1126034063570518194) (lf 16107044894)) (node (lf 1384489) (lf 53331750412365) (lf 3416479) (lf 136352327729216)) (node (lf 62126769446953) (lf 68725987057755) (lf 3408207) (lf 62126769446953))) (node (node (lf 7674638256168252850312) (lf 1548349) (lf 68727060930667) (lf 10469212184)) (node (lf 53328528793625) (lf 1876181) (lf 139104933028021) (lf 15033720928)) (node (lf 15637749897) (lf 132505178595529) (lf 3473695) (lf 16241942642)) (node (lf 132503030800529) (lf 121510733455517) (lf 3473761) (lf 132503030800529))))) (node (node (node (node (lf 548871) (lf 8855301943827363070096) (lf 123709890928797) (lf 3195235)) (node (lf 5570256915) (lf 33539064504349) (lf 110016824881924623227781164) (lf 12482723864)) (node (lf 35736342732825) (lf 4899528713) (lf 9298276040562678857908) (lf 16107462768)) (node (lf 58827831861259) (lf 132506252353741) (lf 3227941) (lf 119860592590926))) (node (node (lf 10403029131) (lf 12416622771) (lf 193520556703776) (lf 3285391)) (node (lf 50029725442067) (lf 139100906021021) (lf 1657386792527921200) (lf 95667980976156)) (node (lf 123158188531856) (lf 120410282221707) (lf 16846315707) (lf 11677810734)) (node (lf 12685025453) (lf 5704933397) (lf 3309875) (lf 138553095848026))) (node (node (lf 112710479126669) (lf 35737953443865) (lf 2007269) (lf 3187075)) (node (lf 119859250946186) (lf 1441187618913386528) (lf 64329148555315) (lf 11677319198)) (node (lf 1482921) (lf 8707854109071898132620) (lf 1139548160517701820) (lf 138550948364346)) (node (lf 1071953480082833550) (lf 1558296054712647706) (lf 3178821) (lf 16913309820))) (node (node (lf 1187857) (lf 1414163272302936090) (lf 16712016073) (lf 9664225296)) (node (lf 157232310509594) (lf 1859779) (lf 68727597867123) (lf 11678277678)) (node (lf 7046832169) (lf 44535523123217) (lf 3490065) (lf 14631329882)) (node (lf 106114751783081) (lf 68725718605853) (lf 3277139) (lf 106114751783081)))) (node (node (node (lf 13020446858) (lf 16308936883) (lf 139103053717661) (lf 3211625)) (node (lf 46731190542357) (lf 68723839311925) (lf 1135039063399366860) (lf 13825064984)) (node (lf 53330676293661) (lf 14027399305) (lf 8121131113) (lf 16644333688)) (node (lf 102816082649227) (lf 123709085524113) (lf 3162407) (lf 13825294414))) (node (node (lf 11476787339) (lf 12685090997) (lf 123709823778976) (lf 3482023)) (node (lf 32437673615371) (lf 139101174472877) (lf 132507057856721) (lf 13087506460)) (node (lf 811043) (lf 981897982089117834) (lf 1711436585663037532) (lf 138550143057966)) (node (lf 15906349229) (lf 16443482325) (lf 3391803) (lf 131956428636256))) (node (node (lf 25840603766799) (lf 12953526453) (lf 16040878247) (lf 3416479)) (node (lf 85837127663781805736280076) (lf 869298094524989600) (lf 7718199347) (lf 1597470)) (node (lf 1876149) (lf 1504246261309030414) (lf 3162371) (lf 119859653066816)) (node (lf 62125695688749) (lf 120960977551514) (lf 3342661) (lf 16912449642))) (node (node (lf 114910844559503) (lf 138001394393267) (lf 9150666052578913616040) (lf 123154966773776)) (node (lf 1318945) (lf 1679555) (lf 68727597867061) (lf 1335363)) (node (lf 12416524455) (lf 62128917192781) (lf 3424537) (lf 1597541)) (node (lf 132504104607919) (lf 68725987057693) (lf 3391835) (lf 132504104607919)))) (node (node (node (lf 4765048839) (lf 4094074931) (lf 9298167940976811344028) (lf 3391851)) (node (lf 14228553877) (lf 106115557187765) (lf 1974511) (lf 1875992)) (node (lf 53330676293649) (lf 1663051) (lf 16712114409) (lf 105564793733166)) (node (lf 1417261) (lf 8265082710607389065360) (lf 3309867) (lf 138552290541646))) (node (node (lf 13624500363) (lf 9002857885867424759956) (lf 1876069) (lf 3309941)) (node (lf 50031738707979) (lf 7084401006900703232156) (lf 1085498367919587504) (lf 15369207836)) (node (lf 1859747) (lf 14832738507) (lf 139105067245805) (lf 113262180548666)) (node (lf 1360113478899417126) (lf 1843401) (lf 3350935) (lf 1876074))) (node (node (lf 43432789794823) (lf 16711622825) (lf 15973810342) (lf 3383707)) (node (lf 6936696433977169445004) (lf 106115221553312) (lf 134706483716275) (lf 827422)) (node (lf 11745435815) (lf 130855844044942) (lf 3293443) (lf 12885770304)) (node (lf 62126769446959) (lf 1810525) (lf 3162443) (lf 136355683172466))) (node (node (lf 7674566190327676371080) (lf 1126003273486450842) (lf 1630362445917274154) (lf 133050571571216)) (node (lf 53328528793629) (lf 1876169) (lf 139104664576213) (lf 14630469667)) (node (lf 15637815465) (lf 132505178595533) (lf 3359007) (lf 16107044931)) (node (lf 132503030833297) (lf 139103322218715) (lf 3318163) (lf 132503030833297)))) (node (node (node (lf 1138699) (lf 7852204085) (lf 1843297) (lf 3178861)) (node (lf 1269787) (lf 103916399665309) (lf 1958063) (lf 16643981336)) (node (lf 123708011454609) (lf 99739700883462732043010058) (lf 16980599027) (lf 119858445107246)) (node (lf 7315365933) (lf 12470512450370236071954) (lf 3506479) (lf 14630600794))) (node (node (lf 112709673787531) (lf 12349489318) (lf 958565) (lf 3252619)) (node (lf 120409073868939) (lf 1581121) (lf 1990771) (lf 136349911810076)) (node (lf 1384611) (lf 14027432077) (lf 139104127525053) (lf 12483117114)) (node (lf 131403519221927) (lf 16711950537) (lf 3473729) (lf 16242221170))) (node (node (lf 113811198697611) (lf 1531963) (lf 13282196222757233557544) (lf 10939924496)) (node (lf 8117414155484147122316) (lf 614467) (lf 137455330025650) (lf 16241279006)) (node (lf 3288670247) (lf 62127843434573) (lf 3482023) (lf 138551351017536)) (node (lf 62126769446929) (lf 53332555816989) (lf 3457359) (lf 62126769446929))) (node (node (lf 7674638256168252833928) (lf 35738222026805) (lf 62129722712109) (lf 245784)) (node (lf 35736342749201) (lf 1026937276964864194) (lf 136905641074869) (lf 1335397)) (node (lf 8560118009301034123400) (lf 114912858284177) (lf 3490079) (lf 16643981379)) (node (lf 132504104607889) (lf 139103053766861) (lf 3490145) (lf 132504104607889))))) (node (node (node (node (lf 9518817198302440800262) (lf 1466419) (lf 139103322218701) (lf 3309923)) (node (lf 5570453523) (lf 68723570860085) (lf 139104396091597) (lf 12885426200)) (node (lf 53328528777241) (lf 7047094345) (lf 991347) (lf 16241279011)) (node (lf 90067113590792198824411146) (lf 123709085556881) (lf 3260709) (lf 123159127523406))) (node (node (lf 11476770955) (lf 12685058227) (lf 15101305041) (lf 3375473)) (node (lf 50031738724379) (lf 106115557138589) (lf 1657386792527724592) (lf 102265050841116)) (node (lf 319523) (lf 120410416439435) (lf 16846119099) (lf 131953073193006)) (node (lf 11879686285) (lf 1810645) (lf 3326259) (lf 15033213024))) (node (node (lf 112711552868493) (lf 66524816023593) (lf 16040927459) (lf 3219847)) (node (lf 33537051025421) (lf 1441187618644951072) (lf 64329148424243) (lf 12482723870)) (node (lf 1876137) (lf 1695823) (lf 1139544861982818492) (lf 12885450816)) (node (lf 1071952929991475342) (lf 1558296054712582170) (lf 3195205) (lf 16107044970))) (node (node (lf 82209907429036952849072140) (lf 1414162721943142426) (lf 16712016041) (lf 13087408144)) (node (lf 1288047087694594062) (lf 696393) (lf 68727329415253) (lf 12483584058)) (node (lf 3825541129) (lf 62128917192783) (lf 3522833) (lf 15033172035)) (node (lf 97318524493969) (lf 68725987057749) (lf 3293523) (lf 97318524493969)))) (node (node (node (lf 4764803079) (lf 16308986035) (lf 139103053652125) (lf 3309929)) (node (lf 10182981059645553156114) (lf 35738221912093) (lf 1135039063399366828) (lf 14630469656)) (node (lf 35736342700049) (lf 1908937) (lf 8121131065) (lf 16912449571)) (node (lf 837765199746654370) (lf 132505178546321) (lf 3211559) (lf 131955220676686))) (node (node (lf 13624270987) (lf 12416622741) (lf 1859683) (lf 3506545)) (node (lf 50029859659787) (lf 139101174472861) (lf 132507057660081) (lf 113260167282716)) (node (lf 1368227) (lf 1679437) (lf 1711436585663037500) (lf 105565599039546)) (node (lf 15906218125) (lf 14832803989) (lf 3473723) (lf 133055940280416))) (node (node (lf 43432789811215) (lf 16711622837) (lf 15973810402) (lf 3473789)) (node (lf 121506840682651) (lf 106115490054320) (lf 63228563054643) (lf 13825064990)) (node (lf 1026919682631073954) (lf 1504245711217672206) (lf 3187075) (lf 123158187999296)) (node (lf 35737416622121) (lf 137453719216282) (lf 3162439) (lf 133057014022256))) (node (node (lf 114910844559501) (lf 138001394393259) (lf 59930564976683) (lf 15369109520)) (node (lf 18144022470681) (lf 1745091) (lf 112434528969722038816768052) (lf 1597603)) (node (lf 11342766217) (lf 62128917192777) (lf 3522841) (lf 1876163)) (node (lf 132503030849681) (lf 68725718556701) (lf 3473755) (lf 132503030849681)))) (node (node (node (lf 13745036271623) (lf 7852171315) (lf 9298167940976811278492) (lf 3457387)) (node (lf 1261025489527668744) (lf 106115557187757) (lf 16175194319) (lf 868376)) (node (lf 106113677893777) (lf 50033081294923) (lf 16712114361) (lf 11677491246)) (node (lf 3288703019) (lf 8855446076609772716176) (lf 3359023) (lf 123159932829786))) (node (node (lf 7453250302387237781643) (lf 1515699) (lf 827491) (lf 3342709)) (node (lf 102814874558603) (lf 9298023808194401697964) (lf 1085498367919390896) (lf 10469851164)) (node (lf 368681) (lf 15906480331) (lf 139104664527069) (lf 119859250413626)) (node (lf 1360113478899417102) (lf 2040033) (lf 3375425) (lf 16107044965))) (node (node (lf 43433863667727) (lf 136902151184565) (lf 15973761190) (lf 9663873040)) (node (lf 8117288054694580748428) (lf 869298094524989600) (lf 138005018599603) (lf 1875998)) (node (lf 1384615) (lf 130855776895118) (lf 3326211) (lf 131954281152576)) (node (lf 62125695688721) (lf 53332555817045) (lf 3244363) (lf 138554706460786))) (node (node (lf 7674638247921714299016) (lf 1126003273486385306) (lf 1630361895557480490) (lf 136349106503696)) (node (lf 18144022437905) (lf 1745101) (lf 139104664576181) (lf 14631067738)) (node (lf 12416524425) (lf 114912858316945) (lf 3408159) (lf 16107724912)) (node (lf 106114751733905) (lf 123709890977949) (lf 3375457) (lf 106114751733905)))) (node (node (node (lf 1812062219) (lf 4094074901) (lf 193520556802128) (lf 3244397)) (node (lf 32437673631771) (lf 139100906021045) (lf 16040714415) (lf 16912449560)) (node (lf 105563922071696) (lf 99740291179273090748661770) (lf 16980599003) (lf 123156980039726)) (node (lf 11879686315) (lf 1744981) (lf 3522863) (lf 131956025983066))) (node (node (lf 95118293049483) (lf 1515577) (lf 1876195) (lf 3309943)) (node (lf 102265051635850) (lf 35738221944865) (lf 7852679267) (lf 138548935098396)) (node (lf 1417379) (lf 15906611405) (lf 1139548161054703836) (lf 131953878499386)) (node (lf 792729753094504590) (lf 136354475966664) (lf 3506497) (lf 16643981413))) (node (node (lf 95667176464522) (lf 33539064422427) (lf 16712081641) (lf 95667175669776)) (node (lf 8117414157133615890572) (lf 680003) (lf 134156727894194) (lf 16643981342)) (node (lf 3825541159) (lf 44535523155985) (lf 3514795) (lf 13825065027)) (node (lf 106114751783085) (lf 68725718605909) (lf 3490127) (lf 106114751783085))) (node (node (lf 3422724115) (lf 35738222026797) (lf 68726792478765) (lf 286744)) (node (lf 53328528793617) (lf 1468213065706651654) (lf 9298276040563618513076) (lf 1876131)) (node (lf 1400875) (lf 132506252353743) (lf 3522847) (lf 16644595832)) (node (lf 7084346957107568115856) (lf 121510733389981) (lf 3514795) (lf 7084346957107568115856))))) (node (node (node (node (lf 1335435) (lf 11289920812058490978322) (lf 123709890863261) (lf 3342691)) (node (lf 1220629) (lf 68723570860077) (lf 139104396091565) (lf 548888)) (node (lf 35736342732817) (lf 1712329) (lf 25099698290) (lf 16241680498)) (node (lf 102816082665643) (lf 132505178579089) (lf 3309861) (lf 13825253454))) (node (node (lf 13624254603) (lf 12148170901) (lf 15101304993) (lf 3408241)) (node (lf 32437673615379) (lf 139101174472885) (lf 1657386792259289136) (lf 105563585773596)) (node (lf 352291) (lf 927853687049044106) (lf 1135045111048782010) (lf 133052584837166)) (node (lf 15906250925) (lf 2007253) (lf 3211577) (lf 15369764960))) (node (node (lf 1171471) (lf 66524816023577) (lf 15638225063) (lf 3375485)) (node (lf 51129237069837) (lf 106115557171377) (lf 7718330451) (lf 12885426206)) (node (lf 1482925) (lf 1504246261309063238) (lf 2056431) (lf 13087801408)) (node (lf 1450033) (lf 1558295504352788506) (lf 3227973) (lf 16241279082))) (node (node (lf 82209907429036952849072136) (lf 103916399648939) (lf 15638012073) (lf 113259361976336)) (node (lf 157232310509582) (lf 11953940565911115726914) (lf 68727329415221) (lf 12885426211)) (node (lf 7046897705) (lf 53331750412305) (lf 3277077) (lf 15033983072)) (node (lf 132503030849705) (lf 53332555767837) (lf 3342675) (lf 132503030849705)))) (node (node (node (lf 2617368583) (lf 1089973376486105250) (lf 9298167940976811344076) (lf 3342697)) (node (lf 117110136348821) (lf 68723839311917) (lf 1080994217999302828) (lf 15033171992)) (node (lf 53328528744465) (lf 1646729) (lf 8121032761) (lf 16912769148)) (node (lf 783720904639398026) (lf 132506252353681) (lf 3309863) (lf 133054732320846))) (node (node (lf 11476885643) (lf 16443187381) (lf 13060808269526108487714) (lf 3539313)) (node (lf 50031738740763) (lf 139100905971869) (lf 132506789224625) (lf 119857237147676)) (node (lf 1400995) (lf 7315496973) (lf 1711436585662906428) (lf 12482797626)) (node (lf 8707709976289488486540) (lf 1843413) (lf 3506491) (lf 136354475212896))) (node (node (lf 43433863553039) (lf 12953526441) (lf 130857454813350) (lf 3506557)) (node (lf 121508719730843) (lf 106115490054304) (lf 138005152948451) (lf 14630469662)) (node (lf 1368103) (lf 130855844045002) (lf 3195139) (lf 12885729344)) (node (lf 62125695688745) (lf 1126020867820175514) (lf 3211591) (lf 136355548954736))) (node (node (lf 114910844690577) (lf 846779546229620890) (lf 1630362445917470794) (lf 9664544784)) (node (lf 18144022470673) (lf 1679561) (lf 139104933028083) (lf 13825064995)) (node (lf 15637749927) (lf 62128917192721) (lf 3391773) (lf 868419)) (node (lf 106114751766673) (lf 123709890978005) (lf 3490139) (lf 106114751766673)))) (node (node (node (lf 40133852274697) (lf 4094107701) (lf 9298154428528259072156) (lf 3506539)) (node (lf 1261038684137005076) (lf 106115557187741) (lf 16175194287) (lf 16107044888)) (node (lf 123705863938193) (lf 58829979639883) (lf 16712016057) (lf 13087653934)) (node (lf 7315234859) (lf 63228026200147) (lf 3408175) (lf 14630559834))) (node (node (lf 86321394720907) (lf 1515687) (lf 860261) (lf 3162487)) (node (lf 120407060603019) (lf 9298010295745849426076) (lf 1085498367650955440) (lf 131951865233436)) (node (lf 434217) (lf 14832771277) (lf 139104664527037) (lf 123157785346106)) (node (lf 1360113478899384334) (lf 2040009) (lf 3408193) (lf 16108003440))) (node (node (lf 96216999387275) (lf 136902151184553) (lf 1908841) (lf 85771570872336)) (node (lf 8117414157133615939732) (lf 1597507) (lf 137455330025698) (lf 868382)) (node (lf 1433767) (lf 1712209) (lf 3350935) (lf 133053792796736)) (node (lf 62126769446957) (lf 53332555817037) (lf 3359055) (lf 138555109113976))) (node (node (lf 7674638256168252850316) (lf 1126002723126591642) (lf 1941613) (lf 138548129792016)) (node (lf 35736342749209) (lf 1876173) (lf 139104933028053) (lf 15033172003)) (node (lf 15637881001) (lf 123709085573321) (lf 3440927) (lf 16241279043)) (node (lf 132504104607913) (lf 139103053766869) (lf 3408225) (lf 132504104607913)))) (node (node (node (lf 2885902347) (lf 7852236853) (lf 193520556802080) (lf 3260781)) (node (lf 50029859676187) (lf 103916399599773) (lf 1974385) (lf 10469228572)) (node (lf 123156108116112) (lf 120410416455883) (lf 16980598971) (lf 11677769774)) (node (lf 12684992683) (lf 6241820755) (lf 3162419) (lf 133055537627226))) (node (node (lf 112710479093899) (lf 35737953542169) (lf 1908965) (lf 3424633)) (node (lf 119857237680266) (lf 1441187618913452080) (lf 7852679251) (lf 286750)) (node (lf 1482915) (lf 14832738445) (lf 1139548161054703804) (lf 133053390143546)) (node (lf 1071953480082866342) (lf 1794139) (lf 3522881) (lf 16644874360))) (node (node (lf 113259362508938) (lf 1414163272303001642) (lf 16175145161) (lf 102264245534736)) (node (lf 18144022454287) (lf 811075) (lf 137455262777522) (lf 16912449566)) (node (lf 7046766631) (lf 53331750412361) (lf 3547567) (lf 13826023502)) (node (lf 97318524526737) (lf 51133398294557) (lf 3539279) (lf 97318524526737))) (node (node (lf 5570207763) (lf 35738222026781) (lf 110016382146554406048989228) (lf 1335320)) (node (lf 53330676293663) (lf 1646665) (lf 9150688575524852891828) (lf 1335402)) (node (lf 32438747504683) (lf 123709085573265) (lf 3178789) (lf 16912449603)) (node (lf 8855301943827497320616) (lf 139103053766813) (lf 3539297) (lf 8855301943827497320616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f6633581d50e39 0x1c4a240c4390901 0x19823edc1d503b6 0x1f6e3ed865d03a6) (w 0xbea3eec365068d 0x194c2b947df860e 0x16d23f1c5b50fc3 0x1f8c16147e58ca6)) (q (w 0x1fa605780e28fcf 0x1e8436e874101fe 0x16fe2af85be8fd7 0x15742de47ed858a) (w 0x18fa3f7c57b058a 0x1cda2dcc5b90c82 0xc1c1de463f815e 0x1fce32985948fe3))) (q (q (w 0x17d23fac0ff0845 0x1fe607387f78fc2 0x17d42d4c6530b51 0x17242f985868ff7) (w 0x108a3fec2e70272 0x1f942ca47ff8226 0x20060b7846a8b2b 0x1f7e1a983310fbd)) (q (w 0xbea401c6530c49 0x15f2402c37506f6 0x2bc072857d8abe 0x158e2fe8562900f) (w 0xb12404c7f30c49 0xf6c35b480b83a6 0x18ac2bc480d8f3a 0x43c211480f8b32)))) (q (q (q (w 0x2bc072481186de 0x1f7e3ef83549027 0x1b1440ac1810369 0x3ec33548178d86) (w 0x4c4005481981fe 0x20761bf83529037 0x81c2bf86430b3d 0xc841a7459f8272)) (q (w 0x208614082be903f 0x14b2117c22f0a05 0x128a142c4eb050a 0x207a411c1cf08b2) (w 0x203c072481f8a8e 0x209e2d485b4904b 0x1d2c3a683f30eb5 0x20ae0ab844e9053))) (q (q (w 0x1522416c4ef09b5 0x1f8c073482f8a3a 0x17da419c2c31063 0x152241ac6490c96) (w 0xab436f4837893a 0x17f42fd48398d8e 0x108441ec5bd1077 0x176a420c2c3107f)) (q (w 0x7dc16945db8c56 0x17762fe85dc9087 0x1fdc21048458b36 0x192432585b6908f) (w 0x212e05b800a9093 0x17d4426c6530bd1 0x21462ae85ae909f 0x15d4429c64b0b55))))) (q (q (q (q (w 0x214642885ee90ab 0x1cc4372884b0e69 0x1d8c37a800a9097 0x212c05c80b50deb) (w 0x215e42686469097 0x216638787810015 0x1ba63a386e90015 0x1be637c87670015)) (q (w 0x1b9639886e50015 0x216e202840105f5 0x166242ec83d0585 0x16ec0db85998ab6) (w 0x110c159853e90bf 0x21860a4814b0882 0x2f2431c37105f5 0x1bf400548658012))) (q (q (w 0xf22433c2fb0dfb 0x110c29e486985c2 0x200c2b9486b8882 0x21b619c853c8ae7) (w 0x15222cec55f0b39 0xfec17d486f8936 0x21ce325864890e3 0x1b4243ac55d0af5)) (q (w 0x1602420c6c71082 0x169e09c85a70c8a 0x166a43bc1dd0299 0x15762bd81b70aba) (w 0x14fa2bdc5c305cd 0x53243cc4410886 0x1622387c7c30e1e 0x15222abc1390aae)))) (q (q (q (w 0x147c2a445898a4a 0x21de0f1887690f7 0xa54166819d04e1 0x10f422184d890fb) (w 0x6dc3f985f490ff 0x220e24284b09103 0xb0a442c1eb0599 0x194c2eb488790be)) (q (w 0x17aa445c5f51113 0x11743e8488d8c96 0x22462ed8578911f 0x7c416848938696) (w 0x8ea44bc2ab112b 0x17244cc12d0262 0x226e1a9834f005a 0xd3c170833305f5))) (q (q (w 0x89411d489d8856 0x22861b8889c913f 0x22640ab889f10ed 0x226619283c890ef) (w 0x227e0ab849b08a5 0x1af2451c1570389 0x1cfa452c28104fe 0x1152453c6b904fe)) (q (w 0x1fbc07348a985c6 0x1ef42d382489157 0x1b8c38b800a8493 0x1d7c378800a8b4f) (w 0x1ac404f87948dc7 0x10f422184d68de3 0x22be40780e6915b 0x134410748b1836e)))))) (q (q (q (q (q (w 0x82413844d18452 0x110c28c48b38526 0xc3425b48b5887e 0x156c31448b7860e) (w 0x1ec41f187949173 0xbd41ca48bb8d62 0x194c30848bd85e2 0xa240c082628ca7)) (q (w 0x23060e882c4917f 0x128a461c85f0589 0xac03848c59012 0x8ac15b48c7804a) (w 0x232e22084909193 0x12d2466c6430a95 0x6040dc48cf838e 0x6d42ca82c291a3))) (q (q (w 0x15342a5800491a7 0x153630884728a97 0x1532308c8730c4d 0x6740c8454d8ac2) (w 0x189e32585968ac3 0x209c13148d58b56 0x1ca246bc2c1104f 0xbea46cc7410302)) (q (w 0x157c2d848db86f2 0x16c62d486468abf 0x16ea2ebc8030bad 0xb142adc6290ab6) (w 0xfdc4384629894a 0x6d2401c3c907ef 0xe9c27f4871918a 0x18563158614918b)))) (q (q (q (w 0x8c429e45ad8b5a 0x604239462b8a86 0x11cc2d6826291bb 0x237e32586128b5b) (w 0x98a470c4ad091d 0x15662ac82790b56 0x6d22d5c45f0961 0x189c30948099012)) (q (w 0x189e1d585428c27 0x1782471c2e107a1 0x23962e185e18c86 0x170c2e9c6430ba5) (w 0x1ea473c2e70636 0x74433848e9861e 0x23ae0d881d30e4a 0xbea476c4790a61))) (q (q (w 0x14841e848ef875e 0x23ce23c84a491e3 0xd3a47ac49906a9 0xfc417d48f78932) (w 0x23ee14486a691f3 0xc1c47ec3a505f5 0xe9c17d48ff866e 0xe9c18782fa9203)) (q (w 0xebc1d982fa9207 0x241e1dd82fa920b 0x962467c477119d 0x60439649098282) (w 0x23e61f788f89217 0xd3a1bbc37710c5 0x2a431c49506fa 0xb4233fc6890cfe))))) (q (q (q (q (w 0x170a486c2d30456 0x541738005119a 0x2640458089002e 0x140a00ac101012e) (w 0x2a00bc5390462 0xe2417d408b8276 0x8f422b85188277 0x170e10682768713)) (q (w 0xa5413a48cd8a8e 0xb3a488c547121f 0x10aa489c2d30346 0x217420f4915860e) (w 0x104c17a8414922f 0x10561b784228827 0x18b248cc03106a9 0xeac26b491b8bfa))) (q (q (w 0xcdc19f8074923b 0x24860f481c0923f 0x38c491c7f7083d 0x26c493c3d3124b) (w 0x148447889298792 0xf4419983cc9257 0x24be10684de925b 0x192c2ba49318a46)) (q (w 0x46c1c2842a9267 0xf240188326926b 0xa441604937879a 0x124619e84909273) (w 0x107249dc1f70965 0x24f61b283491116 0x12da49fc47908dd 0x24cc2f5494188ba)))) (q (q (q (w 0x2bc1e287e90bd7 0xee61dc89069267 0xf1209dc3830275 0x1242483c317013e) (w 0x250e25b84b1034e 0x3944a2c7f70845 0x25260268367128f 0x15224a5c09d01c5)) (q (w 0x3bc33c494d8a46 0x146c29e494f8caa 0x254e00c807a92a3 0xd424aac3d90789) (w 0x107a4abc0310052 0x256e1e18959909e 0x13622fdc91b0bf5 0x9e413a491b841a))) (q (q (w 0x257e4a280e292bb 0x25860aa8461089d 0x1c924b1c35f0845 0xab4167496586ca) (w 0x25a615186a292cf 0x14c22e5c5cb05cd 0x1fdc071496b9092 0x25b614486a28fef)) (q (w 0x10724b7c28904c1 0x14c24b8c4a10bf6 0xb32324c64b0c92 0xd94252497383ee) (w 0x25de127823a92eb 0x25e62328155089d 0x14aa2e3c5c705cd 0x10724bdc4a10c22))))))) (q (q (q (q (q (q (w 0x200422a497d8bea 0x13bc4a84801889a 0x2606057826492ff 0x19724c1c1130cb9) (w 0xd5c1b4842b022e 0x261e05783c4930b 0x135a2e4c5c905cd 0x8a42814989885a)) (q (w 0x10824c5c4d709be 0x1344c6c3491116 0x1c424c7c36701fa 0x25a6057809f12d2) (w 0x17ba472c8e505cd 0x2ec1e845ef8bfa 0x26463fd82648bfb 0x1caa2f4c7e50bd1))) (q (q (w 0x1f961e983d90a7a 0x14ba4c9c85b12a1 0x117425849958b62 0x266602680e4932f) (w 0x224e026889301c9 0x83a0b6c16d0031 0x110c27f420f8262 0x1406221850089ff)) (q (w 0x632218c1330861 0x4bc0c8418d825e 0x63e097818e8323 0x8ba27ec44309f9) (w 0x110c281422f8886 0xca617083288a07 0xc9a247c441091d 0xb84195432785c2)))) (q (q (q (w 0x11ae21f846a8657 0x1232245c4410915 0x4c4268448d8882 0x134622189028263) (w 0x1582462c4431189 0xeac00b4561825e 0xbf616c82fc802f 0xc6a18ec2db0639)) (q (w 0x10dc22d431b85b6 0x13b621d84ec88b7 0x120a103c129040d 0x10e423f44838872) (w 0xe6e16e839a88ff 0x5420c2c1270309 0x4ac2174125824a 0x54622088e08257))) (q (q (w 0x21da217c1290b3d 0x1c24124459f858e 0x21de17788a08493 0x122a9c5530009) (w 0x153c00245558aaa 0x162a880048a9f 0x4e22a8c57f0271 0x160c09c457f8b02)) (q (w 0x160e2c281388b03 0xb9a09cc5870271 0x18e428342e78b8a 0x161e31e85068b0b) (w 0x15ba283c6370a0d 0x19042b5456f8c96 0x15962e085648ad7 0x15c22b6c5c10ad9))))) (q (q (q (q (w 0x190c30045718b82 0x171632185cc8b83 0x141a2c5c6430b15 0x191430145078c86) (w 0x153e322854e8b9b 0xb9a2bfc6450afd 0x18ec2c042e78c8a 0x171e31d85c68b03)) (q (w 0x12300c6230c3d 0x188c2c140058c46 0x17962f985e48b07 0x17222a9c5f30aa5) (w 0x16cc2d245c98be6 0x15562d985548b4b 0x2a096c12d0015 0x4cc005413f827e))) (q (q (w 0x4be097800a8267 0x2a09ec13d0015 0x1bec00545b38dd6 0x180e360800a8be7) (w 0x2a30fc7070015 0x1a8400546238e06 0x18e6385800a8c6f 0x2a31dc6ff0015)) (q (w 0x1c0a6400b8cb6 0x536376814c800f 0x4ae21a82df0255 0x10c231ec76d0df9) (w 0x110c00b4431887a 0x4ce1718132802f 0x17ca2d9c2d70b65 0x1db40a645f38ed6)))) (q (q (q (w 0x54619c8150829b 0x187a301c6cb0c05 0x1dd4311461f8ef2 0x18de35586368c47) (w 0x18ea31cc77d0c71 0x1994005463b8ee2 0x190607e89488017 0x25ba321c2f710ed)) (q (w 0x146c2a44645814a 0x196e2d8852c8c97 0xb02332c0071035 0x25b429746a184fe) (w 0x63a360c3d3080e 0x97423946eb805e 0x1bee2ad84a48ddb 0xd3437ec89101c9))) (q (q (w 0x1c0e24985488dff 0xd4c1a7802d0651 0x1c5c39088ee8e0f 0x12dc0d388ca8e17) (w 0x17ac1e3476b8962 0x15040d5848e8edb 0x21de14785568ee3 0x29429888570789)) (q (w 0x1b0a450c28907c6 0xaa416848e18fd2 0x240e1f1890691df 0x1c924a4c98908dd) (w 0xda4314496d8e06 0x1a0432e87db048e 0x18a60758713022e 0x137a4b5c96b0585)))))) (q (q (q (q (q (w 0x1554303496f885a 0x15f4071499b8256 0x27c48380ed0be2 0x5f4466499d87c6) (w 0x237c07284730136 0xd242ef85d90afa 0x10aa4cfc04d01ea 0x26862038385022e)) (q (w 0xd2438888070bbd 0x197402680f5133e 0x1a8c20389851342 0x1c9423c8681133a) (w 0x201e2a48723062e 0xb0a4c2c02b031d 0x201c36146fb8df6 0x12642a448078e16))) (q (q (w 0x201e4038719133b 0xc4c18b88f70e31 0x268e04d80d8933f 0x201a4d2c5550bcd) (w 0x1c2d348078e06 0x26a610284da934f 0x9cc13884890dd5 0xd224d5c4050a86)) (q (w 0x26b602686fd8dfa 0x4044d7c6c312d2 0x1c6432e82ad0d46 0x1c4c08689ae9363) (w 0x1c6418b86811362 0xce41b8865d0a86 0x10143918357070a 0x26be38588070e56)))) (q (q (q (w 0x26c602683690df9 0x27c4ce871912da 0x464361865d0d46 0x10ac075899f126a) (w 0x1f8407149b3880a 0x25a44dac2c10b6a 0x1cac202854304f2 0x25a6123870b100e)) (q (w 0xb042da86531291 0x252623b82790a6e 0x25ba4d5c20d1355 0x984237896f840a) (w 0xb042da85a90ca6 0x25244d5871104fe 0x11dc31486a3013e 0x152424c871912d2))) (q (q (w 0x91c21580eb133e 0x1ca439189b30e26 0x1c2c20289af0d02 0x1b0c39288070e56) (w 0xb042dc85108c53 0x12c4270827908ae 0x124c24289930a86 0x26cc38982470c52)) (q (w 0x26bc21580eb0d02 0x1c8c39087170e52 0x1c2c403872b080a 0x267c3914511876a) (w 0x18a638583370b73 0x197428680150d01 0x98c36081fb0306 0x15b42af8647096a))))) (q (q (q (q (w 0x11e42f8884d0e4a 0x1c7c31488a1078a 0x1c8c19686e10e2a 0xcf41e987290a8e) (w 0x1a8c14480a5066e 0x1cac2918711080e 0x56288870b0a36 0x2082314c337133d)) (q (w 0x12d436081c70a1a 0x213439285bf0c8e 0x22841e284790be2 0xcf41e987290c52) (w 0x101c35180a5066e 0x18a400a87128c53 0x1cac2a387230e16 0x144429187110a36))) (q (q (w 0x18a607a89b0802b 0xc5c34086c3015e 0xdc432e87250e32 0x1c8c38583850706) (w 0xe0e28885230e22 0xf8c49945b98b72 0x3ac08c86c30d46 0x1402480e48d83)) (q (w 0x26842f1865d0d86 0xf8c04286a30736 0xf141e3818307ba 0x1b8438a826304c2) (w 0x2bc361404981d6 0x16a4426804907bb 0x91c16085b50fc2 0x1a0436087130502)))) (q (q (q (w 0xe0c21580eb0b72 0x1c8c25d8729002a 0x1c4428d872b0e16 0x561da85110a46) (w 0x25aa024c45d1285 0x12c425b8477038e 0x11e4450438388ba 0x16e629083c88a23)) (q (w 0x150a360c8df08dd 0x38c36148078532 0x124c25849498136 0xf2419185a692d3) (w 0x1c6c1f8852112d7 0xb4200ac70b002a 0x26ae0e3870b84f2 0x17624d7c4950a91))) (q (q (w 0x141439446c18d82 0xf0a4dbc7271367 0x26e62978645098a 0x1c9a4ddc7e30581) (w 0x68c10049bd8a0a 0xb424dfc2d3059e 0x12824e0c1f1052a 0x1dc429e49c388f2)) (q (w 0x26c1e744f789ee 0x26e24e3c313138b 0x129a4dcc3e3014a 0xf0a4e4c2c50ab6) (w 0x13fa4e5c09f07c6 0x24c06e49cd8462 0x14f44e68542939f 0xf4c3b887e4939b)))))))) (q (q (q (q (q (q (q (w 0x1c5c39082fb09e6 0xe6c00889a48ee3 0xf141a481830106 0x11d41a387110782) (w 0x1c8c216820d062e 0x213432984d709b6 0x1dc420e85f51112 0x1c5c17d839d09e6)) (q (w 0x1c9c37087150e42 0xe6a0c1c72506ca 0x17442f382fd05ca 0x4400e80830aaa) (w 0x179e3ee83c1078a 0x71c1c389830585 0x1ffa3b8c4b30962 0xe1c2de865d1076))) (q (q (w 0x269a3b8c4b10ee2 0xd5c3b847ff8e42 0x1c4c3ff84610962 0x13d413c82ad0562) (w 0x124c24287e50a86 0x1dc61ed86a307a6 0xe6a3f2c10b122d 0xc5c1e048e591ca)) (q (w 0x269600882fc9307 0x269e1b283490fba 0x17424e8c83b0839 0x742e8c0110aaa) (w 0x1f741a489a70732 0x274e1b283c1078a 0x102e205840d05f5 0x26961a489a5068d)))) (q (q (q (w 0x60c4eac2f50779 0x60e394871d0a0a 0x1caa310c5570c41 0x4ac36041838306) (w 0x17242e78605134e 0x60c38c46c185ce 0xb020c1c71b0e06 0x146c4de49a78222)) (q (w 0x60e394872b0306 0x11324dec1110d01 0xb424ebc49308be 0xc2425949d983f6) (w 0x179c49e49db896a 0x22244268723062e 0x1c541b2841d0bea 0x12da2f3c9b30dc2))) (q (q (w 0x121439549dd83f6 0xe741d082fb0a56 0x277e23b87210e2e 0x7400880831335) (w 0xd241e283c108de 0x22244268653068e 0x266e18b841d0bea 0x10b449883dd0e21)) (q (w 0x277c323865308de 0xf141e0808311ca 0x11dc39387150e3e 0x1724274852a87bb) (w 0x11bc09586050306 0x17b442686150c8e 0x1ca438a871f07ba 0x11dc1df87230836))))) (q (q (q (q (w 0x117c325876a87bb 0xd7c1ac83dd05de 0x1c5423b899b06ae 0x1c8c18b84930dc2) (w 0x26cc39385e70e4a 0xb944d243dd868a 0x153c2f185cf0736 0x740088083000a)) (q (w 0xd1c1a483c50782 0x10742fa8889109a 0xe7420d83bc89d3 0xf141e0808311ca) (w 0x1c8c18b87150e3e 0x7ec4de87128107 0x16ac041454f896a 0x153c20f85f5109a))) (q (q (w 0xd7c1ac83670cba 0xc5c1ee84e906ae 0x179c39284930e46 0x20e4d986e10e2a) (w 0xf7628d84f309ad 0x20c1ec864b0e55 0x153e4d987270926 0x1c5438f86c10e45)) (q (w 0x1b0627a84d88bcf 0x179c472c3170e45 0xd140c1847705fe 0xf5c4d983bf0836) (w 0x1c9404183d907aa 0x222c4d245e78a9e 0x1c8c4de83170846 0x150c17f82ad0e26)))) (q (q (q (w 0x1c7c17f82e70b9e 0x1c941b2851b0e2a 0xefc20d81828b9f 0x153c2f385cf07b2) (w 0xf541ed872b0d46 0x20c1e983d707b2 0x20e1a289b30e4e 0xb4a0c1c2a5000d)) (q (w 0x169a1ebc11503f6 0x14841e483cd0062 0xf4c39485050e4e 0x183a2a7c0830e36) (w 0x148438145cf8aae 0x266e41a841e8bcf 0x20f420f49bd8a5e 0x179c39349df8582))) (q (q (w 0x142c29549e18a0a 0x21cc39184790942 0x10742fc85f71172 0x153c4f0872506ca) (w 0x2786041871b0e52 0x24dc4f1c2ef13a9 0xcc2e149e5868a 0x252c495809b0e22)) (q (w 0x1b0c2d380f901c6 0x27941ff86a30d02 0xd9420e85ff0afa 0x278439585e70e4a) (w 0x1c5c28287270a42 0x20c38d841b0e52 0x23344a640838a9e 0x170e14c82748a9f)))))) (q (q (q (q (q (w 0x140a3f2c27f0fc9 0x211c07148cd8462 0x279605a827493c3 0xf124f3c13b0855) (w 0xebc4f349e98dda 0x124c22f876a93d7 0xecc00a49ed85de 0x20c38e89b713df)) (q (w 0x27c6106823a8107 0x18d24f9c8910691 0xfe417d49f58aae 0x138428c43f987fa) (w 0x21cc160852f047a 0x10842ff85f70b7e 0xe0e22e838306ae 0x27de1a485d70949))) (q (q (w 0x14c24fcc2510599 0xfac1448421106a 0x27ee242853c906b 0x1224fec36512d9) (w 0x27fe39280498926 0x2806390835706ca 0xbfc41a83f90d45 0x164418c845b030a)) (q (w 0x160449f84710c1e 0x66427384bd0aae 0x1294295853102c6 0x1c8438b84790942) (w 0x17d432986e10e3e 0x17dc43985f91172 0xb1218cc3d30842 0x3e43404591847a)))) (q (q (q (w 0xedc1d882fa9407 0x281e231844c940b 0xb022c8c5bf0b21 0xa041614a098502) (w 0x283622e844c9417 0x10c40418a0f8926 0x94428c4a118e2e 0x1c5c4b58a049427)) (q (w 0x11324b5c0830e42 0x22e42508a1588ae 0x108c4b585f90a8e 0x1c941b284791406) (w 0x1c8c38b84311422 0x1b0c38e871b0e56 0x284628e87029407 0x285e27c824d0a31))) (q (q (w 0x1c6c501851d12d5 0x3e418c89fe92d7 0x20c2848a010d02 0x1c8447f872b0e46) (w 0x281218cc7270e2e 0x25ac18c89ff87f6 0x1c6c04187210e2e 0x150218cc6c30e3a)) (q (w 0xc624b5c4f9053a 0x140218cc083076a 0xac42a14a018462 0x12f4329893e9407) (w 0x11e4250897b0c4a 0x115c22e872506ca 0x1c8c18b87270106 0x1ffa4bdc31907b2))))) (q (q (q (q (w 0x61250cc2af0562 0x11320c2c6c3015e 0x85c0464a1b8926 0x27c06f8099012a) (w 0x159c2bd83030d86 0xe64002854b0a5e 0x4400e84bf072e 0xd1c1a489550782)) (q (w 0x15b4444884d10e6 0x10742ff85f50bee 0xf6437087150e3e 0x1c5c218844c800b) (w 0x2361b287250926 0x245a002c0050e4d 0x239400240958502 0xcb4340897b011a))) (q (q (w 0x20c38b8721140a 0x164c0c240058632 0xe64263855308ea 0xf141e08011003a) (w 0x22244268653068e 0x25c420e847b0bea 0xd943708715127a 0x197407580728023)) (q (w 0xd244088423008e 0x1154444883b02da 0x151c25086250c5a 0x150423b83410672) (w 0xf6c3518a190a8a 0x1c8c218801107a6 0x1174232872506ca 0x1cac18c84570a26)))) (q (q (q (w 0x1c84502871d000a 0x1c9c34083b70e2e 0xc044e940738106 0x17d4444884d068e) (w 0x1b8438a841d0022 0x2360aa84508023 0x2343ff40999432 0x151c04c85430912)) (q (w 0xf4c1ed86a3089a 0x285c38b8721140a 0x4450d87248133 0x124c44140118132) (w 0x441ab83650e4a 0xc6403987230862 0x281438e80050e56 0x1c5c39080830e4e))) (q (q (w 0x4642783c4800b 0xed418c88e50009 0x11744b240058106 0x1ce370871509d2) (w 0xd9404cc47912e1 0x1425d807281bf 0x20c39183d9062e 0x17fc2c88518830b)) (q (w 0x4443ff841f09e2 0x1c4c0e381f303f2 0x197424989dd096e 0xd5c1b283670e4a) (w 0x12ec370871509d2 0x1a04181c083000a 0x6141ec8723062e 0xc661408382830b))))))) (q (q (q (q (q (q (w 0x1caa1c1c30713d9 0x1a8a0c2c71d030a 0xf4c1ed85411432 0x108a039c07308ca) (w 0x1c4c08882c1107a 0x1c9413c82ad06ca 0xf6c3b885410d46 0x1464181823d07a6)) (q (w 0x1c5c502868100e6 0x1c8c18b84bb0e42 0x1428d808309de 0x1082039c71d030a) (w 0xb9422d41858bf6 0x15fc318860b09da 0x87c172c1990b06 0x1294295853102c6))) (q (q (w 0x17e42fb88b910e6 0xd9423c80df083a 0xcd41e440df8976 0x37c4b64303867a) (w 0x1c8c28486e10e3e 0x37e00285210106 0x1cac1ccc3fb12fd 0x1c5c502830301be)) (q (w 0x1429080830e42 0x37e039871b0e3a 0xf3423dc09b12bd 0x1a0436180f913fa) (w 0x1c6c38e80050a42 0x1ce06f83d300e6 0x37e29083031409 0x270a25fc20d04e5)))) (q (q (q (w 0x37c1cc44c786ca 0x121c29f40df940a 0x13a614a82cc8733 0x522a5c5c10aa1) (w 0x20c00280730776 0x1ce14489b8800b 0x2674041c81f0b4d 0x1c921ddc0050e32)) (q (w 0xeec1ab83730132 0x1c643908717140a 0x1c8c22b872b000a 0x126422640998e3a) (w 0x159e07c86c28777 0x10c400283bb0e31 0x14f204cc0990e2e 0x23dc0418333066a))) (q (q (w 0x984265895a8107 0x157c3518711014a 0x9e450c810f0a3e 0x151432e853d0bfe) (w 0x23fc1ba8339083a 0x1c64232808306ae 0x1c9c04c871d000a 0x1a0438b8721140a)) (q (w 0x10c41dd456d8a26 0x1c642b685918e2e 0x21b447b456d800a 0x16441fd831f0a26) (w 0x14743908717140a 0x1438c856d0e36 0x174c18e40998132 0x270c392431d8af6))))) (q (q (q (q (w 0xbea2b6c45708ba 0x17ec25244f789ee 0x17061fc83ce8b27 0x26da2e9c0e70d85) (w 0xac1a840998132 0x23dc19285a68c63 0x1dc617884108cbb 0x75e0eb81d90aad)) (q (w 0x10ba0ecc09b01c9 0x15b450942118422 0x128a2b6c99f06ae 0x14641668457038e) (w 0x1c4c2b689e88fff 0x1484388871b0502 0x24fa2b6c4790a46 0x58c172481f9312))) (q (q (w 0x58e10f84a1094a 0xd5c47b8313103d 0x12ec370871f02c6 0x17e445c85f50ca6) (w 0x21cc29584e10a62 0x1ca42b684790bee 0x22e42fa8653109a 0x14ac27085310bf2)) (q (w 0x1c8c23c85f710e6 0x87e08a82ce82c7 0x1cac00281630e31 0xb9612882ce82c7) (w 0x15b62e4863309d9 0x107c319c5670d01 0x26438e81630dc3 0x146c4ce41638e4a)))) (q (q (q (w 0x2640b180050e32 0x1c7e19988fc82c7 0x27a44b88357133d 0x21cc29585310a16) (w 0x17d42fb884d0ca6 0x1c8c39286e108f2 0x148c29087110e36 0x2640b1872b0a92)) (q (w 0x1438c84990e3a 0x1b0c2b3892a82c7 0x1c642d38681064a 0x192c0b146e1800a) (w 0x1438c84990132 0x207e2be87e882c7 0x12c2436c9f509d9 0x125422e88f7066a))) (q (q (w 0xdcc46d488386e6 0x23961bc834e91b7 0x174a3f6c7ed0bfd 0x15f424a8353008e) (w 0x1a042b3841f0bfe 0x1438c81630e3a 0x1c44470871a8ba7 0x1c6a47ec5230a42)) (q (w 0x83438888e10dc2 0x15f42b388fd09b6 0xbec2ff8681074e 0xd5c1b98379083a) (w 0x1c7439087170ba6 0x1438c81630132 0x58e230893a8133 0xd5c25085fb0845)))))) (q (q (q (q (q (w 0xdce1dd84570cba 0x1ca41bcc45d0775 0xc6c23745678a0a 0x142b387188637) (w 0x10c423c83728acf 0x1438c87170e46 0x1c7404c83d90e36 0x159a1b9c72b0e4a)) (q (w 0x1c9c38b83730862 0xf4c44c85a686e7 0xdcc29080050e32 0x26439583d90e36) (w 0xce404143738e3a 0x144c2328a190a8a 0x14143948591140a 0x1c6439387210e2e))) (q (q (w 0x1a8c1b983d3000a 0x1c7404c871b07b6 0x113418688008107 0xbd424289cc8acf) (w 0x14744a483cc8b23 0x1c7432e8357128a 0xdcc041809907a6 0x281a041c0050e32)) (q (w 0x192c04140998932 0x94c28c408386e6 0xbd4247437388ca 0x1c6424c80828ba7) (w 0xd5c4af4005800a 0x19762fd84a68107 0x12351c36f082a 0x1c9a002c71d0c66)))) (q (q (q (w 0xed44d9463393de 0x160028633000a 0x8ea319c85104c5 0xbbc38346e1840a) (w 0x1c5e2428a048e23 0x1c4238cc3b310b5 0x144c2584711892a 0x14fa38ec4850a7a)) (q (w 0x71c1664721834e 0x14061d385008e47 0x164c20a47258a32 0x8c428c459386de) (w 0x238632e842290a3 0x25247ec17d08e1 0xbc097409587b2 0xf6441f8a0a9257))) (q (q (w 0x24ee1448530907f 0x15524a4c5950369 0xb02053c0a70156 0x14ba055c2410516) (w 0x86e14582c10436 0x155614088271415 0x2a605480ad0aa5 0x2b6203840305f5)) (q (w 0x1f924b2c5230e05 0x73409c47e587b6 0x10b450a496d8392 0x25ee0f681c092e3) (w 0x4605780110839 0x15860e185610389 0xf02194c3310651 0xdfc215484f909e))))) (q (q (q (q (w 0x267e0f788ee9313 0x254a4d9c2a5059d 0x5e603d81790622 0x22fa188c1a30969) (w 0x27c07249b7814a 0x274e084869e9373 0x23b2401c51d1005 0x16c614488bf0b62)) (q (w 0x277628e83f70799 0xd5447f80290795 0x17f24f4c325069e 0x60440445fd8a4a) (w 0x209c161480991e6 0xca6194835293df 0xc9e1e8892d064d 0x1ea246ac8d504c5))) (q (q (w 0x41c16149f58302 0xe0433549fd84fe 0x284e0e981d10f56 0x114a309c61308e5) (w 0x6144794a15861a 0x14fc19e8410830b 0x75432f4a198a82 0x28761d887de9437)) (q (w 0x6ca50fc8b50f7d 0x10fc1dd4a218b3a 0x16540d94a23887a 0x289618984748b2b) (w 0x1b82500c5391401 0x157c0d9825f029e 0x11742274a278b3a 0x285624c8a149453)))) (q (q (q (w 0x322515c4890a85 0x21c2044c0a30112 0x15432c40a383a6 0x12c3334871809e) (w 0x129a516c8710d9a 0x3f43304a2f86d2 0x1ab2518c74d0d8e 0x28ce39986cd013a)) (q (w 0x1cf436c809d0d6d 0x28de1f5841e946b 0xd2251cc1710a31 0x74c3a44a3b86ca) (w 0x12842518365147b 0x1d2402a86c68943 0x19cc0f48756947f 0x201e28f88069483))) (q (q (w 0x290e3dd80070c3d 0x29160f181dd0cc9 0x291e0df819f0321 0x292639c80070dc9) (w 0x180a288c3170a21 0xd22525c6d5000e 0xda418b88f30bae 0x1d4400386e88baf)) (q (w 0x293e24b81be949b 0x12cc25b83391195 0xd9c18b898c94a3 0x2956115827094a7) (w 0x295e0b8816b037d 0x2952313c62709fd 0x5ac0de42238446 0x189c27e41bd82e2))))))))) (q (q (q (q (q (q (q (q (w 0xd9c1b7878c89fb 0xf641ed86bc8c4f 0x2966444834894ab 0x181e2ab86070255) (w 0xd221a3c317068d 0xcec06e4a5b862e 0x1e8a52ec4070856 0x297e52a86af07d6)) (q (w 0x105a530c4ef0a7d 0xa4c1674a63874a 0x299e19e848e94cb 0x105a534c4e109b5) (w 0x22ea535c2ef05e2 0x95c16948bb94be 0x29b623c86d694bf 0x14fc533ca670a81))) (q (q (w 0x29c6218844e94df 0xe2c17d4a738a46 0x784525438b870a 0xfdc2084a7583ce) (w 0xeac205833710b6 0x29e617a839294ef 0x108253dc0590c05 0xac0c84a7d86ca)) (q (w 0x7e45254a7f8386 0xa641664a8183e6 0xba409d89ec9507 0x5a452549ed85e2) (w 0x2a1625884b7090e 0x5ae0b5816905a9 0x292c24381f113b5 0x1a7c363883902d6)))) (q (q (q (w 0x14a407581090226 0x85c2e285508213 0xb0c0b2800d05fa 0x16d4033834b058a) (w 0x166c3f985630bba 0x236c3668a2d036e 0xbfc22f8a8506ae 0x1afc36a86cb05e2)) (q (w 0x124c32c814f0da6 0x121c24985aa801b 0x1b0c00686c680cf 0x4240e381e103e2) (w 0x1964249845313b6 0x51c0338309071a 0x150a006c4870326 0x10ba084c53f14ee))) (q (q (w 0x58410c807f0996 0x256c16080c904c2 0x17fc2df85710abe 0xf6c05284211082) (w 0x1b1c368810b0da6 0xf2419882fa82cb 0x124c259416b89e6 0x141436e821988ba)) (q (w 0x5960b286ce85ab 0x14e4279816b0276 0x1b54084827906ae 0xfdc0b2416b8d96) (w 0x1b6c0b5853d1326 0xaac362869f05aa 0x9e415082b10346 0x1b5436583570212))))) (q (q (q (q (w 0x12d2084c4870326 0x42424381a30926 0x1b345168a5282cb 0x1b1c47b81070dae) (w 0x7840f886590d86 0x124c19984b51502 0xbec36886cf0d3e 0xeac42d83f70816)) (q (w 0x59429f854307a6 0x51c36a86cb0212 0x4ec3684109890e 0x4241788067001a) (w 0x2f2006c6d50d96 0x1c5c25c40678062 0x23fc23481710213 0x25a20b2c6cb0daa))) (q (q (w 0x23fc0b285190a6a 0x59623486d50d96 0x1b5436587170a79 0x1b54365871682d7) (w 0xb560fb8a828327 0x146217ec51f0e05 0x14d627c834b8456 0x64c25885470a7d)) (q (w 0x1b5447f84f90a6a 0x59452541938d96 0x28e20b2c45d0326 0x151c25884b70a66) (w 0x4220b5c16b0327 0x97a084c6d50d96 0x6d42cb88530dc2 0x5a42a18a2d04f2)))) (q (q (q (w 0x4240e384a91502 0x125c24a86c30302 0x14540c986c50dae 0x1c74502410982d6) (w 0x1b5436581930212 0x12b44bf8a708213 0x42608486cb02d2 0x1b2c08487170965)) (q (w 0xbf452584930daa 0x1512084c16508ba 0x1c5c0b5c4f90696 0x1b2c22e81650212) (w 0xc5c1e241098daa 0x64e1c682fa82cb 0xd2e05c85250799 0x11aa157c2af0a81))) (q (q (w 0x12a628b8177061a 0x168c0928137040d 0x3c04085530b1e 0x6cc0da825f04c6) (w 0xafc2da87f30b52 0x7413141378302 0x763f985a9036a 0x60415f81370b6a)) (q (w 0x760c0801c826f 0x1b3a256c18108e1 0x1194227451587b2 0x14ce01880c28a2f) (w 0x8ea29ac25109d1 0xc24235453d84a2 0x158e12782d28aa7 0x8ea2b8c3170f95)))))) (q (q (q (q (q (w 0x126c45145a38452 0x77415582cc8b57 0x177601581be8b8b 0x1512361c20f0475) (w 0x100617a8401091e 0x1b8615482a51495 0x292a2eec5dd0385 0x28b238bc1f703e2)) (q (w 0x8ea38ec37d071e 0x20fa41cc6c304d6 0x146c53048418216 0x9d40c5881a9147) (w 0xc092496984e6 0x1824305858b05ce 0xe21b815f08b6 0x1b42173c297059d))) (q (q (w 0x182640c86590226 0x8ca305c3f11209 0x14bc043820509c2 0x214c43980c904c2) (w 0x108a043c2890ade 0xacc2a1481986ca 0x10c24c9c3410086 0x69c0a8443185c6)) (q (w 0x28061d58a0082a3 0x25aa248c4410921 0x124c4cb496b8a3e 0x18263048a30932f) (w 0x58a38fc2e10e3d 0x148426f41638926 0x28e62a38a729463 0x1c42529c49908a9)))) (q (q (q (w 0xbd43214711860e 0x24de43489368c87 0x15b24c5c8ad1315 0xb6c18e456d8876) (w 0x27a600489e8863b 0x2392022c0451325 0x53433248e5892a 0x170e28f85c28ccb)) (q (w 0x112383c4990e0d 0x6842474045867e 0x298641d841e9327 0xa9c1664a7187d6) (w 0xd9c33b4a738496 0x6840c84a778f26 0xb32542c1bf0bba 0x11042594a878496))) (q (q (w 0x53409644b3887e 0x46c32c4a89800e 0xd941b48a8b8da2 0x2a3e2908548951b) (w 0x11322e7c5cf08b5 0x112c26c4a918862 0x2a4e22e851889b3 0x2a5633583690f09)) (q (w 0x18e254bc05b0c05 0x164a54cc7bf000e 0xc5c23a4a9b88f2 0x1b0628d86c0953b) (w 0x2a7e25883410ed5 0x2a860e185dd00bd 0x3844f9c31713e5 0xe041be811e81c3))))) (q (q (q (q (w 0x2a960f885349547 0x51c45986eb04e5 0x148c13848b38526 0x2aa60aa89f0954f) (w 0xe6624384fd0731 0x4ca555c4071209 0x1992556c43d000e 0x7742744aaf8412)) (q (w 0x1aec1f187a09563 0x95c0f182cc9567 0x23b430888f2956b 0x25ee24b897a8c23) (w 0x9dc13a829f155d 0x7bc0fa8aae956f 0x2a9e1068aa69573 0x292a55dc1d70b95))) (q (q (w 0x147c29f4abd90fa 0x14fa27ec4fd0a7f 0x13fa533c51f14ce 0x299c28f84fd0ba6) (w 0xc0e181848e89ff 0x123e27f81a709f9 0x8ea2e9c1d50cb1 0x5545254a6782ae)) (q (w 0x14ba55fc2950526 0x2afc11d4a6994d2 0xa541498a4b049e 0x2b062348724957f) (w 0x1b74561c4650e49 0x292c36d824f0a0a 0xa6410682950526 0x95c5614abf957e)))) (q (q (q (w 0x28362a38a0c958b 0x2b1e1118a571559 0x2b2612682531559 0x2b2e0d0849b031d) (w 0x2b3628f829d04e5 0x2b3e017803311e1 0x19fa46ac8d50369 0x1502568c693000e)) (q (w 0x1c31d4ad38a3a 0x2ab426f4ad58f66 0x1c3714ad7849e 0x2743574ad98f12) (w 0x2b76072881315b7 0x184c40a455d8aba 0x147c13846138302 0x2b86096823a95bf))) (q (q (w 0x199400381f1029a 0x25cc549844309f2 0x2b824b9c2cd03e2 0x142450f80070cca) (w 0xa9c1558ae3829a 0x27435a4ae592e6 0x214c12f82610302 0x58a573cadd0aea)) (q (w 0x25cc23485190a6e 0x13bc28c416395ca 0x16b60c085ac92e7 0x2b963c283170f29) (w 0x58a56dc0af15b5 0xc5c4994ae984a2 0x2bb614c8ade95d7 0x1e3a577c4970009))))))) (q (q (q (q (q (q (w 0x14145214af1809e 0x1be41ed86f49487 0x1be2579c0070c6e 0x141434c4af5800e) (w 0x2be628287ae95ef 0x2bc34f4afb8f5a 0x14143d04afd814a 0x1a92580c79f15ff)) (q (w 0x3e43354b03813e 0x203c4094b0581ea 0x1c0054b07836a 0x2bd63d38af48017) (w 0xb3a584c5050f59 0x21141a44b0b854e 0x14143a04845836a 0x1132587c73f161b))) (q (q (w 0x2c4628d84310a8e 0x1f22589c04b160d 0x2c4a58ac7c70a0a 0x19cc36d818101fa) (w 0x124c2274b178f8e 0x23c4186871e9633 0x1fe238fc521079a 0x8ba58dca7d00aa)) (q (w 0x74c1614b1d874e 0x2c860af845a963f 0x22c2591c0550f09 0x12c4554b2580aa) (w 0x169431a4b2783a2 0x13b610a820709da 0x169647587db0ea9 0x12b231ac17103fd)))) (q (q (q (w 0xbb44c547db88f2 0x62455348eb85c6 0x83426d4b29852a 0x2cb60f782d09657) (w 0xf12484c1471211 0x1f842b446338c66 0x6b40d380768ad3 0x2cc602580e4965f)) (q (w 0x6045894b33815e 0x2cde1f285c8966b 0x21da59cc247134d 0xf942e548778516) (w 0xfa459b4b3b87d2 0x138c2758606966f 0x6d4007812489c7 0xdb4211400f8366))) (q (q (w 0xf941b288e689d7 0x23cc27583d907d2 0x21cc45c883b11da 0xb0c2db85bb0b7a) (w 0x15442c5800e8c0f 0x2cf6286852c91cf 0x277a59fc3d90841 0x11d2286c9bd0a1a)) (q (w 0x16a43298263138e 0x1641928350937b 0x271e1fa83ce86a3 0xb0a28bc1530a2d) (w 0x2942467c531119e 0x261a4efc2190342 0x28ba5a0c2c10bd2 0x11b41e24b4383b6))))) (q (q (q (q (w 0x5f4490446d8a62 0x29a64398a689243 0x15225a2c0470385 0x21540744b47892e) (w 0x2cfa5a5c2631693 0x71c1614b3f86de 0x98453085ae969b 0x2986144809d07d6)) (q (w 0x2d3e05783d913c1 0x241a55dc36b1575 0x276c1fb4b518bd6 0x2d561d480dc96a7) (w 0x2d5e28d84ef0a81 0x2d6621581510a89 0x16b25adc57d1331 0x11dc2564b5d862e))) (q (q (w 0x22dc19e82fa96bf 0xf6429748b7896a 0x2d8e0e381b696c3 0x116a5b2c3f70a81) (w 0x66c25284a3060a 0x46c4c4419b8332 0x22de1d288b688b7 0x11424c4c0551695)) (q (w 0x203c0da4b678862 0x2dae18b898696d3 0x11e400e860708e5 0xb0c2da86530302) (w 0x64a00ec28103a6 0x60412f4193870e 0x97c0408210870f 0x177440d408184c6)))) (q (q (q (w 0x120a108c1570476 0xe3425b44838c42 0x143c251438d88be 0x894115823a8c0f) (w 0x2db628584a28c43 0x23725b7c0551025 0x15458348dd862e 0x23560c088d496e3)) (q (w 0x2dce1ec89231665 0x2dd62ff857d1295 0x27925bbc7f90845 0x2d455b49e58316) (w 0x9dc0cf82b896f3 0x203c0dc4b7b84e6 0x29a42ba4b7d81ce 0x2e0602588b096ff))) (q (q (w 0x1f425c1c7e301c9 0x9406d4b8586de 0x2e2614886ac970f 0x2e2e0d581a30431) (w 0x189c33383650ce1 0x1fde04d87f68c4f 0x114a492c09f1249 0x1440544b8d88ca)) (q (w 0xf641b38782971f 0x39a5c8c41f0846 0x1c0974b9380aa 0x110429f4b95829a) (w 0xa7457a453f8886 0xa3409c4b978542 0x202c16182450482 0xf6c492424183a6)))))) (q (q (q (q (q (w 0x53c51085fe851b 0x74402788d2924b 0x25d60e989749443 0x2e664ba85fb14f9) (w 0x29f25cdc1d3147d 0x255232ec3650cba 0xf643344955862e 0x74c32e4b9d8cee)) (q (w 0x145628a86de973f 0x2e8635b809f0f39 0x29f45d1c83d1015 0x9d42be81d8974b) (w 0x2e9e5a889b883b3 0x26e25d4c3d30841 0x14143ea4bab8afa 0x2ebe282879e975b))) (q (q (w 0x1ab25d8c5050db5 0x1b0a5d9c783014a 0xb8c2264bb582aa 0x2ee645c84a2976f) (w 0x2b360038aaf1599 0x1ae25ddc0bb0dc5 0x74459a4bbd87d6 0x2f0605b86e2977f)) (q (w 0x1f22570c81b15c1 0x14143c748d991b2 0x42c08986569787 0x1e2c23c878c978b) (w 0x2f260038636978f 0x188a5e5c3ff0a85 0x42c3564bcd800e 0x1bcc3b087fc979f)))) (q (q (q (w 0xf643cd47fd8f2e 0x13c45494bd18f96 0x2f56269851897a7 0x26025ebc0f30d4d) (w 0x12144cb49818302 0x2f6e1ed890697b3 0xe625eec19d1729 0x1543c543998556)) (q (w 0x2f8604e80e497bf 0x2eac2f84be381e6 0x2f965ed80f31757 0x2f9e18b809f1361) (w 0x1cec36b8b330cdd 0x1b34599866697d3 0x1ad402a8be297d7 0x2f8e39d878b0dae))) (q (q (w 0x1abc02a80f315b9 0x2fb639a87830d9e 0x2fbe07980fd0cad 0x2fc615582a71531) (w 0x2fce0a382a714dd 0x22fa2e9c5d30db1 0x1aec36e8bf5813a 0x2fb25fbc7410fae)) (q (w 0x6043e24bf99372 0x13c4044bfb8e7a 0x2ff63c2866b152a 0x97a5d5cbab1205) (w 0x8025ffc0e710aa 0x1962600c143028e 0x1cfa4e9cbef13a6 0x2c9258bc505162e))))) (q (q (q (q (w 0x1e2c36b86b501e6 0x1ccc02a86c497df 0x1b7c40486d89807 0x286c39e4c058d8a) (w 0x301e1f58b1a9437 0x30263c681d50ccd 0x1ac25fccbf90d49 0x27432b4c0b81de)) (q (w 0x303651a81d50cbe 0x23b25f4cbe90f35 0xa545964c0f8c8e 0x2dce07e8b729823) (w 0x13b2609c1f10599 0x1cc297807d0746 0x21cc06486451396 0x15d42b78853111a))) (q (q (w 0xa2402580ef1372 0x1a5c088875480e7 0x3fc07c868480fb 0x3fc088867a8747) (w 0x7d41258a988c8b 0x272e16882cf03de 0x1aea60ac0070de9 0x19e260bc7a1051a)) (q (w 0x1a7a60cc0f901e6 0x306e60c867b020a 0xb3c16681fb023d 0x2f363db8bcc983b) (w 0x1541b2809d128d 0x19e434b868b0d06 0x30563cc8c14983f 0x14fc5578b9515d9)))) (q (q (q (w 0x2e336800a9843 0x15f457e816517c5 0x19b62fa884d0bfe 0x2f8e3628c0317f1) (w 0xefc2ff866d0afa 0x2fe61f586ba8cdb 0x308e35683eb0f25 0x108c20f83d914ed)) (q (w 0x1f441f586b6984b 0x2dbc5ba86ac984f 0x292a5bac5ff0afa 0x2dd436f869f010e) (w 0xefc52a8be315fa 0x29562ff857d0bee 0x2dd60f781fb1799 0x1e425fccbf90fad))) (q (q (w 0x2ec436e4bc39786 0x2a8e55184b49853 0x297e0fa811514bd 0x7d4615c11505a5) (w 0x5cc4f88724985b 0x30be127814302d2 0x1af43c980551371 0x3f4087867a9863)) (q (w 0x196407c86549867 0x93c4214c359866 0x30de0ea81b69087 0x1ab261ccbc70f25) (w 0x1ada61dc68b020a 0x1b0a61ec697020a 0x2f1c2984c3f8c42 0x15d40714c418f26)))))))) (q (q (q (q (q (q (q (w 0x1d4a043c09d010e 0x17ac0b24c43862e 0x24a622c0e50bd7 0x34e06980d9075a) (w 0xf641d6c9230fd1 0x7bc0f88626988f 0x312e50f86649893 0x313608a81ef0595)) (q (w 0x23ba627c499151d 0xa9460a48ef822a 0x311c3c14c518552 0x189c5bb4c478e66) (w 0x75454d4b77945a 0xf645ce8bd10f3a 0xab410f4a9b8a52 0x69c5e5811e843f))) (q (q (w 0x2f2e16782cd03de 0x2e521ccc1470731 0xe645578adf1166 0xa6429f851f15d2) (w 0xffc18185428733 0xb3c16681f5023e 0x112c26f43038282 0x2f5262ac53d18a7)) (q (w 0x8e42284bd5888a 0x2f565ea84d70a26 0x8ea62ac52118aa 0x24a41e84c5798a6) (w 0x4541d2841898b3 0xc8c49b841b16ee 0x199440d891318b2 0x31544758c570416)))) (q (q (q (w 0x10662908a8f115a 0x39c07180551465 0x3e42f3841898b7 0x148458e84da98bb) (w 0xbd41d58936963b 0x8d426d4c5f845e 0x31741288c5f18c3 0x30b45194c5d8a42)) (q (w 0x39c0718055145a 0xf4c20f85ff0afa 0x23ac40d8031079a 0x2a3c62b8c5518b2) (w 0x3e462e824f0a42 0x31760ea880898ab 0x159a62fc04b06de 0x47a631c9e90266))) (q (q (w 0xadc16782cd03ea 0x3152632c1410286 0x1fa45f64c55989e 0x2f8e2ff857d17c6) (w 0x1c3c52483d91265 0x2f8c20f4c67982a 0xb2406e4be39176 0x31a6154803d035e)) (q (w 0x315a5f1c41b17c5 0x2f562a4825117aa 0x2b6456a831718cd 0xc4c4994c67982a) (w 0x29dc5c886689267 0x248a53bc423184a 0x2dda5c8c41b1176 0x19945f18913022a))))) (q (q (q (q (w 0x315407c8c570416 0x244e2a48493115a 0x2b5e125866515ad 0x8d426d83a70a05) (w 0xe9e5ea89130496 0x244e51687f914ed 0x319a53bcc470f25 0x71c16582a9054a)) (q (w 0x244c08a8a77164a 0x3132165c23b029e 0x111c26e4bd58552 0xaa439144478a32) (w 0x26fc516811f1162 0x144c22647238362 0x14f422384cf184b 0x8e422a44478a8e))) (q (q (w 0x151c2238c4789aa 0x3e41658be2888f 0xe9c2a38c55188e 0x39c4778b908597) (w 0x29dc63381ef00aa 0xb2c12580f91226 0x30b45f142cb98aa 0x31921d3c24f1226)) (q (w 0xb2a477c1f51856 0xb2e62a80f9074e 0x107c5ce8a9b1709 0x2bc3d143a78846) (w 0x111c4ce4a778e86 0x2e164ce82ca9537 0x133c46d808f0465 0xb3425783bb05c6)))) (q (q (q (w 0x2ab41dd408f854a 0x2922267c1f1095e 0xaa4628870f169e 0xd5c04784cf059a) (w 0x19a4499865e899f 0x39c023804b06aa 0x3e420d88bb1722 0x133c45e87f09267)) (q (w 0x6c444d8a231266 0xb2c62a80f90836 0x294a267cb850a8e 0x133c3f8c23909aa) (w 0x133e1658a9b170a 0x23dc19ac3350969 0xe040fd8be38e0e 0x311e1528a88985b))) (q (q (w 0x31365ea8115059e 0x1cec3cd8b4f0f95 0x11d40c08742969f 0x20042168b4f127e) (w 0xc4c1ab837b0ca6 0x107c1aa83530bea 0x39c07180471742 0x30b462688bb1722)) (q (w 0x3e420d823b1446 0x2e142a384cf0fe2 0xdee62a82cb1536 0x36a267c5531135) (w 0xf44af87f18136 0xea41d283570552 0x30b41de889b1266 0x4cc55684a9142a)))))) (q (q (q (q (q (w 0x6c424c8a5308a6 0x94412580f90836 0x3154165837b046e 0xaa401e80da86f7) (w 0x24ce08a899e9003 0x2006634802f1001 0x25da4cfc0470ff1 0x11845284a1582aa)) (q (w 0x5040fb84951537 0x19a4057865e969f 0x15f407380e30096 0x3e45a783a70bfe) (w 0x93c47782cb18aa 0x4ca165c41b06f6 0x22cc26f8aad1652 0x28541bdc20d0a46))) (q (q (w 0xb2e0d882cb041a 0x80408f82a5150d 0x28121d3c147137e 0xde61bc888305c6) (w 0x1e4c61180870d59 0x27e40e38b250e66 0x14641d38231189a 0x267438184490e4a)) (q (w 0x6c445a841b0a92 0x21e29e814f04a2 0x18ec0c0805516f9 0x1a5a7c6e50dc6) (w 0x1c8e0d883a70e46 0x308c51985b10d59 0x2e1639987930f1a 0x1ad25c8cbef164a)))) (q (q (q (w 0x1f2c3c587c5180e 0xf2c1ab847a9743 0x267c20f447b8686 0xec23d83d3123e) (w 0x51c2468a050646 0x131c3a1447b8012 0x16640dc8bfb0302 0x15407385791172)) (q (w 0x11ec3928457170a 0x31345c881c71742 0x645068b4f0e46 0x94445a841b140e) (w 0x149c2a38431029e 0x4b223dc53d010e 0x226c1ca82eb13d2 0xfac04e85b08e47))) (q (q (w 0x188c31d8637123f 0x23d24cfc6e510b2 0x31344cf832500b2 0x11ec04c8a0d0e46) (w 0x10c404385470a4e 0x3e420d81b10a7a 0x21e12888b50596 0x11ee49683231251)) (q (w 0x17fc52a857d17d9 0x281423d88bb083e 0xe9c08a899f0012 0x11545498a530a8e) (w 0x94445a841b0362 0x8a421882e5028e 0x21c11c820f044a 0x39a043c2cb01f2))))) (q (q (q (q (w 0x290c54c42259246 0x60a494c9330e47 0xb34169811f0552 0x28b445881c70966) (w 0x24b65fb87c88307 0x141420f8bbd0fa9 0x1f8442985f5125a 0x60c1eb8c5b0aea)) (q (w 0xb2c07c841b169e 0x2a8c1548c468307 0x12bc25582cd05a6 0x6c41dd8a231136) (w 0x267e24982cb0862 0x6ac465831f069d 0xe040fd84b5059a 0x124c2938183133e))) (q (q (w 0x53c04382cb0e06 0xc7e07c8b768307 0x141461183650f99 0x17d4496841f0846) (w 0x316c2ba87e110a6 0x287c28287ba9197 0x281c62688ca940f 0xb2c04380f9063e)) (q (w 0x6c426783ba863f 0x288c2b344cf8932 0xc7c551c49914ab 0x10c4043823b0306) (w 0x124c22a41838596 0x8dc1658431063f 0x10c45294b4f8306 0x2e462828674970b)))) (q (q (q (w 0x133c5bb4ba18ce6 0x232a267c43101f2 0x133c52980f91252 0x60c1258237169e) (w 0x60e04382cb0862 0xb2c2188239063d 0x133e05b83ca863f 0x45452980f91195)) (q (w 0xb3c218831f074e 0x8d411c820f0c42 0x106c0d880870306 0xd9c33940878596) (w 0x298435d41838f1e 0x1f32107c7410fae 0xd94611431f8a0a 0x2fe2465c41f0846))) (q (q (w 0x298620f88cb063e 0x2d3e3a181810f95 0xb2c5dac1431769 0x2ed2043c087049e) (w 0x15f40734bbd849e 0x89602a822497db 0x1e843eb879107b2 0xb341498a4297df)) (q (w 0x11525fbc1fb09d2 0x244c5fb8c07846e 0x10c45068bef0926 0x21c38185250596) (w 0x8dc4cf491381f2 0x30b24cfc2cb170a 0x267c2928bf78926 0x244e04387031226))))))) (q (q (q (q (q (q (w 0x14d2459c2091165 0x1c924cfcaaf1572 0x9442a488b30892 0x1ab404f87828893) (w 0x15f407380e300aa 0x149445d841f0bfe 0x267c29e8c4d0892 0x22d420d81b116ee)) (q (w 0xcec3f8444984a2 0xa5c4af8093066e 0x47c1ab88bd072a 0x106c4df83a71136) (w 0xdd41708a048fe3 0x39c023835306aa 0x22ec20f85ff0afa 0x149452987f1189a))) (q (q (w 0x112404c8499133a 0x6c412888b50862 0x2ae427444498836 0x21f454447f1955e) (w 0x22cc45ec7f10476 0x1e3c58d87cc933f 0x14945f788bb0a0a 0x1fc411d8c4d133e)) (q (w 0x1fc620d81b1140e 0x151c13987f714c1 0x1c8c22a82951266 0x1fc41258237046a) (w 0x244c07c844916ee 0x1fc616580870862 0x11323fbc4a908a1 0xc7c3e7499f887e)))) (q (q (q (w 0x12642188a54863f 0xb2c07c84490fe2 0x1c0a3f8c913010e 0xb340a181551072) (w 0x2b02489c24f03ee 0xc7a503c24f0286 0x1f3a530cbc306ca 0x15f45c94ac18a0a)) (q (w 0x232c2ff8bc317df 0x7d41668297063e 0x2b142188a5316ee 0x244c127814302aa) (w 0x3e416580870fe2 0x17d41b38a58810f 0x1fc61558c128597 0x19d2465c4930c95))) (q (q (w 0xb3410f81c71626 0x1d0446c87a1182e 0x2c0252cc1b117e2 0xb3410f81c7162e) (w 0x1474574841b183a 0xa9c5448838958b 0x2ba43f88a59158a 0x2c4421f851d1226)) (q (w 0x124c2188c070e06 0x1fc607c80871196 0xb561cc824f05a9 0x21c0d888cb0fe2) (w 0x25cc22284d68733 0x206a222c51b09de 0x315c62c83cd0062 0xa3435647f190d2))))) (q (q (q (q (w 0x20e640683650f06 0x107c21183d30fe2 0x87c62d87e10bea 0x192c28d899d16ee) (w 0x134418380748fe3 0xe4018802d13ba 0x316423d84db03de 0xb8c21e8133155a)) (q (w 0x1e2a268c51b1462 0xd942a1873316be 0x107c21183d3101a 0x15d43f088df0bea) (w 0x10b4556893318b6 0x2bc3c1480d96ee 0x39c07180551806 0x146c40684de94b3))) (q (q (w 0xab41558af2901b 0xf4c435880d158b 0x29643f085f5083e 0x106c11a8b7709a2) (w 0x93c125851b133a 0x21c1cc80f90fe2 0x20361558bca89a3 0x2f2390c72114dd)) (q (w 0xedc50289dd08f6 0x298445a851d10d2 0x107c21183d31072 0x87c62d87e10bea) (w 0x10c43fb40bd96ee 0x21c07c80bd046e 0x24205ec4d10732 0xa9c1d38233043e)))) (q (q (q (w 0x23d417087de8123 0x107a23dc4990467 0x71c2fa89f9158a 0x11c07388b10fc2) (w 0x30941d8809108f6 0x22d4529814f0472 0x6c424c882f0836 0x126452a8bb50862)) (q (w 0x12642188c070862 0xe6404380f9017a 0x122449b409189a2 0x201a05ec51d0a86) (w 0x26c3258acb124e 0x147c1068273005e 0x24407c8299154e 0x7d445e44d1810e))) (q (q (w 0x27e40d888b316ee 0xa6429f851f04a2 0x68411a8ade8fbf 0x123c27f84fd1506) (w 0x22cc14c87df09fb 0x3e43efc1b10a3e 0x134404380910732 0x24428f899c8733)) (q (w 0x1c0a043c0870732 0x16ba048c251088e 0x10c4506439994e2 0x2460488703088f) (w 0x17941cd839d0779 0x10b409589d70c0a 0x5941e084750162 0x107c2fa884d0ca6)))))) (q (q (q (q (q (w 0x14843678515062e 0x60425d841b0e06 0x1b3404886c50dae 0x24436e8bb1010e) (w 0x30ac34f4091810e 0x23cc41a81c70ba6 0x1c921cec6d908f2 0xe7436b44d188ae)) (q (w 0xd9436f86c504a2 0x179604386cd0db2 0x208c09581cb0a95 0x11e43ed88f3050a) (w 0x179436e85050dae 0x17dc32988b910e6 0xd9421185f50bf2 0x1b4c35f80910db2))) (q (q (w 0x21c36686c50dbe 0x276412786e08123 0x297c370428587ae 0x23bc370454b85ca) (w 0x21c20d85e5859e 0x93c4998a4a8fef 0x21c3fb88358496 0x3ac60d8c330cb2)) (q (w 0x152a048c0870122 0x1fde32c854b822a 0xde241ccc1b1866 0xde604880870daa) (w 0xe7434f836f0fed 0x17e42af88b9136e 0x1b3c28a841f0bfe 0x94436f85210dae)))) (q (q (q (w 0x1344351439d8db2 0x6c42e98659074e 0x21c36c82510836 0x21cc47686d689a3) (w 0xfac144841f0bee 0x2ed4268854b0d3e 0x1b7c362899d073a 0xde436c82510122)) (q (w 0x164c32c4379810e 0xde21cec6d90ba6 0x23a1bcc0871072 0xb3438b889b0416) (w 0x125438186d50dc2 0x5040fb8a9a811f 0x1fde24a8be289a3 0x180c22984ab1001))) (q (q (w 0x236c11b88ff0752 0x92c38b8a4b0fee 0x26dc34f84d1011e 0x145420f85ff0abe) (w 0x6c454786d70d9e 0x1b7c36286cb0daa 0x2ec40488495010e 0x23e04383790dba)) (q (w 0x2ec424a8a8f1859 0xde436e8091011e 0xa1432c408f810e 0x23c0758c1b1866) (w 0xa1c271408f810e 0x1f6c41188ed0a56 0x17dc32988b910e6 0x11e420f85f50bf2))))) (q (q (q (q (w 0xa1e24c8c62850b 0x1b5436b82850a2a 0x1b7436f86d30d7e 0x141436e42858db2) (w 0x196441a85e48957 0xa140758c1b1866 0x106c0488379011e 0x192a047c0870d8a)) (q (w 0x205a048c251088a 0xa160d885d3145a 0xedc15384f916c9 0x1b5428e880d1496) (w 0x9440488bb50d96 0xf6c57e83c486f3 0x1a7c1bc86cf062e 0x16744268285043e))) (q (q (w 0xd9421185ff0bea 0x1b6441c86c50d9a 0x23c36b825102c6 0x1b0a1bcc0870836) (w 0x19641d38811124a 0x1b6420d81b10ba6 0x107c2658990874f 0x1a7c57e83db12b6)) (q (w 0x20bc36783a7043e 0x58c41c83790932 0x1b6c36286d70302 0x23c0488bb5010e) (w 0x9e4181409184a2 0x81410583871496 0x1b5c362880d18ae 0x58e32584930a36)))) (q (q (q (w 0xc0e36783db0cd9 0xa1410f869f02c6 0x108c2ff859d0abe 0x1b341b286d70836) (w 0x192c24986d90932 0x306a0b1c087011e 0x23c0b180eb12ce 0x10b45af81ae82c7)) (q (w 0x180c5188acf0072 0x7bc34f8303046a 0x167432982851266 0x1b1421185ff0bea) (w 0x126436683650dae 0xaac32584930db2 0x92c043824f1496 0x196201cc08f02c6))) (q (q (w 0xe460d8c331266 0x58c125824f1496 0x24436e8bb1010e 0x24ac1384039810e) (w 0x148c1068abf04e6 0x2834255408f8d96 0x9e43ff40918e06 0x21cc29588ed09c2)) (q (w 0x107c2fc85f71172 0x11e42a5869f07d6 0x1b6423c839d0956 0x10c436f86db0122) (w 0x21c01c86d7011e 0x3ac1738c1a8123 0x24ba048c0390122 0x1b6c2918b290266)))))))))) (q (q (w 0x93c1258a4b0a0a 0x24401c82510dba 0x55455e4091810e 0x123c28984510472) (w 0x147c45987210862 0x23c16a82991506 0x21c0d880390122 0x1b3c0998a30811f)) (q (w 0x107c2fa884d02ca 0x201c16883d301d6 0x9cc565819d0136 0xa641068b29154e) (w 0x2674366887b0dae 0x292c36e8bb10a3e 0x23c1258251049e 0xe604380390122))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,4427691501835755520039),(2,1425454),(3,1026919682631073931),(5,810742502202146832),(6,1139548160852860958),(7,11143157505202449629224),(8,29319845736435871566487583),(10,1094498417932353582),(11,136355885326525),(14,20771479611373918284407259527203119136),(28,106109382025241),(34,626473225306158197038409457805),(36,9298280541963283046608),(51,111612913746075),(57,20771621551100221182406549306788233233),(62,1080969471202172961),(64,6368958896100940945220405467365416),(65,941305650582118426),(68,703177750965524787600633831443),(69,13020504202),(70,15571108009),(74,37782510941170765541015584),(76,136904365957321),(81,34156139369243293977493518),(83,123615100291544634567647238),(84,122407096840658888262115334),(85,11806479223652350337056),(86,8412728729037172129949),(94,9335043413625403834541),(105,6936786507619185672332),(111,9335174031210213761218),(112,264946674421302465400494309390),(132,1139547611097038878),(146,161630893957126),(149,23757471843),(150,13020487818),(151,13020520586),(152,138005152481459),(153,1859722),(155,18943669321190374361728578988364128290),(156,14905419600110310195234),(157,8892357587952331268290),(158,13020536970),(159,13020602506),(166,107214464712872),(168,15906513073),(178,12765628834750780792858),(181,9335174027362191507637),(182,13423141001),(188,8597119583838905966732),(193,8929151952371149709393),(194,309519165923789313519569469472),(198,102266259734699),(199,95669055742090),(200,102266125508746),(201,8892357580805304238225),(205,111234457600773036735569960),(222,833262149740863630),(235,123616834470152191827386402),(236,1072131638821683270691806502926),(259,1378164161628233746),(263,5111781294600513032167596247744543),(264,1071963376291545263),(268,136905372827824),(269,114859759342597481028821024),(271,1139516820946133137),(273,1126002723596443818),(274,3579082724899234775071),(279,1135043461982617785),(281,1071982069868519566),(288,67132504457827065467285634022837059613),(292,74957828291418468139728920),(323,1117024664285831375),(326,436899193781739549),(343,9335178535359059763357),(357,13023838208638473871374),(362,9335142504910961467566),(370,136902151209120),(382,16980517051),(392,8892402629995650326701),(396,5050916750343899878843975983390752),(397,7343049349592778218679346689310730),(398,262473514573395310948597170186),(399,136355684155504),(403,1126020317191553162),(404,8781632077617591074954),(405,119860593516682),(410,8892402614602286325936),(419,12322906976431257542726),(421,120960977428637),(424,8781636581767242719371),(441,16712106153),(443,8412728724089973891266),(445,1094480824873894056),(449,16913408201),(451,11585037196439035723823),(452,136905573081145),(453,8412728724089973784721),(454,1085498365570318481),(460,1418702608608264221),(461,1522279351851835410),(465,105559626096671),(470,3579082731497109848095),(476,1121521666641985730),(477,15571108047),(491,1085473625417687185),(494,139104530219221),(507,9335079443522806939842),(508,8412710713539151020189),(512,76473561182720885484126380),(517,9335079443521531822237),(521,1135030266232520860),(522,1585329197751205905),(524,2810224689356787899360296450940729792997359647),(535,34458075442046894512341010),(536,1982691),(547,138005421375729),(548,343046002986612170317757595760651892162591),(557,1013430876330533009),(565,1117024664621220008),(566,7708172341677700124820318760296474),(573,125358554341518),(575,13429734148749316948012),(576,13429788191944845393964),(577,2515296122368525333366585419956258),(581,138554573168844),(582,138554573168812),(583,5132068674705845428602065605001393),(584,138554371711148),(592,911186135677808726171221499951),(596,16108036281),(597,16643940382),(598,13355929156955920621615),(601,132507124932784),(607,1126033510123397274),(611,111225787599529900205940815),(615,990912328102027403),(616,1135039613222002857),(620,9224471048770557460647),(628,869297544769175725),(629,1585329197751541792),(630,4427745561524495081490),(635,5132068675008003042503825859084482),(638,5132068674705845428604814451237044),(639,626472622208523625060424384684),(640,138554908754100),(641,1135043461982617780),(643,26106331250),(646,37783396411922745173442592),(648,37783101309053013278023709),(650,1135026959375114270),(651,1121527164266995881),(665,119860392050843),(666,1121502422638133421),(670,136902151127206),(671,139103590383803),(678,1860046026913169450),(679,133603213525146),(680,14315123789751604543522),(681,1117024664621293736),(682,37781330205425513064038426),(683,15089887040847405711394),(684,1878104952422088730),(685,3023169),(686,4421951548721748129503201106059278),(687,3547451),(688,8781487944834846146698),(689,106114684625056),(690,3547409),(691,1117024664956993762),(692,2351385),(693,3449113),(694,297140974714950986839901093940),(695,3416349),(696,1134975281925840971),(697,3023135),(701,14315123807345938333762),(702,3547423),(703,14499591230488700059682),(704,14647165183078376472610),(705,14794739135668052885538),(706,26307657842),(707,27112964210),(708,15973703867),(709,3186983),(712,76473782579687914745856205),(713,4169450602747650113553),(714,1445681871819456550),(716,3481903),(718,3547439),(719,1026926830597578927),(721,134702523916454),(722,8855301942176215605295),(723,11678072878),(724,3383611),(725,11745443982),(726,32644945066126123295170586),(728,309519165923766777377276010522),(729,1130563),(732,133605428519114),(735,3547457),(736,619038936494991912686215995546),(737,1139516821147566234),(738,1139516820946280621),(739,14647165200672710262850),(740,14942313105852063088706),(741,15052993570294320398402),(742,3219811),(743,297137347420929252496962289698),(744,98832305488410670100766730),(745,1080943078694838302),(747,309519165923762284772831928334),(749,3481935),(750,1071953480082833547),(752,3187027),(755,16309428443),(756,2842945),(757,10588913034053053702170),(759,3514715),(761,1130597),(765,3023201),(766,120410080764043),(768,3285357),(769,1130526),(771,13577348635934797013040),(772,123158188392481),(773,1026944424931451074),(776,37783101309053563100954672),(777,32644945066125572801159182),(778,3481963),(783,16241475698),(784,12685058214),(785,16107257968),(787,1080977169931051089),(788,34155069322960336895287313),(789,1139548160517701813),(792,8781587041621250498699),(793,27808651491857247890653210),(794,8855301948225745174700),(795,10470113308),(796,16644128888),(797,1130602),(798,1876106),(799,8264979067335235330075),(800,436892596644823057),(801,1071980420265517216),(802,6510092321),(804,1878069771338743868),(805,16980533486),(809,3383659),(813,1418702609883955260),(814,34155991763780352463994912),(818,1026919683100868776),(831,1130520),(848,11806208973589243494429),(849,4169432588349140631569),(864,1139544311555596466),(865,1089973376754548902),(880,869298643206905886),(881,13825556558),(882,12483379258),(884,12886032448),(885,95669055742107),(886,109411771653769707727052827),(888,8265123215508995563547),(890,14630862938),(892,15033516128),(893,34156139261156903793066016),(894,24181431311140196295327758),(895,23879015370781403396653070),(897,2048241),(899,119860727767244),(901,106114684551229),(903,1135006073687965820),(904,132505782575305),(908,1139536065151606978),(910,1085491219280551951),(911,1094502817858281626),(912,9335178535360401998001),(913,1117025760575848616),(914,9298280542513306992820),(949,9298244511517264969932),(950,1292583126337929242),(952,8265136760399987286172),(1004,8264925050529462878257),(1005,109412398870107956040917039),(1006,12322934001327489499206),(1007,42041744304095533842803617781927641119),(1008,3383583),(1009,2629919),(1010,3579078213603831447581),(1011,1292568831210160160),(1012,1288079525166710815),(1013,86447346669393527331102785),(1014,1589806406348177440),(1015,1292568830941724704),(1016,42041764586501208227292366353545297951),(1017,3383599),(1018,1585320400517603359),(1019,1085487370924056752),(1020,194065950040078),(1021,2892091),(1022,539769061058762446553242501160),(1025,9335079442422154461378),(1026,8412670175645416308881),(1027,1139540462862344379),(1028,309519165923712734181814820878),(1029,11806425149669892284448),(1031,2482463),(1033,10551947470165694996494),(1034,11142315338119512449038),(1035,91280762353385084899541006),(1036,1585329197751590944),(1037,13020586122),(1038,1071980420265025678),(1039,1950108670390173727),(1040,11806479192865622130736),(1042,1364608281359892494),(1043,1445688469694529562),(1044,8154325639884241059904),(1045,130857454813359),(1046,1139548161390305458),(1047,16980492507),(1048,176473763995662),(1049,2398346971950310744078),(1051,16778911919),(1053,3514721),(1054,2892097),(1055,309514329630138468605683433504),(1056,309514329630138468605683433501),(1057,132504104542368),(1058,24181431311148993462222862),(1059,1292586425543950368),(1060,3121473),(1061,86322065391674),(1062,3383643),(1063,1589821252104241226),(1064,1121523863249158325),(1065,3416379),(1066,2580767),(1067,3121499),(1068,16912564348),(1069,9335079445721964413122),(1070,1589806406616612896),(1071,1445681871819423758),(1072,9335178527110843547804),(1073,132506252337354),(1074,107214867234971),(1075,954875284611940490),(1076,137453719216323),(1077,139105000005852),(1078,2434178864865468816020628893401122),(1079,2048175),(1080,79170139185167),(1081,3416445),(1082,3514655),(1083,123617277192009961460531234),(1084,139105000005820),(1085,16980492475),(1086,9224241334399545000109),(1087,137455262802098),(1088,1589797059895279630),(1089,136905372590285),(1090,1085473625686343855),(1091,19647258394225192422604814),(1092,3383631),(1093,2892111),(1094,3416411),(1095,1135044010932404336),(1096,2744607),(1097,24181431293125797785845777),(1098,1085473625686253728),(1099,1139543209829310624),(1100,1126020867820216459),(1101,1071971074416427152),(1102,589328375773548755368344617120),(1103,1900719),(1104,4612172457219889520669),(1105,1139547611231781052),(1106,1134992872366907451),(1107,8929061886975671803965),(1108,15973507238),(1109,2398328957551801262094),(1110,16779206885),(1111,166578159345678),(1112,1771099121151472033806),(1113,1126006022265544878),(1114,16711983288),(1115,72846562308902718558191792),(1116,3481969),(1117,1135030266030686301),(1119,94905289007684416478355482),(1120,11806208971939372072977),(1121,19647110820272602746191886),(1122,136355885498548),(1123,6494024117452704669832),(1124,9298010295746184970396),(1125,16980533489),(1126,1135043461982617789),(1127,63144820767615710193695396619493015584),(1128,11142315338119445266446),(1129,19647258394225192691040270),(1130,32340979549718945017839630),(1131,19647258443769736394440730),(1132,1116994973847191595),(1133,8892357580805304344770),(1134,109411771653779054783848495),(1135,3416427),(1136,4169432588351288246304),(1137,137453651910810),(1138,132505044336841),(1139,6125535304028468298201679662481442),(1140,7674750854956036792460),(1141,1135044561695826115),(1142,14020088508102268911676),(1143,76170591646363654898917521),(1144,133605361270938),(1145,13577366650333239574576),(1146,13893189774),(1147,13960339658),(1148,8412728729038447247554),(1149,7084252354570109820987),(1150,1630397080600928354),(1151,125359158337730),(1152,1103507266723184834),(1153,104576695564619044209549341),(1154,125359426732226),(1155,104576031414278396255133725),(1156,136352328261805),(1157,7084387452663326171179),(1158,106115020226720),(1159,9224241334398806737050),(1160,8818412964777196601498),(1161,133057081778345),(1162,123709823721632),(1163,3579082717203525926944),(1164,1071970521170690187),(1165,1126034063570518203),(1166,1126033512673812693),(1167,309519165923789295375412879389),(1168,8781519470030828453931),(1169,157786428899360),(1172,74962329909532379659346065),(1173,13020520603),(1174,94909975115756512467681327),(1176,16309305531),(1177,106114483200145),(1178,1013430876196315281),(1179,1126020867820208332),(1180,11806479192865420607517),(1181,14020088505352482938909),(1182,4169401060405050687502),(1183,13356005721448725102666),(1184,1121528814340014256),(1185,76171219038349435975999696),(1186,157786428801056),(1187,3579028655864109285390),(1188,1445681871819456526),(1189,1288061931168718877),(1190,16309403835),(1191,702640708921843736),(1192,1139544862452711644),(1193,62871522110316105037914252),(1194,104576695564622343550132250),(1195,1071971074416271499),(1196,190771777732640),(1197,3579082731498653351962),(1198,1126002722589589565),(1199,436893146467786778),(1200,132507124908201),(1201,1585320400450560032),(1202,16309428411),(1204,9224245838549129486490),(1205,1139547609687875765),(1206,122105197422654854925770786),(1207,137455261737011),(1208,15972769891),(1209,1139547611231748280),(1210,111225344855148633803726895),(1211,106114818842790),(1212,136905171419305),(1213,1085463728873414798),(1214,226505905635408),(1215,1139547611231781084),(1216,94904624852840169098043423),(1217,12765628834750780817487),(1218,95669055742095),(1219,12765561280205473407007),(1220,23878498812415990703579162),(1221,9298285049412207788244),(1222,29319845686895725909377038),(1223,3579082724901046706193),(1225,131957301805227),(1226,1418702609883824188),(1227,136905372827856),(1228,10551893412126692425745),(1229,209463475404832),(1230,2048207),(1231,15973785826),(1232,123708816728209),(1233,8117414157133615824923),(1234,12323893258702270578760),(1235,11806353092076122865689),(1236,137455330025523),(1237,106113609998385),(1238,24181431311140196295327761),(1239,16779190479),(1240,34155069322960886986653713),(1241,869295895300276381),(1242,2398346976348357255194),(1243,94905289007702009469853725),(1244,10551947455322220896270),(1245,1292568831210225696),(1246,8377254202826782809875593961103402),(1247,72542670448848202592682128),(1248,1085473625619144864),(1249,13577366650333239771216),(1250,1126020867820175387),(1251,9224385467181014687898),(1252,34155991687204313848217632),(1253,9150454358652851724408),(1254,76473782579687914410311892),(1255,66498742345067554189582476),(1256,235851754471504),(1257,85771571437601),(1258,136354475909320),(1259,16175087817),(1260,1085473625686147217),(1261,1085498367919333552),(1262,9335079442422020194458),(1263,76171514199768713013887147),(1264,3579082725447983947802),(1265,16644833485),(1266,9224218816400803995787),(1267,72846193360509895997669536),(1268,1071982070338281611),(1269,8892357587952868016288),(1270,1135039612551176393),(1271,19647258443765338347929626),(1272,133603213639846),(1273,10588913033502559690766),(1274,1008859097048932395),(1275,34156139261164601313984526),(1276,136902151209136),(1277,9335178535360469369037),(1278,11806208973588706598929),(1279,9335174022963406790850),(1280,134706416558269),(1281,9335178530961013186717),(1282,136904500150466),(1283,9298280542513911046313),(1284,11806479192865622130720),(1285,11806479192865622065184),(1287,16712081634),(1288,16980517083),(1289,67707557569739948162424879),(1290,12953469097),(1291,139104932921525),(1292,626473226745148367570164220060),(1293,8855274904080005603375),(1294,9187550530776889573518),(1295,15369437304),(1296,23878683284360327426474001),(1297,1876175),(1298,1630414672719790122),(1299,130873008645351149733797930),(1300,1121528814340161702),(1301,9335178522163913654445),(1302,113259361722383),(1303,13577312602188029493265),(1304,133605831172274),(1305,927843788289327131),(1306,1080966175620202523),(1307,1585335794820972573),(1308,1130531062839468198),(1309,12322934001327489499150),(1310,7600923311624432263215),(1311,927847080649941007),(1312,8929021365024385925136),(1313,1089970077414260857),(1314,68915929924028158407221423),(1315,71938059974096597565096074),(1316,837768498281513018),(1317,98967590600734),(1318,864790096045736000),(1319,1085464278964977830),(1320,9298244511517264707756),(1321,15168299174),(1323,1071958427885191337),(1324,86446239810705904330080287),(1325,12322906976431257542670),(1326,8301958174457740894356),(1329,1135028616763637916),(1330,869297544769216672),(1331,12349489327),(1332,126039741161334520614191164),(1333,1135028616763613340),(1334,68727060930590),(1335,9335178535360401997996),(1337,139101174407344),(1338,1085466478122491934),(1339,9298140900131283918875),(1340,8265100726655300206736),(1341,113809185431582),(1342,12987016787981905813536),(1343,71937949248595609076981926),(1344,1085466478122246174),(1345,1139516821147680944),(1346,8781717634463827353766),(1347,106115490029744),(1348,1026919682631073959),(1349,869283245211238416),(1350,7121168354119737008158),(1351,16309403867),(1352,16242295016),(1353,136905574195384),(1354,8265069165717538734161),(1355,113811198697502),(1356,1116991675178483832),(1357,9298244511513506578601),(1358,13355924648408021327914),(1359,9298244511517264969869),(1360,8781578017377753546896),(1361,136355549823183),(1362,1121528811319943341),(1363,133603280773290),(1364,133603213639849),(1365,1026944424931246237),(1366,124806650757288),(1367,1026923531391565992),(1368,869297544769167533),(1369,9150566931049000927325),(1370,1121502422705234089),(1371,75566276283478535056892058),(1372,8412584595155989176465),(1373,153824247165813226898073070772647151149090),(1376,136355548913776),(1377,9298280542510085734569),(1379,619041959104621292196482875562),(1380,136904432885932),(1382,76472970648190606449524875),(1383,133605361016971),(1384,98967590600728),(1385,1139544860909068476),(1386,98967590600810),(1387,75566829870460976590323880),(1388,927840490828922958),(1389,981870484633411611),(1390,86446239585456102966550542),(1392,13020627082),(1393,1121497474366013608),(1394,8265123242997524987979),(1395,4421951549024385426292226694307854),(1396,139104932995265),(1397,32342160285471893740584991),(1398,1139516821147631786),(1399,16175194158),(1400,8929151935873978343439),(1402,1008905284121591904),(1403,16241336344),(1404,136354475171936),(1405,136355684024416),(1406,85768014356507),(1407,136354072518746),(1409,6862891406993494630427),(1410,1008885483583037465),(1411,225322920576877649162462814222),(1412,133055940337760),(1413,1139516820946329760),(1414,136351925035066),(1415,136355683713082),(1416,16980599016),(1417,225322920576877649162462814225),(1418,16644980842),(1420,132506722255014),(1421,34155733486838173420224543),(1422,9298276039462563029170),(1423,11806425149670160719904),(1424,1621361843598065703),(1425,8265069139324829949967),(1426,2914801762269296590879),(1427,2398328957002045448209),(1428,1094480824873885835),(1429,137455330025659),(1430,869298093786661009),(1431,8744693534779314937998),(1432,10551749296938616569873),(1433,86441553675605619815735313),(1434,264946673646399610962649014289),(1435,122408351372412926619615298),(1436,11806461196059701379097),(1437,123315045737123898500644930),(1438,14020088512500382269497),(1439,106390084321065885076029457),(1440,1866207010990629628061817726304287),(1441,13577312602188029632529),(1442,1071953480082833423),(1443,16779190447),(1444,173175161962510),(1445,2213875024314985824270),(1446,1441249191900184608),(1447,1135009369000632363),(1448,86744375574962615928217629),(1449,5132046388762602327766608530391216),(1450,8117526762517664342156),(1451,1139547611231649980),(1452,76473561115164140616687776),(1453,15975236169797300600849),(1454,267427390608980069483643527194),(1456,14020088509750865256508),(1457,1360184397399375886),(1459,16242245798),(1460,1292559484488859662),(1461,104576031414278396255363103),(1462,13577348638134156230704),(1463,86441553765684210439553055),(1464,225328965611808598279024017439),(1465,37782510941167466200686609),(1466,7121253957702868148336),(1468,75566276283478535056892043),(1469,623997344747949569275357003930),(1470,1734183115005916078094),(1471,86749652023859072436240444),(1472,1771099121151472033809),(1473,1445673074652561422),(1474,16242040998),(1475,66497856824778177679360139),(1476,7600761188634916823101),(1477,136905372442797),(1478,136905170952358),(1479,1002758937318736161087940681743),(1480,136349106462736),(1481,1288072927291637791),(1482,1026919682631098536),(1483,9335061411529963667552),(1484,279807093454708262015361998880),(1485,7600923311622486089743),(1486,9298140877039728304144),(1487,279805884528888647386187292704),(1488,136355683368976),(1489,13023910258534722691104),(1490,279803768724178326555694850080),(1491,264946977058585738679398146062),(1492,1585388571379499040),(1493,309517351944682983435171766286),(1494,138554706460793),(1495,133055537684570),(1496,16241336350),(1497,8043708243427744768027),(1498,133053390717097),(1499,15973810371),(1500,1914091971288039472),(1501,986401580642426958),(1502,133053860495529),(1503,264946673867810079443064709137),(1504,986401578629161038),(1505,136355683876942),(1506,702640713217089569),(1507,1080977168656080974),(1508,8412526040113757782044),(1510,1080962878159519856),(1511,7600761173241754034209),(1512,1135026959979126877),(1513,1121529914052772021),(1514,869295894763380881),(1515,7084252339176946802719),(1516,1139547611097333965),(1517,104576031436796394391986205),(1518,1026919682966642856),(1519,927799800508964879),(1520,10551803340134145040398),(1522,32342344752912628957028366),(1523,279806791001833856837592784913),(1524,86446239720610825998032928),(1525,708163967464019834324151296032),(1526,238046415151118),(1527,1950102072515100703),(1529,9335178535360402038965),(1530,94905289007684416478371869),(1531,1085487370856833169),(1532,9298275991627162722397),(1533,1080966172666880043),(1534,37222562414920511100912505753277169711),(1535,18136064235223208608129038),(1536,1080963428250927248),(1537,927843781712404495),(1538,5111761487558076504993050994655246),(1540,8855364976073895190575),(1541,8264843959342521901073),(1542,594267439663627308493114171419),(1543,15200680128819680215100),(1544,869297544030847121),(1546,981883686357368922),(1548,85768416796703),(1549,10469777441),(1551,4868288392393392911526857277693976),(1552,76471679380617293550944424),(1553,9298086840441269624910),(1555,9298239962829606887517),(1556,16644980766),(1559,9298280515572252156073),(1560,5801393130689613225708247631265823),(1562,9664471073),(1563,11142342353119535570958),(1564,1135039061318017102),(1565,927827291655487521),(1566,1080949679992872993),(1567,1089975026156241062),(1568,114857251103380087652335676),(1569,864741161536413760),(1570,264946977058585738679398121486),(1572,7600927850414807457873),(1573,6789212565475876470904),(1574,68915892990001016466546833),(1575,16309248207),(1576,8043649714780571410522),(1577,1126033513545875623),(1579,1126033513545924786),(1581,86445796998759650079014943),(1582,309519165923712734181747466254),(1583,309519165923789295375412879377),(1584,137455330025657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577825,get4 s2577825 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577825 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c4144804b11a9 0x1cf43e28a350d6e 0xe6445f40878fa2 0x246096853c811f) (w 0x14f428c84d308a1 0x306a0b1c15508ca 0x1a32142cad1054a 0x7ec290865516e6)) (q (w 0x45433c42e78e06 0x1a5c62f891f0caa 0x1a5416782cd05ce 0x107c3fd826285cf) (w 0x1062181c3d9015e 0x1a342908703133a 0x60417382790606 0xe4341869d0d2a))) (q (q (w 0x9e40258bfe8607 0x23bc0c082e70caa 0x106c341869d0d2a 0xc0c0aa823b040a) (w 0x23bc14242e78072 0xb4c0d1841b0caa 0xb9c07e80eb059e 0x75444042858072)) (q (w 0x802173c04b082a 0x27c39a4303834e 0x141434d43798d4a 0x10c434c8a0f0733) (w 0x2b421cec2850072 0x19e45ea81151366 0x1a5462f891f0caa 0xe9e341869d0d2e)))) (q (q (q (w 0xe9a173c14f05cd 0xa145da8039073a 0x1e8404e8072850b 0x1f5c3a086750d76) (w 0xe7642988be80e7 0x1a5c34a8c5f0ca9 0x19ea1d3c6830d3a 0xa1614284198072)) (q (w 0x19545b985e70d19 0x1a0c34e867b1266 0xa14127824b15a2 0x24cc1d344458072) (w 0x93c1258ad10cf6 0x2bdc01c8285088a 0xe414282510d36 0x2740478694850b))) (q (q (w 0x1a741428c190cf2 0x23e01c867b0d06 0xe434d88cb15ed 0x1fc2142c08f15d2) (w 0xa1433d82cf01d6 0xe9e04782ad0072 0x30041d382e70d85 0xb3410f80eb0caa)) (q (w 0x1a5c33d81b1059e 0xe404782ad050a 0xc4c1ff83c8843f 0x60459a88450d1a) (w 0x12c24c86950d16 0x141434c864b0a36 0x195407e81d506de 0x93c34d8ad11266))))) (q (q (q (q (w 0x1a5c10f824b04a2 0xe433d8683050a 0x30643f8421f811e 0x23c142867b043e) (w 0x11ec60f42e78072 0xb3408f80690762 0x3064349841b059e 0xe4142821f0cf6)) (q (w 0xaac1538ad0874f 0xb9c0478bb5074e 0xb9c34c83990072 0x267460f42e78072) (w 0xa1433d821f1832 0x2bdc047851b0072 0xe417382510d36 0x87e0ea86a2811f))) (q (q (w 0xa164a587e90d5d 0x58c459887d15a1 0x58e1288523041a 0x4540e385930ca9) (w 0x94414b82cf059a 0x10c4507869708f2 0x23c34a81b102c6 0x1a2a173c0390d3a)) (q (w 0x283c34b83999636 0x23c0d881630862 0x1a74173867907d6 0x25e422442e78072) (w 0x10c450782e70932 0x6c401c808f02c6 0xb920b1c0390d36 0x3ac60c869b052e)))) (q (q (q (w 0x58e047803902c6 0x22cc43e8a1515a1 0x6c457b8523041a 0xb9e01c8163011e) (w 0x58c0d8837b15ed 0xe404782e7049e 0xb9e292870282c7 0x8344f88c531299)) (q (w 0x5cc227437b8a46 0x20940da43a782aa 0x11263598bc8888b 0x112c360887d1729) (w 0x192c10689f1154e 0x113e14c853f0a3e 0x67440380cd0b85 0x113c16a82010606))) (q (q (w 0xa64167811f1506 0x147c4ce87de819b 0x58c14c82cf01d6 0x5a40fb89f1011e) (w 0x2a0c20d81b1019a 0x2b42066c08f02c6 0x3340f781f51166 0x147c01c81b11506)) (q (w 0x1112066c163011e 0x1a5c04d811f83aa 0x2a9c249827302fa 0xa6428f864b041a) (w 0x1a6c07e8af70096 0x3340b1808f04a2 0xf4c1cc42d58072 0x68434b8807133a)))))) (q (q (q (q (q (w 0x147c3258aa70926 0x24cc60d8af70532 0x2b4434d82d50caa 0x3341258251049e) (w 0x1064047803902c6 0x151c26a83a68073 0x336476879c811f 0x2cba0b1c50b0a5d)) (q (w 0xb56246848b0672 0x1abc35a88dd0d59 0x23ac09e8ad68607 0xe6631e824f04a2) (w 0x1c403b830b0031 0xc2e154889480e3 0x135a1d3caf10ce5 0x148c59544198a42))) (q (q (w 0x122e0d885a4889f 0x2582246c43f0e3d 0x7d45ba44d38926 0x152e17989ec89c7) (w 0x20aa2d2c5231235 0x124c1c645e58936 0x18f624d8ac6871b 0x281a108c49b0421)) (q (w 0x10dc2e7466d95d2 0x173e07d8b26886f 0x174a360c0ef17cd 0x10e42414717981a) (w 0x170647185c08907 0x1c9209ac1350335 0x147c247419b84a2 0x1c7e25988b6891f)))) (q (q (q (w 0xc62079c0f30519 0xd9c1a4428d8926 0x1f7e1788a788633 0x1fc61538c01150d) (w 0x158a3fdc1d51029 0x92c58541f583ea 0x1ffe23c87a88ac7 0x148436289b70d9d)) (q (w 0xfcc05f48018a46 0xbc0c781a1100e 0xa641068aa704e6 0x19c1e448078a36) (w 0x7543374067879a 0x214c131818117f6 0x2992406c2790aea 0x23cc39d48118496))) (q (q (w 0x209605286bc9047 0x20ae39a83e30d49 0x20d634a80f50cdd 0x1a32201c40316a9) (w 0x20e6367866901ea 0x26e243ec0f50cad 0x1e7c35c804b01de 0x2352077c6db0ce6)) (q (w 0x253c33d4881815e 0x1b7c07686bc912b 0x1b6407686b6916f 0xa541498a98917b) (w 0x246e076894a91df 0x247e49982a51531 0x3b443e49258d76 0x1c048487d912a))))) (q (q (q (q (w 0xa4c617814d1896 0x68c12888b50a12 0x50c0b9819a8123 0x24be1188a92924f) (w 0x23145ac494f84a2 0xe9e1d38814918b 0x2a3a4b0c3691011 0x11124b3c52109b2)) (q (w 0x2942d84979813a 0x23a647489529323 0x2a9c168819d1841 0x10aa4f6c5630532) (w 0x126c22a4a0787e6 0x15cc4794a0d82ae 0x126c45482108ae7 0x92c1674a0f82ae))) (q (q (w 0x10f4556859f14ab 0x297e0ee81e3141a 0x274c3358c0b0da1 0x1c2e0f4870a94c3) (w 0x126c16885dd148d 0x1a5a523ca5f02ae 0x22dc34e48bd917a 0x29c617683bc94cb)) (q (w 0x289a53cc09f01c1 0x83c3d74a278302 0x2a1e02586dc841f 0x98255ec57d18b5) (w 0x2c224d4c5a91352 0x15cc0734abf8072 0x1f1c36d81d506d2 0x28b42828ba11786)))) (q (q (q (w 0x2a8c0758abf0236 0xc7c5d680050862 0x25822b9c431141a 0x1f1c39f896183aa) (w 0x28b42828ba11786 0x2b162188aa3175a 0xe62563c4311419 0xdec26f8aad1652)) (q (w 0x148c24d8a151166 0x16e21bdc94d041a 0x16b41e988bb0626 0xa2404e84790b62) (w 0x1ac439b86d10f52 0x1b341b48c048733 0x28b436b85d30cb2 0x23cc55e862e942b))) (q (q (w 0x286c32f873306d2 0xf8c5344abd8e76 0x22fc102879b1597 0x214c144809d15ce) (w 0xc0a56bcadd0aea 0x2b5c56fc6b508f2 0x2b5e56e857511be 0x2bc6144809d04c1)) (q (w 0x2bc435a87fb0cad 0x15d42bc88530b32 0x2af462b820518b6 0x15244ce8a2d142a) (w 0x1b3c1f189908caf 0x1fee36286d70d3e 0x21cc45c8b6d0a55 0x12c4dc85750af2))))))) (q (q (q (q (q (q (w 0x197c415873508f2 0x2646352873b1436 0x10a62a384291135 0x22fc0a78c370cdd) (w 0x27457382050476 0x16642ba88530512 0x237c56f8add0af2 0x10a45168add0aea)) (q (w 0x195c29087fb1322 0xe407583990236 0x195e2b9837b000a 0x16bc33888751661) (w 0x1b643d588bf0236 0x1cf435b87c5146a 0xe40758657157b 0x195e2b9837b000a))) (q (q (w 0x19dc0ea804b0889 0x1ec436f809d0236 0x1f443a186bd169e 0xe4075865715bf) (w 0x195e2b9837b000a 0x1b543fd82871429 0x2bde11a8b1c95e7 0x1457980eb1322)) (q (w 0x28b457b8ad69603 0x1c5c45f4b0b933a 0x28b423c88150606 0x28bc1f18162962f) (w 0x1e2c3cd828903aa 0x166458b86b50cde 0x214c46f88731172 0x28b456e85750af2)))) (q (q (q (w 0x2c0458585210852 0x3ac1cc811b15e6 0xdec00280390cae 0xe40758abd0ae6) (w 0x2b7c2b9837b000a 0xdec07580050072 0x135422a41638ae6 0x10a624d81570476)) (q (w 0x283426ac5dd0265 0x55c24d84290592 0x58e2b9816310de 0x11422b9c03915f5) (w 0xb4c4df815502e6 0x195c0fa8a428caf 0xb3c14982d30346 0x1cfa55ec43102c6))) (q (q (w 0x2c945e14adf8a0a 0x289c5ef81b695e7 0x3b435c4a278b3a 0x2ec457985050d32) (w 0x53c00284311546 0xb4c0e38abd187e 0x76255ec163059e 0x23cc3cf862f0a4a)) (q (w 0x1f1c35c83690d82 0x28b42828ba11786 0xb1c100819d1762 0xa5439141d9838e) (w 0x2ec443e81d905a2 0x93c125831f175a 0x10c45518abd000a 0x304439141d982c6))))) (q (q (q (q (w 0x93c125816303b2 0x2b1418f41d9957a 0x2bce02a88d4958b 0x2b645248289013a) (w 0x71c0f7844915aa 0x154c11b84509603 0xb4446481a911d2 0x14127824b1602)) (q (w 0x2ec45d684311546 0x1455e8163158a 0x1fec36c41d983b2 0x116c3218a628ff7) (w 0x1ec41cc87aa88b7 0x116e24c845a8733 0x2c9226cc54709b1 0x190e341873301da))) (q (q (w 0xe762ba839d0f15 0x298e04e8c5b164a 0x3b434a8af30d15 0x190e321809d14c6) (w 0x186418184790d6d 0x190c35286b5144e 0x2744c443038ff6 0x1af45a786df0f26)) (q (w 0xe6422d83030e86 0x8c46008967029e 0x68c15b820b0c42 0xb3c1698279038e) (w 0x114a15bc0050072 0x114a181c499046e 0x28b44c88ad70a8e 0x116e3fd80870ff6)))) (q (q (q (w 0x1c5c168880d15b9 0x1572321c1c71436 0x21c22d8991029e 0x28b43fd887d0c86) (w 0x19dc36087a2810f 0x1f2c35e86df0f26 0x2412043c0870fa2 0xe1403880610012)) (q (w 0x23240d4814911d2 0x92c3fd8b0105a2 0x1401c8399049e 0xb442ac857480e3) (w 0x2740f788b71862 0x1c3c36f869d0f46 0x1c43a186bd169e 0x11ac1818af7010e))) (q (q (w 0x92c12783990766 0xdec0028039056e 0x2322043c16303b2 0xb440df826d033e) (w 0x21bc24d8a5f05a6 0x21e0b1808702ae 0x4640b1cabf0009 0x2d4282861e833f)) (q (w 0x92c10081a501a6 0x67c16782d1049e 0x92c1278929052e 0xdec14b819f059e) (w 0xa1c3ca419f810e 0x1f643d48bfd166a 0x1b443d387ab0cd6 0x46408a87370f62)))))) (q (q (q (q (q (w 0x1401c808701d6 0x2c1c5d741a9833e 0x14143e341d98302 0xc5c5e141d983b2) (w 0x20e441a84790c26 0x7665168adf03b2 0x76428281d50ce5 0x19cc62e87c683b3)) (q (w 0x10ac1ab85050e7e 0xe458481d907ea 0xc7c5d68005145a 0x21c2188aa31762) (w 0x292a0ecc19f0352 0x290a136c6e114aa 0x1c8a1c2c2cf054a 0x6a45de83850496))) (q (q (w 0x21c0ec8933033e 0xe1650a86d883b3 0xe6639b8bfd0f51 0x214c45c82611045) (w 0x26c07485750af2 0xfc21580d506ae 0xebc4828093080e 0x35647582050732)) (q (w 0x1e8c203c0f5160d 0x1d0c5a7869d0cee 0x19c4203879c88b7 0x35439e8bfb0d2e) (w 0xe643d540d588b6 0x2dc1e683f50f62 0x2b84516838501aa 0x25dc04788eb133a)))) (q (q (q (w 0xa940e3814502aa 0xb3c16989bf04f2 0xbbc383408f800a 0xa1c181846b0aa6) (w 0x175c39a40d59446 0xa1e39d865f0e66 0xc0e0498a5d1209 0x694201822f18c1)) (q (w 0x8be12782c70402 0xaa4628888115a9 0x22a418142c784f2 0x5242018547046e) (w 0xb4410081a5045e 0x92c1cc8287058e 0x3541c28af7145a 0x1401c808f049e))) (q (q (w 0x11e40578b5c834b 0xb44337866904f2 0x71c50d8c0903aa 0x3541c28af7034a) (w 0x1401c808f049e 0x19dc0ea845a834b 0xe1457b8a2d034a 0xe4047824f01aa)) (q (w 0x71c59a41a5800a 0x1e7415480f505a2 0x1f145e686970ce2 0x2bdc1c281a50e7a) (w 0x23c125824f01aa 0x8ea047c0050072 0xb3c1528c4d0cca 0x24cc0fa8a2301aa))))) (q (q (q (q (w 0x14841fa89c4834b 0x184c16388d50626 0x2b5456c847900aa 0x138c524870f15ea) (w 0xb4c13c82a5038e 0x184a117c933059e 0x2bc18b85ad1356 0x2b6460a847900aa)) (q (w 0x29245e6870f15aa 0x694117824b15ee 0x23c0fa893304da 0x1401c81a903b2) (w 0x842043c087033e 0x21a047c24f03c6 0xb2426a419f958e 0x6961bd8429148e))) (q (q (w 0x21bc24d8a0d033e 0x1842043c08702ae 0x266403280c7018a 0x23cc317857d0aca) (w 0x28b433a81d506d2 0x46408d86bb0dba 0x1152032c79101d6 0x26640a7809b1222)) (q (w 0x16742be819d036e 0x23bc31780f505a2 0x93c479869b1532 0x195c0ea83690496) (w 0x1f3c3e480650cea 0x3163c8872900aa 0x3144e581f511dd 0x1f2455180650dba)))) (q (q (q (w 0x19639487cf0862 0x75454388d90889 0x1aec36e8675013a 0x1f3c07581190236) (w 0xe43d780650e82 0x31604387d70e52 0x2494063c09d1695 0x258433a89cb04f2)) (q (w 0x2a8c36e879100aa 0x1f3c21887c911b2 0x1943a08bbd0e52 0xe43d780c50fae) (w 0x1e42032c0870e52 0x25841ab831311ee 0x75454388090c26 0x2bdc03840c588f2))) (q (q (w 0x46c0fa82b701aa 0x1f243a080c50cea 0xe43d787d70f9e 0x1941bd80870e52) (w 0x46c4e581f5123e 0x1f243a080c50cea 0xe43d7806506f6 0x21c3e787d70e52)) (q (w 0x1c6218845480cb 0x11540d28ac700c9 0x1940ab886f0936 0x1cac01c87b080cb) (w 0x316599866a810f 0x1f1a06ac24b1365 0x67e35c873f17ea 0x27044778a551531)))))))) (q (q (q (q (q (q (q (w 0xd4c51641a59086 0x6a624980470e3a 0x1e3c0ecc31310c5 0x27c4468907078a) (w 0x3bc3cf857507c6 0x1f5435c87c70db6 0x1494584811b0a0a 0x3be03280390e06)) (q (w 0x3bc117c1191611 0x67a077c0050072 0x274072857510a6 0x1f5435c873f0db6) (w 0x46c0d4819f8a0a 0x14075806502c6 0x1401c822f01de 0xf140ec879081df))) (q (q (w 0x26e42ba888d1206 0x1f243d08ab3013e 0x24b2117c6bb0a4a 0x274072857510a6) (w 0x6a41178741050f 0x46408d86bb0dba 0x1f5c39480390f5e 0x19438180eb01de)) (q (w 0x27044088a4281df 0x21f40cf422f9226 0x67e1178bb10352 0x254c25a81ad1191) (w 0x7ec1c6838f05a6 0x67c0d6c49313b2 0x3bc489822f02c6 0x7ec38f416380ca)))) (q (q (q (w 0x124c38e81a90856 0xc2c06a8a42833f 0x194077891302c6 0xfc42a582fa82c7) (w 0x6b4039422f87de 0x27ac11783d3034a 0xe43d787bf0efa 0x35454c407380ca)) (q (w 0x58c36e80730616 0x19448980ef000a 0x197c02589b880e7 0x262a077c7350d4a) (w 0x2fdc0624163923a 0x18cc2d78ae510ea 0x1bc40c08289136e 0x1ac43d487951176))) (q (q (w 0xe439b80870da2 0x2faa062c0eb000a 0x21d4189831710c6 0x2bf41f185af0c66) (w 0x1b3c0c082891002 0x1b1434f86df0dae 0xf140ec8732834b 0x27c2ba888d1206)) (q (w 0x20ac352873b01de 0x492077c7430e6a 0x15fc217858d0002 0x10e425640018252) (w 0x84c0ad8001086a 0x260413181b90332 0x1682094c181102a 0x884103847f0c02))))) (q (q (q (q (w 0x14c4297817f065e 0x98c06580c90112 0x1a541448af107c6 0x4a4044c7cb0d6a) (w 0x1e6c45f86ae8193 0x166456d80c90f46 0x15bc42988df10e6 0x3bc56e85750af2)) (q (w 0x46c0d481a50193 0x1425d849f018a 0x166409440c581d6 0x15d42bc885311be) (w 0x2bc0258b330197 0x1b443d487950cd6 0x31408c81150e6e 0x1401c84bb01d6))) (q (q (w 0x19ac5308b32818b 0x16bc572887517ee 0xa244db81810c66 0x1ea43ca88bb0de2) (w 0x1cdc04386d10d62 0x692043c0050072 0x1a7c33d86590202 0x56c43e80c882b7)) (q (w 0x127c04381ad0352 0x31400284d10976 0x21e3818493151e 0x3a4064c0af0195) (w 0x30540cf80cb815e 0x9b456a814d15ea 0x21c18580d51492 0x2a3c0028039018a)))) (q (q (q (w 0x124c381837b09a2 0x1ce03280730976 0x293c45485dd025d 0x7ac043c49702ae) (w 0x13f2032c06500e6 0x1ce14c851f1166 0xd5205ec3f30179 0x31600482e100ba)) (q (w 0x19a06ac8170dad 0x2a1c22240e987e6 0x236435d8675013a 0x146c074415b800a) (w 0x19d40ea815a81d3 0x19620adc0050f9e 0x21f444a869f0202 0x66653f81be8203))) (q (q (w 0x6b657e8adb0d9d 0x24c20ecc07300c9 0x9cc01782078266 0x764109c20d154e) (w 0x76603282990a3e 0x2dba110c5730009 0x2117c0550192 0x27413182650506)) (q (w 0x1f640e581150d62 0x214c2cc81b5039e 0x39c5be85750af2 0x12643c286d100aa) (w 0x60411084bb0c96 0x1eac3d487370f4a 0x3ac0ec80050072 0x93c4f6400180ca)))))) (q (q (q (q (q (w 0xa6416882cf091e 0xaac57a41cb8ac6 0x71c3ec82d103ea 0x2e4c3c241cf8ac6) (w 0x24cc57a41d98932 0x2c1407681f50d62 0x20542cd887503b2 0x1a3c3c28055039e)) (q (w 0x1b4455f864b0932 0x1eac3d487370f5e 0x158c0e580050072 0x1ca000c0650002) (w 0x408c8065100e 0xaac05e873480e7 0x197c52487330d82 0x1cf439d86c50d4a))) (q (q (w 0x28cc6048444817b 0x7544bc41cf945a 0xc7c2828ba10d72 0x28b40c08c2902b6) (w 0x2f458a815b800a 0x3ac2188bbd1546 0x19408d87f10232 0x18a20ecc0730002)) (q (w 0xf341e4809b0626 0x1ccc360873507e6 0x1b1435286830cbe 0x88628d873d0e76) (w 0xc5c36783f30791 0x2a342e988450626 0x28b428d86d90d9a 0x47c334424f8236)))) (q (q (q (w 0xc4099411f95b6 0x1e72132c3cd0792 0x93c0e7822f023e 0x12ec08c80eb0302) (w 0x186a08fc11b145a 0x120422c81250b16 0x28bc25281b70026 0x1664449817f062a)) (q (w 0x2c4c009c6291172 0x2bc2bc81d506d2 0x1e2c36b86950cde 0x1e6c5f487c50f92) (w 0x28b411080e9023e 0x140ec851b133a 0x3ac08c811b00e6 0x1ce00080650a52))) (q (q (w 0x23140f784090179 0x2f652482ab05a2 0xb4208fc10102b5 0x49620482ad118a) (w 0x2c520adc2ab1659 0x494391815b023e 0x10c45de8aa3017a 0x1cc0e585630002)) (q (w 0xce448240bd80ca 0x1024156842b0a86 0x7d40ad8a48823f 0x1ce4398811f0442) (w 0x47e28d899d0ac6 0x1b3c1b483171089 0x1b6436686590ba6 0x2b6c2224125945a))))) (q (q (q (q (w 0x28b40c081250c86 0x2c4c0098578824b 0x2fa43218adb06d2 0x1b5c34a866f0f36) (w 0x4943e287c90f16 0x47c29480e90202 0x1cc0e58005145a 0x2f428d8001133a)) (q (w 0x5442a1401380ca 0x1024156842b05a2 0x3b40648adc824b 0x2b445258c1500aa) (w 0x56c56a8ad90892 0x494074801303ea 0x12ec28d899d023e 0x158c0e58005017a))) (q (q (w 0x6032800100e6 0x4e24d864b158d 0x2bea000c0650002 0x124c00280390c96) (w 0x1152039c0650002 0x15e42cc81b9029e 0x124c0c08c2915ba 0x46c0d48b15161e)) (q (w 0x20bc07580730232 0x21ec002864b0862 0x1ce03280010926 0x2bd40a6885b13d5) (w 0xe40398563112e 0x124c3258913000a 0x1c0c588845f087e 0x1152039c00100ca)))) (q (q (q (w 0x192c218807302ae 0x603280010926 0x29c2039c1871729 0x82452240bd85d2) (w 0x3a60ab823b0422 0x47e1d186450d8d 0x1e403a80370241 0x6cc5cd81b8824b)) (q (w 0x1cb40888682829b 0x56e41d881882a3 0x2b320d4c0b70b81 0x72e28f82750542) (w 0x72e0e581891599 0x9cc0be827911a5 0x165416141cf84ee 0x8862df880a83b3))) (q (q (w 0x882127c2471745 0x108c47085ff0a1e 0x2f5c363422183a6 0xf0c1d0831c84db) (w 0x12741aa4283878a 0x22c09f8258854b 0x1a7a045c0bd15c2 0x2f6136810b01fe)) (q (w 0x9663a480ff0d99 0x180a136c3ff0799 0x2c7a154c6e901fe 0xcc31842ad8b7e) (w 0xb1e140850c856f 0x14ec5a942c987b2 0xc561b3865e8607 0xc7636b81650d99))))))) (q (q (q (q (q (q (w 0x1d42136c51d04d9 0xd4218fc6d501fe 0x1ca197c4950702 0x1ce0e181c502e2) (w 0x136a1a8c51d0b21 0xb41a9437b89e6 0xfbe0e385dc870b 0xd3a1f8c3230791)) (q (w 0x36c08e43f585c2 0x10fc22084b0880f 0x10be24884b48853 0x10d619180bb079d) (w 0x10e640581d310bd 0x24da224c99f0acd 0x74c25143f187e2 0x116e0be854c88b3))) (q (q (w 0xecc3df877d05f5 0xccc383446b876a 0x13c4b0447f91ee 0x148417a8936891f) (w 0x13560968454895b 0x1842271cbb304c5 0xa4447644f383b6 0x1a9439d873d0e86)) (q (w 0x13761d584dc89fb 0x13ca29dc9ab11e5 0x156c15f44f38522 0x15662d580048a9b) (w 0x157634181030d49 0x1f2c3c981650f45 0x159e41287a28acb 0x19e2066c0cd0f35)))) (q (q (q (w 0x6044224107820e 0xf0c0664573862e 0x15fe439888d0aca 0x160a2c5ca850969) (w 0x65421d85e302c2 0xe841cd8a0b0436 0x1e2a0cac2c10a5e 0x6043f0879b16de)) (q (w 0x160e16185550b6a 0x1d4c3a485110eb5 0x16363aa86a70e96 0x1b5c34f85110db1) (w 0x6522c8c6cf0d9a 0x15fc1308127010a 0x21cc42988a504c6 0x2162ba87e10b6a))) (q (q (w 0x18ec3718aeb0de9 0x229446741278c06 0x1f842da857510e6 0x604044879a832b) (w 0x1a32044cadb000a 0x22f434a868b0a22 0x1eca288c59101da 0x15fe3cc878915d6)) (q (w 0x19da1e1c0af0785 0x7ec2174595809a 0x2c14368430b8616 0x1e12217cc350d1e) (w 0x3fc3a9425984b2 0x3fc3a545a18f52 0xcdc26e88668b5b 0x2ab400389db0cca))))) (q (q (q (q (w 0x124452881770616 0xf5c08a84b3121a 0x146c2a381fb1266 0x310440f86508617) (w 0x1b343c187490502 0x261c42b88ec87af 0x1ea457286d10502 0x12463a687ab0f2a)) (q (w 0x1b5a26ec5ad0d9d 0x248400245a18b42 0x204c5b78473008e 0x26c42be86150cd6) (w 0x261c05785f10bda 0x1ea457286d108f2 0x23b22d6c7ab0f2a 0x191c25285c19356))) (q (q (w 0x122ebc4790c4a 0x23744768a950e16 0x213430a86470bae 0x1b4423c89870bda) (w 0x1eac3ca87a915ca 0x1b6407c86968baf 0x2134439846c8bc7 0x235c50485b50b6e)) (q (w 0x1a2c05682471766 0xed41d982810f22 0x1e4c3c487830e92 0x11b61e987850f16) (w 0x266400281ed0cc1 0x282c35386c7136e 0xb0a300cafd038e 0x180435e875b04fe)))) (q (q (q (w 0x17c42df857d0abe 0x18060e38afd02ca 0x266400281ed0cd1 0x2b6c14081950b06) (w 0x71c36787a30e96 0x140f6866e8c27 0xa040ca85831332 0x180436b87cb0ea6)) (q (w 0x2b40e3861315fa 0x10941d984290e3e 0x16fc505419587a6 0x261c38f85f1038e) (w 0x1d3457286d1066e 0x103c3d887950f52 0xe942a383d3032a 0x28222c1c51b08da))) (q (q (w 0x91c357893b1092 0x1e8434680ad08f2 0x1e643d1879d0e96 0x184e57585908c03) (w 0x184c056857f0da9 0x91c5a0457f87a6 0x1a7436f80ad114a 0x15fc3e1875b0fae)) (q (w 0xf4c30083d3062e 0x2b6c04282848aff 0x1b5c3e58753015a 0xed41d9857f0f66) (w 0x21628d84bb07a6 0x214248c4910f61 0x146c1e9846d0b06 0x1a2c08186ac810b)))))) (q (q (q (q (q (w 0x1e243a483b3015a 0x1d44056457f8f0a 0x2bf431945838b1a 0x3c43574601862e) (w 0x184e45286010d9e 0x1a9c34280ed0d8d 0x184e0c0861281db 0x184c36b80f10d69)) (q (w 0x4040f6800501da 0xecc214871f015a 0x12309c3d3084a 0x1c7c31981ed0302) (w 0x182419b8281015e 0x1ea43a68ae50da2 0x184c20787b10f2a 0x184e2bf83a507a6))) (q (q (w 0x164430dc0f70cf1 0x1a4a288ca650a22 0x144405686d501ee 0x184c24883b30b06) (w 0x146c2a383d3010a 0x2941448632810b 0xed40004491862e 0x214c43980888a23)) (q (w 0x2b6c2ba84450ade 0x140cf81a515ba 0x2b40e381fb03d6 0xecc21384290e3e) (w 0x146c2a384bb084a 0x22624f80850a46 0x2bc3358b5b0be1 0x2b94368830b130e)))) (q (q (q (w 0x104c3ca87850f52 0x21428d83d30112 0x1ec42d687848113 0x151c1e980890a22) (w 0x402044c0850a36 0x10a438f80ad03f6 0x4062a384250766 0x404209830b085d)) (q (w 0x175c3c241018a36 0x3ac08085110f62 0x146c1e980850112 0x22602483bc810b) (w 0x11cc24182430d39 0x194c162856504ba 0x9f413d85bf109a 0x107c48b85ff0bea))) (q (q (w 0x6120cfc70d0f96 0x69604a875506ca 0x1ed41d0847d10d9 0x2d8429881610e02) (w 0xa0410d8a0911da 0x23b423c86ec8437 0xf040d2821b0eaa 0x17fc2df8165062e)) (q (w 0x21cc2fa8653109a 0x3320d2c41f0bee 0x193a10dc74b0502 0x86c1b2825d93a2) (w 0x96404a430b8f3a 0x106c3c987830e92 0x1d4c5b586c6812b 0x16fc4268a0b0e96))))) (q (q (q (q (w 0x47c20f85ff0bea 0xe8628d81c7012a 0x1b7c18b80ff033d 0xe843e587a30eb6) (w 0x127c38f81c7012a 0xcdc196854707a6 0x2141d2841b081e 0x9641eb40958a36)) (q (w 0xb24363419f8f26 0x213418b81a5130e 0x1b5a12cc41f0bea 0x17fc2be82590fd2) (w 0x9744764259883e 0xa0407f86d906ca 0x461b2801084bb 0xc5c12e87550d8e))) (q (q (w 0x106c18582590b42 0x1b7c18b801084b3 0x463e587a30fa2 0xf4c04a819f04b2) (w 0x21420d851b0976 0x2b6412a8790812b 0x6142518c490a16 0xb3c1688171038e)) (q (w 0x21cc620852b04f2 0x107c2fc85f71172 0x1e2c3c68793178e 0xbdc1778088833f) (w 0x21420d840f066e 0x27e2044c3a50a36 0x22e42528255838e 0x4542fc8627077a)))) (q (q (q (w 0xf4c0cf841f01a2 0x106c20782ef0826 0x1e343c98bc7074a 0x67c07c868a833f) (w 0x2dac36c419f8d9a 0x1bb40b242598f3a 0x976329884d062e 0x454313825511e5)) (q (w 0x9562fc88b901a2 0x23b412a83650a75 0x17d4426800104b2 0x17dc43985f91172) (w 0x1da12ac3d3083e 0x19bc03bc1e9022a 0x204c4cc8005008e 0x1b5c3cd80af16de))) (q (q (w 0x107c2ff857d04aa 0x170447941e987a6 0x17e42fb88b910e6 0x3ac2f18365083a) (w 0x1b5c07c869484ab 0x441e981e904aa 0xcfc04a8089033e 0x106c209840f066e)) (q (w 0xe9428d83d3010a 0x240c2f482c48023 0x1a0c2ae86a5048e 0x1ce41da80ad0e82) (w 0x12418683bc810b 0x1c7c18681c7010a 0x23fc1d285471286 0x1ccc39d87350e72))))))))) (q (q (q (q (q (q (q (q (w 0x1b1428d87430e5a 0x240a042c5230022 0x1cec35284fd10ae 0x116c0e040898e86) (w 0x1402385f5038e 0x2e6449e8a7d030a 0x2aac39b80ff06ca 0x21439e84790112)) (q (w 0x151c1e9872d0d8a 0xc5c28d87430e72 0x44399873b0e6a 0x2b407740858a46) (w 0x1ce447f8943061a 0xc64445841e8113 0x1402680890e6e 0x1c7c0fd81eb0cbe))) (q (q (w 0x146c2a383d30202 0x1cd418b873911fe 0x1ccc04286c50e76 0x197a044c0110a46) (w 0x300c026800500ee 0x1cdc19f893d008e 0x1cf42888413081e 0xc5c04286c50112)) (q (w 0x1cd4399873b11fe 0xf4c1d280110e72 0x1d1a008c5230a36 0x1b2c093807781ee) (w 0xed434480090002 0xbb41758731081e 0xf4c28d85230022 0x1522042c7030023)))) (q (q (q (w 0x1242044c18115de 0x124c52840958302 0x4060c0860081df 0x2b9c5b7820516fd) (w 0x1b5c35a805501e2 0x103a080c2810202 0x11d2093c2ef05e2 0xc5c0c0838712de)) (q (w 0x10820c2c6530b52 0x67e1b3804f0596 0x1e520e0c5eb1331 0x1f845b741e989ba) (w 0x266212ac0050b6a 0x58a164c367108e 0xa046204163885a 0x21bc00242cb8e92))) (q (q (w 0x107a080c10105a3 0x1e14366868b01f2 0x23b40c286468633 0x9741b2897c865b) (w 0x1d543a9874d08f2 0x131a12ec2810e92 0x194c45c846f12e2 0x23b423c86470c9a)) (q (w 0x215c0b243a1862e 0x29b436c416591da 0x10962bf846c87af 0x109424986130329) (w 0x4042c641958836 0x4421283d3032a 0x1c0c10d41018836 0x40c49c85b710e6))))) (q (q (q (q (w 0x1a343a586af048e 0x441e981010f42 0x22b45554101876a 0x186a080c0110202) (w 0x1444080419581e2 0x86e1d283bc8203 0x266a093c101024e 0x1d2434582cb0222)) (q (w 0x1ffc3d542cb8f0a 0x1eac19687a8884b 0x614607807c865b 0x20fa0d2c4bb034a) (w 0xd943a981d30222 0xcb40d287c50d2a 0xc2c3ca41a584ba 0x9740d282d084bb))) (q (q (w 0x49c28480490596 0xcdc17b801107a6 0x49e08083a5081e 0x23720d2c9830dad) (w 0x21bc0248005084a 0x17b430a80010f52 0xc5c1e986d1130e 0x443ca87850f52)) (q (w 0xe94207833705ee 0xb2e24d800484bb 0x4412e803905a1 0x1e72080c1270202) (w 0x1f12093c78306ca 0xc5c49f425984b2 0x16d4426856484bb 0x229412381030582)))) (q (q (q (w 0xc2e2b386bd07a6 0x1a7418580010eb5 0x1f0c1da8aab0fae 0x3e44ac430b8202) (w 0xc5c1e986df130e 0x1a743c987a30f96 0x406080830b0f62 0x1d3435880f10da1)) (q (w 0xf0c0d240bd817a 0xc2e0f681c2834b 0x1b62196c2ef0ee1 0x269222dc6cd06ca) (w 0x2cc0588a3b0ba2 0x1b5c18e8317068e 0xd940d282dd0d7e 0x2ce5e787488163))) (q (q (w 0x1f920d2c8610e31 0x1d4c35a87c503a6 0x69419683bc863b 0xe94080825b0022) (w 0x1b4407b822e868f 0x12ec3d4889f000a 0x102c186868f0f0a 0xd1c20487a70e9a)) (q (w 0x2e8c002446d8202 0x444123889f083e 0x1d243c8878d0d16 0x2dbc058825888e7) (w 0x17d42be8889109a 0xf4c322841f0bfe 0xc5c51f893c8163 0x1405887530eaa)))))) (q (q (q (q (q (w 0xbfc1868473113e 0x2141d283d3077a 0x11b408083470812 0x2e9444f80048163) (w 0xc3426e868d048e 0x1d2c3ca879d0816 0x2c43cc87830f42 0xf4c04283470812)) (q (w 0xb42058c0010202 0x2b9405286330302 0x9661da87a90d62 0x104419e8337132d) (w 0xbfe05883b5074a 0x17d42af818509c5 0x1f20c2c1810bfe 0x107c20e80b306ca))) (q (q (w 0xb440c2831c80fb 0x9e412c82ff00fa 0xed427783a51432 0xf4c00881010162) (w 0x30ec0c2841e80fb 0x2944d440b38f16 0x6162fa81850d6a 0x107c20e83651879)) (q (w 0x2ba416881850166 0x9e41e9825900fa 0x40427783a51432 0x1f600880b1076a) (w 0x74c059c2110009 0x269c11e82ff0f3a 0x107c0e385ff0b7e 0x9e41e9874b122e)))) (q (q (q (w 0x40427783a51432 0x1a3435781050022 0x2c41da807d0f2a 0x95c2328972820b) (w 0x2ba45f982ab182a 0x4450c807d020a 0x2c427783b5074a 0x22b4205407d8202)) (q (w 0xedc080801100fa 0x9fc130407d8162 0xb3c2ba874710a6 0x109c11a86891236) (w 0x105c20886370a72 0x81400482eb05da 0x2c63b186cb015e 0xbb447583b5081d))) (q (q (w 0x10241de410185d6 0x135c058810109de 0xb8c17482ed09be 0x97203ec01100fa) (w 0x191c329898b085a 0x1d0c396873d09fa 0x16da058c7330e76 0x91c49c810194d2)) (q (w 0x4163e786b70d2e 0x4140e981010585 0x1b7c5a88c308203 0x4163c986bd0f96) (w 0x1a9c363809f02c9 0x4043a487550ea6 0x24ac1394101820a 0x8340808279154e))))) (q (q (q (q (w 0x1f4058886f002a 0x214535801107a6 0x40c34f40b18826 0x3b607681950cf6) (w 0x2e243c940b18162 0x104c1d780b08203 0x2c7c43780148163 0x19442df841314d6)) (q (w 0x1e8c3578291019a 0x563ce83d30e96 0x21400a80f10d9d 0x2c43a586af0022) (w 0xda4279401580ca 0x104c1da801480cb 0x2c618b819e802b 0x41624981411535))) (q (q (w 0x8340e7809b0381 0x1d3433586d103a2 0x59651687850f52 0x1d243a980b10cc1) (w 0x7cc0fc8a488163 0x2a9c49584be830b 0x65413c850c832b 0x185a0cfc7350f42)) (q (w 0x9720e0c36513a2 0x2aac39b81c102c6 0x1ccc39d87430e7a 0x2aaa0b1c3d30e72) (w 0x5c0ca41c1887a 0x7060e081cf8b4a 0x28b40b288d30161 0x231c002848b0c12)))) (q (q (q (w 0x2ab431a817502fa 0x34409989f10a9e 0x9e4067829b053e 0xf4c4a681950896) (w 0x2140b181c110de 0x73c008807d002a 0x5403e801102c6 0xaf447940cf810a)) (q (w 0x194c41d862514fa 0x2e32068c3650c2e 0x9c20b1c49b02a6 0x5964f2881b025e) (w 0x21ba0e0c49b0a2d 0x34430841cf8022 0x1412e81d306ca 0x1d0c396873d0e6e))) (q (q (w 0x654068c7330e76 0x33c1da81cf085a 0xf4c03e80850022 0x95e21287b083e7) (w 0x83456481550475 0x7cc14f829b155a 0x541da842d01a2 0x33c1e9807d010a)) (q (w 0x5445cc40d1839e 0x1cf439b800508f2 0x1ccc39d87430e5a 0x108442e80b083e7) (w 0x34449881f28163 0xf4c06783b5039e 0x2aaa067c08500fa 0x13740cf40d18f32))))))) (q (q (q (q (q (q (w 0x1e8c1e980d10f2a 0x10b447e40d18e96 0x54c0e08653037e 0x184460a8647038e) (w 0x9e414d829f019a 0x1e6c23c849b02ca 0x2e62066c79d06ca 0x1e54066871b09ba)) (q (w 0x1e7423c80d1076a 0x1e8c39a874b0f36 0x441e980cf0f06 0x336042801500fa) (w 0x300c49e40cf8002 0xc5c43780050e66 0x1ccc39d873d0e6e 0x54e14b819481a3))) (q (q (w 0x3461da83d301a2 0x33c06881530e69 0x5403e8011019a 0x62c0974015810a) (w 0xbdc17c840e810b 0x33e1d5844e819b 0x2812068cba505a1 0x2e9c3a94153881a)) (q (w 0x76c45541658d4e 0x3fc36e419f809a 0xc5c4c741cf8f5e 0x19ac36086d083e7) (w 0x1e5435887a90f56 0x5960b2874a84b3 0x189c48b80b10e95 0x1ec12c848b13a6)))) (q (q (q (w 0x694196821a80f7 0x342058c0150022 0x1cf43418151048e 0x1cdc39687410e06) (w 0xf4c39980b10812 0x2c600a807d0022 0x3462d284430e31 0x54068843d0e31)) (q (w 0x93c18c40d18162 0x1d243c8878d0d16 0x12fc0178aa6834b 0x48403d81a48437) (w 0x27c40b88175017a 0xa7415084d9000e 0x1410d82790a72 0x541e9886f0116))) (q (q (w 0xcdc17b894d041a 0x25940678411067e 0x1ee00880b101a2 0x2c403d82a30329) (w 0x1ee00080150022 0x1cf42ff82790559 0xe94381841f1432 0x441e9886f000a)) (q (w 0x42c00a807b09de 0x1f439687370d4a 0x1ec0a9807b076a 0x4603e8739002a) (w 0x2922045c4ef089d 0xa9c1558005011e 0x1cdc19e88a30072 0x1ce40088719140a))))) (q (q (q (q (w 0x1f400a807b0116 0x1cc417189308023 0x1b72008c07d0022 0x82c6254015841e) (w 0x1f643288e280f7 0x22e07187e91605 0xe9a058c04d01cd 0x1f3439387c703aa)) (q (w 0x18c249849b0932 0x34628f87d4819f 0x42e02681db1065 0x54e3bc87bb1555) (w 0x6962de883b0fe9 0x108a107c3670845 0x2822127c3650bfe 0x2ca12cc8130fc6))) (q (q (w 0x2ca14bc23d038e 0xb02059c1c703aa 0xa5e1618b1f052e 0x71c2d580471155) (w 0x55c30f85dd0316 0x91c2e780050936 0x1d5c07d87d30d32 0x2e8436d83b50002)) (q (w 0x24240cc429b876a 0x141088157055b 0x33c16288c1038e 0x15e43f085990b6a) (w 0x1cfc36d80fb0ef2 0x43ab8699048e 0x23d2067c3b50fa6 0x11c3cf82bd864a)))) (q (q (q (w 0x39c3f4861f0f1e 0xa6c39f80cf0162 0x43ab8ba101f6 0x27f2067c6db076a) (w 0x207214dc09d1706 0x11c02a878f0932 0xc3602c835285ff 0x45c011826f114d)) (q (w 0x1e613c807900ea 0x23a41378117114d 0x9e403c80210052 0xe341c782c102da) (w 0x1f840be87cd0b6a 0x39c5be81c703a6 0x8e430f82ff1186 0x53c0ab81550e4e))) (q (q (w 0x91c36d80f7019e 0x1f4c00087570d32 0x3444534079876a 0x34635c82c11272) (w 0x2743cf85250e7d 0x16d43f080e51372 0x1b6c07b86b901a2 0x1f4c0008757048e)) (q (w 0x54c4f540d1876a 0x1eec38180d1022e 0x5b634c80cf0ef2 0x33c08b81530855) (w 0x3dc40582d082a7 0x43ab82470db6 0x34441883b50fa6 0x1b6c34c80f702a6)))))) (q (q (q (q (q (w 0x1f341da80010eae 0xebc1c540d182da 0x33c3bc87bb01a2 0x54e24d807081a3) (w 0x1e406882ff000a 0x1e3a03cc0cf0db6 0x33e023805506a6 0x3ac28c84570d45)) (q (w 0x167c36182e50452 0x3a411d81c71482 0x1de43dd81570422 0x1e43d68039000a) (w 0x1d5a068c75704a2 0x34606880e98002 0x7ac07482510421 0xe400280d10f9a))) (q (q (w 0x1e43d687790eae 0x3a6198839081a3 0x28ea0b6c3d311d9 0xcc47a42299122) (w 0x2e605c8ab685ff 0x1eb436d811f1155 0xaee06882bb00f2 0x12c18ccb6901cd)) (q (w 0x9342d18a92863b 0x1eb407f86da865b 0x25121a3c0d100f2 0xe9e5c9839186ca) (w 0x2a8a0d9c15d0365 0x1de43dd8431140a 0x1c9c36d80550f1e 0x1e3c1c08375158e)))) (q (q (q (w 0x1b6c563872700aa 0xdd424c80ce86eb 0x2b1c39380550f1e 0xd5c21140cf8db6) (w 0x1eb402c849906a6 0x1f842fa861f00f2 0x1b6c1a380cf01ce 0x25c10e896c86eb)) (q (w 0x161c1238b390576 0x2b1c39380d10e0a 0x1f842da85770ad6 0xd1c06786db01ce) (w 0x1ee403c87ad0d32 0x1ae405b826c81a3 0xf541f387d50f3e 0x107c06885c9166e))) (q (q (w 0x1e3c211835f06b2 0x1eb43bb87b906ea 0x1f842fa861f00f2 0x1b6c1a380cf01ce) (w 0x34624a889a819f 0x1eb421183570306 0x39c3f085f500f2 0x1c9c06786730096)) (q (w 0x60e36d8347158e 0x17d403c84150f59 0x19cc02580e70fc2 0xd1c5638727019e) (w 0x60c3e640798db6 0x124c4a0407980f2 0x60e3f08b92819f 0x33a10ec4870621))))) (q (q (q (q (w 0x120215dc997034e 0x1542188c1811416 0x59c21b43478a0e 0xd6628f854282cf) (w 0x24a0d9c1b311cd 0x9406d83a9044e 0x89e05a827504e6 0xdd61ed81d3122d)) (q (w 0xa921e0c3d90781 0x9e40b643e78652 0x1ea459a86d082db 0x16c01a440f8cd6) (w 0xd61928957056e 0x2eda15bc51d126d 0x280a208c45d0926 0x1db44094417890e))) (q (q (w 0xfdc569441d815e 0x10de42a8262884f 0x22e142808b0e69 0x107a142c1d31391) (w 0x124c25b444b87b2 0x8ac428446d88c2 0x202c02a894888e7 0x13e4537447d83a6)) (q (w 0x14045494481828e 0x9cc37582708907 0x38c2b4809684e7 0x172a03fc39b00fe) (w 0x1a8204bc36106b6 0xa845e6439b81e2 0x2d431144bf853a 0x295c0d18bcc898f)))) (q (q (q (w 0x126c26bc22b037e 0x151c014827689bb 0x5c40c585dd037a 0x126c0978a56837b) (w 0x8dc11a81bd0eea 0x15c10141bd979a 0x9de0c585dd038a 0x4fc0c5802904dd)) (q (w 0x8ae11582350eea 0x62c13b85470445 0x151c0e244e38286 0x8ac271812f0446) (w 0x8dc3ba81bd0496 0x131c01480be837b 0x149403984d704de 0x8d411b87b70a8e))) (q (q (w 0x1ce0de8187028e 0x61c03984dd04e1 0x1ce11b8235037a 0x55c03989f102a5) (w 0x1e74057873c80e7 0x61e1d1874c817f 0x944172809105a5 0x2bc404e8b488123)) (q (w 0x7161838394837b 0xb6c16f846f0edd 0x8ae2ad89748447 0x2c7a11bc5b5163d) (w 0x1541a6422b8456 0x76c3f389988497 0x42e07d810a860f 0x174014891100e1)))))))) (q (q (q (q (q (q (w 0x13a4558819d1572 0x8e4104820d0cca 0x2d9a02ec235116a 0x8e4106805d08ca) (w 0x1b34032865880bb 0x1b1c36f869f0dae 0x129c3138a9480cb 0x19407385791172)) (q (w 0x149406984571176 0x1cc4b481231472 0x120c13b81c70346 0x24023849b0422) (w 0x182402d80210052 0x824106816300ae 0x17602e8239046a 0x172032c1e10cc9))) (q (q (w 0x126c030405d876a 0x206c11c88a90932 0x34e01c86f880c3 0x3e41d34163876a) (w 0x1b8c24d86f90b4e 0x22a433f846b0c46 0x1424301841111ea 0xbac17082ed0472)) (q (w 0xb4a030c0611036 0x3dc0c340f99572 0x47e08f868f0da2 0x3e6075842f01f2) (w 0x61e161884916c1 0xee2108c1d311e5 0xa8451542779342 0x28a21cac4050a3e)))) (q (q (q (w 0x83421883a38926 0x62c2d543b98472 0x7040e5418b80c2 0x10c40c5802900ba) (w 0x83411a88b500c2 0xd044c9405d800a 0x2d41ac80d904ea 0x18428f80ed0812)) (q (w 0x8d407582cf0772 0x36401f8a048317 0x3b400480b5015a 0x8340c5872508c6) (w 0xb3c45a80610412 0x22d407c823501d6 0x1034113403f846a 0x147c45a8009140a))) (q (q (w 0x62e2898b6681f3 0xbd428f83fb1432 0x7040c585408383 0x62e28f8009140a) (w 0x1b643e28c450f39 0x1ea462287948383 0x7060e0865d0da2 0x15436c865d0da1)) (q (w 0x3e40c541c18382 0x22d40308239041a 0x151c55b40f9846a 0x8e40b98bdd08aa) (w 0x8d41068725116a 0x62e03080b50412 0x19920d7c189035d 0x62c0d7822788ca))))) (q (q (q (q (w 0xcfc19e85fd0826 0x1840048a050666 0x82411a8725116a 0x62e10680f90862) (w 0x82406d83a90125 0x82411a8ac28127 0x1282167c20d01f2 0x2f1c01c85791172)) (q (w 0x1e343c9878501c6 0xb54245433d8d9a 0x71c16681af0242 0x8c45d833d0382) (w 0x9d404d80290176 0x62422b84550a8e 0x24a0d7c4310e4a 0x19940d780b5007a))) (q (q (w 0x824106818b059e 0x22d41dc80610472 0x3e401f805d046a 0x1f440e9875a807b) (w 0x24e51e878c807f 0x104a01ec3b50079 0x11940e58b790bfa 0x146450283b50666)) (q (w 0x3e645a80091402 0x22d400484351409 0x1b445cf86c68317 0x1e720d7c6d90d9a) (w 0x7063d586b701e6 0x74c41989171645 0x28fc0b28748859b 0x2f40d781c1059a)))) (q (q (q (w 0x3e40c588bb04f2 0xf4134826b04ce 0x115c03083b900ba 0x82411a820d0e4a) (w 0x594487822682cb 0x9ac13388b50e4a 0x82411a803d04d2 0x8dc3a64165841a)) (q (w 0x6be5c983a70fc2 0x1ab43c280f30f05 0x1b3a079c1c1035e 0x1b44363869f06ea) (w 0xa6405e80f30db2 0x3e40c5827902ca 0xf4134826b04ce 0x8d403083b900ba))) (q (q (w 0x2b0c55b405d841a 0x22d4104805d0546 0xf4133826904d6 0xf61da820d046a) (w 0x92a02ec5150da1 0x1e9a030cb931122 0x2a543d540f3863e 0xc2407440f98c4e)) (q (w 0x10c411c8a5281d3 0x1ea201ec03d041a 0xf640f9416581c2 0x1e1404a86b08317) (w 0x1cdc3ca87a90f62 0xfd43af40959176 0x2bc06480e4835f 0x7ce1298aa88383)))))) (q (q (q (q (w 0x2f4a104c30502cd 0x10443ba4227849a 0xb9414c8090846f 0x8e624e887a8123) (w 0x412881dd141d 0x78c03d8152849b 0x429e82510a12 0x78e1268157141e)) (q (w 0x283a126c00104a2 0xb841aa426784a2 0xd54198835284d3 0x94445a8a1c859b) (w 0x1b42167c00104d2 0xed43d587d91162 0x9440aa89bf01d6 0xe416ac047029e))) (q (q (w 0x1a41724305800a 0x46c37c430993f2 0xfd409f431f8072 0x1418f890d00d6) (w 0x1264167830500b2 0x68c544406b8002 0x1ac18f81f505a6 0xb3c18280590612)) (q (w 0x412888b50932 0x1640b1406b800a 0x281417a847a827f 0x94445a81630012) (w 0x68c03d413f827e 0x7d417282d3187e 0x58e29e82510a12 0x1cdc13c83870f51)))) (q (q (w 0x4fe09f800083eb 0xb3e28d84ef0e41 0x1ea40c0831d0da1 0x1cdc33587ab0fb2) (w 0x4fc01c80eb0a22 0x95c32d4305800a 0x81401c81f50f62 0xed400082790a7a)) (w 0x5cc28c897309c2 0xb9416989bf187e 0x944035813f060a 0x35c0050002))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2031809),(1,4427691501835755520039),(2,1425454),(3,1026919682631073931),(5,810742502202146832),(6,1139548160852860958),(7,11143157505202449629224),(8,133605495619790),(9,2072751),(10,623996741465626865880520867872),(11,136355885326525),(14,20771479611373918284407259527203119136),(26,71939166877837254370361483),(28,12952805423),(30,16711639219),(31,9298239982621621100591),(34,626473225306158197038409457805),(36,9298280541963283046608),(46,1135030266030170142),(48,2914918868504595922975),(50,72846193157825370428661928),(51,1126020867820044444),(53,1080977722975928494),(56,16242294950),(57,131953946124400),(59,878307482668359705),(60,1982578),(61,8965946380572113043576),(62,1126020316453617820),(63,6855736721753726293639469788774425),(64,6368958896100940945220405467365416),(65,941305650582118426),(66,106665178685611),(67,16174678191),(68,1126032405174902827),(69,10552519497145680920607),(70,15571108009),(71,106665581338793),(72,136902151200928),(73,8855365002462174257199),(74,623989487689438337708596133935),(75,123314603015258981840576578),(76,136904365957321),(81,34156139369243293977493518),(83,123615100291544634567647238),(84,122407096840658888262115334),(85,11806479223652350337056),(86,8412728729037172129949),(88,1288072926284996625),(89,873799490363334673),(92,75566276427603069115891869),(94,123158188490785),(95,8855419042361449373723),(98,1071970523855306896),(99,2213875024314985848846),(100,710612040883680386502258581518),(101,34458333872108710161276942),(102,1135033015212941530),(103,136905372598448),(104,1085481873298538640),(105,123158255452207),(106,11142671185711993176078),(111,9335174031210213761218),(112,264946674421302465400494309390),(116,8855486617253091852491),(118,12886179873),(119,1135039612819210412),(121,125909115338785),(124,1080987069696835665),(128,9298086840439994327101),(130,138554639777961),(131,702597278212489233),(132,1139547611097038878),(133,4169319980767075622929),(143,15033958433),(146,554660008826812761434901012616),(147,8855419053355559501905),(148,492781045625923436016862688574027442896910),(149,23757471843),(150,13020487818),(151,13020520586),(152,138005152481459),(153,1859722),(154,13578425000094364835885),(155,18943669321190374361728578988364128290),(156,14905419600110310195234),(157,8892357587952331268290),(158,13020536970),(166,91281500304216125042147366),(168,864793389546553377),(169,16241778854),(173,1932106369059119136),(177,9187347845701161975953),(178,4543497463211531199063537001644046),(179,36271648728984866989113378),(181,9335174027362191507637),(182,14020520895449146466411),(188,8597119583838905966732),(193,1860030079967690783),(194,8892168412026620747834),(195,309520072249192106574746091552),(197,37782879903088132489469969),(198,102266259734699),(199,95669055742090),(200,102266125508746),(201,8892357580805304238225),(202,1126033510526058683),(204,8781487945385206186150),(205,9298280542513307066548),(207,34155069282441684547002385),(210,1445708812069117983),(212,75566276427611317466275979),(214,119857236893723),(215,130855843946574),(217,6125535305539773151177804836323362),(222,4611951758295274070030),(224,282282671080314553641247957006),(226,1080987069898653840),(229,9335079424827686338699),(231,1117015860943790113),(235,123616834470152191827386402),(236,19647258394225192691089440),(241,12953518255),(244,1008926176184057889),(249,136905506644137),(259,16308985994),(260,36271648769517263635447842),(263,1585320400450224145),(264,111225787599529898595065903),(265,137455262466235),(268,136905372827824),(269,1126033510123397259),(270,9335137999663073304749),(271,4169432588349073522705),(272,36574175444396339576037408),(273,24294293571),(274,3579082724899234775071),(275,136905507086517),(276,10588940058398791647246),(277,279807093454649707523289243680),(279,282282671080404632231871774751),(281,1071982069868519566),(283,16711704688),(284,139102113980591),(288,67132504457827065467285634022837059613),(292,74957828291418468139728920),(293,12322780866295170981919),(294,1581231),(295,1945617167941230624),(298,97022716900882642953830431),(299,1135039062525976672),(300,309512515282083774287235506190),(302,109412398870107956041179215),(306,137454188986587),(307,136902151110831),(308,130855776837774),(310,139102919041178),(313,9224218816401005461676),(315,9187505493130475708561),(321,470970237928200221631537325737655631298570),(322,34155991687204313848209440),(323,343045835697089763404560875736398035132430),(326,616566981956874076480680189984),(331,11806789967628592447520),(333,160950038533970314825782403086),(338,113813010899086),(340,105562378084385),(342,614090197656203182337657528486),(343,9335178535359059763357),(347,1139531666702319820),(349,136905372598445),(350,120410415939723),(355,37783396411922745173434400),(356,29319845682366284873023505),(357,1957934),(358,130855776919694),(359,9335174031211018813617),(360,2048046),(362,5050914260865213933618637958807599),(370,136902151209120),(371,16175030459),(382,16980517051),(383,113810930253963),(385,5132046388762307148335130596581552),(387,279798327561780294207553093649),(389,8892402596457726746766),(390,1071971074416189579),(392,495504297567688632768814535452146192965664),(394,6862837367098044964922),(396,1771099123350495289358),(397,7343049349592778218679346689310730),(403,1126020317191553162),(404,8781632077617591074954),(405,119860593516682),(406,136905372377254),(407,1085487920612253835),(410,8892402614602286325936),(419,36271980896476234011443234),(421,120960977428637),(424,76473708765689470978318541),(428,1139540462862303419),(441,16712106153),(443,8412728724089973891266),(444,8043618171433854951451),(445,1139548160987406514),(449,16913408201),(450,1071971074416664715),(451,11585037196439035723823),(452,136905573081145),(453,8412728724089973784721),(454,132504641470609),(456,1292595221972508704),(458,1139534414541709485),(460,4543769838734523589023009973076015),(461,11806208973589243486237),(462,710639846841555762831664848922),(464,4827523004835021350212966113992764),(465,136905372745894),(467,4169401053256077279263),(470,3579082731497109848095),(477,15571108047),(480,12765709902292852555850),(481,12765561280206010277919),(491,131949784834078),(494,139104530219221),(499,8781632077615712026762),(503,1071952929722818609),(504,1126020867820208267),(506,130855844044995),(507,9335079443522806939842),(508,8412710713539151020189),(512,76473561182720885484126380),(513,8301994203254759858316),(515,544751652661609759083127242892),(517,9335079443521531822237),(519,554640662471541211962236330016),(520,16712081603),(522,1585329197751205905),(523,9335178533709792256157),(524,134156727894235),(526,27506087995559712257204238),(530,1080987064260730976),(531,76473561128674390548431036),(532,132507124932816),(536,1982691),(539,1292566082363932698),(540,34154552733070276633559054),(546,14508844018487257410519054),(547,138005421375729),(548,136355549921506),(549,1585335794821455904),(551,16376553659),(556,13577312604388730609711),(557,1080977166776803358),(565,123709286875256),(566,132505111232681),(569,136904768463029),(574,279798327561762288056119066655),(575,121510666305743),(576,9335178538109181067445),(581,1080969473349263407),(582,133606300934298),(583,37783101309046414865981457),(584,309517351981630540618521722909),(596,16108036281),(597,16643940382),(598,1094495670428672206),(601,132507124932784),(607,9335133469124001595504),(615,990912328102027403),(616,1135039613222002857),(617,16175087785),(618,130857051897994),(620,1099011915781652647),(629,1585329197751541792),(630,4427745561524495081490),(635,5132068675008003042503825859084482),(639,626472622208523625060424384684),(641,1135043461982617780),(646,37783396411922745173442592),(648,1843393),(650,1135026959375114270),(665,119860392050843),(666,1121502422638133421),(670,136902151127206),(671,139103590383803),(677,138554640179401),(678,1661864000654606384),(679,133603213525146),(681,1117024664621293736),(682,37781330205425513064038426),(683,15089887040847405711394),(684,11409670190),(687,3547451),(688,8781487944834846146698),(689,139101174407328),(694,297140974714950986839901093940),(696,1134975281925840971),(697,264946674421302480245042307086),(701,14315123807345938333762),(702,3547423),(704,14647165183078376472610),(706,26307657842),(707,27112964210),(708,15973703867),(709,72846562218811482409656486),(713,4169450602747650113553),(714,9297807599670978142223),(716,3481903),(718,3547439),(722,134156727894203),(724,3383611),(725,11745443982),(728,309519165923766777377276010522),(729,1130563),(732,133605428519114),(735,3547457),(737,1139516821147566234),(738,1139516820946280621),(739,14647165200672710262850),(740,14942313105852063088706),(741,15052993570294320398402),(742,3219811),(743,292764765259030545),(745,1080943078694838302),(749,3481935),(750,1071953480082833547),(752,3187027),(754,15571108015),(755,16309428443),(756,2842945),(759,3514715),(761,1130597),(765,3023201),(769,1130526),(771,13577348635934797013040),(772,123158188392481),(773,1026944424931451074),(784,12685058214),(785,16107257968),(788,34155069322960336895287313),(789,1139548160517701813),(793,27808651491857247890653210),(796,16644128888),(797,1130602),(798,75566239389998634444882090),(799,8264979067335235330075),(800,436892596644823057),(802,6510092321),(804,1878069771338743868),(805,16980533486),(809,3383659),(822,1121529364297031849),(831,1130520),(848,11806208973589243494429),(865,1089973376754548902),(881,13825556558),(882,12483379258),(884,12886032448),(890,14630862938),(892,15033516128),(893,34156139261156903793066016),(894,24181431311140196295327758),(895,23879015370781403396653070),(897,2048241),(899,119860727767244),(903,1135006073687965820),(904,132505782575305),(949,9298244511517264969932),(950,1292583126337929242),(1004,8264925050529462878257),(1005,109412398870107956040917039),(1006,12322934001327489499206),(1007,1008923428546789520),(1008,3383583),(1009,2629919),(1011,1292568831210160160),(1012,1288079525166710815),(1013,86447346669393527331102785),(1014,1589806406348177440),(1015,1292568830941724704),(1016,9335133471322622247056),(1017,3383599),(1018,1585320400517603359),(1019,1085487370924056752),(1020,194065950040078),(1022,539769061058762446553242501160),(1025,9335079442422154461378),(1026,8412670175645416308881),(1029,11806425149669892284448),(1031,2482463),(1033,10551947470165694996494),(1034,11142315338119512449038),(1036,1585329197751590944),(1037,13020586122),(1039,1950108670390173727),(1040,11806479192865622130736),(1043,1445688469694529562),(1044,8154325639884241059904),(1046,1139548161390305458),(1049,2398346971950310744078),(1051,16778911919),(1053,3514721),(1054,2892097),(1055,309514329630138468605683433504),(1056,309514329630138468605683433501),(1057,132504104542368),(1058,24181431311148993462222862),(1059,1292586425543950368),(1061,86322065391674),(1062,3383643),(1063,1589821252104241226),(1065,3416379),(1066,2580767),(1068,16912564348),(1069,9335079445721964413122),(1073,132506252337354),(1076,137453719216323),(1077,139105000005852),(1079,2048175),(1080,79170139185167),(1081,3416445),(1082,3514655),(1083,123617277192009961460531234),(1084,139105000005820),(1085,16980492475),(1087,137455262802098),(1089,136905372590285),(1090,1085473625686343855),(1091,19647258394225192422604814),(1092,3383631),(1094,3416411),(1095,1135044010932404336),(1097,24181431293125797785845777),(1100,1126020867820216459),(1101,1071971074416427152),(1102,589328375773548755368344617120),(1103,1900719),(1104,4612172457219889520669),(1105,1139547611231781052),(1106,1134992872366907451),(1108,15973507238),(1109,2398328957551801262094),(1111,166578159345678),(1112,1771099121151472033806),(1113,1126006022265544878),(1114,16711983288),(1116,3481969),(1117,1135030266030686301),(1119,94905289007684416478355482),(1120,11806208971939372072977),(1123,6494024117452704669832),(1125,16980533489),(1126,1135043461982617789),(1128,11142315338119445266446),(1129,19647258394225192691040270),(1130,32340979549718945017839630),(1132,1116994973847191595),(1133,8892357580805304344770),(1135,3416427),(1136,4169432588351288246304),(1138,132505044336841),(1141,1135044561695826115),(1142,14020088508102268911676),(1144,133605361270938),(1145,13577366650333239574576),(1146,13893189774),(1147,13960339658),(1148,8412728729038447247554),(1149,7084252354570109820987),(1151,125359158337730),(1152,1103507266723184834),(1153,104576695564619044209549341),(1154,125359426732226),(1156,136352328261805),(1157,7084387452663326171179),(1162,123709823721632),(1163,3579082717203525926944),(1164,1071970521170690187),(1169,157786428899360),(1171,9298280542510689689769),(1175,1121528811051483317),(1176,16309305531),(1178,1013430876196315281),(1179,1126020867820208332),(1180,11806479192865420607517),(1183,13356005721448725102666),(1187,3579028655864109285390),(1189,1288061931168718877),(1190,16309403835),(1191,1121528811319959733),(1192,1139544862452711644),(1193,62871522110316105037914252),(1194,104576695564622343550132250),(1195,1071971074416271499),(1197,3579082731498653351962),(1198,1126002722589589565),(1199,436893146467786778),(1201,1585320400450560032),(1202,16309428411),(1205,1139547609687875765),(1209,1139547611231748280),(1213,1085463728873414798),(1214,226505905635408),(1215,1139547611231781084),(1216,94904624852840169098043423),(1218,95669055742095),(1221,9298285049412207788244),(1222,29319845686895725909377038),(1226,1418702609883824188),(1227,136905372827856),(1230,2048207),(1232,123708816728209),(1233,8117414157133615824923),(1238,24181431311140196295327761),(1239,16779190479),(1240,34155069322960886986653713),(1242,2398346976348357255194),(1244,10551947455322220896270),(1245,1292568831210225696),(1246,8377254202826782809875593961103402),(1249,13577366650333239771216),(1251,9224385467181014687898),(1254,76473782579687914410311892),(1255,66498742345067554189582476),(1258,136354475909320),(1259,16175087817),(1262,9335079442422020194458),(1263,76171514199768713013887147),(1264,3579082725447983947802),(1265,16644833485),(1267,72846193360509895997669536),(1268,1071982070338281611),(1269,8892357587952868016288),(1271,19647258443765338347929626),(1272,133603213639846),(1273,10588913033502559690766),(1274,1008859097048932395),(1275,34156139261164601313984526),(1276,136902151209136),(1277,9335178535360469369037),(1279,9335174022963406790850),(1282,136904500150466),(1283,1139534415481405600),(1284,11806479192865622130720),(1285,11806479192865622065184),(1286,1851567),(1287,12349472943),(1288,16980517083),(1289,67707557569739948162424879),(1291,139104932921525),(1295,15369437304),(1296,23878683284360327426474001),(1297,1876175),(1298,1630414672719790122),(1302,113259361722383),(1303,13577312602188029493265),(1304,133605831172274),(1305,927843788289327131),(1306,1080966175620202523),(1307,1585335794820972573),(1311,927847080649941007),(1317,98967590600734),(1318,864790096045736000),(1321,15168299174),(1324,86446239810705904330080287),(1325,12322906976431257542670),(1328,123155772473377),(1331,12349489327),(1337,139101174407344),(1338,1085466478122491934),(1339,9298140900131283918875),(1340,264946674421302465400494333966),(1341,113809185431582),(1342,12987016787981905813536),(1344,1085466478122246174),(1345,1139516821147680944),(1348,1026919682631073959),(1349,869283245211238416),(1352,16242295016),(1353,136905574195384),(1354,8265069165717538734161),(1355,113811198697502),(1358,13355924648408021327914),(1359,9298244511517264969869),(1360,8781578017377753546896),(1361,136355549823183),(1362,1121528811319943341),(1363,133603280773290),(1365,1026944424931246237),(1366,124806650757288),(1367,1026923531391565992),(1370,1121502422705234089),(1373,153824247165813226898073070772647151149090),(1376,136355548913776),(1379,1982639),(1381,1032517559593652392871386906653),(1383,133605361016971),(1384,98967590600728),(1388,927840490828922958),(1389,981870484633411611),(1390,86446239585456102966550542),(1392,13020627082),(1393,1121497474366013608),(1394,8265123242997524987979),(1396,139104932995265),(1397,32342160285471893740584991),(1398,1139516821147631786),(1402,1008905284121591904),(1404,136354475171936),(1407,136354072518746),(1411,225322920576877649162462814222),(1414,136351925035066),(1420,132506722255014),(1423,11806425149670160719904),(1424,1621361843598065703),(1425,8265069139324829949967),(1426,2914801762269296590879),(1435,122408351372412926619615298),(1437,123315045737123898500644930),(1438,14020088512500382269497),(1439,106390084321065885076029457),(1441,13577312602188029632529),(1442,1071953480082833423),(1443,16779190447),(1446,1441249191900184608),(1451,1139547611231649980),(1456,14020088509750865256508),(1457,1360184397399375886),(1459,16242245798),(1462,13577348638134156230704),(1463,86441553765684210439553055),(1464,225328965611808598279024017439),(1465,37782510941167466200686609),(1468,75566276283478535056892043),(1469,623997344747949569275357003930),(1470,1734183115005916078094),(1472,1771099121151472033809),(1474,16242040998),(1475,66497856824778177679360139),(1477,136905372442797),(1479,1002758937318736161087940681743),(1480,136349106462736),(1481,1288072927291637791),(1483,9335061411529963667552),(1484,279807093454708262015361998880),(1486,9298140877039728304144),(1490,279803768724178326555694850080),(1492,1585388571379499040),(1493,309517351944682983435171766286),(1500,1914091971288039472),(1501,986401580642426958),(1502,133053860495529),(1503,264946673867810079443064709137),(1504,986401578629161038),(1505,136355683876942),(1506,702640713217089569),(1507,1080977168656080974),(1510,1080962878159519856),(1512,1135026959979126877),(1516,1139547611097333965),(1517,104576031436796394391986205),(1518,1026919682966642856),(1520,10551803340134145040398),(1522,32342344752912628957028366),(1526,238046415151118),(1527,1950102072515100703),(1529,9335178535360402038965),(1532,9298275991627162722397),(1533,1080966172666880043),(1537,927843781712404495),(1553,9298086840441269624910),(1555,9298239962829606887517),(1564,1135039061318017102),(1568,114857251103380087652335676),(1569,864741161536413760),(1570,264946977058585738679398121486),(1574,68915892990001016466546833),(1575,16309248207)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577825 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe403583b50f09 0x1ae000824d000a 0x4fe15581ef13f1 0xb3c0fac54700e1) (w 0xa9c5398bf302ae 0x9442e28ad909f2 0x14f40988a92849b 0x1ac4d7800104a2)) (q (w 0x22d446d80d08263 0x8dc54984fb04a2 0x346128849f03f6 0x944068892f13f1) (w 0x7ee5c58a8881a3 0x8de12888b513f2 0x22d411b81f11511 0x4c400080d104a2))) (q (q (w 0x1ac24a84d100d6 0x4c6574800081a3 0x216a068c06b01a2 0x10a4503842b0e22) (w 0x1aa11bc49506fa 0x7c456c41318262 0x210c17282d3129e 0xe745f042cf84a2)) (q (w 0x1ab43668a33145a 0xb3c075811b0232 0x1ac09887930002 0x46e0688733000a) (w 0x34408d80390f09 0x13145b040d1800a 0x21cc130811b8786 0x2bc2ba8853111a)))) (q (q (q (w 0x99a098c3d91026 0x1ac00080d103d6 0x34628f88b280d7 0x8e40008ab50499) (w 0x1e120f5c06b0532 0x1ac28f8039133a 0x66a0f5c1eb000a 0xa4c57a823b02de)) (q (w 0x4128829504d6 0x1bc1a9416f8a46 0x4b20cdc20100d2 0x67416a826f1232) (w 0x94411d819b03de 0xf44fc89270122 0x26742a3852302de 0x1401c87670f0a))) (q (q (w 0x5be03581eb0002 0x5bc0cdc03d14cd 0x5be035800104a2 0x66e00082510335) (w 0x14f20b7c51102dd 0x124c0b741eb807a 0x22ca0f7c06b129a 0x2a241498885088e)) (q (w 0x7ac55281ef0cda 0x5bc0358251116a 0x2a43c1406b8002 0x1d7436680e3159e) (w 0x2eec3c140a98dde 0x3c407185751596 0x1d2435687930d9a 0xa7c5bd809b04f2))))) (q (q (q (q (w 0x1ac0a382a1041a 0x18820b7c4990a46 0x3a0f7c23109b2 0x153c0be80a90b1e) (w 0x20cc07180510136 0x16d407b87e10fe6 0x27c411e82bf0d16 0x1b8c0e9815902aa)) (q (w 0x1e343a48ad90d9a 0x7bc24d8499000a 0x5bc13c820d00d6 0x148c1098965129a) (w 0x2ec1f983cc801f 0x11940aa8b6680a3 0x56624b84b68153 0x27720b7c03d0475))) (q (q (w 0x11a40ac41ef85e2 0x806186889a82b3 0x11aa109c1d317f5 0x148c10d4239875e) (w 0x8ee28d837a8437 0x81a126c3fb06a1 0x22641f842078436 0x656291819484cf)) (q (w 0xd2135c3e30921 0x149405c4035893a 0x58e04881628173 0xb220f7c2f903dd) (w 0x12741f340fd81fa 0x3c6078829a84df 0xc4214ac4970b15 0x7cc0544197832e)))) (q (q (q (w 0x7ce21d82828153 0x67a046c4650119 0xf641d0419f81f6 0x4a605781288507) (w 0x12c0e887e701c9 0xa6e02a80048533 0x2d12114c22901cd 0x133454e42c9838e)) (q (w 0xf7c2e442cf878e 0x444a842d587c2 0xb9622184410f76 0x94423289731779) (w 0x94457142f98002 0x21c400243058002 0x94403585c5027e 0x165436f43098002))) (q (q (w 0xc7617c83048623 0x429e820b02a5 0xc7e290886e82a7 0x14d44fc82930609) (w 0xaac18e42938002 0x9444fc8a731506 0x54c182431d8002 0x412885c502ae)) (q (w 0x27d4583415385f2 0x109c545879500aa 0x1fc423180eb00c6 0x13e450b8563054e) (w 0x41288509143e 0x1d9c035831d038e 0x54c00280390e6e 0x27fc2a142a78a22)))))) (q (q (q (q (q (w 0xc242b987950a3a 0x4fc0d387a9152a 0x1cdc15383050556 0x1401c87ab0ece) (w 0x1ac1a282f902a6 0x41288509143e 0x4fe18e81c70a22 0x3445ee803d15d9)) (q (w 0x287c28f85490376 0x9440b781690a12 0x34609f8001063a 0x123c335811502c5) (w 0x1540de86b10f52 0x7ac10287370da2 0x1eac000806b0a7a 0x144400280390f62))) (q (q (w 0x34c002411581a2 0x22a440d40d38a22 0x9440ab849b14ce 0x26b2069c0d30002) (w 0xd143ca8ae5015e 0x54e3ec8398827f 0x23c0ee807b00e1 0x14f408a8a0f0936)) (q (w 0x2400082510a12 0xd140a9407181a6 0xe43d887ab00d6 0x3440388157000a) (w 0x130c276408f8a22 0x23b429680a107da 0x21cc45f83870fb6 0x286144885311be)))) (q (q (q (w 0x165c0dc80550da1 0x10943d481810142 0x1cdc0478c4d0d62 0x41288509143e) (w 0x1eac0358155029e 0x55c00280390f62 0x23e068851100e2 0x3ac0a78b2500d5)) (q (w 0x71c0ab80050122 0x403881550526 0x1401c86d1011e 0x1c6288807102ae) (w 0x1b4459281c701dd 0x5bc0a7806b08ba 0x2ba4552809101d6 0xe4000825100e2))) (q (q (w 0x7ea047c19b000a 0x287c22e8473020a 0x27e40388ae90a12 0x2a42048c00104a2) (w 0x422e8493044e 0x1c40f881f7060a 0x7dc03d40918122 0x4128850903e2)) (q (w 0x2e4c368407b80e2 0x3ac1c385af10ea 0x1ec4fc82d304f2 0x1cdc128853d040a) (w 0xe40488001011e 0xcb4361406b80d6 0x1c4047825100d6 0xe43d480910002))))) (q (q (q (q (w 0xe40f180048073 0x6288800104a2 0x1cda01cc13f0cd5 0x107c368406b82a2) (w 0x3ac06b80ec80e3 0x30401180dc80f7 0x8bc3a1408f8186 0x1e4c36f87cb0f46)) (q (w 0x1a0c12387408123 0x1e0c05787328143 0x10dc56e40c18d9a 0xde407240d195b6) (w 0x23c03d40d395ba 0xa4061407b81d6 0x1ea401c8736811f 0xcaa01cc6d10f0a))) (q (q (w 0x15c43d140d7805a 0x4560e7875881df 0x1b443ca81650f09 0x2d5c0d5897e827f) (w 0x54e40f861882a3 0x58e2ff857d14b1 0x19620b2c7350896 0x66e36386d903b6)) (q (w 0x1e4a0d3cb230da1 0x1543c641ab87b2 0x17a448141bb8db2 0xa443a141cf9272) (w 0xaba0eec8a50d4a 0x23c06d41e389ea 0x6ac3c140218042 0x1960f38064811f)))) (q (q (q (w 0x129c25183651871 0x6a619281a88357 0x7ae3aa83650e91 0x5620f8c3650e79) (w 0xd7c59d415983ce 0x1b720fbc41f0846 0x23920fdc67b048e 0x94624a88db070a)) (q (w 0xa4e10d818f154d 0x16fc45c8607057d 0x2402153c6510c9a 0x2412155c409122a) (w 0x43433d42af9342 0x19640c081d111a6 0x11c54b8a7b000a 0x3c36386c503ba))) (q (q (w 0x216c36b83450002 0x1b2c47c8011015a 0x23fc1a942d38daa 0xbe636586d50932) (w 0xb4e17c83b305a5 0x1b54169860b0021 0x15cc36742d38d96 0x1aac42d42f98dae)) (q (w 0xde2182c4090d66 0x9fc3a4430995b6 0x3ec183431d8d5a 0xcae2a684a4860f) (w 0x8e2196c1d30949 0x52448287790a0a 0xa861508207072a 0x33a198c8f10021))))))) (q (q (q (q (q (q (w 0x1d32199c2190672 0x75402580f10002 0xce63d586b10da2 0xdbc2fa8a370fa1) (w 0x2745f089470fc2 0xf5c2c9433d8096 0xcf42e986df0db2 0x12c3fc433d80c6)) (q (w 0x1adc34f8415067f 0x18c5308339067a 0x9fc413839a80c7 0xb14410806a8673) (w 0xd064ca8262867b 0xf1a1a8c5050eb1 0x12c5f64375815e 0xdee3f187e886f3))) (q (q (w 0x74c47043859412 0xe6600080ec872b 0xe6e405883d1031 0x296a1cec96500f1) (w 0x192a1d0c369009e 0x288c50243b98936 0x28121e1c4111106 0xf7e24984b30666)) (q (w 0x2ab41d143e18822 0x232c03c43e79512 0xb3616682fa87db 0x27821f8c47f0021) (w 0x7437443fb813a 0x188c2f985b30c76 0x288c166440d90b2 0x100c0208400859b)))) (q (q (q (w 0x10ac4d0838b0556 0xf4c4c640418812 0xaae1e883cd0626 0xc4c2fa8ba90791) (w 0x26c07286fd0fc2 0x125c18542ab8556 0xf2642a8be08617 0x9be152803304dd)) (q (w 0x962152c45d13bd 0x68c31e43d1809a 0x55c0df8a6704e2 0xa437444018936) (w 0x104e0ab8a528807 0x64220ac0f50161 0x2b1c3894191827a 0x16c37444258002))) (q (q (w 0x1a9a213c0010e26 0x1d6c3a580211756 0x3d4325848d0662 0x1c310822d0d0a) (w 0xac01681e10a9e 0x1d44363805f0bba 0x420187490cc2 0x109c3a9849b02ee)) (q (w 0x43898157084a 0xae0008713113e 0x299c507820b00c9 0x1c4c3a8802b00bf) (w 0x1ba2015c001084a 0x12a444f40658bba 0x10a6000802b0e26 0x310c3a58521138d))))) (q (q (q (q (w 0x11e40de89f70d4e 0x1d543a983b90eb6 0x23c43a541bd8e5a 0x1d3430482291886) (w 0x814201802d037a 0x299c4f88ae10166 0xac3aa83690852 0x1d1c21387490d8e)) (q (w 0x1984212871302ae 0x5cc44f402b8002 0x70c2d5819d0406 0x1c4c24d81570056) (w 0x39c36340b38002 0x43c21185ff0afa 0x27aa087c00106ce 0x1d443a38331080e))) (q (q (w 0x1d24087874d0002 0xbc012803305fe 0x1a1411686210cc2 0x79c526875100be) (w 0x70c2d5819d0166 0x109424d81570056 0x16ac09780010e26 0x438987470056)) (q (w 0x1d2402686c68057 0x11c2d5812f05fe 0x1c4c3a386610056 0x54c54e402b8002) (w 0xcc43a5874900f6 0xbc0198acf11ea 0x15c39685ab02fa 0x1d4c09982070d8e)))) (q (q (q (w 0x1154216822d0c42 0x10941058a6702ae 0x126c0ef81e5149a 0x19401580010e26) (w 0x438981570936 0x1d2c4f98b928057 0x23d400786c7147e 0x1d40758357159e)) (q (w 0x940158001118e 0x192c08240258066 0x3d418c848b0926 0xac47a86c7147e) (w 0xcc01280010cc2 0x5f40c6818f130a 0x5d40a086850362 0x9601580010ea6))) (q (q (w 0x1cb429081290e95 0x12ec000844f09b6 0xbf43aa40658056 0x2d418b82b90c52) (w 0x2a9c2a7800f0136 0x12ec00080c90e5a 0xac02581410286 0x2054381848a80f7)) (q (w 0x99c00b82070e5a 0x19403d874b0a42 0x15e442988df0b32 0x3d402580e70aea) (w 0x1b1c01587530cc2 0x7ac1fd40658002 0x1a9c076838d133a 0x14a41ff83f71052)))))) (q (q (q (q (q (w 0xeac10385030e5a 0x99c26d83d3002e 0x1d443a383bf0a42 0x29e200bc0010d8e) (w 0x1d435380ed06ae 0x3c01480b50046 0xac065872d0a9e 0x1ee00086c70976)) (q (w 0x1d2a059c49908a5 0x1ba4032801700f6 0x1d4c01280b3147e 0xac11a817702ea) (w 0x40aa81430d0a 0x1a9c14480c6802f 0x1d1c1fb83f90eb6 0x1484133830f0ea2))) (q (q (w 0x1d4c0c080cb0e96 0x27c439684bb02f6 0x1ba401586c702aa 0x16c43ad40258002) (w 0x19c40183d30ea6 0x26c05b80310d4e 0x1d443a38521091a 0x1d4a018c6e90e5a)) (q (w 0x1d54018874b0196 0xac012846108ce 0x5c4f8872d0976 0xc600086c702aa) (w 0xaf4032c0010dd1 0x1d3408f895e80f7 0x1b1c100835706fe 0x1d2c05780650932)))) (q (q (q (w 0x28fc025866100f6 0x6c43638031008e 0x5c4f8872d0056 0x9200bc00102aa) (w 0xac00080b3147e 0x55400b825308ca 0x965c582b4802f 0x5f41e7816d04e9)) (q (w 0x11e449f84710626 0xc8433f40318a4a 0x1a2c1bb890511ee 0x12e1d786930d12) (w 0xb0a03dc50500f1 0x16fc13c82a3020e 0xd2423b85df0a86 0x74c1b4804f13ee))) (q (q (w 0xb542da82408167 0x1bf462287e106c2 0x3b402a809f1372 0x19544d086790cf6) (w 0x1a1c33e83170166 0x19fa04fc6850d22 0x216c04f868d00a2 0x1a5c34086950d36)) (q (w 0x21bc2a484930002 0x1a4c34489050096 0x113a028c3b50766 0x1e433f821b119a) (w 0x1a6c1d780510a0a 0x148c03d4051876a 0x1461da869b00a2 0x1e42dc83230cfd))))) (q (q (q (q (w 0xed434d89050a0a 0xecc349868911f2 0x1a6c28d807a813f 0x13c32a40b3876a) (w 0x1a4c1ab838b108a 0x2dc433d40b58d12 0x74c05a842b01d6 0xebc43786810302)) (q (w 0x1a3418b80510d06 0x216c34a804b013e 0x1a141d986930d12 0x2b4205ac0b30002) (w 0x18ac258821d08c2 0x124c09d84850a86 0x216c05980b50d2e 0x1a4c34489050766))) (q (q (w 0xabc32a40b3875e 0x9ac5108679016b 0x12c34486930302 0xb44063c2810d2a) (w 0x27c34680510d06 0x2eaa064c0b30d3a 0x19e433d8681009e 0x24d408c886f0caa)) (q (w 0x1a2448280c90d0a 0x1a3434a804b0d26 0x3ac059869d013e 0x19ec0268baa809f) (w 0x24d408c86550cf2 0x16fc5a640c981d6 0xf1423b85f1096a 0xa041f188a1014a)))) (q (q (q (w 0xf4411e805e814b 0x29433c867b016a 0x32434280c7000a 0x27ac075804f0a4e) (w 0xc5c0288683120a 0x1a54025809f0d1a 0x4ec24980b30d3a 0x13e3498689075e)) (q (w 0x4ec02783f100f5 0x1a6c1d786890d26 0xcaa027c09f076a 0xa040ed82a7167a) (w 0x195424783690056 0x11e44508679055e 0x2cc34e804f0d2e 0x1a0c04f868d062e))) (q (q (w 0x1a6c344869300a2 0x12e0258695076a 0x299a027c2f104a1 0x22e45b64051840a) (w 0xb0c15385bb0a5a 0x27e322868e80f7 0x1e2052c3fd1409 0x12c34740b39462)) (q (w 0x19d40268790816b 0x3262918078818f 0x1d7a065c4df00f1 0x1e2075c2e110c6) (w 0x14fc39c41058c96 0x43e4168078820f 0x154a08cc01112fd 0x4a62268353095e)))))))) (q (q (q (q (q (q (q (w 0x4be32c80f70ca9 0x4bc08680fb0cf5 0x2bc1408260821b 0x5061408262825f) (w 0x2c61b388470161 0x54e19283f9099d 0x1e20b6c52100f1 0x12ec218417389e2)) (q (w 0x5ee28d807882ef 0x149a0c6c4ef00f1 0x83403c418f8976 0x6f64788078833b) (w 0x1e20e1c93100f1 0x253403c41df9316 0x79e4bf807883cb 0x2732101c95100f1))) (q (q (w 0xf7403c420b8976 0x37e06f8078841b 0x1e210dc41900f1 0x27c403c421d8b4a) (w 0x8d645180788453 0x13fa120c8eb00f1 0x113c03c42518976 0x9ae567807884a7)) (q (w 0x2f0a144cb5700f1 0x136403c42a78976 0x8ee11d80788573 0x1e2126c4bb0499) (w 0x12b403c40118022 0xbc62dc807885ab 0x2d9a0cac19500f1 0x153c03c42ff8976)))) (q (q (q (w 0x3e0078078861f 0x1e2113c22700f1 0x81c03c431f863e 0xc8625d8b84840f) (w 0x1e2191c87f00f1 0x54403c42d385a6 0x78e0f1807882a3 0x1e2149c29300f1)) (q (w 0x17c03c432b8bce 0x5e00b807880bf 0x7d2198cc4f00f1 0x46403c41f58976) (w 0x46618b82ce80f3 0x362017c02f170d 0x82425140c38186 0xdb455d40d9894a))) (q (q (w 0x27e088809e8413 0xb3e2db88730a59 0x54411a81a30605 0x1512181c4870292) (w 0x40c3444305860a 0x1d9a1d5c7470d56 0x47a154c0090552 0xee620483b38002)) (q (w 0x10141d587511209 0x1aca1e2c3b9017a 0xf1448286930206 0xee41d580bd080a) (w 0x2ee42dd41038002 0x1d6a1d5cb1f03a6 0x1f0a1dcc1dd11f6 0x9e4140827f060a))))) (q (q (q (q (w 0xc16220844305e6 0x74425c838f0015 0x5240a2814b038e 0x74c3db8441087e) (w 0x2bc46a87b28017 0x1e2439c8055060a 0x1efc28283bb043a 0x1e6421f8443087a)) (q (w 0x179400283b50016 0x292c526843f087a 0x2e0a58149028a 0x41e13c81070f85) (w 0x2c22185050435 0x2e1da87bf087a 0x112a10dc5050f7d 0x86404f81c70fda))) (q (q (w 0x293422085050f7e 0x514387800b0f4e 0xb9c3cc814b0292 0x8f42828a1e85cf) (w 0x110c21e821d05ce 0x7b45118392843b 0xb9e24b84b10966 0x110421f82f705e6)) (q (w 0x44421143058016 0xafc2de883b0d26 0x1e9c10d88b5047a 0x1c3c52682810016) (w 0x86e0a58149028a 0x60431989a30d65 0x1ecc1ec8841062e 0x86c0b68799019a)))) (q (q (q (w 0x2934140800b0f4e 0x52c0a481450e1e 0x16d40798a0a819b 0xc8c10283870b52) (w 0x51452682810016 0x86c00281490296 0x1b43c480cd0f66 0x71c0fe838100de)) (q (w 0x10fc25884b306ae 0x87439c82b50882 0x52c0a481450e1e 0x1b62498305000a) (w 0x1a4c0a7811103b1 0x124c25981c71632 0x10f400287b30302 0x52c0a28a4d087e))) (q (q (w 0xb9c00587a70292 0x110421f82f705e6 0x10f4226406f8016 0x4462a380cd887e) (w 0x1b4037827910f2 0x1bc17e873880df 0x1264172406d80da 0x80c43c82b307fe)) (q (w 0x524221814b020a 0x29f2037c17b0882 0x10f42f241fd87a6 0x40c5d24203887e) (w 0x287c511823d0f12 0x52c0a28a4d0a0a 0x1edc00587a70292 0x1bc00283d300da)))))) (q (q (q (q (q (w 0x444066849b10d6 0x14079801c80df 0x1bc38787b30406 0x29343b484330e72) (w 0x1e9c0a4814b028a 0x1be03687b70016 0x41a066c00b01e5 0x16fc45c8b1f0422)) (q (w 0x33440c85ff0bf2 0xeec3c483650f66 0x2c3d3843f087a 0x514526806f04b6) (w 0x1b43db81490296 0x2e0008203000a 0x22aa036c84f0841 0x2bc3b6406f838e))) (q (q (w 0x18c39640cd8fd2 0x77439640f38cc2 0x1fac3ac41038772 0x23cc2fd8b3e820f) (w 0xa447a411186de 0x52600582ae828b 0xbea0a5c00b1409 0x2c44e41dd8016)) (q (w 0x81600583f68407 0x241210dc00b06ed 0x2c09d421d8016 0x8ce00582328277) (w 0x1a024c00b0091 0x2c27b40078016 0xace00589ea855f 0x279a06fc00b01bd)))) (q (q (q (w 0x2c47f42b58016 0xb9e00583f885cb 0x27a2179c00b0815 0x2c1c542f78016) (w 0xc160058aae85f7 0x23e20e5c00b0395 0x2c55543238016 0x2b600580ac86df)) (q (w 0x2e20c9c00b0325 0x2c40240b98016 0xe2e0058b7886ef 0x9da1c9c00b1511) (w 0x2c0d442778016 0xee600583e68353 0x292020c00b0081 0x2c02f40a58016))) (q (q (w 0x54e005815280bf 0x182a027c00b009d 0x21dc160400b8016 0x1d144ae8b1e878b) (w 0x604397851f0b86 0x1dfc04d847502fa 0x21d42da893f01ca 0x165c2cd87f311be)) (q (w 0x20ca1e8c2df05b6 0x147c2e1874512ba 0xf8e282877a87bb 0xf1c3b080bb0b65) (w 0x15d444682dd05b6 0x2054397809b01ca 0x205439783dd07a2 0xf461e881b502fa))))) (q (q (q (q (w 0x1dfc49f8bed0c31 0xf4616f82db07a2 0xdd616e82db06e9 0xf0616e82db0781) (w 0x3fc33182770ec9 0xb5c36480ed01f6 0x5ec43742778e8a 0x2c13385b287bb)) (q (w 0x27ba1f3c16d05ae 0x1cbc354818104fe 0x26c05d80b701da 0xfc63b780010e8a) (w 0x43a287f50d91 0x1f7444485f506ca 0xb6416d83e70eca 0xd5c4f043f78ee6))) (q (q (w 0x248c07243f987a6 0x1c540e983f087f7 0x1b2405e83f9006a 0x6f404d8023016e) (w 0x1d742d9832504ce 0x43a2877307ee 0x8e1f3876502da 0x26c4ab83f90d91)) (q (w 0x22640d481bd178a 0x1254027832f064a 0x5b4000874505ae 0xd601183e70eca) (w 0x154027c97b0e29 0xa407e86630dfe 0x8c16d82d90136 0x43a286c901fe)))) (q (q (q (w 0x13a05ec3e70eca 0xb4058866300c2 0x1b2407f80bd037a 0x43a282db05b2) (w 0x9ac01183e70eca 0x99a011c0350eba 0x16cc0b6802307a6 0xb7416d806c8047)) (q (w 0x105c00385b2806b 0x1dfc354817b03c6 0xd41e983d907b6 0x64c3b286630226) (w 0x43a282d70276 0x13e1ab80230ec2 0x78c20b8aad0419 0xf6c3bf86a902f6))) (q (q (w 0x8c3b083d307b2 0x1b404f803480db 0x1d8400087450836 0xdd439740358046) (w 0x185c2f781e50d92 0x124c16f82db08ea 0x1b63b780230ec2 0x92c364409f82fa)) (q (w 0xf1c2f685db001e 0x604397830f0136 0x27c5a3871500da 0x1d8416e82db05b2) (w 0x1b204fc76f0046 0x1cbc3b787150302 0x1b22036c09f0192 0x16d442680b186ea))))))) (q (q (q (q (q (q (w 0xa5411e81c7057e 0xa04036815700be 0x1d1404f80c90e5e 0x8c3b0877f0002) (w 0xd41d7876480db 0xd6036804f06ae 0xd4230815508a5 0x21344be40358926)) (q (w 0xd2027c3c107b2 0x27ec0a5403587da 0x16aa036c18d02f6 0x198c38a8057010a) (w 0x9e407b810b00c2 0x81c34385b30d92 0xb5c16d82d9001e 0xd43b980010e8a))) (q (q (w 0x185c2f780b080af 0x332030c18108ea 0xb7416d86c904ee 0x1d8402b872f0002) (w 0x9bc2d5409f8046 0x1d7401180bd80b6 0xb7c16d80608217 0x8c3b080570e5e)) (q (w 0x186085876f0e2a 0x18424c81330891 0xd601a875d013e 0x16ac3bf817d0281) (w 0x2bc000874507ba 0x92c38a85f10abe 0x1d841ba85ed0bb6 0xd402b872f0046)))) (q (q (q (w 0x18636482db05b2 0xd342ec888d0161 0x1cbc01a8061008e 0xb64011876100ae) (w 0xbf4397402385b6 0x23da01ac7730efe 0x1861e7805785ca 0xe5402780cd0069)) (q (w 0x115c17b83570ec2 0xb6c1dd85b30402 0x1d1436480ff05ba 0x12640d887650002) (w 0xf4201ac02302ee 0x1d1436480ff03a6 0x862027c7650002 0xe8c23b814f16c6))) (q (q (w 0x167446f87730446 0x177c2ec804f0ef6 0x1d7412580550a0a 0xb643b78177006a) (w 0xd6364802305b6 0x8c027c1771419 0x39a01ac0350e2a 0x16fc2be82c50592)) (q (w 0x12641d78232813f 0x8c1da83e28163 0x5dc0644023806a 0x1b6008806c806b) (w 0x3364a981a303fd 0x38a07fc7ef01c9 0x3d4363410b886e 0x3d608686850cc2))))) (q (q (q (q (w 0x1de36580770d11 0x38a086c1490ced 0x44e01180e7171e 0xd3c02c821d0389) (w 0x1264194413b86aa 0x3244ce414191ea 0xb040b080808353 0x2062df855f0586)) (q (w 0x1f120e2c3b51581 0x5ec08741e3845e 0x7fe01185c6821f 0x15ea106c0230b91) (w 0x8c2e542198046 0x8ce011856c8447 0x4da053c023014d 0x8c59b41378046))) (q (q (w 0x9be0118b3a8497 0x25a00ec0230039 0x8c10440978046 0x8e01181f68413) (w 0x81c5c982791375 0x8fc123834683ef 0x20cc0fb81610392 0x1b640dd827901ee)) (q (w 0x1cc10380050d2e 0x43aa81a90f1a 0xa92039c7010f6a 0x126416641618926) (w 0x4a624c81288353 0xc940a283250379 0x9de24a82f6828b 0x1b1c32c81d101a9)))) (q (q (q (w 0xa415e40d5800a 0x18c1da86dc8053 0x18e32c86c50a0a 0x2e443a080f10d75) (w 0x41da83510a0a 0x7d41e740f1828a 0x24443814f00ae 0x3c40798145064a)) (q (w 0x16c002848b00c6 0x9dc0a2804700b2 0x408180290732 0xbbc09d4057857a) (w 0x1264192800902a6 0x18202bc27700ae 0x15c05d83250a4a 0x2403040578012))) (q (q (w 0xa402b851d064a 0x15e0b683cc8053 0x1d6c02dc0f70d39 0x21420040618002) (w 0x18e0ce80c90f02 0x18c00281f7001d 0x8f4000875b0dbe 0xfa031c7430386)) (q (w 0x1f842da82c30e06 0xa7c5bd809b01c6 0x1d6c0ce80c9028e 0xfe13c80050002) (w 0x1c3c11882b903c9 0x18c0ce822902aa 0xfe103825b007e 0x18c01f819d14cd)))))) (q (q (q (q (q (w 0x1b7a01fc6df04b6 0x24201fc03f00c2 0xfc000875b00b6 0x7b414a405b8dbe) (w 0x16c002406182ae 0x16e01f838f00c2 0x8f42f0807f0d39 0x141cf805f0432)) (q (w 0x311420e836306ba 0xc4407d89ad0122 0x1f2c077805b0cee 0x1d0c000875b0f82) (w 0x1b7c01f8a770f46 0x7c130405b8f26 0x242c3a9401f84be 0x18e1b282aa80c3))) (q (q (w 0x1fe1ec88471025 0x1f2042c3d305e1 0x206203ec86907fe 0x5dc4eb40e38bea) (w 0x3ce0fc846c81e3 0x3ee3a580af0e59 0x8e209dc5050229 0x2e74335414585d6)) (q (w 0x54e1b48572828f 0x3b410e89a101e9 0x1de1d9800100ee 0x72a076c1a7027d) (w 0x2e4c00240bb8176 0x20f414b40f58afa 0x7962068004827f 0x1e520fac4570729)))) (q (q (q (w 0x15543d841f78c7e 0x84c0db41f983ee 0xc2c06342138372 0x4644c04219808e) (w 0x1d0405787c911b2 0x214c44688df000a 0x13c0028b6f0aea 0x1e8408a87410233)) (q (w 0x5ec5a342318a0a 0x17740c881be8473 0x62c32f81ed0323 0x29dc39881570e76) (w 0x96e24981f7015e 0x197c62280470615 0x55c1ec80fd0e76 0x64207ec7370e86))) (q (q (w 0x64611e80ff038e 0xc2c337814715d5 0x22a40c88047009a 0x3f40ab802b00be) (w 0x124c0d8823904b6 0x8c41f640fd8462 0x2bc0b28a76828f 0x1cea0b2c34503ee)) (q (w 0xb1a0c8c73712aa 0x1ea43a987c917a2 0x22340488191045e 0x51c0b280e50aea) (w 0xd1407e800500aa 0x39a07ec0770462 0x29c4da405380a6 0x20ec4b1826f00a6))))) (q (q (q (q (w 0xb042da85bd0fc2 0x1e5c379805f047a 0x51e3d187350502 0x2ac2da87e114b1) (w 0x2042ff89630ffa 0x60446981cd0392 0x51c00280550f36 0xa0428683e507d2)) (q (w 0x1e5c1a283ed0f46 0x7a43a587a10e6a 0x2ae11880fd0f2a 0x3f658685050231) (w 0x86441983ef0c71 0x3f208cc49302ae 0x13403740fd80ee 0x524484865f0332))) (q (q (w 0x8f40ab872d0e62 0x73c352406f8926 0x1cb402f823d00de 0x173c32f406f8e76) (w 0x2eac35281490142 0x1d0c037800500aa 0x1cc4396873b07da 0xe12037c0ab01fa)) (q (w 0xac02f805b047a 0x16e1a283ed0362 0x24412c82470095 0x8bc3a987c907da) (w 0x1bc02d800500aa 0x16e05580fd068a 0x124c0ab82ad00bd 0x16e03b805a80df)))) (q (q (q (w 0x2463a580f70d19 0x52434684150cd1 0x28242da87e10116 0x1e8c048805f047a) (w 0x1e84282876307da 0x16c3a587350156 0x28840a4866881ef 0x1402a818101a2)) (q (w 0xfb43d1828101ee 0x2443a587350ec6 0x2ac3d085050f36 0x8f4028405b80b6) (w 0x15d44298385025e 0x7b404340518fd2 0x2461ed83ac810f 0x30a055c05b054d))) (q (q (w 0x4a4186804300d2 0x124c38387f708fe 0x71c4f740438702 0xe0402187f704f2) (w 0x24435d8bbf1722 0x14143d787c911b2 0xd44057800502ee 0x2ac20984d3161a)) (q (w 0x1a444d404382ee 0xdf424980b10fee 0x10c07582370123 0x16c0bb80ab0826) (w 0x24423f82b48187 0x20dc048c37d075e 0x2ac0c7804301d6 0x294a021c0c300b6))))))))) (q (q (q (q (q (q (q (q (w 0xe0406240ab825a 0x10c1f640c387ea 0x1e4c047850c8087 0x604123833881a3) (w 0x5243c586ad0096 0xa6433380d10f0a 0x1e443af8051000a 0x3043a487930502)) (q (w 0x346021805b0e66 0x1b92075c0bd0dc9 0x1cda07bc381061a 0xde42ff844b0122) (w 0x3ac00280f70cbe 0x10c06887430926 0x283405e813281d7 0x3de4f18706817b))) (q (q (w 0xe044af8a13081d 0x3f605780f706ae 0x1d6c3308b730e99 0x24407b80fd0702) (w 0x10c06880bd000a 0x2834061404381d6 0x344249804305c6 0xc2408189b48087)) (q (w 0x3ae05e878281a3 0x19a207ec2010de9 0xd5c1c08423067e 0x124c048879501fa) (w 0x1e0c07580050ec6 0x10e03b804300b6 0x145b783911581 0x2bfc57c82a7009e)))) (q (q (q (w 0x10202dc043161a 0xc040b34041822e 0x9f413d88b91686 0x224c183857901fe) (w 0x19d440981db06d2 0x3ae38480af018e 0xa5c2da87e10115 0x5243be86bb04fe)) (q (w 0x14143be87cf01d6 0x16c0218b0d054e 0x11c4a3405b95fe 0x3ae0bb8aa28117) (w 0x188a02dc05b0086 0x1dc02d412980b2 0xf743e8405b86a2 0x1f14117800500a2))) (q (q (w 0x10c3c6873d0f3a 0x27c2ff414780b6 0x55c050809f9032 0xd9411080050936) (w 0x59639987410e6e 0x1ebc0b3c3910fd1 0x8bc3d441918f22 0x5ec43780050333)) (q (w 0x1d9c14b82810f62 0x1fa43f085b502ce 0xf54106416782ca 0x91420f81cf8272) (w 0x884405836b06da 0x1e4c0bd886f000a 0xa5c13e828104f6 0x1e1c3af85b50bea))))) (q (q (q (q (w 0x1f843f441db8dde 0x6440b3878503b6 0x91c04f416582ca 0x55c24d87a10d1a) (w 0x1e540938221000a 0x10c0b287830f42 0x34204fc14700b6 0x2840cf865f0292)) (q (w 0x27c398814707ba 0x28445540d180b6 0x1460180a183a6 0x40a068c14701a2) (w 0x3bc14b89b1021a 0x55c02883dd1152 0x16c04f81470936 0x1a52077c0d1015e))) (q (q (w 0x8bc40587c9048e 0x1f842da80ef000a 0x1fa4068805b028e 0x2efc00240d181a2) (w 0x104437866701df 0xa0418e879302f6 0xa5a086c75f04f2 0x1e2c086816586f6)) (q (w 0x10c068875f0e66 0x34602d809f028e 0x11e42ee81c700f5 0xf743d186f50502) (w 0x1e8439a849b02ae 0x104334410d8f36 0xc2428787a3145e 0x11f431782790502)))) (q (q (q (w 0x6045f688d3088a 0x43400281d300aa 0x1e0c39a87a10f36 0x10c0a380d10ec6) (w 0x3da04fc05b013e 0x34605f87ab0106 0x8841ab82010dc9 0x1d0439b80bd000a)) (q (w 0x6cc405410d8932 0x2f400288d903a6 0x16d414b827d04f6 0x1ef42bc87e10b32) (w 0x1ebc083877d0e12 0x10c04f80d1021a 0x9c06d86b0820f 0x50413c827f0a66))) (q (q (w 0xea402389ef11ea 0x1ea41bb81c10302 0x74c11082e5081e 0x1124002835705c6) (w 0x2bc08380bd01ee 0x16c02180d1021a 0x12068c09f0932 0x2c405e80470382)) (q (w 0x1206dc73d0f8a 0x2c405e80470142 0x20dc07786748143 0x1f5c35d817b0082) (w 0x1df413c828104fe 0x1063be87c902ca 0x12c0e9824701fd 0x2c405e8047000a)))))) (q (q (q (q (q (w 0x36c05080af0082 0x27c02d804301a2 0x8841ab80fc8083 0x1864512404b800a) (w 0x11c10d8bed11ee 0x12c3ca80b1075e 0x1e6c05e80050302 0x1e843ce8449085a)) (q (w 0x10c02087630e6a 0x1d4a020c09f0932 0x1cb43a5802b045e 0x10e020805b0e92) (w 0x2c41a980830e99 0x12643a981c1008e 0x3ec3a5805b0056 0x1dc02180410e5a))) (q (q (w 0x8fc2ab80228083 0x22a025c2490087 0x23641a0405b86ae 0x5404e84c10232) (w 0x5628287d70d76 0x248c5f08a0d0535 0x141415387af0d76 0x20e1e98177161a)) (q (w 0x1df43b382c70f01 0x2834002408b8e62 0x1f243eb801d013f 0x141456087bd0f5e) (w 0xb9c0788b0d02ee 0x10404183ff0116 0xada041c13b07a6 0x286020808b849a)))) (q (q (q (w 0x141400a8bf90f5d 0x20c58680a10206 0x28605b83cc802b 0x16d42fa80431411) (w 0xd5c1a4888901a3 0xc4c34d801900ea 0x1ef4267802d004e 0x7340e486390e12)) (q (w 0x28844698b91038e 0x46400288d900aa 0xa9c3d787d70502 0x5dc269808b0a0a) (w 0xcc2b04027961a 0x9c00a40db8b56 0x5dc4eb80410106 0x16d43f0894a802b))) (q (q (w 0x9e3a0827f052e 0x74c07187f30369 0x1ebc3e788d900aa 0x1414041c0050f22) (w 0x5600a8177141a 0x3be1f589231295 0x561a880770029 0x3c602080290c71)) (q (w 0x3c207bc0290155 0x5600a80f18a0a 0x19d406383670555 0x92c20f40c78f22) (w 0x72404085ff0b0e 0x15415588d306be 0x31c043800511b2 0x5b41f687d70502))))) (q (q (q (q (w 0x1e443d787410f7a 0x20608a8041002a 0x104040831f0105 0x3da040c115002a) (w 0x204041c0290266 0x1432040c77d0082 0x1a943a1810307d6 0x1cdc040801507da)) (q (w 0x16ac07a85fe818f 0xf4c135802d083e 0x212c0de8057064e 0x31c399816d077e) (w 0x31e39b8041002a 0x55c2d5826b0ac1 0x11c60180050936 0x3f6399816d0556))) (q (q (w 0x1cdc063873d06ca 0x31e02080150e66 0xf4c1788335126d 0xd5c0e385f5083e) (w 0x2e4c15588330fc2 0x40c5a3800500aa 0x540b6849307da 0x22408541078082)) (q (w 0x41c3c58a33063a 0x31c020801502da 0x41e0b68b468113 0xb54133813303bd) (w 0xf4c112410b82da 0x1e4a086c3ed0216 0x15c13683d3058e 0x41c002810d1782)))) (q (q (q (w 0x10406380810112 0xf2445f4081802a 0x2745a38005034e 0x53c5be40898d62) (w 0x69c0c0845f08a6 0x41c085800505ce 0x1d9c1f687b10112 0x1040b680810f52)) (q (w 0x20624980c7002a 0x248a043c0870009 0x1adc0338be107a6 0x27602a82ab06ca) (w 0x1e340c081d313dd 0x2743c58a33063a 0x206c09980b2813b 0x41e0b683ff04ce))) (q (q (w 0x140b6807d013a 0x1e4a04ec041063e 0x21cc5c98c410502 0x107c2ff85f70afa) (w 0xc7c002810b07a6 0x31c00a8041013a 0x74c18c409d8102 0x1208ac1a70302)) (q (w 0x1eac08a813b863e 0x31c040809d0f52 0x20603b80150082 0x2760b6807d0481) (w 0x5404080c78106 0x5408640818082 0xac3a4874d0082 0x7ac155410d8102))))))) (q (q (q (q (q (q (w 0x10400a816d021a 0xac51f87490e9a 0x27404180770102 0x1aea00ac041002a) (w 0x28845c88117050e 0x46400288d900aa 0x22c15987d70502 0xa9c0bb89d70646)) (q (w 0x20628287410efa 0x7bc23b851d0415 0x9ec04d80d90fae 0x1114317827d0502) (w 0x11f41b78bed11a6 0x236435d805503a6 0x1f3c5068027000a 0x1c243be87410102))) (q (q (w 0x1040bb8505054e 0x19a013c351002a 0xfcc04e816d020e 0x104013801500cf) (w 0x274005810a8103 0x9c00a80810117 0x19c04540158082 0x5603b8014804f)) (q (w 0x10400a80c701e2 0x21cc08d812e802b 0x16d42db85a9109a 0xb3c16040418502) (w 0x19dc53b864080cf 0x64a040c7b10f26 0x10440a5408b8762 0x6dc40780d2813b)))) (q (q (q (w 0x140918a2d139e 0x5ac1c98b8b03c2 0xcdc19d81c702d2 0xbd41998bd9090a) (w 0xe8c0a7845d013a 0x63c2a4409d802a 0x5dc249809d018f 0x3cc50b83b8813b)) (q (w 0x1044045845d0576 0x40c48b809481a7 0x34c06340959176 0x27600a8493013a) (w 0x16dc45d81030c91 0x8f4116833d01ba 0x31e0b984730a32 0x273c0ac80950009))) (q (q (w 0x48c06380250772 0x71c54f80490576 0xbd44cb8477019e 0x11741f684930ed6) (w 0x9600a83ed0102 0x1cd4399818b0e75 0x16fc0e38a0b0cbe 0x1fd40ee85ff0666)) (q (w 0x1f7c01c83830102 0x10441f6802506ae 0xee2012c015013a 0x27415d80f3044e) (w 0x940458025002a 0x1792012c0150822 0x132c4c0403982ee 0xc5c2ba841d10a6))))) (q (q (q (q (w 0x1cf43e281bb16de 0x18740cb40498f1a 0x90c11f80d90b02 0x3fc45c85b502fe) (w 0x74c2bc87e1088a 0x1eac05a881306b6 0x1e943c2879503ee 0x2060d387370dee)) (q (w 0x1cca024c049024d 0x22e1b2880b06f6 0x27bc48b817f039d 0xe5c1ea895a812b) (w 0x25413e85570446 0x1a2c0458243047e 0x1e1c39986ef0182 0xd941b5836d03a6))) (q (q (w 0x1404081270092 0x5401285090026 0x2060b187f48093 0x1404081f701d9) (w 0x4c2009c0490026 0x1cf414080510536 0xa5a024c3650fa2 0x1e4c04782810082)) (q (w 0x1063c6875f0e66 0xa5a024c1270092 0x1eac140805104aa 0x1d9c3c287950f62) (w 0x270c39d408f8e6e 0x22e407a803908ae 0xf6421085ff0bf2 0x25639a87430e7a)))) (q (q (q (w 0x1f4403f80510535 0x2bc4af407f8f3a 0x14e02980a6813b 0x29e14081a5052d) (w 0x1fc04e87630f46 0x1043c1407f812a 0x4c047804900fe 0x7c43994013804a)) (q (w 0x1260f180048083 0x1fe3c6817b10de 0x9e41d583890115 0x21bc1448477000a) (w 0x5ec0c6801100f2 0x1e6093804100fe 0x1cdc3c281990f29 0x1fc03c808080ff))) (q (q (w 0x1e60bd886f000a 0x1e343e880510091 0x1400e878a8093 0xd943c3879300a2) (w 0x12609380410092 0x4ac329825d0e75 0x161421085cd0bea 0x1d0c399873d07b2)) (q (w 0x14604e80150a12 0x1d8c3d180a70f39 0x23c02480510e6a 0x54012801300f2) (w 0x11740bb844c8027 0x12600a80258926 0xf8407e81850629 0xee2028c2270e66)))))) (q (q (q (q (q (w 0x124c0c6830306e6 0x1240284079844e 0x17fc3fa4051802a 0x14601807f97da) (w 0x18ba040c51d10de 0x14108808b97da 0x300c04f408f941a 0x5dc0408743011e)) (q (w 0x144020873d0e76 0x14402080fd0026 0x71c1ef40418026 0x5e2040c1d900a3) (w 0x28401d81c70242 0xd945fd86230632 0x1402a835701f2 0x118c10282af10de))) (q (q (w 0xaac00a851d00fa 0x1474437800500aa 0xfea047c0490026 0x4840664095946a) (w 0x11424485430562 0x3e41b28bcd055e 0xedc10282ab06ae 0x5dc046808f142e)) (q (w 0x1f4437800500aa 0x12400a80130a3a 0x29f4081813e808b 0x129a047c3d305ce) (w 0x22e02a81d30116 0x2561e982e70129 0x27651a8c2707f5 0x2dc03a802d0795)))) (q (q (q (w 0xf2a016c019006e 0x188c05b802d01d2 0x71c2458095013a 0x223c5fd828111a6) (w 0x542318177011a 0x114027800500aa 0xb600980410092 0x1401683650115)) (q (w 0x342016c457009e 0x7340e48b930fc2 0x1f4434b828111a6 0x15438087b517f6) (w 0x13e5f6824e806f 0x15401b836500fd 0xde0bb85e5000a 0x2403fca0d03c9))) (q (q (w 0x1140bb8037005a 0x2b62016c0490082 0xde24085430912 0x16a44de84c9070d) (w 0xdc13c82970b6a 0x1d7c3c68205055e 0x60428e8177011a 0x21bc00283b70f16)) (q (w 0x139c10440458a3a 0x14b44e181ab07ca 0x21cc45c84571882 0x142db85bb0bca) (w 0xa0400e8479052e 0x5dc3c580450f26 0x1bbc3af878d0f0e 0x4c00a8049005a))))) (q (q (q (q (w 0x1f406f402d8082 0x3bc3e8404582da 0x114052808f0d6e 0x55c06d4049802a) (w 0x11c02a80050936 0xbc4133862300c6 0xedc0b6832b0092 0x104403f4049802a)) (q (w 0x11402482e30012 0x4c020802d002a 0x104403e807e8093 0x1f60b682e30012) (w 0xf4c6118bc100ad 0x1fe03c8793051a 0xf4c1ff831d122d 0x285c22b83aa8117))) (q (q (w 0x79c56c827908ee 0x74c04581510512 0x6341b9886f000a 0x7c18d408b82da) (w 0x18142ea82150256 0xf9412581ff0466 0x310429684eb07d2 0x16a432988731076)) (q (w 0xa5c2da85b70b7a 0x22c3c98281178e 0x1e2c3c3807f0f1a 0x104016807d0092) (w 0x4c1df80150a12 0xb622e8038803f 0x1ea40c0805111a5 0xa040168005034e)))) (q (q (q (w 0x540098a110f62 0xb600f87670e6e 0x74c3d481810631 0x14744378005034e) (w 0x75c04b40398f56 0x139427389c30946 0x95c2f2852d08ae 0x1e9437b87a902ee)) (q (w 0x22e42db88730f0a 0x1ec414082970b76 0x1eac39b80130072 0x10600f8767005a) (w 0x69c0e988150f51 0x16d43f98041000a 0xe43d88281052e 0x1cdc009802d0f56))) (q (q (w 0xb52016c01f0ece 0x33c1c6819305ce 0x234c51081c70cd6 0xa0404481a70302) (w 0x1e45a387b1000a 0x1d9c3d4816d0f0a 0x23b418980848073 0x194c439812b127e)) (q (w 0x16142da85b70b9a 0x1143d88281052e 0x1d9c3d487370a12 0xb439b80390f56) (w 0x4e00f80150026 0x7e211844b024d 0x6a2016c1330155 0xe624c82690762)))))))) (q (q (q (q (q (q (w 0x442020c4990209 0x11639a865f03aa 0x1352024c36f0565 0x6fc00240518266) (w 0x1f60ab800480f3 0x1203fc1b11135 0x1774002408594ea 0x22e2f280048113)) (q (w 0x802046c1b104e5 0x6c4149408f8362 0x17e02f8004812b 0x1204bc1b10189) (w 0x6c406a409d87ba 0x1be03780048143 0x30a048c1b10121 0x2a8400240a58362))) (q (q (w 0x1605e8004814f 0x1b12008c0110565 0x2ae000872d0026 0xa32035c00100d6) (w 0x53c17f40b587b2 0x11e414780d8816f 0x20ec0fe81e6817b 0x2c7c11585bd08ee)) (q (w 0xf4c23b8b988183 0x30413c8289046a 0x1b1c36886d90d9a 0x1b606f806c8183) (w 0xe2061c07d0641 0x12062c14b05de 0x12aa002c0c30662 0x182061c001002a)))) (q (q (q (w 0x23c01640618002 0x1b2c24c822106ae 0xdc403f402d8db2 0x1b44058821d14f6) (w 0x1b2c36e8499005a 0x1b7c28a82c6805b 0x1b74282808307da 0x1b14363802d0d96)) (q (w 0x31e0028001002a 0x31c36880830121 0x1b2c3638005005a 0xb603b8001002a) (w 0xdfc0d74083876a 0x21340f94091812e 0x16d40c3836d06d6 0xa0441f801b015e))) (q (q (w 0x18ec5e8879b1416 0x234200dc7a90f96 0x3ec0a780e5101e 0x31407b8a53008e) (w 0x1cb4016800502ee 0x25e00087530e8e 0x312063c0290dd1 0x1d2c0e080cd808e)) (q (w 0x1d1c3a98097018e 0x1401680010e5a 0x2f610b80bc812f 0x53c02388af0425) (w 0x5dc04c8a530072 0xe604b8005005a 0x10204cc0290dc9 0x16437240398072))))) (q (q (q (q (w 0xe43a18045018a 0x1cc439d87370132 0x23a022c005005a 0x16e24c80c500b6) (w 0xa4047c40d0df1 0x7204cc0050002 0x16c0578a770f2e 0x23c0c0800903f2)) (q (w 0xb41a280010036 0xe404c800503a6 0x16a00dc097008a 0xb40028029017e) (w 0x6c3d586230eea 0x11dc23f85448037 0x2384051827906ae 0x115c289804703b2))) (q (q (w 0xeec06280f7029e 0x74c365817714a6 0x740c086df0082 0x1b1c36c86d10dae) (w 0x400d86c50da6 0x242002c005005a 0x20c002401b868a 0xf0c016400580ee)) (q (w 0x2dc0db4005800a 0x3ec070874a8053 0xb600080050e92 0x1d243a683a70055) (w 0x1400087550d8e 0x1060bb809e8073 0x5340a781f508a1 0x1040c080e30fe6)))) (q (q (q (w 0x1b6436886d706ca 0x2ac01c80130d9a 0xe6002800102ee 0x1400080130055) (w 0x10601c809c8057 0xa04141813b0d9d 0xe416580410dbe 0x1b5c00086c70d8a)) (q (w 0x1b6436880050d9a 0x5b403140418056 0x1d4c0f58a3f005a 0x4c3aa87490e9a) (w 0x10401c80050002 0x1b7c06086dc808b 0x1b5c1b2801d0442 0x1b1c36686d90da2))) (q (q (w 0x10402286c50da6 0x7600280010072 0x19843a9804d0059 0x1400086c70e92) (w 0xa041eb807a805b 0x14404486df038e 0x1b1c282807d020a 0x5436e86d90d8a)) (q (w 0x4da01cc2cb0002 0x5240fd869f04fe 0x54c32c40418d7e 0x1b5c3678041145a) (w 0x1b34282802703a6 0x1b7436c86c50d8e 0x400a801d000a 0xe600e83b50072)))))) (q (q (q (q (w 0x28fc3a581c10ea5 0x14000872d0d8e 0x11600a86ca8083 0x741da80390002) (w 0x42c02e401d80ee 0x1b7c140850d07a6 0x1b4436386c50dba 0x4140028001002a)) (q (w 0x1b7401cc5050926 0x400a801d0092 0x1b7401c801c8093 0x400a8049022e) (w 0xb140e380a68073 0x124c00086c7000a 0x1562024c07d003a 0x8b4301802f0042))) (q (q (w 0x152c04280ad0c42 0x17c04e813b00de 0x20ec10786d10186 0x1f40fd80490b7a) (w 0x1436686c7003a 0x400a80390cb2 0x16d43f980a08043 0x8451681fb1182)) (q (w 0x5436380390cb2 0x72010c0050002 0x9c008402f810e 0x1964282820f0da2) (w 0x1b7400e802f023a 0x16f441d80050d9a 0x1b1436381fb0d42 0x400a80210d3e)))) (q (q (q (w 0x9c1e980708023 0x98c04d81ad00ae 0x16a441d86d70302 0x1a842da85bd0a0a) (w 0x1a7c13f801103f6 0x1b1c36286dd0042 0x1dc0028001002a 0x11740bb808a8023)) (q (w 0x28440164015803a 0x74069866106ce 0x4002874d0e92 0x14c01140218022) (w 0x166c43a883b01ca 0x1841d1814f0372 0x28fc010875b02ee 0x1b9c3a787490e9a))) (w 0x54035801d0002 0x10c0050022 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,193),(1,4427691501835755520039),(2,1695930),(3,98967590600843),(5,123709890977986),(6,1139548160852860958),(7,12550291534),(8,16644587706),(9,67707446821770989517668383),(10,136901680848942),(11,96768365576256),(13,1071980420265435183),(14,1966266),(15,106394327545140724812750880),(16,67707004072852589994311711),(17,123323420671525002857275424),(18,16712081523),(20,11142878318859259338766),(21,1008908574199644191),(24,7708211984171665776226566818062434),(26,16846184635),(27,42041906585665560628980386412434358350),(30,16711639219),(31,138551015473266),(32,8043618148344513552416),(33,3925101312742167678799194081404364583195639833),(34,136352529645754),(37,263420325755663203587176585871987283323933366927245344),(39,4169401053255070638094),(46,1135030266030170142),(50,1130560),(51,37783211994006760236449824),(54,9335174030109225533554),(57,131953945624688),(59,33),(60,1071953479747289134),(61,309521583996838996413585424416),(62,1368110),(63,1071971074416181295),(64,5050916737043502087136283147419680),(66,1085466478121435166),(70,9224218816401005445167),(73,8855365002462174257199),(74,846779545826508847),(79,1851438),(82,1085498365973127215),(84,16711639209),(88,15101190286),(89,124259512238194),(90,616566981956874075930924376096),(92,986391134141218973),(93,1139531114798710923),(94,61147023404446352143169496717835239458),(96,42041886280968200050322724504406851614),(98,136903090782350),(100,16845856882),(101,137454121533554),(102,136903090782223),(103,136905372598448),(105,139104932995217),(107,119860593516687),(117,136355549667443),(123,124259512475842),(128,9298086840439994327101),(130,16980492402),(132,1139547611097038878),(135,139104932479090),(136,309519165923789312967666040849),(137,122414291183444772698456095),(143,15033958433),(146,554660008826812761434901012616),(148,1080977719754350704),(150,13020487818),(154,13578425000094364835885),(156,14905419600110310195234),(158,13020536970),(162,15101091960),(164,123708078530705),(165,16711778498),(173,1932106369059119136),(176,1135044011469701291),(183,136901748523174),(187,1859699),(193,1860030079967690783),(201,1085484072456175761),(202,106665245892722),(205,1080969473349263390),(206,12550824050),(217,6125535305539773151177804836323362),(221,1080977167783157775),(225,15168135282),(226,131956495769712),(229,1139513521337483403),(245,8855365002463449587776),(250,70424098393605956467810336),(253,136343804387358),(257,71939388256781089298251936),(258,1139532216458084546),(259,12617998450),(264,111225787599529898595065903),(270,15101165762),(271,4169432588349073522705),(272,36574175444396339576037408),(275,136905372377202),(276,102816686588018),(277,279807093454649707523289243680),(285,139102516559986),(295,1945617167941230624),(296,626472622134502461034737270899),(297,16376094834),(299,1135039062525976672),(302,109412398870107956041179215),(306,137454188986587),(322,34155991687204313848209440),(331,11806789967628592447520),(336,139103321940141),(339,136353267212366),(340,123158390112289),(349,136905372598445),(360,2048046),(361,123709890117662),(362,990912328840626290),(377,1139532215182966941),(380,539766038559669394855069728782),(381,1013426478418247825),(382,16980517051),(386,102816351092904),(405,16175030386),(406,13577312604387119996975),(421,120960977428637),(424,136352327688256),(428,1139540462862303419),(444,1950084479322415121),(453,9224214303454858027147),(461,34155733428283682287116320),(462,16174768242),(464,100949475383917387656323089),(465,136905372745894),(467,4169401053256077279263),(477,15571108047),(481,16712081615),(482,8296297847301297351307029624668192),(491,131949784834078),(502,16980516978),(520,16712081603),(540,34154552733070276633559054),(549,1585335794821455904),(556,13577312604388730609711),(557,1080977166776803358),(576,9335178538109181067445),(581,1080969473349263407),(597,16643940382),(607,9335133469124001595504),(683,15089887040847405711394),(702,3547423),(708,15973703867),(716,3481903),(718,3547439),(735,3547457),(769,1130526),(785,16107257968),(881,13825556558),(884,12886032448),(893,34156139261156903793066016),(897,2048241),(899,119860727767244),(1008,3383583),(1017,3383599),(1019,1085487370924056752),(1029,11806425149669892284448),(1036,1585329197751590944),(1049,2398346971950310744078),(1053,3514721),(1083,123617277192009961460531234),(1085,16980492475),(1091,19647258394225192422604814),(1092,3383631),(1109,2398328957551801262094),(1112,1771099121151472033806),(1116,3481969),(1135,3416427),(1147,13960339658),(1205,1139547609687875765),(1230,2048207),(1258,136354475909320),(1259,16175087817),(1296,23878683284360327426474001),(1302,113259361722383),(1311,927847080649941007),(1317,98967590600734),(1318,864790096045736000),(1321,15168299174),(1341,113809185431582),(1344,1085466478122246174),(1361,136355549823183),(1376,136355548913776),(1388,927840490828922958),(1402,1008905284121591904),(1424,1621361843598065703),(1426,2914801762269296590879),(1456,14020088509750865256508),(1472,1771099121151472033809),(1480,136349106462736),(1481,1288072927291637791),(1483,9335061411529963667552),(1484,279807093454708262015361998880),(1493,309517351944682983435171766286),(1501,986401580642426958),(1510,1080962878159519856),(1517,104576031436796394391986205),(1522,32342344752912628957028366),(1526,238046415151118),(1527,1950102072515100703),(1553,9298086840441269624910),(1555,9298239962829606887517),(1564,1135039061318017102)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577825 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x4e00280010025 0xcac02040218042 0x74010802b0026 0xbe2009c011076a) (w 0xd5c00681d10a3a 0x34c15d8659145a 0x1b1c362801d0212 0x3600286cd0002)) (q (w 0x6041d1814f0101 0x1b7c14086d702ee 0x4400e8015001a 0x4c00086c70d8a) (w 0x4140b08078801b 0x89c249807d010a 0xb5405a86ce802b 0xe3c0c986d1074a))) (q (q (w 0x288432c8a81019e 0x6041f686df0502 0x3436b8227002a 0x4c36286c70d9a) (w 0x4400e80050002 0x41a8400580ee 0x142088044801b 0x1cc002c001003a)) (q (w 0x4e14e80048023 0x1200ac2710009 0x147c002401d84ea 0x9e15180048043) (w 0x12015c5250009 0x674002402d8192 0xe60c48004805f 0x12020c1c30009)))) (q (q (q (w 0x25ac002404590f6 0x1361ce80048093 0x12028c34b0009 0x8a40024053860a) (w 0x16e128800480af 0x1202fc2530009 0x2e5c00240619776 0x1ae0e5800480c7)) (q (w 0x12037c1950009 0x1624002407185fa 0x1e605c800480e7 0x1203ec3590009) (w 0xe2c0024081811a 0x3e00780048107 0x12042c0a90009 0xf4002408782de))) (q (q (w 0x2261508004807b 0x12045c0950009 0xd400240318062 0x23625f8004806b) (w 0x1201fc03f0009 0x2ec002408f840e 0x27c01a82d0800b 0x1b3c0888658806b)) (q (w 0x1b7c0cd86d10dae 0xac1e740918db2 0x25e0628aa2812b 0x26630681350271) (w 0x16d422b87f30051 0xa60e9880b050a 0x2760e982910df5 0x39404d806b0dd1))))) (q (q (q (q (w 0x1ae000824f0afa 0x1d34035808506a1 0x1ae0008749147e 0x2860a5848900f9) (w 0xe400a40a3840a 0x2bd409e8015807a 0x17fc40c80630902 0xd45f780850042)) (q (w 0x1600286e28073 0xf6c01b80270d59 0x1e0c0a5841f07a6 0x845f685ff000a) (w 0x68c0034027810a 0x640928049006e 0x107c1ab83d30dc6 0x84000814b0846))) (q (q (w 0x1e04283b70f0a 0x85c12181130131 0x15f445c82971016 0x1c2ff85f90b7e) (w 0x11c51680050f06 0x1bbc3c2868b004e 0x142403580390f0e 0x1eba002c035010a)) (q (w 0xa9c02a8505009e 0x1601a8005000f 0x23424080a31799 0xbcc05040198042) (w 0x1e342f88bdb0d6e 0x72013c79d0f8a 0xbcc04d807d0342 0x2f942be86b701ca)))) (q (q (q (w 0xedc00c879d004e 0x12045e687c50f1a 0x6ec0428021011a 0x2b0400287ab006a) (w 0xe9c3a64005800a 0x56c2cd40198002 0x8f4043814f036e 0x74c02a83650052)) (q (w 0x221c05e8438803b 0x21dc033402783a6 0x21c272860f047a 0x53c0018b2102be) (w 0x11641b0835b004e 0x1ec45f6862f065a 0x1bdc3d282570f52 0x1542848019003a))) (q (q (w 0x25401980828033 0x12f429583d31846 0xac37180610062 0x194400f878b0f26) (w 0x30e404285ff0c32 0x7a014c7930f0a 0x18b40be883b00f2 0x40414780bd0366)) (q (w 0x167414b880b0516 0x21428480290b7e 0x1d243c986ef0f0e 0x1e1401a80010126) (w 0x1401a80190f16 0x8a003c035000e 0x309a00cc7ab0f6a 0x139c29783d300a2)))))) (q (q (q (q (q (w 0x1c043da80190aae 0x43aa81cd0392 0x1eac2ff8651006a 0x2d843ce401f8fa2) (w 0x21dc2ab801f09ce 0x1ed42ff86510032 0x7243d587d10e02 0xd40008755039a)) (q (w 0x1a5a00fc78d17da 0xb0c16288770486 0x17fc00c81830b6a 0x1ed401a801f17da) (w 0x1d543e8878d0e02 0x1400381bb0002 0x1544194005806a 0x4c5268ad903a6))) (q (q (w 0x224029808104f2 0x12003c0010042 0x21dc2964019876a 0x57c001860f09ca) (w 0x11641b0835b1642 0xe23c8211004e 0x20ca00fc0190019 0x1c0a1805b04f2)) (q (w 0x1e0e980550112 0x1ef400380030fad 0x18bc32887c90e12 0xa9c02a8bed0a0a) (w 0x640028035003e 0x4b2001c005038a 0x12040438a4b002a 0xa5c4058279047a)))) (q (q (q (w 0xd4010824f0b7e 0x21436c80010d8e 0x202c0be81b2800b 0x1a7c2df859d00f2) (w 0x18bc02e828b051e 0x8445cc822b013a 0x21400286df08f2 0x1b4422d82210dba)) (q (w 0x1b5c36686d30d7e 0x1b6400086c703a6 0x12ac1da80350006 0x1601280038006) (w 0x7240e680430789 0x60c2da85f50046 0xa3c0ae804a800f 0x1c34d4015842e))) (q (q (w 0x1ef4384800106a2 0x141403887d70f5e 0x1e01a80050006 0x2c9441980151155) (w 0x39c3f085f5000e 0x41a8803500aa 0x1f5c3d787bd0e12 0xc03880050a0a)) (q (w 0x36002800c800f 0x74422a814f1701 0x2eac35d81490cea 0x14143eb87c90f42) (w 0x1c0398177001a 0x124c002803500aa 0x14153800300e2 0xc00284aa8007))))) (q (q (q (q (w 0x1ba402c86608007 0x1d343aa8457043e 0xed41e180c50776 0x22c2002c001006a) (w 0x1e01a8a53029e 0x5dc002803503a6 0x1c094848a800b 0x401a8005018a)) (q (w 0xf0c00180cd02ee 0x3ac00140058006 0x112c3eb4007800a 0x1c1a006c7af0f42) (w 0xde45c8838113aa 0x275c038800d0bfe 0x1fa006c50502ee 0xebc3fb820300d2))) (q (q (w 0x275c006837d0162 0x1401a817701ee 0x160018007092a 0xed40228a7b0121) (w 0x455180f7012e 0xc24c8177000a 0xc1e184aa800f 0xe03b8007000a)) (q (w 0xd2002c39b0da1 0x1e001800f1726 0xc01a806d0181 0x561f68010801b) (w 0x17d4211807103d5 0x47c3a680070fc2 0xc017810e8033 0x8f40a78056803f)))) (q (q (q (w 0xd40e9880b036e 0xc00a40218006 0x16642da80190042 0x1c02a85790fc2) (w 0x47c001800f006a 0x1403886d8802b 0x3c01a800d03f6 0x54363811f0006)) (q (w 0x108c38181ea800b 0x17d4001802d0e9a 0x3608f80070fc2 0x4200ac0030099) (w 0x1f842da8021009a 0x15400385790b32 0x47c001800f006a 0x9e4047400d801a))) (q (q (w 0xd41eb80110456 0x1b440268003001e 0x343638003007e 0x5a002c11f000a) (w 0x29340aa805702e2 0xd4044808b0026 0x994059400d8006 0x2e001802d0016)) (q (w 0xb412e842d0195 0x5c3818754802f 0x3401f800b0e96 0x3c017802d0ea6) (w 0x15d446f80050006 0x363638077000e 0x1f842cc85b50041 0xd400380550af2))))))) (q (q (q (q (w 0xd0a003c003001e 0x17c03a853701ae 0x5c417d821d0076 0xe8402b865902ea) (w 0x16d436781551112 0x2c3018a4b05a6 0x22c0fd80131016 0xbc044823b003e)) (q (w 0x4400386d7001e 0xd403b8003002a 0x1ec13c806e8017 0xfc23c83b50dba) (w 0x74c00386d70016 0x1dc00a8011001a 0x160028003006a 0xc002802d1339))) (q (q (w 0x1617180038002 0xa003c2e90005 0x24001400b85da 0x3617080028013) (w 0x1d1c110801d0ef9 0xd9400080410552 0x1b2c311875f0ece 0x600480050006)) (q (w 0x10400185050289 0x601a80050002 0x1c00184110779 0x102000c0010016) (w 0x1400081450a0a 0x125405240018006 0x192003c0010006 0x23dc1dd835703ea)))) (q (w 0x1dc00386230ece 0x3400280010012 0x126400d40078006 0x27c0008003000e) (w 0xa 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h55 h59 h61 h75 h91 h95 h107 h108 h111 h115 h117 h123 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u76 := (R u107 (R u91 (R u75 Z548 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z554 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z557 75) 91) 107)
  have u67 := (R u107 (R u91 (R u75 Z558 75) 91) 107)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u105 := (R u108 (R u107 (R u75 Z2200 75) 107) 108)
  have u99 := (R u108 (R u107 (R u75 Z2205 75) 107) 108)
  have u44 := (R u108 Z2223 108)
  have u51 := (R u115 Z2594 115)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577825 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1231,Z2367,Z3765⟩,⟨(R u1 Z423 1),Z1504,Z2778,(R Z3922 u76 76)⟩,⟨Z788,(R u34 Z1802 34),Z3016,Z4009⟩,⟨Z1038,Z2047,Z3489,Z4102⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1308 18),(R (R Z2459 u47 47) u64 64),Z3817⟩,⟨Z624,Z1535,(R (R Z2880 u55 55) u64 64),Z3942⟩,⟨(R (R Z826 u76 76) u79 79),Z1882,(R u127 Z3162 127),Z4027⟩,⟨(R u82 Z1109 82),(R u34 Z2125 34),Z3559,Z4131⟩⟩,⟨⟨Z287,Z1407,(R u98 (R u82 Z2586 82) 98),Z3861⟩,⟨(R (R Z667 u73 73) u79 79),(R (R Z1629 u31 31) u64 64),(R u59 Z2916 59),(R Z3962 u79 79)⟩,⟨(R u82 Z906 82),(R u98 Z1950 98),(R Z3226 u128 128),Z4063⟩,⟨(R Z1179 u95 95),(R (R Z2297 u47 47) u61 61),Z3620,Z4151⟩⟩,⟨⟨(R (R Z352 u67 67) u79 79),(R (R Z1470 u31 31) u61 61),(R u115 Z2680 115),Z3903⟩,⟨(R (R Z746 u11 11) u47 47),(R u98 (R u65 Z1692 65) 98),Z2965,Z3981⟩,⟨(R u18 Z981 18),Z2017,Z3341,Z4083⟩,⟨Z1212,Z2338,Z3697,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u91 Z1262 91),Z2371,Z3793⟩,⟨Z460,Z1510,Z2799,(R Z3927 u76 76)⟩,⟨Z792,(R u98 Z1837 98),Z3071,Z4013⟩,⟨Z1057,Z2054,Z3496,Z4107⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1323 82),(R u108 Z2479 108),Z3829⟩,⟨Z631,Z1540,Z2889,Z3947⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1903 u117 117),Z3177,Z4032⟩,⟨(R u82 Z1119 82),(R u108 (R u98 Z2158 98) 108),Z3589,(R Z4136 u117 117)⟩⟩,⟨⟨Z305,(R Z1418 u27 27),(R u115 Z2627 115),Z3874⟩,⟨Z694,Z1649,(R u59 Z2927 59),(R Z3967 u79 79)⟩,⟨(R u82 Z912 82),(R (R Z1982 u47 47) u55 55),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),Z4067⟩,⟨Z1184,(R (R Z2323 u105 105) u111 111),Z3639,(R Z4160 u117 117)⟩⟩,⟨⟨Z387,Z1479,Z2691,Z3908⟩,⟨(R (R (R Z750 u11 11) u31 31) u47 47),(R u98 Z1730 98),Z2977,Z3988⟩,⟨(R u82 Z997 82),Z2021,Z3432,Z4088⟩,⟨Z1216,Z2343,Z3733,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1290 18),Z2377,Z3801⟩,⟨(R (R (R Z507 u66 66) u73 73) u76 76),Z1516,(R Z2804 u117 117),(R Z3932 u76 76)⟩,⟨Z796,(R u98 Z1841 98),(R (R Z3097 u44 44) u64 64),Z4018⟩,⟨(R Z1074 u117 117),Z2058,Z3521,Z4112⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1332 82),(R Z2539 u117 117),Z3847⟩,⟨Z637,Z1546,(R Z2906 u128 128),Z3952⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1932 98),(R (R Z3201 u61 61) u64 64),Z4052⟩,⟨Z1129,(R u108 (R u107 Z2252 107) 108),Z3596,Z4140⟩⟩,⟨⟨Z317,(R u91 Z1427 91),(R (R u115 (R Z2644 u99 99) 115) u123 123),Z3879⟩,⟨Z713,(R (R Z1656 u95 95) u128 128),Z2945,(R Z3972 u79 79)⟩,⟨(R (R Z941 u27 27) u51 51),(R Z2008 u111 111),Z3323,Z4072⟩,⟨Z1190,(R (R Z2328 u105 105) u111 111),Z3651,Z4164⟩⟩,⟨⟨Z400,(R Z1495 u95 95),(R (R Z2722 u55 55) u61 61),Z3914⟩,⟨Z780,(R u98 Z1736 98),Z2995,Z3994⟩,⟨(R u82 Z1007 82),Z2039,Z3458,(R Z4094 u117 117)⟩,⟨Z1223,Z2357,Z3741,Z1223⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),(R u18 Z1302 18),Z2381,Z3809⟩,⟨(R (R Z590 u11 11) u44 44),Z1530,(R u127 (R u115 Z2849 115) 127),(R Z3937 u76 76)⟩,⟨Z819,Z1868,(R (R Z3119 u123 123) u128 128),Z4022⟩,⟨(R u18 Z1087 18),Z2083,Z3540,Z4126⟩⟩,⟨⟨Z276,(R u91 (R u75 Z1381 75) 91),(R u34 (R u18 Z2560 18) 34),Z3852⟩,⟨Z654,Z1552,(R Z2911 u128 128),Z3958⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1943 98),Z3222,Z4058⟩,⟨(R (R Z1155 u31 31) u55 55),(R u108 Z2261 108),Z3616,Z4147⟩⟩,⟨⟨Z330,(R Z1446 u76 76),Z2665,(R Z3897 u79 79)⟩,⟨Z721,(R u34 (R u1 Z1663 1) 34),(R Z2960 u123 123),(R Z3977 u79 79)⟩,⟨Z970,Z2013,Z3331,Z4077⟩,⟨Z1200,Z2332,Z3682,Z1200⟩⟩,⟨⟨Z404,Z1500,Z2755,(R Z3918 u76 76)⟩,⟨Z784,(R u98 Z1742 98),Z3004,Z4000⟩,⟨(R u82 Z1012 82),Z2043,Z3464,Z4098⟩,⟨Z1227,Z2362,Z3761,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1234,Z2368,Z3767⟩,⟨(R u1 Z424 1),Z1506,Z2779,(R Z3924 u76 76)⟩,⟨Z789,(R u34 Z1803 34),Z3017,Z4010⟩,⟨Z1043,Z2051,Z3491,Z4104⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1316 82),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3823⟩,⟨Z625,Z1536,(R (R Z2881 u55 55) u64 64),Z3943⟩,⟨(R (R Z828 u76 76) u79 79),Z1887,(R u127 Z3163 127),(R Z4029 u117 117)⟩,⟨(R u82 Z1113 82),(R u34 Z2126 34),Z3560,Z4132⟩⟩,⟨⟨Z288,Z1411,(R u98 (R u82 Z2587 82) 98),Z3866⟩,⟨(R (R Z670 u73 73) u79 79),(R (R Z1630 u31 31) u64 64),Z2921,(R Z3963 u79 79)⟩,⟨(R u82 Z907 82),Z1955,(R Z3227 u128 128),Z4064⟩,⟨(R Z1180 u95 95),(R (R Z2299 u47 47) u61 61),Z3632,Z4152⟩⟩,⟨⟨Z353,(R (R Z1471 u31 31) u61 61),(R u115 Z2681 115),Z3904⟩,⟨(R (R (R Z747 u11 11) u31 31) u47 47),(R u98 (R u65 Z1695 65) 98),Z2966,Z3982⟩,⟨(R u18 Z983 18),Z2018,Z3397,Z4084⟩,⟨Z1213,Z2339,Z3703,Z1213⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R u91 Z1265 91),Z2374,Z3794⟩,⟨Z472,Z1513,(R Z2800 u117 117),(R Z3928 u76 76)⟩,⟨Z793,(R u98 Z1838 98),(R u59 Z3073 59),Z4014⟩,⟨Z1063,Z2055,Z3498,(R Z4109 u117 117)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1325 82),(R (R Z2485 u111 111) u128 128),Z3830⟩,⟨Z632,Z1541,Z2897,Z3948⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1904 u117 117),(R (R Z3198 u61 61) u64 64),Z4033⟩,⟨(R u82 Z1120 82),(R u98 Z2160 98),Z3591,Z4137⟩⟩,⟨⟨Z308,(R u91 Z1421 91),(R u115 Z2633 115),Z3875⟩,⟨Z695,(R Z1653 u95 95),(R u59 Z2928 59),(R Z3968 u79 79)⟩,⟨(R u82 Z914 82),(R (R Z1983 u47 47) u55 55),Z3317,Z4069⟩,⟨Z1186,(R (R Z2324 u105 105) u111 111),Z3641,(R Z4161 u117 117)⟩⟩,⟨⟨Z389,Z1480,Z2699,Z3909⟩,⟨Z777,(R u98 Z1731 98),Z2978,Z3991⟩,⟨(R u82 Z998 82),Z2025,Z3434,Z4089⟩,⟨Z1217,Z2345,Z3735,Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1293 18),Z2378,Z3803⟩,⟨(R (R (R Z509 u66 66) u73 73) u76 76),Z1527,(R u127 (R u115 Z2837 115) 127),(R Z3933 u76 76)⟩,⟨Z797,Z1852,(R u108 Z3111 108),Z4019⟩,⟨Z1076,Z2059,Z3524,Z4113⟩⟩,⟨⟨(R u65 Z239 65),Z1337,Z2541,Z3848⟩,⟨Z638,Z1547,(R Z2907 u128 128),Z3954⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1936 98),Z3208,Z4053⟩,⟨(R (R Z1151 u31 31) u55 55),(R u108 (R u107 Z2254 107) 108),Z3613,(R Z4144 u117 117)⟩⟩,⟨⟨Z318,(R u91 Z1429 91),(R (R u115 (R Z2645 u99 99) 115) u123 123),Z3881⟩,⟨Z718,(R (R Z1657 u95 95) u128 128),Z2947,(R Z3973 u79 79)⟩,⟨(R u115 Z950 115),(R (R Z2009 u99 99) u111 111),Z3325,(R Z4074 u117 117)⟩,⟨Z1191,Z2329,Z3661,Z4165⟩⟩,⟨⟨Z401,(R Z1496 u95 95),(R (R Z2724 u55 55) u61 61),Z3915⟩,⟨Z781,(R u98 Z1737 98),Z2997,Z3997⟩,⟨(R u82 Z1009 82),Z2040,Z3460,Z4095⟩,⟨Z1224,Z2358,Z3756,Z1224⟩⟩⟩,⟨⟨⟨Z194,(R u18 Z1303 18),Z2435,Z3810⟩,⟨Z618,Z1532,(R u127 (R u115 Z2850 115) 127),(R Z3938 u76 76)⟩,⟨Z823,Z1874,(R u127 Z3151 127),Z4024⟩,⟨(R u18 Z1094 18),(R Z2088 u43 43),Z3542,(R Z4128 u117 117)⟩⟩,⟨⟨Z277,(R (R (R u91 Z1389 91) u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3854⟩,⟨Z664,Z1606,Z2912,Z3959⟩,⟨(R u82 Z901 82),(R u98 Z1944 98),Z3223,(R Z4060 u117 117)⟩,⟨Z1162,(R u108 Z2266 108),Z3617,Z4148⟩⟩,⟨⟨Z342,Z1447,(R Z2671 u51 51),Z3899⟩,⟨Z722,(R u34 (R u1 Z1666 1) 34),(R (R Z2961 u105 105) u123 123),(R Z3978 u79 79)⟩,⟨(R u18 Z971 18),Z2014,Z3335,Z4078⟩,⟨Z1202,Z2333,Z3684,Z1202⟩⟩,⟨⟨Z405,Z1501,Z2757,(R (R Z3919 u76 76) u79 79)⟩,⟨Z785,(R u98 (R Z1745 u66 66) 98),Z3007,Z4003⟩,⟨Z1021,Z2044,Z3465,Z4099⟩,⟨Z1228,Z2363,Z3762,Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1235,Z2369,Z3773⟩,⟨(R u1 Z426 1),Z1507,Z2793,(R Z3925 u76 76)⟩,⟨Z790,(R u34 Z1811 34),(R u63 (R u59 Z3019 59) 63),Z4011⟩,⟨Z1044,Z2052,Z3493,Z4105⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1319 82),(R u108 Z2472 108),Z3826⟩,⟨Z628,Z1538,(R (R Z2883 u55 55) u64 64),Z3945⟩,⟨(R u18 (R u1 Z833 1) 18),Z1893,(R u127 Z3166 127),Z4030⟩,⟨(R u82 Z1114 82),(R u108 (R u98 Z2154 98) 108),Z3561,Z4133⟩⟩,⟨⟨Z289,Z1412,(R u115 Z2621 115),Z3868⟩,⟨Z679,(R (R Z1631 u31 31) u64 64),Z2922,(R Z3965 u79 79)⟩,⟨(R u82 Z909 82),Z1958,(R Z3229 u128 128),Z4065⟩,⟨(R Z1181 u95 95),(R (R Z2300 u47 47) u61 61),Z3633,(R Z4158 u117 117)⟩⟩,⟨⟨Z377,(R (R Z1473 u31 31) u61 61),(R u115 Z2682 115),Z3905⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1720 34),Z2971,Z3986⟩,⟨(R u18 Z984 18),Z2019,Z3399,Z4085⟩,⟨Z1214,Z2341,Z3704,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u91 Z1274 91),Z2375,Z3799⟩,⟨(R Z484 u2 2),Z1514,(R Z2801 u117 117),(R Z3930 u76 76)⟩,⟨Z794,(R u108 (R u98 Z1839 98) 108),(R u59 Z3075 59),Z4015⟩,⟨(R Z1071 u117 117),Z2056,Z3500,Z4110⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1328 82),Z2488,Z3831⟩,⟨Z633,Z1542,Z2901,Z3949⟩,⟨(R u82 (R u65 Z859 65) 82),Z1905,(R (R Z3199 u61 61) u64 64),Z4050⟩,⟨(R u82 Z1121 82),(R u98 Z2161 98),Z3594,Z4138⟩⟩,⟨⟨Z309,(R u91 Z1424 91),(R (R u115 (R Z2641 u99 99) 115) u123 123),Z3877⟩,⟨Z701,(R (R Z1654 u95 95) u128 128),Z2932,(R Z3969 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1984 u47 47) u55 55),Z3318,Z4070⟩,⟨Z1187,(R (R Z2325 u105 105) u111 111),Z3642,Z4162⟩⟩,⟨⟨Z395,Z1482,Z2710,Z3911⟩,⟨Z778,(R u98 Z1732 98),Z2989,Z3992⟩,⟨(R u82 Z999 82),Z2028,Z3439,Z4090⟩,⟨Z1218,Z2348,Z3738,Z1218⟩⟩⟩,⟨⟨⟨Z146,(R u18 Z1297 18),Z2379,Z3806⟩,⟨(R (R Z587 u11 11) u44 44),Z1528,(R u127 Z2840 127),(R (R Z3935 u76 76) u117 117)⟩,⟨Z817,Z1854,(R u108 Z3113 108),Z4020⟩,⟨(R u18 Z1077 18),Z2063,Z3536,Z4124⟩⟩,⟨⟨Z244,(R u91 (R u75 Z1370 75) 91),(R u34 (R u18 Z2551 18) 34),Z3849⟩,⟨Z652,Z1548,(R Z2909 u128 128),(R Z3956 u117 117)⟩,⟨(R u18 Z890 18),(R u98 Z1937 98),Z3220,Z4055⟩,⟨(R (R Z1153 u31 31) u55 55),(R u108 (R u107 Z2255 107) 108),Z3614,Z4145⟩⟩,⟨⟨Z320,Z1433,(R (R u115 (R Z2646 u99 99) 115) u123 123),(R Z3895 u76 76)⟩,⟨Z719,(R Z1658 u128 128),Z2956,(R Z3974 u79 79)⟩,⟨(R u115 (R u91 Z952 91) 115),(R (R Z2010 u99 99) u111 111),Z3327,Z4075⟩,⟨Z1192,Z2330,Z3665,Z4166⟩⟩,⟨⟨Z402,(R Z1497 u95 95),(R (R Z2726 u55 55) u61 61),Z3916⟩,⟨Z782,(R u98 Z1739 98),Z2998,Z3998⟩,⟨(R u82 Z1010 82),Z2041,Z3462,Z4096⟩,⟨Z1225,Z2359,Z3758,Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u18 Z1305 18),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3813⟩,⟨Z621,Z1533,(R u127 Z2852 127),(R Z3939 u76 76)⟩,⟨(R (R Z824 u76 76) u79 79),Z1875,(R u127 Z3153 127),Z4025⟩,⟨(R u82 Z1103 82),Z2117,Z3543,Z4129⟩⟩,⟨⟨Z281,Z1394,(R u98 (R u82 Z2577 82) 98),Z3856⟩,⟨(R (R Z665 u73 73) u79 79),Z1620,(R u59 Z2914 59),Z3960⟩,⟨(R u82 Z902 82),(R u98 Z1948 98),(R Z3224 u128 128),Z4061⟩,⟨(R Z1176 u95 95),(R u108 (R Z2275 u76 76) 108),Z3618,Z4149⟩⟩,⟨⟨(R (R Z347 u67 67) u79 79),Z1455,(R u115 Z2678 115),Z3900⟩,⟨Z723,(R u34 (R u1 Z1668 1) 34),(R (R Z2962 u105 105) u123 123),(R Z3979 u79 79)⟩,⟨(R u18 Z972 18),Z2015,Z3337,Z4079⟩,⟨Z1210,Z2335,Z3686,Z1210⟩⟩,⟨⟨(R u1 Z414 1),Z1502,Z2762,(R Z3920 u76 76)⟩,⟨Z786,(R (R Z1770 u43 43) u51 51),Z3013,Z4004⟩,⟨Z1023,Z2045,Z3467,Z4100⟩,⟨Z1229,Z2364,Z3763,Z1229⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z1259 u27 27),Z2370,Z3774⟩,⟨Z459,Z1509,Z2794,(R Z3926 u76 76)⟩,⟨Z791,(R u108 (R u98 Z1836 98) 108),(R u59 (R (R (R Z3042 u27 27) u43 43) u51 51) 59),Z4012⟩,⟨Z1051,Z2053,Z3495,Z4106⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1322 82),(R u108 Z2474 108),Z3827⟩,⟨Z630,Z1539,(R (R Z2884 u55 55) u64 64),Z3946⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1901 u117 117),(R Z3175 u117 117),Z4031⟩,⟨(R u82 Z1115 82),(R u108 (R u98 Z2157 98) 108),Z3582,Z4134⟩⟩,⟨⟨Z300,Z1413,(R u115 Z2624 115),Z3873⟩,⟨Z680,Z1643,(R u59 Z2926 59),(R Z3966 u79 79)⟩,⟨(R u82 Z910 82),(R (R Z1979 u47 47) u55 55),(R u127 Z3254 127),Z4066⟩,⟨Z1182,(R (R Z2302 u47 47) u61 61),Z3635,(R Z4159 u117 117)⟩⟩,⟨⟨Z378,Z1478,(R u115 Z2683 115),Z3906⟩,⟨(R (R (R Z749 u11 11) u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),Z2972,Z3987⟩,⟨(R u18 Z985 18),Z2020,Z3417,Z4086⟩,⟨Z1215,Z2342,Z3706,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1286 u73 73),Z2376,Z3800⟩,⟨Z504,Z1515,(R Z2802 u117 117),(R Z3931 u76 76)⟩,⟨Z795,(R u108 (R u98 Z1840 98) 108),(R u59 Z3080 59),Z4016⟩,⟨(R Z1072 u117 117),Z2057,Z3505,Z4111⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1329 82),(R Z2512 u51 51),Z3832⟩,⟨Z634,Z1545,Z2904,Z3951⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1924 34),(R (R Z3200 u61 61) u64 64),Z4051⟩,⟨Z1126,(R u108 (R u107 Z2250 107) 108),Z3595,Z4139⟩⟩,⟨⟨Z310,(R u91 Z1425 91),(R (R u115 Z2642 115) u123 123),Z3878⟩,⟨Z707,(R (R Z1655 u95 95) u128 128),Z2943,(R Z3971 u79 79)⟩,⟨Z917,(R (R Z2005 u99 99) u111 111),Z3319,Z4071⟩,⟨Z1189,(R Z2326 u111 111),Z3644,Z4163⟩⟩,⟨⟨Z399,(R Z1494 u95 95),(R (R Z2721 u55 55) u61 61),(R Z3913 u117 117)⟩,⟨Z779,(R u98 Z1735 98),Z2992,Z3993⟩,⟨(R u82 Z1000 82),Z2031,Z3452,(R Z4093 u117 117)⟩,⟨Z1222,Z2356,Z3739,Z1222⟩⟩⟩,⟨⟨⟨Z159,(R u18 Z1299 18),Z2380,Z3808⟩,⟨(R (R Z588 u11 11) u44 44),Z1529,(R u127 Z2841 127),(R Z3936 u76 76)⟩,⟨Z818,Z1866,(R u108 Z3117 108),Z4021⟩,⟨(R u18 Z1083 18),Z2070,Z3538,Z4125⟩⟩,⟨⟨Z275,(R u91 (R u75 Z1375 75) 91),(R u34 (R u18 Z2557 18) 34),Z3850⟩,⟨Z653,Z1551,(R Z2910 u128 128),Z3957⟩,⟨(R u18 Z891 18),(R u98 Z1942 98),Z3221,Z4056⟩,⟨(R (R Z1154 u31 31) u55 55),(R u108 (R u107 Z2257 107) 108),Z3615,Z4146⟩⟩,⟨⟨Z329,Z1438,Z2647,Z3896⟩,⟨Z720,Z1659,(R (R Z2959 u105 105) u123 123),(R (R Z3976 u79 79) u117 117)⟩,⟨(R u115 (R u91 Z961 91) 115),Z2011,Z3328,Z4076⟩,⟨Z1197,Z2331,Z3680,Z4167⟩⟩,⟨⟨Z403,(R Z1499 u95 95),Z2753,Z3917⟩,⟨Z783,(R u98 Z1740 98),Z3003,Z3999⟩,⟨(R u82 Z1011 82),Z2042,Z3463,Z4097⟩,⟨Z1226,Z2361,Z3759,Z1226⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u18 Z1306 18),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3814⟩,⟨Z622,Z1534,Z2859,(R Z3940 u79 79)⟩,⟨(R (R Z825 u76 76) u79 79),Z1880,(R u127 Z3154 127),Z4026⟩,⟨(R u82 Z1107 82),(R u34 Z2122 34),Z3553,Z4130⟩⟩,⟨⟨Z282,Z1406,(R u98 (R u82 Z2583 82) 98),Z3860⟩,⟨(R (R Z666 u73 73) u79 79),(R (R Z1628 u31 31) u64 64),(R u59 Z2915 59),(R Z3961 u79 79)⟩,⟨(R u82 Z903 82),(R u98 Z1949 98),(R Z3225 u128 128),Z4062⟩,⟨(R Z1177 u95 95),Z2276,Z3619,Z4150⟩⟩,⟨⟨(R (R Z348 u67 67) u79 79),(R (R Z1469 u31 31) u61 61),(R u115 Z2679 115),Z3902⟩,⟨Z726,(R u34 (R u1 Z1669 1) 34),(R (R Z2964 u105 105) u123 123),(R Z3980 u79 79)⟩,⟨(R u18 Z974 18),Z2016,Z3339,Z4080⟩,⟨Z1211,Z2336,Z3688,Z1211⟩⟩,⟨⟨(R u1 Z415 1),Z1503,Z2776,(R Z3921 u76 76)⟩,⟨Z787,Z1799,Z3015,(R Z4008 u117 117)⟩,⟨Z1025,Z2046,Z3488,Z4101⟩,⟨Z1230,Z2365,Z3764,Z1230⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
