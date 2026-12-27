import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2565697 : Store4 := (node (node (node (node (node (lf 155655) (lf 97318457409680) (lf 1008927827197329564) (lf 3539315)) (node (lf 7674638256168252850312) (lf 614467) (lf 136904835915945) (lf 1523868)) (node (lf 17044242358287) (lf 14832771277) (lf 16712114409) (lf 1523813)) (node (lf 100067236446375) (lf 14832803989) (lf 3473729) (lf 100067236446375))) (node (node (lf 1171597) (lf 12416622741) (lf 123709890961617) (lf 3416479)) (node (lf 30238247673863) (lf 12027736542807803314182) (lf 129758144315562) (lf 113260301500446)) (node (lf 2214846489) (lf 936862535504150670) (lf 3227907) (lf 123159127523406)) (node (lf 11879653513) (lf 66526963769369) (lf 3490127) (lf 11879653513))) (node (node (lf 1171471) (lf 101167352135846) (lf 133056612303075) (lf 100065222246416)) (node (lf 101715094462613) (lf 13490512009) (lf 1990771) (lf 1876003)) (node (lf 123705863938201) (lf 6510223377) (lf 3522841) (lf 126458870415456)) (node (lf 129205167055019) (lf 52233044189259) (lf 3514795) (lf 129205167055019))) (node (node (lf 13892837519) (lf 136901614280857) (lf 128108608413863) (lf 100065759117336)) (node (lf 12550643867) (lf 129207314784459) (lf 66528306159701) (lf 136351119769646)) (node (lf 1876149) (lf 16309199059) (lf 3440943) (lf 136355683172466)) (node (lf 97318524477583) (lf 120410617757850) (lf 3441003) (lf 97318524477583)))) (node (node (node (lf 1543577607) (lf 63225610002451) (lf 6510338139) (lf 3252619)) (node (lf 3422740499) (lf 11953940565911115726914) (lf 1925227) (lf 15033663584)) (node (lf 10551960966121102950414) (lf 14832738445) (lf 7852630109) (lf 16241868914)) (node (lf 1384489) (lf 14564253847) (lf 3178821) (lf 1384489))) (node (node (lf 1269903) (lf 31339772796967) (lf 15101304993) (lf 3359103)) (node (lf 10671562903) (lf 15503843527) (lf 7315742797) (lf 15369224222)) (node (lf 6509830175) (lf 1712209) (lf 3326211) (lf 128656685744206)) (node (lf 15637749897) (lf 16711885013) (lf 3178841) (lf 15637749897))) (node (node (lf 43433863553039) (lf 1515577) (lf 893029) (lf 119856431841296)) (node (lf 119307280490633) (lf 15638143177) (lf 1666395090623021106) (lf 16643981347)) (node (lf 1008894837821472912) (lf 114912858284177) (lf 3490079) (lf 15435874405)) (node (lf 15906218155) (lf 12765570287955625001034) (lf 3342691) (lf 15906218155))) (node (node (lf 44532435656719) (lf 1116994424494424216) (lf 1044962122311188646) (lf 119856968712216)) (node (lf 14698143899) (lf 14698537163) (lf 136905641320661) (lf 119858981978166)) (node (lf 56628003282983) (lf 1744981) (lf 3162419) (lf 56628003282983)) (node (lf 96218677297294) (lf 6510321755) (lf 3285391) (lf 96218677297294)))) (node (node (node (lf 2617434119) (lf 133602945179827) (lf 6376087583) (lf 3449251)) (node (lf 5570453523) (lf 1745101) (lf 1630362445917274154) (lf 15704752234)) (node (lf 88521357582479) (lf 12322848423588720623686) (lf 208914994790492) (lf 15033172035)) (node (lf 7046832169) (lf 14497136790) (lf 3162439) (lf 7046832169))) (node (node (lf 1663131) (lf 1396146674501828646) (lf 1013430876934635680) (lf 3473791)) (node (lf 1253401) (lf 5973286983) (lf 130307430383788) (lf 136350046027806)) (node (lf 6509830161) (lf 5436465225) (lf 3514795) (lf 14630559834)) (node (lf 163834346430498) (lf 15101272217) (lf 3473755) (lf 163834346430498))) (node (node (lf 9961593105863934074886) (lf 66524279136297) (lf 1941733) (lf 126453501706256)) (node (lf 7969822190145161560200) (lf 58829174317131) (lf 133605898215603) (lf 113261375242286)) (node (lf 417827) (lf 1008921229322191048) (lf 3309861) (lf 16242221170)) (node (lf 1433647) (lf 121510733439179) (lf 3457383) (lf 1433647))) (node (node (lf 97316511015049) (lf 12550815898) (lf 8121032807) (lf 126454038577176)) (node (lf 121506572181645) (lf 1679437) (lf 1117027413064843444) (lf 126456051843126)) (node (lf 56628540137479) (lf 7852466261) (lf 3408183) (lf 56628540137479)) (node (lf 3288719377) (lf 123709890978005) (lf 3457393) (lf 3288719377)))) (node (node (node (lf 110511187435657) (lf 133053390684339) (lf 12986944728738600517712) (lf 3187075)) (node (lf 1237015) (lf 1630279) (lf 130307900137643) (lf 95668115193886)) (node (lf 87971601793166) (lf 114912858300615) (lf 3162371) (lf 15704342595)) (node (lf 12416524455) (lf 53332287332377) (lf 3162443) (lf 12416524455))) (node (node (lf 11611021453) (lf 101717107957911) (lf 106994141352965631956762658) (lf 10470162448)) (node (lf 48932092846089) (lf 7047159881) (lf 202317388120144) (lf 548899)) (node (lf 88521357598865) (lf 6510223437) (lf 3244303) (lf 133055537627226)) (node (lf 12550774955) (lf 123709622493337) (lf 3375457) (lf 12550774955))) (node (node (lf 96217938927759) (lf 8120639513) (lf 1612345848116297766) (lf 10470227992)) (node (lf 155037179535378) (lf 12175328519691929477186) (lf 1099011914909499570) (lf 15369355310)) (node (lf 1482921) (lf 63228026200147) (lf 3162411) (lf 133056342933606)) (node (lf 1360113478899417126) (lf 990912328639266970) (lf 3309929) (lf 1360113478899417126))) (node (node (lf 6493974569610265067656) (lf 466977) (lf 8121032777) (lf 10604478494)) (node (lf 990879889489084556) (lf 6241755149) (lf 1693419988130267224) (lf 1523779)) (node (lf 100617059377319) (lf 14295916693) (lf 3350935) (lf 100617059377319)) (node (lf 401425) (lf 121510733389981) (lf 3359091) (lf 401425))))) (node (node (node (node (lf 548883) (lf 97318457376912) (lf 1008927827197264028) (lf 3277173)) (node (lf 7674638256168252833928) (lf 680003) (lf 136904835670185) (lf 1278019)) (node (lf 10551681742394114621454) (lf 15906513101) (lf 16712114393) (lf 1876154)) (node (lf 126455515512999) (lf 16443416725) (lf 3506497) (lf 126455515512999))) (node (node (lf 1269901) (lf 16443187381) (lf 15101305049) (lf 3441021)) (node (lf 30238650327059) (lf 13893181639) (lf 129207784521898) (lf 119857371365406)) (node (lf 53328528793625) (lf 114363102478478) (lf 3260675) (lf 13825253454)) (node (lf 15637815465) (lf 12691792317210304249880) (lf 3539279) (lf 15637815465))) (node (node (lf 43431850270727) (lf 101167352135830) (lf 1876069) (lf 12483428368)) (node (lf 101715631349911) (lf 14564335817) (lf 1666395641519816786) (lf 15435874339)) (node (lf 123705863938193) (lf 123709085573325) (lf 3244315) (lf 128657893703776)) (node (lf 15772016811) (lf 51133398278219) (lf 3539297) (lf 15772016811))) (node (node (lf 13892968591) (lf 136901614182553) (lf 127008828350631) (lf 12483493912)) (node (lf 14698127515) (lf 14698520779) (lf 7852679253) (lf 12483739702)) (node (lf 125356406571176) (lf 133605361361107) (lf 3457327) (lf 125356406571176)) (node (lf 96768768688294) (lf 1810525) (lf 3457387) (lf 96768768688294)))) (node (node (node (lf 1543626759) (lf 1378131176212152338) (lf 6510338127) (lf 3375481)) (node (lf 5570224147) (lf 1679561) (lf 59930564976683) (lf 1278053)) (node (lf 10551960965571011592206) (lf 1695823) (lf 958573) (lf 16644522104)) (node (lf 3825541159) (lf 14161600663) (lf 3195205) (lf 3825541159))) (node (node (lf 1400975) (lf 31339772796951) (lf 15101272273) (lf 3383707)) (node (lf 12282175639) (lf 126457663258823) (lf 893005) (lf 126454441230366)) (node (lf 2214797329) (lf 53331750412365) (lf 3350935) (lf 133054732320846)) (node (lf 8560118009301034123400) (lf 14564368537) (lf 3211609) (lf 8560118009301034123400))) (node (node (lf 25840603750407) (lf 3825655849) (lf 958565) (lf 123154966773776)) (node (lf 7969714099905612644488) (lf 15638012041) (lf 134706483716307) (lf 100067235512366)) (node (lf 1008894837687255184) (lf 123709085573265) (lf 3522847) (lf 15436914790)) (node (lf 15906250925) (lf 12765570287955625000986) (lf 3359079) (lf 15906250925))) (node (node (lf 82209907429036952849072136) (lf 102816351084699) (lf 127558852591782) (lf 123155503644696)) (node (lf 120409073901723) (lf 15772278987) (lf 136905641320629) (lf 123157516910646)) (node (lf 56628540153895) (lf 5973385299) (lf 3277107) (lf 56628540153895)) (node (lf 1450033) (lf 6241869909) (lf 3375473) (lf 1450033)))) (node (node (node (lf 4764917767) (lf 133603213615283) (lf 6375989279) (lf 3473785)) (node (lf 99516339658901) (lf 1876173) (lf 1630361895557480490) (lf 16241623154)) (node (lf 720663361889681550) (lf 12322848423588720623630) (lf 3129438) (lf 827459)) (node (lf 3825541129) (lf 14094483606) (lf 3211591) (lf 3825541129))) (node (node (lf 1663147) (lf 1396146674501828630) (lf 1859683) (lf 3506559)) (node (lf 48930482233367) (lf 7047028807) (lf 7315726385) (lf 11677319203)) (node (lf 88521357631641) (lf 6510223439) (lf 3547567) (lf 15369715802)) (node (lf 102816082665643) (lf 16711885001) (lf 3490139) (lf 102816082665643))) (node (node (lf 10671497359) (lf 66524279136281) (lf 2007269) (lf 128652524994576)) (node (lf 1269787) (lf 58829979639883) (lf 134156727894226) (lf 119858445107246)) (node (lf 811043) (lf 941365585509941392) (lf 3326245) (lf 16643981413)) (node (lf 26941189349415) (lf 121510733439131) (lf 3506535) (lf 26941189349415))) (node (node (lf 114908697059465) (lf 12550750362) (lf 7047274569) (lf 128653061865496)) (node (lf 720662262378037388) (lf 6241755211) (lf 2039929) (lf 128655075131446)) (node (lf 88858040197222780681601030) (lf 14564368595) (lf 3424567) (lf 88858040197222780681601030)) (node (lf 401455) (lf 123709890977997) (lf 3482023) (lf 401455)))) (node (node (node (lf 109961364504713) (lf 12416622771) (lf 12986944728738600517664) (lf 3219847)) (node (lf 17044108140563) (lf 56630151028807) (lf 129207851638955) (lf 100066161770526)) (node (lf 87971601760398) (lf 114912858267791) (lf 3187075) (lf 16241279043)) (node (lf 11342766217) (lf 66526426865689) (lf 3195211) (lf 11342766217))) (node (node (lf 13758505101) (lf 101717107859607) (lf 133606435250403) (lf 86871082516496)) (node (lf 84628054252200188107210772) (lf 14027399367) (lf 202317388120112) (lf 13825064995)) (node (lf 123705863954585) (lf 5436448785) (lf 3490065) (lf 136354072559706)) (node (lf 129205167038635) (lf 123709622395033) (lf 3408225) (lf 129205167038635))) (node (node (lf 113810124972175) (lf 66524279021593) (lf 1612345848116068390) (lf 86871619387416)) (node (lf 10671595675) (lf 120410416455883) (lf 133605831098546) (lf 126455514972206)) (node (lf 1876137) (lf 63228026183699) (lf 3309867) (lf 136354877866086)) (node (lf 1360113478899417102) (lf 120960977617050) (lf 3342697) (lf 1360113478899417102))) (node (node (lf 7674566190327676371080) (lf 401441) (lf 8121032745) (lf 1277987)) (node (lf 990878240020267148) (lf 14027432139) (lf 1693419988130267192) (lf 13825949774)) (node (lf 127005338443943) (lf 14832836821) (lf 3375425) (lf 127005338443943)) (node (lf 97318524526737) (lf 123709890928797) (lf 3391859) (lf 97318524526737))))) (node (node (node (node (lf 1161964990027153414) (lf 97318323159184) (lf 995415378645057692) (lf 3309941)) (node (lf 1812111379) (lf 811075) (lf 1049465172316979368) (lf 13825704014)) (node (lf 10551960966121102983190) (lf 14027432077) (lf 16712016089) (lf 15436562534)) (node (lf 126456052383911) (lf 14564352199) (lf 3522881) (lf 126456052383911))) (node (node (lf 1400973) (lf 16443154581) (lf 15101305041) (lf 3473789)) (node (lf 30238650327047) (lf 127007486189767) (lf 1941613) (lf 123155906297886)) (node (lf 2214846481) (lf 114363102445710) (lf 3285391) (lf 15369617486)) (node (lf 12416524425) (lf 12691900403601361141784) (lf 3162451) (lf 12416524425))) (node (node (lf 25840603766799) (lf 101167352037526) (lf 827491) (lf 9664225296)) (node (lf 101715094462601) (lf 15638077641) (lf 1666395641519816754) (lf 15704342563)) (node (lf 123705863905425) (lf 114912858316945) (lf 3359007) (lf 133055940280416)) (node (lf 15772115115) (lf 51133398212635) (lf 3162467) (lf 15772115115))) (node (node (lf 113811198828687) (lf 833265998702641304) (lf 127558852821190) (lf 10201096216)) (node (lf 120409073885339) (lf 15772262603) (lf 8121131093) (lf 12214362166)) (node (lf 1368103) (lf 16309248211) (lf 3506479) (lf 1368103)) (node (lf 96768768688270) (lf 53332555817045) (lf 3506539) (lf 96768768688270)))) (node (node (node (lf 2617368583) (lf 1378164161560985618) (lf 6510338079) (lf 3408249)) (node (lf 3422773267) (lf 1745097) (lf 1630362445917470794) (lf 1876124)) (node (lf 88521357615255) (lf 44535523106831) (lf 958557) (lf 13825065027)) (node (lf 3825606697) (lf 14497235142) (lf 3293509) (lf 3825606697))) (node (node (lf 1663119) (lf 31339772698647) (lf 15101272225) (lf 3408255)) (node (lf 12282224791) (lf 1646665) (lf 130307900154029) (lf 128653464518686)) (node (lf 53328528744465) (lf 5436465229) (lf 3449251) (lf 136353267253326)) (node (lf 1400875) (lf 15101272265) (lf 3359067) (lf 1400875))) (node (node (lf 43432789794823) (lf 3825655833) (lf 1876195) (lf 9664503824)) (node (lf 7969822190145161576596) (lf 1663051) (lf 134706483716275) (lf 12483674158)) (node (lf 319523) (lf 123709085556881) (lf 3178789) (lf 15705350250)) (node (lf 15906218125) (lf 12765570287955624935450) (lf 3408231) (lf 15906218125))) (node (node (lf 82209907429036952849055752) (lf 102816283967642) (lf 127008761233574) (lf 10201374744)) (node (lf 14698373275) (lf 15772377291) (lf 134706483601589) (lf 12214640694)) (node (lf 56628540203047) (lf 6241820755) (lf 3309875) (lf 56628540203047)) (node (lf 3288719401) (lf 6510321749) (lf 3408241) (lf 3288719401)))) (node (node (node (lf 4765048839) (lf 133603213631667) (lf 1843297) (lf 3506553)) (node (lf 117108525703317) (lf 1876181) (lf 130307900334283) (lf 16644276344)) (node (lf 720663361889681550) (lf 12322848423588720590862) (lf 2040033) (lf 1876035)) (node (lf 7046897705) (lf 1777753) (lf 3293511) (lf 7046897705))) (node (node (lf 909820593553129612) (lf 1396146674501730326) (lf 63229100089443) (lf 3539327)) (node (lf 48932092846103) (lf 5973352521) (lf 7315529777) (lf 12214255651)) (node (lf 88521357631633) (lf 53331750412305) (lf 3383707) (lf 126458467762266)) (node (lf 11745468587) (lf 14564270233) (lf 3539291) (lf 11745468587))) (node (node (lf 11745239183) (lf 3825541145) (lf 1892455) (lf 133050571571216)) (node (lf 50029859659795) (lf 12175256455500821782594) (lf 134156727894194) (lf 123156980039726)) (node (lf 160535408869410) (lf 1008921229187940496) (lf 3162407) (lf 16644874360)) (node (lf 26941189316623) (lf 121510733373595) (lf 3539303) (lf 26941189316623))) (node (node (lf 114908697043081) (lf 102816283967642) (lf 7047274537) (lf 133051108442136)) (node (lf 8117288054694580748428) (lf 6241787981) (lf 66528306077785) (lf 133053121708086)) (node (lf 88859811084653856798556166) (lf 14832804051) (lf 3473719) (lf 88859811084653856798556166)) (node (lf 3288719377) (lf 123709890977949) (lf 3506545) (lf 3288719377)))) (node (node (node (lf 109962438246537) (lf 12148170901) (lf 12986944728738600452128) (lf 3375485)) (node (lf 17044108140551) (lf 56630151012359) (lf 129758144512202) (lf 12483543070)) (node (lf 87421510402190) (lf 113813078204559) (lf 3195139) (lf 16643981379)) (node (lf 15637749927) (lf 66526963769417) (lf 3359055) (lf 15637749927))) (node (node (lf 13758603405) (lf 100617327796375) (lf 128658297356515) (lf 9663963152)) (node (lf 84628054252200188107210760) (lf 14564270279) (lf 202317387923504) (lf 14630469667)) (node (lf 123705863954577) (lf 6510223433) (lf 3522833) (lf 15033213024)) (node (lf 15772000427) (lf 1794139) (lf 3473761) (lf 15772000427))) (node (node (lf 113811198713999) (lf 101717107875993) (lf 1612345298024710182) (lf 10200834072)) (node (lf 102815008792731) (lf 129206509478091) (lf 2007157) (lf 128654538260526)) (node (lf 1482925) (lf 12470404363979179180050) (lf 3326251) (lf 133056611369066)) (node (lf 1360113478899384334) (lf 120960977551514) (lf 3359083) (lf 1360113478899384334))) (node (node (lf 7674638247921714299016) (lf 175925618933792) (lf 108807751456828358694338600) (lf 11678220334)) (node (lf 990879889489035404) (lf 14832738507) (lf 1693419988130136120) (lf 14631256154)) (node (lf 127005875314855) (lf 16443449557) (lf 3408193) (lf 127005875314855)) (node (lf 97318524493969) (lf 123709890863261) (lf 3424627) (lf 97318524493969))))) (node (node (node (node (lf 1006706695) (lf 1466419) (lf 1008927826794610844) (lf 3342709)) (node (lf 1812127763) (lf 696393) (lf 1117020815994978472) (lf 14631010394)) (node (lf 10551960966121102983182) (lf 15906611405) (lf 1121530463204868280) (lf 15704997994)) (node (lf 126456052433063) (lf 14564352151) (lf 3547567) (lf 126456052433063))) (node (node (lf 1663117) (lf 1499191) (lf 123709890896033) (lf 3539325)) (node (lf 100615985504407) (lf 15503794375) (lf 893035) (lf 10604027934)) (node (lf 53328528793617) (lf 113813011087502) (lf 3293443) (lf 126457662455886)) (node (lf 15637881001) (lf 15101272277) (lf 3342675) (lf 15637881001))) (node (node (lf 43432789811215) (lf 100617260679318) (lf 860261) (lf 113259361976336)) (node (lf 119309428007063) (lf 14027399305) (lf 1666395641519685682) (lf 16241279011)) (node (lf 1008894837821505688) (lf 123709085573321) (lf 3473695) (lf 136354475212896)) (node (lf 11879686315) (lf 50033349713947) (lf 3309923) (lf 11879686315))) (node (node (lf 1187857) (lf 1116994424628740264) (lf 127558852821158) (lf 113259898847256)) (node (lf 12550660251) (lf 129207314800843) (lf 13724918087124272316500) (lf 113261912113206)) (node (lf 30239724216359) (lf 133055538430163) (lf 3522863) (lf 30239724216359)) (node (lf 96768768655502) (lf 53332555817037) (lf 3539307) (lf 96768768655502)))) (node (node (node (lf 4764852231) (lf 102816619602099) (lf 6376087631) (lf 3424633)) (node (lf 5570256915) (lf 1876169) (lf 1630362445917470762) (lf 15436316774)) (node (lf 88521357615247) (lf 43435743043599) (lf 893021) (lf 14630469699)) (node (lf 3288670217) (lf 14497235094) (lf 3342661) (lf 3288670217))) (node (node (lf 1400987) (lf 30239992635415) (lf 15101206689) (lf 3441023)) (node (lf 100066162573463) (lf 5436416071) (lf 130307833233612) (lf 133051511095326)) (node (lf 6509830169) (lf 53331750412361) (lf 3482023) (lf 123159932829786)) (node (lf 163830319898658) (lf 16711950553) (lf 3391835) (lf 163830319898658))) (node (node (lf 43433863667727) (lf 8120639543) (lf 1908965) (lf 15369109520)) (node (lf 7969822190145161576584) (lf 50033081294923) (lf 134706483585203) (lf 11677491246)) (node (lf 352291) (lf 123709085524113) (lf 3260709) (lf 16241279077)) (node (lf 1062946280693907596) (lf 12765570287405265141786) (lf 3424615) (lf 1062946280693907596))) (node (node (lf 79724190736521) (lf 12550815914) (lf 1908841) (lf 15369175064)) (node (lf 981886983952629915) (lf 1053962173398221003) (lf 1103514964915290292) (lf 15369420854)) (node (lf 56628003266567) (lf 6241853525) (lf 3359031) (lf 56628003266567)) (node (lf 3288719401) (lf 6510321741) (lf 3441009) (lf 3288719401)))) (node (node (node (lf 92919001391241) (lf 102266796671155) (lf 53332555800657) (lf 3539321)) (node (lf 116560313385109) (lf 125358554317000) (lf 130307900334251) (lf 10603487262)) (node (lf 87971601793174) (lf 12322848423038629232654) (lf 2031840) (lf 15435874371)) (node (lf 11879653543) (lf 66526963769429) (lf 3342663) (lf 11879653543))) (node (node (lf 10537279629) (lf 1396146124410372118) (lf 106993846205060452603936802) (lf 83572547584016)) (node (lf 48932092911641) (lf 7047094345) (lf 7047094321) (lf 1523747)) (node (lf 123705863954589) (lf 5436465169) (lf 3211535) (lf 128657491050586)) (node (lf 129204361732267) (lf 16711884953) (lf 3318163) (lf 129204361732267))) (node (node (lf 13892722831) (lf 8120639529) (lf 1612345848116297798) (lf 136349106503696)) (node (lf 155033153003538) (lf 12175328513094859710530) (lf 134156727763122) (lf 11677769774)) (node (lf 1417385) (lf 1728595) (lf 3326247) (lf 128658296356966)) (node (lf 25841409253391) (lf 120960977617098) (lf 3211625) (lf 25841409253391))) (node (node (lf 114910844690577) (lf 466993) (lf 66527500754985) (lf 136349643374616)) (node (lf 990879889489084564) (lf 7315628109) (lf 66527500640313) (lf 136351656640566)) (node (lf 88859811120682653817520134) (lf 16443416787) (lf 3522871) (lf 88859811120682653817520134)) (node (lf 401449) (lf 121510733455517) (lf 3539313) (lf 401449)))) (node (node (node (lf 109962438312073) (lf 16443154611) (lf 12986944728738332016672) (lf 3391869)) (node (lf 30238650343447) (lf 12027628456416746422278) (lf 129758144512170) (lf 10603749406)) (node (lf 1318945) (lf 114363102478534) (lf 3219847) (lf 119860592590926)) (node (lf 12416589993) (lf 53332287234073) (lf 3457359) (lf 12416589993))) (node (node (lf 112710479126669) (lf 828762948696850582) (lf 133056343867619) (lf 95667175669776)) (node (lf 84122774184073) (lf 15638012103) (lf 202317119488048) (lf 15033172003)) (node (lf 88521223381137) (lf 5436416017) (lf 3490073) (lf 15369764960)) (node (lf 12550791339) (lf 52233044189267) (lf 3490145) (lf 12550791339))) (node (node (lf 11745353871) (lf 136901614297241) (lf 128108608643271) (lf 95667712540696)) (node (lf 120407194837147) (lf 13893214411) (lf 8121131123) (lf 133052584837166)) (node (lf 1876141) (lf 14698586323) (lf 3359023) (lf 136355146301546)) (node (lf 1360112928808026126) (lf 990912328639266970) (lf 3391851) (lf 1360112928808026126))) (node (node (lf 7674638256168252850316) (lf 581699) (lf 136904835915977) (lf 12215091254)) (node (lf 1302559) (lf 15906480331) (lf 1693419987324829752) (lf 15033909344)) (node (lf 127005875364007) (lf 16443482325) (lf 3440961) (lf 127005875364007)) (node (lf 97318457409704) (lf 1008927827197329612) (lf 3473779) (lf 97318457409704))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b523b1c3650719 0x18fa3b2c64b03ea 0xc423b3c1f903e6 0x115a3b4c3330816) (w 0xe3a3b5c27f050a 0x11623b6c243099e 0xa5a3b7c14d02a6 0xaec19147718586)) (q (w 0x1d9c25f4773864e 0x1dde31585ca8eeb 0x15822a2c62b0a89 0x18ac2bd47798c22) (w 0x1df601583228ef7 0x1dfe02e83450645 0x160a2c2c5330b09 0x1e062a4827d0a62))) (q (q (w 0x17ba3c1c6110c1d 0x9f2307c60f0c22 0x10ec232478583f2 0x1e261da82968f0f) (w 0x13e22afc62b0abd 0x18cc289478b88e2 0x4242a485310f1b 0x14d431485128f1f)) (q (w 0x16e23c8c60b0a6b 0x18ac31447938c56 0x144c3cbc5b90f2b 0x182a3cdc41f0f33) (w 0x1e2c22b879d8eee 0xd0431d479f88e2 0x16342db85508f43 0x13f23d1c28902aa)))) (q (q (q (w 0x14bc2e847a58f22 0x90a3d4c45d0f4f 0x1e5430547ab8332 0x1eb617383d68f2b) (w 0xf5a3d7c19d090d 0xbec3b847b186ca 0x17aa3dac3250f67 0x1ee631487b78c56)) (q (w 0x1eee2388513097e 0xa5a3dec02d0649 0x152a3dfc3450692 0x170429d454b8a66) (w 0x1f060b681d88a77 0x90a3e1c1ad04e5 0x157c2f547c5842a 0x1f260f9827c8f8f))) (q (q (w 0x1f2e2b185f30a8d 0x1f3622e8165048d 0xf723dac7b5064d 0x1f3e17483270052) (w 0x1a8a3bac4710ee9 0x1a923e8c409081a 0x1f4e3e8872f0822 0x1f5609481250c95)) (q (w 0x107c27bc4f7097d 0x15ec2dc85eb04fa 0x1f6615487348faf 0x46a3edc34b0649) (w 0x18642b447dd827a 0x1f7e056811c8ad3 0x134a3f0c24f0461 0x1f8e1b0838f06fa))))) (q (q (q (q (w 0x12ea111c22309e1 0xe420f7c1ef08f6 0x172a3f2c2bb0586 0x1fa625c87e78f6e) (w 0x11c427f860f0975 0x27c08447eb894e 0x86c10b41238246 0x14bc2b181dc8fdb)) (q (w 0x1fc608485470fdf 0xe923f9c17f08cd 0x45a1d2c51f0b56 0x2a408d451f8152) (w 0x1fd628f86988b57 0x1b2a3fbc13b0a3d 0x17042df47f980be 0x10743fec5830ff7))) (q (q (w 0x20062f9859e8fff 0x15942d0c5c10b41 0x14b629685728acb 0x16e42d6c62b0b59) (w 0x38407186fc9007 0x201e099851e900b 0xa5a404c52b0b1d 0xaa418f480b868e)) (q (w 0x202e1f9880a901b 0x1e22407c62f0a25 0x19438f47898756 0x18438f48118da6) (w 0x205629785629027 0x1c823f7c7ef0b01 0x92411a481780c2 0x206e1a182969033)))) (q (q (q (w 0x15ec40ec62b0add 0x17da410c235103f 0x18c2411c4bf0a66 0x144c2b188258be6) (w 0x159a413c1dd0ac7 0x20ae0ee88298a66 0x187a416c17f048d 0x14c42a4482f8c42)) (q (w 0x1bac12787468a63 0x39c03081188a93 0x20ce03281e49063 0x153c10685250ad5) (w 0x20d62c482888a4b 0x14ae0aa852b0aa5 0x154e0df806303d1 0xf7241bc02903d1))) (q (q (w 0x17c08c483985d2 0x113422984d49077 0x20fe1c58326907b 0xbc137484187c2) (w 0x1e6420e484384e2 0x211e0158274908b 0x472424c1bf0da9 0x704250484b80be)) (q (w 0x213e28a8676909b 0x1672428c43b093d 0x21562dc88538c56 0xc922d7c6210b5d) (w 0xa8c19248578552 0x216e400854690b3 0x162a2b9c7790ae5 0xc7a1d2c289074a)))))) (q (q (q (q (q (w 0x1a623bcc325005a 0xf5a42ec6d10826 0x5fc0f4485f85d2 0x154e2a9869c90c3) (w 0x218e35884110e75 0x1cb2432c47108b5 0x422433c6b10826 0x1f9c25f47818f02)) (q (w 0x1d0420686aa90d3 0x21b621a86ac90d7 0x10d43a1486f8d5e 0x21bc206874510e3) (w 0x1aa4206873e90e7 0x113422984d290eb 0x18c0df81e490ef 0x21ee29785f090f3))) (q (q (w 0x21f601884a10881 0x21fe22883030961 0x2206146829106a9 0x182c441c62b0bb9) (w 0x221e0f8827c910b 0x1fbe0f887ef04f9 0x17f2444c7c70975 0xac03c45fd8c22)) (q (w 0x18ac2fc488b804a 0x17763bd85dc8bf3 0x1dee0ab815d04cd 0x1922299c5330c01) (w 0x204402d816d0fde 0x10420584090e3e 0x1ba40b687349023 0x1fbe0b687ee911b)))) (q (q (q (w 0x15c2447c5f90bd5 0x9ba2b8c5fb0c42 0x224e0d68891840e 0x183244ac21b04e1) (w 0x183627d8511105e 0x225e390840f0e5d 0x153444cc6190a31 0x1ac244dc155000a)) (q (w 0x18842fd489d89be 0x22862fc860a913f 0x15c626285710465 0x17362fd86210b99) (w 0x8fe0b28207047d 0x146628d85190009 0x19da28dc4df098d 0x1b2a2fdc24d049e))) (q (q (w 0x102c39548a3849e 0x102c37348a58e8a 0x102c38f48a78dd6 0x127244bc8970812) (w 0x5b422e48a985ce 0x10fe226843e9157 0x22b610382750dfd 0xbc457c0310945)) (q (w 0x22ce17383269163 0x22d6015802d0945 0x13fa45bc24f04f9 0x1edc2ce48b988e2) (w 0x14be29785808b3b 0x1ede205840d0d41 0x1edc39084130d49 0x22ee3e982e70f6f))))) (q (q (q (q (w 0x9f4297c52f0be1 0x76a45ec4bd0be3 0x103434d48bf8082 0x3a41f048c18dd6) (w 0x1b5420686989187 0x1d0c20686ac918b 0x178e2f985e2918f 0x177a464c19703c9)) (q (w 0x1f1c0ed45df8c42 0x232e03088a68f8f 0x233637d840b0dfd 0xc2c40b84091025) (w 0x5b41184813912e 0x1bf420486fe919f 0x1d04204873491a3 0x1d04205872691a7))) (q (q (w 0x169630c85a491ab 0xb542c486190b31 0xfc440542d58512 0xa8c1d382968b33) (w 0xe42405c393071e 0x23661d688d78546 0x12f246dc36507c1 0x18442e748dd894e)) (q (w 0x222644481dc91bf 0x60a470c42d022d 0xaa419347ab8f56 0x23961f983dc91c7) (w 0xa5a473c0290645 0xfcc1eb48e987e6 0x23b61bd829691d7 0x23be18087e5071e)))) (q (q (q (w 0x1322478c0650645 0x8dc21a85770a66 0x23ce17e83da8a67 0xa5a47ac15d0409) (w 0x76247bc3a7075a 0xa5a2b9c2350ae6 0x16c3b348f986ea 0x23a61f888e891f7)) (q (w 0x80610181570401 0x9d2101c061107d 0x10a408c48fd840e 0x240618c838c91ff) (w 0x17aa481c42f0231 0xc41914905903a 0x1242484c8ff120f 0xd1c40d490b8bc6))) (q (q (w 0x1f1e3e384bc9037 0x159a486c065064d 0x1eac12345679046 0x1c9420787329047) (w 0x1444c8588921f 0x21a422c45898512 0x1cea434c47102da 0x46244cc72d081e)) (q (w 0x103c373491180a6 0x103c33449138dd2 0x10cc26a49158cce 0x246610a8246922f) (w 0x197a48dc21504e9 0x19c248ec6cb049a 0x8dc48e824d02da 0x4f408c491d8466))))))) (q (q (q (q (q (q (w 0x113421e491f80a6 0x1ca42058742887b 0x1b4420586d49243 0x100414884029247) (w 0x100e01883268803 0x17d2492c0610235 0xdfc26949278b82 0x24ae173831e9253)) (q (w 0x207e119881f04f9 0x24b636580450c81 0x1f2292c52502a9 0x1d9a497c3010612) (w 0xf82498c1eb03ca 0x85426d48f391e6 0x24d6231843e9267 0x106a3d2c4df0f49))) (q (q (w 0x16bc31649378f32 0x24ee28983c91273 0x162249ec40907d2 0xaec23542cf859e) (w 0xc41eb493f858a 0x129c246494187b6 0x2516160801e9287 0xee61dd83b9052d)) (q (w 0xe4a1ddc30107b9 0xfa41e649478552 0x232646481e89293 0x72473c03111cd) (w 0x96427f41a5834a 0x4e408d494b8cbe 0x249e49385be929b 0x11d44a7c1f70975)))) (q (q (q (w 0x16342db855102aa 0x187428883710512 0x85426a49518bd6 0x11cc19e84b892a7) (w 0x253e23d894e92ab 0x121a4abc3650da5 0x81c26b495989d2 0x14c09c811292b7)) (q (w 0x107c42a83108227 0x256e26e895a92bb 0x19f24afc3330971 0x246a4b0c69901b6) (w 0xcbc20f491b838a 0x16e4199841e92c7 0x259628986290c56 0x24da4b3c62d0a25))) (q (q (w 0x1884316496987d2 0x187e28885130c3e 0x197a2c7c58f0511 0x55c2424621819a) (w 0xe3c11c85070962 0xa4427483a909ae 0x128c26682408c5b 0x55c0de818304d2)) (q (w 0xdf41c780ab0962 0x25ae14886d909da 0x115c28988250ba1 0x2ac32f482588e2) (w 0x25be10a86cc92db 0x1b64316896b09ae 0x56424285068c5b 0x1e24b5c2170fda))))) (q (q (q (q (w 0x14541aa80c3018a 0x141c473802904ca 0x72c0e6848504e6 0x25ac10984b102ae) (w 0x134c26b838f092e 0x30e14884e90752 0x18ac30588a309f5 0x10cc22b85cb092f)) (q (w 0x12c423881c90946 0x13741be838d0532 0x25ae36d82910db2 0x11c422b879d09fd) (w 0x1e4c2b7479d8db6 0x1e4e030811c8adf 0x94c1c982990f39 0x2bc030832692e3))) (q (q (w 0xeac32f89710712 0x134c21986cb072a 0x18c4289497192d6 0x209641286da92e7) (w 0x25c41c682990812 0x1b844b584d30866 0x1b4c31686d90186 0x1a64208882492e3)) (q (w 0x1fa63f4845692eb 0x184191832908e2 0x23dc1c6829912ea 0x134c21989710daa) (w 0x18b406186e112d6 0x1b6c14884a50db2 0x4bc4b240c38da6 0xeac36a865f081e)))) (q (q (q (w 0x1b641c6839511ee 0x30c36882ab0522 0x38c33e40c38da6 0x30e06183e10c5b) (w 0x25ae1c682eb0555 0x30c24a84d306fa 0x1e2c30784b88187 0x15de2c38576892b)) (q (w 0x25c628982330c6a 0x1b324bac12f126d 0x8f40c0426f84de 0x256621d895908ce) (w 0xe3c4ac81570961 0x136c1be86d90522 0x30e061843b09a6 0x2566191802b0945))) (q (q (w 0x18fa4bbc2ab0719 0x16e420c834100ae 0x25e628986290c56 0x17ac4bdc95512a1) (w 0x144c4bc86290c56 0x1b6c36b86b30d9e 0x25ec20c49798646 0x18a431585b90bd6)) (q (w 0x1b5c35986cf0a26 0xe541c6497b8db6 0x1b44199897a92fb 0xfa4204897992f2) (w 0xc0c17f82f1094a 0x25ee36c80c3052e 0x1a624bfc3330979 0x12ec289841111f6)))))) (q (q (q (q (q (w 0x18ac2f985eb0c62 0x11c422b85cb0ba2 0x128c21985150dc2 0xc8c14c86db0056) (w 0xe541c745cb863e 0x264315860b09fe 0x228c28989710c52 0x1b844b784710d96)) (q (w 0x103c36d82070a2a 0x25ec36a85cb0da2 0x1b6414b82ff0606 0x18a22e8c4a50186) (w 0x11c426e8513092e 0x23ee3c8878a892f 0x125c4b7c1830481 0x1b8411184f102b2))) (q (q (w 0x103c2e884d70a2a 0xbfc25285cb0da2 0x30c14b86db0606 0x125e4bd86d50db2) (w 0x172e12081590305 0xbfc24b83d70da5 0x1b640618297060e 0x5f40e28216892f)) (q (w 0x58c278848108ce 0x134c26d84a3043e 0xbfc25684970876 0x30e36c80c3052e) (w 0xc0c1f484a512f1 0xa5a24bc40905e2 0x1b6424b85d186c2 0x174224bc6d50186)))) (q (q (q (w 0x30c36c849705fe 0x145424bc0c312ae 0x1ee63dc851292f3 0x1d9c34c84bb0822) (w 0x25ee191805700c2 0x9643c8c79109fd 0x26061ca83b10cbe 0x2b44c1c2ab0721)) (q (w 0x1d9c0a1867c930b 0x18a431585eb0976 0x103c4c084310a26 0xd94369897b0da2) (w 0xc1c18186db08e2 0x125c06184a505fe 0x1b642e889790dc2 0x11c422b44978186))) (q (q (w 0x25ee28a86d492f3 0x12044c0c17d08cd 0x13ac10884d4930f 0x128c01783dc9313) (w 0x11943d7846c9317 0x263623784b88f5f 0x128c4c7c1c50d99 0x1b641b0829705fe)) (q (w 0x30e24b843b0186 0xfa424bc7990831 0x263e4c784a09323 0x26424c9c0c305ba) (w 0xe5436883330812 0x1b6414b899312ee 0x105449185129323 0x10642df85c10c66))))) (q (q (q (q (w 0x248c4bb8333072a 0xf8c18088e70da2 0x1b4c47982e107ae 0x1b6414b84151322) (w 0xb84475463392f6 0x12124bdc6d311d7 0xac3da4991833a 0x173c22b8299071a)) (q (w 0x1b64289862f0c22 0xb7424e84330942 0x102406186d9052e 0x264e36a86e108e2) (w 0x264c369802f11e5 0xa5c06182dd0942 0x163414449938db2 0x115c2db829b0b1b))) (q (q (w 0x134c0aa84330aa2 0x12fc26e84e5031a 0x174c2fa878b09fe 0x10642df85c10c2a) (w 0xf5a2dfc33308e2 0xf8c1f486d305c2 0x248c4bb83950b7e 0x1b3c36a89930da2)) (q (w 0xbc436d86d70d66 0x18cc37086d9052e 0x174e12c865e8b7f 0x128230ac4110a25) (w 0x1df616e83430efa 0x94c30a879509fd 0x264e21984d28f2b 0x134c26d821f09e1)))) (q (q (q (w 0x1b8412c879c932b 0x1e7636c89950866 0x5cc14488090aad 0x13fc22c84e504b6) (w 0x184430585cf0f16 0x1854314862f0c56 0x1acc36786990f2a 0x10cc37084710dae)) (q (w 0x1e420b9c6d9132a 0x5cc05686cb04a6 0xa6414d829d0726 0x1b84238840f0f3a) (w 0xec432f897b0db6 0x1df43688977072a 0xa5c17880c30b7e 0x1fd20b9c6330db2))) (q (q (w 0x96e08f812912c2 0xea414ec96b131d 0x16ce2e085b28aaf 0x155e0b980c30aad) (w 0x1b322dfc0ed07c1 0x173e25083e104d6 0x1846266896b0939 0x18a61eb82e712ed)) (q (w 0x248c315c3a712ed 0x18ce019849c8c5f 0x10cc412477d893e 0x136a3cec4d30f2b) (w 0xa643ce86110f2a 0x5cc06183a7071a 0x1b6a2abc5570dc2 0x30c14e461192f2)))))))) (q (q (q (q (q (q (q (w 0x197c0978968853b 0x1b6414e83950f12 0x155c36a81730522 0x228c12c896c853b) (w 0xe9c1f886288aaf 0xdec17683d68f3b 0x5cc14e86d312ee 0x202417385ce9013)) (q (w 0x135c14e86d30186 0xdf41bf86288b9f 0x5cc14e86d30b9e 0xac4818322853b) (w 0x10442508699005e 0xe9c3ce86d312d6 0xb9c46145cf8c5e 0x1b5446284090da6))) (q (q (w 0x30c14e862f0b9e 0x1e5c20e417382e6 0xf2a14ec3e90c2a 0x24e41e545cf81a6) (w 0xaa41c646158a26 0x214421d86328c53 0x5ce06181730c5f 0x41a319c0290235)) (q (w 0xa6418a4797808e 0x17cc1c8859f0f3b 0x144c3c786310132 0x17ce126827c8b3f) (w 0x18c6194834b0ee9 0x88a277c45309dd 0x114c278422388a6 0x1216227848489e3)))) (q (q (q (w 0x12c2243c44f090d 0x114425744b188a2 0x202640987d2895f 0xb62150c27f0541) (w 0xa0416b42d98502 0x6c60a781b085af 0x139a23ec44708f9 0x54410644e78896)) (q (w 0x82e0a8820a841b 0x6ba1aec28306b9 0x5340bb41af829e 0x5d60a6817482ef) (w 0x10e214fc27f053d 0x54c21b443982a6 0x48e2068122886f 0x2522409c8cb1181))) (q (q (w 0x18448448c38812 0x1f4640887d09197 0xb3a408c14f1135 0x102c4ae42cf8502) (w 0x242620489689207 0x1214ec40d0539 0x14a400245278a4e 0x147628e80048a53)) (q (w 0x12290c5210009 0x15340aa40058a46 0x15362a781548a47 0xa220aac55102a9) (w 0x18d428942898b16 0x14fe2e0853e8a27 0x150229ec5870a79 0x18642e245418b0e))))) (q (q (q (q (w 0x154630c85908a9f 0x15622aac6190aa9 0x186c2cd45598c32 0x147630d851c8b0f) (w 0x1482144c61b0511 0x17a400245218c12 0x15362f4854c800b 0x149a2c5c5b70b29)) (q (w 0x16dc2c645278b6e 0x15762bc855c8b1b 0x10e2294c5790a51 0xa1421b4439850a) (w 0x10e62228438886f 0x110221bc445086d 0xbc43e4441889a 0x5cc36c85d0888b))) (q (q (w 0xb7403083228af3 0x104436886990686 0xd343ba4591881e 0xb9424e45958652) (w 0xff433e459b89a2 0x142c28689508b6f 0xe442ab84ff09f6 0x10cc41282990536)) (q (w 0x1b3c36b859b09aa 0x14d423882f10d66 0x1b6c2c8880f0f06 0xe541d8894a8537) (w 0x170614c831e8a1b 0x1b4421982dd104a 0x14342cd829b09aa 0x1654238880f0f06)))) (q (q (q (w 0x164436d897310f6 0x155c3b688a28537 0xa6c26e822309f6 0x11c440787830a1a) (w 0xa4436d85150dc2 0x15e40b985910186 0xa6e0b983650da6 0xa6e14d80c30c5d)) (q (w 0x13ea286c2390fd9 0x21ec30584bb04ee 0x24722c8c9730a6a 0x13ec36586170aee) (w 0x2642ab80ad0152 0x164420887e30d32 0x81c26e8471094e 0x145426d84d30dc2))) (q (q (w 0x1b6414b86db087a 0xd8414d86dd0da6 0x25022cdc6d9052e 0xa5c2cd836307e2) (w 0xad43d1459b8db2 0x174612c827c8b8b 0x12f22f4c5350af5 0x149c2b646098f72)) (q (w 0x155c0b282448adb 0x13fc22d82491146 0x14ac2c782b5055e 0x139425c84bb03ee) (w 0x16442f5860b0f4e 0x1b3c36b853512e6 0xc8a30cc4710d66 0x1a641a1806105be)))))) (q (q (q (q (q (w 0x186420784110da2 0x1b4c28a86e1094e 0xbc414d86dd0db6 0xb8c1ee46198b36) (w 0x14541b289948c37 0x1b642cd82910c32 0x3da2cdc29b087a 0xdd4494461981ba)) (q (w 0x13541bb84da8c6b 0x1f8e31486d08edb 0x1b744a185e312e5 0xd844a086d28fdb) (w 0x18a2412c6d1081e 0x228e1b0887d874e 0x119a494c3fb0cf9 0x1644365846f047a))) (q (q (w 0x1374103809912e2 0x1fb4219876d09a6 0x1b4c169838f0aae 0x129c28a86e11282) (w 0x1b6414b86d11252 0xe9c14d86dd0b36 0x24e636c829706c2 0xca41a587670979)) (q (w 0x164423d852a9293 0x10e426985c909ba 0x130435986d70866 0x166c45189389297) (w 0x2092451c6d9052e 0x228c1b0887d1252 0x209636c82970b36 0x10cc18882990f5d)))) (q (q (q (w 0x1b643c687ed0b42 0x11ec23c87a290fb 0x24e61ab89929147 0x1eba4aec87b0979) (w 0xc4424682990866 0x12f42f588531106 0x2586194834d0ece 0x215e1a1806110ad)) (q (w 0x1d9c12c83371179 0x5040a1865f0c7e 0x10c433e88bd823e 0x1b8425389610b6e) (w 0x166c36c82d30a2a 0x16de14d86dd104a 0xd0c4b0c2a90ef1 0x20942cd85b70da2))) (q (q (w 0x25a62f4827c8b6f 0xb34169880d0da1 0x252c1c287ae92d7 0x115436c87ed0866) (w 0x25ac37086dd094e 0xf407c494b8dba 0x1454215894a92d7 0x16de14d85b70b36)) (q (w 0x11aa4a5c5290b4d 0x245a4b6c46f02ca 0x129c3044917840e 0xb3421987ec8c13) (w 0x1b641b283d7132a 0x1b4c1f982910536 0xa6e28a88250b6e 0x104436888570d31))))) (q (q (q (q (w 0xf5a2dbc6d3081e 0xfcc1b2885785c6 0x166c412829b0b6e 0x1e3429881048537) (w 0xb3e1ad82ce8b37 0xd6e20783cb079a 0xa5a2dbc2990621 0x1f8a412c6d91252)) (q (w 0x1df23f1c6d3081e 0x200418b4929894a 0xf0c2db838c92f7 0x72413745b786ae) (w 0x81c219877d0962 0x13ea137c4c70986 0x14442ab84ab1146 0x9bc1ab85b7071e))) (q (q (w 0x182c30e889f0b42 0x1b4429a89670f1a 0xda435986cf0dae 0x1b7c26f86d9052e) (w 0x209421883290536 0x16de0e484b084df 0x263e24e88a38946 0xe343148319087e)) (q (w 0x155c12c86209327 0x186434c46218492 0x17a413e81250d9a 0x19f44c983790c42) (w 0x9bc1a5863f0ece 0x209436c82970862 0x25a2137c6e10536 0x5043b3865f04b2)))) (q (q (q (w 0x186608f867d0286 0xe42137c6e104de 0xb4c43e46218132 0x252436d86d110fb) (w 0x14d42c885eb08e2 0x137c41284310652 0x129c370829b0dbe 0x1b424a4c26f0dba)) (q (w 0x1b6c45e899392c2 0x10bc2c884710cfa 0x1b7426f84a71292 0xa6c36f86e104de) (w 0x9be36c8297074e 0x250a2ecc58d0bb1 0x137c21a878b110a 0x22f61af8940910b))) (q (q (w 0x1b4c41286d9052e 0xbac36e426f84de 0x184431884350646 0x182c309877710f6) (w 0x155c26f806109f6 0x11c41c6838f0532 0x104434c87e30db6 0x155e369840f0da2)) (q (w 0x100a308c13b0b55 0x18408c811b0716 0x18c409b867c8c63 0x104436886990aae) (w 0x1b7c45e86d3081e 0xa5c14d826f074e 0x9be37088250db2 0x12e22abc4ab0f45))))))) (q (q (q (q (q (q (w 0x129c25c46318f72 0x2096173898e8fc7 0x12fa4a4c357071d 0x9ba4c7c27d0a5e) (w 0x174432f49978a2a 0x50c08f81410ece 0x24ee169893a8ba3 0x125a150c00f0541)) (q (w 0x2a41c744978666 0x266e1ab83c89333 0xd5c24e82cd0791 0xa824cec1730876) (w 0xa2418983110b26 0x13ea4cfc39d082e 0x268623d84bf031a 0x197a4d1c4a70a21))) (q (q (w 0x107c4d2c12f04b6 0xa641ab838c934f 0xe324d4c7690792 0x10cc26249ab86ce) (w 0x26be1538464935b 0xccc3cc825b0839 0x96e37083a10cbe 0xc424d8c0a90721)) (q (w 0x24da150c3130542 0x96e12d89b3934a 0x4524dac43b1329 0x10ec24e49b78152) (w 0x96e1f4825a9373 0x269a4ddc2a70721 0x269e199878d0ff6 0xdf61be836109a5)))) (q (q (q (w 0x26b24dec0ab0721 0xb41ee49ad840e 0xd724e0c119137f 0xd7626284c30122) (w 0x25024e1c0e307b9 0x271e36f89c586ca 0x271216cc2d90621 0xb344e149c987c6)) (q (w 0xe5c36786d7133e 0xbb44e1499f87c6 0x267c21a86dd1397 0x19f41f786d307c6) (w 0x1e342fe85a106ba 0x137c41a85a5101e 0xe7436786d707de 0xa641c845a5872e))) (q (q (w 0xbdc179848c933f 0x269c12d85a485e7 0xf8c4e286df0dc2 0x176a12dc25b0da6) (w 0x38c20345a58a56 0xa9c1c649a791b6 0x273e3fe841a939b 0xa9c3c382c90719)) (q (w 0xbb424e49d182e6 0xa344d349d3894a 0xd940b982ed0516 0xd74048894a934f) (w 0x1072048c4c3098a 0x1e343fd894b934a 0x96e199825b13ab 0xf724ebc4df1345))))) (q (q (q (q (w 0x276e07689d985da 0x277623682bf08cd 0x172e27882230b95 0x7144efc0e104e5) (w 0x278e2bd827c93c3 0x266a4f2c3571329 0x10cc4f2499b859a 0x174e2e987a493cb)) (q (w 0x12f43c384a70db9 0xaec3ba87670db6 0xa6c194834f058a 0x24ec4f2894293cf) (w 0x27964b385df05a6 0x10c24f4c5d10cf9 0x12e24f5c2c9058a 0xf72255c32d0956))) (q (q (w 0x130a316c2e10c5a 0x1b6c1ab84650866 0xd3c15d8775071a 0x23dc4f584310652) (w 0x21ec4f4862d04de 0x203c4b985850bfa 0x96c36a86d90a26 0x1dd637086df09be)) (q (w 0x174e1ca83b10ba5 0x162c1ee82cd0541 0xca4366815501ca 0x19f4238847b08f2) (w 0x129c4f485910862 0x1e342c285a10ba6 0x1b5c3ba86dd0a26 0x137c12d86d50d66)))) (q (q (q (w 0x19f22c5c6e10dbe 0x96c36a858b07ea 0xf1c1e1835a8b17 0x11e4261804306b2) (w 0x12fc21983150622 0x18fc3b3849d0532 0xd3418182fb1356 0x1b7c35986d70522)) (q (w 0x26aa1adc3290da6 0x1b721e1c28d0576 0x16541ad86db10fa 0x10c419483c3132e) (w 0x16bc2d0887b13d2 0x25cc2e985850bfa 0x144c40789670f1a 0x1b7c26f825b0daa))) (q (q (w 0xd6e2c586d30dc2 0x165614682a71355 0x9bc2ca843f0ef9 0x1b7433e84a507fa) (w 0x174c41789d70a22 0x162c1ad83e312ce 0x1b5437086df09be 0x1ee44f3426f84b6)) (q (w 0xd6c30c843086b7 0x9bc14d83ad0dc2 0x1e521adc25b0daa 0x1d8c4ca8299054e) (w 0xa3437086d906ca 0x1b322c5c29b075a 0x1b644f286dd13c2 0xa2c146840507c6)))))) (q (q (q (q (q (w 0xd6c14d858b0da6 0x96e12d86d504de 0x2522137c2151085 0x10dc261435b8132) (w 0x186610a82408b17 0x1b361fc83f7052d 0x19f431f80df1221 0x1dd608f86990262)) (q (w 0x127425183070b6d 0x1e5607489d88b6f 0xccc42247b98d32 0x1b543dc83e310fb) (w 0x14c096863e8f73 0x1a643fa81190cbe 0x1dd43dc47f5823e 0x11f23bac6d30daa))) (q (q (w 0xae41f683ef0bb2 0x12f420e841f0322 0x1e3443d87fb0972 0x167425e45d992e6) (w 0xccc25385d88f73 0x13cc36786d708aa 0x12324a4c6dd04b6 0xd5c16684c30a12)) (q (w 0x19f406f83db07ba 0x2766199841c891b 0x17f42ef87fb091a 0x10d440789670f1a) (w 0x1a6436989490db6 0x1dd436a86df0dba 0x19f406f89c0891b 0x1b4c246811f0d32)))) (q (q (q (w 0x1dd60c08466891b 0x91c122821b0431 0x21f407487f49293 0x1b5424683e30d32) (w 0x1043ce448d8da6 0x1eca3cec11d0722 0xea414b47b386e6 0x11fc23249e58766)) (q (w 0x1da414b829913cf 0x27a624e82cd05c2 0x14244f484330121 0x1294026841d07da) (w 0x167c2fe88010ff6 0x203c4b9878d0bb2 0x246199845509e6 0x242284c47f135d))) (q (q (w 0x1b3c36b86d9117a 0x1b4c24686df0d66 0x2792048c6d504b6 0x1b6409480910c5a) (w 0x96c369848d0daa 0x163c23a852a8123 0x1b3c36b89550972 0xfb41f789d30d66)) (q (w 0x25cc43d8129083a 0x1b54199878d0ff6 0x1b6c21f86d3091a 0xc043b840918122) (w 0x4a4422459f86f6 0x24436a833307c6 0x4a42ec4091891a 0x115427986cf0dae))))) (q (q (q (q (w 0x18b617189c28bb3 0x96c19984a70bb1 0x1b5c29545d98dba 0x138c28847718d66) (w 0x11d43b8858f07da 0x129c16889550972 0x1b3c36b87ed0666 0x14d430e85eb086a)) (q (w 0x1b7c2ec86db0dba 0x246048848d0daa 0xb462918559035d 0x123640785fd0985) (w 0x96a2ecc0470f01 0x2752048c0910a2a 0x2443b8c3e90666 0xa444cb40918daa))) (q (q (w 0x10cc24f49af851a 0x96c28a809093a7 0xb3e1ac82ce8123 0x26a642985ad1351) (w 0xa1e273828708f9 0x1f8a4eac301052d 0x84c26b49e98666 0xccc4a549eb89d6)) (q (w 0x1dc63b886d493db 0x14d42dc89ed0da9 0x2443b886d31392 0x1dc610a896e8123) (w 0x242284c43b0a11 0x1702048c25b0a2a 0x4d408c425b859a 0xaa423245c180b6)))) (q (q (q (w 0x27b602d811892df 0x27be36a83951365 0xc9a4f8c057064d 0x27d602b89f385d6) (w 0xef415489ab1102 0x1ef63de880c93ef 0x129c4b7887b1319 0x107436e84410b7a)) (q (w 0x1b544b0832913ee 0x1df436e498d8da6 0xce44a884a5094e 0x14d42dc841d067a) (w 0x263436d843f1212 0x1acc36786d7134a 0x27bc36a80910da2 0x924283498d8da6))) (q (q (w 0x22a436e49ef89ba 0xce44a884a5094e 0x24dc2dc841d067a 0x1b5c36d843f0a6a) (w 0x24436886b30d9e 0x27de19488449153 0x1b444d288a912c2 0x22a636a898d0122)) (q (w 0x20324c6c6cd07b9 0xa8c4d549f985d6 0xbac4ac49fb851a 0x264e048899292b3) (w 0x252a4fec2eb11c5 0x27dc4c9494b8652 0x239c1ee4993934a 0x27de174880c934b))))))))) (q (q (q (q (q (q (q (q (w 0x14aa4ffc2890b25 0x5ac22c4a0183ee 0x8a427d416b88ee 0x1424061899c88ef) (w 0x14261c385068187 0x30e4e880c312ad 0x15c4abc2cd0645 0xa8c0b98357127a)) (q (w 0xa8c0b9499d8ef2 0x176c303828682e7 0x12e425e81910a56 0x64419489608323) (w 0x130435986d708aa 0x20bc28885bd10f6 0x1e4a0c8c4a70b76 0x18142734287815a))) (q (q (w 0x269c3d645bb8b1a 0x26cc36a45db86ca 0x64406186dc8c0b 0x1b442dc85ad0dc2) (w 0x252c4b040c38122 0x30e04886d10186 0xc8a0c8c3710b75 0x252e02b85bb85d6)) (q (w 0x269e19483410c7e 0xd844d9c4e909a5 0x6460c8851093a3 0x1eae10a87ab1231) (w 0x26720b9c1730719 0x1fd24cec6d90f7e 0x10744ce863f024e 0xd841e580d3134e)))) (q (q (q (w 0x1e342d9817306ae 0x24436885db0da6 0x18141ca88a90daa 0x11d42a641738f32) (w 0xce427384b90c06 0x2554288819106e2 0x129c29a85eb0c3a 0x30c36d81730dba)) (q (w 0x1b5435986cf0dae 0x30e30288a90982 0x17ac25c833912a1 0x5cc36e84a70a6a) (w 0xe7435986cf0dae 0x18144c986db08e2 0xc7a061c0c30daa 0xb7c406417385ba))) (q (q (w 0x26541c287788a9b 0xc408c45db887a 0x1de2302c3270c07 0xbf447c463f8546) (w 0x82e2b5820a8d67 0xb522b5c927083d 0x25cc3f6887b12aa 0x24436786d7086a)) (q (w 0x270a16ac6dd094e 0x18b414b479985ce 0x25bc45e8961058a 0x1e6422082d50db6) (w 0xfbc1f683e30db2 0x30c1f486d30cfa 0x1b7c04886d10daa 0x30c1f486d31392))))) (q (q (q (q (w 0xdcc1b340c38daa 0x119416487ae85ab 0x1e6601483268c5b 0xa5a152c2a513cd) (w 0x12dc13e47ed8606 0x1e0c2bd841f09fe 0x1e3440785350ff6 0x22a649384be8feb)) (q (w 0x1f6a47cc7891361 0x174c37047db8552 0x265a2e9c0c30a2a 0x174c21883fd13f6) (w 0x1b444d7881b0982 0x254606186d90122 0x254436f863f0535 0x24436889af1036))) (q (q (w 0x17424a8c0c30db2 0x145437089510bd2 0x174c21849518186 0x206c29a857b0ba2) (w 0x1b6404886d1135e 0x271c06185150dc2 0x246061895107ea 0x30e18f83d10719)) (q (w 0x1d8a048c0910cf9 0xa8c1c645d18546 0x25462b4820c8ba7 0x11624c9c0a70235) (w 0x121a4cbc1650866 0x155a4cec2c90346 0x10ec3d749a789ca 0x13c40ae84b09363)))) (q (q (q (w 0x148c2ac81b09387 0x272606d8118938f 0x1b8a4f3c0db0cfd 0x210408e4a0384e6) (w 0x102437480e905d2 0x281620a8813114e 0x1b9a503c1bf04e5 0x14c4e44a098666)) (q (w 0x190433f869b1417 0x283608f81310252 0x129425384a10de5 0x28460d681da941f) (w 0x1ba2509c8291406 0x28561f183e907ba 0x12f250bc2590ded 0xb43738a0f066e))) (q (q (w 0x284c2fb4a0f80c2 0x247c320802b141e 0x283e02081f30052 0x284c2e18a150839) (w 0x204c0208a13941a 0xcd40f88029005a 0x283c37580610dce 0x9d2409c0530c82)) (q (w 0x204c3fc4a0f8382 0x11e423d85568ff3 0x1b2c0f888dc9027 0x9cc0e281bf0de6) (w 0x28660e28274942b 0x279c08c81370cfd 0xcc5014a1b8ff2 0x28763fc832313ce)))))) (q (q (q (q (q (w 0xf8c1f488390dd1 0x287e50d86eb13ce 0x1b8c09a8a150c81 0x10742de887b0cfe) (w 0x279c08c811f143e 0xca450d86eb0ff2 0x281437545bd943a 0x16f62de8a059436)) (q (w 0x284a297c52f11b9 0xcd436581f10092 0x9cc3208033037e 0x1b9c33f86e3026a) (w 0x286c3758a050b7a 0x16f63fc89e70232 0x149a3fcc0630645 0xfec14b49e781aa))) (q (q (w 0x7b40aa4a0587fa 0x1dfe16e877e9427 0x9ca50ac6ef02c5 0x10ec1be4a1b8382) (w 0x2876031832686fb 0x616464818503d1 0x4dc08c4a1f8386 0x6844a24a2181ba)) (q (w 0x228a4a2c07b00fe 0x1352451c9b90876 0x1442109c21309d6 0x24e44a14a2389ea) (w 0x132404688109273 0x152c2fc81db0206 0x23742fb85eb1052 0x26425188c710e6)))) (q (q (q (w 0x10fc1ab816902de 0xf8436a83910e8a 0xa4031859f11b6 0x1cfc38887cf0056) (w 0x1f4c35284550e7a 0x1edc18f83290082 0xe2c01483e08207 0x28963db831d0fa6)) (q (w 0x91c10d82730431 0x23140b688c1048a 0xac014806311b6 0x21ac18e81650fa6) (w 0xc7651287b70552 0x9342a483b70cd5 0x28960b281e89183 0x1e663db82a90f31))) (q (q (w 0xc041ee80ed0d39 0x19c3e987e506aa 0x20a418e81dc944f 0x256446388dd0bee) (w 0x289c18f83230082 0xd043db8455087e 0xeec1aa4a278d4a 0x1edc40687990fca)) (q (w 0x23bc47343bb8fa6 0x289a477c3d707c2 0xeec43588ef06ca 0x1f4c3db887500ce) (w 0xeee366867880cf 0x1f4c14b835f07ae 0x1f4c3db82e910ea 0x23be3db83450692))))) (q (q (q (q (w 0x1edc513c0570645 0xf843e948ef91de 0x28ae46f84589453 0x1f4c3db82e911dd) (w 0x167c01483d891df 0x28b6174831f064e 0xe343e987b710ea 0x28c61808354945f)) (q (w 0xa8c4778a2911ce 0x1edc42f87b7145e 0x1edc3e982e90fa6 0x223e44784b89453) (w 0x1ac444e84710986 0x17362e684c2913b 0x141a517c2e9063d 0x27bc2614a3389ba))) (q (q (w 0x17ac2c285f90f0a 0x4c40fc88dd0bee 0xd0414b89e5058a 0x1f4c3e787b693df) (w 0x1a9443a89ef0602 0xd7c1ab88ef0c76 0x28bc3e983650d5e 0x18ec1a0889d0f6e)) (q (w 0x231c25386a511de 0x1f4c1b286af10e6 0x154a3e7ca2906ae 0x17ac3bb845d02ca) (w 0x7e403388dd118a 0xa8c1c5829705be 0x21cc1a087cf0532 0x231c514836506be)))) (q (q (q (w 0x1a943e987b710ea 0x2562033c8ef0c76 0x21d415182970606 0x154e45d87b7093a) (w 0x7242a9887f1255 0xd7c21f849d0946 0x22ec3e987b706ca 0x24ac2cf838c8aa7)) (q (w 0xa8c1dd47cf8f5a 0x1f4c3db87ad0f9e 0x1154033855310ea 0xeee103884280cf) (w 0x18a244ec4a50979 0x17ac44e48bb945a 0x11044f7c55f0942 0x28a64b781f503ba))) (q (q (w 0x28b63db82e90fa5 0xd7c18386cd080d 0x11043e784a107ba 0x203443a893f08da) (w 0xac3e9879911b6 0x1aac1548a2d064e 0x7723e7c7b700ce 0xb1451449ef93de)) (q (w 0xca41ee8301052e 0xaa41938041101a 0x23bc31d887511b6 0x231401587d30f32) (w 0xaa4516832700c6 0x5943db80670d56 0xd7c45d47998f9e 0x19c35582a90f32))))))) (q (q (q (q (q (q (w 0x19e3e987b710ea 0x1bfa3ccc30111cd 0x1edc3e982e90b7e 0x123a3e7c067081a) (w 0x178c25d845903a6 0x76a45dc87b0f4e 0x159c0ee48ef9052 0xf7407686fe8acf)) (q (w 0xba4033840d0fa6 0x1eda514c7d30f6e 0x1d940ee4a2d80ae 0x117446285d51052) (w 0x104516831d00c6 0x21cc18f83230532 0x1edc406886b0aa6 0xf441b28067081a))) (q (q (w 0xc763e987cf1452 0x4942fb81031055 0x1d94151832911ba 0xd2432588c5008a) (w 0xa5c3db83d10ee6 0x21d41af8a290602 0x231c43587d3063a 0x19c20687cf0aa6)) (q (w 0x11040b289ee8207 0xb141948465127e 0xd943b9802b0206 0x1143b282a307a2) (w 0xa5c1a4864b118a 0x1f3c1af8a290602 0x1edc18e88750fa6 0xa8c50e8067081a)))) (q (q (q (w 0xf4418e8301052e 0x1f4c3e7835f1452 0x17c033c8750f6e 0x19c07488968207) (w 0x154e4248272863b 0x1bfc03380e70239 0x1d9408685528ecb 0x19c37f810303a2)) (q (w 0x1d96126881e8aa7 0x4623dbc82104f9 0x1f3e37f806701ce 0x2752081c1030aa6) (w 0x154e1f083dd06ea 0x87c10b47d38576 0x61240fc4db09a6 0x36c3444821805e))) (q (q (w 0xc943d983909057 0x243415481848f67 0x212608c8031005e 0x19c435c0e90231) (w 0xaaa43ac89710e7 0x23161c9838f057a 0xd94269821f09b5 0x231c10b84da918f)) (q (w 0x3ac50348c786ca 0x40c20580670df6 0x17c3ef49d5912e 0x28a60bf824493df) (w 0x474516c38b07c1 0x2754174890d00ca 0x28be03380e900ce 0x47451ac0db0d0d))))) (q (q (q (q (w 0x28bc03389d500ca 0x61251bc1030812 0xc9419182a90066 0x6140df86fc9473) (w 0x19c4ea8065015a 0x40c2048a2f146e 0x28f612687b69477 0x243401981e902ca)) (q (w 0x1940f58a3b0552 0x1ba405486690132 0x10245178a37015a 0x47c03389d50206) (w 0x243443c86fc921b 0x27540818409145e 0x19451b80ad1092 0x1812081c06713aa))) (q (q (w 0xaa4033860580c2 0x6740c04849912e 0x46a486c46508da 0x19a405489d59012) (w 0x462517c067049a 0x19a23e8c7d1146a 0x2a43e88a35825e 0x1cbc0338a2f13aa)) (q (w 0x27523e8c84911a6 0x1ba2424c067015a 0x1f3a3e8c8490fa2 0x1f3e3e884091012) (w 0x1e123e8c8c10dd5 0x205c08c48098256 0x19c07480670616 0x22b43b248178f9e)))) (q (q (q (w 0xac32581f10256 0x2a4453866b00a6 0xc7408b8099015a 0x1b54033881710ea) (w 0x9d437d48178206 0x45c0334849840e 0x7c43b24875863a 0xac323812d1092)) (q (w 0x2a42de866700a6 0xc7443a8099015a 0x102c08180670da2 0xaa4236412d902e) (w 0x19c030812c902f 0xc9c3e98322825b 0x212615382968fa7 0x4b609688730f9d))) (q (q (w 0x24323e7c165127d 0xd5c26448738552 0x66410c824290eb 0x22b64a4818302b2) (w 0x3a407384090df9 0x7cc0ec48c180ce 0x2304415806693ab 0x28be21a84c29183)) (q (w 0x148a51bc4a50941 0x27fc14f4a3b8ab2 0x7cc51e49ff84fe 0xc8c1518a30947f) (w 0x1f7c2de4a31864e 0x131a520c0671182 0x7d443444c7913e 0x2304174884090d3)))))) (q (q (q (q (q (w 0x290e41481d89083 0x4b404c811f147d 0x19a251fca4102da 0x1b4a520c66b0812) (w 0x290451f86d50812 0x19c05481031082 0x1b564608067023a 0x1134227896f0e95)) (q (w 0x28fe17488e29083 0xc9c1c585bf0e09 0x1b5408e8a3f05d2 0x17ca51fc8c100ce) (w 0x9cc46845f383e6 0x234c47188c10066 0x251a36ac6d5147e 0x1ece15488e30f66))) (q (q (w 0x23061b983850f69 0x1b54033831d0239 0x2346153890c863b 0xf8401982731199) (w 0xc74096810d112e 0x14ca469c6d500ce 0x243446a453382da 0x71449084410a66)) (q (w 0x40c491820704e6 0x229c096810d0132 0xe2c1ab8067015a 0x234c1b288a5063a) (w 0x141a081c6d5112e 0x40c1384485890a 0xc74033812d021a 0x7240e680348207)))) (q (q (q (w 0x1b5408188cc863b 0x233408782728207 0xac081812d00ce 0xe544cf410f8206) (w 0x40c030810e825b 0x6b451b406780ce 0x157c50882748207 0x17cc3b2857b040e)) (q (w 0x6b445f410f83e6 0x1b560b687408a67 0x58a3b2c4df0e71 0x10d426241cf839e) (w 0x127c17f84a2912f 0x124027863a914b 0x1a840228646914f 0x217404848a7914e))) (q (q (w 0x233619b84be917f 0x1baa469c04f0f1d 0xb8447246d58daa 0x233e467809091ab) (w 0x1e02472c36509a5 0x274414b4921813e 0xb0c16285069247 0x12943dc876893a3)) (q (w 0xccc251849f059a 0x28463a881628f73 0x79251bc0eb04e9 0x39c1394a3f8052) (w 0x291651f82729483 0x6ce35481630366 0x291e1e9837506cd 0x88a524c6a902c5))))) (q (q (q (q (w 0x11b2111c4d50eda 0x10ec2334a4b8876 0x293e09d811a949b 0x294629585c90871) (w 0x16c2529c2d30621 0x25ee1e4829912f6 0x9ca52ac0e70fbd 0xac08e4a5781d6)) (q (w 0xfa43434a59815a 0x297626f872a94b7 0x9ca52fc4df0ca9 0x39c08c8a618056) (w 0x299621a86f094c7 0x299e145828d0809 0x1ab2534ca5b0d11 0x2bc1c74a6b894e))) (q (q (w 0x6fc02a81e494db 0xd341a7829694df 0x55c0ae81b2869f 0xbd42e241b38396) (w 0x12ec28884b9031a 0xbd623884ba831b 0x154429145c583e6 0x105403389748aa3)) (q (w 0x29ce16983cc94e3 0x115a53ac0e507b5 0x129c31845cd8b9a 0x29de1f486a28c63) (w 0x29e616482bd0f0d 0x1dd253dc17d042d 0x7cc3dc4a7d890e 0x8543ba47b98d4a)))) (q (q (q (w 0x2924243869d0366 0x229414b876d093e 0x12c253fc43b0d52 0x134c2768a7f02ae) (w 0x2294153829706c2 0x10ec3548033093e 0x29fe14888a289db 0x844540c2230485)) (q (w 0x2a0e0ac84870eea 0x5f423381a70489 0x13c452484d5042e 0x29fc4ca838b1506) (w 0x72435481c3038a 0x10ec27684a31372 0x91410b44ed854e 0x1a6428a87b894ff))) (q (q (w 0x22d4350829903ca 0x13b40de849f0396 0x1a72276c2a90876 0x1df425888a5038a) (w 0x19a276c43b09da 0xa2c45147b98a2a 0x84426a84eb090e 0x70c0de890d1492)) (q (w 0x10ec236819d0066 0x2432541c4ed0f0e 0x6cc10b4a8583a2 0x22220d9c15d02fe) (w 0x1f431d88a703ea 0x1e1c23788b505d6 0x128c276846d02ca 0x10ec541849f094a)))))))) (q (q (q (q (q (q (q (w 0x13c426a81b30d32 0x121c14682c50596 0x13b43c3846d033a 0x12c40e681cb02ba) (w 0x10ec541849f114a 0x6cc23f89228367 0x229427687870d52 0xc8a0d9c43b1506)) (q (w 0x17419141cd85ce 0x9344b444ed8696 0x1ea44b94889825e 0xb1424347a9886a) (w 0xa3414883529247 0x2a1e01581e29507 0x28e2544c2190481 0x2a1c0f34a3980c6))) (q (q (w 0x6ce0d986ae950f 0x1f5431d81310d49 0x2a2e18184a08fab 0x1b9a546c3f311ed) (w 0x113c4c84a8f809e 0x232e21288ca9323 0x1e5a222c44d0889 0xb0c1e147978826)) (q (w 0x1036206878c8787 0x24724cac8771329 0x11242ab491d844e 0x204e22388128aaf) (w 0x27ea4d3c449134d 0x102c4ec4a918766 0x125e205849693b3 0x14249dc40f1275)))) (q (q (q (w 0x135229cc5210a72 0x10c2549c76d09e2 0x14543854a95869e 0x2a6621a8458952f) (w 0x1e8a54dc2e70fa5 0x11443be44a98952 0x2a7e0178a3e953b 0x2a8623389dd090d)) (q (w 0xc92551c05f1391 0x29c08b4aa580ba 0x16962d2847c954f 0x1c82554c8e70fbd) (w 0x1f72555c64b066e 0x2ac32d4aad80b2 0x127c45284b0955f 0x1d6423887609563))) (q (q (w 0x2ad63aa81629567 0x124a44ec87b1139 0x137426c4ab785a6 0x2ae6165801e89b3) (w 0x88a55dc0ab0485 0x5f421e4abd842a 0x186610a86191526 0x27fa55fc3fd11ed)) (q (w 0x137c3a84ac18736 0x2b160b18ac38eaa 0x13ba563c44d02c5 0xcdc3954ac986ee) (w 0x137c37b4acb8caa 0x2b3e16d88f6959b 0x13ea568c03104e5 0x7045224ad388e2))))) (q (q (q (q (w 0x27604e852895ab 0x16fa56bc0e507b9 0x28042c74ad985da 0x2b7628a86a495b7) (w 0x23b256fc02904e5 0xaf61c78393057a 0x13be10a820f09dd 0x23b655881cb093d)) (q (w 0x9ca570c1f50c75 0xcc19148af915e 0x168418b4ae38056 0xcc46d4ae58f1a) (w 0x23dc0614ae7805e 0xfcc1f882970546 0x19a574c66f00ce 0x19a4208865b1196))) (q (q (w 0x2ba6033842515d2 0x1962575c42500cd 0x2ba4033891507ea 0x2bb6392816295d3) (w 0x2bbe393816d0dcd 0x2bc607e802301ed 0x2bce20784110d41 0x58a57ac0ad0235)) (q (w 0x15941894af78e96 0xb34248456583b6 0x290e521851295f3 0x2bee37b816d0eb5) (w 0xd9447982bd07b5 0xafc164876295fb 0x7cc2f885c48593 0x116426e89168be3)))) (q (q (q (w 0x14b446f84fb0fc2 0x13c39049178f06 0x2c0602787f095ff 0x3dc079803f07fd) (w 0xac01081ce9607 0x2c160cf81fe839f 0x1fc03d81a103fd 0x25a6127896883ff)) (q (w 0x986130826315d9 0x3e2576c21509ad 0x15dc3f04b0787c6 0xf8c1ca84309613) (w 0x2c360d684909617 0x79419181ad15f1 0xfb42c74af980ba 0x6b45584b0f87de))) (q (q (w 0x2c4617684a29563 0x258a589c1b103b1 0x13045444963873a 0x294626f8a50962b) (w 0x7640ed800d02ed 0x2c5e008817482ef 0x2a1a20cca230831 0x1fcc0bf8aa10346)) (q (w 0x2c6609b8a629447 0x2c6e27d850b0975 0x5de291855502ed 0x4624abc04112ad) (w 0x70c0f24b1d80b2 0x2c862f1848e963f 0x792591c3e90839 0x17c0f44b2580c6)))))) (q (q (q (q (q (w 0x7e44664b2782f2 0x2c8e1a08b229653 0x1462595c1650fc1 0xce456d4b2d814a) (w 0x9440b3823095b7 0x2cb60518b2c84a3 0x5b42e289050fc1 0x2cbe0258526920b)) (q (w 0x76a598cb2d0a45 0xbc3e947cb8f96 0x1282599c4a3116a 0x2a1a59ac1c70396) (w 0x69c4c04b3782fe 0x2ce616683209303 0x9124abc9570921 0x1a4a59dc1650132))) (q (q (w 0x93c33f4b3d89be 0x15b62b6820c967f 0x277a5a0c9e702a9 0x150c06c4b43837e) (w 0x79c04840d98a42 0x7ac020816503aa 0x544046856c968b 0x15b614c832082a3)) (q (w 0x12825a3c02501f5 0x13406c44ad895a 0xd0419986469693 0x2d36240846a9697) (w 0x13ba5a7c04b13cd 0x7ec0f24b5186fe 0x2a3e547869a96a7 0x285e2fd8a170cc1)))) (q (q (q (w 0x209a5aac04f0211 0x93c320482782da 0x7cc4bf4b578cae 0x2d6617684a092ff) (w 0x2d6e4bf892713b1 0x257e4ec892712bd 0x2d7619988a913b1 0x1f225afc3e90c91)) (q (w 0x284a3fec9d90ffa 0x5f45444b618b1a 0x59412482449513 0x194a5b1c1dd04fa) (w 0x64c2914b6585a6 0x21ec25d41938a32 0x2da62958b0e96cf 0x9125b5c09501e9))) (q (q (w 0x7cc4b44b6d8336 0x2dc601b807a96df 0x17125b9c4b10941 0x6642334b75894a) (w 0x14842a180d696ef 0x4c431c40d7811e 0xf3416783ca8a43 0xf2e44987e0859f)) (q (w 0x1a521e6c4a70e51 0x93c3964543967e 0x93c55a48938dce 0x2540684a15942a) (w 0x44e06d8112956b 0x1cc435e870f0f45 0x2de61f48736967f 0x33a5b6cb6d019d))))) (q (q (q (q (w 0x1041904b7b8336 0xf7e1f183de96fb 0x2a620e3c1c702c5 0x2b4c3854b7f82da) (w 0x6045504b818e0a 0x1bec027869c9707 0x2e1e0b281aa970b 0x1f1e0d684a50f8d)) (q (w 0x2e26094812f0cb5 0x2e2e33183a10e15 0x3cc07c8381012d 0x2e3643f84a08703) (w 0x190a5c7c62d0721 0xf625c8c109008a 0x21045c743d981c6 0x27dc2ca4b8f8552))) (q (q (w 0x25bc31687af1246 0x248e22a82a91082 0x2a224fbc455171d 0x113c2324a8982b2) (w 0x2e4e1548390971f 0x1e425cac1c50945 0xaa43da479188e2 0x2e6605588ac972f)) (q (w 0x23725cdc4a705e9 0x129c30f4b9d8682 0x2e8601b8b06973f 0x2e8e0be81a308cd) (w 0x16ea5d2c0db022d 0x14c4354ba780c2 0x180e029860290d7 0x1a1257ac05315e9)))) (q (q (q (w 0x2db400e4ba9892e 0xb1c00f4b6d819e 0x45a163c07900fe 0x2eb60568bab8c66) (w 0x294a55cc1a91571 0x4d45054a53881e 0x2c062098b009417 0x258a5d7c20f04e1)) (q (w 0x1024591440b8816 0x169622385a48813 0x2942168c14f05a1 0x104c469496382a6) (w 0x18660ac861891a7 0x134a528c40f15c9 0x103c5394ae58876 0x112e225896294e7))) (q (q (w 0x194a167c40f059d 0x7240b1496393ae 0x2c8e25387428393 0x2ec632183370df5) (w 0x183e17a860f0f15 0x2a825d9c4df1565 0x141054bb582fe 0x6360c684fa800b)) (q (w 0x123c27d818b05a1 0x1ddc441878308b2 0x137c25d85eb0bde 0x1b7423884a7086a) (w 0x1b5c37086db0dbe 0x116400a89fe8417 0x188614c8620802b 0x248a36bc597053d))))))) (q (q (q (q (q (q (w 0x1b6e4b78817033a 0x265236ec9cd052d 0xd944a089238c6a 0xc7c14c8978939b) (w 0xca42dd8b4a93ff 0xbac5c685ba976f 0x2e3601981e48b77 0x2c7a0bcc179150d)) (q (w 0x16143e44b1f80aa 0x2eee09786629773 0x246c21e8baf1525 0x21fa5d7c0e7042a) (w 0x79425083230396 0x72e0e182eb00c6 0x263202cc0591299 0x105428b494d81c6))) (q (q (w 0x227644e84a0977b 0x2efe07380e10cf1 0x12fa5e0c4c11159 0x70c588456b8ad6) (w 0x2f0e09f80f29623 0x1a825e2c1290cf1 0x7ac5434bc78252 0x2f2e0708bc49793)) (q (w 0x1ea5e6cb350409 0x87407d4bcf8032 0x2f461c180fa843b 0x221a553c133154d) (w 0xdcc4c145e98bd2 0x260e4628367051a 0x70c45a88ed03c9 0x2f4e056898291db)))) (q (q (q (w 0x208a57ac13515e9 0x4bc31b4bd589a2 0x18d41ff4bd78262 0x2f6e09486a897b3) (w 0x1c7a52cca5914ad 0x2bce57986a30826 0x1c925eec3a709e1 0x1c9a5efc6a90826)) (q (w 0x199a5f0c6ab0826 0x13fa5f1c65b0826 0x1ddc3c184571582 0xcec19f857b0afe) (w 0x11c40fc898f0f0a 0x1044355433b84b2 0x1044399433f8e6a 0x103c3934ac18d52))) (q (q (w 0x103c3244be58e6a 0x2974207876497cf 0x2fa607487928ecb 0x273603385151399) (w 0x1ee4278815d16e5 0xf5c1f88ae709ae 0x273421e88eb05da 0x1282278c36500ce)) (q (w 0x1ee61518be116ea 0x17ac3dc81e9117d 0x141c43389790eee 0x13c4266823d0472) (w 0xa457382990866 0xa8c5f082c911b6 0xbb41eb83f1052e 0x23dc1c780ad0ec6))))) (q (q (q (q (w 0x19c4e6843d11d6 0x1a62164c36510ee 0xc7a278c6d30822 0xe9c1c486999036) (w 0xe1c4ca47b980ce 0x1de24e6c3af074e 0x19c1b0838b1036 0x1a7420886fc96e7)) (q (w 0x19a4208865a96eb 0x2dcc4998b7497d7 0xb240568ac115e6 0xd841c586989267) (w 0x182c58d469980ce 0x25e45f6c7770bd6 0x218c0f9847104b2 0x19c0e5851509e2))) (q (q (w 0x263a5f7caf3067e 0x2fba5f8c47104b2 0x1ee434c838d0532 0x24cc219843d05d6) (w 0x2ac5f58ac115e6 0x2dd234cc2c9015a 0xa5c16f87f90f56 0x2b0403388d906c2)) (q (w 0x2f723d5c2c90d32 0x134c1c78211075e 0x1a6403387ab09b6 0x206c1b0880a8f57) (w 0x2fbc5f547b98686 0x18c5ea838f0762 0xbac18f83230532 0x1ee43d58433087a)))) (q (q (q (w 0x19c16486991582 0x1eac0308aa88f57 0x2aa621780669267 0x1a64030811b1266) (w 0x10b431947ab8f56 0x2bcc34c806711c2 0x2fc2319c2c90f56 0x47c48a89311762)) (q (w 0x46c52787dd005e 0x145444c8af30fbe 0x269c17a47dd80ce 0x21ec3b7876b09f6) (w 0x15fc2c087770f06 0x73c13e81890af6 0x47c09d891504b2 0xa41008767022e))) (q (q (w 0x11c43ee805300be 0x2ebc25788990422 0xa2c15685151502 0x19c31983910556) (w 0x2bcc34c8be5121e 0x1f7a0e7c2c90f56 0x73c257c8b51162 0x73e16487ab15e6)) (q (w 0x2c9c0f280311799 0x17c556884b0386 0x73c21e84d11046 0x2bcc34c88c500ce) (w 0x1aba0e7c2c90f56 0x17c2164c6ab110a 0x18740c64633894e 0x178444187830bd6)))))) (q (q (q (q (q (w 0x11c444289430736 0x25f20c6c435094e 0x28bc27c829906ae 0x1ddc2fc878312f2) (w 0x11c421a861d0c46 0x1a6648083d68bc3 0x221416484110e71 0x10d432a42c9867e)) (q (w 0x220c278897915f2 0x7ac0f981f90eee 0x22e43f582990c16 0x2fac1668259063e) (w 0xcfc1ca83b10592 0x1dae03384a715e6 0x1dbe39b84110d59 0x8123d5c4110c91))) (q (q (w 0x13b451f881b02be 0x20fc45688c90ff2 0xd7c0768029005e 0x73c033885f07ba) (w 0x17844eb47dd85d2 0x1d3456187550ff3 0xc7a411c74b0ea2 0x19c21288e7145a)) (q (w 0x144241fc7dd05d2 0x1d4456187550bc2 0x1d2c3a68515094e 0xfc441f88d9052e) (w 0x19c3ee83e307e6 0x215c47b45e1839e 0x1caa3eec067070e 0x21bc21a883f8826)))) (q (q (q (w 0x12e42f588831286 0x104c3944857894e 0x20fc357485f8d5a 0x17e41ab8a2e907f) (w 0x12e416685eb07ae 0x129c23884df10ae 0x2a1a42bc83f10be 0x116445f81eb02ca)) (q (w 0x16143bb88bb04fa 0x185c3058613023e 0x96419484fb0862 0x219c23884df10ae) (w 0x2ac3ee8be30a2a 0x10d42538bdf00ce 0x2f8442f81cf107e 0x22843c547dd8bc2))) (q (q (w 0xebc43384df145e 0x173242bc067072a 0x1454433847109be 0xd5c42b83910532) (w 0x10d403387dd118a 0x2f8442f81cf107e 0x137c3fc45cd8bc2 0x1f7428a88668fbb)) (q (w 0x217c41f85cd07c6 0x73c03385e117c2 0xbb421f898a8b9b 0xbb42db85cd039e) (w 0x17360e7843f0b9a 0x1daa2f0c3ad13f5 0x73c03383a71036 0x218c3b78ac115e6))))) (q (q (q (q (w 0x9cc5cc476b8b9a 0x47c2f8825917d6 0x19c21888e715c6 0x1fe619f84f115e6) (w 0x2fc427d812b14bd 0x32a42bc47104b2 0x974405801d06f2 0x9765f580ab16da)) (q (w 0xd0c40d842f10ae 0x1e0c3fc83290696 0x13c40f985c50bde 0x2bcc2f08ac1067e) (w 0x1f9c17a47f980ce 0xa640b281eb10ca 0x2b8c19281e903ca 0x7e452f47e780c6))) (q (q (w 0x11c412c885709f6 0x12e42f7878304ba 0xd2c1a1881b085e 0x1dac3fc87e70652) (w 0x73c57985e11582 0xcfc431847100ce 0x9762e6876f094e 0x1dae39c84110d5d)) (q (w 0x218c12e83e30fb9 0x1dbc0e7876b067e 0x97603385150b9a 0x12741a1831d0961) (w 0xbac4ac88b51162 0x19c2e68af304ba 0x1e7a12ec1cf087e 0x10d4442825b84b6)))) (q (q (q (w 0xc763a8874d1586 0x1d3456184a70929 0x223c517449588e2 0x1eac57045cd894e) (w 0x26fc08e479f83ea 0x1f9e05687ab81d2 0x3a44f78a591159 0x1fe612e81cf015a)) (q (w 0xc4456842f11e1 0x1843ef8a550236 0x9740e78067015a 0x116c09688b89017) (w 0x1e0c2bd877708e2 0x202c5e948578afe 0x73e0e7825d0ff2 0x186a12ecb730719))) (q (q (w 0x3b41ee461b81d2 0x104c37d47f985c6 0x103c37e480b8cf2 0x2692442c6fb10df) (w 0x7cc0ee488f85d2 0x18b65c7862c9143 0x73a456c0e91381 0x11043d748bb92c2)) (q (w 0x23861b288bf870a 0x240637d84130d39 0x2f8c2fb82591771 0xe4423780ab0976) (w 0x7cc45d81cf08ca 0xf74071880a9267 0xa9c14b87f905c6 0x1104511885d1266)))))))))) (w 0x10b44a0836506be 0x219c5ef81cf023e 0x22ec033885f094e 0x1017))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2435213440149367177222),(10,59485062437019639940388342522091995207),(44,788217356233130129),(51,1835103),(72,11677712430),(78,123615100178952994213257234),(97,8154447287659232092358),(107,3062456772504903180294),(108,3320711189536635502598),(129,129206173147179),(135,463036120366140920919899684878),(137,716158662683574417),(145,10551974489564368805902),(150,10067058759),(168,513446644826726406),(170,222108060024866),(181,13208413748962376736809),(185,1058460275534569670),(186,10847144907794660253702),(187,6125540270295956640532462764884002),(188,100617126535337),(194,1035927981598785678),(198,20106926480519427773231094058375725081),(200,63140763971218915807341201539184787522),(201,30225580717307330694291462),(210,109963579097225),(215,19998818347),(216,19999309867),(217,1058472916629209118),(227,1026919682966642856),(228,1067478468093370536),(229,15772278959),(230,1058466322915647630),(231,15436537951),(247,1657391190573965353),(255,62870562861605474578579596),(256,11879694480),(257,950373334385942679),(261,74962330094207452573990958),(262,168232929878034),(265,1121529913046163637),(270,8117382642381584810124),(273,1117026313418776754),(287,828762946816860199),(296,11437526291494759424041),(301,515045622718517791443739410507),(302,73450656229777666173231199),(304,9187406391946964574286),(311,16308986039),(323,113811735699610),(324,14499591248083033849922),(333,1094498417932353582),(334,436899197002973215),(335,1468216364308684806),(336,827042477460491789297842208840),(338,1121523315976560841),(350,1026942225169875094),(355,53198934889711963091353740),(356,4908912642394062402640655808135242),(359,57491443542417847953778846112267059206),(360,54978668748840),(362,133055538471123),(363,1486246156383649867),(364,6775141880085588885621298107613254),(377,1630361895557636173),(378,1657391190574424112),(398,5030636815415238382296065257562200),(413,2454426607916706313136787863773190),(415,1035947771666677855),(423,1026944424327389329),(429,14496194583),(430,111838108835827811588194388),(446,1094503917571219669),(448,6641548528797816651916),(466,297135835857880420980431011864),(476,1026944424662892697),(477,1531955),(481,133055538405577),(485,11437823565354385104934),(486,128656685768782),(492,990912328639266973),(495,986403780672307293),(512,123160135155868),(513,113812742299790),(516,1585320401255530513),(517,12987052816778052313120),(518,28723388447),(524,7708187195749282681807231766986832),(539,194620672491619),(540,194621209362531),(542,15705358563),(543,16242229475),(544,16242262243),(546,133056746512539),(549,544999883187970088),(571,113643491678315715204898855),(574,13282196222757367775272),(578,75264635318065311360942248),(579,136355079848104),(582,522480785271013458),(586,614091408131742918753139753040),(587,53332488683599),(596,269903271019614747955890028578),(597,202317119479885),(598,1058458625931321514),(599,129207784366239),(600,15906472108),(611,1878064824006098994),(620,1094498968359288949),(627,1675405039932162132),(630,1013423729169260689),(631,1103498469489172659),(632,981880386882363438),(635,13577348622738778431536),(644,9187577554573945405591),(646,102266997989527),(649,3539038),(652,1751936541212688390),(653,1666398390298755122),(654,1769950939722170374),(655,87971601793177),(656,85771571437601),(657,213311967002658),(658,4206308036808745959442),(659,1823994135250616326),(660,1842008533760098310),(661,224856839094306),(662,3449143),(663,176478797561904),(664,3514655),(665,1360181105307025455),(666,3383390),(668,193138595101796551330933891078),(669,3514641),(670,3547409),(671,3514649),(672,3547417),(673,136351656935481),(674,3383583),(676,1117015865104793657),(677,3547423),(678,127007553347789),(679,3187043),(680,179776862355490),(681,8412701700842472407194),(682,3186983),(683,4021768550024229486626),(684,3186987),(686,3350827),(687,3383599),(689,2482270),(690,232756908816962640674497576974),(691,3837283081693209870350),(692,3186995),(693,31435650401717407048925216),(694,936862535503691847),(695,2892087),(696,35063091961344752762634262),(697,16926990832651539952484374),(699,3547447),(700,8966176077898883383342),(706,3547457),(707,3219787),(708,247613398103517356855681761286),(709,111838699131638170830815314),(710,14942313105852063088706),(711,15052993570294320398402),(712,544999333834850398),(714,1089998118048170185),(716,8412728729038447321295),(717,423355959239458838),(718,3023183),(719,125359158403281),(720,3514703),(722,4427691511731091472418),(725,87971601784974),(726,3383643),(727,3416411),(729,3514715),(731,129207784677578),(733,1058459723429658766),(734,12215115830),(735,120410617757883),(736,932332544577454225),(738,1657391190574424111),(741,74962440756647601322213550),(742,35063092001903540909523024),(743,12765845008632473411666),(744,1094495120471482569),(745,118761350357193),(748,232756605736840407239085965329),(749,5030639291295353936622258688229583),(750,2974017),(751,3416427),(752,1089994819513213129),(753,3481963),(756,423369154452783121),(760,4464598511226074816544),(761,1441182120482701337),(764,3383667),(765,136349642858551),(766,3449203),(769,111611168940177),(770,113812742340767),(772,58830180974640),(774,4464634542775094444088),(775,4464634542775027302448),(776,123705729687694),(778,423388948615282714),(780,74962366987671961165291689),(781,120960977576095),(783,63778922938460),(784,14496096279),(788,127008090243279),(789,8486515700934635012296),(790,1117019716349272262),(791,133606502392039),(792,58830852178000),(793,4464594007626447446048),(794,133605831188693),(799,13960339657),(844,8117553799511947223247),(857,1026942225236975816),(870,1026942225773822109),(874,8486511180284925698087),(875,1837511533753065478),(877,1117025763998843087),(878,8523422701530337919180),(945,133605361385670),(946,8929206029652008542303),(947,11678122033),(948,1504255607157899334),(949,1089990967195222111),(950,133605831123122),(951,1053962170176192607),(952,73450729886136926427529384),(953,113813011112078),(954,8560329705972183711912),(955,3383655),(956,13960339654),(957,136351858475181),(958,15839617250),(959,1058459725644292241),(960,28411823012470417455759374),(961,3449209),(962,175925618802705),(963,1094503917638443206),(964,125358889861273),(965,1693419988130259032),(966,3506270),(967,423355959239426062),(968,544992186069614648),(969,113810125045910),(970,129207382007967),(971,10551893412126692425745),(972,121509928083611),(973,436900846807679008),(974,827009234103651465859982557263),(975,8043492064049701986351),(976,711647912471961630),(977,30226244885683271100596258),(978,544998783139381304),(979,3481959),(980,4243233078744483151910),(981,120960977199254),(982,1058466873409683663),(983,9150625517433353994438),(984,133605428519114),(985,1040456872140914830),(986,8412692695292820635790),(987,2066283060625804623894),(988,8966144564246968131734),(989,544992186069549104),(990,127007553347782),(991,1026937277300465809),(992,11142297321521979711530),(993,12550619179),(994,1094477526137757846),(995,8744526850458294542350),(996,175925618925600),(997,1292559484488859662),(998,108205613165563492789141574),(999,127007620407335),(1000,1008925625757204537),(1001,8412701699742960402574),(1002,123155906691105),(1003,124523823969273488976773152),(1004,981898531575742554),(1005,1040455222873432206),(1006,544998784011919452),(1007,100615985512590),(1008,1396182408629731366),(1009,202317321011280),(1010,14027399318),(1011,120960977395871),(1012,3984965150913935835206),(1013,4464594007628595003440),(1014,1067478470241165512),(1015,31131906138136776894717966),(1016,232747236229651964539936358414),(1017,1044962122311065775),(1018,4464548966684518973472),(1019,123705729695897),(1020,120960977576123),(1021,3514721),(1022,3579082724899838877728),(1023,11843246596168608251936),(1024,3481935),(1025,2892123),(1026,10537361498),(1027,87421711761561),(1028,175925618745361),(1029,5030617004143000512665799114342495),(1030,127007553347786),(1031,3440734),(1032,3689646075959501275142),(1033,4464603015927093018658),(1034,3481903),(1035,127008761307302),(1036,1396217593001721878),(1037,1026944424327389391),(1038,3383607),(1039,1094498968359354550),(1040,1035927981598662798),(1041,9150675060328058626140),(1042,1058470171944542412),(1043,3800452647788931833870),(1044,3547439),(1045,123155973890144),(1046,1040432131183337622),(1047,3416445),(1048,113812004143263),(1049,932341891634380959),(1050,14315123807345938333762),(1051,96218677297307),(1052,120960977592474),(1053,96218006151322),(1054,16309330098),(1055,1089984370125455455),(1056,15369625702),(1057,1532082),(1058,436900847076114464),(1059,102816283836559),(1060,1040456872476901575),(1061,96217939001494),(1062,1062978718233223343),(1063,123705259655192),(1064,1094504467595583658),(1065,3383631),(1066,2892111),(1067,11843485301793003864102),(1068,114363102470286),(1069,2744607),(1070,927837191353917486),(1071,1053955573106425951),(1072,1040432130981970062),(1073,1117012564959494239),(1074,1612355193964904486),(1075,1117005967889727583),(1076,36573806514018464341286929),(1077,120407261962385),(1078,8633787858466026315806),(1079,119859250454607),(1080,8634085096041432768608),(1081,1040455772629549230),(1082,1666447868322136114),(1083,16309330130),(1084,113812004274351),(1085,3481969),(1086,436900847076106272),(1087,15906513068),(1088,123159598211216),(1089,3383659),(1090,119860593377375),(1091,1441182670238515217),(1092,436900844592824345),(1093,792727553399988360),(1094,8486484158686758821927),(1095,120960977600719),(1096,12550750259),(1097,1117005969499996217),(1098,102816753819802),(1099,13651113095330943262770),(1100,1117012568180719711),(1101,3689646074309831180294),(1102,15680790919627634507824),(1103,3416435),(1104,166029410222094),(1105,1094503917571113162),(1106,129207784546474),(1107,927828394320977935),(1108,194070782279728),(1109,13208332681418425950255),(1110,120960977207455),(1111,129207784399018),(1112,15772434587),(1113,1058466322848465038),(1114,15772434575),(1115,1441218404903419936),(1116,1693419987257720888),(1117,114363102322783),(1118,14765744341),(1119,614091408131751984783917998280),(1120,1026940026213752974),(1121,1558298803491651610),(1122,126457931743382),(1123,1094498968963334326),(1124,96218677321870),(1125,123709890879647),(1126,1657381842778980369),(1127,93698170950993854387904562),(1128,1040455772226896046),(1129,355810211233259542),(1130,1058469622188712090),(1131,118761148981398),(1132,123708951306390),(1133,133605361270938),(1134,202317320814640),(1135,3449191),(1136,614088990169418775336626839752),(1137,127007486197902),(1138,134156727894235),(1139,13960339611),(1140,1026944424931451080),(1141,1058469622188753101),(1142,15772434607),(1143,1950085030084952078),(1144,936862535503962271),(1145,120410617782426),(1146,99517681959056),(1147,125359426838732),(1148,1026932878515363993),(1149,544999333499224152),(1150,102815746965555),(1151,1013431422864801934),(1152,113262181204063),(1153,29319698112943136233275424),(1154,4464598511226007732271),(1155,114363102093454),(1156,53332421574688),(1157,1914089222441615402),(1158,1040455772025569454),(1159,125908712800351),(1160,87971601793169),(1161,981897980679020598),(1162,981897978665754648),(1163,1042418959786412277014991396902),(1164,1094477526070509718),(1165,1094503914618151066),(1166,93700237306117569171046422),(1167,123705729695889),(1168,232749654376484134973912326158),(1169,1117026313419071698),(1170,113810192195734),(1171,3023201),(1172,15772434541),(1173,1058466322915647686),(1174,6715398548333900587023),(1175,8154384215269987958920),(1176,93468153200689),(1178,133056142303399),(1179,436900847076180000),(1180,13356541721272637874250),(1181,481935743771099215),(1182,53332421525578),(1183,127007620407462),(1184,14765744338),(1185,199018786078794),(1186,62871485144761566481203340),(1187,127007687565462),(1188,1089973376687325334),(1189,129206576603281),(1190,1026941125121343645),(1191,202318260568105),(1192,213862662430738),(1193,1099011914909311159),(1194,1657384043413250121),(1195,109415461452963107158966287),(1196,129207784571087),(1197,133604756594739),(1198,233653469315120),(1199,3984965147614998290464),(1200,15503851727),(1201,114856586588201142180347920),(1202,436900846807670816),(1203,3407966),(1204,544987235649716256),(1205,990904628702060698),(1206,127006881423399),(1207,127558852821199),(1208,423369154989801494),(1209,3473502),(1210,436900847076179993),(1211,1035946675645563080),(1212,1612355193965133894),(1213,492728548786953075409384194062),(1215,1657384043010449455),(1216,1040455771153162409),(1217,1089997568292274326),(1218,8486475164689026703519),(1219,1121523315976364201),(1220,1121529913046130869),(1222,8412701696994047139994),(1223,468418345470132256),(1224,128108541313191),(1225,824246703410585742),(1226,1117026313418997970),(1227,1612413472376422503),(1228,118761349963929),(1229,12766097270135124099163),(1230,136355079987377),(1231,14496743495),(1232,13873608934620693921833),(1233,208914994782300),(1236,1022603758023075036290379014218),(1237,1089990971088339142),(1238,1666456668710273139),(1239,123709353738286),(1240,74962366992199753001402566),(1241,1121529913046376658),(1242,74962366992199753001500882),(1243,720663361889706126),(1244,1094504467595583690),(1245,127008090169494),(1246,118760544854169),(1248,990912325283471514),(1249,1117027413668823244),(1250,16309256411),(1251,477436538968670242),(1252,87971601817742),(1253,129207382007965),(1254,1094498969366241431),(1255,11843246596168608317472),(1256,1121530461661241528),(1257,129758144053347),(1258,166029410254886),(1259,1711434386572664924),(1260,1585320401323024416),(1261,129207382007995),(1262,127008761258150),(1263,12550750365),(1264,15772115101),(1265,226503153811488),(1266,136904500256972),(1267,122407096840658888262115334),(1268,1657383493724545103),(1269,1121529911972421813),(1270,932333094467485841),(1271,100617059295386),(1272,113813011087505),(1273,129206509420686),(1274,129206509420689),(1275,1117019716349190294),(1276,129208120115407),(1277,1089990971088298185),(1278,129208120107150),(1279,108206535633400155970789474),(1280,224856839168034),(1281,100066967896118),(1282,1026944424931295389),(1283,12550791322),(1284,927841585306673206),(1285,10671595665),(1286,100062068129825),(1287,1058448728716075162),(1288,1089970077414260850),(1289,1819509228327788578),(1290,9150404814659709632569),(1291,136351656902713),(1292,129205167079578),(1293,129205167055002),(1294,113813011087535),(1295,1058472368484507790),(1296,1013412731167154318),(1297,1117019716348993711),(1298,96218677100583),(1299,114363102478481),(1300,1040432681274695830),(1301,1896072624640639014),(1303,13651113095330943262802),(1304,8265136754352538648718),(1305,1121523865061097589),(1306,981868288160776225),(1307,986391134678106271),(1308,114363102314671),(1309,164383699566626),(1310,2029358041783033077782),(1312,12550750367),(1313,423364756406353958),(1314,102816149790890),(1315,133055739748507),(1316,810742502202261534),(1317,1094503917571063974),(1318,1094503917638443174),(1319,1013397337601654926),(1320,409871001766641678),(1321,12322906976431257542726),(1322,102816619421838),(1323,120409073991839),(1325,119857237205085),(1326,1089984367642452046),(1327,1089950282781990928),(1328,12550619279),(1329,12550668447),(1330,8486321992267675230262),(1331,121510666248348),(1332,123159933321309),(1333,128653464543262),(1334,972892980448051352),(1335,102816149790865),(1336,53332488683545),(1337,12765628834750780792858),(1338,990912328639144093),(1339,981871586695684126),(1340,1094503917571219657),(1341,8523233530552564129959),(1342,74961924229792541808378024),(1343,6863017556719449718934),(1344,9150679559526484951190),(1345,117112015798416),(1346,1040455772025569327),(1347,11812593830),(1348,8929264565456276480169),(1349,1058460825156141226),(1350,1026944424931451097),(1351,7600878300365559554063),(1352,1121529362753642697),(1353,1117026313418735794),(1354,68917073743777711762178193),(1355,15101018232),(1356,13208386729564038815782),(1357,8670996655768945770638),(1358,15772459234),(1359,11812593819),(1360,1117019716348870822),(1361,96218006151325),(1362,936862535235526801),(1363,824246153520562329),(1364,14027071583),(1365,1008919575893114961),(1367,824245603361079320),(1368,129207784276011),(1369,1117025763930816617),(1370,65289853400915678606860424),(1371,13355924648408021327914),(1372,15637610633),(1373,101167352135833),(1374,9150679559526753444023),(1375,1026944424931434653),(1376,125908712407135),(1377,136355684065397),(1378,9150675030637351862389),(1379,124806650757288),(1380,134706416476340),(1381,1089984369185931345),(1382,1116992770998689846),(1383,8412728727938801459403),(1384,13624631466),(1385,1693419988130259000),(1386,129205167063215),(1387,990912328102273181),(1388,129207314825403),(1389,247617327407619545277181337634),(1390,136899801645086),(1391,12550750351),(1392,711647909250457630),(1393,13960339627),(1394,1099011915513651410),(1395,16309248171),(1396,121506236194840),(1397,14832771167),(1398,1099011913835569335),(1399,8486430115490425069607),(1400,120957017759892),(1401,119860593147999),(1402,100615985537169),(1403,1035926881885814886),(1404,896331460222980056011221336171),(1405,9150620988537844391975),(1406,1094500068474699926),(1407,8265069139324829949967),(1408,23878056036510077672480790),(1409,554663031879159509960057061521),(1410,101716705263788),(1411,720662262377971805),(1412,1950125162796302374),(1413,1013424276105830489),(1414,1630397080600928330),(1415,15052993577442286829634),(1416,129207784661167),(1417,11143175551486863466534),(1418,6863017558368784269427),(1419,10847144907794660253719),(1420,123707608785053),(1421,13873608934619888418864),(1422,788217906391629969),(1423,129204428857489),(1424,1914089222441812010),(1425,128657893728352),(1426,113811266068650),(1428,202317119479825),(1429,1396207701826396210),(1430,14351864157160289329175),(1431,122406174417886809864421391),(1432,30225580708303431048355863),(1433,8670996659618042208458),(1434,129206173704365),(1435,127005875372207),(1436,936862535235256395),(1437,101167350997015),(1438,133051376935029),(1439,8043185786288417079336),(1440,247615513354622668202083311622),(1441,12550791325),(1442,51680335159311),(1443,990885936803037332),(1444,222853085791429195569276534799),(1445,113259362132049),(1446,1121523314097201318),(1447,1002758937318736161087940681743),(1448,1103503417291497651),(1449,788225053955334286),(1450,86441664446142054620454934),(1451,1116992772810154000),(1452,129758144454826),(1453,3984933619667954950176),(1454,3837359667078278545440),(1455,981863890114289680),(1456,247613398103517356856688631842),(1457,792372905794208177751364730894),(1458,8633724794875492786192),(1459,233653469511728),(1460,30226724577590381214236706),(1461,66498779112442267255906444),(1463,544987235649708064),(1464,7674566196924947480712),(1466,119859250970719),(1467,1044962122311082153),(1468,1053962166686457949),(1469,65288783422209257534333078),(1470,936862535504150543),(1471,108203104088588605979025455),(1472,13873068562593491091512),(1473,9150625516330889363624),(1474,927843788423290895),(1475,8560118009301033877543),(1476,86871619936289),(1477,1116994972370608217),(1478,111612242813070),(1480,708157922834935254932917575702),(1481,127008090218646),(1482,129207784521915),(1483,8523422702080093708430),(1485,1657391190507315248),(1486,1657383493254381585),(1487,63778855829596),(1488,720662262378012765),(1489,1040455771018895529),(1490,87971601817750),(1491,129206576603295),(1492,927827291655602264),(1493,10738720918),(1494,12282232991),(1497,9150675058121719586921),(1498,9150625516330956480680),(1499,1058425086799519825),(1501,102264782725153),(1502,2031713),(1503,12550627358),(1504,8486340044054076768371),(1505,5792971277609987088524),(1506,86871888371745),(1507,927828391167115297),(1508,11745411121),(1509,842260002139545633),(1511,62871558931738411075223692),(1512,9039895505144227512460),(1515,83572548182049),(1516,8966135556498762973388),(1517,125904685375521),(1519,125907907100767),(1520,1035941174596911199),(1521,927828394858242072),(1522,1035947774887903327),(1523,981863889979957264),(1524,120410416078998),(1525,981871590386688024),(1526,1616858793659269168),(1528,4464575980583017250841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2565697,get4 s2565697 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2565697 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c41d688e11281 0x22ec5ef81cf1016 0x38c340480b80ce 0x202c17689db07ba) (w 0x23860f984ba9017 0x189442e846f10f6 0x129c4eb8a2308ca 0x219c0e7885f0882)) (q (w 0x1a0c4094625907e 0x13ec288839b0cf6 0x17e4305861d09fa 0x18942db84330986) (w 0xf445f184df04b2 0xe34055883f06ae 0xa5c15383910ec6 0xfcc1f883f511ee))) (q (q (w 0x2f7c433880b07c6 0xe6e45d81cf00ce 0x3a408b84290fce 0x1454033839b015a) (w 0x103c369439b80ce 0x2f9c32346258da2 0x202e43786848fcf 0x26bc0ee80490d09)) (q (w 0x288c233816506ce 0x10b41c781370882 0x157c0fc81cf015a 0x1e0c27d846f0af6) (w 0x4f43f387850afe 0x4ec48a8259023e 0x145444c876515e6 0x15fe03388bb0736)))) (q (q (q (w 0x12ba3b2c1c51481 0x15fc3b28949126a 0x2b4033842d0722 0x2eb445d839b15e6) (w 0x12be45d839b15e6 0x295410a80e7108d 0x2eb409b880a8aff 0x2bcc03384af0afe)) (q (w 0x1a1a1cdc8bb0736 0xd4a257c685081e 0x20a43fc81dd0f9e 0x229c25e85f71202) (w 0xd7c42e834f03e6 0x11044a084a71446 0x2f7c19481cf10be 0x2bcc033839b0a2a))) (q (q (w 0x202e4ed89008f9f 0x2bcc4e28af30f9e 0x1f3e1cd8067084a 0x12fa423c35f1035) (w 0x20a443d81dd12da 0xca40e786010bfe 0xd7c314485d8736 0xe6c1a1881b11ee)) (q (w 0x73c22a884100ce 0x13c43b3885c90df 0x130c4718a1d0082 0x10cc22084df05d6) (w 0xd2c28a86db10c6 0x18a41ab876b0552 0xd0c22a884111ee 0x73c3e780670736))))) (q (q (q (q (w 0x18a242ec7cf10de 0x210440d88f706c2 0xd0c0e7886f88aa 0x2174033839b0f9e) (w 0xe6a3e7cbab039f 0x73c05687cf085e 0x260454441cf80ce 0x1a6c20986e68737)) (q (w 0x5942344413839e 0x281c486446988de 0x1fe414b82a701da 0x73c480894106be) (w 0xd5c4a047cf97be 0x13ec30585f9145e 0x11043e78be108e2 0x93c41f84df10be))) (q (q (w 0x104c033851510ce 0x12543a547cf9016 0x93c0b687b6892b 0x202e44787ce8ff3) (w 0x1d5441286db0929 0xe541d788f7089a 0x11c42e6485d80ce 0x1d54561874d0e96)) (q (w 0xd5c1af881b0ea2 0xd7c226881a9177 0x24ce1a187ad104a 0x145436d88bb0d31) (w 0xca442e89330882 0x19c3e7880b0686 0x76c08184bc8f9f 0x18042ff882910f6)))) (q (q (q (w 0x1a6c20886e88207 0x96c16445ff839e 0xcfc21a84df15e6 0xf0459f425b8ed6) (w 0x5ac4a182f30562 0x182c3bb888308ae 0x1f741b7824f09f6 0xcfc238843504b6)) (q (w 0x137c2ff8af30db6 0x1f3c3b7876b10c6 0x11dc44b416b8882 0x1ddc2fc878308b2) (w 0x10d425c85eb0bde 0x1b6c253833f08e2 0x1dbc220816b0652 0x218c26f85ff15e6))) (q (q (w 0x23da0b5c7cf0ed6 0x1e14321425b85ba 0x12940e0860f04f6 0x13c43bf849d0946) (w 0x1ddc47b886502da 0x182c12982990b0a 0x1e2c5f5831f0c2e 0x19c1ca83b104b6)) (q (w 0xb2657985ff1582 0x7ac2788ad516e9 0x185c2c2827d0f92 0x10c408f824f09f6) (w 0xcfc21f84710592 0x17fc579806713f2 0x5ac3b5886309be 0x23dc03342c98f9e)))))) (q (q (q (q (q (w 0x1e7c08144779582 0x287447184f10082 0x10cc1ab84c305d6 0x1dac36d82a90c52) (w 0x40e3e7847715e6 0x18ea2fcc24f0bfd 0x12fc0fc86490822 0x93c27d861310f6)) (q (w 0xd0c081833f08e2 0x5ac16483290696 0x2bcc033886309be 0x40e3e785ff0ed6) (w 0x15cc2ba81ad1139 0x17fc0b6879f046a 0x1454081416b867e 0xb264e2810380ce))) (q (q (w 0x176c033854d11ed 0x40c5608af3074e 0x104616480670a2a 0x18cc2a6ca3909e1) (w 0x47c2fc8961067e 0x145443184110862 0x1dbc57981cf00ce 0x81c26c44118592)) (q (w 0x1e0c127823309f6 0x12e42fb85ef0aee 0x1454253886308e2 0x264314833f087a) (w 0x206c3dc88f706c2 0x1dbc20883290686 0x17fc5608af300ce 0x2652208c1030592)))) (q (q (q (w 0x182c3bb89790866 0xcfc14c83851172 0x2fac406831f04a6 0xe541d883a704b6) (w 0x104443181030bfe 0x19c5798ac10a2a 0x12942f8425b8592 0x2b8c51c84a109e2)) (q (w 0x10c42fc811f039e 0xcfc033851510c6 0x2bcc208825b13f2 0x2bcc20882eb0592) (w 0x17e4431425b8592 0x136616480670a2a 0x13640b581cb09e1 0x2641c686290632))) (q (q (w 0x206c3dc847706c2 0x96c194834b0686 0xb245798ac10822 0x219a081c0670206) (w 0x104c0338515049e 0x8d423484fa82d7 0x189c31185770f06 0xa9c1c889d70132)) (q (w 0x217c209810307c6 0x1f745f0425b89be 0x5ac28a886704b6 0x20fc1f1844110be) (w 0xfc41f9829711ee 0x96e5ef80670206 0x15c410382711201 0xf4c04c85b70866))))) (q (q (q (q (w 0x104c1c6839107a2 0x137c1f98bdf11ee 0x16da164c10300ce 0xb24153843f05da) (w 0x96c0b5851510ce 0xfcc5ef883f052e 0x5ae033810307e2 0x96e36d89f90881)) (q (w 0xebc1d68755052d 0xa5c41288228593 0x30c12d82a3087e 0xfcc1f185150846) (w 0x40c0b5806707e2 0x8cc4ad84fa8187 0x17543bb85770c16 0x93c238843308ae))) (q (q (w 0x2f8428a8867132a 0xa5c3b18299054e 0x2641f8841311ee 0x40c03383f3057a) (w 0x5ae061836510ee 0x21dc47b85d1052d 0xfcc061816b06ca 0x30e033810307e2)) (q (w 0x30c03384250205 0x1b6c3ee833e8187 0x218c1f1876f0882 0x30c0818af30ed6) (w 0x27e421f895882d7 0x10940618af302d6 0x24120b5c10300ce 0x137427884d5040e)))) (q (q (q (w 0x11c4127860d1472 0x129c4b0833f087a 0x2bcc08183e3039e 0x1dbc0b588630bfe) (w 0x40c03384250186 0xf460b684f084b7 0x18d44ca86b30b6d 0x104e21180668823)) (q (w 0x5b40f98bed08b1 0x1534234c24f08e2 0x1044219843b067e 0x17fc5608103039e) (w 0x2bcc12d816b10c6 0x97446c44778186 0x19c23b83ad0546 0x30c579816b1582))) (q (q (w 0x8dc0e183d084bb 0x175425285770942 0x81c23889790fd2 0x135c19f82990632) (w 0x264219843b071a 0x1ee4208836106fe 0xca421083471036 0x218c0b5825b04ba)) (q (w 0x2b04579810300ce 0x19c28a80c30bfe 0x1252081c61b0187 0x193c1c283370c5a) (w 0x40c47b89410e4a 0x21ac220839500ce 0x186c164416b8186 0x96e0618067074e))))))) (q (q (q (q (q (q (w 0x5ae12d89c502d5 0x25aa12dca0b095d 0x10b425780c301b6 0x19c12ec90f11ee) (w 0x5ae033842d02d6 0x23dc18cc44d1539 0x9740b580670206 0x103c39b410380ce)) (q (w 0x40e209810282d7 0x16f20b5c16b0e51 0x97606181cf049e 0x7e440483370a5d) (w 0x1a1431c86590d22 0xf4608683da867f 0x4dc09d813d067d 0x97406180670862))) (q (q (w 0xf4c08b440f8206 0xfd4346829687a7 0x103c208c3f307e2 0x4dc34a440f80ce) (w 0x23a406180670862 0x40c033840f0eaa 0x30c1e8838e881f 0x2354075868087a3)) (q (w 0x30c09b868d052e 0x19c21883d106be 0xa5a209c103081e 0x104c1f983f10632) (w 0x12ba18cc40f00ce 0x104e218840f826e 0xc6408180c300ce 0x108605480588207)))) (q (q (q (w 0x2a44cc8a47022d 0x40c50284ae88ef 0x40e0338319121e 0x249218cc12b0c71) (w 0x19c406843d139a 0x26442b44af8186 0x73c51c44d98ff2 0x5c40508a3c89e3)) (q (w 0x19bc32781f90676 0x19c08f813b027a 0x73c37784430186 0x19c51c829a8143) (w 0x13643e4429b839e 0x30c2de816d03e6 0x47c347833b839e 0x16f409d85fb026e))) (q (q (w 0x19c4b081cf0186 0x30c09b829b0d2a 0x18e214dc10300ce 0x13ec30b85850f0a) (w 0x13663478471167a 0x17ec4b0829b0d2a 0x47c09b813b027a 0x73c06185bd0206)) (q (w 0x232c218429b80ce 0x12ba2a6c0670186 0x40c2a688f705be 0x30a257c29b00ce) (w 0xc6426c447788ee 0x73c06185bd049e 0x30c483811889b3 0x16c26c86948ae3))))) (q (q (q (q (w 0x281423b8ae90ae2 0x1b6c14d80c30862 0x12bc22080670206 0x136626c865888ef) (w 0x15c627e8bb309fd 0x15ce33987eb0ce1 0x2c642b988090c85 0x19c061876709b2)) (q (w 0x46c1c487b489b3 0x15ce03383a70186 0x15c430b858509b1 0x16f42fd84410db6) (w 0x1fba26cc1cf0186 0x195c3ad86e10256 0x10402d84d90cee 0xec427885fb0ae6))) (q (q (w 0x110436d8477072a 0x30c2de8103095e 0x11de14d8067039e 0x12be2a6838510ed) (w 0x12bc4118b0b0639 0x1d5442089610ef2 0x40c033829b08ee 0xa6c5d380c28537)) (q (w 0x43c44241038206 0x10402f812b0c4a 0x282c4e480db0fce 0x73c489842914ce) (w 0xa2c14788f9122a 0x30c15383910132 0x30c2098067075a 0x43e0338103075a)))) (q (q (q (w 0x2a419d812b1229 0x1f9c02f81170c4a 0x299c50589c901b6 0xa6e03380c30852) (w 0xc76061840f00cd 0x2f9418e829b0861 0xeb444c825d021e 0x40a087c0670206)) (q (w 0x43e087825d8c7e 0x1bdc3708afb0f6d 0x7e45f8429b839e 0x9d43fc8704863b) (w 0x247414d82070416 0x59440e89dd03d2 0x24c413e87b70af6 0x43408883dd0066))) (q (q (w 0x285c09e811f0132 0x73c06185bd0276 0x1eac22080670852 0x10a41e883650186) (w 0x10a43ca8067075a 0x19c081810f0186 0x285c435833e821b 0x19c1fa81cf0152)) (q (w 0xf4c1c7420b8186 0x2d9c2c0429b8186 0x11ac237831904fa 0x129425881570302) (w 0xac1c5843f0942 0x236c1f085b70ece 0x21ac176883b11fe 0x82c50b8ae901d2)))))) (q (q (q (q (q (w 0x10c41fa829b0152 0x73c03383ad021a 0x43c081828b0186 0x43653180c28207) (w 0x1d8a081c25d0205 0x2ca437d410f9092 0x1454081420b8c86 0xca418e410380ce)) (q (w 0x2bac081425d8206 0x7e429788088537 0x24543f385fb063b 0x30c033813b027a) (w 0x73c48981030652 0x40c194831c8677 0x1f9c12d80c2863b 0x73c4898253063a))) (q (q (w 0x45a12dc16b1132 0xf4605486110052 0x30c033825b122a 0x19c28a816b0676) (w 0x96e12e875682d7 0x19c081834310dd 0xc7412d875e8677 0x2c60e780b1142e)) (q (w 0x207a12dcaa90205 0x30c0e7811901ce 0xe3418d825b07a7 0xd0c40d88f706c2) (w 0xcec21e80670206 0x94c18e440f82d6 0x1d54377874d0c9e 0x5ac1a581cf081e)))) (q (q (q (w 0x263a18ec10300ce 0x11c40fc83d3023e 0x19c431b8a1700c2 0x1ee41b080a90cee) (w 0xca406181cf1036 0xcec08180670696 0x4ec00e80ce87a7 0x19bc13383b10152)) (q (w 0x73c1e9816102b6 0x19c1a3834b0186 0xcec21e831d0206 0x4ac058431d82d6) (w 0x1f741e0818c8163 0x193432a8a5f0ca2 0x18f432286530c92 0x1b6c1a580b10cae))) (q (q (w 0x19c0b5831d0882 0x125416440b18206 0xca41ca83a711ee 0x19c22086db0686) (w 0x4ec32c418d8206 0xb2603380c3026e 0x137c3ee83bf0b99 0x19a4339867508e2)) (q (w 0x1b6c19486770ce2 0xc7405881030882 0xc6c30843bf82d6 0x40c1a183bf11f2) (w 0xc6e061806702d6 0x7600e80a9019d 0x5840ad866f04ce 0x63405882c90636))))) (q (q (q (q (w 0xd2c06181cf063a 0x5ac0818067068e 0x40c19488688163 0x6360df818482d7) (w 0x2c603385150161 0xcfa164c8ad0185 0x4dc0e7831b942e 0x19c061813d0276)) (q (w 0xaec47c831a863b 0xfc41fa88e9069e 0x30c0e780670602 0x2c218dc0b10206) (w 0xc6e18e831b0592 0x19c061813d10d5 0xc6c147829306a6 0x19a18dc0b10206))) (q (q (w 0x1a6218ec1030b32 0xd0c14b88f706be 0xc740818067068e 0x46218ec31b0162) (w 0x5ac36c80651042 0x25bc3a584350142 0x1d3432788e51422 0x57c22787550dde)) (q (w 0x584226815b08a6 0xc6c185834b063a 0x40c06181cf00ce 0x28603385150162) (w 0x21ec21d89290979 0x9740fc858117ca 0x40c194812b0f0a 0x2840e7891304a6)))) (q (q (q (w 0xbb43d840b19132 0x94e14d80a102d7 0x40c033842f0591 0xa6e14d888504bb) (w 0x1f9c164c0e7123d 0x30c03389150162 0x1282058c2530536 0xbec1818253838a)) (q (w 0xf0c48780a1052e 0xb24541431b8206 0x30c08180670636 0x432058c0b10536) (w 0x9740818067084e 0x19c28a829b0162 0x28f40b687048163 0x11a4338410d8632))) (q (q (w 0x264219810d0cee 0x27242bc87671162 0x1840e581190236 0x30c0e785bd085e) (w 0x19c1a3834b0686 0x2c419d80a10206 0x22c2086c0670a2a 0xbac08c88e3087e)) (q (w 0x10bc05080c300c2 0x434058810300ce 0x28441880c28143 0xf42050c25b0162) (w 0x28406180670276 0x28618c865880cf 0x18e2058c2fd05dd 0x27c33740c3824a)))))))) (q (q (q (q (q (q (q (w 0x24ec35641038dde 0x1762086c6a30d42 0x190c0fc809f049a 0x47c0a081430cc6) (w 0x47c20e41cf80ce 0x13c413425b80ce 0x19c35686f30eae 0xa6e5e3872084bb)) (q (w 0x1a8a164c1290e85 0xb2435642ef8252 0xc6e09086588633 0x24da18ec12f0ce5) (w 0x1242b2433b80ce 0x2a40898642867f 0x10121a9cbbb0262 0x18bc21d83070c6a))) (q (q (w 0xa2c14683fe877f 0xf0e0548ba48783 0x4ac32541338266 0x282c1e9cbd70cd6) (w 0x47c1e183d2881f 0x158c0ef43c39416 0x2f62209c06702da 0x109e317843b060e)) (q (w 0x452214c4331245 0x1b7208ac0a900a6 0x299c4c2446990ee 0x11dc09b8ba488ef) (w 0x13d43184477815a 0x19c1998497173e 0x26d44cd88a2892b 0x8f454944af80ce)))) (q (q (q (w 0x12c44ee839102ba 0x1366317843b054e 0x26a2278c0671089 0xb4c4a144f580ce) (w 0x1a8409286468a5f 0xc7618e87428a9b 0x27622b2cbc50d11 0xccc35045718ff6)) (q (w 0x15e621d88d08ae7 0x9f22e6ca710ccd 0x8542e545d1942e 0x10cc29745cb92a6) (w 0xc6e18d86788bb3 0x24ec2ef84dd1271 0x176e1698967173e 0xf8c03386850d22))) (q (q (w 0x17e61ba862a8be3 0x17fe18382fd04a5 0xc1c17e82530d01 0x10041df85f9080a) (w 0xefe34385f114ce 0x1442200c0670bb5 0x5b432045db879a 0x17c01a45f18ca2)) (q (w 0x158e03385628bf3 0xf24539804301ad 0x16e442985ad0626 0x19c1698335083a) (w 0x35e50586428087 0x1a7c34b80430c75 0xd5c4bd40438d5a 0x1806033838f0722))))) (q (q (q (q (w 0x1bfc09483530d39 0x183649d874286a7 0x14b43e88207119d 0xd5c407897709b6) (w 0x10f43a086eb0c1a 0xe645b044db80ce 0x19a44448975073e 0x19c35e87310e1e)) (q (w 0x184606e88068c1f 0x41c05180a501b1 0x1a8c177804f11a6 0x1e34298860f0c22) (w 0x19c37e86bd0e1e 0x14444a7844a81b3 0x21ec2f1861d0a5e 0xb4c1e485b10b5a))) (q (q (w 0x11a2225c067094e 0x11a61fd83fd157e 0x17ac30e841913d1 0x129c2f288830ff6) (w 0x14ba20cc0670666 0x11a437f84190852 0x1c1c385844b06ae 0x11541f187030df6)) (q (w 0x9c42d785ce8833 0x1344214c06712ce 0x2caa288c35707c6 0x203c10389dd0a5a) (w 0x1cb43738429140a 0x10a603383e30e4a 0x112e3a6844b0ea9 0x11a6226851108d1)))) (q (q (q (w 0x11a45a188d11409 0x11541f184290896 0xfec234899506ae 0xefc20c851704de) (w 0x276413d88dc8833 0x179444187fb0bd6 0x15740d744298666 0x250c24884390b92)) (q (w 0x1bfc16984a70852 0x74422a86fb0e0e 0xf8c26085151686 0x112e0fb82d0835f) (w 0x123a234c0dd0bf1 0x2d32247c729079a 0x6bc20c417b82f6 0x10a429741af877e))) (q (q (w 0x10a637d87070dfe 0x199c2c2812f0be5 0x141c24782630bce 0x210c13984cd035a) (w 0x1446563843301c2 0x14442aec1b913bd 0x117c4f587210dce 0x19c1378091071a)) (q (w 0x1243fe864a8a23 0x9f42bd855f03b6 0xe04505811f03e6 0x141c124826314da) (w 0x3844218025099a 0x6b404889eb158e 0x9bc4ef81b900ce 0x10a41c6845f0a22)))))) (q (q (q (q (q (w 0xefc28a81af0866 0x17ca266c41907c6 0x1b9c333812f139e 0x1f22288c0670e42) (w 0x1d0c3e8852f0bba 0x1bcc2f986728b63 0x16e42c28883156e 0x47c2d8841b0b86)) (q (w 0x3841398381035a 0x16c603383950866 0x14422e7ca6b16b5 0xf8c13780910b62) (w 0xedc1ca89eb0a2a 0x19c22689e50612 0x6bc2198429099a 0xf8c1df84190a2a))) (q (q (w 0x16c60708270899b 0xe7c2be882f0321 0x199c288829b0be6 0x1c8c38683cd0dce) (w 0x13442d8457d8e42 0x14542198429099a 0x10a61f183bf0832 0x17ac5dd83b709e9)) (q (w 0xccc25388dd16b6 0x1bfc04882d303e6 0x133603386fb0e0e 0x47c5a587ff0be5) (w 0x184453181350cce 0x13742ed44f580ce 0x220c24085070c3a 0x6e4247816304c2)))) (q (q (q (w 0x14aa130c273035a 0x6e42e481630312 0x38413982610872 0x1aec39184550982) (w 0x130437384f50afa 0x1b44390821309e6 0x62628a83e304de 0x192c1698aab067d)) (q (w 0x2e1a130c0670e86 0x20a413e81d90492 0x2d2c12d85c30b0a 0x6e40b1848104c2) (w 0x8040f9801b035a 0x298c09a8273023e 0x19c04880dd0c22 0x98409f81fe84b7))) (q (q (w 0x2bc0d6802b0372 0x2440f980e104e6 0xb4c027860100ce 0x19c04887430d4a) (w 0x133c5bb850683ff 0x10a130c48114da 0x2640f987d51602 0x65c0cd838f125e)) (q (w 0x141c23384cf02ca 0x58c240826104c6 0x9c4139802b0372 0xa4c28a83e301c2) (w 0x7cc5ae40438426 0x96c02181fe84c3 0x62410983090602 0xbc41f18515099a))))) (q (q (q (q (w 0x9bc03380910526 0x10e1f18515099a 0x19ac0f9804f1241 0x19c37587d10d4a) (w 0x3841c0811f092e 0xe5404885110426 0x96c03383b704de 0x84c13780910a22)) (q (w 0xf8c03383b7072a 0x10c18482930a2a 0x10a431a83ff099a 0x106428a83c1035e) (w 0x25c2021c3bf07c6 0x9bc374824f0776 0xe4404c80670e76 0x1ccc55f8a05054e))) (q (q (w 0x1cbc24a873a8313 0x1cdc37e83e30312 0xbbc3088a348313 0x1cbc5a186d316b6) (w 0x1cdc25381890a2a 0xf8c021871f0dfa 0x24ec3834043877e 0x2d0c0c4c3e30df6)) (q (w 0x10f431a899506ae 0x1c9a0d7c3bf0086 0x7fe39683cd0b8a 0x24ec12dc1f304b9) (w 0x24429a85eb03fe 0x2c641f181af0b96 0x18d44ca83570312 0x19c1df8043087a)))) (q (q (q (w 0x209c37441898a2e 0x1b4c2e5804f03e6 0x18d458c8b430d46 0x6be0338735087a) (w 0x1cec0d784950e5d 0x62438f86fd0e6e 0x62602183bf07c6 0x1bec38383e30801)) (q (w 0x7fe28a8188835f 0x173449b86110535 0x20bc2f589550322 0xf3439389670a6a) (w 0x19c39087230e1a 0x98e0df846884bb 0xe5420084970e85 0xb24199829c8527))) (q (q (w 0xd5c306810d1276 0x2c4131829312ee 0xbc412e83090782 0x7fc21e863507fe) (w 0x10c0c484f3035e 0x2c61f184c1077e 0x24ec3c6831d0ae1 0x25dc086c35700ce)) (q (w 0x140c08684d284c7 0x43621e861104c6 0xd5c4bb8395092d 0x136c086825b1276) (w 0x97405880670122 0x6bc27984c107c6 0xbc41e083bf0312 0x10f431a81ff07fe))))))) (q (q (q (q (q (q (w 0x2c60d7826f0086 0x18c441784730321 0x1cc43878967092e 0xbc40338333094e) (w 0xf8c0ff83ff0e5e 0x1c7c27986350982 0x62405887350e6e 0x163a021c043087a)) (q (w 0x11c417a8a010956 0x2e0438284e50a16 0x16bc2f5860b095e 0x1b8c12789670a6a) (w 0x1be438086b70e06 0x2892058c0670e16 0x237c105845900aa 0x11c429a880f0bd6))) (q (q (w 0x23b4219843b0e0a 0x19c021870b0386 0xfec1f180b0821b 0x1c0c50282ad07fa) (w 0x62626c80428163 0x7740d881691475 0x25cc5c2881503b6 0x7cc0c4870508ee)) (q (w 0xff455f8a050162 0x1c0c0218489077e 0x1bec04887010d6e 0x1bfa058c067021a) (w 0x2c6058810d977a 0x6261ba837b12ed 0xefa0d7c1eb1489 0xbf442641ff9686)))) (q (q (q (w 0x6241ff420b860e 0x194409286aa84b7 0x10c4f083be84bb 0x93c48b40b18162) (w 0x6242ff83fe84c7 0xa6e45381da8527 0xa4e21383c10525 0x2762058c5150161)) (q (w 0x1bfc29a85b906a6 0x2c41df83e30df6 0xbf4183825300ce 0x10c213818907fe) (w 0x203a058c0b10782 0x1cd40b6847104c6 0x28140ff85790da6 0x1bf43998043077e))) (q (q (w 0x19c058873b0dd2 0x2c437e80430526 0x36436941ff8a2a 0x1bf41f182f10416) (w 0xf04213872f04b6 0x1c7c02183bf03fe 0x246a06cc0b10dd2 0x3641df86fd100a)) (q (w 0x2dba021c0b10086 0x19c43e40b180ce 0x6be0d7827c81b3 0x7fe0338b6f0e8d) (w 0x82e37581290d35 0x19e2129c0670c29 0x6241b340c38186 0x1cb212dc04312ee))))) (q (q (q (q (w 0x2afc2ca426394ba 0x19c0824293940a 0x4260338108820b 0x106a164c067083d) (w 0x19c08342ef80ce 0x42e033810a820f 0x1072183c0670791 0x19c1e7430980ce)) (q (w 0xcfe03387d6863b 0xc52189c0670625 0x19c188431580ce 0xc5e03383168623) (w 0x1fc21a9c0670f1d 0x19c3c0437b80ce 0xefe03387a48777 0x14d21e4c06712e1))) (q (q (w 0x19c2c843cf80ce 0x106603385128803 0x259a20dc067101d 0x19c3c6441d80ce) (w 0x109e0338972883f 0xa8216cc06705b1 0x19c2cd42a180ce 0x11a6033879c8853)) (q (w 0x1e6a048c0670121 0x19c318447780ce 0x125603387a8891f 0x2222246c0670919) (w 0x19c47d449780ce 0x12be033861e8957 0x1822266c06712d1 0x19c52144cf80ce)))) (q (q (q (w 0x1366033882689a7 0x1e4226dc0671689 0x19c5cf44f580ce 0x144e0338b908a23) (w 0x17a229ac0670ad5 0x19c4b2456b80ce 0x15e603387f48ae3 0x2d522bec0670f75)) (q (w 0x16cc20f406780ce 0x1656474825a8b23 0x4222cdc1e50121 0x70445745af808e) (w 0x172e16d880c8b63 0x3d22e6c6210629 0x14543a245db806e 0xa4e1fa82928bbb))) (q (q (w 0x17961cc839f0b1d 0xc922f3c1f30dbd 0xbdc25e45e980ae 0xce42dc85eb0612) (w 0x17fe02783148bf3 0x90c1c7821f1591 0x1fec177421f8a0e 0x39413946018b06)) (q (w 0x18363e581088c13 0x16261b6808f0b11 0x64a307c18b03b1 0x62c44d40098012) (w 0x41c0ee80870022 0x462a588290212 0x16920c9c8550611 0x184e25d85a5832a)))))) (q (q (q (q (q (w 0x9f20bbc60f02ed 0x412307c5850022 0x21604d80bb010a 0x2ee2c2882916c5) (w 0x87c15f89910489 0x18561db825f0722 0x1a4c09881130ca9 0x4a4357812f0cea)) (q (w 0x4bc35786750152 0x11bc23541138252 0x186e2a584188c2f 0x39c50c461f8216) (w 0x133c1e4875d040e 0x2a9c04c86f5049e 0x1abc38480dd022e 0x47c34981f9024a))) (q (q (w 0x14543b088cb1596 0x1d1432a81250d5e 0x15c5b846218226 0x64212811f0c47) (w 0x1d443108693140a 0x1d72310c1130e8a 0x172421c852f13c2 0x2c6c23d84710a56)) (q (w 0x178c384827b04f2 0xf3c21385eb0c16 0x1ce43b086210e56 0x1d3c34983f50a2a) (w 0x9e608987450d8e 0x47c13dc3b10861 0x1886089874504f2 0x12f4312c3cf0bd5)))) (q (q (q (w 0xdc5b54627894a 0x1d72315c11f0d26 0x111401784a3099e 0xca4313862b0062) (w 0x1d4413c8621069e 0x242222c1130e8a 0x11140f581f3153e 0x3d406480828c43)) (q (w 0x10c41dc803f0c4f 0xd3c04a80f68c57 0x7ac31086930c56 0x1d1408f8751088a) (w 0x1aba089c2790226 0x19543498125100e 0x161420c42798226 0x1a4c06d8278888b))) (q (q (w 0x44c32a81250d5e 0x9e650586928227 0x484357812b0caa 0x121a089c1130cea) (w 0xfa4183462182b2 0x16762ce83148c57 0xd52236c17f08d9 0x774048407780ee)) (q (w 0x168c2a581068c5f 0xf3c4f146318626 0x1c1426c86e28c67 0x1a6627886888d0f) (w 0x106a359c12b0ad5 0xf8c18446bd8bfa 0x1b4e0558a288da3 0x12f20d7c1c1035d))))) (q (q (q (q (w 0x21ec27b46d983f2 0x2d4a27bc4270c66 0x131c20e46dd836e 0x1b864858426898f) (w 0x412398c3e905dd 0x178c213473381a6 0x1cde1a083088e6b 0x8d43a5c0890a49)) (q (w 0x10640fb85770462 0xccc164476b8c66 0x1dde0fc8b9c8edf 0xc923c0c5a1083d) (w 0xb4c370478580b6 0x1e361f484f08dc3 0xcb6198832d0b1d 0x2140c780071135))) (q (q (w 0x1e08480bd04fa 0x812042c4df095d 0x2f654381e900aa 0x124a0c7c23d106d) (w 0x93c38542058e6a 0x281456886808927 0x1ec1dc80190862 0xb4019802705be)) (q (w 0xd2c51347358696 0x4433c47358e6a 0x7740a686830d16 0x4620c86331052) (w 0x2b823c7c1c504e5 0x20a42a581db0212 0xb0e16183548f23 0xeea1aac2e71665)))) (q (q (q (w 0xc5a3cac24d013e 0x1141bd479b809e 0x1e76515841a86f7 0x133a3cfc029140d) (w 0x7cc14d47a58666 0x1ea6466863a8537 0x2e2433581210d49 0x1ede43887408f57)) (q (w 0x2d023dcc1f311b9 0x7cc319842904aa 0x1a94335872f0242 0x1eee39e87110d7e) (w 0x2a2a3d4c7a90d41 0x2f4427747cb85f6 0x2c8c47047cf96a2 0x1f761bb83668faf))) (q (q (w 0x1a923f3c3870b7d 0x1a9453b86a104c2 0x1fa653b86a484c3 0x1fae033885b0f35) (w 0x11042ff8bb71555 0x51c2338299128a 0x20040558977071a 0x1a1404c81050a8e)) (q (w 0xa401180e10cf2 0xa441a8827301a6 0x83c56484ef051a 0x2b428a85030a02) (w 0x25da280c215047a 0x6e42208163130e 0x140c2298501038a 0x83c56484ef051a))))))))) (q (q (q (q (q (q (q (q (w 0x3842ed4501842a 0x140e08f85650faa 0x8f40df879f03d1 0xd4414889aa8f3f) (w 0x29a45d4868886a3 0x145413980ed01c2 0x2f6c39f47ef872a 0x14041c185028fe3)) (q (w 0x24428a8b5109de 0x15921c1c0ad0f3e 0x2d2c55544ef93be 0x7ac19484be8a03) (w 0x12fa3fac07900f6 0x1fd40f989d91556 0x1a140558ab9028e 0x151c2a2887b0b72))) (q (q (w 0x3845348261020a 0x9cc06980ed0046 0x145404c846f09de 0x2b7c056879f0122) (w 0x9843f7850684c3 0x2922130c3830472 0x229c00d81ab0c1a 0x2443ea820103e6)) (q (w 0x1a943f485ce8037 0x242438f41ab8d42 0x6ae0d588d30e42 0x6ac08f8b030ac9) (w 0xecc1d480970036 0x141c1ca87e70156 0x1f5200dc0910132 0xd420d5c11f00f2)))) (q (q (q (w 0x94015807d0aa6 0x1ea2100c2ab0066 0x229c3c8860d0bee 0x68c0d5820103e6) (w 0x58c24184810352 0x6c237844f0a0a 0x6e40e280250066 0x9840d6802b04d6)) (q (w 0x14543cf80910706 0x8e404c820f042a 0x1eea00dc0ad047a 0x6ae1a984f10096) (w 0x6e622d81d5097d 0x1f5c0dc83e90fb1 0x106c1a985eb11be 0x6e60d58299079e))) (q (q (w 0x1a94100c7e909e1 0xca405581b904c3 0xcc57187d3064e 0x264015826b038a) (w 0x1e7c04885150036 0x6e6227846f015a 0xf3c27885eb0fad 0xca4473827286a3)) (q (w 0x29a21a8c46f06a2 0x9cc1c1c0ed01c2 0xd46048851506a2 0x10fc22f8adf064d) (w 0x6e41a882eb172a 0x6e63cf801b042a 0xd462df8ac90a11 0x239c1c183290d31))))) (q (q (q (q (w 0x29a40d5438381c2 0x2ac28387cf0cf2 0xc9c1a883290712 0xac012803315c6) (w 0x6e411c820f04e6 0x14543cf80910706 0x85404c80ad0036 0xdc05583808037)) (q (w 0x47c2b287d501c2 0x2b410785150036 0x238c17584408037 0x3b441c41ab902e) (w 0xe601c82c68373 0x12fa107c1c1093d 0xcdc18a423983e6 0xade15b85a4858f))) (q (q (w 0xc920bcc17902c5 0x264217dc32705f6 0x6c122435188c2 0xe063d384268037) (w 0xd3a00dc01b0481 0x11440e44383917a 0xece0a287348393 0xe222fc1210f29)) (q (w 0xa340c4403982ae 0x63e135818e8313 0x42135c2830b11 0x13cc5de401181fe) (w 0x120e055861488c3 0x1f240f588330121 0x93c34d449f84fa 0x1dcc3f683228a13)))) (q (q (q (w 0xc1c0698b068b13 0xafc1a845cf863a 0xf744028680857f 0xe21a8c3bd07c6) (w 0x1edc3ce40398052 0x154a306c7410e8a 0x135a2a9c029005a 0x27c374450d8a1a)) (q (w 0x8c07e46158cd2 0x964385402381de 0x2c8c37040ef8cc6 0x1a6639787210e86) (w 0x13da397c151046d 0x1424358473583f2 0x124e24986e28a13 0x1a923c8c1f90c75))) (q (q (w 0x104091479595fe 0x8e01180f68247 0x9f207bc56f0611 0x163c0aa8a0104aa) (w 0x128a2b7c3a50b1a 0x25320e4c49d0392 0x1484344479d85d2 0x1e7e02083168a43)) (q (w 0x2c3a05ec1c30179 0xb2617782c9065e 0xcbe32d82590d61 0x1d7a3d4c0ad155d) (w 0x1d7a3ddc6f3116e 0x11cc364871d0952 0x12f4223847108ea 0xb4c18944a9897e)))))) (q (q (q (q (q (w 0x33c11080ca8ebf 0x1f3e12686688443 0x19223ebc1250c81 0xcdc36c47d9824a) (w 0x1f9e0f984bc8db3 0x1d1a00ac01508ad 0x10a3f6c72d0ae2 0x62c22c47ef91b6)) (q (w 0xeac1c747f5832a 0x10d438247f986c2 0x299437947ff8e0e 0x20262ad81b0900b) (w 0x128e24e87c70945 0x28723e3c7d70d35 0x202e15487d785d6 0x141623285050c59))) (q (q (w 0xdf61be8a79052d 0x12fa407c03701f1 0x11430746258c4a 0x1c6c3578655102f) (w 0x205e0f88816903b 0x1a8a411c3730195 0x2e6c3ae47d98fb2 0x18ca3acc7590ec2)) (q (w 0x48435848258ece 0x1ccc13948278cee 0x107c3198531065e 0x205c20c473383e6) (w 0x208e1bc8822906f 0x63229ac1f30a69 0x2b8c01a418d80c6 0x15c47382df0076)))) (q (q (q (w 0xee2478690806b 0x2b8c41fc2730d01 0x20fa422c32911ce 0x1a0241fc0310066) (w 0x7ac0f9809110f2 0x1482424c845099e 0x145408f856513da 0xf8c1ee8a5a90ab)) (q (w 0x215642a84f110af 0x129459a87e70b35 0xbc01484a10b76 0x1a441e785eb10aa) (w 0x1454344883f1092 0x180c290483f908a 0x16aa301c11f0aca 0x148432c85ab80a6))) (q (q (w 0x212608f8565025e 0x1a12301c5150c05 0x1a2441f80d981b2 0x166a301c6030a2a) (w 0x215626781eb03e6 0x180c52d82ed0d22 0x1a141998033005a 0x180e28a8689107e)) (q (w 0x296c1ee80ed0d01 0x180c28a868907c6 0x180c42484f08c07 0x1a2441f86850666) (w 0x1041a946038a2a 0x21260f98632907f 0x13c0ee8b3b0215 0x23d2085c0d3177e))))) (q (q (q (q (w 0x6fc520485b82b2 0x12942f587e690bb 0x9cc01884a1079e 0x1a042678691038a) (w 0x13dc23b485f83e6 0x42c3e144f783e6 0xefc3c5824902ee 0x10642a58829044e)) (q (w 0x2c6a085c3cf0c16 0xcb4295847b04ae 0x17ac305810b06d6 0x1a4c59e84c7079e) (w 0x1a0c33d868b04de 0x81c0f986030d2a 0x42e42f86811086 0x298c1288b310cf1))) (q (q (w 0xf2420c811f0aee 0x1a0c33d868b099a 0x210c10386030d2a 0x1a04085867f0a86) (w 0x2c22085c60303e6 0xa40f4841902ca 0x6fc4218273040e 0x180c33f86950d02)) (q (w 0x260a128c10b0cfa 0x3b4014818f10c2 0x6fc503884304de 0x42c33e82510d02) (w 0x30c008410b8616 0x24431c867903ea 0x104031805700c2 0x15f2008c10b0d0a)))) (q (q (q (w 0x63e301869503e6 0xca40c788e30d1d 0x11c401d418f8646 0x19f4154868f0396) (w 0xc8c1938329031e 0x1a1430186950022 0x211434240118216 0xb401988550216)) (q (w 0x1a1400882eb0d22 0x69c55040118216 0x6a4243403b88ce 0x2ec20c410b8596) (w 0x69e02e87da831f 0x9461b28273103d 0xb2e486838b103d 0x2e5a23dc2fb052d))) (q (q (w 0x85a301c44d00c2 0x210423d421d843a 0x200c183447b8552 0x18a41b0847a8c73) (w 0x143628685068cf7 0x1b1233ec13d1639 0x54e0a78153156e 0x1daa345c8a90611)) (q (w 0x119c37a8165049e 0x11bc55986df0fe6 0x1b1c267848f03e6 0x1d8424484410e9e) (w 0x1394196872a8d1f 0x1b7c32a840115f2 0x7cc0fc84b71402 0x1d3c38d86c703d6))))))) (q (q (q (q (q (q (w 0x1bd2272c329094e 0x13943ac84cd1446 0x1224220804f0dbe 0x1d8421385e310f6) (w 0x10e2348c1130a2a 0x149c2e384e505ea 0x41c1a980d50026 0x14543b08691062e)) (q (w 0x44c253871b0d8e 0x21ec20f85a10a62 0x109c2f1852f05a6 0x2b2c13c86ae8d23) (w 0x1a4a13cc30b0d22 0x1a460e0827301c2 0x201a235c99d08d5 0x178c4ab469581be))) (q (q (w 0x1b7a362c42706a6 0x964097878b9092 0x17e42b747c38cea 0xe641cf87db8af6) (w 0x1b1c0f9833b079e 0x4bc36f874f0e36 0x1caa3e1c7c30cea 0xf8c287897f0372)) (q (w 0x1c2436f842710f6 0x93442441b98f86 0xf9c19e87a28f87 0xcec23b825507ca) (w 0x1d3c38d86c71092 0x200e39c812f0dbe 0x1b1c0f983cf0fb5 0x4bc36f874f0e36)))) (q (q (q (w 0x200c1d0839f0732 0x18ca0dcc1b90cea 0x1b212ac1ed04aa 0x11dc05c85e505f2) (w 0x1b620f853b09e2 0x177205cc1130f15 0x2e412c87610372 0x37428f40b98cea)) (q (w 0x13c1d9872a8373 0x6e4357881d0c1e 0x179c38486930282 0x1d443a7871b0d8e) (w 0x44c20c80b90dbe 0x4fc072880e8373 0x1ec07880d085f3 0xcec3df8019072a))) (q (q (w 0xbe41f183f70d9a 0x21241248693027e 0x44c3a880b90e8a 0x1cac02086df0372) (w 0x1c6c20c860f009e 0x1d3c363811303e6 0xc72068c7090dbe 0x2ef2078c4290116)) (q (w 0x28c37a87b30906 0x1d4406a84290132 0x2e40dc81130e8a 0xdc44d142f98e72) (w 0xa7458982b50ade 0x62c12b873107d2 0x205420f87fb02aa 0x15ec20e882f084e))))) (q (q (q (q (w 0x21243a283cf0bf2 0xbe4597855b0e72 0x104027872b01a2 0x7cc38d84190c1e) (w 0x1b7c3a781b90226 0x35407840d18d8e 0x189a078c41f0b66 0x64c189418b827e)) (q (w 0xf841ed82cd07c6 0x16e436883d68327 0x41c3188545059a 0x20da0c9c19301a6) (w 0x1b7c3a7871b0d8e 0x34606886550226 0x41c03580870011 0x152c29e88870212))) (q (q (w 0xfa418485c30b0a 0x1a4a004c04503e2 0x1abc05c87090c22 0x2e6503806b81a2) (w 0x34c04c81130851 0x2e605c80e70d5e 0x86c41640d18e12 0x86e01983268373)) (q (w 0x2c3a14ec1130f19 0x11dc17cc2b91402 0x2374247871b09e2 0x44c3ae83cf0bd6) (w 0x1a4a1ccc6c70e9e 0x44c27883e31396 0xa7614e87390732 0x64425386910eb9)))) (q (q (q (w 0x1ac3a7871b0bf2 0x44c1e787090c3a 0x13cc14e8417056a 0xe6423087608733) (w 0x9cc586875c8733 0x2b5c07282cd1436 0xcec39c83e30a1e 0x1a4c38483991212)) (q (w 0x44c21385e300d6 0x1cac55286548733 0xca403583330682 0x1d742d887088743) (w 0xb3449a81ad0922 0x17419181e703ca 0x12d41d0872b0caa 0xe640f583330682))) (q (q (w 0xca421385e300d6 0x1b4c33a41e5853a 0x1ac12782590dea 0xd0c0b9429d8492) (w 0xa7419886128687 0x18cc26784a70bd6 0x44c363875d079e 0x1ac395869108aa)) (q (w 0x11aa198c70903d6 0x1ecc5c981e1075e 0x1c2405c83310552 0x1ac0f287450ea2) (w 0x70449a81e283c3 0x1c240e0c3910b62 0x7943a2842301a2 0x9f2068c1e100d6)))))) (q (q (q (q (q (w 0x1d84347829d09ca 0x7943a281130a2a 0xf3c2bd84270bc6 0x1772068c0d10eba) (w 0x50c218429d83ca 0x1b6c34783291596 0x44c2448441053a 0x1a4c06881e50e8a)) (q (w 0x1ac05c81c0853b 0x78414e875d0e12 0x29d446a88be8173 0x7061d783ad01ca) (w 0x1b6c34782790e55 0xebc08984410eba 0x2b540f287450172 0x78403581c10e72))) (q (q (w 0x1d4405c88f701a2 0x1c2434981e50e8a 0x44c28a868e8173 0x1732068c1e50e8a) (w 0x342089c5af008e 0x16c43ae875909ca 0x1ac28a87610e12 0x17ac21f81e50e8a)) (q (w 0x2e421385e3079e 0x2e626f84aa80d7 0x1e9c22b40d18cee 0x1ac4ca84270866) (w 0xe14338847101a2 0xb740b9880d0532 0xe9c33788f7072a 0x34633383af0cee)))) (q (q (q (w 0x19bc47b82df0ccd 0xe9c1c2899483c3 0x206c0f0831f075e 0x10f41d3866f0cce) (w 0x109c3d389fe83c3 0xe9c33786671036 0x2420f2c3af0cee 0x12a40f581d303c6)) (q (w 0x25e40d68165055e 0x1e9c00a820508b2 0x109c27082cd0bd6 0x11c425581e5079e) (w 0x19c40f0806b086a 0xebc33b83950cda 0x19cc33788f705e2 0x18b42198942802b))) (q (q (w 0x19cc1d784270bc6 0x5440682cd0552 0x19bc33383a71036 0x19bc333881b01a2) (w 0x2e40354015874e 0xe1c57640b98cee 0x92450b86630f8a 0x2e425584f509ba)) (q (w 0xebc33b8671072a 0xd642a7858a8173 0x34626f88130a46 0x34404283eb0f45) (w 0x17f433686650cba 0x34623c81950836 0xe1426184330c59 0x34433488eb06ae))))) (q (q (q (q (w 0x106c30585fd09f2 0x1ac26f83bf079e 0x19bc47b82f1072a 0x19dc05c84550912) (w 0xe144da40d1875e 0xebc33780d11362 0x34605c83a7075a 0x109c14c880114a5)) (q (w 0x17620f0c3370f5e 0x78621381e10bc6 0x141414c879f1289 0x20042f1852f0866) (w 0x78e01f842705a6 0x19640f181e10c6d 0xebc33788f7075a 0x19cc216842b002a))) (q (q (w 0xd940e0401581a2 0x19bc47b866314ea 0x4400a86690846 0x18643b840158172) (w 0xdfc1ba84d68173 0x107c2d0846881a3 0x4440308667066e 0x1334427411181ce)) (q (w 0x44452a81f30cc2 0x247c31b8a63023e 0x5442e865f01ce 0x2ec2d141118cc6) (w 0x2b408b8469023e 0x7cc58f80908383 0x9bc05741e183d6 0xfd4502804311b2)))) (q (q (q (w 0x196433181110cde 0x79621a852e83c7 0x5bc0aa89e7059d 0x7cc02781dd02d2) (w 0x79433985b10cbe 0x10742d988290bbe 0x10fc333841f0832 0x1ac14989fb0ce2)) (q (w 0x281433482ad03c6 0x199432e865907ea 0x196c00a866f0cda 0x5a61f186630222) (w 0x7ac0f98a6f0121 0x19620b7c663099e 0x204c25f41e38286 0x19741e785eb097a))) (q (q (w 0x7841b486770cca 0x19cc0f18431069e 0x5a400a866f02de 0x78c218416f8a2a) (w 0x540b4816f0652 0x11c45118670802b 0x137c40b84010122 0x197403584410832)) (q (w 0x1334330866d0cca 0x129c092867703f2 0x19844f0826f0ce6 0x19dc0fc8125099a) (w 0x145400a86370cb2 0x56088865b0cc6 0x1322088ca4b00d5 0xf9c41a4169811a)))))))) (q (q (q (q (q (q (w 0xa8c3c2416f87ca 0x19620f0c7bf052e 0xf4c3358b891416 0xfdc4f2810e83c7) (w 0x11c37341e587f2 0x11c39642798c82 0x27c00a429d8cae 0xb3e0e88872855f)) (q (w 0x1aa178ca9300d5 0x186c083433189aa 0x195c09286b086b3 0x14243c88632870b) (w 0xd6602783588733 0xe8631d81210c6d 0xe8409581250cb5 0xba436683d88743))) (q (q (w 0x223c42383d6874f 0x166431f43d785d2 0x2bba1ebc3d711d2 0x1aa1ecc5f10092) (w 0xd9403543e590a2 0x866260821886cb 0x1aa108c21100d5 0x10ec03543e789d6)) (q (w 0xfde260844087d7 0x1aa1fcc4d100d5 0x13041b344178996 0xd861b0806a86cf) (w 0x1aa1b1c36300d5 0x13a40354215842a 0x10ee46d806a885b 0x1aa21fc4c1087d)))) (q (q (q (w 0x26d403544419232 0x11a626089aa88af 0x1aa235c78700d5 0x1db403544838c6a) (w 0x12a64dc806a8923 0x1aa25ac76300d5 0x130454844c39362 0x1346463806a8997)) (q (w 0x1aa26ac4c11291 0x84c03544d79146 0x88e111806a8427 0x1aa270c4c114bd) (w 0x239403544e5957a 0x13ae2608ac289d3 0x1aa27cc4c11589 0x207c035450592a6))) (q (q (w 0x14ee573806a8a5f 0x1aa29ecafd00d5 0x2a0403545459312 0x162e26086da8ab7) (w 0x17822cccae500d5 0x13044c145cd8982 0xe6e260839a8bb3 0x1aa2bfc57f00d5)) (q (w 0x1ec403540438086 0x9be137806a8bbb 0x98a087c10f00d5 0x130410f42638982) (w 0x1786526806a843f 0x183216ac4c105a9 0x13040d545e78982 0x183641e806a8357))))) (q (q (q (q (w 0x1aa309c4c10fb9 0x5ac03546199366 0x186e3f7806a82d7 0x1aa313c9c500d5) (w 0xb2c035437d86fa 0x1436286806a8597 0x1aa318c67b00d5 0x94403546358ff2)) (q (w 0xa4e260829284a3 0x1aa05cc0b900d5 0x79403540d181a2 0x7963b3862e80d7) (w 0x12fc17b82b90f45 0x1c74364887b0fce 0x2bc217bc1f30ea6 0x7ec0b144c1812a))) (q (q (w 0x17c50f41fb83fa 0x238c019883280bf 0x285c31941fd80ca 0x18fe0178b468c5f) (w 0x195621384351641 0x2a6232fc7270e52 0xadc25d467388e2 0x2dfc37142b7897a)) (q (w 0x2b6a33ac7070e0a 0x15c437d4677867a 0x15c4373467b8dfe 0xefc1d88a168d1f) (w 0x1bda348c39509e6 0xefa348c691075e 0x1a4e1ca86f7142e 0x1abe33f811f16e1)))) (q (q (q (w 0x2ad2363c0370cfd 0x26da215c34f0856 0x1b4610580db023e 0x47c37786af0856) (w 0xa4501442b8cfe 0x1e2215c42b0056 0x82c02c8053160a 0xedc3c4803f0ef6)) (q (w 0x19fc08f86ef0762 0x3f202cc42b018e 0x1e633f811f07f6 0x19fc03c8a0b0415) (w 0x1e621580c10d8e 0x30433f80291785 0x2f0a063c42b0d8e 0x1ec1a7820b01b6))) (q (q (w 0x1bbc0608079018e 0x1b1c215867f023e 0xd3c08d820a80f3 0x25436386ef00f6) (w 0x16408f80790196 0x67c04140c18cfe 0x82c28a834f04ce 0x10ac37780c100a6)) (q (w 0x32c04a82210d8e 0x19fc02c811f00f2 0x1e650686ea80b3 0x281421880290315) (w 0x1cc038806f00f2 0x6433f811f0dde 0x32454a406f80b2 0x1c600c8a05012a)))))) (q (q (q (q (q (w 0xfc03a83b90861 0x1c407e8019140a 0x19fc08f86ef140a 0x19fa02cc0590032) (w 0x16602c806f0da2 0x16602c85bd0f8d 0x19842de81210d35 0x285c003405980b2)) (q (w 0x1c641b86ca80df 0x1294253877d0de5 0x1bdc56684710802 0x1ce378843f0a2a) (w 0x171c21b80050991 0x21c00983c713ce 0x1e5c163875f0626 0x1ad432082790b5e))) (q (q (w 0x14c437380590dca 0x106c2fe841f0b42 0xf1c002851a80eb 0xc5418980870026) (w 0x1b9435a8353020e 0x168429886e900b2 0x4e20d85fd083e 0x1b74258884d0dc5)) (q (w 0x1e616682d30de6 0x26403c899f0621 0x2d0421440798082 0x2a3c02686cb00f2) (w 0x1bdc56689a10026 0xca403a8515069a 0x16437286b50dda 0x1cc22a86910d36)))) (q (q (q (w 0x182c2f586e90dce 0x16f420f85a1079e 0x50c14984308027 0x1e603986910dde) (w 0x1b9c320833700e9 0x1d4009807880eb 0x11542de869b0dd2 0xcdc39a401380e6)) (q (w 0x285c32086f7077e 0x10c40a081430a2a 0xfd4373869100b2 0x44c32040758026) (w 0x1b9c2de869b00b2 0x107c1c185a10a62 0x4c1fa86910dde 0x18ca009c0750652))) (q (q (w 0x130431740758492 0x164217851503f2 0x28141a586411036 0x25843778013068e) (w 0x10a009c0730026 0x16c43ba407387ea 0x21e1f585b080f3 0x1c4060cb430dc5)) (q (w 0x16437286b50dda 0x2a3a038c5bd0d36 0x7cc30785d10766 0x10642bd80c10d96) (w 0x1b9435a86ed079e 0x16f434d80590dde 0x1c603886410a2a 0x1312060c19516d1))))) (q (q (q (q (w 0x11426c40c78452 0x32e0da8b248193 0x3f61198b170461 0x44e0f1812f0d11) (w 0x18920c5c3b11331 0x3b426841b58c2e 0x78c29d825083c7 0x264037866083c7)) (q (w 0xbf429e89e50f12 0x1b9435a86ed07aa 0x170c2a0854b0b0a 0x1bbc54686eb05de) (w 0x189c1f1839500b2 0x1b8c2df85bd0d36 0x2b64371406f86ca 0x1b3433f420b86ca))) (q (q (w 0x12d40f1843d054e 0x82c31386ef00de 0xa2c377879c80df 0x1bbc4f241e38cfe) (w 0x1bbc3c486928417 0x78c347420b8416 0x16448486e90416 0x78e34886eb072a)) (q (w 0x1bac325824d0ad5 0x2ea105c3d30cd6 0x1f3c11a42218132 0x129c32a42518dd2) (w 0x1c0c58c801084f3 0x60c13482448623 0x56c0b0838f0762 0x714090873284d3)))) (q (w 0x9a404c80ab0cde 0xa54107809106ce 0x14541888a4908a2 0x14140b0815b02be) (w 0x9a622684530e06 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2435213440149367177222),(3,3568508561317665567577733999289327619426951190),(4,16617317566372270724842119358006419473),(8,156),(9,1013409982253522998),(10,15100739608),(13,1121499123901980838),(14,534850550051423522049271996560),(17,66498963696978244198965396),(26,114363102503057),(28,6494033124652630605969),(29,1117019716349010086),(33,121510666289266),(44,12214255649),(47,1058472368484507807),(51,10551893420373096783894),(53,75264155693714945711775858),(54,67792656266175623258119570012198084625),(55,120408737988662),(56,123707273224246),(57,1013431426018943090),(58,12415533088),(59,8265082709507608813729),(60,71032952232065436533309608),(66,66528171884636),(67,1058472918575865970),(72,1425454),(78,123615100178952994213257234),(80,85772108693537),(88,66524144853024),(92,614088990132340620360750055538),(93,130872972157180921396854798),(94,1058442131243597990),(96,259997634974507448110030463010),(97,86871888756769),(99,111829918476946136319320103),(100,3800277003555106447377),(101,113811266068653),(104,121510330515570),(107,102265252978704),(108,927827291655602208),(119,136351925338169),(120,409868250168680467),(123,1400672816600842272),(126,767611684168065468537604784168),(129,1031424380426772503),(130,1288047087694594070),(131,1288047087694594062),(132,1288047087694561294),(133,16644907145),(134,16644833466),(135,69823878784449526273507442),(136,1058472919313989746),(137,123155772538913),(138,720663361889706129),(145,10552181678238582693913),(150,10067058759),(153,10671595673),(168,513446644826726406),(169,1630431714076123171),(170,222108060024866),(180,13651108582383788711955),(181,129207382007922),(183,117269494288334069109948482),(185,1058460275534569670),(186,10847144907794660253702),(187,6125540270296067348019052877791266),(188,8412539555311223431340),(189,1121523314097250473),(194,1035927981598785678),(196,126458669998286),(197,123709152288921),(198,1035941726299537583),(199,6752183897313234911246),(200,63140763971218915807341201539184787522),(201,542281209391555010140188172302),(210,109963579097225),(211,1040455222873677969),(213,1040445324517294195),(215,11806974655902626807840),(216,19999309867),(217,1058472916629209118),(218,1040440376714461232),(220,8523229028602338467990),(224,4381453608503622547940835714261006),(227,1026919682966642856),(228,1058470170803470504),(229,15772278959),(230,1058466322915647630),(231,68008940267284168001904671),(240,8412670174545703067793),(241,119309226369078),(242,1360182754641494030),(247,1657391190573965353),(253,1026919682966675601),(254,1040445325188653215),(255,9150593919656718098464),(256,67707889390457443955507230),(257,950373334385942679),(258,58830449360938),(261,8264961083726608728111),(262,168232929878034),(263,1062978719843836079),(264,100617462112370),(265,1121520564580032626),(266,102816619585650),(268,102266662445171),(269,113812742430862),(270,66497783087353573571510412),(271,75264192533139554221342835),(272,130872971697813208642543630),(273,1117016964818419826),(284,202317119488047),(287,828762946816860199),(296,93699794620288599509483542),(297,50583642456090),(298,25841274978329),(301,8486497689285307252936),(302,1035914785378320417),(304,8265123216607433457694),(305,1117005965138223182),(308,8671005668466967134391),(309,247616118444883924500303011846),(311,12550856818),(316,63229100089386),(317,1013430876397371545),(323,113811735699610),(324,14499591248083033849922),(329,8523422706478743789683),(333,11142761248914890154026),(334,9150512881256066441231),(335,1468216364308684806),(336,100957333674368742474727496),(338,1121523315976560841),(343,1013393482733314071),(347,111225603109568413039984674),(350,1026942225169875094),(351,15637995687),(353,1008925627570028688),(355,1504245710948802574),(356,1010265461218782103974638534688),(357,69823804848835749483831410),(359,1040455772629549103),(360,54978668748840),(362,119861331779699),(363,1486246156383649867),(364,827043686533867342118183862342),(375,1585320401323098144),(376,1117016964482875506),(377,1630361895557636173),(378,1657391190574424112),(379,8620638136082651562497068673392680),(380,259997634974507457455879233570),(381,113813212414094),(387,1558296054712647754),(388,1585320401323032608),(392,15369773215),(393,1504246261309063182),(395,1504245711217672206),(396,1053965468711075873),(397,86871888822305),(398,1558295504352788506),(406,15052993570294656000066),(407,1116979579207491614),(408,134155586650226),(413,53332488683552),(415,15200662105623265411104),(417,1058469621383405766),(423,1026944424327389329),(424,120410080755805),(425,17594266599438),(426,1058471271926030543),(428,355810211233259546),(429,14496194583),(430,111838108835827811588194388),(432,14295916658),(433,120410819158130),(434,14698569842),(435,119860996235379),(445,14508844000472858901004305),(446,8671010171516301705330),(448,359),(450,1116979578671136801),(460,9150404802563201564702),(461,8523413677836462268531),(464,86871620321313),(466,297135835857880420980431011864),(467,8412701701392563765405),(473,1026944423991386257),(477,2066251526631850164238),(479,66528171720760),(480,123160135155913),(481,123155973906465),(484,30790016974870),(485,11437823565354385104934),(486,128656685768782),(487,413),(488,123705796845721),(489,123155504037921),(491,125359426855119),(492,69520835506133846053937167),(495,986403780672307293),(498,1062978720179241074),(499,136905640812658),(501,129208120270962),(507,15705333875),(508,124808731189362),(513,113812742299790),(516,1585320401255530513),(517,12987052816778052313120),(518,28723388447),(519,1008893738242736161),(520,123709890977992),(521,463901001343385614),(523,134705409843314),(524,432),(525,420),(526,416),(527,428),(528,96217938993297),(531,424),(532,17594266632214),(534,136905641074802),(539,194620672491619),(540,194621209362531),(541,120410080493682),(542,15705358563),(543,15436898419),(544,842273746773524594),(546,321),(549,54978870100011),(555,74962071826278524797993074),(559,247724369865023502),(560,991329),(564,981903480251269235),(565,1058473471284658290),(566,1040455772025577647),(571,53332220182560),(573,8523350638987691802726),(574,13282196222757367775272),(577,124259646742642),(578,75264635318065311360942248),(579,136355079848104),(582,63779392733266),(583,7181500496),(584,124259109585010),(585,136351925583929),(586,517972787932479526),(587,53330005327897),(591,11806848545766137856032),(593,71032730740451889146880014),(596,1062978720179503218),(597,66528238952536),(598,1058458625931321514),(599,7785513052),(600,15906472108),(602,120411020378226),(609,74962071826278523992588402),(611,63779392602162),(613,1121516167875862643),(614,66524144861216),(615,7181303856),(616,1017933924792713330),(617,26391433527334),(618,837770147146154099),(619,1058472919716937842),(620,463901001410535438),(621,3288653839),(624,648584874647511056),(626,9150602976892477169778),(627,1675405039932162132),(628,134155586986098),(629,136354810732659),(630,1013423729169260689),(631,1008909132277989409),(632,53332488618016),(634,66527366414392),(635,544988886594871328),(636,9150395803062139527283),(640,123159127916625),(641,8265132239754842243105),(642,1099002566443196530),(644,1116992773749678110),(646,616567892599378012461369319538),(648,7785504860),(649,86445058939785592957034518),(652,1751936541212688390),(653,1666398390298755122),(654,1769950939722170374),(655,87971601793177),(656,123155772473377),(657,213311967002658),(658,4206308036808745959442),(659,1823994135250616326),(660,1842008533760098310),(661,224856839094306),(662,3449143),(663,1017928976990388338),(664,3514655),(665,1360181105307025455),(666,3837359664879322390560),(668,193138595101796551330933891078),(669,14698242162),(670,1026941121899708530),(671,3514649),(673,136351656935481),(674,1121520564311597170),(676,1117015865104793657),(677,3547423),(678,927828394321231905),(679,3187043),(680,179776862355490),(681,1026941125591105679),(682,3186983),(683,4021768550024229486626),(684,3186987),(685,9150602974692983881842),(686,12550774941),(687,3383599),(689,303),(690,123155906789409),(691,3837283081693209870350),(692,3186995),(694,936862535503691847),(695,53171553968163982672560954102063054880),(696,53332220174368),(697,927828391167139870),(699,3547447),(700,544988887131815968),(702,66527366348848),(703,102816619421810),(706,3547457),(707,3219787),(708,8744783628215493673102),(709,1117019716349190259),(710,14942313105852063088706),(711,15052993570294320398402),(712,347),(714,69521647356570215791575240),(716,1099007517198532722),(717,96768432914478),(718,1661872248266997774),(719,125359158403281),(720,3514703),(722,4427691511731091611682),(725,87971601784977),(726,3383643),(729,3514715),(731,129207784677578),(733,1058459723429658766),(734,12215115830),(735,120410617757883),(736,932332544577454225),(738,1657391190574424111),(741,1040451924406165709),(742,1013429776818970739),(743,104577987061911124087291978),(744,11807033199947459985440),(745,118761350357193),(748,1035947774888296563),(749,8117288054694580748433),(750,120960977551474),(751,3416427),(752,1058473471284396146),(753,3481963),(754,123314123386405014953541657),(755,70730646958599258543751206),(756,114363102445713),(760,8486322008206566809616),(761,1441182120482701337),(764,1855536377958367264),(765,136349642858551),(766,3449203),(767,12322785372643577421855),(768,1445708812874612768),(769,8523418198480466337951),(770,113812742340767),(772,120409073991837),(774,15369388146),(775,8782530966338077492384473463119886),(776,102815008792729),(777,134704805863539),(778,8043600154838469697559),(780,1121520566325100658),(781,995408780903792754),(783,17044175241230),(784,136355079848117),(785,7674777867757506666632),(788,127008090243279),(789,1558298803491717194),(790,1117019716349272262),(791,1116992773346951200),(792,69823436008539760924442726),(793,3758489632),(794,117108257243250),(796,1589821252104241226),(799,120957755957396),(810,517973337956999210),(815,70730646877534465519370282),(825,13208413755560050876454),(826,886435798775119776134854410287),(827,30226724537062932370300962),(829,1008919578711621664),(830,1013406134097363089),(835,8486340043495864393742),(837,3837359667078345654304),(842,120407194837145),(844,8634085152673193787434),(857,30789479899153),(862,371),(866,515045622238861879591110434838),(874,8486511180284925698087),(875,1837511533753065478),(876,202317387915281),(880,486447589735653418),(919,767557281178012723970635382790),(920,1585320401255989280),(922,544984488548237329),(923,1585320401322639377),(933,4206308036808745959447),(946,15772115103),(948,1504255607157899334),(949,34458075460063491642376224),(951,1585320401054588960),(953,113813011112078),(954,8560329705972183711912),(955,202317320953873),(956,13960339654),(959,1058459725644292241),(960,335),(961,3449209),(964,125358889861273),(966,53332421509152),(967,15772115098),(968,86871082672158),(969,113810125045910),(970,8265069173412978876431),(972,121509928083611),(973,12322780866295170981919),(976,711647912471961630),(978,58830382293040),(979,3481959),(980,100615447625752),(981,123155906756641),(982,1058466873409683663),(985,1040456872140914830),(986,8412692695292820635790),(987,8634112177563386011744),(988,202317320814639),(989,96723216208173269390852128),(990,127007553347782),(991,1026937277300465809),(992,11142297321521979711530),(993,30239724142617),(996,175925618925600),(997,129206643695786),(998,108205613165563492789141574),(999,981868287690743863),(1000,1008925625757204537),(1001,8412701699742960402574),(1002,123155906691105),(1003,129206509420719),(1004,981871589849776161),(1007,100615985512590),(1008,1396182408629731366),(1009,202317321011280),(1010,14027399318),(1011,202317387923503),(1012,1008926173902381086),(1013,23879015370789649801011222),(1014,9150593980134220038176),(1016,125909115060257),(1017,1044962122311065775),(1018,1612345298024603689),(1019,123705729695897),(1021,3514721),(1022,3579082724899838877728),(1023,1053968769125081187),(1024,3481935),(1026,8634112154473641828406),(1028,27112849451),(1029,129208120107183),(1030,127007553347786),(1031,990879889489084561),(1032,3689646075959501275142),(1034,3481903),(1036,1396217593001721878),(1037,1026944424327389391),(1040,1035927981598662798),(1041,7859263322892843270280),(1042,95667175751712),(1043,1116979579208007713),(1044,3547439),(1045,123155973890144),(1046,1040432131183337622),(1047,3416445),(1048,113812004143263),(1051,30225580672271335360290833),(1052,120960977592474),(1053,96218006151322),(1055,78617229123606),(1056,15369625702),(1057,1532082),(1060,3758481440),(1061,96217939001494),(1065,3383631),(1067,909812896971366493),(1068,114363102470286),(1069,12148154512),(1070,12550791327),(1072,1040432130981970062),(1074,1612355193964904486),(1077,120407261962385),(1078,8633787858466026315806),(1081,1040455772629549230),(1082,1666447868322136114),(1085,3481969),(1087,15906513068),(1088,123159598211216),(1093,792727553399988360),(1094,8486484158686758821927),(1096,12550750259),(1097,1117005969499996217),(1098,102816753819802),(1101,3689646074309831180294),(1103,3416435),(1104,166029410222094),(1106,129207784546474),(1107,927828394320977935),(1109,13208332681418425950255),(1111,129207784399018),(1112,15772434587),(1113,1058466322848465038),(1114,15772434575),(1120,1026940026213752974),(1121,1558298803491651610),(1122,126457931743382),(1124,96218677321870),(1129,355810211233259542),(1131,118761148981398),(1132,123708951306390),(1134,202317320814640),(1135,3449191),(1136,202317388120111),(1137,127007486197902),(1139,13960339611),(1142,15772434607),(1143,1950085030084952078),(1144,936862535503962271),(1145,120410617782426),(1147,125359426838732),(1148,1026932878515363993),(1150,102815746965555),(1153,29319698112943136233275424),(1156,53332421574688),(1158,1040455772025569454),(1160,87971601793169),(1171,3023201),(1173,1058466322915647686),(1174,6715398548333900587023),(1176,93468153200689),(1182,53332421525578),(1183,127007620407462),(1184,14765744338),(1185,199018786078794),(1187,127007687565462),(1189,129206576603281),(1192,213862662430738),(1194,1657384043413250121),(1196,129207784571087),(1198,233653469315120),(1199,3984965147614998290464),(1200,15503851727),(1201,114856586588201142180347920),(1207,127558852821199),(1212,1612355193965133894),(1219,1121523315976364201),(1222,8412701696994047139994),(1224,128108541313191),(1225,824246703410585742),(1227,1612413472376422503),(1238,1666456668710273139),(1245,127008090169494),(1246,118760544854169),(1248,990912325283471514),(1249,1117027413668823244),(1251,477436538968670242),(1252,87971601817742),(1253,129207382007965),(1256,1121530461661241528),(1257,129758144053347),(1258,166029410254886),(1259,1711434386572664924),(1260,1585320401323024416),(1263,12550750365),(1264,15772115101),(1266,136904500256972),(1267,122407096840658888262115334),(1268,1657383493724545103),(1271,100617059295386),(1272,113813011087505),(1273,129206509420686),(1274,129206509420689),(1275,1117019716349190294),(1276,129208120115407),(1278,129208120107150),(1280,224856839168034),(1282,1026944424931295389),(1283,12550791322),(1284,927841585306673206),(1285,10671595665),(1287,1058448728716075162),(1289,1819509228327788578),(1290,9150404814659709632569),(1291,136351656902713),(1294,113813011087535),(1296,1013412731167154318),(1300,1040432681274695830),(1304,8265136754352538648718),(1305,1121523865061097589),(1307,986391134678106271),(1316,810742502202261534),(1319,1013397337601654926),(1320,409871001766641678),(1323,120409073991839),(1325,119857237205085),(1328,12550619279),(1331,121510666248348),(1332,123159933321309),(1333,128653464543262),(1338,990912328639144093),(1339,981871586695684126),(1341,8523233530552564129959),(1342,74961924229792541808378024),(1343,6863017556719449718934),(1345,117112015798416),(1346,1040455772025569327),(1347,11812593830),(1350,1026944424931451097),(1351,7600878300365559554063),(1355,15101018232),(1357,8670996655768945770638),(1360,1117019716348870822),(1361,96218006151325),(1368,129207784276011),(1373,101167352135833),(1375,1026944424931434653),(1383,8412728727938801459403),(1385,1693419988130259000),(1390,136899801645086),(1392,711647909250457630),(1402,100615985537169),(1403,1035926881885814886),(1404,896331460222980056011221336171),(1405,9150620988537844391975),(1415,15052993577442286829634),(1416,129207784661167),(1417,11143175551486863466534),(1418,6863017558368784269427),(1421,13873608934619888418864),(1422,788217906391629969),(1423,129204428857489),(1425,128657893728352),(1428,202317119479825),(1430,14351864157160289329175),(1431,122406174417886809864421391),(1434,129206173704365),(1435,127005875372207),(1436,936862535235256395),(1441,12550791325),(1444,222853085791429195569276534799),(1447,1002758937318736161087940681743),(1451,1116992772810154000),(1452,129758144454826),(1453,3984933619667954950176),(1455,981863890114289680),(1458,8633724794875492786192),(1460,30226724577590381214236706),(1464,7674566196924947480712),(1468,1053962166686457949),(1469,65288783422209257534333078),(1470,936862535504150543),(1471,108203104088588605979025455),(1472,13873068562593491091512),(1473,9150625516330889363624),(1474,927843788423290895),(1477,1116994972370608217),(1478,111612242813070),(1481,127008090218646),(1482,129207784521915),(1488,720662262378012765),(1489,1040455771018895529),(1491,129206576603295),(1498,9150625516330956480680),(1502,2031713),(1504,8486340044054076768371),(1508,11745411121),(1509,842260002139545633),(1511,62871558931738411075223692),(1524,120410416078998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2565697 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec427f82590cdd 0x25e414c8469072a 0x11c4134874d086a 0x1e0c28a8755052a) (w 0x1c0c282841b11be 0x57c57b844d08a6 0x119a134c16102b6 0x113402781dd02ca)) (q (w 0x25bc3924315889e 0x7cc2138815062a 0x292413487f30122 0x56c227844d0622) (w 0x2852134c15f02c2 0x57c0ad81610a2a 0xcc41b3838e8623 0x26408182070762))) (q (q (w 0x10642bb82350462 0xc4414a8453089a 0xe8a081c2690dde 0x1f8c59682b50b52) (w 0xf24107809f0e9a 0xdc43068207042e 0x11c4569809109d6 0x119c57b84f502da)) (q (w 0x57c0ad844d02c2 0x1c543608451089e 0x106c3c18165082a 0x1bbc3aa842710f6) (w 0x40c13485150622 0x40c50586a88207 0xa3c1d8801c852b 0x7e4319401d82b6)))) (q (q (q (w 0x74337812b051f 0xc4409b82950c9e 0x14540b0815b04ce 0x1a3408186a904d2) (w 0xd5c10384c6803b 0xfd40728a7504e2 0x56c38184f90d1a 0x13a428a815f02c2)) (q (w 0x76226801d08a6 0x129c5008955161d 0x1cfc38a86c10886 0x18443464103803a) (w 0x1cfc09787f10cde 0x27a2097c703003a 0x1e942b889d905f2 0x1cfc38a86c10886))) (q (q (w 0x99e1e785eb003a 0x18cc25d81950a55 0x1b042218103161e 0xf3c2f589550e2a) (w 0x40e00e873f094e 0xc241b883390add 0x255408185110676 0x129c13387251082)) (q (w 0x4bc38a86c10886 0x2174524840d0ff6 0x1cfc0af816102b6 0xf3c2f5857b003a) (w 0x1144226820f0e9a 0x7428b84f30e06 0x141c23087548207 0x113c229833b072a))))) (q (q (q (q (w 0x2124124801d0e7e 0x56e0818091025e 0x1f9c25d833d0181 0x1c5436084430a1e) (w 0x21240f9801d0e7e 0x2441e785eb025e 0x32200ec15b0206 0x15c3ea40c183ea)) (q (w 0x1e84295806c8193 0x1a7c35386b304aa 0x18ec09881f10d2e 0x1b603180910f52) (w 0x1e4428a832f0c65 0xe2c3bc834b0742 0x133c35641038156 0x17a2097c32705d6))) (q (q (w 0x4c602b812f0652 0x4c403687a1025d 0x1b608186a50716 0x2872081c6390611) (w 0x7cc02b8091171a 0xe2c03681eb0f22 0x4be3df85e880db 0x1efc1904131803a)) (q (w 0xca425e415b80ae 0x206c3d5883e82bf 0xc7c00e80ab0132 0xd4c036416180da) (w 0x30a0cac0990082 0x654107c11f01ea 0xde44f880290042 0x586193816106ea)))) (q (q (q (w 0x3c4102804b1021 0x9bc21a835304aa 0xbac32486430ca6 0x191431b865105d2) (w 0xd4a0cac2cd0c9a 0x6560ca8267808a 0x11540d5893f0c61 0x9c60f8837a84d3)) (q (w 0x8f413882750c85 0xcc018826902ca 0x58419283a1032a 0x26403683870156) (w 0x5241bc881a80db 0x1a041f185cf01f6 0x164400e8357060e 0xc94013826d0dfa))) (q (q (w 0xcc01881e9047a 0x2ac036809105d2 0x5840168161059a 0x2443d58848805b) (w 0x2ac19281e90696 0xb402b823b0492 0x8e2036c1610066 0x1edc5de850708de)) (q (w 0x106c2f585fd0992 0x9040488207079e 0xe1c1ab81e904d2 0x6561bb83610652) (w 0x1d1c3a084710bcd 0x5944c88507177a 0xc1c1f486fe8477 0x8e42f585ad0dfa)))))) (q (q (q (q (q (w 0x25bc048846f04ea 0x65411e823b10c2 0xddc194838706ae 0x1efc1a4836107ee) (w 0x1b416683250696 0xbac174802d00ae 0x740b080310066 0xa4010820e805b)) (q (w 0x9c01880f480db 0x56a0a0c14102c3 0x4fc2ed415b803a 0xb61c5802c832b) (w 0x7cc0228b570c65 0x2dfc329420f8696 0xc2211cc6410ca2 0x4ba11dc64b16be))) (q (q (w 0x4be00e83610716 0x324084895d0a8d 0x11c42b342418082 0x1a6c35586b102da) (w 0x12940f980410482 0xc7c25080910652 0x90617580630056 0x9b640583eb1219)) (q (w 0x902138c9c30661 0xb41c5826d0132 0x7cc1dd82608483 0xa5c4e882490faa) (w 0xca425084170606 0x1de401582eb116a 0x7402083610122 0xe2c04c824100c6)))) (q (q (q (w 0x4be1c589f3025e 0x90627883e90df9 0x1de2130c83f0649 0xe2c09784691102) (w 0x4be1c589f5070e 0x24fc0c0815710fd 0xac2a9843f0942 0x22cc17383550fae)) (q (w 0x4bc1b2801d1256 0x133a097c38b005a 0x1ab435287a115c2 0x1234519865684db) (w 0x8e421a867308de 0x106c46f80c10ca6 0x5b440c823982da 0x99a14ac4190aee))) (q (q (w 0x49e3288741024e 0xa5402c892d06a5 0x244439826d024e 0xd5c04c815b143a) (w 0xd7c1c58387005a 0xba4097836507ee 0x1ab453b8510824f 0x9b610d81e884cf)) (q (w 0x8dc0b2816d0122 0x99c3524295840e 0xcc2133c12f024e 0x137434d8099052a) (w 0x15dc21e838b04ce 0x4bc01686ab0832 0x24457084d884cf 0xa56020806300ae))))) (q (q (q (q (w 0x11bc12485070d61 0x5b45bf82350ce6 0x184c34e818d0122 0xe1c04c829504ce) (w 0x237c20c85770d5a 0xb434d86ab0836 0x5ba133c12f024e 0xc1c11b808d12a2)) (q (w 0x10642d98577063a 0x59416682ad083e 0xd5c13488e308f6 0x1a8c352869f0d4e) (w 0x772046c36108aa 0x6d404881650ac6 0x104031809115c2 0x2641b087bf011a))) (q (q (w 0xca4016869b024e 0x99c1c583870f7a 0x123c356408d803a 0xfdc232846f0652) (w 0xe2c13387bd011a 0x21cc0c3408d825e 0xc40ca8681140e 0x1de44408057064e)) (q (w 0x4bc1fb802d015e 0xe2c234837506f2 0x9b2097c127070e 0x654340416f80c6) (w 0x8419341878a26 0x47c34080f502c2 0xa42014161830e 0x107c2988161030f)))) (q (q (q (w 0x264057816f0122 0x11a41ba8379011a 0x4bc09383870716 0xcc139412f805a) (w 0x104193842901a6 0xdd4097850306a6 0xe1c04c846906f2 0x4be04681270716)) (q (w 0x12c32285f10e5d 0x634048892d008a 0x106421483530aee 0x5be1fc827482c3) (w 0x18c401982c512de 0x6d63de8455064e 0x18c015816f10e5 0x4c40b08187036a))) (q (q (w 0xd8404683870132 0x4c6016838b025e 0x1bfa0b0c09904c1 0x4c40b083290482) (w 0x2361c5808d024e 0x4bc1b087bf0fa9 0xa5a093c01d011a 0x56c16f8027179e)) (q (w 0xd8409387d500ae 0x47c057838b025e 0x23600e802d011a 0xd4a093c38b0649) (w 0xd2c0488399041e 0x4c62848848825f 0x1b40618141064d 0x206c2128379025e))))))) (q (q (q (q (q (q (w 0x26428a87790696 0xb4057808d0716 0x162c0c240af803a 0x206c1b083f70a2a) (w 0x18c50e83250066 0xe2c04680af0fae 0x1812016c01d005a 0x236016838b085e)) (q (w 0x49a057c38b0c09 0x236046802d00c2 0x127a093c0ad0059 0x19ac1268033088a) (w 0x49c046802d0dd6 0x26449e8250825f 0x17cc338414186ae 0x1ba20a0c14102da))) (q (q (w 0x14b41ab8141127a 0x5061e7857b0836 0x49c0a081850121 0x20ea0a0c02d00c2) (w 0x21cc16281fd00ee 0x3dc11a407792de 0x274407d85fb07c6 0x52c2de8265012e)) (q (w 0x7f4464883b10b6 0x25e1b0832900c2 0x6642bd89d10ba1 0x2440c081f3079e) (w 0xd8431881e1012e 0x59403b83f7082e 0x50422a896104d2 0xe1c093808d0132)))) (q (q (q (w 0x1de00e802d00c2 0x23646e89270811 0xb7c013803300ed 0xb3417482eb0062) (w 0x80c01680a9025e 0x47c0574031805a 0x232016c02d0062 0xeac3da40318682)) (q (w 0x174a03bc01d0712 0xb41c6408d805a 0x2be432870a812f 0x23ba07bc3670085) (w 0x3ee269841907b2 0x1e22097c01d052d 0x7440d4141803a 0x56e00e88f68297))) (q (q (w 0x58a0b0c01d08ad 0x744f24163803a 0x60600e859e82df 0x23e20c2c01d0985) (w 0x743d94187803a 0x78600e87d2836b 0xd3a0fec01d1181 0x7415e4203803a)) (q (w 0x94600e853c841f 0x2b3a130c01d1319 0x740874265803a 0x99e00e8abe821f) (w 0x1652134c01d1409 0x741d9426d803a 0x71e00e81c6852b 0xd5214bc01d0f7d))))) (q (q (q (q (w 0x740bc42ad803a 0xad600e858882f3 0xdf215ec01d1535 0x7403542c5803a) (w 0xa4e00e829280d7 0xf5a16fc01d074d 0x740fd42f9803a 0x7600e8a8c83f7)) (q (w 0x18ca188c2cd11e1 0xb45c94315845a 0xd1e1ca83258c52 0x1e6a1a4c16f0649) (w 0xd36140827f0f02 0x137c246434f8e1a 0x18aa1aac283050a 0x22aa1b3c2830502))) (q (q (w 0x1f821bbc28504fe 0x178c4a1437b9122 0xa14140837d884e 0xe1e28a87108707) (w 0x17ca1aac3550e39 0xedc1d786650f56 0x1c341bb8717064a 0x15ec20d834d11be)) (q (w 0xe26367869f079e 0x3ac51b85330579 0xd9c3b4870f0e1a 0x132410385150e22) (w 0x17f441488010b66 0x106c20c8427083e 0xa0c142828104fe 0x1c640f983550712)))) (q (q (q (w 0x9421c4c6cf0706 0xf2c3e043998132 0x25e42ea88290aee 0x7cc142827f02da) (w 0x1c4c0b385228747 0x66c04041678d72 0x19142f08775032e 0x12ec194806908de)) (q (w 0x15d4020887b097a 0x7cc113837b03ba 0xf94252811f07d6 0xdee36783a30e2e) (w 0x17ac11881ef0a49 0xdec2b0855f0a5a 0x6c4252855902ce 0x1ae438981ad07ca))) (q (q (w 0xe8c38b824f0006 0x2dea001c6cf0e32 0x17843ba86650332 0x13f423783950166) (w 0x81c19884dd09f6 0x89c11a82310132 0x14b43c1811f07d6 0x17842378b1a82cf)) (q (w 0x1e0c2f5816702ca 0x19920b3c5610abe 0x81c06782330166 0xe542cc83310716) (w 0x14b427d84ff09ba 0x2ce08f83eb0f06 0xca403480810c89 0x68c05985ef097e)))))) (q (q (q (q (q (w 0x2a8401d846f0216 0x59402081110bc2 0xc0b381d903b6 0x1c5c1f5824f03e6) (w 0x1c64367871d0746 0x1b3c27980b1023e 0xf940dd81628007 0x11bc24084bb094a)) (q (w 0x134a034c3eb0426 0x1dd40b281571562 0xc38e80690bc2 0x7cc11383cf0bd6) (w 0xe38c83eb0d9e 0xc38b838106ed 0x1be436783830712 0x1a61d783248007))) (q (q (w 0xc113818d0df1 0x1da41c3871c8103 0x109c46f880112f2 0xa14140827f0836) (w 0x20638b80810e1a 0x1c3a059c2e903c1 0x283c069831d01da 0x1c62067c2830502)) (q (w 0xa04067810b86fa 0xc20f85b3050a 0x59e35e84c8819f 0xa0c14280cf040e) (w 0xd0c0ad40cf8df2 0x33c04386f8831b 0xa0408580030102 0x10444a04003850a)))) (q (q (q (w 0x2061b284b5054e 0xd9404084231281 0x21e1f189408103 0x33e14182810205) (w 0x40e001826f0dc9 0x1be2085c21b10c1 0x7c40e041038206 0x240c1ca89ef0d9e)) (q (w 0x47c09a8645066a 0x9fc3ef81170082 0xc37280ad0502 0x7c40c7419981b6) (w 0x66438680650d9e 0x191408f87df0082 0x2b406d8117026a 0x63e38880030dca))) (q (q (w 0x40c141828502cd 0x63e0c7868282cf 0x106c10388df0f99 0x6c37c419982ce) (w 0x1a7c09486330492 0x237c22e81650e22 0xc372818f0836 0x68e38b827f050a)) (q (w 0x7ac0ea81e70d9d 0x594230871d0346 0xd4c46f804108ba 0x4a4142827f0836) (w 0x1c5c388818f0d3e 0x9fc38b81990132 0x66600186e5050a 0x68e04c80410369))))) (q (q (q (q (w 0x6c60c7834d0d3d 0x60619281811019 0x1c3407682e707ba 0x6c637c81990362) (w 0x40c19282d5128d 0x13c52841c18332 0x63c34f828104fe 0x1c320ecc1b10e1e)) (q (w 0x6c60d881d90382 0x152c4fc80670e19 0xd9c06785b50652 0x63c34f812907d2) (w 0x6c404c81990e22 0xa0413f87ea80cf 0x1c440c7869f0252 0xb9c0c087ac819f))) (q (q (w 0x1c3409380670e1e 0x1b940d88099019e 0x14d2033c1990006 0xe543bc846f0652) (w 0x4a419282a912de 0x664388818f0d3e 0xd3c081806707ee 0x20fa033c18f0d3e)) (q (w 0x6b441688610132 0xa040b38205040e 0x63c34f8129050a 0x66438880030dca) (w 0x1da2067c0670d9e 0x1c443c0828104fe 0x9240d784d4824f 0x1a7c09481031452)))) (q (q (q (w 0x1b3c0bf8711031e 0xc372819900ce 0x10642c280cf0e32 0x42402081aa819f) (w 0x49c38680cf0132 0x1b3c0bf84190a96 0x1a7c094810300ce 0x1c4400186e5031e)) (q (w 0x14541aa40038332 0x2432001c0030206 0x582033c3eb11da 0xd8428a8185051a) (w 0x11fc11e8270819f 0xb14067812f0722 0x4441f583e5114a 0x135a067c06708d6))) (q (q (w 0x7242a284870516 0x6741f580cf0066 0x19e033811108d6 0xfac45282a7025d) (w 0x40e1b080cf80ce 0x121c11e80790a5d 0x12c40ab838f1542 0xa3445282c507ca)) (q (w 0x14541f580cf0922 0xcc25440798206 0xa4426b40cf80f2 0x40e03c80cf0932) (w 0xfac0ac82110ee9 0x44453d81c88223 0x29fa088c3eb0bc2 0xafc243803b02b2)))))))) (q (q (q (q (q (q (q (w 0x29f201dc3eb0222 0xec178855b02b2 0x5841c588ed038a 0x126403383eb0a2a) (w 0xee0818079019e 0xee01d82a700cd 0x19e001809b0139 0x1e60fc81250c65)) (q (w 0x14aa04dc3f50861 0xd7c097409d83da 0xffc1ba820e819f 0x49e24085e08207) (w 0x26ea0abc9090dd5 0x4420b0c12f058a 0x2e0a0b3c2170c42 0x70c0b382f102b2))) (q (q (w 0x58414588a505fe 0x59e1f5852f06c2 0xb140b08361071d 0xbfc5ca816682c3) (w 0x128a0b3c16107d6 0x1f428081f3114e 0x4445d181a900fb 0x22d401d82f102c6)) (q (w 0x1a02088c09107d6 0x84419882250c7e 0x186c0b387df0222 0xc0c4ac88b5004a) (w 0x70c0de81c50952 0x584452802f0066 0x15140b1411187d6 0x1f20b3c3eb130e)))) (q (q (q (w 0x49c0cb819b023a 0x22d4458803b02c6 0x874340407d87d6 0x59c03e83e70662) (w 0x186c24e80910606 0x70c0de81c5036a 0x22c445a802505ca 0x4441f58161114a)) (q (w 0x446449884880fb 0x53418a86ed0c1d 0x1064469804f03ba 0x49e0018427102a) (w 0x77457d84cd0b79 0x49c2848427102a 0x586424811103e6 0x59e3858a210a85))) (q (q (w 0xccc4ec836f05ed 0x92c0b385490fda 0x58402085bd0162 0x21240f981270a12) (w 0x44420f87fb084e 0x59e0018b2c82c3 0xc0848b4f0209 0x63e21e84d0830b)) (q (w 0xb0a0cbc2971295 0xc7c1c6805702b6 0xdac1834199864e 0x676154862c8337) (w 0x6a619283b70b15 0x22ba0d5c7810bfd 0x4d458e41af838a 0x6f600188108363))))) (q (q (q (q (w 0x14a20e0c0030a4d 0xc2c641d98006 0x846001858e83df 0x1462109c0030511) (w 0xc28e421b8006 0x6460018190843b 0x279a112c0030aad 0xc44d42338006)) (q (w 0x9c60018b0e847b 0x54213fc003165d 0xc5a441518006 0xa0e001860e8503) (w 0x1a142c0030bc9 0xc1d240078006 0xa36001832c8513 0x19da161c0030a71))) (q (q (w 0xc16442c58006 0x2600180088593 0x1216ac003106d 0xc5b440058006) (w 0xb960738bca8007 0x3a45f4802d07c1 0xba421d42f185d2 0xa4174877285ef)) (q (w 0x1e644a042ff85ee 0xe2181c2f706ca 0x51c2dd8a31166a 0x120c21e820f0156) (w 0xa40178303025e 0x250417f841105d2 0xbc417b836501c6 0xba417b802911c6)))) (q (q (q (w 0x51e0168bc08073 0x38c174806303c1 0xa8c0cc420f8d02 0x66617482df0516) (w 0x3e20a3c039028e 0x52c1fb81a90292 0x8403083731396 0x604406819900ae)) (q (w 0x83c0a388e3064a 0xe4174868101c6 0xba453081e08073 0x104201cc03901da) (w 0x238c410414791b2 0x78401c806305d2 0x3320a4c06305d2 0xdcc1bc8823034a))) (q (q (w 0xb60168146819b 0x51e37587370c81 0x1d0412487d10471 0x24439b88250d4a) (w 0x51e20f87fb028e 0xbe405980610191 0x20e401683e08193 0x17c40f2402d85d2)) (q (w 0x24420c8829028e 0x2cc03080570082 0x10fc156802d0192 0xe4174843b0292) (w 0xba41ee83e30302 0xb617483e106ae 0x34410b815d10fd 0x73421f82b50bba)))))) (q (q (q (q (q (w 0xe417482ad0942 0xb40768029005e 0xb4076818f0167 0x38c33f40c98072) (w 0x1252068c039005a 0x5b40ec84730dae 0x51e38286b70cea 0x344051815d8e0e)) (q (w 0x14c446f81070016 0x32420f841b0852 0x52404880d30616 0xe401680ed0166) (w 0x51c104823681a3 0x1c14383804b02da 0x237c20c85770c3e 0x2940ae41478836))) (q (q (w 0x106c46f81470146 0x1a7406880590192 0x24401c830b0166 0x3a407680d30292) (w 0xb401488e3005a 0xd941ed402d85d2 0x7c402481da8073 0x39c06d86808167)) (q (w 0x18cc12b85228193 0x51e210809081a3 0x64a094c1290d39 0x57602781498666) (w 0x2d620c0c4a712bd 0x2ac197418f8386 0x1dbc15c85a48333 0x6962bd85b904fa)))) (q (q (q (w 0x120dcc1b91451 0x12fa002c353009a 0xa0c2e141a5834a 0x7864158910839b) (w 0x164a0f2c26701f1 0x1dc19241f1843a 0xb8c1304077836a 0x85e01f80f8841f)) (q (w 0x71a094c1290dfd 0x67e0f381e9033e 0x38c1ee802701f1 0x9e09483f5023e) (w 0x1a020e3c80f0741 0x21ac0504027804e 0x27020f3c11f0a3e 0x47c07481e707ea))) (q (q (w 0x47c43583d283cf 0x87601381e70d2a 0x87408981150a41 0x3a401381e7023e) (w 0x16ac2904027804e 0x7a08ac11f0226 0x7e03d807f0342 0x4ba08ac3c30229)) (q (w 0x61c1c782a3019a 0x3360a080a9023e 0x10141ba818b0141 0x4ae0958642830f) (w 0x540c580cd01ed 0x10c40c383fb0256 0x792066c11f02b6 0xff421880db007a))))) (q (q (q (q (w 0xf44050403d823e 0x33207bc11f0143 0x3e201ec0f7007a 0x36c4e48021084a) (w 0x47c050803d023e 0x42010c115004e 0x1a72010c0211416 0xf600a80210242)) (q (w 0x47c1fd80950045 0xf41018021004e 0x494321403d8022 0x4a4010869d007a) (w 0xedc28b403d8042 0x23604688d88143 0xec4066c43104d2 0x47c1d087d50186))) (q (q (w 0x234134801081ef 0x45601e811f0862 0x4a2095c05d0121 0x4ba08ac021022a) (w 0x3dc1da83ab006a 0x4560108115007a 0xc6c01a815b0199 0x47c07b81150f56)) (q (w 0xefa066c03d0042 0x2dc5c040f784b2 0x137c1e7860b01ee 0x7c0148216816f) (w 0xeb40ad80f7807e 0x9c05b80430862 0xc6c08f803d002a 0x209c06687ab0742)))) (q (q (q (w 0xa440740b78042 0x1a1c02a8090822b 0x10401b808303d6 0x2d9418b408396e2) (w 0x11c4b14187858e 0x242023c187053a 0x16dc47682cd0f36 0x1f642a6869d008e)) (q (w 0x20bc2ec80ab0106 0x107414c82c10b42 0x6245338469083e 0xec421883e304da) (w 0xf40108027023e 0x4a421f80b7019a 0x45403d40478042 0x10c13d85168107))) (q (q (w 0x47c06680b7008e 0x20a023c03d004e 0x2fc0114083806e 0x203c47382ab0722) (w 0xedc01380830032 0x14543ea85650f56 0x8408f803d008e 0xdfc06284848047)) (q (w 0x188c0978103002e 0x8c1e0825b006a 0xedc3ea8565004e 0x47c01e85150f56) (w 0x42011c0470042 0x47c21880430526 0x8c192803d004e 0x87c15f84d48047))))))) (q (q (q (q (q (q (w 0x9e05589bd04be 0xd601080230251 0xd601a83b10141 0x56c1d6826701ed) (w 0x1eac18d83a10046 0x47c010803d006a 0x8e04980f28043 0xd62b2855d0041)) (q (w 0x133a01ec4ef0041 0xc6403d81eb0652 0xf40e2802b1116 0x3840118163002e) (w 0x15943d58021023e 0x1f5401b80350faa 0x25410140178aca 0x1ea011c1950862))) (q (q (w 0x1094134801914c2 0x47c07080370046 0x6600b83b10042 0x24c41c2857d04b9) (w 0x25403680f5004a 0xca41a5814b0742 0x145408f82690862 0x5c192808d0022)) (q (w 0x108c0e3831a8047 0x5c08f80230762 0x239c1a580c28047 0x5c010802301c2) (w 0x6fc14d80908047 0x4942844025835a 0x9413a403596ae 0x10641e48829040e)))) (q (q (q (w 0x264012c059006a 0x8415d87e5137a 0x5c1d083b10a2a 0xc1407c40358046) (w 0x10945418035025e 0x840708023023e 0x2ac0124035802e 0x10c14985d90132)) (q (w 0xec401a809b0862 0x1454011811f0742 0x9601080e1002e 0xa4c21f81af14d5) (w 0x3e41f18073010a 0xdc00a88270242 0x47c07080250032 0x5c28a80230042))) (q (q (w 0x23f41e440178022 0x45c05680590132 0x93400b811f0042 0x47c08b80ad00b2) (w 0xac0548015002e 0x47c0738119022e 0x45a00cc021002e 0x148405481e105ca)) (q (w 0x8400b811f0226 0x184420740238032 0x8400b80190046 0x7cc1418418802f) (w 0xe440fe83928033 0x10a41ad82528043 0x9606a84288047 0x36006800f0929))))) (q (q (q (q (w 0x2ed2007c3630c31 0xcf423b40358736 0x53c0a681de807b 0x6e40cf8a28808f) (w 0x264020805982fe 0x107c2988429020e 0x1ce0f58b3680db 0x1ee3858493077d)) (q (w 0x9f2031c0630215 0x20e0bf85851792 0x2182031c2a900c5 0x1b4048408d8386) (w 0xccc3c6406d86b2 0x59c29140938dfe 0x13142198034812b 0x89c46980050122))) (q (q (w 0x20b2002c06d01aa 0x640488035135a 0x137c00280990202 0x1c2c20e889f00da) (w 0x1638086b70df6 0xa8404283c50851 0x11e425b84b302ce 0x14ac27d85230b2e)) (q (w 0x16840fb860b09be 0x124c20f84cd079e 0x1adc37d870b0dc6 0x1bf422a80050e02) (w 0x7e41a0833e800b 0x3bc5c58006810b 0xd4c02080770cc6 0x14c429f86b70e02)))) (q (q (q (w 0x1e20c8585083e 0x64048805d00b1 0x1c0400380990202 0xf3c04286430d6e) (w 0x68c08340078e16 0x107c29880070852 0x216c58a40078dfe 0x244124817f166e)) (q (w 0x1c0432182d500f2 0x126c43040598d6e 0x13b401a805d07ee 0x212414a80ee80bb) (w 0x1c02c805d0122 0x15e437f4007800a 0xe5402cc70b0926 0x1c002805d864a))) (q (q (w 0xc94154818c8137 0x1e40d386428143 0x124c05880b78122 0x1c04d870b0dc6) (w 0x692002c017000a 0x24c37d40078666 0x280406840938dfa 0x250c21c85c90a9e)) (q (w 0x54c380870705a6 0x177c37d803b08aa 0x14049841d0e16 0x674192409b8dfa) (w 0x1bfc1a38908817f 0xca436240c38136 0xb4425388dd0132 0x92412b82771452)))))) (q (q (q (q (q (w 0x1c1c38081d10106 0x20e20c83cf0bd6 0x11407782950c85 0x24442481f30506) (w 0x1adc38584190106 0x26c061803b0e02 0x112425d4005800a 0x1437e4083888e)) (q (w 0x2c405b805c800b 0x26c38586e30926 0xc22002c017000a 0xd4202ec32b07de) (w 0xccc27b409b859a 0x30e1fa8680816f 0x30c1ee80d300d9 0xbb400285170df6))) (q (q (w 0xda4101406d800a 0x169c218843706ba 0x280432181cf0b92 0x137c1ca85fd0d02) (w 0x1ec20d863300f2 0x1bec37184930186 0x145c1de87010d6e 0x1224036870b000a)) (q (w 0x824140407b88aa 0xfac03684d0818b 0x145c050800500f6 0x83c067406d802e) (w 0x135203dc0e307b6 0xcc43040cd8716 0x1bec05b86fe819f 0x38e3ca8018816f)))) (q (q (q (w 0x1ee1c882a700f5 0x102c10883970591 0xb400240e780ba 0xf8c069803881e7) (w 0x251c04c833b0852 0x3d61928365072a 0x2e14048853b10c1 0x3fc1b281930082)) (q (w 0x34c12840f78df6 0x1bec46983590132 0x40e0a689d481f3 0x62085c04f0031) (w 0x3fc38086b7170a 0xfdc01a80910227 0x74087403580da 0x145a00ec3f107e6))) (q (q (w 0x5c00280350102 0x31437d403581e6 0xf241a984290d6e 0xabc1d8807a8103) (w 0x1c2c12780810132 0xef434083f50026 0x4e01a8517000a 0x3f40ba80010419)) (q (w 0x7dc29185550ad2 0x124c07c84cd0ed6 0x1c0435b870b0dc6 0x14b4009800508aa) (w 0x162a000c0350836 0x1b4000801387ee 0x7413285dc806b 0x145c0028035064a))))) (q (q (q (q (w 0xb5a000c0170002 0x14407885370b0e 0x1d412240058586 0xa64432816509b6) (w 0x10420d88df0042 0x1afc07f80e28043 0x154414f40358e7a 0x1d6476809080a3)) (q (w 0xd5c432823f0a35 0x2ac4de838f0532 0x13ec124849301de 0xe5430588df0bfa) (w 0x12ac1e7841b08e2 0x438584df0e0a 0xa5c42c812e80f7 0x2641b288c48103))) (q (q (w 0x5aa062c429005a 0x7a2071c9d907c6 0x70c4768055132e 0x11c40488b290c86) (w 0x106c2f588df0226 0x1561858705079e 0x7ac0488b1f0c85 0x3bc319884900f2)) (q (w 0x242010c0210156 0x8400c80f18396 0x1bec38086b70e0a 0x86000870b00aa) (w 0x1dac0aa81710465 0x1adc38286fd03ee 0x1b8c266824f0e02 0x59c0fb852280ab)))) (q (q (q (w 0x1c0435b86e3099a 0x1ec38580550852 0x1b82010c0010042 0x44c25382f50896) (w 0x1c1c38287010616 0x1bf438583cf0bd6 0xca457c864280ab 0x12e40f581f90122)) (q (w 0x129c23882f50b8a 0x1c1438580550df6 0x177c1e785eb0e0e 0x860108001083a) (w 0xfa448483950045 0x118406186fe8047 0x84069870b0072 0x284c068405580f6))) (q (q (w 0x312061c27f0436 0x4010807b00aa 0x50446b812e8003 0x600b80008043) (w 0x11e41480470505 0x12fa02ac3330df5 0x7dc13e407380e6 0x1ce237807280f7)) (q (w 0xb62062c0550481 0x84c15882b90fc6 0x92c03d40d18b0e 0x2a1c59a80bc80f7) (w 0x5fc066817b05da 0xc4c04d8308817b 0x7cc14185a30b86 0x40a480bd0122))))))))) (q (q (q (q (q (q (q (q (w 0x24204dc6b70e02 0x26c0208b85011a 0x24c02a86fb01fe 0x1cc14c859c811b) (w 0x17da039c7f308da 0x2440f987b90506 0x1ce35b870100e6 0x33401783df0301)) (q (w 0x11b443080cf08de 0x2e14048817f0fe6 0x1c1c1fb80730082 0x15437d80ff011a) (w 0x24c02a80f70126 0x9ac0b481d8805f 0x19c0848429009a 0x1c1c3ff82f3050a))) (q (q (w 0x9c3318b11073e 0x13c435b8701087e 0x14c402a8477072a 0x177c20d85fd083e) (w 0x4089841d0122 0x9e37d8093005e 0xbe1b2808713b1 0xf3c2dc8093004e)) (q (w 0x692013c6ff0df6 0x1b8a026c3cf0bd6 0xf8c4e54067804e 0xf3c2dc89d90d02) (w 0x11f2039c6fb07ee 0x2c44383848f0572 0x2441f680d10bae 0x44c02e807b13b2)))) (q (q (q (w 0x13cc380867b00aa 0x16e42bd8455077a 0x107c2d083cf0bd6 0x19c000809300e6) (w 0x272c383405d8df6 0xf8c0018473091e 0x15403d89d90d02 0x15ec38086b70e0a)) (q (w 0x1bec37183cf0b72 0x176013809300ba 0x27c19283b70cc5 0xc941d4847a80cf) (w 0x19c1a9407388aa 0x21e19c819080cf 0xf2046c0230e3d 0x7c414f403d873a))) (q (q (w 0x6f204dc0a50146 0xd4c11b804b0412 0x2ba05ec41b0a5a 0xe4c1c78299076e) (w 0xd940cb80c4815f 0x5b40608643015e 0x18d420d88df0e0a 0x264371809f0cc6)) (q (w 0x12c0a88236813f 0x70440440af82da 0x29408084130183 0x25c01040cd8146) (w 0x8609782a30282 0x15dc08280af0211 0x15c45940978a96 0xca418888c2815f))))) (q (q (q (q (w 0x17c2067c6fd0482 0x102432140d18812 0xc042ee40f38dfa 0xc207bc5cb05b6) (w 0x2e2c33d40f983ea 0x3fe2b9820081fb 0x3e637e80f90c85 0x242082c4cb00e5)) (q (w 0x5fc0484109836e 0x1960328090821f 0x242089c77f0121 0x2d0c04841159096) (w 0x46658e8090822f 0x24208fc1d10305 0x744165412182f2 0x5065518090824b))) (q (q (w 0x2e20a4c67d0121 0x7ec04840b983a2 0x32e06580908297 0x2420a8c7d70121) (w 0x6c4048405f80be 0x56e0c7809082a7 0x242031c0630121 0x51c3214091819e)) (q (w 0x51e31a8020819f 0x5220b3c0010d39 0x7e4340864301b6 0x59c28b80db899a) (w 0x52638580170162 0x1adc38289c70f81 0x15ec38081f300f6 0x5a620c8829079e)))) (q (q (q (w 0x90404083690589 0x190c01681130256 0x1c0435b863300f2 0xd0419c800480f3) (w 0x34c15e82410dfa 0x5c41a984290082 0x1c1435b8489045a 0x11bc51940058616)) (q (w 0xa641ab845b098e 0x8dc04c8391071e 0x106c46f84190aee 0x24241b4828882d7) (w 0xcf419c81130102 0xaf412080f30dfa 0xd4c214804101a6 0xedc002816b0456))) (q (q (w 0x1e4124824d0cc6 0x1c04279869d00ba 0x52420f87fb0dfe 0x7e406b40058e0a) (w 0x1203cc6330d02 0x12240b4822700be 0x160a48515002e 0x64411282cd0335)) (q (w 0xca419e83390646 0x4ac3c6890907d2 0x13cc01680f30dfa 0x16cc38086b7000a) (w 0x1ec30e841f0ff6 0x2060a483cf0af6 0x20437d80e30189 0x1437f841f0ff6)))))) (q (q (q (q (q (w 0x31607f86a48103 0x1c1434e809f012d 0x106437f8005044e 0x17c0a485150102) (w 0x5c2448169044e 0x141548150800b 0x3f439a80ce80bf 0x1bfc02a870b00b2)) (q (w 0x17c113806d0d3a 0x1b434e405f800a 0x36c385406d800a 0x27e09b81408103) (w 0x5c02f808100d9 0x1b600b884880bf 0x5c02f80b10e15 0x35e06f826080bf))) (q (q (w 0x1f61f5812500f9 0x41203ac3eb00e9 0x1404980670082 0x17434e406780be) (w 0x12c40ad405d8dfe 0x1540f9804c81c7 0x1bfc07ec6b70df6 0x115400b834901c6)) (q (w 0x38e002805f09e6 0x1a0207fc12900b9 0xb400b805d01ae 0x35e07182e10516) (w 0x2e9a033c0670d39 0x19c37e878d0652 0x24c071c0170dfe 0xd2206bc0d7002e)))) (q (q (q (w 0x17c00282e7095a 0x19a06bc0d70212 0x17c002810500ca 0x142c063406581ae) (w 0x17f42ac82b71626 0x106c29185eb1052 0x7cc12583cf0832 0x122435b87011092)) (q (w 0x17c279800508aa 0x19407182ad0866 0x37c0a9864280cb 0x13434081f303f2) (w 0x1bfc37d805500ba 0x19422a84f30d6e 0x194049800500be 0x15602f8515002e))) (q (q (w 0x15403e800500ea 0x9e2002c227000a 0x1c14383807b05a2 0x141e7857b0e02) (w 0x17e28a800080ab 0x152032c36d0519 0xc8437d4055802e 0xb3418783290082)) (q (w 0x250c3dc88a10532 0x1ffc383816d1156 0x20a41e785eb0e0a 0x177c20d88df0832) (w 0x15602a8005083a 0x6a403981230cc5 0x1541fb869d00ba 0x1bfc00284190a96))))) (q (q (q (q (w 0x141fb80ff054a 0x17c02a869d0002 0x244049405f8d3a 0x4e408c80d301d2) (w 0x1ddc12686430cc6 0xf3c2f586ff00f2 0x1c1c02f841f0b66 0x20402f4067800a)) (q (w 0x5c033851500ce 0x19e0a7810280bf 0x2c4039c4a7056d 0x1adc38381f30f92) (w 0x17ac2bd805508aa 0x156002805f079e 0x15202fc1f30f75 0x33c5c54055802e))) (q (q (w 0x1c2c02c869d010a 0x1661e786ff0002 0x144419d837109cd 0x11dc15c848e80eb) (w 0x181c03a8003067a 0x1bfc02c84f30a56 0x1a7202cc7010d6e 0x164000870b01b6)) (q (w 0x1c1c1e7857b00f6 0x162000c227000a 0xf3c2bd807b0a2a 0x1c1c02a8001044e) (w 0xbec1a44001800a 0x28c11e40598552 0xf3c2f582b680eb 0x1e605881f31092)))) (q (q (q (w 0x187400181910675 0xf3c19e83390496 0x2c40f984cf1092 0x180c167407d894e) (w 0x2061a483250522 0x1adc02a807d0dfd 0x400287070e02 0x140588a96800b)) (q (w 0x122c18940018002 0x2cc36c8049066e 0x600b8000800b 0x1d2a024c3b70649) (w 0x18cc118823503da 0x1b8a02ac4190aee 0x7ac0af40858002 0x190c095859b0646))) (q (q (w 0x250c3bb81ad059a 0x1bfc3ff84a704f2 0xf3c2f587070e0a 0x246078841d0bbe) (w 0x1e344848955010d 0x1bfc37e84a707d2 0x17ac38087070e0a 0x190a043c3cf0c3a)) (q (w 0x2ce0f5814b0062 0x1bf2063c0cb0241 0x31c38386ff0166 0x3c421e802d0a8a) (w 0x246042810d0122 0x5c04880630109 0x190c077828e80c7 0x18c28a81668123))))))) (q (q (q (q (q (q (w 0x27e04f86808167 0x242031c0630166 0x2ce08d8a4f027a 0x212405980a701dd) (w 0x59c0318bbd0dfe 0x29c05d40b3810a 0x10402d81f30122 0x2140b384190166)) (q (w 0x1de202dc01700c6 0x24615484f70652 0x190c3c683291295 0x1a7437f86fd05aa) (w 0x10fc15686b70e02 0x11bc28640a780c6 0x10b41b0868b071e 0x1dcc191812f0652))) (q (q (w 0x3ca059c05b02de 0x10402b80470b86 0x31e03181f30e02 0xca41a280090c85) (w 0xbac06383230166 0x18c0f987010d6e 0x1bfc01686fd07d2 0x412004c0a70d3a)) (q (w 0x16c34e86ff018e 0xd22053c02d0012 0x261c2a281c905ba 0x21400480a707d6) (w 0x2602d851500b6 0x22053c51500b5 0x138c0f74009802e 0x12bc4aa833902aa)))) (q (q (q (w 0x129c3dc87f507d2 0x1c143ff88490dfa 0x237c03387010e0e 0x106c37f85eb1052) (w 0x18c00483cf0832 0x13cc04340b3805a 0xbba043c02d00b6 0x1fec41780c78322)) (q (w 0x17d42f6833d0672 0x31a065c4bb0d16 0x31e2dc861d0bf2 0x21e0598009010d) (w 0xb407c805700b1 0x2402d87070dfe 0x5c0538063010e 0x18406487de8013))) (q (q (w 0x24a004c0850012 0x2402e405b80de 0x24000805a80bb 0x24013869c80b7) (w 0x4b2013c05d00b6 0x16e2b881ab0132 0x600085bd004d 0x176405680e90229)) (q (w 0x2405684d5021e 0x1c2a02ec0270002 0x18602e8009016e 0x3f2031c159023d) (w 0x90c10c806308aa 0x1744248249048a 0x9c00080ad0012 0x132000c06109e6))))) (q (q (q (q (w 0xccc0f984f70d92 0x1040f980ba80bb 0x437f4061815a 0x29a457a80f28003) (w 0x437d89d9005e 0x241e785b9004e 0x1454000c6ff010a 0x404f81668013)) (q (w 0x264a013c0010a2a 0x3bc09d87f70052 0x2140b380011092 0x600b8009004e) (w 0x1d0c3a08b230ca9 0x9e0dd80008013 0x2014c1c50001 0x394000402f81da))) (q (q (w 0x216075800080c7 0x2043c0e10001 0x9cc000409381ba 0x29e13a8000813f) (w 0x2056c2150001 0x110400040b39086 0x33e4f08000816f 0x206bc5bf0001)) (q (w 0x225400040db94ae 0x37e272800081bb 0x2070c1170001 0x2e5400040e384de) (w 0x3a6304800081cb 0x2075c78f0001 0x1d9400040ed93be 0x6e00d800081df)))) (q (q (q (w 0x2078c57f0001 0x20c400040b98172 0x60d7800081e7 0x22404588050991) (w 0x9e437840f98146 0x28243c686e881fb 0xce4253819081ff 0x197a081c6ed0de6)) (q (w 0x1c433f4105879a 0x3f607e86f280e3 0x10a2084c1ad013d 0x107c29881070016) (w 0x38607080108017 0x1ab435180310c75 0x1b52018c7910d4a 0x382068c88d01a2))) (q (q (w 0x8cc0aa410d82c2 0x1ec4e389d4821f 0x45603987568227 0x11a08bcb7d0d41) (w 0x2f208cc1d703a6 0x53c23a810b0136 0x1e9c5bf82b3088e 0x271c0b68495084e)) (q (w 0x19c12589d50106 0x17ac2bd81f30f92 0x5b42138815079e 0x1f2412781148107) (w 0x15ec04186c303e6 0x132204dc3cf0bd6 0x6f410482370116 0x7cc4ea84d9001a)))))) (q (q (q (q (q (w 0x21b40b68b7f08ea 0x26c35386ab0d5a 0x14b421387a7102a 0x81204dc41b0bfa) (w 0x75c14c83291672 0x1e9c33989790afa 0x125205ec041084e 0x46419482cd0ada)) (q (w 0x2a3c07e87b91286 0x201437980190082 0x1ad437686f10d36 0x17ac2f180eb0136) (w 0x3841e784270832 0x109c40a81da8137 0x26e00b809a8217 0x46604d843f1161))) (q (q (w 0x18f432680c30cad 0x1ec11e411b808a 0x15ec3618749023f 0x20c069800b079e) (w 0x26c069842901f2 0x38408c841b0bfa 0xc3c19481168107 0x250c3dc84d9059a)) (q (w 0x5b424a829903e6 0x20c35586ad10da 0x109c2f183cf0bd6 0x8f2041c0e10232) (w 0xf3c2bd87c90fea 0x1ad4402841b11be 0x2c07c86f10dda 0x17f4041869b0852)))) (q (q (q (w 0x26c08c80d30836 0x1c8c08f400b81c2 0x10a404c80a3036a 0x15ec027804b0082) (w 0x10644148067079e 0x26e02c858a8107 0x38207cc1d50469 0x20a44504117859e)) (q (w 0x1f2208cc0e10832 0xf3c2bd8119045a 0x3e208cc0e106a6 0x17ec20c862f0aee) (w 0x1ad400c80e0823f 0x1a6c0708a8f0dda 0x48e0f981268243 0x8a40d689d30989))) (q (q (w 0x1294285810b03ba 0x20a403c81f31092 0x1a5c20d85fd0832 0x2c22a80e10232) (w 0x30606081de824b 0x9fc114808f098d 0x92c28581550226 0x1e442485851052)) (q (w 0x1c8c22a84190106 0x1224005804f0d76 0x1e52047c12501c2 0x13cc0f98515000e) (w 0x384350869708aa 0x3841e781310bd6 0x1e092808f0016 0x13c35d83cd00f1))))) (q (q (q (q (w 0x38400584550232 0x29ac03c408f800e 0x1a5c070800b08aa 0x45a003c08f000e) (w 0x8bc060408f87ee 0x251c21983570992 0x28c0528067022e 0xd4c41485fd0132)) (q (w 0x122407084190836 0x1dc08f408f811e 0x2c00380e100b2 0x38404181010082) (w 0x1de0058007011e 0x1e82047c3f7059d 0x242423b86a3015e 0xaa419286a5072a))) (q (q (w 0x1dc00580070142 0x2c0708007011e 0x1de04e8126800f 0x78c19280070241) (w 0x234a003c00b000e 0x3aa005c33300b6 0x33c342405b805e 0x106411088d2811f)) (q (w 0x9c0b1404f809e 0x91c05380dd02fa 0x7cc02740278486 0x1c070808f009f) (w 0xa40768678811f 0x17ac0394029811e 0x7cc39483cf1092 0x38427984550d76)))) (q (q (q (w 0xa40708007009e 0x14442718210811f 0xcf43fa80030a56 0x133c21a85f911be) (w 0x1ca41e7841b1092 0x1c9c39186bb0e42 0x1c04781f3009e 0xa047c02901c2)) (q (w 0x212401e851104ae 0x1c8439682630e52 0x23c02787230d76 0xe01480e1000e) (w 0x21c5d0403d8a2a 0x51426f86850a22 0x212432382590cce 0x1aec396872905aa))) (q (q (w 0x384003804f0e46 0xe01e80030052 0x3a43e481ad02ed 0x1fa433c85851052) (w 0x129c3dc8b5b0bee 0x1a5c11386a50ae6 0xa435686a10d4e 0x384001800703e6)) (q (w 0x146a01ec51508aa 0x275c267852b00ca 0x17f412b80b3040e 0xf3c20d88490c3a) (w 0x1a9c34b803d0d62 0x7cc01486ad0d42 0x2b7201ec0e10006 0x13e07081f30f4a)))))))) (q (q (q (q (q (q (w 0x15f418680ab0175 0x13c358832f12f2 0x106420d884911be 0x7cc01e86ab086a) (w 0xa400186a10d5a 0x131a001c00701c2 0x30a014c0890116 0xac3e5403d8096)) (q (w 0xaa402c83490ef2 0x1124470404f8006 0x3b40084065888e 0x6c0b289d5035a) (w 0x20a407088490492 0x21d2043c0070832 0x9c4a38433040e 0x26408380d313ee))) (q (q (w 0x106c1a985310bfa 0xc0038087083e 0x9c02089fc804f 0x21c00180130006) (w 0x10fc17580e48027 0x640f980bc804f 0x1d043a187470f6e 0x2261e785eb00ca)) (q (w 0x50c01b8295003d 0xa4012401f8696 0x46c32b864909c2 0x1040258011003e) (w 0x17ac03282d50032 0x2ef404485cd079e 0x9c01680e100ce 0x21c00984191052)))) (q (q (q (w 0x24435240138006 0xc02780a10d62 0xc01380e10026 0xebc02b8030803f) (w 0xc9405f802d0136 0xc00f83f70026 0x11cc0068050804f 0x7cc22c845d03ba)) (q (w 0x6c0cc8244801b 0x1a9c34b800d02ca 0xc2c42487f50492 0x237c20c882910da) (w 0x1ab401386ab0836 0xc0708013003e 0x2a12001c017000e 0x1a62003c0d70716))) (q (q (w 0xcc0038a6901b2 0x4741fb809f035a 0xc50580e100a6 0x1341e6400781d6) (w 0x82c2f5814d097a 0x14040f983cf09a6 0x6b4015811d0152 0xc22a84f3013e)) (q (w 0x1e075800701c2 0x2762006c1ad0215 0xcc082800910ae 0xc04f8a0b035a) (w 0x1c075841f0ff6 0x27c0d680fa8013 0x384004800703e6 0x1a144ec8688800f))))) (q (q (q (q (w 0x24c534841f0ff6 0xc0038009810a 0x106403087de800f 0x38400180070027) (w 0x1f2a003c0030012 0x1040b981f3001a 0xaa402c834907ee 0x2600380e1059e)) (q (w 0x363e4824d0cb1 0x4d40f980d109a5 0x6b405480fd001a 0x1e4c07580f3005a) (w 0x1fec00180e1013e 0x1c20c8585083e 0x2600180c90012 0x2400382870005))) (q (q (w 0x1e00b80030192 0x444424805d0a91 0x1c004c16108aa 0x285c424401b81c2) (w 0x3843c980a9003f 0x32400d80070006 0x4c07040078006 0xc06480070006)) (q (w 0x7c28a8007802e 0x384001801301c2 0x5c00380030fee 0x2d5a001c0030192) (w 0x17c0888633000a 0x161420f85a103e6 0xf3c2f584191052 0x4e00180e2800f)))) (q (q (q (w 0x6e333824d0dcd 0x1eac013c84901c1 0x6c09180e08053 0x196c126869a8037) (w 0x6e3d580290036 0x1c2014c0970831 0x6c00a80e10f86 0x200ac013002e)) (q (w 0x52000c00307d6 0x1411d401b81de 0x214c43d87fb1416 0x160c5bc8a5b0abe) (w 0x1f243fe857b0b02 0x36a002c333002e 0xae042843b0066 0xccc002878d0f9d))) (q (q (w 0x1f0c3354005802e 0x1424b86668063 0x7cc2de802b0062 0x6c0708015002e) (w 0x1b407040058006 0x93402a401b942e 0x1cf433586eb0daa 0xae00180e10d7e)) (q (w 0xe2002c5150009 0x6a00ec003003a 0x3c400a4005800a 0x9a002c003000a) (w 0x1940234015942e 0x6e1e784190bd6 0x19a4013c1cd0e61 0x117c335866d0cba)))))) (q (q (q (q (w 0xd2407b806901c2 0xe5402c80410006 0x9c3754031864a 0xc435a86ed0dd2) (w 0x3dc03480e301c2 0x16402080030692 0x17ca013c325072a 0x1a6c3f486a50c02)) (q (w 0xe540f980270cb6 0x1a41a4832501ee 0xc00280e301c2 0xc60168004804f) (w 0x3843e180290ce1 0x12c11e40338006 0x1ba41a98255004a 0xcc35a86ed0cc2))) (q (q (w 0x1f0c34d402581c2 0x92c11e40338cb6 0x2d40ab40378146 0x19c01b866100e2) (w 0x17ac414804b00ca 0x1064424801b0c2a 0xc0718025079e 0x38401980e103e6)) (q (w 0xc4013800301c6 0x5c00180e3002a 0x9404080e0804b 0x54001800501c6) (w 0x44a00ac00301c6 0x19c04985c101a2 0x17ac414800d00ca 0xf3c20c857b0b72)))) (q (q (q (w 0xc07185bd0912 0x94016801501c2 0x134a013c515000a 0x145406881f30212) (w 0x38c00680930b82 0xf3c2dc857b0006 0x38400280250062 0x9c40814005802a)) (q (w 0x14ac015815708e6 0x129c3dc807111c2 0x1bc437486f304aa 0x19403380050cc2) (w 0x10642f5861d1052 0x38427980e3079e 0x9c00a80310006 0x38400180e3003e))) (w 0x5802e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1925351),(1,115),(2,152),(3,74962034820175093362450464),(4,9150593980138380451872),(5,436892597718614047),(7,1121520566727778418),(8,156),(9,183),(11,33),(12,3689560502618242146318),(13,216198622784774158),(14,127008694296730),(16,116562125750425),(17,436899193781739546),(20,34458186136019935823126550),(22,1794255),(23,1794203),(26,8265069139324829958175),(28,120960977158258),(29,129208120254578),(30,299611714386699475165250732047),(33,121510666289266),(35,130869909538296972857040910),(36,136904701501593),(42,282280554168840128482416803872),(45,1925339),(49,14698127515),(50,24696889391),(51,20267261987),(53,9187519001732012286066),(55,120408737988662),(56,15100985398),(57,111225603105064813412614178),(58,30225174812376516291387398),(59,1012689961949938155448210554911),(60,3984956117322979098656),(61,175925551767584),(62,282282671412527088152913133600),(65,69817495436279719643004943),(70,65894057664447705312911386),(74,3689596534713930211351),(75,1072090532207275337998464704534),(86,12282388594),(88,66524144853024),(91,100616455241842),(92,74962034928262586548764719),(98,8265123243000947015710),(99,68457675954358579298978949427441827872),(101,2434171435411992020351961683853344),(102,262474420197709230964178378775),(107,14698561738),(111,1117016964818460786),(112,46),(113,1499250),(115,123323420653510604347793440),(122,69823546688956921161187359),(124,93693817303194937204064271),(127,8043708257722670956576),(134,1117019165250994208),(135,30226502977949823379136518),(137,6491118820992486721675395101638688),(138,911194599560530100073072558114),(152,9150404802556692004894),(153,10671595673),(163,932357283320610930),(170,222108060024866),(174,66196436693304503045455903),(176,9150621001736144674848),(194,1002817873374779577945752330262),(217,1058472916629209118),(255,9150593919656718098464),(257,123709286916241),(273,1117016964818419826),(362,3689560502618242146321),(402,15503917263),(425,17594266599438),(434,14698569842),(460,120406858940439),(486,128656685768782),(487,413),(524,432),(525,420),(527,428),(531,424),(541,120410080493682),(542,15705358563),(599,7785513052),(602,120411020378226),(614,66524144861216),(628,134155586986098),(635,544988886594871328),(644,1116992773749678110),(662,3449143),(664,3514655),(794,117108257243250),(966,53332421509152),(1013,23879015370789649801011222),(1021,3514721),(1034,3481903),(1060,3758481440),(1094,8486484158686758821927),(1097,1117005969499996217),(1129,355810211233259542),(1145,120410617782426),(1184,14765744338),(1189,129206576603281),(1200,15503851727),(1246,118760544854169),(1284,927841585306673206),(1373,101167352135833),(1425,128657893728352),(1453,3984933619667954950176)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2565697 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x106446980970e4d 0x382006c0e10006 0x44a00ac0030052 0x23200fc8150af6) (w 0x1aec393800d019a 0xd407f80e10016 0x7a006c0c501c2 0x1aac1e7842702da)) (q (w 0x22340c28154803f 0x1940338113045a 0x15ec2f588150496 0xf3c21388490a62) (w 0x960708489083e 0xca41a0894b0c81 0x9437586e90f1a 0x402d8489001a))) (q (q (w 0x1a9c00f869a801b 0x384000800d0d2e 0x39a000c0130912 0x1b9c20f80770ff6) (w 0x1ad437686eb0dee 0x7e28a8000801b 0x4001803b0219 0xd2c4a54025803e)) (q (w 0xa60588656804f 0x9c01480450035 0x7c01280e103e6 0x7e00080710002) (w 0x5b402a85150a11 0x1a9c34d81b30d56 0xc070801f0d2e 0x5c00180e30002)))) (q (q (q (w 0xc03580388003 0x574070401f80c6 0xc02483650d0a 0x2c8c03c4025800a) (w 0x38401280278d7e 0x101a00fc01f08aa 0xd944a080d705fa 0x7c21e8003001e)) (q (w 0x1fac1e684ae804b 0x13741f182cd0042 0xe421d88f30532 0xedc1b284b509d2) (w 0x10f400780e1000a 0x9403183990006 0x1bc000801f0006 0x1aec039400f8006))) (q (q (w 0x212400585eb0e52 0x1402481f3079e 0x4070845509e6 0x115400080e1004e) (w 0x45403a80148017 0x2054025806500ce 0x109c00d824b0bd6 0x3840f98849079e)) (q (w 0x400584f30037 0x2d6c02486e68017 0x1ba400283e9094e 0x7e07080010de6) (w 0x32c23983cf018d 0xc0f983e9094e 0x38437486ed09e6 0x1bac379801f0de2))))) (q (q (q (q (w 0x2e000800f0016 0x384353869700f9 0x435686a50006 0x22005c00b0d36) (w 0x7fc00180e101ea 0x43c041400981c2 0x6403d873b0096 0x17ac032857b0162)) (q (w 0x109c40a8067079e 0x26005800901c2 0x13dc19489611411 0x2c00486eb0dee) (w 0x3e4266400981c2 0x234c1a9872d1126 0x582007c41b0a5a 0xb400480e10016))) (q (q (w 0x1d6c04a80148033 0x19403380b100f6 0x20541e785eb0af6 0x2c00480e1084e) (w 0x1fc01f81468013 0x11c1a981eb0132 0x19fc06a813f007a 0x190419480570046)) (q (w 0x1ba400682d50f1a 0x1ad437686eb0dee 0x38400c84190012 0x2600580050006) (w 0x24006c13101c1 0x2600b80130016 0xbc00e400b8a2a 0x3c03840138012)))) (q (q (q (w 0x18d404c800901c2 0x2c0a284310406 0x141d883250086 0x3e00180130012) (w 0x3c000800b000d 0x141d8832501c2 0x2c400d40078012 0x1c4003800101c2)) (q (w 0x145400640078012 0x1e00b8009000e 0x26f405b846301bd 0x141d880ab1576) (w 0x1c28a8003015a 0x88c05c400b8012 0x2b428a800b087a 0x3840008009000e))) (w 0x4cc00840018006 0x1000a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h30 h31 h32 h55 h56 h59 h61 h62 h69 h95 h96 h107 h123 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2565697 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1232 u96 96) u120 120),(R Z2378 u126 126),Z3841⟩,⟨Z404,(R u34 (R u1 Z1666 1) 34),Z2682,(R (R Z3945 u14 14) u29 29)⟩,⟨Z735,(R u98 Z1942 98),(R u128 Z3108 128),(R Z4057 u29 29)⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z2161 98),Z3617,(R (R Z964 u67 67) u81 81)⟩⟩,⟨⟨(R u69 (R u65 Z221 65) 69),(R u82 Z1328 82),Z2472,Z3875⟩,⟨Z520,(R Z1770 u43 43),(R (R Z2750 u119 119) u125 125),Z3969⟩,⟨(R u32 Z783 32),(R Z2006 u111 111),Z3321,Z4105⟩,⟨(R u82 Z1008 82),Z2242,Z3686,(R u82 Z1008 82)⟩⟩,⟨⟨Z300,(R (R Z1389 u95 95) u123 123),(R (R Z2539 u81 81) u97 97),Z3901⟩,⟨Z594,(R u98 Z1829 98),Z2912,Z4002⟩,⟨Z816,(R u56 Z2031 56),Z3439,Z4135⟩,⟨Z1064,Z2278,Z3763,Z1064⟩⟩,⟨⟨(R u69 Z341 69),Z1436,Z2630,Z3923⟩,⟨(R u69 Z652 69),Z1886,Z2968,Z4032⟩,⟨(R u82 Z914 82),(R u107 Z2093 107),Z3539,Z4165⟩,⟨Z1161,(R (R Z2328 u111 111) u125 125),Z3805,Z1161⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1251,(R u63 Z2385 63),Z3854⟩,⟨(R u1 Z420 1),(R u34 (R Z1729 u2 2) 34),Z2700,(R Z3952 u14 14)⟩,⟨(R Z749 u31 31),(R u98 Z1949 98),(R u62 Z3194 62),(R Z4062 u29 29)⟩,⟨Z970,(R u107 Z2205 107),Z3632,Z970⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),Z1343,(R u128 Z2477 128),Z3880⟩,⟨(R u107 Z545 107),(R u107 Z1789 107),(R u56 Z2756 56),Z3974⟩,⟨(R u32 Z787 32),Z2011,Z3327,Z4109⟩,⟨(R u82 Z1012 82),(R u107 Z2252 107),Z3725,(R u82 Z1012 82)⟩⟩,⟨⟨Z310,Z1394,(R u34 (R u18 Z2560 18) 34),Z3908⟩,⟨Z606,(R u98 Z1839 98),(R (R Z2938 u59 59) u61 61),Z4013⟩,⟨(R Z828 u96 96),Z2044,Z3465,Z4141⟩,⟨(R u82 Z1109 82),(R Z2297 u61 61),Z3774,(R u82 Z1109 82)⟩⟩,⟨⟨Z362,(R Z1446 u96 96),(R Z2644 u123 123),Z3930⟩,⟨(R u69 Z659 69),(R u69 Z1893 69),Z2994,Z4040⟩,⟨Z924,Z2117,Z3553,Z924⟩,⟨(R (R Z1181 u95 95) u119 119),(R u62 Z2332 62),Z3823,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1265,(R u63 Z2398 63),Z3861⟩,⟨(R u1 Z426 1),(R u98 Z1739 98),(R (R Z2724 u55 55) u61 61),(R Z3956 u14 14)⟩,⟨Z755,(R Z1979 u55 55),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4085⟩,⟨(R u18 Z983 18),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3642,(R u18 Z983 18)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R (R Z1363 u31 31) u59 59),(R Z2483 u111 111),Z3884⟩,⟨Z565,(R u34 Z1801 34),(R (R Z2805 u120 120) u126 126),Z3979⟩,⟨(R u32 Z797 32),(R u56 Z2017 56),Z3337,Z4125⟩,⟨(R (R (R Z1048 u5 5) u22 22) u29 29),(R u107 Z2256 107),Z3738,(R (R (R Z1048 u5 5) u22 22) u29 29)⟩⟩,⟨⟨(R Z323 u5 5),Z1403,(R u98 (R u82 Z2586 82) 98),Z3912⟩,⟨Z617,Z1855,Z2958,Z4022⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2058 u120 120),Z3495,Z4148⟩,⟨Z1129,Z2307,Z3789,Z1129⟩⟩,⟨⟨Z385,(R (R (R Z1496 u94 94) u95 95) u125 125),(R u56 Z2652 56),Z3934⟩,⟨Z715,Z1905,(R Z3017 u126 126),Z4044⟩,⟨Z937,(R u34 Z2131 34),Z3574,Z937⟩,⟨(R u32 Z1190 32),Z2356,Z3829,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1286 u73 73) u81 81),(R Z2456 u64 64),Z3866⟩,⟨Z512,Z1746,Z2736,Z3963⟩,⟨(R (R Z774 u95 95) u111 111),Z1985,Z3317,Z4093⟩,⟨(R u82 Z998 82),Z2236,Z3661,(R u82 Z998 82)⟩⟩,⟨⟨(R u69 Z276 69),Z1370,Z2512,(R Z3896 u14 14)⟩,⟨Z585,(R u34 Z1813 34),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3989⟩,⟨Z808,(R u56 Z2025 56),Z3385,Z4130⟩,⟨(R u69 Z1057 69),Z2262,Z3758,(R u69 Z1057 69)⟩⟩,⟨⟨Z334,(R u32 Z1413 32),(R (R Z2616 u55 55) u59 59),(R Z3918 u14 14)⟩,⟨(R (R (R Z643 u5 5) u14 14) u29 29),(R Z1877 u5 5),(R Z2962 u123 123),Z4027⟩,⟨(R u82 Z907 82),Z2070,Z3517,Z4155⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2324 u111 111),Z3799,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z400,(R u32 (R u30 Z1618 30) 32),(R u56 Z2664 56),(R Z3940 u14 14)⟩,⟨(R Z721 u94 94),(R u34 Z1923 34),(R (R Z3092 u59 59) u64 64),(R Z4051 u29 29)⟩,⟨Z948,(R u98 Z2152 98),Z3613,Z948⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2364,Z3833,(R u56 (R u32 Z1202 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z1233 u96 96) u120 120),(R Z2379 u126 126),Z3847⟩,⟨Z405,(R u34 (R u1 Z1668 1) 34),Z2693,(R Z3947 u14 14)⟩,⟨(R Z745 u31 31),(R u98 Z1943 98),(R u128 Z3109 128),(R Z4058 u29 29)⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z2163 98),Z3618,(R (R Z966 u67 67) u81 81)⟩⟩,⟨⟨(R u69 (R u65 Z225 65) 69),(R u82 Z1329 82),(R u128 Z2473 128),Z3876⟩,⟨Z524,(R u107 Z1777 107),(R (R Z2752 u119 119) u125 125),Z3971⟩,⟨Z784,(R (R Z2008 u111 111) u119 119),Z3323,Z4106⟩,⟨(R u82 Z1009 82),(R Z2245 u43 43),Z3688,(R u82 Z1009 82)⟩⟩,⟨⟨Z307,(R (R Z1390 u95 95) u123 123),Z2541,(R Z3902 u29 29)⟩,⟨Z597,(R u98 Z1836 98),(R (R Z2933 u59 59) u61 61),Z4005⟩,⟨Z818,Z2039,Z3445,Z4136⟩,⟨(R u69 Z1065 69),Z2281,Z3764,(R u69 Z1065 69)⟩⟩,⟨⟨(R u69 Z342 69),Z1440,Z2636,(R Z3924 u29 29)⟩,⟨(R u69 Z653 69),(R u69 Z1887 69),(R u62 Z2971 62),(R Z4034 u29 29)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2096,Z3540,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2329,Z3806,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1256 u26 26) u29 29),(R u63 Z2390 63),Z3858⟩,⟨(R u1 Z421 1),(R u98 Z1735 98),Z2710,(R Z3953 u14 14)⟩,⟨(R Z750 u31 31),Z1958,(R u62 (R u30 Z3195 30) 62),(R Z4063 u29 29)⟩,⟨(R u18 Z972 18),(R u107 Z2211 107),Z3633,(R u18 Z972 18)⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),Z1344,(R u128 Z2478 128),Z3881⟩,⟨(R u107 Z548 107),(R (R Z1795 u67 67) u97 97),(R u62 (R u56 Z2767 56) 62),Z3975⟩,⟨(R u32 Z794 32),Z2013,Z3328,Z4111⟩,⟨Z1021,(R u107 Z2253 107),Z3726,Z1021⟩⟩,⟨⟨Z317,(R u32 Z1399 32),(R u34 (R u18 Z2561 18) 34),Z3909⟩,⟨Z613,(R u98 Z1841 98),Z2946,Z4017⟩,⟨(R Z829 u96 96),Z2046,Z3467,Z4142⟩,⟨(R u82 Z1115 82),(R Z2299 u61 61),Z3784,(R u82 Z1115 82)⟩⟩,⟨⟨Z378,Z1490,(R (R Z2645 u119 119) u123 123),Z3931⟩,⟨Z660,(R u69 Z1894 69),Z2995,Z4041⟩,⟨Z926,(R u34 Z2119 34),Z3559,Z926⟩,⟨Z1182,(R u62 Z2335 62),Z3826,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1268,(R u63 Z2402 63),Z3862⟩,⟨Z497,(R u98 Z1740 98),(R (R Z2726 u55 55) u61 61),(R Z3958 u14 14)⟩,⟨(R Z771 u95 95),(R Z1982 u55 55),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4087⟩,⟨(R u18 Z984 18),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3644,(R u18 Z984 18)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R (R Z1364 u31 31) u59 59),Z2488,Z3885⟩,⟨Z572,(R u34 Z1802 34),(R u56 Z2872 56),Z3981⟩,⟨Z804,(R u56 Z2019 56),Z3339,Z4126⟩,⟨Z1051,(R u107 Z2257 107),Z3739,Z1051⟩⟩,⟨⟨(R u69 Z328 69),Z1404,(R u98 (R u82 Z2587 82) 98),Z3913⟩,⟨Z618,Z1866,(R (R Z2959 u123 123) u125 125),Z4024⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2060 u120 120),Z3496,Z4149⟩,⟨Z1130,Z2309,Z3791,Z1130⟩⟩,⟨⟨Z386,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u56 Z2653 56),Z3935⟩,⟨(R Z718 u94 94),(R u34 Z1910 34),Z3071,Z4045⟩,⟨Z938,(R u98 Z2145 98),Z3575,Z938⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2357,Z3830,(R u56 (R u32 Z1191 32) 56)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R u82 Z1316 82),(R Z2458 u64 64),Z3868⟩,⟨Z513,Z1752,Z2745,Z3964⟩,⟨(R (R Z775 u95 95) u111 111),Z1991,Z3318,Z4097⟩,⟨(R u82 Z999 82),Z2239,Z3663,(R u82 Z999 82)⟩⟩,⟨⟨(R u69 Z277 69),Z1375,Z2525,Z3897⟩,⟨Z588,(R u98 Z1826 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3993⟩,⟨Z810,(R u56 Z2027 56),Z3397,Z4131⟩,⟨Z1058,Z2267,Z3759,Z1058⟩⟩,⟨⟨Z335,Z1414,(R (R Z2619 u55 55) u59 59),Z3919⟩,⟨(R u69 Z646 69),Z1880,(R (R Z2964 u123 123) u125 125),Z4028⟩,⟨(R u82 Z909 82),Z2083,Z3524,Z4156⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2325 u111 111) u125 125),Z3800,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z401,(R u32 (R u30 Z1620 30) 32),(R u56 Z2665 56),(R Z3941 u14 14)⟩,⟨(R Z722 u94 94),(R u98 Z1932 98),(R (R Z3093 u59 59) u64 64),(R Z4053 u29 29)⟩,⟨Z950,(R u98 Z2154 98),Z3614,Z950⟩,⟨Z1211,Z2368,Z3835,Z1211⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R (R Z1234 u96 96) u120 120),(R Z2380 u126 126),Z3848⟩,⟨(R u1 Z411 1),(R u34 (R u1 Z1669 1) 34),(R Z2696 u120 120),(R Z3949 u14 14)⟩,⟨(R Z747 u31 31),(R u98 Z1944 98),(R u128 Z3114 128),(R Z4059 u29 29)⟩,⟨(R (R Z967 u67 67) u81 81),(R u107 Z2198 107),Z3619,(R (R Z967 u67 67) u81 81)⟩⟩,⟨⟨(R u69 (R u65 Z226 65) 69),(R u82 Z1334 82),(R u128 Z2475 128),Z3877⟩,⟨Z529,Z1778,Z2753,Z3972⟩,⟨(R u32 Z785 32),(R (R Z2009 u111 111) u119 119),Z3324,Z4107⟩,⟨(R u82 Z1010 82),(R Z2247 u43 43),Z3697,(R u82 Z1010 82)⟩⟩,⟨⟨Z308,(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3904⟩,⟨Z599,(R u98 Z1837 98),(R (R Z2934 u59 59) u61 61),Z4007⟩,⟨Z821,Z2041,Z3460,Z4138⟩,⟨(R u69 Z1069 69),Z2285,Z3765,(R u69 Z1069 69)⟩⟩,⟨⟨Z346,(R Z1441 u96 96),(R (R Z2641 u119 119) u123 123),Z3926⟩,⟨Z654,(R u69 Z1888 69),(R u62 Z2977 62),Z4036⟩,⟨Z917,(R u107 Z2102 107),Z3542,Z917⟩,⟨(R (R Z1179 u95 95) u119 119),Z2330,Z3808,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1260 u26 26) u29 29),(R u63 Z2392 63),Z3859⟩,⟨(R u1 Z423 1),(R u98 Z1736 98),(R (R Z2721 u55 55) u61 61),(R Z3954 u14 14)⟩,⟨Z751,Z1965,(R u62 (R u30 Z3196 30) 62),Z4079⟩,⟨(R u18 Z981 18),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3639,(R u18 Z981 18)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),Z1349,(R u128 Z2480 128),Z3882⟩,⟨(R u107 Z557 107),Z1799,Z2789,Z3976⟩,⟨Z795,(R u56 Z2014 56),Z3333,Z4112⟩,⟨Z1023,(R u107 Z2254 107),Z3733,Z1023⟩⟩,⟨⟨Z318,(R u32 Z1400 32),(R u98 (R u82 Z2577 82) 98),Z3910⟩,⟨Z614,Z1852,Z2947,(R Z4018 u29 29)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2052,Z3488,Z4144⟩,⟨(R u82 Z1121 82),(R Z2300 u61 61),Z3786,(R u82 Z1121 82)⟩⟩,⟨⟨Z379,(R (R Z1494 u94 94) u95 95),(R (R Z2646 u119 119) u123 123),Z3932⟩,⟨(R u69 Z664 69),(R u69 Z1898 69),Z3001,Z4042⟩,⟨Z935,(R u34 Z2122 34),Z3560,Z935⟩,⟨(R u32 Z1187 32),(R u62 Z2341 62),Z3827,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1274,Z2435,Z3863⟩,⟨Z498,(R u98 Z1742 98),Z2732,(R Z3959 u14 14)⟩,⟨(R Z772 u111 111),(R Z1983 u55 55),(R u128 (R u127 Z3296 127) 128),Z4088⟩,⟨(R u18 Z985 18),Z2223,Z3649,(R u18 Z985 18)⟩⟩,⟨⟨(R u69 Z244 69),(R (R Z1366 u31 31) u59 59),Z2499,Z3886⟩,⟨Z575,(R u34 Z1810 34),(R u56 Z2875 56),Z3983⟩,⟨Z805,Z2020,Z3341,Z4127⟩,⟨(R u69 Z1052 69),(R u107 Z2258 107),Z3741,(R u69 Z1052 69)⟩⟩,⟨⟨(R u69 Z329 69),(R u32 Z1411 32),Z2594,Z3915⟩,⟨Z631,(R Z1874 u5 5),(R (R Z2960 u123 123) u125 125),Z4025⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u22 22) u26 26),(R Z2063 u120 120),Z3498,Z4150⟩,⟨Z1135,Z2311,Z3792,Z1135⟩⟩,⟨⟨Z392,(R (R Z1499 u95 95) u125 125),(R u56 Z2654 56),Z3937⟩,⟨Z719,(R u34 Z1916 34),Z3085,Z4047⟩,⟨Z940,(R u98 Z2148 98),Z3577,Z940⟩,⟨(R u56 Z1192 56),Z2359,Z3831,(R u56 Z1192 56)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u82 Z1322 82),(R Z2459 u64 64),Z3873⟩,⟨Z517,Z1765,(R (R Z2747 u119 119) u125 125),(R Z3965 u29 29)⟩,⟨(R (R Z776 u95 95) u111 111),Z1997,Z3319,Z4099⟩,⟨(R u82 Z1000 82),Z2240,Z3680,(R u82 Z1000 82)⟩⟩,⟨⟨(R u69 Z282 69),Z1381,(R (R Z2537 u81 81) u97 97),Z3898⟩,⟨Z590,(R u98 Z1827 98),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3997⟩,⟨Z812,(R u56 Z2028 56),Z3399,Z4133⟩,⟨(R u69 Z1059 69),Z2276,Z3761,(R u69 Z1059 69)⟩⟩,⟨⟨Z336,Z1428,(R (R Z2620 u55 55) u59 59),Z3920⟩,⟨Z647,Z1881,Z2965,Z4029⟩,⟨(R u82 Z910 82),(R Z2086 u43 43),Z3525,Z4159⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2326 u111 111) u125 125),Z3801,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z402,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2671,(R Z3943 u14 14)⟩,⟨(R Z723 u94 94),(R u98 Z1936 98),(R (R Z3094 u59 59) u64 64),(R Z4055 u29 29)⟩,⟨Z952,(R u98 Z2157 98),Z3615,Z952⟩,⟨Z1214,Z2370,Z3837,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z1235,(R Z2381 u126 126),Z3849⟩,⟨(R u1 Z417 1),(R u34 Z1720 34),(R Z2699 u120 120),(R Z3951 u14 14)⟩,⟨(R Z748 u31 31),(R u98 Z1948 98),(R Z3121 u123 123),(R Z4060 u29 29)⟩,⟨(R (R Z969 u67 67) u81 81),(R u107 Z2200 107),Z3620,(R (R Z969 u67 67) u81 81)⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),Z1341,Z2476,Z3879⟩,⟨Z544,(R u107 Z1780 107),(R u62 (R u56 Z2755 56) 62),Z3973⟩,⟨Z786,(R (R Z2010 u111 111) u119 119),Z3325,Z4108⟩,⟨(R u82 Z1011 82),(R u107 Z2250 107),Z3706,(R u82 Z1011 82)⟩⟩,⟨⟨Z309,(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3906⟩,⟨Z601,(R u98 Z1838 98),(R (R Z2935 u59 59) u61 61),Z4011⟩,⟨(R Z826 u96 96),Z2042,Z3464,Z4139⟩,⟨(R u82 Z1103 82),Z2294,Z3773,(R u82 Z1103 82)⟩⟩,⟨⟨Z353,(R Z1442 u96 96),(R (R Z2642 u119 119) u123 123),Z3928⟩,⟨(R u69 Z658 69),Z1892,(R Z2989 u26 26),Z4038⟩,⟨Z922,(R (R Z2115 u73 73) u97 97),Z3543,Z922⟩,⟨(R (R Z1180 u95 95) u119 119),Z2331,Z3809,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1262,(R u63 Z2396 63),Z3860⟩,⟨(R u1 Z424 1),(R u98 Z1737 98),(R (R Z2722 u55 55) u61 61),(R Z3955 u14 14)⟩,⟨Z752,Z1971,(R u62 (R u30 Z3197 30) 62),Z4083⟩,⟨(R u18 Z982 18),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3641,(R u18 Z982 18)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),Z1355,(R u128 Z2481 128),Z3883⟩,⟨(R (R Z559 u67 67) u73 73),(R u34 Z1800 34),(R (R Z2800 u120 120) u126 126),Z3978⟩,⟨(R u32 Z796 32),Z2016,Z3335,Z4124⟩,⟨(R (R (R Z1044 u5 5) u22 22) u29 29),(R u107 Z2255 107),Z3735,(R (R (R Z1044 u5 5) u22 22) u29 29)⟩⟩,⟨⟨Z320,(R u32 Z1401 32),(R u98 (R u82 Z2583 82) 98),Z3911⟩,⟨Z616,Z1854,Z2948,Z4020⟩,⟨(R u18 (R u1 Z836 1) 18),Z2055,Z3493,Z4147⟩,⟨(R Z1126 u94 94),(R Z2302 u61 61),Z3787,(R Z1126 u94 94)⟩⟩,⟨⟨Z380,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2647,Z3933⟩,⟨(R Z667 u73 73),(R Z1899 u97 97),(R Z3016 u126 126),Z4043⟩,⟨Z936,(R u34 Z2128 34),Z3572,Z936⟩,⟨(R u56 Z1189 56),(R u62 Z2343 62),Z3828,(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨Z184,(R (R Z1282 u73 73) u81 81),Z2446,Z3864⟩,⟨(R (R Z509 u66 66) u73 73),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2733,Z3961⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1984 u55 55),(R u128 (R (R (R Z3316 u96 96) u120 120) u126 126) 128),Z4091⟩,⟨(R u82 Z997 82),Z2235,Z3651,(R u82 Z997 82)⟩⟩,⟨⟨(R u69 Z275 69),(R (R Z1367 u31 31) u59 59),Z2511,Z3895⟩,⟨Z584,(R u34 Z1811 34),(R u56 Z2878 56),(R Z3985 u29 29)⟩,⟨Z807,(R u56 Z2021 56),Z3384,Z4128⟩,⟨Z1053,(R u107 Z2259 107),Z3756,Z1053⟩⟩,⟨⟨(R u69 Z330 69),(R u32 Z1412 32),(R (R Z2615 u55 55) u59 59),Z3916⟩,⟨(R (R (R Z639 u5 5) u14 14) u29 29),(R Z1875 u5 5),(R (R Z2961 u123 123) u125 125),Z4026⟩,⟨(R u82 Z906 82),Z2064,Z3506,Z4153⟩,⟨Z1141,(R (R Z2323 u111 111) u125 125),Z3794,Z1141⟩⟩,⟨⟨Z399,(R u32 (R u30 Z1617 30) 32),Z2656,Z3938⟩,⟨(R Z720 u94 94),(R u34 Z1922 34),Z3091,Z4048⟩,⟨Z941,(R u98 Z2151 98),Z3579,Z941⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2362,Z3832,(R u56 (R u32 Z1200 32) 56)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u82 Z1323 82),(R Z2460 u64 64),Z3874⟩,⟨Z518,(R Z1768 u43 43),(R (R Z2748 u119 119) u125 125),Z3967⟩,⟨Z777,(R (R Z2005 u111 111) u119 119),Z3320,Z4104⟩,⟨(R u82 Z1007 82),Z2241,Z3684,(R u82 Z1007 82)⟩⟩,⟨⟨Z288,(R Z1388 u95 95),(R (R Z2538 u81 81) u97 97),Z3900⟩,⟨Z593,(R u98 Z1828 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3999⟩,⟨Z814,(R u56 Z2030 56),Z3437,Z4134⟩,⟨(R u69 Z1063 69),Z2277,Z3762,(R u69 Z1063 69)⟩⟩,⟨⟨(R u69 Z340 69),Z1430,Z2623,Z3922⟩,⟨Z648,(R u69 Z1882 69),(R u62 Z2966 62),Z4031⟩,⟨(R u82 Z912 82),(R u107 Z2091 107),Z3536,Z4160⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2327 u125 125),Z3803,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z403,(R u34 (R u1 Z1663 1) 34),Z2681,(R Z3944 u14 14)⟩,⟨Z724,(R u98 Z1937 98),(R (R Z3096 u59 59) u64 64),(R Z4056 u29 29)⟩,⟨Z961,(R u98 Z2160 98),Z3616,Z961⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z2376 u126 126),Z3839,(R (R Z1230 u96 96) u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
