import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2577354 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16241361010) (lf 90119) (lf 90119)) (lf 90068884532266470469812234) (lf 62127843434513) (lf 8255332443)) (node (lf 96216999387275) (lf 7852236853) (lf 1777753) (lf 3350935)) (node (lf 819738705199775878) (lf 68723839311931) (lf 1044962122311188646) (lf 136349643374616)) (node (lf 1745010702) (lf 14564270279) (lf 132507057660081) (lf 131953878499386))) (node (node (lf 9597689991) (lf 61026184060943) (lf 1080978823360118928) (lf 1007727)) (node (lf 114909770817677) (lf 101167352135846) (lf 51133398212635) (lf 3178841)) (node (lf 119309428007049) (lf 576496490458251296) (lf 16175145161) (lf 10469998620)) (node (lf 106113677893785) (lf 129206509461643) (lf 134706483585203) (lf 13826023502))) (node (node (lf 1138699) (lf 35737416622097) (lf 7852433491) (lf 3187075)) (node (lf 3422773267) (lf 136902151184567) (lf 14832795804) (lf 83572547584016)) (node (lf 85232590957988797898440714) (lf 1728707) (lf 138004481532075) (lf 11677491246)) (node (lf 56628003266567) (lf 14832771277) (lf 136905641320661) (lf 126457662455886))) (node (node (lf 86321394720907) (lf 1466419) (lf 14967054547) (lf 3260709)) (node (lf 116558434312338) (lf 549471593488007194) (lf 133056612294850) (lf 136349106503696)) (node (lf 103914654638221) (lf 127007486189767) (lf 7584211051) (lf 12214550582)) (node (lf 1368201) (lf 114912858300615) (lf 4722911483303528431672) (lf 16241279077)))) (node (node (node (lf 1204359) (lf 129205167022219) (lf 5436416017) (lf 8255135803)) (node (lf 113811198713999) (lf 65424767508519) (lf 5973286937) (lf 3260741)) (node (lf 3246879176145877778452) (lf 68723839311925) (lf 66528037642343) (lf 100066027552796)) (node (lf 270365) (lf 15638077641) (lf 132506990543024) (lf 12885450816))) (node (node (lf 11208417415) (lf 495422350444249102) (lf 63228026200147) (lf 2048222)) (node (lf 6493974569610265067656) (lf 100617260679318) (lf 549489187821797402) (lf 3318163)) (node (lf 7969822186296669536392) (lf 869298094524989600) (lf 59930565173291) (lf 12885426211)) (node (lf 105563922071704) (lf 1053955576127045770) (lf 133605898215603) (lf 15436636262))) (node (node (lf 5033385995) (lf 62126769446929) (lf 6241820693) (lf 3293443)) (node (lf 12013707411) (lf 12953526425) (lf 70374918914128) (lf 100065222246416)) (node (lf 102265051635858) (lf 1646787) (lf 1126029664986939562) (lf 11677769774)) (node (lf 11745419399) (lf 14832738445) (lf 8121147495) (lf 136353267253326))) (node (node (lf 112159850864778) (lf 92487031301390908245950482) (lf 14967054487) (lf 3309863)) (node (lf 1677910023) (lf 102816351084699) (lf 958565) (lf 95667712540696)) (node (lf 6936696433977169445004) (lf 13893165191) (lf 7449960551) (lf 131953610063926)) (node (lf 1908913) (lf 122609439662223) (lf 136905641107641) (lf 131956831289446)))) (node (node (node (lf 1597587) (lf 128655344099466) (lf 114912858316945) (lf 138004951548090)) (node (lf 927820697673220230) (lf 65424633159703) (lf 14564368537) (lf 3342663)) (node (lf 119307280507029) (lf 106115557187741) (lf 136905372803303) (lf 113260167282716)) (node (lf 4362346513) (lf 50033081294923) (lf 4501537042520553046098) (lf 12885729344))) (node (node (lf 1122313) (lf 96218744414351) (lf 16309199059) (lf 8658067521)) (node (lf 7674638256168252850312) (lf 66524816023607) (lf 8389369947) (lf 3309929)) (node (lf 3959660571) (lf 106115221553312) (lf 4501501009324950503466) (lf 15704342563)) (node (lf 352291) (lf 6241787981) (lf 1099011914909499570) (lf 16241279043))) (node (node (lf 13624254603) (lf 16174686383) (lf 14295916693) (lf 3162391)) (node (lf 14161207443) (lf 1116998273120780440) (lf 1859683) (lf 13087408144)) (node (lf 3394471143134332141588) (lf 1745097) (lf 68726792478797) (lf 133052584837166)) (node (lf 15503515783) (lf 44535523139655) (lf 7986798647) (lf 15704342618))) (node (node (lf 3154255887) (lf 133602945163411) (lf 14161600663) (lf 3326251)) (node (lf 10256632912558071889926) (lf 1126003273486450858) (lf 4058752127208773959718) (lf 13087473688)) (node (lf 8117414155484147122316) (lf 1646665) (lf 7449927727) (lf 105565599039546)) (node (lf 1044936280432230536) (lf 999913480378695822) (lf 1121530463204868280) (lf 131957099724906)))) (node (node (node (lf 1543626759) (lf 7315365933) (lf 132505178579089) (lf 4722929499900524331068)) (node (lf 1187857) (lf 531454995955236886) (lf 136903762026649) (lf 3162451)) (node (lf 119307280507017) (lf 1581121) (lf 16712016103) (lf 128653330300956)) (node (lf 2214797329) (lf 99740291233316286277107722) (lf 138005152948435) (lf 133053792796736))) (node (node (lf 13490004103) (lf 96768768655502) (lf 1089987672217763986) (lf 1056881)) (node (lf 1812111379) (lf 66524816023577) (lf 8389369933) (lf 3309941)) (node (lf 6107127827) (lf 680003) (lf 138004616011947) (lf 1015843)) (node (lf 434211) (lf 14027432139) (lf 68727329415221) (lf 1015875))) (node (node (lf 11476885643) (lf 12953460881) (lf 16443482325) (lf 3244315)) (node (lf 7748434236364146507923) (lf 67623924883483) (lf 106994141370980030466244642) (lf 126453501706256)) (node (lf 121506840682651) (lf 56630151028807) (lf 132507057873101) (lf 105565330604086)) (node (lf 127005875298439) (lf 495439944778072134) (lf 66528440164409) (lf 1015898))) (node (node (lf 5301723147) (lf 133053390676114) (lf 122060287918230) (lf 3309875)) (node (lf 10268893319) (lf 1548349) (lf 128108608413863) (lf 126454038577176)) (node (lf 17593931055118) (lf 5973352521) (lf 62129856946225) (lf 12482986042)) (node (lf 58827831894059) (lf 5436465225) (lf 8389615723) (lf 133057014022256))))) (node (node (node (node (node (lf 155655) (lf 16644014200) (lf 155655) (lf 155655)) (lf 102816082649227) (lf 7583965261) (lf 8255332411)) (node (lf 113809185431691) (lf 1499191) (lf 8120901717) (lf 3178821)) (node (lf 1253401) (lf 68723570860085) (lf 127558852591782) (lf 10201563160)) (node (lf 1318945) (lf 15638012103) (lf 132506789224625) (lf 133053390143546))) (node (node (lf 10134610055) (lf 216198623455920142) (lf 1080978823360086160) (lf 974959)) (node (lf 114910844559501) (lf 101167352135830) (lf 549489738181656650) (lf 3211609)) (node (lf 6789122479188201341064) (lf 576496490189815840) (lf 16712016073) (lf 11677319203)) (node (lf 106113677893777) (lf 1053955576194228418) (lf 138005018599635) (lf 737347))) (node (node (lf 2885804043) (lf 62126769446959) (lf 6241853525) (lf 3195139)) (node (lf 5570256915) (lf 12416639129) (lf 14832730268) (lf 85771570872336)) (node (lf 102814874558611) (lf 1859779) (lf 1126029664987136202) (lf 13087653934)) (node (lf 10846928735012479320070) (lf 15906513101) (lf 16443654356) (lf 128656685744206))) (node (node (lf 112709673787531) (lf 32439284441139) (lf 14564352199) (lf 3309861)) (node (lf 116558702747794) (lf 103916399648939) (lf 827491) (lf 9664692240)) (node (lf 121508719763613) (lf 15503794375) (lf 7584211047) (lf 12214640694)) (node (lf 1908903) (lf 114912858300559) (lf 4722911483302723125304) (lf 16643981413)))) (node (node (node (lf 1597575) (lf 102266259726474) (lf 7583965201) (lf 16846315755)) (node (lf 113811198697611) (lf 65424767508503) (lf 8120901657) (lf 3293509)) (node (lf 3246879176145877778440) (lf 68723839311917) (lf 62129454243913) (lf 102265050841116)) (node (lf 2214797329) (lf 15638143177) (lf 132506722107568) (lf 13087801408))) (node (node (lf 13355901063) (lf 495421800352890894) (lf 63228026183699) (lf 8658067577)) (node (lf 7674566190327676371080) (lf 1515577) (lf 1810525) (lf 3162467)) (node (lf 7969822190145161576584) (lf 106115490054320) (lf 58830516477995) (lf 13825064995)) (node (lf 105563922071696) (lf 1679437) (lf 1126034063570518226) (lf 15705071722))) (node (node (lf 9597722763) (lf 11216124826914795126800) (lf 14564368595) (lf 3326211)) (node (lf 14161191059) (lf 16711688377) (lf 70374918914080) (lf 102264245534736)) (node (lf 102265051635850) (lf 1679555) (lf 1126029114627145898) (lf 126455514972206)) (node (lf 15503581351) (lf 15906480269) (lf 8121147447) (lf 13825441870))) (node (node (lf 112160656171146) (lf 92487031319405306755432466) (lf 14564253847) (lf 3326247)) (node (lf 3691192343) (lf 138001260109995) (lf 1892455) (lf 100065759117336)) (node (lf 8117288054694580748428) (lf 127007486173319) (lf 7449960527) (lf 133053121708086)) (node (lf 1515657) (lf 999913480378728646) (lf 136905574121688) (lf 133056342933606)))) (node (node (node (lf 106662426919046) (lf 1053944579064422538) (lf 132505178595529) (lf 4722929499901061333084)) (node (lf 927837190414786698) (lf 531455546046693414) (lf 16711885001) (lf 3293515)) (node (lf 101715631349911) (lf 12886450362) (lf 132506789404873) (lf 10469720092)) (node (lf 270353) (lf 58829979639883) (lf 4501537042520553046066) (lf 126456722931776))) (node (node (lf 1188989885118226438) (lf 792729753094504590) (lf 14295916691) (lf 8658034801)) (node (lf 7674638256168252833928) (lf 66524279136281) (lf 6241869853) (lf 3244397)) (node (lf 6107144219) (lf 869298094524989600) (lf 4501501008774590709802) (lf 16107044899)) (node (lf 417827) (lf 7315529805) (lf 1126033512673722546) (lf 16241942642))) (node (node (lf 10403045515) (lf 106114751783057) (lf 14832836821) (lf 3211543)) (node (lf 12013756563) (lf 1531963) (lf 63229100089443) (lf 113259361976336)) (node (lf 3394471143134332141580) (lf 1745101) (lf 68727060930637) (lf 136351119769646)) (node (lf 100617059360903) (lf 61028331806795) (lf 2039929) (lf 16107044954))) (node (node (lf 5301739535) (lf 133603213598867) (lf 14966907031) (lf 3211569)) (node (lf 100615582834835) (lf 1126003273486450842) (lf 4353927054535982366758) (lf 113259898847256)) (node (lf 8117414157133615890572) (lf 5436416071) (lf 7449731119) (lf 12482797626)) (node (lf 1400875) (lf 999912930287337614) (lf 136904768684216) (lf 133056611369066)))) (node (node (node (lf 2617434119) (lf 1433647) (lf 132505178546321) (lf 1056887)) (node (lf 88520417992841) (lf 101717107957911) (lf 136903761928345) (lf 3277139)) (node (lf 119309428007063) (lf 35738222010417) (lf 15638257865) (lf 131951865233436)) (node (lf 4362346521) (lf 129206509478091) (lf 138005152948403) (lf 136352327729216))) (node (node (lf 10268844169) (lf 96218677297294) (lf 1744981) (lf 8657969217)) (node (lf 1812127763) (lf 11511308765289750364184) (lf 8389369885) (lf 3252619)) (node (lf 3959644171) (lf 811075) (lf 138004481728715) (lf 100067235512366)) (node (lf 1315106070263595042) (lf 14832738507) (lf 68727597867093) (lf 1597564))) (node (node (lf 13624369291) (lf 16174817457) (lf 14832803989) (lf 3178789)) (node (lf 46730922074131) (lf 549472143847866410) (lf 133606435250403) (lf 128652524994576)) (node (lf 103914386186389) (lf 56630151012359) (lf 16108069098) (lf 12214362166)) (node (lf 1035927981531652230) (lf 495439944778072078) (lf 66528305946681) (lf 15435874405))) (node (node (lf 3154239495) (lf 3825639475) (lf 118761350283414) (lf 3211577)) (node (lf 12282175639) (lf 35738222026805) (lf 127558852821190) (lf 128653061865496)) (node (lf 2147696662) (lf 5436416009) (lf 62129856716849) (lf 12483076154)) (node (lf 58827026554891) (lf 62127843434569) (lf 8389615707) (lf 136355548954736))))) (node (node (node (node (lf 9518817198302440800262) (lf 129205167055019) (lf 5436448785) (lf 8255266907)) (node (lf 96216999387271) (lf 31339772796951) (lf 5973385241) (lf 3195205)) (node (lf 48932092846103) (lf 68723570860077) (lf 127008761233574) (lf 10469269532)) (node (lf 2214830105) (lf 13490512009) (lf 132506990739664) (lf 136351925076026))) (node (node (lf 11208351879) (lf 495422350444281894) (lf 1080978823225868432) (lf 70376932425838)) (node (lf 114910844559497) (lf 828762948696850582) (lf 549489738181656602) (lf 3277145)) (node (lf 7969714099905612644488) (lf 106115557171377) (lf 1925227) (lf 12214255651)) (node (lf 106113677861009) (lf 927853687049044106) (lf 138005018599603) (lf 1597530))) (node (node (lf 5033287691) (lf 62125695688721) (lf 7852466261) (lf 3227907)) (node (lf 10134659219) (lf 16711622839) (lf 1827023) (lf 9663963152)) (node (lf 102814874558603) (lf 630857) (lf 1126029664987136170) (lf 113261375242286)) (node (lf 10847144912192639614982) (lf 14027432077) (lf 16645005524) (lf 131955220676686))) (node (node (lf 112710479093899) (lf 63225878470707) (lf 14564352151) (lf 3326245)) (node (lf 1237015) (lf 138001394393267) (lf 860261) (lf 85772107743256)) (node (lf 103914386137229) (lf 13490512007) (lf 7584211023) (lf 126456051843126)) (node (lf 1515697) (lf 114912858267791) (lf 136905641238745) (lf 1015909)))) (node (node (node (lf 1204363) (lf 128655344124075) (lf 101553901283135817486237712) (lf 16846315707)) (node (lf 113811198697607) (lf 65424633258023) (lf 12691900403601361141784) (lf 3342661)) (node (lf 84122774184073) (lf 68723839311901) (lf 66527500755017) (lf 105563585773596)) (node (lf 4362346521) (lf 8560262142083443769480) (lf 1085497268139327664) (lf 113262583201856))) (node (node (lf 13356032135) (lf 97318524510375) (lf 12470404363979179180050) (lf 8658067569)) (node (lf 7674638247921714299016) (lf 35737953558581) (lf 6241869909) (lf 3309923)) (node (lf 7969822190145161560200) (lf 106115490054304) (lf 4501501009324950700106) (lf 737315)) (node (lf 105563922038928) (lf 5436448843) (lf 1126034063570518194) (lf 16107044931))) (node (node (lf 10403029131) (lf 12953460911) (lf 14832804051) (lf 3350935)) (node (lf 10403111059) (lf 136902151184537) (lf 70374918848544) (lf 105562780467216)) (node (lf 102264984453258) (lf 1745091) (lf 1941613) (lf 128654538260526)) (node (lf 12282290311) (lf 8707854109071898132620) (lf 7986896999) (lf 827482))) (node (node (lf 1171471) (lf 102816619585683) (lf 14967005383) (lf 3162411)) (node (lf 3691175955) (lf 138001260044443) (lf 4353927054535982596166) (lf 102264782405656)) (node (lf 8117414157133615939732) (lf 15503777927) (lf 7449960495) (lf 136351656640566)) (node (lf 1908921) (lf 936862535504150670) (lf 136905574121656) (lf 136354877866086)))) (node (node (node (lf 1105927) (lf 3288703019) (lf 114912858284177) (lf 4722929499901061333052)) (node (lf 927837190414786694) (lf 531455546046693398) (lf 14564270233) (lf 3342667)) (node (lf 119307817394327) (lf 12685099164) (lf 16175145191) (lf 10469810204)) (node (lf 532513) (lf 50033081278475) (lf 4501537042520552914994) (lf 128655746220096))) (node (node (lf 84122371432583) (lf 96768768688294) (lf 133604958691475) (lf 1056889)) (node (lf 1204243) (lf 35737953542169) (lf 68725718605853) (lf 3309933)) (node (lf 50031738724379) (lf 581699) (lf 130307900334283) (lf 16241279011)) (node (lf 811043) (lf 5436448781) (lf 2007157) (lf 16643981379))) (node (node (lf 11476787339) (lf 132504104607919) (lf 16443449557) (lf 3277079)) (node (lf 14161240211) (lf 33539064422427) (lf 106993846205060452603936802) (lf 9664413712)) (node (lf 88521223397525) (lf 116561924391106) (lf 68727060930605) (lf 11677958190)) (node (lf 127005875364007) (lf 44535523139599) (lf 66528440393817) (lf 16241279066))) (node (node (lf 43433863553039) (lf 102266796662930) (lf 122060287918278) (lf 3162419)) (node (lf 10268893331) (lf 1126003273486385306) (lf 4353927053985891008550) (lf 10201284632)) (node (lf 2214813711) (lf 5973286983) (lf 1974385) (lf 13087752250)) (node (lf 32438747504683) (lf 1712209) (lf 2056315) (lf 136355146301546)))) (node (node (node (lf 4764917767) (lf 26941189349391) (lf 1080978823360118984) (lf 1056879)) (node (lf 114909770817679) (lf 101717107859607) (lf 1117012018828214424) (lf 3293523)) (node (lf 119307817394325) (lf 576496490458316848) (lf 136905372803273) (lf 133051376877596)) (node (lf 4362346513) (lf 113813212455051) (lf 134706483716307) (lf 12885917760))) (node (node (lf 110511187435657) (lf 1450033) (lf 5973385299) (lf 1056833)) (node (lf 3422740499) (lf 12953526455) (lf 105181121517887267174711324) (lf 3187075)) (node (lf 6107127819) (lf 1630403) (lf 138004481728683) (lf 102266258800686)) (node (lf 1368103) (lf 15906480331) (lf 68727597867061) (lf 13825163342))) (node (node (lf 13624500363) (lf 16174686353) (lf 16443416725) (lf 3195173)) (node (lf 86321931657363) (lf 549472143847866394) (lf 128658297348290) (lf 131951059927056)) (node (lf 121508719730843) (lf 12027736542807803314182) (lf 15906717900) (lf 13087719478)) (node (lf 1450151) (lf 495439944778039310) (lf 4722911483303528562776) (lf 15704342629))) (node (node (lf 5301723143) (lf 4094107701) (lf 122060287819926) (lf 3277117)) (node (lf 12282159251) (lf 35738222026797) (lf 127558852821158) (lf 131951596797976)) (node (lf 2147696654) (lf 5973286921) (lf 62129722499121) (lf 126456320278586)) (node (lf 90067113590792198824411146) (lf 7583965263) (lf 8389615675) (lf 16107143280))))) (node (node (node (node (lf 1138823) (lf 129204361715851) (lf 7583965257) (lf 8255266875)) (node (lf 113809185431687) (lf 31339772698647) (lf 8120901705) (lf 3227973)) (node (lf 3246771085906328846344) (lf 68723570860061) (lf 1908841) (lf 95667980976156)) (node (lf 4362346525) (lf 14564335817) (lf 132506990739632) (lf 12483264570))) (node (node (lf 13355835527) (lf 495422350444281870) (lf 1728595) (lf 2056415)) (node (lf 114910844690577) (lf 101167352037526) (lf 549489738181591066) (lf 3244381)) (node (lf 7969822190145161576596) (lf 106115557171361) (lf 61030211084363) (lf 12482723875)) (node (lf 88521156264080) (lf 1053954476615417994) (lf 138005018468531) (lf 15435874371))) (node (node (lf 2885902347) (lf 62126769446957) (lf 5973385237) (lf 3260675)) (node (lf 10403094675) (lf 136901614297241) (lf 6241787937) (lf 95667175669776)) (node (lf 85772310036618) (lf 11953940565911115726914) (lf 1062978719843958954) (lf 11677679662)) (node (lf 12282355879) (lf 15906611405) (lf 8121147507) (lf 133054732320846))) (node (node (lf 112710479126669) (lf 92484965266054652776169490) (lf 14967054535) (lf 3162407)) (node (lf 1677910035) (lf 138001394393259) (lf 893029) (lf 10200834072)) (node (lf 121508719730837) (lf 15503843527) (lf 7584210991) (lf 128655075131446)) (node (lf 1450121) (lf 122609439694991) (lf 136905641238713) (lf 128658296356966)))) (node (node (node (lf 1597579) (lf 128654538793098) (lf 132505178595533) (lf 16846250171)) (node (lf 783705509597364358) (lf 65424633258007) (lf 16711885013) (lf 3162439)) (node (lf 101715094462613) (lf 95509714816837451367415836) (lf 13282196226605860028488) (lf 13087506460)) (node (lf 270361) (lf 1663051) (lf 1990771) (lf 12885639232))) (node (node (lf 7305658333200028598407) (lf 97318524510351) (lf 12470512450370236071954) (lf 1056893)) (node (lf 7674638256168252850316) (lf 35737953558553) (lf 6241869901) (lf 3342691)) (node (lf 1269787) (lf 106115489988768) (lf 4501501009324950700074) (lf 15435874339)) (node (lf 319523) (lf 6241755211) (lf 1126034063570387122) (lf 16107724912))) (node (node (lf 11476770955) (lf 11879702673) (lf 16443416787) (lf 3293449)) (node (lf 12013723795) (lf 16711622809) (lf 70374650413088) (lf 9664225296)) (node (lf 1286173) (lf 1679561) (lf 68727060930667) (lf 131953073193006)) (node (lf 15503646887) (lf 1695823) (lf 7986896951) (lf 15435874394))) (node (node (lf 1140973579) (lf 133603213631667) (lf 14967005335) (lf 3244331)) (node (lf 3691175943) (lf 846779546229620890) (lf 4353927054535982596134) (lf 105563317338136)) (node (lf 8117414157133615939724) (lf 8486430125394151096454) (lf 7449927759) (lf 12214829110)) (node (lf 1908873) (lf 999913480378728590) (lf 136905573990584) (lf 15436054630)))) (node (node (node (lf 1006706695) (lf 4094009387) (lf 132505178595473) (lf 4722929499901061201980)) (node (lf 927837190347636870) (lf 531455546046595094) (lf 16711884953) (lf 3244369)) (node (lf 101715094462601) (lf 12886450332) (lf 136904835915977) (lf 126454307012636)) (node (lf 4362346525) (lf 99740291179273090748661770) (lf 4501537041969656250418) (lf 131954281152576))) (node (node (lf 10268778631) (lf 96768768688270) (lf 16309182611) (lf 8658034753)) (node (lf 1543675923) (lf 66524816023605) (lf 8389369941) (lf 3285391)) (node (lf 3959644179) (lf 614467) (lf 130307900334251) (lf 16643981347)) (node (lf 368675) (lf 7315628109) (lf 68727597867123) (lf 16644595832))) (node (node (lf 13624270987) (lf 132503030849681) (lf 14564368533) (lf 3293463)) (node (lf 14161436819) (lf 67623924949019) (lf 106994141352965631956762658) (lf 9664503824)) (node (lf 103914654638235) (lf 1630279) (lf 110016382146554406048989228) (lf 102266795671606)) (node (lf 127005338427527) (lf 61028331806735) (lf 66528440393785) (lf 16643981402))) (node (node (lf 3154239499) (lf 133053122240658) (lf 999917878626533526) (lf 3277107)) (node (lf 100615582834823) (lf 1126002723126591642) (lf 128108608643271) (lf 10201374744)) (node (lf 1812127759) (lf 7047028807) (lf 62129856946257) (lf 113262180548666)) (node (lf 58827831877675) (lf 5436465229) (lf 8389615731) (lf 15704490090)))) (node (node (node (lf 2582715319200744800263) (lf 26941189316623) (lf 941365585509941392) (lf 1007735)) (node (lf 114908697043081) (lf 100617327796375) (lf 51133398278171) (lf 3342675)) (node (lf 119307280490633) (lf 576496490458316832) (lf 16712081641) (lf 136349911810076)) (node (lf 88521223381137) (lf 129206375243915) (lf 134706483716275) (lf 13825065027))) (node (node (lf 13490069641) (lf 35737416622125) (lf 6241820755) (lf 3162371)) (node (lf 5570224147) (lf 106115288719513) (lf 14832795852) (lf 3219847)) (node (lf 6107389979) (lf 1663171) (lf 129207851638955) (lf 105564793733166)) (node (lf 56628540203047) (lf 13758980237) (lf 112434528969722038816768052) (lf 13825253454))) (node (node (lf 7453250302387237781643) (lf 132504104607889) (lf 9003002018649834406036) (lf 3227941)) (node (lf 117108525703317) (lf 549472143847800858) (lf 133056343859394) (lf 133050571571216)) (node (lf 103914654638229) (lf 13893181639) (lf 16108069068) (lf 113261912113206)) (node (lf 1515687) (lf 495439394686681102) (lf 4722911483303528562744) (lf 16107044965))) (node (node (lf 5301985295) (lf 7852204085) (lf 122059885166742) (lf 3326269)) (node (lf 12282159239) (lf 35738222026781) (lf 1044962122311188646) (lf 133051108442136)) (node (lf 2147663886) (lf 14027399367) (lf 132507057856689) (lf 128655343566906)) (node (lf 90068884478223274941366282) (lf 5436465169) (lf 8255332459) (lf 136355683172466))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x201612282490e7d 0x201436382430d99 0x201e2b283d8900b 0x15943e0480987fa) (w 0xe1c1aa480b8ac6 0xfcc1bf83ee901b 0x20462e484ec901f 0x204e3f485670e95)) (q (w 0x204c2b185710e9d 0x205612083229027 0x5ea40bc48b0df1 0x1e140ca8819827e) (w 0x122c37e481b8fae 0x10441f7481d8ff6 0x1fb2410c089103f 0x136c27d4817902e))) (q (q (w 0x209624a83549047 0x1df2413c195099d 0x1892414c7cf027e 0x102c36c482b8c12) (w 0x77c151482d8fd2 0x158c312482f8552 0x20ce15882929063 0xfc241ac2ab0545)) (q (w 0xee440648378046 0xd5241dc3f11073 0xd5241ec411082a 0xe741aa483f879a) (w 0x210e102823a9083 0xbd2422c1bf0449 0x74c153484783e6 0xfd4267484981ee)))) (q (q (q (w 0x21360f982249097 0x1c6a427c2430645 0x1c6a428c7d30966 0x664267485385fe) (w 0x3e423e41998816 0x1814303877890ab 0x15842b487e890af 0x216e09f817c90b3)) (q (w 0x20ec1f9485d832a 0x17242e587649077 0x1db42e887ec90bf 0x7e4113485f90be) (w 0x218e139801290c3 0x196c33ac6bd0ce9 0xfaa432c1bb04d2 0x189c2078867873a))) (q (q (w 0x21ae180831c90d3 0x161a436c2430449 0x13ca437c58b0786 0x189c43348718a12) (w 0xdbc207835490cf 0x3ac0bf487386fe 0xc7a43bc18f10eb 0x18bc0ca88798602)) (q (w 0x21f60ea84fc90f7 0x1e1a43fc4970be5 0xcc2440c79d0622 0x514009488384b6) (w 0x17ec3c348858286 0x4a444c779110f 0x1eec009488b8f4a 0x223e3c58012911b))))) (q (q (q (q (w 0x1a32448c7750025 0x224e33283470c9a 0x209244ac36707d5 0x340a448258922) (w 0x98416e41498296 0x1f242e5875e8297 0x22663ae8012912f 0x17ba44dc1d50551)) (q (w 0x17dc30b489d892e 0x22863418346913f 0x228e3cb85650f19 0x19360dd864d0cc9) (w 0xbc2332c1e30be5 0x8d2452c2f300b2 0xd0423f48a7840a 0x8142a448a9867a))) (q (q (w 0x171c3cc48ab8c1e 0x172c3cd48ad8f36 0x95419548af8eb2 0x22ce26d85449163) (w 0x22d63f785110ff9 0xfc245bc36707e1 0x18d43cd48b986be 0x145428148bb8c7a)) (q (w 0x59c07148bd8396 0x15c04748bf88b6 0x1f42460c3f107d6 0x230e42b877f0c12) (w 0x140a45fc0c5117d 0x75411d48c583aa 0xc0417f8720918f 0x232e2fb86249193)))) (q (q (q (w 0x233639f85730f19 0x233e19e83430a09 0x4a468c7430025 0x1e8400948d39152) (w 0x21ce439858a91ab 0x124446bc43308f1 0x236e0f1858a91b3 0x23762b485630fe1)) (q (w 0x237e0e3824d0471 0x238631c86350ff5 0x238e079826d0545 0x23961c3838b0b15) (w 0xfcc1c383b90849 0x15b43a748e787e2 0x15843a648e98fe2 0x157a474c8e90ace))) (q (q (w 0xd4c21248eb8786 0xdac1f848ed86a2 0x23c6186831e91df 0xc1c479c1f905bd) (w 0x23de13282dc91eb 0x23e602780550151 0x162c2c383c30ab9 0x1f3a47ec1ed11f7)) (q (w 0x178247fc761037e 0x153c30949018916 0x24160f6838c9207 0x1862483c3f507e1) (w 0x7cc1154909860e 0x24360fc822a9217 0x196c487c6bd0c7d 0x177a488c1bb000a)))))) (q (q (q (q (q (w 0x3ac14b49138a0e 0x245e22b80e2922b 0x1248cc307113d 0x14ba31fc6410c7e) (w 0xacc480464189a6 0x246e2a786189203 0x165248ec02b07e1 0x7cc16f491f8b6e)) (q (w 0x8f41904921846e 0x249613082949247 0x1c02493c23d0645 0xcaa494c2af0562) (w 0x1d4a495c25b062a 0x211a496c78503f2 0x104c1aa484785f2 0x24c60df822a925f))) (q (q (w 0x24ce02c805b0a95 0x24d602a80570a95 0xc8a49bc1bf0451 0x7cc11d49398562) (w 0x81411b493b837a 0xa4e1328292927b 0xa5249fc2650b2d 0x250e159894181d6)) (q (w 0x4441280f508ed 0x25160ee823688ef 0xcaa4a3c4270b2d 0x9640544949857a) (w 0x253612782389297 0x16124a7c2f90641 0x1af434c49518a9a 0x16dc3e546998d06)))) (q (q (q (w 0x1d3c12086dc92a7 0x255e10d824312ab 0x1e6a4aac80512a9 0x39414c49598566) (w 0x25761af847c92b7 0x1c324afc36707e5 0x114c1aa4961860e 0x25961af83ea92c7)) (q (w 0x259e2c281e90b11 0x16424b4c36908fd 0x153430945918b6e 0x25b6226835492d7) (w 0x17ba4b7c5c30bd5 0x17ca4b8c5eb03da 0x81c11d497383d2 0x25de307854292eb))) (q (q (w 0x1a0a4bcc6f10025 0x1a0e1a38005121e 0x243e19781e50659 0x8a24bdc26f0551) (w 0x9bc17b497d848a 0x224e44981ba92ff 0xd524c0c5b50c2d 0x18f43ce403f807e)) (q (w 0xd4c26149838c5e 0x102c26744c18982 0x2616137882e8987 0x16aa42ac82510a9) (w 0x3fc009498788b2 0x172c480498981fa 0x183413785b29203 0x263618082dc9317))))) (q (q (q (q (w 0x18924c7c5c70c49 0xe5434149918c5e 0xdfc28143958722 0x18c447849938712) (w 0x265631b831e91e3 0x18924cbc3c70ab9 0x96c2c349998c76 0x15941fe83da9337)) (q (w 0x15842a7852c933b 0x14442c5499f8bf2 0x268e0d0832c9343 0x129a4d2c13f094d) (w 0x269e30283930266 0x14ca4d4c9970b09 0x1cc0be49ab8726 0x26be098817a935b))) (q (q (w 0x26c6284848b0bc5 0x11fa4d9c60d0c51 0x129a4dac4c506ce 0x8ea4dbc5fb0962) (w 0x14c1f74945928a 0x15cc31249b980b6 0x192c34086949377 0x18921cbc005072e)) (q (w 0x204c3a586958b92 0x26fe13785ac937b 0x16aa4e0c5fb0e8d 0x78c28249c38b8a) (w 0x136c4e3c4fb138b 0x12c42fd86129393 0x1d4c3aa86351397 0x16ac1aa85b50b82)))) (q (q (q (w 0x1d1c4e4846d06c6 0x152c2a2839f0a9a 0x273626d860b0e86 0x27342d9820904e9) (w 0x273e006860b09b6 0x3ac23d84910dd1 0xacc08549d181ca 0x1cec4e886e90916)) (q (w 0xcc412f855e93a7 0x1cc01d86c693ab 0xc43a289d302fe 0x1d0c4e7836f13a2) (w 0x275439f40318e76 0x60c0c981950d8e 0x16ba018c3530062 0x11ec22a8925924a))) (q (q (w 0x3408080eb0c16 0x1cec37482b30b96 0x275e099817a93a7 0x276e06f89d98e0e) (w 0x62409680df0e0d 0x67c4ec49dd8306 0x276e4ee89db025a 0x1840b584591249)) (q (w 0xb2439f819513b2 0x276c155810f0226 0x44e39d85cb0c16 0x249603983ff07b5) (w 0xc24ecc07302fd 0x274c248847b022e 0xc63a189cf06de 0x1cc4edc19302fd))))))) (q (q (q (q (q (q (w 0xc408986c713bb 0x1cec248847b13a2 0x273c1b7874713a6 0x11ea018c7450e86) (w 0x123c4b84113891e 0x18ac3aa49d38b82 0x274c018875293bf 0x278625887548063)) (q (w 0x1d524f1c18f0996 0x131401849e58c5e 0x1ba416489d48063 0x6540c786c70e7e) (w 0x27440bd81830326 0x17ec3aa49d586a6 0x4bc4ea873a93cf 0x13143a1836f0062))) (q (q (w 0x18402f4031939e 0x1b1c0368707139f 0x132c4d6817d0966 0x1cf42d5813f0a6e) (w 0x182c23d898508aa 0x275626287450e8e 0x27a6305820912fd 0x39423d848113a9)) (q (w 0x27a439e813f02f6 0x124423d49d58e8e 0x27ae0c786e901f6 0xc43a1836f13aa) (w 0x145427e49d5898a 0x157c4f7c1cf13db 0x133a4f8c35309b6 0x20ac39e49f387f2)))) (q (q (q (w 0x11ec22a85af04de 0x132a4fac74701ca 0x27d40bd49f78916 0x1d142b785c90c16) (w 0x27544f5812f098a 0x13144e9875306de 0xc44f8874b0e86 0x275625884ca8063)) (q (w 0x13b24f5c2590661 0x279401849f18a0e 0x27d60c786e88063 0x39407d813f02f6) (w 0x18924fcc73d08f6 0x27f62e489fb8bf6 0x15bc3a9875513be 0x27342d5874b0b82))) (q (q (w 0x17429a87450e8e 0xc630580310742 0x218c2d9853705ed 0x3d423d49cd8c16) (w 0x4bc4e649ff8922 0x63c40c817b0e7a 0x1d1c4e889ff0dd2 0xc400984c506de)) (q (w 0x12c430949cd8e86 0x27fe25d84ca93a3 0x16cc2a588630415 0xdbc23d4a018c16) (w 0x1154501c4c51312 0x273439d82710b5e 0x4c3058a0109b6 0x1d1a4e6c7430062))))) (q (q (q (q (w 0x1892500c5fd13a2 0x277c5004a058ade 0x218c3a987550e7a 0x16ac2d985b50b82) (w 0x1d0c01889cd0a6a 0x1d1a018c54d0c16 0x120424c86e913c6 0xa9a4e6c5c112e2)) (q (w 0xc444d149e38586 0x281e4f386249403 0x1d143a3856f0b92 0x1a3634683469413) (w 0x2822505c5fd0c49 0x1d2c4e68753098a 0x157c0e889ec939b 0x27320e8c35309b6))) (q (q (w 0xc601881d113ca 0xc40e8c60b0c51 0x2736036817e8063 0x1322504c3f50999) (w 0x147c2f64a0d8962 0x15bc28484ec941f 0x284e10488629423 0x285613a800d0415)) (q (w 0x11e250bc2c90661 0x132a50cc4750056 0x4fc4c64a1b8336 0xfbc01383ea943b) (w 0x28861fa84c8943f 0xfca511c2ab0bbd 0xdbc23a4a258046 0x16d43094a279432)))) (q (q (q (w 0x18b430585ab1453 0x12042644a2b8eaa 0x28be51485ae945b 0x1892518ca2d12e1) (w 0x1d3c316873b0ba2 0x1d542fd88130e96 0xd5c24089f89467 0x1d4c2e48a110992)) (q (w 0x13143a283fd1462 0x9bc51584d10b3e 0x1d3c316854d1466 0x12c42fd85590e96) (w 0x1d0c01883550eaa 0x182c2588a2f03a2 0x15643a7862d0a9a 0xc41aa87550bf6))) (q (q (w 0x13224fcc7470e86 0x284c50a4a1187fa 0x13ec27e802d039e 0x16cc2a585c50a32) (w 0xef44fc84db0b56 0x182c3a1803106aa 0x27e609f84a48063 0x128a515c1930d8d)) (q (w 0xb141514a2f871e 0x11bc23089710b42 0x17242e887530e76 0x28c60e8874b0062) (w 0x204c3aa89c10c49 0x28c63a786391462 0x1d52519c1e5054d 0x97c50b4a358c5a)))))) (q (q (q (q (q (w 0x28e615e82a0946f 0x156451dc43106a9 0x28c601887431462 0x17ca51ec0d10545) (w 0x28fe28c84fd03be 0x1464520c1cf09f9 0x1a1e34383469487 0x1412522c5d50c25)) (q (w 0x11b40e84a4786d6 0x28c426d89c70062 0x28c628885ea8063 0x1292524c4b10945) (w 0x4fc39e4a4b825e 0x4c07a89f4949b 0x17a41514a4f8e86 0x4fc1704a518b5e))) (q (q (w 0x984509873d14a7 0x1d0c1b7847b14a2 0x187c3a384c50c16 0x7cc3a585d10e76) (w 0x2944016847a9427 0x1cfa52ac26f12f6 0x98418082a30582 0x1cf409f82e105be)) (q (w 0x1d1c3058a1314aa 0x1d2c2e8873b0c3e 0x19941504a1383e6 0x11a44b8859f058a) (w 0x182c2a185491426 0x1d2c2e8873b0062 0x4c1388a5094af 0x1cf2501c9891406)))) (q (q (q (w 0x26245018a55134a 0x12c452b838f073e 0x187c3a3860b0e86 0x1d543a585d10e76) (w 0x2946075817a9407 0xa8c15084690cc9 0x1d1c5018a0694ab 0x204c3a1835503a2)) (q (w 0x1272501c74f146a 0x281e23a847f01f6 0x1d1a345c68b068d 0x18cc2ee4a358962) (w 0x27ea284c5090b92 0x1d4c3a585c90c66 0x280c409874f0eaa 0x10642c44a038e8e))) (q (q (w 0x29660c784ca94af 0x103c52dc51f0b09 0xc43a183551406 0x297e03983da94bb) (w 0x26240bc82091499 0x284c0c9807301ca 0xee420c85490d8e 0x182c2e8873b14b6)) (q (w 0x1d0c1aa8a030eaa 0x1d2c52e87450062 0x1d5431789fb03a2 0x1d2c52e87450ade) (w 0x262625884cc82f3 0x64c3aa87530c6a 0x259c1fa84190d8e 0x1d0c1aa803102f2))))) (q (q (q (q (w 0x120426541799406 0x1a6634c83469407 0x1b1a0bcc1790e8d 0x6540c9873f04be) (w 0x27c64f885ea949b 0xdbc2a480070749 0x1cec14d81131426 0xc43a189fb0ba2)) (q (w 0x16bc24785ef06a6 0x15bc30581790b82 0x1d2c0e884c50e8a 0x5e630489a48227) (w 0x44e3aa862f0225 0x1d1a4d2ca590dd1 0x17ec4de41138226 0x117e06f845e937b))) (q (q (w 0xe92509c1950995 0x296e2a2854300ba 0x29763a5856f13f9 0x1d52530c0e508f5) (w 0x1d1c3a989df14ba 0x44c0e884c50e8a 0x277e0f6832a8227 0xe9252ec2e30415)) (q (w 0x298e1a9805d0e86 0x18a2532c36708e9 0x22cc5318a67898a 0x182c01884db0a86) (w 0xd5c40448b38226 0x13ec2338a3e94c7 0x22cc4e18a698a32 0x18a4089860b09b6)))) (q (q (q (w 0x14442c241138c16 0x29ae31686249167 0xc8a536c2b91329 0xa41504a6f855e) (w 0xb042f74a718546 0x137e1a184de94e7 0x10e253ac0c901c5 0xcfc1d244398682)) (q (w 0xdbe19e836e874b 0xe8a1d3c33f074d 0xcfc1d443a3867e 0x20e619f88388753) (w 0x255244ac4c51129 0x11642e249558632 0x7fe0d881fe94ef 0xd72413c63d104d))) (q (q (w 0xcdc1cc435d866a 0x8060d882008733 0x16fa272c4e50a1d 0x6cc135450f89d2) (w 0x9a60d9826884d7 0x70a133c1b304cd 0x139c2ab41c3835e 0x10b619c842c8aaf)) (q (w 0x7f2217c339085d 0x6bc0e241fd8362 0x135e0da84d6838b 0x136226ac1b509a9) (w 0x3d446c44d9836a 0x236626289688b7f 0x662480c6351201 0x18e426141998c72)))))))) (q (q (q (q (q (q (q (w 0x21960d9886492d3 0x264247ac5fd11e9 0xcdc1cb4a798bf6 0xe5619b8394872f) (w 0x132a53dc5fb0945 0x17f44c64a7d8c7a 0x29fe31c84c8931b 0x26c2439c33d10e5)) (q (w 0x192400249b18c6a 0x192e32580048c93 0x12321c6430009 0x191c00246458c8a) (w 0x191e32d81ba800b 0x6ea32dc65d0375 0x19840dd465d8cbe 0x6ee33181ba8cbf))) (q (q (w 0xd1a330c685068d 0x1af435543478d12 0x1a1635e868e8cc7 0x199a328c6bd0ca1) (w 0x1af433646678d7a 0x190e35f86428cdb 0x198232dc6bf0cb5 0x1aec32246618d7e)) (q (w 0x197635d865c8c8b 0x12343c6bb0d0d 0x1adc32f40058d6e 0xd1e35b83468cbf) (w 0x195a327c6a90c9d 0x1aa434946578d52 0x1a3e354869c8d13 0x1a2a324c6a90c91)))) (q (q (q (w 0x1a04335468b8d52 0x19c634086708cd7 0x192a33fc6810cfd 0xcec26b464b8d02) (w 0x135619d84d489af 0x135a19dc33b09b1 0x138c26a44d789c6 0xcee271833a89ab)) (q (w 0x4a26cc34309b9 0x1ea400946818686 0x1a763d980128d27 0x4a354c7af0025) (w 0x1edc00946ab8e1e 0x1aee3d580128d6f 0x21aa35ec6d10025 0x172c41946bf8c62))) (q (q (w 0x20ce0c989ac8e1f 0x26c2435c62f13a9 0x18cc52249b18b92 0x1d0c51d8112948b) (w 0xfbc02a88d09477 0x2a0e2b486249503 0x9d2542c55d12cd 0x18143124a878536)) (q (w 0x2a2e1c984a29513 0x83a546c3c70b11 0x3444174a8f80b2 0x2a4e10782f69523) (w 0xc8254ac2d50a61 0xe4c2544a978602 0x2a6e32486789533 0x16ca4c3c44d130d))))) (q (q (q (q (w 0x267a54ec5ad089e 0x15ac5444a9f8726 0x2a8647486249513 0xe9a551c56b0c49) (w 0x15742c24aa580ae 0x2aa6185864c954f 0x297a555c5c11461 0x7641534aad8802)) (q (w 0x2ac602a820e955f 0x26a2559c4270b5d 0x98441a4ab58a22 0x1444491858a906b) (w 0x3f407f88d09247 0x2ae61b6847e956f 0x129c55dc42b0729 0x259a55ec601094a))) (q (q (w 0x2afe2db860112d6 0x189253dc39314f5 0x15342c44ac18b9e 0x4d42524ac38c32) (w 0x2b163008624826b 0x180425a830d0c2d 0x15943124ac78b6e 0x2b2e072847c9593)) (q (w 0x1ad2566c0250025 0x86435ac5570d16 0x2b4602b88d0959f 0xc8a284c5b70a11) (w 0x171c5644ad38556 0x189256bc75315ab 0xe4c1ec4ad98c06 0x12d448c4adb8ad6)))) (q (q (q (w 0x15542a988929233 0x2b76564874e8aa7 0x11e256fc5cd0c49 0x16d42f74ae1884e) (w 0x2b96551874c95c7 0x2b9e09984b50949 0x128a548c0d71521 0x31c0704ae98c02)) (q (w 0x11fa575c17302de 0x1a642174aed804e 0x2bbe51785428d33 0x1d3a578c4271515) (w 0x29342c44af39422 0x2bde21384a295eb 0x44c26d842715dd 0x2be60f7812a95df))) (q (q (w 0x18a24f1c1cf13c5 0x16dc3094afb88c2 0x2bfe2fd8adc95fb 0x18a4580c46d138d) (w 0x2bfc2e4874b09b6 0x1d3456a87510226 0x2b563a785fb0ea6 0x128c1ab842708e9)) (q (w 0x10e2404c80915ff 0x2c0e23e847501a2 0x161c19985071445 0xbe40ca8a4d0e7e) (w 0x16dc309889f0a9a 0xcce3a985c70eaa 0x184c44f82190aad 0x1a1c35987550b6e)))))) (q (q (q (q (q (w 0x1d2419984cd07ee 0x120c243874f0e82 0x6455e42198ea6 0x1c1c099817b02fa) (w 0x13341ff86c7033e 0xcce39187490306 0x144e1b1851309f5 0x8622abc07d0c95)) (q (w 0x122c37483331546 0x2b5c2e384870906 0x141c4a842198ea6 0x1d542db85dd0c26) (w 0x86426483f50b8e 0x86656b874f0ea6 0xcba199c1830999 0x278410c46b384be))) (q (q (w 0x25461b184fa8433 0x136c56a834f14b5 0x15342a7874d0c16 0x2b742e48a450e96) (w 0x1d4c1e787430eaa 0x288e3a782190ea2 0x10ba55ec4db0a25 0x29e43aa4ad58186)) (q (w 0xc455e874b0ade 0x2b5e551874d0ea2 0x10c41aa84191455 0x28ae3a1811312ce) (w 0x29342c483890b0d 0xfd44b343899456 0x1d441c484cd1457 0x288c56b8aa30e9a)))) (q (q (q (w 0x2af401843898432 0x10bc34786ac949b 0x184c3aa468f89ae 0x141256bc54d1547) (w 0x10dc468836d03b2 0x150c52d8113073e 0x1d0c30584db157a 0x26dc56a84a295bb)) (q (w 0x15441a3869b15ab 0xe4c3a087490c26 0x2b743a687550aa3 0x17543a5873b15ae) (w 0xf3c1c485c90b96 0x8643a88483090e 0x28441c4ca230ea6 0x2b5e12f858a9447))) (q (q (w 0x141c0dd830b0e7e 0x2b5419d83d11022 0x1a2c363869b0d5a 0xfd41fb83ff068e) (w 0x186426485bd0b76 0x1d2c1b8856f0c26 0x149452680310eaa 0x1d4439187410e92)) (q (w 0x110455143d18a9a 0xf4457247238a9a 0xf4451584c887a3 0x1d3c10c87530712) (w 0x293456e43d19446 0x30c39186989023 0x1d043a484a70946 0xe2426483f907ee))))) (q (q (q (q (w 0x1cec408874d0726 0x1d4c2e4874b0b96 0x1d44511874f07a2 0x132a061c3cf0432) (w 0x30c26483f515ea 0x30e1c48a230e9e 0x11f210cc4db0a85 0x2784061438981f6)) (q (w 0x1a1c35384bc8187 0xf64022839887a3 0x3e44fa439987ba 0xebc29644bd949e) (w 0x65418f43b7876e 0x30e06187468d4f 0x7c2391c5f50c51 0x29d409447418076))) (q (q (w 0x20461fe8a7e8e93 0x296a4f0c3fd099d 0x27d626d82190776 0xbda511c36d08f9) (w 0xacc4d84a2b84ee 0x293e0a282f4949b 0x3d44684a5b8412 0x279c3a34a7f81f2)) (q (w 0x183c31440c38186 0x176e2ed861693cf 0x185c2de85bb0aa5 0x157c4bb45538c32) (w 0x4ac45f812c8b77 0xd8c58148bf865a 0x109c2ca4aa386a2 0x2b76072817e95ab)))) (q (q (q (w 0xf6a572c26f0541 0xaac18f4af58726 0x2c1e12f8330960b 0x248a584c3c70abd) (w 0x19bc0ff49239412 0xff426641ff8cba 0x28162e68a048cbb 0xaa2585c2c10655)) (q (w 0x12042674b0d84f2 0x2c4624085ee961f 0x20e2589c12f02f9 0x7942c34b158896) (w 0x2c662ac8542962f 0x2c6e249848f06a9 0x13ea58ec481104d 0x145c4a84b1f8a2e))) (q (q (w 0x126c24c835492a3 0x126e16683308933 0x28c4590c45912dd 0xf044064b238a22) (w 0x14744b7480d88a6 0xb342f94b2586a2 0x11f427c82a6964f 0xbd406982769653)) (q (w 0x2b143a84b2b85e2 0x16d44b58b16965b 0x1d542888a310be6 0x2c5e13682a892d7) (w 0x15943a5896b0e9d 0x12c44b54b2f8ade 0x1d443a386010eaa 0x13e423d496b8186))))))) (q (q (q (q (q (q (w 0x17cc2f782a7089e 0x2622598c2c701f6 0x1d543a3874f07fa 0x2cc42e185ee9667) (w 0x2ccc0c786e9058e 0x25ac4fd85cf0e76 0x18043aa84b1165e 0x25ae06187510e8e)) (q (w 0x25ac3a585cd13f5 0x1d4430080c3165e 0x25ae3a387550962 0x2ba2502c6011409) (w 0xb142f94ae9871e 0x4aa598c519165f 0x12ac5254b338076 0x2cd609f89ac9497))) (q (q (w 0x2bca55dc4291575 0x1d1c25884810a22 0x29f2579c96b0186 0x2b5c39f819b0902) (w 0x1d3c36384970dd2 0x13241fa83fd07fe 0x1d1c2588af3166f 0x1d54061896b0902)) (q (w 0x25ac502874a92d7 0x2bea4b5c7510e8e 0x30c24981130c16 0xc45774a0592d6) (w 0x12c4305861f0a2e 0x148c08945178eaa 0xe0c23d452388de 0x16744b84aef8226)))) (q (q (q (w 0x18a42918aef15e7 0x27a455b45238c16 0x4bc09f8aef0e7a 0x187c25184a7084e) (w 0xe3c291854295df 0x128a291c60b15de 0x14742af4aef8c3e 0x12c42918031069e)) (q (w 0x1d2c2e8873b0eaa 0x30c4b58a050a2e 0x148e26d8a3e8a2f 0xb1439d85d10e96) (w 0x25ac06185170be6 0xa8a28bc747140a 0x2bec2d54a0588ca 0x204428f874e95f7))) (q (q (w 0x204606184810962 0x1b1c56b8a1b0e7d 0xfd41fe83ff0e9e 0x2cdc0614ad78992) (w 0x204640884810962 0x1d5259bc3011245 0x109c5774b399022 0xf6c0ba84a695df)) (q (w 0x12c41c983fd099a 0x2cf609f89b69677 0x12c4577898b0e7a 0x13743a585d10e76) (w 0x1d0c59d874f0a22 0x187c31180c312d6 0x1ba2577c74d0726 0x30c56b8b3b859e))))) (q (q (q (q (w 0x154256bc7550962 0x25ac2c78489090a 0x187c56b8b3b0962 0x2bbc2f585b50be6) (w 0x2ce4061874d0eaa 0x3940bd45178a2e 0x3de07b8aae8aa3 0xbca557c54f1451)) (q (w 0x145c3a34ad784de 0x1d5440887468a2f 0x17ec28b86249023 0x1d2c291874c8a2f) (w 0x25ac28b856f0ad6 0x1d1c3aa88110186 0x145e0f2858a8187 0x1d2a408c4db12a1))) (q (q (w 0x1d342b488e90a22 0x25ae2ac835492a3 0x13ea577c5b50bd9 0x125c4d24b3986ce) (w 0x23b259fc4811677 0xe841f583f30106 0x28c414e850509c2 0x11f42278ab70bde)) (q (w 0x1cec53283671606 0x1d0c2e685cf0e96 0x147c4094ab78ea2 0x2d060618745112a) (w 0x1cf45a0838f1679 0x25464a887550c1e 0x92e125865b0ce5 0x19ce1b4883708f9)))) (q (q (q (w 0x20de59689510c51 0x299459685171025 0x17ac2f9896f089e 0x20de0618745106e) (w 0x25463748b270e7d 0x2ce259ec08307e5 0x2adc5964b418a32 0x2cb659f80c30e8a)) (q (w 0x2d0e043808311a1 0x23b45a18a2f07e5 0x2c0c22784331462 0x18045328367084e) (w 0x126c39f4a2f8ea2 0x60c0c7819d0dd2 0x105c36385831412 0x25422c1c0c30e8a))) (q (q (w 0x160c504818f033a 0x28bc40984170d8e 0x30c3a28ab7106e 0x2a0a2c1cb2d167e) (w 0x160c3a348378bfe 0x19cc56883f08b07 0x2b124a8c367112a 0x79c1984a2f9026)) (q (w 0x269641289a4956f 0x1d143a188950736 0x11f2596c4810186 0x29941b3895101a2) (w 0x30c3a28b2d12a3 0x28b61fa8a2c965b 0x10cc5a18ae907e5 0xd9c2138b0311da)))))) (q (q (q (q (q (w 0x28b43a3875114ca 0x28bc0618745165a 0x1d442c187530b8e 0xd7c5814a2d8e8e) (w 0x2afc3aa4a2f86a2 0x282255fc7510ea6 0x2afc20b86c70326 0xfba55fc0c30e8a)) (q (w 0x2afc3a34ae980aa 0x2bf2516c583145a 0xe6c58c4abf8bee 0xd9c4e28b3895fb) (w 0x1d0c51684e1138b 0x227a58cc0c30e8a 0x109c23f4b2d8b6e 0xe3c02b84a3097a))) (q (q (w 0x1d2a25ec3eb07e2 0x17fc58c8b3f9506 0x1d4c2e38a2d0e9a 0x184a2c1c7510b06) (w 0x15de2db84c90aee 0x44a432c27b10c9 0xd5c2764a2d86be 0xb040d1832c89db)) (q (w 0xc04183873f0e0e 0x1c1e17c860d0e7a 0x186258cc2c10659 0x1ae428747078e0e) (w 0x7a4593450f8d16 0x1ae624b82cd0662 0x63c0ca86e90e7e 0x2d1626581830ea6)))) (q (q (q (w 0x12f25a3c3bb12c5 0xd9c26584c907ea 0x27225a4c0c30e8a 0x2d2e061874506ce) (w 0x1d1c3aa85fb1691 0x2d244de87469693 0x2d024decb450eaa 0x1d142408a650b46)) (q (w 0x2d063a986290186 0xb1c5a2c665054d 0x2d260c786e901f6 0x1b1a5a6cae10949) (w 0x2d24266840b0e0e 0x153c2fa85d10e76 0x182c550860b0e9a 0x1d4c240874f0bea))) (q (q (w 0x1c1e5a0874b0eaa 0xa0614084450a1d 0x11e2222c3a107dd 0x16aa287c43701fa) (w 0x184a3a7c4310b82 0x11d2140c6190502 0x29e43a34a2d945a 0x1c1c3144b418eaa)) (q (w 0xe22383c583137a 0x172c3a5873b06ce 0x2d2c5504b498b92 0x30c3a28b491382) (w 0x1d5424586e90902 0x1ba45a48b409383 0x30c3a284810916 0x26f438389c11026))))) (q (q (q (q (w 0xe6c40f47078b06 0x26f61de8584903f 0x27062078511112a 0x182c31285690e99) (w 0x118c1f54aa18bea 0xfaa089c39b0226 0x103c4974b418736 0x29942ce8b38925f)) (q (w 0x16c25a4c5111462 0x170423c85ef0536 0x14745534b4b8862 0x216a5a7c3550826) (w 0x20c3638b518326 0xe741f7874700da 0x103c33988d10d8f 0x74426e8b4b169e))) (q (q (w 0x1cec28789b30e7a 0x2d243a587430ba2 0x1d142c187071676 0x19cc5404b538186) (w 0xc41aa8549081e 0x10dc218860b0e86 0x104c4b24031945a 0x1d342fc8a8292cb)) (q (w 0x1d2c5a981d11503 0x1d1438385831692 0x2cee59d87550186 0xc228bc5170be5) (w 0x145c468851d0742 0x24bc51684370ce6 0x14763a18a2d0862 0x234439e86c7169d)))) (q (q (q (w 0x137428789b31696 0x1d4c28e8b490e86 0x30c3a284810ce6 0x17e45a48b3e8d8f) (w 0x1d4c240851d0e9a 0x9d239ec0c30e8a 0x11e42d8860d019e 0x1cec2e8873c967f)) (q (w 0x2d243a587550d8e 0x30c3a287530902 0x1d3c5a58b3e8d8f 0x103c5a784310b82) (w 0x2d2428e84dd0d8e 0x1d4c06187450e86 0x1d4c2c18b3b0902 0x94282451d8e0e))) (q (q (w 0x26d421b85a311a2 0xd9c41d886914fe 0x2a822d1c3530e86 0x12742d1874b0b92) (w 0x1d14383834f06a6 0x160c28e85d30186 0x225455283f08b47 0x168c4d246c786ce)) (q (w 0x26d22d1c4810e86 0xe7453f874715ee 0x1d1a39ec895071e 0x270c2658463097a) (w 0x1d342fc873d09ba 0xd3c1a98113093a 0x30c3a285830e86 0x168c240851d0ba6))))))))) (q (q (q (q (q (q (q (q (w 0x12043a189a50eaa 0x24ba089c4811442 0x1d0c53289510862 0xc41cd8a3a897b) (w 0xfc456883ea8063 0xc4209835f0ce6 0x17245408a2d086e 0x30c3a284bd0e96)) (q (w 0x104e1de855c8063 0x2a9a018c0310ea9 0x104c4b344bd937a 0x137628a899a8827) (w 0xc22d1c27305ed 0x147438385830226 0x44e1dd896c8063 0x30c3a284c50061))) (q (q (w 0x30e2fb8ade8063 0x1d5228ec1d9148d 0x10e2018c031146a 0x34453245838896) (w 0x1c1e1b384c508fa 0x26d239ec1dd0a05 0x17ca3a1c0d5019a 0x2c7a3a5c519059e)) (q (w 0x10dc23a436186c2 0x218c179474d86be 0x21a613082a08eab 0x25461aa83c70b09) (w 0x17ca018c9e50061 0x11542e1496d8596 0x185a4dec5ed134b 0x34400949e595c6)))) (q (q (q (w 0xda423e4a218052 0x28d6258876e945b 0x217a51dc4b114f9 0x7cc1134a4786ce) (w 0x2a0615c876c94ff 0x21aa550c20505ed 0x136c2a54aa58916 0xfcc20883a695a3)) (q (w 0x11f4225883a95bf 0x1d8258fc8d906d2 0x9241904b3b8962 0x246e2fc891a967f) (w 0xc825a4c07f02f9 0x4ec3254b4b8486 0xc2418f4b53826e 0x8fc3234b55856e))) (q (q (w 0x4e409e864896af 0xbec15a831e96b3 0x2d7611f81ba96b7 0x20825afc5cd15b1) (w 0x64c4b448218736 0x2cec3b74b618d92 0x2d8e30e89d49677 0x1bac3648a370eb1)) (q (w 0x60c0c78193032a 0x1dbc3b0848116c6 0x2d8e2b7875e946f 0x2d9622a844b0b55) (w 0x159c39d808916c1 0xcc25b0c5650ebe 0x1bac12980b10242 0x64c0c787590d92))))) (q (q (q (q (w 0x2cec2658183032a 0x159c39d861d16c2 0x1cee51b87690902 0x283251bc0850471) (w 0x95c11b4a0d8c3a 0x2d9e10282f496c3 0x18742408b3b0991 0x8da39dc73b07ea)) (q (w 0x136c5b245818b02 0x2dae40c875696d3 0x8ea5b6c08b07e5 0x95c11c4b6f8422) (w 0x2dce0e584fc96e3 0xe925bac3b9074d 0x2dde2a58545077a 0xbca5bcc259142d))) (q (q (w 0x22411c4b7b84e6 0x5bc063817296fb 0x2dfe0f780b2818f 0xbc25c0c1cb0469) (w 0x259a5c1c2f501a6 0x1a40b54b85878e 0x2e261c984a6970f 0xfc25c5c13302f9)) (q (w 0x8a25c6c369010e 0x13442994b8f837a 0x2c8659085ea9723 0x11f25c9c5c312e1) (w 0x107a5cac4751442 0x160c23e4b978772 0x2e6e06780129733 0xfc25cec2750b65)))) (q (q (q (w 0x2c5423e4b7596ea 0xe041b74b1587e2 0x24425cfc47f08f2 0x80c5154ba1842e) (w 0x2e8e0ea82a69457 0x1bd2480c5b71201 0x112c23e4ba58336 0x14125d3c36911b2)) (q (w 0x82c2a54ba986da 0x2eb61b385049757 0x2c340ef82790545 0x7060e08910975f) (w 0x29ba5d8c2450d95 0xf042124bb38486 0x257c58a89b4976b 0x118c41d4b1586ce))) (q (q (w 0x7e416d4bb78896 0x9401385049773 0x2eee0de822a804b 0x21a25dec1bd0449) (w 0x21a611282db037a 0xe9a5dfc51109f9 0x23944b5453b8a76 0x2f06269859292d7)) (q (w 0x2f0e2a283bd0a95 0x1b4a5e2c62d1415 0x27825e3c07f00e2 0x21ac3e94bc98c72) (w 0x2f3603f817e9797 0x21ac3c74bcf81d6 0x2f4e0c986cc97a3 0x1ddc5eac1310e21)))))) (q (q (q (q (q (w 0x1f2c4ff871097af 0x2f6e0f285ec97b3 0x1ff25e9c19517a5 0x174453c4bdd8c76) (w 0x2bee57d897097bf 0x2f8603680ad178d 0x2f8e5e1855f0a89 0x1e625f2c07f0f19)) (q (w 0x24625f3c6df04a6 0xe4c4ce4be98b6e 0x8d40298acc97d7 0x183413b4acd846e) (w 0x2b325f6c2f505de 0x17125c1c2f51706 0x1e3a5f7c5ad153a 0xffc2664bf18726))) (q (q (w 0x2fd61c989b697e7 0x8d25fbc4db09f9 0x1f125fcc1e503be 0x1c825fdc3ff0816) (w 0x1e5a5fec4b10966 0x122c3724bff9362 0x122c37a4c018e3e 0x26c43c04c038fae)) (q (w 0x301e259870a980b 0x2e7a604c48b0331 0x74c1544c0b886e 0x303e3078b76981b) (w 0x2dea608c4b10949 0x12ec3ec4b7b8c1a 0x1f1a609cbfd0e26 0x304c265495392a6)))) (q (q (q (w 0xbbc0678bec982b 0x2c41e2806a982f 0x245c0914c198152 0x77c11c49178256) (w 0x307620589889837 0x152a607c205181d 0x16d45594c1f840a 0x30861c985309567)) (q (w 0xcc2611c20517f1 0x28640804c258596 0x75c11c4c2788f2 0x30ae0e48a369853) (w 0x30b601180290471 0xa9c1508c2f9736 0x151c30584de9863 0x78c2f64c338a92))) (q (q (w 0x170c22a8664986b 0xd3c2114c37986a 0xd4c20f44218842 0x8e402a82108847) (w 0x7940ef8bf91873 0x30f62cf84de9877 0x161a61fc03d0249 0x182409a4c418a22)) (q (w 0x310e31e8624826b 0x29ba622c469054d 0x2f1c1134c478c7a 0x312e20d83549893) (w 0x10e4581800906dd 0xe2c1c08822989b 0x313e28c84fc8717 0x532628c1ed054d))))) (q (q (q (q (w 0x18d44014c5380b6 0xb041504c558c5e 0x311e0cd8c4698af 0xcc262cc2c10be5) (w 0x9e262dc24d057a 0x4d262ec5a101ae 0xe4c3fb4c5f8966 0x318e06a847898c3)) (q (w 0x319623a8383144d 0x240a633c0550469 0x33c13c4c698962 0x4aa635c2a70542) (w 0x8e2636c03701f2 0x11544b54c6798ce 0x25ae2f988fb0bda 0xa8257dc60b15f5))) (q (q (w 0x8e2637cc6b05ca 0x31ce0f48c7183c6 0x294263ac51f11f5 0xe0c2f94c77830a) (w 0x72c26c4c7988ea 0xbd41018b9a98f7 0xc441964c7d85e6 0xff43af4c7f859a)) (q (w 0x1440354c818ed2 0x32160c9817c9907 0xb72643c13102f9 0x1d7a644c3070262) (w 0x1dc3254c8b80fe 0x15b44304c8d8d1a 0xbfc0cb8320991f 0x13861a184e09923)))) (q (q (q (w 0x2d0a510c3411441 0x182c10c4b438112 0x2da63058b688433 0x2de24afc4c512bd) (w 0xcfc5a34c93834a 0x44e1a08112968f 0x299263fc1a118fd 0x183c52d4a65898a)) (q (w 0x2a5e3188a9694b7 0x25922d1c60d0b45 0x13145c64965898a 0x2e9e2628ba6971b) (w 0x246a596c62b1659 0x3fc606491b8c5a 0x19ce2628672981b 0x2d52517c4c5145d))) (q (q (w 0x18e432e4b558c56 0x31e62498c78992b 0x1a6242ac00b10a9 0x131436346998672) (w 0x2c562628b148d8f 0x31425dbc341176d 0x18ac4c74c9783c6 0x326e31686129933)) (q (w 0x2b22563c62b158d 0x182c4fa4ac98c72 0x3276318861693eb 0x70258fc00b163d) (w 0x15ac57a41c1835e 0x29ae2b08a6a993f 0x252650c635099d 0xe92049c093000e))))))) (q (q (q (q (q (q (w 0x2562a1854500ba 0x1d322a2c5fb15cd 0x124c517474d898a 0x28ae0068a2a95cf) (w 0x2eda5d9c63b1765 0x17dc64c4bb788c2 0x26ae2b589aa9933 0x29b2556c5651559)) (q (w 0x131458f4ca38336 0x29ae2fc8a6a963f 0x213a41bc5cd106d 0x18742bb484f8c76) (w 0x2cde31e8b368aef 0x2bb2491c63d1245 0x74c5864aed8046 0x329e1868c9c994b))) (q (q (w 0x32a63e583ff0dc5 0x32ae36183ff0e21 0x8da656cc390469 0xdbc23e4caf8a82) (w 0x32ce06a85b29963 0x2b3265acc35054d 0x14f42704cb780b2 0x32e60ee8c6a8a7b)) (q (w 0x2a9a65dc5110bd9 0xa8265ec5850796 0x71c6334cbf838e 0x330e0e382349983) (w 0x147c662c9bd18b1 0x252612d8948998f 0x161a664c0fb0545 0x18341784ccb8a6e)))) (q (q (q (w 0x333e1378bee999b 0x33465f781cf09b1 0x2b92637cc6f0c51 0x113c2e14cd383ba) (w 0x1ff42db87f899ab 0x1c7c25a87d699af 0x336e5e0871899b3 0xcaa33ec65f0cf9)) (q (w 0x337e1658cdd849a 0x2e0a5c9c4591725 0x16ea670c60f040a 0x338e1a1833f0696) (w 0x192a672c4b11235 0x2c242a44ce781d2 0x33361378ccc9613 0xa9a674c1a3065d))) (q (q (w 0xa4151402b8056 0x258a675c26f15ca 0x11e423f88a90702 0x33b61b6850292c7) (w 0x9bc2e14cef89b2 0x2bbe577859299e3 0xa82679c0fd0545 0x73c1534cf583aa)) (q (w 0x33e6171832a99ef 0x2ace2528ab30c2d 0x17ca67dc24d1701 0x33f62f689a5934a) (w 0x140a67fc2cb0a32 0x11a423985f303be 0x16dc6534d018a22 0x34160e382a69a07))))) (q (q (q (q (w 0x13143de4d078586 0x96c0e482349a13 0x1f040df875e9a17 0x15c42b687e69a1b) (w 0x344609887129a1f 0x14c2689c17d10b6 0x345630381f90ada 0x23da68bc60705bd)) (q (w 0x4fc68848f78c06 0x34661c981789a23 0xa5268dc5d10fd5 0x1d9a68ec2650b9e) (w 0x133268fc75703f2 0x1340344d218c6a 0xa4a691c17302da 0x4cc38542938b9e))) (q (q (w 0x1d9c57a875e9a4b 0x1c2c0388b8a95eb 0x34a603882269a4f 0x2d424fbc9f70df5) (w 0x1c46424b5180e2 0x15b40fc8d28990b 0x34b620b858a9a57 0x34be00780110299)) (q (w 0x8a411280431741 0x34ce0ee823a9a63 0xc7a22ac4550b89 0x157a69ac2af031a) (w 0x3e40094d378796 0x14644b64d3981ea 0x15cc03f82289a77 0x34fe038817e9a7b)))) (q (q (q (w 0x1e5a588c5b51621 0x1f9a402c957100a 0x8a46478767037e 0x1fdc35f879492af) (w 0x15cc2b687c29a83 0x2bc0f380aa9a87 0x351e129832e9a8b 0xd0c1a0834d1385)) (q (w 0x352e13785ae9a93 0x186c17d82b70639 0x353e255816e9a9b 0x1a2a6a8c06d10b5) (w 0xc245544d53896e 0x8e404288629553 0x12dc3464d5598ce 0x121c4f94d578972))) (q (q (w 0x354e25c8d5293e7 0x1a2a6acc58f18d5 0xe3c0bc4d5b8906 0x357e155884e9abb) (w 0x23ba6b0c06d07e1 0x81c11b48ef810e 0x8da6b2c9351ac7 0x2345b74d678116)) (q (w 0x175e2eb831e9ad3 0x175e2eb861f0c2d 0x2a5a6b5c13b0c7d 0x72c6274d6d847a) (w 0xc7a6b7c4db189f 0x15226b8c3010c62 0xb726b9c5590736 0x8f411b4d75827e)))))) (q (q (q (q (q (w 0xac46b84d7783e6 0xa3e14782dc9af3 0x2e026bdc06d0471 0x18b460e4c399872) (w 0x35f60de870e983b 0xc7a6bfc0ef0c7d 0x2aac1aa4d818516 0x268420c841b0932)) (q (w 0x36161bc86829b07 0x1892644c5fd1911 0x18f4648428f851e 0x203c5da83ee9923) (w 0x361e2b88624976b 0x90c54b4d898ba2 0x89414682da9b17 0x363603f8226851b))) (q (q (w 0x13bc27a837709c9 0x13961cd83ee86ef 0xa3618085fd0519 0x162447283c706a9) (w 0x2b463058ad089eb 0x34b2143c28702fd 0x4dc6b54d8f84be 0x35fe0768d7e9ad7)) (q (w 0x13221bbc33b06ed 0x1fc1154d91890e 0x1ec03b86489b27 0x365e06b82749b2b) (w 0x2aca27ac45309e9 0x2ace2fe84b1027e 0x2cb26ccc63d0d4d 0x175c3124d9b8962)))) (q (q (q (w 0x366e1808d9a9b3b 0x17f409f814b1565 0x1984351848c8297 0x1a8e15586a68cc3) (w 0x2192559c4191895 0xb6e16f82db0182 0x2e8c1508c67185d 0x319c618486583aa)) (q (w 0x35aa618c1c7185f 0x312e0bf817d003a 0x8d26cfc6070c49 0x7b45204927924e) (w 0x36860f685869483 0x31aa6d1c07f10b5 0x1d41134da5838e 0x25ae4b585869b4f))) (q (q (w 0x216642c88dd0fcd 0x1f1a6d4c2b1063d 0x1f426d5c7f30ad6 0x1e726d6c5f90bf6) (w 0x17dc3ea4bd197a2 0x9ae54d826a9b5f 0x2a6e40184b10fad 0x36c6401886b0fad)) (q (w 0x24e26d9c86b0ec1 0x211c1134db58482 0x6f411148478642 0x39417a82a703e6) (w 0x5f40bf82f9025e 0x30ba111c6270642 0x293a6dbc00b03a6 0xc5c1794a4f8406))))) (q (q (q (q (w 0x191432c81409b73 0x19663248b5c8283 0x8e241bc8370fe9 0x147c3b44dbb811a) (w 0x87c11c80309b7b 0x87e11e806d037a 0x3060d980c104d5 0xc820d9c51f0b15)) (q (w 0x234614426b8482 0x36ce2408db29853 0x251233ec67d061d 0x17ec30b4dbf8116) (w 0x36ba6e1c4b11b83 0x32543f84daf8bf6 0x371e28f896a9b8b 0x1f026e4c5b51939))) (q (q (w 0x1b226e5c7c50a22 0x32a42664dcd97e6 0x374660984cc9b9f 0x8aa615c24f1855) (w 0x18043ec4dd3808e 0x17ec3c74dd59002 0x37665f2817e9baf 0x164a6edc08d0475)) (q (w 0x15843e945298a52 0x15ac2b087c49bbb 0x378612d8dc69bbf 0x2fec36983fd0db9) (w 0x37566d78dd497f7 0x15cc6f1c5710f81 0x229631388a49bcb 0xbca6f3c5190a05)))) (q (q (q (w 0x37a6313816302b2 0x378a6f5c45919e1 0x1ef26f1c6251376 0x132c26784b107fe) (w 0x37be1ff89889bdb 0x37c628f825d0b15 0x2a043754df3882e 0x25643774a819252)) (q (w 0x1cb40a049299252 0x93c0e3823892b3 0x71c51982389beb 0xec16781289bef) (w 0x180430287f29bf3 0x212e425858a9bf7 0x205249bc571126d 0x35fc4504dfd8556))) (q (q (w 0x2e2c21e83ad00ee 0x132c1bc84a5094e 0x4cc259817b099a 0xeb403d8c8c9bff) (w 0x129c5c5842b087a 0x13342658379094a 0x323630081330966 0x380607886430ca5)) (q (w 0x37f61208dfd0445 0x87e49c821f02fd 0x83a701c2c30545 0x381631382f1114a) (w 0x1332703cbfb099d 0x12ac5014e0997f6 0x369e1208da69c17 0x38363e48db50da5)))))))) (q (q (q (q (q (q (q (w 0x383e2b985670f89 0x162a10fc21f052d 0xfd44134e118a42 0x1d7c5ef87c09c27) (w 0x17ec6534e158f96 0x34243e5878d0e22 0x307449b8dca994f 0x1d7c3c686d30482)) (q (w 0x372e5e38d090f96 0x385e3fe84b10fa5 0x386637184b10da9 0x1c6c70dc07f1715) (w 0x387e64a8e1d8fa6 0x1c3253ac45d14e9 0x1e3c5f28e219716 0x1c6c18687fc9c47))) (q (q (w 0x1da41458a789c4b 0x325428f87fd0fa6 0x389e018857302fe 0x147c01888050645) (w 0xc46e58bc71c4e 0x38a60c18b129c4f 0x38a417a82f904d5 0x90453f81830c4e)) (q (w 0x15cc5e38e271c32 0xc40c1887f1b96 0x1e3c6f786cc84d7 0x21fc6e5826b0f3a) (w 0x131416780310306 0xa1c114426b9306 0x15cc143c241102a 0x17bc2da8ca69b97)))) (q (q (q (w 0x11ea653c497059e 0x147c70f4def86de 0x304c65382cf10fe 0x60c135819f194f) (w 0x1e32135c031098a 0x2d72706c75f1c1a 0x24e424183090d16 0x1b54158886b0d4e)) (q (w 0x1b3c36286d70dc2 0x1a2e1ff83f907ee 0x1332367c5cb14f1 0x1b8a345cdcd0d16) (w 0x1a2c401876f1b6a 0x1b5e4578a788d17 0x1d826e6c79d0f1e 0x36d625887d71b6a))) (q (q (w 0x38646da82870edd 0x38342b98dcd0d16 0x1a2e4c18183178e 0x1c44478c2b111e1) (w 0x1f2c3af878d0f92 0x1f5c47887129b6b 0x1cdc6ff871e91e3 0x1b3c2fd87b50fc6)) (q (w 0x3672367c57311e2 0x1db42fd88f1861a 0x15cc36787610e12 0x1f645c587208d9f) (w 0x37fa367c07f0d9e 0x1e3c38687590bf6 0x1e4439487890f3a 0x260c6098db50d9e))))) (q (q (q (q (w 0x9ac345819f0d9f 0x9ae01884c50306 0xf4233ec2170cf9 0xadc33e43d18f9a) (w 0x90440a8321044e 0x1a2e25083da8cfb 0x1e2638f8b8b0fad 0x3ec6dac1e3054d)) (q (w 0x37fe163887f1b9b 0x36d443f4e0d84d6 0x387e5c782a69b6b 0x88e19182ab0445) (w 0x189c13784db17dd 0x2f1c6fe86d29c4f 0x38ae6fe86e09c53 0x2eea111cbc70445))) (q (q (w 0x2eee666897b03e6 0xbe45dd898f0dbd 0x1b5437185fb1b3a 0x2f1c07d82230482) (w 0x3862111c0310ae6 0xc45e382231bfa 0x263e1ff8d208447 0x2f1c71482231c55)) (q (w 0x3ec5dd4dfd8062 0x9ac0c18dfc9777 0x37f62628e0d1176 0x1e3c714c1831311) (w 0x1e3436683ff0f3a 0x383445d84c51bfa 0x389c56387c69bfb 0x36746a185710f82)))) (q (q (q (w 0x1c443e5830d0bf6 0x2b1e60987c91a12 0x2eec66482f91609 0x23c43ec4bbb84de) (w 0x171c53c48f18e26 0x15cc6ce830d0e3a 0x1c8464688009c5b 0x38b43dc87e50e72)) (q (w 0x2eec6ea857311e2 0x304c45d807f0f12 0x1e2645d8ac70ae6 0x23c60f9801b0455) (w 0xb0c12e88db054d 0x13140c1878891b7 0x67c1358e0d0062 0x37f40cf8e231bfa))) (q (q (w 0x9ae0c184c50062 0x387a3c4c85b0f0d 0x1f525ddc17f01ca 0x360c3e34c8d90b6) (w 0x17f43ec4dfd8f82 0x38b60e78c6a9c1b 0x2a5a717c8c30c49 0x216a718c85b0442)) (q (w 0xc0454b82df043a 0x2d5a10ec609027e 0x89a719c17d1ad6 0x17ca16ac17d05aa) (w 0x18f46e54e358a3e 0x3ec1638e1e9b97 0x9042b98dcb0eae 0x38a271bc4c50eee)))))) (q (q (q (q (q (w 0x38dc3c2867d0c7a 0x1de4365857307fe 0x60c393877b0eee 0x6ac0a784c5178e) (w 0x2174684467d8c7a 0x1b4a71bc5731c53 0x13145e3875f050e 0x2a5c3ec42878c7a)) (q (w 0x368c3b04e398482 0x368c36a4dcb9b96 0x38dc1438dcb1c77 0x36d2143c4c5178e) (w 0x37fc1434db5858e 0xaac15342878062 0x2f1c7144dcb837a 0x368c71c4e29898a))) (q (q (w 0x8a46e583229c6f 0x38a471b8e3a9b97 0x9ac01881830cfa 0x1de470d870a8cfb) (w 0x38c43e54e298eee 0x38c626285731a12 0x111c05b83b51b09 0x54c40c84cd0996)) (q (w 0x1c4417f84b302a2 0x1cac3df8d0917aa 0x1ec03f80770f3e 0x2de689863d098a) (w 0x54638485cb0e3d 0x54e26583911ab5 0xe4615582611991 0xc40c180b71c51)))) (q (q (q (w 0x19f40cf84c504d6 0x2f9442d878e816f 0x131405b83b58ee2 0x2de0c1826b0062) (w 0x1dba135c5110be5 0x17ec37144478bf6 0x18f4190467d8daa 0x2b3a6adc19517ab)) (q (w 0x2b3e30986170766 0x13ee1a1833d09f5 0x200a6c2c19502fd 0x18f410f4e298bf6) (w 0xeb4253421f832a 0x5f271bc4af099a 0xc245ae8e3996b2 0x211e31388469c77))) (q (q (w 0x37ec3e885ff0fa9 0x38f601d80a89bf7 0x189c1798a5b10c5 0x1c004814c9c7f) (w 0x204c26d88e89c83 0x391654b87fc9c87 0x5aa723c13f0ead 0x362c3e24e4980ce)) (q (w 0x39361208d2a9c97 0x349e3658d270ef1 0x87a727c6091c19 0x4fc3eb421f8562) (w 0x2f3410f87c89ca3 0x24b43fa421f832a 0xb560ca82d4925b 0x383c28882cf10fd))))) (q (q (q (q (w 0xc42b985710f82 0x65471d4e53898a 0x361407787cb1c77 0xac418f83230442) (w 0x34240ca863d0ebe 0x1f243df872b0f3e 0x23526c2c573098a 0xc8c15588e301ee)) (q (w 0x350c31e8ac714b6 0x15cc26285710f82 0x65431e894f0062 0xc1338592929f) (w 0x2d5c33a85b71c76 0x16dc33184d5113e 0x12c45aa87c716ae 0x253c11087cb1c4e))) (q (q (w 0x394c3e48d850506 0x1e7c39587bf0f82 0x15c42b68d431a12 0xc431086230ae6) (w 0xb4c26281950c7a 0x131453c87ca8007 0x2d640bd42219a12 0xa2c0dd822900f6)) (q (w 0x1cac3cf81950512 0x13143af8d090f7e 0xc2c18482210646 0x65431e80310f96) (w 0x18f41908003098a 0x17ec3e54221832a 0x17442e78dfc84cf 0x1f143698c430f42)))) (q (q (q (w 0x88411e82430482 0x99c00180310ebe 0x8866ff84c51a12 0x18f40be812f108d) (w 0xa2469e4663832a 0x65433ac63d0646 0x227e03f8662908f 0xdcc1ae494f8062)) (q (w 0x8ac1ef83db037e 0x256434881f30092 0xbe41868aa905ea 0x1cb43e682d30c4e) (w 0x360a1b9c12f0f46 0x1f54348ca3f0686 0x310c2e885cf0f9e 0xc3b087d30daa))) (q (q (w 0x1eb432c4959892e 0x35fa32cc2430fbe 0x2d5c0bf817d027a 0x4bc48582f48f5b) (w 0x189c0bf817d0522 0xbe403f8c43032a 0x2d6447882f48523 0x2d740bf817d025e)) (q (w 0x1d8c392875b11e3 0x189c17c83090522 0x5fa148c07f032a 0x1fc0ca863d1b02) (w 0xaac6de887e9217 0x310c148890b063e 0xa4612181950c7a 0x133245ac8b50b15))))))) (q (q (q (q (q (q (w 0x22d43fe468b8d16 0x1d6c70048b5847a 0x6bc00d88b5037e 0x189c17a81f30456) (w 0x21fa45ac12f0206 0xbe435382ab15f2 0x4e434583f5116a 0x5fc072817d027a)) (q (w 0x1fc24b81950c7a 0x256414880310486 0x253c1208243047a 0xc405b80030442) (w 0x6fc6e98140816f 0x5040a78ca68283 0x5fc0be80ed01de 0x36bc3e885230f9e))) (q (q (w 0xb4c26281950bf2 0x1cb405b807f092e 0xc11087610f46 0xdda0a0c7d90062) (w 0x3bc5ac86ad0d62 0x1fbc0df817f02fa 0x1ee46ea87f70a46 0x90c24b876f0e72)) (q (w 0x18142fd861f0062 0x253c05b81410c02 0x88403f8003032a 0x38e205bcdff0062) (w 0x5060ca821f01de 0x1ed40ca83090f59 0x1f2403f87370fc6 0x504145817e8443)))) (q (q (q (w 0x88418f82ad16ba 0x1f8c3da81950c7a 0x8863e4807f0e6e 0x200a148c5150b15) (w 0x1f5c001889f0442 0x1db401884c50f92 0x227c3e44221816e 0xfd446d4377898a)) (q (w 0x65431e817d0d16 0x1fec07d87d70a47 0x1fc71583770486 0x65431e84c50f92) (w 0x2dc01880030442 0x8862e58c42816f 0x171c3e3437784ce 0x99e1338d088d17))) (q (q (w 0xb0c59946ad898a 0x1eb61378e028d63 0x3ec26285c70f8e 0xddc3af86ad1886) (w 0x1f621bbc4c51a12 0x3b4077817d06e6 0x65431e86a7043e 0x1d84018807f098a)) (q (w 0xddc3b082b10b96 0x87e00180b70ba6 0x90c32c8b550ff9 0x1fa426d8ba886e7) (w 0x1aa411581bd037e 0x4bc17a8b7b03e6 0x1fc43fc8a5b02fa 0x1fc0ca86271c3a))))) (q (q (q (q (w 0x1454676465985f2 0x8ac0de81bf0fde 0x4bc17a8e3f03e6 0x37543fb8d4902fa) (w 0x13140ca86270d9e 0x17ec17c807f0ba6 0x181430086590c0a 0x87c4a782430442)) (q (w 0xc05b803106ee 0xf7c4f981528cb3 0x189c18488f082a7 0x1dbc17c807f032a) (w 0x19643ad87250ec6 0x2dc1bb821f129e 0x36a232cc0310006 0x227e0ca86cf8c7a))) (q (q (w 0x3672329c65301e1 0x1dbc45ac63d0962 0x87c32c889f032a 0x227c2238003016e) (w 0x87e05b821f0cb2 0x19543ec83090cbd 0x7cc115801b01e2 0x5f409780bb05ea)) (q (w 0x189c3318bcd047e 0xa0c03f81950206 0x111e39687cd05f2 0x8ac00d852306e5) (w 0x4f409c82f503e6 0x189c5e6817d025e 0x1314111807f032a 0x65431e84470cc6)))) (q (q (q (w 0xc403f80fb05f2 0x1b1429187328447 0x198c12182410446 0xc407d807f088e) (w 0x171c3d687d48447 0x2dc10f80fb1886 0x1eb46ea43738006 0xdce10f837301f6)) (q (w 0x111e31e89bb06ed 0x148e07d87ad1001 0x65445a84470b8e 0xc41bb821f0446) (w 0xe1b98003016e 0xc2fd86010a45 0x1dda001c21f06e6 0x65401885731c62))) (q (q (w 0x3bc71940b7898a 0x1fc0ca8bcd05aa 0x1de4018821f85f6 0x1e8c39687cd1a12) (w 0x1444351887e8447 0x2d2c6c487d30f9e 0x65431e80310446 0x37fc3bc87611c1a)) (q (w 0x191a111c0b70fae 0xb560ca817b1afe 0x1efc395879f00ee 0xc417e82fb10ba) (w 0x20621b9c13f0ebe 0x18240ca863d051e 0x1ddc3af8373027e 0xa1c365428f898a)))))) (q (q (q (q (q (w 0x1a443c04287832a 0xa1c6d1877d0f06 0x173c11e82430482 0x65401888470ba2) (w 0x368c3ab4287892e 0x654621828706e7 0xc05b8223051e 0x368c3c242878062)) (q (w 0x88c1478195050e 0x2de0188003016e 0x1f22143c609110d 0x2dc6ff87851b46) (w 0x6540188223050e 0x1a9a05bc003098a 0x1d842b982b1043e 0x34243e6872d0f46))) (q (q (w 0x50210fc63d0ef2 0x24e416a8b5d00ee 0x4fc17e82fb0b96 0x1e7c39587bf0ebe) (w 0x13140ca863d0eee 0x1d5a0a0c21f0ba6 0x88e6d185730442 0x50610f81950282)) (q (w 0x18f43af82b10d4d 0x65410f81410446 0x87c0184141898a 0x5060188141050e) (w 0xf7210fc3010fb1 0x36746ab83f91896 0x1fc2b981950c7a 0xadc5ab864d0fb2)))) (q (q (q (w 0x1cb43d18d5b047e 0xc7c684821f0f9a 0x65431e8779043e 0x15cc5698bba8447) (w 0x654143c63d00fe 0x54a147c4c50eee 0x5f40bf8b59003a 0x18f4258830916ba)) (q (w 0x1e1c03f8573032a 0x1dcc3bd8777051e 0x50411184c50e4e 0x13143e541538062) (w 0x6540a98da30602 0xc400180b70446 0x15cc45a878682a7 0x88c26281950eee))) (q (q (w 0xe4416e428f8062 0xa3c09f863d0d4e 0x504018822302a6 0x222205bc003016e) (w 0xc05b81419c9e 0x229453880128007 0x54e0fc8868816f 0x1d2a111c0610155)) (q (w 0x33c42f7428f892e 0xdde1fa8c9e85ab 0xe460f681df09f9 0xa9a223c62716ed) (w 0x153c64d4523977a 0x197e1fc8d908cb3 0x198e2538abb0949 0x295a348c2cf1c69))))) (q (q (q (q (w 0x12c43f746a38ab2 0x1ff42fc87f08d4f 0x1f6430287f68d8b 0x350c31247739b5a) (w 0x1ff42fd87d28f5b 0x1f0c2a787c4908f 0x1d7c15887c890d3 0x22262598c94910f)) (q (w 0x1f42452c1970e21 0x16b245ac7f70962 0x236e31385ab1b2e 0xd0c007833f1755) (w 0x242e466862491e3 0x1e724a7ca790f39 0x36243c949598bf6 0x375c3ce4a578eb2))) (q (q (w 0xc39f8a5714b7 0x22bc3124a579306 0x17e42b6828f14e3 0x1cfc3ca8a570f3a) (w 0x125c51f428f8006 0x2b043cc4abb94ae 0xa3c52b8abb09b6 0x2b1e00188cd0eb2)) (q (w 0x1e6456386010f1d 0xa3c52b8abb09b6 0x22bc485428f8006 0x1314001828f14b6) (w 0x15c434a428f9306 0x295e562878e9217 0xa3a52dc59f0bd9 0x242c3c94abb9bfe)))) (q (q (q (w 0x1e6c3c789590e7e 0x1c324acc0031576 0x6246434ac78312 0x294e0fc8a529667) (w 0x1c324acc98312b1 0x294c3b84b778966 0x12cc4d34ba984de 0x184c294822a934f)) (q (w 0x1e6c3cc88ad0b6e 0x6f45d485f90ada 0x17e466482a704c2 0x12c4161878f01f6) (w 0x22ec1478be50f1e 0x1e543ce873f1576 0x295a294c4c50006 0x22b43cc88cd1176))) (q (q (w 0x1dc252bc0031576 0xe3c4db4ba98c06 0xb82625cad1177b 0x98409f8c4b03e6) (w 0x389c5f785fb0ee2 0x295c26d878f0f3a 0x2aec4ac828f0c4e 0x223a001c0030a52)) (q (w 0x1314001428f828a 0x173c2e687648007 0x14a468d876a8a53 0x17dc2ff87f692b3) (w 0x2aee53c876e94af 0x312e0d082c90659 0xb3443f4c9f8622 0x33b66a18e2e994f)))))))))) (q (q (q (q (q (q (w 0x1f0c38c807f1665 0x6246894b338efe 0x189268dc71300fe 0x346c3de4d3d90be) (w 0x172c3b04d1b8ef2 0x5445c58d5b8fae 0x360e5e387ad1b03 0x1b0a6c2c1dd09f9)) (q (w 0x1f5a361c1890326 0x126a6c4c7f50c0a 0x220c0014d9184b6 0x367600182c91b2f) (w 0x367416681a11255 0x230c6c14da98006 0x60c0d081a51b52 0x360e01880031b3a))) (q (q (w 0x1c8437181311359 0x36440c181a1034a 0x18bc62a87870f96 0x1b2a6c1c0031b06) (w 0x1ae40014d918326 0x18e431787fc9b3b 0x11cc233812a9b53 0x33b46d6c85f0a06)) (q (w 0x36a40f381e903ba 0x7e43f84ced942e 0x323c36d4daf8f02 0xb246764dd78d96) (w 0x37f618a832e99db 0xc40018d9d19d9 0x36a46e84ced9b06 0x6840d28d9d97f6)))) (q (q (q (w 0xc6c18ced0306 0xc4412d832e99db 0x380612d8a169b07 0x217c701c7730c49) (w 0x383662a88fb0a2a 0x38763b785cb1005 0xc12d8c751c19 0x1892706c0311a86)) (q (w 0x2f1c5c54e279b52 0x5446ad818904b2 0x1dcc1648a011c4e 0x383435c8d43142e) (w 0x1ae6001803119da 0x6840d28bfb1ba1 0x38346d486b90306 0x1d2466446b98006))) (q (q (w 0x3ec70f474981f6 0x38360d28b0699db 0xcac70fc1a10629 0xc35c82bf0662) (w 0x2f1c6a18cec9c4f 0x3834713823d0062 0x33b600186b9057e 0xa706c07f0eed)) (q (w 0x276c6eb4e279926 0x77415380e5178e 0xc40d08331047a 0x2ec43c04dd7857e) (w 0xa9c0de890d1763 0x2f1c5dd8bc715ba 0x375c3618b331a86 0x389c00186b9057e))))) (q (q (q (q (w 0xa9a599c03119da 0x373447d4bbb81f6 0xc35c825b057e 0x37362e687e699db) (w 0x280464986c31b39 0x1ae45998ced057e 0x2e2c65546b98006 0x1b0c5e384cd1a36)) (q (w 0x2e2c3bc4b339826 0x36b43124cab8e16 0x79c0f481dd10fe 0xc470783310282) (w 0x33b66cb8da90006 0xc40d281a11665 0x1c82599c00319da 0x2ccc3178787190e))) (q (q (w 0x6945e381a10306 0x2cce001803119da 0x33b630185fd1001 0x33b43c385f70f05) (w 0xc1648b3299db 0x1d5c2e587849667 0xc440d0832e9a37 0x367624b86909b2f)) (q (w 0x1f2a6d6c4dd1bc5 0x153431285730c32 0x2f1c6098d811b5a 0x17ec36a4d8198aa) (w 0x99c2668ca907fe 0x31540c18c931826 0x36041988d971b3a 0x367417c81831926)))) (q (q (q (w 0xb241988d970656 0x2ccc001803104b6 0x2fec36184cc84cf 0xb245008da91b03) (w 0x28041338c131926 0x99e59980030592 0xa9c0ee8e1f0661 0xc13382bf01f6)) (q (w 0xcac0ee8bba9667 0x99c15f8b331b5b 0xd443a44b338006 0x162c19f8825172e) (w 0xb8c5f1854b1786 0x78c0f084df0656 0xa9c4f1826f03ba 0x324c31380fb1992))) (q (q (w 0x99c59982bf1402 0x1b82001c0030d72 0x131400142679a56 0x1ae60c98d3e8007) (w 0x1bba3a4c1931031 0x1bb2599c195031e 0x2e5e37986f51b46 0x2f0e3b485cb0ff5)) (q (w 0x375e37585d10df1 0x378e3b086090ead 0x387e0c781890dc9 0x1f225ebcbd702f5) (w 0x300a713c6f30916 0x3004713807f1716 0x2e263028b889803 0x38ae3eb813f0f09)))))) (w 0x368c717c48b0f09 0x2e5e6018e27172e 0xffc370848b0d81 0x38c626584cd1c4e)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14966702233),(2,14794586003383372562438),(18,127008760782983),(21,896317493198766215),(24,1425454),(31,954875284208885897),(73,113261375783055),(74,9224435015574619799756),(91,552179897360348958132444479634),(96,282270278373146871828672757766),(97,576529479498580071),(99,8117414157133615882380),(123,1040432681274515591),(137,121510196502728),(154,414381199000559645),(160,1523835),(164,12483526811),(165,75566829420063624148779067),(168,1116992773615968284),(169,3732416490002582071047462683279407),(188,50583642390587),(204,62128312754193),(217,136905372598448),(221,1819509228529090594),(224,2089335797133173826439968242941962),(225,1324087980348203014),(226,1324114369164140550),(232,16309379294),(254,10994520702001000833034),(255,262473513392659557448776171530),(256,10994736881380184383498),(268,1094504467595583690),(270,4612095881731566329888),(271,49482385825851),(272,549505682375188535),(273,62870046285209169762017416),(293,277328793864097632646026510352),(307,74958714018891020299010095),(308,11289920813158069854226),(309,1121528813870317752),(320,1427417854162581457445396562946634865632149570),(323,6751864151085607673888),(326,2535595863433667105373334754680874),(327,58035339130936131205513280),(328,132506654998704),(329,517946396499173414),(362,75263602219316446341030067),(365,2474736252199820223822533891555370),(409,88519276724304),(413,194621209395299),(419,14794739153262386675778),(430,1468229558448218118),(432,1121523315976560841),(439,1035941177416278150),(441,56221765636794087324901408),(443,941311152100073486),(452,999917877821104281),(453,1094503917571219657),(456,15503999161),(458,2028466290842674116885172300431366),(459,262466865186225991416331452422),(460,817073675299505495314382028870),(465,128656686547147),(466,113263389532298),(467,128656552321162),(468,128656686538890),(474,7600923351755667136544),(475,4501501008774590865485),(488,307037240588872625725987373084),(521,132506856325323),(528,131955422773392),(529,959381633421082768),(534,1522266157712302098),(535,1522279351851835410),(540,133055135768722),(546,8670969628123867496587),(547,8670987650768647307402),(554,16645005529),(559,73752592536779443454320793),(571,8191300236812263563411),(588,1121515617918664857),(589,1121502421899804825),(606,1085496168627699915),(608,1810588),(609,576522880616235025),(618,194620672491619),(619,194621209362531),(620,15705358563),(622,132506990731457),(623,16242229475),(624,16242262243),(626,8670969628123868012686),(630,7342335626572550955106),(634,8892326058356624605360),(637,15571148995),(644,4612231017211802476632),(647,1094496769738727571),(649,132506655146185),(651,1121528813937426640),(654,1040455772629557383),(657,55617339886204340199088170),(660,126456051982451),(669,1130528314731618442),(670,138004951490731),(674,68725584314397),(680,10133700634),(681,174245343525708219894616942037241111740450),(683,123615579938415747535069194),(699,309521886523473356839325499480),(704,8892398111550401233038),(705,133055471313042),(712,37783433413511580656353362),(721,1094477525197996179),(733,8855495625551522644155),(735,122060086124691),(747,316950433453568352311151394848),(749,316950433490470847659435851833),(799,14351864145614343323654),(800,36876480744838482845556778),(801,14499438098204019736582),(802,14647012050793696149510),(803,1747451634491162658),(804,14942159955973048975366),(805,15089733908562725388294),(806,1842027226665943074),(807,3318025),(808,3186967),(809,14462490561363849658374),(811,3318039),(812,4612235521361185693788),(813,1769969632628015138),(814,576522880885055520),(815,576527278931566665),(816,297135835857880420980431011864),(817,20273059660440203512472248424417411078),(818,136903694680231),(819,3186983),(821,3350823),(822,3186987),(824,3350827),(825,118761216139399),(826,35968458011863079627120672),(830,9664684048),(831,3350845),(832,124804368777350),(833,2028448957264014187361744988487686),(834,3187015),(835,14647165200672710262850),(836,3318091),(837,1089984367642468430),(838,15052993570294320398402),(839,4206317070399232958482),(840,136905372663961),(841,1035908187906162790),(842,576527830633791591),(844,34458075586179676921987090),(846,1089951383434608754),(849,1085496716571312273),(851,126450683060315),(852,1080944184179867760),(853,702641815480746012),(854,14966284366),(856,7969817686545534206097),(857,1085473625686147217),(858,2271899778577775247328590166507564),(859,1116972981198831736),(860,3154296849),(861,1053922586415644778),(862,657604719695413264),(863,562985691509096496),(865,10470162465),(866,131957099815024),(867,1053969320358043852),(871,544971293066715168),(875,74960485185555172340490304),(899,127008090218643),(903,544971292731129894),(913,1818747),(925,119309226336310),(926,127558852591793),(928,8560118009300832690321),(929,127007485812883),(932,50031738667025),(933,136904701575321),(934,1094493470600011923),(935,1126036812349587669),(938,619043469044415206315850285190),(953,1917051),(964,837737706519003150),(982,8634004038396240904239),(1026,8855301942176215605295),(1027,508950743660183622),(1028,549710663938482543357311180874),(1029,126457662546031),(1030,121510599205058),(1031,999912930287362190),(1032,1121529913650503881),(1033,131956831797359),(1034,4722659247634904252433),(1035,1117019161626460249),(1036,50031738748950),(1037,1116994970222862358),(1038,1117024659184681049),(1039,8670969627573977489550),(1040,8670969627573977735313),(1041,1094503917638443206),(1042,119310703411353),(1043,5906235457),(1044,126456320278555),(1045,576525630872182843),(1046,1080990364070625361),(1047,12282380438),(1048,576527830432489575),(1049,5301813265),(1050,100615380738099),(1051,9150638973249540481127),(1052,119311240405195),(1053,67103389830416842886758542),(1054,954878033860771985),(1055,584374197285134641396436189324),(1056,7822351843989569159307),(1057,1058448728514674830),(1058,4058747597217511890986),(1059,16107135088),(1060,828762948495417479),(1061,8892375575407167733792),(1062,770176012641493030),(1063,508942495779250208),(1064,131951865233501),(1065,8855139778499468304443),(1066,999911280751091847),(1067,12483256427),(1068,131957100691567),(1069,50031738748942),(1070,50032141623310),(1071,136354878374007),(1072,4058765613815044628494),(1073,8965991420966902775942),(1074,8523269561548874842287),(1075,9261202387537900388491),(1076,8855491110951476633678),(1077,68725584363552),(1078,4169459592354651783206),(1079,132506722082992),(1080,36574359983911165934223398),(1081,72846340956976084891861126),(1082,30238717452302),(1083,3691192334),(1084,4722929468561154310176),(1085,68723839295544),(1086,1044962122311065775),(1087,136904768422041),(1088,851266649557827642),(1089,132504104665248),(1090,873801142584434822),(1091,9150512902143969075257),(1092,508956790973792285),(1093,80273610948698),(1094,80273610948732),(1095,864771402066083904),(1096,837749804301860922),(1097,247613398103517356856889933858),(1098,127007553347786),(1099,1117005969500332110),(1100,819735405792378934),(1101,1040432131183337622),(1102,136905573728409),(1103,66524816048183),(1104,14315123807345938333762),(1105,1080977173152391232),(1106,927827290380312609),(1107,1058448728581857446),(1108,14899765398),(1109,1062978718233223343),(1110,1117025761380720704),(1111,1116998272918937664),(1112,1085473625686343855),(1113,1121528814205984976),(1114,15704342621),(1115,1040453573673607310),(1116,999913480378720398),(1117,16644571265),(1118,132506654916783),(1119,66801121396443998319747208),(1120,67103057766500568564629638),(1121,15704998011),(1122,1044962120432017583),(1123,1040432130981970062),(1124,85766269542459),(1125,576529479699947630),(1126,927847088032440384),(1127,15503745190),(1128,783706608773414958),(1129,999881590447358086),(1130,927821796849270862),(1131,999917878827466899),(1132,115462613680263),(1133,9003105606939492958390),(1134,131957099716711),(1135,106115154436238),(1136,16644964481),(1137,842274297670213779),(1138,132505715417264),(1139,72543740508641409404895374),(1140,131957100232815),(1141,16108069073),(1142,131955691233424),(1143,8523395675534191108231),(1144,1126029112546640046),(1145,4501487472134567878682),(1146,4612167936026263920666),(1147,517946946456313882),(1148,6494024117452704669832),(1149,132506856521904),(1150,132506856136880),(1151,1035927975893524519),(1152,563016481592762393),(1153,38690238463189494776291420),(1154,7969930299079227023496),(1155,999912930018443345),(1156,38690238463185095320100893),(1157,576527830633734191),(1158,4058765613814977445902),(1159,12953551008),(1160,247607957051759257103510880262),(1161,8596759265629327753272),(1162,531455546046595097),(1163,55616491363022193669849224),(1164,38690238436167345779466269),(1165,563012083009683516),(1166,8191291231259122057351),(1167,37783433413511580656222258),(1168,53199193063047703353057306),(1169,75264524642036289949368352),(1170,60478441734161),(1171,52896777248792998891159584),(1172,1116998270905163831),(1173,1085473625552126108),(1174,9150639005139001606187),(1175,1085484072456282306),(1176,4058747597217444741134),(1177,1126029114626760843),(1178,1126029114626662539),(1179,463901001410535438),(1180,4722911454162376327200),(1181,96216797241383),(1182,1058448728581857422),(1183,36876591447815424003498039),(1184,531455546046693401),(1185,545000429789265945),(1186,11745443982),(1187,7785075503138874343474),(1188,132504104698039),(1189,7121163868116389822600),(1190,96218408689806),(1191,864756007023894592),(1192,72846340916443688849703106),(1193,1089984367642452046),(1194,1080959577744744497),(1195,579425458335296081058437914638),(1196,133056343490679),(1197,680108418610380838),(1198,999917878425231510),(1199,127007486197902),(1200,7084252354570109820987),(1201,999920627405652118),(1202,132505044336841),(1203,16175169744),(1204,62128312811537),(1205,9187564043773922443440),(1206,136904768684225),(1207,1121529363693240532),(1208,16712106200),(1209,136903694680241),(1210,1058442130840731787),(1211,1062978719843958971),(1212,684627416971264024),(1213,1094477526070509718),(1214,4169459582458442948622),(1215,9224466514380846350490),(1216,9039481125597648486460),(1217,1572993),(1218,133603213631638),(1219,1126033512673812693),(1220,576529477887721504),(1221,1094498968359362743),(1222,562985691509047322),(1223,544986137748570129),(1224,68727664984174),(1225,127007620407462),(1226,544971293066723360),(1227,15906717917),(1228,549504033309442113),(1229,132506990739649),(1230,62127709175822),(1231,563012083009732682),(1232,1121528813870252208),(1233,869298094524833945),(1234,1121531013631901880),(1235,58829979639837),(1236,1085496168627806416),(1237,4501487493027436552234),(1238,43432856993809),(1239,32437740740630),(1240,544997684231471129),(1241,16309272763),(1242,127007687565462),(1243,68725584248858),(1244,999913480378343563),(1245,576527830432210991),(1246,1121529363693248696),(1247,9224471048769685119159),(1248,1121528813870244045),(1249,9224489063168194805970),(1250,15503999183),(1251,15503999174),(1252,133606435250374),(1253,576529479565672539),(1254,9596829718),(1255,61057026490673648194666635),(1256,4722929499901061333083),(1257,16712098005),(1258,576529477887787040),(1259,50029926785046),(1260,43432856961041),(1261,1476534286),(1262,5301780497),(1263,128106058186928),(1264,576522880616620064),(1265,127005875183766),(1266,616559428347356915480281186364),(1267,15772401851),(1268,8966176068551893532811),(1269,106115221422225),(1270,132506655146150),(1271,132506655146167),(1272,616567892008640794358029500486),(1273,576527278059102240),(1274,73450951463264434129584322),(1275,70727768834181494295199776),(1276,549489738181656635),(1277,576529479699906651),(1278,4722929499350902825051),(1279,576529477686001693),(1280,869297544769020057),(1281,119305602301984),(1282,977397129965658290),(1283,74961592125354319019557047),(1284,114907555790880),(1285,576529479699906619),(1286,563010982424281168),(1287,136905574195384),(1288,576522880885129295),(1289,70374918914113),(1290,837769598262952107),(1291,106114684551321),(1292,122060287918215),(1293,576511335744413721),(1294,4612235507614068727858),(1295,999913480378728583),(1296,116009685147786),(1297,1040453574210011271),(1298,8191286724913869807751),(1299,69521425955102886645530818),(1300,9039481125597648617564),(1301,75566792792319196463841419),(1302,999917878424813703),(1303,133055404171465),(1304,1121530463808970968),(1305,100617193570454),(1306,100061799997494),(1307,792729752825897095),(1308,106115154460838),(1309,562999987106488352),(1310,950360688727310483),(1311,136904701657304),(1312,127008761127095),(1313,136904701657271),(1314,309521886523491371237633654873),(1315,1117006520397512823),(1316,563017029738184778),(1317,995380737988059218),(1318,544997684231462937),(1319,9224218816400803995787),(1320,30238717460505),(1321,4501487489176998133807),(1322,1121518915111280818),(1323,15704481907),(1324,70374918914073),(1325,9187573050975391776947),(1326,851278747542053002),(1327,495439944778072081),(1328,118761350283287),(1329,109408990912586),(1330,127008090243279),(1331,2048207),(1332,136904701657311),(1333,68727396507755),(1334,544971293066526745),(1335,4722659247085215547417),(1336,74960485185556822413393984),(1337,1121530462130938039),(1338,134702188167317),(1339,16645005533),(1340,68727396483163),(1341,4612167954171159003215),(1342,50583440990240),(1343,770176012641493006),(1344,1116992773347090489),(1345,576527830432440423),(1346,132506856325324),(1347,837771247530205330),(1348,576525630670856271),(1349,4501487489728901693519),(1350,1085489020191482032),(1351,128654538793115),(1352,14161469587),(1353,75566497644411818020651146),(1354,302090619030650835145106874395),(1355,562985691509030944),(1356,4501487489178541875226),(1357,16643981405),(1358,1126033512673747122),(1359,4612194984015730270287),(1360,9224430485583491883162),(1361,1089998118316605641),(1362,563016479981961241),(1363,1085496168627699916),(1364,15089999657227778498594),(1365,9187573055923462799573),(1366,62127709175825),(1367,74051429380895937810751580),(1368,128654538793103),(1369,1085484072456175761),(1370,9187564044875917402320),(1371,106115221422217),(1372,1040453573807358087),(1373,819720010750189622),(1374,1094507216374653129),(1375,4722929499351238410332),(1376,576527830231138359),(1377,596749969572003696644192960572),(1378,576525631207882843),(1379,105563585773601),(1380,67078129066063),(1381,122060287819799),(1382,7158129430352400441490),(1383,1427417854162500322854617336213607913999630402),(1384,1094503917571096746),(1385,833236304170188832),(1386,7785075503138941591602),(1387,9224466514930870706330),(1388,576525631207882811),(1389,481935193277063238),(1390,10133700622),(1391,579423041480217957366827696266),(1392,122060287426643),(1393,136903694680181),(1394,1094477526137757862),(1395,136905439699145),(1396,8191291231262544846987),(1397,66498742345056558871937164),(1398,122059884716167),(1399,616564264050608348550455377970),(1400,7785075497090016829519),(1401,1121529913113510099),(1402,579418204780378410877723262990),(1403,950326597759230026),(1404,8597155617033971507350),(1405,1121530463943221474),(1406,9224457533572756660429),(1407,67103352531541499904081991),(1408,127008761438419),(1409,1089993170111594694),(1410,833236304170287136),(1411,1085473625417711761),(1412,9224453029972793704618),(1413,1121502422705299632),(1414,8929061901822569136274),(1415,119305602203680),(1416,136901546647641),(1417,10402136078),(1418,127007485771918),(1419,842273746773524627),(1420,1121502422705299616),(1421,136903761952962),(1422,14563278913),(1423,113809520967815),(1424,1121529363693281496),(1425,9187568552323835470040),(1426,1121529364297220297),(1427,1121523865061171353),(1428,70428452388232080121061526),(1429,9224462011331243327658),(1430,563016481593065532),(1431,136904768684215),(1432,136904701575351),(1433,12886147105),(1434,409871000759697425),(1435,616566985867709920896671506464),(1436,127558852821199),(1437,12214575158),(1438,8191286724913869758603),(1439,4722875425365692776465),(1440,8670969628123868012742),(1441,932325396946477102),(1442,1121515066820583574),(1443,121510599155912),(1444,43433863675930),(1445,4722875425365692899360),(1446,67103352657658782212120602),(1447,75264524655613069059784898),(1448,50031738871825),(1449,15089733922307694616582),(1450,563016478237302816),(1451,117269494144196338226946082),(1452,14942272563556993163270),(1453,4722659249284574347289),(1454,122105197422654854925770786),(1455,576523981604839483),(1456,1085463728873414798),(1457,927841586246377526),(1458,1126033512673779925),(1459,9224430486133851676826),(1460,1094503917571219669),(1461,6863008500583537836054),(1462,8191286724913870004363),(1463,8633913992245169733770),(1464,1085463728604979342),(1465,127558852821167),(1466,70730351734181270345859210),(1467,864776896603971648),(1468,106113610752145),(1469,1094478076094660755),(1470,932341891634348177),(1471,8597119583838905966732),(1472,127005405601962),(1473,75565021909394468820607146),(1474,132505983910093),(1475,544755278406032920444406988938),(1476,481935743771074586),(1477,50029926785038),(1478,114363102011527),(1479,752161614132011022),(1480,8375371309098996416554),(1481,1121531013631811800),(1482,8191327255111224582282),(1483,74961001712418476714745888),(1484,8929224046804464746642),(1485,873796744135131270),(1486,75566829861463123251609746),(1487,8486502188486216564870),(1488,2028404386888390116771249403281414),(1489,1040432681274695830),(1490,83568924041249),(1491,117111881121927),(1492,864793391291850816),(1493,75566534713553545852207242),(1494,127008761307302),(1495,1089973376687194258),(1496,8855274904080005603375),(1497,4169256924873861890073),(1498,72543740526655808182812814),(1499,119311173279886),(1500,4501487472134567903279),(1501,101167352037529),(1502,111608819572762),(1503,1121528813870399654),(1504,36876591452328371157786674),(1505,1117024661198004336),(1506,563014832191553595),(1507,113259361722383),(1508,62128313196576),(1509,1080932637562568736),(1510,43433863675926),(1511,355814610286411801),(1512,105559022370848),(1513,12886081569),(1514,35738154827808),(1515,7600896313666167898134),(1516,7600761190284855459872),(1517,136905574121649),(1518,131950053392449),(1519,563010433473798199),(1520,62871743471229594778329103),(1521,1126031864010391722),(1522,927847080649941007),(1523,8929021365024385925136),(1524,38690238458685343916318749),(1525,508965587872505870),(1526,6936818044912077586578),(1527,1126036262593773746),(1528,864749957629435968),(1529,576511335140163601),(1530,563008783400951834),(1531,1094503917638443174),(1532,12416573610),(1533,131955220938833),(1534,10469744731),(1535,72542633271594239006277657),(1536,74961001577310487893631008),(1537,136349643128921),(1538,72542411910665354089005081),(1539,837755298839748666),(1540,66528036986897),(1541,73450730043775005798588550),(1542,100617260753031),(1543,8670987641421523443850),(1544,563017029738184730),(1545,1278045),(1546,85770497622048),(1547,6936818044912077586583),(1548,53198639723788536736989320),(1549,101716638163086),(1550,563012081935450129),(1551,9224430507025579335855),(1552,36876296268389995665547306),(1553,129205167136943),(1554,136902151110816),(1555,8191327261707488919698),(1556,1040445325188653191),(1557,11745239175),(1558,96768768532615),(1559,7158165463547868733606),(1560,873799495061995695),(1561,1062978720112394410),(1562,136905573728423),(1563,136905439510695),(1564,8634116660276386717862),(1565,128655344214191),(1566,134705611301043),(1567,65289410570967669760229521),(1568,1121528814205984944),(1569,67078129041473),(1570,1004422026264764582),(1571,35737819283481),(1572,7600707137191037755434),(1573,106115489833113),(1574,599232500440079157037668876488),(1575,136904701657263),(1576,128105386918038),(1577,111612913737874),(1578,2031745),(1579,1121502422369714342),(1580,1121523865061171383),(1581,106115154436256),(1582,134704335896755),(1583,50033282474013),(1584,1053910488633172043),(1585,999917874935152787),(1586,70428415494743934446977218),(1587,96768768655499),(1588,38690238463189494776291419),(1589,1089973376754573478),(1590,972878685320454279),(1591,8929224034708897587366),(1592,128104917229710),(1593,15637799054),(1594,136905372811440),(1595,30238516133913),(1596,1121518367100444856),(1597,128658095595687),(1598,619028659481759488027248484486),(1599,1121502422637977753),(1600,1080977172481056822),(1601,112163810410637),(1602,3154329617),(1603,32437740740622),(1604,68723436568605),(1605,927841582420713487),(1606,1089933785946128398),(1607,481917598943272974),(1608,35738087718941),(1609,12953264273),(1610,62128581632032),(1611,15637864598),(1612,68727597850734),(1613,4612235521361185701980),(1614,4612235521359776063548),(1615,106115422724249),(1616,66526359715872),(1617,66524816048153),(1618,73146875099735434166681735),(1619,136904768495769),(1620,113259362353233),(1621,837755296490455054),(1622,1053944579198673062),(1623,9261323982526869790862),(1624,69521425955100687219212422),(1625,9224466535820987424915),(1626,1121530459983372438),(1627,7158129430351393734795),(1628,1089973376754573489),(1629,1121530463808970936),(1630,1085496168627699853),(1631,101167352135855),(1632,100617126535307),(1633,100617126535338),(1634,9187568547373482705079),(1635,9187568552321285030071),(1636,101167352135833),(1637,8892389116999019921579),(1638,1094478076094898346),(1639,9224489063168194601143),(1640,75567014405478247950598311),(1641,1094477526137757873),(1642,16443654355),(1643,1090003059340124272),(1644,1116978477884440669),(1645,4746470121423339370177796216602652),(1646,106115490054319),(1647,136902151209135),(1648,8670843516337842946223),(1649,131957167513787),(1650,563012083009675324),(1651,123615100178949695544115210),(1652,869298093987963025),(1653,1094477526137757831),(1654,16241868923),(1655,1053969871388590215),(1656,1103498469489172659),(1657,101167352135827),(1658,1040432681274720431),(1659,127005942538390),(1660,7121285486749288890539),(1661,127006546452650),(1662,136905439903928),(1663,136905439895745),(1664,1121528813870375063),(1665,37783433413509929845137437),(1666,101167352111254),(1667,100617059246230),(1668,14966014030),(1669,1085473624813813895),(1670,8486430115490425069607),(1671,128658296397871),(1672,10469466139),(1673,85765866651662),(1674,486447588594638895),(1675,481918149437243418),(1676,481935743771074619),(1677,1116994974384054330),(1678,517946396499173398),(1679,8633913996085943459883),(1680,66526628151328),(1681,66498447197151379519078544),(1682,837755298705260571),(1683,6862891436130552897568),(1684,495422350444281873),(1685,481917598943272977),(1686,1085495067438088337),(1687,13087752347),(1688,149740858133950313615905943343618672705542),(1689,97318524502158),(1690,576496490458308633),(1691,16108069005),(1692,106662896787594),(1693,136904701575361),(1694,9150620988538381877358),(1695,25840670916625),(1696,8633940975902601445424),(1697,128656685785135),(1698,936836693155233932),(1699,869298093920878737),(1700,137455598461123),(1701,9224471048768611377335),(1702,4464648029931456340016),(1703,6936696433977169379421),(1704,78621188775968),(1705,14942425704639981224002),(1706,601697498894834647785387901073),(1707,15053106169082238533698),(1708,837770698042949747),(1709,136351656632410),(1710,111606604980283),(1711,833228057832972320),(1712,999913480378695695),(1713,1058442681200525451),(1714,9224430507023834407051),(1715,932341891634380939),(1716,70729798237268071574225031),(1717,14351864159359312551942),(1718,797205857883873312),(1719,1121529913650503855),(1720,562985691509096480),(1721,9224457533571481575594),(1722,549489186345279538),(1723,96216797290539),(1724,4612230989720387510304),(1725,96768768655375),(1726,752167662586880050),(1727,14351864157160289263626),(1728,8855364982675394789468),(1729,1085473625619038365),(1730,127558852821169),(1731,576527830432407599),(1732,136355146326136),(1733,4612194960923368480800),(1734,495439392941662250),(1735,1085495067438227601),(1736,102264245534753),(1737,495439392874512422),(1738,14942159963120948363279),(1739,869297544232149145),(1740,4362567736),(1741,4612231017210325770299),(1742,16712081561),(1743,576525630872313915),(1744,132506990354608),(1745,409871000759820320),(1746,1089973376754573487),(1747,4058639516323945988113),(1748,1966209),(1749,1089999766509469807),(1750,869298094525046937),(1751,8855491099955487432747),(1752,136347495628832),(1753,977381183086575648),(1754,136901479833750),(1755,828762948562706567),(1756,9224236830799514796186),(1757,932341891634348167),(1758,1121524412534620214),(1759,113811198918795),(1760,4722929496600915697724),(1761,576529479565533244),(1762,8855491055973680406560),(1763,1121528811387027632),(1764,9039467613147485446204),(1765,3712052378169726105789533627088910),(1766,1053968764628787306),(1767,7600707147091743047712),(1768,85770497556512),(1769,4058495386291120750603),(1770,1982587),(1771,1035927980054863896),(1772,7600923284684316868630),(1773,932341341542989959),(1774,131948845293658),(1775,131955220668523),(1776,1121528811387101368),(1777,102266796204086),(1778,126457662529583),(1779,136904701427878),(1780,8228243255208392794269),(1781,1103503417291497651),(1782,7600635087846021267473),(1783,69521204567150204940370054),(1784,136905372598417),(1785,136905372590225),(1786,100617059180686),(1787,100617059221646),(1788,9187451410349575798929),(1789,16242262139),(1790,869296994476359836),(1791,16711606425),(1792,132504104468633),(1793,128651451351150),(1794,8634080632579617603758),(1795,8855364976077250953248),(1796,8855364976077250986016),(1797,121510598541344),(1798,927843781712404495),(1799,131955220668463),(1800,132505111437488),(1801,14026473537),(1802,8486430115492572913742),(1803,16107044957),(1804,9664438288),(1805,409870999954391069),(1806,136351656673399),(1807,10470228001),(1808,7084252335878411911182),(1809,7600923335262992719904),(1810,1080949679992610877),(1811,1117005967486820430),(1812,136347697217627),(1813,136351925075995),(1814,1089998115900424375),(1815,1116994968142430233),(1816,74961001559291693955252256),(1819,4722915972057131122714),(1822,6493974574008512921740),(1824,12483518599),(1825,1094506666081501295),(1826,8854941594276937990176),(1827,837769592356388891),(1828,66498483964537087903039633),(1829,594273483148730020290487509024),(1830,481920898216353809),(1832,136347495391259)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577354,get4 s2577354 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577354 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x200a719c4c50eed 0x1bb271ac7030916 0x13146544e2f9c5e 0x38e626784cb0962) (w 0x38d426284b11c61 0x38e610d80031c72 0x133c26584b11951 0x38644b48e169953)) (q (w 0x12c471a4e178996 0x6ca71dcca91c62 0x68c6124e3f84b6 0xfd471f4e4f84b2) (w 0x38fe72784cf1c2e 0x31640f18add054d 0x2f1c15e8e3f0902 0x2f1c56e4e3f9c9e))) (q (q (w 0x78c0d182a71ca7 0xaf412d858b0662 0x38fc60184cf07ea 0xcc272ac21b0006) (w 0x396612c8e578346 0xaf472c8e551c2d 0x86c0018e3f1806 0xaf472c8e3f1c72)) (q (w 0x2b946624e39898a 0x38fe15e81dd03d2 0x378472acc950fa5 0xaf43de8c130f4a) (w 0x4cc3884e5b9c72 0x3940bf817b00fe 0x120462c81e3054e 0x38e45fe82bd0996)))) (q (q (q (w 0x386c3e54bfd9cb6 0xcc0834e1b8e42 0x2ff62628bfc9cb7 0xc6008e391829) (w 0x2ff671c8bfd0436 0x133471383fd1039 0x13145fe4c018996 0x64c0c786c097fb)) (q (w 0x397670f8e591c73 0x86c00182bd17fa 0x397e15e888297fb 0x25f43de80750da9) (w 0x25f670787d30daa 0x39863e588690c31 0x382731cc950f2d 0x116e0b4816f08b6))) (q (q (w 0x1e6c597851f1cc5 0x12c45e884810916 0x2ccc262878f0f1a 0xc5fe86ef0f3a) (w 0x215c5dc4bd18436 0x2c1e0d18b0697fb 0x1ddc731c8190f79 0xc645e886289ccb)) (q (w 0x39965e68e649ccf 0x2e7a5ebcbcd17ad 0x39a6153847f005a 0x39ae0388245191d) (w 0xcb41958259034d 0x12c464a4e6d862a 0x1f646018dec9cdf 0x38c67188e3b1c32))))) (q (q (q (q (w 0x1f62738c3bb00bd 0x281453947898f12 0x3992502c5990b4e 0x39d61538e7381ca) (w 0x38c273bc2bd039e 0x17b273cce6d1cb2 0x39a473dc1e318ba 0x31d2734c2a3054e)) (q (w 0x12047038e7d84b6 0x281463c836f08ea 0x39a407f8e670c16 0xc645e88e6d1c9e) (w 0x39b2502ce77057a 0x39e263cc2591cae 0x63c0818a05057a 0x395e0c78818940b))) (q (q (w 0x39a63c3813f0fb1 0x20743fa8e6b0dc1 0x40c70b8e2f0916 0xef42c44e6b831e) (w 0x1b1e36388951cef 0x1b8273cc41704be 0x122c601881d183a 0x18a273fc1031c6a)) (q (w 0xf0425f4e818b4e 0x3a1673f8e169d07 0x3a1e3be85c90f09 0x19942408c751c2d) (w 0x74415e8a3903ba 0x18a2744c31917a2 0x1204539859b8b36 0x7447448e7d1c2e)))) (q (q (q (w 0x222a744c31917a2 0x11d272bc8911cae 0x104c1fa83e1161e 0xf844e6805e87c3) (w 0x55c0f18a390b4e 0xcc419588fb02c2 0xaf4736825b0c52 0xc645e881d1041a)) (q (w 0x4fc36541578436 0x5fc0bd80710daa 0x395c0ab8e8482c3 0x39407f80fd1d12) (w 0xaf463c8a05031e 0x166c61a41578206 0xf8447d8e6a87c3 0xa8c15381e303ba))) (q (q (w 0x2f440e88c7902ae 0x55e15e81030632 0x28e21f0c3530939 0x3fc340441399a2) (w 0x26cc0ab4a0581fa 0x1faa0abc31917a2 0x1ffa51cc5c70b92 0xb046624cd18b9a)) (q (w 0x1e0442d87d2998b 0x133c70c840b00e2 0x7e43fb4e578996 0x17dc6c34e6b8f0e) (w 0x2cf61d08b3c9cdb 0x63c63581e31095 0x212e15e825b02ae 0x63c0818c791cad)))))) (q (q (q (q (q (w 0x11e2425c2bd1096 0x5fc0728baf1522 0x78c62c86e100e2 0x31e424082bd18d6) (w 0x2f44425848b057a 0x55c0c781030632 0x28e466887ec9097 0x1892742c62519a3)) (q (w 0x73c6374e899bf6 0x31be15e825b0656 0x3052663c2bd198d 0x96c1958e8b8622) (w 0x171c3fd4e8d857a 0x1a2c3e44e8f8ff2 0xc445e68bd88d17 0x2eb470382590656))) (q (q (w 0x33dc4f380e509c2 0xaf418c8bd1039e 0x3a462e687e897b3 0x17343e34e938ff2) (w 0x3a2c5854e958f82 0x279c7444b0b9c7e 0x204c668831917a2 0x3a345ec8b0b0436)) (q (w 0x2c2e0c781571096 0x326a5ecca791805 0x11f264dc54f0962 0x33444654e8b86ce) (w 0x361a465ce350ffe 0x31bc663881719a2 0x40c18c8bd10e46 0x1522637cb0b02ae)))) (q (q (q (w 0xe84104889511d6 0x1f245d684e10c1e 0x39407f8b9b179a 0x34ec67b82a10f6e) (w 0x331e15e8481039e 0x185c40085cd0fdd 0x304c6ea86251baa 0xcac2da82f90622)) (q (w 0xaf42408e3f0bde 0x204c465821b1026 0x2c2c2458c6f198e 0x40c10d81571096) (w 0x34a43704157831e 0x334468786249097 0x1ddc30487bc9197 0x11fc1c0849c9617))) (q (q (w 0x30143be438188f2 0x7741954c058f0a 0x20ee19f883a98df 0x1de2663c36712be) (w 0x145447d4c07980e 0x17b26c3c25b1a53 0x73c28c8c570b36 0x3a365a886f48b37)) (q (w 0x1b0260ac9a31829 0xa9c0728c791a7e 0x96470b4e97839e 0xc540d0833104b6) (w 0x30560ab8e97182a 0x2ff270bcc790d81 0xa8436d86cb04c2 0xcc417c81cf04b2))))) (q (q (q (q (w 0x30540c18193065a 0x2ff618c8bd103a2 0x30563608e8d0dd9 0x1c7241dc83b07e5) (w 0x2ff47164e8d965a 0x3a5e2888cc497fb 0x385a74ccced0c49 0x385e37686f516a2)) (q (w 0x3ec66485a708f1 0x18a40ab8e171d37 0x2ff4240831917a2 0x2f440e84bfd9c5a) (w 0x3ec67b4e178632 0x3a760d289ea99ef 0x31aa60ac1571829 0x3a7e70b8c6b986e))) (q (q (w 0x1c0437c85fd1215 0x3a860ab86ed0e06 0x2eba441c1a11105 0x3ec664847901ae) (w 0x304c2658baf8902 0x2f440e888830d86 0x2ff474f8ea10632 0x32e665c83309107)) (q (w 0x1b0c72b4ea38342 0x220c74f8ea11d46 0x385c5d78e1717fa 0x3a7c750831917a2) (w 0x2ff4750488397fa 0x220e4418e9d1d3e 0x1b6a5d7cc791829 0x98435c86cb1772)))) (q (q (q (w 0x77415382a101ca 0x230c4d1833105f2 0x6844f54bb98342 0x2ebc4418bb917fb) (w 0x1fbc64487169107 0x2ebc18a8dac9773 0x1c4a441c2bd1106 0x166a4d7c9af1032)) (q (w 0x38fc195459b8582 0x220c1608311175f 0x132c5888612982b 0x153c60a86e50976) (w 0x17e42cd8e970dfa 0xc645e889e70df6 0xb040ab87031106 0x26cc06186fe8977))) (q (q (w 0x1c0425d86f90ae2 0x55c18c8bd10e06 0xafc67b40c39106 0x279c20944bb8186) (w 0x78c198811518b2 0x9bc5728cd30546 0xafc18c8bd10c1a 0x2eea08ac8830186)) (q (w 0x1fb2209c2bf186e 0x200c66887ff1cda 0x12ec06181150826 0x1c041888b188187) (w 0x126a08ac1831c3e 0x280438f44139c7e 0x62408a82bf0826 0x220c0ab80c30306))))))) (q (q (q (q (q (q (w 0x26cc64c86fe8187 0x279c37d856d0186 0x1c0c18c8bd11106 0x7a427e40c382ae) (w 0x31ba0abc1cf022b 0x3ec66482a705ca 0x220c06182bf1cce 0x104e10480128187)) (q (w 0x1bb225dc91b0fa5 0x17243eb459b980a 0x17243fa45f98f9e 0x2c463068d4a9107) (w 0x26fa402c21b1009 0x18144d549bf8c1a 0x197e31a865e9357 0x242258cc4c5198d))) (q (q (w 0x183466749098bfa 0x1ad627386b4980b 0x369a146c6230519 0x1e8c1e84c158ae6) (w 0x31660c88d3e87a3 0x2f8a529c60514a5 0x18d42f04c6f8c1e 0x331e2b9822698f3)) (q (w 0x178a2efc62b0bbd 0x186c2eb45e38b92 0x198e30086628baf 0x27ca2a9c63b0aa5) (w 0x18bc6e149f38c6a 0x15de3108576999f 0x24e24abcd0f12ad 0x6244eb49398c6e)))) (q (q (q (w 0x33de0c48b8a93af 0x108a0a5c62f0295 0x338c209442386a2 0x2bb40138b988827) (w 0x1b2c30486d49733 0x229e0e388a69a97 0x202c3f4856f0f89 0x2e0a6d3c6251017)) (q (w 0x36b6307820519c6 0x370e0ea88cf10c9 0x385e3f985690fd5 0x395e3fb85690fdd) (w 0x2162733c56f0f95 0x1a543f74e6d83a2 0x3a7e12683309d2f 0x3a8612681d51959))) (q (q (w 0x3a8e47d81e31959 0x3a963bf85690ef9 0x3a9e38b85690e31 0x3aa63e785690fa1) (w 0x26cc01882551d45 0x13645f74eab83a2 0xcf41a68a069d5b 0x334442c8e889d5f)) (q (w 0x2b2e1ab8aca9d13 0x3a264f389b31d11 0x3ac646188590c49 0x3ac2759ce8919a2) (w 0x102c70c4eb19d12 0x242425a87ce9d6b 0x1be460486d8896b 0xc2604c1a10346))))) (q (q (q (q (w 0xbe4126815382a6 0x12d438b8c09065a 0x8f42a785c90efa 0x1f3a25ac5c90fce) (w 0xbe448d8c098962 0x1fbc3f384b50656 0x230c42c8eb10b92 0x30c01844b59d12)) (q (w 0x18a275bc24d1d63 0x27fc240881d1d36 0x27fe38d81830ffa 0x3a6e0d0881d1795) (w 0x3adc198818313fe 0xaf475984b50ffa 0x1c7c66c8908896b 0x1fec3fa854f0f0a))) (q (q (w 0x39fc4b449099006 0x68438087fb0dc2 0x54a4ffc1830346 0xcc474f82f9047a) (w 0xaf43c289ff065a 0x230c25a87f51212 0x1b2a0a9ce8910b2 0x8bc1f744b5983a)) (q (w 0x3a2474c49099866 0x2fa43e749ff99a2 0x2fa63f5877d0e2e 0x1e0438d89190fa5) (w 0x2fa42b187f919ae 0x2d7a48cce8913fe 0x1fbc3c388010ac6 0x3a2448c89ff8ffa)))) (q (q (q (w 0x15da48cc15303a2 0x2fa63e785778962 0x33662b187eb102e 0x33b466881a10c4a) (w 0xaf474489191972 0x32e40c18e9a9cff 0x20742f04cb99d12 0x335c65c82bf0556)) (q (w 0x27fc66889191cfe 0xafe0a981d11d12 0x1fec3f685631d09 0x200c74487850bfa) (w 0x54e0a981d1057e 0x233c15fc24d10c9 0xafa2f0c2bd03aa 0x178475842bf857a))) (q (q (w 0x1204570415382a6 0x24664c389c28bc3 0x1f024ffc23d191d 0x15bc53c4ae18ad6) (w 0xc9c1728cbe9973 0x54c75886291292 0x1fba193c1531cbe 0xaf46d249499cce)) (q (w 0x86c7558eb1064e 0xfca0a9c1531d62 0xcf4007833f011e 0x18243e743278016) (w 0x26b436c4cbf8efa 0x1e042b1877c9ccf 0x3a6630187849cff 0x33ca03ac075198d)))))) (q (q (q (q (q (w 0xd047574e9b84da 0x158c3f643498692 0x14243c14eab8ff6 0x3abe3c387810efa) (w 0x358a679c27119e5 0x158c40e4d638102 0xae44274eb3902e 0x1e7428487989d6f)) (q (w 0x333a284c7930f2e 0x335c3e98eb98602 0x66c3764cd78ffa 0x27a47564ebb8ee2) (w 0x26c2756c26f0c1a 0xae443d49b18572 0x189275fc6fd1d7b 0x3f44174ec19cda))) (q (q (w 0x1fba762c26d1d87 0x1ff266cc56319b2 0x3abc2848cd91d7e 0x2f6266ccced1d0a) (w 0x334466c8e351d66 0x3af437c4cd982a6 0x3a1c2e487ef0f26 0x33640a987231d82)) (q (w 0x77c58b4cd99d12 0x1c32471c0f311c6 0x223c0c48ead028a 0x35240094b17832a) (w 0x204c3124eb38c1a 0x3a246768cd11d7f 0x1fbc5f487ea9d83 0x33b466886250ac6)))) (q (q (q (w 0x3abc2848cd71d12 0x2c32284c1531d12 0x71c5f4c2a901ae 0x3ec66bc48108f2) (w 0x3b04744850919b2 0x3abe34a87928a13 0x175a760c86b0ef1 0xc0431285c91812)) (q (w 0x3abc0ca8e971d82 0x3a2428487231cda 0x6545e54e9782a6 0x1f9a5e5c7970ffa) (w 0x17242ea87cf1936 0xff456d45d58c4a 0x6f474082a89937 0x17543f785c910e2))) (q (q (w 0x11f41ab81d11cda 0x120407d84790282 0x336474485091d2e 0x17247368a788bab) (w 0x17543fe87e90fa6 0xae42cd45098a12 0x50c147459b8dda 0xbda147c1890e1a)) (q (w 0x20c22245d594fe 0x18942ec884e888b 0x2244304888a99b3 0x3740cf81229cdb) (w 0x3a26304878e9d03 0xbda74bc0fb12f1 0xc8a757c20504da 0x4a2bdc4cf0af6))))) (q (q (q (q (w 0x3a243b84ec18692 0x2dde5bb878e9d13 0x2b1a2bdc57b0c49 0x6543c64ac7832a) (w 0x3b260ca87929d8f 0x1e543c78a990f19 0xa3e0ca828e9d97 0x3a22766c195111d)) (q (w 0xf40554ecf832a 0x1bc20684ce807b 0x1a1c34686970c96 0x206400c85e30a1a) (w 0x12b425782b910ba 0x143c517450d8996 0x16fc008882506aa 0x158c7568e848bc7))) (q (q (w 0x1ada517c7fb0fda 0x200a517ca2f1d8a 0x24b416f4ed19b16 0x1e6c76887849da7) (w 0x28bc3fd875302a6 0x310c3cd4a2f8a12 0x1fec3f6856302a6 0x18344bf4ed18a12)) (q (w 0x80c7688cd112ff 0x71c4bd4ed1945e 0x1adc3128cd101fa 0x1fec3f685631da2) (w 0x2d32517ca2f0a12 0x3b4626584810aa2 0x1f5c3c28ed5827e 0x3b6625888029daf)))) (q (q (q (w 0x14243eb8a2f1dae 0x132c2f084a4945f 0x3b6e0e382a88bc3 0x3b7e07e8edd84e2) (w 0x28bc2848e290fad 0x1e144f487fe945f 0x1f5c6c486090c02 0x1e1430487d69c53)) (q (w 0x4bc76887d69dc3 0x1f5c76c8509145e 0x39441a4a2f8a12 0x20d60bd8d9905ba) (w 0x362222ac4550b61 0x3b842848a2f13ce 0x1e6c0ca8509145e 0x5c2284c1530a12))) (q (q (w 0x112c6584a2f88ba 0x1e52658c43906a2 0x1f026c4c7930ad2 0x3b663f3856b1b7e) (w 0xc2574c05d15d1 0x2045b048cb9196 0x15bc6df87c29dc3 0x3a1476c82030ad2)) (q (w 0x26cc4f388cb0406 0x3b647628ec09db3 0x152c19f80129d8b 0x3abe3078eaf040a) (w 0x1fba658ccb1173d 0x1e4c3be8031043a 0x54c0188e850ae2 0x28ec72b4ed99d8a)))))))) (q (q (q (q (q (q (q (w 0x3b8e74281531b12 0x3b9607d81c71619 0x122c00685690df6 0x3b9c77288169dcf) (w 0x3b140068e851dc6 0x16042a34ee39db2 0x81c1d0808b07de 0x1bbc6cd86fe8a8f)) (q (w 0x32a4717848b1c6a 0x3b842a38cb101f6 0x137c76c8ee3040e 0x34762850902a6) (w 0x32a618085d68b03 0x29e43c34ee18962 0x395c3124ee39d4a 0x15a437d4ee590d6))) (q (q (w 0x4fc5a64ee7902e 0x12c453c8ee701f6 0x1932773c48b0902 0x20d434682fd05f6) (w 0x1ce43dc813f1c6e 0x121c77387e50f3a 0x54c7718ee50906 0x1e4c77087ee9dc7)) (q (w 0x54c7718e870b92 0x9446604ee39d8a 0x16040e88ee29dcb 0x2a4422a850e8b03) (w 0x13644658ec104e2 0x9c476148cb8b02 0x182c47880131523 0x160476288cb1db2)))) (q (q (q (w 0x366e6cd8e569197 0x1f2c4a98eb90f19 0x3b0e43587869d73 0x13926cdcd9b1b11) (w 0x1c0c2df85e3125e 0x15d43c4850d00da 0x1ee439c87e5016a 0x1fbc3ce856f1d72)) (q (w 0xd246cd84cb0962 0xd2674281531d86 0xd243cc8a3b1001 0x3b042848ec502a6) (w 0xc0464e43498b02 0xd22272c4b10b6e 0x3b1476080fd19ae 0x3b021a4c8cb0b02))) (q (q (w 0x232c1a4850d9dbe 0x94466143498b02 0x1f3c48580308b03 0x26541558da49197) (w 0x1e3c3bc87d90602 0x3b141a481531196 0x1a540e88ea89197 0x1c8c1a488cb0f9e)) (q (w 0x1df42b787768693 0x242e06b8a3c9197 0x1fba4cacead1d65 0x3a1c2e487931952) (w 0x28f657087e69477 0xfe290803f0719 0x1f0a570c92f07d5 0x28f651e85690ade))))) (q (q (q (q (w 0x1f3a64ec1ad1a45 0x1a9e2e48a3b0d4e 0x32ca2f0c4b10bc1 0xf8c1d24a3b81a6) (w 0x6544a7878e874b 0x54c0188ec90ae2 0x2c5a1f1ccd10692 0x1892471cb3311c6)) (q (w 0x15c44a7c5c91d9e 0x111258bc1531d92 0x2c5c1a44ca9882e 0xd240a9803111c6) (w 0x261c25f43e387c6 0x1e74269859091c7 0x37ec2e487990f2a 0x9b406c8427032a))) (q (q (w 0x3740798ec91d5e 0x137c5638b331d9a 0x253e0a9894e8b23 0x1e34044881f0bc5) (w 0x2f4c4a78d890ade 0x3b942c88b331d9a 0x14241a483e31d92 0x3b741a4819502a6)) (q (w 0x2ccc7728ecd01e6 0x14241f1834902a6 0x178e65b8ecc8b23 0x178c06980cd1db5) (w 0x2f4c14782571a5e 0xf8c1a481530b22 0x38a4742428f8a12 0x1fb43a985710d6e)))) (q (q (q (w 0x8744014349851e 0x1e6c0ca89950f0a 0x1f5c1a4875302a6 0xc040a54349851e) (w 0x151c54187f487c7 0x151c65c87c88a8f 0x1fb471487d71006 0x137c28483490d6e)) (q (w 0x3b5a1a4c28f19a2 0x17f43eb84b1032a 0x54c3cd87851006 0xd261a489b3051e) (w 0x1d4c2b88ac50fad 0xa3c3ff8cd10fda 0x20da284c3491522 0x200a2a3c00d1d5e))) (q (q (w 0x4fc07e81950bc2 0x1ffc30085470f0a 0x1e6c1a4850909be 0xa3c3eb87ed02a6) (w 0x14241a4800d0a1a 0x142618082de8693 0x8e2286c1d31ad1 0x10e446c454783ca)) (q (w 0x2e622c8c009174e 0x7b415245e18012 0xa965d685a90a06 0x16ca2f1c05707e1) (w 0x1d4e1388601886e 0xfae19e833f07d5 0x20de1a0833d08e9 0x1dda4a7c1f91a2d)))))) (q (q (q (q (q (w 0xe0c1b74995952e 0x2e543408bac8707 0x38b2383c3670e0e 0x99448f4a839482) (w 0x2a460758d1c923f 0xe32562cb9312e1 0x17aa58bc58b03ce 0x77463a4b939b92)) (q (w 0xa4a5ccc51109fa 0x80c4a24cb3837a 0xd040088b9c996f 0xc0448d4cb98686) (w 0x3476165832c99af 0x1d62697c5cb0ecd 0x23d438449299252 0x1f6247ac76f0ece))) (q (q (w 0x35a63fb87cb1712 0x1fc26cdc3bb0745 0x1f426e4cddf0aca 0x7e466344bb8976) (w 0x1d5c49b877c9c53 0x9c011847c9c5b 0x2e4e2fa8b929d5b 0x1f2c757cd190fb1)) (q (w 0x78c1544eb98fee 0x169e31384790b4e 0x3b06315862d0ff5 0x2a22761c9ad0dc5) (w 0x17243e04ec58b96 0x17243e74ecf8f92 0x3b6621389f89daf 0x3b6e1e38d6d0b11)))) (q (q (q (w 0x319422684bf0782 0x328c3e48b93166e 0x12ac3c686f30602 0x3af437d4b938c4e) (w 0x1e4a632c7950fea 0x3a0a651c7590ba2 0x17445444e838846 0x189c57f8ada9dbb)) (q (w 0x3b4257fc3930bea 0x4fc2fa86270956 0x3ec2d34ed18f7a 0x3b464c18ed08b4f) (w 0x3b7e2fa86271da9 0x3b7c771cbf30da9 0x3b9e54b878e9dbf 0x260c2558edf1da1))) (q (q (w 0x34ac3694edf97a6 0x96c2c44d2b8f86 0x182c7418edf132e 0x15ac1c989249dbf) (w 0x3bae0f182349dd3 0x8740f9803104ae 0x34643ca830105be 0x21ea776c5f5027e)) (q (w 0x1d843eb878f0562 0x3b4428f860b1dda 0x3b7c30584ab1352 0x28264c184ab1412) (w 0x1e3a768c1950f29 0x3b4468c8eed832a 0x12ac5048eef9d8e 0x3af437a4a098c16))))) (q (q (q (q (w 0x3464778c7d70f1e 0x147c2d3860b18ca 0x26a42d384ab1726 0x169c5998a090c16) (w 0x3bce504860b1352 0x3bc468c8ec71725 0x289c07d8a3118ca 0x12fc226845908f2)) (q (w 0x282477983c10836 0x3b7c30586270956 0x97c47e8b069413 0x282475c4b078c16) (w 0x182c2558edf160e 0xc047304a098982 0x2bfa5c9c9830f1a 0x346472a4c6587fa))) (q (q (w 0x17d45c98dc59b8a 0x34647684edf8c16 0x12ac7778ede9de3 0x1ff276fca090c16) (w 0x1fdc3e587d918ca 0x182c2558edf1ddf 0x18bc2664edf9412 0x1ef43178ed49de7)) (q (w 0x346276ac5f50c4e 0x19743e94ef58956 0x197631784ab1dea 0x19743f883fd1de5) (w 0x197630584ab1daa 0x22fe01d82c9117d 0x63c0c986f30da6 0x2de436a4ed58306)))) (q (q (q (w 0x34640c781930dea 0x22fc36d4ef38306 0x3bcc0c781930df6 0x12ac32e81831daa) (w 0x282476f8eef0c16 0x2bfa32ec60b0956 0x121426548bf87fe 0x2e2425181390d32)) (q (w 0xe4c3bd85f50b1e 0x65457f83f907ee 0x18bc3bc87770efe 0x1bb430584ab0f0e) (w 0x18343b8860d0cba 0x2ad43c246998cba 0x28262e885cb0efa 0x28243ab85a70d31))) (q (q (w 0x2bfc1fa89a91512 0x1dfc3bb87790956 0x19743c3862f0c16 0x22fc36545a78c1a) (w 0x130425585a7160e 0x182c3bf87770ef2 0x1e022d3c60d0cba 0x1ddc3bf85a718ca)) (q (w 0x182c255865d0ef2 0x61437745a78c1a 0x63437241858e1a 0x375c0cd8ca28cbb) (w 0x1b965d2878e8d33 0x12ee3c783010975 0x182c4d481e909e9 0x169c22984bf0782))))))) (q (q (q (q (q (q (w 0x22fe5c987ca8e1b 0x282625d8ef10995 0x22fc5048eaf0fed 0x17d425589830e1a) (w 0x2bfe2d384810c16 0x1fd2583cda90995 0x2e960a98b939a5e 0x12fc1e0825b09e9)) (q (w 0x2bfc2d38c6588a6 0x12042558b069947 0xec12c80b2960f 0x64c0c786d30de6) (w 0xf241e08b070306 0x1f4a583c453097e 0x2a545c44d2f9a32 0x68c0574a958726))) (q (q (w 0x28446974eaf84a6 0x1bec24b8ba49dab 0x3b543f8818f1592 0x17d431384ab1c16) (w 0x328c6d48b070902 0x2bfe2d3860b15fe 0x169c24084ab1425 0x2bfc3c387710c62)) (q (w 0x65464a4a138c1a 0xc475786ca960f 0x26740368e0d00e6 0x1e0426084bf0792) (w 0x20341c98a130e1a 0x2bfc3bc87770efe 0x183430585a708a6 0xd341a584be8b4f)))) (q (q (q (w 0x30522d3c5a70e1b 0x1f443c786d503f2 0x1d8415888789427 0x2e963eb8aff8c62) (w 0x284e5098bc710b5 0x18a2651c0eb1031 0xd4425f4e0b8b4e 0x96c6124eaf869e)) (q (w 0x1f2c76e87ee9dab 0x3b662558ed89dbf 0x1e3436982411a55 0x1e52509cbd31426) (w 0x1ef2695c78d0ad6 0x1e6a777c7d10ad6 0x263e3c686cd131e 0x2f4c4c783e31749))) (q (q (w 0x1e4c5ef8758974b 0x8f47738bd3152e 0x261c25f83c70b12 0x2f4c5d28ab509b2) (w 0x32b25d2ce830956 0x2f4c16981d51ada 0x261c76d84be9adb 0x3a0c5e98d6d09b2)) (q (w 0x169c5d28a130062 0x1e3459a86cc9427 0x3422509cbd31426 0xf8c6954ba59dc6) (w 0x382c5d28a131adb 0x260c2d384ab17a6 0x2a5c11e8ac29427 0x260c16981410956))))) (q (q (q (q (w 0x9846ba4ba58602 0x12fc22684590b5e 0xb4c0a08ba50782 0x36625d2c5a70602) (w 0x36322edc4cb0bb6 0x8f412b803103f2 0x12fc1e083c70b12 0x1f5c59b84d9130e)) (q (w 0x2e943e887bd0bb6 0x5042d384ab0602 0x284e509898305a6 0x1e346bacd190f29) (w 0x284e2558a130f1e 0xaa404282710025 0x3b8e2558ef09db7 0x3b1a773c0030c51))) (q (q (w 0x284c7768a131dc6 0x284c6b68eee9427 0xf1c4714a138b4e 0x25c2471c9f509b6) (w 0x3b8e25f8d6d88b2 0x2e92778c2570d46 0xf540bc4ba5832a 0x3bd66d180309de7)) (q (w 0x29e42e4879b1de2 0x1e4c3c689ad0d9a 0x4fc2d38a1311c6 0x3bc40014ef7974a) (w 0x12ac4fc8427144e 0x238c75782d30282 0x2ccc4fe879b0b4e 0x2e943c98ef717a6)))) (q (q (q (w 0x169c50988e31306 0x366415589e4974b 0x2a361e08a8c93cb 0xc042ed89e50fad) (w 0x12ac5d2878f1dda 0x2e964c182d30282 0x3bc63c6856f0f25 0x3bde3de856f0f9d)) (q (w 0x238c5d28ef107c6 0x11e2509c5a71426 0x134448c4af795ee 0x2e9612d8a8c9233) (w 0x22c277cc3c11709 0xc472f8163057a 0x37ba72fc4c10186 0x12fa6f7c009019e))) (q (q (w 0x136477dc9871df2 0x163277ec5a71b0e 0xf0412f81a316fe 0x1d8277fc3c9078e) (w 0x37bc13a4f018ba2 0x113422c85af1e07 0x397e72f8ef9097e 0x18bc77e88e31d5e)) (q (w 0x284e1698a130b4e 0xb4c2668ef30f11 0x147c59747898fb2 0x1e740ca87889de7) (w 0x284c3e584ab1306 0x35a62558d689dfb 0x31546b488e31cbd 0x1f6409f8eaf0b4e)))))) (q (q (q (q (q (w 0x397e1698efd1426 0x3b0e09f8ec30f95 0x11642d78a731e05 0x64c7614a73889a) (w 0x29cc25f8eff0dc6 0x3bf472f8d6911c6 0x3abc50987d9027e 0x284e16985a70982)) (q (w 0x1e4a539cec113f5 0x1f0a6b4c79b0b92 0x29cc6efcddf1b92 0x397e68c8b9294e7) (w 0x282277ec5a707c5 0x1e6c3ca854f148a 0x29cc77e878d0f2e 0x3b0416981410956))) (q (q (w 0x12ee50984ab0976 0x29163e28a6b0f85 0x1fc2539cbc51a5d 0x5045228a731592) (w 0xc2522cddf05a6 0x225c0618a739d42 0x2a525e2cec11d9e 0x34645e24a958a9e)) (q (w 0x3a843f34efd85a6 0x1fd406185c90062 0x29145e28e5f1dfa 0x284c76082d30956) (w 0x29cc3e74a458976 0x2b246ad85c90186 0x29143de87d30fae 0x3b0416981410976)))) (q (q (q (w 0x3b2435344bb9426 0xb4c0a08da70b92 0xf8c3cd46a79d82 0x169c47186a7148b) (w 0x27ea353c4bb1426 0x91449b4a739016 0x12ec4718da6978b 0x5045098ec10b4e)) (q (w 0x68c7334da785a6 0x30c0188c5b0306 0x68c4d686e09cbf 0x30c0188c5b0306) (w 0x3b3c09f8e5f0b92 0x13044718da710be 0x284c76085a70d4e 0xd641cc46a78976))) (q (q (w 0x27d40dd87cf0d12 0xfec2a685550b7a 0x154c30c8617068a 0x1f343d185250956) (w 0xc043de85650e5a 0x1f4c76082d30282 0x169c47143458fae 0x1f3c2e48da68733)) (q (w 0x12ec35387d70732 0x284c6ef89fa8733 0x284c53985a711c6 0x1e5c54a879487f7) (w 0x34ba25dc3010f1a 0x2c1c3ca45539236 0x12ec45f85530fe2 0x5042d384ab11c6))))) (q (q (q (q (w 0xfec3118a1305a6 0x1f042e8875e8977 0x1f9c2e887668aa7 0x16f60678a868aab) (w 0x3322344c3e30f19 0x5044c046a7858e 0x325245fc4ab05a6 0x22fc4b849f59666)) (q (w 0x12ac6ba48bf8732 0xdbc502847a93f7 0xc42cf8c0d040e 0x289c5e885490a86) (w 0x12fc1e383bb1db2 0xb4c0a085a708b2 0x1d644fd89711d5e 0x22fc18087930ba2))) (q (q (w 0x169c1fd84bb0d12 0x18c43cb43fb8732 0x284c1fd84bb8c5a 0x17ac27b85aa87f7) (w 0x22fe0c78c948bd7 0x27ee0c181a31c11 0x29ce3e28c1d0da5 0x2a1e3f485d10ed1)) (q (w 0x2a5616589731849 0x12ac19949fb93f6 0x34be2e886c88667 0x284c25589fb0981) (w 0xfee317839907f6 0x1e3c180898112e1 0xe6416981410956 0x284c1fd87d30c5a)))) (q (q (q (w 0xff431683329303 0x1bd2199c7d30f7a 0xccc54a49fb917e 0x284c1cc83fb1302) (w 0xff40ca84cc8667 0xfee583879c8733 0x1f2c50987fd0956 0x324c38149818666)) (q (w 0x13340c9818f0dc6 0x1ff44c08da907fa 0x12ac50983330f96 0x61e0c3865c8667) (w 0x1eb232ec9671015 0x27f476447ad912e 0x2606522898310d6 0x132a344c6890f79))) (q (q (w 0x296437949fd9666 0x18bc24084ab1427 0x18bc5088a86948b 0x1ef41fe87d29aeb) (w 0x382656487d29b4f 0x132c564818f0df9 0x1a2445e8a089cbf 0x315423384810956)) (q (w 0x1364757849d0006 0x382c23085a71386 0x3a7a344c33308a6 0x399e0d08a098592) (w 0x19744c083450f1d 0x399c34488e31df2 0x1304240849d0006 0xf1c75785a7101a))))))))) (q (q (q (q (q (q (q (q (w 0xccc2298e0b097e 0x13642f285aa868b 0x1fc232ecab50b0a 0x1bd2344ca111a32) (w 0x291434484ab14b2 0x114c25f83c70cba 0x12ac2408461101a 0xccc7058345092e)) (q (w 0x32d232ec62f0b4e 0x27f2344c2a3187a 0x125c24084ab1306 0x291619983451303) (w 0x9540188de51891 0x13d677f84f5047a 0x1f3a344c2c10d11 0x35d472f4a599e02))) (q (q (w 0x13d4344862f1426 0x150c2a481f3148a 0xd1424b865d11c6 0x12fc4068b47078e) (w 0x382c23484c11d5e 0xb4c0a085a70956 0xd1619984530902 0x172456489670ff9)) (q (w 0x200c75c88e30fde 0xb4c0a085a70956 0x12fc1e3880d0f96 0x13d61a2833308a6) (w 0x13d424b8a1b0e05 0x1204255879d1306 0x1dba32ec333068a 0x3bfc7614a1b8ba2)))) (q (q (q (w 0x1c0c0c787891b52 0x12fc32e84f5092e 0xd143e587d90982 0xcce255833308a6) (w 0x21521a2c8830fcd 0x27dc3fa44f586ca 0x300c265465d9512 0x220e64a8bc28f13)) (q (w 0x1f4c4fbceed1929 0x2c165828ba2948b 0x312606e80f50249 0x3b324fcc60913f1) (w 0x32542a94cb58102 0x17ac23d4d75950e 0x3a7e0fc89aa8bd7 0x38e2750cd5b1591))) (q (q (w 0x27ea75cc1831a8e 0x68c6a34ec18006 0x2296452878c9d87 0x1c6a5c8c1f91721) (w 0x22945648797032e 0x214c3cb41978996 0x154c57885aa90a7 0xcca452c4d90aaa)) (q (w 0x225c31243338e1a 0x3b662e289be95e3 0x1e020c2c1870309 0x1ddc3bf8787153e) (w 0x3bf64058d3c830f 0x3bfe5e38805044d 0x1dba780c2b90de9 0x1b3276fc7f71dbe))))) (q (q (q (q (w 0x24c203ac80500ea 0x24c43ac4f0380fe 0x1da2782cbe50f26 0x26a2783c6fd10ea) (w 0x1d524d4ce830a2a 0x3e45114755949e 0x3c2612e8d289447 0x101444949a99352)) (q (w 0xc241858483090e 0x1b4c2ed886b099a 0x1efc3cf872b0f92 0x29e41c98b928da7) (w 0x3b143644893924a 0x1b4c44986db0dc2 0x80c5fc46d3931e 0xaa457280fd1d66))) (q (q (w 0x224e13781d5181a 0x4a4c7c1d7146d 0x10dc2d74a378286 0x2e0463382e30026) (w 0x1b4c6e74f0b8396 0x218c54946d39306 0x1eb63d680309b9f 0x764786c0ff12f5)) (q (w 0x2b5c02c8a369e1f 0x6543b84ad7999a 0x13642d38efa9e23 0x22ec3d649a99352) (w 0x1d7c62386f28f5b 0x6b422d4c478f1a 0x3c4e6c384d89df7 0x3c563af88750de5)))) (q (q (q (w 0x29ec2138919153d 0x1ddc3bf87870f02 0x50c34049198956 0x3c6652787551e2f) (w 0x263a369cbd30da5 0x3c6e0eb8cef03d2 0x3c6453b824f1e15 0x246444986d31e36)) (q (w 0x270a369c4ab1bbe 0x1b4c4c388939602 0x2f245e146d38c52 0x32545e186249603) (w 0x377c3b987ad1666 0x25ea3d6c0031176 0x29dc58881cf08de 0x1b4c2558e0b0f5a))) (q (q (w 0x13043b989a91232 0x1972369c5a70666 0xff43f8465d9106 0x7f40238b888f5b) (w 0x14c426b86af0ce2 0x246c2a7830b133e 0x1e1c3b887810726 0x13ac6ef87770efe)) (q (w 0xec09648838436 0x75c6f34919859e 0x3643404f0b86da 0x167c5fc84730406) (w 0x14644b885f30a06 0x3c640ae81670396 0x21a42974f0b9e16 0x21a66ef87cb0f86)))))) (q (q (q (q (q (w 0x5f2579caf31e15 0x72c6f34f0b80da 0x18a457984671e33 0x220e255858f1106) (w 0x2bce1b681d70a09 0x28de5278a370ea9 0x1dcc1998883189d 0x169c26086d31352)) (q (w 0xbd40f988689107 0x1bcc0cd8bb290d3 0x293e3c687c50ebe 0x51422d81830995) (w 0x3c6e24089830d02 0x1eb278bc1451e2d 0x1eb61ef83dd0726 0x3c763f888bf0df5))) (q (q (w 0x167c0278f1b0bd5 0xbd434081010b52 0x2b5c78b8b7b05e6 0x11ec0148de68bd7) (w 0x16a47024de786da 0xccc26881871bce 0x38165c48f1c9bcf 0x17ac6f3848113f9)) (q (w 0x61c4c18e0b0006 0x1304369888309a2 0x12ac19989a90b4e 0x379e4c18e608bd7) (w 0x23e44028bc70ba9 0x7940f58a9305ee 0x169c4b885f30b3e 0x61c01885191bbe)))) (q (q (q (w 0x27f20c3c33309a2 0x260c0c38481092e 0x13042f5816302ba 0x220c36984ab1352) (w 0xc24b8808830f 0x1e041c98c951d76 0x23522eac7770efe 0x1aba2f5c1450286)) (q (w 0x17ac43484d71552 0x1cac3df84eb0b1e 0x293c48d8a230f96 0x1f143e1878d0f96) (w 0x3c3c56b45eb8e8a 0x379a2f5c5eb0e8b 0x17ae25585eb05f2 0x309c404c5a112e1))) (q (q (w 0x2dec179874b10d3 0x27f625585d5110a 0x109c525880905e5 0x12ac2ea89fd1432) (w 0x1d1625585d50e8a 0x1b7436d891b0dc5 0x7cc02a8c151a8a 0x21a448c80929013)) (q (w 0x21a600682f700be 0x1546a2880900e9 0xc46e7886903e6 0x140203acb3105f2) (w 0x1c1b68b950a32 0x5740b3816300ea 0xf241e085eb0e8a 0x373a03ac4ab0baa))))) (q (q (q (q (w 0x29a403a43c9910a 0x1da45e786fc80eb 0x12fc4c080748a03 0x1b4c4418187130e) (w 0x1dcc26083330b4e 0x1ef203ac9a91b36 0x26a42558075148a 0x1e14762875680eb)) (q (w 0x61e47087770efe 0x7f22eac311121d 0x10dc33888910082 0x261c4e18af30d5e) (w 0x14c426884d7042e 0xe4c2a7891b133e 0x1ddc3bf87870f02 0x13ac6ef858f0956))) (q (q (w 0x9344ef41fd8436 0x28dc1b681d70a06 0x61a0fec1fd0622 0x61e47080310186) (w 0x135e4708ddf15e1 0x17540c181a10cb9 0x2b5c47084ab09ae 0x26a40fe81870622)) (q (w 0x1d42d383330ee6 0x83c17a44d78982 0x1c48781590a63 0x7f40c3831109ae) (w 0x1dcc26083330b4e 0x2e0a0c3c0751352 0x1344297824d03e6 0x7f61888a3715e6)))) (q (q (q (w 0x7f43a380c31d41 0x1de43e887d30a9e 0x23840c387bd0fb2 0x1dcc26083330b4e) (w 0x61e03a89a91bbe 0xbe476189250d95 0x26720fec3931236 0x7f401887771c1a)) (q (w 0x1dfc3c387810726 0x337a0fecddf0eee 0x29cc3e544d78622 0x2fec6d484cc8a5f) (w 0x13c22d81830346 0x22141e482f516f6 0x34721e4cc7f0622 0x1bcc0c7852f0346))) (q (q (w 0x14c2297cc7f0622 0x1c2978e05025e 0x31fc18884ab0792 0x12ac0fe83c989ae) (w 0x135e63f89fa83fb 0x7f43de87790fa6 0x169c2558075030e 0x1d64d484c10666)) (q (w 0x1ddc3bf8a7b0f0d 0x3b6469e41878956 0x377c3b98333030e 0x270c21389a911c2) (w 0x1d426c85a7130e 0x1f3c2e48ac8830f 0x61c3de87d30fae 0x61e03a89a90ee6))))))) (q (q (q (q (q (q (w 0x1ddc2558b070ee1 0x3b743ab41fd8f02 0x58c62d452f8c5a 0x14bc061803119be) (w 0x1e043be862d03fa 0x58e3bb877f0f0e 0x7f625d8bdd0f39 0x189225dc2030025)) (q (w 0x14be0fe8ddf0aa6 0x153c51487731149 0x7f43b98a89150e 0x17ae2aa8e5e8a63) (w 0x1dbc32ec5d11591 0x17ac29887ef0ffa 0x7f43b98481092e 0x19c62aa8a788a63))) (q (q (w 0x289c76f84271516 0x7f47578ddf0a62 0x1d40c385a70a5e 0x14c625587731352) (w 0x19c45448903150d 0xe643fe46719bbe 0x19c21ccc1fd0f3a 0x2a1a338c9710b6a)) (q (w 0x17ac54485ab155e 0x19c4240849708c2 0x14bc0fe85310732 0x1d40c385a709b2) (w 0x7f625587731352 0x26121ccc07f10ed 0x262c4d9852f88de 0x26a40c3816303fa)))) (q (q (q (w 0x1d426c83330982 0x130419981630792 0x61c2d380751352 0x1ef425589f680eb) (w 0x1ef43bc87d309ae 0x12ac4d4818700ea 0x189203ac4c10666 0x169c47188cb1d0e)) (q (w 0x1e14315814100ea 0x1bb20b1c3330f0e 0xbe45c1418790ee 0x22aa0fec31f047a) (w 0x162a1e4c3c70776 0x4c0f180811d06 0x94411a82370392 0x14c645d8efc89af))) (q (q (w 0x1ab42fd83fb108d 0xc445c145318a62 0x9cc26b8531049a 0x114c58885af144e) (w 0xf2425f844d08b2 0x12ac1028eaf11c6 0x58c03a84c10b4e 0x17ae6f28d3c8a63)) (q (w 0x19c62268453144d 0x364a2f5cc550bd5 0x1dbc0df87cb1bca 0x7cc2f585fb0fde) (w 0x12fc1e383bb0a92 0x14c40188eaf0ce2 0x17ae2d3807511c6 0x1dbc3818a811281))))) (q (q (q (q (w 0x98469e85fb0f3a 0x12fc22684590b5e 0x37942f580031df2 0x217c62a85310062) (w 0x14c62d3807511c6 0xbd4741853712cd 0x261c48781590346 0x14c41888ef9097e)) (q (w 0x169c03a81630982 0x14c662a8efc82b3 0x17ec42383fb0f95 0x1d447184ab0a62) (w 0x1c0a1fdc1590b4e 0x1ab42fd8847117e 0x19f60c9867c8bd7 0x1f2c45f8c9f0e05))) (q (q (w 0x12ac29885fb108e 0xfec03a88e302b2 0x5662d384c102c6 0x15241048a051309) (w 0x12fc76c83c70776 0x1d44718eaf0ce2 0x116458843fb8b4e 0x14bc1fd4531889a)) (q (w 0xfee29885c51622 0x21320acc16302b2 0xf1c5468549047a 0x343443641638776) (w 0x1da2369cde50f8a 0x397a3a2c7e91e06 0x20265098a11150e 0x232c3be8bdf0ead)))) (q (q (q (w 0x2c6c6b648478f0e 0x21a61e4884d897e 0x1bcc4f2831b1229 0x154c3af8d0d188e) (w 0xc6e4c187cb0f1a 0x7cc546823d1b19 0x12fc1e383bb0a92 0x3794255831b1ada)) (q (w 0x2c6c4068b848637 0x8f40ca8a6e9107 0x2a343ce876f0e06 0x35b418d84bf0bf6) (w 0x21a400180311106 0x238c70588471306 0xccc03a81590b4e 0x1b4c4fa87448637))) (q (q (w 0xc01881f31e0a 0xf1c1dd83c91866 0x211c18d880b109a 0x238c0ac83330956) (w 0xc6e70585a700ea 0x1df43ab85d11321 0xccc3c381411196 0x1b4e2d3807511c6)) (q (w 0x211e6328ba51dc5 0x25c461e8de91529 0x25dc2f588090902 0x36a442683c70776) (w 0xc6c3698c7f108e 0x56426084ab1c16 0xc6e2d3807511c6 0xc6c0ac88831de5)))))) (q (q (q (q (q (w 0x17ac58387808bd7 0xccc25587770ee2 0x2a341628cd28bd7 0x20264f380748da7) (w 0xb146758e9b0825 0xf1c1dd86d31866 0x5642f58531097e 0xc6c2d3807511c6)) (q (w 0x1a241038a048827 0xf1c1dd85431866 0x18bc0618031109a 0x2dc40445eb8f0e) (w 0x33cc2f5826f0622 0x238c18d84130582 0x130419985a702b2 0x3be452240b780ea))) (q (q (w 0x1ef42558671097e 0x169c03a88e31d5e 0x81426b4159816e 0xc4a086f48637) (w 0x16bc13082730636 0x3be425f844d08b2 0x3bb472a8d5b0ec2 0x12ac3c782b102b2)) (q (w 0x1de43de80750b4e 0x2dc3eb87610666 0x1bd4155894082b3 0x98412d8d970656) (w 0x12fc22684590b5e 0xc446ad87611df2 0x399c75c8c948637 0xc6c3e98ec10622)))) (q (q (q (w 0x169c255815903a2 0x1de43de80750982 0x1f4a0acc0b70666 0x1d1c0df89f702c6) (w 0x15bc3bc84ab0792 0x169c47187cf109a 0x1d8419987bd00ea 0x1f4a0b1c159016e)) (q (w 0x31fc37a88bf108e 0x1304255815902c6 0xccc05b87790f7a 0x325436987d282b3) (w 0x12ac1fd86a70dca 0x14c425f87bd04de 0x2dc199877902b2 0x58c31780c282c7))) (q (q (w 0x14c425f83c90e8e 0x2dc3ec877902b2 0x348203ac33300ea 0xff458740b78326) (w 0x58e0fe832282b3 0x1d20fece2f1791 0x19c462640758e1a 0x1f2218dc075144e)) (q (w 0x173c3ff433392a6 0x171c3b643c98b96 0x1fd21fdc3c90ed6 0x1fda209c7c90ad6) (w 0x133222cc7cb0ad6 0x4a260c4a707a6 0x135e1548c0d01fa 0x14c665d85111349))))) (q (q (q (q (w 0x169e0e38bf9054d 0x20022f5c1e918cd 0x147c4b646718c5e 0x147c16589bd0d13) (w 0xae016802a8da7 0x32aa372c1bf0531 0x2064692470d9a26 0x18b4400474782f6)) (q (w 0x202609987d48c5b 0xa0c4ac8cff0791 0x178601185e0908f 0x14141dc853b0c51) (w 0x1644011802907e2 0xa0c4ac8367098a 0x13844e3484d800e 0x21a2441c3a110d3))) (q (q (w 0x1ecc3838b1b0736 0x21344418367098a 0xa0c4ac83670792 0x10e408089b4909b) (w 0x3162434c48f092e 0x1e64434847d01ca 0x20c3a886df108e 0x1314003800d16da)) (q (w 0x2564426895f06ce 0x1c1a423c3c90506 0x1b7a434c4c51d5a 0x1bfc20887f90332) (w 0x123c24b8b1b15c2 0x13141e487b30902 0x2564426889506ce 0x211c43448838506)))) (q (q (q (w 0x1ecc426895f1106 0x34ea423c28312b2 0x1d2c4ac484d892e 0x1d2e1e484970506) (w 0x28c2441cacb07b9 0x1840b5488599aa 0x22ee25887d4914b 0x1b7a45fc35715b5)) (q (w 0x2f343e348e193b2 0x1bfc0c680eb108e 0x14dc5fc48e38e96 0x9ac51f84e11207) (w 0x31042c583c31636 0xf243d9851104ae 0xa0c4ac88e30062 0x1214244868c91c7))) (q (q (w 0x246630d84ce922b 0x186c5548d570999 0xff430d8d351002 0x1bfc3fc8735031a) (w 0x1ec442387c70e96 0x1d2c37f84890fc2 0x238c3fc83fd099e 0x63442387c70c36)) (q (w 0x634470874b0dfe 0x1bfc07588470f8e 0x1b4c1e448e18e96 0x254e0998c7691c7) (w 0x34ec1e4496d8faa 0x23843cc828312b2 0x12040c789e08793 0x211c3e3861b0792)))))))) (q (q (q (q (q (q (q (w 0x238c3fc874b0dfe 0x24521e4c8e10f32 0x4bc0bd474b96a6 0x8f44328030908f) (w 0xc845a5831f0556 0x1e0c54b880090cb 0x238e227843891c3 0x79452088a709c1)) (q (w 0x20c1f849599746 0x188c441817e92ef 0x1fc45b87c69107 0x3f446b48b780da) (w 0x30c121879891af 0x26061e4876b0c36 0x3c24c2c4b11001 0x8a40be801b0176))) (q (q (w 0x11446fc498782fe 0x1b7c3e3835f06aa 0xeac4c3807100fe 0x1a843528651068e) (w 0xc246847908fa 0x1f843d9810301f6 0x86c24086230f62 0x186c0618799032a)) (q (w 0xd1e2e983c90ed6 0x123626280ff1459 0x131423c8cd512e1 0x1f52328c07f0f8e) (w 0x100c30d84cd095e 0x18fc09c87d48d43 0x3940bd86a11142 0x1cd43d887e10ca2)))) (q (q (q (w 0x186c0618799032a 0xf243b5807700f6 0x5fc08283228ca3 0x12041a386ff0ca2) (w 0x186c0618799032a 0x1ffa1a3c3c90ed6 0x187c311834719b2 0x186c0618799032a)) (q (w 0xc8a1a3c3c90ed6 0x1e640ca87ff0bb2 0xf243b5861b0186 0x194603f83dc8bb3) (w 0x1a861fb84af0999 0xd1c3fc8ef30bb1 0xd1e24083c90ed6 0x30ba352cc37054d))) (q (q (w 0xc43d9824d186e 0x1dac160861b0186 0x13141f849878792 0x261e4c387989323) (w 0x1ecc4c382bf19a1 0x186c3cc80c30062 0x11e215fc3c90ed6 0x1a724c3cdef098a)) (q (w 0xff4413499f81fa 0x3f4660869c934b 0x26a61e4876b01fe 0x26a41e486a50ed5) (w 0x8ec10182789353 0x71c045800d0542 0x267a13cc3c90ed6 0x1dac13c899f81fe))))) (q (q (q (q (w 0x2e472d42798792 0x26942408972937b 0x9e43e382bf1352 0x1b7c0398adc92e7) (w 0x1f1c4b987f904ae 0xafc0ca89a904f2 0x9e61e4876b1a0a 0x192a45dc8bb0999)) (q (w 0x124325497381ce 0x269626683db1aae 0xf243b582c504f1 0x26a60f28da484f3) (w 0x39407d8b3302fd 0x1b415f83191746 0x1dac13c8cd1118e 0x75411a81e50792))) (q (q (w 0xf243b5827919a2 0x1e0c43c880093bf 0xa9c155861b12b2 0x1dac13c8cd103aa) (w 0xafc0ca82bf0792 0x80c4d48c6690f3 0x7544ef8879133e 0xf243b5827919a2)) (q (w 0x147c162896a84f3 0x133c244834690f3 0x1fe41aa89810876 0x65415f49598822) (w 0x105c20a8958933f 0x267c30d87b307ea 0xf243b580fb0dfe 0x9e43a8807f0f8e)))) (q (q (q (w 0x12242428346882b 0x36521a3c2790ea2 0x121603d864f137a 0x12140dd830b1001) (w 0xc8c190817b04fa 0x186c39a87b10fc2 0x39413c8751057e 0x1bfc1a38099133e)) (q (w 0x12161e4876b01f6 0x2e622480b90d05 0xd1c48c84070909 0x3ec37f899f1302) (w 0x9e43a883c90ed6 0x11246f987f88893 0x1d4403f87c719a2 0x131420a88b704f2))) (q (q (w 0x9e43a8807f0f8e 0x10564cf80e502fe 0x267c20a8d3f0dbd 0x105613c875101ca) (w 0x2ec023801b1741 0x5fc0be8229044e 0x2c5451c427d84fa 0x18fc33d80e70576)) (q (w 0x1ec43f086470cb6 0xaee20a83c90e6a 0x1dac31182170a45 0x105413c87510792) (w 0xc8c13e8320842f 0x112630d84ca84fb 0x121622489850fa9 0x3342291cb1b0be5)))))) (q (q (q (q (q (w 0x12041e4876b1de6 0x22142ec465b890a 0xd1c37f800308f2 0x120420a82790ea2) (w 0x145416187408bb3 0x1ffc24586ff039e 0x1d4412086df1342 0x176411e82bf04f2)) (q (w 0xf243b5865b090a 0x1bfc00188828bb3 0x1d4403f8481068e 0x22ec400465b84f2) (w 0x176630d85d907ea 0x133a33dc4c51d15 0x188c30d874199b2 0xff432d48838c3e))) (q (q (w 0x1d442ec87f91302 0x1f1a32dc48504f2 0x1214240865b0cf6 0xd1c37f4485882a) (w 0x1dac2408b45058e 0x1fe44c084150792 0x334413c87510bb2 0x357c5a24347890a)) (q (w 0x1d4415f83c90ed6 0x17643fc841504f2 0x41a32dc48519a2 0x101c346803301b6) (w 0x6ec15d864f1232 0x6f410b8d310c9a 0xc8415582b5054e 0x1cd43d887e10646)))) (q (q (q (w 0xf243b586230c36 0x1ec1d58415057e 0xd1c37f819900ee 0x1d442ec87f91302) (w 0x1ecc32d8b1b04f2 0x372c242806d19a2 0xf243b586230c36 0x1fe44c08415057e)) (q (w 0x36d413c87510bb2 0x334420a83c90ed6 0x1fc13e4033890a 0x186c39a87b10fc2) (w 0x1d444c082bf0c46 0x17643fc80330f8e 0xce15f819504f2 0x189206dc5670c49))) (q (q (w 0xcc06d41078066 0x96416483288333 0x5ac406812c842f 0xaee09f818084f3) (w 0x64c37f8b790dbd 0x6543cc8183031e 0xd1e40680b2857f 0x315431243c9824a)) (q (w 0x28e0518172882b 0x1892242c07f0301 0x4fc3ea45d99baa 0x17662b385d88c9f) (w 0x2ca111c0830445 0x196e033816b023e 0xe921efc07f07bd 0x22c00943a58772))))) (q (q (q (q (w 0x2dd41f948b79bb6 0x256620083dc9233 0x10062008bf107b5 0x2a824c0c2311231) (w 0x754282499f8c1e 0x147c5ed858a937b 0x1a4624c869093bf 0x2b6a4f0c2510061)) (q (w 0x144427d49e587ea 0x27d649c86e089f7 0x23da494ca811251 0x23dc3ac49f785fe) (w 0x3c00886bc93f7 0x2846038817c93fb 0x18924abc9571c59 0x1d1c3bc4a138bfe))) (q (q (w 0xee404a4747935e 0xb1461849af8a86 0x221e443878c9433 0x3372475c8eb135d) (w 0x319c0484a23857a 0x3b0a46fc8df038e 0x105c2c44a298622 0x21401a80b0945b)) (q (w 0x19c20c80b29473 0x291606e816a8833 0xbd2525c9830995 0xa241124a4f8622) (w 0x29be311861b0646 0x4560e581151701 0x8e42c583e509fd 0x13fe1598c7887cb)))) (q (q (q (w 0x162a539c56d0c49 0x2a3c1784a7b9566 0x149c25342f185e6 0x15c442245278c32) (w 0x10f40228682908b 0x38dc09a8179017e 0x4c40bd817d0032 0x4d626684cb06f2)) (q (w 0x10c00c81f71221 0x7de0bd817d1a2e 0x1a0e54b8d7705bd 0x244618085fd0c31) (w 0x1bf43cb8a290005 0x63c0ca86dd0e36 0x2d32540c1930312 0x80c2d34a8b8bea))) (q (q (w 0x93415e8c2e951b 0x249a547c7af038e 0x1b740c882ab1306 0x34140e38547010a) (w 0x1e5c546826d0d52 0x377c5094927951e 0x23449382050fe2 0x9b435487f90a8e)) (q (w 0x34145478983151a 0xb140e3897b1d1e 0xaa60e382a91a0a 0x1aa2493c18d02fd) (w 0x284e15480fd01fe 0x1b743cb819102fd 0x8d40368081049a 0xaa407282030476))))))) (q (q (q (q (q (w 0x1dc2154c1c71426 0x1e02509c7850562 0xcc2546c7d3027e 0x2e02547c2c11c7e) (w 0xe1c2124a9384a2 0x2abe2e680329543 0x2c52565c0711789 0x36ac3124ad781ca)) (q (w 0x2c3e0cf8c3e960f 0x81411b81dd1085 0x146e28d838c9623 0x2045c084df181d) (w 0x2c44102824f0112 0x250615789409663 0x26e094809b024d 0x24a1d2c0570749))) (q (q (w 0x28a5a2cab3125e 0x69405940a3814e 0x2dee4ce87ca814f 0x5fa59fc2f9167d) (w 0x1b40728a8f0306 0x2e860368adc970b 0x2e965c2808117a6 0x3945c28ecd02fd)) (q (w 0x23525e2c06d04da 0x25e4262818f179a 0x9b407288d10006 0x134c0f48aee97b7) (w 0x307c11c86bb0bfe 0x233c3498aaf17b6 0xa7c14d82610c4e 0xcfc137869d0d02)))) (q (q (q (w 0x17fe5e2826d0026 0x3945e6818d1d2d 0x4c1a68cf0919f 0x384c1f64aef84da) (w 0x233c2f787a10902 0xcf414d888f15de 0x4c4688bc5067e 0x18bc3dd48cf84da)) (q (w 0x234446780c315df 0x8ea467c26d0026 0xa7c467862905d6 0x17fe07f85ff178a) (w 0x1be2467c62711d5 0x27ac59948d1831e 0x8ca475c1831c72 0x320a119c24d19f2))) (q (q (w 0x2f043e849eb877e 0x336c38e4bc18faa 0x1f3a5e0cbc10266 0x5ec5e087170266) (w 0x37ac5178cf09783 0x9bc28f8cfc945f 0x36a40614bc58536 0x375474a8bc097b7)) (q (w 0x80c14f823a9783 0x2e962ff8ba50bfe 0x44416a4bdd8062 0x514030816901be) (w 0xcb44758ac717a6 0xb5614d85ff0306 0x37ac196ca030bdd 0x36a414d82d50956))))) (q (w 0x115c0704a03978a 0x5c40b785ef023a 0x5fa08ec26d145e 0x51408e8061178e) (w 0x280c16a8bdd01ca 0x8ec29b0bfe 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14966702233),(2,14794586003383372562438),(18,127008760782983),(21,109413756493959),(24,1425454),(25,16241320050),(30,62871558931738411075223692),(31,4888595568657767060404891605811345),(58,16309264590),(73,113261375783055),(74,9224435015574619799756),(77,65288783350142316842197135),(81,66498631664601462463430801),(83,62871263855890825760309384),(91,66526628151313),(92,16617236399593237087901235419493253126),(96,282270278373146871828672757766),(97,106115154051119),(99,8117414157133615882380),(109,576527830432489519),(123,1040432681274515591),(131,1089941486756053102),(137,121510196502728),(138,127008761045162),(142,616556406180647575764698636439),(154,21270122634146115978784517408405323805),(160,1523835),(164,12483526811),(165,9224466480289810972731),(168,1116992773615968284),(169,1117014766332076160),(171,127008761110705),(172,977351495467524128),(176,837748698682490902),(177,5071082778171899526625495701979168),(188,50583642390587),(194,105563586494497),(195,837753097467387918),(203,4868288394206781780601626946142296),(204,8928800659505587036207),(217,136905372598448),(221,1819509228529090594),(224,2089335797133173826439968242941962),(225,1324087980348203014),(226,1324114369164140550),(232,16309379294),(251,17780452848009836217045236452878925842),(254,74960263689511699854344224),(255,262473513392659557448776171530),(256,10994736881380184383498),(267,869298092914188433),(268,1094504467595583690),(270,4612095881731566329888),(271,49482385825851),(272,549505682375188535),(273,62871780292669494613074056),(281,58337570707450174524145806),(293,277328793864097632646026510352),(307,74958714018891020299010095),(308,11289920813158069854226),(309,1121528813870317752),(316,34730016632954332886450009156426498184),(318,21269879245223013181600171728495181838),(320,1427417854162581457445396562946634865632149570),(323,6751864151085607673888),(326,309520977762821076142776508458),(327,74961887318280646809354361),(328,132506654998704),(329,517946396499173414),(338,601708682344235911528043561110),(340,1080966727188471920),(349,50031738667022),(351,16241279009),(362,75262569089056128562815009),(365,2474736252199820223822533891555370),(376,9224425982534224330926),(397,69521425977624183317266626),(403,999912929817378960),(406,9187577528180095549472),(409,1117025762320228430),(413,194621209395299),(418,1117021365884346474),(419,547235088747981597242526105736),(420,74961887318280648151580800),(430,1468229558448218118),(432,1121523315976560841),(439,1035941177416278150),(441,56221765636794087324901408),(443,941311152100073486),(448,9150584976239540502678),(449,1049465170840576134),(452,999917877821104281),(453,1094503917571219657),(456,15503999161),(458,2028466290842674116885172300431366),(459,262466865186225991416331452422),(460,43434400669721),(465,128656686547147),(466,14027415695),(467,128656552321162),(468,128656686538890),(474,7600923351755667136544),(475,4501501008774590865485),(484,36723858606824665919647665611294736520),(488,37480131907821365445066780),(495,495439394686681135),(496,1117012018358452376),(497,9224466480289811013691),(498,596757225156504630374375481510),(501,122059751022787),(509,136355683680375),(512,475403131298755763646683553806),(521,1117021364273741935),(522,136347630092398),(524,72845344589573134576918664),(528,131955422773392),(529,117112015798416),(534,1522266157712302098),(535,1522279351851835410),(540,133055135768722),(546,8670969628123867521163),(547,8670987650768647307402),(548,65427116589088),(554,9150679559528766914738),(556,128656685891695),(557,56825417187140972361957516),(559,73752592536779443454320793),(571,8191300236812263563411),(578,43433863626774),(582,118761148833927),(588,1121515617918664857),(589,1121502421899804825),(602,56220363837385566910365728),(605,7158178969948368552070),(606,1085496168627699915),(608,316949526390147162126323810330),(609,576522880616235025),(618,194620672491619),(619,7158160957199395111050),(620,15705358563),(622,132506990731457),(623,16242229475),(624,16242262243),(626,37783433413509929778028603),(630,7342335626572550955106),(634,999911280952418439),(637,136905372786883),(639,4464643554371321651225),(640,72542264476329302072614944),(644,4612235493320014774298),(646,70729798237272470224715911),(647,1094496769738727571),(649,132506655146185),(651,1121528813937426640),(653,8523368653936024666248),(654,1040455772629557383),(657,1121523864255873208),(659,2596457951153568316700270065582106),(660,126456051982451),(663,1094497319159029943),(664,1121529364297343160),(669,1130528314731618442),(670,138004951490731),(674,68725584314397),(675,101716570980494),(680,10133700634),(681,1035941176207663182),(682,1053968768856678506),(683,123615579938415747535069194),(699,37783396492999086425464920),(701,316949526648496153100225544224),(704,132503433502890),(705,133055471313042),(712,133054799724679),(717,614090803521065521108537057338),(721,1094477525197996179),(723,100617059385494),(733,8855495625551522644155),(734,102266997989527),(735,122060086124691),(746,106115422748829),(747,37783396511001936975593504),(748,1089941486487609391),(749,316950433490470847657825239072),(751,4612231018861271253048),(752,133055806300295),(753,8191291231262612177035),(757,128104850047115),(764,136354877857882),(767,9187320822455002652810),(768,1126033512673460371),(790,133049564938353),(799,14351864145614343323654),(800,36876480744838482845556778),(801,14499438098204019736582),(802,14647012050793696149510),(803,1747451634491162658),(804,14942159955973048975366),(805,15089733908562725388294),(806,1842027226665943074),(807,133048557854747),(808,495439944778039343),(809,14462490561363849658374),(811,3318039),(812,4612235521361185693788),(813,36558171682014199202284711022618157201),(814,549501283859030071),(815,66526628143177),(816,297135835857880420980431011864),(817,2332724720236450689190755142156294),(818,136903694680231),(819,3186983),(821,3350823),(822,3186987),(824,16241401970),(825,118761216139399),(826,35968458011863079627120672),(829,127008090218646),(830,9664684065),(831,3350845),(832,124804368777350),(833,3549773293393632533466952254095386),(834,3187015),(835,14647165200672710262850),(836,136905372664001),(837,1117025762320244814),(838,15052993570294320398402),(839,4206317070399232958482),(840,1121528812058198169),(841,1035908187906162790),(842,576527830633791591),(844,8486367065100608528417),(846,1089951383434608754),(848,576510785384718368),(849,1085496716571312273),(850,1121529360471744662),(851,136901480038553),(852,1080944184179867760),(853,702641815480746012),(854,14966284366),(856,7969817686545534206097),(857,1085473625686147217),(858,277331515939597768003812868140),(859,1116972981198831736),(860,3154296849),(861,1053922586415644778),(862,657604719695413264),(863,562985691509096496),(865,10470162465),(866,131957099815024),(867,8892384612848361922736),(871,544971293066715168),(873,136905439977665),(875,74960485185555172340490304),(882,4353895502396998934550),(899,69823657410004893865951366),(902,102265050628110),(903,544971292731129894),(913,1818747),(925,119309226336310),(926,127558852591793),(928,2596450523211174949995458282774560),(929,127007485812883),(930,594280738806729679596109029418),(931,102265050628118),(932,50031738667025),(933,2028461336664185648710412677619718),(934,1094493470600011923),(935,1126036812349587669),(937,1126033512673501331),(938,5071204098411849370150991683600518),(953,1917051),(964,9150269678078216847392),(982,72544182748550238644518926),(1026,1080969473349263407),(1027,508950743660183622),(1028,133048557608987),(1029,131956832059503),(1030,121510599205058),(1031,999912930287362190),(1032,1121529913650503881),(1033,131956831797359),(1034,4722659247634904252433),(1035,1117019161626460249),(1036,50031738748950),(1037,1116994970222862358),(1038,1117024659184681049),(1039,8670969627573977489550),(1040,8670969627573977735313),(1041,1094503917638443206),(1042,119310703411353),(1043,5906235457),(1044,126456320278555),(1045,576525630872182843),(1046,1080990364070625361),(1047,12282380438),(1048,576527830432489575),(1049,5301813265),(1050,55312857545690234961002522),(1051,14899937475),(1052,119311240405195),(1053,8191331766408306016398),(1054,954878033860771985),(1055,584374197285134641396436189324),(1056,7822351843989569159307),(1057,1058448728514674830),(1058,463901001410535466),(1059,10402136086),(1060,828762948495417479),(1061,74958714018892668828246058),(1062,136904701386905),(1063,508942495779250208),(1064,131951865233501),(1065,8855301932278463569979),(1066,999911280751091847),(1067,12483256427),(1068,131957100691567),(1069,50031738748942),(1070,50032141623310),(1071,136354878374007),(1072,4058765613815044628494),(1073,8965991420966902775942),(1074,571986937804181850375137493024),(1075,9261202387537900388491),(1076,8523368653385798639754),(1077,68725584363552),(1078,4169459592354651783206),(1079,132506722082992),(1080,36574359983911165934223398),(1081,72846340956976084891861126),(1082,30238717452302),(1083,3691192334),(1084,1121528811387019440),(1085,68723839295544),(1086,1044962122311065775),(1087,136904768422041),(1088,851266649557827642),(1089,36574396877382818128584736),(1090,9187568552323835429075),(1091,9150512907648506642489),(1092,508956790973792285),(1093,80273610948698),(1094,80273610948732),(1095,864771402066083904),(1096,837749804301860922),(1097,75567014405476601569206484),(1098,127007553347786),(1099,1117005969500332110),(1100,819735405792378934),(1101,1040432131183337622),(1102,136905573728409),(1103,66524816048183),(1104,14315123807345938333762),(1105,1080977173152391232),(1106,66496823744058005491163275),(1107,1058448729051627695),(1108,14899765398),(1109,1062978718233223343),(1110,1117025761380720704),(1111,1116998272918937664),(1112,1085473625686343855),(1113,1121528814205984976),(1114,15704342621),(1115,62569069289981063516536975),(1116,999913480378720398),(1117,8928800661154854207520),(1118,132506654916783),(1119,896275155826376783),(1120,67103057766500568564629638),(1121,15704998011),(1122,1044962120432017583),(1123,1040432130981970062),(1124,85766269542459),(1125,1035941176476033082),(1126,927847088032440384),(1127,8855495625552797769934),(1128,126454038577185),(1129,999881590447358086),(1130,927821796849270862),(1131,999917878827737235),(1132,115462613680263),(1133,9003105606939492958390),(1134,131957099716711),(1135,62266800977621354961567878),(1136,8929061863882639147040),(1137,134706416476306),(1138,132505715417264),(1139,72543740508641409404895374),(1140,131957100232815),(1141,12349276193),(1142,131955691233424),(1143,8523395675534191108231),(1144,1126029112546640046),(1145,4501487472134567878682),(1146,70728875764892618084179994),(1147,517946946456313882),(1148,6494024117452704669832),(1149,132506856521904),(1150,132506856136880),(1151,1035927975893524519),(1152,563016481592762393),(1153,1067482319538299055),(1154,7969930299079227023496),(1155,999912930018443345),(1156,4787230567801684267853193982386351),(1157,116010826260627),(1158,4058765613814977445902),(1159,12953551008),(1160,4722929492202868973627),(1161,8596759265629327753272),(1162,15052993573043099418649),(1163,55616491363022193669849224),(1164,8634076139426088599690),(1165,563012083009683516),(1166,8191291231259122057351),(1167,309521886523486868735772811319),(1168,53199193063047703353057306),(1169,75264524642036289949368352),(1170,60478441734161),(1171,35735805804558),(1172,1116998272919207993),(1173,1085473625552126108),(1174,9150639005139001606187),(1175,1085484072456282306),(1176,4058747597217444741134),(1177,1126029114626760843),(1178,1126029114626662539),(1179,463901001410535438),(1180,544971292731113504),(1181,96216797241383),(1182,1058448728581857422),(1183,36876591447815424003498039),(1184,531460493849018393),(1185,545000429789265945),(1186,11745443982),(1187,7785075503138874343474),(1188,126457662636143),(1189,7121163868116389822600),(1190,96218408689806),(1191,481918149437284378),(1192,72846340916443688849703106),(1193,50031470288921),(1194,1080959577744744497),(1195,70730646787499302584705038),(1196,4169459600052776476686),(1197,680108418610380838),(1198,999917878425231510),(1199,127007486197902),(1200,7084252354570109820987),(1201,999920627405652118),(1202,132505044336841),(1203,16175169744),(1204,62128312811537),(1205,9187564043773922443440),(1206,1089933785677668377),(1207,1121529363693240532),(1208,16712106200),(1209,123615100178949695544049670),(1210,1058442130840731787),(1211,8191291231262276198539),(1212,684627416971264024),(1213,1094477526070509718),(1214,8855364976074700480550),(1215,1094477526070542490),(1216,579423041406390436032704471178),(1217,1572993),(1218,133048558133339),(1219,69521204567146904996200595),(1220,576529477887721504),(1221,1094498968359362743),(1222,562985691509047322),(1223,1040428282691068039),(1224,114363102445710),(1225,127007620407462),(1226,62266542461941661187833888),(1227,15906717917),(1228,549504033309442113),(1229,132506990739649),(1230,62127709175822),(1231,1058448728716075162),(1232,1121528813870252208),(1233,869298094524833945),(1234,95792390512336813486280250145661173418585294674968582),(1235,58829979639837),(1236,1089973376687415471),(1237,481939042305957930),(1238,43432856993809),(1239,9224435015574619824334),(1240,544997684231544857),(1241,16309272763),(1242,127007687565462),(1243,68725584248858),(1244,999913480378343563),(1245,576527830432210991),(1246,1040455772025577647),(1247,1099011914909311159),(1248,1121528813870244045),(1249,9224489063168194805970),(1250,15503999183),(1251,15503999174),(1252,133606435250374),(1253,576529479565672539),(1254,9596829718),(1255,61057026490673648194666635),(1256,4722929499901061333083),(1257,16712098005),(1258,576529477887787040),(1259,6107144214),(1260,43432856961041),(1261,1476534286),(1262,5301780497),(1263,136905574195408),(1264,16174686254),(1265,127005875183766),(1266,941311152100073542),(1267,15772401851),(1268,8966176068551893532811),(1269,13624377485),(1270,132506655146150),(1271,132506655146167),(1272,616567892008640794358029500486),(1273,66525755678752),(1274,74958713771164452752982032),(1275,4243043903368260198426),(1276,50583642456123),(1277,58035154474294176209395738),(1278,107212048482320),(1279,797195961876471822),(1280,869297544769020057),(1282,124806851911818),(1283,74961592125354319019557047),(1284,106114617442457),(1285,576529479699906619),(1286,563010982424281168),(1287,136905574195384),(1288,25840670949393),(1289,9150449853946866901047),(1290,837769598262952107),(1291,106114684551321),(1292,1121502972125511855),(1293,100063880601703),(1294,4612235507614068727858),(1295,999913480378728583),(1296,116009685147786),(1297,106115490046127),(1298,8191286724913869807751),(1299,69521425955102886645530818),(1300,869297544165040273),(1301,75566792792319196463841419),(1302,1085497266461343889),(1304,1121530463808970968),(1305,100617193570454),(1306,100061799997494),(1307,619043469044415206317259726982),(1308,62870636662092568835793031),(1309,1126033512673271955),(1310,128658297176175),(1311,136904701657304),(1312,127008761127095),(1313,136904701657271),(1314,66496823744058005826723980),(1315,1117006520397512823),(1316,563017029738184778),(1317,105559291002912),(1318,544997684231462937),(1319,9224241334398605303962),(1320,30238717460505),(1321,481935191867539503),(1322,1121518915111280818),(1323,15704481907),(1324,126456051982426),(1325,9187573050975391776947),(1326,851278747542053002),(1327,495439944778072081),(1328,118761350283287),(1329,109408990912586),(1330,127008090243279),(1331,2048207),(1332,136904701657311),(1333,68727396507755),(1334,544971293066526745),(1335,35967941457989171128123424),(1336,74960485185556822413393984),(1337,576527830432440367),(1338,134702188167317),(1339,16645005533),(1340,68727396483163),(1341,8892375595202806939793),(1342,50583440990240),(1343,770176012641493006),(1344,1080986518665691169),(1345,1089998118584795319),(1346,132506856325324),(1347,1080990366620901488),(1348,576525630670856271),(1349,75868286508046696812601370),(1350,131953878499355),(1351,1121502422638190752),(1352,517946396499173401),(1353,132506654728362),(1354,136903694753952),(1355,562985691509030944),(1356,4501487489178541875226),(1357,16643981405),(1358,1126033512673747122),(1359,4612194984015730270287),(1360,1080983221607956624),(1361,1089998118316605641),(1362,563016479981961241),(1363,1085496168627699916),(1364,15089999657227778498594),(1365,9187573055923462799573),(1366,62127709175825),(1367,16241320039),(1368,128654538793103),(1369,1085484072456175761),(1370,9187564044875917402320),(1371,106115221422217),(1372,1040453573807358087),(1373,819720010750189622),(1374,1094507216374653129),(1375,4722929499351238410332),(1376,576527830231138359),(1377,596749969572003696644192960572),(1378,136905439813848),(1379,12886179873),(1380,67078129066063),(1381,508963386433069073),(1382,7158129430352400441490),(1383,1427417854162500322854617336213607913999630402),(1384,1094503917571096746),(1385,833236304170188832),(1386,7785075503138941591602),(1387,127007485706263),(1388,576525631207882811),(1389,481935193277063238),(1390,10133700622),(1391,579423041480217957366827696266),(1392,72845971941027068830597314),(1393,136903694680181),(1394,1094477526137757862),(1395,136905439699145),(1396,999913480378474635),(1397,66498742345056558871937164),(1398,122059884716167),(1399,1597569),(1400,74961001694390886280839246),(1401,127008761045127),(1402,579418204780378410877723262990),(1403,67103352657658782212120650),(1404,8597155617033971507350),(1405,1121530463943221474),(1406,9224457533572756660429),(1407,55010737023469092134674464),(1408,74962256072982948446068768),(1409,1089993170111594694),(1410,571983612963129092403693584416),(1411,73148646090723461310627954),(1412,9224453029972793704618),(1413,113262180917326),(1414,8929061901822569136274),(1415,65289410557456870878118033),(1416,129205167054990),(1417,10402136078),(1418,127007485771918),(1419,8892375597402769924294),(1420,1040450825162973326),(1421,136903761952962),(1422,14563278913),(1423,113809520967815),(1424,1121529363693281496),(1425,9187568552323835470040),(1426,1121529364297220297),(1427,1121523865061171353),(1428,70428452388232080121061526),(1429,9224462011331243327658),(1430,563016481593065532),(1431,136904768684215),(1432,1090000314990715025),(1433,12886147105),(1434,409871000759697425),(1435,616566985867709920896671506464),(1436,127558852821199),(1437,12214575158),(1438,8670969627573507727499),(1439,6973445782741283242001),(1440,8670969628123868012742),(1441,932325396946477102),(1442,8892285521560992071823),(1443,121510599155912),(1444,43433863675930),(1445,4722875425365692899360),(1446,67103352657658782212120602),(1447,75264524655613069059784898),(1448,50031738871825),(1449,15089733922307694616582),(1450,563016478237302816),(1451,117269494144196338226946082),(1452,14942272563556993163270),(1453,4722659249284574347289),(1454,122105197422654854925770786),(1455,576523981604839483),(1456,1085463728873414798),(1457,927841586246377526),(1458,1126033512673779925),(1459,9224430486133851676826),(1460,1094503917571219669),(1461,6863008500583537836054),(1462,8191286724913870004363),(1463,8633913992245169733770),(1464,1085463728604979342),(1465,127558852821167),(1466,70730351734181270345859210),(1467,105563586011200),(1468,106113610752145),(1469,927809700543152142),(1470,932341891634348177),(1471,8597119583838905966732),(1472,127005405601962),(1473,75565021909394468820607146),(1474,9187347846252058566799),(1475,544755278406032920444406988938),(1476,481935743771074586),(1477,50029926785038),(1478,114363102011527),(1479,752161614132011022),(1480,68611041764138978644549679),(1481,1117021362663121002),(1482,8191327255111224582282),(1483,74961001712418476714745888),(1484,1121528814071767266),(1485,873796744135131270),(1486,75566829861463123251609746),(1487,8486502188486216564870),(1488,10134609952),(1489,1040432681274695830),(1490,9187320822455002849431),(1491,117111881121927),(1492,864793391291850816),(1493,75566534713553545852207242),(1494,127008761307302),(1495,9187347846802083086519),(1496,8855274904080005603375),(1497,4169256924873861890073),(1498,72543740526655808182812814),(1499,119311173279886),(1500,1035913683047768114),(1501,101167352037529),(1502,111608819572762),(1503,1121528813870399654),(1504,40213893525855643153111058524840132630),(1505,1117024661198004336),(1506,9187564019034172579991),(1507,113259361722383),(1508,62128313196576),(1509,131954281152600),(1510,43433863675926),(1511,355814610286411801),(1512,1004403330808021039),(1513,12886081569),(1514,35738154827808),(1515,7600896313664087523350),(1516,9150269676430694400089),(1517,131954348843055),(1518,9187320822455002652718),(1519,563010433473798199),(1520,62871743471229594778329103),(1521,1126031864010391722),(1522,927847080649941007),(1523,8929021365024385925136),(1524,8929174493463661822102),(1525,508965587872505870),(1526,6936818044912077586578),(1527,1126036262593773746),(1529,576511335140163601),(1530,563008783400951834),(1531,1094503917638443174),(1532,12416573610),(1533,131955220938833),(1534,869295893689606289),(1535,72542633271594239006277657),(1536,74962256181087484129280032),(1537,136349643128921),(1538,1117026313418793143),(1539,102265051127866),(1540,126452226637917),(1541,73450730043775005798588550),(1543,8670987641421523443850),(1544,563017029738184730),(1545,1278045),(1547,6936818044912077586583),(1548,53198639723788536736989320),(1549,101716638163086),(1550,563012081935450129),(1551,9224430507025579335855),(1552,36876296268389995665547306),(1553,129205167136943),(1554,136902151110816),(1556,1040445325188653191),(1557,11745239175),(1558,96768768532615),(1559,7158165463547868733606),(1561,1062978720112394410),(1562,136905573728423),(1563,136905439510695),(1564,8634116660276386717862),(1565,128655344214191),(1568,1121528814205984944),(1569,67078129041473),(1570,1004422026264764582),(1572,7969714102104837218440),(1573,106115489833113),(1574,599232500440079157037668876488),(1575,136904701657263),(1576,128105386918038),(1577,111612913737874),(1578,2031745),(1579,1121502422369714342),(1580,35737282199569),(1582,134704335896755),(1583,50033282474013),(1584,1053910488633172043),(1585,999917874935152787),(1587,96768768655499),(1588,38690238463189494776291419),(1589,1121529360605970615),(1590,972878685320454279),(1591,1080993118353318058),(1592,128104917229710),(1593,15637799054),(1594,136905372811440),(1596,545000433883217976),(1597,128658095595687),(1598,619028659481759488027248484486),(1600,1080977172481056822),(1602,3154329617),(1603,32437740740622),(1604,68723436568605),(1605,927841582420713487),(1606,1089933785946128398),(1607,481917598943272974),(1608,35738087718941),(1609,12953264273),(1610,62128581632032),(1611,15637864598),(1612,68727597850734),(1613,508965587872505926),(1614,544755279586764154399802687632),(1615,106115422724249),(1616,66526359715872),(1617,409860005374984217),(1618,73146875099735434166681735),(1619,136904768495769),(1620,8892389111500119351435),(1622,1053944579198673062),(1623,9261323982526869790862),(1624,73148498588871348504903814),(1625,752164363649351735),(1626,58034896359533268515733537),(1627,102816082411659),(1628,1126033510593151158),(1630,1085496168627699853),(1631,126456320450662),(1633,100617126535338),(1634,1121529363693052087),(1635,355810761995796494),(1636,101167352135833),(1637,8892389116999019921579),(1638,1094478076094898346),(1639,68727262109756),(1640,136355684073591),(1641,1094477526137757873),(1643,4612194984015327404091),(1647,136902151209135),(1648,8670843516337842946223),(1649,131957167513787),(1650,563012083009675324),(1651,123615100178949695544115210),(1652,869298093987963025),(1654,16241868923),(1655,1053969871388590215),(1657,133603012305043),(1658,1040432681274720431),(1659,6107144206),(1661,127006546452650),(1662,136905439903928),(1664,1121528813870375063),(1665,37783433413509929845137437),(1667,100617059246230),(1668,14966014030),(1669,1085473624813813895),(1670,8486430115490425069607),(1671,128658296397871),(1672,10469466139),(1673,85765866651662),(1674,486447588594638895),(1675,481918149437243418),(1676,481935743771074619),(1677,1116994974384054330),(1679,8633913996085943459883),(1681,66498447197151379519078544),(1683,6862891436130552897568),(1684,132506856513712),(1685,1053955575388168256),(1686,1085495067438088337),(1687,819734305005428752),(1689,97318524502158),(1690,576496490458308633),(1691,16108069005),(1692,106662896787594),(1693,136904701575361),(1694,9150620988538381877358),(1695,25840670916625),(1696,8633940975902601445424),(1697,128656685785135),(1698,936836693155233932),(1699,869298093920878737),(1700,137455598461123),(1701,102264246067216),(1702,4464648029931456340016),(1703,6936696433977169379421),(1704,78621188775968),(1705,14942425704639981224002),(1706,601697498894834647785387901073),(1707,15053106169082238533698),(1708,837770698042949747),(1709,136351656632410),(1710,111606604980283),(1712,999913480378695695),(1713,1058442681200550027),(1714,9224430507023834407051),(1715,932341891634380939),(1716,1117019164310954048),(1717,14351864159359312551942),(1719,1121529913650503855),(1720,562985691509096480),(1721,9224457533571481575594),(1722,72544035606993243659272224),(1724,4612230989720387510304),(1725,96768768655375),(1726,752167662586880050),(1727,14351864157160289263626),(1728,8855364982675394789468),(1729,1085473625619038365),(1730,127558852821169),(1731,132506856513729),(1732,1053968769527701568),(1733,4612194960923368480800),(1735,1085495067438227601),(1736,102264245534753),(1738,14942159963120948363279),(1740,4362567736),(1742,16712081561),(1743,576525630872313915),(1744,132506990354608),(1745,409871000759820320),(1746,1089973376754573487),(1747,131955220496465),(1748,1966209),(1749,1089999766509469807),(1750,8855495604659660652719),(1751,8855491099955487432747),(1752,136347495628832),(1753,977381183086575648),(1755,828762948562706567),(1756,9224236830799514796186),(1757,932341891634348167),(1758,1121524412534620214),(1759,113811198918795),(1760,4722929496600915697724),(1761,1040432681274704047),(1762,8855491048276226433056),(1763,1121528811387027632),(1764,1080992567254704207),(1765,3712052378169726105789533627088910),(1766,1053968764628787306),(1768,85770497556512),(1769,4058495386291120750603),(1770,1982587),(1771,1035927980054863896),(1772,7600923284684316868630),(1773,932341341542989959),(1774,131948845293658),(1775,131957100494959),(1776,1121528811387101368),(1777,102266796204086),(1778,126457662529583),(1782,7600635087846021267473),(1784,136905372598417),(1786,100617059180686),(1787,100617059221646),(1789,16242262139),(1790,869296994476359836),(1791,16711606425),(1792,132504104468633),(1793,128651451351150),(1795,8855364976077250953248),(1796,1080930988697796687),(1798,927843781712404495),(1799,131955220668463),(1800,132505111437488),(1802,8486430115492572913742),(1803,1089999768120082543),(1804,9664438288),(1805,7600761188086033276960),(1806,136351656673399),(1807,10470228001),(1808,7084252335878411911182),(1809,7600923335262992719904),(1810,1080949679992610877),(1811,1117005967486820430),(1812,3947959048583220944910),(1813,136351925075995),(1815,1116994972370542650),(1816,9150512885655724359712),(1817,122608029384762),(1818,136349643407449),(1819,4722915972057131122714),(1820,10201727009),(1821,74961001559291693955244064),(1822,6493974574008512921740),(1824,12483518599),(1825,1094506666081501295),(1826,8854941594276937990176),(1827,837769592356388891),(1828,66498483964537087903039633),(1829,594273483148730020290487509024),(1830,481920898216353809),(1831,136902150955153),(1832,136347495391259),(1833,927824546030280736),(1835,128658296504431),(1836,106115221397649),(1838,106115221356577),(1841,927784408151490582),(1842,927843780974084118),(1843,106114617417881),(1844,12483264539),(1845,1053944575707963435),(1846,837749804301860987),(1847,563012081935835168),(1848,66800715464475091397607563),(1849,927843787953528864),(1850,62266542727711770341138464),(1851,1085481873164558512),(1852,8892384612848294699153),(1853,9187428910495662760103),(1854,136905372811457),(1855,1080990366889271354),(1856,55616380669045303061651592),(1858,9150675058122189389934),(1859,1117019163908300858),(1860,105565599522880),(1862,73145768033852542499127324),(1864,1080990362393010288),(1865,1090003066655006832),(1866,1089997567486255182),(1868,1116994970424639603),(1869,102816686727315),(1870,106115221364881),(1871,3948044634570407501871),(1873,1085496165540429999),(1874,1053968769125048378),(1875,1053968767111782428),(1876,128658296397914),(1877,1117024664419237999),(1878,122060287369351),(1880,106115154428032),(1881,9150679538083524853894),(1882,79172421263441),(1883,4464621008332886638617),(1884,869298093920813089),(1886,563016478237351961),(1887,8855473078960982540406),(1891,113262583201825),(1892,126456722931745),(1893,70729761370772379223457818),(1894,864771402066083873),(1895,1117019165250478158),(1896,128655746220065),(1897,5030616993865470451630607920750618),(1898,136905372475552),(1899,126451958341722),(1901,4929105909737411996040937256116362),(1904,37783396511001387219771424),(1906,132503433502859),(1907,16778641561),(1908,58829979639825),(1909,128104917229738),(1910,12885639201),(1911,128656685785178),(1912,1035941176878686272),(1913,136905372663991),(1914,783676368243613728),(1915,126457662529626),(1917,475425800392079190192571941004),(1919,72543150100206419492331562),(1920,684613669854126137),(1922,569514684835354519770178641962),(1923,8855256894083166371854),(1924,132506856513681),(1925,9596829722),(1926,1094477526070509703),(1927,1094501715594895495),(1928,105565598990369),(1929,132506856480961),(1930,7600878297068635160590),(1931,1022419930287661190),(1932,136904701427887)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577354 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcb42da8bcd1781 0x146408e8da91826 0xb545ee80e504c2 0x9bc14d8cfd178a) (w 0x82442382f4823b 0x17fc072811d0c1e 0x90c3ce411d85aa 0x238c2f7426d8ffa)) (q (w 0xe7c2a442d58b06 0x1c6c4eb87d285eb 0xcb45a58e22865b 0x36a417c80e5158e) (w 0x2f6c5e28bdd023a 0x2662196cbc517ba 0x115e64a878d1d2a 0x115a423cbcd0f89))) (q (q (w 0x2f343e587bd0962 0x115e6ea8e0f108e 0x146422b8ee711d5 0x394196831119fa) (w 0x2f7410d811d05ca 0x476137829b178a 0x2b1c5e981451149 0x7a4054432d8306)) (q (w 0x2b1c5e9806103de 0x2a45e944578306 0x20c22b48478306 0xa6c1378cfd17a6) (w 0x60c547811d0bfe 0x26666d48eb088af 0xa7c5c28233178a 0xe8427042338536)))) (q (q (q (w 0x2622501cbad12be 0x2abc3f787cf105a 0x20c3128bad1306 0x260c22b85ff053e) (w 0x9bc6fd84e10466 0x2e9408e89e711d2 0x2d643e74a2f978a 0x1ec184830b0376)) (q (w 0x90c13e832102f6 0x1fbc3d3872f0fb6 0x260c5578e930f26 0x260c22b80e50c4a) (w 0x9bc6fd82330062 0x2f145d289e711d2 0x17fc14f8a2f1406 0x474262826f023a))) (q (q (w 0x8ce1048c6e823b 0x1a92185c98317a1 0xc8608e826f058a 0xc2061cc550185) (w 0x330a22bc0c31446 0x115c1718eb1049a 0x2cba190c32118aa 0x315c15181e308d2)) (q (w 0x3ac222bc2c10642 0xa8422b81c718aa 0x1d2190c2bd0642 0x30ba22bc62714ce) (w 0x71c15e8da51a92 0x20c215ec627049a 0x12d43bc45ff8b92 0x36dc72788de8d4b))))) (q (q (q (q (w 0xb04511824d062a 0xaf619082bd098a 0xc42348ef317b5 0xaf44cc47a7857a) (w 0x31d447888789063 0x1e9c15381dd1062 0xb0419082bd0c4e 0x20c60ee8c448f4f)) (q (w 0xaf401887a70185 0xaf6737875e8187 0x7443d3c1c71959 0x9340a982c118d6) (w 0xcf419f83f291bf 0xfcc1dc83f09333 0x28be0ee83309447 0x237e6d488df1d61))) (q (q (w 0x31d20a9cc5502a5 0x96c0a986d303a2 0x2eba46fc0c311be 0xc843144a8f8582) (w 0xa840f18cc49697 0xc840a982c105ca 0x54c5a58a8f0c1a 0xa9a0a9c8df0642)) (q (w 0x3f423f411d823a 0x262a160c367086e 0xb9600986810682 0x1b32190ceb70f91) (w 0x47415048df9a7e 0x2a3e0e682c5023b 0x36ba460c9771181 0xf3c6e449778486)))) (q (q (q (w 0x30e06189829697 0x307a5acc60f16cd 0x69410b4b678c1e 0x2e162b98650842f) (w 0x25621efc57307bd 0x20dc5ca49598aca 0x21c62b18870972b 0x28da147c635051d)) (q (w 0xd3c27a46358c1a 0x28de0c6887489eb 0x3782513c837144d 0x18bc6f64ba58596) (w 0x185e3178616975f 0xb72383c4c50e0d 0x15c44984bc18c06 0x1eb65a587ac9263))) (q (q (w 0x261a0ffc1b103fd 0x174437240d781ae 0x261e7078efe8dcb 0xfa460c0071181) (w 0x20dc18d403f86a2 0x18ee31d88648637 0x15ea32dc19f0cb5 0xa944da457b8c7a)) (q (w 0x130630e84c0854b 0x29c2432cef11e09 0xffc05b4a719306 0x65e4c18196816f) (w 0x1d122edc63d0bb5 0x18dc312463d8ae6 0x1d1631789a48c6f 0xa3a438c5c910e1)))))) (q (q (q (q (q (w 0x159c436428f8ba6 0x17fe31985fe90db 0x2afa06bc0cf01ad 0x18c448846338c56) (w 0xfe20d803e9223 0xa9220dc60d0ea9 0x14444b542a586ce 0x1e9430287aa8eab)) (q (w 0x2536036894c8c0b 0x2e324d2c23d1af5 0x1b448c4abf907a 0x2f6e2ce8474978b) (w 0x12a4251812f1a9d 0x1d5627d87548947 0x16ba1d1c3b90745 0x38843c74bdd8b7a))) (q (q (w 0x188409984c097e3 0x303c49a8b10981b 0x232c4cf859f182b 0x13142b980311ade) (w 0x2fe45074c1f8c4e 0xc440588cb040a 0x136c57d4a0f8ae6 0x283e2628c1f141e)) (q (w 0x60c7648a0911a1 0x1d946be8ef0983f 0x9bc527823504c2 0x1c5c4658205133e) (w 0x1304606812f027e 0xc43108251183e 0x12c42b7880b0ae6 0x189c3f687cf0fde)))) (q (q (q (w 0x2dca38bc56f098a 0x250c37e4c0d8a2a 0x16cc064809b04c2 0x119c23686a90122) (w 0x1414633876908e6 0xe440f48c73185e 0x188c3138b730396 0x15cc0188af3098a)) (q (w 0x30343fd85650f5e 0xc42b2871709b6 0x240c2c340c98ae6 0x4bc09f8a0e8a0b) (w 0x1fbc60f84b10982 0x18840648d6f0f9e 0x3262b980310ade 0x28f438bc2511a51))) (q (q (w 0xc40648ddf1207 0x21aa064c4c50ae6 0x240c0184a0f9c4e 0x240e2628ddf1a86) (w 0x21dc0c18a090de5 0x1e340a9875f10b6 0x307e03687bd10ba 0x2fbc1a88b6501ad)) (q (w 0x236c4b580130b8a 0x71c0e581df0392 0x8e42c382070a6e 0x1e841288c73046e) (w 0x240c3bb8c1f0c4e 0x186260fc4c50192 0x161c2a687cb0962 0x9446708eeb05f2))))) (q (q (q (q (w 0x188430e8c1f040a 0x131406487bd0f42 0x8cc6074c1f9206 0x30c62af8094984f) (w 0x10dc6b789c306a6 0x2bcc064862711aa 0x131460f880b09b6 0x81c5f14c3d9206)) (q (w 0x202c26d8627187a 0x307e48184c5183e 0x379423685151045 0x307c0188e0f1206) (w 0x26bc4b34c3d898a 0x389c4ea49af8ab2 0x26bc1aa87cb0b82 0x136c55e8c3d0b56))) (q (q (w 0x1bcc6f28e0f031e 0x240c60f80030062 0x187406487a10f7a 0x1f2a064c4c50c4e) (w 0x13143de86ad13a2 0xfd4328861d98aa 0x208c0ee83570522 0x3034018851517ee)) (q (w 0x16ac2da874f0192 0x189c04a854d0862 0x2542af8353098a 0x19461a984c50c4e) (w 0x189c1a984c51861 0x11ec0728bd69047 0x1c481c17106de 0x152c223805118a6)))) (q (q (q (w 0x240a4e8c4c50c4e 0x82c0038933009e 0x86c262862713a2 0x240e0a9830b032a) (w 0x4c14d802708f5 0x71c7728239185e 0xc4c481803104a2 0xd3422b815304de)) (q (w 0x35c21885ab08ba 0x2d941a88a9d0ca2 0x612481c6271046 0x1d820c2c18302da) (w 0x1dba4e8c6f501d6 0x272c4eac70301d6 0xba40c28bcd13a2 0x24cc5f64abd98aa))) (q (q (w 0x31e25ebc627088e 0x27444e588031c6a 0xcac0c182ab179a 0x2f5c55e825b065e) (w 0xc42f854d18aa 0x189c04a8c150062 0xdbc080847a9397 0x272c1718447000e)) (q (w 0x18745ce8c150006 0x194406b88231206 0x115c26280950a9a 0x2a745b2835306a2) (w 0x16ac22e85b50e9e 0x2a1230ec6270862 0x19462668c0107ea 0x3154411c0c91a79))))))) (q (q (q (q (q (q (w 0x189c30e87730e9e 0x272e2588d189207 0x2a162e48ed70fde 0x1f5c40184b10ca1) (w 0x3b3c1a28e87150a 0x31543128b3318aa 0x1c5b743458ee6 0x11ec1b78027005a)) (q (w 0x9bc1a2800301f6 0x324262890302a6 0x1d3c5b2835306a2 0x18743138431153a) (w 0xd1407d89e2868b 0x2440f6809a8ca3 0x33c0e584fd16de 0x2bcc3288b9d001a))) (q (q (w 0x2a745b284c50006 0x189c21885ab08ba 0x387204dc3450c3a 0x33e20a8d5b0962) (w 0x1e246008f091c75 0x315406484c5019e 0x18743b986270e9e 0x105604d8b33068a)) (q (w 0x5340a4804d02e5 0x31542628e30809b 0x189c04d8b330e9e 0x21f40408c728293) (w 0x5b2328caf30026 0x368c3c347898626 0x1e12481c7cb0fb2 0x132a4f1c6ed0572)))) (q (q (q (w 0x5243288031172e 0x1d3c62a834d098a 0x1d4c04d8b33068a 0x1de20a4c627082a) (w 0x240c25886f51d7a 0x4a328cb330616 0x2bcc43e81d50bd6 0x52454d86510062)) (q (w 0x131404d84150ea6 0xd14313874f069a 0xe4472e8c008137 0x13140678c551b0e) (w 0x18743b9874f0192 0x189c04d8153068a 0x9341088b808293 0x2e7400681490006))) (q (q (w 0x189c218809b02a6 0x220204dc3450c3a 0x1c8431a82f9113e 0x1fdc401876f134e) (w 0x9bc1698a790f96 0x54418688ae8293 0xbe45c18635049a 0x189c0a48e1d199e)) (q (w 0x80c13780c9098a 0x356c312414990c6 0xd340648af30292 0x16ac2da874f18aa) (w 0xd1430e87730862 0x189c54e809b04de 0x2ccc2ea8e1e8293 0x774694434d8306))))) (q (q (q (q (w 0x33c1a68c0113da 0x26c13781490006 0x315430e8773068a 0x13143138a9d0e9e) (w 0x189c449409b8192 0x122c5e440cf8136 0xd162e586248293 0x1bec3798c9b0df9)) (q (w 0x29a406743918dea 0x1ef409f8776819f 0x60c0b58e1e882b 0x17ae09f8a988bab) (w 0x18766938bc71a25 0x27ac03583cb0a85 0x6a477f8b7f11f2 0x19460f481ef03e6))) (q (q (w 0x1d3e3898dc10e41 0x5f40998c950f79 0xbc0368f070e9e 0x11bc21b846d0026) (w 0x8cc67182e30b66 0x194419582f9062a 0xc6d48c131c3e 0x179433288cf0062)) (q (w 0x7a40f7862717c6 0x13140648afb0bce 0x60c6128b32862b 0x3c1c64a8f148ca3) (w 0x2523a7c4c50ca2 0x2b404ac0671a6e 0x89a449c06d178e 0x3c52122ce19048a)))) (q (q (q (w 0x12c4136489f898a 0x393c0bf8cc713a2 0x3c1c3a7889f048a 0x7a418a86511126) (w 0x2f8c46781f303de 0x131431380030062 0x12844e842458192 0xff41ed817d02fe)) (q (w 0x1e0465186fc84db 0x9b418ac7690fa6 0x9b464a831484db 0x93c328426d913e) (w 0x1314613826d1c72 0x29d430080e284db 0x12c459a878681c7 0x1e3c2e88c428943))) (q (q (w 0x386425087cf0ec2 0x1e5a250c141192a 0x18063e9878110ba 0x18042508e150f79) (w 0x60c071819f0342 0x9b469c81290256 0x2bec067809b0192 0x189c2628c271972)) (q (w 0x7bc6398c6700da 0x179c12281e903c6 0x1b62122cafb0bca 0xefc2a144a19a5e) (w 0x381a2a1c6270796 0x179e0368651015a 0x179c1278e391c0d 0x120458d88cf0a86)))))) (q (q (q (q (q (w 0x13146d485f310fe 0x1d3e0f28c1a8bcf 0x179c0f081e70471 0x9b22f3c06d0e9e) (w 0xb3c136474f90fe 0x309c65c85e70e9e 0x9b606484c50c4e 0x227c432884f0c79)) (q (w 0xb2c3288be1098a 0x233c15581eb03ca 0x30c42a18be303e6 0x132a2f3c627098a) (w 0x3840b88c130baa 0x285413982e305d2 0x17cc24084610b66 0x2f8c61885430bce))) (q (q (w 0x26c22b84c50c4e 0xc40018da9019e 0x267444f426d84da 0x916122826c8bab) (w 0x5c4136cc131801 0x384618834d0a86 0x111c52e800305d2 0x236c21b8233184e)) (q (w 0x9145f785c51386 0x26c22b84c50c4e 0x2a3c2e242459b52 0x338c4df80130bcf) (w 0x35144c3463d8466 0x24cc49a81710352 0x30c410583130a86 0x54c0188457119e)))) (q (q (q (w 0x1d4c31e800301c2 0x131404d82450c4e 0x18f63138be303e6 0x1c34072806d1bed) (w 0x18f461382450e8e 0x24cc0a6474f898a 0x6b404a817090cb 0x6143a740958f12)) (q (w 0x26c22b80e1012a 0xc4c313875310ca 0x54c31e84c5184e 0x3ec683474f848a) (w 0x91431e874f1127 0x309c68388da848b 0x1b4386463d8006 0xc4c04a81851bee))) (q (q (w 0x309c46d886502a6 0x11bc31e80e108ae 0x16ac21b809b098a 0x1d3e31382450b6a) (w 0x5c46098e1f1801 0x13141058a5d05d2 0x9b2432cda908ae 0x54c1898095030a)) (q (w 0x2194119893311b6 0x2f8c61889710a86 0x38423085ad1b52 0x26c262846f0c7a) (w 0x1d3c31385ab086e 0x25622b82450b6a 0x1d4c4df85e705c9 0x29746918dd08467))))) (q (q (q (q (w 0xfd4017846f0b66 0x77c5998093035a 0xd942f9803f071a 0xd5458d89830072) (w 0x2400580e1174a 0x26c223800308ae 0x25431389af0a3e 0xe644bc4039898a)) (q (w 0x16ca122c89911aa 0x38c2139c43704e6 0xd94230803f069a 0xe41aa89c318aa) (w 0x8cc13982450016 0x26bc04d84470416 0xc400184c50c4e 0x344c6934039812a))) (q (q (w 0x61464e861c8467 0x11b45d2803f0626 0x236c5ce85c508c2 0xd54499803108ae) (w 0x131404a89af001e 0x26c00680e10c4e 0x91601c82090006 0x1184236803f0c39)) (q (w 0x2cba2a1c4c5088f 0x150c4e185ab9636 0x54c189818502e2 0x115c104804f048a) (w 0x3407089330062 0x3c1aa85210006 0x189c4d7809b0072 0x270a122c095098a)))) (q (q (q (w 0x6140b885ab088e 0x115c0a989e90626 0x3407089330062 0x3c1aa85210006) (w 0x25426289af0136 0x189c122854b00a2 0xf6c44f41858072 0x38e42628bc70192)) (q (w 0x11b401f8b1707ea 0x1484001803108c2 0x26bc04d800f06aa 0x152c1c78095098a) (w 0xe40c28627048a 0x11ec0f28872848b 0x9144e18b1b0be6 0xd5429081850202))) (q (q (w 0xe4003800f001a 0x26bc067809b0006 0xe626280950c4e 0x24720845b1ba1) (w 0x8e40488069035a 0x77c1fa8ab3040e 0x19444c1831317f2 0x1a445d285f30366)) (q (w 0xd542e2852111ca 0x94404d8cb911b6 0x2544d78039182a 0x38c2034c627098a) (w 0x4c16180851c72 0x1d4c0618879185e 0x1a40e382391dca 0x1314313803904a2)))))))) (q (q (q (q (q (q (q (w 0x21743c540c3812a 0x1b406187750f4a 0x1a40a981c70472 0x25401c8251182a) (w 0x3bca01cc4c50c4e 0x1a663a82c51062 0x23ea04ac1dd1465 0x270c2378095192e)) (q (w 0x3992034c62700d2 0x11bc01889c30ca2 0xa9c3d380e501f6 0xe4262862715ca) (w 0x213c30040c38136 0x1ef410e87ca830b 0x2ccc0c2807f1c1a 0x30143d380310616))) (q (q (w 0x54c15582c3058a 0x1f2c7638e4a830b 0x8a2122c07f1c1a 0x131412286010486) (w 0x54c018830b0192 0x111c297898a888f 0xe403481bd038e 0x7a406144478136)) (q (w 0x16cc4e1829b0be6 0x26c313846908de 0x61415340c3888e 0x1a422380c3012a) (w 0x1a601c809b098a 0x532061c38d107d 0x21743ca418580a6 0x2242223c7d10efe)))) (q (q (q (w 0x204445888f10ba 0x3ba452c445b80da 0x11a64e8817e88c3 0x242236cca30de5) (w 0x1d82297c009001a 0x31843ec454395ea 0x57c0aa841a8b57 0x1dcc06788228837)) (q (w 0x16b601c8da900d2 0x16b40f481e510fd 0x57c0aa82f28b5b 0x31b409485a101c6) (w 0x125c167847b12e2 0x38e07c809b0c4e 0x1f2c3fe85ab16f5 0xf6c1c98e088b43))) (q (q (w 0x187653c87bc8bcf 0x1fd445a80b70db5 0x2fec2d0861d0bce 0x8401380e310be) (w 0x8e4633806d0122 0x33c06484c50b5a 0xc03480390ee6 0x18bc0c98bf28043)) (q (w 0x1f0c3fb88b50db6 0x1f3c1ad8744816f 0xdd439687a30f9a 0x2ebc53c83dd0176) (w 0x64c03989ad13b2 0xe4c0ba83da81c7 0x386436a84cd1712 0x38e05b862f01c6))))) (q (q (q (q (w 0x1b8a0bacd9d10bd 0x1b522d6c5ab124a 0x18bc07183ff1512 0x1f2a071c0b70b5a) (w 0x5d4071c0e30c3a 0x33c06484c50042 0x2982010c0690072 0xcf46a4817f092e)) (q (w 0x2140098ecd0682 0x324c11c8c6700da 0x840018627049e 0x2262010c62704e6) (w 0x1b4042897910ee 0x5d6127823918ce 0x32443b8a790de9 0xa5c13d80c08b5b))) (q (q (w 0x63c075817b0532 0x1dc03d879f0de6 0x13142c785ad00fe 0x2e9462a40c1837e) (w 0x1c0a14bc9831b52 0x2f3a2d6c7cb0732 0x1f0437c85e791a2 0x30626285ad0182)) (q (w 0x3042d6cabb0ec1 0x97447d40c18192 0xe4c2ea8a871b7a 0x217c3b0807f031e) (w 0x155426285531bae 0x17542e885e68bab 0xc40608dd70aa6 0x8413982d302ea)))) (q (q (q (w 0x1314067803900d2 0x118425040218c4e 0x8405b80e30aa6 0xe406780c9098a) (w 0x286c3f7402180d2 0x2a1c0ac8664816f 0x36a4701885f0aa6 0x78c0ee81df11f6)) (q (w 0x78c0ee88fa8183 0x3b2432e875881c7 0x7740ef83311d8e 0x6540c18773098a) (w 0x8406080e31502 0xe406780c9098a 0x21fc328402180d2 0x3060f181dd03be))) (q (q (w 0x8e46248c6d08b5 0xc01d82cf092e 0x30943288bd3158e 0x21fc47540e38306) (w 0x30407181e903ca 0x154c7378a5881c7 0x324c3ce41599c06 0x13343818e1902eb)) (q (w 0xff46518a5f1886 0x1e1c3b785ab016e 0x1dcc0ac87cb0fb2 0x1ff44e587d282b3) (w 0x5643c087c50fe2 0x36a406484c501c6 0xc45e3895681c7 0x31d411e825104ba)))))) (q (q (q (q (q (w 0x8446d85c501c6 0x26c262803900d2 0x29ec2974021819e 0xe612882371dd6) (w 0x3842034c13f0bf1 0xa04dc3551566 0x5bc56340cf9126 0x6543cd40e38306)) (q (w 0x116e509875682b3 0x1da43cb82b10ff5 0x4d6259813488c3 0x2b322eacc031791) (w 0xbdc0a380531a66 0x1e6c5ff86ee828f 0x2a7c5c945e78f26 0x2f0c6ad8e1d112e))) (q (q (w 0x18f65ec84ce8bf3 0x1d7c37980eb1cc9 0x19764e88bcc8ca3 0x61e42d81870ead) (w 0x1a463ab85d10ef9 0x1ef43af846d0eed 0x1f2c4ca878c88db 0x1bcc1808d348e8b)) (q (w 0x260c3af87770f1a 0x1d4e73787788e9f 0x1e7e3c78ca30ddd 0xc2234c18708d1) (w 0x61c37a43998732 0x61e018807f0732 0x61c3b0885b0ead 0x1db21ccc03100fe)))) (q (q (q (w 0x208e6ad87851946 0x1892110c2210e01 0x323c3a948318282 0x111c30082430e8a) (w 0x38bc4354245848a 0x3b6a223c5d30ef2 0xd0c0e38df5140a 0x3d474047458042)) (q (w 0x2b1c6d6870c8ea7 0x3c5c2d1483f862e 0x2ccc23445a3840a 0x3124033882488d3) (w 0x11a401d819f018e 0x115c41f85a30626 0xd0c61580130e8a 0x115e1278d630042))) (q (q (w 0x1204234cbc908d9 0x300c1f18e2e907f 0x24a423485e71c6a 0x1d4c599883f0cca) (w 0x7840ef84c50c4e 0x11ec240819687c7 0x504262834f06de 0xdfc20e44699826)) (q (w 0x1ac41280ad08f6 0x3d443f885f08d2 0x7841f18c190352 0x31cc49e823903be) (w 0x136c262845700da 0x30ac00984370e8a 0x93c6b180210686 0x36b40a5878080d7))))) (q (q (q (q (w 0x1e5c3fe83171c4a 0x6a60cf8c48815b 0x2b42d183150076 0x12c40ca84cb0902) (w 0x1ac3fe87d30f2e 0x4c3a289830c4e 0x358c01083431856 0x14dc775406b849e)) (q (w 0x3122056c5890b16 0x3244184315904a 0x115e4cf83e39306 0x10dc06b847b019a) (w 0x30ac1a8836f0026 0x26c4e9885f098a 0x136c03583430d46 0x93c6b187450042))) (q (q (w 0x124459984ce81af 0x2b41fa80d70902 0x260c03586a30136 0x1ae12780210686) (w 0x1e343668b350ee1 0x2f7c3c940d78f1e 0x11a63ce87590f1e 0x29645438c1d0941)) (q (w 0x2c4c5ac45a3816e 0x216c3c385e7967e 0x1f2c3fe86e300e6 0x260c0358bd314f2) (w 0x1de2351c4c50192 0x1cc1248a970bce 0x1ef43ec87d30daa 0x131423485a30d46)))) (q (q (q (w 0x8426d89830192 0x2b922d1c06b17a6 0x179e0e388a703ca 0x2a5c3e5813f1065) (w 0x296a124c249098a 0xb1450c82a103d2 0x1f5a150c1c70686 0x1a8e3e786f51362)) (q (w 0x1b8436c89b10d81 0x8426d86a30492 0x2074650424997a6 0x2fec5e982490ff6) (w 0x166c3c24249898a 0x179c15080d70492 0x136c26285a3019e 0x9260358bd30042))) (q (q (w 0x160461785371b41 0xa861288343038e 0x217c11a820507c5 0x256c23d43e389b6) (w 0x115c2cdc2610b52 0x107c56683870b5a 0x21cc29b85590072 0x6f40f181c90b0e)) (q (w 0xd0c064885f07c6 0x94415080ad0846 0x131401084db0492 0x14144b5403980d6) (w 0x94401083430a3e 0x38d201cc2490072 0x217c035c4cf0c7a 0x3240018b331306))))))) (q (q (q (q (q (q (w 0x29e44ea41c989b6 0x724010424993a2 0x2b9418941c98072 0x3c321f1c1e303da) (w 0x14dc4bf8f17039a 0xf8c2c383170626 0x1a40be43178042 0x1ac7678e8700fe)) (q (w 0x260c2c38537199a 0x39ca034cb3309b6 0x78c0f682a715ca 0x13140e4831700d2) (w 0x2ccc01880210192 0x39ca034c0390006 0x2ccc018809519a6 0x5fa0e4c1e50006))) (q (q (w 0x72442f8b330492 0x1314034825d178e 0xc01084db0192 0x1522034c0390062) (w 0x15642c2883914fe 0x9742f98bc71636 0x1314313823d03ca 0x147c01083430192)) (q (w 0x2b7423d41c993a6 0xd544b8837f0b3a 0x2acc2ac8bc71636 0x13140e4858b0b0e) (w 0x2ccc01880210686 0x274c28f80390006 0x394c04a406980d2 0x333473a41c984ba)))) (q (q (q (w 0x162c18b81e303da 0x2ccc26285370392 0xfd401c80310006 0x1f2a0e4c02100d2) (w 0x13145e687bd141e 0x13b423d42499666 0x27544358481102e 0x10c412480e513a2)) (q (w 0x147c290885f06aa 0x13441a180c90a0e 0xc599803109b6 0x7242ac80210072) (w 0x72603483f512ce 0x148c59989831c61 0x7242c581e504ba 0x1a41fa89670ab2))) (q (q (w 0xc0108343098a 0x2a1c53c40698072 0x12c432e41c98fa6 0x1c0a0e4c1c9192a) (w 0x724124c76f146e 0x2ccc44f8b3308d2 0x154c35686248393 0x72403f84c51306)) (q (w 0xc8437941c98192 0x136c0e443178f8a 0xe400180310042 0x30d462241c980d2) (w 0x167c52a432192e2 0xc8601082c50642 0x30ca1f1cb331cc9 0xf8c4f4820900b6))))) (q (q (q (q (w 0x16bc2e283530abe 0x189c072846f140a 0xe40188003098a 0x136c03481c90642) (w 0x107e0e4882f0042 0x1fc30082431b95 0x9bc1f1831701ca 0x7241858321083e)) (q (w 0xc0188b3300d2 0x260c06484c50072 0x1a612289028073 0x1e9c018830b1a52) (w 0x73c262809512f6 0x2ccc010803909b2 0x1a418541c9819e 0x7b46338ae50062))) (q (q (w 0x2814281851503d2 0x73c59981c908e6 0xe426c84c5019e 0xdcc3b040698042) (w 0x1a41cc41c98ebe 0x2ccc3288b330436 0x1dc2122c4c500d2 0x1d643c786ef1946)) (q (w 0x119c2f943179666 0xdce28c83219e32 0x260c31285cb1045 0x230c11043999186) (w 0x5243b442218732 0xc5c110876d0dd6 0x30ec1b9846d1666 0x131459982450062)))) (q (q (q (w 0x8401c84d90192 0x260c578414980d2 0x93c4fa86c88443 0x1b40398239047a) (w 0xc041db83d0848b 0x2f246cc8443090e 0x369c3eb84cd0562 0x216c3b087d10fa6)) (q (w 0x2fac3c043179306 0x53c18b87790efe 0x230c11082450e1a 0x216c4a680d6829f) (w 0x35e0a7878f0ee2 0xec63387530025 0x2b1c0a7c24f131e 0x72c1b980d717a6))) (q (q (w 0x13140a480031876 0x136426883430192 0x35e03480210072 0x2f4c563814f1665) (w 0x2f2442841498396 0x53c5808196829f 0x13dc23d848115e2 0x7c43b984370ea6)) (q (w 0x13144c7803b0026 0x52403489830192 0x72c1a18c671a72 0x53e010803909b2) (w 0x133a0cbc1ab122d 0xbca0f8cbfb1306 0x4a40aa85a902be 0x7c42408c6d08f6)))))) (q (q (q (q (q (w 0x14bc1b68037032e 0x8e469c814f0122 0x35c262862718ce 0xe426c81490396) (w 0x6aa0a7c0210686 0x119c09581290836 0x93c2818cef08e6 0xd0c0a781e903ce)) (q (w 0xe426c81cb01ae 0x17e4035414f8042 0x134406484c517f6 0x13640a480691306) (w 0x53c01083430072 0x1d6407586ee82ab 0xbe46cc815f82fe 0x65e49483430c6a))) (q (q (w 0x366417c8b1305e5 0x1b40cb81ab97e2 0x93c4c78d550472 0x5240e580d70c4e) (w 0x841a1803909b2 0x554034814f1252 0x6a456381aa8293 0x119c43186810122)) (q (w 0x319c2818cef00da 0x7b40f582d10a8e 0x189c0a482ab03ca 0x35c0348343098a) (w 0x8401c84d90396 0x189c5898db88293 0x151c03682cf1666 0x167c06b81cb06e6)))) (q (q (q (w 0x136478c846712e2 0x53e01081490072 0x1e543cb8ce51101 0x18d417c831f0f1e) (w 0xaac1698983029e 0xdcc1678b330686 0x52428c8cef01ae 0x8401c84d90396)) (q (w 0x14041fe83dc81af 0x1bdc373827c8293 0xff42a18243146e 0x57c4c180c9098a) (w 0x52419a85011666 0xc459980390192 0x52603480d70006 0x1d7c3c68a370de5))) (q (q (w 0xc03484c50292 0x12c43e5414981ae 0x1d7c5d986f2829f 0x13145f28b3300fe) (w 0x57e03f87c482ab 0xc018814902aa 0x1a603484c501ae 0x140c233826b1c61)) (q (w 0x34a40f281dd04ba 0x2ccc28a8983098a 0x136403487170006 0x8201cc0390042) (w 0x20c2034c0391e26 0x324188815310be 0x1a426d8039174a 0x35e0108343052e))))) (q (q (q (q (w 0x132c71a85fb1805 0x35c70f8d3d1826 0x2e9403484db052e 0xe40a980210686) (w 0xfd403540d78192 0xcac0c181ed0b16 0x32414b80d7065e 0x1a426d885f04b6)) (q (w 0x54c0108343174a 0x166c2d6406b8072 0x6f44398559104a 0x8d468588ab028e) (w 0x8141d2852f1dd6 0x2b4211892b1622 0xc64982c91cce 0x1a426d885f00d6))) (q (q (w 0x1314313825b174a 0x54c01083430192 0xa5c6c040698072 0x1a41a18c931826) (w 0x8400180391cce 0x31ec61c406b898a 0x11b2056c24d09b2 0x7242628153030e)) (q (w 0xc40a9806b098a 0x2b601c8021015a 0x140c1ab818f0721 0x387c72c81df03da) (w 0x1a426280ad1c72 0x8426c803900d6 0x185c70d87d8815b 0x30417c83111826)))) (q (q (q (w 0x167c281803105e2 0x17b423383730b6a 0x189c28c8d3b0596 0xe4056877309b2) (w 0x38c2060c4c50042 0x9b4188890f0346 0x1a426280c1069a 0xd0c14b803900d6)) (q (w 0x1bb2056c0ad0042 0xcbc1a682f90296 0x60c71c818f04b2 0x30601c806b0c4e) (w 0x12c40608d7514f1 0x54c03480c9098a 0x8405684db0072 0x93433282388183))) (q (q (w 0x5fc018848100da 0x54c4e8865d1792 0x32616586f5031e 0x1bd40648a4d0fad) (w 0x1ef43b087cf0fa6 0x220466f40c982a6 0x275c5e687210062 0x63c6518a4d1006)) (q (w 0x1c0c3e587ef01d6 0x324060876f0ffa 0x1ac0348319098a 0x2b426d803902a6) (w 0x120443540218042 0x1a607a80d88073 0x2324385830d0f0d 0x136026816c80d7))))))))) (q (q (q (q (q (q (q (q (w 0x1fb2056c14f0f79 0x299a060c7c90ade 0x22dc11d40c98c1a 0x67c033816e81af) (w 0x2e6c10380d681b3 0x2e8c67a81d501e6 0x3ce036893081af 0x51e3cb85630f25)) (q (w 0x20020a4c5630fdd 0xb7c170830104ca 0x1dc43018798829f 0x114c406895082ab) (w 0x1e5c1fe878c830f 0x6a61fe8780832f 0x355a0d5c2510365 0x6ce26584cf07f2))) (q (q (w 0x25920e4c21503fd 0x7ae1af892f0bc6 0x9c467985e90b61 0x16cc22a86270a1e) (w 0x9c421b82c109b2 0x2c8a0f8c0210a1e 0x2ca20c3c511030e 0x162a110c0fb058e)) (q (w 0x15bc37942459226 0x1e042b0877e84db 0xb462b58718852f 0x1de4099813f0e15) (w 0xb4438841339a22 0xbc6723876085a3 0x22541f880570e0d 0x8460542f38ce6)))) (q (q (q (w 0x163c592430d8012 0xcd60108628862f 0xf0c4d0434d8c1a 0x182c51d43739882) (w 0x124423c439189b6 0x9221ccc0210862 0x9263e5879d00fe 0xe960fc828d0c49)) (q (w 0x21121dbc62f0c25 0xdec05c43d183f2 0x12441cd8ae08173 0x19ec1b3837b904a) (w 0x106e01081d087c7 0x2db220fc0211ba9 0xe2c1aa44438742 0x54c599438b96d2))) (q (q (w 0x1156258879c88a7 0x115e120807104f9 0x18ca234c0710db9 0x362c3f7446d8962) (w 0x2814152859088df 0x76628e81d9000e 0x2472152c0091949 0x8743e744738046)) (q (w 0x3840b5823289db 0xc42c189b31c82 0x2340d683bf08a6 0x125c249811300da) (w 0x2c7c5c68a1f1636 0x123407f88d9174e 0x54c0058009098a 0x2c58d848c8227))))) (q (q (q (q (w 0x1232089c113081e 0x54c4c184cf0902 0x8ce0ec8113105a 0x2b4a151ce7b0545) (w 0x54c08989551306 0xefc15182a6877f 0x2abc06480ff11b2 0x3afa119c2330436)) (q (w 0x260c11984c50e46 0x764089821b02a6 0x8ce07f8b1e83b3 0xfc20ecc1d9010e) (w 0xda4473802f014a 0x8e4262848d01fe 0x296089808d03a6 0x29605281d90061))) (q (q (w 0x120455f84c30d99 0x1e5c24680ff174e 0x54c4c1800b014a 0x125c24640a58226) (w 0x82a052c0a508a6 0x1c28641138542 0xa8626289e683b3 0xa8e37a85fb0e05)) (q (w 0xd360a0834d1ba9 0xefe1d08ae90a91 0x12a4253843f085d 0xe5e31c8e37072e) (w 0x31d2229c08b196d 0x28f431244c384aa 0x18c574805e89ef 0x18e04189b9073a)))) (q (q (q (w 0x2a5c266857d1221 0x112624084488a03 0x11e2282c1ed09f9 0x8145f1450d95aa) (w 0x18bc2bc86188a3b 0x1d8c3ad81f68a43 0x9ec0d880bd050a 0xc7c16f82dd02f6)) (q (w 0x7de31883010c0e 0x9ee13a8a770b5d 0xa1627d89c11635 0xd541bf8bdb0a25) (w 0xd544088021154e 0xdcc58d8aab1462 0x9aa1b9c51109f6 0x21843ca451383ca))) (q (q (w 0x9243a7807f0cea 0xb4c14186231666 0x8f426d8d870062 0xdcc2898285092e) (w 0x14446c285cf0066 0x9442e7803306e6 0x9262e7803306e6 0x1e6c70e8191152d)) (q (w 0xa0c12b82550dc2 0xa1611e85cb0492 0xe94457825f04cd 0x187c311861b1c3a) (w 0xc43fa823d0506 0x173c01984db0492 0x97c42542678b96 0xa141334523915e)))))) (q (q (q (q (q (w 0x840e8892c84cf 0xa141468522850b 0xcc14186231c3a 0x172c12482d30b9e) (w 0x2eb2142c031047a 0x26b43e4428d83ba 0x6446ad813f051a 0x95c12a86e10f36)) (q (w 0x9241418267050a 0x26dc70e42678b96 0x356c2e587f50726 0xcc01081d10506) (w 0xa0c6ad813f0b9e 0x282438042858492 0x172c0c18159031e 0x92414287c88a47))) (q (q (w 0x288c1aa45438b96 0x150c28a8b388a93 0x209471c817a8a87 0x172c3db840f082e) (w 0x173c01984db0d8e 0x99c2a18d5b027e 0x299407282830492 0x63c5284267936a)) (q (w 0x1f2454d8d188abf 0xcc26d87f504ce 0x150c6ad85cb0b9e 0x1f22133c2830492) (w 0xc40ac8e791d3e 0x13440c985230dc2 0x356c2e584db0fea 0x173c01982830492)))) (q (q (q (w 0x35441f845238a86 0x1f241b3892f0a87 0x99c2188523050a 0xcc14180211ab6) (w 0x172c12487b70b9e 0x99e5ee85ee8493 0xa1601883a50f25 0xe962f785bd0b61)) (q (w 0xc2291c60b1ae5 0x2964045857996a2 0xe7403183ef0942 0x173c0198021081e) (w 0x11e22bec2490506 0x99e21885c104ce 0x182c1d0896506aa 0x11e22c2cb1b0042))) (q (q (w 0x2d3c21885c1074a 0x2c6c2c283a589b2 0x173c01980210afa 0x217c2e887a905a6) (w 0xe922bec2830492 0x99a1d2cb1b0042 0x1d3434942678042 0x99c49783550ce6)) (q (w 0x1ea458d83a50c16 0x1624484820a874b 0x103c291839b0ab2 0x96c11e82848417) (w 0x277c2f2886f0356 0x1fbc30f86230c36 0x103c010820b0aaa 0xcc169885f074a))))) (q (q (q (q (w 0x15f412482830b9e 0x147c28b42858ba2 0xe9420782850a2f 0x173c01985d10afa) (w 0xa0c124885f05a6 0xa0c28b885e850b 0x12c422443a58492 0xa0c1d287ef14b2)) (q (w 0x1a62224c5d10492 0x11240c185239daa 0xa0c42f83a5092e 0x148c42f43a58492) (w 0x289a224c1830506 0x841a8848f0862 0x67434487928a47 0x1334141885f0ba2))) (q (q (w 0xfd430d87ef0962 0xa142918ab30942 0xe942e7803310be 0x9242e882830f52) (w 0x125c22484ce833b 0xfd430d819d0902 0xa0c124885f074a 0x676141824914b2)) (q (w 0x2342124c4b113f1 0xa0c42f84970ba2 0xa0c4b8885e850b 0x120414284ca874b) (w 0x296430d84b1074a 0xa162e887ef0506 0x2a1c30f861b18d1 0x1fbc1418a59033a)))) (q (q (q (w 0x15542e882850b6a 0x173c01982830c16 0x173c19a8032850b 0x362c4474285850a) (w 0x152219ac88d0d52 0x39bc3c743a586ce 0x299421883a48893 0x26ac39844a18042)) (q (w 0x13da2a4c1b1036a 0x31540a98d8710be 0x3a3227bc8fb0a3e 0xbe45c5871f0192) (w 0x7b463988b100da 0x68460984f718ea 0x23ec2fd8a170306 0x2eb41b3898089ef))) (q (q (w 0xc440f688b08afb 0x69e27b88fb034e 0x2b0a27bc1ed0661 0x147c6398c55013a) (w 0x304c47e88b105f2 0x23ec27b81a71452 0x18bc4c4409d8bf6 0x3fc4bd8b6e834f)) (q (w 0x1f5a2c2c00703a6 0x16145cf84270bd6 0x843e4807f0062 0x166e03687f50c0e) (w 0x19dc0788b5b04d1 0x1cdc05e80050caa 0x1e6c4c182830f6a 0x1adc16e804102a6))))))) (q (q (q (q (q (q (w 0xb7600c858f0c0e 0x7c416e85851da5 0x5ec03680e50b36 0x1fd430382d302fa) (w 0x1fb42b489831d0a 0xb763fa860702a6 0x54c3cd83011005 0x147216ece5105ba)) (q (w 0x25b437f451d8c1e 0x161638e81530ed6 0x324c36f82bf1421 0x202438e459b8ea2) (w 0x17622cdc59b193e 0x18b43a887f90066 0xc44674459d8ff2 0x54c3b589530e3a))) (q (q (w 0x167e37f825f0faa 0x1dac0c1807110e9 0x167c36f86ff02a6 0x167e3a8859b0b3a) (w 0x16142cf8d830b39 0xcc4dd45858b36 0xf441cb87f88b37 0x54c3b5823d04be)) (q (w 0x1ec439a80050d36 0x2b5c0d287eb142e 0x6403b80ed0dfe 0x216c0bd8ca300da) (w 0x1f1c0a9876b057e 0x1e0c6ea8751027e 0x1b7a1cbc7d50b0a 0x1e0c3a8839716a2)))) (q (q (q (w 0x19c42cd87d50b0a 0x41a1cbc7511baa 0x66c52543d19306 0x1d422c2c3970f32) (w 0x6661cb89830332 0x16122cdc57307a1 0x145a2c2c7d5130a 0x1ffc0cc87f9082e)) (q (w 0x1bfc2c284810916 0xe5c1e845859baa 0x12b41fc868c87a3 0x1a8448a84cb099e) (w 0x16142cd87c68b3b 0x16161cb8dd50ea2 0x1ffa0ccc34d0331 0x1e6415582b90a62))) (q (q (w 0x1d442b887eb072e 0x1bfc0cd8983102a 0x161436f83970f32 0x66e3a881990ff2) (w 0x66c1e8c34d07a1 0x14c64f387828337 0x4e40bd80bf0951 0x1a7407a83e28b0b)) (q (w 0x1f1c654841711de 0x1fcc2b887eb0ae6 0x66c00187510ada 0xf440cc87f90f66) (w 0x1fcc2b684568333 0x1d443f087b10e6a 0xe5c3cc82bf1306 0x1f1a1e8c1990dbe))))) (q (q (q (q (w 0x15c43f58573112a 0xafc0cc86df08ae 0x1ec43f089830f32 0xf8e1cb87510e6a) (w 0xe6c1b3882505e5 0x66c00187b307c6 0x1f1c2b887eb07a2 0x66436f84570ae6)) (q (w 0xe5c4c18799057e 0x1d4439a87b10fc2 0xfd44c488008333 0xafc4c187d50332) (w 0x19c40834199872e 0x2734588419b9baa 0xe5e15f819901ca 0x13841e8c28d1c2d))) (q (q (w 0x19c40198d670c4a 0xe5c6fd81990406 0x37ec3388033160e 0x2a4c3fc4397872e) (w 0x6640838e170ac2 0x41e3f98dfb0ce2 0x14540e5825107c9 0x27612a809c87c7)) (q (w 0x385a1f2c22d11f5 0x41c2708dab0afa 0xcc31283970332 0x210a019cdfb0ce2) (w 0x267a083c0290046 0x41c34e8b9b019a 0x6643d983970066 0x15841f187f88067)))) (q (q (q (w 0x81427087f31b56 0x24840cc40cd8332 0x33b438e8131060e 0x1e621cbc7831002) (w 0x8f40cc8a97049a 0x1e0c40083970306 0xe5c0368c86872f 0xe5e3c1871d0306)) (q (w 0x5ea1f1c5090f31 0x22ea284cf0b15ae 0x2f9c3fc840b0ce2 0x166e18c819904aa) (w 0x1bfa1cbc3971bf9 0x77c19881a114a2 0xb4c1cb8f0b0472 0x166c0a9876b0332))) (q (q (w 0xe5e40085fd07c6 0x385a1f1c3011a2d 0x3360cc8205019a 0xf9c26f8b671c2d) (w 0x66406682371702 0x33609f87830336 0x15bc1028b810fd5 0x1e0c06687c71b56)) (q (w 0x1f540cd8199027e 0x3341288198819b 0x7a41f4850287cf 0x4fc3c18b1103ba) (w 0x15843e387f30faa 0x6641f387f90aca 0x1fe21f3c0cd0336 0xf9c3f5856304a2)))))) (q (q (q (q (q (w 0x3360cd8199019a 0xafc3ea89850981 0x13143e380cd0c42 0x17448c40cd8336) (w 0x25cc48a43e787e6 0x166e28888fa87d3 0x74e0e981d5051d 0xe5a2cfcc710b15)) (q (w 0xcc3c183978c9e 0xce0f980cd057e 0x385c27080cd0af9 0x168e0cc819b1b56) (w 0xcc2d1808b1629 0x66c70b8dab0332 0x1ecc2df892e8067 0x21dc37f86c7019a))) (q (q (w 0x1a7411b806d0ed6 0x8d40ea8c291ace 0x15843fc8e170332 0xcc0cd8dab0fe6) (w 0x8dc0f983968067 0x32321cbc2bf0332 0xafc3c1839700da 0xce01980cd13ce)) (q (w 0x1e64314860f11c1 0x33415f819904aa 0x14220ccc033047a 0x1fac2b287c7057e) (w 0x66c0cc87f90ac6 0x33432785308333 0xf446d540cd8332 0x66c01980cd09c2)))) (q (q (q (w 0x3360f4873c8067 0x66618c89831a69 0x4720cdcbf919e9 0x164c2db879b17f2) (w 0x1474268819b04c2 0x81454981d50bee 0x79411a42bf82a6 0x1e721cbc20503aa)) (q (w 0xe5c08e88ad057e 0x54c0ea826f0066 0x1e3a0cdc2050336 0x3940cd87710576) (w 0x54c44d88c700da 0xafc10384d6857f 0xafe0a981d50f16 0x2fdc0f481ed1b85))) (q (q (w 0x66c4d4439783aa 0x44c3cb43d1872e 0x1e3445686250aca 0x2fa44da8a41058a) (w 0x370c11a8c670b7a 0xafc1cb815507a2 0x1cfc0ea89830336 0x1384541411382a6)) (q (w 0x55c61641558226 0xb8c1748c5118fa 0x7543c5815505d6 0x1cfc08984e110fa) (w 0x141467a415582a6 0x75408984e102aa 0x138408a81530e7e 0x5560a981130e7e))))) (q (q (q (q (w 0x223c13880fd1135 0x54c39f808d0116 0x3b94048419b82aa 0x1cfc0f688c5004e) (w 0x370a013c1530336 0x1cfc013809184a2 0x10043cb402782a6 0xd5c4ac42bf8d9a)) (q (w 0x34ac15f879485d3 0x66c3c680270226 0xd9c3c6402782a6 0x1e5c0f488c505d2) (w 0x75401382390d9a 0x8e412881530e7e 0x54c39f81d5004e 0xd9c039878c804f))) (q (q (w 0x8e40a981e9118a 0x1b3401381d500da 0x1cfa013c1530e7e 0x66e0138153049e) (w 0x263c447827109ad 0x554013819b18ce 0x54c3c5873f03aa 0x3fc07e888e804f)) (q (w 0x159437e419b82a6 0x16dc31585dc857f 0xe5e18088f285d3 0x7aa1e8c5c714d5) (w 0xd9c17941eb86a2 0x23dc24f85948803 0x172c2db8265165a 0x131c253449f8bfa)))) (q (q (q (w 0x12bc45043d987b2 0x9b437c44c7895a 0x1426317870284db 0x351c37e85670dd1) (w 0x74401945318d66 0x52e0a5803283a3 0x172c37a85091055 0x1bac70f8e4f0e02)) (q (w 0x14260ca86ef02a6 0x168e36480730ebd 0x16a637080730f91 0x16b61a1833f16cd) (w 0x12122d9c1930dc1 0x183401945bd827e 0x178e4d980328bb3 0x36a462a8e7d1305))) (q (q (w 0x179e28f887e8bcb 0x363a2f4cc5d08f1 0x97c51645ed8a0e 0x2bbc58d868884bf) (w 0x32243ec45f99306 0x156428f899a8bfb 0x17964c185e50bf2 0x36a220dc41b0065)) (q (w 0x1d822f2cc550bca 0x13dc47d45f996d6 0x18062f2862489ef 0xca306c5e51511) (w 0x9c3c9430d861a 0x179429346138616 0x186e4cf80308a4f 0x1f2c3de821d0eed)))))))) (q (q (q (q (q (q (w 0x1bba315cb490c4b 0x393c71c462d832a 0x94c24d462f9c3e 0x18c62f28e028937) (w 0x273a31ac2651319 0x179456046398102 0x193e2f28ad88c7b 0x31e2328c07f0f41)) (q (w 0x17941a246558666 0x16be2d78032868b 0xca2d8c5b10065 0x136c019460b8c16) (w 0x170e2c785c289b7 0x138232ec8630065 0x169401944e18b1e 0xc8e2f283228b4b))) (q (q (w 0x9da18ec5e50639 0x163c21c42778b1e 0x133e2f284ce8873 0x1772265c5e50995) (w 0x10c401945dd8bca 0x10d621a80328863 0xca21bc4370065 0x179430c45998b32)) (q (w 0x18562f286148c33 0x1322266c5e50999 0x163c30844c98bca 0x9be13780328c23) (w 0xca2e0c5c10065 0x179418f427184e2 0x19962c788ac863f 0x25ba26fc58f09bd)))) (q (q (q (w 0x262c01946718b1e 0x19de4f480328ceb 0x2c0a344c97b0065 0x2aac01946998b1e) (w 0x1a8e2c78b228d3b 0x2a8a10cc2190065 0x179414046ad8b1e 0x143e28780328503)) (q (w 0xca359c5e516bd 0x163c57346b79392 0x1b9e2f28b5a8dbf 0x28aa374c58f1619) (w 0x163c59046f78b1e 0x1c5e2c78c368dff 0x367a38ecc050065 0x163c29e47358bca))) (q (q (w 0x1cf66a480328a7b 0x282a39fcb9d0065 0x2b4401947458bca 0x1d3e2f28ace8e9b) (w 0xca3a8c5e51c6d 0x17945e8475b9c86 0x1a562f286948ed7 0x3a523c1c58f19a1)) (q (w 0x163c34547998b1e 0x1ec62c78cec8d17 0xca3d9c58f1b49 0x163c2f047b599e6) (w 0x16462c785908bc3 0xca3e3c58f1961 0x17941a447d59d66 0x1f862f28b048693))))) (q (q (q (q (w 0x2fca1fdc58f07f5 0x1d401947eb8bca 0x1fce787803280eb 0x2b120b1c5e502c5) (w 0x163c19947f98b1e 0x1b4e2c786d28667 0x1a823ffc58f1109 0x179413e46a18bca)) (q (w 0x20064bf803284fb 0x2caa404c58f1351 0x17946e548118b1e 0x208e2c78c4c902b) (w 0x4d2415c58f1661 0x163c6ea41358bca 0x20be2c78cfc905b 0xca16ac58f05a9))) (q (q (w 0x163c2c142e585ca 0x20c62c78a028b07 0xca41fc58f11c5 0x32401942c18582) (w 0x9162f282448193 0x53a422c5e514e5 0x84019414f8b1e 0x6ce2f281b28043)) (q (w 0xca0f8c1f10065 0x179422b427384e6 0x61e2c7818688af 0xca1c8c3910065) (w 0x9ec019438b8716 0x36e2f280da84f7 0x1d02280c5e50a01 0x17942ce47418bca)))) (q (q (q (w 0xa962c782a48b3b 0xca250c4a10065 0xe64019426784ce 0xdce1b980328733) (w 0xca105c20b0065 0x163c0aa40338a46 0x148e2c7865482ab 0x17a22c7c8530f01)) (q (w 0x227435380fb092e 0x18022f2c627058e 0x9543aa45e98b9a 0x212e60984ca8cab) (w 0xc7a27bc25509ed 0x21ac3814851855e 0x21861fa84cc90a7 0x218e3bb856b0efd))) (q (q (w 0x1d7a432c82d0c01 0x28f4300486f8c1a 0x1f3a43cc79910e7 0x17d42a68c210c82) (w 0x78c47d464183e6 0x190243ec25518ce 0x17d429c8879147a 0x28f46e686008c83)) (q (w 0x17d41a248798bea 0x14e432088789103 0x2e6444087f48c83 0x350c4f784e10ece) (w 0x18442ad82030062 0x21e629c864109c2 0x177a440c1d509ad 0x16dc04e87950562)))))) (q (q (q (q (q (w 0x13f45df85070fea 0x1fdc2ad87d109c2 0xbac44087670b9e 0x1eac43c820f0422) (w 0x83c0e585390c82 0x21e629c864110f2 0x8b65df822d0b35 0x18421f2c3e509f9)) (q (w 0x18343bc44fd8a72 0x125c080459b8eee 0x224e2fa8600910b 0xc444fcd430c01) (w 0x13842fa8b9907f6 0x13f42ad82030c82 0x15b401844fd8a72 0x156c4f784fc914f))) (q (q (w 0x13f6320853909c2 0x220411683fb1125 0x1384107834b05d6 0x8442ae855b0c82) (w 0x177a449c53909fa 0x15ac20985b7110e 0xfec43c889308b2 0x141c1758881045a)) (q (w 0x138410783e50696 0x8442ae855b0c82 0x9122efc53909fa 0x180422c84130b6e) (w 0x17d42ef832b0556 0x220411683fb0786 0xf941a5857f05d6 0x156c32084e1041e)))) (q (q (q (w 0x13f410882e70aba 0x356c300422d8a72 0x8347728210848b 0xf9629c855b0bb2) (w 0x91227ec23d1d45 0xf9429c85f51dde 0x21bc3b34245845a 0x1f2c35f878c8aff)) (q (w 0x1dfa2efcd410c1a 0x225a2cdc5df0b36 0x177e3118b931842 0x8f412a86bf1a55) (w 0x1764431855b041a 0x190629c822d08b2 0x180432081cb18cd 0x7cc2a685f50bbe))) (q (q (w 0x176429c8211041a 0x1906122822d07ca 0x21f442f84fd0b35 0x8441f282450c82) (w 0x176429c855b041a 0x18343ca4245845a 0x3a8c10644fd910e 0x8b42ec85390ab6)) (q (w 0x15fc15884fd04aa 0x176429c855b041a 0x177c116824507ca 0x14e40f9854d0bea) (w 0x1e3a27ec22d07ca 0x13f43b082b110fa 0x834108824507ca 0x14e4116855b0bb2))))) (q (q (q (w 0x6741f2876c848b 0x1fd43c287d70c1a 0x14e42ad82450f92 0xf0c0d5822d0bb2) (w 0x1764106855d0ab6 0x1802116c539045a 0x2e2c75342459d52 0x6ac10743e58c02)) (q (w 0x1574313840f15d2 0xf9227ec539045a 0x3741c043e58a52 0xf940b880cb018a) (w 0x13f40f6832b17a6 0x17d426b8529048a 0x1b41a983cb132e 0x287c00982310112))) (q (w 0xb9c2ec82ed0696 0x8bc47d821105d6 0x2ba410783bd07de 0x8b4313855d081e) (w 0x1764270857d0a72 0x103c5748211041e 0x8b429c86270aba 0x62c5390ab6)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14966702233),(2,14794586003383372562438),(16,1826930),(18,127008760782983),(19,127005874454574),(21,109413756493959),(24,1425454),(25,1121522765348323442),(28,119305400967200),(30,62871558931738411075223692),(31,72845750544066088493662353),(38,66497856892333821558685842),(49,8191291231262745960587),(52,7748434236364347834515),(53,102265050898493),(58,14832746610),(72,1085494516138827951),(73,113261375783055),(74,12282372246),(77,8892285518812213018769),(78,72846414577305448010981467),(81,66498631664601462463430801),(82,136903090692231),(83,62871263855890825760309384),(86,13825187918),(91,126456052023415),(92,136128400686889749762659555718424179056646),(96,1117019165250486383),(97,321265106447908639050821812313487859351688),(98,16846266539),(99,8117414157133615882380),(100,13893066866),(102,15503769777),(103,14966775961),(107,4766938247725361725835215040094342),(108,66498484090637877469454481),(109,67078129066031),(113,8117432186925086769185),(121,644071375254183978),(123,1040432681274515591),(131,1058448728514551943),(137,1058472918306521134),(138,127008761045162),(142,1121499123901980838),(153,12483526683),(154,302087596088727844233173794845),(160,1523835),(163,1080990367291924544),(164,126452159619183),(165,9223935049486467301435),(167,36876480542149558088843290),(168,1116992773615968284),(169,1581239),(170,1040432126954569774),(171,127008761110705),(172,136352327729185),(175,1080977167783157775),(176,837748698682490902),(177,619028659444811953929548398624),(186,84122371326016),(188,50583642390587),(194,102264984453263),(195,75264524642107217510154355),(203,1080977173152145472),(204,35738154885145),(205,100615448510528),(206,132499137585207),(211,68725584298016),(212,1080966170586767418),(213,136905372598447),(217,123315045737118949758746656),(221,1819509228529090594),(224,2089335797133173826439968242941962),(225,1324087980348203014),(226,1324114369164140550),(228,32040223802816536785543178),(232,15772401778),(233,999899734335611001),(236,8634008573885799587975),(245,8892330556458224074891),(248,1053956124540297330),(251,55010736960404953053265946),(254,74960263689511699854344224),(255,32040223802814887383883786),(256,10994736881380184383498),(261,4888642615819942615468230025756786),(267,106115489800337),(268,1062978720179503218),(270,4612095881731566329888),(271,49482385825851),(272,75264229494202588986794137),(273,62871780292669494613074056),(281,113811735560327),(292,68725584314427),(293,277328793864097632646026510352),(303,1085497266461483153),(307,9224493551923542573170),(308,11289920813158069854226),(309,1121528813870317752),(310,1035941174194331672),(311,102816619585650),(312,100617327632498),(313,1126024164207124594),(315,100067571810419),(316,34730016632954332886450009156426498184),(317,619044981197912983226559905906),(318,2231312664359215139258764009668622),(320,170161456621576387110593497139729249402946),(322,126451823632439),(323,6751864151085607673888),(326,127008761307313),(327,1035949972367917177),(328,132506654998704),(329,517946396499173414),(331,1080992565912526906),(336,15772278971),(337,10201554968),(338,6863013050369096867955),(340,1080966727188471920),(349,50031738667022),(350,62266394888008314709786656),(351,1080947480902361112),(352,8523395674982824697970),(360,1053955572972249116),(362,1121512318041210995),(365,2474736252199820223822533891555370),(366,74962034928262032564641824),(370,6899906522572792053874),(372,4612231018861204144216),(376,102266795638811),(377,69823657410005444494672066),(378,9224435015573210218635),(389,1004408282301333551),(390,1035941174060408946),(394,61662374857708949526962312),(395,1121528812863561843),(397,8486502194534202065096),(398,35738154893360),(399,35738154893344),(400,9187523510829466452143),(401,35737886392352),(403,999912929817378960),(406,8117432186374928293921),(409,1117005965138223182),(410,594269252683394874094970593312),(413,194621209395299),(418,67078330368055),(419,547235088747981597242526105736),(420,9150621010532305682566),(422,123),(430,1468229558448218118),(432,1121523315976560841),(439,1035941177416278150),(441,1121528813869990002),(443,941311152100073486),(445,596758131518787415624314798233),(449,1049465170840576134),(452,999917877821104281),(453,8671010165468115255410),(456,1058472916428152946),(458,2028466290842674116885172300431366),(459,37783433350432045056516122),(460,117108257243250),(465,128656887890123),(466,69823657391990495759581326),(467,128656552321162),(468,128656686538890),(474,7600923351755667136544),(475,563017031416119388),(479,75566571647585086510588043),(484,36723858606824665919647665611294736520),(488,563016481593237611),(492,302090618403335435850019512346),(495,43435675926575),(496,1117012018358452376),(497,4612167939325604216858),(499,8634076139426088837262),(500,2028461336664185536115473922473990),(501,122059751022787),(509,136351656632435),(512,8523395679932305236162),(521,1117021364273741935),(522,113262180548635),(524,72845344589573134576918664),(525,1925234),(527,1826939),(528,131955422773392),(529,117112015798416),(534,1522266157712302098),(535,1522279351851835410),(536,14295916658),(538,117112149532786),(539,14161174642),(540,116562393710707),(545,8670969627573507973259),(546,8670969628123867521163),(547,6862873411290910900256),(548,7084112736385598226464),(553,113812004266123),(554,105559358136384),(555,272377034223537003753420095505),(556,128656685891695),(557,9150449853955188408377),(559,73752592536779443454320793),(560,9150666030035837517881),(564,1080943082922696719),(566,563016481593196635),(567,69517404051404735983771680),(569,999913480378310791),(571,8191300236812263563411),(578,43433863626774),(582,118761148833927),(588,1121515617918664857),(589,9187347839653445312657),(591,37783396492986988374745143),(592,69823436008539764414333042),(593,465513817596995778698006904906),(602,56220363837385566910365728),(605,7158178969948368552070),(606,1085496168627699915),(608,36876333089811752148008986),(609,1121528814071455919),(611,14315123812294747291714),(612,6174736464),(613,6174736416),(614,6174670880),(615,5906235424),(618,194620672491619),(620,15705358563),(621,129208120270962),(622,132506990731457),(623,15436898419),(624,15705333875),(626,37783433413509929778028603),(630,69517846773262505013010464),(634,122059280818311),(635,1085496166010183840),(637,136905372786883),(639,4464643554371321651225),(640,4612194975767178207264),(642,127008761127078),(644,5608463280830771634200),(646,549710664971540758177021583410),(647,999917876814176370),(649,1121528813870317745),(651,136905372664016),(653,8523368653936024666248),(654,1080993118353318063),(656,37783433377478933802876977),(657,614080523629902323574029008952),(659,309521886154502435021900972058),(660,126456051982451),(663,113259563843727),(664,58337607492837085465665560),(669,1130528314731618442),(670,138003944398963),(673,67103057766500562993897504),(674,68725584314397),(675,101716570980494),(676,128648968003619),(680,10133700634),(681,1035941176207663182),(682,1053968768856678506),(683,123615579938415747535069194),(687,3691200537),(699,37783396492999086425464920),(700,95663619006481),(701,36876591438802726049742880),(704,132503433502890),(705,119311172780147),(706,549489187284582419),(711,8855301948774091194429),(712,113809520910451),(716,138005152686194),(718,123314123359377918959812633),(719,1085481871218172046),(720,1080992567254810638),(721,927841588460568591),(722,138003944464498),(723,100617059385494),(724,1117005966950203407),(725,128651182596171),(726,129205704024239),(727,1126034061355532402),(728,1099002567986659442),(729,136349106503713),(733,8855495625551522644155),(734,409871000759820310),(735,122060086124691),(736,136905641074802),(737,16443408499),(746,9150269669831745331232),(747,37783396511001936975593504),(748,16845856882),(749,37783433413497283649437728),(750,545000433883349080),(752,122055388356723),(753,14899699826),(754,1130540408151400601),(755,136905372401817),(756,67077927714919),(757,4501487489178541875259),(758,1085481322602963049),(764,837769589873180694),(766,49481983082525),(767,67078330392679),(768,8188248174),(770,15705071739),(773,16846250098),(776,138004414283891),(777,1004408282301644864),(778,563017031416119356),(779,563017031415988284),(780,563017030879117372),(781,1058448728715903022),(782,927810250634805326),(786,7600896270784342122528),(789,7600896263636308459546),(790,105563317084184),(791,136902150914081),(792,15704440942),(793,563016481593196636),(794,4612203968122623287322),(795,549505682912428097),(796,61057211016662830317445259),(797,69822624243666292723646496),(798,67077927714871),(799,14351864145614343323654),(801,14499438098204019736582),(802,14647012050793696149510),(803,1747451634491162658),(804,14942159955973048975366),(805,15089733908562725388294),(806,1842027226665943074),(807,64878904459323),(808,113262784274447),(809,14462490561363849658374),(810,9187564043224099520687),(811,3318039),(812,4612235521361185693788),(813,4462667441652123926058495919726737),(814,7158178972145177116786),(815,66526628143177),(816,297135835857880420980431011864),(817,2332724720236450689190755142156294),(818,1116998268691046464),(819,3186983),(821,3350823),(822,3186987),(824,1121523865061326963),(825,118761216139399),(826,1017928977057505394),(827,8670811988389457387634),(829,127008090218646),(830,9664684065),(831,3350845),(832,124804368777350),(833,3549773293393632533466952254095386),(834,3187015),(835,14647165200672710262850),(836,842273746773524594),(837,1117005965272440910),(838,15052993570294320398402),(839,4206317070399232958482),(840,1035930181091385402),(841,1035908187906162790),(842,67078330368103),(844,999917878760751219),(846,9187564043225643262066),(848,50033081294880),(849,9187564043225978830963),(850,6862837382493355065376),(851,136901480038553),(852,1080944184179867760),(853,702641815480746012),(854,1040453574210429043),(856,7969817686545534206097),(857,63229301415995),(858,277331515939597768003812868140),(859,129208120033394),(860,3154296849),(861,1053922586415644778),(862,657604719695413264),(865,10470162465),(866,131957099815024),(867,8892384612848361922736),(871,544971293066715168),(873,136905372475507),(875,74960485185555172340490304),(879,136903090839667),(882,463901001544753174),(883,292766414929133593),(884,6863013045421294633075),(891,75564763627949240576204915),(895,1121523865396904051),(899,8523368653385798598790),(902,102265050628110),(903,544971292731129894),(907,136901547057267),(910,1117016964952678514),(913,1818747),(922,64878568890427),(925,119309226336310),(926,137455598067826),(927,75566202600093828680663154),(928,302093943761135730210118164512),(929,127007485812883),(930,68727396483131),(931,102265050628118),(932,50031738667025),(933,2028461336664185648710412677619718),(934,1058472919582457970),(935,170161456540441796331366764112777616883778),(936,549489187485909018),(937,6789108968389117878408),(938,1121528813870055600),(941,1080988716816547951),(949,122607827943471),(953,1917051),(961,136354877857907),(964,66498004466286411235147924),(972,1035941171979771982),(975,7084234306636160098336),(979,1053944579668443311),(982,8855491047726470709262),(984,12483256435),(985,837770698043023475),(986,101167351881842),(995,69521425910033900995919987),(1002,9150427313963866833010),(1008,69822218379288215059660832),(1013,50582836740113),(1017,1040434330541809778),(1020,136904030486643),(1023,9187564043225643245683),(1024,842273747041992818),(1026,1080969473349263407),(1027,508950743660183622),(1028,837770147884556403),(1029,131956832059503),(1030,121510599205058),(1031,999912930287362190),(1032,9224218816401273864307),(1033,131956831797359),(1034,453131393155261185790444830734),(1035,1117019161626460249),(1036,50031738748950),(1037,1116994970222862358),(1038,1117024659184681049),(1039,8670969627573977489550),(1040,8670969627573977735313),(1041,569519521424211857348624973939),(1042,119310703411353),(1043,5906235457),(1044,126456320278555),(1045,1058448728514502771),(1046,1007731),(1047,136904768422003),(1048,8523328098445674242163),(1049,5301813265),(1050,55312857545690234961002522),(1051,14899937475),(1052,119311240405195),(1053,8191331766408306016398),(1054,954878033860771985),(1055,134704335569011),(1056,7822351843989569159307),(1057,1058448728514674830),(1058,67078129016879),(1059,7084342435913606955041),(1060,828762948495417479),(1061,10469703712),(1062,136904701386905),(1063,508942495779250208),(1064,292766964819165209),(1065,684597177045221400),(1066,999911280751091847),(1067,12483256427),(1068,131957100691567),(1069,50031738748942),(1070,50032141623310),(1071,136354878374007),(1072,14026506272),(1073,1053955574985515066),(1074,7919788142),(1075,9261202387537900388491),(1076,8523368653385798639754),(1077,68725584363552),(1078,508942495175229478),(1080,544997684231585830),(1081,1053968770467315830),(1082,30238717452302),(1083,3691192334),(1085,68723839295544),(1086,1085496166010183819),(1087,136904768422041),(1089,36574396877382818128584736),(1090,9187455929892188864646),(1091,9150512907648506642489),(1092,508956790973792285),(1093,80273610948698),(1094,80273610948732),(1095,864771402066083904),(1096,837749804301860922),(1098,127007553347786),(1099,1117005969500332110),(1100,819735405792378934),(1101,1040432131183337622),(1102,136905573728409),(1103,1053955570690605103),(1104,14315123807345938333762),(1105,1080977173152391232),(1106,66496823744058005491163275),(1107,11677851755),(1108,14899765398),(1111,1116998272918937664),(1113,1121528814205984976),(1114,15704342621),(1116,999913480378720398),(1118,132506654916783),(1119,896275155826376783),(1120,8191291231262276436107),(1121,15704998011),(1123,1040432130981970062),(1125,1035941176476033082),(1126,927847088032440384),(1128,126454038577185),(1129,999881590447358086),(1130,927821796849270862),(1131,999917878827737235),(1134,131957099716711),(1135,7084198277838335639574),(1138,132505715417264),(1139,72543740508641409404895374),(1140,131957100232815),(1142,131955691233424),(1143,8523395675534191108231),(1144,1126029112546640046),(1146,70728875764892618084179994),(1147,517946946456313882),(1148,6494024117452704669832),(1149,132506856521904),(1150,132506856136880),(1151,1035927975893524519),(1152,563016481592762393),(1154,7969930299079227023496),(1155,999912930018443345),(1156,4787230567801684267853193982386351),(1157,116010826260627),(1158,4058765613814977445902),(1162,15052993573043099418649),(1164,8634076139426088599690),(1165,563012083009683516),(1167,309521886523486868735772811319),(1169,75264524642036289949368352),(1171,35735805804558),(1173,1085473625552126108),(1175,1085484072456282306),(1176,463901001343385614),(1177,1126029114626760843),(1179,463901001410535438),(1180,544971292731113504),(1181,96216797241383),(1183,36876591447815424003498039),(1184,531460493849018393),(1185,545000429789265945),(1186,11745443982),(1187,7785075503138874343474),(1188,126457662636143),(1189,7121163868116389822600),(1191,481918149437284378),(1198,999917878425231510),(1199,127007486197902),(1200,7084252354570109820987),(1201,999920627405652118),(1204,62128312811537),(1208,16712106200),(1210,1058442130840731787),(1211,72544183090809514660061227),(1212,684627416971264024),(1214,8855364976074700480550),(1223,1040428282691068039),(1224,114363102445710),(1225,127007620407462),(1228,122059683815566),(1232,1121528813870252208),(1233,869298094524833945),(1234,96218407903247),(1238,43432856993809),(1239,9224457533572756652237),(1242,127007687565462),(1243,68725584248858),(1246,1040455772025577647),(1248,1121528813870244045),(1250,15503999183),(1251,15503999174),(1253,563008783400951867),(1254,9596829718),(1256,100065759412247),(1259,6107144214),(1261,1476534286),(1262,5301780497),(1264,16174686254),(1265,9150422813657874776121),(1266,941311152100073542),(1267,15772401851),(1271,132506655146167),(1272,616567892008640794358029500486),(1273,66525755678752),(1275,4243043903368260198426),(1276,50583642456123),(1277,58035154474294176209395738),(1278,107212048482320),(1279,797195961876471822),(1280,869297544769020057),(1282,124806851911818),(1283,74961592125354319019557047),(1284,106114617442457),(1286,563010982424281168),(1288,25840670949393),(1291,106114684551321),(1294,4612235507614068727858),(1296,116009685147786),(1297,999912930488664206),(1298,8191286724913869807751),(1299,8486502191785020342472),(1302,1085497266461343889),(1303,106115221479584),(1304,1121530463808970968),(1306,100061799997494),(1307,35737819095054),(1308,62870636662092568835793031),(1310,128658297176175),(1311,136904701657304),(1313,136904701657271),(1314,66496823744058005826723980),(1315,1117006520397512823),(1316,563017029738184778),(1319,9224241334398605303962),(1321,481935191867539503),(1323,15704481907),(1324,126456051982426),(1329,109408990912586),(1330,127008090243279),(1331,2048207),(1333,68727396507755),(1334,544971293066526745),(1335,35967941457989171128123424),(1336,9150449851752139046976),(1340,68727396483163),(1342,50583440990240),(1349,75868286508046696812601370),(1350,131953878499355),(1351,136901748514951),(1352,517946396499173401),(1353,132506654728362),(1354,136903694753952),(1355,562985691509030944),(1357,16643981405),(1360,1080983221607956624),(1362,563016479981961241),(1363,1085496168627699916),(1364,15089999657227778498594),(1366,62127709175825),(1368,128654538793103),(1369,1085484072456175761),(1370,9187564044875917402320),(1371,106115221422217),(1372,1040453573807358087),(1379,12886179873),(1380,67078129066063),(1381,508963386433069073),(1387,127007485706263),(1389,481935193277063238),(1390,10133700622),(1391,579423041480217957366827696266),(1392,72845971941027068830597314),(1393,136903694680181),(1397,66498742345056558871937164),(1398,122059884716167),(1403,67103352657658782212120650),(1404,8597155617033971507350),(1406,9224457533572756660429),(1407,55010737023469092134674464),(1412,9224453029972793704618),(1413,113262180917326),(1415,65289410557456870878118033),(1416,129205167054990),(1418,127007485771918),(1420,1040450825162973326),(1421,136903761952962),(1422,14563278913),(1423,113809520967815),(1427,1121523865061171353),(1430,563016481593065532),(1433,12886147105),(1435,616566985867709920896671506464),(1436,127558852821199),(1437,12214575158),(1438,8670969627573507727499),(1440,8670969628123868012742),(1441,932325396946477102),(1442,8892285521560992071823),(1443,121510599155912),(1444,43433863675930),(1445,131957099716687),(1446,67103352657658782212120602),(1447,75264524655613069059784898),(1448,50031738871825),(1449,15089733922307694616582),(1450,563016478237302816),(1451,117269494144196338226946082),(1454,122105197422654854925770786),(1456,1085463728873414798),(1457,927841586246377526),(1464,1085463728604979342),(1465,127558852821167),(1466,70730351734181270345859210),(1467,105563586011200),(1468,106113610752145),(1470,932341891634348177),(1472,127005405601962),(1474,43985767284783),(1475,544755278406032920444406988938),(1478,114363102011527),(1479,752161614132011022),(1480,68611041764138978644549679),(1481,1117021362663121002),(1482,999917877820973194),(1484,1121528814071767266),(1487,8486502188486216564870),(1488,10134609952),(1489,1040432681274695830),(1492,864793391291850816),(1493,75566534713553545852207242),(1494,127008761307302),(1496,8855274904080005603375),(1498,72543740526655808182812814),(1499,119311173279886),(1500,1035913683047768114),(1501,101167352037529),(1502,111608819572762),(1504,517946946456272922),(1505,1117024661198004336),(1506,8634076139426088566799),(1507,113259361722383),(1508,62128313196576),(1509,131954281152600),(1510,43433863675926),(1513,12886081569),(1514,35738154827808),(1519,563010433473798199),(1526,6936818044912077586578),(1530,563008783400951834),(1533,131955220938833),(1534,869295893689606289),(1537,136349643128921),(1539,102265051127866),(1540,126452226637917),(1543,8670987641421523443850),(1544,563017029738184730),(1545,1278045),(1546,9224430507025847771311),(1547,6936818044912077586583),(1550,563012081935450129),(1553,129205167136943),(1557,11745239175),(1568,1121528814205984944),(1569,67078129041473),(1572,7969714102104837218440),(1573,106115489833113),(1575,136904701657263),(1577,111612913737874),(1580,35737282199569),(1582,134704335896755),(1583,50033282474013),(1585,999917874935152787),(1587,96768768655499),(1591,1080993118353318058),(1596,545000433883217976),(1600,1080977172481056822),(1602,3154329617),(1604,68723436568605),(1605,927841582420713487),(1608,35738087718941),(1609,12953264273),(1610,62128581632032),(1612,68727597850734),(1616,66526359715872),(1617,409860005374984217),(1619,136904768495769),(1620,8892389111500119351435),(1622,1053944579198673062),(1623,9261323982526869790862),(1625,752164363649351735),(1626,58034896359533268515733537),(1630,1085496168627699853),(1631,126456320450662),(1635,355810761995796494),(1636,101167352135833),(1637,8892389116999019921579),(1639,68727262109756),(1643,4612194984015327404091),(1647,136902151209135),(1651,123615100178949695544115210),(1659,6107144206),(1661,127006546452650),(1664,1121528813870375063),(1665,37783433413509929845137437),(1668,14966014030),(1670,8486430115490425069607),(1671,128658296397871),(1674,486447588594638895),(1675,481918149437243418),(1676,481935743771074619),(1677,1116994974384054330),(1679,8633913996085943459883),(1684,132506856513712),(1685,1053955575388168256),(1686,1085495067438088337),(1692,106662896787594),(1693,136904701575361),(1697,128656685785135),(1701,102264246067216),(1702,4464648029931456340016),(1704,78621188775968),(1705,14942425704639981224002),(1708,837770698042949747),(1709,136351656632410),(1710,111606604980283),(1712,999913480378695695),(1713,1058442681200550027),(1714,9224430507023834407051),(1715,932341891634380939),(1716,1117019164310954048),(1717,14351864159359312551942),(1720,562985691509096480),(1724,4612230989720387510304),(1727,14351864157160289263626),(1732,1053968769527701568),(1733,4612194960923368480800),(1736,102264245534753),(1738,14942159963120948363279),(1740,4362567736),(1742,16712081561),(1745,409871000759820320),(1747,131955220496465),(1751,8855491099955487432747),(1752,136347495628832),(1753,977381183086575648),(1757,932341891634348167),(1758,1121524412534620214),(1759,113811198918795),(1761,1040432681274704047),(1762,8855491048276226433056),(1763,1121528811387027632),(1766,1053968764628787306),(1769,4058495386291120750603),(1772,7600923284684316868630),(1773,932341341542989959),(1774,131948845293658),(1775,131957100494959),(1777,102266796204086),(1778,126457662529583),(1784,136905372598417),(1791,16711606425),(1792,132504104468633),(1799,131955220668463),(1804,9664438288),(1806,136351656673399),(1807,10470228001),(1811,1117005967486820430),(1812,3947959048583220944910),(1813,136351925075995),(1815,1116994972370542650),(1817,122608029384762),(1818,136349643407449),(1820,10201727009),(1822,6493974574008512921740),(1826,8854941594276937990176),(1828,66498483964537087903039633),(1830,481920898216353809),(1831,136902150955153),(1835,128658296504431),(1838,106115221356577),(1841,927784408151490582),(1842,927843780974084118),(1843,106114617417881),(1844,12483264539),(1845,1053944575707963435),(1846,837749804301860987),(1847,563012081935835168),(1848,66800715464475091397607563),(1851,1085481873164558512),(1852,8892384612848294699153),(1855,1080990366889271354),(1859,1117019163908300858),(1860,105565599522880),(1864,1080990362393010288),(1868,1116994970424639603),(1869,102816686727315),(1870,106115221364881),(1874,1053968769125048378),(1875,1053968767111782428),(1876,128658296397914),(1877,1117024664419237999),(1878,122060287369351),(1882,79172421263441),(1884,869298093920813089),(1891,113262583201825),(1892,126456722931745),(1893,70729761370772379223457818),(1894,864771402066083873),(1896,128655746220065),(1904,37783396511001387219771424),(1906,132503433502859),(1908,58829979639825),(1909,128104917229738),(1910,12885639201),(1911,128656685785178),(1912,1035941176878686272),(1913,136905372663991),(1914,783676368243613728),(1915,126457662529626),(1917,475425800392079190192571941004),(1920,684613669854126137),(1925,9596829722),(1928,105565598990369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577354 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ba065cddd0fa1 0x241a063c0c7029a 0x1f40c0420f80da 0x8c632f8662845b) (w 0x1852122c3ff099d 0xd3c1f042e78a9a 0xbb608f80aa85d7 0xd2e0ca8c930eb1)) (q (w 0xd2e1a581930d91 0xe061a5818f0dd5 0x1dba1e5c3fb00e9 0xf8613582ab1ae2) (w 0x13321f2c19d1a35 0x12cc16844d7980e 0x343c30042d19dde 0x3c0088ecc89fb))) (q (q (w 0x3c76645398016 0x4418a455d8016 0x15f60c486aa862b 0x18f22bfc1930d79) (w 0x14c4300459b8ace 0x3c008857c8a63 0xfd426745df8016 0x1dbc1c08db28beb)) (q (w 0x18562b287808c1b 0x1da21e9c3d31419 0xdc09146418aca 0xc2e1858026806f) (w 0x1f2232fc0e51029 0x25843ce46378c6e 0xe4c1ef46ab80d6 0x1afe09f88f687bf)))) (q (q (q (w 0x21be2ec80210c51 0xa9243cc1d9051d 0x3fc2c842a581fe 0x224e163887e9103) (w 0x22ae5e980831d99 0x13140f5884115c1 0x20c41e83ec83d7 0x22b626283f29083)) (q (w 0x20c447892712f1 0x34407288ad00da 0x3ec232848d02a6 0x3945e9817e9163) (w 0xfcc03688b102a6 0x17a42f148b1898a 0xd3436c857102c2 0x178c08e8782916f))) (q (q (w 0x131462c88b69177 0x237a45bc15311be 0x2316072815317a6 0x128641889930941) (w 0xbe416a8a6d0dc1 0x1b040b085e305de 0x128414f8c59053a 0x1c1c02e805b118a)) (q (w 0x54c5e98341116e 0x123407d88b107e2 0x131407280d108ca 0x4c02e8dbe853f) (w 0x344232848d0682 0x2734458829f0062 0xa7e0a980e517a6 0x4a177c5cd01b5))))) (q (q (q (q (w 0x344232848d0682 0x1e04177877c8d83 0x113c4b8834885df 0xd041f8883d0942) (w 0xa74232848d098a 0x1b0402d829f0106 0x20643be429d9162 0x18042e688bb0f9e)) (q (w 0x39411d84a11026 0x1194262834d0682 0x17c41a444a18862 0x131425089c503c6) (w 0x13842278465091a 0x20f420b8b330862 0x13140a9834107e2 0xa7c041829d01f6))) (q (q (w 0x22c402d805d0742 0xa766b0817e80bb 0x1194246805d0025 0x5aa02ec0d10682) (w 0x229214fc05100b6 0x11c402e4349833e 0x1aac035877080bb 0x1f4c2b187ce80d7)) (q (w 0x123640d879a889f 0x2ec2239c86108e5 0x206444842bb8576 0x11ce25884728943) (w 0x1aae3148255195d 0x1aac0d68b870e8d 0x38e40728107029a 0x3440808023000e)))) (q (q (q (w 0x38e40728160820f 0x23b4083803113ce 0x404011867307e6 0x11441a980d100ba) (w 0x11c420d8699089a 0x5aa083c4c508ca 0x110c250414d8342 0x131415081610062)) (q (w 0x19ce4e683f28543 0x1314150888b0742 0x1aae1fa81a68543 0xfcc029804b0299) (w 0x2f4c361857f0742 0x39408380f90542 0x1a64226845101a2 0x131423284710836))) (q (q (w 0x41e1a08d388097 0x1f3437a874b0ef1 0x11cc25c87a30e5a 0x5ec26684cf1cd2) (w 0xfd44f3801501ca 0x41c080804b171a 0xa8626280d100ba 0x9943bc8a490f0d)) (q (w 0xc446881bf0532 0x14ec2a08ddb175a 0xe3c2e7882d0c1e 0x14ee0c786ec88e7) (w 0x8c1f984730c51 0xe0406881070202 0xd4c51082a100ba 0x131423284710d32)))))) (q (q (q (q (q (w 0x2cf407284270836 0x12e23884c50096 0x41e36e846913b5 0xe92150c6b90db1) (w 0xbcc51088691326 0x13141a0847108ca 0xfce27089c485e7 0x22c234c3e71289)) (q (w 0x13145ca83f303b6 0x11c4025805d0052 0xa7c563402988ca 0xf9c11d41db8306) (w 0x13f4018423b8116 0x11c43b9823b053f 0xa45d68529098a 0x8ee02e804b09c2))) (q (q (w 0x1a4c44884d3127d 0x131451244738d76 0x150423988988a83 0x1dcc213823b074e) (w 0x11c434c835301a2 0x2eb429484c508ca 0x17402584e10052 0xe9c07286728477)) (q (w 0x1194238869906a6 0xcba239c04b098a 0x387c59983110146 0x8c07c83ed1c72) (w 0xe9c23980130306 0x11441a980d10682 0x11942388699089a 0x28e11d804b098a)))) (q (q (q (w 0x8ec0518453053d 0x13840148bad0a52 0xa6025877300ba 0x39414e40a38192) (w 0x11a401840c9898a 0x20f40bf806d02c2 0x32426284310682 0xa402580e50146)) (q (w 0x211436d40a388e2 0x359a11dc1930193 0xa7604583e7049a 0x2f4c14e823b0061) (w 0x12c3b984c5107a 0xd0423880290862 0x2b2c064423b8146 0xa7401882a1020e))) (q (q (w 0xf41aa40c997a6 0x20c420839d00a2 0x8ec20080c9007b 0x1dcc23284c501ca) (w 0xa421881eb0096 0x1c080834108e2 0x28c1c0818301a2 0x20f401e40c980ba)) (q (w 0x41e1428690807b 0xb342f785990c51 0x2f4c06485cb0b66 0x28c0c18381007a) (w 0x3441a080070202 0x11c423284c500ba 0x38e2064c0290862 0x5fa0f5c57f01f2))))) (q (q (q (q (w 0x34407281eb178a 0x3240258471098a 0x20f4238899083d7 0xa4218834103d6) (w 0x22442ec8a4e8477 0x24c40c081f9025e 0x22ac35d86930afa 0x8ec03680231562)) (q (w 0x12c06880e50062 0xa421880c905e6 0x8e02e80a30702 0x7ac01180891231) (w 0x11c4262804b0192 0x319c0f080a88047 0xa602781a104a6 0x131423584911075))) (q (q (w 0x8c26284748097 0x1df43a486d8809f 0x9946c8405d8f9e 0x5841c081bf0532) (w 0x1fa2051c5290542 0x32641687650b36 0x2c9c3c088710f09 0x13cc14c850704ca)) (q (w 0xe042fc40d1837e 0x14a406480d102c3 0x13642d840c982a6 0x9d406480d18c16) (w 0x37c2e2831102a6 0x96c0f38813025a 0x312c1648331152a 0x394027835714ce)))) (q (q (q (w 0x40473380310342 0x54c003802314ca 0x219c051827a809f 0x53413c8311112a) (w 0x3c0d0815302d2 0x326032839d0062 0x210406480530095 0x4644128491073a)) (q (w 0x11ac088811b092e 0x3940118e67009e 0x54c0038101001e 0x9d42e285ae809f) (w 0x1944a540c982a6 0x156c1e641e180a6 0x7ac25584c883d7 0x2fec21084df0a96))) (q (q (w 0xbd427089c68477 0x60212dc059078e 0x72c4ba4181978e 0x96c0f581810062) (w 0x19424080c90476 0x16402d8053025e 0x182a064c421028a 0x28bc0f585030146)) (q (w 0x7a4126815d0062 0x108406483311346 0x54c02d814503c2 0x19424884970342) (w 0xc202dc00f104a 0xcc450480cd0146 0xc440a6807502a6 0x209403281a102d2))))))) (q (q (q (q (q (q (w 0x96405340c9801e 0x19402d82790192 0x44408d8119104a 0x3c072846b08ca) (w 0x54c00381010342 0xf7420a405b809e 0x29e7078bc70302 0x2ada064cab70259)) (q (w 0x1c08081170342 0x10e403a40cd82a6 0x334164812c822f 0x54c00381010342) (w 0x1ab405140cd80b6 0x46e0a98c168147 0x5360328e7102dd 0x46c0a680a306a9))) (q (q (w 0x3940a9822703e6 0x8a2051c1a1001e 0xd5c1b183dd1a1a 0x10845fd8355071a) (w 0x28c03a816f00ca 0x24c0018e0f178e 0x85c0f4824d0062 0x6840078329047a)) (q (w 0x434087805b009e 0x1c08080cd01be 0xaec4be40a382a6 0x17602e8937037e) (w 0x2f1c072815302c2 0x146a08dc3110062 0x46e210811b06c6 0x225c6ad8ee90dc1)))) (q (q (q (w 0x18720a6c5cb1726 0xe3c0a685a107b6 0x383c049820d00be 0x5365fd8031178e) (w 0x14dc4e38357014d 0x5341cf805f079a 0x108404980311a76 0x1740a98bfb02c2)) (q (w 0x2f1c08d835502c2 0x3c07281530062 0x13c0d08a090622 0x40406f810d00b6) (w 0x5940b38153000e 0x43c74e80cd0146 0x54c0038101019a 0x56c16480c880bb))) (q (q (w 0x219403a40938342 0x6844d1810f009a 0x16c02e81450126 0x54c0038101009e) (w 0xc412682368147 0x14c02c80a31c1e 0x132029c04f00ba 0x68408782cd0796)) (q (w 0x16c02e8093028a 0x54c0038101009e 0x17404989a300a6 0x54c003810100b6) (w 0x14e0d08e00809f 0x54c0038101009e 0x16e1a98116809f 0xeda02ecafd135d))))) (q (q (q (q (w 0x28e2a680938962 0x172053c8b50995 0x674300405d8c16 0x42405c810a8193) (w 0x3442d740b98762 0x16241de8824819b 0x19ea068c401112a 0x82084ca650046)) (q (w 0x2c6c084410f8b9e 0x28da0a6c9c10237 0x332c5b9415b80da 0x19520b2c5151702) (w 0xcdc52441678596 0x131448441818672 0x68626d89c4833b 0x78604683691075))) (q (q (w 0x1ee2106c08d163d 0x22520c0c7a30302 0x5fa10bc109101a 0x60211dc323134a) (w 0xf0c2dd4181869a 0x184a12dc4db0432 0x43c01087590b9a 0x1e409e817c821f)) (q (w 0x6040738ce684eb 0x5fc09c855684f7 0x167413a827b02f6 0x1ca43c886ef1666) (w 0x183c27042858302 0xb14417429d8bb2 0x2814344429f8a32 0x736547871d039a)))) (q (q (q (w 0x25e4469818d0aa1 0x223c3ea86a70042 0x54c0a28143025e 0x6360a281cd04de) (w 0x19320e6c2a90f01 0xd7c186426f847e 0x23a150c43708fe 0x257c44a85e1082e)) (q (w 0x11344b142a9898a 0x278440542bb897e 0x39fc30042f39bca 0x1fec6bc8780866f) (w 0xce63fe87970ed2 0x19c21c6cc110f1d 0x126a1cfc9a10846 0xf4c4db41a5834a))) (q (q (w 0x303c49986f6874f 0x1c5c08e43b18c4e 0x1f3c09f877d058a 0xc21dec7830a52) (w 0xf3c2b98a3d0762 0x399c76443b189be 0x2ee409f84c111a2 0x1df413289490962)) (q (w 0xf3c2b983b10062 0xec641687cf0eca 0x257a1e5c83d0889 0x64c36e43d396ea) (w 0x10060ca879687db 0x108610484db18dd 0xc7a226c5710c01 0x15cc30d42db85b6)))))) (q (q (q (q (q (w 0xabc54844519696 0x11a642c860088cb 0x11ae1fa823d0165 0x23a2239c4d30fe1) (w 0xe6c42c449b8836 0x377a25fc3ef162a 0xc040cc44f38836 0x99414a451b8f02)) (q (w 0x18a22a0c5cf0f02 0x54c5e5454b8c22 0x143e010850f0902 0x1a5c13a806f0819) (w 0x12b426386871afe 0x1b14300440d8302 0x1f1436e84bf103e 0xfd420689f30812))) (q (q (w 0x1f4c3ef8733099e 0x5f403683ab01ca 0x39423c8011104a 0x3ac37e8021086e) (w 0x1da43fd8bc302f6 0x2ff21d5c4cb0a1e 0x1bf436e871b0592 0x63c0c981890f2e)) (q (w 0x11e21d5c3ab032a 0x120440e840981ea 0xeae21b80210756 0x157c37e84970811) (w 0x1da401084370756 0x10dc03443ab8a1e 0x10260c0864480d3 0x1922002c1810009)))) (q (q (q (w 0x60432544bf8302 0x155e0c088a08a1f 0x18fa2afc1810d19 0x604321457d8302) (w 0xa060c082808b33 0x7022cdc18116a5 0x60435a41c18302 0x16be0c08d528b43)) (q (w 0x35fa2d8c1811b29 0x6046b545bb8302 0x17e60c0874e8b8b 0x245213ec18104f9) (w 0x60433046118302 0x4d60c081348c27 0x115a0d9c1810365 0x6042ce44578302))) (q (q (w 0x131e0c084c68b3b 0x2e21f4c18107d1 0x63440040b98302 0x63604586a88303) (w 0x41a09ac6090269 0x176413941078506 0xc2e0a9830a84e7 0xf92027c00d009d)) (q (w 0x131416043e58506 0x186e2b485e88583 0x4d230ec6271515 0x12bc30841358312) (w 0x26d20c4c827099a 0x1b8a31fc1090b06 0x1e0c30046439422 0x19264fd87708c8b))))) (q (q (q (q (w 0x1e543bf8d790fe9 0x1802325c7f70ece 0x23f449546559186 0x19ce0a086008cc3) (w 0x65437181750e05 0x155a0bac193031e 0x15cc30041938afa 0x1a1e0ca879c8cf7)) (q (w 0xaa344c82d0bd1 0x17ac3ec468d858a 0x1fdc346847f084e 0x1e1c05287cb01fe) (w 0x106c01085e30282 0x1724162880281ff 0x4a346c0b70fde 0x3fc34687b51dca))) (q (q (w 0x172440180b70f76 0xefc10540ff8fde 0x103c44a840f0ab2 0x82e1cd860b0042) (w 0x18021dfc5650ff9 0x9441cf468d9cae 0x8f4191439f8a22 0x1c0c50e86f48d2f)) (q (w 0x1ad62b786008d33 0x1aa235cc82d0cf5 0x49c09580dd006a 0x3ac2a0419f833e) (w 0x2b5c2a042af855e 0x1b0602181fe8a83 0x1b1654688f70f01 0x104037819f0db9)))) (q (q (q (w 0x5ec07285bb092e 0x1184323873302fa 0xa0c39987df0556 0xbec15786fd151a) (w 0x1b1418c858f05fa 0x4f405c419f8f02 0x21dc26584cf002e 0x3ac0c7810b02f6)) (q (w 0xacc37940178916 0x19ec01840b98f92 0x137429b8b728217 0x95419881ed19f6) (w 0x15bc01886fb0df2 0x1aa2157c5730ad6 0x380218cc8d50aca 0x2822198ce390306))) (q (q (w 0xc471c84dd8306 0xcc619883ed0ace 0x136c39f43ed97a6 0x105c4778ecc8a6f) (w 0x3e4017458f9952 0x110c766803503ae 0xc40c7862d06ce 0xfb42c784010ace)) (q (w 0x163c20085671686 0x21465a402f87da 0x95c6b18ecc810b 0xc41f685650802) (w 0x263c0178ec70ae6 0x1594018840104ae 0xfb40178ec70ae6 0xb3c24c812c805f)))))))) (q (q (q (q (q (q (q (w 0x75e31e8380825b 0x28e424cc0611d99 0x2b1c5998183015e 0x2a22c7cbd3010a) (w 0x49404280f90932 0x106406f8491062a 0x9445638b330076 0x163a042c18317a6)) (q (w 0x12665e9855d1566 0x21424c80110135 0x2ccc563803b0832 0x2160c1825117a6) (w 0x4c19e8681138d 0x126619e89c68137 0x84a2c7c5cf14d5 0x17dc300462d9756))) (q (q (w 0x1bde1a686008db3 0x1a4c01885710d11 0x176410947078136 0xf3c32842138c16) (w 0x226449880130062 0x1a0419f862d05ca 0x1a4c01887070426 0x1c760f980130136)) (q (w 0x22640f980f31331 0xcfc109862d05ca 0x26c34987070d02 0x4c38e87a10062) (w 0x216a079c7070042 0x285c3c542138afe 0x60c0c581910de2 0x394454418b8da2)))) (q (q (q (w 0x8bc044818b02fe 0x1e84010899900da 0x1aea0c5c0f30026 0x84c3ba85ad0c36) (w 0x62c44685f71116 0x1e84044809b0d26 0xcf445680f30026 0x62e00987a1067e)) (q (w 0x62c0c8c06d1159 0x4c19f833d0f42 0x84e2b785e88317 0x62c117c56f0d11) (w 0x181230dc09b0d26 0x62a2d6ce6d0b5a 0x16b404d86930d6a 0x12820c5c01301e6))) (q (q (w 0x1d7445482e501ca 0x186c010818b0ba2 0x4c445809b0d26 0x63c73386f08137) (w 0x4c07985df0aba 0x171c300409b8136 0x62e2b98c4281e7 0x1e32172c82f0041)) (q (w 0x1286180813f0982 0xb922efc6151c65 0x189c6b242e58a32 0x13043d08dc68a33) (w 0x146460788cb027e 0x137c6f2880b0062 0x131401082e5147a 0x1d543e742e5883e))))) (q (q (q (q (w 0x1ef42b2856f0fa6 0x1f4a172c4c505ca 0x1f2a302c7bd0aca 0x21ec465461b877e) (w 0x14641658c0f1de2 0x137c6f280311292 0x2682165c2ab147a 0x8417282cb10c2)) (q (w 0x35442ef4519898a 0xc40e58c230472 0x14646ef8e0f0c0a 0x131401082e50596) (w 0xefc26280ac8397 0x72c26286050962 0x59426f8c148597 0x2dcc51e42e58c4e))) (q (q (w 0x15bc604451989c2 0x594316c0ad1292 0x84165851f0a32 0x2b2165c1cb098a) (w 0xefc05646938ae6 0xc21dfc6050962 0x13140e586930596 0x7940f483208397)) (q (w 0x202c70780310597 0x140a190c1cb098a 0x7a4179826b08ce 0xc8426281e503ba) (w 0x15cc4f041cb8396 0x1c3c49d82e083bb 0x1b42d485a304ca 0x115426042e182fa)))) (q (q (q (w 0x1e34443832285e7 0xb86170878c8643 0xb842b289ad0db9 0x107c010824d049e) (w 0x944302813f0396 0xb4c0108809098a 0x11562b9862485c3 0x9944a1446785a6)) (q (w 0x119c185875f0a07 0x15cc6f286f30f92 0xb84185c0310006 0x72c31184c50042) (w 0x188c185802085c3 0x389c15c85228617 0x1f2431184678de6 0x8406781530f1a))) (q (q (w 0x1302312c4c50396 0x1a4e2b787cf0c5a 0x1a4c0ea8f0b0471 0x72c170830b0c4a) (w 0x1f3a312c4c5083e 0x3bbc302856f02ca 0xb4c312813f082a 0x13140e582e10616)) (q (w 0x188c4a186f48c4b 0xec2349c7610fae 0x3bbc302856f02ca 0x1aee169813f082a) (w 0x1c4a368c21f11ed 0x1b443c78e670bfa 0x17f63b082650d26 0x34ac38c8e670df5)))))) (q (q (q (q (q (w 0x131a349c3bf02ca 0x1f9413a89f30b76 0xa54368c4b10e72 0x140c34986dd8562) (w 0xec42b5862304ca 0x17f426084b30ade 0x107c18586250d76 0x131401081cb05c2)) (q (w 0x1304258876f1536 0xc2c31286bb0bfa 0x8420f81cb05c2 0x32cc11c43b1898a) (w 0x1d7c443817d00da 0x10a424381928bfb 0x132c26683ad008a 0x12cc0be817918be))) (q (q (w 0x1147338710808b 0x17f40bd80ef01da 0x1f243af85030de6 0xec468487bf0e56) (w 0xb8418586250d76 0x72c31184c50042 0x377c28a85188327 0x202a170cb81040a)) (q (w 0xb861708a3d05ca 0x64c71984c50042 0xbe4195878c85cb 0x148c66782ab0572) (w 0x1bcc71387cb0666 0x34243e482e50006 0x72c31184c50042 0x15cc170803085cb)))) (q (q (q (w 0xb86262802105ca 0x1e1471784ff0dd9 0xf5c2dd817e8617 0x120c35084cd0aae) (w 0x12c43c3432b890e 0x232c0b288628667 0x15cc01882e10bbe 0x5960c984c505ca)) (q (w 0x95c36583330fd5 0x1de43bb85730062 0x7740b242e18bbe 0x20ac297827685cb) (w 0xb946ef84511622 0x64c0b282e10042 0x4bc2b98031098a 0x732199c41f0982))) (q (q (w 0x15cc018833304a2 0x7360c981650aca 0x119a128c25102c9 0x188c01082510006) (w 0x54c3c681cb0f92 0x169a128c4c5039a 0x75410288431742 0x202c6ef8e0f0062)) (q (w 0x64c0b282e104a2 0x1b3c3e44251898a 0x1e32199c2f90ebe 0x383c0188333049a) (w 0x383c01882051022 0xb8401086271bbe 0x9440e5819302ca 0xc820c9c4c5039a))))) (q (q (q (q (w 0x7340b2823d04aa 0x64c12884c50396 0x1bcc05c80168327 0x9443af81930006) (w 0x7343df872b0f92 0x181205cc1cb098a 0x59405c87bd03ba 0xb941df40b9898a)) (q (w 0x2e405680b9098a 0x1e6430040b9898a 0x64e20f860082cb 0xb2c6e141cb8172) (w 0x1a2c3af82c5039b 0x131401087990b9e 0xbec0dd41dd8396 0x1dac39587bf05fa))) (q (q (w 0x1ddc30085cf0ebe 0xc4010841f0172 0x1f12126c4c503ba 0x2f5411e82431342) (w 0x16c4126818907ea 0x1cac3df80e704f6 0x1d7c3b5868b0f32 0xc37986010b9e)) (q (w 0x8420f80b91a12 0x7740188077098a 0x216c262841502f6 0x6262628d090eee) (w 0x62416281cf0239 0x93634487c08313 0x131405c80210312 0x62434586368313)))) (q (q (q (w 0x2e420f80210ed6 0x62626281dd0062 0x840c4863d0ebd 0x62605c841f098a) (w 0x5ec03e81390a1d 0x1d8c2ce827b02fe 0x13320eec2750e4a 0x9461fb83db075e)) (q (w 0x1f4165c1390af9 0x9d413d817f02f6 0xa4612e829085c3 0x842e38df11005) (w 0x132c43587fd1c32 0x340404a42e58396 0x1f433143219342 0xfd4172433382fa))) (q (q (w 0x9140c48bc9099e 0x6e418742458312 0x12bc30883e90cfe 0x91c26680e90962) (w 0x5fc0828323063e 0xff467b827510b6 0x41440c830e8373 0xb965ea8323056a)) (q (w 0x9ec287813902f5 0x184433f82e5036e 0x1e425884b3095e 0xff426681b900fa) (w 0xb961f4817a836f 0x1cbc1de84cd095e 0x6dc11e823903aa 0x1fc03c807d0062))))))) (q (q (q (q (q (q (w 0x17341fe81b900da 0x12bc03c82e4836f 0x4f416541b987ba 0x131c342835d0372) (w 0x3a40bf41b98912 0x72c2e681b900fa 0x91401080b90312 0x6e626684b10e72)) (q (w 0x184413a827b02f5 0x62412281b907ee 0xb966e180308597 0x5fa187c23d16ba) (w 0x4e413d850f00fa 0xfdc30882cb027a 0x4e612281890372 0x1ccc39783210e6d))) (q (q (w 0x6dc0dc83f50272 0x6240a9810f048a 0x840e585c70b9a 0x3104051876e821f) (w 0x28c413585b503ca 0x28d464a40a38ed2 0xfec30680a30312 0x72c2e7810f0a52)) (q (w 0x9f2051c41f0042 0xa7c3eb410f8486 0x173405187610f9e 0x840e585c70b9e) (w 0x1f3404987e48147 0x107c05184e909ce 0xc16381cc8147 0x1bf443083208273)))) (q (q (q (w 0x1bd438184b11cde 0x4e605181890272 0xb520dbc6890df1 0x125c1c1847b1216) (w 0x3ec163884910fe 0x8409c81b70006 0x4e605180b9098a 0x6de3d68da707b9)) (q (w 0x6e63c7813f0ee1 0x2e409c80f30e01 0x33c0518021083e 0x5f42068332819f) (w 0x18f4375413982f6 0x1f42cc8652839b 0x91613a885b1032 0x133401085cf1675))) (q (q (w 0x162a0e5c0cf0396 0x1dba14fc7691b7a 0x1d8414f876d08da 0xc12b85890a9a) (w 0x107c05c80a3039a 0xfd41ff86c90042 0x6240e583fd0ed2 0xff409c40a3819e)) (q (w 0x92a067c3f707f2 0x1b3c49c82fb05fa 0x8431e80a28273 0xc2051c0b9083e) (w 0x30ac76640b99692 0x5620c4c00317a6 0xec18a41cb965a 0x5645968174839b))))) (q (q (q (q (w 0x20401d88468497 0xa7e5638bd300c2 0xa7a165c8f70701 0xc0518bd3049e) (w 0xc05181831412 0xb5626e8002853f 0xa7c0c4803b0ea5 0x28c16a8bd3158e)) (q (w 0x159404284008313 0x107c16a80f31d8e 0x131405180030042 0xc16781588007) (w 0xe05182d50312 0xbe418886bf0dd9 0x54c1fd8192810b 0x28c599862f0042))) (q (q (w 0xabc15f40218006 0x63c37980210313 0xc5998183098a 0x123c13340038146) (w 0x28e2e788648043 0x15c437d81a10df1 0xc20c9c031114e 0x63c151426781b6)) (q (w 0x6240c986f2853f 0x172c0c186010547 0x54c1c0862f0e02 0xa7e75c818f053e) (w 0x6241518b7d0de5 0xc94376850903be 0x60c72e829f0622 0x62671c8e1f031e)))) (q (q (q (w 0x62441680850a61 0x387c31787010b96 0x54c1c081831c72 0xe02042c18f0dea) (w 0x32643c341898146 0xc41b418f8f0a 0xa7e707860083bf 0x4a151c0030c51)) (q (w 0xc2157c0f9009e 0x17840098081053e 0x106405480b30822 0xec001882500ce) (w 0x60c5bc8084853f 0x2c540258108857f 0x3c008857e8097 0xb2401b42cf8016))) (q (q (w 0x13c2bf403781f2 0xafc361808501ea 0x48c0f3832885ab 0x60c01b82d50592) (w 0xfb43004123810a 0x49c24b85b30b96 0x5040a983810592 0x48c01b82d50622)) (q (w 0x60c04282bf0d86 0xb341578af8806f 0xb3c0c18497164e 0x1b0c042803701ba) (w 0x19f43004037857e 0x54c1c085b30b96 0xde15f8331006e 0x2a2042c1070c01)))))) (q (q (q (q (q (w 0x2412058c0b1078a 0x2c033835506ca 0xd475680aa8247 0xdc5e981830006) (w 0x2cca093c0371666 0x37c09141e7806e 0x2f4c01a812b024a 0x60c09381e701f2)) (q (w 0x48e01b8ac7006e 0xd4093c25d0165 0x2c41280670306 0xdc0918bd3158e) (w 0x106c1d481ea83cf 0x2bb42f0805b03ce 0x21c00480070006 0x19c0c180350156))) (q (q (w 0x2f4c563800b104a 0xdc5998123006e 0x48e01b8bd280b7 0xdc09180351665) (w 0x4ae0f2812a806b 0x3ab427a83550162 0xd407c812501be 0xc0058ac71666)) (q (w 0xd60c1803717a6 0x29aa058c0370625 0x1fcc76883810b96 0x5642ff8ec904b6) (w 0x2f4c5598401092e 0xd424888390016 0x2c4599817500b6 0x160c55c40b1806e)))) (q (q (q (w 0x17ec2ff80b11d92 0x3e400481751dda 0x2acc200849702b2 0x2f4c59980350922) (w 0xc01b805b0016 0x3b441c984a28163 0x11fc213843904b6 0x17ec2ff8ec906da)) (q (w 0x3e400481751dda 0x100441c849702b2 0x20f476380031566 0x60c0588bd30922) (w 0x16c0058825078a 0xdc5998035158e 0x20941e280b1018e 0x2ccc5638035101a))) (q (q (w 0x60c003800b00b6 0x163c1c04009806e 0x184189816e806b 0xf74235822880b7) (w 0x120408440b18ae6 0x3e6180849e818f 0xf041e28a450871 0xd24766412586a6)) (q (w 0xd5415d88d701be 0x240c18003024a 0x2ccc07d8bd3158e 0x2e140184175806e) (w 0x3b340c28059118e 0x3b4420d817501aa 0x3b1c77683f515b6 0x241b7833d06ae))))) (q (q (q (q (w 0x166231803706fe 0x3bb20bacadb1da1 0xdc1ab8ec713ca 0x7ae564840083cf) (w 0x79c768841b0b8e 0x124424b8ab302b2 0xc07d805908f2 0xdc7638bd31666)) (q (w 0x127c20d4059867a 0x125c0ac8adb1da2 0xd5c7638b3307ea 0x247a0f3c0370d0e) (w 0xc23c841b084e 0x182c29b425b8b96 0x3d423880f9055f 0x3bb47888b3304b6))) (q (q (w 0x3e601b86870702 0x37c12dc3130099 0x60c33886ff057f 0xb2601b8ac71666) (w 0x173c164851103d5 0x3b1c07a8471055e 0xc040f380f902b2 0x3bb402c83810d0e)) (q (w 0xdfc004836f1e22 0x10e20f5c0371666 0xd4c092c12501aa 0x11e420d87ff083a) (w 0xc07c815903d6 0xdbc5638b330306 0xc040f3837f0012 0x3bb402c83810d0e)))) (q (q (q (w 0xfd40ba80371e22 0xd5c01b8ec71dda 0x3e62b2840080b3 0x5620f3c00308fd) (w 0xdc5998497068a 0x7541278c6683d7 0xe4c2a78d150062 0x106c21b8ed11d9a)) (q (w 0x1a1c7768bd30012 0x3b240f58381006e 0x125c0ac84010bfe 0x79c09280371666) (w 0x2f4c5598ac70306 0xdc59988250922 0xc7411e8846824b 0x5ac15882f9030a))) (q (q (w 0x3d40888381009a 0x60c092811901f6 0x1647638f11158e 0xf14406849702b2) (w 0x3e401b8b33104a 0x12447638bd31566 0xe2207cc0371666 0x93c71e41258006)) (q (w 0x18459981830102 0x16f40188bd3158e 0x247668ec71dda 0x3e423e80e51e22) (w 0x16400180370a72 0xabc07a847c855f 0x2ccc001805901f2 0x5aa02cc0370a72))))))))) (q (q (q (q (q (q (q (q (w 0x27c1aa83c118c6 0x60c0018c49161e 0x9a04fc0dd01ea 0x5d207cc649170a) (w 0xd5c1b780f90722 0x3b1c77683f50012 0x5ac24a80590372 0xf14406817305f2)) (q (w 0x3740c18539104a 0x11fc01b8ac71666 0x20341e2816b01aa 0x3d406e809f104a) (w 0x2b1c59981830006 0x27e01b853917a6 0x125c07cc6651591 0x3b2a157c0371666))) (q (q (w 0x17fc76442c98d6e 0x22bc56442cf82b2 0xb3c1648427140e 0x1e5c0dc8003055e) (w 0x2f4c76380591566 0x14e45998497092a 0x8640ba42af806e 0x3e47638eed02eb)) (q (w 0xf0c157835706de 0x125424b8839104a 0x1e5c7638b3307ea 0x16429c8bd31566) (w 0x75a07cc0370012 0xc21c847901f6 0x5d401b87970aca 0xdbc1aa83b90786)))) (q (q (q (w 0x2ccc1fa835706fe 0x2acc02c8ec71dda 0x2404f853917a6 0x1a1a04fc0f9006e) (w 0xdc7768f110492 0xc07c8475084e 0xc6c026409f813e 0x2b1c0c18003001a)) (q (w 0x10cc23b40f9806e 0x192417c80f91d9a 0x24001836f024a 0x12441a983510372) (w 0xdc5638b3301be 0x121c116839481f3 0x13240ac80e50856 0x1a8c15d89f9094e))) (q (q (w 0xdc77680030956 0x11e407d8648824b 0x2ccc00189f9084e 0x1a1a0bac0371e22) (w 0x13417c81750962 0x2b1c0dc8eed0306 0x1ca47888125006e 0x13601b81b90f22)) (q (w 0x132017c02f1a55 0x3b1c00180f90b7e 0x37c248843b06a6 0x13601b8ac71666) (w 0x3ec01785c10dad 0x16fc343845f144e 0x13403a84310732 0xd441a98491083a))))) (q (q (q (q (w 0x2b1c7768059013e 0xfd401b80031666 0x1662b18a78809b 0x17341a580fb0731) (w 0x164343409f8ba2 0x3b2404f8eed0802 0x16601b8b330212 0x10c404fc5c10199)) (q (w 0x3e62b18600819b 0x105c41e882500b1 0x2ccc5e985390822 0x11d2026c04d006e) (w 0x22401840238046 0x496044859e80b3 0x15c4200803104ae 0x13409186010ac6))) (q (q (w 0xdc76481590b92 0x5d621b84788247 0x866763822f1d91 0x3b240ac85c90d69) (w 0xdc0918ec7006e 0x1b449b80308247 0x2cc055823d049e 0x88a116c061021a)) (q (w 0x2ccc0c1822f8076 0x5d2124cbd3158e 0x1d41248ecd01ea 0x2ccc24b80090006) (w 0x125c3fc4175806e 0x5d60ba80371666 0xc3e380fb0311 0x2c3c41141898012)))) (q (q (q (w 0x3d406e85bf173e 0xc763856f0312 0x3b245e98ac70012 0x62601b8b33092e) (w 0x11e41aa80d51c91 0xc07a80dd0b7e 0x20fc1ab89f08493 0x1734001847908fa)) (q (w 0xabc086825a855f 0x88c768856909a6 0x1b7c1248ecd088a 0x2b1c00480030312) (w 0x125c764853917a6 0xdc0c181751666 0x3b320c4c04d0246 0x2b1c5998183045e))) (q (q (w 0xa84124422397a6 0xe02117c00301ea 0xa860c180fb045a 0xe14055818500b5) (w 0x96c150847d06de 0x8bc766822300c2 0x2400181750312 0x3b2429c8bd3158e)) (q (w 0x60c0268b33092e 0x3122091c123006e 0x10020bac1830076 0x2ac2b2809704ae) (w 0x60c09086010166 0x141c2ee40979d8e 0x6262e384810b1a 0x6220f5c56503d5)))))) (q (q (q (q (q (w 0xe040f5840104ae 0x16dc10b8ec71746 0x62601b81590d0e 0x62401885731931) (w 0x125c0ac85c7012e 0x85c763807502ea 0x1a1c03383c70776 0x134004803706aa)) (q (w 0x16fc07a800d0022 0x2c3a04bc0030246 0x10fc3474175892a 0x153425384a90a5a) (w 0xea42b58393079a 0x3427583911da2 0x3b1c776812f016a 0x15342368686816b))) (q (q (w 0x15cc1ec41eb806e 0xc444d82ca8447 0x7ac1e6838f0446 0x11fc7638357016a) (w 0xbe47888eed02b2 0x4bc06a80d30e86 0x9240b58173092e 0x5d41aa809700ce)) (q (w 0x4402680370306 0xc09185bf01ea 0x2b1c01b8bd301ba 0x78c3744097806e) (w 0xe0407d82c70be6 0x25c788824b11ee 0x48c08480750956 0xc04776813f006e)))) (q (q (q (w 0x2d601b86871e22 0x34e01b86650c01 0x34c37f822103ad 0x25c03a80b5005e) (w 0x48c08480370006 0xdc5648ec6805f 0xe042e781230212 0x11e415f8438816b)) (q (w 0x2b1c0c1800301f6 0x34e0178037012e 0x34c01b80b50801 0xdc5e9804d0522) (w 0x95c01840b58246 0x2aa06acd1501a7 0x60c0b581850076 0x25c7668061009a))) (q (q (w 0xdc5e98ac70012 0x38a4768402f805e 0x15c02a80310e9a 0x2ac11e824f00da) (w 0x1340c1810d0166 0x48c0848ec71e22 0x2404b8ecd00c2 0x2b1c01780b517a6)) (q (w 0x4ac059402f806e 0x60c01780b58076 0x25c7668061009a 0xdc5638bd30012) (w 0x5cc0c282ec805f 0x2f4c563818301c6 0x4840c4810a821b 0xd541e38bd30232))))) (q (q (q (q (w 0x2d1c10b8ec70922 0x5642e38539092a 0x2c2085c037092e 0x6e424282310036) (w 0x139c18083570e52 0x4443198b2d08fe 0x2040c2803102d2 0x45c08580ab00da)) (q (w 0x85c3438ec700ea 0xc08684ab168e 0x1244091804d0306 0x14e47768f11092a) (w 0x3b34030849702b2 0x2f4c5638009012e 0x1a1a085c037005e 0x60c02d84ab165a))) (q (q (w 0x3b4202dcbd3158e 0x1d43a6865b13fe 0x2040c2803100b6 0x1b4455805700aa) (w 0xd547888123009a 0x56429c8491092a 0x2404b8ecd092e 0xdc0178bd3158e)) (q (w 0x156a040c10b05f2 0xf341c9854d01aa 0x1d420d81db1da2 0x2f4c56380611dda) (w 0x11b206ac0371d8e 0x76c1e6410d8a9a 0x4465e98ac700c2 0x434088815d00b5)))) (q (q (q (w 0x2bc08f868701aa 0xbe404083a50156 0xd540ac80610216 0x3c4477685391d9a) (w 0x125424b8ac717a6 0xc04b802f0922 0x13400480370306 0x50401b8b330246)) (q (w 0x50c06e8068805f 0xbc0048ecd0cba 0xdc29c8ac71666 0x8242ec82f6809b) (w 0xbc563804d028a 0x3b4204405b806e 0x8041ad866f0532 0x24c405882150362))) (q (q (w 0x3b240df85d1126e 0x17c3a6803100da 0x18402081830c72 0x1a62928bd3158e) (w 0x15cc2108bdf1d91 0x2c4405580311566 0x16c130806900ae 0xf2c76386870076)) (q (w 0x2ccc16981830006 0x2f4c0308eed0a72 0x51433b83810412 0xbc01b8ac7009a) (w 0xe846548b0880b7 0x16c06f832d00ea 0x176459980030412 0x2f4c563804d005e))))))) (q (q (q (q (q (q (w 0xd8c764405b806e 0x20941aa89370186 0x2cc1e6823d03d2 0x6041c085390306) (w 0x37c03686390062 0x22ac03a803b065a 0x514006800900be 0xbc563804d00c2)) (q (w 0xddc01b8bd31666 0x16c7688eed0ab6 0x17c4558ec700da 0x1840a2800d0012) (w 0x2b1c0178bd3009a 0x2acc0934069806e 0xcb406f803b00d2 0x60c02f88ab00ea))) (q (q (w 0x3429c8b330012 0x134030802f028a 0x17e01b8bd3158e 0x20f4763807f198d) (w 0x8f40f2827901be 0xc401d88f90156 0x14e40f9820300aa 0x1340a28bd300c2)) (q (w 0xbc01b8b33158e 0x37c13c40698306 0x2a41d181e5107a 0x17c02b803b0156) (w 0x514030805b00d2 0x2ccc0178183009a 0xdc29c8bd3158e 0x1ac404a8346809b)))) (q (q (q (w 0xbc0b78bed01f6 0xa7a02dc03b0306 0x2f4c0c180fb012a 0x171c563882d0a72) (w 0xdc599849702b2 0x97420c405f809a 0x3b1c2288c9880d3 0x10041e88ed10796)) (q (w 0x56402f827700d2 0xc2488497104a 0x3402685390306 0x2f4c599803b028a) (w 0xdc563802f0d0e 0x183c17382f480bf 0x2062db83d11da2 0x134040897102b1))) (q (q (w 0x2ccc01d80690802 0xdc0c18ac717a6 0x3ec3584069805e 0xd4c2e180688103) (w 0xdc026882d0d0e 0x4b425581ca80d3 0xec29c8183065a 0xf204acbd31666)) (q (w 0x8b4764403d86be 0xe041bf8363016a 0x20404a80df06aa 0xbe402f80690d0e) (w 0x2f4c026800d00b6 0xbc5998ac7028a 0x25e01b85390306 0x25c01f84510c01))))) (q (q (q (q (w 0x37c1aa803d1d8e 0x9dc2e78069012a 0x20b402f80810702 0x2f4c02d82f90d0e) (w 0x514006804d0a72 0xbc01b8b33158e 0x1ab4764403d8306 0x2041c08225037e)) (q (w 0x2ccc0c18003070e 0x15b4026803717a6 0x1a1c6648034807f 0xd541e080e305c6) (w 0x9e420080df007e 0x2ac11e825d03ca 0x15447c80311da2 0xf40f982030412))) (q (q (w 0xbc0c181450076 0x14e45e98ac71666 0xf2201ac04d006e 0x5ac01d875303ca) (w 0x3b340a180f501ba 0xbc0048183006a 0x14e45e98ac71666 0x734766402f806e)) (q (w 0x2f4c017806100ce 0xdc0c18b33158e 0x159c08740098012 0x11f45db847e805f) (w 0xdac56f40358006 0x343a003c00711de 0xde2408d430212 0x54c2aa884d1725)))) (q (q (q (w 0x1c64500877e8077 0x184c21e854513f2 0x69c1db83790766 0x40c00487dd10d6) (w 0x1fdc3e88773116a 0xb3444e85b50ba6 0xfe04e8030807b 0x295c026c03b0c01)) (q (w 0x16e2da850c80ab 0x17e3fb809d0fa1 0x3bc07680450fa1 0x17c3bf813102f6) (w 0x17e0188e670e32 0x1f743988d0f10b2 0x1fd40a987670012 0x377a030c055007a))) (q (q (w 0x1840848d4300be 0x243ee873100aa 0xf43fa81530ece 0x15600480a6807b) (w 0xc201ec03d0902 0x399c330405f889a 0x19e01e886e80c3 0xdc018825500c1)) (q (w 0xec02a80670c02 0xec31840378ee6 0xde01b87e711ba 0x246ef8d510095) (w 0x9542bc403b806e 0x209436d840f0d8e 0x1eac3e881091cf2 0x399c1684037806e)))))) (q (q (q (q (q (w 0x1f0c6a184c10062 0x1f4409f803b006e 0x1dcc3bf8009009a 0xde001803d0bc6) (w 0x131a01dc4c30fe9 0xff42ce84cd05c2 0x243ee87310f86 0xec3f884890fa2)) (q (w 0x15401b86fb0916 0xf40848468807b 0x154240848b0076 0xee3b980370df6) (w 0x173c4378ca30efd 0x1d9c00487d10076 0xee01b86fb02a6 0x46c511806d10e9))) (q (q (w 0x1d9c00487ab06ce 0xc01b86fb02a6 0xc46878630807b 0x54c01e85550076) (w 0xc40048bcc807b 0x3ac01e87c30076 0xdc37d81530ece 0x1f7439880168077)) (q (w 0x1fd40a987670566 0x1f4401b86fb0076 0x11c0248532806f 0x11e1808850807b) (w 0x2332024c1630061 0xc2026c03108aa 0x14845ea40558356 0x19e5b1876480c3)))) (q (q (q (w 0x1a63f685690fe9 0x2d72040c5690ecd 0x6bc1154095897e 0x21143e840978362) (w 0x1da42b18764813b 0x2a62a38ba2814f 0x1fda055cd790fb1 0x1802057c7fd0ac2)) (q (w 0x8fc16d40b1828e 0x2d654b81f90167 0x30e19d850f0d5d 0xc406ac41b1a85) (w 0x8ac4bb822881c7 0x27604e803081eb 0x1d82054c1d50151 0x1c943ab8709026a))) (q (q (w 0xf5425341038ec6 0x4e438f410b899a 0x301c25987050e2a 0x436416810b16ee) (w 0x1de43c789f70e25 0x1b40548103021a 0xc4072817d135a 0x2b1c2ba8b4902f6)) (q (w 0x1ac18f410d8266 0x86c01380910556 0x10bc2f58718821f 0x1a6c60384ad0966) (w 0x5f413a80050216 0x5ec07780ed0a92 0x40c0998ac71186 0x1c4c17f86ce800b))))) (q (q (q (q (w 0x143bc878f0fae 0x43456381030836 0x1408780b8800b 0x16a2002cac70266) (w 0x75442d806d16e2 0x5643c28ef5079e 0x40e2e383fb0fae 0x394086c06d0151)) (q (w 0x4460bd810f82fa 0x2a6c25886d10edd 0x45e0be817b0216 0x40e41681030c01) (w 0x3ba436582571959 0xbc40ea841b0efe 0x2dc208cc3e5027e 0x20cc365817d00da))) (q (q (w 0x387208fcd1b03aa 0x486457876d1dc2 0x2dc436d8e191a31 0x106c0be806d00e6) (w 0x46408f812103aa 0x209208cc3e50206 0x3ba457b86cb01b2 0x3ec20d877f0726)) (q (w 0x175c223807505f2 0x39a43ba87850962 0x4bc0dc813f05e2 0x5f4001861f079e) (w 0xf9408c803100fe 0x243398103000a 0x7e40598226800b 0x1d842d7830e8167)))) (q (q (q (w 0x176c4f98b550556 0x2a5c1808d990d9e 0x1e3c3eb81410fb2 0x1cb43e68eed0ef2) (w 0x3cc3c24005800a 0x1db431a880281b3 0x3943f041038f36 0x47e7808d708233)) (q (w 0x95c11a853d13dd 0x14bc374412183aa 0x1b2c4ee80e50152 0x18a2091c1d5079e) (w 0x48600181230242 0x48e3108a9b0981 0x15cc01888190241 0xc4090813f021e))) (q (q (w 0x4f4195410f8ae6 0x16dc25884c118f2 0x1e143ab845b0f0e 0x188c310877b0e4e) (w 0x1dbc13286dc8243 0x188c31084c10962 0x12c42604127827e 0x48c09382f28257)) (q (w 0x18840878121027e 0x2062087c009000a 0x40a08cc3010232 0x46422c4103827e) (w 0xc4013841b10c6 0x1884095876e8243 0x48420d864a8247 0x142b9856b079e)))))))) (q (q (q (q (q (q (w 0x1bd2087c009021e 0x3562090c7d714da 0x1f6408f81d50586 0x1d8208fc7d70ef2) (w 0x1de408f80ab8156 0x3bbc776841b0fae 0x15cc018810f0f1e 0x2b5a002c3cf000a)) (q (w 0x206442d810f80da 0x4443158030824f 0x4b6002878d082a 0x200c098c0390211) (w 0x4b441686010b8e 0x1d7c6bc87ca825b 0x4d63c687770f92 0x4b409a8127031d))) (q (q (w 0x3ac380412d800a 0x4e63db817b104a 0xc0408c88f70ebd 0x1ddc20a87cb009a) (w 0x4c43c3413d8f1a 0x14096813d0263 0x87408c80308287 0x56620b8642828b)) (q (w 0x150a0aec3671179 0x574018821d02b2 0x5660018367027e 0x109c654819b1369) (w 0x1e745a8838d0d9a 0x4fc416815902aa 0x4f40a1854b0006 0x5560018005025a)))) (q (q (q (w 0xc3dd837b0e05 0x1e2c1bd86ee82b3 0x1cec28181590c6a 0xc311810906ce) (w 0x1c3c174879c82bb 0x2eb459c81bd0a0e 0x120439d84e104ca 0x4fc081810902ba)) (q (w 0x188c09e81550286 0xc9a081c005025a 0x4b600183eb082e 0x1e3409ec1450f95) (w 0x4d60028777026a 0x2bf439e838b0211 0x231a0a1c4db0c16 0x4a0aac08b07ce))) (q (q (w 0x8f444d8c6704e2 0x75411d832301ca 0x5760ec80910556 0x7644de81550d01) (w 0xd9c2a141558006 0x15444da41638006 0x4fc0b1892f0862 0x5ae5a886cc82d3)) (q (w 0x4240b480390f0d 0x2662081c1350206 0x4d408187751aa2 0x2d145a041038006) (w 0x48402588250922 0xc3d2810906ce 0x47c04e87790602 0x1f641a687d70b8e))))) (q (q (q (q (w 0xd9c1608154813b 0x50c3d2815c823f 0xc2090c7bd013a 0x50c3e88121016a) (w 0xd343ec8301013a 0x143de87cd0506 0x2ac081878f0ef2 0x40c3bc878f0fae)) (q (w 0x4fc08840058012 0x2ae09f80b9013b 0x99a05ace0f0e81 0x1a2c06d409d813a) (w 0x2d2408880308173 0x2b428087ca8207 0x2b243c041118f8a 0x4d61fd87770243))) (q (q (w 0x50e09f882d022d 0x5563af86350f95 0x4820aec5651885 0x143bb87850b8e) (w 0x2ac09e4121905a 0x18d43fe41218242 0x48409a813f0ed2 0xfec5648005105a)) (q (w 0x4fc0aa882d0242 0x20b40028121026a 0x181407987d68243 0x3ce41680050242) (w 0xaac4f180f701ad 0xa5c01880c70af6 0x1e043ba80d90ace 0x20b400287850b8e)))) (q (q (q (w 0x3c2c47340d781e6 0x31c2bd40d98006 0x35c09380f281ef 0x4d60a287fc8243) (w 0x4f63d2821f0c75 0x1406b81210fa6 0x11846a8854081af 0x3cc00287690f02)) (q (w 0x116c2bd412181ae 0x20b40848481024e 0x48406b83fb01e6 0x1d8415880f68243) (w 0x1409087d70fa6 0x35c1fd80f3105a 0x3ce04186a881af 0x1e3206bc00901ad))) (q (q (w 0x12a07bc82d1592 0x49c3c741219e16 0x2407b81558ee2 0x1406b86650f2e) (w 0x2a34081833881af 0x18a207bc0050f8a 0x2e8c44d85050b4a 0x5ce00181d502d3)) (q (w 0xc40b980fb03f9 0x1ddc3c283fd016a 0x43401841738c3e 0x4361c98da307b6) (w 0x394086841b0fe9 0x188c3e483fd1032 0x60640c817282eb 0x43401881190fed)))))) (q (q (q (w 0x187c31183fd016a 0x5d40c080e50836 0x12fc33c410d82e6 0x294c6a680bd04d2) (w 0x2a4018824300ee 0x64072841b0f86 0x1cac42d881900da 0xa0c0b98175021a)) (q (w 0x2f640c8d1a80ef 0x143c34f842f0bd5 0x5e41ed84ad00f2 0x3bc07687f50726) (w 0x1cdc3b680bd0836 0x225c1fe861f0c46 0x298c23e40bd9a36 0xc40c80e50902))) (q (q (w 0x106c3b383931792 0x225c68d80bd0b96 0x2734054407780ee 0x5a2054c5d501f6) (w 0xc40ea80a901ca 0x1f5c6ad8da7016a 0xc30f80770f7a 0x2a620d88c280ef)) (w 0x3dc03b80d71592 0x180205ac00501ae 0x1dc05a8b0b09e6 0x1de00280d701ee))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,223),(2,1117025214242750650),(3,70730683843130786994831495),(4,33),(11,36573695802015630552743961),(16,1126036810335993970),(17,999917878425206935),(18,127008760782983),(19,127005874454574),(20,477897751978258548609990639755),(21,109413756493959),(23,34155844045687832680071182),(24,1425454),(25,1121522765348323442),(26,113812742258830),(27,15705055338),(28,119305400967200),(29,136904902713450),(30,4501501008774590324747),(31,72846414577305444655259694),(34,164715775270639907767173645872149429370886),(35,4611978784842451255321),(36,619028659444789378206447026208),(37,127007485796494),(38,7600923351763049635872),(39,106113409409163),(41,132504104444057),(42,136905372598318),(44,113809185431598),(45,606657722602493993484528017458),(46,1085496717980835954),(47,95665699864679),(48,309521886228307425713503830048),(49,8191291231262745960587),(51,1035941176207597622),(52,1117021365884354671),(53,105565599793213),(58,14832746610),(59,74961924139716151481999392),(64,1053942375812751414),(66,1035930177064779831),(72,1085494516138827951),(73,563017031416119387),(74,2028401908288117789427740214116358),(75,60476293931022),(77,94018043199622),(78,571983611007630097157812871200),(79,9187514493733734596722),(81,7718420535),(82,136903090692231),(83,1080990366620835894),(84,12483256434),(85,8523219970818702794784),(86,13825187918),(87,131957099823215),(88,8855473088856184504384),(89,1360500644148739367050857210135071989954773006),(91,126456052023415),(92,74961001424167761208786991),(96,1117019165250486383),(97,34458297014635613919461382),(98,16846266539),(99,15503843417),(100,1085434587788042295),(101,131957099716698),(102,1121522765348094066),(103,2332724719933850299396277808660506),(104,596756922592927268598225174681),(105,132503030603822),(106,113257348980783),(107,1117019714067316851),(108,72543555996159724608552986),(109,67078129066031),(113,113261375537263),(121,72543186786529536023511152),(122,594281947880114214874546225166),(124,67078129066087),(127,8892366567657888997490),(129,1040432124538388506),(131,126456320417847),(132,15503917263),(133,36875632109026751333744655),(135,127007484731407),(136,8855364939789139140640),(137,1058472918306521134),(138,127008761045162),(139,74960115980439026728697882),(140,571983612963016482072044199968),(141,1121523314701467842),(142,1121499123901980838),(143,70730683775565250262589554),(144,1040445323643977754),(145,55010220379520991393742874),(146,8892267506061763010705),(147,1040445319483449376),(149,37783433368460738559213594),(150,132505044279470),(152,8523328109437367304224),(153,12483526683),(154,594281041075078060954521919520),(156,74961407621835297149681690),(158,69822218100032052813848608),(160,1523835),(161,74960115948913829337325600),(162,69822218154075798098108448),(163,1080990367291924544),(164,126452159619183),(165,9223935049486467301435),(166,1121528813870244034),(167,36876480542149558088843290),(168,1116992773615968284),(169,1581239),(170,8523328112742277578784),(171,127008761110705),(172,72846451578890983146749976),(173,78619443912729),(174,549504033309188161),(175,1080977167783157775),(176,102266795638806),(177,8523332624581866774560),(178,8486430082507559780430),(179,1121528813870129327),(181,7084198292682883686447),(188,50583642390587),(195,75264524642107217510154355),(197,549504031027372079),(198,72543186917134474973069424),(200,113813011087375),(201,7637735756421451866136),(203,1080977173152145472),(204,35738154885145),(206,584378731421040985658298343599),(207,594267438150850188057619390496),(208,129208120107122),(210,1121502421832638609),(211,68725584298016),(212,1080966170586767418),(213,136905372598447),(217,15053106169081903046688),(219,72544183180906248232550414),(220,105565599039515),(221,1819509228529090594),(224,255045873156951779398740230154),(225,1324087980348203014),(226,1324114369164140550),(228,32040223802816536785543178),(232,15772401778),(233,999899734335611001),(238,6715024713830700941337),(239,1769667),(240,8191331766408305827975),(243,14094483606),(248,1053956124540297330),(251,55010736960404953053265946),(255,32040223802814887383883786),(256,10994736881380184383498),(261,8892389103253648261234),(262,113811198754951),(263,999912930017943567),(265,67077927657551),(268,1035941176878719009),(270,4612095881731566329888),(281,113811735560327),(290,225328965611835612729291505682),(294,1035941171711295566),(296,495439394887696398),(303,1085497266461483153),(309,1121528813870317752),(310,1035941174194331672),(311,123616354697173141394153506),(312,100617327632498),(313,124257364500594),(314,50033080926219),(317,1841990940970115082),(318,272377034186566954412335693838),(320,20771662185251023817211120256314605640),(322,864774697446400064),(323,6751864151085607673888),(326,127008761307313),(327,1035949972367917177),(328,132506654998673),(329,517946396499173414),(331,1080992565912526906),(334,16846184635),(337,250),(338,837770147750010995),(340,72846303959899646807064691),(350,62266394888008314709786656),(352,1040445325658185842),(365,20273039378022438467731211272763818016),(366,74962034928262032564641824),(370,1040432681274703918),(373,136354006147224),(375,72544035516888265494315055),(376,102266795638811),(389,74960263689514451116441655),(390,1035941174060408946),(395,1121528812863561843),(396,8855364977177434046575),(399,35738154893344),(410,594269252683394874094970593312),(411,8855473085557649621050),(422,123),(432,1121523315976560841),(439,1035941177416278150),(441,1121528813869990002),(453,8671010165468115255410),(459,37783433350432045056516122),(460,117108257243250),(463,616566985868119811142307676275),(466,69823657391990495759581326),(467,4612185968019711320090),(469,1080944732324888602),(474,7600923351755667136544),(479,131955220668509),(489,70730683843130790551601290),(495,481935193209880623),(496,5050916748231637384730914582872096),(497,4612167939325604216858),(498,1117025211222253623),(500,247614909260620715815583432710),(502,9664585761),(505,128658364293235),(509,136351656632435),(521,1117021364273741935),(522,113262180548635),(525,1925234),(529,117112015798416),(534,1522266157712302098),(536,14295916658),(538,117112149532786),(539,14161174642),(545,8670969627573507973259),(548,7084112736385598226464),(551,131956831281242),(553,113812004266123),(555,33249149680976860799041553),(556,128656685891695),(557,9150449853955188408377),(562,517949695235383321),(564,1080992568865407094),(567,69517404051404735983771680),(569,8855491060922825105507),(582,1116998273187381270),(588,15503999171),(589,131953073209455),(592,34231515423627371002429310150187114528),(602,56220363837385566910365728),(605,7158178969948368552070),(606,1085496168627699915),(607,1823976541990764550),(608,36876333089811752148008986),(613,6174736416),(614,6174670880),(615,5906235424),(618,194620672491619),(619,837755297967063072),(620,15705358563),(621,129208120270962),(622,106114617384993),(623,15436898419),(624,15705333875),(626,37783433413509929778028603),(630,69517846773262505013010464),(635,1085496166010183840),(637,136905372786883),(638,1053968764830138415),(640,4612194975767178207264),(641,4464643553819619680281),(642,127008761127078),(649,1121528813870317745),(651,136905372664016),(653,72542411928684700870565913),(654,1080993118353318063),(659,309521886154502435021900972058),(660,126456051982451),(669,102264782405665),(677,128657760141427),(681,1035941176207663182),(682,1053968768856678506),(683,1747451636638908488),(686,107215269806113),(687,1837523629186318408),(699,37783396492999086425464920),(704,132503433502890),(706,549489187284582419),(712,113809520910451),(717,1842004685469474822),(719,1085481871218172046),(720,33853944816845430664527916),(721,927841588460568591),(725,128651182596171),(726,7195018398955125915771),(728,1823983689890152463),(735,122060086124691),(736,136905641074802),(738,1751932692922064902),(748,16845856882),(749,37783433413497283649437728),(750,545000433883349080),(754,1130540408151400601),(755,136905372401817),(756,67077927714919),(758,1085481322602963049),(762,14026473504),(764,20771662175346898966231294447360548936),(768,8188248174),(770,131955220668506),(773,16846250098),(774,14564114486),(776,1837523629521862681),(777,36271464338120168576712728),(778,1080966172600033338),(779,563017031415988284),(780,563017030879117372),(781,131955220775023),(782,9261238384991253782554),(790,126457662529629),(792,15704440942),(797,69822624243666292723646496),(798,67077927714871),(799,1040445323443585139),(800,1080963973576777782),(802,1117019159613300846),(803,1747451634491162658),(806,1842027226665943074),(807,64878904459323),(808,113262784274447),(810,128655343665262),(811,3318039),(812,4612235521361185693788),(815,453119302236781511120410304526),(818,1116998268691046464),(819,3186983),(821,3350823),(822,3186987),(824,1121523865061326963),(825,12483215470),(826,1017928977057505394),(829,67078128787503),(833,3549773293393632533466952254095386),(836,7718420583),(837,1117005965272440910),(838,1053968764964388982),(840,1035930181091385402),(842,67078330368103),(843,97311141593120),(844,5608359673300330627096),(846,9187564043225643262066),(849,9187564043225978830963),(850,6862837382493355065376),(851,136901480038553),(852,1080944184179867760),(853,114907354456096),(857,63229301415995),(859,129208120033394),(860,64878904205359),(862,657604719695413264),(864,32040223802814887383883791),(866,8855274888140710969399),(867,8892384612848361922736),(873,136905372475507),(876,68727396524142),(879,136903090839667),(882,463901001544753174),(883,292766414929133593),(891,966766),(902,102265050628110),(907,136901547057267),(913,1818747),(922,64878568890427),(925,119309226336310),(928,302093943761135730210118164512),(930,68727396483131),(931,102265050628118),(936,549489187485909018),(941,1080988716816547951),(953,1917051),(961,136354877857907),(964,66498004466286411235147924),(972,1035941171979771982),(975,7084234306636160098336),(979,1053944579668443311),(984,12483256435),(985,837770698043023475),(1023,9187564043225643245683),(1026,1080969473349263407),(1027,508950743660183622),(1029,131956832059503),(1031,999912930287362190),(1033,131956831797359),(1034,453131393155261185790444830734),(1035,1117019161626460249),(1036,50031738748950),(1039,8670969627573977489550),(1040,8670969627573977735313),(1042,119310703411353),(1043,5906235457),(1044,126456320278555),(1046,1007731),(1047,136904768422003),(1050,55312857545690234961002522),(1051,14899937475),(1053,8191331766408306016398),(1054,954878033860771985),(1058,67078129016879),(1061,10469703712),(1063,508942495779250208),(1065,684597177045221400),(1066,999911280751091847),(1067,12483256427),(1068,131957100691567),(1069,50031738748942),(1070,50032141623310),(1071,136354878374007),(1072,14026506272),(1073,1053955574985515066),(1074,7919788142),(1077,68725584363552),(1078,508942495175229478),(1079,1532018),(1081,1053968770467315830),(1084,579425459811472525947106091129),(1085,68723839295544),(1086,1085496166010183819),(1088,113811735502963),(1089,36574396877382818128584736),(1090,9187455929892188864646),(1092,508956790973792285),(1093,80273610948698),(1094,80273610948732),(1095,864771402066083904),(1096,837749804301860922),(1097,136904768413849),(1098,127007553347786),(1099,1117005969500332110),(1102,136905573728409),(1103,1053955570690605103),(1105,1080977173152391232),(1107,11677851755),(1108,14899765398),(1113,1121528814205984976),(1116,999913480378720398),(1119,896275155826376783),(1120,8191291231262276436107),(1121,15704998011),(1125,1035941176476033082),(1131,999917878827737235),(1138,132505715417264),(1139,72543740508641409404895374),(1140,131957100232815),(1142,131955691233424),(1144,1126029112546640046),(1146,70728875764892618084179994),(1147,517946946456313882),(1149,132506856521904),(1150,132506856136880),(1151,1035927975893524519),(1152,563016481592762393),(1158,4058765613814977445902),(1164,8634076139426088599690),(1165,563012083009683516),(1169,75264524642036289949368352),(1175,1085484072456282306),(1176,463901001343385614),(1184,531460493849018393),(1186,11745443982),(1187,7785075503138874343474),(1188,126457662636143),(1191,481918149437284378),(1198,999917878425231510),(1199,127007486197902),(1204,62128312811537),(1228,122059683815566),(1232,1121528813870252208),(1242,127007687565462),(1243,68725584248858),(1250,15503999183),(1251,15503999174),(1253,563008783400951867),(1256,100065759412247),(1259,6107144214),(1264,16174686254),(1267,15772401851),(1273,66525755678752),(1276,50583642456123),(1278,107212048482320),(1288,25840670949393),(1294,4612235507614068727858),(1302,1085497266461343889),(1304,1121530463808970968),(1310,128658297176175),(1311,136904701657304),(1313,136904701657271),(1315,1117006520397512823),(1323,15704481907),(1324,126456051982426),(1331,2048207),(1333,68727396507755),(1335,35967941457989171128123424),(1336,9150449851752139046976),(1340,68727396483163),(1342,50583440990240),(1350,131953878499355),(1353,132506654728362),(1355,562985691509030944),(1357,16643981405),(1360,1080983221607956624),(1362,563016479981961241),(1363,1085496168627699916),(1364,15089999657227778498594),(1366,62127709175825),(1369,1085484072456175761),(1370,9187564044875917402320),(1390,10133700622),(1392,72845971941027068830597314),(1393,136903694680181),(1397,66498742345056558871937164),(1407,55010737023469092134674464),(1418,127007485771918),(1420,1040450825162973326),(1421,136903761952962),(1422,14563278913),(1430,563016481593065532),(1433,12886147105),(1435,616566985867709920896671506464),(1436,127558852821199),(1440,8670969628123868012742),(1444,43433863675930),(1446,67103352657658782212120602),(1447,75264524655613069059784898),(1448,50031738871825),(1450,563016478237302816),(1451,117269494144196338226946082),(1454,122105197422654854925770786),(1456,1085463728873414798),(1474,43985767284783),(1479,752161614132011022),(1480,68611041764138978644549679),(1484,1121528814071767266),(1492,864793391291850816),(1494,127008761307302),(1498,72543740526655808182812814),(1500,1035913683047768114),(1501,101167352037529),(1502,111608819572762),(1504,517946946456272922),(1505,1117024661198004336),(1508,62128313196576),(1510,43433863675926),(1513,12886081569),(1514,35738154827808),(1530,563008783400951834),(1537,136349643128921),(1545,1278045),(1550,563012081935450129),(1569,67078129041473),(1575,136904701657263),(1577,111612913737874),(1582,134704335896755),(1596,545000433883217976),(1600,1080977172481056822),(1602,3154329617),(1604,68723436568605),(1605,927841582420713487),(1608,35738087718941),(1610,62128581632032),(1616,66526359715872),(1617,409860005374984217),(1619,136904768495769),(1620,8892389111500119351435),(1630,1085496168627699853),(1631,126456320450662),(1643,4612194984015327404091),(1647,136902151209135),(1661,127006546452650),(1665,37783433413509929845137437),(1671,128658296397871),(1675,481918149437243418),(1677,1116994974384054330),(1679,8633913996085943459883),(1684,132506856513712),(1685,1053955575388168256),(1686,1085495067438088337),(1692,106662896787594),(1693,136904701575361),(1697,128656685785135),(1701,102264246067216),(1709,136351656632410),(1710,111606604980283),(1716,1117019164310954048),(1720,562985691509096480),(1724,4612230989720387510304),(1732,1053968769527701568),(1733,4612194960923368480800),(1742,16712081561),(1745,409871000759820320),(1747,131955220496465),(1751,8855491099955487432747),(1752,136347495628832),(1757,932341891634348167),(1762,8855491048276226433056),(1766,1053968764628787306),(1769,4058495386291120750603),(1772,7600923284684316868630),(1775,131957100494959),(1777,102266796204086),(1778,126457662529583),(1791,16711606425),(1799,131955220668463),(1811,1117005967486820430),(1813,136351925075995),(1818,136349643407449),(1826,8854941594276937990176),(1830,481920898216353809),(1831,136902150955153),(1835,128658296504431),(1841,927784408151490582),(1842,927843780974084118),(1843,106114617417881),(1844,12483264539),(1845,1053944575707963435),(1851,1085481873164558512),(1855,1080990366889271354),(1859,1117019163908300858),(1860,105565599522880),(1864,1080990362393010288),(1868,1116994970424639603),(1869,102816686727315),(1874,1053968769125048378),(1875,1053968767111782428),(1876,128658296397914),(1877,1117024664419237999),(1882,79172421263441),(1906,132503433502859),(1909,128104917229738),(1911,128656685785178),(1913,136905372663991),(1914,783676368243613728),(1915,126457662529626),(1917,475425800392079190192571941004),(1925,9596829722),(1928,105565598990369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577354 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ddc31d83010f95 0x39401a40b58f42 0xd9c42d817b00da 0x224201ac781151a) (w 0xfc446086cb010e 0xc43a083f50816 0xb044e384db023e 0x188c1a6878506ce)) (q (w 0x35c20d40bd8006 0x1234087885c81ef 0x35c03b8035017a 0xfd4441410d800a) (w 0x43408f81630062 0x1401a80bd01ee 0x222a01ac07701ae 0x23041f886d5010e))) (q (q (w 0xc43a083f50816 0x271c26d811f0006 0x1f5c3e983670582 0x35c0028623006a) (w 0x1e0201ac077069a 0xa5c3004087826a 0x106c04e834d017b 0xd3406b8005010e)) (q (w 0x32c3004087806a 0xd41a680d70836 0x40201ac005010e 0x2c5402583d3001a) (w 0x1e0018089000e 0x1db2025ca4701b1 0xfd420888830272 0x12c003803102c6)))) (q (q (q (w 0x4fc0848a471786 0x291c4e384db1ab6 0x1dc06b80051a36 0x1405e4035806a) (w 0x12e07b88c3006a 0x12e025812700ed 0x310a043c08d0319 0x12c0d088c30196)) (q (w 0x35c0028077006a 0x29c40dc8102806b 0x1e5c744878d0aca 0x552002c005006a) (w 0x160048005006a 0xd61fb84b90999 0x1934025c6110365 0x180203bc035056a))) (q (q (w 0x7146e9409d8f62 0xbe03f802e81af 0x6ca06cc6410ebd 0xd44f9855f0906) (w 0x406416864481ef 0x1fd2081cea50c01 0x4363c180690e6a 0x21e2087c0050c89)) (q (w 0x2043b241358006 0x4e63c183368103 0x58e00182a5051d 0x4fc2e287cd0c8d) (w 0x43e416810e82d3 0x5ce3c18e990c01 0x30208bc13f022d 0x232c4a48301165a))))) (q (q (q (q (w 0x306002810f0c5a 0x216c03683010d05 0x200c3d887d7027e 0x1fb42b880310f0a) (w 0x17e42664175800a 0x31e424384830aea 0x1e0c0b1845b0962 0x15c401885b70ef6)) (q (w 0x143c387790efa 0x43c0ba85250f62 0x216c360814e8303 0x1dbc47b82fd05f6) (w 0x1f942b8803102c6 0x143ec87ef1cd2 0x43c0ba85250f62 0x2204147414f8302))) (q (q (w 0x139457f41858006 0x1ec4002814f030a 0x604060810f02ea 0x43e3d881388183) (w 0x1e0c3f780f90ff9 0x3aac0b940f98f62 0x53e22786008273 0x1409c878309ca)) (q (w 0x1ec4002810f01f2 0x1e0c08140c18182 0x1e0c34640f98f62 0x40e00280c10f62) (w 0x14060810d01f1 0x343c09a8030821b 0x4d6300810f947a 0x180409ccd790101)))) (q (q (q (w 0x1e0c081810d026a 0x1406080f90f62 0x10e02181c88183 0x1e0c0608ba90c01) (w 0x3043ce40f9800a 0x43606081b88207 0x132c1d983790b41 0xc142148093099a)) (q (w 0x1d641328bc1094a 0x2ea43b884b102c6 0xc42b185690b6e 0x4343c787930ae2) (w 0x30407c879b0206 0x3a1c3004093800a 0x74c15340c1800a 0x24c20d40f98006))) (q (q (w 0x230a086c8c30207 0x22e41aa413583a2 0x3020b1c003107a 0x74416e40c1821a) (w 0x217c300410d8006 0x24c002810d02e7 0x834018410d8182 0x43434a87ee82eb)) (q (w 0x2a604980a9000a 0x3e400a80950061 0xae437a80fb051e 0x2a5c18f82ab056e) (w 0x4dc3eb872d0f9a 0xc180813f0276 0x140608301106a 0x5040b980a90282)))))) (q (q (q (q (q (w 0x24c0e84015800a 0xc00a80051d4a 0x5420d8e56812b 0x52a049c0050126) (w 0x13b2054c60b0602 0x25741aa40c18ae2 0x4361cc80f9904a 0x40c034810f0271)) (q (w 0x2540498015000a 0x1e34085885a802b 0x40c6c486008127 0x1400a8d691d12) (w 0x2c6c28940158012 0x13ec4d088b30ab2 0x108c58e8670812b 0x54288809507ea))) (q (q (w 0x3947798160812b 0x2acc24787ff08f2 0x5427d85cf0522 0x152c04a86730006) (w 0x304c53e40958006 0x1741c58a3e8207 0x40a02ec4fb09b6 0x2ad40d6831315d6)) (q (w 0x1745538353197a 0x125c28b84810a22 0xdca02ec0150a2e 0x25413582ab0d2e) (w 0x1741fa8b1d002a 0x40e148805d812a 0x40c559848f0d39 0x5427d809500ba)))) (q (q (q (w 0x2562e78c4280bb 0x33a081c09704f9 0x2a343e287330fbe 0x46477a40cf9b4e) (w 0xff43fe87810217 0x2d605a87c4821f 0x1e1a087cda7021e 0x4e63bc8119834e)) (q (w 0x42e3e9810b0ff9 0x4e408580ab0279 0x2872055c10f016a 0xff43bb87cb04ca) (w 0x2d66408da7019e 0x1d82067c0950edd 0x2d406781a7012a 0x25602e81410156))) (q (q (w 0x2aa05ac1a90eed 0xf544db40ab80ba 0x4fc1fe87fd10ba 0x33e6d380b50222) (w 0x12c448d841b0ecd 0x42e3b787690602 0x1c0c24b88bf08f9 0x39420d80eb0fee)) (q (w 0x1f2c00181a71032 0x33c08c810b034e 0xdf403e801e8217 0xa24309816906ea) (w 0xc046b88199055a 0x12e425b817b104e 0x5745ea8247099a 0x1cb400a81410ba6))))) (q (q (q (q (w 0x1de418087d30f9a 0x29ac145831e803f 0x1d8400f841b0fa2 0x1f643bc83010fa6) (w 0x254067810b0f7a 0x7e055801500ba 0x1df43c385cd14f1 0x1f2c10987ee80bb)) (q (w 0x1ecc01840ab8282 0x1e646b8807f0556 0x174055885b0e8a 0x1e1c01c8ef280bb) (w 0x1f2c07f8ef48157 0x3fe0a08601019f 0xc2085c1ab1de9 0x42c3e181ab129e))) (q (q (w 0x21840548301027e 0x17405580ff0962 0x1f3a02ec015003e 0x17400f80a98d12) (w 0x1b5455981aa8157 0x3f418640ff8f4a 0x4bc3c4813281fb 0x1cc0d680e102fa)) (q (w 0x18a42f280ff0132 0x2ca04cc003002a 0x3f404c803100fe 0xa0c0a080750066) (w 0x1f6418087bd0f9a 0x2ac20d87d10ef2 0xce02e8015003e 0xdba02ec0b50231)))) (q (q (q (w 0xfa423e861306e2 0x120425680e50032 0x206442d875104ea 0x1ce41fe84cf099a) (w 0x174c15287fd0fca 0x66001813f0282 0x12c43008c951d21 0x5046d180310032)) (q (w 0x5400f824d00ba 0x6600f80a90066 0xfa412240758836 0x1f440c8bc90b0a) (w 0x5e41ed84af00f2 0x1ff43f2873907fa 0x12c46e240998b56 0x17414181410132))) (q (q (w 0x1f2c0568cd68133 0x17404c87c30f8a 0x13c203ac03300ea 0x70c40382db0a56) (w 0x155c334850b06b2 0x91c01785c5097e 0xbe09b813b17aa 0x1f603e835b036d)) (q (w 0xb1c1b8802b06dd 0xfa423e86f50c26 0x5f403c8bc90902 0x1f4017817b01ca) (w 0xc0426684b9096e 0x1de414185d30fb2 0x1f346d387bd0fa6 0x1f440a087cf0e5a))))))) (q (q (q (q (q (q (w 0x1d400180150836 0x6600f80330032 0x504015c5290c01 0x1802017c019003e) (w 0x1d60a080338d22 0x1e6001802f03a1 0x1f4a02ec05d0ef1 0x1f63de8a5902ba)) (q (w 0x15542a98bf5019d 0x5043008075027e 0x1d452c860080eb 0x272c05b40758282) (w 0x50462185550aa6 0x1d403e807500ba 0x7c0a08079005e 0x124c35140198032))) (q (q (w 0x124c18b401f830e 0x1d616287b2805f 0x20da03cc60d07c1 0x2c00888a9110a) (w 0x21ac6d3407d8006 0x393c36a4099899e 0x5fc03988190e8e 0xe469d40a99cc6)) (q (w 0x2742055c7870ef2 0x34ec240849710a6 0x54c05580a901d6 0x8dc01482108153) (w 0x1b403f803104a6 0x2ab41ed81510dc2 0x1fd438083931112 0xff40bd841b01d6)))) (q (q (q (w 0x225c6ad8bc31c56 0x2a40a983e50b96 0xa409a86008053 0x69408b40298006) (w 0x2d2437585a30062 0xbc43ab81dd10b6 0xa46f187610ebe 0x2a6051802982a6)) (q (w 0x1d5c3af81430ec1 0x2a43068d3b02a6 0x2272014c1530052 0x1bcc166849700b6) (w 0x173c0a080e501d6 0x16e001877704ca 0xc0bf820f099d 0x216c37640a986ce))) (q (q (w 0x2c5424b806d13a2 0x2ae07280eb0212 0x2664084848f0749 0x183408440b38006) (w 0x28c0a98029016b 0x945c880308147 0x15c42d888b041a 0x22540368437071e)) (q (w 0xfd458a89b5006e 0x2a426780e50836 0xa408484810146 0xd9c35b8772804b) (w 0x9601480a3004a 0x943bc81310051 0xa6055817e804b 0x1bf202bc6150eed))))) (q (q (q (q (w 0x2a343fd85030242 0x18844a389b48147 0x22455040a98c46 0x226084895f112a) (w 0xbac044853f19f5 0xc422180a91a72 0x138413280a30ace 0x271439d834309a2)) (q (w 0x188c0a9810906ce 0x1e1a051c003004a 0x1de406387810aee 0x28e01280a30f0a) (w 0x158447383ab010d 0x32c01b8007027e 0xd9c4e284db0eb6 0x28c01281530212))) (q (q (w 0x74414b40a98006 0xc01280a30152 0x2a62fa86c68147 0x42424084e1051a) (w 0x2b8429a825e8157 0x112c00689c5011e 0x2c544da863f0b22 0x3600183670212)) (q (w 0x1f5c37a89010fb1 0x12c41598158811f 0x23c0bc82951536 0x13c1548d39071e) (w 0x4b400680e50e8e 0x99405583670c46 0x940a981090e76 0x34424e40ab8146)))) (q (q (q (w 0x26d4454844b125e 0x2de001810911ca 0x5ec733813f011d 0x95405b80e50e8e) (w 0x42439d80a30156 0x34e2055c02502a6 0x16dc3a3830b009e 0xdc006878701ca)) (q (w 0x1cec0518623114e 0x1dd401281530212 0x5a006c0ab0f0a 0x1c2c73386ed0566) (w 0x95405b80e513ae 0x1c9c3c28779001a 0x42439d80ab0ef6 0x36051802502a6))) (q (q (w 0x5e45381a1006d 0x5c12a81d10151 0x28c00681090902 0x1bca006c003004a) (w 0x54c3af850300a6 0x383c3bb86230f92 0x3401280310ae6 0x5c0228710802f)) (q (w 0x1ef43e4872b0f7e 0x399407780ed082a 0xc42b9875f0eee 0x5e0068153004a) (w 0x1d7c3b082f10245 0x1c0a022c02502a6 0x5ec07586f3074e 0x212a027c08f027e)))))) (q (q (q (q (q (w 0x4aa027c04f1cce 0x389c6018e35027e 0xf5c3de40a38c42 0x3940be861d099a) (w 0x399c0998c1302f6 0x18a402784810146 0x5c0068045004a 0x399c099404f8006)) (q (w 0x16dc260830b0147 0x1de43bb87870962 0x5c022804f0f0a 0x3401286230c42) (w 0x1160e88dde802f 0x149a027caa50de5 0x13c7338711060e 0x116409f856b0962))) (q (q (w 0x3bbc2098863006e 0x5c06a803103a2 0xc0128621001a 0x5e1a18498801b) (w 0x46c24085f51681 0xfcc084836700fa 0x13e001800d02a6 0xefc260805b02f5)) (q (w 0x4fc0a980d90c42 0x34012804f0c0a 0x16e012804f00ae 0x1bca054c4fb0299) (w 0x1d7c73280eb194e 0xc2055c1530ae6 0x144402780ab02ce 0x13e006802500b6)))) (q (q (q (w 0x1aa202dc0250936 0x78404585610756 0x4242478b190076 0x7440658297027e) (w 0x13c006802500b6 0x13c01280450006 0x34054803b8006 0x38c12a8372808b)) (q (w 0x34027803b008a 0x181c01b400d804a 0x36004800c804b 0xcba01dc5290c9d) (w 0x1b2417c81a304b2 0x153c47a8c850c32 0xdc012876f0962 0x1da417887610062))) (q (q (w 0x3442c808502a6 0x342344045804a 0xbe466f404f804a 0x114027800d10be) (w 0x12c4012861902a6 0xdc3b7854f0ec2 0x10b2022c1530ed2 0x13e2cb85930882)) (q (w 0x3442c80850089 0x21640424025804a 0x340a9803a808b 0x16e001802503a2) (w 0x2ae006813f089e 0x2ee47338ca30df1 0x399c37e40b78ac6 0x5ec0a980a701d6))))) (q (q (q (q (w 0x2dc3fe8c890e36 0x113c0a980a704ca 0x2ae006805b0156 0x2ac3058a671015) (w 0x16e012800d00b6 0x3402d88130109 0x2de0da80c28157 0xea061c81f02c5)) (q (w 0x31e0a9800d1026 0x32e3b08c8b10b5 0x5f4364806d0185 0x217c01080cb1422) (w 0xbc4305875d0c02 0x3440980c70062 0x54c055802500b6 0x23fc11540218006))) (q (q (w 0x1b9465f40ab82ee 0x182416b82d90156 0x31e5a487bc8157 0x1b403880c31a95) (w 0x27441cc80c702fa 0x182430180e51152 0xc440980210156 0x54c006802500b6)) (q (w 0x54c055817b0006 0x3402d88130062 0x54c0108de30042 0x28c4e840218012) (w 0x21f4108402582a6 0x9540bf806d046e 0x96010813f004a 0x18a406281e30b0d)))) (q (q (q (w 0x5f403682370472 0x9402dc00304aa 0x54c17840258042 0x2ae20b81248147) (w 0xc400681071089 0x31600680848187 0x1b22063c0c30145 0xfba065c03116a2)) (q (w 0x1b46458417177a 0x1dbc065885b0006 0xc406180c70ec2 0x840a98037004a) (w 0x399c369808e804b 0x744010813f0266 0x8402d8003004a 0x2d3202dc0a3006f))) (q (q (w 0x1dbc00184b101ca 0x1d8440c81530c1a 0xde0a9805b006e 0xc402dc5711051) (w 0x10f421f84ca811f 0x6ec13f8595085a 0x6fc498829303ea 0x1a7c02784e309aa)) (q (w 0x25c2cd84bf0d5e 0x4fc13280ef02ee 0xa62027c1370276 0x13c083803111fe) (w 0xc4292813f011e 0x2ee2027c265020e 0x18f42b886f900a6 0x8401880eb04ca)))))))) (q (q (q (q (q (q (q (w 0x13c0bd800d006e 0x3401b802502a6 0x82c0868192809f 0x39407580c51bca) (w 0x182c4788031001a 0x17b427740538006 0x20a420a88ff0daa 0x5fc03d8071016e)) (q (w 0x2f34292800d02a6 0x4fc09d813700b6 0x14c00681070062 0x840128037009e) (w 0x13c01b805302f6 0xea010c021004a 0xc401dc7650ae2 0x3401b802103a2))) (q (q (w 0x24001802502a6 0xcda010c0030e46 0x840a9800d0d22 0x54c0068032804b) (w 0x399c38640338042 0x54c3ab80eb0dda 0x1df401985710062 0x135a01bc021001a)) (q (w 0xdc036859f07ea 0x1d5c07586ed1cce 0xcc2b8803104aa 0x54c012800d0efa) (w 0xfd409c40378042 0xdc0bf806d0b3e 0xcc2b8803104aa 0x94010800d0efa)))) (q (q (q (w 0x14ec26e805e804b 0x34348877d004a 0x3e2006c02102a6 0xd7c41280230006) (w 0x32010c00306aa 0x272006c0030e46 0x42440b40238b9e 0x1b7c05940258902)) (q (w 0xde0a080848067 0x11f2027c8c30109 0xc1f740538006 0x17e001847880b7) (w 0x2152038c0030b7d 0xc41d407b8006 0x23e0018820810b 0x203a04ec00313cd))) (q (q (w 0xc40f40a38006 0x30e0018bb4816f 0x32a2062c003051d 0xc48c40c78006) (w 0x33e00188d68197 0x18a068c0031331 0x71c01840038006 0x366103803080c7)) (q (w 0xc2070c2050061 0x754018408d811a 0x22e045803081c7 0xc2075c21b11d1) (w 0x2d84018408f811e 0x3be0ce803081db 0xc207cc5810061 0x313c01840fd9dca))))) (q (q (q (q (w 0x42e775803081ff 0xc2086ca930061 0x454018410f8f4e 0x45622980308223) (w 0xc208bc51d0061 0x24401841199b76 0x48625d80308123 0xc2091c24f0061)) (q (w 0xe7c018412589ee 0x13610d804c8263 0x4b209ac5ad0061 0x2ac018412d8436) (w 0x21e04380308157 0xc203ac0750061 0x2240184007800e 0x4de4a280308113))) (q (q (w 0x1d5a018c11f0061 0x29e05387650d66 0x2c208fc00d0029 0x39fc01b40b1801a) (w 0x51c6b887ee8273 0x21ec3fe413b801a 0x51c09c813b0ac6 0x18209dc037001a)) (q (w 0xc04083814f0962 0x67c0a4800d028e 0x3401b81470276 0x41e00481390282) (w 0x362c09cc21d0fa5 0x41e083841a8277 0x4da03dc36900f5 0x15206cc08b01b2)))) (q (q (q (w 0x1de43c381378d56 0xe6c0778588827b 0x4f2077c559081e 0x41c01b877d0ae2) (w 0x119434c413d823e 0x1c403d80128287 0x50c006879e80e3 0xd5403882650282)) (q (w 0x3bc09e807d005e 0xa0c06c811f020e 0x1e4c27687ee80f7 0x3409e807b0ae2) (w 0x2aa03dc41b006e 0x15c453c40ab81a6 0x34e3be87870ef2 0x1e4a03dc00900f5))) (q (q (w 0x62060c5710182 0x41e00687711196 0x6e43ce84b10125 0x2522049c00d0f1e) (w 0x24c31e8ef7143a 0x1ec0a0810704ca 0x106c03d800d0432 0x16006800500f7)) (q (w 0x254014806d0065 0x1403d8283001a 0x3400c87708053 0x222049c00d1e22) (w 0x1ec002811b067e 0x128403086c48113 0x181430d88a3077e 0x1740a0800d0046)))))) (q (q (q (q (q (w 0x228a04ac08900c3 0x22404a8023032a 0x12042fa4089801a 0xe6c03d8109112a) (w 0x340478bd30112 0x2403040898112 0x159c01440618112 0xa600687710f02)) (q (w 0x159c3cb81390ff9 0x2400680290046 0x14054802980c2 0x2840b6406180f6) (w 0x4c44d0845d02e2 0x2c6c1aa89e11462 0x7e01784fb003e 0x7c1a980390ce1))) (q (q (w 0x248c03582f90a22 0x1304097800d0962 0x140a0807b0126 0x1ddc00687710052) (w 0x1de43c384b100c2 0x1e340dc812a803f 0xe6006879d0f1e 0x173c4a08d9d0e05)) (q (w 0xe400f82650052 0x140a080610046 0x11946ce86f480d7 0x23e2588b368113) (w 0xe40358a1d0111 0x1401481410046 0x7e00f826500c2 0x3400f8d9d1665)))) (q (q (q (w 0x1f2a00fc0050052 0x7c2e781410cf6 0x120428b402380c2 0x1e3c0d3886b07ea) (w 0x5040c587768073 0x15cc0568b3680d7 0x8c01c806b0c02 0x50403d800d00c2)) (q (w 0x7c01485cf000a 0x36c3fe40058012 0x1420d401f8276 0x8e23987e8800b) (w 0xa6240835700a5 0xe63cb85610f29 0x1dfa030c0050179 0x186030800510ae))) (q (q (w 0x123c042815b0dd9 0x1740848367092e 0x1a4468d800d0ee2 0x176004828300c2) (w 0x1860068ddf0031 0x13a035c4970211 0xe600680050072 0x2fd203dc06b0f3d)) (q (w 0x1ec3c6878f0372 0x1e5408f805d0072 0x24006879d000a 0x1446180448073) (w 0x230c0578600808b 0x1432a407b800a 0x1ac02386fa810b 0x1ec04285611bbe))))) (q (q (q (q (w 0x17408f8039008a 0x1ac08f4047800a 0x140428ddf008a 0x22628d86fc810b) (w 0x11c03d8039010a 0x22546ae86d4808f 0x133c1fa840b1d6a 0xd9c08480070902)) (q (w 0xe4002800d0032 0x11c1418623008a 0x1ac044400780ba 0x1c3fe801900d7) (w 0x3402280470c46 0x13a003c039023e 0x116002800701d6 0x90c0028e6b14dd))) (q (q (w 0x2a5c02380070072 0x1c01c805d0486 0xe4035811e800f 0x11400380610ffa) (w 0x1e00480050072 0x217201cc00d0769 0x2a5c10a81ff00de 0x287409f826305be)) (q (w 0x230c3ee86db1d52 0x36247528e570602 0x343c51e80ab001a 0x1160038005006e) (w 0x3aa441484b10a4d 0xc0446180450ad2 0xdc6c48ea51cae 0x2ac1f6800d000a)))) (q (q (q (w 0x1401b8d0f147a 0x3243b84037800e 0x144618007001a 0x340548018808b) (w 0x47c01b8007008a 0x2a408f40458012 0x3bba023c037000e 0x11646958863011e)) (q (w 0x1c002800d008e 0x2408f8045006e 0x1d842588500800b 0x1d643ab87690ede) (w 0x2d2003c005001a 0x140534037800a 0x11403a811e808b 0x12d2023c41b008b))) (q (q (w 0x1e043c387790246 0x1766488720809f 0x5c40d680df0041 0xe740bc84ab02de) (w 0x341c78c5300a2 0x78c62e85f08043 0x3ec24b82a700be 0x2baa028c6a7058e)) (q (w 0x10941e28051035a 0x28c02d80c311da 0x1e743ec805d0042 0x1e3a010c0d1001a) (w 0x8454b86cd183a 0x39143cb4021801a 0x48c027800d0042 0x4c087823d0626))))))) (q (q (q (q (q (q (w 0x294068800d03e2 0x1c08f8045008e 0x223460e86bc8043 0x22c02c80871116) (w 0x294010804703e2 0x8608f8045000e 0x1d4022c005016a 0xd3c0594047823e)) (q (w 0x106c018404f8236 0x240238021008a 0x222c42d88908043 0x1bac0828d708063) (w 0x2064258807114fa 0x1dbc017876106aa 0x1d5c3ae8021002a 0x3bc002800d0eb2))) (q (q (w 0xdc20d80d90042 0x1dbc17881f6802b 0x1d9c3ab800d0eb2 0x1d400ac015000a) (w 0x2c6c0678354806f 0xdc08f402f805e 0x11607e8020806f 0x4e06881f10025)) (q (w 0x152023c435013d 0x441388047125e 0x114009806d0062 0xdc08f80a50836) (w 0x47a009c0150042 0x540098091058a 0xea009c0090042 0x4c20d860d0212)))) (q (q (q (w 0x345a00ac0050eae 0x1d643b7830105e2 0x4c68f8757001a 0x5600280150ece) (w 0x86009814105dd 0x343c985cd0161 0x7a01bc1410063 0x11ba00fc0130282)) (q (w 0x4c00f8e910b9a 0x40a00fc021006e 0x90c3bd802180da 0x4c00687710f02) (w 0xee00f841a806f 0xec022c00d02a9 0x159c01b8032808f 0xec08f80130f02))) (q (q (w 0x4ec09387d88067 0xcc023803b0026 0xcc26d8a428067 0x2408f80150076) (w 0x24342d881ba8067 0x2fc4fc40378382 0x5ec006878f0ee2 0xc0c01b800d0372)) (q (w 0x153c2588619060a 0x7c444780410f3a 0x1e5c3c987950f1e 0x343b887290f22) (w 0x3ac08f80a50282 0x54019801f0026 0x100c14084ca8077 0x153c25884cd080e))))) (q (q (q (q (w 0x1dfc3c087790f0e 0x47c0a085d30ef6 0x15654b87f6808f 0x5ea02cc2c71775) (w 0x6f402c870301ce 0x1ce4020886d006e 0xbec17e81f90fca 0x90c08f8e6917aa)) (q (w 0x3419a8d8b0026 0x4c075811f014a 0x90c02a846f03e2 0x7c01d80470026) (w 0x1ff201bc0150066 0x36bc3f88a8d07c6 0x4c01d8047006e 0x13a00fc01f0066))) (q (q (w 0x11400f403780da 0x6f403680f48077 0x13841b08bad0166 0xec00980eb023e) (w 0x2242019c033003e 0x1a94160804f0106 0x5405287750f0e 0x106019801f023e)) (q (w 0x39a2022cf0b009d 0xcd400780451b16 0x4c08f80a5001a 0x5400f803b0082) (w 0xcc00f80150582 0x47c54680448067 0x2400f80330f5e 0x1df42e680d2803f)))) (q (q (q (w 0xbc44640338026 0x1b8c03680c7016e 0x1fbc2b8845710b6 0x1e7439c87e50fb2) (w 0x4b400a80a5001a 0xee08f801f0026 0x10600685e90f25 0x28b44458559005d)) (q (w 0x8f412086d5018e 0x540528a97043a 0x47c00f8013025a 0xcc01d80c10082) (w 0xbe0a08013001a 0x4c0178d0f0ce5 0x1fbc41483968067 0xcc2e68dcd0efa))) (q (q (w 0x4c0178d0f0082 0x8402d402f8282 0x105c69684bd047a 0x1dc42b684570d96) (w 0x34393877b0efe 0x2a401740218026 0x106c017c11f003e 0x10c414d805e8067)) (q (w 0xee2e085ef019a 0x47c00f851f0041 0x2d3c58d803a8043 0x8601980208077) (w 0x1fdc72680030dc5 0x5aa020c79d111a 0x103c3c7888f0006 0x4b401081f10076)))))) (q (q (q (q (q (w 0x29400f802f0066 0x34009811f002a 0x8f473b805a808b 0x103c0be8a9700da) (w 0x179c1898efa808f 0x222c0328003058a 0x11c097813f0266 0xec2078041008a)) (q (w 0x34019802103e2 0x4b408f8015014a 0x2a4017801f0026 0xe004811f003e) (w 0x1c3d881130061 0xc00680188027 0x181200fc013002b 0x186c02b880b028a))) (q (q (w 0xc0038013003e 0x39401440078836 0x3764009cbc9170a 0x65c001800d0f1a) (w 0xc003800d0f2e 0x1c707800d0032 0x11243ce40078006 0x643cb878d003f)) (q (w 0xc0038ddf001a 0x660018038800f 0x1d62003c009000d 0x86002800d00a2) (w 0x144001800500cd 0x8608f8021002a 0x1e3a014c2c70bcd 0xc010878d050a)))) (q (q (q (w 0x1efc021402f801a 0x13043738a9705be 0x3bdc316885b027e 0x9b429289490602) (w 0xbc00a8a3d1196 0x8601081410006 0x379400cc0150031 0x1d5a010c0030042)) (q (w 0x1d62017c00500ea 0x9e002800d004e 0xbc013807500f1 0x12a002c007000a) (w 0xe40024027806a 0xbe001811f0042 0x14017804d0029 0x8408f8003001a))) (q (q (w 0xdcc4f08006800b 0x35400c4007800e 0x47c0018005000e 0xb4c001c0090042) (w 0x1e0708002800b 0xa002c0050401 0x19d4001400d8bb2 0x664378002802b)) (q (w 0xa010c09d0005 0x124001402f9d36 0xce08e80028063 0xa01cc2730005) (w 0x454001403b807e 0x10608b8002807f 0xa021c1210005 0x2341194003853a))))) (q (q (q (q (w 0xb140318032808b 0x1260628068808f 0x23408c802d0195 0x1360208468805b) (w 0x34e401c81750085 0x20b426f804c8073 0xaa026c0190a52 0x15a4012402b905a)) (q (w 0x37409440258df6 0x23ec47e804303de 0xb669c89e1005a 0xb434b810b11f5) (w 0x3a9c240848b004a 0x36241588d0318f2 0x395c01d85b70962 0x1dcc01f80691d52))) (q (q (w 0x1dcc026860110be 0x18c2016c85f0042 0x217c010802d0102 0x10e42f86f6805b) (w 0x136424580390049 0x21ac754402580d2 0xe401280308073 0x395c01d8d890562)) (q (w 0x13402180691d52 0xb4006803f0042 0x176c554855e801b 0x10143ac84870906) (w 0xec43584b1034e 0x1db43b0876f0d92 0x2ac00687250ec6 0x360108773009a)))) (q (q (q (w 0xac75481371cad 0x84026800d0032 0x60c0928bd2801b 0x8402680ab001a) (w 0x28f40158018801b 0x102006c021001a 0x1c00680f909be 0x12431840258032)) (q (w 0x1e0c0068025008a 0x943b9878310e6 0x3600680470032 0x32012c3fb0c61) (w 0x92015c4e1138a 0x8401540259bbe 0x9600c8021004a 0x9400389e11a51))) (q (q (w 0x434012402b801a 0xb92012c02b001a 0xae071850502ae 0xac001c0030545) (w 0x3fa012c00d004a 0x94006800709c2 0x1dbc15e8760800f 0x138408840258ed2)) (q (w 0x1e010800d000e 0x62006c02107e5 0x8427e4007800e 0xae4168529000e) (w 0x1a016cbcd000d 0x8452b85cf113e 0x19ea006c02b001a 0x1d7c2708b9907f6))))))))) (q (q (q (q (q (w 0x84012876f0bee 0x424006802b000e 0x36015800d0c1a 0x4e1fe80131799) (w 0x9616281cf0065 0x90c03f865f1799 0x2d5413780f68057 0x1e32018c7fb04fa)) (q (w 0xac05c40138026 0xac0a9801e8073 0x2b8c32c401f9c1e 0xaac04c80ad0902) (w 0x1e343e58a57109e 0x7c3e1800702a6 0x7e0108007001a 0x383c0a980390025))) (q (q (w 0x1c006801f14ae 0x13e401940138042 0x1bf402982c71126 0x1f7c0d986110902) (w 0x7c07d86fc803f 0xd43ef81b30c22 0x1ccc3ef831f1552 0x54c3cb87fd0f8a)) (q (w 0x3ec27c8052803f 0x1bf201ac4971126 0xaac019803500ee 0x1f7c003823f003e) (w 0x1e5c3fe87c50e66 0x1c707810302a6 0x7e0a987970fbe 0x1bf401e827b0095)))) (q (q (q (w 0x37fc128817f1692 0x1c707801f0046 0x1f1439987df14ae 0x1e5c01887f10ffa) (w 0x1ccc0af87c50ffa 0x340a980130fbe 0x4e01080071c1e 0x3200fcadd1029)) (q (w 0x7ec1154023804a 0x3a4335827b038a 0x9603f8bcd004e 0x1f6c3f780290df2) (w 0x21946e685cd0e5e 0x295c0b280210506 0x1c01180211a86 0x35a009c013001a))) (q (q (w 0x2d745ab84bf0cce 0x1ae40034027812e 0x6c002822a8053 0x2d5c013866d0002) (w 0x185a000c23f0176 0x2002c5b90612 0x2a6c002801f0ae6 0xa0c2928bcd02fa)) (q (w 0x1c03f857309d6 0x1cdc0a986650c3e 0x62e388030fc6 0x3c400e83df0fad) (w 0x13ac0128b5d0cae 0x1fd43f187371006 0x2ec00382830ae6 0xc2454d8616800b))))) (q (q (q (q (w 0x5f440180050b72 0xb4143800700fe 0x187c2e386650002 0x3400981530052) (w 0x350c36c4001800e 0x4c34580070042 0x402000c0010f96 0x400980071bca)) (q (w 0x223c04186cc8003 0x12040f6802f12d2 0x4240278b390f2e 0x2940a987930152) (w 0x2e3c5d640058b9a 0x90c00f4013800e 0x6e2708005000e 0x7b4402802f01e5))) (q (q (w 0x6c0278b390026 0x13840528153000e 0x401086f7006e 0x4e00080a9001a) (w 0x213c15587170065 0x8427080050fd2 0x400685cd000e 0x20ba002c6f70026)) (q (w 0x3400282c50a3e 0x8c0108d0e800b 0x36c2002c007000a 0x1bdc2e381090902) (w 0x143228001000a 0x12042ee400d869a 0x2ce408485b70a0e 0x138468787f50fee)))) (q (q (q (w 0x188c00280010042 0x24003800d0ada 0x120465040018032 0x1e0058000800b) (w 0x2005c3410001 0x3c000400d867a 0x460088000801f 0x26a009c33f0001)) (q (w 0x6600780070022 0x1eda00bc0170001 0x2403e81df000a 0x1600083fd0506) (w 0x54c2ae802b0f15 0x1aa43d080050eba 0x3c00880010632 0x543ae4005800e))) (q (q (w 0xc00585cd0ba2 0x4d400040038002 0x18040078011000e 0x5c3d480030632) (w 0x1c0078001000a 0x3b44fe40038022 0x5fc07281e6800b 0x26006800b0012)) (q (w 0x1e8403680730009 0x6400380010006 0x432880088007 0x400180088003) (w 0x40c880088003 0x13001a 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h15 h31 h48 h79 h84 h95 h107 h109 h112 h119 h123 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have u131 := (R Z3343 u209 209)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2577354 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4166 u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1048,Z2021,(R u63 Z3136 63)⟩,⟨Z329,(R u18 Z1306 18),Z2223,Z3613⟩,⟨(R Z559 u79 79),Z1504,(R Z2644 u123 123),Z3938⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u98 Z1827 98),Z2901,Z4061⟩⟩,⟨⟨(R u65 Z115 65),Z1139,(R Z2061 u112 112),(R u63 Z3238 63)⟩,⟨Z394,(R (R Z1389 u95 95) u123 123),Z2285,Z3725⟩,⟨Z611,(R (R Z1630 u31 31) u160 160),(R u84 Z2692 84),(R Z3960 u126 126)⟩,⟨Z815,Z1894,Z2948,Z4080⟩⟩,⟨⟨Z194,Z1190,(R u34 Z2125 34),Z3318⟩,⟨(R u1 Z423 1),Z1427,(R (R (R Z2378 u109 109) u112 112) u126 126),Z3895⟩,⟨Z643,(R u98 (R u65 Z1694 65) 98),Z2746,Z4020⟩,⟨Z936,(R u98 Z1942 98),Z2994,Z4108⟩⟩,⟨⟨Z275,Z1235,(R u107 Z2197 107),Z3493⟩,⟨(R (R Z509 u66 66) u90 90),(R (R Z1473 u31 31) u157 157),(R (R Z2539 u81 81) u114 114),Z3916⟩,⟨Z711,Z1778,(R u63 Z2808 63),(R Z4040 u109 109)⟩,⟨(R u84 (R u82 Z999 82) 84),Z1985,(R Z3094 u188 188),Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1069,(R u48 Z2029 48),(R u63 Z3140 63)⟩,⟨Z336,Z1350,(R u48 Z2241 48),Z3637⟩,⟨(R Z588 u140 140),Z1513,Z2652,Z3944⟩,⟨(R u48 (R u15 Z781 15) 48),(R u98 Z1837 98),(R (R Z2909 u119 119) u128 128),Z4065⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1154 u31 31) u151 151),Z2070,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨Z400,(R (R Z1393 u95 95) u123 123),(R (R Z2302 u47 47) u173 173),Z3756⟩,⟨Z615,(R Z1653 u95 95),Z2707,Z3987⟩,⟨(R (R Z826 u79 79) u112 112),(R Z1904 u109 109),Z2958,Z4092⟩⟩,⟨⟨(R u1 Z212 1),Z1202,(R u34 Z2135 34),Z3325⟩,⟨(R u65 Z440 65),(R u84 Z1437 84),(R (R u48 (R Z2456 u47 47) 48) u176 176),Z3901⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1730 98),(R Z2750 u119 119),Z4026⟩,⟨(R u84 Z949 84),(R u98 Z1949 98),(R u63 Z3023 63),Z4112⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1259,(R u107 Z2203 107),Z3505⟩,⟨(R u15 Z517 15),Z1490,(R u34 (R u18 Z2561 18) 34),Z3922⟩,⟨Z718,(R u107 Z1790 107),(R u63 Z2817 63),Z4046⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2002,Z3113,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1074 u81 81) u86 86),Z2041,(R (R Z3175 u109 109) u126 126)⟩,⟨(R Z348 u79 79),Z1361,(R u107 Z2253 107),Z3651⟩,⟨Z595,Z1529,Z2678,Z3949⟩,⟨(R u15 Z785 15),Z1854,(R Z2933 u185 185),Z4071⟩⟩,⟨⟨Z141,Z1167,(R u107 Z2093 107),(R u63 Z3268 63)⟩,⟨Z404,Z1401,(R u48 Z2332 48),Z3799⟩,⟨(R u15 Z621 15),(R (R Z1657 u95 95) u128 128),(R Z2724 u181 181),Z4007⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1916 34),(R Z2962 u123 123),Z4097⟩⟩,⟨⟨(R u65 Z227 65),(R u84 Z1215 84),(R u98 Z2152 98),Z3422⟩,⟨(R u65 Z447 65),(R Z1443 u90 90),Z2488,Z3905⟩,⟨(R Z694 u142 142),(R u98 Z1736 98),Z2761,Z4031⟩,⟨(R u84 Z953 84),Z1959,(R u63 Z3036 63),(R Z4128 u109 109)⟩⟩,⟨⟨(R u15 Z308 15),Z1277,(R u107 Z2211 107),Z3525⟩,⟨(R Z536 u43 43),(R Z1495 u95 95),(R Z2617 u179 179),Z3927⟩,⟨Z722,Z1799,(R u63 Z2824 63),Z4050⟩,⟨(R u84 Z1021 84),(R Z2009 u119 119),(R Z3121 u123 123),Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1094 18),Z2053,(R Z3201 u190 190)⟩,⟨Z353,(R (R Z1367 u31 31) u155 155),Z2265,Z3697⟩,⟨Z600,Z1606,(R u84 Z2682 84),Z3956⟩,⟨(R u48 Z795 48),Z1877,Z2944,Z4076⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z1180 u95 95) u119 119),(R Z2115 u109 109),(R u63 (R u48 Z3272 48) 63)⟩,⟨(R u1 Z411 1),Z1413,(R u48 Z2343 48),Z3848⟩,⟨(R u15 Z631 15),(R u34 (R u1 Z1668 1) 34),Z2735,(R Z4015 u126 126)⟩,⟨(R u18 Z887 18),(R u98 Z1932 98),Z2972,(R Z4101 u126 126)⟩⟩,⟨⟨(R u65 Z237 65),(R u84 Z1225 84),(R u98 Z2160 98),Z3445⟩,⟨Z455,Z1467,Z2513,Z3912⟩,⟨Z701,Z1752,Z2782,Z4035⟩,⟨Z963,(R (R Z1979 u47 47) u167 167),Z3081,(R (R Z4132 u109 109) u126 126)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z1286 u81 81) u90 90),(R (R u107 Z2219 107) u123 123),Z3560⟩,⟨(R u107 Z547 107),Z1500,Z2630,Z3934⟩,⟨(R (R (R u15 Z746 15) u47 47) u143 143),(R u34 Z1810 34),Z2863,(R Z4055 u109 109)⟩,⟨Z1038,(R u48 Z2016 48),(R u63 Z3126 63),Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4167 u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1063,(R u48 Z2025 48),(R u63 Z3137 63)⟩,⟨Z330,Z1341,(R u48 Z2235 48),Z3632⟩,⟨Z565,Z1507,(R (R Z2645 u119 119) u123 123),(R Z3939 u126 126)⟩,⟨Z777,(R u98 Z1828 98),Z2904,Z4062⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1150 u31 31) u151 151),(R Z2062 u112 112),(R u63 Z3241 63)⟩,⟨Z395,(R (R Z1390 u95 95) u123 123),(R (R Z2297 u47 47) u173 173),Z3726⟩,⟨Z612,(R (R Z1631 u31 31) u160 160),(R u84 Z2693 84),Z3981⟩,⟨Z817,(R Z1899 u109 109),Z2955,(R Z4083 u109 109)⟩⟩,⟨⟨(R u1 Z206 1),Z1191,(R u34 Z2128 34),Z3319⟩,⟨(R u1 Z424 1),(R u84 Z1428 84),(R (R (R Z2379 u109 109) u112 112) u126 126),Z3896⟩,⟨Z650,(R u98 (R u65 Z1695 65) 98),(R Z2747 u119 119),Z4021⟩,⟨(R Z938 u20 20),(R u98 Z1943 98),(R (R (R Z3016 u90 90) u114 114) u126 126),Z4109⟩⟩,⟨⟨Z277,Z1236,(R u107 Z2198 107),Z3495⟩,⟨(R (R Z510 u66 66) u90 90),Z1478,(R u34 (R u18 Z2551 18) 34),(R Z3917 u126 126)⟩,⟨Z713,(R u107 Z1780 107),(R u63 Z2811 63),Z4042⟩,⟨(R u84 (R u82 Z1000 82) 84),Z1988,(R Z3096 u188 188),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1070 u81 81) u86 86),(R u48 Z2031 48),(R u127 Z3161 127)⟩,⟨Z342,Z1351,(R u48 Z2242 48),Z3639⟩,⟨(R Z590 u140 140),Z1515,Z2653,Z3945⟩,⟨(R u15 Z782 15),(R u98 Z1839 98),(R (R Z2910 u119 119) u128 128),Z4066⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1155 u31 31) u151 151),Z2083,(R u63 Z3265 63)⟩,⟨Z401,Z1394,Z2329,Z3765⟩,⟨Z616,(R (R Z1654 u95 95) u128 128),Z2719,Z3993⟩,⟨(R (R Z827 u79 79) u112 112),Z1905,(R Z2959 u123 123),Z4094⟩⟩,⟨⟨(R u65 Z221 65),(R Z1205 u20 20),(R u98 Z2145 98),Z3327⟩,⟨(R u65 Z441 65),(R u84 Z1438 84),(R (R u48 (R Z2458 u47 47) 48) u176 176),Z3902⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1731 98),(R Z2752 u119 119),Z4028⟩,⟨(R u84 Z950 84),(R u98 Z1950 98),(R u63 Z3025 63),(R Z4113 u126 126)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1260,(R u107 Z2205 107),Z3506⟩,⟨(R u15 Z518 15),Z1491,Z2594,Z3923⟩,⟨Z719,Z1791,(R u63 Z2820 63),Z4047⟩,⟨(R u84 (R u82 Z1010 82) 84),(R Z2005 u119 119),(R (R Z3118 u123 123) u128 128),Z4155⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z1075 u81 81),Z2043,(R Z3198 u190 190)⟩,⟨(R Z350 u79 79),(R (R Z1363 u31 31) u155 155),(R u107 Z2257 107),Z3668⟩,⟨Z597,(R (R (R Z1548 u86 86) u90 90) u126 126),Z2679,(R Z3951 u109 109)⟩,⟨(R u48 (R u15 Z786 15) 48),Z1866,(R Z2934 u185 185),Z4073⟩⟩,⟨⟨(R (R Z164 u2 2) u20 20),(R Z1176 u95 95),(R u107 Z2094 107),(R u63 Z3269 63)⟩,⟨Z405,Z1404,(R u48 Z2333 48),Z3813⟩,⟨(R u15 Z622 15),(R Z1658 u128 128),(R Z2726 u181 181),Z4009⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1917 34),(R Z2964 u123 123),Z4098⟩⟩,⟨⟨(R u65 Z231 65),Z1216,(R u98 Z2154 98),Z3424⟩,⟨(R u65 Z449 65),Z1447,Z2499,Z3906⟩,⟨(R Z695 u142 142),(R u98 Z1739 98),Z2767,Z4032⟩,⟨Z960,Z1961,Z3071,(R Z4129 u109 109)⟩⟩,⟨⟨(R u15 Z309 15),Z1280,(R u107 Z2214 107),Z3546⟩,⟨Z541,(R Z1496 u95 95),(R Z2619 u179 179),Z3928⟩,⟨Z723,(R u34 Z1800 34),(R u63 Z2826 63),Z4051⟩,⟨Z1023,(R Z2010 u119 119),(R (R Z3122 u123 123) u128 128),Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1129,Z2056,(R u63 Z3233 63)⟩,⟨Z384,Z1370,Z2269,Z3703⟩,⟨Z601,Z1617,(R u84 Z2683 84),Z3957⟩,⟨(R u48 Z796 48),Z1881,Z2945,Z4077⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1181 u95 95) u119 119),Z2117,(R u63 Z3273 63)⟩,⟨(R u1 Z417 1),(R Z1418 u20 20),(R u48 Z2345 48),Z3854⟩,⟨(R u15 Z632 15),(R u34 (R u1 Z1669 1) 34),Z2743,Z4017⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R u98 Z1936 98),Z2977,(R Z4102 u126 126)⟩⟩,⟨⟨(R u65 Z238 65),(R u84 Z1226 84),(R u98 Z2161 98),Z3488⟩,⟨Z463,(R (R Z1469 u31 31) u157 157),Z2525,Z3913⟩,⟨Z703,Z1765,(R (R (R Z2801 u86 86) u114 114) u126 126),Z4036⟩,⟨(R Z969 u81 81),(R (R Z1982 u47 47) u167 167),Z3087,Z4141⟩⟩,⟨⟨(R u15 Z317 15),(R u18 Z1290 18),(R (R u107 Z2220 107) u123 123),Z3582⟩,⟨(R u107 Z548 107),Z1501,(R (R Z2641 u119 119) u123 123),Z3935⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R u34 Z1812 34),Z2869,Z4057⟩,⟨Z1039,Z2017,(R u63 Z3127 63),Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1064,(R u48 Z2026 48),(R u63 Z3138 63)⟩,⟨Z332,Z1344,(R u48 Z2236 48),Z3633⟩,⟨Z575,Z1509,(R (R Z2646 u119 119) u123 123),Z3941⟩,⟨(R u15 Z778 15),(R u98 Z1829 98),(R (R Z2906 u119 119) u128 128),Z4063⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1151 u31 31) u151 151),(R Z2063 u112 112),(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191)⟩,⟨Z398,(R Z1391 u123 123),(R (R Z2299 u47 47) u173 173),Z3729⟩,⟨Z613,Z1643,Z2700,Z3983⟩,⟨Z820,(R Z1900 u109 109),Z2956,(R Z4084 u109 109)⟩⟩,⟨⟨(R u1 Z207 1),Z1192,(R u34 Z2131 34),Z3321⟩,⟨(R u65 Z434 65),(R u84 Z1429 84),(R u127 (R u107 Z2425 107) 127),Z3898⟩,⟨Z652,(R u34 Z1719 34),(R Z2748 u119 119),Z4022⟩,⟨(R Z941 u20 20),(R u98 Z1944 98),(R (R (R Z3017 u90 90) u114 114) u126 126),Z4110⟩⟩,⟨⟨Z282,Z1248,(R u107 Z2200 107),Z3496⟩,⟨Z512,Z1480,(R u34 (R u18 Z2557 18) 34),Z3918⟩,⟨Z714,(R u107 Z1781 107),(R u63 Z2814 63),Z4044⟩,⟨(R u84 (R u82 Z1007 82) 84),Z1991,Z3111,(R Z4151 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1071 u81 81) u86 86),Z2034,(R u127 Z3163 127)⟩,⟨Z345,Z1356,(R Z2247 u43 43),Z3641⟩,⟨Z593,Z1516,Z2655,Z3946⟩,⟨(R u15 Z783 15),Z1850,(R Z2911 u128 128),Z4067⟩⟩,⟨⟨(R u65 Z130 65),Z1156,(R Z2086 u43 43),(R u63 Z3266 63)⟩,⟨Z402,Z1395,(R u48 Z2330 48),Z3773⟩,⟨Z617,(R (R Z1655 u95 95) u128 128),(R Z2721 u181 181),(R Z3997 u109 109)⟩,⟨(R (R Z828 u79 79) u112 112),(R u34 Z1906 34),(R Z2960 u123 123),Z4095⟩⟩,⟨⟨(R u65 Z225 65),(R u84 Z1213 84),(R u98 Z2148 98),Z3328⟩,⟨(R u65 Z443 65),Z1439,(R (R u48 (R Z2459 u47 47) 48) u176 176),Z3903⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1732 98),Z2753,Z4029⟩,⟨(R u84 Z951 84),Z1955,(R u63 Z3029 63),(R Z4125 u109 109)⟩⟩,⟨⟨Z300,Z1273,(R u107 Z2207 107),Z3517⟩,⟨(R u15 Z524 15),Z1493,(R Z2615 u179 179),Z3924⟩,⟨Z720,(R u107 Z1792 107),(R u63 Z2821 63),Z4048⟩,⟨(R u84 (R u82 Z1011 82) 84),(R Z2007 u119 119),(R (R Z3119 u123 123) u128 128),Z4156⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1077 18),Z2044,(R Z3199 u190 190)⟩,⟨(R Z351 u79 79),(R (R Z1364 u31 31) u155 155),(R u107 Z2258 107),Z3670⟩,⟨Z598,(R (R (R Z1551 u86 86) u90 90) u126 126),(R u84 Z2680 84),Z3953⟩,⟨(R u48 (R u15 Z787 15) 48),Z1867,(R Z2935 u185 185),Z4074⟩⟩,⟨⟨Z172,(R (R Z1177 u95 95) u119 119),Z2100,(R u63 (R u48 Z3270 48) 63)⟩,⟨Z406,Z1406,Z2339,Z3816⟩,⟨Z628,(R u34 (R u1 Z1663 1) 34),Z2732,Z4011⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1918 34),Z2965,Z4099⟩⟩,⟨⟨(R u65 Z232 65),Z1217,(R u98 Z2157 98),Z3427⟩,⟨(R u65 Z450 65),Z1455,Z2511,(R Z3908 u109 109)⟩,⟨Z698,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2768,(R Z4033 u126 126)⟩,⟨Z961,Z1962,Z3074,(R Z4130 u109 109)⟩⟩,⟨⟨Z310,(R (R Z1282 u81 81) u90 90),(R (R u107 Z2217 107) u123 123),Z3553⟩,⟨(R u107 Z542 107),(R Z1497 u95 95),(R Z2620 u179 179),(R Z3930 u109 109)⟩,⟨(R u15 Z726 15),(R u34 Z1801 34),Z2859,Z4052⟩,⟨Z1025,Z2011,Z3124,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1132,(R Z2058 u112 112),(R u63 Z3234 63)⟩,⟨Z388,Z1375,(R Z2275 u112 112),Z3704⟩,⟨Z604,(R (R Z1628 u31 31) u160 160),Z2690,Z3958⟩,⟨(R u48 Z797 48),Z1882,Z2946,(R Z4078 u126 126)⟩⟩,⟨⟨Z185,Z1182,(R u34 Z2119 34),(R u63 (R u48 Z3274 48) 63)⟩,⟨(R u1 Z420 1),(R u84 Z1425 84),Z2354,Z3866⟩,⟨(R u15 Z633 15),(R u98 (R u65 Z1689 65) 98),Z2744,Z4018⟩,⟨Z917,(R u98 Z1937 98),Z2978,(R Z4104 u109 109)⟩⟩,⟨⟨(R u65 Z239 65),(R u84 Z1227 84),(R u98 Z2163 98),Z3489⟩,⟨Z486,(R (R Z1470 u31 31) u157 157),(R (R Z2537 u81 81) u114 114),Z3914⟩,⟨Z707,(R Z1770 u43 43),(R (R (R Z2804 u86 86) u114 114) u126 126),Z4037⟩,⟨(R u84 (R u82 Z997 82) 84),(R (R Z1983 u47 47) u167 167),(R Z3092 u188 188),Z4143⟩⟩,⟨⟨(R u15 Z318 15),(R u18 Z1299 18),(R (R u107 Z2221 107) u123 123),Z3602⟩,⟨(R u107 Z554 107),Z1502,(R (R Z2642 u119 119) u123 123),Z3936⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R u34 Z1814 34),Z2875,Z4059⟩,⟨Z1044,(R u48 Z2019 48),(R u63 Z3128 63),(R Z4164 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1065,(R u48 Z2028 48),(R u63 Z3139 63)⟩,⟨Z333,Z1349,(R u48 Z2240 48),Z3635⟩,⟨(R Z587 u140 140),Z1510,Z2647,Z3943⟩,⟨(R u15 Z780 15),(R u98 Z1836 98),(R (R Z2907 u119 119) u128 128),(R Z4064 u126 126)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1153 u31 31) u151 151),Z2064,(R u127 Z3255 127)⟩,⟨Z399,(R (R Z1392 u95 95) u123 123),(R (R Z2300 u47 47) u173 173),Z3745⟩,⟨Z614,Z1644,Z2703,Z3985⟩,⟨(R (R Z825 u79 79) u112 112),(R Z1903 u109 109),Z2957,Z4091⟩⟩,⟨⟨(R u1 Z211 1),Z1197,(R u34 Z2132 34),Z3323⟩,⟨(R u65 Z437 65),Z1430,(R u48 Z2450 48),Z3900⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 (R Z1729 u2 2) 34),(R Z2749 u119 119),(R Z4024 u109 109)⟩,⟨(R u84 Z948 84),(R u98 Z1948 98),(R u63 Z3019 63),Z4111⟩⟩,⟨⟨Z288,Z1256,(R u107 Z2201 107),Z3498⟩,⟨(R u15 Z513 15),Z1482,(R u34 (R u18 Z2560 18) 34),Z3920⟩,⟨Z716,(R u107 Z1789 107),(R u63 Z2815 63),Z4045⟩,⟨(R u84 (R u82 Z1008 82) 84),Z1999,Z3112,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1072 u81 81) u86 86),Z2040,(R u127 Z3165 127)⟩,⟨(R Z347 u79 79),Z1357,(R u107 Z2252 107),Z3642⟩,⟨Z594,Z1525,(R Z2673 u20 20),Z3948⟩,⟨(R u48 (R u15 Z784 15) 48),Z1852,Z2912,(R Z4069 u109 109)⟩⟩,⟨⟨Z139,Z1158,(R Z2088 u43 43),(R u63 (R u48 Z3267 48) 63)⟩,⟨Z403,Z1400,(R u48 Z2331 48),Z3774⟩,⟨Z618,(R (R Z1656 u95 95) u128 128),(R Z2722 u181 181),Z4005⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1910 34),(R Z2961 u123 123),Z4096⟩⟩,⟨⟨(R u65 Z226 65),(R u84 Z1214 84),(R u98 Z2151 98),Z3357⟩,⟨(R u65 Z446 65),(R u84 Z1440 84),(R (R u48 (R Z2460 u47 47) 48) u176 176),Z3904⟩,⟨Z671,(R u98 Z1735 98),Z2755,Z4030⟩,⟨(R u84 Z952 84),Z1958,(R u63 Z3031 63),(R Z4127 u109 109)⟩⟩,⟨⟨(R u15 Z302 15),Z1274,(R u107 Z2209 107),Z3521⟩,⟨(R u15 Z529 15),(R Z1494 u95 95),(R Z2616 u179 179),Z3925⟩,⟨Z721,Z1795,(R u63 Z2823 63),(R Z4049 u126 126)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R Z2008 u119 119),(R (R Z3120 u123 123) u128 128),(R Z4157 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z1081 18),Z2047,(R Z3200 u190 190)⟩,⟨(R Z352 u79 79),(R (R Z1366 u31 31) u155 155),(R u107 Z2259 107),Z3691⟩,⟨Z599,(R (R (R Z1552 u86 86) u90 90) u126 126),Z2681,Z3955⟩,⟨(R u48 Z793 48),Z1875,(R Z2938 u185 185),Z4075⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z1179 u95 95) u119 119),(R u107 Z2106 107),(R u63 Z3271 63)⟩,⟨(R u1 Z408 1),Z1407,(R u48 Z2341 48),Z3823⟩,⟨(R u15 Z630 15),(R u34 (R u1 Z1666 1) 34),Z2733,Z4013⟩,⟨(R u18 Z886 18),(R u34 Z1922 34),Z2966,Z4100⟩⟩,⟨⟨(R u65 Z233 65),Z1218,(R u98 Z2158 98),Z3428⟩,⟨(R u65 Z452 65),Z1466,Z2512,Z3910⟩,⟨Z700,Z1746,Z2776,Z4034⟩,⟨Z962,Z1968,Z3075,(R Z4131 u109 109)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1285 u81 81) u90 90),(R u107 Z2218 107),Z3559⟩,⟨Z546,(R Z1499 u95 95),Z2623,Z3932⟩,⟨(R u15 Z735 15),(R u34 Z1802 34),Z2862,Z4053⟩,⟨Z1032,(R u48 Z2013 48),(R u63 Z3125 63),(R Z4161 u126 126)⟩⟩⟩,⟨⟨⟨(R Z113 u131 131),Z1135,(R Z2059 u112 112),(R u63 Z3237 63)⟩,⟨Z392,Z1381,Z2283,Z3706⟩,⟨Z606,(R (R Z1629 u31 31) u160 160),(R u84 Z2691 84),Z3959⟩,⟨Z814,Z1888,Z2947,Z4079⟩⟩,⟨⟨(R u84 Z186 84),Z1184,(R u34 Z2122 34),Z3317⟩,⟨(R u1 Z421 1),Z1426,(R (R (R Z2376 u109 109) u112 112) u126 126),Z3868⟩,⟨(R u15 Z634 15),(R u98 (R u65 Z1692 65) 98),Z2745,Z4019⟩,⟨Z935,(R u98 Z1938 98),Z2989,Z4106⟩⟩,⟨⟨Z244,Z1228,Z2166,Z3491⟩,⟨Z498,(R (R Z1471 u31 31) u157 157),(R (R Z2538 u81 81) u114 114),Z3915⟩,⟨Z709,(R u107 Z1777 107),(R (R (R Z2805 u86 86) u114 114) u126 126),Z4038⟩,⟨(R u84 (R u82 Z998 82) 84),(R (R Z1984 u47 47) u167 167),(R Z3093 u188 188),Z4145⟩⟩,⟨⟨(R u15 Z320 15),(R u18 Z1303 18),(R (R u107 Z2222 107) u123 123),Z3604⟩,⟨(R u107 Z558 107),Z1503,(R Z2643 u119 119),Z3937⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R u98 Z1826 98),Z2898,Z4060⟩,⟨Z1046,(R u48 Z2020 48),(R u63 Z3135 63),Z4165⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
