import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2577046 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 119859250413626) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 10846892702916925472774) (lf 6510288969) (lf 3244315)) (node (node (lf 25840603766799) (lf 136355146301546) (lf 25840603766799) (lf 25840603766799)) (lf 92487031319405306755432466) (lf 8265136760400524181660) (lf 3424599)) (node (lf 1237015) (lf 1646787) (lf 129207784521898) (lf 3473791)) (node (lf 1286173) (lf 183623811153934) (lf 66528306077785) (lf 13087522846))) (node (node (node (lf 2617368583) (lf 1876163) (lf 2617368583) (lf 2617368583)) (lf 102816082665643) (lf 1117015867454554312) (lf 3260709)) (node (lf 96217938911367) (lf 16443154581) (lf 15101296856) (lf 3490145)) (node (lf 83573018345606) (lf 1646665) (lf 8855504637150434525356) (lf 15436218384)) (node (lf 120956816359564) (lf 132506252353737) (lf 14020102025498287898684) (lf 12483584058))) (node (node (node (lf 110510650499207) (lf 15436824666) (lf 110510650499207) (lf 110510650499207)) (lf 1417387) (lf 1810525) (lf 3359031)) (node (lf 1204243) (lf 11584834533905444192282) (lf 1876195) (lf 3457393)) (node (lf 50029859676187) (lf 15638012041) (lf 1666395641519685682) (lf 10201374744)) (node (lf 87421510402190) (lf 1089990970819895490) (lf 3162371) (lf 16644333688))) (node (node (node (lf 13624500363) (lf 15705350250) (lf 13624500363) (lf 13624500363)) (lf 1433745) (lf 123709890978005) (lf 3293509)) (node (lf 12013723795) (lf 4228341815) (lf 1117024664621449416) (lf 3424633)) (node (lf 120407194837147) (lf 100344827939109294114947084) (lf 68727597867093) (lf 119857237147676)) (node (lf 417827) (lf 16443449557) (lf 3227913) (lf 138550143057966)))) (node (node (node (node (lf 1597575) (lf 15436562490) (lf 1597575) (lf 1597575)) (lf 126455045701766) (lf 8120901657) (lf 3359007)) (node (node (lf 2080497675) (lf 138554572243056) (lf 2080497675) (lf 2080497675)) (lf 837768498751226002) (lf 9298167940976408625308) (lf 3359067)) (node (lf 3691192343) (lf 1745097) (lf 62129722712109) (lf 85771570872336)) (node (lf 51131384602653) (lf 6510223437) (lf 1693423836756508760) (lf 15369224222))) (node (node (node (lf 10134560903) (lf 15705071722) (lf 10134560903) (lf 10134560903)) (lf 102816082649227) (lf 50033349713947) (lf 3211559)) (node (lf 783713206245908614) (lf 1396149973036613654) (lf 1859683) (lf 3309923)) (node (lf 48929945346057) (lf 7047094345) (lf 13577380161132188991568) (lf 136349106503696)) (node (lf 18144022421519) (lf 1080987069898653840) (lf 16980541660) (lf 14631067738))) (node (node (node (lf 1006739467) (lf 136354072559706) (lf 1006739467) (lf 1006739467)) (lf 1433647) (lf 53332555816989) (lf 3506487)) (node (lf 5570207763) (lf 12550815898) (lf 15638257891) (lf 3359091)) (node (lf 50031738724379) (lf 6107521035) (lf 134706483716307) (lf 131951596797976)) (node (lf 18144022437905) (lf 5973385299) (lf 3260675) (lf 102266258800686))) (node (node (node (lf 24740957921293) (lf 16242221170) (lf 24740957921293) (lf 24740957921293)) (lf 1974445) (lf 139103053766869) (lf 3359055)) (node (lf 14161436819) (lf 4228309023) (lf 1630362445917470794) (lf 3187075)) (node (lf 120407060603019) (lf 14832771277) (lf 139104664576213) (lf 15436316700)) (node (lf 1466531) (lf 5973368903) (lf 3522833) (lf 14630469686)))) (node (node (node (node (lf 1335443) (lf 136351925076026) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 66526963769369) (lf 3490079)) (node (lf 3154239495) (lf 4094074931) (lf 12987084341976316444752) (lf 3490139)) (node (lf 30238650327047) (lf 1876181) (lf 110016382146554406048989228) (lf 9664118800)) (node (lf 85837127663781805736280076) (lf 7583965257) (lf 136905641238745) (lf 133051511095326))) (node (node (node (lf 13355901063) (lf 16241942642) (lf 13355901063) (lf 13355901063)) (lf 6862972516324592599178) (lf 1558295504352788506) (lf 3440943)) (node (lf 10035389081661512728588) (lf 2039961) (lf 8634112179769926238370) (lf 3359083)) (node (lf 10330573015638421454856) (lf 99135754527527676485877768) (lf 16175177937) (lf 10939990040)) (node (lf 10551816850933027094542) (lf 7718215763) (lf 1056831) (lf 1884195))) (node (node (node (lf 5033385995) (lf 128657893703776) (lf 5033385995) (lf 5033385995)) (lf 1360121175480811534) (lf 51133398229021) (lf 3506491)) (node (lf 3422773267) (lf 33539064504349) (lf 1908841) (lf 3506547)) (node (lf 50029859659787) (lf 981896882577490058) (lf 16309313715) (lf 86871887822876)) (node (lf 53328528777241) (lf 6241853525) (lf 3350935) (lf 123156980039726))) (node (node (node (lf 95118293082253) (lf 16913309820) (lf 95118293082253) (lf 95118293082253)) (lf 32439284441139) (lf 139103322218709) (lf 3490127)) (node (lf 46731190542357) (lf 614467) (lf 130307900334283) (lf 3416479)) (node (lf 102815008776331) (lf 14832738445) (lf 9298276040563618513108) (lf 136349911810076)) (node (lf 1482915) (lf 188022394601542) (lf 3277077) (lf 1884214)))) (node (node (node (node (lf 1006706695) (lf 15033172035) (lf 1006706695) (lf 1006706695)) (lf 32438747488267) (lf 136904298930377) (lf 3293473)) (node (lf 87420906365063) (lf 12148170901) (lf 106390194929469984315408416) (lf 3318163)) (node (lf 87421443301523) (lf 4899528711) (lf 139104127639757) (lf 119856431841296)) (node (lf 86321998758028) (lf 7583965201) (lf 68727329235005) (lf 11678277678))) (node (node (node (lf 40133852274697) (lf 16913031292) (lf 40133852274697) (lf 40133852274697)) (lf 1417261) (lf 990912328639266970) (lf 3162419)) (node (lf 114908697059465) (lf 33539064422427) (lf 827491) (lf 3309933)) (node (lf 14563877013) (lf 15638077641) (lf 64329148555347) (lf 10201096216)) (node (lf 87421510402190) (lf 7718199315) (lf 8658067553) (lf 16107044899))) (node (node (node (lf 11476787339) (lf 138553498501216) (lf 11476787339) (lf 11476787339)) (lf 11745452175) (lf 53332555702301) (lf 3547567)) (node (lf 10403094675) (lf 68723570860061) (lf 13282160193960214593576) (lf 3309941)) (node (lf 85232590957988797898440714) (lf 6241787981) (lf 68727597867123) (lf 10469425180)) (node (lf 10625756950164884652056) (lf 14564368595) (lf 3547567) (lf 128654538260526))) (node (node (node (lf 25839664226315) (lf 16644882552) (lf 25839664226315) (lf 25839664226315)) (lf 63225878470707) (lf 139103322218653) (lf 3277139)) (node (lf 99516339658901) (lf 1663171) (lf 129758144512170) (lf 3359103)) (node (lf 120409073868939) (lf 5436399631) (lf 2040051) (lf 95668115193886)) (node (lf 125356406571170) (lf 1777753) (lf 3408153) (lf 16643981366))))) (node (node (node (node (node (lf 1138823) (lf 123157785346106) (lf 1138823) (lf 1138823)) (lf 10846928731713944436742) (lf 8120967257) (lf 3391773)) (node (node (lf 2080514063) (lf 138554169589866) (lf 2080514063) (lf 2080514063)) (lf 102816485367955) (lf 9298167940976811344028) (lf 3473751)) (node (lf 1677910035) (lf 1679555) (lf 1941613) (lf 3506559)) (node (lf 33537319477275) (lf 183623811121166) (lf 13872528070710125199448) (lf 119857371365406))) (node (node (node (lf 4764852231) (lf 1884227) (lf 4764852231) (lf 4764852231)) (lf 129204361732267) (lf 1117012018828214424) (lf 3309861)) (node (lf 711647915559436422) (lf 30239992635415) (lf 15101296848) (lf 3514795)) (node (lf 86871620378758) (lf 5973286983) (lf 9298226494919463764140) (lf 128652524994576)) (node (lf 1302559) (lf 123709085524113) (lf 139104664527069) (lf 1597475))) (node (node (node (lf 110511187370119) (lf 128657491050586) (lf 110511187370119) (lf 110511187370119)) (lf 15906218155) (lf 53332555817045) (lf 3408183)) (node (lf 1543675923) (lf 102816351084699) (lf 1908965) (lf 3482023)) (node (lf 50029725442067) (lf 1663051) (lf 1666395090623021106) (lf 15369175064)) (node (lf 18144022470681) (lf 981901281160872082) (lf 3187075) (lf 16912449571))) (node (node (node (lf 7453250302387237781643) (lf 16107044965) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1974447) (lf 123709890977997) (lf 3342661)) (node (lf 14161207443) (lf 4228341807) (lf 1925227) (lf 3449251)) (node (lf 102814874558611) (lf 14027432139) (lf 68727597867061) (lf 123155772080156)) (node (lf 811043) (lf 14564368533) (lf 3244301) (lf 12482723894)))) (node (node (node (node (lf 1204363) (lf 128655343566906) (lf 1204363) (lf 1204363)) (lf 7046766631) (lf 66526963769429) (lf 3408159)) (node (node (lf 3154239499) (lf 136355683172466) (lf 3154239499) (lf 3154239499)) (lf 1089973376486105250) (lf 1843297) (lf 3391835)) (node (lf 30238650327059) (lf 1876169) (lf 68727060930637) (lf 86871082516496)) (node (lf 85835946946058649289785356) (lf 7583965261) (lf 2040053) (lf 15436333086))) (node (node (node (lf 10134610055) (lf 16107044931) (lf 10134610055) (lf 10134610055)) (lf 129205167055019) (lf 1558296054712647754) (lf 3522857)) (node (lf 1187857) (lf 11437260579116744491030) (lf 13060772240729089523746) (lf 3342691)) (node (lf 84628054144109948558278664) (lf 5436416009) (lf 1657395039200706640) (lf 138548129792016)) (node (lf 17044242358287) (lf 1080987069898621072) (lf 16980476124) (lf 15033172003))) (node (node (node (lf 1812062219) (lf 138553095848026) (lf 1812062219) (lf 1812062219)) (lf 25841409253391) (lf 68725718605909) (lf 3522871)) (node (lf 1812127763) (lf 12550750362) (lf 15638257863) (lf 3391859)) (node (lf 32437673615379) (lf 58829979607051) (lf 134706483716275) (lf 133051108442136)) (node (lf 53328528793625) (lf 6241820755) (lf 3285391) (lf 11677491246))) (node (node (node (lf 42333143965709) (lf 16643981413) (lf 42333143965709) (lf 42333143965709)) (lf 1974417) (lf 121510733455517) (lf 3408207)) (node (lf 7748434236364146507923) (lf 4228243487) (lf 1630362445917470762) (lf 3219847)) (node (lf 120409073885339) (lf 15906513101) (lf 139104664576181) (lf 128653330300956)) (node (lf 1859747) (lf 5973368855) (lf 3178773) (lf 15033172022)))) (node (node (node (node (lf 1597587) (lf 138550948364346) (lf 1597587) (lf 1597587)) (lf 32438747504683) (lf 136904298930389) (lf 3522847)) (node (lf 3154370575) (lf 7852171315) (lf 12987084341976316444704) (lf 3539291)) (node (lf 3691241495) (lf 1026937276964864194) (lf 139104396091627) (lf 102264245534736)) (node (lf 121506572230805) (lf 5436416017) (lf 16712114393) (lf 136350046027806))) (node (node (node (lf 7305658333200028598407) (lf 16643981379) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8633859947400709554314) (lf 121510733439131) (lf 3457327)) (node (lf 10035389081661512728584) (lf 16644472984) (lf 8929260084949279064226) (lf 3391851)) (node (lf 10268893333) (lf 14027399367) (lf 16175145169) (lf 95667712540696)) (node (lf 10551816850382935736334) (lf 5704933395) (lf 25636634686) (lf 1884323))) (node (node (node (lf 9597722763) (lf 131956428636256) (lf 9597722763) (lf 9597722763)) (lf 1360121175480778766) (lf 68725718605853) (lf 3522875)) (node (lf 5570256915) (lf 68723570860085) (lf 66528037642313) (lf 3539315)) (node (lf 50031738740763) (lf 1053954476615417994) (lf 16309182643) (lf 10469269532)) (node (lf 53328528777233) (lf 7852499029) (lf 3449251) (lf 11677769774))) (node (node (node (lf 918828891648401546) (lf 15705358442) (lf 918828891648401546) (lf 918828891648401546)) (lf 63225610018867) (lf 123709890928797) (lf 3539279)) (node (lf 10182981059645553156114) (lf 680003) (lf 130307900334251) (lf 3441021)) (node (lf 120407194820747) (lf 15906480269) (lf 9298276040563618513076) (lf 138548935098396)) (node (lf 1482925) (lf 188022394601494) (lf 3293461) (lf 15704342582)))) (node (node (node (node (lf 1543577607) (lf 15033983072) (lf 1543577607) (lf 1543577607)) (lf 58827831894059) (lf 123709622395033) (lf 3178789)) (node (lf 96216999387271) (lf 16443154611) (lf 123709890961617) (lf 3375457)) (node (lf 87421443301511) (lf 581639) (lf 139104127639725) (lf 123154966773776)) (node (lf 990878240020267148) (lf 62128917192721) (lf 14020102025498824900700) (lf 442403))) (node (node (node (lf 40134926016521) (lf 123159932829786) (lf 40134926016521) (lf 40134926016521)) (lf 4094009387) (lf 120960977617050) (lf 3277107)) (node (lf 14026940559) (lf 11584834534455804051498) (lf 860261) (lf 3285391)) (node (lf 972861642219094152) (lf 14027399305) (lf 64329148424243) (lf 13087473688)) (node (lf 10671571094) (lf 102158438020455122562727954) (lf 8658034801) (lf 16107462768))) (node (node (node (lf 13624270987) (lf 1884261) (lf 13624270987) (lf 13624270987)) (lf 96218677297294) (lf 68725987057693) (lf 3178821)) (node (lf 12013707411) (lf 68723570810909) (lf 136905372803303) (lf 3252619)) (node (lf 87421711769747) (lf 7315529805) (lf 66528306159701) (lf 102265050841116)) (node (lf 10625756950164884652048) (lf 14832804051) (lf 3383707) (lf 131953073193006))) (node (node (node (lf 1140973579) (lf 16913318012) (lf 1140973579) (lf 1140973579)) (lf 63225610002451) (lf 139103053717661) (lf 3342675)) (node (lf 117108525703317) (lf 1728707) (lf 1062978719843958954) (lf 3383707)) (node (lf 6862900449933387776138) (lf 5033746447) (lf 2040039) (lf 10603642910)) (node (lf 1368103) (lf 6510288981) (lf 3473689) (lf 16912449590))))) (node (node (node (node (node (lf 1204359) (lf 12483076154) (lf 1204359) (lf 1204359)) (lf 127005338427527) (lf 6510288921) (lf 3490077)) (node (node (lf 3154255887) (lf 133057014022256) (lf 3154255887) (lf 3154255887)) (lf 133603213615283) (lf 9298167940976811278492) (lf 3490135)) (node (lf 30238650343447) (lf 1745091) (lf 68727060930667) (lf 3539327)) (node (lf 51129505521691) (lf 183623408467982) (lf 1693423836756607080) (lf 123155906297886))) (node (node (node (lf 4764917767) (lf 1884355) (lf 4764917767) (lf 4764917767)) (lf 102815948431499) (lf 1794139) (lf 3326245)) (node (lf 783705509597364358) (lf 1396149973036711974) (lf 15101264080) (lf 3539297)) (node (lf 86871553228934) (lf 7047028807) (lf 9298240007367613317292) (lf 131951059927056)) (node (lf 18144022454295) (lf 132506252353681) (lf 139104597410012) (lf 1597603))) (node (node (node (lf 109960827576454) (lf 131956025983066) (lf 109960827576454) (lf 109960827576454)) (lf 1417357) (lf 53332555817037) (lf 3424567)) (node (lf 1812111379) (lf 102816283967642) (lf 1941733) (lf 3506545)) (node (lf 32437539397643) (lf 6107537483) (lf 16443662563) (lf 15436283928)) (node (lf 18144022470673) (lf 1089987672217763986) (lf 3195139) (lf 16912769148))) (node (node (node (lf 15944059559947) (lf 16108003440) (lf 15944059559947) (lf 15944059559947)) (lf 16174669969) (lf 139103322218715) (lf 3424585)) (node (lf 12013756563) (lf 4228341791) (lf 59930565173323) (lf 3506553)) (node (lf 120407060603027) (lf 14832738507) (lf 112434676543674628493180980) (lf 10469810204)) (node (lf 1368227) (lf 16443482325) (lf 3457297) (lf 548918)))) (node (node (node (node (lf 1335435) (lf 131953878499386) (lf 1335435) (lf 1335435)) (lf 7046766601) (lf 66526426865689) (lf 3440927)) (node (node (lf 25840603750407) (lf 138554706460786) (lf 25840603750407) (lf 25840603750407)) (lf 1089970077883973778) (lf 53332555800609) (lf 3440987)) (node (lf 2080563219) (lf 1745101) (lf 68727060930605) (lf 10939924496)) (node (lf 85837127537679366701088780) (lf 5436448785) (lf 16712016089) (lf 128653464518686))) (node (node (node (lf 11208351879) (lf 16107724912) (lf 11208351879) (lf 11208351879)) (lf 129204361715851) (lf 1558296054712647706) (lf 3359023)) (node (lf 9346855575561) (lf 1482905) (lf 13060808269526108487714) (lf 3178857)) (node (lf 10330573015638421454868) (lf 7047159881) (lf 1657395039200673872) (lf 85772107743256)) (node (lf 10551816850933027127318) (lf 1728595) (lf 139104597410012) (lf 15033720928))) (node (node (node (lf 5033287691) (lf 15369764960) (lf 5033287691) (lf 5033287691)) (lf 1360121175480811558) (lf 51133398294557) (lf 3359035)) (node (lf 3422740499) (lf 102816283967642) (lf 15504007335) (lf 3424627)) (node (lf 50029859659795) (lf 129207314784459) (lf 134706483585203) (lf 136349643374616)) (node (lf 53328528793617) (lf 7852433491) (lf 3293443) (lf 13087653934))) (node (node (node (lf 9887797121271134789642) (lf 16644874360) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 131953073684624) (lf 139103053766861) (lf 3440975)) (node (lf 15944596496403) (lf 1597507) (lf 1630362445917274154) (lf 3375485)) (node (lf 102815008776339) (lf 14027432077) (lf 139104933028021) (lf 131951865233436)) (node (lf 10773348927599370633250) (lf 5973270551) (lf 3195157) (lf 827446)))) (node (node (node (node (lf 873787397950750854) (lf 14630469699) (lf 873787397950750854) (lf 873787397950750854)) (lf 25841543503883) (lf 123709622493337) (lf 3178785)) (node (lf 87420906365067) (lf 11363716799950764785684) (lf 12987084341976316379168) (lf 3244381)) (node (lf 3691175943) (lf 1630279) (lf 132507057873101) (lf 9664225296)) (node (lf 121506572230797) (lf 7584096337) (lf 2072701) (lf 138549069316126))) (node (node (node (lf 13745036271623) (lf 16644595832) (lf 13745036271623) (lf 13745036271623)) (lf 8633913990596238000266) (lf 121510733373595) (lf 3506479)) (node (lf 10035389081661512712200) (lf 1531963) (lf 8929278099347788546210) (lf 3457387)) (node (lf 119307280507029) (lf 14564270279) (lf 132506990739664) (lf 10200989720)) (node (lf 87421577519247) (lf 7718264915) (lf 8658067577) (lf 15704342563))) (node (node (node (lf 10403029131) (lf 133055940280416) (lf 10403029131) (lf 10403029131)) (lf 11142112669538808283150) (lf 68725987057749) (lf 3309885)) (node (lf 5570453523) (lf 33539064438813) (lf 66528037642281) (lf 3178869)) (node (lf 50031738707987) (lf 1679437) (lf 1099011914909499570) (lf 10940022812)) (node (lf 53328528744465) (lf 6241820693) (lf 3482023) (lf 15369355310))) (node (node (node (lf 918828892453707914) (lf 16108011632) (lf 918828892453707914) (lf 918828892453707914)) (lf 63225878454323) (lf 139103322218701) (lf 3162451)) (node (lf 86321931657363) (lf 811075) (lf 129207851638955) (lf 3473789)) (node (lf 120409073901723) (lf 5436432455) (lf 9150688575524852891828) (lf 10603487262)) (node (lf 1876141) (lf 188022394503190) (lf 3277079) (lf 16107044918)))) (node (node (node (node (lf 2617319431) (lf 1876035) (lf 2617319431) (lf 2617319431)) (lf 58827026554891) (lf 136904298930329) (lf 3195173)) (node (lf 96217938927759) (lf 1482901) (lf 123709823844560) (lf 3440993)) (node (lf 711652314142883974) (lf 127007083520135) (lf 139104396091597) (lf 9664503824)) (node (lf 120956816408724) (lf 132506252353741) (lf 14020102025498824900668) (lf 1335350))) (node (node (node (lf 9740205152083120300038) (lf 14630559834) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7315234859) (lf 120960977551514) (lf 3309875)) (node (lf 14026940557) (lf 11584834534455804051482) (lf 893029) (lf 3375473)) (node (lf 1269787) (lf 15638143177) (lf 1666395641519816786) (lf 119856968712216)) (node (lf 10671571086) (lf 133605361361107) (lf 8658034785) (lf 16241279011))) (node (node (node (lf 11476885643) (lf 1884389) (lf 11476885643) (lf 11476885643)) (lf 1433773) (lf 68725718491165) (lf 3227973)) (node (lf 14161191059) (lf 68723570745373) (lf 132506789404873) (lf 3375481)) (node (lf 87421711769739) (lf 5436448781) (lf 66528306159669) (lf 10469531676)) (node (lf 319523) (lf 16443416787) (lf 3178761) (lf 133052584837166))) (node (node (node (lf 25839664226311) (lf 131957099724906) (lf 25839664226311) (lf 25839664226311)) (lf 92484965266054652776169490) (lf 139103053652125) (lf 3359063)) (node (lf 954862087250813074) (lf 1859779) (lf 129758144315562) (lf 3408255)) (node (lf 8043492070650799079562) (lf 183623811153990) (lf 1990887) (lf 102265185058846)) (node (lf 30239724216359) (lf 8120901717) (lf 3490073) (lf 12482797626))))) (node (node (node (node (node (lf 1335431) (lf 15369453626) (lf 1335431) (lf 1335431)) (lf 95668720124038) (lf 8120901705) (lf 3522845)) (node (node (lf 25840603750411) (lf 136355548954736) (lf 25840603750411) (lf 25840603750411)) (lf 133603213598867) (lf 9298154428528259072156) (lf 3539287)) (node (lf 2080579607) (lf 1679561) (lf 62129722712141) (lf 83572547584016)) (node (lf 51129237069837) (lf 1712209) (lf 1693423836756607064) (lf 10604027934))) (node (node (node (lf 9597689991) (lf 15704342595) (lf 9597689991) (lf 9597689991)) (lf 129205167038635) (lf 51133398212635) (lf 3162407)) (node (lf 783713206245908618) (lf 1396149973036711958) (lf 123709823844560) (lf 3162467)) (node (lf 1253401) (lf 5973352521) (lf 1974385) (lf 133050571571216)) (node (lf 18144022454287) (lf 1080978823225868432) (lf 16980541676) (lf 14630469667))) (node (node (node (lf 1138699) (lf 133055537627226) (lf 1138699) (lf 1138699)) (lf 1941677) (lf 68725987057755) (lf 3473719)) (node (lf 3422724115) (lf 12550815914) (lf 2007269) (lf 3539313)) (node (lf 50029725442059) (lf 7181393995) (lf 16443662515) (lf 128653061865496)) (node (lf 53328528793629) (lf 1744981) (lf 3227907) (lf 11677384750))) (node (node (node (lf 24740957888523) (lf 16241279077) (lf 24740957888523) (lf 24740957888523)) (lf 1417361) (lf 123709890977949) (lf 3375437)) (node (lf 14161240211) (lf 4228309039) (lf 59930564976683) (lf 3539321)) (node (lf 102814874558603) (lf 15906480331) (lf 139104933028083) (lf 15369207836)) (node (lf 1400995) (lf 14832803989) (lf 3490065) (lf 1597494)))) (node (node (node (node (lf 1597579) (lf 133053390143546) (lf 1597579) (lf 1597579)) (lf 1333122667058085896) (lf 66526963769417) (lf 3473695)) (node (node (lf 2080497671) (lf 138555109113976) (lf 2080497671) (lf 2080497671)) (lf 1482805) (lf 53332555735073) (lf 3473755)) (node (lf 3691175955) (lf 1876173) (lf 62129722466349) (lf 95667175669776)) (node (lf 85837127663781805736280084) (lf 6510223433) (lf 2040025) (lf 131951999451166))) (node (node (node (lf 11208417415) (lf 16241279043) (lf 11208417415) (lf 11208417415)) (lf 129205167022219) (lf 1558296054712582170) (lf 3408175)) (node (lf 44532435656719) (lf 2039989) (lf 133606435250403) (lf 3211625)) (node (lf 10330573011789929414664) (lf 7047028745) (lf 16175177961) (lf 86871619387416)) (node (lf 10551816850933027127310) (lf 6107603027) (lf 139104597410012) (lf 1876003))) (node (node (node (lf 2885902347) (lf 15436873824) (lf 2885902347) (lf 2885902347)) (lf 1360112928808026126) (lf 68725718605901) (lf 3391803)) (node (lf 5570224147) (lf 102816283967642) (lf 1044962122311188646) (lf 3473779)) (node (lf 32437673615371) (lf 129207314768011) (lf 16309313747) (lf 138548666662936)) (node (lf 18143888220177) (lf 5704933397) (lf 3326211) (lf 119858445107246))) (node (node (node (lf 86321394720907) (lf 16912449637) (lf 86321394720907) (lf 86321394720907)) (lf 1466419) (lf 139103053766813) (lf 3457359)) (node (lf 29139004497941) (lf 581699) (lf 1630361895557480490) (lf 3391869)) (node (lf 120407194820755) (lf 15906611405) (lf 139104664330421) (lf 133051376877596)) (node (lf 1417379) (lf 5570617367) (lf 3227925) (lf 1876022)))) (node (node (node (node (lf 1105927) (lf 14631329882) (lf 1105927) (lf 1105927)) (lf 58827026571307) (lf 136903762026649) (lf 3244321)) (node (lf 96216999387275) (lf 1482931) (lf 12987084341976047943712) (lf 3342685)) (node (lf 84022336846697872777953286) (lf 598087) (lf 132507057873069) (lf 13087408144)) (node (lf 121506572181645) (lf 6510223377) (lf 70926889558077) (lf 11677319203))) (node (node (node (lf 22541666230281) (lf 16912449603) (lf 22541666230281) (lf 22541666230281)) (lf 8633913991695749628042) (lf 120960977617098) (lf 3522863)) (node (lf 9731956877) (lf 33539064487963) (lf 1876069) (lf 3244397)) (node (lf 14563877015) (lf 14564335817) (lf 1990771) (lf 102264782405656)) (node (lf 87421510402190) (lf 6107586579) (lf 8658067569) (lf 15704809578))) (node (node (node (lf 10403045515) (lf 136354475212896) (lf 10403045515) (lf 10403045515)) (lf 11745452199) (lf 68725987057741) (lf 3350935)) (node (lf 10134659219) (lf 68723570860077) (lf 66527500509225) (lf 3277173)) (node (lf 50031738707979) (lf 6241755211) (lf 2007157) (lf 95667980976156)) (node (lf 10625473221738958618640) (lf 7852433429) (lf 3514795) (lf 15436464174))) (node (node (node (lf 1171471) (lf 16242229362) (lf 1171471) (lf 1171471)) (lf 32439284424723) (lf 123709890863261) (lf 3195219)) (node (lf 99516339626131) (lf 1630403) (lf 129758144512202) (lf 3506557)) (node (lf 120409073868947) (lf 5436432399) (lf 9298276040562678857908) (lf 10940039198)) (node (lf 1876149) (lf 188021991850006) (lf 3375385) (lf 16241279030)))) (node (node (node (node (lf 1543626759) (lf 1597541) (lf 1543626759) (lf 1543626759)) (lf 58827831861259) (lf 136903761928345) (lf 3227941)) (node (lf 96217938911371) (lf 2007221) (lf 123709823844560) (lf 3473761)) (node (lf 86871620378770) (lf 109964519030918) (lf 139104396091565) (lf 15369109520)) (node (lf 120956816408716) (lf 123709085556881) (lf 14020102025498824769596) (lf 12482723875))) (node (node (node (lf 9740205152083657170950) (lf 15369715802) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 7315365933) (lf 120410617757850) (lf 3391797)) (node (lf 936828446616682632) (lf 11584834534455803985946) (lf 958565) (lf 3441009)) (node (lf 32437673631771) (lf 14564270217) (lf 1666395641519816754) (lf 123155503644696)) (node (lf 10671538318) (lf 133605361344659) (lf 8657969249) (lf 16241680498))) (node (node (node (lf 13624369291) (lf 15704342629) (lf 13624369291) (lf 13624369291)) (lf 16174669997) (lf 105181121517887267174711324) (lf 3260741)) (node (lf 10403111059) (lf 11658900734476825231388) (lf 1117020816129425608) (lf 3408249)) (node (lf 102815008792731) (lf 7315496973) (lf 68727329415253) (lf 13087506460)) (node (lf 352291) (lf 14832836821) (lf 3211529) (lf 136351119769646))) (node (node (node (lf 1140973575) (lf 133056611369066) (lf 1140973575) (lf 1140973575)) (lf 92487031301390908245950482) (lf 9298167940976811344076) (lf 3408215)) (node (lf 954862087519248530) (lf 11953940565911115726914) (lf 1062978719843958954) (lf 3441023)) (node (lf 8043618171440365453450) (lf 1504246260973486094) (lf 16644980966) (lf 10603749406)) (node (lf 30239724199943) (lf 5973385241) (lf 3522841) (lf 13087752250))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc4a448c39506f9 0x1bec3044893866e 0x225637186308c13 0x1b8244bc13d0591) (w 0x1bec31648998dc6 0x1b84371869c8c5b 0x202244ec4971137 0x1a6a44fc84102a6)) (q (w 0x1be42d948a18c12 0x1bec34d45db8bb6 0x229637d86f89147 0x125c453c5b30d36) (w 0x193637d864c9153 0x16cc452c8a50db9 0x22b61b188929157 0x1be4457c6fb0d79))) (q (q (w 0x184e2ec86129163 0x96a2f3c6a30bcd 0x18b435e48b38456 0x2114224876c8c5b) (w 0x22de38185b2916b 0x1c1245cc6110bae 0x183a45dc5b30bb2 0x1df245ec6330d86)) (q (w 0x13da45fc7790456 0x125a460c2f905fa 0x6ba461c39b03aa 0x86c12848c582a6) (w 0x23263bc877d118f 0x232e0f482870029 0x15da31cc6e90c71 0x22f40d74577853e)))) (q (q (q (w 0x72c08281b0919b 0xa5c14448cf85d2 0x234e12185a691a3 0x17ba46ac5130a69) (w 0xf6445645ef8db6 0x10f421d84a10946 0x236628984f691af 0x129246dc2ad03f1)) (q (w 0x27c00a48dd8836 0x1f1c3f3879d11bf 0x20e446f87e091c3 0x1a8c35048df8f8a) (w 0x2396361866e91c7 0x19c2473c3a10949 0x23a631a86718d46 0x1df2475c5d30c89))) (q (q (w 0x1bec34448ed85c2 0x682477c69b0d13 0x175c32848f188f2 0x23d6378864e91e7) (w 0x52479c8f30d21 0x1bb23d4c8170f52 0x20e400a48f78d12 0x206c00a48f98f8a)) (q (w 0x1e8400a47ad8f5a 0x174433148fb8ffe 0x16ca47ec62505fe 0x22ec32546ff8dfe) (w 0x11d423883129177 0x240612385aa91ff 0x5ea481c5d50c65 0x10da0bdc00f0026))))) (q (q (q (q (w 0x1902482c2f905f6 0x175c32446418df6 0x242630882a9120f 0x242e26284c70b49) (w 0x1834340c6e30d01 0x1bec33e490d87ea 0x1832487c6dd0cfb 0x1e7400a491191d6)) (q (w 0x1b0c380479d8fce 0x18ce12985b30c66 0x19b231bc5d90c6d 0x11b418949138d02) (w 0x245e20187f8922b 0x19f434d49198fd6 0x247637886ee9237 0x1f222ebc5d70c21))) (q (q (w 0x1f8c46d82e704ba 0x18ea308c7a1100e 0x172e31082810b96 0xb1a3d0c65b05fd) (w 0x169a48fc1e703d2 0x236c490c4c5098e 0x1f140fc48db923e 0xab446d87c590e2)) (q (w 0x7b42e88624923f 0x189604f81bc8ba3 0x5b4491c1190375 0x249e0ba81c0924b) (w 0x5d40b8816d0f51 0x24ae04f81c09253 0x13e2496c22b09f9 0x1bec334492f895e)))) (q (q (q (w 0x24ce1d088fe9263 0x19fc49ac6f10d15 0x1e5249cc42d126f 0x1bac2f6493b8b6a) (w 0x1fec49987f48bdb 0x183a499c7e70fde 0x16d442b460f91ca 0x16f43c9493d8b72)) (q (w 0x16fc42b493f8f0a 0x16f43fc49418b76 0x225432249438fd6 0x1de417287c88c8b) (w 0xbac171877c912b 0x1f3400a4895912a 0x64c07f49458f32 0x20ea4a3c0d907ce))) (q (q (w 0x21e24a4c7630282 0x1da24a5c84f0b7a 0x2536404878b027e 0x6c2381c6a30e05) (w 0x16f4443494f9172 0x1b024a0c94110a6 0x100c3ef45d58baa 0x2164229883a8d83)) (q (w 0xdac29249518ec6 0x162c1594953898a 0x1bec3584955853e 0xb6410d82be92af) (w 0x256e0f982b292b3 0x1ac2366c6e30d99 0x1bec36446b1915e 0x1bee02c81bc8d93)))))) (q (q (q (q (q (w 0x12624aec6f10c85 0x1b742c444999136 0x14ac35884ec92bf 0x167c2e986f28d63) (w 0x131429145d38dc2 0x1bce14b82c88dc3 0x1702322c64504a9 0x430d89618dd2)) (q (w 0x85c10e896383da 0x8762ad8586842f 0x1e4a4b2c4110b0d 0x1bc436549678ab2) (w 0x259e4b387948d97 0x17062e185c10001 0x15022e1c1610379 0x5bc3d649698ab2))) (q (q (w 0x8d6120823492d7 0x96a4b6c6f10c5d 0x79c12d4235846a 0x8d611a896f83ca) (w 0x25c6408821b0fbd 0x25922ecc5d90ca5 0x12ca24cc4110932 0x1bb2329c1eb0982)) (q (w 0x17c28049738c9a 0x16c280497580ba 0x144c27c497780b2 0x19a6457866892f3) (w 0x16a2457c2791005 0x144c2d2497b8aae 0x25fe13c854292fb 0x12ca37dc05d0df5)))) (q (q (q (w 0x2452259c57b0af2 0x38c0dd491588d2 0x260e1f085749303 0x25ea4c2c29b0b51) (w 0x1b0c35a49878882 0x96c01782088d6b 0x8d402e825a9313 0x263610d84ec9317)) (q (w 0x14824c7c6f10d65 0x140c2d549918a62 0x26562ec82ba9327 0x9424cbc4dd0a69) (w 0x25b4359462d8c5a 0x25b60ba82ce8d67 0x16aa4ccc1750595 0xbec21f499b87ca))) (q (q (w 0x4f40dd499d85f2 0x19d63748674933f 0x16824d0c1fb0551 0xa7c2d749a38a0a) (w 0x269e282852a934b 0x14d24d4c4630625 0xf8418944df89be 0x26b620c83129357)) (q (w 0x128a4aec95d0d15 0x11844d449af86c6 0x26c620485869353 0x13b24d9c22d04b5) (w 0x91c4a949b58d6a 0x1cec398801492a7 0x26de0f9826c8e63 0xbfc00089610cb5))))) (q (q (q (q (w 0x3b401c803512c3 0x73c096813101e2 0x9c413b89629373 0x26f61d083129377) (w 0x12824dfc0950379 0x108c4e0c4a506d2 0x6fa4e1c307061a 0x7b24e2c1bd01be)) (q (w 0xcdc25048fd91fa 0xf842d249c78946 0x272e19c84a49393 0xc7a258c4c10961) (w 0xc3424249cd866a 0xe6c24b44838906 0x273e35186c4890b 0x1f824e8c4650b51))) (q (q (w 0x172c0f649d38b52 0x10fc1b2843a8b97 0x182e378860a93ab 0x161a4ebc39f0945) (w 0x1564452c5b3114a 0x276e453849293b3 0x10ac4eec9350df9 0xdc09849df8b66)) (q (w 0x10b44ae82a693c3 0x257617083b504f2 0x278e1a2834912c1 0x10ec21b805f06a5) (w 0xa9c48881b093cb 0x148e1b7852293cf 0x13a24f4c1750591 0x246c24b49eb8a0a)))) (q (q (q (w 0xb940d649ed87ea 0x182c34549ef82a6 0xedc1d789608c17 0x106c20a83128d17) (w 0x26b620989ac93e3 0x10ba4dec39d1379 0x148a4f9c3470282 0x125a291c535048e)) (q (w 0x4fc0d648a19142 0x22742c449f585ca 0x714396489d8822 0x111c21749f78e0e) (w 0x10b4477849293f3 0x27f628c84f693f7 0x14aa350c9cf0d41 0xe5424a49cf872a))) (q (q (w 0x22ee45d82a693ff 0x1a120dbc095036d 0x16ca483c2a7120e 0x19bc36187018e02) (w 0x280645c81ac8cdf 0x253a501c911054d 0x22840d64a058106 0x281e1ca85289143)) (q (w 0xba4089890d0359 0x28261c78496921b 0xfd42d987030d09 0x282e37e85b28e07) (w 0x276a506c45b13b5 0x1bc437e4a0f888e 0x166c377c5b30dde 0x198e33182fe8dfb))))))) (q (q (q (q (q (q (w 0x284608982e90e05 0x1f1a509c6ed0b39 0x228c2484a1585d2 0x1a8c34246f98df2) (w 0x228e1c384a48d0b 0x16cc16085d90e09 0x192e32c864a942f 0x1d5a50cc1091175)) (q (w 0xb6415e4a1b85b2 0x1e663cc81f8943b 0x4040dd4a1f8faa 0x288e27982c69443) (w 0x1282512c3870945 0x15f43eb4a2787f2 0x28ae32582aa9453 0x6b2477c8ef0929))) (q (q (w 0x5d43bc4a2d8226 0x22c42d94a2f8f92 0x1a9c374865a9163 0x1a6436c465b85fe) (w 0x28c617f85650cc2 0xbfa519c26b0e1d 0x1bc4505465d8cba 0x28d615f864f8c9e)) (q (w 0x13f251bc5670b49 0x28ba51cc2110686 0xb02517c2e105d2 0x118c21b4a3b82a6) (w 0x4040df4a3d869a 0x29060a9842e947f 0x16ca330c66105fd 0x1a8c34846f98df2)))) (q (q (q (w 0x290e0bc843e8d23 0x1de2522c113054d 0x1841a84a47942a 0xaf2524c4f909ee) (w 0xe1c24f464f8c9e 0x15a423885a4893f 0x229e45384948ad3 0x10b2525c13d0859)) (q (w 0x12924eec5b313ba 0xb22526c4a307be 0x23fc2d24a4f82be 0x136e26d853494a3) (w 0x294e0dd8057037d 0x6ba52aca2f0f8d 0x20c3874a578106 0x194e17e865294b3))) (q (q (w 0x81a258c1eb0961 0x131c2b8420783ca 0xf0e17d83c28ae3 0x12d22bac4c70ae9) (w 0xbdc18f44b583d6 0xa360f4828c863f 0x8ca118c1e70461 0xbe41a8423383ce)) (q (w 0xf0617d83c086a3 0x8221e2c2fb0789 0x131c2b9420983ca 0xa2e0f4828a8ae7) (w 0x15da144c1e90511 0x79c11b4577898e 0x14862628520846f 0x22b21a9c2f906a5))))) (q (q (q (q (w 0x130c27048ad85f2 0x1496262852489c3 0x260a468c1e911a1 0x7ac2594983898e) (w 0x273617b89cc8967 0x1362517c2e7145d 0x12fc2b244d98976 0xa060f082808acb)) (q (w 0x9f213fc1e104fd 0x12f4288427d83c2 0xeee17983ba8a23 0x802101c1dd0405) (w 0x78c256420183ba 0x12ae0f184aa895b 0x26424b2c5bd12c9 0x27c4d94991898a))) (q (q (w 0x230e2df88c29367 0x12124b7c96f1311 0xba451644858b7e 0x225644a88c89313) (w 0x85a24cc5bd0931 0xba44f3421783be 0x278e17889e29193 0x2345c2f30d15)) (q (w 0x173c00045cd8b9a 0x17162e280008b9f 0x22e3c5c70001 0x186c0f640018b92) (w 0x186e30e81ec8b93 0x7b230ec61f03d9 0x188c0f6461f8c42 0x83e315820e83db)))) (q (q (q (w 0xbfa14ac63f0529 0x199419842ff8cbe 0xd8633383608663 0x180a2d9c7050b65) (w 0x1bc414a46038de2 0xcc63718330852b 0x17f22f2c6c30bc9 0x1a8c30245fd8d46)) (q (w 0x17a632c85e88c0b 0x181a2ffc6590bfd 0x196410746078cb2 0x188637486a6841f) (w 0x19da311c6e90c4d 0x1bac2e246278dd6 0x186e375861a8b8b 0x171a2f0c6db0bc1))) (q (q (w 0x1b6c30e45c78db6 0x18ae36d865c8c3b 0x187a000c6bb0001 0x1aec17f461f8d76) (w 0x17ce34c85f285ff 0x173230cc6990c31 0x1a6433045cd8d32 0x173e32b85ce8c7f)) (q (w 0x520f2c1e50029 0x7ac00a41f183e2 0x79e0f3801483d7 0x520f4c1e90029) (w 0x1ddc00a41ef83de 0x19663d980148caf 0x5232ec7bf0029 0x1d5400a465f8f76)))))) (q (q (q (q (q (w 0x19963e080148cc3 0x52333c7b70029 0x1c0fc40158e1a 0x3600681f8800f) (w 0x7e2008c01103f1 0xbd425641f98f4a 0x12ae17a84aa895b 0x12aa256c4b90959)) (q (w 0xbf425844ab8972 0x12d626084b48cef 0x7aa259c2fd0965 0x20840fc41eb85fa) (w 0x1a661b5899083f3 0x196232bc7810cad 0x20c432e4659904a 0x197e416865e8cbb))) (q (q (w 0x1992330c75f0cc1 0x20a43334665906a 0x5638b80148ccf 0x283a351c2e312b1) (w 0xff431f46a78b72 0x6ac1c246bb880e 0x1a04472843107ee 0x282c37f8701126a)) (q (w 0x1b6e49a866a8d87 0x1f1a370c2470dc1 0x52450e46e385c2 0x3400381e88dd3) (w 0x1bc622084a28dd7 0x282a382c3470861 0xd1c4ef470d926a 0x1dde50d859e8eab)))) (q (q (q (w 0x5f23d2c05d0465 0xb223d9c2c900ba 0x225c21647b781ce 0x1efe458852a8f77) (w 0x167421882b909d9 0x282c3768935131e 0x173431e47c18bb6 0x161c48783f28c7b)) (q (w 0x16602c82ca921f 0x14d2307c60f035d 0xc5c4b046e18dc2 0x113c34549598636) (w 0x6f409e842f0862 0x1dc041807b0ef2 0xe04387831b062e 0x128c1c383a506fa))) (q (q (w 0x14a2387c7970fa6 0x29641c045299162 0x27ca4c8c387074a 0x175429549df88a6) (w 0xf0a37ac6f50732 0x19bc1c049e781c6 0x283e23b89d68cdf 0x1f5415682690f31)) (q (w 0x287618b868a9437 0x5fa307c60f0701 0x1dc0df4a2d800a 0x20c1cc860e94b3) (w 0x296e28287da8c1f 0x10da52ec5050f7d 0x23dc2164a5f86c6 0x298649b83f291ef))))) (q (q (q (q (w 0x10240838a63885a 0x1a442164a65876a 0x6f429e813d0da2 0xe9c52480bb0952) (w 0x50417489dc8177 0x14143ec80bb0ef2 0x1f1c3ab84410b36 0x15643ed8953076a)) (q (w 0x11843e787df0fc2 0x1f54189847108e6 0x2ee51487dd0f9a 0x52413782c90f91) (w 0x1b242168541027a 0x110405d86ed0d12 0x1f842ac83b50eae 0x1f3c23884730fbe))) (q (q (w 0x1f343ea831308c2 0x167a05dca290fba 0x2ec5264a678dde 0x2ee3e687d50626) (w 0x1024487c109121d 0x156450d873314d3 0x1f843e787c7076a 0x118423887df0176)) (q (w 0x1f743e687d50626 0x1a4436240bb9452 0x29ae2bd87d68d8b 0xabc3cc40bb8176) (w 0x23dc2cf4a6d8faa 0x299a47bc2d90292 0x13942cd4a6785b2 0x1b2448e842b0a7a)))) (q (q (q (w 0x156436e86df0d12 0x1b8e37187c88d93 0x167c374853b0859 0x16a414f879894df) (w 0x14aa3ccc7d51202 0xf742d44a718a06 0x29ce121852487bb 0x4241f94a758a02)) (q (w 0x29e605d84a094ef 0x278a2e9c5d30b0d 0x29f618d8a7b862e 0x1f8253fc90f0f8d) (w 0x2ec53f85590f32 0xed420a873307f2 0x1f743e687d50626 0x1e663ef8a791452))) (q (q (w 0x1ae6288863f0d71 0x1abc26c4a7f847e 0xe9c24e461b8c36 0x295652a843a8d5f) (w 0x2952540c099037d 0x1f541898a7907b2 0x1e643e780bb0f9a 0x295645c8a568177)) (q (w 0x264645b86711321 0x2a0e4ec89d10fc1 0x2a163e382791431 0x1f22543c3f91505) (w 0x26443bc8175150a 0x10dc1a1843b0946 0x29e41f08a869323 0xc4c3cc87cf0176)))))))) (q (q (q (q (q (q (q (w 0x1f743ef87cd0faa 0x114c47b40bb9452 0xc5c08189e28f33 0xfcc03b8a3e91ef) (w 0x1a3447286810702 0x142c47e468f8d1e 0x4f45104a3f8a1a 0x2ec2098a789443)) (q (w 0x29e63e687d50626 0x2a161a1813d0879 0x29ba543c4130941 0x296a537c4530292) (w 0x12a427b87d91436 0x1b34376853d0b36 0x10b4399868d0d12 0x1f840a0855914ca))) (q (q (w 0xd9423b88ff0eae 0x1f543e6844106de 0x28a43ee83b514f2 0x504229842c94cb) (w 0x2a2e4e08a789513 0x2a3609e826f0591 0x4d60dd81350335 0x6840cf80d901f9)) (q (w 0x1b8c0af813481b3 0x292a09aca150ef2 0x46c36881bb0d22 0x12a411781e70a7a) (w 0x28563e684f709fa 0x1bdc2918a5b0b35 0x10ac2c1869109a2 0x28543ec83470d92)))) (q (q (q (w 0x1e643bc87c9124a 0x1f544e183b514ca 0x28a43ee85590b2a 0xd941b784410fbe) (w 0x29e423b875706d2 0xd1c347842a8a47 0x1de44928a150fb2 0x1e643e387c905d2)) (q (w 0xed409a875708a6 0x1f7c2ac83f91386 0xdb41b58363070e 0x28a43ee85230946) (w 0x16aa09ac3f914f2 0x11d4251852386d6 0x29e409a868f8fc2 0x160a09aca8b0f9e))) (q (q (w 0x145429a84d11156 0xfe445246c98ab2 0x28a43ee85590def 0x29e409a868f0fbe) (w 0x32c2e741359516 0xd1c2768431009e 0x176c35e89ce8d1f 0x1be24c9c4411326)) (q (w 0x14e445249cf872a 0x292e1cb8a32942b 0x296e45b88e30922 0x299623d847d0625) (w 0x14b24e4c3df1391 0x12ac29f4a8f89aa 0x2a3c0f682911523 0x1434285863f0d52))))) (q (q (q (q (w 0x103c205859b0b3e 0x273c366891d0baa 0x156437f8a0b0e02 0x14142cd4a93872a) (w 0x111c2ac8a93152b 0x273a549ca0b123a 0x29c42d54a978d82 0x1f844c98a9694e3)) (q (w 0x1f2c3cb87df1526 0x286c39949938fa6 0x286e3ed87df0822 0x286a288c6b70a21) (w 0x1f6c52d86b79326 0x1a3c3ec4a1b9326 0x1e5c3e585030a26 0xc6c18b86630b56))) (q (q (w 0x263c1da83f307e2 0x22dc50586850d22 0x111422087cb0fa6 0x286c22387e10886) (w 0x1a3e35b89930fb6 0x1f7235bc2ad143d 0x1a3e34789939452 0xc6c1fa801f0709)) (q (w 0x296e25784f69437 0xdf2549c57d0fb9 0x173a54bc35906ae 0xe0c1be804d003e) (w 0xfd406783ba809b 0x27644c940cf87e2 0x28ca54dc7e11533 0xee40264a3383a6)))) (q (q (q (w 0x18ac18b83f107ea 0x2a7622f86950d2e 0x1f2c3e98993043a 0x1bfc44c86810f2e) (w 0x125c51985950ce2 0x6e254fc8b711c6 0x2a860d4877902c2 0x264c50a83f30202)) (q (w 0xd5c1c084e900ee 0x1f645198757153e 0x1bfc34087cf0a26 0x140c3388a0b131e) (w 0x2a6c45b88e3092e 0x1b0434787df1496 0x40403b8aa089d3 0x16ac4ec87e0942b))) (q (q (w 0x1b0422087df1326 0x58421d44e989d2 0x1ccc11c86b69497 0x2a7431f81d103da) (w 0x1ade3cb87cb0fa6 0xfcc29d82a70f8d 0xd5c3ab8381142a 0x134c35b445988b2)) (q (w 0x16242ae84d508b2 0x16cc32587cf114a 0x19c437f88990d02 0xe5445b88e3092e) (w 0x13a454c87db1526 0x116634787df0d82 0x13a6315869508bd 0x229222cc4590fad)))))) (q (q (q (q (q (w 0x1f7c360845907a6 0x18ae35484aa88b3 0x161a34ac5130b55 0x22644ec87e112f6) (w 0x1d5a35bc7df0dfe 0x27643f0846f1466 0x1f3c3ef86b713b6 0x11644e787db0d1e)) (q (w 0x147c2d344599326 0x116636084588d1f 0x10f235bc5591529 0x153416446c1869e) (w 0xd94524454d8b52 0x23523ebc4af14b6 0xb2a50ac337067a 0xf12519c22f02ce))) (q (q (w 0x28f4549c43d01ce 0x2a561868463069a 0x127420d89910e65 0xc243ea87cd137a) (w 0x2a664f884a09323 0x1f7c22c8a830fa1 0x142c16b859c9507 0x1aa435586bb0ba2)) (q (w 0x14f42a084ab04ea 0x127c1be8a8f07d2 0x1e5c3e587d307f2 0x19c42ea8a830ab2) (w 0x22dc38086cd123a 0x26443ed86ff1416 0x138c3ef84370686 0x9d622c87d10176)))) (q (q (q (w 0x11042338a670ead 0x11643e887df0ab2 0x1f543e688d6893f 0xf1407384590fa2) (w 0x15c424f82750ba3 0x1f4454a80bb0612 0x9d63f087dd08b2 0xe7454583f90d91)) (q (w 0x11643e88a790fbe 0x116409a87d0893f 0x1aae4de84a28ae3 0x11643e889c70ae1) (w 0x10b415b859e8ae3 0x1b3449a891d0a82 0x15c422086ff1416 0x156413a87cf076a))) (q (q (w 0x9d63ef87e10fba 0x1f543e6830d0d55 0x1b2622c87d10ae3 0x2ec4f283090ba1) (w 0x11643e887cd0d92 0xc341e284368177 0x235c53c836302ca 0xb643ab89c70946)) (q (w 0x2ec3ed85050b3a 0x1f742ac87d50f9a 0x1f64505891d0fbe 0x1dda05dc4590fa2) (w 0x1f4405d844108ce 0x1f7c3ee855908b2 0x1f6a05dca0b123a 0x1f0422085050e1e))))) (q (q (q (q (w 0x1f3c1da83470eaa 0x22dc49a86710176 0x1f4413a87d91416 0x1f843ee855908b2) (w 0x2ee51487c90fbe 0x29e213ac49f0fb9 0xed43aa449f8ae2 0x127c22084630f9e)) (q (w 0x1f4453c82750fb2 0x129213ac7dd08b2 0x1f7424fc5590dee 0x11643e883a10fbe) (w 0x9d651487e104ea 0x10dc21e81770789 0xc3423184a306c6 0x11643e8813514f2))) (q (q (w 0x127c3f041358176 0x15c607487b6893f 0x7b451f86bb0439 0x1d5c11f82db0a16) (w 0x1104233859f0b36 0x127c1c38a8f138e 0x1f6c3cb87cb0fa6 0x282c48e86ff1132)) (q (w 0x1f742ac87010baa 0x1eea24fc3210fc2 0x150413789c70882 0x4d424f87cf076a) (w 0x1b3405d84590fa2 0x9d450589350dfe 0x1f7c3f087dd0ab2 0x89c16540bb9452)))) (q (q (q (w 0xc1c26e86e0826b 0x128c2918a7884eb 0x2854473449f938e 0xff418d89e28ba3) (w 0x6ec08083f307ee 0x4f40a081430ef2 0x1a0449a842d0856 0x1f4c1da86ff1416)) (q (w 0x1f3c19087df0f2e 0x23fc23c84650eae 0x1f543e6849f0882 0x1f7422c87d10176) (w 0x116628e85aa8177 0x39c24fc3530879 0x1b264f283c50016 0x235452484dd0ca5))) (q (q (w 0x28a405d46e18a26 0x1bde1d68a4a8177 0x229a05dca6b0175 0xdbc539470f872a) (w 0x10da3bbc4f70a02 0x105c1894797875a 0xda44494417883e 0x145429a441f87be)) (q (w 0x1ede54984368a2b 0x27f23ddc1650875 0x146c2d547c1869a 0xb2c072828c8f93) (w 0x1eda449c2c70fa7 0x1b3429e499186c6 0x22b425149fd8dfe 0x15b450f4a498f6e))))))) (q (q (q (q (q (q (w 0x13fe1a184fe9497 0x278a533c9bd11a9 0x1452539c317021e 0x4140d64515937a) (w 0x196e32d84ac94f3 0x8c2537c2d914dd 0x101453b4a838486 0x1a86350852a94ef)) (q (w 0x2a2e18985190b55 0x144c50a89c90841 0x2a6e2ac859e9527 0x120244dc89b0925) (w 0x14ec1534a9d8612 0x2a8608981b0953f 0x247a016c02d040d 0x27241894aa384ce))) (q (q (w 0x108250ac513142a 0x27ba552c307061a 0x18ec13e4aa78226 0x2aa6201849684fb) (w 0x1b423ddc3bf0f75 0xc342904aab8d0a 0x2abe1da83f2955b 0xfc20dcc15b0371)) (q (w 0xed44874ab1876a 0x23cc15f490f8ab2 0x26b423187b691e7 0x2a2e47f8a8a9567) (w 0x14d455ac51f14d9 0x169c1348a4a956f 0x1f7c55b852f1497 0x1f842df87db0b7a)))) (q (q (q (w 0x14c45254ab78b72 0x1f6c2de87df156e 0x2ade2dc87e10b7e 0x29b43ef4ab98fa2) (w 0x1f6c13480bb0b6a 0x2aee3f080bb0b6e 0x1294251841911fd 0x2afe47f84a0957b)) (q (w 0x1f7a560c1051191 0x2ec3ed85bb14d6 0xcf447f84a294d7 0x16a2561c7d50f9a) (w 0x29842154ac58ad6 0x15f4258855494c3 0x29841d683b50fba 0x168c14b87c70212))) (q (q (w 0x287c39984a30882 0x147428f834713e2 0x2b0c46a85350fb2 0x168e3ea87cd07f2) (w 0x12923ecc56b0b4d 0x2ec55c87cf0b46 0x16a22d1ca6b1576 0x1f344de847107c2)) (q (w 0x26f423884a10faa 0x1f3455d8a6b0b46 0x168e05d8ab90faa 0x2792530c10912b9) (w 0x144c1898a6b87b2 0x2adc05d4ab98a3a 0x104c23186aa956f 0x16d43ed87df135a))))) (q (q (q (q (w 0x2b0e3ea87cd0b6e 0x16aa563c0e90789 0x11943ea87cd1572 0x2b2623284a29573) (w 0x2adc3e88ac30fc2 0x2642565c5a30176 0x1f6a4c8c9ad0826 0x26443ef8ab90b76)) (q (w 0x119456583371452 0x2adc3e88ac30fc2 0x168c05d87d50f9a 0x1f6c55a8a4a9323) (w 0x2aec05d87d10b7e 0x2ad623284a09497 0x292c4c885a31576 0x16d455a87e09497))) (q (q (w 0x16f43e889910b46 0x2ee05d8a4b0fbe 0x14742d285910a69 0x168e12385a68b23) (w 0x12124c8c29f0b4d 0x174a242c39b0d42 0x13822e9c5b10ab2 0x158451f46a1867a)) (q (w 0x13542c44a4b8ac6 0x5242164ab58b62 0x2ae62bc828c956f 0xb3a55dc15b0f39) (w 0x12bc2804ac38456 0x2b3616c85a09597 0x1252567c347085d 0x135451f4ad1872e)))) (q (q (q (w 0x57455d4ad389a6 0x46420287349577 0x52c0a785ce95ab 0x5340a885cc95af) (w 0x11dc239831295b3 0x2b760ba843e95b7 0x1fbc008800d0f39 0x2b8623885aa95bf)) (q (w 0xb2a571c5590a79 0x1c56f4ae582d6 0x4be079812e95bf 0x24e2573c22b0595) (w 0x26b2574cab1076a 0x6f2575c4130a2a 0xf644f34aed82be 0x2bbe1a384ee93cf))) (q (q (w 0x2bc625885550afd 0x6ea579c5a90ff5 0xa141634af582da 0x11042298af295ef) (w 0x5c40b6879c95e7 0x13e41b3835095f3 0x153421d4afb8a02 0x2b7a2a6c46f02d6)) (q (w 0xa1c1644adf8fde 0x2bf62bd8918850f 0x29d257fc0310241 0xb1a53aca5b095e) (w 0x1fda580c2cb01ca 0xe643884b038afa 0xab456f4b058fea 0x2c260a081ae960f)))))) (q (q (q (q (q (w 0x268a585c1d30ea1 0x25ce16c86a312e6 0xa32586c9150875 0xac0f44b0f8536) (w 0x18dc1284b1181c2 0x269c10d862c9627 0x2c5607081e88c5b 0x96a58bc2290595)) (q (w 0x21420f2c1e703ca 0x5cc4b54b198436 0x2c6658c880292d7 0x2a0e2808a8309ed) (w 0x944359c6b309d9 0x2c7613c85409637 0xd0c58fc50309f9 0x150636585409643))) (q (q (w 0xa92126c6370499 0x12e44b142a584f2 0x2141294b2385ea 0x584237843c964b) (w 0xc0058120964f 0x2cae1ed83c49653 0x2c32596c11b0f59 0x2674184846907ba)) (q (w 0x9c416982ba87bb 0x1a44b14b0d85c2 0x11d4290406580ca 0x169c2d482c70486) (w 0x7cc46987d2965f 0x1f4e2d38b2f0a42 0x234e27c83670a01 0x2cc604280930e15)))) (q (q (q (w 0x1dea599c3990a59 0x253a59ac2eb05ce 0xe6438d4b378126 0x2cee08983f29673) (w 0x232259ec45b0925 0xe541c048c98226 0x281e2df8a06967f 0x10ba4cac9950b65)) (q (w 0x23be2d8844911de 0x19725a0c2610e4d 0x2d0e434800d000e 0x1baa5a2c25d000d) (w 0x1c47d4b4784ba 0x23ea5a4c807001a 0x2840df4b4b85c2 0x1e725a7c11b169b))) (q (q (w 0xb843f44b4b9696 0x23b43bd4b519002 0x2d4e0b7892291db 0x10bc36dc6db0701) (w 0x2d5e20189fa96ab 0x2d6617482e50fc5 0x1f1a5adc0111691 0xb841718b0704ba)) (q (w 0x27c0f482c496bb 0x7e45a781bd04b2 0x7a41634b5f924a 0x2d8e0b881e716c3) (w 0x2d8a5b2c34711dd 0x7e44928b5f169e 0x4432b4b5f84ba 0x2d7c3c48b45001a))))) (q (q (q (q (w 0xab412e8adf05d2 0x291a5afcb5d0c22 0x151c2d34a47966a 0xb1c514828c8a8f) (w 0x291c50f8241124a 0x114c2d587fa96c7 0x13f43f94b678882 0x2145aa8343068e)) (q (w 0x1d645b3839905ce 0x4f40ba815f0fd2 0x99c3fa87110596 0x2c1c120824704d2) (w 0x2d7c5238b6305ce 0x18461568b5d0c22 0x23b25aec1710595 0x3432b48ed96b2))) (q (q (w 0xe025afc789000e 0xd1c4d386698cd2 0x445af4b638732 0xf942ba4b5f8f12) (w 0x2da62d58b678b4e 0x23ba5b1c5b116c5 0x7c2477c347072e 0x161a5b5c09f0142)) (q (w 0x3a421f489b9136 0x146c5b387c896db 0x16c41da8b568f93 0x2d9e14682c696af) (w 0xd4a5b7c3db0785 0x15d24eac43f13aa 0x88c11a499b9336 0x146c27c4b7184b6)))) (q (q (q (w 0x2840e042238446 0x2dd614b82c696e7 0x1dca2b9c99b0ae5 0x1cf24cdc4470892) (w 0x1925bbc8490822 0x27c5a54b79806e 0xb8456f4b4b8142 0xb844034b499692)) (q (w 0xe025bdc01115be 0xd1c1c04b7d9262 0x138435089ca96ff 0xe9a4e5c2630d43) (w 0xdb40d04b818612 0x1c4a5c1c4770946 0xe545b24b8584c2 0xe5c22d849896cb))) (q (q (w 0x1d9c477884c8933 0x2e261578006970f 0xb225c5c397092d 0x1fa25c6c6f3051a) (w 0x1faa3e7c7cf05ce 0x212a5c7c7d105ce 0x266e4cd876108b6 0x6f25c8c559108d)) (q (w 0x121a5c9c17100b2 0x243a5cac4a11382 0x1fda487c4090b62 0xed42aa87dd05ce) (w 0xed44c94b97875a 0x114c4e949938f9e 0x10244c98a630882 0x1f3c39987570fbe))))))))) (q (q (q (q (q (q (q (q (w 0x1fdc52d87f09327 0xed427984f513a7 0x10245798a63172e 0xb9c39a87590ff2) (w 0x2ca408082331326 0x5d43e7815f027a 0xa7c15786f3058e 0x264e30881f3052e)) (q (w 0x2e5e0de8b110589 0x2c460de8b110591 0xa341638241143d 0x2ca458880df1452) (w 0x1f363e686111326 0x2e5c16380df1571 0x1f9c1598adf0482 0x2ca44c987cd05ce))) (q (q (w 0x15f43f847cd8c22 0xabc1208b669327 0x188c3564a1f9712 0x162410584d90406) (w 0x1a3431b8899049e 0x149c21683170d26 0x9b4579821115d2 0x256c14f8b750812)) (q (w 0xed450f82b30ff2 0x16c43f8857d0fee 0x1fbc3e386110e6a 0x2be400b816d027a) (w 0x5d43f4815f0eb2 0x6fc03b8099148e 0x80e5238af90f9a 0x80c127c7cd0375)))) (q (q (q (w 0xb9c5144203948e 0x287c3ef44d98406 0x1f741da8a630812 0x1ccc08487d509b2) (w 0x5c44a2813d0c22 0x28bc3e7816d05ce 0x260a311ca470406 0x128426c8a6d053e)) (q (w 0x1f845c789010b52 0x188c22084530892 0x28bc0af87cf0eae 0x80e10182e7148e) (w 0x80e101824f148d 0x2872127cb931621 0x18443a444d98636 0xd14345462384c6))) (q (q (w 0x1b14295468d8692 0xd1c2828399085e 0x96c11587470d5b 0x114c13086230e0e) (w 0x1cf4396874f005e 0x2d3c0df813d02ea 0x80c05085b1037a 0x1b161b785208c47)) (q (w 0x2dd42d485a70456 0x2d143abc29f0e67 0x2d3c3a1826304ba 0x1cd2311c2030c46) (w 0x184439747cd8c22 0x188c3e6c7cd05d2 0x1f3e0b881bc8c47 0x97400882830589))))) (q (q (q (q (w 0x1d0c0b687d584b2 0x1844101809f0e62 0x6f23efc6230f9a 0x1f3c39847e182da) (w 0x1f7c31187cd0c22 0x188e3e687df0fc2 0x28404f87d50e61 0xba4397815f037a)) (q (w 0x188c10187350e86 0x2d7c1748ade8c47 0x188e30886228f9b 0x6640ce837100e5) (w 0x1f5612c82ca86e3 0x2843efc1210375 0x80c0af81bd128b 0x2bea50ec623024e))) (q (q (w 0x25141014a1f8456 0x25160de8623024e 0x22cc514c02f037d 0x291e1158500945f) (w 0x2bea517c0a1145d 0x8ac5178a6d83d6 0x2ba6050825a945f 0x2bce439857d10fd)) (q (w 0x2c46440844916ae 0xeb4578c57d15e1 0x114c4878a6310fe 0x2c444288b2f1106) (w 0x25545c488810812 0x218441487f3024e 0x98c3918623039e 0x2ba411082c304c2)))) (q (q (q (w 0x2840df8101005e 0x28bc3b586671086 0x5c409e8a1d0406 0x1ab2517c94502ea) (w 0x214c38d885912a2 0x74447746ad8b62 0x14142d3884a94c7 0xdec0584b118a06)) (q (w 0xfcc27680c900ca 0x255c09689e107ea 0x1af42f485ff0cfa 0x1024588852b0d8e) (w 0x211442481cf0732 0x1e9c40a883d0e32 0xe6435840c98ec2 0x15fa358c5b1068e))) (q (q (w 0x21ea3d3c4b5099e 0x21644e587a70afa 0x14142d3877311de 0x138c10186b10a06) (w 0x12945c08b9491df 0x2bc24abcb2f1386 0x272c4ab87a713ce 0x98c1308623024e)) (q (w 0x298c42947a78406 0x75447749578eda 0x140c35848ef8c46 0x255c47786ad0b4e) (w 0x80c13182610c46 0x1c940e88b648d5b 0x1e9c35687090e36 0xbc57482110192)))))) (q (q (q (q (q (w 0x16c40df81010062 0x5d409e8a1d0c46 0x2451784e3128a 0x98c13080a1002e) (w 0xa5c12e8b89051e 0xc61018b45053e 0xaca064cb870e3d 0x1ab60fb8623024e)) (q (w 0xe9c3e984870945 0x73c06486ad0af2 0xc443b3871f107e 0xc418584c7061e) (w 0x2874311826104c6 0x138c4a28175027a 0x482018c203145e 0x3260188623024e))) (q (q (w 0x1104356c9550b51 0xe645b18b5511be 0x197c0df8077068e 0x9241308263002a) (w 0x4f431181270406 0x5d401887a9145e 0xc6064894502e2 0xc2064c5050d61)) (q (w 0x26044ea46b18fc2 0xc2424347a78016 0x140c49647d3860e 0x23be0b687d48fc3) (w 0x271a496c99b12a1 0x23bc35847d38fa6 0x1e3a018c2030062 0x12c2358c7f505d2)))) (q (q (q (w 0x155411584b18afa 0x4c14380e71602 0x2c0b1837091df 0xd0c3f0878c928b) (w 0x114c21786b70b36 0x1a2409e81770f06 0x1bcc36f891d0dba 0x259c4a287511362)) (q (w 0xa743c988ef0f22 0x97413082af053e 0x188c2d887950506 0x9743e682630d62) (w 0x16a2344c0310406 0xa7c362c5a70d8a 0x23be580822b0fc3 0x5dc3f980c90fd1))) (q (q (w 0x2c0416482110456 0xa0c35882e90ff6 0x23bc34482e90e22 0x98412e82630f9a) (w 0x2c0a064c2030062 0x1afc44c85870ab2 0x16c43f883990a56 0x8ac3f984090a0a)) (q (w 0xabc3fc862316ea 0x98c35882610e22 0x289a344c0310406 0x1ccc3fd46bf8882) (w 0xba410182630d12 0x1f32344c29f03e6 0xc4101868904ba 0x15542198b6e8d13))))) (q (q (q (q (w 0x1adc3c884b10e67 0x1e343c085b10882 0x10440ea84848963 0x271c4e183a691df) (w 0x49c37984b10946 0x23bc3c2829f052e 0x1bd431182af0f26 0x1d5c3ca85050192)) (q (w 0x1ac412e87cd0f1a 0x80c130870b04c6 0x3262d880310d12 0xa5c06488bf058d) (w 0x1f343448249056a 0xc6018820304ba 0x3261cf83a30625 0xda447f89150901))) (q (q (w 0xeaa101c3e514ca 0x9d21b4c3a9060e 0x9d61848301137a 0x80e2d382030b55) (w 0x169a1d4c3470cdd 0x9ac38543ab8a26 0x282c49a8ace8963 0x19be31b86868c47)) (q (w 0x10ea358c3470f05 0x141429446f582d6 0x86c27545298b6e 0x22fe22387828f9b) (w 0x23be01c803711f9 0x24f442c85bd111d 0x20442048736927b 0x1fe42048734928b)))) (q (q (q (w 0x1fc24abc2e112a3 0xb844ab89818af6 0xce619c84e092af 0x266e20184090e7d) (w 0x266c3a6840510ad 0xc2418683a69337 0x279e1a388829397 0x287642884050e8d)) (q (w 0x28be3a5840510a9 0x239a4abc61112ad 0x2d7a531c30713e2 0xabc5af4ae984d2) (w 0x2cbe2be87909623 0xed45578aab0a85 0x29e60e18a789557 0x2e2400680110ccd))) (q (q (w 0x2c525abc2af10c2 0x2d8e16482cb0452 0x273c35e844114e1 0x2b7a538c3950bb6) (w 0xe543fa4b6584d2 0x2dbe09f875896cf 0x235a5c0c26715bd 0x3241364b8788ce)) (q (w 0x2e5e04981b09727 0x1e725ccc56f0625 0x12d25cdc1190236 0x130425944b585fa) (w 0x1a6612386988967 0x269a344c68916b1 0x4437549a78b6e 0x2a6e2da8a9a8dd7))))))) (q (q (q (q (q (q (w 0x2a024d1c5b71345 0x2d2c4764a818236 0x2d265bd8b489697 0x27fa591c1e31645) (w 0x7cc3e449ff8b7e 0x2d6648289e48f93 0xf724b9c5b712e5 0x7cc3ab43118622)) (q (w 0x1d5e0b787a687bb 0x273a3d3c5b513b1 0x16ec54749cf8b7e 0x28fe25e8a3e93b3) (w 0x1212370c3010dc1 0x12ec56944858b7e 0x292e25e8a4a951f 0x1b2224cc1cf0931))) (q (q (w 0x104c55946c9920a 0x2b4e2dd895e9567 0x29e05380030151 0x2a608f80050245) (w 0x13dc27c806106a1 0x48e0fc86ea823f 0x2a82172c2e51189 0x16ec35b46eb85d2)) (q (w 0x1b8618386e08d6f 0x29c2316c5b70c59 0x201c5ad48c58b7e 0x2d440b7843e94e3) (w 0x23b41f98aaf075a 0x2c0e58187f09543 0x98c3fa4b5b85c2 0x2e76170899296f7)))) (q (q (q (w 0x161c2d385590ff5 0xb844ab85b1053e 0xabc3fc4b9f8a06 0x9742958b49173e) (w 0x1fdc36e86bd0b62 0xb8417187c7173a 0x1f1c13187f5056a 0x1fea5cec2e105c6)) (q (w 0x13542c38a4b0b4e 0xa7c15787f909a6 0x140c2ea88990a5a 0x230c242869f0d3a) (w 0x2d24308873503aa 0x98c12e87110fea 0x1f1c4ab85b104c2 0xad43cd87e505c6))) (q (q (w 0x121617087eb05c2 0xb8c3e3825909f9 0x24c41c0834305c2 0xdc234ec503173a) (w 0x3de00580f702b6 0x19f44ab8aa116b5 0x2e7449883810686 0x2de21b8c2b50202)) (q (w 0x17a405980b1006a 0x1fcc34e852b0d8e 0x6ec0b787e9068e 0x1f942d8838106e2) (w 0x2e7449887ed0f36 0x30414782630fea 0x3dc3ac81cf138a 0x1c44476825d1692))))) (q (q (q (q (w 0xb8c3e382b504c2 0x23b44e2807705c2 0xd541d34371856a 0x3c44e384a30f42) (w 0x6440c580390882 0x73c2f48607016a 0x14344c887fa8073 0xe4363852b0a06)) (q (w 0x16c42e4806505aa 0x1c443f6879b0fca 0xa3c13187f504c2 0x6f409e825d1692) (w 0xb8c3e383711696 0xad4476848505c2 0x3c64c087f88073 0x1fd44ab86e7156a))) (q (q (w 0xb8417187c704c6 0xb542ff813085ab 0x255c2e08039006e 0x6fc080879b0fca) (w 0x1fc47683711696 0x98438881cf00f6 0xb8417187c7056a 0xb542ff812a8073)) (q (w 0x9843888957006e 0xde17082e30f8e 0x1ee0e785ff0259 0x110416c89a50ff5) (w 0x17e4301818d0316 0x9745a480ad025a 0x1f1c1308711039e 0x255c15a82e105c6)))) (q (q (q (w 0xecc31f407f8a06 0xabc3fc83f309a6 0x1fd43f687e512ae 0x1f1c12e8b4904c6) (w 0x7b415a82e105c6 0x179405a806b00d2 0x14b403f812b0bf6 0xdc03d86c70a56)) (q (w 0x16c40e7803901da 0x19f43f6879b12ae 0x1fd41308711173a 0x9745a4828f04c6) (w 0x6f409e81bf0202 0xb8c3e383711696 0xde15a88ed05c2 0x1fdc4788a750fe1))) (q (q (w 0x2abc0398351046a 0xbc5c4829d1386 0x170c55d815d0fd2 0x98c13087ef12ae) (w 0xb8c3e3825d1692 0x6fc08081bd05c2 0x174a01cc2b511da 0x1fec22087f705b2)) (q (w 0x1fc44e8843714ea 0xbc0bf83ad046a 0x2ca43fc89c307e6 0x255c14f82af0242) (w 0x6f412e8b4904c6 0x1d6447681bf0202 0x1f1c15a8b4b0072 0xe041a182e105c6)))))) (q (q (q (q (q (w 0x2d2c01c8759006e 0x121439a83711262 0xb8c3e38b9d0cfa 0xde30882e1056a) (w 0x28b201cc4410875 0x98c58240698006 0x1f1c01b807b84c2 0x1caa01bc2e105c6)) (q (w 0xe5c384407f872e 0x2d61b18350815b 0x130418784c5023d 0x62e0ae81bc8257) (w 0xf6c357418d813e 0x8c216ac309061a 0xb8627c84f700c2 0x296c03082410461))) (q (q (w 0x2740df4061925e 0xdc616c8a9a85c7 0xece27c88d30a49 0x2d14006801103c9) (w 0x19920f2c25d03f2 0x21b4003800d0022 0x16c41cb889c890b 0x17ee06f82c88bf3)) (q (w 0x14f2301c653023d 0x15cc3474607876a 0x1564438468f8a3e 0x2d0a34ec86d10d2) (w 0x4433288f90ab2 0x1a7634e8007001a 0x1c006801103d5 0xe64393469f8982)))) (q (q (q (w 0x1dc422988488d5f 0x1dbc22988468d8f 0xd4e1b1835290e3 0x5f244ec5590ff1) (w 0x230e58082cb00be 0x234e1638b011571 0x23c60bb8b6d0591 0x192497c03111d9)) (q (w 0x6440c780ed01de 0x255e0b5843c81db 0x1f824d2c34f1485 0xc43be47e183e6) (w 0x158c47e4a2d806e 0x290e2048aae91fb 0x1b145b48aad0ae9 0x230e21a88c29543))) (q (q (w 0x2ab6550824716d1 0x2ad61d9824709f1 0x2a6a01cc3ad0071 0xa9a377c5b50dde) (w 0x2dd434f4ab984f2 0xdc0188736960b 0x34008873096b7 0x2db63a180070e86)) (q (w 0x4400680070ccd 0x1c0f34b7990c2 0x1b8c05d4b9d8022 0x2e7e09f87608dc7) (w 0x231a5d0c1af05ca 0x1ace01b821b0d66 0x1f8a5d1c3471075 0x2e7a5d2c03705ce))))) (q (q (q (q (w 0x1c32c4b9f82a6 0x147c5d3c00d0022 0x169c2bd82af098a 0x86c3f94ba98b16) (w 0x16f44534bab8fc6 0x1eb422487a8975b 0x440038baf8cc2 0x1c3d64bb1801a)) (q (w 0x525d9c00d0022 0x1c1a5dac66103a6 0x1ca5dbc1d303a2 0x1560d0819d00aa) (w 0xa925dcc5bd1151 0x54c3a842a5806e 0x5043ad4bbb8292 0x1cdc083877c977b))) (q (q (w 0x44c0838734977f 0x2f0e5bf87f29783 0x2f160e481cb0e35 0x2eca5e3c00d0029) (w 0x21745d34bb3909a 0x2d0e0088b42974f 0x23a612888e90701 0x2f26281834309d9)) (q (w 0x1c02126c24d0b65 0xaa25e5c0370b6e 0xdc3274bcd8226 0x2f3e04987848c9f) (w 0x2c725e8c02b0375 0x2e40224b1d876a 0x231c43940458676 0x2f4e28287cc8173)))) (q (q (q (w 0x29725eac3e10845 0x10ba5ebc5b70732 0x115431f48f391e6 0x93e12781ba97b3) (w 0xd3c2804bdb82be 0x103e2078a0897bb 0x12b2504c45717b1 0x56c4914bd98d52)) (q (w 0x2f8604e81bc97bf 0x26fa275c6b509d5 0x53c2e04be382ba 0x2f9e01b85da97cb) (w 0x14425f4c3951151 0x13ac5e545118c3a 0x11cc06444eb8a0a 0x27c430ec4a50942))) (q (q (w 0x1940584beb941e 0x6e608c81b897db 0x139e2d084e7085d 0x30c00f832712c1) (w 0x167c1ae804907ae 0x6bc0d68493092a 0x238c3768191031e 0x194432686050bae)) (q (w 0xb6409f845b057a 0x6ea00fc5b9006e 0x9140cc404981ca 0x63e30589f28187) (w 0x2ada0c8c36b13e1 0x2a1c355435d8892 0x19361f181a08c17 0x128425184150191)))))))) (q (q (q (q (q (q (q (w 0x2a1e13c864e93e7 0x1f325f7c29f0b51 0x155c5484bf1895a 0x9540d582aa9523) (w 0x2f960a58be48357 0xb5c0ff81fd0b92 0x285c15d8b0d0356 0x16cc2ec864b0c6e)) (q (w 0x7f44dd4bf3806e 0x2fd6109821903fe 0x265601b821b1329 0x12925fbc9ad11cd) (w 0x11dc4d64bf9935a 0x14fa5fdc4a3094a 0x1aa40f684ab0aba 0x23404385cc8abb))) (q (q (w 0x2361d284a2810f 0x1cca5fec3f90949 0x16aa399c55501ce 0x119425184a10322) (w 0x22f645e82508323 0x2ffe120824709f9 0x3006505898f09dd 0xb92601c4670945)) (q (w 0x14641d34c058126 0xd1c4c64c078a26 0x30264d684a0931b 0x23fa605c4a3073e) (w 0x303655e8c0b0746 0x303e23989bd17f5 0x6ea608c3a311b9 0x15643b94c1382c2)))) (q (q (q (w 0x2141284c158ede 0x30661da8968982f 0xa0260dc6a70fd1 0x111c424463d8c7a) (w 0x27fc4434c1d911e 0x171c3008158983f 0xbbc17983f682b3 0x784068863c8b8f)) (q (w 0x124c20187288c03 0x2b4554463d95a2 0x1fc5544ad18ee2 0x18f4568845b111e) (w 0xe5c1ca87248c7b 0x30862db885295a3 0x1fea611c0930ef5 0x4243974c1b9836))) (q (q (w 0x345ce4c259782 0x340be4b9d83f2 0x21a45a14c278022 0x30a604287269687) (w 0x30ae39584470e31 0xb3a45fc8bf0f29 0x2c22616c123173a 0x54c500418f831e)) (q (w 0x30be597878a9613 0x30c625f84bb0b05 0x1c8a2f1c5e10bc5 0x44c3f44c33868e) (w 0x30de0a68960986b 0x166c2cf835b14fd 0x89e113889286b7 0x5f6001800502f9))))) (q (q (q (q (w 0x29fe0038011178d 0x66a5e3c1530fc5 0x67207dc46b01f6 0x25c4440446b81f2) (w 0x30e6547852c92e3 0x4ea322c6450555 0xb221efc3df07ce 0x4433043e7850a)) (q (w 0x6da61dc00d000e 0x4432f41b782ba 0x150a61ec00d000e 0x186a61fc279076a) (w 0x111c4214c4183fa 0x15ac3704c439106 0x5540ab85cc988b 0x28ee10d8a3a82ab))) (q (q (w 0xd2e0a8834b0861 0x48a623c2411739 0x2ea44404c499242 0x183a625c88310fa) (w 0x1c22307c3470282 0x1b12626c1c7039a 0x28340564c4f83e6 0x2222056c8a900fe)) (q (w 0x21f2628c5bf0b72 0x1c2a629c80d0436 0x1df2585cc4d1616 0x2e943714c4d8126) (w 0x1f8a62bc03118ab 0x7143b14b6f96de 0x3400387a898b3 0x99c5b64c5b8022)))) (q (q (q (w 0x31760e681cb0e0e 0x317e0e581c70e59 0x317c39781d10ea1 0x21964328c3c98c3) (w 0x1c1a61ec83f18b5 0x12541cb87290822 0x2e741634c5b8926 0x319638f8a7e98c7)) (q (w 0x2edc39681d50e11 0x1d3c208888e976f 0x124c223807e98cf 0x2040d8407f892e) (w 0x222422d876c98d3 0x316c2238c6698d7 0x41c634407f80fe 0x7340ea872e98cf))) (q (q (w 0x1c2c0e5870698d3 0x10143a24c6998d2 0x1d240e8876c98db 0xb2a638c9cf18df) (w 0x7cc3474c7382be 0x31d628982e08d1f 0x1bd41648311158d 0x2e2a188c16b08de)) (q (w 0x316c03f8c2b16ee 0x1bd60b4843880ff 0x220a563c3970e4d 0x2df25bbc8130436) (w 0x257a5bec69b072e 0x168c362495f8bb6 0x2e2e1ca878e8b47 0x1c7e38f82ad14fd)))))) (q (q (q (q (q (w 0x91c1364a7f839a 0x1d6c0a088009857 0x30e661c852a98ef 0x31e64fa89ef0ec1) (w 0x94263dc5050df9 0x1d9c61d48cd919a 0x31f620287489877 0x6f2118c6fb0461)) (q (w 0x31fe04a86fb82e6 0x292638cc7113b5 0x2143944c8180ae 0x11601380449907) (w 0xafa15ec0370579 0xdc16042bf806e 0xaee01b82ba8583 0x9d2374c0370dd1))) (q (q (w 0xdc46342758616 0x32165d4868e918f 0x29e228ac30f0a29 0x7cc07b4a7985d2) (w 0x298e1808a6281ef 0x18b216ac3d905a9 0x7542fc462d806e 0x1ae625e86b88bf3)) (q (w 0x23ca5d0c0371741 0x12f428848f3806e 0x2fd60f08bf48a23 0x285a307c1c50c1d) (w 0xdc05c4a17806e 0x7e0e3801e8173 0x28d24ddc1e11375 0xb9c3224a35806e)))) (q (q (q (w 0x230e46182ca8c8b 0x6aa537c03714dd 0x16d461c41ab85d6 0x3b60e780ec9873) (w 0x298a28ac3030a29 0xba45e64a638616 0x2ae601b8ab8979b 0x2912207c5bd081d)) (q (w 0xdc51d4a4585d2 0x29762db8a5c9477 0xe0259bc2eb166d 0xc3424f4c87872e) (w 0x127e4ea83c507b6 0x318a644c2431739 0x11645cc4c638246 0x2e660fb89150b52))) (q (q (w 0x322e38981d50e6d 0x2142119c2410465 0x2144634c8d8a0a 0x32460b582c8991f) (w 0x108a649c10713e9 0xe9c64ac4a5149a 0x32663e98c979386 0x13f264dc6bf0f4d)) (q (w 0x5243b94c9d86a2 0x11cc32684a0993f 0x1c640e4873c8c9b 0x7243844ca18f06) (w 0x27de4fb872e9947 0x1db2652c4090f4d 0x1eda653c78f0386 0x27c42524ca9915a))))) (q (q (q (q (w 0x118423180c91957 0x70c6514cad93e6 0x10543554ca393ee 0x2102658c4a1195f) (w 0x32040dd4cb3955e 0x260c2d44c81837e 0x15d42d149838942 0xe643164cb588e2)) (q (w 0x1da40a488408c5b 0x32e62018802996f 0x1d1213ec00104f9 0x114c60a4cbb8812) (w 0x16745c885a10b3a 0x1c6c62c87848b3b 0x324c3c54b919616 0x305640487450ed2))) (q (q (w 0x1d8a62ccca70e91 0xe9c2524c938386 0xb6409f82bc994f 0x32fe31b88c6997b) (w 0x231a1b8c45306e1 0x2b3a660c26b1662 0x22543c64cc38d22 0x1d440e7870a912b)) (q (w 0x2eca4fbcca313ee 0x214a651c4850806 0x2042662c8870806 0x2e7c3c14cb99972) (w 0x27d43b44cc79776 0x11e44c14cc98f16 0x128c34c85aa9997 0x100c3324ccd88f2)))) (q (q (q (w 0x33465b5818a999f 0x26fa669c1e70765 0x27c3e74cd582e2 0x5b40af86608f9f) (w 0x2f761168bdc99af 0x199266cc46f0875 0x150a66dc16d02e2 0x31d266ec1e103c6)) (q (w 0xd941a8468f8d1e 0xc1c28c8a5099bf 0xc341b387b694a3 0x130c262853486cf) (w 0x33860808ab88987 0x93a316c0850c59 0xef45ac4ce382ea 0x7bc6694ce5861a))) (q (q (w 0x5cc3604cd383d6 0x2fc12280748d83 0x4c407788ee99cf 0x1a8c3f148ef825a) (w 0x197a351c7f30eb2 0x6fa674c16d02e2 0x133a675c9c50242 0x26a46724ced805e)) (q (w 0x3bc138829499df 0xa564bb81bc81df 0xa7407f497792ea 0x25cc3fa4cf18276) (w 0x25ce3fd87f30eb2 0x33ce2dd85b51111 0x33d64418acf1095 0x221a64fcc9f1095))))))) (q (q (q (q (q (q (w 0x1c6267bc5b50b6e 0x33e6584894f0106 0x33ee3c187550f19 0x1e1267ec1530859) (w 0x2f16634873f178a 0x23ce0a482d911e5 0x13b456782b91345 0x176c35a86910dda)) (q (w 0x16dc01b8bcb116e 0x2b6a15cc3470a0a 0xc2423f49a391ce 0x2df424a447f860e) (w 0x31a61cb808516fb 0x1c4267fc62310a1 0x16042944d0184d6 0x14a61ca89cf18f6))) (q (q (w 0x199a681c3a30949 0x2f8c3334d05812a 0x342607088d09a0f 0x214a685ccf3111d) (w 0x21400a4c8d991a 0x343e282898c9a1b 0x2e9a688c3951089 0x1a7a689c2af04ce)) (q (w 0x27aa68ac2ad04ba 0x24240d649eb868e 0x2a761838a9c9213 0x345e44085bb10f9) (w 0x346642485bb1089 0x346e5d985bd0909 0x34763c985bb0f1d 0x86c4b885bd10a1)))) (q (q (q (w 0x20ea68fc2b50dc6 0x21d2690c8490b7a 0x2f12691c8790b76 0x9ac5e24d2584c2) (w 0x33de67b8d0a9a4f 0x2162685c8cb0591 0x8a40f34c8d991a 0x314461088589a53)) (q (w 0x2eb60e68bac9843 0xb1a628c9b70565 0x1ac43c647b38f66 0xd1c36d842a8d63) (w 0x34ae0a386008db7 0x16e44428ba91119 0x15ec43b4d2d8b7e 0x34c61578b429a5f))) (q (q (w 0x98c05d4d3384d2 0x2f04612877a9a6b 0x16c448383f29a6f 0x23ce22988f2920f) (w 0x202269cc5791a5d 0x1d6a69dc76905b2 0x63e400880b031e 0x26a269ec9050c15)) (q (w 0x34f4473826903f2 0x15ec42e858f055e 0x6b44f78bbc8b1f 0x27be6138c2c90bb) (w 0x2ef643285b70f89 0x20c0d84c27855e 0x1dbc2e18846985b 0x23a269ec45b088e))))) (q (q (q (q (w 0x1e4269fc3470436 0x24c1c14d418126 0x351609f81ae9a87 0x6c26a3c2411685) (w 0x352604088bd917a 0x25826a5c395092d 0x25826a6c3cb01a6 0x1972062c3d5018a)) (q (w 0x2a041eac1bb02b6 0x25432e41b7836e 0x3ec1e240958132 0x16f420186f881f7) (w 0x2586697888a8df3 0x11040cf4d4f8df2 0x14c5638c571a9e 0x2f8c0c5815d013e))) (q (q (w 0x46c08c865c9a9f 0x354e5f782b29aa3 0x34f444682671712 0x75439388690882) (w 0x273c4424d3d8e96 0xdc2458a2f04d6 0x34f40de815f101e 0x75439380950cba)) (q (w 0x34f66a78d510e96 0x6f405bc0b70331 0x1c9c69e80d701be 0x353c6a8874b03aa) (w 0x353e1568b429a7b 0x355e3938d5584ce 0x7440e98d598e96 0x6ca69ecd3d0ede)))) (q (q (q (w 0x7346ac4d5b8126 0x34f669e87910396 0x1e446acc1cd1aad 0x21fa6aecd3d0376) (w 0x14ac1a18211163e 0x1af46438251118e 0x16cc2ed86710c6e 0x9a42de8885116e)) (q (w 0x2b1c1588d4f1116 0x1c9c05080370fba 0x57c0db865d101e 0x6fc02b807702b6) (w 0x1dbc0e98d56836f 0x35746ac8791036e 0x2540df41b79a7a 0x1dbc6abc1bb02b6))) (q (q (w 0x7540e887910e4e 0x34f40db874b0396 0x25406b80b6836f 0xebc09741b5836a) (w 0x135426983f3007a 0x257c2fe868504ee 0xa3c2dd88b71176 0x9ac1598409110a)) (q (w 0x2e2401b87f71116 0x211c32e880f002e 0x6d42e189c515da 0x17842f78d570202) (w 0x76c5f1861704ce 0x1d2c0db88690f22 0x2fa097c0ab0302 0x6d624d8195832a)))))) (q (q (q (q (q (w 0x2f625180bd0341 0x6d656d833f0369 0x128c06483e30179 0x20c40db88550c3a) (w 0x215430e81b510d2 0x2f64348831036e 0x3240dac3e30339 0x21a4418861d0946)) (q (w 0x18020edc1b710aa 0x6cc00b815302a2 0x22ec07585d70cba 0x24c1478297116e) (w 0x65c13087dd1686 0x211c1e080bf00de 0x2b6c2398467067e 0x256c05e81db0936))) (q (q (w 0x16ec3fb80a90d12 0x4bc08381a3105e 0x18744d6888b0e96 0x20c40db8855141e) (w 0x9ac442406f90d2 0x6ca037c06f0153 0x22dc05b85d7027a 0x1d2c0838b43053a)) (q (w 0x1bc03b812f0d12 0x9ac44285bb12b6 0x283c30e89ad1116 0x21a441881b710aa) (w 0x2de45c81b280df 0x2774348868d085d 0x203c00b8037116e 0x6f4576865d027a)))) (q (q (q (w 0x26dc07b8b6b19a2 0x211c3de88670566 0x33cc56d832108ce 0x2fec44584790a4e) (w 0x128c22088691062 0x1bc39381c90f22 0x2f60db88550e96 0x2152075c25d1a61)) (q (w 0xcdc29381b7192e 0x21fa083c06f017a 0x3f45c1412f89fa 0x104c1b6819f02b6) (w 0x6dc42a82af135a 0x107c3a581c90f22 0x1c9c4348831017a 0xaa205ec10700de))) (q (q (w 0xf8c02a40fd97ea 0x20c443486ab1386 0x2f44428d3304d2 0x41e03781b710aa) (w 0x94c2d0823b1881 0x257c31b86ed04a2 0x219c61485b30bb6 0x140c17385b50f7a)) (q (w 0xa3c13187dd0a6a 0xc8419e87f71686 0x126c23c8adb111a 0x9a444581070882) (w 0xfe405e88851a66 0x6dc42a883110d2 0x28e412840bd80de 0x76e61481078702))))) (q (q (q (q (w 0x2ccc26a8a4b1361 0xc843de882f0a56 0x16dc418886915b6 0x3ac4458479111a) (w 0x269c43f81db0176 0x19c431b86bd0dba 0x1c9c45b85b30bb6 0x215423c888d0b6e)) (q (w 0xc440740eb836e 0x2214075833d806e 0x11e44d1838712a6 0x1bc05e84a1094a) (w 0x6dc42a883110d2 0x15ec301406f8e96 0x176c35e89a710fe 0x254c1cf8387067a))) (q (q (w 0x128423085950a4e 0x73c39388310192 0x21a43a5806f0ede 0x10ba05ec1b710aa) (w 0x2a3c346859d0306 0xfcc14983170636 0x28644d883f515a6 0x20bc43384090212)) (q (w 0x211c2ca876f0f7a 0x1b7445b86910d0a 0x1fdc19e85db0dda 0x110423080bd1116) (w 0x20c406483c70942 0x1bc3b781cf0e4e 0x21a40db88550e96 0x158c51f852a817b)))) (q (q (q (w 0x229435e84d509a6 0x1ef441785db12be 0xfe4209888b067a 0xe1c06483c7017a) (w 0x6dc42a883110d2 0x1bc3b781cf0e4e 0xe2c29540bd8e96 0x168416e81ed0c7e)) (q (w 0x134c2b18561147e 0x229435e86ed09aa 0x222c19e85db12be 0x3ae3de882f10ce) (w 0x1a343458147085d 0xfd41f983170636 0x42445b86850d22 0x118c42387f7067a))) (q (q (w 0x110407589ad06aa 0x2f425284a307f2 0x1ef4433883110d2 0x1d2c3b781b710aa) (w 0x52469540bd80de 0xfcc18d868d085e 0x1a14348829307ea 0x42450c88b7114a)) (q (w 0xc8442387f7067a 0x110447f84651116 0x12942518abd07f2 0x20bc433883110d2) (w 0x1d2c0db88550f7a 0xd82075c06f0ede 0x19c1a484510a1e 0x170430f82ff0776)))))))))) (q (q (q (q (q (w 0x1b5c18d80d50cea 0x15941fa83f30daa 0x1a1426a84d30526 0x22dc2ed895f114a) (w 0x1fdc19e81091432 0x12841fc84131116 0xe1c06483c708e2 0x219c418886901d6)) (q (w 0x6dc42a87bd105e 0x1bc3b781cf0e4e 0x19e05e888d0e96 0x16dc4458c0d1119) (w 0x215441888690b76 0x73c3938067036e 0x2a43a5806f0ede 0x1bc3b781cf0e4e))) (q (q (w 0x9a46a740678e96 0x4ea05ec06700df 0x4ba06ac4a1128e 0x260c442888d14ba) (w 0x35420a841f115a 0x20c44348387008a 0x6ec158861103e6 0x6fc0338241048e)) (q (w 0x11605e81b710aa 0xf3426a84d311f9 0x2774446895f114a 0x110447f8355108e) (w 0x128c1fc89f11352 0x4f402284a511ba 0x219c41888690376 0x6dc42a87bd105e)))) (q (q (q (w 0x222c2dd86110472 0x2f444280670562 0x7cc3e48aac808b 0x203c0b8813481d7) (w 0x1f740ff81fd1376 0x22344d3887f1366 0x1af415481fb01d6 0x22ec2d985db0c96)) (q (w 0x4dc02384a5070e 0x16ec02281011aa2 0x184415887f71116 0x6dc42a882f10ce) (w 0x8e405e888500ce 0x1dba022c0671a9e 0x99c5c18727038a 0x20c443489f11a9e))) (q (q (w 0x19c09c81b710aa 0x76a075c0450f22 0x16cc43f86710c6e 0x332c4468a5d116e) (w 0x1f7439381c50ede 0xe1c123825d04ce 0x222c2dd80eb094a 0x184415882ad1a9e)) (q (w 0x221403381b710aa 0x1160228791017a 0x222a033c21b142d 0x13f205ec5bd1a5a) (w 0x19a44d340eb9186 0x4de1cb8b7c825f 0x15644d841b78b62 0xd861da89dc83b7))))) (q (q (q (w 0x1a2a1cfc3b50861 0x26a4250421f843e 0x11865ba88928783 0x8f611f823d057d) (w 0x1162239c4650d91 0x9e4483445988ea 0x143e06484a28937 0x2afa2cec4790941)) (q (w 0x3fc09d45e19a06 0x17be4738abe81ff 0x52301c8c11051 0x6ba30bc00f0026) (w 0x2e4404461f8102 0x10b61da842c8cd3 0x1b5663c885d1001 0x80e28988c10405))) (q (w 0x1b5e27b8363023d 0x282a42ec68507ed 0xd2c61b45418a82 0x24d4227844b0862) (w 0x282c3aa831b062e 0x1a5c3470d86 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,125356406571143),(6,125356406571147),(8,125356406571155),(10,657604719695413264),(15,2535548817783202240660741470543901),(22,11678310543),(24,1531967),(27,516155),(28,120406858768467),(34,16241279009),(36,98416962224275),(38,1012735900393173226457181380626),(42,8117486221324723585168),(44,102814673133707),(48,8966180598543021457582),(50,16616688715103144019930474951534026758),(51,4722848400468722704410),(52,981886983818403975),(55,133057081450610),(61,11744714806),(63,7140032177226632102037444595818528),(67,122406174417886809864421391),(70,132506252443793),(74,8928940284290255675506),(83,95668115996815),(84,133050638680176),(86,623968933220035436399846473760),(90,119860794843274),(91,4722645723090717425678),(92,11142887389281170874382),(93,11677450286),(94,133049564938337),(97,95118293155988),(98,16617236399593237087901235419493253126),(100,8412728724089973784721),(103,103375628089504463544025158),(106,68010047157495888950247560),(108,8117522254519789093004),(117,71335294322376098192801948),(118,3166841946425577600608726120151796729356886022),(119,1032477053826651004975223906329),(120,983094),(123,815238954265763984),(125,599229175487981102918083428492),(126,51509613241052680954902668067817742358),(127,534854176681254366302696521864),(131,827035228849936520823271972878),(143,1062978719844090060),(145,125356406628524),(149,15772459226),(151,4612194984014522171406),(154,129205167038618),(155,38689205310390283039547406),(170,122407096840672632358789126),(172,1825580289944514897476308764278790),(189,878304192523108507),(190,981871590655615111),(197,87421711663243),(198,96217939026059),(199,38884340902563231462195374441707593742),(200,9335079445721830146201),(202,66800826086393288456257672),(213,6288294709540321106910483858055195),(218,990911229328597146),(219,29319845659865329233436686),(220,716158662683549838),(237,13872528072909484089369),(242,125356406595726),(243,873792345753075846),(244,873796743799586950),(245,124804368777350),(246,14905419600110310195234),(247,873793445264703622),(248,873797843311214726),(252,13087703212),(256,1324083581899038726),(257,9335137998015148204232),(259,11678310534),(260,15436406918),(263,1950115816007843848),(267,2170465435547780508135207559380998),(270,13872528070710057959509),(271,17780452909913790132056418558895472646),(273,1139539913509036205),(275,1090000314990756013),(280,837765199746654367),(281,128654538793098),(282,8633913992245169733770),(283,1053944579064422538),(286,1414190210337841178),(294,576494840318345254),(295,106665178554522),(314,9298244509318174744777),(318,1338782651207984607975840436797446),(319,11289920813158069854226),(320,11289920815357093109778),(323,133603213394067),(324,102266662445202),(325,133053390684339),(326,133052988022930),(330,1058470167917576331),(338,1396179110363324454),(348,4612194984015327617083),(349,1414163272303001642),(350,1414163272303001626),(351,1414163272302936090),(352,1414162721943142426),(362,1080987619922960528),(368,8707921672960638042284),(369,96217938968721),(370,10551947470165694996494),(383,14794739153262386675778),(392,1139543761330069661),(399,13423403142),(408,127243279833567804797796360),(412,136355549880529),(414,16241279039),(421,21270183498708505335502403801304023071),(424,119860459298954),(425,128656887865482),(429,4237315833064222388369022851401518292576829506),(430,12765583798204147130397),(432,4722884447410435112986),(435,1090001416717295821),(436,131956429430928),(440,114852565094406981922807837),(463,1558308699096301594),(468,4722848418062922137614),(469,139104597450987),(473,9298240006267967209642),(477,12470512453668838203410),(480,8412728727938734293186),(481,119860996235410),(482,133055135768722),(490,73145878858448118838509682),(494,1139542659670909103),(495,995412625906122888),(499,133603213615258),(519,1585333595798052896),(523,9187505488733100589209),(527,1026942225639678146),(534,1558308699163549722),(556,139104395993293),(560,16241877162),(565,990891434361176217),(569,76473487368722993284546764),(575,1135030266232520905),(577,1135030266232520860),(578,136351522848888),(588,37783396497493884456345617),(589,38992100830070595226361878),(591,8929278094395086880906),(597,23757406307),(598,23757471843),(600,132501754593296),(601,2040035),(602,16242262243),(609,16175112400),(620,30226503171627699784663050),(621,1121528814205984976),(623,74962293209726508034818248),(624,136355549880520),(627,63145347830456800377835441619514777626),(628,2515266406971510306941989988876316),(629,4612194984015730008106),(639,1062978719843696715),(647,8412728728488221622417),(648,277331515939561726010775109666),(650,8892389116998885998797),(656,1080994218401956012),(657,139102986576077),(658,1135039063399170220),(660,316950433453541338961872126014),(672,4722888963653842223154),(675,139104530301107),(678,1139544311085883549),(686,67133518578307852735235195221399896098),(690,13724936101522781667380),(692,1139544312227045589),(696,14161502355),(697,1117027414004564148),(698,1117027414004367540),(699,138555110105300),(711,136905372737755),(712,76473745654662473696542925),(718,139103322177693),(721,139104597442794),(729,28992077886),(736,14351864145614343323654),(737,120407194837134),(738,14499438098204019736582),(739,22951780374),(740,14315123789751604543522),(741,2312442300355490579888528234397714),(742,14942159955973048975366),(743,15089733908562725388294),(744,1139543212648308937),(745,37783396492987540009639996),(746,3481969),(747,3514655),(748,3547451),(749,27717009470),(752,9335079445721628819601),(753,2203913),(754,3481873),(755,3514641),(756,3547409),(758,3219733),(759,9335137994166656237762),(761,3318037),(764,4464580493529500033041),(765,102816283811987),(766,3514649),(767,3547417),(768,282270278373146871828672757766),(769,15839289450),(770,3514653),(771,1666395641519816795),(772,3383583),(773,9187564041576979857602),(775,34156102417206701061283857),(776,1253439),(777,3547423),(779,107212048482320),(780,3318049),(781,277330306792363168098576302114),(782,8412728726287990104209),(783,86440483710397902728937489),(784,3187043),(785,4722848418613416149018),(786,96217939001483),(787,3219795),(789,27112849507),(790,4612194984013112664081),(793,576494840318312462),(795,3547439),(796,3186995),(798,871585959133831136442225270816),(799,14942313105852063088706),(800,3383607),(802,16624574905800796888285198),(805,3547447),(806,123709353599116),(807,576493741612089370),(809,16242229475),(811,711649014735487006),(812,126453636219014),(813,34458075653734221088358466),(814,1089951383434608754),(815,1080944184179867760),(816,702641815480746012),(817,15052993570294320398402),(818,1116972981198831736),(819,1053922586415644778),(820,11142887389289693700110),(823,2810159),(824,3514703),(826,3187027),(827,15705358563),(830,3383639),(832,3449175),(834,3514711),(836,516127),(837,247615513981974117185715519494),(838,30226503171627150095958022),(839,626472622208528154501192302766),(840,3514715),(842,139104396075228),(844,15906717905),(846,9298276038910189863029),(847,15235186860),(848,136355549880545),(849,777497073694557694128294322202),(851,4612122917624927993888),(853,8892357587952868163778),(854,16980344984),(855,1089950282312196177),(856,1053962170175938590),(857,3984978645767281827854),(858,3481963),(859,114852565094406983399596124),(860,277331515939597768003812868140),(861,14942407690241203339330),(863,15100256345),(864,1058466873409265803),(865,38688983904425404801728543),(866,1139544862251368620),(867,9150566931049000927325),(868,8929278094949205311692),(869,3416435),(870,3449203),(874,708167595791297905581151739926),(875,1062978719844090065),(877,3948017612972844777486),(880,76473487400253688167137481),(881,12483674158),(884,11585118278274758623261),(885,1288059732145463310),(887,4612231017210392854588),(888,15101198429),(889,12550840474),(890,8117553796212875042955),(891,990912325216346195),(892,544988887400448062),(893,120407194714251),(894,4722929496601989447742),(895,28186771518),(896,28455206974),(897,576509135513174038),(898,1558304301049856026),(902,23287824446),(903,4722875442960026550304),(911,94568268824592),(920,684627416971264024),(921,9003105606939358675099),(938,4722848418613416312894),(939,128657558593683),(955,9298240006267967611082),(971,120960977551443),(972,38690238436154151035953181),(974,80273610948662),(976,14315123807345938333762),(978,1053937981860438171),(979,563016481593032766),(980,981864992377716826),(982,1008886590141939808),(985,8043622687134822138002),(987,1089992070801293514),(989,1094495670428213395),(991,576522881958805566),(992,1139539913509396685),(994,138550546104444),(996,1139547061408850093),(998,13355929156955920621615),(999,102816082550923),(1001,1135030815786868892),(1002,102816082509967),(1003,73450951463264434129682626),(1004,139104530301109),(1007,716157013348991110),(1008,139104328958133),(1070,235850747658262),(1074,131953476337776),(1080,8929206002164486258781),(1096,1504264404458881094),(1097,133053457793194),(1098,91282533294896197566447630),(1099,12550815771),(1100,3449209),(1101,38690090862204860565749792),(1102,1116961434917298230),(1103,1035947773545144347),(1104,2596388616234354967852985130106902),(1105,15101263953),(1106,576527280542253118),(1107,4722803382616404246560),(1108,4722803380417380991008),(1109,25301090366),(1110,1026940026280878283),(1111,8264979077780931534899),(1112,24764219454),(1113,1058448728514674830),(1114,8855419025868775497821),(1115,28723642430),(1116,19261292606),(1117,576494840855281686),(1118,18740084387138459521957902),(1119,9298140884736309698590),(1120,15839617219),(1122,1139472834641985598),(1123,1360145915297783822),(1124,247725469443809294),(1125,8965991420966902775942),(1126,18740084387138459521990670),(1127,10551974489564368805902),(1128,12483715218),(1129,136901748490410),(1130,1139543212648366288),(1131,8412728728488691384474),(1132,1139543212648317130),(1133,139100771680409),(1134,123709018415257),(1135,76168193357941247314985006),(1136,5866722219609307922478),(1137,3514721),(1138,3481935),(1139,132506252411081),(1140,2951812352253968597006),(1141,3449143),(1142,12483543103),(1143,25577393810344079191474193376373097957513098346513),(1144,120410080764051),(1145,4612095886679368613917),(1146,3416379),(1147,2028466290842526524897292789669894),(1148,1134987379708313724),(1149,837749804301860922),(1151,9335079445721964413122),(1152,16980345005),(1153,3481903),(1154,14765744323),(1155,4759656332867941056534),(1156,18740379517029240365334550),(1157,16980418780),(1158,3246942239185514520602),(1159,37783396492986988576038937),(1160,2547999),(1161,2810191),(1162,9335079443522806939842),(1163,136345952133174),(1164,136354474958902),(1165,2892119),(1166,3416445),(1167,102815881175164),(1168,2072805),(1169,87421510426771),(1170,102815008759955),(1171,986391133402873998),(1172,842260551895662682),(1173,788217356300238987),(1174,1135030266030686301),(1175,1294399),(1176,3383631),(1177,8302030243594234626102),(1178,3416411),(1179,2842967),(1180,1544785255830536218),(1181,1134993976173994014),(1182,138555109933185),(1183,1117015863494451230),(1184,136355549806721),(1185,136354475286582),(1186,1116994972370542650),(1188,8265123215508995563547),(1189,136354878718081),(1190,1035930179481075739),(1191,4722645723640808783886),(1192,136349643120694),(1193,138554573168849),(1194,2007192),(1195,990912328102273181),(1196,247613398103512853256054390794),(1197,16644415640),(1198,34760011924690156705234966),(1199,576527279736946750),(1200,16241328242),(1201,2028404384168011861222355525255174),(1202,1693419988130209817),(1203,9298275992726473170974),(1204,13651153631026661179442),(1205,8265127720761850642528),(1206,986391134678106271),(1207,1035924132972388494),(1208,9150639005139001606187),(1209,5111761502066994175337067939487770),(1210,129207784136843),(1211,129207784169611),(1212,1139543212648317098),(1213,16980344949),(1214,1139544862318485724),(1215,13651108582383788974135),(1216,2039862),(1218,139102986346675),(1219,16979501149),(1220,1288059732145463322),(1221,8633913992245169840270),(1222,13355929156955450859567),(1223,3416427),(1224,16980476085),(1225,1990710),(1226,4722848401019082522671),(1227,1085497268072218825),(1228,120409073991839),(1229,136354475475033),(1230,14698438810),(1231,10671538203),(1232,1396207697866973206),(1234,1058466323049701515),(1235,1657393389933256784),(1236,8412728729038447247554),(1237,9039931536143424225474),(1238,9187505493132019597506),(1239,123709823754443),(1240,1693423836756607001),(1241,1058442130840871051),(1242,1914089222441615402),(1243,131953543463056),(1244,381132868086438622483239765877504878977034),(1245,2028404386284037923462673126735878),(1246,8892357587952331268290),(1247,87421510361227),(1248,15101264077),(1249,136354543018136),(1250,10671513742),(1251,15101296841),(1252,139104060383445),(1253,131955691233424),(1254,14564253830),(1255,508960090381549630),(1256,139104597319899),(1257,1062978718232625206),(1258,1053962723422060682),(1259,123709823754385),(1260,1657391190909780009),(1261,4722803382616941117472),(1262,4722780864068645797914),(1263,12765709907790410276893),(1264,84628054184646193696653329),(1265,247615514018863101733507317766),(1266,8634067138824709439682),(1267,1135035757280059467),(1268,120409074057375),(1269,13356005721448725102683),(1270,38689205292379185615208470),(1271,68916815340722098231558300),(1272,8412728726838417309849),(1273,8412728728487013326993),(1274,10551803340134145040406),(1275,711654513233231905),(1276,12765709902292852490266),(1277,316941969902793790644325449754),(1278,4722888963654916128830),(1279,1585329197751697440),(1280,4722645723640808816662),(1281,1292567181607190550),(1282,4722645723640808783889),(1283,1657386792527921249),(1284,122408351372412926619615298),(1285,27918336062),(1286,38690238350584107506073629),(1287,123708816728209),(1288,576509135513116703),(1289,15200693646216236204092),(1290,76473450479740094625972418),(1291,576493191252230170),(1292,576494840855281689),(1293,1540414696908734471),(1294,1053965468308422745),(1295,8670987648018593210506),(1296,10670530583),(1297,1067482319538315442),(1298,15101296721),(1299,15101296729),(1300,91819892392071),(1301,15975159621249294188566),(1302,10603716638),(1303,1089994265327452249),(1304,2515308503280075497729613917339700),(1305,129205166907531),(1306,576493741612023834),(1307,1139547611231781084),(1308,129758143275051),(1309,94904624852840169098043423),(1310,1058469622188753101),(1311,2535581007851665260734022372622370),(1312,12765561280205473407007),(1313,12618117945200270843926),(1314,170427993702431),(1315,1058470170803527855),(1316,73148424815413553761296596),(1317,2535600817311215543840439949131810),(1318,15101239504),(1319,102816283877533),(1320,76473561160204537420161218),(1321,10671538315),(1322,4722645723640808816657),(1323,10551816850933027127313),(1324,10671538191),(1325,1094504467595583690),(1326,563012083009585214),(1327,990912328639324365),(1328,34760011924690156705234969),(1329,132506252288153),(1330,9335079443521531822237),(1331,626470506330048875623198916802),(1332,4722911482201734832153),(1333,70730278001255868624634050),(1334,8670951592830543413382),(1335,7708172398800220013494626989596701),(1336,102266662387770),(1337,2028466290842526524908838265741318),(1338,76171292834334579537576138),(1339,1540284404378034201),(1340,10551785325185745502233),(1341,247615514018863101183751503878),(1342,30226503176130749656219666),(1343,6346369091270420471839),(1344,87421443252359),(1345,8670987639222433071242),(1346,120960976511003),(1347,4722884429816101527578),(1348,12765709898993713274909),(1349,76473229087284363116740802),(1350,12549775387),(1351,2535600816102142132265419658395682),(1352,13652185023511050141746),(1353,9335169526511544565977),(1354,1090000317541212365),(1355,183624683593798),(1356,8412728728487684751513),(1357,14020088512500852293692),(1358,1008927827197239452),(1359,93696068076206600116166678),(1360,76473708765688922161709228),(1361,102814606041212),(1362,136354476007629),(1363,10551947470167238508575),(1364,12987084355170791456800),(1365,4243192539750364233750),(1367,1540294300586934294),(1368,1540294300586934342),(1369,616567287988934789903635005634),(1370,1135039063265132714),(1371,12765561280206010277917),(1372,1396179110363324438),(1373,716158662817660982),(1374,9335174022963675136194),(1376,2029367045683685826574),(1377,1058448728716075162),(1378,139104530170037),(1379,1089950282312065105),(1380,139103322202320),(1381,1094503917571096746),(1382,114852675792881974466011165),(1383,1558304301117038618),(1384,131951059804241),(1385,1855549574514278488),(1386,5866744739803985289270),(1387,123615100291544634567647238),(1388,122407096840658888262115334),(1389,8412728729037172129949),(1390,986403780672577695),(1391,12081004598),(1392,139104060448981),(1393,13651153631026661310546),(1394,120409073991837),(1395,129205167055002),(1396,132503232036894),(1397,616566986015765833424005963970),(1398,102815008792718),(1399,1630361895557619754),(1400,74962403921718345498902706),(1401,15704408170),(1402,102815008735379),(1403,133603213615274),(1404,842260551895662646),(1405,1058470171877130378),(1406,127008626122806),(1407,109411608748178),(1408,12550750355),(1409,933942),(1410,124807120519338),(1411,11543978038),(1412,38688983814345163366719510),(1413,711654512695975969),(1414,11585118260682304167978),(1415,134706416214162),(1416,136900741677086),(1417,1950092726666346510),(1418,873796744135131270),(1419,102816082509963),(1420,8634085135073625366571),(1421,32644945066127222001451022),(1422,13651113095329869160503),(1423,129206173646957),(1424,129204025663563),(1425,29922832695026112912244742),(1426,1360121175480778769),(1427,1139531115805270173),(1428,10201784459),(1429,133055739748498),(1430,67705712652168439335567456),(1431,127004197142558),(1432,86871082655759),(1433,1657395039200673809),(1434,10603716655),(1435,576486592974413846),(1436,1008885488952279121),(1437,1540279456575709215),(1438,106390195055573522660458525),(1439,1504264404458881038),(1440,133052651946000),(1441,133052987965554),(1442,125356406595719),(1443,8412589094907325833362),(1444,102266662387775),(1445,837765747757408319),(1446,96217938968711),(1447,96217938993287),(1448,119859250413631),(1449,120407194804371),(1450,3394610781114079592462),(1451,136904902541418),(1452,1053963273782313164),(1453,10201063448),(1454,102815747006603),(1455,98967590518814),(1456,7158178967197911695494),(1457,7158178969947227742342),(1458,16174710838),(1459,131947905556534),(1460,1139547061408858292),(1461,7158151948349799022735),(1462,98967590469656),(1463,837755296222011419),(1464,6862977020473640075402),(1465,788217356300238983),(1466,12550840490),(1467,9298212957725321977899),(1468,128654941454442),(1469,11744968758),(1471,1504261105521393678),(1472,12080783414),(1473,123708816728212),(1474,102266325909520),(1475,8412728727937257545882),(1476,136904499888263),(1477,1080950778497736734),(1478,133053457580178),(1479,123156980039743),(1480,1008893188419747873),(1481,594280135930690277016824299692),(1482,9298172442927037055132),(1483,10551816859179431485462),(1484,9335137989217176010933),(1485,716156463526002742),(1486,125356406571179),(1487,981870484633411611),(1488,86446239585456102966550542),(1489,1008926170479853643),(1490,12482764847),(1491,15436513452),(1492,16980582641),(1493,1053944571010342955),(1494,36573585126067982532075537),(1495,67707889381477186628796509),(1496,68917036841262571194646621),(1497,123157383315552),(1498,47153494062834282639663137),(1499,702645114417979425),(1500,4464548963385447268384),(1501,711654509138894875),(1502,1135039059573702785),(1503,837756402310529047),(1504,10200801303),(1505,12323478933583933390862),(1506,1008893188151312417),(1507,837719562094108699),(1508,1630433370859986986),(1509,233104854622267),(1510,170427993604127),(1511,1008893184392421391),(1512,87421510344839),(1513,109412398870107956040917039),(1514,1117027412326547608),(1515,563012083009437713),(1516,27112915043),(1517,106665178554525),(1518,1058470171944280203),(1519,87421711753363),(1520,96217939001489),(1521,87421711687819),(1522,117570471193471488694116358),(1523,27717009467),(1524,4722875442959758114848),(1525,8412728714190879137937),(1526,24846642980786600741069597676401655965239625236486),(1527,16980345013),(1528,109420847483397865002721327),(1529,174245343079359018887799839951105105870879),(1530,247607957310063223079140941863),(1531,75264524628598617919791298),(1532,9187505493131415617730),(1533,9187505493131415535773),(1534,15101198425),(1535,15772237997),(1536,4722848421910810181674),(1537,123709756670109),(1538,10551947470166701637663),(1539,9335119983615363580048),(1540,9187505493132220924098),(1541,9187505493132220842129),(1542,9335174022963675021457),(1543,75264524628598619060584605),(1544,123708548259985),(1545,120407194837142),(1546,86446682442476294964969504),(1547,1360121175480811537),(1548,13651153631026661253170),(1549,76170369853035321898745888),(1550,9298276025712023183453),(1551,106394622792077815088644128),(1552,138554573062273),(1553,86865042857999),(1554,86871619592215),(1555,1135044011402559617),(1556,1089950282311655439),(1557,131957301559440),(1558,10551816850933027094545),(1559,10604134430),(1560,1693423836756484184),(1561,1053921483749416976),(1562,119852807479319),(1564,7464236255727811446930857741680674),(1565,98967590502428),(1566,119858848432218),(1567,13651108582384392953911),(1569,9298212975316300472413),(1570,626471715477242924437071274165),(1571,15302295723),(1572,139100301975724),(1573,1053910490579599466),(1574,837756396002205711),(1575,1139544862251368629),(1576,1117024660661403792),(1577,8855491099955487432747),(1578,12483674175),(1579,1425471),(1580,8855148809893817745441),(1581,871584746666182607667114770464),(1582,810731502320230431),(1583,702645111263338527),(1584,711654513232846881),(1585,125356876398764),(1586,98967590404112),(1587,86440483710397902728929297),(1588,38689205310390284046303249),(1589,9298239962829606887517),(1590,126454038536281),(1591,8855139800492855271457),(1592,594258372572334214981888966718),(1593,102815747006621),(1594,76473450479738993033724076),(1595,8043618171433854951451),(1597,38690238436166247341850686),(1598,1080947480969617497),(1599,120407194738827),(1600,783713756404383878),(1601,1116971880478531599),(1602,139104463233197),(1603,1504255606821888014),(1604,130307430187179),(1605,6862873421734660751393),(1606,9298240005718076661856),(1607,1360145915297783825),(1608,120409074057373),(1609,8264843959342521901081),(1610,1117016416606290072),(1611,9150666048178987663504),(1612,623996742056098350711971184784),(1613,8301597849650891300926),(1614,8707921668563799457930),(1615,9298140883638609731611),(1616,8043492068451037167649),(1617,1117015864971198553),(1618,563016481592819737),(1619,8855450584057690783888),(1620,73148424792895005734371537),(1621,8412728721890614984857),(1622,8412728727937257513105),(1623,72846193360509896333213849),(1624,8892357587952868016281),(1625,12618608894186114187286),(1626,626472622208523650351742296244),(1627,1035947771532107803),(1628,1117015865373171770),(1629,126454038732889),(1630,11585118260681968443421),(1631,1950117466483318798),(1632,11142918874899365191727),(1633,1932103070188789786),(1634,1117024664016519257),(1635,981871590654828571),(1636,86446682316374399376424982),(1637,9335169527060628930717),(1638,139103926231197),(1639,9150242661980829392985),(1641,76171182131329593450250374),(1642,102815008694411),(1643,6899798441129537486876),(1644,1139531116342124698),(1645,9150427321111833264248),(1646,203417369329699),(1647,121510666264714),(1648,1396198905330753591),(1649,120409543893151),(1650,1094503367077224661),(1651,62871669594184056575180936),(1652,8855279415932480438384),(1653,87421376118918),(1654,8560329705973257265287),(1655,601709589665870997346227650754),(1656,65289816381322892860866696),(1658,104581381609640741120475162),(1659,138555110064257),(1660,539785383180577664990590525462),(1661,579421830672474604570371670046),(1662,12765561280206010277919),(1663,579423642954255266904088756250),(1664,16173678608),(1665,123709555286161),(1666,70728027169676516144496746),(1667,70728027219216661935603818),(1668,12483715223),(1669,8965991420965225054342),(1670,5387097863744825712655),(1671,109412398870107955571154991),(1672,1080983763846643793),(1673,16711991441),(1674,15235145881),(1675,1117024664687747178),(1676,1117024663614005338),(1677,1117015864971198593),(1678,1117024659587473438),(1679,74962034901235487602073643),(1680,1117015867520983130),(1681,136355549855873),(1682,1008902534402867233),(1683,1085490666103046177),(1684,7158178969948368552070),(1687,16712089714),(1688,136905439412338),(1690,16173744174),(1691,10604445719),(1692,2039922),(1693,1035930179346604093),(1695,32342123342434804571693070),(1696,1089957978893049871),(1697,1504246260704862239),(1698,86440483764441098257408014),(1699,133052987957362),(1700,18740084387138459521957905),(1701,12987084350772745011232),(1702,16617236416925606785221221818539524102),(1703,133052450938994),(1704,8928940288138948984946),(1705,139104865714328),(1706,133051175805042),(1707,8928940290337905188978),(1709,10551816859179364335638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577046,get4 s2577046 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577046 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x230e25f84b913f9 0x13be0ef81e309dd 0x1b0c46182ef0695 0x282c4c784ef076a) (w 0xdec1fb434b868e 0x194a1bdc4310366 0xd1c09744ef899a 0x1b0e4da8700825f)) (q (w 0x230e5318adb1961 0x3fa47ec4470925 0x6ba07fc309066e 0x176c50943378126) (w 0x29724a3c5050b6e 0x304447f4983872a 0x84423049a393e6 0x11841218b68936b))) (q (q (w 0x284e1578c468487 0x1182556c57d08c1 0x11242174abf988e 0x7cc2b686c496d3) (w 0x2df609e842e8adb 0x2dd437985130f49 0xd1c3614c379322 0x3fe19d80fe8d87)) (q (w 0x1e9616487a5058d 0xf6c21980e70785 0xf0e22388a681cf 0x1e4a1edc3430701) (w 0xed438244339276 0x24ee3f487f30e0b 0x1c143c84c418fee 0x2ae263cc7830f1a)))) (q (q (q (w 0x1a4e349864b0226 0x11944998c4516c9 0x180c2d385ab11fe 0x1fd43f784e30a26) (w 0x26445b249338ff6 0x16ec3fa85b50ff6 0x30dc3f14c458ff2 0x1f1c38880850d66)) (q (w 0x140c5b2826304d6 0x11943f483470a3e 0x16d43fd87f31286 0x33463fc85bb0fea) (w 0x3344679c5310945 0x250c3fc85bb0fea 0x16ec2da8933188a 0x29aa499c9430ff2))) (q (q (w 0xf061e083131352 0x29ae01b80310fc5 0xfee1fd84010cc5 0x24cc3fa8ba90ff5) (w 0x12d426744018b72 0x246c55746638afa 0x229a48dc405092e 0x2da2622c5b908b6)) (q (w 0x1c346204b698292 0x3346104825a8e1b 0x15ec4ba89330e19 0x96c4b784cd0afa) (w 0x6fc09e817300ba 0x1e743f18037037a 0x2be458b470d938a 0x1c364e2879d0e1a))))) (q (q (q (q (w 0xf743f98a5d0ff5 0x2be63fa8a6b1166 0x4f416c85b71469 0x1fec23286ac9a57) (w 0x2be43f1817f1a56 0x2d14131807b0fea 0x46c017825b0422 0x1c3400280030fde)) (q (w 0x198a356c759037a 0x6fa386c31509a2 0xabc49946ad8d5a 0xe04590852a95f3) (w 0x176c33886bd1786 0x2b7c3fa8af9116e 0x964131807b04ba 0x1e740b787e900ee))) (q (q (w 0x1ab453580a1013e 0x1e662ac879880f7 0x128c4e38c070b55 0xed46208ab70882) (w 0x290a57cc7e90fee 0x1fe43fb8af9126e 0x1fea57cc149084a 0x1fdc57c83b50f32)) (q (w 0x24cc3fc87f10afa 0x15f437787f68f33 0x1fec16c8af98fe2 0x1fa446b844108ca) (w 0x29ac3f387ef0f32 0x1e663fc81bb0202 0x1e643f18259059d 0x1f9c58a809d0eb2)))) (q (q (q (w 0x1ec0dd8b9b0e6a 0x260435680a1013e 0xb3e1df89d480f7 0x2f8412e80f715bd) (w 0x6f405086250f3a 0x290c07843bf80f6 0x1bfc5c4893281e3 0x264c3fb80f10d02)) (q (w 0x1cd4080802f16e2 0x2845a787e9037e 0xefc0ae8abb02c2 0x2f6c03d8a6b0fde) (w 0x2dea03dc7e700f6 0x22dc03d87eb0b7e 0x1cd4078868514d6 0xefe2df840081e3))) (q (q (w 0x10141328be90fe9 0x2e6c3ac873503a2 0x27463f81bf0b86 0x29ac03d87eb077e) (w 0x29ac1df88a88803 0x1fac2008711072e 0x23842e146ad80f6 0x1cd43ac8b53169e)) (q (w 0x1fac12481d503a6 0x1bec3ce479980f6 0x1cd45a98b4f11c2 0x1c443cc86ad080a) (w 0x1ec3f582490802 0x1d6422483608803 0x6ea356c13d1576 0x2d3c35686251736)))))) (q (q (q (q (q (w 0x29ac03d87eb077e 0x1ab237dc4010fd2 0x4040df81bb0142 0x10043f486fb01e2) (w 0x29ac03d87eb077e 0x404171407b9606 0xefe2ac86fc81e3 0x1f6a200c3a11351)) (q (w 0x21d2356c72504c2 0x2a8237dc8850afa 0xab44f747998fc2 0x15362a683108fb7) (w 0x16ca470c285188d 0x9a44a049339456 0x32144a049938af2 0xfac4b44a2b927a))) (q (q (w 0x224a550c7a71176 0x2dc629b8abb83e6 0x213a5bdc57b109d 0x2162603c8550afa) (w 0x215c2b985a71542 0x213c401857b04f2 0x1fac0f985371126 0x91c6038a0b0d96)) (q (w 0x28aa2b9cb8f0482 0x9742b9899316f6 0x264e13c8a168ae7 0x169a515c31d099d) (w 0x15142a886771446 0x42448d45518afa 0x20044018737101e 0x25862da89609237)))) (q (q (q (w 0x2752511c2e91459 0x15c600581770ae2 0x311a550c29f1685 0x2dee0af82cb0de6) (w 0x23325c7c21111d1 0x11e425148cd8102 0x2e4e2388b929883 0x311a695c4b309f1)) (q (w 0x16c05a4d2d852e 0x105420d8a8a816b 0x2d761178b5c9a67 0x144c2d58cdf09ed) (w 0x13245334d3d96ba 0x34f4533cae10ca6 0x10405f4d3d8a26 0x48e12f81228083))) (q (q (w 0x16ca12fc5130c05 0x2f5c39046039626 0x3566439887b10ea 0x1e2c42781cb0e89) (w 0x276c01c83f29abb 0x302201cc6ff0d02 0x214a507cadb141e 0x1a146594c0998fa)) (q (w 0x3ae11780ea98fb 0x214a6afc8bf0f09 0x226a6b0cad11672 0x10444e7489b8b7a) (w 0xb9645c82e49ac7 0x25c468f85bd1005 0x347e1cc83829173 0x2da6b2c0830e21))))) (q (q (q (q (w 0xfd205bc1a31446 0x35a62028d678212 0x1cb22b3c5670b45 0x1c263a8870918ce) (w 0x319e43285bb0909 0x35ae24285b50f89 0x2232384cd450e11 0x1c245df496192c2)) (q (w 0x16f439441b18362 0x4fc46647098e36 0x5dc0bc865c919b 0x35b62018492977f) (w 0xf8625083e11491 0x3222524c4031101 0x11042494c89898a 0x35c663f86669adf))) (q (q (w 0x14526b9cb531502 0x5c466b4515861a 0x2cf62dc8b3c99af 0x23f25cbc2eb172d) (w 0xdc6a248fd8b72 0x352e2df8d4a9a8b 0xd9a528c30f14a1 0x16d40ed436786de)) (q (w 0x35d64ce8b8683b7 0x137a167c00b059d 0xdc58444df8986 0xba617489089613) (w 0x34fa077c2d101dd 0xbac6a442d1806e 0xbae17588bc9213 0x31ea45ec1f3186d)))) (q (q (q (w 0x16e45064c378b6e 0x31ee5168cfa941b 0x2eb267dc2f31a99 0x2cd45894bad872e) (w 0x3ae51980ea966b 0x23ba294c5bd0a51 0x309c67b48ef839e 0x29461818a50984f)) (q (w 0x2fa21dfc5b5077d 0x7cc1214be98b7e 0x3ae5ae80ea8487 0xbaa5aec2ad000d) (w 0x1a6c6b74d3f8126 0x2dce08d8b729a93 0x2bc657882fd0aa9 0xb242d485510e65))) (q (q (w 0x3536201889a8aa3 0x1d8a6b7c2ad188d 0x15cc5d94d778292 0x35e60ba88d68ae7) (w 0x35ee39485bb0e49 0xe741ec8a1513c9 0x2b24482890b0d56 0x21242da884a93cb)) (q (w 0x1144226863e9afb 0x1cac2da872888a3 0x31940418b5e9aff 0x20442da88129b03) (w 0x327c2da87709b07 0x2b3a64fcd7d0292 0xe1c31789350de2 0x318a6c2c2d1118e))))))) (q (q (q (q (q (q (w 0x30643c94c639242 0x32d44804d878f06 0x1dc42dd876c996b 0x20342dd88109b13) (w 0x363604287249b17 0x19826c7c25d03f1 0x1df26c8c8f9167a 0x324c39f418f831e)) (q (w 0x41445d4c6198c2 0x324e3f587850e7e 0x2e865d08c77035d 0x31de002800b0145) (w 0x229a6c9c1410eb1 0x212a6cac92f1abe 0x323436149e793ce 0x3236610883b10a2))) (q (q (w 0x365e0e68397114d 0x36660e58105129d 0xcde45b85d7066d 0x2ce61c08b3f1671) (w 0x10fa6cacd950f09 0x2f12595c43d1656 0x32242804d9b855a 0x21c44464d9d89ee)) (q (w 0x1fc4089878a90e3 0x1fc408487449b3f 0xe544064da187e6 0x36966cf83f29b47) (w 0x6f408d817303e1 0x5ac5c341f1837e 0x2fec1d18a0e9b4f 0x36ae102825a9b53)))) (q (q (q (w 0x11e42ce89c71355 0x31ec29c89ea9357 0x263c3c685b70f06 0x28b43c68c371416) (w 0x15f43c889a90882 0x23fc3ca878f0b6e 0x181a29cc7890f02 0x3ac66f87770952)) (q (w 0x1e4c4b383bf0a06 0x29bc3be86cb0882 0x1bb43c88a0b126a 0x17644d487830bb6) (w 0x1e3c2db8a2d0b66 0x1d442be88ff0f2a 0x14e43c4878115b6 0x329439740eb8af6))) (q (q (w 0x1e4c5168ae9055a 0x1dde1da8a688a73 0x1e44075857b0a71 0x1e0447f87950afa) (w 0x2ba2075c78b0f12 0x71461d4539855a 0x1c4430787f28f13 0x169a307c7f50eb2)) (q (w 0x1d6a4f5c2470b16 0x23fa5ddc1411776 0x31ee23c87670ebe 0x329640387ff11fd) (w 0x35ee13382691af5 0x2e7e5cf8bbb1001 0x2eee0f989eb0565 0x1c426d6c51f132d))))) (q (q (q (q (w 0x22dc08985d714ae 0x86c51a4daf9402 0x1b2c4bd8b1c9b63 0x36ce2dd888a92f7) (w 0x27f26dacb810e21 0x2f1c3f44db78956 0x36e60be82ca978f 0x15026ddc077016d)) (q (w 0x2a361da8361151a 0xed45578937156d 0xbf417c8500926f 0x23841654dbd8456) (w 0x2a7c1f948e18592 0x22a2320c67d0c82 0xcac0624a9f8806 0x370656d84a29b7f))) (q (q (w 0x370e3278bf51469 0x1b26e2c67116fd 0x1a4c67e406d8bc6 0x80c46a45e3876a) (w 0x1a4e22386f88407 0x33f61cb81d51151 0x2f460b08bd10b85 0x12e441e860710cd)) (q (w 0x306439544b9897e 0x213a25fc7190e52 0xfca303c8791552 0x16e4625483d8d0a) (w 0xd042704aa98b7a 0x100c3d387708683 0x157260cc7630ee2 0x161426a8a8f0522)))) (q (q (q (w 0x18fc28685590b76 0x1bbc1df86cd0a16 0x1d743a987650dfe 0x1d762ac8c370b76) (w 0x22ac2ac85bb0b0d 0x1612455c7710b76 0x12aa625c5bb09a6 0xe1c4ec85c90c42)) (q (w 0xa443a98765094a 0x1d741e4854113fa 0x1af436e850d1896 0xfe42ed86ef077e) (w 0x15642dd8c371156 0x1e9a148cc190ee2 0x326c60c450d87f2 0x2f62148c7710522))) (q (q (w 0x17265e988c7010e 0x279224dc3b50935 0x2145bf462188ca 0x157c6db475d8732) (w 0xd1c2e689e30d52 0x31b4427455f8692 0x189405088fa8ecb 0x15ec65c48ab837a)) (q (w 0x279612e8a7093b3 0x79455a8af70ca5 0x2d225e9c22b04c6 0x30661578bd984ba) (w 0x15f44074c3798ae 0x1f8c39b8809121e 0x30dc30880371022 0x1ed2625c031121f)))))) (q (q (q (q (q (w 0x31b60ef81e315de 0x89a1e1c5b90785 0x4b2113cd4f055a 0x188a64dc8ef079e) (w 0x188e423896110e2 0x23fc5c980950081 0x21a469e85a9136e 0xa7c115816d0cba)) (q (w 0x351c15789c300ea 0x5c44188bdb044e 0x30e2020c4610482 0x30a430140759162) (w 0x1d4442826b0c07 0x32541898387078e 0x10444689610fa6 0xabc3ee888b1386))) (q (q (w 0x351c108822b051e 0x20bc3de822708c2 0x20c45ed833d10d2 0x112c1d787548083) (w 0x8ac55a48b19896 0x8ac12e8b0497b7 0x27c32e4d3d97b6 0x38457a4d478142)) (q (w 0x2422070c297051a 0x17940584909820a 0x36de56087f695eb 0x1abc45b8dc5108d) (w 0x221443f85710b76 0xac413481351116 0x1146db874b1a9e 0x1f7419e87270102)))) (q (q (q (w 0x394070879104de 0x3841338b4281c3 0xa5c14640e18506 0x100c59e40e181c2) (w 0x4145018a78967b 0xcf42dd85b29407 0x236a53cc6131116 0xcf42d94db7990a)) (q (w 0x36dc44685b51b8b 0x184c4458a79110a 0x1c9c022861e94f3 0x1f7419e8a791aaa) (w 0xb166b782c48c3f 0x187e07088970c3d 0x6ec0de80591aa1 0x38411982c680b3))) (q (q (w 0x1e4402c8171044e 0x202cc2b10c3e 0xa0431d8251042a 0xaa4063801d0b96) (w 0xa4c26a812d0262 0x257c31b85ff0c96 0x10242d98a19114a 0xcf4433882f0f7a)) (q (w 0x1fdc44587dd056a 0x1c3a000c0590e96 0x34bc0004215867a 0x1d2c3fb8109110a) (w 0x284c163400180b2 0x42dd888b00b3 0x11444280e110d2 0x11244f488468003))))) (q (q (q (q (w 0x89c576876e844f 0x1dc05e8045042a 0x89e55085a8842b 0x38416380410465) (w 0x21540de817102ea 0x1dc44280e1042a 0x1f740008d410002 0xcf44da86028003)) (q (w 0x10600087dd04d6 0x1e9410aca150bdd 0x21544b08c8508b2 0x3840008041017a) (w 0x89a000c83110d2 0x3612020c26908f2 0x1dbc0a4826b1852 0x2f442a89610082))) (q (q (w 0x1a3a020c847101e 0x10443f851314ce 0x1f7441888691a72 0x405e885512c2) (w 0x194c4f582e08083 0x34c2070c0010af6 0xb42070c0e10a36 0x2d0c1338c290d5e)) (q (w 0x222c070887f055e 0x258402088850b76 0x211c000880f0fba 0x8f43548bf08083) (w 0x285c13b89bb0b9a 0x1e43c881bd027a 0x7fc0fe80770102 0x20bc3de824d04a2)))) (q (q (q (w 0x18dc10d87f710ce 0x1c0435a8dc50bb2 0x1f412a4079867a 0x6f43c8407d83fe) (w 0x2c8a070c13d02a6 0x1b0c577808b047a 0xa3c0708a1704ee 0x2d0c0ff81fd00ee)) (q (w 0x1c9c133824d04a2 0x86c42387f700f2 0x37142ec8637101e 0x1e619e87010d6a) (w 0x1e44040804505c9 0x89e3938847067a 0x22344458a4b0b0d 0x34cc20e81fd062e))) (q (q (w 0x94c68f852b07f2 0x221401386af01aa 0x57446182ad0cba 0x6ec0df874b02b6) (w 0x20bc3de81010212 0x1fdc19e883110d2 0x2fd445d40d58e4e 0x16cc31b825104a6)) (q (w 0x219c41780d50b97 0x22dc33882270fee 0x1bfc44c85b30c6e 0x30a419e87010baa) (w 0x104407807910fe 0x320203cc7dd0002 0x172c08081bb00d2 0x20bc11380791852)))))))) (q (q (q (q (q (q (q (w 0x203c3fb833d10ce 0x1e63ee80010082 0x7fc0fe828f12c5 0x94c5a182190426) (w 0x20bc3de826704a2 0x3043fb833d10ce 0x6fc02b817f00ee 0x16cc31b81010376)) (q (w 0x48206ac80f067a 0x1a41338b43055a 0x1dc0de89c5037e 0x219c41780d50b96) (w 0x35640787f7067a 0x1e44113c0451809 0x175c423880f01aa 0x1e4206ac33d116e))) (q (q (w 0x89e08082271aae 0xedc01e85c50bbd 0xfcc09884d309aa 0xfe4445874b12be) (w 0x187415782ad008a 0x22c13588851686 0x20bc3de85cb0122 0x1fdc418886910ce)) (q (w 0x99c34285fd0156 0xcf445b85d7044e 0x1e4423880f01aa 0xf602080010fba) (w 0x1e620182b11115 0x35a445483790b95 0x20bc3a58a2f0212 0x22dc34287f710ce)))) (q (q (q (w 0x2b1a055c855067a 0x1e445440d59aaa 0x215402280ab01aa 0x1f7419e8041007a) (w 0x353a01ec001101e 0x3ec37a40419202 0x254052805b00a6 0x1dbc2e1816117a2)) (q (w 0x2d4c020888d08b6 0x22a45178441007a 0x2f4022848b114e 0x2a45634041867a) (w 0x1060208079872a 0x2f43fb833d1b31 0xc8c3d040958126 0x27fc6a183d106ae))) (q (q (w 0x24c1ca8be9167e 0x2a403788848153 0x238c08881af17ca 0x22dc4a785d70ce2) (w 0x24c04a874b008a 0x1ef405e80410f22 0x1fdc19e8867105e 0x1063ee8001101e)) (q (w 0x1be53189a91961 0x27cc25089cb1951 0x21a4418806f0946 0x180c51c8380812b) (w 0x18b44a988e510fe 0x1c9c61486af1796 0x30444468961094a 0x118c4d4846513e2))))) (q (q (q (q (w 0x1bc442833d012a 0x25640788691062 0x21a423283e113a1 0x158c2b080748153) (w 0x12841c383f9114a 0x223441787bd0946 0x222c19e80a912c2 0x221401e804110aa)) (q (w 0x83c09482a88157 0x292c54781fd12be 0x2b342cf85630ac2 0x119c190876f05b2) (w 0x221405584411352 0x192c446882f0f7a 0x2584505891d0b66 0x20c419e880f0152))) (q (q (w 0x1d2c3fb888b10d2 0xf40208855012a 0x180a055c7dd0002 0x9ac0848a1901fa) (w 0x16cc3258867105e 0xcf440780a912c2 0x254055874b0fee 0x401e804110aa)) (q (w 0x2fdc4d440018fba 0x201ec60b08c6 0xf341dd40019a5e 0x256201888a8083) (w 0xf52054c105172d 0x9746a740ab9aa2 0x98400040d58002 0x16ec35787be81f7)))) (q (q (q (w 0x169c15785031116 0xcf412e89551686 0x35407d88850002 0x2ca44ba892a81ab) (w 0x26cc0018cd1099a 0x2aa07dc09f045a 0x2ae0008b4f031a 0x3f6000883116c5)) (q (w 0x17ea094cb170001 0x22ca107c65d162a 0x2b0a017c02f0056 0x20c432e8b1501be) (w 0x4a4113c001005e 0x25d427788b28253 0x4113812900ae 0x9743ed811c8253))) (q (q (w 0x5c45df800b10d2 0x83c07e800102ce 0x98c2d140fd9062 0x476000825d1542) (w 0x47409e81750c45 0x21fc19e8aed037a 0x2d04000411d8056 0x40419e8a0482cf)) (q (w 0x114094811d0f22 0x221208ec0fd02ce 0x794131856d1b66 0x2584015800110d2) (w 0x3f609480fd023a 0x277208ec40d1149 0x2ac4238871075e 0x4f408e874b03e2)))))) (q (q (q (q (q (w 0x2a3c52589c5037a 0x1e4429584d509a6 0x30b41cc8b33051e 0x20bc3de8b4103ca) (w 0x114000883110d2 0xcf445b85d7111a 0x22345e585d50202 0x18a208ec0fd101e)) (q (w 0x1a341dd81298c4e 0x27841f985610402 0x26c418b831b0552 0x347c1c087f70812) (w 0x1c9c35780c10e96 0x27404f8d471aa2 0x47403b894f0f22 0x17dc36e86850c96))) (q (q (w 0x176c45b85b311ca 0x219c3de888d1796 0x1140008249067a 0x222c07e880f0202) (w 0xeec094820081fb 0x3f429380d4823b 0x3112094c88b0b76 0x10246b34167872a)) (q (w 0x16544b08a3483e3 0x4a46a381be841f 0xcf452a879101ee 0x2d0c15780f78002) (w 0x9741318b41110a 0x83c16c82610ede 0x83e2ca89610002 0x4361db810d06f5)))) (q (q (q (w 0x2fa41ca83ed0705 0x8ac107880e844f 0x252107c0010422 0xcf445488770af6) (w 0x1e603c8045017a 0x167c14983af151d 0xb6437489dd159a 0x1dbc438813d15a6)) (q (w 0x2a9c3c880ab0376 0x176c47a891d0bae 0x1fdc07e8a0b116e 0x2a2c21185bb111a) (w 0x21a441787bd1116 0x203c022833d1062 0x2a54423830d060e 0x15ec1fc807910aa))) (q (q (w 0x1e44e08854812b 0x3dc3e94095812a 0xecc266825a8157 0x114070825d041e) (w 0x6ea05ec88d0002 0x4f40a987910252 0x2d427e820f01c3 0x203c4428045017a)) (q (w 0x254c212888d0af6 0x2f603c8855094a 0x2d0413080ab192d 0x16ec00080451686) (w 0x15ec4ad84251116 0x25443480bd13e2 0x1e442a8831110a 0x15ec442880f01c2))))) (q (q (q (q (w 0xfcc08e82a8808b 0x158418d827709aa 0x22ec4af86850c96 0x22dc2d988a50e06) (w 0xfe44f8874b0212 0x92419e883110d2 0x16ec03c88550002 0x158c5478b328157)) (q (w 0x24742cf8acd0ac2 0xb645e58a0b0baa 0x119c1d1876f0e4e 0x128425284411352) (w 0x1fdc02288470156 0x20c4434882f0f7a 0x203c03c8855067a 0x15ec44585bb012a))) (q (q (w 0x11606a888d110a 0xa6c4c289d119bd 0x2b9c163889300be 0x1e442a80010456) (w 0x11e46dc4095808a 0x26146a3865d13a2 0x224c58080570536 0x41158ae7058e)) (q (w 0x1334459807910aa 0x1140008095148e 0x11600080451a7a 0x204ac4590429) (w 0x133a022c04504c6 0x16cc18a864b1342 0x42420485bb0e06 0xabc3a5888b0d42)))) (q (q (q (w 0x1fdc4428b431a9e 0x215419e826304ba 0x11425a800100f2 0x724616400190ee) (w 0x1e60a981b2808b 0x251a055c2d90ddd 0xb6432740bd8ab2 0x15f400040d58b6e)) (q (w 0x110c22287a081c3 0x3f61da80e081ef 0x2fca08ec46f033d 0x9dc2e441298436) (w 0x4a431b86b504f2 0x318a107c5b30e02 0x856131825d07ba 0x1e4c5168bb90f09))) (q (q (w 0xcf61208aba8537 0x311c1238547058d 0xcf619e81f31242 0x1e4c39481cd10ad) (w 0x24842bc8abe86f7 0x1664908059052e 0xf5602c821518a1 0x8541ea88bd0565)) (q (w 0x15442bf43d580b2 0x164159829f052e 0x15ac1428550881b 0x1d2408487f488b3) (w 0x5d44788b2a899b 0x151e2de849689df 0x1dec3f58c5f1a7d 0x5d42a684651a6e))))))) (q (q (q (q (q (q (w 0x16ec22083610fd2 0x409e85a90422 0x1bcc14f8b750fea 0xc4159826b08b2) (w 0x8543e380590ff2 0x35242d443d587aa 0x21222a6c5570c82 0xfdc1da873d0812)) (q (w 0x162442b43f787ea 0x226434d84d10926 0x183430481fb099e 0x24344c482e9062a) (w 0x153444d42e998c2 0x1e4c3c2875103a2 0x27a469b82e90e5e 0xc41ea840d0622))) (q (q (w 0x4f422c8001052e 0x1bcc02e823309e6 0x16a4220899116ea 0x22f44a0899b053e) (w 0xc4610a80590566 0x33b22a6c3610f05 0x79c04c81bf15fe 0x2a7424084e1060a)) (q (w 0x31444908b7b02da 0x13cc28c85a9117a 0xa7c379805d0466 0x1206159899116ea) (w 0xd0419c8dbb0329 0x2ea0cac13d099e 0x28ac532424d849a 0x65417b84cb03ce)))) (q (q (q (w 0xba40b1824d03f6 0xc442408d370a9a 0x1034490899b1282 0x4108803107aa) (w 0x4f445e8c5108b2 0x17410a823309e6 0x11044c88b750de6 0x164159829f0b52)) (q (w 0x133c4e68d02832b 0x5f4009820711fe 0xa5c20689210f66 0x17411984f318a2) (w 0x11e44c88b750de6 0x1a8414f89d10b52 0x16410a82b3117a 0xc740f3417d832a))) (q (q (w 0x81a126c2f711fe 0x934267802d1452 0x654350817d02da 0x17411985a909e6) (w 0x22f414f86f31322 0x16420682b316ea 0xcf446d82151242 0x314c2df8b18805b)) (q (w 0x5f637188b91752 0x21ca0cac5bf1551 0x42424d42338af6 0x218441485ef07f2) (w 0x9363f9819510a2 0x210c174c6210bdd 0x21444308829049a 0xc46579824d832a))))) (q (q (q (q (w 0x298c2f788ff195d 0x16d45bb83110e8e 0x924405823312e2 0x65442888611052) (w 0x9a45ab431190fa 0xb444185b51102 0x2d5a188c87d0622 0x220c2938d171776)) (q (w 0x345c15883110b6e 0x2dda188c3110a4e 0x9240be88030b72 0x1d6a0bec3110436) (w 0x119423c818f0386 0x20220c7c77d0882 0x1a0452180010afa 0x2140848b7f0cda))) (q (q (w 0xe9420a87130e6e 0x17bc25186ab070e 0x1ffc40382e91002 0x2ca401580a4863b) (w 0x48219cc1bb037a 0xce40348c8101be 0x37c042818e81bf 0x27c439b826b0e26)) (q (w 0x17bc18e847508f2 0x16c44b88d8b05d2 0x201c3ff8bab0492 0x1b6a0c7c3110436) (w 0x15e40428001076a 0x11c440080c90e26 0x201c3ff844108ca 0x244c557431d870e)))) (q (q (q (w 0x43db880116fe 0xdac39b8a370212 0xfe420e88ad010a 0x128438989cb074e) (w 0xe1c18e8c0b138e 0x201c0c78ba9157a 0xc4410d8bab0ffe 0x16d441a418f805a)) (q (w 0x7dc6b5431d9072 0x9a45ba8d6a867b 0xf561578ba68683 0xd04206c57b04d2) (w 0x234a1a0c18f0422 0x116667b8c2703e6 0x120639585b70e49 0x126e3fd85b70fe9))) (q (q (w 0x63c1a0821108b1 0x15ec10d88088683 0x86c0c783411b06 0x16e43e2418f8622) (w 0x2ea415783119766 0x318a22cc2690683 0x9a422c893d16ea 0x15b42b3889288b3)) (q (w 0x5f422c8c211282 0x1e3a0bec211031e 0x1fe20c7c7950b6e 0x1d3222cc7f50b76) (w 0x2142265c74f0b6a 0xa5c6244195832a 0x15ec5d3454d84d2 0x9a414b8d6b0aa3)))))) (q (q (q (q (q (w 0x1fec2da87f88adb 0x15362a6856c8b73 0x94431888eb1489 0x2342040c5b10102) (w 0x1332024cd090092 0x23ac67a82a70b6e 0x9443178631126a 0x4f42d88441010a)) (q (w 0x90402489990596 0x99c2408081031e 0x126c67b82b1184e 0x15b62a6817d04de) (w 0x16dc47584cd054d 0x23a412889e70c62 0x15b42518387010a 0x2040c780491332))) (q (q (w 0x309c12082670902 0xac424d826f0b62 0x153467b8c2102fa 0x159c157828a8103) (w 0x12060e288cc831f 0x319c0618d7b1b12 0x234414b80e501b6 0x16c40c78d8b1a3a)) (q (w 0xb4040854d02fa 0xb402440c38102 0x21d2024c0810186 0x6c2040c87b0b6e) (w 0x119421d40c393ee 0x200c2de8810831f 0x126e157893c8363 0xc4624d82690621)))) (q (q (q (w 0x126e43d85b510f1 0x22021eac57b07a9 0x1e922a6c8830b6a 0x159e13480490492) (w 0x2b3a2b6c40d0935 0x26a456d8d7d193e 0xb422dbc31d0882 0x270c1e042d1944a)) (q (w 0x16dc1688d7d00de 0x214128862f126a 0xcf418e817d0b62 0x15341358d7f04d2) (w 0x9d420685671b06 0x16a2168c3110ada 0x147468d83130ade 0x16ac4858ba90a3e))) (q (q (w 0x206c2de88348623 0xf0618a84ce867b 0x1a6413489911a35 0x252a206c2d11752) (w 0x24fa2a6c2d11752 0x2940e082ad0186 0x2cac002800b01c6 0x11bc160813d087e)) (q (w 0x6c4364800104f2 0xd1c690802d0afa 0x263c2eb84ed0686 0x944317863511ea) (w 0xc246d6826b1a36 0x5f412485b1060e 0xb445d48943032a 0x2c6a061c54d081a))))) (q (q (q (q (w 0xc42160c5b1068e 0x5f41608d21122a 0xb445d4833d032a 0x30e20684c30186) (w 0xb06042826b0e11 0x16ac22083b50855 0x2e6469083470002 0x265c5d4833d0fb2)) (q (w 0x2ea41348d1b032a 0x94431789351296 0x30c281817d0b62 0xc1e1688ba90582) (w 0x14fc13c87a50361 0x23a427285a70aae 0x1f640008307070e 0x94468d862f0d96))) (q (q (w 0x5f412485b104d2 0x140c4a181950092 0xb445d482c10186 0x12040de8b5e8187) (w 0x30ec53880a502fe 0x31940088007001a 0x11e4016826b04d2 0x16c42d587d908ca)) (q (w 0x30f2052c9210492 0x214359834705d2 0x2de40fc8c6514e2 0xbac2be878a832b) (w 0xce459889f71a6e 0x2bc417d80e71956 0x6542b58ac508f2 0x9241358699005a)))) (q (q (q (w 0x140c4908ba90092 0x30c052851d0a3e 0x1962052c2d102fa 0x3c0098207099e) (w 0x12d4124800905ee 0xb44126874681cf 0x1e0c65080a8840f 0x81c4c687e90e7a)) (q (w 0x263c2eb80e71956 0x2cc4128862f0c6a 0x4061817d0b62 0xb4428e8503098a) (w 0x310415680de8153 0x65434c80a50152 0x14bc12480490f4a 0x9ac26285030a3e))) (q (q (w 0x11ca054c2d10186 0x2c6a06fc9d10ade 0x20043898347010a 0x65406f80a91016) (w 0x147c28e826b0f4a 0x9242d884c50a06 0x30c168804902fa 0x26442ba4049814a)) (q (w 0x30c5d48ae10b4e 0x126052804905a2 0x2052c4651209 0x16fc5d940a999de) (w 0xa7c63340c390ca 0x1244f5826c81bf 0x99c1ea40e78492 0x7d463340e781ce))))))))) (q (q (q (q (q (q (q (q (w 0x15ac627417d83ee 0x81e2be8d22832b 0x93600080e70092 0x250406f829f1969) (w 0x39c12685370b46 0x15ec04040e78092 0xb460e48908849b 0x33da175c66f04a1)) (q (w 0x12602480e7049a 0x2ef2073c9c1194d 0x6f2183c1f703ea 0x2a0a0bfc9c502fe) (w 0x284c28043098492 0x12417c882105fa 0x26b45c984a08623 0x2af436b851b0a32))) (q (q (w 0xc442bc86530492 0xf5612680490af6 0x7d42628c6305c1 0x15e432983d503ee) (w 0x124124824d0af6 0xc1c23285a4849b 0x2aca183c4c7098a 0x303425089cb115a)) (q (w 0xc1c2bc84651592 0x9342bd8081060f 0x3457d40818622 0x47c15785171912) (w 0x15ec329858f1382 0x2baa126cd390a6e 0x163c095824d0b1a 0x20618880490102)))) (q (q (q (w 0x33dc13582d11afd 0x936108812b8b72 0x2042dc85b10551 0x132c318810911d6) (w 0x35fc59280810b72 0x20467b85b104d6 0xc462dd874885a3 0x23fc32989bd132d)) (q (w 0x144c34a87d915c2 0x16ec016874918ea 0x204124873b0e9a 0xf5602481f703e6) (w 0x119447f89bd0dc1 0x1a5446087d915c2 0x103602481f70a26 0x81c000447385a2))) (q (q (w 0x4246c58937040f 0x362468183f9005a 0x119423c88ff1a32 0x11641ea81f70882) (w 0x92423989b70102 0x2f542d4448185a2 0x20424084a1138e 0x16ec41642d185a2)) (q (w 0x20423982d1106a 0x16ec12f882c85a3 0x97e2718835063a 0x108a18ec2c71b05) (w 0x2042528a4d132e 0x9ec2f48bec8847 0x10245578aab0d0e 0x43b981cf0212))))) (q (q (q (q (w 0x2b6c0428d7d0952 0xe84200811f0fae 0x97c2118387073a 0x16d443788370092) (w 0xe8604084cb0b72 0x17f412882191371 0x2ae432386491206 0xe846bf44018b62)) (q (w 0x77414781f70102 0x16e424d81ff03fa 0xc721d0c26b0102 0x84418ec26f04f2) (w 0x16e409581c91582 0xbac55744238002 0x35e45ba8d7d0422 0x7dc024825f0b62))) (q (q (w 0x191c0358af485d7 0xbac6c18ab90802 0x42402a8773039e 0x10cc25083f907c6) (w 0xe1c1ce89bd0846 0x7dc0f9804904be 0x16e42da886f106e 0x40408d7f0996)) (q (w 0x7741d0826b0946 0x214040849b0afa 0x1ae040826b1afe 0x204042826b1afd) (w 0xe86679806a85d7 0x14c425283351929 0xc742dc4335899e 0x8ec1c688ee863b)))) (q (q (q (w 0x73c03280ed0162 0x10fc1288773027a 0x240c2fe860508ce 0x191c3248d7d0bca) (w 0x2aac1d683b90762 0x42418e8907054e 0x129413583f91afe 0x132c2dc828f0b62)) (q (w 0x110443788370102 0x13c427985310002 0x15f429783350952 0x16d403582eb0742) (w 0x7f402481dd03f6 0xb442dc849b03fe 0x3b2032c40d0102 0x14fc3b8813d0b2e))) (q (q (w 0x18143658467087e 0xeb432486431afa 0xc7448382a71556 0x9ac1fc8d7f0212) (w 0x16e42d884a3094a 0x11044358833111e 0x12a427885310946 0x132c0ee81fb066a)) (q (w 0x16e424d81ff03fa 0x204206806505a2 0xcd2035c52f0092 0x7ec03584f30a5e) (w 0x204168849b0092 0x20424d80e1081a 0x14cc64a406b881a 0x3b6040849b09ba)))))) (q (q (q (q (q (w 0x7b42e680d30579 0x14fc10982190b2e 0x176436582510a86 0x16c4339866b0c6e) (w 0x934118843281a7 0x34c1c0834309fa 0x9e402482490952 0xb842dc80011b06)) (q (w 0x7f426581dd051e 0x21ac419888f03fe 0x7cc2dc849b0afa 0x14d464183870492) (w 0x9ac168840d01da 0x194040804900d6 0x13e41a18b8e81a7 0x10b46be424d89ee))) (q (q (w 0x13bc49a86c7027a 0x10cc317864d0de6 0x8bc095825100e6 0x7cc2d8821109ea) (w 0x124000888f0996 0x34c12684610102 0x14d41c389bd1906 0x15f413580ed0a2a)) (q (w 0x103424d806500d6 0x124040825f0b62 0x2ff449b406583ee 0x11e45c981091b12) (w 0x16a40008d190882 0x92406f857d13a2 0xf540fb81f304be 0x1164691802d1b16)))) (q (q (q (w 0x204032804919ee 0x1a7c6318c7480cb 0xaca035c0490492 0x25ea032c08100ca) (w 0xc443a640818882 0x30ac03087c881a7 0x5f44d1824904da 0x348c016825f00ca)) (q (w 0x35aa030c04919ee 0xab403540ed855a 0x194030826901da 0x30a030c0650562) (w 0x24c03c4065855e 0x9a4030834080d7 0x213c2df887480f3 0x1e62bd807900c2))) (q (q (w 0xc4c1b284c911b1 0xeac1f2833d0406 0x250428989210b56 0x18403c893d0092) (w 0x18dc47281068187 0xe1c2d886d30d9e 0x144c06182c1132e 0x1e44a0893d0092)) (q (w 0xb40d840ed80c2 0x155c4a1853f04f2 0x346c3ec80010756 0x12449e851304d2) (w 0x3b403080791282 0x3b4254824c81db 0x30c4cb83870582 0x12449e85130b62))))) (q (q (q (q (w 0x252c03080791282 0x2502024c06100f2 0x16c402480bb04c6 0x9741ee8c6680c3) (w 0x16c402480bb04c6 0x98c12e80de80f3 0x30e2d880490176 0x524084895d040d)) (q (w 0x346422084791b12 0x116406189d10b52 0x97463382ad01a6 0x98c03c8d8b00c2) (w 0x1862d880490176 0x1845d4858b0b45 0x2af418380b480f3 0x7e40f28b9d0a02))) (q (q (w 0x2ea415780650d3e 0x16c402480bb00c2 0x2ec12e80791242 0x2030c5b10092) (w 0x12469a40658a8a 0x97461340798b62 0x16c402480bb00f2 0x5cc312404980c2)) (q (w 0x2f6c5eb8b7880c3 0x1f1434f886518ca 0x27a464c40798062 0x98403c82af052e) (w 0x984394407984ba 0x22041d48848816b 0x8ac55640c38092 0x21b414b812281a7)))) (q (q (q (w 0x224c1ee8bda81bf 0x2d1a076c22b0ca6 0x21b406f80ed050a 0x34c41a8ae701ca) (w 0x336a069c22b058e 0x31da06fc7d50142 0x1992072c0df04c2 0x1dc204bc09b012e)) (q (w 0x21b41bd81c51b4e 0x26e3948793106a 0x1243fc81131409 0x39404b87290136) (w 0x25e01880df0f26 0x30c1cc8263110d 0x25c069803100ee 0x12419b4097816a))) (q (q (w 0x2d60ea87308137 0xdc5a8890f1025 0x34e53f8b5e8187 0x36206fc049116d) (w 0x12452a40e5848a 0x36bc3758bc681db 0x41e02488b70bae 0x77c0f081dd0c89)) (q (w 0xed42ac89fc8247 0x142c37e412b8092 0x10c20bec049089e 0x4320d8c1510692) (w 0x29f41c0410d829a 0x1ec442d89e28407 0xebc283865a840f 0x300421584ed076a))))))) (q (q (q (q (q (q (w 0x1c0435a88b70d22 0x92c499422f8092 0x124173899304f2 0x97e0428720849b) (w 0x6fc09e81010499 0x273a160c077037a 0x1d643fd87eb08b6 0x24c3c042d18fea)) (q (w 0xbae2ab83aa85c3 0x1044452898713b5 0xa1400043078092 0xc462aa8000850b) (w 0x15d218ec4af0001 0x232c00043358a6e 0xcf629b84b4866f 0x21a0c54b0001))) (q (q (w 0x152400043a18a9e 0xa3629b828c8753 0x124a1eac049092d 0x1242c343e58092) (w 0x103602485888803 0x1612211c0490b05 0xef400044318092 0xf1629b83c4877b)) (q (w 0x14aa219c5530001 0x1242cd44598092 0x120602485a088e7 0x1242249c0490929) (w 0x1242cf44918092 0x125e29b857e892b 0x14b2145c5370515 0x1244a7449b8092)))) (q (q (q (w 0x12d629b8652895f 0x27b210ec0490439 0x1244ed44c38092 0x132602488ba898f) (w 0x2862265ca370001 0x12445044dd8092 0x13be2b4800089cb 0x284227ac04913f5)) (q (w 0x1242ed45078092 0x145e02488a48a2b 0x1bfa28ec0490b65 0x124505451f8092) (w 0x14b602487008a57 0x29a2298c0490ea9 0x12450045338092 0x15160248a6e8a6b))) (q (q (w 0x1b222a4ca5b0001 0x14dc3db454b8a6e 0x153e29b8a948a9b 0x22a9c04917cd) (w 0x12445445558f76 0x15a653a80008acf 0x22b5c7330001 0x14dc5c64287850e)) (q (w 0x15be0248b328adb 0x1a722bac049114d 0x12432745798a6e 0x139e02484e68afb) (w 0x22bfc0491329 0x12461845839596 0xd6e024835a8b0b 0x28d22c3c049166d))))) (q (q (q (q (w 0x12431e45898092 0x163e0248c5a8b1b 0x1f222cbc049150d 0x14dc642459b8a6e) (w 0x1fe024807e8b3f 0x2b322d0c04912bd 0x12463845a58092 0x16c629b868e8b4f)) (q (w 0xd9a2d9c0491611 0x14dc66543678a6e 0x16de0248c688b6b 0x27722dccce50001) (w 0x12467c45bb8092 0x16fe68580008b7b 0x127a1b0c04906c1 0x14dc230449f8a6e))) (q (q (w 0x171629b889288c3 0x2c3a2e4caf10001 0x1244c945db8a6e 0x12429b891a8bbf) (w 0x90e29b82428bcb 0xd2a167c2cf0001 0x124600434b8092 0x17ee29b8c788bd3)) (q (w 0xe2301c0491ad9 0x12405b40398092 0xf8629b83e0816f 0x1502056c0490159) (w 0x14dc59545418092 0x18360248dae8c0b 0x230fcac50001 0x124033462191c2)))) (q (q (q (w 0x188e0248c9280cf 0x1dda172c04905c9 0x1246ca46278092 0x18be0248a8c8c5b) (w 0x21f3c3e70001 0x1246d8463195ee 0x18ee0248dc28c6b 0x181a31ec04919fd)) (q (w 0x1246cb46078092 0x4de02481368c83 0x12e203ac04900e9 0x1242af44b98a6e) (w 0x172e02485ca8abf 0x22c2321c04919f9 0x12454f46458092 0x18ce02486328c8f))) (q (q (w 0x83a094c0490251 0x14dc3cc40498092 0x14de3ec8000841f 0x147a000c1950001) (w 0x24b431e419591d6 0x20ec62588588c7b 0x5b40b88b608c9b 0x1fea327cdbd0456)) (q (w 0x37a329c7e91896 0x196e62584531986 0x14aa1eec26307b9 0x321c42c465d926a) (w 0xafa335c9e70e56 0x52422982d909ce 0x27c1168cd089cf 0x9e4264422d8006)))))) (q (q (q (q (q (w 0x20345f488028cdb 0x1fd45f487ea8cdf 0x1dac0e3878c8d0f 0x1a5613c80668d1f) (w 0x1a762e485570a2d 0x1fd20d9c08f0365 0x1e9c3fd46af9a02 0x11d455246b38ff2)) (q (w 0x1b1e0a483608d87 0x2c1a364c1d11419 0x1b4e38886cf84ce 0x152e5ac83d90a95) (w 0x11042458aa51526 0x1b6e3ac84490fd2 0x152c1b384db0fe1 0x164450a43678fea))) (q (q (w 0xe1c3fa86db06ce 0x11243f483f907aa 0x1fbc3f384410eb2 0x1a6a1b3c3f91a96) (w 0xd9e53583670a2a 0x2a045a98c7f0f39 0x1dec39a84db8e22 0x152e0e381d103a6)) (q (w 0x1d6422487e906ce 0xfe42a584c686cf 0x16461b38a6b0eb2 0xc341a6846d0a99) (w 0x1b1c01687e2861b 0x1d641b385910fd2 0x23dc39a434d94d6 0xd9e012879b0fda)))) (q (q (q (w 0xe7c1b38d331275 0x1f8c3638149089a 0x1a445578ab1005a 0x1fbc3f480df0d0a) (w 0x29ac3ac83f90fce 0x15321b3c34d0fd6 0x27422c8c43707b2 0x11943f786db87c2)) (q (w 0xd361a687eb06ce 0x26b423189af0b21 0x2abc3f487ef0fce 0xfe453580df0d0a) (w 0x74c26d877a86cf 0x1b245068735038e 0x2abc3f483670fd6 0x37c342875907f2))) (q (q (w 0xd9e535834d0ff6 0x74c388826b05a1 0x1d641fc87eb141a 0x28405d42d18ff6) (w 0x4f40b786a30f3a 0x6fc0dd8d7900ae 0x118c2a787e70fde 0xd8202bc51d0bb2)) (q (w 0x15c3f48453133e 0xb444d6841d1a6e 0x1f9c3f783670202 0x29ac1a687fb0eb2) (w 0xb6467187e280af 0x1e9c3fc42d18fce 0x29ac1a687fb00ae 0x24bc286405787f2))))) (q (q (q (q (w 0x283c022871086cf 0x2f0439a80df0bae 0xd9c3fc8419083a 0x15c3f387ef125e) (w 0x1b6c3f440458ef6 0x24bc06f8685155e 0x1dec1fc87ef1782 0x15c02287fb08f2)) (q (w 0x19c45bf87e886cf 0x6443f98d65070e 0x34cc4d18c4101be 0x1143fd836714d6) (w 0x15c3f387ef0ef6 0x27c42918dc0808b 0x1f9c3f7841b15b6 0x112c17f436780ae))) (q (q (w 0x45c2af85f50856 0x2ac44b48025019a 0x1e6c3f683b5155e 0xd5409381a30fca) (w 0x37c348868513e2 0x108c269851f0d9a 0x1b741b387fb113a 0x1fd41fc8a6b0a2a)) (q (w 0x1f9c02280571186 0x33620e87f90fde 0x10e40cd80dd0789 0xdb406687e902c2) (w 0x105456d8dc106c6 0x1f9c3f7841b13e2 0x67a066c057008a 0x128c0da831306da)))) (q (q (q (w 0x3760b08467138e 0x67409e8a7b073d 0xfc41f980250206 0x37c1da86850d22) (w 0x1e6c3f683c707c6 0x1fa439a8a6b07f2 0x1fbc3f380cd01ba 0x147a022c04500ae)) (q (w 0x36208bcaaf0d02 0xdb40668b83053a 0x1f9c3f780450626 0x11602b84a3138e) (w 0x107c23c8bfb0d65 0xfe43f387ef008a 0x1faa022c05714d6 0x299447f875903a2))) (q (q (w 0x1fe2066c7e70fde 0x2e043fa82af1ac6 0x29ac0ea871104d6 0xd3458140d98882) (w 0x1d640e787111a06 0x33406c87eb08f2 0xd8458140cd8e6a 0x1fac23287e90292)) (q (w 0x1f8c367871103a6 0x3342208a6b005a 0x1fd41cd86f881b3 0xac458387f904d2) (w 0x1fac066844114d6 0x1b4c06c875908f2 0xdcc29040cd819a 0x3345f78b8081b3)))))))) (q (q (q (q (q (q (w 0x6d64d585a88337 0x164c14f81390565 0xd3625085a91706 0xd9e39a8901160d) (w 0xd9c0ea834d0fd5 0xd360cd8711019a 0x6d43f581d506cd 0x3343f387ef069a)) (q (w 0xd9a0dac19b0e22 0x1c440da8759039e 0x2c0a066c0cd0336 0x6d64e0819b808a) (w 0x1fac0e88b070e69 0x74c388834d84ce 0x6d63ac81b50fd6 0x1fbc4f9834d0eb1))) (q (q (w 0xa3c03a434d8fce 0x1fd41c387f91702 0x2342518c0b078e 0x1cd40e887eb0a1e) (w 0x1fbc3f2879b069a 0x3343fd8a6b0fce 0x2a643f5434d8eb2 0x1c440e781d30e6a)) (q (w 0x1d643f387ef069a 0x152c24141b5836a 0x1d640da80cd0fd6 0x11469c89c2869b) (w 0xd9e367834d1382 0xf1c526838700e9 0x29ac3f2879b090e 0xd340da80cd0ff6)))) (q (q (q (w 0xa3c13587f506ce 0x2be203ac7f91702 0x1fec3fc82d185a2 0x110403a8a6b019a) (w 0x2e041578759036a 0x1fc41b0858280eb 0x2d9412e87c712e6 0x6d422080cd14d6)) (q (w 0x17409e82ad160e 0x1fa40b887e300be 0x1cd40df8b9b02e6 0x6f403a8711039e) (w 0x13641fa405d8eb2 0x27c640810107e6 0x1e6c3f68003008e 0x2b3c4e987f28007))) (q (q (w 0x4f41b783650882 0x1a440018b9b0376 0x1143f480df0d0a 0x12941aa846307f2) (w 0x29ac3f387ef1956 0x1d438881cf0e6a 0x1743ac81b5069a 0x2e5413489ca8007)) (q (w 0x107c58380cd084a 0x1cd43f787e70006 0xd3403a8711039e 0x1fa2001c759036a) (w 0x1fec535800305a2 0xac43fc8441019a 0x1c440e78735036a 0x1b4a001c75900ea))))) (q (q (q (q (w 0x1d640e18735038a 0x682001c0030ef6 0x11e0018b07048a 0x4ac0be86bb0c55) (w 0x1fc4070889d0f4e 0x9743e38085025e 0x1fa41588b070ff2 0x1fb43fa836908ce)) (q (w 0x3343fd8a6b0fca 0xe1c36787110006 0x9a4583405d808e 0x11dc655405d80ba) (w 0x62c029819880bf 0x1fac0e6877b02ba 0xc023805d00be 0x1b3c38887ef0fce))) (q (q (w 0xf7c158842080a7 0x304c013847f0276 0x14c5cd879d037e 0x1fac0e6877b17be) (w 0x1fbc023805d00be 0x1c4400180cd0fce 0x1a4c3f540278d9e 0x2d943fc84a11ac2)) (q (w 0x1b3c53582b10272 0x6ec013819301f2 0x304c3f480cd0ff6 0x6ea023c0031736) (w 0xc023815d0266 0xd0c5aa4047804e 0x29c3f1806302a6 0x35bc3f4825d0596)))) (q (q (q (w 0x65c0c9846715be 0x9c07c84a10882 0x230c3fa83991aca 0x11c3bd81cd0fd6) (w 0x1c443f787e70006 0x7343f5819b0d9e 0x1b3c38880470ef6 0xcc0fd863280a7)) (q (w 0x4cc12e87c7014e 0x2b6c199833b160e 0x359453584a1094a 0x11c3bd81cd0fd6) (w 0x1b3c38887ef0fce 0x9c07a80530f3a 0x9e01381390006 0x39456f40338566))) (q (q (w 0xcc20c841315b6 0x9c00187e70fde 0x1fbc6238d2a8067 0x1fca023cadf048e) (w 0x1fec535804717ae 0xc30e8711019a 0x11e01987ef0fce 0x12840238c0f0fe9)) (q (w 0xcc00187e70fde 0x36d2001c0270566 0x1cd400187eb03aa 0x25443d34003804e) (w 0x9c06687fb14d6 0x2c0c00182af0ff2 0x9e0b08b868007 0x1fbc3f3819b0c39)))))) (q (q (q (q (q (w 0x9fc0ab857c8067 0x3cc2f586390b82 0x4c40968563006a 0xc3f2879b0a2e) (w 0xd60c085150bee 0x7b42f980f30259 0xedc01a82d305ae 0x45c4f083f3075e)) (q (w 0x604001879b0fda 0x37c34285150bee 0x11e69b84ae806b 0x6fc08089510069) (w 0x29ac03b8aed0fc6 0x1fa43fc80330e22 0x12842ce87fb08ce 0x40c2af40358e6a))) (q (q (w 0x1fc434680e107e6 0x1e6c3f689510636 0xe0434287350fca 0x29ac06f86710706) (w 0x119c3f48321070e 0x128456d859d0ff6 0xd425287ef0fce 0x6340dc879c806b)) (q (w 0x1dc04287c7169e 0x25a4068855e80a7 0x2c0c18d83b506c2 0x1b3402983810706) (w 0x37c28f80350ce2 0x119c1c383210fd2 0x12943fd844115b6 0x1e6c3f6859d0942)))) (q (q (q (w 0x29ac3f387ef0fca 0xd63fc80330e22 0x14e3f885491785 0xd64c0819b0069) (w 0x1c4461688c31a6d 0xc3f387ef0066 0x29ac06f85d70ef6 0xa4c13e405d806a)) (q (w 0x1aa4255853d0a86 0x544012842915b2 0xb945bf83810196 0x35946168a571a3e) (w 0xc3f2879b0e22 0x1b3406f86710bae 0xcc38883990a3e 0x1dec3f4805d0fea))) (q (q (w 0x127202ec03514d6 0x17e02e8467008a 0x359452b8a850701 0x29ac3bd80030e22) (w 0x19c42eb8467006a 0x17453580df0066 0x2e1a02ec05f070e 0x17e0768107027a)) (q (w 0xacc2d5851913e1 0x18e23c84a1199a 0xc3f387ef00bd 0xcc6b2871114d6) (w 0x14a02fc0350ef6 0x128c1c388ad06d6 0x23943bd8d65082a 0x369c3f489f10a5a))))) (q (q (q (w 0x17402f87ef0fce 0xcc250803514d6 0x1fbc3f388c280a7 0xe041a1856880eb) (w 0x14b447287f11786 0x1d43fa8d650732 0x1dec029847908ee 0xcc388803514d6)) (q (w 0x1fbc3f38da70fd2 0x11a029c05d00be 0x29ac3bd80031aca 0xce0298033006a) (w 0x20ea01ac3b50a81 0xb440440479aee 0x8fc30d4053806e 0xcb42398495151e))) (q (q (w 0xab4008405f8b02 0x9ac5e2892100eb 0xab400640a784d2 0x1eb40e6801481cb) (w 0x9a4053826b16ba 0x29e693826901ca 0x248405385391a4d 0xa7c2c58334814f)) (w 0x3b6053847b0b46 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1139542662825025650),(1,442401),(3,125356406571143),(6,125356406571147),(8,125356406571155),(10,657604719695413264),(15,2535548817783202240660741470543901),(19,8412728727937257562269),(22,2072763),(23,1058448728514551943),(24,1531967),(25,15100780598),(26,522480784800989234),(27,516155),(28,66194370657973196384632854),(30,9187564041576979849410),(32,12470525977662262501394),(34,123709621690422),(35,8265123215508995792923),(36,170159960976375129216541567057085384114207),(38,1012735900393173226457181380626),(41,16980426815),(42,8117486221324723585168),(43,119307481538614),(44,16980582587),(46,123705595158582),(47,4237311749010982202994570596997476045583351842),(48,120408268595339),(49,76473708702630278356959389),(50,16443531378),(51,481917599077490714),(52,981886983818403975),(53,86441553689123016774246422),(54,9777116656828877479946),(55,8892357587952800907417),(58,125355869544595),(60,623994323650885638817196507288),(61,11745353782),(62,91276187024893463522058247),(63,871585959134110364018242494496),(64,126039851265291479041925175),(67,122406174417886809864421391),(70,132506252443793),(74,9335137998015148335298),(75,1116995523670302840),(77,279249017567961114),(82,139103322202307),(83,1139543211909562401),(84,579424855459297241114852474994),(85,37783396492987538264776733),(86,76168082668444313947979808),(90,45944568216195854193926161),(91,247715023680618510),(92,11142887389281170874382),(93,11677450286),(94,37783396492999086156791868),(97,138553096355903),(98,16617236399593237087901235419493253126),(100,8412728724089973784721),(102,16978984993),(103,103375628089504463544025158),(105,54408008274272532376068129),(106,4612194957624229470234),(108,1080994218401693837),(110,68917073739274660682653853),(111,3506238),(112,1892466),(114,125355869544587),(115,1080987620124197008),(117,1013431425616298014),(118,626468390303986602317160800289),(119,126034796605192810220724249),(120,96217938927639),(123,117269494288334069109948482),(125,1058442130371051659),(126,15502893139),(127,63173790476715710720688274),(134,104584702257691366313418771),(139,517963990832758806),(142,1139531112785330316),(143,1062978719844090060),(145,247723820377620494),(148,20771357899574858552920570202153041951),(149,4612231017210795745342),(154,129205167038618),(155,3579082722149448949774),(170,122407096840672632358789126),(172,1825580289944514897476308764278790),(179,4612194978515755728925),(189,878304192523108507),(190,4612208498112677388350),(191,8043618173089699971210),(198,96217939026059),(199,1139534415481421978),(200,9335079445721830146201),(202,2547774),(213,6288294709540321106910483858055195),(216,1558295504352436235),(217,10551816850382935736327),(219,29319845659865329233436686),(237,1693422187489157145),(242,125356406595726),(243,873792345753075846),(244,873796743799586950),(245,124804368777350),(246,14905419600110310195234),(247,873793445264703622),(248,1540297597712261145),(252,13087703212),(256,1324083581899038726),(257,6774572423133676807217563817885710),(259,69516592313606197901148166),(260,15436406918),(263,9335169525961721217139),(266,16980074671),(267,2170465435547780508135207559380998),(270,1693419988063027285),(271,17780452909913790132056418558895472646),(273,1139539913509036205),(275,100949475338865445309702158),(278,1058472368014614667),(279,18777515905905343942069555907602661418),(280,837765199746654367),(281,16712024170),(282,8633913992245169733770),(283,1053944579064422538),(286,1414190210337841178),(289,1139547057717354611),(294,34758794277445106273533967),(295,106665178554522),(303,126453501255695),(314,9298244509318174744777),(320,11289920815357093109778),(322,102816485367922),(323,102814673166450),(324,102266662445202),(325,102266662445171),(326,98968060182643),(328,74959156763271189135605788),(330,1058470167917576331),(333,74961665669069155716038686),(338,1396179110363324454),(348,4612194984015327617083),(349,1414163272303001642),(350,1414163272303001626),(351,1414163272302936090),(352,5866582561836069412879),(354,1026923531324309657),(359,1053962719663906930),(362,1080987619922960528),(368,107212987293711),(369,96217938968721),(372,9335137994166656262338),(373,139104396075125),(383,14794739153262386675778),(387,9334597490182419906585),(388,8670987639222432776239),(390,1139539913039519859),(392,1099002567986659442),(398,129208120270962),(399,13423403142),(408,127243279833567804797796360),(410,1117027411990839411),(411,7158178972145177116786),(412,783713756672884880),(414,15705333875),(416,134705409581170),(421,4612203991214515011615),(424,119860459298954),(425,128656887865482),(429,517249969260297448407461202620828797698114),(430,12765583798204147130397),(432,517964540789899290),(440,114852565094406981922807837),(445,9150593953747551846433),(463,1558308699096301594),(464,15235440754),(468,134705409843314),(469,139104597450987),(473,9298240006267967209642),(477,12470512453668838203410),(478,120410819158130),(479,4612231017211466842174),(480,1044962122310926407),(481,4612122917624391122976),(490,1585320401054597152),(493,183632065593358),(494,139100771754159),(496,9039931540542544633971),(498,1585320401323098144),(499,102816485163122),(507,103372308143979643743551510),(509,15052993577442018426946),(512,206716307144792),(518,206716307046488),(519,1585333595798052896),(523,9187505488733100589209),(534,1558308699163549722),(536,206716307144808),(537,14161436786),(552,122407429003680743806222365),(556,202317723697232),(560,12550750323),(565,990891434361176217),(569,1711436585663037532),(576,1711436585126035516),(578,136351522848888),(584,1585320401323098192),(585,1585320401323032608),(586,1711436585662906428),(587,16644882547),(588,37783396497493884456345617),(589,202317723664464),(591,8634062599486658658419),(597,23757406307),(598,23757471843),(599,279240771163570190),(600,132501754593296),(601,2040035),(602,15436898419),(604,203424281813093),(607,916151800548384049514617913360),(609,3579064711052024610838),(611,436899747295903776),(612,34088551858198),(613,1139547610761887858),(614,131951596797975),(622,34088551858201),(623,9150670557827942711496),(624,136355549880520),(626,240186966941153587736965496854),(627,940939013525403961419945697309),(628,2515266406971510306941989988876316),(629,4612194984015730008106),(631,1139540463198052466),(634,29319845736440270149648410),(639,1062978719843696715),(643,48383209693215),(648,277331515939561726010775109666),(650,3383358),(651,66528238829630),(654,3539006),(655,3440702),(658,1135039063399170220),(660,37783396483988587696324670),(661,3407934),(662,3473470),(664,481935743771099198),(665,544999332089618457),(666,279240771163602966),(667,139104060088434),(668,132501755600926),(672,522480784197009458),(674,940939013525403965817992208413),(675,12987052816778656350240),(678,990912328773484659),(679,1058469622188712051),(680,16711581868),(681,3383355),(682,990912325082046578),(686,67133518578307852735235195221399896098),(687,1393953121414143427669392716214666318078689286),(690,13724936101522781667380),(691,436897547735777312),(693,9003029042994028437618),(694,102814673158259),(695,202317723664401),(696,128657558823059),(697,15033860192),(698,436899746759032864),(699,138555110105300),(700,9298276004824792080499),(702,32989308665882),(703,481918149437308975),(706,206716307021912),(707,25840670990358),(708,32989308600346),(710,106394770402078996147478560),(711,106394622395774242019573792),(712,990912329109028979),(715,517946946456313882),(717,1139547060938580083),(718,139103322177693),(719,139104395567219),(720,66527433523262),(721,139104597442794),(722,14020088505352482938909),(723,72541305245629223711473726),(728,626472622171607639805522198643),(729,409860003831472150),(730,9335169517711760007283),(731,3579082722150455705617),(732,1053963273782337650),(733,414381199000584218),(734,65891770110546133010079766),(735,7158178958401281769586),(736,14351864145614343323654),(737,120407194837134),(738,102816418185331),(739,22951780374),(740,9150684067525970772082),(741,247607957420761704118930817038),(742,14942159955973048975366),(743,15089733908562725388294),(744,1139543212648308937),(745,37783396492987540009639996),(746,3481969),(747,3514655),(748,3547451),(749,134702188085363),(751,517946396431958042),(752,9335079445721628819601),(753,4243165518150653894687),(754,4543799549295761541000646139240480),(755,3514641),(756,481939041164967978),(758,3219733),(759,9335137994166656237762),(764,4464580493529500033041),(765,104580717454763507585368090),(766,3514649),(767,3547417),(768,282270278373146871828672757766),(769,1585333595798208544),(770,986399379404505203),(771,12987624847057982455840),(772,3383583),(773,9187564041576979857602),(774,648552433349550106),(775,594281946773462707133961650207),(776,1253439),(777,3547423),(779,107212048482320),(780,3318049),(782,8412728726287990104209),(783,139102986346610),(784,125356876185714),(785,8264852997332330332210),(786,96217939001483),(787,4464634546622512422937),(790,76170591758938245439946782),(791,6899604764352240640062),(792,102816485294194),(794,481918149437284378),(795,3547439),(796,3186995),(797,247607957346974727824092749850),(798,5111746643766495886253055797608474),(799,14942313105852063088706),(800,436899745550819345),(801,436897546527514641),(802,68726658130005),(803,544988886594994208),(805,3547447),(806,1135030266030194751),(807,8670811983991746551942),(809,138553095348278),(811,711649014735487006),(812,126453636219014),(813,563008783400542234),(814,2842686),(815,1080944184179867760),(816,702641815480746012),(817,1053969871657287846),(818,1116972981198831736),(819,1053922586415644778),(820,11142887389289693700110),(821,827020117203354897939654737934),(822,517948045967941654),(823,72543814155940685725253664),(824,3514703),(826,3187027),(827,15705358563),(830,3383639),(832,3449175),(834,3514711),(835,8855446010079788580896),(836,516127),(837,247615513981974117185715519494),(838,30226503171627150095958022),(839,8633787881006215995425),(840,3514715),(841,4612231007314721243198),(842,4243233054552609906714),(844,15906717905),(846,614088989394430290376474165310),(847,15235186860),(848,136355549880545),(851,4612122917624927993888),(853,8892357587952868163778),(854,131948911902736),(855,7516635152),(856,1053962170175938590),(858,3481963),(859,114852565094406983399596124),(860,277331515939597768003812868140),(861,14942407690241203339330),(863,15100256345),(864,1058466873409265803),(865,1139547059999416525),(866,1139544862251368620),(867,4243165518150855254045),(869,3416435),(870,3449203),(874,708167595791297905581151739926),(875,1062978719844090065),(881,12483674158),(884,11585118278274758623261),(885,1288059732145463310),(887,4612231017210392854588),(888,15101198429),(889,12550840474),(891,990912325216346195),(892,544988887400448062),(893,16107061360),(898,1558308700170182682),(902,1053969317538635847),(911,94568268824592),(939,128657558593683),(942,12322934006825852723217),(946,126458870825049),(964,6641602571435468120081),(971,120960977551443),(974,80273610948662),(976,14315123807345938333762),(979,563016481593032766),(980,981864992377716826),(982,1008886590141939808),(992,1139539913509396685),(994,138550546104444),(998,13355929156955920621615),(999,102816082550923),(1001,1135030815786868892),(1007,716157013348991110),(1008,139104328958133),(1054,235851150409750),(1070,235850747658262),(1074,131953476337776),(1096,1504264404458881094),(1098,91282533294896197566447630),(1100,3449209),(1102,1116961434917298230),(1103,1035947773545144347),(1105,15101263953),(1109,6862977012776253407290),(1111,8264979077780931534899),(1113,1058448728514674830),(1114,8855419025868775497821),(1119,9298140884736309698590),(1121,8892357587951122882713),(1122,1139472834641985598),(1123,1360145915297783822),(1124,247725469443809294),(1127,10551974489564368805902),(1128,12483715218),(1130,1139543212648366288),(1131,8412728728488691384474),(1134,123709018415257),(1135,76168193357941247314985006),(1137,3514721),(1138,3481935),(1139,132506252411081),(1141,3449143),(1142,12483543103),(1143,3122240455364267479428002121139292534730833937),(1145,4612095886679368613917),(1148,1134987379708313724),(1149,837749804301860922),(1150,12987070831177367224352),(1151,9335079445721964413122),(1152,16980345005),(1153,3481903),(1154,14765744323),(1157,16980418780),(1160,2547999),(1162,9335079443522806939842),(1163,136345952133174),(1164,136354474958902),(1166,3416445),(1167,102815881175164),(1168,2072805),(1169,87421510426771),(1170,102815008759955),(1171,986391133402873998),(1172,842260551895662682),(1174,1135030266030686301),(1175,1294399),(1176,3383631),(1178,3416411),(1179,34760011924706099892297750),(1180,1544785255830536218),(1181,12766200861174299803674),(1186,1116994972370542650),(1188,8265123215508995563547),(1190,1035930179481075739),(1193,138554573168849),(1195,990912328102273181),(1196,247613398103512853256054390794),(1202,1693419988130209817),(1203,9298275992726473170974),(1204,13651153631026661179442),(1205,8265127720761850642528),(1206,986391134678106271),(1207,1035924132972388494),(1210,129207784136843),(1211,129207784169611),(1212,1139543212648317098),(1213,126039851738181534543732791),(1214,1139544862318485724),(1215,13651108582383788974135),(1216,2039862),(1217,563012083009724478),(1220,1288059732145463322),(1221,8633913992245169840270),(1222,13355929156955450859567),(1223,3416427),(1224,16980476085),(1229,136354475475033),(1230,14698438810),(1233,9335079445720152088721),(1234,1058466323049701515),(1235,1657393389933256784),(1236,8412728729038447247554),(1238,9187505493132019597506),(1241,1058442130840871051),(1245,2028404386284037923462673126735878),(1247,87421510361227),(1249,136354543018136),(1251,15101296841),(1252,139104060383445),(1253,131955691233424),(1254,14564253830),(1255,508960090381549630),(1258,1053962723422060682),(1259,123709823754385),(1260,1040454671707873338),(1263,12765709907790410276893),(1264,84628054184646193696653329),(1265,247615514018863101733507317766),(1266,102266662412346),(1271,68916815340722098231558300),(1272,8412728726838417309849),(1273,8412728728487013326993),(1274,10551803340134145040406),(1275,711654513233231905),(1276,12765709902292852490266),(1279,1585329197751697440),(1281,18740379571071886003748889),(1283,1657386792527921249),(1284,122408351372412926619615298),(1286,4612122915973915475997),(1289,16711975083),(1290,76473450479740094625972418),(1293,1540414696908734471),(1294,1053965468308422745),(1295,8670987648018593210506),(1296,10670530583),(1297,10603716663),(1299,15101296729),(1302,10603716638),(1304,2515308503280075497729613917339700),(1305,129205166907531),(1309,94904624852840169098043423),(1310,1058469622188753101),(1311,2535581007851665260734022372622370),(1312,12765561280205473407007),(1313,12618117945200270843926),(1314,170427993702431),(1316,1117021357562667097),(1317,2535600817311215543840439949131810),(1319,102816283877533),(1320,1139544861915750605),(1321,10671538315),(1323,10551816850933027127313),(1324,10671538191),(1326,563012083009585214),(1327,990912328639324365),(1328,34760011924690156705234969),(1329,132506252288153),(1333,516150),(1334,8670951592830543413382),(1336,102266662387770),(1337,2028466290842526524908838265741318),(1339,1540284404378034201),(1344,87421443252359),(1345,8670987639222433071242),(1348,12765709898993713274909),(1351,2535600816102142132265419658395682),(1352,13652185023511050141746),(1355,183624683593798),(1357,14020088512500852293692),(1361,102814606041212),(1367,1540294300586934294),(1368,1540294300586934342),(1370,1135039063265132714),(1371,12765561280206010277917),(1372,1396179110363324438),(1374,9335174022963675136194),(1376,2029367045683685826574),(1383,1558304301117038618),(1384,131951059804241),(1386,5866744739803985289270),(1387,123615100291544634567647238),(1389,8412728729037172129949),(1390,986403780672577695),(1391,12081004598),(1393,13651153631026661310546),(1394,120409073991837),(1395,129205167055002),(1396,132503232036894),(1405,1058470171877130378),(1406,127008626122806),(1408,12550750355),(1409,933942),(1410,124807120519338),(1411,11543978038),(1413,711654512695975969),(1414,11585118260682304167978),(1416,136900741677086),(1417,1950092726666346510),(1418,873796744135131270),(1419,102816082509963),(1422,13651113095329869160503),(1423,129206173646957),(1424,129204025663563),(1427,1139531115805270173),(1428,10201784459),(1430,67705712652168439335567456),(1431,127004197142558),(1432,86871082655759),(1434,1950145503224479758),(1436,12323433926726932578318),(1437,1540279456575709215),(1438,12987070844371908952093),(1439,1504264404458881038),(1442,125356406595719),(1443,8412589094907325833362),(1444,102266662387775),(1445,837765747757408319),(1446,96217938968711),(1447,96217938993287),(1448,119859250413631),(1449,120407194804371),(1451,136904902541418),(1452,1053963273782313164),(1453,10201063448),(1454,125355869544583),(1455,98967590518814),(1459,131947905556534),(1460,12765583798203610259485),(1461,7158151948349799022735),(1462,98967590469656),(1463,837755296222011419),(1464,102815948423283),(1465,788217356300263559),(1468,128654941454442),(1469,125356876226717),(1470,1558330689396105290),(1471,1504261105521393678),(1474,102266325909520),(1475,8412728727937257545882),(1476,136904499888263),(1477,1080950778497736734),(1480,1008893188419747873),(1483,1288055334098952214),(1486,125356406571179),(1487,8043618172539943247899),(1488,708167595791297905581151739918),(1489,1008926170479853643),(1490,12482764847),(1491,15436513452),(1492,16980582641),(1494,4464548965583262310417),(1495,67707889381477186628796509),(1496,68917036841262571194646621),(1497,123157383315552),(1498,47153494062834282639663137),(1499,702645114417979425),(1504,10200801303),(1506,1008893188151312417),(1508,1630433370859986986),(1510,170427993604127),(1511,1008893184392421391),(1512,120407194837127),(1513,76170997641389552667320462),(1514,1117027412326547608),(1515,563012083009437713),(1516,102266662412351),(1517,9298240006267967332527),(1518,1058470171944280203),(1519,87421711753363),(1520,96217939001489),(1521,87421711687819),(1524,508960090112901152),(1525,8412728714190879137937),(1527,16980345013),(1530,247607957310063223079140941863),(1532,9187505493131415617730),(1533,9187505493131415535773),(1535,15772237997),(1537,123709756670109),(1539,15033319520),(1540,1080987066072694873),(1541,9187505493132220842129),(1542,9335174022963675021457),(1543,75264524628598619060584605),(1544,123708548259985),(1546,86446682442476294964969504),(1547,1360121175480811537),(1548,136901681340479),(1549,76170369853035321898745888),(1550,9298276025712023183453),(1551,106394622792077815088644128),(1553,86865042857999),(1554,86871619592215),(1557,131957301559440),(1558,10551816850933027094545),(1559,10604134430),(1561,1053921483749416976),(1562,119852807479319),(1563,16711630911),(1564,7464236255727811446930857741680674),(1565,98967590502428),(1566,119858848432218),(1567,13651108582384392953911),(1569,9298212975316300472413),(1570,4612122911575868964893),(1571,15302295723),(1574,837756396002205711),(1578,12483674175),(1579,1425471),(1580,8855148809893817745441),(1582,810731502320230431),(1584,8264852999535111446559),(1585,139100771745964),(1586,98967590404112),(1589,9298239962829606887517),(1590,199027308847139),(1591,8855139800492855271457),(1593,102815747006621),(1594,76473450479738993033724076),(1597,1139534415615557660),(1598,15828342363011576168470),(1599,120407194738827),(1603,1504255606821888014),(1605,6862873421734660751393),(1606,623994323983093688965452513322),(1607,1360145915297783825),(1608,120409074057373),(1610,1117016416606290072),(1611,9150666048178987663504),(1613,25577393810343913037974720261888984981630563303441),(1614,8707921668563799457930),(1616,8043492068451037167649),(1617,1117015864971198553),(1618,9335065932722649645114),(1621,8412728721890614984857),(1622,8412728727937257513105),(1624,8892357587952868016281),(1625,12618608894186114187286),(1627,1035947771532107803),(1628,1117015865373171770),(1629,126454038732889),(1630,11585118260681968443421),(1631,1950117466483318798),(1632,11142918874899365191727),(1634,1117024664016519257),(1635,981871590654828571),(1636,86446682316374399376424982),(1638,139103926231197),(1639,9150242661980829392985),(1641,76171182131329593450250374),(1642,102815008694411),(1643,842260551895662620),(1644,1139531116342124698),(1646,203417369329699),(1647,121510666264714),(1648,1396198905330753591),(1649,120409543893151),(1651,62871669594184056575180936),(1652,8855279415932480438384),(1653,87421376118918),(1656,65289816381322892860866696),(1658,104581381609640741120475162),(1661,2028471242300489109506482273075206),(1664,16173678608),(1665,123709555286161),(1666,70728027169676516144496746),(1667,70728027219216661935603818),(1670,5387097863744825712655),(1671,109412398870107955571154991),(1672,1080983763846643793),(1673,16711991441),(1674,15235145881),(1679,1504264402646474766),(1682,1008902534402867233),(1684,7158178969948368552070),(1686,15302287531),(1689,76473229087284363452235929),(1691,10604445719),(1692,2039922),(1693,1035930179346604093),(1697,1504246260704862239),(1698,10551803340134145040398),(1701,1585329197751664672),(1702,544999333096554528),(1705,139104865714328),(1708,9298240005718479601726),(1709,10551816859179364335638),(1710,1035951070201970721),(1711,9298167939323516395550),(1712,131956428898385),(1714,79168461332495),(1719,15302221977),(1720,70730240837512706336538730),(1721,8634062602235907547242),(1722,1026944424796725402),(1728,810742501531058191),(1731,916150590515489564039867416606),(1734,1080943082922696719),(1735,13087703215),(1736,7140032149418681856698464980369440),(1737,702611573272993819),(1741,1008905832937685025),(1742,129207784521908),(1743,15436333079),(1744,1540357526599172178),(1745,1080966171660525626),(1746,1540357527001825362),(1747,8412728727937257791645),(1748,9187505493130475708561),(1749,1040427732599685255),(1758,129205704024239),(1759,136128400686889749762659555718424179056646)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577046 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x288c22086b1045d 0xc843c1877f0f0e 0x9745af40f58f1a 0x1e3410d80f48207) (w 0x3b400081030176 0x1e3c0668a230efa 0x11ec23e87810626 0xb4053846f1242)) (q (w 0x9846cd8102814f 0x1f40eb40ed8ef2 0x140430c81550422 0x1dfc51184ab0d52) (w 0xd0c25484e30eea 0xed461f8a770856 0x604220877d06c2 0x1a1428e86370f06))) (q (q (w 0x147c36680df0d22 0x30bc076802d1446 0x1f623780cd014e 0x2ec053c24d016d) (w 0x20ec40181531a4a 0x3b60d1847908de 0x3d63b085e30eb5 0x70c39b89370e79)) (q (w 0x27dc68183f901ea 0xb463080cd0226 0x70c39d40f58346 0x110407a8c7b11fe) (w 0x3d60d18c6108ca 0x3d43a181c30ecd 0xed40a985ba81eb 0x3b40e5873d0e6e)))) (q (q (q (w 0x334344802d1a6e 0x11040d180f508de 0xd8451084c881db 0x1cdc13c8b5b0e7a) (w 0x1cbc3a18b7b019a 0x45c13c880081eb 0x322c40141038992 0xdc62b8261020f)) (q (w 0x2ae42028802825f 0x4bc28e864b0206 0x3d401680cd0212 0x1104076847908de) (w 0x2745948ce681eb 0x288408b412f85c6 0xfe40978c5706c2 0x23fc2f080c9067e))) (q (q (w 0x11d423880f50882 0x4e60a48a608267 0x334220802d194a 0x4cc180875f0e76) (w 0x40a099c0f51242 0x4bc0168c570212 0x1784064833f07f2 0x20fc40b873d11fe)) (q (w 0x11c406680f50266 0x1cf2097c47508ca 0x4ce38c8761039e 0x33401681390e25) (w 0x11940998441039e 0x9e426e413b81ea 0x556016875b006e 0x3d409780cd0276))))) (q (q (q (q (w 0xb436387368277 0x4cc09d8b5b0e5a 0x119407a8441025e 0xb409c877c825f) (w 0x4bc39787830ea2 0x3d4076844108ca 0x7440aa40ed819a 0x19b2097c0f5019a)) (q (w 0x4244018133806e 0x3b409780cd005a 0xabc4cd85a6825f 0x2d6c39f826b16da) (w 0x3b42208267025e 0x73c3b1412f81ea 0x4bc5db871b0e7e 0x2cb2076c0f501da))) (q (q (w 0x18140dd81bd00b6 0x4f402380f596a6 0x2d72023c02d1006 0x1a5420b88510b36) (w 0x46c02187d119e2 0x2d4c07a896b169e 0x206c234891508da 0x11c0168803109a)) (q (w 0x11c363883a808f 0x11040168803006e 0x11e3b180cd01da 0x3d663281d31875) (w 0x202c0fe81ff042d 0x944139827b100a 0x132455c82a90b8e 0x6ec0de810100ee)))) (q (q (q (w 0x1a1428e864b0c6e 0x74c389412f81be 0x74c39141398eb6 0x4e413c80670ed6) (w 0x90c371812f027a 0x184407a825d0b36 0x33402382b1055a 0x168a023c0ed1722)) (q (w 0x1b1a066c2690b36 0x30f461d8a711692 0xab419a80cd0882 0x11c23282b108e2) (w 0xcd4066891f01da 0x3b42ca82b1055a 0x268a023c04708e2 0x24e455740cd9242))) (q (q (w 0x1654551412f876a 0x55658f84588277 0x55e1ca83970d5d 0x1fac1fc80030ace) (w 0x2274200418b808a 0x29ac0c541938ff2 0x65e1cb85668317 0x67414c80db0519)) (q (w 0x193464640db8592 0x1cdc2ac84988337 0x204c3ad88030e26 0xb9c32941a19022) (w 0x6e62ac8532836b 0x21220ebc0030d0d 0x42408b884b0f4e 0x1d3c3d3874c842f)))))) (q (q (q (q (q (w 0x29c45d886c6845f 0x2ae211fcc3b187a 0x11042c742438212 0x9ce366851e849b) (w 0x215a13ec0a11b55 0xd1c333427f983a 0x4f40b68929073e 0x266c248428d8cba)) (q (w 0x15ec6468d61125a 0x2d3c34d821100f2 0x1f3c146851504fa 0x57c018826304c2) (w 0x193a03cc1bd02ea 0x6f40df8079005e 0x9642304079805a 0x315c05d407980f2))) (q (q (w 0x326a03cc079051b 0xb741c081cf071a 0x6f45f080770e26 0xdc3cf87fd100a) (w 0x322c0db87128533 0x119c5f080771006 0x2a6c14c875b0b86 0x24c448e84410686)) (q (w 0x1b7c21d843f0bfe 0x76c1d686e70dba 0x1cdc08489450372 0x22aa0dbc0371022) (w 0x4dc401429996a6 0x63c22080470686 0x38c08e843b087e 0x22ac03b871300e6)))) (q (q (q (w 0x3ec0de8be10376 0xa640db8813061a 0xf52023c0370dc6 0x1c4c4018107072e) (w 0xe6410140fb806e 0x25440681379a3e 0x156c472869b01f6 0x290c31386830cfa)) (q (w 0x30408c8737128a 0x22ac03b87130202 0x201c0de8be10376 0x20443ff879f100a) (w 0x11c5a880c3006e 0x1b8c2bd80370fc6 0x13cc4c8404780f2 0x81413e81e5099e))) (q (q (w 0xc545a588fb0342 0x13440b7817302c2 0xe5c2fc85e50986 0x25144038713020e) (w 0x1f8c40887370212 0x11ca04ac0371006 0x17fc48e88ef0a16 0xec437386df05ba)) (q (w 0x15640dc81db0ba6 0x584232875b1026 0x271c220812f16a2 0x1ff4402880d192e) (w 0x4244a2813d0f3e 0x1c4c3f188110e6e 0x98404a8263006e 0x5bc0b988fa812b))))) (q (q (q (q (w 0x11c308809481f7 0x11e03c86e30af6 0x1502097c4530859 0xed42cb83610b32) (w 0x7dc2a8418f84f2 0xc45a441a183ea 0x242a168c1f503ee 0x82c02f42d388ca)) (q (w 0x338c5af8bcd0862 0x12dc0fa81f707fa 0x21b4410881d0f5e 0x201c3d387ef0342) (w 0x119c3b380ab05b6 0x11040d0886d0dde 0x147c44c851d0c96 0x201a02fc52b123a))) (q (q (w 0xd843178969056e 0x1b3402f883f076a 0x21b42bc86ef0a3e 0x7dc0fa87c50342) (w 0x145c436405f8882 0x3845d342b78342 0x17c0fb81f505b7 0x17c51382b680bf)) (q (w 0x7d40fb81a10af2 0xb440fb81f505b6 0x524631880680bf 0x7dc2958935159e) (w 0x11041858c7b03ea 0xb4c168883f1216 0x130408f886100be 0x17c16984c5061e)))) (q (q (q (w 0x15e4651851680bf 0x7d4490805f01c2 0x7d45d3886d03ee 0x17e16881a103ee) (w 0x47e0bd84671209 0x5ee02f8cab13ed 0x18820d0c85d01bd 0x99c07241f580be)) (q (w 0x2dc44a41f780be 0x147431b80bb1662 0x97c58942b791da 0x306c3f5425f8a3a) (w 0x6d411782170006 0x85e02f8312836b 0x235a117c05f11fd 0x17c4d642d180be))) (q (q (w 0xb6e02f89f085a7 0x32008c05f0021 0x17c003400d80be 0xb7602f8a14800f) (w 0x2af2172c05f0d55 0x17c5a3430b80be 0xc4e02f8b44861f 0x2e22064c05f0191)) (q (w 0x17c0f2431580be 0x64602f819083cb 0x2fea196c05f13e5 0x17c5f5433580be) (w 0xcfe02f8b9c8677 0x2b6a1a6c05f1351 0x17c4f7435580be 0xda602f85e086cf))))))) (q (q (q (q (q (q (w 0x17ba1b5c05f0c39 0x17c5bd436d80be 0xec602f88c286e7 0x311a1e2c05f1ae9) (w 0x17c6b743df80be 0xfd602f8b8687c7 0x34ca1f0c05f07c1 0x17c5ae441380be)) (q (w 0x105e02f8da6882b 0xb1220dc05f1b51 0x17c03742c580be 0x107e02f8bd280df) (w 0xf2210c05f1a59 0x17c509403d80be 0x10a602f8c0a8847 0x32c2225c05f0c15))) (q (q (w 0x17c606445380be 0x11b602f8cac88d3 0xba2054c05f0151 0x17c5fc42e980be) (w 0x11ce02f8c0e88e3 0x37223ac05f1955 0x17c01340dd80be 0x18e02f8062804f)) (q (w 0x39203ac05f00e9 0x17c11f40e580be 0x147431b8c1680bf 0x9ac05d871b0436) (w 0x200c01b885104c6 0x11de08482a8847f 0x1eb423dc7571745 0x27c050809d1672)))) (q (q (q (w 0x214406f867100ee 0x216223ec803006e 0x7ec152800117ae 0x23ac38d8bb31316) (w 0x214c28f826104ba 0x2144401823f006e 0x18f441d447f8fd6 0xc410a815f02ea)) (q (w 0x11f44294215827a 0x85411f847f08fb 0x11f611f847c842b 0x214c338847b1671) (w 0x11f4018826301be 0x27c050809d0f5a 0x8540de885100ee 0xabc12e8bb2842b))) (q (q (w 0x41ee88ae88f7 0x76c60343dd8fd6 0x188c44c83dd10b2 0x288c156873f0a3e) (w 0x11ec42b82150fd6 0x215a10ac2630ae6 0x36fc09843dd8af6 0xe0a23dc359025a)) (q (w 0x290c61742038406 0x37c342872f1a6e 0xab45af4383945a 0x2c4223fc25d08fb) (w 0x44c2e3448384ba 0xbcc17a8ae2890f 0x147c36680e10933 0x98c3e544b785ce))))) (q (q (q (q (w 0x12de0168837096e 0x12de25b857b1065 0xbc4371821b0bd1 0x98c3fe803705ea) (w 0xbd44bf44b7896e 0xdc070827305e6 0xb7436185aa84e7 0x1b2c24c88370a26)) (q (w 0xbbc1fc83f10cfe 0xbd641982f305da 0x9ce139802d0ff9 0x1104037842b1029) (w 0xfc420188190942 0x1b4439c86850d22 0x9cc41b84990372 0xbbc2bd883305ea))) (q (q (w 0x209c17982ed05e2 0x9ce41180e1096e 0xdf41fc88a31031 0x1a0447283f11122) (w 0xbc4177851f0a5a 0x20ac3e582e705e6 0x3c43bf42e784e6 0x3c617384870b8e)) (q (w 0x37c01b80310ff9 0xe64078871485cf 0x20ac17882ef06fa 0xb9c342867104e6) (w 0x9ce03b85c281e3 0x2162078c0f10fc9 0x12245ac42e7805a 0x2240a881ae85db)))) (q (q (q (w 0xbc623384a685df 0x28c2104c2091165 0xbce07884450886 0x131c2b384491a21) (w 0x24404585c085eb 0x98c62b408b81e2 0x7cc02380528123 0x11e0168ba5125e)) (q (w 0x11c016859b1691 0x12d41118b4880a7 0x315402380530af6 0x2f6462a4047805a) (w 0x11c3f04053805a 0x6da023c09100a6 0x30c4098c55012a 0x1f8c404892f008e))) (q (q (w 0x8144c54053806e 0xdc0b780fb1696 0x315440481b718aa 0x24bc02380c31026) (w 0x315460c80370fc6 0x24461b80528123 0xa645a780fa80a7 0xdc62a80c300a6)) (q (w 0x3840188047125e 0xc601b80311012 0x100c2a34037832a 0x14e01880de808f) (w 0xc428e40918bae 0x30e0188514812b 0x321a07dc0310acd 0x37c3388641084e)))))) (q (q (q (q (q (w 0x3c44ac41958062 0xa9c48881ac836f 0x33439242058062 0x31640e381c510a6) (w 0x1e3a111c76d0f1e 0x203413c876d1406 0x9846b042998062 0x214c662811309ca)) (q (w 0x1e3c111857b0322 0xc409e82990e92 0x1c940e28a568447 0x214c32885d708da) (w 0x88c444801f197a 0x1e3c43187b90026 0x1d2440682790eda 0x5bc0bb81650532))) (q (q (w 0x1fd40788031027a 0x214c2368724803f 0x1e3c62c81c7038a 0x7c43a42238eda) (w 0x7c04d80ba803f 0x88c3c7813d0df6 0xc4009816f02ca 0x2ee01884c8803f)) (q (w 0xa2a0b2c0311889 0x2192111c6fb052e 0x2c4ea8283026a 0xb24111801f01d2) (w 0x302432140e9803e 0x1372111c74910a6 0x19b4406428b8062 0x1e3c08986fb01d2)))) (q (q (q (w 0x132214bc7f50062 0x9e400f81bb0202 0x1bec074880d0fea 0x21f200fc031052e) (w 0x19c410140e996fe 0x296414bc03101be 0x113442984a3070e 0x1ee40608441116a)) (q (w 0x7c08c884510c6 0xa66491815b0eda 0x203442286c70df5 0x1db400f800519d2) (w 0xc414c892302b6 0xd8601883608533 0xfc643a8aaf01c1 0x133406f86851812))) (q (q (w 0x290c37d44438062 0x4c221841b110e 0x211406f86850e92 0xc414c84cd003e) (w 0x88e01882228887 0x211406f868507e1 0xe1c19a43f18062 0x10241ff8887052e)) (q (w 0x88c0de807707e2 0x4c26684430e4a 0x1d2443187b90182 0x56c00f88450532) (w 0x12941c382968447 0x1dc1f883f907fe 0x30400584cd02fe 0xa643a488630f72))))) (q (q (q (q (w 0x7c4228223056a 0x214c60482f482ff 0x5fc4298c6f0062 0xa6400f82230eda) (w 0x133408b85be82ff 0x2c00980051812 0x5b414c801f108a 0x88e018817f101a)) (q (w 0x5fc406816d050d 0x12941c38202850f 0xa1c55783f907fe 0x40406f86710d0a) (w 0x3040de81bb00ee 0x7c42288630f72 0x20340b682990e92 0x37e018822302fe))) (q (q (w 0x94a0bfc0310a69 0xc412842238062 0x94e018825484a3 0x6ba0d6c0310359) (w 0xc415341af8062 0xa1e01882a884ab 0x12ba14bc0310555 0xc426342998062)) (q (w 0xaa601887a6854f 0x145a155c0310d4d 0xc44e742f58062 0xfc6018851e866b) (w 0x14b21ffc0310a55 0xc429844438062 0x121e07886ba889b 0x173a244c0f10b99)))) (q (q (q (w 0x3c4274449981e2 0xbfe07882fe894f 0x1e82257c0f10c7d 0x3c42e044b781e2) (w 0x136078804c8983 0x28fa261c03114ad 0x3c454744c581e2 0x13260788a4a898f)) (q (w 0x2312266c0f115ad 0xc42ba44d98062 0x137607886b889b7 0x2f5a272c0f11411) (w 0xc452e44e98062 0x21e078808689e7 0x2fd2285c0f11375 0x3c40ac450d81e2))) (q (q (w 0xd6e078835a82b3 0x30e2287c0f10c01 0xc42d0451581e2 0x14760188a0c8a2f) (w 0x2fa228fc0310b4d 0xc42dd45218062 0x14a601885288a47 0x2eb2295c0310b79)) (q (w 0xc436a452d8062 0x14ce0188c2c8a63 0x31229ac0310df1 0xc41df40c581e2) (w 0xd2e018834a877f 0x17a21fdc0f107f5 0xc401c453d8062 0x114607884508073)))))))) (q (q (q (q (q (q (q (w 0x2b22a4c0311ab1 0xc42a040ad8062 0x152e018860e8a83 0x2e822a8c0310c19) (w 0x3c431d455b8062 0x15a601886928acf 0x157a148c0310521 0x172a2afc0f10062)) (q (w 0x190a2b9c0f10062 0xc40b345758062 0x26e018809a82cf 0x122035c03100d5) (w 0x260a024c0f10062 0xc40be45798062 0x3de07880f682fb 0x89a095c0310255))) (q (q (w 0xc432342278062 0x436018810c8b03 0x4a205ec0310179 0xc4183412981e2) (w 0x17e018805e860f 0x65a12fc03104bd 0xc405541978062 0x68601881a08157)) (q (w 0x45a081c0310205 0xc433741178062 0xf0e01883c28b07 0x6ca2c5c0311ab5) (w 0xc436341b38062 0x164e018869c8b1f 0x63a0ebc03103ad 0xc423b418f8062)))) (q (q (q (w 0x3c6078847a88ef 0xd2177c03105dd 0x9bc05d40318062 0x11ee09e817e806b) (w 0xba22d0c1a3173d 0x2940c842e9814a 0x11ce239844a8323 0x1e143a881650f29)) (q (w 0x169e2c3828c8b47 0x12da2ddc5211111 0x95410e827b0982 0x9ee11a828c843b) (w 0xfb40268a9707f5 0x14ec41e404d821e 0x42417a80bb00a6 0xfcc342805287db))) (q (q (w 0x246048858a87f7 0x13e15d804f0579 0x8f616b823d0901 0xcac00c84450189) (w 0x4c409683e507aa 0x12c32485fd11c6 0x72c5608255040a 0x544078404b820a)) (q (w 0x233c1f283d50032 0x175c4718131035a 0x6608281cb0bfa 0x544222853b09e9) (w 0x18e426082ff0502 0xf5c07985eb0be2 0x4b4197801d018e 0x31614981cb0262))))) (q (q (q (q (w 0x1114194821d0a1d 0xf941ea81510042 0x182435281ad119e 0xa4c06285f70bfe) (w 0x19244b2840d050e 0x41402580190dca 0x1d1200cc4110396 0x52010c72103aa)) (q (w 0x9ac383404b816a 0x14c4718491072e 0x1cf422383350e92 0xab406940b58e9e) (w 0x3162458bc504d2 0x31e267857b09c1 0x1e02069c69f1b39 0x3c608081130382))) (q (q (w 0xa5c078813d0bbd 0x9e410881fb006e 0x14bc27b403783ce 0xc0406384cf046a) (w 0x7ac01b82f905ee 0x23ec3ce80e103ce 0x2a0c11b403784b2 0x79c17c81eb006e)) (q (w 0x5fa063c02d006f 0xab439d40f18226 0x3c40e1810587be 0x267409e816b0cc2) (w 0xdc56e86570f3a 0x6b60f382f905f6 0x1ea41da81b90209 0x31c47c857b106a)))) (q (q (q (w 0x3840d681e70f3a 0x12341b040c78cb2 0x4160d481a7155e 0x26720d4c2610e2d) (w 0x9640de411f823e 0x6b610885df027a 0x31a0dcc4650c3d 0xd5c26d41c18026)) (q (w 0x14c33883890702 0xc8c26080f6840b 0x109c1be83810046 0x354a011c2ef029a) (w 0x99c58840ed81da 0x876154881281ef 0x1db211ac1010265 0x2da11bc7730522))) (q (q (w 0xa32053c0a7189a 0x71c5d9425584c2 0x9661338c3b16be 0x31613480c51765) (w 0x216439581cd0f29 0x7b627281ec8503 0x21444018cbf0129 0xbe406e84a08523)) (q (w 0x2bea06ec4670872 0x30cc1c24293818e 0x99414642979a3e 0xaee28c84ca84cb) (w 0x341a15ecbd11ae1 0x199a16bc1bb0232 0x2a0416b815d02b6 0xac682812485af)))))) (q (q (q (q (q (w 0xab41338b78824b 0xbde19a887c85df 0x56c0dd80d70331 0xbbc3a381cb0f1a) (w 0x6ec09281bc81af 0x124429b8c42824b 0x99c1c3869916f2 0xa40df40bf817e)) (q (w 0x5743338099017e 0x45c02988e3024a 0x1e3406b82bd1086 0x28743f981090396) (w 0xa617787470916 0x220413783ed0b25 0x1fcc0848b570176 0x29dc1d6802900e2))) (q (q (w 0x1d1c50e80530d0a 0xa63f9848b05de 0x16ba038c56303d9 0x1c4441825d1856) (w 0x134c26a84910882 0x9a42ab887d0736 0x100c20085170472 0xac4156888116f2)) (q (w 0x30c3a388e30dba 0xa439181d500a6 0xbda014c85f0f6a 0x1d1c6b988430892) (w 0x1a3c0e9872303a2 0x1c8c13580290ed6 0x2fe014876b03a6 0x35e20182b11101)))) (q (q (q (w 0x1dac0e88747017e 0x112426d80298052 0x335433340bf9086 0x15ca092ca81124a) (w 0x1dc14689e3022a 0x30408c81bf05c6 0xd741e481f70cce 0xc9c029869116d2)) (q (w 0x1fcc42f87b5017e 0x210c092880b1502 0xa9c16b876b1ae6 0x210c16b876b0892) (w 0x2de205fc0291ae6 0x65a08ac2ad04d2 0x2fe05f87230052 0x496439857b1491))) (q (q (w 0x16cc42140bf817e 0x1e3401487f30226 0xe5426d415d817e 0xb4621826310fa) (w 0x161c146815d1016 0x1e343f981130052 0xa40bf415d817e 0x1fcc05f878d0226)) (q (w 0x44c099880a832f 0x66605f878d0fe6 0xac444085591a99 0x66401688830052) (w 0x116c06d876a83db 0x65c09e81ed0882 0x36e0cc802d1106 0x169c0cbc25d16f1))))) (q (q (q (q (w 0x44c014819d01f2 0x1dac05f878d0fe6 0x169a07cc44108b6 0x3e20ccc1130052) (w 0x1fcc089802908f6 0x1fca07cc0bf0f1a 0x65c05f878d0332 0x3e444180db0c3e)) (q (w 0x4f401c40db8882 0x1a94309898901f3 0x36c01483e502ba 0x2fc3c687f30226) (w 0x23c26640bf81ae 0x1484131887c81af 0xaca06dc1250052 0x1622092c0bf0466))) (q (q (w 0x84c07980bb01a2 0xbfc03885990be2 0xd641e9820d094e 0xf944b2840d0656) (w 0x1b7409681310a8e 0x30c20885f70d36 0xa442f87b5084a 0x8cc44080db051a)) (q (w 0xa3c3f980bf0e8e 0x4cc1794071824a 0xf944b2840d065e 0x1a6c36e813111fa) (w 0x1c442180c30bee 0x10443f9802910be 0x2fc3a382331102 0x1e32038c125051e)))) (q (q (q (w 0x1ed4421801906e6 0x8cc44087f310be 0x202c3b580bf0e8e 0x6401a8c908033) (w 0x1dac3f980711016 0x2fc3a387f30212 0x147418388828033 0x8cc44084110052)) (q (w 0x6605f87470032 0xa32038c25d0519 0x2b9c14640bf8442 0x1fa46c9817e81a3) (w 0x154c34d40db8066 0x33c33a84b6824b 0x239454b8455071e 0x110c15380fb0d02))) (q (q (w 0x1a0465940cf87e2 0x5763f883f10212 0x204a0cbc5330e25 0x6664008cb90556) (w 0x4c17c80c70a01 0x8a40bc82ca833b 0x148443a41ed8cca 0x1fcc1a587e883ef)) (q (w 0x16842af839e8443 0x1a142eb810d0ea6 0x14c34883b51512 0x77c0ee82528453) (w 0x8e61fc81168467 0x75a129c0330eb1 0x32e42c142bd9232 0xb8e4c4893a85af))))))) (q (q (q (q (q (q (w 0xa9a177c5a10b15 0x2e2c2d142f3925a 0x2104035880885ef 0xc062c2886a80d7) (w 0x15a2183c1510d15 0x2ac2193c9f906ee 0x1aa424384890636 0x5f408681b10956)) (q (w 0x1a442ac834b0256 0x14c40986130d0a 0x1c4c39b80cd012a 0x1ffc402879f1022) (w 0x115c24941b1876a 0xc641bf43298712 0x1224272808f071e 0xd0c2a184ab0d52))) (q (q (w 0x110421d843d075a 0x180c60f408f89c6 0x12ec25e8a068633 0x3e607c817e8657) (w 0x35e14c80d702fd 0x35c088810b0931 0x100c08980f881af 0x11941f085a88217)) (q (w 0x16440b483528223 0x119c25184a107ea 0x103c205835a82d3 0x156422383c30556) (w 0x201440888131002 0xcbe06186ed0d36 0x213c3a280cd0e41 0xd4e4c482bc8697)))) (q (q (q (w 0xd662018d4b10e9 0xd6e1d685570b91 0xd762178b210901 0xfcc06483f905e1) (w 0x69421d83ad077a 0x1f02064c467027a 0x69651e8a510752 0x81634b820508bd)) (q (w 0x9064bc824118e9 0x1f0a102c3d10409 0x77c0f187b509d6 0x1c4c11c836a83bf) (w 0x14cc09987ff1002 0x14c2eb81130a62 0x1fec681822e83c7 0x156c1b88d650942))) (q (q (w 0x1f9c3f487e30eb2 0x78c3fc805d008a 0x30c02986ed0bae 0x44c09941e381c2) (w 0x1cdc4a283ec845f 0xa64041871308da 0x8bc40887ff0226 0x340c1a6423983c6)) (q (w 0x35146b282f18942 0x1f8c02987590bae 0x8e402e80450fce 0x26a022c0e103c6) (w 0x1f8c0198759027e 0x1162bd804480bb 0x78e1ea88fd1a21 0x359211cc2150519))))) (q (q (q (q (w 0xe5c680437184aa 0x20c5c2828c86fb 0x44c09982990b0e 0x100c07c437f81c2) (w 0x1fec2cf8b0681f3 0xaf448c8d370326 0x11406186dd0346 0x9846b2404586fe)) (q (w 0x161c1b882988713 0x3842bd837f008a 0x212c2ac8848808b 0x101c26e43718a7e) (w 0x231c014829086ff 0xe3e11780028523 0xd5c67d439b808a 0xcd418b831b1676))) (q (q (w 0x14402986850a0e 0xea62ab854086af 0x19c459f89d906ad 0x313440180a700a6) (w 0xe6c402879f101a 0x11400181130346 0x200c0e68b84877b 0xef41468045071e)) (q (w 0xf4e1f68736877b 0xc178846d07f2 0xf143ad43d58ffe 0xef41ea8713038a) (w 0x68c053813d0736 0x71602280030226 0x5341fe81370361 0x71440081171486)))) (q (q (q (w 0x29c02986710d0a 0xef402280030226 0x3134406879f100a 0x29e1cd88110346) (w 0xbc421484190699 0x29e2bd80a6826f 0x53625189c7074d 0x72439b82ad13c9)) (q (w 0xf5409b88108363 0x16841b041c58ffe 0xfe4250836b0882 0x1c4c0e281031002) (w 0xa341cd87ff0362 0xc08983bd014e 0x9ac38940a7808a 0xe6c40180a7039a))) (q (q (w 0xe946014103808a 0x7240e187130eb6 0x70e3ff806f0e6e 0xd54409831b0451) (w 0xc8c47384a106da 0x44c08b81a107f2 0xed440287ff0006 0x29c08181c31002)) (q (w 0x2142022c0450736 0x69c12840298052 0x29e10d80950c6e 0x25431b81a70521) (w 0x11602280e08207 0x21420d0c2ad14e1 0x4a443d40198032 0x1a540d581dd10b6)))))) (q (q (q (q (q (w 0x23ac10d87f104f2 0x4a604a863707e2 0x8120e1c46f0b55 0x35c0fb89ff0126) (w 0x53c0ee884f10ea 0x9e434a81ab027e 0x154c34d821b0fe2 0x25431b83f111d6)) (q (w 0x11400c81290b2a 0x1143f840d7884a 0x9e451d88408253 0x17641c780d70252) (w 0x35e00c8045012a 0x12642d804910f5 0xa3400c887503be 0x70c5e4843c8357))) (q (q (w 0x6ac3b481c388de 0x44c4c489f5027a 0xa3400c821b0252 0xffc4c780530bae) (w 0x12443a41ab808a 0x1220e2c1230093 0x7140d3806703c2 0x29c2c540498006)) (q (w 0x175c0d580030226 0x29e146801900a6 0x14c2eb889f1311 0x29e05380450252) (w 0x71c3e6850905bd 0x19544278875095a 0x263c2ca80870d52 0x2dc0f0827104ee)))) (q (q (q (w 0x19c31a83ff0092 0x29c00181030226 0x64022828d01ae 0x11469c88788093) (w 0x854117811301f2 0x11444f81290092 0x4a402985d71312 0x21e12e8ba680cf)) (q (w 0x68c6ae80a7855a 0xabc12e8b6c81af 0x35c03340f98562 0x27fa024c0450092) (w 0x53c09e8279011e 0x21d43d8885b0296 0x14c33880c30d36 0x19e43d83f10d9a))) (q (q (w 0x34e4047c10b10f1 0xea2081c0450fe2 0x11bc66c85a9075a 0x4f4081827900ce) (w 0x227c3f881a3129a 0x124022884f008a 0x12602287f101e2 0x19e14681130b0d)) (q (w 0x21e42018357167d 0x40e42d87b110ea 0x35e02280d70091 0x19c40018d390205) (w 0xe3c0d3804500a6 0x44c04841038092 0x35c14681030123 0x11442780490006))))) (q (q (q (q (w 0x14ca06bc2630093 0xa1a081c7210226 0x35c033410b83f6 0xe3c06bc0450fe2) (w 0x19ec02084008253 0x52c0a9831b099a 0x21e4201850707e6 0x48c36e86851a72)) (q (w 0xc08980c300a6 0x4a40228263051a 0x10606b81a70092 0xa3402080910005) (w 0x213c06b804904c6 0x98c1464041808a 0x6bc0288b3e8093 0x11440440518112))) (q (q (w 0x5fa020c0410113 0x44c3f84091913e 0x11b408140d7808a 0x11402985d70082) (w 0x40c1fa8c148207 0x14c0bf85d7027a 0x68c020811f008a 0x242081c0450fe2)) (q (w 0x35e06b8103008a 0x18a081c4f10621 0x2e12031c4790c3e 0x3c0ce411f8a66) (w 0x222091c2fd0012 0x192c00181131572 0x1c7a094c0d7012a 0x119c4fb82ad0f12)))) (q (q (q (w 0x27da0a5c1a30942 0x28f40a682db08ce 0x52c1fc83f3075a 0x1040d1825d04c2) (w 0x14c34280030226 0x3244a6414f81ae 0x44c02081a30b16 0x14c34285d70006)) (q (w 0xfd43b440c9808a 0x2cc405b813d027e 0x44c02081a30192 0x32602280890006) (w 0x35c064814f0519 0x4f41fa414f8252 0x2cc44fb80b7033b 0x1bc131828d04d6))) (q (q (w 0x44c02081a3029e 0x1c4a0a7c0d70006 0xcfc1d941a78362 0x278a0d5cd15055a) (w 0x290404183af0e3a 0x110405b81b30a46 0x54c08687b10642 0x270c6508c97029a)) (q (w 0x1a142eb81130346 0x6aa0d8c0530d22 0x7920d5cd3900c6 0x168405b8077055a) (w 0x9840d381b10356 0x44c020825d1a72 0x53c09480d70006 0x44c0354129808a))))))))) (q (q (q (q (q (q (q (q (w 0x2da035c0530bae 0xa0d3cb31113e 0x11406b814f00d6 0x6ac094828c8357) (w 0xa320d5c2630253 0x4a413581ab034e 0x44c02281a3029e 0x35e09180d70006)) (q (w 0x175c3f18113023d 0x6740bf411f80a6 0x4a602080330226 0x175c0d181131991) (w 0x4a408f804500a6 0x1d641c48d44829f 0x175c08f8129029e 0x297c0a6411f80a6))) (q (q (w 0xfe459d83ad04c2 0x14c34284a10946 0xb6c12e814a8253 0x118c233826113ee) (w 0x68c08f80030252 0x174033811f8082 0x17608f828d0082 0x174044838f0191)) (q (w 0x369202ec11f051a 0x5341fc83630f2e 0x2a2033c4a10946 0x119c4e382e502d2) (w 0x2a606b804100ba 0x2cc40898b6f035d 0x9ac131828d0b0e 0x14c2eb805d0346)))) (q (q (q (w 0x9ac4fb40c98152 0x17403780a90192 0x24202ec0410346 0x1740d1833b1a6e) (w 0xca048c0450082 0x65a054c0410226 0x17404880a90a56 0x952048c0530bae)) (q (w 0xcc022805d00d6 0x227c15b406b8082 0x8bc69c40a98346 0x22405480a70362) (w 0xcc048811300d6 0x35c022805d0082 0x1ac2d080f080d7 0x33469b408980ba))) (q (q (w 0x1d6406d865b0ff6 0x68c04487f30fd2 0x1ac2d080d70082 0x152c3f4409180ba) (w 0x17406b80910112 0xbbc12a408980d6 0x1ac08980530bae 0x246044800300ba)) (q (w 0xadc156825d1b01 0x44c05b809113ee 0x1ac2d080890006 0x1ae02e80d70346) (w 0x2dc044cb310091 0xcc089826b113e 0x17402080450346 0x9ac035404580d6))))) (q (q (q (q (w 0x1142d085508123 0x222048c09100ba 0xc08980b704d6 0x168403581a30122) (w 0x10e2022c05d008a 0x4fc40b875f08ce 0xbe417d813d02a6 0x20c0d4828c80bb)) (q (w 0x44c05b806b8b16 0x1f9c02985d700ba 0x10602080450ffe 0x177a022c44109b5) (w 0x33840dd405d8432 0xdfa044c695027a 0x2d4c332409187fa 0x2ea413185b08153))) (q (q (w 0xafc108835c8193 0x21044048d3b196e 0x36e020878a81af 0x7c32f8b4f0e91) (w 0x181c1588764803f 0x238c43a8521072a 0x125a08fc84f00a6 0x358402241298846)) (q (w 0x1cba022cc7f0d82 0x1e4c4b389650a72 0xa5209fc5530dba 0x16dc390414b82e6) (w 0x1d943b48a8108b6 0x9ac056414f90f6 0xe2056cbd1029e 0x6ec0a7c1010eca)))) (q (q (q (w 0x2b432c8b5302de 0x98c1468a830686 0x12d406d814b0192 0x8c2056c11f109e) (w 0x2bea08fc3df03e6 0x2bea094c4b50252 0x25dc0944153823e 0x2b605680db096a)) (q (w 0x1e4c094cb8b0b01 0x19920cbc04102d3 0x16044cd8b53169e 0x6761308d6101f6) (w 0x12242d486a91521 0x4cc2ef810f0432 0x68e13c83f10d9a 0xac0718ccf0071))) (q (q (w 0x6ec0de843b0202 0xa340ff81a3027a 0xb5c15281dd033a 0x238c32583190882) (w 0x138c0228053012a 0xe041a18154833b 0x65a0aac1bf00ee 0x676056857b033a)) (q (w 0x1dc099822718d5 0x19c40dd81bf02c2 0x238c18c823500a6 0x65c0ce82d700a6) (w 0x2eca0cbc0ad0af6 0x676145873f055a 0x200c13c857b0b36 0x1d8c0a280d4834f)))))) (q (q (q (q (q (w 0x334c00b8bd10912 0xa2c1dc873f16a6 0x12a4255814b0d52 0x21642ac89690a7e) (w 0x9e41f886cd034e 0x200c3d5885310ae 0x138c02081970f0a 0xeaa0a2c0ad0af6)) (q (w 0x9a4064869f053e 0x10409f877c832f 0x32e42ac84008353 0x30c36e88131022) (w 0x266c20180a88357 0x364437b89688153 0xe20d8c66511f2 0x5bc0d9c1bb0202))) (q (q (w 0x2a415384410362 0xfc4366805311c6 0x6c6135858c8153 0xd3c30241c597a2) (w 0x2a2005c00b02e6 0x6ac4718279038a 0x6a400581a900a6 0x2b40a281970af6)) (q (w 0x1d8c16c804e8153 0x1aa400b8bd10912 0x14fc5a984ab0f5a 0x1764366873f0772) (w 0x2541f8828b0a82 0x13e13c85590f56 0x1e1440188570016 0x5140cb80a910b2)))) (q (q (q (w 0x2b427180410af6 0xffc4bd8d108153 0x13405d41458882 0x12e40ee814501f6) (w 0x192c3668319054a 0x2541f8867111c6 0x15ec16b827900a6 0x54e4bb8152828b)) (q (w 0xb5c13c81450339 0x136a0a2c57b0b36 0x16ea0b9cb8b1abe 0xc6413f840303c6) (w 0x5140cc8125033b 0x2b42bd80ad0152 0x9e42ac8030824b 0x20ec42c83dd0333))) (q (q (w 0x2b40a281251006 0x30fc1b841258152 0x98c0a9414584f2 0x4fc0a284a902a7) (w 0x1041f8832f0d9a 0x2a40cb852709c6 0x66442b413f824a 0x4fc401883b10b2)) (q (w 0x2a409281970af6 0xbac29f40a9815a 0xa9a056c0c90952 0x1aa427284af0792) (w 0x259c4b4853f0956 0x1b343c38793081e 0x238c3ca832907e2 0x22414640c980a6))))) (q (q (q (q (w 0x27fc0268ab8824b 0x19c429083950656 0x254325805311c6 0x21d4026c0c30d7a) (w 0x4fe42787b11012 0x358407d804d1989 0xa9414681dd04c2 0xb5c04a864b0112)) (q (w 0x2a402081690032 0x492026c13f0af6 0x1343c28803042a 0x6402080950c96) (w 0x224024404d8152 0x6406d880901f7 0x2022092c0950c96 0x3304146413f8112))) (q (q (w 0x1df404a863704c6 0x1cda0b4c0190082 0x204465c83ed0342 0x3ec09282690af6) (w 0x5a400c80950c96 0x13602680a9024b 0x1e4a054c0410251 0x1343c280a91a72)) (q (w 0xe5c25840a98082 0x5a63c2829b0253 0x5a2032c0650755 0x2a469c87930806) (w 0x2a602680410f0a 0x5a602988e306b1 0x2e9a0d4c84f10f2 0x34e40d441c7855a)))) (q (q (q (w 0x6a602680e1009a 0x19613180650481 0x1da436085550cb1 0x21e43018b3d0882) (w 0x14c47181c510f6 0x1940548d3901c2 0x384427804d0352 0x100c15540a9809a)) (q (w 0x213c43d88791082 0x38469c80650152 0x1212032c04d0352 0x1104480800102d2) (w 0x38402988e30632 0x238c0ce40a99a72 0x71a0b4cd3900a6 0x187c15941c784d2))) (q (q (w 0x71c4cd82a70882 0x30ba0e4c0e11752 0xab465141cd8082 0x6ec08081210072) (w 0x7140d8826902c2 0x14c47181219a72 0x8fc0e481cd0eae 0x6c602680650352)) (q (w 0x328c3e282ab1879 0x1fa0e2c269055a 0x14c47181c504d6 0x1fe11f81c9047e) (w 0x1940d481b11a72 0x12b429e404d809a 0x33c27283750d52 0x103c2c084030c06))))))) (q (q (q (q (q (q (w 0x2b7a032c05311c6 0x136c220890117de 0x33e02687eb16ce 0x5843ce8ad50375) (w 0x59c022875917a2 0x1163fa87eb03ae 0x1140d4c3c30fd1 0x1043bd80cf0ff6)) (q (w 0x11602687eb16ce 0x9a4289899115bd 0xe041398758819f 0xdf4029867102ca) (w 0x1ec0a58a830686 0x64a03dc0410ef6 0x1ec25984b515fa 0x1fac3f185530dba))) (q (q (w 0x1fa40ab83c280f7 0x1fec58187eb00f6 0x1160268045019e 0x1ee3f8857b0579) (w 0x1cd438884110ae9 0x9a43fc8b0704d6 0x1343f5807b1752 0x1fe448b82a880f7)) (q (w 0x1fac03d87fb1302 0x16043fc407b809a 0x33e3f58b671a72 0x2c1c135824d1aa5) (w 0x2ea4134805311c6 0x4820a5c0cf0fd6 0x1043bd87eb0eae 0x238c03d814b019e)))) (q (q (q (w 0x116026804500a6 0x1143f4837d0785 0x52c3fd80cf0fd6 0x1162022c04d00f6) (w 0x1361ca80c30d7a 0x15203dc1230089 0x9842d78d8f0542 0x2ebc146850304ba)) (q (w 0x245ac8089009a 0xc0c009800f05f6 0x27fc22080950c96 0x1e0402988e31036) (w 0x1ec00c87ff0082 0x20e2026c045105a 0x6440d804d0af2 0x136022882d00f6))) (q (q (w 0x11403d80a91035 0x10dc0b440a9809a 0x27fc220804d0152 0xbec416805311c6) (w 0x136022881b05f2 0x1ee026807b0249 0x2a64ea816105d9 0x1fc13482af03f1)) (q (w 0x1ec28081c90152 0x1e0440d80c7009a 0x3c00982f90606 0xbf400482fb060a) (w 0x1cf2026c041008a 0x11fc146407b8486 0x2a623c8d5280ff 0x10da067c40907d9))))) (q (q (q (q (w 0x2f544e483d90206 0x69414482db042e 0x12844e382d102de 0x40e05284650372) (w 0x2400780130525 0x13042ee412185fa 0x135400d803f021e 0x2cc2b9821909a6)) (q (w 0xa34042825f0936 0x30c2f386bd014e 0x216c43c839900a6 0x1c8440488750f62) (w 0x40c0908127019a 0x6e026849701b6 0x159421784510db1 0x11dc00e83cf0d1a))) (q (q (w 0x134c098812d1b42 0x17f434286910c96 0x14c04a82710a2e 0x32ec084828b05ea) (w 0x1d1443c8841196e 0x21d43b487b110b6 0x484031801b1012 0x125c06d85950206)) (q (w 0x224439401b809a 0x2024092c0950c96 0x36c053828d0297 0x32dc567887282af) (w 0x11343b541659082 0x12842ce84410b1e 0xed46d083f9128a 0x1a1408881571082)))) (q (q (q (w 0x323c439415780a6 0x29c14688090e42 0x3320b4c0950c6e 0xacc0b4826703f2) (w 0x6c0abc1570002 0x120c146401b809a 0x206040836082d3 0x11940a6854f0575)) (q (w 0x1b5a0c9c0a5026e 0x2bea0d2c14d0a32 0xd820d8c22d0846 0x71619c8841027a) (w 0x12d40d284410362 0x11a4158830b0326 0x64c0908d3901b6 0x1cdc4bd873c8243))) (q (q (w 0x64e25083f902ba 0x33340c9844102c9 0xac4404869107fe 0x4840298d390222) (w 0x6e026801b0243 0x334a0c9c95309f1 0xa3403081a5969e 0x2d4c0d241b196a6)) (q (w 0x278426441a580c2 0xc8408482f508b2 0x325c3a28cbb0732 0x17f413081a50e42) (w 0x21d406186bd00a6 0x21ec06d88790f62 0x12520e4c01b009a 0xc942b381870992)))))) (q (q (q (q (q (w 0x88c68f80b10416 0xe64042849b08b2 0x14c33885e70e42 0x1bb435e80950c6e) (w 0x216c3d888750186 0x9441bc8514830f 0xbd4138850d0ac2 0x32ec14581f108ee)) (q (w 0xa340c3846d0e8a 0x21ec3b48d3b0392 0x21d43d8885b10f2 0x18dc32586bd1012) (w 0x14c04a80c30d0a 0x13400d80db004e 0x15dc468856a830f 0xc14009899d120a))) (q (q (w 0x6c24b818705fa 0x7262928c9c830f 0x9745a7807519a5 0x17b43144075845a) (w 0x834479820101e6 0xc5c18d83af0d1a 0x9dc098812d0a2e 0x11dc0f88b0d1b42)) (q (w 0x21ec65d81090516 0x1d1442d88791082 0xd443d884fd0422 0x1d440489c30a4a) (w 0x36c124825d045a 0x192c02986850bfa 0x6c0c380950bb2 0x110406b4131809a)))) (q (q (q (w 0x1a44196833b01af 0x1bb404a85d900a6 0x1ba403641cd8186 0xc9400e803f06be) (w 0x84c28682190416 0x88c68f80b108b2 0xe6412f856f0166 0x21ec0e68721010a)) (q (w 0x49c43a885b1082 0x18dc02986710bce 0x30c35e80950bb2 0x61c098828d1012) (w 0x15ca00ec04d0036 0x23cc07985eb0116 0x4b40ff8317040e 0xedc1d785630a1a))) (q (q (w 0x424145847703e2 0x32ec3a28da105ea 0x216c43c884110f6 0xa34404801d0f62) (w 0x17f4342864b0262 0x6c0c38053012a 0x13ec1238524803b 0x4c17c8303018e)) (q (w 0xfe17e8009001e 0x152200ec01b003a 0x58406e406d88da 0x2f44b48d3b075a) (w 0x3682045c80904f2 0x32ec4688593075a 0x21cc43d808b0eae 0x1a14036887510f2))))) (q (q (q (q (w 0x1e2c1f886cd00a6 0x6343b6406d8082 0x2114444865f09ce 0xa32045c0df101a) (w 0x21ec68780a7814e 0x202443a884110e6 0x2c603683ff131e 0x13b450d8317043d)) (q (w 0x14140f88da1089e 0x1d1465d82b9068e 0x21e4420887310f6 0x20243d8887510b6) (w 0x1a14338806d0162 0x1b61ff898f00a6 0x6c026801d104a 0x97421183b2803b))) (q (q (w 0x140c27f40b1896a 0x47c16084590702 0x19c425a80b1051a 0x202406186bd00a6) (w 0x36c09b87210732 0x13ea058cd3910ea 0x11c4251836f06ca 0x36c40481ad0326)) (q (w 0x4f40c740b3896a 0x1da420d82b10672 0x1a4406d80b30a8a 0x1bb404a85d900a6) (w 0x2c442088090186 0xfe01f8d3910f6 0x2c63c784e90e15 0x2ce01f81370a91)))) (q (q (q (w 0x220c3b586e91085 0x6f40348cea817b 0xa34157808680d3 0x21cc43d8d0f010f) (w 0x2cc40488751082 0x2ce01f83ff131e 0x13400d801d104a 0xb741ce84de8037)) (q (w 0x76289836d0ba2 0x594277844105c9 0x4944c680630a06 0xa34404884110e6) (w 0xffc348898f04c6 0x7406d82e900a6 0x376412801b009a 0x97c111850d0515))) (q (q (w 0x216c404806f0e8a 0x18dc1358721010a 0x37e131828d012a 0x35e22983b101ad) (w 0x1d14079c1090ae5 0x176437680df01ae 0x25406180850d22 0x216c43d872100a6)) (q (w 0x9ac131828d1012 0x37400d804d01af 0x6fc080828681bb 0x97c33480770496) (w 0x18dc131828d04d6 0x37e06d80950c96 0x376412801b01ba 0x112c01e87d301d5)))))))) (q (q (q (q (q (q (w 0x4965d4804108e6 0x34e422082b10389 0x98c225803d04d6 0x374412803d824a) (w 0x1cba00dc04d0036 0x9e40c880dd8516 0x331a092c0410efa 0xe0c04084130b3a)) (q (w 0x1df4092878307fe 0x4960208b2f0f26 0x110423380ab0ea1 0xa2c397846d029a) (w 0x9e42a083ad147a 0x4b6020877d165e 0x259c09681990f05 0x1e4c3be81250f2a))) (q (q (w 0x382092c041165e 0x9bc1ad412d8222 0xa2c1f683f305ea 0xbc469b872f07f2) (w 0x1e54274870b08da 0x1e343c9878f025a 0x4c602080530d0a 0x331c39782ad0b69)) (q (w 0x1a4413c85fb0516 0x4c409bc0e100a6 0xe0a0a6c0410efa 0x1e54687828d08fe) (w 0x1df40988783029a 0x263c3c687930f1e 0x2042098c04107fe 0x46c0aa414d87a6)))) (q (q (q (w 0x11d4669811f070e 0x5964068b53034a 0x5940a6c9450299 0x14c338800b0a9e) (w 0x33c20b2c0c30d7a 0xe9c5e8811b0086 0xb6c23a8cd31396 0xb42021cb5308da)) (q (w 0x2ac06a8441027a 0x9e414587490e9e 0x354145874c81ab 0x9c11b816504f2) (w 0x4b42a7800b0086 0x3457d404381c2 0x356156869f067e 0x2040a4828b0e59))) (q (q (w 0x192c0a6827900f6 0x2a403dc09507fe 0x10c070859b01aa 0x1aa424382a88103) (w 0x1564095817d0956 0x203440988111002 0x4ae0d6811e81ab 0x514254897715f6)) (q (w 0xfc436684b901aa 0x204070804309c6 0x206115828c8087 0xa32050c0a10519) (w 0x27c14640d584b6 0x27604e828c813f 0x9b20b2c2570519 0x262c146417d8492))))) (q (q (q (q (w 0x63e4b7828c830f 0xa320c8c9b30519 0xc3c1464193962e 0x6b6189828c834b) (w 0xa320e2cb4f0519 0x79414641d7943e 0x7865b5828c83bf 0xa320f1c6250519)) (q (w 0x2f8414641e597ba 0x7de5b9828c83e7 0xa320c6c18d0519 0x107c14641f997b6) (w 0xbe017828c8403 0xa3204bc0970519 0x92419c42059b7a 0x82e694828c840f))) (q (q (w 0xa32106c22d0519 0x1f3c146421584fa 0x826104828c843f 0xa32113cb4d0519) (w 0x92408f41ed83da 0x7e00f828c823f 0xa3207cc0f90519 0x1d4146406180c2)) (q (w 0x22e045828c80eb 0x706004800f0381 0x82114c9671639 0x13412a884f014e) (w 0x8b62378d528457 0x31fc5a98a810cb1 0x7441168768845f 0x100c26c422d8e8a)))) (q (q (q (w 0x8c6427887910ea 0x6ec21d80e30cb1 0x1b043b4816117a2 0x100c19a844108b6) (w 0x213c43c887510f6 0x15a211fc23101b6 0x21d4420887b072a 0x8fc120c84f10f2)) (q (w 0x15a447c42318462 0x14d44968bdf0f52 0x9a415680d2847f 0x840428c870686) (w 0x14c338826b0e42 0x13442782310092 0x82118cd1301a7 0x134118884f0562))) (q (q (w 0x394594402181a6 0x71432c40d394a6 0x2edc0e28bb48463 0x91e13383148487) (w 0x8b2045c9a70115 0x13406d884f045e 0x21ec1ca89a6845b 0x30c35e884f10ea)) (q (w 0x8b60108019045a 0x4fe04a864b027d 0x97a116c26b0459 0x6411588090436) (w 0x2e9a116c22d0042 0x84115814b0002 0x613580db04ce 0x1c841a38085190d)))))) (q (q (q (q (q (w 0x19c4000884f1082 0x64115822d00a6 0x8b412040018042 0x2e20a5c26b0002) (w 0x21043908569015e 0x213c404887910f6 0x25431b80010296 0x84115804d045a)) (q (w 0x409f8d388003 0x36c01080190456 0x2ec03f8c248003 0x384020877d04f2) (w 0x63447d40218002 0x41c09c81c517be 0x58408e407f9006 0x2edc5a98242815f))) (q (q (w 0x1c41868073015e 0x4401b8a6c80e7 0xde03881c5055a 0x954070807301da) (w 0x10ec071804a80e7 0x5845e884410376 0x35844cd8bb70922 0x64409180490362)) (q (w 0x8dc5ef8cd28097 0x6440e280490246 0x2bc4cd80b4815f 0x12c25f81d503a6) (w 0x30c34d827900e6 0x7ec0c883f10d9a 0x38404a864b054a 0x4010825500fe)))) (q (q (q (w 0x2d4c01b404b809a 0xa2c39f81c50f5a 0xa940fd81910096 0x1fc13c80950c96) (w 0x384026802104aa 0xde000857b0002 0x1d5c1218161093d 0xab45bf8c3c8097)) (q (w 0x1dc02580ed00e2 0x7ec069827b15a2 0x38403882a50092 0x14c33880950c96) (w 0x12c070407384aa 0x19aa025c25500c2 0x2b4403b80a10116 0x12411b818d04f6))) (q (q (w 0xa9425f81fb03a6 0x30c37686bd04f2 0x1b3404a85d90c96 0x19c41ff893507e2) (w 0x1fc039804b00a6 0x6411c802104aa 0x3840268001006e 0x86000857b0002)) (q (w 0x166c145847d0e5d 0x4597877d04f2 0x100c15440378082 0x1e143c980370f2a) (w 0x15ec0208001165e 0x6142be40378002 0xaa43ca404b8312 0x263c10d81c300e7))))) (q (q (q (w 0x1d4409e879307fe 0x2ba412280d880ff 0x155c235819f0b5e 0x1e0c114803100fa) (w 0x1cbc0c1875100fe 0x1a541f6857f027a 0xfc4366801904f2 0x3843c287930806)) (q (w 0x134010877d006e 0x2018c0010082 0x15ec01840378af6 0x46c47d40318002) (w 0x368c4068b5302aa 0x30c35e800b029a 0xc2203ec0530ce2 0x5bc0d181eb086a))) (q (w 0x6fc0dd8099027a 0x2c2718ab90202 0x1f415281ff03ba 0x254325811f034e) (w 0xc400080e1032e 0x166c0cb817d0042 0x1f600080e10042 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,126458871103543),(1,442401),(3,12081004679),(5,1058466319626756211),(6,12081004683),(8,12081004691),(10,657604719695413264),(12,15705309290),(13,126456319893536),(14,76473708761182573487202498),(15,72543629566930249836773400),(16,123157785010222),(17,3724613747799689189566023328769605180508594203),(19,1013430325702025373),(20,128657893703713),(22,2072763),(23,1058448726903808046),(24,123157785854007),(25,15100780598),(26,12012937238),(27,136904231567415),(28,8080367511959618453526),(30,9187564042676491272378),(31,623997044287598296967239122999),(32,1523743),(33,5030631863957386559208968995201079),(34,123158322954272),(35,1585333595798110240),(36,1974318),(37,418867204294189085),(38,123157785010208),(39,304929391602790311550059245335861732532279),(40,100955857984391784306040843),(41,428),(42,8117486221324723585168),(43,119307481538614),(44,16980582587),(46,4243016879570935824395),(47,67707889516603869429465203),(48,120407194689582),(49,9335169517712699531378),(50,2535600816404299777681932413124640),(51,846823530906892690565012635792),(52,8043618173089700053134),(53,10552415829133376012303),(54,5111781310923889784506926216200247),(55,1085491219952844953),(56,1417262),(57,9297870648418910273566),(58,623994324020014185520724910126),(60,1040434328931033134),(61,626472621322836697547952513079),(62,76473708734154927670509623),(64,129205167022126),(67,16711991342),(68,93697617602721985656709167),(70,132506252443793),(71,74961887304722563624861727),(72,36574138604965682947391532),(74,432),(75,1116995521522630702),(77,25840670990362),(78,87420906364974),(79,87420772114478),(80,87420772081710),(82,139103322202307),(83,15436292142),(84,1139547060267360408),(85,4612231017210392829981),(86,111834973452351210989183026),(88,8855148803294935998494),(89,623997044287575776218242826295),(90,9298140881437774774296),(91,247715023680618510),(93,3691397142),(94,777502515631912631258514415666),(95,102815948431406),(97,413),(98,8892339548811185750049),(99,94018043199622),(100,5111781286136519598800753058381854),(102,1139534413803233425),(103,66528171450393),(104,129205166882862),(105,11544027275),(106,93469629595694),(107,623994626251469106222797897783),(109,15436562590),(110,711652307699646494),(111,1085496168493301815),(112,1892466),(114,11543978123),(115,1080987620124197008),(116,100954161428880808236154894),(117,1013431425616298014),(119,126034796605192810220724249),(120,30238717501466),(121,3689614557359649267726),(122,6641602571442917744673),(123,136899802046494),(124,16710483992),(125,93700643066912858895245367),(126,15502893139),(127,63173790476715710720688274),(129,626472621950201671076443054194),(130,103367400765086941483098127),(133,170435509936150),(134,12766687287315840360467),(136,139103322202227),(138,132506855874666),(139,63228026224662),(143,102266058301487),(144,76473745650164372164001847),(145,1925315),(146,5030631863957386559208968995192887),(148,1085454378125107230),(149,6862958998375125966903),(150,139103724904667),(151,12765709912188456771610),(152,5030631863655155104305311701516343),(153,63225878470678),(154,129205167038618),(155,42041865983705432248505455440757710878),(156,6862891436133170233377),(157,139100771524753),(162,916151800548384033570558533687),(166,9150422813661230219319),(167,569520125997540887887797297184),(169,8892389113699881140383),(171,626472622134709650260116324407),(172,222846737750257574251306500102),(174,1035947768780881945),(178,11476983854),(179,563012082338103325),(180,136899801235486),(185,623994323614131752908215287838),(189,557135889348186451694786314273),(190,131952939237423),(191,17594266632214),(195,8633913987296629211182),(197,14563565622),(199,1035921382918176814),(201,102814673100846),(202,3579078194909986037774),(203,1139543212647989363),(204,4612231017210325721143),(205,76171182126842491328790570),(206,871585959134209482797429301280),(208,102266125361210),(210,873797295770058798),(212,8043343419422468915232),(213,9298276029014987399226),(214,12080701486),(215,1288047087694594062),(216,623994324019964645924823834670),(217,8080390061294441136160),(218,623996741465770978869238235183),(219,30226244885682719197118474),(220,1139534415481184370),(224,1597611),(226,87421443170350),(227,16175120537),(228,623994324019960147823627157642),(230,4766935777286334832093678651187325),(235,8670987648018592907310),(237,1693422187489157145),(239,12080758830),(240,7158151939552833560622),(241,87421510311982),(242,1058470171943985198),(243,873792345753075846),(244,873796743799586950),(245,124804368777350),(246,74961481332264697276071982),(247,873793445264703622),(248,1540297597712261145),(249,87421510361134),(250,12550619250),(251,716157013416009774),(252,9298240006267967332398),(256,9298217485518433796142),(257,826974172745810157128567111694),(258,129205704024110),(259,716157013348974639),(260,8671005645371652227118),(261,7158178967747667476526),(262,1058472366940708910),(263,9335169525961721217139),(266,1040424983082360878),(267,116561924391106),(270,9297996749208476647482),(271,102815008645166),(272,8634058079942031622175),(273,166029410222094),(275,87421241843758),(279,1035948321490018449),(280,8486218430369584201774),(281,166029410197518),(282,83020845899831),(283,9298276037809067155484),(284,128657893621806),(286,114859537981668596111482906),(287,41875225666765985545725624927931605072),(289,393712085986813761698077720609),(291,16711295111),(295,106665178554522),(296,166029410254862),(297,15099936796),(298,1187886),(300,8264952079826694578209),(303,126453501255722),(306,16174424110),(314,9298244509318174744777),(320,9298167906337228292129),(322,102816485367922),(325,3691397145),(331,100953939662628507013922830),(332,17594266599438),(338,1396179110363324454),(339,53332488683552),(340,68727597850712),(350,136355549806646),(352,5866582561836069412879),(354,102816283836569),(359,1053962719663906930),(361,1121520016837673154),(362,1080987619922960528),(368,107212987293711),(369,856740954015643670655088713754),(370,1085491220020101314),(371,123157852684384),(372,139104395993307),(376,1013430327178707089),(377,76170591758937147069628448),(378,8121122904),(379,623994323613861535831061430302),(383,1805998431794724936),(384,206724829847640),(387,2028466290540331967985382945153030),(398,129208120270962),(399,13423403142),(403,104576695627672738332885007),(405,202317723639905),(406,1013430875457790097),(408,127243279833567804797796360),(411,7158178972145177116786),(413,1013416579323601041),(414,15705333875),(415,12081004715),(416,134705409581170),(421,9335088435870398873616),(422,1013431426891710658),(424,119860459298954),(425,86447346768493603948060698),(432,63228093358106),(435,8043622688235273306268),(436,1139534415279964305),(438,1139543211977146562),(441,12550660253),(445,9150593953747551846433),(449,711652312129167390),(463,1558308699096301594),(464,15235440754),(472,1085491218274820249),(477,12470512453668838203410),(479,563016481593196636),(480,1044962122310926407),(481,563003285842821152),(493,183632065593358),(495,1474731),(497,1400985),(499,102816485163122),(502,544998782736457753),(504,420),(507,103372308143979643743551510),(509,5906251798),(511,416),(522,11543978119),(523,1013430325702254749),(528,1466539),(529,2039979),(534,1558308699163549722),(536,206716307144808),(537,14161436786),(545,424),(550,58830046847058),(553,1085491220019953817),(556,202317723697232),(560,12550750323),(566,1013430325701976209),(571,170427993604121),(580,1823976541990764550),(586,1711436585662906428),(587,16644882547),(597,23757406307),(602,15436898419),(604,203424281813093),(608,1751918947952836614),(609,1288047087694594065),(610,309519165997517732022256468002),(611,309521583996843522005055995938),(612,309521584144435491191459741730),(621,53332488618016),(622,33853944816845430664527916),(628,68727060914193),(633,68727060914256),(645,247605841542286926641138581510),(646,30225322453892447301099559),(648,277331515939561726010775109666),(650,911161652310523858267926855714),(651,8121024600),(655,8855139800491848597592),(656,62128917250080),(658,1135039063399170220),(660,4612231016111888146524),(662,544988887400046609),(666,66526963794000),(678,990912328773484659),(680,79166984937498),(686,67133518578307852735235195221399896098),(691,30225359365397192252907546),(693,9003029042994028437618),(694,102814673158259),(695,202317723664401),(696,128657558823059),(697,3689614557359649243150),(700,68727060914273),(704,66526963695648),(707,25840670990358),(709,1288055334031802390),(710,106394770402078996147478560),(711,517964540789874717),(712,990912329109028979),(715,517946946456313882),(717,1139547060938580083),(721,76170591488721168286089246),(722,14020088505352482938909),(732,1053963273782337650),(735,7158178958401281769586),(737,120407194837134),(738,102816418185331),(746,3481969),(747,3514655),(748,3547451),(749,134702188085363),(751,517946396431958042),(765,104580717454763507585368090),(769,1585333595798208544),(777,3547423),(779,107212048482320),(790,76170591758938245439946782),(792,102816485294194),(795,3547439),(802,68726658130005),(805,3547447),(812,126453636219014),(813,563008783400542234),(815,1080944184179867760),(817,1053969871657287846),(819,1053922586415644778),(824,3514703),(827,15705358563),(834,3514711),(840,3514715),(847,15235186860),(848,136355549880545),(854,131948911902736),(858,3481963),(859,114852565094406983399596124),(863,15100256345),(866,1139544862251368620),(870,3449203),(884,11585118278274758623261),(885,1288059732145463310),(888,15101198429),(889,12550840474),(898,1558308700170182682),(902,1053969317538635847),(939,128657558593683),(942,12322934006825852723217),(982,1008886590141939808),(1001,1135030815786868892),(1007,716157013348991110),(1119,9298140884736309698590),(1124,247725469443809294),(1130,1139543212648366288),(1134,123709018415257),(1135,76168193357941247314985006),(1137,3514721),(1138,3481935),(1145,4612095886679368613917),(1148,1134987379708313724),(1149,837749804301860922),(1152,16980345005),(1153,3481903),(1170,102815008759955),(1171,986391133402873998),(1172,842260551895662682),(1174,1135030266030686301),(1178,3416411),(1188,8265123215508995563547),(1195,990912328102273181),(1204,13651153631026661179442),(1206,986391134678106271),(1210,129207784136843),(1214,1139544862318485724),(1220,1288059732145463322),(1229,136354475475033),(1234,1058466323049701515),(1235,1657393389933256784),(1247,87421510361227),(1249,136354543018136),(1254,14564253830),(1258,1053962723422060682),(1259,123709823754385),(1263,12765709907790410276893),(1265,247615514018863101733507317766),(1275,711654513233231905),(1279,1585329197751697440),(1305,129205166907531),(1314,170427993702431),(1319,102816283877533),(1329,132506252288153),(1334,8670951592830543413382),(1336,102266662387770),(1337,2028466290842526524908838265741318),(1344,87421443252359),(1361,102814606041212),(1368,1540294300586934342),(1370,1135039063265132714),(1371,12765561280206010277917),(1372,1396179110363324438),(1383,1558304301117038618),(1384,131951059804241),(1390,986403780672577695),(1394,120409073991837),(1405,1058470171877130378),(1408,12550750355),(1409,933942),(1410,124807120519338),(1411,11543978038),(1413,711654512695975969),(1414,11585118260682304167978),(1418,873796744135131270),(1424,129204025663563),(1427,1139531115805270173),(1428,10201784459),(1431,127004197142558),(1432,86871082655759),(1434,1950145503224479758),(1438,12987070844371908952093),(1439,1504264404458881038),(1449,120407194804371),(1459,131947905556534),(1464,102815948423283),(1470,1558330689396105290),(1471,1504261105521393678),(1477,1080950778497736734),(1480,1008893188419747873),(1483,1288055334098952214),(1491,15436513452),(1495,67707889381477186628796509),(1497,123157383315552),(1498,47153494062834282639663137),(1499,702645114417979425),(1504,10200801303),(1506,1008893188151312417),(1511,1008893184392421391),(1512,120407194837127),(1521,87421711687819),(1535,15772237997),(1544,123708548259985),(1553,86865042857999),(1562,119852807479319),(1582,810731502320230431),(1590,199027308847139),(1593,102815747006621),(1598,15828342363011576168470),(1599,120407194738827),(1608,120409074057373),(1610,1117016416606290072),(1611,9150666048178987663504),(1628,1117015865373171770),(1629,126454038732889),(1638,139103926231197),(1641,76171182131329593450250374),(1643,842260551895662620),(1646,203417369329699),(1647,121510666264714),(1649,120409543893151),(1658,104581381609640741120475162),(1664,16173678608),(1670,5387097863744825712655),(1679,1504264402646474766),(1691,10604445719),(1692,2039922),(1693,1035930179346604093),(1697,1504246260704862239),(1712,131956428898385),(1714,79168461332495),(1731,916150590515489564039867416606),(1734,1080943082922696719),(1741,1008905832937685025),(1743,15436333079),(1744,1540357526599172178),(1746,1540357527001825362)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577046 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1f400081ab01c1 0x58411a81ba80ff 0xab41f5851e8117 0x2ad4254869f0a86) (w 0x2be1f886cd04ce 0x2bc56885350e51 0x8dc0e9804b1572 0x2be04a864b04f2)) (q (w 0x2ed405cc2690829 0x2bc1358bb716a6 0x22e08f800b0116 0x22c42b804f10b1) (w 0x2c271802100fe 0x134018800101c2 0x2a0447d400b80fa 0x1f60d0814c809f))) (q (q (w 0x6ec04c815b14d9 0x404069817d037e 0xab402f407f9572 0x65c03e807f00f6) (w 0x192c010811f0b36 0xc400080e1012a 0x4f402e405f8016 0x40408781bb0912)) (q (w 0x12ac354813300bb 0xa940a281dd03fe 0x192c366805f0356 0x138c010809507e2) (w 0xc400080e10016 0x23ea005c0010af6 0x2c9c2e18bd100b6 0x4e463f804e80b7)))) (q (q (q (w 0x1c12027cb5300b6 0x45c08081bb027a 0x13c10e405b9002 0x200c408814d00b6) (w 0x192c49a80891972 0x64018809507fe 0x38402680210016 0x147a000c0370002)) (q (w 0x51418e400b9336 0x1f9c02240218952 0x1d1a000c0010006 0x494000403187da) (w 0xfc436680ad006f 0x1df406d8b2f04f2 0x1bc06e40458082 0xdc13c81990f06))) (q (q (w 0x1143ca80db165e 0x1043be80010f26 0x1162bd8120806f 0xde01b857b01b5) (w 0x1c843b481cf0e89 0x125c0318255014e 0x2ada026c0010036 0x88c15183ef0096)) (q (w 0x21d40428d1f0ae6 0xd2c3b4885b1082 0x40c031848b024e 0x134000801b092e) (w 0x18dc02986910ce2 0x12e4048037012a 0x1d14027c07701e5 0x2024025806910b6))))) (q (q (q (q (w 0xdc24b810300c6 0x1252025c04d0002 0x88c2648567030a 0x21426984d508b2) (w 0x6c4390856f0732 0x30c37686bd045e 0x216c3d880950c6e 0xbfa026c87510f6)) (q (w 0x131433c85a508ba 0xf3418b84d50776 0x7c413b82710a2e 0x1d146d0828b05ea) (w 0x1da469d804d1976 0x216c43c887b10ea 0x125c40480270f62 0x12c00d8001084a))) (q (q (w 0x14c34280c30dda 0x43c05d404d806e 0x1ba40ec86150982 0x84c26a831b0a16) (w 0x15bc0428d1f0432 0x21d40e6872104be 0x216c43c887b1082 0x10409380750f62)) (q (w 0x30c35e801b0916 0x2542ec80530ce2 0x12c02688090002 0x131c22c401b806e) (w 0x36841cc83af0a2e 0x21d465d8721161a 0x84443c887b1082 0x9541a8852509fa)))) (q (q (q (w 0x1a1435e820d00e2 0x270c04a85d900a6 0x16e06187b10002 0x97c5f182670391) (w 0x14344f188f30ed2 0xedc1d783170636 0x368414581f108ee 0x21ec4208cbb0e8a)) (q (w 0x16c08f885b10f2 0x202400d89c30f62 0x254342864b009a 0x12c01b800100a6) (w 0x6c00e80d68037 0x15743a6401b8002 0x8ec084805d0e82 0x177c09981ff03fa))) (q (q (w 0x9e415282330b2e 0x81c0a682c1027a 0x9ac271806f0092 0x1b3404a864b0c6e) (w 0x4070804307e2 0x29c200ec0370036 0x54a025c2ad04d2 0x1b3402580218042)) (q (w 0x384021819707e2 0x7401b801b0002 0x1360a680e08097 0x74010804b0036) (w 0x3840cb83f10d9a 0x401b801b0086 0xf4090803e8037 0x48c00d857b0002)))))) (q (q (q (q (q (w 0x7600081570037 0x2a43a2804f00d1 0x36c0248809038e 0xba41b683f90602) (w 0x406186dd003a 0x37c036401d904a 0x209400e80010036 0x860988000803b)) (q (w 0x11940dc890114e1 0x42a01bc0010222 0x6f40df81870202 0x1c4c1cc8b7f00ee) (w 0x192c029867104aa 0x6c4058801012a 0x1c4c066814c807f 0x14c338803f0eba))) (q (q (w 0x200400d880b0002 0x84406803701c2 0x7201bc01b003a 0x1ea01fc001025a) (w 0x333418f833311ba 0x7410a86a10cc6 0x15ba021c01b0002 0x12e39182970e1a)) (q (w 0xda406683f90061 0x220443e88430096 0x7ec02182c10112 0x30c35e82a50256) (w 0x25432580530ce2 0x400d801d0042 0x74070803f006e 0x41748136806f)))) (q (q (q (w 0x6c3be8037003a 0x9a403e403f8082 0x12e01b801d01c2 0x22444081150061) (w 0x3841b683f90096 0x192c01b803f0092 0x74000801b012a 0x7ec02480428063)) (q (w 0x29407082a50112 0x7043ff87811052 0x10404a864b0062 0xc600e80010036) (w 0xde1df86bf0551 0x203401fc50501c2 0xc440988111016 0x10e000801b003a))) (q (q (w 0x237c33384e90029 0x18400f821501aa 0x25a41f482a8802b 0x21f444187231a3e) (w 0x5404482c11102 0x19c40938b5308da 0x9e41f886cd00a6 0x25432582a503f6)) (q (w 0x273419984a4802b 0x85435084cf063e 0x10c407784c6803f 0x1d1c05580370796) (w 0xffc00a8027046e 0x21f40ee80c30dba 0xfc4366827912d2 0x22444088830ab2))))) (q (q (q (q (w 0xcf415281fb003e 0x210a00ac0950c96 0x220444180150332 0xa940fd801f0112) (w 0x254325833d0256 0x6c00e80210062 0x7407080430002 0xe141c681b6802b)) (q (w 0x50c0de807716fe 0x191432d813d028e 0xec4400875b068e 0x1e7c029867100de) (w 0x4020877d100a 0x202c1358713009a 0x6c01880151026 0xec198401f803a))) (q (q (w 0x137404884d70726 0xd241a28511036e 0x169411e842f075e 0x9dc1388149156e) (w 0x220c05e876b0e46 0x217c3da88811086 0x25432580fa8043 0x8401bc0e1004f)) (q (w 0x114c135844101d6 0x1bb41f8806f0762 0x176402986910186 0x9d42938041012a) (w 0x6c0188001002a 0x16e2010c01f003a 0x128417283f90552 0x9d41a687930f2a)))) (q (q (q (w 0x220415488828077 0x384250802707f2 0x9d4020834d0076 0x6c0188001002a) (w 0x1e0a013c01f003a 0x38201dc7930706 0x220442188830332 0xc400e801f004e)) (q (w 0x9c01d80370036 0x10400a801f0042 0xfc4164015803a 0x20a401b8839106a) (w 0xc400a87ff0f02 0x400d8041003a 0x540228000802b 0x6c2bd80b28037))) (q (q (w 0xf200dc0150002 0x54000801b0af6 0x6c2bd88248037 0x6e3f88015802a) (w 0x1d64232858f0fd1 0x38402b84a10882 0x2ac3fd401d8066 0x11043ac87e3003a)) (q (w 0x6c07080570942 0x1fe400080150066 0x600d857b002a 0x235422083870a69) (w 0x145c2ab84d112fa 0x1e1200ac40305ea 0x54039401b82e6 0x363407440158806))))))) (q (q (q (q (q (q (w 0x6a43fd401d908a 0x8604f81be803f 0x1e0460880eb0659 0xc663e8052804f) (w 0x118201bc2b50001 0x201dc0010102 0x18c434f402d805a 0x40fc808100e2)) (q (w 0x83a01dc03b005a 0x1b1201ec001017e 0x2dc41638b010bb6 0xf601d8001007a) (w 0x13b4220834312ad 0x21e443d8505077e 0x422186b510ea 0x21d40b3887a807f))) (q (q (w 0x10e12a8b0a8083 0xfc020c2370082 0xfe10880190472 0x104022cae50001) (w 0xec01e803f0472 0xfe0e580f8807b 0x1da2020c0590001 0x108c01e404b82ce)) (q (w 0x12e025887a809b 0x1ab2027c2cb0001 0x13c09e804b0986 0xfc02680450082) (w 0x25430981690472 0x201ec03d0076 0xa14000404b8506 0x15e0408000809b)))) (q (q (q (w 0x202cc3370001 0x5dc000405b82f2 0x17e0b5800080bb 0x2031c1750001) (w 0xb0c000406982e2 0x1d60af800080db 0x203dc16d0001 0xb1c000407d82c6)) (q (w 0x206166800080ff 0x2044c2c90001 0x894000408b817e 0x27e49280008123) (w 0x2052c9290001 0x293c00040a78de6 0x2ae51980008153 0x2056c1350001))) (q (q (w 0x64c00040af924e 0x2ee12780008167 0x205ec56d0001 0x269400040bf83ae) (w 0x34e5828000819b 0x201bc03702b1 0xdcc00040d599ae 0x3662df800081af)) (q (w 0x206dc9570001 0x118400040dd86ce 0x38e2e2800081bf 0x2068c0d10001) (w 0x31cc00040e999c6 0x3be551800081db 0x2079c5710001 0x7d400040f995ba))))) (q (q (q (q (w 0x40e20b800081f7 0x2083c3e70001 0xb1400041098c62 0x43e0fc80008217) (w 0x2088c2010001 0xbc00041159922 0x25e04b8000805f 0x208ec2050001)) (q (w 0x82c000411f92da 0x49609d80008243 0x2093c21f0001 0xb9c000407980f2) (w 0x4b610480008257 0x1e12000c1ed0001 0x2cf43ac413185ee 0x1e32099c7f90ff6))) (q (q (w 0x1e1c3c9879500ca 0x1961088425011e 0xf401682bd0472 0x23e01e8d390076) (w 0x4f402f89890261 0x25415e8613009e 0xf4047802d1a72 0x4c6083833e811f)) (q (w 0x17c02141358116 0x10a09bc239026a 0xec09b40438302 0x1da201ec03d011e) (w 0xf411c80450086 0x21e201dc08f0076 0xea01ecda50806 0xab419f403b8092)))) (q (q (q (w 0x1e2c61a80308087 0x21e401e8403076a 0xec42780530d0a 0x7e5b3801e811f) (w 0x23e027808f0269 0x4d610880570335 0x67209bc975017d 0xec061869b005a)) (q (w 0x21ec19388408273 0x14c3488113016e 0xb409e88790f16 0x23c01d81390006) (w 0x2cc05f408f909e 0x31b401140b3826e 0x184c1ca852113fe 0x19c4061869b012a))) (q (q (w 0xcac22186b500a6 0x23a011c0c30d7a 0x15e442140418082 0xddc21540bf908a) (w 0xf0c22383b50dd6 0x184c348887b017e 0x43c04a8053003e 0x10469c84b502e6)) (q (w 0x5a201dc08f0076 0x213c047803b007e 0xfe25a80b28077 0x201dc0490075) (w 0x18c201899b03ee 0x284063811e8003 0x10ec05780210866 0xa9c01c84410202)))))) (q (q (q (q (q (w 0x34403182cf0002 0x624b803b00c6 0x18c00080d10471 0x11407a40018076) (w 0x78406387ad03de 0x6f4010c7570142 0x344000806103e6 0x16b2000c03b00c6)) (q (w 0x1a7c28d8bff19be 0x44403f804d0682 0x1ec09b81eb0142 0xec02b820d01a2) (w 0x48201cc001092e 0x1240ce40418232 0x401680c30d36 0x2eda01cc0390472))) (q (q (w 0x1240548d61047e 0x78c04b80a100b2 0x424b81f3037a 0x13601d8039005a) (w 0x292017c02f0259 0x23e09e80d50cb6 0x23c0e282650015 0x4f4029869119ea)) (q (w 0xbc0148075125a 0x1ec121809d037e 0x4026807500d2 0x213c01d8039005a) (w 0xec03180d08003 0x13c3ab81208017 0xa6005803b00c6 0x2840fb814f015d)))) (q (q (q (w 0x213c01d80630052 0xbe0dd803a8053 0x20201cc40502b9 0xbc58a87450082) (w 0xec0148039024e 0x1d12017c0011a72 0x7dc69c80418072 0xa401d8001005e)) (q (w 0x2945d7842c805f 0x1ec0348075027a 0x89c08d8040809b 0xbc0298691009a) (w 0x469c803b0052 0x2c0104029909e 0x18c03081f3037a 0x102005c0290076))) (q (q (w 0x2c69c884f0562 0xe840f240018002 0x12c19f400b819a 0x8604581210112) (w 0x1601080050179 0x6b2010cd3707ed 0x140274029855a 0x94a002c08b0262)) (q (w 0x6bc3758c350282 0xbe02985d70532 0x1fea002c005009d 0xcc3f9875913be) (w 0x26246b240338fd2 0x1c4069403b835e 0xea020c13700ae 0x14c2eb878b04aa))))) (q (q (q (q (w 0x34da002c005027a 0xee2a8817f08da 0x4240ef80070145 0x125c005825500e2) (w 0x104068400b80ae 0x125c07d400b8016 0x95401489f68083 0xa602e805f0242)) (q (w 0x1dc0bd818f01fd 0x19c05b8463069a 0x14c3c586850226 0x174024813d0006) (w 0x9544fb80290212 0x17c0028001092e 0x15ac02a404b8082 0xa7c14e89f71386))) (q (q (w 0x1b412a83df055a 0x69403f404d8116 0x1c406e405580fa 0x12c026810900aa) (w 0x2c33b80050002 0xcfa005c041092e 0x27da020c08b055e 0x12841a683a30562)) (q (w 0x27da025c103094a 0x1074169834d13ae 0x12e081804b0832 0x210a020c041009d) (w 0xd8467a8845134e 0xe1c0168041027a 0x1a442508441094a 0x12406186bd00a6)))) (q (q (q (w 0x2c002804b007e 0x34dc018403f8002 0xfc02583f9083a 0x34e400280010016) (w 0x28432c40058016 0x18c03081bd0eae 0x2e002806301a2 0x16404f81210101)) (q (w 0x35c3e980a1192e 0x7cc0168127037a 0x2c24b80050002 0x1a411840318092) (w 0x325a01fc00500f6 0xfc01687d304aa 0xc403a800b0002 0x60438049000a))) (q (q (w 0x1602e805b0cb1 0x2005c4210111 0x2c027403181c2 0x10609987ea807f) (w 0x1fe2025c2210ff5 0xd4a026c79301e2 0xee02985d70076 0x10dc2a682f105a9)) (q (w 0x8e422083430b22 0x14140b386b709da 0x1e343a8802d0f2a 0x17c026803b0f1e) (w 0x30c3768211027a 0x15c01f84430d6a 0xec17185fa8077 0x4f402985d70d22)))))))) (q (q (q (q (q (q (q (w 0x1cf201dc057007e 0x22c0e581050086 0x1a841e0802080ab 0x15409a81650086) (w 0x2dc02b833d0116 0xb401485fb0226 0xc02986850d22 0xfc09e80010076)) (q (w 0x4070804900ae 0x15ec00080e101be 0x1e401840218002 0x38a000c0210002) (w 0x24c000400b8016 0xa61c383da8043 0x942005c0a70015 0x1e2a018c4431206))) (q (q (w 0x2c09e80010136 0xee08982988017 0x2e2c02340218042 0x11e2bd800a8087) (w 0x2c8202ac5870001 0xe0402bc4590422 0x168c137811480bb 0x6c3c28b8b0192)) (q (w 0x2cd41cc805c80c3 0x1cba02ec78f0e16 0x174013c02703b6 0x1b742bd879300c2) (w 0x14c06186710d7a 0x401d8795012a 0x17600584e3005a 0x3aa00ac0150f09)))) (q (q (q (w 0x54033c45314c6 0x11c3c980cf0e5e 0x24c00ac05d0076 0x9c030403b8002) (w 0x2cc4271857b0f26 0x1e5400080c30dba 0x1e1202ec00b005a 0x9ac02e4061804e)) (q (w 0x400a8b310076 0x8c0288036802b 0x14c33885d702ce 0x1e4c02180608047) (w 0x14c47180b1008e 0x543c680c30dba 0xde010802d0f2a 0x1bc3c281290b01))) (q (q (w 0x4f4137810a8077 0x1cbc01d85fb1b0e 0xdc2bd8793019e 0x1b3402986910016) (w 0xb43ca801507e2 0x36c3ac40158042 0x27fc22d83430882 0xde3528673167e)) (q (w 0x4f40568b071781 0xee000809b0b0e 0x8c33880251a85 0x2e5c0d780cb00a6) (w 0x1e6c5b380370c26 0x1c42011c7f50002 0x8c3f582f109d2 0x12c3f987f50316))))) (q (q (q (q (w 0x2f2011c03b0ff6 0x654680402581e6 0x4f461180250fd2 0x10f2012c77b0136) (w 0xcc1a6849d0052 0x1a4401287eb04ea 0x26c029813d0ce2 0x4611803b0046)) (q (w 0x543bd818b0016 0x1084022400b805a 0x4f401f4015822a 0x14c2eb858b0047) (w 0x400580030226 0xa612c8b90804b 0x2f141338c5d1765 0x312019c2af0562))) (q (q (w 0xab406e40379b36 0x3dc1588bc48077 0x100c0168072807f 0x1163c2803f0f26) (w 0x11e012857b0f15 0xc41c080570f19 0x19c459880b10732 0x1e3c06186bd00a6)) (q (w 0x30c36e80270e16 0x2c022802d0f2a 0x9402387930002 0x940338044804f) (w 0x1cba013c0270016 0x11c3c98027019e 0x2e00580250006 0x6f2012c21104bd)))) (q (q (q (w 0x266c0da40278132 0x11e05d800a808b 0x12e42989a70255 0x1a40f481e700fd) (w 0x146005804700f6 0x35841b084db1075 0x1cf202bca810172 0x15ec1b0883b0072)) (q (w 0xb44968057008a 0x4f4031807500a2 0xe60058001008e 0xd843b081d30e31) (w 0x744540873c808b 0x29441d8761008a 0x18c03a892d06c2 0xe40168047027a))) (q (q (w 0x79c04040398016 0x1cf40678848808b 0x79c57d40518fd2 0x1a402ec1eb00af) (w 0x11c031807b00c3 0x23c47c40678016 0x1b603d80690cce 0x1a4133833f15f5)) (q (w 0x2c157804700c6 0x15a037c57b096a 0x11c03d806300d2 0x15e2bd84b50016) (w 0x1da439e812f0e9d 0x1f4c07383f902ba 0x1a038c0530d22 0x15c038807384d2)))))) (q (q (q (q (q (w 0x18c09e857b00de 0xabc016804700ea 0x1c202bc00b0072 0x91c03a813d0af6) (w 0x18c016805700da 0x1cc0058039008e 0x11c157805700da 0x18202bc02d0016)) (q (w 0x29cc558406180c6 0x12841fc818b022e 0xe7c1b08cdd0882 0x1b3425c8051076a) (w 0x14c1f886850d22 0x1464e18217078e 0x1f4c09e8067002e 0x1d40318039005a))) (q (q (w 0x19e02b800b008e 0xe43e9813d00a1 0x1b400b805700ea 0x11c031802d00ce) (w 0xf7c06f400b8016 0x34e4005c00b055a 0xe600580e0802f 0x1faa023cd3700a9)) (q (w 0x9c3ef401f803e 0xe4023878a804f 0x11c03181b2808f 0x266c01c884f05e6) (w 0x11c06b8017005a 0x156048804e80a3 0x6f4594802b01b1 0x1fa015c00b0376)))) (q (q (q (w 0x13cc4254035806a 0x30442d820280af 0x210403b80270466 0x9e1c381bd040e) (w 0x21d443c851510f5 0x99c3d88007051e 0x32541c3802d192e 0x1af44e18217078e)) (q (w 0x19e00b80390186 0x415980250211 0x196403383a50016 0x2394013806900f6) (w 0xe400084431206 0x1f4c10b83c7192a 0x270c01680d701d2 0x11c0288025802e))) (q (q (w 0xae031802a804f 0xc2019c033007d 0x424108878b0126 0x2c00080e10566) (w 0xae0158031802e 0x213c05a81d10ed1 0xac0168d391336 0x2c01880d70072)) (q (w 0x960188025004e 0x2a0403689bf01b1 0x112013c0250016 0x2c03089bf00b2) (w 0xae012809f1502 0x2c02d81070019 0x262402187848063 0x1054012403f809a))))) (q (q (q (q (w 0x440188cd28087 0x2c05681070086 0x99c02180048023 0x1601680390022) (w 0x12008c0390f15 0xab4014400584d6 0x2322014c05f004a 0x1941378785179e)) (q (w 0xfc09e804f0112 0x402985d711c6 0x2c01c8017057a 0x36201fc005005a) (w 0x1e12018c0430062 0x9bc1d68a45007a 0x1a1402a808913aa 0xc04a864b00a6))) (q (q (w 0xe40028017007e 0xfc014800b0062 0x1bac3c5400584d6 0xa62c686a50c26) (w 0x1042c686eb0f09 0x14c34d80150bae 0x40028b310186 0x2e42018c02d002e)) (q (w 0x160028031002a 0x5601282670075 0xb400d8021003d 0x41c5d3401b800a) (w 0x2c05b813d015a 0xc00080930226 0x7e01c801b0f16 0x1a7c57d402184d6)))) (q (q (q (w 0x9a415683e30156 0x252404d4031804a 0x14b43fc403b8f0a 0xec014877b0e22) (w 0x34e407080211662 0xc4496800b0002 0x2e44002802d003e 0x14010801f0062)) (q (w 0x84409e804e803f 0x1e3c45f85288043 0xa63c287930f2a 0xa408983e30069) (w 0x5c135801b0006 0x1400f8019004a 0xe5c316401b805a 0xa62014c7850e16))) (q (q (w 0x2c07080291b3e 0x6c598802d000a 0x111c29440298002 0x358400e804b00ae) (w 0xa0406186bd06f6 0x14c33880190036 0x7c00080290066 0xa401b802d000a)) (q (w 0x6e07480058036 0x9c03089bf00b9 0x76012809f1502 0x213c00b853510f1) (w 0x24b400e8d610072 0x1406b802d0036 0x6404780d88037 0x2a0401580e501de))))))) (q (q (q (q (q (w 0x9400d82690016 0x16344274019800a 0x35c016805311c6 0x6400b800b01c2) (w 0xab40124017800a 0x7407a8bb2803b 0x6c1348019002e 0x2c0a002c00501ae)) (q (w 0x4f407d40178016 0x5c0088113016e 0x2c000846d1662 0x5200bc025000a) (w 0x5c00280250676 0x5c598802e802b 0x5e00280150002 0x2cc412f8021016d))) (q (q (w 0x5c00181130002 0xe01c80150022 0x2bec013401181d2 0x99c006833f0d3e) (w 0xc01282ad024a 0xe439080158022 0xc5c26482f4802f 0x7f41cc8d1f08b2)) (q (w 0x14c338822310f6 0x39c1fc84430baa 0x4406b802d0fa6 0x8cc01c801710f2) (w 0x5415880950c6e 0x1400080250006 0x2002c03910ea 0x1fc2000c017010a)))) (q (q (q (w 0x601c8001000a 0x9a400680070cb1 0x27c156800101c2 0x6012800b0006) (w 0xbec00040038012 0x1e0078000800b 0x2004c0130001 0x1e8c000400b85f2)) (q (w 0x3e40f8000801b 0x1c0018009018d 0x2dc2eb806a8023 0x4f43f3811300a6) (w 0x2c0008781087e 0x8c05b4013800a 0x1f9c00087810226 0xfea00ac00105c2))) (q (q (w 0x6dc183844d07a2 0x5441c8838b0636 0xd1c05b8b7f070a 0x175c08686710226) (w 0x3402986910d0a 0x95430b400d801e 0x20a43f3800d0106 0x4c40b8015023a)) (q (w 0xc000865f0f02 0x2006c009000e 0x1b4027400f8246 0x44006800f005a) (w 0x3b45d7400d8006 0x3400a80488027 0x3e40098602802b 0x206c02988e3002a))))) (q (q (q (w 0xc00380010022 0x4600580050012 0x4424780fd0899 0x2dfc412857b106a) (w 0x3e440b80530ce2 0x206c0078829002a 0x460058001000a 0x4f403a8baf159d)) (q (w 0x205c0088077037a 0x14c348801501f2 0xc003800f1052 0x2c00280010012) (w 0xed4378844c8023 0x2dfc1c3882501c2 0x19c400a80f9102e 0x44007882900a6))) (q (q (w 0x4e00580050002 0x2340de844116f9 0x4400980771a1a 0x205c1a380530d22) (w 0x3c414801501f2 0x240018007001a 0x12400580050002 0x1a)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h39 h43 h51 h55 h59 h61 h80 h91 h94 h95 h96 h107 h123 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u92 := (R (R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u84 := (R u92 (R u88 (R u82 Z1007 82) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u47 := (R u63 (R u43 (R u39 Z2399 39) 43) 63)
  have good : Claims4 f s2577046 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4055,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z940 u51 51),(R u43 Z2228 43),Z3445⟩,⟨⟨Z308,Z4160,Z308,Z308⟩,Z1260,Z2377,Z3719⟩,⟨Z512,(R u98 Z1730 98),(R (R Z2752 u119 119) u125 125),Z3884⟩,⟨Z671,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3085,Z3968⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4090,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1051,(R Z2270 u107 107),Z3493⟩,⟨Z343,(R u82 Z1334 82),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3762⟩,⟨(R (R Z562 u91 91) u107 107),Z1799,Z2802,(R Z3912 u51 51)⟩,⟨(R (R Z723 u80 80) u94 94),Z2054,(R Z3201 u61 61),Z3986⟩⟩,⟨⟨⟨Z174,(R Z4127 u51 51),Z174,Z174⟩,(R u88 (R u82 Z1103 82) 88),Z2329,Z3572⟩,⟨Z406,(R Z1473 u61 61),(R u98 (R u82 Z2577 82) 98),Z3829⟩,⟨Z622,(R u98 Z1841 98),(R (R Z2935 u59 59) u61 61),Z3932⟩,⟨(R (R Z776 u95 95) u111 111),(R Z2111 u107 107),Z3317,Z4014⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4144,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u96 (R u88 Z1216 88) 96),Z2356,Z3639⟩,⟨(R u65 Z446 65),(R u63 Z1566 63),(R Z2699 u84 84),Z3860⟩,⟨Z648,Z1929,Z2977,Z3951⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2157 98),Z3353,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4059 u51 51),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z967 u84 84) u91 91),(R u43 Z2233 43),Z3460⟩,⟨⟨(R u39 Z315 39),Z4164,(R u39 Z315 39),(R u39 Z315 39)⟩,(R Z1282 u91 91),Z2381,Z3733⟩,⟨(R u43 Z522 43),(R u98 Z1736 98),Z2757,Z3896⟩,⟨Z687,(R u39 Z2013 39),(R (R Z3096 u28 28) u59 59),Z3974⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4094,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1063,Z2294,Z3500⟩,⟨(R Z351 u103 103),(R (R Z1366 u28 28) u59 59),Z2488,Z3773⟩,⟨Z574,(R u34 Z1811 34),(R Z2880 u55 55),Z3916⟩,⟨Z729,(R Z2061 u103 103),(R (R (R Z3226 u94 94) u125 125) u128 128),Z3998⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4131,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1129,Z2333,Z3578⟩,⟨(R u1 Z415 1),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u123 Z2622 123),Z3833⟩,⟨Z628,(R u39 Z1867 39),Z2946,Z3936⟩,⟨Z782,(R u34 Z2119 34),Z3323,Z4018⟩⟩,⟨⟨⟨Z261,Z4148,Z261,Z261⟩,(R u96 (R u88 Z1223 88) 96),Z2361,Z3680⟩,⟨(R u65 Z452 65),(R u63 Z1572 63),(R (R Z2721 u55 55) u61 61),Z3866⟩,⟨Z653,(R u98 Z1942 98),Z2997,(R Z3955 u51 51)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u43 Z2172 43),Z3399,(R Z4040 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4063,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1023,Z2242,Z3465⟩,⟨(R u39 Z319 39),(R u18 Z1293 18),(R Z2456 u47 47),Z3739⟩,⟨Z529,(R u98 Z1742 98),Z2776,(R Z3901 u91 91)⟩,⟨Z695,(R u39 Z2017 39),Z3111,Z3978⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4098,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1070,(R (R Z2302 u47 47) u61 61),Z3539⟩,⟨(R Z377 u24 24),(R u96 (R u92 Z1439 92) 96),Z2537,Z3801⟩,⟨(R Z590 u28 28),Z1824,(R u88 Z2901 88),Z3921⟩,⟨(R Z749 u47 47),(R u43 Z2067 43),(R u63 Z3236 63),(R Z4005 u51 51)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4136,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1153 u24 24) u55 55),Z2338,Z3595⟩,⟨(R u1 Z423 1),Z1506,Z2647,Z3840⟩,⟨Z633,(R Z1900 u103 103),(R u123 Z2953 123),Z3940⟩,⟨Z790,(R u34 Z2128 34),Z3328,Z4025⟩⟩,⟨⟨⟨Z287,Z4152,Z287,Z287⟩,Z1236,Z2367,Z3686⟩,⟨Z472,(R u34 (R u1 Z1666 1) 34),Z2732,Z3875⟩,⟨Z658,(R u98 Z1949 98),Z3012,Z3959⟩,⟨(R u82 Z903 82),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3417,(R (R Z4044 u51 51) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4085,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1037,Z2266,Z3473⟩,⟨Z331,(R u82 Z1322 82),Z2461,Z3756⟩,⟨Z539,(R u39 Z1753 39),Z2787,Z3908⟩,⟨(R (R Z718 u80 80) u94 94),(R u39 Z2021 39),Z3196,Z3982⟩⟩,⟨⟨⟨Z159,Z4102,Z159,Z159⟩,Z1076,(R Z2324 u111 111),Z3553⟩,⟨Z386,Z1455,(R u34 (R u18 Z2551 18) 34),Z3816⟩,⟨(R u92 Z607 92),(R u98 Z1837 98),Z2920,Z3926⟩,⟨(R (R Z772 u80 80) u111 111),(R u43 Z2080 43),(R u63 Z3267 63),Z4009⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4140,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u88 Z1158 88),Z2344,Z3620⟩,⟨(R u65 Z437 65),Z1510,(R Z2670 u51 51),Z3848⟩,⟨Z643,(R u34 Z1916 34),Z2966,(R Z3944 u91 91)⟩,⟨(R Z800 u32 32),(R u98 Z2145 98),Z3339,Z4029⟩⟩,⟨⟨⟨Z303,(R Z4156 u51 51),Z303,Z303⟩,Z1248,Z2371,Z3703⟩,⟨Z497,(R u98 (R u65 Z1692 65) 98),(R (R Z2748 u119 119) u125 125),Z3880⟩,⟨Z664,(R u39 Z1965 39),(R u127 (R u123 Z3045 123) 127),Z3963⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),Z2223,Z3433,(R Z4048 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4056,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z941 u51 51),(R u43 Z2229 43),Z3452⟩,⟨⟨(R u39 Z309 39),Z4161,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1267,Z2378,Z3721⟩,⟨(R u43 Z516 43),(R u98 Z1731 98),Z2753,Z3885⟩,⟨Z674,(R (R (R u39 Z1983 39) u47 47) u55 55),(R Z3092 u59 59),Z3971⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4091 u51 51),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1053,(R Z2273 u107 107),Z3495⟩,⟨(R Z348 u103 103),Z1355,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3763⟩,⟨(R (R Z563 u91 91) u107 107),(R u34 Z1801 34),Z2804,Z3913⟩,⟨Z724,Z2055,Z3220,Z3990⟩⟩,⟨⟨⟨Z176,Z4128,Z176,Z176⟩,(R u82 Z1109 82),Z2330,Z3574⟩,⟨(R u1 Z408 1),Z1490,(R u98 (R u82 Z2583 82) 98),Z3830⟩,⟨Z625,Z1852,(R (R Z2938 u59 59) u61 61),Z3933⟩,⟨Z778,(R Z2112 u107 107),Z3318,Z4015⟩⟩,⟨⟨⟨Z244,Z4145,Z244,Z244⟩,(R u96 (R u88 Z1217 88) 96),Z2357,Z3641⟩,⟨(R u65 Z447 65),(R u63 Z1568 63),Z2700,Z3861⟩,⟨Z650,(R u98 Z1932 98),Z2978,Z3952⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2158 98),Z3375,(R Z4034 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4060,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z974 18),Z2235,Z3462⟩,⟨⟨(R u39 Z316 39),Z4165,(R u39 Z316 39),(R u39 Z316 39)⟩,(R Z1283 u91 91),Z2435,Z3735⟩,⟨Z524,(R u98 Z1737 98),Z2767,Z3897⟩,⟨Z692,(R u39 Z2014 39),(R u123 (R u92 Z3101 92) 123),(R Z3975 u51 51)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4095,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1064,(R (R Z2297 u47 47) u61 61),Z3515⟩,⟨Z353,(R Z1367 u59 59),(R Z2511 u51 51),Z3774⟩,⟨Z587,(R u34 Z1812 34),(R (R Z2883 u24 24) u55 55),Z3917⟩,⟨Z735,(R Z2062 u103 103),(R (R (R Z3227 u94 94) u125 125) u128 128),Z3999⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4132,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1141,Z2335,Z3579⟩,⟨(R u1 Z417 1),(R (R (R Z1497 u94 94) u95 95) u125 125),(R u123 Z2628 123),Z3835⟩,⟨Z630,Z1872,Z2947,Z3937⟩,⟨Z784,(R u34 Z2122 34),Z3324,Z4020⟩⟩,⟨⟨⟨Z262,Z4149,Z262,Z262⟩,(R u96 (R u88 Z1228 88) 96),Z2362,Z3682⟩,⟨Z455,(R u63 Z1573 63),(R (R Z2722 u55 55) u61 61),Z3868⟩,⟨Z654,(R u98 Z1943 98),Z2998,Z3956⟩,⟨(R u82 (R u65 Z866 65) 82),(R u43 Z2174 43),Z3412,(R Z4041 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4064,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1025,Z2261,Z3467⟩,⟨(R u39 Z320 39),(R u18 Z1297 18),(R Z2458 u47 47),Z3741⟩,⟨(R u43 Z531 43),(R u98 (R Z1745 u66 66) 98),Z2781,Z3902⟩,⟨Z704,(R u39 Z2018 39),(R u92 Z3113 92),Z3979⟩⟩,⟨⟨⟨Z139,Z4099,Z139,Z139⟩,Z1072,Z2309,Z3540⟩,⟨(R Z378 u24 24),(R u92 (R (R Z1444 u84 84) u91 91) 92),Z2538,Z3803⟩,⟨(R u92 Z594 92),(R u98 Z1826 98),(R u88 Z2904 88),Z3922⟩,⟨(R Z750 u47 47),(R u43 Z2068 43),(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63),(R Z4006 u51 51)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4137,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1154 u24 24) u55 55),Z2339,Z3596⟩,⟨(R u1 Z424 1),Z1507,Z2664,Z3841⟩,⟨Z634,(R Z1901 u103 103),(R u123 Z2954 123),Z3941⟩,⟨Z792,(R u34 Z2134 34),Z3333,Z4026⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4153 u51 51),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1239,Z2368,Z3688⟩,⟨(R Z484 u2 2),(R u34 (R u1 Z1668 1) 34),Z2733,Z3876⟩,⟨Z659,(R u98 Z1950 98),Z3013,Z3960⟩,⟨(R u82 Z910 82),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3418,(R Z4045 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4086,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1038,Z2267,Z3488⟩,⟨Z332,(R u82 Z1323 82),Z2472,Z3758⟩,⟨Z543,(R u43 (R u39 Z1764 39) 43),Z2788,Z3909⟩,⟨(R Z719 u80 80),Z2031,(R Z3198 u61 61),(R Z3983 u91 91)⟩⟩,⟨⟨⟨Z160,Z4124,Z160,Z160⟩,(R u18 Z1081 18),(R (R Z2325 u111 111) u125 125),Z3559⟩,⟨(R u88 Z389 88),(R Z1469 u61 61),(R u34 (R u18 Z2557 18) 34),Z3823⟩,⟨(R Z613 u80 80),(R u98 Z1838 98),Z2922,Z3927⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2089,(R u63 Z3269 63),Z4010⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4141 u51 51),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1181 u95 95) u119 119),Z2345,Z3632⟩,⟨(R u65 Z440 65),Z1519,Z2678,Z3854⟩,⟨Z645,(R u34 Z1917 34),Z2968,Z3945⟩,⟨(R Z801 u32 32),(R u98 Z2148 98),Z3341,Z4030⟩⟩,⟨⟨⟨(R u39 Z304 39),(R Z4157 u51 51),(R u39 Z304 39),(R u39 Z304 39)⟩,Z1251,Z2374,Z3706⟩,⟨Z498,(R u98 (R u65 Z1694 65) 98),(R Z2749 u119 119),Z3881⟩,⟨Z665,(R u39 Z1971 39),(R u127 (R u123 Z3049 123) 127),(R Z3964 u91 91)⟩,⟨Z917,(R u43 Z2224 43),Z3436,(R Z4049 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4057,(R u65 Z25 65),(R u65 Z25 65)⟩,Z962,(R u43 Z2230 43),Z3456⟩,⟨⟨(R u39 Z310 39),Z4162,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1268,Z2379,Z3722⟩,⟨Z518,(R u98 Z1732 98),Z2755,Z3886⟩,⟨Z675,(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z3093 u28 28) u59 59),Z3972⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4092 u51 51),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1057,Z2276,Z3496⟩,⟨(R Z349 u103 103),(R (R Z1363 u28 28) u59 59),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3764⟩,⟨(R (R Z564 u91 91) u107 107),(R u34 Z1802 34),Z2805,Z3914⟩,⟨Z725,Z2057,(R (R Z3224 u125 125) u128 128),Z3992⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4129,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R u88 (R u82 Z1114 82) 88),Z2331,Z3575⟩,⟨(R u1 Z411 1),(R (R Z1494 u94 94) u95 95),(R u98 (R u82 Z2586 82) 98),Z3831⟩,⟨Z626,(R u39 Z1854 39),(R u123 Z2940 123),(R Z3934 u51 51)⟩,⟨Z779,(R Z2114 u107 107),Z3319,Z4016⟩⟩,⟨⟨⟨Z249,Z4146,Z249,Z249⟩,(R u88 Z1218 88),Z2358,Z3654⟩,⟨(R u65 Z449 65),(R u63 Z1569 63),Z2706,Z3863⟩,⟨Z651,(R u98 Z1936 98),Z2990,Z3953⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2160 98),Z3395,(R Z4036 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4061,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z986 18),Z2239,Z3463⟩,⟨⟨Z317,Z4166,Z317,Z317⟩,(R Z1285 u91 91),Z2448,Z3737⟩,⟨(R u43 Z525 43),(R u98 Z1739 98),Z2768,Z3899⟩,⟨Z693,(R u39 Z2015 39),(R u123 Z3105 123),Z3976⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4096,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1065,(R (R Z2299 u47 47) u61 61),Z3536⟩,⟨Z354,(R u96 (R u92 Z1432 92) 96),(R Z2512 u51 51),Z3793⟩,⟨(R Z588 u28 28),(R u34 Z1813 34),(R (R Z2884 u24 24) u55 55),Z3918⟩,⟨(R Z747 u47 47),Z2064,(R (R Z3228 u94 94) u125 125),Z4000⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4134,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1151 u24 24) u55 55),Z2336,Z3589⟩,⟨(R u1 Z420 1),(R (R Z1498 u94 94) u125 125),(R u123 Z2635 123),Z3837⟩,⟨Z631,Z1886,Z2948,Z3938⟩,⟨Z786,(R u34 Z2125 34),Z3325,Z4021⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4150,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u88 (R Z1231 u84 84) 88),Z2363,Z3683⟩,⟨Z460,Z1659,(R (R Z2724 u55 55) u61 61),Z3873⟩,⟨Z656,(R u98 Z1944 98),Z3004,Z3957⟩,⟨(R u18 (R Z900 u2 2) 18),(R u43 Z2179 43),Z3413,(R Z4042 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4083,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1026,Z2262,Z3469⟩,⟨Z328,(R Z1311 u28 28),(R Z2459 u47 47),Z3745⟩,⟨(R u43 Z532 43),Z1746,Z2782,Z3904⟩,⟨Z706,(R u39 Z2019 39),Z3177,Z3980⟩⟩,⟨⟨⟨Z146,Z4100,Z146,Z146⟩,Z1074,Z2311,Z3542⟩,⟨(R Z379 u24 24),Z1447,Z2539,Z3806⟩,⟨Z595,(R u98 Z1827 98),(R (R Z2906 u119 119) u128 128),(R Z3923 u91 91)⟩,⟨Z761,(R u43 Z2076 43),(R u63 Z3265 63),Z4007⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4138,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1155 u55 55),Z2341,Z3603⟩,⟨(R u1 Z426 1),Z1508,Z2665,Z3842⟩,⟨Z637,Z1905,(R Z2963 u125 125),Z3942⟩,⟨Z795,(R u34 Z2135 34),Z3335,Z4027⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4154 u51 51),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1242,Z2369,Z3697⟩,⟨Z486,(R u34 (R u1 Z1669 1) 34),Z2745,Z3877⟩,⟨Z660,(R u39 Z1959 39),Z3015,Z3961⟩,⟨(R u82 Z912 82),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3427,(R Z4046 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4088,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1039,Z2268,Z3489⟩,⟨Z334,(R u92 (R u82 Z1328 82) 92),(R (R Z2482 u111 111) u128 128),Z3760⟩,⟨(R Z559 u91 91),Z1782,Z2793,Z3910⟩,⟨(R (R Z720 u80 80) u94 94),Z2051,(R Z3199 u61 61),(R Z3984 u91 91)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4125,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z1083 18),(R (R Z2326 u111 111) u125 125),Z3560⟩,⟨(R u88 Z395 88),(R Z1470 u61 61),(R u34 (R u18 Z2560 18) 34),Z3826⟩,⟨Z618,(R u98 Z1839 98),(R (R Z2933 u59 59) u61 61),Z3930⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2096,(R u63 Z3270 63),Z4011⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4142 u51 51),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u96 (R u88 Z1210 88) 96),Z2349,Z3635⟩,⟨(R u65 Z441 65),Z1520,Z2679,Z3858⟩,⟨Z646,(R u34 Z1918 34),Z2969,Z3947⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2151 98),Z3351,Z4031⟩⟩,⟨⟨⟨Z306,Z4158,Z306,Z306⟩,Z1256,Z2375,Z3716⟩,⟨(R Z509 u66 66),(R u98 (R u65 Z1695 65) 98),(R (R Z2750 u119 119) u125 125),Z3882⟩,⟨Z666,(R (R (R u39 Z1979 39) u47 47) u55 55),(R u127 (R u123 Z3055 123) 127),Z3965⟩,⟨Z922,(R u43 Z2226 43),Z3437,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4058,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z964 u84 84) u91 91),(R u43 Z2231 43),Z3458⟩,⟨⟨Z314,Z4163,Z314,Z314⟩,Z1280,Z2380,Z3724⟩,⟨(R u43 Z519 43),(R u98 Z1735 98),Z2756,Z3895⟩,⟨Z680,Z2011,(R (R Z3094 u28 28) u59 59),Z3973⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4093,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1058,Z2285,Z3498⟩,⟨(R Z350 u103 103),(R (R Z1364 u28 28) u59 59),(R (R Z2487 u80 80) u128 128),Z3765⟩,⟨Z565,(R u34 Z1810 34),Z2859,Z3915⟩,⟨Z726,(R Z2060 u103 103),(R (R (R Z3225 u94 94) u125 125) u128 128),Z3997⟩⟩,⟨⟨⟨Z194,Z4130,Z194,Z194⟩,(R u88 (R u82 Z1115 82) 88),Z2332,Z3577⟩,⟨(R u1 Z414 1),(R (R (R Z1495 u94 94) u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3832⟩,⟨Z627,(R u39 Z1866 39),(R u123 Z2942 123),Z3935⟩,⟨Z781,Z2117,Z3321,(R Z4017 u91 91)⟩⟩,⟨⟨⟨Z255,Z4147,Z255,Z255⟩,(R u96 (R u88 Z1222 88) 96),Z2359,Z3671⟩,⟨(R u65 Z450 65),(R u63 Z1571 63),Z2710,Z3864⟩,⟨Z652,(R u98 Z1937 98),Z2992,Z3954⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2161 98),Z3397,(R Z4037 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4062,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z995 u24 24) u28 28),Z2240,Z3464⟩,⟨⟨(R u39 Z318 39),Z4167,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1288,Z2450,Z3738⟩,⟨(R u43 Z528 43),(R u98 Z1740 98),Z2769,Z3900⟩,⟨Z694,(R u39 Z2016 39),(R u123 (R u92 Z3107 92) 123),Z3977⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4097,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1069,(R (R Z2300 u47 47) u61 61),Z3538⟩,⟨Z362,(R u96 (R u92 Z1433 92) 96),Z2525,Z3794⟩,⟨(R Z589 u28 28),(R u34 Z1815 34),(R u88 Z2898 88),Z3919⟩,⟨(R Z748 u47 47),(R u43 Z2065 43),(R (R Z3229 u94 94) u128 128),Z4002⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4135 u51 51),(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1152 u24 24) u55 55),Z2337,Z3591⟩,⟨(R u1 Z421 1),(R (R Z1499 u95 95) u125 125),(R Z2643 u119 119),Z3839⟩,⟨Z632,Z1898,(R u123 Z2952 123),Z3939⟩,⟨Z788,(R u34 Z2126 34),Z3327,Z4024⟩⟩,⟨⟨⟨Z275,Z4151,Z275,Z275⟩,Z1235,Z2365,Z3684⟩,⟨Z471,(R u34 (R u1 Z1663 1) 34),(R (R Z2726 u55 55) u61 61),Z3874⟩,⟨Z657,(R u98 Z1948 98),Z3010,Z3958⟩,⟨(R u82 Z902 82),(R u43 Z2185 43),Z3415,(R Z4043 u91 91)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4084,Z88,Z88⟩,Z1027,Z2265,Z3471⟩,⟨Z329,(R u92 (R u82 Z1316 82) 92),(R Z2460 u47 47),Z3749⟩,⟨Z533,(R u43 (R u39 Z1751 39) 43),Z2783,Z3905⟩,⟨Z715,(R u39 Z2020 39),Z3190,Z3981⟩⟩,⟨⟨⟨Z158,Z4101,Z158,Z158⟩,Z1075,(R (R Z2323 u111 111) u125 125),Z3543⟩,⟨(R u88 Z382 88),Z1453,Z2541,Z3813⟩,⟨(R u92 Z601 92),(R u98 Z1836 98),Z2912,Z3924⟩,⟨(R (R Z771 u80 80) u95 95),(R u43 Z2077 43),(R u63 Z3266 63),Z4008⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4139,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u88 Z1156 88),Z2343,Z3613⟩,⟨(R u65 Z434 65),Z1509,Z2667,Z3847⟩,⟨Z638,(R u34 Z1910 34),Z2965,Z3943⟩,⟨(R Z798 u32 32),(R u34 Z2137 34),Z3337,(R Z4028 u51 51)⟩⟩,⟨⟨⟨Z300,(R Z4155 u51 51),Z300,Z300⟩,Z1247,Z2370,Z3699⟩,⟨Z491,(R u98 (R u65 Z1689 65) 98),(R (R Z2747 u119 119) u125 125),Z3878⟩,⟨Z663,(R u39 Z1962 39),Z3017,Z3962⟩,⟨(R u82 Z914 82),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3432,(R Z4047 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4089,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1043,Z2269,Z3491⟩,⟨Z340,(R u92 (R u82 Z1329 82) 92),(R (R Z2483 u80 80) u111 111),Z3761⟩,⟨(R (R Z561 u91 91) u107 107),(R (R Z1794 u103 103) u107 107),Z2794,Z3911⟩,⟨(R (R Z721 u80 80) u94 94),Z2052,(R Z3200 u61 61),Z3985⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4126,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1094 18),(R (R Z2328 u111 111) u125 125),Z3564⟩,⟨(R Z401 u80 80),(R Z1471 u61 61),(R u34 (R u18 Z2561 18) 34),Z3828⟩,⟨Z621,(R u98 Z1840 98),(R (R Z2934 u59 59) u61 61),Z3931⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2109,(R u63 Z3272 63),Z4012⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4143,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u88 Z1212 88),Z2354,Z3637⟩,⟨(R u65 Z443 65),(R Z1526 u32 32),(R Z2697 u84 84),Z3859⟩,⟨Z647,(R u34 Z1924 34),Z2971,Z3948⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2154 98),Z3352,Z4032⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4159,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1259,Z2376,Z3718⟩,⟨(R Z510 u66 66),(R u34 (R Z1729 u2 2) 34),(R Z2751 u125 125),Z3883⟩,⟨Z669,(R (R u39 Z1980 39) u47 47),(R u123 (R (R Z3068 u91 91) u107 107) 123),Z3967⟩,⟨Z934,(R u43 Z2227 43),Z3439,Z4052⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
