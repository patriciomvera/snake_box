import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s2108206 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 116561924391106) (lf 1657386792527724592) (lf 15436464230)) (node (lf 963853893275631750) (lf 63227757748243) (lf 139104597409980) (lf 16241279077)) (node (lf 1400875) (lf 123709622395033) (lf 3293509) (lf 1400875)) (node (lf 35737953443865) (lf 958565) (lf 3416479) (lf 35737953443865))) (node (node (lf 11476770955) (lf 5436416009) (lf 134706483716275) (lf 138550679928886)) (node (lf 12550627475) (lf 7852433429) (lf 3547567) (lf 12550627475)) (node (lf 1450033) (lf 122060556353738) (lf 3473751) (lf 1450033)) (node (lf 11584825526706189451290) (lf 66528037642343) (lf 16241524850) (lf 11584825526706189451290))) (node (node (lf 1204243) (lf 7315497035) (lf 139104933028053) (lf 12885729344)) (node (lf 88521223381137) (lf 999917878962176198) (lf 3522847) (lf 88521223381137)) (node (lf 16308986035) (lf 14832803997) (lf 3359079) (lf 16308986035)) (node (lf 139101174472891) (lf 16040960203) (lf 136349643374616) (lf 139101174472891))) (node (node (lf 1237015) (lf 6510223437) (lf 942139) (lf 16644595832)) (node (lf 1315106069726691362) (lf 66526963769417) (lf 3506487) (lf 1315106069726691362)) (node (lf 1499191) (lf 193520556802136) (lf 3359091) (lf 1499191)) (node (lf 106115221553312) (lf 16980517101) (lf 12214255651) (lf 106115221553312)))) (node (node (node (lf 1204363) (lf 6912925767) (lf 1085498367919587536) (lf 16912859260)) (node (lf 88520954929301) (lf 16309199059) (lf 1958111) (lf 136354877866086)) (node (lf 11745452171) (lf 8265118743802991411352) (lf 3244363) (lf 11745452171)) (node (lf 12416639129) (lf 1612345848116297766) (lf 1179683) (lf 12416639129))) (node (node (lf 909820593553113227) (lf 13490512009) (lf 134156727763122) (lf 117660227125306)) (node (lf 33537051025429) (lf 14832836821) (lf 3490073) (lf 33537051025429)) (node (lf 132504104607919) (lf 122059885199514) (lf 3318163) (lf 132504104607919)) (node (lf 103366643826842) (lf 66528037642281) (lf 10200834072) (lf 103366643826842))) (node (node (lf 5570256915) (lf 7315496973) (lf 66527500640313) (lf 136352327729216)) (node (lf 123705863938193) (lf 999917328870719638) (lf 3309861) (lf 123705863938193)) (node (lf 133602945163411) (lf 139103322218709) (lf 3539303) (lf 133602945163411)) (node (lf 12953559197) (lf 16040878283) (lf 100066027552796) (lf 12953559197))) (node (node (lf 5838675991) (lf 62128917192781) (lf 8389566557) (lf 14362124374)) (node (lf 1324114368224616482) (lf 136903762043093) (lf 3522875) (lf 1324114368224616482)) (node (lf 1396146674501730326) (lf 123709890896033) (lf 3342709) (lf 1396146674501730326)) (node (lf 680003) (lf 138554573168844) (lf 15435874339) (lf 680003)))) (node (node (node (lf 11208417415) (lf 127007083520135) (lf 1990771) (lf 13087719478)) (node (lf 1269787) (lf 8929188018558074372242) (lf 3227907) (lf 138554572243056)) (node (lf 4094042157) (lf 14967087259) (lf 3359055) (lf 4094042157)) (node (lf 12953526425) (lf 128108608643239) (lf 12886081600) (lf 12953526425))) (node (node (lf 112160656171146) (lf 15638012041) (lf 68727597867093) (lf 131953878499386)) (node (lf 10478164998020038606860) (lf 48934106488855) (lf 3326235) (lf 10478164998020038606860)) (node (lf 1466419) (lf 53332555702301) (lf 3473761) (lf 1466419)) (node (lf 1548349) (lf 132506789404873) (lf 105563317338136) (lf 1548349))) (node (node (lf 14161207443) (lf 14832771277) (lf 1693419987324829752) (lf 15033172035)) (node (lf 123708011454617) (lf 48934106603545) (lf 3309863) (lf 123708011454617)) (node (lf 1466517) (lf 139103322218653) (lf 3342701) (lf 1466517)) (node (lf 1581121) (lf 130857723052202) (lf 117658213859356) (lf 1581121))) (node (node (lf 5838921751) (lf 123709085524113) (lf 8389369917) (lf 136353804124246)) (node (lf 127005875298439) (lf 123709622509721) (lf 3440961) (lf 127005875298439)) (node (lf 101167352135830) (lf 1013431976446263456) (lf 3449251) (lf 101167352135830)) (node (lf 1728707) (lf 1958119) (lf 12215238710) (lf 1728707)))) (node (node (node (lf 110510650499207) (lf 1035945575395639430) (lf 64329148424243) (lf 126456051843126)) (node (lf 1270046982634954770) (lf 6241853525) (lf 3350935) (lf 1270046982634954770)) (node (lf 1071953480082866342) (lf 14967005387) (lf 3277139) (lf 1071953480082866342)) (node (lf 1531963) (lf 1071984270166999206) (lf 15033565280) (lf 1531963))) (node (node (lf 792721505079361672) (lf 1679563) (lf 16712114419) (lf 12885450816)) (node (lf 8117414155484147122316) (lf 1540278906820018198) (lf 3408159) (lf 8117414155484147122316)) (node (lf 11289920815357025861650) (lf 15101305037) (lf 3162467) (lf 11289920815357025861650)) (node (lf 35738221912093) (lf 131957033582792) (lf 123155503644696) (lf 35738221912093))) (node (node (lf 1243039678253408274) (lf 663623) (lf 136905573990584) (lf 16107724912)) (node (lf 319523) (lf 66526426882121) (lf 3326259) (lf 319523)) (node (lf 1548437) (lf 15101321431) (lf 3457393) (lf 1548437)) (node (lf 175926222979120) (lf 68727060930637) (lf 133051376877596) (lf 175926222979120))) (node (node (lf 118207768879239) (lf 1080978823225868432) (lf 139104664527037) (lf 133055940280416)) (node (lf 7046766631) (lf 136904298930389) (lf 3547567) (lf 7046766631)) (node (lf 35737953558553) (lf 133056343859394) (lf 3219847) (lf 35737953558553)) (node (lf 1646787) (lf 62129722695761) (lf 1597614) (lf 1646787))))) (node (node (node (node (lf 1138823) (lf 1630279) (lf 1657386792259289136) (lf 16107552880)) (node (lf 1253401) (lf 12470512450370236071954) (lf 139104597278908) (lf 16912449637)) (node (lf 163830185680930) (lf 136904298930329) (lf 3342661) (lf 163830185680930)) (node (lf 66524816023593) (lf 1892455) (lf 3383707) (lf 66524816023593))) (node (node (lf 11476885643) (lf 14027399367) (lf 134706483585203) (lf 105565599039546)) (node (lf 12550627467) (lf 14564368595) (lf 3326217) (lf 12550627467)) (node (lf 62126769446957) (lf 122060556353690) (lf 3490135) (lf 62126769446957)) (node (lf 103916399583387) (lf 62129454243913) (lf 16644178040) (lf 103916399583387))) (node (node (lf 1812111379) (lf 6241787981) (lf 16980582645) (lf 126456722931776)) (node (lf 106113677893785) (lf 8191327264458147414166) (lf 3178789) (lf 106113677893785)) (node (lf 16308920467) (lf 16980353229) (lf 3424615) (lf 16308920467)) (node (lf 12685107357) (lf 15906660555) (lf 138548666662936) (lf 12685107357))) (node (node (lf 1677910035) (lf 7583965261) (lf 207816020082746) (lf 16912449603)) (node (lf 1368103) (lf 53332287234073) (lf 3522871) (lf 1368103)) (node (lf 30239992635415) (lf 193520556802128) (lf 3178869) (lf 30239992635415)) (node (lf 1597507) (lf 16175177933) (lf 12482723875) (lf 1597507)))) (node (node (node (lf 1597579) (lf 12027736550504451858498) (lf 1085498367919587504) (lf 102266795671606)) (node (lf 6789122479188201341064) (lf 16309215443) (lf 1949918) (lf 138553901154406)) (node (lf 12550758539) (lf 9150562459341049888920) (lf 3293515) (lf 12550758539)) (node (lf 16711622839) (lf 1612345848116068390) (lf 1425552) (lf 16711622839))) (node (node (lf 42334217805837) (lf 14564335817) (lf 133605831098546) (lf 123157785346106)) (node (lf 51131384569883) (lf 16443449557) (lf 3522841) (lf 51131384569883)) (node (lf 132503030849681) (lf 1810525) (lf 3375457) (lf 132503030849681)) (node (lf 103366643761306) (lf 108807456308923179341512744) (lf 11678187544) (lf 103366643761306))) (node (node (lf 10134659219) (lf 100344827939109294114947084) (lf 1693419988130267224) (lf 138551351017536)) (node (lf 123708011454621) (lf 1777753) (lf 3326245) (lf 123708011454621)) (node (lf 133603213598867) (lf 123709890928797) (lf 3309929) (lf 133603213598867)) (node (lf 16980123837) (lf 15235375275) (lf 102265050841116) (lf 16980123837))) (node (node (lf 47832447000599) (lf 62128917192777) (lf 8389566525) (lf 126458199326806)) (node (lf 100617059360903) (lf 119311441764505) (lf 3350935) (lf 100617059360903)) (node (lf 1396146124410372118) (lf 1013431976714764496) (lf 3252619) (lf 1396146124410372118)) (node (lf 811075) (lf 1974511) (lf 16107044899) (lf 811075)))) (node (node (node (lf 13355901063) (lf 127008023044231) (lf 7852679267) (lf 117659958689846)) (node (lf 1946378259) (lf 1744981) (lf 3260675) (lf 136355683172466)) (node (lf 7315267629) (lf 14832787659) (lf 3440975) (lf 7315267629)) (node (lf 16711688377) (lf 131407143526567) (lf 1179715) (lf 16711688377))) (node (node (lf 97316510998665) (lf 8560262142083443769480) (lf 13724936101522781798484) (lf 133053390143546)) (node (lf 121506840682645) (lf 1540279456911474758) (lf 3391773) (lf 121506840682645)) (node (lf 32439284424723) (lf 68725987057693) (lf 3490145) (lf 32439284424723)) (node (lf 35738222026797) (lf 136904835915977) (lf 10201096216) (lf 35738222026797))) (node (node (lf 12013756563) (lf 15906513101) (lf 136905641238745) (lf 15435874371)) (node (lf 123708011454609) (lf 53332287348809) (lf 3309867) (lf 123708011454609)) (node (lf 2007219) (lf 139103053717661) (lf 3285391) (lf 2007219)) (node (lf 35738222010417) (lf 129757540335786) (lf 123155772080156) (lf 35738222010417))) (node (node (lf 100615582834835) (lf 132505178546321) (lf 68727329366109) (lf 138552827412566)) (node (lf 126455515504774) (lf 136903762043081) (lf 3473729) (lf 126455515504774)) (node (lf 101167352037526) (lf 1859683) (lf 3506553) (lf 101167352037526)) (node (lf 1859779) (lf 1958063) (lf 12483674170) (lf 1859779)))) (node (node (node (lf 110511187370119) (lf 1646665) (lf 7718199347) (lf 131953610063926)) (node (lf 10537361555) (lf 7852466261) (lf 3449251) (lf 10537361555)) (node (lf 130853696299178) (lf 14967005339) (lf 3342675) (lf 130853696299178)) (node (lf 4094124083) (lf 1071984270166769830) (lf 1179749) (lf 4094124083))) (node (node (lf 936845489248239752) (lf 1663115) (lf 139104664576213) (lf 13087801408)) (node (lf 8117414157133615890572) (lf 122610110882003) (lf 3440927) (lf 8117414157133615890572)) (node (lf 12550856883) (lf 16980386013) (lf 3228003) (lf 12550856883)) (node (lf 68723839311901) (lf 136355080093896) (lf 126454038577176) (lf 68723839311901))) (node (node (lf 86321931657363) (lf 614471) (lf 136904768684216) (lf 16241279043)) (node (lf 352291) (lf 66526426882073) (lf 3359031) (lf 352291)) (node (lf 2007229) (lf 1827031) (lf 3482023) (lf 2007229)) (node (lf 106115490054320) (lf 68727060930605) (lf 136349911810076) (lf 106115490054320))) (node (node (lf 118209782161559) (lf 1728595) (lf 139104664395965) (lf 136354475212896)) (node (lf 3825606697) (lf 123709622493337) (lf 3178821) (lf 3825606697)) (node (lf 66524816023607) (lf 827491) (lf 3309947) (lf 66524816023607)) (node (lf 1679561) (lf 62129454063665) (lf 14362722390) (lf 1679561))))) (node (node (node (node (lf 1204359) (lf 5839069255) (lf 132507057856721) (lf 16241770610)) (node (lf 10330573028832560988180) (lf 14430150867) (lf 139104060407996) (lf 131956831289446)) (node (lf 102816082649227) (lf 136903761928345) (lf 3162439) (lf 102816082649227)) (node (lf 66524816023577) (lf 57731273252903) (lf 10201727000) (lf 66524816023577))) (node (node (lf 13624369291) (lf 14564270279) (lf 134156727894226) (lf 12482797626)) (node (lf 837755303000948874) (lf 14832804051) (lf 3178773) (lf 837755303000948874)) (node (lf 62126769446953) (lf 122060556288154) (lf 3539287) (lf 62126769446953)) (node (lf 102816351084699) (lf 62129454243881) (lf 16912613500) (lf 102816351084699))) (node (node (lf 3422724115) (lf 7315529805) (lf 16980549845) (lf 131954281152576)) (node (lf 123705863938201) (lf 999917878962176150) (lf 3195173) (lf 123705863938201)) (node (lf 102816619585683) (lf 14832738461) (lf 3457383) (lf 102816619585683)) (node (lf 16980091067) (lf 15906660523) (lf 10469269532) (lf 16980091067))) (node (node (lf 47830433718291) (lf 6510223433) (lf 2072701) (lf 16913031292)) (node (lf 56628540153895) (lf 66526963769369) (lf 3359035) (lf 56628540153895)) (node (lf 1396146674501828646) (lf 193520556769360) (lf 3277173) (lf 1396146674501828646)) (node (lf 581699) (lf 16980484301) (lf 12885426211) (lf 581699)))) (node (node (node (lf 1597587) (lf 127008023060679) (lf 1085498367919390896) (lf 105565330604086)) (node (lf 7969822190145161576596) (lf 14430134419) (lf 3162371) (lf 133057014022256)) (node (lf 102266259726474) (lf 14967087315) (lf 3342667) (lf 102266259726474)) (node (lf 106115288719513) (lf 1612345298024710182) (lf 12214992950) (lf 106115288719513))) (node (node (lf 86321394720907) (lf 15638077641) (lf 2007157) (lf 12483076154)) (node (lf 10478020865789331144716) (lf 16443482325) (lf 3244315) (lf 10478020865789331144716)) (node (lf 132504104607889) (lf 68725987057749) (lf 3408225) (lf 132504104607889)) (node (lf 846779546229620890) (lf 108807751488355205353373736) (lf 100065759117336) (lf 846779546229620890))) (node (node (lf 10403111059) (lf 14832738507) (lf 1693419988130267192) (lf 14362001475)) (node (lf 106113677861009) (lf 53332287348821) (lf 3162407) (lf 106113677861009)) (node (lf 1515699) (lf 139103322218701) (lf 3342697) (lf 1515699)) (node (lf 139101174472861) (lf 130857723248842) (lf 105563585773596) (lf 139101174472861))) (node (node (lf 3691175955) (lf 123709085556881) (lf 8389501021) (lf 131955757547606)) (node (lf 127005875364007) (lf 123709622509769) (lf 3375425) (lf 127005875364007)) (node (lf 101717107859607) (lf 1013431976714764448) (lf 3375481) (lf 101717107859607)) (node (lf 1630403) (lf 16175194343) (lf 16241279011) (lf 1630403)))) (node (node (node (lf 13356032135) (lf 963880284776317062) (lf 7852679251) (lf 123157516910646)) (node (lf 3959660571) (lf 6241820755) (lf 3293443) (lf 138554706460786)) (node (lf 7315234829) (lf 14832787611) (lf 3457359) (lf 7315234829)) (node (lf 16711622809) (lf 127008828350631) (lf 1597584) (lf 16711622809))) (node (node (lf 114910844559501) (lf 1663051) (lf 139104933028083) (lf 136351925076026)) (node (lf 8117288054694580748428) (lf 1540279456911474710) (lf 3440925) (lf 8117288054694580748428)) (node (lf 63225878470707) (lf 12839492372788570325020) (lf 3514795) (lf 63225878470707)) (node (lf 35738222026781) (lf 136905372803273) (lf 13087473688) (lf 35738222026781))) (node (node (lf 14161240211) (lf 15906611405) (lf 136905574121688) (lf 15436636262)) (node (lf 1008894837687255184) (lf 66526963769431) (lf 3162419) (lf 1008894837687255184)) (node (lf 1548473) (lf 9298167940976408625308) (lf 3375473) (lf 1548473)) (node (lf 175926223011896) (lf 130857051963562) (lf 10469810204) (lf 175926223011896))) (node (node (lf 118207768879251) (lf 132506252353681) (lf 14020088509751603462204) (lf 126458870415456)) (node (lf 126456052375686) (lf 119311441666201) (lf 3506497) (lf 126456052375686)) (node (lf 100617260679318) (lf 13060808269526108487714) (lf 3539321) (lf 100617260679318)) (node (lf 696397) (lf 16040911023) (lf 12886327360) (lf 696397)))) (node (node (node (lf 110511187435657) (lf 5436416071) (lf 13651113095330339110962) (lf 133053121708086)) (node (lf 10537361547) (lf 5973385237) (lf 3482023) (lf 10537361547)) (node (lf 130853696299174) (lf 14966939803) (lf 3359063) (lf 130853696299174)) (node (lf 4094124059) (lf 1071983720075411622) (lf 15436218470) (lf 4094124059))) (node (node (lf 936845490254913676) (lf 1679437) (lf 16980549875) (lf 117660629778496)) (node (lf 221207) (lf 119311441748167) (lf 3473695) (lf 221207)) (node (lf 12282388627) (lf 15101304989) (lf 3309923) (lf 12282388627)) (node (lf 12953559227) (lf 136355549880520) (lf 131951596797976) (lf 12953559227))) (node (node (lf 10537345173) (lf 183623811153990) (lf 1024115) (lf 16241942642)) (node (lf 417827) (lf 66526963769429) (lf 3424567) (lf 417827)) (node (lf 2007189) (lf 1843297) (lf 3506545) (lf 2007189)) (node (lf 106115490054304) (lf 62129722466349) (lf 138548935098396) (lf 106115490054304))) (node (node (lf 118209782145171) (lf 63227757764691) (lf 139104127525053) (lf 138553498501216)) (node (lf 3288670217) (lf 136903762026649) (lf 3227973) (lf 3288670217)) (node (lf 31339772715033) (lf 860261) (lf 3342715) (lf 31339772715033)) (node (lf 1745097) (lf 1657386792527921232) (lf 15033811040) (lf 1745097))))) (node (node (node (node (lf 1597575) (lf 6912811079) (lf 132507057856689) (lf 16644423800)) (node (lf 10330573028832560988168) (lf 133605092925651) (lf 1139544861982818492) (lf 133056342933606)) (node (lf 12550791339) (lf 9150593986187843240136) (lf 3162443) (lf 12550791339)) (node (lf 12953526455) (lf 1612345848116297798) (lf 10470162460) (lf 12953526455))) (node (node (lf 13624500363) (lf 15638012103) (lf 134156727894194) (lf 13087752250)) (node (lf 1286173) (lf 16443416787) (lf 3326229) (lf 1286173)) (node (lf 106114751783057) (lf 120960373571738) (lf 3244381) (lf 106114751783057)) (node (lf 103366643826858) (lf 66528037642313) (lf 85772107743256) (lf 103366643826858))) (node (node (lf 5570224147) (lf 7315628109) (lf 2039929) (lf 133053792796736)) (node (lf 106113677893777) (lf 999917878962077846) (lf 3227941) (lf 106113677893777)) (node (lf 133603213631667) (lf 16980353181) (lf 3506535) (lf 133603213631667)) (node (lf 139100906021021) (lf 15906463915) (lf 11678220316) (lf 139100906021021))) (node (node (lf 3691192343) (lf 7584096337) (lf 8389566573) (lf 123159664394326)) (node (lf 1324087979945549858) (lf 123709622509781) (lf 3391803) (lf 1324087979945549858)) (node (lf 1396146674501828630) (lf 1585320401323098192) (lf 3309941) (lf 1396146674501828630)) (node (lf 614467) (lf 139104396091597) (lf 14362001443) (lf 614467)))) (node (node (node (lf 106662426919046) (lf 118210990497927) (lf 1085498367650955440) (lf 12214362166)) (node (lf 7969822186296669536392) (lf 16309182611) (lf 3187075) (lf 136355548954736)) (node (lf 3020251149) (lf 14967087307) (lf 3391821) (lf 3020251149)) (node (lf 136901614297241) (lf 128108608643271) (lf 12483428410) (lf 136901614297241))) (node (node (lf 112159850864778) (lf 15638143177) (lf 68727597867123) (lf 126456320278586)) (node (lf 10478164998020038606868) (lf 1761367) (lf 3277083) (lf 10478164998020038606868)) (node (lf 131954281685136) (lf 53332555767837) (lf 3440993) (lf 131954281685136)) (node (lf 102816283967642) (lf 136905372803303) (lf 102264782405656) (lf 102816283967642))) (node (node (lf 12013723795) (lf 15906480331) (lf 1693419988130136120) (lf 14362894422)) (node (lf 123705863905425) (lf 66526426882133) (lf 3211559) (lf 123705863905425)) (node (lf 1548467) (lf 123709890863261) (lf 3244397) (lf 1548467)) (node (lf 16980091037) (lf 130857723248810) (lf 10469531676) (lf 16980091037))) (node (node (lf 5838659603) (lf 132505178579089) (lf 8389500989) (lf 133055269191766)) (node (lf 127005338427527) (lf 136904298930391) (lf 3408193) (lf 127005338427527)) (node (lf 101167352135846) (lf 1013431976714698912) (lf 3424633) (lf 101167352135846)) (node (lf 1663171) (lf 16175194287) (lf 16912449571) (lf 1663171)))) (node (node (node (lf 145140367032329) (lf 1035937878814244998) (lf 7852679219) (lf 12214640694)) (node (lf 3959644179) (lf 7852433491) (lf 3326211) (lf 138555109113976)) (node (lf 97318524510375) (lf 14832722075) (lf 3490127) (lf 97318524510375)) (node (lf 136902151184537) (lf 1071984270166999238) (lf 14362476630) (lf 136902151184537))) (node (node (lf 97317584773257) (lf 181424519471170) (lf 136905641320661) (lf 138550948364346)) (node (lf 8117414157133615939732) (lf 1540279456911376406) (lf 3359007) (lf 8117414157133615939732)) (node (lf 11289920813158002606098) (lf 15101305045) (lf 3539297) (lf 11289920813158002606098)) (node (lf 68723839311931) (lf 136355549880550) (lf 117657945423896) (lf 68723839311931))) (node (node (lf 14161436819) (lf 15906480269) (lf 136905574121656) (lf 16107044931)) (node (lf 1008911880453062800) (lf 53332287348761) (lf 3309875) (lf 1008911880453062800)) (node (lf 2007225) (lf 1843423) (lf 3441009) (lf 2007225)) (node (lf 175926223011888) (lf 1941613) (lf 131951865233436) (lf 175926223011888))) (node (node (lf 100615582834823) (lf 1080987069898653896) (lf 139104664527069) (lf 131956428636256)) (node (lf 3825541159) (lf 136903762043033) (lf 3522881) (lf 3825541159)) (node (lf 1515577) (lf 16309346531) (lf 3187075) (lf 1515577)) (node (lf 11953940565911115726914) (lf 1974385) (lf 1425475) (lf 11953940565911115726914)))) (node (node (node (lf 10403029131) (lf 5973352521) (lf 134706483716307) (lf 136351656640566)) (node (lf 12550643867) (lf 6241820693) (lf 3514795) (lf 12550643867)) (node (lf 130853629149350) (lf 14161633435) (lf 3424599) (lf 130853629149350)) (node (lf 3959840795) (lf 1908841) (lf 16107307120) (lf 3959840795))) (node (node (lf 936845490254913672) (lf 6241755211) (lf 16443662549) (lf 123158187999296)) (node (lf 19193348118) (lf 122609976631495) (lf 3490079) (lf 19193348118)) (node (lf 16308953267) (lf 16980353237) (lf 3342691) (lf 16308953267)) (node (lf 106115557187741) (lf 16040960227) (lf 133051108442136) (lf 106115557187741))) (node (node (lf 117108525703317) (lf 1712209) (lf 1024059) (lf 16643981379)) (node (lf 811043) (lf 53332287332377) (lf 3473719) (lf 811043)) (node (lf 1098981675520901268) (lf 1585320401323098192) (lf 3539313) (lf 1098981675520901268)) (node (lf 106115489988768) (lf 13429788191944442740780) (lf 1425443) (lf 106115489988768))) (node (node (lf 118209782145159) (lf 47834460741651) (lf 139104597410012) (lf 15435874405)) (node (lf 7046897705) (lf 136904298930377) (lf 3260741) (lf 7046897705)) (node (lf 66524279136281) (lf 893029) (lf 3391869) (lf 66524279136281)) (node (lf 1745101) (lf 1657386792527921200) (lf 1425509) (lf 1745101))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf7a34cc28b0581 0x99c12e469b86fe 0x1a7e11582008d3b 0x12da350c5830a81) (w 0x1a8e27684b78b06 0x1a9633a83a10cf5 0x6a227bc4a109ed 0x15c42b746a78122)) (q (w 0xe5a355c4f10d53 0xbd410046ad86ee 0x1ac62b8852e8d5f 0x1ad61b286b38ade) (w 0xe8422546b7889e 0x1aee25b852a8d73 0x113a35ec5830ad9 0x14aa2b7c49b0ade))) (q (q (w 0x1a842b646bf8b06 0xe8435c83870d83 0x13962c184e48d87 0x136a362c49d0a89) (w 0x160c2aa46c78d7a 0x1b2e359844e8d93 0x153a260c4a10981 0xf7c263854f8ad6)) (q (w 0xf7c2a784fc8d9b 0x41c08f43df83ee 0x1dc07581728a9f 0x1b4620f83cc8d9f) (w 0xf32369c1b50bad 0xb1a36ac1ef03e6 0x112420146d780f2 0x14ac2aa81d906ca)))) (q (q (q (w 0x52c007444989da 0x130c2bb84d48297 0x59209bc0e1026e 0x1b242a044d582f6) (w 0x1a9e0d886a68d93 0x10a236cc3e10811 0xf841e646db886a 0x1b7e1da84548dbb)) (q (w 0x14ca370c64f001d 0x1b9627a86e38a6a 0x156c28a46e786c6 0x145e29a85168a2b) (w 0xd8a24dc49b09b9 0x27400744dd8d76 0x160427346e98136 0x27c31386e889cf))) (q (q (w 0x1b9e37381d68dd7 0x3a376c665001d 0x189c00746ef8c76 0xd341a482008de3) (w 0xbae17586ae8693 0xd360f781f10641 0x113a357c58309b5 0x1abc27646f38d56)) (q (w 0x1bde24f84e08deb 0x12ec37cc5710a3d 0x147237ec2b70df7 0x1c062b686ff8b06) (w 0x126c25d4703856e 0x1c1e308800e8e0b 0x19c2384c6f90a25 0x1c2e31e861302f6))))) (q (q (q (q (w 0x802386c0ed02e9 0xb5430f470f8686 0x14aa388c6150c26 0x16042bf47138dfe) (w 0x127e24f84be8aff 0x185431f817b0cf5 0x1c5627d81f6897f 0x126607084990995)) (q (w 0x1162265c43508b1 0x8c0d347178872 0x1b940eb47198352 0x7b40f882c88e37) (w 0x1c7e08383d08e3b 0x382390c12903b5 0x10d421346cd8d9a 0x1c962c185108e47))) (q (q (w 0xebc34847278a56 0x10d422a47298d16 0x19b41d7866a8e57 0x1cbe36285208e5b) (w 0xe6a398c5710a25 0x47a399c0ed07ea 0x6d4319473581da 0x6ec30447378bb2)) (q (w 0x7cc1ce47398b8e 0x41408f473b83da 0x17e4007473d8912 0x1d06082811a8e7f) (w 0x1034205822d0775 0x1cc0a281708e87 0x8ac117840e8e8b 0x1d2624e85588e8f)))) (q (q (q (w 0x1d2e2fd82d50c0d 0x158201cc0210071 0x4c40d345618b06 0xd9e35983668e9b) (w 0x1d3e0a681550351 0x130c3a8c5770919 0x11323a9c0e10002 0xb942274755873e)) (q (w 0x123c24680008eaf 0x5a43638450891b 0x5e40bd85c0891f 0x1d660bd85f48d8f) (w 0x1284274475b8be2 0x13a60bf844e8943 0xb941b3817f0ead 0x1d5e1d0845086cf))) (q (q (w 0x13ca3aec3e1079d 0x10b423f449d893a 0x127624e85588ebf 0x156621681b10905) (w 0x1c3a3b0c3e108fd 0x1d8e190870f867e 0x75437ac6f502cd 0xbac03a82c28ecb)) (q (w 0x54c2414767801a 0x12140ad847e8ed3 0x1db61d884088ed7 0x1dbe0f781f10651) (w 0x141a3b8c39f070d 0x70424145078aee 0x1dd637f85548ee7 0xca23bbc17f0c91)))))) (q (q (q (q (q (w 0x15c42a147798516 0x1df619c82008ef7 0x1dfe00880150591 0x14423c0c2a90401) (w 0xeec20445118d7a 0xb9c17682008777 0x1e0e17f82008d7b 0x1e1622a815708b5)) (q (w 0x113a3c3c3370ef9 0xee422a478985b6 0x1e36084811e8f17 0x59a3c7c23b0651) (w 0x5540ef47918936 0x1d4427d479383c2 0x5d23a8c1f70002 0xe7c22b4795828e))) (q (q (w 0xdbc115836c8f2f 0x1e6e155847e8f33 0x157238dc71b06c1 0xa2c162479d8a6a) (w 0xd0c11c83248f3f 0x1b5e17586d68f43 0xd823d1c2ad0849 0xcec24147a585ae)) (q (w 0x2fc37d82b48f4f 0x1ea635d83608df7 0xc84048832b017e 0x1eae145835b0ef2) (w 0x1eb6194824d0645 0x10aa3d7c069017d 0x4f40b847b1828e 0x8b4111839a8f67)))) (q (q (q (w 0x1ede1bb84248f6b 0x7523dcc15508b1 0x1bcc0ea41bb8376 0xdb406482788de7) (w 0x1eee0ff81fd06d6 0xadc3dec71306c9 0xc0417d82008f7f 0x4841cf840e8f83)) (q (w 0x1f0e0c281d908a2 0x69a3c1c2f90f05 0xd923e2c15302b6 0x25405f46bb8d76) (w 0xb9435a84508f8f 0xb5c37e46b58742 0xf323e4c7af00d2 0x1e7429947cb87ca))) (q (q (w 0xe8c13583fc8f3b 0x1f3613384008747 0x18123e7c26706c5 0xf523e8c45d0516) (w 0x10fc21247d38476 0x9723ebc3770fab 0x148a3ecc3650e4e 0x59a37bc1670dee)) (q (w 0x53422c47058e0a 0x147c35883608fb7 0x1f7603882b70d63 0x10a235dc6bb017d) (w 0x10dc17487df8fb6 0x1f8e13383fc8fc3 0x1c43f2c6fd017d 0x1fa61ab85fc8fcf))))) (q (q (q (q (w 0xd923f5c02d0051 0x117c30447ed84ca 0x1fc605c85c68fdf 0x1f223f9c45f0be5) (w 0x8242fe83270122 0xbf415485ab0bf6 0x1f8421487db0f06 0x18040ff85f9086e)) (q (w 0x1fd601d858a8fc3 0x1fde0a3843f0851 0x1fba281c50303ed 0x4fc21447f98876) (w 0x1fdc2f987f90ff7 0x24405f47f78be2 0x1ff619583608ff3 0x12ec3fe87f9064d))) (q (q (w 0x147c2c185710a56 0x1fdc03882b70a3a 0x1fa42fd82090e96 0x1f8630087e106b6) (w 0x1f563f083c30fa9 0x1f523f0c0150731 0x6142fa47d58fae 0x1fde03d85aa8faf)) (q (w 0xe841c386c108a1 0x136a360c6010c06 0x101422a44db8d7e 0x10941df848a880b) (w 0xff43648386877f 0x148a35fc3a104ce 0x33c13c46c98a6a 0xfac1b5836d0ffb)))) (q (q (q (w 0x200606783708fff 0xb02401c19103c1 0xf042454805842e 0x14dc27b81ba900f) (w 0x138e27c84e29013 0x202e16080130589 0x1f5419082ad077d 0x14821dfc7d5100e)) (q (w 0xd7a3eac2b70ab6 0x99c403c3fd0f3a 0x203e0d2810c901b 0x1e2a402c80b1009) (w 0x44079481185de 0x1512079c16f02e2 0x8c40747d58faa 0x171a407c42b07aa))) (q (q (w 0x1c435d4813813e 0x51c3f948158122 0x1e2c16588150be2 0x10862fd85fd0842) (w 0x108440ac4390851 0x203c1b986bf0c0e 0x17ec2fe820904ce 0xc9c244835b06ae)) (q (w 0x95412783d70642 0x18041f286090c06 0x17e41df820107c6 0x10940a9842a877f) (w 0xefc407c3770843 0x205e153878a877f 0x8241fe87750565 0x181c3a583a104ce))))))) (q (q (q (q (q (q (w 0x206610482b28eeb 0x1ef613387bd0565 0xb2c40dc4390f15 0x9ec10487bd103b) (w 0xf8c3018601077e 0x17ec2fc82890402 0x207e2fe83bf0516 0x1dd2410c071017d)) (q (w 0x8041f18603103e 0x17f414582890bf6 0xefc13d83d70bf2 0x94c1b547758c02) (w 0xa1c177820104aa 0xc9404887ae903f 0x147c2b884bb1047 0xb2c18182b30b56))) (q (q (w 0x9ec12a825306d6 0x205a1e0c3c10bf6 0xf0240bc2010f06 0x205c24585fb0412) (w 0x17e41df8775103e 0x10141b543c18c02 0x8043c182a7054a 0xefc2fc83c107c6)) (q (w 0x1f4430443c18eea 0xc2c067858a880b 0xefc1b7836b080a 0x94c12a83e503fe) (w 0x207e06785aa8617 0x7dc29c857709f5 0xf04185877489f7 0xf0614482008617)))) (q (q (q (w 0xc2e1df85f90616 0x10123bac3eb0915 0x17e4143820107ca 0x206c3a54287877e) (w 0x9ec10487bd0596 0x17ec3018601077e 0xe841c34287850e 0xc2c14387e8880b)) (q (w 0xc2e1f183c0850f 0xa1e1df85f9050e 0x206e21c813f084d 0xa943dcc7b90905) (w 0xf9421a82010546 0x209e133835e904b 0xa1c414c3f10915 0x13f627e81f69057))) (q (q (w 0x109c0a8814f0fe1 0xe7c40384390666 0xf5c3de8203072e 0xa1c1f8837704f6) (w 0x17e41df88250c12 0x6542d547bd84ce 0x1ef416582d70e2e 0x17ec10085fd04ae)) (q (w 0xa2c144830d06ae 0xefc2fc882b0636 0x5410a47bd8c06 0xe5a00ac3970732) (w 0xe7c1fe47f1877a 0x160c2aa801504ce 0x17ec3a582b30a3a 0xf5c2fc882b057e))))) (q (q (q (q (w 0x80c30183bf04f6 0xddc1f887bd0fe2 0xef43f042bf850e 0xf541928023001e) (w 0xd5c100824f04aa 0xafc2fe8289051e 0xefc2fc87bd0fe2 0xa1e14383f106ee)) (q (w 0xa1a15fc3af08a9 0xa1e1df85f90616 0x11fa185c73903a9 0x1843d543bf886a) (w 0x201416582170592 0x6ec2fa47bd8bf2 0x19c3ca85f0904b 0x1dfc2f987ab00c2))) (q (q (w 0x201416587bd08be 0x201417b85ab0bf2 0xc8438786090bf2 0x1e562fc82010472) (w 0x1e542fe82ef1009 0x1fe2177c35b0bf2 0xcac133807109ba 0x8043d682390642)) (q (w 0x17c42fd86030bf2 0x8e419c83208f2b 0x1e543dec5fd0f57 0x1e5617785f90402) (w 0x1824415c70f077d 0x63c03b8170905b 0x51c00787c90b56 0x117c2f980a30142)))) (q (q (q (w 0x8043d680910bf6 0xbbc2fd82090bf2 0x1fea3cac7950c02 0x1e543de47fb8872) (w 0x17e441685f90402 0x1a42d54795850e 0xd7a417c2b70f7b 0x2074418c2b70e26)) (q (w 0xccc4098326903b 0x117c2f9881d0656 0x824301826700e2 0x51c40a48138c02) (w 0x17f440985f10fe6 0x17e410083570472 0x20b43ca82ef0bf6 0x7da177c5f9050e))) (q (q (w 0x14a410385018a02 0x3841b984c9070e 0x10b421880fb084a 0x157435c84510806) (w 0x14cc29a85730a8e 0xe84403835f07b6 0x8e4190453384ce 0x201416585330656)) (q (w 0x17fc2ef85f70bfa 0x17e4100823d0c02 0x1e5617786070c06 0x1e52409c1850b55) (w 0x1e562fc82010f56 0xce42fe874b0a65 0x1e5411c83210656 0x18042ff85df0bee)))))) (q (q (q (q (q (w 0x180c2fc8201047a 0x11fa3cac2ef0c0e 0x160c295835f0656 0xe1c3618541085a) (w 0x180c13386010742 0x1ae4195875e902b 0x1d7e295856d06be 0x1d8a40ec18503a9)) (q (w 0x8043ca86090472 0x44c1ef47638bf2 0x100c17082dd0f2b 0x17dc2aa875f07fa) (w 0x1d7e30483a10bfe 0xd7c416c6b30895 0x1214240832b085a 0x1d7c239835e9067))) (q (q (w 0x1b0c2a085830a56 0x82413383870d7e 0x17f41e6874b06e6 0xd6c2fd83570472) (w 0x181c1d087630912 0x1804143860305de 0xbbe2fc8201047a 0xeb23afc26f0819)) (q (w 0x3e61c3838d01f2 0xb9416280750b55 0x53c24043ad8596 0x20d621a84290ec7) (w 0x1fca393c72706c5 0x182421c84290282 0x9bc2c547f3906a 0xbbc1f587f30776)))) (q (q (q (w 0xbbe14385f90402 0xf243c582a90641 0x28c19447f387d6 0x20de19f83be906b) (w 0x10dc21287f30915 0x1a43df47f385de 0xbf441dc5ab1073 0x180c3c582670596)) (q (w 0x1dc241ec6010412 0x97c29a84090a8e 0x1a415b87bf0a46 0x148e16582fd0b56) (w 0x17c43b8c07102cd 0x4c422f85f3028e 0xe1c2a2855b09be 0x115422c839f02ee))) (q (q (w 0x17f4104883d0a46 0xd6c1ab86090bf6 0xdcc3f98489106e 0xa1c21b84250852) (w 0xeea26fc2ef0c02 0x144435c452387d6 0x97c3ec45118d3a 0x180c1f583bb0fe7)) (q (w 0x17ec3a582090a22 0x17e41908235100a 0x180426f8607050e 0xbbc15682ab085a) (w 0x20de2fc88048a23 0xb6c03487030895 0x180c2d582090742 0x17ec24583eb0ffe))))) (q (q (q (q (w 0x7fc28885fd106e 0x10b430084df0c0e 0xab617782ad0556 0xc82288c3d9100d) (w 0x122c15484250792 0x209a381c2ad05de 0xcac19b85fd0e96 0x15042c1852b0642)) (q (w 0x17ec1d08209070e 0xfac1e488050c06 0x181c17786010bf2 0xab4212837309be) (w 0xcfc23f42ad8e06 0xab6156848a8a83 0x180a381c80906c1 0x14423ffc601080a))) (q (q (w 0x14461d0853304ce 0x17d43ad81850fed 0x1afc23986c28a67 0x150a288c2090a22) (w 0x180c3ff869d0e62 0x144440a86088a87 0x17fc2ef85f70c06 0x1804104842506e6)) (q (w 0x4fc03885f08a23 0x14441dd825f0f7e 0x8241ab85fd0e96 0x17ec24486070c02) (w 0xa1c26f82ad0852 0xab41ad82ef087e 0xbbe1a4847e855b 0x122a1ddc2090d39)))) (q (q (q (w 0x8e410044df86ae 0x1afe027800e8a23 0xa24156c80f0559 0x1cc62fc877d0d87) (w 0x1fde1b5826d0b15 0x156c29082b30596 0x17ec10487ff0a8a 0x1b0c10087310516)) (q (w 0xdcc244860104f6 0x15161f585f9055a 0x15c425d83391045 0x16ac10482b30a3e) (w 0x205c16583030bf6 0x1514303878b1022 0x9ec2fc841f0792 0xfac2448601055a))) (q (q (w 0x156e38082b28a8b 0x17ca361c1850de5 0x108c0d282ef0fde 0x440b741a58bf2) (w 0xce43fb442382e2 0xc0c3d785aa8e63 0x15b425d86b90c0e 0x147428f85830ae2)) (q (w 0x10b439882cb0566 0xc9404881a5084e 0x82411c833907a6 0xa2c14485fb0402) (w 0xab413d82870bf2 0xfac30184890c02 0x7cc1bc41a58a8a 0x8660f682188607)))))))) (q (q (q (q (q (q (q (w 0xa4210ac1ed0429 0x7b410b429183e2 0xde61ad8778842f 0xeaa06dc0db0205) (w 0xe04219410386fa 0x82e0f2820a8757 0x4e211bc1e7046d 0x364073413981ba)) (q (w 0xa0e0f4828281cf 0xdd206cc0d901d1 0x37409b40df81be 0x3a61a587ba81bb) (w 0x209bc4950001 0x12440004375892e 0x624980008867 0x382248c4c301c1))) (q (q (w 0x131c0704493898a 0x38626480e0892b 0x92a0fbc4ff03ed 0x15ec231424b8a1e) (w 0x118e2be8462892f 0x92a259c5810965 0x14d4254424b8b02 0x12ae27c84aa8953)) (q (w 0x1412261c5770a71 0x15dc26644c58aee 0x124e2bc8492898f 0x10ca264c56b0a75) (w 0x15ac24a44338ad6 0x13362b584fc892b 0x7da000c5530001 0x14a428541f78aa6)))) (q (q (q (w 0x4de294813689f3 0x128a27ec5290a01 0x13ac25344a389d6 0x12c627584b0894f) (w 0xdd226cc4eb09b1 0x7ac06f437589d6 0x7cc00740df86f6 0x13ae0f1800e86f7)) (q (w 0x3a27fc65d001d 0x1cbc1c345018cb2 0x17e41e082ac8a0b 0xb6416784fc8783) (w 0xb662ad86b8859f 0xf320d2c1a509bd 0x20a40d2450b8472 0x127420041a586ae))) (q (q (w 0x1c0415a449d83ae 0x138c0b3450f889e 0xa9615287a28a3b 0x14fa28fc3ed0915) (w 0x3241b7452986ea 0x114229ac34f04da 0x4841cf81d90d56 0xe6a29cc40d0812)) (q (w 0x3c439f453b81c6 0x24413d832281e3 0x1a437d4545856a 0x156e10982c88aa7) (w 0xc2a2b5c20304b9 0x1ac287430b89ee 0x17e419b82008a1f 0x15c635181d4866f))))) (q (q (q (q (w 0x120a2bbc3d70799 0x15ac16042a7854e 0x15e61eb83fc8ad7 0x113a287c17f0a1d) (w 0x15b42bdc1d50ab2 0x15f629286ff09ee 0x160616d87fd0b55 0xb14405804d0e7d)) (q (w 0xc8419180250b07 0x17e410082850d47 0x15ba380c33706ae 0x1ebc2a984bb082a) (w 0x14942be830a8aa7 0x244191827b056a 0x16ac03481850aa6 0x3a406980cf0bea))) (q (q (w 0x18142fc820104f2 0x1c042fd8581034a 0xcdc1ab836d06d6 0x106422742798c0e) (w 0xfac26f430b82ce 0xdac13a858a8adf 0x1c061ab83370b03 0x17ca398c45d0c09)) (q (w 0x1c0413c477988c2 0x1e9c0e0877884f3 0x154a380c45d0c12 0x17d23bcc091030a) (w 0xd5c19187790e02 0x117430447018596 0x17ec38085aa8ef3 0xb9c15182fb0556)))) (q (q (q (w 0xcdc2fc820104f2 0x9e60d286050c0e 0x1c063b380790e7d 0x1ee23b3c1550905) (w 0x9e417c87790882 0x18142fc8201066e 0x3242c54279834a 0xcde1cf840885f3)) (q (w 0x1e6a07fc0ff0205 0x3ec22641038552 0xe5a1d4c3a90806 0x54c0d444418762) (w 0x1e2e09681de8ef3 0x1e6e11382230811 0x1e8e206822d0815 0x103a356c3f10d59))) (q (q (w 0xddc1e647bb825a 0x112a3fbc3f10fdf 0x10f421347fd8756 0x90c11f825c9013) (w 0xadc02382829023 0xdd428d48158566 0xacc15b80470506 0xa1c1d886ac808f)) (q (w 0x208e1f0876a902f 0x1464156821b03ed 0x17fc159881504f6 0x1cfa28cc6050bee) (w 0x1ab414782118422 0xcac4118608904f 0x112c07f844e906f 0xff4239844a81ff)))))) (q (q (q (q (q (w 0x20f60e581dc88e7 0xcd626685270669 0x8ec11c82eb0b05 0xd6c2fc83210646) (w 0x142e1f1850a899b 0x782293c35b0915 0x8dc12e483f825a 0x1b661f586d89083)) (q (w 0x1e5203fc07f0ab5 0xe841fe8403048e 0x156c41186028ab7 0xcac30385f70bfe) (w 0xa2c35147958c12 0x72c2fa46a386b6 0x210e09081b10e36 0x1fbc422c2390781))) (q (q (w 0x211e35688170762 0x80c13d86b10565 0xde404e83548d63 0x75437283609093) (w 0x1ab411782c08dcb 0x2122425c2ad041a 0xab411d81fb03fa 0x1c0416148498516)) (q (w 0x1334106870e8e03 0x13361ad85f90582 0x1d42426c09d06f1 0x1aec3ec806f040a) (w 0x27c2e3832f0662 0xc8419182350122 0x177c2fb85ff0656 0x3c63a280f0909f)))) (q (q (q (w 0x17cc3c7c0a30f1d 0x3c41cd485188c2 0x113c2258177073e 0xe7c29d84d490a7) (w 0x1d6c2278451082e 0x8ec192453b8be2 0xfc429d48558146 0x105435c453b8bea)) (q (w 0x14bc37f86a90566 0x1b143ff48578a56 0xacc16c85210826 0x215c1af884f04f6) (w 0x8243ba860304ce 0x17ec30388290c02 0x181423085f30e96 0x181422e883685b3))) (q (q (w 0x1de63bc8480906f 0x1c3c18887a31086 0x17e41f088370ed6 0x17cc22e86090e96) (w 0xb64244860508c2 0x210e0e28482906f 0x17cc22e8609085a 0x8ec193484f88c2)) (q (w 0x213c42948598146 0x6aa42dc4610be6 0x1fe42428327078e 0x17c429d80710382) (w 0x216422e860910b6 0x143242dc4610be6 0x217e420885d86ea 0x80c15988110502))))) (q (q (q (q (w 0x1c9437f86a910b6 0x14ac29784c109c6 0x17dc19583650a6e 0x5ca430c2670bbe) (w 0x17c4227817701e2 0xacc0308071082a 0x216442d82031062 0x138c26084610be6)) (q (w 0x1aa429586ff0a6e 0xe5a078c35f0a5e 0xff40d5839f078a 0x120242cc3d708fa) (w 0x1824429842d038a 0x11842f9810b08ba 0x14ec0e0877890b7 0x181c42c83d110b6))) (q (q (w 0x11842f9845d0c12 0x544047453b8c0a 0x17c4227817702e2 0xacc0308071082a) (w 0x80c11282291062 0x1c3c18783110a76 0x1bfc3a486a901e2 0x14ac298852f09c6)) (q (w 0x17e4430835f0a6e 0x18243a585fb0c0e 0xb64244860508ba 0x3c641b860304ce) (w 0xcc401583dd0495 0x1c5425780990922 0x9f424680010752 0xad412d84150502)))) (q (q (q (w 0x14bc37f87490d52 0x81429585310a5a 0x1a43df86bb06ca 0x1072000c26708c2) (w 0xf540d783730262 0x17c442788530216 0xad415980710406 0x14bc37f85610d52)) (q (w 0xc6418d83650a56 0x16ac078827b061a 0x20dc30182670002 0x181c2ef85f70bfe) (w 0x11842f9874b0bf6 0x616c84890c0a 0xf841e6830f0ed5 0xc0c24482670c06))) (q (q (w 0xf3411a87d88057 0x215c1b240f187c2 0x82401580f10c06 0x122400086010606) (w 0x1d2c2fd860705b2 0x6302845d0c12 0xad2015c4d101b1 0x42c10840f1882a)) (q (w 0xddc3f783d5050e 0x8441e0422987e2 0x17cc11482390476 0x1824407845f051e) (w 0x8461f888471046 0x1fbc14381fb07d1 0xe7c356422987e2 0x1d2415983fd0406))))))) (q (q (q (q (q (q (w 0xd9429585310dfe 0x9ec18c87ef07ae 0x99c1f88829101e 0x1d2c2fd82110c06) (w 0x205c11442118002 0x203c18986b10fde 0xcac1f8874b0bf6 0xe7411383988497)) (q (w 0x1fbc187848a84b7 0xddc1f8842508ee 0xe7c406860285b3 0x1fbc356884707ae) (w 0x92c16c83130d62 0x17ec1f882110656 0xd7a108c0010e96 0x5bc13381770d96))) (q (q (w 0x10a41c98603085a 0x122c0a387b10a3e 0x10a423d81a88497 0x180c21e87608727) (w 0x7d411b43a984ce 0x1bfc1ba80470a1a 0xd943df852b00de 0x117c30483a90fb2)) (q (w 0x10442ef85f70be6 0x1f121eec6010412 0x51c3d884290796 0x10743f385f0883b) (w 0x82419183210122 0x410883dd0c02 0x3ca20ec5fb0e96 0x51c21480f382ae)))) (q (q (q (w 0x1d2c000821107ba 0xcdc1c343dd8bf6 0xcde21083730786 0xcda23dc3e10909) (w 0xeec12e860304be 0x1b143fc8327046a 0x149429084c10a2a 0xf742f88071056e)) (q (w 0x43a5841d0912 0x17ec10886010412 0xacc14b86b887bb 0x14bc37f86a9008e) (w 0x824133835f0a56 0x56c04f81a8883b 0x7ec0fe842906aa 0x117c2f982ad028e))) (q (q (w 0x1dd430144af8c12 0x1804195851f883a 0x17ec3a584110422 0x42fb85df0c0e) (w 0x6d438d452d87ba 0x10f40e584808a77 0x1e8c090853b0bea 0x17c22b0c3eb07c2)) (q (w 0x17ec1ae84af0fba 0xada358c32b0e96 0x51c37f85f100e2 0x17cc1b083930a56) (w 0x1c3c1a385c70ac2 0x180c29683110d62 0x17e41ee832b083a 0x1d2c30385df0bee))))) (q (q (q (q (w 0x180410480010822 0x109a1c9c5fb0422 0x6bc1e583dd82b6 0x14b60a383250352) (w 0x171c358c33306c1 0x11ac0ea46cb813e 0x13dc2fa875b089e 0x1de637f856d0a4a)) (q (w 0xfc01d80c70061 0x162c00c8779025a 0x9741e0860304be 0x14b411a82390776) (w 0x181c42a873f064a 0x148428a8001051e 0x182422f85f30d96 0x9ec15986f90a5e))) (q (q (w 0x84430082090726 0x102200cc74b0bf6 0xe1c1cf836504be 0x109c1b983c50ffe) (w 0x181c0a380f3035e 0x1eea01dc4890c02 0x112c2c5875b073e 0xd94234825f089e)) (q (w 0x15b437c852f06c2 0xfe24486070dfe 0x99c1d084730839 0x6401d803f0c06) (w 0x182422f85f30d96 0x104430385df0bee 0x14843a486c50002 0x1bfc2b686f90a5e)))) (q (q (q (w 0x1d2c1c9827b0566 0x17ec10886010412 0x8d41d4825c8033 0x1d8201dc209064a) (w 0xfe1f583e10da2 0x204429e84f91081 0x1ffc133841d01be 0xec18f803f0c06)) (q (w 0x145420885df0bee 0x9ec15985210d8a 0xff201dc6010412 0x99c1d083730aee) (w 0x180401f86030ffe 0x6401d84890632 0x1d2436280010c0e 0xe4c13d82b30a42))) (q (q (w 0x84430082090e96 0xc3428f40198bf6 0x18041c980190656 0x17dc00084110422) (w 0x1d2c2fd86070bbe 0x80c03082c88003 0x24411a87d90d76 0x661ad83230642)) (q (w 0xee2ae86e306c9 0x1dac1eb803f87fa 0x180c30083a104ce 0xd6c41188290c0e) (w 0x4302845d0c12 0x15543ca836281e7 0x97428a87250a62 0x1cfc03c82c30406)))))) (q (q (q (q (q (w 0x133405082350c02 0x180c13383230642 0x18241ad88551046 0x6bc0a781aa8423) (w 0x80410782c68587 0x117430485f907ca 0x17cc42a873f0596 0x1dac302835b08c2)) (q (w 0xa34142873f00f2 0xb7417285ab0422 0x215407982cb05c2 0x117423086090be6) (w 0x41ad86070c0a 0x180c13386ba81e7 0x8bc16486d900c2 0x182415682250456))) (q (q (w 0x84604882cb08be 0x182425b852b0d95 0x180c03086d9017e 0x8ac11782670592) (w 0xb2c1568019044a 0xa2c19180910d46 0xc8c10885f306b6 0xd6c079828b0d46)) (q (w 0x1e6c16040198002 0x15841f082cb01e7 0x181422f860907d6 0x7d43fe421188c2) (w 0x12642a885690d36 0x100c228811301f6 0x14c429787490d52 0xb1e1d0835f100e)))) (q (q (q (w 0x25418fc4dd017d 0xb1c16582c500c2 0x171c108860304ce 0xb6438783470c02) (w 0x117c30286090516 0x177c2ff85f908c2 0x1b62108c32b06b6 0x1dd216cc22b045e)) (q (w 0xea6000839386b6 0x131c0e0875901cd 0xf5c07d84911066 0xff422883890226) (w 0x1ae41d084130806 0x177c2ff88290c02 0x180c133845d0c12 0x14bc35087490d52))) (q (q (w 0x3ee1af852b0a62 0x1a72089c60304ce 0x28419482350e4e 0x1c04101820f0e7e) (w 0x44c16582e50b56 0x180c133835b10a2 0x181419580fa8227 0x1cfa07dc60304ce)) (q (w 0xf5c1e9810b0dae 0x180418183a107fa 0x14c43a485f91052 0xf4a209c32b06c6) (w 0xc0c08583a10af2 0x83c106873f0c02 0xd8c29887490826 0xc4c07d82e50b56))))) (q (q (q (q (w 0x180c1338113051a 0x182438783430752 0xd6c2fc860508ba 0x6410885f30656) (w 0x6ba07dc6070002 0x1022089c20f0296 0x44c160822b045e 0x27c1bc83cb0786)) (q (w 0x7ec0fe842106aa 0x17e415683eb1092 0x44e145835b06ba 0xfac1f082d901e5) (w 0x17c40bf816681e7 0x1c3a115c131028e 0xd6c2fc811301e6 0x5fc35a41138516))) (q (q (w 0x80c16082f50b56 0x27c1bc82350a86 0x1804210835506e6 0xab442581fb03fa) (w 0xd7430384af0be2 0x180c133828b06b6 0x180412585f08753 0x10a421686b906ce)) (q (w 0x14bc27186a90456 0x1841af85ab0a6e 0xb0416482cb05ea 0xb1a115c2670656) (w 0x180413385df0bfe 0x8ec1bc424b8c06 0x92c1d6873f0146 0x1c3c115820f041a)))) (q (q (q (w 0x44c30183a908ca 0x17cc07d84110516 0xd6c00c832b0422 0x600086070bf2) (w 0x6621e8141084d 0x15619280550521 0x7fc19c82390f56 0xc0441740fb86ae)) (q (w 0x9ec15941138596 0x8ae39c881c8423 0x92e2fa858b103e 0x162a163c6ad0c01) (w 0xd9e0d2833984e2 0x17f2125c2f90495 0x203a17cc0010ade 0x8aa1d4c2290626))) (q (q (w 0x11442d5857509ee 0x204c115c2cb0602 0xe8419c83710602 0x1e6419e83a90c02) (w 0x180c0d283570c0e 0x209c40743ad8bea 0x84637f82108797 0x114404f856d0646)) (q (w 0xc042d581850456 0x1082115c3570596 0x11441b9856d0422 0x180c30083a10d82) (w 0xeb430242118c0e 0x42fe860908ba 0xce41b843ad85f2 0x104e00085fd06ae))))))))) (q (q (q (q (q (q (q (q (w 0x8440bb81bd03b9 0x180410484130596 0x17ec1d687990752 0x6941ab845f0be6) (w 0x17f4304845d0c0a 0xdaa108c2f90002 0xd5c1e58367045e 0xce41b543ad834a)) (q (w 0x8241d0822b0797 0x6942fd83ad0c02 0x180c2fa845d0c0a 0xd5c42a860705f2) (w 0x117c2f980010bfa 0xf641fe422b8c12 0x10c435c43ad84c6 0x14f41d682cf0a32))) (q (q (w 0x8241d087ff01be 0x1d2411583a90c02 0x13cc37f86a10d52 0x17fc12584ed09e2) (w 0x18142fd86070bee 0x42fe860908ba 0x8ae10882f90c06 0x8ac167c0d30b15)) (q (w 0x84600085fd0422 0x1a8a115c7310c11 0x84411581a505da 0xb0217cc0010bfa) (w 0xbb41ac82230fa2 0x6941768371034a 0x17f4108822b06b2 0x160a1d4c6090002)))) (q (q (q (w 0xde42f984138146 0xfac350833708be 0x14cc0dd860109da 0xb142e38203041a) (w 0x181c145833d0582 0xbb42fa83590c12 0xda4108822b034a 0x42fe82f90752)) (q (w 0x80c10687fe85f3 0xa2c21082c106e6 0x92c27686a10c0e 0x69417683a905f2) (w 0x8441ac86070456 0xea2108c0010bfa 0x42fe8211059e 0x9e4129876a8423))) (q (q (w 0x84419d879906de 0x1daa115c0010bfa 0x9e4108824b87ca 0x17f213cc0010bfa) (w 0xbe613c80010796 0x15f403485450aa5 0x16ac10885f5030a 0x42fe82790602)) (q (w 0x181430382f90596 0x8ac00085fd059e 0xbb41e542cf8bf6 0x42fe8279059e) (w 0x42fe82110676 0x9e600085fd06ae 0x1b62167c14702dd 0xd5c11542f98762))))) (q (q (q (q (w 0x1fa2115c0010bfa 0x15640ea43378002 0xcdc16c858086d3 0x17f413c81a50422) (w 0xd9c13c43378002 0xd5c1b580010bfa 0x1f5a1b3c0010bfa 0x15b42c5845101a6)) (q (w 0xe8410481130dfe 0x8ac19b86030596 0x16ac17685fb0c0e 0x9e40d283670602) (w 0x8bc16380010bfa 0x9e40d28367044a 0x84419d80010bfa 0x802000c0010bfa))) (q (q (w 0xfa2089c3450682 0x1c52108c3cd04aa 0x9e6420822b8a0e 0xeec1698209047e) (w 0x1b6219bc29904ce 0x97c1338603076a 0x4b6096840c868b 0xd9e0ba814d02e5)) (q (w 0xea60ec817708ad 0xa06140806f0571 0xba617982e90401 0xd7a20ec0230219) (w 0x52218c32d059a 0x80200ac397044a 0x78217ec30505fa 0x94434f4473832e)))) (q (q (q (w 0xc4c2b542518552 0x15419044af846a 0x13361ad882880ab 0x137624283e50401) (w 0x115a283c1b703a9 0x1f2a28fc4430316 0x110c421452d8472 0x1c3c1d987848a67)) (q (w 0x150e00085f90a66 0xf9424281a307a5 0x20d1c2390f42 0x11842f985458a66) (w 0x181422e86090aa3 0xed41fe86028aa7 0x110c22a4559873e 0x210412085590ac3))) (q (q (w 0x97414083750a1a 0x18042ef85f70412 0x14ac37f87250a86 0xd141b185310e92) (w 0xcac00085f90e1e 0x42c01887f48ad7 0xf5c20183d30242 0x8c411685590c06)) (q (w 0x1584000839f076a 0x15ac2fd835b095e 0x14ac29887250e92 0xd0c1a3834506c6) (w 0xc0c2a9832b0e1e 0x17cc2fe85f90a86 0x181422e860908c2 0x12240d140318002)))))) (q (q (q (q (q (w 0xfc4181410b8a5a 0x5ac28f85f08347 0x18041f8839b01c6 0x1bfc15a82090836) (w 0x14ac034883909c6 0xd7c2d585fb0a6e 0x894182822f05e6 0x1514195870f068a)) (q (w 0x18242f980310596 0x17e42fe845d08c2 0x217a018c6050002 0x1542118c2090502) (w 0x181422e86090676 0x62c22c40318062 0x70c09d81a88503 0x5415e82ac8a87))) (q (q (w 0x1ab41bb83f1044a 0x89c16042bd8bf2 0x10e41404545855a 0xa2c1ad85448503) (w 0xecc42282288a8b 0x1546147842a8453 0x154e2fc82871055 0x2fa2acc79d06c5)) (q (w 0x51c0d4456180ce 0xa2c17982ac8ad7 0x21022b7c0310002 0xfac27c860304ce) (w 0xdcc06f83cd0a7a 0x148428a86c5070e 0x1fdc30082090566 0xf0413d823d0472)))) (q (q (q (w 0xa1e20882ad050e 0xb2c2fe839f045e 0x15e62b785fb0062 0xb2c15683051075) (w 0x21041d1822a8b03 0xd7c218823f08da 0x14543a4852f0776 0x9ec15985210df2)) (q (w 0x17dc2ff82670b02 0x180410482cb0bfa 0xc40008579057a 0x1ef2115c56f0bf6) (w 0xadc13d82ad060a 0x10a21d1c2cb0566 0xd922c0c4390282 0x10e41d445838596))) (q (q (w 0x162c09087bb0bea 0x14bc2c1825f081e 0xe8c29286f909ee 0x824115860307d6) (w 0x17f400082bd0c02 0x15e42b785fb0062 0xe8e21880468457 0x154a115c22b0c11)) (q (w 0xc4115800105e6 0x14340fa88408753 0x1c9437f8375008e 0xd7c418852b00ca) (w 0x10c6195876680cb 0xaf4300820900ca 0x8bc1a285ab08ae 0xea42fd8553060a))))) (q (q (q (q (w 0x17f420885df0bee 0x8ac00084350596 0x82416340658062 0x9fc42e422b8406) (w 0x1bfc28c88410566 0x201c29583d90e4a 0x99c2ef85f706be 0x9e42ac83ac857b)) (q (w 0xeb427d80de858f 0x1c943bd8555070e 0xb4c16682c70a26 0x8a43008209057a) (w 0x17dc2ff83f704ce 0x17ec1cf86090822 0x65422c42bd8a8a 0xb5c20f85ab058f))) (q (q (w 0xf0414382ad0a16 0x17ec1cf83b507d6 0xcdc1d142878a8a 0x157439286ff0dc6) (w 0x11b410483fd0aaa 0x8a413382bd0c02 0x15142fd82870c06 0x177c2fb85ff073e)) (q (w 0x1152114c6090822 0x17f411482878872 0x8a6000803100ca 0xff2156c1550901) (w 0x55424083d70ab2 0xe7c22c85fd04ce 0xc4032843508aa 0x154a15ec0010452)))) (q (q (q (w 0x19421a8455076a 0x180c00082290062 0x10d422c8431057a 0x401880650452) (w 0x8a60a6842680cb 0x13b4350838706e6 0x5dc0c985f50376 0xc40d282ff08b2)) (q (w 0x182421c800100ca 0x15142fd8209073e 0xcf42e383b30c02 0xbfc116835706d6) (w 0x1940008031034a 0x24c1688750857b 0x12dc37f87af056e 0x104c1bc42cd80d2))) (q (q (w 0x6ec2768725095e 0xcf42e381930bea 0x69417f828b0d46 0x1252168c35702ee) (w 0x132406f8387074a 0xf641ed88410a12 0x6ec277857f08ea 0x171c0c985f50e72)) (q (w 0x177c2ff836b067a 0x5dc22a842d0822 0x1a841ab88290c02 0xb442fd822b0e4a) (w 0xbfc22d845f0be6 0x18240008065034a 0x69419c8031057a 0x2092168c03100ca))))))) (q (q (q (q (q (q (w 0xdac19e85c70326 0x13b419c835702ee 0xbfc15e845b05a2 0x18240008031034a) (w 0x24c29442d180ca 0x1841c380bf01be 0xa2c34c82c50406 0x8ac16643378822)) (q (w 0x11d41fc83370bf6 0x13bc25b86a10afe 0x17d439c81bb09da 0x33c06985c70b56) (w 0xdc41b5858b067a 0x1804168825f04c6 0x10b40bb83571052 0x17fc15e845508b6))) (q (q (w 0xbfc10d85df0bee 0x40328031034a 0xed414340d38c12 0xbfc06986030437) (w 0x40328031034a 0xcac1ab83ca81a7 0x1940d282ff01a6 0x1242069c0010062)) (q (w 0xdaa115c0df0986 0x115411682bd8676 0xc40d282ff086a 0x606980650002) (w 0x6000835700c9 0x1002018c3e30401 0x92c10040658f3a 0xb64081830681a7)))) (q (q (q (w 0x1bfc15941a587c2 0xb463598360859b 0xbfe09181250931 0x772183c41902cd) (w 0x9343c04337818e 0xd161cf839a8673 0xca21cdc19103b9 0x802194c28f0142)) (q (w 0x40e1f082d90206 0x1daa1d1c82d06c9 0x1e7420143a587ce 0x34e1a480d28753) (w 0x120a1d6c44308b1 0x10f424043c1887a 0x11fc22984088797 0x4840ed43d987ce))) (q (q (w 0xf9e3a487cc87b7 0x1f3a1fcc377084d 0xddc3f844098dc6 0x44028800e8827) (w 0x107e08483d08833 0x1c0a218c1050355 0x61430f44538666 0x11d608381ae88db)) (q (w 0x182a24ac37707a9 0x614372449988be 0xd2c10044af85ca 0x27c0d544c9869e) (w 0xaac151842489f7 0x1466095811a8a13 0x1422294c1070355 0x53c241454586ee))))) (q (q (q (q (w 0x1566154877c8aa7 0x69a2aec12b0239 0x7241cd456f8282 0x119c35486b88737) (w 0xe841af88070a5e 0x119e1f487ee86bf 0x542bcc22f0401 0x15fe1bb83f10a8a)) (q (w 0x160e0d58053034d 0xeaa2c5c52b06c1 0x135c2b3813908be 0x97412083fc89af) (w 0x15542a3851704c6 0x1c3c19142418d42 0xe7c071848e8acf 0x85a2d5c397073a))) (q (q (w 0xa3416482c5044a 0xa361458420842f 0x18a22e3c0ed02e5 0x177e0d881b70352) (w 0x8022f9c3470ba1 0xa9c2b3420d841a 0xa9e3b781fd067e 0x115a018c7470061)) (q (w 0x1d8a2b3c14d0af2 0x53422b457987ca 0x15e40f885668bf3 0x142421a8427084a) (w 0x15e621a84270fb6 0x17f61e7824f07a9 0xfa2ffc22f0771 0x1c437d403f84ce)))) (q (q (q (w 0x109c2ff85f88c03 0x18c404a85d68bf3 0x18ac04a85d28baf 0x19f2301c5d7007e) (w 0x1cb2303c62b08be 0x180c303803f0c02 0xfc30a4601873e 0x54405c86010c36)) (q (w 0x95c1cf814f0282 0x1fdc233801507ae 0xc6418d830d06ae 0xe0c41483f10576) (w 0x109413d81f10af2 0x562fc82cb084e 0x541f5850b0acd 0x109c21281f10a12))) (q (q (w 0x109200ac4270fb6 0xfa41e742bb8516 0xfcc3c645098bfa 0x17e609b84d28acf) (w 0x17f62d081270c8d 0x113a300c157084d 0xddc1ce42d185a2 0x190c104863c873b)) (q (w 0x18261bb83988c07 0xb32321c155034d 0x534321469b8412 0x1a7e13383648c87) (w 0x153a351c1070c85 0x41c1ea454f87e6 0x1b06077811c8d67 0x9b613682710401)))))) (q (q (q (q (q (w 0x1162365c70f0909 0xc922ffc4570bfe 0x6a2368c23b013a 0x54c0ad87c50046) (w 0xacc384825c8daf 0x13ee0e384fa8dcb 0x1e8a380c3ed0ed9 0x94052470387d6)) (q (w 0x1c263878482814b 0x802393c3e10901 0x27c191472d84e6 0x8bc11286ac8e63) (w 0x143e16d850e8e73 0x1d1e213813f0029 0x12123a5c3770af1 0xb6c2d647598656))) (q (q (w 0xb6c2dc475b8c3e 0xb5c33d476385aa 0x16da3b6c7630b82 0x19c43bcc66705ca) (w 0xfd439a476d8eda 0xb0411388048e6b 0x16fc16b86788efb 0x1e361f9848a8f0b)) (q (w 0x7c3cac257005d 0x7e05b80bb090a 0x116c22b82ab0061 0x2ee08387c48063) (w 0x1b9a3dec6bd06e1 0xbb42ac46e7836a 0x10660f884188ab3 0x142a34cc35b0d31)))) (q (q (q (w 0xfcc38f450b87d6 0x30e061839a8e3f 0xce21cdc7630ef1 0x10ec2a0433983de) (w 0x135e20b84d68a83 0x1eaa3b1c2d71071 0xd0c085477986ae 0x119e1f884668217)) (q (w 0x852209c3f10825 0x1eae35683770fc2 0x61c3e5c1cb03b5 0x1f4622f86728f9b) (w 0x1d0a3ebc2090d15 0xef23edc3ef01da 0x1cca12dc39904b6 0xe8434b43998406))) (q (q (w 0x56c22b47338d16 0x1a1c1d086928fbb 0x1fa602681a88fc3 0x184a3f7c07b02e1) (w 0xfcc08d475b8eb6 0xa2c40547f1820e 0x24e04983748feb 0xae23fec09f0649)) (q (w 0xfbc28c47ff8d92 0x201e09d81ae8a33 0x68e1e881a307a5 0x5c2406c147034d) (w 0xb3e0a382cf0022 0x1e02409c13b02e1 0xb14164871d044a 0x1e06076816e8e3b))))) (q (q (q (q (w 0x123a023c209008d 0x123e0bf82db00d6 0x85240bc13502cd 0x9c1bc421586b6) (w 0x122436040278046 0x207e0aa8170903b 0x2096240840708ad 0x76a413c13d02dd)) (q (w 0x20960e58443104a 0x802416c43508ad 0x1184378482f84de 0x1d761f5875c9063) (w 0x1a1a412c1931049 0x16da419c62f08c2 0x18a241bc07100ce 0x184a41cc5af00d2))) (q (q (w 0x20de41b85ad00d2 0xa2c3d6871d0645 0x8bc34c483b86b6 0xe3c3be4227844e) (w 0x80419c82a50d32 0x1eb43b78379044e 0x89e145835b0646 0x752152c0950ac1)) (q (w 0x95c1f4438f82f2 0x1b5c3f4800e84af 0x5bc0b8801102b6 0x15a21f4c15302ae) (w 0xd1c24144d989b2 0x1dbe09381de8daf 0x21160f981f10841 0xf4c08583f30839)))) (q (q (q (w 0x51c214410b879a 0xfac1f0812c87a7 0x11840d9822a825b 0x9a42ad83628457) (w 0x107616e82e10a06 0x1fb2423c2ff0ad1 0x3b412d42e185c2 0xe8407383888fdb)) (q (w 0x91e12383de81cf 0xd921efc1090235 0x1a843718555083a 0x124426380e70a8e) (w 0x1076092812305fe 0xf42263c3af08ad 0x9b22aac3e30472 0xd2e1b8836d0696))) (q (q (w 0x18a2424c5350f82 0x38c0b5484b88be 0x21461f7848a909f 0x214e21c819308b1) (w 0x20dc0bc86f5071d 0x19ca37ac6130b6e 0x10f436b4855839e 0xd8c1eb875890af)) (q (w 0x13d43a486e30802 0x215442b475989e6 0x1d5242bc84b0ce6 0x1f041b64755885a) (w 0xe841fc866a90b3 0x13cc3a4826707fa 0x18f4338870b03aa 0xf941ab885887f3)))))))) (q (q (q (q (q (q (q (w 0x35c21e87a690b3 0x35c19d882290b7 0xb2c34f40d78256 0x1f1c030808f10bb) (w 0x13b427a84b70dc6 0x33c01b81d70cce 0x56406b866d025e 0x174431e81b502aa)) (q (w 0x216a01bc1210c52 0xa743a840d78256 0x9a438d806d04d6 0x193433387c70eb2) (w 0x13b425b85e70cd2 0x13bc2598095015e 0xcac19d81b503ae 0x35c134c66d0782))) (q (q (w 0x212c3398613006e 0x18a442b85d10c7a 0x4ac2cb40378242 0x18442e808c81af) (w 0x13b425b86670f8e 0x6d40eb84f50dc6 0x1f041f282ee84d7 0x1f1c030808d0602)) (q (w 0x75c27684b704d6 0x56421e80d70cda 0x4840da864f02aa 0x18f442b85d1006e) (w 0xde314884b0ce6 0xdc134843d0e4d 0x212c33986130242 0x18a442b85d10c7a)))) (q (q (q (w 0x212c3b08672806f 0x35e3d1870e811b 0x193c21e808d08fa 0x2361f7884b0ce6) (w 0x116411783770771 0xfe43918195105a 0x212c339847f07ae 0x18f431485d1036a)) (q (w 0x10f433942698cda 0x99c373426b9096 0xc7c036848c85df 0x494091849104ce) (w 0x179c334864d05de 0x9a41958613012a 0x1744333826984d6 0x23433686290c7a))) (q (q (w 0x165a046c857006e 0x23604683f9819e 0xfbc23d83e101ad 0xc34214447b8c9e) (w 0x1c8e1e0848b0923 0x1c2c0ea840909e9 0xcac3338723086a 0x18f42e881b50782)) (q (w 0xfe423d866d07e6 0x215c4258673011a 0x208a046c0370c52 0x193c1f783e101ae) (w 0x19b206bc84b0ce6 0x18f433380d704d2 0x216206bc6290ba2 0x212c339847f0c9e))))) (q (q (q (q (w 0x212c339826b0676 0x23401b885701ae 0x12dc0cf80be806f 0x75427686f5011b) (w 0x184c2db8179106e 0x12ec0cd879081af 0x5e406b819d017e 0xdc2db88370c26)) (q (w 0x1f0201bc6290c7a 0x73c1e040d784a6 0x9a6230866e84a7 0xdc134426b8c52) (w 0x21541e043f98c52 0x102613483c18ce6 0x2c4056829f00b1 0x129426980db021e))) (q (q (w 0x1f1c036848d026e 0x10242e880950342 0x13bc25b84e50966 0x179c32681d709da) (w 0x484041863d0c26 0x212c1e040838262 0xfcc08c43c184d6 0x13540d080e30202)) (q (w 0x75427686af09ca 0x18f430986710e16 0x10d42a94409812a 0xf042e882690812) (w 0xfe404181310ce6 0x1da2041c6291096 0x19cc1fc80830362 0xdc33740839096)))) (q (q (q (w 0x184c3148131026a 0x19cc3b48036826b 0x20c31e86f50362 0xc8a01bc84b026a) (w 0xdc134408386ae 0x1b42fc40378c52 0x2c408787c701b6 0x12dc27284b30342)) (q (w 0x1b604a84ed09de 0x10d422c834305f9 0x5dc38582690c9e 0x1744036863d03aa) (w 0x184c2f3864d068e 0x6d42f9406d8656 0x1d92036c63d00da 0x5e41a385d1036a))) (q (q (w 0xdc03685b7106e 0x19cc3098629026a 0x1d8201bc63d1096 0xbec136406d885a) (w 0x120a06dc36d06de 0x10f4134410f886a 0x1ad209ac1cb0906 0xa942f942fb84ce)) (q (w 0x1db41b085370982 0x199c19586130b6e 0xfe60e586728783 0x212c3398135006d) (w 0x49c2cb41358c52 0x6460c881da8813 0x4d420483c10396 0x18a44258673006e)))))) (q (q (q (q (q (w 0xfe21e0c78d06ae 0xc7a1fcc0371096 0xd1c2e8809504ce 0xfe40ed8197106e) (w 0x19b431486670812 0xcac01b83c1104a 0xcec4258673026a 0xde09a884b0ce6)) (q (w 0xdbc1b8834f0f05 0x65e3e88628826b 0x1c0201bc0370bf5 0x120a18fc3ed0f6a) (w 0xfac206434f8876 0x35c3b5437187c2 0x35e19d836f06da 0x1cb21e0c45d0cdd))) (q (q (w 0x3b408e426f84de 0xab60ab82ac87f3 0x103609f843d0921 0x18a43ba882304d2) (w 0x11ee0cb866d006e 0x9a2246c18b006d 0x1cc370449186ee 0x8ac26780e6894b)) (q (w 0x75c0c181b30926 0x1a842af84f703b2 0x19a413384490806 0xdc0b086290bce) (w 0xbfc29f40e78742 0x1184133841d01be 0x19a4326866b01ce 0xdc0b086290bce)))) (q (q (q (w 0x12443f640e78ce2 0x17ec333862901ce 0x18f423283f7006e 0x17fa073c47b032e) (w 0x58624683f70886 0x110c0a783b30e11 0x12340b087810a3e 0x11ec07380370c9e)) (q (w 0x2022073c1970bf6 0x65e1bb8161827e 0xeaa115c0e30715 0x107622684510536) (w 0x9ce1d88273081d 0x63c1d9830508b5 0x12361f985fa88f7 0x5540b740e781ce))) (q (q (w 0x5242a84491829e 0x39e26f80e68293 0x39a1b6c78306d9 0x33c06d40e7891a) (w 0xc6018840a819f 0x1bca06dc17b03a9 0x70c0d5440b88d2 0x2e20e1c09f020e)) (q (w 0x184409448d8f2a 0x133e075811c8927 0x201a269c09f0a85 0x38c2a744d5813e) (w 0x10cc25680988a3f 0x4ec05181ae8867 0x9ec1e94105820a 0x150e22e8692895b))))) (q (q (q (q (w 0xa0c04c84b10a35 0x7a415c40498092 0x474000409983ca 0x154609080e30963) (w 0x157e03887051041 0x42cbc1070585 0xb4c13287be8be7 0xb541b04205840a)) (q (w 0xd8416a85a285a7 0x161c19985a48bf3 0x167a2fcc5f90bff 0x136c0b3459f84ce) (w 0x19a6188874e89b7 0x1d922a1c5430d2d 0xc22335c17900d6 0x116422b82a9045e))) (q (q (w 0x1b1c23685ac8d6b 0x1b1c3bb85b088db 0x1b8622e85c28d8f 0xb1a070c18101c1) (w 0xf8434741818886 0x7141f48480858f 0x1bd60c481708de7 0x1912380c23b07a1)) (q (w 0x1e743f1470984ce 0xea43e747238f9e 0xcbc28143a984ce 0x4ec37a472d8662) (w 0x1dde22f85a48ed3 0xdf61c0837d0895 0xe060f981ed072d 0xf521cbc4710815)))) (q (q (q (w 0xf04339440b83de 0x1a4422f86308783 0xd0402f80b48897 0x2d63bb858e80bf) (w 0x34378845f0dd9 0x18ca003c0070016 0xd0c1d2400d88ba 0xe963e7861a8683)) (q (w 0x1d7a238c1950e2d 0x11a1f1c48907c6 0xb5422840478dfe 0x5040d446ed82f6) (w 0x1bce1f086f28e2f 0x13823afc2090c5d 0x117c31147778ffe 0x1e5623086228f23))) (q (q (w 0x120a1eec14f07b9 0x20fa206c43d081a 0x117c34a479d819a 0x3431b47a388c2) (w 0x1184346400d8f46 0x1a123dac6310f47 0xb9431a46858412 0xccc2ed47d18b5e)) (q (w 0x16bc23085be8667 0x170c16b86728fc7 0xcce19986968fdb 0x1e2a3ffc45f0c69) (w 0x73419b4807818e 0x20262308692866f 0x20962d7845f0b85 0x18d23d9c0730f65))))))) (q (q (q (q (q (q (w 0xb5c33648099012 0xb5c314466d8b7a 0xd6c3fa482d8b5e 0x12561f884948feb) (w 0x133a139c3ed04e5 0xfc43d544cf8912 0x13e02787e88f57 0x91a1fcc3f507f1)) (q (w 0x304424424786fe 0x35e1ab80d686ff 0x20f2085c3e50215 0x118431547e9830e) (w 0x20fe230858e907b 0x11842d748498b42 0x215603487c69097 0x19e242bc1f10849))) (q (q (w 0x2643264859907a 0x21760a2800e90b7 0x18a631482d50c55 0xf3a430c78d0001) (w 0xb54339486387e6 0x1af440248658cfa 0xc82433c28b0ef2 0x118431748698516)) (q (w 0x21b6230863490d7 0x202416a82690c51 0x18a431a426990b2 0x5bc08b81a690df) (w 0x21740d448718276 0x1ee03d84a490bb 0x129605180a10a01 0x22a439c4610c8d)))) (q (q (q (w 0x1a6c295408b8182 0xf261e4848a8d37 0x1f4a245c8470839 0x211e1f987d38212) (w 0x21d60838145035d 0xf7a03ec07d042d 0x7bc007421787e6 0x21d643a810707aa)) (q (w 0x217243bc5190b41 0x54c2a944318862 0x1f5c22f875e8aa7 0x21ce439862290bb) (w 0x17c01e801d105d 0x2c28c802d0072 0x7b4160400b8256 0x93c02a401d83e2))) (q (q (w 0xb9c069402d83fe 0x1a6400e820c8073 0x17e11182c0807b 0x1832069c25707a1) (w 0x5fc2d541ed8d8e 0x88e21c82be841b 0x9ca127c2711001 0xf8438142578256)) (q (w 0x6d42b887c684e7 0xafe046851c836b 0x1dba160c5370a56 0xbb41a442e7818e) (w 0x1476369864487a3 0x15c60ec81210235 0x1b1e2b580231019 0x5a409080e30231))))) (q (q (q (q (w 0x46627b84e303b2 0x1b4e09d864302e1 0x215a381c11b0001 0x1414159476f83e6) (w 0xb7c17185028a0b 0x4841fc800085bf 0x1d640ec42e383ae 0x1f61ad807c8eb3)) (q (w 0x2600180090101 0xa7e14f80430ea1 0x18c0428043017d 0xcf619e836e8087) (w 0x1e221b7c17b0c39 0x12dc35484ed06d2 0x15ea1b4c1850976 0x12ec25b86a909da))) (q (q (w 0x200611c82e88af7 0x802406c78d0c09 0xc8419282850216 0x42e32e870f06b6) (w 0x11fa142c36b0cf1 0x99c1424325888a 0x136409c428584be 0x60434941398756)) (q (w 0x19e4165878505aa 0x13661ad866e88ff 0xadc10487350d0d 0x1762417c52b0dfe) (w 0x20bc42bc6b109aa 0x19e42df878500d2 0x41c42b4879820e 0x116242bc465001a)))) (q (q (q (w 0x1a4c0c7887b8f8a 0x19bc08382cb05aa 0xc0c3e9487d86b6 0x1d142e384ff10ff) (w 0x191a440c4890d9e 0x22040bb818d0376 0x13dc03084d50bb2 0x21f442b8537105e)) (q (w 0xd6c083866f10f2 0x6361ae8465001a 0x13fc3e987350605 0x122435186cf0e8a) (w 0xcbc27e41bb820e 0x20bc10287a50662 0x6ec2df878500d2 0x13ec24b866f0bb2))) (q (q (w 0xd7432d868106b6 0x41c0cc818d0d2a 0x1f820c6c3570cf2 0xf5c221803f07f2) (w 0x208c24284830d1a 0xd1c33c81cf08fe 0x341ab835b0cde 0xcac25741bb831a)) (q (w 0x5542df86930906 0x125e0c4818b02ae 0x1ecc10487c90b7d 0x133c1fc84ff0d0e) (w 0x191c39b83df092e 0xd6c33784890f9a 0x25400683570cf2 0x63431981bb0bb2)))))) (q (w 0x176429d85fc8377 0xf7e090832b068e 0xf5c133803b0801 0xf7c411876b0d1a) (w 0x19e40dd812108fe 0x341ad83570cde 0x1dc18d0c66 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,174),(3,16913031354),(4,117657945956491),(5,596739995343826685928989139083),(6,16913416378),(10,1121530463943147702),(12,139104530219195),(14,122060287959235),(15,76472675504782428916056208),(19,133605092581515),(21,222108194242599),(22,8929291606847666176205),(24,75264524673638461812965552),(27,117660227911766),(28,9335065930524633137346),(29,1089993717652512882),(30,73450766937268655138439372),(31,508966138500882520),(33,10552798666439797186579),(35,1022572930636008767783925465122),(36,4206235996808101986331),(39,103366643605651),(42,8929224051753341321418),(47,8191327264458147504329),(50,1589832798117167152),(54,139104395952245),(61,6752197464743073595478),(62,1035946124077326470),(63,8523395679382683443335),(65,123709823795354),(69,55616380669045303128760456),(70,227053110976534),(73,1842008533760188443),(76,188022327369750),(82,914332989407846546),(90,16912957584),(93,16443203759),(97,12953297049),(103,8302034753245873905809),(105,9298240007915624022157),(107,1139534413803290777),(108,161635054714919),(109,1441218405574606903),(110,34458075451054093767082002),(111,23757471843),(112,122105197422657603369189401),(115,117660630597718),(116,8855450587357031080093),(120,12618099930801560543254),(121,9335137990867450216649),(124,7302553858654636807934968194465862),(125,133056008208589),(127,931039717331005828323848421448),(129,1139543211440177346),(130,102816619552907),(133,76473487332688697566494834),(135,1139547611231649980),(137,121509458231453),(140,1072128011564532461971419095062),(150,1139543210836107409),(154,75263934305757314929655965),(155,222655534088210),(156,37481017459623293352304658),(164,133605830877331),(165,8965991420966902775942),(176,139104530219191),(192,139104932790425),(200,106115489988761),(203,139104530260151),(209,133056746307754),(210,9335169526510806311126),(218,292766415130435606),(225,12550791325),(246,9150449851754151936057),(251,14794739153262386675778),(258,53332153016342),(261,1468229559387750471),(262,4827785482278861670450123669446678),(264,9298240007917235052746),(266,122608969900166),(267,11812593803),(268,126458200121478),(269,1121529914053034185),(273,1121529914053157080),(275,133606300901530),(276,134156727894201),(277,1612380482799722566),(280,6937411063155531654070518642393122),(283,22146547787),(288,1616854395612930118),(291,37480722217142522764345388),(293,16980345037),(295,8302034751047320412305),(296,121510599205058),(297,139104530170013),(299,1085494517279613073),(301,9150666055327894225062),(308,9150675054829426393177),(309,133055269781590),(310,1013426478418247825),(311,1085484072456175761),(313,139104395796656),(316,826974172487537723501651214402),(320,136905506881719),(321,1522279351851835410),(322,73148203431964465039286353),(323,136905507012824),(326,16309305559),(328,1089988771796639890),(335,247616118186611489771324923925),(338,1288061932712206361),(339,1139532765811146906),(342,16980476089),(349,134156727894231),(350,1139534415682797776),(351,15976740386917927280662),(352,1589803107813351446),(353,12550750362),(355,1139547061072363632),(358,1860035030454779974),(359,1094477526137757831),(360,4464634536726975152184),(361,1585333595798208599),(364,139104395927753),(367,123314123386405014953541657),(368,193522167455817),(369,1441278886633021500),(371,869298093920854161),(372,1121515618656944322),(373,977399330331181209),(375,34155733486830477644267549),(380,1139543212379734217),(381,4464621029226963206169),(382,1121515617918664857),(383,15089945614032249954338),(385,16242229475),(387,93696068076206599713513494),(389,7626953570371634206016490371997718),(399,1085497268072161446),(402,139104060408021),(404,1094496768799236243),(409,9298275991627162722397),(410,307039356319737415769300418588),(411,1139516820946133137),(412,121510599155912),(414,1013431975908999325),(416,16980517069),(418,1071983718196101225),(420,1139534415615557826),(421,68010268680575800996765841),(422,14899970243),(423,1139544311153205436),(431,309521583996816496009782427728),(435,12282282134),(436,86749762600709384632279065),(438,75263934305763912670789792),(439,8929043853335708835897),(440,139104395854000),(442,224854557343762),(444,133605092835482),(445,124804368777350),(446,206716307021912),(447,8302034738949739716753),(448,130857454854339),(455,1441187618913443865),(457,1974487),(459,4612231005115496538168),(460,1044962119425318983),(461,1008923974476701785),(462,1094505566838505638),(465,4464634540575601393744),(466,12987588791864161697846),(468,508963939007823920),(469,1675407238955417684),(470,139104932790456),(477,12322934004627232448586),(479,1139547611231781084),(480,138554707198038),(484,15235530955),(485,139104530301116),(488,9335065932723790733506),(489,1099011913835569335),(492,626472924403076050965243756749),(493,106115490054193),(494,16309305533),(497,1085490119501545617),(499,1914091971287982128),(500,134703195054263),(514,13208413754460270772294),(516,963876435009069142),(517,130857051906218),(518,1139544311354327223),(521,9150679567226287751366),(524,116009685147786),(526,113652751979878864227467320),(527,1071986467243679883),(528,16309305554),(529,101167352135815),(536,58639839069354977142194310),(537,2435231445201625243666),(544,8892402627248079315142),(548,124523824041332732282282032),(549,138554572750960),(553,4612122915974116999197),(561,224308694499386),(563,9298253519815964197066),(566,1116992773347090489),(568,136905506881689),(569,1121502421899804825),(570,102816284008602),(573,1121523314298642585),(575,9335142495559810228311),(581,511805285337479961771746383863414536937506),(582,586850076478031976435410927754),(583,4464580488031405129753),(584,12685074598),(585,102816686727191),(586,133606166577322),(588,102266796220470),(589,3449143),(590,4169450593402942357552),(591,3514655),(592,3547451),(593,3350793),(594,1080966725309087856),(595,3350805),(596,3514649),(597,3547417),(598,1099011912292032595),(599,4464548965583463874585),(600,15973351590),(601,3416349),(603,3383583),(607,9150593972441799458873),(608,3547423),(609,3187043),(610,3187015),(611,1121530463808970936),(612,1013431425616593053),(613,1139547611231617208),(614,1892567),(617,12550856861),(619,1819518576525467666),(620,133055873171542),(621,1589801458478759958),(622,9335043409776710533308),(623,1949921),(625,3547447),(626,3383611),(627,3416379),(628,13872496542762075086873),(629,80273610948675),(635,3547457),(636,3318091),(638,14942313105852063088706),(639,1089951383434608754),(640,1080944184179867760),(641,15052993570294320398402),(642,31435871780660690543067206),(643,1441220604597854264),(644,1135039063466459306),(645,16175087821),(647,4464634531228745654297),(648,116561857282242),(650,3481935),(651,3514703),(652,132502896590993),(654,8855301932278463569979),(655,12550791207),(657,9150670557827942711496),(659,1949911),(660,103366643802266),(662,139104194674893),(665,139104932823227),(666,1013431975707648145),(668,596759038729620380977033912376),(672,139104530301141),(673,138555110080632),(674,133606166700245),(679,12550791334),(680,15972311079),(681,16980345011),(682,132507124736170),(684,1013431426757615810),(685,500916249596007452038377671161135122415682),(686,1085498363825406097),(687,391843957598208026),(688,157233853972505),(691,11745411211),(693,1094478076094898330),(695,133603280773290),(696,11806988160104103682104),(699,130857051963501),(700,139104933011682),(701,86749762600709384699387960),(702,103674724075314193145274424),(703,8966158070648139251906),(704,136905506832571),(705,103366643761299),(709,226505905635416),(715,12550791322),(719,131951059804241),(725,4827785482278861670450123736801302),(739,1040432681274695830),(747,1080966175620202523),(751,64684099083895969310842941),(761,1532058),(764,106394770402078996147478615),(766,1089968428347703360),(767,1134992877668802653),(768,133605830893746),(769,1035945574924869696),(771,138553499009120),(772,1094505566905884838),(788,8265105217604838694970),(801,12550873258),(820,122610379088057),(821,3210026235790281293849),(822,8855401009271242760281),(834,1080990361923018823),(844,133605160050886),(845,1589827299216908370),(846,1504264404458881094),(847,193521630584920),(848,3383655),(849,12550873263),(850,9150621011627119288416),(851,102816283074587),(852,3449209),(853,3088705),(854,133606233923782),(855,3383607),(856,1585335794821431325),(857,1071980969685639343),(858,75264635291046463315312792),(859,4464634536726706651192),(860,13872496542763753201752),(861,436897547735482390),(862,1013429227600052418),(863,873796744135131270),(864,1071983716719779975),(865,4464634531777360658457),(866,3481959),(867,1094478076094898315),(868,3514711),(869,1139540461520175292),(870,37480722248663320230166562),(871,828762948495417479),(872,122060555919499),(873,102816619511958),(874,15973843139),(875,139104597016733),(876,139104396050640),(877,1139547611231568050),(878,1139543212849643722),(879,1121530463808848073),(880,138548666589208),(881,3514721),(882,3247018815225808371782),(883,29319845686888028321480733),(884,106663165255814),(885,86322065752122),(886,113643491624268673533354039),(887,864771402066083904),(888,837749804301860922),(889,1139543209896534199),(890,100617260572822),(891,1544765462205054998),(892,3449175),(893,396364601467551766),(894,1292581477405999126),(895,3383639),(896,130857722790027),(897,15973351594),(898,1292563883072307222),(899,819735405792378934),(900,1080969470195408960),(901,9150548936445525671993),(902,1040432131183337622),(903,139103053611202),(904,9150593984536427307062),(905,2892119),(906,14315123807345938333762),(907,133603280773274),(908,103366643826827),(909,3579082729848245289008),(910,8191349782456284315798),(911,129755929600175),(912,1085473625686343855),(913,508966138500882524),(914,3383631),(915,139104597450940),(916,9298280537558256320614),(917,1139547611231748312),(918,123314123386407213708361757),(919,2941271),(920,999920077649698973),(921,9298276032309361516649),(922,127005875364010),(923,8929061886975671803965),(924,133606166700233),(925,130857387450534),(926,1004405532986228875),(927,95667310641286),(928,1071959527463968907),(929,9150670558927857172656),(930,842274297670213779),(931,136905574211810),(932,3481969),(933,139104933011687),(934,103366643761203),(935,12550873242),(936,30226244885683271100547090),(937,3689646076509257220114),(938,1693488165703065656),(939,13872496541113814548536),(940,626454483561325360477209296944),(941,9150548930945954291766),(942,139104396001450),(943,1035930174715650106),(944,139104597450972),(945,436896997980028953),(946,2398346976349900914710),(947,139104597278905),(948,102816619372694),(949,16980476124),(950,1117015867252736089),(951,16376553667),(952,1396163716999209010),(953,1139544860908855483),(954,1974494),(955,1400667318371532822),(956,15101214925),(957,3449191),(958,70428415494743934782554306),(959,999917328870465671),(960,1040432681274720431),(961,1121520016837673154),(963,123709890822338),(964,13872496542762007986201),(965,1085473625686147217),(966,1818799),(967,122059885076619),(968,105565599539264),(969,12953452704),(970,105565599457344),(971,136905573728361),(972,1013431976714641568),(973,1085498367919333575),(974,1085473625417654417),(975,1094496769738989718),(976,139103120760986),(977,133057014005819),(978,1585320401323089945),(979,139104597319868),(980,157786428899416),(981,1094502268303753416),(982,122059885224090),(983,157236001456153),(984,1094498968359362743),(985,101167351931027),(986,133057014612080),(987,134156727935186),(988,1139547611298758872),(989,8892402627796627103889),(990,68010268676079900903882912),(991,3579064714900986707990),(992,1013429226861772953),(993,7626978365444732941555844298317849),(994,16443203754),(995,157234122432534),(996,436896997308579865),(997,139101174431920),(998,139101174423728),(999,193521630584924),(1000,9150422813660022513722),(1002,1616840650576674838),(1003,1135033558256771143),(1004,436897547735875654),(1005,74962293209700666021634215),(1006,136904768463032),(1007,1121530463943065810),(1008,9150675058121249792105),(1009,133053390454808),(1010,396364600662245398),(1011,396364600662482970),(1012,139101174423712),(1013,7453250304037310570635),(1014,9298122867041077305433),(1015,968375087236792473),(1016,12550799535),(1017,941305654340567110),(1018,133605160050823),(1019,133606502359242),(1020,19194404886),(1021,136905506832567),(1022,999920077112828061),(1023,136351925117048),(1024,1121515618656936130),(1025,106114684551321),(1026,69521425955105635693035714),(1027,1085473625686122641),(1028,136355683713144),(1029,999917878962176135),(1030,16242163826),(1031,16309346514),(1032,183624683593798),(1033,102816686727318),(1034,103375628089503363965288518),(1035,11437499272096421175318),(1036,1540287703315832914),(1037,136905506963639),(1038,1040454121281675399),(1039,103916131205270),(1040,157236001693722),(1041,16980517084),(1042,138550948593688),(1043,101167352037523),(1044,1892574),(1045,9335174031210750476482),(1046,7896044216647773003834),(1048,837749804301860979),(1049,133056343523430),(1050,999914579554689163),(1051,117659959230487),(1052,963872585039691799),(1053,133605092442262),(1054,123157785501792),(1055,12483428467),(1056,1504383700329660486),(1057,139104597278907),(1058,1990851),(1059,15168037003),(1060,16241868944),(1061,102264782872600),(1062,1094492920508293259),(1063,1396207697397170198),(1064,16175055023),(1065,136905506881729),(1066,1288077326143430681),(1068,133055940870240),(1069,188030850195478),(1070,1135033562417520711),(1071,100948257759185388632817682),(1072,222),(1073,129757540114602),(1074,9298167937122211668057),(1075,73450730057294605136232642),(1076,1094496770007425226),(1077,126456320385126),(1078,136351925076083),(1079,9150593984536695742522),(1080,6936818046012461818031),(1081,133053793386560),(1082,589327769908555775917138460806),(1083,1090003612720250994),(1085,1121515067021918378),(1087,1090001967143837835)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108206,get4 s2108206 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108206 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ba0c6c6ff0569 0xada0a2c145009a 0x10b425641bb8e26 0xfe604a855e87bf) (w 0x115a24bc4430f71 0xfb41c044ad845e 0x11b40f644cf875e 0x110c0aa87a683db)) (q (w 0x13ee1f586d489ab 0x14ee1f086d50d95 0x157e221864308b1 0x1b2e16d80690569) (w 0x1eba36ac48904b5 0x13dc26081d50d4e 0x32e06581de8d4f 0x77e0ad814f0851))) (q (q (w 0x1e160de887103b5 0x11440ec83fb06c9 0x12dc35484ed0a56 0x5543ee43fb8976) (w 0x6a418d842a8f73 0x10a20d4c14107ba 0x5043e284750636 0x93a3e9c037020e)) (q (w 0x33c1a4824f8602 0x19bc3e9878c8693 0xfcc2b847d38bf6 0x1f762768571820e) (w 0x1c7e1f282390e3d 0x41c38f82fd0abd 0x1c2c2fd864f0abf 0x18f430981790b6e)))) (q (q (q (w 0x1f4c20883c1006e 0x594083874c8e17 0x1c2c3ee41658d5e 0x1d3601b85fb0c7a) (w 0x184c3a681c502c9 0xf0438580370bf6 0x46a0b2c7d30822 0x59408383f30812)) (q (w 0x17ea0b2c0370bf6 0x59407180370a9e 0x5961ab8348806f 0x46a1a4c1070eb9) (w 0x1d5c30c43c1820e 0x15b43e144098c3e 0x105440a45fb89da 0x184e28d82b3052e))) (q (q (w 0x182a385c2d706c9 0x9fc42f474d88c2 0x1bfc02382b303ea 0x8241b2852b0e4a) (w 0x3f4088875284ff 0x3f604381d90086 0xc8a01cc2ed0071 0x1402052c321014a)) (q (w 0x4ec40f41118146 0x3ac32c843085db 0xbb607584a505da 0x5d6176813b02e9) (w 0x153a07ec0fd03a9 0x5b60b7817502da 0x6bc0b680eb0221 0x41c09d8175028a))))) (q (q (q (q (w 0xd1c3d380d48223 0x1e120a2c47d08ee 0x2542ec416d830e 0x6be0ab81dc82eb) (w 0x23a0eec1070a31 0x3a413b42ed8036 0x1f440c286b681d3 0xd3426e42778fc6)) (q (w 0x1114241434d868e 0xd360e78347069a 0xbc060826704ed 0x10c640480b9016e) (w 0x121213bc2771011 0x22a222c347039e 0x22e35d884900c2 0xb2c1348079011d))) (q (q (w 0x99c00d808a80f3 0x244375801b00f2 0x6e0fd835d0862 0x188a03cc0c50f31) (w 0x1e442c801b0186 0x11841f08631068e 0x111423c842d101a 0x6e1a6815d02ae)) (q (w 0x9da03cc2e70001 0x1e4311808b84ce 0x212200fc347003e 0x7c0458623018e) (w 0x203423083e10c62 0x111423c815d085a 0x324424401b8036 0xd3400d88590f32)))) (q (q (q (w 0x73c36b8443068e 0x7e03b807a8037 0x1e2203cc7e10805 0x1941b1407b81e2) (w 0x105c20d850e80cb 0x23e1f986b28117 0xdb2062c2d70b09 0x57626485350192)) (q (w 0x166213bc66d0ced 0x41c43142e78b3e 0x1c64027873e869b 0x6f409d842302e2) (w 0xf3a0b6c18702da 0x5bc3c081170606 0x10f415687cd02a6 0x10920a9c4810912))) (q (q (w 0x72c0a9436d861a 0x1962cf806482a7 0x159c00780770289 0x5cc41387cd024e) (w 0x5bc2a981530fd2 0x118432e4077830e 0x4fc03b81458c4e 0x1de0b6818702de)) (q (w 0xf3e24481f30815 0x12c0af84770919 0x1ecc0b880d5009a 0x21fa025c00f027a) (w 0x4f62448483087a 0x57c059808901a9 0x2260b8813d08ee 0x2242a9832b00c9)))))) (q (q (q (q (q (w 0xf3c02580ed0242 0x1dc0758721022e 0x1fa40c387cd024e 0x1960a981cb07ae) (w 0x18c4044813f0f45 0x45c1e7804b00ca 0x49c03b80eb01da 0x1fa40c387cd0e42)) (q (w 0x12e0b681530396 0x2162032c13f0de9 0x18ac22f867d081a 0x117c33e81cb02da) (w 0x106203bc16d0c56 0x12240ef8319083e 0x2ce07685668113 0x5c409f804b0019))) (q (q (w 0x3560c3807702da 0x45e317845f0d15 0x1dc0b6804b0169 0xf1408d404b824e) (w 0x122400683dd0112 0x1f340ed849102da 0x12e0c380d50096 0x209c36780b3001d)) (q (w 0x12c00040778e76 0x22609381e08097 0xb5c059c06b056d 0xdec0f887b081ab) (w 0x15aa027c04f001e 0x4f60a3817102aa 0x103a0a9c2d50d71 0x4ec0b7415f8256)))) (q (q (q (w 0x3c637f80f082db 0x202027c6c7009d 0x10ca040c28f0516 0x67405485e30c4a) (w 0x12ac0ea8043010a 0xad429284f70982 0x10a2054c0690df6 0xdaa0b7c43b0512)) (q (w 0x20c3c22d0602 0xd6c43441db8f02 0x8b61f8860883e3 0x1eca163c2c70a85) (w 0x1403e43018312 0xf3e1fa86c080fb 0xb2205c3eb0aa9 0x74402402d84aa))) (q (q (w 0x7600e877c881b 0x1ef220fc3f310e9 0x7f4074442386b2 0x2e060800a81d3) (w 0xf20fec35910cd 0x7fc074403d86b6 0x2e04e800a81d3 0x4e2018c3af0061)) (q (w 0x2140b382a1008a 0xb6c035817f09d2 0x15b429284e30956 0xb2c0c6409d8dfe) (w 0x15f415a413989da 0xa8616a82d0831b 0x472054c2db0151 0x12c43043598242))))) (q (q (q (q (w 0x10961ab88608097 0xfb4018404b8096 0x21741c34031899e 0x61431a44318d42) (w 0x5fc17d443b8b5e 0x11de0bd8764888b 0x3a23cc77702d5 0x11f60c483010d9e)) (q (w 0x1d8a242c0710c31 0x21643f1848d84ce 0x124632e878305fa 0x12961f283430ed5) (w 0x32248c00d0922 0x5f401544c9894a 0x138c3b8816b026e 0x1aec29b819f012e))) (q (q (w 0x132417e87e30d3e 0xd5c42c807104ce 0x124410486871052 0x17b432d865d0596) (w 0x8e4085402b8c66 0x20a417482f30606 0x40a085c65d06b6 0x3432e817d8682)) (q (w 0x132601d80008923 0x7fc11c834300aa 0x20a413f8832899f 0x1e0c42c82670992) (w 0x1a34015861d099e 0x17b4085849104d6 0xb2c006865d0cb6 0xd1c368801a8057)))) (q (q (q (w 0x4340d1401b801a 0x1f2a085c23907ca 0x1e02086c1270326 0x5e435a860b0aa6) (w 0x43431180fd02ee 0x1304255858f0886 0x18bc29b800109ee 0x99c3b182090d3e)) (q (w 0xbf431887e31072 0x189c165800d0206 0x118431686250bc6 0x21641ad826b0056) (w 0x34252886106ae 0x8c3c6810a8057 0x341f281a30f42 0x3dc06c40238472))) (q (q (w 0x4dc3b8816b09a2 0x67c04b820909c6 0xd9435d87bf0a6e 0x11842f6865b00e2) (w 0xcac39187b481b3 0x120c39383d710b2 0x55415684d5073e 0x110c01583ad08aa)) (q (w 0x106c15a402b801a 0xac081872a81ef 0x42e1da81fb03f2 0xaa086c4990c41) (w 0x217428241938872 0x12c01b41a3822e 0x1dbc38740e781ce 0x1d2c1dc426b886a))))))) (q (q (q (q (q (q (w 0x53436d441b8f72 0x60618281808923 0x18b2117c22f0995 0x45a24cc68308be) (w 0x12961b98377070e 0x217407382f30d31 0x132601582030d5a 0x1002267c23b1099)) (q (w 0xe342a881d708de 0x1a7411a821106e6 0x13dc39286a10e92 0x1f3c29b852b0a62) (w 0x18dc318862304ce 0x99c225446f8656 0xfe609883f889a3 0x80c42e869901cd))) (q (q (w 0x86e10d802a89ab 0x135423788530055 0x122410d8467022e 0xd5c30381fb061e) (w 0x1e92237c02b10c2 0x20e442e81bb8376 0xb2c1828739104a 0xd6c073832b08de)) (q (w 0x21841ab86070056 0x1c40b9810c860b 0xe3415b80e300c2 0xdcc08b885d032a) (w 0x1bfc35083cd0fee 0xd84100852b04aa 0xcac16582a90612 0xac1ad80e70912)))) (q (q (q (w 0x181c3138305061e 0x43212ac86106ae 0xd6c07380710ff6 0x64c22c43cd8056) (w 0x20b40dd419384aa 0x64c0ca80e7104a 0xd5c303835b0656 0x64e430830d079a)) (q (w 0x1eac1bb83af0421 0xc3c182819310ba 0x21841ad80e70912 0xddc1b641938056) (w 0xac4308193086a 0x21841ad80e70ebe 0x1d8c0c085ae8377 0x18ac085863104ce))) (q (q (w 0x39c0dd833b04d6 0xac0c9886106b6 0x60624884ca8217 0x60417e84910d69) (w 0xcec21a876f06b6 0xac430830d0686 0xd5c0a686b48303 0xac1ad830d0852)) (q (w 0x10c42c5419390c2 0x65422b839f0377 0x39c19582cb0326 0xdcc1ab860706b6) (w 0xac3db811706da 0x64e0c08861061a 0x6541cf87ed0375 0x45c0c9845908aa))))) (q (q (q (q (w 0xcac1b687b706e6 0x117c015835b01ce 0xd5c303830d0216 0xac21c818110c2) (w 0x6063cb81a28217 0xddc42e87d50949 0xac086801500e2 0xdcc1bb81a2802b)) (q (w 0x543fd881b04f6 0xac21c8457073e 0xee4252850a802b 0x65400a4193873e) (w 0x5616582f701ce 0xc220cac4390e8d 0xabc0fd81ff084a 0x128c2a641a3802a))) (q (q (w 0x21c102801701f2 0x39422b81770d3e 0x14ac252838d073e 0x148437f84ab0d8a) (w 0x111c03580d50a4a 0x10e441282cb0932 0xabc2bf885d022e 0x68c3c18607002a)) (q (w 0xac0ca8373000e 0x62c13d8180802b 0xdcc00a810d0ff6 0x15fc21c82cb032a) (w 0x1c157802b0346 0x39c40081f0802b 0x1c085802b002a 0x1341bd842a802b)))) (q (q (q (w 0x8ec16283230d7e 0xd6c0f8828b1016 0x181c10d84d0802f 0x42c12e825f06d6) (w 0x1322072c235002a 0x5c073885d0766 0xac0858007002a 0xac1e4842081f3)) (q (w 0x1be403482b88303 0x5c07380e50a26 0x3e413d810b002a 0xac0c082890402) (w 0x68e4128239000e 0x45c0ddc39f0455 0x63c23d845b02e6 0x1c40864173802a))) (q (q (w 0x1dec15c806102e6 0x68c07285130df2 0x9ec144820101f2 0x5400b80e70302) (w 0x8e4015810b000e 0x54143802a81cb 0x1dec252819482e7 0xed4225869d0a26)) (q (w 0xac07c8173073e 0x3941ab8607046a 0x80421b87de81f3 0x8e4072831901f2) (w 0x3960158007002a 0xebc14481930401 0x148422583270d8a 0x1f2415b82670122)))))) (q (q (q (q (q (w 0xb5c07280690ec6 0x1c00a801701ce 0x2094303802b0216 0xed4246844a81f3) (w 0x5c073860701f2 0xac0858007002a 0x2d207cc173104a 0xdac190828904da)) (q (w 0x1c00a80f906ae 0x396072802b0216 0x3a07cc3770329 0x3e442e417381de) (w 0x5400b80e701ca 0x1e015810b000e 0x1c00a84710055 0x1ee4117841a800f))) (q (q (w 0xefc08783e102aa 0x1e015810b000e 0xad415982090909 0xae34d869e802b) (w 0x1e32068c0d101ad 0x9c40ae40d786ae 0x9d407440e5826a 0x14d421186bd04da)) (q (w 0x42e244870281d3 0x1d9a087c2db0bf5 0xc1c15a413582ae 0xd3a0aec6ff0d5e) (w 0xa942ec418186a6 0x65628f86228327 0x2fc02188170865 0x15d426084ab09c6)))) (q (q (q (w 0x192c21786b1089e 0x18e41b2825f0db2 0x68e03382e50bca 0x138c0b488170329) (w 0x68c384419580ce 0x15d41b28451073e 0x192417281950a6e 0x6562d881ed0c1a)) (q (w 0x20d1c221053d 0xfc41ce4195832a 0x52e0a584748423 0x15ba10dc24f0f0d) (w 0x1ce410041bd837a 0x1ebc2df42218a8a 0xb54159422b8cde 0x93e1cd86c2845f))) (q (q (w 0x96a12ac20301a9 0x17c206425b81de 0x14240de830280bf 0x41c1f987f10252) (w 0x3a606480e884d7 0x1422065c1cd0195 0x1ac2138c10707e6 0x5fc382428785aa)) (q (w 0x19ba14fc0670ac2 0x6bc24142a580e2 0x31e1a381cd018e 0x3ee3e082f101f5) (w 0x6be10482d5056d 0x122a15cc5290c65 0x74e34085ed03a6 0x100c0c182450d99))))) (q (q (q (q (w 0x6cc0e981d907fe 0x15720c1c6810bda 0x75c32341d387de 0xb16008854e848b) (w 0x115a178c17f02d1 0xbde08386430f8a 0x91609081290489 0x13fa059c2db0165)) (q (w 0x187406e80eb0082 0x12840ea81a102f6 0x37c1c4854909ee 0xbfc09181250a7e) (w 0x38c30286810bda 0x48e122860481bb 0x208a092c2730a75 0x91632e82730e1e))) (q (q (w 0x1814122812b0b41 0x1762122c45f0d2a 0xcec1a3867905de 0x1a3422f86950656) (w 0x1d62139c647048a 0x73c00d803b06de 0xb6e00386930c0a 0x129c056804500b1)) (q (w 0x91c39682e5022a 0x12cc37182e10d3e 0x68419784ef09ea 0x1cdc37381d7093a) (w 0x112427282db0bb2 0x91434686810cb6 0x1a4c22f86950c8e 0x2032022c199000e)))) (q (q (q (w 0x116022867906ae 0x16fc33783690455 0xdac0b280230d7a 0x114133867906ae) (w 0x1a3422f86950cba 0x1c3498647048a 0x112011c2730332 0x914097802304be)) (q (w 0xec40640238242 0x7442fe40458c3a 0x1a4a011c6050046 0x63c0b84059800e) (w 0x4560c985be815b 0x19e20c9c199000d 0x1a4c1f9844509be 0x91434686870326))) (q (q (w 0x5942d041d18c0a 0x149c337422b8cba 0xb6e30283f31042 0x60c0d881910c8d) (w 0x1aa43a484ed0342 0x12ec25e84b709ce 0x7442df82db0972 0x64c34987e10046)) (q (w 0x11422f82450d1a 0x37408e40458c0a 0x1f84343802303ae 0x91434681930d26) (w 0x211c1f980450336 0x187402586470606 0x9a434f40dd8c0a 0x8ac3f786790307)))))))) (q (q (q (q (q (q (q (w 0x1a4c0bb81850b7e 0x1e20c8c04b0c8e 0x15a417f8273050a 0x1134165829b0756) (w 0x1d24371819108a2 0x13c427984f50d52 0x12c01d864701ba 0x66434085ed0c3a)) (q (w 0x1a340c986930fc2 0x1a540228131048a 0x7da06ec60508be 0x1e42028263043a) (w 0x15a426182ff01be 0x107414d85630aca 0x1aa43a48451089a 0x13b427884f30d42))) (q (q (w 0x196c2f6817b03aa 0x1a4c3f086870d02 0xe24071811c80f3 0x10742b184c301be) (w 0x18141f986a90ef6 0x176412480b08323 0x98c00d83fd0ab6 0x81c33784fd06b6)) (q (w 0x155c340865b0412 0x87c42040b1896a 0x2c4202824103ee 0x159427c84c301be) (w 0x107414d84d70ac6 0x144c340865b089a 0xe2c0b180be8343 0xe240b187c683a3)))) (q (q (q (w 0x1a4c058853d01be 0x6c2ec845f0336 0x744104866f06b6 0x64c3f080450976) (w 0x66434382450d1a 0xa6414e80ae8163 0xd6c00d85d90162 0x1a840e882090cde)) (q (w 0x12ec25a81a10ada 0x8c22f81990322 0x64c3f086930d0e 0x4cc0cd82450d1a) (w 0x32c08a40af808a 0x1b8c34f867901a2 0x11442ba85730982 0x8c34a865d015e))) (q (q (w 0x1e432386930fc2 0x1a340c980450336 0x1682057c45f048a 0x5fc0f085bf019a) (w 0x1e432380af02ee 0x8c122868d08be 0x1140cd81930d26 0xa9430e404581ba)) (q (w 0x1e6302803b06b6 0x187408e80ed0089 0x8e01186051042 0x12dc29580070305) (w 0x19e424482af0046 0x18cc122868d06ae 0x1814080810709b2 0x1814091811a8047))))) (q (q (q (q (w 0x2ec22c40458362 0x1a7c16582d50d26 0x131c2fc40af8c0a 0x4ac04f83110aa6) (w 0x1fc40d581a70176 0x1814057868d008a 0x101c34640458912 0xb2c1dd845b0216)) (q (w 0xd3434987e7046a 0xc0c0d7820907aa 0x14ac32180450d0e 0x12dc37c851509da) (w 0x187405f84bb097a 0x1224302803b00f2 0x136401183570cf2 0x1a7c16a8058808b))) (q (q (w 0x2be43b860480b3 0x14dc2608079017d 0x2bc02c868c8163 0x1141ad866f0162) (w 0x8e1ab86790046 0x6740cf84770d25 0x1fc430e8633000e 0x200c32386050076)) (q (w 0x168403c80230182 0x2543f88632808b 0x8c30280450bb2 0x153c1c88302808b) (w 0x1a4c006827105ee 0x19e430282d508fe 0x18ca02cc35b0cde 0x99c02c80d90b2e)))) (q (q (q (w 0x19bc2d0812b0d1a 0x181401d835b0c3a 0xd5c33c80230122 0xae2022c04500b3) (w 0x6c40488605033a 0x1fc400640798046 0x18ca02cc0590c0a 0x2be0e281cf02ea)) (q (w 0x19ac2d080c70c8d 0x18cc04a819f0bb2 0xd6c30e866f0a52 0x8c04886050076) (w 0x1e402c80af0b7e 0x18143c680450046 0x9e4262820a8047 0xb74198855b0e2a))) (q (q (w 0x1b8c1b2836305c2 0x13cc27a87250e92 0x153a01dc26709da 0x190c3c0404581de) (w 0x21ca02cc1070276 0x1bbc02881570f6e 0x12c02c87350212 0x21ca028c7810e1a)) (q (w 0x1c3402880130422 0x4fc02c80ed0096 0x12c2fa805910e6 0x14609f87808027) (w 0x15fa03cc433017d 0x8a057c3770a16 0x41c0de40b18af2 0x7cc0f7808e818f)))))) (q (q (q (q (q (w 0x14a418b808e8197 0x14a2068c7730382 0x3a06cc1c10146 0xc0c06c8045808a) (w 0x41c2c180cb01a2 0x31e05d80c70382 0xcec04140d18002 0x3761c0865481b3)) (q (w 0x2f404982050e59 0x1a403285b08127 0x2f61ad863d00c2 0x164438481dd0c45) (w 0x2f43f287bf012a 0x18fc31e85cd0c06 0x2f6009800106b6 0xb2c16a82810c91))) (q (q (w 0xd6c31f863d017a 0x11c42d840df86ae 0xb2c16a82d70c92 0x18f41ab863f0203) (w 0x165c311411586b6 0x802091c091012a 0x9ec12b87b7087e 0x1bec2c886030e12)) (q (w 0x18ec09187e50d76 0x454000835b0c7a 0x18fc06f860d00e2 0xd6c31e85cd06ae) (w 0x1c2409583e281bf 0x409186bb0b22 0x173405e860d00e2 0xd6c31f80df0c7a)))) (q (q (q (w 0xd6c31e863f0202 0x122425840bd86ae 0x406093847281bf 0x15d436583df0f11) (w 0x8c0a386a70a4a 0x48e1458022822b 0x8a099c13f0045 0x50c011413f8282)) (q (w 0x50e21c80228283 0x8a0b1c43d0045 0x10a40114175884e 0x6461bb80228307) (w 0x8a0cdc4350045 0x104414841a18512 0x6ae1478022834f 0x8a0a3c1470045))) (q (q (w 0x104418141bd86f2 0x7462108022839f 0x8a0eec7fb0045 0x150401141e18d5a) (w 0x7de3fb802283df 0x152103c6990045 0xa0401140558822 0x84619480228417)) (q (w 0x8a10ec4130045 0xa34011421f8a8a 0x91623380228457 0x8a124c6010045) (w 0xaec01142638fea 0x9e6167802284e7 0x8a140c8450045 0x1604011428587a6))))) (q (q (q (q (w 0x9e01380228513 0x8a145c82b0045 0x20ec0114227844e 0x6600c8022851b) (w 0x8a0cbc1970045 0x1d2c011416182c2 0xa4624a8022851f 0x8a14cc411058d)) (q (w 0xf7401142298452 0xa763db80228537 0x8a006c4110019 0x52401141fd83fa) (w 0xb6208802c8293 0x8a134c41104d1 0x1c5c01141f183e2 0x88e1118022854b))) (q (q (w 0x8a01ec03d0045 0x8b401141a98352 0x77e0ef8022845b 0x8a15cc36d0045) (w 0x13c011413d827a 0x5be0b78022809f 0x8a040c0810045 0x94c0114017802e)) (q (w 0x6e208801a84a7 0x51215dc4cf0045 0x60401141458822 0x88611080228303) (w 0x8a07dc41101f5 0x1e7c011414b8296 0x1460288022858f 0x8a057c0af0045)))) (q (q (q (w 0x19401142cf8796 0x2f605e802280cb 0x8a16dc80f0045 0x86c067402381f2) (w 0x3e61f58124819f 0x222092c51d0c61 0x11743104089819a 0x184417483430437)) (q (w 0xbbe2b8800085bb 0xea2181c60d03da 0x10241d0817707b6 0xc0c0e088290c32) (w 0xd0c08182f50c36 0xd6c27b86a90e1e 0xcac1b085370a5e 0xf4430a861f0596))) (q (q (w 0x70616e821b0c22 0x70410d80bb0ee5 0x184438f82ea8383 0x185216ec45d0c42) (w 0xe42b8861b0076 0x1844307861702fa 0x1174310861f055e 0x183416e846d0b92)) (q (w 0x1c7c310403b8382 0x184401d82e908ba 0x69401dc74d0002 0xfac1ec417d86ba) (w 0x184430d817d0206 0xb2c1b2825f0656 0x91a0bec2cb0d3e 0x100c20081b9074e))))))) (q (q (q (q (q (q (w 0x1fc400041b983ae 0x186c13381b90242 0x1194307861f034a 0x344306832f06ba) (w 0x11843a4860b0a66 0x5f429b853109ee 0x5f62e4832b0076 0x1120d2c0d10e99)) (q (w 0x14a42c186190146 0x1c6c20181b10742 0xd8429887490c22 0x1fc2022c1070596) (w 0x99c00080450242 0x40c17e861b0c3e 0x694306874d0c22 0xd0c02a404582fa))) (q (q (w 0x14a202ac1ff0472 0x1ebc04881a5838a 0x1d3438f80450b5a 0x14dc260803b006e) (w 0x40be82cb06c2 0x184407d8836808b 0x3ee01d80450c2a 0x63413d87f90105)) (q (w 0x34430681ed06d2 0x187c19d80370e9a 0x1dac01687c10b5a 0xd5c19d82cb0c22) (w 0x3ec01d80450c2a 0xb402a8782805b 0x1844022861506ae 0x6b2016c21b0076)))) (q (q (q (w 0xf1c15381a700ae 0x27c3fe80390e62 0xd4400d876b038e 0xb422e862106ae) (w 0x7b407e401b8c22 0x3241a5402d8c1a 0xa8c12887308073 0x18441ab803904da)) (q (w 0x75435584088077 0x73410f860d03da 0xec08681810362 0x1d6c13a826d0c36) (w 0x3a406480e506fe 0x18441ab80390036 0x6e0648357067a 0xe630681ed0a0d))) (q (q (w 0x9c200dc01b0b19 0x6fc152403b8322 0x1563cd8440808b 0x9ca02bc1cb0e4d) (w 0x101435c8373085a 0x81c01e82030c32 0xf5c0ef8480807b 0xe8435c803f085a)) (q (w 0x186c01e82210c32 0xcfc1a1812301e6 0x14ac35086110e1e 0xcac1b0852f0d52) (w 0xa5c40c403d8c3e 0x17c2023c6ff008e 0x48c041c77f0a9e 0x148c30d40c986b6))))) (q (q (q (q (w 0xba43ec825f04ce 0x7f411c83c30c2a 0xb24101820f0426 0x8ac091835b0c22) (w 0x98c16581f1046a 0x186c081810c81cb 0x7c430882390d3e 0x6c30a82630596)) (q (w 0x12dc2958005014a 0x39403080c9017e 0xd6c09183230122 0x8941558510800b) (w 0x14c16482c70306 0x940028707009a 0xd6c30881f10646 0x20c1bd40058246))) (q (q (w 0x6f408682110146 0x48c1ad870f0672 0x6e30880050456 0xaa4053803d06a9) (w 0xb2c30885590c2a 0x1400d81fb05e6 0xd7c30c402586b6 0x17241a386210442)) (q (w 0x1854133832b004a 0x7ec16586110ab2 0x6c179861f000a 0xd0c086401b8c36) (w 0x24405f80610e3a 0x14dc260812306b6 0x18442ac861506c2 0x96002832b0596)))) (q (q (q (w 0xd1c3dd80390c41 0xbac3e385c90b1a 0xa343d6806105d2 0xd6c3058025044e) (w 0x130427b82510246 0x156430a83610a6e 0x1419582cb0c22 0xb2012c01b07d6)) (q (w 0x1842d6858d0f76 0x89c14682e905d6 0x178430b8317049a 0x130427b82510c1e) (w 0x18541b085370956 0xcac16586110ab2 0xb600d83eb000a 0x1dfc2c6855d0be1))) (q (q (w 0xb4108883506f6 0xd6c00d83eb004a 0x185200dc22b0246 0x188419d86d9074a) (w 0x1f1c25b852b08be 0x1e3c15d860b0b92 0x14195804d0e0e 0x74163806104c6)) (q (w 0x6c115819100be 0xb7a00ec12306b6 0x9741b0826106ea 0x12f425b85150a56) (w 0x17241a3810c804b 0x17c40a5860b0f8e 0x183c2f08617004a 0x18410180050656)))))) (q (q (q (q (q (w 0x16b40208235040e 0x8ec115837b00ea 0xb1c308801d037a 0x9600d826306b6) (w 0xcec2f8814b0219 0x6f411d80250c2a 0x98c0028611003a 0x33c2c640058036)) (q (w 0x1c388401b8c22 0x183c2f0827f003b 0x99c1ae8005006e 0x14ac38882cc804b) (w 0x91414187cf0162 0x8dc11e81f5047e 0xdd411a850d0a36 0xdc30785e10d3a))) (q (q (w 0x6441fb835d000a 0x14ac00e869e805b 0x9430c802d0e4a 0x1d4200ec35d000a) (w 0xbe4310402580de 0x94149832d0402 0xb841b2824304be 0x183c2f0861705a6)) (q (w 0x142c00280370c22 0x15410040258322 0x64428583e103de 0xacc13d81d0805b) (w 0x1c44012852b0dfe 0x64405782230c3e 0xd7400280370c22 0x66c16c86de804b)))) (q (q (q (w 0x17c201cc3e10516 0x97c1b8858d0256 0x43401c871104fe 0x7430d80250c32) (w 0x184430785e106ba 0x76002803700de 0x7430a83570035 0x61a00dc005106e)) (q (w 0x121a00ec3570676 0xa740ba8313029e 0xe8c1eb842d03ee 0x7430a8267007e) (w 0x434147861f043a 0x64415888370c36 0x82430c81e1073e 0x6c1018005006e))) (q (q (w 0x8040d081d0803b 0x78400e850b0762 0x80c10486190322 0x1401b86110036) (w 0x7e41de80dc800b 0x3142cc401b8912 0x964328696803b 0xe5423c813102e9)) (q (w 0x34a01ec0e30406 0x1ac17840218042 0x13603881b4807f 0x90c04281a3010d) (w 0x1561ad878c80a7 0x17e326807110b5 0x1d62c981c9100d 0x1bfc041c35b10b5))))) (q (q (q (q (w 0x216033838f09da 0x6c40db80f90cc5 0x4ac3f88625010a 0x21603a86390b26) (w 0x1932043c12b0b25 0x26c05b40a586b6 0x95c275805b0226 0x164c08480ef0182)) (q (w 0x78c043810b023a 0x16e04285b307da 0x4ac06d80310cbd 0x14942c984f702aa) (w 0xd6c32680710132 0x1d431c805b0362 0x1f1c3f886248063 0x14942c984c10256))) (q (q (w 0x173c05280710132 0x3e2018c5f70062 0x76406d81210362 0xc43ba405b82f6) (w 0x4a40ec86388063 0x97c1cf840f0242 0x14ac2b6836508a2 0xacc29286ff09ee)) (q (w 0x1d60f481e505aa 0x97c1cf815f0b25 0x1454362825d070e 0x794038885b0a42) (w 0x194c32681eb03ce 0x117c33140318062 0xe7c2a786d90c4a 0xe341c380e304be)))) (q (q (q (w 0x148428a86c504ba 0x2160f581e703ca 0x2142018c3eb0061 0x197a018c03106b6) (w 0xc42fb4087800e 0x19440b285b28063 0x79411740998b26 0x1cbc02f409b83d2)) (q (w 0x794003865f080a 0x296018865703d6 0x1de419d86bd002d 0x48c28b869d0ca2) (w 0x198c20280a50a8e 0x1184003845f0cbe 0x78c0f381e50c4a 0xc432b865303d6))) (q (q (w 0x2963c685f6802f 0x1b2402f40a786b6 0x153c2fb40a7814e 0x151c1c680e3002e) (w 0x194c0f281eb014e 0x5e434e8098802f 0x149429081190a2a 0x31c31c805f00e2)) (q (w 0x78c0f381e50c9a 0x5c1fa80310cae 0x198c00b84cd0bee 0x1184312810708ba) (w 0x6401d40998bee 0xd5c15e40198322 0x1a7412e865104be 0x148428a81e703ca))))))))) (q (q (q (q (q (q (q (q (w 0x8ac296805f0442 0x64312845f0cc6 0xc432b81e30322 0x5c04c85f707ea) (w 0x6606b85f6802f 0x16cc32f80610159 0x1be416b82d510b6 0x1a7413385130dca)) (q (w 0x183c0f481e703ca 0x183c0a3864d002e 0xc600c8651002e 0x99c37282d5010d) (w 0x19440f481e703ca 0x195c32680310032 0x183c09181dc8063 0xa4201dc031002e))) (q (q (w 0x52427580270476 0x1014329807f0322 0x144c3bd803b0cbe 0x7ac0f381e50d3a) (w 0x6432880170c1e 0xc4091835b0cae 0x2062018c393004f 0x8c1658653010a)) (q (w 0x5c30781e90416 0x17dc01380310c9a 0xee1f780748047 0x5dc02880850ca5) (w 0x193404d80270076 0x183c00c86510062 0x197a013c5f7002e 0x216a011c0270046)))) (q (q (q (w 0x9e329835b010a 0x1a7428986f90105 0x79c0f280270cae 0x41c36940278ca2) (w 0x5c30784610c4a 0x17dc01380610046 0xd640ec4027814a 0x164013403189ee)) (q (w 0x183c01184610c4a 0x5e00c85f7002e 0x32c20f80a1001d 0x20f200cc0eb108e) (w 0x1ebc13385af02ca 0x11842f180910462 0x13041208145001a 0x151c36485170a92))) (q (q (w 0x38c104838b107e 0x5c003886d0742 0x16bc13d86ca8047 0x34230816501b2) (w 0x9e003886d028a 0x9a40a983750c25 0x20fc0118027107a 0x151c35086c90ada)) (q (w 0x39c1d082090716 0x1c020807d10da 0x3ac00c85e30de2 0x73c423846101c6) (w 0xe8a011c0170706 0x99c1d0802b082a 0x21b441e8269004f 0x15406b80e7000e))))) (q (q (q (q (w 0xdd2011c0230a9e 0x18c2015c01700c6 0x642a7403b8222 0x1184011803a8033) (w 0x1f6c08e402390d6 0x104095883e8083 0x1c006802307c2 0x1061f981cf0032)) (q (w 0xc7c100870f0649 0x3b439d83e10682 0x1841b3405187e6 0x20f443782670d76) (w 0x3b402a882906ae 0x3402884610076 0x40208059000e 0xd8420b84da8083))) (q (q (w 0xb940bf806705a2 0x8b43aa817480ab 0x5a409880e30322 0x17e24d86a902ce) (w 0x12241f0802d0e85 0x1d61ab859880c7 0x211c00781ab03a1 0xe0c0c8825b0036)) (q (w 0xb5413f401b8912 0x5c2d1859d0b12 0xd5c173835b01ce 0x20fc03a80010036) (w 0x20fc01680b480fb 0x19203fc5950912 0x1f942c68061107e 0x1fc2ce82090fce)))) (q (q (q (w 0xb542c3858f012a 0x1d41ad80e70b46 0x3fa03ac00700fa 0x39c2d181af00da) (w 0x1c35d826504ce 0x17fc19784fd0a96 0x1be429583610656 0xb9c13282610d52)) (q (w 0x215435d84bb096e 0x166c2c3809500d2 0x166400e85850b1e 0xd6c073835700ea) (w 0x4dc070401d802e 0xb8c04b80fd0366 0x172403486bb0026 0x39c2ea85cb0b8a))) (q (q (w 0x12ac26084f706b6 0x1b600b83650a6e 0x165a03ec0cd0201 0x20e410807f8122) (w 0x1f22042c1270c89 0x5c1ba40878d0a 0x26600b8334812f 0x10ca04dc0170a05)) (q (w 0x5c07e40a5802e 0x1e600b8078814f 0x11a049c0170125 0x5c0294047802e) (w 0x14e0cc80e6802f 0x18a056c3f504b5 0x18403240398072 0x25423087e500c7)))))) (q (q (q (q (q (w 0x6641ad80e70bba 0x18e2308062815f 0x99c225800b08f9 0x19f433280630f7e) (w 0x41ad80e706ae 0x170c05785a50332 0x12c325818510ca 0xada005c35b06ae)) (q (w 0x1a5c08786ff04b2 0x1c031c25f00d2 0x192c24482670d22 0x39c2e187ed0096) (w 0x6140038696815f 0x13dc26084ab014e 0x1a405783650a6e 0x17bc34185c30fda))) (q (q (w 0x12c325819901ce 0x1d14082800e815f 0x2c6000818f0d9e 0x199405881930c6d) (w 0xe0c39482f68163 0x14dc2608082816f 0x100a05bc0b70d3e 0x4843a48203068a)) (q (w 0x99c06f85310ec6 0x1f22060c4890d3e 0x2dc062c7d700fe 0x2de33985c30fda) (w 0x192c2b8817710f5 0x13b42d2810700fa 0x405b8083096e 0x1f633e86730c42)))) (q (q (q (w 0x102c295869f0d21 0x19cc0418107096e 0xbf41ab867d06b6 0x405b807d0596) (w 0xd6c3328621000e 0x5b203ec3570cfa 0x19cc06280ed0316 0x170c05786370002)) (q (w 0x19f41ad807d0162 0x3b4018407d86ae 0x1d8c38587d70a6e 0xea058c04b0c96) (w 0x614058826700c6 0x19cc24485c3015e 0x18e025864b0d2e 0xe7c39983990c25))) (q (q (w 0x1adc0ec845105fe 0x192c34b85ef0d06 0x67431b40af8096 0x18435f86bb0e7a) (w 0x3b417185c703b6 0x2bc0bb86cf0cca 0x14ac37f852f0d52 0x99c34f853709ee)) (q (w 0x192c00080630ce6 0x19f403e80250096 0x11a057c35b06ae 0x2bc3458153004e) (w 0x1a7c295852f0d52 0x9434b86730bde 0xd5c33e835b00fa 0x10540998182815f))))) (q (q (q (q (w 0x18da058c27b085a 0x5dc00581710276 0x1f433987d70d2e 0x25c04d40b786b6) (w 0x1adc408829504ca 0x1bc05880b70542 0x1bfc0d7881900c2 0x1a5c2f786830e4a)) (q (w 0xd5c33e807d004a 0xd6c33987d70d16 0x1cc3a0800e80df 0x2c05b86cf0c6e) (w 0x103c1cf845102ee 0xd9412f85a50256 0x1224332852b0ada 0x9400080630d2e))) (q (q (w 0x1a441ab867d00fa 0xd6c33987d7015e 0x15742d2400b80de 0x2bc348800b01da) (w 0x15d2005c4890002 0x16ac37683910062 0xf3c2078215073e 0x97c2d2812b04ae)) (q (w 0x19cc03880250912 0x5ec1ab867d06b6 0x1f434b800b0c42 0x14bc0ae805e80c7) (w 0x1be1b286b70a56 0x1a5c33e817b00c6 0x1c41ab807d004a 0xd6c339800b0c42)))) (q (q (q (w 0x1884038806e80c7 0x5543c5406f8ce6 0x1ce2d2879d019a 0xe7c24780e303a5) (w 0x1bc12f85a5081e 0x4a403985c302fe 0x19cc24480630c96 0x1f401286970cfa)) (q (w 0x2c310835706b6 0x170c04485a480c7 0x5dc0bd817f0c96 0x18c348826700de) (w 0x9434b867d0002 0x2c310835b00fa 0x6ec207406386ae 0x1a44000812b03a6))) (q (q (w 0x169412f82670d8a 0x1f5c0d787bf0a42 0x188403880630d16 0x1f434b80250016) (w 0xd6c1ab86730cfa 0x5fc00b400b8912 0x9e40278170804b 0x5ec185404f828e)) (q (w 0x1be16285c680c7 0x1ce08487eb025d 0x12a424f804300f1 0x19e033877109c2) (w 0x922021c0430149 0x4ac04240798322 0x20c4140800e80fb 0x16f434280b2801f))))))) (q (q (q (q (q (q (w 0x2260848700810b 0x11204bc34704a5 0x5340c14045813e 0x4ac000409b82ae) (w 0x97c371870a814b 0x62c1f48458815f 0xd6c01b80e70c9e 0x1fb4221876c8163)) (q (w 0x1c8a05bc5b906b6 0xecc13b81cf0aee 0x1224187870f076a 0xcac22a839f0b6a) (w 0x16e43f680b7092e 0x316165835b0eda 0x31e1ad80070ed9 0x31c3a783150511))) (q (q (w 0xb2c22c8497018a 0x1db42dc87ed016e 0x119437040b786b6 0x1d3c22c40b7816e) (w 0x31614481430636 0x1db416580c7818e 0x2c205bc0b706b6 0xd6c3b680b705ae)) (q (w 0x117400540b18596 0x125c33483ac816f 0x1c22e82cb0cfa 0x31c1ad80b10eda) (w 0xd5c165835b0eda 0x6c429480008163 0x31e1958311095e 0x2fc03fc07f0001)))) (q (q (q (w 0xd6c07380c70af6 0x19a409a40bf830a 0x18407380c99026 0x12c31e8673017e) (w 0x199c22e835b0ce2 0xc442f940cf86b6 0x1a7c14c876a81a7 0x1eba06bc4b70a56)) (q (w 0x34c06b807f80fe 0x1184058867b0c6a 0x262069c45d0016 0xb4435b82430156) (w 0x2a413e8415049e 0x20f431682050082 0x1060c2846108ba 0x1e9415080f10a55))) (q (q (w 0x1aa437c807a8133 0x1ec27882ee80f7 0x10403dc0b1030a 0xd6c058801301a6) (w 0x1fc10486fc8083 0x15f2069c6350d12 0x10ec0d780990656 0x2c441e879510d6)) (q (w 0x1ec069409988c2 0x1c2206bc0b108c2 0x180c00087630692 0x34c04c80d70c7e) (w 0xd6c0588041039e 0x117400584610096 0x18406488388083 0x1174230800b0082))))) (q (q (q (q (w 0x106058835b019e 0x126c37c80f702cd 0x1fc06884bb03da 0x20dc01b86350c3e) (w 0x24c14f409988c2 0x22c02a817f00ce 0x20f43a685e30c5a 0x65431f405588c2)) (q (w 0x26402a80d100f6 0xdc41b845d0016 0x1061ad80b10082 0x13dc26084ab014d) (w 0xd8202ac70b0a6e 0x2bc27a4017802e 0x12241f0805b0a72 0x1ee0c2811480cf))) (q (q (w 0x1a3c01cc12b0071 0x1d8c2d1800104ce 0x19840cb86890412 0x104045c35b0ce2) (w 0x24c22f800a8127 0x134c19940938c6a 0x1fc25b852b06c2 0x24c045835b0ce2)) (q (w 0x2fa03fc0410162 0x14c23284630056 0x12ba015c35b0bce 0x27c2ef824f08d2) (w 0xac00584530ba2 0x10407381470162 0xd6c025863d030a 0x2ac024402b80fe)))) (q (q (q (w 0xa5426087af033a 0x113c12782d10aea 0x2a413d829d085a 0xd6c0098049830a) (w 0xd1c3b040538162 0x9bc35b801d085a 0x13ec0f7853904be 0x152045c48907c2)) (q (w 0xbec133867f0bd2 0x15f2049c069030a 0x21c2eb82b7068e 0x21e03481850d0a) (w 0x22c02980938126 0x10403f802b030a 0x25c05e40538162 0x14e020804b00a6))) (q (q (w 0xe5c257846b0541 0x2c3c88099830a 0x1fc02580b100a6 0x70c00040538056) (w 0x14c03d80a7817a 0xac03f804b0082 0x2541a385d28057 0x199c15b87e50afa)) (q (w 0x65c33a405386b6 0x18ac30380530412 0x104058806900f6 0x19ec0c2835b0cce) (w 0xae025802b0c7e 0x208406a819f0ded 0x17c10684bb0406 0x5fc03584890322)))))) (q (q (q (q (q (w 0x15d415f856c80d3 0x1ee0c885aa80d7 0x12ac295802506c1 0x1f9c3b185250dfe) (w 0x122403d402581aa 0x22c133808680f7 0x11b408680550092 0x20dc01b80410162)) (q (w 0x187c30b85e106b6 0xcdc2c640558056 0x99c35d809500da 0xa04244802d0c36) (w 0x4b430d406d8c16 0x1d8c2c6825f04ce 0x55c114407f8412 0x1fc30c819100da))) (q (q (w 0x43402080550c1a 0xac1ad8037106e 0x25c00540558162 0x18d4026845f0bb6) (w 0xd6c0248092809b 0x2c404c800b00ce 0xdc020846d009a 0x12602a802b06b6)) (q (w 0x38c271808d02d5 0x1a7c06085370a56 0x2c244802d0d1e 0x4b4347404d88be) (w 0x1d8c2d1825f04ce 0x2c02686890412 0x136324863508be 0x1a403d809d04a9)))) (q (q (q (w 0x180c012406982fe 0x18ba036c5e50c82 0x9203fc09d035e 0x1a7a012c6850bd6) (w 0x10b402b80250582 0x1fc03584e906fa 0x5fc1ad806900da 0x12ac021402588ca)) (q (w 0x3543f382870a4a 0x17c10184bb0a5e 0x10e22f817f00f6 0x1bfc255852b002d) (w 0x3543f387630a4a 0x117c2f1804310ba 0x5fc012800b0932 0xdc0588049009a))) (q (q (w 0x104140835b106e 0x200bc0550056 0xda43d78091034a 0x2c406380990016) (w 0x9630f835b006e 0x1fc2021c1910351 0x1634000826700fa 0x10c30c82090ec6)) (q (w 0xdc00b8041004a 0x2012c35b0056 0x2141fd80498106 0x264005809d00ce) (w 0x2c4236804301a6 0xd6c41b80370082 0x9400b81990056 0x5c0208042809b))))) (q (q (q (q (w 0x27430180d48087 0x1560cc846501a2 0x154053826b0001 0x10c069835b006e) (w 0xdc02080b1009a 0x664015835b106e 0xf200bc025002e 0x1ec14e822d04f6)) (q (w 0x14c02b863e804b 0x19d435282090cee 0x1144216839f004a 0x18ac303806b09d2) (w 0x19d2012c67b02fe 0x114401f80b3070a 0x1aa424d86f900be 0x124012403d82fe))) (q (q (w 0x185433d803d0976 0x1040588837002e 0xd5c1ad802b006e 0x1e0403786be802f) (w 0xd6c40980090002 0x16f2004c84b0b6a 0x2c42dd80270de6 0xd6c2db85c10b6a)) (q (w 0x2012c0171096 0x94004802b8d46 0x5c1ab85b91096 0x1be403182b48013) (w 0x12ec012c6a90936 0x1b8201ec84b0092 0x2c401e85ad0012 0x5c2e0835b0b6e)))) (q (q (q (w 0x16f405283708013 0x1efc2c2825f04ce 0x65c2dd403d8412 0xd6c2db80b1007a) (w 0xfe00b83570b72 0x5c4040815b0509 0x1060a38279009e 0x16ec1b08713035d)) (q (w 0x1040bb8079072e 0xfc0058825028e 0xd6c2db85c10162 0x2400b83570b72) (w 0x14bc34f85bc807f 0xf42dd805f005a 0x1ea402440438b6a 0x10c0058825072e))) (q (q (w 0x2401f85ad03da 0x16dc2e080b10912 0x16c41ab85b906b6 0x124c41b4009802e) (w 0x24425802b06b6 0x4cc0b8402b802e 0x2441b806102ee 0x10201fc02b06b6)) (q (w 0x2c41f0808b055a 0x16c41ab85b90b82 0xd6c0048837002e 0x1ada021c03f0056) (w 0x1a7c133852b008e 0x65c2dd80430b7a 0x16a4058802b007e 0xd5c2dc85b70b82)))))))) (q (q (q (q (q (q (w 0xd6c0048837002e 0xfe00b86e08057 0xfc0bb80411049 0x10600b835b106e) (w 0x169c412809f0279 0x2c01f804108a6 0x2403088370056 0xd6c05883570b72)) (q (w 0x1b52004c0170b62 0x14ac271808d109e 0xb42de869f0a6e 0xf42dd884b0322) (w 0x16d40588489106e 0x16e402585ad0b6e 0x2406885af06ae 0x1b84015c01706b6))) (q (q (w 0x1142d3402d802e 0x12425b852b050e 0x12c2d685c1104a 0xd5c2dc802d0b86) (w 0xac004835b0b6e 0x5e0038009802e 0x110c188874f0d69 0xd5c004835b0a66)) (q (w 0x12b200bc0b7002e 0xa8c18d83090e9e 0xd6c0a180c50512 0x1c00b83570012) (w 0x38c0b440098012 0x34400540178062 0x5dc03b402b88ba 0x3b400484890062)))) (q (q (q (w 0xc602c8000805b 0x153c05080a302e5 0x15c201ec0cb0b2e 0x20c25b84ed097e) (w 0xd6c01e8268807f 0xc407340418002 0x14da021c35b006e 0xec41e869f005a)) (q (w 0x400980510062 0x4e22e800b08c2 0x14bc02d869f0c61 0x21b43ca802509e2) (w 0x2c01e84610e9a 0xc44421402d88ba 0x1d3408380bb0586 0x1174005802d00e2))) (q (q (w 0x1c401284f0805b 0x12fc30a862b0ae2 0x4c016867b0c7e 0x10c23080410002) (w 0x32c2af800a8027 0x4009800708ba 0x7c3b440138012 0xdc004835b01ce)) (q (w 0x11f4004401f86b6 0x23c18e8596804b 0x40e7858f005b 0x1fca018c01308c2) (w 0x3436e8371046a 0x18bc31a86290412 0xd6c423801f0912 0xf02006c001039e))))) (q (q (q (q (w 0x18aa00fc12b0912 0x4ac00f8461001a 0x3601880010026 0x73c00080190045) (w 0x18a401386308033 0x4016862f0c6a 0x3400c8037039e 0x185200fc35b0026)) (q (w 0x7c31f862b007e 0x41ad8019006e 0x36230800d0026 0x3400381cf0059) (w 0x361ab80130002 0x1d409380cd0f25 0x6600680090027 0x6200fc0c30011))) (q (q (w 0x24000800d0186 0x5a006c00d0056 0x120a00bc48909c6 0x3414d81630572) (w 0x2b4095881c8033 0xb6c42381ab001e 0x3e000800d0322 0x8e003800900ea)) (q (w 0x6c05c850b005d 0xa6c423831b061a 0x340c882db001e 0x8c004805d0002) (w 0x4ac3a1400f800e 0x75a00dc48907c2 0xcc0d882330272 0xa42418201006a)))) (q (q (q (w 0xc6c18683e50242 0x22410b810904f6 0x7cc0c182190476 0x1b3c1bd806102de) (w 0x194099816102c6 0xd6c24481890602 0xedc0048001001a 0x3403a80bd0036)) (q (w 0xd6c07380090002 0x6e0068097001e 0x8e09582170049 0x24442e886f0fc9) (w 0x84084802908be 0x19423e80610476 0x2c1ad80e70912 0x400682810046))) (q (q (w 0x3c00480750012 0x6c05a40218036 0x8ec03982168037 0x62423e86cf0dd2) (w 0x6c01180090002 0x3414080010042 0x3404b801c8037 0x160388004803b)) (q (w 0x86000800d0071 0xdec0d581410305 0x340b180190ace 0x492011c0f50002) (w 0xd8438d853107ce 0x48400882ed0596 0xf5c1e2811b023e 0x26c0c182cf02a2)))))) (q (q (q (w 0xcac186870f03be 0x8c00c81630912 0x8405e80090002 0x3400d8281003a) (w 0x1bfc00a4011801e 0xbb40eb82cb09da 0x80413d84190242 0x6c40ac811b023e)) (q (w 0x120c1e2816f0306 0x1dac12581350aa6 0x58c00480010912 0xe0018019001a) (w 0x174c30a84bf07f1 0xc3400881830c56 0xd6c07380bd0006 0x34140802302c6))) (q (w 0x3404b800f0036 0x14940d781168007 0x43ff817b002e 0x1e44005835b01ce) (w 0x39c0068005021a 0x2c00d800f06b6 0x1c00186070006 0x7))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,174),(1,123160269160634),(4,1826968),(6,1826931),(9,8228117153868869238937),(15,14966857885),(93,16443203759),(159,12550824050),(193,134154512908402),(353,12550750362),(966,1818799)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2108206 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (w 0x2ec161831b0305 0x4083800d027e 0x2001c003000b 0x1e00180090026) (w 0x14003801f0005 0x878d06ae 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h15 h16 h39 h55 h59 h61 h79 h90 h95 h109 h117 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u8 := (R u39 (R u15 (R u7 Z309 7) 15) 39)
  have u5 := (R u39 (R u15 (R u7 Z315 7) 15) 39)
  have u3 := (R u39 (R u15 (R u7 Z318 7) 15) 39)
  have u23 := (R u39 (R u15 (R u7 Z320 7) 15) 39)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2108206 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z2883 u55 55) u64 64),(R Z4028 u23 23)⟩,⟨(R Z560 u79 79),Z2080,(R (R Z3225 u125 125) u128 128),Z4147⟩,⟨Z1023,Z2267,Z3639,Z1023⟩,⟨Z1411,(R u34 (R u18 Z2561 18) 34),Z3875,Z1411⟩⟩,⟨⟨(R u65 Z226 65),(R u34 Z1812 34),Z2947,Z4049⟩,⟨(R u109 Z663 109),(R u34 Z2137 34),Z3339,(R u109 Z663 109)⟩,⟨Z1182,(R (R u109 Z2323 109) u125 125),Z3721,Z1182⟩,⟨(R Z1468 u31 31),Z2652,(R Z3915 u8 8),(R Z1468 u31 31)⟩⟩,⟨⟨Z406,(R u34 Z1911 34),Z3003,Z4071⟩,⟨Z814,(R Z2217 u123 123),Z3467,Z814⟩,⟨(R u90 Z1268 90),(R u109 Z2362 109),Z3784,(R u90 Z1268 90)⟩,⟨Z1530,(R u117 Z2729 117),Z3938,Z1530⟩⟩,⟨⟨Z512,(R u39 Z2013 39),(R u63 (R u61 Z3137 61) 63),Z4100⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2240,Z3578,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨Z1341,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3833,Z1341⟩,⟨(R (R Z1657 u95 95) u128 128),(R u117 Z2781 117),Z3983,(R (R Z1657 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u39 Z1763 39),(R Z2906 u128 128),(R Z4033 u23 23)⟩,⟨Z592,(R u109 Z2096 109),(R u127 Z3260 127),Z4156⟩,⟨(R u117 Z1065 117),Z2271,Z3665,(R u117 Z1065 117)⟩,⟨(R u90 Z1423 90),(R (R Z2616 u55 55) u59 59),(R Z3898 u8 8),(R u90 Z1423 90)⟩⟩,⟨⟨(R Z244 u71 71),(R u98 Z1829 98),(R (R Z2961 u123 123) u125 125),Z4054⟩,⟨Z677,(R u98 Z2154 98),Z3437,Z677⟩,⟨Z1217,(R (R u109 Z2328 109) u125 125),Z3756,Z1217⟩,⟨(R (R Z1496 u95 95) u125 125),Z2665,Z3920,(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z424 1),(R u34 Z1924 34),Z3091,Z4077⟩,⟨Z818,(R Z2222 u123 123),Z3495,Z818⟩,⟨Z1277,Z2367,Z3792,Z1277⟩,⟨(R u90 Z1538 90),(R u117 Z2738 117),Z3944,(R u90 Z1538 90)⟩⟩,⟨⟨(R u15 Z519 15),Z2025,(R u61 Z3183 61),Z4116⟩,⟨(R (R Z940 u3 3) u23 23),Z2252,Z3596,(R (R Z940 u3 3) u23 23)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2476,Z3849,(R (R Z1366 u31 31) u59 59)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R (R Z2805 u86 86) u114 114),Z4005,(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1782,Z2912,Z4037⟩,⟨Z618,Z2114,Z3321,Z4164⟩,⟨(R u18 Z1087 18),(R u109 Z2306 109),Z3680,(R u18 Z1087 18)⟩,⟨(R u90 Z1432 90),Z2624,(R Z3903 u8 8),(R u90 Z1432 90)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u98 Z1841 98),Z2977,Z4061⟩,⟨(R Z695 u16 16),Z2179,Z3449,(R Z695 u16 16)⟩,⟨Z1235,Z2344,Z3761,Z1235⟩,⟨Z1500,Z2679,Z3925,Z1500⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1942 98),(R (R Z3096 u59 59) u64 64),Z4085⟩,⟨Z822,Z2227,Z3505,Z822⟩,⟨(R u90 (R u82 Z1322 82) 90),Z2371,Z3817,(R u90 (R u82 Z1322 82) 90)⟩,⟨Z1606,(R (R u117 Z2750 117) u125 125),Z3950,Z1606⟩⟩,⟨⟨(R u15 Z531 15),Z2055,(R u61 Z3187 61),Z4122⟩,⟨Z963,Z2256,Z3616,Z963⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2486 u128 128),Z3861,(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R u127 (R u117 Z2843 117) 127),(R Z4017 u23 23),(R u98 (R u65 Z1694 65) 98)⟩⟩⟩,⟨⟨⟨Z174,(R Z1798 u103 103),Z2922,Z4044⟩,⟨(R (R Z643 u5 5) u45 45),(R u34 Z2128 34),Z3328,(R (R Z643 u5 5) u45 45)⟩,⟨(R Z1178 u71 71),(R u109 Z2313 109),Z3703,(R Z1178 u71 71)⟩,⟨Z1447,(R Z2642 u123 123),(R Z3909 u8 8),Z1447⟩⟩,⟨⟨(R Z400 u71 71),(R u117 (R u109 Z1886 109) 117),(R u90 Z2995 90),Z4065⟩,⟨Z722,(R (R Z2196 u47 47) u59 59),Z3462,Z722⟩,⟨(R Z1260 u26 26),(R u109 Z2357 109),Z3765,(R Z1260 u26 26)⟩,⟨Z1514,(R (R Z2696 u84 84) u114 114),Z3931,Z1514⟩⟩,⟨⟨(R (R Z483 u2 2) u26 26),(R u39 (R u7 Z1965 7) 39),(R (R Z3120 u123 123) u128 128),Z4096⟩,⟨(R u18 (R u1 Z833 1) 18),Z2231,Z3561,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R u127 Z2414 127),Z3829,(R u90 (R u82 Z1331 82) 90)⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),Z2767,Z3958,(R (R (R Z1631 u16 16) u31 31) u64 64)⟩⟩,⟨⟨Z547,(R Z2060 u103 103),Z3221,Z4138⟩,⟨(R u18 Z974 18),Z2261,Z3620,(R u18 Z974 18)⟩,⟨Z1400,(R (R Z2538 u81 81) u114 114),Z3868,Z1400⟩,⟨(R u98 Z1730 98),Z2871,(R Z4021 u23 23),(R u98 Z1730 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1746,(R (R Z2884 u55 55) u64 64),(R Z4030 u23 23)⟩,⟨Z565,(R Z2089 u45 45),(R (R Z3226 u125 125) u128 128),Z4151⟩,⟨(R (R (R Z1046 u5 5) u23 23) u53 53),Z2268,Z3641,(R (R (R Z1046 u5 5) u23 23) u53 53)⟩,⟨Z1412,Z2594,Z3881,Z1412⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1826 98),Z2948,Z4050⟩,⟨(R u109 Z664 109),(R u98 Z2145 98),Z3359,(R u109 Z664 109)⟩,⟨Z1197,(R (R u109 Z2325 109) u125 125),Z3722,Z1197⟩,⟨Z1481,Z2653,(R Z3916 u8 8),Z1481⟩⟩,⟨⟨(R u1 Z411 1),(R u34 Z1916 34),(R u90 Z3004 90),Z4073⟩,⟨Z815,Z2218,Z3488,Z815⟩,⟨(R u90 Z1271 90),(R u109 Z2363 109),Z3787,(R u90 Z1271 90)⟩,⟨(R u90 Z1532 90),(R u117 Z2732 117),Z3939,(R u90 Z1532 90)⟩⟩,⟨⟨(R u15 Z513 15),(R u39 Z2014 39),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4101⟩,⟨Z917,Z2241,Z3579,Z917⟩,⟨Z1355,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3842,Z1355⟩,⟨Z1659,(R u117 Z2782 117),Z3985,Z1659⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1770 u3 3),(R Z2907 u128 128),Z4034⟩,⟨Z612,(R u109 Z2102 109),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4157⟩,⟨(R u117 Z1069 117),Z2273,Z3668,(R u117 Z1069 117)⟩,⟨(R u90 Z1424 90),(R (R Z2619 u55 55) u59 59),(R (R Z3900 u8 8) u23 23),(R u90 Z1424 90)⟩⟩,⟨⟨Z267,(R u98 Z1836 98),(R (R Z2964 u123 123) u125 125),Z4056⟩,⟨Z681,(R u98 Z2157 98),Z3439,Z681⟩,⟨Z1218,Z2329,Z3758,Z1218⟩,⟨(R (R Z1497 u95 95) u125 125),Z2670,(R Z3922 u23 23),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z434 65),Z1929,(R (R Z3092 u59 59) u64 64),Z4078⟩,⟨Z819,Z2223,Z3496,Z819⟩,⟨Z1280,Z2368,Z3799,Z1280⟩,⟨(R u90 Z1539 90),(R u117 Z2745 117),Z3945,(R u90 Z1539 90)⟩⟩,⟨⟨Z522,Z2028,(R u61 Z3184 61),Z4118⟩,⟨Z960,Z2253,Z3613,Z960⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z2482 u128 128),Z3854,(R (R Z1367 u31 31) u59 59)⟩,⟨(R u34 (R u1 Z1669 1) 34),(R u127 (R u117 Z2834 117) 127),Z4009,(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1792,(R u61 Z2917 61),Z4039⟩,⟨(R u15 Z619 15),Z2117,Z3323,Z4165⟩,⟨(R u18 Z1089 18),(R u109 Z2307 109),Z3683,(R u18 Z1089 18)⟩,⟨(R u90 Z1433 90),Z2633,(R Z3904 u8 8),(R u90 Z1433 90)⟩⟩,⟨⟨Z391,Z1850,(R Z2990 u26 26),Z4062⟩,⟨Z710,(R (R Z2191 u47 47) u59 59),Z3452,Z710⟩,⟨Z1247,Z2345,Z3762,Z1247⟩,⟨Z1502,Z2681,Z3926,Z1502⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1943 98),Z3111,Z4091⟩,⟨Z823,Z2228,Z3524,Z823⟩,⟨(R u90 (R u82 Z1323 82) 90),Z2374,Z3823,(R u90 (R u82 Z1323 82) 90)⟩,⟨Z1617,(R (R u117 Z2751 117) u125 125),Z3952,Z1617⟩⟩,⟨⟨Z541,Z2056,Z3194,Z4123⟩,⟨(R (R Z966 u81 81) u84 84),Z2257,Z3617,(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2488,Z3863,(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R u127 (R u117 Z2847 117) 127),(R Z4018 u23 23),(R u98 (R u65 Z1695 65) 98)⟩⟩⟩,⟨⟨⟨Z176,Z1799,(R u61 Z2931 61),Z4046⟩,⟨(R u109 Z651 109),(R u34 Z2131 34),Z3333,(R u109 Z651 109)⟩,⟨(R (R Z1179 u71 71) u95 95),(R u109 Z2315 109),Z3706,(R (R Z1179 u71 71) u95 95)⟩,⟨(R u61 Z1454 61),(R Z2645 u123 123),(R Z3910 u8 8),(R u61 Z1454 61)⟩⟩,⟨⟨(R Z402 u71 71),(R u117 (R u109 Z1898 109) 117),Z2997,Z4066⟩,⟨Z723,Z2197,Z3463,Z723⟩,⟨(R u90 Z1262 90),(R u109 Z2358 109),Z3769,(R u90 Z1262 90)⟩,⟨Z1516,(R (R Z2697 u84 84) u114 114),Z3934,Z1516⟩⟩,⟨⟨Z486,(R u39 (R u7 Z1971 7) 39),(R (R Z3122 u123 123) u128 128),Z4097⟩,⟨(R u18 (R u1 Z836 1) 18),Z2233,Z3572,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R u127 (R u109 Z2420 109) 127),Z3830,(R u90 (R u82 Z1332 82) 90)⟩,⟨(R (R Z1654 u95 95) u128 128),Z2768,Z3959,(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨Z548,Z2064,Z3222,Z4139⟩,⟨(R u18 Z981 18),Z2262,Z3632,(R u18 Z981 18)⟩,⟨Z1401,(R u34 (R u18 Z2551 18) 34),Z3871,Z1401⟩,⟨(R u98 Z1735 98),Z2878,(R Z4023 u23 23),(R u98 Z1735 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u39 Z1751 39),Z2897,(R Z4031 u23 23)⟩,⟨(R Z588 u16 16),(R u109 Z2091 109),(R (R Z3227 u125 125) u128 128),Z4154⟩,⟨Z1063,Z2269,Z3642,Z1063⟩,⟨Z1413,Z2604,(R Z3895 u8 8),Z1413⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1827 98),(R (R Z2959 u123 123) u125 125),Z4051⟩,⟨(R Z665 u79 79),(R u98 Z2148 98),Z3412,(R Z665 u79 79)⟩,⟨Z1200,(R (R u109 Z2326 109) u125 125),Z3724,Z1200⟩,⟨Z1490,Z2654,(R Z3917 u8 8),Z1490⟩⟩,⟨⟨(R u1 Z414 1),(R u34 Z1917 34),(R u90 Z3010 90),Z4075⟩,⟨Z816,(R Z2219 u123 123),Z3489,Z816⟩,⟨Z1273,(R u109 Z2364 109),Z3789,Z1273⟩,⟨(R u90 Z1533 90),(R u117 Z2733 117),Z3941,(R u90 Z1533 90)⟩⟩,⟨⟨Z516,(R u39 Z2016 39),Z3177,Z4102⟩,⟨Z926,Z2242,Z3589,Z926⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3847,(R (R Z1363 u31 31) u59 59)⟩,⟨(R u34 (R u1 Z1663 1) 34),(R u117 Z2787 117),Z3987,(R u34 (R u1 Z1663 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1780,(R Z2909 u128 128),Z4035⟩,⟨Z614,(R u109 Z2103 109),Z3317,Z4162⟩,⟨(R (R Z1070 u81 81) u86 86),(R u109 Z2303 109),Z3670,(R (R Z1070 u81 81) u86 86)⟩,⟨Z1426,(R (R Z2620 u55 55) u59 59),(R Z3901 u8 8),Z1426⟩⟩,⟨⟨Z275,(R u98 Z1837 98),Z2965,Z4057⟩,⟨(R Z692 u16 16),(R u98 Z2160 98),Z3445,(R Z692 u16 16)⟩,⟨Z1228,Z2341,Z3759,Z1228⟩,⟨(R Z1498 u125 125),Z2673,Z3923,(R Z1498 u125 125)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1936 98),(R (R Z3093 u59 59) u64 64),Z4081⟩,⟨Z820,Z2224,Z3498,Z820⟩,⟨(R u90 (R u82 Z1316 82) 90),Z2369,Z3800,(R u90 (R u82 Z1316 82) 90)⟩,⟨Z1542,(R (R u117 Z2747 117) u125 125),Z3946,Z1542⟩⟩,⟨⟨(R u15 Z524 15),Z2052,(R u61 Z3185 61),Z4120⟩,⟨Z961,Z2254,Z3614,Z961⟩,⟨Z1375,(R Z2484 u128 128),Z3858,Z1375⟩,⟨(R u98 (R u65 Z1689 65) 98),(R u127 Z2837 127),Z4011,(R u98 (R u65 Z1689 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1794 u103 103),(R u61 Z2918 61),Z4041⟩,⟨(R u15 Z621 15),(R u34 Z2122 34),Z3325,Z4166⟩,⟨(R u18 Z1095 18),(R u109 Z2309 109),Z3684,(R u18 Z1095 18)⟩,⟨(R u90 Z1436 90),Z2636,(R Z3905 u8 8),(R u90 Z1436 90)⟩⟩,⟨⟨Z395,Z1852,Z2992,Z4063⟩,⟨Z719,(R (R Z2193 u47 47) u59 59),Z3454,Z719⟩,⟨Z1248,(R Z2354 u45 45),Z3763,Z1248⟩,⟨Z1503,Z2690,Z3927,Z1503⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1948 98),(R (R Z3118 u123 123) u128 128),Z4092⟩,⟨(R Z825 u79 79),Z2229,Z3553,(R Z825 u79 79)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z2381,Z3826,(R u90 (R u82 Z1325 82) 90)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R u117 Z2752 117) u125 125),Z3953,(R (R (R Z1629 u16 16) u31 31) u64 64)⟩⟩,⟨⟨Z542,Z2057,(R Z3203 u64 64),Z4135⟩,⟨(R (R Z967 u81 81) u84 84),Z2258,Z3618,(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2513 u53 53),Z3864,(R (R Z1393 u95 95) u123 123)⟩,⟨(R u34 Z1723 34),(R u127 Z2850 127),(R Z4019 u23 23),(R u34 Z1723 34)⟩⟩⟩,⟨⟨⟨Z185,(R u34 Z1800 34),(R Z2936 u59 59),Z4047⟩,⟨(R u109 Z653 109),(R u34 Z2132 34),Z3335,(R u109 Z653 109)⟩,⟨(R (R Z1180 u71 71) u95 95),(R u109 Z2317 109),Z3716,(R (R Z1180 u71 71) u95 95)⟩,⟨(R u61 Z1457 61),(R Z2646 u123 123),(R Z3912 u8 8),(R u61 Z1457 61)⟩⟩,⟨⟨(R Z403 u71 71),Z1905,(R u90 Z2998 90),Z4068⟩,⟨(R u15 (R u7 Z735 7) 15),Z2198,Z3464,(R u15 (R u7 Z735 7) 15)⟩,⟨(R u90 Z1264 90),(R u109 Z2359 109),Z3773,(R u90 Z1264 90)⟩,⟨(R u90 Z1527 90),(R (R Z2699 u84 84) u114 114),Z3936,(R u90 Z1527 90)⟩⟩,⟨⟨(R u90 Z497 90),(R (R (R u39 Z1979 39) u47 47) u55 55),(R u63 (R u61 Z3125 61) 63),Z4098⟩,⟨(R u18 (R u1 Z838 1) 18),Z2235,Z3575,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z2435,Z3831,(R u90 (R u82 Z1334 82) 90)⟩,⟨(R (R Z1655 u95 95) u128 128),Z2769,Z3960,(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨Z554,Z2067,Z3223,Z4140⟩,⟨(R u18 Z982 18),Z2265,Z3635,(R u18 Z982 18)⟩,⟨Z1402,(R u34 (R u18 Z2557 18) 34),Z3872,Z1402⟩,⟨(R u98 Z1736 98),(R (R Z2880 u55 55) u64 64),(R Z4025 u23 23),(R u98 Z1736 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u39 Z1752 39),Z2898,(R Z4032 u23 23)⟩,⟨(R Z590 u16 16),Z2093,(R Z3229 u128 128),Z4155⟩,⟨(R u117 Z1064 117),Z2270,Z3661,(R u117 Z1064 117)⟩,⟨(R u90 Z1421 90),(R (R Z2615 u55 55) u59 59),(R Z3896 u8 8),(R u90 Z1421 90)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1828 98),(R (R Z2960 u123 123) u125 125),Z4052⟩,⟨Z671,(R u98 Z2151 98),Z3420,Z671⟩,⟨Z1216,(R (R u109 Z2327 109) u125 125),Z3745,Z1216⟩,⟨(R (R Z1495 u95 95) u125 125),Z2664,Z3918,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z1922 34),Z3071,Z4076⟩,⟨Z817,(R Z2221 u123 123),Z3491,Z817⟩,⟨Z1274,(R u109 Z2365 109),Z3791,Z1274⟩,⟨Z1536,(R u117 Z2736 117),(R Z3943 u23 23),Z1536⟩⟩,⟨⟨(R u15 Z518 15),(R u39 Z2019 39),(R u61 Z3182 61),Z4115⟩,⟨(R (R Z938 u3 3) u23 23),Z2250,Z3591,(R (R Z938 u3 3) u23 23)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2461 u16 16) u64 64),Z3848,(R (R Z1364 u31 31) u59 59)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z2793,Z3995,(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1781,(R Z2910 u128 128),Z4036⟩,⟨Z615,(R u109 Z2109 109),Z3318,Z4163⟩,⟨(R u18 Z1082 18),(R u109 Z2304 109),Z3672,(R u18 Z1082 18)⟩,⟨Z1430,Z2623,(R Z3902 u8 8),Z1430⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u98 Z1839 98),Z2966,Z4059⟩,⟨(R Z694 u16 16),Z2170,Z3446,(R Z694 u16 16)⟩,⟨(R (R Z1234 u84 84) u86 86),Z2342,Z3760,(R (R Z1234 u84 84) u86 86)⟩,⟨(R (R Z1499 u95 95) u125 125),Z2678,Z3924,(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1937 98),(R (R Z3094 u59 59) u64 64),Z4082⟩,⟨Z821,Z2226,Z3500,Z821⟩,⟨(R u90 (R u82 Z1319 82) 90),Z2370,Z3813,(R u90 (R u82 Z1319 82) 90)⟩,⟨(R u90 Z1545 90),(R (R u117 Z2748 117) u125 125),Z3947,(R u90 Z1545 90)⟩⟩,⟨⟨(R u15 Z525 15),Z2053,(R u61 Z3186 61),Z4121⟩,⟨Z962,Z2255,Z3615,Z962⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2485 u128 128),Z3860,(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R u127 Z2841 127),Z4015,(R u98 (R u65 Z1692 65) 98)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R Z1795 u103 103),(R u61 Z2919 61),Z4042⟩,⟨(R u15 Z630 15),(R u34 Z2125 34),Z3327,Z4167⟩,⟨Z1156,(R u109 Z2311 109),Z3686,Z1156⟩,⟨Z1439,(R Z2641 u123 123),(R Z3907 u8 8),Z1439⟩⟩,⟨⟨Z396,(R (R (R Z1877 u5 5) u45 45) u53 53),Z2994,Z4064⟩,⟨Z720,(R (R Z2195 u47 47) u59 59),Z3460,Z720⟩,⟨(R Z1259 u26 26),(R u109 Z2356 109),Z3764,(R Z1259 u26 26)⟩,⟨Z1504,(R (R Z2695 u84 84) u114 114),Z3929,Z1504⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1950 98),(R (R Z3119 u123 123) u128 128),Z4095⟩,⟨(R Z827 u79 79),Z2230,Z3560,(R Z827 u79 79)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R u127 (R u109 Z2411 109) 127),Z3828,(R u90 (R u82 Z1329 82) 90)⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),Z2753,Z3957,(R (R (R Z1630 u16 16) u31 31) u64 64)⟩⟩,⟨⟨Z546,(R Z2058 u103 103),Z3220,Z4137⟩,⟨(R u18 Z972 18),Z2259,Z3619,(R u18 Z972 18)⟩,⟨Z1394,(R u117 Z2525 117),Z3866,Z1394⟩,⟨(R u34 (R Z1729 u2 2) 34),Z2859,(R Z4020 u23 23),(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R u34 Z1810 34),Z2946,Z4048⟩,⟨(R u109 Z654 109),(R u34 Z2135 34),Z3337,(R u109 Z654 109)⟩,⟨(R (R Z1181 u71 71) u95 95),(R u109 Z2320 109),Z3719,(R (R Z1181 u71 71) u95 95)⟩,⟨(R u61 Z1466 61),Z2647,(R Z3914 u8 8),(R u61 Z1466 61)⟩⟩,⟨⟨(R Z404 u71 71),(R u34 Z1910 34),(R u90 Z3001 90),Z4070⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z2207,Z3465,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨(R u90 Z1265 90),(R u109 Z2361 109),Z3774,(R u90 Z1265 90)⟩,⟨Z1529,(R u117 Z2727 117),Z3937,Z1529⟩⟩,⟨⟨Z498,Z2011,(R u63 (R u61 Z3128 61) 63),Z4099⟩,⟨(R u18 (R u1 Z840 1) 18),Z2236,Z3577,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u90 Z1337 90),(R (R Z2456 u47 47) u64 64),Z3832,(R u90 Z1337 90)⟩,⟨(R (R Z1656 u95 95) u128 128),(R Z2778 u53 53),(R Z3981 u23 23),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨Z558,Z2068,(R (R Z3224 u125 125) u128 128),Z4141⟩,⟨(R u18 Z985 18),Z2266,Z3637,(R u18 Z985 18)⟩,⟨Z1404,(R u34 (R u18 Z2560 18) 34),Z3874,Z1404⟩,⟨(R u98 Z1739 98),(R (R Z2881 u55 55) u64 64),(R Z4026 u23 23),(R u98 Z1739 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
