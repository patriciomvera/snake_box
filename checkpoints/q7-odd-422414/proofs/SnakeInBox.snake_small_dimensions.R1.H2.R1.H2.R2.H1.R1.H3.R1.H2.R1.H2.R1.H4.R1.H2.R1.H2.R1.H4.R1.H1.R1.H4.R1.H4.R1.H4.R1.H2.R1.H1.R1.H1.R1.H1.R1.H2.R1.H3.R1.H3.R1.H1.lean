import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2526713 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126453501706256) (lf 90119) (lf 90119)) (lf 100617059377319) (lf 106115557073053) (lf 136904835915977)) (node (node (lf 918828891648401546) (lf 126457662455886) (lf 918828891648401546) (lf 918828891648401546)) (lf 15906218155) (lf 50033081278475) (lf 66528306159701)) (node (lf 99516339658901) (lf 63225610018867) (lf 1089990970954121427) (lf 3408159)) (node (lf 981870491076804746) (lf 31339772715033) (lf 14832853203) (lf 3277139))) (node (node (node (lf 9597689991) (lf 133051108442136) (lf 9597689991) (lf 9597689991)) (lf 7046766631) (lf 869298094524989600) (lf 15906726115)) (node (node (lf 113809185431687) (lf 136354072559706) (lf 113809185431687) (lf 113809185431687)) (lf 1360112928808026126) (lf 6241755211) (lf 13872528070709319761976)) (node (lf 3691175943) (lf 133602945163411) (lf 14564368533) (lf 3309867)) (node (lf 8117414157133615890572) (lf 136901614297257) (lf 6376087639) (lf 3318163))) (node (node (node (lf 900812294115631238) (lf 105564793733166) (lf 900812294115631238) (lf 900812294115631238)) (lf 32438747504683) (lf 56630151012359) (lf 132507057873069)) (node (lf 97317584773263) (lf 62125695688745) (lf 13893189830) (lf 1056863)) (node (lf 48929945346069) (lf 12685090997) (lf 118761685827734) (lf 3506487)) (node (lf 4362346521) (lf 33539064487979) (lf 194621209395299) (lf 3309933))) (node (node (node (lf 13624270987) (lf 117660227125306) (lf 13624270987) (lf 13624270987)) (lf 837765199746654346) (lf 1035945575462789254) (lf 63228563054643)) (node (lf 14161191059) (lf 132503030849705) (lf 63227757764691) (lf 3482023)) (node (lf 1269787) (lf 101717107957911) (lf 136903762043081) (lf 3227973)) (node (lf 160532187676712) (lf 1548349) (lf 127558852821158) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 136349106503696) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 35738222010417) (lf 132506789159081)) (node (node (lf 1140973575) (lf 136353267253326) (lf 1140973575) (lf 1140973575)) (lf 12684992653) (lf 120410416455883) (lf 136905641320661)) (node (lf 954862087519273109) (lf 63225610002451) (lf 1089990970954113170) (lf 3522847)) (node (lf 1286173) (lf 66524816023605) (lf 990912328639266970) (lf 3473751))) (node (node (node (lf 11208351879) (lf 102265050841116) (lf 11208351879) (lf 11208351879)) (lf 11879653543) (lf 106115221553312) (lf 130307900137643)) (node (node (lf 783705509597364358) (lf 133056342933606) (lf 783705509597364358) (lf 783705509597364358)) (lf 96218744414351) (lf 14832738507) (lf 136904835801273)) (node (lf 100615582834835) (lf 1089973376486105234) (lf 1761367) (lf 3457327)) (node (lf 1812127759) (lf 136901614280857) (lf 778327) (lf 3342691))) (node (node (node (lf 2885804043) (lf 105565330604086) (lf 2885804043) (lf 2885804043)) (lf 58827831894059) (lf 12027736550504451858438) (lf 1974385)) (node (lf 792721505079378060) (lf 35737416605713) (lf 13893157006) (lf 8657969217)) (node (lf 84628054252200188107210772) (lf 16443220149) (lf 48934106603545) (lf 3506491)) (node (lf 88521223381137) (lf 1414163272303001642) (lf 16242262243) (lf 3482023))) (node (node (node (lf 7453250302387237781643) (lf 131953878499386) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1053944579064422538) (lf 7047028807) (lf 1666395090623021106)) (node (lf 12013756563) (lf 106114751766673) (lf 63228026216531) (lf 3424519)) (node (lf 6107144219) (lf 101167352135846) (lf 136903762026649) (lf 3162439)) (node (lf 12081004712) (lf 33539064504349) (lf 127008761233574) (lf 3473791)))) (node (node (node (node (lf 2617319431) (lf 102264782405656) (lf 2617319431) (lf 2617319431)) (lf 127005875298439) (lf 11806492703664571351088) (lf 1117020816129196200)) (node (node (lf 3154239499) (lf 128657222615126) (lf 3154239499) (lf 3154239499)) (lf 1433647) (lf 120410416439435) (lf 134706416484532)) (node (lf 47830433718291) (lf 11289920815357093109778) (lf 7852466261) (lf 3260709)) (node (lf 85837127663781805736280084) (lf 66524816023577) (lf 1567303803656110156) (lf 3391835))) (node (node (node (lf 13356032135) (lf 119857237147676) (lf 13356032135) (lf 13356032135)) (lf 12416589993) (lf 1745101) (lf 15772246187)) (node (node (lf 927837190347636870) (lf 136355146301546) (lf 927837190347636870) (lf 927837190347636870)) (lf 96768768688270) (lf 14832738445) (lf 136904768684216)) (node (lf 118209782161559) (lf 7852171315) (lf 12617996333166656798742) (lf 3244337)) (node (lf 1288081172622163982) (lf 136901614182553) (lf 14765719712) (lf 3457383))) (node (node (node (lf 5033517067) (lf 126456051843126) (lf 5033517067) (lf 5033517067)) (lf 10994736874783114616842) (lf 127008023060679) (lf 16175169768)) (node (lf 5570207763) (lf 62126769446929) (lf 7583948873) (lf 3227907)) (node (lf 119307817394325) (lf 31339772796967) (lf 66526426865689) (lf 3350935)) (node (lf 10805813393) (lf 103916399648939) (lf 1612345848116297766) (lf 3342709))) (node (node (node (lf 86321394720907) (lf 119859653066816) (lf 86321394720907) (lf 86321394720907)) (lf 3020251149) (lf 13490512009) (lf 134706483716275)) (node (lf 1220629) (lf 132504104607913) (lf 12470512451469814947858) (lf 3211543)) (node (lf 3959644171) (lf 100617260679318) (lf 136903761928345) (lf 3244363)) (node (lf 56628540153895) (lf 11658617006051033448476) (lf 66527500755017) (lf 85771570872336)))) (node (node (node (node (lf 2617434119) (lf 119856968712216) (lf 2617434119) (lf 2617434119)) (lf 1384489) (lf 106115557171377) (lf 1630362445917470794)) (node (node (lf 5301985295) (lf 126458467762266) (lf 5301985295) (lf 5301985295)) (lf 25841409253391) (lf 1053962173263995018) (lf 13872528070710125199448)) (node (lf 30238247673863) (lf 102816485367955) (lf 16443416787) (lf 3211559)) (node (lf 8117288054694580748428) (lf 136901614297269) (lf 14832853149) (lf 3539291))) (node (node (node (lf 40133852274697) (lf 133051376877596) (lf 40133852274697) (lf 40133852274697)) (lf 15637881001) (lf 43435608825863) (lf 62129722712109)) (node (node (lf 3288473609) (lf 1966192) (lf 3288473609) (lf 3288473609)) (lf 35737416622125) (lf 5302214727) (lf 1925339)) (node (lf 963853893275631750) (lf 12416622771) (lf 119311441649815) (lf 3359031)) (node (lf 2214830105) (lf 9150418326558640242840) (lf 14765719712) (lf 3391851))) (node (node (node (lf 11476770955) (lf 136351656640566) (lf 11476770955) (lf 11476770955)) (lf 129204361732267) (lf 127008023044231) (lf 132506990739632)) (node (lf 3422773267) (lf 97318524526737) (lf 7583899665) (lf 3326211)) (node (lf 7969822190145161576596) (lf 1396146674501828630) (lf 119311441764505) (lf 3522881)) (node (lf 12953329817) (lf 12550824107) (lf 128108608643239) (lf 3449251))) (node (node (node (lf 112710479093899) (lf 136352327729216) (lf 112710479093899) (lf 112710479093899)) (lf 7315365933) (lf 1044953874296258696) (lf 16309182643)) (node (lf 86321931657363) (lf 8855234388183685070992) (lf 133604958691475) (lf 3244315)) (node (lf 102814874558611) (lf 66524279136309) (lf 12765570287955625001034) (lf 3490127)) (node (lf 56628540137479) (lf 106115557187741) (lf 13282196226605859799080) (lf 105562780467216))))) (node (node (node (node (node (lf 155655) (lf 128652524994576) (lf 155655) (lf 155655)) (lf 96218610196615) (lf 851282596235411612) (lf 136904835915945)) (node (node (lf 918828892453707914) (lf 128656685744206) (lf 918828892453707914) (lf 918828892453707914)) (lf 12685025453) (lf 58829979607051) (lf 66528306159669)) (node (lf 954848893111279762) (lf 63225475784723) (lf 981902380739747986) (lf 3440927)) (node (lf 981886983818403986) (lf 66524279136297) (lf 121510733439131) (lf 3342675))) (node (node (node (lf 11208302727) (lf 136349643374616) (lf 11208302727) (lf 11208302727)) (lf 3825606697) (lf 106115490054320) (lf 130307900334283)) (node (node (lf 113811198713999) (lf 1785946) (lf 113811198713999) (lf 113811198713999)) (lf 97318524510375) (lf 7315497035) (lf 136905641238745)) (node (lf 5838659591) (lf 837769598330101906) (lf 16443482325) (lf 3359023)) (node (lf 2214813719) (lf 136901614297241) (lf 6376087631) (lf 3514795))) (node (node (node (lf 900812294652502150) (lf 131953073193006) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827026571307) (lf 56630687883271) (lf 132507057627309)) (node (lf 97317584773261) (lf 35737416622097) (lf 113813011087502) (lf 25636634718)) (node (lf 48932092846103) (lf 12416622741) (lf 118211594469526) (lf 3522871)) (node (lf 4362346513) (lf 33539064487963) (lf 133606435250403) (lf 3342701))) (node (node (node (lf 11476885643) (lf 119859250413626) (lf 11476885643) (lf 11476885643)) (lf 1053944579064430763) (lf 1646665) (lf 1666395641519816786)) (node (lf 10403111059) (lf 106114751783057) (lf 47834460741651) (lf 3514795)) (node (lf 1946378259) (lf 101717107859607) (lf 136903762043033) (lf 3260741)) (node (lf 1417385) (lf 35738222026805) (lf 1044962122311188646) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 1179664) (lf 1204363) (lf 1204363)) (lf 100617059360903) (lf 35738222010401) (lf 136904835670185)) (node (node (lf 3154255887) (lf 1687630) (lf 3154255887) (lf 3154255887)) (lf 15906349229) (lf 129206509478091) (lf 136905641320629)) (node (lf 1237015) (lf 63225878437907) (lf 6241820755) (lf 3178789)) (node (lf 33537050976269) (lf 66524279119897) (lf 1810525) (lf 3490135))) (node (node (node (lf 13355835527) (lf 105563585773596) (lf 13355835527) (lf 13355835527)) (lf 12416524455) (lf 178126521466952) (lf 15772442827)) (node (node (lf 927820697673220230) (lf 136354877866086) (lf 927820697673220230) (lf 927820697673220230)) (lf 792729753094504590) (lf 15906480331) (lf 136905574121688)) (node (lf 118207768879251) (lf 1482805) (lf 47834326425623) (lf 3506479)) (node (lf 1288047087359016974) (lf 106115288604825) (lf 778319) (lf 3359079))) (node (node (node (lf 5033287691) (lf 113261912113206) (lf 5033287691) (lf 5033287691)) (lf 58827026554891) (lf 118211393167559) (lf 62129722695729)) (node (lf 792721505079378056) (lf 62126769446957) (lf 113813011087502) (lf 3162371)) (node (lf 84628054252200188107210760) (lf 16443154581) (lf 66526426882121) (lf 3522875)) (node (lf 106113677893785) (lf 1414163272303001626) (lf 1892455) (lf 3391859))) (node (node (node (lf 1155085) (lf 136351925076026) (lf 1155085) (lf 1155085)) (lf 1417261) (lf 860233) (lf 16443662563)) (node (lf 14161240211) (lf 132504104607917) (lf 50033618214931) (lf 3391755)) (node (lf 50031738724379) (lf 101167352135830) (lf 16711885001) (lf 3211591)) (node (lf 1368103) (lf 33539064438813) (lf 1908841) (lf 3506559)))) (node (node (node (node (lf 1543626759) (lf 105563317338136) (lf 1543626759) (lf 1543626759)) (lf 819750800968704134) (lf 11806492703664571351072) (lf 1117024664621220008)) (node (node (lf 5301723147) (lf 131955757547606) (lf 5301723147) (lf 5301723147)) (lf 26941189349415) (lf 129206509461643) (lf 136355885252788)) (node (lf 1677910023) (lf 102816619602099) (lf 7852499029) (lf 3309861)) (node (lf 85837127663781805736280076) (lf 66524279021593) (lf 1567303803253391388) (lf 3440987))) (node (node (node (lf 7305658333200028598407) (lf 126454307012636) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879653513) (lf 14228750536) (lf 1062978719843958954)) (node (node (lf 1187857) (lf 1917034) (lf 1187857) (lf 1187857)) (lf 96768768655502) (lf 15906480269) (lf 1990891)) (node (lf 118209782145171) (lf 4094107701) (lf 12617996332616565440534) (lf 3162419)) (node (lf 1288081172622131214) (lf 7084382990303170461848) (lf 14765719712) (lf 3506535))) (node (node (node (lf 80396297311661228071944203) (lf 128655075131446) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 10994736881380184383498) (lf 127008023109831) (lf 132506990739632)) (node (lf 1812127763) (lf 91882494582086001678942224) (lf 5302198289) (lf 3260675)) (node (lf 101715631349897) (lf 31339772796951) (lf 66526426767385) (lf 3375425)) (node (lf 12953329821) (lf 12685107379) (lf 1612345848116068390) (lf 3252619))) (node (node (node (lf 95117487743115) (lf 126456722931776) (lf 95117487743115) (lf 95117487743115)) (lf 7315234859) (lf 15638143177) (lf 134706483585203)) (node (lf 15944596496403) (lf 132503030800529) (lf 120410953392339) (lf 3375385)) (node (lf 6107127819) (lf 1515577) (lf 9150562459341049888920) (lf 3342667)) (node (lf 30239724199943) (lf 11658630518499183001628) (lf 66527500754985) (lf 95667175669776)))) (node (node (node (node (lf 4764917767) (lf 126454038577176) (lf 4764917767) (lf 4764917767)) (lf 3288670247) (lf 106115557171361) (lf 1630362445917470762)) (node (node (lf 96216999387275) (lf 128657491050586) (lf 96216999387275) (lf 96216999387275)) (lf 1360113478899417126) (lf 1053962173398212746) (lf 13872528070710125199416)) (node (lf 47832447000599) (lf 133602810945683) (lf 14295916693) (lf 3309863)) (node (lf 8117414157133615939732) (lf 106115288719529) (lf 14832803997) (lf 3178845))) (node (node (node (lf 84122371432583) (lf 136349911810076) (lf 84122371432583) (lf 84122371432583)) (lf 15637749897) (lf 56630687899719) (lf 1639370194860736556)) (node (node (lf 82208726765350394861289480) (lf 136355683172466) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 26941189365777) (lf 43435743043599) (lf 1925307)) (node (lf 963870386017198226) (lf 12685058227) (lf 118211661586583) (lf 3408183)) (node (lf 2214830097) (lf 9150449853405433495704) (lf 1859683) (lf 3457387))) (node (node (node (lf 13624254603) (lf 1490998) (lf 13624254603) (lf 13624254603)) (lf 102816082649227) (lf 1035945575865450695) (lf 1990771)) (node (lf 82814444134824463330082835) (lf 132503030849709) (lf 1513252360850833424) (lf 3350935)) (node (lf 7969822186296669536392) (lf 1396146674501730326) (lf 14564384969) (lf 3547567)) (node (lf 12953329809) (lf 12550824091) (lf 128108608413863) (lf 3187075))) (node (node (node (lf 112710479126669) (lf 1572928) (lf 112710479126669) (lf 112710479126669)) (lf 11879686315) (lf 1663051) (lf 133605898215603)) (node (lf 99516071190675) (lf 8855301943827363070096) (lf 133605361377491) (lf 3391773)) (node (lf 102814874558603) (lf 35737953558569) (lf 12765570287955625000986) (lf 3244369)) (node (lf 10846928735012546469894) (lf 103916399665309) (lf 136905372803303) (lf 113259361976336))))) (node (node (node (node (node (lf 141838208024582) (lf 131951059927056) (lf 141838208024582) (lf 141838208024582)) (lf 127005338443943) (lf 864795044384964764) (lf 136905372803273)) (node (node (lf 1171471) (lf 131955220676686) (lf 1171471) (lf 1171471)) (lf 11879686285) (lf 12175328513094859710474) (lf 1675403390463148084)) (node (lf 954862087250813074) (lf 32439284424723) (lf 1089988771796639890) (lf 3473695)) (node (lf 981886983818403978) (lf 66524279136281) (lf 14832853195) (lf 3408215))) (node (node (node (lf 13355786375) (lf 1245208) (lf 13355786375) (lf 13355786375)) (lf 7046832169) (lf 106115490054304) (lf 15906726091)) (node (node (lf 113811198697611) (lf 128658296356966) (lf 113811198697611) (lf 113811198697611)) (lf 97318524510351) (lf 761933) (lf 136905641238713)) (node (lf 5838921751) (lf 1089973376620331187) (lf 14832803989) (lf 3408175)) (node (lf 2214813711) (lf 106115288703129) (lf 778331) (lf 3162467))) (node (node (node (lf 1138699) (lf 1425454) (lf 1138699) (lf 1138699)) (lf 58827831877675) (lf 12027664488512367419398) (lf 131957302050988)) (node (lf 720655664502898824) (lf 62126769446959) (lf 113813011087502) (lf 8658034801)) (node (lf 84626873552489231146975240) (lf 16443187381) (lf 1777753) (lf 3391803)) (node (lf 18143888220177) (lf 33539064422427) (lf 15705358563) (lf 3285391))) (node (node (node (lf 13624369291) (lf 126456320278586) (lf 13624369291) (lf 13624369291)) (lf 1053937981860438154) (lf 598087) (lf 1666395641519816754)) (node (lf 12013723795) (lf 132504104607919) (lf 63228026200147) (lf 3547567)) (node (lf 1946378251) (lf 100617327796375) (lf 16711885013) (lf 3293509)) (node (lf 1482921) (lf 35738222026797) (lf 1044962122311188646) (lf 3408255)))) (node (node (node (node (lf 9799024774) (lf 85772107743256) (lf 9799024774) (lf 9799024774)) (lf 127005875364007) (lf 35737953509409) (lf 1117024664621465800)) (node (node (lf 5301739535) (lf 119861129461846) (lf 5301739535) (lf 5301739535)) (lf 15906218125) (lf 113813212455051) (lf 136905641074869)) (node (lf 1677910035) (lf 11289668611578937106450) (lf 7852433491) (lf 3195173)) (node (lf 51131384569869) (lf 35737953443865) (lf 51133398294557) (lf 3539287))) (node (node (node (lf 11208417415) (lf 113260167282716) (lf 11208417415) (lf 11208417415)) (lf 11342766217) (lf 1679561) (lf 15772442795)) (node (node (lf 927837190414786698) (lf 1884262) (lf 927837190414786698) (lf 927837190414786698)) (lf 96768768688294) (lf 13758980237) (lf 136905574121656)) (node (lf 100615582834823) (lf 3825639475) (lf 12617996333166656897094) (lf 3522863)) (node (lf 10551960966120767406094) (lf 136902151184553) (lf 14832836769) (lf 3408231))) (node (node (node (lf 2885902347) (lf 117659958689846) (lf 2885902347) (lf 2885902347)) (lf 58827831861259) (lf 127007486189767) (lf 13577380161132188991536)) (node (lf 792721505079361672) (lf 35737416572945) (lf 7583948877) (lf 3187075)) (node (lf 101715631349911) (lf 9002857885867424759956) (lf 48934106505241) (lf 3277117)) (node (lf 10805813401) (lf 1414163272302936090) (lf 56631493189671) (lf 3424627))) (node (node (node (lf 15944059559947) (lf 1523770) (lf 15944059559947) (lf 15944059559947)) (lf 3288703019) (lf 14564270279) (lf 16443662547)) (node (lf 14161436819) (lf 132503030833297) (lf 63227757748243) (lf 3457297)) (node (lf 3959644179) (lf 828762948696850582) (lf 14564270233) (lf 3293511)) (node (lf 30239724216359) (lf 35738221977629) (lf 66528037642343) (lf 3539327)))) (node (node (node (node (lf 2617368583) (lf 113259898847256) (lf 2617368583) (lf 2617368583)) (lf 1035923583082487942) (lf 11806492703664571285536) (lf 1925227)) (node (node (lf 3154239495) (lf 136353804124246) (lf 3154239495) (lf 3154239495)) (lf 26941189349391) (lf 981897982156300426) (lf 2039929)) (node (lf 3691192343) (lf 100617462112403) (lf 14564368595) (lf 3326245)) (node (lf 121508719730837) (lf 106115288719541) (lf 14832853205) (lf 3473755))) (node (node (node (lf 13745036271623) (lf 128653330300956) (lf 13745036271623) (lf 13745036271623)) (lf 15637815465) (lf 1630279) (lf 1941613)) (node (node (lf 1140973577) (lf 133057014022256) (lf 1140973577) (lf 1140973577)) (lf 96218677297294) (lf 1062970472097464460) (lf 1990875)) (node (lf 118209782145159) (lf 7852204085) (lf 119311441748167) (lf 3277107)) (node (lf 1288081172219478030) (lf 9150449853405433594024) (lf 1802400) (lf 3539303))) (node (node (node (lf 9597722763) (lf 131953610063926) (lf 9597722763) (lf 9597722763)) (lf 102816082665643) (lf 118211393151111) (lf 16175169712)) (node (lf 3422740499) (lf 91882494649641645356941328) (lf 7583948817) (lf 3285391)) (node (lf 119309428072601) (lf 31339772698647) (lf 14564384981) (lf 3440961)) (node (lf 106113677861009) (lf 12685107371) (lf 1612345298024710182) (lf 3375481))) (node (node (node (lf 112709673787531) (lf 128655746220096) (lf 112709673787531) (lf 112709673787531)) (lf 4094042157) (lf 14564270217) (lf 16309313747)) (node (lf 29139004497941) (lf 132504104607889) (lf 133605092925651) (lf 3424537)) (node (lf 6107389979) (lf 35737953558581) (lf 1794139) (lf 3440975)) (node (lf 56628540203047) (lf 106115557187765) (lf 66528037642313) (lf 100065222246416)))) (node (node (node (node (lf 4765048839) (lf 128653061865496) (lf 4765048839) (lf 4765048839)) (lf 3825541159) (lf 106115557105825) (lf 1630362445917274154)) (node (node (lf 113809185431691) (lf 131956025983066) (lf 113809185431691) (lf 113809185431691)) (lf 1360113478899417102) (lf 1679437) (lf 13872528070710125068344)) (node (lf 3691175955) (lf 102816619585683) (lf 14832836821) (lf 3162411)) (node (lf 8117414157133615939724) (lf 106115288719513) (lf 14832738461) (lf 3244381))) (node (node (node (lf 110511187435657) (lf 1277980) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034123400) (lf 56630687948871) (lf 1639371844329504812)) (node (node (lf 88520417992841) (lf 1982578) (lf 88520417992841) (lf 88520417992841)) (lf 35737416622121) (lf 12322848423038629232654) (lf 1794235)) (node (lf 963870386017198214) (lf 12148170901) (lf 118761685926086) (lf 3424567)) (node (lf 4362346525) (lf 9150449853405299277976) (lf 63229100089443) (lf 3178861))) (node (node (node (lf 10403045515) (lf 105565599039546) (lf 10403045515) (lf 10403045515)) (lf 129205167055019) (lf 963883583378350214) (lf 64329148555347)) (node (lf 10134659219) (lf 106114751783081) (lf 1728595) (lf 3416479)) (node (lf 7969822190145161576584) (lf 1396146124410372118) (lf 16711885015) (lf 3178821)) (node (lf 864779649611399312) (lf 12550758555) (lf 127008828350631) (lf 3219847))) (node (node (node (lf 774704907479523466) (lf 117661569302606) (lf 774704907479523466) (lf 774704907479523466)) (lf 12684992683) (lf 50033081294923) (lf 1099011914909499570)) (node (lf 117108257235091) (lf 1466419) (lf 120410953375891) (lf 3522845)) (node (lf 120409073885339) (lf 35737953558553) (lf 12765570287955624935450) (lf 3342673)) (node (lf 10847144907794660253702) (lf 103916399599773) (lf 132506789404873) (lf 117657408552976))))) (node (node (node (node (node (lf 1138823) (lf 133050571571216) (lf 1138823) (lf 1138823)) (lf 100616656707719) (lf 1581121) (lf 136905372803241)) (node (node (lf 1140973579) (lf 133054732320846) (lf 1140973579) (lf 1140973579)) (lf 15906250925) (lf 12175328519691929477130) (lf 1675405039931916340)) (node (lf 954862087519248530) (lf 63225878470707) (lf 1089990970819895442) (lf 3490079)) (node (lf 981886983751221386) (lf 35737953542169) (lf 14698569931) (lf 3424599))) (node (node (node (lf 10134610055) (lf 100066027552796) (lf 10134610055) (lf 10134610055)) (lf 7046897705) (lf 106115489988768) (lf 15906726059)) (node (node (lf 113811198697607) (lf 131956831289446) (lf 113811198697607) (lf 113811198697607)) (lf 97318524477583) (lf 893005) (lf 136905641107641)) (node (lf 84023517546404981246148614) (lf 1089971177462849682) (lf 16443416725) (lf 3440943)) (node (lf 2214780943) (lf 136902151184565) (lf 6376054863) (lf 3309923))) (node (node (node (lf 1812062219) (lf 102266795671606) (lf 1812062219) (lf 1812062219)) (lf 32438747488267) (lf 12027736546106405347334) (lf 130307833036972)) (node (lf 792713258540826760) (lf 62125695688721) (lf 13893189774) (lf 8658034753)) (node (lf 84628054144109948558278664) (lf 12685058197) (lf 66526426882133) (lf 3473723)) (node (lf 35736342732825) (lf 32439015923739) (lf 16242229475) (lf 3375473))) (node (node (node (lf 13624500363) (lf 128655343566906) (lf 13624500363) (lf 13624500363)) (lf 1053944578930204810) (lf 5973286983) (lf 1666395641519685682)) (node (lf 14161207443) (lf 132503030849681) (lf 63227623530515) (lf 3383707)) (node (lf 3959660571) (lf 828762948696850582) (lf 14564368537) (lf 3342661)) (node (lf 1482925) (lf 35738222026781) (lf 127558852591782) (lf 3441023)))) (node (node (node (node (lf 1105927) (lf 100065759117336) (lf 1105927) (lf 1105927)) (lf 127005338427527) (lf 11806208974138999439392) (lf 1080992019110232232)) (node (node (lf 43433863553039) (lf 126458199326806) (lf 43433863553039) (lf 43433863553039)) (lf 8707709976289488486540) (lf 129207314800843) (lf 136355885498580)) (node (lf 30238247673875) (lf 11289920813158069854226) (lf 5704933397) (lf 3227941)) (node (lf 85835946946058649289785356) (lf 66524816023593) (lf 51133398229021) (lf 3359067))) (node (node (node (lf 13355901063) (lf 117658213859356) (lf 13355901063) (lf 13355901063)) (lf 15637749927) (lf 1745097) (lf 129207851638955)) (node (node (lf 927837190414786694) (lf 131957099724906) (lf 927837190414786694) (lf 927837190414786694)) (lf 792729753094504590) (lf 15906611405) (lf 136905573990584)) (node (lf 118207768879239) (lf 4094074931) (lf 12617996333166656897046) (lf 3211569)) (node (lf 1288081172622163990) (lf 136902151184537) (lf 1802456) (lf 3424615))) (node (node (node (lf 5033385995) (lf 119858981978166) (lf 5033385995) (lf 5033385995)) (lf 10994520702001000833034) (lf 113812943986823) (lf 132507057856689)) (node (lf 1204243) (lf 62126769446953) (lf 5302231057) (lf 3195139)) (node (lf 119307817394327) (lf 1499191) (lf 66526426882073) (lf 3309885)) (node (lf 106113677893777) (lf 1414162721943142426) (lf 1612345848116297798) (lf 3309941))) (node (node (node (lf 42333143965709) (lf 113262583201856) (lf 42333143965709) (lf 42333143965709)) (lf 4094009387) (lf 15638012103) (lf 16443662515)) (node (lf 7748434236364146507923) (lf 106114751733905) (lf 63228026183699) (lf 3424531)) (node (lf 6107127827) (lf 101167352037526) (lf 16711884953) (lf 3342663)) (node (lf 56628003282983) (lf 11658630518499585720364) (lf 62129454243881) (lf 83572547584016)))) (node (node (node (node (lf 4764852231) (lf 117657945423896) (lf 4764852231) (lf 4764852231)) (lf 1035927981128999046) (lf 11806492703664302850080) (lf 59930565173291)) (node (node (lf 5301723143) (lf 1753174) (lf 5301723143) (lf 5301723143)) (lf 26941189316623) (lf 1053955576194228362) (lf 66528305946681)) (node (lf 5838675991) (lf 133602945179827) (lf 14832804051) (lf 3162407)) (node (lf 6936696433977169445004) (lf 101717107974297) (lf 14832853197) (lf 3490139))) (node (node (node (lf 22541666230281) (lf 131951865233436) (lf 22541666230281) (lf 22541666230281)) (lf 12416524425) (lf 47834058006599) (lf 62129722712141)) (node (node (lf 1140957193) (lf 136355548954736) (lf 1140957193) (lf 1140957193)) (lf 1450033) (lf 1695823) (lf 1990843)) (node (lf 819738705199775878) (lf 7852236853) (lf 119311441748119) (lf 3309875)) (node (lf 1318945) (lf 9150449853405433594008) (lf 1769632) (lf 3342697))) (node (node (node (lf 10403029131) (lf 133053121708086) (lf 10403029131) (lf 10403029131)) (lf 96218878664843) (lf 127007486173319) (lf 16175136944)) (node (lf 5570224147) (lf 106114751783085) (lf 7583932433) (lf 3293443)) (node (lf 6789122479188201341064) (lf 1396146674501828646) (lf 136903762043093) (lf 3506497)) (node (lf 10805780625) (lf 12685107355) (lf 128108608643271) (lf 3424633))) (node (node (node (lf 95118293049483) (lf 131954281152576) (lf 95118293049483) (lf 95118293049483)) (lf 7315267629) (lf 15638012041) (lf 16309313715)) (node (lf 46731190542357) (lf 7084346957107568115856) (lf 118211795902611) (lf 3522841)) (node (lf 85232590957988797898440714) (lf 31339772813337) (lf 50033349713947) (lf 3457359)) (node (lf 56628003266567) (lf 106115557187757) (lf 13282196222757367775272) (lf 102264245534736)))) (node (node (node (node (lf 79187223900077411688054791) (lf 131951596797976) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 2751782921) (lf 106115288670369) (lf 1630361895557480490)) (node (node (lf 96216999387271) (lf 133055537627226) (lf 96216999387271) (lf 96216999387271)) (lf 1360113478899384334) (lf 630859) (lf 13872496542763149099064)) (node (lf 5838659603) (lf 133603213631667) (lf 16443449557) (lf 3244331)) (node (lf 8117414155484147122316) (lf 136902151184567) (lf 995415378645057692) (lf 3293533))) (node (node (node (lf 756688309946753158) (lf 100067235512366) (lf 756688309946753158) (lf 756688309946753158)) (lf 1400875) (lf 47834057990151) (lf 132507057873101)) (node (node (lf 97316511015049) (lf 2031736) (lf 97316511015049) (lf 97316511015049)) (lf 26941189333009) (lf 113813078204559) (lf 133056612221114)) (node (lf 963870385950048390) (lf 16443154611) (lf 118761685926038) (lf 3473719)) (node (lf 2214797329) (lf 1531963) (lf 194620672491619) (lf 3244397))) (node (node (node (lf 11476787339) (lf 113262180548666) (lf 11476787339) (lf 11476787339)) (lf 129204361715851) (lf 1035941177416278150) (lf 64329148424243)) (node (lf 12013707411) (lf 97318524493969) (lf 50033618231379) (lf 3449251)) (node (lf 7969822190145161560200) (lf 101717107957927) (lf 14564384921) (lf 3195205)) (node (lf 368681) (lf 846779546229620890) (lf 127558852821190) (lf 3416479))) (node (node (node (lf 918820095555379338) (lf 119860592590926) (lf 918820095555379338) (lf 918820095555379338)) (lf 11611234445) (lf 58829979639883) (lf 2007157)) (node (lf 99516339626131) (lf 32439284441139) (lf 133605092909203) (lf 3359007)) (node (lf 120409073868947) (lf 66524816023607) (lf 12765570287405265141786) (lf 3162451)) (node (lf 10847144912192706764806) (lf 106115557138589) (lf 132506789404841) (lf 119856431841296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x210616382d11081 0x21043f982c50ff1 0x2106045829c8fe7 0x1bfa3d5c7e30f55) (w 0x23063a986ff8fc6 0x1ebc461c7d90e4d 0x231e3f18752918b 0x131a464c175035d)) (q (w 0x1b943ac48cb8146 0x1ebc3ec87028eb3 0x105c3718756919b 0x1f643eb47578e0e) (w 0x13223aac7550faf 0x170c2ef48cf804e 0x1c8e3f1872291a3 0x219234cc5ed0d31))) (q (q (w 0x1b0a469c89902ea 0x131a373c6e70fc2 0x1f8c3f048d5810a 0x1d943d0871291af) (w 0x1ec246cc42b03c2 0x23762ea88db8dc2 0x1b0c46bc8d70fa9 0x238621a84c091bf)) (q (w 0x1302471c37306d5 0x8bc30948e588a6 0x23a602e84c691cf 0x1c22475c48b098d) (w 0x28426447098dca 0x1c3c3e987be91db 0x97415a463b8c76 0x23c60fa829a91df)))) (q (q (q (w 0x105a479c20b06dd 0x1fac36148f5858a 0x23e638386e311ef 0x23ee39487c90e09) (w 0x132247ec3e7106d 0x240604288ff886a 0xdc2481c10b06d5 0x5d40d8490583d6)) (q (w 0x2426124829c920f 0x242e3fe84531001 0x243644684531131 0x1c2c399c7db0e65) (w 0xd5a487c1e1061e 0x176c308491186fe 0xd14349491388de 0x245647d81b08d27))) (q (q (w 0x16d248bc3390645 0x1f4c3b0491983b2 0x1e76215879d1237 0x1ac248ec20d0bc1) (w 0x23040d9491f8ac6 0x15b42db4921882a 0x24962b785b69247 0x10a23bbc7c90eed)) (q (w 0x1e8c3bc492785e2 0x1b7e36f873c8ef3 0x1d12494c6e30e91 0x24b6380892b8fbe) (w 0x32494c9290f2d 0x100a497c17902f6 0x24c621284290506 0xab23f3c7e70d85))))) (q (q (q (q (w 0x1b843944933841a 0x6140058182926b 0x6162d488968307 0x24de2d585a910f9) (w 0x1d4c39cc7e30e71 0x1d0637187408fc7 0x1e1a49cc70706b6 0x24ee38187878fb2)) (q (w 0x1b7c381493d8a62 0x1c1c3a0835c927f 0x1f243f44941860e 0xa7c4a1c6c30e52) (w 0x1cb6372872c928b 0xac24a3c78d053e 0xb5c213494984ae 0x253610683709297))) (q (q (w 0x1aba4a7c6e30e0d 0xb740f449518ac6 0x255616b81e892a7 0x1b8c3954957908a) (w 0x1cd2371c707053e 0x1b5638883110daa 0x255c4acc2dd1089 0x256e3ae842a92af)) (q (w 0x1b6e0f086db0e29 0xab238ac2dd12a9 0xb94211495584ba 0x18ee31d81e092bb) (w 0x1e144afc7df0f21 0x6aa4b1c57b12c3 0x17ec45c41ab927e 0x114c2644965915a)))) (q (q (q (w 0x211417288b892cf 0x1b14364887892d3 0x25b63bb870492d7 0x56a4b7c8db0f11) (w 0x29426449718256 0x1cf6461873c92e7 0x1ac41a4823503d1 0x109a461c2830d5e)) (q (w 0x15bc461497585d6 0xe740ec84250852 0x14940ca81069187 0x1840544195868e) (w 0x10ca4bbc4c90982 0x25e62da84c10952 0x1ca437087050365 0x25ee19d83688e53))) (q (q (w 0x6524bec93d0365 0x60c034419581ba 0x1dd24bfc4a90b2e 0x25ec38a47758fb2) (w 0x1694446497b841a 0x123426349818b52 0x261610682b49307 0x1324263846100ce)) (q (w 0xf9c41e4987814a 0x105446387e09313 0xa0415647e18d86 0x263616d898b8caa) (w 0x6ca4c7c5ed0ba5 0xcf408347578eae 0x264612d82b0820f 0x1ca414f4993814a)))))) (q (q (q (q (q (w 0x265e27b853e932b 0x19bc19449998ab2 0xb74159499b867e 0x59c419499d8402) (w 0x1e8c3f5499f90ca 0x6ca383c7070fd7 0x11cc32b49a191f2 0x269622b84c89347)) (q (w 0xeda4d3c5eb0cad 0xee21dbc3bb03ca 0x195a1ddc1e303ce 0x1f643e649a9883e) (w 0x26ae31a86548f9b 0x13224d6c2390cad 0x7d444c49af88aa 0xd0420149b1909e))) (q (q (w 0x26d63ea86a09367 0x1b2a4dbc02f0991 0x1438589b98fb6 0x90c12589bb83c2) (w 0x1f2e3ef87ca937b 0x18624dfc4750081 0xbf41b349c188f6 0x1b3436580049387)) (q (w 0x1b3624884c68d97 0x13224e2c2e50cad 0x9ec13349c78062 0x272e3ef87249393) (w 0xdfc41149cd8e8a 0x100c21149cf86fa 0x78c0f289d185e2 0x1b96372874a93a7)))) (q (q (q (w 0x1cfa3a5c1f50ba9 0x17b44da46e18dc2 0x26d62f686a08e7f 0xd624eac44b0981) (w 0xc1c1c281150356 0x1eee3e487ba8357 0x275e13e82830561 0x1ec24ecc2290561)) (q (w 0xc1c1e546e18dc2 0x276e124861c8f63 0x1cec4eec7df0f71 0x277e1cd84228e77) (w 0x1b741f087450799 0x1d1637283c88dbb 0x1ee24f0c5fd0ca1 0xadc32b47b99396))) (q (q (w 0x1d743ed877e9397 0x278e23a80cc8eff 0x8f6238846f0479 0x279642182c31009) (w 0x27924f3c291058a 0x1b044da49e58fe6 0x26d617e836a8d83 0x10ca4f4c38510f1)) (q (w 0x150c29f844b0aaa 0x156c225854093d7 0x145428b85ae93db 0x27b44f5843313df) (w 0x27ce3ec87ae93e3 0x10ca4fac4530995 0xc42a149f78b2e 0x147421949f9805a))))) (q (q (q (q (w 0x27f626a87f893f7 0x79c17d49ff90ee 0x195411a86109403 0x156c2194a038ca2) (w 0x11542a14a058aaa 0xd6c39e829a940f 0x282e2b584329413 0x16ba506c1e30779)) (q (w 0x92442e4a0f940a 0x284e50285409423 0x1a4250ac5170865 0x285e35586b1068a) (w 0x21d250cc59513ed 0xd6a50dc8730b7a 0x183a370c5d30dc2 0x287635586af0472))) (q (q (w 0x187250fc2350d61 0x8ac10a4a218f76 0x10a2511c37106d6 0x15742db4a25856e) (w 0x10a41a08426944f 0x1cf639e835a9453 0x10ac00289b90eb9 0x3cc01c80350ebb)) (q (w 0x7140a4814b01ee 0xbfc18289ba81ef 0x1ffc26a889c9373 0x10c42b985b69457) (w 0xe6c2124a2d885a 0x10a41418424945f 0x28ce23985b69463 0x117211ec23d08c1)))) (q (q (q (w 0x123c2604a3588da 0x1aac11c86ae946f 0x20fc04587f49473 0x1b5636a81e0907f) (w 0x6ba51dc4b1018d 0x171a51ec5a9022e 0xc541b545dd8bba 0x29063ef8700947f)) (q (w 0x1a72521c1db0b69 0x1f9234ec6c311ae 0xe4c0a548d792be 0x12043ae4393806e) (w 0x24b41e64a4588fa 0x29260b38a3d148f 0x6ca525c55d0a7d 0x191a526c359127e))) (q (q (w 0xbc43294a4f895e 0x94238804294a3 0x195a11bc23708e3 0x72c2124a538bf6) (w 0x1e46520879094ab 0x29060ba857d1192 0x136c215891b0ef5 0x13ac26f875c8ef7)) (q (w 0x15b42b384329237 0x1a8415b89a68acf 0x282a52bc391082e 0x5a42be4a0b8aca) (w 0xa1c5274a5988fe 0x6ba52dc6570ca2 0x6ec4064a5d82ce 0x840214a5f8fde))))))) (q (q (q (q (q (q (w 0x150a530c0cd0192 0x276415a4a6388a6 0x1324014897693b3 0x23a603288e894cb) (w 0x1c1e36187070361 0x121436c87510ee5 0x1d043c54485800a 0x23e40d7474186b2)) (q (w 0x24fe49f83588ee7 0x1312533c08d1341 0x24ec0d944c5810a 0x24f40d74a698a5e) (w 0x1782535c125127b 0x10a2536c2090bfe 0x8a410a4a6f85de 0x29ce04289a094e3))) (q (q (w 0x1fae36187eb0f15 0x23e44644a758a62 0x1f963f286c291f3 0x10aa53bc3f914a9) (w 0x49453a47678ece 0x29e604e84c694eb 0x16ba3c5c7a30f15 0x75c2db4a7b8a46)) (q (w 0x29fe37287ec94fb 0x1d0a540c6c3079e 0xd643f687438eb6 0x46c1c28a838d86) (w 0x2a1e0eb80a8950b 0x2a2629e802f0a7d 0x2a2e263802b0981 0x10a2546c3a30d5d)))) (q (q (q (w 0x1092547c6570472 0x6dc2da4a9183b2 0x2a562a285ae9527 0x1ac254bc74306b9) (w 0x117c29e4a998a8a 0x2a2c2304a9b9512 0x157450e4a9d8982 0x2a862ae85ae953f)) (q (w 0xda41b5802d0429 0x2a9609281ae9547 0x173a553c4af0b5d 0xe6c1b44aa98bda) (w 0x2ab610485e09557 0x1d842154aaf8c06 0x1784018845c8ec3 0x115c2f44ab18bbe))) (q (q (w 0x177c47385e89567 0x2ad62fd86aa91cf 0x2a7255bc175079d 0x8bc3074ab98916) (w 0x2af6096836a9577 0x10aa55fc1750af9 0x1fa436147658eca 0x175411085f88fd3)) (q (w 0x157454d42218b9e 0x1dfe3bf842a9583 0x1b0a3cbc7a30f2d 0x231c3c747a394fe) (w 0x231e09283588f1f 0xf2a53fc5551535 0x1dd43d747a38f46 0x1ebe1f084228eeb))))) (q (q (q (q (w 0x15ea561c5450b6d 0x16da46bc6c311ae 0x14f2562c5b50a3a 0x17ec3284ac788a6) (w 0x2b2e0f585d09593 0x1aba566c08d0361 0x37c0834acf873e 0x279620389e4820f)) (q (w 0x266234cc6c50d31 0x169446449998256 0x25ee20c897a9193 0x25fa568c59b0b5d) (w 0x10b44bc497f8b3a 0x2b560df88c895a7 0x1236bc6d70009 0x1b3c00246d98db2))) (q (q (w 0x1b4636880048d9f 0x7a002c6d30009 0x1bac029401f8dd2 0x36e37780da80a7) (w 0x782369c70b03c1 0x1c3c0f046e98e1a 0x1bbe38881e08dd7 0x10aa0f0c71303c1)) (q (w 0x1d8c215470b8ebe 0x1b0e3f686c28857 0x14a37dc7df0df5 0x1f6437a40538fbe) (w 0x7e3ec801e8deb 0x1bb206dc7d901b5 0x1d6c37b46ed8f92 0x1bf63ad86fc8def)))) (q (q (q (w 0x1da2386c7db0f49 0x1f6c38b470f8fb6 0x1c4e3ed871c8e23 0x1ba2367c7dd0d9d) (w 0x1f7438546e98fba 0x1b463e986d08e17 0x1d82375c7d30dd5 0x1f1400247178fa6)) (q (w 0x1bbe3e286ee800b 0x1db2215c7c50855 0x1e843cf471d8f42 0x1b5e3d086d68eb7) (w 0x1b623afc7a10ec9 0x8bc48946d98ea2 0x1d862d48aa48ea3 0x25fa3b1c5a51481))) (q (q (w 0x1c4c347658962 0x1db60dc8a488ed3 0x173a3cfc5a914e9 0xd340f447a192de) (w 0x1f1625485ae8f4b 0x195a3e4c92b0795 0xa1c0f187d38c22 0x1f6e50187d98c8e)) (q (w 0x16d23eec59d0b69 0xf9c20947df8b16 0x244e4af87e48fdb 0x23624b7c4af0ca9) (w 0x288a2f8c5f10be6 0x1d4a4bfc00901ce 0x1b5c39b49878dce 0x29262448a9c9483)))))) (q (q (q (q (q (w 0x1d823e4c7c90e01 0x25b40d84a7582d2 0x25842bf496d897a 0x2b5e0308498954b) (w 0x191a56cc4c90982 0x2b6e3288657050e 0x6cc091811f0db1 0x2b7e23d84c695bb)) (q (w 0x1d72570c6891569 0x109a571c43f086e 0x39c2814ae58802 0x2ba60e885b495cf) (w 0x17c1324aeb8b3a 0x261e4c3841695db 0x24c04b84d11235 0x105c3aa86a095df))) (q (q (w 0x194415b85eb0eab 0x5a451e4af18caa 0x2bd62fd8a5a95e7 0xda23d7c3730f5d) (w 0x13fc2a14af78452 0x2bee22c854295f3 0x291257ec3e1084d 0x1d642094aff89de)) (q (w 0x15ec4b0852e9603 0x2c0e274854f022e 0x1eca582c3730849 0x10f42e785790f2e) (w 0x11842644b0788fe 0x1264584c061000e 0x2c3632086549617 0x108a0d6c93b0359)))) (q (q (q (w 0x42c2a04b0f86e6 0x2c4e014800c9623 0x2912481c2fd1205 0x19fc3314b15886e) (w 0x6fc5344b178b76 0x1c1a58cc54f022e 0x1eec3c44707811a 0x10f42de852d0c32)) (q (w 0x28f258dc4e908fe 0xa0c17c4b1d837e 0x109258fc429084a 0xfdc2134b2187c2) (w 0x45c4d04b2385d6 0x2c9e21e85ce964b 0x29524bfc0ed12fd 0x10d42a14a55873a))) (q (q (w 0x2cae01585429653 0x13c2596c39d0849 0x1b6c3e1477f8efe 0x14f40738506965f) (w 0xbd42134b318a82 0x2cd617a86569667 0x10fc29880130979 0x125e2558496966f)) (q (w 0x10a259cc3ff03d1 0x12b40624b3b85ea 0x2bee09a8afa967b 0x178259fc6db0f6d) (w 0x15025a0c5e908de 0xcec1934b4388b2 0x2d1e3a98416968b 0x16d22d8c5450b61))))) (q (q (q (q (w 0x11cc56d4b4983a6 0x2d3621e852c9697 0x10940ae819502bd 0x2d3e2ad85b6832b) (w 0x2d4621784511661 0x2d4e21685fd15b5 0x9425aac31f06d1 0x108a5abc6eb0e3e)) (q (w 0xc41094b59873e 0xca25adc5e10bbe 0x2d761b8836f0672 0x10ca5afc63f0ca1) (w 0x155c2194b618c0a 0x18042ef45578ac2 0x177c2368ab096c7 0x15c42b4843296cb))) (q (q (w 0x15c61d784288ad3 0x2ad45b3c523142d 0x181450b4b698bf6 0x1a443574b6b885e) (w 0x270e1b989c296db 0x2dbe3698713049d 0x2dc63f387cd0cc5 0xdc25b9c2310cad)) (q (w 0x17ac2e94b75863a 0x2de61cc86ae96ef 0x16ba5bdc3490d21 0x12a45504b7d8b16) (w 0x183c0f2869096ff 0x2bfe2728afe9703 0x1fac5a6c4e91699 0x2de63458b788fd7)))) (q (q (q (w 0x108a5c1c115035d 0x122c2604b8587ee 0x238623d88e0970f 0x1ab25c4c1a30af5) (w 0x114c2ef4b8b8cfe 0x13042368a9c971b 0x2e462de85ce971f 0x1cba5c9c68d0d5d)) (q (w 0x1502169c2d30dd2 0x852397c455119e 0x1302467c6070bf6 0x940ad4b958922) (w 0x2cc25cbc461005e 0x13025ccc42f0896 0x3f40774b9b889a 0x1c2e385876a81fb))) (q (q (w 0x2e7616582cf0db5 0x2e7e2f981f10ba1 0x243a5d0c1250365 0x10d42e74ba3865a) (w 0x2e9e0148212974b 0x27ea5d4c39f0849 0x17ac2f349fb8952 0x2eb623784c09757)) (q (w 0x14fa5d7c493098d 0x19425d8c4ff0266 0x181456d4bb38956 0x13fc29f4bb58866) (w 0x2ae62168ab8976f 0x114c4728ad70991 0x2ee608588c895af 0x2b625ddc1251191)))))))) (q (q (q (q (q (q (q (w 0x1f625dec42d0896 0x2a426347d98956 0x2f0619d8322977f 0x19545e1c28b084d) (w 0x5d42bd4bc585d6 0x2ece5d98ada978f 0x132a3ecc7d91405 0x17fc5284bc988f6)) (q (w 0x2b642378ada94a3 0x2f2e21686b50d66 0x5d42be87910369 0x28562548a14979b) (w 0xc3246fc8df0d41 0x12fc2c44bcf8e6a 0x8445594bd18a86 0x84422b85e69567))) (q (q (w 0x2f5628a850697a7 0x114c2a080e7158d 0x3ac0718a6297af 0x177c23988e697b3) (w 0x180c1d886b097b7 0x2d8e2268b6297bb 0x1ab25efc2290425 0x13225f0c6030742)) (q (w 0x13a42974be3889e 0x2f9e274852c97cb 0x29a608b84e914d1 0x14ca39fc6e70e7d) (w 0xf325f4c57912c2 0x161426049299252 0x2fb608589a097d7 0xda25f7c46d15b1)))) (q (q (q (w 0x148c2194bf185fa 0x2fd608a8a4c97e7 0x19425fbc6e50799 0x17a25fcc433095e) (w 0x177a5fdc45314ca 0xeb43584bfd8bf6 0x30062918b7a97ff 0x1f2601c6af084a)) (q (w 0x147c348407d80aa 0x1ab2603c6ad180b 0x8d43094c098692 0xd1c0ac4c0b88e6) (w 0x303e0b5857a981b 0x32608c3d306d1 0x1502609c02d01ce 0x157c2a04c1588aa))) (q (q (w 0x212c26a87f4982f 0x306e1c888589833 0x1b6260ec0a5098d 0x1b4a60fc16d02e2) (w 0x1b5a610c2b9057a 0x10ca611c16f02e6 0x16bc612c59d0b36 0x30a6253863c984f)) (q (w 0x30ae1f183870825 0x30b615c82bd03c1 0x2f7e01482a717bd 0xaca617c47b0989) (w 0xb6c1584c31813e 0x30d605284ca9867 0xad261bc5150a05 0x258a61cc9d9042e))))) (q (q (q (q (w 0x12124b1cbe709d2 0xc415a4c3b8096 0x27de28e89f6987b 0x30fe15989c90569) (w 0x282a4bec11712f9 0x8142f04c4196be 0x311631386549887 0x2d32573c51515cd)) (q (w 0x14b2552c4e9154a 0x10a25a6c57f12c2 0x31261778c478756 0x312e1ff83a50849) (w 0x159a626c2e915c9 0x5e40cd4c4f95d6 0x314e1ff842498a3 0x314064823308e1))) (q (q (w 0x314607f8c5098ab 0x1d5616285ed0ea9 0x33411d847714c1 0x315e1178216819b) (w 0x7a262cc2050559 0x31761fb8c5b87ea 0x317e0b485a50361 0x23b2630c1eb0569)) (q (w 0x7ac14f4c6388aa 0x2d2e5a587d898cb 0x16225b3cb670d55 0x2e0450e4c6791d2) (w 0x1cb46324b81942e 0x31a619f832698cb 0x31ae29e8c130a81 0x1952636c0270019)))) (q (q (q (w 0x2f542a04c6f85b6 0x31ce072800c98e3 0x14fc63ac46d08bd 0x9bc4dd4c778a86) (w 0x31ee106836e98f3 0x177c2f4822f0425 0x27364e683cc98fb 0x115450385150a81)) (q (w 0x1ee63dc861c98ff 0x31f2640c4530bd1 0xca41b54c8388a6 0x2d7410a81e50456) (w 0x321e6388542990b 0x7be0fb81ef1375 0x199a644c2c70fed 0x112c5c04c8b860e))) (q (q (w 0x1c2e3858444991b 0xa6a333c7cb0ccd 0xc1c1ab4c8f8e5a 0x324e29a84c89923) (w 0x150264ac2eb1709 0x16fa64bc47308de 0x106c1d94c9983ea 0x28e63578a390682)) (q (w 0x150c29f802b18e9 0x32140148b5c98eb 0xa401585e89937 0xf240f58bf0993b) (w 0x2fc639686e50536 0x327e56d846f0991 0x1262650c5fb0bc1 0x11bc2304ca38952)))))) (q (q (q (q (q (w 0x329e14781e8994b 0x1182654c5230d5d 0x16f43324cab88da 0x32be3028650995b) (w 0x32c642f84d50fed 0x32ce04c808b0ff5 0xa8265ac55d126d 0x2644d04cb79286)) (q (w 0x25160fa89449973 0x20b265dc1250a5d 0x20da65ec85f02ce 0x293265fc86902ce) (w 0x1b2445c4cc1824a 0x1d163a286c29987 0x1c82662c09910dd 0x93e1278cc78dae))) (q (q (w 0x3326156827d04cd 0xac4156805d1625 0xf7c35b83269627 0x160c28b85069997) (w 0x82c09683708b07 0x333e1ea82ac999b 0xed2668c2810ca9 0xed6115833906be)) (q (w 0x1172019c4570065 0x170c2f44cd39682 0x8c411582ac99ab 0x336621a85e899af) (w 0x30fa66dc5170a05 0x184266ec2b504b2 0x32c44344cdf992e 0x338e115821699c3)))) (q (q (q (w 0x26ea08cc11901ed 0x28142db4ce5806a 0x33a6105837099cf 0x33ae1d383ad03d1) (w 0x2812676c5db0d55 0x1adc6434cef8956 0x33c635d8264990f 0x33ce1ef80e51995)) (q (w 0x167a67ac5bd10a1 0xfd42124cf78a3a 0x120423e891a99f3 0x33ee1ee82b488fb) (w 0x7a41fa831907bd 0x33f615282d705ba 0x20267fc3d519ad 0x10bc2cf4d018962))) (q (q (w 0x34162da8d03885a 0x16c2683c3ad0851 0x2a2409b45b18b16 0x80c6184d098a7e) (w 0x1adc2e485e08407 0xb41594c318d76 0x1acc2e34d0b804e 0x11cc55d4d0d8c66)) (q (w 0x344635686af1a1f 0x147c2178abb0d61 0x16da689cd110d22 0xa8c1b44d15836e) (w 0xacc02f82669a2f 0x8c411581e319ae 0x346e2f6864c9a33 0x76c2db4d1d858a))))) (q (q (q (q (w 0x34862fd86529a3f 0x195a691c6070cad 0x2dcc3584d2585c2 0x349e23f857c96e7) (w 0xdbc05280a718e5 0x16ba694c2b306d2 0x1dd42e74d2b9a06 0x2cc4004845e8eeb)) (q (w 0x11cc3094d2d8a0e 0x34c635482391a5f 0x2342699c2490c35 0x1782468c47308da) (w 0x242814d358c06 0xdac62b4d3788ba 0x282a69cc00901ce 0x236269dc56b1492))) (q (q (w 0x16da46cc039006e 0xe7c5c24d3d83b2 0x11842548ad89a7f 0xe7c1b44d41953a) (w 0x16f446e87e89a87 0x35162748be891bb 0x351e435854f1021 0x19526a4c03118d5)) (q (w 0xe7c3584d4b8516 0x353e1cd84289a9b 0xcfc33980ed0651 0x354623f88b28ce7) (w 0xdaa6a9c33f06d1 0x2b3c29f8d558ce6 0x82c09c4d57873e 0x14f42378a9a9ab3)))) (q (q (q (w 0x195414581e89ab7 0x357e02f82ac9abb 0xca26b0cd4b0805 0x358e1b7836901ca) (w 0x16da6afcd5f0565 0x30446b14d658ace 0x8d411782b29823 0x35a665284c89acf)) (q (w 0x131a64fc42d193d 0x2e0a6b5c42d0932 0xebc5484b838372 0x14f423786b09adb) (w 0xebc1fc84249adf 0x35ce17581e89ae3 0x59c4134d7585e2 0x35e617781e89aef))) (q (q (w 0x16642da4d7b85d2 0x35fe2ce8d649afb 0x2b9a6c0c55b13ed 0x3ac2c14ae78a6e) (w 0x312e0e58c4a8b07 0x35c2624c1d51891 0x169455f41cb8396 0x31461fd8c50957f)) (q (w 0x2f9265dc5a91975 0x9646194be58b42 0x33a609a8ce89ae3 0x2b3252cc5a314b1) (w 0x16944834acd8b56 0x360e2b08b50920f 0x2e82579c1b915e5 0x1b1468e4ba18b52))))))) (q (q (q (q (q (q (w 0x35be2b08d6e9a3b 0x2c0a569c43115a5 0x168c3f54b038b42 0x2cde2d38b368fd7) (w 0x2c62524c42d1491 0x168c5524b198b52 0x2d362d08b4c954b 0x29a25f4c5a117d1)) (q (w 0x16a44be4a698b4a 0x2b762d48adc92fb 0x2bc2583c5a7160d 0x1b1c52b4af18d8e) (w 0x2b400380ae94af 0x4ec004813c815b 0x4ee2d08be6815f 0x321a09ec5611731))) (q (q (w 0x16945e64be78d7a 0x258e2d08962979b 0x2c6a643c5a11a89 0x1b243aa4b1b8b4e) (w 0x2cae0138b2a8eab 0x16ca6a2c20b16b9 0x16f42e84d858b16 0x362624784c69b0f)) (q (w 0x362e01885db18ad 0xab46af828104cd 0x363e1ca84229b1b 0x2b3a6c8cca50981) (w 0x28dc6954d939416 0x365e09c836a9b2b 0x36662d786b91a05 0x174a6cdc42d0c8d)))) (q (q (q (w 0x7ac1594d9d887a 0x1ea42e04d9f810a 0x18c631882b09b43 0x7a26d1c33b06d5) (w 0x369e1cd8da5872a 0x36a619480090429 0x22b26d5c33b1822 0x19f26d6c88b087a)) (q (w 0x117c2a04daf89ba 0x36ce6c686549b63 0x18426dac02706dd 0x8346884d9b9b36) (w 0x36e66b584609b6f 0xdba6ddc067098d 0x18b42e44dbd9b6e 0x17845a086129b7f))) (q (q (w 0x370e4fd85b49b83 0x371645685ed117d 0x17da6e3c71903f5 0x8a46084b3f967e) (w 0x372e1148d629b93 0x110c6e6c43b1235 0x374605389b69b9f 0x374e356833f06d5)) (q (w 0x17a26eac3950e29 0x11fc2bf4cd399a6 0x376623f861e9baf 0x376e32884b315b5) (w 0xee2667cccf12b9 0x38c0c04ddd935a 0x357c01380aa9bbf 0x9641564de18566))))) (q (q (q (q (w 0x379610083689bc7 0x10a6f3c3e112b9 0x12cc0414de988ee 0x37b605180c69bd7) (w 0x13046f7c5850b5d 0x37ce1758d3e9be3 0x38c678ccf107bd 0x1aec2e44df58016)) (q (w 0x277e17889de9bef 0x16ba6fcc13106d5 0x182432b4dfb9346 0x37fe2ce8a049bfb) (w 0xa3a700c22f1821 0x13643af407f80fe 0x380e1068dc0851f 0x2e12702c31303d1))) (q (q (w 0x14643484b8585ae 0x3826377874c9c0f 0x16ba081c1030699 0xb742114e0b9416) (w 0x45c5f24e0d875a 0x38462de8aa89c1f 0x2c9a709c5231701 0x2eb43074b278b7a)) (q (w 0x385615284c6975b 0x1ac234dc5ed0d35 0xb9c1584e178aba 0xfe40bc83de9c33) (w 0x3876017836e9c37 0xb41038e0506d5 0x388629c81389c3f 0x2f92711c4cd0ecd)))) (q (q (q (w 0xa46da4e258a9e 0x15742b781389b6b 0xc7c18986909c4f 0x38ae10582b49c53) (w 0xdaa716c6430ca9 0x38be18e83df01c6 0x195a6e3c6e91b8d 0x366c32b4e318546)) (q (w 0x38ce099836a9b37 0x36ea71ac20d06d1 0x8247024e3780be 0x195271cc36b06de) (w 0x301c6a64e3b85e2 0x195a71fc6071c7b 0x390e1788e418bfe 0x2c4a722c2dd18b1))) (q (q (w 0x3014358417f82fe 0xeb43018e478d5a 0x16cc11981949c93 0x10a20cac1d90852) (w 0xd62725c3ab03b2 0xe840f44e4d860e 0x1de425e4e4f8732 0x7d44254e5191ee)) (q (w 0xc541b44e539102 0x395e0b388309cab 0x1b8c72cc1b1120e 0x9243dc89089cb7) (w 0x39762fd8b5a8f73 0x226272fc72d1211 0x5d472b4e618b7a 0x398e23f87629caf)))))) (q (q (q (q (q (w 0x1fa732c4190ca5 0x45440b407f84d2 0x7d43704269824a 0x211c12488528dc3) (w 0x39a6085853e9ccf 0x202735c2eb0ca9 0x2060d0819b00ae 0x3522736c41f0b69)) (q (w 0x99c1584d49800e 0x20a2737c0070052 0x39bc10b4e7182d2 0x204408b88609ce7) (w 0x203c08b884c9ceb 0x45440d426984d2 0x39b432b4e7783ea 0xa7447d89069cdb))) (q (q (w 0x22c0fa89949cf3 0x20443fb8865022a 0x92404588029cf7 0x39fe2a78a689cfb) (w 0x1b0a740c08b1cf1 0x7d44554c8f991e 0x397c3614e8390b2 0x1d76252875c9cbf)) (q (w 0xd6a4b6c5ab12d9 0x12463c4e85824a 0x1082743c29f0536 0x59c5c14e8986e6) (w 0x3a3616284149d17 0x3a3e1be81c10825 0x3a4610e833503c1 0x4be095812f0019)))) (q (q (q (w 0x1c1d48399026d 0x147c3474e938016 0x322e2748c8a9d2b 0x329a74bc1670f45) (w 0x21da02ac05f00aa 0x22923f9c9e70fe6 0xa7c484885303ea 0x214c359885693cf)) (q (w 0x329e0e0881a90af 0x109a4c3c37f130d 0x39429f4e9985c6 0x3a7617484269d37) (w 0x15f2506c1e71419 0x1bfc37949299252 0x5d404581b08de7 0x3a061248e809d3f))) (q (q (w 0x358a750c7431221 0x540ff4ea38cb6 0x7f2752c29b053a 0x359c6e04ea78032) (w 0x1c447524d678bc2 0x124453c4ea58da6 0x3aa605089a494f3 0x10824c8c09b1321)) (q (w 0x1eec30d4eab87c2 0x3abe05282b09d5b 0x1b2a609c4911825 0x17ec3564eb182e2) (w 0x3ad62b786ae9d67 0x1b0a69ac2051a69 0x17c42e84bf797ee 0x104c3c78abe8be3))))) (q (q (q (q (w 0xa462b86568f1f 0x260275bc2ad0562 0x16da247c937091e 0x15145be4c4f989e) (w 0x3aee0f5835c9d73 0x3af644984d50ff9 0xaca75fc40103d1 0x16645a44ec1810a)) (q (w 0x3b160f582aa9d87 0x1092763c3ff1d7d 0x24b40da4ec983a6 0xe9c3574ecb879a) (w 0x17f432b4ecd8d16 0x3b4609086ca9d9f 0x3b4e19d833912b9 0x26fa76ac5670b71))) (q (q (w 0xd1c0ac81570046 0x1e4452c40238682 0x3b5e0148c56937f 0x1a1a6fecdfd0865) (w 0x214158450d8a1a 0x3b6630286568d0f 0x1e8a290c5210341 0xe945484edb860e)) (q (w 0x1a6e362869a9523 0x17442ea84690bf1 0x3b7e25784329dbb 0x1962770c6551346) (w 0x2d4c21940cd819a 0x3ac60b68eb09dc7 0x4747684ee58da6 0x3b9e2cb8a0a9da3)))) (q (q (q (w 0x2c32774c5b70b6a 0x282c2db4eeb85d6 0x3bbe1d384249ddb 0x3bb23a2c2490e89) (w 0x3bce2da8ef18b3a 0x1436332850d0cd1 0x1b6c38687d10b7e 0x144c342470d8da6)) (q (w 0x25404886d68d0b 0x193423585f69deb 0x3b822fbc27504f2 0x2647654ef78a3a) (w 0x3bee1d78eb49df3 0x195277ec8fb0539 0x190c5b04eff85ce 0xf225b0c6550cae))) (q (q (w 0x342c6394f018492 0x83463d83691abe 0x3c1604587fc9e07 0x3c1e688833f1a25) (w 0x19a2481c9030795 0x30a430d4f098b7a 0x99c1564f0b8782 0x8e45564f0d9abe)) (q (w 0x3c3e0f585d2955b 0x1f82597cb2f0c79 0x277430f4f11858a 0x3b72789c5bd0fca) (w 0xd041b44f158f6e 0x16645744f178676 0x2b1477085b69e33 0x2644834ee18b6a))))))))) (q (q (q (q (q (q (q (q (w 0x3c760e88ef29e37 0x358a4edc47f13b5 0x29247054f1f8402 0x3c8650585b29c17) (w 0x16d2791c0991cf1 0x27344844f2583ae 0x8c1b349cd8492 0x2a8a011c33b03ca)) (q (w 0x3c9e1cf85fb05ca 0xc42794c37f104d 0x2345d043119482 0xfec1fe81e89483) (w 0x26ae4d588b69e57 0x5de36886f902ed 0x1be60d988fb0541 0x211247dc0a70565))) (q (q (w 0x7ac14b8f2d8566 0xc42797c2b7010a 0xb3420b431181b2 0x49449f87609e63) (w 0xfc670483f09e67 0x1b4a490c08b1241 0x25c0bb4e0986ea 0xa0c69041778126)) (q (w 0x29c15a4f358516 0x248616189209e6f 0x257279cc1690fe1 0x22c3f84f3b98ba) (w 0x11de23b80409e7b 0x1aba79fc5231c51 0xb641584c019802 0x203a7a1c2551e83)))) (q (q (q (w 0x204a407c9cf1836 0x9a24e7c9cf13d2 0x2640d949e98a52 0xaca7a2c1171837) (w 0x2f927a3c2df0402 0x12842424f499276 0xbb417981e8890b 0x3d2e303865085e7)) (q (w 0x125e0338629092d 0x22727a6c527020d 0x1ef27a7c83702d2 0x31941b74f518d96) (w 0x3d4e1b986b098cb 0x3d5665c8cbd0ee5 0x2684361810b18c9 0x21fc0b5882c98cb))) (q (q (w 0x3d661048d629eaf 0x105c0f5837306dd 0x17ec3584f5b853e 0x2234092884e9ebb) (w 0x3d864a78c5e9ebf 0x4b405082110065 0x381455140338076 0x1c00481809ec7)) (q (w 0x3d367a6815e8303 0x3d960038009030d 0x57a7b3c07b0331 0xb0c7404f698082) (w 0x3db61178d629ed7 0x37e2093c6f1024d 0x261a378c397062e 0x3c427b7c6c7058a))))) (q (q (q (q (w 0x38a43574f118d92 0x15f457f857a9ee3 0xea434586ae95ff 0x3dd60fa8d9c9ee7) (w 0x20ea7bbc3a903d1 0xec40f44f299e52 0x13a433443b18752 0x19fc6454f79860e)) (q (w 0x3df63458eb29ef7 0x2e2a7bfc68b0d59 0x7ac66c4b8b86e6 0x14bc6e6853099b3) (w 0x2ade1248ab69b9b 0x2f92329c28b0ca5 0x7a25c4c4e91712 0x7d46c34f8184f6))) (q (q (w 0x3e1604c88829f07 0x200a7c3c1670361 0x1fea7c4c8671d3e 0x9244574f8b9d3e) (w 0x241c4364f8d90d2 0x7940f382f89f1f 0x3e4e0ea8b3a9f23 0x21a27cac09910bd)) (q (w 0xb1c3fd4c899912 0x59c5664f97910a 0x35de6bb88469f33 0x22e47cdc4d51015) (w 0x1fc27cfc88b1f3b 0xb1c7d0c7f702ce 0x3e2444d4fa3997e 0x3a761fb8e9c9f13)))) (q (q (q (w 0x109417482ef1b49 0x3c6c3ff4fa5884e 0x5d44354fa78fee 0x22c3fb4fa99142) (w 0x3eb665989a09f57 0x3ebe40a8cbd1479 0x1fba7d8c2e903d1 0x3ece0d88a3d0116)) (q (w 0x3ed617781cf1a0d 0x8a411a8b551c79 0x317a7dbc39b03ca 0x3ee641e888b0132) (w 0x209444b8af31079 0x249e1cd892695e7 0x20aa7ddcf171ac5 0x1e446934fbd98be))) (q (q (w 0x14940824fbf8362 0x4e27e0c197033a 0x2a8c1b4836b0422 0x3f160e78a309f87) (w 0x6cc0d780991979 0x4cc5ca800c9f8f 0x2e5657d8a6308a6 0x228a7e4cf8f1145)) (q (w 0x3f364368fcb82ea 0x3f3e1758d4b16b1 0x2b5c47284ab0ca9 0x3f4e59c84249fa3) (w 0x13227e2cfc5039e 0x1cc0634fd5813a 0x3f665ed85409faf 0x239a0e7c1cf1899)))))) (q (q (q (q (q (w 0x298c2298bbd0cea 0x5d43fb4bbd8d66 0x6cc0d7808b0ffe 0x3f6e09a800c989b) (w 0xffc6c74fdd8266 0x3f8604e89f49fbf 0x3f8e1cf8dd31c79 0x21fa7f2c6450969)) (q (w 0x195a7c5c85f1f16 0x114c7ec4fe799be 0x21b412488b29fb3 0x2d4460988e49fd3) (w 0x114c5ed88e7158e 0x271c6424bdb9b82 0x3d62609cb5d1936 0x37cc7b14c9b83ca))) (q (q (w 0x8246084f59873e 0xe6c178842303ca 0xe6c0f28e3e9ec7 0x380670086569c7f) (w 0x2cc27f5c3d30845 0x2b1e2298ac70a32 0x2647ca817510fd 0x3fbe0d981af1fdb)) (q (w 0xda455182290845 0x19542558ad89fe3 0x2e5627d8b949fe7 0x3afa7face3f1eb1) (w 0x14e451a4ebf9896 0x19bc3564ff7805e 0x3fee0b488629ff3 0x4a451f4ffd9052)))) (q (q (q (w 0x3ffe2fd8d4c947f 0x40067c8834916b1 0x14fc0ac851b020d 0x358a083c1311bf2) (w 0xcec55150039a26 0x401e0188214a00b 0x402658f8dcb0851 0x358a805c08b1f0d)) (q (w 0x65a6d4caa31b52 0x108a806c05900c6 0x20c2807c2eb1a96 0xf3a808ca5d1192) (w 0x9240d4810b136a 0x31924dace592022 0x8d42f050138116 0x245414e50158412))) (q (q (w 0x405e1fa8422922b 0x10a41fa83f71af1 0x78c4e84d79884a 0x4066249800c93a3) (w 0x405280dc4910019 0x194c213501d8cee 0x10044ba465385d6 0x37a611d8de892eb)) (q (w 0x1fca6f5c28d1bd5 0xd3c4f447f38522 0x374e1cc8dd293d3 0x39226fac0e51be9) (w 0xeac0ca4e4983ca 0x23d636488f4832b 0x346a793c6071e4d 0xd046d14d1b8d8a))))) (q (q (q (q (w 0x33062d48cc09b47 0x8a627c1c9189d 0x169c7a240238682 0x16a62d48a6a8b4f) (w 0x35e2490c1c31241 0x77c2fb4a6b83aa 0x17de2d58cb883bf 0x394265cc39f1c79)) (q (w 0x16ac3834d798b46 0x2e262d08b888e0f 0x349a2d0c5a11b99 0x3b469c4d278b46) (w 0x37362d28e9e9a73 0x2bfa4c3c6c7130d 0xfd46e445a38b46 0x2bfe2128429163e))) (q (q (w 0x2cae595802b18e1 0x992638c28103d1 0xbbc6a74dc984f6 0x7941cd8f6c9a9f) (w 0x2c944124e3d99be 0x2c92728c80b0116 0x2c963f8880d0116 0x21b474fc6bd1145)) (q (w 0x3ecc592816702d2 0x2c9644b86c30e12 0x6dc0e981db03b2 0x20242a787ee9e8b) (w 0x3ece2a788249edb 0x16ba80fc11714b9 0x17ec4e550219e7e 0x3e3416388029397)))) (q (q (q (w 0x24ac1e690238492 0x2c7a812c3e10e02 0x2b142b950279936 0x40ae68290298b6e) (w 0x20f2816cd4710c1 0x11cc814502f82d6 0x40c614585b70cb2 0x237a70dc31d1c35)) (q (w 0x2c7441250339b8a 0x3f040b088971016 0x16d4562859f1c36 0x253c2128395145a) (w 0x2bcc4514b1d91ee 0x166c29085b295e7 0xa1413d8b1c8a43 0x109c1cd829105f2))) (q (q (w 0x109c7d88f45084a 0x3d1421283950736 0x1ffc0df88188b37 0x3ec60df87f0963b) (w 0x2bce47b894f15e5 0x317a2cdc59b07f2 0x20f404590358376 0x253c81bc80b1146)) (q (w 0xfe481dc8f72073 0x29ac7a2859b165a 0x2b522cdc59b073a 0x209443688a3022e) (w 0x6fc6e64a6b9016 0x205c3fe8861111a 0xe540f482e914d6 0x3d1421284270736))))))) (q (q (q (q (q (q (w 0x1ff647b894f0b36 0x7a2430c2912011 0x10044308a6b8736 0x3d142cd8af307fe) (w 0x3b1c81548618ffa 0x3d143fe88611a9e 0x2c7c7c88dca8ffb 0x3d141ce84290522)) (q (w 0x290a430c59b0ffa 0x162c6074b2d8b16 0x13a4436883d1e4a 0x312c0f44dcb9146) (w 0x1f944af8dcb1b9b 0xa0c4308d4f112e 0x3d141ce84250852 0x166e45e859b0ffa))) (q (q (w 0x166a3fec1b91079 0x6e441b48618d7a 0x40264fb85b49b97 0x394281ec1950ada) (w 0x225c4058825037e 0x20f43fe8a5c9ca3 0x7a408b83ff207f 0xa0c44b882510da)) (q (w 0x407a820c8f7129e 0x2094436883d0ffa 0x10a453581cf112e 0x253c7d290411452) (w 0x39446a7886111ee 0x6e452e48619e8a 0xa0c81e82f89ca3 0x40f61ce84250852)))) (q (q (q (w 0x410679285971ac9 0x21842cd8291207a 0xbac6d2459b9e8a 0x249c430c425084e) (w 0x297c0dc8fb0a07b 0x249c7638b251f63 0x40f42cd82f51e8a 0x29aa592cf450b36)) (q (w 0x2c9451484292062 0x29ae2cd8f45207a 0x1040af9009206d 0x100c1a38023025a) (w 0x23dc4a789231f26 0x249c214828318b6 0x166c535839d084a 0x10a41418dcd1e8a))) (q (q (w 0x249c535839d084a 0x7a20afcf450b36 0x166e14183f51f6e 0x29ae0f282351971) (w 0x312592cfc50805 0x290c2588ad30162 0x37a47e1800b1b26 0x176c1cf88c30d5a)) (q (w 0x3c5c55186ad0422 0x2c7c592833b0692 0x2ea42cd82830522 0x3d141cf842914d6) (w 0x3c9c35640b182be 0x2c961cf833b0692 0x2c9465c85fb1b51 0x10a42cd8a6b0162))))) (q (q (q (q (w 0xa440af839f1752 0x10f444c40b19e8a 0x39620afc53117ca 0x28ba65cc8f7129e) (w 0x2fbc8144a2f9e8a 0x22c4054bef8b6e 0x1fa449a89091b9b 0xba4359886d1166)) (q (w 0x109435b82b71b4a 0x2c45178f45084e 0x2fbe5168bee945f 0x2c46f4c6b710d9) (w 0x1b0c7f48bf09f27 0x1adc15b83e11f26 0x1acc0588a2f0832 0x1ad48154f938162))) (q (q (w 0xe6c0f48401073a 0x3d147c984291452 0x2982058c0b1145e 0x4e24f1c5b713c6) (w 0xf4407282ab1b6a 0x2114100836906de 0x79472581d30806 0x2c44ac842303c6)) (q (w 0x5a40d64a2f8736 0x25561008954835b 0xdaa7a2c31d0019 0x345c71783691ab2) (w 0x145e74d179c0a 0xb5c20f8d16979f 0x223c2a7881a9ab3 0x40cc7d988969f27)))) (q (q (q (w 0x108c1b98fb39172 0x7644228a2f1ab2 0x2e1468b4d598162 0x9543434d178846) (w 0x345c20f8da51342 0x356444a8823022e 0x28bc0db80b1108a 0x59c51e468783b2)) (q (w 0x356644b88251a2f 0x21b447b894f107a 0x74c0db86871f6f 0x380c422468783b2) (w 0x4e27e2c5c91f87 0x31ec1b48db501ca 0x18b44c282ad083e 0x3f14422820d1c06))) (q (q (w 0x28bc05881d90d0e 0x83478b8c108d0f 0x3ede62e8fb69f8b 0x3eda804cf031089) (w 0x28bc34381d303b2 0x36b446e4687836e 0x1952517c8b3115a 0x1d4432b4d9b9b36)) (q (w 0x17405584990982 0xd7c35e864307be 0xac435d86550416 0x363c0f48255055a) (w 0xb940ed89df12ba 0x2ac3ec84c0a057 0xf441b38d0b047a 0x195c1568d5f0c12)))))) (q (q (q (q (q (w 0x3f144aa8201133a 0x76c815841b18ba 0x268c6f8423d85ca 0xd9e32b87db0ea2) (w 0xd9c45e8a2f112d 0x83432186410d7e 0x7a44c581eb0caa 0x8f417289df1b1e)) (q (w 0xd9e34380b1108a 0x2ac2608ca50cad 0xacc6af86291b6a 0x268c69543d1855a) (w 0x195c3a88611146e 0x36b4046897c8c13 0x225c40588251116 0x365a4aac54f0c53))) (q (q (w 0x189c15880ab0016 0x3b4c1e8820b0c12 0x195414584031b36 0xd9c20d8fc513a6) (w 0x76c42282e5047a 0x2c434381d303b2 0x25ec1ca8424847b 0xd9e16b82dd03d2)) (q (w 0x10921e8c0b11089 0xf4416e8c5d1baa 0xfdc6d343d1847a 0xf44304c4270852) (w 0x6fc52f43d1847a 0xb74171880b1f6e 0x2c44228dd5084a 0x37542128ec7047a)))) (q (q (q (w 0x8f4058884505ba 0x2e3c2b689fa8d0f 0x135444585b50b6e 0x2945d7498b9016) (w 0x32fc0dd8772945f 0x42c4c58837100a 0xb5c17184030046 0xb7475f839d084a)) (q (w 0x2c41e8884506ce 0x8f4343839d084a 0xf4681988b88047 0xe741b98fb3117d) (w 0x1a1e11e80230852 0x380c1068dbf0559 0x8c214839b0d0e 0x8e11e80b1108a))) (q (q (w 0x21141728a2903d1 0x8c5e28687924e 0x2bca011c0b1047a 0x8c0e9823d8d6a) (w 0x407c419498b83b2 0x297e44788651036 0x8a572cae503d1 0x2b0c39f423d847a)) (q (w 0xb7416b8b3895e7 0x2b92695c429084a 0x34ac1ca839b1baa 0x262c0588845047a) (w 0x252e200894a847b 0x3322572cdcb103d 0xd9c10684271abe 0x30dc2178f689993))))) (q (q (q (q (w 0x333433e86b50a06 0xd2418b8347147e 0x10a417182dd084a 0xe742148957073a) (w 0x262c66485c5047a 0x2c435b88450d66 0x352c6cd40238046 0xb944ae89d30163)) (q (w 0x366c1178f0c847b 0x74c4ba43478cae 0x8f420083469317 0x1adc42282e512ba) (w 0x404c4054ccd8d66 0xda2695c1b703b6 0x34ac4224acb9596 0x20926a5c2b7083e))) (q (q (w 0x353c57f4da78ffa 0x10941fb83f503d2 0x2b0c1e84aff9a96 0x22826dfc3731a96) (w 0x317c2da85b71b02 0x71447b808b129e 0x208c41d8fa51012 0x352c57f84191b7e)) (q (w 0x1f742194aff8046 0x2bfc2db85550ab6 0x2bfe0118d4b108a 0xdaa6dfc2c71015) (w 0x36fc45c4dcb97da 0x1c2a695cd2b03b6 0x135c55485d1003a 0x16f42a9855109aa)))) (q (q (q (w 0x22b44128dc51016 0x1f9c4f988bd1166 0x14a40ed83d11172 0x8c69588bf06e6) (w 0x1aec4228aff0c12 0x135440045518d6e 0x6dc53982aa8aa7 0x4d4006842904b6)) (q (w 0xc7418987150216 0x17440f5836906de 0x22cc4568dc50b7a 0x1f9c4f988bd1172) (w 0x2c42304c5510046 0x16f42e781b3086a 0x22b46e281b7010a 0xac445e88b91166))) (q (q (w 0xfdc12a82d7084e 0x8c1e8854503d2 0x27cc36187090aa2 0xe6c1ca83730fce) (w 0x1aec35b88bf0c12 0x10a469588448aa3 0x41e2af81068c13 0xe7453b86091a96)) (q (w 0x7a2539c0230aa2 0xc4c5398b850402 0xe746fc813106de 0x36a22a8c0230aa2) (w 0x4012539cd630452 0x352c2128a7303ca 0x1a0438546098c12 0x174431b84d9002a)))))))) (q (q (q (q (q (q (q (w 0x13544d086651552 0x371440585bd1a36 0x42c45e88b3115a 0x27cc37387c70a52) (w 0x1f2c45c81b70fce 0x37146c344d98fca 0x1c2e45e88b3115a 0x22e426c8b5d03d6)) (q (w 0xadc01182fd062a 0x1f9c4f9871505c6 0x1dbc22244d98aa2 0x22460f85d108d2) (w 0x21a42de88dd14ce 0x22d445788a7100a 0x1dcc4d087e713e6 0x42c0f5870b14cf))) (q (q (w 0x6dc26c836b06d2 0x27cc30482e30a52 0x13662a880230fce 0x22ca385cae514cd) (w 0x17b42e888bd0b7a 0xdac0f5810b0e16 0xcec1ff8f17115a 0x1f9c4f984d9084a)) (q (w 0x182417185290e2a 0x136645f80230aa2 0xd940768b290ba5 0xcec6b1832903d6) (w 0x1f9c4f98acb0e17 0x22cc4568dc50b7a 0x154421188bd1172 0xcec5484a678046)))) (q (q (q (w 0xb5c26c8df903d2 0x8c3048a6705ba 0x74c2db44d98aa2 0x299e0858e508c13) (w 0x182421a883d0a82 0x209443685bd1552 0xe7401188bd1166 0x1f9c4f986c30e12)) (q (w 0xdcc2a883d10a8a 0x22fc45688b909b2 0x29de1ff8ec889b3 0x74c085903f1049) (w 0x7ac212836f03b2 0x1cb45f8829b07c2 0x76c4054acb8e12 0xadc163842915cb))) (q (q (w 0x21b47f48acb15ff 0x42c56a4acb8d86 0x202c1b588a3104a 0xb8c18b86b50de2) (w 0x3a5a378c86d0e2a 0x240a56acdf905fa 0x2b544128e5102ce 0x240e36186e50e12)) (q (w 0x240c56ac1d31079 0x1bc4214842307c2 0x2114361870910da 0x13642a880231596) (w 0x240e1248bf08de3 0x22b2378c6f11171 0x1bc420f837315e6 0xa3e26b828e9597))))) (q (q (q (q (w 0x222c4d789490019 0x40dc042808d108a 0x76c0e98fc91016 0x2ec435a85b7036e) (w 0x1b0c39f87090a8a 0x13642a8802303d2 0x1bc41cd839506e6 0x22fc45c88ad1596)) (q (w 0x136670a8d0c89af 0x100a378cf9114e5 0x1c2c55181e503c6 0x27cc0ed86f10846) (w 0x942378c8ad0fce 0xbf43d183cf07d6 0x43436b836b0e42 0x394404380890216))) (q (q (w 0x1c240ec8fc9104a 0x5ac0db86c30dca 0x2b94436883d1146 0x185437882910d72) (w 0xdac53388248de3 0x1bc4212870b1bf2 0x1b0c3f3870913e6 0x1bc643688ad107a)) (q (w 0x1bc2385c1db1f35 0x8c45c8dc50d66 0xac2378c4d70aa2 0x214045884504b2) (w 0x76c40581670362 0x1c242db81b7083e 0x7a481986c30a8a 0x154445c886d107a)))) (q (q (q (w 0xe6c1ca837309ae 0x79478f46f18de2 0x100416b84229293 0xffc4a98a7294cf) (w 0x74c21284290802 0x1a842a2860892a7 0x1b9c3ea895306e6 0x1bc42a888b91b8a)) (q (w 0x135e45f84d70d66 0x32047ec822f17b5 0x1c2c4454551971a 0x135c35d85c90aa2) (w 0x1af47a746f18046 0x1b0c3848acd12a7 0x1bc444281db100a 0x1aec2e48551036e))) (q (q (w 0x1302378c02309ae 0x18ae22985510c56 0x222c40581670e0d 0x17242a8886d107a) (w 0x3e2c26a8fa694e7 0x1ae431586c30e12 0x8c42281db14e6 0x2b2e37881b709ae)) (q (w 0x31ea579c39b1935 0xab4042841f17da 0x380c2e4862d130a 0x2bcc0db8acb041a) (w 0x1bc645c84d70de2 0x2452565c1670795 0x76c40582c70116 0x21b441e8fe902ce)))))) (q (q (q (q (q (w 0x1acc0db88451172 0x3702588c6f10d6e 0xda4781867705ba 0x3f741b84b29841a) (w 0x107c7018d5f0cee 0x2c441068b290736 0x1bc626b80230de2 0x38e42f285390b6d)) (q (w 0xa0c58f8209046a 0x10a46bd84250852 0x1aec2e4842507ea 0x1796378802309ae) (w 0x20447ca81b918c9 0x3e1414f4b119052 0x2c44361872d1206 0x240e42285c90aa2))) (q (q (w 0x2c4680c8fe11fb9 0xa7c5edc0991115 0x240c58886c30e5a 0xcec6d18df91c66) (w 0x3eec20181eb0422 0xa0c2f29027108a 0x109421483e1056e 0x179637884d70046)) (q (w 0x1aec2e485511f3d 0x7a2481c02309ae 0xe5437889031d3a 0x29ca481c5e50736) (w 0x2bf45fb4a739f62 0x3fa40f4816705d2 0x135c539886d107a 0xe6c1ce83950de2)))) (q (q (q (w 0x240c42280230bca 0x2b4c1b18a1294e7 0x32e2509c4530bce 0x222c41281b90132) (w 0x184c509886d107a 0x211453986b91a0a 0x17941ce839b1206 0x179637884d70046)) (q (w 0x290c2db8ad319ed 0x59c77c490388a6 0x21b441e8fe91116 0xdac35a810b1206) (w 0xa0c20183171f22 0x1acc212842907c2 0xd8c5de4903908a 0x284e2298b950bce))) (q (q (w 0x42c1b886771b81 0x409472c4a739f5a 0xadc6448fa3084e 0x32c40f58e5a95fb) (w 0x3ec457e88b914e6 0x1b743804a739966 0xba43fe8fb9084e 0x7a441288a302ce)) (q (w 0x29cc436883d1fd2 0x2d3c3098a130d6a 0x240c1ca839d0736 0x179435986b7108a) (w 0x179637884d70046 0xab41ea827d1365 0x8341b38429084e 0x179626b86f10bca))))) (q (q (q (q (w 0x14842838afb0019 0x386c7e0817d02f6 0x295417c828504f6 0x1094213839b072a) (w 0x7a217cc3f903a6 0xe541cd82f9039e 0x1adc1fc81d3084a 0xbe62f284d70046)) (q (w 0x397a290c1d30bc9 0x22cc436880b058e 0x17242a88cb31172 0x135c17c88450046) (w 0x1bc60ba87068dbb 0x209440588a3037e 0x1ae4315886d1116 0x1484813839d0dba))) (q (q (w 0x18ae17c802309ae 0x2bcc36ecda51fa5 0x73c17c84d70a42 0x39e2315c5e50c56) (w 0x209440588a3037e 0x2aaa481c86d1fd2 0x10a458f8209203a 0x184c2168ad694ab)) (q (w 0x184e3598b951426 0xe7440582c71205 0xe6c30986b51966 0x135c359802314aa) (w 0xadc7404613908a 0x227420081bf084e 0x22bc0f4881f100a 0xe6c35a861310d2)))) (q (q (q (w 0x211452a8395073a 0x3f4a309c4d70d66 0x353c0e78da5039e 0xbe4290862b0c26) (w 0xb7478141cf8bca 0x74c1b342f98736 0x17942e4862d055a 0x135c10682f91c06)) (q (w 0x357c7ee4367839e 0x2ca41b88cc9083e 0xd9c2e186770d6e 0x73c10682f91c06) (w 0x41a0e7c4d70046 0x38044ef4107873a 0xdc21b3c1e505e2 0x1af481b439d9a92))) (q (q (w 0x74c42288f7129e 0x148608585f689af 0x109226bc1db09ad 0x2c8c2e1cda518b6) (w 0x135c309c9270bcb 0x402c405462b839e 0x74c0ed886d107a 0x6dc42288f7129e)) (q (w 0xe5462949038c56 0x38f459a880a93bf 0x1ff40d8810b0116 0x20f441281671ca2) (w 0x73c47b894f10da 0x240c3158845020e 0xffc6d44a138046 0x25d43158da5084a))))))) (q (q (q (q (q (q (w 0x73c48189271426 0x2144b38cb28c57 0x21b47c3883c9207 0x240c509c8f7129e) (w 0x18ac01181b703b6 0x135e0e984d7108a 0x284a2f2cf630bc9 0x179408389031f62)) (q (w 0x195414689b29427 0xbd4767842914c2 0x41c509828d9666 0x18ac26b8f630bca) (w 0x3bda2f2c1cf0046 0x284e2db85b505ea 0x25d436e4a559206 0x135c7b185e50dbb))) (q (q (w 0x3b8a26bc1cf0c56 0x179635c85950b2e 0x274226bc4d71089 0x317a315c1e50736) (w 0x218c41487f70116 0x25d44d489b492eb 0x3e24626810b19be 0x23dc361894f0dca)) (q (w 0x18ac0ed81b70046 0x211435986b5039e 0x25d60e984d70d6e 0x10a432a828b1365) (w 0x211481d8b3305ea 0x73c35b89750d6a 0x25d449386dd09ae 0xc0ff4975839e)))) (q (q (q (w 0x86c374890f0e32 0xf341508275065e 0xe1248909156e 0x24d472b88a31166) (w 0x396438087051256 0x76c48181ff90da 0x21142e5865b069e 0xa487c6b3036e)) (q (w 0x1c04382892b126a 0x243e0e9890e8007 0xa344818fb103fd 0x172c32d834f020e) (w 0x243c42286b31c86 0x5d400141078d6a 0x243c36e81068007 0x25d435b8e430d6a))) (q (q (w 0x41e0e7802309ae 0x106c62e83d31bc9 0x7fe0e781072056 0x73c0ff8b230d0d) (w 0x195a0ffc1070522 0xa366c683631c7a 0x8f61728655047a 0x3b4c1ca80851b95)) (q (w 0x2c3431381e90562 0xb943158655047a 0x7fc01181cf020e 0xa34533423d836e) (w 0xa36172834718de 0x7a226bc39b1291 0x8f414686411fbe 0x8c0ff84d70caa))))) (q (q (q (q (w 0x7fe0e7810705ca 0x19540ff8bc30d0d 0x73c08382e50522 0x36341b18fe683ff) (w 0x33341a3839b18de 0x8c0ff86b30d6e 0x73c08382e50522 0x7fe63886548047)) (q (w 0xab417c8f03072a 0x41c1728023041a 0x2bdc5514023839e 0xf8411f83c8820f) (w 0x6b60d68e24839f 0x361a11ec2dd0851 0x7ac61f428d83d6 0x135e18e8e3285f3))) (q (q (w 0xda478183130e29 0x8046af46dd841a 0x25d61908e32921f 0x13223aac3910ea9) (w 0x4cc51149a99b72 0x3b45ae49b5863a 0x2745d749d186e2 0x29ce33c837094c3)) (q (w 0x2aae42f88f910fd 0x21ba55bc1c9032d 0x2bce43a88711bae 0x67a57bc0a50d99) (w 0x10f444345278a4e 0x10bc28a8db095fb 0x13a47844b118a0e 0x14c457e88a89653)))) (q (q (q (w 0x2c4463b48a997ca 0x2c461c78f3095fb 0x280a487c2e1121d 0x2b64260842d0956) (w 0xb8410082ac9667 0x25fe4bf8c84969f 0x2cca5cac3e70799 0x16f46ec4baf886a)) (q (w 0x17225e1c86f177b 0x12245054bed946e 0x16942d5887e97e3 0x319611882fa98a7) (w 0x31de10580a7187d 0x20522d5c5ab1115 0x161c5454c858382 0x16ac0c28135140e))) (q (q (w 0x32c62e485e88b0f 0x281a65cc5871301 0x29ce65c813514e6 0x324a2d2c5a51145) (w 0x15045038a730052 0x141c65c813508aa 0x314c63f8009140e 0x161e65c81350b0e)) (q (w 0x2463f8507140d 0x29ce0048b2a940f 0x19ec2f38d3106d9 0x14e42604b2b9902) (w 0x2a7e3448a9e98a7 0x1a4a63fc6b50b49 0x25d433e855d0aaa 0x2e042798a9a8aab)))))) (q (q (q (q (q (w 0x25d62ad8b988d27 0x3436080e911c5 0x16243d5805d0faa 0x130421a85351552) (w 0x16f424484c718a6 0x161c45988bd140a 0x27dc45f85450d72 0x31fc45688b90ab6)) (q (w 0x112c21946c1830a 0x165c2ca85810a7a 0x1b04471c5af0f57 0x382c360c5ab030a) (w 0x285a5ccc6c11542 0x14f265cca0b1b22 0x161465c855d191a 0x2e642cb85950b02))) (q (q (w 0x2e663608c7f0b0e 0x285c2d785811ab5 0x24dc65a8693085e 0x1a4e63f86c11732) (w 0x1b0615b82b113c9 0x2d2a349c6930b49 0x29245058b8f091e 0x2b6c6528df11302)) (q (w 0x161c4c08a490d72 0xa9c1a3448f8d26 0x340748a2306e2 0x14d43218bd100ba) (w 0x13042638c531406 0x156c3ed87d90b2e 0x123c34985870aba 0x123c47186b90d7a)))) (q (q (q (w 0xd1e0cf81dc81d3 0x2740f482ed1fad 0x16ac07485a4891f 0x14142488c6681d3) (w 0x172448e80a90016 0x238e5eb800c8d27 0x17240068fdd15f1 0x3f440608bfa926f)) (q (w 0x16d4640820d1303 0x12245c3893711ce 0x15742ad8a0513f6 0x114c264806111c6) (w 0x614074858711ca 0x161e1c888f481d3 0x326a074c0e90b55 0x12245024937955a))) (q (q (w 0x22fc0d58824955b 0x58445e886d10b6 0x6dc35e80e90b12 0x16ac26380850b6a) (w 0x16ac55684c10a6a 0x3a60c2855f0aba 0x16ba0d5c0e30b11 0x122c50240e981d2)) (q (w 0x280c31f8a04955b 0x16bc2ad8aad11ca 0x2ab439788e295b7 0x1692556c8e50926) (w 0x53409b40e981d2 0x3a635a80e895f3 0x16ec1ad873b0c31 0x3a42d2473b83d6))))) (q (q (q (q (w 0x239424988e281d3 0x36040744b4b8e5e 0x61407485ab0f56 0x23942548ad681d3) (w 0x3a607485a4830b 0x9822d2ce131439 0x1aec31985ab9c6e 0x10cc0f384a9095e)) (q (w 0x2152319c5230d22 0x7d448847ab9832 0x6000811895af 0x229a08cc54f1029) (w 0x21b256bc85515ae 0x1c24c4b999312 0x11e4119803e97a3 0xa140414bd78cae))) (q (q (w 0x210a142c0c50196 0x3d446c484395ae 0x28e207ac1490296 0x17ec5b248d996f6) (w 0x17841148d2295af 0x2b025bdce5d0bf6 0x2b062ae8ae109ea 0x2b8628b85230cf9)) (q (w 0x26ca5fdc25b1871 0x306621484270776 0x1b9a629c98710a5 0x273c42446e781d2) (w 0x319e36288b8939f 0x22cc4458d271145 0x242462988be98ff 0x262420787530e46)))) (q (q (q (w 0x261c435472381d2 0x1c8e0748723108e 0x280a629cd8b18d5 0x19d42cf85e9154e) (w 0x19d6681853d0a2e 0x323672b8fe91229 0x1adc42281b71966 0x1c8a64dc0e90d66)) (q (w 0xbd443d880f17b6 0x1adc42281b71936 0xbc359800d0256 0x2a9c32a886d056e) (w 0x117c2eb8ae10b3e 0x19d4681802f18e6 0x1acc35b8a5b18a6 0x280c5a1800c8baf))) (q (q (w 0x13fc28b859f154e 0x36ca391cd030a7e 0x175c61f80ab0182 0x1adc33a8723005e) (w 0x175e3598a5b18a6 0x222c4518fe91e45 0x3ddc0ee467590da 0x19d442282db05ce)) (q (w 0x195435782b7083e 0x167c54d8aa70cda 0x175c5608af50c0e 0x340c35b86b314b6) (w 0x76c7cf45d7836e 0x244a391c87b0ceb 0x22e472b8c7f0d92 0x1c8e359872301d2)))))))))) (q (q (q (q (q (q (w 0x395c63f87911f91 0x2e0c4084ac1810a 0x1fdc3cc81d70e12 0x21a40b484d514b2) (w 0x218c42f88671052 0x162c2eb8723108e 0x175e07486b70d66 0x195413d82e504c5)) (q (w 0x145c2cf8aa70eca 0x1c8e00581d91a12 0x395c63f86c71225 0x162c391887b117e) (w 0x2b0407486b70d66 0x1acc0db86b70b16 0x150457c86ae8e47 0x2bd454d845f0cda))) (q (q (w 0x1c8c43649138d66 0x1c35b8d031226 0x34222ebc5d70016 0x75c412472389ba) (w 0x1d8c40581151227 0x228c45c847f09aa 0x162c42d88b31116 0x175c43681b70d66)) (q (w 0x19e41ce45d78d6e 0x2ec47ed853f001a 0x19e44a6845e873b 0x3ee429f8541108a) (w 0x1e643b187090216 0x228c72b8c7f08fe 0xe7400388b31116 0x6dc68186b30b16)))) (q (q (q (w 0xe7635b886d0bae 0x175e0e181bd0fe1 0x1ffa1cec39d0b6d 0x3a447c89a1011a) (w 0x2f1a33cc0e91556 0x7447cd476381d2 0x2aae046880a94b3 0x222c45c8a590b6d)) (q (w 0x23243c8876294b3 0x14f408584dd1583 0x30942378c971146 0x162c2db8a5b036e) (w 0x21b41ce86b314b2 0x3a447b439d8d6e 0xf9c363841491ef 0x1d6441e887b117e))) (q (q (w 0xadc0ba8d270f32 0x3bdc61288a31166 0x222c2c5855d0ab6 0x1e3a52cc6b3073a) (w 0x30944b589890722 0x22e443d88bf104a 0x22cc451858b08fe 0x1acc2ae855f0ab6)) (q (w 0x1e3e4458a59073a 0x204a4b5c1bd1061 0x203252cc82b0372 0x30946d34af98382) (w 0x1e3c5e3c55f0ab6 0x2954646478f873a 0xbc41728611108a 0x296c77b8c25056e))))) (q (q (q (q (w 0x1acc2ae855b0b5a 0x3a43c7839d0d6e 0x454011885a94ab 0x22fc4128e6318ce) (w 0x222c45980e91146 0x29542c5855d0abe 0x2f1c3c7839d0d66 0xe7635b886d073a)) (q (w 0x341a3c7c68b1569 0x7d465b4a5585e2 0xe8c6fc4bc781d2 0x31ce0e98ef298a7) (w 0x287e1d68a1f1a0d 0x22fa646c1d10b6d 0x6f457c4c9b98ce 0x32d616e8d0695f3))) (q (q (w 0x7a411ec3ab0479 0x10921d5cc4b1296 0x24e40d74cb78672 0xe24369493981d2) (w 0x104616284109973 0xf2a496c92d079d 0x23f443b4cc982ea 0x3336407841691fb)) (q (w 0x1f8267bc2ef1a0d 0x1b1c43d47e181d2 0x26fc7dc4d2b917e 0x26fe445883d1166) (w 0x16da52ccaf914b1 0x145c53f4af98abe 0x20f40de887a94ff 0x20b40dc88149a93)))) (q (q (q (w 0x35343038f589a97 0x20040fa87f49af7 0x364674d8d089b03 0x3efa4a1c0e91285) (w 0x83c2f44da381d2 0x37fc2db445988b2 0x330e661887a9b4b 0x2b326dcc25b0019)) (q (w 0x7d442a4dbf8386 0x148c50e4dcb914e 0x375604687f6943b 0x261a3f3c0e90fcd) (w 0x3a446b498781d2 0x2b9e573836a91af 0xe7454d8a7f1a59 0x33a4099800c9537))) (q (q (w 0x3a40d74d2d86e2 0x6ce07481b2835f 0x6c2296c0e90a59 0x3a40da41b181d2) (w 0x15f6074857c836b 0x15e22bdc0e90af5 0x3a4298457981d2 0x14ce07485328a63)) (q (w 0x15fa297c0e90a5d 0x3a425e457f81d2 0x268607489a0897b 0x2652394c0e90e51) (w 0x3a43ab499581d2 0x29360748a4c8eaf 0x2a0a52ec0e914b9 0x3a45424a8381d2)))))) (q (q (q (q (q (w 0x1a76074869c950b 0x1f92361c0e90d85 0x3a43f447e581d2 0x2a060748a808fd3) (w 0x303a3b9c0e90ee5 0x3a446e4c0f81d2 0x2dc60748b7091bb 0x39625c1c0e91705)) (q (w 0x3a473d4dd781d2 0x1e8e07487a29bcb 0x3a2a494c0e91251 0x3a43a24df181d2) (w 0x37fe0748eca8e8b 0x323a700c0e91e25 0x3a44a24c8f81d2 0x2fde0748bf6928b))) (q (q (w 0x3dba490c0e91241 0x3a45fa4e1381d2 0x38560748f1097eb 0x245270dc0e91db5) (w 0x3a41e8491581d2 0x1cfe074873e87a3 0x57a37cc0e90df1 0x3a4808415f81d2)) (q (w 0x31360748c4c9c7b 0x394252fc0e914bd 0x3a446f4e5181d2 0x39660748f5491bf) (w 0x3fba72dc0e91f8d 0x3a40114e5f81d2 0x2bce0748af28047 0x6b2454c0e91151)))) (q (q (q (w 0x3a449e41ad81d2 0x23e607488f8927b 0x38aa074c0e91835 0x3d8447b4c1b804e) (w 0x2a742558b0a9c57 0x7d44ca4b0b8caa 0x39ee38481ae9cc7 0x27c42be810b0f32)) (q (w 0x25f2745c47b16fe 0x13042638435010a 0x3a6e08b893c9d2f 0x2ffa75fca191535) (w 0xe9c5c94bff8c0e 0xeb46038bfe9d93 0x16ca603c1e50c0e 0x7641d7856f1806))) (q (q (w 0x3b3e3c585309d97 0x14bc3c687091cb5 0x22b43d0852c9cb7 0x157469d47a19b5a) (w 0x1d063a0852e9a77 0xcec0f483f70645 0xc5c0f443238846 0x2b9e573867c9db7)) (q (w 0x1ab43038fcf1db6 0x2112771c6b5073e 0x1acc35a8db3189a 0x10743d24ef98d6e) (w 0x290c0db8ef905d6 0x1ab469c85b50c0e 0x14bc3c6870901c2 0x3b8c33e8c3704d2))))) (q (q (q (q (w 0x15142b786b30b8a 0x1e962ae86b5112e 0x1e9477cc6a91cd9 0x1adc35a8c4c8f4b) (w 0x3b4c6ae895c9e13 0x3c244228f1185ca 0x9a4297878d0e12 0x181c2da81b703b6)) (q (w 0x225c3d28ef90d5a 0x3b8c2b7855d0a8a 0x100a3d2c6b30b8a 0x108c32a831b0516) (w 0x211a191c6b70646 0x13246594de59bca 0x10d44f38f09810a 0x1c143c389350a62))) (q (q (w 0xadc6f28e3d0e06 0x9a478888450646 0x16d40db81db03a6 0x19f477c86ad0c0e) (w 0x3b8c3d2889709ba 0x15bc2ae85450b8a 0xc8e35b86b30d6a 0xc8c2fd8e6d1d65)) (q (w 0x1e960188e1c8647 0x346da8e1d8992 0x23c2736cae70642 0x21143968ef98492) (w 0xc42988f370f1a 0x179a789c43508c2 0x395a39dcad70e76 0x30dc5a680eb033e)))) (q (q (w 0x17146d6867d09ba 0xe6442d811b0e76 0x7a41a083390686 0x19446ed86350c86) (w 0x15141b986a90462 0x11fc35b886d112e 0x228c35988b31116 0x2d425e473b8d6a)) (w 0x1bdc3bb880b0296 0x21143c6878905ce 0x46c1be86e10a62 0xb588fe))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5679292589441038801361746496987143),(1,5821333838919515698717910599327758),(2,220453289410566),(15,127242025229758921382625287),(17,136352395354240),(25,8523328107792261324935),(41,126033247002113479417102347),(42,71333560143779537324466315),(62,774704907479539853),(63,321265438430319699119964784956359499186314),(64,544755279439118145865691332752),(86,113261375783055),(87,117659959230615),(88,74962293200719306162569384),(90,180353779088629188698205518523419341015161753858998297),(102,72846488287705704233574540),(109,127242468005662085500534803),(116,1288072927291637782),(122,381130874163315303672878127829024814317585),(123,5679292589441038684265956960772106),(126,64383048328715367900954771),(129,4949432886693967323635782427803794),(131,8486331036855090684078),(140,7600743172038122463310),(147,118477903405421912725274630),(151,118207768879242),(157,12618090910408166268998),(158,9187568539678377894089),(175,846820508149126327687409426454),(187,27203745788116975902408719),(191,8080516174183870578843),(192,119857237680263),(193,119859250954395),(194,8634116679520659103951),(202,118760209195161),(213,8117553796212874993811),(214,2454456315757160032593616063086606),(215,157232310468630),(216,157232310468622),(217,157232310435854),(218,157231907782670),(229,1121502422637977753),(231,1414234198319259698),(239,911232676960712175905661231149),(240,222104838832168),(247,31131758528153741401669642),(255,1085466478055350440),(257,792729753027223687),(272,891425031574052344718489616454),(283,109413823348873),(286,869290946692645017),(295,17531121683048928624328710),(308,117659959230487),(322,61661120461090940959932552),(326,13208620921142909927527),(327,222658688614417),(361,33851841631294956146851856),(377,132503232192657),(380,8633913992243559088167),(392,34456525915544701768908806),(401,75264635376625851754553537),(419,4462605538603907146411177665495180),(435,8929309605300840882345),(457,693282995252667918627511648273),(462,1094496220117393614),(469,869290946088640665),(472,136901614207129),(474,1116998273120755879),(475,1116998273120780440),(477,1116994424628682904),(488,74962256289160680576843832),(504,2250764014361208225820),(520,96718788444595699669467183),(533,220457719136328),(556,1040455773166362759),(568,109412682498185),(571,1049431081818857606),(574,27506272503543844001349638),(578,32039965665507386935296006),(583,72845418394568225165762696),(587,130305953980587),(606,1504245711217672206),(610,113813011087375),(619,968376736571383955),(620,71335294362919492103053487),(646,112443752355270242096021554),(656,680113917779107872),(659,74054823978158554413744268),(662,1540279456911474758),(663,1540279456911474710),(664,1540279456911376406),(665,1540278906820018198),(680,74962330121229603585056975),(681,1035907086716551247),(682,601707171408358357520178626707),(683,136903762043084),(691,14564294809),(692,136903761952921),(696,1121502421899804825),(700,1558296054712647754),(701,1558296054712647706),(702,1558296054712582170),(703,1558295504352788506),(705,133055739748507),(707,96718530190178666863132697),(717,9187347847351838892209),(720,6936839127603273488371326264623110),(721,856689267197407851383156326406),(722,75264561576132710787383496),(723,10551929466763308433433),(724,3247018808627060539418),(725,932347389125427371),(728,10738180185),(737,7121285486199063249056),(747,85771571175457),(750,133056142303399),(754,132506655105243),(760,7261402250730260869058943500255270),(763,576504186167099414),(772,14497095837),(777,1085473625619226784),(788,69521130762129821020127264),(789,8892199940522950074524),(792,1058457524674879630),(793,606663767932910669434843627694),(797,4021867631414115401768),(809,1085495066498539680),(819,1878064824006098994),(825,134704335896755),(826,131955221340321),(828,539804123670973337397513945110),(834,1675403390463221812),(835,8892199938872944361518),(841,22107821767638557144419871539641604700591315083398),(844,13872496542763753201752),(845,13872496542763753201720),(846,576527280542253112),(864,8855202846491604951089),(865,3539072),(869,213856219643910),(870,120410415939723),(871,216055242899462),(872,218254266155014),(873,213308745809960),(874,34456525915544702910005266),(875,222652312666118),(876,224851335921670),(877,224853617901608),(878,8523265059598582079663),(879,3449143),(880,31435871654542306642878486),(881,1292559484488826894),(882,3547451),(883,3383424),(884,216057524879400),(885,218256548134952),(886,3481873),(887,220455571390504),(888,4722776353870404911121),(889,2351385),(890,3449113),(891,3547417),(892,1734183115005916004366),(893,3416349),(894,3547421),(895,3383583),(899,576504185160417297),(900,3547423),(901,106113677533263),(902,7504788693721075031186426613301288),(903,3187015),(904,3186983),(905,3186987),(906,106114953126063),(907,218258695880776),(910,3318087),(913,7969961813828170825811),(916,166578159271950),(918,3547439),(919,118761685901447),(921,3186995),(924,3383607),(925,22747340252670905503760763109397442800387190300697),(926,1364621477110136854),(927,4722911480553876947000),(928,26599578134316626766872598),(929,3547447),(930,4722848401019082522671),(933,13208332681418425950255),(936,136355079839911),(938,299615645461891771488432029721),(939,38688024556625685391785998),(940,3547457),(941,3318109),(942,3431472739662302363654),(943,222656742391880),(944,1288077325875019802),(945,1558296054712647739),(946,8154384220769223819403),(947,224306009833544),(948,7896138818633998917771),(950,3210003717241516040217),(953,70370891874326),(954,1508763056686776390),(955,3481935),(956,3514703),(957,378345254753468432),(959,34457559077345613054541842),(963,3449175),(965,3514711),(967,9187573055923462799541),(968,2842911),(971,3514715),(974,191870416814152),(975,576509136654090295),(976,69520835154827789103456338),(977,576493741612089370),(978,109413756493959),(981,1080977172481572918),(983,106114683740217),(984,11585073225236054728730),(988,32644945066125572801159182),(989,3481963),(994,14497194187),(996,1292566082363998234),(997,3416435),(998,3449203),(1001,9150670554527394300072),(1003,3449209),(1004,9150670556728431042760),(1005,9150670556728431050952),(1006,13758627997),(1007,1310813),(1008,576496490458251296),(1009,2629943),(1010,3408000),(1011,3440768),(1012,3473536),(1013,38689869442725882091987023),(1014,96718788228419618752167965),(1017,1080969473349263407),(1022,10469253145),(1031,1116992773347090489),(1055,819750799357165583),(1056,1360113478899417105),(1057,6288141257870824840332470433357874),(1067,100063209406518),(1072,8892199941622461694112),(1108,846824135369716858559388114966),(1120,2629919),(1121,136902151168153),(1122,2941231),(1123,1396163716999209010),(1124,1288079525166710806),(1125,113813010899089),(1126,2941215),(1127,9187564044322335940742),(1128,1094503917571219657),(1129,1035947773545725979),(1130,13893189647),(1131,576511335945879578),(1132,616567287546154368844426387608),(1133,3481959),(1134,4722884455657577693222),(1135,576527279736946744),(1136,13892149319),(1137,8523368657784717525126),(1138,127008023109834),(1139,9150666051479267770566),(1140,13892804747),(1141,129206509478030),(1142,113812742217863),(1143,1058448728514674830),(1144,11142297321521979711530),(1145,828762948495392903),(1146,11806425149669892284448),(1147,3506304),(1148,576510784042172438),(1149,932341891634348167),(1150,8855301932278463569979),(1151,13892698183),(1152,13892116495),(1153,1040449721086631951),(1154,100617260548135),(1155,1288079525166710798),(1156,11142315338119512449038),(1157,7637848342013284106256),(1158,8043712770668483002454),(1159,1085468127255666827),(1160,11437526296992653131814),(1161,10805714968),(1162,1771099123350495248398),(1163,837771247731761298),(1164,14765531289),(1165,27506272503542194532073478),(1166,1044962122311065775),(1167,1121523864993988761),(1168,4722659249833927426065),(1169,13490192537),(1170,16711418009),(1171,1085473625350676640),(1172,27808651491857247890653210),(1173,3416379),(1174,1292565532004139034),(1175,102814874558598),(1176,7121280983149728497820),(1177,1040432131049119914),(1178,3481903),(1179,8929264587446643253417),(1180,2066283055127843782678),(1181,2810143),(1182,3247018808625516986390),(1183,1292563883072307222),(1184,10588949044705714552854),(1185,2482304),(1186,4722830383871055749134),(1187,1544761063621574670),(1188,8929061902373466005673),(1189,869290946961080477),(1190,1040432131183337622),(1191,3514655),(1192,1121530462063755417),(1193,1080966725376016411),(1194,4665484109441986509202207455576089),(1195,106114953125934),(1196,106114751733806),(1197,213310893555784),(1198,1085473625686343855),(1199,3416411),(1200,2842967),(1201,34760011924706101771681818),(1202,136904834941030),(1203,127008023109774),(1204,106114751266862),(1205,981870486714064929),(1206,2914918868503589240846),(1207,132505983885488),(1208,65289927187888124550340744),(1209,113812742463627),(1210,1089990971021189321),(1211,932353986194964614),(1212,954876933879414944),(1213,8523265060698026549423),(1214,3247018808625516978190),(1215,599232500034115663481835536518),(1216,40047740028864455664509108767893495951),(1217,113813211955339),(1218,1040432130981970062),(1219,544971292731113504),(1220,85766269542459),(1221,132504104575133),(1222,132502896615590),(1223,13208413754460270542886),(1224,842269899086766219),(1225,932347939015483531),(1226,1771099121151471960078),(1227,972895731307430035),(1228,118211795427475),(1229,134702658117778),(1230,869295345141883022),(1231,1035930179346415643),(1232,70370891841550),(1233,132505715417264),(1234,127007485706375),(1235,16174678121),(1236,579425459663930110096941596806),(1237,1116989472665108589),(1238,132503567728809),(1239,118211392684167),(1240,8486484158686758821927),(1241,851282596570955932),(1242,69521167570066619963170950),(1243,113809588076679),(1244,17833685210871661313736710),(1245,1918659564040838266886),(1246,32340684347767820887670790),(1247,70729761208626300567543840),(1248,1630414672786972770),(1249,824250001340702771),(1250,132506721984687),(1251,113810661818503),(1252,1053944579265749130),(1253,136905372786737),(1254,32340979549718945017839630),(1255,9150449851754151936057),(1256,8929174493463661822102),(1257,8892199940523017183388),(1258,118211393175753),(1259,103915594293390),(1260,96218677321870),(1261,109411771653779054783848495),(1262,3416427),(1263,869295345544462493),(1264,132506990731465),(1265,6494010606654292369548),(1266,1080959577744744497),(1267,747786514375139103323181146126),(1268,83568722632727),(1269,968389382498779286),(1270,118211393167510),(1271,1745107),(1272,118211393192086),(1273,3449191),(1274,1040449725315760270),(1275,121510733488328),(1276,118211594215559),(1277,121510599155912),(1278,864770300876283968),(1279,1080969473349509184),(1280,8855301946026721869968),(1281,1117025214578606280),(1282,14564384972),(1283,8929206034605582499975),(1284,16926990832651539952484374),(1285,16711885004),(1286,1116998273120706712),(1287,14765711564),(1288,7084387452663326171179),(1289,132504104468625),(1290,121510196502728),(1291,1121529363693240532),(1292,14832853192),(1293,8634112159971199967296),(1294,75264487744115471537578184),(1295,1121515067424448672),(1296,1914089222441615402),(1297,8486326530506415587462),(1298,106115221422129),(1299,16711868576),(1300,106115020226720),(1301,1080983767000760399),(1302,1117010369090683032),(1303,129206509232267),(1304,106115221528736),(1305,15638012064),(1306,977398780709625990),(1307,129207314800838),(1308,75264635255000071962632344),(1309,8154384215269987958920),(1310,1288077324331466777),(1311,828762948898070675),(1312,10551929466763845304337),(1313,14765531281),(1314,27506161805062804009533446),(1315,1292566082363932698),(1316,1035948325181448397),(1317,136903627784342),(1318,2066283061724913516558),(1319,130307833176236),(1320,1085497268072095913),(1321,136905372786864),(1322,1121528811319795872),(1323,931027632500050764523907579929),(1324,105563586494497),(1325,132506856521949),(1326,1288061931168702486),(1327,708171223601909577270332014624),(1328,129206508986507),(1329,1040449725517127830),(1330,932353986195153040),(1331,869295894897729693),(1332,34759975017706602023297038),(1333,9187568525932334817449),(1334,1085494518957400233),(1335,869295894494970001),(1336,1035925232752582790),(1337,8929206034601757237383),(1338,10551947485560401297437),(1339,106115221594269),(1340,120410415964299),(1341,16443441365),(1342,14496768145),(1343,8486497687635838484680),(1344,576493191252230170),(1345,576491542320398358),(1346,4722911466257004249113),(1347,6420192101313167835270),(1348,118761685926023),(1349,13893189767),(1350,1121530462130856089),(1351,1085473624880914592),(1352,106115490029721),(1353,1802273),(1354,1802329),(1355,1950088878576943126),(1356,136904768421977),(1357,69521389070625237620080840),(1358,1035945575932575944),(1359,75264598469620857803808968),(1360,16711909591),(1361,8486331036855090659496),(1362,284757342233196325944452268058),(1363,15906570445),(1364,13208413754460270772294),(1365,9664323599),(1366,129208120172751),(1367,1121523315976364201),(1368,8560329705974331457736),(1369,1040455772629557383),(1370,1121530463808970968),(1371,56825306493165181198278796),(1372,1058472370632253645),(1373,1080992019110232231),(1374,828762948696744071),(1375,1558296054712582203),(1376,3394610782212584636438),(1377,1310809),(1378,1745056),(1379,74055635715979087561023695),(1380,136905372827879),(1381,1414163272303001629),(1382,1288072926284955665),(1383,1121530462130938039),(1384,14497259677),(1385,113813212414112),(1386,12953329692),(1387,75264524642109967430238414),(1388,1053962173465329862),(1389,9150670557277515866319),(1390,15090724729618744590346),(1391,13892698187),(1392,1094498969097773234),(1393,26297235985448724523532298),(1394,12953329680),(1395,604188189753717388217981264050),(1396,14765236369),(1397,13758603409),(1398,1053937981860438159),(1399,34155512103393491939852303),(1400,72846488039968136470396960),(1401,856725237389638869256136818714),(1402,1121528814071767261),(1403,120410416210059),(1404,14429716633),(1405,1040449725516931207),(1406,599232500292500697545736077446),(1407,869295890735964207),(1408,15975456864322930016288),(1409,36574249208860685067567129),(1410,106115489857593),(1411,2170475350252355925755882562535503),(1412,8486466158039729242251),(1413,596757829582484924594896044208),(1414,132506923172013),(1415,106115489988665),(1416,96718788480624495413166097),(1417,792729753094414482),(1418,225331384385924658206408327174),(1419,1666466567536140370),(1420,4464503924086947323918),(1421,284758853980834210783664201807),(1422,981868291314892833),(1423,72542670448848202592682128),(1424,106115221422141),(1425,1085473625619144864),(1426,75264524470952838343073969),(1427,108203104088588605979287631),(1428,111829881547431942942285874),(1429,330794342172799683370721218246018749218966),(1430,12953198685),(1431,4132561606655254822952),(1432,8929206035155875692742),(1433,74962293200719308108980422),(1434,132506721984657),(1435,103375480398456633684475911),(1436,869298643475431581),(1437,1085473625417711761),(1438,7564079388915934544008),(1439,36271648864101102147436584),(1440,127008761258150),(1441,1040450275608019079),(1442,1089975025887764626),(1443,15200693613226860347424),(1444,14765531293),(1445,1058472920522350799),(1447,1085468127255675049),(1448,8929264583050610270409),(1449,132506856513737),(1450,1094477526137757862),(1451,32038452888361113923944458),(1452,1121502422705299632),(1453,8560329705972183711912),(1454,8929061901822569136274),(1455,132506923630797),(1456,1121528812594921645),(1457,1121523315976560841),(1458,8560329705974532849870),(1459,1121529363693281496),(1460,9187568552323835470040),(1461,1121529364297220297),(1462,9187568538578664751284),(1463,17531343052985563827470346),(1464,576524531696156754),(1465,1121528813937426601),(1466,842273746773524627),(1467,1612416766616059942),(1468,1121529912375042229),(1469,9187564043226314096814),(1470,1769565),(1471,136903627743435),(1472,75264561576132710451806408),(1473,1288059731944095769),(1474,869297544769167533),(1475,129206509478086),(1476,856757874586225719177231654945),(1477,136904767873081),(1478,1044962122311327951),(1479,1035947225669820618),(1480,13208386729564038815814),(1481,1121515068766748853),(1482,11584848044703789326362),(1483,569517707961641409315949715604),(1484,102265050898493),(1485,127007486197961),(1486,1842034374364004401),(1487,13208413748962376736809),(1488,1288077325875019790),(1489,34456489031063754745643026),(1490,1612398074985767010),(1491,819750800968704143),(1492,1121502422705299616),(1493,127006881923177),(1494,8855486620551492485288),(1495,74962293200719308108980295),(1496,1094493471136735379),(1497,132506856521931),(1498,1121528814071611596),(1499,1094493471136465043),(1500,1288112512663248928),(1501,10551947485560669921312),(1502,109412029908202684592807978),(1503,7637861869307659632774),(1504,851282596369686674),(1505,7342742365850772844723108072390698),(1506,132504104575136),(1507,4722830383870988599310),(1508,113812742193227),(1509,133606837706953),(1510,3394610777814538043406),(1511,17531416866987303042629638),(1512,1053962173263995015),(1513,1044962121035997319),(1514,1089990971155439762),(1515,596757224602989713222991478918),(1516,1040449725315375251),(1517,13824811023),(1518,1121523315305160857),(1519,100067437764751),(1520,1121530463137489065),(1521,113812943519879),(1522,12618090910408166268950),(1523,968382784086392978),(1524,27808651550416138681237526),(1525,121510733406406),(1526,1089995919091949766),(1527,74962034874235885305725080),(1528,1121516718302814411),(1529,134705007132872),(1530,2066283061724913541134),(1531,576493741612023834),(1532,1085495068377907400),(1533,69520134529876093897367686),(1534,1121528813870399686),(1535,1121528812863496361),(1536,9187568541327712297144),(1537,75264561490556619406639264),(1538,134706416525492),(1539,1121529364297031849),(1540,1121523863249158325),(1541,1117024664621359281),(1542,65288967957211685621801110),(1543,12765561280206010277917),(1544,8929075413172348158118),(1545,599232499886541710892159123602),(1546,972895730904776839),(1547,118210788794518),(1548,614076597019353569527541760152),(1549,824254950485975175),(1550,113813010899083),(1551,224854087524358),(1552,1747432393037717551),(1553,222657211752454),(1554,14832697501),(1555,14497153181),(1556,200118633340972),(1557,96718788228419618550841369),(1558,1819489987075645487),(1559,113812741644303),(1560,127558852501670),(1561,1085463729074946190),(1562,932356186829086859),(1563,981904030141407378),(1564,8486322025257252274310),(1565,32039412254177976394047494),(1566,896312544523829383),(1567,8633913992245169733770),(1568,1121528814138884313),(1569,1044962122311000233),(1570,132506923172011),(1571,869291496448458905),(1572,106114214731921),(1573,106115020071065),(1574,86446239720610822038487062),(1575,10537345169),(1576,8117409665079062012051),(1577,1121514516997619865),(1578,7342524800849396482188),(1579,1049465169229701254),(1580,1040428282691272873),(1581,869298644482097320),(1582,106115557187752),(1583,1288079523354746894),(1584,96218677100583),(1585,118211392708743),(1586,8855301948225745158288),(1587,16107184249),(1588,1103514961828012178),(1589,972895730300936330),(1590,83022926962826),(1591,132506990272685),(1592,130304208887976),(1593,16711688349),(1594,8486470663288824971407),(1595,70729798237272470224715911),(1596,18438037404183536125165574),(1597,1040432681274695830),(1598,8523413684433464967302),(1599,12766200861180407021594),(1600,1040455773166624934),(1601,69823804979453883109982342),(1602,927825091357057057),(1603,34760011924705551143452694),(1604,8855274904080005603375),(1605,111829918476942290041921591),(1606,14496800913),(1607,576487143736950822),(1608,11437499272096421175334),(1609,977399330801049742),(1610,1085473625619234989),(1611,128107534688406),(1612,13060772240176380764199),(1613,16644964481),(1614,127008760782983),(1615,1085496166949920910),(1616,1121528813870399654),(1617,1053963823470960778),(1618,1049465171377447046),(1619,1035911484024561697),(1620,1121517817747382456),(1621,1035947225669755014),(1622,13651113095330943262770),(1623,136905372827849),(1624,1089999768187879590),(1625,113259361722383),(1626,1121502421832769696),(1627,869298094323687584),(1628,14315218372491477352488),(1629,1540279456911474743),(1630,927843788289327131),(1631,1080966175620202523),(1632,3209985700644520198158),(1633,16107700353),(1634,927847080649941007),(1635,164378196393990),(1636,1414180314800414770),(1637,56826413423925238221193362),(1638,792356585258758943291015036960),(1639,72844901917268156863602854),(1640,132502963724459),(1641,8523413693231168536710),(1642,1094503917571063974),(1643,101716571013289),(1644,127008760193063),(1645,995415378779332754),(1646,6862977020473640075402),(1647,9150634525731381903510),(1648,1080977172750008378),(1649,1035929631335964806),(1650,128759063745547435294624661513),(1651,14430077088),(1652,968374537145409671),(1653,136902151184556),(1654,9187577554024525258919),(1655,130306692276427),(1656,56826413405907541311045770),(1657,56826413423925238221193367),(1658,8486321992267675230262),(1659,1121502421430042769),(1660,869297544769216672),(1661,842269348727054478),(1662,58337570675922776699854991),(1663,851283146326794409),(1664,995390085313699978),(1665,121510666248348),(1666,119860257620124),(1667,1121502421899878560),(1668,7969961829223346929810),(1669,96768768532615),(1670,1062978720112394410),(1671,1080992019110371495),(1672,9187577558973266985127),(1673,75264561576132708304060583),(1674,1769505),(1675,10551929455767185498137),(1676,1053944579802652841),(1677,13577348635934797389872),(1678,111225640025577860217970735),(1679,14497095825),(1680,1121528814205984944),(1681,136905372336297),(1682,132506721837225),(1683,12765628834750780792858),(1684,7637780809464317075622),(1685,16644571265),(1686,7932924208295196278922),(1687,1117024664621359272),(1688,131957033476281),(1689,13355929156955920621615),(1690,1121523315976298665),(1691,65894353330339971014918343),(1692,8597218682273772396691),(1693,1121522765751066831),(1694,14497095833),(1695,9187347846252058771629),(1696,579425459774628592790361669766),(1697,1121502422369714342),(1698,73146875099735434166681735),(1699,9150422813659485626426),(1700,12886179873),(1701,927827295346475041),(1702,1121523865061171383),(1703,869295344739156113),(1704,128648968003659),(1705,1103483076057931942),(1706,9039854957905986379926),(1707,75263602232830543892242582),(1708,10552501464048964206621),(1709,8597218685024632193230),(1710,1085471426126151848),(1711,96768768655499),(1712,8892181926124239323292),(1713,8929061902373466046630),(1714,13691519129),(1715,74962256293718159898493070),(1716,8597218683924583137414),(1717,8634058125027780444298),(1718,136902151209113),(1719,1121514518809747640),(1720,1085496714558021774),(1721,1085473625149415592),(1722,132504104632497),(1723,837769596718465051),(1724,4722776353871411855374),(1725,616566985831226315848868618414),(1726,14698152093),(1727,121506773573785),(1728,8486322008206566809616),(1729,9187568546825404866761),(1730,14496825437),(1731,13208386729564038815782),(1732,129207314800782),(1733,128106460790951),(1734,8744810635517526139046),(1735,869298094457921712),(1736,7969961829223347151000),(1737,1121530461325631671),(1738,8670942605975945265308),(1739,64684320575458384507191430),(1740,129207113425052),(1741,74962293200719305290121384),(1742,13208337187767973437478),(1743,96768767614991),(1744,224308023345251),(1745,32342160285471891928596494),(1746,121510464585885),(1747,10470228001),(1748,599232499111769452597506064552),(1749,4908912633630383511871285630451880),(1750,126457662332999),(1751,1099011914909237331),(1752,69521204589668203077222534),(1753,8892384588107202551974),(1754,101167351849095),(1755,75264635363083714307678375),(1756,842269349062525062),(1757,113810930253963),(1758,75264635363083714307678358),(1759,1288072928499548177),(1760,9150666051479267508390),(1761,119310636351648),(1762,136354877808745),(1763,16322417233370934451429382),(1764,1053939631262097546),(1765,8855473083357954695207),(1766,9664061455),(1767,31133197554356918801719306),(1768,113811198763143),(1769,1121523862846480534),(1770,837748700830187535),(1771,10552519480646496944142),(1772,13355924648408021327914),(1774,74962292980016535538368664),(1775,981870491076845706),(1776,7600851288121161212048),(1777,1058442681200779430),(1778,4665414777546231610184400822984736),(1779,1085473625417834557),(1780,1990714),(1781,130302598029450),(1782,7637744776267170939016),(1783,14698610891),(1784,1288061932712206361),(1785,9187564022332975931565),(1786,6936818040514165268627),(1787,16242204859),(1788,968375087236792473),(1789,132505916743856),(1790,1085484072120484009),(1791,2213875024314650247182),(1792,4722884455657577725994),(1793,74962256293718160435437736),(1794,842273747646120104),(1795,134706416476340),(1796,14314966166514163875880),(1797,9187514497582629568719),(1798,1121502422705234089),(1799,12618090910408166268953),(1800,108203325485551235583762502),(1801,4464621008333423632416),(1802,508942496047685664),(1803,136904768676024),(1804,1085463728873414798),(1805,4722884429816101527578),(1806,932346290217533575),(1807,6899911046515666509959),(1808,8006783227888810475654),(1809,1837530776011923528),(1810,103367622207080622914215958),(1811,1121515614361501830),(1812,1103498469489172659),(1813,576510782230208526),(1814,132504909906093),(1815,6936818046012461760659),(1816,1085495065290563751),(1817,968375087236792467),(1818,1040432681274720431),(1819,13892935819),(1820,8523238036351483216022),(1821,132506990420137),(1822,10552519480646496944150),(1823,9187568552321285021865),(1824,132506654736553),(1825,132506654875817),(1826,1040437628540108969),(1827,1121529363692978356),(1828,1121529363625943209),(1829,106114684625049),(1830,11437499272096421175318),(1831,136901614297260),(1832,1288061930967343126),(1833,8486430115490425069607),(1834,828762948898177171),(1835,119857236893723),(1836,62266542601580736218923030),(1837,4178636939198212252581157646106646),(1838,75264524642109965081100456),(1839,86446239810705904330080278),(1840,8486484121854260568154),(1841,31131869213123432084062222),(1842,8892393620596365697209),(1843,8633913996085943459883),(1844,118761685925911),(1845,132506990420141),(1846,4949509650462452844294346965966986),(1847,70729023428980979902242951),(1848,837755298705260571),(1849,4746653355894328173782950527434919),(1850,963872585039691799),(1851,8486186851289478258711),(1852,27505239328232134907527182),(1853,238046415110166),(1854,8633724777281158995983),(1855,36574249204354882725945358),(1856,32342123247851515010088977),(1857,9150620988537844391975),(1858,1396163716999208998),(1859,6125438744705404038538038238920710),(1860,869298093987987513),(1861,616559126964789991041656946714),(1862,96718788444595699669393440),(1863,11806492703664571342873),(1864,1819518574713471015),(1865,1121498024188764299),(1866,136355885498585),(1867,7637861822024833564697),(1868,869298093920878737),(1869,3247018808625516986393),(1870,869297544030847121),(1871,1531994),(1872,15975425339125202829350),(1873,6863017558368784269427),(1874,6125540256393235927987932551790632),(1875,10847144907794660253719),(1876,127007485730951),(1877,869295894964731965),(1878,1914089222441812010),(1879,932341891634380939),(1880,213858971246598),(1881,1121530463808970936),(1882,136905573728409),(1883,8892366571509669814442),(1884,761945),(1885,1396207697397170198),(1886,1080981567977472079),(1887,8486497688185728516296),(1888,96768768655375),(1889,14698422429),(1890,792729753094307879),(1891,106115557032093),(1892,1121515068766822581),(1893,136905439584409),(1894,1121529912375124149),(1895,1932092624492609558),(1896,213858702778378),(1897,1085473625216540847),(1898,120959970574489),(1899,1049465169229701263),(1900,136905372541104),(1901,1094475326778867880),(1902,891425031574052344718489354278),(1903,130306960687304),(1904,16174678176),(1905,616567893005318980871837458615),(1906,2176950012070290743302),(1907,136904030511321),(1908,16711901344),(1909,132506923311277),(1910,16711778464),(1911,1121502422705283232),(1912,136904030027933),(1913,16711418013),(1914,222654258888719),(1915,132505983983792),(1916,91277847448039477437923375),(1917,136905573802137),(1918,1292559484488859662),(1919,132506990272657),(1920,11585037196439035723823),(1921,1040432681274704047),(1922,963849490866233359),(1923,75264561576132708304052391),(1924,108861315211279),(1925,7383693398171521643463519716663340),(1926,8633913992795529773222),(1927,1612380482799722566),(1928,8892199939423170060456),(1929,172125982704885815483647815837729225984651111396933654),(1930,1010267275345448851108805279782),(1931,103916131229862),(1932,14698127505),(1933,10551947481162623344672),(1934,16711393425),(1936,136903963279520),(1938,14765203601),(1939,75264524651099022461124785),(1940,9150404801458388541468),(1941,103916399558813),(1942,96768164479022),(1943,3288653839),(1945,3209985700644520198170),(1946,1121528813870096557),(1947,932341341542989959),(1948,702640712814125072),(1949,8892199941072773046440),(1950,702640709861343247),(1951,1103503417291497651),(1952,788225053955334286),(1953,842269349196734606),(1954,842273747645841542),(1955,824254950418817166),(1956,10588949062300115591190),(1957,136905372827817),(1958,606655908033303576105819775112),(1959,1080983767806246939),(1960,200662080110598),(1961,136904768684089),(1963,8043708243427744768027),(1964,616566985831122729758635704488),(1965,53175245572228331539964286925090848782),(1966,1121528813870317752),(1967,981902378725490711),(1970,119859250946183),(1971,66498483964537087903039633),(1973,32342123274879160088264721),(1974,9150269686874108518416),(1976,75263602219316446341030067),(1977,1121529912375025817),(1978,108202698242195238399959087),(1980,111829881506892948957519927),(1981,111834677736913307106238519),(1982,9187573055923462537397),(1983,1121529913448792245),(1984,98967926169768),(1985,108203104088588605979025455),(1990,8855491099955487432747),(1991,1288131754116513806),(1992,1080963428250927248),(1993,8486466127797655748697),(1994,927843781712404495),(1995,8855364976073895190575),(1996,10551893426970166534161),(1997,9664602191),(1998,16107307087),(1999,16107815056),(2000,837755302261776400),(2004,1117012566838542363),(2005,837748699420811279),(2007,708163969013839111175342243872),(2008,85772108693537),(2010,1121502421430018193),(2013,8929075414271926919334),(2014,86445280354781864403402766),(2017,74962256293718160435380270),(2020,1288149352677900302),(2021,14630215707),(2022,14631256091),(2023,1121528811319910573),(2024,72846414748459278966317232),(2025,7121271969352598683805),(2026,113812742217867),(2030,118209782145162),(2033,9187568547373482696854),(2034,72544183244008878073282700),(2036,128655343083563),(2037,869297544769200304),(2038,8043708259918338547727),(2040,69520355917831526730317998),(2041,72846414689906435691167920),(2042,616567288468572639522555617454),(2043,119310837670039),(2044,1121529913448792243),(2045,981886977240703003),(2046,981886983817609243),(2047,9187564043225643098295),(2048,616568195125877223662843969680),(2049,616567288431679147526644490420),(2050,69520208325863988654358696),(2051,1035937327380496551),(2052,1040432681274703918),(2054,6936745975222539288715),(2055,132504104665261),(2058,1040455771018895529),(2059,869297544769216688),(2061,986402131471908998),(2064,1103500668512428211),(2065,594281947880267333963476230187),(2068,1117010368755138712),(2070,9150548933144977547322),(2071,85768014356507),(2074,1288079523153321998),(2075,1288149350665551919),(2076,1932164097379532847),(2080,120407261913233)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526713,get4 s2526713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b9c18b82f30c51 0x17146d680b510b6 0x1ab475985eb12ca 0x225c2a286490e76) (w 0x282c35a88a30aba 0x209435988b3036e 0xbce445887b0ade 0x36ca39dc31715cd)) (q (w 0xdf437088451ce6 0x36b439d885b0236 0x1aa44b281e90b8a 0x348c5b085eb0bf6) (w 0x2d3643d86490cae 0x18d442280990f71 0xc40038ac9187e 0xbcc51a845b0056))) (q (q (w 0x222c23f8b4d056e 0x1ad4451855d112e 0x15bc41286b31166 0x1adc19185b510da) (w 0x2ecc74b42f38ad6 0x15fa22dc1b70bf6 0x5d418d895f1b5e 0x3cdc7e4800d0e02)) (q (w 0xc6e43681e905ee 0x21140fa873d13cd 0x3045ef831b05b6 0xdf478984c9010a) (w 0x1aa4736885b0236 0x2ecc15b89c90c0e 0x2e3c585847b1612 0xbcc22d85c5115a)))) (q (q (q (w 0x22cc412887b10da 0x225c45185b5036e 0x1ad435986b70646 0x15ac2b7855d0a8a) (w 0x46c1be8a0885e7 0x924456885b03ea 0x21142f0836910f6 0x7a4170822905e2)) (q (w 0x195c32882b70c86 0x225c412886d1416 0x19ac2b7855d1166 0x1a2c35986b70cde) (w 0xbce17986a70d46 0x46c0fa89470a61 0x36b404c897c8637 0xbac5b043239116))) (q (q (w 0x10f43ba84bc88b7 0xbce17985ae8d4f 0x45c42d83a31049 0x3ccc42d473d824a) (w 0xbcc2b285ae8eeb 0x1ee60df87f885e7 0x3b7a179c2f31179 0x251e35586510d12)) (q (w 0x328a207cb99081d 0x27266a08a9d000e 0x12f42e9808518c1 0x3fa43bb88db108a) (w 0x31fc4948795047e 0x21b472b847f07ce 0x21ec21e88b3107a 0x17ac45689c91116))))) (q (q (q (q (w 0x1acc35b894715ea 0xbcc2c588bd184a 0x296a3bbc8971146 0x1ddc3cac6050d66) (w 0x216a3bbc2f3117a 0x1714459873b016a 0x228c16d81e90d66 0x222c21e88250a8a)) (q (w 0x211205ac897115a 0x20f40e380b50646 0x181c35186a910f6 0x3bdc3288b8f0bd6) (w 0x309441284af1592 0x15ac2b789fb1416 0x22f444b87770a8a 0x2147c740b585e6))) (q (q (w 0x11ec3a484c7129e 0x26240b58929079a 0x1acc35b886d1fd2 0x22f41ce858b0312) (w 0x16dc0db88a305e6 0x2f5a191c0b50aba 0x7440e686050896 0x14f239dc55d184a)) (q (w 0x3a2a3bbc4c1142a 0x6dc2c5892982d2 0x16dc397873b107a 0x228c45e839d0aba) (w 0x2eda504c2f3016a 0x2940ee800d0256 0x211450484c71196 0x1cbc39d883d0646)))) (q (q (q (w 0x22f41ce855d0b6e 0x32191c2f3016a 0x232c05281dd0256 0x3404e81dc9413) (w 0x7d442d8bb10262 0x137429f8a09108a 0x257c4f9857b0ba6 0x5a462f87010e06)) (q (w 0x131c042882b036e 0x20ac494872f0b6e 0x1ddc21a8323115a 0x340c4a385eb0bf6) (w 0x16dc39781b70e76 0x22f405a855d073a 0x2d645182f30b16 0x7a2191c93b0a65))) (q (q (w 0x3b646578231050e 0x8c452786588e77 0x1a2c39d492983c6 0x15ac30286ab0d62) (w 0xbcc45e80b51432 0x21f4660884a816b 0x223c66088508e77 0x22f43ca82f29277)) (q (w 0x209c0b5884e8f2b 0x24ec21e86e1108e 0x211465987750e76 0x2c10b80ab055e) (w 0x272417e89170012 0x2b8444b826906e6 0xa2c2cf8b590846 0xbac32a896f18e2)))))) (q (q (q (q (q (w 0x2bd42e286b703ce 0xabe3598a5b0bd6 0x2d47668bff03d1 0x74c2cf473b917a) (w 0x1cec175896f0852 0xbcc05a86af0d12 0x364433e473b917a 0x2bd434485170b8a)) (q (w 0x74c0ed82af0b3e 0x1acc3ca8bff036e 0x25bc39d839f075e 0xbcc45e80b505d6) (w 0x3b345ff81e90b6e 0x22f435a88bd016a 0x9a47d88e5a855f 0x24c419d867d09ba))) (q (q (w 0x211444b84250a8a 0x10a417a82e5184a 0x171435186a91dc6 0x2bd452d89fb171e) (w 0x22f405a86b30d6e 0x15bc2d6856b0aba 0x2a8a157c2f3055e 0x16ba179cf591b56)) (q (w 0x394c4ca473b9432 0x2294124876c8eeb 0x1e5640d883310ca 0x279a48bc029042d) (w 0x37941348cb30e52 0x15ac50c85b5036e 0x2dac39d47298aba 0x1ae435e87291277)))) (q (q (q (w 0x196c17a82b71d96 0x34ec49d4729855e 0x1ca6157865b0e52 0x14c43c687090365) (w 0xf844458795087a 0x74c2118cb304d2 0x290c2da86a9036e 0x34ec44b89f70cae)) (q (w 0x3b6439d85450aba 0x3b2c35e8b7b0e52 0xabc32d86b90b92 0x6dc3144729908a) (w 0xbcc5ac842505ea 0x3b2c603854515ae 0xabc32d86b90b92 0x36a2179c729073e))) (q (q (w 0x3ffc5678aa3067e 0xbd43494795873e 0x17842f28211098e 0x34ec5f88a530bf6) (w 0x1e542b2855d05e6 0x172460386bd0e52 0xbce157865b0d72 0x294c349cd3b0e75)) (q (w 0x3b6439d47299db2 0x6aa39dc2f305ca 0x191c09c84ab1a72 0x16b419d865506d6) (w 0x3eec0f486571cde 0xe7c5ac8fcf0852 0x3b2c60386b90d7a 0x36ca0d5c55d05ca))))) (q (q (q (q (w 0x116c737493b85ca 0x15940d5893b042e 0x301c35c86bd0e76 0xbcc17282af0cb6) (w 0x6ae17982e514a6 0x3cea179c00b1a11 0xac46688e6f19d6 0x348c52982170052)) (q (w 0x99c1d38f3a88b7 0x357c1568cd103d2 0x15ea22dcd2308b6 0x116a39dc70112be) (w 0x24ee5298eb7188a 0x251e1568ed70561 0x22644468f75109d 0x27245be89be9393))) (q (q (w 0x6cc38189f31116 0x29fc5984a0984d2 0x117c6598a091542 0xbcc24c4a098cb6) (w 0xbce26484c708c2 0x27ac054805d19e5 0x1afc28b82f31a82 0x196c50485af176a)) (q (w 0x35b442281ab055e 0x60466586be85e7 0x17ac35482f30012 0x109c0db81db0cae) (w 0x1954321828b0846 0x262c58685c91cba 0xabc32d81e703c6 0x262e49d8ed90356)))) (q (q (q (w 0x7a24f5cc010b5d 0x282632d8c07192a 0x14b413485450f29 0x1c240d84a358a66) (w 0x21b40ba8a350f1a 0xa4432d8c0709d2 0x225c6598dad1146 0xca46cb4a099412)) (q (w 0x275c6da80ab0016 0x7a44ae8b851276 0x6dc504884505ca 0x301c0d581db03b2) (w 0x18fc35f43298cb6 0x2b3c2b284330caa 0x257476c893b0692 0x1a42504c1ab05ca))) (q (q (w 0x1e543578a0914f6 0x18ac1cf82af0cb6 0x310435f4a3583a6 0x2b860d588a294ff) (w 0x196c0d58a7f1469 0x39c251ac5fb055e 0x177a53fc1af1192 0x151421a8ab5162e)) (q (w 0x1f2c3c38be50a66 0x9a453f87010e06 0x76429485fb146a 0xabc27481b703a6) (w 0x162c23d8578946b 0x10d46d685af0982 0x1e1c5f285330a8a 0x29fc380870312be))))))) (q (q (q (q (q (q (w 0x74c15784e9146a 0x45c4124a35836e 0x7645708a3515eb 0x2b3a570c897146b) (w 0x2efa58bc39f1aaa 0x2c54d8a1512ba 0x141c2d788d90012 0x1ac435785fb0a32)) (q (w 0x15745b581db03b2 0x16bc4b7859e91b3 0x2ed628b8aa0969b 0x2c5c46c841f169a) (w 0x74c570855d0a7e 0x2b86157865b0356 0x39c2848bb50a0d 0x2b84157865b0356))) (q (q (w 0x107c316898a962f 0x1ac41a285c903d2 0x17ec7ff8ab51cba 0x14f46038b6b08be) (w 0x225c157865b1512 0x157444b462d946a 0x28d4148862d176b 0x83450483288c5b)) (q (w 0xabc32d8b591f76 0xca6172893b073e 0x117c194855d0a79 0xe7c5ac8fbb041a) (w 0xb946858ed91276 0xabc32d862d108a 0x2b3a194cb1715c2 0xb9449d8b4d0a46)))) (q (q (q (w 0x262a22fc1ab0b5e 0x1abc0f4841f188a 0x126421986331d92 0x2c05484c716fe) (w 0x301c22f8795026e 0x2b840ed81d91512 0x6ac0e98d03162e 0xca42d78b690b8e)) (q (w 0x28d444b82af0cb6 0x2a82194ca35176a 0x116c5bd462d9536 0x1ac435d841f0b92) (w 0x174a22dc55d0bf6 0x37d46844633919a 0x236464a89eb0a7e 0xbca3cac55d03b2))) (q (q (w 0x106c32a896f18e2 0x17ac3ca83a7083e 0x117c2d786bb16ce 0x76c0e981b70e5e) (w 0x116c2ae8b6b180e 0x6ac157865b0652 0xca40d5845b0c5a 0x1574157865b16d6)) (q (w 0x3ffc79d8d7a85e7 0x157460382f3073e 0xbce19482af0cb6 0x7a41fa895d1be9) (w 0xdac6a18e1f0272 0xe7c6f98e3f1c0a 0x27cc4df89c88837 0x172222dc1b30e06))))) (q (q (q (q (w 0x17ec72e86b11882 0x15144bb862888bf 0x117c0ed81b71956 0xca4179841b180e) (w 0x18b6157865b03b2 0x1aec659845b0ee9 0x21142d789770b16 0x2dac35884610bd6)) (q (w 0x74c0db845f0c5a 0x106c13481ab03b6 0x196c60382f303b2 0xca421182b7055e) (w 0x1c0c08cf088b7 0x32540d581d308b6 0x398c447445b8652 0x2f944d8445f909a))) (q (q (w 0x6cc4ca87030f0e 0x3ce43ff445f88be 0x132421a808b127a 0x117c0428f051966) (w 0xcfc75986af0a8a 0x108c15b845b03d2 0x6ac0ed81d3036e 0xbcc0ec841b04d2)) (q (w 0x301c1948c95108a 0x301c62e82af0cb6 0x6ae19482af0cb6 0x107c0ff898b03d1) (w 0x106c0d583ad074e 0xabc32d832905e6 0xb9449d41ab83b2 0xca4179841b0356)))) (q (q (q (w 0x6ae0ec82af0cb6 0x2f920ffc08d0365 0x257c3c3857b1d72 0x28f427487010e06) (w 0x22f441288971146 0x228c0b481d9036e 0x9a40e986bd107a 0x512179c6b703b2)) (q (w 0x29ca0a2c381006e 0xd141d9445b804e 0xdcc15b900888bf 0x18b620a8e8d0826) (w 0x1dd61cc8d530d5d 0x9ec60d8df719a5 0x83463d8f031ac6 0x213635d8cb08f2b))) (q (q (w 0x38ca466c21108ae 0x4cc4cb48d9862a 0x24f609a8c149277 0xdac29f833f1c0d) (w 0x265e29c86b09317 0x6c24dfcc970c1d 0x3bf40d949c982ce 0x3aca504c08b13d7)) (q (w 0x4e251ac3991aa6 0xa6a539c0070016 0x87463c4a89843a 0xa74069804d0032) (w 0x1cb40d981b1053e 0x298a54dc3330e12 0xa1c5294ae189fa 0x190469042879592)))))) (q (q (q (q (q (w 0x2cfe1138b3e962f 0x10525daca891d49 0x2a6e3ac84171536 0x2ede3ac872d1eb5) (w 0x1b0a5dfc1610369 0x2ffe0da8bd78e12 0x347a600cd4d0045 0x35fc2da4c078ada)) (q (w 0x306e3a18e84982b 0x2a02630c4750085 0x1b7c7424c798492 0xb1c4204ca38e06) (w 0x32c6052800c9083 0x6fc4094cc19e6e 0x342e4af857e99e3 0x3d12690c2a90991))) (q (q (w 0x348e1b7836b0416 0x3ba69cc20d0bd1 0x235a6a9c5010212 0xc8c0da4d5589d2) (w 0xc1c0b38f329af7 0x3646274857e9aff 0xf342bf824d1235 0x10dc2c7892b12be)) (q (w 0x25b46d18701087e 0x11fc0b4808d159a 0x365e2de88b0886f 0x2c1a3c8c7910afd) (w 0x310455a4b078b7a 0x3d2451e4da98bf6 0x15bc41281c1022e 0x236c5c84dab8a8a)))) (q (q (q (w 0x31042e48b649723 0x15143148daf8bf6 0x2e926edc56f0aba 0x2143c484c911b6) (w 0x25945348be50b7a 0x22cc5d988a30bd6 0x376c74b848b17e2 0x3bcc57581b7022e)) (q (w 0x151405a865b0c92 0x15bc412855d112e 0x1e266618d2b1416 0x2fc445181691b55) (w 0x225c2a280b51d2e 0x20f40e38cc30aba 0x34ac2b788250f12 0x1aec459496590f6))) (q (q (w 0x1e8472b85bd10da 0x22b46d685eb12c6 0x228c564865109d2 0x2d42c589f7095e) (w 0x157444b856b0a8a 0x1e246618d2b1416 0x30c0ee49f792ca 0x16d42b78655096a)) (q (w 0x30e6618d2b1416 0x173c3da87091a2d 0x15bc41281c70bd6 0x228c35e886d0b7a) (w 0x282c31f88b31636 0x30c31a8cc3016a 0x34ac2ae88971b5a 0x222c2a289f7115a))))) (q (q (q (q (w 0x1e2441e887b12ca 0x71c0b08e9a8f6b 0x15bc4128789107a 0x34ac2ae889710f6) (w 0x2e2c3314a698a8a 0x1e143ac87cb081e 0x162426e852d0f1a 0x1ed432b82b714d2)) (q (w 0x2c6c2de88a30d7a 0x30c31a863f1166 0x151405a88ad1b5a 0x20f40e3855d112e) (w 0x21ec2b788250f12 0x282c4fb89651116 0x196c6d78cc31a56 0x34ac2ae8cc3016a))) (q (q (w 0x3d4431e40c392ca 0x187c1398049038f 0x1e2c4ee8b370c32 0x13b43d987ad0ef2) (w 0x17ac3d085cf0d4e 0x2d445985bd0ca2 0x222c24e85450c92 0x2b246d688ad08f6)) (q (w 0x330c50580c30956 0x2594695855d112e 0x228c0b48aa4881f 0x2b24456840f0d72) (w 0x222c061847b0956 0x2d43c4883d12ca 0x282c2ae88970a8a 0x16ba061ccc31a56)))) (q (q (q (w 0x2d432d80c316ce 0x321a207cd2b1986 0x13244128435022e 0x16dc05a80c103ae) (w 0x181450c88a30b16 0x330c2d78d2b081e 0x1cf45cb44ed8186 0x149461385b703ba)) (q (w 0x10d464384a90866 0x11ec2c58a191146 0x225c2078605153a 0x2d432d85af16d2) (w 0x198e6618d2b0186 0x375c62f86bb1051 0x198c26480850d4f 0x309c2db81b709da))) (q (q (w 0x1c242548b090932 0x2a7423d85790f32 0x13a42c5865b16d2 0x181450c88a3016a) (w 0x16bc6958897081e 0x228a276c0c31986 0x16dc0db80850d4e 0x103c3028a19184e)) (q (w 0x30c66185af1a56 0x198c01280c68d4f 0x37ac35384c9194a 0x1e6438484ed0caa) (w 0x12a427485790932 0x2a74451847b1612 0x103c3028c271432 0x196c2d7858b16d2)))))))) (q (q (q (q (q (q (q (w 0x30c6958cc3016a 0x12a424a440f912e 0x13b672b886c892b 0x14cc3c2895f0af6) (w 0xa8c3ba885b024a 0x343413d81e904c2 0x2a9c4b78f4b0d76 0x30c2d78b690b16)) (q (w 0x2d445184e90cb6 0x2092130cd2b1986 0x14cc0a0885b151a 0x1b943c381910f62) (w 0x258c3cc87930dfa 0x262441e8e57181e 0x228c27480c310f6 0x5066958cc3016a))) (q (q (w 0x504331c6bb10d9 0x125413084330a46 0x10f42c585b7036e 0x222c32d8b69115a) (w 0x30c2d78d03081e 0x34ac66180b5112e 0x21b47bd814084c3 0x14cc3c287cb0d76)) (q (w 0x228c27481b7024a 0x12566958cc3016a 0xcfc686825f020d 0x1a44553896f0952) (w 0x50429186a50866 0x216c35d8b6710da 0x6dc6818261092a 0x22b421e858b0b6e)))) (q (q (q (w 0x2d432d85af16d2 0x222c6958cc30186 0x28620a0c897081e 0x196c2d7814116d6) (w 0x34ac66180c3016a 0x5045b58c248283 0x30c05a865b0b5e 0x22ca0a0cd2b1986)) (q (w 0x286445184e9160e 0x225c52d85eb0c0a 0x22b42c5840f1116 0x2d432d85af16d2) (w 0x5046958cc30186 0x9866b881e88283 0x2da475f872f0019 0x2d432d8b6b0b5e))) (q (q (w 0x50469580c31986 0x24ec1cc848f081f 0x1ddc11b8b670c0e 0x5340ee8b691d7e) (w 0x1abc2db85170a7e 0x2dac61385af0a46 0x30c05a865b0282 0x37b2247ccc31a56)) (q (w 0x3a4c422808305ce 0x216c1d986e103ce 0xdcc11b81dd091e 0x14fc357810b029a) (w 0x16dc21885170a46 0x181c2f588ad184e 0x3afc3bb843516ce 0x196c0a08b6b16d2))))) (q (q (q (q (w 0x16bc6618d2b016a 0xea40ee40838186 0xb6c05442378182 0x8de060823703d2) (w 0x1a441a5897103b9 0x103c11b80c10d5e 0x2dfc26380c10082 0x28640418b4d0866)) (q (w 0x3afc39785b7184e 0x16bc5b3860716d2 0x2d432d814116d6 0x8de6618d2b0186) (w 0x14fc0f3814d16d9 0x29428381dd05ee 0x131c06082370016 0x20c2198b4d16fe))) (q (q (w 0x28645b38ebf0c0e 0x16dc2d78c2716d2 0x196c061814116d6 0x20e6618d2b016a) (w 0x98c13380a51b75 0x9945768dba816b 0x10cc5648ab88187 0x1f1424c4141995e)) (q (w 0x15343ce8592829b 0x5a43c88a74846f 0x32ac5e88b8e8767 0x273a207cad90aae) (w 0xc1c3a0448f901e 0x15360e085a6892b 0x98a352c5fb1561 0x2df46d146a78d7a)))) (q (q (q (w 0x1bf63738b468dc3 0x211a39ec08b0361 0x1d064f38865128a 0x26823bbc4e90af5) (w 0x13a42994785810a 0x38f453f88628f13 0x1e8604289d68f3b 0x173a3d6c37f1d09)) (q (w 0x45c29747b38876 0x15ac30747b58a9e 0x259612c8f4092c7 0x14ca4b7c1c11479) (w 0x20c47b49718f16 0x273e0de882c9313 0x1de40da852b0979 0x27de16286fc93cf))) (q (q (w 0x2aa333c6670fc9 0x26764ce82011abe 0x6d2534c1d313bd 0x12ec2994a7f8132) (w 0x2e0a25dc57f036a 0x2c043614a8d82d2 0x2bb66238c5c954b 0x224a510ca210fd1)) (q (w 0x2a6c3614b0191ea 0x2c261a08c08960f 0x1ac258dc3a71efd 0x108a22fc6ab08be) (w 0x1eec3f446ab874e 0xac448b82ac966f 0x2d1e0768326922f 0x27da53ec56d14f9)))))) (q (q (q (q (q (w 0x8ac5ad49f78d92 0x2d3635d8c310b92 0x3cda36ac32f0da9 0x2f7c2634b6d841e) (w 0x73460a4b8b9766 0x1a761c2869c972f 0x2f467598c051eb9 0x178c604cbdf0991)) (q (w 0x288623f8a20981f 0x9a260acbd70361 0x11fc2bf4c4783b2 0x212c42984e9190f) (w 0x1a5c6454cc3909e 0x1d0c0928cbb1c9a 0x1e4c3e687870f32 0x3e64413469789d2))) (q (q (w 0x6dc0ed81d30fea 0x322e25484c08f27 0xa7c15090231911 0x35c655488729a57) (w 0x12400982451375 0x253c3b981b1079a 0x36ae3f2892b11ee 0x3440d786f30291)) (q (w 0x295a379c4f101ae 0x388a6d7c7530faa 0x8c47c044d189a2 0x376e21384251b77) (w 0x5ae0b583e717ed 0x10f46f2cecf11ed 0xb241668cb89bd7 0x14b2164c4150826)))) (q (q (q (w 0x11b44fd4cb99236 0x381e26384c91bdb 0x13242da8ded0b6d 0x254c65f4ded898e) (w 0x388e7798c9a92a7 0x2d32518ca310105 0x15240a34b4d8d6e 0x157475f4e3d822e)) (q (w 0x54c01f4e539542 0x132411580bd0042 0x16dc35884790bce 0x862b58601089a) (w 0x20da01fc1bd0fd9 0xa0c0f44153837a 0x11e664d80228457 0x261272dc2b70df9))) (q (q (w 0x20c3f24e5d993a 0x25ae4b588709cdb 0x28c738ce070b6d 0x2cdc30f4e738b6a) (w 0x20d40de8874966f 0x4ec7af85309d17 0x21ac1bf885c9d27 0x216c041879e9d2f)) (q (w 0x15b46e14e9b8a8a 0x20c455f88288adb 0x15b62b685b69d4b 0x7ac4a1c943053d) (w 0x7ac06f836c9d73 0x1cb4094829f02ae 0x225c00686c31d36 0x157c4228083056e))))) (q (q (q (q (w 0x16dc2b38b87086a 0x2fc04e80a1010a 0x2c1c43d40bf9ce6 0x2e2444b4e9b8106) (w 0x1e2c74d896b117a 0x3a6e3f288f712be 0x246a75fc58b0106 0x1e7c65d81f308d2)) (q (w 0x2d54794882711be 0x23dc3c581bd1052 0x4944244ecb83d6 0x21740b48b55036a) (w 0x3b2c41d4b559056 0x7ac1258b55037a 0x1c2414f829d1212 0x2d5604186c30e5a))) (q (q (w 0x3b2e43c81bd1075 0x25ac44b8b551d15 0x2c1c3848fbc96ab 0x2c1c43880830d86) (w 0x15145aa8b078106 0x3afc422856f0abe 0x313c82082b7017e 0x159c24e855f0a8a)) (q (w 0x21140428f250b6e 0x6f458340bf9ce6 0x2d564228875106a 0x3e32583cb071089) (w 0x92c65c85f50d6e 0xa7429886510032 0x1cb43c585eb053e 0x3b2c36188f711be)))) (q (q (q (w 0x10d4583896b112e 0x157c2a280830982 0x3afc5aa88450ade 0x66422855f0a8a) (w 0x20c00c86b31d35 0x12742c5855f0a8a 0x2fc1b98845095e 0x15b473982b7010a)) (q (w 0x16dc2b38c4f2082 0x662b684c71e4a 0x159c2af8ab91a81 0x19dc07d80ee817f) (w 0x60c35f800d03d2 0xba41778c3116b6 0x18543cf88568beb 0x14c426e810b0bea))) (q (q (w 0x23dc3c58e930a5a 0x2fc2608435112e 0x131c050809d17be 0x15bc64d8c0b0046) (w 0xbd42db85450abe 0x313c00c8c071486 0x66739856d2082 0x2fe44e817510d1)) (q (w 0x1b0a296c28b149d 0xc1c540456d952e 0x215e162829a8beb 0x2ae63f783851011) (w 0xe7c5d4859b0851 0x2c1e1708c588b37 0x1ab40f284730c1d 0x28c4b34b55a006))))))) (q (q (q (q (q (q (w 0x50631f814097bf 0x6c2603c3e303c1 0xdd41bd83e51dca 0x1bf43f087090242) (w 0x101c04186c31342 0xf2c1f186d29817 0x382265cc1a91da2 0x32e43b98a831d62)) (q (w 0x20c36186e51372 0x24c04b8cb9880e 0x105c60583e506f6 0x20c3738753082a) (w 0x45447c4c0b880e 0x39ce04589149c13 0x2f60ad80bd02b1 0x265274dc0990979))) (q (q (w 0x1ad45734ebf8116 0x157475a81389d97 0x3b5e55081389d9f 0xc7c72382351abd) (w 0x3b7e1b283610626 0x3b8e042810b1341 0x183c21784731ee1 0x3bf6189831f1c8e)) (q (w 0xab4789c2db03d1 0x1aba78fc313169e 0x3bf43ca855d2042 0x3c7c189831f03d2) (w 0x3b7c1b2825b06c2 0xf6415a4795814a 0x3c8e04185f69dbf 0x220c4408b2910f9)))) (q (q (q (w 0x1324798c87f110e 0x17a479187e70f9a 0x3c8e04186bb0b92 0x3bf279cc3611fd5) (w 0x106c79c8a6b109a 0x4d40968365063e 0x106e1b08f45005e 0x309457581d11e41)) (q (w 0x6dc7798a58909b 0x1e2621e87889e43 0x3b7c4228f211e45 0xd9408582fd0d7a) (w 0xbc09a812d1b6a 0xc7c7a2841b06c2 0x3b7e12d8f1e8837 0x15a62ab85690271))) (q (q (w 0x226a791c1b70b71 0x20d244fc89f195a 0x227c0b48839195a 0x20cc0b488989073) (w 0x39b43b987cb1072 0x19fc79f8f230106 0x1aec08582fd0d5e 0xc7c1898bd11fea)) (q (w 0xd9420d83611dbe 0x301476748398d7a 0x1c18e8839113f 0xc4c1b0831f0836) (w 0x2f4676786ae9073 0x149c7144cad800e 0x20e403b8cad1e7e 0x181c0f483db1822))))) (q (q (q (q (w 0xc4c18e831f1c8e 0x1de1b2841b06c2 0x141a293c15f10fd 0x8d477e45198a32) (w 0x391c3ca89850556 0xd941b08313063e 0x1e5620d825b00ee 0x67403c85690b71)) (q (w 0x1e6003817b184a 0x296475a856f1e99 0x6dc305823b00f2 0x15bc79f85b8833b) (w 0x180403c8a591d6a 0xc7c723819d1dfa 0x1dc20d8313063a 0x1e61b081b7084a))) (q (q (w 0x16e409c81d71015 0x222c45c84d51542 0xb1443d419d800e 0x227c0ce48399172) (w 0x230c76b419d800e 0x1c44f86af1e7e 0xc7c18e83130836 0x1dc0ce4c1186c2)) (q (w 0x1c44f86af1e7e 0xc7c18e83130836 0x1464357419d86c2 0xf4c03c4cad97aa) (w 0x27d424985c880f3 0x1e477149f59902 0x1692714cc110106 0x227a51dca3b0ad2)))) (q (q (q (w 0x1c51d85af000e 0x227c6e689a0913f 0x3bf411a860b0476 0x1e420d810b063a) (w 0xc4c1b08e470106 0x1e5418f8c11108a 0x1ffa03bce2900ee 0x14cc045880709d2)) (q (w 0x26244d0878b1e0a 0x148c792460b8106 0x12342b484330d5e 0x10d4305807300d2) (w 0x7a409c83d907b6 0x18044fa86bd0bd2 0x172471480770c06 0xd94085831d0d76))) (q (q (w 0x1e40ce841b000e 0xc4c1b0831f1c8e 0x1ce6088795108a 0x1de1d086071c8d) (w 0x1dc1b78e391e0d 0xc4c18f81e90742 0x272441e407780e6 0x45c0d9407990da)) (q (w 0xc7e5eb8906833b 0x42c1b582fd0f45 0x106e659899486c3 0xe0ba80030361) (w 0x3df22b4c46b167d 0x2b9c5bc460b8732 0x1e561cc83170d16 0x1ac2403c6a315cd)))))) (q (q (q (q (q (w 0x337244fc3a30ade 0x8346698007193a 0x76c171842893eb 0x2b9e6c586569477) (w 0x132259fca0b0d61 0x13225bccc011956 0x35a2608c14f1c42 0x30446008b81027a)) (q (w 0x8c016820d054e 0x38a66e88e269c43 0x381271cc5391955 0xdbc1b58b850402) (w 0x31ec3378f069d9f 0xe7c1b7836b1b7a 0x74c2014ed78046 0x7a41008f0c9dbf))) (q (q (w 0x3b8c3c289d69dc7 0x1acc35a85c50f2a 0x10a40db8f030216 0x3bf6011839f0846) (w 0x3eec6db83492005 0xe7c78184231dfa 0x35a45bc4efd8046 0x388480d8bac96f3)) (q (w 0x2de47198c111802 0x400c1a4868d1752 0xd941068db7054e 0xb74011839f005a) (w 0xbc71b800c96f3 0x32c2608c2b50992 0x350c0728c11004e 0x1c525bcc02316f2)))) (q (q (q (w 0x3b6c6a18db70d16 0x3bf416e82d716f2 0x8c1cf8ed71116 0x42c6e689948e2b) (w 0x2de642281b703d6 0x1ab4608c5db0991 0x3886011839f1963 0x10d46f28f051329)) (q (w 0x21142a284c912ce 0x3002719c1b70216 0x2ea47198c019822 0x8a40f4828305d2) (w 0x8c1cf82b7020e 0x1db2719c36503d6 0x242c3f787f12046 0x1acc5bc82c71912))) (q (q (w 0x159471084c90d22 0x172c1f0884503b6 0x30040a784230802 0x38cc214820903d2) (w 0x242e45c8023073e 0x2a8c5bcc1e31dbd 0x38cc21484231216 0x242e1b28023073e)) (q (w 0x300601190011c41 0x8c5d48c111611 0x79410a8c0103b6 0x10a2485c02d1216) (w 0x3fc45388aa316f2 0x2de61b2802d073e 0x18446188e514e5 0x2de2600c02d0152))))) (q (q (q (q (w 0x30047f88d110692 0x2ea25bcc365073e 0x1302600cb590182 0x11cc2ed81db1b86) (w 0x8541a48b09159e 0x2de4600802d03ca 0x10a2644c0231216 0x76c6e1cd4f0456)) (q (w 0x242c5bc8c011912 0x3b6a485c023073e 0x2ea42148fbb0506 0x2de66a1839f1a9e) (w 0x266c5e88db5136d 0x8c6a180e5073e 0x2bfc14d490b9216 0x22e41e48747126a))) (q (q (w 0x34aa3a3cfe910da 0x1d1a57fc29b1cfa 0x1d1e17e81eb07c2 0x3006011855d1aad) (w 0x32263fb8e751d7d 0x2034417808b0339 0x253c6ac819d8fe2 0x74c6448aff0e56)) (q (w 0x2ea415b81b703b6 0x21143a388c316b2 0xe7c1b5836f03d6 0x1d1e4858c010046) (w 0x2bfe2148229163d 0x3f8c2ed821112ed 0x1d1c1b586b31e0e 0x8c1cf890b06de)))) (q (q (q (w 0x76c56289789803 0x18042ed8c011a57 0x1d1c3598f071fc6 0xe7c485836b06de) (w 0xcec11547478046 0xe7c5d484291a9e 0x7ac3598d628457 0x92449a8883053e)) (q (w 0x32cc4e489150e0a 0x6dc0e9882d197a 0x3e5c42f8023073e 0x242e38a88450e8e) (w 0x2ea41418c730805 0x2722485c0231216 0x20b465e8cb30f92 0x108c0db81d307c2))) (q (q (w 0x1f2642f839f0852 0xbf43e48f911215 0x1c5442287470046 0x2bfc0db841a8f93) (w 0xdac6a1810b03d6 0x8c1cf8f970f92 0x1f2638a88450e8e 0x165c43f8f571aa9)) (q (w 0x290c443887d0b16 0x364c2ec8ecb0aba 0x277c1a48b09159e 0x8ac141810703d2) (w 0x2ea42148b791a9e 0x1d1c42f87c903b6 0x1c56011839f0e2a 0x15ac58485db1a55))))))))) (q (q (q (q (q (q (q (q (w 0x10a42db8dc3020e 0xe7c51d81db1752 0x8aa3a3c88b1a86 0x1c5464d874703b6) (w 0x6dc7cb841a8457 0x2bfc76f84228837 0x78c0f282010452 0x8d47fc47478736)) (q (w 0x78c0e9840316b2 0x1d1c6a181e51ac6 0x24c23a3c39b0456 0x79438a87471c46) (w 0x1d1e38a8c9b0736 0x12623e4cc9b0e29 0x221e55d8bad085a 0x25f4297849d1b9d))) (q (q (w 0x221c6a68545081e 0x1e1c44b8dff049a 0xdac38181330216 0x2943378f8f001a) (w 0x275c688820b010a 0x22cc72b88a307c2 0x1ad42118d29036e 0x255c5188a670d66)) (q (w 0x21b41cf81e92006 0x22b414888c3104a 0x2c6c6878d42881f 0x282a485c3171d9a) (w 0x17ac4598d4d0916 0x27cc2ea85d30b7a 0x131c21a8a5d0e06 0x2d6408582a70992)))) (q (q (q (w 0x3444783834906d6 0x20f4456839f03d6 0x277e48588bd14d2 0x350c3ba833f16a9) (w 0x20f40e2890b13be 0x21b41cf840f14d2 0x1dd2207c8c3104a 0x350c4ab80e51c52)) (q (w 0x103c1068c7b1e06 0x2d62207c39f0522 0x7ac7dd8d631f22 0x1c143598935053e) (w 0x22c48a80791fd2 0x6dc0e9883d02ce 0x103c4228b1f058e 0x22e4445886d1016))) (q (q (w 0x8ac3a387c9073e 0xca45d4422b8e2a 0x7a2194c22b1e2e 0x8ac1cf8329201e) (w 0xadc2e587d28653 0x228c0458e810006 0x1ad4436880b1166 0x103e32d8bcb0d66)) (q (w 0x19040f48f171b1d 0x7bc45647158caa 0x16b43b18b4b09de 0x6b444b8adb0b16) (w 0x904123810b0656 0x39e414f836f1ac6 0x228c38a82b7083e 0x22f443688bf0d72))))) (q (q (q (q (w 0x257c41e81d9104a 0x1e438289350e02 0x74c0ed880b0116 0x239444b4715836e) (w 0x198423d88ad1632 0x18d4699861d0b7a 0x24241e782b70caa 0x24d438a88b31fd2)) (q (w 0x1c04382892b13ba 0x20f4045816700f2 0x21b440588bd104a 0x7640e9840f117e) (w 0x1c561a781b703b6 0x1d1e1ca8f170849 0x16d477b82eb03d2 0x8ac19487150b6e))) (q (q (w 0xcfc7598c128653 0xe7c1b28315062e 0x4e429c8976862b 0x18945d9414f829e) (w 0x2c0548715898e 0xb47ff8ac9029e 0xc541b581071e4e 0x2a8a054c39f05ea)) (q (w 0x2d6419d83491d66 0x2d62054c39f0152 0x10a20a7cd731aba 0x53c0548ba9164a) (w 0x176c32840a9873e 0x34142cf8979095e 0x29c40f485e514d2 0x2b142da8e070052)))) (q (q (q (w 0x6720a7c2eb0b6e 0xa7c395894f1392 0x6740428714833b 0x401c5c686511912) (w 0x103c53285dd0ea2 0x53c0db81d903a6 0x21141a782b705ea 0x29920a7c0a903d6)) (q (w 0x189410a8b531a56 0x1d4426484c10052 0x2a40a786570caa 0x2a611588450652) (w 0x53e0458f6d1e09 0x2a431581d3124d 0x59c73940a98456 0xc56037875e833b))) (q (q (w 0x2ea42148b251ae5 0x222a194c39f124e 0xd843b940a98152 0x2ccc2c28dfa86c3) (w 0x83432084c10c22 0x195c4c686550ea2 0xe541cd81e9073e 0x11bc6ca440f85ca)) (q (w 0x18fc6c986111346 0x1afa2cfc6550cae 0x366c3948acf100e 0x3b4c1a4859f0b8a) (w 0x1954145862b03d2 0x10a4781865703a6 0xb94445840f12ba 0x2e02054c22b0152)))))) (q (q (q (q (q (w 0x389c65681391ade 0x1a3415186bd1c5e 0x7a41fa8d8f1216 0x8046db820b041a) (w 0x2e14767807306d2 0x2a423c839f1186 0xda42ed8aba8457 0x262c29e8d6f00e6)) (q (w 0x157465686b1159e 0x167e35e839f09ae 0x40043488c0514f5 0x21f22eec59b03b6) (w 0x299420d8815022e 0x177468886ad0bb6 0x230c1cf884503d6 0x167c115859b03b6))) (q (q (w 0xdba115c0a908f2 0xe7c6a1841b80e6 0x2a423c822b0b3f 0x2a2115c0a90d6e) (w 0x389c7ff45dd8d6e 0x363c4ae81071bea 0x177471f81e907ea 0x37cc03b8e1f06d6)) (q (w 0x8ac054839f0b3e 0x26544818138820f 0x7ac70f810b1bea 0xadc1b4836b1fe2) (w 0x31740f484230626 0x21141b3859f992a 0x2a40ec81db036e 0xf545a743678456)))) (q (q (q (w 0x2a41b3895d18ba 0x103c44543678456 0x22c73f440f8456 0x202c41288a3112e) (w 0x18447e885dd917e 0x190435e8ad908de 0x6dc32b86550c86 0x7a420f81d903b6)) (q (w 0x22f4445839b072a 0x2a41b3840f108a 0x2a430981070456 0x2a605486b70456) (w 0x114c27f81330a85 0x8ae3038d24820f 0x16ba1b3c41b06d1 0xe841b3439b8abe))) (q (q (w 0x3f544bb4207840e 0x20ac0dd87f8881f 0x6ac041441b8bae 0x175e0dc8d168357) (w 0x26d22f2c397147d 0x1b2474646138012 0x1c5667580828d23 0x2c4200cc1d70031)) (q (w 0x166c5bc46c78d8e 0x1d462178a9e8e53 0x20a3e4c2391251 0x3b429f42f385e6) (w 0x170e2e180828fa7 0x6b2207c007081d 0x1b2431641ad822e 0x1b262948e928c5b))))) (q (q (q (q (w 0xf42403cb2b14c5 0x6ec21b43d198ce 0x3d60e280f4886f 0x71620380830829) (w 0x326a20ac02f1c71 0x317404147158e2a 0x1b16362873e90fb 0x6b239fc0e50fa5)) (q (w 0xb9442241ad8372 0x201e22988068fa7 0xf42481c2dd1339 0x26442243d18d2a) (w 0x24a621a85329217 0x259a4bcc2b71d81 0x259a4c5cc83193a 0x74c2d9499d810a))) (q (q (w 0x1bac39882d4936b 0x27240b38a4685ab 0x24c2375c1b70132 0x16dc2398e65200a) (w 0x2a41f0852d0dd6 0x326c3158b53108a 0x218464d47318046 0x1ad418588bc90c3)) (q (w 0x22f20f7c04503de 0x34cc2de89df8d6a 0x16640f7807f0c6a 0x21b445988450b2e) (w 0x7be4aa889680ff 0xf3c150807f03d1 0x24ac4ee89351b1e 0x59c3808705056e)))) (q (q (q (w 0xfac1f489c9033a 0x76c37580991016 0x3fa43988861036e 0x2114054862b10da) (w 0x2d4c4568599107a 0x326c2cb85950866 0x7bc412407f8046 0x1fe35e807e83df)) (q (w 0x21ac21e86330bad 0xd8c64b86bd112a 0xab44ae882303d6 0x366c140852d03b2) (w 0x19542db85eb1156 0x3bdc32b8dfd16a6 0x1654054883b1432 0x1fc17285970b32))) (q (q (w 0x337a1f4c0231936 0x7bc156895d06c6 0xa0429681b703b2 0x19542db8d1f1b36) (w 0x3bdc32b8dfd16a6 0x1fc17283e91432 0x165c2ca80a9096e 0x7ba03fc0231936)) (q (w 0x7be0db81d903b6 0x16d403fc6b900fd 0x211432e8d3286c7 0x225c4fa869f1632) (w 0x17ac2118a0506e6 0x195c31a828b0c86 0x21b425b82eb0caa 0xfa6054808d0a8a))))))) (q (q (q (q (q (q (w 0x165615b890912d1 0xf844228fe90799 0xe542ca8d8f1e06 0x1f5c49a83e903d2) (w 0x1c0c382892b13ba 0x2344e481670e02 0x76c412883d1016 0xd8c0db81d903a6)) (q (w 0x1af443686490152 0x172472188bf1166 0x326c35a88bd0d72 0xd8e03f85af0046) (w 0xfa60db81d300f1 0x184432485950cad 0x18ac25b81ef0ab6 0x59c0d88705126a))) (q (q (w 0x6dc43681d3107a 0x16d40ed880b011a 0x1fc64d83630b5e 0x165601180a9117e) (w 0x18442ca8b5f1165 0x7bc3158a050ab6 0x2a425b85b503a6 0x326c45f83630b5e)) (q (w 0x1fe35e802300fe 0x22cc45e89db1bd1 0xd8e4ee88a30bba 0x1740f783df10d5) (w 0x2ac106835f1bae 0xac415680850052 0x2a425b9037108a 0x76c0e981b700fe)))) (q (q (q (w 0x24cc0f745958846 0x1c041b188bf108a 0x12dc140828b0b2a 0x7640db807f0152) (w 0x8c64d82eb03b6 0x8c64d82eb0caa 0xd8e7168a0483df 0x1f041b18c2903dd)) (q (w 0x163c2c684d30ebe 0x5a40468da30dc2 0x228c41e880b1166 0x74c0db807f0152) (w 0xbac135864903b6 0x225a0f7c0231936 0x22fc412883d035a 0xbac58681ee835b))) (q (q (w 0x1d7a0f7c0231936 0xc521b1c58f0b1a 0xd8c2bd819309ca 0x1b5c01a801f0872) (w 0x91c66481e10616 0x202c7e6886d057e 0x1be41368825107a 0x1bec38188a3132a)) (q (w 0x6cc380895f1256 0x1bc13885f0862b 0x15ec0c984e50cc2 0x22b46ff8cc916fa) (w 0x20f44058fcd10da 0x3c0c31f8a05117e 0x27cc18a88450caa 0x1c0c37d892b12be))))) (q (q (q (q (w 0x7ac08581b30e02 0xf8419d8f1706d6 0x7640db80a91b1e 0xcac03f88a303b6) (w 0x74c31581e9072a 0x64e0118c9b03de 0x134c01b836303c1 0x168a01bc18d0176)) (q (w 0x1ac05d84d30022 0xdc2be847b00d2 0xbf409a8cc9001a 0xa7c0f5836906de) (w 0x24ac4af86ed126a 0x1c04382823f0482 0x3f3443683e9122a 0x6dc412883d1016))) (q (q (w 0x1fc0c188a303b2 0x7a41ca88d90656 0xadc0f781d30c56 0x326c17280ad108a) (w 0x2a425b81db0046 0xdc0c986be806f 0x211201bc65b00fe 0x22b472186dd0b3e)) (q (w 0x3dc36583730882 0x4d4099800d008a 0x137427785430216 0x134c21a857f12b6) (w 0x16342a2895f0dea 0x1c04381896d0b1e 0x317c23f8da30dc2 0x20f440588b302d2)))) (q (q (q (w 0x2a401b86bb104a 0x76c0e981d9036e 0x1fc01188a31936 0x1adc1f5886c806f) (w 0xe2c05b81e1031e 0x3443798393028e 0xd8c3bf8781021a 0x1bd4269857f0856)) (q (w 0x16342a286fb12be 0x1b8438087030b1e 0x5a462f847f1b46 0x209441e880b1166) (w 0xdc45e86b3117e 0x74c0ec81b70152 0x14a403f88a303b6 0x1b41268052806f))) (q (q (w 0x10fc459886d1236 0x1adc26784d30972 0x22f4380897d0d66 0x5a462f854f1632) (w 0x209441e8897035a 0x202c0468037117e 0x6dc03f80a91146 0xde0ed81d303b2)) (q (w 0x1a1a029c1171031 0x202c74c8c9b13ae 0x2a404c808d108a 0x109a035c085006e) (w 0x8a036c2d713ae 0xa2c066406b80d6 0xdc5e240ad8512 0x7ac37181b4816f)))))) (q (q (q (q (q (w 0x1ac3a3836b0216 0xdc51482b7072a 0x7a4430833b0d0e 0x249c2e1886d1cae) (w 0x1fc01180b7006e 0x8c53481e88047 0x8e01b8927016e 0x3fea01bc1bb1061)) (q (w 0x8c23c406b9cae 0x1fe38580a88047 0x24c41a48d110e8d 0x172c03f859b1752) (w 0x2de0c48023073e 0xa7c395894f0bad 0x25ec3a3884503d6 0x10a44368931056e))) (q (q (w 0x8c1cf859b1752 0x230c412870b0312 0x2dc01180a9115a 0x3361008844816f) (w 0x24c42ae8349159d 0x2ea42cd839f112e 0x62405b807f0046 0x3460ed8aaa816f)) (q (w 0x36dc485418d8152 0x2ea449887470692 0x8c1cf80a9031a 0x634068859a831b) (w 0x62401180a9016e 0x29a441e40b79172 0x10a4518822903d2 0x34605b8023073e)))) (q (q (q (w 0x34606880b715a9 0x74c3948f9d0151 0x8c06880b7107a 0x211404c80a8816f) (w 0x7a41a487471b6e 0x2ea41cf84290506 0x36dc42289430046 0x7a43a381eb0692)) (q (w 0x10a415b8ba90506 0x34605b8023073e 0x6364498deb114d 0x2a42a28deb0aa5) (w 0x2abc0c68d4f1d7a 0x350c11a86ad0ce2 0x8a41b7810b14d6 0x15142ae839f0852))) (q (q (w 0x2dc01180d1143e 0x1fe45c807f0152 0x8c69f8c5b16b1 0xe7c788807e816f) (w 0x394c09c40d18046 0x2ac00580d106d6 0x28ec76c8f031206 0x1fc05484b705ca)) (q (w 0x8c1cf8db51186 0x4e60ed8b3a81a3 0x63603f83290045 0x6ac0db85210151) (w 0x63417288450046 0x3ae41b7419380fe 0xb944228cb30326 0x4e405484b7056e))))) (q (q (q (q (w 0x63401181ab073e 0x34461940a980fe 0x2a45ac827d00fe 0x37cc03b41398046) (w 0x74c6b0802300fe 0x6340548b590676 0x1fa03bc02300fe 0x99a0c6c0a90cae)) (q (w 0xac45e8800b188a 0x2dc0f480d10692 0x1fc0c68607119e 0xda401680a916b2) (w 0x8c1cf807706d6 0x78c09c8aa2816f 0x2a403b8a53016e 0x8e011839f00fe))) (q (q (w 0x213a03bc2291c81 0x31fa03fc819022a 0x15c0d040a99f9a 0x21aa02bc1870306) (w 0x84a05bc8110722 0x8d462c407780ee 0x5d442f40d19886 0x5d4643413990fe)) (q (w 0x6362ed86b0830f 0x245a0c9c3851141 0x3ff40d841a184b2 0x45437c41ad9bae) (w 0x806030849a83df 0x2aa138ce091029 0x228a18ac0090016 0x3a5c42343299aa2)))) (q (q (q (w 0x21dc1bf88b686c7 0x9c442f438b90aa 0x2172138c87f1096 0x21c443787f90de2) (w 0x26444243938106 0xe7e09580ee872b 0x22e202bc0570335 0x3c4a0cdc8251b5e)) (q (w 0x330415a43e985c2 0x10e605389ae8857 0x32406381c908e1 0x845f985ae88e3) (w 0x17ec5af8da91882 0x19a417e894c88f3 0x126e32d85bb0b8e 0x1e1c2bf88e10275))) (q (q (w 0x13a4380870312be 0x133e28e8bf88973 0x2872272c4dd0a5d 0x17ac78745218a3a) (w 0x163e4f287e08b1b 0x27ea2cac26d16ad 0x232c2db8f2514fa 0x167e5758ce68b37)) (q (w 0x19f22d1cc5303b9 0x17142aa45c38d46 0x2ec419084ff020e 0x17ec2678b6889ff) (w 0x171e4928a588aab 0x14ca2eec3a31d69 0x50e274813b0286 0x117418a85191a11)))))))) (q (q (q (q (q (q (w 0x17c62f482b50056 0x105a315c43d1c21 0x5d44144633837a 0x6ec41a465d82d2) (w 0x1cec0d746619006 0x20b41f3886e8ce3 0x1a7e27481868d0f 0x279a36ec56f1eb9)) (q (w 0x153c6d746e1929e 0x1bae1248bf68dc7 0x24ac72687af0f61 0x1bc638186df0e02) (w 0x15e2379c9411ca1 0x70c3ff470b894a 0x70c54d472990e2 0x21dc04187f3100a))) (q (q (w 0x21bc2d388128e63 0x104c348838a8e77 0x2e8441347478106 0x1b84685475f98be) (w 0x26423f8e6d1312 0x22bc59488a68dc3 0x1dfe44988b5113a 0x226c446862b1131)) (q (w 0x184471462b9142 0x1cbe39788e50992 0x2daa3d7cc8510dd 0xe9c67c47c18cb6) (w 0x23240ba84b890c3 0x129c30c44b9822e 0x8742e8488d893e 0x10c40a048b5844e)))) (q (q (q (w 0x13d42ac853e8283 0x219c2de886489eb 0x230e67a88528ab3 0x17e2470c2a51889) (w 0x1de425e45f98f6e 0x1c86390825291c7 0xdc2481ca7d1431 0x8ec23b490b9c0a)) (q (w 0x21dc0e188048477 0x1fe45cb8cf088ef 0x70c5cb87ee900b 0x201620d88050382) (w 0x1d8e27486970ec5 0x2e9248acd8910e1 0x5d42bf49278bd6 0x8c43d493389d2))) (q (q (w 0x250e0458a9a9283 0x1f6426349558586 0x233635b88cc92db 0x16ca4bdca330c21) (w 0x106c4bd86a91de2 0x276e11c8023036e 0x183c216844f15b1 0x27d635d849893cf)) (q (w 0x1c216844f0982 0x19543218498889f 0x396c50ec0071516 0x18441cc86bb03d2) (w 0x25040118083089e 0x276c11c83730d7a 0x1aec4f349db919a 0x233411c86bd13b6))))) (q (q (q (q (w 0xd9c35d888693b7 0x1832443c007040e 0x271a227c887089e 0x2c2a306c3671b6a) (w 0x18346b58611046a 0x276c00388cd089e 0xac59948878d7a 0x2334227860d110e)) (q (w 0xae35d86bd13b6 0x3bca227c1c31015 0x113c37e460d836e 0x250401180830fe6) (w 0x954632488786e6 0x29c1058f370566 0x221e0118887108a 0x276e44380a71c39))) (q (q (w 0x279e4008b291005 0x279a519c7290386 0x25543ff49439286 0x225c0418a331286) (w 0x1b0c4a089e5108a 0x20c4ed87e50f96 0x22f435e88cd0046 0xb41b449438d6e)) (q (w 0x221c4a182fd06d6 0x9c4db48878d76 0x26de25589f49287 0x1af40038a8b0ca2) (w 0x3812015c8870056 0x19461b783710472 0x22ac45385871035 0x161c3aa88b88b0f)))) (q (q (q (w 0x8c04186c30eb2 0x383c41147559282 0x221e44a88bb1142 0x10ec25386810ef5) (w 0x10ee09d8d1d0d32 0x206440b8821103e 0x1e2c05988870eaa 0x1b9c3ea87c71312)) (q (w 0x1b0c3ac85870056 0x12dc01180830d7a 0x129c3bd46819282 0x207c2a585471a3a) (w 0xe445804699902e 0x19a23aac6990a9e 0x5bc7438bcf0b9a 0xccc1c68143008e))) (q (q (w 0x385447a896f1536 0x208c45b84e9058a 0x1d5444a88bb1142 0x3c1a785870d02) (w 0x253c05983bf1282 0x1cb43ac89890f16 0x1f2c37387c70d86 0x8c04184b70fca)) (q (w 0x208a0a1c02b0d7a 0x1a6421d45878382 0x161c0e08819103e 0x50c44b88bd194e) (w 0x1b9c3c587c70faa 0x250401180831312 0x12dc422802b0166 0x280a0a1c6bd0d6e)))))) (q (w 0x1c5458be3136e 0x50c01580a10d7a 0x2e5c59e82848287 0x28400381d71516) (w 0xac0a1803b8076 0x287 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5679292589441038801361746496987143),(1,2312459644815663473045342135779342),(2,220453289410566),(12,113811332997265),(15,127242025229758921382625287),(16,136904701501641),(17,1581239),(21,7896138811487173083271),(25,8523328107792261324935),(27,981870486713802769),(29,113809722318983),(31,11806492703664504242205),(41,981868287690989591),(42,71333560143779537324466315),(43,544759510679549847462585991314),(53,981886983817371675),(54,869290946961080462),(57,1121499123834839191),(59,8892371075109162901638),(60,1288131758478589966),(62,774704907479539853),(63,981884784526180375),(64,544755279439118145865691332752),(65,1572993),(84,12766200861180407791708),(86,72844754293769922898231441),(87,117659959230615),(88,74962293200719306162569384),(90,1053956124741828779),(91,9150422813657874776121),(94,65288783350142316842197135),(95,1080983769819512859),(97,1053956123936522411),(102,100616656707630),(104,1040455770481967273),(109,127242468005662085500534803),(116,1288072927291637782),(122,46524764912514075155380629188968103953),(123,5679292589441038684265956960772106),(126,64383048328715367900954771),(129,4949432886693967323635782427803794),(131,8966158069548157690003),(140,7600743172038122463310),(147,118477903405421912725274630),(151,118207768879242),(156,981897980947316763),(157,12618090910408166268998),(158,9187568539678377894089),(160,9187564045424532250829),(161,614087780616315269014684549255),(162,693263046242609798072292769809),(166,1053962174069301386),(167,74961296707196870690463759),(169,1080949679992610849),(175,846820508149126327687409426454),(181,4722776346173823598621),(187,27203745788116975902408719),(191,8080516174183870578843),(192,119857237680263),(193,119859250954395),(194,8634116679520659103951),(195,12765628834200420999227),(198,9187518998981891260583),(201,9150566894760553275417),(202,118760209195161),(205,124524967775502346167525408),(206,17833426938439130822189073),(208,71032878224385271357874344),(213,136905372213377),(214,10552519497145680920590),(215,157232310468630),(216,157232310468622),(217,157232310435854),(218,157231907782670),(226,1441187618913386528),(227,33853944681715447718035462),(229,1121502422637977753),(231,1414234198319259698),(239,911232676960712175905661231149),(240,222104838832168),(247,16624464202816157068238862),(255,1288072926284922897),(256,1053962173398212751),(257,792729753027223687),(259,1121499123834757255),(272,891425031574052344718489616454),(277,136905372328105),(283,28110809218344600782209049),(285,128102769434758),(286,869290946692645017),(295,17531121683048928624328710),(304,8892389088408227872910),(308,117659959230487),(312,539804123671144487382124445728),(322,61661120461090940959932552),(323,136905372786861),(326,13208620921142909927527),(327,222658688614417),(343,16712081522),(356,960738189273935717818408632337),(361,33851841631294956146851856),(362,33852284366665173325643792),(377,963873136809615489),(380,8633913992243559088167),(392,34456525915544701768908806),(394,113259563843727),(397,2089306092919755649107823954173966),(399,576510784042172430),(401,1292580927314640918),(404,128657490829387),(419,4462605538603907146411177665495180),(432,55617339787097661344317466),(433,9150449853955188408377),(435,1121499123901980838),(453,9150666030035837517881),(457,65894058092349051057471520),(458,1080977167783157775),(461,14765711513),(462,1094496220117393614),(463,64987511238522682488291475),(469,869290946088640665),(472,136901614207129),(473,27506272499037494252404765),(474,1116998273120755879),(475,1116998273120780440),(477,1116994424628682904),(488,1080990362527006776),(500,132503232192687),(504,2250764014361208225820),(519,113812742455435),(520,96718788444595699669467183),(522,126458401448087),(525,105563586428961),(533,932341341542989970),(539,264946674679556897827469893649),(540,118211392954503),(551,9664208929),(556,1040455773166362759),(557,1089990971020664967),(559,75264192533143952200892568),(568,60150553536432805996773516),(571,1080969473349779489),(572,1121528814138876111),(574,27506272503543844001349638),(578,32039965665507386935296006),(583,1116998272919207993),(586,284752808613771781502900035606),(587,130305953980587),(589,111834013960417611940257874),(604,512541936239165140412072722457),(605,7018560560291902968519433935601686),(606,1504245711217672206),(610,113813011087375),(615,1085495068377948360),(616,224307956056143),(619,968376736571383955),(620,71335294362919492103053487),(626,1540347076943732758),(630,119859250954267),(634,1094492921246458006),(639,8966171580347039801491),(646,112443752355270242096021554),(652,1103514964244193426),(656,9187559539076595622088),(659,6937153602761000305435512970862614),(662,130307833176253),(663,1540279456911474710),(664,1540279456911376406),(665,1540278906820018198),(678,10551929466764516515865),(680,74962330121229603585056975),(681,1035907086716551247),(682,9187568552323835470024),(683,136903762043084),(684,8634112156672665083962),(691,14564294809),(692,4427691511730084937772),(694,576490992228941846),(696,1121502421899804825),(700,1558296054712647754),(701,1558296054712647706),(702,1558296054712582170),(703,1558295504352788506),(705,133055739748507),(707,1116976278525190177),(710,1612416770911297606),(711,72541969292404120854429728),(714,32038452901873012317683722),(717,932341340871794833),(719,118208238690449),(720,6936839127603273488371326264623110),(721,616559126411297644121521619088),(722,75264561576132710787383496),(723,10551929466763308433433),(724,3247018808627060539418),(725,932347389125427371),(728,10738180185),(737,75264598438093461523153074),(739,1121501871070216225),(747,1288077326143430681),(750,136905573720217),(754,100617461899411),(760,183352873175096813881935953072467216303102497362477200),(762,4722884429266077171738),(763,576504186167099414),(764,15053083657681976754216),(772,14497095837),(773,9187573055923462529205),(774,16711393313),(777,8486470650642897944723),(788,69521130762129821020127264),(789,59487983428382150590640564383324520527),(790,96722588789153246367678496),(792,1058457524674879630),(793,11806492703664302850077),(797,4021867631414115401768),(808,8597025012095827361942),(809,1085495066498539680),(814,102265051111451),(816,1053928084376207393),(817,1925178),(819,576524531696025650),(824,3394610782210772647958),(825,134704335896755),(826,131955221340321),(828,539804123670973337397513945110),(834,1675403390463221812),(835,7600923335263932358715),(840,11806425149670160719904),(841,1121522765750984904),(843,104878779481598909382877239),(845,13872496542763753201720),(846,4722911482202137485337),(847,104576326629737570555781179),(850,75264524642109967228846280),(851,1053962721006289067),(853,1121502422705283248),(864,8855202846491604951089),(865,3539072),(866,544997684231733304),(867,11806461178465904492561),(868,103371201177185291808202822),(869,213856219643910),(870,120410415939723),(871,216055242899462),(872,218254266155014),(873,213308745809960),(874,34456636623030742931537938),(875,222652312666118),(876,224851335921670),(877,224853617901608),(878,1121528813870055577),(879,3449143),(880,58032387354609374378450970),(881,124528251295933721028591641),(882,3547451),(883,3383424),(884,216057524879400),(885,4722848401019082498074),(886,3481873),(887,220455571390504),(888,710635919714376543991970873366),(889,34758794277440158672560150),(890,3449113),(891,3547417),(892,1734183115005916004366),(893,3416349),(894,576496490189815840),(895,3383583),(899,576504185160417297),(900,3547423),(901,1558295504352813130),(902,7504788693721075031186426613301288),(903,3187015),(904,3186983),(905,3186987),(906,131953811882113),(907,218258695880776),(910,3318087),(912,14905446625006609326090),(913,7969961813828170825811),(916,981890281547448353),(918,3547439),(919,1040450275608486086),(920,130875075275209289555632142),(921,3186995),(924,3383607),(925,708163969235181989925675720736),(926,1288055334098911249),(927,118761685672083),(928,6125867125761287662362824324538382),(929,3547447),(930,4722848401019082522671),(931,6490985163970653630572395663581216),(933,13208332681418425950255),(936,9187573055373639868629),(939,38688024556625685391785998),(940,3547457),(941,3318109),(942,3431472739662302363654),(943,86444911419900391755874318),(944,1288077325875019802),(945,36574249208860685067837495),(946,8154384220769223819403),(947,224306009833544),(948,7896138818633998917771),(950,3210003717241516040217),(953,70370891874326),(954,1121515066753458342),(955,12765664863547799822362),(956,3514703),(959,7505090788874315469965556129333298),(962,78623671582742),(963,3449175),(964,103367400792108542871592982),(965,3514711),(967,9187573055923462799541),(968,1292583126337929242),(969,86445317365402086047965238),(970,9187573047676252905653),(971,3514715),(974,10552519497145680920598),(975,576509136654090295),(976,103915594293263),(977,576493741612089370),(978,109413756493959),(981,1080977172481572918),(982,11437526309087952166950),(983,927847086555775009),(984,11585073225236054728730),(985,13208337187768711700553),(986,1540297598853333017),(988,864770297587572761),(989,3481963),(992,1121528812863561843),(994,14497194187),(996,1085496167889313961),(997,3416435),(998,3449203),(1001,132504104607790),(1003,3449209),(1004,9150670556728431042760),(1005,9150670556728431050952),(1006,13758627997),(1007,1310813),(1008,576496490458251296),(1009,2629943),(1010,3408000),(1011,3440768),(1012,3473536),(1013,38689869442725882091987023),(1014,96718788228419618752167965),(1017,1080969473349263407),(1022,10469253145),(1026,12886081569),(1027,4929219814729685833611690047226006),(1031,1116992773347090489),(1052,131954280636463),(1055,819750799357165583),(1056,1360149213027319825),(1057,6288141257870824840332470433357874),(1062,136902620717201),(1067,11142342363015744405542),(1072,1121502422638174368),(1086,103916399558785),(1094,199018786078797),(1103,136904768413849),(1108,846824135369716858559388114966),(1114,1612345298024603689),(1120,2629919),(1121,8634112154473641828406),(1122,2941231),(1123,1396163716999209010),(1124,1288079525166710806),(1125,113813010899089),(1126,1040445325926916231),(1127,9187564044322335940742),(1128,1094503917571219657),(1129,1035947773545725979),(1130,13893189647),(1131,576511335945879578),(1132,968375087236817043),(1133,3481959),(1134,4722884455657577693222),(1135,576527279736946744),(1136,1085496714558005391),(1137,1932087675817869326),(1138,127008023109834),(1139,9150666051479267770566),(1140,13892804747),(1141,129206509478030),(1142,113812742217863),(1143,1058448728514674830),(1144,11142297321521979711530),(1145,828762948495392903),(1146,11806425149669892284448),(1147,3506304),(1148,576510784042172438),(1149,932341891634348167),(1150,8855301932278463569979),(1151,13892698183),(1152,13892116495),(1153,121510732963985),(1154,100617260548135),(1155,1288079525166710798),(1156,11142315338119512449038),(1157,6899906536868456743062),(1158,8043712770668483002454),(1159,1085468127255666827),(1160,11437526296992653131814),(1161,10805714968),(1162,8670902065329001414720),(1163,8486322025807343861928),(1164,14765531289),(1165,27506272503542194532073478),(1166,1044962122311065775),(1167,1121523864993988761),(1168,4722659249833927426065),(1169,13490192537),(1170,16711418009),(1171,1612416773058781282),(1172,1540340479806816278),(1173,3416379),(1174,1292565532004139034),(1175,102814874558598),(1176,7121280983149728497820),(1177,12765664862997775466555),(1178,3481903),(1179,8929264587446643253417),(1180,2066283055127843782678),(1181,972895731307700371),(1182,972895730905047175),(1183,1292563883072307222),(1184,1499200),(1185,13892771975),(1186,4722830383871055749134),(1187,8597218666330316988586),(1188,8929061902373466005673),(1189,869290946961080477),(1190,1040432131183337622),(1191,3514655),(1192,1121530462063755417),(1193,131951865233435),(1194,15975456864322057404433),(1195,106114953125934),(1196,106114751733806),(1197,213310893555784),(1198,1085473625686343855),(1199,3416411),(1200,2842967),(1201,9187559540726467076264),(1202,1058442131310518414),(1203,127008023109774),(1204,106114751266862),(1205,981890282352754721),(1206,74962293200719307370725518),(1207,1288077326546059289),(1208,1932092074401251350),(1209,113812742463627),(1210,1089990971021189321),(1211,932353986194964614),(1212,96218407903247),(1213,1117020816128934048),(1214,3247018808625516978190),(1215,599232500034115663481835536518),(1216,40047740028864455664509108767893495951),(1217,113813211955339),(1218,1040432130981970062),(1219,544971292731113504),(1220,3506368),(1221,8523413693780991590574),(1222,132502896615590),(1223,13208413754460270542886),(1224,842269899086766219),(1225,932347939015483531),(1226,1771099121151471960078),(1227,9187523502031762817175),(1228,118211795427475),(1229,134702658117778),(1230,127008023109647),(1231,1035930179346415643),(1232,70370891841550),(1233,132505715417264),(1234,127007485706375),(1235,16174678121),(1236,579425459663930110096941596806),(1237,1116989472665108589),(1238,132503567728809),(1239,118211392684167),(1240,8486484158686758821927),(1241,851282596570955932),(1242,120960776151197),(1244,17833685210871661313736710),(1245,1918659564040838266886),(1246,32340684347767820887670790),(1247,8855486620552029077654),(1248,1630414672786972770),(1249,824250001340702771),(1250,132506721984687),(1251,113810661818503),(1252,1288061931168702478),(1253,136905372786737),(1254,32340979549718945017839630),(1255,927827290380312609),(1256,8929174493463661822102),(1257,8892199940523017183388),(1258,118211393175753),(1259,103915594293390),(1260,96218677321870),(1262,3416427),(1263,1794162),(1264,132506990731465),(1265,6494010606654292369548),(1268,83568722632727),(1269,1771099123350495215630),(1270,118211393167510),(1271,1745107),(1272,118211393192086),(1273,3449191),(1275,508942495779250208),(1276,118211594215559),(1277,121510599155912),(1278,864770300876283968),(1279,1080969473349509184),(1280,8855301946026721869968),(1281,1117025214578606280),(1282,14564384972),(1283,8929206034605582499975),(1284,1771099123350495215633),(1285,16711885004),(1286,1116998273120706712),(1287,14765711564),(1288,7084387452663326171179),(1289,132504104468625),(1290,121510196502728),(1291,1121529363693240532),(1292,14832853192),(1293,8634112159971199967296),(1294,72846414689906433879023751),(1295,1121515067424448672),(1296,4722852930459380867114),(1297,8486326530506415587462),(1298,106115221422129),(1299,16711868576),(1300,106115020226720),(1301,1080983767000760399),(1302,1117010369090683032),(1303,129206509232267),(1304,101166680899713),(1306,9187564043223428407462),(1307,129207314800838),(1308,75264635255000071962632344),(1309,106115221545105),(1310,1288077324331466777),(1312,10551929466763845304337),(1313,14765531281),(1314,27506161805062804009533446),(1315,1292566082363932698),(1316,1035948325181448397),(1317,136903627784342),(1318,2066283061724913516558),(1319,130307833176236),(1320,1085497268072095913),(1321,136905372786864),(1322,1121528811319795872),(1323,931027632500050764523907579929),(1324,105563586494497),(1325,132506856521949),(1326,1288061931168702486),(1327,708171223601909577270332014624),(1328,129206508986507),(1329,1040449725517127830),(1330,932353986195153040),(1334,1085494518957400233),(1335,869295894494970001),(1337,117657945956491),(1338,10551947485560401297437),(1339,106115221594269),(1340,120410415964299),(1342,13490135185),(1343,1288072927291588630),(1344,576493191252230170),(1345,576491542320398358),(1346,4722911466257004249113),(1347,6420192101313167835270),(1348,11142090152090762821673),(1349,13893189767),(1350,1288079524898250777),(1351,1085473624880914592),(1352,106115490029721),(1353,1802273),(1354,1802329),(1355,1950088878576943126),(1356,136904768421977),(1357,130870942632526845019684878),(1358,1035945575932575944),(1360,16711909591),(1362,576496490458316832),(1363,15906570445),(1364,13208413754460270772294),(1365,9664323599),(1366,129208120172751),(1368,8560329705974331457736),(1369,1040455772629557383),(1370,1121530463808970968),(1371,56825306493165181198278796),(1372,9150269686871960772624),(1374,828762948696744071),(1375,1558296054712582203),(1376,3394610782212584636438),(1377,1310809),(1378,1745056),(1379,74055635715979087561023695),(1381,1414163272303001629),(1382,1288072926284955665),(1384,14497259677),(1385,113813212414112),(1387,75264524642109967430238414),(1388,1053962173465329862),(1390,15090724729618744590346),(1391,13892698187),(1392,8523382168583599734931),(1393,26297235985448724523532298),(1394,12953329680),(1395,1085476923818508455),(1396,14765236369),(1398,7121294495597609615513),(1399,34155512103393491939852303),(1400,72846488039968136470396960),(1401,856725237389638869256136818714),(1402,10201260055),(1403,120410416210059),(1404,14429716633),(1405,1040449725516931207),(1406,599232500292500697545736077446),(1409,36574249208860685067567129),(1410,106115489857593),(1411,1085494515534741673),(1412,136904768463029),(1413,596757829582484924594896044208),(1415,106115489988665),(1417,792729753094414482),(1418,225331384385924658206408327174),(1419,9187564045425672847533),(1421,1121529913448865973),(1422,981868291314892833),(1423,72542670448848202592682128),(1424,106115221422141),(1425,1085473625619144864),(1427,108203104088588605979287631),(1428,111829881547431942942285874),(1430,12953198685),(1431,4132561606655254822952),(1432,8929206035155875692742),(1433,74962293200719308108980422),(1434,132506721984657),(1435,576519582752784426),(1436,869298643475431581),(1439,136904768585912),(1440,127008761258150),(1441,1040450275608019079),(1442,1089975025887764626),(1443,1089987120515678387),(1444,14765531293),(1446,8560329684531908362414),(1447,1085468127255675049),(1448,8929264583050610270409),(1449,132506856513737),(1451,32038452888361113923944458),(1453,8560329705972183711912),(1454,8929061901822569136274),(1455,132506923630797),(1456,1121528812594921645),(1457,1121523315976560841),(1458,8560329705974532849870),(1459,1121529363693281496),(1460,9187568552323835470040),(1462,1040445325121503367),(1463,17531343052985563827470346),(1464,576524531696156754),(1465,1121528813937426601),(1466,842273746773524627),(1467,1612416766616059942),(1469,9187564043226314096814),(1471,136903627743435),(1472,75264561576132710451806408),(1473,1288059731944095769),(1474,869297544769167533),(1475,129206509478086),(1476,856757874586225719177231654945),(1477,72846414752956829064896679),(1478,1044962122311327951),(1479,1035947225669820618),(1480,15680250435441118732358),(1481,1121515068766748853),(1482,11584848044703789326362),(1483,1286297),(1484,102265050898493),(1485,127007486197961),(1486,1842034374364004401),(1487,13208413748962376736809),(1488,1288077325875019790),(1489,34456489031063754745643026),(1491,819750800968704143),(1493,127006881923177),(1495,74962293200719308108980295),(1497,132506856521931),(1498,6125540257300004097690147737665578),(1499,8782736489774992637541603795533838),(1500,1288112512663248928),(1501,10551947485560669921312),(1502,109412029908202684592807978),(1503,157240564826126),(1504,851282596369686674),(1505,7342742365850772844723108072390698),(1506,132504104575136),(1507,4722830383870988599310),(1508,113812742193227),(1509,133606837706953),(1510,3394610777814538043406),(1511,17531416866987303042629638),(1513,1044962121035997319),(1514,1089990971155439762),(1515,2351232),(1516,1040449725315375251),(1517,13824811023),(1518,1121523315305160857),(1519,1040449725315539089),(1520,1121530463137489065),(1522,12618090910408166268950),(1523,968382784086392978),(1524,27808651550416138681237526),(1525,121510733406406),(1526,1089995919091949766),(1527,74962034874235885305725080),(1528,1121516718302814411),(1530,2066283061724913541134),(1531,576493741612023834),(1533,69520134529876093897367686),(1534,1121528813870399686),(1535,70370489188366),(1537,75264561490556619406639264),(1539,14905261979072161218600),(1540,932353986732105895),(1541,2914878330061172637728),(1542,65288967957211685621801110),(1543,70126220951337874474057905),(1544,1049465720663236750),(1546,70370891874318),(1547,118210788794518),(1548,614076597019353569527541760152),(1549,1950106471165780006),(1550,113813010899083),(1551,224854087524358),(1552,1747432393037717551),(1553,222657211752454),(1554,14832697501),(1555,14497153181),(1557,96718788228419618550841369),(1558,1819489987075645487),(1559,113812741644303),(1560,127558852501670),(1561,1085463729074946190),(1562,932356186829086859),(1563,981904030141407378),(1564,8486322025257252274310),(1565,32039412254177976394047494),(1566,896312544523829383),(1567,8633913992245169733770),(1570,132506923172011),(1571,963876435344498711),(1572,106114214731921),(1573,106115020071065),(1574,86446239720610822038487062),(1575,10537345169),(1576,8117409665079062012051),(1577,1121514516997619865),(1578,7342524800849396482188),(1579,1049465169229701254),(1580,1040428282691272873),(1582,106115557187752),(1583,1288079523354746894),(1584,977373488317800582),(1585,118211392708743),(1588,1103514961828012178),(1589,972895730300936330),(1590,83022926962826),(1591,132506990272685),(1592,130304208887976),(1593,16711688349),(1594,8486470663288824971407),(1595,70729798237272470224715911),(1596,4722848400468722704410),(1597,1040432681274695830),(1598,8523413684433464967302),(1599,12766200861180407021594),(1600,1040455773166624934),(1601,69823804979453883109982342),(1605,121509928083654),(1606,14496800913),(1607,576487143736950822),(1608,11437499272096421175334),(1609,977399330801049742),(1612,13060772240176380764199),(1613,16644964481),(1614,127008760782983),(1615,1085496166949920910),(1616,1121528813870399654),(1617,1292580925569687590),(1618,1049465171377447046),(1619,1035911484024561697),(1620,1121517817747382456),(1621,1035947225669755014),(1623,136905372827849),(1624,75264635322563962112106638),(1625,113259361722383),(1626,1121502421832769696),(1627,869298094323687584),(1628,1318502717786347765770225310580742),(1629,1540279456911474743),(1630,927843788289327131),(1631,1080966175620202523),(1633,7018293144695921571928420030791706),(1634,927847080649941007),(1635,164378196393990),(1637,56826413423925238221193362),(1638,792356585258758943291015036960),(1639,72844901917268156863602854),(1640,132502963724459),(1641,8523413693231168536710),(1642,1094503917571063974),(1643,101716571013289),(1644,127008760193063),(1645,995415378779332754),(1646,6862977020473640075402),(1648,1080977172750008378),(1649,1035929631335964806),(1650,128759063745547435294624661513),(1652,968374537145409671),(1653,136902151184556),(1654,9187577554024525258919),(1655,130306692276427),(1657,56826413423925238221193367),(1659,1121502421430042769),(1660,869297544769216672),(1661,842269348727054478),(1662,58337570675922776699854991),(1663,851283146326794409),(1664,995390085313699978),(1665,121510666248348),(1666,119860257620124),(1667,1121502421899878560),(1670,1062978720112394410),(1672,9187577558973266985127),(1673,75264561576132708304060583),(1674,1769505),(1676,1053944579802652841),(1677,13577348635934797389872),(1679,14497095825),(1680,932353986262294695),(1681,6899911046515867697290),(1683,12765628834750780792858),(1686,7932924208295196278922),(1687,1117024664621359272),(1688,131957033476281),(1690,1121523315976298665),(1691,65894353330339971014918343),(1692,1040455772025577647),(1693,1121522765751066831),(1694,14497095833),(1696,579425459774628592790361669766),(1698,73146875099735434166681735),(1699,9150422813659485626426),(1700,12886179873),(1701,927827295346475041),(1704,128648968003659),(1705,329429556983314167756427346892381201023123),(1706,4722884447410435317786),(1709,8597218685024632193230),(1710,1085471426126151848),(1711,96768768655499),(1714,13691519129),(1715,74962256293718159898493070),(1716,8597218683924583137414),(1717,8634058125027780444298),(1718,136902151209113),(1719,1121514518809747640),(1720,886434588447054839993682411584),(1722,132504104632497),(1723,837769596718465051),(1724,4722776353871411855374),(1725,3210102802479558344718),(1726,14698152093),(1727,34759827313132582266470429),(1728,8486322008206566809616),(1729,9187568546825404866761),(1730,14496825437),(1731,13208386729564038815782),(1732,129207314800782),(1733,128106460790951),(1734,8744810635517526139046),(1736,12765664862997775466522),(1739,9150638968851158327395),(1740,129207113425052),(1741,74962293200719305290121384),(1742,13208337187767973437478),(1743,96768767614991),(1744,224308023345251),(1746,121510464585885),(1747,10470228001),(1749,2596413366571885129873384928395282),(1750,126457662332999),(1751,124528251295934270784405529),(1752,69521204589668203077222534),(1753,8892384588107202551974),(1756,842269349062525062),(1757,101716906614955),(1758,75264635363083714307678358),(1759,1288072928499548177),(1760,9150666051479267508390),(1762,136354877808745),(1763,16322417233370934451429382),(1764,1053939631262097546),(1765,8855473083357954695207),(1766,9664061455),(1768,113811198763143),(1769,1121523862846480534),(1770,837748700830187535),(1771,10552519480646496944142),(1772,13355924648408021327914),(1773,869298094256513184),(1774,74962292980016535538368664),(1775,981870491076845706),(1776,7600851288121161212048),(1777,1058442681200779430),(1778,576509136654090262),(1779,1085473625417834557),(1781,4722830402015615115286),(1782,13892845710),(1783,14698610891),(1784,1288061932712206361),(1787,16242204859),(1788,968375087236792473),(1791,2213875024314650247182),(1792,4722884455657577725994),(1793,74962256293718160435437736),(1794,842273747646120104),(1795,121510599188622),(1796,4722776342875020197913),(1797,9187514497582629568719),(1798,1121502422705234089),(1801,4464621008333423632416),(1802,508942496047685664),(1803,136904768676024),(1804,1085463728873414798),(1805,4722884429816101527578),(1807,6899911046515666509959),(1810,103367622207080622914215958),(1813,576510782230208526),(1815,6936818046012461760659),(1816,1085495065290563751),(1818,1040432681274720431),(1819,13892935819),(1821,132506990420137),(1822,84628017489316429881835528),(1824,132506654736553),(1825,132506654875817),(1826,1040437628540108969),(1827,1121529363692978356),(1828,1121529363625943209),(1829,106114684625049),(1830,11437499272096421175318),(1831,136901614297260),(1832,1288061930967343126),(1833,1121522765482541256),(1834,828762948898177171),(1835,119857236893723),(1836,62266542601580736218923030),(1838,8523413676186657964167),(1839,86446239810705904330080278),(1840,8486484121854260568154),(1841,31131869213123432084062222),(1843,8633913996085943459883),(1844,118761685925911),(1845,132506990420141),(1846,3408064),(1847,70729023428980979902242951),(1848,121509927714958),(1850,963872585039691799),(1851,8486186851289478258711),(1853,238046415110166),(1857,9150620988537844391975),(1858,1396163716999208998),(1859,6125438744705404038538038238920710),(1860,869298093987987513),(1861,1053947876390813729),(1863,11806492703664571342873),(1864,1819518574713471015),(1866,136355885498585),(1868,869298093920878737),(1869,1504245711217672239),(1870,869297544030847121),(1871,1531994),(1872,15975425339125202829350),(1873,6863017558368784269427),(1874,104580127014836859749089308),(1875,10847144907794660253719),(1876,127007485730951),(1877,869295894964731965),(1878,1914089222441812010),(1879,932341891634380939),(1880,213858971246598),(1882,136905573728409),(1883,8892366571509669814442),(1885,1396207697397170198),(1887,1771099121151471960081),(1889,14698422429),(1890,792729753094307879),(1891,106115557032093),(1892,1121515068766822581),(1894,1121529912375124149),(1896,213858702778378),(1897,1085473625216540847),(1898,120959970574489),(1900,136905372541104),(1902,891425031574052344718489354278),(1904,16174678176),(1905,70729023460508926341406892),(1906,2176950012070290743302),(1907,136904030511321),(1908,16711901344),(1909,132506923311277),(1910,16711778464),(1911,1121502422705283232),(1913,16711418013),(1914,222654258888719),(1915,132505983983792),(1916,91277847448039477437923375),(1917,136905573802137),(1919,132506990272657),(1920,11585037196439035723823),(1921,1040432681274704047),(1923,75264561576132708304052391),(1924,108861315211279),(1925,7383693398171521643463519716663340),(1926,8633913992795529773222),(1930,1010267275345448851108805279782),(1931,103916131229862),(1932,14698127505),(1933,10551947481162623344672),(1934,16711393425),(1935,72844680538322124993282214),(1936,136902083805217),(1937,14765719585),(1938,14765203601),(1940,9150404801458388541468),(1941,103916399558813),(1942,96768164479022),(1943,3288653839),(1944,7505090787060779112545627602010162),(1945,3209985700644520198170),(1946,1121528813870096557),(1947,932341341542989959),(1950,702640709861343247),(1953,842269349196734606),(1954,842273747645841542),(1955,824254950418817166),(1959,1080983767806246939),(1961,136904768684089),(1966,1121528813870317752),(1967,981902378725490711),(1970,119859250946183),(1971,66498483964537087903039633),(1973,32342123274879160088264721),(1977,1121529912375025817),(1980,111829881506892948957519927),(1984,98967926169768),(1985,108203104088588605979025455),(1992,1080963428250927248),(1993,8486466127797655748697),(1994,927843781712404495),(1997,9664602191),(1998,16107307087),(1999,16107815056),(2000,837755302261776400),(2004,1117012566838542363),(2005,837748699420811279),(2007,708163969013839111175342243872),(2008,85772108693537),(2010,1121502421430018193),(2017,74962256293718160435380270),(2020,1288149352677900302),(2021,14630215707),(2022,14631256091),(2024,72846414748459278966317232),(2025,7121271969352598683805),(2026,113812742217867),(2030,118209782145162),(2034,72544183244008878073282700),(2036,128655343083563),(2038,8043708259918338547727),(2041,72846414689906435691167920),(2043,119310837670039),(2052,1040432681274703918),(2054,6936745975222539288715),(2055,132504104665261),(2058,1040455771018895529),(2059,869297544769216688),(2068,1117010368755138712),(2070,9150548933144977547322),(2071,85768014356507),(2074,1288079523153321998),(2075,1288149350665551919),(2076,1932164097379532847)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50a01dc03b0055 0x50e01580a1134a 0x82c7a38dd11215 0xac050c0a11e86) (w 0x23b401541438286 0x8c790443b8f4a 0x19543208a1c8b9b 0x44473d464185da)) (q (w 0x3084399830d01b2 0x2a941a7877f065e 0x224c3f287cb0d86 0x8c04186fd058a) (w 0x1bf4162881f0d76 0xe640f486410d6e 0x8c041843b06e6 0x81c35e83bf1282))) (q (q (w 0x50c01d85cd108a 0x1adc6fb403b8056 0x284466803a8223 0x12a4545402b8056) (w 0x2864aa86c28077 0x50e05f896f103d 0x14ba21dc5fb17a5 0x1ad45f645cd8f16)) (q (w 0x281a320cab308ae 0x1c7ee8b43100e 0xf842c746818422 0xdb418b8105033e) (w 0x3d944a080831b7a 0x159432086810056 0x2b4c0ee81b70076 0x2421d8d310046)))) (q (q (q (w 0x12b475486a30bba 0x115c1088a0b1516 0x10ee4d2802717a6 0x10ec2d7803b15b1) (w 0x190422b821119aa 0x148c2ee81dc8423 0x2b142d78c270877 0x2e1c75484331416)) (q (w 0x2acc30082110b92 0x846011845717a6 0x3ad44cd83a31579 0x351222bc0090746) (w 0x3f3451e44ad8012 0x26244a78523904a 0x3c8422b88970046 0x24f222bc4570046))) (q (q (w 0x115e22b858f8aba 0xac22b85851515 0x84422b8e0b0b1e 0x1b0a108c58f0056) (w 0x31da22bc0230106 0x142c2784585800e 0x1c0528bfa8b1f 0x95416d82ac8bbb)) (q (w 0x8c6a446418416 0x1d471b80688d03 0x1a604e88e9091a 0x16dc79284b10acd) (w 0x12c60f28a0080eb 0x1a6664e820f1acd 0x1cce2f082391b81 0x12523aac9610af5))))) (q (q (q (q (w 0x3024640449589d2 0x2e9c4d7477b88a6 0x27ea3bfcc811906 0x1304397818511a2) (w 0x2dca3d2c39d08a6 0x45446446078c0e 0x170e2e185de900f 0x1f6100807d0969)) (q (w 0x19e03380591fc9 0x109a100cff708bd 0x114c690481795da 0x8e40f448219902) (w 0x208e2148a291646 0x221e15681eb1271 0x3ac244accd1128d 0x22ee0d981af0112))) (q (q (w 0x20222cfc1d10b3d 0x143c0a448cd989e 0x6145f740f581ea 0x16d41fa8a910d76) (w 0x143e15688448293 0x1c1a468cc2b1dc9 0x45450447078386 0x2e0c1c2893e91db)) (q (w 0x3bbc6ed490b822a 0x25861f08b04927f 0x25be4918a190b69 0x3a205cc0b90295) (w 0x6477b40e9822a 0x266e0eb8f250b6e 0x5bc3b980d70afd 0x12624d2c8f70f2e)))) (q (q (q (w 0x129c31d49af80e2 0x1dcc1e18358894f 0x18ee3618743022a 0x26de2fd8e311941) (w 0x6ca4edc38506b5 0x2b9c26449e58216 0xe8c1b549e78566 0x13ac08f84ba93eb)) (q (w 0x280619c894c8977 0x132250ec20d16e9 0x34ba519c2b31b16 0x7ac7424a3f8aba) (w 0x2a941e18a8294cf 0x29a620380830ee6 0x1b12535c1d91ac9 0x2c2421246c5870a))) (q (q (w 0x29ee0f48a71874e 0x16ca54fc64f128d 0x6fc0ff4aa38b32 0x3c0c18b83e8955f) (w 0x5d40da43179c6a 0xc0c27386689577 0x1ef43df86cb0e2e 0x894325863d165e)) (q (w 0x11a4025801704ee 0x1cb46c382a1191e 0x1f2c3f488db0d86 0x16f459b84a30fca) (w 0xc0e35988bc84ef 0x22f2273c9071021 0xb0c3f7463d8d6e 0x1c5e0db87de8c97)))))) (q (q (q (q (q (w 0x3152397c4530e5d 0x212a3dec4c900f6 0x22223dfc7f5011a 0xd3255ec809011a) (w 0x153c4504ac9874e 0x14c429984e91032 0x2b560038cd2959f 0x1dcc4d081671f55)) (q (w 0x26f256dc9a11e7a 0x3dc00081ed021e 0x23c39686f7053e 0x31fc445883d0f32) (w 0x92c041802310b6 0x280c0b081491166 0x10941b9833907be 0x7a443e880b0656))) (q (q (w 0x195415b82f105ea 0x16742cb84af0b16 0x2c8c50285b5093a 0x157c412855b1936) (w 0x151411f80830aba 0x3de2398a5a8003 0x20c1fa8a910ae6 0x1f24214410f8a3a)) (q (w 0x2c8c08781e905e2 0x1682087c0831936 0xa7c22187270f0e 0x22c0fa811b0636) (w 0x216c44b880b115a 0x30c40a4c0830046 0x282c50c849d1146 0x8a411a82ef104a)))) (q (q (q (w 0x10a451882b703d2 0x20c2a288b30496 0x4087856b0ade 0x1aa40118b4c8637) (w 0x408782910106 0x12740a444438636 0x20944518e9d1416 0x22cc125844303d2)) (q (w 0xc6c1d6856f0a8a 0xadc000810f0106 0x196438a41498d7a 0x52421383f70a5a) (w 0x43c041831b0d52 0x20c08788610002 0xbc44d640018002 0x20c64d8b2303d2))) (q (q (w 0x16dc00085b4821f 0xc2418089bc8003 0xd640f681f30293 0x8c42d431b86b6) (w 0x3fa228ec0830887 0xc6c31e40018002 0x6cc38186df0637 0x64403785908a5b)) (q (w 0xfbc0c784eb09c6 0x1d34079816301b6 0x78437789bd0eb6 0x101c296837706a2) (w 0x1c0c12182490106 0x1c0437d81f303da 0x1be04581150366 0x3cc0b1872301b5))))) (q (q (q (q (w 0xddc1a889bd019e 0xc6c0f981ed022a 0x1c0c36f806f112e 0x45404581b3132a) (w 0x8c45c8825058e 0x63e405851d0106 0xadc4ca806f1049 0x22c29683730846)) (q (w 0x20c2ae88970a3a 0x8c0c7855d04d2 0x2092037c80b0106 0xb1c731418f822a) (w 0x64604588b9115a 0x265430181eb1861 0x63c45c82c70322 0x1bc1fb83f503d2))) (q (q (w 0x147441e880b0116 0x74c0ec81b71166 0x326c000808303b6 0xc6c459406f9fd2) (w 0x6cc38186df1fd2 0xc6e00081b70116 0x3b721f7c6b71fd1 0x8c74188ab0b7a)) (q (w 0x13bc74f44e38106 0x26f4079816301b6 0xadc4ca81f306a2 0x138c721887d0846) (w 0x74c41d83ef117a 0x6cc38189f30c92 0xe1400081b70116 0x20c0378fe906e6)))) (q (q (q (w 0x90c1bb86db0f6e 0x6ac18d83811166 0x2092037c06f0002 0x3ce04180db83b2) (w 0x20c572800100de 0x45406d406f8002 0x428e806f0637 0x23147c140018106)) (q (w 0xce46ba406f91e2 0x45442d43ef8106 0x6dc079880b1412 0x1094271c0830046) (w 0x404182f507de 0x63c1ac43ef856e 0x22c14e87270dbe 0xdcc38a82e91016))) (q (q (w 0x147415b82fd084a 0x326c04180011ada 0x63c50444ef87de 0x13bc0db81db1016) (w 0x20c64d851d1ada 0xfbe1f782b70002 0x216a0cec1bb0339 0x202c079808b17ea)) (q (w 0x20c0ed81b70046 0x109c211837309df 0xfbe17e808307de 0x22e2296c6730a7d) (w 0x63c2c8c9eb058e 0x6dc0ec81db1016 0x16422cec51d0106 0x278a2c8c80b0376))))))) (q (q (q (q (q (q (w 0x3cca2d0c5b70ade 0x10a46d384ed06e6 0x326c04181db1de6 0x3b1c41e46038a3a) (w 0x22c2ce85911a0e 0x225c13486031016 0x19bc35a8a4b1df6 0x2f0419280e501da)) (q (w 0x20c0118c9b07a6 0xfbc19d82fd0002 0x20c77989308b23 0x9a44f546038676) (w 0x20c011808b0376 0x20c50f855d0ade 0xfe441e880b1936 0x326c0f482ef0c06))) (q (q (w 0xadc20e84190506 0xcec00080830b22 0xf4c192441987de 0x20c01182af0cb6) (w 0xc9620c83ef0676 0x10641f7833b1ab9 0x22c74186f88b23 0x14744058115070a)) (q (w 0x6dc0ed84ef01e6 0x20c54780830046 0x164472182fd0002 0x35d419284190106) (w 0x10641f7833b0106 0x59c5238df0864b 0x392c5148d5c8677 0x37721f7c08303b2)))) (q (q (q (w 0x357220cc0830046 0xd040418419075a 0x7ba1f7c3ef0833 0x147440581f50116) (w 0x10a20f7c1b701e6 0x40f7808307de 0x21f472188ac83df 0x4546ff43ef8106)) (q (w 0x3cc41e808b02ce 0x164628e808303a6 0x28a4301cbc503d1 0x390c43685910106) (w 0x7bc1f7880b115a 0x7be1f080010106 0x10040f48e4b0831 0x7bc0ed84291452))) (q (q (w 0x43c20143ef8106 0x43e041860303c6 0x15c452a80ad03d1 0x28a421483ef021e) (w 0x2b60f7808303b6 0x191c55385450171 0x4540d987030dea 0x202c32a808b0a3a)) (q (w 0x3cc27183730776 0x6dc0ec81db0356 0x20c01184270846 0x20ca056c0ad0002) (w 0x219421283ff033a 0xbac17881e9074e 0x2b417a82b709c6 0x196c2e48b7b0002))))) (q (q (q (q (w 0xa440418023055e 0x7a405cc3a719f2 0xadc27182eb05e2 0x17245bd8d810002) (w 0xa4401182af0cb6 0x3ce04180ad05ea 0xffc423819d104d 0x35d41d3842507ea)) (q (w 0x138c6c080f303ea 0x405682f5056e 0xabc32d85c916f6 0x3ce14880830046) (w 0x11fc21a84c11095 0x187c2ea884f08f6 0x214c42888c31dd2 0x43e15780830046))) (q (q (w 0x17ac0f48a710105 0x2002037c2af00de 0x22cc03781e90172 0x1c9c4ee89f3021e) (w 0x2dec079829b0e4a 0x8c157865b0b92 0x138c17582f10522 0x20c05682f5056e)) (q (w 0x1c63e406f8002 0x12f41ef84351b92 0x8c693847f02c2 0x1cac4af87790106) (w 0x222c047829d0e4a 0x16d4814858b0efe 0x22cc405802316a6 0x417a82b709c6)))) (q (q (q (w 0x1adc2e481e91522 0xbc443e86bd1146 0xa4404180ad05d6 0x222a05cc06f064a) (w 0x27cc6ec85d5175e 0x16f4392872713ba 0x2e445681f511e2 0x1adc35e88bd1146)) (q (w 0x147405682b70002 0x16d205cc06f1166 0x138c178897b14b6 0x2b417a8001056e) (w 0x349a079c06f0106 0x286461288a31cae 0x1c944af85b50b16 0xadc271808f053a))) (q (q (w 0x2b417a880b0002 0x2e443688b30106 0x2732047c0f316a6 0x395c04283a51642) (w 0x30947038185145a 0x2b142da84331432 0x2d4c047888b0b6e 0x22cc05c886d01e6)) (q (w 0xbac271806f03d2 0x2b415b82f105ea 0x2cca037c0010106 0xee2047c61108de) (w 0x109c056c42303b2 0x7a205cc0830046 0xfdc1fa871514de 0x1472079c08303b6)))))) (q (q (q (q (q (w 0xa242d0410f93d2 0x20944a78df083df 0xa260b383cf0e92 0x290a14dc1671259) (w 0x42ce43259ce2 0x20c03781db1b9a 0x209419d886c879f 0xf8420083f7107a)) (q (w 0x341c2b8842703d2 0x326c00080831452 0xcee1e7806f0a3a 0x21404c83251115) (w 0x1c5421283e1139a 0x59c0ce880b05d2 0x1bc45980010106 0x67619d82b7079e))) (q (q (w 0xba407987150849 0x249441240f38106 0x3cc40581bb11da 0x326c000819d10da) (w 0xadc1e7806f0a3a 0x6fc47640f38676 0xebc0ca8b1e833b 0x1c547e943ef8ade)) (q (w 0x326c0418fb505d2 0x6741f7882485d3 0x3cc41e82e91016 0xa44041833b056e) (w 0x1bc28e8c9b0002 0xe041ad4001879e 0x40bc1e5406f83da 0x10943728ef307c2)))) (q (q (q (w 0x12545f283730f1a 0x151428e83070106 0x225c08788a30b6e 0x1acc45e886d144e) (w 0x3ce00086bb0d72 0x1ec41bb83eb0e19 0x21b403583071c9a 0x1acc35d86b9117a)) (q (w 0x20f42e586950c2a 0x1f2c36f806f022a 0x6cc38087031256 0x6dc0008dcd022a) (w 0x3cc04181d303b6 0x4540c8406f904a 0x6ac03788251016 0x3cc0db808303b6))) (q (q (w 0xce4211406f8a3a 0x7a41dc8a3081e7 0x3afa0c8c0830046 0x202c0cec115037e) (w 0xadc64d82e985ea 0x147441280831452 0xadc174433b80de 0xba628e8c9b0106)) (q (w 0x33521bbd0170105 0x84c00f88ad086a 0x170400780350ba2 0x91c18389b9117a) (w 0x195c2f5837710da 0xd6c1b986db0f52 0x1c0c36f89f306ba 0x6cc15f82bb0df2))))) (q (q (q (q (w 0x674045811505d2 0xcec0db81db1016 0x8c64d851d104a 0x430a82910106) (w 0x20f200fc32b00de 0x309472b83071216 0x1acc4f0886d117a 0x147400086bb0d72)) (q (w 0x14740fa88ad104a 0x84e1838662833b 0xe1400085b509de 0x67445e88250a3a) (w 0x20cec0010d66 0x13bc181851d0426 0x193c77042138002 0x20c0118b5a8577))) (q (q (w 0x67410982bb0c42 0x20940008291070a 0x7c28e81f5115a 0x7c03788be803f) (w 0x7a200fc06f1936 0x20c00f8c9b1dd6 0x274a00fc06f0002 0x3b8411c81d30d76)) (q (w 0x7c04182f10cae 0x7e03780011936 0x1be00f89190105 0x2c8c43e8a9103d1) (w 0x225a0cec08303b2 0x15ec274821395f2 0x22f43d887490f2e 0x312c1f08e570d66)))) (q (q (q (w 0x674436851d1522 0x7644b788a314a2 0x1bc2c580011936 0x29440f4801f0106) (w 0x20c7358c9b0106 0x18845ad406f9936 0xa4401182bb032a 0x18fc2b3808303b2)) (q (w 0x400f8c9b00de 0x656535808280df 0x6520cec2f11c95 0x764491861116be) (w 0x326c0ce806f0002 0x34f2000c083003e 0x20c00f80010ade 0x7e04c8aba8003))) (q (q (w 0x225a037c1670de1 0x6562a2855d17ca 0x274a037c06f1be1 0x326c17281d3135a) (w 0xafe0418001108a 0xf340ba8d7d1145 0x306466b83e1047e 0x392c0118429084e)) (q (w 0x44228c9b05ca 0x24ac15f886d0106 0x208c32b42bf8e02 0x21144e28c9a85d3) (w 0x333a19dc0830002 0xafc19d8239045e 0x211464d808305ca 0x63c0d9422f8002)))))))) (q (q (q (q (q (q (q (w 0x28cc15d8085036e 0x147401186571c76 0x211464d82e51c96 0xaee11780830002) (w 0x6dc405818f03fd 0x392c28e84291476 0x44228c9b05ca 0xaec445822f0106)) (q (w 0x326c04182e5135a 0x642117c001108a 0x211464d82e51452 0x64611780830002) (w 0x21404689e71115 0x211464d82e50046 0x239215dc0830002 0x111c4be889719de))) (q (q (w 0x172c0fe871b0e3a 0x184410f8039006a 0x8bc2a289a30296 0x195432b86f5104a) (w 0x211464d82e51116 0x1c0c36f835b0002 0x76c40582bb0366 0x6dc28e818f0106)) (q (w 0x238452740358322 0x7ac15680350b5e 0x6cc38186df06b6 0x63c0ed880b0576) (w 0x64432a81b70a3a 0xb9432b80231466 0x20c00088451936 0xe1445f40359116)))) (q (q (q (w 0x20940f380350073 0xa2c05c40358a3a 0x195401a80b983d2 0x44228c9b05ca) (w 0x2e201ac083045e 0x44228c9b05ca 0x20f205cc22f0106 0x74c6ff814b82ce)) (q (w 0x20c0ed880b0576 0x87e0c8851d031e 0xab40f5803906b5 0xfd4436821f047e) (w 0x211464d82e507c2 0x1c0c36f88250002 0x76c40582bb0366 0x6dc28e818f0106))) (q (q (w 0x189c6c640398322 0xdcc1ad81eb055a 0x1b7c05c803912ba 0x202c15d81b30e06) (w 0x6dc28e818f03b6 0x211464d82e50322 0x327210fc0830002 0x366c459861b0b76)) (q (w 0x8fc055821f04ba 0x7ac15682b31abe 0xe44ae837306b6 0xb9431a80b903ce) (w 0x8bc00088451936 0x1c0c36f870113ba 0x76c40582bb0366 0x6dc28e818f0106))))) (q (q (q (q (w 0x195401a84b70322 0x44228c9b05ca 0x2e463740358106 0xd40ec8a2903d2) (w 0x211464d808305ca 0x3e7201ac22f0002 0x442282e505c6 0x3ada01cc88b0106)) (q (w 0x442282e50046 0xb9401a8a530106 0x2e60418001108a 0x369c4368167110d) (w 0x63c4a583f7107a 0x109c2b883730e2a 0x20c00088450852 0x64605c851d006a))) (q (q (w 0x211401183ad122d 0x87e04180350002 0x78c2018e1705e5 0x245c0148c5703ca) (w 0x87c21182ad0562 0xd400088450046 0xa6041819103a6 0x1ac43368d8b0a79)) (q (w 0xd4011855d1472 0x130210fc08303b2 0x22cc21b888b0f8a 0x28e434484330d66) (w 0x76c40581d3107a 0x225c35a88a307c2 0x21b418388bd043e 0x108c1ae8c5918ba)))) (q (q (q (w 0x1c0c36f835b06e6 0x6dc15880850366 0x14740ec818f03d6 0x362c01a86010322) (w 0x211401482ad0046 0x170a117c0830002 0x1764117854509ca 0x225c17e87871b16)) (q (w 0x21b418388bd043e 0x108c1ae8c5918ba 0x1c0c36f835b06e6 0x6dc15880850366) (w 0x14740ec818f03d6 0x21140148035055a 0x20c01181910002 0x10d433585de845f))) (q (q (w 0x1ac435685450a62 0x22f410f8897045e 0x108c62e886d060e 0x1e1c1ad835d06e6) (w 0x2140d987030dbe 0x316415682b103d6 0x6dc0ec818f0052 0x20c00088450322)) (q (w 0x21b2014c51d006a 0x74c179883d0de6 0x157445e8825031e 0x1ac458d8d6d084a) (w 0x147401a80231612 0x2e416b81e90e2a 0x2114041802905ba 0x132401c41918002)))))) (q (q (q (q (q (w 0xa40008845054e 0x64404180231b16 0x1bcc28e419183d6 0x180456385f0843f) (w 0x1abc35886bd0b92 0x1094179855d0d76 0xb8c01183f51ada 0x2e416b81e90e2a)) (q (w 0x2114041802905ba 0x8be0c880350002 0x62c6408e3d112d 0x4405d8f9f051e) (w 0x1c4430a81fd0b92 0xfac36981e10e1a 0x1a540b387b112d2 0x7a419582b7006a))) (q (q (w 0x2142e582dd05ae 0x21b41838191056a 0x6fc28e88bd045e 0xa4171880b104a) (w 0x2e400088450106 0x7a438a8a768023 0xa416e80b905ae 0x2ee00088450106)) (q (w 0x29341ae821d0021 0x1b7c37a87cb060e 0x35b438286ed0e06 0x1c0449587b107c2) (w 0x64415a80851392 0xa4171880b0376 0x2ec41e81670a3a 0xd445e822f10da)))) (q (q (q (w 0x63c0418001108a 0x24ac3d883e11ada 0x21b44e481670e02 0x147401a88bd045e) (w 0x202c05d883d0376 0xad4042802905c6 0x442280830322 0x9cc1268ce48023)) (q (w 0x186430f8145028e 0x1304564847b01e2 0x10942d6807d0cee 0x2774505832b0e2a) (w 0x16ec27586f50e02 0x335432288b30bd2 0x6ec412897d086a 0x1e1c29786b710da))) (q (q (w 0x1ad445190350e06 0x2ec41e82e31016 0x63c0c882b5010a 0x151428e868b1df6) (w 0xd4766855d112e 0xa416e82d703d2 0x4400088450106 0x10dc445407d8172)) (q (w 0x1f41f0841d15a6 0x335445986b710da 0x209444b897d086a 0x3bec2a2855d1416) (w 0x1ad43458ecd1146 0x64415a80850022 0xb7416b81e9006a 0x202c05d883d0376))))) (q (q (q (q (w 0x2114041802905c6 0x258c76640118002 0xb5c0f480351636 0x20c01482dd0172) (w 0x1f60088001108a 0x183c16b8b0903d1 0xa416e80350ad6 0x4400088450106)) (q (w 0x292445140f18172 0xbcc43686290972 0x225c41280f1084a 0x15142ae8a0b0ade) (w 0xb5c38a80350046 0x202c05d883d0376 0x2114041802905c6 0x22f400880b90002))) (q (q (w 0x1ac401a40f180fa 0x20c01482d70e2a 0x3c405c8001108a 0x16f46cc88b2828b) (w 0xfac36d87d10a1a 0x7c449587cb0f62 0x39440b3821f0e02 0xcac01a8695060e)) (q (w 0x22b405d883d03d2 0x183c078807d117a 0xb5c00882dd028a 0x20c00088450052) (w 0x2e428e818f104a 0x35bc2c08b308177 0x2ec43682f31542 0xd40118d6d084a)))) (q (q (q (w 0x3c403e82d70e2a 0xb74307846f085e 0x442280830052 0x460a280b90022) (w 0x3c4008841d0b6d 0x22f2008c0830052 0xddc766886d00de 0x147408a80350106)) (q (w 0xa41ea84028053 0x7640e9883d104a 0x9f438a8083083a 0x3942014c5b70022) (w 0x4411f83070536 0x183c229803880df 0x1ac435e8d031662 0x21b401182f31d92))) (q (q (w 0x3e0476688bd00de 0x20f40c78e0d0846 0x14746b6882503a6 0x4401a8029127e) (w 0x16bc0418001108a 0x4433a893e8073 0x1f604180350052 0x2e60f881f91371)) (q (w 0x2bc07785250211 0x137405c88ad030a 0x60c5e686710906 0x3435a80851146) (w 0x162c03e88fb0566 0x22f417e81eb0b5e 0x59c03782891272 0x95c12c886d1166))))))) (q (q (q (q (q (q (w 0xe9c20f826b04aa 0x63c01c83730e2a 0x20940db81d3107a 0x14740148d6d127e) (w 0x20c00088450046 0xa6008823f006a 0x10a4213827d19d5 0x20c1728011006a)) (q (w 0xe60d58001108a 0xd2014c0350052 0x196c15740398072 0x1db4436407d806a) (w 0x74c17980b9907a 0x8fc211842907c2 0x20c01188970022 0xd4014856f104a))) (q (q (w 0xecc37a80f48177 0x1ad423d87031146 0x20f440584b51be2 0x6dc0e981db0b5a) (w 0x9fc1408ddb10da 0xe9c135827d04aa 0x209405d83730e2a 0x282c2b7818f093a)) (q (w 0xd400088450a3a 0x225c01485450022 0x2e203ec07d0106 0x8fc1f083ff07ea) (w 0x209404188970022 0x2e601a80290ade 0xbcc359806704cd 0x282c05c893f0b5a)))) (q (q (q (w 0xb9416e82d703d2 0x20c00088450046 0x1f40148011006a 0x19e01480350aba) (w 0x6dc0e98d7f1079 0x9f412a8ddb10da 0x2ec1b98715074e 0xe428e855d112e)) (q (w 0xd40418001108a 0x19c45e80290022 0x74c037883c8073 0x209428e8067117a) (w 0x157444b856f021e 0x19e04180350052 0x21b403380b90849 0xb5c38a82dd03d2))) (q (q (w 0xb9401a80290aba 0x20c00088450072 0xfd4179893e80cf 0xb5c0f4855d00ce) (w 0x44014803905ba 0x8c0008845006a 0x465eb80018106 0x26aa014c0010f09)) (q (w 0x22c44508a2109aa 0x2e5c0c740358002 0x65c6808c508073 0x79c0bc83fb01fe) (w 0x106c40b8fb080cf 0xd32037c1b700ce 0x1f8203ec1551d2a 0x21a443b88fd02a6))))) (q (q (q (q (w 0x1e3c0f440838002 0x273c43740b9850e 0x3c60de883c8177 0x3d600080991829) (w 0xb8c2b841099116 0x20040e18872821f 0x50e0a18876828b 0x1fba0a3c0010821)) (q (w 0x21ea0c1c1c30382 0x222c4058fcd0e0e 0xb94174418b8002 0x5cc240857e8323) (w 0x7c60b784ba8357 0x378a0fccd7110ed 0xa642b6421f85b6 0x8be00085f5060e))) (q (q (w 0x22f213fc4fb1179 0x196c34742898cfa 0xa3e32d85c88517 0x22f214dc67b1179) (w 0x420b42af8cd6 0xafe32d83268577 0x1a82174c65b0a0d 0x13e445e42f38002)) (q (w 0xcee32d8500864f 0x14221bbc65b0a09 0x432643818cb6 0xf3e32d86be8767) (w 0x22f21f5c6891179 0x420943218642 0xffe00089a087df 0x285a200c0010ead)))) (q (q (q (w 0x454144118cb6 0x105e0008a848827 0x2cc220cc0010f3d 0x437344378cb6) (w 0x125600086c28907 0x1f9224ec0010fcd 0x447b44b58002 0x12ee00087e88973)) (q (w 0x1dca271c0011501 0x196c5b444e58002 0x13e632d8b5089df 0x1faa27dc65b1b05) (w 0x196c09e45018002 0x14165e588bc827b 0x2d72283c65b1805 0x196c5c045098cb6))) (q (q (w 0x149632d8b668a3b 0x2372298c65b0b05 0x196c689456d8002 0x15ee0008b708ae3) (w 0x1e8a2c0c65b1c91 0x474745838002 0x16760008d788b23 0x1f822d0c0010e89)) (q (w 0x196c78345ad8002 0x77e00081de8b87 0x323a2e4c0011c01 0x44a245d58002) (w 0x17c600085f68bb3 0x24822fbc00117ed 0x470d46038002 0x154632d85508c23)))))) (q (q (q (q (q (w 0x396230fc00111bd 0x196c4a446218002 0x193632d89748c53 0x22f232cc65b1151) (w 0x196c4bf46638ea2 0x19b600088f88cd7 0x274222dc65b08b5 0x196c503466f8cb6)) (q (w 0x19ce32d8afc8ce3 0x22f233ac65b126d 0x45e3439d873a 0x19ee0008ccc8cef) (w 0x235a33ec65b1689 0x433c46898002 0x169632d85a48cf3 0x3552345c0011535))) (q (q (w 0x437e468f8002 0x1ace0008bb68d43 0x354a35ac0010e81 0x196c63446b78cb6) (w 0xfe000803e8d7f 0x36aa2fac0010be9 0x470446c38002 0x1bb600087ec8dcf)) (q (w 0x37aa164c0010591 0x471546ef8002 0x1bce0008b368de3 0x2ffa37ac0011441) (w 0x46f246f78002 0x182e30588bc8df3 0xd8237dc65b1c8d 0x196c79843618002)))) (q (q (q (w 0x1c1632d8bd48dfb 0x1462333c0010ccd 0x1e5445e45198cb6 0x41e08388bc8e0f) (w 0x5aa319c0010c65 0x4552416b8002 0x1c460008c788e1b 0xc7a34ec0010d39)) (q (w 0x4138431f8002 0x13fe27f88bc84e3 0x28238ac7a51179 0x196c2aa40a18002) (w 0x1bae00086ea8aab 0x22f2256c65b0959 0x44aa44f589ea 0x1c8e00088d08e3b))) (q (q (w 0x18ea392c65b168d 0x44d2463b8002 0xc5e18b88bc8e4f 0x2b6a13bc00104ed) (w 0x196c03e40018002 0x2e605c88bc80fb 0x3c9232dcf731179 0x23f443447419206)) (q (w 0x4c42b1852c8e8b 0x14b61d1895118a6 0x21c23a4c9ef05d1 0x12d23a6c8731786) (w 0x151430f475192be 0xb7c16c81e88eaf 0x1db618384128eb7 0x1dce25d85bd1d59))))) (q (q (q (q (w 0x186a3bfc8811106 0x12ec3dd86f51cc2 0x186c2de88ac8f0b 0x8fc31a84bb0f76) (w 0xdda30dc6271166 0x293c32385890862 0x18c00582810c4e 0x193c3ba8e028f1b)) (q (w 0xacc284853918e2 0x83448e8d390cea 0x98c02f800b051e 0x22ca29cc6270502) (w 0x3fc0cf47758c4e 0xf241b98de68f1f 0x1e563a186e51922 0x12523ccce310bc1))) (q (q (w 0x216c45f83071d42 0x1e5424a479f90da 0x21b442d887b060e 0x193c6af81eb0f3e) (w 0x1e3429c89b70f32 0x125c11f83cf0c8a 0xa04131861b051e 0x4941ae42638c4e)) (q (w 0x40a29cc307092f 0x40e145839b076e 0x187c44480351011 0x11c424785af0a8a) (w 0x1af4081819f0202 0x151430f88be806b 0xd421183730b5e 0x17ac2ff864f18e2)))) (q (q (q (w 0x1dc63e85e119a6 0x186c147823f16f6 0x164031800b000e 0x96c1ec83d500be) (w 0x19143238431149e 0xd6140862704c6 0x193c61881eb0ba9 0x77442280c7056e)) (q (w 0x96c02f8059047e 0x16bc63085b50046 0xa3c01a8a6d149e 0x98c00386450c36) (w 0x1f203bc6270502 0x1dc1cb86dd02a2 0xf641ea85af0b6a 0xd45368c71149e))) (q (q (w 0x98c322861b051e 0x3c2203bc2810c4e 0x195c06382a10bb6 0x175424a82b70e5a) (w 0x10c1b4884503d6 0x1dc0cf81010686 0x10b401a8a6d18e2 0x96c52786470c8a)) (q (w 0x17c13183d507b2 0x8fc003806300b2 0x186c313828f0502 0x16bc03e85b4806b) (w 0xca4445405981f6 0x12ec3dd861d0d7a 0x99c3ba823f0c6a 0xd61408627006a))))))))) (q (q (q (q (q (q (q (q (w 0x18d445986f51115 0x277c4518627047e 0x17143834035806a 0x2e4425d405f8c16) (w 0x1de21a889b121a 0x20d203ecc5f1065 0x173c2de80c78de2 0x12ec38488db00fa)) (q (w 0x1e3c037807d892a 0x12cc527822b18e2 0x340518085086a 0x14a403b83d507ba) (w 0x17ac2168a8b08c2 0x99426382a50cae 0x38dc13386bd0c7a 0xa0432384ab0982))) (q (q (w 0x1d5a081c627006a 0x37407c853f091e 0x2a4c03e819f01c2 0x23c45f82390846) (w 0x14a469680770206 0x12cc2168a4f08c2 0xaa404284c1086a 0x1af41ee8a8b001a)) (q (w 0x99c1ec83d50c7a 0x131c15286570bd6 0x191c71b82650956 0x1de1408627006a) (w 0x20bc085894d0ebd 0x4ea03ecc5f0366 0x1c0c3c38897152a 0x3d7a03ec63d00fa)))) (q (q (q (w 0x2b3a081c10b129a 0x6cc381878700b2 0x1bc03e890d0206 0x26dc7208c710f1e) (w 0xa3c03b85cb1042 0x1af431e83d507b2 0x28c152800d07ba 0x99c1328435010a)) (q (w 0x38dc26084c71516 0x293c32384ab0966 0x16601a82810c4e 0x1be433856d10c9) (w 0x189c14080590c89 0x1de2f68d8680b3 0x12e203ec5690765 0x25c0da41038f16))) (q (q (w 0x8e60818be482a3 0xf4612807b1da9 0x9962b7865a84c7 0x99e0e98da51691) (w 0x12ea140c5990739 0xdfc20943b391b6 0x13a433343b7860e 0x15a604585d888e3)) (q (w 0x17522ffc2571d5d 0x95448b45d583ea 0x3a9c1ab461b83c6 0x8bc37b462786b2) (w 0x8e41838862845f 0x1d545f246458826 0xb0414f464789d2 0x69c76886d303da))))) (q (q (q (q (w 0xfcc13a829c8583 0x19921f9c3c50666 0x904327c5bf1d22 0x1d3c1f983c90b42) (w 0x7d40f986d70f4e 0xd740b881a502da 0x1cb4183822f0826 0x1f3424a86e50e86)) (q (w 0x326433243f3893a 0x1e9c19983371922 0x90412386d70582 0x68c38886110bea) (w 0x1f341f98121023a 0x125424e872d0e86 0x144c2bd42c1860e 0x11ac3d943f389c2))) (q (q (w 0x138628a833a88d7 0x7a2289c10b0d65 0xb6c7ae8ab5068a 0xdfc1f7434585c2) (w 0x16864b884b88af7 0x17d63528ad70f81 0x3a8a32dcb9910f5 0x4d425646a586e6)) (q (w 0x4d609a86708dbb 0x109a163c2c70ad1 0x744551456987f2 0x2140858bbe8ce3) (w 0x106c5358fb08deb 0xe023aac1b30e9f 0x14ca1c0c63d0d7a 0x34541ff475791fe)))) (q (q (q (w 0x130c04285370216 0x1dd60ba87908ebf 0x1e363ff87f7189a 0x1e3e0c187b91049) (w 0x323bac7751191 0x24f407384c900c2 0x1322030c75f0a6e 0x1dd442e40298052)) (q (w 0x13b4272453790e2 0x1e4608580288ebf 0x60c6468f19186d 0x323cac0e714b2) (w 0x25043c88795025a 0x1e46030802301ce 0x1e560db8d7d0d01 0x1e6602d80650331))) (q (q (w 0x1e5461b8cdb1e45 0x140c21787688f3f 0x1e8e3c880e700c2 0x218c41882491729) (w 0x257c2bf88711136 0x1e7427687011256 0x1e3430185368e03 0x1e640cf81c907c2)) (q (w 0x1943d188450e02 0x42c23d849300b6 0x29cc3cf802309ba 0xe04281851b19b6) (w 0x19607380610f22 0x30d442280111899 0x6640b084e4833f 0x1d7c0cf81c900e2)))))) (q (q (q (q (q (w 0x140c28d838100ca 0x29cc3cf810b19b6 0x19607380610f22 0x1e7c08584c507fd) (w 0x39c3c880650922 0x13742d0406180c2 0x14ec0858897086a 0x250c09f406180c2)) (q (w 0x2102030c06101ce 0x31b2032c8b91fd2 0x18429d84c901ce 0x39c29d840e81cf) (w 0x14ec073897300c2 0xa22030c53d00c2 0x1bda073c3030b8a 0x65a09fc8451966))) (q (q (w 0x46c4ed41018202 0x10a468c81e8832f 0x387c1b341999452 0x6620cfc1e70732) (w 0x70c35041999296 0xe062ae872e8513 0x2b2a249c39d1541 0x25e40d944c587ce)) (q (w 0x13763ac87090576 0x7a2281c0850801 0x16ba0cfc19f040e 0x14d469b4207873a) (w 0x24c0b981b08a6f 0x6bc46083ee8a77 0x22046df88008a7b 0xa2616882888c07)))) (q (q (q (w 0x1c060d888c10575 0xa123c6c28305f5 0x13dc07e428588ea 0x195c6228a9e81fb) (w 0x78c0d044758caa 0x114c20c88968343 0x4cc5704791886a 0x6fc2cf880a8f33)) (q (w 0x1d4c3a3479f8ffa 0x26434547478906 0x6c23d1c2c5092a 0x3b4477a82a1009a) (w 0x3541978c21185a 0x24d44a7884306b6 0x12e43a389870dbe 0xa446e5849d0976))) (q (q (w 0x101c1c588b710aa 0xcbc19b84708e8f 0x11c62f682f2866f 0x15e42bf80470eb9) (w 0x152c2a38a450b3a 0x754087457989d2 0x17b672a8ea2821f 0x154223bcc4f08ed)) (q (w 0x27223aec72f0ac6 0x20c2fb894f052a 0x1d1441b88690972 0x288a041c87702a6) (w 0x1ec55b47458522 0x11dc0e0881e8f4b 0x1e9e2de88ae88ef 0x10823d8c3e10791))))) (q (q (q (q (w 0x65a0e7c2ad039e 0x157c29f42ad83ea 0x32c13180c88f67 0x28442242638032) (w 0x14bc2a482368f73 0x2b043ba87870942 0x13a40a181170e06 0x50e40f8869113a)) (q (w 0x211211bc43515a5 0x62403544398872 0x19e005806680d7 0x1e4a297c023188d) (w 0x39bc78645498046 0x1e1e0118c188eeb 0xaea33cc3bf0cf1 0x1c14531479386e6))) (q (q (w 0x444e447c58e5e 0x1fc23f0c85d1056 0xf1414e47e58142 0x6c43f3c1c5078b) (w 0x12544a787590e5a 0x113420747e99312 0x8c0e1885c8fd7 0x8c3dc885c8fdb)) (q (w 0x307453c87f70fda 0x235448447b98922 0x1254396887b0586 0x124460e88450046) (w 0x29e440587b91166 0x1b323dcc6b90d7a 0xe644cb405d80ba 0x59c2fb47ed9ba6)))) (q (q (q (w 0x217430888488ffb 0x106c2cd8a58903f 0xc8c3b0441b836e 0x6642014323824a) (w 0x166e1718e991452 0x208648c859714d5 0x1fae57b87eb1431 0x1d3a1bbc51506ed)) (q (w 0xdda28ac5990b2e 0x277c20785af0a6a 0x2bdc248800b0b12 0x1ad429787f286ef) (w 0x1cb42db8a5b0eaa 0x12545c7846f129e 0x1af435c8beb0972 0x21457b88450922))) (q (q (w 0x165c50c8599013a 0x1b341bb87eb0f72 0x12441bb8a1913aa 0x124630e88a486ef) (w 0xd7202ec05d06ed 0x17ac14643778612 0x22ca146c6b10bda 0x2144f2452f8d86)) (q (w 0x1864139824e8b13 0x2bea127c47f1bb2 0x2112139c5c50536 0x83451a429b987e) (w 0xece1d98d868c33 0x104c25c865f0b99 0x46e1c2811b0d3a 0x228a1a2c34514a5))))))) (q (q (q (q (q (q (w 0xc7c43645cd863e 0x20940e0863d1146 0x1876011887b1336 0x160c111826d1745) (w 0x16b4386872702d6 0x11ec0e8883d0cb6 0x187404284c71bda 0x3f34451886d069e)) (q (w 0x266c41281c10c7a 0x27c20b5c02310f6 0x13243ec846116fe 0x2142c28505098e) (w 0x36fc0d8810b1116 0x21ec7e681c31192 0x228c31e886d0046 0x22fa230c4b9129e))) (q (q (w 0x157c2ae81b70336 0xe742d785b50a8a 0xc0c23045058c92 0x14146d6889688c3) (w 0x7ac2f585d302d6 0xb9c46d8db30cae 0x118440584830976 0x22b4011887b0c7a)) (q (w 0x1c5c2e644618606 0xca404c8751157e 0x2114451886d1116 0x141631e830308c2) (w 0x5ac4028f6b1015 0x21b4011887b0a0a 0xc0c45988a30c7a 0x22820b5c461108a)))) (q (q (q (w 0x153440844618cda 0x442a6450590be 0x1fba008c88b104a 0x39d43c4454d822e) (w 0x1876431885f10ca 0xc0c01386bb0959 0xfbc4e183ca804f 0xdbc11881e8895b)) (q (w 0xce41b842318566 0x1c66e823111e6 0x8c6105802711de 0x20940d7838d0e45) (w 0x16b4350886d07ca 0x12543a987091282 0xacc15b800f0906 0x23bc118812d0216))) (q (q (w 0x2092013c20b004e 0x4b401389410382 0x32fc04140278462 0x8c676886d28107) (w 0xe361e4804d0795 0x54e43b847702a5 0xd4e2c1835309c9 0x3ccc1e5c967112d)) (q (w 0x11de05f8869060e 0x21d232fc04916ad 0xe1440a46b59422 0x138407746c39112) (w 0x1b362c5868e89c3 0xaca13bc2770ee5 0x8c1718a3b19c6 0x10f447184b88ea3))))) (q (q (q (q (w 0x1ee61b986a08eab 0x1c023ecca0118f5 0xcbc1f747eb810a 0x12f2186c30d070e) (w 0x21721c3c0970882 0x49a40ac87102ea 0x1a2c24a41278d9e 0x20be08a85f09047)) (q (w 0x104a418c2f50f0d 0x20de183861112c2 0x91e12082471375 0x27ec17888e512f5) (w 0x3b842ad855d099e 0x7ba267c5b70b6a 0xb8c201878703c6 0x167c51d8e990682))) (q (q (w 0x7be77a81e083c7 0xb02201ca970929 0xb06011885b080e 0x1daa2adc79f1049) (w 0x2be42ad476b8d9e 0x3e5437b455b836e 0x9411d479f845e 0x187a012c15d0a82)) (q (w 0x36ec15a415d934e 0x8cc021423b8566 0x1842021c0c50192 0x102c3b640c59cae) (w 0x70c401440b8c22 0xaae15588449077 0x182073c3eb01cd 0x2112030c9ed0896)))) (q (q (q (w 0x161c43c43eb8146 0xea61d489508897 0x14fc21980eb1ecd 0x3e609580f91332) (w 0x208a095c2e71089 0x324c2a142e7858a 0x1e4426445878a82 0x8a411a85e69087)) (q (w 0x1b443b884868453 0x179e51285d8890f 0x111a3b8c0590ca9 0xd72223c95b0e1e) (w 0xffc3a1808505f2 0x225405a42f9892a 0x1392387c657128e 0x13c379487d82de))) (q (q (w 0x88c5444887809a 0x22a616d8844912b 0x211212ac2551089 0x45c23046418c82) (w 0x1a3c43844618a9e 0xf945da48bd902a 0x231615b82ba9183 0xbca34cc6991089)) (q (w 0xbce2f587030fae 0x11f436c8da108d5 0x11f611c852688d7 0x682293cc331089) (w 0x21120d0c02305ae 0x1b5c38d422b8456 0x2b5238dc1fd0e07 0x1fda3ebc2f903d6)))))) (q (q (q (q (q (w 0x19d470148c983fe 0x214452088008ceb 0xb6e16d861a91a3 0x1fcc398868b13f9) (w 0x21b230dc495108a 0x2356451885b1776 0x15140d186cd0b71 0x1e2c0db813b0b42)) (q (w 0x8e209dc4e90972 0x1d8466145b98a8a 0x235e11d8c7a8d9b 0x211246ecca31741) (w 0x7c43248df8562 0x1814612401f9132 0x8343ec88d69133 0x238632d870c91af))) (q (q (w 0x6c4085808511ad 0x238e25c894f09ca 0x216a2cec01b0b39 0x31442d40398072) (w 0x235c33680390cb6 0x3d40858085108a 0x21b40ba866d063e 0x162c2a28b888073)) (q (w 0x16dc4af878b018b 0x225c73684b90b6a 0xe601c81b70ab6 0x143c088d509e1) (w 0x61c69387270a16 0x211446b88b308fe 0x3c6c0858085012e 0x21b40ba866d063e)))) (q (q (q (w 0x12e44af894f0a76 0x1e0601c83031cda 0x35242da8b531849 0xe41818781036e) (w 0x1e067e688e28073 0x2062472c1d11dc1 0x21c44b581c1172e 0xe601c88a291db)) (q (w 0x3642284c3150a11 0x225c347811f090a 0x214048809512ce 0x12e4336831f0f2e) (w 0x2b7c6c8448582ea 0x23be0428967112e 0x2112479c98112cd 0xe409c88e30212))) (q (q (w 0x1fdc4cd881091ef 0x217443580a10f6a 0x211424284b90f16 0x2ab444b84e90f02) (w 0x1e0647b80390c2a 0x61647981850b69 0xc7a3c0c781079d 0x225a3dac86d133a)) (q (w 0x253c44587b511aa 0x1e0601c87810972 0xb2436383e5180d 0x1cda164c6cb0dae) (w 0xcbc187c30f1dea 0x1cde6458ad88d8f 0x323dac0391115 0x32479c58512e6))))) (q (q (q (q (w 0xbda47bcc631faa 0x9cc1b68229141a 0x103c4bb8a651fba 0x23dc0c2855f1fa2) (w 0x1cbc229810711e6 0x41e3c087b50606 0x1da415b8503187d 0xe5c73a81859b66)) (q (w 0x34645a9898d03d2 0x8a6106831706e6 0x1fdc4cd86e31021 0x8a442284830142) (w 0x21744358107112e 0x8a63c087b50606 0x7a4139c10b0fb1 0x34645a9898d030a))) (q (q (w 0x83418b894106e6 0x1c9c36386ea86db 0x131c23d81750e22 0x172c1a78003010a) (w 0xe5e08b88128007 0xdb442280031165 0x1ed41818229020e 0x12ac57840038f02)) (q (w 0x21ac1b18a0f0982 0x1c02083c54510ba 0x3f44042848f056e 0x1cbc18189670abe) (w 0xbcc403422982ea 0x1304412848f1766 0x8a442488790abe 0x1c542a28303020e)))) (q (q (q (w 0x1ed43c0872f08a6 0x196c29e41078006 0x2e5c412422989da 0x494371822905e7) (w 0x235442d86ff06fe 0xc44b887b117e 0x2ea001c8a3020e 0x204205dc7af172e)) (q (w 0x7041794107972e 0x2c0a114c0030d02 0x2e5c2da88130b16 0x6dc114881510f2) (w 0x1a04476855b112e 0x2e5c5f742298006 0x156c0db830305e7 0xc05d82290d02))) (q (q (w 0x162c3b142298072 0x266c2da844b1022 0x156c44b81b70382 0xe405d880511da) (w 0xdb6001822910b6 0x130404284351af5 0x1a5c6c8847b098e 0xdb440a885d10f2)) (q (w 0xe405d88ed09d2 0x225c114885b024a 0x2fba114c0030ab6 0x2ec11483031336) (w 0xc0db855b100a 0x238c42240038072 0x8c2114c0f50073 0xf941f18049059e)))))))) (q (q (q (q (q (q (w 0x138c605831f0cda 0x216445b83070b06 0x146c02b436d82ea 0x14fc27c80f905d2) (w 0xb3c65c40578392 0x222c0ba822881f3 0xc45c440f90da 0x216c07c89868957)) (q (w 0x184442d40f987ca 0xc7c049809701f2 0x21b40ba836d0956 0x228c4458003081e) (w 0x3c0c2588ea281f3 0xa244228373041a 0xdb643487f70142 0x28c147862f1309))) (q (q (w 0x196a271c8cb0cea 0x21405b81d704c6 0x138c42282e713ee 0x12543ac862d06da) (w 0x2de07c800310d2 0x21437f8bb911ad 0x5d415d87010ea6 0xf941248bb489c7)) (q (w 0x1a4416284850712 0x1d64396884511ea 0x12dc2e5849511c6 0x22e445f8175069e) (w 0x228c00180f9016e 0x11dc042831e816f 0xc42a88690716 0x2ba223bc0b701f2)))) (q (q (q (w 0xc8c5f484ed0b16 0x10d444b84e9024a 0x232c264896708f6 0x211414487f70146) (w 0x22fc42383631c26 0x2de07c80b708ee 0x12e418f879711dd 0x3e405b832382ea)) (q (w 0xc0a940b79146 0xfcc2c940f9816e 0x1b643cd87a90b7e 0x12c36544778d96) (w 0x16840da879b002e 0x19a408585930616 0x19d42dd849b07e6 0x15fc25084950e12))) (q (q (w 0x1a3c27484b90f2e 0x151c22343f382ea 0x8e40da8467002e 0x12543848a7f0b42) (w 0x12e43cb857f0942 0x11da223c68f09d2 0x47c14e890900a2 0xb1422381a70246)) (q (w 0x128445f83f3108a 0x1cb43cb87cb0afe 0x125425c8e6d0d1e 0x5d427481bd0006) (w 0x156c44b80f910da 0x2062028c5cb016e 0x25ac07cc729189e 0x14605b81c100a2))))) (q (q (q (q (w 0x49443681750815 0x22821f9c55b112e 0x4941f98863076e 0x156c44b805110b6) (w 0x313c4084051816e 0x309402b40b78fee 0x225c2af84f90cb6 0x201c09283e11026)) (q (w 0x1c240858849103e 0x125433682290726 0x217440a887110de 0xc8e191885c80af) (w 0x19b404281250795 0xc8c02b43b7863e 0x1f7c45e405790e2 0x15c2ad8897036e))) (q (q (w 0x103c451405180a2 0x189c090870280af 0xb3c39386d50826 0x15ec709847f0596) (w 0x211c1b18867130e 0x14ec3a1875910d6 0x216a1e5c4950e12 0x1b643c184f1024a)) (q (w 0x61c69387270a16 0x19b404b88b308fe 0x14ec1e58175063e 0x12e43cb84950e12) (w 0xc0c02b88a31116 0x15e02885cb0956 0x7ba1e5c0510605 0x2144b38897023e)))) (q (q (q (w 0x19b41c4838f07ca 0x27dc70a82c50fd2 0x5d445f88e3108a 0x15c00188b910da) (w 0x1b5446343f39146 0x11ec4b38727112e 0xb3c3fb88cb0146 0xa2442287430596)) (q (w 0x384c24a89870e1a 0x21ac423836310d2 0xfcc02b80510006 0x103e1bf885a8817) (w 0x15c20583b710b5 0x2f7c3ff440b87e6 0x29a414488451ebe 0x2274427837f1c26))) (q (q (w 0xfcc20588631142 0x163a02bc00300ae 0x1b645798d270f06 0xc0c08e81251166) (w 0x19b43cb80970126 0x250442484b9063e 0x2054438805110de 0x25021f9c05710ba)) (q (w 0xedc424440b80ae 0x21c442e83f30816 0x2dc6a4405780ae 0x2de02b81c10386) (w 0x20721dbc8cd0895 0x4021f9c83b189e 0x18c0388a731e2e 0x30fc4c288d70eb6)))))) (q (q (q (q (w 0xdc2031c20d0566 0x6d4006810b0642 0x18c042809b013e 0x156c0db820d0316) (w 0x5d418184950e12 0x15c0288d49016e 0x22cc370888a80e3 0x5d41818071108a)) (q (w 0x1442ad8897016e 0x7046a480f900ae 0xfcc6a4407180ae 0x142c268409b8382) (w 0x2a404981870db2 0x5425c87971116 0xdfc2098e85060a 0x1bdc0a9809b117e))) (q (q (w 0x216c09280b702ea 0x156c24a8743112e 0xc02b80710796 0x15c0e08d4901f2) (w 0x18e051806280e3 0xc840948905053d 0x2114396800d058a 0xcc24a8085013a)) (q (w 0x1fdc408826300c6 0x10c02d84988067 0x98c3de84c7089a 0x22cc48480850992) (w 0x3aa416284950e5a 0xcc4028063108a 0x6dc00183cb1172 0x70c0288d490ab6)))) (q (q (q (w 0xce03880570382 0x1ef422689af0085 0x28c75484c904c6 0x35240db844f1196) (w 0x10e02b80710796 0x7b41f281ef1211 0x51c459830505fe 0x22fc1bf84131d0a)) (q (w 0x10c42282c510da 0x12543ac872d0e86 0x156c44b885b024a 0x15c01983cb02a6) (w 0x235a001c87b0006 0x216a019c20d0a12 0x331c1284043930e 0x15e184817680a3))) (q (q (w 0x1e202dc6b90005 0x3c0c422888b0132 0x1c344a782b706e6 0x18e32d84b90b5a) (w 0x32038cd391089 0x26e559805d0f32 0x27e10685ed0019 0x59c1f38353007d)) (q (w 0x6ca01fc4830ea6 0xf1c1ae40b78242 0xc2cc80628203 0x16bc2a28a5680c7) (w 0x1f543a9839b104a 0x1478906 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6862891436129814577174),(1,1117019715812196538),(2,220453289410566),(8,927825091961036847),(12,113811332997265),(15,708171223749483500168295079958),(16,136904701501641),(17,1581239),(18,576945348234175100076168495248),(19,129204898619527),(20,113812741292054),(21,963884132261617799),(25,571990564692568890774989701235),(26,15906488491),(27,981870486713802769),(28,1040432122323795994),(29,121509928083591),(31,292766415063351325),(33,819721656997380128),(40,32038231518424478720802822),(41,981868287690989591),(42,71333560143779537324466315),(43,2332699957505438474630911179841551),(44,1941675),(45,1117021915707867322),(46,14698537099),(47,75264524655616365983866994),(48,118761685901513),(49,5030609576804516567885947270078496),(50,11142914413086481178641),(51,6899897523071393882256),(52,113813211979915),(53,119859249913883),(54,869290946961080462),(55,70730646787462470421659686),(56,1040455772025577518),(57,1121499123834839191),(58,87971199066253),(59,108203325485551235583762470),(60,1288131758478589966),(62,7464223873909382567510261274902572),(63,981884784526180375),(64,544755279439118145865691332752),(65,8855301948774091194415),(71,614091105900306089425457766568),(77,8523413695980551921847),(79,571984519989683841333472575603),(80,35737282281489),(84,12766200861180407791708),(86,614076597093140548022477062305),(87,117659959230615),(88,74962293200719306162569384),(90,1053956124741828779),(91,1288059732145324039),(92,9187564043225642893426),(93,113262583201825),(94,65288783350142316842197135),(95,1080983769819512859),(97,1053956123936522411),(98,856757878497498425951418769441),(99,8633778846318163394574),(102,100616656707630),(104,1040455770481967273),(109,12953329688),(115,9187514493733734596722),(116,10551893424772149936153),(120,10469515297),(121,869298094323687600),(122,43433863675930),(123,1085496167889576137),(124,8043645193583522488344),(126,64987621918987124745617555),(128,93693927983656080322551830),(129,343),(131,102265117949976),(132,113252852039706),(135,1121502421832638609),(136,1859771),(140,7600743172038122463310),(141,4464630028179209642009),(147,25993897478173524536410118),(149,132503030603822),(151,118207768879242),(154,8043748803868984664179),(156,981897980947316763),(157,517963990765715489),(158,9187460451637516640371),(159,927837190413828118),(160,9187564045424532250829),(161,39881261914266267995792912070419415068),(162,1035933477075992609),(163,8892321553651646079008),(164,284758549830683712087677796358),(165,10469466139),(166,1053962174069301386),(167,74961296707196870690463759),(168,1288072925882269703),(169,131954281152545),(174,1085464275340427320),(175,846820508149126327687409426454),(181,1085493968664715378),(191,8080516174183870578843),(192,119857237680263),(193,83572547919905),(194,22016477890801057204007311634448564491213873610774),(195,12765628834200420999227),(198,9187518998981891260583),(199,10200997911),(200,1085473625619161248),(201,9150566894760553275417),(202,12618694462029278437398),(203,11437526309087280939033),(204,70729281728434558066753693),(205,124524967775502346167525408),(206,132504104542361),(207,1121499123834781831),(208,1058472369222705325),(213,1558295504352829451),(214,10552519497145680920590),(215,157232310468630),(216,157232310468622),(217,157232310435854),(218,157231907782670),(226,1441187618913386528),(227,33853944681715447718035462),(229,1121502422637977753),(231,6369154516018870414313640757256242),(239,111234457600773039487164461),(240,222104838832168),(241,64986884085264518724386961),(248,104584702257691367991533587),(252,886437612163876186140134916160),(255,1288072926284922897),(256,5050894457754516731096352951566487),(257,792729753027223687),(259,981903480452661362),(264,136903090692231),(265,10738671702),(271,1085496714558021798),(272,891425031574052344718489616454),(276,1040432124538388506),(277,136905372278830),(279,4243016879570935824406),(280,2029376059480614297610),(283,113813212102727),(284,517963990832963606),(285,833264898855452814),(286,869290946692645017),(291,17833574512392270791196678),(295,60149737269758787654810196241998233606),(298,102815948431406),(304,8892389088408227872910),(306,136901345615986),(307,14429986973),(308,117659959230487),(312,65894058065325254806978592),(313,1040432131384664087),(315,34760565381062160053256230),(319,120410953375858),(320,995413728974577778),(322,537327639682967164737387872394),(323,136905372786861),(324,62126769504273),(325,136355885252723),(326,59488003666212613389503346504907972711),(327,15705333875),(333,8633913987295756763182),(341,792727004046802990),(342,93696215596118192817561625),(343,16443531378),(349,1441187618644951072),(351,819754100241612915),(352,58334914056482007516717084),(355,508963386433069073),(356,6490670674305263026353152637091846),(361,33851841631294956146851856),(362,33852284366665173325643792),(365,8892366574258851537069),(371,508942495175147534),(372,981901281160478835),(377,74962034874235885305725085),(380,579412159893152001696259637270),(385,1925234),(390,6491128712119761822664052644716562),(391,34456378341592113434738703),(392,34456525915544701768908806),(394,113259563843727),(395,8892371076209278574706),(397,106113677058071),(399,50031738748942),(400,100617327632498),(401,571990867145398201126371196960),(402,932351236476379278),(403,117112149532786),(404,128657490829387),(411,517963990765641781),(413,981902380739747955),(418,1121528813870317743),(419,4462605538603907146411177665495180),(432,6789226010846232313882),(433,9150449853955188408377),(435,1121499123901980838),(438,39881525585591116611337161991663337504),(443,11437499269896189689875),(448,136904701567183),(451,1504258905692782599),(453,9150666030035837517881),(454,1414163272303001611),(457,65894058092349051057471520),(458,1080977167783157775),(459,864774697177841687),(462,995415378846400626),(463,64987511238522682488291475),(468,1121530462063730841),(469,869290946088640665),(472,136901614207129),(473,517972787999858726),(474,1116998273120755879),(475,9150449838008108851216),(477,1116994424628682904),(482,91276150149420264703877134),(487,128657491705971),(488,1080990362527006776),(500,132503232192687),(501,113809185431598),(503,1441187618913452064),(504,2250764014361208225820),(511,2147663886),(512,2398328957551801188366),(513,30239925518358),(519,100063678832697),(520,1121523865061326963),(521,30790016974870),(522,126458401448087),(523,544983387359035417),(524,48384350666807),(525,932350687727288353),(533,932341341542989970),(539,8043753311868605218931),(540,118211392626734),(541,616560940574830852306510250128),(545,1581110),(555,3539127),(556,1040455773166362759),(557,981902925864427635),(559,75264192533143952200892568),(560,74961443997391345747755033),(565,3991988576910657747944928656685325766904332294),(568,13872496541113814548536),(570,8892389115896488394927),(572,1121528814138876111),(574,846820508149536170096974290966),(577,413),(579,32039854976035745423245318),(583,1116998272919207993),(584,109416420787237731149889578),(585,1121516168412774514),(586,432),(587,1396163716932059174),(590,420),(595,490950636989677608),(598,53175488961148411874944578649900449818),(600,1080969475833340048),(602,416),(604,428),(605,424),(606,1504245711217672206),(610,1414166021082071069),(615,1085485721589391520),(619,968376736571383955),(620,71335294362919492103053487),(622,130872677081342682534772758),(624,4422102624257213091369524367876211),(625,4685689757391776525440284788916256),(626,2147696662),(627,86445058975838579231752206),(630,119859250954267),(631,9187564043225978830963),(634,968391028141899890),(637,9187519000082476769395),(639,8634044614227690414194),(640,4243215057748501389391),(642,708163969013821061041228300335),(643,75263786704774880480723059),(646,112443752355270242096021554),(647,96768433111086),(649,1072111384775679615552410804238),(650,121510732890145),(652,1103501769634365555),(654,75264487744112722489966707),(656,9187559539076595622088),(657,10552519497145412935712),(658,1121523865396904051),(659,1085462629361762350),(662,1121514517198987417),(663,579374074449802197961141338130),(664,121510196109427),(665,1540278906820018198),(667,65894464010804413272228039),(668,11437499287489785290790),(669,1288079526508888075),(676,10552406893405934149686),(678,684626314036174864),(680,74962256293718162583183475),(681,1035907086716551247),(682,9187564043225978699891),(683,136903762043084),(684,8634112156672665083962),(685,1761313),(691,14564294809),(692,869297544232173725),(694,517972787932479526),(696,75264487744095128156168307),(700,57491565274013368737156950738342133766),(701,11806461178467179749408),(702,1558296054712582170),(703,1558295504352788506),(704,1121523313761656947),(705,32989308665882),(706,8634008573885799587975),(707,968387732626915470),(708,157240297381920),(710,1612416770911297606),(712,1441187618913443865),(714,32038452901873012317683722),(717,70729281728434008109613201),(718,3357663246469174509575),(719,14429692049),(720,47834259308566),(721,616559126411297644121521619088),(722,75264487744115471537471603),(723,10551929466763308433433),(724,3247018808627060539418),(725,932347389125427371),(726,35738154827808),(728,10738180185),(732,977344347165614102),(737,75264487744095128089059443),(739,1121501871070216225),(740,517972787932512298),(742,119850727112718),(746,463901001410535466),(747,1288077326143430681),(748,463901001410535438),(750,8486434621845811880075),(754,100617461899411),(755,58337459918857551714050062),(760,43433863675926),(762,75264524642109967228846195),(763,32989308600346),(764,15053083657681976754216),(767,932341891634405515),(769,86446682532540587306393626),(771,136905372663977),(772,14497095837),(773,9187564043223428407410),(774,16711393313),(776,517946946456313882),(777,8486470650642897944723),(780,9187564043223428407471),(781,72542633510307560251719694),(782,56829162313820535711506753681273577530),(783,66527433523256),(784,7600896313664087523350),(788,6863017558368448749683),(789,59487983428382150590640564383324520527),(790,96722588789153246367678496),(792,1058457524674879630),(793,1441187618644951069),(797,2250768520160596983833),(798,1532018),(800,8892172917275247042606),(802,539798076422185381665561829398),(803,34760011924706101771321366),(805,5608458752491461664792),(806,981902930159935603),(807,67133519155187911042231414372339908647),(808,8597025012095827361942),(809,1085495066498539680),(812,846820507706404471567714803734),(813,105565599793213),(814,102265051111451),(815,32038452888361113923944463),(816,1053928084376207393),(817,9187559539076192968818),(819,63779392602162),(821,569516195771272647961903939699),(822,50031738748950),(823,7785363769252576936051),(824,120411020042385),(825,569518312461471699435135221875),(826,614090803558139171936910303347),(827,463901001343385614),(828,8043708236829399711766),(829,96723215973969593341706272),(830,851280397144834163),(832,12282200097),(834,1675403390463221812),(835,7600923335263932358715),(836,50583642456090),(837,15975173128199684227086),(839,517964540790104090),(840,11806425149670160719904),(841,1121522765750984904),(844,9150666051479267237934),(845,13872496542763753201720),(846,544999332492271641),(847,104576326629737570555781179),(848,35737886392352),(850,6863013053118949515321),(851,1053962721006289067),(853,1121502422705283248),(857,1072111387911702669827462397966),(858,8633941019883402027051),(859,296761785104262134830914751935056557793395),(863,1103481976277581939),(864,8855202846491604951089),(865,9150512885651294593079),(866,4464621029226359218201),(868,103371201177185291808202822),(870,57494912166266088324436146942078353434),(871,216055242899462),(872,218254266155014),(873,213308745809960),(875,222652312666118),(876,224851335921670),(877,224853617901608),(878,7932937721842857205875),(879,3449143),(881,124528251295933721028591641),(882,3547451),(883,409860005374984217),(884,216057524879400),(885,481918149437284378),(886,11806208973589243494429),(887,463919145969901590),(888,50029926785038),(889,58830449360938),(890,157240565883023),(891,1745010702),(892,48384350666774),(893,1121523862913581171),(894,7505070978810781986970028349177906),(895,3383583),(896,2398328957551801221134),(898,981904029939548275),(899,9187496482082192269426),(900,3547423),(901,1558295504352813130),(902,35738154893344),(903,596757829582435369604154261679),(904,481917599077490714),(905,3186987),(907,761889),(909,30829305680793252013359110),(910,1950094375933706257),(912,14905446625006609326090),(913,6490532023206920968054703158140934),(914,950359589014364275),(915,50032745381907),(918,3547439),(919,127008090284239),(920,130875075275209289555632142),(921,9150666051479267647654),(923,1053963823470993606),(924,3383607),(925,708163969235181989925675720736),(926,1288055334098911249),(927,118761685672083),(928,14698094737),(929,3547447),(930,8486326530504804843567),(931,614090803521047484716036775968),(932,119860928594035),(933,13208332681418425950255),(934,7342801794834034060705374474338346),(935,112160656195617),(936,8486371564851475628166),(938,463918595677175822),(939,12618505269611363713046),(940,3547457),(942,72544072590571531473723507),(943,981886983817396246),(944,1288077325875019802),(946,8154384220769223819403),(947,224306009833544),(948,7896138818633998917771),(949,179771359182854),(950,517946396499173398),(952,16174678187),(953,517973337956999210),(954,8633913992795529773191),(955,12765664863547799822362),(956,3514703),(957,8523413693780991590577),(959,70730646877534465519370282),(962,69521277926230652866912298),(963,74960522097085759171559576),(964,103367400792108542871592982),(965,3514711),(966,8855301950424768381072),(967,105563317993505),(968,1040445326731444279),(969,1441253589946597408),(970,14698340385),(971,3514715),(974,10552519497145680920598),(975,62266542416893019322269718),(976,103915594293263),(977,508950192964624416),(978,61964384938171274156474513),(979,8855491060922825105507),(981,1080977172481572918),(982,11437526309087952166950),(984,1414234190802993194),(985,118211594100886),(988,101709188038688),(989,3481963),(991,927841588460568591),(992,1121528812863561843),(994,69823509831548701609443443),(996,1085496167889313961),(998,3449203),(1001,132504104607790),(1003,2609501646690149681366491755837304198041698326),(1005,9150670556728431050952),(1006,13758627997),(1008,7084387479601360928782),(1009,2629943),(1010,5756032705081003737116),(1011,6491118808599484406086204083363854),(1012,58030837683970552075911182),(1013,5276061569846257909786),(1014,9187523502031762809013),(1017,1080969473349263407),(1022,32989308600349),(1026,12886081569),(1031,1116992773347090489),(1034,981890284365807643),(1035,869297544232173721),(1040,14698422425),(1041,292760367212527630),(1047,355814610286411801),(1048,614091104387461367711719948433),(1051,58336574272455841167917078),(1052,131954280636463),(1055,819750799357165583),(1056,1360149213027319825),(1057,1040445322906239031),(1062,136902620717201),(1067,11142342363015744405542),(1072,1121502422638174368),(1086,50029926727699),(1091,58830448975883),(1094,199018786078797),(1098,1360118426701742121),(1100,1121528814004576413),(1103,136904768413849),(1108,132503030833198),(1114,1612345298024603689),(1117,14352854951277199802385),(1118,65893541556454353273544768),(1120,411078048215947592297046454630857218318378),(1121,8634112154473641828406),(1122,1441249191900151840),(1124,86445058939803186887917590),(1127,9187564044322335940742),(1128,708171222421128775677394935840),(1129,1035947773545725979),(1130,10552519497147426201632),(1131,1040432130981806222),(1132,968375087236817043),(1133,3481959),(1134,3209985700643714891790),(1135,96768432914478),(1136,7084387479601428234272),(1138,132502963593361),(1139,9150666051479267770566),(1140,13892804747),(1141,129206509478030),(1142,119859653066785),(1144,11142297321521979711530),(1146,11806425149669892284448),(1149,932341891634348167),(1151,13892698183),(1152,13892116495),(1155,1288079525166710798),(1156,11142315338119512449038),(1159,1085468127255666827),(1160,11437526296992653131814),(1161,10805714968),(1162,8670902065329001414720),(1163,8486322025807343861928),(1164,14765531289),(1165,27506272503542194532073478),(1166,1044962122311065775),(1167,1121523864993988761),(1171,1612416773058781282),(1172,1540340479806816278),(1175,102814874558598),(1177,12765664862997775466555),(1178,3481903),(1181,972895731307700371),(1184,1499200),(1187,8597218666330316988586),(1189,869290946961080477),(1190,1040432131183337622),(1191,3514655),(1193,131951865233435),(1195,106114953125934),(1196,106114751733806),(1198,1085473625686343855),(1199,3416411),(1202,1058442131310518414),(1203,127008023109774),(1205,981890282352754721),(1206,74962293200719307370725518),(1207,14698152089),(1217,113813211955339),(1218,1040432130981970062),(1219,544971292731113504),(1220,3506368),(1221,8523413693780991590574),(1223,13208413754460270542886),(1224,842269899086766219),(1225,932347939015483531),(1229,132505043935377),(1231,1035930179346415643),(1236,579425459663930110096941596806),(1240,8486484158686758821927),(1241,851282596570955932),(1242,120960776151197),(1244,17833685210871661313736710),(1245,1918659564040838266886),(1246,32340684347767820887670790),(1247,8855486620552029077654),(1248,1630414672786972770),(1251,113810661818503),(1252,1288061931168702478),(1253,136905372786737),(1259,103915594293390),(1260,96218677321870),(1262,3416427),(1263,1794162),(1264,132506990731465),(1266,157240296472590),(1267,8892262988718240293006),(1268,83568722632727),(1273,3449191),(1274,1121496924475826326),(1275,508942495779250208),(1276,118211594215559),(1279,1080969473349509184),(1281,1117025214578606280),(1282,14564384972),(1285,16711885004),(1289,132504104468625),(1290,121510196502728),(1292,14832853192),(1293,8634112159971199967296),(1294,8523238035801190350995),(1299,16711868576),(1301,1080983767000760399),(1303,129206509232267),(1307,129207314800838),(1309,106115221545105),(1310,1288077324331466777),(1311,1080992018237939880),(1313,14765531281),(1314,27506161805062804009533446),(1316,1035948325181448397),(1317,136903627784342),(1318,2066283061724913516558),(1321,136905372786864),(1322,1121528811319795872),(1324,105563586494497),(1325,132506856521949),(1326,1288061931168702486),(1327,708171223601909577270332014624),(1328,129206508986507),(1329,1040449725517127830),(1331,1396207699544703031),(1332,2398342472750273396758),(1333,13691789465),(1334,1085494518957400233),(1337,117657945956491),(1338,10551947485560401297437),(1341,9187523489935322841248),(1342,13490135185),(1343,1288072927291588630),(1347,6420192101313167835270),(1350,1288079524898250777),(1352,106115490029721),(1354,1802329),(1356,136904768421977),(1358,1035945575932575944),(1360,16711909591),(1363,15906570445),(1364,13208413754460270772294),(1365,9664323599),(1366,129208120172751),(1367,1288072925815160849),(1368,8560329705974331457736),(1369,1040455772629557383),(1372,9150269686871960772624),(1374,1117005966950203407),(1375,1558296054712582203),(1377,1310809),(1382,1288072926284955665),(1383,846825948315481241548315213846),(1384,14497259677),(1385,113813212414112),(1388,1053962173465329862),(1390,15090724729618744590346),(1392,8523382168583599734931),(1393,26297235985448724523532298),(1396,14765236369),(1399,34155512103393491939852303),(1401,856725237389638869256136818714),(1402,10201260055),(1411,1085494515534741673),(1412,136904768463029),(1413,596757829582484924594896044208),(1415,106115489988665),(1417,792729753094414482),(1418,225331384385924658206408327174),(1419,9187564045425672847533),(1422,981868291314892833),(1423,72542670448848202592682128),(1427,108203104088588605979287631),(1428,111829881547431942942285874),(1430,12953198685),(1433,74962293200719308108980422),(1434,132506721984657),(1436,869298643475431581),(1439,136904768585912),(1440,127008761258150),(1446,8560329684531908362414),(1447,1085468127255675049),(1449,132506856513737),(1456,1121528812594921645),(1457,1121523315976560841),(1458,8560329705974532849870),(1462,1040445325121503367),(1463,17531343052985563827470346),(1466,842273746773524627),(1467,1612416766616059942),(1474,869297544769167533),(1477,72846414752956829064896679),(1478,1044962122311327951),(1479,1035947225669820618),(1481,1121515068766748853),(1483,1286297),(1485,127007486197961),(1486,1842034374364004401),(1487,13208413748962376736809),(1488,1288077325875019790),(1493,127006881923177),(1497,132506856521931),(1502,109412029908202684592807978),(1506,132504104575136),(1508,113812742193227),(1511,17531416866987303042629638),(1516,1040449725315375251),(1517,13824811023),(1518,1121523315305160857),(1520,1121530463137489065),(1523,968382784086392978),(1527,74962034874235885305725080),(1528,1121516718302814411),(1534,1121528813870399686),(1542,65288967957211685621801110),(1543,70126220951337874474057905),(1544,1049465720663236750),(1547,118210788794518),(1549,1950106471165780006),(1551,224854087524358),(1553,222657211752454),(1554,14832697501),(1555,14497153181),(1559,113812741644303),(1560,127558852501670),(1564,8486322025257252274310),(1565,32039412254177976394047494),(1566,896312544523829383),(1567,8633913992245169733770),(1572,106114214731921),(1574,86446239720610822038487062),(1575,10537345169),(1580,1040428282691272873),(1582,106115557187752),(1589,972895730300936330),(1593,16711688349),(1594,8486470663288824971407),(1598,8523413684433464967302),(1600,1040455773166624934),(1606,14496800913),(1608,11437499272096421175334),(1609,977399330801049742),(1614,127008760782983),(1615,1085496166949920910),(1616,1121528813870399654),(1618,1049465171377447046),(1619,1035911484024561697),(1620,1121517817747382456),(1621,1035947225669755014),(1623,136905372827849),(1624,75264635322563962112106638),(1625,113259361722383),(1626,1121502421832769696),(1627,869298094323687584),(1629,1540279456911474743),(1630,927843788289327131),(1631,1080966175620202523),(1634,927847080649941007),(1637,56826413423925238221193362),(1641,8523413693231168536710),(1643,101716571013289),(1644,127008760193063),(1648,1080977172750008378),(1652,968374537145409671),(1654,9187577554024525258919),(1657,56826413423925238221193367),(1659,1121502421430042769),(1661,842269348727054478),(1662,58337570675922776699854991),(1663,851283146326794409),(1666,119860257620124),(1670,1062978720112394410),(1672,9187577558973266985127),(1674,1769505),(1677,13577348635934797389872),(1679,14497095825),(1681,6899911046515867697290),(1683,12765628834750780792858),(1686,7932924208295196278922),(1688,131957033476281),(1690,1121523315976298665),(1693,1121522765751066831),(1696,579425459774628592790361669766),(1699,9150422813659485626426),(1700,12886179873),(1701,927827295346475041),(1704,128648968003659),(1709,8597218685024632193230),(1715,74962256293718159898493070),(1716,8597218683924583137414),(1717,8634058125027780444298),(1718,136902151209113),(1723,837769596718465051),(1726,14698152093),(1728,8486322008206566809616),(1730,14496825437),(1732,129207314800782),(1736,12765664862997775466522),(1739,9150638968851158327395),(1741,74962293200719305290121384),(1742,13208337187767973437478),(1743,96768767614991),(1750,126457662332999),(1751,124528251295934270784405529),(1752,69521204589668203077222534),(1753,8892384588107202551974),(1756,842269349062525062),(1759,1288072928499548177),(1760,9150666051479267508390),(1762,136354877808745),(1763,16322417233370934451429382),(1765,8855473083357954695207),(1769,1121523862846480534),(1770,837748700830187535),(1771,10552519480646496944142),(1773,869298094256513184),(1775,981870491076845706),(1776,7600851288121161212048),(1782,13892845710),(1783,14698610891),(1788,968375087236792473),(1794,842273747646120104),(1802,508942496047685664),(1804,1085463728873414798),(1810,103367622207080622914215958),(1815,6936818046012461760659),(1818,1040432681274720431),(1819,13892935819),(1826,1040437628540108969),(1830,11437499272096421175318),(1831,136901614297260),(1833,1121522765482541256),(1835,119857236893723),(1838,8523413676186657964167),(1839,86446239810705904330080278),(1843,8633913996085943459883),(1844,118761685925911),(1846,3408064),(1848,121509927714958),(1850,963872585039691799),(1851,8486186851289478258711),(1858,1396163716999208998),(1859,6125438744705404038538038238920710),(1860,869298093987987513),(1861,1053947876390813729),(1868,869298093920878737),(1869,1504245711217672239),(1870,869297544030847121),(1874,104580127014836859749089308),(1876,127007485730951),(1877,869295894964731965),(1880,213858971246598),(1882,136905573728409),(1885,1396207697397170198),(1889,14698422429),(1890,792729753094307879),(1891,106115557032093),(1897,1085473625216540847),(1900,136905372541104),(1902,891425031574052344718489354278),(1904,16174678176),(1905,70729023460508926341406892),(1907,136904030511321),(1908,16711901344),(1910,16711778464),(1913,16711418013),(1914,222654258888719),(1916,91277847448039477437923375),(1919,132506990272657),(1920,11585037196439035723823),(1925,7383693398171521643463519716663340),(1930,1010267275345448851108805279782),(1932,14698127505),(1934,16711393425),(1935,72844680538322124993282214),(1938,14765203601),(1940,9150404801458388541468),(1941,103916399558813),(1942,96768164479022),(1943,3288653839),(1946,1121528813870096557),(1947,932341341542989959),(1953,842269349196734606),(1954,842273747645841542),(1955,824254950418817166),(1959,1080983767806246939),(1961,136904768684089),(1966,1121528813870317752),(1980,111829881506892948957519927),(1984,98967926169768),(1985,108203104088588605979025455),(1992,1080963428250927248),(1993,8486466127797655748697),(1994,927843781712404495),(1997,9664602191),(1999,16107815056),(2000,837755302261776400),(2004,1117012566838542363),(2007,708163969013839111175342243872),(2008,85772108693537),(2017,74962256293718160435380270),(2020,1288149352677900302),(2021,14630215707),(2022,14631256091),(2036,128655343083563),(2038,8043708259918338547727),(2041,72846414689906435691167920),(2043,119310837670039),(2052,1040432681274703918),(2054,6936745975222539288715),(2055,132504104665261),(2058,1040455771018895529),(2068,1117010368755138712),(2070,9150548933144977547322),(2075,1288149350665551919),(2076,1932164097379532847)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526713 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20941148b970295 0x187c1c8888b10da 0x51c55885eb152a 0xa3c45f8b5300c6) (w 0x3e54173406380b6 0x167c659414790d2 0x12e44a781b30c42 0x18843388cb28297)) (q (w 0x5de25c894f0366 0x2f6c0d888390fcd 0x18c33a8845028e 0x12543a9894f0e5a) (w 0x16c14784830972 0x18e00189df1282 0x20f20c5c10b07fd 0x6dc0de81ef9afa))) (q (q (w 0x18c001822990f6 0xef4139818480c7 0x83404f837302aa 0x26c5368ab300ba) (w 0x28642da85af051e 0x18c001805b16a6 0x19242b3819a82ab 0x2a1c26341858a8a)) (q (w 0x17421884890ae6 0x120c0c288be8337 0x16bc2da81550336 0x2acc5a9809b1432) (w 0xc031805b051e 0x19440540639282 0x196c78c84950e5a 0x211400188b91c2a)))) (q (q (q (w 0x18c02d828f0cea 0x277c001879510f6 0xfc3df40638006 0x203c79489c90e82) (w 0x12e4386894f06c6 0x55632d80630006 0xffc272805710bd 0x63c0c4876d0826)) (q (w 0x55442d8b97091e 0x15e03180030aea 0x277a0aac57b10b5 0x15e43d800300ae) (w 0x63c1ac87e307dd 0x59c2d44185891e 0x225c260883d086a 0x6142b3855f0912))) (q (q (w 0x21b418385450cb6 0x2d4c50c85af10b6 0x18c02b800300b6 0x22fc6d78824830b) (w 0x123c0c783590e72 0x21b41838185172e 0x28642d7854510b6 0x18c02d800316a6)) (q (w 0x18e031885a830b 0x29a40c4c37f117d 0x225c031812510da 0x15c14781850aa2) (w 0x21ec00189df00b6 0x1dfa001c0030452 0xf9c3fe40578f0a 0x3cbc3dc836e80b7))))) (q (q (q (q (w 0x161c21a898f03d6 0x18e042849d13e6 0x24cc08f84a11875 0x14320c2c0130d1e) (w 0x1b6c3e187d11e16 0x12743e683e307ca 0x89410d83b28337 0x16f438686a10336)) (q (w 0x4c02586d68337 0xf0427281b10de6 0x1f44286830b0786 0xf8c1f286db03c2) (w 0x12743e684b9129e 0x20cc5cb881a8097 0x1b5c04381b08437 0x22ec089810d0e46))) (q (q (w 0x4360f086d305a6 0x44e40585451919 0x9462f982cd0c3e 0x43405088e51015) (w 0xe4435082b704a2 0xf8c1f28b97104a 0x1d4c43686490cb6 0x43625c894f0906)) (q (w 0x16c14a80490b29 0x20945cb883d00f2 0x16b41c48391071e 0x12e44a7810d0e1a) (w 0x63c726407990da 0x185403c88ac84a3 0x14ba03cc8bf0006 0x20f40b384c50616)))) (q (q (q (w 0xe441c78825172e 0x1b94086870d0712 0x1e443688ad092a 0x129a03cc8bf0006) (w 0xe3c2048d1b04f2 0x197c4e4410d8712 0x98e25c894f00b6 0x124009830b00a1)) (q (w 0x2724262829504da 0x12e44a7805b14ba 0x44a028c4950dca 0x196c08683d10512) (w 0x22e445684830f8e 0x313c41e410d8c2a 0xb4402888251016 0x43438685ad0722))) (q (q (w 0x21b400188bf0c2a 0x136a028c0791172 0x11940fd80f500ca 0x1df438c8eb10c6e) (w 0x1b6c37486d31a36 0x1f1c1bf838f0812 0x22e424a872d0906 0xf941f1801d1166)) (q (w 0x119c3b3406590da 0xf4434d8b9d0a22 0x1f541f180650d42 0x2aa403b886d0906) (w 0x27cc45688b30b7a 0x371a032c8b9093a 0x38541c4838f0596 0x19438685ad0af6)))))) (q (q (q (q (q (w 0x1dc554801d111a 0x22e402888b30b7a 0x1d4c4f989dd115a 0xc241849d1cda) (w 0x14643d8079117e 0x19602889df1f99 0xd8203cc0870591 0x7ec4c7408786e6)) (q (w 0x43634d843d071e 0x142c27886d90f05 0x2a419481870e4e 0x222c04983031166) (w 0x1e5c451831f0026 0x18c29484e50972 0x139408588a3063e 0x22fc0b588b9115a))) (q (q (w 0xc028806510da 0xf8c3428d2680c7 0x1c6425685c1021a 0x1b3c0f587a90fa2) (w 0x24c4c78aa90db2 0x228c084888b1b5a 0x322054c34f115a 0x75c054801900ea)) (q (w 0x148c08f80791016 0x5ac45c8063112e 0xc7c009808500a2 0x1f543a9886d1146) (w 0x12e43cb894f0906 0x1254372849d13e6 0x22fc00184e50216 0xf4219401980ca)))) (q (q (q (w 0x72406480cb00f6 0x1e4412880b09ea 0x45415b8897107a 0x10c46a803f023a) (w 0x253c085801910b6 0x139404280130ea6 0x228c18f84830972 0x21b40328051117e)) (q (w 0x211200cc05113be 0x21c386403d8b0a 0x18e4a781b080a3 0x25b2032cb971051) (w 0x13c2434075993e 0x204a027c4bd093e 0x13c408b80799e4a 0x142c2c586d90f06))) (q (q (w 0x2bcc693809301ae 0x21d440a886f0726 0x21c4336831f0026 0x1ee25c879710ba) (w 0x15e200cc01910f5 0x10f40f887890246 0x1e5c3c5894f0a02 0x1e2445040878972)) (q (w 0x313c65340a99156 0x13b40e081068193 0x32c0ba88ec8197 0x1c5c34740cb8032) (w 0x32c476855b112e 0x152c48d40cb8032 0x69c04b80930dde 0x156c44b857f0eaa))))) (q (q (q (q (w 0x436693847f094a 0x14ac26480850369 0x3240a24113886a 0x32600c8d490006) (w 0x61e2bf8aef0ea9 0x69e6a481c3076d 0x15dc29941b58032 0x41a0e4c43d0eaa)) (q (w 0x646a481c102ea 0x1204091846a820f 0x12e43cb810d0dde 0x225c275849d13e6) (w 0x2e3c05d410d8ab6 0x1a242be847b021a 0x2ba42db858b0a8a 0x1e5c6a481b7100a))) (q (q (w 0x6d4083855b0972 0xc00c80cb0192 0x646a481c101f2 0xc11480188007) (w 0x6650d81f88007 0x2e2001c00310f5 0xb3c15d40b98c0e 0x32e04b81b28193)) (q (w 0x2da064c37b0191 0xe6446c40b7812e 0x25947a381e881f3 0x15542b084ee820f) (w 0x6d62b087c0821b 0x64a0fcc3a10c51 0x157c41282510dce 0x1e720c9c49d0dbe)))) (q (q (q (w 0x7ee2d989b50636 0x1e72114c31b0b6d 0x21b2139c2290c12 0x12e44a782730326) (w 0x39341b98a3a8327 0x9e624e86df0cf2 0x218c3fb85b91919 0x4e442281ff04f2)) (q (w 0x4943b08e5f0f3a 0x12e44a78193112e 0x19e20c9c02310b6 0x166c3fb42798b3e) (w 0x21140e982791296 0x63c0748aaf0f3a 0x7ec2af882504e2 0xc0c01184b9129e))) (q (q (w 0x1fda074c193073a 0x21144a5859b0cf2 0x4e472f81d303fe 0x12e4272894f09da) (w 0xc0c0748897024a 0x3a6011885b0326 0x305c2d984511431 0x64e085831b031e)) (q (w 0x5b40fdc21d0e35 0x1394726835d0126 0x172c0c9814b07fe 0x2dc24e86df060e) (w 0x2ae2049c4b9129e 0x2abc1b988451476 0x20940c78251105e 0x253c07480930abe))))))) (q (q (q (q (q (q (w 0xb2624e86df0972 0x139465e85991369 0x1b0c12842cd8326 0x1b7c16482cd0abe) (w 0x78a128c0e9093a 0x2343fb81db0e82 0x217c0a583ff108a 0x94407481930593)) (q (w 0x157c0c782c885ff 0x946074825105fe 0x17c465987410d85 0x874367871903fa) (w 0x11c0b68539002a 0x12741ff84e50dbe 0x7f609283070826 0x1d044088d470235))) (q (q (w 0x4941ff808d0fee 0x225c0fe885f10d6 0x216c07485cb04a2 0x3a607489df0046) (w 0x9ca0fecec30c41 0x31cc3ce421d8aba 0x87444b812504a3 0x110c07484b9129e)) (q (w 0xb22139c9df043b 0x15740c982cd0126 0x24e139821d01d2 0x1884659856b1099) (w 0x1f5c29c417782ee 0x49424e86df060e 0x166a0c9c28f112e 0x7fc3fb81db00da)))) (q (q (q (w 0x211435c819310be 0x4945d0808502ee 0x12e44a78093112e 0x216c139821d01d2) (w 0x7ec1ae40938046 0x3a61838e4d02da 0x12e44a782670359 0x49444b8967010a)) (q (w 0x28dc14741778126 0x174570800d193a 0x225c229896702ee 0x5de049810b024a) (w 0x225c5cb88ff159d 0x1e2c04284ed12ce 0x24c25c83ff09ca 0x114c014419382ee))) (q (q (w 0x37b20fdc0930053 0x21ac0cb881103b2 0xbe461f830703d6 0xffc36f80851b12) (w 0x24c44b805d093a 0x64e0bb819303f6 0x347c2db81d9029d 0xffc04288430a8a)) (q (w 0x21140bb81fb0126 0x139c03f414f8326 0x1cbc4b38563010a 0x64e0928115112e) (w 0x253c049802304a2 0x21b20fdc14f0972 0x442282f9060e 0x1746398a191486))))) (q (q (q (q (w 0x7ec6c4828f16c6 0x53c0bb83ff010a 0x277c0a7c4430126 0x7ac5d5861e82ef) (w 0x153c0cb83850f22 0x1b7c2768b971032 0x19b4450849d09ca 0x225c09281770126)) (q (w 0x5418841fb8886 0x105c34e81970662 0x19745cb88111a8e 0xffc27286df008e) (w 0x7ec4358863093a 0x110c0a78897024a 0x157c412401582ee 0xa4397814f822a))) (q (q (w 0x5604980150886 0x4942728c7309d9 0x5dc00a8443112e 0xffc4a781928053) (w 0x114c26480850972 0xa4011844302ee 0x222200ac093002a 0x3fcc26040298232)) (q (w 0x4660e98bee8127 0x53c1144177972e 0x64e0e98198829f 0x17a42db85450f21) (w 0xa3c0db853903d6 0x156c44b849d0dbe 0x21b4011801510b6 0x3b1c27641998d72)))) (q (q (q (w 0x10a42128837046a 0x14e40f581b70bc6 0x127436f8e4d06e6 0x216c2ad8897024a) (w 0x228a0fdc023002a 0x10d410ec5a109d2 0x8bc03582c08453 0x7ec2dd8f79113a)) (q (w 0x12743e681250452 0x5442d855b112e 0x2b0c11c406b8046 0x1ac114c86303f7) (w 0x8c42d8125036e 0x66400a855b112e 0x59c0f7406b908a 0x216c09281b7106e))) (q (q (w 0x21b42ad88970046 0x2e5c58e4199802a 0xdcc27681751476 0x4940db8e4d106e) (w 0x66424e86df00d6 0x5442d855b112e 0x4940db82290046 0x156c44b802310b6)) (q (w 0xc92035c199002a 0x6ec41e41998146 0x7be58e87ff172e 0x6fc0dd80651021) (w 0x31cc01b42518fee 0x91c14e40378ffe 0x1082123c4950e5a 0x9ce15b82930f62)))))) (q (q (q (q (q (w 0x91c2df83350cc9 0x307c3d482731212 0xdcc29c81f303da 0x1b7c3e6872d0dca) (w 0x125420981a502da 0x172c183879f093a 0x8c42d8125036e 0x1ac00a855b112e)) (q (w 0x151408d881080d7 0x156c44b8d1f0e82 0x21b208dc02310b6 0x3b9c521406b80d6) (w 0x2b0c37c41ed9a3e 0x5c429c80e9003a 0x6dc24e88370dbe 0x216c2ad8897024a))) (q (q (w 0x1ac00a85cb0046 0x20441d58828803b 0x3a60db81bf0376 0x46e08d81ed10d5) (w 0x32342c584ed0d1d 0x191443185450b66 0x1fdc51d83730236 0x1ac422801d01d2)) (q (w 0x8c42d8125036e 0x7600a855b112e 0x90436b87a90c9d 0xe341e4816d183e) (w 0x1f3418386111e02 0x7cc24a86e5093a 0x8bc0d283c480d7 0x1cb40db827300d6)))) (q (q (q (w 0x104c1b984950dca 0x1b7c29c8307024a 0x216c2ad8897093a 0xb940e7406b8046) (w 0x14e40f5806b108a 0x104c36f86e506e6 0x4940db849d092a 0x216c183855b112e)) (q (w 0x5d4323411b8046 0x16d42a2858b1146 0x225c09281b70b6e 0x5b6011885b0ab6) (w 0x7400a85cb0235 0x1fdc78c8828803b 0x208440881bf0372 0x4940db81fa8237))) (q (q (w 0x46c431802310b6 0x542ad8897003a 0x6dc5098250803b 0x73e00e89de8237) (w 0x4947e68a7f1115 0x156c44b84b9129e 0x7ee1b98eaa83e7 0x7ac11f835b079a)) (q (w 0x1bdc04282b30562 0x127436f8125036e 0x156c44b84950dca 0x210a117c02310b6) (w 0x3f3437b80851586 0x225c42d8125036e 0x7400a89df0ab6 0x73c0f942418046))))) (q (q (q (q (w 0x5442d88450482 0x21473841cf8046 0x2e5c27686f71232 0x156c44b885b024a) (w 0x6dc00e89df0046 0x44c65d4241802a 0x5d468a85450832 0x253c3c58241163a)) (q (w 0x156c44b885b0972 0x66400e89df0046 0x90600a81b7039e 0x91e0db894b1671) (w 0x151420c80171371 0x7ac1ad85b70706 0x8fc1268245056a 0x2af41f083cd0b06))) (q (q (w 0x166c1328a910cc2 0x1bdc042806d03d2 0x6dc11e83ab09da 0x1b7c00e89df024a) (w 0x225c24a86e5093a 0x8c00a885b0ab6 0xad41a1900c802f 0x2140f581e9187e)) (q (w 0x5d41b986f71d0a 0xb8c1238b1d084a 0x6dc0c9894b05ba 0x1b7c00e89df024a) (w 0x216c2ad8897093a 0x166a0c9c023002a 0x3ec437b8e990f42 0x90400b819309da)))) (q (q (q (w 0x4940db81cf13be 0x156c44b802310b6 0x74181801d002a 0x7d429c401590da) (w 0x156c44b885b00d6 0x19dc45640178046 0xd6a035c249003b 0x3be40fa82b71d12)) (q (w 0x69437583e1115a 0x1cb424e86df00d6 0x8c42d81b7092a 0x132c61e8c3880d7) (w 0x96012891e8327 0x179a0e7c125106d 0x6a403f837303aa 0xb1c1ae8c910ffe))) (q (q (w 0x5d446980bf1362 0x127436f88450046 0x19da0eac307002a 0xd6a080c1f50202) (w 0x8fc0f585f703f6 0x127436f82b10566 0x9065e486f283f7 0x5401182e50e1d)) (q (w 0x28e05189e6848b 0x354197830f0361 0x1c4437584e5129e 0x367c1ae42478972) (w 0x93624e86df07fe 0x48408e876b0889 0x2540a44273824a 0x127436f83ff06ba)))))))) (q (q (q (q (q (q (q (w 0x9b436b87208293 0x6a433b85d9009a 0x92026c11d0242 0x960878563075e) (w 0x43e422804d01e9 0x4940c7831b0425 0xac60118847053b 0x21ac81686c51021)) (q (w 0x1e746398267172e 0xac41ff80851b12 0x12e44a7884710ca 0x3032159c0150046) (w 0x6840f48a91074a 0xc6c0858015047a 0x63c09288970abe 0x18540878023108e))) (q (q (w 0x8c423801510ca 0x80c1a081e8821f 0x28ec1718e990342 0x21143fb875103b6) (w 0xffc2f881ff010a 0x253c159885f021e 0x68643480150972 0x8c11ec29d10b5)) (q (w 0x68433688a28567 0x13920d0c2b30d72 0x118436242b3853a 0x2fc4698fa91032) (w 0x1fc2160c4e50cda 0x10940e9882d03fe 0xad411f83c907c2 0xd74171837303d6)))) (q (q (q (w 0x253c183824d1c9a 0x1b9424e86df0972 0x2142728167092a 0xa4238424d87fe) (w 0x221444088890d86 0x8c1728474858f 0x74c7388ae88593 0x253c2768085189a)) (q (w 0x211425c84e507fe 0x68435c82b10592 0x63c22142cd802a 0x257442242dd94d6) (w 0x3f2c16e84e485ff 0x16aa166c6b9059a 0xb2432a8d0d05d6 0x54166863f0916))) (q (q (w 0x78c44b41a18342 0x1e240e98b970fee 0x1e2c422879d03fe 0x12e408785f1129e) (w 0x54432885f10c6 0x1d7a087c1a10d72 0x68435c814f04f2 0x3fb442241e3821e)) (q (w 0x49412684e507fe 0x68435c81e3112e 0xc0c011885b021e 0x225c0db8228821f) (w 0x6640f741a18ab6 0x6840db817503aa 0x216c2ad8897024a 0x68441b810f0046))))) (q (q (q (q (w 0x225c09281b70d72 0x8c087885b0ab6 0x151468f87f68343 0x21a442f86ef09aa) (w 0x216c44b812510ca 0x75600a80230ab6 0x2194431878910bd 0x5d4515813883c7)) (q (w 0xdcc42281cf1476 0x1ae40f18e4d002e 0x12e424a878b0e86 0x49400a81b70342) (w 0x43c42d855b112e 0x5b408d41a18046 0xc0c0d0810f0d72 0x3a607487f6821f))) (q (q (w 0x1a2455f84df1489 0x7c4231858b02a2 0xb1c81485b502ea 0x225c09281b7163a) (w 0x1e5c3c5894f0ab6 0x46e24187d50972 0xb1c2a286ef003d 0x253c0928c4f191a)) (q (w 0x3bcc24187d50972 0x132c31c89c0803f 0x1bc45a843503c2 0x22436b83110ab2) (w 0xdcc1968a3b0fee 0x21461f81eb06b6 0x13941ff80d902ca 0x1d0c02e829d05f2)))) (q (q (q (w 0x277424e89f3092a 0x211c00a8865096a 0x1be08788670046 0x1d44044c06d0ee9) (w 0x1fdc04281db05c6 0x217c14e81ff07fe 0x21a4761882900de 0x5425c894f108e)) (q (w 0x277a037c023021e 0x43c14e82f9060e 0x1bc011885b00ba 0xa7412689de81b3) (w 0x2220a8c0d900de 0x1efc17187510a92 0x212c41389c9010a 0x1bc76180d902a2))) (q (q (w 0x43c00a84b9129e 0xb8c3c3406f8046 0x16643a7874103da 0x1bc0db85b50b2e) (w 0x4042832480df 0x3b0c011823d07fe 0x399c42087f48113 0x76c000829d10aa)) (q (w 0x12543968ec30112 0x1bc4228023021e 0x202c0df881c8113 0x54087825100d6) (w 0x216c2ad8897024a 0xab440840d98046 0x21445f899f0202 0x3642648f190226)))))) (q (q (q (q (q (w 0x282c20c8cbb086a 0x292409285450ace 0x156c44b885b0b6e 0x1e2c4a78089036e) (w 0x8c24a87430972 0x2260378845002a 0x1bc422829d03f9 0x366011885b0112)) (q (w 0x3640ea801713bd 0x1d0c03788450112 0xa1450c4017892a 0x76c2db8a430b2e) (w 0x1741ff8001010a 0x3dc81440019d86 0x133c2db8ee90b6a 0x43c122406f9042))) (q (q (w 0x209c41f89c88113 0x3b0c00082b1053a 0x253c422806f03b6 0x43c00b80890972) (w 0x1bc0ed8fb10046 0x5c410810f1d86 0x22617287868003 0x32cc0c78d770361)) (q (w 0x20c404488450c42 0x253c00b88211dd2 0x3b0c01180010972 0x32f40ff8fa08113) (w 0x36625c894f09ca 0xc6c42385491095 0x253c04481db01b2 0x3b0c01180010972)))) (q (q (q (w 0x3ec477488308003 0x20847618001036e 0x1b144354001802e 0x5e43288691022) (w 0x31cc5cb82670231 0x3de08780010113 0x13b401182b310b5 0x46607b80010227)) (q (w 0x3a942b381b91031 0x130c23d84a90afa 0x15142c58419086a 0x2140db85b71486) (w 0x49400084ed0dee 0x12e43cb889710b6 0x64a0a8c0230ab6 0x15f4036847b016a))) (q (q (w 0x2464035858b108a 0x7bc7d8866104a2 0x12e4042879702a2 0x225c42d81250dee) (w 0x13b408c81b70ab6 0x54000802301ee 0xb0400b406b821e 0x323444b82690a8a)) (q (w 0x42cf8c4f1de6 0x54011885b03a6 0x63c092821280db 0x74c011885b016b) (w 0x19e4464813881ef 0x403680f7035e 0x1b625c894f00d6 0x5c17188d3045d))))) (q (q (q (q (w 0xb1c2a288450dde 0x313c7798c8d003e 0x1f540e9806b0002 0x225c09280150906) (w 0x8c42d806d0ab6 0x32cc08088d2802f 0x12543a18845027e 0xeac639811a803f)) (q (w 0x49400b8ce1003e 0x74c036855b112e 0x54000802310b6 0x2d4272401780d6) (w 0x400b801f89da 0x1e5c5968d2680db 0x214c427884b0972 0x1ac087802300da))) (q (q (w 0x2d6000801709da 0x8c05a806d0f55 0xc6c272406d80d6 0x8c03681db0f56) (w 0x400b84ed00d6 0xd6c13e8ec480db 0x3a6417183731366 0x7cc42240b59476)) (q (w 0x12543a181b7016a 0x225c09286f7010a 0x8c42d855b09da 0x1b4000801700d6) (w 0x3de555888a816b 0x216c09286f7016a 0x13b4036855b112e 0x4011806b002e)))) (q (q (q (w 0x1f241a083b8802f 0xbd45748429084e 0x74c7798b970046 0xffc33c8dd480d7) (w 0x72409c406d84e2 0x156c44b81a511a6 0xb940fd80e8816b 0x214074ccb3108a)) (q (w 0x1b458e80b50dee 0x1ac04484b90f16 0x216c0e98b97031e 0x4011810f002a) (w 0x284c00b406b802e 0x39c425f8b8e80db 0x133c2db85b50e6e 0x4035801e8113))) (q (q (w 0x213c3df831e803f 0x8c036801f108e 0x43c00080170112 0x284c074401f802a) (w 0x216c09286f7010a 0x22400f855b112e 0x5c011810f002a 0x56000806b09da)) (q (w 0x6dc000806b0225 0x194c53d4001802a 0x211200aca550bf6 0xadc770401785c6) (w 0x1ae0378088803f 0x296a036c1411dd9 0x34ec34985af0c0a 0x2265cb883c80df))))))) (q (q (q (q (q (q (w 0x211205ac25f1089 0x97442240e984b2 0x43e10588448203 0x2112053c0a71089) (w 0xb844224113841e 0x46e14882f68233 0x211209cc2b51089 0x834422413f84b6)) (q (w 0x54615488448283 0x21120b2c2a71089 0xa9442240a5814a 0x64e102884482db) (w 0x21120d0c2df1089 0xa8c42241a585b2 0x6fe16b8844835f 0x21120e4c2571089))) (q (q (w 0xa4410a41cf9326 0x7b63b4884483ab 0x21120f7c9d71089 0xa4458f41f393b2) (w 0x7f661c884483f7 0x2112102c29118f9 0x33ec422420b98b2 0x83e5898844841b)) (q (w 0x2112109ccd71089 0x33f4422421599d2 0x8be67f88448453 0x233a11ecb851089) (w 0x386442242458522 0x9464c28844849b 0x211212bc91d1089 0x3b4c422417f82fe)))) (q (q (q (w 0x96e79b884484b3 0x3e4212ecf431089 0x1364422425f8522 0x9e6148861284e3) (w 0x211213ec2910cd5 0x28bc4224285969e 0xa9631888448547 0x2112153c90f1089)) (q (w 0x34d442242a99b66 0xac622c8844855b 0x211215acd2d1089 0x251c422426184c2) (w 0x30e14880c28583 0x2112163c2910d4d 0x253442242c99a46 0xb5e72e8844859b))) (q (q (w 0x2d3216cc9171089 0x2c1c42242dd8522 0xb865b6884485bf 0x2112171cee31089) (w 0x3c7c42242e59c6a 0xbde148898a85d7 0x211217cc9911089 0xfa442243058856)) (q (w 0x80e1018844860f 0x2112068c0d11089 0x23ec422430b8bba 0xc4650e8844861f) (w 0x211218bc3171089 0x36e4422421f843e 0xcbe6b38844864b 0x211216dc2db1089))))) (q (q (q (q (w 0x64442243318bfe 0xcd626e88448323 0x21121a9c41b1089 0x18644224345868a) (w 0xa46148861a86c7 0x211211dc23b1089 0x9c42243839c8a 0x960128844804f)) (q (w 0x2112051c0a31089 0x41c42240338066 0x7e60fc8844820f 0x21121c2cde11089) (w 0x27c422438d91ae 0xe6e36e8844813f 0x21120ccc1991089 0x138c422439d9dfe))) (q (q (w 0xede65a88448757 0x3cb21e0c55b112d 0x400143c3856e 0x19b40428914878b) (w 0x443d43c787fe 0x4f42d28aa08793 0x45419a43cb8aba 0x9c432a43cd86fa)) (q (w 0x195a138c63f0916 0x4ac05143d182da 0x77444c845e8147 0xdf431d859087cb) (w 0xdf62418753104a 0xd4a1f4c1b51ca5 0x1e9c45343f38c1a 0x102e16885ac8813)))) (q (q (q (w 0x4001c3f30005 0x6dc7798e8a882f 0x6dc7798d488837 0x10ae29085b28843) (w 0xf24436803f0111 0xfe43683c906fa 0x46a4860d0789 0x10ca01fc03f06fb)) (q (w 0x1d4c4624443889a 0x112e4548b60888f 0x1136115877105b1 0x131c21a8b771765) (w 0x4ac770444f8992 0x17ec5c58a5288a3 0x17d42ae834488b3 0x38dc14d4345851e))) (q (q (w 0x1b04350446184a2 0x41c0f4837301d2 0x340998dd30df6 0x2142e640e98422) (w 0x4f430780e8820f 0x12a074c2a30d72 0xcc41714463916a 0x3e041cc809e85c7)) (q (w 0x7e41288f2d016a 0x19bc53140b58282 0xb44200810b1cea 0x1182198c8690fee) (w 0xcb413144618282 0x160c386826d059e 0x59c1f3805b0b5a 0x119e01f885a84c7)))))) (q (q (q (q (q (w 0xadc6b48f530d41 0x131c24582a51416 0x9c000885d01d2 0x1472074c46703f2) (w 0x11ae2ae813d1276 0xdcc3508397078d 0xadc6b4889f0d62 0x131c24582a51416)) (q (w 0x34074846b112e 0xa8c35c80270002 0x39d2074c467078a 0xffc378846b00ca) (w 0x2140838863001a 0x1ae401382a301d2 0x105c1818467078a 0x4cc27e8a4a80cb))) (q (q (w 0x131c5f88dee81d3 0x32151c065079e 0xe8c57a42a5814a 0x22b4459828d07fe) (w 0x292424e8a0b13e6 0xf3c15280e9112e 0xf41e282a3010a 0x1d92074c06508ce)) (q (w 0x342d784331c6e 0x157427f866300c2 0x119c0748065007a 0x1a841e44061878a) (w 0xadc6b48b3f06e6 0x131c4d482e3091a 0x277c383803d00c2 0x3a41e280650b8a)))) (q (q (q (w 0x13fc006406188ce 0x39d2146c0a5007a 0x1c241ff81ad172e 0x2141468107092a) (w 0x3a403289df00c2 0x16b443d406188ce 0x4001806080cb 0x6cc48380528007)) (q (w 0x202c168814280a7 0x18600086ed0576 0x1843a986ff00a5 0x27c1b983a30662) (w 0x2d404283eb014a 0x25041e286b90606 0x5045568897004e 0x16da013c00308ce))) (q (q (w 0xe8c3548c2703ba 0x95c1f580a5013e 0xf4000828f08c2 0xf140108467004e) (w 0x2f740f440218006 0x29cc0e482650ade 0x5041c682510536 0xeac1b982e480c3)) (q (w 0x202c00682d10642 0x2944a088b91146 0x277c436806107d6 0xc1e283810042) (w 0x105c2338027007a 0x155c5c984328007 0x24ec2194021836a 0x10ca013c1b50aae))))) (q (q (q (q (w 0x32bc35686b10a3e 0x8426386251ad2 0x9c410882610732 0x309c21d8432807b) (w 0x282c77687c10b5e 0x9c40fc803d07d6 0x119c0018001078a 0x18673a83fe807b)) (q (w 0xf3a04fc9c91019 0xc01e83c500de 0x7a445482e2807b 0x39a05ac003054e) (w 0x8ac0f440e7864e 0x17c19080e70896 0x2d4006830313be 0x84418189df00be))) (q (q (w 0x119c001803d078a 0xa3c4548b16807b 0xd8c0fc8ca103d2 0xf40a08003078a) (w 0xa1c727405f88ce 0xf402f8317078a 0x1ad2001c00308ce 0xf8c460403d8002)) (q (w 0x125470a89f70e5a 0x9f429f405f858a 0x61447588970aae 0x228c04284e50216) (w 0x257c4a78fc91f9a 0x12dc0008e6d0972 0x18541e284670422 0x196a05ac0030d72)))) (q (q (q (w 0x3a63fb80e79e3a 0xb1422b871d0b5a 0x119c000885d10d2 0x20aa083c003078a) (w 0x41a0a1c7f91e3a 0x385205ac303016a 0xc00080a101d2 0x21c2074c869078a)) (q (w 0x2d435c80010646 0x3854073836c836b 0x119c001800110d2 0x257c0c241c9878a) (w 0x228c17384e51cda 0x6d40e488b91f9a 0x185400184b70002 0x1ae41e28381112e))) (q (q (w 0x42108303016a 0x1f3c28640b5878a 0x2540488ef5179e 0x3f3412388b2836b) (w 0x13240348442848f 0x16f444a804a80d3 0x92624a872d0492 0x38544fb88b3115a)) (q (w 0x2d41e286950792 0x41e45c81070006 0x3c7432d87fd1055 0x217401e88410ff2) (w 0xc24a872d0002 0x3fa402f403d878a 0x41c2e5803d0392 0xc05a803f1172))))))))) (q (q (q (q (q (q (q (q (w 0x21da083c9df00bf 0xf605a8001007a 0xc01f824701d1 0xf408380b500be) (w 0x1cfc3a2403d86fa 0x3202fc2110266 0x29844758897004e 0x257c4058085030a)) (q (w 0x19b473680a1063e 0x443d8fcd1146 0x18542338211096e 0xf1401e80030d72) (w 0x66c12486ea804f 0x1a540018fcd115a 0x2ecc26340b5878a 0x34ec3e0869281d3))) (q (q (w 0x46e060811a820f 0x2ecc1479015098e 0x17ec143847914a6 0x17a0cdcee9020e) (w 0x7443ce405f8aba 0x3402f806d1cea 0x1c243fb899b14c2 0x84442e84570142)) (q (w 0xf14233803d0336 0x9e01380010006 0x443d80b51165 0x66c3248e6d13ba) (w 0x41e28467007a 0x9e4368003004e 0x4054263811b0b69 0x294c5d98a5b051e)))) (q (q (q (w 0x9c2fd828708f2 0xf1400184670002 0x1bc0b54003807a 0xf41e284670606) (w 0xabc5f040278006 0xa1c30581e914da 0xf142338003004e 0xf140008421007a)) (q (w 0x21fc01486588007 0x2a47c9815e804f 0xa65678027087a 0x292c4df84f30821) (w 0x98c41a403d8aba 0x167c52e883c80bf 0x200a036c4950e12 0x166406c406f83fe))) (q (q (w 0x42c436806d1542 0xc23381f9007a 0x13dc208403d878a 0x7e452589bf0ce6) (w 0xf14233839b0aba 0x1042036c03d0006 0x1e7456887491ab6 0x42c09980030aba)) (q (w 0x119c24a870900da 0x19c201ec03d078a 0x175c377882b0a8a 0x27fc3a08813022e) (w 0xc000885d10de 0xc3a08fae80db 0xdbc1b988e08153 0x12c38640b58002))))) (q (q (q (q (w 0x1bbc2a286b106e6 0x17ac2f780b50216 0x10f42b685cf03d6 0x3c7402f85bd0152) (w 0x1c2425d88db0d2a 0x12e23386b9092a 0xa242de84630b59 0x236c3fd888305a2)) (q (w 0xc7cd805f8976 0x1b4436804b0d2a 0xf424a8709112e 0x297a025c3c50d72) (w 0x154c036cf1d0e82 0x1254384804b1102 0x12e00183c5007a 0xe8c4fa85c306dd))) (q (q (w 0x225c0f1810b1cea 0x2a600184b90f16 0x22f451e858b00f1 0x14203cc001102a) (w 0x478e8e570cb6 0x225c233807900a3 0xf1401e84950e12 0x2aac0c240798096)) (q (w 0x1854451890702ea 0x12e43cb84950e12 0x200a05ac0030cf2 0x17c26a87ff0d3e) (w 0x1e5c34a8003016a 0x2a403c83930972 0xf444b84670002 0xf60258003078a)))) (q (q (q (w 0x219446980510c05 0x1c24025803d10e6 0xc0008467092a 0x277c01ec8b9078a) (w 0xf400184928097 0x403d405f8096 0x13340c340798006 0x219c78e847f09da)) (q (w 0x1e5c001885f10c6 0x12c028407b8972 0x225c03c807b08ce 0x12c1e2830300be) (w 0x22e40018f9f007a 0xa44437403d915a 0xc000803d1966 0x14600181468097))) (q (q (w 0x1fcc659804b0fd2 0xf1401e80011e3a 0x2724415404b8006 0xc000885d198a) (w 0x38543d1868680bf 0x12c041805f00a2 0xc00084b9129e 0x4073403d807a)) (q (w 0x12c435286a08097 0x40198385056e 0x119c4a081410006 0x2aac7e44033807a) (w 0x12c01989df1116 0x120c4a787530c5a 0x119c4a080030972 0xca025c03d078a)))))) (q (q (q (q (q (w 0x2fc65f89df1e3a 0xf14233803d0072 0x3c7414840338096 0x253c4378cc500be) (w 0xcc1e280011312 0x2f6c17340398006 0xe600180330072 0xe540418f1d0e61)) (q (w 0xe400184950002 0x27a019c033078a 0xdba01cc5a70132 0xca01ec12d021e) (w 0x196c1b0403386fa 0x212441583a302ce 0x2e5c01f800110ba 0xcb456682d28097))) (q (q (w 0x160c384826d0446 0x125402d870d0b5a 0x212c413816707ce 0x1924001803f108e) (w 0x62c1b740518066 0x219202dc1eb1e5e 0x17e001885f1b3a 0xd8465e8d9d133d)) (q (w 0x16b446d805b00be 0x196c44b80030976 0xe8c44f852d0bd6 0x12c5cb800100a2) (w 0x33143f0404b878a 0x6b2028c0030002 0xc7ca87f70e82 0x32f4084405b972e)))) (q (q (q (w 0x1f9202fcb970006 0x2644e48dd70e82 0x1c24161805b00be 0x14432d84950b5a) (w 0x12e000804b172e 0x3c741c985991541 0x1461e280010006 0x1fe40958ed91ca5)) (q (w 0x1444158167159a 0x1c24437885d0066 0xf140008003092a 0x175c0ff814280a3) (w 0x1c240288897022e 0x21bc42e83c5092a 0x4001804b1026 0x16e001888a80a3))) (q (q (w 0x394c14086050a49 0x157401980031542 0xcc00183e880bf 0x81a03dc3c500f3) (w 0x1574001807b13be 0x3754030407b878a 0x16f4269822080c3 0x2b7440e843d0f6e)) (q (w 0x7fc0b881171036 0x184405808d1b7e 0x125438480330c92 0x18644b84bb11b6) (w 0x195c21e858d0551 0x1ae4030812b00da 0x1c2402d84bb11b6 0x1a540198897092a))))) (q (q (q (q (w 0x225c001861c80c3 0x20e2a6867880db 0x93409580350ca9 0x14c042808d0106) (w 0xc02d806100da 0x125438484b90f16 0x148a01ac033112e 0x1254384803513be)) (q (w 0x225c028804b078a 0x17c0d6403580f6 0x26244a7805b0132 0x1461e280350002) (w 0x292c028807904fd 0xd41e2814b0216 0x439d40518006 0x3c7432540538006))) (q (q (w 0x26401c85a70fd2 0x1fea01cc989129e 0xe47d780a11e3a 0x26244a780530a0a) (w 0xe1e280030002 0xd40288039912e 0x87c0f440358096 0xd8c0a081f9051e)) (q (w 0xcc2fd846704ae 0xcc0868aa08097 0x12c01c83c5006a 0xd42fd8467113e) (w 0x216a01cc3c50066 0xfc11581e90c16 0xc1e28033050e 0x2e42ae856f112e)))) (q (q (q (w 0xcc01a83c50072 0x600083c50842 0x2b3c0af843d1f25 0x1e2c23e4003804e) (w 0x36b42b640278972 0x2019c8ad1166 0x1aec0004035877e 0xfe35e80008073)) (q (w 0x2025c15510f5 0xc6400040518626 0x16e1fa800080a7 0x202fc3fb0001) (w 0xf6c00040618202 0x1e60be800080db 0x203dc3d70001 0xf74000408382f6))) (q (q (w 0x27e1fc8000811b 0x2054c1790001 0xd412940b587be 0x2fe31e80008173) (w 0x206cc3d50001 0x4fc00040e784aa 0x4261fb80008203 0x2086c3d90001)) (q (w 0xf4c0004117863a 0x4b61fe80008237 0x209fc1cf0001 0x2f9c0004143841a) (w 0x52e6798000828f 0x20aacccb0001 0x30c4000415f96ea 0x5ae114800082cf))))))) (q (q (q (q (q (q (w 0x20b8c22f0001 0x38140004175847a 0x5ee0e5800082f3 0x20bec03516dd) (w 0x38bc000418598ba 0x4460888000830f 0xfc20bfc17f0001 0x974000419b806a)) (q (w 0x72674e8000835b 0x20e5c2790001 0x24bc00041cf89ae 0x78e164800083a3) (w 0x20fccf2b0001 0xd9c00041ff85ba 0x1ce0398000840f 0x2106c2eb0001))) (q (q (w 0x205c000421f85f2 0x8a632880008443 0x2117c30b0001 0x1904000402b8056) (w 0x91e1888000847b 0x2033c0670001 0xc94000424990c2 0x95616d800084a7)) (q (w 0x212ec5690001 0x3d1400041918322 0x60cf800084c3 0xc320cfc035049d) (w 0xd4026424f806a 0xd601a81b4809b 0x1fd20dac1f303d1 0x7ce42488550816)))) (q (q (q (w 0x35406b88c30cd1 0x6841014263823a 0x99621c802a8407 0x9c61d080cd040d) (w 0x22aa13cc5c3040d 0x271c187427d9b2e 0x1c144fc427f814e 0x116c796803118d6)) (q (w 0x244442842818012 0xdfc386428780ee 0x21fc315889c851b 0xffc09281f28523) (w 0xa6e393819e83e7 0x1f4c151c2c10cad 0x132449380e8854f 0xca42de829a8553))) (q (q (w 0x12ec3dd88ad1166 0xa6e24a87090a76 0x854140811902f1 0x2c22003c23d000e) (w 0x40447480b51ad2 0x6b40f489a902f2 0x856108827107d6 0x237a11ec3eb0359)) (q (w 0x4ac1f5839d00b2 0xe644c180208503 0x294138852703d2 0x7a41cc82068043) (w 0xabe13880e702a2 0x94a154c5bd0551 0x67a000c0e70002 0x67e23f85bd070e))))) (q (q (q (q (w 0x76411042c18a76 0xb263a688748443 0x253c0d986f100fd 0x2854263407f8972) (w 0x216a168cc930b5e 0x20f40b484e5029e 0x2e8442d426784ce 0x225c4d4808505a7)) (q (w 0x22b216dc4b9129e 0xb7625d88db00ee 0x640f583c3130d 0x236c264843505ba) (w 0x22cc42d88bf0976 0x1bc4044818e85bb 0x216c16e80850366 0x228c25c894f04ce))) (q (q (w 0x21437840899172 0x40404482da84cf 0x2b3a044c03f0072 0x2a4216dc89704d2) (w 0xb8e4ab82dd80b6 0xb8c45f80430031 0xadc21a845505b6 0x224053827f0992)) (q (w 0x12e425d878b11b6 0x1dc200cc03f0072 0xe400c807502da 0x2260c788268033) (w 0x228c4598bbd1159 0x12ec3dd823f1116 0x6601f80390032 0x14c1a680fd0515)))) (q (q (q (w 0x4bc07d837307c2 0x19ec15d85ad03d2 0x40407382b70232 0xafa07ec4830ea6) (w 0xa6a079c67d01e6 0x1fc044400f801e 0x1fe25c894f0366 0x884109842903a6)) (q (w 0x7f4042808985b2 0x8840b5800c8443 0x96a110c22f03fa 0x884053825b938e) (w 0x256410b8138814f 0xb74134422191be 0x25643a48c7503d2 0x42c044816b037e))) (q (q (w 0x253c11080850366 0x9a4001416b8972 0xc41718147112e 0x2409c88df005a) (w 0x22417182688007 0xc042845b0366 0x6445f80a702d6 0xfc25c878b129e)) (q (w 0x143c15b80428007 0x22e443d828703d6 0x12c1f080b505fa 0x120c3a988bf1166) (w 0x12ec46d84950e86 0xe00180390032 0x216c016c98710f5 0xc15382a3056e)))))) (q (q (q (q (q (w 0x225a001c019117e 0x6625c894f05a6 0x1462001c003017d 0x6046d8403181d6) (w 0x10e2af859f14fa 0x7f2025c08d0005 0x18c25c408984b6 0xc0b08089010a)) (q (w 0x1d2429f40a78096 0x21ec360802c828f 0x2140218abd029e 0x6c444b810b031e) (w 0x584366885b09ca 0x1e5c4a7804b0006 0xfc05380390972 0x85c5cb8180805b))) (q (q (w 0x237c3df8119031e 0x6c4042824d0272 0x12e44a7816109ca 0x12c01f80a7005a) (w 0x8b428740038006 0xc05f402d8466 0x253c3b0885a8007 0x202a021c8970972)) (q (w 0x16e458e404b8376 0x12c41e8b970b6e 0x6dc0cc83c1024a 0x12e001803f10b6) (w 0xd4443d82891015 0x22e40a28b2900ee 0x14cc21a84c907d6 0x13a43c588db0f9a)))) (q (q (q (w 0x12ec24e88bf024a 0xf0445988a30972 0x5b46f640a790b6 0xfc0db80a71dc2) (w 0x29e02580030072 0x29c04483eb1009 0xbca025c0030096 0x2fa053c55b036e)) (q (w 0x2b0c013404b8096 0x6dc092803f0233 0x12c001885b0782 0x6dc22888048007) (w 0xe00180be8097 0x237a0a2c2e31f61 0xedc0f44181802e 0x20f20fec0e70492))) (q (q (w 0xc6c272821782d2 0x74c451885b0443 0x62116c00303fa 0x9360448233810a) (w 0x240f4810902a9 0x9241db824d02d6 0x170c05a416b944e 0x237c09c841d083e)) (q (w 0x74c0ec807f010a 0xfc11682a702d6 0x3aec155416b8006 0x1d0c1ff80850f7e) (w 0x216c0c7822d892a 0x5ae0b580be849b 0x42c0c7831b0049 0x58442d84e50086))))) (q (q (q (q (w 0x1d5a012c00302d6 0x13a400c8125010a 0x12e43c588a310b6 0xc01f83cb112e) (w 0x1494237843682d7 0x15747298aa1085e 0x222c3c488ac831f 0x216c092825b9146)) (q (w 0x63c44b84b90f16 0x5ae01f800302d6 0x43407d82d1073d 0x63e0b681e904a6) (w 0x38405a834102b5 0x145c174873f03d2 0x224042818b0a7e 0x377c5254089831e))) (q (q (w 0x10422680890a62 0x289c21c83e5184e 0x942ae813d1542 0x28c1178255007e) (w 0x960b580030456 0x350454e803b0931 0x106201dc7c10b5e 0x151444b80191202)) (q (w 0x8bc01f803b10b6 0xe4012816b0006 0x2344593806e804b 0x1494095888b0bd6) (w 0x12e44a785af089a 0x9c2a284bb11b6 0xe400c80430352 0xfc0b583e9112e)))) (q (q (q (w 0x9605f80250006 0x286452c8a431f61 0x35f468a856b0ade 0x34540124041836e) (w 0x9c11b86f880df 0x15142b78a0b04d2 0x6dc001806f0082 0x2fc012855b0782)) (q (w 0x966a88d908007 0x4fc066826106d1 0x16b41b982b703d2 0x17c096887b0e1a) (w 0x9e132802307c2 0xef416880ff01dd 0x4cc32680cd02a2 0x2fc01182b5039e))) (q (q (w 0x9941298101172e 0x42c0af40418006 0x26a404281510366 0x40408682530082) (w 0xe425c894f007e 0x2092020c00304ca 0x4fc15b82bb0722 0x22fc05a826110f6)) (q (w 0x8c0138b970082 0xc24a875904ca 0x3bc1a181e8804f 0xad40e782d1019a) (w 0x13944d48d6b0216 0x228c3788169010a 0x39c080810d04a6 0x20f401f803904ca)))))))) (q (q (q (q (q (q (w 0x2092013c003004e 0x1c341b983911bf2 0x8c05a83e110f6 0xdac2c488de8083) (w 0x16b4037c373056e 0x2d41f0887b0e1a 0x22625c894f0046 0x22b41c7817d0b91)) (q (w 0x9ac23d83331166 0x6d426385ad0576 0x11409f80a5056e 0x224028826110f6) (w 0x12543ac8027117e 0xc05f82650046 0x11ac4d440278072 0x9940808253055e))) (q (q (w 0x2fa022c003017e 0x159421540898796 0x341cc8d050d6e 0x42c4fa81e303ba) (w 0x9944d480850366 0x7e405f84b9129e 0x22410a8045016a 0x9c1388039007e)) (q (w 0x4fa051c0030046 0x8c05a80a30f1a 0x22410a804504e2 0xc0138039007e) (w 0xc141af85c28113 0x9c0228089022e 0xfc00180bf0072 0xfcc0538680804f)))) (q (q (q (w 0xe4011803f004e 0x54403a40278006 0x9940808261056a 0x32941e840458006) (w 0x99408080451352 0xdc2022cb330006 0x1d42d78165082a 0x195c454817914b6)) (q (w 0x2ccc0228285011e 0x26a2022c003007e 0x94c15781e901f2 0x9c413280e70202) (w 0x9842d140898006 0x4f40108a27184e 0xa0413280230aba 0xc05f81070112))) (q (q (w 0x1aa410340218072 0x2e3c5858bb302ca 0x9944d4803b0ad6 0xee00180bf020e) (w 0xec0528c9f03d9 0xc01380450042 0x156c00740218072 0x22b2007c0391146)) (q (w 0x94c06788b3033e 0x1de43dd853b001e 0x222c25c84bb129e 0xfc01c80211146) (w 0x15fa007c0bf0ab6 0x96c27481a30652 0x12e43cb878b0782 0x2fa013c8a31116))))) (q (q (q (q (w 0x32c01dc0390536 0x1c341b981e30216 0x1eec16484b9129e 0xc05f80230976) (w 0x42c19a40458072 0x2261b4837106e6 0xec04b86f10335 0x8c1648275059e)) (q (w 0xc05f84bb0f76 0x67c447403b8072 0x78c08580291122 0x179401d82bb06e6) (w 0x1e2c3bc80cf008a 0x1eec16484950eb2 0x253c29d80230976 0xe400180bf0972))) (q (q (w 0x43c006403b8656 0x3340f4803b008b 0x228c08080e70112 0x1eec16484951116) (w 0x2fc01380230976 0x22e401f823f001e 0x3e01c80030042 0x5e413082031015)) (q (w 0x40444584d5001e 0xc45c802101ce 0xf40988672801f 0x9e1b98391104a) (w 0x143c08783650ce5 0x45c01386a1056e 0x21ec45f855b0082 0x20f2013c023017e)))) (q (q (q (w 0xadc0fc88df04ce 0xf8404485ad019a 0x3340b883688077 0x20f402f812d03d2) (w 0x125405a803b037a 0x225a01dc02310f6 0x6940bc403d8066 0x43c13040418342)) (q (w 0x106020821f0a1e 0xbf437e84d51016 0x1f3401382910076 0x2fc25d849d11b6) (w 0xe4010803f001e 0x223a007c0031172 0x228c1e088910582 0x1de43c587bb04b6))) (q (q (w 0x12ec085803f129e 0x3e41b5888b0972 0x5e406780bf0732 0xe4073800103d2) (w 0x15c2000c00304e2 0x2241b98d110692 0x9e1f084950e1a 0x15bc3f7884d1019)) (q (w 0x7040de81c30ad6 0x9c05a403b9a2a 0xadc2874027817e 0x9e41b9835f0d42) (w 0x2fc43d803b004e 0xc011800f0002 0x6bc6cd40018042 0x1252007c0e7019a)))))) (q (q (q (w 0x21c44840278112 0x18d402b88a51136 0x1c45f86fd0caa 0xbf4028830704c2) (w 0xfc164800f004e 0x8c025823f0202 0x12743e684bb0f76 0x840018001017e)) (q (w 0x1c9c0cf40078072 0x21bc438847f0a76 0x1de44a7887310ea 0x3e25d87bb0972) (w 0xf842d682b70161 0xd94339803c804f 0x45c10681eb021e 0xfc0078027016a))) (q (w 0xe40108007050a 0x405f80230096 0x6bc32a40078006 0x7a402c8399040e) (w 0x9e001827101ce 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,131956831633454),(1,15436529710),(2,220453289410566),(3,136354878144558),(7,4746653365566620246440123423899680),(8,927825091961036847),(10,1121528813870129312),(11,106114751537198),(12,117659958247438),(14,1035858154019438606),(15,16174546993),(16,126457729990702),(17,1581239),(18,104580716990855910448029722),(19,1121528813802840110),(20,56829527426905171605481103130450649110),(21,117661637206151),(22,93469830881326),(24,1103501769634439283),(25,8634112167667781263398),(26,7504788693720779667108464945152015),(27,9187460439538659967009),(28,235),(31,219),(32,824257149509181486),(33,117659958247450),(34,824250550828744750),(37,132504036425761),(38,3911173644627768205335),(39,6774587278111732264376281614893062),(40,12282405043),(41,12148170899),(42,71333560143779537324466315),(44,1941675),(45,12953559221),(46,14698537099),(47,12685058205),(48,15771983918),(49,235847391854606),(50,105557143191584),(51,815239504021577872),(52,8523350638984000815243),(53,8892384612298538885280),(54,1466523),(55,708157017395291420043665326112),(56,1040455772025577518),(57,136901480046743),(58,9150670556728431075470),(59,108203325485551235583762470),(60,14698127515),(61,1548443),(62,7464223873909382567510261274902572),(63,8043600157041653710862),(64,544755279439118145865691332752),(65,10537361547),(70,1400987),(73,8892384605701469159600),(77,8523413695980551921847),(79,12953559197),(80,35737282281489),(82,113809051181102),(83,9150639022733402546209),(84,10537361555),(86,614076597093140548022477062305),(87,117659959230615),(90,103366039781530),(91,1288072927828508679),(92,1342130966025822218),(93,113262583201825),(94,65288783350142316842197135),(95,114),(97,1053956123802296367),(98,856757878497498425951418769441),(99,8633778846318163394574),(100,11806425149669825126432),(104,1040455770146414638),(108,1548459),(109,12953329688),(115,11611234350),(116,1085496168627691662),(120,10469515297),(121,7121262966002171396211),(122,43433863675930),(123,13825605647),(126,2765620472546203277779147615309343981620805664),(128,11476754478),(129,343),(132,12953559213),(135,100616522227758),(136,227),(137,127004801294382),(139,12282388627),(140,69521278336086806796886038),(141,1548467),(147,25993897478173524536410118),(150,12684992669),(151,118207768879242),(154,8043748803868984664179),(156,93469629595694),(157,517963990765715489),(159,113811265773614),(160,127005875298350),(161,91269868142638),(162,7121240435357502521377),(163,8043753311864444043379),(164,2332742040212813377453618920423446),(165,6936795525814429106327),(166,1053962174069301386),(167,118210452447255),(168,94019452526638),(169,131954281152545),(170,6936795525814429106322),(174,1085464275340427320),(179,15571148966),(182,97318255845422),(186,106115221528622),(187,74962034874235885305995421),(188,100617327837352),(189,136902150955161),(191,986385086827159598),(192,869288196302815278),(193,83572547919905),(194,12953559208),(195,846777897297723539),(196,136343804387383),(198,9187518998981891260583),(200,132504104468526),(201,127004935774254),(202,12618694462029278437398),(203,11437526309087280939033),(204,932351236476379182),(205,274748167525040156),(206,132504104542361),(208,97318121644078),(211,1116998268757745697),(213,1558295504352829451),(214,95117487751214),(215,97318256042030),(216,157232310468622),(218,810742502336348206),(223,106114751766574),(226,1441187618913386528),(227,33853944681715447718035462),(228,106114483224721),(229,1035946124077326383),(231,118209849516179),(232,10537361542),(234,1035920284480225327),(239,111234457600773039487164461),(240,222104838832168),(247,103915459821614),(248,104584702257691367991533587),(249,594269254011587443161366265870),(252,12684951709),(253,72542670448844903520796719),(254,1121502421564260398),(255,1044962119559594031),(256,5050894457754516731096352951566487),(258,8523413684433464639535),(259,136901547188390),(261,1040428282355720238),(262,8892154900677513232430),(263,792727003308638254),(264,136903090692231),(265,101716235460654),(267,10469728283),(269,126450682527768),(270,981847946524409878),(272,7121168377759907897376),(276,1049439330035351702),(278,4178627041725552590327779200073750),(280,2029376059480614297610),(281,117659959156768),(284,517963990832963606),(285,833264898251276334),(286,113811064496174),(288,7637843837314480750634),(290,9187564044321865908271),(291,1040432129304059950),(292,136902151151776),(294,4178627041725552626408253534093344),(295,792374110366163847069118439442),(296,1040432130646196270),(297,94018043166766),(299,1044962122311065646),(300,1085473625216540718),(301,103371644061222677013782550),(302,106114684551325),(303,1080963428250681391),(305,111834272426507672301527059),(308,117659959230487),(312,136901479964718),(313,2878016373708214689802),(315,34760565381062160053256230),(318,9150639029324633497699),(324,62126769504273),(326,544971293066715168),(327,15705333875),(334,12952461335),(338,932325396812185646),(340,886437914542972607927528808551),(342,1121523315976249390),(343,1121496924005982254),(344,1040455773166034990),(345,106106563330074),(346,7932924208294592069678),(351,819754100241612915),(355,1053962720872063023),(358,1040432131183132718),(362,33852284366665173325643792),(363,8523413676186322133038),(365,846825948315760501563214159942),(366,12953493657),(367,1085494515199189038),(368,1040445324785672238),(370,1040432681274720302),(371,508942495175147534),(379,8523413693780991590447),(383,1085473625686343726),(386,932338592495321134),(387,132503232192558),(394,113259563843727),(404,128657490829387),(407,74962256293718159294316590),(411,517963990765641781),(413,981902380739747955),(418,75264524655623514352410670),(419,4462605538603907146411177665495180),(425,932350686451318817),(443,11437499269896189689875),(448,136904701567183),(449,1040437628204556334),(453,9150666030035837517881),(468,1121530462063730841),(472,136901614207129),(473,517972787999858726),(474,1116998273120755879),(477,1116994424628682904),(480,704545),(486,130872344585080295169196057),(500,9187564042675820281971),(501,113809185431598),(503,1441187618913452064),(505,1121510119554007073),(511,2147663886),(512,2398328957551801188366),(513,30239925518358),(516,8855491124144945102947),(519,100063678832697),(520,1121523865061326963),(521,30790016974870),(522,126458401448087),(525,1121524962961473569),(528,16711680033),(539,8043753311868605218931),(547,1855580357618237472),(551,108207753240108960928555046),(556,75264524655623514420068519),(559,75264192533143952200892568),(577,413),(583,1116998272919207993),(584,109416420787237731149889578),(586,432),(587,1396163716932059174),(590,420),(600,1080969475833340048),(602,416),(604,428),(605,424),(624,4422102624257213091369524367876211),(626,2147696662),(637,9187519000082476769395),(643,75263786704774880480723059),(647,96768433111086),(649,1072111384775679615552410804238),(650,121510732890145),(667,65894464010804413272228039),(669,1288079526508888075),(680,74962256293718162583183475),(685,1761313),(694,517972787932479526),(701,11806461178467179749408),(703,1558295504352788506),(704,1121523313761656947),(718,3357663246469174509575),(719,14429692049),(720,47834259308566),(726,35738154827808),(728,10738180185),(739,1121501871070216225),(746,463901001410535466),(748,463901001410535438),(760,43433863675926),(762,75264524642109967228846195),(764,15053083657681976754216),(783,66527433523256),(793,1441187618644951069),(803,34760011924706101771321366),(806,981902930159935603),(819,63779392602162),(827,463901001343385614),(837,15975173128199684227086),(840,11806425149670160719904),(844,9150666051479267237934),(848,35737886392352),(853,1121502422705283248),(857,1072111387911702669827462397966),(863,1103481976277581939),(868,103371201177185291808202822),(870,57494912166266088324436146942078353434),(872,218254266155014),(873,213308745809960),(875,222652312666118),(876,224851335921670),(879,3449143),(881,124528251295933721028591641),(889,58830449360938),(890,157240565883023),(891,1745010702),(893,1121523862913581171),(896,2398328957551801221134),(900,3547423),(901,1558295504352813130),(902,35738154893344),(905,3186987),(914,950359589014364275),(918,3547439),(919,127008090284239),(920,130875075275209289555632142),(921,9150666051479267647654),(924,3383607),(926,1288055334098911249),(929,3547447),(930,8486326530504804843567),(931,614090803521047484716036775968),(932,119860928594035),(933,13208332681418425950255),(940,3547457),(942,72544072590571531473723507),(944,1288077325875019802),(949,179771359182854),(952,16174678187),(953,517973337956999210),(955,12765664863547799822362),(956,3514703),(957,8523413693780991590577),(964,103367400792108542871592982),(965,3514711),(967,105563317993505),(969,1441253589946597408),(971,3514715),(977,508950192964624416),(978,61964384938171274156474513),(982,11437526309087952166950),(985,118211594100886),(991,927841588460568591),(994,69823509831548701609443443),(998,3449203),(1001,132504104607790),(1005,9150670556728431050952),(1006,13758627997),(1013,5276061569846257909786),(1014,9187523502031762809013),(1026,12886081569),(1041,292760367212527630),(1052,131954280636463),(1067,11142342363015744405542),(1086,50029926727699),(1091,58830448975883),(1133,3481959),(1134,3209985700643714891790),(1135,96768432914478),(1139,9150666051479267770566),(1142,119859653066785),(1144,11142297321521979711530),(1146,11806425149669892284448),(1161,10805714968),(1164,14765531289),(1172,1540340479806816278),(1178,3481903),(1184,1499200),(1191,3514655),(1193,131951865233435),(1196,106114751733806),(1203,127008023109774),(1205,981890282352754721),(1207,14698152089),(1219,544971292731113504),(1229,132505043935377),(1240,8486484158686758821927),(1242,120960776151197),(1245,1918659564040838266886),(1246,32340684347767820887670790),(1253,136905372786737),(1262,3416427),(1264,132506990731465),(1266,157240296472590),(1268,83568722632727),(1273,3449191),(1275,508942495779250208),(1281,1117025214578606280),(1282,14564384972),(1285,16711885004),(1289,132504104468625),(1299,16711868576),(1311,1080992018237939880),(1317,136903627784342),(1318,2066283061724913516558),(1321,136905372786864),(1324,105563586494497),(1325,132506856521949),(1331,1396207699544703031),(1334,1085494518957400233),(1338,10551947485560401297437),(1343,1288072927291588630),(1350,1288079524898250777),(1352,106115490029721),(1356,136904768421977),(1363,15906570445),(1364,13208413754460270772294),(1383,846825948315481241548315213846),(1385,113813212414112),(1388,1053962173465329862),(1393,26297235985448724523532298),(1402,10201260055),(1415,106115489988665),(1418,225331384385924658206408327174),(1422,981868291314892833),(1433,74962293200719308108980422),(1434,132506721984657),(1440,127008761258150),(1458,8560329705974532849870),(1478,1044962122311327951),(1483,1286297),(1485,127007486197961),(1487,13208413748962376736809),(1488,1288077325875019790),(1506,132504104575136),(1516,1040449725315375251),(1517,13824811023),(1534,1121528813870399686),(1543,70126220951337874474057905),(1544,1049465720663236750),(1549,1950106471165780006),(1553,222657211752454),(1554,14832697501),(1559,113812741644303),(1572,106114214731921),(1589,972895730300936330),(1593,16711688349),(1600,1040455773166624934),(1614,127008760782983),(1616,1121528813870399654),(1618,1049465171377447046),(1620,1121517817747382456),(1621,1035947225669755014),(1624,75264635322563962112106638),(1625,113259361722383),(1627,869298094323687584),(1634,927847080649941007),(1641,8523413693231168536710),(1644,127008760193063),(1654,9187577554024525258919),(1659,1121502421430042769),(1672,9187577558973266985127),(1688,131957033476281),(1700,12886179873),(1701,927827295346475041),(1718,136902151209113),(1728,8486322008206566809616),(1730,14496825437),(1760,9150666051479267508390),(1762,136354877808745),(1765,8855473083357954695207),(1773,869298094256513184),(1782,13892845710),(1802,508942496047685664),(1810,103367622207080622914215958),(1844,118761685925911),(1851,8486186851289478258711),(1858,1396163716999208998),(1859,6125438744705404038538038238920710),(1869,1504245711217672239),(1876,127007485730951),(1882,136905573728409),(1885,1396207697397170198),(1900,136905372541104),(1902,891425031574052344718489354278),(1904,16174678176),(1913,16711418013),(1930,1010267275345448851108805279782),(1934,16711393425),(1942,96768164479022),(1943,3288653839),(1946,1121528813870096557),(1959,1080983767806246939),(1966,1121528813870317752),(1985,108203104088588605979025455),(1999,16107815056),(2008,85772108693537),(2017,74962256293718160435380270),(2043,119310837670039),(2052,1040432681274703918),(2055,132504104665261),(2058,1040455771018895529),(2075,1288149350665551919),(2076,1932164097379532847)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2526713 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1d642d6806f07dd 0x12e424a800f129e 0xe401080b507c2 0xfc05f80230096) (w 0x400380270006 0x10cc65485ae801f 0x3402a86431416 0x43c1af8ed911be)) (q (w 0x83418381790236 0x9c0078051022e 0xc000800704e2 0x6c400984e48003) (w 0x1e4a003c4b9129e 0x234000400f856e 0xdc437a81428027 0xdac00788de8043))) (q (q (w 0x13940d8810b010a 0x253c009800102c2 0x21ec24a87590972 0x82007c0030046) (w 0x20f40548083008a 0x8c43d800f037a 0xc25c894f0002 0x108a000c00100da)) (q (w 0x6bc0f482db074a 0x132419784350326 0xe147855101ce 0x5440b687330845) (w 0x8cc79640038006 0x16c0f4819312b2 0x12e43c5800301ce 0xfc01c828f0aa2)))) (q (q (q (w 0x29d445140038002 0xd6a007c83d10b6 0x9a424782db19b2 0x1d0c007885b172e) (w 0x12e424a894f0f16 0xa3c0008551112e 0xe001803f0072 0x109421381af0e65)) (q (w 0xd4a007c1b701b2 0x3c009c03f014e 0xe414780010006 0x1a641294003817e) (w 0x8601c828f0002 0x7ac0d78b0f06b5 0x1d0c1ff8085065e 0x36442d829d092a))) (q (q (w 0x3c0008039051e 0x3e01c828f0002 0x1d6443d857b117d 0x14ec36b4027892a) (w 0xfb405b88a303c2 0x202c2cf883d1116 0xdfc4c3828904ea 0x21ec06484b9129e)) (q (w 0x334a01dc4950eb2 0xdfc01d889714ce 0x216c013887b117e 0xa3c00088b9007e) (w 0xe400184950e86 0x3c01080cf0012 0x22fc0f587ac804f 0xf0442d8cd310f6))))) (q (q (q (q (w 0x2400780270ab6 0xa3c24a87430042 0x2fc01c80030002 0x260c4870c8007) (w 0x21ec00481f901e1 0xf84068885b030a 0x400180b50222 0x3e0ab878e8013)) (q (w 0x132421a810305b5 0x3415f80a51522 0x1a64004811b007e 0x401c828f0aa2) (w 0xeec0ec84268043 0x14c0f48175037e 0x41c18021004f 0x8600480030236))) (q (q (w 0x9c07980171f3d 0xe0c004811b0042 0x100a010c0030002 0xa3c2a88897024a) (w 0x3446e081eb10b6 0xc00482fd0002 0x562013c039051e 0x123c08581d70abe)) (q (w 0xee42d835706ba 0x1d24126810b0f65 0xcf401d84b1045a 0x12543a182fd057e) (w 0x46e083b503d6 0x157c247403b851e 0x39429f885b06ae 0x1d0c17e803b01da)))) (q (q (q (w 0x46e081eb092a 0x125c42d403b851e 0x7ac01d8897007b 0x2417e80011b82) (w 0xc01f828f0042 0xe401384950e86 0x4e40d083148077 0x7940c9820b057e)) (q (w 0x2400080270076 0x7ac24b40278006 0xa3c24a87431b82 0x2417e80010072) (w 0xee013885b0782 0x68406f80e5001d 0x82c109802d057e 0x9c0db803b03ca))) (q (q (w 0xc00480010042 0x1f4c3b84003817e 0x54426440098006 0x3cb2007c4531902) (w 0xa3443d40219822 0x16407e8654804f 0xa3c43d82b104a6 0x18400480010006)) (q (w 0x3a147978018805b 0xdfc24a89870e86 0x225c45f887b10b6 0x12a004c009005a) (w 0xb60db80198322 0x216a004c0030012 0x61445f83e1004e 0xc05a800105be)))))) (q (q (q (q (q (w 0x96405640278012 0xb7c0c887d3030a 0xee00480010006 0xadc1ab81eb0a1d) (w 0xdfc24a89870e86 0xbf443d885b117e 0x2600480270076 0x21439c844711bd)) (q (w 0x4941bf8a4d06b2 0x22013c87b10b6 0xe05f8003005a 0xf3442d4009811a) (w 0x150a016c49510f6 0x10a01dc0e301d6 0xc0b080010aa2 0x1efa022c039051e))) (q (q (w 0x18ca02ac017029e 0x216c41e887b0312 0x237c15b805503a2 0x6c444b80850562) (w 0x58400084e50d9a 0xfc14780090006 0x1d6425c8797129e 0x11601c8045092a)) (q (w 0xdcc02ac8dd10b5 0x103c43d405785fe 0x15644b88bf00aa 0x2f6444b807b00ae) (w 0x237c10781eb010a 0x2402280010a1e 0x176c07440578006 0x216a036c1390992)))) (q (q (q (w 0x21ec02a870106a2 0x21444b88bf004e 0xadc3e9877b00da 0x114001816100ae) (w 0xe414780010012 0x21ec1bf815c804f 0x14fc2ed8545166a 0x3ac071850f0076)) (q (w 0x216c0218001041e 0x237c10788bf062a 0x114004800302c2 0x261c45f4027804e) (w 0xadc3e9885b10f6 0x202a013c045004e 0x74441e81bb0332 0x2400082e1036e))) (q (q (w 0xe40098003004e 0x1a640e84013804e 0x2140c0403b8002 0x6ec01286f70ffe) (w 0xf040b0888b024a 0x11625c879710b6 0x1140bf80170289 0xa3c004803b107a)) (q (w 0xc01c80270026 0x1a640e88d488013 0x401c828f0012 0x6dc00c80270006) (w 0x4022001c0bf004e 0x5047e18733202a 0x2600080030222 0x10c425485730b5d))))) (q (q (q (q (w 0x19540b684c70932 0x334c094803f00b2 0x8a4017800d056a 0x17840388b4102f2) (w 0x39c080828f14da 0xc004814100c2 0xdcc20040138002 0xb34172804b0216)) (q (w 0x143c1068085056e 0x2504011801304a2 0x400180090282 0x40c3644003817e) (w 0x225c35880098a8a 0x2bc270845e8027 0x10d400983b10686 0x1aac02980210992))) (q (q (w 0x39c15681e901b2 0x4001803f001e 0xcea009c061051e 0x14c1a680ef0d1a) (w 0x9a41d880fb0033 0x4c04283ff0216 0x7a406c803f001e 0x4030828f055a)) (q (w 0xd32007c00301ce 0x15042a186a301c2 0x654451401380a6 0x12e413486af0f16) (w 0x4c00c80fb0696 0xa3c15681e90bbe 0x36401f80e700c2 0x3ba009c0010006)))) (q (q (q (w 0x1ac41a58b650a6a 0x14c00985db0d5a 0x18414782ad03d2 0x4e07380010006) (w 0x663d281cd00cd 0x7840ef82cb00c9 0x25c36c86d70f6e 0xdec00c8f4f1116)) (q (w 0x1d0c3e3804706b6 0x120c42d84e507fe 0x10dc057887b092a 0x177c30086a30866) (w 0x33c19586950b96 0x3c06c86ab007e 0x7a434680dd0216 0x4030828f055a))) (q (q (w 0x1ac200cc00301ce 0xd3400c85db1fee 0x364029801301ba 0x414782ad03d2) (w 0x184007800301ce 0x306c42d401383d6 0x34c42a04019892a 0x14dc20840218bbe)) (q (w 0x3bc27b80210bb6 0x34c4635402189f6 0x176c10040278bbe 0x6444b8021004e) (w 0x4c1b983b10686 0xfc029810103d6 0xab40f480d90d56 0x39c0008061051e))))))) (q (q (q (q (q (q (w 0xa009c00f0006 0x2f400cc07f1e3a 0xab40f486af0696 0xfc0738061051e) (w 0x8604280010006 0x404010812f0031 0x1fa00cc085007e 0x28fc00c83b11e3a)) (q (w 0x3cb466980850156 0xfc00780130bc2 0xa3c15682530202 0x39c000800300c2) (w 0x260048896801f 0x1b242a2814d098d 0x40401f84b90f16 0xa3c0d785e9086a))) (q (q (w 0x5b44b3889700c2 0xbea009c001001e 0x662cf8c25136a 0x36c3f88a8d0ffd) (w 0xb44894017802e 0x289c26a80170962 0x12e442d894f1116 0xfc45c855d0032)) (q (w 0x6bc5a0801319a6 0xa3c15681e9001e 0x39c000800300c2 0x216c092821c801f) (w 0x17a401f8897086a 0xa3c00081130562 0x7f4210401380c2 0xc009800f036e)))) (q (q (q (w 0x1d7409b400f811a 0xa940f740138f8a 0x444068815503d2 0x32c200bc001001e) (w 0x16c1d380b50d7e 0x282c67640198272 0x1a4218868d0992 0x29409c801905f6)) (q (w 0x5c0f3800d027e 0x4001811101a2 0xe040014017801e 0x6140f940198002) (w 0x2a64364402187c2 0x12e4350878b06e6 0x4e426484350bb6 0xb611988de804f))) (q (q (w 0x6fc43d8233004d 0x6444b802d056e 0xe414780d103d2 0xfc00780010006) (w 0x2141f58020804f 0x225c00484350992 0xd041a486af0032 0x9c0f28053016a)) (q (w 0xfc0078003002e 0x5e52580028013 0x7ac24a87430079 0x1c9400b889719a6) (w 0x4b405a814b05fa 0xe414780d103d2 0x5e004800f0002 0x2143a48e6907fd))))) (q (q (q (q (w 0x15740c2840503de 0xdcc0c640198006 0x21ec28783ef18d6 0x2c0f481090506) (w 0xa3c06883e10032 0x157424a87590002 0x1c94525400b8006 0xc00580b50296)) (q (w 0xe400b803f001e 0x2d4141802c8017 0xa3c068800b03d2 0x5e00780010072) (w 0x5c00cc2fd0079 0x1d0c44b8cd303d6 0xe414784950016 0x225a005c0090002))) (q (q (w 0x237c042855d1742 0x21ec35785ad056e 0xf8402d83410692 0x5e25c894f10b6) (w 0x3ad466982691d75 0xcfc19c86af0aba 0x1d0c00b80b505fa 0x2c088885b092a)) (q (w 0x3c00080030012 0x10c5ec80128013 0x401c828f007e 0x3da005c00902c2) (w 0x253c0d88085035a 0xa3c06881e90972 0x2c0b080010072 0xea2005c00f0012)))) (q (q (q (w 0x45452588250062 0x225c0b084e50216 0x216c25c894f0ec2 0x2401f800b02c2) (w 0x44464e40098006 0x6d2005c1130272 0x141a009c23d07d6 0x3ec41d789190ade)) (q (w 0xc00983f318e6 0x6405a4013836e 0x1d0c0f581f9002f 0x3ec200cc3c1092a) (w 0x6dc0e481851ada 0x7a400c8d490043 0xa3c068801319a6 0x2c004855b0072))) (q (q (w 0x660008003001e 0x222c012802112d5 0x12e40f4879703a2 0xe4147801301a2) (w 0xf0400c8161007e 0xc007800b0012 0x9241f940138002 0x5a00cc003036e)) (q (w 0x334c0f583c100be 0x4147855b0032 0x92424a87431a92 0x2c00481b70026) (w 0xe40018001001e 0x5c0e885c6802f 0x240db80130492 0x4001800f0016)))))) (q (q (q (q (q (w 0x11641a24009817e 0x2fc2fd803902ce 0x2600080030012 0x91c182814708b9) (w 0x1aa45a0807105ae 0xe41478257007e 0xe6411d82af017e 0x40018141040e)) (q (w 0x7e405a400b8012 0xabc138800b00e6 0x50410383990476 0x2e00480010006) (w 0xc140ee8a2708b9 0x42c12383710082 0x2d040058a590802 0xe414782d700e2))) (q (q (w 0xdcc4a08023017e 0x143c15b80850746 0x81c1cc823b055e 0x2400081410006) (w 0x1fac78e81828017 0xadc1d183731282 0x2c0b082af0a1e 0xc10383990476)) (q (w 0x3e00080090282 0x5840078a590e01 0xdcc4a080230016 0x143c15b80850746) (w 0x81c1cc823b055e 0x400481410006 0xe08480c28003 0x228c0db81d30441)))) (q (q (q (w 0x216c001803f1bb6 0x72001c0010072 0x442d888b0132 0x3e0a001c003047e) (w 0x2645688b31b8a 0x12ec46d885b1172 0x26004885a8017 0x3e00080390015)) (q (w 0x4240f481db19ed 0xeb417784228027 0xd5c73b8412802f 0x72200cc49d0dbe) (w 0x4c00b81e903b6 0x253c04f90368027 0x8d437d40178972 0x7ea00ec3ad0846))) (q (q (w 0x6442d402183a6 0x660bd802106e6 0x7400c90390971 0x4c00b80b505fa) (w 0x4001800f007e 0x3e3a388768007 0x4e6e5838b1d09 0x5e1ff804d0361)) (q (w 0x236c004c0390011 0xc00780010976 0x24009400f8002 0x1b7c00783c110b6) (w 0x425d849d11b6 0x1c4c05c40098006 0x8fc0678154801f 0x22b40fa88f11d0e))))) (q (q (q (q (w 0x1a2c1f08375012a 0xb1470a89f70192 0x120c3a9849510f6 0x4e42d84bb126a) (w 0x66180837506ad 0xc00080131171 0x360478e88328027 0x106a00ec00103ea)) (q (w 0xdec1848095137a 0x6442b835d053e 0x6f40e1801d1d0a 0x4092887b058a) (w 0x12ec49a885b0782 0x54c01c849d0dbe 0xe00480030026 0x98c09082bd1379))) (q (q (w 0x253c1ff85d9002e 0x1b7c00c87cd0972 0x93c3324009893a 0x1409386830e6a) (w 0x128c0e34005937a 0xa843b986f303ee 0x5a009c4bb126a 0xd5a00bc4b9129e)) (q (w 0x52200ec30106f2 0x9dc12582430462 0x22cc2de856d173e 0x7d400e84bb11b6) (w 0x113a00ec49d0dbe 0x3c52010c4bb11b6 0x484112824b0db2 0xffc2ec867704c6)))) (q (q (q (w 0x7d42e8849d0f9a 0x2222012c4bb11b6 0x10d404280990992 0x9f4458874b004a) (w 0x12ec46d8649003a 0x9e00088ad003b 0xb6001803910b6 0x11a422282271d09)) (q (w 0x7d43a585d11dba 0x5c2de8024805f 0x2140fa8020802f 0x26444580218002) (w 0x434a8649002e 0xb401c88ad004b 0x1b642fc402d8006 0xa7c00d8469044a))) (q (q (w 0x216a00dc56d0766 0x9b416a402d805a 0x176433b840d0446 0x6f40e0821a8063) (w 0x2cc018403b90e6 0x176415b8429100a 0xc61b981b70c92 0x403c21482f103d1)) (q (w 0xf401080ba807b 0xdcc18080310132 0x6dc0fa835b06ba 0x1b7c1e0885b024a) (w 0xe44568001093a 0x1b4a001c02d0006 0x76c12f400f801e 0x16c00582490d56)))))))) (q (q (q (q (q (q (q (w 0x8623482728017 0x17bc3d182730291 0x3e0c234824b10f6 0x7d42b684bb11b6) (w 0xb4048800e805b 0xdec42b800904de 0x1d4c43d8e1511ea 0x7d425d89350906)) (q (w 0x22b419588b90013 0x10d4120400b8016 0x236c03b8aa90532 0x216a007c0850976) (w 0xc00080390016 0xb608e83768017 0xbd4018c05b0d55 0x9bc0e28874807b))) (q (q (w 0x16f440180b9007a 0x1c7c3b787b7005e 0x26404586d10db2 0x7d4324802d012a) (w 0x17542ec80490d2a 0x236c24187530006 0x22b424e86df0976 0x2c01c80270002)) (q (w 0x33141548874805f 0xae44dd403d810a 0x254048803d057a 0x1924195802d002e) (w 0x127436f84bb11b6 0xbc15b803103ea 0x2c00180270d2a 0x216c00088ad0072)))) (q (q (q (w 0x1ac4f480288017 0x92421283a5007e 0xf042ad81b700b6 0x2146f680ba802f) (w 0xec47685d90f12 0x1e2c1e081b7024a 0x5c01f80010972 0xc01c84b90f16)) (q (w 0x21ea013c00b10b6 0x7d4014ce85081a 0x127436f83c10076 0x12e43c580170002) (w 0x216c00180270072 0x32dc05a40178016 0x30c12d402780b6 0x79c01382c7024a))) (q (q (w 0xdec4de88b2804f 0x3a14016809510f6 0x9c24e86df0656 0x6dc1e084b90f16) (w 0x17642ea81f50006 0xe4005885b115a 0xa41e0402d8002 0xb424e86df10b6)) (q (w 0xc01388ad03ea 0x2c42d83c1036e 0x401c84b90f16 0xdd41aa8e868007) (w 0x23d434882c50192 0x1742005c8a710e6 0x236c204874b0042 0xaca010c1f50976))))) (q (q (q (q (w 0x206a013c00302c2 0x220400588011336 0x12ec49a84830ea6 0x439e800701ea) (w 0x139408a84b9129e 0x9400e400782c2 0x13941318027000e 0xe424e87cd02c2)) (q (w 0x22005c0030002 0x2c010887b0032 0x244013800703ea 0x3d427281b104c6) (w 0x12e44a7800302c2 0xe424e87cd0dbe 0x2003c85b0002 0x1dac224400985ee))) (q (q (w 0x228c74d853b08ca 0x172c01f800b8652 0x4740008ba10ef2 0x12e44a783ff0242) (w 0x40038bdb1116 0x24a410240198072 0xfc4518ea909d2 0x2e84045880b051e)) (q (w 0xa3c0048897024a 0x12e44a7878b0072 0x1e00380190002 0x228c45f8e251049) (w 0x1e003885a8013 0x661d08209040d 0x26424a85130be1 0x1a010c2c5003b)))) (q (q (q (w 0x279435940259282 0x8401240278e12 0x864458001000e 0x22e2014cf1d12a5) (w 0x18c39540218042 0x32cc05a829f02c2 0x294c15b82ed04f6 0x7a437d8f3506be)) (q (w 0x2ff42fa81eb0fda 0xa3c2fd8ca10032 0x401080070072 0x4c149801a8033) (w 0x1cb406985bd110e 0x31c027401b892a 0x200c21e81231e3a 0x34c25c87791122))) (q (q (w 0x404c85f101ea 0xb0c45683e90036 0x17c407a801d0572 0xe44a080990d2a) (w 0x6444580010c92 0x2a00cc021000e 0x26419488a30b3a 0x2c0eb80108017)) (q (w 0x253c2e5880b003e 0x3d406984b90ef2 0x9400e82c30be2 0x840008039007e) (w 0x35c333400b800e 0x2c445401181aa 0x1a2c15c801a8017 0x3d42f888b11156)))))) (q (q (q (q (q (w 0x1200ec4950132 0xa4c2b680330882 0xae415e88870026 0x22b4459868b0b7a) (w 0x17c407a80d3003a 0x1d64324834f0132 0x424e87cd092a 0x8400380391116)) (q (w 0x1601280190016 0xb14453801b115d 0xffc0d880270572 0x12e44a784950d2a) (w 0x58c00884e48017 0x8641378e870336 0x34440ea88570cfe 0xdcc199820703d6))) (q (q (w 0x1cb44fb8e15058a 0xa43984011892a 0x12e44a781b105ce 0x4e0008023092a) (w 0xd4451811f10f9 0x1f4006861700ba 0x215c11f8243030e 0xccc1f0820703d6)) (q (w 0x225c4fb8e1506e6 0xd3c45c88b31072 0x120c3e382110d2a 0x1254396849d0f9a) (w 0x4c04289670046 0x9a009c5cb0002 0x21407440199396 0x400985fb0032)))) (q (q (q (w 0x1c00284950072 0x4445c4013804a 0x4108800b012a 0x22cc00d88ac8017) (w 0xffc0d880270572 0x12e44a786950002 0x1242008c649092a 0xa5432a85d30c6a)) (q (w 0xdcc35082b7052e 0x91421a847b040e 0x3a426484c70bd6 0x4c0058011010a) (w 0x12d44f989dd004a 0x141088001093a 0x1c32005c039000e 0x308c0f08389066e))) (q (q (w 0x227415c82bd0246 0xb9c41188b71126 0xffc0d8803f10f6 0x401184b9129e) (w 0x75c57a8ace8023 0x132421a880b1bda 0x225c25c878b010a 0x1544008803f0116)) (q (w 0x1401c8001051e 0x3a008c00b000e 0x22b445f88b30b7a 0x22e4000803905ce) (w 0x140058011004a 0x209409887c4801f 0x187c1b98391039e 0x2b4a008c72f0a8a))))) (q (q (q (q (w 0x281440480930182 0x21ec00880a112ce 0x1cbc04d8b8d0bd6 0xa3c011800108a6) (w 0x266c41240118072 0x28444b880b0dc6 0x120c0088941117e 0x3c00580070002)) (q (w 0x4141a34011800a 0x34028811b013a 0x10542af81610e8a 0x12cc55381b10b6a) (w 0x280c0428431095e 0x1d432687db1666 0x40e5803f026a 0x12e44a7800f0046))) (q (q (w 0x1c002800b0022 0x296c2d7400d8072 0xfc5998ca51956 0x4401c800d0056) (w 0x2c0028007001e 0x151c2668ae2800b 0x8e40f885a10356 0x22e445f888b09d2)) (q (w 0x1e5c3c5894f1146 0x85c45140078972 0x12e44a7888b14fe 0xf0409281b71de6) (w 0xfc00380050002 0x141e0885b024a 0x2e16e81e8800f 0x6dc5e28fb1033a)))) (q (q (q (w 0x30942fe81fe801b 0xbc41dc83430102 0x9745cb87dd084a 0x54509800d013e) (w 0x6dc000887b178a 0x3d72006c007000a 0x3e00085fb03fe 0x10fc5718b150e15)) (q (w 0x442a381a68023 0x5cc2d08545001e 0x13a411c879702de 0xfc47684b90dee) (w 0x3420380bb0132 0x216c0928001000e 0x1bda003c0050782 0x1e44b78d4b0132))) (q (q (w 0xf0442d8125036e 0xc08c81610002 0x6dc42d8125000e 0x16da003c0050782) (w 0x1e2c3cb85b5018a 0x6dc01f88ed0972 0x8c006c0050782 0x30bc2bf4007800e)) (q (w 0x3e25c87970dee 0x141e084350275 0x239c2168ad88023 0xe414788a30022) (w 0x140038421007e 0x4e0e481e88023 0x660db8249006e 0x160400c81950b6d))))))) (q (q (q (q (w 0x8c42d8125036e 0x4a00dc0050782 0x20643ff82dd1892 0x168421a800e8027) (w 0x6ec00984e902d2 0x216c09281b70372 0x22007c3c10046 0x6c007883d172e)) (q (w 0x1c01f84b90f16 0x44011885b024a 0x62004c0050782 0x3e0db803719ee) (w 0x3c3bb81951b09 0x8c42d8125036e 0x65c009400f8782 0xf040db89b11142))) (q (q (w 0x1dda008c02310b6 0x3c00882390b62 0x4940b086f70116 0x34011885b0006) (w 0x12543c587970e86 0x401f80090972 0x600283c1036e 0x303a001c00b1f61)) (q (w 0x5dc5cd89e10c46 0x3b84011855b002a 0x16d4612847308da 0x5a004c1b70b6e) (w 0x2c74323800902c2 0x162c28a8003172e 0x16d409282f10a8a 0x216c77085b71426)))) (q (w 0x40068023178a 0x141e081b7000e 0x17e 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h40 h55 h59 h61 h62 h79 h95 h112 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u97 := (R (R Z4102 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2526713 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3912,(R u1 Z8 1),(R u1 Z8 1)⟩,Z948,Z1540,Z2681⟩,⟨⟨(R Z296 u66 66),Z4108,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1109 82),Z1867,Z2968⟩,⟨Z497,Z1239,(R Z2111 u97 97),Z3462⟩,⟨(R Z666 u79 79),Z1402,(R u125 Z2308 125),Z3703⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3937,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z974 18),(R Z1653 u95 95),(R u125 Z2731 125)⟩,⟨⟨Z333,Z4131,Z333,Z333⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z1910 34),(R Z3096 u59 59)⟩,⟨(R u15 Z529 15),Z1277,(R u98 Z2158 98),Z3524⟩,⟨Z723,Z1429,(R u63 Z2394 63),Z3756⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4019,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1025,Z1765,Z2783⟩,⟨Z387,Z1189,(R (R (R Z2005 u104 104) u111 111) u119 119),(R u63 Z3235 63)⟩,⟨Z569,(R u82 Z1325 82),(R (R Z2221 u111 111) u123 123),Z3578⟩,⟨(R u15 Z783 15),Z1452,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3816⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4054,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1070 u81 81),(R Z1796 u97 97),Z2932⟩,⟨(R u65 Z441 65),Z1215,Z2067,Z3335⟩,⟨Z618,Z1370,Z2257,Z3635⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1500,(R (R Z2642 u119 119) u123 123),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3916,(R u65 Z25 65),(R u65 Z25 65)⟩,Z952,Z1617,Z2692⟩,⟨⟨(R u15 Z305 15),Z4112,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u82 Z1119 82),Z1880,Z2994⟩,⟨(R Z511 u66 66),Z1251,(R Z2116 u97 97),Z3467⟩,⟨Z671,Z1407,(R Z2324 u111 111),Z3721⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3945,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z997 82),(R (R Z1657 u95 95) u128 128),Z2736⟩,⟨⟨(R Z347 u79 79),Z4155,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1167,(R u98 Z1936 98),Z3117⟩,⟨Z541,(R Z1286 u81 81),Z2170,Z3540⟩,⟨(R u15 Z735 15),Z1436,(R u63 (R u15 Z2401 15) 63),Z3774⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4035,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1038,(R Z1770 u33 33),Z2859⟩,⟨(R Z403 u104 104),Z1196,(R (R (R Z2009 u104 104) u111 111) u119 119),(R u63 Z3273 63)⟩,⟨Z588,(R u82 Z1332 82),Z2227,Z3595⟩,⟨Z814,(R (R Z1469 u31 31) u61 61),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3830⟩⟩,⟨⟨⟨Z244,Z4061,Z244,Z244⟩,(R Z1075 u81 81),(R u34 Z1802 34),(R (R Z2938 u59 59) u61 61)⟩,⟨(R u65 Z449 65),Z1222,Z2076,Z3343⟩,⟨(R u15 Z622 15),(R (R Z1389 u95 95) u123 123),Z2265,Z3642⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1506,(R (R Z2646 u119 119) u123 123),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3924,(R u1 Z91 1),(R u1 Z91 1)⟩,Z963,(R Z1628 u31 31),(R Z2697 u114 114)⟩,⟨⟨(R u15 Z314 15),Z4119,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1129,Z1893,(R (R Z3016 u114 114) u126 126)⟩,⟨Z516,(R Z1260 u17 17),(R u34 Z2131 34),Z3493⟩,⟨Z694,Z1413,(R (R Z2350 u48 48) u62 62),Z3735⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3951,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1007 82),(R u98 Z1739 98),(R u125 Z2746 125)⟩,⟨⟨(R Z352 u79 79),Z4160,(R Z352 u79 79),(R Z352 u79 79)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z1949 98),(R (R Z3122 u123 123) u128 128)⟩,⟨Z548,(R u18 Z1297 18),(R Z2195 u59 59),Z3547⟩,⟨(R (R u15 Z748 15) u31 31),Z1440,(R u112 (R (R Z2483 u104 104) u111 111) 112),Z3789⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4044,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1046 u17 17),Z1780,(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨(R u1 Z415 1),Z1202,(R u40 Z2017 40),Z3321⟩,⟨Z604,Z1343,Z2239,Z3613⟩,⟨(R u112 Z818 112),Z1478,(R (R Z2616 u55 55) u59 59),Z3849⟩⟩,⟨⟨⟨Z275,Z4069,Z275,Z275⟩,(R u18 Z1082 18),(R u98 Z1829 98),Z2947⟩,⟨Z459,Z1226,(R Z2088 u33 33),Z3424⟩,⟨(R u15 Z632 15),(R (R Z1393 u95 95) u123 123),Z2269,Z3665⟩,⟨Z926,(R Z1525 u62 62),Z2655,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3930,(R u1 Z102 1),(R u1 Z102 1)⟩,Z970,Z1643,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R u15 Z320 15),Z4127,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1141,(R Z1903 u97 97),(R Z3092 u59 59)⟩,⟨Z520,Z1267,(R u98 Z2151 98),Z3500⟩,⟨Z719,Z1424,(R u112 Z2359 112),Z3741⟩⟩,⟨⟨⟨Z159,Z3958,Z159,Z159⟩,(R u82 Z1011 82),Z1753,Z2757⟩,⟨⟨(R u40 Z372 40),(R (R Z4164 u62 62) u126 126),(R u40 Z372 40),(R u40 Z372 40)⟩,Z1184,(R u40 Z1959 40),(R u127 (R u125 Z3164 125) 127)⟩,⟨(R Z560 u79 79),(R u82 Z1316 82),Z2205,Z3572⟩,⟨(R u15 Z778 15),Z1444,(R (R u112 (R Z2487 u104 104) 112) u128 128),Z3803⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4048,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1053,Z1792,(R (R Z2911 u104 104) u128 128)⟩,⟨(R u1 Z423 1),Z1211,(R u40 Z2030 40),Z3327⟩,⟨Z614,(R (R Z1364 u31 31) u59 59),Z2253,Z3619⟩,⟨(R u112 Z822 112),(R u125 Z1491 125),Z2624,Z3861⟩⟩,⟨⟨⟨Z282,Z4077,Z282,Z282⟩,(R u18 Z1094 18),(R Z1850 u104 104),(R u125 Z2957 125)⟩,⟨Z486,Z1231,Z2100,Z3445⟩,⟨Z650,Z1398,(R Z2297 u61 61),Z3686⟩,⟨Z937,Z1529,(R Z2673 u50 50),Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3913,(R u1 Z9 1),(R u1 Z9 1)⟩,Z949,(R Z1551 u126 126),Z2682⟩,⟨⟨(R Z298 u66 66),Z4109,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1113 82),Z1872,Z2969⟩,⟨(R Z507 u66 66),Z1245,(R Z2112 u97 97),Z3463⟩,⟨(R Z667 u79 79),Z1403,Z2309,Z3706⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3938,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z981 18),(R (R Z1654 u95 95) u128 128),Z2732⟩,⟨⟨Z336,(R (R Z4132 u62 62) u126 126),Z336,Z336⟩,Z1156,(R u34 Z1911 34),Z3111⟩,⟨(R u15 Z530 15),(R Z1282 u81 81),(R u98 Z2160 98),Z3536⟩,⟨(R u15 Z725 15),Z1430,(R u63 Z2396 63),Z3763⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4030,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1027,Z1766,Z2795⟩,⟨Z393,Z1190,(R (R Z2006 u104 104) u111 111),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z575,(R u82 Z1328 82),(R (R Z2222 u111 111) u123 123),Z3579⟩,⟨(R u15 Z785 15),Z1453,Z2525,Z3817⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4055,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1071 u81 81),Z1799,(R (R Z2933 u59 59) u61 61)⟩,⟨(R u65 Z443 65),Z1216,Z2068,Z3337⟩,⟨(R u15 Z619 15),Z1375,Z2259,Z3637⟩,⟨(R u82 Z906 82),Z1501,(R Z2643 u119 119),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3917 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,Z960,Z1618,Z2693⟩,⟨⟨(R u15 Z308 15),(R (R Z4113 u62 62) u126 126),(R u15 Z308 15),(R u15 Z308 15)⟩,(R u82 Z1120 82),Z1881,Z2995⟩,⟨Z512,Z1254,(R u34 Z2122 34),Z3488⟩,⟨Z688,Z1410,Z2329,Z3722⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3946,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z998 82),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u125 Z2743 125)⟩,⟨⟨(R Z348 u79 79),Z4156,(R Z348 u79 79),(R Z348 u79 79)⟩,(R Z1176 u95 95),(R u98 Z1937 98),(R (R Z3118 u123 123) u128 128)⟩,⟨Z542,Z1288,Z2185,Z3542⟩,⟨(R (R u15 Z745 15) u31 31),Z1437,(R u63 (R u15 Z2402 15) 63),Z3784⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4038,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1039,Z1777,Z2872⟩,⟨(R Z404 u104 104),Z1197,(R (R Z2010 u111 111) u119 119),Z3317⟩,⟨Z590,(R u82 Z1334 82),Z2231,Z3596⟩,⟨Z815,(R (R Z1470 u31 31) u61 61),Z2594,Z3835⟩⟩,⟨⟨⟨Z247,Z4063,Z247,Z247⟩,Z1076,(R u40 (R u34 Z1811 34) 40),(R u125 Z2943 125)⟩,⟨(R u65 Z450 65),Z1223,Z2077,Z3363⟩,⟨Z628,(R (R Z1390 u95 95) u123 123),(R u112 Z2266 112),Z3644⟩,⟨Z917,Z1508,Z2647,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3925,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z964 u81 81),(R Z1629 u31 31),(R Z2699 u114 114)⟩,⟨⟨(R u15 Z315 15),Z4120,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1130,Z1894,(R (R Z3017 u114 114) u126 126)⟩,⟨(R u15 Z517 15),Z1262,(R u34 Z2134 34),Z3495⟩,⟨Z695,Z1414,(R (R Z2355 u48 48) u62 62),Z3737⟩⟩,⟨⟨⟨Z139,Z3955,Z139,Z139⟩,(R u82 Z1008 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2749 u119 119)⟩,⟨⟨Z353,(R (R Z4161 u62 62) u126 126),Z353,Z353⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z1950 98),(R u127 (R u125 Z3161 125) 127)⟩,⟨Z554,(R u18 Z1299 18),(R Z2196 u59 59),Z3553⟩,⟨(R (R u15 Z749 15) u31 31),Z1441,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3791⟩⟩,⟨⟨⟨Z218,Z4045,Z218,Z218⟩,(R Z1048 u17 17),Z1789,(R (R Z2907 u119 119) u128 128)⟩,⟨(R u1 Z417 1),Z1205,(R u40 Z2018 40),Z3323⟩,⟨Z608,Z1344,Z2243,Z3614⟩,⟨(R u112 Z819 112),(R u125 Z1480 125),(R (R Z2619 u55 55) u59 59),Z3854⟩⟩,⟨⟨⟨Z276,Z4073,Z276,Z276⟩,(R u18 Z1083 18),(R u98 Z1839 98),Z2948⟩,⟨Z460,Z1227,Z2091,Z3432⟩,⟨(R u15 Z633 15),Z1394,Z2273,Z3670⟩,⟨Z934,(R Z1526 u62 62),Z2656,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3934,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z971 18),Z1644,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z329,Z4128,Z329,Z329⟩,(R (R Z1151 u31 31) u55 55),(R Z1904 u97 97),(R Z3093 u59 59)⟩,⟨Z522,Z1271,(R u98 Z2152 98),Z3505⟩,⟨Z720,Z1425,(R u112 Z2368 112),Z3742⟩⟩,⟨⟨⟨Z172,Z3959,Z172,Z172⟩,(R u82 Z1012 82),Z1754,(R (R Z2778 u50 50) u62 62)⟩,⟨⟨Z374,Z4165,Z374,Z374⟩,Z1185,Z1971,(R u127 (R u125 Z3165 125) 127)⟩,⟨(R Z561 u79 79),(R u82 Z1319 82),Z2211,Z3574⟩,⟨(R u15 Z779 15),Z1445,Z2488,Z3806⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4049 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1063,(R Z1793 u97 97),Z2912⟩,⟨Z429,Z1212,(R (R u40 Z2033 40) u48 48),Z3328⟩,⟨Z615,(R (R Z1366 u31 31) u59 59),(R u112 Z2254 112),Z3620⟩,⟨(R u112 Z823 112),(R u125 Z1492 125),Z2630,Z3866⟩⟩,⟨⟨⟨Z288,(R (R Z4078 u62 62) u126 126),Z288,Z288⟩,(R u82 Z1103 82),Z1852,Z2958⟩,⟨Z488,Z1234,Z2102,Z3452⟩,⟨Z652,Z1399,(R Z2299 u61 61),Z3691⟩,⟨(R Z938 u17 17),Z1532,Z2678,Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3914,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z950,(R Z1552 u126 126),Z2690⟩,⟨⟨Z300,Z4110,Z300,Z300⟩,(R u82 Z1114 82),(R Z1875 u33 33),(R (R Z2990 u50 50) u62 62)⟩,⟨(R Z509 u66 66),Z1247,(R Z2114 u97 97),Z3464⟩,⟨(R Z668 u79 79),Z1404,(R u125 Z2310 125),Z3718⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3939 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z983 18),(R (R Z1655 u95 95) u128 128),(R u125 Z2734 125)⟩,⟨⟨Z342,Z4153,Z342,Z342⟩,Z1158,(R u40 (R u34 Z1916 34) 40),Z3112⟩,⟨(R u15 Z531 15),(R Z1283 u81 81),(R u98 Z2161 98),Z3538⟩,⟨(R u15 Z726 15),Z1432,(R u63 (R u15 Z2398 15) 63),Z3765⟩⟩,⟨⟨⟨Z194,(R (R Z4033 u62 62) u126 126),Z194,Z194⟩,Z1032,(R Z1768 u33 33),(R (R Z2801 u114 114) u126 126)⟩,⟨(R Z401 u104 104),Z1191,(R (R Z2007 u104 104) u119 119),(R u63 Z3269 63)⟩,⟨Z586,(R u82 Z1329 82),Z2223,Z3591⟩,⟨Z788,Z1455,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3823⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4059,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1072 u81 81),(R u40 (R u34 Z1800 34) 40),(R (R Z2934 u59 59) u61 61)⟩,⟨(R u65 Z446 65),Z1217,Z2070,Z3339⟩,⟨(R u15 Z620 15),Z1381,(R u112 Z2261 112),Z3639⟩,⟨(R u82 Z907 82),Z1502,(R Z2644 u123 123),Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3918,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z961,Z1623,(R Z2694 u114 114)⟩,⟨⟨(R u15 Z309 15),Z4114,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u82 Z1121 82),Z1882,Z3007⟩,⟨(R u15 Z513 15),(R Z1256 u17 17),(R u34 Z2125 34),Z3489⟩,⟨Z691,Z1411,Z2336,Z3724⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3949,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z999 82),(R u98 Z1735 98),(R u125 Z2744 125)⟩,⟨⟨(R Z350 u79 79),(R (R Z4157 u62 62) u126 126),(R Z350 u79 79),(R Z350 u79 79)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z1938 98),(R (R Z3119 u123 123) u128 128)⟩,⟨Z546,(R u18 Z1290 18),(R Z2191 u59 59),Z3543⟩,⟨(R u15 Z746 15),Z1438,(R u112 Z2474 112),Z3786⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4039,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1043,Z1778,(R Z2881 u55 55)⟩,⟨(R Z405 u104 104),Z1199,(R u40 Z2014 40),Z3318⟩,⟨Z597,Z1337,Z2232,Z3602⟩,⟨(R u112 Z816 112),(R (R Z1471 u31 31) u61 61),Z2610,Z3837⟩⟩,⟨⟨⟨Z249,(R (R Z4064 u62 62) u126 126),Z249,Z249⟩,(R u18 Z1077 18),(R u98 Z1827 98),(R u125 Z2944 125)⟩,⟨(R u65 Z452 65),Z1224,Z2080,Z3395⟩,⟨(R u15 Z630 15),(R Z1391 u123 123),(R u112 Z2267 112),Z3649⟩,⟨Z922,Z1512,Z2652,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3928,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z966 u81 81),(R Z1630 u31 31),Z2700⟩,⟨⟨(R u15 Z317 15),Z4122,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1132,(R Z1900 u97 97),Z3071⟩,⟨(R u15 Z518 15),Z1264,(R u98 Z2145 98),Z3496⟩,⟨Z716,Z1421,(R u112 Z2356 112),Z3738⟩⟩,⟨⟨⟨Z146,Z3956,Z146,Z146⟩,(R u82 Z1009 82),Z1746,Z2753⟩,⟨⟨(R u40 Z360 40),Z4162,(R u40 Z360 40),(R u40 Z360 40)⟩,(R (R Z1181 u95 95) u119 119),(R Z1955 u104 104),(R u127 (R u125 Z3162 125) 127)⟩,⟨Z558,(R u18 Z1303 18),Z2198,Z3559⟩,⟨(R (R u15 Z750 15) u31 31),Z1442,(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),Z3792⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4046,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1051,Z1790,(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨(R u1 Z420 1),Z1208,(R u40 Z2021 40),Z3324⟩,⟨Z610,Z1349,(R u112 Z2250 112),Z3616⟩,⟨Z820,(R u125 Z1482 125),(R (R Z2620 u55 55) u59 59),Z3858⟩⟩,⟨⟨⟨Z277,Z4074,Z277,Z277⟩,(R u18 Z1087 18),(R u98 Z1840 98),(R u125 Z2955 125)⟩,⟨Z471,Z1228,Z2093,Z3434⟩,⟨(R u15 Z634 15),Z1395,Z2276,Z3683⟩,⟨Z935,Z1527,Z2664,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3935,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z972 18),Z1646,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z330,Z4129,Z330,Z330⟩,(R (R Z1153 u31 31) u55 55),Z1905,(R Z3094 u59 59)⟩,⟨(R u15 Z524 15),Z1273,(R u98 Z2154 98),Z3517⟩,⟨Z721,Z1426,(R u112 Z2370 112),Z3745⟩⟩,⟨⟨⟨Z185,(R (R Z3960 u62 62) u126 126),Z185,Z185⟩,Z1021,Z1763,(R (R Z2779 u50 50) u62 62)⟩,⟨⟨Z384,(R (R Z4166 u62 62) u126 126),Z384,Z384⟩,Z1187,(R Z1984 u55 55),(R u127 (R u125 Z3166 125) 127)⟩,⟨(R Z563 u79 79),(R u82 Z1322 82),(R (R Z2217 u111 111) u123 123),Z3575⟩,⟨(R u15 Z780 15),Z1446,Z2499,Z3810⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4050,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1064,(R Z1794 u97 97),Z2920⟩,⟨(R u65 Z434 65),Z1213,Z2064,Z3331⟩,⟨Z616,(R (R Z1367 u31 31) u59 59),(R u112 Z2255 112),Z3632⟩,⟨(R Z824 u79 79),(R u125 Z1493 125),Z2636,Z3868⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4103,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1107 82),Z1854,(R Z2962 u123 123)⟩,⟨Z489,Z1235,Z2103,Z3458⟩,⟨Z654,Z1400,(R Z2300 u61 61),Z3696⟩,⟨(R Z940 u17 17),Z1534,Z2679,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3915,(R u65 Z24 65),(R u65 Z24 65)⟩,Z951,Z1606,Z2691⟩,⟨⟨(R u15 Z302 15),Z4111,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u82 Z1115 82),(R Z1877 u33 33),(R (R Z2991 u50 50) u62 62)⟩,⟨(R Z510 u66 66),Z1248,(R Z2115 u97 97),Z3465⟩,⟨(R Z670 u79 79),Z1406,(R u125 Z2319 125),Z3719⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3944,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z985 18),(R (R Z1656 u95 95) u128 128),(R u125 Z2735 125)⟩,⟨⟨Z345,Z4154,Z345,Z345⟩,Z1161,(R u40 (R u34 Z1917 34) 40),Z3113⟩,⟨Z536,(R Z1285 u81 81),(R u98 Z2163 98),Z3539⟩,⟨(R u15 Z729 15),Z1433,(R u63 Z2399 63),Z3773⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4034,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1037,(R Z1769 u33 33),(R (R Z2804 u114 114) u126 126)⟩,⟨(R Z402 u104 104),Z1192,(R (R (R Z2008 u104 104) u111 111) u119 119),(R u63 Z3271 63)⟩,⟨Z587,(R u82 Z1331 82),Z2226,Z3594⟩,⟨Z789,Z1464,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3826⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4060,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1074 u81 81),(R u34 Z1801 34),(R (R Z2935 u59 59) u61 61)⟩,⟨(R u65 Z447 65),Z1218,Z2074,Z3341⟩,⟨(R u15 Z621 15),(R Z1388 u95 95),(R u112 Z2262 112),Z3641⟩,⟨(R u82 Z910 82),Z1503,(R (R Z2645 u119 119) u123 123),Z3883⟩⟩⟩,⟨⟨⟨⟨Z88,Z3923,Z88,Z88⟩,Z962,(R Z1627 u31 31),(R Z2696 u114 114)⟩,⟨⟨Z310,Z4118,Z310,Z310⟩,Z1126,Z1892,(R (R Z3012 u114 114) u126 126)⟩,⟨Z515,(R Z1259 u17 17),(R u34 Z2126 34),Z3491⟩,⟨Z692,Z1412,Z2338,Z3733⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3950,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1000 82),(R u98 Z1736 98),Z2745⟩,⟨⟨(R Z351 u79 79),Z4158,(R Z351 u79 79),(R Z351 u79 79)⟩,(R Z1178 u119 119),(R u98 Z1948 98),(R (R Z3120 u123 123) u128 128)⟩,⟨Z547,(R u18 Z1293 18),(R Z2193 u59 59),Z3546⟩,⟨(R (R u15 Z747 15) u31 31),Z1439,(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),Z3787⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4040,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1044 u17 17),Z1779,Z2898⟩,⟨Z406,Z1200,(R u40 Z2015 40),Z3319⟩,⟨Z598,Z1341,Z2233,Z3603⟩,⟨Z817,(R (R Z1473 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3848⟩⟩,⟨⟨⟨Z262,Z4067,Z262,Z262⟩,(R u18 Z1081 18),(R u98 Z1828 98),(R u125 Z2945 125)⟩,⟨Z455,Z1225,Z2083,Z3405⟩,⟨(R u15 Z631 15),(R (R Z1392 u95 95) u123 123),(R u112 Z2268 112),Z3651⟩,⟨Z924,(R Z1522 u62 62),Z2654,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3929,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z967 u81 81),(R Z1631 u31 31),Z2707⟩,⟨⟨(R u15 Z318 15),(R (R Z4123 u62 62) u126 126),(R u15 Z318 15),(R u15 Z318 15)⟩,Z1135,(R Z1901 u97 97),Z3087⟩,⟨(R u15 Z519 15),Z1265,(R u98 Z2148 98),Z3498⟩,⟨Z718,Z1423,(R u112 Z2357 112),Z3739⟩⟩,⟨⟨⟨Z158,Z3957,Z158,Z158⟩,(R u82 Z1010 82),Z1751,Z2756⟩,⟨⟨(R u40 Z366 40),Z4163,(R u40 Z366 40),(R u40 Z366 40)⟩,Z1182,Z1958,(R u127 (R u125 Z3163 125) 127)⟩,⟨(R Z559 u79 79),(R u18 Z1306 18),Z2200,Z3560⟩,⟨Z777,Z1443,(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),Z3800⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4047,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1052,Z1791,(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨(R u1 Z421 1),Z1210,(R u40 Z2027 40),Z3325⟩,⟨Z612,(R (R Z1363 u31 31) u59 59),Z2252,Z3618⟩,⟨(R u112 Z821 112),(R u125 Z1483 125),Z2623,Z3860⟩⟩,⟨⟨⟨Z281,Z4075,Z281,Z281⟩,(R u18 Z1089 18),(R u98 Z1841 98),(R u125 Z2956 125)⟩,⟨Z472,Z1229,Z2094,Z3439⟩,⟨Z643,Z1397,Z2294,Z3684⟩,⟨Z936,Z1528,(R Z2671 u50 50),Z3902⟩⟩⟩,⟨⟨⟨⟨Z113,Z3936,Z113,Z113⟩,(R u18 Z973 18),Z1649,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z332,Z4130,Z332,Z332⟩,(R (R Z1154 u31 31) u55 55),(R u40 (R u34 Z1906 34) 40),(R Z3095 u59 59)⟩,⟨(R u15 Z525 15),Z1274,(R u98 Z2157 98),Z3521⟩,⟨Z722,Z1427,(R Z2380 u126 126),Z3747⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4017,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1023,Z1764,Z2782⟩,⟨⟨Z385,(R (R Z4167 u62 62) u126 126),Z385,Z385⟩,Z1188,Z1997,(R (R u125 Z3175 125) u126 126)⟩,⟨(R Z564 u79 79),(R u82 Z1323 82),(R (R Z2219 u111 111) u123 123),Z3577⟩,⟨(R u15 Z782 15),Z1447,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3813⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4053,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1065,(R Z1795 u97 97),Z2922⟩,⟨(R u65 Z440 65),Z1214,Z2065,Z3333⟩,⟨Z617,Z1369,(R u112 Z2256 112),Z3633⟩,⟨(R u18 Z890 18),(R Z1494 u95 95),(R (R Z2641 u119 119) u123 123),Z3875⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4104,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1108 82),Z1866,Z2965⟩,⟨Z491,Z1236,Z2106,Z3460⟩,⟨Z663,Z1401,(R Z2302 u61 61),Z3697⟩,⟨(R Z941 u17 17),Z1538,Z2680,Z3908⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
