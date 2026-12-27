import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2573325 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 136349911810076) (lf 141838208024582) (lf 141838208024582)) (lf 15906218155) (lf 1695823) (lf 1099011914909499570)) (node (node (lf 11745239183) (lf 133055537627226) (lf 11745239183) (lf 11745239183)) (lf 102816619585683) (lf 16443416725) (lf 8658067521)) (node (lf 10330573028832560988168) (lf 846779546229620890) (lf 1576312102422495310) (lf 3473729)) (node (lf 56628540203047) (lf 118210990497927) (lf 1941613) (lf 3473779))) (node (node (node (lf 11208351879) (lf 113261912113206) (lf 11208351879) (lf 11208351879)) (lf 11879702699) (lf 62127843434573) (lf 139104664576213)) (node (node (lf 1543675923) (lf 136355146301546) (lf 1543675923) (lf 1543675923)) (lf 7852171285) (lf 66526426882073) (lf 3547567)) (node (lf 14698127515) (lf 95509714816837451367415836) (lf 1612345848116068390) (lf 3490127)) (node (lf 1035927981128999046) (lf 99135754527527676485877768) (lf 1080994218401956012) (lf 3375485))) (node (node (node (lf 2885804043) (lf 133053390143546) (lf 2885804043) (lf 2885804043)) (lf 62126769446953) (lf 63227757764691) (lf 13872528070710125068344)) (node (lf 29139004497941) (lf 100617327796375) (lf 12765570287955624935450) (lf 3260709)) (node (lf 10478164998020038606868) (lf 9298023808193998979228) (lf 66528037642313) (lf 3342687)) (node (lf 1044931881915957384) (lf 58829174300683) (lf 62129722695761) (lf 105562780467216))) (node (node (node (lf 774704907479523466) (lf 126457662455886) (lf 774704907479523466) (lf 774704907479523466)) (lf 1466419) (lf 1089988771796639890) (lf 14020088509751603462204)) (node (lf 100615582834823) (lf 66524816023577) (lf 68725718491165) (lf 3408183)) (node (lf 1253521) (lf 630857) (lf 1925227) (lf 3457387)) (node (lf 129205167055019) (lf 5436448843) (lf 64329148555347) (lf 1245208)))) (node (node (node (node (lf 9799024774) (lf 105564793733166) (lf 9799024774) (lf 9799024774)) (lf 15906349229) (lf 52232104534031) (lf 66528306159701)) (node (node (lf 11745222791) (lf 1917034) (lf 11745222791) (lf 11745222791)) (lf 837769598330101906) (lf 12617996333166656897046) (lf 3162371)) (node (lf 972861642219094152) (lf 35738222026797) (lf 194621209362531) (lf 3195205)) (node (lf 10847144912192706764806) (lf 1035945575865450695) (lf 68726792478797) (lf 3277173))) (node (node (node (lf 13356032135) (lf 128655075131446) (lf 13356032135) (lf 13356032135)) (lf 11745419407) (lf 62127843385361) (lf 1135043461982863540)) (node (node (lf 3422773267) (lf 138554572243056) (lf 3422773267) (lf 3422773267)) (lf 16443220149) (lf 136903762043081) (lf 3490065)) (node (lf 12550627475) (lf 139101174472891) (lf 15638257863) (lf 3408215)) (node (lf 3825541159) (lf 14564335817) (lf 1974503) (lf 3539325))) (node (node (node (lf 9597722763) (lf 117660629778496) (lf 9597722763) (lf 9597722763)) (lf 106114751783081) (lf 63227757748243) (lf 16712106216)) (node (lf 1237015) (lf 12282282134) (lf 121510733439131) (lf 3162411)) (node (lf 121508719730843) (lf 4228341815) (lf 136905372803303) (lf 3342691)) (node (lf 58827831877675) (lf 113813212455051) (lf 13577380161132188991536) (lf 126453501706256))) (node (node (node (lf 43431850270731) (lf 136353267253326) (lf 43431850270731) (lf 43431850270731)) (lf 63225475784723) (lf 6241820755) (lf 139104127525053)) (node (lf 14429642899) (lf 11584834534455804051498) (lf 121510733389981) (lf 3522871)) (node (lf 12953264273) (lf 1745101) (lf 58830516477995) (lf 3244397)) (node (lf 1053937981860438154) (lf 7315529805) (lf 1666395641519816786) (lf 136349643374616)))) (node (node (node (node (lf 4764852231) (lf 1425454) (lf 4764852231) (lf 4764852231)) (lf 26941189349391) (lf 12322848423588720590862) (lf 68727597867093)) (node (node (lf 1187857) (lf 2064508) (lf 1187857) (lf 1187857)) (lf 1089973376620322962) (lf 119311441748119) (lf 3285391)) (node (lf 32437539397643) (lf 68723570860085) (lf 16242229475) (lf 3211591)) (node (lf 127005875314855) (lf 1646665) (lf 13429788191944845393964) (lf 3375481))) (node (node (node (lf 40133852274697) (lf 138550679928886) (lf 40133852274697) (lf 40133852274697)) (lf 26941189365777) (lf 114912858284177) (lf 2039929)) (node (lf 14161191059) (lf 34638441930803) (lf 136903761928345) (lf 3522841)) (node (lf 14698373275) (lf 139100906021037) (lf 15503777959) (lf 3539287)) (node (lf 7046897705) (lf 14564270217) (lf 1925327) (lf 3441023))) (node (node (node (lf 11476885643) (lf 128655746220096) (lf 11476885643) (lf 11476885643)) (lf 132504104607917) (lf 133605092925651) (lf 136905574121688)) (node (lf 47830433718279) (lf 35737953558569) (lf 990912328639266970) (lf 3408175)) (node (lf 1269911) (lf 35738222010417) (lf 136905372803273) (lf 3457383)) (node (lf 58827831861259) (lf 120410416439435) (lf 16175177937) (lf 136349106503696))) (node (node (node (lf 43433863536651) (lf 126458199326806) (lf 43433863536651) (lf 43433863536651)) (lf 63225878437907) (lf 14564368595) (lf 139104060407996)) (node (lf 14429905047) (lf 103916399648939) (lf 1135028616763703500) (lf 3473723)) (node (lf 1482921) (lf 56630151028807) (lf 1630361895557480490) (lf 3408241)) (node (lf 4094009387) (lf 14832738507) (lf 134706483716307) (lf 105563585773596)))) (node (node (node (node (lf 10134560903) (lf 133052584837166) (lf 10134560903) (lf 10134560903)) (lf 11142112670088899641358) (lf 13893197967) (lf 13724936103172250435636)) (node (node (lf 10035389090457605750796) (lf 136354877866086) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 4094107701) (lf 118761685926038) (lf 3416479)) (node (lf 50031738707979) (lf 68723839311917) (lf 57731273482279) (lf 3359055)) (node (lf 127005875298439) (lf 5973352521) (lf 139104127639725) (lf 3473785))) (node (node (node (lf 900812294652502150) (lf 1523770) (lf 900812294652502150) (lf 900812294652502150)) (lf 62125695688721) (lf 941365585509941392) (lf 70926621024345)) (node (lf 12013756563) (lf 11437260579666835947558) (lf 51133398278219) (lf 3490077)) (node (lf 1286173) (lf 139101174472861) (lf 62129454243913) (lf 3473755)) (node (lf 15637749927) (lf 50033081294923) (lf 1695919) (lf 83572547584016))) (node (node (node (lf 15944059559947) (lf 138551351017536) (lf 15944059559947) (lf 15944059559947)) (lf 132503030800529) (lf 133605092909203) (lf 14020102025498824900700)) (node (lf 118207768879251) (lf 66524279136281) (lf 120410617757850) (lf 3522863)) (node (lf 10335993998) (lf 11806492703664705568816) (lf 1117024664621465800) (lf 3342697)) (node (lf 102816082665643) (lf 1053955576194228362) (lf 16174948529) (lf 102264782405656))) (node (node (node (lf 113809185431691) (lf 1785946) (lf 113809185431691) (lf 113809185431691)) (lf 100617462112403) (lf 16443449557) (lf 778303)) (node (lf 31337759301641) (lf 846779546229620890) (lf 1135028616360984732) (lf 3350935)) (node (lf 30239724216359) (lf 12027664488512367419398) (lf 15772442827) (lf 3539313)) (node (lf 7315234829) (lf 14027432077) (lf 134156727894226) (lf 1277980))))) (node (node (node (node (node (lf 1138823) (lf 138548935098396) (lf 1138823) (lf 1138823)) (lf 12685025453) (lf 52232238784587) (lf 133605831098546)) (node (node (lf 13892722831) (lf 136354072559706) (lf 13892722831) (lf 13892722831)) (lf 133603213631667) (lf 1761367) (lf 8658034801)) (node (lf 10330573028832560971784) (lf 102816283967642) (lf 1859683) (lf 3522881)) (node (lf 56628003266567) (lf 127008023109831) (lf 68727060930667) (lf 3506547))) (node (node (node (lf 13355835527) (lf 119858981978166) (lf 13355835527) (lf 13355835527)) (lf 11879702695) (lf 62127843434569) (lf 139104664576181)) (node (node (lf 5570207763) (lf 138554169589866) (lf 5570207763) (lf 5570207763)) (lf 12685058227) (lf 12691900403601361141784) (lf 3383707)) (node (lf 102814874558611) (lf 106115557187765) (lf 1612345298024710182) (lf 3539279)) (node (lf 1035927981531652230) (lf 14027399367) (lf 1135037413930401964) (lf 3391869))) (node (node (node (lf 5033287691) (lf 136351925076026) (lf 5033287691) (lf 5033287691)) (lf 62126769446929) (lf 63228026200147) (lf 13872528070709319761976)) (node (lf 46731190542357) (lf 100617260679318) (lf 12765561280206010400794) (lf 3309861)) (node (lf 10478164998020038606860) (lf 4362592315) (lf 66528037642281) (lf 3514795)) (node (lf 1400875) (lf 58829979607051) (lf 62129722695729) (lf 113259361976336))) (node (node (node (lf 918828892453732493) (lf 128656685744206) (lf 918828892453732493) (lf 918828892453732493)) (lf 32439284441139) (lf 1089990970819895442) (lf 139104664527069)) (node (lf 118207768879239) (lf 66524279021593) (lf 139103053766869) (lf 3424567)) (node (lf 1581209) (lf 178126521466952) (lf 59930565173323) (lf 3506539)) (node (lf 129205167022219) (lf 6241755211) (lf 64329148555315) (lf 126454038577176)))) (node (node (node (node (lf 1105927) (lf 113261375242286) (lf 1105927) (lf 1105927)) (lf 15906218125) (lf 52232104501263) (lf 66528306159669)) (node (node (lf 13892706439) (lf 1966192) (lf 13892706439) (lf 13892706439)) (lf 1089973376620331187) (lf 12617996333166656798742) (lf 3187075)) (node (lf 1269787) (lf 35738222026781) (lf 194621209395299) (lf 3227973)) (node (lf 100617059377319) (lf 963883583378350214) (lf 68726792478765) (lf 3309941))) (node (node (node (lf 7305658333200028598407) (lf 131953610063926) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 792729753094504590) (lf 132505178595533) (lf 1117027414004367540)) (node (node (lf 5570256915) (lf 136355683172466) (lf 5570256915) (lf 5570256915)) (lf 16443154581) (lf 119311441666201) (lf 3522833)) (node (lf 14698111123) (lf 103916399665309) (lf 15638257831) (lf 3424599)) (node (lf 7046766631) (lf 15638077641) (lf 1974479) (lf 3359103))) (node (node (node (lf 11476770955) (lf 119859653066816) (lf 11476770955) (lf 11476770955)) (lf 97318524493969) (lf 63228026183699) (lf 16712106200)) (node (lf 30238247673875) (lf 100617260679318) (lf 121510733373595) (lf 3244331)) (node (lf 14832607389) (lf 4228341807) (lf 136904835915977) (lf 3359079)) (node (lf 32438747488267) (lf 129207314784459) (lf 13577380161132188794928) (lf 128652524994576))) (node (node (node (lf 25839664226311) (lf 138552290541646) (lf 25839664226311) (lf 25839664226311)) (lf 32439284424723) (lf 7852433491) (lf 139104597410012)) (node (lf 118209782145171) (lf 11584834534455804051482) (lf 139103053766813) (lf 3359035)) (node (lf 105563586494608) (lf 14228750536) (lf 1630362445917470794) (lf 3342701)) (node (lf 1053944578930204810) (lf 7315628109) (lf 1666395641519816754) (lf 138548666662936)))) (node (node (node (node (lf 2617434119) (lf 126455514972206) (lf 2617434119) (lf 2617434119)) (lf 34637770743847) (lf 12322848423038629232654) (lf 68727597867061)) (node (node (lf 26939175854093) (lf 128658296356966) (lf 26939175854093) (lf 26939175854093)) (lf 1482805) (lf 119311441649815) (lf 3293443)) (node (lf 50029725442059) (lf 33539064438813) (lf 16242262243) (lf 3375433)) (node (lf 127004935774343) (lf 5436416071) (lf 13429788193594314162220) (lf 3408249))) (node (node (node (lf 92918464454791) (lf 105565599039546) (lf 92918464454791) (lf 92918464454791)) (lf 35737416622121) (lf 132505178595473) (lf 70926621122665)) (node (lf 10403111059) (lf 31339772796967) (lf 977398781112287384) (lf 3277083)) (node (lf 120409073868947) (lf 139100906021021) (lf 1044962122311188646) (lf 3178841)) (node (lf 7046766601) (lf 15638012041) (lf 1925295) (lf 3473791))) (node (node (node (lf 13624369291) (lf 131954281152576) (lf 13624369291) (lf 13624369291)) (lf 132503030833297) (lf 133605361361107) (lf 2072701)) (node (lf 47832447000599) (lf 35737953558553) (lf 120960977617050) (lf 3440943)) (node (lf 1269903) (lf 96718788228421268288241712) (lf 136905372803241) (lf 3506535)) (node (lf 10994520702001000833034) (lf 129207314768011) (lf 16175177905) (lf 138548129792016))) (node (node (node (lf 43433863536647) (lf 128657222615126) (lf 43433863536647) (lf 43433863536647)) (lf 11289920813158069854226) (lf 14832804051) (lf 1139544861982818492)) (node (lf 118209782145159) (lf 103916399648923) (lf 995415378645057692) (lf 3506491)) (node (lf 1482925) (lf 56630687948871) (lf 15906726115) (lf 3441009)) (node (lf 7315234859) (lf 15906480331) (lf 134706483716275) (lf 113260167282716)))) (node (node (node (node (lf 11208302727) (lf 136351119769646) (lf 11208302727) (lf 11208302727)) (lf 11142112669538808283150) (lf 13893165199) (lf 139104933028083)) (node (node (lf 10035389090457605750792) (lf 138553901154406) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 3825639445) (lf 118761685827734) (lf 3449251)) (node (lf 10404368996933625331722) (lf 68723839311901) (lf 56631493189671) (lf 3408207)) (node (lf 819750800968704134) (lf 7047094345) (lf 139104396091597) (lf 3539321))) (node (node (node (lf 900812294652559497) (lf 126456320278586) (lf 900812294652559497) (lf 900812294652559497)) (lf 62126769446957) (lf 1080978823360118928) (lf 70926621024313)) (node (lf 14161240211) (lf 11437260579666835947542) (lf 50033349713947) (lf 3522845)) (node (lf 51131384569883) (lf 139100905906333) (lf 62129454243881) (lf 3490139)) (node (lf 11879653513) (lf 58829174317131) (lf 1080992568866095278) (lf 95667175669776))) (node (node (node (lf 24740957921293) (lf 117661569302606) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607889) (lf 133605361344659) (lf 14020102025498824900668)) (node (lf 10268893319) (lf 66524816023605) (lf 1810525) (lf 3162419)) (node (lf 1286297) (lf 11806492703664571351088) (lf 1080992019110232232) (lf 3359083)) (node (lf 102815948431499) (lf 1053962173263995018) (lf 132507057856689) (lf 105563317338136))) (node (node (node (lf 9731956871) (lf 126458467762266) (lf 9731956871) (lf 9731956871)) (lf 133602945179827) (lf 14564368533) (lf 210015311609918)) (node (lf 31337759285257) (lf 103366643826858) (lf 6376087639) (lf 3375425)) (node (lf 56628003282983) (lf 118211393167559) (lf 15772442795) (lf 3359091)) (node (lf 11879686315) (lf 15906611405) (lf 134156727894194) (lf 126454307012636))))) (node (node (node (node (node (lf 1204359) (lf 100067235512366) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 52232104534087) (lf 2007157)) (node (node (lf 11745222795) (lf 138553095848026) (lf 11745222795) (lf 11745222795)) (lf 133602945163411) (lf 47834326425623) (lf 8658034753)) (node (lf 14563877015) (lf 1548349) (lf 63229100089443) (lf 3547567)) (node (lf 56628540137479) (lf 118211393151111) (lf 62129722712141) (lf 3539315))) (node (node (node (lf 11208417415) (lf 1490998) (lf 11208417415) (lf 11208417415)) (lf 11745452199) (lf 62127843434513) (lf 139104933028053)) (node (node (lf 3422740499) (lf 133057014022256) (lf 3422740499) (lf 3422740499)) (lf 16443154611) (lf 136903762043093) (lf 3211535)) (node (lf 102814874558603) (lf 106115557187757) (lf 15638257891) (lf 3342675)) (node (lf 1384489) (lf 14564270279) (lf 1135039063399170220) (lf 3416479))) (node (node (node (lf 2885902347) (lf 138550948364346) (lf 2885902347) (lf 2885902347)) (lf 106114751783085) (lf 63227623530515) (lf 136905641238745)) (node (lf 954848893111279762) (lf 12282380454) (lf 12765570287405265141786) (lf 3326245)) (node (lf 12684861595) (lf 4362592311) (lf 13282196222757367775272) (lf 3162467)) (node (lf 32438747504683) (lf 12175256455500821782538) (lf 62129454063665) (lf 117657408552976))) (node (node (node (lf 1171471) (lf 131955220676686) (lf 1171471) (lf 1171471)) (lf 63225610018867) (lf 1089990970954113170) (lf 139104664527037)) (node (lf 118209782161559) (lf 1531963) (lf 121510733455517) (lf 3473719)) (node (lf 1581201) (lf 1679561) (lf 59930565173291) (lf 3539307)) (node (lf 837765199746654346) (lf 7315497035) (lf 64329148424243) (lf 128653061865496)))) (node (node (node (node (lf 1543626759) (lf 117659421818926) (lf 1543626759) (lf 1543626759)) (lf 1433647) (lf 12322848423588720623686) (lf 68727329415253)) (node (node (lf 13892968591) (lf 1982578) (lf 13892968591) (lf 13892968591)) (lf 1089971177462849682) (lf 12617996332616565440534) (lf 3195139)) (node (lf 32437539397651) (lf 68723839311931) (lf 133606435250403) (lf 3293509)) (node (lf 96218610196615) (lf 1035941177416278150) (lf 68727060930637) (lf 3342709))) (node (node (node (lf 1122313) (lf 133053121708086) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 114912858316945) (lf 1135041812513849524)) (node (node (lf 5570453523) (lf 138554706460786) (lf 5570453523) (lf 5570453523)) (lf 1098981675319574676) (lf 136903762043033) (lf 3424537)) (node (lf 12550627467) (lf 139100906021045) (lf 15504007367) (lf 3473751)) (node (lf 3825606697) (lf 14027399305) (lf 1974447) (lf 3383707))) (node (node (node (lf 11476787339) (lf 1572928) (lf 11476787339) (lf 11476787339)) (lf 132504104607919) (lf 12470404365078758055954) (lf 136905574121688)) (node (lf 47830433718291) (lf 35737953558581) (lf 120410684874907) (lf 3309867)) (node (lf 121508719730837) (lf 4228309039) (lf 136904835915945) (lf 3408231)) (node (lf 58827831894059) (lf 120410282221707) (lf 13577380161131920359472) (lf 131951059927056))) (node (node (node (lf 43431850270727) (lf 119861129461846) (lf 43431850270727) (lf 43431850270727)) (lf 63225878470707) (lf 7852466261) (lf 139104597409980)) (node (lf 12282159239) (lf 11584834534455803985946) (lf 139103053717661) (lf 3391803)) (node (lf 160532187676712) (lf 1630279) (lf 1630362445917470762) (lf 3285391)) (node (lf 1417261) (lf 7315496973) (lf 1666395641519685682) (lf 100066027552796)))) (node (node (node (node (lf 4764917767) (lf 128654538260526) (lf 4764917767) (lf 4764917767)) (lf 11142112670088899674150) (lf 14027448523) (lf 13724918087124272185396)) (node (node (lf 44531361898505) (lf 131956831289446) (lf 44531361898505) (lf 44531361898505)) (lf 3825639475) (lf 118211661586583) (lf 3326211)) (node (lf 50031738724379) (lf 68723570860061) (lf 1892455) (lf 3490121)) (node (lf 100617059360903) (lf 5973286983) (lf 139104396091627) (lf 3424633))) (node (node (node (lf 110512261243017) (lf 113262180548666) (lf 110512261243017) (lf 110512261243017)) (lf 35737416622097) (lf 132505178579089) (lf 70926621122649)) (node (lf 12013723795) (lf 34638441930791) (lf 1117012018828214424) (lf 3375389)) (node (lf 120409073868939) (lf 139101174472885) (lf 1908841) (lf 3359067)) (node (lf 11879653543) (lf 8560262142083443769480) (lf 1892559) (lf 3506559))) (node (node (node (lf 13624500363) (lf 133053792796736) (lf 13624500363) (lf 13624500363)) (lf 106114751733905) (lf 133605361377491) (lf 70926889492541)) (node (lf 47832446984211) (lf 66524816023607) (lf 120960977551514) (lf 3457327)) (node (lf 1237135) (lf 11806492703664705601592) (lf 132506789159081) (lf 3539303)) (node (lf 10994736874783114616842) (lf 1053962173398221003) (lf 16175145169) (lf 85772107743256))) (node (node (node (lf 9961593089371192508422) (lf 131955757547606) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 11289920815357093109778) (lf 16443416787) (lf 1056863)) (node (lf 7896026202252887867526) (lf 103916399583387) (lf 1135028616763703452) (lf 3522875)) (node (lf 12081004712) (lf 56630151012359) (lf 15906726059) (lf 3457393)) (node (lf 7315267629) (lf 14832771277) (lf 134706483585203) (lf 117658213859356)))) (node (node (node (node (lf 13355786375) (lf 102266795671606) (lf 13355786375) (lf 13355786375)) (lf 97318524510375) (lf 936862535504150670) (lf 136905641320661)) (node (node (lf 7674638247921714299016) (lf 131957099724906) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7852204085) (lf 118211594469526) (lf 3482023)) (node (lf 10537361547) (lf 68723570810909) (lf 1612345848116297798) (lf 3440975)) (node (lf 1035927981531660455) (lf 7047159881) (lf 139104396091565) (lf 3187075))) (node (node (node (lf 1138699) (lf 128655343566906) (lf 1138699) (lf 1138699)) (lf 62125695672337) (lf 1080978823360086160) (lf 13872528070710125199448)) (node (lf 14161436819) (lf 11437260579666835849238) (lf 12765570287955625001034) (lf 3178789)) (node (lf 51131384569869) (lf 7084401006900703232156) (lf 66527500755017) (lf 3539291)) (node (lf 15637815465) (lf 58829979639883) (lf 1974385) (lf 100065222246416))) (node (node (node (lf 95117487743115) (lf 119860592590926) (lf 95117487743115) (lf 95117487743115)) (lf 8855301943827497320616) (lf 1089990970954121427) (lf 14020102025498824769596)) (node (lf 12282175639) (lf 66524279119897) (lf 68725718605853) (lf 3277107)) (node (lf 1286289) (lf 12953559217) (lf 1117020816129196200) (lf 3391851)) (node (lf 129205167038635) (lf 1053962173398212746) (lf 1085497268139327664) (lf 113259898847256))) (node (node (node (lf 96216999387271) (lf 128657491050586) (lf 96216999387271) (lf 96216999387271)) (lf 102816485367955) (lf 16443482325) (lf 8658067577)) (node (lf 48932092846089) (lf 103366643826842) (lf 6376087631) (lf 3408193)) (node (lf 56628540153895) (lf 113812943986823) (lf 15772246187) (lf 3391859)) (node (lf 12684992683) (lf 14832738445) (lf 134156727763122) (lf 128653330300956))))) (node (node (node (node (node (lf 1204363) (lf 102266258800686) (lf 1204363) (lf 1204363)) (lf 12684992653) (lf 43435743043599) (lf 68727597867123)) (node (node (lf 13892706443) (lf 1884262) (lf 13892706443) (lf 13892706443)) (lf 133603213598867) (lf 12617996333166656897094) (lf 8657969217)) (node (lf 119307280507017) (lf 35738222026805) (lf 194620672491619) (lf 3178821)) (node (lf 10847144907794660253702) (lf 127008023044231) (lf 62129722712109) (lf 3178869))) (node (node (node (lf 13355901063) (lf 126456051843126) (lf 13355901063) (lf 13355901063)) (lf 11745452175) (lf 62127843418129) (lf 139104933028021)) (node (node (lf 5570224147) (lf 136355548954736) (lf 5570224147) (lf 5570224147)) (lf 12685058197) (lf 119311441764505) (lf 3375377)) (node (lf 120409073885339) (lf 106115557187741) (lf 128108608643271) (lf 3359063)) (node (lf 3288670247) (lf 15638012103) (lf 1974507) (lf 3473789))) (node (node (node (lf 5033385995) (lf 113262583201856) (lf 5033385995) (lf 5033385995)) (lf 97318524526737) (lf 63228026216531) (lf 136905574121688)) (node (lf 954862087519248530) (lf 12282380438) (lf 121510733439179) (lf 3162407)) (node (lf 14832345243) (lf 4362592303) (lf 13282196226605859799080) (lf 3309923)) (node (lf 58827026571307) (lf 120410416455883) (lf 13577380161132188991568) (lf 1179664))) (node (node (node (lf 25839664226315) (lf 133054732320846) (lf 25839664226315) (lf 25839664226315)) (lf 63225878454323) (lf 1744981) (lf 139104664395965)) (node (lf 12282159251) (lf 33539064487979) (lf 139103053766861) (lf 3506487)) (node (lf 12953297041) (lf 1745097) (lf 59930564976683) (lf 3178861)) (node (lf 1053944579064430763) (lf 6241787981) (lf 63228563054643) (lf 131951596797976)))) (node (node (node (node (lf 2617368583) (lf 119858445107246) (lf 2617368583) (lf 2617368583)) (lf 26941189349415) (lf 12322848423588720623630) (lf 68727329415221)) (node (node (lf 7600842263877932630150) (lf 2031736) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1089973376486105234) (lf 119311441748167) (lf 3260675)) (node (lf 50029725442067) (lf 33539064504349) (lf 15705358563) (lf 3342661)) (node (lf 100616656707719) (lf 1035945575462789254) (lf 68727060930605) (lf 3252619))) (node (node (node (lf 13745036271623) (lf 136351656640566) (lf 13745036271623) (lf 13745036271623)) (lf 35737416622125) (lf 132505178595529) (lf 1135043461982617780)) (node (node (lf 10403094675) (lf 138555109113976) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 136903762026649) (lf 3490073)) (node (lf 14698111115) (lf 103916399599773) (lf 15504007335) (lf 3490135)) (node (lf 7046832169) (lf 15638143177) (lf 1925351) (lf 3408255))) (node (node (node (lf 13624270987) (lf 126456722931776) (lf 13624270987) (lf 13624270987)) (lf 106114751766673) (lf 120410953392339) (lf 16712007896)) (node (lf 30238247673863) (lf 31339772813337) (lf 120960977617098) (lf 3359023)) (node (lf 8117414155484147122316) (lf 1581121) (lf 128108608430249) (lf 3424615)) (node (lf 58827026554891) (lf 129207314800843) (lf 16175177961) (lf 133050571571216))) (node (node (node (lf 43433863553039) (lf 1753174) (lf 43433863553039) (lf 43433863553039)) (lf 63225610002451) (lf 7852499029) (lf 139104597278908)) (node (lf 14429642887) (lf 11584834533905444192282) (lf 139103053652125) (lf 3440955)) (node (lf 1417385) (lf 47834058006599) (lf 1630362445917274154) (lf 3375473)) (node (lf 3288703019) (lf 14027432139) (lf 1666395090623021106) (lf 102265050841116)))) (node (node (node (node (lf 9597689991) (lf 131953073193006) (lf 9597689991) (lf 9597689991)) (lf 11142112670088899674126) (lf 113813078204559) (lf 13724936101522781667380)) (node (node (lf 44533509398543) (lf 133056342933606) (lf 44533509398543) (lf 44533509398543)) (lf 4094074931) (lf 118761685926086) (lf 3350935)) (node (lf 50031738707987) (lf 68723839311925) (lf 57731273482311) (lf 3342667)) (node (lf 127005875364007) (lf 7047028807) (lf 139104127639757) (lf 3449251))) (node (node (node (lf 900803498022609030) (lf 119859250413626) (lf 900803498022609030) (lf 900803498022609030)) (lf 62126769446959) (lf 132505178546321) (lf 66528306077785)) (node (lf 14161207443) (lf 30239992635415) (lf 1794139) (lf 3391773)) (node (lf 8043618171440365453450) (lf 139101174472877) (lf 66528037642343) (lf 3391835)) (node (lf 11342766217) (lf 1663051) (lf 1892527) (lf 3539327))) (node (node (node (lf 7453250302387237781643) (lf 136352327729216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132504104607913) (lf 120410953375891) (lf 68727329366077)) (node (lf 47832446984199) (lf 31339772715033) (lf 990912328639266970) (lf 3506479)) (node (lf 10403111055) (lf 11806492703664705601584) (lf 136904835670185) (lf 3211625)) (node (lf 10994736881380184383498) (lf 981897982156300426) (lf 16175145137) (lf 100065759117336))) (node (node (node (lf 9731956875) (lf 138552827412566) (lf 9731956875) (lf 9731956875)) (lf 102816619602099) (lf 14832836821) (lf 1056831)) (node (lf 31337759301653) (lf 102816351084699) (lf 1135028616763637916) (lf 3277117)) (node (lf 1368103) (lf 56630687883271) (lf 130307900137643) (lf 3482023)) (node (lf 7315365933) (lf 15906513101) (lf 133605898215603) (lf 119857237147676)))) (node (node (node (node (lf 10134610055) (lf 105565330604086) (lf 10134610055) (lf 10134610055)) (lf 97318524510351) (lf 1712209) (lf 136905641320629)) (node (node (lf 1204243) (lf 133056611369066) (lf 1204243) (lf 1204243)) (lf 7852236853) (lf 1777753) (lf 3514795)) (node (lf 12550643867) (lf 68723570745373) (lf 1612345848116297766) (lf 3457359)) (node (lf 1035923583082487942) (lf 7047028745) (lf 1135039063399415980) (lf 3219847))) (node (node (node (lf 1812062219) (lf 131953878499386) (lf 1812062219) (lf 1812062219)) (lf 35737416572945) (lf 1728595) (lf 13872528070710125199416)) (node (lf 15944596496403) (lf 11437260579116744491030) (lf 12765570287955625000986) (lf 3227941)) (node (lf 10478020865789331144716) (lf 9298010295745849426076) (lf 66527500754985) (lf 3318163)) (node (lf 15637749897) (lf 50033081278475) (lf 70926084186217) (lf 102264245534736))) (node (node (node (lf 95118293049483) (lf 1687630) (lf 95118293049483) (lf 95118293049483)) (lf 8855234388183685070992) (lf 981902380739747986) (lf 14020102025498287898684)) (node (lf 14429659287) (lf 66524816023593) (lf 68725718556701) (lf 3359031)) (node (lf 1581213) (lf 12953551024) (lf 1117024664621220008) (lf 3441003)) (node (lf 102816082649227) (lf 1679437) (lf 1990771) (lf 117657945423896))) (node (node (node (lf 113809185431687) (lf 131956025983066) (lf 113809185431687) (lf 113809185431687)) (lf 133603213615283) (lf 14832803989) (lf 8658067569)) (node (lf 10330573028832560988180) (lf 103366643761306) (lf 6376054863) (lf 3440961)) (node (lf 30239724199943) (lf 127008023060679) (lf 1062978719843958954) (lf 3424627)) (node (lf 11611234445) (lf 8707854109071898132620) (lf 1099011914909499570) (lf 131951865233436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2042458c455092d 0x2022459c7c70472 0x1f0245ac2390486 0x1eee45a87bb046e) (w 0x1d2a45ac3a906d5 0x1e5c36948b78f5a 0x223a45dc74f1173 0x1bea45ec8870a6e)) (q (w 0x2cc17e48bf8f5a 0x1c0e35087029183 0x1bfc461c7970f29 0x1e543cb8772918b) (w 0x231e1d484b48f2b 0x1b3a464c4ab06d5 0xd1440248cb8f5a 0x14dc31e4805868e))) (q (q (w 0x233e3da867a919b 0x234635187ab0cf5 0x1eb43c848d38f22 0x235e45b879091ab) (w 0x1b0a46cc7ad0dd5 0xd8c0b6870d0e7e 0x2376469864091b7 0x148c46fc69d0ea1)) (q (w 0x238e46988cc91c3 0x1b7a367c8bf0d9d 0x1eb43b748d591aa 0x1734473c7ab11cb) (w 0xdaa474c5370cf6 0x1da2475c42d0862 0x5b42c886bf0f1e 0x1aa63a186a891db)))) (q (q (q (w 0xb1a477c1810429 0x232c3b748f18506 0x23d614182fa91e7 0x202247bc23706b1) (w 0x38c24d48f98696 0x21bc27d887881c7 0x23f60e6821691f7 0x201e1a38343100d)) (q (w 0x1b6a47fc2870011 0x5b413986bd0f3a 0x1b6e078815884e7 0xd4a480c2d50571) (w 0x6c01c4903861a 0xe8c1d4849a920b 0x1d2e472874a920f 0x24260fe82010cd9))) (q (q (w 0x193a485c8d90df5 0x186c2fe490d895a 0x24462a88646921f 0xd5a489c6a30f41) (w 0x1ddc38f49158686 0x19ec20887b30e3f 0x1c863a18720922f 0x1a6c37149198dae)) (q (w 0x1e8c3d286fc9237 0x1cd248fc357123b 0x1a7c37947358f5a 0x24863d286ec8d3f) (w 0x224234fc69f0e75 0x1cd43d049238d02 0x1ec63d8867a924b 0x249e27383c709a9))))) (q (q (q (q (w 0x1b52253c4a71191 0x21c42f48c98d3a 0x13fc43749298012 0x1e82496c9291257) (w 0x234408492f9196 0xf4402b493190be 0x22499c85f0012 0x1b7a49ac12b025e)) (q (w 0x231432049378f5a 0x24ee49b86fa9273 0x1e5c395493d857a 0x1c9e3d687268e57) (w 0x1eca49fc8d10df5 0x1b5633d86d50eee 0x1a8436c49418432 0x250e395871c8db3))) (q (q (w 0x1e8a4a2c4e706d5 0x12b432549478f4a 0x252e0dc81749293 0x1bec35186eb05d5) (w 0x213416a888e929b 0x5d24a8c825129f 0x1a4436e4953848a 0xd8a13ac6c104ea)) (q (w 0x1a5c36246918e0e 0x186c325469782da 0x1b7612489528d8b 0xc941af81fb05f5) (w 0x193c30f894a92a7 0xca417e494b8c96 0x255e098815892ab 0x20444acc1df0011)))) (q (q (q (w 0x2576043800892b7 0x257e09681290011 0x4b44b0c08502b1 0x20261a6880892c7) (w 0x21344b2c3451049 0x25a6046815892cf 0x1b824b5c24d06bd 0xafc175896d9242)) (q (w 0x25c630d85fa92df 0x1c624b9c26105f9 0x1e9439b49758f5a 0x215a4bbc7290e6f) (w 0x191a4bcc6810cfa 0x1a1c42b497b8c36 0x19f4447497d8d06 0x2606341888e92ff))) (q (q (w 0x260e4268685111d 0x14844c2c8df0e59 0x217a4c4c48b130f 0x22e4371498b8b72) (w 0x11fc0a680c69173 0xf44267414d854e 0x2636223887a854f 0xc2c401498f912e)) (q (w 0x22fc3d54991861a 0xc6c3d5c67b06ae 0x20ec18587fa917f 0x212c22388549327) (w 0x1ff418d88a290ab 0x265e29b8520932b 0x1ed24ccc5051111 0x260444547b58e86)))))) (q (q (q (q (q (w 0xc8c13b82fa9303 0x267614082c69337 0x21e24cfc69d0ee9 0x26863fc889109ba) (w 0x1d6a4d1c6070c81 0x73417649a58f5a 0x8d41ac49a7862a 0xedc21f84d89353)) (q (w 0x26b63cb877e9357 0x23943ad49af8dde 0x1eb63d6877a8eb7 0xaa4d8c6a10f09) (w 0x60443d49b3870a 0x1eb43b749b59046 0x26e6227836a936f 0x26ee3be87a50dc1))) (q (q (w 0x190a3bdc9130ef5 0x1d6c2b749138f22 0x3a4004475b8b96 0x1e4a4dfc0ef137b) (w 0x25341aa4793928e 0x86c45c82b8929b 0x270633c826d039a 0xc0c4e1c1fd03d1)) (q (w 0x13f443c49c585fa 0x1e7434449c790be 0x5b400086bd1393 0x27360e381cf1397) (w 0xae24e7c7a50ef9 0x73410d49d191aa 0x58c16c87e093a7 0x17ac4dd82be93ab)))) (q (q (q (w 0x1e943a649d78cf2 0x17bc29189d98efa 0x223c4ea895093b7 0x1b3c1ab49d5855e) (w 0x1a2400049dd842e 0x24843a646898d16 0x277e4a387708d17 0xafa4f0c6050cb5)) (q (w 0x278e13682e912da 0x235615e88d50c85 0x1bb44f2c7a50da1 0x27a60a584f893cf) (w 0x1fa616982d50fd1 0xd54485c90b05d9 0x26cc1d6803a93d7 0xcfc1af403b833a))) (q (q (w 0x5bc0b88257033b 0x210c0e6881a93db 0x27be09884d29037 0x27c63fc815f1099) (w 0xdaa4f9c1810579 0x9b4177442f885e 0x60410d49f58cf2 0x1a8635086f493ef)) (q (w 0x148a37ac6070cb9 0x23643d049f98302 0x27f634e86e493f7 0x27fe13683031071) (w 0x26ec2f64a0184c2 0xb541ac49bb8572 0x281629b86429407 0x1c0238cc8e50e31))))) (q (q (q (q (w 0x181433548e58d3a 0x19d4185894c940f 0x6ec4d9494d8cf2 0x22f42e449b3836a) (w 0x1dd647287749413 0xc1433748e586b2 0x25b415c4a0b8c0a 0x25162718944941b)) (q (w 0x24ac42f4a0f899e 0x27de33c89f69423 0x24ee1aa893b0575 0x19ba4e0c1811381) (w 0x27943be4a13854a 0x17a42c08a068efb 0x285609984d2940f 0x1bc43bbc7770ec1))) (q (q (w 0x19aa50cc571142f 0x1d4250dc6710552 0x148c15c89fd93fa 0xaa43154a1d8cf2) (w 0x27d250fc6710cd6 0x6040e685230d16 0x9b41754a218a0a 0x28960e6856e9447)) (q (w 0x7342b78a1705d9 0x289e3d2875c942f 0x19c2514c47508c1 0x1e5c3af4a2b8b02) (w 0x17a42b5877f8efe 0x28be35082e8945b 0x1d72479c8f3042d 0x4c418149e593ca)))) (q (q (q (w 0x100404589289463 0xae251ac9c71467 0x4a441c4a378302 0x28ee23e86709473) (w 0x19ba51ec0d30fc1 0x8d43e64a3f8652 0x83411b8817902e 0x205e3dd88169483)) (q (w 0x197a502c6751409 0x14d43234a438b06 0x291e16c8856948b 0x2926045802502b1) (w 0x1d3c2b884050a45 0x1b4c34c869b0eba 0x14140e6821b0da2 0x115426c44058cf2))) (q (q (w 0x292e2c185ca8ebb 0x1fc23a7c7970e9d 0xa424e4a4d862a 0x11dc1b54a4f804a) (w 0x84014841c94a3 0x1ba44d885ee94a7 0x17ba4d8c2bf0a0a 0xfc42694a558efa)) (q (w 0x2966095815894af 0x85428f85650b91 0x11e41d8836a8acb 0x29761c2849c94b7) (w 0xdac52fc47709a5 0x22e645c821494c3 0x14642b64a63857a 0x1b443b085c9042a))))))) (q (q (q (q (q (q (w 0x1a8c34c869d0ede 0xbb437586ed0de2 0x19e433a83150b06 0x7f41154519839a) (w 0x1bae13083028d33 0x1d86427850510a1 0xaf2503ca070ad5 0x191a532c52113fa)) (q (w 0x29a629a8a678c0a 0x1dbc3d085c90cb2 0x14d43274a6b8cea 0x1b4c3a8856494db) (w 0x1a8c34d869d0ede 0xaf436f86e30dca 0x19e433a82d90a6e 0x1ddc2b745658302))) (q (q (w 0x44e487068d37 0xc4017869d86c6 0x3fc08080c3017e 0x16dc2d9850e8203) (w 0x98c13589ca8d47 0x199c154862e8dbf 0x1c1e28185fa8dc7 0x19223a8c2830595)) (q (w 0xa0c18149c98a6a 0x5c40cf82c494df 0x29ce19282fe94e3 0x219253ac4790cd5) (w 0xafa53bc87509fe 0x22e60c086791172 0x19d42c184dd0cbd 0x199c154834094f3)))) (q (q (q (w 0xe2e1d2838a94f7 0x13d627a836909ed 0x13de27383cb09a9 0x17e2071c4a701c5) (w 0x114c2698a7d88fa 0x9d613a816c94ff 0x2a061fa83fd0139 0x180a52bca5709b1)) (q (w 0x9e41634a838506 0x2a1630388dc84f3 0x12f4543c7370f5d 0xefc34e4a898cf6) (w 0x14c1ec43b98772 0x5d21dfc4d3099e 0x17d43154a8b8412 0x24e41aa4a8d854a))) (q (q (w 0xfec2d149398d0a 0x2a4609882fc951f 0xbea549c5830ad5 0x127254ac2a50552) (w 0x1d0c3c143838706 0x17ea54bc73b0bd2 0x9842fe4a998506 0xc1417f4a9b8c0a)) (q (w 0x2a7e0f18a6e953b 0x1cba550c1b5033d 0x19ea3dac67b0f6a 0x1e943d74aa38f5e) (w 0x19643d1c67b0f46 0x1c3e38783628f5f 0x19ea552c08702b1 0x154c32447b38f66))))) (q (q (q (q (w 0x1cbe3a1872e954f 0x702554c1e311fd 0x1a843db4aab806e 0x197a556c67b05de) (w 0x1c1437449fb93f6 0x19ec15d87b70dd3 0x2ac606982d9155f 0x2ace24b80270931)) (q (w 0xd7a55ac31505d5 0xe3424b4ab784ae 0x2aee24f8ab99566 0x2af601480270591) (w 0xb1c55fc025033d 0x5c455f4ac1858a 0x19ea55fc2c5058e 0x14dc28e48e791ce))) (q (q (w 0x2b1605b82c69587 0x2b1e30f827b0bf5 0x2a8a385c70b06c5 0xbb4376c6ed0f4a) (w 0x2b2e2a486469593 0x156a566c61b0cd5 0x2b463278acf8372 0xd8a569c6050cb9)) (q (w 0xa94317470d8e1a 0x151a56ac5f90c06 0x2b5e28e85230356 0x1cea56cc4af0c95) (w 0x4d426c473b8e86 0x1bb637682ea95b7 0x12fa56ec30506bd 0x454543c67b150e)))) (q (q (q (w 0x2b861b9840c95bf 0x562571c1770a3d 0xb8449c4ae5811e 0x2b9e16983589273) (w 0x2ba616380250589 0x205a482c1b71209 0x11f43714817869e 0x2bae343888a8dc7)) (q (w 0x240a466c6831199 0xd1448049038686 0x25be1a4896e9203 0x245fc681117d) (w 0x1a5400046938d26 0x1a3634680008d2b 0x5b2000c68f0001 0x1afc0b6468f8d7a))) (q (q (w 0x1afe360816c8d7b 0xd8a0b6c6c302d9 0x1c541d043638e12 0xe8638983a08d83) (w 0x19ea280c7410a01 0x1e9435b467b8f6e 0x1ab63cb86ac8d6f 0x1ae2357c7430d5d)) (q (w 0x1d0c36046b98e86 0x1aae38286aa8d83 0x1aea358c7050d61 0x1e743a246bb8e0a) (w 0x1b1e3ce86c68d87 0x1a32364c79d0d91 0x1e7c1b1468d8f3e 0x1af63c786bc86c7)))))) (q (q (q (q (q (w 0x2382c78f0e15 0x1db435f40018eda 0x1a4e39f86928d7f 0x1a52384c73f0e19) (w 0x11d454646958df2 0x1c2e34089028df3 0x1472386c34b134d 0xef45704713930a)) (q (w 0x1cfe39b871a8e2b 0xd523a0c1151569 0xef454447438616 0x117c05e85fa8e8b) (w 0x14f429f88da8edb 0x1e5e02881e88f1f 0x1e7600380bb1389 0x13523cfc8e70b95))) (q (q (w 0x1ede09887a5879a 0x29f2481c9430825 0x11d4301498588e6 0x8242d049a78bf6) (w 0x47c17e4a7d8cde 0x2a3649284c09513 0xc5426e81150cbe 0x2b860738008956b)) (q (w 0x239c2e34aed81da 0x2bc649f835895df 0x180a579c0b708bd 0x1340f44af58a06) (w 0x2be64ef865a95ef 0x23143214afb8b96 0x10fc2fe48c586b2 0x9ca57fc26115fb)))) (q (q (q (w 0x10fc57a4b0185be 0x72446d4af584c2 0x1c1e13087069607 0xa14582c0e7058d) (w 0x2c261948670960f 0x19c23cfc5830f3d 0x6d41624b0b87e6 0x17a44d6871c961b)) (q (w 0x1b41ba8410961f 0x2c4e22583b89623 0x12fa58ac9470e99 0x25dc2444925924a) (w 0x1cec3a94977897e 0xef41b9851d097a 0x2c6649f8354962f 0xc5408a89250cb9))) (q (q (w 0x1d042f284be924b 0x1c6420645e58cba 0x1a543ac47418b8e 0x2c764e785e89637) (w 0x121c2b587770e59 0x111c1de83730a0a 0x2c8609884d4963f 0x236a492c4dd1249)) (q (w 0x245a2c6c58f0b1a 0x29f4335491786e6 0x2c9608584d49647 0x192a593c6250cd5) (w 0xc343d54b298c0a 0x137408a85e49657 0xc6c48f8a788bcb 0x2f4562491f8cf2))))) (q (q (q (q (w 0x25ce0858972965b 0x127254bca970979 0x8c24e4b2f86da 0x2cce06f84989663) (w 0x2cd627684ef06d5 0x29d259bc6970ed5 0x160c32c4a7588ee 0x125c05b84629673)) (q (w 0x37c24d4b3b8936 0x190c14e8616967b 0x188422885f8967f 0x2cfe59f863c9683) (w 0x1a525a1c6230bf5 0x10442068043001a 0x2d1e1f983d8968b 0x15aa5a4c36d0935))) (q (q (w 0x1d621f1c3eb07c6 0xdfc24b43eb8d2e 0x2ce63038b389697 0x2d3609a83d309a9) (w 0x7a25a7c6050bf5 0xbfa5a8c3030662 0x2afc3174b538652 0x2d561c3849a957f)) (q (w 0xbfc5abc2a30519 0xaea5adc30316b3 0x9fc2fd4b5d84c2 0x49417f4b5f8c46) (w 0xb1a5b0c1e3024b 0xdcc2434b638172 0x2d9e05e879c96cb 0x1e5a5b4c3730915)))) (q (q (q (w 0xbfa5b5c2fd03f6 0x17b25b6c32503ba 0x166c50f4b6f887e 0x2dce1ec84d496e3) (w 0xefc23080070176 0x2dde14182c496eb 0x5d25a7c503169d 0x282c1aa4b798662)) (q (w 0x13941b54a0b91ba 0x181432444e589d2 0x1af436581d496f7 0x1af62cd866a83ab) (w 0x135421f83b7140d 0x66416446cb89a6 0x127c3254a0781da 0x2dfe2a8836a96fb))) (q (q (w 0x2e0625484a506d5 0xdaa5c1c05103c9 0x22d25c2c4b1095e 0x193a45ac47707ea) (w 0xc341aa4b878aa2 0x2e2e18689149713 0x19c25c6c6270c91 0x19ba5c7c5990662)) (q (w 0x15fa5c8c627065a 0x13dc2cb867105ea 0x2e41464b938796 0x14425cac2fb05fe) (w 0x26b42f44b978b5e 0xa041654b998f62 0x2e76154862c9737 0x5d25cfc54d0c9d)))))))) (q (q (q (q (q (q (q (w 0x110c5894ba18c4e 0x2e8e14080089627 0x1ed45b2c44716c9 0x2e9622d86028f6b) (w 0x17725d3c9451599 0x8243374ba984a6 0xfec1f984ce9757 0x2ebe2738acc975b)) (q (w 0x2ec622a8bad1701 0xbf25d9c3f506d5 0x9fc2fe4bb58506 0x2ec45d74bb78c3e) (w 0x4c417f4baf9702 0x2ee62ce866c9763 0x2eee1b5859b1599 0x17e25dec453128a))) (q (q (w 0x140c2bf476d8eda 0x2f06192835e977f 0x17925e1c2831581 0x6f42ad45e5862a) (w 0x2f1e312864a978b 0x2f262a98549033d 0xdaa5e5c5990cd9 0x2cea593c945164e)) (q (w 0x1c421bdc36706f6 0xcd40ba471186c6 0x13ca5e7c337179b 0x90434b4bd186ce) (w 0x5f428f4bd38476 0xca417d453f8a7e 0x9ce14a827297ab 0xd7c29a822d0b91)))) (q (q (q (w 0x1e2c30a42958c92 0xfc45284bd78e12 0x131c53e8acc97b3 0x126253ec61b078e) (w 0x17e25edc45901d6 0x13625eec4510c3a 0x10ba5efc45b0266 0x116424c442b8856)) (q (w 0x2f861518288885f 0x1e2a5f1c0dd058d 0x7442b84be58e12 0x2fa6238846297cf) (w 0xe0e05d80b30705 0x2dc25f5c72f0f05 0xfdc1b54b7186d2 0x2fbe1b485a097db))) (q (q (w 0x2cf25f8c4470911 0x23fc17e4b3d894e 0x2fd634f82ec97e7 0x190a5fbc2610589) (w 0x189c32548d391a6 0x19ac45a864697f3 0x2ff6311866c97f7 0x1ca25ffc7210ec5)) (q (w 0x19143354729963a 0x3006102866c963b 0x182601c22d06bd 0x11e431640498092) (w 0x1922603c649180b 0x19dc57d4c098552 0x302e08a84be95f7 0x21fa606c9510c7d))))) (q (q (q (q (w 0x29de27e8a770eba 0x94607c0b70011 0x304e07781589823 0x75a60ac3850935) (w 0xbfa0ebc68f0d92 0x105c26c46c983be 0x20ba20bc457093a 0xc5432f482f85c2)) (q (w 0x15042a1858c982f 0x30660f183028a83 0x1a3a3bac7751495 0x2e2a60dc22f0466) (w 0x5b2485c30d1216 0x136260ec22f0466 0xa8c1814c1f8262 0x49c17f4c2185fe))) (q (q (w 0x11e423885f8824f 0x309619982fe9847 0x2bca613c47108bd 0x1c9c4894af388e2) (w 0xdcc4818b649227 0x30a613f82fa9207 0xbf259fcbe5167d 0x14dc4624be5850e)) (q (w 0x235c29048c5846e 0x187c2fd48d78c86 0x2e417d4c2b84fe 0x4543864c2d85fe) (w 0x10341f285c6985f 0x1dbc3a987210842 0x12b43f04c31916e 0x2132619c2d312a2)))) (q (q (q (w 0xc141948c3586ae 0xe1403f841c986f 0x30ee4a284d29873 0x30f651389cf0d95) (w 0x15b261fc0b309b1 0x27642f44c418b02 0x310e152828c93b3 0x126a622c5810b95)) (q (w 0x1262623c4971822 0x297e05a80b914be 0xaf44fec9fd0a45 0x312e36c82169893) (w 0x23ce52581cd11e5 0x2242626c64f111d 0xfbc21c4c4f9526 0x298652b8a6098a3))) (q (q (w 0x224252cc0e914b1 0x13944a287f9062a 0x271c26a84e5938e 0x19d4169893a98a7) (w 0xa8c1a0493b8cf2 0x24ea62bc20318ab 0xb041814c598616 0x24f649e835898b7)) (q (w 0x2262ecbe90935 0x11cc5d94c5f816a 0xa225d9c4d909aa 0x318630185f9054a) (w 0xe32631c6031119 0x127424c8c65874a 0x24634c45718cf 0x16dc042808902aa)))))) (q (q (q (q (q (w 0x31ae2dc8a11138e 0x193c4ea88bd14c9 0x18fa532c67902ee 0x173430287731186) (w 0x223c4ea88bd0cda 0xd74122864f0b42 0x59427c87c7084a 0x16cc2db867502be)) (q (w 0x16e42d6888b10be 0x27fc4464c6d845a 0x27fe15d82610c06 0xb4c1ac86fb126e) (w 0x8ac1168c6d109a 0x1364269805514ca 0x124c1b28367074e 0x19d41b6838d092a))) (q (q (w 0x16dc44386a30cf2 0x1f8406485ad1116 0x564078882501be 0x271c52c8009025e) (w 0x29962dc8a1118d6 0x5dc2e6822d0455 0x14d40b287c7084a 0x2754169864f109a)) (q (w 0x1b843b882bf0576 0x19d450085ef139e 0x16b4445885f0cf2 0x209406f87e10192) (w 0x2844635815901e2 0x221c2d988890a0a 0x2132636c5b90b6e 0xba4169830506be)))) (q (q (q (w 0x1e1437486a10576 0x77c41c826d0bde 0x141463681c30442 0x22c424b888d087e) (w 0x22242db88870cf2 0x37c3f080c90b66 0x4bc0ac80f1104a 0x31ac4e38a590012)) (q (w 0x299653285b91422 0x28143cd86e913fd 0x1545c0888f13aa 0x127c24884d914ae) (w 0x324078882514ca 0x19e4004812f02b2 0x222c2db88870d46 0x271c6358a590b5a))) (q (q (w 0x180a4ffc5b91422 0x31b64468a6588aa 0x180a637c26104da 0x31c622a85f9054a) (w 0x189c4cf8a4b1121 0x11e42f584b50f02 0x312639c6750c0a 0xe0463982ad08f6)) (q (w 0x2844077849d0932 0x31d60f889ca98e7 0x1a8417782eb03a2 0x31cc21f85ef0f0a) (w 0x31c444682910a0a 0x91412481750526 0x5f4115822d06ba 0xaec15c80cb02ee))))) (q (q (q (q (w 0x22242db88870cf2 0xabc0058a590b66 0x1f1c21281630fc2 0x31bc4a6884d02ca) (w 0x42c09087f90d46 0x3bc0ac81311072 0x271c6358a1113fe 0x16b444585b910be)) (q (w 0x19bc1c0894482fb 0x17ac21f8605093a 0x180a148c5050bde 0x253622a8c710512) (w 0x1ddc2e584031525 0x160c17586f1133e 0x100e33c8675062a 0x80c1ae86270679))) (q (q (w 0x2eb450f866b0ce2 0x283c4a283d906d2 0xe0411684031122 0x217c527849d0456) (w 0x42c00185ad1116 0x20e463781210ff2 0xabc4a6888d0a0a 0x27fc07781590262)) (q (w 0x271c5088c6b14b2 0x221c2d988890d46 0x2e82201c5b90b6e 0xd7c33782450492) (w 0xc2c18a884d1122 0x5f417589d5060a 0x17bc3c286e90d42 0x1414201843f0992)))) (q (q (q (w 0xabc637894d111a 0x16dc44386a30cf2 0x42c52c85b31112 0x4843fc81311072) (w 0x28444ff80ef02b2 0x5f62dc89c718d6 0x2094201c1950591 0x28444ff80ef02fa)) (q (w 0x3bc164417d8b72 0xa442c1889098e7 0x1bbc3bb89ad0ada 0x223417785050de2) (w 0x31cc412894d18de 0x70c11281eb03fa 0x42c098883902fa 0x27fc00180ef02b2))) (q (q (w 0x222c4448c6b14b2 0x16cc4e38a11110e 0x16e435185b70b5a 0x77c5ad417d8cf2) (w 0x27fe49a89c68523 0x1dd612187751715 0x19d444789d51345 0x24f6169893c9347)) (q (w 0x27f628289fd057d 0x2222635c9e705d9 0x16c44444c73839a 0x30ce619882498ef) (w 0xe1452e84710935 0x298e33c8a6298f3 0x15c263dcc731071 0x72c3494c7d8a06))))))) (q (q (q (q (q (q (w 0x1a841a982ed183a 0x1d5413582630e06 0x19e433a8523143a 0x28341754a1d8302) (w 0x28742818c6f141b 0xe1c61988870302 0x19e424e849906da 0x28441a7817d1022)) (q (w 0x209250ec00b104a 0x31be130826d0596 0xbfc18183230519 0x32062d7888698ff) (w 0x19e446582190302 0x3112641c17d1022 0x1444445857f084a 0x311633a85af0b4e))) (q (q (w 0x1d7442f8c830ede 0x279c1744c839422 0x734642c21713cf 0x204433c8c831112) (w 0x1d744468a0102fa 0x862641c3051422 0x222c44388b30302 0x204433c85a70b5e)) (q (w 0x156c3244c8782fa 0x322e1bf836a9913 0x5c4646c28f058d 0xb1a647c2c9033e) (w 0x1464448866b0bea 0xdac1fb842d1166 0x107422888b5120e 0x544085849d0936)))) (q (q (q (w 0xb22216c17d1022 0x22f42908c9182ee 0x54424785f50c96 0x324e1b685151116) (w 0x181430d88cd111d 0x324c24c85f9093e 0x29e2649c88b02a2 0x324c2164c95862a)) (q (w 0x14542b0850f1116 0x1bbc46186f111be 0x73433c826105de 0x2244085817d1022) (w 0xbbc46c87a1192a 0x19e464782c704c2 0x1fe443c80530216 0x73428a888b023a))) (q (q (w 0x2409688391022 0x10b60be8151126a 0x22cc11b81651099 0x18fa649c17d1022) (w 0x186c44789d5117a 0x325633a85fb0c0a 0x27d444685191122 0x248446182ef04c2)) (q (w 0x60410a86d10da6 0x734287842d104a 0x204408586790ac2 0x4b441c811d0ff2) (w 0x222c649817d0012 0x27ea216cc770a2a 0x19d461784dd062a 0x60c0bd89ca93eb))))) (q (q (q (q (w 0x221c2d5842c93f7 0x143c631442d8b6a 0x204444385611442 0x42c4128c7702fa) (w 0x54424e836d058e 0xe0c51c80b90176 0xfec2794383885a 0xbcc216c66f0cda)) (q (w 0xb844624a218bf6 0xbb44d785e89473 0x20b640e882d185f 0x210464bc5050bd1) (w 0x26bc2f64c9985da 0x227c13682eb135f 0xd7a44fc829107a 0x30ba01dc03b1366))) (q (q (w 0x19c433583050c0a 0x242c4f849b38cf2 0x324c33c86750a32 0x14660be8811039a) (w 0x19bc30d8a39111d 0x51c23187e1109a 0x4840ad815f028a 0x5f440886790cea)) (q (w 0x241c5f689b2828b 0x1324446841d0a0a 0x51409b8455099a 0x20e40e685191122) (w 0x31e400280030216 0x126c24f8a5d087e 0x22240be8811070a 0x221c2d5888b0b62)))) (q (q (q (w 0x5161c181510b6a 0xf6c1f88c370ce1 0x172420f8581083a 0x1e64381899f0b9a) (w 0x223c45e88cd0f36 0x19d451086050c36 0x4c464988870cf2 0x14d45bd4519823e)) (q (w 0x1e842e486591217 0x1ce439a84b5133e 0xedc1ed84c306ca 0xea261c5830cea) (w 0xc1430285fb0506 0x1dc44a38a790cb2 0x130c20e841f1496 0x247c426816302ca))) (q (q (w 0x146444889a10b06 0x47c23188790ff2 0x222c64981450262 0x16ac2da88890a1e) (w 0x126c21f849f0b62 0x141c28c7914ba 0x42c0a883830006 0x1baa01dc17d0cea)) (q (w 0x24dc10a82bf0386 0x223c41c8a6b1196 0x22242c1856513ea 0x60464986790b62) (w 0x1f840a2c17d1022 0x3c406f8491104a 0x224401d81590192 0xe0e4d088790ff2)))))) (q (q (q (q (q (w 0x324c447856518ed 0x1072261c17d1022 0x2e0452583c9083e 0x16c40a288890926) (w 0x1f842618c930cea 0x324078882501be 0xedc20e41458076 0x29ac549841f0926)) (q (w 0x19d42c185051496 0x1b944cf81448a33 0x1ac4e641458ff2 0x196633c82150432) (w 0x232c513876f0a31 0x16c444486590da2 0x20440c08c9304de 0x37c3f084c302fa))) (q (q (w 0x130e06480f1104a 0x16c428cc50f0c05 0x5943e384c3111a 0xb3c1698261109a) (w 0x51415e82bf05ae 0x2441287e10302 0x3a407880df01de 0x204428a86790192)) (q (w 0xe0c0ac887902fa 0x516448803b1342 0x17221c1c03b02b1 0x192c29a860515f2) (w 0x124426c44c38c9e 0x1a5c18f858f0986 0x1f841e882d7059e 0x3a406f80ef0012)))) (q (q (q (w 0xec33a89d50706 0x12dc28088911926 0x13e21c1c4830802 0x1364499844f07fa) (w 0x298c1e881c309aa 0x296406480ef0012 0x10040c0838302b2 0x324c0be88110076)) (q (w 0x21340af81450ff2 0x24dc37d8359028b 0x324c33c8675057a 0xec36d88250302) (w 0xe0e064817d1022 0x1f841c182d30289 0xec36d882501be 0xde20a2c03b02b2))) (q (q (w 0x8dc49e43798e22 0x140629a851e8707 0x163e01d86db1049 0x313232cc9cf0bd9) (w 0x22244a285650756 0x16c44088c930fc2 0x13642488495083a 0xec0be83d109aa)) (q (w 0x37c064858f028a 0x324c2b2888e8dd7 0xca419b81e68acb 0xfdc1fc867100ae) (w 0x2e041e4841d116a 0x1b6410a47118926 0x28043aa81c3123f 0x223428289d70a46))))) (q (q (q (q (w 0x604064803b0cf2 0x2f1c59d836d0b1e 0x1b143258605028a 0x5f42b085650e22) (w 0x1f1c11c81450076 0x6041c1884d02ca 0x19d433c858f0192 0x1f844088c770dd6)) (q (w 0x3bc00480df02fa 0x9b415c414581d2 0xec0a281588707 0x5161e880088077) (w 0x2b9a2c7c2a50cd9 0x16d444346eb846e 0x204201dc03b0e23 0x1b3c10a493d82fa))) (q (q (w 0x26ce2828a188d9f 0x222a4ebc2511781 0xee01d89f58b56 0x28061d783a70935) (w 0x9b444684551439 0xd5c37d88d905d6 0x42c33c86750616 0x1fe4098883913fe)) (q (w 0x286615789c70242 0x85c0e68c871111 0x217c3e3806f0cf2 0x28760be803b1022) (w 0x6040158387110d 0x28e60be881102ee 0x298e26684551889 0x2e0429183cb177d)))) (q (q (q (w 0x298c24e849906da 0x22242d78887117a 0x5f440881c3039a 0x17344e381311072) (w 0x1f1c21285cb0b02 0x324c33a885f02ca 0x298c36f82ee94c7 0x16401681b31472)) (q (w 0x26c2e685cb03f2 0x1d3c354876f0132 0x1b4c36b88cb1242 0x1bc2128a1d0da2) (w 0x286442681650f8e 0x204433c86751926 0x27fc005810b02fa 0x1fe442f81311072))) (q (q (w 0xec4e381590242 0x16a42d3850e805b 0x28664a6888c8367 0x221c2878181080a) (w 0x271c2d385a91112 0x217c41c817d1022 0x5f4408806f055e 0x287642f89c70262)) (q (w 0x1f8418582d313d5 0x1f1c0b28161109a 0x42c33c8675143a 0x4843fc81311072) (w 0x169c44449eb938e 0x27ac51cc1cd143b 0x5f4408802d1116 0x271c0ac81311072))))))))) (q (q (q (q (q (q (q (q (w 0x28e4408402d8076 0x271c098883902fa 0x28e60b087e093d7 0x289c3a64a638f8e) (w 0x102c20485230ae2 0x115444684050a0a 0x20444e38177149e 0x2224164840582fa)) (q (w 0x27ac2d488870b4e 0x27fc098885f1072 0x267c5044409938e 0xbac56786f10c92) (w 0x16042d2831506ca 0x794337857f1122 0xa3c0b982a3054a 0x5f433c867504c2))) (q (q (w 0x14444458c931072 0x102e037821883cb 0xb1a2d2c7c70db2 0x664527845503ca) (w 0x10120f2c9c70592 0x13240f28889039a 0x6645278887099a 0xb441284090592)) (q (w 0x204441c885f0ff2 0x4c44ff810b02fa 0x271c0ac812f0242 0x5f42dd402d8076) (w 0x27544e88a0483cb 0xb2202c679111e 0xb601d89c714b2 0xdac24f837f1161)))) (q (q (q (w 0x17f4302847d0c82 0x223c4ea82bb04c2 0x209406486790cea 0x271c52b84d301e2) (w 0x102601681510076 0xdfc1b5847d0c99 0x10245c088b10a4e 0x1d943af86e91186)) (q (w 0x2534281850f0ae2 0xedc52b84d301e2 0x5f440881cd05ca 0x54426c83d31112) (w 0xb407480ef0012 0x192a204c03b138e 0xdfc1b584cd88fa 0x27f23a6cb81092e))) (q (q (w 0xdb43a688870302 0x204433c8b81092e 0x223413680c902fa 0x1d3601680f1104a) (w 0x268c302866d1121 0xdfc24b849f0c82 0x1414182888709ca 0x15bc2b882e90b02)) (q (w 0x24dc3bb89210f22 0x275415d86e50dc2 0x2234136874d111e 0x19e433a81cd0812) (w 0x2094064817d1022 0xedc52b84d301e2 0x54426c83d31112 0xb407480ef0012))))) (q (q (q (q (w 0x143a204c03b138e 0x11dc4c288b10a5a 0x24ec426832909f2 0xa8c182814b051a) (w 0x20e418182ff04c2 0x295c1e980550812 0x3244e384d909a6 0x24078882502a2)) (q (w 0x37c3f080e901de 0x1962204c03b005a 0xaec44886e10c0e 0x168444789d50cda) (w 0x19e429985a90a96 0x10fc07888250192 0x144c446802d092a 0x1024227836b08aa))) (q (q (w 0x26c2272c03b138e 0x157a320c6790302 0x13942d483650c96 0x144c32088870a66) (w 0x66c17f81e31112 0x5c40b982a3054a 0x5f44088261051a 0x3c441281510192)) (q (w 0x10fc07480ef0012 0x223401684950922 0xec4e3840908aa 0xca437a88908337) (w 0x251c37d8355109a 0x19e433a86e1126e 0x153c0ba44e5860a 0x18fa2a7c945065a)))) (q (q (q (w 0x224430386f50f26 0x5dc29985350a9e 0x223c4ea84e5057a 0xc144e386790cea) (w 0x199c5ce454f89b6 0x13944f988868abf 0x19e444789d50a9e 0x192c26d817d1022)) (q (w 0x76c28984d50abe 0xc0c17e81e300aa 0x20940a880c90336 0x3a4077800901e2) (w 0x113c01684950922 0x271c2048455111a 0xcdc031419b8076 0x70c448805709ce))) (q (q (w 0x24844a382e90dea 0x223c4ea82bb0dc2 0x136c263855f0c96 0x57c4e386790cea) (w 0xc1449d884d02ca 0x1f84412888d04da 0x17b459489d489cb 0x1bbc48d89ad0576)) (q (w 0xf4c44481cd05d2 0x19e418284e509aa 0x10fc0be8811138e 0x1396412888d04da) (w 0x22422a7c54b0c9d 0x17b42c08657143e 0x24844e7856f05d2 0xaec37286e10eee)))))) (q (q (q (q (q (w 0x1904443854f13aa 0xf4c1b58889039a 0x19e426a83b7079a 0x544064817d1022) (w 0x10fc07480ef0012 0x20e4136844f0922 0x102422a888d0336 0xb40788825138e)) (q (w 0x82c02b454f8076 0x16a4443420b8402 0x22242d086410e9b 0x2244273817d1022) (w 0x1b844e785ed0c0e 0x19e406489d50576 0x66c41c826d087e 0x223444780f1104a))) (q (q (w 0x153c263820b08aa 0x3bc00489c70812 0xb40a880e90076 0x213462c87f88c83) (w 0x15d402b806302ca 0x1f84336820b0c82 0x24248844f09ca 0x37c0a880e901de)) (q (w 0x13ac2738605098e 0x273c2f686071122 0x3244ea82bb0dc2 0x20e4136843f0cf2) (w 0xb407888250336 0x102422a888d111e 0x13962a7803b138e 0x17b2320c30d1275)))) (q (q (q (w 0x24de4d687939652 0x15c0e18c5305d1 0x57c27c836507fa 0x19e44488641109a) (w 0x193c2a588868c83 0x204433c82bf0302 0x273c3c9494d82fa 0x19044a2894d0dc2)) (q (w 0x131c27289370dde 0x66c41c826d0a9e 0x124422a844f111a 0x3244e38409087e) (w 0x24078882502a2 0x37c3f080e901de 0x27c2016c03b005a 0x86a01dc30d062a))) (q (q (w 0x1bc4464819b9922 0x554032867905d2 0x5f440881cd005a 0x98416344098076) (w 0x102601681550812 0x20944fb826d13cd 0x19e40e6803b0812 0x5f4408802d00ca)) (q (w 0x26ac2f74409910e 0x1b4451389cf0ae2 0x27a2272c50513ee 0x115c50a8a5f14ae) (w 0xc0c17f82a3051a 0x19441284e50386 0x5f4408802d02a6 0x31922a7c9c7111a))))) (q (q (q (q (w 0x190624e84990046 0x5ac1928aa702e9 0x222c1c6849b095a 0x1bd45218365111e) (w 0x135426d814b09f2 0x19d40048077009e 0x554320844f02a6 0x22442048839005a)) (q (w 0xb223c9c305138e 0x2e743c989378042 0xc0c17f828104ee 0x153c4e3844f02a6) (w 0x1e8444884091072 0x190421f85ef0f5a 0x221c282802d02aa 0x70c0cd4793911a))) (q (q (w 0x17bc3c286d90f26 0x204403286790a9e 0x554320843f02fa 0x20e44438505005a) (w 0x66e448888d0812 0xc0c17e804d1385 0x102441c819b04c2 0xb40a9817d111a)) (q (w 0x19220cdc5611122 0x136c32e85e30a02 0x268c5c083cb09aa 0x1b4c4a388c30e9e) (w 0x127c0c089f70da2 0x8c165849b104a 0xc145ce80090042 0xc0c17e81c3009a)))) (q (q (q (w 0x54c032867504c2 0x113c443817d1022 0x2224448888d08ae 0x55432084550336) (w 0x217a204c9c7005a 0x163429c852106e2 0x135416b84db0cbe 0x12b41e5888b0fc2)) (q (w 0x18343078b810b4e 0x1d3c2f689a30572 0x273c4a388c31236 0x6044fb86d10da6) (w 0xbf41658305104a 0x54c03286790cea 0x10fc443817d1022 0x66c4448891111a))) (q (q (w 0x840e1840908aa 0x24011849b093e 0x271c3208457009a 0x3222280c02d02aa) (w 0x230c4d184a90b4e 0x27dc0b882a50da6 0x20440328825051a 0x223422b888702fa)) (q (w 0x11540cd88891122 0x271c01681550c82 0x126c28082c9093e 0x13400480210046) (w 0x55432084570386 0x2332280c9c7005a 0x8c445849b093e 0x136c5a680090b4e))))))) (q (q (q (q (q (q (w 0x1eb43c887a10dea 0x221c33a86070bda 0x22444468457087e 0x140417f83050812) (w 0x190422a819b1112 0xb40a989c702aa 0x13541fd857e8813 0x2804327454f8796)) (q (w 0x153c3c9c36b1702 0x1404204888f129b 0x2224288844f02a6 0x55432084550336) (w 0x2222204c9c7005a 0x1154288819b129a 0x271c320844f02a6 0x26ea0cdc02d02aa))) (q (q (w 0x19e40c0826d13aa 0x323a280c17d1022 0x181c2804937926e 0x279c10d4501911e) (w 0x14040cd81c3129b 0x24dc412818104da 0x224420488390076 0x5f440880650cf2)) (q (w 0x223422b843f110e 0xb40aa864108aa 0x127c5a4419b938e 0x14dc20285210813) (w 0x1b9446f85a71116 0x27544e082b91112 0x6040328679111e 0x20941368811110e)))) (q (q (q (w 0x22340be8457126e 0xb40aa864108aa 0x1392202c839138e 0x1e4c27b8889039a) (w 0x24dc412826d080a 0x20440a980651072 0x115c227888702fa 0x5543208455111a)) (q (w 0x10164e3819b005a 0xd5c272c2350f8d 0xca4004884d00f6 0x19c402786fd060a) (w 0x139c2cd84d5187a 0x20440a986790cea 0xbfa280c9c702fa 0x13c02684d50abe))) (q (q (w 0x126c32380230012 0x54c1b58b811402 0x190422a8457089e 0x10144e3802d02aa) (w 0x16ec28285008abf 0x5f42af84f71112 0x223422b888702a6 0xb40aa864108aa)) (q (w 0x140620289c70336 0x13dc2738b710b75 0x190422a817d02a6 0x271c0cd802d02aa) (w 0x13ac0b5455f8a02 0x8c1ec8b3d09aa 0xb40a9800300f6 0x1bf62af89c70336))))) (q (q (q (q (w 0xbf42ba86f90cd9 0x182c46d479385fe 0x5ec0f983e90c12 0x8642e485cd0bda) (w 0x232c3d6899f04c2 0x70c37d87010606 0x213411b89dd06ae 0x7943c983050652)) (q (w 0x19e433a888b0a6e 0x5f4408815300ca 0x1154446843f110e 0x140444784050336) (w 0x113c2af836b0722 0xb40aa89c70c82 0x129c0dd810883cb 0xcc40b585dd02ea))) (q (q (w 0x13ac0a686690546 0x13426a830305fe 0x1bf40048077009e 0x169c202845702a6) (w 0xdac500890703ca 0x271c320844f0abe 0x5360cd802d02aa 0x1340f486f91211)) (q (w 0x53419482ff05fa 0x101428081e50b4e 0x54c0be86410336 0x16a40a6c02d02aa) (w 0x79617f88388337 0x127424c837f14c1 0x14062128928880b 0x17b414982711395)))) (q (q (q (w 0x20922afc6050c56 0xcd4641828f058e 0x2d4c41c855f0cda 0x150c2c08587005e) (w 0x1dbc2e685cb0136 0x1b5c46589cf0d52 0x5ac44782190da2 0x2cf425481770fc2)) (q (w 0x28041bf849b0a66 0x19d44a284e709d6 0x13401e80650cf2 0x22340be88110472) (w 0x1c03b87c70a02 0x13540cd888b0006 0x222426c844f087e 0x1d740a685af0a26))) (q (q (w 0x5544e38153009e 0xc140f2437f805a 0x251c10b8a43039a 0x292c3bc87710db2) (w 0x16bc444837f1122 0x19e433a84d509b6 0x5344e3815300ca 0x204411c804d009e)) (q (w 0x1dc3e3850102fa 0x66c4458003000e 0x8dc4ee41e5805a 0x140633c8c8486ff) (w 0x7342a1c5af1111 0x19401d8c6f0a02 0x8e40108455111a 0x115c004807b0f8e)))))) (q (q (q (q (q (w 0x54c0aa814d080a 0x222c01681e5138e 0xee0be88110336 0xbfc15182c90519) (w 0x1b6410b81c30606 0x14cc29a85c90ef2 0x16bc44485130b06 0x19d4448803b1072)) (q (w 0x8422a80650cf2 0x1ec3e382390046 0x53420284570012 0x7944e3815302aa) (w 0x20440cd888b005a 0x2c7450f403b82fa 0xdac4a284d507e6 0x8428985331402))) (q (q (w 0xec2d78b550046 0x115422784570012 0x271c0a681e5080a 0xee016815502a6) (w 0x8620a6ca010ab1 0x20e40c0826d14aa 0xb1c3ce8505104a 0x116405e8239111a)) (q (w 0x28d43e38889110e 0x5f433c893d1116 0x16d42d5808300ca 0xec20d849d087e) (w 0x220cdc02d02aa 0x54c2d8819b082e 0xec045808702aa 0x2dc0ac402d805a)))) (q (q (q (w 0x186c2fc419b8256 0x48427584d483cb 0x101659684d887e7 0x13622afcb5105f9) (w 0x16c4508460b8832 0x11cc26a46fd805a 0x3d23cecadb08c2 0x5623d6c003000e)) (q (w 0x4e40b549a395da 0x1acc03a811b0122 0x1a3400080dd0d4a 0x28a420c819a8003) (w 0xb844478a7d0cde 0x16f433c867506b2 0x23ec1e788911926 0x15ba03ac02d1422))) (q (q (w 0x1d437d89a51456 0xedc1e78889039a 0x13ac1f987e109a6 0x1fe4448812102b6) (w 0x23ec508830b061a 0x1d6182802d127a 0x40408180a10d25 0x5ec2c2809502da)) (q (w 0x17242e6806b00ce 0x1ac44cf8217042a 0x28143cd87990db2 0x24629b86790cea) (w 0x230c33686051199 0x85412f86d3040a 0x2562de8177036a 0x286336820b0b41))))) (q (q (q (q (w 0x241e884d90df2 0x54407680e7124e 0x25416482c502aa 0x2444ea835f104a) (w 0x5f433c86310942 0x21bc64985bd127a 0x58c3f0815f0ff2 0x16c444481650f8e)) (q (w 0x284447d85b5110e 0x186c0504091805a 0x136426a847308c2 0x39c493800907a2) (w 0xb240aa815101da 0x186c14740958b62 0x14076866d058e 0x97c0cf8173040a))) (q (q (w 0x5941af8095036a 0x325444640958b6a 0x1b4c130826d1186 0x60406982151172) (w 0x2444478095104a 0x22242878887039a 0xc4c44885b10b6a 0x1fe43f08315061e)) (q (w 0x1d4426815f02c6 0x28440be8679060a 0x324c2de893d11f6 0x1d6172802d10de) (w 0x9b4048c9711119 0x7342b288b904c2 0x16d4444850f110e 0x324c49e8a110b62)))) (q (q (q (w 0x21bc0b187e101a6 0x24bc32d40a1805a 0x17ec0c08605042a 0x19d42da850f110e) (w 0x160c649893d0cf2 0xb450885b11112 0x46e45c87108207 0x734649802d1422)) (q (w 0x40c446419b927a 0x7340cd826104da 0x24f450885b11112 0x58c3f080d300ea) (w 0x284448802d10de 0x40e37e88888143 0x19e410a819b839a 0x245437d88cb127a))) (q (q (w 0x161633a80751926 0x28442c281810e21 0x284426893d005a 0x40ac40a1904a) (w 0xfc007810b0152 0xba410a82ed00ca 0x12dc4958679042e 0x28449e802d11f6)) (q (w 0x1bec46c88cb069e 0x19d403a8c93122a 0x1016202892c8003 0x284400081cd18ed) (w 0x1012000c93d005a 0x23ec50881530116 0x66c49e4405805a 0x284420c84048337)))))))) (q (q (q (q (q (q (q (w 0x12844664405805a 0x181430d888f0b0b 0x290c23088910bf6 0x136c23988870a1e) (w 0xf4426a84d90b6a 0x222407680e70012 0x42c20286fd02b2 0x24844a388c305da)) (q (w 0x85c13086d10da6 0x284433c86750a02 0x21bc649893d11f6 0x1f840508075005a) (w 0x66c000884d02c6 0xd7c333833e880b 0xb140cf816f036a 0x5f41308a710bf6))) (q (q (w 0x21340af80a105ca 0x16c42da850f0002 0x24ca280c02d1422 0x24ac0be81e700c6) (w 0x1612346c02d11f6 0x254336888f0c0a 0x249c34683370416 0x230c3d08a431122)) (q (w 0x140417486ef11b2 0x2426d847308c2 0x3b407384d509b2 0x5f433c867502a2) (w 0xb9443785bd11f6 0x5940af80a100ea 0x442681630fc2 0x222420280650336)))) (q (q (q (w 0x28442da88870b62 0x324410a4001805a 0x42c17686f11192 0x24f433c800102b2) (w 0x66c05080751926 0x2fda000c40500ca 0x1a8410a82e902ee 0x3b462f40958db2)) (q (w 0x2b82105c2c9058a 0x98408582c71492 0x1b4449082e905da 0x19e41058177042a) (w 0x28403a8c93127a 0x23ec00083d10336 0xb1a000c02d1422 0x29246088009017a))) (q (q (w 0x135426983d10416 0x441c81311422 0x56203ac02d11f6 0x70c03283030582) (w 0x2860bb82150432 0x2b6c0cdc47308c1 0x82c073828307a2 0x2a82202c2c9058a)) (q (w 0x1406194835f0b6a 0x14044488a430205 0x292426d817d0cea 0x101405086d1128e) (w 0x23ec0988a1100ea 0x324c01680011072 0x19d461a8679127a 0x101405088cb0df6))))) (q (q (q (q (w 0x23ec0988a1100ea 0x324c01680011072 0x562050c679127a 0xbf414082c11252) (w 0x101452480a1060a 0x4c4508892b00ea 0xb447d80011072 0x28628785fa80eb)) (q (w 0xbf4081c0bd0c15 0x23ec00088390262 0x24ac508808b1252 0x4c40814405805a) (w 0x24a447d80011072 0xb44958a110116 0x7f42d881e88207 0x21c20281030606))) (q (q (w 0x20e40988a1102fa 0x40e01688fb0002 0x16d42308a7b0141 0x1354239815b02c6) (w 0x1c1e88adb0f5a 0x56418181fd03d2 0x81c03140a18262 0x13540ad816107fa)) (q (w 0x18e1e887ad00ae 0x160c2ab84b30985 0x22442b28a7f0382 0xd74443850f02ea) (w 0x21342da8a730652 0x9400c87e11276 0xa340318c5f01b6 0x98405a82f10546)))) (q (q (q (w 0x5f433a83050142 0x2094649893d1422 0x32437e888900ea 0x20e4098810302b2) (w 0x18e01688fb0002 0xbfc13081c30235 0x564064806305fa 0x4c403a88250206)) (q (w 0x284464980011072 0x222c49e802d11f6 0x18e0c088868003 0x203ac5fd1119) (w 0x60168a110b56 0xb61b584531875 0x40e0b781b50339 0xb14076819f02e2))) (q (q (w 0xc44174411b858e 0x21f20bec34904c6 0xe9c1c7419d8a0a 0x10162c1865a87fb) (w 0x272a1c7c3a5071d 0x17aa280c05900b6 0x186c54c45658a0a 0x15fc17882888b0b)) (q (w 0x19ac33683f10546 0xbcc26a460b8b2e 0xdac1d786488ceb 0x17ec2fc80bd0c16) (w 0x186c3258c230c36 0x19fc18d837e8c17 0xdfe44887f9109a 0xaa346c3730821)))))) (q (q (q (q (q (w 0x10942e643898712 0x1ac636a821a8d4b 0x2a0407784d515e5 0x86c40b806502b2) (w 0x60434086d5042a 0x214c44a88a914ee 0x12ca359c8651056 0x1bf61d780ef01b6)) (q (w 0xdfe26a84e906fd 0x21343f08aeb0dd5 0xdfc3b684ad104a 0x1eec10b88cb0df6) (w 0x6f40df836b0d66 0x1ec03283af0ab6 0x17e461186fd02b2 0x202440f437f9022))) (q (q (w 0x16c41bf86b3900a 0x2aa4178835f0afa 0x182c0e181e105ee 0x156c0b88289037a) (w 0x17ec2fc80bd075e 0x15f60c0894086ff 0x224444388b30cfe 0x20940b2834d1116)) (q (w 0x1eaa37ec0650682 0x1eec448884d0cfe 0xd3440f47119116 0xc9c0ae8711100a) (w 0xc1440881590dfa 0x18e0318824864f 0x209237ec4250f8d 0xec1934711869a)))) (q (q (q (w 0x153c17f876d0922 0x5c4144816f0c16 0x16cc2fd80bd0ab6 0x308c1d7836b0b62) (w 0x4b4004403b8bf2 0x123c0a9802b064f 0xa24611876d0922 0x17ec2fc80bd02e2)) (q (w 0x2f40b882890262 0x1fe22a7c5fb0bf2 0x2b3c2a7479b8636 0xdfc2ad803b037e) (w 0x16c442f403b875e 0x153e51b881086ff 0x169c2d7803b0c91 0x201633f85c68077))) (q (q (w 0x193201dc03b0c95 0x19ea326c3a90756 0x22e61868809945e 0x74e0e986930d99) (w 0x6820f5c1fd03d5 0xbfa0d0c22b0b6e 0x1c6420746cd825a 0x23ee21283bd1496)) (q (w 0x249e336847d0c55 0x2a34521492b8ce2 0x24b633c8677077a 0x23ee33c867711f5) (w 0x2132497c0890011 0x214497493382c6 0x24ee05e84d8925f 0x212247cc8f91065))))) (q (q (q (q (w 0x249249ec84f06e6 0x2ec2fe4925888e 0x16644938b8e9283 0xcc45ca49278662) (w 0x26c6239845e9357 0x136452b808d07b1 0x26ee51d862a811b 0x7a41fd85ad0b41)) (q (w 0x2706484866f0cda 0x8042d085ad03d1 0x27041b4847d0ce2 0x270e5d5866a9383) (w 0x20e2314c9bb0c51 0x1a8c2fd49bb92be 0x201e40388f8938f 0x204247cca010ab9))) (q (q (w 0xd2441249d18696 0x279e2db8c668693 0x10944f4c3bd0819 0x27c622c8c6693d7) (w 0x27ce527802918b9 0xf624fbc1650f8d 0x5624fec4d914ae 0x281607789ff8112)) (q (w 0x2422b808d14b1 0x7840ef8131140a 0x28262c18740811b 0xc0a4dec9bd02b1) (w 0xd1c4264a11817a 0x22515c811142b 0x28d603b8a2f80f6 0x562388c7111021)))) (q (q (q (w 0x317c5724a378046 0x28de0778a369477 0x25da524c57b0a1d 0x186c33649778cf2) (w 0x297e282882694ab 0x784530c3fb0b41 0x2bf2535c66f0cda 0x10943ad4a718c0a)) (q (w 0x212a3adc677077a 0x20c253bc823068a 0x2f9253cc859068a 0x298433749419282) (w 0x1f41154a618cda 0x13ca03ec24b031a 0x11f459a83f5128a 0x29f61d78ace831b))) (q (q (w 0x2b4253fc6490c96 0x29fc316847906ce 0x10ec1b2843c951b 0x10f630d84628877) (w 0x1722550c3690871 0x250c2064aa78a6e 0xccc0934ad1890e 0x2b6e194835e824f)) (q (w 0x636336818d0ce1 0x2b862ee85a90ab9 0x2b96313832d0cd9 0x2b6a573c001127d) (w 0xef42604af984ae 0x2c7621b836a95fb 0xe324ecc9d90a39 0x2ca62318b3b000a))))))) (q (q (q (q (w 0x2bba504c67f1411 0x309a577c67f0b06 0x7342b64b3b9702 0x2d2648c8218967b) (w 0x21324bfc97f1121 0x16d42ad49239246 0x23843d94b4d8b56 0x12843f048e18a0a)) (q (w 0xa3a5aac88f16a3 0xa942fa8bab817a 0x2fb61a1884c977f 0x27aa617cb5510dd) (w 0x22243e3885f0e42 0xdb40bb85210ea6 0x21bc29b849b0592 0x2d54443888b111e))) (q (q (w 0x22424f5c679093e 0x2224445885f125a 0xc1419b89a1125b 0x88c152835f02ea) (w 0x192c16482c70316 0x57c0b2815113d6 0x16cc2dc810b093e 0xb124f5c5b70b5a)) (q (w 0x27ac1a44c35854a 0x24d24f5c87917da 0xd244f581510806 0x1dee3bd865a93d7) (w 0x2ae261bc22306bd 0x2261ec497074e 0x281424c808508ae 0x147a622c0f10db6)))) (q (q (q (w 0x10945044b15962a 0x224442f888b06e6 0x19e444487c7110e 0x81c02b83b710de) (w 0xaa40048175066e 0x8940ac835f01ce 0x16cc2d682290446 0x62c0cb81950b72)) (q (w 0x193c29a864b02ca 0xd244f58c45185e 0x13e2504cbed093e 0x134c52b861b0c3a) (w 0x39c1528bbf051e 0x57c50482c9058a 0x27ac6228c2f0c96 0x127c1a48bed05ca))) (q (q (w 0x21405e80089413 0x1b6c5028499058e 0x8a41644c4581e2 0x1a6419f4c4d82b2) (w 0x1b741af469986ba 0xa94147861b0d32 0x16cc28c4c538582 0x2a3228cc61d08be)) (q (w 0x24944484c598b5a 0x19dc44688790ff2 0x1464302886f0cf2 0x57c62982c5032e) (w 0x3134073815505ca 0x27ac6228c2f0c96 0x127c5f68a090692 0xa33))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95),(22,9335146996416699236506),(29,9187577560622870315190),(36,774704907479539853),(49,126456051392551),(58,134154512908402),(62,788223404620783751),(70,986406528444915883),(72,1139547610090455154),(74,1072111384665053200903825645610),(80,38884361254312894697278548737881653390),(113,968386083359498375),(128,5679292589441038684265956960772106),(129,76169447916702587973591196),(141,623991300155740482326542794908),(146,846779545692643467),(147,1139531114798727325),(162,986402131471908998),(166,9150666052579047956630),(182,222104838832168),(190,11585118260682304167978),(198,1139540462124204220),(205,1089992620221554834),(206,8634058074443668545626),(208,55012618834602977764950150),(217,1974499),(233,17531121683048928624328710),(234,32038452888361113923944458),(235,32038674276311596202786826),(242,1139547611231699154),(245,1053946229137170570),(261,12282282122),(313,34456489031063754745643026),(314,34456525915544702910005266),(316,100617461874835),(328,73146911988719982226849931),(330,911199133549191299052908453996),(339,990912328639307915),(403,102814740267142),(420,12214329403),(433,216059672625224),(444,25995004526041467670028294),(445,8929206035155875651785),(447,1925198),(449,93695994050526330485137446),(452,4665484109443757495728421985124487),(453,977398780709625990),(455,1035947225669755014),(464,124523196739434889154707464),(476,27506161805062804009533446),(479,8634067138824709456076),(497,1630361895557636173),(501,198465338834984),(505,139102919409821),(510,1049465171377447046),(513,100617059221639),(514,114852675792886373922201660),(516,118207567044679),(517,91276814245717717129936913),(523,66196621656182437750923407),(533,132505379938511),(534,9335151499467107565724),(535,1094493471136465043),(541,131955422773392),(542,76473745672675772358877330),(595,119311441690777),(609,616559426281308061827919740976),(614,136904030486741),(626,79169199677487),(634,138553297944732),(635,1139539913039519898),(640,15717511525130361974661126),(652,9297947226653260767291),(671,13208413748962376736809),(672,37783396483989687744757812),(673,1892458),(679,93698170950976262201860146),(687,76473192009122789901680778),(690,13651113095330943262770),(702,316943783365179566349508534286),(706,9335174031210079281335),(710,37783101318056363772248104),(711,1139540460714762419),(722,130871532991395295157149734),(754,517286693199637728055689100903967705489437),(773,9335174031210683580598),(788,9150688575525389566132),(800,8486470663288824971407),(806,136905573933257),(812,1878064824006098994),(826,8117553791813956362419),(829,237503102304318),(836,213856219643910),(837,2941243),(838,100949106390486919353589774),(839,213308745809960),(840,213310893555784),(841,222652312666118),(842,224851335921670),(843,224853617901608),(844,5111645122103993079951618179563662),(845,1914089222441615402),(846,3099395317538511470598),(847,2842939),(848,3547451),(849,1859759),(850,111225898279992691517685777),(852,3514641),(853,3547409),(854,3449113),(855,3514649),(856,38689094494803009225408526),(857,105565331505215),(859,3416349),(860,3514653),(861,3547421),(862,1139544862318362829),(863,220455571390504),(864,129661131472797063147208712),(865,3187043),(866,139104933011672),(867,3186983),(868,846779546028163211),(869,7505387898412236316570225952514146),(870,103366643761291),(871,11843088944889862635558),(874,166584602312766),(876,3547439),(877,118209782169742),(878,106114953126063),(879,17833685210871661313736710),(881,136355885326525),(884,3547447),(885,792320314938127972791719682073),(886,38689094494810157191938074),(890,114852675792889122835365948),(892,136355885244595),(894,79172421165135),(897,3547457),(898,218258695880776),(899,134156726853683),(900,222656742391880),(901,11806479192865622130736),(902,94905289007684416478355482),(903,224306009833544),(904,12215238719),(905,1544791853705740358),(906,826976288808761382545797021775),(908,3023183),(911,3481935),(912,3514703),(915,3383639),(916,1544798451580813394),(917,3449175),(919,3514711),(922,3383643),(923,3416411),(925,3514715),(927,2842959),(928,2596428236361126785952045410631750),(929,96718788228421268221132829),(930,316944992291134308760995618878),(933,3023207),(934,1974374),(935,3449191),(936,1094477526070509718),(941,2292179712603247737977171568050193),(942,1094495120404332698),(944,8634112159971199967296),(950,9003105606939157643476),(954,316950433158366397339200348177),(955,3481963),(957,13688060632172052971580),(958,3039535),(959,3039595),(967,36573880323514957748928556),(969,76473708734147778764562586),(970,3088753),(971,1053937981860438171),(973,85770296107069),(974,599229175598864247485581377675),(975,316950433158366405036788400176),(977,209465555796030),(978,990912328303329419),(981,4722789856972907184176),(982,963870386017198219),(983,38690238436163497690366014),(984,230906032537662),(985,233105055793214),(986,2596433186609757704566984049025086),(987,990912328303599755),(989,864786795631353905),(1012,1116976274834137143),(1026,13577366650333306880080),(1027,105565599940671),(1028,38689094494810157191938090),(1035,1080959577744744497),(1037,9150422825756194070571),(1046,329424239422056211502017984732948494368794),(1047,9150404751430072582169),(1066,8929206021953145167936),(1103,40213893416909664665295346865459920922),(1112,1094495120471548102),(1113,95667176218673),(1114,14832836817),(1115,3383655),(1116,316950432457200961457880449066),(1117,2941231),(1118,136354877808745),(1119,4612109392530649776157),(1120,846779546229465235),(1121,3449209),(1122,2596448044912875706036737603469359),(1123,1117012018828288152),(1124,3481903),(1125,3383599),(1126,13872496542763753201752),(1127,235304079048766),(1128,227057741840446),(1129,38690090808160015501213752),(1130,2596448042192239092483072089964566),(1131,316949223900487379383126261798),(1132,3383611),(1133,3099395317540793450536),(1134,38690090862203211029659704),(1135,3481959),(1136,316947410622438425180156444710),(1137,316949224343254281396377288766),(1138,13614273622888241627184),(1139,202868486029374),(1140,316949224232528776009104212016),(1141,116562259992721),(1142,37480722275684918531293224),(1143,91277699689437103546294314),(1144,133603213631638),(1145,21270183513565901021192847237761589262),(1146,1094478076094898346),(1147,96718788444595699803684911),(1148,9150634525731381903510),(1149,2535581007247460636867287574519822),(1150,91277847263391892245962766),(1151,1094477525801844870),(1152,11437526296992653131814),(1153,2332732148481149351820365128089614),(1154,109962371203209),(1155,118211527385238),(1156,139104596893867),(1157,16711065705),(1158,136904768675993),(1159,1139547611231568050),(1160,1121530463808848073),(1161,12655042961844489355320),(1162,11806492703664571375664),(1163,316943783365292170086168641550),(1164,2744623),(1165,3449143),(1166,3121473),(1167,15975159617400802197542),(1168,3416379),(1169,16913006721),(1171,76473708765686170228523181),(1172,80273946493006),(1173,9335169527061367193780),(1174,5111761502068838849762031684780058),(1175,11745247375),(1176,9597206574),(1177,1253440),(1178,14698111110),(1179,599232499111764944048062873743),(1180,36574286084320138648584217),(1181,986399381082292371),(1182,8486466149785069477952),(1183,176480206962750),(1184,9003105586046356045971),(1185,2810191),(1186,139103053766856),(1187,3416445),(1188,136905573982361),(1189,1121529912374952103),(1190,153522700935622380045549748238),(1191,136352327213111),(1192,136352328237113),(1193,106115422896301),(1194,1139516821147631770),(1195,120409073827982),(1196,842269349062525062),(1197,842267148361449518),(1198,113809252540550),(1199,12550627462),(1200,96217603424395),(1201,102816082477195),(1202,12214345791),(1203,12886392895),(1204,113811198787734),(1205,132504104698031),(1206,2580791),(1207,18136064257745605194104854),(1208,1139547611231699122),(1209,103366642786331),(1210,3383631),(1211,227808473537925018619830550550),(1212,136352327803005),(1213,1139547611231748312),(1214,136352327802993),(1215,16913465473),(1216,16644964481),(1217,16644571265),(1218,133605831188693),(1219,1544791853705510950),(1220,257522661479598424338324570134),(1221,1433678),(1222,8486484121853924925523),(1223,8929260079443331440723),(1224,1134992872366907451),(1225,8486340029205837258813),(1226,9298212941231439749181),(1227,13208413754460270542886),(1228,128650578813027),(1229,869297544702107818),(1230,102816619348115),(1231,3481969),(1232,138553096110173),(1233,100615649869962),(1234,3383659),(1235,133605831123122),(1236,96718788228421268019732497),(1237,76473487157030168680571050),(1238,3449203),(1239,1418697662014308402),(1240,995415378779332754),(1241,11621966739224950030378),(1242,8486484158686758821927),(1243,3039601),(1244,986406530055766216),(1245,10402971706),(1246,968358591810584710),(1247,14429642890),(1248,9335106460720444039306),(1249,139104597278893),(1250,8633918497494601515146),(1251,134156727500975),(1252,16712106089),(1253,1918659564040838266886),(1254,32340684347767820887670790),(1255,3416435),(1256,11677458491),(1257,91277847263391892178780174),(1258,16643465271),(1259,132504104689837),(1260,35063091988392191936053318),(1261,34760417784597621097512998),(1262,316932297389292595607324934158),(1263,3121521),(1264,14020628948305098670140),(1265,284744949599716521441556217878),(1266,2973999),(1267,7933045820878297940102),(1268,100949253964441708053258310),(1269,6457058567309442408507),(1270,9298244486775166017692),(1271,120960977617083),(1272,73450730012249808406995078),(1273,73148055835466941607329927),(1274,1695856),(1275,1581072),(1276,13208332681418425950255),(1277,31131758528153741401669642),(1278,8634062630277010899082),(1279,96217603424391),(1280,128107534688406),(1281,96718788480624496822640688),(1282,118209245298823),(1283,15503646855),(1285,53174251825758666165099982740552925240),(1286,153522700935649406041897353242),(1287,1139531116342493384),(1288,950362337122140307),(1289,1139531664621740211),(1290,12885418031),(1291,267427389981714209783853473818),(1292,68312389450507019835555954),(1293,139104060407989),(1294,1974378),(1295,9335169527061367455956),(1296,5132053817913626334644123978662043),(1297,94904919870141509616984090),(1298,13355929156954310008879),(1299,3416427),(1300,1103514963975757970),(1301,12886327359),(1302,35063092006408789468790858),(1303,80274080784522),(1304,120409074057386),(1305,13892731023),(1306,9799082127),(1307,118210855911559),(1308,1187864),(1309,62266284428242797739458694),(1310,83568722632727),(1311,1139544860908855483),(1312,1080943079768596527),(1313,114852675792884724251983932),(1314,136905573990505),(1315,9150449786876590481433),(1316,15436898475),(1317,111225898334040836727767088),(1318,7084252354570109820987),(1319,118211594215559),(1320,121510599164104),(1321,936862535503896711),(1322,1139547611231781052),(1323,120410617782426),(1324,120410952851598),(1325,134704738697353),(1326,968389382498336903),(1327,8486321992267675230262),(1328,9335151511563211866284),(1329,196624),(1330,1094498968963571890),(1331,136904768684149),(1332,136903694131305),(1333,626471413208682846405227020459),(1334,16711876713),(1335,1094477526070542490),(1336,133602609111123),(1337,869297544030929050),(1338,139104060383445),(1339,981890284097585215),(1340,1135012671428460607),(1341,9039899997201130422428),(1342,1080992019110371495),(1343,1121530463741853863),(1344,8154384215269987958920),(1345,1094498968359362743),(1346,316950433453550339013697060920),(1347,38689094629935189986885658),(1348,103366643826845),(1349,130304812941480),(1350,76171514204273412018700455),(1351,1135037413930541228),(1352,120409141239986),(1353,13356005721448725102666),(1354,134702725243050),(1355,287236849347507371761057022026),(1356,1099011914909311159),(1357,133604756594739),(1358,102815746965565),(1359,8966176068551893532811),(1360,959381633421082768),(1361,228707009282110),(1362,113809789468811),(1363,111225898316026438285582384),(1364,8966176068551625236614),(1365,574464631013412292564383563910),(1366,38689094494809606832078874),(1367,38689094494807957900247062),(1368,316949223531480426020239458329),(1369,118761685926023),(1370,316950432973840415854866948125),(1371,132504104698025),(1372,8486475169637500305608),(1373,8486470663288825380953),(1374,13356163207),(1375,623996742240588306150480822446),(1376,1035928531555958952),(1377,13208413754460270772294),(1378,116010759110803),(1379,1121529913046130869),(1380,38689094494810157191872538),(1381,1121530463808970968),(1382,1139547611231781084),(1383,1080992019110232231),(1384,232759326963785821503552569414),(1385,14020628948305098539068),(1386,9298276039463033012434),(1387,891425031574052344718489616454),(1388,136905573965977),(1389,139101174456496),(1390,12953452605),(1391,316941063208429076372567580701),(1392,74962293209714411527602344),(1393,1612380482799722594),(1394,1139547610761617589),(1395,21542993982),(1396,12282380423),(1397,16107184193),(1398,12282159242),(1399,37783101309060161110409278),(1400,4722789856972907151408),(1401,981904030141407383),(1402,133597307232307),(1403,1053937981860438159),(1404,1139543209829425321),(1405,309520072839564486373655674928),(1406,104576031423286146071388186),(1407,134156726722611),(1408,2454453832017956928785391987032082),(1409,264944558653512676857186967592),(1410,12282380435),(1411,16308953235),(1412,1139540462862344379),(1413,1139531665762771132),(1414,100617260769449),(1415,1508769654561849426),(1416,100949106390483070995275783),(1417,34759974995184208725999622),(1418,1715928639545819174),(1419,17780534069267299817583672046115242063),(1420,4722789856972907184184),(1421,198463056855046),(1422,1085484072456257681),(1423,2332744531810993868252225357930575),(1424,120960977551547),(1425,9335151511563212128460),(1426,120960977551387),(1427,9335174027361318961352),(1428,4908912642396202648349303235002568),(1429,38690238337060664240463920),(1430,14161469587),(1431,118211594076231),(1432,968389378673074311),(1433,118761685926041),(1434,139103053611165),(1435,200664362090536),(1436,940873120095347694268727517276),(1437,9187460452737296728210),(1438,13355929156955920621615),(1439,62476312257366017395436919340032163912),(1440,1139544311555875029),(1441,1139544311555596466),(1442,1012735900909727103666564030482),(1443,1067481768373346442),(1444,12359597778953730048014),(1445,1040450275608510665),(1446,128106997809320),(1447,133602609111139),(1448,83571004612695),(1449,1139516821147566234),(1450,136349643120727),(1451,1089975025887764626),(1452,73146911988722182323912850),(1453,8929066404872709161106),(1454,11437787504121840328726),(1455,1139544311555645621),(1456,1058449279075721355),(1457,100615717044371),(1458,846785747288966696202599587919),(1459,1053958323832209555),(1460,103366958029716727928578070),(1461,70729097265498520244568235),(1462,1058452027854921882),(1463,1666447868389384242),(1464,9335169527061703000269),(1465,70730278001249820706291850),(1466,599233709292125307270466224332),(1467,133603213631654),(1468,1139514622124392616),(1469,16712007797),(1470,16712106073),(1471,1121528814004502732),(1472,136903762043084),(1473,837765199746654363),(1474,136903761952921),(1475,136905372664009),(1476,96718788498638895332155448),(1477,11806492736650255753264),(1478,139104932921525),(1479,1139539913106481325),(1480,1139547609687875765),(1481,76473229078274415552733371),(1482,8929070911221921120426),(1483,16242270435),(1484,38689906390261073732845630),(1485,842273746773524627),(1486,1135041812513849533),(1487,136904701575337),(1488,1139547611365474472),(1489,842273747645841542),(1490,1094498968963268755),(1491,9335174031210750632136),(1492,8892393620597372199057),(1493,1089987120784113843),(1494,130306826453197),(1495,9335174031209609765079),(1496,120409141239978),(1497,986403230916870298),(1498,1094478076094898330),(1499,1121529911972421813),(1500,1139544862318100653),(1501,76473745663681218024734920),(1502,76473745663681217957617864),(1503,134704335896755),(1504,106115422879917),(1505,8966153550553756844200),(1506,1080992019110232241),(1507,139104932790485),(1508,9187564044322335940742),(1509,1139544861915447469),(1510,1139516821281800360),(1511,139101174472872),(1512,995415378108162204),(1513,1842034374364004401),(1514,1139516821147631786),(1515,36272091640008665385730100),(1516,121510599155912),(1517,1094493471136735379),(1518,1121529913046393045),(1519,1094495119531794579),(1520,851282596369686674),(1521,12282380441),(1522,1094478076094660755),(1523,13355924648406880313355),(1524,1089990971155439762),(1525,3039575),(1526,12885418043),(1527,1080994218402029740),(1528,103367400751576146292432918),(1529,8965964399367460831366),(1530,12802319643320634392602),(1531,12282282035),(1532,139104932790453),(1533,9335174031760506552529),(1534,1139544312226742453),(1535,2974031),(1536,1139544858761240749),(1537,12953550897),(1538,1135041812513890484),(1539,9298280542513307263156),(1540,136904768463029),(1541,104575551798932480008347677),(1542,931005870027791523546487750760),(1543,116008611299462),(1544,116009685147786),(1545,118207835914375),(1546,972895730904776839),(1547,114852675792881974466011165),(1548,1058448728715903115),(1549,1747432393037717551),(1550,1819489987075645487),(1551,120410617757883),(1552,102816485294234),(1553,133605831155925),(1554,1139513521471725722),(1555,981904030141407378),(1556,1094478076094881962),(1557,1121529913046163637),(1558,103366643761299),(1559,136353804386393),(1560,888879638002563292213115723846),(1561,8006855307475160670265),(1562,134702456807590),(1563,106115489980583),(1564,7933036814230610911367),(1565,1139531116342476954),(1566,8597218685024632193230),(1567,986403780672282771),(1568,1630433364417462314),(1569,1103514961828012178),(1570,972895729294368922),(1571,972895730300936330),(1572,255045269358192319330250965014),(1573,15975159617400802197518),(1574,100617059254422),(1575,13356577678601401155658),(1576,941365585442832528),(1577,338961948975591245172476311340723790299278),(1578,9298023808193931870364),(1579,9298023808193931911324),(1580,76171514204267911105077415),(1581,6899906535768877908119),(1582,73148055835491134084399250),(1583,98416425255046),(1584,8966135548799832473746),(1585,124258908258418),(1587,8486470663288824971398),(1588,69521315270132641979064454),(1589,11179006164834193850394),(1590,1017933926738837618),(1592,1094498968963571893),(1593,128646820257835),(1594,18438037404183536125165574),(1595,1695850),(1596,968391031765778567),(1597,128655343083563),(1598,1630427866859126826),(1599,73147133372170714242826386),(1600,1925222),(1605,1040449725651321031),(1606,8929061901823508660370),(1607,599232499111764944048062873734),(1608,12282150951),(1611,13651113095330943262802),(1612,4126065296593937667808633925267422491219148826)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573325,get4 s2573325 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573325 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd7c492c33702e9 0x62c28c86270446 0x39c0aa8c53058a 0x192c0af82e5189a) (w 0x2fb44f58c45185e 0xd7a28cc49f0692 0x282612289eb866e 0x2d41474c4582ea)) (q (w 0xb12626c2c9058a 0x14644084c658446 0xd0c49945198696 0x2fac2f745198a32) (w 0x1b6a499c44717e2 0xe9c3274beb92be 0x39c4ce4c6f892e 0x127c3278c2e933b))) (q (q (w 0x32164af81589907 0xbf417f81df18bd 0x136c26989a0990f 0x95c12881749913) (w 0x2bce2488af29927 0x2e2a5a8cb5110dd 0x19fc5254b8b8d02 0x1bd633e86f49497)) (q (w 0x2fc2521c67f1485 0x13f438a4bf189f6 0x2d9627e8b648e2b 0x249a619c34f1865) (w 0x12a4637492782e6 0x1ed627e87b498df 0x1baa3bac6870ee9 0x1a0c47146eb868a)))) (q (q (q (w 0x2a1633e8a8491c7 0x2caa4eec34713b9 0xd0c45c4b2b8686 0x2b4627f8ad09173) (w 0x2c5a462c3471189 0x19fc2614b1789fe 0x2561a580948987 0x279a1bdc4a906f5)) (q (w 0xa1c4a049e78b72 0x2ce63418b389283 0xa425c9c4e71725 0x1a1c3754291800e) (w 0x1d1627e87448dd7 0x2caa481c4ff1205 0x1a0445c4b2b8d02 0x2c7e27f8b1e9173))) (q (q (w 0x23ca462c6871189 0x8042d048f38cfe 0x14c26583da8b43 0x269c31785fa992b) (w 0x2cc600f8b309937 0x147a0f5c1eb0455 0x16b44084c9d8a0a 0x328619a835e993f)) (q (w 0x9e2651c3730a41 0x24d40ac427981ce 0x9e613c8174994b 0xb1c00480bd18cd) (w 0x32a605c828e994f 0x32ae1478005033d 0x327a656c1550591 0xe3424d4caf8696))))) (q (q (q (q (w 0x32ce00f82c89963 0x32a265ac19714fd 0x32a60ac82c7054a 0x20441a482291959) (w 0x249462c42298696 0x31344e885b70316 0x2496154834905ca 0x21bc1b9842515a1)) (q (w 0x222c3e3885f110e 0x10fc6088057076e 0x3c416081510c06 0x21e2568c3490a32) (w 0x42c49a89a1125a 0x81c5688159125b 0x16e43518225032a 0x1a6419f85b70b66))) (q (q (w 0xaa4492861b1022 0xc141a4834b05ca 0x8a60af81650452 0x3c46268c230965) (w 0x32d42ad82c902e2 0x19241d785b70d46 0x8a432588110d33 0xd241a582e502c6)) (q (w 0xb22114ccaf06be 0x8a44264925996a 0x261c5b242298686 0x19e44c4434386e6) (w 0x121c2f0851c930f 0x230c395874f119a 0x10941b984110e3a 0x24c4447888d10de)))) (q (q (q (w 0xd2c33c88bd0f8e 0x222a1a5c0650a32 0x244c24545e1995e 0x19e433b83730a6e) (w 0xd7c0aa81ea9227 0x2fb41a482e50592 0x158c56149318b66 0x1c7c46f85c7081a)) (q (w 0xdcc245872d133e 0x223c444886f084a 0x19e433b88bd10be 0x221c3e382290a32) (w 0x1440ac86db0192 0x59449880850456 0x16dc5f683490bc2 0x22ba2b1c5b90b66))) (q (q (w 0x235a2e3c89b0a6e 0x10944c548d78cee 0x24c65f681650f8e 0x329a4c4ccaf1116) (w 0x31660738ad1800e 0x2d1424384410e1d 0x1c8439786c1111a 0x1d4c61880f9160e)) (q (w 0xdcc46b8521130e 0x221c3f0885f10de 0x19e433b888f117a 0x316404f83490a32) (w 0x65c0ca81770452 0x2fb40b183490ac6 0x27e2dc85e11312 0x21423189350db5)))))) (q (q (q (q (q (w 0x319c24d8ca708e2 0x2d160cb819501e2 0xe3449a836708c5 0x3c46338b450db6) (w 0x654004886f010a 0x16e41a48563032e 0x3246524b45813e 0xdcc1a1898710f2)) (q (w 0x221c42f888d0696 0x14645a28483117a 0x654114819702ee 0x16e42f083490ac6) (w 0x1a421a1cbed02ca 0x1b04243863d08d6 0x3e439787910d12 0x22dc61880cd01a2))) (q (q (w 0x265c4c388d70ea6 0x217c0048373007a 0x19dc45e88870fc2 0x25143d2403d8cf2) (w 0x146401e402d805a 0x27c2f0898902ee 0x65c5f681630452 0xd242b181950b72)) (q (w 0x24b201ec229111e 0x16cc1af8305188a 0x3c416386db04f6 0x158c0ca818b195e) (w 0xd0c2dc8bed02be 0xf443780850692 0x158c0ca809f0012 0x26a01ec9d10692)))) (q (q (q (w 0xfac2a2409f80da 0x34629785fa819b 0x323207cc5d70c91 0x6d40cf800501da) (w 0x6540044229989a 0x3b400443438416 0x9e613c83428697 0x217a2a2c93113a1)) (q (w 0xb1a2b1c7c7084a 0x31922f0c649054a 0x32d4162469184f6 0x19ba360c27b0c3e) (w 0x39c5b14753867a 0x314c34c864a8f4b 0x16f41728223058a 0xd240ac80dd000e))) (q (q (w 0x2744042812f02be 0x1a66447803d17da 0x9e246bc1510591 0x92412283490d32) (w 0x9e601e89d117da 0x1a6643c8bf110dd 0x14d45c6492d911a 0x267c4bb85cd1342)) (q (w 0x21bc3968115088e 0x223449688790ff2 0x151411685190cee 0x1b0407880c904f2) (w 0x5d40af83490b7a 0xf44e88249048a 0x5d213cc88f17da 0x223c65a86c1854a))))) (q (q (q (q (w 0x92413c82c9058e 0xf41a48bed048a 0xb2213cc5bd13a2 0xf41a489318446) (w 0xef4262497793a2 0x221c5b4886e930f 0x16dc2dc867910be 0x19dc2e6876f0e4e)) (q (w 0x274401e822d0a32 0x25dc07880c90a8a 0x16dc44343498692 0xd2429b89d10a33) (w 0xef42b8427984f2 0x93413c888a8693 0xf601e89d117da 0x5d213cc3b30071))) (q (q (w 0xbf21d9c3250646 0x5cc4cd85458f2e 0x167433846798646 0x326c0c8850e8e4f) (w 0x16743148bb88f2f 0x141458a865a8c53 0x16324bbc6770b06 0x6d45bb458d8852)) (q (w 0x70c17d49899786 0x2c5613b817493a3 0x18b25a2c2451781 0x181c4524b6388ea) (w 0x13744414b699152 0x8741af48839002 0x1bda4cdc3231336 0x9241af46f78d7e)))) (q (q (q (w 0x2fb629b863e9773 0x24ee099893b05f9 0x1402618c0bb0c05 0x50c0a080bf0182) (w 0x314e22a85f88287 0x314a62cc4551565 0x277c5254c658c0a 0x2e5c2bf49df9486)) (q (w 0x2ce0598302972f 0xa0c5bb8025058d 0x63c58a82c6991b 0xe945284ca5804a) (w 0x249a653c499093a 0x249e19281dd11ea 0x18aa656c4c908bd 0x18ae530892b17de))) (q (q (w 0x193a657c0211965 0x1072659c3ab0752 0x9dc316437d86fa 0xa0417d4cb78506) (w 0x181c29b89769973 0x18ac102892a92ef 0x2dee5bd85ea8c57 0x2c5265dc3b709b1)) (q (w 0x32f616382c90322 0x1bd265fc2f106bd 0x197237ac67d0f46 0x1cec3d084bf14e2) (w 0x193a3d1c8cf11a2 0x301e2a98a71980e 0x2352660c54d14e1 0x235616c84a101a6))))))) (q (q (q (q (q (q (w 0x17aa661c26d0575 0x11d4559477b8ef6 0xbf2316cc050c5a 0x1c842094cc5865a) (w 0x1543ae4cc7919e 0x2d9c2fe4cc980a2 0x10fc4d782ee9997 0xf426a84cf0216)) (q (w 0x21840c08820935f 0x5dc2d4820b199b 0x30405f89ca999f 0x86c0338093027e) (w 0x1bc437988c90d72 0x19e118803d05da 0xf642cd83ef0bb9 0x19342ee40938b4e))) (q (q (w 0x135433489450cce 0x19c085811510ba 0x1f0c0b187dd199e 0x69419c87f3060a) (w 0x202c0e6800b0126 0x154c2d388630b5a 0xcdc19a817504ae 0xde2033c329106a)) (q (w 0xe5c1f2848508d6 0x15b415f85ef0bd6 0x26b4291851f0ae2 0x1bbc46f87771236) (w 0x9b428282e90de2 0x2184287897110ce 0x63c0c988210512 0x20d4431803d02ee)))) (q (q (q (w 0x42c63540938016 0x19c6678159042a 0xcc00b8019007a 0x20d40e680930382) (w 0x169c43185ad1016 0x154c12b83050652 0xcdc19a81750012 0x19b42ed8648802f)) (q (w 0x24e07884b280cf 0x17aa033c06706bd 0x2fe2828b3d0efe 0x1df410a419384da) (w 0x2e8403342318bd6 0x19e1af8251156e 0x32a40d14379979e 0x12cc01b80e90382))) (q (q (w 0x10d40478163000a 0x10ac2d68cb306d6 0x186c31285a90bba 0x1c324864f0cca) (w 0x19c2a98329000a 0x19221ecc37904ae 0xf450b43ef8c36 0x217c1de88788857)) (q (w 0x15c0aa8c66890b 0x28dc24e45db8006 0x118c2ed800901de 0xc63345db9766) (w 0x3262326c463026e 0x20b23bec921139e 0x86c20881810a36 0x1c6e3be86d10e36))))) (q (q (q (q (w 0x1df601e834d1039 0x20ec3df806f0e35 0x325c3e7477f8efa 0x1c6e3be871b00de) (w 0x209c44b826d135d 0xbb437789ad0e36 0x1df4267843f0efe 0x1c6c0e688388e37)) (q (w 0x5c3be889f0002 0x1934267812f087e 0x42c0a881531952 0x10e425983f90bb6) (w 0x314432781e71022 0x17742d6841f1966 0x199c33286250b52 0x58c2d586490c0a))) (q (q (w 0xce419b8329060a 0xf6412b80670b4e 0x5e1bc855307de 0x1774659843506d5) (w 0x95c03386650c4a 0x5c32483790aa6 0x19b200bc3790aa6 0x73441440678652)) (q (w 0xf41c14379903a 0x85c48c840e8707 0xfe648f867a87b3 0x115452b8ca709a5) (w 0xe9c1d788b08bb7 0xe8c1d488b08c9b 0x241e88c3c8747 0x22c42fe8527016a)))) (q (q (q (w 0x2f6423e898518b2 0x176c3ae864d06d6 0x1c6e22a84d314ae 0x1df601e867f0f65) (w 0x86410a804118e9 0x1bb601e86ec8eff 0x240428f86050e0d 0x230c48d874f0c7e)) (q (w 0x1f1c47286a48e0f 0xb8446247cf90be 0xd5a3eec7e1185e 0x9ac15f47f3846e) (w 0x20b6311888c9017 0x1f1a44fc61f1119 0x1eec42948e580de 0x1a1445347bb9482))) (q (q (w 0xb5457849198d0e 0xc940ed88f4923f 0x2e4c2d98b82935f 0xa0c2fe4a178afe) (w 0x1a8c2bd81e8946f 0x19fc212879e95e3 0x2e4e5fa84c09707 0x2c625d0c00111a1)) (q (w 0x2f4c3c64b198002 0x91c125817497eb 0xa745fa861498b3 0x30440f18a9498d7) (w 0x2a0c4788b771936 0xb2263aca990506 0x313264bc19901c2 0x3c0c44c998bbe)))))) (q (q (q (q (q (w 0x61a0c4c215042e 0x1b1c0c440138026 0x2c5416241878d1e 0xa1456286028313) (w 0x333e3bb856c958b 0x1922668c03d11a1 0x333c3be4cd38a92 0x1e3c28f4cd58b06)) (q (w 0x336612186a499af 0x196c66dcba10f41 0x180c4d3845e99bb 0x338630f864a99bf) (w 0x1862569c4db15a5 0x1b1c3474ce388d6 0x284e1518a128d8f 0x2e825b7c60516dd))) (q (q (w 0x433d4ce5807a 0x2b9e573835899cf 0xf45114ce9845a 0x33ae30d866e9447) (w 0x2fb2676c26d0dd9 0x155c3284bed8d06 0x33c611b8b2a99df 0x147c29183970a8d)) (q (w 0x2cf45a7865a99e7 0xf40e68808969f 0x283601e8a0c9013 0x17ba67ac2611011) (w 0x141c671c5eb19c6 0x1a3c34b86c30f1a 0x33de286860a8a0f 0x19ba67cc54d0c91)))) (q (q (q (w 0x71410a4cfb928a 0x33f605e8288838b 0x14ca67fc6210cdd 0x2c72680c5af0a26) (w 0x7341744b1d886a 0x96412981749a07 0x2cae0008b2a84a7 0xbb417480a904e5)) (q (w 0xa945464273807a 0x14142f74d0594fe 0xfbc1d78bc49a0f 0xebc59a4bc58d8a) (w 0x342636283ef19d6 0x189c2ad83af0c95 0xa8c5304d0b971a 0x23da686c1730c4e))) (q (q (w 0x9ec5a1493f927e 0x190c23686169687 0x2cdc2c9446d8c7e 0x2cde1f285928c2f) (w 0x2982687c78d19c5 0x289c2b84d118c4e 0x33ca689c5051546 0xb1268ac6970eb2)) (q (w 0xdc428e4d178546 0x2e961428ba49a33 0x3132512c3bd1449 0xb543f64d1b8316) (w 0x347e11a8a029a3b 0xd02092c1df0249 0x348617e830303fa 0x8fe168823f06b1))))) (q (q (q (q (w 0x27e2190c6f70641 0x348e3a786f786e6 0xee2fa85f70075 0x34961b585570c9d) (w 0x349e5e081fb14e5 0x11f465b4d29962a 0x234437d89a89a57 0x34be33f888a9a5b)) (q (w 0x192423b83af0965 0x12cc3274d318c96 0x1fa441787d69a67 0x1fa452387da8faf) (w 0x20be11b87aa8fd3 0x19c2523c61b0ed9 0x34d659a836b0b36 0x238269bc32d02e9))) (q (q (w 0xbea69cc18106e6 0xcc439345458a8a 0x1f4416a87bc9a77 0xd5c1aa82351a7b) (w 0x1542bb8b469a7f 0x211c03787c0968f 0x2bc24080c69a83 0x1ffc18d88a89a87)) (q (w 0xd601a81089a8b 0x2d260c08b490d19 0x1c9a6a3c2610dd9 0x64462647278676) (w 0x324664882189a93 0x226a5c5490c9d 0x2c545604d4d991a 0xd5447b8d449a9f)))) (q (q (q (w 0x5d458a8cc49aa3 0x206e40d88a09aa7 0x24026aac0030719 0x2f5a6abc321052e) (w 0x8dc48f4bd78736 0x1a1c4174d598d0a 0x356e65b864a905f 0xfe26aec4851111)) (q (w 0x2c4c25f4d5f82ee 0x6046514d618982 0x358e1b985229947 0x20026b2c27f05f9) (w 0xb544344d1d9a3a 0x13ac3384d679042 0x35ae0e683489ad3 0x1a4a6b6c0731395))) (q (q (w 0x14144ed41198232 0x45c08c49db86e6 0x4665e38d24822f 0x135a6b7c61f0c91) (w 0x17cc32444d7887e 0x35ce27986709ae3 0x32726bac1fb02e9 0xcdc3144d778302)) (q (w 0x5cc19a8a609af3 0x35f615485fa9af7 0x35fe41f81cd1139 0x1f1c2b1806f11e5) (w 0x5cc12f48f390be 0x7344a64d8182e2 0x219411c87c2929b 0x158c33f89169b07)))))))) (q (q (q (q (q (q (q (w 0x222c4378891110e 0x414164491790be 0x361e0de8ada9b0b 0x19ba6c4c25106bd) (w 0x36363138d8b9a62 0xdf26c7c3731129 0x93c0ba437d87b6 0x6f45bb8a709b23)) (q (w 0x31326c9c171036a 0x57c19f4d959a2e 0x1ebc2e0863c9b2f 0x2f322e0c7b11186) (w 0x2f3630d8ceb1386 0x2d326cccc230ed9 0x155c2594b4d875e 0x366e1f786c51846))) (q (q (w 0x367630d8d311799 0x31d26bcc1731af1 0xa4633450d8a1a 0x180a63ac2c9093a) (w 0x35c26cfc2c50a5e 0x14a44584d718a4a 0x14c424e45298c9e 0xb0424985328a63)) (q (w 0x35c462985290c8a 0x2b52294c4551b3e 0x2efc3244d719846 0x368624886029b3f) (w 0x1e5e0b887970589 0x13426d1c52f0a1d 0x7344514da5876e 0x5c46a44da7908a)))) (q (q (q (w 0x353e4eb8d4e9a93 0x29c26d4c2770cf1 0x36ae2d78da90a56 0x36226d6c171180d) (w 0x241c0c64daf866e 0xcdc2ce82510bba 0x23e40d98b4302ea 0x2bca47cc5a9002e)) (q (w 0x367416485f90a52 0x1b142a6852b0a4a 0x12d2294c61b07de 0x12741d2852d1682) (w 0x30045304db18932 0x1b1457985f89803 0xcdc5e54db38c36 0x12741d284b49797))) (q (q (w 0x186c53f4db58932 0xd941ed8a529b6f 0xe1462384b5118e 0x14dc46948c78006) (w 0x2b040da835e988f 0x2cb46a64db9858a 0x1442dd857b1506 0xca447a828305fa)) (q (w 0xb240da8b149a9b 0x353a6ddcadb058e 0x124c1c54dbd9b5a 0x81412f4493804e) (w 0x289c1308b4e9b7f 0x234455188090f42 0x3604154835e969f 0x8e447386a49b83))))) (q (q (q (q (w 0x370e5468c4c91cf 0x31326e2c029033d 0x1592655cac11956 0x371e452889d16d2) (w 0x225c44986070809 0x3612202c8951136 0x2f3244bc6c51b6e 0x12bc256876d128a)) (q (w 0x225c2a6854b0a4a 0x5c1f786c50c36 0x254c6d48174895f 0x2ddc0c882830b5e) (w 0x1ebe2c187ae912f 0x2ddc6d4852f1935 0x5d25e6c5af0506 0x19e44d7c009135e))) (q (q (w 0x1436141850d0f2e 0x63233cc1e30011 0x4dc4d14d859966 0x11540cf8003195e) (w 0x2c1c0788c750592 0x1c3d28a3a9347 0x40c16447a5851e 0x46c13d80f11346)) (q (w 0x29c46e086488207 0x240cc820a9b93 0x37362d185dc9b97 0x252c25983651966) (w 0x275c16289890aa6 0x269c07880dd1a9e 0x36a40d988f11936 0x373e14185a90b4e)))) (q (q (q (w 0x32526dec5a91b79 0x6fc13c4c9587e2 0xaae1558d4284f3 0x1eea6a1c0f1058d) (w 0x9546c847bb841a 0xbae01e82ea9b23 0xbba176c03d05d9 0xf417442ef807a)) (q (w 0x23f601e88fc85d3 0x27a2346c4ff0d19 0x1a1c66c49e989fa 0x35e600b8d7899b3) (w 0x3302460c0b51181 0x1a1c47b4cc182e2 0x2a9e3418aa691ef 0x8fa4d4c3471351))) (q (q (w 0x5c6d6423f868a 0x18a60b986289b5b 0x332a5c9c03d1725 0xd1c68f4ccb850e) (w 0x15f61a6857c9a3f 0x2ab26acc34d1ab1 0xd1448f4aad807a 0x2b2601e8ac8923f)) (q (w 0x179227fc4ff1a71 0x13f466345e5807a 0x23ce01e88f2998f 0x23da661c03d1985) (w 0x13f457e48f7868e 0x340e01e8d0295fb 0x24ca68fc6851a3d 0x1a1448f44fb89f6)))))) (q (q (q (q (q (w 0x1e7e33f879e923f 0x285a27fc34d09fd 0xd345a449338b2e 0x13f627e8d60942f) (w 0x2a825a4c04f0f39 0xfd42ee4aa186ce 0x135427c8d3987f6 0x10742dd4d61889e)) (q (w 0x32cc0048a9f00aa 0x29fc30e84b3074a 0x2ddc646894b112e 0xa0c17e83250606) (w 0x2f345248c9a874b 0xbf41818323074a 0xb1c583815502a2 0x6221d2c28302c6))) (q (q (w 0x22520c4ccc11b56 0x2dca44bc8a71b8e 0x27f4230847306d2 0x4b454f87969297) (w 0xa0c28680091786 0x2faa286cb07191a 0x3c40a9813113e6 0x2cc40118c5c93e7)) (q (w 0x168426c8d729493 0xd9410581e300aa 0x193c51486250966 0xa040da81bd0c92) (w 0x2d4c17e8d2702ea 0x2b6c0b1815f0652 0x360431545a1802e 0x19b41528ac096e7)))) (q (q (q (w 0x31760bb82c2979b 0x35ce19a8d8106bd 0xb2c66f857b1b45 0xbf40a881310252) (w 0xb2e194828311ea 0x366c56685730a1d 0x7a26cecd9d1a62 0x2dcc1af4da383f6)) (q (w 0x231c2dd4dab8652 0x4c409480090332 0x23d417e80511382 0xca46d582830ea2) (w 0x231e0b1816501e2 0x36ec0b788f90c51 0x2eac63a4dab8652 0x174c2c74bab858e))) (q (q (w 0x2eac19a835f058e 0x1ff22c7cdab0b56 0x27cc6934dab822a 0xb241638dbb0502) (w 0x150432d4dc781e2 0x230c4a384df0c7a 0x1ec455186f505ba 0x181c01e8315150a)) (q (w 0x160c63b885e8a83 0x1e644cf8aa70d4a 0x223c45e88870c7a 0x26409e8b388f33) (w 0x1de43b886ab128e 0x2e0c03785cb15f6 0x22cc3e3885f0ac6 0x4f62c18607041a))))) (q (q (q (q (w 0x1e642d788890b6a 0x83445987c70ff2 0x59444788910c0e 0x58c4378b55111a) (w 0x16323b8c88b02be 0x1734309861105c6 0x163631e86430b92 0xf418a8583169d)) (q (w 0x163445e85430c27 0x1df43d8899f1186 0x1dc41d28839007a 0x1fe4106888b1166) (w 0x223c0b287c702be 0x21bc0b18b550fc2 0x1e7424245439122 0x1cb438f8413076e))) (q (q (w 0x217c03783730916 0x39c004886f0b56 0x1f1c064815101da 0x1dc62d3888902ca) (w 0x217c43c84851205 0x240e39484868f33 0x27f457dc0071691 0x4c40ac8903087e)) (q (w 0x217c03783730f32 0x2224282886f0b56 0x1f1c2d38771111a 0xba23b8c88702ca) (w 0x2b043c7826103e6 0x137c31e865b13da 0x1e8416e86a109c2 0x2a1433d86f50f22)))) (q (q (q (w 0x20e401e831519a2 0x1fe410688870ee2 0x181c0b187e102be 0x223c2d48891111a) (w 0x150c437816316aa 0x9842d4811a83e7 0x20e418a880909bf 0x7cc2d38dcf1112)) (q (w 0x1fe410688910a86 0x54417f41f382be 0x2dcc10285751b76 0x35cc194892b15b6) (w 0x161c0b6454382ca 0x18242d887091112 0x109c21482dd05c6 0x1734469863d10be))) (q (q (w 0x1ec446185c90d4a 0x217a16ec7b3133e 0x222447e806f0b6a 0x1b6416e88bd0b5e) (w 0x150c41c803d0cf6 0x1f1c106888b1166 0x2d543f0888f02ca 0x5d2213c88d02c6)) (q (w 0xca43148da915f2 0x182629a85dc8a87 0x1a3428e822d083e 0x1dc6037837311fa) (w 0x1dc43c7c5ab10bd 0x21bc282856d0b02 0x1d3c33d86d9039a 0x1c7c5518a270f62))))))) (q (q (q (q (q (q (w 0x169c444803d0f66 0x150c41c874d111a 0x1f1c10684270b4e 0x109e0f9886f02ca) (w 0x161c336830504e5 0x2a9c46986050b02 0x221c45e88e302f6 0x23f4037885f0b6a)) (q (w 0x19ec3b788c90d42 0x7341fc88d10f66 0x1a322a1c03d111e 0x1bc2e687718e32) (w 0x158c44388bd0f33 0x22242d885af10be 0x1f1c10688b30a86 0x5dc06482c88a87))) (q (q (w 0x2324395821b0916 0x1bc1b987b30f62 0x222442f8887039a 0x222c2d385ab0b52) (w 0xb2c41c803d0a86 0x2d540f984270bbe 0x5940b187c710de 0x1dc435241f3855e)) (q (w 0x150e6408888884f 0x14142b682130a3d 0x82c0968d268427 0x84c443852b0312) (w 0x1dbc45b89a511a2 0x160c45985350b92 0x22446de888b1b92 0x626444820d111a)))) (q (q (q (w 0x22cc08d85a91115 0x19ec404809504c2 0x20e401e8315039a 0x57c0b287f90312) (w 0x2224106889103e6 0x22cc29a87988237 0x372442f8563110e 0x169c2d885af1116)) (q (w 0x46c0b287c7041a 0x107208dc86f03e6 0x2c2464a84f307ea 0x372c10280290b76) (w 0x4a40968dbb0592 0x5440a989bb0262 0x1894172815f0b42 0x5c1948adb1802))) (q (q (w 0xf40e68d5e8313 0x22240c48839189a 0x5c44588b31ae6 0x62610681f30236) (w 0x127c3828441090d 0x14d42c8864f0ed2 0x172c1cf81f907da 0x1dbc04d80990d4a)) (q (w 0x1c744ba86ab0e56 0x1bc1b9868d0e46 0x16c42a1885f0ac6 0x1f1c45981890ac2) (w 0x194c446886f041a 0x7cc08d80171116 0x373c1d2411b82ca 0x202426f888a8313))))) (q (q (q (q (w 0x1fe418a820d0c26 0x217a0fcc8391122 0x16bc2d8891700de 0x1f1c41c803d0b4e) (w 0x22240af81f8873f 0x83408d8189073e 0x14a46ce418982ca 0x46c0c484af0c36)) (q (w 0x84c468411b83e6 0x2a9c3b788b7134a 0x141427d41898b06 0x7e608a880283e7) (w 0x223444889a10de9 0x364c0ba4213911e 0x29c21cfc2030646 0x21ea1d2c171037a))) (q (q (w 0xfb62458bf106e6 0x1a32257c583154d 0x109421344df884a 0x2d4445e88d2884f) (w 0x1fec08a887a8a53 0x164612488108a57 0xbc42d0c1550455 0x62c62682c50592)) (q (w 0x16441af81711022 0x2fdc3bd45918236 0x181c2c1850502ee 0x1e54466461392ee) (w 0xb0417c4771954e 0x6540048c85025a 0xbdc0ac477b9972 0x77c10f8aed0586)))) (q (q (q (w 0x235c17f421f843a 0x87c65c892f0ef6 0x170210fc03d1072 0x222c444879f0c0e) (w 0x8b410f888d1122 0x58c617815f1342 0x170601e8838843f 0x46c408821f06bd)) (q (w 0x181c3b8421f911e 0x222c44488870b06 0x30bc1168891111a 0x256c07082c28ee3) (w 0xbf417d899b0266 0x9140ba8839162a 0x12ba070c81106be 0x222c44488870ede))) (q (q (w 0x38401e88d11122 0x8b410f85910ee2 0x16dc447811b06be 0x20442d9811b1022) (w 0x150441c40e18236 0x223444587e10ff2 0x223c61783b31122 0x3842c8815f02c6)) (q (w 0x87e08d8c9e81c3 0x266c5bb40e181c2 0xa0c40886a31936 0x1a4436e8810895f) (w 0xd7c08d80e11022 0x46c25785c08a83 0x10a438440e181c2 0x2bbc11e816d07ce)))))) (q (q (q (q (q (w 0x22242c682e31486 0x1dbc0b287c70fc2 0x184446887910f42 0x14a4471829d1122) (w 0x223c61783050a6e 0x16cc070888b110e 0x58c2a0811b1022 0x38608d88110b6e)) (q (w 0xa0c2d687971581 0x87c07042e38b4e 0x222445e818881c3 0x222c443888f1122) (w 0x2b8c1624189911a 0x10a6459888a843f 0x20440c484af82ca 0x1a944db85ec8313))) (q (q (w 0x181c45e8261087e 0x224442f82c718ea 0x1f1c446888b111e 0x16c40b280f1095e) (w 0x18f2294c0e10312 0x230c04d863f01fa 0x1a943bc87730d56 0x8e43e440fd884a)) (q (w 0x14342944541912a 0x6540428bea8a1b 0x350c14082c90686 0x62c0ba458d81e2) (w 0xb1c16482770b23 0x3840788611968a 0x1d2c291450d8a1a 0x3f629b80fc8c7f)))) (q (q (q (w 0x62407080f11261 0x20f4309883a8313 0x184e01e8841107e 0xb0405e8b2f0a41) (w 0xa8c626828f02ee 0x1d3c29b8d43051f 0x1a4618286130f62 0xb14234817719ad)) (q (w 0x141413082671732 0x1bd432d85890b16 0x2da444e8897107e 0x1d3c2028691114a) (w 0x2a8c3d887a1139e 0x1016182861311a2 0x1ec43a7828f043d 0x171c4228505007a))) (q (q (w 0x22b445488a31136 0x14ec29c88da843f 0x7246ca81770a3e 0x15b4307860d07c6) (w 0x237c3bb865b0cbe 0x1df42c185050f42 0x226442188a119a2 0x87c20288ab114e)) (q (w 0x384286835f060a 0x14342e041898312 0xc144d08a42843f 0x196c3028c5302be) (w 0x2a9c116835f060a 0x224444480e10b06 0x87c468876f0f42 0x222c44381890a1e))))) (q (q (q (q (w 0x196c6328882843f 0x57c4008315182e 0xf407088d10f42 0x229c45085831086) (w 0x143c0c4821f115e 0x16cc29441898a1a 0x3604114421f8312 0x16cc2d88102851f)) (q (w 0x62428680e1043e 0xbac57f8c0a8207 0x346a0c4c8d90e6a 0x57c081421f82e2) (w 0x16d40b2813c8207 0x16bc44487f9111a 0x222c44888110206 0x84a09ec1030b6e))) (q (q (w 0x22443fc8839062a 0x3cc07589ae8427 0x16dc47887971b52 0x23ca202c5af0506) (w 0x222c41c88890b6a 0x20442d78165095e 0x384081813d080a 0x57c08185b71122)) (q (w 0x4f636c88fc8207 0x101641c88f31111 0x223a286cb4b06d5 0x14a62d581038206) (w 0x268443c84850979 0x13c3c18d610e76 0x245f589bb0bd2 0x95c0dc843f16ce)))) (q (q (q (w 0xb246a78c75194a 0x141407882e513ae 0x14a444385a71112 0x384081888d0c0e) (w 0x3692294c15f1122 0x2e642b8810b087e 0x1a8428281cd0e1a 0xf45518a270cf6)) (q (w 0x84c37a84db143a 0x1fe401e8607062a 0x20e44488887111a 0x14a4081881102be) (w 0x84e08185a9111e 0x98408a8a6510f1 0xc540e688091592 0x20e444887f91112))) (q (q (w 0x3842d388110a1e 0x57c109810305c6 0x40c2d681030b52 0x40e08d881081c3) (w 0xb2a109c0e11b8e 0x84c6a685b1118e 0x2adc6a7421381c2 0x84e07082130652)) (q (w 0x33144cd81510585 0x914124862b162a 0x84c070832915b6 0xb12161c2130b66) (w 0xb0c14188f5044a 0x38419482130b5a 0x84c0b2828e8427 0x22f464e422586be))))))))) (q (q (q (q (q (q (q (q (w 0x222c44688871112 0x36543d881770e9e 0xa3e10982250b82 0xa3c2d880f11755) (w 0xcd410988110236 0xb22112c0e1044a 0xfe40bb828f81e2 0xb0e41c8889039a)) (q (w 0xb0a165cb0d1581 0x46c2e0835f045a 0x268a161c2131022 0x3c40af82c9036a) (w 0x46c16185b106be 0x89611282131022 0xb1c41c8cf51111 0xb0e408811b01e2))) (q (q (w 0x217c3e388bd11cd 0xb0c2d881651116 0x204411283050b82 0x8b416e42258426) (w 0x1f1c19a835f117a 0x222c446888f0fc2 0x58c61785c102ea 0x87c0708a0902ca)) (q (w 0xba2161c2250426 0x8ac35083050386 0x21433d835f04c2 0xd0c124818b058a) (w 0x84c2e0883902ea 0x143c5a18b071412 0x38416182250b66 0x88c61a8a608587)))) (q (q (q (w 0x31140b983351942 0x3841128213043e 0xa3a16ec2250b66 0x143c5a18c450316) (w 0xb0c11285b305ba 0x45457e422581c2 0xb1c1828cf4851f 0x3c42c788f9156e)) (q (w 0x46c2d388891072 0x84c408822501c2 0x40a08dc2250b5a 0x38408d85af118e) (w 0x1f1c03788fc81c3 0x19ec36c8165095e 0x20e401e85b510be 0x145407085431022))) (q (q (w 0x16a408d85b70236 0x87417d40e18236 0x46e58a8103858a 0x84e1e8812f09a9) (w 0x8761e983d10b75 0x89614080eb058d 0x2a6466f866709a9 0xbf4181850f00aa)) (q (w 0xcc46a942c3953e 0x2040b542dd85fe 0xb0e14182c28103 0xb7616e81db1aa5) (w 0x5aa161c0070585 0x56403b804d184a 0x14a65d182fc85c7 0x11b22a1c6cf06ad))))) (q (q (q (q (w 0x3ac5cd458997ea 0x163e27584d28b17 0x21444258987108d 0x183604286da8b8f) (w 0x5aa307c73f13d1 0x12040a7461381ba 0x18ae1a38d2c8903 0x118c1b384711961)) (q (w 0x1a962238d068d23 0x282a348c69118cd 0x1e72355c8d10df6 0x2ec42948055000e) (w 0x1b2636485288d9f 0x1c3600383d30f39 0x211a39fc04d0db5 0x2e46184771927a))) (q (q (w 0x1dee28283488ee7 0x1cfe367873f1761 0x1d4a3cac26713f5 0xbcc1af47539386) (w 0x31e42318a5c8f2f 0x145244799800a 0x220e0978aa49083 0xdaa44bc1df0605)) (q (w 0xa042af48a998de 0x1c09a879c9157 0x22b61e684ce8f3b 0x2245bc1cd05d9) (w 0x231e26a8457009e 0x3c449a8c6702b2 0x234e0758c68919b 0xbb246bc3a70719)))) (q (q (q (w 0xefa46dc7650d42 0x8dc2e448ad915a 0x23ce28289d891cf 0x172247cc3d10f39) (w 0x60448049039806 0x24c60468302922f 0x10ba49ec471077d 0x90c4ef442f81d2)) (q (w 0x22c664588b092ef 0x5624c3c2651395 0x268e077899b8116 0x22124d7c7e9103d) (w 0x7c24d41f983f2 0x19fc45349b78046 0x26dc1c6467d8cfa 0xe3607886db0936))) (q (q (w 0x1f1c186856312ed 0x25de426888b1112 0x1f1a4f6c03d1711 0xc545c94a0b82ba) (w 0x29261de8001022a 0xf62542c15f09e9 0x3bc62f4ae380de 0xf46a387a295f3)) (q (w 0x29223d1c1150002 0xd9c2784a49839a 0x2bd425e4aff86ca 0xef40e68d030ae2) (w 0x44d2873511b2 0x40c086b091b3 0x2bd62a9864e8d63 0x2c3644485831115)))))) (q (q (q (q (q (w 0x21323d1c3150f45 0x5744bb4b2f861a 0x290c46c87a092ef 0x191c29385f89673) (w 0x2d2e2db88108a4f 0x2cbc4458b391111 0x16a442f88791696 0x340a597c4db0b5e)) (q (w 0x10fc13084bd0d3e 0x197430285f90bf6 0xc341de88d90f42 0x248c000884d1112) (w 0x143c42f85ad1022 0x136c59784f512ee 0x20bc40848d990f2 0x4186803d0b66))) (q (q (w 0x236442685a71116 0xef454948d9950a 0x236646c889092ef 0x10bc24c80f118c1) (w 0x25f448c8852885f 0x38e1c080e29233 0x3c409b8d550935 0x1d144444137871a)) (q (w 0xe324bec879071b 0x260c43c8a8589b6 0xa3c3fc4b2f90be 0x2a8c39b8889051f) (w 0x2ce64c18001007a 0x73408a830b1725 0x444487f9090a 0x21e459c885e969f)))) (q (q (q (w 0x2da608a87f89673 0xf45518737051d 0x136c59c4b738002 0x10fc4c18a849673) (w 0x217c27784ed0a1a 0x236459c8879007a 0x10fc01e8b2e8a1b 0xb94286850f085e)) (q (w 0x28c16a8b008a1b 0x50460583550536 0x1adc39b870303de 0x19ec3768ac90f56) (w 0x1fe408a830b1546 0x177c26d888f109a 0x2462051c001007a 0x28e28680a30b4e))) (q (q (w 0x169c44588bd0b11 0xf41aa8359060e 0x1f8214dc88f0ca6 0xa6c2c4c2e102b6) (w 0x19ec46887030f22 0x143401e85df0b5e 0x2364426888f1306 0x28e43c80a30002)) (q (w 0x1fe214dc36517a1 0x1436000803d15be 0x213444586870f9d 0x236436280a28d6f) (w 0xcd409b82888147 0x11642fd8b41085a 0xb942d4850f0bf2 0x4de14d88d90146))))) (q (q (q (q (w 0x26044448b7310bd 0x125c296842e8513 0x136c1448878885f 0x57c0514137826e) (w 0xd7a09bc1370513 0x188c371852d9926 0x4de05188d9026e 0x217a217c42f1571)) (q (w 0x10bc3e7c43f12fa 0xb9401e84db1302 0x204209bc29b026e 0xa2409b442f98e6) (w 0xa2612885dc826f 0x10fc43c89810a19 0x169c14d85af1572 0x28c0af813709b6))) (q (q (w 0x18ec31c81008147 0x236436280a28203 0x4de5a7884c8147 0x21e426d85ad1022) (w 0x73463e463b8b4e 0x10fc30288110bf2 0x1d1446e8a270b5a 0x121442f803d1546)) (q (w 0x1f8417080011112 0x136c447884d094e 0x260c27780a3093e 0x169c43c88d90c76) (w 0x2224147885e8c77 0xf426d8aa30e6e 0x18ec48c828f8002 0x238c54d86ec92fb)))) (q (q (q (w 0x221c08a830b087e 0x21343fc888b0a1a 0x448c803d111e 0x127c26d897d0b5e) (w 0x25f643c80a30c76 0x3c41308aaf1049 0x181465385fd0192 0x136c3a288dd087e)) (q (w 0x4444885f007a 0x223c3f082e10bfb 0x16bc6238886950b 0x129c3f082e1150a) (w 0xf4447884d1116 0x18ec48c80a3093e 0x446c897d09de 0x1f5c1ac44a790f2))) (q (q (w 0x5d41288ae08c77 0x188c5128617034a 0xc3c39c842d0eee 0x2e4c57e83050626) (w 0x12141ef83fb022a 0xa6c27987f9085e 0x204445a885f1112 0x11dc32984db0b5a)) (q (w 0x16f446c84a70146 0xb64412430f8002 0x444780e10bfa 0xa262ce82888bfb) (w 0xc3e253815f061d 0xa3e1878981051d 0x13bc25585fd0fc1 0xc3c4c0828f166a))))))) (q (q (q (q (q (q (w 0x236425380a3093e 0x2cfc2818d18851f 0x11ac3c8874f0bf2 0x238c46887b10c0a) (w 0x221c45e83df087e 0x136c2d784f30a1a 0x127c329803d0bbe 0x222c4c0888f08ee)) (q (w 0x28c147885f0b4e 0x240a187c00111b2 0x18143b7866d0b02 0x221c45e88e311a2) (w 0x222c18783390b5e 0xa3c44785a71302 0x129c051849f007a 0xa3e43c800111b2))) (q (q (w 0x9844b885b70a1d 0x734350881105d6 0x45457e8b930e7a 0x217c44487f9090a) (w 0x4540c4430f8002 0xc1426d830e894f 0x236430d8477085a 0x2cd443c80a3051e)) (q (w 0x28c14784a911b2 0xdc429c83a0861f 0x2f4c07d870f0846 0x222c575891506aa) (w 0x50406080c30b4e 0x4540c486fb0d6a 0x1f843fc8887109a 0x186c24f803d10be)))) (q (q (q (w 0x3060008305095a 0x50a061c001094d 0x158c037809b005e 0x217c0b284af0f8e) (w 0x1a9c08a88111116 0x16cc3fc80c30d6a 0x5c3f08175034a 0x30419a861b1796)) (q (w 0xf7c43c8305095a 0x136c2d784f3085a 0xa3c46c861b08ee 0x12a459a830f0146) (w 0x28e46c80a3051e 0x2162060c0010f55 0x30e4bc88af0d0a 0x2afa07dc8070e89))) (q (q (w 0x1fca0a0ca990506 0xd1c4174189868e 0x154c6a7428f8002 0x24740c4430f8c9e) (w 0x1f240c087bc8743 0x12ae0928bf2894f 0x2712286c0010da9 0x3cc3a845fd91fe)) (q (w 0x48c00446a78332 0x23d45da80510247 0x20d407d883c8d6b 0x1acc1c6885e81f7) (w 0x10fc061850f0282 0x16b407d850f15aa 0x136c0618ad5087e 0x16a428789850146))))) (q (q (q (q (w 0x3ee05188388187 0x1f1a0a0c9230719 0x94c0008c330c56 0x2ae42fc86450bba) (w 0x143c6158141087e 0x204442f884d1246 0x2bfc2d684db0d66 0x261427883fb07ea)) (q (w 0x30c07d85a90a1e 0x5061418d428187 0x153a061c0fb0186 0x180c48d8c3304c2) (w 0xe3421f87b11572 0x143c4268887104a 0x2bcc163454f8002 0x57c06188788dab))) (q (q (w 0x30cc35b40c389ea 0x48c25546b7909a 0x239410b4123824a 0x12ae5868890824b) (w 0x1ad21d0c3a11485 0x158c57146a78d4e 0x222444587c7077a 0x1eec0e186b58002)) (q (w 0x204408f815d05fe 0x1a9c359883910be 0x2a0a353c14b1072 0x1a9a36ac2830daa) (w 0x30c27a80a30b6e 0x1a9e27a815f10f2 0x1ad644588b30d69 0x281239cc11f1825)))) (q (q (q (w 0x52c091473d823e 0x28c27a88390e7a 0x30e06186a70b76 0x1c1a353c8ff0605) (w 0x11dc55c470785aa 0x15ec64d475188e6 0xcae17e83030656 0x15fc55489b70e71)) (q (w 0x12d455c832b0bee 0x24fa195c11f02b6 0x1d4419545f78002 0x1d4427883fb07e2) (w 0x16bc57f80fb09ea 0x11f451b432b8186 0x52c17f47ab88e6 0x52c46047f3823e))) (q (q (w 0x47c39c81590012 0x22540c0882a8e73 0x86c10b8237100f 0x70c0f1873900ca) (w 0x19ec36c88110fe6 0x248c359884d0002 0x2ae42f8864a8fe7 0x13d42d387f28be3)) (q (w 0x30c2d780fb0b66 0x20be69788908fe7 0x1fce27a815f0fe5 0x2f6c07986790afd) (w 0x29ba2f8c8f10be2 0x1b542bd88f50292 0xfec57f84f50be2 0x1fcc3d584f107e2)))))) (q (q (q (q (q (w 0x3ec061832b0b5e 0x52600087b08187 0x180c37480c916b9 0x1d1421f867b194e) (w 0x247a195c00109b6 0x356444544f18002 0x223c5a580010be3 0x19e641285a9109a)) (q (w 0x1ec411686090e0d 0x20844308ccd123e 0x44c1884710d2 0x260c26d854e8dab) (w 0x16b440886d510f2 0x13cc1fa83fb0536 0x19e4061850f1682 0x10fc55d8c468a9f))) (q (q (w 0x221c4a8888b071a 0x21e40008983111e 0x19e42a7885f0536 0x1c1a1c6c96709b6) (w 0x221c45e86ff0302 0x222c44782d511ee 0x20442d388251306 0x21341c685af0b66)) (q (w 0x42f8888e871b 0x16dc40885a90a9f 0x355c1aa45f1904a 0x8cc11786fb0dd2) (w 0x333448f88d10cf6 0x19e600088691ace 0xcae43c832b1111 0x30c4c184ef05aa)))) (q (q (q (w 0x204433c888f0a1e 0x4e432980a30b5a 0x30c2f8838d1306 0x260c3f4832a8147) (w 0x153c408432b8a1e 0x217c19580e30246 0xccc59a84ef0146 0x17c4061838d01f6)) (q (w 0x2cc439c40a3904a 0xbf45b08aa90f26 0x28c199811f05fe 0x2134061838d01f6) (w 0x1acc39e81228147 0x30c1c683330146 0x1f3c55c40a381f6 0x1d440b18981096a))) (q (q (w 0x28c26d85b70b5a 0x1ad40e18b5281c7 0x10fc6d8816502a2 0x136c43c88890e8a) (w 0x48e2d489811022 0xca45308c011781 0x58c091885e8657 0x38c06180fb0146)) (q (w 0x16ec5af852c8247 0x48c06183290a1e 0xa6c07d80a301c6 0x2f542f9806681c7) (w 0x2a1a091c57b0ae6 0x3f43e3438d8002 0x221c44587e1095e 0x23944c0888f02ca))))) (q (q (q (q (w 0x169c2d9816510be 0x10b4302816301fb 0x16cc40881231682 0x3ec19480e30b5e) (w 0x28c0af80c30146 0x2f541108ada81c7 0xa6c25a8ab90bea 0x16b4351832b1682)) (q (w 0x30c05180fb0b6e 0x2042071c0e30e22 0x2d04216860501fa 0x38c2d785b30246) (w 0x30c051832902c6 0x28e051815f01f6 0x12b4579808102b1 0x2d042fc8a210c96))) (q (q (w 0x186c07d85b70a1e 0x5aa040c0c30146 0x564171800900f6 0x17e4510864b15e6) (w 0x186c2d481b30ea2 0x30c05180fb0536 0x3f623b84cc81c7 0x28ba091c52507dd)) (q (w 0x2884579815905c6 0x5ac32581230bf2 0x332c07185bb0c36 0x3ec07e861b0102) (w 0x1b12040c0c30146 0x30c0518081095a 0x38e3dd86b68103 0x1dc0a9807b0d4d)))) (q (q (q (w 0x14d40df80e31502 0x169c5e2857b07de 0x13cc2d986b31022 0xcb419881750c96) (w 0x16bc14d8751085a 0x186c040860b01f6 0x192a040c0a30186 0x20403383fb1702)) (q (w 0x30c051861b01f6 0x2041998d088103 0x20606180fb0146 0x1465da805111e9) (w 0x206040814101f5 0x1302051c001090d 0x425f40c38002 0x3ee00084bc81c7))) (q (q (w 0x123207ec0010915 0x424441238002 0x6fe00084c48283 0x1042171c001081d) (w 0x4206440f8002 0x10460008412881b 0x2aba209c001117d 0x455844878002)) (q (w 0x122e00087408913 0x2a8a246c00111b9 0x446744af8002 0x12fe00087b2897b) (w 0x2ab2260c001152d 0x42f244c58002 0x14b60008ab4899b 0x22e22a7c0011621)))))))) (q (q (q (q (q (q (q (w 0x4605457b8002 0x17c60008aee8bcb 0x2e622f9c00111c1 0x41ec46798002) (w 0x19ee00086f487b3 0x2e4a353c0010dd9 0x45c146b38002 0x1ade000877c8d6b)) (q (w 0x202236ac00119a9 0x43cf46ed8002 0x1bfe0008cf08deb 0xfe239cc0011a25) (w 0x42be43f98002 0x1d060008a168afb 0x35623a8c0011591 0x4676477d8002))) (q (q (w 0x1e7e0008c468f27 0xfb23d5c0010f5d 0x407043ed8002 0x18ae000862a81c3) (w 0x23a22e3c0010b8d 0x435547af8002 0x1aae39d84bc8003 0x28a3d8c72f01f9)) (q (w 0x9ec0ba47138e26 0x186c4888bba8f67 0x1fa630e864a8f9f 0x2cf2359c1150d65) (w 0x248451382e90caa 0x14140e688fd0da2 0xbb434f85e48cab 0x1a7e2db855a8bcb)))) (q (q (q (w 0x192a3f9c01f1081 0xca41cf4809986a 0x2e7c1c58532873f 0x3cc60a438b8a9a) (w 0x4d462d822a8a67 0x136c521484183be 0x22fe500855a9173 0x852467cc3519a5)) (q (w 0x1456848d18352 0x23760d880cc91b3 0x32420c3c8d1030d 0x2b3c16448d18db2) (w 0x12b424d864f074e 0x23860968c18874f 0x2262c1cd0989 0xc6c0c440018d0a))) (q (q (w 0x23a664689f291c7 0x22e2059c2810165 0x6545d148b9860a 0x8aa481c2c9058e) (w 0x52c26a491198ae 0x143c1618cdf0682 0xb8a161cbb50506 0x2ffc2b647198e32)) (q (w 0x250c5b2491989be 0x6441c5491d8d1a 0x10742d88c94923f 0x4a447482c8927f) (w 0x5bc0d048e981de 0x1b120d0cc5518ae 0xe324a1cdb3175e 0x10d4593438d888e))))) (q (q (q (q (w 0x107c2064979886e 0x26de22381be92fb 0x2c5a50bc72b0281 0xfc41eb4a218a0a) (w 0x222c343884c87af 0x19b2517c5ab144b 0x28de4918ae516f2 0x111c18581150bc9)) (q (w 0x28da2f2c88d0ff2 0x1acc3f84a378aa6 0x141444645e58bca 0x22240e688870ada) (w 0xbec41f4a819072 0x2a1e19882fe950b 0x289254bc26d107d 0x340c6d54a9b8b52))) (q (q (w 0x13bc09b4aa390fa 0x260c51789231702 0x217a09bc4db10f2 0x112458d4aa9945e) (w 0x28c56b8071001e 0x1cac3a788fd042a 0x2a043b2875f0db2 0x260c3188677039a)) (q (w 0x14141728a250b7a 0x221c1b98889111a 0x186c6cc4a819552 0x248c43c8b1f111a) (w 0x21bc5548983093e 0x7a402a879c955b 0x186c3318b74955f 0x2ad632489829563)))) (q (q (q (w 0x28bc4918ab10c91 0x2ac651285a71306 0x169c0b78aaf1761 0x2ec255dca250b5a) (w 0x2aec55fc17503f6 0x2ad430d8b750cce 0x260c517892315ca 0x2aee5588a250b4e)) (q (w 0x20e4540861b1569 0x2ac42ee822d1576 0xebc254886f155a 0x248c1b283670722) (w 0x221c0d98983093e 0x20442d388890b52 0x2ad21c8ca250b5a 0x248c4a2866b0b9e))) (q (q (w 0x4dc35e4a81944a 0x248c5408aad1702 0x16a444381b31306 0x16b440885a71112) (w 0x2092540c839144a 0x2fc2ee82610596 0xdac446859b0326 0x1814312861b0c8a)) (q (w 0x260c49188391502 0x169c44485a9110e 0xe4451285ad1022 0x1cc1b8869c817f) (w 0x85410c8523039e 0x1d7c22186d90e9e 0xef42b58a2d0eca 0x27120c9c5050cee)))))) (q (q (q (q (q (w 0x21e44a287b70262 0x2224554826f0326 0x8b449183df0b4e 0x20442d488870302) (w 0x15aa0c9ca250b5a 0x1ddc10c8523080e 0x1e143c086d911be 0x20940c081930bd6)) (q (w 0x16b44088aa90596 0x16a444385050cee 0x8b451285a71112 0x251433a86708327) (w 0x15ac1db83bd10f2 0x9842f587810eee 0x166c28285dd0326 0x186c322836b111a))) (q (q (w 0x260c49186050c4a 0x22242d488871552 0x2fc1c88a250b4e 0x28942eb8ab48327) (w 0x260c51b85dc8ceb 0x11dc49e4765944a 0x166c5c0836b155a 0x2fc0c986750eca)) (q (w 0x260c51789230722 0x22242d488870366 0x179205fca250b4e 0x4dc1de886f148e) (w 0x139c41c8879039a 0xdac18284db09de 0xebc336866b0eca 0x2aa44c185dd0c8a)))) (q (q (q (w 0x20442d388890366 0x160453a8a250b5a 0x8c209bc923017e 0x64e33b818104da) (w 0x7340c982291049 0x141411688111072 0x492114c887111a 0x94c2f587850db2)) (q (w 0x2aa4512867704c2 0x12a45074125845a 0xedc43c843f10de 0x15c41a485e90dee) (w 0x1b4c51389cf0e9e 0x20940c082150da2 0x204455481250596 0x181411686770b5a))) (q (q (w 0x186c44685050c4e 0x260c49181370cea 0x169c44485a9110e 0x1d044374125944a) (w 0xf7c1f480731702 0x2b41328617139a 0x16f432985e90bd6 0x2234282822d1552)) (q (w 0x209440881c7110e 0x70c4d58175034a 0x181430d8229024a 0x16a42d685a71112) (w 0x4dc33a8627144a 0x2b64918983017e 0x96405685a50f09 0x20944d5818102ea))))) (q (q (q (q (w 0x19dc40888871552 0x189c30d8229045a 0x19d430289231306 0x16b42d38889026e) (w 0x4940e18a250b52 0x8a64728aa8815b 0xb24118c0f110dd 0x864208817706e6)) (q (w 0x1e0436c871f0452 0x98412985eb0f0a 0x4942b380ad0596 0x189c30d888d0a0a) (w 0x4dc11686750c0a 0x221c4448811017e 0x19dc2d485a70b5a 0x2aa451289831246))) (q (q (w 0x223448e8878815b 0x16a45668979110e 0x2aa451289831246 0x129443785d1083e) (w 0x127c45a8983163a 0x20e205fc0ad144a 0x1e143508b21116e 0xc1430285050bd2)) (q (w 0x19ac444843f0216 0x169c2678bb3031a 0x223421c83f718a2 0x28945178aa11776) (w 0xbb2092c9831246 0x289418285a718e6 0x2ffc2b841379072 0x14141de81cd05c6)))) (q (q (q (w 0x289441c85a71112 0xccc0b543919552 0x21bc25686710722 0x221c0928879123a) (w 0x2eec1fb888d0b52 0x248c05f8aa10872 0x28944c1849f145e 0xea445a841f1552)) (q (w 0x174405640bf815a 0x2b458e8a75144a 0x2fc1148a251246 0x26ba056ca25193e) (w 0x1ca405140bf8fae 0x8a6292850e824b 0x111c38a8505161d 0xf6603783d88723))) (q (q (w 0xb4c28281811891 0x1f844128889110e 0xdb406480f10cee 0x2b424b8b330932) (w 0x16a42d385ad1022 0x111c21f886f144a 0x16a46378ab887ef 0x260c21cc0ad145e)) (q (w 0x10fc51283f71092 0x30f432343f7888e 0x17e22f2cacb0b4b 0x248c446861b0366) (w 0x28941fb89830ceb 0x26cc09b43f7887e 0x7343e78671111a 0x222444383690b36))))))) (q (q (q (q (w 0x28bc2d385a9077e 0x42c26783b7015a 0x133e41c892309a6 0x1ca62cd8595077d) (w 0x27bc2d684cf1021 0x1d965c38944899f 0x133e49180ad099e 0x10fc1fb898310f2)) (q (w 0x2bd40ba43f7944a 0x260c2678a248f6f 0x2ad431387b6899f 0x248c2ce8983015a) (w 0x1e523dbca250b9e 0x147c2b880a9008e 0x237c3bb813705d2 0x7343c287810d42))) (q (q (w 0x7b441c88110bd2 0xc1419885ad0a0a 0x2234302888902ea 0x1af42d38a1b0ce2) (w 0x2c9c4a28bbd110e 0x14d42a885530a92 0x193a023c9231306 0x11c09bc983015a)) (q (w 0x28941fb84cf0f6e 0x1176594845c808f 0x2b3433584cf8c4a 0x11c0568a2f1246) (w 0x289409b85490aa2 0x6cc52347959306 0x1e54239845d0102 0x248c09b85510a92)))) (q (q (w 0x260c51280ad145e 0x1b144914137808e 0x45a3cac983015a 0x1e2c28e81bf06ea) (w 0x1d8c30c874f0e76 0x14142b58a2d0ebe 0x2e4441c8795111a 0x221c23384730526)) (w 0x154c2a4836b02ea 0x248c32985350aa2 0xef44c18631144a 0x5499112))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,76472675203001665288912952),(9,10847144907794660253719),(11,139104932995265),(22,9335146996416430424203),(26,7969898756286629200020),(29,9187573052623585460403),(30,516155),(35,14698414209),(36,774704907479539853),(40,1094478076094898315),(49,126456051392551),(51,1139544861982597307),(58,134154512908402),(62,788223404620783751),(64,1094496220117393614),(70,986406528444915883),(72,1139547610090455154),(73,8006841801074392891543),(74,130872971751863002314694698),(79,82209907568657337390530567),(80,38884361254312894697278548737881653390),(81,1540279456911474758),(86,14564196481),(89,842273747041968275),(95,1116998272919207993),(96,576496490592567344),(97,1558296054712582170),(102,36271648864101102147436584),(104,1099011915244781735),(112,136352395354240),(113,1558296054712647706),(124,136905574195377),(125,1558296054712647754),(126,1540279456911376406),(128,46525596582924153230980564185069527050),(129,6936818045462370459823),(139,1824007880823758854),(140,1139547609419579561),(141,56826413428427188916813992),(145,1540278906820018198),(146,35063091961362347096424518),(147,1139531114798727325),(155,129756533620865),(158,15975362285431414972430),(160,1540279456911474710),(161,5760432126539666074735619711574022),(162,986402131471908998),(164,28186771518),(166,9150666052579047956630),(182,222104838832168),(190,11585118260682304167978),(195,50180425800181940729301195231133532202),(196,11806492730053185994799),(198,1139540462124204220),(201,21436154476303134535663187721095340074),(205,1089992620221554834),(206,8634058074443668545626),(208,41874576557865098696580131602163679366),(217,1974499),(223,1558295504352788506),(226,91276187042908412123127846),(233,17531121683048928624328710),(234,32038452888361113923944458),(235,32038674276311596202786826),(242,1139547611231699154),(245,579413066993516285054074077322),(249,284758551601751309691830812694),(252,9298140883638609731611),(261,12282282122),(265,120960977592459),(270,8855473103705027756171),(271,1089973376687399081),(274,118210050842771),(276,15705383139),(280,12282159190),(287,11806492703664235683857),(297,132503232192657),(313,6368958884011645846577117779017768),(314,34456525915544702910005266),(316,128103306305670),(324,9335137996364538454189),(327,62126769537071),(328,8929066404873044705419),(330,911199133549191299052908453996),(333,121510666248348),(339,990912328639307915),(341,134700644655253),(353,22199165617246654666798821398578661615708828483723),(357,1035928531555983534),(366,9334894775043940892811),(369,1504246261309063182),(372,1414163272303001642),(373,1414163272303001626),(374,1414163272302936090),(375,1414162721943142426),(391,616566985831226315848868618414),(400,37478951172067865624117276),(403,102814740267142),(405,9335151511563211907259),(417,100617059188874),(420,13355924648408021327914),(421,100615448576138),(433,216059672625224),(444,8633913996085943459883),(445,9187568539678377894089),(446,4746623651983399795855580090941575),(447,1925198),(449,11437499272096421175334),(452,4665484109443757495728421985124487),(453,616563963369094326632618180742),(454,38689869393186286123597850),(455,1035947225669755014),(456,287236849679589296934451019855),(463,9187347847351838892209),(464,316950433158366403936270123055),(465,1094495120404390089),(466,1135044011536818345),(467,75264487744112170787610774),(473,106115557187752),(476,27506161805062804009533446),(479,8634067138824709456076),(491,995415378242396298),(492,198094285300995605387404460049),(497,1630361895557636173),(501,198465338834984),(502,846820508149126327687409426454),(503,139104933011688),(505,139102919409821),(507,12885958739),(508,4722645732437975711782),(510,1049465171377447046),(513,100617059221639),(514,579418204928105504548642488367),(516,118207567044679),(517,91276814245717717129936913),(518,1504246261309063238),(519,1504246261309030414),(520,1504245711217672206),(521,562985691710357533),(523,66196621656182437750923407),(531,2596428235152164041323519588573198),(532,131953073455153),(533,32644945066126123295170586),(534,9335151499467107565724),(535,128654537875499),(540,9187564034429147414657),(541,131955422773392),(542,76473745672675772358877330),(558,599232500292505204447992463560),(566,7627107077052457967525339045756980),(576,74054823978158554413744268),(578,119860592730187),(579,4722645736836559159318),(580,38690090731581227435180057),(581,316946806196426601916638249030),(582,4722911482202137542712),(585,119310837670039),(595,8486322008206566809616),(597,138554573144173),(599,27918336062),(606,28723642430),(607,28455206974),(608,35063091961364546388115530),(609,75263601827462591728287792),(610,4722848400468722704410),(614,7708172398800220013494626989596701),(615,42041886293353041494925658299154677960),(619,990912328102002771),(623,100949475365900790123339790),(626,79169199677487),(632,66524816007216),(634,138553297944732),(635,1139539913039519898),(637,34760233285634986286137366),(638,856689267197407851383156326406),(639,316947410622438421332469669935),(640,15717511525130361974661126),(643,61479310120983581885907971940762877992),(646,20335034430),(652,1433702),(659,75264635376620353927921863),(660,6936818045460759527558),(661,8486484144393913065499),(662,38690238400125353480118301),(664,1040449725516800150),(665,972895730905047175),(671,13208413748962376736809),(672,8855473062466562695215),(673,316932297389292595607324934182),(674,8633923006042299809964),(676,318543013483469201417833453029082712916047),(679,12322888955985366491143),(687,76473192009122789901680778),(689,113259362263121),(690,13651113095330943262770),(701,562985691509047338),(702,4722830383871055749134),(706,9335174031210079281335),(708,86319783485497),(709,968376736504135827),(710,118210050842799),(711,1139531116342124698),(712,824257699600760999),(720,792729753094504599),(722,75264635318065312367788238),(736,1523775),(739,856725237389638869256136818714),(749,1094495120403939478),(752,1121523862846480534),(754,75264635367604908268863694),(760,4612194984016132833342),(761,38689869460746876463071270),(763,4722875425365827190831),(766,73450877460084016599351430),(772,1085497266528452713),(773,9335174031210683580598),(774,968374536943911051),(775,12802522322347705884742),(776,869297544702058646),(777,864791744239296656),(779,37480832969660159670714408),(788,9335169527061702738093),(789,576496490189807633),(790,9298262528113656627335),(797,792356585258758943291015151664),(799,1661884893925785638),(800,8486470663288824971407),(806,1094502817254269129),(810,21436337017990776510984055863848067086),(812,1878064824006098994),(826,9187564031679159869554),(828,4722888963654916128830),(829,4612231017210392854588),(830,136355549028477),(836,213856219643910),(837,2941243),(838,12322888959833724805134),(839,213308745809960),(840,599232500292500697545736077446),(841,222652312666118),(842,224851335921670),(843,224853617901608),(844,12618554848791562485782),(845,1914089222441615402),(846,3099395317538511470598),(847,1080992017096761512),(848,3547451),(849,1859759),(850,111829881547431942942285874),(851,576493741612089370),(852,3514641),(853,23287824446),(854,3449113),(855,3514649),(856,38689426536200734379425806),(857,27808651491857247890653213),(858,37783101309046415067316241),(859,233104854622267),(860,3514653),(861,3547421),(862,1139544862318362829),(863,220455571390504),(864,134702188298408),(865,3187043),(866,139104933011672),(867,162181455118376),(868,6936818045462168944774),(869,7505387898412236316570225952514146),(870,103366643761291),(871,599229175598801197092744413318),(874,4612194984015730008106),(876,3547439),(877,118209782169742),(878,106114953126063),(879,17833685210871661313736710),(881,136355885326525),(884,3547447),(885,11806425149669825175577),(886,4722848401019082522671),(890,4612194984014522073136),(891,108202661326189092844003375),(892,136355885244595),(894,79172421165135),(895,563012080190840879),(897,3547457),(898,218258695880776),(899,8539496120686536751460355525763110),(900,222656742391880),(901,11806479192865622130736),(902,73148683042805687247913099),(903,224306009833544),(904,12215238719),(905,31435871780660690543067206),(906,100949254004974105169363023),(908,1661872248267030542),(909,1094502817254269082),(911,3481935),(912,3514703),(915,1139543211641249949),(916,76473450488742895968469198),(917,3449175),(919,3514711),(922,3383643),(923,3416411),(924,38689869460746876731506730),(925,3514715),(926,968376735967191175),(927,599229174639565999459250823302),(928,255041945181199821217651351566),(929,96718788228421268221132829),(930,38689574245281106435366974),(933,3023207),(934,1974374),(935,3449191),(936,576493741612023834),(937,76473561092630749182853276),(941,2292179712603247737977171568050193),(942,1094495120404332698),(944,8634112159971199967296),(946,9335174030110232371416),(950,9003105606939157643476),(952,8486466157489234174016),(953,133605830647955),(954,37783101309046965024546833),(955,3481963),(957,109412029908202684592807978),(958,544997681681326127),(959,50179614501320403205255507223513284614),(967,1974350),(969,4722884429816101527578),(971,869297544433631387),(972,8929206034605582499975),(973,85770296107069),(974,8929210537655118815371),(975,38690090848697359949873208),(977,73446966471072129072193565),(978,4908853211601692750426078465622150),(981,38690238436166247341850686),(982,963870386017198219),(983,38690090848697359413002288),(984,1932092624492609558),(985,1094475326778867880),(986,316947410474810426097557692478),(989,1080969473349263407),(1006,614082942625253195102747631663),(1012,136905506881749),(1017,1089990971020664967),(1026,13577366650333306880080),(1027,8855473083357954695207),(1028,1121515066753458342),(1029,93694038682141518159069203),(1035,1080959577744744497),(1037,9150639005139001606187),(1046,139104664068210),(1047,16913399937),(1056,542274261241364605049249054859),(1066,8929206021953145167936),(1089,120410416005259),(1099,842270998598467723),(1103,136905640812658),(1108,1121514518944039116),(1109,626468388938756412872705859722),(1110,8634067138824709456011),(1112,73450766923757856256327884),(1113,95667176218673),(1114,14832836817),(1116,14020520895449146466411),(1117,2941231),(1118,136354877808745),(1119,8855486620552029077654),(1120,103366643605651),(1121,3449209),(1122,36574175471422335386845231),(1123,66499000721098818089771142),(1124,3481903),(1125,3383599),(1126,69521352181640139468365958),(1127,9187564043223428407462),(1128,130872972157188618045480974),(1129,69521315270132644193656966),(1130,316949223900415307494430392345),(1131,1049465170840576134),(1132,8486470661088258211987),(1133,1634839654044090394),(1134,36271648864101102483046444),(1135,3481959),(1136,129205167079563),(1137,96718788498665283812450333),(1138,79170139185167),(1139,111225898279994892218802223),(1140,968376736504045703),(1141,116562259992721),(1142,37480722275684918531293224),(1143,91277699689437103546294314),(1144,133603213631638),(1145,35063092001903540909523014),(1146,1094478076094898346),(1147,1441214007528063023),(1148,8929210537655454359691),(1149,2535581007247460636867287574519822),(1150,11142315338119512449038),(1151,1094477525801844870),(1152,11437526296992653131814),(1153,842273747377504394),(1154,109962371203209),(1155,118211527385238),(1156,139104596893867),(1157,16711065705),(1158,136904768675993),(1159,1139547611231568050),(1160,5111642646223656232253289531670670),(1161,2454451367623817491130021256298518),(1162,11806492703664571375664),(1163,93696215596106098189680687),(1164,18777536205649432948052211607441383438),(1165,3449143),(1167,616563963369094326633557729414),(1168,3416379),(1169,16913006721),(1170,9187577558970112794774),(1171,76473708734137883092770989),(1172,80273946493006),(1173,9335169527061367193780),(1174,12618662937388286410774),(1175,11745247375),(1176,8080642281020952273050),(1177,626468692609219500911581560987),(1178,14698111110),(1179,599232499111764944048062873743),(1180,36574286084320138648584217),(1181,986399381686542483),(1183,8154397743114857177230),(1184,1099011912359174291),(1185,9335174031210079510679),(1186,139103053766856),(1187,3416445),(1188,136905573982361),(1189,599233709255209296722970951818),(1190,264937908971150434294726705166),(1191,136352327213111),(1192,136352328237113),(1193,106115422896301),(1194,1139516821147631770),(1195,120409073827982),(1196,842269349062525062),(1197,842267148361449518),(1198,113809252540550),(1199,12550627462),(1200,96217603424395),(1201,102816082477195),(1202,12214345791),(1203,12886392895),(1204,113811198787734),(1205,132504104698031),(1206,2580791),(1207,18136064257745605194104854),(1208,1139547611231699122),(1209,103366642786331),(1210,3383631),(1211,109412398870107956041179215),(1213,1139547611231748312),(1214,1504317179809054790),(1215,16913465473),(1216,16644964481),(1217,16644571265),(1218,133605831188693),(1219,284742833647423240271369945094),(1220,8966153550553756868782),(1221,1433678),(1222,8486484121853924925523),(1223,8929260079443331440723),(1224,1134992872366907451),(1225,8486340029205837258813),(1226,9298212941231439749181),(1227,13208413754460270542886),(1228,128650578813027),(1229,113809789468807),(1230,12550856851),(1231,3481969),(1232,138553096110173),(1233,118211392782471),(1234,3383659),(1235,133605831123122),(1236,11806492703664302841873),(1237,76473487157030168680571050),(1238,3449203),(1240,995415378779332754),(1242,8486484158686758821927),(1243,12765664862997775466522),(1244,986406530055766216),(1245,10402971706),(1246,968358591810584710),(1247,14429642890),(1248,9335106460720444039306),(1249,139104597278893),(1250,8633918497494601515146),(1251,134156727500975),(1252,16712106089),(1253,1918659564040838266886),(1254,32340684347767820887670790),(1255,3416435),(1256,103366643826731),(1257,91277847263391892178780174),(1258,16643465271),(1259,132504104689837),(1260,35063091988392191936053318),(1261,284758551601733291994249576486),(1262,38688024574640084908064782),(1263,37783101309053563100954672),(1264,14020628948305098670140),(1265,284744949599716521441556217878),(1266,2973999),(1267,968389380350853254),(1268,12322906976431257542726),(1269,139101174366381),(1270,11806492736650255753272),(1271,120960977617083),(1272,73450730012249808406995078),(1273,73147945028910507017592978),(1274,1695856),(1275,1581072),(1276,13208332681418425950255),(1277,31131758528153741401669642),(1278,8634062630277010899082),(1279,96217603424391),(1280,128107534688406),(1281,96718788480624496822640688),(1282,118209245298823),(1283,15503646855),(1284,139101174358189),(1285,1286160),(1286,18136064262251954405949466),(1288,950362337122140307),(1289,139102986346675),(1290,12885418031),(1291,1896063827473743894),(1292,68312389450507019835555954),(1293,139104060407989),(1294,1974378),(1295,9335169527061367455956),(1296,2332742055024220923773504356761679),(1297,11585073225236054728730),(1298,16107700353),(1299,3416427),(1300,1103514963975757970),(1301,12886327359),(1302,35063092006408789468790858),(1303,13893107841),(1304,120409074057386),(1305,13892731023),(1306,9799082127),(1308,1187864),(1309,62266284428242797739458694),(1310,83568722632727),(1311,1139544860908855483),(1312,1080943079768596527),(1313,14020088508102268911676),(1314,136905573990505),(1315,76473745663672971553325268),(1316,309517351981630540618521763869),(1317,13577366650333239574576),(1318,7084252354570109820987),(1319,118211594215559),(1320,121510599164104),(1321,936862535503896711),(1322,1139547611231781052),(1323,120410617782426),(1324,120410952851598),(1325,134704738697353),(1326,968389382498336903),(1327,8486321992267675230262),(1328,9335151511563211866284),(1329,196624),(1330,1094498968963571890),(1331,136904768684149),(1332,136903694131305),(1333,626471413208682846405227020459),(1334,16711876713),(1335,1094477526070542490),(1336,1135044011537268916),(1337,869297544030929050),(1339,981890284097585215),(1340,1135012671428460607),(1341,9039899997201130422428),(1342,1080992019110371495),(1343,1121530463741853863),(1345,1094498968359362743),(1346,8855283929978474725434),(1347,1139513521673158810),(1348,103366643826845),(1349,130304812941480),(1350,76171514204273412018700455),(1351,1135037413930541228),(1352,120409141239986),(1353,13356005721448725102666),(1354,134702725243050),(1355,8855274888140710928435),(1356,1099011914909311159),(1357,15503720577),(1358,102815746965565),(1359,8966176068551893532811),(1361,52176945458194211648724393209652174875),(1362,113809789468811),(1363,13577348635934797389872),(1364,12885958734),(1365,574464631013412292564383563910),(1367,599233709255209286278952878251),(1369,118761685926023),(1371,132504104698025),(1372,8486475169637500305608),(1374,13356163207),(1375,8080520683831147503784),(1376,1035928531555958952),(1377,13208413754460270772294),(1378,133605830877331),(1379,1121529913046130869),(1382,1139547611231781084),(1383,1080992019110232231),(1385,14020628999432590827580),(1387,891425031574052344718489616454),(1388,136905573965977),(1389,139101174456496),(1390,12953452605),(1392,74962293209714411527602344),(1394,1139547610761617589),(1395,576496490592534576),(1396,12282380423),(1398,12282159242),(1400,124806113878154),(1402,136905372663977),(1403,1053937981860438159),(1404,118209513709706),(1405,73148092724462484783751307),(1406,12765628834750780792858),(1409,264944558653512676857186967592),(1410,12282380435),(1411,16308953235),(1412,1139540462862344379),(1413,1139531665762771132),(1414,131957099831405),(1417,34759974995184208725999622),(1418,842273747646120104),(1420,576496490592567352),(1422,132505379938449),(1424,120960977551547),(1425,9335151511563212128460),(1426,120960977551387),(1427,9335174027361318961352),(1429,68723839295536),(1430,14161469587),(1433,118761685926041),(1434,139103053611165),(1435,13429788193594314154028),(1437,9187460452737296728210),(1438,13355929156955920621615),(1441,1139544311555612853),(1442,106115422871725),(1443,130305953980587),(1444,599229175598796675348692066443),(1445,1892398),(1446,128107668955304),(1448,117657945710681),(1449,1139516821147566234),(1450,136349643120727),(1451,1089975025887764626),(1452,73146911988722182323912850),(1453,8929066404872709161106),(1455,1139544311555645621),(1457,1135041812513841332),(1459,1053958323832209555),(1460,85768014356507),(1461,70729097265498520244568235),(1462,1058452027854921882),(1463,1666466566462398514),(1464,9335169527061703000269),(1466,599233709292125307270466224332),(1467,133603213631654),(1469,13651712138403350593586),(1470,16712106073),(1471,1121528814004502732),(1472,136903762043084),(1474,136903761952921),(1475,136905372664009),(1477,1441220604597854256),(1478,139104932921525),(1479,1139539913106481325),(1480,1139547609687875765),(1482,8929070911221921120426),(1483,1090000867967975594),(1486,1135041812513849533),(1487,136904701575337),(1488,27717009470),(1489,842273747645841542),(1490,1094498968963309715),(1491,9335174031210750632136),(1492,8892393620597372199057),(1493,599232500181779689713931026582),(1494,130306826453197),(1495,9335174031209609765079),(1496,120409141239978),(1497,986403230916870298),(1498,1094478076094898330),(1499,1121529911972421813),(1500,106115489980585),(1502,76473745663681217957617864),(1503,134704335896755),(1504,106115422879917),(1505,8966153550553756844200),(1506,9335174031211019157681),(1507,139104932790485),(1508,9187564044322335940742),(1509,1139544861915488429),(1510,626468994988108733474065989800),(1511,139101174472872),(1513,1842034374364004401),(1514,1139516821147631786),(1515,297140974715045566830726447156),(1516,121510599155912),(1518,1121529913046393045),(1519,1094495119531794579),(1520,851282596369686674),(1521,12282380441),(1522,1094478076094660755),(1523,13355924648406880313355),(1524,1089990971155439762),(1525,968376736503939206),(1526,13872496542763753201720),(1527,1080994218402029740),(1528,12618090910408166268950),(1532,139104932790453),(1533,9335174031760506552529),(1534,1139544312226742453),(1536,9335151511563211866289),(1538,1135041812513890484),(1539,9298280542513910939817),(1540,136904768463029),(1542,931005870027791523546487750760),(1543,116008611299462),(1544,116009685147786),(1549,1747432393037717551),(1550,1819489987075645487),(1551,120410617757883),(1552,102816485294234),(1553,133605831155925),(1555,981904030141407378),(1556,1094478076094881962),(1557,1121529913046163637),(1558,103366643761299),(1559,136353804386393),(1561,977399328853729337),(1563,106115489980583),(1564,7933036814230610911367),(1565,1139531116342476954),(1566,8597218685024632193230),(1567,986403780672282771),(1568,1630433364417462314),(1569,1103514961828012178),(1573,15975159617400802197518),(1574,1089973376687440038),(1575,13356577678601401155658),(1577,1099011914909573335),(1580,98967926202513),(1581,6899906535768877908119),(1582,100617260548135),(1583,98416425255046),(1584,8966135548799832473746),(1585,124258908258418),(1587,8486470663288824971398),(1589,297140974715081595626671513649),(1590,1017933926738837618),(1591,136903627784393),(1592,1094498968963571893),(1594,8486470663288825241750),(1596,968391031765778567),(1597,128655343083563),(1599,73147133372170714242826386),(1601,127557711364185),(1603,6936818041062713122950),(1604,1135022565288525917),(1606,133603213631623),(1607,599232499111764944048062873734),(1611,127005875183751),(1612,837770148085809267),(1613,9298276039463032750258),(1614,13208386729564038815782),(1615,1974318),(1616,139101174407344),(1617,108202698242195238399959087),(1618,842273747176317063),(1619,995413729243398294),(1620,9039994569494367486094),(1621,73148498426729119549341864),(1622,8154424767462272884882),(1623,12282093703),(1625,16711819465),(1626,9187577558970112794791),(1627,9298262511619103187123),(1629,120410617364555),(1630,1040434330542112918),(1631,869297544433631403),(1632,1135044011537260713),(1633,11437499272096421175318),(1635,38688983890914605919617038),(1636,1094495120404078731),(1637,9003105611335123452051),(1638,8486430115490425069607),(1639,1914089222441812010),(1641,136905574195431),(1644,13577312602188029632529),(1645,25569525822),(1646,4722929496601989201980),(1647,8966135553199758000274),(1648,136905506881717),(1649,921139219441970303187357696050),(1650,27717009467),(1651,28992077886),(1652,797207507151339576),(1653,1139547611231649980),(1655,1121530462131003561),(1657,891425031574052344718489354278),(1659,9335174031210683621558),(1660,136905574113449),(1661,1139544860841803964),(1662,950361788171845811),(1663,1139544311153205436),(1664,1089998668676251814),(1665,11585037196439035723823),(1666,76171514204273412018692263),(1668,1139547611231387805),(1669,9335174029561080225960),(1670,9335174029561348661427),(1671,1010270902270517682980094640178),(1672,76473745650166568704188588),(1674,7261399777570449922909246547361830),(1675,103916131229862),(1678,9150404801458388541468),(1679,11806461178466844139537),(1680,76169411027718040785748122),(1681,127243242985119502345625647),(1682,1121515068699803817),(1683,106115422855322),(1684,7121285486199533011098),(1685,9298262516566905512115),(1688,1121530462466654360),(1689,9187523501482879549592),(1690,9335137985368885264541),(1691,1139514622124327080),(1692,1085495068377850032),(1693,1139543211641364653),(1694,9150404794861318774800),(1695,6490985146439458115534816769703983),(1696,7600923328665922953231),(1697,14429905074),(1698,9298239962829606625341),(1700,1089998115900416169),(1701,136905372786904),(1703,72846267003352858871840936),(1704,6490995067489639504846908025143343),(1709,76171514087164425658622131),(1710,128657491869771),(1713,13208332681419566997542),(1714,1094478076094881946),(1715,9150512902143969075257),(1716,1139540462795194525),(1717,109411734719758510718410799),(1718,195610243976937196917075599370),(1719,136905507012789),(1720,9298276039463033053394),(1721,9335133471322622247056),(1722,98967926169768),(1723,108203104088588605979025455),(1724,1139543762806513837),(1725,9335151511563211907253),(1726,1094498966950027442),(1727,8855491099955487432747),(1728,1080963428250927248),(1729,8855364976073895190575),(1730,1139547610761797820),(1731,1139538811782914217),(1732,132504104698029),(1733,9335174031759029797016),(1734,9335174015264610492568),(1735,8855473044873370263623),(1736,106114953126033),(1738,1089975026156232870),(1739,9298028311794029068460),(1741,76473745663672971284521112),(1743,1121523864725569715),(1744,8966135552650069295255),(1745,1053939631262097546),(1747,9298212957725321977899),(1748,8633945524040772264110),(1750,1121529364297031849),(1751,139104395731117),(1754,9150553451042148909206),(1755,9335174031211019157671),(1756,8486371572000851640494),(1757,9334921798841735151766),(1759,8855504605810728960144),(1760,9039985566143269421200),(1761,623997044361407791257596911796),(1762,1035937327380496551),(1765,127005875126410),(1766,623994626214584615929455706284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573325 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xef42828a671459 0x260c056897b111a 0x15243a687639246 0x16742cd85951112) (w 0x289449181370b02 0x4de023887907ee 0xdcc101860913b1 0x286c437860502ea)) (q (w 0x248c21c86710cd6 0x169c444850507ee 0x4dc33a8a9b110e 0xe422a4ca251306) (w 0x10e4335886f0c0a 0x21e44918549083e 0x2a6c2d38889110e 0x11c4c181370cea))) (q (q (w 0x260c0568af5144a 0x29145104391944a 0x10e4260886f0c0a 0xef4282839109b6) (w 0xfdc05685a71112 0x19d454d888710f2 0x28940238983026e 0xdcc2f2886e8723)) (q (w 0x18143af874f0a3a 0x1d8c516856b0a6a 0x165444483bd0a0a 0x2a6c44383910b02) (w 0x11c43c81370cea 0x2b451789231306 0x1a22023c3f7144a 0x1d5c56b40ad807e)))) (q (q (q (w 0xeec3c0836311be 0x28b42f48639073a 0x14141b989d9024a 0x4de55781e6824b) (w 0x5620f3c3b70821 0x23c1b1c2c70172 0xe460738007000a 0xb72023c0471551)) (q (w 0x1d0c3fc43f7825a 0x10e6023884d1072 0x522260c0ed0591 0x12fa2a4c5eb135a) (w 0x359c4234595933e 0x18e612185ca8c13 0x48a26ec4dd0f45 0x196425746758e5e))) (q (q (w 0x2ee408d835e8cb3 0x340208dc323168a 0x11c060475786da 0x1d8e38f84be8ebf) (w 0x12fa1e7c3cf09b1 0x5cc12e469b8d36 0x1ddc25f425d82e2 0x1e5661187e88f03)) (q (w 0x1e8e2c1867f19b9 0x2e1469847b78c0a 0xa323e7c61b0d8a 0x1a1c2fb47d7817a) (w 0x9d605282748bef 0xa943f4cbb902e9 0x344245bc1d914c2 0x2a54336491d82e6))))) (q (q (q (q (w 0xacc6794923865a 0x334c6028d4a927b 0x1a6e1de869a92f3 0xbf430187731959) (w 0x26be58e85dc9307 0x169c0d98d7d0a89 0x171a13fc27f02e6 0xef40df45c790aa)) (q (w 0x208c4108829088e 0x26ce66d865e90ab 0x1c3a38ac7630e29 0xa32210c4230842) (w 0x1d42211c45708aa 0x3024ecc1150616 0xc2c3af4a0f8486 0x1ec425e475f869e))) (q (q (w 0xc344d947b186e6 0xc7418f868e9367 0xc7e3c08570863b 0x1e0642182d51065) (w 0x286e47081e316b1 0x2a3a510c6e309a5 0x852512c2090cd2 0xc8c1af4a2d846e)) (q (w 0x20e40c88a2f82ea 0x156a51bc03d0e22 0x11bc30a4a45875e 0x1e8418689b30cb6) (w 0x7341fc46159742 0x1c6638c85ca94cf 0x1c0998b6713f9 0xccc08f82fe8267)))) (q (q (q (w 0x2a061998a8894eb 0x10b2366c1e30d99 0xebc6ad4a8988ee 0xa0c538855b06ce) (w 0x26b45bd4a8f84ee 0x2a866d68d4e9537 0x218c43086a510b5 0x221a430c85d10ce)) (q (w 0xc1414748679332 0x2aa66958d309333 0x223443784fb10f1 0x1184238864a89f7) (w 0x8dc5254aad96c6 0x1b7465f822a955f 0x2740ff81e89563 0x16562ca85cc83ff))) (q (q (w 0x177255ac0ed1745 0x296c01b859b086a 0xde0e083b1020e 0x41e440856510f9) (w 0x32da21ac5650ff9 0x53a240cd2b0902 0x17c2598aa908f6 0x4b406e80f1065e)) (q (w 0x154c0ba8551156a 0x53e13b828314e2 0x94c04e843307a9 0x134c0aa816b00ae) (w 0x2ab4096836908ee 0x2a8406e82790502 0x169c07880030b5a 0x154c0ba8ab503b6)))))) (q (q (q (q (q (w 0xa0c13b897914e2 0x7cc40743d5829e 0x206440688151026 0x1f243d887c483e7) (w 0x1ec44c781408867 0x159611a841288f7 0x12cc1ea805d02d5 0x2a842a880dd029e)) (q (w 0x5d455a80f10b5a 0x9dc4bc8a710aa6 0x2a84309414f8506 0xa0c13b89790b5a) (w 0xcbc02f848087ab 0x1742ea809c80bf 0x37413c825300ee 0xf5413b81750006))) (q (q (w 0x5d40a7864b00be 0x9dc1418a710aa6 0x212202ecab5025a 0x1bec430847b06ae) (w 0x5245d0872b135a 0x27bc02381f3142a 0x16ac2498d010b4e 0xbfc53a830514f6)) (q (w 0x127c00b80f10192 0x53e037843280bf 0x85c0a785ab10c1 0x52467389ad0db2) (w 0x16a436781f3142a 0x17c0e182f103c6 0xdc514822d04b2 0x2bd40238649093e)))) (q (q (q (w 0xfdc00b816f0aa6 0x16b4078812d00ba 0x324140828304c2 0xde55a80030582) (w 0x176446886709f5 0x3c414180c904c2 0x11c50a84bc80bf 0x7ce6c383f6829f)) (q (w 0x12ac18288b30985 0xe941af888b1122 0x59432781f3151e 0xdc55a85b90506) (w 0x222c25588e683e7 0x1732129c047109a 0x107420f88eb0f76 0x2f1c2ab836b0792))) (q (q (w 0x127c043825307ee 0x11c50a8ba10ede 0x222c00183fd0a6a 0x2ad40f9849f0c9e) (w 0x17c24f80f1006e 0x94a02fc5b91022 0x28ac4088ba10ede 0x17a0f9c82f0a6a)) (q (w 0x4b4694405f8b6a 0x2ac42dd4253956a 0xdc160827702aa 0x2ad40018253123e) (w 0x94e07882830a26 0xe2c1fb81f314e1 0x144c07880030b76 0x2ad401b805f04a6))))) (q (q (q (q (w 0x7ce14182770582 0x92c5388a7502d5 0x92e1018175037a 0x77c042822b0d92) (w 0x9dc141825303e6 0x4b406e80030582 0x41a02fc05f156a 0x2172083c5ed088e)) (q (w 0xa3c42341f387da 0xf564cc86cc84b3 0x20421f6c5351905 0xf56445884d07aa) (w 0x1f1c03788b3084d 0x20bc42f888b10de 0x330429a88870b62 0x5d453881651022))) (q (q (w 0x16cc1ea8b6d16a6 0x9dc141805f03c6 0x2ad409680f1006e 0x4b4386825280bf) (w 0x17c14180f111f2 0x2aa44f74253956a 0x8741c583f7155a 0xc16082770502)) (q (w 0x1c3428980dd006e 0x3c447c879d025a 0x87655a805f0506 0x94c10e824b1081) (w 0x17c36782f11692 0xa0c07880dd025a 0x2ad400182770502 0x87623a846280bf)))) (q (q (q (w 0x16dc11581bd151d 0x9dc1418a71010a 0x2ad40ef80370582 0x2fa410e864a806f) (w 0x94e3cd884c8497 0x34121c5c5631115 0x5d460382c9197a 0xf5602f82770506)) (q (w 0x16421fecab702e9 0x2304004411b8236 0x10ce3768888884f 0x11ee0da8bc51899) (w 0x2532219c4331071 0x20e43e3888900de 0x217c52487f88903 0x20e443c88891122))) (q (q (w 0x10bc41c44939342 0x13ee212840e8987 0x337a289c39b11b9 0x16461418a83165a) (w 0x3f22cdc61f19a5 0x13e44f745d581a6 0xd344c588108c27 0x1c3652982c88d9f)) (q (w 0x38a161c0550585 0x19c43c184db0e76 0x21bc22382050bde 0x2a844468d0510ce) (w 0x1e64652887906be 0x4c417982830b6a 0x217c41c89bb0b62 0xf416382c904c2))))))) (q (q (q (q (q (q (w 0x544085867701c2 0x84c45a841c8f07 0x29bc2c8838f00aa 0x143c0dc8a710c9e) (w 0xc941918a3702ea 0x3842d8835d0652 0x217c00482fd0cee 0x20e402f82c502aa)) (q (w 0xf407680e701e2 0x84e3c1867701c2 0x32bc41c82811251 0x1e0c1098159058e) (w 0x2092109ca15007a 0x16e440882130d9e 0x1e8c431421390be 0x16cc2dc886510d6))) (q (q (w 0x914504835f060a 0x62c30282a502ea 0x84c16482c7124a 0xb042d046cf81c2) (w 0xb143db8cb48b43 0x7f42d988630b42 0x28241af886b060a 0x1b3c0708213048a)) (q (w 0xaa461b45a190ca 0x62c65a81750f07 0x1a7a3cdc5a101c2 0x20241528649075e) (w 0x38416282490dba 0x10fc50b81488d3f 0x186c42d849f0bf2 0x143c6cb89430d8a)))) (q (q (q (w 0xd7c68b8d950b66 0x16843cd869f0b6e 0x1b3c06480e10426 0x59445945a18b72) (w 0x22cc53388888d3f 0x59440888391116 0x3002367c1770b62 0x278414a479b8c36)) (q (w 0xc5404a87790f52 0x57c3fc88910956 0x20e44458889039a 0x16c43cd835f045a) (w 0x3841af8d81189a 0xa5640886cf02ca 0xa5418285b10865 0x204436782c504c2))) (q (q (w 0x10ce0bb8a66852b 0x84c2d0829510bd 0xcdc127835e852b 0x2224032894c849f) (w 0x9840bb8ca91072 0xdfc1648811058e 0xd7c53f8db7060a 0xb240c581b50322)) (q (w 0x1cc4496437f8426 0x73423084d3012a 0x222407380f102a2 0x217c2d888b31072) (w 0xc143338625093e 0xd7c53f8db70c9e 0x6d40c881b91022 0xdfc06481650316))))) (q (q (q (q (w 0x250c3ca84b28373 0xebc2a685b10a1e 0x217c1f786c5020a 0x5c41bf81b9189a) (w 0x20bc14a41b99116 0x6e614a89810372 0x1b121bfc9810529 0x16d465583ef169a)) (q (w 0x6e40b2885f1ae6 0x189c6bd45a186fe 0x28243cac1750d9f 0x6e42d0879d8b66) (w 0x29f416241b986fe 0xdfe13d8ce11ade 0x16ac14a81b9105d 0xa562d48ac08373))) (q (q (w 0x217a2d0c97f01c1 0x16bc16541b98372 0x203665082771b52 0x98430288670a91) (w 0x26241658c01111a 0xd7c42f85b50b62 0x84c4c581b90652 0x2c246c2893e8a93)) (q (w 0x67c1028d27195e 0xb246dd81b51b8a 0x217c2da82cb00be 0x26040dc832906be) (w 0x2a3a2a4c98b0a92 0xd7c6dc8989074a 0xb143db8a7e874b 0xe94182832507aa)))) (q (q (q (w 0x222444585a10b6a 0x84c42f88910b62 0xb121d2c1b90a92 0x2d141ea811b8236) (w 0x6e42a485a1074a 0x184402f811a8373 0x17c164411b968a 0x1e3c0dc43a5858a)) (q (w 0x260c26480808373 0xcc42ce8671176a 0x152614189a71506 0x184605981fd1181) (w 0x2dc3088af11505 0x2ce47880070166 0xcbc690812d0695 0xa0c0dc81730662))) (q (q (w 0x3440cf432f8166 0x5c41548d17138e 0xa0c47082c281a3 0x96443242a994de) (w 0x6e42db85b51022 0x2212cc78f060a 0x34412c83270552 0xa0c0dc80ed01e2)) (q (w 0x2ce478832f0166 0x2cc02880ed084d 0x11d45ba40b391e2 0x24c2068cb71077e) (w 0x5cc4d542598262 0xb0e2738b708553 0x25145b889b9077d 0xd9c3128cfa865f)))))) (q (q (q (q (q (w 0x22744d787ca8697 0x562213c237046a 0x1846098808901da 0x5623dbc18f0749) (w 0x8dc6bf480f9182 0x9fe2d6827e9027 0x27b240ac00511a5 0x1a1c0c448198d02)) (q (w 0x21061a688ee8313 0x22b242dc03d1299 0x1a1c47142a7854e 0x217600388aa8d0f) (w 0x28b23a1c03d0e85 0x1d6c1094863868e 0x220647d82128eb7 0x24ca455c9130425))) (q (q (w 0x352c18743cb8796 0xe8633f83a0861f 0x26ca3afc03d0ebd 0x19fc3d548ad807a) (w 0x1ebe34187ae8f57 0x1cfa2a1c3470a85 0xd1c69f473f825a 0x23760038a1a91a7)) (q (w 0x109a471c3471aa1 0x19142674427845a 0x1a163428706899f 0x22da1a3c34711a1) (w 0x284548470783c2 0xd3c02383568143 0x1a0e341879e86af 0x22b21a6c34d0d61)))) (q (q (q (w 0x4d457d46818d02 0x1e7e09489f28d63 0xe9a456c0eb11b1 0x186c26740e581ca) (w 0x133e06d89fe874f 0x204245bc54d0a1d 0x279410d48d18b72 0x18d438948d98ade)) (q (w 0x119c2c081250c66 0x3445ba88670cd6 0xdcc20085bd1112 0x25fc161886f110e) (w 0xedc4be40d1911a 0x42c2aa84d50bba 0xcdc1ae82ed02ea 0x1a840dc8671060a))) (q (q (w 0x496396871f0e62 0x119e2ce866507f9 0x1a84016810b05d9 0x240918731024a) (w 0xb1416380c9031e 0x19c4182833702ea 0xdcc21f85f508ce 0xb60dc85a9110e)) (q (w 0x127c61780c90069 0x1bcc39780a30246 0xdac17480c702ea 0x9841828339066e) (w 0xb42fd866f0d7a 0x2d0c5d285ad0986 0x10fc41c80d108a6 0x6e4437888706e6))))) (q (q (q (q (w 0x3844bf85a70a1e 0x2da4215402d8b52 0x20e418283390b02 0xd651f866f0cd6) (w 0x1bc10d851b0821 0x1ddc1a481650f8e 0xbb437888c90e3e 0x20e426187f9022a)) (q (w 0x19c458483050672 0x2d0c242803508ce 0x16b40d988891022 0x19dc0dc84010b4e) (w 0x16a444385a101c2 0x236c1a4403590f2 0x1fe410f842f022a 0xca419c81751072))) (q (q (w 0x22240dc8305066a 0x4964b582ca81a3 0x2adc0ba835f1426 0x22342d3886701a2) (w 0x168443c80351af2 0x4941af40358b52 0x19c433787290df2 0x3462d481b90802)) (q (w 0x12542e881b70769 0x36542aa8a1f0922 0xb4197844f1756 0x6e420082c3077e) (w 0xcdc0ba83290b52 0x4964c080d1066a 0x82a016c4550059 0x134c1538935031e)))) (q (q (q (w 0x5d41948125005a 0x26040688335066e 0x168407089810b4e 0x38401a8980805b) (w 0x143c2a4402d805a 0x6e42008629124e 0x5946b940358652 0x4964c080e081a3)) (q (w 0x289c59e85811799 0x85c44686d10a0a 0x143c26188891686 0x16a444382e50b4e) (w 0x1bc116833502e2 0x1684650825b0f8e 0x19dc2d688110372 0x36a20dbc12501c2))) (q (q (w 0x16b40db88390b4e 0xd41fe41b7824a 0x4942d485a10652 0x36bc0ba4035836e) (w 0x6de09285a1036e 0xb0e43c84850d65 0x1f841dd81010a3d 0x58c17185050222)) (q (w 0x1c84064888d05da 0x17ec49086ad0e9e 0x1b4436986d7058e 0x1bc240821b04c2) (w 0x2c740e087c702ee 0x15542ee841f075a 0x1fe416184e3128a 0xc1419c8a250cce)))))))) (q (q (q (q (q (q (q (w 0x22240db8ab704ae 0x169c41c850f0986 0x221c2d68811006a 0x3842d085a90cee) (w 0x223c01684db024a 0xe92016c1b90802 0x2f1410c8cab02ee 0x28241af8811045a)) (q (w 0x5cc33b802d066e 0x19fc448403582de 0x1c842b1868c81c3 0x38412780350dae) (w 0xd628a81b90802 0x4060b8847b0059 0x324362849f01f9 0x49601682c9189a))) (q (q (w 0x2b6c0da822304bd 0x5d20dbc02d074a 0x22cc10c42c39a16 0x4940bb818b1022) (w 0x1c7436c872b036e 0x10042b1868d0e46 0x5c40dc83730cee 0x59401685150586)) (q (w 0x352201ac03501c2 0x6dc092c54d07de 0xcbe0168175110e 0x2b6c092c1250059) (w 0x5d41978255110e 0x16bc5f7867284ab 0xb40b48d310966 0x5a42db8d7282d3)))) (q (q (q (w 0x2fe419a8d0b0a96 0x9540b88627171a 0x4020b4c483005a 0x5a40704101824a) (w 0x6644dd40e1806a 0xb417283a516a6 0x1364596846082d3 0xedc24289350696)) (q (w 0x158c2d782e31112 0x66401681b90802 0x5dc10c86d70e42 0x29544438169189a) (w 0x20446df822d03f6 0x93c19b8a0906be 0x5cc01a84830cee 0x224401680e102de))) (q (q (w 0x29543cf40358cfe 0xca40db82051a4e 0x594417886f15b6 0x1e92070c02d074a) (w 0x81452a8bab140e 0x6e420081731412 0x5a601680f1058e 0x5a412f81970585)) (q (w 0xb240b2835d036a 0x323a0b4c02d01e2 0x63c0c58db70722 0x328419b8175024a) (w 0x3c4164816906be 0xb40dc840102ca 0x3840b4c82f10de 0x23944084035806a))))) (q (q (q (q (w 0x3860dc8a09049e 0x4942878d9b043d 0x20442d98795005a 0x58c0b287c700de) (w 0xb40dc889101c2 0x5a633f81690906 0x2c540ba81031019 0x2b6c19480e1036a)) (q (w 0xd40b483a51122 0x12ca01ac02d0cfe 0xb2408283af1286 0x143c36283ef1846) (w 0x5d4092821f0316 0x3860168a090b66 0x34c2081c9431b35 0x15cc5668ba70102))) (q (q (w 0xfbc1d785bb0206 0xb24626861b0d8a 0x49401681b90802 0xd601a888a8207) (w 0x31341af8dbf14a9 0x5bc19b8a09049e 0x49601683a502e6 0x5d436281050205)) (q (w 0xe9409282c9189a 0x2f045174103805a 0x5d45048caa824b 0xb45e281011a16) (w 0x1f1c459840a82d3 0x93e4648165036f 0x222c41c803d097e 0xd4408810302ee)))) (q (q (q (w 0x3840dc8adb1942 0xb2070cca115b6 0x40607081010f3a 0x10cc44440d181a2) (w 0xf406885af0206 0x5a408088111072 0x346070822d006a 0x3841d281b507ed)) (q (w 0x66400480d1005a 0x88c4068d75185a 0x38401683a5036a 0xf5a080c0d10652) (w 0x16ec5cb86cd0996 0x23d41028b090202 0x20346ba817516a6 0xe9419481b50446))) (q (q (w 0x6e420080e101a2 0x59c0db40d1805a 0x1adc26e88c90ff2 0x2a345e18839007a) (w 0x222c0dc817302de 0xd406888111122 0x3412070c02d02ee 0x3440168ac10f66)) (q (w 0x2a3458380088203 0x3840808171031e 0x30fa070c0d1005a 0x2e94163850f0af2) (w 0x2a340048285165a 0xb40688171031e 0xf412786b68203 0x2b0454781039072)))))) (q (q (q (q (q (w 0x5dc07088790202 0x224444581b9005a 0x38610580d11022 0x222c0dc82810205) (w 0x5dc06888111122 0x82c0cc8009160a 0x4062d980e181c2 0xa944048a450c91)) (q (w 0x16dc0688dc3043e 0xb41d282c501c2 0x1b740f5835e8207 0xdfc1d28caf0202) (w 0xb407085b70206 0xb1416480b50012 0x65456280088203 0x3842db850f0202))) (q (q (w 0x2a343c18a7e8207 0x40407085b70206 0x3842d9802d01a2 0x248439b84cc81c3) (w 0xf467284af0f42 0x20e444688790ff2 0x57c06880351122 0x40e5df8a7e8203)) (q (w 0x3c416382c918ce 0xc01681b90802 0x13743fc416781c2 0x57c448883910f2) (w 0x40606880350202 0x10fc3258ad309a1 0x3243d88123093e 0x103403283b702b2)))) (q (q (q (w 0x1c7c3d0872b0d1a 0xdcc25f8ba10292 0x1fe44378315007a 0x224441c88870ac6) (w 0x34401a802d1116 0x38409781b90802 0x4060af810102ce 0xbe20b3c76309bd)) (q (w 0x77c01b818b0766 0xb41d280d112c6 0x16ea01bc0e1025a 0xdc6e08a8d153e) (w 0x4041d28a7f025a 0x34401681b90802 0x101201bc16501c2 0x594080c8b30b5e))) (q (q (w 0x1004408888b1122 0xe9401b80d10372 0x5a601b85b7005a 0x222c0dc84010201) (w 0x5a40cb88111122 0x4060b280d1006e 0x158c242806f0e31 0x10040b2873f0f8e)) (q (w 0x2c3444580030372 0x20442d788891122 0x8b401a80d1032e 0x644092839f00a2) (w 0x384016803702d2 0xb2c2ee40358202 0xd9465985a90b46 0xde0168035002e))))) (q (q (q (q (w 0x24a068c11b0059 0x414324803708f2 0xb1c068830f1792 0x275c65285a707aa) (w 0xd40168017074a 0x3462d380348127 0xdc2878da10965 0xa54538816f0b52)) (q (w 0x193c6048479020a 0xb1c0128bc90c92 0xb41af8035002e 0x9840b28480804b) (w 0xc1410681b9004a 0x5dc41c803d06be 0xb2a012c0d10126 0x147a01bc0350b52))) (q (q (w 0x334c29a888710ce 0x1ecc15285e1111a 0x1d3c06880370582 0xf403782190da6) (w 0x83404988390f8e 0x96c11681770372 0xd4128825702ea 0x1eca012c02d004a)) (q (w 0xde01a825104ae 0x221c02b837303cd 0x21bc2d481fd040e 0x5440788155067e) (w 0x1bc438f820b02be 0xdc1af83051a06 0xb24162826104f6 0x1f1c03780931072)))) (q (q (q (w 0xb401a801702ca 0x143201bc1b9004a 0x8b444388fd0caa 0x3134446835f119e) (w 0xb1413080371b2a 0x1bc0498839007a 0x5c44881650f8e 0x6e4012802d006a)) (q (w 0xd464f8035143a 0x273c083898e804b 0x1874293402d8cb2 0x1f641708842806b) (w 0x11641438602806f 0x24e0da82c880af 0x1a6a068c04f07b9 0x21e442f88890956))) (q (q (w 0x2a2c56640e1905e 0x22f4606410199d6 0x41e4c0888b111e 0x229a08dc7811039) (w 0x496415885305aa 0x55667582091599 0xb8a0b4c2d51031 0x4447418f8ac6)) (q (w 0xc6c422400192a2 0x28a0ccc9910fde 0x66c26c41b986e6 0x30bc0a0419b89aa) (w 0x363c43241e78e5e 0x209c06987e283d7 0x302103c1b90282 0x7bc0ea421f902e))))))) (q (q (q (q (q (q (w 0x75617582e9008a 0x7be03782390e81 0x21444148a031141 0x9563558afc849f) (w 0x2b0a12dc3bd05c5 0x201212fc3730a0a 0x1aac2e3427b8b06 0x7343a84281808e)) (q (w 0xd540c48124852b 0x109431c42c3808e 0x227435288948597 0xbe643a88a510fe) (w 0x1962187c2370b95 0xcbe223838d12e6 0xd2e1bb81850a45 0x1a3a1bfc00513e1))) (q (q (w 0xb341688c1b038a 0x72c038834c838b 0xe7e06a880a8397 0xeb61f083e90ad5) (w 0x6a60d881a90a3d 0x272a1eac4ed19fd 0xae415f82cf019e 0xc0c0b182610fc2)) (q (w 0x44c08781c3038e 0x2bf42b781a50216 0x1fe43748735134a 0x217c031848502ea) (w 0x1e84412888910f2 0x1814330833f0f52 0x19241828c090412 0x174c2c089a106be)))) (q (q (q (w 0x43e10685bb0b9e 0x2e843d082530cbd 0x16044d0810f008e 0x33ac2c2833c821f) (w 0x20ea089cb4302aa 0x20a2104c83d0a0a 0x1324279433d94be 0xf8633785f908e6)) (q (w 0x348a1fec1cd1081 0x10441a681490ad2 0x1a72202c3730ec6 0x110c1a4804506ea) (w 0x10441d683930896 0x96c3a2850515fa 0x12fc3bb871f077a 0x35921c9c4bd0e76))) (q (q (w 0xc8c61443ad8646 0x10ae5e28ada8817 0x2132217c6a105d1 0x3b44cd4433804a) (w 0x234222cc1310887 0x11c255888b061e 0x219c6274467804a 0x7fa23dc88b1112)) (q (w 0x2a7414741ff9b46 0x1fea240c81103fe 0x1c32261c89b0636 0xdf2265c41d004e) (w 0xdf600183650756 0xdf42ac87b70ab5 0x16d42d585b1195e 0x159443b437d88b2))))) (q (q (q (q (w 0x1fda266c7c50fea 0x104e4db88850826 0x19b2016c02d095d 0x112c26689cd1882) (w 0x17bc221811f0c0a 0x6a418282990bd6 0x21cc315828f0a0a 0x2c3e2887110da)) (q (w 0x1ddc46f88110866 0x12bc4e782f9097e 0x9402382130b72 0x100405984590b6a) (w 0x132c00f870c899b 0xf6c187841f003f 0x19bc33683fb0b02 0x132e0018025008e))) (q (q (w 0x1c0c26583050311 0x11c5d0876f19ce 0x132e2008213004a 0x1ebc32b8649115d) (w 0xedc00f841f0b96 0x42c14784130986 0x18142658443023e 0x20441be84cd005a)) (q (w 0x12f439d8433102e 0x273c17c8ba10ede 0x11c10985b9095e 0x2cc22c85b5004a) (w 0x1004059888d0802 0x7c1308ae8803f 0x2b9a00fc5ab0b62 0x2314445437d902e)))) (q (q (q (w 0x223c3f082e1111e 0x20444438c2f0866 0x281c00f81610b56 0x24fc58544138b72) (w 0x23ac20e848107b6 0x273c198862505f2 0x16ac2578d0514fe 0x11c20082130b62)) (q (w 0x1fc0018433004a 0x323422c8abd003e 0x9841d28ca50036 0x16d420987b71582) (w 0x1bfc448401b8b72 0x20e200fc8391116 0x32a453f407f8036 0x342404580ed0982))) (q (q (w 0xa3c182830b0ff2 0x10cc03f888b003e 0x1fe00d85b91022 0x2ca17cc72f0281) (w 0x2b3c6cf43db8802 0x16d4001820b058e 0x3cc52e83db0b56 0xb1a105c5330952)) (q (w 0x3cc52e82c90206 0x2fa405985ab0b6a 0x144758c39078e 0x2e040798c7914ba) (w 0x2fa2081c4010a66 0x297429980050416 0x19bc233420b81e6 0x19e4182876f0c0a)))))) (q (q (q (q (q (w 0x87c5d0841f116a 0xf1c446841d0a0a 0x16c4444820b08aa 0x221c2d58025008e) (w 0x14cc5c083850b6a 0x10fc20082130b72 0x22c08180f314ba 0x10cc2da85ab00fe)) (q (w 0x40e5a8893880ff 0x2aca105cdc50935 0x1bc12d43859ae2 0x104e2568b3287b7) (w 0xd9c25284511571 0x11464b080088887 0x126068804907fd 0x5741c587750f8d))) (q (q (w 0xdac01a849681a3 0x16dc51540359702 0x16cc617805c88b3 0xc0c064826100be) (w 0x77c537815b12c2 0x2202ec58d023e 0x1740ac8089133a 0x170408f84b708b2)) (q (w 0x11642e0805d15da 0x244202ec967096e 0x4b436483030582 0x2bb4076808503be) (w 0xb1a02ec05d0ca6 0x174201805d1746 0x17044b3805d12c6 0x94388405d9456)))) (q (q (q (w 0x103a240c05d08cf 0x16cc24044978eae 0x3ec05580c28983 0x1b4034873503a6) (w 0x22043ad81f10ede 0x1f1c1de89df1496 0x83401e8889161a 0x57c4d084c10902)) (q (w 0x5942de838b096e 0x17432982130802 0x1462061c22d00db 0x1ddc4f489770a2e) (w 0x16f41c584810e3e 0x174109840102ca 0x10405581d28997 0x2bf407d856f0022))) (q (q (w 0x1cd44d2823d04b6 0x1dbc3e3806d12ea 0xef42c1827b0916 0x12041068677007a) (w 0xe2c25b815f1342 0x84c20081650b7a 0x1304444805d0ca6 0x1e9c56e865e80db)) (q (w 0x1b444485830996 0x57c4d084c10cee 0x30c25b805d0ca6 0x1b60b187e080bb) (w 0x562017c02f013d 0x16b4445409f8192 0x223a02ec05d0902 0x30e41287e111aa))))) (q (q (q (q (w 0x74e444825510bd 0x178c11ec78d0c29 0x5f42b6857b17a6 0x1a8435b87770b06) (w 0xf418687a319ce 0xf45e9823c84ab 0x12061668818847b 0x9542f18bd70b91)) (q (w 0x267c0be856d0af6 0x339c35086b70eee 0xf418687a308de 0x5f62c1868107ce) (w 0xf9c0be839b1605 0x1c2c37a85c905a2 0x339c38186b7133e 0xf418687a308de))) (q (q (w 0x21a20bec5830d02 0x1c842b4840d0b6a 0x103c00680fc8737 0x2ac1e2844d0d26) (w 0xe6c2f78a930972 0xe5c1ce85391132 0x12f439787210e1e 0x12bc4e786b70eee)) (q (w 0x1e8c23785bd0cfa 0x160c340803d061a 0x1c9438b884303a2 0xf8c28280cc801b) (w 0x1ddc2e2800d06c2 0x8f45e986810d6e 0x210c2de867d0b06 0x36120823b02da)))) (q (q (q (w 0x17c421085b910d1 0x20441368a23001a 0x8dc12a8bd3047a 0x19f467386a102fa) (w 0xc343d1846f0b7a 0x22842c18681007a 0x339c38184811086 0x210c01e85bd0cfa)) (q (w 0x3364ea82b8801b 0x5f617084a11155 0x19c211ec3e911d9 0xb8440c4255968e) (w 0xe6e25085d486c3 0x23f21cec1c30455 0x22e417f43c58f76 0x15b41db81c309aa))) (q (q (w 0x17ba1f1c5831526 0x1a243828269088a 0x164c30b87670ed2 0x440fa81af0b86) (w 0x86c1fc83970086 0x237c67386d9193a 0xf9425789cf097e 0x27a2021c505063e)) (q (w 0x314c04042698ec6 0x22321f3c5b90d46 0x83c17443e98c16 0x29aa107c26d0706) (w 0x9140ba840b0c46 0xca456d824d0492 0xca42d98a60881b 0x88454a424d849a))))))))) (q (q (q (q (q (q (q (q (w 0x9240ba824d081f 0xaa2126c32906be 0x94206824d03b2 0x22cc24283d8849b) (w 0x22243e3888b10be 0xd7a1ecc8110716 0x94154840d83f6 0xca420644218652)) (q (w 0x111624487e0881b 0x2604388888f104a 0x2b6c6d7820514aa 0x984126802510de) (w 0x10840b1840d05f6 0x33dc21542058652 0xca4012861b14c2 0x312206c017040a))) (q (q (w 0x1942057c47f015e 0x10b456d81bd08ee 0x2a4405782ad02ea 0x2be194815f05fa) (w 0x15dc3288c1f1511 0x2e543eb8adb037a 0x19c0af802502ea 0x108600b832914c2)) (q (w 0x5c456d81651b7d 0x5c03380af0842 0x2be1e78a3a80cf 0x7a4057829b1a65) (w 0x1f5c17b8005000e 0x22057c47d1886 0xa6c2d785b10712 0x2384094815302a2)))) (q (q (q (w 0x2bc17e85451522 0x6f40da81bb02ca 0x189c0ba8b9515b6 0xca4012815f00ce) (w 0x19e2068205049a 0x93410285750a89 0x19c5c88b951612 0x2be194840d004a)) (q (w 0x1f1c44581ef10bd 0xe2c4088887104a 0x1c2ba81e8836b 0x2e445ca80af1886) (w 0x10340338a3f1612 0x8141268329004a 0x222c29b80c280cf 0x26044478063110e))) (q (q (w 0x944378811015f 0x94388824d00ce 0x28f441240c3849a 0x7be012886f0377) (w 0x1cbc07e83730f1d 0x1f8416c82bd0dce 0x223c0318887104a 0x30bc06184671022)) (q (w 0x934012886f00ce 0x24ec0cd40c383de 0x9441240fd8262 0xe262d480c283df) (w 0xf3e3f080d31259 0x98444787110889 0xca443785af0a8a 0x30c0128205049a))))) (q (q (q (q (w 0xe24033898103de 0x151417b892280cf 0x95c2d385d302ea 0x58c03340c38652) (w 0x9bc13289cc80cf 0xf84114897a840b 0x33ac1fd81471702 0x24745ca861b14aa)) (q (w 0x2604194806716a6 0x70c0238025105e 0x7bc023414798f6 0x30ac479888c83df) (w 0x221c0ba843f06da 0x126424d86050a1e 0x275c2d485350aa6 0x1f8448684ad1292))) (q (q (w 0x30a1c4c04712fe 0x2d4c106814704a2 0x11c63d81c312fe 0x11c63d897f15b6) (w 0xf863cb80468187 0x2aaa206c64102b1 0x17d420680ef0346 0x154c57a86490952)) (q (w 0x58c0128a7302ea 0x16ac20585a902ca 0x70c1f081a3808e 0x30c0a38c7b041a) (w 0x308453981748843 0x36b41f0842b808e 0x30c63d81c30842 0x37321f0c047028e)))) (q (q (q (w 0x11e425983650752 0x10ac2a98af50c92 0xea6023801714e6 0x31ec0e183e10f2e) (w 0x11c0a380c302c6 0x107c08785dc87c3 0x9433b82e31122 0x4c46ae85a902be)) (q (w 0xbec19281750aa6 0x16ac42f806f0816 0x31ec0e183e10606 0x30c00b81650f8e) (w 0x1fe2087c047028e 0x43c39186bb0286 0x6941c480090016 0x5d428789a119be))) (q (q (w 0x4a40a88131025a 0xc1419285a90216 0x70c20582fb0606 0x1f1c0af8c7b1112) (w 0x51c061801702ca 0x11a005c3e1008e 0x19404f410f8766 0xa9407c4143857e)) (q (w 0x30c1f0825102ea 0x31ea07cc147008e 0x95c07c438993a2 0x3e60a3804707c2) (w 0xd74087800b1b59 0x30c023814718f6 0x2c07c83888017 0x210445d8d768017)))))) (q (q (q (q (q (w 0x1b207cc9c90187 0x1b60f7804701a6 0x3e444685d71add 0xa94669888703de) (w 0x95c116897f02ea 0x33207cc04704a2 0x19dc10a86d31236 0x9400b8825045a)) (q (w 0x6043a640cd808e 0x3e44128261019a 0x11c012800b1112 0x368a07cc82f019b) (w 0x24745ca8c43000e 0x1e6c02380251802 0x51c48e828a828f 0x11c01289810f36))) (q (q (w 0x33607c80cd041a 0x86c07cc06f13ed 0xe261af8046828f 0x22dc0f240cd819a) (w 0x33e40ba43b387de 0x186c0f283e18a1e 0xcdc5f0828b017a 0x944c0882f0652)) (q (w 0x216a145c2a3008e 0x221c0c081438286 0xba4377891b0b52 0x2f8441288390172) (w 0x98401286770652 0x50a205c047060a 0x2e4174896d0cee 0x11c0128be11072)))) (q (q (q (w 0x50e0f7830504c2 0x58c6d681a30751 0xbc4179810f04ae 0x16a444381810286) (w 0xa2c205897f03de 0x83402380cd1112 0x3ec43c40cd8016 0x21bc53289a11aba)) (q (w 0x1b4c39b872b040e 0x1bc21f821b0da2 0x217c3e38603093e 0x5940af8dad15ea) (w 0x9433b81630b56 0x11c4bf80cd0016 0x145428781ef0302 0x29942d584928287))) (q (q (w 0x44436f41a3819a 0x48c16b83770ff2 0x246c39582ed057a 0x86c36886d31242) (w 0x34c0c0867710b6 0xbc6037878e840f 0x7b40d1886f040e 0x17ec21f861f02ea)) (q (w 0x2224066800b0c06 0x50c28a850f03de 0x5943e3815f1072 0x43c182897f008e) (w 0x216a0d1c7e10286 0x68c446826d05e2 0x222402381650f8e 0x20e40f78181060a))))) (q (q (q (q (w 0x11c0b18143021e 0x151441c410f8e9a 0x19240d1c6050326 0x22342828173019a) (w 0x16a444388891ade 0x25fc1af822d041a 0x2c0f78047021e 0x11c405880c4840f)) (q (w 0x187c67082ad0bfe 0x81c29a80c3111a 0x58c2d4850f110e 0x2c0af835f045a) (w 0x7bc4bf8889019a 0x5d2058c10f008e 0x43c02381431b12 0x11a058c74d0162))) (q (q (w 0x1a2c174410f86ba 0x15120a1c26d193a 0x58c02342078652 0xdde5e7804685e3) (w 0x24aa1d4cd790a89 0x2adc023440b8bbe 0xedc3ae88788843 0xb8c12d810b10de)) (q (w 0x248439082ed0d1a 0x1bc10d86d10dae 0x19dc20f8b1d0f8e 0x11c01288250302) (w 0x10ae5b4887884b7 0x328c085886f0e36 0x1b4c490874f05da 0x11c01288250da2)))) (q (q (q (w 0x96c2ee81470a6a 0x95c0668677134e 0x16a444381810a1e 0xce41828025104a) (w 0x222421083291072 0x11c058800b0f1e 0x9b407c885a828f 0x11c01288250302)) (q (w 0x95c0a3888c84af 0x20e418285a9110e 0x1e3c44484210652 0xbb20a3c0470162) (w 0xef44908879164a 0x86c46c86d1076e 0x198c0b287c700de 0x33400586770bf6))) (q (q (w 0x51c2c088890f1e 0x9405888250302 0x95e28a850f008e 0x20e207cc0f9008d) (w 0x1084182832904ae 0x95e3a680470162 0x141410d89e50ad9 0x1d3412dc6770302)) (q (w 0x160412b888d01f2 0x22243c7800b028e 0x51e0238025104a 0x51c1bb85d906bd) (w 0x48a12bc0b1008e 0x188c300843f00da 0x328c29a828902ea 0x21e4532886f06e6))))))) (q (q (q (q (q (q (w 0x1b4c1de872b0e9e 0x96c10d88d9111a 0x19dc28788870302 0x22243c780cd0016) (w 0x11c0a38025104a 0x1b62d482570162 0x221c28281a30cd9 0x2224066820d0b52)) (q (w 0x2c1168025104a 0x9440ba8bfd111a 0x1e3c07c806d0b02 0x2c4023814706ee) (w 0x11c1bb835e80db 0x1b6058814700da 0xf62058cb6b17a9 0x1274637841b128a))) (q (q (w 0x324069809f10de 0x9441289810cee 0xc4c4e540f9808e 0xa640af87f90222) (w 0xafc15d817902fe 0x9441286d31236 0x248417482ef008e 0x2c33b82170da2)) (q (w 0x4542698878828f 0x57c3f087f901f2 0x42c023816302ca 0x17b421f80ab028e) (w 0x223441c826d05de 0x944c088250f36 0x24840368c010c0a 0x8b410b86d1139e)))) (q (q (q (w 0xe24058800b0cee 0x3e6023820d019a 0x3e40a3c06d105d 0x140c2f38c6281f3) (w 0x8a41f741a3887e 0x95e446822992e2 0x15341c584971b05 0x85c0b285410b6a)) (q (w 0x5dc0c088c90e3e 0x9b4174885b0de2 0x20e40ba8229111a 0x9433b8889104a) (w 0xc1403680cd0016 0x51c19a83370652 0x260207cc04701f2 0x3e607c814780da))) (q (q (w 0x11a114cd91008d 0x16fc2b6425b82ca 0x1b4443380c3144e 0x221c4b88841111a) (w 0x1bc42f85b50a1e 0x2c10688b30f8e 0x209444480f9019a 0x11c417825b004a)) (q (w 0x1bba144c06d028e 0x50c17485351536 0xc14194883904da 0x201c412800b0712) (w 0x25c44468505004a 0x225444480cd0a1e 0x1f3403788650b6a 0x51c023882f04b6))))) (q (q (q (q (w 0x50e144806d01f2 0x64c41f83290161 0xdb420e8bfb0c0a 0x15b429183b70b02) (w 0x14d4513874f0ae2 0x85406186d10da6 0x22342828143045a 0x143c403889512e2)) (q (w 0x1f3403788650b6a 0x2094417825b0512 0x3e403281471112 0x83402380250cee) (w 0x2e03680cd0016 0x1b64b8861b07c1 0x2232058c2f10fc1 0x188c6bd40c380da))) (q (q (w 0x3e621f82f8819b 0x29420a1c55702e9 0x19b433783af0b2e 0x11c19a86270c92) (w 0x64e487888c828f 0x20ba144c5a70015 0xbc6023828913d6 0x1ae409f85010f8d)) (q (w 0x32c16780f70de6 0x25bc50682eb019e 0x5d408a81a504b6 0xce419a826d0ff2) (w 0x2b6c1af8839060a 0x221c0c0887905e2 0x2094005882f0b5e 0x33e02380250512)))) (q (q (q (w 0x117207bc0811599 0x30f45e383370286 0x24342568bf906be 0x3dc44680cf0fc2) (w 0x20bc2d785b1008e 0x192a067c00b0512 0x165c5c0835f0cca 0x20bc0058047019e)) (q (w 0x6f40ba40cf8512 0x2e0409fcbf90c9e 0x20bc00585990b2e 0x4fc41741438512) (w 0x17b40548986827f 0x16402d8b1309fa 0x26c04c818f0062 0x217c3e3802f00de))) (q (q (w 0x273c35487211116 0x85436886d70e6e 0x13bc2bf87f90386 0x43c33884db17b2) (w 0x6f41c586490c0a 0x5d411487e1034a 0x2e040a384ad0952 0x2c4178677027e)) (q (w 0x9414488250302 0xc60a1822d008e 0x1c1b5821d18dd 0x18945cb83d707e2) (w 0xcdc5e581fb0ce2 0x3dc44685110062 0x16bc44380cf0286 0x2c41780470b62)))))) (q (q (q (q (q (w 0x13da018c28910f2 0x2e0408c40598796 0x1645d3851080b7 0x5d402d83650b2e) (w 0x20bc0238337066a 0xc400585af0512 0x23c52c800880b3 0x2e5c26383d31566)) (q (w 0x8a4254813f03f6 0x19c452a8627128a 0x1641c481430cda 0x20bc10680310b62) (w 0x6d2018c00b0512 0x21bc10685b104b6 0x11c0058031004a 0x2e00585af0512))) (q (q (w 0x2e00582891301 0x2c40885ad1301 0x16648e81748063 0x11c0058a091021) (w 0x2c4088bb900b2 0x1660238031002e 0x16204dcb8117f1 0x16600588110b66)) (q (w 0x2042054c67713c5 0x3de00580cf8b66 0x330c3c582cf0c31 0x12741b880c90e12) (w 0x14742dc836d10be 0x16c32483df0a6a 0x1bc446f86310ca6 0x17bc235843f1236)))) (q (q (q (w 0x26b42f586050162 0x221c282826d0dde 0x223451188890b6e 0xc1407b828b00da) (w 0x5c0ba800b1022 0x16419a83370062 0xf0442f410f808e 0x1a240e885710b72)) (q (w 0x330c1678ce30f0e 0x21bc1a5844901a6 0x26b42f780b1021e 0x1bbc46f87771236) (w 0xc143298a230de2 0x221c282826d0c62 0x222400588110b6e 0xa2c19b806d111a))) (q (q (w 0x16419a8031002e 0x1e12087c04701ee 0x1a3c67181c9085e 0x194c0c286890f0e) (w 0x9b40d28631060a 0x20442db88870a0a 0x1b444688890016 0xcd4145833702ea)) (q (w 0x43c086811101ee 0xce401880170ff2 0x1a2208cc04700b2 0x7243aa868f0696) (w 0x46415f80a90dd2 0x141413681a5060a 0x2c40885b7110e 0x1b444688890cee))))) (q (q (q (q (w 0x43408880f70516 0x1fe408780b101a6 0xc400b81750672 0x11c02c8335066e) (w 0x251424f8cee8153 0x1abc4e786cb01fe 0x1b9437386e10eee 0x2a414e82a11986)) (q (w 0x20442db88870a0a 0x1b444688890016 0x21e408580f70516 0x43c05880d3022a) (w 0x5c0ba83390ff2 0x16419a83370062 0xb3c05440ff808e 0x22343c286e91986))) (q (q (w 0x34c07b828b00da 0xcdc01880170162 0x2a60238059066a 0x2a42f5860501fd) (w 0x16dc443850504da 0x2234444800b1022 0x5c145833700da 0x3dc02c83350062)) (q (w 0xf34004406d808e 0x139c52b84d508ae 0x1b4437805b140a 0x43c085811510f2) (w 0x204401887f902ea 0xcd419c83370016 0x20e40f7804700b2 0xc602380590652)))) (q (q (q (w 0x2232023cc9b1119 0xc441740598bf6 0x2e00588110b5a 0x108c510403199ce) (w 0x2f4518405b98a6 0xdfc446406d93fa 0x2c600585948153 0x6b413682cd03a9)) (q (w 0x129c0378ccc81ef 0x19c2cb809a81ff 0x217a04dc6cf15ca 0x2232087c16511ca) (w 0x23fc446411188aa 0x4fe00583588233 0xd4a0a1c00b06b5 0x177c14641478016))) (q (q (w 0x6f62ef8462834b 0x22320e8c61b1119 0x2c32141d58c42 0x7ee005863c83df) (w 0x118210ac4531119 0x177c23242298bbe 0xa2622d888c84b7 0x172a145c5f51119)) (q (w 0x2c32f428d8016 0xa8600585c8853b 0x1972178c00b0cb5 0xa0c44642f98016) (w 0xc4e30e888c8507 0x2232143c2871119 0x2c1aa4285850a 0xce600585cc866b)))))))) (q (q (q (q (q (q (w 0x22321a5c00b1229 0x177c51443538eba 0xd6654f888c86ab 0x22321adc00b090d) (w 0x2c5d04371959a 0xdfe005848c86ef 0x12ba0a4c00b0291 0x2c25e43898016)) (q (w 0xf2e00584be875f 0x22321e9c00b0e89 0x269c44643df930a 0xfc6005852c87c3) (w 0x223220dcbdd1119 0x2ef44464421975e 0x10be3b6888c8847 0x1ed2222cbdf1119))) (q (q (w 0x308c44644498016 0xdee2ef837a889b 0x323a229c00b13b9 0x31c444644558bbe) (w 0x11762c2888c88b7 0x31fa230cc2b1119 0x177c14844638bbe 0x11962ef8b9c8523)) (q (w 0x17ca233c5df126d 0x177c546446b8016 0x11fe5f2888c88ef 0x2232240c00b0cf1) (w 0x271c44644879282 0x122e629888c8913 0x2232246c5df0c51 0x2ddc44644939532)))) (q (q (q (w 0x128652a888c892f 0x2352253c5df1951 0x177c31644af8016 0x12de2ef8cc08967) (w 0x22321f7c3ef1119 0x318444644b9976e 0x12fe664888c897b 0x2232260c00b0d4d)) (q (w 0x176c44643a38746 0x132e5af888c898f 0x331a266cccb1119 0x177c5cb44d18016) (w 0x138e326888c89bb 0x302276c00b0dd9 0x2b1c44640c18016 0x13f6675888c89ef))) (q (q (w 0x2232286cd091119 0x2c236451199be 0x145e005873888db 0x26a21fcc00b07f1) (w 0x2c2be45198016 0x8fe005823e8a4f 0x2e5227fc00b09fd 0x2c3c9452d8bbe)) (q (w 0x14e62ef8caa8a67 0x22322a4c5df1af1 0x177c358454b9b36 0x155e005862a8aab) (w 0x150a2accac51119 0x177c3f945438016 0x158e2ef87988ab7 0x1cfa2b2c5df0d21))))) (q (q (q (q (w 0x177c47c45698bbe 0x15be3b9888c8ad7 0xd32040c0811119 0x2c31d434d8016) (w 0x146028888c8ae7 0x22322bac5df16ad 0x1a1444645779162 0xee01d888c8af3)) (q (w 0x36b22bec5fd1119 0x2c1c6457f8bbe 0x16162ef8d00871b 0x252a09bc5df026d) (w 0x2c573458d8bbe 0x1656523888c8b27 0x22320f2c1e51119 0x250c44645a192f6))) (q (q (w 0x16fe670888c8b47 0x234a2e2c00b0e85 0x2c3d845c78016 0x172e00587188b93) (w 0x223218fc00b063d 0x177c46e427f84fe 0x174600587148b9b 0x2232059c0b31119)) (q (w 0x177c538459b8b36 0x92e2ef824a8bab 0x22322ecc5df10c1 0x177c5ad45db91e2) (w 0x178e2ef8be88bc3 0x59a2f3c00b0cb1 0x2c47141678016 0x8762ef821c8be7)))) (q (q (q (w 0x66a154c5df0551 0x554446419b8bbe 0xa062ef828082ab 0x22322fac6c51119) (w 0x2c10f41018202 0x17e600589d8843f 0x2c622fdc00b141d 0x2c16545fd8016)) (q (w 0x131600584c48597 0xcba02bc0571119 0x2c127432f8016 0x72e00581ca849f) (w 0x22322ffc00b19d1 0x1f3c44643d587aa 0xeb61d6888c8c03 0x74a14ac00b0529))) (q (q (w 0x2c1be41d38016 0xe4e005839286fb 0x101201ac0351119 0x2c01644058016) (w 0x2c187402d8bbe 0x180e2ef87d6861f 0x22321c2c3851119 0x110c44641138226)) (q (w 0x16462c8888c8887 0x9a2021c00b0085 0xf9c446400b8016 0x3f62ef80fc84d3) (w 0x22321e7c5df079d 0x177c1d443b38766 0x336066888c8753 0x1f0202dc05b1119)))))) (q (q (q (q (w 0x7c42643e79a7a 0x177e45e8cd8803f 0x164a305c5931099 0x39c1b146158486) (w 0x17456d889086c7 0x6fc39b838912ce 0x42c43c8889090a 0x16cc2dc86198262)) (q (w 0x293c21f8223032a 0x17453c4195940a 0xaac084422394ee 0x12b424d864b003a) (w 0x2e0469242ab82d6 0x11841ff861b82ea 0x92c030859f0836 0x16b43518005168a))) (q (q (w 0x16cc00185b907ba 0x3bc39e84f50556 0x16b421d8a050262 0x76411540618b72) (w 0x26c5dc86dd02ea 0x10f4325409b8652 0x26c0b584ad178e 0x2814098873d000a)) (q (w 0x1840ca85ad0112 0x1194207835e80c3 0x65404d84a50966 0x192204dc0890b5a) (w 0x16dc2d68249117e 0xbd415687e88497 0x92c11581d905ee 0x129406280ef0136)))) (q (q (q (w 0x2240ca8005095a 0x1e5a04dc73d140a 0x26c2308c630dba 0x18455984ad02d6) (w 0x186351873d140a 0x12d424783b10055 0x74c43c402b9b6a 0x21e402e88908137)) (q (w 0x3164d0809b00bb 0xae01584790656 0x21e4444860f01c5 0x87441686dc81c7) (w 0x38c4d0832b15b6 0xdb41c580050426 0xac24d8499087e 0x16e40ca806102c6))) (q (q (w 0x1cf408585ad0b66 0x2814098808901de 0x20b436e861881c7 0x26c4d0832b043a) (w 0xac24c843f01c6 0x1cf4002802502c6 0x16cc04480ef0216 0x16b40ca8a050262)) (w 0x15c0610b72 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,626472621396650709729910726718),(5,3948013103325702045758),(6,614088988508747883508341940279),(9,10847144907794660253719),(11,139104932995265),(13,963884132261617799),(15,1135039060379123759),(18,1581239),(21,7932969249239272128647),(22,579425459663488706752232800306),(23,82209907568657337927475207),(24,3539006),(26,75264155635162102235725938),(27,9150422813657874776121),(29,9187537010630480781426),(30,516155),(33,20605366681673887102344423472401563686),(35,9298276030114096889970),(36,321265438754912535830947586691931193868431),(40,846779546564911218),(43,1017931725836279922),(44,134155586650226),(45,41210652236185541281023691633890377842),(46,16913219647),(47,1121499123834839191),(48,9187446925443323789447),(49,126456051392551),(51,139102583791803),(54,579422134675082694567583178890),(58,134154512908402),(62,788223404620783751),(63,136903090692231),(64,995415378846400626),(70,986406528444915883),(72,1139547610090455154),(73,100617193595030),(74,130872971751863002314694698),(77,8634058124470709108762),(79,10335928343),(80,4746626129676867019466437041701006),(81,1540279456911474758),(84,8486470661086043594866),(86,1751915099662180358),(87,614090803521047506707745849391),(88,508963937866727472),(89,102816619053134),(95,1116998272919207993),(96,35738289143856),(97,76473745623115283454853234),(98,9298212975323011842074),(102,9335133493863415980146),(103,1925166),(104,594273484329533336581885665339),(112,76171182126839191988322346),(114,9187559539076192723097),(123,52174531574125303540517569615538561070),(124,1932160244524965910),(125,1558296054712647754),(126,8080637785668333297779),(127,69520835506133846053937167),(128,9335174018562608398450),(129,529884280459922632698239615001),(131,113648177709826069652488308),(135,113262650056719),(136,120410953375858),(137,626472923849592648565219623026),(139,1824007880823758854),(140,842271545871089778),(141,9150449853955188408377),(145,1540278906820018198),(146,9150666030035837517881),(147,1139531114798727325),(153,8634062628076712738963),(155,70730241085226080816947315),(158,15975362285431414972430),(159,1441187619047669808),(160,1540279456911474710),(161,1441187618913452080),(162,986402131471908998),(163,11806208975238779568176),(164,3440702),(166,9150666052579047956630),(167,28724166703),(170,1139547609687761010),(179,34155954825249060804501518),(180,11806479223652350386231),(182,222104838832168),(190,299615645461887267889878343702),(195,50180425800181940729301195231133532202),(196,1441214007528095791),(198,1139540462124204220),(199,100952906644960378473758734),(201,1139547609016713330),(202,968376735967273095),(204,1135009371148263485),(205,8080637785666051260531),(206,8634058074443668545626),(208,41874576557865098696580131602163679366),(209,97863179329587),(210,819754100241612915),(212,1612345298024603689),(217,1974499),(218,72544035606993247350685783),(219,747768377314694165829284913190),(220,12618036865563303231567),(221,100065759387671),(222,981901281160478835),(223,1558295504352788506),(226,7870322661647908724924154431004710),(229,3800385095994014294027),(232,139104933027954),(233,8634004018602950770714),(234,139104664330354),(235,32038674276311596202786826),(242,1139547610090717298),(243,129666444702583427904978966),(245,8855473096552094556231),(247,1693419987324829752),(249,6937153602761000305435512970862614),(252,9298140883638609731611),(253,1693419988130267224),(255,579418808948415062281202778248),(258,284758549830683712087677796358),(259,76473192036149335736828076),(260,8634112156672665083962),(261,69521204589650608743833750),(263,6369444173129812637842476311650351),(265,639039),(266,120410819158130),(270,1103501769634365555),(271,8855220860884947025980),(273,1135026965751185471),(274,118210050842771),(276,963886882650996851),(280,12282159190),(286,37480722275687667310362664),(287,1441187618577784849),(294,139101174456495),(295,792356587177400500631468752944),(297,105563586273341),(298,9335043406478376927403),(299,1139547610627326066),(300,986406528444940463),(301,981902380672106611),(302,1080969475833340078),(303,886401642377635721902182555727),(308,1098999819543109746),(313,6368958884011645846577117779017768),(314,34456525915544702910005271),(316,128103306305670),(317,13577366650333239771216),(319,132503701987442),(320,4746623651378383082843009983168538),(321,102816619585650),(322,100617327632498),(323,102816350888050),(324,120410684416114),(325,134704335839346),(326,1657386792527724592),(327,62126769537071),(328,6899902034917157068915),(330,481918149437284378),(333,121510666248348),(334,1711436585126035516),(336,1657386792527921200),(339,1053963273782313099),(340,9334894774494520754291),(353,6490985163970653630572395797905455),(357,13577312604387052888081),(366,9334894775043940892811),(369,1504246261309063182),(372,1414163272303001642),(373,1414163272303001626),(374,1414163272302936090),(375,1414162721943142426),(376,1711436585663037500),(380,1711436585662906428),(391,13577312604387119996975),(393,136905641074802),(398,1747465378990456861),(399,481939041164967978),(400,37478951172067865624117276),(403,102814740267142),(407,465521976333532556917394300990),(410,1441187619047702584),(412,1657386792259289136),(414,8634112154473641828406),(417,100617059188874),(419,130872972157190267312922638),(420,13355924648408021327914),(421,1441187618913476656),(422,463901001343385614),(425,986406529451376754),(426,1103499570611110003),(427,1441187619047702576),(428,8670811988389457387634),(429,279253966913945622),(432,11806479223652350386201),(433,12282126478),(440,1139547610761887858),(443,3383358),(444,8633913996085943459883),(445,9187460451637516640371),(446,8855220860884947025976),(447,544999332492329016),(449,11437499272096421175334),(450,76171477238713925323776114),(452,3407934),(453,131955220938833),(454,4243165518152533000218),(455,1035947225669755014),(456,927842140230410384),(457,284758551601755814940188852238),(461,12618117929805699014681),(462,792729752825872427),(463,93694961032858202682998803),(464,37783101309053562094321711),(465,986406529921523826),(466,136901748514982),(467,5132066197918740406717715165331656),(468,5132046387552089907998960790126707),(470,869297544567668850),(471,3506238),(473,9335174026261203066994),(476,27506161805062804009533446),(479,8634067138824709456076),(482,747788326361744865268194467854),(485,3473470),(487,846816881224260179239895752759),(489,3948017612972844769342),(490,1139527816330846322),(491,995415378242396298),(492,594281949061138241086078566442),(493,100949253950924861789822993),(495,124259646742642),(496,124259109585010),(497,7708211984171665776226566818062434),(499,9150449851753615007760),(500,9335174026812032729202),(501,198465338834984),(502,117657945579609),(503,139104932921458),(504,4612172457219889520669),(505,139102919409821),(507,1139513522344231051),(508,279249568330498086),(510,91277847448039477437923375),(513,100617059221639),(514,264950301457015742814237351950),(516,118207567044679),(517,9335169523759611019379),(518,8486470663288825004182),(520,1504245711217672206),(521,136903627784345),(523,66196621656182437750923407),(525,1121520566459342962),(528,9335174018015335997554),(529,76473745654661923538010226),(531,584378429263391017159820189743),(532,131953073455153),(533,119857236893723),(534,9335151499467107565724),(535,9003029041347177382002),(537,1499200),(538,916146356987535491015058538524),(540,11806781000567619043384),(541,131955422773392),(545,9187514494833447780466),(546,986399381619105906),(548,34760417753075723381891134),(550,124259378307186),(552,788214607252701318),(553,2398346971951317467150),(554,569508639874179046496250413171),(556,15503720511),(557,1017933926738862194),(558,9335174021861613166706),(560,1121520564580032626),(561,58337570698438026057629811),(563,569508639874179046496250486899),(565,4243233078742872473638),(566,931043344219167655751412285492),(571,76171514195260711850270835),(573,109417084915129658790273098),(575,846779544618819698),(576,522480785270915134),(578,119860592730187),(579,1098981675721973874),(580,134152365400178),(581,1099002568590942322),(582,9335169526508390031475),(585,1099002566443196530),(587,102816619479154),(592,1139547610761625714),(595,9039742366263752638579),(597,138554573144173),(599,36573843357957120254591001),(603,1135044010798555251),(604,1121511768487010418),(606,8338874179505261527154),(607,986406527370879090),(608,32989308665882),(609,9298194926832661831741),(610,481917599077490714),(611,986406526230118514),(613,1139534963089514610),(614,9003065053099081228402),(615,96217603448967),(616,3357663246472329019406),(619,990912328102002771),(622,1062978718233084019),(623,100949475365900790123339790),(625,1049459124130619506),(626,79169199677487),(630,481918149437308975),(632,66524816007216),(635,1121520564311597170),(637,12322933991431280402446),(638,1139547609687883890),(639,34760565381070958293868591),(640,15717511525130361974661126),(643,61479310120983581885907971940762877992),(646,1139547607540146290),(648,8338910223695174844530),(649,36271648864106050285371436),(651,4243233078743140909098),(652,1441187618644942865),(659,463901001410535438),(660,6936818045460759527558),(661,8486484144393913065499),(662,6936818044912748806259),(664,1040449725516800150),(665,517946946456313882),(668,69520097640894297032425587),(671,13208413748962376736809),(672,8855473062466562695215),(673,2398346971951317467174),(674,8633923006042299809964),(676,1139543209829310579),(677,76473745587105177529417842),(679,12322888955985366491143),(682,8080637777418975797363),(683,35737886384145),(684,124257096065138),(685,981902925864427635),(687,76473192009122789901680778),(689,8043748803866770071667),(690,569518312461471699435135221875),(692,66195625441946407068024947),(693,8080637788417044865139),(695,124255217016946),(697,96723215973969593341820976),(698,851280397144834163),(699,69823546729544850863652978),(700,1042382087290659613793833115686),(701,562985691509047338),(702,70729060313450380912541810),(703,1121528811319795827),(706,1044962120431878259),(708,86319783485497),(709,968376736504135827),(710,579422134970316159343226077299),(711,1139531116342124698),(712,8338910223695779127410),(713,35738289111088),(714,76473745587107379573063794),(717,1121528813870030962),(720,1139547610493419634),(721,9335174021863491952754),(722,75264635318065312367788238),(735,136903694655602),(736,1523775),(738,1441187618846343197),(739,96723215973965195295293487),(740,3800425643785434152982),(741,34156139261164601313984526),(742,8670811987839701573747),(744,32342566113845914806902846),(746,1135044010865754227),(748,7505070978810781986970028349177906),(749,102816619348082),(751,111230326025496486014885905),(752,6899902032168378056819),(753,981904029939548275),(754,75264635367604908268863694),(755,522480784197009458),(760,4612194984016132833342),(761,96723363809133160428929071),(762,139104932790386),(763,508942496181977135),(764,409863304178384925),(765,508942496182009873),(766,35738289143864),(767,97311141642296),(768,9335174019114646208626),(769,950359589014364275),(772,9150512907648506642489),(773,105557277474864),(774,968374536943911051),(776,986391135013691527),(777,76170407264504506205298844),(778,508942496181977105),(779,37480832969660159670714408),(781,9187446939189165588652),(799,1661884893925785638),(826,1932092074401251350),(829,4612231017210392854588),(832,563009333223759931),(833,4464621029226359275576),(835,11806479219254303776797),(836,213856219643910),(839,213308745809960),(841,222652312666118),(842,224851335921670),(843,224853617901608),(844,12618554848791562485782),(847,106114549948465),(848,3547451),(849,1859759),(850,111829881547431942942285874),(852,3514641),(858,37783101309046415067316241),(862,1139544862318362829),(863,220455571390504),(864,134702188298408),(865,3187043),(867,162181455118376),(870,129205234262155),(874,4612194984015730008106),(876,3547439),(877,118209782169742),(879,17833685210871661313736710),(881,136355885326525),(884,3547447),(885,11806425149669825175577),(890,4612194984014522073136),(891,108202661326189092844003375),(894,79172421165135),(895,563012080190840879),(897,3547457),(899,626470202548869288847622922411),(900,222656742391880),(901,11806479192865622130736),(904,12215238719),(911,3481935),(912,3514703),(915,1139543211641249949),(917,3449175),(919,3514711),(925,3514715),(926,968376735967191175),(933,3023207),(935,3449191),(937,76473561092630749182853276),(943,35738087718941),(944,8634112159971199967296),(946,9335174030110232371416),(952,8486466157489234174016),(955,3481963),(957,109412029908202684592807978),(958,544997681681326127),(959,50179614501320403205255507223513284614),(967,1974350),(970,76473745650166569039659176),(977,4612208498113751007292),(981,4612208498113751253054),(982,963870386017198219),(983,4464621029225822404656),(989,1080969473349263407),(1006,614082942625253195102747631663),(1027,8855473083357954695207),(1031,846779544618819726),(1033,72544183090809514660061227),(1034,8486488680436113793171),(1036,1441220604597854264),(1037,9150639005139001606187),(1056,11142297321521979711530),(1066,7018293144695921571928420030791706),(1070,76473192009125538680750227),(1073,11142342363015744405542),(1075,128658296430691),(1089,120410416005259),(1099,842270998598467723),(1103,136905640812658),(1108,1121514518944039116),(1110,1035946125621125267),(1114,14832836817),(1115,1121524965713928361),(1118,136354877808745),(1119,8855486620552029077654),(1120,103366643605651),(1121,3449209),(1123,66499000721098818089771142),(1124,3481903),(1125,3383599),(1126,69521352181640139468365958),(1128,1695790),(1131,1049465170840576134),(1135,3481959),(1136,129205167079563),(1140,968376736504045703),(1141,116562259992721),(1147,1441214007528063023),(1150,11142315338119512449038),(1152,11437526296992653131814),(1153,842273747377504394),(1154,109962371203209),(1155,118211527385238),(1156,139104596893867),(1157,16711065705),(1158,136904768675993),(1163,93696215596106098189680687),(1164,18777536205649432948052211607441383438),(1165,3449143),(1166,9335174029561348718773),(1168,3416379),(1169,1139540460647653546),(1170,9187577558970112794774),(1175,11745247375),(1178,14698111110),(1182,59822521210098784730594229708680224808),(1183,8154397743114857177230),(1186,139103053766856),(1187,3416445),(1191,136352327213111),(1192,136352328237113),(1193,106115422896301),(1194,1139516821147631770),(1195,120409073827982),(1196,842269349062525062),(1197,842267148361449518),(1198,113809252540550),(1199,12550627462),(1200,96217603424395),(1201,102816082477195),(1202,12214345791),(1203,12886392895),(1204,113811198787734),(1205,132504104698031),(1210,3383631),(1221,1433678),(1222,8486484121853924925523),(1225,8486340029205837258813),(1226,9298212941231439749181),(1227,13208413754460270542886),(1228,103911432658991),(1229,113809789468807),(1230,12550856851),(1231,3481969),(1232,138553096110173),(1233,118211392782471),(1238,3449203),(1240,995415378779332754),(1242,8486484158686758821927),(1243,12765664862997775466522),(1246,968358591810584710),(1247,14429642890),(1248,9335106460720444039306),(1249,139104597278893),(1250,8633918497494601515146),(1253,1918659564040838266886),(1254,32340684347767820887670790),(1257,91277847263391892178780174),(1258,16643465271),(1261,284758551601733291994249576486),(1267,968389380350853254),(1271,120960977617083),(1274,1695856),(1276,13208332681418425950255),(1277,31131758528153741401669642),(1278,8634062630277010899082),(1280,128107534688406),(1282,118209245298823),(1284,139101174358189),(1285,1286160),(1288,950362337122140307),(1290,12885418031),(1292,68312389450507019835555954),(1297,11585073225236054728730),(1299,3416427),(1301,12886327359),(1304,120409074057386),(1305,13892731023),(1306,9799082127),(1308,1187864),(1310,83568722632727),(1312,1080943079768596527),(1313,14020088508102268911676),(1317,13577366650333239574576),(1318,7084252354570109820987),(1319,118211594215559),(1323,120410617782426),(1324,120410952851598),(1328,9335151511563211866284),(1329,196624),(1332,136903694131305),(1334,16711876713),(1337,869297544030929050),(1338,139100771664029),(1341,9039899997201130422428),(1343,1121530463741853863),(1344,139100771729565),(1346,8855283929978474725434),(1347,1139513521673158810),(1352,120409141239986),(1353,13356005721448725102666),(1355,8855274888140710928435),(1361,52176945458194211648724393209652174875),(1362,113809789468811),(1363,13577348635934797389872),(1367,111225787599529898595065903),(1369,118761685926023),(1372,8486475169637500305608),(1375,8080520683831147503784),(1376,1035928531555958952),(1388,136905573965977),(1389,139101174456496),(1392,74962293209714411527602344),(1398,12282159242),(1402,136905372663977),(1403,1053937981860438159),(1404,118209513709706),(1412,1139540462862344379),(1418,842273747646120104),(1422,132505379938449),(1424,120960977551547),(1425,9335151511563212128460),(1427,9335174027361318961352),(1429,68723839295536),(1430,14161469587),(1434,139103053611165),(1435,13429788193594314154028),(1437,9187460452737296728210),(1438,13355929156955920621615),(1442,106115422871725),(1445,1892398),(1449,1139516821147566234),(1450,136349643120727),(1459,1053958323832209555),(1463,1666466566462398514),(1470,16712106073),(1471,1121528814004502732),(1472,136903762043084),(1474,136903761952921),(1475,136905372664009),(1477,1441220604597854256),(1479,1139539913106481325),(1487,136904701575337),(1489,842273747645841542),(1492,8892393620597372199057),(1494,130306826453197),(1496,120409141239978),(1497,986403230916870298),(1500,106115489980585),(1507,139104932790485),(1508,9187564044322335940742),(1513,1842034374364004401),(1521,12282380441),(1523,13355924648406880313355),(1525,968376736503939206),(1526,13872496542763753201720),(1528,12618090910408166268950),(1533,9335174031760506552529),(1540,136904768463029),(1543,116008611299462),(1544,116009685147786),(1549,1747432393037717551),(1550,1819489987075645487),(1551,120410617757883),(1552,102816485294234),(1555,981904030141407378),(1559,136353804386393),(1561,977399328853729337),(1565,1139531116342476954),(1566,8597218685024632193230),(1573,15975159617400802197518),(1580,98967926202513),(1581,6899906535768877908119),(1582,100617260548135),(1583,98416425255046),(1585,124258908258418),(1587,8486470663288824971398),(1589,297140974715081595626671513649),(1590,1017933926738837618),(1594,8486470663288825241750),(1603,6936818041062713122950),(1604,1135022565288525917),(1611,127005875183751),(1612,837770148085809267),(1614,13208386729564038815782),(1615,1974318),(1617,108202698242195238399959087),(1618,842273747176317063),(1619,995413729243398294),(1623,12282093703),(1629,120410617364555),(1633,11437499272096421175318),(1639,1914089222441812010),(1644,13577312602188029632529),(1649,921139219441970303187357696050),(1660,136905574113449),(1662,950361788171845811),(1665,11585037196439035723823),(1669,9335174029561080225960),(1670,9335174029561348661427),(1671,1010270902270517682980094640178),(1674,7261399777570449922909246547361830),(1675,103916131229862),(1678,9150404801458388541468),(1679,11806461178466844139537),(1680,76169411027718040785748122),(1688,1121530462466654360),(1690,9335137985368885264541),(1691,1139514622124327080),(1692,1085495068377850032),(1693,1139543211641364653),(1696,7600923328665922953231),(1697,14429905074),(1698,9298239962829606625341),(1713,13208332681419566997542),(1716,1139540462795194525),(1717,109411734719758510718410799),(1718,195610243976937196917075599370),(1722,98967926169768),(1723,108203104088588605979025455),(1725,9335151511563211907253),(1727,8855491099955487432747),(1733,9335174031759029797016),(1734,9335174015264610492568),(1747,9298212957725321977899),(1751,139104395731117),(1754,9150553451042148909206),(1765,127005875126410)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573325 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbcc1b481bd0911 0x16cc2d6866f1646 0x38c302810681c7 0xddc3c885ad000a) (w 0x38e4d084db0b6e 0x2acc24f80011099 0x26c26d89a101c6 0x259c2dc85b30216)) (q (w 0x1cf4030802b0592 0x654502813101de 0x164c53082228003 0x1f411682470d82) (w 0xae17982f70456 0x91c2c98d370445 0x8ac17d807d045a 0x132c10e8db480c3))) (q (q (w 0x88c0ba8a611382 0x36d40de84ca8137 0x1400189c102ea 0x14001809b01c2) (w 0xcc0e0409b8386 0x8840ec82f50136 0x2fc426802b00c2 0x16b4351814d0592)) (q (w 0x4c42d985b90b6e 0x5940b08195140a 0xae04480ef0002 0x70432283a70931) (w 0x88c070406194c2 0x26e2dc85b30b5a 0x1274019838100c1 0x24448e821d02ea)))) (q (q (q (w 0x76417a809b14c2 0x1a8c00281c30442 0x16e42db85b30b5a 0x22fc60481748067) (w 0x8ac17d807d048e 0x16b450281310066 0x2240b281950b6e 0xce07780010056)) (q (w 0x91c45f86c10c91 0xcc17b822b00fa 0x6542db85ad140a 0xac04480ef0002) (w 0x607781950592 0x2552015c3451099 0x16b45a983290e0e 0x11fc4ac82fe8067))) (q (q (w 0x20944ea835a80c3 0x16c4b180c900ba 0x143c02382610232 0x41d680610b6e) (w 0x16e01985b3004a 0x222403ec48508f5 0x1b204dc3cb0eee 0x9404684630522)) (q (w 0x17404d408d8b66 0x16b42d985b9011a 0x16e2db805b0066 0x222424285b708f5) (w 0x16cc02e83cb0eee 0x2362d68033011a 0x22a204dc03300b9 0xd4c0888af9079a))))) (q (q (q (q (w 0x110c04d8259098e 0x26e046805b0b6e 0x44400483cd0c25 0x1e82071c00106a6) (w 0x181417c810786ee 0x1244ac822b14fe 0xc941ae859f0c36 0x10ec0008061060a)) (q (w 0x26844488081075a 0x110c287805701c6 0x2342db809b02be 0x16cc2d6805b02ca) (w 0xc9a019c5b90066 0xcc024c1290002 0x16e00080088067 0x27f2046c2d30bf9))) (q (q (w 0x28444f3409b8222 0x16c0748159044e 0x9a202dc0010092 0x27bc0a581a10cce) (w 0x21401980010222 0xbfc181860d0522 0x38e024805b03be 0x88c11680c11099)) (q (w 0x1ef42fd882a8233 0x52448d82bf103e 0x16b408c822b02ee 0xcc11181a102ba) (w 0x38c4b180c9010a 0xbfc182830304c2 0x12402d860d03be 0x1c0c0a140018002)))) (q (q (q (w 0x25942fe40e38ef2 0x1a8c2d180bf109a 0xc1414880df0066 0xbfc000860d12c6) (w 0x6024805b03be 0x333a024ca0508a1 0x13da02dc3cb0a0a 0x1fea08cc59b0a1e)) (q (w 0x179a0a1c7fd08d6 0x1a841338d03053e 0x144c150414d8062 0x2f4c6874195851a) (w 0x88e0b88d0a8343 0x20f441d8d771039 0x91e6bb881e844f 0x2142125c78919c5))) (q (q (w 0x1312123c84f048e 0x1cac0a4425984da 0x172a155cbf104d3 0x1d2156c583077a) (w 0x13c4426407584c2 0x1d7c5d8884285e7 0x80c179880110ae 0x5cc11682511aea)) (q (w 0xf2a179c4eb02de 0x10dc2ee42f591be 0x15e403785350f8e 0x18c4438149080a) (w 0xabc426888910be 0x36bc40883278056 0x16ac2d685a9111e 0x167443782f30b4e)))))) (q (q (q (q (q (w 0x2afc25e42f3928a 0x31b405a85dd0dc6 0x329c27183a30916 0x25140d982f30222) (w 0x16740b78173055e 0x15bc26942f389ce 0x8cc6b6432b897a 0x274c1cf81cb04c6)) (q (w 0x18c44384ed028e 0x21344a8888910be 0x1c0c157886f1072 0xac01886e90db2) (w 0x4442d6881103da 0x16ac2d381b30656 0xabc69d8337060a 0x16a42ce82f30ce2))) (q (q (w 0x15445fd85dc84c7 0x12842738203164e 0x1674131815503a2 0x213416985fe84c7) (w 0x22d45c285dd0fc2 0x25142a884e70eca 0x98c2a4802b0b3a 0xcae21b8ba885e7)) (q (w 0x17b4085843f1875 0x2044113826d0a66 0xabc29a85510b5a 0x5244d6874f0c0a) (w 0x16a42d385490056 0x167433883051386 0xd1613182f31a76 0x21341a584ed084d)))) (q (q (q (w 0x8d4060438184da 0x20441c088330f7e 0xd142ee8b1d0b5a 0x18942d380310e06) (w 0x34ec4e183050406 0xac2ce82f30ce2 0x17f2101c2630a92 0xd1641982f38236)) (q (w 0x206c42889171125 0xd1413682e909da 0x204401886e90d42 0xac15785ad0b4e) (w 0x123419883050a92 0xcd2101c2630406 0x16a4101426385aa 0xd1619d848c8407))) (q (q (w 0xe060b983310815 0xdac2d585a9064d 0x169c2ce866d03aa 0x16ac04041d59022) (w 0x13b455143278ce2 0xec62a8832a8747 0xf363938b871669 0x21bc0a4872b079d)) (q (w 0xf3424f8b81170a 0x1284015872709de 0xcec101859d002e 0x21ba1a2c345079b) (w 0xb542ff832703aa 0x19c42778203109a 0xac2ce833b068a 0x328c43741d58b5a))))) (q (q (q (q (w 0xcac43480810a6a 0xff419043278b56 0x146411a823f059a 0x1d3c19385c70fa2) (w 0xc40a487030db2 0x215c45088991a6a 0x194c2d6881103aa 0x4e410181ed055e)) (q (w 0xd1433883d5079a 0x16a4015833b0b3a 0x75617a851e8273 0x4e66d785a70271) (w 0x19c414d818d15c1 0x94400b859d02de 0x5e09c8203066e 0x338a0c6c02b0c15))) (q (q (w 0x1a5c3c48759127a 0x8fe16682d10d7e 0x20441a482110725 0x136c2d585ad106a) (w 0x164c2fe83050ce2 0x16f441e8837047e 0x1d3c2ce81ed0ca6 0xf2c3bb8149135a)) (q (w 0x94610180170056 0x60417ac2331a29 0x16f42c985ad1022 0xac0a4874f03da) (w 0x18142f58265047e 0x16f412883310cda 0x1d3c2ce81ed0ca6 0x5c0158149135a)))) (q (q (q (w 0x19141d38c3c84a3 0xfe421385510643 0xaa419781c310de 0x20440c0878f0802) (w 0x16b426d86050c4a 0x21f419886710cda 0xabc12885050412 0x18c400b802b0b3a)) (q (w 0x14b2128c2030b4e 0x1e3c42883490386 0x20cc42883310a0a 0xabc2d382511096) (w 0xac1e5877702e6 0x20ca128c203002e 0xe0408d83050bfa 0x21ba08dc59d091a))) (q (q (w 0x2c7419785dd0642 0x155c3e485ab0762 0x19c426d887b0bfe 0x167433686250c0a) (w 0x104c43743218662 0x21ec1e9843f131a 0xc8416987e30f1e 0x19c42d684db1022)) (q (w 0x20ec449884f0662 0xabc08d85a704a2 0x80c00b802b0b3a 0x213c18585328237) (w 0x8fa128c52b0ff6 0xb5408a85a7033a 0x16f418585c51446 0x1a8438181ed0ca6))))))) (q (q (q (q (q (q (w 0x5244d6874f0062 0x5c08d82510056 0x5c42682030272 0xc8628287fc833b) (w 0x19b430285a70869 0xc8411f43278b3a 0xc142fe85a705aa 0x9440ce87f1064e)) (q (w 0x9b40a4874f135a 0x7b432985bd0236 0x80c00b802b0272 0x6764a884388237) (w 0x10aa08dc5a90235 0x20420f6c1390406 0x169c2d68889052a 0x8b406041ed83da))) (q (q (w 0xf7c2ae84f31a72 0xbca128c02b0536 0x6cc42682511a76 0x80c0b782af0b52) (w 0x46c00b802b0272 0xcc441c402b83da 0x16740f6802b0942 0x5c4a7402b8236)) (q (w 0x167401583050942 0x2b84116818d0236 0x11f414d84f307ea 0xc14338866d0942) (w 0x4e400b811b0056 0x5e0b7859d0406 0x141429f82051201 0x8cc0a3402b8302)))) (q (q (q (w 0xbec4e6830505a2 0x70c130826504de 0xb4422589cc8237 0x46c15c85ef059a) (w 0x7341ba802b1086 0x14140c083490a46 0x1d3c01886e90e06 0xf2c3bb8149135a)) (q (w 0xaec00982b88057 0x15bc05a84c68027 0x1d205aca1918da 0x11bc24040758c0a) (w 0x174070411b8882 0x4e6096829081c3 0x155a0a3c3090a0d 0x1f8441287c705a6))) (q (q (w 0x155c426418d909a 0x80e170888e83db 0x1eb2102c675075d 0xa564b1825182c6) (w 0xa6e0cc8a4d10b1 0x16a083c1071485 0x3cc20142bb8b06 0x3ce079856285e7)) (q (w 0x96a190c0b71465 0xc9e20080b30ad6 0x1072134c2690281 0x20ca03cc07911d6) (w 0x812195c83f0bee 0x692197c4010426 0x17844e281e902e6 0xa6c0cc8832866f))))) (q (q (q (q (w 0xa6e03182be8333 0xc413086e9104a 0x16c4408850f07c2 0x100410985b90b6a) (w 0x5ac1f9801e8677 0xd160978bb30862 0xda423a8b23003d 0x10541a2845f1362)) (q (w 0x9405b83270b62 0x16e440880f101ba 0xedc18f434595da 0xfe41b6851b083a) (w 0x7342da8887040a 0x222c4448839046e 0x16c40438327109a 0x9405b843f0192))) (q (q (w 0x16e4408823101e2 0x241a284010426 0x8c62d580ed016e 0xc9e21f80c9065d) (w 0x100410985f711a1 0x209442682d313ea 0x117a197c7e10462 0x9a21a2c369078e)) (q (w 0x192c0f34269985e 0x84c2388475075e 0x21bc21f80c90802 0x1004109826883cf) (w 0x9a6437843f0192 0x8e429a84ab0541 0x222c3e385f5076a 0x1cbc3b78141093e)))) (q (q (q (w 0x105440883af06ee 0x16ac1b582690b72 0x16c40b281e70452 0x3d41a280270032) (w 0x324200821310de 0xcbc11880b7087e 0x3bc05b814483cf 0x20e408a81be8453)) (q (w 0x1cec18188790ff2 0x98414d4115875e 0x20940a4891b022a 0x100410985b91022) (w 0x14c02a815f0b6a 0x8c421f80c9137e 0xcbc0f38229076e 0x3ec09d81be80a7))) (q (q (w 0x53c11a873b0182 0x213443c87c70ff2 0x100410985b91022 0x58c0b0815b076e) (w 0x36c0a28053087e 0xff2029c053016e 0x221c41c888b0472 0x1b6441288890f8e)) (q (w 0x107447580fb8062 0x11cc1188c0f004e 0x20442d585b509aa 0x14c2dc84010426) (w 0x191c05741158b62 0x10745d988b50756 0xa2c437802701b6 0xcdc4e281110afa)))))) (q (q (q (q (q (w 0x16c426a80b7022a 0x84c2dc88110b56 0x8c402985b50802 0x1f1c4a881ec804f) (w 0x414145864b015f 0x66c050816302c2 0x20442d880b701ea 0xc11880530b72)) (q (w 0x10c2b640a1804e 0x18c44583e30a46 0x289c4448867110e 0xe240e1874f0f42) (w 0x4442f0814906ee 0x16ac2d880b70142 0x100410985b91022 0x3ea050c2310b6a))) (q (q (w 0x1004109849500f2 0x456118847300a6 0x584200821301f5 0xc050811501ea) (w 0x16d42d58811004e 0x8c405b85b10b72 0x9e190805309aa 0x286013812f181d)) (q (w 0x17d411c8a4b1121 0x30bc44588890f8e 0x1cbc3b78141093e 0x85447583af06ee) (w 0x107c21f84010426 0x3d41aa864a81eb 0x1cbc0a0849f185e 0x3bc06d886f075e)))) (q (q (q (w 0x16ac20e88110142 0x100410985b90b62 0x14c05b843f0192 0x21ba013c02702ae) (w 0x9c1b68495040a 0x10fc06484010426 0x21bc1b68326804f 0x1a7c42640a1892a)) (q (w 0x222c255830f051a 0x84c40883770ede 0x1a7c3d740f58802 0x98412b888f12a2) (w 0x18c44582bd057e 0x246c4088825110e 0x3d420082130292 0x16ac2d8841d083e))) (q (q (w 0x2842dc85b5010e 0x21e064823100a6 0x303c077833b08bd 0x8c405b80c9010e) (w 0x16e407a4087804e 0x8742d585b11646 0x21c0de847306d2 0x107207ac0b7004e)) (q (w 0x28407a841f12ba 0x21c12d80ef00a6 0x2432013c0b7004e 0x3fc62540538aa6) (w 0x18a043c3f90062 0x28640880250b52 0x2844e985ab021d 0xc436c88111112))))) (q (q (q (q (w 0x28641c85ad007a 0x24444883150f45 0x12243028bed111e 0x1a8c01e826104da) (w 0x121207ac5b7110e 0x63c0048c6708ae 0x27c4b080650112 0x54c1ce82ee813f)) (q (w 0x34c437809f0216 0xae41ad81770192 0x16e42db80f510be 0x246c46183af0e42) (w 0x209401886a10292 0x5943fc87e1007a 0x9441c815f02c6 0x27e44480a11116))) (q (q (w 0x3d637a8bb100b9 0x27c01e822d0d69 0x5943e388891072 0x3d207dc5b910be) (w 0x2244116835d0442 0x70207ac5ad1116 0x267c0ba827b0a6a 0x1cb41d6801903b2)) (q (w 0x48c2c680090456 0x56421f80b71822 0xa54444813113fa 0x94019886f06e6) (w 0x174200cc88710be 0x3d400c887900ba 0x3ec019886f01a6 0x16dc445838b110e)))) (q (q (q (w 0x9441288890b5a 0x217c0b187e102ca 0x111205bc8910b72 0xedc24281770b0a) (w 0x13ec0c782bd06da 0x1c8448d8535110e 0xebc0a485f102ce 0x3d642f87c71112)) (q (w 0x16dc44388671231 0x27f403682890386 0x21bc06980f500ba 0xe2c25580fb0066) (w 0x9441288891116 0x5943e381630fc2 0x19444885b910be 0x214044800902a6))) (q (q (w 0x262036c5ad016e 0x5b4280869300d2 0xe0c06585870356 0x3340178cc3051a) (w 0x1aa448d876f0526 0x5241bb80b102ea 0x8b41248245075e 0x27c01e888b0716)) (q (w 0x1b412688390142 0x1f843e385b910be 0x57c0b181650ff2 0xbe01288251112) (w 0x275450482490f29 0x2840178025104a 0x153c3494069849a 0x7242db816d110e)))))))) (q (q (q (q (q (q (q (w 0x14cc1748045021a 0xb3c034835f060a 0x1bf43f087c705ae 0x57c3fc816302ca) (w 0x1a841d78721005e 0x2224050888b0062 0x94412826d007a 0xeca034c24d1072)) (q (w 0x3340ba80c319fa 0x1a44c5406d804a 0x282405089d500da 0xbc0128825049a) (w 0x1e8c48585f080d3 0xf418a888b0716 0xf644488390142 0x12e42438131184d))) (q (q (w 0xc8c1d685bf113e 0xf40198b4502ea 0x1fe40b280691122 0x9441289d502be) (w 0x1b64c58401005e 0x1bd414682b50c7d 0x222c255838b045a 0xc8c1b9896b06be)) (q (w 0x21bc0ba888710ce 0x22440198b450b6e 0x94412816500d2 0x22244c58401005e) (w 0x262c200803d00da 0x1fe44ea80691122 0x94412816502be 0x10fc4fe403d805e)))) (q (q (q (w 0xad409889db0272 0x2094444805d0562 0x4e44fe406d90be 0x10fc22388790262) (w 0x217c1b9806d040a 0x34c25b88870b72 0x2ee419f803310de 0x5bc0af802f13aa)) (q (w 0x209401e817100d2 0xbe0b187e1004a 0x1b62e483ed0be1 0x27f404482890011) (w 0x1b402e81310032 0xa54445838b110e 0x16e442f85ad0b6e 0xcc43780d3005e))) (q (q (w 0x5bc1248bb9067e 0x5943f0803d02e2 0x2094444815f02c6 0x660348891004a) (w 0x17f4060846f18d5 0xe92017c7a3020e 0xf2459d4033994a 0x123c1c7403d87a2)) (q (w 0x206407b8b8a80bb 0x7c40eb4069861a 0x17d435e8b8080db 0x19c426409983a2) (w 0x13e41df409f9122 0xaac3028b7c816f 0x20404c40c38bce 0x1ee03d81588133))))) (q (q (q (q (w 0x22dc1f740cd81de 0x57440140f58a96 0x8dc119861681ef 0x1bec16140fb83ea) (w 0x17da07fca1506ee 0x17da086c8650c12 0x1a2208ac34f12a2 0x2a12038c07300e2)) (q (w 0x1c410d81c305ce 0x98405282971836 0x49415e82b909e2 0x4544158807114e) (w 0x23240a4891b021a 0xd3c07f83050796 0x14741ca81fa814b 0x16cc00c41158a7a))) (q (q (w 0x116409dc0250e22 0x54e09d8a2a828b 0x28aa0abc0011021 0x62e0813b0002) (w 0x17040a989631205 0x225c0b7caed02cf 0x59c16081530b82 0x59c07685c112be)) (q (w 0x59c076895e831f 0x1d2c12f41ab8b82 0x5f43dc87e519b2 0x4ec42682130a6e) (w 0x38c66c417d910e 0x1f7c3e2853705c2 0x321c182817d10e2 0x223c1168c591116)))) (q (q (q (w 0x2142d9822b0b5a 0x9dc0d5816f03be 0x63c1d28497058a 0x5142e0884d0426) (w 0x3b406481530002 0x609d816701ba 0x6000813b12cd 0x162042c1610715)) (q (w 0x4fa02cc2610c0a 0xef40058411012e 0xc438183cb0e3e 0x2b439940978002) (w 0xee42518411037e 0x38e00085fc815b 0xeba09dc00103a9 0x401841458002))) (q (q (w 0x54e00083768063 0xd2c19a81ad04e5 0x59e00087030d42 0x48a0b7c00106b5) (w 0x48e000846b056e 0x2272046c0010119 0x410c417d8a0a 0x6ae0008216831f)) (q (w 0x4fa0d6c0010435 0x41ab413f8002 0x70600082bc837f 0xae20eac0010669) (w 0x415f41d78002 0x79e000837e83bf 0xe220a4c0010291 0x41e541ed8002)))))) (q (q (q (q (q (w 0x84e00083d283f7 0x11aa10bc0010891 0x424042198002 0x87600084ae8437) (w 0x19ea110c0010efd 0x426842298002 0x30600080c08457 0xfe2118c0010a2d)) (q (w 0x434142398002 0x92600087aa848b 0x15ca12bc0010f5d 0x41c6425b8002) (w 0x61e000818684bf 0x10e2134c0010b25 0x42e442738002 0x9ee00087a284ef))) (q (q (w 0x6da146c001063d 0x42f341b78002 0xa0600082808527 0xe7a10fc001043d) (w 0x412742958002 0x71600081c4849f 0x17da0e9c00103a5 0x41be42978002)) (q (w 0xac600084048537 0x2c2016c0010059 0x408140b18002 0xad600083d88207) (w 0x2a021c0010085 0x40a1400b8002 0x21e00080868287 0x98a015c0010055)))) (q (q (q (w 0x415d42638002 0x8160008204856f 0x41a155c0010555 0x402d41078002) (w 0xae600089d280b7 0x4a0a6c0010299 0x408d40138002 0xaee000832a8237)) (q (w 0x30a017c001005d 0x430a40c38002 0x676000819c857b 0x292086c0010219) (w 0x1ba40e040018002 0x1d40b740a58062 0x94231407583ce 0x44e012811282df))) (q (q (w 0xea2028c56900a1 0xf3c43741e78652 0x9c613884c4857f 0x4bc441802709b1) (w 0x5a445042c387a2 0x228c4148851107a 0xb1608884d282d3 0x265a02bc0570169)) (q (w 0x6aa122c2450812 0x3da167c23500de 0x237c0fd40f78bf2 0xf045f342d7993a) (w 0xba402282ea861f 0x237c4d6823e808b 0x52413485050612 0x13c459580c103f6))))) (q (q (q (q (w 0x3240ef42e9913a 0xc56021805a85d7 0x11a18fca971055 0x1ba40ef40478366) (w 0xc9e0c085408643 0xc8603183210061 0x914195c0c90381 0x18c11c42458302)) (q (w 0x20e409e8030865f 0x18c0db413d9112 0x126c2f1849c866b 0xcee0cc8532866f) (w 0x6f2006c00d115d 0x12b42fa40bb8176 0x2a606c80a8837b 0x193a06cc2d30381))) (q (q (w 0x165c1b8433f9866 0x9e613c864e868b 0x3e00780110431 0xb72008c1d91021) (w 0x9840d14135826a 0x68e0c086f703be 0x1fe20c3c309030d 0x3e403a41d989d6)) (q (w 0x1d616c80d3028a 0x135a07cc2ab03e5 0x1bec03441f389b6 0x1a60f6892102a6) (w 0x2224155c30d005d 0x4a16ec88b1122 0x8bc0b340138d8e 0x2cac0e680310693)))) (q (q (q (w 0x1a543a4434b861a 0x204c0c743558a16 0xb842e24357835a 0xc1c120801286b7) (w 0x32009c2630612 0x21e2006c12505aa 0x12144db41d383a6 0xdc6444835d90f2)) (q (w 0xbcc6338b2d0ac9 0xb543be801286eb 0x2254413826d09e2 0x52448d81530df6) (w 0x15b459b828c8027 0x1dac3c68ce305ce 0x26b418383090d2e 0x7d42b643778292))) (q (q (w 0x69c16b41c98392 0x38c1348377035e 0x7dc11e41a78a0a 0xd44553833903eb) (w 0xa5c29b82db05be 0x1e3423641f7851e 0x90409f423d8d2e 0x2e042fa413f85a2)) (q (w 0x124416442d7868a 0x17d408081e50316 0xb7e21085f48317 0xd941b384a90aed) (w 0x113c2528ab88673 0x74421085e4868b 0x10842d243678222 0x8fa1bec11103a2))))))) (q (q (q (q (q (q (w 0x72628281a70392 0x226a034c0691145 0x724174423f8af6 0x2c8c5d6866a8393) (w 0x17ac2f78605087e 0xdfe00c881085d3 0xa4a189c31315b1 0x1b5441843818c0a)) (q (w 0xcf4414882b06f2 0x99c18884ec8713 0x10e02189f88623 0x99c0a684bb05dd) (w 0x9c20a6c0310d42 0x5340b689fb022e 0x16c2b885870786 0x5ec0f68a27067a))) (q (q (w 0x2cf20bdc8270306 0x68c10240438086 0x72c14a835501ae 0x15840c083730dee) (w 0x5243a780310dd2 0x1f1c037813c8307 0x68e42f88110852 0x204442f86d90669)) (q (w 0x16bc2d985b10062 0x99e0b2888b004a 0x9c60488cfd03c9 0x73419785b50345) (w 0x59421488391112 0x9413380191022 0x10fc65d828c8033 0x68e0a489ad0bde)))) (q (q (q (w 0x6600c85a70141 0x524374874f0489 0x14dc10e40a18062 0x7ae0f589f8843b) (w 0x2042174c26d05d1 0x22440841e183c2 0x23e106808e8113 0x20420f4c20d03d1)) (q (w 0x8342dd4197832e 0x67e106819e85df 0x2d9a19ac6a31021 0x83422a4355841a) (w 0xa461488810871b 0x119a1c7c20d0abd 0x12244084393841a 0xe764978810872b))) (q (q (w 0x20421cfc9691021 0x8345e443438686 0xea64928810874f 0x13321d5c20d1581) (w 0x83429c43ad841a 0xec61068af6875f 0x15f21d9c20d1389 0x83409b43b5841a)) (q (w 0xe461068390826f 0x15121dcc20d10b9 0x83409943bd841a 0x976106825c8267) (w 0x6da1dfc6111021 0x133c40841b7841a 0x87e106821e8783 0x82a14dc20d0535))))) (q (q (q (q (w 0x8340ff420b841a 0x79e10681e683ff 0x6d215ac20d0569 0x83410341b5841a) (w 0x1260248810840f 0x2042030c0611021 0x93440841398272 0x8361068428849b)) (q (w 0x20420c5c18b1021 0xbcc408437586ea 0x30e22380c285e7 0x21321e1c42507b5) (w 0x406743c78032 0x169c2d883c7055e 0x8ec183823c8793 0x13c407187910482))) (q (q (w 0x30f211ec2d502a6 0x906327864b16de 0xb5e16b837d0101 0x77c14a80d70441) (w 0xdf617382218302 0xdec5c08bc706d5 0x2104020806c86f7 0x141a020c83b0a4e)) (q (w 0x10413683090442 0xa3c09f82970532 0x1b640a986fb046e 0x5244d680310dd2) (w 0xc14286842c8083 0x13f2036c1d1051e 0x88614783050c02 0x14d405881f50541)))) (q (q (q (w 0x1dbc32982af067e 0x2c614c823702a6 0xa5c058804110dd 0x194c318828f027e) (w 0x2c61e381530df6 0x1a220fac4ad0481 0x7d4437829501ae 0x7140e582d30fce)) (q (w 0x219418f838303be 0x2c444a883f100e 0x1ba436c82af078e 0x2c60a489ad0062) (w 0x20cc4278183108d 0x165c25041838032 0x7d61478221060a 0x60c0fa81eb1129))) (q (q (w 0xfa428182d710de 0x158415785b10162 0xf2406781490e9e 0x4ee0c0813a8163) (w 0x10fc2908a690525 0x32424d849906da 0x1d3c01886e903be 0x21bc0c1c4ad0292)) (q (w 0x1043f581eb8302 0x18c437f86eb1136 0x7d613681530df6 0x2c400c801f019d) (w 0xb441be40b18b4e 0x30413488410532 0x88601886e90db2 0x2e141898b7f0c9d)))))) (q (q (q (q (q (w 0x2e1c1a2836a8483 0x282c3fc42939702 0x2c62d780b0863f 0x1ba4350820f0e15) (w 0xe7a107c30d0e06 0xb340a3412b8256 0x51e14b828f027e 0xba60a489ad05d1)) (q (w 0x67219fc0131131 0xcfc28282e909d6 0x54c37d82af1112 0x640588839109a) (w 0x1d7c16681a0833b 0xba427581d904e6 0x674318888b10ce 0x54c37d8019109a))) (q (q (w 0x2c40a489ad04da 0x272a0cec8390ca6 0x614053823b060e 0xe0c661826901c6) (w 0x1bec09f80310dd2 0x217c18780a782a6 0x14142f789511116 0x26b41578889067e)) (q (w 0x9b40f68a270292 0x1d3c0e48894830b 0x5244d681ed144e 0x29c61985a48343) (w 0xc3c437843f0c0a 0x219c35285ef0bd6 0x684443885f10f2 0x21340c286311112)))) (q (q (q (w 0x6432988d1033a 0x289c0a489ad055e 0x20e413680b103da 0x42c090833a814f) (w 0xedc0f941858032 0x219c23d86810bde 0x61442684ab1122 0x289c0a489ad0032)) (q (w 0x20e413680b103da 0x1f40344185814e 0x29c0c288d1109a 0x7b451380191072) (w 0x5f444a40698162 0x29e16987e280fb 0x273435f826f0495 0x218c0f8800f02fb))) (q (q (w 0x14ec0c482cd06ae 0x20fc15d81810a6e 0x824113883d1066 0x1bec15780191076) (w 0x1d3c01886d902a6 0x1a40588149135a 0xff42e18b3c830b 0x214c4288761048e)) (q (w 0x7aa0cec2af109e 0x227444987e50082 0x1a40c2819d04da 0x5243a781ed144e) (w 0x6405880310db2 0x1df437588a10c62 0x6740a986fb113a 0x7b45138069030a))))) (q (q (q (q (w 0xc436c81490e9e 0xe0a020c0190162 0x13b40c083fd06a2 0x35a44da41a184da) (w 0x5b40bf8581022e 0xa5c09f8863032a 0x22540098993046e 0xc1418383090342)) (q (w 0x1040e6825909da 0x640c2826d033a 0x54c3b786fb055e 0x1d3c01886e90db2) (w 0x2c40f68a270292 0x20ca009c65300d2 0xc436c8019033a 0x7b451381490e9e))) (q (q (w 0x20d2020c0690162 0x101c20f8065083a 0x2abc1ab836d076e 0x21140c089f91526) (w 0x20ec104883d107e 0xc436c81530ede 0x7b451381490e9e 0x4c02080690162)) (q (w 0x22740fa8168822f 0x54c37d82af0032 0x4c02080690162 0x68411f4169822e) (w 0x5a40b6c26d039a 0x1a40208013022e 0x4e01886d90dd2 0xc640ca40419696)))) (q (q (q (w 0x8dc12740698b06 0x56c68e4117913a 0x1bec11b88f704b6 0xabc07f830b02a6) (w 0x13c40ae8a4082d3 0xc2c0b487ff114e 0x227207fc2af01fe 0x9b40a986fb028e)) (q (w 0x19b20a3c149135a 0x160434480ab0702 0x1a3c0ca817f007e 0x4fc47b886311fa) (w 0x54c3b786fb046e 0x9640e680310db2 0x13b41848307060a 0x18c40a3888b04da))) (q (q (w 0xf1c329851501fe 0x2c402080130032 0x6400f40139072 0x4e0208013007f) (w 0x1060488d0d04e1 0xcd400980b1055e 0x10942b382e28157 0x3fe16782cb00de)) (q (w 0x90c3e485370479 0x5743fc413f89e2 0x1bec16a85c5027e 0x194c1e3888f02a6) (w 0x2d2c44580131072 0xf1c3be888e827f 0x2ac09fc88b027e 0xc2c28687f88157))))))))) (q (q (q (q (q (q (q (q (w 0x222c0a3c28f060a 0x4fc0098839078e 0x282c0cc40ab8156 0x3413480e30486) (w 0x2ac157888b109a 0xb72006c0190162 0x2c405588390026 0x361e3800d0c62)) (q (w 0x32009c05904f5 0x155c5054059993e 0x2ae1e3805905aa 0x9ca09fc0710571) (w 0x640a986fb0156 0x2ae44783c705aa 0x306c13582b3027d 0xc436c80c109da))) (q (q (w 0xfac2a3413f859a 0x71c117884082d3 0x2661b3809882ff 0x1d840e681810085) (w 0x289c3a78851109e 0x1fea021c14903da 0x17140c087c902ba 0x54c37d83830aae)) (q (w 0x16402180310dd2 0x6405886531072 0x1a241a88044830b 0x21bc06b82950442) (w 0x77c3f281c50306 0x1ba436c81810342 0xb4c13680310d42 0x13b40ad8992808b)))) (q (q (q (w 0xb4c02288930fc6 0x641368043030a 0x2ac41c86530162 0x173c1f7404380b2) (w 0x24413882a30942 0x2c4157850f0086 0x342d480ab001a 0x9a418b82f48087)) (q (w 0x1d3c0a986fb03aa 0xb4468a41838292 0x6040bf8183059a 0x20cc104883b108a) (w 0x342de8019107a 0x5243a780310db2 0x83a0c1c0b10086 0x5b44518893008a))) (q (q (w 0x18c402c8183109a 0xc436c86e90156 0x11605880430032 0x70418b823304e9) (w 0x1bec0ea826903ae 0x2ae01886e902a6 0x1c436f81c503ad 0xa5443581cb00e6)) (q (w 0xabc05a886f0b56 0x3437480450a1e 0xff4119817f0302 0xc436c88391146) (w 0x369c44d834d078e 0x11602c80b10086 0x1f4c02280f71109 0x369c44d83fd046a))))) (q (q (q (q (w 0x10c01886d91146 0xf1c02c88390162 0x222409f885e8087 0x10c18688190b56) (w 0x2c40a986fb001a 0x10e1e380591072 0x3602185a90019 0xb0c576812b0011)) (q (w 0x1efc01b82bc8087 0xde00c8833107e 0xe32022c6ff03ed 0x3c436d82c70172) (w 0x1c6006882480b3 0x20f444e80451125 0x218a022c1530ede 0x984262407398ba))) (q (q (w 0x1b6c058c2c70216 0x2c40ac40b581e2 0x19404183c48163 0x11602288a081ef) (w 0x4ae44587dd110d 0x20e405880dd016a 0x23442d883c7008a 0xd1a058c88f00e2)) (q (w 0x3dc3dd803701ba 0x1b6405880650106 0xf1c02280190062 0x16ac46885b100e2) (w 0x116272813c806f 0xa5c36c8307030d 0x20e11b8031051e 0x20a01bc5b5006d)))) (q (q (q (w 0x2224426888b039a 0x2f1a041c00d0032 0xf403c40b1889a 0x79405885f500ba) (w 0xa64034403d80fe 0x1a661385f480bb 0x2414282890325 0x114a05ac07f0586)) (q (w 0x2c42ca40f7860a 0xfcc41140b1816a 0xa343f6817b076e 0x20a411b875f0472) (w 0x20ac19e838906f2 0x23440068019103e 0x2407384a6816b 0x5dc53f835700ca))) (q (q (w 0x88c03f82c31932 0x234401886d9016a 0x164437413d806e 0x18141738065005a) (w 0x5dc53f886306ae 0x88c03f828f1932 0x234401886d9016a 0x25202cc13d006e)) (q (w 0xf940a6837701f6 0x16c14681a70352 0x21fc6bf889d00fa 0xf1c09e8059112a) (w 0x5240f6874f144e 0x2d446886310062 0x194c01b88390b62 0xfe01f88d080b3)))))) (q (q (q (q (q (w 0x104418405980b2 0x207c40e882b0dfe 0xdc468800d0032 0x1062d8850f00b2) (w 0xf4256811d02d5 0x3c400485f5154a 0x1fc00c80b10ab2 0x143c020803f006e)) (q (w 0xd8a01bc0590b62 0xda01ec34700ca 0xf401840378b6a 0xda01ec23701ce) (w 0x24d402440378b56 0x65c2b280f1102a 0xdc17980f10592 0xdc40a8374807f))) (q (q (w 0xfc5a5800d104a 0xfe006882501e2 0x2d543f082e103dd 0x177c45e87c702c2) (w 0x21345a58041911e 0x1e443b7885f0032 0x222c01f886f02a6 0x127c3274049806e)) (q (w 0x14d416480c904ee 0x219c10c851d02ee 0xdc42f888706e6 0x3441281490e9e) (w 0x1240678b4b1112 0x30ea01fc03f10de 0xc7a024c945118e 0xa3c1a3830b00de)))) (q (q (q (w 0x16607882370062 0xc2c3fc8589052d 0x5740db407d851e 0x222c1118c9902ee) (w 0x34412803710be 0x14542d78082812b 0x1fe403e888f012a 0xc414786d90616)) (q (w 0x20e4426888b003e 0x62a01fc019007e 0x1f606782230a1e 0xea204ac11118e9) (w 0x34c408040b183a2 0x2c406e80b581ea 0x2c606781d10446 0x39e097807702b1))) (q (q (w 0x5843fc835b0fc1 0x1c0c2ef87c702ba 0x223c0fd8031133e 0x217c00c884d1072) (w 0x33c44440f5806e 0x20e405888910556 0x3d43188019109a 0x222c0068825007e)) (q (w 0xfc406887f88163 0x33c44484ab090a 0x20443c807d1122 0x3c404a407d9116) (w 0x3d4058807d012b 0x222c00c884d1072 0xfc0068825006e 0x95c042812a80fb))))) (q (q (q (q (w 0x20e4006882500b2 0x1f411b803710be 0x223c00c884d1116 0x51c00f4059910e) (w 0x644268839007e 0x7e02c807d1116 0x20c41c403f9696 0x16bc01f801f0a2a)) (q (w 0x324102401f803e 0x159401482c8807f 0xdc07888ad066e 0x1f664f801e80b3) (w 0x12b4029820b0591 0x20e303810280a7 0x21644883610fc1 0x7a058c2db01f5))) (q (q (w 0x2c43af40d18b4e 0x194c1f987f904e6 0x2c600c884d1072 0x45460e84690e11) (w 0x2cac18682f90bd2 0x2c444883110c0e 0x7342b883b70776 0x221c4338889167a)) (q (w 0x20e4426885f111e 0x1e843c886fb0032 0x7ec3bb88df02a6 0x34401b8149135a) (w 0x35ac44440b180fa 0x217c43c85a710ce 0x7ec3bb801f1072 0x16a403e80b1006e)))) (q (q (q (w 0x169c02240b1803e 0x1cbc07c40f580de 0x3d43e340f9828a 0x64426885f02ba) (w 0x3d603e8037003e 0xeba07dc03710bd 0x2bd432583ab054a 0x8242f74103803e)) (q (w 0x66416382610982 0x13245c084a70d7a 0x293c085849b087e 0xe3416486db0052) (w 0x6407888ad0726 0x26b403880f5003e 0xdc03e80b10292 0x221c4338d628053))) (q (q (w 0x9dc443411582ee 0x50a08ec2c90192 0x472095c7fb06e6 0x40c24f885f022a) (w 0x7ec46f802910de 0x1f403880d1006e 0x32407c40298162 0xdc08182c9093e)) (q (w 0x9841d184c0822b 0x4ac064830b058e 0x127c0bb883901f2 0xc43508103022a) (w 0x16443780fb006e 0x3d406883c70052 0x16a403880b100fa 0x1940224029803e))))))) (q (q (q (q (q (q (w 0x3243b8815902ba 0x51439781410146 0x30bc43780370032 0x13ac2c782c5087e) (w 0xa400f8c9f0b4e 0x20e2022c12102b6 0x56c1e3888f010a 0x11602281530df6)) (q (w 0xc2c0e683490ebd 0xf1c41c87f91112 0x7c0068c9f0b4e 0x1160148031008a) (w 0x13043f0826117c5 0x1fe4215830b06b6 0xf1c447883901ea 0x11403881530df6))) (q (q (w 0xbb2022c01f0b52 0x640cc81f91b4e 0x13ac2a5810080b3 0xd2c444408589ee) (w 0x20e404288910147 0xf1c2d3800d02b6 0x16a40d98095193e 0xa40228071003e)) (q (w 0x139c3004085806e 0x16a40d980950226 0x7c0148071006e 0x59a04ac085008a) (w 0xa42d3800d1b4e 0x8bc05183c7003e 0x20e404a81990182 0x3400c8031010a)))) (q (q (q (w 0xa464f83c70b4e 0x1a40f24085803e 0x6cc1ef859480d3 0x6404c81d10ea6) (w 0xa42d38119006e 0x66038801f008a 0x20e400c80a300b1 0x3d403e80310d42)) (q (w 0x7c01485a7001a 0xb94006c085078e 0x221c255805a8033 0xa4430189fc803f) (w 0xa60068c210606 0x3201bc27d0019 0xcb400640458646 0x16e0ee800c80b3))) (q (q (w 0x32038c1e30019 0x4c4006407d83c2 0x256096800c810b 0x32051c2f70019) (w 0x4a400640b1823e 0x34617d800c8183 0x3207ac2ff0019 0xbf400640fb8602)) (q (w 0x44e199800c8207 0x3208ac3030019 0x4400641198506 0x476194800c8023) (w 0x3208fc3250019 0x76c0064121850e 0x4ae198800c8253 0x32096c95f0019))))) (q (q (q (q (w 0xd64006412f92a6 0x4f61aa800c8263 0x3209fcb8f0019 0x2c24006414188ba) (w 0x51e230800c8287 0x320a6c16f0019 0xe3c006416796a6 0x5be5d8800c82db)) (q (w 0x320bdcadb0019 0x49c006417f94e6 0x60e58a800c824f 0x320c2cbeb0019) (w 0x124c00641879182 0x64e24b800c8317 0x320cac3ad0019 0x89400641978aaa))) (q (q (w 0x676294800c8333 0x320d0c99d0019 0xecc00641a79a42 0x7161da800c8353) (w 0x320e4c58b0019 0x238400641cb8a5a 0x756590800c839b 0x320ecc8e90019)) (q (w 0xfdc00641db8772 0x786491800c83bb 0x320f1ca750019 0x4cc00641eb877a) (w 0x7be13f800c8267 0x320f8c5cd0019 0x307c00641f38d9a 0x2ce059800c83eb)))) (q (q (q (w 0x320fcc3bf0019 0x17c0064209874a 0x82e407800c80bf 0x32107c5db0019) (w 0x2a0400642218bc2 0x896548800c8447 0x32113c2a90019 0x1644006422f92aa)) (q (w 0x6e00d800c8467 0x32033c0670019 0xf8c00641e783ce 0x8f6610800c8477) (w 0x3207ec0fd0019 0x144006423f9462 0x81e103800c80a3 0x32121c95b0019))) (q (q (w 0x55c006406180c2 0x4e609c800c82af 0x32123c24d0019 0x27c006424b9746) (w 0xce019800c813f 0x32126cc5b0019 0x2a1c006424f92ae 0x3609a800c84af)) (q (w 0x95200cc0190155 0x2ae08983f309d6 0x44402b83850011 0x18bc1ef82a680af) (w 0x116c245811100ae 0x2544071884c80af 0x94c448411386fe 0x209c15b8830826b)))))) (q (q (q (q (q (w 0x96618280f484ab 0x1f60e1807d01c1 0x209c411877b1041 0x12645e380ba84b7) (w 0x4401982428177 0xedc0e182308023 0x44c18280fd02de 0x55c06788871112)) (q (w 0x1a94223812281fb 0x21e4444885f06e6 0x1cac4d68825110e 0x33c43788d10292) (w 0x1f8207ec15701fa 0xc141cd80610782 0x21bc0a481130e56 0x209407e80cf02ae))) (q (q (w 0x217c1b980fd911e 0x55c43788d1110e 0xe6c51c4231810a 0x51404b872f0f8e) (w 0x217c426895106e6 0x221c43c888f1112 0x55c4378247104a 0x25e06788d10462)) (q (w 0xdcc12980b101f9 0xdfc42f81131122 0x33c4688097110e 0x10204bc15710de) (w 0x55c437876f0f22 0x217c0a98025109a 0x7e40218c9f1116 0x18dc10d4041812e)))) (q (q (q (w 0x237c22382170a3a 0x22240fd82330a0a 0x221c1b988790a1e 0x217c067804390de) (w 0x55c02088d1111e 0x2ac0934041812e 0x27f421f8122812f 0x219c09c81c30346)) (q (w 0x222441280850052 0x221c437885f06e6 0xa60ab81450e5e 0x10fc2fa849f0371) (w 0xbc44840ab83ca 0x18444583050156 0x5143978029193e 0x21443780410c62))) (q (q (w 0x2224287885f110e 0x2344067837f109a 0x10fc01f402982ae 0xc04489fd049e) (w 0x33c42f83730052 0x21bc042888711a2 0x143c034402982ae 0x46c056403f819e)) (q (w 0x35c06980d50732 0x2c10987210e76 0x22240a28867040a 0x20940678447042e) (w 0x221c42f837310f2 0xfc09083948017 0xa4468800b03a2 0x104318815710de))))) (q (q (q (q (w 0xc14017884c807f 0x33c07a837f1112 0x2c64f807d1116 0x104318815710de) (w 0xa401f889111a2 0x268406781d28017 0xfc005810b0162 0x562005c02911a2)) (q (w 0x8241ce8011049a 0x4600580410342 0x4404a81a10685 0x15d41af400b8016) (w 0x20a412a882a8023 0xbe12d88288053 0xfe18281c301e9 0x213c42384df0f81))) (q (q (w 0x2e5a5800a8083 0x186113823d02e9 0x1f613282cd03ad 0x6942d3800703d1) (w 0x2260b3822f0a92 0xd340d781c702d1 0x47c08140ab8a4e 0x81c1528d7a815b)) (q (w 0x60411c40cf82e6 0x7ec46481aa81ab 0x3f6022835e81af 0x782089c06501ad) (w 0x28c0d280110ba6 0x862051c1e70172 0x6c40be40b9862a 0x3c10884f104d2)))) (q (q (q (w 0x5243a78d77135a 0x60403e80b9038e 0x1a4a007c0310dd2 0x24040e0826f002a) (w 0x8dc60e80ab05aa 0x1b6403e800f031e 0x2e40e780310dd2 0x5243a78d77072e)) (q (w 0x5d2007c1810432 0x8b407e8011015a 0x4cc0a681c301ae 0x560c882088023) (w 0x4fc2cc83d709b9 0x95a03ec03300b6 0x14c40e4405b80b6 0x172055c0eb027a))) (q (q (w 0x54c14b828f0ede 0x16602c891c815b 0x27f426c80550229 0x67c0b8847681d7) (w 0x175208dc00b0412 0x8241d3819f02e2 0xb0c12581a8823f 0x7dc44741238016)) (q (w 0x54c3b788871116 0x240c38072824f 0xa3c18280d10386 0x1f82039c24b0016) (w 0x2094068c84d0dd6 0x4e601887030016 0x222a09fc28f1099 0xe1c09641398272)))))))) (q (q (q (q (q (q (w 0x5460a880c1066e 0x4e20abc387066d 0x4fc445416982c2 0x103405e8103060a) (w 0x1c0c06840bd81d2 0x2094068c88b0062 0x1b6c0ec8184827f 0x5a44378199146a)) (q (w 0x23c026806082d3 0x37c2568159173e 0x21bc0b4800b0272 0x140d2816c80c3) (w 0x2c03081398006 0x542030c5af00b2 0x1864378061010a 0x76c0048c9702d5))) (q (q (w 0x540ee85af0016 0x21bc0558dca82a3 0x16bc030801503ba 0x2f411040618016) (w 0x3bc25680ba8157 0x2ac042812d027e 0x1eec43780870386 0x1c42ad80088157)) (q (w 0x1b6c0b581e3012e 0x2c177839101ca 0x1c4058816a80e3 0x184055886f01ca) (w 0x562030c00b02d2 0x1c60b080770f5a 0x70c0e540978012 0x8dc14780d7060a)))) (q (q (q (w 0x317c0ac8065109a 0x25c003888b02da 0x2ae00581390016 0x21442a816101a1) (w 0x120c00580ab0216 0x3502055c1450e76 0x70c18280d7043e 0x1eec0d282210206)) (q (w 0x23c62f81588177 0x5b400280bd8016 0x34600580bb000e 0xc140e581c30569) (w 0x42c0428281043e 0x2ae00580ab01a2 0x5b4004805f00f5 0x372a068c00b03b6))) (q (q (w 0x16bc06880e58182 0x562068c01503ba 0x78c02f81c30226 0x16bc005815102da) (w 0x1eec072801503ba 0x2ac00a81dd01a2 0x18400585af00b2 0x3460e180f68157)) (q (w 0x2134072c06310c5 0x2c11081c31116 0x44a07bc0310db2 0x3d410581138386) (w 0x62409fc3050273 0x3dc445884d046e 0x3de00580310e06 0x39601886d901c9))))) (q (q (q (q (w 0x3940e18d8d0395 0x222c4268189060a 0x2c018870302c2 0x6d405580610906) (w 0x18605580610016 0x73403b805f02b1 0x2134039888a81cb 0x1ea039c0310db2)) (q (w 0xbbc072807301da 0x39600580ab00c2 0x254042807d0259 0x54610f884c80fb) (w 0xbbc03981f3060a 0x16c01940738016 0xbbc03e80e500e6 0xce00580ab00c2))) (q (q (w 0xa5c448805d1329 0x57442682370312 0x54c3b787031116 0xcc318800b0062) (w 0x7a202dc5af0a2a 0x8840d2805d82e6 0x1ce00280618352 0x7c4005808f1379)) (q (w 0x2c05e81a880fb 0x56406f818c8157 0x2ac0038221009a 0x2f62d7805b0016) (w 0x3bc0ac81130441 0x16c3dd80bd000a 0x66c07040bd8016 0x1c11081c300aa)))) (q (q (q (w 0x2f402d80330156 0x17405d40ab8b5e 0x2ac00180050442 0x16e005805b0b5e) (w 0x213411b813f051d 0x16e02d80f680bb 0xa3a055c4ff1111 0x2ee426888b026a)) (q (w 0x2c02d80bd8162 0x8dc445405b8066 0x39603280f1068e 0x3de01886db109a) (w 0x5dc42688631115 0x40c0d381c31a2e 0x1dc0ac805f022a 0x4a40c1407782ba))) (q (q (w 0x6fc18280f50206 0x1c0c03b87bb109a 0x5400480310db2 0x56005805b0066) (w 0x1eec03283471099 0x54076807b02b2 0x16c00580310342 0xcc02d811b002b)) (q (w 0x2124020885280ef 0x1ec03287bb068e 0x1c8403b80ed02b2 0x540a2803101ee) (w 0xcc05e805b0016 0xce2da80158016 0x213c40f876113f1 0x222c03c828f06da)))))) (q (q (q (q (q (w 0xdec06f836902d6 0x541618aa50016 0x10601981490e9e 0xc14020809702a1) (w 0x1540d282230206 0x16c4004822100b2 0x1f52020c0150016 0xb4c3f587e70d0e)) (q (w 0x1eec197405b8be6 0x37c014805b02ba 0x88455281f10386 0xc4381800b0012) (w 0x1040198015109a 0x2094536813a80ef 0x56c26189950a0a 0x2a940f887ad020a))) (q (q (w 0x213404b821f0012 0x54005804100ee 0x17400540418066 0x692020c0411116) (w 0x1762d881a900b2 0x29a014c5b10051 0x5743dd829b01aa 0x70c426802900b6)) (q (w 0x17401887030442 0xc002899b01b6 0x5400580330082 0xce07785628053) (w 0x19c40ff801d127d 0x72c312820111d6 0xa3c1828d8b03d6 0x25400581611116)))) (q (q (q (w 0x69404280330116 0x10606085b100b2 0x8e401682b31049 0x72c48481c30c0a) (w 0x87c14d830503d6 0x69442680410f76 0x3042d880590b6a 0x2c096803310de)) (q (w 0x10600a8029010a 0xa3c442831b0fed 0x2684445884d04be 0x54019886f0082) (w 0x4b404280b10216 0x3ea014c00b0052 0x5dc16088630386 0xc140048209154a))) (q (q (w 0x1fc005828f007a 0x213444580310db2 0x1fc0968029002a 0x209200ac0150052) (w 0x222c447884d0efa 0xf600a800b0053 0xf2020c41714b1 0x3fc531405b8866)) (q (w 0x217c447888905c2 0x1dbc182819d03e6 0xa5c14787210db2 0x2c0a2803102a6) (w 0x222c02d803d002a 0x1de2d8812280bb 0x67203cc0e50db5 0x1fe005828f060a))))) (q (w 0x32406e8c2f0d31 0x1cbc03c807f154a 0x5400581450062 0xf402d805d00ee) (w 0x5b9116 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,74962256289203565623779375),(5,46),(6,1139531114530275467),(7,307043890308155385179651104815),(8,38884361234501622570003812315138744334),(9,68308921007717462867148851),(10,136905305358451),(11,139104395567159),(12,309519466605533047057358880806),(13,117661637206151),(15,76171182126845782951551018),(18,1581239),(19,14161666199),(20,1117024661869609007),(21,5030322340257216016443660871065647),(22,70730646931578211273465906),(23,7342811701981568587536459180195882),(24,432),(25,981902930159394931),(26,75264155635162102235725938),(27,12148170899),(29,9187537010630480781426),(30,131954281726067),(31,10335264811),(32,8080642292014457733267),(33,70730646931632091906908239),(34,12953559221),(35,9298276038360434098290),(36,76472638732913461467144326),(40,986391684769210502),(41,616566985831221806749401137199),(43,623996741834741925980799418482),(44,1139547611030438069),(45,1080969474021048435),(47,136901480046743),(48,70728875755933253222948911),(49,126456051392551),(51,16980295873),(52,76473745587107379572523122),(54,626472923554408671703195983919),(56,963870386151366795),(57,70728875755928854975111215),(58,4464625524579582271513),(61,84672462856327),(62,581896805827811313693305651315),(64,995415378846400626),(65,529884280607519130774044901401),(66,1794203),(67,69520835506133846121111594),(68,626470504780297167057183465519),(70,35738154885145),(71,7600707155339020124207),(72,1139547610090455154),(73,100617193595030),(74,1269899),(76,9335174030109829611634),(77,70730241089747271422132338),(79,14362312768),(80,64984227425315542352191535),(81,626470506292979721796846510127),(82,30790016876566),(84,8486470661086244921458),(85,70726403662511355594203183),(86,309521281765379609497965035567),(87,1116998272919142447),(88,1286299),(89,12281856078),(90,626472924513738497707973214322),(91,623992510040907897224212086940),(92,37480943641132245744697382),(93,1135039060378877999),(94,1135039060378869807),(95,1116998272919207993),(96,1269907),(97,9186996512698122256406),(98,9298212975323011842074),(102,118207835938951),(103,9335133493863415980079),(104,6973639411135840378894),(106,463901001410535466),(107,26391433527310),(108,11437274089914821189654),(112,9298240005717674803242),(113,4362567736),(115,120406590759051),(117,8634062630277011095706),(121,8043748803868984664179),(124,69521278336062065973321750),(125,103366039781530),(126,12953493680),(127,7464753769368126177029977337618449),(128,9335174018562608398450),(129,12617924762),(131,563012083009683516),(134,614090802635648843658031538223),(135,113262650056719),(136,120410953375858),(138,11946770586),(139,6490985163972203202174908057002031),(140,12282388594),(142,16980123837),(143,623997044324469241271890632751),(144,12013690994),(146,9150666030035837517881),(147,74962256289158480546766895),(148,11611234443),(149,16980091053),(150,1269894),(151,12953469101),(152,1058446528081911922),(153,1053962723153567791),(155,70730241085224981237751855),(156,846761402206388271),(158,128657021624367),(160,1139547610090496114),(161,139104060408001),(162,428),(163,136904365744242),(164,420),(166,869288196906827891),(167,28724166703),(169,413),(170,1139547609687761010),(171,69823509831517365259526259),(179,139101174317210),(183,14698381482),(189,16980123824),(191,106114483306650),(197,134155586691186),(199,1360113478899384334),(201,12282282098),(202,1099006961804787759),(203,986405975736017011),(204,14429905043),(205,8080637785666051260531),(210,819754100241612915),(211,9298023803246062305434),(212,1053940179675463727),(214,1360112928808026126),(217,1974499),(218,72544035606993245336952879),(219,11142482000994619482150),(220,12618036865563303231567),(221,100065759387671),(222,1139547609352052850),(226,8633769856713981050927),(230,15772041355),(232,139104933027954),(233,1053962173397303322),(234,14765744330),(235,1396146674501828646),(236,118209782177927),(237,9335106444225487724591),(238,139100503212171),(239,1396146124410372118),(242,1139547610090717298),(245,1053945678844493871),(246,416),(247,16174719090),(248,1058445978326098035),(249,15772123275),(250,14698561738),(253,424),(257,136343804387353),(258,47834259308566),(260,16711606438),(261,103364428980366),(262,131951059410991),(263,12282151026),(265,481935743771099215),(266,120410819158130),(270,36574175471421784959795225),(271,1080943079768686639),(272,819748601005752435),(274,14698381490),(276,563016481593065532),(277,409871001766641678),(279,139101174382746),(281,1017933376915955826),(285,940943845723931660218104897634),(287,14698299562),(288,1121528812057862258),(290,7261870225915882372859095769604143),(292,563013732679901276),(294,824252201505603735),(296,963876435344416907),(297,105563586273341),(300,11409768509),(302,1080969475833339951),(303,517964540790104090),(305,1441218405574606903),(307,16108052673),(308,4362534960),(316,1121515064672723078),(325,134704335839346),(329,75264524637602519377887436),(331,62126769504303),(334,1711436585126035516),(336,1657386792527921200),(342,309519165923762285324668370958),(344,32342566095827116572925966),(351,103371201321320822661120055),(353,14698537099),(354,990912328974418034),(363,76473745627646373356224626),(367,1139547609620996210),(373,1396198901304148006),(375,1080992568866095151),(376,1711436585663037500),(380,1711436585662906428),(393,136903493099634),(398,1747465378990456861),(400,8486321959278500765718),(403,72544035327700243075948583),(405,1396198901371297830),(411,8043748798918967836787),(412,9187519000632232583282),(425,986406529451376754),(430,104580127104886313314869274),(440,104580717454789895864901658),(453,131955220938833),(464,37783101309053562094321711),(472,1053936882281472047),(481,100949475383917387656323089),(499,9150449851753615007760),(503,139104932921458),(518,8486470663288825004182),(525,1121520566459342962),(529,76473745654661923538010226),(534,9335151499467107565724),(535,9003029041347177382002),(537,1499200),(545,9187514494833447780466),(578,119860592730187),(581,1099002568590942322),(592,1139547610761625714),(597,138554573144173),(607,986406527370879090),(638,1139547609687883890),(639,34760565381070958293868591),(648,8338910223695174844530),(659,463901001410535438),(673,2398346971951317467174),(690,569518312461471699435135221875),(703,1121528811319795827),(710,579422134970316159343226077299),(720,1139547610493419634),(748,7505070978810781986970028349177906),(762,139104932790386),(865,3187043),(876,3547439),(877,118209782169742),(881,136355885326525),(884,3547447),(885,11806425149669825175577),(897,3547457),(900,222656742391880),(911,3481935),(912,3514703),(917,3449175),(919,3514711),(925,3514715),(935,3449191),(989,1080969473349263407),(1075,128658296430691),(1125,3383599),(1126,69521352181640139468365958),(1131,1049465170840576134),(1154,109962371203209),(1155,118211527385238),(1165,3449143),(1187,3416445),(1210,3383631),(1228,103911432658991),(1229,113809789468807),(1231,3481969),(1232,138553096110173),(1233,118211392782471),(1238,3449203),(1247,14429642890),(1254,32340684347767820887670790),(1258,16643465271),(1280,128107534688406),(1299,3416427),(1310,83568722632727),(1313,14020088508102268911676),(1317,13577366650333239574576),(1323,120410617782426),(1341,9039899997201130422428),(1362,113809789468811),(1398,12282159242),(1402,136905372663977),(1422,132505379938449),(1474,136903761952921),(1559,136353804386393),(1583,98416425255046),(1585,124258908258418),(1604,1135022565288525917),(1623,12282093703),(1660,136905574113449),(1675,103916131229862),(1679,11806461178466844139537),(1697,14429905074),(1698,9298239962829606625341),(1765,127005875126410)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573325 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x19410f803f01ad 0x564426807b0f76 0xf4005805b01da 0x21bc1ae8126807f) (w 0x2ec39d86531b96 0x42c00581d9028a 0xf404a80c10012 0xfc04280b1109a)) (q (w 0x3cc00d4015802a 0x2140608009002a 0x5601e803f012a 0x6e04e85d70c9d) (w 0xf62d484e90525 0xf40b58b1d0035 0x124422780df04f2 0x66c26c81d502b2))) (q (q (w 0x2402a804b009a 0x88200dc0150442 0x18c06c403d8386 0xc437488250fc2) (w 0x32406f803f909a 0x5400585a90aca 0x13fc3e5405b8036 0x21c11a87c30f92)) (q (w 0x16a4426803d005e 0x289c00481f100e2 0x6c02d886f03da 0x4f200dc0150016) (w 0x3a42d4840d0b4e 0x20940558886805f 0x169c01ec5a910be 0x2c00d802f10de)))) (q (q (q (w 0x7c4004401b802a 0x16e2d48014805f 0x3c3e3815d04a5 0x219c4448d1f04c6) (w 0x223c4268825110e 0xc4381800b00b6 0x21e2017c02f0036 0x169c09988890056)) (q (w 0x217c4268825110e 0x2c00d802f0b52 0x169c00a401b802a 0xc00580610057) (w 0x177200dc01b000a 0x24c33489071402 0x3c436d88cd0092 0x80c071402f8b52))) (q (q (w 0x37402f84330fc2 0x65c09b8159047e 0x34182812b005e 0x2c099800900a2) (w 0x3b46578158801b 0x6c00a800d005f 0x16a4029400d8056 0x223c11488908093)) (q (w 0x136c0a5816b0092 0x13c02881d5060a 0x3c436d800901ce 0x20c3f040498266) (w 0x17c426888f1122 0x564182823f01ba 0x66c0cb805100aa 0xbc09980490b1a))))) (q (q (q (q (w 0x6c00a800b001a 0x3c42b2400d8056 0x21cc05c8870805f 0x32412680f90386) (w 0xb4437404982ee 0x181402482c704c2 0x2bd424f82090c92 0x16a40ee86530aa6)) (q (w 0x10e021888e805b 0xbc016804990be 0x16a400581db0012 0x17641048042805b) (w 0x8419b8149135a 0x6a40ac82610046 0x16a4016800301da 0x8aa016c00b03b6))) (q (q (w 0x217c4448879090a 0x194078833706da 0xac00686db0332 0x16a408f402f8036) (w 0xac006802d0016 0x122016c0150036 0xbc01680438b52 0x5400d802b001a)) (q (w 0xcdc1048042805b 0x3b40ac80230042 0xac006802d000a 0x52006c0150036) (w 0x3600680158b56 0x2c1618c5f0351 0x30404281568037 0x1414007402181de)))) (q (q (q (w 0x21343298889110e 0x21405880c5104a 0xdc4437400f8216 0xac02d800e8047) (w 0x22007c00d0016 0x34060809503b2 0x1cec011400f801e 0x42c015800f028a)) (q (w 0x3600a800d010a 0x3e012816500f9 0x9443781650369 0x16bc2d3800b001a) (w 0x8ba007c00d001e 0x5601280cf034a 0x2244011c20d1495 0xe2c0a9876f1116))) (q (q (w 0x3c00a888902ca 0x16a4015c00b001a 0x222c0db885e805b 0xbe01886d900c6) (w 0x94005810f0021 0x21c11680fc8023 0x940e1812902ea 0x98419088248087)) (q (w 0x5fc0ba804501f6 0x159406480090086 0xac0b2857f0022 0x340168025001e) (w 0x275419540118016 0x1340ac882500c6 0xc4374814d0012 0x44005800d004a)))))) (q (q (q (q (q (w 0x5940474011805a 0x4400380e902b2 0x27a003c00d0016 0x5941c5888b0046) (w 0x22240a9876f069e 0x94003886f007a 0x1e006800f0016 0x70c066820d01ad)) (q (w 0x3bc0ac80650442 0x94003800b000a 0x2c03085a7001a 0x14001800d004a) (w 0x16bc0da400f800e 0x3c2d3802510de 0x184006800b02ca 0x2c0038003000a))) (q (q (w 0x4b4002c00d004a 0x2c2d3802e800f 0x59401280050042 0xbba007c00d000e) (w 0x3c06280250146 0x42c006800b0042 0x1c00280850162 0x268412f8878800f)) (q (w 0x1c033886f001f 0x1408580850162 0x1e2d88005801a 0x2092008c5ab0029) (w 0x19404481ad064e 0x441058139006e 0x59c11781c302ca 0xc436c8005023a)))) (q (q (q (w 0x4600680250016 0xb0c00d80410011 0x70c00f40159346 0x3401288890442) (w 0x1400385b50022 0x442d580048023 0x18c106818e8023 0x1942d580310db2)) (q (w 0x59400880e902b2 0x34012800b0b6a 0xcc096401f800a 0x7e002801f010a) (w 0x8601282511549 0x4f40ac841903e9 0x14003800b0036 0x34c06140118022))) (q (q (w 0x21e415f87e1185e 0x1cbc0d48261104a 0x21bc003800b028a 0x1400f8021004a) (w 0x1cc008800d02c6 0x9400580070042 0x1600f8005001a 0x42c04280b1001d)) (q (w 0x7c033886f000a 0x3fc0924005801a 0x45c086826907ce 0x1c0c0a787210f76) (w 0x54c3b780310db2 0x3614b800a800f 0xb7a007c1d10169 0xc6400c4011800a))))) (q (q (q (q (w 0xb4c0524019811a 0x7e13082ea8037 0x70c0858259020d 0x14576820e8047) (w 0x26fc4cc81f28057 0x45403280d0805b 0xec00581590206 0x21344458237081a)) (q (w 0x2f400285af0016 0x222c426800b005a 0xb600285af05ae 0x16bc0dd803f0015) (w 0x2016c02d10de 0xb4005884d0b5e 0x5d42a683ee8003 0x164008808102aa))) (q (q (w 0x214162402d800a 0x94c1d084db1342 0x267c07f87c702ba 0x1bec38088cb12ea) (w 0x209444488910dd6 0x14445800b0fc2 0x217c4268001005a 0x2dc0a5816e805b)) (q (w 0xb1404d8a5700aa 0xbe042811106a6 0x4005802d05dd 0xce14b888a805b) (w 0xb40028059001d 0x2b4448400f8002 0xbba016c2371112 0x3c445802d0a2a)))) (q (q (q (w 0x4005884d0c62 0x2fc006884c8003 0x62000c88b0002 0x2094031889105a6) (w 0x36002800b0fc2 0x3e00285a90132 0x209403180d30035 0x16a4007886f0fc2)) (q (w 0x3e000884d0016 0x2140b784bf0135 0x6e2d380008033 0x7ac130806303ad) (w 0xc407186e9060a 0x5e00585a9002e 0x209400b85a90019 0x400780bf0036))) (q (q (w 0xcc0054001909a 0x7740c88192801f 0xe404e4017800a 0xd941fa817104ba) (w 0x143c00b84f90682 0x52c0b58a7b0316 0x12c07581d5042a 0x4c40fe80550762)) (q (w 0xac11f82250006 0x408c800b010a 0x4646a14003800a 0x200dc005002f) (w 0x83a00bc005002e 0x64a018c001000a 0x2bb40e6850f0a5e 0x46400d82330062))))))) (q (q (q (q (q (q (w 0xe00180050002 0x89402a86e309a9 0x504042802b047e 0x5c287818b0466) (w 0x408c85a70b52 0x8b42a14017800a 0x345c482809d02ee 0x5ac0d3836507ea)) (q (w 0x8540ea814b09f2 0x1541d8804b060a 0x89407581c303fa 0x464042802b047e) (w 0x5c2d3800b000a 0x5e42680010006 0x6c00b81b30465 0x600280010006))) (q (q (w 0x60410e40038b62 0x207c429884f10ae 0x16d400040178fb6 0xb0c4cd80088037) (w 0x106c0364009810a 0x9c00480691116 0x2c0e881e5032a 0x2600285ab0a1e)) (q (w 0x1420080b30019 0x400d884d0012 0x28443740038006 0x207c05f801710a6) (w 0x1400084010166 0x6c427800310ae 0x2600085ab0016 0x2cc00180bf001d)))) (q (q (q (w 0x2400280010802 0x202000c0010b56 0xe00284fd0022 0x77c130812f03d5) (w 0xc1400940098016 0x36002800903be 0xce40888a570069 0x169c133400f800a)) (q (w 0xb6412240118002 0x4e44387e1111e 0xe2da811d0005 0x382007c085001d) (w 0x222444881d30046 0x1f1c03782ac802f 0x21e40b2838b041a 0xc007889110be))) (q (q (w 0x16a4444800b1116 0xdbc10240038b6a 0x3224270843f0e12 0xc74178829d08de) (w 0x343a386c302f2 0x34c11d85030a12 0x1fe442f888b0956 0x57c04287e11122)) (q (w 0x142da85a90a2a 0x246c0a987a100ce 0x21bc0f68a270292 0x400888890006) (w 0x5c445400d8016 0xc033800d1342 0x440af85a90b6a 0x122c21640038002))))) (q (q (q (q (w 0x3620d811d03a2 0x140428015005d 0x3241308320801f 0x10fc2068c63002b) (w 0x21e40e982130216 0x2c444802510be 0x3420d800f1342 0x57c00880030a1e)) (q (w 0x273200bc0050002 0x24035853b0196 0x246c06a85270542 0x1f1c3b78305053e) (w 0x41c1248149041a 0x221c255816502a6 0x222c3f0889100c6 0x3c4d080170b56))) (q (q (w 0x57c012841b001a 0x4002800b1112 0x2600880030a1e 0x221c42f806f0561) (w 0x222400581650f8e 0x4004886f0022 0x544cd400d8006 0x21416181c50352)) (q (w 0x2c0088003004a 0x3e0028001001a 0x6a4031801f1335 0x140058021038a) (w 0x28f40ef4015804a 0x304288826100c6 0x246c006800f002a 0x143c004886f0292)))) (q (q (q (w 0x4401280050006 0x2242001c00b0002 0xc1408e8c891486 0x222404280190222) (w 0xf0c3e340099116 0x2443c885f02ca 0x1c7c0a987a102be 0x2c000888903f6)) (q (w 0x16d4004c0051116 0x47402b400d8b52 0x3e01280050032 0x560a185d302f5) (w 0x18c44782d903ad 0x5402382610fc2 0x240f7800f0102 0x40a4891b004a))) (q (q (w 0xc006850f0016 0x222a004c0050022 0x3400485ab0026 0xc0a4874f1236) (w 0x1f82004c00b0022 0x21bc002888f00ea 0x20940018009185e 0x402000c001004a)) (q (w 0x7445c28cf909ce 0x400280590bea 0x12c42a885a08007 0x400281e50846) (w 0x4840de80688013 0x3600080050122 0x1682007c0db1335 0x128429283fb170a)))))) (q (q (q (q (w 0x6f40aa812b00d2 0x16467c819502ea 0x4005800303a2 0xb40054003800a) (w 0x56c6a2821e8023 0x4e005800102c2 0x3e161800f0389 0x145442680110025)) (q (w 0xe2d780030c62 0x40058161000d 0x460b08000800f 0x16bc42685b5000d) (w 0x21400740038006 0x1e00080050016 0x6d2001c5a90005 0x16c416b886f02c2))) (q (q (w 0x1400180010016 0xbbc003800c801f 0xc005800f0a1e 0x87a003c00b0052) (w 0x40ad889104a6 0x213400580070022 0x140048068800f 0x362d380068013)) (q (w 0x2640e881950011 0x235a004c0050016 0x31c3278109003a 0x12b422180a90936) (w 0x51c00080df02b6 0x34001850f000a 0x217c0dc8886801f 0x10fc145864b093e)))) (q (q (w 0x1cac04281a714ae 0x94c17c40138292 0xc4c4d0842f0c0a 0x7b44a382410026) (w 0x21bc00281470002 0x143c004800f1122 0x56c0018007001a 0x4405740038002)) (w 0x1c2d580030016 0xc06e820e8007 0x2001c001000a 0x302c6)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h48 h55 h59 h61 h79 h80 h92 h95 h112 h119 h123 h125 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2573325 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3959,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1109 82),Z1958,(R Z2963 u125 125)⟩,⟨⟨(R u79 Z334 79),Z4130,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1273,(R u98 Z2163 98),(R u63 Z3268 63)⟩,⟨(R Z590 u16 16),(R Z1498 u125 125),(R (R Z2404 u15 15) u48 48),Z3617⟩,⟨Z935,Z1781,Z2753,Z3839⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4038,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u119 Z1159 119),Z2014,Z2997⟩,⟨⟨(R u1 Z408 1),Z4160,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1308 18),Z2233,Z3339⟩,⟨(R u79 Z648 79),Z1525,(R (R Z2619 u55 55) u59 59),Z3686⟩,⟨(R Z967 u81 81),Z1824,(R Z2802 u114 114),Z3873⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4062,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1200,Z2067,(R Z3094 u59 59)⟩,⟨Z471,Z1381,(R Z2300 u61 61),Z3493⟩,⟨(R Z694 u16 16),Z1552,Z2664,Z3757⟩,⟨(R Z1021 u92 92),Z1868,Z2871,Z3903⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4108,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1235,(R Z2114 u97 97),(R Z3202 u61 61)⟩,⟨Z546,Z1413,Z2349,Z3574⟩,⟨(R u80 (R u79 Z808 79) 80),(R u34 Z1719 34),Z2700,Z3806⟩,⟨Z1064,(R u34 Z1906 34),Z2920,(R (R Z3931 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4019,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1120 82),Z1973,Z2968⟩,⟨⟨(R u79 Z343 79),(R (R Z4136 u48 48) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1282 u81 81),(R Z2193 u59 59),Z3317⟩,⟨(R Z615 u92 92),Z1502,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3633⟩,⟨(R Z941 u17 17),(R Z1793 u97 97),Z2761,Z3847⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4045,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u119 Z1174 119),Z2030,(R Z3013 u114 114)⟩,⟨⟨(R u1 Z423 1),Z4164,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1332 82),Z2257,Z3397⟩,⟨(R u79 Z656 79),Z1530,(R u119 Z2626 119),Z3718⟩,⟨(R u18 Z972 18),(R u98 Z1836 98),(R u127 (R u119 Z2837 119) 127),Z3879⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4068,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1213,Z2080,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨Z512,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2309,Z3517⟩,⟨Z707,(R u63 Z1566 63),Z2678,Z3774⟩,⟨Z1032,Z1882,(R Z2881 u55 55),Z3912⟩⟩,⟨⟨⟨Z304,Z4112,Z304,Z304⟩,Z1245,(R u34 Z2122 34),Z3223⟩,⟨(R u79 Z551 79),(R Z1469 u61 61),Z2364,Z3579⟩,⟨(R u80 Z820 80),(R u98 Z1739 98),Z2719,Z3813⟩,⟨(R Z1072 u81 81),(R u34 Z1917 34),(R (R Z2933 u59 59) u61 61),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z4025 u48 48) u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1132,(R Z1983 u55 55),Z2977⟩,⟨⟨Z353,(R (R Z4140 u48 48) u112 112),Z353,Z353⟩,(R Z1287 u81 81),Z2200,Z3324⟩,⟨Z626,Z1507,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3644⟩,⟨Z952,Z1799,(R Z2778 u50 50),Z3858⟩⟩,⟨⟨⟨Z159,Z4049,Z159,Z159⟩,Z1185,Z2044,Z3071⟩,⟨(R u65 Z441 65),Z1342,Z2269,Z3439⟩,⟨(R u79 Z660 79),Z1535,(R u119 Z2639 119),Z3724⟩,⟨(R u18 Z985 18),(R u98 Z1840 98),(R u127 (R u119 Z2846 119) 127),Z3883⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4074,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1223,Z2093,(R (R Z3123 u92 92) u128 128)⟩,⟨Z521,Z1399,(R Z2324 u111 111),Z3538⟩,⟨(R u80 (R u79 Z751 79) 80),Z1617,Z2690,Z3789⟩,⟨Z1043,Z1893,(R u119 Z2888 119),Z3916⟩⟩,⟨⟨⟨Z316,Z4118,Z316,Z316⟩,Z1254,(R u98 Z2145 98),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u79 Z557 79),Z1478,(R Z2376 u112 112),Z3594⟩,⟨(R u82 Z907 82),Z1752,(R (R Z2726 u55 55) u61 61),Z3827⟩,⟨(R u18 Z1081 18),(R u98 Z1936 98),Z2946,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4031,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1154 u55 55),(R u119 Z2000 119),(R Z2991 u50 50)⟩,⟨⟨(R Z377 u16 16),Z4156,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u18 Z1299 18),(R (R Z2219 u111 111) u123 123),Z3331⟩,⟨Z638,Z1515,Z2598,Z3680⟩,⟨Z963,(R u34 Z1810 34),Z2788,Z3862⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z4056 u48 48) u112 112),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1192,(R Z2059 u112 112),Z3088⟩,⟨(R u65 Z449 65),(R Z1363 u59 59),Z2281,Z3456⟩,⟨Z671,Z1542,Z2653,Z3738⟩,⟨(R u82 Z1000 82),Z1854,(R u127 (R u119 Z2852 119) 127),Z3895⟩⟩,⟨⟨⟨Z249,Z4078,Z249,Z249⟩,Z1227,Z2106,(R Z3198 u61 61)⟩,⟨Z542,Z1404,(R (R Z2328 u111 111) u125 125),Z3543⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z1631 u16 16),(R Z2694 u114 114),Z3800⟩,⟨Z1051,(R Z1901 u97 97),(R u119 Z2895 119),Z3924⟩⟩,⟨⟨⟨Z330,(R (R Z4124 u48 48) u112 112),Z330,Z330⟩,Z1264,(R u98 Z2157 98),(R u63 Z3246 63)⟩,⟨Z573,(R Z1494 u95 95),(R Z2381 u112 112),Z3613⟩,⟨Z922,(R Z1768 u33 33),(R u119 Z2738 119),Z3832⟩,⟨(R u18 Z1095 18),(R u98 Z1944 98),(R (R Z2959 u123 123) u125 125),(R (R Z3952 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3960,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1113 82),Z1960,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u79 Z335 79),Z4131,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1274,Z2170,(R u63 Z3269 63)⟩,⟨(R Z591 u16 16),(R (R Z1499 u95 95) u125 125),Z2488,Z3619⟩,⟨Z936,Z1789,Z2755,Z3840⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4040,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u119 Z1162 119),Z2017,Z2998⟩,⟨⟨(R u1 Z415 1),Z4161,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1319 82),(R Z2249 u48 48),Z3341⟩,⟨Z650,Z1527,(R (R Z2620 u55 55) u59 59),Z3688⟩,⟨(R Z969 u81 81),(R u98 Z1826 98),(R Z2804 u114 114),Z3874⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4063,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1202,Z2070,(R Z3096 u59 59)⟩,⟨Z472,(R (R Z1388 u92 92) u95 95),(R Z2301 u61 61),Z3495⟩,⟨(R Z695 u16 16),(R u63 Z1557 63),Z2665,Z3763⟩,⟨Z1023,Z1872,Z2872,Z3906⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4109,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1236,(R Z2115 u97 97),Z3220⟩,⟨Z547,Z1414,Z2361,Z3575⟩,⟨(R u80 (R u79 Z809 79) 80),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2706,Z3808⟩,⟨Z1069,(R u34 Z1910 34),Z2921,Z3934⟩⟩⟩,⟨⟨⟨⟨Z88,Z4022,Z88,Z88⟩,(R u82 Z1121 82),Z1976,Z2969⟩,⟨⟨(R u79 Z344 79),(R (R Z4137 u48 48) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z1283 u81 81),(R Z2195 u59 59),Z3318⟩,⟨Z618,Z1503,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3635⟩,⟨Z948,(R Z1794 u97 97),Z2762,Z3848⟩⟩,⟨⟨⟨Z139,Z4046,Z139,Z139⟩,(R Z1176 u95 95),Z2040,(R Z3015 u114 114)⟩,⟨⟨(R u1 Z424 1),Z4165,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1334 82),Z2258,Z3399⟩,⟨(R u79 Z657 79),Z1532,(R u119 Z2627 119),Z3719⟩,⟨(R u18 Z974 18),(R u98 Z1837 98),(R u127 (R u119 Z2840 119) 127),Z3880⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4069,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1214,Z2083,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨Z515,(R (R Z1393 u95 95) u123 123),Z2311,Z3521⟩,⟨(R u80 Z713 80),(R u63 Z1568 63),Z2681,Z3784⟩,⟨Z1037,Z1886,(R Z2883 u55 55),Z3913⟩⟩,⟨⟨⟨Z306,Z4113,Z306,Z306⟩,Z1247,(R u34 Z2125 34),(R (R Z3224 u125 125) u128 128)⟩,⟨Z554,(R Z1470 u61 61),Z2365,Z3589⟩,⟨(R (R u80 Z829 80) u112 112),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2721 u55 55) u61 61),Z3817⟩,⟨(R Z1074 u81 81),(R u34 Z1922 34),(R (R Z2934 u59 59) u61 61),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4028,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1140,(R Z1984 u55 55),Z2978⟩,⟨⟨Z356,Z4153,Z356,Z356⟩,Z1288,Z2205,Z3325⟩,⟨Z627,Z1508,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3652⟩,⟨Z953,(R u34 Z1800 34),(R Z2779 u50 50),Z3859⟩⟩,⟨⟨⟨Z173,Z4050,Z173,Z173⟩,Z1187,Z2047,Z3082⟩,⟨(R u65 Z443 65),Z1343,(R Z2271 u112 112),Z3446⟩,⟨Z663,Z1536,(R Z2644 u123 123),Z3725⟩,⟨(R u18 Z986 18),(R u98 Z1841 98),(R u127 (R u119 Z2847 119) 127),Z3884⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4075,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1224,Z2096,Z3177⟩,⟨Z522,Z1400,(R (R Z2325 u111 111) u125 125),Z3539⟩,⟨(R u80 (R u79 Z752 79) 80),Z1628,Z2691,Z3791⟩,⟨(R Z1044 u17 17),Z1898,(R u119 Z2889 119),Z3917⟩⟩,⟨⟨⟨Z319,Z4119,Z319,Z319⟩,(R Z1259 u17 17),(R u98 Z2148 98),(R Z3229 u128 128)⟩,⟨Z558,Z1479,(R Z2377 u112 112),Z3595⟩,⟨(R u82 Z910 82),Z1763,(R u119 Z2727 119),Z3828⟩,⟨(R u18 Z1083 18),(R u98 Z1937 98),Z2947,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4032,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1155 u55 55),(R u119 Z2003 119),Z2992⟩,⟨⟨(R Z378 u16 16),Z4157,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u18 Z1302 18),(R (R Z2221 u111 111) u123 123),Z3333⟩,⟨(R Z640 u15 15),Z1516,Z2610,Z3682⟩,⟨(R Z964 u81 81),(R u34 Z1811 34),Z2793,Z3864⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4059,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1197,(R Z2061 u112 112),Z3089⟩,⟨(R u65 Z450 65),(R Z1364 u59 59),Z2294,Z3458⟩,⟨Z681,Z1546,Z2654,Z3739⟩,⟨(R u82 Z1008 82),Z1855,(R u119 Z2855 119),Z3900⟩⟩,⟨⟨⟨Z261,Z4103,Z261,Z261⟩,Z1228,Z2109,(R Z3199 u61 61)⟩,⟨(R u79 Z543 79),Z1407,Z2329,Z3553⟩,⟨(R u80 (R u79 Z804 79) 80),(R Z1632 u16 16),(R Z2696 u114 114),Z3801⟩,⟨Z1057,(R Z1903 u97 97),Z2898,Z3925⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4127,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1265,(R u98 Z2158 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z579,(R (R Z1495 u95 95) u125 125),(R u63 Z2394 63),Z3614⟩,⟨Z924,Z1777,(R u119 Z2739 119),Z3833⟩,⟨(R u82 Z1103 82),(R u98 Z1948 98),(R (R Z2960 u123 123) u125 125),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4017,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1115 82),Z1969,Z2965⟩,⟨⟨(R u79 Z340 79),Z4132,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1277,Z2185,(R u63 Z3271 63)⟩,⟨(R u80 Z598 80),Z1500,Z2499,Z3620⟩,⟨Z937,Z1790,Z2756,Z3841⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4041 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u119 Z1168 119),Z2021,Z3003⟩,⟨⟨(R u1 Z420 1),Z4162,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1323 82),Z2252,Z3384⟩,⟨Z652,Z1528,(R u119 Z2621 119),Z3706⟩,⟨Z970,(R u98 Z1827 98),(R Z2805 u114 114),Z3875⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4064,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1210,Z2074,Z3111⟩,⟨(R Z507 u66 66),(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2302 u61 61),Z3496⟩,⟨(R u80 Z700 80),(R u63 Z1560 63),(R Z2671 u50 50),Z3765⟩,⟨Z1025,(R Z1874 u33 33),Z2878,Z3907⟩⟩,⟨⟨⟨Z300,Z4110,Z300,Z300⟩,Z1239,(R Z2116 u97 97),Z3221⟩,⟨Z548,Z1447,Z2362,Z3577⟩,⟨(R u80 (R u79 Z811 79) 80),(R u98 Z1735 98),Z2707,Z3809⟩,⟨(R Z1070 u81 81),(R u34 Z1911 34),Z2922,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4023,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1129,(R Z1979 u55 55),Z2971⟩,⟨⟨(R u79 Z346 79),(R (R Z4138 u48 48) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1285 u81 81),(R Z2196 u59 59),Z3319⟩,⟨Z624,Z1504,Z2525,Z3639⟩,⟨Z949,(R Z1795 u97 97),Z2767,Z3849⟩⟩,⟨⟨⟨Z141,Z4047,Z141,Z141⟩,Z1182,Z2041,(R Z3016 u114 114)⟩,⟨⟨(R u1 Z426 1),Z4166,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1337 u92 92),Z2259,Z3434⟩,⟨(R u79 Z658 79),Z1533,(R u119 Z2632 119),Z3721⟩,⟨(R u18 Z981 18),(R u98 Z1838 98),(R u127 (R u119 Z2841 119) 127),Z3881⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4070 u48 48) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1217,(R Z2086 u33 33),(R (R Z3121 u92 92) u123 123)⟩,⟨Z516,Z1395,Z2320,Z3524⟩,⟨Z716,(R u63 Z1571 63),Z2682,Z3786⟩,⟨Z1038,Z1887,(R Z2884 u55 55),Z3914⟩⟩,⟨⟨⟨Z307,Z4114,Z307,Z307⟩,Z1248,(R u34 Z2131 34),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u79 Z555 79),(R Z1471 u61 61),Z2374,Z3591⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1746,(R (R Z2722 u55 55) u61 61),Z3823⟩,⟨Z1076,(R u34 Z1924 34),(R (R Z2935 u59 59) u61 61),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4029,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1151 u55 55),(R u119 Z1987 119),(R Z2989 u50 50)⟩,⟨⟨Z360,Z4154,Z360,Z360⟩,(R u18 Z1290 18),Z2211,Z3327⟩,⟨Z628,Z1510,Z2594,Z3658⟩,⟨Z960,(R u34 Z1801 34),Z2781,Z3860⟩⟩,⟨⟨⟨Z187,Z4053,Z187,Z187⟩,Z1190,Z2053,Z3083⟩,⟨(R u65 Z446 65),Z1346,(R Z2275 u112 112),Z3451⟩,⟨Z664,Z1539,Z2647,Z3733⟩,⟨(R u82 Z997 82),Z1850,(R u127 (R u119 Z2849 119) 127),Z3885⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4076,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1225,Z2102,Z3192⟩,⟨Z528,Z1401,(R (R Z2326 u111 111) u125 125),Z3540⟩,⟨(R u80 (R u79 Z755 79) 80),(R Z1629 u16 16),Z2692,Z3792⟩,⟨(R Z1046 u17 17),(R Z1899 u97 97),(R u119 Z2891 119),Z3918⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4120,(R Z322 u15 15),(R Z322 u15 15)⟩,(R Z1260 u17 17),(R u98 Z2151 98),(R u63 Z3235 63)⟩,⟨Z562,Z1481,(R Z2378 u112 112),Z3596⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1765,(R u119 Z2730 119),Z3829⟩,⟨(R u18 Z1089 18),(R u98 Z1942 98),Z2948,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4034,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1156,(R Z2006 u111 111),Z2994⟩,⟨⟨Z402,Z4158,Z402,Z402⟩,(R u18 Z1303 18),(R (R Z2222 u111 111) u123 123),Z3335⟩,⟨(R u79 Z646 79),Z1519,(R (R Z2615 u55 55) u59 59),Z3683⟩,⟨(R Z965 u81 81),(R u34 Z1813 34),Z2794,Z3866⟩⟩,⟨⟨⟨Z194,Z4060,Z194,Z194⟩,Z1198,(R Z2062 u112 112),(R Z3092 u59 59)⟩,⟨(R u65 Z452 65),(R Z1366 u59 59),(R Z2297 u61 61),Z3488⟩,⟨Z691,Z1547,Z2655,Z3741⟩,⟨(R u82 Z1009 82),Z1866,Z2859,Z3901⟩⟩,⟨⟨⟨Z276,Z4104,Z276,Z276⟩,Z1230,(R Z2111 u97 97),(R Z3200 u61 61)⟩,⟨(R u79 Z544 79),Z1410,Z2339,Z3559⟩,⟨(R u80 (R u79 Z805 79) 80),(R u80 Z1646 80),(R Z2697 u114 114),Z3803⟩,⟨Z1058,(R Z1904 u97 97),(R Z2911 u128 128),Z3928⟩⟩,⟨⟨⟨Z332,Z4128,Z332,Z332⟩,Z1267,(R u98 Z2160 98),(R u63 Z3265 63)⟩,⟨Z585,(R (R Z1496 u95 95) u125 125),(R u63 Z2396 63),Z3615⟩,⟨Z926,Z1779,(R u119 Z2742 119),Z3835⟩,⟨(R u82 Z1107 82),(R u98 Z1949 98),(R (R Z2961 u123 123) u125 125),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4018,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1119 82),Z1971,Z2966⟩,⟨⟨(R u79 Z341 79),(R (R Z4135 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,Z1280,(R Z2191 u59 59),(R u63 Z3273 63)⟩,⟨Z600,Z1501,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3632⟩,⟨(R Z940 u17 17),Z1792,Z2757,Z3842⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4044,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u119 Z1171 119),Z2027,Z3004⟩,⟨⟨(R u1 Z421 1),Z4163,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1331 82),Z2253,Z3392⟩,⟨Z654,Z1529,Z2623,Z3716⟩,⟨(R u18 Z971 18),(R u98 Z1828 98),(R u127 (R u119 Z2834 119) 127),Z3877⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4067,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1211,Z2076,(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z510 u66 66),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2307,Z3498⟩,⟨(R u80 Z701 80),(R u63 Z1562 63),(R Z2673 u50 50),Z3773⟩,⟨Z1027,Z1880,(R Z2880 u55 55),(R (R Z3909 u48 48) u112 112)⟩⟩,⟨⟨⟨Z303,Z4111,Z303,Z303⟩,Z1242,Z2117,Z3222⟩,⟨(R u79 Z550 79),Z1452,Z2363,Z3578⟩,⟨(R u80 Z817 80),(R u98 Z1736 98),Z2710,Z3810⟩,⟨(R Z1071 u81 81),(R u34 Z1916 34),Z2932,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4024,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1130,(R Z1982 u55 55),Z2972⟩,⟨⟨Z349,(R (R Z4139 u48 48) u112 112),Z349,Z349⟩,(R Z1286 u81 81),Z2198,Z3323⟩,⟨Z625,Z1506,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3641⟩,⟨Z951,(R Z1796 u97 97),Z2768,Z3854⟩⟩,⟨⟨⟨Z146,Z4048,Z146,Z146⟩,Z1184,Z2043,(R Z3017 u114 114)⟩,⟨⟨(R u65 Z437 65),Z4167,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1341,Z2265,Z3437⟩,⟨(R u79 Z659 79),Z1534,(R u119 Z2633 119),Z3722⟩,⟨(R u18 Z983 18),(R u98 Z1839 98),(R u127 (R u119 Z2843 119) 127),Z3882⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4073,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1222,Z2091,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨Z520,Z1397,(R (R Z2323 u111 111) u125 125),Z3536⟩,⟨Z722,Z1606,Z2683,Z3787⟩,⟨Z1039,Z1892,(R u119 Z2886 119),Z3915⟩⟩,⟨⟨⟨Z310,(R (R Z4115 u48 48) u112 112),Z310,Z310⟩,Z1251,(R u34 Z2134 34),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u79 Z556 79),(R Z1473 u61 61),Z2375,Z3593⟩,⟨(R u82 Z906 82),Z1751,(R (R Z2724 u55 55) u61 61),Z3826⟩,⟨(R u18 Z1077 18),(R u98 Z1932 98),(R (R Z2938 u59 59) u61 61),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4030,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1153 u55 55),Z1997,(R Z2990 u50 50)⟩,⟨⟨Z363,Z4155,Z363,Z363⟩,(R u18 Z1293 18),(R (R Z2217 u111 111) u123 123),Z3328⟩,⟨Z637,Z1513,Z2597,Z3670⟩,⟨Z961,(R u34 Z1802 34),Z2787,Z3861⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4055,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1191,Z2056,Z3085⟩,⟨(R u65 Z447 65),Z1355,Z2276,Z3452⟩,⟨Z669,Z1541,Z2652,Z3735⟩,⟨(R u82 Z999 82),Z1852,(R u127 (R u119 Z2850 119) 127),Z3886⟩⟩,⟨⟨⟨Z244,Z4077,Z244,Z244⟩,Z1226,Z2103,Z3195⟩,⟨Z532,Z1402,(R Z2327 u125 125),Z3542⟩,⟨(R u79 Z761 79),(R Z1630 u16 16),Z2693,Z3794⟩,⟨(R Z1048 u17 17),(R Z1900 u97 97),(R u119 Z2892 119),Z3923⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4123,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1262,(R u98 Z2154 98),(R u63 Z3236 63)⟩,⟨Z568,Z1490,(R Z2379 u112 112),Z3602⟩,⟨Z917,Z1766,Z2736,Z3830⟩,⟨(R u18 Z1094 18),(R u98 Z1943 98),Z2958,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4035,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1158,Z2011,Z2995⟩,⟨⟨Z406,Z4159,Z406,Z406⟩,(R u18 Z1306 18),Z2223,Z3337⟩,⟨(R u79 Z647 79),Z1520,(R (R Z2616 u55 55) u59 59),Z3684⟩,⟨(R Z966 u81 81),(R u34 Z1815 34),(R Z2801 u114 114),Z3868⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4061,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1199,Z2064,(R Z3093 u59 59)⟩,⟨Z460,(R Z1367 u59 59),(R Z2299 u61 61),Z3491⟩,⟨(R Z692 u16 16),Z1551,Z2656,Z3756⟩,⟨(R u82 Z1012 82),Z1867,Z2870,Z3902⟩⟩,⟨⟨⟨Z281,(R (R Z4105 u48 48) u112 112),Z281,Z281⟩,Z1231,(R Z2112 u97 97),(R Z3201 u61 61)⟩,⟨(R u79 Z545 79),Z1412,Z2348,Z3572⟩,⟨(R u80 (R u79 Z806 79) 80),(R (R (R Z1654 u92 92) u95 95) u128 128),(R Z2699 u114 114),Z3805⟩,⟨Z1063,Z1905,Z2912,Z3929⟩⟩,⟨⟨⟨Z333,Z4129,Z333,Z333⟩,Z1268,(R u98 Z2161 98),(R u63 Z3266 63)⟩,⟨(R Z588 u16 16),(R (R Z1497 u95 95) u125 125),(R u63 Z2399 63),Z3616⟩,⟨Z934,Z1780,(R Z2751 u125 125),Z3837⟩,⟨(R u82 Z1108 82),Z1955,(R Z2962 u123 123),Z3957⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
