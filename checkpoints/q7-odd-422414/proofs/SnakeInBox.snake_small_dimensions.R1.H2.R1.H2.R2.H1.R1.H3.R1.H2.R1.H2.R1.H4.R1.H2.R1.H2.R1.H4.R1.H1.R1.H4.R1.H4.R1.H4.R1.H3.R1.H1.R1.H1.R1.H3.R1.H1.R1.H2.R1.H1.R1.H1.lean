import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2083882 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 102816082665643) (lf 53331750412305) (lf 3187075)) (node (lf 43433863667727) (lf 132503030800529) (lf 66526426882073) (lf 3227973)) (node (lf 100615582834835) (lf 66524816023577) (lf 1612345848116068390) (lf 113259361976336)) (node (lf 12953313437) (lf 56630687883271) (lf 132506990739664) (lf 113262180548666))) (node (node (lf 13355786375) (lf 4094009357) (lf 8265082710607389065360) (lf 3522833)) (node (lf 7600842271574581174410) (lf 102816485367955) (lf 123709622395033) (lf 3539287)) (node (lf 48932092846089) (lf 136902151184553) (lf 13282196222757367775272) (lf 123155503644696)) (node (lf 1008911880251736216) (lf 5973286921) (lf 133605831098546) (lf 136352327729216))) (node (node (lf 1006739467) (lf 97318524510375) (lf 6241820755) (lf 3227941)) (node (lf 3422724115) (lf 12416622771) (lf 139103322218653) (lf 3211625)) (node (lf 32437673615379) (lf 12550815914) (lf 15906660523) (lf 95668115193886)) (node (lf 100616656707719) (lf 6241755211) (lf 1135043461982617780) (lf 1835104))) (node (node (lf 13624500363) (lf 62126769446953) (lf 1540279456911474710) (lf 3326259)) (node (lf 86321931657363) (lf 828762948696850582) (lf 1585320401323098192) (lf 3424633)) (node (lf 10537361557) (lf 175926223011896) (lf 15906480301) (lf 1425454)) (node (lf 3825541129) (lf 1504246261309063238) (lf 1024059) (lf 136355548954736)))) (node (node (node (lf 9799024774) (lf 11611234443) (lf 62128917192777) (lf 3293443)) (node (lf 87420906365063) (lf 8855234388183685070992) (lf 103972048106303450790821912) (lf 3211591)) (node (lf 118207768879239) (lf 101717107974297) (lf 128108608413863) (lf 126453501706256)) (node (lf 15101075615) (lf 127008023060679) (lf 1990771) (lf 126456320278586))) (node (node (lf 11208417415) (lf 11611234445) (lf 1728595) (lf 3244315)) (node (lf 10035389090457605750796) (lf 133603213631667) (lf 9150593986187708924056) (lf 3375457)) (node (lf 12416393367) (lf 9150449853405433594024) (lf 136904835915977) (lf 86871887822876)) (node (lf 1417385) (lf 14564335817) (lf 139104933028083) (lf 123159127523406))) (node (node (lf 5033287691) (lf 96768768688270) (lf 7852433429) (lf 3211559)) (node (lf 5570256915) (lf 16443154581) (lf 1008927826794610844) (lf 3342701)) (node (lf 102814874558611) (lf 102816283967642) (lf 15839543466) (lf 113260301500446)) (node (lf 127005875364007) (lf 7315628109) (lf 1693419988130267192) (lf 2031736))) (node (node (lf 86321394720907) (lf 132503030849709) (lf 119311441748167) (lf 3522871)) (node (lf 954862087519248530) (lf 100617260679318) (lf 15101305049) (lf 3187075)) (node (lf 990878240020267148) (lf 12953518256) (lf 139104127393965) (lf 102266795671606)) (node (lf 11342766217) (lf 14027448523) (lf 8389566525) (lf 11342766217)))) (node (node (node (lf 1543626759) (lf 12550758539) (lf 114912858316945) (lf 3482023)) (node (lf 96217938911371) (lf 1466419) (lf 136904298930391) (lf 3457359)) (node (lf 100615985488007) (lf 136902151184567) (lf 1044962122311188646) (lf 85772107743256)) (node (lf 12953297041) (lf 963883583378350214) (lf 7718199347) (lf 138550948364346))) (node (node (lf 9740205152083657170950) (lf 1062946280693907596) (lf 1522279351851835410) (lf 3359007)) (node (lf 14026940559) (lf 1089971177462849682) (lf 68725987057741) (lf 3514795)) (node (lf 12416393353) (lf 4094124083) (lf 136905372803241) (lf 113260167282716)) (node (lf 1368103) (lf 15638012041) (lf 139104664576181) (lf 136353267253326))) (node (node (lf 10403029131) (lf 35737416622125) (lf 14295916693) (lf 3309867)) (node (lf 12013707411) (lf 30239992635415) (lf 1843407) (lf 3457393)) (node (lf 711654513434574986) (lf 35738221977629) (lf 1941613) (lf 126454441230366)) (node (lf 1035927981531660455) (lf 14832738507) (lf 136905641238713) (lf 133055940280416))) (node (node (lf 17043571204107) (lf 106114751783057) (lf 14430134423) (lf 3350935)) (node (lf 30238650343447) (lf 35737953558553) (lf 1843409) (lf 3383707)) (node (lf 157232243359758) (lf 1745097) (lf 62129454063665) (lf 1490998)) (node (lf 15637815465) (lf 13893198023) (lf 68727329235005) (lf 15637815465)))) (node (node (node (lf 4765048839) (lf 7315234859) (lf 132505178579089) (lf 3260681)) (node (lf 113810124955783) (lf 11289920815357093109778) (lf 136904298930389) (lf 3342675)) (node (lf 7896026205551489900690) (lf 106115288703129) (lf 66528037642343) (lf 105563317338136)) (node (lf 15100747921) (lf 1646665) (lf 133605898215603) (lf 123158187999296))) (node (node (lf 110512261177481) (lf 1360113478899417126) (lf 117661972979858) (lf 3490079)) (node (lf 7674638247921714299016) (lf 4094074931) (lf 139103322218709) (lf 3359079)) (node (lf 1269787) (lf 3959840795) (lf 1080992019110232232) (lf 131951865233436)) (node (lf 10847144912192706764806) (lf 13893214411) (lf 139104664330421) (lf 126458199326806))) (node (node (lf 11476787339) (lf 62125695688721) (lf 14832803989) (lf 3506479)) (node (lf 14161207443) (lf 1396146124410372118) (lf 1695903) (lf 3309941)) (node (lf 51129237069845) (lf 68723839311901) (lf 16175177933) (lf 138549069316126)) (node (lf 3288670247) (lf 15906513101) (lf 136905573990584) (lf 133056342933606))) (node (node (lf 25840603750411) (lf 132504104607917) (lf 53332287348821) (lf 3506497)) (node (lf 47830836371475) (lf 66524816023605) (lf 16242229475) (lf 95667175669776)) (node (lf 1302679) (lf 47834058006599) (lf 1657386792259289136) (lf 133053121708086)) (node (lf 8560118009301034123400) (lf 1712209) (lf 16980541676) (lf 8560118009301034123400))))) (node (node (node (node (lf 1138823) (lf 11745468587) (lf 62127843434513) (lf 3195139)) (node (lf 87420906365067) (lf 132504104607889) (lf 66526963769429) (lf 3260741)) (node (lf 118207768879251) (lf 66524279021593) (lf 1612345298024710182) (lf 117657408552976)) (node (lf 10671562897) (lf 12027736550504451858438) (lf 132506990739632) (lf 117660227125306))) (node (node (lf 10134610055) (lf 7315365933) (lf 8855446076609906966672) (lf 3424537)) (node (lf 7600842271574581174406) (lf 133603213615283) (lf 136904298930329) (lf 3277145)) (node (lf 10330573028832560988180) (lf 136902151184537) (lf 136905372803303) (lf 126454038577176)) (node (lf 1008911880251736208) (lf 14027399367) (lf 2007157) (lf 138551351017536))) (node (node (lf 5033271307) (lf 97318524477583) (lf 6241853525) (lf 3260709)) (node (lf 1812127763) (lf 12148170901) (lf 139103053717661) (lf 3342697)) (node (lf 32437673615371) (lf 12550815898) (lf 15906463915) (lf 100066161770526)) (node (lf 127005875314855) (lf 7315497035) (lf 2039929) (lf 1884262))) (node (node (lf 7453250302387237781643) (lf 62126769446929) (lf 1540279456911376406) (lf 3359031)) (node (lf 117108525703317) (lf 101167352135846) (lf 193520556802136) (lf 3449251)) (node (lf 14832345243) (lf 175926223011888) (lf 139104396091597) (lf 123156980039726)) (node (lf 7046897705) (lf 1504246261309063182) (lf 942139) (lf 138554572243056)))) (node (node (node (lf 1105927) (lf 102816082649227) (lf 53331750363153) (lf 3326211)) (node (lf 96216999387271) (lf 8855301943827497320592) (lf 136903762043093) (lf 3342667)) (node (lf 118209782161559) (lf 136901614297269) (lf 127008828350631) (lf 131951059927056)) (node (lf 10537345169) (lf 118210990497927) (lf 7852679219) (lf 131953878499386))) (node (node (lf 13355901063) (lf 15906218155) (lf 63227757764691) (lf 3326235)) (node (lf 10035389090457605750792) (lf 133602945163411) (lf 1810525) (lf 3440993)) (node (lf 14563877015) (lf 9150418326558640242840) (lf 136904835915945) (lf 100066027552796)) (node (lf 1482921) (lf 15638077641) (lf 136905641320661) (lf 126457662455886))) (node (node (lf 2885902347) (lf 96768768655502) (lf 14564368595) (lf 3309863)) (node (lf 5570453523) (lf 1098979476296319124) (lf 1135030266232471708) (lf 3285391)) (node (lf 102814874558603) (lf 35738222026781) (lf 15839346858) (lf 117658348077086)) (node (lf 127005338427527) (lf 6241755149) (lf 1693419988130136120) (lf 2064508))) (node (node (lf 112710479126669) (lf 106114751783081) (lf 14564384967) (lf 3211577)) (node (lf 1237015) (lf 1515577) (lf 15101305041) (lf 3219847)) (node (lf 1302559) (lf 696397) (lf 1135039063399170220) (lf 105565330604086)) (node (lf 15637749927) (lf 114912858300559) (lf 8389501021) (lf 15637749927)))) (node (node (node (lf 2617368583) (lf 837765199746654346) (lf 132505178595529) (lf 3514795)) (node (lf 113810124955787) (lf 63225610018867) (lf 136903762043081) (lf 3490127)) (node (lf 118209782145159) (lf 101717107875993) (lf 127558852591782) (lf 86871619387416)) (node (lf 15100780689) (lf 1035941177416278150) (lf 134706483716307) (lf 113262583201856))) (node (node (lf 84122371432583) (lf 1433647) (lf 133605092925651) (lf 3408159)) (node (lf 14026940557) (lf 1089973376486105234) (lf 53332555702301) (lf 3539297)) (node (lf 14563877001) (lf 33539064422427) (lf 132506789159081) (lf 117658213859356)) (node (lf 30239724216359) (lf 8560262142083443769480) (lf 134706483601589) (lf 138552290541646))) (node (node (lf 11476770955) (lf 35737416622121) (lf 14832836821) (lf 3359023)) (node (lf 14161191059) (lf 1396146674501828646) (lf 1843359) (lf 3482023)) (node (lf 837756402512576650) (lf 68723839311925) (lf 1639371844329504812) (lf 131951999451166)) (node (lf 1035923583082487942) (lf 15906480331) (lf 136905641107641) (lf 136354475212896))) (node (node (lf 25840603766799) (lf 132504104607919) (lf 14430036119) (lf 3375425)) (node (lf 47830836387863) (lf 66524816023607) (lf 1859683) (lf 83572547584016)) (node (lf 157232243326990) (lf 1745101) (lf 1657386792527921232) (lf 123157516910646)) (node (lf 12416524425) (lf 13893197967) (lf 14020088509751603462204) (lf 12416524425)))) (node (node (node (lf 9597689991) (lf 4094042157) (lf 132506252353737) (lf 3293453)) (node (lf 113811198697607) (lf 102816619602099) (lf 123709622493337) (lf 3359063)) (node (lf 7896026205551489900678) (lf 136902151184565) (lf 66528037642313) (lf 113259898847256)) (node (lf 15101075609) (lf 5436416071) (lf 134156727894226) (lf 126456722931776))) (node (node (lf 900812294115631238) (lf 1360113478899417102) (lf 133055135768722) (lf 3522847)) (node (lf 1204243) (lf 7852171315) (lf 123709890928797) (lf 3424615)) (node (lf 17044376608787) (lf 3959775259) (lf 1117020816129196200) (lf 133051376877596)) (node (lf 100617059377319) (lf 13893197963) (lf 1135043461982863540) (lf 131955757547606))) (node (node (lf 13624270987) (lf 62126769446957) (lf 16443416725) (lf 3522863)) (node (lf 12013756563) (lf 101717107957927) (lf 123159665295518) (lf 3342709)) (node (lf 51131384569883) (lf 95509714816837451367415836) (lf 16175177901) (lf 100067235512366)) (node (lf 3825541159) (lf 15906611405) (lf 136904768684216) (lf 136354877866086))) (node (node (lf 43432789794827) (lf 132503030833297) (lf 53332287348809) (lf 3522881)) (node (lf 30238650327047) (lf 66524279119897) (lf 1892455) (lf 100065222246416)) (node (lf 1302671) (lf 56630687899719) (lf 132507057856689) (lf 136351656640566)) (node (lf 1400875) (lf 53331750412365) (lf 16980541660) (lf 1400875))))) (node (node (node (node (lf 1204359) (lf 102815948431499) (lf 62128917192781) (lf 3227907)) (node (lf 96216999387275) (lf 7084346957107568115856) (lf 66526963769417) (lf 3293509)) (node (lf 100615985504407) (lf 94300641405253634983526424) (lf 128108608643271) (lf 1179664)) (node (lf 12953313433) (lf 127007486189767) (lf 132506990543024) (lf 1523770))) (node (node (lf 11208351879) (lf 7315234829) (lf 8855446076609906933904) (lf 3490073)) (node (lf 7600842271574514024582) (lf 133602810945683) (lf 136903761928345) (lf 3244381)) (node (lf 10330573028832560988168) (lf 136901614182553) (lf 132506789404873) (lf 131951596797976)) (node (lf 1008911880251703440) (lf 14564270279) (lf 68727597867123) (lf 117661569302606))) (node (node (lf 1812062219) (lf 792729753094504590) (lf 7852499029) (lf 3309861)) (node (lf 5570224147) (lf 16443154611) (lf 139103053652125) (lf 3244397)) (node (lf 10404224881745549475850) (lf 12550750362) (lf 15235375275) (lf 102265185058846)) (node (lf 127004935774343) (lf 6241787981) (lf 66527500640313) (lf 1966192))) (node (node (lf 9887797121270329483274) (lf 106114751783085) (lf 1540278906820018198) (lf 3424567)) (node (lf 117110136316053) (lf 101167352135830) (lf 193520556802128) (lf 3473785)) (node (lf 121506572230805) (lf 175926222979120) (lf 139104396091565) (lf 131953073193006)) (node (lf 11879653543) (lf 1504246261309030414) (lf 2072701) (lf 138554706460786)))) (node (node (node (lf 1006706695) (lf 12550791339) (lf 62128917192721) (lf 3350935)) (node (lf 113809185431687) (lf 8855301943827497287824) (lf 119311441764505) (lf 3359055)) (node (lf 100615985488019) (lf 106115288719529) (lf 127558852821190) (lf 136349106503696)) (node (lf 12953297049) (lf 127007486173319) (lf 64329148424243) (lf 133053390143546))) (node (node (lf 13356032135) (lf 15906250925) (lf 47834460741651) (lf 3391773)) (node (lf 9731956873) (lf 133603213598867) (lf 68725987057749) (lf 3473761)) (node (lf 12416393365) (lf 9150449853405299277976) (lf 128108608430249) (lf 102265050841116)) (node (lf 1482925) (lf 15638143177) (lf 136905641320629) (lf 131955220676686))) (node (node (lf 5033385995) (lf 96218677297294) (lf 14832804051) (lf 3326247)) (node (lf 10134659219) (lf 1499191) (lf 1135030266232406172) (lf 3375473)) (node (lf 102815008776339) (lf 68723839311931) (lf 129757540335786) (lf 1294366)) (node (lf 127005875298439) (lf 7315496973) (lf 1693419987324829752) (lf 126458870415456))) (node (node (lf 918828891648401546) (lf 97318524493969) (lf 14564384919) (lf 3391803)) (node (lf 17044108140563) (lf 35737953558581) (lf 1843421) (lf 3391869)) (node (lf 17044242358287) (lf 178126521466952) (lf 1974385) (lf 113261912113206)) (node (lf 12416589993) (lf 14027448519) (lf 8389500989) (lf 12416589993)))) (node (node (node (lf 2617434119) (lf 1417261) (lf 132505178595473) (lf 3547567)) (node (lf 113811198697611) (lf 32439284424723) (lf 119311441666201) (lf 3539279)) (node (lf 6715326495144419672198) (lf 136901614297257) (lf 127008761233574) (lf 100065759117336)) (node (lf 15101075613) (lf 1035945575462789254) (lf 134706483716275) (lf 117660629778496))) (node (node (lf 110512261111943) (lf 26941189316623) (lf 133604958691475) (lf 3440927)) (node (lf 11879456905) (lf 1482805) (lf 68725987057693) (lf 3309923)) (node (lf 14564139161) (lf 4094124075) (lf 136904835670185) (lf 1277980)) (node (lf 30239724199943) (lf 1663051) (lf 139104933028053) (lf 1753174))) (node (node (lf 13624254603) (lf 35737416622097) (lf 16443449557) (lf 3440943)) (node (lf 10403111059) (lf 1396146674501828630) (lf 1761487) (lf 3506545)) (node (lf 1286173) (lf 35738221912093) (lf 1639378441399271468) (lf 133051511095326)) (node (lf 1035927981128999046) (lf 13758980237) (lf 136905574121688) (lf 138553498501216))) (node (node (lf 43432789811215) (lf 132503030849681) (lf 972895731106496662) (lf 3440961)) (node (lf 47832447000599) (lf 66524279136281) (lf 23757471843) (lf 85771570872336)) (node (lf 10671579279) (lf 14228750536) (lf 1657386792527921200) (lf 126456051843126)) (node (lf 15637881001) (lf 13893165199) (lf 139104664527069) (lf 15637881001)))) (node (node (node (lf 10134560903) (lf 3288702989) (lf 132505178546321) (lf 3457297)) (node (lf 6420178585566483398790) (lf 100617462112403) (lf 136903762026649) (lf 3424599)) (node (lf 7896026205551422750854) (lf 136901614280857) (lf 66528037642281) (lf 117657945423896)) (node (lf 15101075601) (lf 5973286983) (lf 134156727894194) (lf 131954281152576))) (node (node (lf 900812294652559497) (lf 1360113478899384334) (lf 1744981) (lf 3178789)) (node (lf 1543675923) (lf 4094107701) (lf 139103322218701) (lf 3506535)) (node (lf 17044376608779) (lf 11584825526706189451290) (lf 1117024664621220008) (lf 136349911810076)) (node (lf 96218610196615) (lf 113263389532298) (lf 1117027414004367540) (lf 136353804124246))) (node (node (lf 11476885643) (lf 62125695672337) (lf 1761367) (lf 3277107)) (node (lf 14161240211) (lf 101717107957911) (lf 1843297) (lf 3252619)) (node (lf 10478164998020038606868) (lf 1581121) (lf 16980484301) (lf 105564793733166)) (node (lf 3825606697) (lf 15906480269) (lf 1121530463204868280) (lf 138553901154406))) (node (node (lf 25840603750407) (lf 106114751733905) (lf 66526963769431) (lf 3547567)) (node (lf 47830836371463) (lf 35737953443865) (lf 1612345848116297798) (lf 102264245534736)) (node (lf 10671579279) (lf 56630687948871) (lf 132507057660081) (lf 138550679928886)) (node (lf 32438747488267) (lf 53331750412361) (lf 16980476124) (lf 32438747488267))))) (node (node (node (node (lf 1204363) (lf 12550774955) (lf 53331750395921) (lf 3285391)) (node (lf 113809185431691) (lf 8855301943827497320616) (lf 66526963769369) (lf 3342661)) (node (lf 100615582834823) (lf 106115288719541) (lf 128108608643239) (lf 123154966773776)) (node (lf 12953313425) (lf 113812943986823) (lf 132506722107568) (lf 123157785346106))) (node (node (lf 13355835527) (lf 11879686315) (lf 8855446076609772716176) (lf 3522841)) (node (lf 1187857) (lf 102816619585683) (lf 8265118743802991411352) (lf 3318163)) (node (lf 10268893333) (lf 7084382990303170461848) (lf 132506789404841) (lf 136349643374616)) (node (lf 160532187676712) (lf 15638012103) (lf 13724936101522781667380) (lf 1687630))) (node (node (lf 2885804043) (lf 96768768688294) (lf 6241820693) (lf 3326245)) (node (lf 3422773267) (lf 16443187381) (lf 1135030266232471756) (lf 3309933)) (node (lf 102815008792731) (lf 102816283967642) (lf 15839543498) (lf 105563719991326)) (node (lf 100617059360903) (lf 7315529805) (lf 1693419988130267224) (lf 1982578))) (node (node (lf 9887797121271134789642) (lf 97318524526737) (lf 14564384979) (lf 3506487)) (node (lf 954862087250813074) (lf 101167352037526) (lf 193520556769360) (lf 3539321)) (node (lf 14832345237) (lf 12953526449) (lf 132507057627309) (lf 138550143057966)) (node (lf 12416524455) (lf 1504245711217672206) (lf 8389566557) (lf 138555109113976)))) (node (node (node (lf 4764803079) (lf 11745452171) (lf 132505178595533) (lf 3449251)) (node (lf 113811198713999) (lf 8855301943827363070096) (lf 123709622509769) (lf 3440975)) (node (lf 118209782145171) (lf 106115288719513) (lf 127558852821158) (lf 138548129792016)) (node (lf 15100780697) (lf 127008023044231) (lf 7718330419) (lf 136351925076026))) (node (node (lf 7305658333200028598407) (lf 15906218125) (lf 63227757748243) (lf 3522845)) (node (lf 11879456911) (lf 837769598330101906) (lf 53332555767837) (lf 3490145)) (node (lf 14563877013) (lf 1531963) (lf 136905372803273) (lf 105563585773596)) (node (lf 12081004712) (lf 14564270217) (lf 139104664576213) (lf 133054732320846))) (node (node (lf 5033517067) (lf 1450033) (lf 16443416787) (lf 3162411)) (node (lf 10403094675) (lf 31339772698647) (lf 1843415) (lf 3441009)) (node (lf 102815008776331) (lf 68723570860061) (lf 15168258218) (lf 123155906297886)) (node (lf 819750800968704134) (lf 14027432139) (lf 136905641238745) (lf 131956428636256))) (node (node (lf 1171471) (lf 132503030849705) (lf 14430134471) (lf 3277117)) (node (lf 17044108140551) (lf 35737953558569) (lf 1843417) (lf 3416479)) (node (lf 157232243359766) (lf 1679561) (lf 62129722499121) (lf 117659958689846)) (node (lf 11879653513) (lf 14027448463) (lf 8389369917) (lf 11879653513)))) (node (node (node (lf 4764917767) (lf 4094009387) (lf 132506252353741) (lf 3383707)) (node (lf 96217938911367) (lf 63225610002451) (lf 136903762043033) (lf 3162451)) (node (lf 7895918115861830975622) (lf 136901614297241) (lf 1908841) (lf 102264782405656)) (node (lf 12953264273) (lf 1035945575865442438) (lf 134706483585203) (lf 1572928))) (node (node (lf 92919001391241) (lf 11142049619144025096206) (lf 133605092909203) (lf 3473695)) (node (lf 14027202705) (lf 3825639475) (lf 12839492372788570325020) (lf 3342691)) (node (lf 7969822186296669536392) (lf 4094124059) (lf 1117024664621465768) (lf 123155772080156)) (node (lf 56628540203047) (lf 181424519471114) (lf 139104933028021) (lf 123159664394326))) (node (node (lf 10403045515) (lf 62126769446959) (lf 16443482325) (lf 3457327)) (node (lf 12013723795) (lf 1396146674501730326) (lf 1761439) (lf 3539313)) (node (lf 33537051025429) (lf 68723839311917) (lf 16980517101) (lf 136350046027806)) (node (lf 1384489) (lf 14832771277) (lf 136905574121656) (lf 131956831289446))) (node (node (lf 43433863553039) (lf 106114751766673) (lf 1777753) (lf 3473729)) (node (lf 30238650327059) (lf 35737953542169) (lf 16309346531) (lf 86871082516496)) (node (lf 1302683) (lf 1630279) (lf 1657386792527724592) (lf 131953610063926)) (node (lf 15637749897) (lf 936862535504150670) (lf 139104597410012) (lf 15637749897)))) (node (node (node (lf 11208302727) (lf 7315267629) (lf 8855446076609906966728) (lf 3490065)) (node (lf 7600770206283894702214) (lf 133602945179827) (lf 136904298930377) (lf 3490135)) (node (lf 1253401) (lf 106115288604825) (lf 13282160193960348811304) (lf 1245208)) (node (lf 1008893188419813520) (lf 7047159881) (lf 134156727763122) (lf 133053792796736))) (node (node (lf 1138699) (lf 1360112928808026126) (lf 5973385299) (lf 3195173)) (node (lf 1812111379) (lf 7852204085) (lf 123709890863261) (lf 3539303)) (node (lf 32437673631771) (lf 102816351084699) (lf 15906660555) (lf 138548935098396)) (node (lf 127005338443943) (lf 1679437) (lf 1135041812513849524) (lf 138552827412566))) (node (node (lf 13624369291) (lf 35737416572945) (lf 1540279456911474758) (lf 3309875)) (node (lf 14161436819) (lf 100617327796375) (lf 53332555800657) (lf 3375481)) (node (lf 10478164998020038606860) (lf 35738222010417) (lf 16980484269) (lf 113261375242286)) (node (lf 7046832169) (lf 1695823) (lf 1024115) (lf 133057014022256))) (node (node (lf 43432789794823) (lf 132504104607913) (lf 53332287348761) (lf 3178821)) (node (lf 47832447049751) (lf 66524816023593) (lf 1612345848116297766) (lf 105562780467216)) (node (lf 10671595673) (lf 56630151012359) (lf 132506789224625) (lf 105565599039546)) (node (lf 1342104577746755594) (lf 62128917192783) (lf 3162371) (lf 1342104577746755594))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fa638382590ec5 0x1d7612c82630eb9 0x1d7437c82570dfd 0x1d761ff83e08df3) (w 0x1ae23f5c3a906e9 0x1bc431847ed8de2 0x5bc3f8c6730fdf 0x1fd637186548fe7)) (q (w 0x14643e947f78d76 0x1bc433947f98f9a 0x1f3c24387248ff7 0x16404e47fd8fc2) (w 0x200606a83428fff 0x19e2401c6150cf5 0x201631c83650c26 0x1b82403c1390685))) (q (q (w 0x202e33a88098dc6 0x1b3a406c3650b92 0x15e4407c6e10dc6 0x204e27b850c9023) (w 0x194a40ac49506e9 0x1b8c35548178de2 0x139c370c6e11033 0x171a40ec5cb1037)) (q (w 0x1fbc354481f8a32 0x139c411c1731043 0x209e37886de904b 0x1b7a414c82109cd) (w 0x1a9c322482b8fda 0x20b61b681a70d0a 0xba4417c1e705c9 0x20ce414816e9063)))) (q (q (q (w 0x198a3fdc7fb0ca5 0x7ac29e4827904e 0x20de1e787ea906b 0x18ea41cc6f10d99) (w 0x20ee0b8863b8c2a 0x155432086dd0d89 0x1ac430f483d834e 0x20fe106824c8c3f)) (q (w 0x4e4420c1fb0689 0x194c421c1710476 0x207a329c6170c62 0x1464131840d1022) (w 0x41c0e382e69023 0x211e2c98546908b 0xd12424c8170d99 0xaa41a0484b8272))) (q (q (w 0x213e12b8364909b 0x214632b86d30c6d 0x214e1b0834b0e69 0x1ed242ac40d09cd) (w 0x15e242bc4e708fa 0x1b341b284e70b8a 0x222e2c6730d52 0xbcc1694859855a)) (q (w 0x217616385c090b7 0x217e016838903a5 0x15d235cc8390d71 0xdd2407c5cd101e) (w 0x21861d18393081e 0x156c124805b0a95 0x5c2431c20304d2 0x201c0b8486590a2))))) (q (q (q (q (w 0x219e32b86110c6e 0xaba434c0f102e5 0x8ac2fc486b8582 0x21be32a823c90db) (w 0x8f2438c5570b01 0x18dc439c6110cae 0x125c2ed487582e6 0x21e62d4859e90ef)) (q (w 0x21ee1b187f102e5 0x1aba43ec319035d 0x220633c887f8d62 0x22161b1888389ca) (w 0x1a4a443c6d30d21 0x222632c86938d62 0x1392445c60f0cc9 0x1bbc336488d9042))) (q (q (w 0x5240a580088cdb 0xdd2448c785111f 0x21f2449c4bd0972 0x123440a4895863e) (w 0x20560e48246891b 0x1e9a44bc88106c5 0x195a049c0090126 0x21cc33b46578c22)) (q (w 0x226617582d690e7 0x172a331c6f10cc5 0x198c339489b9016 0x199a44fc2d7113b) (w 0x18e416b88a18c26 0x2296371869c9147 0x22a623188a78c6a 0x1b7c34dc6f10d35)))) (q (q (q (w 0x15e441c86309157 0x20e644586348c63 0x19ec2bc86150dad 0x18e445082d88cf7) (w 0x185630a865a915b 0xf9423188a50d1d 0x1dbc17987bc8cb7 0x724174468f8f2a)) (q (w 0x22c634d86a8915f 0x18e2376c6ef0dd9 0x7ac0d746138c26 0x19ac375863e8c73) (w 0x181c32e466b834e 0xdb2303c6430532 0x1834323465d8cfe 0x15c126460d834e))) (q (q (w 0x36c16d80090c8f 0x22ce10083450682 0x176245ac68d07c9 0x89c1a048b78b52) (w 0x16b431c48b986d2 0xd0231cc5d90bb6 0x1aa245dc34300ba 0x22fe11e88bd902e)) (q (w 0x53c460c14d0011 0x231610682469187 0x152a30bc6171169 0x185c35448b5841a) (w 0x9cc1b4461789ca 0x23262d4859c918f 0x1522465c2910685 0x21cc1b148cd89ee)))))) (q (q (q (q (q (w 0x1a36378868c919f 0x148c3f146f18d52 0x16a42ea48d18fba 0x2356443863691a7) (w 0x1ee63dd85230f71 0x235e0df85270a25 0x5ca332c7f50cc9 0x196c3a447f59152)) (q (w 0xaa43a2465b8e96 0x1d642ef85e10eaa 0xd341a5873e91b3 0x1cec1a5878c91b7) (w 0x201640281728e77 0x1a4423183e50f49 0x18dc30786110d3a 0x183e32d81730c6a))) (q (q (w 0xd12182c66b0609 0x3a2323c20b0c8e 0x596067845902ca 0x92222cc2c301d1) (w 0x161a32dc0950416 0xeac29d466b90c2 0xd02430c5850b06 0xa9c17248dd8536)) (q (w 0xeb42c348df8202 0x184436848e18752 0x239602f854a91c7 0x109a473c3d90ad5) (w 0xcaa474c37106e6 0xd92475c1a9035a 0x21242ba48ed84aa 0x23c60f6828491df)))) (q (q (q (w 0x23ce3b881b70f85 0x7ec47ac2910681 0x23e6160834291ef 0x8fa47dc2010491) (w 0x1ba42ff46658cca 0x69c000863d11fb 0x240628b85c891ff 0x1d32481c4870b95)) (q (w 0x1fec1b1490582ea 0x17fc00049078476 0x209c2e645ff8c02 0xbcc393460185ae) (w 0x9fc1b4482785e2 0x242e20983749213 0x240a486c2f50b95 0x6dc281490385ea))) (q (q (w 0x17402f854e921f 0x16141d584209223 0x16c2a749138b06 0x227442d491580b2) (w 0xbcc1b2491786ca 0x103412c85789233 0x24762ab85489237 0x1322308c6110ced)) (q (w 0x834124491f88ae 0x184630886d09243 0x168c2fd492386ca 0x249e2068578924b) (w 0x8ea494c5570bed 0x23bc11d492b80de 0x24b622a85bc91df 0xd84497c89d05a9))))) (q (q (q (q (w 0x24ce16285fa9263 0x17e249ac1e50491 0x24e62a889378b46 0x8ea49dc5510bf9) (w 0x115c2fe48499092 0x1a5e3748696927b 0x15da49fc5170b99 0x9543854941849e)) (q (w 0x8cc12b87658eca 0x1d9637c87649287 0x14324a2c2f50f41 0x1b8c35d4947870a) (w 0xd3e1a7872e8d77 0x16042c281f10a75 0x127e24f83749293 0x172a4a5c1a90659))) (q (q (w 0x6a4145494d8902 0x145c2ed428b851a 0x17640fa8538851b 0x21242bb494f8baa) (w 0x254632b823a9093 0x254e17281e703a5 0x23f433f495585d2 0xdd233fc36d0002)) (q (w 0x13cc2ce48fd8836 0x256615482e892af 0x17da4adc2a90691 0xe41ba495d88aa) (w 0x225e44b84e28073 0x132e26583730999 0xd0a266c6b10da9 0x115c2cd46d58552)))) (q (q (q (w 0x258623f84e292bf 0x258e29a84930ba9 0x25962ea81f50bb1 0x1bea4b3c89d06c9) (w 0x69a3adc75b00e6 0xaec2c586078c0e 0x5bc453846092d3 0x25b641084e292d7)) (q (w 0x3cc0b7496f82de 0x25ce15485a092e3 0x166a4bac29d05c9 0x20e40b9497789ee) (w 0xd824bdc2d512f3 0x165c2de497d86b2 0x226c1b0497f858a 0x260613f85829137))) (q (q (w 0x139a4c1c5230b0d 0xdd2458c4631162 0x127a24dc4a10936 0x105c47e449f8932) (w 0x12861628340882f 0x1004414c82902e1 0x4fc0b748fd80ea 0x121c40d85cc930b)) (q (w 0x11fc454481b8a32 0x9324c3c97101e6 0x13343574935926a 0x1abe154859c899b) (w 0x228616a88a10d3d 0x138a41cc83905a9 0x5ca34ec69d1032 0x15ca40cc461114e))))))) (q (q (q (q (q (q (w 0x22a40b7498987fe 0x8444ad48a981fe 0x2636293850e9317 0xff4273498f8386) (w 0x264e0f281d29323 0xb9a4cac5410681 0x15ca4cbc1c10626 0xdb24ccc4e3099a)) (q (w 0x266e1fd86878d0e 0x26324cec13902dd 0x7160d7856b038a 0x132a4c6c4f30a9d) (w 0x3fc0b9499f831a 0x268e07a88b09343 0x216234fc6b10d3d 0x200c4be49a58422))) (q (q (w 0x19f433449a78d66 0x269e4d384e28cd3 0xb624d4c8211339 0xffc27249ab8cd2) (w 0x26be23b84e2935b 0xfda4d8c3ff0aed 0x74a4d9c4d5072a 0xb8c17289b58052)) (q (w 0xb940d589b4936f 0x103427249b585c6 0x1b4c35684e69373 0x5ba368c5730da2) (w 0x146427e49bb81fe 0x26fe0f682e6937b 0x270635588a508c1 0x176a4e1c0d905c9)))) (q (q (q (w 0x2716295850f03ce 0x16724e3c1c30a1d 0xdb24e4c5ad053e 0xb41c846818d02) (w 0x273628689cb8a1e 0x14524e7c38d0a29 0x175241ac50d106a 0x16a42fb49d18a46)) (q (w 0x27560f5853893a7 0x275e2d6829f0b3d 0xdb24ecc5a90bf1 0xb142e046858d0a) (w 0x171a4edc59b0b42 0x13bc2ec49dd8dc2 0x1b4c31b817093bf 0x1d41f286918d22))) (q (q (w 0x278e25584e493c3 0x206a4f2c0ff05a9 0x1841de49e78602 0x17da4f4c5490a8e) (w 0xdf43ae49eb9126 0x27b61fc84e68ebb 0xd224f7c5230b01 0xc0444d49f18272)) (q (w 0x27d603a817093e7 0xb8a4fbc2f106c9 0x17624fcc2e50052 0x34422c49fb8622) (w 0x1d961ae876488b3 0x268a4cbc107132d 0x182400049a388fe 0x182e30580008c13))))) (q (q (q (q (w 0x2301c6030001 0x18f40d340018c0a 0x18f631f81a68c0b 0x69a31fc641034d) (w 0x19140d346418c86 0xdb6341836c834f 0x188a316c6ef0c59 0x1b4c30e46238dc6)) (q (w 0x189635886248c3b 0x189a310c67d0c41 0x19f431746278cfa 0x190e374864e8c5f) (w 0x18f2301c6eb0c05 0x1b74000463d8dd6 0x18fe36e863e8003 0x1862322c6dd0d01))) (q (q (w 0x1b2c32046198d96 0xdb6365836c8c83 0x182230dc6a70c35 0x1a9c34246098d4e) (w 0x18ae338862a8c9f 0x1982326c6710c99 0x19c430546618ce2 0x19c6227897e8c17)) (q (w 0x21aa33ec05d11c9 0x9c1c9468185ba 0x1a161a583608d07 0x1a9e21c80df0b39) (w 0x15da358c3db0b09 0x197a365c3630c22 0x22ac23046d38c12 0x19a416a46dd8b96)))) (q (q (q (w 0x1ba6226895e8dc7 0x1bae2ce844f0b41 0x182a377c1470685 0x22ae0b980fd01f2) (w 0x27424afc3570c19 0x434004497f8b56 0x238c2bb49fd8222 0x280606c843893ff)) (q (w 0x173235bc60b0d6d 0x145c405c3651016 0x280e2c28581049e 0x1282502c60b0d31) (w 0x1a441f14a0783f6 0x255e14889568d23 0x2826155810d05c9 0x25aa505c1e505c5))) (q (q (w 0x12644bf4a0d81e6 0x1b7607a86dc92ff 0x15aa4a0c5511281 0x1182507c54f0456) (w 0x940044a1181ea 0x1b7617a86dc9427 0x285624080f31031 0x1b1a50bc9250b95)) (q (w 0x147a2a9c5530c9e 0xea28fc63d0d82 0x25f231ec1370386 0x4e44dd46c185d6) (w 0x19ee33d83649433 0x151a465c1391195 0x21fc2734a1b87a2 0x17f250fc679143b)))))) (q (q (q (q (q (w 0x13141ba4a218956 0x77441e4a238986 0x17342bc821f057e 0x77640f85191332) (w 0x143241ec45312b9 0xd0a4aec3890a4a 0x13dc4ae4a25858a 0xe9c1d1858092bb)) (q (w 0x16141d58582944f 0x28ae1ab81a69453 0x151a516c4f713b5 0xafc2d34a2f89ee) (w 0x10cc2cd42bf8b9a 0xafc2e34a318b5e 0x28ce1c48512857f 0x182a51ac5b10b39))) (q (q (w 0xf941f080490022 0x118c06284308023 0x4434c4a3788be 0x117c23180c50862) (w 0x191435284b6818b 0xf8402483b6896f 0xffc273404987ca 0x191630686c287c3)) (q (w 0x1a961b0888109c5 0x4602480110d15 0xd82024c3b507c5 0xe9c28746c38bd2) (w 0x18ec0b74a398a2a 0x27064e084e29477 0x26d251ec5570bf9 0x225a42ec5c110ba)))) (q (q (q (w 0x12d427149b58696 0x1b0e36185ca947f 0x211e2ab88471251 0x13dc51783d113d1) (w 0x290e446816e9483 0x29161d483ad10e1 0x291e2d882a30b39 0xd12524c5930bf1)) (q (w 0x29361088a4b8296 0x117a524ca4913d1 0x81c1a24a4f86fa 0x294e2b185fc94a3) (w 0xda252ac2a905c5 0xb40e74a578622 0x151a52cc50f0a1a 0x14bc1ba4a5b8ab2))) (q (q (w 0x124c245837494bb 0x2986294850c94bf 0x298e28683a51399 0x2996252849d06e9) (w 0x1fae22983d70fd5 0x17f2533c5590b01 0x15741ba4a698abe 0x29b619185da94d7)) (q (w 0x175a537c34d06c1 0x17ea538c5b70616 0x36c1584a738b6e 0xba253ac341068a) (w 0xfe44c14a77854e 0x113c284847494f3 0x42c2ed85d905ce 0xc2c2ec4a7b862e))))) (q (q (q (q (w 0x29fe14d834294fb 0x2a0629583150bb5 0x14c42c181ed0bb5 0x145c4384a838aae) (w 0x2a1e235850c950b 0x1612533c41714cd 0x16b453e4a8987f2 0x2a2e103834094fb)) (q (w 0x271452c4a8d8552 0x2a46078816e951f 0x2a4e2d682a30b3d 0xd8254ac55d0bf1) (w 0x15942fc4a9786a6 0x2a6e2ab85f89533 0x1a9c2cd4a9d8b52 0x2a7e15489b68d4f))) (q (q (w 0x14e2550c2c10681 0x15641ba4aa383e2 0x2a9e1dc8374954b 0x17e2554c22b0425) (w 0x9ec2c24aab8abe 0x3fc44c4aad8ab6 0x284623f8a109133 0x2a3e2ed8317151d)) (q (w 0xe540158021026d 0x2abe2668576872b 0x15742fe4ab189ca 0x296a55ac3751567) (w 0x10447f4a5b8772 0x1b842714041843a 0x1b861b884c8843b 0x144a55bc13902e1)))) (q (q (q (w 0x16ac2cd4ab98a2e 0x242a55ec4331577 0x20f41ba440f881e 0x161a41ec557148a) (w 0x14944a3490b83da 0x29161568348928f 0x167a55fca4d10b1 0xddc2314ac1854a)) (q (w 0x13dc2918a8e9587 0x2b1632786d8951f 0x144a563caab035d 0x139a564c1cd071a) (w 0xc942ed49dd93ba 0xe145304acb8a56 0x2b360f281ce94c3 0x2154567c4cd0af1))) (q (q (w 0x169444d4ad1881a 0x2b5642c834295a7 0x2ad256bc0f302e5 0x16dc2ec4ab59126) (w 0x2b6e2db85d695b3 0x17ea56ec0f112f5 0x16c42fc4adf8b62 0x2b8e22a85be95c3)) (q (w 0x2abc42a4ae58bae 0x2b3c2734ae7881a 0x2bae28b857895d3 0x20d2576c5950a99) (w 0x190c0ff4aef89ee 0x8441a246058c0a 0x2bc6107854a8c87 0x225a579c4b5134d)))))))) (q (q (q (q (q (q (q (w 0x1dea57ac359096a 0x1acc2724af78602 0x2bee106834895f3 0x2257ec34b06c5) (w 0x13dc2a74aff80ba 0x2c0e43f88549603 0x1a92582c2110691 0x8ea583c4870602)) (q (w 0x50c3054b098ff6 0xbe454b4b0b8282 0x12fc25d8374952f 0x94412981a68977) (w 0x941218acc897f 0x1154225859a959b 0x2c3e045824a961b 0x2c32588c20d0689))) (q (q (w 0x9a41244b1389ee 0x2c5e2258438962b 0x2c6649a81d50499 0x127a3fac0f30fe9) (w 0x143a24cc49914ce 0xa8c1a04a67837e 0x15241e983bc9637 0x2b1415f4b1d8a9e)) (q (w 0x2b161568342857f 0x202e12b85191015 0x283a58fc1eb03a9 0x91a507ca2f09ee) (w 0x36c1a04b21837e 0x17842d34b23868a 0xaec32f86d90532 0x1e1c15487d08cbf)))) (q (q (q (w 0x8f236cc5e10bbe 0x1aec27f47d18362 0x2c9e16282b0964b 0x13fa594c5510aed) (w 0x6c430046b98d72 0x2cae28685150a2e 0x2cb60d4826910c1 0x7ec597c6150475)) (q (w 0x2cce1e784209663 0xd9259ac2df0691 0x35c004489f913e 0x166c16282ae966f) (w 0x20242e44b398b42 0x2cf610b88fe9677 0xb9a12ec25d034d 0x8ac2c14b3f8392))) (q (q (w 0x227e178889e9683 0x143428a81eb039d 0x1f1420a87049687 0x2d0a5a2c25704aa) (w 0xe3c28a4b478712 0x153c55485469693 0x2d2e1bb85029553 0x17e45a6c3db0991)) (q (w 0x96437e4b4f8bf6 0x2d4e12b889e96a3 0x17e25aac6150471 0x95c4fb4b57858a) (w 0x2d663fd823893ef 0xb4a5adc27906d1 0x14525aec6730cc6 0x2cda5afc025004e))))) (q (q (q (q (w 0x44617382e30222 0x17f25b0c1b70f99 0x23845524b638ad2 0x2d9628481d2954b) (w 0x192630186490371 0x16a454a8a5f0d4d 0xb045634a95961a 0x167454a85d912ca)) (q (w 0xf4c2a74a958b52 0x17843d943d38a92 0x2da620189e096cf 0x23ba5b5c4670d4d) (w 0x20437b48ef84ae 0x1cc3804b6d80ee 0x2daa5b6cb6d0e92 0xf925b5c59b161a))) (q (q (w 0x100c2bc4b6f86fa 0x1b461ff86d096e3 0x1fd25b0cb610ee5 0x3fc23047f586fa) (w 0x2dd62ad854896e7 0x1ddc3dc89bb0ea5 0x19dc3f788e30aea 0x145c3b283650ce6)) (q (w 0x28323dcc2eb0f2e 0x1c7c3a687b508fe 0x2e43dc83230f82 0x13641248515003e) (w 0x2d7c26883e9071a 0x4e402f8009077a 0x15442a78429068a 0x13ec2a4822d045e)))) (q (q (q (w 0xdd455e8b75129e 0xb040d7820707a6 0x37c2ec886b12ca 0x166c5b585d50b3a) (w 0x2dde07f897a8f73 0xd1426a805f0779 0x153c3dc83710d4e 0x6bc435820707a6)) (q (w 0x2dac4b285d90582 0x1ee62ce859b01be 0x1e4a435c3ff07c5 0x15cc2ba83ff04ae) (w 0x1e4c040874696d7 0x9ac13281ae96f3 0x15c591800896f7 0x2df61248247004a))) (q (q (w 0x92412380571425 0x2dfe0a783449427 0x8045becb7d0689 0x16f25c1c1af1703) (w 0x17f45c2c5f908ae 0x71c08382e8970f 0x24404b80089713 0x87610e85ca9717)) (q (w 0x79c16082db0651 0x2e3e1c6802e971b 0x14525c8ca390721 0x13dc2874b9389ee) (w 0x7b40f38246972b 0x157c5c28a68972f 0x2e662268438970b 0x2cb249ec93d0b79)))))) (q (q (q (q (q (w 0x157c2a44b9b8aca 0xd125cfc203173b 0x24f42dd4ba18402 0x100420687ac8b77) (w 0x2e8e2ad8860927b 0x2e963e484870e3d 0x206a5d3c4170b0d 0x155c2c14ba9881a)) (q (w 0x2eb60ba83449757 0x1f2a5d7c2050689 0x2c725d8c735096a 0x8342a74bb3841a) (w 0x2ede5d887c0976b 0x167a5dcc20d172d 0x10e2562cac501ba 0x121c5734bbb899e))) (q (q (w 0x2d7c0e5824a977b 0x2c3e0de8b0e977f 0x9b40de808b0489 0x8ec0fd854a848b) (w 0x92a5e0c74100ee 0x2cdc5e1c0230052 0x2f1e17382e3178b 0x288c1eb88930991)) (q (w 0x17f44368bc988ae 0x81c3a24bcb8456 0x80c5ba4bcd8bc2 0x17641d689d4979f) (w 0xdbc21249d58bae 0xdcc21044238846 0x128402e8342884b 0x8b41234bd1858a)))) (q (q (q (w 0x14642ba4bd38456 0x13e25ebc25717ab 0x24ec2bb4bd98b2a 0x139c35688e31277) (w 0xe84007803097b7 0x100405584e707ca 0x2f761eb84c88063 0x2f262fc8bc90bf9)) (q (w 0x2f025efc5230b05 0x1aa430a868d0092 0x1d045b684e50d66 0x1d3c1fc824f04d2) (w 0x1bdc20987490836 0x17f42558a29083a 0x178c3aa40498aca 0x15940248bc88837))) (q (q (w 0x1d062db85f88093 0x1fac4384bc18aae 0xda25f0c5311506 0x2f8451e4be38642) (w 0x2f9623682e697c3 0x2f065e08be1035d 0x204a5f0c41d06e9 0x10e21d2c3ad074a)) (q (w 0x8f25f3c391000a 0xd141574be99112 0x2fb62f0875897d7 0x2a5236ec4810db9) (w 0x14941ba4bef89ee 0x1242c24bf18ab2 0x2fce18885da8093 0x2fd623e84810e41))))) (q (q (q (q (w 0x2fd4393847f0fa5 0x1edc243871c97ef 0x165c06f82b297f3 0x2fe43de4bfb858a) (w 0x9941b44bf797ee 0x2ffe02c824697fb 0xb9c17180d70565 0x2ffe5ff824a9803)) (q (w 0x6ba601c3dd00d9 0x2a92602c27f04f2 0x2a962ed85d708aa 0x301e0f881eb0495) (w 0xd0a604c63b02e5 0x1282605c14d0542 0x12ac49d4c0d841a 0x30461a58884981f))) (q (q (w 0x2fe2609c373094d 0x162c32f4bf597ea 0x2e160d68b848cbf 0x28a53dc48b14f5) (w 0x46a050c0a10006 0x2b12051c119000a 0x17042ce4119855a 0x155c3bb411b8dd6)) (q (w 0x204c27b89ca958b 0x2fe647583689397 0x30560168509163d 0xb9260bc30706d1) (w 0xdf42804c198616 0x307608689749837 0x108260fc3cf0779 0xc1c0d74c139826)))) (q (q (q (w 0x202449f4c21861a 0xacc00281d2927f 0x308e01182e68567 0xba2612c1c913a9) (w 0xb9a086c10d0556 0x28e429e4c25984a 0x1ba43534c278a1e 0x151c03082129853)) (q (w 0x89c1094c2b8a92 0x30b64668a2f00c2 0x39a290c6450a41 0x61c144464588b6) (w 0x1c1c20187a8985f 0x30ce04a80089863 0x30d62a483d30ad5 0x2ea261bc26b035d))) (q (q (w 0x2e4428a4c3985f6 0x30ee27c85489723 0x12261ec20d16f9 0x3540a840498aca) (w 0x310608582e4987f 0x2f72621c5410b05 0x17f25eec5850b5e 0x16ec54c4c458aca)) (q (w 0x8ac1a04c478aca 0x312e0ce82889893 0x2a7e54f81e514a9 0x19ba626c29b035d) (w 0x9ac1b446418c82 0x542627c3210cdf 0x3146591834500be 0x2aba629c5190b91))))))) (q (q (q (q (q (q (w 0x4ec3054aaf881a 0x22c1264c55827a 0x9dc13e8c4c98af 0xb9406a834898b3) (w 0x317601582e698b7 0xaa452a802905c9 0x70462682e498bf 0x138c3a74c618052)) (q (w 0x81c4268b8498c7 0x16d422985d898cb 0x308e0128c2298cf 0xeae1d583a90bb5) (w 0x16fa1c3c38707ed 0x316a634c2a90536 0xa9c1a04c5b854e 0x30d4116854898d7))) (q (q (w 0x31be12c86f698db 0x308c1718c071899 0x43c1724c71838e 0x31d60e482e298e7) (w 0xb9417381c31899 0x31e60e18b9098ef 0xb9a572cae517e5 0x9ac5904c7b8226)) (q (w 0x3161be80c498fb 0x176a4d7c9af0bb5 0x31f2571c5d715c6 0x3d43004c7d841a) (w 0x6ba300c2f50902 0x176263fc30b062a 0x11e44164c81864e 0xf2c11081e10742)))) (q (q (q (w 0xd8c1b284e709ca 0x19cc35480a90156 0x78631b87ef0c3a 0x88618981bb05cd) (w 0x1e9a1d0c2011645 0x158c210482d89aa 0x1db2641c5830b0e 0x175a642c7ab036e)) (q (w 0x8f2643c5f90af6 0x4fc39a47f78fee 0xda2645c1711913 0x16dc0d74c87990e) (w 0xda413c8909190e 0x32362d485d6990f 0x321c190831b035d 0x3fc078871c991f))) (q (q (w 0x17e42e88baa8e3b 0x155c6478279190e 0x1d140798782991f 0x3cc3b747838e2e) (w 0x8ea38ec71d0e2a 0x6dc43a48bd917a 0x1e243a280f100e6 0xf8a38bc7170dfa)) (q (w 0x1f6a444c23b1112 0x208a648c77b036e 0x324e4d688238102 0xf9e1be808107cd) (w 0x2cf264ac0ff05ad 0x11e11e8239008e 0x248e12b892317ad 0x216c27f85a312ad))))) (q (q (q (q (w 0x202444586bb0b92 0x325e180880a92af 0x8e25cec2071739 0x95c1b14c9983f6) (w 0x327617883609937 0x15aa64fcc6105cd 0xc441714ca187ba 0x2f4440080089947)) (q (w 0xb1c17182e50052 0x2040b94ca5858a 0x9540398804994f 0x32ae0bb83429953) (w 0x1e72330c6610db5 0xa1a36dc9430df2 0x1c15746f983da 0xd0416d82469287))) (q (q (w 0x32be154859e995b 0x24be178892f13ed 0x5ba4a5c1ad1295 0x6f41254cb18fde) (w 0x32d6256864e9967 0x6ba4afc35312bd 0x1a1a65bc26704da 0x264265cc4b1095a)) (q (w 0x12c465a4991890a 0x73408382e6996b 0x273e0e589ce9977 0x8e411d80130371) (w 0x32fe10c8554997b 0x33062878c07184d 0xdd2661c1490011 0x6dc27f4cc59472)))) (q (q (q (w 0x15dc2f584e4998f 0x19e443f867711c6 0x1b1c65f8cbc9993 0xf24343864f0c9a) (w 0x139428e851b0906 0x21fc2bc857709ce 0x146e33b867911c6 0x2e42326c20f0491)) (q (w 0x12d439946c796be 0x32fe0408170997b 0x332e04d81c70495 0x1612666c5230bad) (w 0xee42a54ccf97e2 0x10e2669c55919a3 0x75266ac5a10dd6 0x6c416c4cd783ca))) (q (q (w 0x336e037824a99b3 0x176266ec1b1048d 0xe4266fc5ad0636 0x3ec2ff4ce18746) (w 0x339616088c699c7 0x288a673c5271755 0x33a62b285fd1452 0x33ae12583f50a29)) (q (w 0x15dc27285511441 0x19dc33c88e310fe 0x24062d189009443 0x2c7a676c4830d0d) (w 0x1fbc0b84cef804a 0x1fbc19c816e99e3 0x1fbc3398c9c99e7 0x155c5ef4c9d9522)))))) (q (q (q (q (q (w 0x33de206857699eb 0x206a67cc5a90bf5 0xf6c1ba4cfb87fe 0x5ca67ec58511c2) (w 0x5b416c4cff859e 0x3dc671416d847e 0x34060db82d899c7 0x1ada681c5b5081d)) (q (w 0x13fc28084f5002e 0x1f403c8608802f 0x1ade06f82ae8a03 0x84c02c850507ed) (w 0x34162ab858480b3 0x331627b85af1989 0x33f2683c71d0e95 0x214411d4cfd88a6))) (q (q (w 0x32f60bf8cbc9a13 0x152a5c8c4f71721 0x2972685c227045a 0x159e2c285870ace) (w 0x159c52ec41917c1 0x1f463e882e697c3 0x21ec33980eb102e 0x9ec0d74d0d86c6)) (q (w 0x2ffc5e24d0f8502 0x2cfe0e48b3f05c6 0x28025e2c2c70bf1 0x16c42cf82e5089a) (w 0x2ffc5e34a01853e 0x34465148bc8978f 0x22dc64683ad1545 0x33e41d68a229547)))) (q (q (q (w 0x1762689c8b7191a 0x29c42db8539075a 0xa3623b828c94e3 0x28d24e3c1f5138d) (w 0x345627b8a35853e 0x161a662c55d1989 0x274a292c525083a 0x225c2ba84ab0aa2)) (q (w 0x22dc64684770a2e 0x14a425285da9a2f 0x7d42c14d19862e 0x5c419d823a9a37) (w 0x6c407582e69a3b 0x2a942c14d1f82e6 0x148c13989b6954b 0x1dc11d4d218622))) (q (q (w 0x1ece3d187b304aa 0x1e5c39a825515e9 0x7ec10687610f66 0x1acc30a84d9068a) (w 0x11f43e447b389c6 0x1ece5db87b31a47 0x1f2c692c5df0f8d 0x1eca694c2a91a4f)) (q (w 0xa623d9c1a302ee 0x179c44d46d38da6 0xd842f885ca9137 0x7c09b4d2b8dbe) (w 0x300e6018168803f 0x19cc3f789a10e99 0x246612a89189a5b 0x1d32697cd2d0f2e))))) (q (q (q (q (w 0x1dc4697cd2f00e6 0x34ce3b08d318f92 0x34d63d9817f187a 0x2dcc31580c90289) (w 0x1d3434380711376 0x139c22284b10816 0x202443f85cb09c6 0x19e469687ef0d36)) (q (w 0xbcc1b286730cea 0x55419787710f2e 0x348c3e487cb049e 0x1c63d9817f1a6a) (w 0x8841a282011899 0x5cc09c80eb05ca 0x2f4c638444582e2 0x242c28587038e))) (q (q (w 0x215427387c507f2 0x196c22287ef0d52 0x6c411b444591be 0x3ac1a282e703f6) (w 0x18ec0b881730272 0x179c2e342378c2a 0x1f141fc85870a2e 0x1b9c271885509ce)) (q (w 0x1d8412a82370d66 0x71c0044445888a 0x1cc3b0865b0496 0x136c3a6844500de) (w 0x1f243cb88df08ba 0x18ae1058a4a888b 0x11143e5465b8012 0x211446f865a888b)))) (q (q (q (w 0x292e62f8d248cb7 0xd8c54b82ff1455 0x22ac3f7867306ca 0x32d45258009007e) (w 0x93c46f87c91972 0x28ae11383449157 0x102c4554285850a 0x8dc35984e309ce)) (q (w 0x1d343b0824f00e6 0x11163e584450cb6 0x1e5a32dc5df0f3d 0x1c46918445888a) (w 0x138a3cfc7b302fe 0x17c62e583610be2 0x1fbc40486730d52 0x1b7c2f847b38c6a))) (q (q (w 0x199c331887f0ce6 0x1bd45db89a68be3 0xb52455c70f02fe 0x3fc4dd88cb9196) (w 0x1ecc2f888ab0dee 0x1bfc38786fb05e6 0x1e7c38248ab88fa 0x22ae455870c8f3f)) (q (w 0x8040d7407180e2 0x6bc13487de934f 0x22441a44a4b92b2 0x292c16d81c70482) (w 0x21fc2e588550b4a 0xd9433a86791012 0x2e0c175832f049e 0x172c2f384e28693))))))))) (q (q (q (q (q (q (q (q (w 0x19d433c880910fe 0xd243b0825506ca 0x32b21a4c1a305d6 0x19e22d2c1af0402) (w 0x9a41b287e31606 0x169617585a5049e 0x1f8c1fc82850b0d 0x215427381390a2e)) (q (w 0x202443f81710b9a 0x19cc33a86790fde 0x1d8412a807306ca 0xd243ac81af0b4a) (w 0x136a1a4c2eb08fa 0x22cc0e3824d0136 0x8a40b445a58402 0x22ce09c85e7868a))) (q (q (w 0xd9433987ef02e2 0x16943b0825500e6 0x11741a48757035e 0xd263cb81a305d6) (w 0x139423e84010f61 0x23b43cb45a589c6 0x1d842d286b31006 0x5dc5db81af1742)) (q (w 0xbac1a484d902fe 0xc24189812d0252 0x1c6382879f00e2 0x2c8c12280850011) (w 0x916136820d0492 0x26ec271815b06c1 0x198c309887f0ce6 0x23c26d43498cce)))) (q (q (q (w 0x99c10082490b4b 0x292e1518afa8f3f 0x57c07e80f90081 0x292c09c817102de) (w 0x18ec31785df0ef2 0xd6457a84e30d66 0xbfc3958743096a 0x10615a847d05e6)) (q (w 0xd645258ad30ef1 0x6c441f47798e56 0x1de44d08c9500de 0x286423e85f10f66) (w 0x1ecc57987290e56 0x11743cf81af0082 0x161c3f1404188fa 0xd9428b8571049e))) (q (q (w 0xfe440486730b9a 0x5bc41986350fde 0x91402087ca8ef3 0x1c40c1818b0f92) (w 0x431481448083 0x6d403c80c70003 0x325416a817302de 0x3fc3d985f115e6)) (q (w 0x51623e877105e6 0x1d0c39482f315e5 0xcbc3e5847d028a 0x26ec09d8500828b) (w 0x1acc25f863b1342 0x2bd457984e305da 0x5143e441b5896a 0x62c3cb80410ec2))))) (q (q (q (q (w 0xd02020c0710306 0x9240dd8267189a 0x241058085049a 0x26720a2c84511be) (w 0x214411f424581d6 0x190c00445f182e6 0xfa426d4629932e 0x156c103854b0b0a)) (q (w 0xaa43ef8629189a 0x18a622e834311be 0x1f407c8609097d 0x1d340b8816f00f2) (w 0x18ec2ef86290272 0x93c12b82f90d66 0x12d457a8af309c6 0x11f40a287610e6a))) (q (q (w 0x18a61158344828b 0x1f2a3cfca511899 0x60c0c587c9028a 0x196e154865a828b) (w 0x196c17282450685 0x11f427186b30c76 0x1e843d1872f096a 0x62c02081450e8e)) (q (w 0x1b0a020c0710306 0x1acc35588031012 0x2edc271414585d6 0x1e5c23e8145048b) (w 0xd244658778828b 0x1e8c23e82eb01fe 0x23ec3b3465b8e7e 0x77c03781a70a02)))) (q (q (q (w 0x5c42e68351049e 0x18ec404836106ca 0x85435986ab1006 0x4e43bc80f9048a) (w 0xc4c18481af14a2 0x1cfc3ac865b0efa 0xbac23e81450f46 0x62c0c180410f92)) (q (w 0x1cc43a404180e2 0x5163f8817080e3 0x1d82020c0410f81 0x92c3b04245841a) (w 0x93c03781b1046a 0x196e06386d2846b 0x1d843ad8255120d 0x1b0e0fd86fb041a))) (q (q (w 0x914369c0730e09 0x1b0e36189a10e5f 0xe6c65a84bf0489 0x3fc271846309ce) (w 0x9161b1836105da 0x87c2b783c70aa5 0x161a2a9c5f309ca 0x91c3b2856f8a62)) (q (w 0x93c273824507f2 0x23143b2424586c6 0x91423b85db0a62 0xb641b181b1049e) (w 0x222c45286730d52 0x91607f86350fde 0x1bc36989350ec1 0x6bc12286c31342)))))) (q (q (q (q (q (w 0x1dc452882458522 0xa8c3e345f38686 0x1cfe2ba87c48d87 0x11dc2ed85170a62) (w 0x1aa416a84e306be 0x18dc3f7888b11c6 0x3fc4d0875b8c6a 0x34244d047678ee2)) (q (w 0x6ba3d9c2550ef3 0x1cbc3b387f1840e 0x17cc2f785ed068a 0xd0c14885df0d86) (w 0x1a6c56183f68d87 0xd8c43d867300de 0x1040c586c290a3 0x6dc12a823c8d87))) (q (q (w 0x1cbc10687c30ec2 0x1c1466a834109ee 0x17bc2f6875a9197 0xa4407f81af048a) (w 0x9545098760848b 0x101c343475b849e 0x138c272847b08f2 0x18343ad83630bde)) (q (w 0x9140ed82ed042a 0xa4419f82d905aa 0x177c38287c71196 0x195c445814908ba) (w 0x1fbc35486730c6e 0x3fc09c89bb0c6a 0xbbc12f8364848b 0x1f1c15188ca84bf)))) (q (q (q (w 0x18dc32b82450bbe 0x4e40c5845d1376 0x10436187710292 0x26ea122c17f0e9a) (w 0x1d82361c0ff1072 0x1fbc100867311da 0x23d43b889bb035e 0x4e43b887050d86)) (q (w 0x5a411481ae8eb7 0x1d343ad8839868a 0xbac18e8325025a 0x62c0bf8041048a) (w 0xd6e320835a848b 0x190612a80730ef1 0x1f2a3adc20d0ec2 0xaa46924245848a))) (q (q (w 0xb9408388908ef3 0x1de618b832f0ef2 0xb9c0f585e71899 0x17642eb812b025e) (w 0x265c41c412f862e 0xd1402981688bcf 0x31a407185e70012 0xc5c46f829b025e)) (q (w 0x91402087790686 0x4be039887a80a7 0x152a029c0530f95 0x36c0a842458ac2) (w 0x222c68087608ac3 0x2c0431a8b190f86 0xa443b880ff1376 0x31b22f3c2b10006))))) (q (q (q (q (w 0xfdc05c8ccd0a0a 0x4cc53284111366 0xb142ec85d7094a 0x17c02884db0bce) (w 0x36c2b0800300ae 0x68c09c845d067e 0x4ce020817700a6 0x6d401b8477026d)) (q (w 0x8341038761035e 0x35406787350ee2 0x243a282c05d02a2 0x14c4552456186fa) (w 0x141628283408bcf 0x349454980dd162d 0x1de622e84a10bb2 0x54406e8a931a49))) (q (q (w 0x4cc282877900ba 0x5dc02981a30082 0x25f439a41338f96 0x1dc44dd87ef0ce6) (w 0x2f7c3ee45058272 0x1d8412b81b70fc6 0x93c1a082010456 0x222c3398c9506ca)) (q (w 0x1b0c31a87ef0522 0x14143be81af1376 0x4cc175831d064a 0x1d3402981390082) (w 0x154c1b1413382ee 0x17642d1873506b2 0x138c23b847b08f2 0x1fbc37686730d52)))) (q (q (q (w 0x14165db89bb0c66 0x176421484771381 0xdd23bcc5ad1526 0x19742d58535077e) (w 0x11ec23c85d90bb6 0x8343b081b508ee 0x69c10a81af068a 0xbbc17685ff0c12)) (q (w 0x4ec00489310016 0x1cd43218359027a 0x1de41a18291055a 0x34942828bb701fe) (w 0x18dc1af89508017 0x17642d18552836b 0x138c23b847b08f2 0x1bb433986a906c6))) (q (q (w 0x315a282c6330fde 0x4cc0054553841a 0x1ee2005c04100a6 0x1dc22ffc5970b32) (w 0x29440d7400b8016 0x2c18e83250c87 0x1d82005c1330082 0xd8c12782551242)) (q (w 0x100427286b31006 0x5ec26c87050f4e 0x60c3a641338346 0x14c39a83590266) (w 0x12d439a400b8016 0x2e029800b0267 0x2044bd81b51341 0x25b44d041b581fe))))))) (q (q (q (q (q (q (w 0x11ec1fe88b08ddb 0x2c3e5447b86f2 0x1de602e884c8017 0x237c0bb81510f8e) (w 0x1f1a41cc5df062e 0x20e62ef88390daa 0x232e1a0810715fd 0x91241cc8390f95)) (q (w 0x20e400548fb840e 0x2682005c04100a6 0x2c3cb40419042 0x14e04d824c8017) (w 0x4ba41cc88b19b1 0x2c3e0412f84aa 0x191c41c86348017 0x4e406d815102de))) (q (q (w 0x313c0d748398522 0x11f4376490f8546 0x1c32376c7c90da6 0x9fc2f3499d88fa) (w 0x1f0c54787c48bcf 0x138c0db840d08ee 0x222c35482d909ca 0x1cc4d086350fde)) (q (w 0x243a4d9c0ff0ec2 0x1c143e389b317fa 0xa4419185df0ee2 0x1c2a487cbb70f96) (w 0x24f649e870107fe 0x145c3e184f5198d 0x193c5368a8f0d6a 0x102c23b84790f8a)))) (q (q (q (w 0x1394271840d080e 0x18d43f786bb0d52 0x1c143b086d31342 0x8341a044f58f8e) (w 0x177c3b884f50d6b 0x243c5db87cb032e 0x27c227ac18d032e 0x243e4d089bb0e5e)) (q (w 0x13d60c284f50e99 0x1d8410688390689 0x20e63b886ed01fe 0x1dc4487847d12d9) (w 0x1d345db88390f92 0x6140cb818d09ea 0x20e6515836889eb 0x13d2487cbd1035d))) (q (q (w 0x224b6c00b1a52 0x29b44fd81eb121e 0xb8c45c812b020e 0xc3c46f896d05ca) (w 0x138a4b6c00b09ea 0x2423e898b1352 0x3ac5db8d270f92 0xb940838d2905ca)) (q (w 0x237c0c6896d1a52 0x41e00584f5061e 0xb94465c8cb0685 0x237c0c2810711b2) (w 0x2e00584f5061e 0x140c1da81fb1319 0x6dc1be83e7047e 0x2e00587c0820f))))) (q (q (q (q (w 0x6bc2f985ed0ecd 0x349a27ac72f0522 0x12ac10384f50546 0x1df43ad870e89eb) (w 0xd140fd879709ea 0x13d600581a302c6 0x138a2f9c2351341 0x834699472f9a46)) (q (w 0x13d40d18163068a 0x13d627a88ab0016 0x13d43adc18b0995 0x132a27ac74d0016) (w 0x58c1a1476782fe 0x13d446cc4cb1157 0x190a27ac00b0ece 0x2c3b381a302c6))) (q (q (w 0x1d6c27a8325063a 0x1cc4ce475b8016 0x92c43f876109c6 0x2ddc16a806f0cce) (w 0x23143b0496d81fe 0x62c4b686fb1a62 0xbac00587670956 0xca40f68b8d0522)) (q (w 0x132c27a875b0582 0x30f43b043298016 0xc940f687571a5e 0xd1437b8bcd035e) (w 0x132c3ac818b02c6 0x236416083290e86 0xca6005876709ea 0x313227ac45718d1)))) (q (q (q (w 0x4ac17381eb040e 0x13d418b85d90bae 0x2c0b183450652 0x1d9c222870489eb) (w 0x348c0c583290016 0x2c0b1879e888b 0xca427a84450626 0x2c46c800b0996)) (q (w 0x1d8a194c00b133e 0x1c1c0fd820d0c82 0x1e640c58163068a 0x2c3b383290e9e) (w 0x1114265800a888b 0x111436c8772888b 0x2c46c83290faa 0x1e9a005c00b133e))) (q (q (w 0x129a194c4e70802 0x175c2298445875a 0x129c2ed44f58bb2 0x1f1466687c28c83) (w 0x14c414085868db3 0x99c124475b882a 0x220442b47638402 0x209c57b87148ecf)) (q (w 0x209c4a287188e2b 0x1c7407a87128f3f 0x81c5ba47d588ba 0x23660798ca6904f) (w 0x251613681bb0495 0x25b60dd89bf0495 0x58c5398cf90561 0x1b4c3d9498d8292)))))) (q (q (q (q (q (w 0x1d843a687710e0a 0x16dc18e85d88f67 0x1ddc3618752933b 0x13943598803109e) (w 0x2a6411680b907f2 0x12ac1758131035e 0x2764043805112ca 0x5442d48cf9116e)) (q (w 0x36c4c682b10346 0x267414884d90272 0x1574036499f8016 0x8ac00380e102d2) (w 0x1b667c85fd0562 0x62c1a281fb0f65 0x116406b813681c3 0x259445b85b50562))) (q (q (w 0x1ece4ce8037064a 0x13644c680e10f2d 0x22dc17586c281c3 0x267c15887470ed6) (w 0x1ecc321813901b6 0x13643b080e10346 0x11dc005899d0522 0x26a62d48b4e81c3)) (q (w 0xddc3b888a90e99 0x21c532841107ee 0x267c0a881a318a2 0x4e419f80db131a) (w 0x12da043c00b09b2 0x2dcc271899f8882 0x2294354840b080e 0xaf431a87ef03c2)))) (q (q (q (w 0x95409789a116ee 0x1dc438286d301fe 0x17943b081550316 0x1ecc0d741e18522) (w 0x14040204407933a 0xd4425581a709c6 0x157442885fd06aa 0x2ec53284110772)) (q (w 0x1d6c3e282570562 0x3fc3b081af03ae 0x2d343a040418ee2 0x12744d4804114e6) (w 0x1cd41a28207080e 0x10462ae8cd08083 0x2c0f080410345 0x13643b080e1010e))) (q (q (w 0x1f043cb84d90e9a 0x21e29a83748083 0x157453283250bb6 0x17ec11585b5035e) (w 0x22ac1a08a730bfa 0xdc192813681c3 0x35406787f103c3 0xd0c1a088bb02a2)) (q (w 0x11dc3adc99d09b2 0x1fc64b281ae8f67 0x2a9c2a348518b52 0x3a607481369367) (w 0x1acc31d89bb0ee1 0x15742fe84ab09c6 0x4e43ad8a650f82 0x1ecc26c874d0686))))) (q (q (q (q (w 0x10407084d90346 0x159439f40418016 0x1f12070c5fd0aa2 0xa141fc840d0b0a) (w 0x12ac0b185f509ca 0x38638281a901c2 0x313429889270f89 0x8dc35986d701c2)) (q (w 0x1e5c38286d304aa 0x176c28b85d90ec2 0x1d34070c3170316 0x2c3e084d908ee) (w 0x7942c342858082 0x17ec2b285cf189a 0x12ac1fc87c50bfa 0x1acc27184e710aa))) (q (q (w 0x1c143698255046e 0x38409582e70f2e 0x1f040c583170ec2 0x1d34020800b050a) (w 0x22ec00440e189b2 0x38439fc9f9050b 0x386020831711be 0x81c2af8c510a95)) (q (w 0x15742a5475b89b2 0x241ba83b90422 0x1d6c62689970a6a 0x176c2ec85b511be) (w 0x29ac4d947b3862e 0xaa43ad8c7709f2 0x1ecc09584a5093a 0x104070800b062e)))) (q (q (q (w 0x10418b88df0e7e 0x288c52983748083 0x17642ed85b50a5e 0x1e4671865c81c3) (w 0x135402087b48f67 0x249e46f873e8083 0x1b4c1a4818b0e69 0xbcc07f8b7705aa)) (q (w 0x1f243b8879708fa 0xd540d349b38e9a 0xd8c17f82f9137f 0x1d824e0c257109e) (w 0xa4402084d91366 0x2b9c2ab87c49367 0x1f24382847d04aa 0x1c2a4f8c5510ec2))) (q (q (w 0x27c45c34a198aae 0x2702525c18b0f2e 0x102421586730c9e 0x20cc4b587ef080a) (w 0x13e463b80eb02de 0xeec1a2854f0272 0xc4c4cb80090422 0x2e142ab8c4d0f8a)) (q (w 0x11f415487c7054e 0x152a4e0c7610f92 0x27045c34a6d8776 0x2c154829b0e6a) (w 0xaa414d8a4b0f2e 0x1d34020800b1366 0x11f457349b389b2 0x15443e487050f8a)))))))) (q (q (q (q (q (q (q (w 0x292e2ab89c18db6 0x1d840c588ab0bfa 0x18ec2f98364951f 0xddc55c45f39006) (w 0x1a8437384630b9a 0x6c40db87c30be6 0x11f41798349192a 0x1dc43cb873501fe)) (q (w 0xd8a1a4c74d0f92 0x2a3c1a445f3937e 0x2c02084d90ec2 0x27c42fe49bf9366) (w 0x6ba4f8c18b1156 0x249c547c3130612 0x29b2493c00b0abe 0x27e40044a6d8422))) (q (q (w 0x1d6c0d74a9791be 0x29b454b83130612 0x1043cb89f1124e 0x1064df89b30016) (w 0xb92493cca50bf1 0x1043e049b3951e 0x26fe433823e8083 0x10626a80410f69)) (q (w 0x2f6a036c06d0685 0x136a4f8c25707fe 0x2a5e22e8a6d8082 0x1c143e280771091) (w 0x155c49e86db0f4e 0x1d842a8834503f6 0x2b0e45e84e49573 0x17f41a284ab03f6)))) (q (q (q (w 0x2bd65aa86b295a7 0x144c36d84e30362 0x2b2c29589ef08ee 0xf441c8854709f2) (w 0x7ec264836f07ae 0xd140d784ab08ae 0x1d043b085fd0bf2 0x2764158800508ba)) (q (w 0x2ae655c874114a2 0x2bde12a8077120d 0x2c0208ab90685 0x2a5c0c1817702fe) (w 0x34442b34ab98f82 0xd1454c82270b6a 0x288448c4aff8c52 0x1db43d887010f5a))) (q (q (w 0x287c48c4b03927a 0x1dc4382847d0802 0x292c3b04b558f92 0x1b6c5aa8b029497) (w 0x149c4e64b038ec2 0x16541b783d71292 0xb142de84c9035e 0xd0c2fe85f908ae)) (q (w 0x1e5c22e8a4b1606 0x5dc0c187c114a2 0x117402084db02fe 0x18da525cab90016) (w 0x288442749ff93fe 0x26c255cc25707fe 0xa3427349b184ae 0x19e4471887f0af2))))) (q (q (q (q (w 0x95c1ff83630cee 0x2c0e22e84da851b 0x24f436d8af509cd 0x176c23b84a51906) (w 0xc5c3b081e503d6 0x2bd42724b838362 0x12ac57f893d0db6 0x2e0c62686290bfa)) (q (w 0x6c43b0834503f6 0x60c17282e70f82 0xc5c54b817702f2 0x2a5e525800b0082) (w 0x27065c389c10ec1 0x320c1b888e101d1 0x7a40f281eb1382 0x237c5c38629035e))) (q (q (w 0xb9c172829b0552 0xaa43148b8681d3 0xc4c1848343035e 0x270407487c09383) (w 0x5fc0bb81790306 0x2c22e804109b6 0x2a2a074ca971496 0x11d422785bf0b2e)) (q (w 0x4dc1d8803b0042 0x176443b81a9035a 0x222dfc4db092e 0x58426d85bf0212) (w 0x5dc0d1814b0292 0x270626689ac8b7f 0x13344c44a4b9362 0x2b3c4d644cd935a)))) (q (q (q (w 0x16542a74a9787fe 0xd045918c510562 0x62c0bb8207159f 0x136c24b85d9035a) (w 0x16fe02085bf02ee 0x205c36685790f89 0x1d8449e86db0476 0x16fe2df8a5095eb)) (q (w 0xd6420082551109 0x1efc3818733176e 0x135c3db87950f4a 0x95c54b4b838346) (w 0x11625e9c7c5179b 0x2f4c3cb445b88b6 0x2f6e687858497a7 0x18ec1b281710e8d))) (q (q (w 0x1b6c27286b31006 0x313e3b08b6d127a 0x257c343843d0acd 0x1c3c1fc83fd07f6) (w 0xd84272824f04a6 0x19cc354836511da 0x100444188ec87fb 0x1fbc0b886f7087b)) (q (w 0x100444643fd87fa 0xff43a386ff02e2 0x1d845b68139189e 0x24f436d8ac287fb) (w 0xf5c21045678ec2 0x5a42b38a290b0a 0xd140fd82270452 0x1d845b683fd0c52)))))) (q (q (q (q (q (w 0x1a8c1e0836c87fb 0x110c443848907c6 0x278447e8637073a 0x1d34459840102e2) (w 0x20b41fe84ab0e0a 0x1d845b685c309b6 0x10408f817f0f82 0x16fc09682eb01d2)) (q (w 0xff62008882825b 0x1e943818bb70879 0x68c26b87b70f2a 0x1d840748041025a) (w 0x2f6a096c5bf05d6 0x4e41fc87bb0c52 0x21fc0b884e5135a 0x25f433986790fde))) (q (q (w 0x1d2c39984b50102 0x6b43ca87a50f7e 0x1c3e040874c887b 0x1ce639c83590fc5) (w 0x2e43ddc05702a1 0x1614115822f1646 0x139412783f90e72 0x1aa41b0884f06ca)) (q (w 0x5c43a648838ce6 0x4e444188b38fde 0x2a22441c70f0f2e 0xd942728739049e) (w 0x19cc3548361109e 0x26b4440884e92bf 0x2410280629103 0xddc23a802f01be)))) (q (q (q (w 0x2c41f183e5076a 0x16140e883f90166 0x18a40d4827b17be 0x257c34688810f8a) (w 0x220c1a186290e1e 0x1e5c3b0843d105a 0x62c0c187c1176e 0x4d40948131025a)) (q (w 0x3a402085bf05d6 0x2ce200870480c7 0x4b63f786a909ca 0x1f14098c531035d) (w 0x28943b08517179a 0x1d3409681710272 0x4b63b0882d16da 0x75c01886190d45))) (q (q (w 0x187444386a90912 0x1fbc221839d035e 0x5c447e89e10c6e 0x12841a284010272) (w 0x2892018c255023e 0x184c0d781710272 0x8ec57a86590a62 0x1d3412a803103f6)) (q (w 0x2db42e1812d0e0a 0x20b428b84970bb2 0x1e5c3b0817f10ee 0x4b619281ae8063) (w 0x136c0188135863a 0x5fc03180e90082 0x23b467f823c8063 0x95440186150c76))))) (q (q (q (q (w 0xc601887c0887b 0x2e0a2dfc3591109 0x1d8407480410062 0x18661c984748063) (w 0x544002810301ba 0x18a451281ae8c53 0x14c42978523121e 0x21dc2ec851717a6)) (q (w 0x2edc4168135092e 0x62c0c187c109b6 0x1d8402080630062 0xd1431d8ab68063) (w 0x159c27281fb0d66 0x10f43824063927a 0x4d605984e50d66 0x159e5b6874d0ee2))) (q (q (w 0x2bdc0b8804f0001 0x3dc07d87ef07c6 0x32a433986950bde 0x1dc41798919087a) (w 0x1d343e584010f92 0x20b43cb85670e0a 0x5543e084d716da 0x13e3da84d70346)) (q (w 0x4f407d83fb0cfd 0x5c40b984e50276 0x120c24287ef10fe 0x2bcc2b3c6730cf2) (w 0x1ccc040897d096a 0x1efc3a587bd0d1e 0x18a63ca87a50ede 0xbcc579856712f9)))) (q (q (q (w 0x1dc404087c90e6a 0x20b43cb874d0f96 0x60c3e08629176e 0xcbc018804f0316) (w 0xc63b080e90082 0x2be2027c0e90f69 0xd6a2b3c401087a 0x18a615e821703b6)) (q (w 0x23b41b1823b047a 0x139435988030c2a 0x1a3e37d840104aa 0xd6a09ac1350ec1) (w 0x8ec176870f842e 0x1854476825f06c6 0x95427286b31006 0x1a3c09a86f70802))) (q (q (w 0x1d845b685e5065e 0x2bfc54181ae826b 0x1acc31d81710272 0x1bfc031840109ca) (w 0x1d845b681350e8e 0x12241b686a2826b 0x139c1e08443073a 0x1a5435983e307ca)) (q (w 0xd121b6c401087a 0x21c43b406d80da 0x31240d7855d064a 0x17f42da806d131a) (w 0x20b409a84ab0bf6 0x135c4ce81a302aa 0xc4020804f092e 0x21c448085f880db))))))) (q (q (q (q (q (q (w 0x1b9c27283f91432 0x320a043c56d0d66 0x33a40d785271466 0x216c0d881b70e12) (w 0x94c1ad82b50572 0xd941b0824f04a2 0xbcc04388030cd2 0xcbc34785670e1a)) (q (w 0x18c3cb81550bca 0xff448c40878ec2 0x1d1c3a187570dee 0x136c4168b6d010e) (w 0xe7425b40878ec2 0xf9427383c10886 0x10f434a86b307c6 0x286209ac5e50802))) (q (q (w 0x4d438682f31572 0x2b1209ac4ab0bfa 0xe762a886d71362 0x8ec17f82f90e1d) (w 0x200c30a88ed06c6 0x1bec3bd8255073a 0x12ac2fe85e5026a 0x20b4043874d0f2e)) (q (w 0x68c5b6815509b6 0x2462043c761065e 0x1c0c3de84010ece 0x135c3ca87a50ede) (w 0x3a4020806d010e 0x1b63e080310ec2 0x11a043c6530ce5 0x3dc07d82cf0c2a)))) (q (q (q (w 0xffc2728c930d66 0x5c42a889fe808f 0x11c255815b0bfa 0x288417682ef06c6) (w 0x95c1ff80811572 0x81c56785f8808f 0x33c0f040f78abe 0xd0c0a881af0206)) (q (w 0x125c4ce84071176 0x136c24b899d01ee 0xd9209ac1830316 0xfec6764087810e) (w 0x13942718c5503c3 0x1fbc43f81711322 0xeda1cec6730cf2 0x26c443589ad0792))) (q (q (w 0x12cc2578686876f 0x13940f084e28783 0xbcc023873c83c3 0x247a1e4c7711572) (w 0x34142fe85f90832 0x21c12783fd8aae 0x1d8404087c905e6 0x1d841e487c50ee2)) (q (w 0xe721e4c7970e9a 0x1cd409e860b0782 0x5cc4c880c301f6 0x19e43f7887f02e2) (w 0x3ee17983610ce6 0x136c41683c90f81 0x1b40c58183026a 0x74a018c0410062))))) (q (q (q (q (w 0x125c53d80e3003e 0x21dc08582e703d6 0x15e43d6401f862e 0x7c63480e1127a) (w 0x176428b82370dae 0x9540d18b6d0e92 0x135c620849710ee 0x1e943d487930e02)) (q (w 0xc418b80e90082 0x5fc26d406d8ec2 0x1ccc65e85be826b 0x100412a81350346) (w 0x1edc3ca87bf0e06 0x176400f8c688793 0x135c62084970346 0xc5c07480410792))) (q (q (w 0x1b603687610062 0x217c28480e10a71 0x7ac00f843b08ea 0x21dc0d182a905ce) (w 0x135c62084970216 0x237c074806d0f6a 0x29b200fc031062e 0x11d2036c01f0306)) (q (w 0x74c53d85090876 0x7ac22d81370066 0x21dc15485d905ce 0x1b462084970216) (w 0xc5c46f801f0316 0x26440f0401f8062 0xbfc11b860d0d66 0xd441aa808705d6)))) (q (q (q (w 0x5411e40338102 0x21ec339839d102e 0xce040803306c6 0x183435489910781) (w 0x21c0b882ff0fde 0x2041a8835502b6 0x5430583c080db 0x8f44c880c3027a)) (q (w 0x1fbc40b887f02e2 0xd8c43d86730cf2 0x136a036c08100da 0x34a462040e18306) (w 0x135c5b6808705d6 0x74e0d8823e81d3 0x21344ac886703f6 0x95438241e18552))) (q (q (w 0x1d343b080e905ff 0x100450c40e989ae 0xaa414d84e5170e 0xbac11b8c410d66) (w 0x42c0f04237810e 0x15b417f823683c3 0x135c5b6882d00c6 0x18f41c940638ec2)) (q (w 0x11d41b880e3005a 0xa6c338892d0b7a 0x38e0858c4105ce 0x21c0d785650ec9) (w 0x38c17583130612 0x18c25585fd0bf6 0x1d8426b8b6d03c2 0x3a43e084d70e9a)))))) (q (q (q (q (q (w 0x135c0d1801f0062 0x18e3cb8041009e 0x1d3404081e11a4d 0x1f12043c4d7105a) (w 0xcc127825707fa 0x114423a40338e6a 0x107409b83750726 0x31dc0f58587091a)) (q (w 0xdc189899705ce 0x311452989b3189a 0x1b412782570f8a 0x42c01984ab0e6a) (w 0xce3b087c90f82 0x1d3201bcc4d1365 0x104043882d0066 0x13c26b801f0ec2))) (q (q (w 0x1e5c031818b0062 0xc617585da803f 0x4bc31b833512a1 0x1b4c07f89a104aa) (w 0x1d843c287710e0a 0x13643a6801f0f6a 0x1062f087ca8067 0x145c663404f8f0a)) (q (w 0x34143e2406389e6 0x1b61278257168a 0x26143f7867306c6 0x1dc439a80ff0696) (w 0x1ed402787610f0a 0x1364019818b0e9a 0x17843be4087803e 0x13cc3f6856081c7)))) (q (q (q (w 0x2fbc54a86730f86 0x1e9c39a87c715fa 0x1d8438282550bc6 0x1e1426d817f0ee2) (w 0x7c3da8087009e 0x6dc5f48b6e81d3 0x141433986c0825f 0x12d41ac81730fde)) (q (w 0x1e4439680ff0102 0x7863b487810e8a 0x23443ee85251395 0x195c44387e3020e) (w 0x93c12b87e50d76 0x17842f186350c6e 0x3fc04089a110f6 0x236c5b38bed046f))) (q (q (w 0x26ba071c1e101c6 0x18343c483c10a46 0x20140d981b705d6 0x29e43c441e190ea) (w 0x32541e081b709ca 0x93c129835f0c1a 0xd54023878b03c2 0x222c07f847b06a2)) (q (w 0x26843f786a90c6a 0x11e44cd40478102 0x18341e084e309ca 0xd84128825305da) (w 0x19cc354804710f6 0x3fc4d0847b0fde 0x1e043a2872d0102 0x18c3d540478ed2))))) (q (q (q (w 0x2fbc54a82eb0bae 0x19cc3d783610b52 0x18d43f785e30d76 0x18e398834b130a) (w 0x6d619a83310369 0x195c31a86bb020d 0x2044d08637110e 0x22dc20c8a64820f)) (q (w 0x7863eb87d91a0a 0x7845f78cf50fbd 0x95c175810703c3 0x6d443d8361049e) (w 0x26842f187ef0ce6 0x18e07f80630102 0x95c3a980491781 0x13cc2b04107849e))) (q (q (w 0x1fb45f78a950ea2 0xd8c2f186730eaa 0x1ca43a4834b020e 0xfe45b7406380c6) (w 0x1ddc2f181e11a0a 0xd84127825705d6 0x1fbc443867306c6 0xd2c09f81710c6e)) (q (w 0x1db43a1872b0102 0x1d84071804700c6 0x8da023c1830316 0x1e1c39b80630696) (w 0x11c3d487730e9e 0x3a40c1818b0ec2 0x11e00f87b5010e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2139948428184489377798),(5,1135030263950286935),(8,100948257772699486318157842),(11,886399526351577952744722546698),(15,1008911882198040729),(24,136904768684089),(25,4543789652123783852254005333983297),(27,6899906536868456636566),(28,954875282531164297),(32,2064443),(35,616561847306089050876926959681),(36,9335137965575863779358),(39,2064570),(41,932341341542989959),(44,38718451175941767950235793873742168235),(54,1139524509540687919),(56,1771099121151404851217),(73,716152614698401870),(80,927837191354318991),(81,963870386419859607),(89,79171347423311),(98,6937411062853300203674309803769935),(112,1008923978100842641),(123,76471457992662962511528092),(125,3164355508978533652147665203617806),(134,1094475325906346131),(136,828762947891486858),(140,134156727574675),(141,9298276039463032750258),(150,1121498024121827481),(151,255041945181199821217651351566),(152,1121528814004240556),(153,85770296369245),(154,1008923978100875417),(162,176473696845838),(178,121508115734677),(182,6288294709540321106910483858055195),(211,222104838832168),(226,623993417178057513059625566343),(233,1360178899841269774),(238,511845826852215961677338049590342682542156),(270,4464634536726975152184),(272,824254950418882710),(282,3288653839),(290,112713499254954),(302,14905478146905801555985),(303,1441187618577784849),(322,102816283771014),(325,1080969475564880016),(326,616549754321222703099085815855),(345,599232499111751435999570624679),(351,7626493056676983223126425174900808),(383,79169199677487),(386,36269877760486248263516184),(404,1585380325042356241),(420,614076294640216615890170077231),(423,7084252354570109820987),(429,37478951172067865624117276),(438,1338176756924222646455701232882157248523149326),(451,7674777890850203615367),(458,569517707961641409315949715604),(464,102816082665619),(466,133606166700233),(469,136903225057464),(475,500954136914577836717814890513712176807946),(480,1837521980522823709),(489,15168282794),(496,1585329197751664719),(499,100949106358957323512569887),(519,132505379938511),(520,139102114128042),(523,132506252378321),(525,133051510644766),(529,1080987069898670224),(530,8265100726655300206736),(546,8597191663976556691608),(556,116560246309013),(573,436896997912944662),(582,119311441690777),(588,1121528813937500377),(589,123709622419609),(591,136904298930380),(592,134702725243050),(603,4575211411229903487004),(605,123709890822301),(607,1819489987075645487),(613,138553499295900),(614,4169450606599229636687),(634,75264635291046463315312792),(640,1823983689688825871),(653,436972739998644274159407286052359592345647),(655,33853797224871843798024232),(656,36271648864101102147436584),(681,842269348726972551),(688,108202661326189092844003375),(691,1967621536400123802935793364901902),(695,1121528812326486185),(722,8265105211560008229007),(733,1117027414004564148),(738,124523824041332732282282032),(755,1121528811319918761),(760,1734183115005848895502),(761,122113313990047287061315613),(767,1121529912039489715),(768,4464580488031405129753),(769,216055242899462),(770,2140056523923073073162),(771,34456525915544702910005266),(772,222652312666118),(773,224851335921670),(774,224853617901608),(775,529900602323420399103912361998),(776,3023169),(777,3514655),(778,3547439),(779,3579082725451138383886),(780,569517707998579937309006938246),(781,3318029),(782,3481873),(783,3514641),(784,3547409),(785,3449113),(786,3514649),(787,3547417),(788,37478951172070614336069660),(789,102816082534539),(790,3416349),(791,3547421),(792,1292595222442278960),(796,9187573042176412975271),(797,3547423),(799,218256548134952),(800,616564265526762257295689056408),(801,102816418168986),(802,1103480874954039442),(803,102816082608267),(804,30829600828698431366184966),(806,96768768458891),(807,222656742391880),(811,3481903),(813,34456525915544701768908806),(814,213310893555784),(815,1819518576525467666),(816,3055923),(817,3383607),(818,1400645325454360590),(820,3547447),(821,72846340956976084891861126),(822,3416379),(823,106115221545129),(829,4169432579004432842800),(830,15838961803),(831,3099395317538511470598),(832,837771247530205330),(833,1035941177416278159),(834,1441187618846343197),(838,3383631),(840,2951834876848101343246),(841,3514703),(843,3187027),(845,3383639),(846,188572754477144),(847,3514711),(850,3579082729848245289016),(851,1099011914909532372),(855,1099011914909311159),(856,1085489020191482032),(858,12550815919),(859,950361788171845811),(860,1661885444017373222),(861,3449191),(865,3209985700644520189978),(867,8523413693231168536719),(869,4169450593402942357552),(872,4169450606599229603919),(873,79167991570447),(874,133603213631642),(876,1121530459982790758),(877,8855301942176215605295),(878,4464634531228745654297),(880,1008927826257715356),(881,1950089428668399638),(884,133605831188693),(885,133605831123122),(886,614061784394137472298073317407),(887,102816283877533),(888,2892111),(892,8855301948225745174700),(906,1116992773347090489),(907,4665414770292676692496626244517935),(910,963870386016215063),(919,1585403414786572375),(924,9298239962829606625341),(925,8929061886975671803965),(927,842274297670418578),(928,139104932954293),(941,1139524517728985244),(942,100949475365906288218857546),(945,842269349196734606),(946,1080959577744744497),(956,1094477526070419595),(961,7896044219949998620695),(975,1116998270905163831),(985,207996898847095434571656912911),(988,1121530463943147702),(989,711654513434574991),(1000,91280688606964826207805454),(1002,6715326495140123959319),(1012,8264925050529462878257),(1013,14832836817),(1014,3383655),(1015,3383583),(1016,1121530462130831532),(1017,176473696845846),(1018,31133086873890274500878350),(1019,1616818657659502606),(1020,9150621011627119288416),(1021,2629935),(1022,9150666047626010296409),(1023,6420237140058287759494),(1024,102816283811987),(1025,3547457),(1026,2398328957551734079502),(1027,12550815771),(1028,3449209),(1029,36574175471422335386845231),(1030,4464634540573453647920),(1031,36574175493949131160223792),(1032,299616552525258935523852427281),(1033,133606233923782),(1034,1040432131049119914),(1035,3383599),(1036,3247018815222519611406),(1037,36574175471427284195803161),(1038,4464634536726706651192),(1039,13872496542763753201752),(1040,2892063),(1041,1589814102325452822),(1042,3579064711049407283214),(1043,132506319282349),(1044,3579064711049407315982),(1045,3088743),(1046,1761358),(1047,824256599686439062),(1048,100617260703894),(1049,3579064711049407315990),(1050,9150666051479267770566),(1051,119311240405195),(1052,869297544769151130),(1053,238046348001294),(1054,139104395927756),(1055,102816082608270),(1056,12550619179),(1057,91284451760714186305560590),(1058,828762948495417479),(1059,9335147008512400974026),(1060,34156139261147557071765518),(1061,12550750235),(1062,133603213631658),(1063,1441214007528063023),(1064,9335174031209408135340),(1065,1441237647028084792),(1066,1585329197751664657),(1067,1585384724699553872),(1068,1094477525801844870),(1069,11437526296992653131814),(1070,623996742240588306150480822446),(1072,9150670557827942449320),(1073,132502896615563),(1074,166578092195854),(1076,1288059732078305294),(1077,12322934001327489499150),(1078,139104596893867),(1079,1891538234929102862),(1080,139104396050640),(1081,1445681871819423758),(1082,1771099121151404851214),(1083,1121523864993988761),(1084,1139547611231568050),(1085,2398346971950243561486),(1086,869296444452176025),(1087,3514721),(1088,34155733486838174628380719),(1091,3481935),(1092,24181431311148993462222862),(1093,3449143),(1094,157786428899408),(1095,102814874558598),(1096,86322065752122),(1097,139103322218696),(1098,106115288629401),(1099,3579082729848245289008),(1100,11437814539463432650783),(1101,37783396393906147640705080),(1102,2629943),(1103,2398324453952576495638),(1104,1544765462205054998),(1105,1292563883072208918),(1106,3449175),(1107,2810143),(1108,3247018808627060531226),(1109,121508585685149),(1110,1292563332980850710),(1111,1040432131183337622),(1112,3579064714900986707990),(1113,227059754549262),(1114,129755929600175),(1115,1139547611231617208),(1116,869297544769192109),(1117,12550815883),(1118,1589797059895312398),(1119,1589797059895279630),(1120,842260551895695494),(1121,102815008776326),(1122,102816149790886),(1123,132504104665263),(1124,1139547611231699122),(1125,6899906540165984870546),(1126,133606502359210),(1127,2398346971951317434382),(1129,1139547611231748312),(1130,2744607),(1131,1085494517078286505),(1132,10551929466763308425241),(1133,1134992872366907451),(1134,102816619602090),(1135,842274297670213779),(1136,132505715417264),(1137,3481969),(1138,129753781854347),(1139,1135039063399211180),(1140,1080987070167130256),(1141,1116994424628682904),(1142,1441187618644942865),(1143,34156139369243293977493518),(1144,7084382987553988771984),(1145,126456051392551),(1146,12550750259),(1147,12549775403),(1148,102816753819802),(1149,112713499369645),(1150,3579064710499651502097),(1151,1918659564040838266886),(1152,1693488165703065656),(1153,13872496542762679066649),(1154,10403045406),(1155,2398346971951317467150),(1156,132504104665257),(1157,1085495067505270953),(1158,13872496542762075086873),(1160,15167873163),(1161,72846488503903778604712080),(1162,15167774859),(1163,36572404372303933834919974),(1165,13577312602189237444625),(1166,139104396001450),(1167,1103505068840812700),(1168,102816149790862),(1169,36574175493948579860906031),(1170,16980344949),(1171,1139540460647669941),(1172,139104597450972),(1173,1360165705768886314),(1175,34154552728568326877552662),(1176,2398346976349900914710),(1177,139102986346675),(1178,96218677321870),(1179,16980476021),(1180,16979501165),(1181,13577943169909817737264),(1182,1080977169931051089),(1183,1896143544348508216),(1184,1657454966879428688),(1185,837769598330101899),(1186,824254950418817166),(1187,1085494518957596873),(1188,9150670557827942711496),(1189,1116998273120706712),(1190,13872496542762007986201),(1191,9187577558973267247304),(1193,69519986937908557633470598),(1194,8486326530506415587462),(1195,8539496118570289373311757392994342),(1196,1094477526070509718),(1197,1094477526070542490),(1198,1094507216106086601),(1200,1585320401323089945),(1201,1121530462063894697),(1202,136905573990569),(1203,170978420654128),(1204,4316799350066922192914),(1205,3247018815222519644182),(1206,824254950418858126),(1207,3579082729845963309078),(1208,1288077324264357913),(1209,1094498968359362743),(1210,828762948898046099),(1211,134156727935186),(1212,170976138674190),(1213,2066283061724846407694),(1214,1441220604597829661),(1215,9187573055923462873301),(1216,1085497268139204777),(1217,1121528813870252208),(1218,1288061931101593622),(1219,3579060201952221806617),(1220,13577312604388730871887),(1221,1094477526070411403),(1223,1085494518957400233),(1224,1585333595798102089),(1225,1035925232752582790),(1226,130307363135666),(1228,34156139369260889183813712),(1230,1139547609419391129),(1231,4575211410680147673116),(1232,1288077325875011598),(1233,3579060207452397428761),(1234,1094477525802115206),(1235,842272098110234792),(1236,9335174031209945268380),(1237,1950088878576943126),(1238,1585329197751697487),(1242,29319845722916825340444701),(1243,8486331036855090659496),(1244,1585329197751697425),(1245,1288077325875011610),(1246,13208413754460270772294),(1247,56523849319566429298876430),(1248,1661890391416995919),(1249,950360688727310483),(1250,1121523315976634537),(1251,1040455771153162409),(1252,1121529913046130869),(1253,8966162581944348033224),(1254,8560329705974331457736),(1255,1040455772629491847),(1256,1121530463808970968),(1257,1139547611231781084),(1258,9187577558973266985127),(1259,1121529911972389045),(1260,139104933011692),(1261,9298276039463033012434),(1262,4464634540575601393744),(1263,136905574064312),(1265,193528878342224),(1266,11437373169657520209951),(1267,36574175471427284195876889),(1268,129757540368588),(1269,1139544861982859464),(1270,193528073035864),(1271,1121528814205984976),(1272,626464154967882281909593055279),(1273,4464634531777360658457),(1274,1288072926217846801),(1275,11806425149669825175577),(1276,101167352135815),(1277,1121530462130938039),(1278,100615985488010),(1279,1292595222710714416),(1280,76473524203658295884832949),(1281,72846488431799447537066040),(1282,186368428949510),(1283,134702725242923),(1284,1094475876803010707),(1285,828762948696940713),(1286,3247018815222519644185),(1287,9298253519815964197066),(1288,12618009843415447429145),(1289,792729753094414482),(1290,4464503924087350042638),(1291,13873091075089707499576),(1293,129757540491469),(1294,235851754438736),(1295,176478126538832),(1296,11843949168156174057520),(1297,139103053611165),(1298,134702725243034),(1299,132506990485703),(1300,132506990485680),(1301,102816216883354),(1302,9298276039463368556754),(1303,133606502359242),(1304,1139544311555875029),(1306,1139544311555612853),(1307,103375628089503363965288518),(1308,127008761258150),(1309,238046348001302),(1310,16980517084),(1311,1585335794821431325),(1312,1094504467327066318),(1313,3579082725447916797974),(1314,1094477525197996179),(1315,1139544311555645621),(1316,9335147005763017883852),(1317,34156139337732942140547119),(1318,12550643851),(1319,12618036865563303231567),(1320,12550774938),(1322,1094477526137757862),(1323,136902151168176),(1324,8560329705972183711912),(1325,132506319446221),(1326,132505379938449),(1327,136903762043084),(1328,1121523315976560841),(1329,8560329705974532849870),(1330,136903761952921),(1331,1044962122311000233),(1332,16980345005),(1333,139104127451336),(1335,1441220604597854264),(1336,626472924366146514227314466984),(1337,139104932823221),(1338,1089973926376145066),(1339,842273746773524627),(1342,1121529912375042229),(1343,102816619602074),(1344,1121523315305275561),(1345,1139547611097399465),(1346,139104395853929),(1347,1044962122311344343),(1349,12550815917),(1350,133603213631661),(1351,101717107900569),(1352,1288059732078313497),(1353,1121529911972421813),(1354,139104933011682),(1355,4169432588352093806640),(1356,139104597450925),(1357,16980541681),(1358,139104933011697),(1359,73450729886136926427553966),(1360,102816753819818),(1361,76473745663680668939780273),(1362,1121528813937164464),(1363,116562125742280),(1364,1017924578943811722),(1365,16980541613),(1366,132505111208081),(1367,13023910282176974159889),(1368,4169450602750603296816),(1369,16980345037),(1370,139103322144968),(1371,157240564899854),(1372,76468727491678552585601071),(1373,1121529913046376658),(1374,1121529913046393045),(1375,1094477525802000518),(1376,1099011913835520147),(1379,139104596951208),(1380,1044962121035997319),(1381,1121523315305160857),(1382,100067437764751),(1384,4169432588351825117201),(1385,5132033993945379417800170963066894),(1386,1094477524124123270),(1387,1288077324264349710),(1388,1139547609419415733),(1389,1139547610493157557),(1390,2066283061724846432270),(1391,139104530170037),(1392,139104530301109),(1393,9298280542513306992820),(1394,623997044361371742119478616244),(1395,4169450602750334599185),(1396,4169432588351825379376),(1397,1657452763560935472),(1398,9039999100583060857002),(1399,9150679567226287751366),(1400,129755929501835),(1401,4612122915974116999197),(1405,102816284008602),(1406,1441187618846277661),(1408,133606166577322),(1409,123159128031319),(1410,102816283836555),(1411,4464548965583463874585),(1412,1445681871819456526),(1413,1842004685268148230),(1414,133605831155925),(1415,792729753027223687),(1416,12550791322),(1417,133606166700245),(1418,1085463729074946190),(1419,119311374639250),(1420,8486322025257252274310),(1421,133603213615274),(1422,124258639757450),(1423,1049465169229701254),(1424,1040428282691272873),(1425,12550750355),(1426,1896072624640639014),(1427,1103514961828012178),(1428,1657454962584191024),(1429,571996609764109550677930729494),(1430,9150670557827942441133),(1431,1950085030084952078),(1432,1950152650117210126),(1433,8265082710607321956496),(1434,6899906535768877908119),(1435,98416425255046),(1436,8966135548799832473746),(1437,1896081971361939512),(1438,18438037404183536125165574),(1439,1040432681274704047),(1440,1085495065357689003),(1441,8523413684433464967302),(1443,69823804979450584575099014),(1444,1040455773166289031),(1445,1612398074918617126),(1446,1067476271821914268),(1447,1139544861177446556),(1448,6862837375892594237487),(1449,34154552728566677006131222),(1450,614073270923440272203678490671),(1451,139104060088499),(1452,1445681871819456550),(1453,132504104665261),(1454,1445686270402904102),(1455,127008760782983),(1456,8486511180284925698087),(1457,139102986543277),(1458,8597079050343285055622),(1460,4169319983513908494353),(1461,911186135677808726171221499951),(1462,927828394320977935),(1463,12322888959833724805134),(1464,13577312602188029493265),(1465,12617969311018801094687),(1466,132506319167658),(1467,3209985700644520189966),(1468,7600923336362504347663),(1469,106114953126063),(1470,102816149790890),(1471,102815747006603),(1472,102816149790893),(1474,139104865894573),(1475,1139547061408858292),(1476,824256600088977543),(1477,96217938935951),(1478,1116998273120755879),(1479,69823103782471361639809159),(1480,8966158068998334627974),(1481,133606166544550),(1482,133606233923750),(1483,101716571013289),(1484,121510397894802),(1485,9335169526511208620205),(1486,139103389049005),(1487,139103388950701),(1488,102816082665626),(1489,9150670554525783662760),(1490,136349643186265),(1491,1085495068646342832),(1492,36574175471427282584936465),(1493,139104396050608),(1494,102815747006607),(1495,102815948292235),(1496,138548934877277),(1497,1017926778034184330),(1498,124258371461295),(1499,138553498763357),(1500,102816753770665),(1501,123709286932626),(1502,36574175493945280184918033),(1503,1040455770549117063),(1504,139104932995244),(1505,96768768532615),(1506,139104060121269),(1507,828762948562706598),(1508,139104060317896),(1509,1139525618113028267),(1511,132506319184045),(1512,134702725243019),(1514,13577348635934797389872),(1515,111225640025577860217970735),(1516,134705611301043),(1518,5132056293794258388798277707759772),(1519,1121528814205984944),(1520,9187564032777598115985),(1521,136902151110825),(1522,977399328988913830),(1523,7896161342680993431751),(1525,6715425589180903932050),(1527,139104933011687),(1528,1085497817962438868),(1529,1121523865061171383),(1530,1008923974476701785),(1531,1117015867252736089),(1532,9150454355355390812312),(1533,134704335896755),(1534,106115221545133),(1535,96768768655499),(1536,8929061902373466046630),(1537,586850075887736166076705276042),(1538,132504104632497),(1539,128104850071694),(1540,238046347968526),(1541,102816485204115),(1542,134702725243055),(1543,13577943111084603473968),(1544,29319845686888028321480733),(1545,554662729721712285920464666768),(1546,128106460790951),(1547,106115154485424),(1548,1121496924677357718),(1549,13208337187767973437478),(1550,828762948898119827),(1551,114912791191690),(1552,106115288719532),(1553,101167351849095),(1554,75264635363083714307678358),(1555,9150666051479267508390),(1556,1099011914909589718),(1557,1062973769357050028),(1558,8966180596340978229422),(1559,72542670417323005469589663),(1560,8265069165717538734161),(1561,932341339932188806),(1562,1135039062660710570),(1563,869293696008708268),(1564,36574175471427282383609873),(1565,133056746537130),(1566,12550799535),(1567,711654513434615946),(1568,968375087236792473),(1569,1085495068780265643),(1570,139104395952301),(1571,9335169527061702672557),(1573,72543851081002966320513192),(1574,842273747646120104),(1576,914333540103209116),(1577,13872496542763753201720),(1580,7121285486199533084817),(1581,842274297670353043),(1582,896317493198766215),(1583,1094477526137757831),(1584,6899911046515666509959),(1585,12987516721075648659486),(1586,1139547057717436589),(1587,1139547609755197624),(1588,9298262511619103187123),(1589,102816619511955),(1590,1135039062660751530),(1591,5829819707764255350814),(1593,968375087236792467),(1594,1040432681274720431),(1595,8523238036351483216022),(1596,69823804974949733793865862),(1597,968375087236694151),(1598,1040437629345456297),(1599,136901614297260),(1600,616567892008974100318041473176),(1602,8486430115490425069607),(1603,1139547611097211064),(1604,85765866643483),(1605,1288115259294605326),(1606,1139547611231748280),(1607,139104932995265),(1608,9150620988537844391975),(1609,34155733486838173420216342),(1610,11437373169657520111647),(1611,36574175471422335386771481),(1612,1360181098931675174),(1613,1441214007528095791),(1614,2398346975798534291481),(1615,6899911046515666370695),(1616,1135039063398908045),(1617,1121502422369714342),(1618,134702725259445),(1619,1288072927291629590),(1620,2398328957001978265617),(1621,12550815903),(1623,1099011913835569335),(1624,227051231723542),(1625,792729753027199111),(1626,1824026575072108616),(1627,98967926202513),(1629,1040432681274515591),(1631,1288072927291629594),(1632,74962256293718159898493070),(1633,842259452384067718),(1634,9335156016812308357286),(1636,11843372707403870634032),(1637,932345739992227975),(1638,1121530463808970936),(1639,8892380109249002995888),(1641,132505044361386),(1642,1094498968627724434),(1643,1035927981732978822),(1645,96768768655375),(1646,96768768688167),(1647,1121529912375124149),(1648,963885233048445062),(1650,1085473625216540847),(1651,1139543212379472041),(1653,8523413689380864647334),(1655,1049465169229701263),(1656,227051231723534),(1657,1860019085119840278),(1659,13577312604388260708369),(1660,139104933011676),(1661,36574175471427284128694297),(1662,1085489020795486384),(1665,9335174032310597722319),(1666,139104395854000),(1667,7896026205551489368087),(1668,1292559484488859662),(1669,13557440685),(1670,455617245211614282398937899022),(1671,132503232192657),(1672,1139543212715286704),(1673,1139547611231355037),(1674,1139544311891157173),(1675,61149619872303442622764128263282851888),(1676,1121523314298642585),(1677,1085497264984948905),(1678,91284451184253434002137102),(1679,10552366373101231136782),(1680,616566985941803192001534238888),(1681,136345952133207),(1682,1982589),(1683,2064626),(1685,1020159311048953521966351392824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083882,get4 s2083882 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083882 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e9a031c4d90e99 0x1d8401987c116aa 0x1d82019c0470f6a 0x21e3da87c10692) (w 0x38e23e82f30d49 0xcc0c58183010d 0x1e12019c797008e 0x76c1824047803e)) (q (w 0xd9411e835106aa 0x21e32c867906c6 0x954686834d0f95 0xc5c3b086d30e0a) (w 0x178c68987c681d3 0xcc0d180e9062e 0x5a074c16b008e 0x323468b86d90a2e))) (q (q (w 0x6c42f187c70b52 0x261407580f905ce 0x19dc3f787ed11c6 0x5e1a583630ce6) (w 0x5a083c06d0ec1 0xd2c0838d0d00f2 0x62c02087610e6a 0xcc18b87b501d2)) (q (w 0x5e0b584db008e 0x323423b851715a1 0x11dc50e40e9916e 0x100403b88b7010e) (w 0x1e9c38287c704aa 0x178c26d817f0e6a 0x1042e182cd023e 0x11c00b831700c6)))) (q (q (q (w 0x122043c7610066 0xa343a98bc104f6 0x60c39487490696 0x18c02080870316) (w 0xc5c3b08047002e 0x161200bc7c10066 0x70c600404987d2 0x5c419b8362810f)) (q (w 0x14643f788170a36 0x41e2068ad10b8a 0x1cbc3598335165d 0x7862558a3c836b) (w 0xcec67841b5836a 0x6d41b189070ce6 0x1c1423e81070f8a 0x179416687c90da6))) (q (q (w 0xe6c51b410785fe 0x1e430586990782 0x5c427380fd01f2 0x1fbc34d887f130a) (w 0x12bc2f186730cf2 0xd2c09f89b506c6 0x1b43e4873508fa 0x11c02081070316)) (q (w 0x5c01987b50ec2 0xce0b584db0f82 0x2bf439a404780c6 0x1f2442b86b31006) (w 0x1e9c09a87050802 0x7c00b80470f0a 0xafc1fc8a8480db 0x27c44c884e70ea6))))) (q (q (q (q (w 0x12cc257880910fe 0x178c33a86790956 0x17841b188970eb2 0x1ca43ab834b08fa) (w 0x1e9c036818b0306 0x5c01980470f0a 0x5e00f87610f6a 0x5c12a80e10e09)) (q (w 0x1e5c3e08761008e 0x34145148b32802f 0x159a019c5570a96 0x47c3b885c306da) (w 0x2db422e882d0e0a 0x2d92023c4d709aa 0x2fec0f58475005a 0x310443b85d905ce))) (q (q (w 0x125c023810b062e 0x120c25b40478ec2 0x6c417582e680db 0x139c1e5806c81c3) (w 0x1b6054899109ca 0x18dc3f7861d0d52 0x21fc03640f98802 0x8ea036c4010c3e)) (q (w 0x19e432c83630666 0x179407c817100da 0x1b612a87c90082 0x38611e80e106c9) (w 0x11c416806d0e09 0x1d8426a8b6d0f0a 0x135c0d18155003e 0x20b2023c7c1002e)))) (q (q (q (w 0x22dc3e5406d8102 0xbac2f185e10f8e 0x19cc39a834b06c2 0x1b464587ef092e) (w 0xfec03240f98ec2 0xcf4272815f03fa 0x1834148861b0782 0xbac17c8c41097e)) (q (w 0xd843b8825104a6 0xd2c09f80fb06c6 0x1f2441687351322 0x19cc319866d0c5a) (w 0x1b464587ef0d52 0x7c3b0878501f2 0x11c0c580a7002e 0x5c26b874d0f82))) (q (q (w 0x148c2ed40178f2e 0x1ed407f8770803f 0x137c57585da808f 0x17bc44d406588ee) (w 0x3ee20a8d0481f3 0x26da07ecc5f0011 0x140a84107989a 0x31341a141358006)) (q (w 0x14ac29887d682bf 0x6d60d881b703f2 0x6ba0fecabf0685 0x14c42ed4237858a) (w 0xa362628b6284a7 0x31da17fc2370bf5 0x2d22182c0370626 0x157c4ec433389ee)))))) (q (q (q (q (q (w 0xc2414f8c40866b 0xcf633282d88677 0x17621a4c4f718f1 0xef42a5436d98d2) (w 0x135414682070abe 0x7d40f3850e8727 0xf0603187a6873b 0x140a1e4cb57170d)) (q (w 0xc9412943cb89e6 0xff62d685d884a7 0x1a6c0624407863a 0x6dc60d40c58d1a) (w 0x10f617987c88877 0x110e3b682f30f61 0x116e2cd86b70b39 0x27a42a383d10bf9))) (q (q (w 0xd0414882d888f3 0x12be4d283d28913 0x19fa25ac36f15dd 0x16542eb442b8856) (w 0x137e11381ae896f 0x100437b450583e2 0x14960c280168a37 0x322a2b3c13f02e1)) (q (w 0x1e143d3874d0102 0x170e63787528b7f 0x17ea2e2c47708e9 0xa22306c5b11402) (w 0x17f230ec1ab035a 0x65c00b462d93c6 0x18f60f282e68c67 0x136a329cb510f15)))) (q (q (q (w 0x4fc4fa46658216 0x6340c287370e9e 0x196430985be8cdb 0xf442a581fb0476) (w 0x17e40d785b90992 0x93c13f82790bfa 0x1d845b6855706d2 0x6340cb8185009e)) (q (w 0xda400b4671802e 0x12ac49d87c48cef 0x1fbc47186a909ca 0x6342df86878c6e) (w 0x65c49e8761030a 0x19c433b8017049e 0x2f2a338c7c1009e 0x6bc0198d051452))) (q (q (w 0xc7c2ab819706ce 0x17843f240338632 0x177c3c646778bc6 0x13a2efc6770f22) (w 0xce00b86710066 0x1394359863b0b7d 0x18c43364677927a 0x1c1c3f48c310ff2)) (q (w 0x19dc3d487870f9e 0x17e425585bb09ee 0x6bc2af84790bfa 0x1d8418c831f031a) (w 0x5c33883230066 0xce02786330a4a 0x11e62fc83d1123d 0x29d46288b0110c1))))) (q (q (q (q (w 0xc640d782070ab6 0x6341b48323063e 0x1acc2714631830a 0xec09b8477165e) (w 0x13240a8836f1002 0xb140fd8343026a 0x12845e885b90592 0x17e40d784ab0f82)) (q (w 0x2db412785570bfa 0x18c413f8279030a 0x1d84019818d032e 0x5c428d403b802e) (w 0x1964359861309ca 0x7ec09c823b165e 0x20b415183410686 0x2edc3e08b6d1a4e))) (q (q (w 0x63401d81af09b6 0x9fc13c8185049e 0x1d8401981970c62 0x9fc13c887d002e) (w 0xee01980170c62 0x146e1038c511a15 0x6141b481970512 0xec0198017031a)) (q (w 0x18c60c680168b73 0x1f0449e86171059 0x4a45b6847506ee 0x153c2468599032e) (w 0x3dc6288bb711f6 0xd0418c8a7509b6 0x614318887d040e 0xcc00b87610b72)))) (q (q (q (w 0x154442440f78076 0x1f141a28ad303f6 0x4a634381710272 0x1acc30a863b1085) (w 0x1d340948bb709ca 0x6343e08b6d127a 0x14940cb8369049e 0xcc01d80f7063e)) (q (w 0x17e2019c0170ec2 0xee13c8557046e 0x8b468584790bf9 0x3104027803b0512) (w 0x65c0c6818509b6 0x5c019830f06d2 0xa6c28d81ae8077 0x6141b484db1882))) (q (q (w 0xcc187803b031a 0x1994173403b802e 0x614187836903ca 0xce00b80330076) (w 0x334a01dc1e506d1 0x132427c83b900b2 0x30ac0d7818d0b62 0x103c682887104f2)) (q (w 0x155c2fe85f908ae 0xcc00b804f00b3 0x11e6376877081ef 0x17f42fc83b9123d) (w 0x65c144822d1a16 0x12ac23c451b86d2 0x6bc2af85fd08f3 0x13543da84d90e9a))))))) (q (q (q (q (q (q (w 0x1d8418c8323032e 0xcc07b86310a36 0x3de02787c1002e 0x18c0cb84791479) (w 0x5c0198c8f0ec2 0x1f0401984d50f6a 0x1d6c44a851a88f3 0x5c0198479031a)) (q (w 0x2c3da447981ee 0x3dc23c803309aa 0x1f1c12c80e881ef 0x1e142f187c50e0a) (w 0x323c0cb831f0ec2 0x2422074c01701ee 0x5c07b8479863e 0x11f420688328a4b))) (q (q (w 0x11c3e48705027e 0x1d343c287350f8a 0x13543da80e90a4a 0x136400b8197031a) (w 0x103409440e98066 0x18c094c7050da6 0x4a43e245258f8a 0x93c13f85248253)) (q (w 0xc7c3b080e906d2 0xcc00b80f7032e 0x2c02740e98f82 0xcc005c4d50f6a) (w 0x16401940e981d2 0x31344654059802e 0x9e402c88df006e 0x5c074830f06d2)))) (q (q (q (w 0xd0c45d815080b3 0x63402c851a81ef 0x5c074830f0066 0x9fc187836880b3) (w 0x146e00b805901d2 0x149642a88211915 0x7945f9812b05cd 0x16e6187836903e2)) (q (w 0x1c14369847d0a49 0x14963c287c50f92 0x14941b4824f0251 0x6340cb80630b72) (w 0x5c0748059061e 0x1ed43b080330a36 0x2c3e0803309aa 0x13d42fd400b8066))) (q (q (w 0x1f1a019c5b7002f 0x271202cc7850bc6 0x208442a40e9950e 0x1b4c38287c502e6) (w 0x4a626a87b508fe 0x135409480f30f69 0xc4464381910e3e 0x4a626e82330016)) (q (w 0x102c1e2c3c5133d 0x1fbc35484e709c6 0x1b4c3828a1502e6 0x5543e4819101e6) (w 0x2c5fb85e50f6a 0x1c7a205c4dd0466 0x102c38f451b8016 0x1374119800b0252))))) (q (q (q (q (w 0x6ba094c06309aa 0x67c13e82770066 0x14643e1403394ae 0x145c43888130f8a) (w 0x138c22084b3057e 0xe6c1fc80590bc6 0x283440486a906ee 0x18d43f789871066)) (q (w 0x1cd43c28985027e 0xafe2f2871f0f92 0x1ed415f80f30e3d 0xb9215fc4dd17ee) (w 0x31641a188bb187e 0x6ba205c369033e 0x12ce183830d18ca 0xafe26e82bf0816))) (q (q (w 0x2c15f83110065 0x137409484d50466 0xa0c0cf40338e9a 0xcc3cb412986d2) (w 0xafe2f187de8067 0x136a292c37d0fad 0x121c3d845b989ba 0xffc3e245e38e36)) (q (w 0x1fbc35484e70c2f 0x6ba318c82d0b7e 0x1aa427184ab188a 0x2e9431885bf0fde) (w 0x1374119800b0966 0x12ce18683070b72 0x20b42df86170d0d 0x4a41b4840b049e)))) (q (q (q (w 0x13742dc82330016 0x122c5a641298966 0x16dc4fd85fb0bf2 0x67c13b827d035e) (w 0x16e4094831106d2 0x4a626e82330016 0x24f220dc41b0e89 0x1922259c4e70322)) (q (w 0x9642bc823d0a3a 0x1c143e287c91036 0xf8c07680ef009a 0x238c38f817302e2) (w 0x1ab430a863b0d1a 0x12cc49e86b30d52 0x1374119800b0322 0x1362dc882d0102))) (q (q (w 0x6442b282791225 0x1340d7828d851a 0xc441868ba509ba 0x2c16682eb060e) (w 0x13609484dd0466 0x185431d8d1f0479 0x8b449e862c8967 0xa3626e828d0a3b)) (q (w 0x100438684870de5 0x78427184e50bc6 0x8cc0058289191e 0x644359828d09ba) (w 0x2ca43fe41e186d2 0x11dc25585db0bfa 0x7c449e84e709ca 0x1acc36b81e104fe)))))) (q (q (q (q (q (w 0x6441278b6d0966 0x8cc005804d06d2 0x1363a6812909ba 0x1e5a094c51915a1) (w 0x2b62019c033009a 0x2f742fe404d8616 0x159454c8279188e 0x172c2d18aaa83c3)) (q (w 0xbac35588090f92 0x93c3e8428d8622 0xa322dcc36902f2 0x2c2dc831117ee) (w 0x185426b84dd0466 0x1dc382428d8d66 0x6bc146818700ef 0x78449e84e6851b))) (q (q (w 0x295a0f0c4dd17ee 0x7841888c870a3a 0x136426b81870302 0x8cc005828d035e) (w 0x7860b583c109ba 0x5e4172829b00b1 0x135c0f083070c1a 0xda40bc863c83c3)) (q (w 0xcc3cb81e1061a 0x2c041158a2e8067 0xa3641687a483c3 0x261228ec1910e09) (w 0x1cc0b945b981e6 0x9e411b8d208b7f 0x1d32306c9fb17e6 0x2cc14644b38966)))) (q (q (q (w 0x11dc30687c48167 0x1b5c27384e500ca 0x2db412784b30166 0x1c1442a87c480cb) (w 0x137458180b2851b 0x11dc3068ba48167 0x192259c0b309ce 0x12cc1468ba51606)) (q (w 0x19626e82330016 0x2c03281910815 0xda402784dd0466 0x29fc0a4873e80cb) (w 0xa3413c81af189a 0x1ed4205847f0322 0x13541b484dd0e3e 0x1374119800b00ca))) (q (q (w 0x2cc2734065809e 0x2cc0c88bb08167 0x8cc0058ba509c6 0x2ce032831109ba) (w 0x18d413c893f0b0d 0x6440398173051a 0x14743e487b501e6 0x139c1fc871f035e)) (q (w 0x2c5fb84e3176e 0x135403184dd0466 0xbac18383110166 0x2c205406580ca) (w 0x2372059c2330322 0x31ec004428d9662 0x8f4153814b0362 0x301414488b91072))))) (q (q (q (q (w 0x2db40cf84db051a 0x1854119800b0166 0x5ca059c369049e 0x102c07981910da6) (w 0x2c031871f0f6a 0x16fa146c4d50466 0xa34059440b81e6 0x349a059c63b09ba)) (q (w 0x2cc18381af151a 0x19602780650d66 0xda40f28a551a4d 0x1960278065061a) (w 0x13942f183ff0ff9 0x32aa059c4dd09c6 0x194693804f0552 0x1de03b87a680cb))) (q (q (w 0xce01980650f2d 0x19613b82791279 0x1fd2146c02312b1 0x2e9419444b38102) (w 0xf5c26343298e0a 0x43c08980088a3b 0x1e3c2f087e68c1b 0x18ce0c88bb68c63)) (q (w 0x2092043c1ab010d 0x153a31ec08107fe 0xec4db46498422 0x58c528403b85c6) (w 0xb9c0f28c4c8ccb 0x2152336c36905ca 0x8b41444671917a 0x1a1e08089748cef)))) (q (q (q (w 0x295a347c52317e5 0x146448d46998c3a 0x26dc1598c008d47 0x1a9612c8ad08567) (w 0x143a35bc9850e69 0x1b660e186c183e2 0xca376c8650475 0x8bc650470386ba)) (q (w 0x8ce11986da8e1f 0x2eba36dc2cd0fa9 0x14ac074472b8296 0x1cbe06b880081d3) (w 0xe4a398c5311a41 0x6b462343938e56 0x1d1e1888ae48e6f 0x10923a5c27b17c1))) (q (q (w 0x8ac0d7442586e2 0x1d6630e8c168eab 0x1d1a347c4990d1d 0x2dba3a3c1ab03e2) (w 0x6ec46247678806 0x1df60e48c268edf 0x2ac2e481210b8d 0x1b5c36786211012)) (q (w 0x1c22055c40316e2 0x2aa090c7d704b2 0x80c12440ab8a32 0x21e18680868b8f) (w 0x26da310c5190da1 0x1c0c3e046cf9416 0x1bdc05587488da3 0x1d4c3ab87510e26)))))))) (q (q (q (q (q (q (q (w 0x1bda055cb6d0b86 0x4a63ab874f0252 0xd022e1cbfd035d 0x1e0662682e30482) (w 0x31ca3c3c1bb17fd 0x21432647898556 0x2e403481a08c9b 0xaa44a9895880d3)) (q (w 0x1e562f087848f1b 0x29da3d2c4570b3d 0x8140af47af92a6 0xa9c004415f868a) (w 0x2d641b142058686 0x1efe401884e8f6f 0x167a3e8c1830e09 0xa9c3d747d58866))) (q (q (w 0x1e1e13787868f5f 0x1f5e13781bb048d 0x270a3ecc55b1659 0xe41d947dd81be) (w 0x3742d040398a66 0x1ba426347df81b6 0x10ae217842a8fc7 0x1f963a98c970e25)) (q (w 0x92c12681ed134d 0xdbc2ae89ea8fcf 0x1f562d787d48fd3 0x1fd615584370b41) (w 0x2006427825710e5 0x153a36dc6db1a0d 0xf6c2a3482198a2 0x82c58c482587a2)))) (q (q (q (w 0x210e2ab89e89073 0x1472424c79f0ed5 0x1d4434451d884a 0x217e17a8b2a90af) (w 0x21961b78371098d 0x22433c5ad13a1 0x1f8a43ec08b0556 0x1f8e52084f707b6)) (q (w 0x220e200888d13e9 0x2522358c3d70d61 0x6ba442c3d707b6 0x9fc13c836707fa) (w 0x35c30c43fd8d62 0x35c340488d800a 0x226e0788c928d03 0x5ba45ec6170f4d))) (q (q (w 0x9d451448cb9146 0x23762ab8a2891a3 0x13dc1ed8a310991 0x133c3e049099482) (w 0x1b861b786e0921f 0x244e2ab8bc91291 0x1fc03d80bd11fd 0xd84645815d05f2)) (q (w 0x96c401863b0c5e 0x304452186b304c2 0x244c3e283ff135a 0x1cd43a6834b1912) (w 0x12ac3d387c90f2e 0x1b84020890909ae 0x26243e240bd89ba 0x2cc35688e30f4e))))) (q (q (q (q (w 0x11c40d782c3026e 0x7ac5c685170762 0x28e440989770b3a 0xe242a8855f0bea) (w 0x12ac52084f712ba 0x2f426284c306ea 0x6ba0aec041121e 0x2e9427142618b62)) (q (w 0x1fbc13a86a90016 0x1374441816f0e0a 0x2c468870485f3 0x225c43d8ba500ea) (w 0x93c26e82f9066e 0x3ac524847485f3 0x155c46e8a2705f2 0xbe626b874d0f4e))) (q (q (w 0xf0c58586c90aa9 0xdfc11a886b02e2 0x27a427984fd09fe 0x238c12d89890aa2) (w 0x2a5c31d868d0fda 0x146435986a90d5a 0x1d3417c87c5135a 0x1e9c3e487970f86)) (q (w 0x1314261837502ba 0x12ac48784d7017a 0x21e205ec0410bca 0x2daa0aec4710d02) (w 0x253a11ac84f0c22 0x16a43708909153a 0x1544524425b899e 0x26b435688e31312)))) (q (q (q (w 0x145c3e087a70f8a 0xe9c23a85a90baa 0x96c2628a230a5e 0x22dc2ea84cf02ba) (w 0xcbc25580bd0b52 0x3c42f840bd8082 0x104484891282bb 0x1c7a12dc4cf0dc2)) (q (w 0x1c1407882f9832e 0xffc64488831486 0x1f043e2874d0ee2 0x133c25584d70f4e) (w 0xdfe44d871e8697 0xd2e05e825b0695 0x17e413f827904c1 0x1b8a1e1c55711ba))) (q (q (w 0x1acc35484c399e6 0x1c7c05980f105ea 0x6343a687c10f92 0xdfe005837e8c23) (w 0x288c1e186110ee1 0x2f402084ab0696 0x170a1a5c4d7099e 0x42c187833b0442)) (q (w 0xbec18188fe8677 0x3bc40d807b043e 0x1c7c645857301da 0x2a5c19d863b11c6) (w 0x1d8452186b30d5a 0xffc4d68c890a32 0x1f143a687c30e06 0x24243d387c90f82)))))) (q (q (q (q (q (w 0x2f402084ab04b6 0x1ee1a584d7099e 0x10410fc3c31445 0x97212dc07b017a) (w 0x206c61c8a970606 0x182434483830a32 0x50c0a080ef0c06 0x1d44fa817307ca)) (q (w 0x64431d868d0e0a 0x13841cc86b30d52 0x2e9438f8a2307fe 0x1f243e087c50e9a) (w 0x1ec0c6825b0f4e 0x12ac22e84cf09ae 0x2b1a03dc041017a 0x16a445b89650636))) (q (q (w 0x1ee02080bd00f6 0x221205ec48f1125 0xd920a0c6e11212 0x13140a0425b8e2a) (w 0xefc0ee425d907a 0x179448484c90f86 0x1aac40486ad11c6 0x12ac3d383ff09c2)) (q (w 0x24e44cc41dd8f82 0xe943e18519103e 0x1aac40481dd1446 0x9743e283ff09c2) (w 0x1e9c3e480bd0f82 0x114c23b80410956 0x114c5a740bd80f6 0x1042d4849103bb)))) (q (q (q (w 0x124c511807b017a 0x106020807b017a 0x1bea03dc4cf0995 0x57205ec709036e) (w 0x1c943a98777036a 0x6d615189a682bb 0x9760b188ab068a 0x1e9217dc62b15a9)) (q (w 0x6d41a14303889a 0x17466141b5868a 0x145202ec84d0daa 0xbea19dc38f0396) (w 0x6ba17dc62b1986 0x3c4653434b8e56 0xe0e3bb87530e4a 0x5b6642816d0ed9))) (q (q (w 0x2df21ccc6a907c1 0xf4445a43bf849e 0x14742c343c387b6 0x6f40048b1f010a) (w 0x6bc13782470492 0xbcc4ab445d8fb2 0x123c33a884e891f 0x132e0408adc8923)) (q (w 0x32ba270cb6d0475 0x1ea28ec44d08ae 0x32622b9c2a91156 0xf6c358854b049e) (w 0xbc4440460387a2 0x115c4b2825c8c23 0x9761e184c714be 0x115c54989651901))))) (q (q (q (q (w 0xa8c403462f889a 0x1a26078889e8d03 0x113422b8a930fe1 0x6ba1fec3fd098e) (w 0x119c67e8a9304fe 0xff633283fd0fd6 0x1c7a22ec20d08b9 0x1d84005808115ba)) (q (w 0xa4415182ad08ba 0x131c22684570b3e 0x21943b887a7110a 0x83466e46b18fc6) (w 0x1aac3b0824f091e 0x14644d688810cf6 0x1d3435887c507fe 0x1f8c3e087c309ae))) (q (q (w 0x12ac3cb82f3099e 0x1dc402087850f4e 0xbac56e46b18f92 0x1d841b4871f0102) (w 0x6bc22e827f031a 0x167c14882a3055a 0x1994263844d08ae 0x21943b887a7110a)) (q (w 0x93c54b445d8fc6 0xdfc3b04665987a 0x11743e285190cca 0x133c3f187c10f86) (w 0x12ac35881810e9a 0x1043c287a700f6 0x2c921bfc7c90ee2 0x160432a84f30a2e)))) (q (q (q (w 0xf6c1eb86030a8e 0x17b4467445d87a2 0x5fc3a680811496 0x1e5c12b86110e3e) (w 0x17b422e87c48bdb 0x12ac1e18761036e 0x974005445d8f0a 0x11742638a5f0c5e)) (q (w 0x133c3f187c10f86 0x1e143e587a700f6 0x11761bf87710082 0x1f12263c07b032a) (w 0x9743b0889b07fa 0x1d3438f84c70f82 0xdfc22e8181031a 0x1e9c03d84ab0ee2))) (q (q (w 0x1e142b980410f0a 0x1043c2407b8082 0x6064518ca68083 0x216212ec6230ce9) (w 0x133c484437f97fe 0x321424843fd80f6 0x1eb43d585190eda 0x123a221c7b10886)) (q (w 0x3c40c0445d8a32 0x19d40db848e8923 0x220442787cd0ff2 0x9d4326448f85e6) (w 0x252445a8425077a 0x2c0d042758aae 0x1b840a084c904ea 0xd920a0c07b09ae))))))) (q (q (q (q (q (q (w 0x1a0c23a4275877e 0xb540d880eb107e 0x9d4339866310b6 0xa443e4820d05e6) (w 0x132422687d508a6 0xefe370807b0786 0x1f1424788810fa5 0xefc3b0800b0f3e)) (q (w 0x1e9c0a087710956 0x1e5c26783fd0082 0x26b404088be8283 0x1f4c648875704ae) (w 0x117443743bf8fc2 0x1d3c0db82570102 0xe0a22ec7cd0f9e 0x318a1c1c6b30c76))) (q (q (w 0x19e43f7887f02e2 0x11dc24a825b0ce6 0x108c12683b300de 0x9b40f281f103de) (w 0x93c09c82a3035e 0xd141a0838b0aae 0x83417d88b516fa 0x291c29681ae85f7)) (q (w 0x12561c484f71026 0x2374078824f113d 0x110c64287490e36 0x205c27044438eda) (w 0x96c0d786730502 0x152c12785b103f6 0x131e2ab88dd0bf2 0x117424783830165)))) (q (q (q (w 0x22043bb4383877e 0x110c26383830ee6 0x1d8400584950e2a 0x29341c983bd05f6) (w 0x135c26084c50956 0x1ec0a080411446 0x2e9440e41418f2e 0x1ddc5b486fa85f7)) (q (w 0x2e0444a43838e86 0x2dea1dfc8c704e6 0x8341a08b7d0546 0x10dc39786188887) (w 0xd0c07b84a9026a 0x9dc0d7445d8faa 0x107c05c448f84fa 0x1442a5805707b6))) (q (q (w 0x1b841a28c5102a2 0x12562a085f8883f 0x209426444c78b2a 0x7cc20f44e19462) (w 0x67c563848f06d2 0xa8c1568595098e 0x138437084d708ba 0x244c221800b099e)) (q (w 0x1040a086e107fa 0x30da20fc4cf00f6 0x8341a08b7d0546 0xecc0f5802e88bb) (w 0x17d42cd846708e2 0x108c05084c713d2 0xd40b18191068a 0xa8c42c81af0716))))) (q (q (q (q (w 0x131426b84cf1156 0x1174526821f1446 0x1040a0841f0726 0x7b4551414180f6) (w 0xe4e26789a8843f 0x25944a78a99035d 0xe4c22684531526 0x1041fe84cf0dc2)) (q (w 0xe4e03d81410b52 0x6bc1518163068d 0x258c54a855f0a82 0xe4c4ec8a230b52) (w 0x50603d80410282 0x1e321a3c7790da9 0x6bc30689590382 0xf0c2a589270422))) (q (q (w 0x242426483db07a2 0x1ec0a08a8d0a3a 0x10415488ab099e 0x2a8417240418282) (w 0x93203dc1af189a 0xa9c16f80090046 0xe4e3f387608283 0xf6e38e86db0e85)) (q (w 0x1da21fec29f035d 0xb462e441f8e2e 0xcf60db833c898b 0xeca263c5ab12c9) (w 0x752270c0270036 0x33bc12441d5804a 0x2b743b8451d848e 0x1ed421d87708a5b)))) (q (q (q (w 0x1d40b945738f86 0x180e10688208bdb 0x15e42bb82230a41 0x184616383268a43) (w 0x1d8203fc07f1409 0xd84175824f167e 0x68230cc3631936 0x31040cf462382d2)) (q (w 0x195624b81a48c5f 0x21aa332c4d51119 0x28841b2467591aa 0x1ac668481728d07) (w 0x1c08b46c980e6 0x32433f41178006 0x97409140c98882 0x76c59e425d909e))) (q (q (w 0x8ec061804b002a 0x18540b98171047a 0x274200ac2bd0c76 0x8b44c140c38b6a) (w 0x541b1444193de 0x5ba00ac80306ca 0x19fe0768123017e 0x386401861501c1)) (q (w 0x287a36dc14f1609 0x24944a646e387fe 0x1c5e18086351012 0x1c7631a8809142d) (w 0x8f41b2862906c5 0x18dc3f786570ce6 0x95c04081710dda 0x169c33082988c53)))))) (q (q (q (q (q (w 0x169e1ac8c9a8533 0x3412330cce709f1 0x1da62ab872b9a22 0x6ec171814105cd) (w 0x5436b4779841a 0x1e9668c84f88f3f 0x6923eac1c7107d 0x2143b1408b8116)) (q (w 0x1f8e0298c32810b 0x82c5d08935035d 0x1fe618a82e48fe3 0xb92019c0330f31) (w 0x18ac30148258612 0x180e26884d31766 0x19020fec88f03f9 0x2041c9462b8016))) (q (q (w 0x2994129439380de 0x1906653876084a7 0x2c5242dc3d10779 0x2c52432c1af0406) (w 0x6ba437c2691682 0x16d42ee81ed178a 0x89c2bf857d081e 0x22065508a748afb)) (q (w 0x27ba424c7151091 0x23544fa4885882e 0x30c442488d87c6 0x19e443f862c910b) (w 0x1ea4134875f11da 0x22145ef83f90e02 0x6bc2b284410e96 0x16dc54180c30f26)))) (q (q (q (w 0x18b600f82eb13a2 0x18b42078441035d 0x27440618a830b6e 0x4c609888708187) (w 0x2472316c14f02bd 0x161411389d909f2 0x2f12098c5570262 0x16dc2ec87018aae)) (q (w 0x1e12061c0c30262 0x155c5e441318d6e 0x30c3a5c4130d6f 0x151c1e789e88187) (w 0x22161348b808ebf 0x1762061c0c30f4d 0x228e2db889b9542 0x22ae18a81bb178d))) (q (q (w 0x143213ac20d04e9 0xc1245ac9cd0746 0x17c42d48bf8202 0x23466858a6914a2) (w 0x335246ac4d10f4d 0x3cc23048dd8292 0x13dc30148ff8902 0x1b1c603850e8c07)) (q (w 0x2dec12546c7984e 0x1fa63f4849e9213 0x201e31d880712e1 0x19ba3f4c7e90bb1) (w 0x117453a4919861a 0x17ec534820d0942 0x24643c0836888bb 0x169c2aa478197fa))))) (q (q (q (q (w 0x18fc30d86c500ce 0x8941b282bd034e 0x89620a858480cf 0x155647682750ec1) (w 0x141e2bf8507048d 0x139a2bfc5270b0d 0x1aa42e683650ae2 0x18d43f788090ce6)) (q (w 0x6ac0d682868b4f 0x8041328b7c8c37 0x18fe013839084cb 0x176a362c00b094d) (w 0x2a308c5d50c22 0x204584491b8336 0x10e248fc257109e 0x1684375892d81ba))) (q (q (w 0x30f249ac2a30686 0x1b04590493b845a 0x91a360c1af037e 0x1a220eac24903aa) (w 0x299445b468984ae 0x2546269800a927f 0x26e24a9c87f1371 0x17e24abc40d181e)) (q (w 0x2f145c3495d8942 0x77e0ef851e92bf 0x92c28883a30c7d 0x144629381bf0afe) (w 0x160412785171019 0x1fac541451f8b0a 0x6ac2ab85fd170e 0x18fe27c852710e2)))) (q (q (q (w 0x2eaa406c5b50bf5 0x4645cc497583ea 0xa8c2d885fb0b3e 0x261652e85868233) (w 0x231a226c44d1259 0x214c3cb492d8632 0x223603a888c90a7 0x424c3c47f09cd)) (q (w 0x31422f836b085a 0x139c354868d0d36 0xbf42f9401186fa 0xbf627b8b1c818b) (w 0xdae2af8aed1555 0x502216c7f306c1 0x50616f824d00ae 0x218222fc8530f09))) (q (q (w 0x8e22b2c1a90aca 0x163423045f384ae 0x18d440488a50b96 0x120407886c31522) (w 0x1fce1378b208b1b 0x118c232843f0861 0xeec107854e887f 0xce419b893088cb)) (q (w 0x214e07882f11196 0x21c2452c45102d1 0x1b22438cd0503e2 0x24c6382874d008e) (w 0x17e44c6c703164d 0xbc407888049323 0x9240f2883e932f 0xbcc48b4999841a))))))))) (q (q (q (q (q (q (q (q (w 0x9a44ae81ae922f 0x834693855704de 0x2abc4dc499b80b2 0x66c25585510f82) (w 0x2dec382893312ba 0x30f43e2824f04e2 0xefe1068341077e 0xd6c22b81550991)) (q (w 0x154411181e30bf2 0x1ab447185770af2 0xcbc25583c31372 0x78e15e840d09ba) (w 0x88e0f2814105cd 0x29a42fd828f164e 0x1a0c1b182eb03c6 0x1e5c692840d1442))) (q (q (w 0xd045888d27077e 0x1f14127820d1646 0x29c02c8c3d1336 0x2c9c5cb822283c7) (w 0x30f453485fb051e 0x83459183411622 0x16f43d285488447 0xd042fa84a1164e)) (q (w 0x4da2dec20d1646 0x2e5c0f78a750282 0x17e42af828f0356 0x224c24d84590b7a) (w 0x88c26084bd0972 0xefc05381e30f82 0x8341a08b111a4e 0x29e02c8c3d1336)))) (q (q (q (w 0x20b20a0c18b0dc1 0x4d4521811d07fe 0x4dc0c180eb0e9a 0x266c3e281391646) (w 0x288c3e084ab189a 0x6640a0837508a6 0xf0c5888aa10586 0x9b413381af1266)) (q (w 0x349c61e80a70e0a 0x2d402c820d0682 0x16461e80a70e0a 0x2d626a8046814f) (w 0x50602c824f1879 0x29d41068b970ef1 0x6ac4cc8b1100ae 0x31320c1c059041a))) (q (q (w 0x1d344cb877111a2 0x15c00480970136 0x29c38f8d2700de 0xd045888c3d0282) (w 0x16410681831646 0x72427c8b9e83c7 0x259c1694223989a 0x6c4111877105e2)) (q (w 0xd0414881e3107e 0x1641068d270306 0x60e0a080a70e3e 0x2b9c22985dd1749) (w 0x1f045a786e10a72 0x1f1446181890396 0x13b40cf41e382c6 0x9c4382826b03c6))))) (q (q (q (q (w 0x24cc0b184a11542 0x25742a88273068a 0x83461e834116f6 0x15c5c5815083c7) (w 0x24cc0b181e3049a 0xd0461e8b2316f6 0x5040c18797068a 0x349c02c820d014e)) (q (w 0x50606d87ba814f 0x1dc4626830d05cd 0xac20c1c6b101e2 0x264438185570c3a) (w 0x66c0cb87c103c7 0x60c38f889506d2 0x29c3b080090046 0x8440fd8d2700de))) (q (q (w 0x60c17c422380b2 0x88c002872f0ffe 0x504528834503f6 0x16403780a70ec2) (w 0x1c0c3b841838e9a 0x65435887c101e2 0xd140fd818d0e3e 0x88e02c80a70ec2)) (q (w 0xc441868b8500f5 0xa3e69380591102 0x58c3e0898d0bf5 0x60c11180db032a) (w 0x1bc05387610e9a 0x255c3e241839a4e 0x1b340f182a1180a 0x8ec32c881710fe)))) (q (q (q (w 0x1c141a287c103f6 0xda40c381750312 0x16403780a70ec2 0x2ef43e242239a4e) (w 0x1f245c38bab0aa2 0x1f040d7832103ea 0x624382871f14a2 0x61c0c2817506ce)) (q (w 0x88c1608d2700b2 0x25d43e241838306 0x1c145288259035e 0x29c3b0818702ea) (w 0x164693824f06d2 0x1c7c186852c85a7 0xbe61758895035e 0x294453481630281))) (q (q (w 0xb04169874d05f2 0xa440c1824f06d2 0x60e693805900de 0x6dc2a0839d0f85) (w 0xc341908771170e 0x349c0538761035e 0x1f02169c059040e 0x162c3828903033a)) (q (w 0x1f143e48add04b2 0x305c380831b0ee2 0x202432b823f05a6 0x1bb40b886350c6e) (w 0x29c3b087c706ce 0xbac1a1813903f6 0xd0410388950e3e 0x241403780591a4e)))))) (q (q (q (q (q (w 0x1d32169c0590686 0xda412781750dda 0xd0c0fd813905a6 0x1bc05387610682) (w 0x52c0a042d380b2 0x88c3ff809d068a 0x29c1b4824f015e 0xb4c0c1802500b2)) (q (w 0x79c16d81ce815f 0x60c01280af0447 0x88a057c0a705a6 0x190c02c4183804a) (w 0x1dc405a897a8447 0x29c3a680a5016b 0x135c3da42d380de 0x1dc438f82f981ea))) (q (q (w 0x19cc33182d512a2 0x1e5c12b877106ca 0x1f141698761015e 0x88c0f681f51756) (w 0x1c69380a701b6 0xbac16082b1000a 0x216c2fe40db8522 0x242a580990447)) (q (w 0x6bc31682070abe 0x36c15382c11a4e 0x146433d430d80b2 0x144c20187c306cf) (w 0x26401387050f4e 0x2bc3cb82570112 0x15da1dfc0a70ec2 0x38420185510dae)))) (q (q (q (w 0x20c02d87050a96 0xefc00480930422 0x1bc053876104ae 0x1f2402c80af0f2e) (w 0x20e5d587c480b7 0xc540f681f500b6 0x60c1758d27061a 0xb7402c82a7014e)) (q (w 0x8645eb405b81b6 0x192c32881b903fe 0x5c411d804b0c12 0x3bc07687ef102e) (w 0x38440286730dae 0x1f1412b884f1002 0x7b40fa87c91756 0xb3417581d7062a))) (q (q (w 0x242708a228127 0x17442e9885b07d6 0x17e42a580570282 0x81c2af83450bfa) (w 0x1c7c04981af065a 0x29c3b0832f1a4e 0xb04057879700de 0x36c16e8059054e)) (q (w 0x213a070c05b0e9a 0xd143e28139028a 0xc4c0d782070e6e 0x16c3a680e1062e) (w 0x16417582c101b6 0x1bc05387611a4e 0x2202dc0af0f2e 0xd1402b80db9846))))) (q (q (q (q (w 0xa9c10880da81c3 0x16402d82a701c2 0x21ec16788ce81b7 0x2d63b88257016a) (w 0x63c38288550f81 0x5041a240e18316 0x1acc09b847701c2 0x1644cb80150e3e)) (q (w 0x1d343b8805b00de 0x8c06d82b10586 0x2bc3cb82570036 0x2b72070c0a70ec2) (w 0x15c1a2414585e2 0x1f1402c80e10012 0x349c06d8b271536 0x2b6056813680af))) (q (q (w 0x29943e482f305a5 0x2740528411015a 0x1400380d701a2 0x1d340a2871f00ae) (w 0x1e5c03780a71a4e 0x1dc402d8291015e 0x254438f405781b6 0x1645d68056813b)) (q (w 0xf34021806680af 0x1b34054825f0aee 0x196440b861f0ce6 0x241c11d84031112) (w 0x1f1438282330f4e 0x2454d80890132 0x29c3b08d27164e 0x1dc4057879700de)))) (q (q (q (w 0x15c10881fb01b6 0x27dc04e404380b2 0x95c11d88170ce6 0x1dc43cb806f0ec2) (w 0x2bc02b81fb01b6 0x340c3af4067814e 0x18fc4388a9b170e 0x6bc03387c50aae)) (q (w 0x81c69380430542 0x138a021c05900ae 0x5437686b302b6 0x1f043e28257016a) (w 0x1cd4058819910e2 0x29405684770316 0x35c06881af0ffe 0x1d8469380050542))) (q (q (w 0x8440fd805b014e 0x1c7c02c8057040e 0x1dc4021874d028a 0x2bc3cb829101b6) (w 0x10f4427406780de 0x205c0238673092e 0x4dc12b823b0d62 0x2a6c011801b0f8a)) (q (w 0xac459380090586 0x1d340a2871f00ce 0x15c0fd82110086 0xa4402d80db0ee2) (w 0x29c3b08d2700b2 0x6e057879700de 0x4e4021c1fb0dd9 0x16402bc3430682))))))) (q (q (q (q (q (q (w 0x95c3a6801b00de 0x29c3b080af0f2e 0x297420780a080b7 0x3414127805680cf) (w 0x17f454d845700ce 0x1bc053876100b2 0x1f142ab874d0036 0x15a02dcd2700b6)) (q (w 0x5d41a1406784ae 0x6e02d80590036 0x1f1202dc16b0781 0x152c2a885570aee) (w 0x22669383e3076a 0x95c3e286611239 0x8445bf4099849e 0x2960538950813b))) (q (q (w 0x27f463b80a7020d 0x2a602c8207013a 0xd0c17081c11185 0x2be0e08110815b) (w 0x2a4056833f040a 0x2a602c809d13fa 0x2a463580af0011 0x30ea056c059013a)) (q (w 0x6bc2af8111039a 0x31ac14d8009015a 0x27469380a90682 0x30bc1b440a980b2) (w 0x1e5c17c892e815b 0x6b454d87c5015a 0x29d41488b270356 0x1d8469383411646)))) (q (q (q (w 0x29438f8059014e 0x27ba057c0a90ee2 0x1bbc26487c907ae 0x168c5938457043a) (w 0x155c2fe8a9b0956 0x1641788ab90f8a 0x1dc405387611a4e 0x1f0423f816b0782)) (q (w 0x1ed4052871f09a6 0x78c1a140b189ae 0x1e5c1b4818702ee 0x349c26987c10162) (w 0x2a402c80a70ec2 0x2d62d1821c8163 0x36e2c585910db9 0x3864fb87fb0be5))) (q (q (w 0x17f42a384d910b5 0x18a083c09d0aae 0x274693822302d6 0x33da088c54700b2) (w 0x8e438288170d9a 0x2b43e0824f04fa 0x3843cb818906d2 0x41c3e281110aa2)) (q (w 0x2c427c87c3036e 0x1c7c05387611a4e 0x7ec0548771014a 0x2b602c80af040e) (w 0x19cc2c8869b1421 0x1f12058c9f7125e 0x9fc38280770ce2 0x3861b4827d049e))))) (q (q (q (q (w 0x21c41e483ab0d6d 0x1e5c49787c50aae 0x1ed423f80f501c2 0x18c26b81af0f82) (w 0xd0c605829109a6 0x7ec10380ad029a 0x349c0548771015e 0x1640b580a70ec2)) (q (w 0xf02054c0a50e3e 0xbac3cb80ad9572 0x29c3b0816b0152 0x342a057c7c51a4e) (w 0x2f7c0d783df183e 0x13e431f80c313de 0x41c5e2895f0ba6 0x27604e85571536))) (q (q (w 0x27405784d30f81 0x27602c8d270152 0x6bc19082fb0f91 0xbac05285a3058e) (w 0x61c38284010152 0x16c04e81890f82 0x9644e08576814b 0x17ec3e285510956)) (q (w 0x10040528a9b0bf2 0x6240c387c10e0a 0x349c04e80a70ec2 0x16e02c820700b6) (w 0xd0444082dd051d 0x2740548059014b 0x2e944b7405b80b6 0x20406d8b76813b)))) (q (q (q (w 0x1f0426788d50f6a 0x4e43e484ab013a 0xb1c47c831b0bf6 0x2a607882eb0ec2) (w 0x604300882d0f69 0xe743e18519036e 0x1f244af87c50a82 0x7d419081ed1756)) (q (w 0x1f1c07880a9035e 0x16c3a680a70ec2 0x349c44a871f05d6 0x30843b88059040e) (w 0x2582054c059040e 0xd0c43f89330956 0x163416a81390cce 0x1f0441687b501b6))) (q (q (w 0x20413e819d035e 0xbd436486b10e0a 0x29c3b087c701e2 0x81c0fd805b0e9a) (w 0x1640548369049e 0x246c38f40af9a4e 0x2be3b880a7015e 0x1b2443b80f10e3d)) (q (w 0x7c413e87051262 0x16c3a680a70ec2 0x2a41b4824f03f6 0x30e05787c90ee2) (w 0x6440ce8c67169d 0x6bc14485b714e6 0x2bc3e48c8f0186 0x2a41b48207014e)))))) (q (q (q (q (q (w 0x19b2057cd2700b2 0x67438286c901d6 0x93c05787030f82 0x7ec10380a906d2) (w 0x16c3a680a70ec2 0x100c46a40a980b2 0x15442ab87c50aee 0x2a402d8c510a96)) (q (w 0x1b5a057c0591a4e 0xd1409c80af1076 0x1d3403980590152 0x654053876100b6) (w 0x1d8412781e30f82 0x2a45918341014e 0x2be38280591a4e 0x29602c80a90149))) (q (q (w 0x12ac2298ad90139 0x2c9c0788933169e 0x1f0438f877114ea 0x6440ce819718b2) (w 0x4e40528369015e 0x2a41a083451646 0x16c3a68d2700b2 0x2a654d861a814b)) (q (w 0xd045918a75164e 0x2c9c05482b0815f 0x30e078892e8153 0x4dc0c5819903b9) (w 0x1f1414580c30e3e 0x1d846938a9b0bf6 0x1e5c02d874d014e 0x66400540db814a)))) (q (q (q (w 0x1f1414580c30e3e 0x1d343b880a70ec2 0x386052879700b6 0x2e1c3af87eb0af9) (w 0x155c2fe88710c7e 0x2a415084df01c2 0x29c05280af0522 0x147a054c0591a4e)) (q (w 0x10543a087c905e6 0x20438287a71a1e 0x1d8402c805700e6 0x1e5c02d874d014e) (w 0x168c2ab824f014a 0x18aa083cd271536 0x1c7a088c6e1105a 0xd5464e81458332))) (q (q (w 0x140414981a70222 0x1cd40a880bb01c2 0x115c02b808102c6 0x1d842fc85fd170e) (w 0x93c3cb805b0e9a 0x186c1a181390422 0xa1c0f881d70516 0x1f1c3b880a9020e)) (q (w 0x349c05380af040e 0x32c2088c0a500b2 0xd8c3db867305a2 0x140414981a706aa) (w 0x30fc05d80db02b7 0x1d843e3873502a2 0x1e5c02d874d014e 0x8440fd824f014a))))) (q (q (q (q (w 0x15c0b1813900b2 0x1d8469385f502ca 0xd0c127805b0e9a 0xa1c0f781d70c36) (w 0x16410380a7020e 0x16d45d240db814a 0xdd43e0800b1152 0xe1c26883770f6a)) (q (w 0x59605b83f709aa 0x22440b286290f4d 0x1641978d2502aa 0x1d3400d80a70ec2) (w 0x1dc4052879700b6 0x59669385fb0272 0x15c05d815b01c1 0x36c0b2873502a2))) (q (q (w 0x75c088855d0a86 0x41c3e2828b050e 0x1d8405483430272 0x1dc43cb805b0e9a) (w 0x8440fd824f0f8e 0x29c05280af040e 0x343a02bc0591a4e 0x15c37c88f10e02)) (q (w 0x29c05280af040e 0x22202bc0591a4e 0xffc00a86950dae 0x1d3405387610102) (w 0x226052879700b6 0x69c10a8adb035d 0xbb417782970a02 0x11c64a887505b2)))) (q (q (q (w 0xc743b888770f6a 0x13ec27c8b9d035e 0x1f14344871f04ae 0x16c3a680571756) (w 0x1e5c0538761036e 0x349c3e38771014a 0x1fdc2b040a980b2 0x2a057c1b70102)) (q (w 0x2bc3d380bb89a2 0x1ed402382d90b1e 0x1c7c054832510ee 0x2eac3e282570d12) (w 0x2943cb805b0e9a 0x29c3b081b700ae 0x2a669387c70ee2 0x2be07882f105ad))) (q (q (w 0x13fc06dcc090d7d 0x3860db82d90b1e 0x11c083c4cf0015 0x2ec3d3808101c2) (w 0x2a428b80af0e3e 0x2943cb805b0e9a 0x1dc40538761036e 0x41c38f40a98f8e)) (q (w 0x1d34053804701e2 0x2a057c77100b6 0x1c140cc80bb814e 0x199c30980af0b7e) (w 0x1d8402d874d0152 0x3ec3d340e1814e 0x1a2465380fb8f8a 0x16fc38280e10e3e)))))))) (q (q (q (q (q (q (w 0x2a43338613015e 0x1e5c02d874d1a4e 0x1d840db8057014a 0x3ea054c771014e) (w 0x1c146938ca7109e 0x1d3405387611952 0x19cc052879700b6 0xb5c33386630c26)) (q (w 0x29c3b081b700ae 0x1dc4052879705e6 0x1cc43988ec815f 0x146404140e184aa) (w 0x8944f440838a2e 0x3ee2ab8d050832 0x121424183c70f65 0x202c49188010cf6))) (q (q (w 0x1f0407d87c504ae 0xbcc0708705099e 0x2bc0238083036e 0x13ec27c80a90f92) (w 0x1d3405387611a4e 0x1dc4052879700b6 0x95c341408380ae 0x2b2c53981ae8153)) (q (w 0xbc4179871f0f92 0x349c2558a690152 0x2943cb80a70ec2 0xe7c29040a988ee) (w 0x15e417682f305de 0x200c47183651936 0x2a427286b30d5a 0x1d843cb82570f86)))) (q (q (q (w 0x2c2054c0a5014e 0x20b438f87b5008e 0x29c3b083ff0016 0x13743b887970e9a) (w 0x2be3e380a500b6 0x1acc40189f70a35 0x137405780a909ce 0x29c3b080a50f2e)) (q (w 0x1482054c7710106 0xbb417986d706f2 0x21ec00a860f0366 0x11c0408875100a) (w 0x134426788d50f6a 0x16c3a682570ee2 0x1d8405287970106 0x20e05487c1014e))) (q (q (w 0x100c4cb81450e09 0x1d3404188d50102 0x2943cb825700b6 0x1f043b880a70ec2) (w 0x228c53a40838152 0x1ac417981fb0f92 0x23540238081100a 0x1d846938059099e)) (q (w 0x1e5c02d874d014e 0x20c23b8771014a 0x1d8412b80a90f82 0x20e0528797014e) (w 0x349c04187690f89 0x664382405780ae 0x125c25286c48107 0x29c054c49d0946))))) (q (q (q (q (w 0x1b5c5b88082815f 0x20e0408257002a 0x1345418b9d035d 0x176c28b80828163) (w 0x29c3b084d10f4e 0x15c18b80af0176 0x16c3a680a50f2e 0x148c27c80b08107)) (q (w 0x2bc2ed80830f8a 0x15c6938059062e 0x20c4938b868107 0x349c2ab805700b2) (w 0x153c1da83e6815f 0x23bc36681fb0d1a 0x27a43da855117ae 0x235426884cf0102))) (q (q (w 0xe42058c7c50a32 0x20d426784d11976 0x2ad41b980b10f86 0x16c3a680a70ec2) (w 0x2a3c3e480a50f2e 0x20c0578057170a 0xb7c45d40b19a4e 0xc1465d8a390012)) (q (w 0x16402b8a8f11be 0x1f0c3cf8bd68177 0x2044f485510176 0x16c3a688d509a2) (w 0x1f1412b8b850f92 0x1d840528797015e 0xdbc6938083014e 0x2c6053800b0162)))) (q (q (q (w 0x76c10b82bd0c09 0x1ac443a887b100a 0x24040803f0177 0x32ec00588d501d6) (w 0x2c427c8305117e 0x2a3c05787c504ae 0xcbc6938083170a 0x16c3a680a70ec2)) (q (w 0x16402b80a50f2e 0xd6c0aa81508107 0x85c15e803f068a 0x201405d81fb03b6) (w 0xcbc358887510f6 0x81c1758c9e807f 0x4e40258345123e 0x12e19781550c52))) (q (q (w 0x4d409e88410dd9 0xfc075804b0e6a 0x95c0408067054e 0x1a2c1db890e8097) (w 0x1a54004804b0c16 0x3bc00a86d70d66 0xfc07987b501da 0x95c0408067054e)) (q (w 0x29c3b080a50f2e 0x16c3a680591a4a 0x5602b80830e3e 0x541088089121d) (w 0xa9c01f80f30f6a 0x15c692808100ce 0x1d34041871f00b2 0x2943cb825700b6)))))) (q (q (w 0x1a200ac0a70ec2 0x7d428986d307da 0x70c0f6809303e6 0x157c27c807b18ee) (w 0xeec2a5864909a2 0x1d841978d270422 0x16402b801b014e 0x16c3a680830e3e)) (w 0x25c0a50f2e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2139948428184489377798),(5,15033811097),(8,282281462375986494279235788823),(10,16241270863),(11,76473745668175471400386712),(13,1982607),(15,1121528813870317752),(24,136904768684089),(25,1008911881928704047),(27,6899906536868456636566),(28,4888595568657767060404891605606545),(29,8486371569801828384942),(31,31073909383705756063085495679675711502),(32,133605495595214),(33,6309002671831384277006),(35,117659958239255),(36,1085497266461565104),(37,133054799724683),(38,1139547609419407541),(39,2064570),(41,932341341542989959),(43,1982646),(44,1982650),(45,1982623),(46,1094477526070435974),(49,1695774),(50,7600927850414807457873),(51,56523849616816649693028366),(52,37222603098597377640259602120770150536),(54,118200654356495),(56,1771099121151404851217),(59,113259361722383),(61,6899906536868590977174),(63,12507248283389276577802),(65,1982617),(66,842269349196734603),(67,8929264569304701395113),(69,67706930236360344661516423),(73,344396497433491677743146722887276586803214),(76,76473487080461820471156783),(78,74959009063205160005877782),(80,927837191354318991),(81,963870386419859607),(82,1982657),(83,1982639),(84,136903761707161),(85,41210936217151952041760599673294675998),(86,76468727491670855400153118),(89,106394622792125097779667036),(90,9039449585005080805432),(94,8486322008206566809616),(97,34154552728568326877601817),(98,1000352268206489895803994480665),(100,28110587807869520008265734),(109,197364417740814),(113,36573585126071831024336951),(116,1121523315976626345),(123,842270997457633426),(124,4612231005115496538168),(126,8965959894120512241802),(134,1094475325906346131),(139,963857191877664907),(140,1139544310750339253),(141,9298276039463032750258),(144,8855473062466562695215),(148,5030592226601097161536542526013470),(150,1121498024121827481),(151,255041945181199821217651351566),(152,1288131758478581782),(153,85770296369245),(154,86871888846983),(160,806231205188165775),(174,22747295570864065900159207174642895652196312236046),(175,842273746907775115),(182,422000318004268870413859115859993249964059),(218,1094477525533655194),(226,623993417178057513059625566343),(233,1360178899841269774),(234,8486322025807343861928),(239,33853797224871843798065196),(240,133606166577325),(254,133603213418630),(258,842273745968119942),(270,4464634536726975152184),(271,76473745663680668939722921),(272,824254950418882710),(274,1085497266461343889),(281,1080969473349263407),(282,4178651781483469062619582400233519),(283,134702188298408),(290,112713499254954),(297,1121528812057993369),(301,11807033199947460124720),(302,279801047644856420970621222932),(304,1139545412208001192),(306,106115422871725),(314,1441254696840339512),(322,102816283771014),(325,1080969475564880016),(326,8965959893569615552647),(332,307044495029234019142147137554),(345,599232499111769452597506064552),(351,133057014005819),(382,1094501716869857418),(383,1139531664017686696),(385,133605495578802),(404,12987624833859011608673),(409,1094501717473804423),(410,139104933011629),(413,1040455773166362759),(414,31131869222130632009891854),(419,133603213631627),(420,73450766901234358413500550),(421,842272097640358027),(423,7084252354570109820987),(429,37478951172067865624117276),(435,36574175471417937340334128),(437,9335146987069172457642),(438,623997043402050974995499638963),(447,73449143430113391803678854),(449,594266230811594686652995780634),(451,7674777890850203615367),(457,56524108173030384145260559),(458,569517707961641409315949715604),(460,1855545175393894479),(462,127008761127081),(464,102816082665619),(466,133606166700233),(469,136903225057464),(480,639006),(482,4575211410680483217436),(485,1612413468081176614),(489,15168282794),(493,963870386419859479),(496,1585329197751664719),(510,1094475326778867880),(515,1121529912375025817),(517,10551929449170048589841),(523,132506252378321),(525,133053390503966),(527,4665414777546453007189362027659311),(529,1080987069898670224),(530,1008923428546789520),(533,34759827421229969580310534),(534,2398346976348290105366),(541,108202698242195238399959087),(543,103375628089502813068115986),(544,1121528813870252205),(545,133603616317615),(546,8597191663976556691608),(550,121510397894811),(557,9003105606937009897652),(558,9335043399330477555887),(559,1441257446358351928),(562,124258706907275),(572,132504104542361),(573,436896997912944662),(580,11437823592292419944470),(582,119311441690777),(583,106114953126033),(584,23878351220449002249248793),(586,139104597336235),(588,1121528813937500377),(591,136904298930380),(599,8966135546051120488582),(601,31133086873890275574669337),(602,9150679567226287792326),(603,9187573050975391776947),(605,123709890822301),(607,1819489987075645487),(609,130881457249631660283256854),(610,109413756493959),(611,1121529912375287977),(613,23878351220450652120670233),(614,4169450606599229636687),(623,98967926169768),(624,8560262142083443318919),(634,75264635291046463315312792),(640,1823983689688825871),(642,128105185681579),(643,72846377854976078946623658),(648,596756922740528242234702028969),(654,8597218666330316988586),(658,8855473044873370263623),(681,842269348726972551),(682,1441254689458290705),(690,9335169526511208628397),(691,1288061931101593614),(695,1121528812326486185),(697,108207347321653600325328943),(703,1085494517749383337),(722,8265105211560008229007),(723,86744892178375571109584952),(732,10551929455767118389273),(733,1117027414004564148),(737,869295895233290408),(738,968389381894357081),(739,96768768712846),(751,16913416378),(753,9150512885652569923662),(755,1121528811319918761),(758,1288072926217814033),(760,1734183115005848895502),(767,1121529912039489715),(768,4464580488031405129753),(769,1094501718145065135),(771,34456525915544702910005266),(774,118209782145162),(775,529900602323420399103912361998),(776,75264192533143952200892568),(777,3514655),(778,3547439),(779,131947905556559),(780,11806956639300933394492),(784,36574175493948582008651855),(785,554663635604190545477605949580),(786,3514649),(787,3547417),(791,554662124151880725197011255440),(792,138555109621880),(793,1135030264352874589),(796,9187573042176412975271),(797,3547423),(798,34155733468823774910734358),(800,1288125156241432598),(802,1103480874954039442),(803,102816082608267),(804,124258371461259),(806,96768768483467),(807,222656742391880),(809,8855274904080005603375),(810,75263897389755017530163344),(811,3481903),(813,34456525915544701768908806),(814,213310893555784),(815,1819518576525467666),(817,3383607),(818,69521204589670402100715667),(820,3547447),(821,72846340956976084891861126),(823,106115221545129),(826,10588940058398791647246),(827,8855504605810728960144),(829,4169432579004432842800),(830,15838961803),(831,86448526675474818955157523),(832,133603213615131),(834,1441187618846343197),(835,828762948898070675),(839,75264524646616316373377207),(840,2951834876848101343246),(841,3514703),(843,3187027),(844,75264487577461392254812304),(845,3383639),(846,188572754477144),(847,3514711),(849,111225640025575111036100625),(850,4169432588351825109009),(851,1099011914909532372),(855,1099011914909311159),(856,1771099123350428106766),(858,12550815919),(860,1661885444017373222),(861,3449191),(864,8523413674537390538922),(865,3209985700644520189978),(866,8265118743802991411374),(867,614090803558139187331616596134),(868,1771099123350428106769),(869,4169450593402942357552),(871,8486331036855090684078),(872,123158255820847),(874,133603213631642),(876,1040455771018895529),(877,102816283877515),(880,123160135016604),(881,1445717609303179343),(884,133605831188693),(885,133605831123122),(888,2892111),(903,138554573168781),(906,1116992773347090489),(907,86749762600709384632279065),(910,10589570629969407311928),(917,139104396083376),(919,12550594707),(920,75264524651099022461124785),(924,9298239962829606625341),(925,8929061886975671803965),(927,842274297670418578),(931,76171514204247570341306537),(933,139104395862223),(938,130304208887976),(940,8855306450726129352848),(941,1139524517728985244),(942,100949475365906288218857546),(943,129757540393166),(945,842269349196734606),(946,1080959577744744497),(947,100949475365900790123339790),(948,16980517040),(951,842273747444818089),(958,74962256293718160435437736),(960,869297544769233071),(961,7896044219949998620695),(963,1085468127255666827),(964,1094492919300546707),(966,73450729886136376067539078),(970,1523837),(983,69520134534379144305860742),(988,1121530463943147702),(991,1950120765420929071),(1000,10671562768),(1002,842273747377438855),(1003,1085468127255675049),(1004,1117025214175502509),(1006,116010826260627),(1007,133605830647955),(1009,7637740269920173834383),(1010,4868169539872460803255099275468830),(1011,6899915548466227757198),(1012,1139547611298799800),(1014,3383655),(1015,3383583),(1016,6899893027717902352523),(1017,1085494515534741673),(1018,1094498968694874259),(1020,1121496924475957398),(1022,9150666047626010296409),(1025,3547457),(1026,2398328957551734079502),(1027,15975722638825163579417),(1028,3449209),(1029,36574175471422335386845231),(1030,139104932823253),(1031,36574175493949131160223792),(1032,299616552525258935523852427281),(1033,133606233923782),(1034,1040432131049119914),(1035,3383599),(1036,3247018815222519611406),(1037,36574175471427284195803161),(1038,4464634536726706651192),(1039,13872496542763753201752),(1040,1017916331532730524),(1041,1589814102325452822),(1042,824258249557745814),(1043,132506319282349),(1044,3579064711049407315982),(1045,3088743),(1046,1761358),(1047,824256599686439062),(1048,100617260703894),(1049,3579064711049407315990),(1050,9150666051479267770566),(1051,119311240405195),(1052,69520134529876093897367686),(1053,238046348001294),(1054,139104395927756),(1055,102816082608270),(1057,1139543212044173516),(1058,828762948495417479),(1059,9335147008512400974026),(1060,1116998272919207993),(1061,12550750235),(1062,133603213631658),(1063,1441214007528063023),(1064,9335174031209408135340),(1065,2398342472199376723993),(1066,1585329197751664657),(1067,10551893424771076136977),(1068,1094477525801844870),(1069,121509860958346),(1070,623996742240588306150480822446),(1071,571996609764109550677863374870),(1072,9150670557827942449320),(1073,132502896615563),(1074,1085466477988216974),(1075,9187573055923462799541),(1076,1288059732078305294),(1077,12322934001327489499150),(1078,139104596893867),(1079,1085495065290580110),(1080,139104395853993),(1082,1771099121151404851214),(1084,1139547611231568050),(1086,73448995856160250357997706),(1087,3514721),(1088,1089973926577488042),(1089,3579082724898160984081),(1090,132503701938349),(1091,3481935),(1093,3449143),(1094,2951834876848101343249),(1095,102814874558598),(1097,139103322218696),(1099,3579082729848245289008),(1100,11437814539463432650783),(1101,9187577545776241746090),(1102,2629943),(1103,2398324453952576495638),(1104,1544765462205054998),(1106,8117526775161846710412),(1107,2810143),(1108,3247018808627060531226),(1109,1121496924341788841),(1110,1292563332980850710),(1111,1040432131183337622),(1112,3579064714900986707990),(1113,227059754549262),(1114,8560329705974331482318),(1115,1139547611231617208),(1116,869297544769192109),(1117,12550815883),(1118,131955220553809),(1120,842260551895695494),(1121,102815008776326),(1122,102816149790886),(1123,132504104665263),(1124,1139547611231699122),(1125,2066283055127776673814),(1126,133606502359210),(1128,1139523967973204141),(1129,1139547611231748312),(1130,1843278),(1131,1085494517078286505),(1132,10551929466763308425241),(1133,1134992872366907451),(1134,73450582433783175621877915),(1136,132505715417264),(1137,3481969),(1138,129753781854347),(1139,1135039063399211180),(1140,1080987070167130256),(1141,1116994424628682904),(1143,34156139369243293977493518),(1144,7084382987553988771984),(1145,126456051392551),(1146,12550750259),(1147,12549775403),(1148,102816753819802),(1149,112713499369645),(1150,3579064710499651502097),(1151,12618117929806504124441),(1152,1693488165703065656),(1153,13872496542762679066649),(1156,869293695874416782),(1157,1085495067505270953),(1158,13872496542762075086873),(1159,1761376),(1160,15167873163),(1161,1139547061341700296),(1162,15167774859),(1163,4464404830053416173606),(1164,106115154436265),(1165,12953436313),(1166,139104396001450),(1167,34155069282441685553725471),(1168,102816149790862),(1170,16980344949),(1171,1139540460647669941),(1172,139104597450972),(1173,1360165705768886314),(1174,1085473625216508057),(1177,139102986346675),(1178,1094498968627798197),(1179,16980476021),(1180,16979501165),(1181,130304678682797),(1182,1080977169931051089),(1183,9335174031208602861721),(1184,1657454966879428688),(1185,837769598330101899),(1186,824254950418817166),(1187,1085494518957596873),(1188,9150670557827942711496),(1189,1116998273120706712),(1190,13872496542762007986201),(1191,9187577558973267247304),(1193,1932106369059225617),(1194,8486326530506415587462),(1196,1094477526070509718),(1197,1094477526070542490),(1200,1585320401323089945),(1201,1121530462063894697),(1202,136905573990569),(1204,4316799350066922192914),(1205,3247018815222519644182),(1206,824254950418858126),(1208,1288077324264357913),(1209,1094498968359362743),(1211,134156727935186),(1212,170976138674190),(1213,2066283061724846407694),(1214,1441220604597829661),(1215,9187573055923462873301),(1216,1085497268139204777),(1217,1121528813870252208),(1218,1085495067773632657),(1219,1585320400987488281),(1220,13577312604388730871887),(1221,1094477526070411403),(1223,1085494518957400233),(1225,1035925232752582790),(1226,130307363135666),(1227,2398324453952106733582),(1228,102816082632846),(1230,1139547609419391129),(1232,1288077325875011598),(1233,3579060207452397428761),(1234,1094477525802115206),(1237,1950088878576943126),(1238,1585329197751697487),(1245,1288077325875011610),(1246,13208413754460270772294),(1247,56523849319566429298876430),(1250,1121523315976634537),(1251,1040455771153162409),(1252,1121529913046130869),(1253,8966162581944348033224),(1255,1040455772629491847),(1257,1139547611231781084),(1258,9187577558973266985127),(1259,1121529911972389045),(1260,139104933011692),(1261,9298276039463033012434),(1262,4464634540575601393744),(1263,136905574064312),(1266,11437373169657520209951),(1267,36574175471427284195876889),(1268,129757540368588),(1270,193528073035864),(1273,4464634531777360658457),(1274,1288072926217846801),(1276,101167352135815),(1278,100615985488010),(1279,1292595222710714416),(1281,72846488431799447537066040),(1283,134702725242923),(1284,1094475876803010707),(1286,3247018815222519644185),(1287,9298253519815964197066),(1288,12618009843415447429145),(1289,792729753094414482),(1290,4464503924087350042638),(1293,129757540491469),(1297,139103053611165),(1298,134702725243034),(1301,102816216883354),(1302,9298276039463368556754),(1303,133606502359242),(1304,1139544311555875029),(1306,1139544311555612853),(1308,127008761258150),(1309,238046348001302),(1310,16980517084),(1311,1585335794821431325),(1314,1094477525197996179),(1315,1139544311555645621),(1319,12618036865563303231567),(1320,12550774938),(1322,1094477526137757862),(1323,136902151168176),(1324,8560329705972183711912),(1325,132506319446221),(1326,132505379938449),(1327,136903762043084),(1328,1121523315976560841),(1329,8560329705974532849870),(1330,136903761952921),(1331,1044962122311000233),(1332,16980345005),(1333,139104127451336),(1335,1441220604597854264),(1336,626472924366146514227314466984),(1337,139104932823221),(1338,1089973926376145066),(1339,842273746773524627),(1342,1121529912375042229),(1344,1121523315305275561),(1349,12550815917),(1350,133603213631661),(1351,101717107900569),(1353,1121529911972421813),(1354,139104933011682),(1356,139104597450925),(1357,16980541681),(1359,73450729886136926427553966),(1360,102816753819818),(1361,76473745663680668939780273),(1362,1121528813937164464),(1363,116562125742280),(1364,1017924578943811722),(1366,132505111208081),(1368,4169450602750603296816),(1369,16980345037),(1371,157240564899854),(1373,1121529913046376658),(1374,1121529913046393045),(1376,1099011913835520147),(1380,1044962121035997319),(1382,100067437764751),(1387,1288077324264349710),(1390,2066283061724846432270),(1391,139104530170037),(1392,139104530301109),(1393,9298280542513306992820),(1396,4169432588351825379376),(1399,9150679567226287751366),(1400,129755929501835),(1401,4612122915974116999197),(1405,102816284008602),(1408,133606166577322),(1411,4464548965583463874585),(1414,133605831155925),(1415,792729753027223687),(1416,12550791322),(1417,133606166700245),(1418,1085463729074946190),(1419,119311374639250),(1420,8486322025257252274310),(1421,133603213615274),(1422,124258639757450),(1425,12550750355),(1429,571996609764109550677930729494),(1434,6899906535768877908119),(1435,98416425255046),(1436,8966135548799832473746),(1437,1896081971361939512),(1441,8523413684433464967302),(1443,69823804979450584575099014),(1445,1612398074918617126),(1447,1139544861177446556),(1449,34154552728566677006131222),(1453,132504104665261),(1454,1445686270402904102),(1455,127008760782983),(1456,8486511180284925698087),(1457,139102986543277),(1462,927828394320977935),(1464,13577312602188029493265),(1465,12617969311018801094687),(1466,132506319167658),(1467,3209985700644520189966),(1468,7600923336362504347663),(1469,106114953126063),(1470,102816149790890),(1472,102816149790893),(1476,824256600088977543),(1479,69823103782471361639809159),(1480,8966158068998334627974),(1481,133606166544550),(1482,133606233923750),(1483,101716571013289),(1484,121510397894802),(1485,9335169526511208620205),(1486,139103389049005),(1487,139103388950701),(1489,9150670554525783662760),(1490,136349643186265),(1491,1085495068646342832),(1492,36574175471427282584936465),(1493,139104396050608),(1497,1017926778034184330),(1498,124258371461295),(1499,138553498763357),(1500,102816753770665),(1501,123709286932626),(1503,1040455770549117063),(1505,96768768532615),(1506,139104060121269),(1507,828762948562706598),(1511,132506319184045),(1514,13577348635934797389872),(1516,134705611301043),(1519,1121528814205984944),(1521,136902151110825),(1522,977399328988913830),(1523,7896161342680993431751),(1525,6715425589180903932050),(1527,139104933011687),(1528,1085497817962438868),(1529,1121523865061171383),(1530,1008923974476701785),(1531,1117015867252736089),(1532,9150454355355390812312),(1534,106115221545133),(1535,96768768655499),(1536,8929061902373466046630),(1537,586850075887736166076705276042),(1538,132504104632497),(1539,128104850071694),(1542,134702725243055),(1545,554662729721712285920464666768),(1546,128106460790951),(1547,106115154485424),(1548,1121496924677357718),(1550,828762948898119827),(1551,114912791191690),(1552,106115288719532),(1553,101167351849095),(1554,75264635363083714307678358),(1555,9150666051479267508390),(1556,1099011914909589718),(1557,1062973769357050028),(1558,8966180596340978229422),(1560,8265069165717538734161),(1562,1135039062660710570),(1565,133056746537130),(1566,12550799535),(1567,711654513434615946),(1569,1085495068780265643),(1573,72543851081002966320513192),(1574,842273747646120104),(1576,914333540103209116),(1577,13872496542763753201720),(1581,842274297670353043),(1583,1094477526137757831),(1584,6899911046515666509959),(1588,9298262511619103187123),(1590,1135039062660751530),(1594,1040432681274720431),(1595,8523238036351483216022),(1598,1040437629345456297),(1599,136901614297260),(1602,8486430115490425069607),(1604,85765866643483),(1605,1288115259294605326),(1606,1139547611231748280),(1607,139104932995265),(1608,9150620988537844391975),(1609,34155733486838173420216342),(1610,11437373169657520111647),(1611,36574175471422335386771481),(1613,1441214007528095791),(1614,2398346975798534291481),(1617,1121502422369714342),(1618,134702725259445),(1619,1288072927291629590),(1620,2398328957001978265617),(1623,1099011913835569335),(1625,792729753027199111),(1626,1824026575072108616),(1627,98967926202513),(1631,1288072927291629594),(1632,74962256293718159898493070),(1634,9335156016812308357286),(1636,11843372707403870634032),(1637,932345739992227975),(1638,1121530463808970936),(1639,8892380109249002995888),(1642,1094498968627724434),(1643,1035927981732978822),(1645,96768768655375),(1647,1121529912375124149),(1648,963885233048445062),(1650,1085473625216540847),(1653,8523413689380864647334),(1660,139104933011676),(1661,36574175471427284128694297),(1666,139104395854000),(1669,13557440685),(1671,132503232192657),(1674,1139544311891157173),(1677,1085497264984948905),(1678,91284451184253434002137102),(1681,136345952133207),(1682,1982589),(1683,2064626),(1685,1020159311048953521966351392824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2083882 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29dc0f98b8f0011 0x2260d481c318ee 0xd1453481630eb5 0x6c693808900f6) (w 0x2be02c80570096 0x316c058c1c10011 0x1ec3e4831505ce 0x13e43e18b9d192e)) (q (w 0x29c3b08d27015e 0x11fc02580a50f2e 0x13443e0882d0f6a 0x16402b80150f4e) (w 0x2c2057c0830e3e 0xc543fc82e7054e 0x313460c81ae8163 0x23e40d740b18162))) (q (q (w 0x5bc0448c770272 0xc0464b85a70f86 0x2ba044c0b10f92 0x3cc23f8089040e) (w 0x134441687c10f6a 0x1c7c02c80570036 0x1e5c02d874d0106 0x12c0538761014a)) (q (w 0x2582025c0150f4e 0x2fc000887f02b2 0x95c1b2825d0cf2 0x150c1fb408988fe) (w 0xd1410285fd0056 0x258427384ab07f2 0x31400040af88fe 0x1a6c230842f0a02)))) (q (q (q (w 0x2bc35986a91006 0xcbc09c808905ee 0x1f0423f80eb04ae 0x22603e807909a2) (w 0x25ac20484050855 0x1e403e80891066 0x13443e0847f01d6 0x19c153803e8113)) (q (w 0x3ac3da81170112 0x543d3804b105a 0x1f1c6938d2504ae 0x15c00d80a70ec2) (w 0x1d34041871f00b2 0x56052879700b6 0xfe45348871035d 0x11fc4b084e70956))) (q (q (w 0x1f14041871f1a4e 0x23440d7401b802a 0x1f22025c8711a0a 0x105c275880d0e2e) (w 0x6c3e084d10096 0x1c7c02c8057124e 0x155c05287970106 0x1aa469380150f8a)) (q (w 0x16c3a681730fde 0x8944938d0e8037 0x1cc04087050f4e 0x1d34053876100b2) (w 0x1f142ab805700b6 0x57a044cd27002a 0xfc10880990cfa 0x1ed4089810f0012))))) (q (q (q (q (w 0x1d8469280eb0036 0x1d3402c8057014e 0x155c052879700b6 0x22469380150f8a) (w 0x2a0426f8bde807f 0xed423b8ba50a96 0x221c35483e309ce 0x22404186370fde)) (q (w 0xfe441684cf0f82 0x249c025875f09f2 0x155c02c805709aa 0x26669380150f8a) (w 0x29440d7809318ed 0x13e404c81710272 0x1354493804b0ebe 0x15c0538761065e))) (q (q (w 0x1d34041871f00b2 0x155c052879700b6 0x22469380150f8a 0x3cc00d4015807e) (w 0x1c7c04480150f6a 0x5602d874d0106 0x14e41b883ad06d9 0x6e14d82a915c6)) (q (w 0x1d7a01fc2a90029 0x1ce41b1404b91ce 0x238c33985750f3a 0x1f3a02bc6370fde) (w 0x16e49e80599862 0x20e3a886c90e11 0x844044c9110689 0x26610685488127)))) (q (q (q (w 0x22ec052c72f0011 0x29e01f89f905ca 0x29c01f8a8b1841 0x31d41208c3a814f) (w 0x2f1460b82c505c6 0x102057c5f90b62 0xbac05a404189aa 0xc3c0208bf70b86)) (q (w 0x12ac05785bb0b86 0x2be48c85f90bfa 0xb8c058c29f0029 0x2ac205dc307016b) (w 0x17d460140bf927a 0x67c06a80cd0596 0xa7460e868705ca 0x5a431740c58012))) (q (q (w 0x244423284db00aa 0x16c416484f90a9e 0x33617281790bf6 0xb2c0b38127033d) (w 0xb940bc80cd0bea 0x12ac23280be819b 0x33414f893309f2 0x90406281c9049e)) (q (w 0x9c405d81c7118e 0x24640d78307182e 0xafa05fc0af0aa2 0x2fc3c580cd053e) (w 0x71c0e48241018a 0x305c46382710176 0x2bc48c81af060e 0x1f24057855f014e)))))) (q (q (q (q (q (w 0x2ee0b78756815f 0x1afa05fc29f1049 0x2bc02740c59076 0xc445fe40cd814e) (w 0x2b5c38f40e1819a 0x3b626a80630f6a 0x1afa070c0e10f81 0x177a077c5031476)) (q (w 0xb1414f8c25015e 0x1f0405382e519ca 0x3343e040af860e 0x29e053804e819b) (w 0x16dc236812b002d 0xc1c06680a7009a 0x24640d7404d815e 0x3002026c04d01c2))) (q (q (w 0x1d82057c1e5043e 0x1d82026c04d0da2 0x105c25340cd84ce 0x7c4c1845511c2) (w 0x3d423140e1999a 0x3142083c47f01f7 0xd041a2893302c6 0x1d143c18070821f)) (q (w 0x102c39941118dfa 0x44e39486f50e22 0x295a088c6530221 0x159c089412784ee) (w 0x44e11e86590c26 0x134095c4ed1479 0x56646a804c828b 0xec54f87470035)))) (q (q (q (w 0x1e0200dc31114ae 0xfc651403b8622 0xb4015895882b7 0x96012828c82bf) (w 0x1e5a0b2c8b30ce5 0x29d20b2c16506c2 0x11f440f4167835a 0x19e040806682f3)) (q (w 0x138a0c0cb5d109d 0xfc171418388fa 0xdf403a860e834f 0x6e617983668367) (w 0x7060e08315034d 0x76e13189ff13e9 0x1e5a052c3470149 0x20eec74d085a))) (q (q (w 0xcdc022800d02ae 0x5cc33f81250246 0x200c31d862706c2 0x3cc4b584610d42) (w 0x78e0208c2882af 0x2620ffc0050f5d 0xc842f340999276 0x37e06f8664840b)) (q (w 0x8d201cc3710071 0x53c3f8421586ba 0x8661378510842f 0x2720edc40303b5) (w 0xc2c538409d823e 0xe620e8038823f 0x268210bc091042d 0x32ca111c001008a))))) (q (q (q (q (w 0x30414c42258136 0x48c16a82bb0892 0x120407a82f5121a 0x1b7c35086690c4e) (w 0x146430042358d36 0x87212ac1b70473 0x19d40b9421d88fa 0x97e050802e84bb)) (q (w 0xd841cf82b903bd 0x202433985c90b96 0x18d43f7825104ae 0x204653880516ee) (w 0x249440e41df81fe 0x4c32d428787fe 0x32544f28351008a 0x19a41b089a11376))) (q (q (w 0xd6a009c8030c76 0xd9415c821b03b2 0x86e1278cda83b3 0xb52060c0c10c0d) (w 0x1fbc445867303b2 0x32740b788cb0c6a 0x6243a641d981e2 0x3cc0d94289809a)) (q (w 0x1ed438f87050f86 0x171c3b041b387be 0x17f2146c06f0102 0x29c026828f89da) (w 0x25dc0e18cc48527 0x100c00a84290366 0x1c140d78481142a 0xa4c2af87b50e3e)))) (q (q (q (w 0xa240ce81890336 0x1f2402684cf014e 0x13e458e41b382b2 0x31d42d881170482) (w 0x24cc2fd82e505c6 0x6cc1838759182e 0x66c0ac83df0ada 0x133c053819d0312)) (q (w 0x1f1208bc04d09da 0x29e08b80a7028a 0x56405380750e09 0x29e026819d0512) (w 0x2ba08bcc890f09 0x2be0d580a70622 0xc442958c8d010d 0x2762043c0af014e))) (q (q (w 0x49c60083690cee 0xc440d681a917fa 0x1c12057c0a702b6 0x22e40d74127833a) (w 0x2fcc22a869918d2 0x69c0e481c30bae 0x1f120a2c0a70622 0x8f440b86cd16e2)) (q (w 0x51428b81270362 0x69c0e4876116da 0x6740538311009e 0x49e0ac83df0312) (w 0x49a0a2ca57014d 0x6a093c145049e 0x49c02780a70076 0x6bc5fe82b28037))))))) (q (q (q (q (q (q (w 0xc445518087023e 0x4d44c9403b814e 0x6bc26f8bfd068a 0x27540f281890b6e) (w 0xc440a2803b034e 0xee053801b032a 0x7240ce8677051d 0x29c18881a703ca)) (q (w 0x106a01dc03b0036 0x2db4089867713b2 0xf7c0c4819d0222 0x93c05381950336) (w 0x1d8400d84cf010e 0x4460d881590076 0x21c08880af1895 0x277a057c01b0076))) (q (q (w 0x2bc5fe81af0b6e 0x29c188803b010e 0x1340538a570036 0x9e413f83fc8037) (w 0x1cc4347403b8036 0x13405383110d9e 0x177a026c01b04e6 0x323c026803b007e)) (q (w 0x29c52b801b014e 0xee26b874c8037 0x31b2026c9151331 0x9245f8822d05fe) (w 0x6fc1078915119a 0xcec40985150012 0x10dc23784330b3a 0x21e020897709ee)))) (q (q (q (w 0x299a026c04d1765 0x29e5e781af0a4e 0x2e7c17e89430235 0x6bc3be82030132) (w 0x2e5a057c4f7014e 0x152a088c5830a82 0x218c1348585183e 0x2eca089c55b0406)) (q (w 0x15ac4f4411f8126 0x5166368248824f 0x14142c04159922a 0xf4c2ac875f0b0a) (w 0x24441a28b3882b7 0x8fc0fd82fd000e 0x2041f286950c2a 0xddc2bf83f9105a))) (q (q (w 0x2e5440981b103ca 0x1d840d78527131e 0x27a421980a70ab6 0x135c3a6837309aa) (w 0x8f6049804e8367 0x28c40d98a0f077a 0x2c720d9c37309aa 0x28c42b5822b047a)) (q (w 0x8f61b984d513d2 0x28c4144c2a9009d 0x25ec3b8428f8dd6 0x1dc214bc0810527) (w 0xa5c14cc71f01e2 0x2124148829b8e9a 0x2260448b1c853b 0x9fc1b482eb0535))))) (q (q (q (q (w 0x1d840058291053a 0x27a42ad81af009a 0x8f4147882d1672 0x135c26a81b301be) (w 0x2c341b98371099e 0x37e2198abd0dd6 0x9c01687e7026d 0x8608484750042)) (q (w 0x82c3238cd716f9 0x11bc0438b428367 0xaa406f89db0b82 0x299c0f8837e810f) (w 0x1345a3420b837e 0x2e7425781af06ea 0x21c15480df09aa 0x166c2e78474810f))) (q (q (w 0x119c2cb85d8847b 0x2d0c1328327047a 0x45407481af0a1a 0xa3e26b82ad0552) (w 0x6841b4848f033d 0x994308419f8ba2 0x11bc2cd819f14b2 0x21641a5828f08d6)) (q (w 0x135c04380e9035e 0x68a043c2a9099e 0x135c132834b010a 0x21640d784cf0016) (w 0x21c005820b010e 0x22b46534085899e 0x13543d380f10522 0xaa43b885150362)))) (q (q (q (w 0x2c3b0838f0e3e 0x1d3426780850676 0x81c17e408589ae 0x7ac0d783431222) (w 0x1684237850d0a2a 0x13a042c4d5010a 0xcb2043c0851192 0x6c45782e50016)) (q (w 0x21c534811a81d3 0x143428a81eb035e 0x21e02085a108de 0x824466855f009d) (w 0x70c0d781cd0012 0x11bc21b82af0a2a 0x29a20cfc085010e 0x11cc173420b8082))) (q (q (w 0xa3e28785150ba2 0xa6e23585090bb5 0xb6c14d823d0a19 0x8f62cd828f05be) (w 0x70c17384730a29 0x170410581af073a 0x166c04380df047a 0xbd43e4420b833e)) (q (w 0x1bc38f877115ba 0x33143a68c2b180e 0xa440d781f7026e 0x309a11ec50f0b52) (w 0x16a411e81a902b6 0x6ba11eca3906ea 0x11ac11e81f516c6 0x28e4287851506ea)))))) (q (q (q (q (q (w 0x37c02084d709aa 0x82c59c80d701a2 0x67c2cd8087010a 0x6fc10982fc810f) (w 0x2e7c0e740d18352 0x135404380d1035e 0x82c59c8007000a 0xbf2043c085033e)) (q (w 0x21c02740d18406 0x15c6454085810a 0x8cc5b6874d083e 0x245403480e702d2) (w 0x2c7400380931222 0x8b43aa822f06d2 0xeac1d889e90aa2 0x145c0d4853906de))) (q (q (w 0x68202bc7610016 0x7c4005806986d2 0x1ee42e88057035e 0x133c02080df010a) (w 0x27a2043c4d509ae 0x2db405c806b0e1e 0xa6412e406b80de 0x1854479823e8173)) (q (w 0x151c2a889890dae 0x1d3441680b9076a 0x21c3e0806b02ba 0x6bc0fd81f703e2) (w 0x1d8402b8c350096 0x37c02084d50016 0x145c26b84cf010a 0x752025c7b90ba2)))) (q (q (q (w 0x1ae0d780578406 0x21e26a811f009d 0xf542a3404b8096 0x247c3cb40b987ba) (w 0x135c41687c50e9a 0x30d40fd82eb0642 0x250c109415d8352 0xbc30a892a833f)) (q (w 0x93c0f281ef0d66 0x5a45db806909c6 0xab44d2833f01ce 0x11b423585a1033e) (w 0x5742ed847708ce 0x49c0fd80b90f82 0x10426a81a9186a 0x1d84267800b01be))) (q (q (w 0x26b2034c4d7010e 0x576416886b0de2 0x5740cfc0810f4d 0x6bc103804e82bb) (w 0x1f140ae87c08343 0x39c0b48bb70076 0x1c48883b500aa 0x1a40d08b1d0a9e)) (q (w 0x12c043800b0ec2 0x133c26a80df0082 0x20b414c8c928097 0x1d340b48bb70f8a) (w 0x39c3e081270172 0x2c3b08207067e 0x10dc049811f163a 0x46c2e089db08b6))))) (q (q (q (q (w 0x10426b84d50096 0x6ba025c4cf01be 0x217410380698382 0xaa43578b1d0012) (w 0x2444311411f8126 0x10409382130172 0x2c07384d70036 0x12c3fa811f099e)) (q (w 0x57626a80df010a 0x82411481530c45 0x135c00d804102ba 0x47c267800b01ce) (w 0x37c042804b0fea 0x154311411f89aa 0x47c58e854f1222 0x10426a800b01ce))) (q (q (w 0x6c3fa84cf01be 0x1e12025c4d70096 0x21c02540e79916 0x21e48881528097) (w 0x47e10181591639 0xe40d24153835e 0xdd452f838b02b3 0x135c267800b040a)) (q (w 0x27a42ad81af01be 0x57626a804b02b6 0x68621b82ad0b41 0x1acc017861503a5) (w 0xe419480a116da 0xe2c23384710f82 0x5741ba89db006a 0x84c0fd81a10012)))) (q (q (q (w 0x156c0d780df163a 0x2c26a815b13d2 0x135c0258761099e 0xd4108804e806b) (w 0x24444c5804e82bb 0x2fac08d41cf806a 0x74c10281a483a7 0x135c233846f0072)) (q (w 0x133c00580071222 0x156c0d780df06ea 0x12c26a815b13d2 0xe601a81cf02ba) (w 0x176c23a81ed0cd5 0x45401c89db14be 0x1c1ba8533039e 0x135c00580350006))) (q (q (w 0x6bc04280df099e 0x12c0ad89e90ab6 0x29740d2403589aa 0x170412982050ade) (w 0x135c06f84cf08b6 0x6bc01a804d04de 0x12c0ad89e90ab6 0xc4c045403989aa)) (q (w 0x133c26b8bc70012 0x92c00d87870fea 0xd413780390376 0x56c4f4855b035e) (w 0x27a01ac04b09aa 0x16201cc005000e 0x12e1b4827700ca 0xe202cc2b70cb5)))))))) (q (q (q (q (q (q (q (w 0x9bc124851d130a 0x2c08582208073 0x9b40d24065899e 0x1e7417987e08117) (w 0x25041b4410b8eee 0x19bc0d7415d8bfa 0x20ca0e7c00b173e 0x32240e9c299174a)) (q (w 0x1e9c0e7803b0c2e 0x1e1426a84cf006a 0x185431d8d1c839f 0x1b5c5b680ab083e) (w 0x9ac3e2815d0ec2 0x6bc1b4893d049e 0x73c534818d0322 0x21402084d709aa))) (q (q (w 0x2ae22d85a3006a 0x2c18f8b9f035d 0x1f0c40d87c882bb 0x5743e286170e3e) (w 0xd43d380ab05d6 0x2ae26a84cf010a 0x15444c485190f91 0x1b9447187c30bfa)) (q (w 0x1f0c62987c882bb 0x5763e287a702ba 0x1f243cb82f30ee1 0x2ac22d85a302ba) (w 0x21401a804109aa 0x210a055c4cf0f82 0x2e94310415b82b6 0x5763e187a70f8a)))) (q (q (q (w 0x6bc03287c90f82 0x56c4f485510abe 0x2ac55984cf09aa 0xd40ad80850082) (w 0x2ae01a8a9509aa 0xd40e7c04119f1 0x1e84061872683ef 0x2b72061c77b0fc2)) (q (w 0x82e3b5871916f2 0x8a601a80410bf5 0x2ac267804d0015 0x135c07b422f89aa) (w 0x1e72119c0ab0342 0x1e6c3d0871919f6 0x1c7211ec7990f26 0x247c0b887e10ffa))) (q (q (w 0x76438d425d8102 0x179411e825d0eda 0x1343b041d99092 0xdd20ecc32f03b2) (w 0xa1a0acc56302b2 0x1d5c3898753090e 0x21240ec87490e9e 0x4e42fe815502b2)) (q (w 0x5661a081fb0686 0x1d4c37b82f51751 0x1d443a187570e26 0x7bc12f41d98e9e) (w 0x29aa0f7c26b03ca 0x2eac12ec4230766 0x7bc1b481f503e6 0x22ec00481590322))))) (q (q (q (q (w 0x135c11782330bfa 0x21406f8041099e 0x2ac0d084d5006a 0x165c237847103ee) (w 0x20bc4ac41598452 0x11c4114859702b2 0x84404441598156 0x21641c58a6a83df)) (q (w 0x7be26a80df03de 0x8a601a80ab0b42 0x1dcc390839315b9 0x1c6a119c2eb0f52) (w 0x1eac3d687b11036 0xec11982930726 0x15741ba83b307f2 0x135401a80df099e))) (q (q (w 0x3ac17580850156 0x1354084815b03ee 0x2ac4b985a10522 0x241148475006a) (w 0x45212fc0ab0342 0x97c00186470016 0x7cc2fe822908ea 0x133c26b81e703ea)) (q (w 0x25cc0d080350082 0x1f3a114c0ab02b2 0x97e3a787a9123e 0x1eb43bb84cb0e49) (w 0x8f412f82150ea6 0x15440ad808903f6 0x21243b085170bfa 0x133c1b4824b03f2)))) (q (q (q (w 0xa4426a80350082 0x8a404281f70b42 0x45400e80230052 0x6840ac8973045e) (w 0xeca10ac4d70156 0x15741458375016e 0x17f406f84d502b6 0x9720adc041006a)) (q (w 0x17f40ad827f04fa 0xd406f8041099e 0x45400e847309aa 0x2ac0d08973045e) (w 0x135c0ac821503e2 0x74484808a803b 0x4540148023042a 0x68426784d7045e))) (q (q (w 0x76055815912e6 0x22e05584d50099 0xd42fe81ef0155 0x7423a85a10082) (w 0x4d40d9401d82b2 0x574061411582a2 0x5663f287568187 0x8f412f80c30ea2)) (q (w 0x2c2fe85511092 0x5b40b840c38ec2 0x185431d866907fe 0x172c40e86e70f8a) (w 0x1c9c078833c82b7 0x8cc0ad877b0fb6 0x79c017806f0076 0x2694061836905d6)))))) (q (q (q (q (q (w 0x1354470808903f6 0xa44235846d08ee 0x2ac4b9859b0b46 0x1d840208035010a) (w 0xebc26b84670b42 0x37c045800b0952 0x30e00e84cf03ee 0x2124339825b0479)) (q (w 0x28411d827d102e 0x7ec4d2802f00de 0x93c3b0800b0112 0xebc061883d03ca) (w 0x22c00584a906de 0x11b423585a112e6 0x133c26b801d08ce 0x135401a808501be))) (q (q (w 0x6ba00ec1f70156 0x10401a801d14d2 0x1c1447e8128803b 0x135c3e287c3105a) (w 0x30c44464035899e 0x1d3c3d487cf0e0e 0x11dc0b08020810b 0xed40d28085006a)) (q (w 0x93c1338d0b03fa 0x44c5c08265022a 0x16640d784cf09aa 0x7409c84d7055a) (w 0x1fbc65f40218552 0x8f41b28673105a 0x133c3a684d51092 0x1a44416403589ae)))) (q (q (q (w 0xd4025819116da 0x31441b789490e9a 0xed402f8c1f077a 0x1354127822d1a16) (w 0x133c1a2813909ae 0x21612b87c48097 0x13543a680350416 0xda45d1884909ae)) (q (w 0x2c3b0832b0096 0xa440d784cf0042 0x13dc1a281390552 0x19544a74021803a) (w 0x342c02f83bd06de 0x994442826709ee 0x6bc26784d51702 0xd1400e859509ae))) (q (q (w 0x2ab40d240358042 0x124c12283cf0a72 0xc9c2ec85d714be 0x307a025c4cf09ae) (w 0x8c42c2854b00a2 0xba028c2790ab6 0x28401e846d08d6 0x241b78191129e)) (q (w 0x135402f83bd18a2 0x133c005834509ae 0x20b414b874c805f 0xbac1d3847501d6) (w 0x297c1b485d5129e 0x14401788fb1a16 0x135427b81d10096 0xab42cc8291035e))))) (q (q (q (q (w 0x2c01083450552 0x165401a8761099e 0x6bc10384d7003a 0x1702010c1af1516) (w 0x84027402f88aa 0x860d7804114d2 0x13a01ac2f314dd 0x334382403d8bfa)) (q (w 0x12e0408075051a 0x2514306887d05d1 0x2c3a028c0210376 0x15042fe405f84da) (w 0x7402082470117 0x1e3a050c02104da 0x1f1438f88531036 0x1e5c3b887c11092))) (q (q (w 0x1f143d383ff0f86 0x2d2c23a40ab8f82 0x157435d848d0f86 0x62c07385fd0c6a) (w 0x150412440c38206 0x2ac061806f0bfa 0x133c26a874d09e6 0x2421b84d70082)) (q (w 0x32345d581b100be 0x13dc05081eb03ce 0x9b43268051003a 0x841368c3d0042) (w 0x9b461e804e80a3 0x1472028c0510042 0x17e2c285870a82 0x13a050c48b098d)))) (q (q (q (w 0x258c53540ab95f6 0x1042d489d30142 0x98c0dc40c38042 0x1dc43e187c50f92) (w 0x30c27b87050f2e 0x20a2066c051003a 0x4e408480270b8a 0xd0458881fd0b32)) (q (w 0x17ac4a940df841a 0x98c1b186cb0cf2 0xd6406f87348207 0x1e1438f89990206) (w 0x1d413185e1132e 0x1e9c3e587c50e0a 0x3343cb87c10ee2 0x133c00e802109aa))) (q (q (w 0x2952066c0510076 0x37e0dd876f03da 0x22ac17181f1096d 0x40e0dd81a918fe) (w 0x1f0c38f89e70f91 0x1f1400e84f70213 0x1e5c26a84cf00b6 0x33403287c10206)) (q (w 0x7401084d500b6 0x346a032c4cf00a2 0x6ec3eb8bc70a82 0x27743e440cd84de) (w 0x211c2d1847508ee 0x834020804f1252 0x2f0c01385170f82 0x15042a2809f0b06))))))) (q (q (q (q (q (q (w 0x13541238bff0496 0xb62013c4cf09ae 0x166423a80eb12f2 0xea43b880ab0522) (w 0x9242108a1300de 0x1d342a085590072 0x6f45d585830cd6 0x135c01381b103d6)) (q (w 0x9bc066805f084a 0x7427b802100ca 0x9e267805109aa 0x7429881111549) (w 0x9a01cc02104de 0x33402f803907f2 0x13dc010806504de 0x15543824027803a))) (q (q (w 0xe619486b31006 0x133c005884b03a5 0x14626b874d009e 0x1dcc3908b610921) (w 0x1504028805f8f52 0x13545d585830e9a 0x212427b84d70ec2 0x3242032c4cf0016)) (q (w 0x18d406389691676 0x329c14b85f104a2 0xa640e980810d62 0x14419781fb0f4e) (w 0x1d343cb805f009e 0x212426b876109aa 0x14cc48984cf0016 0x840eb80650a2e)))) (q (q (q (w 0x146013801d09ee 0x1962a0884d009d 0x13a04fcbab0b06 0x7d42998a551226) (w 0x84028809f03d6 0x13a028c01d09ee 0x2a7c36785951252 0x201204fc1ed09ee)) (q (w 0x21243a687970532 0x93c1408b6d013e 0x8402084d500a2 0x1d84267800b003a) (w 0x152a028c4d7004e 0xd0c41b81390086 0x297c2ac804f0b02 0x175c2ed8b6d0b2a))) (q (q (w 0x135412781ed0502 0x284298801d09ae 0x1c12021c0c30042 0x164c23a80eb1952) (w 0x297c1ba89650746 0x160c1758a5d0ab2 0x1e5c0218aa50b0e 0x9c3b0801d0e9a)) (q (w 0x84050853109ae 0x21c4032404380a2 0x74010804307f2 0x16140f8858080a3) (w 0x20b447a829680cb 0xa6426b874d1092 0x1d84298874d009e 0x135c26780270016))))) (q (q (q (q (w 0x14400e854110e2 0x8402183f900ca 0x100401c86fe813f 0xe6424874d00be) (w 0x13c01c8a5f0bb5 0x161c0f68281105a 0x1942ac8051013e 0x135402183f910e2)) (q (w 0x1d8400e84f70042 0x135c26780270016 0x10e04287968073 0x10c3b889970e3d) (w 0x10e26b874d0f2e 0x135c021806d0e99 0x1ec42f18c968087 0x1463d587ad0e36))) (q (q (w 0x1d82032c3ff0211 0x133c013800b0086 0x1943e240438072 0x133c01984d500a2) (w 0x2c00e84f70f82 0x1d8426780430072 0x2f92013c0c3004e 0x18e2019c96513aa)) (q (w 0x16543fc82e308da 0x6a400e8c7f0066 0x84447240338042 0xdcc2b5804f1316) (w 0x11c4306859f0b82 0xcc01080270352 0x7427b80390086 0xa2402180211062)))) (q (q (q (w 0x2662013c043004e 0xce0b9876100de 0x2e9414c882309cd 0x91c3b0805f0f4e) (w 0x26042c3854107f2 0xda417581e703ea 0x13dc13f84cf09aa 0x6c00e8021040a)) (q (w 0x8423c803b004e 0xc7c3374039804e 0x9c01084cf0016 0x1aa45d283e08087) (w 0x17e07380518fde 0x196010866f004d 0x104032808b172d 0x17a032c01d0042))) (q (q (w 0x1f143d387c10102 0x133c02184d50076 0xa64653405f8072 0x1e9c3e081d900a2) (w 0x135402f81910f8a 0x30c01c84cf0086 0x6c3b0801d09ee 0x14603284d7004e)) (q (w 0x17ec2fe85951329 0x14600e804100a2 0xc842ed81f106d1 0x2484037886880bf) (w 0x1acc3b0863b04d6 0x17c23b84e70c7a 0x6c14c8771009e 0xbd467d405f8e3e)))))) (q (q (q (q (q (w 0x22f438f805f0f92 0x1e9c3b887c30f8a 0x10c01c84d50036 0x13dc0108051004e) (w 0x133c3e0803b003a 0x1042fd87ca803b 0x842d887ca8043 0x240c38f4021803a)) (q (w 0xca43b886ab1012 0x8ec50380e6804f 0x2cc35986150c76 0xa0c3b08bb70102) (w 0xda412782710322 0x168c2f28027058e 0x13a013c7a70b5a 0x9c0058039981a))) (q (q (w 0x179448784cf09aa 0x135c3a6801d0042 0x9e00e85ad0f92 0x18cc04e8681009d) (w 0x1dc438f85e501e2 0x1c7c42b87048087 0xca4359863b0ee2 0x10e3a687a70086)) (q (w 0x337c2338a93009d 0x7426784d50086 0x135c01085e5121e 0x14615187948087) (w 0x220c02fc1970e09 0x10dc07b87a7022e 0x13543a680510b3e 0x6345db890f09ae)))) (q (q (q (w 0x8426785e5003a 0x3da010c0270086 0x135c151859f086e 0x17ec0274027803a) (w 0x9e01380410087 0x7401385b10071 0x2b02013c4cf0016 0x2ada01cc01d086e)) (q (w 0x9d43b083430102 0x1e5c35988030c76 0x20b45d282a309c6 0xec487801d009e) (w 0x2edc01380211092 0x740208adf099e 0x1cb41ac87908043 0xa8c07b402791b6))) (q (q (w 0x16b40e78039009e 0x8626b801d0042 0x8fc0d8833311e5 0x2040b886370cae) (w 0x83400487610e9a 0xd0409c814903f6 0x13c41688bb0686 0x13c151802109ae)) (q (w 0x86020801d15be 0x1d843a6819f137d 0x1ec02e81fb038e 0x135c0d681ab09aa) (w 0xa7c23882e90362 0x10a01cc01d0042 0xa7c23882e5058e 0xe4010801d0082))))) (q (q (q (q (w 0xe407b804e8073 0x10dc17282c70bf6 0x7414f804108e2 0x13a01cc4d70042) (w 0xb1c2d887890e7e 0x8414f80390b3e 0x1f8c126401d803a 0x151c3aa854e8043)) (q (w 0xee47484388073 0x1d42020c5250f59 0xe62021c77501fe 0x20f446940518d36) (w 0x14bc1b7805d802a 0x21e416081ae80cb 0x12944ce812c80db 0x22e24f85da80f7))) (q (q (w 0x1ea04ec403025d 0x1ee1b7893f066a 0x1e5c47988530159 0x1e145cb83210ec2) (w 0x1dc4175871f09ee 0x16a40f189d90a82 0x1a74508409f802a 0x1dc404f806d0852)) (q (w 0x1f1438f84f518fe 0x288c19a806500f6 0x1f0400e87b50956 0x2d3c00a85a908ee) (w 0x19600a85a908a6 0x11fc0ab84cd0781 0xc6c214871f0f2e 0x1f14428806d00f6)))) (q (q (q (w 0x2a6c2a8855f129e 0x259428b82eb13b2 0x1f0403288d3116e 0x13dc00e87b50956) (w 0x19600a85a903c6 0x117c2dc83230e3d 0x13f435f88030c76 0x1cd4175837d0a2e)) (q (w 0x1fa43d3874d11a6 0x134426984e90982 0x1ed427b87c300ca 0x78c2798785003a) (w 0x19602780150b52 0x293a036c26f0add 0x27243dc405180a2 0x1a4c3ae407b8b5a))) (q (q (w 0x13c0328cf8813f 0x2f543d84065802a 0x2862bb83ff0f56 0x52055c0650f91) (w 0x1cbc07b40ad93b2 0xd140a083408167 0x31e29488928187 0x1c7c3e184810965)) (q (w 0xca073c7b50156 0xc04055403391b2 0x1cf4342878e81ef 0x17ec67c85a3129a) (w 0x13b407b83610e76 0x1fbc33986351012 0x45c26787b512e2 0x40e2c4801481ef))))))))) (q (q (q (q (q (q (q (q (w 0x3de38f879701ee 0x1f0c3e4837d1379 0x1f140ed87048213 0x154446a81990f2e) (w 0x13b42fe80f7022e 0x1d3427685fd0aae 0x134c3a640f789a6 0x66c1168bf88223)) (q (w 0x45627685fd0036 0x138412580e70ec1 0x33141ba83b3072e 0x79c0fa88d50aba) (w 0xda427884ef03e6 0x16bc08884d10336 0x16a408a81af0bfa 0x13b407b8adf099e))) (q (q (w 0x66c66280e68253 0x9ac0f2876111aa 0x17f408a81af0252 0x16a42768adf0222) (w 0x1f12073c0f7099e 0x1f0c38280750ece 0x4c431b8887033a 0x6c27b845a822b)) (q (w 0x65c1be83828253 0x4541ed80ff0086 0x45c3da81290256 0x39c00d84d30222) (w 0x13b407b8adf099e 0x39e00a84d10f4e 0x1e9c2f681930e09 0x1ed407980e709a2)))) (q (q (q (w 0x1c7c38b8111099e 0x1ed427687970156 0x3de0738195099e 0x44638f82f10f2d) (w 0x39e073818f01ed 0x29cc07bc8510029 0xd1208ac4ef09da 0x11c6534129826a)) (q (w 0xd8464d810a8257 0x1fbc095874c825b 0x2082096c12d0ce6 0x482097c3410b2a) (w 0x93c0db8369073a 0x1dc407f86b10be2 0x7ec2a0874d0036 0x11743b08b6d025e))) (q (q (w 0x1ed40ce8195147a 0x17f426784d10036 0x542fd85b1035e 0x4be26984ed01ce) (w 0x2ce15480b31061 0x1f843bb81b703bd 0x8ec11f835f04ae 0x4b409586370cae)) (q (w 0x1d3404080b30f6a 0x2ce46a84d3099e 0x1ac428c80ff0ef5 0x2043e2825711de) (w 0x143c01681fc825b 0x1ac428b80431026 0x1dda021c25711de 0x10c3f0810b03be))))) (q (q (q (q (w 0x23542698081025a 0x15043a684cf0f6a 0x7ec10687610166 0x6bc09787970aae) (w 0x17ec2d184d30b62 0x45400a85fd0aa2 0x1b52021c4ed01ce 0x2cc02182a911ba)) (q (w 0x7ec10685410ec2 0x6bc2d18115099e 0x39c00a85fb0b62 0x17f42ab812f0f2e) (w 0x1654044404389da 0x134402180898682 0x5427685fb01ce 0x10c2768a688087))) (q (q (w 0x2ce16385fa8087 0x1522073ccc906c9 0x42e2c185850a0e 0x2a08ac9c7184d) (w 0x216457d412d83aa 0x155c50d8842825f 0x50600e80148263 0x2c6c0d7821f17c5)) (q (w 0x22dc24f84f482af 0xdd20adc5a9127e 0x1e5a0aecb13074a 0x26c3ea41618036) (w 0x1c2c039875282db 0x1c1465483c082e3 0x6565c980148327 0x520cfc1cd071a)))) (q (q (q (w 0x2a340d741a1951a 0x540e08c5f0616 0x1c143648158834b 0x15042c187650106) (w 0x21345fb876103f6 0x3354196883101d6 0x252c47880050552 0x317c00d800b034a)) (q (w 0x160c01d83f68107 0x32942a08545195e 0x335447880831542 0x317c154815f1296) (w 0x694005801b004a 0x1364268816d033e 0xe1a01dc00502c2 0x14dc43084130a7e))) (q (q (w 0x7d44788cd50a76 0x317c154803b1296 0x67c0d28015004a 0x6c268816d0016) (w 0x15144264025800a 0xee0af808d07ee 0x20e3e9880b0f9d 0x1acc401884f0f89)) (q (w 0x10543e1808309ce 0x33545fb803b07f2 0xaa4268800b05d6 0x94002816118be) (w 0xee0cf80150ec2 0x9401d81c70aa5 0x5201dc1a5004b 0xec03240838d5e)))))) (q (q (q (q (q (w 0x2114005408d89aa 0x2ac17583010e3e 0x13143a583f682b3 0x3340d7415f9846) (w 0x89c2b2416d8426 0x28bc0af8bc502da 0x13c2ab85470a96 0x234001801d0076)) (q (w 0x2fdc501415f802a 0x134404687d90016 0xa7c4fc416d82c2 0x30b40b6419f978a) (w 0x34140cf81af10ca 0x57c1f983e910e2 0x13c05581590aae 0x134400e803b02c2))) (q (q (w 0x1efc373403b802a 0x95c574415f8b9a 0x146456487c282c3 0x2ac01d87c50a2e) (w 0xc04240815e82db 0x1d841278cca82bf 0x1b9c401884f06ca 0x1f043da847d0b9a)) (q (w 0x5b4268801d02b2 0x543e280ab0f2e 0x9201dc03b0036 0x96046803b09aa) (w 0x25cc66a80dd0da9 0x1ad40ff403b8552 0xec27b82a901aa 0x2fd44f9408d803a)))) (q (q (q (w 0xa1404686d481ab 0x23600a80250552 0x6bc51a85b10929 0xaac10182e90376) (w 0x3a20acc08d009e 0x194012895509a2 0x84c0d481ad011a 0x5404682ab02b2)) (q (w 0x6ba074c0250012 0x157c2d881599062 0x5b6155808d009e 0xb940f380b3035d) (w 0x13c2a5855f05d2 0x23407480090556 0x21fc0c1419f804a 0x6c43e084ff0d7a))) (q (q (w 0x1f0c05582e909a2 0x1ed40cf84ab011a 0x14640b6859f086e 0x2ac2a585570f8a) (w 0x13dc3e184f3009e 0x9407480090556 0x24dc10e416d811a 0xbac3e0801d0f6a)) (q (w 0x2ac25582e509a2 0xaac29f808d009e 0x67c046803c833f 0x94004816d0a7e) (w 0x28d42af8158807b 0xaac027803d0a92 0x9404680e90012 0x70c5ca403d802a))))) (q (q (q (q (w 0x325c0af87c30a2e 0x2c3da871f17ee 0x5403284d1003a 0x6c04687970156) (w 0x155c3e280e98ec2 0x28d423285470072 0xeec00a808d009e 0x155c5014159807a)) (q (w 0x325c3e28193082a 0x2c38f80f30602 0x1d3402783df0ec2 0x13443e0847d09b2) (w 0x2ac00a801d0f6a 0xb94175880e82bf 0x6bc3e2829f0a32 0x93c11685510aae))) (q (q (w 0x25b410782490a96 0x1ed423e815f012a 0x1f0c268801d0f82 0x13c1dd815909ee) (w 0xf400a80ab0f2e 0x2f5201ec08d0036 0x13cc12781b10d72 0x83c2328249049a)) (q (w 0x25c20acc519012a 0x1c5c0b6c785066e 0x1c7c2d185f501aa 0x35c06c81010b3e) (w 0x942a881590012 0x1d3402780ab007a 0x57c00a801d0f6a 0x2343cb84d909a2)))) (q (q (q (w 0x169c0b640d78036 0x1c7c2d1830101aa 0x2cdc06c81010b3e 0x5400d87970012) (w 0x2ac3da87c108fa 0x4061dd8af081ab 0xf401280d701aa 0x57c3a68015003a)) (q (w 0x2343cb84d909a2 0x33413040d78036 0x2cdc06c85a10b3e 0x2e6c2ab81010012) (w 0x1f0c0af80d70f8a 0x1e5c01e8065004a 0x6c0468015009e 0x28bc26f8048819b))) (q (q (w 0x13dc2ab891d131e 0xeec06a40499a2a 0x7401e8025145e 0x1f1426c84d10e9a) (w 0x5402780cd0092 0x1b646754025811a 0x157c0d780e90376 0x345402487c5004a)) (q (w 0x23402780cd09ee 0x25441c4025802a 0xa8c00a403d8006 0x2d7c0e58cc08093) (w 0x73408a82e6811b 0x1a6c4018d2a812b 0x1b8c42740cd8d42 0x14c448585da81ab))))))) (q (q (q (q (q (q (w 0x3a614f8cd481af 0x2dec0a28b1b09f1 0x406106892104e6 0x1dcc39086010fa5) (w 0x51644e82d8822b 0x5661068c6d1879 0x118a0afc47d147d 0x29d20b6c37d08fa)) (q (w 0x6c1068bb5021e 0xa4011883e821f 0x67e17a82d68327 0xca07dc48101f5) (w 0x156c08540338c76 0x1fcc2938c428217 0xfcc2a741a58432 0x9bc0d241b38492))) (q (q (w 0x6e6111816e834b 0x31e67c80c711a5 0x43a0ddc1c9034d 0x109a087cb1102ee) (w 0x142c1fb84d10dc2 0x13e410680210486 0x53c02184da837b 0x5d4094414f9622)) (q (w 0x53c00481cb107e 0x43c27c853f037a 0x2c4410681631646 0x110c2fc85fb0aba) (w 0x6bc606827304e2 0x834440410f84d6 0x110c08783690036 0x43c1008166821f)))) (q (q (q (w 0x59a087c01b0886 0x2fe2094c01b040e 0x6c43682270b52 0x33e433b8bf8829f) (w 0x59e0d4801b0bfa 0x59c0b18c5106d5 0x53c1a28341033a 0x2d6a0bac129021e)) (q (w 0x66c0ba8c8f11d6 0x2c0bac1890036 0xf442a64189821e 0x58c2d785950992) (w 0x9dc11681670bf2 0x5d4087836916b6 0x6240a78341068a 0xcd4195414f8252))) (q (q (w 0x6a40948189029e 0x55a094c01b035a 0x27645f78a950a82 0x540a7cc8f0252) (w 0x1ac447b897a82af 0x2f411c870882c7 0x5c403986f30e1a 0x6dc17a872280e7)) (q (w 0x1cc43a81631922 0x1d5c12a8750817b 0x58e38987430ea6 0xda40db888b1131) (w 0x5cc12781210c6a 0x6c0b18073017a 0x2f6445848880e7 0x5cc2f8863503f6))))) (q (q (q (q (w 0x321411c4167836e 0x1db43d587b10e36 0x46400a41718f5a 0x1f3c28c811482eb) (w 0x4563e98b610f9a 0x19a447982d90ee1 0x62608a84e30d66 0x198c36f85cb0f91)) (q (w 0x9f41b482eb13ca 0x1dc400d816300e6 0x62425585fb0b46 0x5d40d78bf70522) (w 0x1d841ed80430252 0x6c3da8157021e 0x1f240bc87c480e7 0x12ac2fd85a30f86))) (q (q (w 0x1fbc40486a909c6 0xd0c09c816f0c6a 0x2fdc1ed816300e6 0x10c0878761022a) (w 0x1ce00d87b502ae 0x3d43bb416f89b2 0x1a8c39141798e4a 0x1bea0c4c7270de6)) (q (w 0x3d43bd87750d46 0x2820bcc1790312 0x1f6c090890d1272 0x1041be81890eea) (w 0x238c40481791162 0x16c27386ad0d56 0x1cc0c3816f02e2 0x6c3da8761022a)))) (q (q (q (w 0x43c021815717ee 0x46460287688083 0x22c2020c041002a 0x5202dc37d0802) (w 0x7c45ca4073972a 0x13dc1ce836903ca 0x4a400a8119035e 0x106087891b0082)) (q (w 0x52050c4cf07b5 0xa444d5410f8b42 0x2040b341158d7e 0x1d603a87668233) (w 0x1de3d380770139 0x1d5a04ec0bd0c69 0x27405d40bd89b2 0x943bd81b109b2))) (q (q (w 0x2c8c01083450272 0x2ee5228014813b 0x27407f84d50f79 0x4864268014813b) (w 0x27605e809d0ef6 0x2f62208867035d 0x295407581b101dd 0x1c7a075c2a905ca)) (q (w 0x77402580f3151e 0x13cc07582eb02ca 0x1ed41be874d0076 0x12e26887a7003a) (w 0x1dc402382f303b9 0x3ac025804e81d7 0x1d340218797003a 0x10fc03f81728097)))))) (q (q (q (q (q (w 0x4c33986a10fde 0x1dc402382f312fa 0x45c09e813b0daa 0xdf40258139027e) (w 0x1ed43d387c30f92 0x1e5c00e858906b2 0x4e39a874d09a2 0x1d84279804d00d5)) (q (w 0x145c127857309fa 0x19cc2ed840706c6 0x11dc02782eb0d76 0x77438f86350fde) (w 0x1e5c64e89bb1152 0x11c3b8804309a2 0x1ed43e1837d0e9a 0x4643b0404b803a))) (q (q (w 0x4e408b87c31622 0xd643b880470096 0x74009874d0f2e 0x1e9c02187cb0e6a) (w 0x834426401389a2 0x2943c6404b8026 0x4c36a81350096 0x13a009c043009e)) (q (w 0x13dc021801d0076 0x15ec4f4404b8026 0x17fc21c808d06e6 0x72c66a8b39172a) (w 0x13dc00e8005177e 0x27a42bd824880d7 0xdcc1078915106a 0xa94353800906e2)))) (q (q (q (w 0x6fc27b80af058a 0x1fe00e8b91182a 0x23627b84b5024d 0x6ba052c043009d) (w 0x7449a88270a4e 0x21411d40eb89ee 0xbf431b81fb0cae 0x235404980810256)) (q (w 0x180c3b084f7003a 0x7942bf408589a2 0x3ac0d78b95116a 0x29449a8085104e) (w 0x12c27b84d1003a 0x4e3cb874d0026 0x2e040ad800b064d 0x17ec2fc822d0ad2))) (q (q (w 0x10c00e814f035e 0x12e2d2800a803b 0x21626882070111 0x25da044c1090f69) (w 0x52049ca2d0b66 0x13dc03d40ef919a 0x4a615280148213 0x52095c5ad0029)) (q (w 0x167400a41358b62 0x4f62cd80148277 0x5209fc59f0029 0x216400a414f89ee) (w 0x56e2ca801482af 0x520b2c5a90029 0x10d400a41678866 0x5c621b801482df))))) (q (q (q (q (w 0x520bcc5ab0029 0x275c00a41898556 0x6f65168014833b 0x520e0c97f0029) (w 0x282400a41c79026 0x7463748014839f 0x520e9c6eb0029 0x1a9c00a41db945e)) (q (w 0x77e53e801483bb 0x520f6caef0029 0x283c00a41ef8f72 0x7d61d2801483e7) (w 0x5208dc11b0029 0x2a7c00a41f79396 0x7f6657801483f7 0x520ffcc8d0029))) (q (q (w 0x2ce400a420b9526 0x8665238014842b 0x5210fccf90029 0x335400a42239a2a) (w 0x8a65f78014844f 0x52117cb010029 0x116c00a40fd81fa 0x8ce1a480148463)) (q (w 0x520f0c1e10029 0x1f7c00a423992ee 0x6d60da80148477 0x5211ec5ff0029) (w 0x24d400a423f92b6 0x91630180148487 0x52123c6d50029 0x2aec00a41e383c6)))) (q (q (q (w 0x34606880148493 0x52128cadf0029 0x2bc00a407b80f6 0x37e06f8014815f) (w 0x52074c0e90029 0x4bc00a415d82ba 0xee01d8014825f 0x52086c10d0029)) (q (w 0xc0c00a42559722 0x31e063801484af 0x5212dcae10029 0x101c00a40bd817a) (w 0x2fe05f801484bb 0x52035c06b0029 0x23400a407f80fe 0x3ae0758014811b))) (q (q (w 0x52009c0130029 0x21400a401d803a 0x24e0498014810b 0x2aa00ac1090029) (w 0x2c62084c77105e6 0x2460018091041e 0x78a107cd230f81 0x56452c425f829e)) (q (w 0x98e0a7815884c3 0x9b60d4820103a9 0x2c52069c0d3021d 0x9320bdc20102f6) (w 0x382126c0970396 0xd3c3d140e184f6 0x9c3bf4277804e 0x964038402784ee)))))))) (q (q (q (q (q (w 0xfdc26888e880e3 0x150c2fb804e84b3 0x134400580530326 0xac01480a304b2) (w 0x2e64012811d0046 0x9de06c8439089e 0x24a402781930015 0x113c012811d0146)) (q (w 0x2e6413b84d10872 0x11f444b427781b2 0x2edc3cb80270c62 0x9740e989330316) (w 0x151405b83f6804f 0x32dc138824f004e 0x64c3e081990016 0x6640058bc300a6))) (q (q (w 0x2c5c5cc843904ee 0x28c014802b0046 0x9406c811d0f6a 0x1f1447980708047) (w 0x8a013c74d0e0a 0x67a011c4d909aa 0x31840d3402981ea 0x136a029c1ad0616)) (q (w 0x5e41ba40718282 0x8645ce86c08147 0x2de0a78263041a 0x5ca06cc26f0495) (w 0x200c31d83650436 0x14e0298068823b 0xb1411b8085055d 0xef40758aa882e7)))) (q (q (q (w 0x7741b8837303da 0x13440a0822702e6 0x7340e381eb029e 0xc00281950396) (w 0x133c0b982268317 0x7ac0a7818b03de 0x6540e68005038e 0x89c11e807e82e7)) (q (w 0x23203fc14f042a 0x4a400a81d3199e 0x34458e81af0482 0x10c122807f000e) (w 0x2d0c0a084f109a2 0x6540e381eb029e 0x34c0b4407f82e6 0x2405c81890476))) (q (q (w 0xec55483bd10b6 0x2e6445240b98282 0x63c32240d19776 0x14a42e040d382d2) (w 0x4f406981d10976 0x3a401c805501a2 0x4c05c80071222 0x50426984d10086)) (q (w 0x5cc0e381eb029e 0x65403f81c90036 0x22c2af81bc8073 0x3bc0e182db046e) (w 0x53c1e983751472 0x271405e826080ab 0x15410a8043037a 0x77400382270872))))) (q (q (q (q (w 0xe8c1d38389077a 0x5741178375070a 0x15601c814f07a6 0x134c04381690025) (w 0x1144041870f0036 0x5e4063816f047a 0x57407781c10492 0x1540e881d307a6)) (q (w 0xeec0fb407f829e 0x309c29e802d0012 0x20e0a7856b0352 0x13441de80030721) (w 0xe41e9822f02ce 0x21e0a7805506e2 0x13440e281410721 0xe41e980ef16ea))) (q (q (w 0x24c0a7805506e2 0x20a043c07f010e 0x8bc07780870282 0x1541b8803907a6) (w 0xef202ac07f029e 0x8bc02a800709a2 0x156021814f07a6 0x2a9a03fc46917cd)) (q (w 0x173c0fb4083870a 0x1fc09e81bd099e 0x1fe0218039029e 0xac2e882e7055d) (w 0x2140878005005a 0x7745f3839103ee 0x1ec4e284cf035e 0x1603f8039029e)))) (q (q (q (w 0x2f9c1c781710011 0x27a41b78005037a 0x10c01c814f0106 0xae02a81db00c2) (w 0xac1b984d113d1 0x92c554402b829e 0x2d7c016857b01d6 0x5041c881f70006)) (q (w 0x7cc26883710072 0xac2a1804306e6 0x2f9a016c14f00aa 0xe400281bd0282) (w 0x84a002c02d0086 0x2964113803b000e 0x7740f28241046e 0xe9c1c481f3174e))) (q (q (w 0xe40a7836f1472 0xac11585430086 0x12003c02d00aa 0x362002c00709a2) (w 0x940384007837e 0x20406280888057 0x4fa016c8d50f8a 0x25241b8843910ba)) (q (w 0x10c278874d005a 0x50401d84f30a82 0xfc09c802b000a 0x1d84103800900a6) (w 0x52c0a48121041a 0x2d828e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2139948428184489377798),(2,1892577),(3,1085494515534733454),(5,15033811097),(8,282281462375986494279235788823),(9,123707944321180),(10,16711999669),(11,76473745668175471400386712),(13,1581239),(14,76473745668155128287756456),(15,1121528813870317752),(16,932341341542989970),(17,14161666199),(18,1695927),(19,72544035498893660140199958),(20,11437526309087280939033),(21,15033884830),(22,102816619405467),(23,1135043461982658740),(24,136904768684089),(25,1072112597538597655490758647830),(26,11806479223652350386231),(27,6899906536868456636566),(30,8486434621845811880075),(31,12550856883),(32,139102583791803),(33,2072801),(35,117659958239255),(36,12550840499),(37,8265105202213823848591),(38,1017926778034184361),(39,2064570),(40,34155954870290006558785615),(43,8486322025807343886504),(44,34456525938062699905761286),(45,31133418919791602167889937),(46,1139547611097530572),(47,12953264144),(49,1695774),(50,2039994),(51,56523849616824347482513439),(52,9187320822455069933703),(53,8523323605843847798919),(54,1121528812326477993),(56,15034073246),(57,15571148966),(58,100949475365900790123454481),(59,4178532939239513122088170438385681),(70,76171477301773115932065964),(72,1035927981598695563),(73,1135043461043077301),(74,74962256293718160435232903),(76,124257364730029),(78,9150517408498885935224),(79,129661463581753731118129226),(80,1013409982320934935),(81,136905641001160),(82,1843386),(83,1085494518957375663),(84,136903761707161),(85,1523832),(86,16980582636),(87,9150625505335638876328),(88,12282405043),(89,139102986379445),(90,101167352160422),(91,131956899012783),(93,102815746965651),(95,100617461899414),(96,34456525915544702910005269),(97,842266599411122319),(100,28110587807869520008265734),(102,103670001262959567227592760),(106,34155733468823776118898735),(107,1121528812863619241),(109,197364417740814),(111,102816619552937),(112,616566985868110791848290877585),(113,36573585126071831024336951),(115,37783101264010968750817328),(116,1017931175812309138),(118,157244055552014),(119,15839584426),(123,1139547609419382956),(124,4612231005115496538168),(125,12618117929805699014681),(126,842274297670156426),(128,9298194947179332100238),(129,115),(131,12618009843414642122777),(132,102266795728953),(133,8892371071810695176362),(134,100616455315603),(135,15168323762),(136,105563317280823),(137,132504977006765),(138,1616890676207992854),(139,102265050619931),(140,56521082452077708371550230),(141,1135043460707287218),(142,130872677081342682534764566),(143,9298240001318822731949),(144,12550856874),(147,9298240001318822969516),(148,12148170899),(149,16712114357),(150,69521499588938100039286937),(151,842269347921608838),(152,1139543212044296398),(153,85770296369245),(154,16980549813),(157,16376414386),(159,16376283314),(160,215),(162,1445685720311447574),(167,1892579),(169,76171182090803796155687080),(171,102816350814342),(172,1135039062660833455),(173,16443531443),(175,12987070844371909402653),(176,34155991763778153507987503),(177,5030631862444421202007187568058398),(178,16980582645),(182,103367622153040725921095702),(183,14295916691),(186,139102583742645),(188,16712114389),(189,1085470326278955167),(192,34154552733074675485499430),(193,1585333595798208599),(206,136903292018869),(208,12550856877),(210,8892371092703496495273),(211,102816686727334),(217,1017927327051800746),(218,102816082624666),(220,5800984565742667063303960487149574),(221,1040434330609311919),(227,15571148998),(231,101167351980179),(234,8486322025807343861928),(236,5030631862445970836599073125040158),(239,136903694672053),(240,15503802541),(241,16376414429),(247,136905574072502),(250,15503925449),(253,8486344548204064153774),(254,134154512982199),(255,139104932921528),(258,136905372475561),(261,136903292051637),(263,136354474958935),(267,842272098110136459),(270,4464634536726975143992),(271,16980582620),(272,824254950418882710),(273,139103724560565),(274,932341891634372743),(276,16980582631),(280,1099002566376079540),(281,8523359645636050100358),(282,849264348114804446113095409689),(284,16376455378),(287,102816619511962),(289,124259176767669),(291,12550856858),(294,1040427732599824519),(296,16980345013),(297,1121528812057993369),(298,1040449175492542598),(299,14832804018),(300,72543408422209337580191886),(301,16980476085),(302,136903694655641),(303,16376455389),(305,1135039062996377775),(306,106115422871725),(310,8486344547104082747565),(314,1441254696840339512),(458,569517707961641409315949715604),(464,102816082665619),(469,136903225057464),(480,639006),(482,4575211410680483217436),(485,1612413468081176614),(489,15168282794),(493,963870386419859479),(496,1585329197751664719),(534,2398346976348290105366),(541,108202698242195238399959087),(544,1121528813870252205),(546,8597191663976556691608),(550,121510397894811),(562,124258706907275),(572,132504104542361),(573,436896997912944662),(588,1121528813937500377),(601,31133086873890275574669337),(607,1819489987075645487),(609,130881457249631660283256854),(634,75264635291046463315312792),(703,1085494517749383337),(723,86744892178375571109584952),(777,3514655),(780,11806956639300933394492),(786,3514649),(787,3547417),(797,3547423),(800,1288125156241432598),(804,124258371461259),(807,222656742391880),(814,213310893555784),(815,1819518576525467666),(817,3383607),(820,3547447),(829,4169432579004432842800),(831,86448526675474818955157523),(843,3187027),(845,3383639),(847,3514711),(850,4169432588351825109009),(858,12550815919),(865,3209985700644520189978),(866,8265118743802991411374),(867,614090803558139187331616596134),(877,102816283877515),(880,123160135016604),(906,1116992773347090489),(917,139104396083376),(933,139104395862223),(938,130304208887976),(945,842269349196734606),(970,1523837),(1000,10671562768),(1006,116010826260627),(1014,3383655),(1025,3547457),(1027,15975722638825163579417),(1028,3449209),(1029,36574175471422335386845231),(1032,299616552525258935523852427281),(1034,1040432131049119914),(1036,3247018815222519611406),(1045,3088743),(1048,100617260703894),(1049,3579064711049407315990),(1066,1585329197751664657),(1071,571996609764109550677863374870),(1072,9150670557827942449320),(1078,139104596893867),(1079,1085495065290580110),(1087,3514721),(1090,132503701938349),(1091,3481935),(1093,3449143),(1095,102814874558598),(1101,9187577545776241746090),(1103,2398324453952576495638),(1104,1544765462205054998),(1107,2810143),(1108,3247018808627060531226),(1109,1121496924341788841),(1110,1292563332980850710),(1112,3579064714900986707990),(1118,131955220553809),(1120,842260551895695494),(1121,102815008776326),(1122,102816149790886),(1125,2066283055127776673814),(1130,1843278),(1131,1085494517078286505),(1145,126456051392551),(1146,12550750259),(1148,102816753819802),(1151,12618117929806504124441),(1152,1693488165703065656),(1158,13872496542762075086873),(1163,4464404830053416173606),(1168,102816149790862),(1174,1085473625216508057),(1187,1085494518957596873),(1190,13872496542762007986201),(1208,1288077324264357913),(1219,1585320400987488281),(1228,102816082632846),(1232,1288077325875011598),(1233,3579060207452397428761),(1245,1288077325875011610),(1246,13208413754460270772294),(1250,1121523315976634537),(1255,1040455772629491847),(1258,9187577558973266985127),(1266,11437373169657520209951),(1270,193528073035864),(1278,100615985488010),(1281,72846488431799447537066040),(1286,3247018815222519644185),(1298,134702725243034),(1301,102816216883354),(1310,16980517084),(1311,1585335794821431325),(1320,12550774938),(1324,8560329705972183711912),(1325,132506319446221),(1328,1121523315976560841),(1329,8560329705974532849870),(1330,136903761952921),(1331,1044962122311000233),(1335,1441220604597854264),(1356,139104597450925),(1357,16980541681),(1362,1121528813937164464),(1366,132505111208081),(1382,100067437764751),(1401,4612122915974116999197),(1405,102816284008602),(1411,4464548965583463874585),(1416,12550791322),(1419,119311374639250),(1429,571996609764109550677930729494),(1434,6899906535768877908119),(1447,1139544861177446556),(1449,34154552728566677006131222),(1465,12617969311018801094687),(1476,824256600088977543),(1485,9335169526511208620205),(1487,139103388950701),(1498,124258371461295),(1500,102816753770665),(1516,134705611301043),(1519,1121528814205984944),(1534,106115221545133),(1542,134702725243055),(1545,554662729721712285920464666768),(1567,711654513434615946),(1584,6899911046515666509959),(1590,1135039062660751530),(1598,1040437629345456297),(1610,11437373169657520111647),(1626,1824026575072108616),(1627,98967926202513),(1638,1121530463808970936),(1648,963885233048445062),(1653,8523413689380864647334),(1661,36574175471427284128694297),(1669,13557440685)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2083882 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x8441038c610011 0xee0d480568073 0x2cd2029c16f06e9 0xb9446181cf0072) (w 0xfc0348315034e 0x1d3201cc1a90356 0x1e9c3b0803900ce 0x9401f80df0f2e)) (q (w 0x43a01cc0650036 0x1aa421487ed0796 0xdf43e083e100a2 0x1ed43a683c109a6) (w 0xcc38f40518282 0x136c23184a30d42 0x11dc3da83df06fa 0x1f402c403382d6))) (q (q (w 0x268416c8c9500f2 0x2bec31d86690ec2 0x22a423181390d42 0x11402c4055865e) (w 0x26ec4d082d9192a 0xd8a02bc63b0cd2 0x10c42b880cb028a 0x13cc3cb869709fe)) (q (w 0x17bc08781910cba 0x1cd42028705095a 0x139c42a84e30852 0x1acc35f8461147e) (w 0xdec1c080570d42 0xcc46a87c100aa 0x5043da8051008e 0x1f2c0d88065065e)))) (q (q (q (w 0x7ac2ed847703fe 0x1460f380390ee2 0x1e5c0c080a90221 0x2f640ac876106d2) (w 0x15b43e180510522 0x7fc0f281b100ca 0x1dc40f585d70bb6 0x1b12028c1e70072)) (q (w 0x144131800503ea 0x7fc2ed85d702f2 0x15b40a081eb03ce 0x14ac039405180ca) (w 0x9c26c807680ab 0x227c3cb827d0e0a 0xebc07a81f9049e 0x2c36288f30e3e))) (q (q (w 0x1f0c2b687b50ec2 0x56c1a040278ee2 0x504013820d02b2 0x28401940278ada) (w 0x134c46a84a30e9a 0xcc0bc80268067 0x50401c81ff0bae 0x14402a87c300ca)) (q (w 0x1dc44798b52804f 0x3d45dc876100b3 0xc943cb87710e3e 0x176a030c321062a) (w 0x14402a8061004e 0x9e0a087b500ca 0x13fc07a8115027d 0x1b14479871f0896))))) (q (q (q (q (w 0x5043da87610016 0x7bc27987710f86 0xe43e180330b9e 0x14d428b814100aa) (w 0x14401381f1118a 0x1f44d0403380ca 0x28fc359863b00ae 0x61c0c8874d0e6a)) (q (w 0x16435287970e0a 0x2c38f80f508fe 0xcbc0a087b50f82 0x15e3b088f30ee2) (w 0x20421d804701b5 0x15c26988d50e9a 0x1d8401980f70f96 0x1dc428b81f1118a))) (q (q (w 0x1543e18039004e 0x6a40d5806500a2 0x35a013c1410f6a 0xce29884f10932) (w 0x93c43f89ed0b0d 0x3d416b889f0cce 0x1e5c3b888f30222 0x1e5201cc71f08fe)) (q (w 0x7fc3e58aa503f6 0x5043da8039062a 0x9c3e282050a62 0xfb42bf40398ec2) (w 0x71c0f289c514c6 0x14c40a08073029e 0x1f04005803880a3 0x14401387c50066)))) (q (q (q (w 0x302019c0270f8a 0x1f2c1a6835306ae 0x1741b0812305aa 0x1acc40186270cd2) (w 0x44423f80f509ce 0xf643e082530e3e 0x160c3b883f909e2 0xcc13788ab00da)) (q (w 0x1f1410285310f2e 0x5043da81d7004e 0xce0be812e804f 0x73c01f86db01f9) (w 0x1460a7811a8073 0x14a410383d306e9 0x7bc52c81af02f2 0xca02ac14f004e))) (q (q (w 0xfcc0264033812e 0x2ed404c81af1332 0x4ea026c1410486 0x6c40a780731202) (w 0x202416a82d70522 0x113405940579116 0x4d405882e5027e 0x1760988a3c80b3)) (q (w 0x18604981350471 0x53c00a80a702a5 0x19e01384d90452 0x1f2c29c803101cd) (w 0x8b41de80ad06de 0x1f1445e824f1a16 0x19c04881130076 0x134c3e0879709b2)))))) (q (q (q (q (q (w 0x97401381af004e 0x1f2438f800b0206 0x1ed43e0847d08fe 0xc623b84d309ae) (w 0xee4dd81391621 0xd9413a84bf0ec1 0x1b60e4810c80d3 0x90a014c1b70051)) (q (w 0x134c00940738282 0x19e08180668027 0xea03bc1410465 0x3fc23186a10c76) (w 0xc2c3ee8b1680f3 0x4a03dc1df033a 0xb4009407d831e 0x4e052801b048e))) (q (q (w 0x19fc231800f0371 0x1894309869f024a 0x3e07889e50cce 0x49433f800d0001) (w 0x2e7c08f4001808a 0xb60a78a58801b 0x11618587550241 0x7447c844d0415)) (q (w 0x760a085f9008a 0x11fc03fc1410f69 0x1762040c7c10e3e 0x226a041c8f9144a) (w 0x1f22042c20d181a 0x194043c07f0902 0x44c04281ae8113 0x99c03a87048117)))) (q (q (q (w 0x7540d787c5110e 0x834042808b0c6e 0x1f0c08c87610076 0x3cc3b887a7000a) (w 0x4c013807f09a2 0x21c044874d00eb 0x40c04084d308ee 0x16419640818e3e)) (q (w 0x157c10480ee80b3 0xc1118077035e 0x1d8403680088007 0x1f144fe80d5012a) (w 0x1e9c0a7800300ba 0x44458400389b2 0x1f142ab8a0307f2 0xc3e1837d19f6))) (q (q (w 0x6c3d387970602 0xac26c80ab00fe 0xe02780810206 0xe4123883100b1) (w 0xe2008c6db13fa 0x6c008403985d6 0x91a008c141007e 0x2bcc39a8059828e)) (q (w 0xe400887970f96 0x6c040802b0006 0x155c3a58a028007 0x10a40fe40118602) (w 0x1b9c47f894d0b46 0xc0401f88070d42 0x1b407480ae8073 0x6940a784d90282))))) (q (q (q (q (w 0x53c36384d90282 0x1b60e484d90282 0x3e458385e90439 0xc3e040778602) (w 0x41c19c88a08007 0x217c31a83771376 0xbd407a814f00ae 0x1b9c26186de80af)) (q (w 0x2a6c28c87c4810b 0x21448685cd0b46 0x1d343c280570f86 0xbd407a804f0102) (w 0x2160a78b2a80af 0x41c0b683770f86 0x22617a80f5010f 0xa5432f83fb0c9d))) (q (q (w 0x261c271890d088e 0x1aa436f812305aa 0x1a6c11a86270cd2 0x1e9c23d80890d42) (w 0x3d417a805709b2 0x2ac02787710bca 0xc3da81030102 0x53c02e40578282)) (q (w 0x23c65b892080bb 0x2260b181d90ec2 0x169c405803b0ec1 0x2143e180890f8a) (w 0x44083817506ee 0x1dc3b887cb046a 0x20403883db0f92 0xcbc0a087b50206)))) (q (q (q (w 0x46001871500ae 0x1dc407a8235010d 0x13643e480770f4e 0x1ed408180810022) (w 0x1c5402b832f0282 0x19240ab40118006 0x1cc1c683f100a2 0x2432028c14f010a)) (q (w 0x2024214813f0b46 0x26c31a881902ae 0xf4080803b00de 0x1be0a080410f6a) (w 0x21fc076815f0001 0x232c33386250c26 0x1bc3b088f30052 0x1043e580510f86))) (q (q (w 0x1dc417a874d0f2e 0x20403883db0f92 0xcbc0a080030f6a 0x41a000c01100ae) (w 0x46c1bb82911142 0x3d40a7808500e6 0x4cc271402985ea 0x1a6c38286a90322)) (q (w 0xa43e1816d00b6 0x1e5c07a80410f96 0x426c87a70ee2 0x1ed402b80110f92) (w 0x1f040a080810006 0xe01d86408003 0x134c05280390e99 0x1f243b8801b0f2e))))))) (q (q (q (q (q (q (w 0x3ea008c00100fe 0x1e9c1be8003114e 0x10c3a6804f0f86 0x1f2407a84d109a6) (w 0x403f8011000a 0xe03280018e3e 0x38400f83ab1825 0x4600081410882)) (q (w 0x1ea00fc16b0055 0x4c00f40298282 0x112c22285d68027 0x283409c808311f2) (w 0x504032820b0852 0x7e000812b0102 0x19401cc4ef00e9 0x1fc0818001003e))) (q (q (w 0x5040b280168077 0x23d400740178002 0x1dc43e5811115e6 0x5c10387970f82) (w 0x1fc0408065065e 0x4c01d8327035e 0x3e0008103004e 0x400780390005)) (q (w 0xdf403c40038206 0x6c416b400f8ec2 0xee40514013823a 0xc3a6401794c2) (w 0xee00a80008073 0x1d84016851702c1 0xb6000808100ce 0x20543e280d50ec1)))) (q (q (q (w 0x200c1b2824f1532 0x13d427182eb0d66 0x59410f886d0956 0x1f0400080810282) (w 0x1e140228bde8087 0x200c1b28a6f049e 0xfe417589870d66 0x401384410022)) (q (w 0x1e12022c7c100fe 0xd641a6873500b2 0xf8435988030c32 0x10c3e580450f8a) (w 0x134c3e083c10102 0x1f1445e802c8087 0x1f0402183270022 0x134c01d81af0f2e))) (q (q (w 0xc00080270072 0x7403240118206 0x19200ec21f09ea 0x9c01481af0342) (w 0x72014c1030002 0x9c000812b0282 0x32d4271401d8002 0x19440186a900d2)) (q (w 0x41c23d86a10d36 0x1dc41be80f505e2 0x1e5c3e583c10f86 0x5043da8081003a) (w 0x44014874d09a6 0x40c00082b50006 0xc3a684d30f82 0x22f45568704803b))))) (q (q (q (q (w 0x3d44d1805b07f2 0xf043e1877106fa 0x4401487b50102 0x50400e81af0006) (w 0x1f040818001004e 0x18c001874d09a6 0x5c0f740038006 0xec0d7814f03c2)) (q (w 0x6c26d8103004e 0x460a080010006 0x25c414888f31159 0x99409c83410ec2) (w 0x6bc0328a51040e 0x1ed43b8874d003e 0x9c00d814107b6 0xc00880010206))) (q (q (w 0x5403380548023 0x400ac10300ca 0x5e00880030036 0x3d402d81870e09) (w 0x1f0c3e087a70ee2 0x20400884d9002e 0x504001801b0f6a 0x3a002c0050023)) (q (w 0x1943e187a70966 0x134400287710e9a 0x4040801109a6 0x504001801b0f6a) (w 0x80c08540018e3e 0x31b40d9400384d2 0xc5c0dd4005973e 0x161018004801f)))) (q (q (q (w 0x2008c26904d9 0x66c0004017831a 0x21841918bfc803b 0x6c09681af0eaa) (w 0x7e000800b04e6 0x40e483090169 0xc740958ccc8053 0xfbc437402d8002)) (q (w 0x10b201cc4410a46 0x1b0c07f87850662 0x45c01281090ee2 0x1c40a087b50f2e) (w 0x251c0298008804b 0x1842328a5b139e 0x19a4009403b829e 0x1c1fa88d68027))) (q (q (w 0x299c0f88cea8087 0x53c00281af037e 0xe6c00c80c8800b 0x118c5b982d709ce) (w 0x12c40a1866310fe 0x10b43398679019a 0xbcc1a6803501c6 0x60c1cd83c48033)) (q (w 0x1acc2318b7309ce 0xbcc00c80130d42 0x11c3c287c9041e 0x2c3cb87c10ee2) (w 0x5540a087b50002 0x6ba009c02b004a 0x40c013802d0072 0x1d3403280128033)))))) (q (q (q (q (q (w 0x94409a825e8027 0xc0d74025809e 0x1c4000800b0086 0x1c40128005004a) (w 0x2a001c0010016 0x962002c001125a 0x4a41ca8021159a 0x1504072825708a6)) (q (w 0xda412d8b4f0a7e 0x4d437081e3032e 0x6c005814104a2 0x13c0008319031a) (w 0x4c0018071000a 0x423c801e800b 0xe00280130006 0x1f14419840d00bd))) (q (q (w 0x1ed40008047041e 0x4c00d81170006 0x40c687c10282 0xe032874d0026) (w 0x13c00184d900b9 0x4d40f185fa800b 0x49c1b783908027 0x53c0358013011a)) (q (w 0x2c01481ad0282 0x1400184d90002 0x1ac0df8254800b 0x140368141015e) (w 0x4005800309b2 0x408280be800b 0x13c09a8a9a803f 0x6bc137872a804b)))) (q (q (q (w 0x2c0278b9b0aae 0x9601280050002 0xdf42e6882b1379 0x1f0c3e281090a32) (w 0xa63cb80ab0f4e 0xa42798013009d 0x50400284d90f6a 0xc00f8031004a)) (q (w 0xed404f86bc8027 0xdf4279854b137a 0x1f1400682030abe 0x2c05587a70f86) (w 0x13640a087b50002 0x1f0401280050006 0x2c0828221035e 0x3600980030002))) (q (q (w 0x1f0c3e288110fa1 0x168c00087970156 0xc401484f30462 0xc26c8005004a) (w 0x4c00681410f6a 0x40c2804f0f82 0x1c2001c0650006 0x16000800b0076)) (q (w 0x10c0028885035d 0x1c400180010016 0x40058003016e 0xc0a78072800b) (w 0xc0bd81ae801b 0x3382009c0010016 0x9bc46b857f012e 0x5040068013000e))))) (q (q (q (q (w 0x1426c80010016 0x240a680ba800f 0x85c0d78201049a 0x6fc0a786c68027) (w 0x504003800d0026 0x136400180010016 0x12c3b14005800a 0x50400681af0346)) (q (w 0x9c00080030016 0x3c00a8103000a 0x4001800b000a 0x1c400c80b6800f) (w 0x1400180010016 0x9c00381b5028e 0x40058103000a 0xdc01e40058006))) (q (q (w 0x4fc06e802302a2 0x6b40248c0d15f6 0x482003c0010356 0xe840a8400f8402) (w 0x3c01e81d51456 0x4e00381af0402 0x4c10680c31331 0xc000800b00e2)) (q (w 0x5dc57d4015800a 0x230411f40198092 0x7e000803f1712 0x7c0ea81771455) (w 0x6410b81af0402 0x85c0198998803f 0x1400a8019003e 0x56000800b0006)))) (q (q (q (w 0x4005801300e1 0x12435a40138006 0x1e5c48b87708033 0xa441d080210362) (w 0x3c100809d0682 0x93c000800b0006 0x804038800f03aa 0xc0028019035e)) (q (w 0x1e5a00fc0010016 0x1f14382840d0cf6 0x27541758267049e 0x145c00883a10042) (w 0x342c1dc8a650baa 0x56c038800f03aa 0x640d782010682 0xc000800b000a))) (q (q (w 0x2c001804d003e 0x223c097400f8002 0x37c01e89990136 0x1400a8071001e) (w 0x5fc000800b0006 0x163e08001002a 0x9940068c7d035d 0xc00280010016)) (q (w 0x4fc0178136801b 0x30fc06e80cf03d2 0x240ab8afb118a 0x9c18f826b044a) (w 0x3401e8013000e 0x10400d810300e2 0xc00280170282 0x140c280010016)))))))) (w 0x1f400040038002 0x7400140018006 0x2 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h45 h55 h59 h61 h80 h94 h95 h109 h117 h119 h123 h125 h128
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have good : Claims4 f s2083882 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1051,Z2020,Z3318⟩,⟨Z320,Z1227,Z2233,Z3635⟩,⟨Z541,Z1413,(R (R Z2619 u55 55) u59 59),Z3906⟩,⟨(R u80 Z806 80),Z1766,(R (R Z2906 u119 119) u128 128),Z4053⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1093 18),Z2059,Z3399⟩,⟨Z350,Z1267,Z2267,Z3724⟩,⟨Z585,Z1438,(R Z2671 u50 50),Z3931⟩,⟨(R u80 Z826 80),(R u34 Z1814 34),(R (R Z2964 u123 123) u125 125),Z4077⟩⟩,⟨⟨(R u1 Z195 1),Z1156,(R u34 Z2122 34),Z3491⟩,⟨(R u1 Z414 1),(R u82 Z1316 82),Z2371,Z3794⟩,⟨Z630,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u117 Z2733 117),Z3963⟩,⟨Z951,(R u34 Z1910 34),(R Z3017 u114 114),(R (R Z4124 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z239 65),Z1200,(R (R Z2193 u47 47) u59 59),Z3561⟩,⟨Z486,(R Z1388 u95 95),(R (R Z2456 u47 47) u64 64),Z3860⟩,⟨(R u80 Z698 80),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u117 Z2789 117),(R (R Z4024 u45 45) u109 109)⟩,⟨(R u18 Z984 18),(R (R Z1979 u47 47) u55 55),(R u63 (R u61 Z3128 61) 63),Z4163⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u117 Z1059 117),Z2028,Z3325⟩,⟨Z331,Z1231,Z2247,Z3644⟩,⟨Z547,Z1423,Z2630,Z3912⟩,⟨(R u80 Z813 80),Z1780,Z2912,Z4059⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1108 82),Z2064,Z3445⟩,⟨(R Z377 u16 16),Z1274,Z2275,Z3758⟩,⟨(R u80 Z597 80),Z1442,Z2681,Z3940⟩,⟨(R u82 Z906 82),(R u98 Z1836 98),Z2992,Z4105⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1179 u95 95) u119 119),(R u34 Z2137 34),Z3500⟩,⟨(R u1 Z424 1),(R u82 Z1334 82),(R Z2377 u109 109),Z3817⟩,⟨Z650,(R (R Z1499 u95 95) u125 125),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3969⟩,⟨Z961,(R u34 Z1922 34),(R (R Z3093 u59 59) u64 64),(R (R Z4131 u45 45) u109 109)⟩⟩,⟨⟨Z275,Z1212,Z2198,Z3579⟩,⟨(R Z510 u66 66),(R (R Z1393 u95 95) u123 123),(R u111 Z2462 111),Z3866⟩,⟨(R Z722 u94 94),(R (R (R Z1654 u94 94) u95 95) u128 128),Z2799,Z4034⟩,⟨(R u82 Z999 82),(R u111 Z1986 111),(R u61 Z3184 61),(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u117 Z1069 117),Z2041,Z3335⟩,⟨Z340,Z1235,Z2255,Z3684⟩,⟨Z555,Z1427,(R Z2643 u119 119),Z3918⟩,⟨(R u80 Z817 80),(R Z1794 u97 97),(R u61 Z2931 61),Z4064⟩⟩,⟨⟨(R Z165 u2 2),(R Z1126 u94 94),(R (R Z2089 u33 33) u45 45),Z3460⟩,⟨(R u80 Z388 80),(R Z1285 u81 81),Z2343,Z3763⟩,⟨(R u80 Z608 80),(R u61 Z1454 61),Z2691,Z3949⟩,⟨Z917,(R u98 Z1841 98),Z2998,Z4112⟩⟩,⟨⟨(R u65 Z225 65),Z1184,(R u98 Z2152 98),Z3524⟩,⟨(R u65 Z440 65),Z1355,(R u127 (R u111 Z2416 111) 127),Z3829⟩,⟨(R Z666 u109 109),Z1512,Z2753,Z3975⟩,⟨(R Z965 u81 81),(R u98 Z1936 98),Z3112,Z4138⟩⟩,⟨⟨Z302,Z1216,(R u111 Z2209 111),Z3613⟩,⟨Z518,Z1400,(R u111 (R u80 Z2470 80) 111),Z3881⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u98 Z1736 98),Z2878,(R (R Z4040 u45 45) u109 109)⟩,⟨(R u82 Z1009 82),(R u111 Z1995 111),Z3196,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1083 18),Z2053,Z3355⟩,⟨Z344,(R Z1260 u17 17),Z2261,Z3706⟩,⟨Z561,Z1432,Z2652,Z3925⟩,⟨(R u80 Z821 80),Z1799,Z2958,Z4070⟩⟩,⟨⟨Z186,(R (R Z1151 u31 31) u55 55),(R (R Z2112 u97 97) u109 109),Z3465⟩,⟨Z402,(R u18 Z1293 18),Z2367,Z3784⟩,⟨Z618,(R u61 Z1466 61),(R Z2696 u114 114),Z3957⟩,⟨(R Z941 u17 17),(R u117 Z1881 117),Z3010,Z4118⟩⟩,⟨⟨(R u65 Z232 65),Z1192,(R u98 Z2161 98),Z3542⟩,⟨(R u65 Z447 65),(R (R Z1367 u31 31) u59 59),(R u127 (R u111 Z2428 111) 127),Z3848⟩,⟨Z678,Z1516,(R u117 Z2782 117),Z3980⟩,⟨(R u18 Z971 18),(R u98 Z1943 98),(R (R Z3120 u123 123) u128 128),Z4155⟩⟩,⟨⟨Z314,Z1223,Z2224,Z3618⟩,⟨Z525,Z1407,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3900⟩,⟨(R u111 (R u80 Z757 80) 111),Z1751,(R (R Z2884 u55 55) u64 64),Z4047⟩,⟨Z1021,Z2011,(R (R (R Z3225 u94 94) u125 125) u128 128),Z1021⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u117 Z1053 117),Z2021,Z3319⟩,⟨Z328,Z1228,Z2235,Z3637⟩,⟨Z542,Z1414,(R (R Z2620 u55 55) u59 59),Z3907⟩,⟨(R u80 Z808 80),(R Z1770 u33 33),(R (R Z2907 u119 119) u128 128),Z4054⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1094 18),Z2061,Z3434⟩,⟨Z351,Z1268,Z2268,Z3729⟩,⟨(R Z588 u16 16),Z1439,Z2678,Z3934⟩,⟨(R u80 Z827 80),(R u98 Z1826 98),Z2965,Z4078⟩⟩,⟨⟨(R u1 Z201 1),Z1161,(R u34 Z2128 34),Z3493⟩,⟨(R u1 Z417 1),(R u82 Z1322 82),Z2374,Z3800⟩,⟨Z632,(R (R (R Z1496 u94 94) u95 95) u125 125),(R u117 Z2736 117),Z3964⟩,⟨Z952,(R u34 Z1911 34),Z3071,(R (R Z4127 u45 45) u109 109)⟩⟩,⟨⟨Z244,Z1202,(R (R Z2195 u47 47) u59 59),Z3572⟩,⟨Z498,(R (R Z1389 u95 95) u123 123),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3861⟩,⟨(R u80 Z701 80),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2793,Z4025⟩,⟨(R u18 Z985 18),(R (R Z1982 u47 47) u55 55),(R u63 (R u61 Z3137 61) 63),Z4164⟩⟩⟩,⟨⟨⟨Z88,Z1063,Z2029,Z3327⟩,⟨Z332,Z1232,Z2252,Z3670⟩,⟨Z548,Z1424,Z2636,Z3914⟩,⟨(R u80 Z814 80),Z1781,(R u61 Z2919 61),Z4061⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1109 82),Z2067,Z3449⟩,⟨(R Z378 u16 16),Z1277,Z2329,Z3760⟩,⟨(R u80 Z598 80),Z1444,Z2682,Z3944⟩,⟨(R u82 Z907 82),(R u98 Z1837 98),Z2994,Z4108⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1180 u95 95) u119 119),(R u98 Z2145 98),Z3505⟩,⟨(R u1 Z426 1),(R Z1337 u94 94),(R Z2378 u109 109),Z3823⟩,⟨Z652,Z1503,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3970⟩,⟨Z962,(R u34 Z1923 34),(R (R Z3094 u59 59) u64 64),(R (R Z4132 u45 45) u109 109)⟩⟩,⟨⟨Z288,Z1213,(R u111 Z2201 111),Z3582⟩,⟨Z512,Z1394,(R u111 Z2463 111),Z3868⟩,⟨Z724,(R u34 Z1723 34),(R Z2805 u114 114),Z4035⟩,⟨(R u82 Z1000 82),Z1988,(R u61 Z3185 61),(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1070 u81 81),Z2043,Z3337⟩,⟨Z341,Z1239,Z2257,Z3686⟩,⟨Z558,Z1428,(R (R Z2645 u119 119) u123 123),Z3919⟩,⟨(R u80 Z818 80),(R Z1795 u97 97),Z2946,Z4067⟩⟩,⟨⟨Z172,Z1129,Z2093,Z3462⟩,⟨(R u80 Z394 80),(R Z1286 u81 81),Z2344,Z3764⟩,⟨(R u80 Z609 80),Z1455,Z2692,Z3950⟩,⟨Z922,Z1850,Z3001,Z4113⟩⟩,⟨⟨(R u65 Z226 65),Z1187,(R u98 Z2154 98),Z3536⟩,⟨(R u65 Z441 65),(R (R Z1363 u31 31) u59 59),(R u127 (R u111 Z2418 111) 127),Z3830⟩,⟨(R Z670 u109 109),Z1513,(R (R Z2776 u50 50) u53 53),Z3977⟩,⟨(R Z966 u81 81),(R u98 Z1937 98),Z3113,Z4139⟩⟩,⟨⟨Z308,Z1217,(R u111 Z2214 111),Z3614⟩,⟨Z519,Z1401,Z2488,Z3895⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u98 Z1739 98),(R (R Z2880 u55 55) u64 64),Z4041⟩,⟨(R u82 Z1010 82),(R u111 Z1999 111),(R Z3203 u64 64),(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1087 18),Z2054,Z3378⟩,⟨Z345,Z1262,Z2262,Z3716⟩,⟨Z563,Z1433,Z2664,Z3928⟩,⟨(R u80 Z822 80),(R u34 Z1800 34),(R (R Z2959 u123 123) u125 125),Z4073⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1153 u31 31) u55 55),(R (R Z2115 u97 97) u109 109),Z3467⟩,⟨Z406,(R u18 Z1297 18),Z2368,Z3787⟩,⟨Z619,(R u61 Z1467 61),(R Z2697 u114 114),Z3958⟩,⟨Z948,(R u117 Z1894 117),(R Z3013 u114 114),Z4120⟩⟩,⟨⟨(R u65 Z233 65),Z1197,(R u98 Z2163 98),Z3543⟩,⟨(R u65 Z449 65),Z1369,(R u111 (R Z2430 u109 109) 111),Z3849⟩,⟨Z681,Z1525,(R u117 Z2783 117),Z4017⟩,⟨(R u18 Z972 18),(R u98 Z1948 98),(R (R Z3122 u123 123) u128 128),Z4156⟩⟩,⟨⟨Z315,Z1224,Z2228,Z3619⟩,⟨Z529,Z1410,Z2594,Z3901⟩,⟨(R u111 (R u80 Z759 80) 111),Z1754,Z2898,Z4048⟩,⟨Z1023,Z2013,(R (R (R Z3226 u94 94) u125 125) u128 128),Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1057,Z2025,Z3321⟩,⟨Z329,Z1229,Z2240,Z3639⟩,⟨Z544,Z1418,Z2623,(R (R Z3908 u45 45) u109 109)⟩,⟨(R u80 Z809 80),Z1778,(R (R Z2909 u119 119) u128 128),(R (R Z4055 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1095 18),Z2062,Z3437⟩,⟨Z352,Z1271,Z2269,Z3745⟩,⟨(R Z590 u16 16),Z1440,Z2679,Z3936⟩,⟨(R u80 Z828 80),(R u98 Z1827 98),Z2966,Z4103⟩⟩,⟨⟨(R u1 Z205 1),(R Z1176 u95 95),(R u34 Z2134 34),Z3495⟩,⟨(R u1 Z421 1),(R u82 Z1323 82),Z2375,Z3813⟩,⟨(R Z643 u45 45),(R (R (R Z1497 u94 94) u95 95) u125 125),(R u117 Z2745 117),Z3965⟩,⟨Z953,(R u34 Z1916 34),Z3091,(R (R Z4129 u45 45) u109 109)⟩⟩,⟨⟨(R Z270 u2 2),Z1210,(R (R Z2196 u47 47) u59 59),Z3575⟩,⟨Z501,(R (R Z1390 u95 95) u123 123),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3862⟩,⟨Z704,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2794,Z4030⟩,⟨(R u82 Z997 82),(R (R Z1983 u47 47) u55 55),Z3177,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u117 Z1064 117),Z2031,Z3328⟩,⟨Z333,Z1233,Z2253,Z3680⟩,⟨Z550,Z1425,(R (R Z2641 u119 119) u123 123),Z3916⟩,⟨(R u80 Z815 80),Z1791,Z2922,Z4062⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1115 82),Z2068,Z3452⟩,⟨(R u80 Z384 80),Z1280,Z2341,Z3761⟩,⟨(R u80 Z603 80),Z1446,Z2683,Z3945⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),Z2995,Z4110⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1181 u95 95) u119 119),(R u98 Z2148 98),Z3506⟩,⟨(R u65 Z434 65),Z1341,(R Z2379 u109 109),Z3826⟩,⟨Z656,Z1504,(R (R u117 Z2751 117) u125 125),(R (R Z3971 u45 45) u109 109)⟩,⟨Z963,(R u34 Z1924 34),(R (R Z3096 u59 59) u64 64),Z4135⟩⟩,⟨⟨(R Z296 u66 66),Z1214,(R u111 Z2203 111),Z3591⟩,⟨Z513,Z1395,(R u111 (R u80 Z2465 80) 111),Z3874⟩,⟨Z735,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2859,Z4038⟩,⟨(R u82 Z1007 82),(R u111 Z1989 111),(R u61 Z3186 61),(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1076,Z2047,Z3339⟩,⟨Z342,Z1247,Z2258,Z3688⟩,⟨Z559,Z1429,(R (R Z2646 u119 119) u123 123),Z3923⟩,⟨(R u80 Z819 80),(R Z1796 u97 97),Z2947,Z4068⟩⟩,⟨⟨Z177,Z1135,Z2100,Z3463⟩,⟨(R u80 Z396 80),Z1288,Z2345,Z3773⟩,⟨(R u80 Z610 80),(R u61 Z1456 61),Z2693,(R (R Z3951 u45 45) u109 109)⟩,⟨Z934,Z1852,Z3003,(R (R Z4114 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z227 65),Z1190,(R u98 Z2157 98),Z3539⟩,⟨(R u65 Z443 65),(R (R Z1364 u31 31) u59 59),(R u127 (R u111 Z2425 111) 127),Z3831⟩,⟨Z671,Z1514,(R (R Z2778 u50 50) u53 53),Z3978⟩,⟨(R Z967 u81 81),(R u98 Z1938 98),(R (R Z3118 u123 123) u128 128),Z4140⟩⟩,⟨⟨Z309,Z1218,(R Z2220 u123 123),Z3616⟩,⟨Z522,Z1404,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3896⟩,⟨(R u80 Z752 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2881 u55 55) u64 64),Z4044⟩,⟨(R u82 Z1011 82),(R u111 Z2002 111),Z3220,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u18 Z1088 18),Z2056,Z3395⟩,⟨Z347,Z1264,Z2265,Z3719⟩,⟨Z564,Z1436,Z2665,Z3929⟩,⟨(R u80 Z823 80),(R u34 Z1801 34),(R (R Z2960 u123 123) u125 125),Z4075⟩⟩,⟨⟨(R Z193 u66 66),(R (R Z1154 u31 31) u55 55),Z2117,Z3488⟩,⟨(R u1 Z408 1),(R u18 Z1299 18),Z2369,Z3791⟩,⟨Z620,(R Z1468 u31 31),(R Z2699 u114 114),Z3959⟩,⟨Z949,(R (R Z1900 u97 97) u109 109),(R Z3015 u114 114),Z4122⟩⟩,⟨⟨(R u65 Z237 65),Z1198,Z2170,Z3559⟩,⟨(R u65 Z450 65),Z1370,Z2435,Z3854⟩,⟨(R Z694 u16 16),Z1606,(R u117 Z2787 117),Z4019⟩,⟨(R u18 Z981 18),(R u98 Z1950 98),(R Z3123 u128 128),Z4157⟩⟩,⟨⟨Z317,Z1225,Z2229,Z3620⟩,⟨Z530,Z1411,(R (R Z2615 u55 55) u59 59),Z3902⟩,⟨(R u111 Z765 111),Z1763,Z2901,Z4049⟩,⟨Z1037,Z2016,(R (R (R Z3227 u94 94) u125 125) u128 128),Z1037⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u117 Z1058 117),Z2026,Z3324⟩,⟨Z330,Z1230,Z2242,Z3641⟩,⟨Z546,Z1421,Z2624,Z3909⟩,⟨(R u80 Z811 80),Z1779,(R (R Z2910 u119 119) u128 128),Z4056⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1103 82),Z2063,Z3439⟩,⟨Z353,Z1273,Z2271,Z3756⟩,⟨(R u80 Z592 80),Z1441,Z2680,Z3938⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1828 98),(R Z2990 u50 50),(R (R Z4104 u45 45) u109 109)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1177 u95 95) u119 119),(R u34 Z2135 34),Z3496⟩,⟨(R u1 Z423 1),(R u82 Z1329 82),(R Z2376 u109 109),Z3816⟩,⟨Z647,(R (R Z1498 u94 94) u125 125),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3966⟩,⟨Z960,(R u34 Z1917 34),(R (R Z3092 u59 59) u64 64),(R (R Z4130 u45 45) u109 109)⟩⟩,⟨⟨(R Z272 u2 2),Z1211,(R u111 Z2197 111),Z3578⟩,⟨(R Z509 u66 66),(R (R Z1392 u95 95) u123 123),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3864⟩,⟨(R u80 Z710 80),(R u80 Z1649 80),Z2795,Z4033⟩,⟨(R u82 Z998 82),(R (R Z1984 u47 47) u55 55),(R u61 Z3183 61),Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u117 Z1065 117),Z2040,Z3333⟩,⟨Z336,Z1234,Z2254,Z3683⟩,⟨Z554,Z1426,(R (R Z2642 u119 119) u123 123),Z3917⟩,⟨(R u80 Z816 80),Z1792,(R u61 Z2930 61),Z4063⟩⟩,⟨⟨Z139,(R u82 Z1121 82),Z2080,Z3458⟩,⟨(R u80 Z387 80),(R Z1282 u81 81),Z2342,Z3762⟩,⟨(R u80 Z604 80),Z1447,Z2690,Z3946⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1840 98),Z2997,Z4111⟩⟩,⟨⟨(R u1 Z213 1),Z1182,(R u98 Z2151 98),Z3517⟩,⟨(R u65 Z437 65),Z1349,(R u127 (R u111 Z2414 111) 127),Z3828⟩,⟨Z658,Z1510,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3972⟩,⟨(R Z964 u81 81),(R u98 Z1932 98),Z3111,Z4137⟩⟩,⟨⟨Z300,Z1215,(R u111 Z2207 111),Z3602⟩,⟨Z517,Z1399,(R u111 (R u80 Z2468 80) 111),Z3875⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 Z1735 98),Z2875,Z4039⟩,⟨(R u82 Z1008 82),(R u111 Z1993 111),(R u61 Z3187 61),(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1081 18),Z2051,Z3341⟩,⟨Z343,Z1251,Z2259,Z3697⟩,⟨Z560,Z1430,Z2647,Z3924⟩,⟨(R u80 Z820 80),(R Z1798 u97 97),Z2948,(R (R Z4069 u45 45) u109 109)⟩⟩,⟨⟨Z184,(R Z1150 u31 31),Z2106,Z3464⟩,⟨(R u80 Z399 80),(R u18 Z1290 18),(R Z2354 u45 45),Z3774⟩,⟨Z615,(R u61 Z1457 61),(R Z2695 u114 114),Z3952⟩,⟨Z935,(R (R (R Z1877 u33 33) u45 45) u53 53),Z3004,Z4115⟩⟩,⟨⟨(R u65 Z231 65),Z1191,(R u98 Z2160 98),Z3540⟩,⟨(R u65 Z446 65),(R (R Z1366 u31 31) u59 59),(R u127 (R u111 Z2427 111) 127),Z3832⟩,⟨Z677,Z1515,(R u117 Z2781 117),Z3979⟩,⟨Z970,(R u98 Z1942 98),(R (R Z3119 u123 123) u128 128),Z4154⟩⟩,⟨⟨Z310,Z1222,Z2223,Z3617⟩,⟨Z524,Z1406,(R u117 Z2525 117),Z3897⟩,⟨(R u111 (R u80 Z754 80) 111),Z1746,(R (R Z2883 u55 55) u64 64),Z4046⟩,⟨(R u82 Z1012 82),(R Z2007 u119 119),(R (R Z3224 u125 125) u128 128),(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1089 18),Z2058,Z3397⟩,⟨Z348,Z1265,Z2266,Z3722⟩,⟨Z565,Z1437,(R Z2670 u50 50),(R (R Z3930 u45 45) u109 109)⟩,⟨(R u80 Z825 80),(R u34 Z1813 34),(R (R Z2961 u123 123) u125 125),Z4076⟩⟩,⟨⟨Z194,(R (R Z1155 u31 31) u55 55),(R u34 Z2119 34),Z3489⟩,⟨(R u1 Z411 1),(R u18 Z1303 18),Z2370,Z3792⟩,⟨Z621,Z1490,(R u117 Z2732 117),Z3960⟩,⟨Z950,Z1905,(R Z3016 u114 114),Z4123⟩⟩,⟨⟨(R u65 Z238 65),Z1199,(R (R Z2191 u47 47) u59 59),Z3560⟩,⟨(R u65 Z452 65),Z1381,Z2446,Z3858⟩,⟨(R Z695 u16 16),Z1617,(R u117 Z2788 117),Z4022⟩,⟨(R u18 Z983 18),Z1958,(R u63 (R u61 Z3125 61) 63),Z4162⟩⟩,⟨⟨Z318,Z1226,Z2230,Z3632⟩,⟨Z531,Z1412,(R (R Z2616 u55 55) u59 59),Z3903⟩,⟨(R u80 Z804 80),Z1765,Z2904,Z4050⟩,⟨(R (R Z1048 u17 17) u53 53),Z2019,Z3317,(R (R Z1048 u17 17) u53 53)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
