import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s1872003 : Store4 := (node (node (node (node (node (lf 548871) (lf 8707854109071898132620) (lf 3449251) (lf 548871)) (node (lf 12282159251) (lf 1558296054712647706) (lf 1491118) (lf 12282159251)) (node (lf 102816082665643) (lf 62129722695761) (lf 126458467762266) (lf 102816082665643)) (node (lf 136901614297257) (lf 3211559) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 11208417415) (lf 14027448521) (lf 14630469648) (lf 11208417415)) (node (lf 12550627467) (lf 1135028616763703500) (lf 13825917006) (lf 12550627467)) (node (lf 96218744414351) (lf 68727597867123) (lf 138553901154406) (lf 96218744414351)) (node (lf 175925887434800) (lf 3440975) (lf 175925887434800) (lf 175925887434800))) (node (node (lf 7453250302387237781643) (lf 1089988771796639890) (lf 15435874328) (lf 7453250302387237781643)) (node (lf 1400995) (lf 1612345848116297798) (lf 15436562534) (lf 1400995)) (node (lf 1378130076700524562) (lf 136904835801273) (lf 1378130076700524562) (lf 1378130076700524562)) (node (lf 47834057990151) (lf 3318163) (lf 47834057990151) (lf 47834057990151))) (node (node (lf 10035389090457605750792) (lf 119311441748119) (lf 1491107) (lf 10035389090457605750792)) (node (lf 127005875364007) (lf 136904835915945) (lf 126457662455886) (lf 127005875364007)) (node (lf 16443187381) (lf 1711436585126035516) (lf 16443187381) (lf 16443187381)) (node (lf 15638143177) (lf 3285391) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 1138823) (lf 1504246261309030414) (lf 3391869) (lf 1138823)) (node (lf 14429642887) (lf 990912328639266970) (lf 14362722390) (lf 14429642887)) (node (lf 783720904639398026) (lf 132506990739664) (lf 136354072559706) (lf 783720904639398026)) (node (lf 136351858458792) (lf 3162419) (lf 136351858458792) (lf 136351858458792))) (node (node (lf 22541666230281) (lf 16174948553) (lf 16107044880) (lf 22541666230281)) (node (lf 10478164998020038606868) (lf 14765719760) (lf 15436529766) (lf 10478164998020038606868)) (node (lf 96768768655502) (lf 112434528969722038816768052) (lf 16912449642) (lf 96768768655502)) (node (lf 811075) (lf 3359063) (lf 811075) (lf 811075))) (node (node (lf 1171471) (lf 14564368595) (lf 1425436) (lf 1171471)) (node (lf 1417385) (lf 128108608413863) (lf 16644522104) (lf 1417385)) (node (lf 102816619585683) (lf 136904768684216) (lf 102816619585683) (lf 102816619585683)) (node (lf 127008023109831) (lf 3424615) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 14161207443) (lf 118761685827734) (lf 13825761358) (lf 14161207443)) (node (lf 8486322021408760414342) (lf 9150666052578913616040) (lf 136353267253326) (lf 8486322021408760414342)) (node (lf 101717107859607) (lf 3187075) (lf 101717107859607) (lf 101717107859607)) (node (lf 58829979639883) (lf 3457393) (lf 58829979639883) (lf 58829979639883)))) (node (node (node (lf 1335435) (lf 114363102445710) (lf 3539325) (lf 1335435)) (node (lf 48929945346069) (lf 68725718605901) (lf 15436464230) (lf 48929945346069)) (node (lf 7315234829) (lf 1990771) (lf 1876074) (lf 7315234829)) (node (lf 12550824107) (lf 3408193) (lf 12550824107) (lf 12550824107))) (node (node (lf 2885902347) (lf 63228026216531) (lf 1335320) (lf 2885902347)) (node (lf 1237135) (lf 133056209641634) (lf 16644489336) (lf 1237135)) (node (lf 3288670225) (lf 136905641074869) (lf 3288670225) (lf 3288670225)) (node (lf 1745097) (lf 3490135) (lf 1745097) (lf 1745097))) (node (node (lf 13892706443) (lf 16443449557) (lf 13825064988) (lf 13892706443)) (node (lf 1876141) (lf 1908841) (lf 827459) (lf 1876141)) (node (lf 1482805) (lf 1990875) (lf 1482805) (lf 1482805)) (node (lf 1035941177416278150) (lf 3309929) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 7748434236364146507923) (lf 66526426882073) (lf 15435874339) (lf 7748434236364146507923)) (node (lf 11879653543) (lf 1630361895557480490) (lf 15369683030) (lf 11879653543)) (node (lf 101167352135830) (lf 3482023) (lf 101167352135830) (lf 101167352135830)) (node (lf 120410416439435) (lf 3391859) (lf 120410416439435) (lf 120410416439435)))) (node (node (node (lf 1543626759) (lf 44535523123217) (lf 1490960) (lf 1543626759)) (node (lf 50029725442067) (lf 14832853197) (lf 16644423800) (lf 50029725442067)) (node (lf 12685025453) (lf 1666395090623021106) (lf 15435907174) (lf 12685025453)) (node (lf 1548349) (lf 3178821) (lf 1548349) (lf 1548349))) (node (node (lf 13624270987) (lf 120410953375891) (lf 548888) (lf 13624270987)) (node (lf 319523) (lf 1876195) (lf 14362820694) (lf 319523)) (node (lf 131953275027628) (lf 1693419988130267224) (lf 131953275027628) (lf 131953275027628)) (node (lf 125358554317000) (lf 3440987) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 113811198697607) (lf 1540279456911474758) (lf 868380) (lf 113811198697607)) (node (lf 100617059377319) (lf 108807751488355205353373736) (lf 117661569302606) (lf 100617059377319)) (node (lf 12685058227) (lf 2072701) (lf 12685058227) (lf 12685058227)) (node (lf 14564270279) (lf 3457387) (lf 14564270279) (lf 14564270279))) (node (node (lf 14228553877) (lf 16711885013) (lf 16107462768) (lf 14228553877)) (node (lf 15637815465) (lf 68726792478765) (lf 133055269191766) (lf 15637815465)) (node (lf 3825639449) (lf 3522841) (lf 3825639449) (lf 3825639449)) (node (lf 14027432139) (lf 3309941) (lf 14027432139) (lf 14027432139))))) (node (node (node (node (lf 548875) (lf 1695823) (lf 3187075) (lf 548875)) (node (lf 14429642899) (lf 1558296054712582170) (lf 1523886) (lf 14429642899)) (node (lf 96218878664843) (lf 1657386792527724592) (lf 14630600794) (lf 96218878664843)) (node (lf 101717040857256) (lf 3326247) (lf 101717040857256) (lf 101717040857256))) (node (node (lf 13355901063) (lf 132505178595529) (lf 1875984) (lf 13355901063)) (node (lf 14698111115) (lf 1810649) (lf 14362787926) (lf 14698111115)) (node (lf 792729753094504590) (lf 66528306159669) (lf 16107044970) (lf 792729753094504590)) (node (lf 581699) (lf 3457359) (lf 581699) (lf 581699))) (node (node (lf 15944059559947) (lf 1089990970819895442) (lf 868376) (lf 15944059559947)) (node (lf 1466531) (lf 1612345848116297766) (lf 1523818) (lf 1466531)) (node (lf 102816619602099) (lf 136905574121688) (lf 102816619602099) (lf 102816619602099)) (node (lf 56630151012359) (lf 3514795) (lf 56630151012359) (lf 56630151012359))) (node (node (lf 1204243) (lf 119311441649815) (lf 1523747) (lf 1204243)) (node (lf 127005338427527) (lf 136905372803273) (lf 13825294414) (lf 127005338427527)) (node (lf 16443220149) (lf 16980549853) (lf 16443220149) (lf 16443220149)) (node (lf 1663051) (lf 3375473) (lf 1663051) (lf 1663051)))) (node (node (node (lf 1204359) (lf 1504245711217672206) (lf 3416479) (lf 1204359)) (node (lf 14429905047) (lf 1810525) (lf 14631157850) (lf 14429905047)) (node (lf 837764100167843978) (lf 132506990739632) (lf 15435874405) (lf 837764100167843978)) (node (lf 12685107379) (lf 3195187) (lf 12685107379) (lf 12685107379))) (node (node (lf 40133852274697) (lf 1080978823360118984) (lf 16241278992) (lf 40133852274697)) (node (lf 10478164998020038606860) (lf 1859683) (lf 1491050) (lf 10478164998020038606860)) (node (lf 96218677297294) (lf 136905641320629) (lf 133057014022256) (lf 96218677297294)) (node (lf 598083) (lf 3408215) (lf 598083) (lf 598083))) (node (node (lf 43431850270731) (lf 14832804051) (lf 1490972) (lf 43431850270731)) (node (lf 1482921) (lf 127558852821190) (lf 16912957564) (lf 1482921)) (node (lf 133603213631667) (lf 2072819) (lf 133603213631667) (lf 133603213631667)) (node (lf 127007486173319) (lf 3457383) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 12013756563) (lf 118211594469526) (lf 14362001443) (lf 12013756563)) (node (lf 3825541159) (lf 59930565173323) (lf 138552290541646) (lf 3825541159)) (node (lf 100617327796375) (lf 3260675) (lf 100617327796375) (lf 100617327796375)) (node (lf 50033081278475) (lf 3482023) (lf 50033081278475) (lf 50033081278475)))) (node (node (node (lf 1335443) (lf 113813011087502) (lf 3383707) (lf 1335443)) (node (lf 10330573028832560988180) (lf 51133398229021) (lf 1425514) (lf 10330573028832560988180)) (node (lf 11879686315) (lf 1666395641519816786) (lf 16108003440) (lf 11879686315)) (node (lf 12550824091) (lf 3473729) (lf 12550824091) (lf 12550824091))) (node (node (lf 10403029131) (lf 50033618214931) (lf 1425432) (lf 10403029131)) (node (lf 10403111055) (lf 860261) (lf 16912924796) (lf 10403111055)) (node (lf 7583703057) (lf 9150688575524852891828) (lf 7583703057) (lf 7583703057)) (node (lf 1876169) (lf 3539287) (lf 1876169) (lf 1876169))) (node (node (lf 113811198697611) (lf 14564368533) (lf 14362001436) (lf 113811198697611)) (node (lf 1026919682631073954) (lf 66528037642343) (lf 15435874371) (lf 1026919682631073954)) (node (lf 7852171315) (lf 1990843) (lf 7852171315) (lf 7852171315)) (node (lf 1035945575462789254) (lf 3342697) (lf 1035945575462789254) (lf 1035945575462789254))) (node (node (lf 15944596496403) (lf 14564384981) (lf 15436374118) (lf 15944596496403)) (node (lf 12416524455) (lf 1941613) (lf 126458199326806) (lf 12416524455)) (node (lf 101167352037526) (lf 3547567) (lf 101167352037526) (lf 101167352037526)) (node (lf 113263389532298) (lf 3424627) (lf 113263389532298) (lf 113263389532298)))) (node (node (node (lf 10134610055) (lf 62127843434513) (lf 1523728) (lf 10134610055)) (node (lf 50029725442059) (lf 16980353243) (lf 16912859260) (lf 50029725442059)) (node (lf 15906250925) (lf 16309313715) (lf 131956831289446) (lf 15906250925)) (node (lf 8389107741) (lf 3293509) (lf 8389107741) (lf 8389107741))) (node (node (lf 11476885643) (lf 133605092909203) (lf 13825064984) (lf 11476885643)) (node (lf 352291) (lf 1908965) (lf 14631256154) (lf 352291)) (node (lf 131953275027624) (lf 1693419988130136120) (lf 131953275027624) (lf 131953275027624)) (node (lf 1630279) (lf 3473755) (lf 1630279) (lf 1630279))) (node (node (lf 13892968591) (lf 1540279456911474710) (lf 16107044892) (lf 13892968591)) (node (lf 127005338443943) (lf 136905372803303) (lf 119860592590926) (lf 127005338443943)) (node (lf 16443154611) (lf 1711436585663037532) (lf 16443154611) (lf 16443154611)) (node (lf 15638012103) (lf 3506539) (lf 15638012103) (lf 15638012103))) (node (node (lf 1237015) (lf 16711885001) (lf 16241279011) (lf 1237015)) (node (lf 15637881001) (lf 110016382146554406048989228) (lf 136353804124246) (lf 15637881001)) (node (lf 3825541145) (lf 3522845) (lf 3825541145) (lf 3825541145)) (node (lf 14832738507) (lf 3375481) (lf 14832738507) (lf 14832738507))))) (node (node (node (node (lf 548883) (lf 1504246261309063238) (lf 3219847) (lf 548883)) (node (lf 118209782145171) (lf 1558295504352788506) (lf 1425475) (lf 118209782145171)) (node (lf 102815948431499) (lf 1657386792259289136) (lf 131956025983066) (lf 102815948431499)) (node (lf 136351858475188) (lf 3162411) (lf 136351858475188) (lf 136351858475188))) (node (node (lf 13356032135) (lf 16174948559) (lf 15435874320) (lf 13356032135)) (node (lf 14698373275) (lf 1810641) (lf 14631223386) (lf 14698373275)) (node (lf 96768768688294) (lf 68727329415253) (lf 16241279082) (lf 96768768688294)) (node (lf 614467) (lf 3490127) (lf 614467) (lf 614467))) (node (node (lf 24740957921293) (lf 1744981) (lf 16241279000) (lf 24740957921293)) (node (lf 1859747) (lf 1612345848116068390) (lf 16107651184) (lf 1859747)) (node (lf 100617462112403) (lf 136905574121656) (lf 100617462112403) (lf 100617462112403)) (node (lf 118211393167559) (lf 3359079) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 10403111059) (lf 118761685926086) (lf 1523875) (lf 10403111059)) (node (lf 127005875298439) (lf 8855486620552901755048) (lf 131955220676686) (lf 127005875298439)) (node (lf 101717107957927) (lf 1139544861982818492) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033081294923) (lf 3408241) (lf 50033081294923) (lf 50033081294923)))) (node (node (node (lf 1335431) (lf 114363102478534) (lf 3441021) (lf 1335431)) (node (lf 118209782145159) (lf 68725718605909) (lf 1425509) (lf 118209782145159)) (node (lf 1417261) (lf 132506990543024) (lf 15436914790) (lf 1417261)) (node (lf 12685107355) (lf 3277107) (lf 12685107355) (lf 12685107355))) (node (node (lf 1138699) (lf 1728595) (lf 16643981328) (lf 1138699)) (node (lf 1269911) (lf 63229100089443) (lf 16107618416) (lf 1269911)) (node (lf 1450033) (lf 139104933028053) (lf 138554572243056) (lf 1450033)) (node (lf 11953940565911115726914) (lf 3424599) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 43431850270727) (lf 16443416787) (lf 1523740) (lf 43431850270727)) (node (lf 1876137) (lf 127558852821158) (lf 13825065027) (lf 1876137)) (node (lf 133602945163411) (lf 2072795) (lf 133602945163411) (lf 133602945163411)) (node (lf 127008023044231) (lf 3506535) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 14161240211) (lf 1777753) (lf 14362632278) (lf 14161240211)) (node (lf 7046766631) (lf 1630362445917470794) (lf 119861129461846) (lf 7046766631)) (node (lf 828762948696850582) (lf 3293443) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 113813212455051) (lf 3539313) (lf 113813212455051) (lf 113813212455051)))) (node (node (node (lf 89070240874630) (lf 1712209) (lf 1335312) (lf 89070240874630)) (node (lf 10330573028832560988168) (lf 68725718605853) (lf 16107552880) (lf 10330573028832560988168)) (node (lf 12684992683) (lf 1666395641519816754) (lf 16241279077) (lf 12684992683)) (node (lf 12550758555) (lf 3522881) (lf 12550758555) (lf 12550758555))) (node (node (lf 10403045515) (lf 63228026183699) (lf 1490968) (lf 10403045515)) (node (lf 10335993998) (lf 893029) (lf 1523779) (lf 10335993998)) (node (lf 132503030849709) (lf 9298262528114529304756) (lf 132503030849709) (lf 132503030849709)) (node (lf 1745101) (lf 3359067) (lf 1745101) (lf 1745101))) (node (node (lf 11745222791) (lf 16443482325) (lf 827420) (lf 11745222791)) (node (lf 1368103) (lf 66527500755017) (lf 868419) (lf 1368103)) (node (lf 7852171285) (lf 1794235) (lf 7852171285) (lf 7852171285)) (node (lf 7047094345) (lf 3359083) (lf 7047094345) (lf 7047094345))) (node (node (lf 29139004497941) (lf 14564384969) (lf 868387) (lf 29139004497941)) (node (lf 15637749927) (lf 68727060930667) (lf 14362165334) (lf 15637749927)) (node (lf 100617260679318) (lf 3383707) (lf 100617260679318) (lf 100617260679318)) (node (lf 119860459298954) (lf 3473779) (lf 119860459298954) (lf 119860459298954)))) (node (node (node (lf 11208351879) (lf 14027448525) (lf 13825064976) (lf 11208351879)) (node (lf 12550627475) (lf 16980353237) (lf 1523894) (lf 12550627475)) (node (lf 15906349229) (lf 1099011914909499570) (lf 133056342933606) (lf 15906349229)) (node (lf 138551150149804) (lf 3359055) (lf 138551150149804) (lf 138551150149804))) (node (node (lf 13624369291) (lf 1089990970954121427) (lf 14362001432) (lf 13624369291)) (node (lf 417827) (lf 1941733) (lf 1523813) (lf 417827)) (node (lf 131953275011240) (lf 1693419987324829752) (lf 131953275011240) (lf 131953275011240)) (node (lf 47834058006599) (lf 3490139) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 927837190347636870) (lf 1540279456911376406) (lf 16241279004) (lf 927837190347636870)) (node (lf 127005875314855) (lf 132506789404873) (lf 13825253454) (lf 127005875314855)) (node (lf 12685090997) (lf 1711436585663037500) (lf 12685090997) (lf 12685090997)) (node (lf 14564335817) (lf 3539307) (lf 14564335817) (lf 14564335817))) (node (node (lf 47830433718291) (lf 1794139) (lf 16241680498) (lf 47830433718291)) (node (lf 1400875) (lf 132507057627309) (lf 138552827412566) (lf 1400875)) (node (lf 8120639513) (lf 3178789) (lf 8120639513) (lf 8120639513)) (node (lf 15906480331) (lf 3408249) (lf 15906480331) (lf 15906480331))))) (node (node (node (node (lf 9518817198302440800262) (lf 1504246261309063182) (lf 3375485) (lf 9518817198302440800262)) (node (lf 12282159239) (lf 121510733373595) (lf 13825851470) (lf 12282159239)) (node (lf 102816082649227) (lf 132506789224625) (lf 133055537627226) (lf 102816082649227)) (node (lf 136351858475176) (lf 3309867) (lf 136351858475176) (lf 136351858475176))) (node (node (lf 13745036271623) (lf 16174948557) (lf 868368) (lf 13745036271623)) (node (lf 981886983751221386) (lf 1777873) (lf 1491045) (lf 981886983751221386)) (node (lf 96768768688270) (lf 68727329415221) (lf 16643981418) (lf 96768768688270)) (node (lf 680003) (lf 3539279) (lf 680003) (lf 680003))) (node (node (lf 13691617421) (lf 7852433429) (lf 1335324) (lf 13691617421)) (node (lf 10773348927599370633250) (lf 1612345298024710182) (lf 16241868914) (lf 10773348927599370633250)) (node (lf 133602945179827) (lf 136905573990584) (lf 133602945179827) (lf 133602945179827)) (node (lf 127007486189767) (lf 3408231) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 12013723795) (lf 118761685926038) (lf 13825064995) (lf 12013723795)) (node (lf 8486285992611741450374) (lf 9150634525732254580904) (lf 133054732320846) (lf 8486285992611741450374)) (node (lf 101717107957911) (lf 3162371) (lf 101717107957911) (lf 101717107957911)) (node (lf 58829174317131) (lf 3441009) (lf 58829174317131) (lf 58829174317131)))) (node (node (node (lf 1204363) (lf 114363102478478) (lf 3473789) (lf 1204363)) (node (lf 963870385950048390) (lf 51133398294557) (lf 1876142) (lf 963870385950048390)) (node (lf 7315234859) (lf 132506722107568) (lf 868453) (lf 7315234859)) (node (lf 102816351084699) (lf 3350935) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 2885804043) (lf 50033618231379) (lf 229400) (lf 2885804043)) (node (lf 1269903) (lf 126459139874978) (lf 16241836146) (lf 1269903)) (node (lf 3288702993) (lf 139104933028021) (lf 138554706460786) (lf 3288702993)) (node (lf 1679561) (lf 3473751) (lf 1679561) (lf 1679561))) (node (node (lf 11745222795) (lf 14832836821) (lf 548892) (lf 11745222795)) (node (lf 1482925) (lf 127008761233574) (lf 14362001475) (lf 1482925)) (node (lf 8929061900174174208146) (lf 2072763) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 963883583378350214) (lf 3539303) (lf 963883583378350214) (lf 963883583378350214))) (node (node (lf 14161436819) (lf 48934106505241) (lf 14631067738) (lf 14161436819)) (node (lf 7046897705) (lf 1630362445917470762) (lf 14362124374) (lf 7046897705)) (node (lf 101167352135846) (lf 3449251) (lf 101167352135846) (lf 101167352135846)) (node (lf 120410282221707) (lf 3359091) (lf 120410282221707) (lf 120410282221707)))) (node (node (node (lf 1105927) (lf 44535523155985) (lf 1425424) (lf 1105927)) (node (lf 1269787) (lf 14832853205) (lf 16241770610) (lf 1269787)) (node (lf 15906218155) (lf 1666395641519685682) (lf 16913309820) (lf 15906218155)) (node (lf 846779546229620890) (lf 3547567) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 11476787339) (lf 118211795902611) (lf 1523736) (lf 11476787339)) (node (lf 1335331) (lf 958565) (lf 13825949774) (lf 1335331)) (node (lf 132503030849705) (lf 2039929) (lf 132503030849705) (lf 132503030849705)) (node (lf 1876173) (lf 3391835) (lf 1876173) (lf 1876173))) (node (node (lf 13892706439) (lf 1761367) (lf 15435874332) (lf 13892706439)) (node (lf 1324080283297005574) (lf 66527500754985) (lf 16643981379) (lf 1324080283297005574)) (node (lf 12416622771) (lf 138554707230906) (lf 12416622771) (lf 12416622771)) (node (lf 14027399367) (lf 3391851) (lf 14027399367) (lf 14027399367))) (node (node (lf 46731190542357) (lf 16711885015) (lf 1335402) (lf 46731190542357)) (node (lf 12416589993) (lf 68726792478797) (lf 131955757547606) (lf 12416589993)) (node (lf 1515577) (lf 3522833) (lf 1515577) (lf 1515577)) (node (lf 7315496973) (lf 3506547) (lf 7315496973) (lf 7315496973)))) (node (node (node (lf 13355835527) (lf 132505178595533) (lf 14362001424) (lf 13355835527)) (node (lf 14698111123) (lf 16980353229) (lf 1491011) (lf 14698111123)) (node (lf 97318524477583) (lf 2007157) (lf 136354877866086) (lf 97318524477583)) (node (lf 499769) (lf 3408207) (lf 499769) (lf 499769))) (node (node (lf 13624500363) (lf 981902380739747986) (lf 14630469656) (lf 13624500363)) (node (lf 1368227) (lf 2007269) (lf 1876154) (lf 1368227)) (node (lf 1466419) (lf 136905641238713) (lf 1466419) (lf 1466419)) (node (lf 56630687948871) (lf 3539291) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 10035389090457605750796) (lf 1540278906820018198) (lf 1425571) (lf 10035389090457605750796)) (node (lf 100617059360903) (lf 136904835915977) (lf 15369617486) (lf 100617059360903)) (node (lf 12416622741) (lf 1711436585662906428) (lf 12416622741) (lf 12416622741)) (node (lf 15638077641) (lf 3309933) (lf 15638077641) (lf 15638077641))) (node (node (lf 47830433718279) (lf 1558296054712647754) (lf 16912769148) (lf 47830433718279)) (node (lf 1342096881098178570) (lf 1135037413527748780) (lf 15369715802) (lf 1342096881098178570)) (node (lf 136901614297269) (lf 3309861) (lf 136901614297269) (lf 136901614297269)) (node (lf 15906513101) (lf 3424633) (lf 15906513101) (lf 15906513101))))))
set_option maxRecDepth 65536 in
private def p1872003 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb02298c133082d 0x83a299c1a30352 0xf1229ac21303ae 0xdcc1ca43c58826) (w 0xe5620083fe86e7 0xf9e1ff840107cd 0xdfa29bc3c507f5 0x6b4063839b0782)) (q (w 0xf2e1b883ca86ff 0x3d41744539858e 0x14f620983e28a77 0x2d21c4c4030711) (w 0x87c0dc453f8116 0xb322a0c1d703a2 0x11b400a454381c2 0x120402d84a08a8b))) (q (q (w 0x152602780148a8f 0x126a2a5c48108c2 0x101a2a4c47f0a92 0xfac1d1454d86ea) (w 0xe961e183a48747 0x522a7c4130769 0x153c203446f88de 0x11fe23f80148aa3)) (q (w 0x6e2232c4650029 0x6e22a9c29f053a 0x10041d64555843a 0xea620983a8875b) (w 0x118400a455787f6 0x15661d683a088c3 0x10222adc0e102e9 0x16c05a455d8816)))) (q (q (q (w 0x13c423680d28abf 0x13c61cc81ac88db 0x121a2b0c0a50169 0x5d22b1c051009e) (w 0x11ba2b2c0bf0186 0x159e05280a1013a 0x2842b4c04f0169 0x15b6209839c8ad7)) (q (w 0xeac1dbc40b076d 0xeba2b8c2810adf 0x38409545738796 0x83c0e9803f0aeb) (w 0x14022bbc0530422 0x4aa2bcc51d0462 0x66c24d457b820e 0x117c00a457d8892))) (q (q (w 0x15962b2801488bf 0x49a234c4690029 0x39a029c053020e 0x77c17340e7817e) (w 0xd122bfc30d0616 0x5c22c0c2bb057e 0xdc41f445838292 0xf5620983d486e3)) (q (w 0x6160c380cb0309 0x7d20c3c40107e5 0x8440fcc21303f2 0xfce20983ee87d3) (w 0xbfa209c2f30615 0x3ec187830b03fe 0x15341f740cd819a 0x15361fd833c87df))))) (q (q (q (q (w 0xffc1af836f0819 0xbfe15e82fe86df 0xdf41ffc40306cd 0xfc2206c0c7000e) (w 0x102c1e345858816 0xc6416383f187e2 0xda41b380068b0f 0xda60eb81d286cf)) (q (w 0x8422c4c55d07c9 0xda4107458b8046 0x44c08543698426 0x4aa2c6c12b0252) (w 0x16362c680bf0182 0x2d22c7c32106bd 0x14f41ce459180f6 0x14f61f583d8873b))) (q (q (w 0x45608a8119024d 0xf5a2c9c0f1024d 0x93412043d78816 0x165e19084ea8b2b) (w 0x117a2ccc2250551 0xd822cdc05700b6 0xea41f1459d85ea 0x57c12980788b3f)) (q (w 0x9cc0dc415f80e2 0x7161358267038a 0x99c129c1d903a1 0xbd418145a184d6) (w 0xf2620083c88b47 0x100607380f302e1 0x9aa2d2c2990371 0x83a2d3c021004a)))) (q (q (q (w 0x33c09e45a980b6 0xc3407c82e68b57 0x9d40dc45ad8612 0x9ec0dc427584e6) (w 0x16c606481888b5f 0xd0c1a481610669 0x169614b85a48b67 0x4e22dac2710675)) (q (w 0xb9209cc13b0192 0x4ee1a1834701f6 0x4f407b80f90691 0x16de094812b0206) (w 0x84a110c2210aa9 0x3cc073421380b6 0x16e620081748aab 0xd82218c4310029))) (q (q (w 0xe621bac375080e 0xe660d6800707fe 0x1dc039802b004e 0x6e2013c093012a) (w 0xb441a2402b8452 0x24e15c82ae80ef 0x5d204ac1d9039d 0x3ec1a342298296)) (q (w 0x5140b842af8686 0x7940f5839887ff 0x9fc1ba83b48b77 0xed617a82ec86eb) (w 0x8ce119822f0731 0xaa1ccc2790b5d 0xfac1dd402b844e 0xf66178827f07b2)))))) (q (q (q (q (q (w 0x83a1f5c5930255 0xfda2c9c03d006a 0x16be1de83130786 0x2d2078c0f101cd) (w 0x9c421945bd80a2 0xec61e183b08b7f 0x1706132802304cd 0x170e107801f0419)) (q (w 0xa54205840906c1 0x17040e882648813 0x8342e181d28817 0x9401181728b83) (w 0x4ee126813a8b87 0x5c22e2c2d30581 0x37416645c780d2 0x73a170c2e10b93))) (q (q (w 0x172e16582cd004a 0x14ee165853b059d 0xb922e6c2db0685 0x17461a485cf81ea) (w 0xb620d6c39b0359 0xe6e16082c701da 0xef2205c2770815 0x6d411543bd8786)) (q (w 0x174e04584808787 0x171624885c50929 0x9922eac1bf0409 0xb6c18445d78392) (w 0x176e06a82c28bb3 0x53a049c0c50125 0xafc199414f8186 0xcd615f83348667)))) (q (q (q (w 0x42a158c0c50561 0x304084410b8182 0x3a605f80e88213 0xba2172c2bb05c9) (w 0xaec17342e98576 0x166e028859a85cf 0xca216cc2b305b1 0x2f40a04329856e)) (q (w 0x2e605c80d6817b 0x3fa06bc2b505f5 0x6942dd40ff8176 0x8ce0d382328283) (w 0x1a17dc04f0b6d 0xdac003436d86da 0x31e1be80c6800f 0xde21b5c39706ed))) (q (q (w 0xe5c1bd4377872e 0xdee201838486f3 0x1a1bec4050715 0xf041b6400787c2) (w 0x6b61e081ac86db 0x521c1c38f0705 0x31400a40bf817e 0x2de05b8014818b)) (q (w 0x52060c0c10029 0x11cc00a40c38186 0xe2e23e8014870b 0x521c7c4790029) (w 0x11dc00a4397888e 0x5620a80148783 0x34a006c00d01a5 0x4c06940118022))))) (q (q (q (q (w 0x34e15c82b08027 0x1752158c0090aed 0xedc1cf42b983d2 0x89415c848687c3) (w 0xd4c2414403842a 0x4400680c2880b 0xb5416b837e882b 0x2c03485b885ab)) (q (w 0xdfe2ac820a85af 0x7d2223c56f0509 0x836108820d0072 0xc24187811b05fd) (w 0x11de14a837488e7 0x11e610a85310605 0xd7211fc069047d 0x29a181c3030b12))) (q (q (w 0x734135447d8016 0xc4c1f7835a839b 0xfbe19082ad05ea 0xe822bbc0830181) (w 0x16ee18985b7830e 0x175602681c30411 0x100c2eec3e104fd 0x89424381e90462)) (q (w 0x177e2ae83c68807 0xab417a85c506b6 0x15462a882808b8b 0x178617a81e906e9) (w 0xb0413f83bd0799 0x124a1dec1e9037e 0xc842e243ef87de 0x6ec2498491092a)))) (q (q (q (w 0xfbc118848904ca 0x9621f7c4950922 0x6ec20383a90b7e 0x34c17a853b06b6) (w 0xc8424782310926 0x125420284970932 0xd6c17a84928a77 0x178e2e982668b8b)) (q (w 0xfbc29d85e58912 0xa2c20284970932 0xa5c245824b049e 0x123c0dc829d0936) (w 0xc4c175835a87df 0xfcc175c55d04fe 0xc841fd83fd0a9e 0xd6c2df833886b7))) (q (q (w 0x124c152847305a2 0x122c14584890462 0x125c24c8321052e 0x6e414e849b080a) (w 0x82a152c3ef091e 0x178c15243398746 0x123c0dc824b049e 0x10441b981a0854b)) (q (w 0x15f41b0853106b7 0x124c17a81770936 0xfbe24d828b092a 0xe400481d30421) (w 0x121c2e081f50073 0x124c1568403077a 0x8c41f785cd0922 0x122c14e828b0912))))))) (q (q (q (q (q (q (w 0xd1c2028497052e 0x954152834305a2 0x178c24781b9049e 0x123c0dc824f0496) (w 0x21c040845e849f 0xfbe00e80be854b 0x66c19dc36f0675 0x11241b7c321052a)) (q (w 0xf7a1fec27102fa 0xeba06bc0d7035a 0xab412c82ed0a7a 0xf7e11881e9037e) (w 0x126c208c34f0905 0x9c40be844906de 0x14ee2f285318866 0x7a414a85dd0409))) (q (q (w 0x9a4249849b0376 0x16fe24185d3069e 0xaa410a84870892 0x14c4244853b045a) (w 0x101424b824f0932 0xa542a885c48b83 0x2d424d80970642 0x112424185d3069e)) (q (w 0x17042cc84950b36 0x8b42988489046e 0x126424781b90a76 0x14ee1278405092e) (w 0x154624583550905 0xc8424d453b8a76 0x17161aa848a8b83 0x9cc24484830a62)))) (q (q (q (w 0x126424781b90a76 0x172a298c405092e 0x100c248853b85b6 0x100e202849704ae) (w 0x16fc2e9822d04cd 0x112414a84030912 0x8ac24980d30936 0x9e42028483069e)) (q (w 0x121c10a848f0372 0x123c0dc82790552 0x1022201c531049e 0x11e41f284490afa) (w 0xd3c249849b05ea 0x100c2cc84950906 0x6e413c824f0552 0x93e2a88531091e))) (q (q (w 0x9aa1f2c5af04fd 0x1a41214403803e 0x732204c26904ca 0xb41b3408d811a) (w 0xb3c0ed82cc839b 0x14c60df825888f3 0x10222a8c2a10551 0xa822d7c1b103ae)) (q (w 0x11ca150c1af0362 0x5ba16ec1af05ba 0x55c0a745bf8296 0x3942f1c17502e6) (w 0x9b41a345e5810e 0x17a617181b88bcf 0x16ca2f5c2df0595 0xb8c2d945ed84aa))))) (q (q (q (q (w 0x73427845ef8362 0x6c40ef85b2839b 0x31c1bd80fe89e3 0x17c60a4817486f7) (w 0x93a2f9c17f068d 0x124a2fac1b1036a 0x8c429845f783d2 0x17e610a830c8a63)) (q (w 0xb2a2f9c32b0be5 0x25c05a45fb8392 0xcb619681b88bfb 0xca22ffc037041d) (w 0xc22194c1ad07f2 0x2f21fcc47303fa 0x924121438d871a 0x9a403485d68c03))) (q (q (w 0xec41fb40698392 0x175e18f831687ef 0x96a0e3c1c70bd5 0x8c412c425b8462) (w 0x9fc2b7825e8bd7 0x8360ec820c8adf 0x832301c2710931 0xcbc1a3420d835e)) (q (w 0x7a42ee82b8865f 0xf6e1d283da8c0b 0xe62303c2db0595 0xd442d94609843a) (w 0x183612883348c17 0x53a307c1630689 0x18460b781730102 0x12c2309c3210675)))) (q (q (q (w 0x4d4093461582fa 0x22404184608c2f 0xfac074812a8c33 0x17ac118857081d3) (w 0x17ae02d82108ae3 0x153211fc249047d 0x7e42f5454d8752 0x6fc1bf853083f3)) (q (w 0x8c4223853086ff 0x28404e8460888f 0xcf429b82c48c37 0xd0a29bc17d05a6) (w 0xfc418945ed8bda 0xfc61f883148c3b 0x9a230fc307024d 0x19c06146218c02))) (q (q (w 0x7260e480e880cf 0x5ca311c1f30511 0x2fc095462581c2 0x7f410746278182) (w 0x9aa2a0c5410b5a 0xb4416146298c42 0x18b60f6820e8c57 0x18be0f081db04d1)) (q (w 0xb1c17883d7078d 0x99c00f82528c63 0x18ac1a2425384d6 0x7400f82ce8c57) (w 0x18d618684c48c67 0x151604380810a89 0x23e004800f011d 0x19a31bc5450169)))))) (q (q (q (q (q (w 0x18e60b9816f010e 0x88c23981db0421 0x88e11181d288e7 0xe6231dc1db03a5) (w 0x74a31ec20f03da 0x9ec2a8463f83b2 0x19060ca812a84f7 0x10e02180450819)) (q (w 0x11604c80730151 0xc1218ac2ad0629 0xdb41c3440d8436 0x34232436d81fe) (w 0x81a321c4bf0022 0x86c31a43e187c2 0x13c0934635842a 0xd41f74645820e))) (q (q (w 0x190a093c127024a 0xe7410343ef8026 0x190e10d81e90b46 0x66c14a835b0b39) (w 0xc3c0ff82fe8c8f 0x27405a41ff8616 0x73e23c81ce8c93 0x192e07b80f30249)) (q (w 0x190a326c5390775 0x3cc09146438266 0x37c095464f81ee 0x23604682528ca3) (w 0x194e04e84bf0025 0x62232ac12102e9 0x9cc2a0465784ee 0x132429b84c5038a)))) (q (q (q (w 0x10dc260865302fe 0x9b407980d5097e 0x5d407081d10376 0x9ac13381d900d6) (w 0x195a0e2c08b00da 0x5d407981c5019e 0x1594036826700d6 0x172036c4830116)) (q (w 0x1b20e2c25301c2 0xd2c2a8406d815e 0x6bc0d881d70486 0x1684007826903a2) (w 0x28c045848301c2 0x66c23b41d780da 0xd2c26184cb03d2 0xa8c13a820105e6))) (q (q (w 0x75c1248243054e 0x12fc22684bb096e 0xf400785a1045a 0x22c03680a30066) (w 0x882019c48301c2 0x33c06881890276 0xa9c1128267027a 0xcc2c98535024e)) (q (w 0xec007848301c2 0x22c0368035007a 0x4ac241403381e6 0x1b401a803b0066) (w 0xd0c1b185b28067 0x7442d7862f0552 0xd60c4865704d2 0x8e411b823b097e))))) (q (q (q (q (w 0x94c037817501e6 0x22c027856500b6 0xb9a036c0330a7e 0xac187413b8c5e) (w 0x1754014804283af 0xdac2b6805f00c2 0xb4c18283ed07c6 0x75c262821b0266)) (q (w 0x5440bf84c90276 0x12d4031804900da 0x10dc23184bd097e 0x1304226841b096e) (w 0x5d408f80f3046e 0x159402d825300de 0xcc29f808b009e 0x17e1ad858e8053))) (q (q (w 0xcf416880d30599 0x86c10483a1072a 0x1324136841b096e 0x3dc07d81d680c3) (w 0x1312036c2730312 0x6ec13b806d00c2 0x534037826704d6 0x5dc070817502ae)) (q (w 0x16c25f808b0092 0x13c2b280290a7e 0x120c04580330a7e 0x37c02a858c8053) (w 0xa601480090906 0xce094804f0215 0x52014c0290939 0x65a030c055009e)))) (q (q (q (w 0x193c0c1815702ba 0x2b400a810700db 0x18401480890116 0x169c01286208277) (w 0x2941a9812b0403 0x540ca8273816a 0x18409d80b50142 0x57401a40158052)) (q (w 0x65c11b823b0472 0x3cc0708121038a 0x3c005814902ea 0x1860af8266806b) (w 0x16c21180350831 0x5404e8083016a 0x15405a40158052 0x1820afc0890277))) (q (q (w 0x57c06080830322 0x60a11cc029020e 0xcd40c28277055e 0x12b213ac029069e) (w 0x12ac25284b30c86 0x9a431781d10b9a 0x1242a382770686 0xce41dd42a382c2)) (q (w 0x612153c27f0376 0x541a782750546 0x16c041802906aa 0x20c05a812102ea) (w 0x8e411d823700de 0xa4083815f0182 0x8de0458564802b 0x8e604e85650c35)))))))) (q (q (q (q (q (q (q (w 0x5213ac0df02e9 0x152a00ac029032a 0x14fc036419580aa 0x8e2036c0a1009e) (w 0x5740cb80ad04e6 0x654327818302ae 0x656014801500da 0x22c2b280550ca1)) (q (w 0xa400a806d032a 0x2c0e285f0832b 0x71413b8184838b 0x16c00a806d04ce) (w 0x20c014809d016a 0x3440ce406d832a 0x5743258183006a 0x1b40378197069e))) (q (q (w 0x27404180b500b6 0x560148015032a 0x17403483410bf5 0x27407380b5006b) (w 0xd4c069800b001e 0xd0a02ec0f30312 0x93412482690592 0x195c13340698486)) (q (w 0x2d400e80e700d2 0x6241a98355031a 0x8042b2406981e6 0x1a40cb80a100db) (w 0x12040b2808b00ba 0xa41a98355002a 0x28404e806c80bb 0xd4c02e815d032e)))) (q (q (q (w 0x594045802906aa 0xb3202ec0150902 0x99c129865701f6 0x173407d818880d3) (w 0xaa40e8822b059a 0x934124824b04d2 0x1a412181b1036a 0x232034c00900a2)) (q (w 0x159402b801f0c42 0x8a41aa80d300d2 0x1742f8817502ae 0x5424080290116) (w 0x1a40c9853e80d3 0x120404581750052 0x159202ec05d002a 0x5d2034c037003e))) (q (q (w 0x2840c785650b4e 0x22c13580690a7e 0x2740a4806080d3 0x622030c08b00d2) (w 0x34c08480cf006a 0x8ec16b80b501e6 0x3c04e81490be2 0x174030808b0016)) (q (w 0xd601480150902 0x74034c19102e9 0x22c05a80370aca 0xa400a848100ba) (w 0xd4c121406d806a 0x5d401282690492 0x284052818f0aca 0x174030803500da))))) (q (q (q (q (w 0x5401484810116 0xa62ee820a802b 0x18a201ac59709cd 0xab4254405d86a6) (w 0x1b602a812a80c3 0x23600d80210251 0x7842e7406780ce 0x1742084c345068e)) (q (w 0x42419a82510362 0x324019864a830b 0xb72019c0f701e6 0xa0a015c1b10056) (w 0x1874160418983d2 0x102400581d0831b 0xe2406341958486 0x8ae16f81b8838b))) (q (q (w 0x10da11cc2310add 0x10d211dc4c904e2 0xba2125c4b104e2 0x1bc0a7425183be) (w 0x77c30f82e484e7 0xabe0d883c28547 0x16ec15c42d78552 0x2fa16ec2ad0462)) (q (w 0x5ba16fc09f0146 0x7bc144415b82b6 0x177c16141ef8532 0x4a401b81248533) (w 0xc162b982c2806f 0x8c412d83f70631 0x28404e85648673 0x8421a0c08b0a7e)))) (q (q (q (w 0x11ca151c63b0546 0x7d429a435b835e 0x2042c1436b835e 0x2fc05080b48713) (w 0x27405f43958c92 0x193414243c38142 0x8fa1fbc1e9055a 0x22c2a2423f84c2)) (q (w 0x1056009841484c3 0x17ba211c1dd0b5d 0x77410644738366 0x11de29f8636841b) (w 0xca229bc00b0bc9 0x2ec1b642b7856e 0x4262c081088653 0x172159c2b305a9))) (q (q (w 0xd34305405d86aa 0x7e602d81f885ab 0xa8a1b6c1330c8d 0xa1c0fa42a387d6) (w 0x12fc1f741f5807a 0xfbe00d8402850f 0x1642201c0df0bc5 0x163c25845418092)) (q (w 0x11f6004847c8a8b 0x49401b81170215 0x45e0d782fe8217 0xdfa17fc08107fd) (w 0x88c10943ff83d2 0x1bc2d042238b52 0x152e00a81710aca 0xaf615d82bd0615)))))) (q (q (q (q (q (w 0x154627581bf0a41 0xb9a0e8c1d104d1 0x3840844117822e 0x2040a681748213) (w 0x7e41b581d285cf 0x49e01d812683f3 0xba6166847905d1 0x9721b5c0810181)) (q (w 0x11e60df82d30a9a 0x2fa2a6c2db0689 0x189a2b2c63901be 0x162a2c1c081010e) (w 0x764154458b80b2 0x1646009862683b3 0x5b606f808702d9 0x4f20e7c1cf059d))) (q (q (w 0xc8427e42e185c2 0x7a4178459789f2 0x16be00a81708b4f 0xd722d9c31f0639) (w 0xa6617a82ad0532 0xcd21aec013017d 0x86c27345bb849a 0xc8425845cd8856)) (q (w 0x1d402145cf895e 0x10e05580a900e6 0x1ce2ce85890b45 0x52c2df802102e1) (w 0x1d6138825a8043 0x7600e801b02e5 0xcd60a581430669 0x5240cb806502e1)))) (q (q (q (w 0xc84169829880cb 0xef611883bc8533 0x5ba08bc11703fd 0x18341a4458981c2) (w 0x22c3124345868a 0x4c00680c08b7f 0x4400684688ba3 0xef226fc4df0026)) (q (w 0xffc25c43bd855a 0x130c26384c10976 0x4c006838487ff 0xd0a286c50d0022) (w 0x146215fc2bf0576 0x82410381bf03d2 0x17761c485648bab 0x6fc10445df8c8a))) (q (q (w 0x16c606785b08bcb 0x16320e2c1c50179 0x7c410745ef80b2 0x98432a84768bf7) (w 0x4dc09a846c88ef 0x104e168841288db 0x1032305c28b0b31 0xb8c0eb461d8266)) (q (w 0xc3c17e85e883af 0xdc03342fd861a 0x19e070862502de 0x1722187c2ad0631) (w 0x5740b740fb81f6 0xb442ed45c982b2 0x17a606c86108bb7 0x187e0d181a704bd))))) (q (q (q (q (w 0xcd2314c0590255 0x185421a425584aa 0x174600885d08c2b 0x121c24b85310921) (w 0x374308462f8916 0x18de16d834881bb 0xe3a321c335068d 0x4e008800d0026)) (q (w 0x161e0df82ad0b0d 0x4a323c1130ba1 0x5fc19740138a26 0x13ec2cb835e865f) (w 0x942d0459789fa 0xa22135c17304d6 0x32c06e464983c6 0x44006835c81bb))) (q (q (w 0x8c131809486bb 0x16040c28610812b 0x7d60fd81f4830b 0xb520fdc08b0b5d) (w 0x6cc0154263857e 0xaf615e857e8057 0x152a16ac1b309e1 0x2ec1bd44f18116)) (q (w 0x35e15a80d68177 0xbf20ebc1b103ad 0x77416a42b581a2 0xb56043836a83bb) (w 0x2bc05282010681 0x7c31042018116 0x9cc13542fd87de 0x1614175427382e2)))) (q (q (q (w 0xab419c42eb876e 0x8ee11d84b886d7 0xdee25d82950899 0x96c1f7c1bf0a01) (w 0x86c2f2454b84ba 0x16be30f84ce8aff 0xe32308c1490185 0x9c42204007800e)) (q (w 0x45c15e438d89e6 0x37c0278340822f 0x540a481730aca 0x17a215ec08b03f6) (w 0x8b432445e98196 0xb7e06f82de8c3f 0xda2e8c1010ba1 0x1004114462181b2))) (q (q (w 0x2142dc46498296 0x1bc2f140858292 0x10042f845b982ea 0x2741cb44018292) (w 0x193e027853e8c9b 0x742329c1bf09cd 0x74612181b10492 0x17fa023c21f008d)) (q (w 0x35429c421f807e 0xc3e118830e8a73 0x96c12e86530a39 0x7460e885a08bff) (w 0x16b22d0c1370c41 0x4920dbc1b703fa 0x160a0fec13701b2 0x1bc2e345ad8162))))))) (q (q (q (q (q (q (w 0x15a42af81f280df 0xfa601283e88b8f 0x17ba310c19302ea 0x3dc2e845ef81be) (w 0xb3a2e8c1290256 0x2c17e465381a6 0x195605185bc85fb 0x12e21b1c3630685)) (q (w 0x5f41b74657869e 0x37607d80dc8cb3 0x1ca32dc04f0255 0x66c2ce40738266) (w 0x106430e84ac8b3b 0x2841c7465d8942 0x41c074465f813a 0x1ce0cd807281d3))) (q (q (w 0xed2330c10b0619 0x86c03943b583d2 0x9a411682a68cc7 0xf8413f426784ce) (w 0x8fc0b8426983d2 0xd601a84e8847f 0x8ca153c01b0ca1 0x82c10b804b009a)) (q (w 0x85e0df81e90572 0x97a119c23f0639 0x175427a423f845a 0x6c17e43e183d2) (w 0x5860b0818285fb 0xb8608980d305c1 0x56e0bf815b068d 0x44c15380d3039d)))) (q (q (q (w 0x19e070862500ce 0x44e07281cb0ca5 0x38401b82e10ae9 0xb861a783f88397) (w 0x49a1fcc04f0c2d 0x11c0204127801e 0x52405f4041841e 0x11e0b9817101be)) (q (w 0x1d419085570b69 0xc4c0a981c4841f 0x156429841c58632 0x38416743218bca) (w 0x156607183948aaf 0x15642eac6410169 0xfa61f486408ab3 0x1c611e807900e1))) (q (q (w 0x2ea03cc1e90051 0x5ca30bc10f02a6 0x22404e80210402 0x189611882848113) (w 0x36008800d0b21 0x17fa2c8c2350509 0x35403d82c30ae6 0x5660ac85c902e2)) (q (w 0xdfc22380490bf9 0x6560ca823c86ff 0x109211ec34f0981 0x8e425d44478a76) (w 0x8c412f453b898e 0x17ee02885fa8ca3 0x199600580870bc5 0xfa21f0c3e1040d))))) (q (q (q (q (w 0x574307405980b2 0xd0c0b0834887d3 0x1534306863682c3 0x6840bd80428c1b) (w 0x197a307c2950336 0x8c403c463781be 0x139428281bf052a 0x157c27b804906aa)) (q (w 0x14ac29182bd016a 0x146c22d863706a6 0x1e61a7852d01c2 0x49432581190025) (w 0x7a41bf445b82ba 0x524036838e86ff 0x1b62b5807902ea 0x5240c7813b071d))) (q (q (w 0x1e403681750ad6 0x1e62b5804680db 0xe3a09dc6330ae9 0x1b404080870c8a) (w 0x4e00980f70a47 0x1b2296c13d006d 0x2041c746378b06 0x5a429686370036)) (q (w 0x4e00980cb00da 0x174422d80b3032d 0x1b40b381690a26 0x4e0098101019e) (w 0x4ac0b5865f032d 0xe3c027806d054e 0x1b4153801300ca 0x148c08c813c8037)))) (q (q (q (w 0x6c0c5816f01b2 0x41c16a40138026 0x17c2009c01300da 0xbb426a401b8102) (w 0x190a032c1a50352 0xd1417281b103c2 0x1052036c1430296 0x7f409280b3826a)) (q (w 0xb5c19a418b8286 0x19c13b834704aa 0x50c0a5841500da 0x41c0b385810316) (w 0x644095406782d6 0x904124834680db 0x6fc32841b18b76 0x7f6009849483c3))) (q (q (w 0x62a120c0870c21 0xc54281418b820e 0xdac24542498a0e 0x125c24484930922) (w 0x9b40dc81ef04ab 0x28403d813f04f2 0x62c17181490362 0xd14120808b02d6)) (q (w 0x59c0a1860d0b02 0x17d419a41b18296 0x62c0d88279868e 0x9040b581670b02) (w 0x1442bd418b869e 0x1ec09f82548363 0x22c0b582410362 0x14410842558296)))))) (q (q (q (q (q (w 0x17d41a482210c76 0x59c12a826d091e 0x9040d8808b0012 0x59c13c421182d6) (w 0x954304863c84ab 0xaec1a781b100a2 0x8440a580d3059a 0x196a028c24102d6)) (q (w 0x167c30e4211820e 0x1384212825b04ab 0x109a13cc51d0a02 0xf2c30e82c1055a) (w 0x152c0df83af06e2 0x136c1b584e2854f 0x9542ff42a7854e 0xa9c27385070856))) (q (q (w 0x8c4124425584f2 0xd3c1a24249862e 0xd1c1f985d6854f 0x9e430e826d07c6) (w 0x147427084250af2 0xd3c03342798a36 0x5ac083812301f2 0x187424340678482)) (q (w 0xfd41b88067082e 0xb4418f82490162 0x50c0b38051054e 0x95207cc14b027e) (w 0x9e407c834704da 0x1440a182a705a2 0x52c03d81670316 0x3e60c581fd027e)))) (q (q (q (w 0x173430e839d0571 0x139c283852b0856 0xb4413c80f90a4a 0x59c0c58051054e) (w 0x4fc0a5814300f6 0x1440698009039e 0x52c0b582410116 0x124033848881f3)) (q (w 0x86c1f1856d040e 0x13b420f81e90c3a 0x3e427a84f709b2 0x52c02882a705a2) (w 0x22c0c581670286 0x934121405186aa 0x822033c601068e 0x8cc2f940f98436))) (q (q (w 0x59e0bf81470656 0x73c00486330b19 0x724047418b81c2 0x2fa047c023020e) (w 0x16c0948053011a 0x27402c862680a7 0x18820e4c0a5011b 0x274152845f0b36)) (q (w 0x120424180a50142 0x15c200859a83fb 0xa6424c4057816a 0x7fc1a28199092a) (w 0x32c06480f5032e 0x3c4073855502d6 0xd4c24b849b01aa 0x39e24884830926))))) (q (q (q (q (w 0x93c24c822104f5 0x5bc0bb820f0bea 0xd4c24b849b091e 0x122403d83550916) (w 0xfc07381ed0866 0x2042cd808b06d2 0x120c02b8087054a 0x144301833881cf)) (q (w 0x122421980e7027e 0xab402b807b0116 0x124c1a984970922 0x15e24183550916) (w 0x10cc24c817d041d 0x14fc03d80510912 0x524061859b0b7a 0xff424d40c38906))) (q (q (w 0x17d403840e7892e 0x122c073849902fe 0x117c21981fb0912 0x44c06185bd02e2) (w 0x125c1aa848b00ae 0x3c624d848306a6 0x17d412782210c59 0x39c24c81c7091e)) (q (w 0x3c404082a50b36 0x30c0fd84890866 0x34c24580570226 0x120c1a98355092e) (w 0x121c20881fd0936 0x16430d40578902 0x1661aa855f0ad6 0x30e0cb81150279)))) (q (q (q (w 0x85411280730959 0x118404184a281cf 0x78c0dd808f0472 0x39c2d485eb0b16) (w 0x1ec20c844b052a 0x12bc25984a500b2 0x12ac1a9834f06aa 0x15c24e84a10a8e)) (q (w 0x23e15081d880b3 0x16c04585830562 0x18fa073c27d0bd6 0x1ac2cc80e103f6) (w 0x29c23e84c50b1a 0x101c2ce808d00b6 0x164c0fa82830a9e 0x9f4073855f012e))) (q (q (w 0x78c2f5835900b6 0x63c0ba408d8b52 0x157c2b380df0c52 0x163416f84ba814f) (w 0x16c2af8593014e 0xac42fd808e814f 0x234053808b0b06 0x2362f5835900b6)) (q (w 0x29c28185fb0b05 0x4c4307408f80b6 0xdcc1bc80438086 0xa0c31383bf002e) (w 0x157c04b809d0886 0x11d426a80e70ad6 0xd6402d84c30a1e 0x23c2d481e30336))))))))) (q (q (q (q (q (q (q (q (w 0x2360468427011a 0x44c2ad806b0181 0x23e2af805b0aea 0x27c03581fb03f1) (w 0x16c2c1855f0c4e 0x4f407b816c81cf 0x4a42c68101031e 0x160c2af80df0c52)) (q (w 0x1ac2ad40f180b6 0x157c078862701ce 0x1312035c05b0b06 0x1ce20d84c300e6) (w 0x6c41f5816b0185 0x15ac02980a1020e 0x1ac007807300a7 0x1640468215044a))) (q (q (w 0x14a039c05700b6 0x8fa029c00f00b6 0x1ec1d484b90376 0xf8c32782130512) (w 0x168c05181f10caa 0x130c262837b0266 0x85411280530836 0x236145805900ae)) (q (w 0x12ec31f859900a5 0x87c2fd808b0aea 0x2404685eb014e 0xa2c02b805b00b2) (w 0x1ac11280a6811b 0x16c02c808d0b06 0x1ae039829500ae 0x894111835b0071)))) (q (q (q (w 0x113408380530aea 0x16c043808b0b06 0x15c02c806b06b2 0x1ce06f86408073) (w 0x11342b5809d072e 0x16c03580390abe 0x157a01cc05700b2 0x39a035c05b0392)) (q (w 0x132c1a5808f0bde 0x33c0a7406b80d6 0x74c09e834b03f6 0x14d41f58575044a) (w 0xec2c984cb0426 0x3c2b5803d024e 0x16c2af806b0012 0x3740e582e88077))) (q (q (w 0xc1403a403d81c2 0xe641a4406b85a6 0x5a403584c900eb 0x4ac15184bb01aa) (w 0xab401f81f103da 0x131401e84c106d2 0x16c2c1808700f6 0x22c25c8437097e)) (q (w 0xf606984c70986 0x6ec106860b0a75 0x17ac2fd82b103c6 0xd2c01e82250b52) (w 0x22c03d84cb0972 0xf602d803b0b06 0xa8c11282e10081 0x41c02981350aea))))) (q (q (q (q (w 0x160c01e80a10c8a 0xe401d80870116 0xe602b805b00b2 0x12dc04e80730c4d) (w 0x2d401c805700b2 0x68409881c48077 0xf3c1e383730b0a 0x139418582d10586)) (q (w 0x43408e836d0462 0x114426f84eb09b6 0x5741a78355055a 0xd4c0cb84e70332) (w 0x35406c811f0242 0xaf426c846709ba 0x138c0bb841d00b2 0x5d401c84b700ae))) (q (q (w 0x5241c4855b09c2 0x1542348063013a 0x15c01c84b70076 0x12dc02b856b00b2) (w 0x15ec25b403b8072 0x21c04084690ac6 0xe402b80590076 0x9c41a384e8807b)) (q (w 0xfa401a403f84da 0x5641d582d105d6 0x58c14a803f04b6 0x136c26f84510462) (w 0x138c1aa8115055a 0x5a41a7819709d6 0x138401e80d902d6 0x41c1a9857509ce)))) (q (q (q (w 0x11a421d85630142 0xec03d80870102 0xe425b82bd09b2 0x5ca01ac05700b2) (w 0x2d201cc16f00a2 0x29401dc055010e 0xfe050864c807b 0x212020c1b303ad)) (q (w 0x40c1fc40518016 0xa6014803480a7 0x17b202bc00b0801 0xb7401a4059857e) (w 0x1ae23c803480b7 0x802039c3f70069 0xa3c0d64085813a 0xfbc276408d8526))) (q (q (w 0x1402047c3e10412 0x13b421085050afe 0x10dc0be84c8814f 0x3762a7827e8187) (w 0x39e2d383db0415 0x3c6226819b0995 0x1922059c1370165 0xc7c2a640218042)) (q (w 0x77c18382e481eb 0xcfc2df818a81ef 0x130207bc0c901ee 0x130c25d84c700b6) (w 0x654205805b8972 0x4e424e80f70a86 0x34c1a6831f069e 0x6d419981af042a)))))) (q (q (q (q (q (w 0x874067834b06ca 0x3de08c811b0552 0x3240ef832d04a1 0x80c01a410181a2) (w 0xaa409bc2af0227 0xccc0c18074827b 0x34406480cf027a 0xaa407b81010696)) (q (w 0x33e08c811b06ca 0x3440dc842300b5 0x150c09b8215063e 0x3dc08080cf0272) (w 0x34c1a68365069e 0x46408d82a90696 0x16c09a848280b7 0x344115405b869e))) (q (q (w 0x33e02d829f053a 0x146c096840d0849 0xef413f83bb06e2 0xb8c168803503d2) (w 0x16c14580cf0aa6 0x130a067c23101a2 0x12ea067c0cf069e 0xa6c06780f7869e)) (q (w 0xd3c26340cf80b6 0x33e06781018696 0x76c06784090cad 0xd2c14e80d10aa6) (w 0x16c1b1805b0536 0x33e188847280b7 0x1092068c3530855 0xc242ec82d1077a)))) (q (q (q (w 0x77430284468233 0x163c2168119042a 0xdd42a782f3080e 0x10ac069823104fe) (w 0x7a41ac820306a6 0x8c40684119883e 0x107c08c84290bc2 0x106420d8417057a)) (q (w 0xb0a068c19b052a 0x1302075c0ef01d6 0x12aa077c4c3055a 0xf4c16c406180c2) (w 0xdbc1a785208233 0x5dc22b82bd071a 0x12441a9851d0712 0x146a08dc4c10952))) (q (q (w 0xa541b682690bf2 0xd3c0cb8521023a 0x17c4286811f0242 0x46c28f818102fe) (w 0xaf427980350462 0x5dc0a48457084a 0x147405a80490712 0x124404e851906a6)) (q (w 0x140208dc4c10952 0x15ac1c2811b06aa 0x10a08dc4c10922 0x1482021c2950336) (w 0xdcc1bc8043047a 0x25c0f48285077e 0x2d428085790a32 0x37c02a803d0452))))) (q (q (q (q (w 0x109422b811b002e 0xd423884d30a16 0x124422082bd09e6 0x115a00bc4a90982) (w 0x5d201ec5210336 0x2c201404380da 0x32e06585aa80db 0xe5a08dc35301e1)) (q (w 0x178a09ac081010e 0x73c005802300d2 0xdba005c0d30ca6 0x12c412580698c2a) (w 0x80c225865d05b6 0x126209bc2d1006a 0x4e622484330cb2 0xb6c203858f0931))) (q (q (w 0x178413f84950a9e 0x11242be81e9052a 0x14da09ec3590926 0x73c00f80230baa) (w 0xf8a0a7c0e10aae 0x4dc0f4829501ba 0x4f40a784ab0896 0x80c188823101a6)) (q (w 0x12ba06ec257006a 0x131209bc49d06a6 0xd7c0bb80c301ea 0xdcc20381a10b3a) (w 0xdec2d383dd07aa 0x3f408384c3089a 0x13c08d812d0aea 0x9f404380c5006e)))) (q (q (q (w 0x34c17382ab006a 0x156a07ac35901c2 0x4dc06980f50636 0x46e202849681eb) (w 0x542df40f581ea 0x156c0ab864682b3 0x7c01180fb0252 0x5640e785c30276)) (q (w 0x3842ab85430576 0x80c09b80f50236 0x5640a7401f806a 0x125207ac0350406) (w 0x4f42f085cb0056 0x122411882030926 0xd642be8449052a 0xd400f831101ea))) (q (q (w 0xb3c2e181ce81f7 0x4e2094c0350406 0x7a4133826d04ee 0x124c2248295006a) (w 0x5cc07283410092 0x120c07d80150116 0x34c00f831101ea 0x172a072c01f0622)) (q (w 0x34c10184a301ba 0x12b4015801f0622 0x112c14a84190cc6 0x39401a83590956) (w 0x9dc03484b08057 0x124015826704da 0x7a42258295003e 0x156401a80e50956))))))) (q (q (q (q (q (q (w 0xae072849d0902 0x8c0838577039d 0x17a011c2cf0256 0x58202fc4b10c2a) (w 0x992034c2cb012a 0x19c03482c904ee 0x1184322812d00be 0xa5413e80150106)) (q (w 0x36c071844b0336 0x34c01580b10046 0x80c24e801f0622 0x8e0728481006a) (w 0x153c30384070a89 0x178413f81bb095a 0x8c25182310ade 0x34c0f4802b00f6))) (q (q (w 0x112c14a819b0956 0xd400f831101ca 0x8e06980f4803f 0xe140de81c10399) (w 0x1ec04080870472 0x1141af8325002e 0xefc2a78379080e 0x11041ba827f05ee)) (q (w 0x14642bc829503d2 0x11c401e84570a3a 0x9f427984d30a16 0xd6415e801f006a) (w 0x15042b7402b86a6 0x104c162403d8052 0xf2406a811f06c2 0xe842f880130aba)))) (q (q (q (w 0x82c1c58663073e 0x2d402480550856 0x17e0cd80350ad6 0x5f417b826f056d) (w 0x6841b0835f04ba 0xe841b9855d075a 0x85a033c3a7073e 0x54403382b90432)) (q (w 0x5ac0cb8115033a 0x1914095812d0856 0x21c1c5804f020e 0x11ec02f807b0102) (w 0x69c118822f0a2a 0xd4c1ac81e9007a 0xac0df819b052a 0x1dc162405f806a))) (q (q (w 0x3540b4831f0a4e 0x1574095835f0b1e 0xeac02781070796 0x21c12f83c1075e) (w 0xd40df807b0102 0xd8413780d680cf 0xe8c2ae802701f2 0xecc1d783ab06ee)) (q (w 0xc82034c03504be 0x1fc0a0826f0432 0xd74122810d00d2 0x4840cb815d00e2) (w 0x18c0a485f101b2 0x15421381770782 0x15ac05a80470092 0xf40f281eb00ce))))) (q (q (q (q (w 0x143c28885250462 0x6fc02f847509aa 0xd4c15e803504fa 0x11e0cd82950056) (w 0x71407581310341 0xf2c0c380d1008a 0xeec1dc837306f2 0x9fc1ba810f077e)) (q (w 0xab40cd829507b2 0xc2a022c03503d2 0x18aa02fc1250bb6 0x5740b1859701aa) (w 0xe440cb855d0b92 0x4b423681a10286 0x14f417682f300be 0xaf427c82ad0796))) (q (q (w 0xd9c0e1863080bf 0x49406380bb01aa 0x4b4098809b064e 0x103c0d0818906be) (w 0x66c02f83930776 0xab423584cf09de 0x7a4015835309f2 0x13d414a86630026)) (q (w 0x18e01a8359057a 0x19e083819108ed 0x18c1c9812f0341 0x66c015835300be) (w 0x198c009806703d2 0xd6415e84f5052a 0xbe405d405f806a 0xf1c1eb85a705da)))) (q (q (q (w 0x65c1f482d10586 0xe4016814301aa 0x177c27d856508da 0x5f40bc817b0712) (w 0x198c009805f02ee 0xd40f482ad052a 0x11ac27a8045046a 0xd4c27c802b09de)) (q (w 0x107c21e82bd00ce 0x7a401e4039857a 0xd422284430462 0x11414a842e808b) (w 0xf241da839a808b 0xe7c1d083d107ae 0x9bc138820b035a 0xab405a837f0092))) (q (q (w 0x8c401e828d0522 0x17e01a81e9037e 0x41c0958539075d 0x1ec09a80b104be) (w 0x117411882ad00be 0x11c22c8455089e 0xd4c01a81bf008a 0xe422940458056)) (q (w 0x9d201cc2bd008a 0xfe050803f026a 0x1160ba80df0785 0x984023c1bf0471) (w 0x21c1e0838b03d2 0xfc14a804500f6 0xe404e80a10326 0xae01a83530056)))))) (q (q (q (q (q (w 0xb1c02e81bf0945 0xf2c2ea80d5004a 0x12ac03081890776 0x7c2548035095e) (w 0x27404b844b052a 0xd4c01580af0c36 0x9dc2e783e4804b 0x128c1298267045a)) (q (w 0x2d4024843500be 0x12bc255806103d2 0xd4101802506a6 0x7c254849f094e) (w 0x96015844b052a 0x26058800901d1 0x12bc02386190945 0x2425581e906a6))) (q (q (w 0x112c14a802500f6 0x7c01a802b0952 0xc7418f833a8013 0x8b411d84c90186) (w 0xf429d8167028e 0x168402981bf001a 0x2b405885ad0972 0xd413e807b0116)) (q (w 0xd5a012c4bf093a 0xdcc0d080c302ce 0x49c0c4812d077e 0x14c0068569012e) (w 0xd413e804f0b42 0xae07884bf093a 0x75415682b3056d 0x91c0aa81f70222)))) (q (q (q (w 0xb1c162836106be 0x101c05480ab0572 0x153c1bc83a30796 0x6fc0c483bf0776) (w 0x13c425c85fd006a 0x80c2c680d501be 0xd425a84630982 0xd7c0a685b28073)) (q (w 0x8b4118855d098e 0x6fc1058029073e 0x15427884650972 0x9401580390092) (w 0x113424e84c10406 0x24078827d06f6 0x24c01a81e906b2 0x198c20d4025803e))) (q (q (w 0x113401a8025098a 0x130c004827d06f6 0x24412f40098012 0xee41bc83ad0152) (w 0x8c42b88281077e 0x8c41358488804b 0xa601a8203045a 0x74424485870925)) (q (w 0x15c00e813f01aa 0x2d4014817102e6 0x120401a820304fa 0x7618884830922) (w 0x6fc11885f70079 0x124401a85d30912 0x7c0048449052a 0x122402f84928053))))) (q (q (q (q (w 0x1244014801d002a 0x10cc242848d003e 0x76004811b0012 0x92014c0090235) (w 0x222012c035037e 0xa40128489002a 0x25c04e80a108be 0x15f414a8433003a)) (q (w 0x124424083590892 0x260048483003e 0x1440e882fd0a7d 0xd410184890116) (w 0x46c18884830902 0x141c004852e803b 0x7e2638355069e 0xd4c00f402586a2))) (q (q (w 0x10fc13885088053 0xae12e825f0462 0x7a01cc0090995 0x52c00f403f8636) (w 0x1461888594808f 0x16202bc3110bc5 0xc441ff40598622 0x17e188862e80bb)) (q (w 0x9ca030c3110309 0xc442f440638622 0x1a6188808480cf 0x742038c3110b71) (w 0xc4433240778622 0x7e010801e80ff 0x1b2010c3110045 0xc440a740238622)))) (q (q (q (w 0x2e188800a80db 0x20400785f10b19 0x129400484b2801f 0x21606480cc8107) (w 0x22628180090a51 0x159c004834f08fd 0x24e11b84608123 0x20e1a783550105)) (q (w 0x15a405f4095857a 0x24245409b82be 0xe425d40a98936 0x2ae01281010073) (w 0x127205dc34d01ed 0x54c00340838106 0x26604c8590800f 0x2fe2ad818f0ae9))) (q (q (w 0x18941e081e908d1 0x31e04b809d0ace 0x1192064c3550151 0x12fa04fc09f0146) (w 0xd3c28b40cd86aa 0x12fc06684ff0012 0x42068c1b9019b 0x3342d24011819a)) (q (w 0x36066800c81a7 0x1d206bc0cd06b9 0x3340594075819a 0x21604281168167) (w 0x2f2066c0290969 0x2e4191838106fa 0x14cc189831901da 0xeac1e58585058e)))))))) (q (q (q (q (q (q (w 0x10e41388259075e 0x134c25a82bd099e 0x1400081a90346 0x135c242849f034e) (w 0x840664005819a 0x1405ec49f090a 0x14cc07680b8800b 0x40d481a3058e)) (q (w 0xe0c18081188003 0xb1c000806501da 0xe8c1e5853d040a 0x68c0c6831307ea) (w 0x6ac0d381a9034a 0x3b430b4001819a 0x14cc03282f10632 0xf2c29e8585058e))) (q (q (w 0x6940d183af0756 0x69c00184d10352 0x2d2001c4d5019a 0x82c09f8049008a) (w 0xf341fa83a50632 0xd0c16882c10796 0x16bc12c807b04da 0x133c000831f0006)) (q (w 0x68c05e82bd09a6 0x3340d381a9034a 0x12d424f8337090a 0x608984cd000a) (w 0xe24a80130989 0x120c24e80210201 0x2640878328800b 0x12c0f483df0b4e)))) (q (q (q (w 0x130c077805d009a 0x9f412b844d0836 0xeac1db83af0a7a 0x426080350a62) (w 0x132c07886128027 0x2d4011809e8097 0x13624184bb093a 0x5dc061822700e9)) (q (w 0x79c17980270612 0x4ac07e82f105de 0xb0416382d101aa 0x3bc1bb83cb0a7a) (w 0xb41d983af0986 0x13403d858304ba 0x6fc25e8463093a 0x113424180350982))) (q (q (w 0x9e00084370836 0xec4105861f04b1 0x1041e680d3074a 0x6fc06a811f058e) (w 0xb60248483006a 0x34c11385c70511 0x5fc05980410cc2 0xb40b9817500e2)) (q (w 0x120c260849d01de 0x6bc11381b6805b 0x1c4144404183e6 0xa2c14d804a809b) (w 0x47c2d880848097 0xa24026834d00de 0x127401a82030082 0x120c02a804f08ca))))) (q (q (q (q (w 0xb426480c30096 0x12ec01380af0162 0xcf41f3861c804f 0xd426480c305a6) (w 0x68405d80f0805b 0x132a020c3ed06e6 0x4cc02085a30176 0x130c00180350436)) (q (w 0xc7c0844041893a 0x32c1818565006e 0x132c03082f505fe 0x1040bb819f0176) (w 0x4cc10d802d0986 0xd426084830836 0x127400980270006 0x1dc051809a8027))) (q (q (w 0x18c0a281730126 0x22c0fd80150046 0x120c24e80350406 0xc7c1f882c6804f) (w 0x5c41a380d5027e 0xa5c15a402d82e6 0x15fc10a84c50552 0xb1c1e683a50bca)) (q (w 0x6fc24180d5023e 0x18d201bc049006a 0x6842f2812d0216 0xf3c1e68373074a) (w 0x188a020c483006a 0xb441318059036a 0xd3407880410582 0x5fc143803700e2)))) (q (q (q (w 0x80c077802d02ee 0x9b401a84c1037e 0x2d4024841b0ad2 0x4c11d8023013e) (w 0x127424180270972 0x34419882868047 0x13141a680cf00a6 0x1441f181ef0c3a)) (q (w 0xd241a383c505a2 0x120c06a8169058e 0x2b401a84b9037e 0x1274043808108ca) (w 0x14c17d402d8836 0x3bc016815b050e 0x8c040808708ca 0x8ec13684c10906))) (q (q (w 0x127401384b90026 0x119408181228047 0x120c24e80810162 0xc3c2db820a805b) (w 0x5d4007813f0092 0x120c03f802d00ae 0xd40f4849d037e 0xf40468386801f)) (q (w 0x18c404b803101fe 0x9bc00780d500e6 0x12f402d844d086e 0x434118826d037e) (w 0x3bc000803503d2 0xe419782870986 0x9b411d80230976 0x127401384b90026)))))) (q (q (q (q (q (w 0xe2007c0ab0982 0x840078025000a 0x16241849d001e 0x16242df803f0251) (w 0x127406c80210066 0x2aa007c0050906 0x1274002818100ce 0x1ac00140138906)) (q (w 0x168406184b90476 0x5cc31c807b0116 0x120c24e800501b2 0xcc00240038992) (w 0x4c00140058906 0xe002800f0982 0x16001834f0191 0x3e00180290042))) (q (q (w 0x72009c3550005 0x5cc00f806906aa 0xc12b808b012a 0xd3c001401d801e) (w 0x862b08002803f 0x169a011c34f0151 0x961d7848b0a7a 0x9e00180790009)) (q (w 0xb6163857303c1 0xc600185dd0009 0x154429082ad0059 0xd4101800909fa) (w 0x9742f3802a805b 0x6fc16383cd0762 0xb428084ed055a 0x22408a800d02c6)))) (q (q (q (w 0xd3c1aa8029032e 0xd40188107009e 0x1ec00e800f0006 0x5ac00280d901aa) (w 0x2842b2400d804e 0xc0028389001a 0x341088030801b 0x242006c0050006)) (q (w 0xc04e80a1010e 0xbc03e8006803b 0x97c18783130032 0xeb40c3820b0b4e) (w 0xeec1dc83a30a7a 0x31c11881e9055a 0x159c05b84310782 0xc04e80a10406))) (q (q (w 0x60008035037e 0xc06f80550085 0x112000c01d0002 0xc00e8001008e) (w 0x401180028003 0x8a000c003014a 0x5a003c003014a 0xc0438055017e)) (q (w 0x31403683848033 0x3400a80350406 0x64001809d0142 0xc0148001000e) (w 0x2400f84fc8003 0xc052800109da 0xec000c00d002a 0xd3c00484fc800f))))) (q (q (q (q (w 0x54001835509da 0x7a40734019801a 0x6c060401d806a 0x7e0018107000e) (w 0x92004c00908dd 0xa4010805f055a 0x6400180350406 0xd3c2e040218922)) (q (w 0xea41fd85b50052 0x6fc010807b04ba 0xd4138800f0922 0x10cc07e801902ee) (w 0x7c0018493001a 0x6040bf8010801f 0xc082800f0932 0x2d2007c01f001a))) (q (q (w 0x7c000800f054a 0xab400e85c4801f 0xa402480fd0926 0x6fc001801f001e) (w 0x2a007c0350032 0x3400a80350406 0x1242005c0030052 0x2e00f800b001e)) (q (w 0x13c00d80090a91 0x1c009834f0256 0x26001800b000a 0x7a410a830d014d) (w 0xf341d2820b011e 0x5c0df82ad058e 0x57404480d7023a 0x47c1aa8197069e)))) (q (w 0x3841ca80490242 0x6400a8035000e 0xa40b280f301aa 0xc006800902d2) (w 0x4180050002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1872003 : (runProg 5 (evenMask 217) (s1872003,get4 s1872003 0) p1872003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h23 h31 h32 h59 h61 h79 h80 h95 h97 h111 h112 h117 h119 h123 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u55 := (R u63 (R u31 Z3245 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have good : Claims4 f s1872003 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1955,Z3861,(R u1 Z11 1)⟩,⟨(R u79 Z550 79),(R (R Z2299 u47 47) u61 61),(R (R Z4017 u23 23) u27 27),(R u79 Z550 79)⟩,⟨Z1051,Z2871,Z4127,Z1051⟩,⟨Z1429,Z3500,Z1429,Z1429⟩⟩,⟨⟨(R u65 Z128 65),(R u112 Z2042 112),(R Z3908 u72 72),(R u65 Z128 65)⟩,⟨(R u79 Z658 79),(R Z2380 u78 78),(R Z4038 u27 27),(R u79 Z658 79)⟩,⟨Z1167,Z2966,Z4157,Z1167⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z3683,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩⟩,⟨⟨Z244,(R Z2114 u97 97),(R Z3934 u76 76),Z244⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2615 u55 55) u59 59),(R Z4059 u29 29),(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1256 u27 27) u29 29),Z3117,(R (R Z1256 u27 27) u29 29),(R (R Z1256 u27 27) u29 29)⟩,⟨Z1764,Z3756,Z1764,Z1764⟩⟩,⟨⟨(R Z378 u16 16),Z2200,(R Z3984 u27 27),(R Z378 u16 16)⟩,⟨Z961,Z2682,Z4108,Z961⟩,⟨(R u82 Z1329 82),(R (R Z3201 u61 61) u64 64),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 Z1839 98),Z3823,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z1983 u47 47) u55 55),Z3874,(R u65 Z24 65)⟩,⟨(R u79 Z556 79),(R Z2324 u111 111),(R Z4023 u23 23),(R u79 Z556 79)⟩,⟨(R Z1072 u117 117),(R (R Z2906 u119 119) u128 128),Z4131,(R Z1072 u117 117)⟩,⟨(R (R Z1446 u76 76) u96 96),Z3553,(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨Z158,(R u112 Z2054 112),(R Z3914 u72 72),Z158⟩,⟨(R Z694 u16 16),(R (R u112 (R Z2482 u111 111) 112) u128 128),(R Z4044 u27 27),(R Z694 u16 16)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2989,(R Z4161 u117 117),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3716,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z300,(R u98 Z2145 98),(R (R Z3943 u23 23) u78 78),Z300⟩,⟨(R u82 Z906 82),Z2630,(R Z4063 u29 29),(R u82 Z906 82)⟩,⟨Z1273,(R (R Z3122 u123 123) u128 128),Z1273,Z1273⟩,⟨Z1789,Z3787,Z1789,Z1789⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z2221 u111 111) u123 123),Z3994,(R u65 Z447 65)⟩,⟨Z967,Z2699,Z4112,Z967⟩,⟨Z1375,Z3318,Z1375,Z1375⟩,⟨Z1866,Z3829,Z1866,Z1866⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z2009 u111 111) u119 119),Z3879,(R u65 Z29 65)⟩,⟨Z569,Z2337,(R Z4028 u23 23),Z569⟩,⟨(R u18 Z1095 18),Z2912,(R Z4144 u117 117),(R u18 Z1095 18)⟩,⟨(R u125 Z1491 125),Z3615,(R u125 Z1491 125),(R u125 Z1491 125)⟩⟩,⟨⟨(R u1 Z211 1),Z2076,(R Z3921 u76 76),(R u1 Z211 1)⟩,⟨(R u80 (R u79 Z755 79) 80),(R (R Z2539 u97 97) u117 117),(R Z4048 u27 27),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u32 Z1199 32),Z3007,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u98 Z1736 98),Z3722,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u79 Z341 79),(R u98 Z2157 98),(R Z3949 u78 78),(R u79 Z341 79)⟩,⟨(R u82 Z912 82),Z2647,Z4087,(R u82 Z912 82)⟩,⟨Z1288,(R u127 (R u125 Z3162 125) 127),Z1288,Z1288⟩,⟨(R Z1795 u97 97),Z3799,(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩,⟨⟨Z455,Z2233,Z4005,Z455⟩,⟨(R u82 Z997 82),(R (R Z2726 u55 55) u61 61),Z4117,(R u82 Z997 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3335,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1893,Z3835,Z1893,Z1893⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2018,(R (R Z3901 u27 27) u72 72),(R u1 Z99 1)⟩,⟨Z625,(R u112 Z2357 112),(R Z4032 u23 23),Z625⟩,⟨(R u82 Z1113 82),(R (R Z2938 u59 59) u61 61),(R Z4153 u117 117),(R u82 Z1113 82)⟩,⟨Z1500,Z3632,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z233 65),Z2103,(R Z3926 u76 76),(R u65 Z233 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R u82 Z2577 82) 98),(R Z4054 u29 29),(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1232 u72 72) u96 96),(R (R Z3092 u59 59) u64 64),(R (R Z1232 u72 72) u96 96),(R (R Z1232 u72 72) u96 96)⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3737,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨Z345,(R (R Z2191 u47 47) u59 59),(R (R Z3956 u78 78) u117 117),Z345⟩,⟨Z948,Z2673,Z4103,Z948⟩,⟨(R u82 Z1319 82),Z3177,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u98 Z1827 98),Z3806,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u78 78),(R u112 Z2261 112),Z4010,(R (R (R Z511 u66 66) u76 76) u78 78)⟩,⟨(R u82 Z1009 82),Z2762,Z4121,(R u82 Z1009 82)⟩,⟨(R u32 Z1406 32),Z3439,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u98 Z1932 98),Z3848,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1958,Z3866,(R u1 Z14 1)⟩,⟨(R u79 Z551 79),(R (R Z2300 u47 47) u61 61),(R (R Z4018 u23 23) u29 29),(R u79 Z551 79)⟩,⟨Z1052,(R (R Z2883 u55 55) u64 64),(R Z4128 u117 117),Z1052⟩,⟨(R (R Z1441 u76 76) u96 96),Z3506,(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩⟩,⟨⟨(R u65 Z129 65),Z2043,(R Z3911 u72 72),(R u65 Z129 65)⟩,⟨(R u79 Z659 79),(R u112 (R u80 Z2474 80) 112),(R Z4039 u27 27),(R u79 Z659 79)⟩,⟨(R Z1176 u95 95),Z2969,(R Z4158 u117 117),(R Z1176 u95 95)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3684,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z249,(R Z2115 u97 97),(R (R Z3935 u76 76) u117 117),Z249⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2616 u55 55) u59 59),(R (R Z4060 u29 29) u117 117),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1262,(R (R Z3118 u123 123) u128 128),Z1262,Z1262⟩,⟨Z1765,Z3763,Z1765,Z1765⟩⟩,⟨⟨Z406,Z2205,(R Z3985 u29 29),Z406⟩,⟨Z962,Z2690,(R Z4109 u117 117),Z962⟩,⟨(R u82 Z1332 82),(R u125 Z3209 125),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z1852,Z3826,Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1984 u47 47) u55 55),Z3875,(R u65 Z25 65)⟩,⟨(R u79 Z557 79),Z2329,(R Z4024 u23 23),(R u79 Z557 79)⟩,⟨(R Z1074 u117 117),(R (R Z2907 u119 119) u128 128),Z4141,(R Z1074 u117 117)⟩,⟨(R u125 Z1480 125),Z3555,(R u125 Z1480 125),(R u125 Z1480 125)⟩⟩,⟨⟨Z159,(R Z2060 u72 72),(R Z3915 u72 72),Z159⟩,⟨(R Z695 u16 16),Z2488,(R (R Z4045 u27 27) u117 117),(R Z695 u16 16)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2995,Z4162,(R (R Z1181 u95 95) u119 119)⟩,⟨(R u34 Z1714 34),Z3718,(R u34 Z1714 34),(R u34 Z1714 34)⟩⟩,⟨⟨Z304,(R u98 Z2148 98),(R (R Z3944 u27 27) u78 78),Z304⟩,⟨(R u82 Z907 82),(R (R Z2641 u119 119) u123 123),(R Z4064 u29 29),(R u82 Z907 82)⟩,⟨Z1274,(R u127 (R u125 Z3151 125) 127),Z1274,Z1274⟩,⟨Z1791,Z3789,Z1791,Z1791⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z2222 u111 111) u123 123),Z3995,(R u65 Z449 65)⟩,⟨(R u18 Z972 18),Z2706,Z4113,(R u18 Z972 18)⟩,⟨Z1381,Z3323,Z1381,Z1381⟩,⟨Z1867,Z3830,Z1867,Z1867⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z2010 u111 111) u119 119),Z3881,(R u65 Z31 65)⟩,⟨(R Z588 u16 16),Z2338,(R (R Z4029 u23 23) u117 117),(R Z588 u16 16)⟩,⟨(R u82 Z1103 82),(R (R Z2933 u59 59) u61 61),Z4146,(R u82 Z1103 82)⟩,⟨(R u125 Z1492 125),Z3617,(R u125 Z1492 125),(R u125 Z1492 125)⟩⟩,⟨⟨(R u65 Z225 65),Z2077,(R (R Z3922 u23 23) u76 76),(R u65 Z225 65)⟩,⟨(R u79 Z761 79),(R u34 (R u18 Z2557 18) 34),(R Z4049 u27 27),(R u79 Z761 79)⟩,⟨(R u32 Z1202 32),Z3015,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u98 Z1737 98),Z3724,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨Z342,(R u98 Z2158 98),(R Z3950 u78 78),Z342⟩,⟨(R u82 (R Z916 u66 66) 82),Z2652,Z4091,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u18 Z1297 18),(R u127 (R u125 Z3163 125) 127),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R Z1796 u97 97),Z3800,(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩,⟨⟨Z460,(R u112 Z2250 112),Z4006,Z460⟩,⟨(R u82 Z998 82),Z2753,Z4118,(R u82 Z998 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3339,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R Z1901 u97 97) u117 117),Z3837,(R (R Z1901 u97 97) u117 117),(R (R Z1901 u97 97) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2021,(R (R Z3902 u29 29) u72 72),(R u65 Z125 65)⟩,⟨Z627,(R u112 Z2358 112),(R Z4033 u23 23),Z627⟩,⟨(R u82 Z1115 82),(R u125 Z2956 125),Z4154,(R u82 Z1115 82)⟩,⟨(R u32 Z1516 32),Z3639,(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩,⟨⟨(R u65 Z237 65),Z2106,(R Z3928 u76 76),(R u65 Z237 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R u82 Z2583 82) 98),(R Z4055 u29 29),(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1233 u72 72) u96 96),(R (R Z3094 u59 59) u64 64),(R (R Z1233 u72 72) u96 96),(R (R Z1233 u72 72) u96 96)⟩,⟨Z1746,Z3738,Z1746,Z1746⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z2193 u47 47) u59 59),(R Z3957 u78 78),(R u79 Z346 79)⟩,⟨Z950,Z2678,Z4104,Z950⟩,⟨(R u82 Z1323 82),(R (R Z3198 u61 61) u64 64),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1828 98),Z3808,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z512,(R u112 Z2266 112),Z4011,Z512⟩,⟨(R u82 Z1011 82),Z2776,Z4122,(R u82 Z1011 82)⟩,⟨(R u32 Z1411 32),Z3458,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u98 Z1936 98),Z3858,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z1979 u47 47) u55 55),Z3868,(R u1 Z16 1)⟩,⟨Z554,(R (R Z2302 u47 47) u61 61),(R Z4020 u23 23),Z554⟩,⟨Z1057,(R (R Z2884 u55 55) u64 64),Z4129,Z1057⟩,⟨(R (R Z1443 u76 76) u96 96),Z3517,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩⟩,⟨⟨(R u65 Z130 65),(R u112 Z2045 112),(R Z3912 u72 72),(R u65 Z130 65)⟩,⟨(R u79 Z660 79),(R u112 (R u80 Z2476 80) 112),(R Z4040 u27 27),(R u79 Z660 79)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2971,(R Z4159 u117 117),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3686,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨Z261,Z2117,(R Z3937 u76 76),Z261⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2619 u55 55) u59 59),(R Z4061 u29 29),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1264,(R (R Z3119 u123 123) u128 128),Z1264,Z1264⟩,⟨Z1777,Z3784,Z1777,Z1777⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z2217 u111 111) u123 123),(R Z3986 u29 29),(R u65 Z443 65)⟩,⟨Z963,Z2696,Z4110,Z963⟩,⟨Z1369,(R Z3229 u128 128),Z1369,Z1369⟩,⟨Z1854,Z3827,Z1854,Z1854⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z2005 u111 111) u119 119),Z3876,(R u65 Z26 65)⟩,⟨Z558,Z2335,(R Z4026 u23 23),Z558⟩,⟨Z1076,(R (R Z2909 u119 119) u128 128),Z4142,Z1076⟩,⟨(R u125 Z1483 125),Z3559,(R u125 Z1483 125),(R u125 Z1483 125)⟩⟩,⟨⟨Z194,Z2064,(R Z3916 u72 72),Z194⟩,⟨(R u80 (R u79 Z751 79) 80),Z2499,(R Z4046 u27 27),(R u80 (R u79 Z751 79) 80)⟩,⟨Z1182,Z3003,Z4164,Z1182⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3719,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z307,(R u98 Z2151 98),(R (R Z3945 u29 29) u78 78),Z307⟩,⟨(R u82 Z909 82),(R (R Z2642 u119 119) u123 123),Z4079,(R u82 Z909 82)⟩,⟨Z1277,(R u127 (R u125 Z3153 125) 127),Z1277,Z1277⟩,⟨Z1792,Z3791,Z1792,Z1792⟩⟩,⟨⟨(R u65 Z450 65),Z2223,Z3996,(R u65 Z450 65)⟩,⟨(R u18 Z974 18),(R (R Z2721 u55 55) u61 61),Z4114,(R u18 Z974 18)⟩,⟨(R Z1388 u95 95),Z3325,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z1882,Z3832,Z1882,Z1882⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z2011,(R Z3899 u72 72),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R Z590 u16 16),Z2339,(R Z4030 u23 23),(R Z590 u16 16)⟩,⟨(R u82 Z1107 82),(R (R Z2934 u59 59) u61 61),Z4147,(R u82 Z1107 82)⟩,⟨(R u125 Z1493 125),Z3619,(R u125 Z1493 125),(R u125 Z1493 125)⟩⟩,⟨⟨(R u65 Z231 65),Z2083,(R (R Z3923 u27 27) u76 76),(R u65 Z231 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 (R u18 Z2560 18) 34),(R Z4051 u29 29),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1212,Z3016,Z1212,Z1212⟩,⟨(R u98 Z1739 98),Z3733,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u79 Z343 79),(R u98 Z2160 98),(R Z3953 u78 78),(R u79 Z343 79)⟩,⟨Z917,Z2655,(R Z4093 u117 117),Z917⟩,⟨(R u18 Z1308 18),(R u127 (R u125 Z3166 125) 127),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u34 Z1811 34),Z3801,(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩,⟨⟨Z471,(R u112 Z2254 112),(R Z4007 u117 117),Z471⟩,⟨(R u82 Z1000 82),Z2755,(R Z4119 u117 117),(R u82 Z1000 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3341,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R (R Z1903 u97 97) u117 117),Z3839,(R (R Z1903 u97 97) u117 117),(R (R Z1903 u97 97) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u112 Z2039 112),(R Z3906 u72 72),(R u65 Z126 65)⟩,⟨(R u79 Z656 79),(R u112 Z2367 112),(R (R Z4034 u27 27) u29 29),(R u79 Z656 79)⟩,⟨(R u82 Z1120 82),(R Z2962 u123 123),Z4155,(R u82 Z1120 82)⟩,⟨(R (R Z1552 u78 78) u96 96),Z3680,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩⟩,⟨⟨(R u65 Z238 65),(R Z2111 u97 97),(R Z3929 u76 76),(R u65 Z238 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R u82 Z2586 82) 98),(R Z4057 u29 29),(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1234 u72 72) u96 96),(R (R Z3096 u59 59) u64 64),(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨Z1751,Z3739,Z1751,Z1751⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z2195 u47 47) u59 59),(R Z3958 u78 78),(R Z349 u72 72)⟩,⟨Z952,Z2679,Z4106,Z952⟩,⟨(R u82 Z1325 82),(R (R Z3199 u61 61) u64 64),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1836 98),Z3809,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z516,Z2276,Z4012,Z516⟩,⟨Z1023,Z2795,Z4123,Z1023⟩,⟨(R u32 Z1413 32),Z3488,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u98 Z1937 98),Z3859,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1982 u47 47) u55 55),Z3873,(R (R u1 Z18 1) u2 2)⟩,⟨(R u79 Z555 79),Z2311,(R Z4022 u23 23),(R u79 Z555 79)⟩,⟨Z1063,Z2904,Z4130,Z1063⟩,⟨(R (R Z1445 u76 76) u96 96),Z3524,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩⟩,⟨⟨Z146,(R u112 Z2051 112),(R (R Z3913 u72 72) u117 117),Z146⟩,⟨(R Z669 u78 78),(R u112 (R u80 Z2479 80) 112),(R Z4042 u27 27),(R Z669 u78 78)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2972,(R Z4160 u117 117),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3688,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),(R u34 Z2137 34),(R Z3942 u78 78),(R (R (R Z299 u66 66) u72 72) u78 78)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2620 u55 55) u59 59),(R Z4062 u29 29),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1265,(R (R Z3120 u123 123) u128 128),Z1265,Z1265⟩,⟨Z1778,Z3786,Z1778,Z1778⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z2219 u111 111) u123 123),Z3993,(R u65 Z446 65)⟩,⟨Z966,Z2697,Z4111,Z966⟩,⟨Z1370,Z3317,Z1370,Z1370⟩,⟨Z1855,Z3828,Z1855,Z1855⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z2008 u111 111) u119 119),Z3877,(R u65 Z28 65)⟩,⟨(R Z562 u76 76),Z2336,(R Z4027 u23 23),(R Z562 u76 76)⟩,⟨(R u18 Z1083 18),(R (R Z2910 u119 119) u128 128),(R Z4143 u117 117),(R u18 Z1083 18)⟩,⟨Z1490,Z3613,Z1490,Z1490⟩⟩,⟨⟨(R u1 Z206 1),Z2065,(R (R Z3918 u76 76) u78 78),(R u1 Z206 1)⟩,⟨(R u80 (R u79 Z752 79) 80),(R (R Z2537 u97 97) u117 117),(R Z4047 u27 27),(R u80 (R u79 Z752 79) 80)⟩,⟨(R u32 Z1196 32),Z3004,Z4166,(R u32 Z1196 32)⟩,⟨(R u98 Z1735 98),Z3721,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u79 Z340 79),(R u98 Z2154 98),(R Z3947 u78 78),(R u79 Z340 79)⟩,⟨(R u82 Z910 82),(R (R Z2646 u119 119) u123 123),Z4081,(R u82 Z910 82)⟩,⟨Z1286,(R u127 (R u125 Z3154 125) 127),Z1286,Z1286⟩,⟨(R Z1794 u97 97),Z3792,(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩,⟨⟨(R u65 Z452 65),Z2232,Z3998,(R u65 Z452 65)⟩,⟨(R u18 Z985 18),(R (R Z2722 u55 55) u61 61),Z4116,(R u18 Z985 18)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3333,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1887,Z3833,Z1887,Z1887⟩⟩⟩,⟨⟨⟨Z88,Z2015,(R (R Z3900 u23 23) u72 72),Z88⟩,⟨Z618,(R u112 Z2356 112),(R Z4031 u23 23),Z618⟩,⟨(R u82 Z1109 82),(R (R Z2935 u59 59) u61 61),Z4152,(R u82 Z1109 82)⟩,⟨(R Z1494 u95 95),Z3620,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R u65 Z232 65),Z2094,(R (R Z3924 u29 29) u76 76),(R u65 Z232 65)⟩,⟨Z830,(R u34 (R u18 Z2561 18) 34),(R Z4053 u29 29),Z830⟩,⟨Z1215,Z3071,Z1215,Z1215⟩,⟨(R u98 Z1740 98),Z3735,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨(R u79 Z344 79),Z2170,(R Z3955 u78 78),(R u79 Z344 79)⟩,⟨(R (R Z938 u23 23) u27 27),Z2656,Z4099,(R (R Z938 u23 23) u27 27)⟩,⟨(R u82 Z1316 82),(R u125 (R Z3175 u117 117) 125),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u98 Z1826 98),Z3803,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z472,(R u112 Z2255 112),(R Z4008 u117 117),Z472⟩,⟨(R u82 Z1007 82),Z2761,Z4120,(R u82 Z1007 82)⟩,⟨Z1394,Z3399,Z1394,Z1394⟩,⟨(R u34 Z1924 34),Z3840,(R u34 Z1924 34),(R u34 Z1924 34)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2040,(R Z3907 u72 72),(R u65 Z127 65)⟩,⟨(R u79 Z657 79),(R u112 Z2369 112),(R Z4036 u27 27),(R u79 Z657 79)⟩,⟨Z1161,Z2965,Z4156,Z1161⟩,⟨(R u32 (R u31 Z1607 31) 32),Z3682,(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩⟩,⟨⟨(R u65 Z239 65),(R Z2112 u97 97),(R Z3930 u76 76),(R u65 Z239 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R u82 Z2587 82) 98),(R Z4058 u29 29),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1235,Z3112,Z1235,Z1235⟩,⟨Z1763,Z3741,Z1763,Z1763⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z2196 u47 47) u59 59),(R Z3982 u23 23),(R Z377 u16 16)⟩,⟨Z960,Z2681,Z4107,Z960⟩,⟨(R u82 Z1328 82),(R (R Z3200 u61 61) u64 64),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u98 Z1837 98),Z3816,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨Z521,(R (R Z2297 u47 47) u61 61),Z4016,Z521⟩,⟨(R (R Z1044 u23 23) u29 29),(R Z2804 u117 117),Z4126,(R (R Z1044 u23 23) u29 29)⟩,⟨Z1424,Z3495,Z1424,Z1424⟩,⟨(R u98 Z1943 98),Z3860,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1872003 ok1872003)
