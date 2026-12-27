import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2553224 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15369764960) (lf 90119) (lf 90119)) (lf 12416524455) (lf 183623811153990) (lf 3424537)) (node (lf 1171471) (lf 35737416622097) (lf 66526426882073) (lf 3391821)) (node (lf 30238650327059) (lf 101167352135846) (lf 1892455) (lf 9663922192)) (node (lf 17044242358287) (lf 175926223011888) (lf 13651113095330339110962) (lf 1335363))) (node (node (lf 2617368583) (lf 102815948431499) (lf 123159329734856) (lf 3260709)) (node (lf 95667176464518) (lf 63225878470707) (lf 136903762043033) (lf 3408225)) (node (lf 10330573028832560988168) (lf 66524816023593) (lf 8121032807) (lf 10939990040)) (node (lf 417827) (lf 6912925767) (lf 134706483601589) (lf 11677491246))) (node (node (lf 110510650499207) (lf 11879686315) (lf 5973385299) (lf 3309875)) (node (lf 7674638256168252850312) (lf 8929043885775664726162) (lf 14899822746) (lf 3342697)) (node (lf 17044376608787) (lf 4094124059) (lf 15906660523) (lf 100066027552796)) (node (lf 1876141) (lf 14027399367) (lf 136905573990584) (lf 133053121708086))) (node (node (lf 11476770955) (lf 1360113478899384334) (lf 48934106488855) (lf 3408193)) (node (lf 14161207443) (lf 12685090997) (lf 123709957996704) (lf 3375481)) (node (lf 33537051025421) (lf 35738222026797) (lf 1958119) (lf 14362001438)) (node (lf 100617059360903) (lf 1663115) (lf 3227907) (lf 15435874368)))) (node (node (node (node (lf 1204359) (lf 15435874405) (lf 1204359) (lf 1204359)) (lf 11879653513) (lf 1712209) (lf 3277083)) (node (lf 3154255887) (lf 4362477609) (lf 66526963769417) (lf 3490127)) (node (lf 47832447049751) (lf 1515577) (lf 1612345848116068390) (lf 100065222246416)) (node (lf 1288046537603203086) (lf 680003) (lf 134156727894226) (lf 1876003))) (node (node (lf 10134560903) (lf 12550791339) (lf 1728595) (lf 3211559)) (node (lf 10035389090457605750792) (lf 102816619602099) (lf 136904298930377) (lf 3514795)) (node (lf 88520954929289) (lf 101717107974297) (lf 8121032745) (lf 10201071640)) (node (lf 1466531) (lf 118210990497927) (lf 9150688575524852891828) (lf 15369355310))) (node (node (lf 110511187435657) (lf 12685025453) (lf 7852466261) (lf 3473719)) (node (lf 3422724115) (lf 3825639475) (lf 53332555702301) (lf 3375473)) (node (lf 32437673615371) (lf 11584825526706189451290) (lf 15235375275) (lf 123155772080156)) (node (lf 30239724199943) (lf 14564335817) (lf 25368084538) (lf 117660227125306))) (node (node (lf 13624270987) (lf 792729753094504590) (lf 1540278906820018198) (lf 3522881)) (node (lf 10182981059645284720658) (lf 16443154581) (lf 13060808269526108487714) (lf 3506553)) (node (lf 10478020865789331144716) (lf 11658617006051033448476) (lf 202317388120144) (lf 15435874334)) (node (lf 6715398561535624495238) (lf 6241787981) (lf 3326211) (lf 15033172035)))) (node (node (node (node (lf 1335443) (lf 16643981413) (lf 1335443) (lf 1335443)) (lf 15637749897) (lf 794705) (lf 3408159)) (node (lf 25840603750407) (lf 97318457409704) (lf 123709622509781) (lf 3424599)) (node (lf 118209782161559) (lf 35737953558553) (lf 131407143526567) (lf 117657408552976)) (node (lf 123705863905425) (lf 1679561) (lf 2007157) (lf 15436374118))) (node (node (lf 11208351879) (lf 4094009387) (lf 12470512450370236071954) (lf 3309867)) (node (lf 114910844559503) (lf 133603213615283) (lf 8265118743802991411352) (lf 3260771)) (node (lf 119309428072601) (lf 136901614297241) (lf 136904835670185) (lf 10201374744)) (node (lf 10773348927599370633250) (lf 126457260597382) (lf 1693419988130267192) (lf 102266795671606))) (node (node (lf 1812045835) (lf 15906349229) (lf 14564368595) (lf 3359035)) (node (lf 5570256915) (lf 7852204085) (lf 1827031) (lf 3506545)) (node (lf 102814874558603) (lf 102816351084699) (lf 129757540335786) (lf 136349911810076)) (node (lf 88859811084653856798556166) (lf 15638012041) (lf 1999036) (lf 126456320278586))) (node (node (lf 7453250302387237781643) (lf 1071953480082833550) (lf 972895731106496662) (lf 3227973)) (node (lf 117110136348821) (lf 1396146674501828646) (lf 827491) (lf 3219847)) (node (lf 103914386186381) (lf 12685107373) (lf 1990771) (lf 11678277678)) (node (lf 3825541159) (lf 100344827939109294114947084) (lf 3514795) (lf 16241279043)))) (node (node (node (node (lf 1543577607) (lf 136355683172466) (lf 1543577607) (lf 1543577607)) (lf 10994520700901422022666) (lf 6510223433) (lf 3522847)) (node (lf 96216999387275) (lf 1466419) (lf 136904298930391) (lf 3211609)) (node (lf 963853893275631750) (lf 35737953542169) (lf 8781695141208057757862) (lf 136349106503696)) (node (lf 123156108083344) (lf 1876181) (lf 136905641320661) (lf 16644333688))) (node (node (lf 13356032135) (lf 7315267629) (lf 14430134419) (lf 3506479)) (node (lf 6493974569610265067656) (lf 133602945163411) (lf 14966939803) (lf 3424615)) (node (lf 7969822186296669536392) (lf 1116994424494424216) (lf 16040960227) (lf 136349643374616)) (node (lf 1417385) (lf 5973286983) (lf 136905641107641) (lf 123157516910646))) (node (node (lf 2885902347) (lf 26941189316623) (lf 16443416725) (lf 3522875)) (node (lf 12013707411) (lf 12416622771) (lf 193520556802128) (lf 3277173)) (node (lf 12550627467) (lf 846779546229620890) (lf 1639370194458083372) (lf 12214255646)) (node (lf 127005338443943) (lf 1486229663507824650) (lf 1958111) (lf 14362001472))) (node (node (lf 95118293082253) (lf 26941189365777) (lf 53332287348821) (lf 3162439)) (node (lf 17044108140563) (lf 101717107957927) (lf 1876195) (lf 3416479)) (node (lf 846764701413228692) (lf 851282596235411612) (lf 64329148424243) (lf 12483584058)) (node (lf 7046832169) (lf 15906513101) (lf 3490065) (lf 15369683030))))) (node (node (node (node (node (lf 548875) (lf 126458870415456) (lf 548875) (lf 548875)) (lf 11342766217) (lf 183623811153934) (lf 3490073)) (node (lf 1140973579) (lf 4362477615) (lf 66526963769429) (lf 3359055)) (node (lf 47830836371475) (lf 101167352135830) (lf 57731273252903) (lf 9663963152)) (node (lf 157232243359766) (lf 175926222979120) (lf 134706483716307) (lf 14362001443))) (node (node (lf 4764852231) (lf 12550774955) (lf 114912656949392) (lf 3309861)) (node (lf 95667109314694) (lf 63225610002451) (lf 136904298930389) (lf 3440993)) (node (lf 88520954929301) (lf 66524816023577) (lf 7047274569) (lf 95667712540696)) (node (lf 811043) (lf 5839052807) (lf 16712114389) (lf 117659421818926))) (node (node (lf 92919001325703) (lf 12684992683) (lf 6241820755) (lf 3326259)) (node (lf 7674638256168252833928) (lf 8929061900174174208146) (lf 14094516378) (lf 3244397)) (node (lf 17044376608779) (lf 3959840811) (lf 15906463915) (lf 102265050841116)) (node (lf 1876149) (lf 14564270279) (lf 136904768684216) (lf 136351656640566))) (node (node (lf 13624254603) (lf 1360112928808026126) (lf 1540279456911474758) (lf 3440961)) (node (lf 12013756563) (lf 16443187381) (lf 1013431976446263456) (lf 3424633)) (node (lf 51129237069837) (lf 35738222026781) (lf 1958063) (lf 15033171998)) (node (lf 127005875364007) (lf 1679437) (lf 3260675) (lf 16241279040)))) (node (node (node (node (lf 1335431) (lf 15436914790) (lf 1335431) (lf 1335431)) (lf 15637815465) (lf 6510223437) (lf 3326235)) (node (lf 25840603750411) (lf 4362477585) (lf 53332287234073) (lf 3539279)) (node (lf 100615582834835) (lf 35737953558581) (lf 1612345298024710182) (lf 102264245534736)) (node (lf 88521223381137) (lf 811075) (lf 134156727894194) (lf 1335397))) (node (node (lf 11208302727) (lf 11745452171) (lf 63227757764691) (lf 3309863)) (node (lf 114908697059469) (lf 100617462112403) (lf 123709622395033) (lf 3539297)) (node (lf 101715631349911) (lf 136901614297269) (lf 108807751456828358694338600) (lf 10201096216)) (node (lf 1859747) (lf 127007083520135) (lf 2039929) (lf 126455514972206))) (node (node (lf 110512261177481) (lf 11879686285) (lf 7852499029) (lf 3506487)) (node (lf 1812127763) (lf 4094074931) (lf 1567303803253391388) (lf 3441009)) (node (lf 10404224881745549475850) (lf 103916399648939) (lf 130857723248842) (lf 15369207836)) (node (lf 56628540203047) (lf 15638077641) (lf 16443613373) (lf 123157785346106))) (node (node (lf 11476885643) (lf 1071953480082866342) (lf 119311441748167) (lf 3547567)) (node (lf 86321931657363) (lf 9002857885867424759956) (lf 16309346531) (lf 3539321)) (node (lf 10478164998020038606860) (lf 103916399665309) (lf 202317388120112) (lf 16241279006)) (node (lf 8486285992611741450374) (lf 7315529805) (lf 3350935) (lf 827459)))) (node (node (node (node (lf 89070240874630) (lf 16644874360) (lf 89070240874630) (lf 89070240874630)) (lf 8560118009301034123400) (lf 6510223377) (lf 3440927)) (node (lf 2080497671) (lf 97318457409680) (lf 136903762043093) (lf 3473751)) (node (lf 118209782145171) (lf 66524816023607) (lf 127008828350631) (lf 123154966773776)) (node (lf 88521156264080) (lf 1745097) (lf 66528306159701) (lf 16241279011))) (node (node (lf 13355835527) (lf 3020251149) (lf 14430150867) (lf 3359023)) (node (lf 97316510998665) (lf 133602810945683) (lf 9150593986187708924056) (lf 3309923)) (node (lf 6789122479188201341064) (lf 136901614280857) (lf 1117020816129425576) (lf 15369175064)) (node (lf 1384611) (lf 126458200121478) (lf 1693419988130136120) (lf 12214337590))) (node (node (lf 1812062219) (lf 15906218125) (lf 16443416787) (lf 3391803)) (node (lf 5570453523) (lf 4094074901) (lf 1843297) (lf 3539313)) (node (lf 10537361547) (lf 103366643826858) (lf 130857051963562) (lf 286750)) (node (lf 88859811120682653817520134) (lf 8560262142083443769480) (lf 1933500) (lf 133053390143546))) (node (node (lf 42334217805837) (lf 1071952929991475342) (lf 999917878962077846) (lf 3260741)) (node (lf 954862087250813074) (lf 1396146674501828630) (lf 860261) (lf 3244411)) (node (lf 103914654638229) (lf 12685107357) (lf 7852679267) (lf 12214255651)) (node (lf 7046766631) (lf 14027432139) (lf 3547567) (lf 16643981379)))) (node (node (node (lf 2617319431) (lf 102816082665643) (lf 6510223377) (lf 3178789)) (node (lf 96216999387271) (lf 32439284441139) (lf 123709622509721) (lf 3244381)) (node (lf 963870385950048390) (lf 66524816023605) (lf 1071984270166769830) (lf 85772107743256)) (node (lf 1335331) (lf 125358554317000) (lf 136905641320629) (lf 100067235512366))) (node (node (lf 7305658333200028598407) (lf 4094009357) (lf 16309182611) (lf 3522863)) (node (lf 7674566190327676371080) (lf 133603213598867) (lf 14161633435) (lf 3457383)) (node (lf 7969822190145161576584) (lf 1531963) (lf 16040960203) (lf 10469228572)) (node (lf 1482921) (lf 5436416009) (lf 136904835801273) (lf 12214640694))) (node (node (lf 5033385995) (lf 11142049619144025096206) (lf 1098997070630109332) (lf 3277117)) (node (lf 14161191059) (lf 12685058227) (lf 193520556769360) (lf 3309941)) (node (lf 837755303000948874) (lf 102816283967642) (lf 1941709) (lf 12482723870)) (node (lf 100616656707719) (lf 1679563) (lf 1949918) (lf 15033172032))) (node (node (lf 112710479126669) (lf 3288719405) (lf 53332287348809) (lf 3162443)) (node (lf 30238650343447) (lf 101717107957911) (lf 1908965) (lf 3383707)) (node (lf 846764701413228684) (lf 35738222010417) (lf 7718330451) (lf 524323)) (node (lf 3825541129) (lf 15906480269) (lf 3522833) (lf 126458199326806))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133055940280416) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637749927) (lf 183623811121166) (lf 3522841)) (node (lf 25840603766799) (lf 3288719377) (lf 53332287332377) (lf 3440975)) (node (lf 30238650327047) (lf 101167352037526) (lf 1612345848116297798) (lf 10939924496)) (node (lf 157232243359758) (lf 581699) (lf 134706483716275) (lf 14362632278))) (node (node (lf 2617434119) (lf 11611234443) (lf 123159329734800) (lf 3326245)) (node (lf 1187857) (lf 92487031301390908245950482) (lf 123709622493337) (lf 3473761)) (node (lf 101715094462613) (lf 94298575369917379513745432) (lf 7047274537) (lf 100065759117336)) (node (lf 1368227) (lf 98531217821732469624815622) (lf 16712114357) (lf 123156980039726))) (node (node (lf 110511187370119) (lf 11611234445) (lf 7852433491) (lf 3359031)) (node (lf 1204243) (lf 8929061901273685835922) (lf 122059885199514) (lf 3309933)) (node (lf 32437673631771) (lf 3959840795) (lf 16040878251) (lf 10469507100)) (node (lf 1026919682631073954) (lf 15638012103) (lf 1121530463204868280) (lf 12482773050))) (node (node (lf 10403045515) (lf 97318524477583) (lf 1540279456911474710) (lf 3473729)) (node (lf 14161240211) (lf 12685058197) (lf 123709555343520) (lf 3449251)) (node (lf 51131384569883) (lf 35738221977629) (lf 16040911023) (lf 827422)) (node (lf 127005338427527) (lf 6241755211) (lf 3285391) (lf 16643981376)))) (node (node (node (node (lf 1204363) (lf 16241279077) (lf 1204363) (lf 1204363)) (lf 12416524425) (lf 663629) (lf 3391773)) (node (lf 2080497675) (lf 97318524526737) (lf 66526963769369) (lf 3342675)) (node (lf 100615582834823) (lf 66524279136309) (lf 128108608643239) (lf 9664200720)) (node (lf 123705863938201) (lf 696397) (lf 134156727763122) (lf 1876131))) (node (node (lf 13355786375) (lf 12550758539) (lf 47834460741651) (lf 3326247)) (node (lf 88520417992841) (lf 133602945179827) (lf 136904298930329) (lf 3162467)) (node (lf 119307817394327) (lf 101717107875993) (lf 136904835915977) (lf 117657945423896)) (node (lf 368681) (lf 127008023044231) (lf 66527500640313) (lf 133052584837166))) (node (node (lf 110512261243017) (lf 15906250925) (lf 6241820693) (lf 3522871)) (node (lf 5570224147) (lf 7852171315) (lf 1843423) (lf 3457393)) (node (lf 102814874558611) (lf 103916399648923) (lf 130857723248810) (lf 126454307012636)) (node (lf 56628003266567) (lf 15638143177) (lf 1999084) (lf 12483076154))) (node (node (lf 13624369291) (lf 8781442908838841073806) (lf 999917878962176198) (lf 3178821)) (node (lf 99516339658901) (lf 1499191) (lf 1089997568963535010) (lf 3162491)) (node (lf 103914654638235) (lf 12685107381) (lf 202317387923504) (lf 16643981342)) (node (lf 8486322021408760414342) (lf 7315628109) (lf 3449251) (lf 1876035)))) (node (node (node (node (lf 1105927) (lf 133056342933606) (lf 1105927) (lf 1105927)) (lf 1400875) (lf 663569) (lf 3473695)) (node (lf 3154239495) (lf 97318457376912) (lf 119311441764505) (lf 3490135)) (node (lf 118209782145159) (lf 31339772715033) (lf 1071984270166999238) (lf 126453501706256)) (node (lf 123156108116120) (lf 1876169) (lf 13724904574675183108148) (lf 16241680498))) (node (node (lf 11208417415) (lf 7315234859) (lf 16309199059) (lf 3440943)) (node (lf 97317584773261) (lf 102816619585683) (lf 14967005387) (lf 3342691)) (node (lf 7969714099905612644488) (lf 136901614182553) (lf 1049465172316979368) (lf 126454038577176)) (node (lf 1417379) (lf 1646665) (lf 1693419987324829752) (lf 12214362166))) (node (node (lf 2885804043) (lf 8707709976289488486540) (lf 16443449557) (lf 3473723)) (node (lf 10134659219) (lf 7852236853) (lf 1585320401323098192) (lf 3359091)) (node (lf 12550643867) (lf 103366643826842) (lf 1941613) (lf 1335326)) (node (lf 100617059377319) (lf 1663051) (lf 16376496316) (lf 136351925076026))) (node (node (lf 86321394720907) (lf 1450033) (lf 999917328870719638) (lf 3293509)) (node (lf 954862087519248530) (lf 1396146674501730326) (lf 893029) (lf 3277179)) (node (lf 103914654638221) (lf 12685058205) (lf 7852679251) (lf 12215148598)) (node (lf 3825606697) (lf 15906480331) (lf 3383707) (lf 123159664394326)))) (node (node (node (lf 4764803079) (lf 96218878664843) (lf 123709085556881) (lf 3195173)) (node (lf 79174434898054) (lf 63225610018867) (lf 136903762043081) (lf 3318163)) (node (lf 1253401) (lf 66524279119897) (lf 1071983720075411622) (lf 10200793112)) (node (lf 319523) (lf 1630279) (lf 16443662549) (lf 102266258800686))) (node (node (lf 84122371432583) (lf 7315365933) (lf 1089988771796639890) (lf 3162419)) (node (lf 7674638247921714299016) (lf 6863008549520194945170) (lf 14899888330) (lf 3506535)) (node (lf 7969822190145161560200) (lf 4094124083) (lf 16040960171) (lf 10940022812)) (node (lf 1876137) (lf 7047159881) (lf 136905574121688) (lf 15369420854))) (node (node (lf 5033517067) (lf 1360113478899417126) (lf 1761367) (lf 3350935)) (node (lf 10403111059) (lf 12148170901) (lf 123709958062288) (lf 3342709)) (node (lf 1286173) (lf 1548349) (lf 1941677) (lf 524318)) (node (lf 127005875314855) (lf 13758980235) (lf 3162371) (lf 827456))) (node (node (lf 918828891648401546) (lf 35737416622121) (lf 66526963769431) (lf 3293515)) (node (lf 47830836387863) (lf 100617327796375) (lf 1941733) (lf 83572547584016)) (node (lf 846763051944411276) (lf 1441187618913452080) (lf 7718330419) (lf 1335360)) (node (lf 7046897705) (lf 1062963875027697804) (lf 3178773) (lf 133055269191766))))) (node (node (node (node (node (lf 1138823) (lf 136354475212896) (lf 1138823) (lf 1138823)) (lf 12416589993) (lf 183623408467982) (lf 3244315)) (node (lf 2080514063) (lf 4362477613) (lf 66526426865689) (lf 3457359)) (node (lf 47830836371463) (lf 100617260679318) (lf 1612345848116297766) (lf 95667175669776)) (node (lf 157232243326990) (lf 614467) (lf 134706483585203) (lf 15033720928))) (node (node (lf 4765048839) (lf 102816082649227) (lf 123159329702032) (lf 3162407)) (node (lf 10035389090457605750796) (lf 92487031319405306755432466) (lf 136903762026649) (lf 3490145)) (node (lf 119307280507029) (lf 94300641405253634983526424) (lf 8121032777) (lf 102264782405656)) (node (lf 1400995) (lf 127008023060679) (lf 16443416757) (lf 11677769774))) (node (node (lf 92919001391241) (lf 15906218155) (lf 6241853525) (lf 3424567)) (node (lf 1812111379) (lf 1482805) (lf 53332555767837) (lf 3285391)) (node (lf 32437673615379) (lf 3959775259) (lf 16040681643) (lf 117658213859356)) (node (lf 1368103) (lf 13490512009) (lf 942139) (lf 12482797626))) (node (node (lf 11476787339) (lf 96218744414351) (lf 1540279456911376406) (lf 3506497)) (node (lf 14161436819) (lf 16443220149) (lf 1859683) (lf 3473785)) (node (lf 51131384569869) (lf 35738221912093) (lf 7047094321) (lf 1875998)) (node (lf 127005875298439) (lf 7315497035) (lf 3293443) (lf 14362001475)))) (node (node (node (node (lf 1335435) (lf 16242221170) (lf 1335435) (lf 1335435)) (lf 15637881001) (lf 6510223433) (lf 3359007)) (node (lf 3154239499) (lf 97318524493969) (lf 103972048106303450790821912) (lf 3359063)) (node (lf 118207768879239) (lf 35737953558569) (lf 128108608413863) (lf 9664225296)) (node (lf 123705863938193) (lf 11953940565911115726914) (lf 133605831098546) (lf 15435874339))) (node (node (lf 10134610055) (lf 6862972516324592599178) (lf 63227757748243) (lf 3162411)) (node (lf 97317584773263) (lf 102816485367955) (lf 136903761928345) (lf 3228003)) (node (lf 119307280490633) (lf 136901614297257) (lf 136904835915945) (lf 123155503644696)) (node (lf 434221) (lf 117661167575174) (lf 1693419988130267224) (lf 136351119769646))) (node (node (lf 1138699) (lf 12684992653) (lf 7852433429) (lf 3211577)) (node (lf 3422773267) (lf 4094107701) (lf 15101321431) (lf 3482023)) (node (lf 10537361555) (lf 103916399583387) (lf 130857723052202) (lf 133051376877596)) (node (lf 88858040197222780681601030) (lf 14564270217) (lf 16376496316) (lf 15369453626))) (node (node (lf 13624500363) (lf 1071953480082866318) (lf 999917878962176150) (lf 3195205)) (node (lf 117108525703317) (lf 31339772698647) (lf 1876069) (lf 3187075)) (node (lf 103914386186389) (lf 103916399599773) (lf 202317119488048) (lf 11677319203)) (node (lf 1384489) (lf 6241755149) (lf 3482023) (lf 15435874371)))) (node (node (node (node (lf 1006706695) (lf 136354877866086) (lf 1006706695) (lf 1006706695)) (lf 10994466657705893576714) (lf 6510223437) (lf 3490079)) (node (lf 3154370575) (lf 97318323159184) (lf 123709622509769) (lf 3539287)) (node (lf 819738705199775878) (lf 66524279136281) (lf 1071984270166999206) (lf 133050571571216)) (node (lf 123156108116112) (lf 1745101) (lf 16712114419) (lf 16643981347))) (node (node (lf 13355901063) (lf 4094042157) (lf 16309215443) (lf 3457327)) (node (lf 114910844559501) (lf 133603213631667) (lf 14967005339) (lf 3359079)) (node (lf 7969822190145161576596) (lf 833265998702641304) (lf 1117020815994978472) (lf 133051108442136)) (node (lf 1482915) (lf 5436416071) (lf 136905641238713) (lf 117659958689846))) (node (node (lf 5033287691) (lf 1433647) (lf 14564368533) (lf 3506491)) (node (lf 10403094675) (lf 7852171285) (lf 193520556802136) (lf 3178869)) (node (lf 12550627475) (lf 103366643761306) (lf 7315497005) (lf 11677319198)) (node (lf 96218610196615) (lf 5167996939) (lf 16376496316) (lf 548928))) (node (node (lf 112710479093899) (lf 35737416622125) (lf 1777753) (lf 3342661)) (node (lf 1237015) (lf 1396146124410372118) (lf 958565) (lf 3342715)) (node (lf 720662262378037388) (lf 12684992669) (lf 7852679219) (lf 12482723875)) (node (lf 3288670217) (lf 13758980237) (lf 3457297) (lf 14362124374)))) (node (node (node (lf 1543626759) (lf 11745468587) (lf 123709085524113) (lf 3227941)) (node (lf 95667176464522) (lf 32439284424723) (lf 119311441666201) (lf 3375457)) (node (lf 10330573028832560988180) (lf 35737953443865) (lf 1908841) (lf 10200834072)) (node (lf 352291) (lf 5839069255) (lf 16443662517) (lf 11677466670))) (node (node (lf 92918464454791) (lf 7315234829) (lf 1744981) (lf 3277107)) (node (lf 7674638256168252850316) (lf 8929061901273753084066) (lf 14899888282) (lf 3539303)) (node (lf 1269787) (lf 4094124075) (lf 15906660555) (lf 95667980976156)) (node (lf 1482925) (lf 5973286921) (lf 136905574121656) (lf 126456051843126))) (node (node (lf 9597722763) (lf 1360113478899417102) (lf 48934106587159) (lf 3375425)) (node (lf 12013723795) (lf 16443154611) (lf 123709958062240) (lf 3252619)) (node (lf 33537051025429) (lf 35738222026805) (lf 15906480301) (lf 548894)) (node (lf 127004935774343) (lf 13758980235) (lf 3187075) (lf 1876032))) (node (node (lf 918828892453707914) (lf 3288719401) (lf 53332287348761) (lf 3342667)) (node (lf 47832447000599) (lf 828762948696850582) (lf 2007269) (lf 85771570872336)) (node (lf 846764701413179532) (lf 175926223011896) (lf 7718199347) (lf 548899)) (node (lf 11879653543) (lf 5033746447) (lf 3326229) (lf 136353804124246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x156240dc43708d9 0xa2c3cf481d89ea 0xa0c386481f850a 0x100240fc81f0e0e) (w 0xf241cd48218822 0x209614587189047 0x1ada413c81f0add 0x20ae32f88298df6)) (q (w 0x197c416c6fb0c1d 0x18d2418c183105f 0x148440348338dca 0x1bec32f48359006) (w 0x20e606e8354906f 0x199a334c5f30cd1 0x20ee30b83830be2 0x1b8a41ec13f06a9))) (q (q (w 0x2106331883f8dca 0x1b9436548438b62 0xf2425946cb8dc6 0x211e2758514908b) (w 0x18ca24fc49f0735 0x1b9435148498df6 0x213626d884b8dc6 0x14842d7484f8b66)) (q (w 0x214e416869e90a3 0x1bec3704855830e 0x17b437185b290af 0x216637d869e8dc7) (w 0x1c52328c6fb0ca1 0x1a74311485b8836 0x21761c781b10cea 0x18ca42fc5ef0d75)))) (q (q (q (w 0x215c3224837906e 0x2186102853690af 0x208a431c4370979 0x1bec364482387e6) (w 0x18662f9861890cb 0x187c361c6df0d85 0x19c230fc1b10ab2 0x15661c785590d86)) (q (w 0x9ca2fcc6a90bf1 0x72c12e46c38452 0x21a610a835690cf 0x18cc0c2825f027e) (w 0xc122fac5f50c1e 0x1b22307c10d03c2 0x4fc1ab46339092 0x21b6141838290d7))) (q (q (w 0x21be31b86cf0c29 0x21c63ab82290eb5 0x209a439c10f08e5 0x16b42b748278a42) (w 0x1a7c364838309b6 0xaec00945ad8cbe 0x1bbc31e48758352 0xa960d882a50c36)) (q (w 0x15aa31ec31305e1 0x11ca43bc27f0a52 0x61243cc3c10792 0x21f6131887b90de) (w 0x61a41ec35d1079 0xb6415e487f81f6 0x90c12385ce9103 0x138422888229107))))) (q (q (q (q (w 0x133426084bf09be 0x221e0f18516910b 0x1632444c4a10b85 0x20bc0c3488b8b2e) (w 0x1f12447c381111b 0x1e14009489186e6 0x225619681329127 0x199c44bc6a90d4d)) (q (w 0x1a1a44dc4d91133 0x1aa4344489d8d9e 0x191a450c639113f 0x214c26c48a38bda) (w 0x53c0a98012914b 0x194e37c8652914f 0x229a454c3730f95 0xe02453c1550ef2))) (q (q (w 0x1df4009489b9136 0x1e1e3c380128efb 0x127a3bcc7790025 0x78c1354495892a) (w 0x18de2f78636893f 0x4a455c66504c2 0x19123c6c39b0f1a 0x215c17a48ad8df6)) (q (w 0x22c642085b2915f 0x192a459c8ad0cbd 0x185c17a88b58be2 0x13f427f85cc916f) (w 0x1a4245dc8231173 0x22fe30988bd8dca 0x1bec34748c188ce 0x184a462c6e11187)))) (q (q (q (w 0x17cc36948c79146 0x22d417b48c98ade 0x37408d48cb8c2e 0x1dd63ba8012919b) (w 0x1a12467c5f30c75 0x101423388d1917a 0x1edc18987fe91a7 0x78c18348d58fb2)) (q (w 0x1edc23e87c291af 0x230c34f48d98f72 0x17c62f8861691b7 0x1ee43ed8313100d) (w 0x193c378861c8c2f 0x179431f48dd8362 0x7122f2c621054e 0xe3a31fc7f90f0a))) (q (q (w 0x13fc2e747858cda 0x17ac31248df89fa 0x19413945eb8362 0x38c17c80130c4b) (w 0xbe610d835706a6 0xd5a470c5970b81 0x13fc2c548e382b2 0xd54035835291cb)) (q (w 0x23a644c838091cf 0xc1a475c43908dd 0x9aa476c1a50352 0x8a42a748ef8452) (w 0x23ce2cb858a91e3 0xe0247ac4eb0a99 0x1bec34148f79156 0x101447dc69f11f3)))))) (q (q (q (q (q (w 0x23fe35c850891fb 0x23fa480c89d0c29 0x217c34945ed8bda 0x191e419864691ff) (w 0x1a12419c8c1030d 0x159428d49038dca 0x78c139490583c6 0x1f441b1874c920f)) (q (w 0x1d3c1b187d29213 0x243629085089217 0xc9a487c83b030d 0x18941ab432791ba) (w 0x4a312c5d9044e 0x23b400948dd8ee2 0x234e46987d891db 0x9ba488c2dd01e9))) (q (q (w 0x21bc0c34913844e 0x6940f5491584c2 0x1da40a2874c83d7 0x13fc2df474d8fa2) (w 0xad4181491789f6 0x17bc36649198216 0x1e8c23e87ae9237 0x90c128854e923b)) (q (w 0x24861408382923f 0x1b52319c6330ad5 0xa641a946d58df6 0xb6417083549247) (w 0x249e32f837e924b 0x186c494c6ef0bb9 0x16c2495c1b1000a 0x164c2d9492d8a3e)))) (q (q (q (w 0x24be24685b28b27 0x24c612f88370701 0x17762ef85dd0009 0x177e17a88570b69) (w 0x215e18883130e71 0x24ce3cd83130f3d 0x1962434c35d10d1 0xc5c2d945f38be6)) (q (w 0x24be18b892e8cb3 0x13b249ac1cb0a15 0x1922276c1ab09f2 0x1b42a949378bde) (w 0x1a42a9493980d6 0xc4c1c1493b80ce 0x24fe29085b4927b 0x15bc341c8650d05))) (q (q (w 0x17be2f7866490cb 0x1b324a0c5910b99 0x1b361c185ef8bde 0xd742e849438ada) (w 0xc4c3ae49458b22 0x18ce319825e928f 0x25260ab84390989 0xbca4a5c4550b51)) (q (w 0x25361bf88b39166 0x17424a7c5551281 0x55c25f49518b22 0x174c17385cc92a7) (w 0x90c124826e92ab 0x25660ff826e92af 0x16a235dc9370d75 0x24de2e985cd05ce))))) (q (q (q (q (w 0x14624adc4530879 0x15542e9451983b2 0x19ea4afc35d12bb 0x147c2da467b8dde) (w 0x258e18b87e492c3 0x11bc4b2c3c30761 0x10dc262496788ea 0x25ae37286b892d3)) (q (w 0x11d2457c8af0b61 0xe6a4b6c0350072 0xe6a4b7c455079e 0xde24b8c491092e) (w 0xc143d949738492 0x9724bac309062e 0x12a41cd46478c8e 0x25e62b084ec92ef))) (q (q (w 0xb6c1bc497b8aa2 0x25fe24085b292fb 0xa4e14a81b90525 0x1b2214ac51f0425) (w 0x1aec17a4981915a 0x147c2e146bb8a12 0x170410785349307 0x18dc12f49858b7a)) (q (w 0x18ee464863a930f 0xc0c464c20103d5 0x4a4c5c3071313 0x228c17947218e42) (w 0x14494866c931b 0x6cc009466d871e 0x24a61e5839a8367 0xc1a4c7c4e70b15)))) (q (q (q (w 0xadc1ad4991856e 0x13841e484de9327 0x265e1ae85d2932b 0x16f24ccc4550b99) (w 0x12c1cd499b8a62 0xf0c1d7404b837a 0x23a647484d6933b 0x1b424cfc41b09b5)) (q (w 0x1a2441389a18d52 0x268e21b846e8d13 0x21ca4d2c3db0981 0x10d425f4873892a) (w 0x14c424e85bc934f 0x16f410785c09353 0x11d41e1846e9357 0x1e6c0428708935b))) (q (q (w 0x15dc2f281b0935f 0x158447a45e5859a 0x60c45f846491eb 0x26ce07e81829363) (w 0xc0a4dac2b70b1d 0x13ac2c442ab8556 0xbcc4638186936f 0xb7c2c385a89373)) (q (w 0x22c6458837e9377 0x137426f818f0845 0x16ba4dec3970726 0x14542c4851f0b22) (w 0x270646d84da937f 0x12941cd49c388ce 0x128c4bb49c58956 0xb7c173835292ef))))))) (q (q (q (q (q (q (w 0x214e42984da938f 0x21c20989c9830a 0x27360a281829397 0x1484246884d0b69) (w 0x3f423f88c0909b 0x256413949cf9366 0x27462ad854a92b3 0x154a353c9a10d4d)) (q (w 0x13ac2ec89a187c2 0x8b42d082bc93a7 0x13ac4e985890b1e 0x10022d0c00d0ee2) (w 0x1a524eac4db11f6 0xbca45ac2f3116a 0xc2417949d7918e 0x1af4282851f0b7e))) (q (q (w 0x119c34a86a90c96 0x119445f818693b3 0x2776429818293b7 0x277e2cc84931309) (w 0x27624f0c4110ad1 0x11dc253872301fe 0x16642c68299130a 0x27663cd87ab0f52)) (q (w 0x4244f1c8c10305 0x247409f875713cb 0x13343d249e78f46 0xe844ec89e713d3) (w 0x139c3cd84d10f46 0x1764261806b0aa6 0x277a2d0c5a10f56 0x264a4ecc599136e)))) (q (q (q (w 0x16742c449df845a 0x136a4f5c4eb13cf 0x3f44ee49ed881e 0x1c8c4e7875693df) (w 0x26144bb84a70f4a 0x4fc1cb87a90b32 0x27c64f587ab0742 0x142c28281f3039d)) (q (w 0x118c34a86a90d7a 0x1974315868d0862 0x142f385e90d3a 0x1dbc3d081070206) (w 0x4fc027875713c6 0x27a448e87a30742 0x139c176843f0ae2 0x1eac2ec806b0aa6))) (q (q (w 0x1e8c26189f113d6 0x13e1f085a109a2 0x38c0f9c59d0b19 0x1dc402780130986) (w 0x10fe29f89e6809f 0x4fc4e7404f809e 0xe843d284c30eae 0x25dc25387230f46)) (q (w 0x1ea42cc89d9130a 0xc122d0c7ab072e 0xe3a4ecc1db065a 0x27c620586778cee) (w 0x5fa0f9c2b703e5 0x62c0e2891f04a6 0x1c1c08689d901de 0x56c4e789cb0e46))))) (q (q (q (q (w 0x1ea43b884c3027e 0x1d5c00480070bb2 0x7cc2ce858d055a 0x5fe3d183a10f36) (w 0x184c261813f0305 0x42423386910dca 0xe8448e817f0eae 0x168426889e90f46)) (q (w 0x27ac21f87ab009e 0x5fe2738552809f 0x19120f9c3230f3d 0x3fc4e145a190b2) (w 0x1a4635486948c8b 0x15a2027c04f0979 0x19ac32646958d96 0x11b401b846e8c9b))) (q (q (w 0x13e21f804e8ee3 0x104441086830ad1 0x216632682f6887f 0x27a63b883b108d9) (w 0x13724f5c4110ad9 0xd40f549f38932 0xe6a4fac3010606 0x1ea402789f78ab6)) (q (w 0x27e60848182809f 0x1ea4027843513ed 0x1b840f985b4809f 0x27ee21a839a83e7) (w 0x165433a869d0db5 0x148428249fd871e 0x2806103830493ff 0x280e28e8037060d)))) (q (q (q (w 0x14bc28b82010b85 0x281e0ee8516940b 0xab42c54a098a5e 0x19c41c74a0b8b36) (w 0x145c01c83ae8ce3 0x218428e4a0d8a2a 0x165c2e648618a2a 0x28461ed84bc941f)) (q (w 0x1632509c2050a69 0x1c8a50ac59b055a 0x135250bc46701fa 0x283a50cc46711b6) (w 0x19d41c74a1b809e 0x287634f84da8ceb 0x287e3d48a110735 0x120c11cc2390ab1))) (q (q (w 0x28742b4856f0912 0x14843d387a10d92 0x288642585ae943b 0x141435b86fb1439) (w 0x152c27383a10822 0x1e8c26683db0f4a 0x148450f85d909a2 0x1eac0278a1b0f5e)) (q (w 0xf8e3d4839b07c6 0x1a1c36786150309 0x1ade04384050d0f 0x270a50ec8fd09b5) (w 0x4241794a1f81fa 0x28964ff87aa9447 0x173235cc9030d71 0x13c2e649038b3a)))))) (q (q (q (q (q (w 0x20821f1c3e30b3a 0xf6c1cd4a278742 0x152c3d489e71453 0x13c1f184eb0ac2) (w 0x28ae2c185cc87c7 0x118a516c3e3009e 0xc8c4584a2f918a 0x28ce04381849463)) (q (w 0xe0a51ac39d0809 0x161c2e64a378622 0xc0c01a83009473 0x28f612185d29477) (w 0x107438386b70ead 0x1eac1d084dd0812 0x165c3d74a3f827e 0x1a3c37d86e110a2))) (q (q (w 0x164451f847708c6 0xf6c2608a390b16 0x10d43d1839b0742 0x10a402787a9086e) (w 0x28b42ec87ab07c6 0x1bee06c89108d1f 0x7a2161c1a90585 0x13fc2d441e9834a)) (q (w 0xb060d482c08b53 0x7b2117c1a7045d 0x6a416241ed834a 0xafe0d482be858b) (w 0x14ca15ec1a90579 0x13ec29a453389f6 0x14de27d85368a6b 0x25a2440c1a91101)))) (q (q (q (w 0x13fc4b7491189a2 0x252e27f894a92d3 0x27ca4b7c4ff1375 0x67c10b49bb899e) (w 0x165627b8594842f 0xf621d2c3850749 0x67c10c43d9870e 0x14ae279852a8433)) (q (w 0x73a153c1a1054d 0xe2421841cf833a 0x74e0ce81d28863 0x13a20e8c19d03a1) (w 0x4344ec44e98346 0xa960d082a493b3 0x17924bac32312e9 0x6d417c44f789ee))) (q (q (w 0x179623f864485f3 0x122f3c5e70009 0x178400245e98bd2 0x162f180048bc3) (w 0x6c22f1c61b0361 0x18840d8461b8c3a 0x6c631181b08c3b 0xe3a310c66f071d)) (q (w 0x1a041f8438f8ce6 0x188e37985c887e3 0x1722322c6f50b91 0x1bb42e4466f8dee) (w 0x183637c860c8b93 0x18021f8c6f907e1 0x1b3c2fb46018dca 0x180e35486028bef))))) (q (q (q (q (w 0x18122fdc66b0bf5 0x1bbc35646058cd6 0x19ce37786788cd7 0x18ba313c6ef0c4d) (w 0x1bbc2e4462f8dde 0x186e378861a8b93 0x1aba310c6f10c41 0x1b7c2f046798dbe)) (q (w 0x19c636f86708bc3 0x12340c6c70d61 0x1b1c30e40058d8e 0xe3e363838e8c3b) (w 0x179a33ec69d0cf9 0x1a7433a45e78d3a 0x17fe32e85fe8ceb 0x18b2305c65d0c15))) (q (q (w 0x1974321462d8cba 0x17a632e85e88c87 0x4a0d2c1a50025 0x6ac00941b7836e) (w 0x66e0cd80128357 0x4a0d3c1a70025 0x6d400941a98352 0x19763c08012836b)) (q (w 0x4a34ec78b0025 0x1e4400946a98eaa 0x1abe3ca80128d5b 0x4a358c73d0025) (w 0x1c1400946c78f32 0x2e00581c48027 0x712007c00f0389 0xe2c27440118022)))) (q (q (q (w 0x114c4b741c589e2 0x13c60d084f689d3 0x13de1f187a913f5 0x152a367ca2f10a1) (w 0x13c34783db1456 0xaf227bc4f707c6 0xf6c4fd468f83ce 0x13ac2a583e30f52)) (q (w 0x13e27b8561009e 0x279a27bc37b0b61 0x1b961cd86df886a 0x1bb6007800b0351) (w 0x262a377c36306fd 0x15b2378c00901c2 0x1bd61c086f38bde 0x1192320c5e70c81))) (q (q (w 0xbca37bc5b3118a 0x234420346f98c9a 0x162c229858e8e0b 0x1d5634384068e7b) (w 0x61c08381030bd1 0x1e2e48d856c8f03 0x1e4620e818f09c1 0xe0c3cac8410b69)) (q (w 0x4400588dc8f33 0x71c28d48c5801e 0x1a1e343840292df 0x6124f3c087082a) (w 0x263a4f9c82d0102 0x1434180498f8532 0x79c46e49fb8b7e 0x28b621484649457)))))))) (q (q (q (q (q (q (q (w 0x26c2517c429097d 0xeb423a4a3981fa 0x2906334837e947f 0xdfa37bc0ff0ded) (w 0x114c2e84a43905e 0x291e07b8472948b 0x1bda524c0310349 0x3f44ed46f7862e)) (q (w 0x25142d949db8902 0x19a43708a4b86fe 0x108a526c6971186 0x293e24087230322) (w 0x11bc3b880dd11b9 0x12f425f806d14a3 0xe6c52ac43314a7 0x1b8a52bc4cd0f52))) (q (q (w 0x26cc51c86130aea 0x296652684648dc7 0x1b8c09f84bf0852 0x1e7c39180fd0646) (w 0x108c0c88a5b8eae 0x1e8c527804f0f5a 0x133426f84dd14ae 0x1b8c3ab4a4f8f5e)) (q (w 0x12fc3cf813f0646 0x1e8c3918477099a 0x293c2488451094a 0x1eb43d787a90736) (w 0x133426f46e3809e 0x157417088c4949f 0x26ac2e085cd0ba2 0x130252bc7a90b46)))) (q (q (q (w 0x128c52b4a5d827e 0x1b8e3d4839b0dc6 0x12f252fc5a30b99 0x17bc2b74a6187aa) (w 0x39c37845ef8706 0x298e17385a88de3 0x174a532c03308e9 0x2312531c5cd14c6)) (q (w 0x8c1d248c58f52 0x299e049866c8047 0x16c2534c99914c5 0x29ae294856f03ea) (w 0x8e20180230801 0x101a423c561108d 0x29b61d18467003e 0x1584537c4eb0a95))) (q (q (w 0x29ce2cf858a94e3 0x29d61f483e50801 0x100402b801f0bd1 0x3342184a77880a) (w 0x1a3253cc46308ce 0x119c066843114ee 0x1a6c26540cd88c6 0x125452844cb8ce2)) (q (w 0x12f425f83e107b6 0xf62338c4d10f52 0x1a6e202840100ae 0x8e251fc115147d) (w 0x8e62b4856f07da 0x10dc5294a518a42 0x17ac3604a5389a2 0xdfc44c84d68d83))))) (q (q (q (q (w 0x29f608889a294f7 0x29fe179857f08c9 0x19dc0c2808d0bd1 0x1aac081839f0c32) (w 0x5426d89dd13aa 0x1d5c46e84c70992 0x4fc0aa81570e7e 0x12f425f83d507c2)) (q (w 0x1cfe3b787a10f4e 0x146c515c9191455 0x16cc2d783090a3e 0x2a062b085da8b5f) (w 0x15dc28f896f0c79 0x1e6c49985b30b6a 0x25be1f084c09267 0x15844994a8382b2))) (q (q (w 0x15d442849338f3e 0x1a8c461883f08c6 0x217c5124a858d3e 0x118c36786930ae6) (w 0x2a1426a873f0852 0x2a043d583a10822 0x1e7448e87a30f5e 0x84a367c7ad0b8e)) (q (w 0x207c19681dd008e 0x15b4462851f04ea 0x15542ae836d0ad2 0x1e742c889410ba2) (w 0xf84261473f8b8e 0x1cfc2d74a8782b2 0x2a1c49985c70f3a 0x19fa544c5c70f3a)))) (q (q (q (w 0x10bc545c69b14ee 0xe74231846714ea 0x230c48d883f1512 0x1a94351864d11f2) (w 0x1e8426d86ab0d3e 0xc12546c4110ede 0x1e6c2d983091456 0x118c07b81090aea)) (q (w 0x2a1c544839d1432 0x1aac32685c70f3a 0x1a9448d869f1186 0x28ae26a86a3107e) (w 0x28aa544c6fb0271 0x24743d187af151a 0x1b3c3ab85d90f5a 0x155c1f84a2b8822))) (q (q (w 0x52c2f184c900e6 0x16cc3c28609063a 0x10ac2ee800514d6 0xffc0298575085e) (w 0x246c41f818708ca 0x1a8435186191186 0xe8c355869f0d4a 0x270c4ee84db073e)) (q (w 0x1620885c701fa 0xd6c27382990b01 0x1cfc2d7822d0aa6 0x118c084839d0f36) (w 0x1b5448d883f08ca 0x1a7c35286a31186 0x10a425a84b709b6 0x104400287231456)))))) (q (q (q (q (q (w 0x1ebc3b787a10f4e 0x171c3ce891d0f46 0x1b3c3ab85d90f5a 0x104454284da800b) (w 0x143d580738742 0x1eb448e87a30f5e 0xc7631581d0800b 0x14721f8c57508c9)) (q (w 0x147c42343ff8756 0xffe0f383fe8aaf 0x158427582b911ba 0x20841ce89be8b03) (w 0x1a7c35188f9107e 0x38c26183d509b6 0x13ac2c784110ac2 0xf8403584c28b5f))) (q (q (w 0x16bc15e858113a6 0xf8c2c7858905be 0xe742ab458189d6 0x230c48d84630ad2) (w 0x155426d869f0d4a 0x155e21484b514de 0x10442b08a810b02 0x1bac0e388588b03)) (q (w 0xeac08489bf0a3a 0x2a1c14c88750f36 0x13ac1f1858f136a 0x2a043ab85570ac2) (w 0x1ebc20885610b02 0x155e002891d0f46 0x160628e83c50a2d 0x16be18489610a35)))) (q (q (q (w 0x19fc046838d07b1 0x29dc09f8185019a 0x130c30c88f91186 0xf54355869f0206) (w 0x10444ea84db1386 0x15c43b787a10eae 0x142ab87ab0742 0x2142304c7a3123a)) (q (w 0x20fc0668463088a 0x1a7c35188f91186 0x1a861d0841109aa 0x1a6a367c3d5144d) (w 0x71453a86b30cfa 0x1e8451284110d42 0x217c44e85710ede 0xe8421484630d26))) (q (q (w 0x234336467d8f56 0x1433e87ae8d43 0x1e8c2ab891d0c12 0xe7407b8474800b) (w 0xf543ab89d513ba 0x134425f84bd027e 0x79c2d783048aaf 0x193441f8933022a)) (q (w 0xeb426d86ab0d46 0x225c26d45af8ac2 0x19f62b486098da2 0x14842088a630aaa) (w 0x23742d787af0f56 0x1ebc2ab84390866 0x171c3ce8a830822 0x155e00287ad09a2))))) (q (q (q (q (w 0xb022d7c3ad08e5 0xd6c1ab86d585b6 0x21661d484728e7f 0x11dc3d4855b0736) (w 0x171c3ce8a8311ba 0x43c49b87ad09a2 0x19c421c843311ba 0x2a0c2ab848d0e46)) (q (w 0x1ea43d685c70f3a 0x155e00284d10f5e 0x3dc20889dd0ead 0x11dc1f183c308ea) (w 0x10dc52984bf027e 0x1600284d10aae 0x176a2abc8a50305 0xf84488467189a2))) (q (q (w 0x167c158858a923b 0x8b40a883569267 0x1304072843c926f 0xe5c1ed8a1112c3) (w 0x12ac50b49bf899a 0xe8423149d388ee 0x289626685da942f 0x298a515c22306ad)) (q (w 0x1b8c1cb8a6b8ab6 0x28ca537c0050f4a 0xb7c1aa8757027e 0xe041ae85d10b52) (w 0x15b436986690c32 0x1e74383879f103e 0x102420f8a858b8e 0x298c2aa87ad09ba)))) (q (q (q (w 0x29bc1c980050f4a 0x29bc2558a5a951b 0x2a3423b80050f4a 0x296e3d187ad0f5e) (w 0x298c2aa8a850f59 0x137420f84090726 0x1e945378a5b092e 0x143d284cd000a)) (q (w 0x29be15b830094b7 0x4ec09e80d501e9 0x25164a2837e81ab 0x1d5c04386890809) (w 0x1ebc42387ab0742 0x1c1c1e083cb0812 0x1e9452d804f083e 0x1e9426684dd000a))) (q (q (w 0x294c3d14689800a 0x7ca344ca5b0d12 0x14841d089d31186 0x1e8c3d784770eae) (w 0x1a242558723092e 0x143d28a5b009e 0x7cc42387aa83e7 0x13c34483c3079a)) (q (w 0x1600287a514b6 0x1a6c0f9c67b0f09 0x274e341856c8d13 0x145c28a803903d1) (w 0xc1416c82c294a7 0x40c2344a5b860e 0x102c3504a85885e 0x1004203842b081e))))))) (q (q (q (q (q (q (w 0xe845368a8508c6 0x1274249839a8d43 0x2a36035822e94db 0x23741d3843908d9) (w 0x1ea41ed83e10736 0x14541e18a0c874f 0x2a46253839a951f 0x4fc4f74a93895e)) (q (w 0x114425384c30e46 0x23453344a788ee 0x2a14350840708f2 0x1a86205840f0742) (w 0x12f24f7c67f07b1 0xd428d496192c2 0xe6c2d783ad0a5a 0x15843d483db074e))) (q (q (w 0x16be17088c4874f 0x299e2ae891f0ba5 0x170c2d283351189 0x1c8c11c851f0b7a) (w 0x136c223847f08f6 0x8e63d087a709b2 0x100254ac14f097d 0xe84348889f0d42)) (q (w 0x169419585be8d43 0x2a662f3862a952f 0x174a4e8c3db13a1 0x174254dc55d06e2) (w 0x2a7e2d28a9d86da 0x2a0c260815711b9 0x1e8c26883a7075a 0x1e6c28d839d0bca)))) (q (q (q (w 0xcd419782010e46 0x2a7c462852f0b86 0x158452b84111536 0x23762688a80874f) (w 0x8e21d3c3a70009 0x1a8444e86d10d4a 0x1dbc3d087a7144e 0x17943cd42398822)) (q (w 0x1a8619a832f0e46 0x25841cd85d913a1 0x8e42e183d50a62 0x1a843d687a914ae) (w 0x13b43d183a10822 0x2a7c46283a70f56 0x1e7400287a51536 0x174c1a785508473))) (q (q (w 0x1e9e1ed89a50ab6 0x295e1ab80e30581 0x2a8e2e58aa186a6 0x2e43834aa58a7a) (w 0xdfa553c081010e 0x1fc0ca8aa7111a 0x2a942e9835d06e6 0x1c8c3cd80fb0ce2)) (q (w 0xcbc103820d0f3e 0x14c42e18309066a 0x26ac54187a70736 0x231411c84d114aa) (w 0x143d48a9b153e 0x171c3ce83a709da 0x231211cc7a50f5a 0x8e43ab43a78d42))))) (q (q (q (q (w 0x27742e5886a8473 0x1c8c10080fd0b7e 0xe6c1e184af0a36 0x156c29f8541094e) (w 0x14bc2b084770f52 0x129e54f8a9b118a 0x25a403f80810179 0xf6c1f088230806)) (q (w 0xc0c3cd46a187aa 0x10f423280e10212 0xd3c1a584c30852 0x9d440f86a10a9e) (w 0x19a447c88c30702 0x1e7c26d86ab0d3e 0x26642dc835d06e6 0x104425385cd0ba6))) (q (q (w 0x1ea42b0852f151e 0x2a7c54d88c508ee 0x1e9a253c7a3000a 0x2a442dcc9d10bb2) (w 0x104450f8723095e 0x129c3d584ed0742 0x11dc00287a90f46 0x16e44bc85da894f)) (q (w 0x129c2688a6d0d43 0x1e7411c80050f52 0x1eb43d287570b8e 0xe4c1ea89608473) (w 0x26fc1d086e30802 0x19fa253c4cd0f46 0x23404987a78bd2 0xe8454284050d36)))) (q (q (q (w 0x208e08881928d37 0x74415180831531 0x129c2008403004e 0x22b447c82f505e6) (w 0x1c8c1c180ff0cbe 0xcd43cf881f0f36 0x1dbc3d08309065e 0x2a6c46281ef0812)) (q (w 0x1e8c2e3879d153e 0x1426e841f0e0e 0x1b8c1c9896107aa 0x8e426687ad137e) (w 0x26fc37183cb0b86 0x8e4266800509ba 0x129e043890e8107 0xc243ab879f103e))) (q (q (w 0x21e42e1870701ee 0x1a8437183cb083e 0x171c3ce84dd0106 0x8e426680050f5a) (w 0x25dc24c89be8107 0x143d482390106 0x8e615a83068107 0xc14229850f08e1)) (q (w 0xcc408885c30b82 0x1c1e19585c08dc7 0x1c8e2ae83770ba5 0x4ea3b7c32f0b85) (w 0xdc4ce479d808e 0x2a3c23583e28f53 0x211c27585610786 0x21ae2cd870687c7)))))) (q (q (q (q (q (w 0x163a446ca0514a5 0x9442e848c58876 0x25e607d818292d3 0x134453683f50979) (w 0xcc42e04999886e 0x2a1615b835494ab 0x2a462cd82b10b19 0x20c002849d1435)) (q (w 0x157417083a69533 0x1eac1d08a0f0ba2 0xf3420885bf07c6 0x1e9454c87a31436) (w 0xe9e04180050b2e 0xf621f1c999141d 0x7c1c6842d0f4e 0x1014066846300ae))) (q (q (w 0x1a7c47c88c31042 0x7e20884d51432 0x283c2e882510b5d 0xe9c2cb89ab0b82) (w 0x178a1d3c0050106 0x137226ac1c50cd6 0x12a42cb85bd0796 0x1404183a7009e)) (q (w 0x1426683a6800b 0x13e1058534800b 0x2612041c247045d 0xde21d3c3930b46) (w 0x168c1cd45af85c2 0x170c198888c8f4f 0x223652f839a8f57 0x1e060c281430f01)))) (q (q (q (w 0x135a4c2ca6b0735 0xa242f5484b9096 0x15e41794999850e 0x286608481868af3) (w 0xaf24efc15913bd 0xaec1ad4a1b85b6 0x24de49b887494bf 0x2a52535c47d09b5)) (q (w 0xf344304a958876 0x288426d4a998a2a 0x14bc19a85c29443 0x267c353856e954b) (w 0x9441bc4aa78836 0x2aae290856e9553 0x1742556c5a50b81 0x13ac2c54aaf8b3e))) (q (q (w 0xfde1fb807c9563 0x16c2559c4eb10c1 0x3840d24ab58c2e 0x18bc10c4ab7806a) (w 0x89c1ab4ab98bc6 0x2af619187c29577 0xd6a55fc6ab09b1 0x13ac2a94ac18452)) (q (w 0x12341918a7a9587 0x2b1641b825e94f7 0x2b1e0a381490bd1 0xd6a564c54904e5) (w 0x1dd2565c35705b6 0x2b363de8011001e 0x2b32567c15506ad 0x4fc4e54acd8016))))) (q (q (q (q (w 0x11442c44ad18986 0xdcc2e94ad388aa 0x2b5e04d827095ab 0xd5a56cc1811385) (w 0x13ac5694adb8452 0x2b7e16d85d095bb 0x2b8626080e50979 0x145a419c0fd1065)) (q (w 0x23ec2014ae383b2 0x2b363de8acc95cb 0x2b9e1b9814d02f1 0x1e6614185210f31) (w 0x2b7454783cd0735 0x2312574c4eb0ac2 0x9aa575c77510ea 0x38c1a94aed83b2))) (q (q (w 0x93c03e4aef86ae 0x1652578c17702f2 0x15a236dc2cd0db6 0x227c206840107ce) (w 0x2bce41486c90d7a 0x233c57ac1c704c1 0x147c0e385de95ef 0x98257cc5150a3a)) (q (w 0xbf41ad463b8c76 0x2bf606f81a895f7 0x163c2c482df0579 0x2c0621c896695ff) (w 0x163a581c4370b1d 0x2c1621b858905be 0x163a583c2311255 0x2c1621b8b05057a)))) (q (q (q (w 0xc12584c2270e7d 0x6941394b0b83c6 0x8140f44b0d834e 0x152a0f4c5150a3a) (w 0xc0a041c5530106 0x7ac0dd82010586 0x18bc2f14b0f94b6 0x28de1418a369623)) (q (w 0x11ca41bc83704b9 0xbc2589c3cd078a 0x259258ac65f115a 0x259623a846f0066) (w 0x2c5e01880330a39 0x11ca58cc35d1261 0x10242b64b1b88ee 0x2c7e0e58802963b))) (q (q (w 0x972590ca45097d 0x157c2e94b23838e 0x143e28781ea964b 0x1302593c55b0b99) (w 0x176a594c5530bb2 0x2ca2595c53b096a 0x1742594c5d1069a 0x17345958b290696)) (q (w 0xe6c1e685bf1102 0x162c2c480e7164e 0x1732593cad30b2e 0x2c9e2cb8b2709fa) (w 0x2ca62ae83710b9d 0x220416c84fb0dda 0x2c9c2e089ab0b7a 0x165c2c5858901ce))))))))) (q (q (q (q (q (q (q (q (w 0x15341fa8552964f 0x2cb620a86b69657 0x18ca597c70b0eb6 0x25c38046338506) (w 0xe842024b318112 0x2cd620a856e9667 0x1ee233ec4110cf9 0x2b9426d4b1f963e)) (q (w 0xa0c4874ae58822 0x2ce61d08832966f 0x269259dc10908c9 0x3ec4874b3d899a) (w 0x1d8c1d0843e967f 0x26e221fc7610ed2 0x10442014b418212 0x289c2f686849687))) (q (q (w 0x25c3ae45ed8742 0x15544e98820968b 0x10442a9854d07aa 0x118c2bd850493a7) (w 0x14161d088c31052 0x203c007800b0d5d 0x3c00587788af7 0x6941354b478f9e)) (q (w 0x2d26007800b034e 0x9bc13580651491 0x2d1e0088b469493 0x2d225a5caef1491) (w 0x2d2c1ab4b498022 0x1aa25a6c21b1697 0x443b3800b001e 0x443be4b4f8ece)))) (q (q (q (w 0x2d463ef800b001e 0x2d4e0f0810d060d 0xd52425c84b0b65 0xeba5aac35b0486) (w 0x13ac28e4b578b02 0x1f841d087d896b3 0x2d76275851696b7 0x9aa5afc2e106a5)) (q (w 0x14725b0c2070402 0xb041a94b63873a 0x2d9e1b88aa096cb 0x9ca4b4c9690b99) (w 0x15742a64b69843e 0x2db62b1821f16d7 0x2dbe10d895706ad 0x2d7a5b8c5610a35))) (q (q (w 0x7841834b5f85b2 0x2dd62cb85ce96e7 0xd4a5bbc3a10f7d 0x158c3614b7986da) (w 0x2dee11485528d87 0x2df61ca84fb1419 0x9c25bfc22916c1 0x2b5a5c0cb1703ca)) (q (w 0x26c1344ad783ae 0xdf25c1c28f03ae 0x107c1cd4b85962a 0xf2c210441d883a) (w 0xd41384b8787f2 0x2bf42ec8b89805e 0x284a5c5c3050602 0x2e362df85c1079a))))) (q (q (q (q (w 0x2e3e1f081530981 0x10962128391084d 0xb9c4e3806b06a9 0x104426c442785be) (w 0x2e4e290856a9723 0x23442004b958506 0xdcc56748d188c6 0xe044af856c959f)) (q (w 0x1a94334891b172f 0x1daa5ccc4db0d56 0x1b40ad4b9b8b8e 0x173a5cec4bd097e) (w 0x1c725cfc5a506da 0xb842e84ba18bca 0x2e962e085a51747 0x55425f4ba78b4a))) (q (q (w 0x2eae1ba85d09753 0x2eb61e683c3108d 0x12fa5d7c52f0a2d 0x16045d8c3af09a2) (w 0x15845a7822f03b2 0x2ec25d9c06f09d6 0x6e410f8a53078a 0xacc15c80e31766)) (q (w 0x13ac2b0800901ce 0xeac1ed86e49763 0x13ac3b38bb10d52 0x10445d04bb180de) (w 0x133422c87630272 0x2ba421a89a70b12 0x13ac3b383db0736 0x28341078761073a)))) (q (q (q (w 0xeac0168037169e 0xd441118759075a 0x2ec415882b710ea 0xb603784eb0ac2) (w 0x28a41d5843b0d51 0x1bc016858f0e7a 0x1aa2016c4eb0ece 0x98222cc43b07c2)) (q (w 0x207c20388a19142 0x24ec03180bd1662 0xa0c4e949a787aa 0x12fc26687630eba) (w 0x1d5c4d386a901c6 0x15745a781ff03b2 0x11642c4858f05be 0xeac1e38581038e))) (q (q (w 0xb42a6839d0782 0x2cac37284eb0ac2 0x13ac3b38561005a 0x1d9c36f89f6805b) (w 0x1b7e275802d14e2 0x97459882750179 0x105420249a784c6 0x2f43808b3113a7)) (q (w 0x28361568a7293ef 0x27dc0ff8b4f14a6 0x1d5c4d38639113e 0xe7449d822b00c2) (w 0x154c10a8a71048e 0xf1c1e283c1005a 0x158436f8581038e 0x38c26143c789d6)))))) (q (q (q (q (q (w 0x27de21d858f134f 0x1aa237bc4810ded 0x1b7c1d583c713ee 0x23d2016c4eb005a) (w 0x28245a7855d1106 0x165c593858b055a 0x2d3a1d5c4eb0ac2 0x8ac11281e9141a)) (q (w 0x158428e8205000e 0xf1e016884709d6 0xac435481e5045d 0x167c2c4858b01ce) (w 0x20fc4a385b08dbf 0x14740df86de9107 0x15841e3802d09d6 0x1a3e34786a88dbf))) (q (q (w 0x1a3c00482b903d1 0x87c462868f8a3a 0x1b7c5a78223078e 0x13ac2b0851d040a) (w 0x18d24fbc02d108e 0x1c04142825d1106 0x2c5c0f380bd0eb2 0x27dc1e583d10d52)) (q (w 0x16442cb876d0a6e 0x88c3ab868f0b16 0x2d3c1208245043e 0x147c10a83c70dbe) (w 0x158428e8205038e 0x916016884709d6 0x17ac24386dd0b29 0x21dc2da85b104f6)))) (q (q (q (w 0x22b448d86e10ad6 0x1c7418b82f10c92 0x95c0f480350272 0x14740e387650ea6) (w 0x79422c43c78eb2 0xb6416e83c70eae 0x16242c58299055a 0x2d3c1e882c70b3e)) (q (w 0x15743b685371532 0x147c2b887670756 0xb4423851d040a 0x9142a685550aa6) (w 0x1db2016c56109d6 0x91623b847d0b86 0xb763e184810e49 0xeae23e84810e5d))) (q (q (w 0xeac39c847f100d 0x1fd4246872c878f 0x121e246871c88b3 0xb7c2c380e70585) (w 0xf1c22c87fe8b0f 0x11b41e289e8878f 0x1cdc23f88048c6b 0x1b7e033826a8d1f)) (q (w 0xc1418080df0585 0x21de2b185da8eaf 0x9c2441c47d0fc9 0xfec03e46df8dbe) (w 0x294e016876a93ef 0x29c6105820504e1 0x2a6623683c50b85 0x2bf2574c3a11385))))) (q (q (q (q (w 0x2e861aa8357044e 0x271a5d8c5650bb5 0x25c42714bb38452 0x2ed620884da89c7) (w 0x12c244dc3631135 0xfda5dbc391072e 0x13ec509406380c6 0x206e268881a87ef)) (q (w 0x1162478c56311e1 0x4437643ab8756 0x1b6e2bb86da88b3 0x2dca376c56515d9) (w 0x127454c4a13822a 0xe661cc83a69533 0x2e321d3c47f143d 0x124c3714a1f922e))) (q (q (w 0x27c00380a08927 0x2862668a10813f 0x2aca371c00d1611 0x2242024ab38ac2) (w 0x2d1a576c3a10826 0xbc5324b098f9e 0x1c004815a94cb 0x241e2b28906968f)) (q (w 0x7aa013c027039d 0x287a0e7c2c30012 0x8740da41eb83c6 0x87615682b916a2) (w 0x14de28b85810a6d 0xe4c1cb842309b9 0x152c037822e96e7 0x1b042954b8d8a9a)))) (q (q (q (w 0x1b0617385be8a57 0xc025dcc4150e25 0x7ae156859b03d6 0x2eee40a85211031) (w 0x1b1a5dec0111619 0x204c005800f0022 0x2d5e5ab851c9027 0x11ba5dfc591109d)) (q (w 0x37408b4bc188a6 0x2f1626684c09787 0xc0a5e3c3fb00fd 0x91c1a94bc98222) (w 0x1a5634a85b09797 0x2c00780110355 0xaa422c4bcd89f2 0x2f4600881a4979f))) (q (q (w 0x1eda32dc61d0cb5 0x14842d842dd85ba 0x8a42b18b4a97a7 0x2f5e21b877097ab) (w 0x2f660a181410bd1 0x11a25edc1550981 0x26c1394bdd8d22 0x25ee4bd854e97bf)) (q (w 0xc0a5f0c2b706a5 0x2f8e15b8a6f006a 0xd40ed8bcf0605 0xc4017830497cb) (w 0xf2c1e485c297cf 0x1264256811897d3 0x2fb60f0827297d7 0x14da5f7c5630aa5))))))) (q (q (q (q (q (q (w 0x78c1804bf18416 0xc140ee8bce97e7 0x7745ab4bf58606 0x2fe608a830497ef) (w 0x3325fdc1571491 0x3fc2ef40cd8742 0xbca2efc3170902 0x2d845e64bfd8542)) (q (w 0xcbc5e64bff96be 0xdb41aa4c018656 0x1ac03789109807 0x3c008872080df) (w 0x3016399800b0e66 0xfbc11d81fb10b9 0x2a41c0838309b2 0x17dc32f869f014e))) (q (q (w 0x1854416847b08f2 0x21c2098a331396 0xefc23c885c980f 0x13641f7823b03f6) (w 0x2a41c0838309b6 0x17dc32f869f014e 0xc121dfc615105a 0x69a604c32d03aa)) (q (w 0x16fa605c0110016 0x3ec3964c0d8b2e 0x72c35d4c0f8212 0x4400587868d77) (w 0x3f43e44c11801e 0x1eda609c7270eb6 0x3056607872501fa 0x304260bc00f0025)))) (q (q (q (w 0x2c3564c119002 0x202e405800f0022 0x245260cc0110af5 0x72c40b4c1b8396) (w 0x10dc25f4c1d8f86 0xf2440d4c1f89a2 0x25c42a4c218782 0x25c2034c239722)) (q (w 0xbd2613c3a1184b 0x1545834c298212 0x263a615c26104ba 0x16c431e85070b22) (w 0x263e41f88a312d6 0x2daa366c6cd1669 0x88c5f04b6b8446 0x30be1418380985b))) (q (q (w 0xc12618c31106fd 0x167c4024c3397ca 0x69261ac7cb0b8e 0xd417384271072) (w 0xb7c17183010606 0x245261acc35186f 0x171c4024c39812e 0x30f63268c289877)) (q (w 0x1d8c61fc097166d 0x30d430b87db0f4a 0x21448747a58b4a 0x4243fa4c418502) (w 0x1e94621c4d10ec6 0x1b723d2cc350f72 0x13ec2de46438c86 0x81c14844fb89fe))))) (q (q (q (q (w 0x2ec1048290986b 0x158c54640bf817e 0xa462a585510b72 0xdfa546c2b70b19) (w 0x8a45674c458646 0x171c1b084d4988f 0x30ce0868c3289ab 0x105c624ca5109b1)) (q (w 0x120c24486771897 0x1acc6258674989b 0x120c2448573038a 0x246c44b85b50b62) (w 0x198c3328667107e 0xc6c1af852106fe 0x1ace4cc86dc8ae7 0x16c424182d50b2a))) (q (q (w 0x862625c37f0b6a 0xa3c31f4c4f80aa 0x313c1304c51851a 0x12244f64c4f84ba) (w 0x79c086830493db 0x31562b8875698a7 0x2fc644381e317e1 0x97412f802103a5)) (q (w 0x207611a881c98af 0x316628b8a710a6d 0xe6a62dc0970ec1 0x189c62b4c5d8b02) (w 0x207462b4c5f8bc6 0x19dc33a862d0d8a 0x14a4293848307da 0x15bc2b684db09b2)))) (q (q (q (w 0x1994333891b112e 0x1b1611688e28a53 0x20760e980010431 0x14844ff80270a0d) (w 0x15661f68558804f 0x3132471c22b04dd 0x225c01385b50c5a 0x199c414883f1236)) (q (w 0x148432f86630cca 0x20a431380268c5b 0x312c1af86e10bc6 0xa0c143862d06fe) (w 0x136a316c5210512 0x20a444b86c9189a 0x178c31380270d7a 0xa1c316831b1332))) (q (q (w 0x1ff2316c2890506 0x315e2758c4b8b8e 0x2d5a489c0991225 0x19341784c61962e) (w 0x319621d858c98c7 0x2eba633c4ad0b81 0x18fc2b184eb03b2 0x31a61ed854e975f)) (q (w 0x1e44635c9c509bd 0x31be1458b3498db 0x9c2638c1c705ed 0x22cc6184c738102) (w 0x1edc3968c150622 0x31d608285dc9167 0x31de1ba83770c7d 0x31e63ec828b0701)))))) (q (q (q (q (q (w 0x111c24483ed0995 0x1ffc26c899f0ada 0x303448d88970836 0x82c10386650cce) (w 0x1f9c1ae8c770702 0x31ee13a815d0fee 0x15b2557caaf0c7d 0x31f6332891b12ba)) (q (w 0x235463fc5970ba1 0x320620d8c7d0706 0x132a496c5911259 0x13641f683bd088e) (w 0x106c4cf856d0ade 0x199c48d88970516 0x1f9c1ae8c790cca 0xef63ec815d0fee))) (q (q (w 0x1c441de828b1901 0x1f640c6818b0fea 0x146c01b811a877b 0x4ec09e856501d6) (w 0x22c429084770ff6 0x15542e644478b62 0x111c2c884150ada 0x198c332883f1236)) (q (w 0x1c443ff88d518f2 0xa3c0ff8209181a 0xd7463b820b040e 0x15b2104c2750fb2) (w 0x1994388891b082a 0x235431f8383051e 0x165c2cf8555049a 0x1f6413a85d10ba6)))) (q (q (q (w 0x7645ae42098412 0x147c29087fb0aca 0xdfc331883f0b62 0x283c2c887ff11aa) (w 0x1fea223c7d90b9a 0x10442b485211562 0x23541bf86651236 0x2a4a558c7d90ffe)) (q (w 0x31aa640c9ab0ab6 0x1fd4635c55b099a 0x15542e58c811562 0x31dc1ae87f9088e) (w 0x13ac2c04447877a 0x2782641c7fb03b2 0x14842d886e71236 0x1fe42ad839b1906))) (q (q (w 0x1674642c7f50aaa 0x165c3ff855d0c7e 0x17442cf85d30b22 0x14842048694990f) (w 0xe6c4e28c8309ca 0x321c2aa87f90ab6 0x1ffc2ae863f0b3a 0x167c2e985910b2e)) (q (w 0x165c46a85630ba2 0x120c33b44e58ba2 0xef422384e48d2b 0x111e23b8bb4877b) (w 0x17041e684eb0a69 0x23cc1998c0d1902 0x15541288ab106f2 0x1d1c1b187f90b9a))))) (q (q (q (q (w 0x1fea558c7d90f92 0x225c47a84111892 0x120c33286671236 0x22c41bf82430912) (w 0x172c3ff88d506f2 0x1f9c2c885970b3e 0x1f243a383630fee 0x1fd455887f50fb2)) (q (w 0x28ca558c3bd1163 0xe04624c65f105a 0x2ac40c887110516 0xef43a38363028a) (w 0x2ac63e487610fb2 0x3214641c55d0c7d 0x167c3ff88d50ac6 0x174c2c885970b3a))) (q (q (w 0x197c63c4c858ba2 0x6443888a33105a 0x1f641b18ab1190a 0x1d841de8747028a) (w 0x1fe46354ab18f92 0x20b40c24c6b8b9a 0x255c4f9865e98f3 0x167c46a837906fe)) (q (w 0x5143ec83630b2e 0x22c463587c90e8e 0x2ac43b083bd0ac6 0x1c421decab109ca) (w 0x1fd463b828f18f6 0x16c44a7856a89cb 0xcf437c48b18a42 0x165c3ff892f0dd6)))) (q (q (q (w 0x1fd439687b70b22 0x20b41a281828df3 0xdfc32f88b3129f 0x1cb41888761182a) (w 0xcf44c648b38f6e 0xd044c6c1830c26 0x1edc18888b313e7 0xef43968761182a)) (q (w 0x2aba1dec7c90fb2 0x253c17948b398ee 0x2ac62d2863e955f 0x312a635cc4b0f91) (w 0x321263dc7c9077a 0x822272c7d909ca 0x82662584e5031a 0x5ac0b4844d01d1))) (q (q (w 0x18c410b81af0466 0x1542ee85e70bfa 0x27340c28101020a 0x8243a381450692) (w 0x198441686510c1a 0x1e0c3f383810cbe 0x1d843ec82570f6e 0x15614c8275023a)) (q (w 0x9c43fa80811685 0x2a5426184cd07aa 0x6ec15e80e701c6 0x158c39181c71166) (w 0x197c45688f90c7a 0x1edc3ff88d506fe 0x31da0b5c2990fb2 0x165c50785d11902)))))))) (q (q (q (q (q (q (q (w 0x1543fc8c6b02d6 0x9b20b5c7c918f6 0x2040e382150ac6 0x19440c2863d0692) (w 0xdfc32f882d115a 0x1f643db87ff11aa 0x9444be41af828a 0x6bc2cb8a0f0ba2)) (q (w 0x1d840b587471896 0x1f2463d80550532 0x175c0c589f680ab 0x6fc16f817902fa) (w 0xafc00680e301b2 0x94c4fb416b858a 0x5e40be818b035f 0x2bfc00680e301b2))) (q (q (w 0x17442e985850b0e 0xd741b1874702d6 0x1f643e48c7b00aa 0xa841de87fc80ab) (w 0x5ae3db87c90532 0xc443b08c151299 0x6ba104c7b70e5a 0x5e40be86f9031e)) (q (w 0x2bfc00680e301b2 0x17442e985850b0e 0xc443b08c15077a 0x1d1c1ae87b70e5a) (w 0x1543ec820906c6 0x12fa02ac7c902d6 0x154625416b899a 0x13343fa40558f92)))) (q (q (q (w 0x8260758178835f 0x137c27084a50839 0x8ce208884c842f 0x61a15fc52d0b85) (w 0x7e428342c585de 0x177435a85e3038a 0x98c04580910bd2 0x31d20fcc1cb04ba)) (q (w 0x9dc12e43bd8202 0xa6c14f834303f2 0x212445688290c7a 0x72c1bf85c70cbe) (w 0x1f9c3ff88d50ec2 0x1edc3ec87830fee 0x1d8404b887c83f3 0xd141a180550f46))) (q (q (w 0x1e8c3db81cb053f 0x283a1a1c7c900aa 0x1cb4272ca930ab6 0x2e14184831111c2) (w 0x171c3fe83430506 0x1f243fc81cb03f2 0x1f6402a87a30f6e 0x18f414f87c883f3)) (q (w 0xdfc32f88ad0f6e 0xa7e3ec88d50ffe 0xa7c0e385810dc9 0x1ff42b084eb13a2) (w 0x1fec3e487f90b8e 0x13ac593429f83f2 0xa7c2e387fd0687 0x7e63e481f90ff6))))) (q (q (q (q (w 0x72c5ca89810c79 0x71c323863c853f 0x1fec2b084eb0b02 0x156c1cd8283053e) (w 0x17442e9859d0aaa 0x171c19e833f0ffa 0x1e8c3db87f90ffe 0x1f240fc835d00aa)) (q (w 0x165c3fe40558fb2 0x15414fc5c70ba2 0x1563e481f906ba 0x179a0fcc3d51685) (w 0xaf2045c0910116 0x16742e8409181ce 0x13ac2ce8c5c8b0b 0x30543b045d78ac2))) (q (q (w 0x191e54087fa8bfb 0x2d5a372c86f04bd 0xcbc31f46f989d6 0x2040fc487d8656) (w 0x25f6137854f1167 0x123e3108699091d 0x1886120824d0a9d 0x3dc4248af50609)) (q (w 0x1a661c0888f0cbe 0xc0436f8b8915f9 0x2e8a4c0c1e31616 0x1b7c5c54a9585c6) (w 0x1c4420d8c7c95eb 0x2a5431f828d0492 0xc2413a8383040e 0x87c4be4b858fea)))) (q (q (q (w 0x1cb4196863f0aba 0x15447c8411109a 0x17ac626497d8612 0x16d4144828706be) (w 0x1b24370838306fe 0x2a544be865f0d3e 0x1fdc3f387fb0a42 0xc243fa87c90f06)) (q (w 0x221a4bec7ff170a 0x2a5431f820f18ae 0x25f40f1826b043e 0x221e02a8b850f92) (w 0x1f624bec10b1125 0x9a443c7a3110e 0xd8430d84d50c52 0xe0c1c083210636))) (q (q (w 0x15bc41486d30cd2 0x1e0c3fb84110b5a 0x148402a82ed0f92 0x1ad42b98998804f) (w 0x171c208862d038a 0x1fdc3f387fb004e 0x15417687c90f06 0x315c5f840278ffe)) (q (w 0x1fd43e480271302 0x1f6444380550f46 0x13562ae8a0e804f 0x9241c1841118f9) (w 0x13b40f1826b04ea 0x157410f854d09aa 0x15ce02a830910fa 0x238460683cd009d)))))) (q (q (q (q (q (w 0x18a63e48c4b009f 0x75450f821f1561 0x1532316c27104de 0x287c13385a51906) (w 0x176c49d8b8b03aa 0x287c57a462d8c5a 0x18a431684ed0b2e 0x18a62b980550bb6)) (q (w 0x7ae0f584d5175d 0x7ac3ab85a515bd 0x15cc31481e317e6 0x17020f5c0550fea) (w 0x2a5c2d28535079a 0x18a623b89828ae7 0x1f643d181eb004d 0x7ae12485d2804f))) (q (q (w 0x281a316c4110add 0x13ac5064887841e 0x199448d862c9307 0xa0c3fa835d0702) (w 0x18b629080270fb2 0xe0419f8c5b04bd 0x1b4c33488cf140f 0x18b42e98555172a)) (q (w 0x1ffc3fd87c90506 0x7aa316c0270fb2 0x104429441eb8aba 0x1fdc3f3865f1092) (w 0x14a6280805505da 0x174c2e8855b0bad 0x774294838106ba 0x260c14187f90c7e)))) (q (q (q (w 0x28f447a452980aa 0x312c3ff85290aba 0x1f643fa87c90c5a 0x11242ca4529804e) (w 0x283a2ebc5b10b6a 0x303428f856b0aaa 0x18b426a887c8c5b 0x246c02a85c70ffa)) (q (w 0x1f241ae83810cca 0x9c3ec85290506 0x246c31687fc804f 0x18b61c086650b8e) (w 0x14a4013829f0f91 0x14b425785c2804f 0x19a450344af8662 0x16b42b788490da6))) (q (q (w 0x15843fd87ff0a42 0x10442b187a30506 0x157450787fc8a53 0x1f24316887d0b8e) (w 0xd7414f462d80aa 0x1e8c14185290c5a 0x1f643fa87c90ac6 0x156c2114027804e)) (q (w 0x174c270899518da 0xc8c3a3872d031a 0xe041c1835d06c6 0xae4462429f8ff2) (w 0xa7e141829e8847 0x156c43e897711c1 0x148427b8b928a53 0x18b6512802689ef))))) (q (q (q (q (w 0x137a462c1d50ead 0x6443964a0792ee 0x1c44204832309c2 0x246c59a856f1162) (w 0x198c3328521107e 0x17642b0829f0ff6 0x1f242b187a30ffe 0xa7e3ec80270c5a)) (q (w 0x1e8a0c8c191042d 0x1f6414f85630506 0x14ec4b042178c5a 0x25a4294429f8b46) (w 0x171c3fe8597141e 0x85c02a87c90ff2 0x1a43104027804e 0x14a6189837e842f))) (q (q (w 0x24f2316c641054d 0x21a412f46418502 0x225c4cf48698702 0x71c12d48b18cce) (w 0x3dc1ab8305042a 0x6140c3835d027e 0x19a446786190702 0x24f60f08af484b7)) (q (w 0xc1a463c8c71851 0x44005800f034a 0x2643ba4a25979e 0x1784303814a9563) (w 0x2862303c0cf0bc3 0x5641ad4b85812e 0x61c43782629713 0x71c07b8b8b842a)))) (q (q (q (w 0x2e4e180830306b6 0x23f2546c4291519 0x23f61cf89ed081e 0x6125d1c0851229) (w 0x182c3464baf905e 0x34606884310296 0x11a20a5c4130e11 0x12305c3850712)) (q (w 0x2040e3825904e2 0x33c316425984ea 0x275c4fc40cf8342 0x14c30341a18212) (w 0xda632d83688c0f 0x24d2316c085111d 0xdec4c3465b8742 0x24c2f04bf18c2a))) (q (q (w 0x8a45ef4c4d811a 0x315e29885c297bf 0x71c3614c5d8736 0x26e45f88a1898eb) (w 0x270a5f8c109012e 0x31de1cf847b081e 0x18b2638c8a318e1 0x31c4309462d8502)) (q (w 0x2d8e2758b6298e3 0x1012213c427001d 0x8540bf4c7b88c2 0x309c131850b07aa) (w 0x146a0bfc1cb0742 0x16841794c818a5e 0xc4407f894c8b43 0x3216298839a9907))))))) (q (q (q (q (q (q (w 0xe6a643c28d04dd 0x25c3ac4c8980f6 0x215c55e87249917 0x215c4b18728957b) (w 0x305407f871c90af 0x25c0c3496388ba 0x9c2647c0fd191b 0x9c2648c28f03aa)) (q (w 0x302a649c1d51402 0xccc2e04c0b801e 0x27dc0be4c958b4a 0xb04123800d01d6) (w 0x4e24fbcc7f0ba6 0x168c16086fb01be 0x11c19a89ab11c2 0x325422c8c97992a))) (q (q (w 0xcd409c4c9989f6 0x2f3264ec0471937 0xdb46084c9f9356 0x8c412f4ca186e2) (w 0x20fc4a885b29947 0xd9c0d849518cc6 0x21b41c083210636 0xca45124ca58506)) (q (w 0xdc45e54ca7865a 0x329e65383029797 0x55454f89f706a9 0x27de0cb8acf06e6) (w 0x295e0df824714ad 0x15742ad8a931931 0x32ae0c584fd1953 0x130a656c3711455)))) (q (q (q (w 0x245c5498caf87b6 0x39c6568c990262 0x2e7c50782c102ae 0x4c64fb818b1956) (w 0xe04332891b13d5 0x82c05e4cab8506 0x170c466802f170e 0x2a4c19a8047193a)) (q (w 0x174460585a301ea 0x239c0ab8bc7153e 0x13f422e835306aa 0x32aa466c55b1796) (w 0x62c2aa88cd06ba 0x4c6098800513ee 0x136a473c80f1831 0x10440c3840508c2))) (q (q (w 0x20b447c8897012e 0xa0c1c0865f0cce 0x2f34605854c978f 0xd745e34c198bb2) (w 0x1409885d3178f 0x32763ef8ca88263 0xdb43f08aa516a1 0x156c466817f1526)) (q (w 0x62c2ec8c9d1796 0x18dc309896b0fbe 0x1ecc50c8615113a 0x26746404c9d968a) (w 0x136c23b8aa4933b 0x2d440bf84110fc2 0x32745cf85d306e2 0x25ac31b889d0d3e))))) (q (q (q (q (w 0x28643098615105a 0x27dc0988b450f66 0x32a2098c5d9000a 0x26746084c9d9002) (w 0x240ab8cad1932 0x32745cf8a0f0582 0xbdc0e381cb1006 0x310c22e85d90532)) (q (w 0x1ee450c86131146 0x2a94401499d812e 0x23340bf8a931942 0x184c4b588010ab6) (w 0x286430a889d0c6e 0x62c4ce80970f72 0xd74617499d8bb2 0x197c4ce85d31933))) (q (q (w 0x1ee404b8a19105a 0x144fb81310fb6 0xa0c2088b988263 0x11e4264885c933b) (w 0xc2c187836708f6 0x21b41c084db1722 0x1b4c3688669112e 0x155414184110ada)) (q (w 0x21763b2875f0ea6 0x15bc26d851f0489 0x199c48d88971733 0xa0c20883810cca) (w 0xd741b88b4f066a 0x1cec42e8b9f0ba6 0x4c43b1875d0eb2 0x4c600289f70316)))) (q (q (q (w 0x327614080891261 0x32a638c83130e11 0x13a4658c5430985 0x5542e883550ba6) (w 0x32ce56784e986e6 0x2e163e18b850ed9 0x10443c5c78b0c29 0x26725c2cb850506)) (q (w 0x31f44364cb588fa 0x2e1265bc2830822 0x2e160028555196a 0x4241418997111d) (w 0x32d43e1876d012e 0x2ed24cbc005170a 0x32e64168b858d3e 0x1f943d98a1908fa))) (q (q (w 0x144cb875d168a 0x25c0848b369977 0x1d8c3ed87b90c2e 0x4c600281311976) (w 0x31fc2e9895b1961 0x2b3c1b981550ba2 0x27ae14189ea966f 0xa0c4f5825b0da5)) (q (w 0x15541988cb1812e 0x2d3c29887a69977 0x2a4c64a85c30b82 0x245c2ae8cbb0ab6) (w 0x153a65dc0050662 0x18a426d4cbd87c2 0x199c48d88970ade 0xa0c20883810cca)))))) (q (q (q (q (q (w 0x32fe2ec8cbc8c53 0x3c660c1a50601 0xd743144cc38016 0x141988cbb0ba6) (w 0xcc448b8c329977 0x30cc362877c9867 0x331619889190aba 0x16fc23b851f0cf9)) (q (w 0x155466285cb0b82 0xd2c65f4cc58662 0x30cc3be81591726 0x2d1466285d306e2) (w 0xcc448c8cbb0eba 0x1b143c34cc5800a 0xcc448c8c33198f 0x33262ae85d29867))) (q (q (w 0xa0c34c4c339866 0x25c619835d1997 0xcc466287630fb6 0x1162619c0050262) (w 0x28ae46f83551456 0x2f9c05e4cc586e2 0xe4c21081a9007a 0x157c1268be10b52)) (q (w 0x6fc1238bcb04a6 0xf62e985d11232 0xaa422c8be50365 0x1aa2129c303060a) (w 0x94c0868ccd9962 0x5642e98555007a 0x3332129c8df1232 0x33362e98555045a)))) (q (q (q (w 0xd541548a2b13b2 0x2464002825306ae 0x28ec0d5855284a7 0x56425c834f069a) (w 0x25c5c94ccf8bb2 0x1da42048ae89727 0x19c0ff81dd017a 0x1aa45a7847d00c2)) (q (w 0x3dc0948b930eda 0x29bc5f1830306b6 0x2682030c919056e 0x19e2ec8bf509da) (w 0x28945e684fd0a99 0xf840d441298bb2 0x27640ee84ed0aa6 0x24642ec83050252))) (q (q (w 0x4a61a5836d06e2 0x25c574c283111d 0x334e65a876c99a3 0xd7409480f719a2) (w 0x2e4c11686a899ab 0x18466a8a3b06b6 0x94c1b8836d199e 0x2f3a66ac919000a)) (q (w 0x1df44ec8a3b1992 0x33263ef89190d8a 0xe4c28f83af0a35 0x13b421e867d03ba) (w 0xf842aa85530986 0x27641a5877d197e 0x333c5a88b9300c2 0x11f4664837106da))))) (q (q (q (w 0x117466a875d0fca 0x30cc6598197000a 0x18609889190bb2 0x6e451581590079) (w 0x2764663403d837e 0x48c1754cbf9822 0x32fc15487a50606 0x19a01ec919007a)) (q (w 0x3dc57440679002 0x19e15b834b00ce 0x333c4ec8b930f0e 0xf41ae83711942) (w 0x1843b187db012e 0x65c09880051232 0x289201ecc331966 0x2892030c8df1536))) (q (q (w 0x1841b881239172 0xf4095832d0652 0x6e4662403d8262 0x27ac3538b908257) (w 0xbae26887f48263 0x1a9e22c8c0b06b5 0x186449082c504c1 0xb161408669119e)) (w 0x2afa1dcc3b9091d 0x247c413058a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1425454),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(15,282279648802789631597707018274),(17,100957333674372041076719688),(19,14362820694),(22,16309346334),(30,67708073988544906879246423),(37,954875282531164297),(39,1121529913314574513),(42,117660227911766),(48,6936818045462504603798),(49,111611974123661),(51,1373282890292853771386252869982399419485889875605979389966),(55,133605092581515),(57,4464630036426218209367),(65,8781668103664690380938),(69,122406174417886809864421391),(72,950361788171845811),(79,11678122127),(80,15101214925),(95,62870562861605474578579596),(102,56831271426894235268499945912483201058),(103,282270278373146871828672757766),(104,34457485285851971472023562),(106,534854176828936409132123234440),(145,6899906541266771706006),(148,4908895302469870410035584461643926),(149,102816418209946),(152,486442092244508719),(165,819734303528853558),(181,15101214874),(191,59489727883970323585424843395913998350),(200,1026944424998019217),(205,80273610948643),(208,3209985700644520189978),(210,91819019944070),(211,94018043199622),(212,98416089710726),(213,124804368777350),(215,122609908580438),(216,14905419600110310195234),(217,92918531571846),(218,95117554827398),(219,99515601338502),(226,23757471843),(231,599232499111751435999570624679),(232,10847144907794660253702),(233,10847144912192706764806),(244,71939609680754869359984774),(245,1450157),(246,1035927981128999046),(249,12212194982943049449538),(252,183632065732622),(260,6936696433977169485971),(267,1071954029704241291),(268,1342104577746755594),(270,601694174053664785228046057536),(279,837765199746654346),(281,544992186270679065),(284,842273746773524627),(290,8560117965864955469854),(297,337597330183008984078655683409274695589953),(300,130845172359183),(301,8782746403573205529156259024199694),(328,8707881129020193341595),(329,11879694480),(330,6789194545579405934697),(335,75264672265609301175550166),(338,282280554095039643588122443794),(339,11289920815357093109778),(341,828762948898046099),(350,837769598330101906),(351,1121523315305423032),(352,1089971177462849682),(353,1089973376486105234),(354,130868618297737010512797710),(366,9150548930945954291766),(373,123160268374102),(380,589316285113278448538689577094),(398,14905428604010761609222),(403,2434136757675242939008448914014232),(417,136905507004598),(436,247606446115881701997610811420),(455,14794739153262386675778),(460,136904634466517),(466,12027736550504451858438),(467,3579060207452397232153),(469,1008923974476701785),(476,2434136767347830231678982065504280),(478,117570471175457090184601610),(479,3200293065054567012813739536248985118822244366),(483,1117015867252736089),(492,181424519471114),(497,1121529913180627159),(504,12618099930801560543254),(507,128108541313191),(511,8781690634857973473415),(526,1026944424327389329),(529,133605830877331),(530,15034097808),(531,9039931519648602062987),(536,1522279351851835410),(543,69521499733015900289843230),(547,23624097889),(556,1026919683100868776),(579,684613670324084766),(583,240188175313539363203799195662),(585,9187518998433074962585),(586,1026940026482163865),(591,8781690611216795689130),(595,2398328957551734079505),(599,1121523314298642585),(613,30226576963107594317611036),(618,16712097965),(625,68917073752784360993030304),(626,1121529913180627097),(628,136351992602781),(630,16242229475),(632,4316799350066922192914),(635,931042135182645055383241498685),(637,16711983320),(642,15237528576022754820183),(647,8597079050343285055622),(652,71939646596776409152479401),(660,1441218405574606903),(661,2434149150677748454006948261855266),(665,136355080093864),(666,128108541313192),(667,9150657044280012767398),(683,3579082725447916797974),(684,32946918352194336587268140),(697,9187514477789004079272),(700,93696068076206599713513494),(701,8929034874177625145458),(704,1071983720075436198),(706,16309199036),(707,134704335896755),(713,13872496542212319518776),(714,1675403390463148084),(720,1589801458478759958),(724,1117027414004367540),(726,15200662105623265550384),(727,851282596570955932),(732,15168282811),(740,26106282042),(747,113652751966364216383176756),(750,14351864145614343323654),(751,4464580488031405129753),(752,163425615864559321056148537350),(753,14315123789751604543522),(754,3579060207452397428761),(755,14942159955973048975366),(756,15089733908562725388294),(757,15089887040847405711394),(758,3837386691425358921766),(759,468418346074177584),(760,3514655),(761,3547451),(762,124828527693181698831540238),(763,3481873),(764,3514641),(765,3547409),(766,963870386016665623),(767,3350805),(768,3449113),(769,3514649),(770,3547417),(771,163425616491775641710397349894),(772,202866405605456),(773,188022327369750),(774,3416349),(775,828762948495417479),(779,1117015865104793657),(780,3547423),(781,14499591230488700059682),(782,14794739135668052885538),(783,32946918275615548856664098),(784,130855441146029),(785,26576044090),(786,8228094636420488282251),(787,3186983),(788,9187307264369469390895),(790,2398346971400487747601),(791,3186987),(793,3984965130019792044046),(794,8597218688323234226386),(795,3481903),(797,3837283081693209870350),(798,11437526296992653131814),(799,963869287847886934),(800,11806461178466844139537),(801,3055923),(802,26844479546),(803,122060152815702),(806,3547447),(808,3383611),(809,3416379),(812,13872496542762075086873),(813,13208332681419566800943),(814,80273610948675),(820,3547457),(821,3187043),(822,2028448957264014187361744988487686),(823,27381350458),(824,1949911),(825,3187015),(826,14942313105852063088706),(827,15052993570294320398402),(828,3252579),(829,3187019),(830,59380608016472),(832,3285347),(833,3023183),(835,360328654200455182),(836,826974172487537723501651214402),(839,8929233021562488823895),(840,3514711),(842,1010195645752699359689353789506),(844,455617245211614282398937899022),(845,56831271429370115310145688718484455455),(846,80273610948709),(848,133055806808251),(851,8412557569709464420506),(852,80273610948638),(854,1035908187906162790),(855,1089951383434608754),(856,702641815480746012),(857,13761721474687680520226),(859,360326455177199633),(860,2941263),(861,31435871654542306642878486),(864,1121523863249158325),(865,102816082608270),(866,12617998475),(867,1116972981198831736),(869,3088753),(870,468410099132923921),(871,1504313882884972631),(874,1089975025887764626),(877,222109201236019),(879,1071953480082833547),(881,8929066404873044705419),(882,1292559484488859662),(886,1040428282691272873),(887,1441187618846343197),(888,1035943925054292115),(889,176478864670768),(890,486432744583692336),(891,4464634531228745654297),(892,8966189603542111928454),(893,116560246309013),(898,188571210792974),(899,1121530462130856117),(912,684627416971264024),(913,1417373),(926,133605831123122),(927,8929066404872709161106),(934,1035930179346415643),(938,333304857412976654),(939,8929061902373466046630),(951,1121523865061089449),(952,999917878962176135),(954,819735405792378934),(956,837749804301860922),(958,80273610948672),(960,1012721393541574235948121825294),(962,14315123807345938333762),(963,1008886590141939808),(965,157787166998576),(966,7822338331537795268742),(968,1013431975707648145),(970,1445722007819452472),(972,4464575984982204809263),(974,65288783422205408773849233),(979,1121531012692148424),(980,119311374540951),(981,616566079210716153310124294297),(1029,1035926881885814886),(1033,1116991675178483832),(1037,133605160050886),(1038,6044886001461046055642087851098151),(1039,11678122033),(1040,183624952004678),(1041,7932924198948072251536),(1042,1116971880478679089),(1043,13577587343758350671952),(1044,3383655),(1045,2941249),(1046,3383583),(1047,2629919),(1048,176473696845846),(1049,3247018808625449869326),(1050,1117019166458323040),(1051,1445681871819456550),(1052,846779546229465235),(1053,157784281120816),(1054,102816283074587),(1055,3449209),(1056,3088705),(1057,1445722008624889912),(1058,9150593986187708997784),(1059,133606233923782),(1060,3383599),(1061,4464634536726975152184),(1062,4464575989931013767193),(1063,4464634536726706651192),(1064,1693419988130259032),(1065,157786428866640),(1066,194065882857486),(1067,136349642858551),(1068,8191327264457543041159),(1069,1035907085978312785),(1070,586812898282422138100636696605),(1071,3481959),(1072,74962182506742967994745030),(1073,133605562704074),(1074,184175177629744),(1075,11142297321521979711530),(1076,792372905941800154085466693646),(1077,1121529912375042229),(1078,175926222979119),(1079,2482463),(1080,94012136865822),(1081,68916963040788673358667911),(1082,1094477525801844870),(1083,1818799),(1084,999917328803635350),(1085,166578092195854),(1086,9187442420744721891414),(1087,1288059732078305294),(1088,837771247731761298),(1089,1116946039875231808),(1090,125359426371738),(1091,8781690634856899731625),(1092,1121523864993988761),(1093,136905506832562),(1094,1121526064889823432),(1095,2398346971950243561486),(1096,103914385440826),(1097,963850593868234838),(1098,55314591967526261657600136),(1099,3514721),(1100,2892097),(1101,29319845686888028321480733),(1102,3481935),(1103,3514703),(1104,1508732266602610702),(1105,3449143),(1106,157786428899408),(1107,86322065752122),(1108,1008910230916694074),(1109,1445681871819423758),(1110,3383607),(1111,36574286156372784414244886),(1112,176478126538769),(1113,183632066109537),(1114,1544765462205054998),(1115,1292563883072208918),(1116,229),(1117,119311240405195),(1118,3449175),(1119,2810143),(1120,1292581477405999126),(1121,3383639),(1122,73146875104243433854066857),(1123,10588822942266880737311),(1124,1035929630799093894),(1125,1292563332980850710),(1126,338960620376355110938998845786998344654935),(1127,3547439),(1128,3247018815225808371782),(1129,64680778336666091119624206),(1130,1117010367546572857),(1131,1040432131183337622),(1132,9150593984536427307062),(1133,2892119),(1134,1892567),(1135,1876156),(1136,136905506881720),(1137,1071953480082636939),(1138,133606032556210),(1139,1089970077414260850),(1140,3579082729848245289008),(1141,999917878961684627),(1142,824241204979908742),(1143,1071959527463968934),(1144,129755929600175),(1145,136905506963634),(1146,133606502359210),(1147,2398346971951317434382),(1148,3383631),(1149,2892111),(1150,544988887064846350),(1151,2941271),(1152,2744607),(1153,16309387477),(1154,1044962120432017583),(1155,1040432130981970062),(1156,8486340029205837258813),(1157,8929061886975671803965),(1158,1612355193964904486),(1159,2398328957551734079502),(1160,133605092835482),(1161,8781492448984833335435),(1162,1771099121151404851214),(1163,16711983288),(1164,842274297670213779),(1165,3481969),(1166,133605092442251),(1167,130855441244333),(1168,1441187618644942865),(1169,103366643761203),(1170,102816753819802),(1171,226503757889592),(1172,1049464071731683532),(1173,2028404384168011861222355525255174),(1174,1693488165703065656),(1175,13872496542762679066649),(1176,2398346971951317467150),(1177,133605830910133),(1178,13208332681418425950255),(1179,8965964399369138708614),(1180,130857051578507),(1181,130857051480203),(1182,71939314343690258917744775),(1183,1693419987257720888),(1184,1933429),(1185,486432744583659568),(1186,175929712713784),(1187,66524279136286),(1188,999917328333758611),(1189,1117027414004408500),(1190,2398346976349900914710),(1191,1860019085119840278),(1192,1445758842599833656),(1193,122059885076627),(1194,1933493),(1195,1071960626908471438),(1196,1071952929991499918),(1197,1103514963975757970),(1198,1540205),(1199,892989),(1200,1089993169977376970),(1201,819738700904062999),(1202,8486502191235264069775),(1203,8486502191235264069766),(1204,1999021),(1205,3449191),(1206,999917328870465671),(1207,14899429515),(1208,1026944424662982860),(1209,851282596235452572),(1210,747680009636225049),(1211,1121521666642092236),(1212,1288059732078313497),(1213,133056746307754),(1214,64684283546847403920375894),(1215,13872496542762007986201),(1216,8781690611767021273263),(1217,133606166421685),(1218,1117025763797401800),(1219,1914056233065988110),(1220,69519986937908557633470598),(1221,8486326530506415587462),(1222,18438295717155610424459286),(1223,8539496118570289373311757392994342),(1224,1094477526070509718),(1225,1094477526070542490),(1226,123709957939360),(1227,9150404811356140920897),(1228,15089887047994768236578),(1229,1121530462131003561),(1230,53332220059695),(1231,193520556769297),(1232,130857051701387),(1233,1094496769738989718),(1234,14899847322),(1235,115462278373523),(1236,1121530462063894697),(1237,136905573990569),(1238,999917328870744214),(1239,6715398548333900587023),(1240,3247018815222519644182),(1241,1288077324264357913),(1242,1094498968359362743),(1243,134156727935186),(1244,2066283061724846407694),(1245,136904298914000),(1246,1013431976446304413),(1247,133056008208589),(1248,188572754444368),(1249,3579064714900986707990),(1250,1026944424662892697),(1251,134702725243050),(1252,3579064711049407315982),(1253,436897544447148049),(1254,1288061931101593622),(1255,3579060201952221806617),(1256,15973761229),(1257,183623139598350),(1258,436897547735875654),(1259,1292563883072307222),(1260,100616656593031),(1261,4464503924087350042638),(1262,3579064711049407315990),(1263,133603213631627),(1264,202317388120161),(1265,3247018808625449877526),(1266,3247018808627060531226),(1267,40684010815505),(1268,8486502191785355919560),(1269,1657384043010334767),(1270,193522167455817),(1271,224305472954378),(1272,123314123386402266510065730),(1273,2250768520160596975638),(1274,8486331036855090659496),(1275,75263897254628884686774416),(1276,1288077325875011610),(1277,75264635322574957228515506),(1278,289712427268365160154757873716),(1279,1612355193965133894),(1280,824256049930616982),(1281,71939609680746622754275463),(1282,9187550532427432263849),(1283,9187505493132355141792),(1284,9187550532427431993513),(1285,1121529913046130869),(1286,133605830877365),(1287,16712098028),(1288,14899888333),(1289,968374537145409671),(1290,1121529911972389045),(1291,1540287703315832914),(1292,1288077325875011598),(1293,851282596369686674),(1294,436897547735842830),(1295,1121530463070388391),(1296,4464634540575601393744),(1297,11437373169657520209951),(1298,68915671624575129729958038),(1299,1504258906900848714),(1300,125358554308808),(1301,846779546363822234),(1302,1540347076943732758),(1303,14899429459),(1304,4464634531777360658457),(1305,157232243359761),(1306,183631797157902),(1307,1441187618577834009),(1308,3247018815222519644185),(1309,101167352135815),(1310,15839109291),(1311,8523395679382683443335),(1312,238048629981240),(1313,157784281153592),(1314,14295916732),(1315,999917878962077719),(1316,8781442908838840983698),(1317,13873392761836700966968),(1318,1544801198547673144),(1319,15101264032),(1320,7464226346766851400811507423445058),(1321,15503081502),(1322,1121530462130856089),(1323,73148756690155549895319725),(1324,36573253062157757336453142),(1325,8929061901822569136274),(1326,14899822619),(1327,1094477525197996179),(1328,14899888203),(1329,136355684122836),(1330,999917328870269063),(1331,15973564589),(1332,136355684122841),(1333,1585333595798167632),(1334,1121521666105204940),(1335,1094477526137757862),(1336,1071984816164249742),(1337,133605830860978),(1338,183624683593798),(1339,1012735900393173226457181380626),(1340,103375628089503363965288518),(1341,4464548965583463874585),(1342,8966117537701804040345),(1343,846844682865367743344960528406),(1344,1892574),(1345,14899699851),(1346,1094478076094898330),(1347,14094393483),(1348,534854176828931903333271257224),(1349,826968127563246703680042491922),(1350,1099011912292032595),(1351,8781695141208057913558),(1352,1121529911972421813),(1353,1121521666105114777),(1354,1515701),(1355,136904768413877),(1356,9187478466036227449016),(1357,1532077),(1358,16376094901),(1359,16711639221),(1360,8929070911221921120426),(1361,74055635742983640613028010),(1362,1121523315305160857),(1363,468427693466451985),(1364,1067457028019355804),(1365,1657391190238691376),(1366,136903694680245),(1367,124833028122279330242093078),(1368,55012581810496695578968118),(1369,9150679562278284099782),(1370,931005871208383140415272714336),(1371,116009685147786),(1372,247605539200120032794440384522),(1373,846779546028163211),(1374,1116992773347090489),(1376,102816284008602),(1377,1094505566838538410),(1378,1445681871819456526),(1379,123615100291544634567647238),(1380,8781672607813335302286),(1381,102816485294234),(1382,819754099772031030),(1383,12550750365),(1384,7748542291414960300049),(1385,133605831155925),(1386,15839223965),(1387,8781442908838773792903),(1388,240186967199489090452912824335),(1389,103366643802266),(1390,133606166700245),(1391,16376045747),(1392,14899822739),(1393,8781695141208057569449),(1394,53332220133390),(1395,842261101785809043),(1396,2398346971400487747598),(1397,73450582312183234219262006),(1398,12322888965331752443921),(1399,103366643761299),(1400,61661120465599488792330378),(1401,197369317138502),(1402,71939314343690258917744806),(1403,1950150451093954574),(1404,4827785482278861670450123736801302),(1405,6899906535768877908119),(1406,98416425255046),(1407,8966135548799832473746),(1408,8486502191231237513350),(1409,133605831139506),(1410,8966135551548611543186),(1411,16616688737389691836617105506075492358),(1412,837768498281513018),(1413,1040432681274695830),(1414,8781438389294415822982),(1415,599232499111764944048062873734),(1416,11031603344631304355874),(1417,1049460773398061206),(1418,1445686270402904102),(1419,1071983720074961031),(1420,6973162020229423120398),(1421,999917328065019993),(1422,202324166148144),(1423,8486511180284925698087),(1424,122060086411418),(1425,1360178899908419626),(1426,13758857389),(1427,136905506963638),(1428,16376094893),(1429,130857051988138),(1430,38484987559953),(1431,837748700226207770),(1432,9664061455),(1433,1504258906229702670),(1434,202317119225873),(1435,1121513967510069394),(1436,3800425643782212624398),(1437,12617969311018801094687),(1438,15101173914),(1439,19647110851798349423779854),(1440,3209985700644520189966),(1441,183624952004622),(1442,4295352335),(1443,102265051635847),(1444,71939498793112749145948328),(1445,8781496958631842013354),(1446,8781496958631842013357),(1447,98967590600734),(1448,98967590600768),(1449,824256600088977543),(1450,102816283992218),(1451,8781690634858845749382),(1452,1094505566838505638),(1453,126458199072832),(1454,1094505566905884838),(1455,102816753819818),(1456,1071958427885191337),(1457,1094505566838243399),(1458,73146948904729977818529938),(1459,8929066404873380405418),(1460,1071952930192801934),(1461,130857051840685),(1462,15168037037),(1463,8781492448434943377550),(1464,127558852591782),(1465,1013431976446304400),(1466,136905507045564),(1467,1035927975692394550),(1468,102816485359786),(1469,1071980969685639343),(1470,1071983720276967638),(1471,1071959528067948713),(1472,8781690634856295686279),(1473,788223404620783751),(1474,27649646680),(1475,130307766091985),(1476,102816283967627),(1477,6308998163283954548750),(1478,8781713152855103619244),(1479,14899454091),(1480,23623114844),(1481,56524071293059637711331359),(1482,13577348633185682464815),(1483,1657500590102028336),(1484,911230261175004685816224415774),(1485,16240828446),(1486,999914578480693394),(1487,136905036882101),(1488,6936818041062713122950),(1489,1771099121151404851217),(1490,136905573990581),(1491,16711876789),(1492,122059885076637),(1493,16376045725),(1494,133606166700233),(1495,176473696845838),(1496,15503966383),(1497,134702725243055),(1498,23623114840),(1499,1008925627905581208),(1500,123154966773841),(1501,1117025763930816617),(1502,4827778040735130712100415426609286),(1503,9039449585004812304440),(1504,9039904513996642492566),(1505,819740354534367366),(1506,15101149338),(1507,6973306156859183718431),(1508,968375087236792473),(1509,130304678707373),(1510,124806650757288),(1511,8412557571359201657000),(1512,68915413320611904489603206),(1513,1693419988130259000),(1514,103366643810479),(1515,1094496769738989703),(1516,123615100178952994481725446),(1517,122059348205725),(1518,1932092074401251350),(1519,8781492448434473541767),(1520,1094478076094898346),(1521,1094477526137757831),(1522,68915671629080378624761991),(1523,101167351849095),(1524,136903225057464),(1525,9187491977930661314694),(1526,8781474434036232470663),(1527,124258371362986),(1528,215421214130975408019552419871),(1529,1040432681274720431),(1530,69823878640316744065187990),(1531,71939609680763665520074886),(1532,968375087236694151),(1533,8781492448984833540251),(1534,11437499272096421175318),(1535,71939461931154746920763562),(1536,1121521114201645228),(1537,102816485359770),(1538,810742502202212376),(1539,136129065422557340740153045025876504428561),(1540,824254950418882710),(1541,1026919682631098536),(1542,136905507012792),(1543,963853886832238615),(1544,1008905284121591904),(1545,963872585039691799),(1546,963870386016215063),(1547,564555065922452710034360025104),(1548,8707890146113576337576),(1549,31131869213123432016953358),(1550,9150620988537844391975),(1551,16309215386),(1552,133605092892873),(1553,436899744544186390),(1554,1504242962169978911),(1555,12322888959833321889823),(1556,11437373169657520111647),(1557,3367548648892260790728930442054176270729756678),(1558,1094478076094898349),(1559,175926223011887),(1560,1441187618913443865),(1562,101716705263788),(1563,134702725259445),(1564,216198623187427350),(1565,133055940132923),(1566,15975272211790069809183),(1567,292764765259030550),(1568,2398328957001978265617),(1569,1008928918520389655),(1570,1441218405574606873),(1571,12550791325),(1572,176473696845841),(1573,133055268962363),(1574,163425615864572832405390508047),(1575,91284893901607603404111910),(1576,7896017208799139078230),(1577,1040432681274515591),(1578,6863017558368784269427),(1579,1121515067961442473),(1580,74962182506741865060286606),(1581,117653515919375),(1582,75264044959202359117283497),(1583,411078048925814595148352666896638757109794),(1584,8781690634858845749391),(1585,1950089428668399654),(1586,134156727500947),(1587,1121530462734844057),(1588,130857723076778),(1589,133055269781590),(1590,68917073752754121000296593),(1591,202317119365137),(1592,1292624905967648790),(1593,1071953480082833423),(1594,102816082411559),(1595,53332153016342),(1596,227051231723534),(1597,12322825909438941159438),(1598,176484233379888),(1599,16712097980),(1600,9187550532425552830630),(1601,3210026235790281293849),(1602,9187528012779088347305),(1603,8781438404139701903502),(1604,8412670170694258139277),(1605,100059182391311),(1606,157233317142550),(1607,1288077325338140697),(1608,8781474434036165386382),(1609,8781474434036165427342),(1610,136903694655641),(1611,616559428273799646957976887441),(1612,175934544551983),(1613,75263602025642968384438408),(1614,292766964282376209),(1615,9187577551825501847724),(1616,1008910232930549856),(1617,11142108166489272328206),(1618,1000352270272718893990199705629),(1619,68915671624574030218207382),(1620,9150404794861318774800),(1621,486442090432528431),(1622,12550774938),(1623,14094540954),(1624,463045192032429268822437257247),(1625,16644530333),(1626,544988887064780847),(1627,846730060622135343),(1628,19261038680),(1629,75262532177548633086632001),(1630,130857722790027),(1632,6789226075723257692294),(1633,564556275254154755074738684050),(1635,8264988124565960966240),(1637,55617339503370884014661646),(1638,31240651167158654998320126928251002927),(1639,67404588155049736370610322),(1640,292766964282286102),(1641,9150021957556910809118)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2553224,get4 s2553224 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2553224 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb3c11881f106d1 0xc6c11883688f4b 0x24841c0825f0642 0x65a400c669119e) (w 0x27de4fb89219966 0x30aa2fac5f50cbd 0x40408282ef119e 0x104426c8c230d56)) (q (w 0x6142aa878a957f 0xe0455f81650ba6 0x32dc63e830b061e 0x2afe1418411012e) (w 0xe7428f851b0ff5 0x10142b781c70396 0x212447c891b04c2 0xd741c0865f0cca))) (q (q (w 0x25c2088283157e 0x1f643db87610e8e 0x17643f387f70f06 0xbac0c584d11847) (w 0x17d62fa838285d7 0x2f6434ac40b0d29 0x6144f684d909ae 0x197c333882d112e)) (q (w 0x1fdc3f38abe9857 0x30ce00287b70f06 0x32fe26484c70ced 0x1a5626c869509ad) (w 0x27b40828bd9197e 0x20b444b8187030a 0xd741bf865f0cce 0x1d843a380971866)))) (q (q (q (w 0x1f643db87ff11aa 0x1f9c3fb87830fea 0xbac4fb4c33800a 0x32c2175c03d000a) (w 0x1d844fbc62912be 0xf400287f50fb2 0x32c626882eb0662 0x2bde3558af70609)) (q (w 0x1a52490ccb11241 0x96c2f586ab13da 0xd9c2fa83090642 0x96e04b835d06ca) (w 0x30ac424802504c1 0x96c1c0888f0cbe 0x1f9c141825b812e 0x62c3a387830fee))) (q (q (w 0x32fa34ac0050ec2 0x20b42f5869f13da 0x5942fa81850642 0x25c1ae836506ce) (w 0x942f48cbe9857 0x9844f680cb0286 0x20b44248897030a 0xe04447865f0cce)) (q (w 0xa0c615c0971856 0x62c3a387610d2a 0x1fd43ec87ff1242 0xbac3f387f70f06) (w 0xf6658803d000a 0x329a175c2811001 0x134401e4695979e 0xefe18583be807b))))) (q (q (q (q (w 0x200630a833f130d 0x104c14083bf1881 0x1f3438581091432 0x1ec43e587770f8e) (w 0xcfc12f43bf9662 0x1c52316c2810c5a 0x18b438b817f0686 0x171c4b58637113a)) (q (w 0x42450c86130c2a 0x32aa490cb310bb2 0x31fc507835d0aaa 0x24842e387c1130f) (w 0x310449087b89883 0x31060138921877e 0x1d6c2e389870ed5 0x1d8c01e80051882))) (q (q (w 0x261e01e80051882 0x22860e588a11665 0x1f1c3bb835d157d 0x11e44f84abf8f9a) (w 0x17ac65f84d709b2 0xdfc13b827d0616 0x197c34f8abf111e 0x42450c8c77105a)) (q (w 0x1f1c3e68743012e 0x2afe3d8875b0eee 0x310619f833d17e1 0x424653c09715d2) (w 0x1da4273865a9963 0x1dac4148343164e 0xa0c1c085c70cbe 0x3316658873b06c6)))) (q (q (q (w 0x3326416865f185d 0xd8c0a28cd5830a 0x33143ac8741012e 0x335e0c58005157e) (w 0x335c3dc8cc50f95 0x9c4c3818b000a 0x31042944987807a 0x18dc32f862d0e32)) (q (w 0x42450c8615105a 0xd0464e462d9662 0x1c2446c89cb068e 0x9c1df862d0f72) (w 0x11f44588640877f 0x1d643b687010ec6 0xf40138005077e 0x34c27843bf930e))) (q (q (w 0x20fc45e85b31676 0x2d04309827704fa 0x11f41898a19121e 0x34e08487d5012e) (w 0x249a13ec109194e 0x25c5a089f3129e 0x42413e86170f96 0x9dc2f58cbe84fb)) (q (w 0xe0426b83210636 0x20b432f869f06fe 0xd8c0a288fd030a 0x1f0c46c8741012e) (w 0x1dcc3da87b90f62 0x9de013827d0f76 0x9dc3b68cb50ec5 0x144c383bf0316)))))) (q (q (q (q (q (w 0x1f8213bc03d004e 0x227413ec34302fe 0x18543f1896b0c6e 0x176450c85c70c26) (w 0xefe044875d0f66 0x1aac30c8a190eb9 0x11f4209808909b6 0x1ecc00283bf0fca)) (q (w 0x1f6c013870d0f8a 0x1f8a1dfc03d04ee 0x17645a285c704fa 0x227431b861312d6) (w 0x1ecc0a289f90c2a 0x10444ee427d8eba 0x9f43f2847d09e3 0x1ecc3a281450212))) (q (q (w 0x1f141df818b0eba 0x9c00282770fb6 0x2bdc26d4277807a 0x2c22096c477025a) (w 0x32543ab82050e46 0x4b42e185c10b2e 0x104c1408331032e 0x1438582770112)) (q (w 0x1e044f8412d807a 0x11842f8889f080a 0x25c1308c390c72 0x71c141847908f6) (w 0x11dc4708c950eae 0x1f1c3bb8331000a 0x103c65f427d8f9a 0x225c3c084db09ae)))) (q (q (q (w 0x7c419343bf8be2 0xe0c130836506ce 0xc9e31c86670702 0x18b61df840f8506) (w 0xbb408e827d84fa 0x1f343e387770b56 0x1d6c04b818b0e86 0xf4013812d000a)) (q (w 0xd04603412d84ee 0x1c5c3c987f1101a 0x171c1ae835f18fe 0xcc440f8b310d32) (w 0x9c13b812d000a 0x31fc4854641807a 0x25c34c85c706ba 0x62c458c2830662))) (q (q (w 0x9dc01e80050c82 0x147c5534641825a 0x1dac4708c0d08ee 0xcc42e387010506) (w 0x1413b812d0c82 0x1cec1b18628924f 0x1904493818b0c53 0x9dc1988005025a)) (q (w 0xd7463f8804825b 0x1c4c14086990b8e 0x1d241b18cca8c83 0x1404b86410316) (w 0x4b43e582770662 0x4b60968763007a 0x24c432f834718f1 0xbac35546418702))))) (q (q (q (q (w 0x65c209815d09b6 0x25c3e687770e16 0x3dc42a84d685d7 0x71c2f58305197e) (w 0xd941b383090642 0x21561c0838304c2 0xefc33386390506 0x23f4175818b0e86)) (q (w 0x1f1c3e6847d012e 0xbae01387d50eee 0x25c40083410309 0x200404b86409003) (w 0xbac493c2831003 0x4b413b803d000a 0x97c4378a3285d7 0x62c389833f0682))) (q (q (w 0x190404b83630e92 0xbac3e58283012e 0x334c175c03d000a 0xf40028027025a) (w 0x2382096c2eb0ec6 0x171c3f182eb89ca 0x1f143ef82770662 0x1f8213bc03d025a)) (q (w 0x2bb420281c716c6 0x1f8c46788f904c6 0xd1c2e386ab0d3e 0x176420989cb09b6) (w 0x32e40c244e588fa 0x1c340c58745028a 0x1f9423e8b4509ca 0x1f6c013800504ee)))) (q (q (q (w 0x1d7401e812d0f8a 0xc24182403d825a 0x4b61308383038e 0x185441686370cbe) (w 0xf6268803c84ef 0x7ee2ee81fb0bc5 0x13961a98bcb1815 0x237c2728a5708b1)) (q (w 0x30641118aa08c83 0x174a437c3430c82 0xda2320cc7f0c82 0x82459b494f9946) (w 0x2332104c15506e6 0x233663f85d30582 0x157c1fd83f9017d 0x2fe4708a93141e))) (q (q (w 0x1bea03cc07902f5 0xfee09d813308ae 0x115e0078bcf1805 0xee620283b909b5) (w 0x18dc32f828310d1 0x157e50c8615105a 0x61437dc0590bc1 0x41c081865f105a)) (q (w 0x41e498888f0702 0xd524c3c0eb15cd 0x8246594937926e 0x25c34c4209807a) (w 0x190654f86408d33 0xe0400582810025 0x2a7c320835d06e2 0x55c0c2882d0cbe))))))) (q (q (q (q (q (q (w 0x245c04b813f02b2 0x29c0b384d893e3 0x225c3a087090296 0x24c431c8bf10bf2) (w 0x2b320b3c09704be 0x4241ad82db06e2 0xd74498888f042a 0x2c0088c1693e7)) (q (w 0x27cc140836d06e2 0x245c04b89f10c82 0x207c12f49f1800a 0x31fc1608353042a) (w 0x207c1c04a57800a 0x18dc32f8a5706ba 0x55c0c28615105a 0x6ec0028097027e))) (q (q (w 0xa6410a816694af 0xefa0b3c35506ae 0x1ed43a0814b18f6 0x67c08488f90f76) (w 0x24c4447865f0cce 0x207c0b3835d0702 0x1404b89f114ae 0xdfc1ae86408297)) (q (w 0x4fc0c2882d0cbe 0x2d043844167812e 0xd542fa82990502 0x1c244168a1893e3) (w 0x27cc1bf82810cbe 0xcd40b389f106ba 0x1404b814b0612 0x132426383b88297)))) (q (q (q (w 0xb14247868b0d56 0x1c443db87470826 0x4740a587e70fee 0x16ac1048005012e) (w 0xdc45e685528297 0x19041a785d906da 0x55c46641678972 0x197c64c81670376)) (q (w 0x25c09f8185105a 0x59e0a58209000a 0x1d0464b84770c59 0x157c3dd87730f6a) (w 0xd542d58097023a 0xdc435342c58c82 0x2f1c16243b986da 0x52c104800502ce))) (q (q (w 0x52e10480051846 0x265a0b3c2df08b1 0x8240a58c330296 0xc1401583fa8297) (w 0x1a62162c10d1476 0x103a1fdc35d103e 0x32ec0a5440f8be2 0x11f44e58012891f)) (q (w 0xb1466786c704a6 0x4e0ab8159027e 0x174c03082fb09c9 0xcb4194837f06ba) (w 0x197c45c80130612 0xf409f8185105a 0xd5a009c005012e 0x141628919199a))))) (q (q (q (q (w 0x3342030c00507f6 0x94c1ae812901ee 0x145c982b700c2 0x4a61df866680c3) (w 0x1e243f6874b08fa 0xee4409837f09de 0xca4515812b06ba 0x4c0308309065a)) (q (w 0x1404b803d091e 0x27da009c14b0412 0x30ac12d40618662 0x1d1c03087ff0506) (w 0x4c3f387f70f06 0x4e00282090296 0x2eaa030c35d04a9 0x2c08d412b8b4a))) (q (q (w 0xe6c02485310276 0x2a4c2e185c10b46 0x1abc2e387788093 0x8262d185c08297) (w 0x153a129c37700f1 0x171c2bd42558bb2 0x156c02483351612 0x222c391822f04aa)) (q (w 0x53c25b84b9057a 0x95645c812b02a6 0x4bc5e6820b0185 0x23844798a0f170e) (w 0x10f4657412f981a 0xe5c03d8177025e 0x22e409582bd0092 0x2a4c09e404984a6)))) (q (q (q (w 0x440bb804700f6 0x22e4095804901d6 0xa84357404984a6 0x2c08489b911e6) (w 0x2f340088459001e 0xc2419a8b09159a 0x4ac12a82530092 0xf404b88b91242)) (q (w 0x1260098027000a 0x12bc298845913e9 0x4ca097c331122e 0xbf409d425381da) (w 0xe6c25783d113ea 0x2a4c2e185c10b46 0x2c9212ac331122e 0x9543ab425b86ee))) (q (q (w 0x6e41bb825b18fe 0x1e9a150c331037e 0x32542e185c1025e 0x4be19889171526) (w 0x170c47082050ead 0x3c00581a4877f 0x245c47083bf0eae 0x123e22c8cc287f7)) (q (w 0xc1416182051819 0x1dc0bb81270606 0xfec24789d90366 0x4ca03bc331122e) (w 0x42c00883050406 0x94a03bc07701d6 0x2764182800b0056 0x6a46604127821a)))))) (q (q (q (q (q (w 0x94e0a9814f0407 0x4ac198891700ed 0xa84097812704a6 0x12403bc331122e) (w 0x612024c013007a 0x1dcc3a08145081e 0x25c55f8cc50f76 0x4c0138005023a)) (q (w 0x9f2093c0490b56 0x1f1c3e68743012e 0xbb42d5811d0eee 0x12409388b1000a) (w 0x1260098027000a 0x2672069c0d30f61 0x140698cb111b2 0x25441c140d3804e))) (q (q (w 0x233c42a894e823b 0x1aac5da41278cd2 0xc6c19081270257 0x1f1c3bb835d023a) (w 0xe02093c0970f9a 0x11f409381070252 0x1f1c3e6809711fa 0x41e3ea82830eee)) (q (w 0x12093c8010009 0x49e09381298506 0x1240698005020e 0x1e72009c013004e) (w 0x143c2384049865a 0x4ec2c382050056 0x22245e485c1060a 0xae08884a10662)))) (q (q (q (w 0x9dc49883470309 0x4e268801281a7 0x27d2083c47708b5 0x94e0dd82a90652) (w 0x25c0848bf115d1 0x32ca13bc2150532 0x9dc3dc82b5166e 0x1fd4002835506ae)) (q (w 0x424574427782aa 0x9da13ec0970f72 0x9de009833b1152 0x55c10a8c7f16c9) (w 0x2a7c141886904be 0xa8430b886c8543 0x197c30a8637000a 0x4c3dc8a19105a))) (q (q (w 0x331a150c005012e 0x17d21fdc919058a 0xa841fd83090506 0x1404b8013007a) (w 0xfee1ae827c8543 0x1e1c66780671725 0x328419689d91232 0xa841ae83fb06e2)) (q (w 0x1fd4002809704ee 0x310413e40678026 0xa0c12f42778f72 0xcfc0c286150c6e) (w 0x223a13ec0970682 0x9f406982a181ee 0x2fda069c283012e 0x9da13ec5d909d6))))) (q (q (q (q (w 0x1fd403387cb01a6 0x4e2688013000a 0x174a033c5d918c1 0x34e0aa873b10ba) (w 0x1db423e83130239 0x36406f8132823b 0xcd402380bf0582 0x34c1aa8cad169e)) (q (w 0x1d84598811d153e 0xf404088df000a 0x25744f540d98026 0x85412f88490d92) (w 0x1d643b080d306ae 0x4c002875901b2 0x2a4c64a8c9e81a7 0x2dd4593855d0ab6))) (q (q (w 0x34c3ad40d98b2e 0x1b1435440d38026 0xcc448c8b37058a 0x4c002876119a6) (w 0x4c069875b007a 0x166c2e040d389a2 0x230c066411d8666 0xa0c06940cd91f2)) (q (w 0x11f42da40d3800a 0xe8428542778626 0x2cc420988a0858b 0xdac31f43fb8e02) (w 0x225c19a8b9886d7 0x1994333876d1236 0x2d3c2088381196a 0xdc41b6835d0ec2)))) (q (q (q (w 0x141418013000a 0x134406980130eb6 0x103e44b8bb481a7 0x13be1c084718cce) (w 0x143e1bb83751611 0x1d9c2e380d90ed5 0x16cc36589ea81b3 0x17442e985910aaa)) (q (w 0x9c3ac847d0626 0x1406c876d0676 0x18a206cc0d30026 0x1de19d833100ee) (w 0x230c066844308c5 0x148400f856f0d92 0x1d4c1d0847d0822 0x1dac01687690ebe))) (q (q (w 0x7e3b685c70506 0xf4009800500ee 0x364069833b004e 0xc2404080be80ef) (w 0x19a4467837d04c2 0x72c1fd865b0d7e 0xb4593876909ce 0xd743ac85c70ed6)) (q (w 0xcec01380770ece 0x4c002828301a6 0xbac3b5402d807a 0x1d9c01683310b8e) (w 0x1400f801301a6 0x34c19d80270026 0x15341218b8c803f 0x2442c5402d8bb2)))))))) (q (q (q (q (q (q (q (w 0x134400f40778b12 0x7c0098762803f 0x7e1b8886e8027 0x5fa048cbdd0c95) (w 0x2fe3ae85d9168a 0x154a069c5d916d5 0x317206cc5d903f2 0x34c5a883350732)) (q (w 0x1f8c64a85c70f8a 0x5fe3ef8b271526 0x233c44e885f017d 0x5fa05fc6970d26) (w 0x30f20bfc5d913a2 0x196c47086bf0612 0x1f940bf84e709da 0x2fc233847708fa))) (q (q (w 0x1f840e587db16b6 0x1ecc3ae810908ba 0x5fe26887d8817f 0x2fe009879f017e) (w 0x7e62ec8a8f0f55 0x1f1454f80d316a1 0xd0c3f143fb8b8e 0x13440fc852f07f6)) (q (w 0x130a0fcc013017e 0x7c5a843fb8852 0x214c50c401f8fbe 0x104400f8aa508ee) (w 0x1f142688a9f0fb2 0x7e427587e30b8e 0x2fc3ae87b30fb6 0x7e009879f168a)))) (q (q (q (w 0x2862016c02d0ba5 0x13443ec879f168a 0x11f420888530eba 0x1f943d984d10fb2) (w 0x7e009801f0fb6 0x268205fc42b0cd9 0x276448c877d045a 0x94c54d8b51065a)) (q (w 0x1f8c2ec85c70f8a 0x7e6009801f09da 0x4c19887df05d5 0x10444694253803e) (w 0x3622afc0f705d7 0x18dc44e8263042a 0x16242c8885081b3 0x1b9c34984630852))) (q (q (w 0x157c18281c701b2 0x11f43f083a108ba 0xe8422e82ea81b3 0x104459942eb8fc2) (w 0x142c35e889f0abf 0xbac07b8305038e 0x1f841d080d909ce 0x217c4ff40d988fa)) (q (w 0x25042d942eb8742 0xb427382eb0dce 0x11f43f0833b0aba 0x15ee25c835a85d7) (w 0xadc6168223123e 0xca45a882eb0f8a 0x176406c8309065a 0x94c5a287e50fb6))))) (q (q (q (q (w 0x4c3cf801f03f2 0x3d206cc01302fe 0x4dc5fa891904b6 0x444015839b192a) (w 0x12bc19884930942 0x282412a8b568057 0xcc462985d913a2 0x156c16d85d281eb)) (q (w 0xf84533812f16a2 0xc14180852f15fa 0xcc462985d90a36 0x2a5c5338b50825f) (w 0x77412a850d07b6 0xebc2ec80f5025e 0x314c25787df0056 0x36401e80130662))) (q (q (w 0x22f4516402b803e 0x3dc0c38613150e 0x246454d877d17ea 0x1f7c62985c70f8a) (w 0x11f43f180d9003e 0x1f6c01587e50fb2 0x4c3cf8b450eba 0xf62e387c48057)) (q (w 0xcb41948b511536 0x4c3f1801f0056 0x1574016402b89a2 0x13ac4c18b5101a6) (w 0x17646298bf7005b 0xac275801f0026 0xcb401640d381b2 0xac009801f01a6)))) (q (q (q (w 0x302a009c4d101b2 0x2f4c3ea401f8482 0x13942e9402b8fa2 0xb9c2c5402d91be) (w 0x4424740d385b6 0x4445448bc881b3 0x4be1ea84c281eb 0x6920fcc0970eb5)) (q (w 0xc0c1808a3b0216 0x94e1f081b28483 0x7742978c0d0ead 0x96e65c8c8e84ab) (w 0x5fa173c48d0fa9 0x5fa175c619191e 0xbac3558bb508fe 0x95c009875d0e52))) (q (q (w 0x14843f0417f89a6 0xb9e173872685d7 0x12c2247c45911e5 0x30344708ad30a62) (w 0x96e23f825a8927 0x1c5a250c0971671 0x25c57244af8826 0x296c01c8b0e89cb)) (q (w 0xd740bc450d8de2 0x18a611685528beb 0x18b6007800b17a1 0x11bc23a83c30965) (w 0x1a662cb8a1e8c83 0x1a9e4a58bc10b51 0x104426d85050d3d 0xaae08582aa8d8b)))))) (q (q (q (q (q (w 0x148420d82850add 0x27d40e787568d97 0x1b9e1428aa6839f 0x97a3a5c20b0a2d) (w 0x13445eb475790f6 0x1e7612b881e8f13 0x2b0a3d3c4cd1885 0xbb44b147ab8ac2)) (q (w 0x143e1b9850e8fdb 0x324a213c4ff084d 0x176449e48018bb2 0x20e606f883890ab) (w 0x260242ec56317fd 0x176457a485f8aca 0x14ae279852a90d3 0x31b22acc4f50ab1))) (q (q (w 0xcbc1df486f8316 0x9561978254877f 0xefa43dc56317bd 0x6ec12a43bf8376) (w 0xa462ad829084ab 0x1302454c4131665 0x6a41ad48b180d2 0x91e1238c0a919b)) (q (w 0x1da246fc521154d 0x2dcc2d448f38742 0x1c2a47ec5d11296 0x24f638b89218b8e) (w 0x1cdc4a0c5c70e4d 0x253e07e89cc9297 0x137a4a8c89d1665 0x14543e8496394d2)))) (q (q (q (w 0x260620a8b328a2b 0x2d5a305c60b0fcd 0x2c0078011034a 0x7542b188ee932f) (w 0x267615a81a891df 0x1f263e4847d0f95 0x15324f8c0871065 0x87c137454d8ac6)) (q (w 0x2844b889e893e7 0x6ec46249f5886e 0x27de0a28b2c918b 0x239a504cb9b0eb5) (w 0x1f4250fcb090b8e 0x28b640a8a2b8b8e 0x1c0251dcc3b0f95 0x237e3b6876311be))) (q (q (w 0x206452bc5c70fa9 0x11f462587c8950f 0x1f52544ca3b150e 0x86c6054aa78f92) (w 0x2b0e1f084bc957f 0x2644714ad3886e 0x2ba608988ea91c7 0x1c84576c3230f31)) (q (w 0x1c8257ac6ad0efa 0x2f257bc77d0646 0x16d20bac0c102ea 0x19a441f886d05d6) (w 0xbae26d86ab0d46 0x2c3e15b89891321 0x2c9615a81131315 0x42c48c88c90471))))) (q (q (q (q (w 0x8e64c482389193 0x26261ab837108ad 0x1df259bc2271711 0x96c3ec4b3b9506) (w 0x1ca43ae8b3b0226 0x1b143ec4b41800a 0x2c3c3f18b3b164a 0x12343f085211682)) (q (w 0x42c59d46c58e52 0xf542aa897a9677 0x1df411684e50cfa 0x2c3c46487e10a42) (w 0x8b6002875d1676 0x13641f781630995 0x17ec44b8185014e 0x1b2c36986d10c32))) (q (q (w 0x207c38680850836 0x58e3ee87d7000a 0x8864c4822108ad 0x11c024818b01e9) (w 0x58c2198221065a 0x444237877d02b2 0x120c24487d91192 0x1d74116847708fa)) (q (w 0x12636287e10fbe 0x1e6437383230df9 0xc8c17540f58a42 0x3d607a873510b6) (w 0x25c2d6882d030d 0x17520b1c2830822 0x3844a9422d8aaa 0xce410680c088af)))) (q (q (q (w 0x115c17f8195186a 0x97426d81c70812 0x199c0408849112e 0x3d41c089310cbe) (w 0x88c10a835d06e6 0xad41ad8c0306aa 0xa0c2698a8315ea 0x2bd207ac0050092)) (q (w 0x1407a815902ae 0x12340b1871c81eb 0x23e42d6416381ee 0x1c742088097080a) (w 0x11cc1ce848d0506 0x58c23b84d3078e 0x3d6024800501ea 0xd6c1aa82151631))) (q (q (w 0xd5415a81a682c7 0xd74277445786ae 0x1241418a8308ae 0x1b160ac84ef800a) (w 0x329426b844b0ce9 0x20fc32f869f10a2 0x184c41684170832 0x23b2365c18313ba)) (q (w 0x1aa435886cb01ee 0x1ab434e819b0cba 0x4fc362815702aa 0x66e002804909de) (w 0x2c8a277c11112f9 0xcb432f82ff1092 0xdc410a8c0b0702 0xd6c60187f906ba))))))) (q (q (q (q (q (q (w 0x23b415a8b2508ae 0x124141896f09de 0x66c23e80f5000a 0x13bc0ab88ec8093) (w 0x66c23e804902b2 0x20dc1c0404981ea 0x66e304856e81eb 0x143217fc5c70fc5)) (q (w 0x14362378473086e 0x9c394811111d5 0x1a7623b847d091a 0x171c262843b0fc5) (w 0x1a745a28ae507aa 0x1243be87c5000a 0x10440cd44c592de 0x4ca34ec5210506))) (q (q (w 0x1a7400246b18316 0x6dc60f8a1e8d8b 0x9c57481b3036a 0x6de362847708fa) (w 0x2054362c43b097d 0x6dc3e886ad0b8e 0x6de262896f0092 0x22c32780f90649)) (q (w 0x18640d8861b030a 0x1aac168827f04f6 0x2884175819b13ba 0x1f743eb841109b6) (w 0x6c63f085210ef6 0x12340138a7d0e51 0x1d740d8847708fa 0x1417685c70fc6)))) (q (q (q (w 0x9a0d8c7c5027e 0x9ee23b847d08de 0x14024869d0361 0x25c0c2427f836e) (w 0xb461c0865f105a 0x4fc13f87691212 0x1240d881530506 0x252a13fc1b7000a)) (q (w 0x9c286811115a6 0x9fc23b847d091a 0xf54272427f8092 0x1a743568ae10ed2) (w 0x13bc39042eb800a 0x10dc0a5432581ba 0x9c192827b01ca 0x9fc175847d091a))) (q (q (w 0x12602481b70362 0x26820a5c6b30bad 0x1220d8c5630456 0xad41ad404990ee) (w 0x158c47141b78452 0x17a453a89ee84f7 0x23c1d08b91144e 0x197c33388f9112e)) (q (w 0x58c07a8381039a 0x1fcc3cb87af0506 0x1b1c06287ff102e 0xd740db835b042a) (w 0x25bc3638457056a 0x2a1a07ac0490fca 0x25bc36380f50d8a 0x247454340f58092))))) (q (q (q (q (w 0x6dc59241cd9506 0x9fc60f8a8684ff 0x12407a81cd0d8e 0x55c0ac86c681eb) (w 0xc9a0e6c0f50092 0xa0c04b8b33113e 0x142c415838084ff 0x9bc27381c704ea)) (q (w 0x1ebc2b18bef04e6 0x10441d083a704fe 0x20443cb82ed0ffe 0x1d441b18863102e) (w 0x19403581530eda 0xb420a9c7e500da 0x21dc3d7427f8506 0x1d441b187e504fe))) (q (q (w 0x54c363814f0eda 0x4fc0e687d5150e 0x12602487e501ea 0x233207ac2b50471) (w 0x2ea0a9c1b70452 0x2aec22b41cd8102 0x9fe16f8ade8473 0x39607180e50b1d)) (q (w 0xe6a168c2ff0f89 0x10bc05f42eb88a2 0xbfe576871c817f 0x9c41398207157d) (w 0xc9e0aa817c864b 0x2582217c1590981 0x2c021fac39707ea 0xf7421744578226)))) (q (q (q (w 0xec61e283b087bb 0xf1643682831155 0x15aa217c43912a5 0x155437a44c58506) (w 0x14363f685fc89cf 0x26144b884370141 0x1fa2fec4911172 0x2ec060824b8496)) (q (w 0x193e48d8c6e8c37 0x25ea356c3c108d9 0x1eca359c2910486 0xbc23946cb90ae) (w 0xc4425346e78066 0x1c9c385828b01f6 0x129e0c6818f0f8a 0x20c23d7c31715f1))) (q (q (w 0x28ca3f6cc3101f6 0x21ca415c413114a 0x22dc0c148378752 0x216608a885890b7) (w 0x2732452c28306f9 0xe0a455c3631486 0x8543ab48c9957a 0xac410d8458919b)) (q (w 0x320210dc35706aa 0xd4a475c56503b2 0x54443a814d034e 0x9d41ae8b4a829b) (w 0xc4c4c7415186fe 0x2476598825e9213 0x25be14181f904bd 0x243a45bc8b71919)))))) (q (q (q (q (q (w 0x198a4bec0870516 0x148448446018c02 0x22431d49098cc6 0x2626386879d082a) (w 0xe0a4c7c0fb116d 0x72c4c7415182a2 0x13e103804e9343 0x2f82247cbcd091d)) (q (w 0xa824e6ca8500d6 0xd7444742a186ba 0x290e1b88c2c93df 0x9d404081c704d9) (w 0x19341c1818705ea 0x69a53ac6690c32 0x44e1838a130226 0x28945e78b5f0605))) (q (q (w 0x7545b08304944b 0x3a512c5d9144a 0x1b7a213c4270e0e 0x109c0ea876f0416) (w 0xbc13944278bb2 0x1c1e15a82fd0352 0x1253ec02f17d9 0x9bc0024325864a)) (q (w 0x305428687589577 0x11a645f84688a1b 0x1fea55fc03103d9 0x2b4e3b087b71836) (w 0x186456fc087030d 0x21c145888e95eb 0xcde17183369603 0xc2413a885f0009)))) (q (q (q (w 0x2c661c08c2f06fe 0x2e2591cbaf06fd 0x25c2024b3b832a 0x56457d82689683) (w 0x24045a14afb844e 0x2d8e58985349697 0x6125b2cc7d0705 0x134422b4b73828a)) (q (w 0x2dd610388c488af 0x462372c6e5030d 0x32325c4c007001a 0x7c412e4b8d9972) (w 0x1134063866c9727 0x21b4300811e889b 0x8ec00c81fa8c03 0x2a40c280cb00a2))) (q (q (w 0xb3c0428187014e 0x940f88b068033 0x98412f80cb00b2 0x18644678187030a) (w 0x1642f440a9859e 0x98412f80cb004a 0x20b44248c8d030a 0x7f42954025812e)) (q (w 0x7ee5c98c5e8197 0x19a41c180a90701 0x47c06381828153 0x233c09640c781f2) (w 0xc4c3e040f98cd2 0x7f619488e6825b 0x8ee2b1822912b1 0x61a167c081000a))))) (q (q (q (q (w 0x25144bf452b8c32 0x184c416883f0cbe 0x197c525466d8646 0x2516309882d107e) (w 0xe024acc47110d9 0x197c13083830f4a 0x1d5c30a882d0c6e 0x1e961418097030a)) (q (w 0x112c16b841713f9 0x16cc26d84d70a4e 0x199c41f88970b6a 0xc8c43686010cc6) (w 0x156c35985d285af 0x12f426084330736 0x2012300c80f09a2 0x1ace204841109ba))) (q (q (w 0x25ec10a8a5d0ead 0x19ba4fec55507aa 0x9412f8185068e 0x1b4c36488cf0c32) (w 0x1e4c3f889fd0ada 0x104450e43478806 0x27ac1ae822c93fb 0x1a94334891b0702)) (q (w 0x104414184db0d56 0x165432182a6845b 0x190e2e48784854f 0x206250ec2290fa5) (w 0x11dc347847d192a 0x1c1c182468f900a 0x158c11481d50602 0x239c5e78b789497)))) (q (q (q (w 0x223c3b54a5d901e 0x1f8c040835d01ee 0x292c13a86c30c4a 0x297447781d516c2) (w 0x8a42ec880f144a 0x217c5dd46259536 0x155417185a50cfa 0xdd434785d30ba2)) (q (w 0x19b40c348ef900a 0x20439b881901fa 0x2314138832d065e 0x1f8c47788e703aa) (w 0x13443fe85d90e46 0x23be312876b099a 0x9c418480811645 0x292e2ec81d5118a))) (q (q (w 0xaac1d089cf0e6d 0x215442f86af102a 0x272c38b88e3152a 0x242c52588e70d1e) (w 0x13443fe85d90fc6 0x1d3c0a284cd100a 0x18943b587d311de 0x15340f184ec90ab)) (q (w 0x215410f855d04d6 0x18242b648558bb2 0x1a3c4aa85550822 0x9d45ba81eb11ce) (w 0x13343fe880510aa 0x1b0a304c62509a2 0x230c232462583c2 0xad406e835a90ab))))))))) (q (q (q (q (q (q (q (q (w 0x23be15a830311c7 0x2f3c135821704e5 0x85e2b1822705fa 0x100a0dbc157036d) (w 0x16445464a4b8d06 0x2a36197830294bb 0xc0a583c17f0fb5 0x53449b4b238652)) (q (w 0x17640f38a02829b 0x280e2348188926f 0x176404080970649 0x9c54f863e864b) (w 0x100448089f896f3 0x12f425f83d5027e 0x3c0058bbc9727 0xcd41998c0a9733))) (q (q (w 0xafe15f84ec9737 0x1b2a5dec3cd0b7d 0x63c26f46cb957a 0x234e5ad88d29783) (w 0x16f257acaf50d15 0x4fc3434bc78c6a 0x2f2e25e84bf07aa 0x1d225e8c13f0ea9)) (q (w 0x2f5e3ed87cb0dde 0x16945eecb5f0b81 0xcbc0ea886897bf 0x120407e846497db) (w 0x2fc6145856c97df 0x14dc0338a710a2d 0x87c64340678bb2 0xdfc41e89b28a2f)))) (q (q (q (w 0x2b0241ec6690c32 0x3f456f4bf7827e 0xe745b8471b8e36 0x31442b1826a97ff) (w 0xb6c004800d013a 0x4fc013835706b6 0x197c4168761030a 0x301e04087d90702)) (q (w 0x170a60bc55511e1 0xd5a3d4c3050f52 0x43444a4c1986ba 0x55401348958086) (w 0x20ee41d81849837 0x21ba1b5c36f06d5 0x1521b7c7f9099a 0x8a41374c2382aa))) (q (q (w 0x4c62885d900aa 0x5da615c1bb06de 0x2b9c44940ab8156 0x224c07580550316) (w 0x4c61580990136 0x8dc1b4417786de 0x20b432f837f0596 0x3dc0c389b9121e)) (q (w 0x1fdc09e81350612 0x57419d87b70f06 0x1d8402a87d903de 0x1a45ed4ae78102) (w 0x3ac0bb80550366 0x5de0c5804715ce 0x30ae06183d31911 0x32340c281010df5))))) (q (q (q (q (w 0x16b4424825f105a 0x1ffc61584090506 0x4ec19a8207041e 0x26c01780330f46) (w 0x2b9c0778177002a 0x1edc3fc87e70f06 0x1fd40c5815d0676 0x1543ec804706de)) (q (w 0x4aa0bbc0810ec2 0x1f9c3c187f70152 0x11dc3ec836f0fea 0x26c3d182830df7) (w 0x136a573c0810fb2 0x1a7c2da83830ace 0x184c416883f0cbe 0x17d62fa837e8acf))) (q (q (w 0x62c02f89870365 0x1d840bb8ae700aa 0x26461787a2930f 0x1aac1ae81b30cd2) (w 0x2ac26d817b01d6 0x62c4c380c30812 0x1f64023836f0fea 0x5dc57384771846)) (q (w 0x1bec3d140ab8ec2 0x5dc0558275051e 0x1fd2055c7610102 0x2a20bbc36f176a) (w 0x5dc355817b812e 0x1f643f387830fee 0xa3c3d182750ec2 0x21b42e188d482ef)))) (q (q (q (w 0xc2428f86fb8fb2 0x1f64141886d0ade 0xec0928212930f 0x6cc1e583c103ae) (w 0x2b9e07780eb0736 0x8416a8577019d 0x213c17982f500a6 0xdfc3ff89dd030e)) (q (w 0x4d4184833501ee 0x261c0028ae7027a 0xcec3db87f90fce 0x1aac32686190cd2) (w 0x102426d86a51236 0x17d216ac0550fb2 0x2a4c1cd88d501de 0x1aac33482d50792))) (q (q (w 0x102403a807b09b6 0x1fe40bb80c10172 0x11c1b787f50316 0x2ac3b08c230fb2) (w 0xbd4010860682ef 0x22b40c3818305e6 0x3dc2fa865f105a 0x1e0c09e81350612)) (q (w 0x57419d87b70fce 0x1543ec80470316 0x5dc23b87611846 0xe6c1e0803a8043) (w 0x2e403a807b0366 0x62c09282070402 0x49607580ef008e 0x2e4109807b1251)))))) (q (q (q (q (q (w 0x197c4168c8c85ab 0xa3c10587a30df6 0x3dc08d803505aa 0x62c3fc81250276) (w 0x11dc0558761008e 0x8407580ef02ee 0xe6c01b83d28237 0x1d403d813b0366)) (q (w 0x30405d82070416 0x8407780eb0236 0x1fe4055817708ee 0x5e2010c0470316) (w 0x306c02a802106d6 0x1e431f40758316 0x841b5807501da 0x860c58c1b00aa))) (q (q (w 0x12c203ac2e10d81 0xcdc2e140798026 0x25c562407b8b7a 0x146a055c28310da) (w 0x9cc1058081146a 0x3be0ec85650dda 0x34c1aa84b70b1d 0x143416b411b8562)) (q (w 0x1fd400983c70e5a 0x1e8c3ff87e70fee 0xd0c2b887d9099a 0x9345ea41259502) (w 0x1d2c376413b84a2 0x23d409d863f03b2 0x158408d81250452 0x46e02a84eb1502)))) (q (q (q (w 0x14842f7841b035d 0xa2c3ec87ff11aa 0x2afc13541258fb2 0x12e410d417784de) (w 0x17643fc82490c42 0x12dc2c641af80aa 0x8a415889c71582 0x6bc31f421b80aa)) (q (w 0x82c6068124835f 0x314438881af16c2 0x8a42ec87fb0436 0x542092c0550236) (w 0x1f6446a87ff1212 0x71c3fd87b70d32 0x4940bb826b0402 0x46c2ec80550452))) (q (q (w 0x49662d87a28237 0x2b4c0c281430779 0x1edc3f387830ec2 0x843a383670bc6) (w 0xc2c31c872d0be2 0x98447b8311061e 0x1fdc3ec8283078a 0x1edc0e585010f06)) (q (w 0x62010c1250f46 0x1f641e288f7082a 0x1f9c3c187f70ec2 0x98431c85f10bf2) (w 0x72c0108711050a 0x6609287a30f6e 0x1cb42868311121d 0xb02010c7610f6e))))) (q (q (q (q (w 0x64323412581ce 0x4c04b80208033 0x6426687610f46 0x663d187d90506) (w 0x643fe811b10ed 0x8a42b181508043 0x156c1ed88f082a3 0x153415f888c835f)) (q (w 0x17045ef8aa28437 0x8a40d78a930436 0xc242b880190ff2 0x1edc188872d11aa) (w 0x8601080550fb2 0x248a128c51f18dd 0xac645682f10452 0x1f64010865f02a1))) (q (q (w 0x1b0a15fc0550032 0x1d840ff81850102 0x18fc560813f17f6 0x158c1b8836d0532) (w 0x22b415882f10452 0x643db82bf105a 0x1d82010c02100aa 0x13340c842b1830a)) (q (w 0x16442aa84f6857f 0x61436a8bf685ab 0x197c4168761180e 0x3034550835d0702) (w 0x2a7c5bc82070416 0x1b0c04087d91536 0x154114826b04ea 0x642b18021038e)))) (q (q (q (w 0xd7460386d485af 0x8a413582750d86 0x158c01081c700aa 0x21ec14b43378032) (w 0x19444981bb037e 0x1b0c56d8aef1542 0x71c02a822904d6 0xd5600c85630042)) (q (w 0x2b02158c13f0561 0x2041aa82b1066e 0x20b401081c70d86 0xb5c46a81510cbe) (w 0x8602a80190fb2 0x158c010811b0bb5 0x271c2e740198032 0x2a4c2e2402186da))) (q (q (w 0x46e2e387c080ab 0xac623c847b0ced 0xb5e3e1893f0f7d 0x118c222857514f1) (w 0x11fc26d43378d1a 0xdae2e387b086ab 0x118c1c6842d1515 0x1a7c47c88c3019a)) (q (w 0x24aa1b7c3a109b6 0x7dc00b823705a6 0x4841c180c7023e 0x17dc35241f7830e) (w 0x17f211bc0a709b6 0x7dc1bf42d3892e 0xf06240883283ef 0x1b7c1398099052d))))))) (q (q (q (q (q (q (w 0x13de418837e885b 0xbf413980650e0d 0x1f5418987c48b8b 0x976141825c8b9f) (w 0x24c22fac1450e9d 0xe022fcc7570682 0x14c450f45fd975e 0x61419f8cc88c0f)) (q (w 0x15b22fcc2830bf2 0x249c3f146479496 0x11409c46998f5a 0x1f4c43b86988d83) (w 0x23ec26d46998ed6 0x1bee33689b28dbf 0x213a383c9bd0841 0x1d2e4a582e70646))) (q (q (w 0x136c2d380f1020d 0x24f4002828f143e 0x1b440438097112e 0xf54208856d0c8e) (w 0x15742aa8275097a 0x174c5048a4501e3 0x115438384dc820f 0xe5c0838a3b0ba2)) (q (w 0x1b462ad85d2820f 0x9b23abc7cf0736 0x12136c09b03ae 0x272c49e826d09ca) (w 0x28ec3b88a091512 0x229c1ea85430a76 0x12f450f89bd027e 0x168c2d38455097e)))) (q (q (q (w 0x174c2e8855d08a6 0x1a642e38757020e 0xe8443087d0820f 0x28ec20888d1073a) (w 0x14ec4d58c6b1512 0x10cc4de83d50a7e 0x12fc260842908a2 0xfc06144e58f9e)) (q (w 0x3c44e58421127a 0x252a078c39709a6 0x27146358a870df6 0x3c451d897112ee) (w 0x1f3c25d845b08ee 0x2824453813f072e 0x10c09a40f189ca 0x28e44d8894b01ee))) (q (q (w 0x137c4d58c6b1512 0x12f421484510866 0x5b40b88a0901e2 0x139409f88a702de) (w 0x3c628788910b96 0x2b92229c4530b99 0x24f401f8421039a 0xfe26983971396)) (q (w 0xfc23b87711511 0xfe25e83d509a6 0x114c01f89631475 0x229c0b681711412) (w 0x3c4446850f027e 0x12fa01fc3970f9e 0x41c078803f08a6 0x4ca01fc6990b8e))))) (q (q (q (q (w 0x252c108820f021e 0x13b43f683ad16e2 0x284c0eb89d10f62 0x2824161822f0ac6) (w 0x5bc0b6896112f6 0xf6c09f88a7029e 0xfc1cd855b134a 0xdd41bb88910a1e)) (q (w 0x171c3e7810706ba 0x1f343d2403f8d32 0x21dc00240f18eee 0x4ce50480f1020f) (w 0x4ca09ac1351295 0x1fb44a54133827e 0x57409941cd8f62 0x4ce34c85c71122))) (q (q (w 0x732161c7ed0f61 0x2421e88371426 0x7361c983910f9e 0x1ec41e487ed0269) (w 0x1a1c0408c9102ea 0x2bc4025828f0822 0x7340d980e101b6 0x161c07880050ac6)) (q (w 0xe4c1c8815d0b9a 0xf5425f850f06ba 0x265451d81330982 0x1a642e38891007e) (w 0x4d664882c28097 0x1ec40ea832f0609 0x2a4c64d41758fda 0x3840ba894b009a)))) (q (q (q (w 0x3c400281cd0366 0x5cc2e68a630b0e 0xe443e7815d0096 0x22441ae803f0726) (w 0x171c09984bf0a1e 0x36c09c404b8d32 0xcd4444843d01c2 0xe4c1c8804d1526)) (q (w 0x31340c3404d8a62 0x197c4a6882d0546 0x171c61880fb0622 0x3146268ae481b7) (w 0x12a424e8a3b087a 0x36c3d8876f08ee 0x298c298804d1296 0x171c3bb87c70f9e))) (q (q (w 0x226426d40f18726 0x2a1c4a582e7188a 0x1de441b843c82e7 0x5d61c983910f9e) (w 0xfc0ae80f10095 0x12fc287889106ba 0x171c09984c107aa 0x1d2a025ca090d32)) (q (w 0x5e403e818b0822 0x2a1a078ca8702fa 0x12c2e941338e96 0x24f407b86b08097) (w 0x4e20e6c9cb13ba 0xb0e23b8a89021e 0xb0c20880450399 0x3c409f88a7008a)))))) (q (q (q (q (q (w 0x1161c88a0909a6 0x1f12078c18d1329 0x1c8c0788a3b008a 0x172c2c886990b8e) (w 0x16a417482e30096 0x4ca022c03f0726 0x1a642e387c50822 0x3122099c0450b22)) (q (w 0x5f41918383027e 0x24f403e87c50516 0x4cc51d8995031e 0xba450480451296) (w 0x1c8c1c88a870b52 0x1a642e3803f0726 0x1ec2022c04b0b96 0x25dc3b78a09094e))) (q (q (w 0x14c41c887cf132a 0x228c14e82f280fb 0x60c3f6861306d2 0x1de2099c0fb0b8e) (w 0x130421c854304da 0x158c099813f097e 0x2d941418287000a 0xc2410387c50332)) (q (w 0x1ddc3e6815d0b86 0x171c3b787b103de 0xe8450287d08333 0x25841d3853f0a76) (w 0x14c40cc81cd98d6 0x1f451d84111296 0xe4c39185a5143e 0x12c01f85cb008a)))) (q (q (q (w 0x14520ccc6990b8e 0xe9c29f853b0742 0x12741e18c6b12c2 0x14c42088199053b) (w 0x169450f807d1476 0x12c02283930e46 0x252c34c85c7007e 0x5e421c80f28333)) (q (w 0xa1c099813f097e 0x170c18487c516ca 0x7bc3bb87cd02ba 0x7342e3876f0f62) (w 0x171c2088723143e 0x14c40cc829d1296 0x287c03e8a3b0822 0x1141c987230b4a))) (q (q (w 0x171c025803f0b96 0x4ce504894b0d32 0x31ac50483a11725 0x1dbc54c87d10f62) (w 0x1345498335154a 0x1f451d84110266 0x1142d28a1f0a62 0xfc39183910f9e)) (q (w 0x1744022c6990b8e 0x4ce1c8883680fb 0xa1c189830b0195 0x289c4f0838106fe) (w 0x20b448d889d0cbe 0x25844fc83d50c2a 0x22543d8813318d6 0x4fc453816f02da))))) (q (q (q (q (w 0xed41c987770f9e 0x3c451d850f06ba 0x14643e840cb9122 0x275428f8521073a) (w 0x5d20b6c4110cfa 0x140b68a890872 0x14fc29d8a871956 0x12fc260804d07aa)) (q (w 0x143c0788a3b0196 0x1f3c03e835d1122 0x171c0258555007e 0xfa4265404d8d32) (w 0xb9c53d81730b26 0x20fc2e387c70f9a 0x2a1c191837f0cc6 0xa2c58e407d9296))) (q (q (w 0x63c24b893d09ba 0x246c03e8a3b132a 0x2a1c191837f0cca 0x252c1da815d1352) (w 0x26cc06d87b080fb 0x197c002882d1922 0x223c1c0808103f2 0x32e2e387770f8e)) (q (w 0x1f1c0408c4d0269 0x1dbc3d840db8eee 0x1194618853108ee 0x19b445e865f150e) (w 0x36c0c38613105a 0x229c06284bf0852 0xa0c002826d0366 0x2c0449e80cb04ea)))) (q (q (q (w 0x258460985430a76 0x2244287807d18d6 0xfc1c9815d06ba 0x1a642e3804b0aaa) (w 0x1744026894b008a 0x1aaa01fca09008a 0x25c1418b910152 0x12e1888b3e808b)) (q (w 0xd1a026c3d5182d 0x1e4c04b80a90d16 0x54203ec80d0fe2 0x43427740cb905e) (w 0x3c65dd856e81b7 0x2b609c80ad026d 0x58c1a9813f1199 0x4de20683d8826b))) (q (q (w 0x4d409f835d19a9 0x261209ac28302c6 0x25fa09cc4a50956 0x15fc37b415d87e2) (w 0x1741ec41638aee 0x309420680ab0cfe 0x4dc612405d804a 0x16942ad8054826f)) (q (w 0x2d0202ac333173e 0xe0c32f88f900ba 0x11a450c405d8506 0x319c08c416d8212) (w 0x158c5bd416f8932 0x2f9c17e86c282e7 0x5e20bac2fb133a 0x2ec125837302aa)))))))) (q (q (q (q (q (q (w 0x2d41b983268177 0x1cba05ac0bb032a 0x200c3b187f51672 0x84c05a82928177) (w 0xf345f4839117ce 0x2d45b5800a816b 0xadc1e68b7109da 0x176401b802905fa)) (q (w 0x3cc17d8175122e 0xad44ce810d0726 0x13b45b540b58552 0x170c298852d0016) (w 0x245c2ec82b7016a 0x1334154899d05f6 0x3ce3ce891c816b 0xe620cccb350e01))) (q (q (w 0x274405d839b08ee 0x8b205dc763012e 0xe6c1cc85a308ee 0x176405d817f13a2) (w 0x133405a8175000a 0x13b417d810d122e 0x2d615b899d022a 0x2dc42978a9b1799)) (q (w 0xaa42ec80b50a3a 0x2d64ce803705fa 0x173205dc47f0df9 0x12fc260895b0a76) (w 0x174c14f85d082eb 0xadc2ed8175069a 0x267405a8115056a 0x1e440c78a06816b)))) (q (q (q (w 0x29b4549811882eb 0x56426888b082ff 0xf740bf41cd816a 0x92422c820b0b86) (w 0x134411c81cd15f6 0x1c15482b502b2 0x46417d8917016a 0x1415a80b5000e)) (q (w 0x1c0ac8238839b 0x12fa109c005016a 0xd3411382730bb2 0xff211cc2fd016a) (w 0x172c11c806900be 0x16fc212817f12b6 0xadc105828f0b86 0x7340888007056a))) (q (q (w 0xbec48b834d0442 0x17e0028213016a 0x17c5f688b104d1 0xbf4109834d0442) (w 0x2d411382fb122e 0x109c25f405f800a 0x245c05a834d06e2 0x444633895b000a)) (q (w 0x17c25682b7056a 0x17e10982fb039a 0x44600386d102fd 0x5fe00984d10231) (w 0x2a6c2ad8c8508b1 0x17042d185c30ba6 0x2d448b82a90222 0x2a0a088c2fb056a))))) (q (q (q (q (w 0x17c12b800702fe 0x25ea02fc2b5016a 0x128c10441cd87be 0x5be0b785c08413) (w 0x170c29881cd0735 0x8240b785cb17d6 0xd2c1a6805f0442 0xad415b89170222)) (q (w 0x17e05a800705f6 0x2d664689011849 0x2ee2088c0970ed1 0x4fc60c416f8822) (w 0x826114854c839b 0x302a109c2ad1645 0x119a113c201124a 0x92e23f823981fe))) (q (q (w 0x2642136c05f0609 0x239214ec039006e 0x264c1218227179a 0x89e1708201056e) (w 0xa7e5f08839034d 0x238c07085451369 0xc1c1138a848587 0x2c3a113c2b70606)) (q (w 0x89c07285630a22 0xadc00482c3060e 0xb9e2e585508587 0x1d743948a390fb1) (w 0xbee421886c85d3 0x1aba17ec1bf16cd 0x11f4428430782b2 0xd1e2e58352864f)))) (q (q (q (w 0xc1a1a5c0970269 0x2c54436430782ae 0xda62d185d0869b 0x12fa136c26d0601) (w 0x9d444743dd8866 0xfc62668bb087bf 0xff61cd8a6d10b1 0x10960ed832f04d9)) (q (w 0xe6c41b80411675 0x109e37387710866 0x114e145878b1465 0xa7a0bfc4cd02fd) (w 0x13f4123429f939a 0x1ddc3e385e0848f 0xd04029801702be 0x61c0638121023e))) (q (q (w 0x19a430c860506fe 0x3f44d884650d2e 0x167421a858c802f 0xf2c25584dc82bf) (w 0x1440f88f688b7 0x128e2688ae8892f 0x2d72252c4d110c5 0x134421744a78ac2)) (q (w 0xaae19482aa885f 0x115a254c0091649 0x133427044578012 0x13962b28ae28957) (w 0x82207ac00901e9 0xf6c148413b8276 0x138e26784e28523 0x1521a8c3510b89)))))) (q (q (q (q (q (w 0x12b409c40558386 0x2fe1c480be8273 0x114a256c3930e0d 0x133447e4453882a) (w 0x13f626789f489df 0x143e114856304dd 0x4ca288c5ab0091 0x13441ee4133872a)) (q (w 0xf761958572872b 0x12b2169c49905a5 0x14c50c44ad872e 0x25c00245158bc2) (w 0x113c06482a68a33 0x196408f82f3059a 0x181424080ff062e 0x230c37086970c9a))) (q (q (w 0x113e33a86da854f 0x151632f847710a9 0x61a00bc481002d 0x251c3ac45519696) (w 0x15fe13a8c728ae7 0x20404b89f30009 0x169e13f84588b0f 0x16a639383230fa9)) (q (w 0x1396272820b0dd9 0x28022d5c21f02ed 0x3404e45c583fe 0xb2406746998012) (w 0x201c41a8ab4819f 0x15ce2b9876c8593 0x21322e7c5cf0f61 0x8cc39446b18646)))) (q (q (q (w 0x1b463ed87e10fca 0x1da417fc2ff0ed9 0x100c5a18bb88dcf 0x161c146870a8def) (w 0x1bee2ec818715be 0x1c02383c28d04f5 0x176456b474b8516 0xa2c5b24757851e)) (q (w 0x1e2e04b87628f07 0x1c4a167c2cf030d 0x167c5d547a395be 0xaee15d8c648f4b) (w 0x154a3dbc3131299 0x2432123c54b048e 0xbda2a5c4050d72 0x183c10140918122))) (q (q (w 0x1da235cc3290556 0x1ec23e7c7bf0212 0x70450f411b8236 0x28220dec1c3037a) (w 0x28ec4a58411074e 0x7060de89771526 0x104450481091385 0x11dc0e089bf1476)) (q (w 0x23ac50f41c188ba 0x156c03c895514ce 0x15841c8839707b6 0xc5418e41c3899a) (w 0x193451182f70bce 0x1aac1a281470292 0x252c5da89dd171a 0x42420881c31526))))) (q (q (q (w 0x2a042668a091476 0xe741d083a3102a 0x11dc0de845d0382 0x7063e987930fe2) (w 0x127427683db0c01 0xc562688a8114da 0x12c44b086090025 0xe441cb89bf07b6)) (q (w 0x18240938a08863b 0x270a24ec7e30fa6 0x2a0451683a106de 0x25dc51d8411093a) (w 0x31ac0e087c1063a 0x6f43f88793062a 0x148c05f41c188ee 0x27ac04a808f07ce))) (q (q (w 0x2ccc5138a170a0a 0x2a0443b8a2d000a 0x171c3e6877708ee 0x230c47c84110382) (w 0x1f14352891b0d3e 0xde204ac1c10b8e 0x25540358243007e 0x156c4d2897b0ba6)) (w 0x6b87b6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1425454),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,123160269013145),(11,460550267830307604527801688089),(12,14362787926),(15,1026919682966642856),(16,129754922918058),(17,100957333674372041076719688),(18,124836680609126723541549087),(19,14362820694),(21,113648177664765879021682744),(22,846779546363904168),(30,12483190848),(31,1089993168097878154),(34,247617327702699892612557717535),(36,9150621010532305518689),(37,2398324453952106733582),(38,102816082141259),(39,1121529913314517161),(42,1121523863114915993),(46,21158637106238505477226527),(47,1121499123834839191),(48,8707655931444491026493),(49,111611974123661),(51,74961924229805188339589286),(53,133055806808250),(55,133605092581515),(57,4464630036426218209367),(58,136904768463029),(59,9003105606937009897652),(60,67708074123674889355853998),(61,9187523502580377649304),(62,599230078603330637483689238559),(65,8781668103664690380938),(69,122406174417886809864421391),(72,26297162157928486757777430),(74,874060932296973534847101050967),(79,11678122127),(80,15101214925),(84,8782530966338704686193726175043598),(85,292764765259120671),(86,65288783350142316842197135),(90,333304858486759446),(93,5608458770086332391440),(99,86448526675474818955157523),(101,1292635909137113144),(102,8376917447770183825685918350065698),(103,282270278373169389826809610246),(104,34457485285851971472023562),(105,133605830926517),(106,534854176828936409132123234440),(108,8412544060560386654376),(109,824242854582894678),(114,133605830647955),(119,12323465468970580385872),(120,111230326079604005322489904),(121,166035919855658),(122,8486344547653704138899),(124,130872972157190267312922638),(131,1818670),(136,126450682683407),(137,64986515114354248252702858),(141,133053390700598),(142,1121529912375025817),(145,6899906541266771706006),(146,1089987120515678387),(147,95661874176031),(148,11677474865),(149,28991823960),(150,8929043853335708835897),(151,14094123083),(152,486442092244508719),(153,999917328266371207),(154,6899883960038326525966),(155,100957481153740240270385162),(156,1089996469250498713),(157,124257364730029),(165,62476170255734852596618491993629532194),(166,1094478076094685318),(168,1441254696840339512),(169,6899906538516784431238),(174,7627032798534148470356282938957846),(175,16309199026),(177,4464630027627306311705),(179,1103507265045233832),(181,15101214874),(182,3210102802481504575502),(183,15033565265),(185,124258371461295),(186,9187505493132354756753),(187,71939572589096243238879400),(189,1072086299601892661888882589727),(191,1004398384549871750),(200,1026944424998019217),(204,1657403834689257502),(205,468427693466714160),(208,3209985700644520189978),(210,91819019944070),(211,94018043199622),(212,98416089710726),(213,124804368777350),(215,13758849199),(216,15168037003),(217,92918531571846),(218,95117554827398),(219,102816619552915),(222,16242221242),(224,1121529362686361714),(225,5050919224111974367616406688153786),(226,23757471843),(230,102815746203675),(231,599232499111769452597506064552),(232,10847144907794660253702),(233,10847144912192706764806),(244,71939609680754869359984774),(245,1450157),(246,1035927981128999046),(249,12212194982943049449538),(251,29233222134314316329596799643072931737703702249482),(252,102258474082319),(253,411078048925822023393198867443441444667426),(254,73146838206245638688153714),(257,828762946549137542),(260,129757540212911),(265,1094475326912929942),(267,564557181948514960797456326795),(268,1342104577746755594),(269,5050919225623316105066331657068714),(270,601694174053664785228046057536),(272,8412557571358463312011),(275,1094477526070411414),(278,1098931641298460719),(279,837765199746654346),(281,544992186270679065),(283,29319698112926089977380876),(284,12617969311017995788313),(285,102816082632846),(288,828762948696744074),(290,8560117965864955469854),(291,1071980969685581992),(293,12618009843414642122777),(296,202325776408593),(297,111611772813446),(298,1121523313292009641),(300,130845172359183),(301,436896995765116953),(302,1360122824748253222),(310,1121499123901980838),(315,113643491624268673533354039),(317,96768768483467),(318,73450766941771153106346118),(319,1482931),(328,124258572664987),(329,11879694480),(330,6789194545579405934697),(334,1094484123408851079),(335,8965964399369407094918),(336,6973549339143292837902),(338,282280554095039643588122443794),(339,103669853657478479611355161),(341,100617461899411),(344,123314123386405015691821122),(349,134156727574675),(350,837769598330101906),(351,125359426314385),(352,1089971177462849682),(353,1094506113641406611),(354,1612345298024849446),(356,113648177664786774172270688),(359,10552379876204001615894),(360,16241868864),(361,15101272279),(362,931042139757982528364947710013),(363,113648177664763678119362614),(366,9150548930945954291766),(371,1103506167077249194),(372,7895891059075063480346),(373,1026940026213728456),(380,589316285113278448538689577094),(381,4464634540573453647919),(382,1089973926376087722),(383,74959009090224561028718622),(387,1089973924563828850),(398,8929201530456065368178),(402,564568062428492469396113186831),(403,13872496542763082063959),(411,15054083459546891345990),(417,136905507004598),(419,1103512213384478890),(421,842270991215616031),(422,2398328961401300049958),(424,71937986173611153112129687),(426,1585320400987488281),(436,16711852220),(437,102266796138550),(439,2312449739784081361135498709712919),(455,14794739153262386675778),(458,14430150810),(460,136904634466517),(466,12027736550504451858438),(467,3579060207452397232153),(469,1008923974476701785),(472,128108541304966),(476,1026924631440031898),(478,117570471175457090184601610),(479,1121515066954801321),(480,4464503917490280275982),(482,292764765259087886),(483,1117015867252736089),(492,181424519471114),(494,1121522763334852776),(495,6530440169056389742606),(497,1121529913180627159),(504,15503990959),(506,1090001416851472589),(507,128108541313191),(509,13557252179),(510,616563056527160169971571941511),(511,8781690634857973473415),(519,28790497368),(526,1026944424327389329),(529,133605830877331),(530,1121499123834757255),(531,310374741519007643417970935558204359278727),(534,71937543402208839909818507),(535,14429937811),(536,1522279351851835410),(543,69521499733015900289843230),(547,23624097889),(550,16617236399593237087901235419493253126),(551,35364769950886800243834931),(553,486424495964504081),(555,126458267099283),(556,1026919683100868776),(557,1049462423135264921),(564,1292580927314640918),(568,21542740056),(579,684613670324084766),(583,9187573048773214306472),(585,616567590146598210915469172888),(586,1026940026482163865),(587,6420115491735420059662),(591,8781690611216795689130),(592,3800425643783286415385),(593,118761685704851),(594,16309215434),(595,133606233923750),(596,8486470650642897944723),(597,15101198496),(598,999917878827950237),(599,1089950282312065105),(610,1657384043480096815),(613,30226576963107594317611036),(618,16712097965),(625,8412728725739174199456),(626,1040455770481967273),(627,1067397096514486320),(628,136351992602781),(630,16242229475),(631,9150675055377437327504),(632,436897544447148054),(635,2398346976348290105366),(637,16711983320),(638,8966153573096564121800),(646,117659959230487),(647,102816149790862),(648,8486502173637977514081),(650,389297484450790414671770269821277091020806),(651,1071952930192629902),(652,11677196303),(660,1441218405574606903),(661,238046347968526),(665,136355080093864),(666,128108541313192),(667,9150657044280012767398),(674,1445774783236685846),(677,4464575980584493694990),(678,129757540114602),(680,436889847865720846),(683,3579082725447916797974),(684,4021809089018348453932),(687,1504258906900848654),(691,10588976087196414517304),(697,136351656124446),(700,93696068076206599713513494),(701,1004414329884655786),(703,1071952929722081295),(704,1071983720075436198),(706,16309199036),(707,1071953479947509775),(713,13872496542212319518776),(714,1675403390463148084),(720,1589801458478759958),(723,125356339462312),(724,9150422813657874776121),(725,71939572589096243238903976),(726,15200662105623265550384),(727,851282596570955932),(732,15168282811),(738,100617193595030),(740,26106282042),(743,1116994974383554617),(747,113652751966364216383176756),(750,14351864145614343323654),(751,4464580488031405129753),(752,163425615864559321056148537350),(753,14315123789751604543522),(754,3579060207452397428761),(755,14942159955973048975366),(756,15089733908562725388294),(757,15089887040847405711394),(758,3837386691425358921766),(759,468418346074177584),(760,3514655),(761,3547451),(762,8928926755893415239707),(763,3481873),(764,2398342467800860409870),(765,3547409),(766,2398346971950243594254),(767,3350805),(769,3514649),(770,3547417),(771,75264561544591568128082092),(772,1089993717652512882),(773,188030850195478),(774,3416349),(775,828762948495417479),(779,1117015865104793657),(780,3547423),(781,515044717463179285298995609736),(782,14794739135668052885538),(783,32946918275615548856664098),(784,130855441146029),(785,26576044090),(786,842273747377438855),(787,3186983),(788,1071980969685639307),(790,1026919682631073959),(791,3186987),(793,3984965130019792044046),(794,8597218688323234226386),(795,3481903),(797,3837283081693209870350),(798,11437526296992653131814),(799,963869287847886934),(800,614085967522769794793001386134),(801,34458075586175828362805306),(802,26844479546),(803,486432745187573774),(806,3547447),(807,233653200756753),(808,3383611),(809,3416379),(812,13872496542762075086873),(813,13208332681419566800943),(814,80273610948675),(820,3547457),(821,3187043),(822,1292599619347816473),(823,27381350458),(824,1949911),(825,3187015),(826,14942313105852063088706),(827,15052993570294320398402),(828,3252579),(829,3187019),(830,59380608016472),(832,3285347),(833,3023183),(835,360328654200455182),(836,826974172487537723501651214402),(839,8929233037505407426647),(840,3514711),(842,68915671624570731414888598),(844,9866182799),(845,56831271429370115310145688718484455455),(846,4464575989931550711855),(848,133055806808251),(851,74962440810696296556298390),(852,80273610948638),(854,8191327264458147504329),(855,1089951383434608754),(856,4464575989931013840921),(857,1089993170110791761),(859,360326455177199633),(860,824258249356419210),(861,31435871654542306642878486),(864,65289410679054060817121415),(865,102816082608270),(866,133605562204307),(867,1116972981198831736),(869,136351656902713),(870,468410099132923921),(871,1504313882884972631),(872,9150621011629736198200),(874,1089975025887764626),(877,222109201236019),(879,184174707933264),(881,8929066404873044705419),(882,1771099123350428106766),(883,74961887002976441459925022),(886,1040428282691272873),(887,1441187618846343197),(888,1035943925054292115),(889,176478864670768),(890,486432744583692336),(891,1504325430508339214),(892,8966189603542111928454),(893,708169106948658053285180334102),(898,188571210792974),(899,96218878451851),(909,86443952171191957568323601),(912,684627416971264024),(913,1417373),(926,133605831123122),(927,8929066404872709161106),(933,79169199677470),(934,1035930179346415643),(938,333304857412976654),(939,1004398935513636999),(951,1121523865061089449),(952,999917878962176135),(954,819735405792378934),(956,837749804301860922),(958,80273610948672),(960,1012721393541574235948121825294),(961,846720714773299217),(962,14315123807345938333762),(963,1008886590141939808),(964,133605160050823),(965,123151745146895),(966,7822338331537795268742),(968,1013431975707648145),(970,1445722007819452472),(972,4464575984982204809263),(974,9664077871),(977,10552546495649674420246),(978,16308936861),(979,122601989398551),(980,75264192524140601371189414),(981,133606166577322),(983,4827785482278861670450123669446678),(987,4464404832802530803734),(996,8265105217604838694970),(999,1035927976699158551),(1024,8228072111824878878862),(1029,1035926881885814886),(1033,1116991675178483832),(1037,133605160050886),(1038,6044886001461046055642087851098151),(1040,183624952004678),(1041,7932924198948072251536),(1042,1116971880478679089),(1043,13577587343758350671952),(1044,3383655),(1045,436899743470403601),(1046,3383583),(1047,2629919),(1049,3247018808625449869326),(1050,1117019166458323040),(1053,2398328957551734112270),(1054,1072112597870639041122626953241),(1055,3449209),(1056,3088705),(1058,9150593986187708997784),(1059,133606233923782),(1060,3383599),(1061,4464634536726975152184),(1063,4464634536726706651192),(1065,157786428866640),(1067,136349642858551),(1068,8191327264457543311495),(1069,2066283055127776673814),(1070,8375664084311025746090),(1071,1040432681274704047),(1074,184175177629744),(1075,11142297321521979711530),(1076,8228076619823022727334),(1077,1121529912375042229),(1078,175926222979119),(1079,8412728729584041926801),(1080,94012136865822),(1081,68916963040788673358667911),(1082,1094477525801844870),(1083,1818799),(1084,999917328803635350),(1085,842269348726972551),(1086,9187442420744721891414),(1087,1288059732078305294),(1088,837771247731761298),(1089,1116946039875231808),(1090,125359426371738),(1091,8781690634856899731625),(1092,1121523864993988761),(1093,136905506832562),(1094,1121526064889823432),(1095,2398346971950243561486),(1096,103914385440826),(1097,963850593868234838),(1099,3514721),(1101,29319845686888028321480733),(1102,3481935),(1103,3514703),(1104,31133049948863736691679246),(1105,3449143),(1106,1441187618913452079),(1108,12322888965331752198158),(1109,2398342472748662759446),(1110,3383607),(1111,36574286156372784414244886),(1112,122056126619787),(1113,183632066109537),(1114,1544765462205054998),(1115,2066283060076048801814),(1116,229),(1117,119311240405195),(1118,3449175),(1119,2810143),(1120,1292581477405999126),(1121,3383639),(1122,8929061902373466005673),(1123,10588822942266880737311),(1124,11807033199947460124720),(1125,1292563332980850710),(1127,3547439),(1128,3247018815225808371782),(1129,69521130230665477202558990),(1131,1040432131183337622),(1132,9150593984536427307062),(1133,2892119),(1134,1892567),(1135,74961665606027007807062046),(1136,136905506881720),(1139,1089970077414260850),(1140,3579082729848245289008),(1141,1121523314097250473),(1142,824241204979908742),(1143,842274297670353043),(1145,126449676247070),(1146,133606502359210),(1147,2398346971951317434382),(1148,3383631),(1151,2941271),(1152,2744607),(1153,16309387477),(1154,1044962120432017583),(1155,1040432130981970062),(1157,8929061886975671803965),(1158,1612355193964904486),(1159,2398328957551734079502),(1160,133605092835482),(1161,8781492448984833335435),(1162,1771099121151404851214),(1164,842274297670213779),(1165,3481969),(1167,130855441244333),(1168,102264246001680),(1169,103366643761203),(1170,102816753819802),(1174,1693488165703065656),(1175,13872496542762679066649),(1176,2398346971951317467150),(1177,133605830910133),(1178,13208332681418425950255),(1179,8523413698177427456135),(1180,130857051578507),(1181,130857051480203),(1182,133053390389264),(1184,102264782872600),(1185,486432744583659568),(1186,1292599619414925368),(1188,999917328333758611),(1189,133053390454808),(1190,2398346976349900914710),(1191,10551929455767118389273),(1192,1914086472320417806),(1193,122059885076627),(1194,1933493),(1195,1071960626908471438),(1196,436897546729095215),(1197,1103514963975757970),(1198,1540205),(1199,892989),(1200,1089993169977376970),(1202,8486502191235264069775),(1203,8486502191235264069766),(1204,1999021),(1205,3449191),(1206,999917328870465671),(1207,11142671125789280690218),(1208,1026944424662982860),(1209,851282596235452572),(1210,747680009636225049),(1211,1121521666642092236),(1212,1288059732078313497),(1213,133056746307754),(1214,292764764185214993),(1215,13872496542762007986201),(1216,1504258906229186574),(1217,133606166421685),(1218,1117025763797401800),(1220,648575525241348134),(1221,8486326530506415587462),(1222,18438295717155610424459286),(1223,2066283060076048801817),(1224,1094477526070509718),(1225,1094477526070542490),(1227,589329282578656984473988858024),(1228,15089887047994768236578),(1229,1121530462131003561),(1230,842273747645841542),(1231,193520556769297),(1232,3800281511003024515097),(1233,1094496769738989718),(1234,14899847322),(1235,115462278373523),(1237,136905573990569),(1238,999917328870744214),(1239,6715398548333900587023),(1241,1288077324264357913),(1242,1094498968359362743),(1243,134156727935186),(1244,2066283061724846407694),(1245,136904298914000),(1247,133056008208589),(1248,188572754444368),(1249,3579064714900986707990),(1250,1026944424662892697),(1252,3579064711049407315982),(1255,3579060201952221806617),(1256,15973761229),(1257,183623139598350),(1258,436897547735875654),(1259,1292563883072307222),(1260,100616656593031),(1261,4464503924087350042638),(1262,3579064711049407315990),(1263,133603213631627),(1264,202317388120161),(1265,3247018808625449877526),(1266,3247018808627060531226),(1267,40684010815505),(1268,8486502191785355919560),(1269,1657384043010334767),(1270,193522167455817),(1271,6973162020228349214734),(1272,3247018808625449869329),(1275,315284411589566481),(1276,1288077325875011610),(1277,75264635322574957228515506),(1278,53332220100622),(1279,1612355193965133894),(1281,26297162157915291007500302),(1282,9187550532427432263849),(1284,16241868830),(1285,1121529913046130869),(1286,133605830877365),(1287,16712098028),(1288,14899888333),(1289,968374537145409671),(1290,1121529911972389045),(1291,1540287703315832914),(1292,1288077325875011598),(1293,851282596369686674),(1294,1089967328567640122),(1295,1089973376486047912),(1296,4464634540575601393744),(1297,11437373169657520209951),(1298,564568062428483459448483168406),(1299,1504258906900848714),(1300,125358554308808),(1301,126456320385126),(1302,133056343523430),(1303,14899429459),(1304,4464634531777360658457),(1305,157232243359761),(1307,1441187618577834009),(1309,133055940870240),(1310,15839109291),(1311,8523395679382683443335),(1312,238048629981240),(1313,133603213631661),(1315,999917878962077719),(1316,8781442908838840983698),(1318,1544801198547673144),(1319,15101264032),(1320,7464226346766851400811507423445058),(1321,15503081502),(1322,1121530462130856089),(1323,136351925076083),(1324,36573253062157757336453142),(1325,8929061901822569136274),(1326,1094477526070108243),(1327,1094477525197996179),(1328,14899888203),(1330,999917328870269063),(1331,15973564589),(1332,136355684122841),(1333,1585333595798167632),(1334,1121521666105204940),(1335,1094477526137757862),(1336,1071984816164249742),(1337,133605830860978),(1338,8782872670736649928469865226821654),(1339,1012735900393173226457181380626),(1342,8781474434036232544391),(1343,846844682865367743344960528406),(1344,1892574),(1345,14899699851),(1347,136355683713144),(1348,9150675054829426393177),(1350,1121496924475957398),(1351,8781695141208057913558),(1352,1121529911972421813),(1353,1121521666105114777),(1354,1515701),(1355,136904768413877),(1357,1532077),(1358,16376094901),(1359,16711639221),(1360,8929070911221921120426),(1362,1121523315305160857),(1363,9150593984536695742522),(1364,1067457028019355804),(1365,1657391190238691376),(1366,136903694680245),(1367,124833028122279330242093078),(1368,55012581810496695578968118),(1369,9150679562278284099782),(1371,116009685147786),(1372,247605539200120032794440384522),(1373,1071953479747092526),(1374,1116992773347090489),(1376,102816284008602),(1377,14899888267),(1379,123615100291544634567647238),(1380,8781672607813335302286),(1381,102816485294234),(1382,819754099772031030),(1383,12550750365),(1384,7748542291414960300049),(1386,15839223965),(1388,240186967199489090452912824335),(1389,103366643802266),(1390,133606166700245),(1391,157232243326993),(1392,14899822739),(1394,53332220133390),(1397,73450582312183234219262006),(1398,4464575984982204735513),(1399,103366643761299),(1401,197369317138502),(1402,184170278207505),(1403,5608467799828595679289),(1404,4827785482278861670450123736801302),(1406,98416425255046),(1407,8966135548799832473746),(1408,292766963208470545),(1409,133605831139506),(1410,8966135551548611543186),(1411,123160268111919),(1412,837768498281513018),(1413,1040432681274695830),(1414,8781438389294415822982),(1415,73450729886136376067539078),(1416,11031603344631304355874),(1417,1049460773398061206),(1419,1071983720074961031),(1420,1441278886633021500),(1421,999917328065019993),(1423,8486511180284925698087),(1424,122060086411418),(1427,136905506963638),(1428,16376094893),(1429,130857051988138),(1430,38484987559953),(1431,837748700226207770),(1432,9664061455),(1433,1504258906229702670),(1434,202317119225873),(1435,102816284008587),(1438,15101173914),(1441,183624952004622),(1442,4295352335),(1443,102265051635847),(1444,71939498793112749145948328),(1446,8781496958631842013357),(1447,98967590600734),(1448,98967590600768),(1449,824256600088977543),(1450,102816283992218),(1451,8781690634858845749382),(1452,1094505566838505638),(1453,126458199072832),(1455,102816753819818),(1456,1071958427885191337),(1457,8597218688323166732438),(1458,846720714773299248),(1460,1071952930192801934),(1461,130857051840685),(1462,15168037037),(1463,8781492448434943377550),(1464,127558852591782),(1465,1288061931101593614),(1466,8929061901823307538601),(1467,1035927975692394550),(1470,1071983720276967638),(1471,1071959528067948713),(1472,8781690634856295686279),(1473,788223404620783751),(1474,27649646680),(1475,130307766091985),(1476,117657945956491),(1477,6308998163283954548750),(1478,436897545520930838),(1479,14899454091),(1480,23623114844),(1482,13577348633185682464815),(1483,1657500590102028336),(1484,71939498793112199188775054),(1485,9187505471138766872729),(1486,999914578480693394),(1487,136905036882101),(1488,6936818041062713122950),(1489,1771099121151404851217),(1490,136905573990581),(1491,16711876789),(1492,122059885076637),(1494,133606166700233),(1497,134702725243055),(1498,23623114840),(1499,1008925627905581208),(1501,1117025763930816617),(1502,1121530462198112440),(1503,9039449585004812304440),(1504,1013431976445845649),(1505,819740354534367366),(1506,15101149338),(1507,75264635318068610969821394),(1508,968375087236792473),(1509,999914571366129678),(1510,124806650757288),(1511,8412557571359201657000),(1512,698098628870529038),(1513,1693419988130259000),(1514,103366643810479),(1515,11806925115755695177784),(1516,123615100178952994481725446),(1517,122059348205725),(1518,9187577545776241746090),(1520,1094478076094898346),(1521,1094477526137757831),(1522,68915671629080378624761991),(1523,101167351849095),(1524,136903225057464),(1526,9187482952041386860713),(1527,12618117929806504124441),(1528,1657384041869484049),(1529,1040432681274720431),(1530,69823878640316744065187990),(1532,968375087236694151),(1534,11437499272096421175318),(1535,127558852329543),(1536,1121521114201645228),(1537,102816485359770),(1538,810742502202212376),(1540,824254950418882710),(1541,1026919682631098536),(1542,136905507012792),(1543,963853886832238615),(1544,1008905284121591904),(1545,963872585039691799),(1546,963870386016215063),(1548,102815746965565),(1550,9150620988537844391975),(1551,16309215386),(1552,133605092892873),(1554,1504242962169978911),(1555,12322888959833321889823),(1556,11437373169657520111647),(1558,1094478076094898349),(1559,175926223011887),(1560,1441187618913443865),(1562,101716705263788),(1563,134702725259445),(1564,216198623187427350),(1567,292764765259030550),(1570,1441218405574606873),(1571,12550791325),(1575,91284893901607603404111910),(1577,1040432681274515591),(1578,6863017558368784269427),(1579,1121515067961442473),(1580,74962182506741865060286606),(1584,8781690634858845749391),(1585,1950089428668399654),(1587,1121530462734844057),(1588,130857723076778),(1589,133055269781590),(1591,202317119365137),(1592,1292624905967648790),(1594,102816082411559),(1595,53332153016342),(1598,176484233379888),(1599,16712097980),(1601,3210026235790281293849),(1605,100059182391311),(1606,157233317142550),(1607,1288077325338140697),(1616,1008910232930549856),(1618,1000352270272718893990199705629),(1620,9150404794861318774800),(1621,486442090432528431),(1625,16644530333),(1627,846730060622135343),(1628,19261038680),(1630,130857722790027),(1631,123314123386407213708361757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2553224 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31ac23b80951769 0x28ec0de806b14da 0x2560de806b12ee 0x2fca01fcb8f007d) (w 0xc2418887b104fe 0x2345cc87c503ee 0x18140c386fb0102 0x1447586690c32)) (q (w 0x2ed45c687d10d56 0x10441d3839d0742 0x6f4549894b1826 0x1f343e3877708ee) (w 0x7042e3875b0bb2 0x133451d84d118d6 0x2b4449e40bf812a 0xebc0048757087a))) (q (q (w 0x25542768a1f0386 0x156c4e8807914ce 0x2fc1c8839707b6 0x1344266875b1476) (w 0x7042e380950bb2 0x9c4117407988ee 0x2dc41d780070066 0x14bc2e18201040e)) (q (w 0x176426889d109da 0x25541218a1f00d6 0xf6c2ad85d312f6 0x28b204ac0790722) (w 0x20cc1ce83a111d6 0x252c138847f0102 0x170c5cd8201040e 0x26ac2d1839b0a62)))) (q (q (q (w 0x1e40de821f143e 0x31ac50485d9012a 0x2fe2668a3b09a2 0x14009825b1295) (w 0x28ec2688c6b1412 0x30c43f141c1899a 0x277435583410cd2 0x46c2e38411176a)) (q (w 0x133451d85c70c12 0x31ac50480fd0382 0x1bec50f41c389a2 0x28b430c88f901de) (w 0x136c1d086ab0d3e 0x13446358a091386 0x8be0e084cd1476 0x282407e81c30822))) (q (q (w 0x133451d84d118d6 0x13342088a3a8387 0x3642ae821a8487 0x8ba12dc331077e) (w 0x7c40e8422f8486 0x179c51182f70c56 0x51c1d083a30c9a 0x270c3558149068a)) (q (w 0x1fc408484db13ba 0x10440a3c5c70f26 0x96c08d8109045e 0x1e40de81c31296) (w 0x13446358a09012a 0x70412b84cd1476 0x1574303839a8387 0x170c2e0821b0b46))))) (q (q (q (q (w 0x74604a8079037a 0x1f1453a868b1685 0x86c1a2885a8437 0x161c1ea81c71372) (w 0x287c0f58a6704d6 0x4240e8830916c2 0x11fc4a5825b0236 0x176404a81bd0386)) (q (w 0x28ec2688c6b1412 0x1e45d381c1099a 0x1e45d381c1017e 0x169403c8ba4817f) (w 0x223455483688383 0x13741e581c38736 0xfc04a8079037a 0x70a0e8c1c1017e))) (q (q (w 0x2fc01f8095037a 0x2cc424b41c38382 0x92412784271312 0x10e42e981b506ba) (w 0x72c2f680190c6a 0xf541f081cf0236 0x147c01f81bd12f6 0x142ae8a2d1476)) (q (w 0x28f42768a1f16da 0x287c2ae89690b6e 0x7440e1852d0a62 0x70405f809500f2) (w 0x287c2ae8a3c8387 0x2fc54041cf8382 0x2fc01f8b9c83a3 0x7441d98009087a)))) (q (q (q (w 0x287c2ae888d0726 0x86e0de80950382 0x1924117c89d1849 0x11bc07b82f51412) (w 0x86c1d481b50872 0x223405f8079073a 0xf841ea81bd012a 0x72c2ae81cf12f6)) (q (w 0x287c2768b6d000a 0x744516811b0382 0x6d4087807a8437 0x1ee239846d0872) (w 0x100451d840909b9 0x90e1d083d5144e 0x196c2be886d0fc5 0x19a4326896b05e2))) (q (q (w 0x31ac121868b0d0a 0x140e5821b00f6 0x7442768a2d16da 0x70c05f80790236) (w 0x15740e7897b07c2 0x1ee18481c1143e 0xb442e9835d1149 0x128c42c81b48237)) (q (w 0x2a04516824318d6 0x1408d865f11f2 0x2fc03c807b10ee 0xf840de8095111a) (w 0x287c2ae81cf12f6 0x1e42e183090382 0x106c3c1407b8386 0x21dc65b80048237)))))) (q (q (q (q (q (w 0x24f41458942836b 0x28ec26e841f0812 0x1e42e98555036a 0x16bc1b4839b0612) (w 0x6f404a803f0372 0x170c05f807b05a2 0xd0a03cc0790386 0x6ec03a85351306)) (q (w 0x2564bb85c280f7 0x2fe2758a05048d 0x2bf406e81ab0b1d 0x1dc41f0846f097e) (w 0x6d626884a5086e 0x10041f283870d11 0x1d41e6807a837b 0x1ee63f8075974e))) (q (q (w 0x30ba0e0c9a70579 0x1e7437a41c38cd2 0x5c401780bd02de 0xde4261817f170e) (w 0x70415c8b07060a 0x1504445826b000a 0x12c424984510a7e 0x16ec10582050422)) (q (w 0x31fc1ae8555079a 0x25dc54984d10bb2 0x123c4d58a0f0ab6 0x165c45c84d500f6) (w 0x269c44040bd80f2 0xcbc593853f1116 0x123c05e8c0d141e 0x1e445c84d500f6)))) (q (q (q (w 0x10445a288d282e3 0x1a5c334837f0fb6 0x5c4214850d08ca 0x2c9c2a0826b000a) (w 0x81c100832f094e 0x25dc05e8c0d0612 0xd74507855b1526 0x134401385d918fe)) (q (w 0x1ec24789ab08ee 0x1e42cb88b909aa 0xba4520869680f7 0x143409f842908ca) (w 0x2c9c29f84c1097a 0x31fc1ae8309065e 0x9c549847700f6 0x283c2ad89ab14da))) (q (q (w 0x2f645c80790b2e 0x14fc1cd84510979 0x2f46068493079a 0x26ac5498a6d12ee) (w 0x156c03d85971172 0x123a03dc079141e 0x31fc45c807b00ea 0x163203ac07909aa)) (q (w 0x1e62cf827f05d6 0x2f34008873d0f19 0x1e400784590016 0x118c1d087ce801f) (w 0x236c50b407988ca 0x8ac216407b976a 0x1c74191876c817b 0x5fe1848bc902e3))))) (q (q (q (q (w 0x9a0e0cbe3161d 0x73e23b847d0f12 0x22120e8c4cd10ed 0x1d9c0c8421182aa) (w 0x12b420e421b899a 0x90e3c884e312e2 0x2cca12dc33118cd 0x1aea15ec52110ca)) (q (w 0x2282174c3a10212 0x1f92044c089050a 0x1c3420a87e11556 0xbae2cb89aa850b) (w 0xb3a18aca370009 0x25c55d42cf991e 0x19a1c9c5d90102 0x25ac4ff43a383b2))) (q (q (w 0x1f8c6378716875f 0x107e0ee826c87cf 0x1c72213c41517e1 0x204a216c76d0902) (w 0x1c6454385170426 0x1ffc4a78a330e72 0x60c07b880109a2 0x1f545b98081028a)) (q (w 0x9a237c5d90ea2 0x11bc3e189f909a2 0x14643a887d5028a 0x11be3a887d516e6) (w 0x123a249cc090d29 0x238417584fb05c2 0x13ac07242eb98fe 0x12764438536892f)))) (q (q (q (w 0x104c04389510c29 0x31d43e244a395be 0x21fc17a8bfd0102 0x4ac07d86190c9a) (w 0x1b2c3d987e5091a 0xeec226412b8e52 0x11362468bb48777 0x24bc2c9808b0db5)) (q (w 0x20fc43f80c705e6 0x1a8c30c86050c9a 0x4ac002844d0d56 0x12343bd87d701f6) (w 0x1b2c3d987e50e52 0x4ae2aa8ad48117 0x1df2226c56116b1 0x206c3ec44ad8d8a))) (q (q (w 0x22744e48b3308ee 0x2992271c1850c2a 0x1d227dc4d1086e 0x11f43d987e51322) (w 0x12f42148a1702da 0x273c1ea87290026 0x1c3404d8005184e 0x22f444e84e30826)) (q (w 0x2040c286130c2a 0x1f843ec875d005e 0xcc22684fb16b6 0x285a282c4d30062) (w 0x19fc15883d90e0a 0x285c03a88828563 0x102c5998685117a 0x1f1456381490562))))))) (q (q (q (q (q (q (w 0x1f740b687b31322 0x1c32158c77b0fae 0x128c03a801310f6 0x11fc22f87e50e52) (w 0x2cca205c4d308fa 0x26c38684130dbe 0x102c41987290026 0x141409f82b1145e)) (q (w 0xbc00a808109a6 0x2d6c3f087d90eba 0xc4019844d09f6 0x102e0b587da8563) (w 0x102c09f8a610ea9 0x13343ae80810852 0x13ec5ad82b10fb6 0x102e0188033089a))) (q (q (w 0x2d1c0c684090955 0x227426087291666 0x280c30a83d501fa 0x13343ae81850eaa) (w 0x1a141d787e488bf 0xf540e2840700ea 0x4fc56384c10d6a 0x543bd87d708be)) (q (w 0x13343ec875d0fc2 0x5b43d989910f8a 0x2d6c15887db0816 0x1d7401785710102) (w 0xcc22684fb0fb2 0x22c425640318062 0xf5457042b18062 0x1d740408b5b0eaa)))) (q (q (q (w 0x1943be850108ba 0xac601882b1027e 0x1f6c0a2841109c5 0x22742af43af899a) (w 0x1f5c33787810c2a 0x2043a283af0ef6 0x13343ed875d0ae2 0x140401882b10766)) (q (w 0x22440a643af88ba 0x27f20a6c0310f8a 0xcec03a87e508fa 0x13343ed8081029a) (w 0x117428082b116b6 0x15745a8414d875e 0xb7c13381d911ea 0x26dc2c78b570146))) (q (q (w 0x13ac49d877d0876 0x11740a687e10ac2 0x125c60f40a38062 0x1584275893b0efa) (w 0x53605187d90062 0x1943be80dd12c9 0x1f6421b84d10062 0x1f6460f814d0146)) (q (w 0x135417540318146 0x2b745d6839a8147 0xac62e28296829b 0xa0614080850151) (w 0x1dac3fe89b30e6d 0xbae45c85a685bf 0x1fec40b8a6b1005 0x102e576872e875f))))) (q (q (q (q (w 0xe0c1bf827500c1 0x12043ca886c80c3 0xeac518445f8646 0x118e46184628757) (w 0x316224bc39d0495 0xc12256cb1703ca 0x27a224ec1e7093a 0x2ffc20244e38d5a)) (q (w 0x2cd2132c08104ca 0x177c40345058d06 0x90a291c7b90e5e 0xc5c4eb4243831e) (w 0x4a296c0fb12f2 0x4243fe4587899a 0x106420b844e8b27 0x24bc26b84db0896))) (q (q (w 0x25643d6444b891a 0x1cdc24687e30646 0x8f42f5866e889f 0x30bc18f83190262) (w 0x1aac334813190da 0x1eb4406879309ae 0x8f603a833b0fc6 0x1eb440687930261)) (q (w 0x1d419d86690fc6 0x136420b86428263 0x121424581310d56 0x1fc403a833b047a) (w 0x113c40c8737101a 0xa0c03e876a8263 0x8f620887ad0fc6 0x2ed447384770edd)))) (q (q (q (w 0x147c44b8a9f1536 0xa0c43685ef0cce 0xc6620887ad0fc6 0x1dac3fe80fd1871) (w 0x8f413684d1038e 0x1eb414183190612 0x190a11ec0750fc6 0x2ed41f684850916)) (q (w 0x1f8c40687f113d6 0x199c48d88970f5a 0x8f43e08a370cca 0x206409880750676) (w 0x1f8c39b87ad089e 0x25424c831c8263 0x71c31d851f0b86 0x1eb4407807504da))) (q (q (w 0x291c59e8970812b 0x6143fe839d027e 0x25c6478c8d00ba 0x133440787f10f26) (w 0x1eb4436865f105a 0x1f8c39b8131100a 0x26ec3fe405d8ed6 0x25461c840901fa)) (q (w 0x9b404b81c70506 0x201418487ad00ea 0x1f0419188190262 0x1f8c39b805d0622) (w 0x102403e405d8ed6 0x1eb414184dd0ed6 0x17409c84cd0fc6 0x104403e4095901e)))))) (q (q (q (q (q (w 0x17404a8013100a 0x1763d687e30506 0x1f61d0847d08cd 0x242a02ec05d0ed5) (w 0x2b6c3e94095807e 0x71c1878c628263 0x15ac43d87c10da6 0x7bc2928717179e)) (q (w 0xd941b385e308a6 0xc1c3a782990aaa 0x8242e48275027e 0x2f5456d8acf06a6) (w 0x1e4c04a833b0452 0x2db41ae880f101a 0x20543b587e300ba 0x52a04aca8109da))) (q (q (w 0x52e406879306f6 0x15bc19083eb0c3d 0xd7c0a583830ad6 0x52e406879306c2) (w 0x1b0a0f7cafd1581 0xbd2017c035005e 0x120411c423d862e 0x78406286ae8473)) (q (w 0xd2418987c1054a 0x1afc33485f306fe 0xa2435a81c50a0e 0x20343c98999050e) (w 0x1c5a183c1c700ba 0x2d9218cc76b1466 0xdd401f8609025a 0x4b603a881900ba)))) (q (q (q (w 0x17fc0b480c901d1 0x156465f848d047e 0x183444b89ed176a 0xd2426386610cce) (w 0x242c44d83810dea 0x16b4328812d0e9e 0xb1c3f1880d0fe2 0x32619d80751032)) (q (w 0x133404a84e712a9 0x3263f180c9100a 0x1cdc3fe866d05bd 0x137415f806b12e2) (w 0x3242088805099a 0x1d440c87e3101e 0x1024064406b8676 0x9d414b88e700d6))) (q (q (w 0x182404a406b83d6 0x31f418983810f82 0x1d440c805d0236 0x267a064c41b0676) (w 0x199c26888971512 0xd744b98381007e 0x1f8c13a88050192 0x17414787170376)) (q (w 0x25ca064c33b00ea 0x32426684ef007e 0xa3c0dd833b00ea 0xc0a035c05d00d6) (w 0xcec03a40c98662 0x203c15f831881d3 0x27e433887fc8237 0x4b63b5805d0ac6))))) (q (q (q (q (w 0x197c1a4814b0fc5 0x20b4329883f1236 0x4b430886130c2a 0x4b607488191776) (w 0x46c04d85111009 0xc8c183873704e2 0xf9c37783810636 0x194448d85f10cbe)) (q (w 0xd243a786550cae 0x18243f18095007e 0x158c0d8812d0f82 0x13b4035833b00ba) (w 0x3a440c8bbb102a 0x9c404d86ae812b 0xa941838717018a 0x7d418d828b050e))) (q (q (w 0x1ac40686ef0702 0x3a440c8bbb102a 0x6c42b18095067a 0xfc3a787e309da) (w 0xcec02e87c10c12 0x52e5448bb4825b 0x1cdc08d8bc9100a 0x1f8c40c83090646)) (q (w 0x266435980f08237 0x112416685950dba 0x46c2da85b108ee 0x199c41f891b112e) (w 0x1f8c09686630cca 0x20343c987c10c12 0x3a440c8bbb0676 0x46e02e80950532)))) (q (q (q (w 0x27fc20683b7071d 0x19ac4cc81c501e2 0x112436b86d90dba 0x246c2da85b10bae) (w 0x198c3328829107e 0x1e4c189837f0cbe 0x2eec40a880d0fe2 0x3a414d87e31032)) (q (w 0x46a04ac095067a 0x25604a812d105e 0x182426885930f81 0x78c04a40e980ba) (w 0x27e404087c104e2 0x1ae035805d030a 0x20b434f80750295 0x20142ec845d00d6))) (q (q (w 0x1ff2035c7d3099a 0x8a4035809589a2 0x255a035c05d042a 0x6fc550891f1166) (w 0x1702078c5d900ba 0x11f447388191766 0x10445da80ef08ee 0x2d84473411b80ba)) (q (w 0x4b62ec805d16be 0x205427686cf0aa5 0x1a7c078812d0236 0x60c30a882d113a) (w 0x176402e860901d2 0x25403584cd100a 0x11f403a881880d7 0x3a40c14095976a)))))))) (q (q (q (q (q (q (q (w 0x1ff404a86ab0c32 0x1334402806b09a2 0xd1456087d280d7 0x1f0445182f70532) (w 0x3a40c386090c26 0x9bc1358081038e 0x1ac09f85d900ba 0xd042948818812b)) (q (w 0x8a432f87d300ea 0x61c434882d0f82 0x1ac02e808104ce 0xd143db881881e3) (w 0x1f043e980750682 0x3c402e86090a1e 0x3a403587e3012a 0x3c619681fc812b))) (q (q (w 0x4fc17080ed02f1 0x26e41a28a1c81db 0x8045b082710102 0x3c43e080ed11ce) (w 0x62c04a830901d2 0x1c5c03585d900ba 0x174114812c812b 0x3b603581450fa6)) (q (w 0x9ac14c8c71030d 0x143c1148ac10102 0x46e3e0810901e3 0x4fc3ab86af1232) (w 0x1ff42ec805d1226 0x1ac0a287d309a2 0x239c35c811a825b 0x244c3fe80ed025a)))) (q (q (q (w 0x1d3c0a287d309a2 0x176402e8717012a 0x7ca04ac06b027e 0xf94076c3d908f2) (w 0x100c26c84db00b6 0x1854416889d0d3e 0x12bc63b808715be 0x29426880e90ffa)) (q (w 0x1ac40687f1012a 0x3b202dc4cd100a 0x136426d805107de 0x227434f80a70806) (w 0x2b7c30a882d0bee 0x1ff2028c413010e 0x2b6a04ac4d10d1e 0x1f4c052cac105b6))) (q (q (w 0x239c2088095028e 0x31dc0288717051e 0x134407487c10ffa 0x95c40687f10c12) (w 0x2014035813f00ba 0x16c04ac275099a 0x1741a0813080b7 0x342076c35d027e)) (q (w 0x3b403540d180a6 0xdd42fa87d28237 0x320c3f1412d86da 0x1ff456d87d3068a) (w 0x17430484d10f82 0x4c639b806b027e 0x16c035811b025a 0x3b402d81308237))))) (q (q (q (q (w 0xa6456040ed80d6 0x3ec188894d00ea 0x4fc02e8bed0f82 0x25402d873700d6) (w 0xbca04ac11b11ce 0x20fc44b87c10896 0x199c30480e9115a 0x3114191865f0cc6)) (q (w 0x20343f880951032 0x1cdc266880500ba 0x1f8c076835d00b6 0x2561ea855080b7) (w 0x133440280e9123e 0x16c2ec89570102 0x1c8c3a740e980ba 0x1745a687d3028a))) (q (q (w 0x3a402d806b0bb2 0x235a02dc05b03d6 0x16c3b5406b85b2 0x8c00083d880b7) (w 0x1a24339867b074a 0x120c2648a510f0a 0x225c26d84d913da 0x199433388f91236)) (q (w 0x176a011c4110cbe 0x16e02e856300b6 0x217202ec1e510f5 0x9ac5f983530492) (w 0x2192074c56503c6 0x10545b884030a3e 0xbe41ea870d0066 0x2f3c1248621051a)))) (q (q (q (w 0x1b0c04087df040e 0x78c2b2826b04ea 0x240407740338452 0x85c386841515be) (w 0x2f9c07b82030132 0xad43ae80331616 0x8a40f186c30fbe 0x29f449c877c8067)) (q (w 0x235c56080e901ba 0xce2b282290066 0x78c1358621052d 0x2642b28bf316c2) (w 0x992074c90700d2 0x1df2076cb350a3e 0xa3404e40e981d2 0x1634168400d801a))) (q (q (w 0x3840068b5105c6 0x241c1358b6101d2 0x2fcc019856503c6 0x1524261400d91ae) (w 0x78c089856516ae 0x8ac3be80dd01c2 0xb42006c8d7001a 0x235c0068037089a)) (q (w 0x872006c03303c6 0x217c1358b81041e 0x23d2074c56503c6 0x82c00f8b51049a) (w 0x129c27582ad01d2 0xb4400681e30fbe 0x274a006c79f0066 0x158437c40338a0a)))))) (q (q (q (q (q (w 0x44e28a818281d3 0x6d208dc4331795 0x41a096c94b05a6 0x107408d8131812e) (w 0x1374204871d0e66 0x41a08dc2d3099e 0xa2c2b686d30502 0x1bf40c984090256)) (q (w 0x1c7c08d84dd09be 0x1c7439487310e56 0x46e26782d3025a 0x16a095c44d00b5) (w 0x2c0c02d412d964e 0x52e0438708828f 0x10120b4c0870e31 0x148429141938d16))) (q (q (w 0x7ce4038b1f1006 0x7f61d084131385 0x59a107c0fb0235 0x163c02d416789fe) (w 0x876445805a842f 0x303a11fc2911349 0x29b4556420f841e 0x9960438980849b)) (q (w 0xbe2044c4150111 0x171458588130492 0x227407642678aca 0x3dc0c386151236) (w 0x1c154841504ce 0x26438c82750102 0x24443ff40ed8eda 0x1f9458082678212)))) (q (q (q (w 0x9cc04c80690e32 0x1f0c3b6835706ba 0x232c56f42919326 0x1db41ad829904ce) (w 0x9bc03481c70f86 0x7b40ff89130e32 0x158c1488993000e 0x9a404d882480d3)) (q (w 0xdc4409426784ea 0x1ffa14bc1d70523 0x223c084829b983e 0xa5c13482670102) (w 0xd744c987c31596 0x286414d426986ae 0x197c5c1882d02d2 0x9d412483811026))) (q (q (w 0x1f0c3b6835d04d2 0x1f944c98acb06ae 0x1a61ad806910ea 0x105437a85550a99) (w 0x99c312809b0e32 0xd7436a81e10fca 0xd5c004806909da 0x42414780f08493)) (q (w 0x8ec3b6809d0ffe 0x158c17e8813085e 0xad43e182af00d2 0x13b40d882490d8e) (w 0xd5a034c35b00d2 0x204a078cacb0522 0x2b2c2b1823b16de 0x8a407842498452))))) (q (q (q (q (w 0xbc58586d481e3 0xd5c1ad809d0d32 0x129c2b18b610492 0x1bb414781d90416) (w 0x99e11480f100d2 0x129c13380ed0dc5 0x3c437681d90416 0x8a4034835b0492)) (q (w 0x279c026845280d3 0x1db4034813f0fca 0x38c363809b0e32 0x1f92026c06900ca) (w 0x1a6452482750bfa 0x4fc2b180810eda 0x1341a9835d00d2 0x55c363404d8452))) (q (q (w 0x1a4032804d0136 0x19652f805a809b 0x6045ec8c77197d 0x10441b740ed8126) (w 0x1f643eb877b0ae2 0x10444e140f189a2 0x1f645ad80f10303 0x343f084d10fb6)) (q (w 0x145c0cb40f1960e 0xf440188b5101aa 0x170c2cc839b0a62 0x1ca443583310b82) (w 0x11dc23e847f0fca 0x1764583800501e2 0x13443ed87d90fbe 0xd0c3f040d5899a)))) (q (q (q (w 0x1f643d981090946 0x29c42e1419789a2 0x1c3428b8b51066a 0x4742ec8031032e) (w 0x1f943948013032f 0x1f6c23b847d08fe 0x13443ec80d5099a 0x211c5ad42498eba)) (q (w 0x1f140a289e3073a 0x1f642ec8a710476 0x9d4028426789a2 0x145c4ee826f0e1a) (w 0x17645a88411043e 0x1f12028c7dd0fae 0x13c409f8145014a 0xc4028c26700a2))) (q (q (w 0x29626887d918ee 0x294133cb8d0009 0x3543d981090492 0x1d143ae84cd0fb6) (w 0x1d72052c4d10fb2 0x31dc02887db04ce 0x3c43d981090062 0x13443ed87d90e8a)) (q (w 0x29c429a40518eba 0x65c05f83310b86 0xe442ec803107b6 0x1f943948013023a) (w 0x14423b847d08fe 0x13443ec875d0fb6 0x2e62028c4cd014a 0x2962ec828f051a))))))) (q (q (q (q (q (q (w 0x25fa05fc5d9093d 0x1a5c3758bef14ba 0x35602d82b7107a 0x16a078c9ff0fa1) (w 0x121c3b6411d91ea 0x92621b805a832f 0x16a134c2ad00b5 0x166c02d42918566)) (q (w 0xa6e2cf805a852f 0x16a152c58b00b5 0x163402d42ad8b12 0xace275805a855f) (w 0x16a163c87500b5 0x15c416042cd8b06 0xb462cb805a8583 0x16a16cc59d00b5))) (q (q (w 0x15c421e42db886a 0xb8621d805a85bf 0x16a15bc2b700b5 0x15c44ad42b98572) (w 0xbe62b884ec85c7 0x16a183c9b500b5 0x264402d4319941e 0xc7e50a805a863b)) (q (w 0x16a19ec90300b5 0xf8c02d4349908e 0xd7e2b8896086af 0x16a1b0c5710d41) (w 0x15c44df437590d6 0xe3e2b8898486f7 0x16a1c8c57114d1 0x2b7402d43a59566)))) (q (q (q (w 0xf46582805a876f 0x16a1f1c57114b5 0x1e2402d43e795d6 0xfb65f1805a87d7) (w 0x16a1f7cbe100b5 0x29cc02d440d94de 0x106e606805a882f 0x16a21aca9100b5)) (q (w 0x1bc02d443795fe 0x10ee616805a80df 0x16a21ecc2100b5 0x24cc02d4449983e) (w 0x113663f805a8897 0x16a227c8e100b5 0x283402d44859306 0x122e505805a890f))) (q (q (w 0x16a1a1c34300b5 0x15c4550449f8f56 0x1de03b805a895f 0x16a069c0d300b5) (w 0x15c4353427d84fa 0x139e4db805a89b3 0x2312275c4fd00b5 0x15c451d44ed8ae2)) (q (w 0x13c6587805a89df 0xfd2211c42300b5 0x15c450443f58ae2 0x13fe2b88a8889fb) (w 0x16a072c0e500b5 0x290c02d44a5894a 0x13e027805a8a0b 0x2dd2283c99300b5))))) (q (q (q (q (w 0x129c02d45158ae2 0x89e113805a894f 0x1cfa14fc29f00b5 0x15c409c45238ae2) (w 0xb0e161805a8273 0x16a0afc15f00b5 0x15c417e429d853a 0x135626a805a85fb)) (q (w 0x16a247c48f00b5 0x1e9402d41b5836a 0xfe2b8803e8a4b 0x16a0e7c1cf00b5) (w 0x3c02d42bb8576 0x7060e0805a801f 0x16a29ac58500b5 0xc402d414d829a))) (q (q (w 0x28e051805a8063 0x16a2a6c9df00b5 0x15c409245539346 0x13ee27d805a824b) (w 0x16a074c0e900b5 0x14402d42138426 0x11ac1e7803a80a3 0x62201dc6410966)) (q (w 0x6ec1ee405b9196 0xf3e20889d48313 0xf763de81af0929 0xb4c0a880230f71) (w 0x1f0c22e87b50f76 0x1ecc1ee8abd0e82 0xf740d78a6c87bb 0x13441b043dd8f7a)))) (q (q (q (w 0x12ce3de8a6d08d7 0x125410a855b18d1 0xd941b388c903f6 0x1ecc617828310da) (w 0x1aac33488cf0ac2 0x1ef43b987bb09ae 0xf74002874108ee 0x66a0fdc5010966)) (q (w 0x329220cc5270832 0xa0c20c86750046 0x1ed43b987bb0f66 0x131c3e1845d08ee) (w 0x143a081fb0992 0x25c20fdc4b307ba 0x1ef40fd87b908d6 0x1423b8aec83f7))) (q (q (w 0x1efc25987c307ba 0x1ecc24d811b03f6 0x1ee434e87b28237 0x1f0c0fd87bf0236) (w 0x11dc1ee80050966 0x149c2ac411b86d6 0xe042b7856d06ce 0x27f41cf8cbe83f7)) (q (w 0x9bc18d80810bd6 0x142b181510452 0x9d41418289050e 0x1eec3e1841103f6) (w 0x6423b87b50ee6 0x1efa0fdc7b3098e 0x9bc37680811666 0xa0c00285630452)))))) (q (q (q (q (q (w 0x10445cb828784ea 0x7ec54f8a9b159a 0x171c48d87b10f66 0x1a7c352866911f2) (w 0x46c00c84470d56 0x58411b41fb8e82 0x52c145882b11d2 0x8de23b87090822)) (q (w 0x1efc0ac805d0351 0x14841a98adb15de 0x246c474856f06ba 0x8a423b84d70d4a) (w 0x2f541b68acc80bb 0xbf402e8275050e 0x104402280050452 0x1dcc3dd8a930f86))) (q (q (w 0x1a7c47c87bd0f6a 0x641b5823709ae 0x7ec3d984770236 0xf6c1af40458e82) (w 0x2a045bb405d872e 0x230c022850d08ce 0x7ec02e84d70d3e 0x1d6423b811b0032)) (q (w 0x4fc1dc8ada846f 0x1c9460a89b3059e 0xdac3de81af008a 0x1aac30c811b0032) (w 0x1d640fd847709ae 0x4c6478724808b 0x8dc3ac8045000a 0x11dc26b86ab0c32)))) (q (q (q (w 0x7ec269811b0032 0x12f4228835e808b 0x1ef409c850c83f7 0x8de08d80450f72) (w 0x5ac09f81830eb1 0x1b2c3368a590852 0x1c943e180190f66 0x1ef41c883f5138a)) (q (w 0x1143dc84cd08ee 0x25da11bc2370236 0x1ee4266823700ba 0x11608d87bd008a) (w 0x25dc01f83f515a9 0x133402287bd0932 0xb7c073835880bb 0xb4c5d485431642))) (q (q (w 0xe441b9815517b6 0x11402e84cd007e 0x6d42488420808b 0x129421e83f30736) (w 0xdfc42082d680bb 0xd741db87b30d96 0x21bc16e841d0a6a 0x2f04022824302ea)) (q (w 0x133427087bd099a 0xb4c0da40e7831e 0x6441987588237 0x1efc050814c82eb) (w 0x5d44ed83a10852 0x11423b87bd0032 0xf6c25241758eb2 0x1ef40ba8971046f))))) (q (q (q (q (w 0x5d63e18725008a 0x1c240ba80870eb1 0x26bc323417581ce 0x2f6c623855507aa) (w 0xa2c1b583730ba6 0x137438487b30812 0x1143ac84cd1782 0xb341bb823e808b)) (q (w 0xfe42e685d31796 0x13840ba89c50812 0x11426687bd09be 0x1d43ac80e70296) (w 0x14343368ade847f 0x117411f818d0e4a 0x1d6407387090f86 0x137211fc0750f66))) (q (q (w 0x114266817500ba 0x8fc00c87bd00ea 0x63424d84de80bb 0x133411f801900ba) (w 0x1743de821080bb 0x100c2868af482eb 0x2f6c5d483d50492 0x52c02e8045099a)) (q (w 0x39c38484150eb2 0xfea022c175031a 0x1344236405d827e 0x3342228a1681cf) (w 0x1122066c8c30822 0x8461e8817581ca 0x3dc0178b8d0f35 0x25c43dc875908ee)))) (q (q (q (w 0x8de1f587bd046e 0x1b0c3cd8c8b0ea9 0x1d6411b8475073a 0x12fc09f84a507aa) (w 0x1344124896d09f6 0x13ac1e787b8846f 0x11d41ce83a9075a 0xf5412484d10f7a)) (q (w 0x8fe1f58477094a 0x1143dc844707d5 0x20b434f8009173a 0x3dc11b87590306) (w 0x92425f813f047e 0x1154514423789a2 0x11d42a982af0786 0x8dc3ba80dd01c6))) (q (q (w 0x1ef425284bf00da 0x1c22036c24909a2 0x1140c8874113ee 0x1d446c40458f7a) (w 0x1ed43b9836f046f 0x1044269806d0032 0x1a7c46c8462847f 0xf942188b91025a)) (q (w 0x19fc34683d9071a 0x20842028a7700ae 0x1b400c87b50ee6 0x15e159841109a6) (w 0x23e434f82371769 0x1b411f87bf00ae 0x1b400c810309a6 0x1ee4266804480af))))))))) (q (q (q (q (q (q (q (q (w 0x1b428687b100ae 0x15e266845a808b 0xa941708a1b0ba9 0x28842aa859109ce) (w 0x15c3dc84110cfa 0x1ef41a187c3074a 0x147c15984610a1a 0x641d087bf0692)) (q (w 0x116022839d00da 0x2d242ec821f04d5 0x1764196823783c6 0xa1e1158b0c847f) (w 0x32166c4f916f9 0x2ec38942d7960e 0x176416682368177 0xb761848382846f))) (q (q (w 0xcbc1958c01132d 0x8d410c42cd859a 0xd26204856885bf 0x119215fc8b9057d) (w 0x22c3ae435f9382 0x24414c82a48117 0x2460e3839d0a26 0x12521b9c8b90735)) (q (w 0x22e444243779172 0xe5e45c8872871b 0x25da1cdc8b912e1 0x22e4008439f9172) (w 0x2e45c800a8023 0x29b21d2c8b91119 0x22e41ab43b79172 0xe3e45c838e86af)))) (q (q (q (w 0x11621e1c8b91525 0x22e420e43d19172 0xf7645c8bce87b3 0x2fd21f2c8b917c9) (w 0x22e40c843eb9172 0xee645c83b88323 0x3621f9c8b91815 0x22e411040d99172)) (q (w 0xc9645c83248443 0x2e621fac8b91449 0x22e400f43f99172 0xfee45c862c803f) (w 0xff209cc8b90271 0x22e424943fd9172 0x106645c848e8807 0x90a007c8b9001d))) (q (q (w 0x22e40a642439172 0x29645c80a4829b 0x8fa126c8b90499 0x3fc11e423f9172) (w 0x1c4c04386f6847b 0x10c608488aa883b 0x1d8c58f8311131d 0x10f63dc872f0fb6)) (q (w 0xfa408f83bb0241 0xcac1f2826c823f 0x42430543bb837e 0x134430544458fce) (w 0x116e03a87f288b3 0xe1422ecc250ebd 0x1af444f8461870e 0x1af444f845c88c7))))) (q (q (q (q (w 0x123e3d385da88db 0x12461c383851041 0x22b447c82f3091e 0xe1449a448f8532) (w 0x248c31e44938716 0x1fa415f872a892b 0xe1411744998e1e 0xa0c1c18665070e)) (q (w 0x1fcc189875f045f 0xe1c1c28c248937 0x10443f444a591f2 0xdcc28f80570ade) (w 0x2d202bc46b1112 0xda402b87e70212 0x28dc184835d0e56 0xe1c1c2822f0702))) (q (q (w 0x1294364865f0506 0x126c3eb875f0f42 0xd0a02bc7a10fae 0x2ae2117c05705da) (w 0xe04185830f0462 0x19a446788670706 0x8bc3f784930d7e 0xcec001877f0fd6)) (q (w 0xe3d087d70506 0x219c1ae82150929 0x19a4467864d114a 0xe140e589ff0d7e) (w 0x8be18982830716 0x16c42c8848f0549 0xa92247c2b30fe6 0x85414c811d068e)))) (q (q (q (w 0x129c0e3825d05e2 0x22b441f848f0a3e 0xe0c32f86631092 0xc4c11787ef0566) (w 0x1f5c14180030fe6 0x124a001c0570f42 0x158402bc7ef08da 0xc3d08387070a)) (q (w 0x84415980568007 0x1e841768387070a 0xc3e385c70006 0x15e222875e8007) (w 0x15c349889d08b9 0x1e841c383850006 0x27fc47f80568007 0xe2c1c280750fe6))) (q (q (w 0x2841cd81b4845f 0x92444f88210fd2 0x1fcc4ff822f0d7a 0xe143e385c700ea) (w 0x8be3f7838b070e 0xbc626788770005 0x5421a3c5630ce1 0x2043eb855105de)) (q (w 0x19a43af80030d86 0xe141c388210d16 0x1a144b5850b038e 0xe1417887e91042) (w 0x8bc3f7838b070e 0xbbc348805685df 0x1a1445e805685e3 0xe1c3618081080e)))))) (q (q (q (q (q (w 0x71c177822f0006 0xe2c17886bd0a16 0x1262117c7ef070a 0x227418880871042) (w 0x1a5c3498a7502da 0x1f5c3af84450212 0xe241c383850fce 0x2374001822f0aca)) (q (w 0x171c3e38229045e 0xfec29b42ef8006 0xd0c2258b6b09ca 0xbc615985650452) (w 0x10241a1c4cd09b9 0xe1441084010fd2 0x534349889d070e 0xbc410889d100ae))) (q (q (w 0xc2b282ed0566 0xdca001c22f05de 0x19740f3858105b2 0x133427380a11586) (w 0x1ed415984230ac2 0xf6c04140578006 0x4ac2c0829d06e6 0x108c2b0865d03ce)) (q (w 0x20e00187b50566 0x20c1f089391789 0xacc2b0805705b6 0x11b44ff405787e2) (w 0x1fbc1c58387070a 0x118c3d040838f42 0xc2420640a183a2 0x1f5c332886d00ea)))) (q (q (q (w 0x309444e80030f6a 0x142c0e383870ebe 0x1fbc1c287a10142 0x74404187f30716) (w 0x3dc064405780ae 0x11f4305872b0fe6 0x1a1446888bd08fe 0xe1c1c288210822)) (q (w 0x1f9c00187b50712 0x1fa400187b5056e 0x11f422d40a180ae 0xe1c1c2841111a2) (w 0x15c3f480a10712 0xd5c05140a18fce 0xf8424f422f8142 0xacc211865d00de))) (q (q (w 0x1fcc4ff87ef147e 0x2084342896b045e 0x1ed41c58387070a 0x134402b87e90006) (w 0x2d202bc0a10492 0x1e842c3872b01fa 0x1162037c387070a 0xe144108685117a)) (q (w 0xfd2050c7e9070e 0x171c3e382290276 0x3dc02b80030f6a 0x28602b82f90142) (w 0x1d7c268806f0fcd 0x6dc32e406f8142 0x2d43d081b1005e 0xe1407b85c70f8e))))) (q (q (q (q (w 0xc3da875f070e 0x3e2050c05705f2 0x309434581b78506 0xe1443b87a1012e) (w 0x1ed43eb875f070e 0x1be050806f0006 0x18641c1857f030d 0x7341c040a18cd2)) (q (w 0x20413a86690eaa 0x1244361826b0d16 0xe1c1c281e30452 0x15843f487d70ebe) (w 0x15c2e387c700de 0x6da037c0030f6a 0x2d404b868b01ee 0x1d7c03787a1184a))) (q (q (w 0x1ed43eb8387070a 0x1334540406f8006 0x19720dbc06f016b 0x2a0c169839907fa) (w 0x6dc22b80830fe6 0x1ed403784cf06c2 0x15c2e387c70006 0x19a416e8be88007)) (q (w 0x11841cc868b06e6 0xdec3f9839f09ba 0x1bc02b84cd0106 0x1f5c1418003036e) (w 0xe03781d10f42 0x6c40a981570349 0xafc277405783c2 0x1a6c4d984110e4e)))) (q (q (q (w 0x171c3bb813f09fa 0x227c35f861915e6 0x31bc49086bd0d22 0xe8428488290d92) (w 0x1d452b8521038e 0x2fbc27e406f8006 0xafc0b587270852 0x20e03a8a570b8e)) (q (w 0xc9c03e8a77066d 0x20c27784ff0822 0x1b84637892100de 0x20a444f86910d92) (w 0x14841d085090d7a 0x31422b8a57004e 0x1ddc3bc80750f8a 0x171c0e381e100ae))) (q (q (w 0xc28082f90362 0x1ec2ba8a2080df 0x148427784ff0822 0x744013807514ae) (w 0x2f443b1407b868e 0x1fd404d83a102a6 0x744323841102de 0x15541ea808104ea)) (q (w 0x5cc33886c304d6 0x1bc03d82290412 0x140417c85630362 0x1ee5ad818080df) (w 0x2041c98acb0149 0x31626782428107 0x2a0b5c4550ba9 0xac413541b7884a))))))) (q (q (q (q (q (q (w 0xbe42b1822916da 0xe041a88c18839b 0xc2432f8301060a 0x9d40c2883b105a) (w 0x8a4361826b0102 0x158c0f18257001a 0x185428f864e845f 0x24841ce8a330a36)) (q (w 0x340f1822f165e 0x90e2b182570b8e 0x90c14ec06f1455 0x734017809c8563) (w 0x6c415880570d86 0x1e1a0e6c24305f2 0x54c25581571686 0x73443d80b1015e))) (q (q (w 0xf540c28615113a 0x1b0c0b9826b0102 0x6c42b180570452 0xf8a057c2f9053a) (w 0x304c13880a50556 0x27244ee808101ee 0x13342778aa70822 0x78c2b183471502)) (q (w 0x8bc03a81cd0b8e 0x18bc40e40af815e 0xc6c19085e30c4e 0x21b461782610462) (w 0x1f343bb828312de 0x20b431b865f03f2 0x295c0fc81850c2a 0xbb42e38075007a)))) (q (q (q (w 0x2be28080af000a 0x1682058c4d11635 0x3ec42584d70aee 0x2b840ad4153862e) (w 0x7e4002415b8982 0x1aa20e6c3470b8e 0x11cc1d48243812e 0x173426c83b7074a)) (q (w 0x151c29d842f0042 0x134443b85db000a 0x186a010c3db039a 0xac60408b31032a) (w 0xbe216ec0970dcd 0x1b0c586817303ca 0x10cc25e42ef8ac6 0xe6c158432186e6))) (q (q (w 0x4cc1d4804107a6 0xc8459888791626 0x2524177800506c2 0x7340108bdb0102) (w 0xbbc002824309a2 0x13440e680211292 0x1b0c28c40218102 0x10604086a9034a)) (q (w 0x90e16e8097032d 0x12fa0a9c48d02a5 0x171c3bc843901ba 0x151c1ad42ef89a2) (w 0x1aa40ab894901be 0x19c42b18005012e 0x37e01084d105de 0x2429185470981))))) (q (q (q (q (w 0x134401080df022a 0x14f41a785d285df 0x170c121432185de 0x2e41e583c9186a) (w 0x1e2c15881950842 0x2d1403f8b310102 0x137421983d88173 0xbf405c82d301ce)) (q (w 0xd8417781550642 0xa408a84d10ac2 0xbc0028b31021e 0x19c401080df006e) (w 0xde1ec84dc8053 0x2f642f482a30a59 0x32fc0a940b98006 0xb4c01b40e78006))) (q (q (w 0xed405c80e70f96 0x21c04683730e16 0x25043a18395134a 0xfc5a3836b0eb6) (w 0x1d452b87770f9a 0x5408a810f0052 0x13442e3802101be 0x8454181cc8043)) (q (w 0x2b2c1fc402189a2 0x158c114823b16de 0xde0dc85aa8053 0xbdc6148053019d) (w 0x186432689f91432 0x17645bf40538006 0x3dc182850c8173 0x7743d4851a819f)))) (q (q (q (w 0x37e29785d9065e 0xa92073c2b31409 0x71c15984a7125a 0x20fc17982f50532) (w 0x27440a6410f9146 0x158415984d10aa6 0xeb41248474829b 0xa2c01941b989a2)) (q (w 0x6de1dd81b6839b 0x1e3a0eec29b09cd 0x68e0ce81a3058a 0xe7415981d90a39) (w 0x5bc5968981075e 0x185444e80870bb2 0x1c4c519882d0d3e 0x105c14881a48477))) (q (q (w 0x12b428e81b1048e 0xebc1ce83d50566 0x5bc596841d1302 0x227434f84ef0476) (w 0x21c5198615105a 0x1d243898075028a 0x9c2ec87630f96 0x8ee266801309a2)) (q (w 0xab410b8b6d02cd 0x6c429b81a505c2 0x59e2ec82b3095a 0x205c3a6847d1391) (w 0x1a7c535846e8487 0xa6634588f90c32 0x278a121cb330485 0x11f41d0814506de)))))) (q (q (q (q (q (w 0x1c5438587030dfe 0xc121808702d2 0x5bc26880270532 0xdbc0fe42a3899a) (w 0x1db43a9870108fa 0x134401382a30ed2 0x7f600184cd02de 0x7f415983a302cd)) (q (w 0x8ec266801309a2 0x13b428a823e82cf 0x8fe0dd84cd0026 0x13f412180871241) (w 0x2414128800c8487 0x274c50c839d06d6 0x186448d8921010e 0x95c26d86ab0d4a))) (q (q (w 0x5bc12184fd09fe 0x9c27e8299004e 0x5bc11d801309a2 0x3603a8167099a) (w 0x304a0b3c71b0e75 0x8ee0438adf16e6 0x1d8c38e841306a9 0x1f6c1918bd68487)) (q (w 0x1e8c403882d0cbe 0x90c07e807506aa 0x134401384cd001a 0x294a121c4cd02de) (w 0x1d6c2e381fd0b8e 0x18640b3823b0ec6 0x3403a80270d56 0x1cba0b3c4d1099a)))) (q (q (q (w 0xf1c0b38243133e 0x3426684d100ea 0x3f40b789dc82cf 0x1c2c38086ff028a) (w 0x59c38980bb0dfa 0x134401384cd001a 0x1dbc102826c8177 0x108c4494167865e)) (q (w 0x51e16383e7028e 0x7f6040813f0051 0x2a11dca1913f2 0x90e21283bb1536) (w 0x6e401a83ad0255 0x6e611184ae806b 0x2da2111c2571315 0x8dc0f1828d0d32))) (q (q (w 0xd7429442378bb2 0x14a44178a1884a3 0xa6616185da851b 0x132a151c0030bcd) (w 0xc33b42a58006 0xac600185dc855b 0x32fa161c0030779 0xc2f042c58006)) (q (w 0x2a600180a885df 0x7da012c0030049 0xc1b741f78006 0x5ee001817a85e7) (w 0x8a140c0030501 0xc08940238006 0x3b600180ec8227 0x47a066c0030199))))) (q (q (q (q (w 0x28441bb40038006 0xbde2688552823f 0xda190c5630a2d 0x134413e40378ac6) (w 0xc9e2b284ac84fb 0x2f2167c0fd059d 0xa2c65440bd8ac6 0x11a44fc433786fe)) (q (w 0x186411d43478212 0xd3e08484670d2e 0xa1a8c249097d 0xa7c1814003862e) (w 0x128a14fc2b707da 0x15e42d943618212 0xbc585436f8626 0xe843a68184805f))) (q (q (w 0x44a1c2c40711e6 0x4840638467003a 0x192c30185f10d22 0x91a00ec0fb1446) (w 0x10445e540c7979a 0xe8423f88328227 0xe2623e8852870f 0x2c2a1c5c22b1979)) (q (w 0xcbc20f406b80d6 0x59c1df425584aa 0x9cc103801e8727 0x26b41b9401f84e2) (w 0x156c18c420789a2 0x7fc105851a8737 0x19a412885d083ff 0x136c42786ab0b22)))) (q (q (q (w 0xcac61b85c08417 0x134400c802704a3 0xe9654d80748747 0xdca1d4c4d1078e) (w 0xeb60d780b918ae 0x49416080e3025d 0x1404b834b0aa2 0x143403a8729075a)) (q (w 0xea460283930e3a 0x11dc16885a30b4a 0x38e39784d1078e 0x26ac5d389691809) (w 0x134403a83c6825f 0x11dc071812e8727 0x10ea071c4d1078e 0x4be5aa84b9123e))) (q (q (w 0xa5c25b89250b81 0x56411043a9886a 0x88412188928443 0x18fc1b8802d056a) (w 0x6401381670746 0x13441e380e308fe 0x90c0d443a388ee 0x884016c02d056a)) (q (w 0xf1c1c982511942 0x6a61d1847709a2 0x32845d381b91821 0xf1c0d4807508ee) (w 0xc520d4c4d10746 0x20b42d1865f075a 0x59c16787db0f72 0x6a44d5876300ea)))))))) (q (q (q (q (q (q (w 0xf1c23b83a30fea 0xf1c05180e309a2 0x39a051c47709a2 0x23ac00240e38bb2) (w 0x8a45d98bdc81cf 0x28e26680a282cf 0x20a0d4cc8d0009 0x14388813f0452)) (q (w 0x323456f8183030e 0x13443b08027128a 0x8c43641b98646 0x2e40028cb30e8e) (w 0x9c1f58a950246 0xc8c0dc80f70fee 0x48e26887ff0fb2 0x48c0dcc2330ff5))) (q (q (w 0x1fd43ec83231536 0x48e26887ff004e 0x26cc002813f00d1 0x94665c8243991e) (w 0x28c403876d0faa 0x59415243158b8e 0xeac425884f07d2 0x2bc00b842b0aea)) (q (w 0x13bc27e87cd18ee 0x213a057c3230b8e 0x28c52c85750822 0x22f40ae42a58646) (w 0x323c002415d907e 0x198c152876302a2 0x28c191815d0c26 0xb5c18a80af02bb)))) (q (q (q (w 0x2302057c4d10146 0x1f5440b82430742 0x293403e42a58eda 0x13bc01e8a2b0b52) (w 0xa9218ac5c70146 0xe4e05185c702ba 0x2d6c1d1c411074d 0xc541c987db0eba)) (q (w 0x134405180af054a 0x2efc11640af8b8e 0xce405c80050822 0x1db405183eb152a) (w 0xc5654d875d02e2 0x1db418a80730ed1 0x3dc07e8c130ec6 0x134409185c7015e))) (q (q (w 0x22f453f40af8146 0x184c36581239146 0x1db43ea87c30486 0x90e2e3850d0032) (w 0x7429680ed1371 0x1f340b18153062e 0x13bc1b584fd0eee 0x22c3ed401d8b8e)) (q (w 0x1434121801d02ba 0x134405180af0032 0x186430281f6803b 0x277435581490cd2) (w 0x89408e408b86aa 0x3a413e83fb0aba 0x2be00384d1090a 0x352076c39d03fd))))) (q (q (q (q (w 0xc9c00240d58646 0x108c363811d971a 0x54e3b682b3015e 0x54c40b83a10745) (w 0x13443ff876d01fa 0x51a0a9c01d0146 0xadc17682b3126e 0x6e426880270a9a)) (q (w 0x13443ec8323003a 0x594068414782a6 0x18644d981870682 0xeac42586eb0886) (w 0x10a427385910b66 0x34607e8323002e 0x28c26882d714a6 0x20243c7808a82bb))) (q (q (w 0xc8c11984110fa2 0x2934233416381fa 0x51c0ae81628373 0x7de051801d02a6) (w 0x7dc20886b10ed1 0x740a9814702ba 0x1d7407e807a83ef 0x57405184d103ee)) (q (w 0x1ee00e8153028e 0x35452982330ed1 0x554014415d8646 0x2c1c0288031000a) (w 0x54c00e807b02ba 0xffc1b9407b828e 0x108c4e882d90f0e 0x176415980af09ce)))) (q (q (q (w 0x13440dc87f4828f 0xe840a3880282a7 0x35400b842902a6 0x74051876301fa) (w 0x201c19184d10fea 0x22d200bc07b0fb6 0xe744fc824b068a 0xacc08787af0c26)) (q (w 0x1ee18b80ff0bb2 0x1bac370864d155d 0x3fe1598af881ab 0xbd426b801b0005) (w 0x1814326869f0242 0xe9c34b88c30292 0x3fa001c24b13ca 0x1044045401b8bb2))) (q (q (w 0x640518abd0117 0x1eec3b984d10a1a 0x1ecc00b87590f62 0x22c3b640ff802e) (w 0x22e40887970faa 0x28c26880d102c5 0x294c479818081a3 0x28c55e808b01a2)) (q (w 0x13442868019003a 0xa9c24b408b802e 0x1ee18b807b0036 0x1f743e28b5b0005) (w 0x134403d83170ef6 0x28c04587e50eba 0x74268850d0032 0x2b6a001c0ff002e)))))) (q (q (w 0x22e09f80050772 0x3464d98c8f059e 0x1f0c26880190cda 0x5c00187b30eb2) (w 0x296052850e81ff 0x1203dc07b04a1 0x159c11d8a1905ba 0x28c55e807b054a)) (q (w 0x13442868019003a 0x3fc001833b002e 0x74051807a8243 0x5c268850d0032) (w 0x3dc0ff0006 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,74961665961857012397252633),(2,1425454),(5,98967590600839),(6,1004404981955240080),(7,8006805772276635861106),(8,98967590600851),(9,123160269013145),(11,9150593989484297256985),(12,14362787926),(13,4685788799547349843983141706326038),(14,9150593989482216579097),(15,8781483443984602022030),(16,14429347855),(17,11843354685858535620637),(18,15238852603523117629471),(19,14362820694),(20,102816082509966),(21,113648177664765879021682744),(22,75262569089056128630063242),(23,8523238036351483240583),(24,9597501504),(25,468412847374868494),(26,127008022519922),(27,1035927981665935533),(29,337597330872685196375414577780280005869703),(30,12483190848),(31,122058274218099),(32,842253403929231375),(34,6863008513227921547287),(36,9150621010532305518689),(37,2398324453952106733582),(38,1116995523670302840),(39,1121522762932101234),(40,122606016413760),(41,8782565635006407006921443971874822),(42,1121523863114915993),(43,1017916332405285031),(45,16624574865262352122691598),(46,13556670491),(47,1121499123834839191),(48,96722773211589328304087096),(49,111611974123661),(50,842266599142613106),(51,74961924229805188339589286),(52,1116995523670392952),(53,1040432131384664214),(54,118209714733110),(55,100617058934887),(57,4464630036426218209367),(58,2039994),(59,9003029023752843591794),(60,12618608874393092939858),(61,614088083216777092492981166105),(62,12618117938603604238358),(65,552177781260472708926049345551),(68,463918594066341905),(69,102815611863067),(72,4949479931739378680936744920473622),(74,914284052750712846),(79,11678122127),(80,1072128011564514447572909416470),(81,14966521945),(82,8228090128972570042510),(84,1072086299564922611997169934350),(85,292764765259120671),(86,65288783350142316842197135),(87,1040454121751142514),(88,118210788769881),(90,1892577),(92,1004405533657391273),(93,122608030023824),(94,788224504065474699),(95,8523400165387843002538),(98,123709487816849),(99,1071967774069588136),(100,1121496924475826326),(101,1292635909137113144),(102,1022573837736269407869653934114),(103,963871486468358167),(104,1288132303603884057),(105,124257498996850),(106,13909110774745033596950),(108,828762948831117480),(109,824242854582894678),(111,9187519002831188582569),(113,9187519002831322685554),(114,124255217016946),(115,1121523314097201198),(116,1040449172807925874),(118,1071983716786839623),(119,12323465468970580385872),(120,108207347195519275251580986),(121,166035919855658),(122,8486344547653704138899),(124,130872972157190267312922638),(127,74961665961838317008240665),(131,1818670),(135,127247965455200005283831830),(136,126450682683407),(137,999914572506980366),(141,15101255794),(142,614088083290167721783437025302),(143,999918428717990041),(144,614085967559379492932245774361),(145,127243685661941273557655574),(146,950359589014364275),(147,95661874176031),(148,11677474865),(149,127006881923186),(150,136904365752434),(151,71939314357201057934057586),(152,14898421775),(153,999917328266371207),(154,6899883960038326525966),(155,100957481153740240270385162),(156,123709622001779),(157,124257364730029),(165,819734300642762767),(166,127008022642802),(168,1441254696840339512),(169,4543811909049043669126728544354326),(173,999910180434182282),(175,14295646322),(179,1121515067021893807),(180,1116971880478400527),(181,129756936446140),(182,3210102802481504575502),(183,15033565265),(184,1116976274834137118),(185,124258371461295),(186,124259243548786),(187,71939572589096243238879400),(189,130869909614858717284810783),(191,74961333740315296645193758),(192,436897548205604886),(196,136904634196149),(200,123709957546129),(201,237499880882190),(203,1116976276981882910),(204,1657403834689257502),(205,468427693466714160),(208,3209985700644520189978),(209,196828017123363),(210,91819019944070),(211,94018043199622),(212,157241839968278),(213,124804368777350),(215,13758849199),(216,15168037003),(217,92918531571846),(218,14497276018),(219,1121499123834781831),(222,100948995705517228201410630),(224,69520134538887693346193522),(225,238048629981231),(226,23757471843),(230,468412848515719182),(231,6862796847897752903769),(232,1843375),(233,10847144912192706764806),(238,127007687352434),(244,71939609680754869359984774),(245,1450157),(246,1035927981128999046),(247,6899870498174692049030),(249,614087780985137541250898649135),(252,102258474082319),(253,999918428650815603),(254,102816081469455),(257,828762946549137542),(259,968390482211733654),(260,129757540212911),(261,36573585108053584224124983),(263,1013393482733314071),(264,1017931725769457778),(265,824258247879999602),(267,124258908258418),(268,1342104577746755594),(269,123705326968862),(270,136903291977842),(272,102816619495563),(273,8486326530504804843567),(275,842273745968218226),(278,1098931641298460719),(279,8523238035801189376026),(283,4685788804385340815992210404475027),(284,12618117929805699014681),(285,10552379879505288159263),(286,11437526309087280939033),(287,69823694168371856646807667),(288,828762948696744074),(290,8560117965864955469854),(291,1071980969685581992),(292,14430134386),(293,12618009843414642122777),(294,1121514518406955189),(297,111611772813446),(298,136904701305001),(300,130845172359183),(301,1121530462734835865),(302,1360122824748253222),(306,1504258906229301265),(307,783679667382247446),(308,100617462112370),(310,1121499123901980838),(315,113643491624268673533354039),(317,96768768483467),(319,1482931),(320,130869909614858166656557073),(322,13577920657411319267376),(323,8781438403038579638406),(326,36573216069578322816000014),(328,99517816004722),(329,11879694480),(330,6789194545579405934697),(331,136905640812658),(332,999901933895573618),(333,16443154546),(334,1035930181158953075),(335,846779546632380530),(336,6973549339143292837902),(337,1823976541990764550),(339,103669853657478479611355161),(341,100617461899411),(342,1837523629186318408),(343,134154512908402),(344,1751918947952836614),(345,15504007282),(347,102816619585650),(348,100617327632498),(349,134152969150578),(350,4464575984433455562766),(351,15100747921),(352,819754100241612915),(353,14351814606019314769930),(354,15052993577442286829597),(355,842271545871089778),(356,113648177664786774172270688),(358,75264413961638925955424428),(359,10552379876206753079321),(360,16712114290),(361,15101272279),(362,931042139757982528364947710013),(363,1040454674191671360),(364,16443416690),(365,14295916658),(367,1342132616232787978),(368,14161174642),(369,1103499570611110003),(371,1103506167077249194),(372,31435871731103500308176927),(373,12013895848),(375,17530678889124769464139782),(376,1040434330475028594),(377,282281462375986494279235420183),(379,118761685434482),(380,15436898419),(381,4464634540573453647919),(382,842273197487636595),(383,74959009090224561028718622),(387,1017928977057505394),(396,16712040562),(398,842273746773524594),(399,1121511768218574962),(400,96218878451854),(402,67404514359064042112540687),(403,1117019716348928135),(411,96723215973965195295293489),(414,15839436914),(417,15101264080),(419,3210102802481504575514),(420,202324166148200),(421,842270991215616031),(422,2398328961401300049958),(423,56523738823774312923062303),(424,122060220350578),(427,136903762042994),(431,3579064714901121007638),(432,3800466176180469620753),(436,16711852220),(437,102266796138550),(439,7626953570371634206016490975977494),(441,14228750536),(442,1121515066753458290),(443,119311441690777),(445,123709421101171),(450,827030392925076498823437172750),(451,3800466176178858958862),(452,1292599620019085392),(453,130857722830987),(454,15100805274),(455,136353670561907),(456,136355281313907),(458,14430150810),(459,8191322754810400415879),(460,136904634466517),(461,16711786610),(463,136904298930380),(466,2039981),(468,9187482970184066965618),(470,75263860491761620880842921),(472,128108541304966),(475,136903762043084),(480,4464503917490280275982),(481,136903761952921),(482,292764765259087886),(483,1117015867252736089),(487,53332220133446),(488,98968060395688),(492,123709286916241),(494,842273747646120104),(495,6530440169056389742606),(497,6863013045421294633075),(498,6899911046515666509959),(501,8523238036351483216022),(502,842274297670066290),(503,846779546565165170),(505,98967590625448),(506,67404514350054094482522262),(507,128108541313191),(508,8781460923237484789902),(509,98967590600871),(510,75263823593769874975285383),(513,6899906538517992513686),(517,554643081245571708445241385007),(518,842274297670320242),(519,28790497368),(524,1121495274805854322),(525,136904768422002),(529,124257096065138),(531,202317387800593),(534,1116976276444995614),(536,26296534919090934823247901),(538,1121511768487010418),(539,8338874179505261527154),(542,8486511180288684195887),(543,69521499733015900289843230),(547,23624097889),(548,14429667442),(550,16711647346),(551,136903694680178),(553,486424495964504081),(555,126458267099283),(559,4464580488032076292121),(565,118211258835059),(567,86447346691911527884062751),(568,21542740056),(579,124257096343666),(581,1121520564311597170),(590,74962182506741865597026439),(591,127007150391410),(592,3800425643783286415385),(593,3800466176178858934289),(595,127558852329586),(596,8486470650642897944723),(599,6936818044912748806259),(610,1657384043480096815),(618,16711524466),(625,8486502191785355919569),(627,134155922456690),(628,136351992602781),(631,123157785501792),(632,69520134534379144305754226),(635,2398346976348290105366),(638,12483190814),(639,9150593984536695955545),(642,102816619536498),(643,842273747041992818),(646,117659959230487),(648,8486502173637977514081),(657,6899902032168378056819),(658,12147990642),(660,1441218405574606903),(661,238046347968526),(665,136355080093864),(674,1445774783236685846),(677,4464575980584493694990),(678,102816619257970),(680,436889847865720846),(683,3579082725447916797974),(687,1504258906900848654),(697,136351656124446),(701,1004414329884655786),(724,9150422813657874776121),(732,15168282811),(738,100617193595030),(743,1116994974383554617),(753,14315123789751604543522),(754,3579060207452397428761),(759,468418346074177584),(764,2398342467800860409870),(765,3547409),(775,828762948495417479),(779,1117015865104793657),(780,3547423),(782,14794739135668052885538),(785,26576044090),(787,3186983),(788,1071980969685639307),(791,3186987),(793,3984965130019792044046),(795,3481903),(797,3837283081693209870350),(802,26844479546),(812,13872496542762075086873),(813,13208332681419566800943),(820,3547457),(822,1292599619347816473),(823,27381350458),(828,3252579),(832,3285347),(835,360328654200455182),(844,9866182799),(852,80273610948638),(856,4464575989931013840921),(859,360326455177199633),(860,824258249356419210),(864,65289410679054060817121415),(865,102816082608270),(867,1116972981198831736),(869,136351656902713),(870,468410099132923921),(872,9150621011629736198200),(882,1771099123350428106766),(888,1035943925054292115),(889,176478864670768),(899,96218878451851),(912,684627416971264024),(913,1417373),(933,79169199677470),(934,1035930179346415643),(939,1004398935513636999),(951,1121523865061089449),(952,999917878962176135),(958,80273610948672),(963,1008886590141939808),(965,123151745146895),(972,4464575984982204809263),(974,9664077871),(979,122601989398551),(996,8265105217604838694970),(1029,1035926881885814886),(1041,7932924198948072251536),(1043,13577587343758350671952),(1044,3383655),(1046,3383583),(1049,3247018808625449869326),(1050,1117019166458323040),(1053,2398328957551734112270),(1055,3449209),(1058,9150593986187708997784),(1060,3383599),(1063,4464634536726706651192),(1067,136349642858551),(1070,8375664084311025746090),(1075,11142297321521979711530),(1078,175926222979119),(1080,94012136865822),(1083,1818799),(1084,999917328803635350),(1085,842269348726972551),(1086,9187442420744721891414),(1095,2398346971950243561486),(1099,3514721),(1102,3481935),(1103,3514703),(1105,3449143),(1108,12322888965331752198158),(1110,3383607),(1111,36574286156372784414244886),(1115,2066283060076048801814),(1117,119311240405195),(1118,3449175),(1119,2810143),(1121,3383639),(1123,10588822942266880737311),(1127,3547439),(1132,9150593984536427307062),(1135,74961665606027007807062046),(1142,824241204979908742),(1143,842274297670353043),(1145,126449676247070),(1147,2398346971951317434382),(1148,3383631),(1155,1040432130981970062),(1158,1612355193964904486),(1159,2398328957551734079502),(1162,1771099121151404851214),(1165,3481969),(1170,102816753819802),(1176,2398346971951317467150),(1178,13208332681418425950255),(1184,102264782872600),(1186,1292599619414925368),(1193,122059885076627),(1194,1933493),(1196,436897546729095215),(1198,1540205),(1199,892989),(1203,8486502191235264069766),(1204,1999021),(1205,3449191),(1210,747680009636225049),(1214,292764764185214993),(1222,18438295717155610424459286),(1223,2066283060076048801817),(1228,15089887047994768236578),(1229,1121530462131003561),(1230,842273747645841542),(1232,3800281511003024515097),(1249,3579064714900986707990),(1252,3579064711049407315982),(1260,100616656593031),(1262,3579064711049407315990),(1264,202317388120161),(1265,3247018808625449877526),(1266,3247018808627060531226),(1271,6973162020228349214734),(1272,3247018808625449869329),(1276,1288077325875011610),(1277,75264635322574957228515506),(1278,53332220100622),(1289,968374537145409671),(1292,1288077325875011598),(1301,126456320385126),(1319,15101264032),(1321,15503081502),(1322,1121530462130856089),(1323,136351925076083),(1333,1585333595798167632),(1338,8782872670736649928469865226821654),(1342,8781474434036232544391),(1344,1892574),(1345,14899699851),(1350,1121496924475957398),(1351,8781695141208057913558),(1354,1515701),(1355,136904768413877),(1357,1532077),(1358,16376094901),(1359,16711639221),(1362,1121523315305160857),(1368,55012581810496695578968118),(1371,116009685147786),(1376,102816284008602),(1380,8781672607813335302286),(1382,819754099772031030),(1383,12550750365),(1388,240186967199489090452912824335),(1391,157232243326993),(1394,53332220133390),(1403,5608467799828595679289),(1406,98416425255046),(1408,292766963208470545),(1412,837768498281513018),(1413,1040432681274695830),(1416,11031603344631304355874),(1420,1441278886633021500),(1423,8486511180284925698087),(1428,16376094893),(1429,130857051988138),(1430,38484987559953),(1432,9664061455),(1433,1504258906229702670),(1434,202317119225873),(1435,102816284008587),(1442,4295352335),(1447,98967590600734),(1448,98967590600768),(1449,824256600088977543),(1451,8781690634858845749382),(1453,126458199072832),(1456,1071958427885191337),(1457,8597218688323166732438),(1461,130857051840685),(1462,15168037037),(1474,27649646680),(1476,117657945956491),(1477,6308998163283954548750),(1478,436897545520930838),(1480,23623114844),(1482,13577348633185682464815),(1486,999914578480693394),(1487,136905036882101),(1488,6936818041062713122950),(1489,1771099121151404851217),(1497,134702725243055),(1498,23623114840),(1499,1008925627905581208),(1502,1121530462198112440),(1505,819740354534367366),(1507,75264635318068610969821394),(1509,999914571366129678),(1510,124806650757288),(1513,1693419988130259000),(1526,9187482952041386860713),(1529,1040432681274720431),(1532,968375087236694151),(1537,102816485359770),(1538,810742502202212376),(1540,824254950418882710),(1544,1008905284121591904),(1550,9150620988537844391975),(1555,12322888959833321889823),(1559,175926223011887),(1564,216198623187427350),(1567,292764765259030550),(1571,12550791325),(1575,91284893901607603404111910),(1577,1040432681274515591),(1578,6863017558368784269427),(1584,8781690634858845749391),(1591,202317119365137),(1595,53332153016342),(1605,100059182391311),(1606,157233317142550),(1607,1288077325338140697),(1620,9150404794861318774800),(1621,486442090432528431),(1628,19261038680)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2553224 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x55425080290009 0x6401880510fc2 0x28c090807b09a2 0x1ee0018017003a) (w 0x294c47982a70495 0x6400e807b0eda 0xc19d801709a2 0x10a4048400381fe)) (q (w 0x6e00d84e7094e 0x200c1d081530fb5 0x16d42c8851f0036 0x1d8c3e580d50cb2) (w 0x6a200dc807062e 0x140c401407b8476 0x43c2da823d0472 0xc5c41f88a3117a))) (q (q (w 0x1d8c03d801a8123 0x1ee440380910c26 0x74051850d0006 0x133426880170032) (w 0x2fcc0178afc8007 0x13441f58b8904ce 0x1334397871d0146 0x1cc39a40179282)) (q (w 0x1cb439c80a30037 0x19a00ec00309a2 0x13440f1822910ba 0x2514646402f9536) (w 0x5c184802f000a 0x28c4a08a9b003a 0x1334397871d0e72 0xdbc23240178006)))) (q (q (q (w 0x7641f88a3117a 0x2464a0807b0c26 0x28c04880170e49 0x1c7439c84d10e5a) (w 0xe840c040178006 0x108c08e87208123 0x24439a82b3015e 0x1cbc268872d0146)) (q (w 0xc38e8003099a 0x1a8c5da40d5802e 0x24439a810f01ff 0x5c06a87250d96) (w 0x134439687390146 0xc39484cd0e5e 0x26741298628802f 0xf941ee82b505f2))) (q (q (w 0x1764067830307d6 0x246268850d01ee 0x28c01789590009 0x143439484cd0e5e) (w 0x2a6c048830909a2 0x6c00180171282 0x1cbc39c872d0146 0x6e2688003099a)) (q (w 0x35605781e715ed 0x35439a841105e5 0xc2406783030572 0x1ce4396871f0146) (w 0x3dc00184cd0e5e 0x6c26880170a1a 0x108c24e8720819f 0xc2ec82b3015e))))) (q (q (q (q (w 0x1a7c066884e815f 0x2bc39a8bb50822 0x1c7c051801b019e 0x1334397872d0e72) (w 0x5c28680f70006 0x22c4ee400389a2 0x9c0518411171a 0x1fd400c800301be)) (q (w 0xfaa00bc4d1099a 0x6e013801910fa 0x1fec5c6806f0009 0x1fd400c80a3002e) (w 0xb200bc4d1099a 0x6c11081bf06e2 0x9c00c800304aa 0x21f4048401b89a2))) (q (q (w 0x3dc00d82f916d6 0x6400185d9002e 0xa00bc4d1004e 0x374601401b80ea) (w 0x3641ee83eb0406 0x13442ec81b7059a 0xb612a822104aa 0xfec4058325070d)) (q (w 0xb3a045c18901b2 0x28c016808b1972 0x5c00183a50006 0x7f4002408b8036) (w 0xe84250883313c6 0x22c1d2802d1006 0xc05184cd0036 0x342045c01701fa)))) (q (q (q (w 0xa057c0a31972 0x48c30940cd953e 0x1f6c3dc82cf0622 0xe9406680af1822) (w 0x22c266801b0006 0x5e051801701fa 0x25a411381b70231 0xb4410e84b705c2)) (q (w 0x6401382b70006 0x3a045c01709a2 0xdd454b8bb7079a 0x133400184d10832) (w 0x122c13489fa801f 0x176416680d9052e 0xf341b940cf89a2 0xcac5db85bf05b6))) (q (q (w 0x202c1ba8297063e 0x133400184d1019e 0x122c15d81aa819f 0x3042068c54d052e) (w 0x3440088041070e 0x33c03a854d036e 0x106a008c4cd0006 0xcbc03a826d040a)) (q (w 0x5c04580030022 0x33e15b812e8023 0x5c2ec80110036 0xc1688b288023) (w 0x12c44928bbc81a3 0xea421a8451096e 0x133400184d1052e 0xfcc2bd824681ab)))))) (q (q (q (q (q (w 0x3542ec8bcd07a2 0x22c0578074821f 0x2a3c07140af8006 0x13442ec852f0566) (w 0x141d0834e81c7 0x2bc3dc843d1006 0x1d400b810f01c6 0xc0458011099a)) (q (w 0xc03a80d10146 0x75406c4011802e 0x33400d401784da 0x22e1d280028037) (w 0x17944ac839d01cd 0x37c3ac83110822 0x13343b1808b169e 0x13443b080030146))) (q (q (w 0x22e008875d0036 0x270c286832f0121 0x1d41d28b4f0822 0x13343b1876111e6) (w 0x4400180a30036 0xa00dc4d10116 0x8b4002409189aa 0xb44007804f17da)) (q (w 0x13343b180030146 0x6c008875d0122 0x10442f2400f8116 0x13343ac876311e6) (w 0x44268800f0032 0x143403d400f8116 0xe9401686190e4a 0x28c5da80750d56)))) (q (q (q (w 0x1344396872f0006 0x12008c00f0e3a 0x27f41ea809702e6 0xbe41d08075079e) (w 0x28c38e80110e6a 0x1cbc268872d0006 0x35403a401b801e 0x25c5c5402d8006)) (q (w 0x140e388ef01ee 0x6dc2068721151a 0x1d42a682b7002e 0x1c740018c05065e) (w 0x1d200bc00f005a 0xc2ec8017019e 0x186403d40178036 0x143423380750d2e))) (q (q (w 0x1cd41d080170e4a 0xc051871d0022 0x133400784d10e5a 0x2c2c08582868007) (w 0x204184890718a6 0xc2ec81870142 0xd7458c400f83c6 0x4fc6298ba10046)) (q (w 0x1d1c117802f07ea 0x1fdc3b087d90fea 0x2a6c11480190ffe 0x4c26884ff188e) (w 0x9d44f740118006 0x314c04080f71742 0x241c1fa80bf027e 0x8a416b822f005e))))) (q (q (q (q (w 0x5e54d80030026 0x55c0ac81e50349 0x6e02680690d86 0x20b432f861702a1) (w 0x5c46c802d8476 0x134427f80030026 0x6c23e87630fb6 0x4c26884ff0022)) (q (w 0x5c3b040118006 0x6e2688019004e 0x1ac1f182371611 0x1aac30c800f01ee) (w 0x5c11f84ef176a 0x4c26882d703c6 0x3fa007c5c70006 0xdac52b803d003a))) (q (q (w 0x4fc041814a802f 0x8a40c1818700f6 0x5e00b8cb9009f 0x2b34035cbb31539) (w 0x2e1447c841101de 0x4241b582291536 0x743314017802e 0x1ee43e581510212)) (q (w 0x5c40387db0c2e 0x440018013001e 0x270a007c01b0b8e 0x104407b83dd01da) (w 0xbc20180bf0602 0x21c400185d903c6 0x13f454d85c704ae 0x15cc2388150802f)))) (q (q (q (w 0x1d743b184fd002e 0x4c008801b001e 0xfec630400f8006 0x2a940b383f9179a) (w 0x1d41d281af0786 0x4c26885d9001e 0x32c027400f8006 0xd7a008c4d10032)) (q (w 0x255200bc9dd00ba 0x36c201401b8ab6 0x7600184d1004e 0xc62a832d1611) (w 0x134400e8018805f 0x2c240ea802e803b 0x29f404e86c2805f 0xbc11480570806))) (q (q (w 0x6c400185d90d72 0x1ec41b0870a805f 0x1a64291405d8fa2 0x8a40b984b90052) (w 0x7401782f900ba 0x4c5b682f90362 0x3c2e382f90006 0x21c41a81cc803b)) (q (w 0x1f6c40187130742 0x3c268801d0fea 0x12e443d81ee803b 0x4ec0b980570806) (w 0x4c14e81b10006 0x1ca017c2f90006 0x15e3e887d50f92 0xa423e808115c9))))))) (q (q (q (q (q (q (w 0x5cc1ea84b900d2 0xbe4001801300ae 0x3c00e802f0032 0xb43dc402989a2) (w 0x6401487db0f96 0xc00984d1005e 0x762e3801d001e 0xa6384814b1151)) (q (w 0xf42016c0750039 0xf0c5608399075a 0x5cc59584b9153e 0x7401682290276) (w 0xbe400180130bb2 0xb627e801d801e 0x147c1e780b90489 0x1d8c3b088f305d6))) (q (q (w 0x12e42aa8ac1087e 0x4ec0b9820907aa 0x4c268801d005a 0x3e00782f90006) (w 0x760cf819d04c5 0x2d5a007c4cd001d 0x13442ec800b07f6 0x185c2188748805b)) (q (w 0xa6c2e8402f8f72 0x176007805781a6 0xb8424f8327034d 0xacc0ee81b1096a) (w 0x1d40018013001e 0xacc5b6802c80d3 0x1a40018013001e 0x13441598066805b)))) (q (q (q (w 0xc00981d9001e 0xe02016c075005a 0x2cc1ae83d30a8a 0x1c42e88373016e) (w 0x10a425b855b04ea 0xe2c04c827b0456 0x57c15783b307c2 0xa6c30781ab01ee)) (q (w 0xaac1098269090e 0x3c26885d90652 0x85a033c0030026 0x2f341e880c7096a) (w 0xe12034c00f0bb2 0x18432f882d11f2 0x174c120824f0612 0x26c0d583d50572))) (q (q (w 0xc84383854f0102 0x1a410f8b6d0aba 0x34028853300ce 0xc009800f0bb2) (w 0x3601684d1004e 0x34292872300d1 0x69c135400d801e 0x4c2ec828f04f6)) (q (w 0x128c38c40618006 0x5c23e8067902e 0x1d2c23e88de802f 0x5bc00b876d0ed2) (w 0x1c3425187e0802f 0x5e00b875d00e3 0xe8458083410d6d 0x1f2c3b188030e26))))) (q (q (q (q (w 0x1840b780170fb6 0x75407b810b04a6 0x4c0068c0913b2 0xb426880270006) (w 0x1160848044801b 0x5a2030c3370701 0x20b444b818714d6 0x1c203dc65f0cce)) (q (w 0x5f41ae807b00c2 0x12e4129806301d6 0x3c0018045002e 0x3401684d1004e) (w 0x82a031c16f0176 0x1db43ac857308fa 0xf7c01840718eba 0x9cc135835d0102))) (q (q (w 0x10dc29f85490ba6 0x5c00481d7096a 0x1764038804500c6 0x134401380030026) (w 0x1c8c034800d005a 0x5bc00780bb0a4a 0x1c4c022897c802f 0x5c3ed87630c2e)) (q (w 0x342688027001e 0xb8414882ae802f 0xa6c02e80bd0356 0xc009800f037e) (w 0x4c0f5803680c7 0x7b403140378006 0x1e2031c03700d2 0xe0423b865f1186)))) (q (q (q (w 0x10a455b82750d82 0xb940bb827306e6 0x15040af82af06ba 0x6c54a827f0ba2) (w 0xc00985d912aa 0x1a402e800f0536 0x9c0288007006e 0x3c031809b09a2)) (q (w 0xc009802d001a 0x3c0348525002e 0x1e016800d006e 0x60c237807d0e99) (w 0x1344013800f008a 0x1a7c46186ab0c32 0x1da429082768037 0x20fc00d876d0eb2))) (q (q (w 0x6e26880270d46 0x150c2a080e50985 0x2b202ec00f05c2 0x130c06b80dd088e) (w 0x25400782e10006 0x6c2688027008a 0x6e040800f00a2 0x9bc00d841100e1)) (q (w 0x17642e9805d16c2 0x9ec0d984d1004e 0x4c00b8757051e 0x1c0dd83790006) (w 0x6e016800d006e 0x6c3e5802f0ec5 0x1344013800f00a2 0x22ec09e401b801a)))))) (q (q (q (q (q (w 0x20413880c10402 0x3c2ec833d0aa2 0x62c0238013051e 0x1da017c3d50006) (w 0x11e00785cb0a7e 0x10440388045005d 0x130c02384d1004e 0x3ac0c5817905c2)) (q (w 0xa3c13d81b3029e 0x4c00b8757001e 0x3400381bb0006 0x964203402f8036) (w 0x22bc33488f906fa 0x1bac37080450742 0x201c3dc8617106a 0xb243ed87631006))) (q (q (w 0x11c2e68591005e 0x5e4261835d07aa 0x6c0c5814f01d6 0x1d5c13d81b305c2) (w 0x5c00381bb051e 0x9c00180130bb2 0x3c006802d09a2 0x113c1cd83c2800f)) (q (w 0x1a2006c00f0006 0xdc00683350666 0x1d4003400d8006 0xc1c25b8506800f) (w 0x5e00781ab034e 0x5c0858157044d 0x3c15b8b3716a6 0x2b7a00bc0030026)))) (q (q (q (w 0x2ac200dc4130712 0x292016c0a50136 0x264163402f809a 0xde00780a50136) (w 0xc009800f05e1 0x13a023c007002e 0xc009807d117e 0x13626880170032)) (q (w 0x23e4209869f14d5 0x4a014c0290e12 0x192027c00300d6 0x8a4027802d02ae) (w 0xa40018013001e 0x134400c87c30f7e 0xa60238007002e 0x19c00d804d0e29))) (q (q (w 0x6e26880170032 0x204018835d0519 0xdc052802f06a6 0x3c114804f0036) (w 0x42402380030026 0x1c00b80190052 0x1044535400f89a2 0x54433388970037)) (q (w 0x5c00c80030026 0x1d743b6857309a2 0x3e0038017001e 0x1ee430b87a70021) (w 0x4c00787db0ec6 0x3400380170006 0xe0038017008e 0xa003c8c71431))))) (q (q (q (q (w 0x120c1564003899a 0x140018876801b 0x13cc27a856a801f 0x8c44b8a6a8023) (w 0x14aa009c4110cce 0xb0c15886ab0126 0x5940a181411722 0x277424482c4802f)) (q (w 0x122400640238aae 0x23434389c907ae 0x178c00b80230586 0xd9c1b282891332) (w 0x2a02006c5290706 0x13d44f040178006 0xc2ed402389e6 0xb608281868053))) (q (q (w 0xf8a017c19d04b9 0x7e4141863b038e 0x14440028009021a 0x1ac43938521053a) (w 0x2600187d10822 0x243d885cf0019 0x104401f87430026 0x5c3bb87cd14ae)) (q (w 0x2627785c70006 0x29d2006c5550691 0xdac0ad820f0a86 0x142b1806f0362) (w 0x16a401582fb0dd6 0x148401f85c705f2 0x17442c885d31456 0x17ec053402b8006)))) (q (q (q (w 0x114c04386d302c2 0x1c2c20a828b166a 0x174c2aa802b057e 0x171c01f874306ba) (w 0xae0018a2b0a42 0x11dc2e6800d09b9 0x246c5e985b50b22 0xdfc3318665107e)) (q (w 0x2cd2006c0030a42 0x4a438582810da6 0x16a414e82bf000a 0x1484015800d0b9e) (w 0x171c51587cd0eee 0xf4004801714ae 0x174c16a85d08013 0x63c1ec84e08057))) (q (q (w 0xc25f40318006 0x309c0bd868a806f 0x1f3443b80050506 0x144201ec0030eee) (w 0x112201fc003022a 0x2b644fe4047827e 0xf2026c47d0822 0x1f4409f84c107aa)) (q (w 0x5c0048047004e 0x21dc093403d8006 0xaa01ec03d0006 0x9a400f402b86ba) (w 0x158c0f08a13060a 0xafc38a401f822a 0x13da023c8030e6a 0x5ac103404f931a)))))))) (q (q (q (q (q (q (q (w 0x12f41ae83db0a7e 0x1b410882f70a52 0x44a028c0030492 0x3145ce405d8006) (w 0x31bc385805d0f96 0xc0c286151236 0x7c02487ca80c7 0x7e400280030236)) (q (w 0x115c29080630102 0x7e3e887d50492 0x3c40e286810c89 0x18e0c2861312d6) (w 0xe8403181f9001d 0x1f543e8801f004e 0xc2fc8106803f 0x18c001813080c7))) (q (q (w 0x2401e8017003e 0x18e02e8806803f 0x3dc027805d0f95 0x197c031831300a2) (w 0x1b41248185105a 0x2ed423b81b480c7 0xbdc08f873880cb 0x18640c180f701f6)) (q (w 0x92440380650d56 0x1f2a033c0030236 0x14407b804f00ca 0xc4c08d865f0d3e) (w 0xe4564405180da 0x3dc23a8967097a 0x19c028882d0306 0x20404b80050ac6)))) (q (q (q (w 0x1b4108811b00c6 0x6f201cc0030492 0x201c5c88c770822 0x215c6548441057e) (w 0x13c132834713ca 0x205c3ea87c30742 0x227400f80171022 0x60c416869f0c2a)) (q (w 0x185c0274051807a 0x182031c7cb0f72 0x1efc392802b0322 0xb2c4cc402b8006) (w 0x6841c187cd0cde 0xac1898529009e 0x14400d80630cda 0x246c32f869f0346))) (q (q (w 0x1854416883f12d6 0x9c02281830c26 0x7c01e80170072 0x2d6c026401b8012) (w 0xc09f8351004e 0x1745a2800e803f 0xae00d80090492 0xe623e82f313b9)) (q (w 0x7c01c802b004d 0x1f943bd80090822 0x6c3ed80170fc2 0x1c3424089f0803f) (w 0x1d140c6818f0e52 0xae09f8145071a 0x1ca407e848113c5 0xac596870d057e))))) (q (q (q (q (w 0x1f1408d802716b6 0x7c00b87e50012 0x7405440098036 0xa241c1401b919e) (w 0x24c016401d861e 0x9e03a8008803f 0xa0c498895f0c65 0xb441ab8bc68057)) (q (w 0x6f2016c0030492 0x10445c883a10046 0x11ca011c47b08f2 0xc23a40398006) (w 0x1160018878807b 0x12f2026c0030981 0xc1cb404f8006 0x186001877080a3))) (q (q (w 0x254a031c0031505 0xc4b340658006 0x1a6001851080cf 0x4ca024c0030091) (w 0xc5b1406b8006 0x1c600183fc80df 0x2f2a03bc00309c5 0xc0fd40798006)) (q (w 0xee001803a80f7 0xa4a001c0030531 0x95c413407d84ae 0x20e12b86f08103) (w 0x27a043c25703d1 0x95c278408b84ae 0x24612b84a8811b 0x702049c25701e9)))) (q (q (q (w 0x744002409584ae 0x26612b8128800b 0x14842da840f0dd1 0x11f40da87608137) (w 0x1d8c27e809b08ee 0x242b987690eda 0x3dc01e409d85da 0x20a417a8935073a)) (q (w 0x1b3201ec1cb115a 0xb6401887010e96 0xd741b185d10e76 0x13f4006c521001a) (w 0x1d743b4875b013a 0x1db417680090ae6 0xc600b80750012 0xc6204ec0270eb5))) (q (q (w 0x113204fccab0aaa 0x1d743b1809f06ba 0x2860138758813f 0x102a040c4090101) (w 0x282051c803078e 0x171c04e40318062 0x286013875c813b 0x12429081cf0335)) (q (w 0x27c3b484110eda 0x9c3b18a530506 0x3c04e80310142 0xc607c8192804f) (w 0x70a002c005004d 0x66401586d3067e 0x340b882bf1662 0x1d6c3ae85210506)))))) (q (q (q (q (q (w 0x9c004876d0ed2 0x5c03a809d000a 0x2cc40198700800b 0x3603487868013) (w 0x12013c33b0009 0xaa4002402b89d2 0x1d61b680048067 0x1204ec1590009)) (q (w 0xd64002409f82ae 0x2961ad80048143 0x12053c0270431 0xad400240a9856e) (w 0x2be18e8004815b 0x188a031c0630009 0x9c32240b3804e 0x2e6013866e816f))) (q (q (w 0x1205dc5b90009 0x2a7c00240bd9536 0x1960328004817f 0x12060cb9f0009) (w 0xf7400240c5959e 0x32e1f28004818f 0x313a066c3ef0009 0x9c17740cf804e)) (q (w 0x236046800481a3 0x12048c0910009 0x141c00240938126 0x356257800481a7) (w 0x1206bcb6b0009 0x17c00240d984da 0x36e113800480bf 0x1202ac0550009)))) (q (q (q (w 0xd2c00240dd826a 0x38e17e800481bf 0x1204ac0950009 0x141400240e58a9a) (w 0x3ae1f6800481cf 0x12076c02705bd 0x267400240ef88d6 0x3d60db800481e3)) (q (w 0x14a020c0410009 0xc0024027804e 0x14e14f80048007 0x26a002c2210009) (w 0x1da43b6857308fa 0x3600686c68137 0x9a011c0231769 0x1c0200fc109003e))) (q (q (w 0x5fc3b04027857e 0xa42a3804c81f7 0x1d740b687b281ff 0x41600c8b4516b6) (w 0xa0c12f88670221 0xe74208854a820f 0xafc1bb80390fb6 0x22dc394801901ee)) (q (w 0x1ecc0e5898f05d2 0x292085c521001e 0x3b421340a5824a 0xa8c0098631008e) (w 0x164068891b1012 0x19940e581c90202 0x21b41e2890f1076 0xa0c025819f0626))))) (q (q (q (q (w 0x29401b4013801e 0x2c44067403781fe 0x4dc20240a58462 0x9401c867f073a) (w 0x20ec32f80f700b2 0x33e141886d121e 0x197c2be88291269 0x3460e5886d069a)) (q (w 0x3b611a8b1101d9 0x16f417a80f700dd 0x6ec12683b70612 0x147c02a406f8b4a) (w 0x12c36984c50e6a 0x3043f085550036 0x2e52025c809001e 0x1d405f87c312ba))) (q (q (w 0x1563dd801b0da6 0x9fc4aa85430141 0xde01b804d00ea 0x205a026c05110ad) (w 0xa0c00982c10096 0x3c3f080df020e 0x196a009c037013e 0x4c0e5805b0afa)) (q (w 0x184c4b58109001e 0x4fc4fc86150c6e 0x12e0078097006e 0x2c25d82e71335) (w 0x1bc030837301aa 0xbe405d83b70732 0xe74026405181c6 0x1443f2890d0216)))) (q (q (q (w 0x1e7410a82830efa 0x4c0e5826104c6 0x1854451896b0c6e 0x6401081850c26) (w 0x27c04e80bb0096 0xdc09f82f9001e 0x9740528c2e8027 0x1d8a00ec283003a)) (q (w 0x3c2af8089004e 0x9c0358018804f 0xda438e80bb06e6 0x15cc188835d113e) (w 0x9841e288f70c72 0x3c3ae82830396 0x7407686f2804f 0x8a00ec28304ba))) (q (q (w 0x212444f88970d92 0x1d8c208801d0c72 0xc44185871d057e 0x6447980d1061e) (w 0x9c0108b31011e 0x1d7404f809d0d52 0x1d4c3b287690396 0xdc17c800f0026)) (q (w 0x15416080dc8027 0x322c00782830f7e 0x4c3ac809f0f66 0x1dea009c037001e) (w 0x4a00ec19f005e 0x40534013802e 0x178c313862f03a6 0x1b940f8831b0462))))))) (q (q (q (q (q (q (w 0x661c890f111e 0x18c40e981ad014d 0x20ec02c82a30c56 0x8e14180ab078a) (w 0x1df2013c02b0189 0x10cc038802b80c6 0x1f6c20880ef00f2 0x3c00b8091168a)) (q (w 0x1dbc002402f8026 0xe403883b111da 0x3741db805f0732 0x3c048802101de) (w 0x4c00b802f000b 0xc240658974805f 0xdcc03586d10e52 0x1a401f805d0866))) (q (q (w 0x22a01bc7e50fb6 0xe54422803b0186 0x2ac09f819d019e 0xc24106883b078a) (w 0x17145fc81950d16 0x4540ed89d901f2 0x9c048800d00fe 0x374063800f0506)) (q (w 0x8405e80ef006e 0x4c017800f00c6 0x14015402f802e 0xfda002c00f0122) (w 0xcbc3b780d90a62 0x2f407a80048057 0xf644118044800b 0x293c03b8433071e)))) (q (q (q (w 0x9e01382d30686 0x5c009802f000a 0x1ca423b8a54800b 0xe1c4fe808305c6) (w 0x1f6c3ec8b5b00ba 0x192017c7e1168a 0x374020803781c2 0x4c07a80f1001e)) (q (w 0x2f407a80f10446 0x140078063005e 0x1ca017c0170026 0x1f6c3ec803988fa) (w 0x201a01dc7e10fca 0xb8c116403f8146 0x25c1e3803f00ba 0x2b407883d113b2))) (q (q (w 0x18c05e80df0066 0x5c009803b001e 0x2d42017c02f000a 0xe7c078802b01be) (w 0x624007837b00c6 0x1400980bd01ea 0xd0a015c02f002e 0x2ccc1ea840900f6)) (q (w 0x2041a1403b984e 0x323c3948139057e 0x1a2c47c86190d92 0x2d143f287d90076) (w 0xd0a01fc00f0fc2 0x15bc2aa84090722 0x148400d86d3098a 0xa0c3ff87fb0fee))))) (q (q (q (q (w 0x31bc03e82948083 0x11c18482bf0086 0x40c07e80230e6a 0x205c00d80010da6) (w 0xa0c269878f1012 0x600a800f012e 0x23e400d86c90021 0x104000803b0d16)) (q (w 0xcc07883d103b6 0x2f4176809701be 0x5c01f800f0506 0x4c031802b000a) (w 0x2c45da4001805e 0x3e401886ab073a 0x24401086a9022a 0x24a002c75d0506))) (q (q (w 0x2f407a86a9006e 0x1db2008c063001e 0x143b080110072 0x1da4007801300c6) (w 0x160008411002e 0x23cc38e821b0011 0x9c290876108be 0x5c3b480110eda)) (q (w 0x3c009875d0506 0x600080050ec6 0x362002c0490fb5 0x14e418c40098662) (w 0x46000812d0052 0xb407a81190119 0x3c00b80e70006 0x1122009c0110002)))) (q (q (q (w 0x5d408b40158002 0x19a00dc2b3029a 0x400d8bc30492 0x943b44015802a) (w 0x2e433c81c5007a 0x3c124806d0166 0x197c424801d0002 0xd4368828310da)) (q (w 0x4c3658001002a 0x322c0c34015801e 0x119c34b8619003e 0x3a404381c7073a) (w 0x3c2b082b314a6 0x7ca00dc0190002 0x7636586d112b2 0x119c34b86191919))) (q (q (w 0x2c0ef812b073a 0x294c00d805701ae 0xf1c00e85610566 0x3c00a80190a1a) (w 0x1f8200ac0130002 0x6e3ae87b31342 0x7600a80010235 0x10b200dc01b0e51)) (q (w 0x25c487401f987e 0x1da43cc876c8043 0x1b2c00d801f187e 0x2d400e80190a1a) (w 0x56009800f002a 0x14368830901d5 0x1d8c0cb8958800b 0x85409f80d28037)))))) (q (q (q (q (q (w 0x6c04b80ab1076 0x6e00782830002 0x25402980970541 0xa0c00d830902e2) (w 0x40028001001e 0x3dc09f80da800b 0x40078c8d030a 0x1200dc00f012e)) (q (w 0x5400080170236 0xf043ec40058026 0x1ca45ad87e5168a 0x2a406f401d8eba) (w 0xbfa00fc00f0002 0x7c3b48761085a 0x5400b8005003a 0x2452002c00f0026))) (q (q (w 0x1f6c58f878b0506 0x10a402e40138ec6 0x560078b45020a 0x394001810d0405) (w 0x1405480c90662 0x6d200ec0110002 0xf6c027401f8002 0x4124801f06ee)) (q (w 0x307461c401f800a 0x8614180210626 0x3c0848013002a 0x26c3b140138032) (w 0x5c00f80190026 0xaf400c4013803a 0x1efc64582830822 0x1ecc3dc806d0f86)))) (q (q (q (w 0x5c000800f0026 0x39c0054013803a 0x3407589d90652 0x7400980e50006) (w 0xe0028001002e 0x9e405b830d0c39 0x2145d1800703ea 0x1f8438681090396)) (q (w 0x1dec3ee87b30fca 0x3a003c001001e 0xaf2005c1090042 0x1f0c3df8709082a) (w 0x1c04c8b310016 0xafc08d8019002e 0xc0028001001e 0x22400c40078022))) (q (q (w 0x3c15f811b0e02 0x294c3b48759000a 0x1e00380030002 0xd7407b888f0509) (w 0x71c06680af0012 0x18dc0798261042a 0x1400d86151236 0x3c3ce80011662)) (q (w 0x4168825a8013 0x3ec2f7400b800a 0x2c3b68521057a 0x1d743b48701082a) (w 0x5c598879d0012 0xc0548005057e 0x78001000e 0x0))))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h16 h39 h56 h59 h61 h79 h95 h96 h97 h109 h110 h117 h123 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u120 := (R u56 Z2859 56)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2553224 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4134,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z998 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3434⟩,⟨Z300,Z1190,Z2233,Z3672⟩,⟨Z524,(R (R Z1389 u95 95) u123 123),Z2594,(R Z3897 u79 79)⟩,⟨Z735,(R (R (R Z1630 u16 16) u31 31) u64 64),(R Z2936 u59 59),Z3991⟩⟩,⟨⟨(R u1 Z100 1),Z1057,(R (R Z2058 u103 103) u120 120),Z3493⟩,⟨(R (R Z351 u79 79) u103 103),Z1248,Z2259,Z3759⟩,⟨(R Z590 u16 16),Z1412,(R u56 Z2652 56),Z3921⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z1763 39),Z3001,Z4020⟩⟩,⟨⟨Z174,(R u82 Z1103 82),(R u34 Z2119 34),Z3560⟩,⟨Z404,Z1285,(R (R (R u109 Z2326 109) u110 110) u125 125),Z3800⟩,⟨Z619,(R u61 Z1457 61),(R u117 Z2733 117),Z3944⟩,⟨(R u82 Z912 82),(R u98 Z1826 98),(R (R Z3120 u123 123) u128 128),Z4047⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1154 u31 31) u55 55),Z2179,Z3615⟩,⟨(R u65 Z447 65),(R u82 Z1325 82),(R (R Z2485 u110 110) u128 128),Z3858⟩,⟨Z679,Z1502,(R u127 (R u117 Z2843 117) 127),(R Z3970 u79 79)⟩,⟨Z960,(R u117 (R u109 Z1898 109) 117),Z3321,(R Z4073 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4141,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1008 82),Z2011,Z3446⟩,⟨(R u39 Z310 39),(R u56 Z1200 56),Z2240,Z3686⟩,⟨Z531,Z1394,(R (R Z2619 u55 55) u59 59),Z3901⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),(R (R Z2959 u123 123) u125 125),Z4002⟩⟩,⟨⟨(R u65 Z116 65),(R u117 Z1064 117),Z2064,Z3500⟩,⟨(R Z378 u16 16),Z1262,Z2266,Z3763⟩,⟨Z596,Z1423,(R u56 Z2665 56),(R Z3925 u96 96)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1781,Z3015,Z4027⟩⟩,⟨⟨Z185,(R u82 Z1113 82),(R u34 Z2131 34),Z3577⟩,⟨(R u1 Z414 1),(R u18 Z1290 18),Z2344,Z3826⟩,⟨Z632,(R Z1468 u31 31),(R u117 Z2745 117),Z3952⟩,⟨Z934,(R u98 Z1836 98),(R (R u61 (R (R Z3149 u45 45) u53 53) 61) u62 62),Z4054⟩⟩,⟨⟨(R u65 Z233 65),(R Z1176 u95 95),(R (R Z2196 u47 47) u59 59),Z3619⟩,⟨(R Z483 u2 2),(R u82 Z1334 82),(R Z2513 u53 53),Z3863⟩,⟨(R Z692 u16 16),(R Z1525 u62 62),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3975 u79 79)⟩,⟨Z964,(R u34 Z1916 34),Z3327,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4149,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1012 82),(R u56 (R u39 Z2019 39) 56),Z3462⟩,⟨Z317,(R (R Z1230 u96 96) u120 120),Z2250,Z3719⟩,⟨Z548,Z1400,Z2633,Z3907⟩,⟨Z821,(R u98 Z1735 98),Z2965,Z4006⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1081 18),(R Z2089 u45 45),Z3524⟩,⟨Z389,Z1268,Z2271,Z3771⟩,⟨Z610,Z1430,Z2693,Z3932⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1795 u97 97) u103 103),(R (R Z3093 u59 59) u64 64),Z4034⟩⟩,⟨⟨(R u1 Z199 1),(R u82 Z1120 82),(R u98 Z2145 98),Z3589⟩,⟨(R u1 Z424 1),(R u18 Z1303 18),(R u127 (R u109 Z2420 109) 127),Z3831⟩,⟨Z652,Z1490,(R (R u117 Z2751 117) u125 125),Z3959⟩,⟨Z940,(R u98 Z1841 98),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128),Z4059⟩⟩,⟨⟨Z244,(R Z1180 u95 95),(R Z2220 u123 123),Z3635⟩,⟨Z504,(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3868⟩,⟨Z705,(R u126 Z1535 126),Z2912,Z3982⟩,⟨(R u18 Z972 18),Z1929,Z3337,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4165,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1048 u53 53),(R u56 Z2028 56),Z3467⟩,⟨Z329,Z1235,Z2255,Z3726⟩,⟨(R Z560 u79 79),Z1406,Z2643,Z3916⟩,⟨(R (R Z828 u79 79) u96 96),(R u98 Z1742 98),Z2994,Z4014⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1089 18),(R u109 Z2103 109),Z3542⟩,⟨Z400,Z1277,(R u109 Z2317 109),Z3787⟩,⟨Z615,(R Z1446 u96 96),(R u117 Z2727 117),Z3938⟩,⟨(R u82 Z906 82),(R u34 Z1801 34),Z3113,Z4041⟩⟩,⟨⟨(R u1 Z211 1),Z1135,(R u98 Z2163 98),Z3596⟩,⟨(R u65 Z440 65),(R u82 Z1316 82),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3847⟩,⟨(R u109 Z664 109),(R Z1498 u125 125),(R (R Z2778 u53 53) u62 62),(R Z3964 u79 79)⟩,⟨Z950,(R (R Z1877 u45 45) u53 53),(R u127 Z3260 127),(R Z4068 u96 96)⟩⟩,⟨⟨Z287,Z1185,Z2224,Z3642⟩,⟨Z513,Z1369,(R u98 (R u82 Z2577 82) 98),Z3875⟩,⟨(R Z720 u110 110),(R Z1547 u96 96),Z2922,Z3986⟩,⟨(R u18 Z983 18),(R u98 Z1943 98),Z3397,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4135,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z999 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3437⟩,⟨(R u39 Z304 39),(R u56 Z1191 56),Z2235,Z3680⟩,⟨Z525,(R (R Z1390 u95 95) u123 123),Z2604,Z3898⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2946,Z3995⟩⟩,⟨⟨(R u1 Z101 1),(R u117 Z1058 117),(R (R Z2060 u103 103) u120 120),Z3495⟩,⟨(R (R Z352 u79 79) u103 103),Z1251,Z2261,Z3760⟩,⟨Z592,Z1413,(R u56 Z2653 56),Z3922⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z1764 39),(R u126 Z3003 126),Z4023⟩⟩,⟨⟨Z175,(R u82 Z1107 82),(R u34 Z2122 34),Z3561⟩,⟨Z405,Z1286,(R (R (R u109 Z2327 109) u110 110) u125 125),Z3813⟩,⟨Z620,(R u61 Z1465 61),(R u117 Z2736 117),Z3945⟩,⟨(R u82 Z914 82),(R u98 Z1827 98),(R (R Z3122 u123 123) u128 128),Z4048⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1155 u31 31) u55 55),(R (R Z2191 u47 47) u59 59),Z3616⟩,⟨(R u65 Z449 65),(R u82 Z1329 82),(R Z2486 u128 128),Z3860⟩,⟨Z680,Z1503,(R u127 (R u117 Z2847 117) 127),(R Z3972 u79 79)⟩,⟨Z961,Z1905,Z3323,(R Z4076 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4142,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1009 82),(R u39 Z2013 39),Z3449⟩,⟨Z314,(R u56 Z1202 56),Z2241,Z3688⟩,⟨Z541,Z1395,(R (R Z2620 u55 55) u59 59),Z3902⟩,⟨Z814,(R u34 (R u1 Z1669 1) 34),(R (R Z2960 u123 123) u125 125),Z4003⟩⟩,⟨⟨(R u65 Z117 65),(R u117 Z1065 117),Z2067,Z3505⟩,⟨Z383,Z1264,Z2267,Z3764⟩,⟨Z597,Z1424,Z2671,Z3926⟩,⟨(R u82 (R u65 Z866 65) 82),Z1782,Z3071,Z4028⟩⟩,⟨⟨Z186,(R u82 Z1114 82),(R u34 Z2134 34),Z3578⟩,⟨(R u1 Z417 1),(R u18 Z1293 18),(R (R Z2354 u45 45) u62 62),Z3828⟩,⟨(R Z643 u45 45),Z1478,(R (R u117 Z2747 117) u125 125),Z3954⟩,⟨Z935,(R u98 Z1837 98),(R u126 Z3221 126),Z4056⟩⟩,⟨⟨(R u65 Z237 65),(R Z1177 u95 95),Z2198,Z3620⟩,⟨Z486,Z1337,(R u117 Z2525 117),Z3864⟩,⟨(R Z695 u16 16),Z1532,(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z3978 u79 79)⟩,⟨Z966,(R u34 Z1917 34),Z3328,Z4087⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4150,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1021,(R u39 Z2020 39),Z3463⟩,⟨(R u39 Z318 39),(R (R Z1232 u96 96) u120 120),Z2252,Z3721⟩,⟨Z554,Z1401,Z2636,Z3909⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1736 98),Z2968,Z4011⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1082 18),(R u109 Z2091 109),Z3536⟩,⟨Z391,Z1271,Z2275,Z3773⟩,⟨Z612,Z1436,(R Z2695 u120 120),Z3933⟩,⟨(R u82 Z901 82),(R (R Z1798 u97 97) u103 103),(R (R Z3094 u59 59) u64 64),(R Z4035 u96 96)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1121 82),(R u98 Z2151 98),Z3591⟩,⟨(R u1 Z426 1),(R u18 Z1305 18),Z2435,Z3832⟩,⟨(R u109 Z653 109),(R (R Z1495 u95 95) u125 125),(R (R u117 Z2752 117) u125 125),(R Z3961 u79 79)⟩,⟨Z941,Z1850,(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128),Z4062⟩⟩,⟨⟨Z267,(R Z1181 u95 95),(R Z2221 u123 123),Z3637⟩,⟨(R Z509 u66 66),(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),Z3869⟩,⟨Z709,(R u126 Z1536 126),(R u61 Z2917 61),Z3983⟩,⟨(R u18 Z974 18),(R u98 Z1932 98),Z3339,Z4099⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1051,(R u56 Z2031 56),Z3488⟩,⟨Z332,Z1236,Z2256,Z3745⟩,⟨(R Z564 u79 79),Z1407,(R Z2645 u123 123),Z3918⟩,⟨Z830,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2995,Z4017⟩⟩,⟨⟨Z139,(R u18 Z1093 18),(R u109 Z2109 109),Z3543⟩,⟨Z401,Z1280,(R u109 Z2320 109),Z3789⟩,⟨Z616,Z1447,(R u117 Z2729 117),(R Z3940 u79 79)⟩,⟨(R u82 Z907 82),(R u34 Z1812 34),Z3117,Z4042⟩⟩,⟨⟨(R u1 Z212 1),(R Z1150 u31 31),(R Z2166 u110 110),Z3602⟩,⟨(R u65 Z441 65),(R u82 Z1319 82),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3848⟩,⟨(R Z665 u79 79),(R (R Z1499 u95 95) u125 125),(R u126 (R u117 Z2787 117) 126),(R Z3965 u79 79)⟩,⟨Z951,(R u117 (R u109 Z1886 109) 117),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z4070 u96 96)⟩⟩,⟨⟨Z288,(R u56 Z1186 56),Z2228,Z3661⟩,⟨Z518,Z1370,(R u98 (R u82 Z2583 82) 98),Z3881⟩,⟨(R Z721 u110 110),Z1617,(R u61 Z2929 61),(R Z3987 u96 96)⟩,⟨(R u18 Z984 18),(R u98 Z1950 98),Z3399,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4138,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1000 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3439⟩,⟨Z308,(R u56 Z1192 56),Z2236,Z3683⟩,⟨Z529,(R (R Z1392 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3899⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),Z2947,Z3996⟩⟩,⟨⟨(R u1 Z102 1),(R u117 Z1059 117),(R (R Z2061 u103 103) u120 120),Z3496⟩,⟨Z353,Z1259,Z2262,Z3761⟩,⟨Z594,Z1415,(R u56 Z2654 56),Z3923⟩,⟨(R u82 (R u65 Z859 65) 82),Z1770,(R u126 Z3004 126),Z4025⟩⟩,⟨⟨Z176,(R u82 Z1108 82),(R u34 Z2125 34),Z3572⟩,⟨Z406,Z1287,(R (R u109 Z2328 109) u125 125),Z3816⟩,⟨Z621,(R u61 Z1466 61),(R u117 Z2739 117),(R Z3946 u96 96)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1828 98),(R Z3123 u128 128),(R Z4050 u96 96)⟩⟩,⟨⟨(R u65 Z231 65),Z1161,(R (R Z2193 u47 47) u59 59),Z3617⟩,⟨(R u65 Z450 65),(R u82 Z1331 82),(R (R Z2487 u110 110) u128 128),Z3861⟩,⟨Z681,Z1512,(R u127 Z2850 127),(R Z3973 u79 79)⟩,⟨Z962,(R u34 Z1910 34),Z3324,(R Z4077 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4147,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1010 82),(R u56 (R u39 Z2014 39) 56),Z3452⟩,⟨(R u39 Z315 39),Z1211,Z2242,Z3706⟩,⟨Z546,Z1398,Z2624,(R Z3903 u96 96)⟩,⟨Z816,(R u34 Z1723 34),(R (R Z2961 u123 123) u125 125),Z4004⟩⟩,⟨⟨(R u65 Z118 65),(R u117 Z1069 117),Z2068,Z3506⟩,⟨Z384,Z1265,Z2268,Z3765⟩,⟨Z598,Z1428,Z2681,Z3929⟩,⟨(R u18 Z890 18),Z1792,Z3091,Z4031⟩⟩,⟨⟨Z187,(R u82 Z1115 82),(R u34 Z2135 34),Z3579⟩,⟨(R u1 Z421 1),(R u18 Z1297 18),(R u127 (R u109 Z2411 109) 127),Z3829⟩,⟨Z650,Z1479,(R (R u117 Z2748 117) u125 125),Z3955⟩,⟨Z936,(R u98 Z1839 98),(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),Z4057⟩⟩,⟨⟨(R u65 Z238 65),Z1178,(R Z2217 u123 123),Z3632⟩,⟨Z497,Z1341,(R Z2538 u97 97),Z3865⟩,⟨Z700,(R u126 Z1533 126),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z3979 u79 79)⟩,⟨Z967,(R u34 Z1922 34),Z3333,Z4088⟩⟩⟩,⟨⟨⟨⟨Z88,Z4155,Z88,Z88⟩,Z1023,(R u56 (R u39 Z2021 39) 56),Z3464⟩,⟨(R u39 Z319 39),(R (R Z1233 u96 96) u120 120),Z2253,Z3722⟩,⟨Z558,Z1402,(R Z2641 u123 123),Z3912⟩,⟨(R (R Z826 u79 79) u96 96),(R u98 Z1737 98),(R Z2990 u62 62),Z4012⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1083 18),(R u109 Z2096 109),Z3539⟩,⟨Z393,Z1273,(R u109 Z2313 109),Z3774⟩,⟨Z613,Z1440,(R Z2696 u120 120),Z3934⟩,⟨(R u82 Z902 82),Z1799,(R (R Z3096 u59 59) u64 64),Z4036⟩⟩,⟨⟨(R u1 Z206 1),Z1126,(R u98 Z2157 98),Z3594⟩,⟨(R u65 Z434 65),(R u18 Z1306 18),(R (R Z2456 u47 47) u64 64),Z3833⟩,⟨(R u109 Z654 109),(R (R Z1496 u95 95) u125 125),Z2753,(R Z3962 u79 79)⟩,⟨Z948,Z1852,(R u126 (R (R Z3228 u110 110) u125 125) 126),Z4063⟩⟩,⟨⟨Z275,Z1182,(R Z2222 u123 123),Z3639⟩,⟨(R Z510 u66 66),(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z3870⟩,⟨Z711,(R u126 Z1545 126),(R u61 Z2918 61),Z3984⟩,⟨(R u18 Z981 18),(R u98 Z1937 98),Z3341,Z4115⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1052,Z2052,Z3489⟩,⟨(R (R Z348 u79 79) u103 103),Z1239,Z2257,Z3756⟩,⟨Z565,Z1410,(R Z2646 u123 123),(R Z3919 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1746,(R u126 Z2997 126),Z4018⟩⟩,⟨⟨Z172,(R u18 Z1094 18),(R Z2114 u97 97),Z3553⟩,⟨Z402,Z1282,(R (R (R u109 Z2323 109) u110 110) u125 125),Z3791⟩,⟨Z617,(R u61 Z1454 61),(R u117 Z2730 117),Z3942⟩,⟨(R u82 Z909 82),(R u34 Z1813 34),(R (R Z3118 u123 123) u128 128),Z4043⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1151 u31 31) u55 55),Z2170,Z3613⟩,⟨(R u65 Z443 65),(R u82 Z1322 82),(R (R Z2482 u110 110) u128 128),Z3849⟩,⟨Z671,Z1500,(R u126 (R u117 Z2788 117) 126),(R (R Z3966 u79 79) u96 96)⟩,⟨Z952,(R u109 Z1887 109),Z3317,(R Z4071 u96 96)⟩⟩,⟨⟨(R Z296 u66 66),Z1187,Z2229,Z3668⟩,⟨Z519,Z1381,(R u98 (R u82 Z2586 82) 98),Z3895⟩,⟨(R Z722 u110 110),(R (R Z1628 u31 31) u64 64),(R u61 Z2930 61),(R Z3988 u96 96)⟩,⟨(R u18 Z985 18),(R Z1955 u110 110),Z3412,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4139,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1007 82),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3445⟩,⟨(R u39 Z309 39),(R u56 Z1197 56),Z2239,Z3684⟩,⟨Z530,(R (R Z1393 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3900⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),Z2948,Z4000⟩⟩,⟨⟨(R u1 Z104 1),Z1063,(R (R Z2062 u103 103) u120 120),Z3498⟩,⟨(R Z377 u16 16),Z1260,Z2265,Z3762⟩,⟨Z595,Z1418,(R u56 Z2664 56),Z3924⟩,⟨(R u82 (R u65 Z862 65) 82),Z1780,(R u126 Z3010 126),Z4026⟩⟩,⟨⟨Z184,(R u82 Z1109 82),(R u34 Z2128 34),Z3575⟩,⟨(R u1 Z411 1),Z1288,Z2342,Z3823⟩,⟨Z630,(R u61 Z1467 61),(R u117 Z2742 117),Z3950⟩,⟨Z917,(R u98 Z1829 98),(R u63 (R u61 Z3137 61) 63),Z4051⟩⟩,⟨⟨(R u65 Z232 65),Z1167,(R (R Z2195 u47 47) u59 59),Z3618⟩,⟨(R u65 Z452 65),(R u82 Z1332 82),Z2488,Z3862⟩,⟨Z691,Z1514,(R u56 Z2878 56),(R Z3974 u79 79)⟩,⟨Z963,(R u34 Z1911 34),Z3325,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4148,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1011 82),(R u39 Z2016 39),Z3460⟩,⟨(R u39 Z316 39),Z1214,Z2247,Z3716⟩,⟨Z547,Z1399,Z2630,Z3904⟩,⟨Z818,(R u34 (R Z1729 u2 2) 34),(R (R Z2964 u123 123) u125 125),Z4005⟩⟩,⟨⟨(R u65 Z125 65),Z1070,Z2080,Z3517⟩,⟨Z387,Z1267,Z2269,Z3769⟩,⟨Z606,Z1429,Z2682,Z3931⟩,⟨(R u18 Z894 18),(R (R Z1794 u97 97) u103 103),(R (R Z3092 u59 59) u64 64),Z4032⟩⟩,⟨⟨Z194,(R u82 Z1119 82),(R u34 Z2137 34),Z3582⟩,⟨(R u1 Z423 1),(R u18 Z1299 18),(R u127 Z2414 127),Z3830⟩,⟨(R u109 Z651 109),Z1481,(R (R u117 Z2750 117) u125 125),Z3958⟩,⟨Z938,(R u98 Z1840 98),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4058⟩⟩,⟨⟨(R u65 Z239 65),(R Z1179 u95 95),(R Z2219 u123 123),Z3633⟩,⟨Z498,Z1349,Z2541,Z3866⟩,⟨Z703,Z1534,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3981⟩,⟨Z970,(R u34 Z1923 34),Z3335,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4156,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1046 u53 53),(R u56 Z2025 56),Z3465⟩,⟨(R u39 Z320 39),(R (R Z1234 u96 96) u120 120),Z2254,Z3724⟩,⟨(R Z559 u79 79),Z1404,(R Z2642 u123 123),Z3915⟩,⟨(R (R Z827 u79 79) u96 96),(R u98 Z1739 98),(R u126 Z2992 126),Z4013⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1087 18),(R u109 Z2102 109),Z3540⟩,⟨Z395,Z1274,(R u109 Z2315 109),Z3784⟩,⟨Z614,(R Z1441 u96 96),(R Z2699 u120 120),Z3937⟩,⟨(R u82 Z903 82),(R u34 Z1800 34),Z3112,Z4039⟩⟩,⟨⟨(R u1 Z207 1),Z1129,(R u98 Z2158 98),Z3595⟩,⟨(R u65 Z437 65),(R u18 Z1308 18),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3842⟩,⟨(R u109 Z663 109),(R (R Z1497 u95 95) u125 125),(R u56 Z2769 56),(R Z3963 u79 79)⟩,⟨Z949,(R u39 Z1856 39),(R (R u126 (R Z3229 u110 110) 126) u128 128),(R Z4065 u96 96)⟩⟩,⟨⟨Z282,Z1184,Z2223,Z3641⟩,⟨Z512,(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3872⟩,⟨(R Z719 u110 110),(R u126 Z1546 126),(R u61 Z2919 61),Z3985⟩,⟨(R u18 Z982 18),(R u98 Z1938 98),Z3395,Z4116⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u117 Z1053 117),Z2055,Z3491⟩,⟨(R (R Z350 u79 79) u103 103),Z1247,Z2258,Z3758⟩,⟨(R Z588 u16 16),Z1411,Z2647,Z3920⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1751 39),(R u126 Z2998 126),(R Z4019 u96 96)⟩⟩,⟨⟨Z173,(R u18 Z1095 18),Z2117,Z3559⟩,⟨Z403,Z1283,(R (R (R u109 Z2325 109) u110 110) u125 125),Z3792⟩,⟨Z618,(R u61 Z1456 61),(R u117 Z2732 117),Z3943⟩,⟨(R u82 Z910 82),(R u34 Z1814 34),(R (R Z3119 u123 123) u128 128),Z4044⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1153 u31 31) u55 55),Z2174,Z3614⟩,⟨(R u65 Z446 65),(R u82 Z1323 82),(R (R Z2484 u110 110) u128 128),Z3854⟩,⟨Z677,Z1501,(R u126 Z2799 126),(R Z3967 u79 79)⟩,⟨Z953,(R u117 Z1888 117),Z3318,(R Z4072 u96 96)⟩⟩,⟨⟨(R Z298 u66 66),(R u56 Z1189 56),Z2230,Z3670⟩,⟨Z522,(R Z1388 u95 95),(R u98 (R u82 Z2587 82) 98),Z3896⟩,⟨(R Z723 u110 110),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u61 Z2931 61),Z3989⟩,⟨(R u82 Z997 82),(R u39 Z1971 39),Z3420,Z4122⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
