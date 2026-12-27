import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 10994736873683535806474) (lf 47834326425623) (lf 3326259)) (node (lf 113809185431687) (lf 1515577) (lf 778319) (lf 3482023)) (node (lf 118208171532435) (lf 56630687899719) (lf 1630362445917470762) (lf 117658213859356)) (node (lf 2214846489) (lf 14832738445) (lf 206716307144808) (lf 16107651184))) (node (node (lf 10134610055) (lf 15906218155) (lf 16711753881) (lf 3260741)) (node (lf 114910844690577) (lf 136901614280857) (lf 106993846205060452603936802) (lf 3219847)) (node (lf 50029859676187) (lf 1035945575462789254) (lf 110016382146554406048989228) (lf 126454441230366)) (node (lf 319523) (lf 114363102445710) (lf 139104127525053) (lf 136353267253326))) (node (node (lf 2885902347) (lf 131953274978448) (lf 121510733373595) (lf 3359067)) (node (lf 10403111059) (lf 103916399665309) (lf 1612345848116297766) (lf 100065222246416)) (node (lf 120409073868939) (lf 58829979639883) (lf 1974385) (lf 1876003)) (node (lf 1876141) (lf 132505178595473) (lf 3449251) (lf 138553095848026))) (node (node (lf 918828891648401546) (lf 16443154611) (lf 8389369933) (lf 3457383)) (node (lf 30238650327059) (lf 21475328032) (lf 108807456308923179341512744) (lf 12483493912)) (node (lf 18144022454295) (lf 1053955576194228362) (lf 203417436569650) (lf 119858981978166)) (node (lf 1384489) (lf 120410953375891) (lf 3178789) (lf 136355146301546)))) (node (node (node (lf 1204363) (lf 837764100167843978) (lf 12617996332616565440534) (lf 3277117)) (node (lf 711647915559436422) (lf 3825655833) (lf 6376087583) (lf 3391859)) (node (lf 7896026205551422750854) (lf 98530627489893313900199942) (lf 130307900137643) (lf 131951865233436)) (node (lf 270367) (lf 44535523139655) (lf 16712114409) (lf 14630469699))) (node (node (lf 13356032135) (lf 12684992653) (lf 136353804779672) (lf 3211591)) (node (lf 7674638256168252850316) (lf 12685107371) (lf 827491) (lf 3359103)) (node (lf 10404368996933625331722) (lf 7047094345) (lf 132507057873101) (lf 138549069316126)) (node (lf 1368227) (lf 5436465225) (lf 139104060407996) (lf 15369683030))) (node (node (lf 10403029131) (lf 11289650596080848748562) (lf 120960977617050) (lf 3318163)) (node (lf 14161436819) (lf 139100906021021) (lf 127558852821158) (lf 119856431841296)) (node (lf 121506840682651) (lf 120410416455883) (lf 202317723664464) (lf 15436374118)) (node (lf 3691323431) (lf 1080978823360118928) (lf 3383707) (lf 15705350250))) (node (node (lf 2080514063) (lf 16443220149) (lf 139103053766869) (lf 3342697)) (node (lf 47830836371463) (lf 680003) (lf 132506789404873) (lf 119856968712216)) (node (lf 10551960966121102983190) (lf 7315497035) (lf 8389599349) (lf 128655075131446)) (node (lf 7046897705) (lf 6241820755) (lf 3326245) (lf 138555109113976)))) (node (node (node (lf 1105927) (lf 4094009387) (lf 118211661586583) (lf 3440961)) (node (lf 10035389081661512728584) (lf 8120639541) (lf 6241787937) (lf 3309941)) (node (lf 10805780631) (lf 113812943986823) (lf 1062978719843958954) (lf 100066161770526)) (node (lf 2214797329) (lf 12322848423588720623630) (lf 68727329366109) (lf 16912449603))) (node (node (lf 92919001391241) (lf 20267221030) (lf 51133398278171) (lf 3342667)) (node (lf 1812127763) (lf 1548349) (lf 1876195) (lf 3473791)) (node (lf 102814874558611) (lf 13490512009) (lf 130307900154029) (lf 1523875)) (node (lf 368681) (lf 7583965261) (lf 3187075) (lf 136353804124246))) (node (node (lf 11476885643) (lf 1482805) (lf 6241869909) (lf 3473761)) (node (lf 99516339658901) (lf 1135011022429913260) (lf 1908841) (lf 128652524994576)) (node (lf 103914386186381) (lf 120410282221707) (lf 132506990739632) (lf 16643981347)) (node (lf 6912663591) (lf 5839167571) (lf 3277079) (lf 16644874360))) (node (node (lf 5301723147) (lf 31339772698647) (lf 139103053766813) (lf 3539307)) (node (lf 87421443301523) (lf 1679561) (lf 136905372803273) (lf 131951596797976)) (node (lf 10805829787) (lf 14027432139) (lf 112434676557187076642734132) (lf 1523779)) (node (lf 12416589993) (lf 14832804051) (lf 3309867) (lf 12416589993)))) (node (node (node (lf 4764852231) (lf 7315234829) (lf 16711868617) (lf 3547567)) (node (lf 97316511015049) (lf 101717107974297) (lf 193520355377184) (lf 3424633)) (node (lf 6789122479188201341064) (lf 127007486173319) (lf 62129722712109) (lf 117658348077086)) (node (lf 88521357598865) (lf 113813078204559) (lf 1711436585663037500) (lf 15369617486))) (node (node (lf 1812045835) (lf 132503030833297) (lf 12765570287955624935450) (lf 3277139)) (node (lf 5570256915) (lf 8389107757) (lf 1892455) (lf 85771570872336)) (node (lf 120409073885339) (lf 1646729) (lf 139104127393965) (lf 14362001443)) (node (lf 1417385) (lf 132505178595533) (lf 3293443) (lf 126458467762266))) (node (node (lf 86321394720907) (lf 4094107701) (lf 68725718605901) (lf 3162467)) (node (lf 17044108140551) (lf 12483739806) (lf 66527500755017) (lf 85772107743256)) (node (lf 8117414157133615939732) (lf 129206509461643) (lf 7852548179) (lf 12483739702)) (node (lf 127005875314855) (lf 6107586579) (lf 3440927) (lf 131956831289446))) (node (node (lf 81605370651179753903570950) (lf 1396146674501730326) (lf 995415378645057692) (lf 3285391)) (node (lf 118208171548823) (lf 1876181) (lf 9150634525732254580904) (lf 10940022812)) (node (lf 10671546511) (lf 14832771277) (lf 1135043461982748852) (lf 1523813)) (node (lf 15637749897) (lf 2007253) (lf 3522863) (lf 15637749897))))) (node (node (node (node (lf 1138823) (lf 102815948431499) (lf 1540282755446358086) (lf 3359031)) (node (lf 113810124972175) (lf 3825655861) (lf 778271) (lf 3506545)) (node (lf 118209782145171) (lf 56630687948871) (lf 1630362445917274154) (lf 15369207836)) (node (lf 2214846489) (lf 15906480269) (lf 1693419988130267192) (lf 16644522104))) (node (node (lf 11208351879) (lf 12685025453) (lf 136353804878024) (lf 3293509)) (node (lf 6493974569610265067656) (lf 136901614182553) (lf 126459139874978) (lf 3375485)) (node (lf 50029859659795) (lf 1646665) (lf 110016824868412175078228012) (lf 128653464518686)) (node (lf 352291) (lf 113813011087502) (lf 139104597410012) (lf 138552290541646))) (node (node (lf 5033385995) (lf 1466419) (lf 120410684874907) (lf 3391835)) (node (lf 12013723795) (lf 139100906021045) (lf 1612345848116068390) (lf 12483428368)) (node (lf 8043618172539877081226) (lf 50033081278475) (lf 1657386792527921232) (lf 1335397)) (node (lf 1876149) (lf 132505178579089) (lf 3482023) (lf 15435874405))) (node (node (lf 918828892453707914) (lf 12685090997) (lf 6241755165) (lf 3539303)) (node (lf 47830836371475) (lf 21475295264) (lf 108807751456828358694338600) (lf 10201096216)) (node (lf 18144022454287) (lf 1053962173263995018) (lf 203417436438578) (lf 12214640694)) (node (lf 3825541159) (lf 117661972979858) (lf 3227941) (lf 138554169589866)))) (node (node (node (lf 1335435) (lf 1053944578930204834) (lf 14430134471) (lf 3350935)) (node (lf 927820697673220230) (lf 8120639543) (lf 6376054863) (lf 3424627)) (node (lf 1253401) (lf 98531217785703672605851654) (lf 129758144512202) (lf 136349911810076)) (node (lf 2214830105) (lf 44535523106831) (lf 16712114361) (lf 1876035))) (node (node (lf 7305658333200028598407) (lf 15906349229) (lf 136353670561944) (lf 3342663)) (node (lf 7674638256168252850312) (lf 12685107355) (lf 860261) (lf 3383707)) (node (lf 87421711769747) (lf 14027399367) (lf 132507057873069) (lf 12214255651)) (node (lf 1400995) (lf 62127843434569) (lf 1139544861982818492) (lf 126458199326806))) (node (node (lf 10403045515) (lf 837769598330101922) (lf 120960977551514) (lf 3375457)) (node (lf 7748434236364146507923) (lf 139100905971869) (lf 1044962122311188646) (lf 9664503824)) (node (lf 86322065875085) (lf 129206509478091) (lf 132507057856689) (lf 15704809578)) (node (lf 6912548903) (lf 1080978823360086160) (lf 3211535) (lf 16107044965))) (node (node (lf 5301739535) (lf 16443154581) (lf 121510733455517) (lf 3359083)) (node (lf 47832447049751) (lf 811075) (lf 132506789404841) (lf 15369175064)) (node (lf 10551960966121102983182) (lf 6241787981) (lf 8121131093) (lf 131953610063926)) (node (lf 11879653543) (lf 7852433491) (lf 3309863) (lf 11879653543)))) (node (node (node (lf 1543577607) (lf 7315234859) (lf 118211594469526) (lf 3473729)) (node (lf 79724190736521) (lf 3825541145) (lf 193520355475536) (lf 3342709)) (node (lf 10268876937) (lf 127008023060679) (lf 129207784521898) (lf 12483543070)) (node (lf 270361) (lf 12322848423588720590862) (lf 68727329366077) (lf 117661569302606))) (node (node (lf 110511187435657) (lf 20267221006) (lf 50033349713947) (lf 3359055)) (node (lf 3422740499) (lf 4094074909) (lf 1908965) (lf 3506559)) (node (lf 120407060603027) (lf 1712329) (lf 139104396091597) (lf 1335363)) (node (lf 10773348927599370633250) (lf 7583965257) (lf 3195139) (lf 138552827412566))) (node (node (lf 13624369291) (lf 3825639475) (lf 6241869901) (lf 3490145)) (node (lf 117108525703317) (lf 1532087) (lf 66528037642343) (lf 131951059927056)) (node (lf 121506572230797) (lf 129206375243915) (lf 132506990543024) (lf 16644333688)) (node (lf 6912532487) (lf 6107603027) (lf 3244315) (lf 16912449637))) (node (node (lf 2080497671) (lf 30239992635415) (lf 139103053717661) (lf 3178861)) (node (lf 118207768879251) (lf 1745097) (lf 136905372803241) (lf 136349643374616)) (node (lf 10805829783) (lf 14832738507) (lf 139104933028053) (lf 13825949774)) (node (lf 11879653513) (lf 16443416787) (lf 3359023) (lf 11879653513)))) (node (node (node (lf 2617434119) (lf 11879686315) (lf 14430052505) (lf 3178821)) (node (lf 97317584773263) (lf 136901614297269) (lf 193520221159456) (lf 3449251)) (node (lf 1269787) (lf 127008023044231) (lf 68726792478765) (lf 119857371365406)) (node (lf 88521223381137) (lf 114363102478534) (lf 1711436585662906428) (lf 126457662455886))) (node (node (lf 1812062219) (lf 132503030800529) (lf 12765570287405265141786) (lf 3359063)) (node (lf 5570453523) (lf 8389107741) (lf 57731273482279) (lf 86871082516496)) (node (lf 120407194820755) (lf 15638012041) (lf 8855504637150434525356) (lf 14362632278)) (node (lf 1482921) (lf 114912858316945) (lf 3326211) (lf 128657491050586))) (node (node (lf 112709673787531) (lf 7852204085) (lf 68725718605853) (lf 3309923)) (node (lf 30238650343447) (lf 4094107681) (lf 66527500754985) (lf 86871619387416)) (node (lf 8117414157133615939724) (lf 129207314768011) (lf 7852417075) (lf 12214362166)) (node (lf 127005875298439) (lf 102157552558725185994768402) (lf 3473695) (lf 136354877866086))) (node (node (lf 87420906365067) (lf 1396146124410372118) (lf 1135028616360984732) (lf 3375473)) (node (lf 100615582834823) (lf 125358554317000) (lf 9150666052578913616040) (lf 100066027552796)) (node (lf 720663361889681550) (lf 15906513101) (lf 1117027413064843444) (lf 1876154)) (node (lf 1400875) (lf 1745045) (lf 3162419) (lf 1400875))))) (node (node (node (node (lf 1204359) (lf 129205167038635) (lf 1540282755446358038) (lf 3424567)) (node (lf 113810124955787) (lf 66524279136309) (lf 6376087639) (lf 3539313)) (node (lf 118208171532423) (lf 47834057990151) (lf 1630361895557480490) (lf 126454307012636)) (node (lf 2214846481) (lf 8707854109071898132620) (lf 206716307144760) (lf 16912957564))) (node (node (lf 13355835527) (lf 11879686285) (lf 117661972889752) (lf 3342661)) (node (lf 7674566190327676371080) (lf 833265998702641304) (lf 128658163130530) (lf 3391869)) (node (lf 50029859659787) (lf 5436416071) (lf 110016824881924623227781164) (lf 131951999451166)) (node (lf 417827) (lf 1712209) (lf 139104597409980) (lf 119861129461846))) (node (node (lf 5033517067) (lf 3691421747) (lf 120960977617098) (lf 3490139)) (node (lf 12013756563) (lf 103916399599773) (lf 1612345298024710182) (lf 113259361976336)) (node (lf 1286173) (lf 99739700883462732043010058) (lf 202317723697256) (lf 1876131)) (node (lf 1026919682631073954) (lf 132505178546321) (lf 3514795) (lf 15436914790))) (node (node (lf 1171471) (lf 16443187381) (lf 8389369885) (lf 3178857)) (node (lf 47832446984211) (lf 581699) (lf 108807751488355205353373736) (lf 113259898847256)) (node (lf 18144022421519) (lf 1679437) (lf 203416228479026) (lf 15369420854)) (node (lf 7046766631) (lf 119860996235410) (lf 3260709) (lf 136355548954736)))) (node (node (node (lf 1335443) (lf 1053936882281627786) (lf 14430134423) (lf 3375425)) (node (lf 1187857) (lf 66524279136297) (lf 6376054815) (lf 3539315)) (node (lf 84122774184073) (lf 118211393167559) (lf 129758144512170) (lf 10603487262)) (node (lf 2214830097) (lf 43435743043599) (lf 136905574121656) (lf 16107044931))) (node (node (lf 84122371432583) (lf 15906218125) (lf 1794139) (lf 3162443)) (node (lf 7674638256168252833928) (lf 12550758555) (lf 893029) (lf 3408255)) (node (lf 87421711769739) (lf 1646791) (lf 139104127639757) (lf 12215148598)) (node (lf 1466531) (lf 7583965263) (lf 3129438) (lf 128657222615126))) (node (node (lf 11476787339) (lf 819754100241744018) (lf 120410617757850) (lf 3408225)) (node (lf 86321931657363) (lf 139100905906333) (lf 127558852591782) (lf 15369109520)) (node (lf 103914386186389) (lf 113813212455051) (lf 132506789224625) (lf 16107044899)) (node (lf 56628540153895) (lf 1080978823225868432) (lf 3244303) (lf 16108003440))) (node (node (lf 2080497675) (lf 1499191) (lf 139103053766861) (lf 3391851)) (node (lf 47832446984199) (lf 630857) (lf 136904835915977) (lf 126454038577176)) (node (lf 10551960966121102950414) (lf 7315529805) (lf 8121131061) (lf 136351656640566)) (node (lf 12416524455) (lf 7852499029) (lf 3162411) (lf 12416524455)))) (node (node (node (lf 1543626759) (lf 4094009357) (lf 16711868629) (lf 3506497)) (node (lf 97316511015053) (lf 8120639529) (lf 193520355475488) (lf 3252619)) (node (lf 12416393365) (lf 127008023109831) (lf 1941613) (lf 10603749406)) (node (lf 270353) (lf 12322848423038629232654) (lf 68726792364093) (lf 119860592590926))) (node (node (lf 900812294652502150) (lf 20267188238) (lf 12765570287955625001034) (lf 3457359)) (node (lf 5570224147) (lf 8389107765) (lf 1941733) (lf 3539327)) (node (lf 102814874558603) (lf 15638077641) (lf 139104396091565) (lf 13825064995)) (node (lf 1384611) (lf 5436416017) (lf 3227907) (lf 14630559834))) (node (node (lf 13624500363) (lf 4094074931) (lf 8389369947) (lf 3514795)) (node (lf 954862087250813074) (lf 1532063) (lf 62129454243913) (lf 136349106503696)) (node (lf 6936696433977169445004) (lf 129207314800843) (lf 132506722107568) (lf 16912449571)) (node (lf 88859811120682653817520134) (lf 6107619411) (lf 3391773) (lf 16913309820))) (node (node (lf 5301723143) (lf 1396146674501828646) (lf 139103053652125) (lf 3244397)) (node (lf 87421443301511) (lf 1876169) (lf 132506789159081) (lf 138548666662936)) (node (lf 10805829775) (lf 15906480331) (lf 139104933028021) (lf 14362820694)) (node (lf 15637815465) (lf 14295916693) (lf 3457327) (lf 15637815465)))) (node (node (node (lf 4764917767) (lf 12684992683) (lf 16711868569) (lf 3195205)) (node (lf 114910844559503) (lf 101717107875993) (lf 1859683) (lf 3539321)) (node (lf 17044376608787) (lf 963883583378350214) (lf 68727060930637) (lf 10604027934)) (node (lf 88521290514584) (lf 936862535504150670) (lf 1711436585126035516) (lf 128656685744206))) (node (node (lf 2885804043) (lf 97318323159184) (lf 121510733439179) (lf 3424599)) (node (lf 10403094675) (lf 68723570745373) (lf 57731273252903) (lf 9663963152)) (node (lf 120407194820747) (lf 1663051) (lf 9298226494919463764140) (lf 14630469667)) (node (lf 1876137) (lf 132505178595529) (lf 3350935) (lf 131956025983066))) (node (node (lf 95118293082253) (lf 7852236853) (lf 8389369941) (lf 3359079)) (node (lf 47830836387863) (lf 21475328056) (lf 66528037642313) (lf 10939990040)) (node (lf 8117414157133615890572) (lf 1053962173398221003) (lf 6644457523) (lf 113261912113206)) (node (lf 819747502366670982) (lf 120410953392339) (lf 3490079) (lf 138553901154406))) (node (node (lf 113809185431691) (lf 12416639143) (lf 778331) (lf 3441009)) (node (lf 118207768879239) (lf 1630279) (lf 1925227) (lf 12483526684)) (node (lf 1318945) (lf 14027432077) (lf 1135041811574325428) (lf 15436562534)) (node (lf 7181017131) (lf 16443482325) (lf 3277107) (lf 7181017131))))) (node (node (node (node (lf 1335431) (lf 129205167022219) (lf 1540282755446259734) (lf 3522871)) (node (lf 113810124955783) (lf 3825655849) (lf 6376087631) (lf 3359091)) (node (lf 118209782145159) (lf 56630687883271) (lf 130307900334283) (lf 128653330300956)) (node (lf 2214846481) (lf 1695823) (lf 206716307046456) (lf 14362001475))) (node (node (lf 11208417415) (lf 15906250925) (lf 136353804877976) (lf 3162439)) (node (lf 7674638247921714299016) (lf 1116994424628740264) (lf 1876069) (lf 3416479)) (node (lf 10404098780955983101962) (lf 7047028807) (lf 139104396091627) (lf 136350046027806)) (node (lf 811043) (lf 5436465229) (lf 139104597278908) (lf 14362124374))) (node (node (lf 9597722763) (lf 3691405331) (lf 990912328639266970) (lf 3244381)) (node (lf 14161240211) (lf 139100906021037) (lf 127558852821190) (lf 117657408552976)) (node (lf 85837127663781805736280076) (lf 99740291179273090748661770) (lf 202317723697232) (lf 15435874339)) (node (lf 1368103) (lf 941365585509941392) (lf 3547567) (lf 15704342629))) (node (node (lf 1140973575) (lf 12685058197) (lf 105181121517887267174711324) (lf 3309929)) (node (lf 30238650327047) (lf 614467) (lf 136905372803303) (lf 117657945423896)) (node (lf 17044242358287) (lf 6241755211) (lf 2007157) (lf 126456051843126)) (node (lf 3825541129) (lf 1744981) (lf 3309861) (lf 138554572243056)))) (node (node (node (lf 89070240874630) (lf 1417261) (lf 14430036119) (lf 3408193)) (node (lf 10035389081661512728588) (lf 66524279136281) (lf 6375989279) (lf 3277173)) (node (lf 10268893333) (lf 127007486189767) (lf 129758144315562) (lf 10940039198)) (node (lf 270365) (lf 12322848423588720623686) (lf 2072701) (lf 16643981379))) (node (node (lf 92919001325703) (lf 2886000655) (lf 51133398278219) (lf 3244363)) (node (lf 1204243) (lf 846779546229620890) (lf 958565) (lf 3441023)) (node (lf 120407194837147) (lf 15638012103) (lf 139104127639725) (lf 1523747)) (node (lf 1859747) (lf 5436465169) (lf 3162371) (lf 131955757547606))) (node (node (lf 13624270987) (lf 837768498751226002) (lf 1810525) (lf 3440993)) (node (lf 99516339626131) (lf 851282596235411612) (lf 127008761233574) (lf 126453501706256)) (node (lf 121506572230805) (lf 129207314784459) (lf 132506990739664) (lf 16107462768)) (node (lf 3691307015) (lf 1728595) (lf 3490065) (lf 16643981413))) (node (node (lf 43432789794827) (lf 31339772796967) (lf 121510733389981) (lf 3457387)) (node (lf 84023517438318590189256710) (lf 11953940565911115726914) (lf 136904835915945) (lf 128653061865496)) (node (lf 10551960965571011592206) (lf 7315628109) (lf 8389566549) (lf 138550679928886)) (node (lf 15637749927) (lf 1745107) (lf 3244331) (lf 15637749927)))) (node (node (node (lf 2617368583) (lf 7315365933) (lf 14430150809) (lf 3522881)) (node (lf 114908697059469) (lf 8120639513) (lf 1585318752055590944) (lf 3375481)) (node (lf 10805780617) (lf 118211393151111) (lf 68727060930667) (lf 113260301500446)) (node (lf 88521357631633) (lf 114912858300615) (lf 1711436585663037532) (lf 13825253454))) (node (node (lf 1138699) (lf 166029074677774) (lf 12765570287955625000986) (lf 3490127)) (node (lf 3422773267) (lf 4094009373) (lf 2007269) (lf 83572547584016)) (node (lf 120407060603019) (lf 1908937) (lf 132507057627309) (lf 13825761358)) (node (lf 1482915) (lf 7583965201) (lf 3260675) (lf 15369715802))) (node (node (lf 7453250302387237781643) (lf 7852171315) (lf 6241869853) (lf 3539297)) (node (lf 1237015) (lf 1499295) (lf 62129454243881) (lf 138548129792016)) (node (lf 8117288054694580748428) (lf 120410416439435) (lf 1085497268139327664) (lf 16912769148)) (node (lf 100616656707719) (lf 5839151123) (lf 3359007) (lf 128658296356966))) (node (node (lf 5301854223) (lf 1396146674501828630) (lf 1135028616763703500) (lf 3309933)) (node (lf 100615985504407) (lf 1745101) (lf 8855486620552901755048) (lf 86871887822876)) (node (lf 10671579279) (lf 13758980237) (lf 139104664330421) (lf 14631256154)) (node (lf 15637881001) (lf 1810645) (lf 3506479) (lf 15637881001)))) (node (node (node (lf 13355786375) (lf 11611234445) (lf 16711852185) (lf 3227973)) (node (lf 114910844559501) (lf 136901614297241) (lf 7181492323) (lf 3187075)) (node (lf 17044376608779) (lf 1035941177416278150) (lf 68727060930605) (lf 15369224222)) (node (lf 1335331) (lf 114363102478478) (lf 139104664527069) (lf 131955220676686))) (node (node (lf 5033287691) (lf 131953275011216) (lf 121510733439131) (lf 3490135)) (node (lf 14161191059) (lf 11658900734476825231388) (lf 1612345848116297798) (lf 10939924496)) (node (lf 120409073868947) (lf 50033081294923) (lf 9298240007367613317292) (lf 14631067738)) (node (lf 1482925) (lf 114912858284177) (lf 3416479) (lf 136354072559706))) (node (node (lf 112710479126669) (lf 12685058227) (lf 6241820701) (lf 3424615)) (node (lf 47832447000599) (lf 175925887434784) (lf 66528037642281) (lf 100065759117336)) (node (lf 1302559) (lf 981897982156300426) (lf 203417436569682) (lf 117659958689846)) (node (lf 1035920284480454790) (lf 120410819158163) (lf 3522847) (lf 131957099724906))) (node (node (lf 87420906365063) (lf 828762948696850582) (lf 778327) (lf 3457393)) (node (lf 118209782161559) (lf 47834058006599) (lf 1630362445917470794) (lf 113260167282716)) (node (lf 2214846493) (lf 15906611405) (lf 2039929) (lf 15704997994)) (node (lf 7181000715) (lf 1761367) (lf 3309875) (lf 7181000715))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fae1d68481071d 0x1fb617282eb097d 0x1fbe0d081a70981 0xe7a3f8c33305f5) (w 0x19723f9c3a30656 0x1aac2eb465d8d56 0x1fd6355860c8baf 0xe7a3fbc04d0111)) (q (w 0x171c30b47f98776 0x18523fdc2e30c2f 0x1ff62ee82e30b8a 0x18443ffc69b0d31) (w 0x200e17185831003 0x19f634c869b0cf9 0x17ca402c41b05f5 0x1a6c32745f38d56))) (q (q (w 0x1264404c699100f 0x120c24c480b8b0a 0x134c2c0480d8312 0x20462eb864a901f) (w 0x1aa42d6481382da 0x1a642c245c98b92 0x1aac35446998b82 0x205e2d6864b102b)) (q (w 0x197434b48198932 0x206e269880f097e 0x207639283b70d75 0x1314330c5c30cc1) (w 0x205640a8696903f 0x1a5c2c148218b5a 0x20961aa84449047 0x1fc2413c1ef09f5)))) (q (q (q (w 0x20ae1d0882986e2 0x1aa4416c6ab0cf5 0xeec1df82fa905f 0x20ce2e385de9063) (w 0x148c2f186950ce9 0x173e32a85ce8a47 0x19ea41ac1d10461 0x1acc2d648378be6)) (q (w 0x16b42e386b49073 0x1a042ed45df8bbe 0xbf41d0483b8bea 0xedc0c88498907b) (w 0x20ae41583a2907f 0x210623e84830e35 0x17ea421c64b0931 0xa2c13a45fb8d3e))) (q (q (w 0xc7c1dc82fa908b 0x8842d248478656 0x149c2a74849843a 0x21361f788289097) (w 0x462427c73b001d 0x1954329429d853a 0x18d2429c61510a3 0x195431b46358d02)) (q (w 0x17062e086048c6f 0x3a302c6ab0c81 0x1d5c00746418e7e 0x1cc6398800e8e7f) (w 0x189242ac12b025a 0x215e2f482ef0b7a 0x16b242cc3150735 0xd2422546af8d5e))))) (q (q (q (q (w 0x105c402485b88da 0x214e42982e0900b 0x8d442ec5c30be9 0x21400746138c26) (w 0x120423f873b0f26 0x1d163a2800e90bf 0x1834301c6ab0c05 0x12dc2d1486184f2)) (q (w 0x1a6c31e4863896a 0x18ea433c5d910cb 0x1cb4007463b8d56 0x17d434086b08e5b) (w 0x21a611a85f58b5a 0x1ec22e3c5c70bf1 0xbea2fcc75f0516 0x1a9c352486b88da))) (q (q (w 0x17162e285dc90db 0x17763d4873b0389 0x169239dc61b05dd 0x712437c4b5096e) (w 0x17a23abc7d50eae 0x158a2dec1b30b7a 0xe8a2f4c5bf0d12 0x11f432044118822)) (q (w 0x21c616a87588c83 0x6ca439c47f0ee9 0x184c17045238a46 0x190e353864290eb) (w 0x21de3d784e70f55 0xe841cd804f0111 0x21ee1ab844490f3 0x1aa243ec3d50f71)))) (q (q (q (w 0x1aa62d682e10fea 0x1ff40b647f58576 0x1cde39b800e90ff 0x220623f84830e31) (w 0x1c8a441c4830e41 0x221e2418885893e 0x1c3a444c4830e3d 0x11bc0ab488b8906)) (q (w 0x8d441d816c911b 0x77e0d481de9077 0x223e0f581ef0aa9 0x5b2359c6550d65) (w 0x12dc2c645df8bbe 0xcdc2aa48918966 0xdc41e648938666 0xf361d083a30666))) (q (q (w 0x14fa2e1c5c30cfd 0x19aa33fc4b506f6 0x161a335c6970d56 0xe8233ec5430cfa) (w 0x184c17148958632 0x1a2e34d868a8c27 0x166a343c6ab0d0d 0x16fc35286ab8ad2)) (q (w 0x225e0e886128b7f 0x22663b081d10f71 0x126a343c6870cf5 0x1a5c2c3489b9012) (w 0x227e1d283a0913b 0x19f2450c4b50a79 0x16ba33ec51709a6 0x42f088a38d3e)))))) (q (q (q (q (q (w 0x7f40ff88a58366 0x22a62688582914f 0x1b0a455c56b0b09 0x22b63b987130106) (w 0x1a22457c5690e4d 0xa2c3f046898d4e 0x22be45787289163 0x16be2d885af0001)) (q (w 0x158a2d8c32b0641 0x16c41cf45638ad2 0xa2c37945b18746 0xef417d48b38512) (w 0x22de1478584916b 0x744262489b9136 0x6bc25884a29173 0x14402985128947))) (q (q (w 0x22f61aa83a29177 0x22fe026804f0a25 0x1522460c28b05c5 0x149c28648c3876e) (w 0x18ce4168632918b 0x20b624084830e2d 0x168a463c84106aa 0xac42d348c98ace)) (q (w 0x149c2d148cb8ace 0x233e24186da919b 0x21aa468c4830e21 0x234e222886b88d2) (w 0x15ea445c88b001d 0x145446448d587f2 0x4fc22448d78abe 0x236e241872291b3)))) (q (q (q (w 0x15ea337c6810cdd 0x1a9c336468184c2 0x23761f983e28cdb 0x153a46fc3bd0741) (w 0x170c46148e189d2 0x230c41b823291c7 0x230e0e88274906f 0x1ee2472c51509fd)) (q (w 0xff42d448e788fa 0x18b634f862c91d3 0x169a475c3550899 0xcb418f48ed8ae6) (w 0x145c2a3431f8826 0x197e34d865e91df 0xe7a34dc3150745 0xa420948f18096))) (q (q (w 0xfdc17d48f3804e 0x23de1bc833311eb 0x112247cc30d0735 0x7d427c48fb86e6) (w 0xbea47ec54f0aa6 0xc5c20948ff87f2 0xbec1fb84489203 0x241619682fa9207)) (q (w 0x8fe12081b9047d 0x13fa120c8f70895 0xfc41f248d791ae 0x242642e8232920f) (w 0x186a36ec6dd001d 0x186e17780011146 0x6ca0dac1b5001d 0xfe42d1485790ae))))) (q (q (q (q (w 0x242e1f784449147 0x1252486c32d0639 0xedc24c485390a6 0x1a0e32a8682921f) (w 0x2446236834f0895 0x104a489c3550735 0x1a43604915865a 0x23ee47d844c922f)) (q (w 0x20562d688150b09 0x205c24a49198ad2 0x190e32186ac9237 0x115448ec5ad086a) (w 0xd0c30d491f88fa 0xcac266433f867e 0x8ac2d14921866a 0x111402983609247))) (q (q (w 0xaec16f49258892 0x14f61bf853c924f 0xd2494c51709fd 0x155200fc01f0662) (w 0xa5c171433189ce 0x153c113853c9257 0x204424c453d8aaa 0x24b618a84129023)) (q (w 0x23c2497c4550871 0x182c31848f180a6 0x24c600083470b76 0xd2c499c52d0a15) (w 0x194e3418652926b 0x1a0e26a83b30a85 0x18f631e88070929 0x1322403c81102d1)))) (q (q (q (w 0x1262408c1d909d6 0x1acc31f49378752 0x24e620386b38b5a 0x246a49dc6ad0b59) (w 0x1a9c356493d88aa 0x165c352c5ad0d4a 0x189631282ee8d5b 0x18fa49fc6a30b31)) (q (w 0x3ac49c463f8caa 0x195c30b89269273 0x181e30c86069283 0x18662d682770d6a) (w 0x250e1cf80250735 0x240418b80210745 0xe6c4a18320928b 0x25261d68546928f))) (q (q (w 0x5a2410c821101d 0x20bc2d6494b81d6 0x253626984be905f 0x76627781d90991) (w 0xc7230fc61f05dd 0x253e26384c90052 0x133a4a8c319099d 0x251a413c4c7104e)) (q (w 0x188c17749538696 0x25561a784448c47 0x12fc26281e509c9 0x191632a864483cb) (w 0xd7a32ac9410929 0x2506286850b00aa 0x190e2d68643086d 0x153a4abc3030fd5))))))) (q (q (q (q (q (q (w 0xa24171495989ce 0x93e0d6824e92b7 0x15ea0eec1a903b9 0x12dc2be457b896e) (w 0x12960d784a48afb 0x822126c1ad0499 0x6ac10542098356 0x8360d5820c8417)) (q (w 0x92a2bcc4b70af1 0x12d429d424b835a 0x13de25984f68a77 0x14fa27dc4b309f5) (w 0x12cc27c453f896a 0x235625b88d489f3 0x1382340c4b70d01 0xb9c1a344e18956))) (q (q (w 0xd161738344868f 0x138a100c1a30401 0x12ac27244e38956 0x15c6257857089cb) (w 0x1492124c1a50491 0x12b42904525895a 0xf6e17483da8a43 0xc2a0eac1a103a9)) (q (w 0xb94184430b85ca 0x12860d384a08613 0x24ba42fc85f1101 0xb9c498492f88fa) (w 0x229e0d188a69263 0x24f219fc2e7067d 0x120c403493d88fa 0x16e62dc8000900f)))) (q (q (q (w 0x22ddc5bb0001 0x16d400045b38b66 0x62db80008b6b 0x6ca2dbc5e10365) (w 0x17940d945e18bc6 0x6ce2f381b28bc7 0xbba2f2c61d05dd 0x1ad42d642ef8c42)) (q (w 0x16b635885ac8bcf 0x19622eac6a70ba9 0x1a7c313461d8d3e 0x17b634f85ec8c43) (w 0x17922d9c6a10b65 0x1a542da45e58d42 0x178634a85e08b6b 0x230fc6950c3d))) (q (q (w 0x19e42f140018cf2 0xbbe33c82ee8bc7 0x188a2dcc6490b71 0x182c30046238c92) (w 0x16ee30585ba8c03 0x3a0d4c1a9001d 0x6bc00741b7836e 0x67e0cf800e835f)) (q (w 0x3a0d5c1ab001d 0x1ccc00741ad835a 0x189e3a1800e8c17 0x3a324c70f001d) (w 0x1d3c00746598e92 0x1a5637c800e8cf3 0x3a34fc753001d 0x1afc00746a18e96))))) (q (q (q (q (w 0x1e00381c4801f 0x712005c00b0389 0xbac250400d801a 0x12c425241c58952) (w 0x12961f986808943 0x24e2340c48d1295 0x21cc40c46a7891a 0x6e427c85548d63)) (q (w 0x6b227cc8a1044e 0x154a35ac00b000e 0x172430646bf86fe 0x1c3e41785468df3) (w 0xd8a399c53311f9 0xe841cd8743809e 0x155411388a08e93 0x8ac29d474b8a9e))) (q (q (w 0xae42de474f8b4e 0x24e637c82e28ea7 0x200617188010b0d 0xd12387c5170e1d) (w 0x17140b44045808a 0x1be416f494b9072 0x257615886a88df3 0x14fa4afc2c90b4d)) (q (w 0x142c28989618442 0xc1417f833e92c7 0xcfe3118666860b 0x112a4b2c5271281) (w 0x19ac494496786aa 0x19ae2b4849f101e 0x215a407c0651079 0x168a4b4c51f0a3a)))) (q (q (q (w 0x168a3a7c5730e9e 0xd544b1496b8ae6 0x48422d843692db 0x25c613485a892df) (w 0x3524b9c2690af5 0x25d60ae815b017a 0x104a4bbc0250825 0x25cc2d4497987ca)) (q (w 0xdcc285497b8b46 0x13fc109852492fb 0x24761a0891c8a4b 0xbea4bfc1e909c1) (w 0x16a44c0c47308ea 0x261624e85649307 0x25ec451c3f71145 0x19d633a8520930f))) (q (q (w 0x262618984e9098d 0x153a4c5c4a1098d 0x15424c6c32f0656 0xe3a4c7c553066a) (w 0xd821b3c36b06ce 0x25fc2c2438f86ea 0x191c233497f8b02 0x2ec1ed44678c3e)) (q (w 0x142a1edc5610abe 0x29230fc529069e 0x16f4334464786ee 0x264e10e82089323) (w 0x13224cac35b0895 0x16a2197c4cf065e 0xe942a749978556 0xccc19b884a9333)))))) (q (q (q (q (q (w 0x112c06383e29337 0x267e19b874a933b 0x25ea4d0c3030805 0xd84225497b8a66) (w 0x24941f18009018e 0x205446582de9347 0x269620f82fa9197 0xbea4d3c3ad1031)) (q (w 0x25824d4c46f08d6 0x2586285851306fe 0x138a40bc817092d 0x164427f433f867e) (w 0x26b601481dc9357 0x235a4d7c5330b45 0x112422583cf067a 0x13244d684c691af))) (q (q (w 0x26c6227891a935b 0x26ce29483c30a9d 0x26d61eb80e30811 0xbea4dbc5290a15) (w 0x105417d49b989e2 0x14410449bb8832 0x14c628585130a62 0x124a4dec4ed098d)) (q (w 0xcb44a749bf88ba 0x10844d249c1898e 0x26764ce8444934b 0xc0c1c489ab07b5) (w 0xa6c2c649ab83ca 0xd3c499429b8aea 0x270e16185a69267 0x14b44cb49c58aea)))) (q (q (q (w 0x1a2c2af49119222 0x134426149978d5e 0x272616685a8938f 0x86c11e49cb8a5e) (w 0x273e251850a939b 0x14424e8c49d0a19 0xf544d04511867a 0x155a359c6b31343)) (q (w 0x14542d249d38472 0xdfc1ba844493ab 0x27661bc82fa93af 0x16924edc05d0145) (w 0x14a417d49dd8a6a 0x278618a84c693bf 0x278e1cd832d128d 0x26724f2c3ef1049))) (q (q (w 0xd2c17d49e78692 0x18ac176830a93d3 0x10c05885bb1262 0x100c21a8437003a) (w 0x8841044931880a 0x159412b857093d7 0xfcc41249ed8abe 0x1d3c17d49ef87fa)) (q (w 0x279e17b89e68e9f 0x25ae435896b05f5 0xc2a4f8c9a90895 0xc2e2028403003a) (w 0xe7a498c3d51261 0xd6428989f3809a 0x266c451842293eb 0xfdc4f249f78a4e))))) (q (q (q (q (w 0x26de1a589b693cb 0x12524fcc3970889 0xd2440248099012 0x27f6179847893f7) (w 0x73626d81cd0981 0x5b213bc55b04ed 0xcf41cf455b81d6 0x280617e84be93ff)) (q (w 0x23d2501c02303b9 0xd641cf4a0586e6 0x1fe61a587f8940f 0x2164504c3750a9d) (w 0xe6a505c3b909ce 0xee445a4a0d8696 0xef4278874a916b 0xef447c4a0f85f6))) (q (q (w 0x254e178895291f3 0x149c4cd88a305f5 0x28463fd86569147 0xe82509c1f10aa9) (w 0x1d0e18a88590e86 0x285617882f70845 0x13e250bc3370845 0x28243a544f986ea)) (q (w 0x13e627c88fc9413 0x192c31d86051261 0x17f4124463b892a 0x194e32984988bfb) (w 0x12fc498c4d10e95 0xe841cf82fd0692 0x25460ed89509433 0x133250dc3ef07c9)))) (q (q (q (w 0x3044964a1d83d6 0xcdc4134a1f818e 0xac41704827898e 0x25ee17b897a9443) (w 0x7724dec30f1379 0xdec17d4a2383d6 0x289e17b853a944b 0x5ea514c3d50809)) (q (w 0xf542014a2b8256 0xcb44cd8748945b 0x18043124a2f85e2 0x1692518c2570492) (w 0x23dc2d14a3386fe 0x28de2c485a2946b 0x153a51cc60704f1 0x153a51dc2fb06fe))) (q (q (w 0x193251bc533146e 0x15f22dfc4950b7e 0x7d427d4a3d87f2 0x17b41004a3f866e) (w 0x1bea521c5b71483 0x115422b876f0592 0x291e095872c948b 0x113232ac4650ca9)) (q (w 0x29261f084130732 0xd8a525c2970ed9 0xe8a526c3a30776 0x293e48083170886) (w 0x240418b83ef1055 0x291e0968a4694a3 0xb7a529c5690ed9 0x166a52ac291056a)))))))) (q (q (q (q (q (q (q (w 0x96e15a82df04b6 0x166e09181250b71 0x1cb2476c47311d9 0x295e3b2800d0016) (w 0x295a511c0231445 0xdec2874a57800e 0x296e12f85a694b3 0x297622580c70889)) (q (w 0x10a252fc2cb0b4d 0x295a213c42705e6 0x4c40ac44298eca 0x7a530c2c914af) (w 0x7e05280a903e6 0x2002067c0cf14ad 0x2f40ae41f389a6 0x1f439640bd82b6))) (q (q (w 0x88c2a948018102 0x484244816a94af 0x299618782fa94c7 0x22bc232889f1135) (w 0x226e0c587270e52 0x19c430381d104f1 0x226c4c3851509fe 0xc5c48080d70042)) (q (w 0x4e446c86f71116 0xd5c19e849f0e26 0x231c46d84430882 0x233c4dd8727051e) (w 0x21044168349100a 0x19c624188891102 0x222c47984a1099d 0x19c43908a1f062a)))) (q (q (q (w 0x220446383570886 0x19c62418841105a 0x143c39281fb106d 0x128426883b906f6) (w 0x133c26686bb05f6 0x8c04083dd0666 0x194025888b128a 0x287c42c83150746)) (q (w 0x210441688811112 0xccc51248378906 0x23ce489850b1137 0x8d40e882d311a1) (w 0xe8c0328a1f8e26 0x120c18b88371106 0x1ca2533c881105a 0x1a34477855f1192))) (q (q (w 0x63437b46858d0a 0x236c44386848d1b 0x220c25185c711e6 0xdec41b8a670e4a) (w 0x23dc17d844b0772 0xf744a183a50666 0x222418b8901079e 0x1a16420882d1102)) (q (w 0x232620988f713f1 0xbec1ee83f70889 0x27e644488811082 0x19c4445810711a1) (w 0xd5c47b84490182 0xf7441688c913f2 0x2104440888905f6 0x232641683bb077e))))) (q (q (q (q (w 0x27e622380c11115 0x1c9c24f88af1035 0x299e22288409037 0x2324416807d073d) (w 0xc5c040839c94d3 0x29b6226884094d7 0xf84536813f0e25 0x222a537c8811082)) (q (w 0x22045358a6f14d2 0xe82534c8c9105a 0x7a537c3170102 0x23f41158063033a) (w 0x26ec1fc84f90b4e 0x231c18a84410266 0xe8418682fb082e 0x29bc44588890692))) (q (q (w 0x29a41ab88811192 0x112200fc82d1082 0xd24481406390d6 0xe84186801f033b) (w 0x2324537888b07c2 0x22044168a6906ae 0x22da00fc8891082 0x9e430188af0d2e)) (q (w 0xcdc4c5888303a2 0x30406b88c7033a 0x233c4dd8727051e 0x23444448349100a) (w 0x7c1cc84130206 0x2324537888b07c2 0x210453483571102 0x1684157419d905a)))) (q (q (q (w 0x8e42a782d9041a 0x18c2248893066e 0x3040618103033a 0xf8400f83990826) (w 0x22044448a6f1116 0x29a41ab88c71192 0x8d200fc82d1082 0x1c842f984cd038e)) (q (w 0x19417181f30c1a 0x7c39288c90742 0xd2444089bb0e4e 0x2224420882d14d2) (w 0x112423886f70316 0x26ec3938671051e 0x20b453483491102 0x222a0cec8891082))) (q (q (w 0x40e4408103020e 0x233c081819d11a1 0xd5c209841b066e 0x20b4186884114d2) (w 0x1a2446b419d9102 0x26ec39341f38cda 0x40c468439989a6 0xf84537888a8b43)) (q (w 0xd5c4648881033a 0x676534882d1082 0x220420986710b41 0x1686416884106ae) (w 0xc5c44588d90e25 0x21ac1ee84490b42 0x2204444819d05f6 0x210453483570692)))))) (q (q (q (q (q (w 0x26ec40d419d905a 0xbf418a88831037 0x21041a488811112 0x7c392819d105a) (w 0x22de53488c711b6 0x22244dd866b0e4d 0x21041a4833d1102 0x29a446388db105a)) (q (w 0x674394801f0e4a 0x26ec2508826833b 0x220a335c8811112 0x7c45b866b033a) (w 0x20b453488c70692 0xedc33e401f9082 0x19ae4cf84f8833b 0xe6c44488811376))) (q (q (w 0x25144fc467d905a 0x220e420882d1102 0x23dc44185a10891 0xa3c0ce87250cfa) (w 0x1aec420810311a2 0x12e446d8729003e 0x233c4dd87270826 0x6764448881100a)) (q (w 0xe8c47b804b088d 0x6742d0c3570736 0x676420882d1112 0xe6c2d088f71105) (w 0x2224209819d0692 0x676420882d1102 0x299c47b8089073d 0x67418b801f1112)))) (q (q (q (w 0x23c233ec82d1102 0x20b44448a6d11ee 0x20b433e887b0cfa 0x26ec27c467d9082) (w 0x12e446d881b0e4a 0xc341a4839705fa 0x674420867d1112 0x150a0cec82d1102)) (q (w 0x22bc269855f0d0e 0xef41cd45438e4e 0x198c2e38a1e8cfb 0x19429e84d1097e) (w 0xd34478839f0896 0xc34445884705f6 0x12e444482fd062e 0x67444383dd07c2))) (q (q (w 0x14f641688811082 0xe6c1a48a0f0cd5 0x22d441688411112 0x12e441688890a7a) (w 0x2204420819d07ba 0x198e01086848a7b 0x222c335c1410e25 0xde4225840d0d0a)) (q (w 0x20b444489bb0692 0x1036440884107c2 0x210441683490735 0x150c444840d1376) (w 0x145c00f86bb076e 0x14f439288db0e52 0x6741e78881110e 0x676440819d0816))))) (q (q (q (q (w 0x222c17d837b13e9 0x22044448317061a 0x1036463882d0a16 0xdec33f88f905f5) (w 0x144c110840d1226 0xf841ee84a30a16 0x210441688811112 0x23dc489453d918e)) (q (w 0x275c4e74543904a 0x150c18683f705f6 0x674463853d104a 0x210441688811112) (w 0xc34469419d8972 0x1034479453d8a86 0x14f41f083dd0946 0x20b44408889118e))) (q (q (w 0x12c120440d9082 0xe6c1d186631116 0x21041f0882d1112 0x14542a3453d9102) (w 0x222c335844a8d0b 0x67443583e1062e 0x2204416853d061a 0xe8229ec8891082)) (q (w 0x24ac393466b8666 0x6440f9860f0832 0x10f417d8805119e 0x221c29e83490886) (w 0x20b4440888907ba 0x236c420801f0d76 0x7ce25c819d081a 0x210422286710891)))) (q (q (q (w 0xe840108878881b 0x14f618683bd122a 0x103446882d30e25 0x222429e886b0ce3) (w 0x210400f882d1102 0x19c229ec1f3033a 0x238c32841f383e6 0x1bdc0c6849b0732)) (q (w 0x7cc227846d08e2 0x222429e8725076e 0x7c35d88411102 0x12844f0401f833a) (w 0x2344206886b066e 0x24b42a185a10206 0x7c39083151112 0x6364208881105a))) (q (q (w 0x26ec17d8989104d 0x222446383490942 0x20b400f8721062a 0x676420888107ba) (w 0x67442c88370481 0x1c8441688811112 0x6360c68841003e 0x17cc287867b0d09)) (q (w 0x1c944f082350942 0x1a741478a3883e7 0x35c081858111a2 0x24b439388af119e) (w 0x71c0ce89bb100a 0x128426384cf09a2 0x7c39083151112 0xd24463818d1102))))))) (q (q (q (q (q (q (w 0x40e416884106ae 0x23dc44583e1088d 0x216442088890046 0x20b444083150746) (w 0x7c3908103106e 0x198c1f0888a833b 0x67426784a10a86 0x20b418a83a31112)) (q (w 0x2104081801f0e42 0x26a423d419d9102 0x143c22583dd06fe 0x248426784a10a86) (w 0x20dc42c818d1112 0xe8c0ce804d1082 0x1c8444083150206 0x7ca0c6c82d003e))) (q (q (w 0xde417d88f9066a 0x19442c83a50896 0x20dc44483150746 0xe8c0ce804d1082) (w 0x1c8444083150206 0x6340e3882d003e 0x40c1ee85a08207 0x7c3908315033a)) (q (w 0x210441688811112 0x2184171401f8906 0x63606181ac8207 0x113422583f113b1) (w 0x7ce42683a0833b 0x240a120c2111149 0xa24081428f91f6 0x133c0f781dc8207)))) (q (q (q (w 0xb543bb4399898e 0xfbc480440d803e 0x103623e840c8937 0xa3a29ec0871129) (w 0x27ac285428f922a 0xb543b945438a26 0x198e240801f0b43 0x1964338c315099d)) (q (w 0x217c0d781a9112e 0x7c043808500ca 0x5e60bc801e8d0b 0x1a14145841d0d3d) (w 0x217c041800f032a 0x1cb400f8085010e 0x7c3318087010a 0x21c04286dd05ae))) (q (q (w 0x21ca343c01f0cc6 0x206e09d82d51492 0x7c331840d0d0e 0xb54439468782f2) (w 0x198c40d840c905b 0x1a120bcc179003e 0x21416b872d0512 0x3c0c8801f010e)) (q (w 0x20c043868702f2 0x5e600f8663010a 0x12043988a4f0ee5 0x10340bd813d05aa) (w 0xb54439801f02f2 0x20b400f4191803e 0xe7c195819c8d0b 0xd5c09e86878746))))) (q (q (q (q (w 0x20b616a87309037 0x113240dc1051036 0x10461ab813d0822 0x41420887451035) (w 0x7c0c886850b42 0x6460bc8481081a 0x5ec16a810110e5 0x7c0bc81910276)) (q (w 0xc541cc4179881a 0x10461aa85128323 0x22922d0ca1b0825 0x7a0e5c1d30396) (w 0xf920b8c17902e2 0x206e480849b000a 0x5e241bc33d0739 0x1dda420c01f02e6))) (q (q (w 0xf34205877b051e 0x5e40b982d502e2 0xf3623e8541003e 0x16d417282eb0989) (w 0x2cc00a80790b9a 0x9e413a81a3007a 0x19740e88231046a 0xb8c30685f30c06)) (q (w 0x57c1e6808d070e 0x23600f817902fa 0x294436e83570d0d 0x1ba4375828f07c2) (w 0x17364fd8686879b 0x1efa301c8910fa1 0xf3430185cd083a 0x23414082890516)))) (q (q (q (w 0x5c40bc801f02e6 0x17b42db408d88fa 0xf841ab872c879b 0x21041478a510d0e) (w 0x11f404687650ec2 0x23600f817105ae 0xcba2e6c5c70461 0x128417d86590352)) (q (w 0xf841aa834906ae 0x2944147868707ba 0x12cc4f087c48c07 0x5cc301465d8962) (w 0x7c0b881790cba 0xd642504173811a 0x4141cc81010c82 0x1a6c18a801f05ae))) (q (q (w 0xd66046817311ce 0xe841ac884d1259 0x5cc47383150d36 0x24b2046c08d0cba) (w 0x5ce18a869b03e6 0x7ce1f7840b1055 0xd6617584a91149 0x7ce3a281f3051d)) (q (w 0x12cc25a854f0f99 0x180e209828f072e 0x1f341e0823d0aa1 0x6f40e084b3096a) (w 0xc5c52883a10c83 0x180e301844c862f 0xd5c1cf86410d0d 0xc5c30183e103e6)))))) (q (q (q (q (q (w 0x5c4046840d1082 0x94267408d8cc6 0xcdc17d41718046 0x7c0ba808c83e7) (w 0xfc41f1401f82f2 0xe942a3408d8896 0x236046844c82eb 0x237a0bcc3a513fd)) (q (w 0x7c34243178622 0x103627384c8803f 0xc82301c89313bd 0x13c42a74321865a) (w 0x14341ba85128c83 0x1ac03b86ba8cc7 0x1c5c03486c48d0b 0x1dc2ef46858d0a))) (q (q (w 0x1ba607584048dbb 0xe42375c52b0a19 0x1c3984745875a 0x2106006877b0016) (w 0x192221fc43f120d 0x3438f80070016 0xff42bd48478e3e 0x2282426c5a90b4a)) (q (w 0x217e2a8855506f6 0xc72404c8090b09 0x23a42bd432f865e 0x21ce297850c90c3) (w 0x1e7a2bcc8610af1 0x1bf2430c3af076e 0x149c2a8487988ae 0x220601285a090f7)))) (q (q (q (w 0x1d9a31ec63d1451 0xdfc29d4883893e 0x221e28b87228a77 0x14ee2d2853b0b4d) (w 0x26041bc886b08f1 0x4dc225488987fa 0x225e16685a49117 0xf261e482f10795)) (q (w 0x7921e5c2f7078d 0x20432448a18606 0xeb424b48a580fa 0x231e2698544916f) (w 0x1324263832b111d 0x8ec42344f589ea 0x25c446648c98472 0x22242d448cf8a4e))) (q (q (w 0x139c2a848898b4a 0x236e00f881891a3 0x115c48d48df874a 0x15d416185a491c7) (w 0x10b41fb847891cf 0x260438d86f7028a 0x1c7c2aa84f110d6 0x11e647389c506fe)) (q (w 0x1252474c71f11ed 0xa0436d81931422 0x1c7c00f858d134a 0x11e42a5844f0aea) (w 0x2714473837f11d2 0x23dc2798a1288f3 0x167c2a748e98e3e 0x1c7c47b88e90b1a))))) (q (q (q (q (w 0x64c49c459f89e6 0x14cc4d286db0512 0x23a6388801f0e3e 0x185442889990931) (w 0x1bdc0c782e1003e 0x23a42d482b10592 0x211c2cf84f305a6 0x149c2d2447988f2)) (q (w 0x11e623c87128b3f 0x1122474c3c505f5 0x115438d48f38272 0x240e1aa839e91f3) (w 0x207e24f881f0b59 0x1c6219ac33509f5 0xfe430144fb81fe 0x217a301c85f0b1a))) (q (q (w 0xbe4212485f89e6 0xbfc19f490785ea 0x1c4a17fc4ab05ca 0x2456169833f85ae) (w 0x25160c481950d75 0x1d724b8c37114b1 0x15dc17d498b80ee 0x169c1bd88fe9333)) (q (w 0x23fe19988f71112 0x267e07880f50e59 0x229221fc0c7087d 0x3dc4cf48a58106) (w 0x33e16080ce81ef 0x190235ac00d0d69 0x1234374499f877a 0x273e2428a288dd3)))) (q (q (q (w 0x26fa244c48912dd 0x121c4d0447f88fe 0x268624689b492df 0x156a4dac333145d) (w 0x120c41c448d891a 0xd660d383588907 0x217a2adc4870d65 0xc0c17f46b38372)) (q (w 0x217e0e189a485ff 0x72a4b4c4ad12d1 0x11f431d41cb8342 0x26fe2428a2c8c77) (w 0x22da3a2c4810e89 0x121c48e48b78902 0x24462368910890f 0x1106029844106c5))) (q (q (w 0x25da420c77b1081 0x113c224491d8042 0x215e10b885692ef 0x13024ecc4d30ed5) (w 0xd5434349df893e 0x27e618184c293d7 0x27ee25984b50aa1 0x284e3d183030fb9)) (q (w 0x287e3ee84d30fd1 0x143428580550411 0x26464c884e29453 0x14fa134c2690b19) (w 0x1f82516c50d0cc6 0x1a7a517c7d709a6 0x1f44003800b001a 0xcbe19784ce8d3f))))))))) (q (q (q (q (q (q (q (q (w 0x141251cc5690f65 0xcec01a4a498682 0xcee27d86da806b 0x277227dc3d50abd) (w 0x6ba4eec5350af2 0x12c4003800b001a 0x296600681a8949f 0x160a304c5e30c11)) (q (w 0x4e42254a6789a6 0x129421f85a694d3 0x104c19688f4887f 0x2134513857a894b) (w 0xcf422648f58a76 0x25de1e78976944f 0x1c5a352c6a50d55 0x248c2d346ab8606))) (q (q (w 0x2c00386a09247 0x6aa350c7c9001a 0x1cda3e4c00d000e 0x1e64006800b000e) (w 0x1e6c0e8875c8e6f 0x29b627389ac8f33 0x29c607580db0dcd 0x5740ac804900c1)) (q (w 0x1c4c06e87748093 0x3743af40618dc2 0x1962538ca710dbe 0x1f14005800d000e) (w 0x17362e685e68f8b 0x29ce3b681d10fb5 0x204a53ac3c10aa9 0x9e2409c8b700ee)))) (q (q (q (w 0xf412048b781d6 0x21ca53bc2350462 0x60416f4873840a 0xa2c49c4a798512) (w 0x29f6181839294f7 0x2a611682270151 0x148253fc0690e31 0x117431145218cee)) (q (w 0x1d4e15a87528cef 0x1892540c03d0401 0x8d2541c46108ba 0x19da540c2311502) (w 0xa142de446188c2 0x4c44274285851a 0x19de09c8966851b 0x17724b3c3cf0abd))) (q (q (w 0xe82542c2c70586 0x20444a4a8780ca 0x27fe03289fe912b 0x2972544c66f0a01) (w 0xd544a14a8b86aa 0x1f41ab839e951b 0x2a46273858c951f 0x143a2f0c5e10ce9)) (q (w 0x1b9a33ac529069e 0x16ba549c289134a 0x13ac43d4a9581ce 0xfae1f5857090f7) (w 0x13922b8c3f90b4d 0x139626084c5064e 0x256254bc7f91349 0xbea54cc5290786))))) (q (q (q (q (w 0x2a6e2a9889306fe 0x9ea454c7ff1151 0x2a5254ec23702ce 0x185c16e4a9581c2) (w 0x22d254fc01f0bce 0xfac2b24aa18ae6 0x1a4c0e283eb8ac2 0x18762db85bd0c3a)) (q (w 0x1a4e039806d0b71 0x151c2a2832909c5 0x149c2a944e3842e 0x2a9653887189547) (w 0x1a1a54dc3f71535 0x14628988bf00a2 0x22fe10d82270a1d 0x154c2aa85371371))) (q (q (w 0x23a61e188e88a6f 0x8e42ee45378a6e 0x7c35449b98476 0x2aa624f8564954f) (w 0x2a9a470c3c511c1 0xccc4444aab8562 0x2abe19684cc955b 0x260a29dc5750a75)) (q (w 0x19b4282498391c2 0x1392558c49f1276 0x140a559c5bd0cd2 0x26f43a749ff93fe) (w 0x180c2a84ab58942 0x2ade14586fa8c07 0x29d255cc2fd0999 0x174c0944a7589d6)))) (q (q (q (w 0xba420441298b6a 0xbf41ce4abb85ca 0xafe30482be957b 0x2342304c3031171) (w 0x1b4a55fc22b0446 0x218643086c5075a 0x1552560c0730b35 0x2b0e1e084f30476)) (q (w 0x1b7a4c5c98b0e21 0x2ae2525c8b31496 0x1cf40944ab9838e 0x29c406f86da8e7b) (w 0x1dc0b64ac587fe 0x1f2600587c8958f 0x15224f4c9e90a15 0x744434482f905e))) (q (q (w 0x2b260f589ac90d3 0x1012565c2fd137d 0x246c4a5863f0862 0xc0c40f44319072) (w 0xa2c3604acd83a2 0x14241c74acf8daa 0x8ec43d438f80aa 0x1b5c22a86c88a13)) (q (w 0x2b461bc83c68d93 0x189247cc8f90e51 0x1602569c46308be 0x1be256ac4af0956) (w 0x1be639387110516 0x2b5e3d280eb0ec1 0x79e2d781e70b6d 0x26941dd805f0149)))))) (q (q (q (q (q (w 0xa3609a828c95b3 0x2a0a56dc05d02b5 0x140a14add8ea6 0xb3456d4adf8006) (w 0x2b86068811895b7 0x2b8e06882cb02b1 0x29253ac23b14e9 0x174c0934ae580b2)) (q (w 0x65435c41278b6a 0x7444fc45d3831e 0x161e145858693f3 0x2b9e3ce85170f3d) (w 0x1772574c8f702ad 0x2adc3854aeb8582 0x1d7414587a0956f 0x10a4145869e95db))) (q (q (w 0xa8c277858c95df 0xb34165884095e3 0x2bd6069815c95e7 0x19e257bc52912b1) (w 0x2be60058007001a 0x8a6168822902ad 0xe7257dc2270145 0xf4430d4afd80ca)) (q (w 0x269445a8af695ff 0x58421b4af7883e 0x1f220b0c3d5139e 0x277a21bc1f50436) (w 0x61c35c4b0183a2 0x1a3435d46b982fe 0x64c378468d8d72 0x6240c986da8d73)))) (q (q (q (w 0x10c606e84309607 0x1e8a57cc7cd15f1 0xd542a14ae795ce 0x2c1e2938a28960b) (w 0x209a584c2f70855 0x2c2e25c83150cba 0x2962586c4b3098d 0x227252cc00b000e)) (q (w 0xcb4215489d8b92 0x134c44e442b8826 0x2c4618a882a961f 0x1d2243cc8790eed) (w 0xc5442c855306ea 0x20be269882e9627 0x144a46bc49f11ad 0x25844ce41ab8356))) (q (q (w 0x110258ac2f7069e 0x7e401a444186e6 0x7e61368ac4806b 0x29f2562c2c915e5) (w 0x120449b4a7d8916 0x26462558990926f 0x17824eec1bf13b9 0x1e2439e45e1895a)) (q (w 0x120624088128e7b 0x14da0d8c1b109c5 0x123c36e44e38382 0x14de23e863c891f) (w 0x582245c48b1599 0x27ec3014161890a 0x180e4818a18890b 0x2a6a23ec47d11c5))))) (q (q (q (q (w 0x8e4271463d93f6 0x19560c7865489c7 0x11f236ec61f1629 0xbcc1e5481382fe) (w 0xb944df87868797 0x286611087c891c7 0x21ac2d3897b1331 0x86c1064a9b8386)) (q (w 0x1aae3558720959b 0x17f255dcabb0f0d 0x1fd437e45fd8002 0x18ac1844af38f0a) (w 0x27564ea88c6962b 0x1b820c3c187121d 0x1d4c3544b178326 0x9fa58cc91b1506))) (q (q (w 0x4dc4f84b1b8502 0x1c1440987b8963b 0x216c17d4b1f8e42 0x194c2a44b21861a) (w 0x2c8e03e8a068ca7 0xa5414884ad10ad 0x231c1d887ed0fde 0x19ec421865f05c6)) (q (w 0x172435786a90c1a 0x15ac41047ed89a6 0x15ae41783b30fda 0x1fb6066819b0231) (w 0x15ae169856b0ef9 0xb4c2b58189067d 0x15ae2028774867f 0xcfe19f82d30f01)))) (q (q (q (w 0xcee06b894b0675 0x1bda3f7c19b02a9 0x1c5a421c18f0312 0x11c422448578312) (w 0x2c9e0c48720964b 0x4c4594c1890c91 0xb4c3c14b2b9086 0x69c2b24b2d867e)) (q (w 0xc0431285bb034a 0x273c4df80e901c6 0x1544f94b2f87aa 0x27ce1ea8aa880ab) (w 0x160414a84d91631 0x1abc3ff85691232 0x25bc59787169553 0xbf43a4877d1633))) (q (q (w 0x1e1416b897b137e 0x113c2288453074a 0x246c40c88e315aa 0x18fc01b8775127a) (w 0x1abc34587ff1072 0x1e12597cb2d05a6 0x24ac3704b31927a 0x2cce2e4860d01fe)) (q (w 0x24ac43188050dc1 0x113c2e4860d12f6 0x2cbc5968b311236 0x272c5834b2f85a6) (w 0x26fc58c8a13163e 0x238c56a82d713ea 0x113c2288453074a 0x206431f87ff0d16))))))) (q (q (q (q (q (q (w 0x20e4357893d1236 0x238e3ba84a3006e 0x2ccc18fca1b063d 0x2440c83a513ea) (w 0xb4c59788e30946 0x1ccc17d48e3965a 0x1e1449586e10836 0xc9451847338ef6)) (q (w 0xf544df8565132e 0x1abc34588390c7e 0x1b8420b87329397 0xe944e5892b0eea) (w 0x126449e845108a6 0x192c306826d092a 0x2bc3b887790b92 0x1cc43be877f093e))) (q (q (w 0xa041714733965a 0xb4c47187329397 0x231410e89dc8e67 0x128c59888e3960e) (w 0x1ddc596873305a6 0x1834465473385a6 0x87458348cb8b92 0x182c55449f5918a)) (q (w 0x67e3138659033e 0xf8c17982f909f1 0x7ca27cc819074a 0xf743a581f38966) (w 0x1ccc004835109f2 0x13e640c83a5165a 0x182e2b181a51551 0x100c172877d0f0a)))) (q (q (q (w 0x1a2c41c863f0eea 0x172434b8ad50d5e 0x67e0cf873e8c4f 0xf3c27c862707c2) (w 0x246c22784490896 0x1df227cc73305a6 0x100c50982e50c16 0x112422583cf06aa)) (q (w 0x18fc345844f15aa 0x20e4357891b0d2e 0x67a172c7750b92 0x112422583e106b6) (w 0xb4c27c82e51362 0x235c377419f8e66 0x3fc2b542e58dda 0x223c0ef40ff81ae))) (q (q (w 0x13e61308a5a83bf 0x77c13f80c9049e 0xa0414b82e501fe 0xe9422488cb079e) (w 0x1ccc48d8819089e 0x1abc34588390c7e 0x128c471893b0cda 0x3fe1698b2d033e)) (q (w 0x1f020cfc8b50735 0x2b543c487b91552 0x1cbc2e486971662 0x119435242e585a6) (w 0x50434a873f0576 0x2bca2b5c139027e 0x4cc579460b826e 0xb942b5860b0e62))))) (q (q (q (q (w 0x77c13f42e581fe 0x25742d3456b8502 0x1cc4029844511ba 0x1ccc07f891b089e) (w 0x232a305c2d305ca 0xe9406080c50ad6 0x182c48d8819089e 0x15ae1728b2d01fe)) (q (w 0x182e029804b0b61 0x232c495833b1635 0x23c416b81ad0352 0x172430683ff0236) (w 0xcec14b88ca835b 0xac421f827e8677 0x77c46586a90502 0x24941ff811b0676))) (q (q (w 0x6b64bd82d7035a 0xfe42d38263059d 0x77c29a842b04fe 0x31c0998987100a) (w 0x218c0d680c50182 0x206422783a512f6 0x15ac16980ff1236 0x238c59682e50e66)) (q (w 0x2cb425182e505a6 0x6540c986b68183 0x1c842ad8716818b 0x62438940c78e36) (w 0x30416b82d301ff 0x210c09a8b2a8183 0x77e0c78694835b 0xb3e09b81331651)))) (q (q (q (w 0xe82172c1890e3d 0xf5c57f433b8782 0x156e1e08a8e887f 0x26722b5c0051101) (w 0x153a313c2f706ea 0x268a32cc4b3096a 0x2c34413469587de 0x1ade0428a068d53)) (q (w 0x2a92377c3e111b1 0xdcc3a141f983f2 0x914422471f90b2 0x216042817a8e67) (w 0x1dd239fc00306c5 0x4f44ca481985aa 0x6f41528890904f 0x139c4e042a58386))) (q (q (w 0x218e32c8a0e908b 0x139c26481eb0d65 0x1f3417d46b394da 0x235e05f80d49103) (w 0x142a46ec3191179 0x121c391495d86f6 0x1b124cac71b0e2e 0x62438d46c5832a)) (q (w 0x27060c487229363 0x246a503cab90469 0x17d411b491b803e 0x1afa2fac01f03a2) (w 0xdcc45f86bf86f2 0x221e4438724917f 0x283e3ca83ad0f79 0x27f24c7c527131d)))))) (q (q (q (q (q (w 0xeb439249fd85e2 0x292c1714a138e2e 0x1b3c0e886c09463 0xd041d687de94b7) (w 0x2a3e00f83950726 0x2a963ec81d10ed5 0x1c9a384c18f0e11 0x6243884aa98312)) (q (w 0x190e00f86429573 0x21bc293888911f9 0x202600f880895ab 0x5b20b4c01f02d1) (w 0x7c201416d803e 0x126600f84988807 0x5aa24ac01f0929 0x7c0b7416b803e))) (q (q (w 0x20fe00f883e82df 0x10d221cc01f0871 0x7c24b4435803e 0x124e00f8492892f) (w 0x1022203c01f080d 0x7c2024409803e 0x10ee00f843a880b 0xe4a1c8c01f0721)) (q (w 0x7c1ca4393803e 0x177e00f85de872b 0x21fa41dc01f1075 0x7c3fa487f803e) (w 0x214e00f88528feb 0x2462487c01f121d 0x7c30c4919803e 0x172600f85c88c33)))) (q (q (q (w 0x179a40ac01f1029 0x7c35745e7803e 0x24ee00f893a8d5f 0x16b241cc01f1071) (w 0x7c4a545ad803e 0xd9e00f83669297 0x207a185c01f0615 0x7c4cb481f803e)) (q (w 0x202e00f880a932f 0x208240bc01f102d 0x7c3564821803e 0x1a9600f86a48d5b) (w 0x1c3a53dc01f14f5 0x7c558470f803e 0x173600f85cc9563 0x21a237cc01f0df1))) (q (q (w 0x7c32a4869803e 0x10c600f84308cab 0x2272579c01f161d 0x7c55d489d803e) (w 0x194e00f86529577 0x3022dfc01f0b7d 0x7c49c40c1803e 0xcfe00f833e9273)) (q (w 0x20ba4d3c01f134d 0x7c563482f803e 0x61e00f8186958f 0x20ea00fc01f1195) (w 0x18fc203483b83a2 0x29c40fc87109197 0x219e433840883f3 0x1eaa35fc6bf05f5))))) (q (q (q (q (w 0x20ee38c875f1076 0x216253fca7f0d8d 0xeec4dd4aff8692 0x842b543bb90b2) (w 0x2c3602c81568ad7 0x151a587c07d0741 0x192c33d849706de 0x114c24b4b198762)) (q (w 0xdfc0ae4b1b874e 0x109417d81110706 0xfa405c861a8223 0x85400981e68c37) (w 0x2440b580b10072 0x964034816d011e 0x6c0f182408027 0x8d411980b10082))) (q (q (w 0x20cc2e3816d02d6 0x1042dd403984b2 0x8d411980b10036 0x175c2f98ac702d6) (w 0x89c198401b80ee 0x14ac468408f92b2 0x79e0f489908123 0x185c171803905c1)) (q (w 0x34c47480a48073 0x2144249410d821a 0x23dc05642159072 0x14ae0a980a48483) (w 0x179a2f9c09f02b9 0x2b920b7c16f1066 0x44c056499180fa 0x55a563c05f02ae)))) (q (q (q (w 0x352572c059025a 0x15ee135857b0842 0xb8258fc52d0a1d 0xd2c58f4b2b8576) (w 0xccc1968912963f 0x190e1ea8642965b 0x10ea597c63f137d 0x11e43934b3387aa)) (q (w 0x2cde24f87e0966b 0x254a59cc37306bd 0x267c45a82fb12b2 0x2cee032883692a7) (w 0x26ec190873f13c5 0xf54204473f8e92 0x22e045817a8e93 0x2cf62a7898d1111))) (q (q (w 0x2722385c1210e15 0x1a40b549c98a6a 0x1df44348758967f 0x2d0e1b989429683) (w 0x192a5a2c86b0b4d 0x17243064b478b92 0x12dc55042df85be 0x2d2629388889543)) (q (w 0x250628583711281 0x231445f821d0b51 0x60408148bf8a6a 0xcac263410381b6) (w 0x170c2d64181929e 0xc0618084be8657 0x188425fc3d50615 0x2d2e31f8408929f)))))))) (q (q (q (q (q (q (q (w 0x1c622f4c5e91275 0x29fc0b54b4d85aa 0x2d343ba4b4f8e32 0xa725a9c18916a3) (w 0x125214ec02f01f6 0x35c4a54b5588aa 0x46c40c871916a6 0x192c5a98b5496af)) (q (w 0x4e43d285d716b3 0xae41704b5b8eea 0x21b42dc825b0366 0x195c326803f0c2e) (w 0x18145aa8455125e 0x5ac0b480e116b2 0x1e1c39c87a716b6 0x46c40c871916a6))) (q (q (w 0xa340f0875f0022 0x96e3ba81390f4a 0xcb44c085710845 0x2d3e5a98b4e8ae3) (w 0x5ac03285710055 0x46c38c8b530f52 0xa3401788190556 0x1ff415181ed0eea)) (q (w 0x1ecc5ab8b530502 0x26e4056457184b6 0x25241d287fd8f5e 0x1c640408793101a) (w 0x243c3d74b5b9032 0x2d4c3d489a50a66 0x1ec42fc8584921f 0x2d6c363890f921e)))) (q (q (q (w 0x175c3ff85c30c96 0x1940b585d90bb6 0x6ec08d871916a6 0x14542d385670296) (w 0x15c408c814f0b52 0x1ecc146802f16ae 0x1dd440c82ab04b6 0x192c34b890e8bb7)) (q (w 0x243c2eb8b4e921f 0x159c2d4811b0d8e 0x15c408c814f0b4e 0xaac146802f16ae) (w 0x1dd412d87b31032 0x243c44d80a4921f 0x52c0a785a90bb6 0x1ecc2b8811901a6))) (q (q (w 0x1ea40178b5704b6 0xbe3ba82ab051a 0x3440a58afb0bb9 0x162c13282a684b7) (w 0x14e43f880ac84cb 0x3440a585dd044e 0x17e434c42a78f52 0x5a421085d90f62)) (q (w 0xa9c08c80d70222 0x1ea42b383f904ca 0x1fea088c11b16a6 0x12544d286570bf2) (w 0x4442d3844f08ea 0xa340168b530f52 0x96c4e581188223 0x5a430b806501ae))))) (q (q (q (q (w 0x2d542eb865702d6 0x2d4c08887b316b2 0x4e43d2811b0e32 0xb401788190556) (w 0x2d52088c775051a 0x169430a87b310a2 0x2d4c140826505c6 0x1ecc0a985a884b7)) (q (w 0x175c1d28b59014a 0x35c0108169100e 0x1e9408d871916a6 0xb440c82ab0272) (w 0x54e0888775051a 0xa9e54a82870b6d 0x24bc30b803f05c6 0x195c15a816b02d2))) (q (q (w 0x2d5442985d70c0a 0x83c3d9845516b2 0x3440a785dd0b52 0x1e9c12d81530232) (w 0x1c645a987870e72 0xaac09c87a50236 0xb4017875f1032 0xbe0888775051a)) (q (w 0xba088c2c515d5 0x6c312414f8336 0xb8c2c2860d07da 0x2b1c4d287b10bf2) (w 0xe9c22787af1372 0x12541d283a9075a 0xe432b869d0932 0x1ea43c387390f4e)))) (q (q (q (w 0x53c0dd819b16a6 0x54e27585548037 0x194040801b0f25 0x17c1e180ac84b7) (w 0xe9e5a989388557 0x1ea402f89a50bf2 0xac430b82e08a73 0x23dc406815b0cae)) (q (w 0x1ea429c80ad074a 0x53c018819b16a6 0x3340ab45398e32 0x264422781b50ae3) (w 0x6c32b8793092a 0x14e404a809d0072 0x1ce43d3806504b6 0xc40cd8b530f0e))) (q (q (w 0x24e200dc719029e 0x17c4d280958bf2 0x1ea424c83a5014a 0x6c018819b16a6) (w 0x17e456c8792813b 0x185c01c82e300ee 0x1ce43d3809d0cae 0x66c5a987a90f0e)) (q (w 0x206400d87190062 0x27647b80a48037 0x15c1b982fb0066 0x34c066884f0406) (w 0x1ea402e815502b6 0xbc3ba801b0222 0x284424a41b58336 0x25229cc44f04b7)))))) (q (q (q (q (q (w 0x5641c08b5310be 0xbc2ee80d102aa 0x1dd400d81110336 0x17e429c4095836a) (w 0xe0402e85dd10be 0x4445a9815902aa 0x66c01787750036 0x1ebc2408792836b)) (q (w 0x294086844f1062 0x3442ee805d02b6 0x1ea406b81b501a6 0x44440c871916a6) (w 0x66c01787750036 0x56a086c095005a 0x3442ee805d013a 0x14e204ec19b0f52))) (q (q (w 0x2740ac81190502 0x2d4c04a802d021a 0xbc3ba801b0222 0x113c24a402f8336) (w 0x175c066864b02b2 0x840b6828d0212 0x1c640cd8b5301ae 0x1dd400d81111032)) (q (w 0x96a010c02f00ca 0x113c04981190502 0x66c5a9815902aa 0xbc3ba801b0222) (w 0xeb43fe40218042 0x2d4c40b4093874a 0x125c01c8656812b 0xb404087930126)))) (q (q (q (w 0x2d4c3c387390f4e 0xcc35f409d80ca 0xeb404987af0132 0x213c03e8793012a) (w 0x1740ad844f013a 0x34c06680d10bba 0x1c64017814f0042 0x66c00d81111032)) (q (w 0x9a200dc7750f52 0x6c373402184c6 0x24e33785ac805f 0x25628b85c9127d) (w 0x24e415b82b3054d 0x48404ccaa71296 0x276373801b0e02 0x229a084c7a9152d))) (q (q (w 0x1eb42e68099023a 0x1e1c39c87a70212 0x74408186e716a6 0xe9c2fc82870506) (w 0x40c373801b0e02 0x29fc032875f03a2 0x1dc3c9807300da 0x9ea04cc8190e32)) (q (w 0x47c54a4103848e 0x1ce438c883b02d6 0xb543af8b530f0e 0x6c38082b70b6e) (w 0xa0c2fb86e70b8a 0x8d443a8289050e 0x1ce43d387750c26 0x1d7c0e884b916a6))))) (q (q (q (q (w 0xedc009401b8132 0x1e9c38c861310ea 0x173c5a987870e72 0x1b1c11a85f70b8a) (w 0x2643af81d10036 0xba009c77505aa 0x1fd449c87010512 0x299200dc75f16a6)) (q (w 0x20c41cf83a10692 0x24e4144809c805f 0x2d4c3c387390f4e 0x26640c87190ebe) (w 0xbdc17989e50e9d 0x29ec3d8409d88d2 0x1e94017809d0213 0x1dc03687930132))) (q (q (w 0x1ea43af8b5300ca 0x1c6400987ab0a82 0x4e00d87b31032 0x1b9c0fc828910fd) (w 0x26638c875f16a6 0x4c04ec0390bcd 0x2d4c3c387390f4e 0x932009c8190e32)) (q (w 0x29fc04e40c98192 0x1e9c40c87190026 0x4e5a987870e72 0x14ea04ec3ad0931) (w 0x1724411410d837e 0x1392088c57f0bf2 0xe5c1e5411f84de 0x26e449084cd05f6)))) (q (q (q (w 0x13ac43d81eb1096 0xdcc16182c70bba 0x149c3d488cd0b4a 0x6d61b888a2829f) (w 0x2224474823d131d 0x12843d481b483f3 0x96e2688802836b 0x25642a787b10bf2)) (q (w 0x143c0a78567036a 0x149c3ba84a316a6 0x53e00987af0942 0x7e40dac25b0a9d) (w 0x17742ba87b10bf2 0xff42b387a916a6 0x1ebc29385a50b52 0x2cf426641f98026))) (q (q (w 0x7e4275887b03d6 0x1ebc29387a90552 0x96e3ba82050026 0x13ac42585271559) (w 0x7e2131c4a10946 0x7e63ba85dd0586 0x128c250825b029d 0x96e51e8a90829f)) (q (w 0x202a134c28b05bd 0x28e43af828b16a6 0x29ea146c3a5029e 0x24e2153c75f16a6) (w 0x1ec412d82b38502 0x4c3d78b53054e 0x26212dc14f0946 0x121415082d514fe))))))) (q (q (q (q (q (q (w 0x128c00987af09ce 0x6ec11e814f0eea 0x184204cc25b037e 0xa3446085551152) (w 0x2643d885f91472 0x1ebc3af8b53047a 0x6fc0dd814f0026 0x6c3d9409984b6)) (q (w 0x236a04cc099029e 0x19da0a7c3a516a6 0x7d40fc425b9352 0x2314551884b040a) (w 0x26400987af0eea 0xa3651c811083f3 0x1b1c035803916a1 0x1ce43d382a18036))) (q (q (w 0x7e43d98b530f0e 0x7e60a787930bce 0x2714473837f1349 0x1eac43b84c8854f) (w 0x1ac11a8869038e 0x1b9c15389b90d8e 0x29ec49c87b10512 0x171c3d787a916a6)) (q (w 0x156427f42a78bce 0x1e942278341090e 0xb0c2bb8a9b0b4e 0x1ec42ee82fb0222) (w 0x1eac43b815309d2 0x145429985351602 0xa9c2aa855309a2 0x1ebc3d4875f0eea)))) (q (q (q (w 0x1eb40a780990026 0x7e42d6866f0cc2 0xa843d941118f26 0x1e9c3c985e70222) (w 0x4465a987870e72 0x6ec2be8a9113c5 0x6c3d88281047a 0x1d7c5a98a7b1272)) (q (w 0x15542a782270222 0x1ecc0a780130f5e 0x1ebc3a58a0905ee 0x6e27e814f0026) (w 0x132c0fcca230741 0x24e454987b08543 0x2d4c00d853314f6 0x1ebc2a787a90ebe))) (q (q (w 0x24e200dc14f0026 0x1ea43af8b531526 0x1ebc0888099136e 0x42400d87ad0026) (w 0x169200dc75f16a6 0x6d42b38a39150a 0x204c5a6409996a6 0x1e942d389810e02)) (q (w 0x17741618a9b0aee 0x26414687a90a6a 0x13440a787750bf2 0x139c3d884e909d6) (w 0x42600987af0036 0x17e404c85330519 0x139c3d8810905f6 0x1ea43ba84eb09d2))))) (q (q (q (q (w 0x13440a780130f5e 0x197c35740138036 0x1d7c54388688133 0xa3604183a08213) (w 0x198426182fd0211 0x6c26881110b5a 0x4c3d5875f03a2 0x18344954013829e)) (q (w 0x42623288168037 0xc0c088c8cb1071 0xa9e2b486ac829f 0xe7c1d0832d1409) (w 0x24e04985048703 0x26fc2038ad70e35 0xe9e1458782872f 0x14321fec52912a5))) (q (q (w 0x233210ec5a9043a 0xef445a886b13de 0x1461aa8050877b 0x1fca240c3710c8d) (w 0xbc440244c386aa 0x13a609881548997 0x17ca0a4c1490a55 0x15cc48244eb8142)) (q (w 0x14b44d2452b8b1a 0x23dc31e453991ce 0x15661d6870e8a77 0x219448d89770809) (w 0xc0c3a4458b8d5e 0x29c10f820c8b9f 0xd4e1a9850e843f 0x210c4a281351619)))) (q (q (q (w 0x1dc39045d982fa 0x224414f89068bb7 0x79e19481e68bbb 0x2a441fc88930849) (w 0x17ce001860a884b 0x17de1d183710741 0x279a2fcc3cf0805 0x15cc5a2460b88da)) (q (w 0xf74031461185e6 0xc0c2fc406385e6 0xc5e04083168bf3 0x210a309c4b51431) (w 0x8143754615964a 0x18f6236897a8c4b 0x2b922bdc3fb0af5 0xbe43084647832e))) (q (q (w 0x189e1bf86268c23 0x18a29dc9fb0a75 0x196447e406385f2 0x19de437888885f3) (w 0x14e234cc9330db9 0x60c21845398386 0x1a7629985a88863 0xe5a30dc2e90c35)) (q (w 0xba421f439787fe 0x98e2588262887f 0x132a060c57f0181 0xec24642f585ea) (w 0xa2c38841298252 0x132e25584c08963 0x1afe0c881711621 0x1b1e3f98a25073d)))))) (q (q (q (q (q (w 0x6721aec37106b9 0x153a0cec04b009e 0x14a44a08553086e 0x8a40ac43718cc6) (w 0x1b8414b87828453 0x10de47c8816852f 0x1b760be815b1085 0x1d62373c4b10e4d)) (q (w 0xa2c3f243a7874e 0x299c39346eb8ed6 0xdc44b247018e42 0x1ce64d387e48e1f) (w 0x1fb23a4c5c502d5 0x1dc3cf474b81e6 0x3cc065475f8e4a 0x1bf415d87848197))) (q (q (w 0x1e4e181840281e7 0xc2e18586210cc9 0x142e28586130a25 0x25123d2c3571639) (w 0x3ac39047a985ae 0x264c28747ab8ece 0xfdc47b8a3a8f5b 0x1d9c06f86ec8f63)) (q (w 0x2a0a3d9c793080a 0x1fc624a84990752 0x1a764c0869d05f5 0x13a204ac5690129) (w 0x139c3d844e9819a 0x29f431985488ff7 0x88c4ee463389a6 0x1da446087e08ffb)))) (q (q (q (w 0x1b4c0c280389007 0x6163a687cb0f1a 0x8fe11280a5047d 0x1b5239cc7390f41) (w 0x78c260478d832a 0x14bc10e41e383d2 0x23441bd8330843b 0xff617b83fc900f)) (q (w 0x1b621b8c61f06e1 0x1df20c9c193031e 0x1da236cc77f093e 0x18f4451480b9106) (w 0x279459682fa901b 0x208e31b83949033 0x20ee293897d12c9 0x103446881eb14d9))) (q (q (w 0x213e2698b0083d7 0x212a429c33d11c9 0xa0448c48759692 0x1fc07a817a90ef) (w 0x21ee2688a0081eb 0xe2195c32b0a91 0x2b3410f487f80d2 0x1f7415d8704843f)) (q (w 0x1ed427d87a68577 0x1c0227dc4af0952 0x1a43924701915e 0x20bc59347a78da6) (w 0x220e0c487248f6b 0x27e050809f02a9 0x97c27c8a331349 0x2244002824f04c2))))) (q (q (q (q (w 0x222659887768143 0x222244dc87f0bcd 0xee44a183770dba 0xbc4250895109ee) (w 0x250a27bc2d315be 0x163427b834b12e2 0x6fc130825f0412 0x1412789e70376)) (q (w 0x9fc050800305ae 0x2694169829f01f6 0x2d0a050c29f1122 0x224405089a506f2) (w 0x17744d240a1853e 0x28401480230bee 0x101c06e89148053 0x204050c3a105fa))) (q (q (w 0x236c41f83a50d86 0xa43ba87810dc2 0xb4c41c88510c7e 0xe9431f80a081bb) (w 0x5b403288db0906 0x1dd437080610e26 0x2c0a050c02905a6 0x1714050424f85ae)) (q (w 0xb5c0148b031072 0x26ec1a48a1a8143 0x28408389011286 0x2842050c0050cb2) (w 0x224412784990502 0xee41d289bb083a 0x237c05042618142 0x2861308029049e)))) (q (q (q (w 0xbec44083b70d99 0xe944a1881b0692 0x37420c81070936 0x2942130c8db0142) (w 0x37606e8081020e 0x98406e82b31121 0x107401440a18142 0x29aa014c0a1049e)) (q (w 0x20440288310902 0x5f416b82e5005a 0x2b82050c0fb0936 0xfdc27540dd8532) (w 0x88c052883101a6 0x108a130c9db00ba 0xa7401580d30622 0x374130800703ae))) (q (q (w 0x28416b884305ca 0x5f43d48081005a 0xae12780fb0052 0xd3402d805500ad) (w 0x158a02ac07d11e2 0x1ec0bd405b879e 0x293c206407d825a 0x15340fc40a194b2)) (q (w 0x3ee18a89e10ce2 0x644501802714a1 0x17dc17d40278ce2 0x1f60cb807c83af) (w 0x75e18a865d03ad 0x27fa0fcc0511609 0x93e2d685df0cde 0x24e2130c47114d1)))))))))) (q (q (q (q (q (w 0x2d421d427f8526 0x20e432281231296 0xa6619e892e8527 0x16a214ec36d0a45) (w 0xeb4084429f871e 0xd364c78b488623 0x9a21b6c44f003d 0xd3455142698ea6)) (q (w 0xe3e187867c869b 0x5a20fac1f51439 0x127435441298252 0x10ee2b486f2880f) (w 0x275224dc69113d9 0x114c39d44f78562 0xb5458b445188a2 0x37c3b544539606))) (q (q (w 0xbf441b45238de2 0x177656484c88ac7 0xcd232cc4ed155d 0xcd626383a10a9a) (w 0x15222a6c7491071 0x172433d84dd0756 0x197603b854c8757 0x1e02007c195001d)) (q (w 0x1e143bf87730ab2 0x1aa651787de8cfb 0x1ab2366c569132d 0xe4222cc4590a3a) (w 0x66c4464305860a 0x1bce2b485828723 0x26623a4ca4b1271 0x70c2d485a70a66)))) (q (q (q (w 0x16b424f8a888ea7 0x1dfc40f877c8f53 0x2f40a1815a907f 0x220626989de8287) (w 0x79e2a381e70a89 0x1d62446c065113d 0x227e3bf877d1602 0xfaa43cc8791235)) (q (w 0x269c3b948a98d1e 0x5fc39148fd8f02 0x1fd43b747078e0e 0x2416227891a9203) (w 0x241e0bf82d50e21 0x1bea487c6fb120a 0x269c3ae49158fea 0x1dac205839b1243))) (q (q (w 0x14cc1bd837513ae 0x2aac3b289bb0b52 0x24ac23e87609257 0x107436f818b121e) (w 0x1b7c0c589010df6 0xe820c5c6fb083a 0x1d7436083151002 0x11f61d289a7076e)) (q (w 0x18f4402801b0dbd 0x172446d847d0ed6 0x115c3b787610dde 0x1bec3b2891b08ca) (w 0x241c0c5876d121e 0x292c00f401b8df6 0x1bbe3b68765100a 0x2a9c33d856709ed))))) (q (q (q (q (w 0x25ec3b585c91042 0x63c48a876f0dde 0x62c3b6801b0ece 0x6e3ac86fb121e) (w 0x1fd20c5c18f05bd 0x2c2227bc6fb031e 0x242c4ce46ef85e2 0x1a5634a89249203)) (q (w 0x113c1fc8a210b4d 0x13fc150880a920f 0x285c19e832d1126 0x1a54483899d05f6) (w 0x179c2d686170cde 0x27dc28a87690942 0x6c3b28a15130e 0x1bec22b8761089e))) (q (q (w 0x2392150c499074a 0xcf44de86411016 0x279c3b2899d05f6 0x1842196c4a10ed2) (w 0x1834337832d1442 0x279c40c85c90b5a 0x2282196c01b0eca 0x197c4ac87671016)) (q (w 0x1d8c34a86af0c4e 0x15fc3b5801b0026 0x28dc45146118eba 0x188c33386108c83) (w 0x1d8c196875d0752 0x190422f84630eb6 0x12641d2876b0542 0x113c37d84570ec2)))) (q (w 0x2aac2d442a18eca 0x202c19e84ff0a2a 0x1d3c17989bd133a 0x1da44f385410eca) (w 0xcb62d6866f0942 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413281),(9,14362787926),(13,118209715077174),(15,1139531660124422176),(16,136904768463029),(19,69823878815974173573562536),(20,136903090692231),(21,113811735502881),(23,69823878784447326914224270),(26,128103306305670),(28,130869909619354619324129294),(34,12175256455500821782571),(36,544755279439118145865691332752),(40,8670996659618042208395),(42,936862535705043083),(45,1666447868993413170),(48,963872585443115031),(49,1139531116678127770),(62,716158662482206859),(66,7637672709877644050571),(69,510079659085119510680716787846),(70,986405979695562898),(71,1121528813870252205),(72,9187564045425672847533),(73,58830449360938),(74,563016481458970684),(76,359),(78,193521630437408),(79,63173310847859545213141137),(80,75264524642111064458494120),(84,8744693534779314937998),(94,8117414157133615882380),(96,126456119214201),(98,10201727009),(99,8486484171885462085662),(100,116010692018355),(101,64987511238522682488291475),(103,8117409665079062012051),(110,55315034689386229911437448),(121,138550948626493),(122,5903674260600472608903),(123,716156463526002742),(125,72846304045475188767637681),(127,12483543073),(129,1396146123604934675),(132,68724845707293),(134,9335174029561348718773),(136,5839044630),(143,59822521210098784730594229708680224808),(147,163418362162067680691423887366),(148,3189129079498663876464937027514075718432735238),(161,4462669911486872350414054800588938),(164,66800826086393288456257672),(167,56630687948822),(169,1085494517749383337),(176,104584701383993040281280543),(180,1288047087694594070),(181,1288047087694594062),(182,1288047087694561294),(183,17044175241230),(184,127008760782983),(185,8523422700980246069390),(186,202324166189164),(188,113808983597131),(192,8560329705974331482318),(194,15975961310915394265102),(195,193521630044177),(197,4026990621),(198,98416425255046),(200,8523413693780991590534),(201,10470228001),(206,8412701700842337722507),(207,8892357580805170086086),(212,91819019944070),(213,8670987639219748421766),(214,842260002139848737),(215,124804368777350),(216,111234457600773039487164461),(217,14905419600110310195234),(218,72846488431799449416040480),(219,99515601338502),(226,194620672491619),(229,255045873673483131460744527882),(230,13208413748962376736809),(234,10847144912192706764806),(235,69823399137573463825432678),(236,1121523315976364201),(238,100066833784966),(239,702641815480746017),(241,1612345298024603689),(242,7302553858654636807934968194465862),(243,7464223873909382567510261274869794),(245,9187564045975429071030),(249,15638102220),(250,127006882013353),(252,8670996659618042208442),(256,1342130966025822218),(260,102266125508746),(261,128655344107691),(262,128654404575370),(266,753744),(270,1139539913509404845),(271,70729835063185730297741448),(276,623988277582909994478114914452),(287,72543223819644666194804872),(288,68916925971635947659427976),(292,1378131176279400466),(293,102266796671155),(294,100067639189650),(295,515045622238861879591110434838),(301,71032804604059206840443037),(304,1139531115805499549),(305,1139543212111134889),(306,134702591033512),(308,1012672735531866478068896120864),(315,11437508292489815449622),(319,2751725593),(322,123617129618052973334986786),(326,936862535235395729),(327,8412701704141543784598),(329,409868250168680467),(331,136351925338169),(332,1558357079889764378),(333,1139547610493149365),(334,2515288693821595278891962281033762),(335,9335043406478376927403),(336,871586258930315804775322927136),(338,136904567079064),(339,68727597793372),(341,72845344589573134576918664),(345,1515552),(349,1135033560404377661),(351,307039355139001662269479469084),(359,8080385559347973898273),(367,4026990624),(370,15369224225),(375,14794739153262386675778),(378,14430052505),(380,9150670557827942711496),(383,297137346941367964621597106216),(384,13208337187768711700553),(386,454633859402235799525011484646539853447182),(388,12027664488512367419398),(389,109118173252581696601702472),(392,563012081130143773),(395,1085481323139833991),(399,69521278376644494559953030),(400,126458200121478),(405,7584153680),(406,344407132291987137599840442949994082123808),(407,8523413693231168536710),(408,1121528813870252208),(410,614088083290492036487918715022),(413,1085481322938507406),(415,131956831871097),(418,12175256455500821782538),(419,12175328513094859710474),(422,9335137998015148032176),(425,1062978718434410635),(428,29922832695026112912244742),(430,1053962173599563979),(435,1504253408134668358),(438,1139477232419799072),(440,72846451628441024945823924),(448,1026942225035681934),(455,1085494517682487497),(456,542279700448223087761007190156),(457,1504246261309030414),(458,1504245711217672206),(459,12618554831202262114374),(460,1040455772025569414),(467,136351925583929),(469,66528037429321),(477,75264155693711646371954833),(478,76473450479740094760231119),(484,131955422773392),(485,117112015798416),(486,11031603344631304355874),(493,111838108835818465202454612),(501,112443752373287389384572978),(510,75264524660125465249964237),(513,188022327492678),(514,188022327492630),(515,1117024664486985827),(516,1540278906820018198),(518,1121528813870399654),(520,1058470171944542378),(530,75264524642103368145567896),(531,16644751512),(532,819754099772031030),(533,9150553451042148909206),(536,50033617788953),(538,1558296054712647754),(539,9298140884735168348190),(540,1558296054712582170),(541,1116976278861160472),(543,247614305056154502556540813318),(544,128657693171867),(552,14315123812294747291714),(553,1245217),(556,563013732679770189),(560,14942425704639981224002),(563,2515266406971510306941989988876316),(572,9335174030106943537182),(574,571993284627922403825251958816),(575,1585335794150318160),(576,7564079388915934544008),(577,3506207),(578,76171514199765411257778348),(579,481935743771099215),(580,12765709898993713274909),(581,481941790816591927),(582,10551929453568162258958),(583,43432857034774),(585,23623073872),(586,23623073824),(587,193520221159456),(588,23622975520),(589,122115158930204422782484562),(592,1917155),(593,1884387),(594,8412710711340798935190),(600,819742001720664094),(607,103375185313604048674996296),(609,1058466322848489614),(613,1612345298226266150),(624,13282160193960348811304),(625,1121528812594897041),(626,891425031574052344718489354278),(628,56826413324833400894414988),(629,66498631664601462463430801),(634,1085494518957547689),(635,100066028134454),(636,139102986346675),(637,203424282624101),(644,9335137998015349203089),(645,1058470170803470504),(648,1062978719843696715),(656,14905473674646081077292),(657,8855256894083166822423),(658,7383693401798483610300883088785451),(661,76473745614134474224230584),(664,8670987640872774353051),(667,414381199335882774),(668,9335174026809415475353),(669,16175046832),(670,1040445877024710791),(671,1135039063399170220),(673,1058470170803519626),(678,17594266632206),(684,68727060914255),(685,1085487920612253835),(689,936862531476611143),(693,119861197004935),(696,66496823744058005826723980),(700,1117027413601517748),(701,134703664504978),(702,138554908508340),(707,206716307046455),(709,986372986628210710),(717,122407096840658888262115334),(719,1139544862318485692),(720,981902929555538066),(726,424),(727,14351864145614343323654),(728,8486466158039661658246),(729,14499438098204019736582),(730,14647012050793696149510),(731,14315123789751604543522),(732,14942159955973048975366),(733,15089733908562725388294),(734,15089887040847405711394),(735,563016480049299488),(736,3449143),(737,3481969),(738,3514655),(739,3547439),(740,413),(742,344102),(743,12618036867212570648598),(745,10470162465),(746,3416349),(747,3383583),(748,8117409652433872838689),(749,1035914782559559695),(750,1044962122311057585),(751,17594266599438),(752,277331515939561726010775109666),(753,14794739135668052885538),(754,14499591248083033849922),(755,432),(756,7785300018),(758,3186987),(761,1035945575932190859),(762,56628540162062),(763,113813212414094),(764,1540347077950365775),(765,3186995),(766,163424407602926079720237907974),(768,3350835),(769,7261726632732959085979889155498082),(770,3383643),(771,3547447),(772,13208332681419566997559),(773,1139531116610969805),(777,130304208887976),(778,9335038905074752634913),(779,3547457),(780,30790016974870),(781,2028471242300489109506482273075206),(782,503638508511075218679651362702857299361826),(783,1085496717980950733),(784,3187015),(785,14942313105852063088706),(786,1085496717980688557),(787,130306826485965),(790,3187019),(793,36574175471421786637852686),(794,3481935),(795,3514703),(797,2150187985563742832928427178475552),(798,1139547061341610189),(799,3514711),(801,50583642497050),(802,3514715),(803,8117283551094550700171),(804,711649014735487006),(809,62129386946592),(810,8389066781),(812,136904701452454),(814,43432857034778),(815,3449191),(816,3481959),(817,129207784546474),(821,113812943978638),(822,3416427),(823,3481963),(824,1040455773166624934),(826,1085496717511073962),(827,1139540462124204220),(828,1080944184179867760),(830,1135039063197860026),(831,1135039063399211180),(832,10551929453568162258970),(833,1657386792527913033),(834,113260302041103),(835,8412701699742960402574),(836,3416435),(837,3449203),(838,86871888756769),(841,14942159955973921456143),(842,8634067138824977891532),(844,1058470171944599757),(845,1040449725315760270),(846,76473450448206100000374941),(847,1116991675178483832),(848,1053941280395296874),(850,68727597662268),(851,47833453879327),(852,9150666053128802877545),(853,8486430102296889712670),(854,68727262249052),(855,420),(856,117660227076128),(857,76171514199766513923932342),(858,1026919683100868776),(859,1058460275534192779),(860,131951596797985),(863,69823878815974173909311670),(866,113259361976353),(867,8744783628215493673102),(868,1135026962529230864),(870,68727597711442),(876,128658297012323),(878,8117414156033902870561),(883,1116992773749678110),(884,1540278906819895327),(885,1117024661197946937),(887,16644677784),(889,1693422187489067064),(892,9150404802557564420126),(896,931007081019862663705383075870),(899,1053929184693141537),(900,131951865233441),(901,9150287688078612226075),(903,626470506330030860124707995828),(911,70730683838633239379574991),(918,819735405792378934),(920,102264380407942),(921,1396182408629755942),(923,927840490828922958),(924,1117024662808625184),(925,14315123807345938333762),(926,65889777709046191922167814),(927,616564870211096047188646158540),(929,70730683825120790760251596),(930,1504264403250921486),(932,136351656902688),(933,64986551913254707258335368),(935,626472924366164552817562976456),(937,9335137989766931775669),(939,1135006073687965820),(943,1080977170870697999),(966,136349106503713),(969,1540287703248683087),(972,1035941176207327271),(978,8412701699742826209419),(979,1080950781652107279),(980,59380809392170),(981,8486322015906839584791),(982,8707921659766699933834),(984,1085495068847743176),(985,103371643899063401735405647),(986,8486213909175555719201),(994,1035926881885814886),(996,1026919682631098536),(1013,1504264403250921542),(1014,55616380669045303061651592),(1015,56825306493165181198278796),(1016,123323420671525001649209376),(1017,113813011112078),(1018,8388870173),(1019,770202407363797126),(1020,1058459725644046478),(1021,9187564043226448634056),(1022,1139547061341266093),(1023,3449209),(1024,7637771781922016583734),(1025,11807033228536776048672),(1026,125358755643545),(1027,1121528813870227632),(1028,544999332760715296),(1029,1053968768856514614),(1030,9335169526511544598747),(1031,114363101405199),(1032,1085494518957400233),(1033,6107160605),(1034,8121122872),(1035,6174670880),(1036,1058471271456170188),(1037,981902930159517831),(1038,1080950781651853342),(1039,58830784872486),(1040,66528239034471),(1041,1932087675817869326),(1042,1058466873409683663),(1043,1058466873409265803),(1044,125358554357963),(1045,1026937277166174350),(1046,87420973432966),(1047,66528037625936),(1048,1026937277300465809),(1049,3547423),(1050,166033168457770),(1051,936862535235256395),(1052,428),(1053,76473450479738995382894798),(1054,114363101986887),(1055,1053968769124712486),(1056,102266662387880),(1057,10604478497),(1058,9187564043226314358990),(1059,810742502202261534),(1060,139104596893867),(1061,1139543212648366288),(1062,1139547061005811892),(1063,13208413754460539248695),(1064,3514721),(1065,1630433370859987042),(1066,837756952402681990),(1067,113260301500449),(1068,1040449725382910154),(1069,1139531116141191322),(1070,3481903),(1071,136902889349273),(1072,131955220938833),(1073,623997044324487271618285527244),(1074,3449175),(1075,1292580927314640918),(1076,6912663566),(1077,1139536064883155144),(1078,3416445),(1079,16980418748),(1080,12215115830),(1081,1139539913509134509),(1082,76473450479742294387392700),(1083,12416163961),(1084,119859250954272),(1085,1612416773058781282),(1086,1035947767908458579),(1087,130869909619354619324129297),(1088,13208413754460539248678),(1089,131951999451169),(1090,1053929181136314398),(1091,8855491084563197567006),(1092,138553096355872),(1093,990912328102027403),(1094,113812741693455),(1095,132505111175335),(1096,16711983288),(1098,1040445877024596103),(1099,1139544861982433437),(1100,1035947773277192231),(1101,3689646071011162185745),(1102,8121024568),(1103,13208922725545164587112),(1105,1139543212648333516),(1106,932325396946477086),(1107,264949393987766173110248816646),(1108,120906233110589793607516210),(1109,206716306890808),(1110,837748151007035408),(1111,1135043456143368222),(1112,1117021357562339383),(1113,136349642858551),(1114,1085492868750647503),(1115,11437373169657520111647),(1116,1612345298024710199),(1117,129207784136843),(1118,1058466322848465038),(1119,9335137998015013953709),(1120,175929981067296),(1121,1396172513092231218),(1122,1139543212648317098),(1123,1657391190910009447),(1124,8892141388778314014750),(1125,235851083202582),(1126,1139544862318485724),(1127,1139543212648267957),(1128,1121528814205984944),(1129,9335079442422691348680),(1130,16645005492),(1131,954879131560116373),(1132,990912328639144083),(1133,655392),(1134,8671010166567827783815),(1135,1712160),(1136,1085497268072161425),(1137,9335169526511544582330),(1139,1139547610761617589),(1140,1085492868750647441),(1141,1058466323049865370),(1142,1139547609218121885),(1143,1657393389933256784),(1144,114363102093451),(1145,990912328639144093),(1146,76473708756678421285077164),(1147,15302631633),(1148,1135026963468754974),(1149,120410617782426),(1150,131955221282848),(1151,139103523446972),(1152,120960977649866),(1153,1058466322915647630),(1154,1810464),(1156,28521611278),(1158,117661570228358),(1160,1139539913039519931),(1161,1058466322915647686),(1163,819734300642762767),(1164,8389599288),(1165,753696),(1166,118211594018951),(1167,68725584314442),(1168,927841586380193824),(1169,139104597278893),(1170,8634067138824709456076),(1171,1441220603993653277),(1172,13356005721448725102666),(1173,626472923628227228725393408032),(1174,1040449725517127830),(1175,1558314196654440474),(1176,9298244509316631068777),(1178,1139539913509298381),(1179,193519348686880),(1180,458784),(1181,416),(1182,8389353504),(1185,114363102478471),(1186,10604380193),(1187,8486466158589753508040),(1188,202317723697231),(1189,17594266632214),(1190,13208413754460270772294),(1191,117580653989886300183445576),(1192,1040455772629557383),(1194,1058466873409683661),(1195,12322934004626561294410),(1196,1121528814205984976),(1197,175925551693849),(1198,1058470171273437386),(1199,1139544860908806301),(1200,9298240006267967611082),(1201,9298240006267967471818),(1203,203423812059234),(1204,2535581007851665260734022372622370),(1205,76473745632148873740386504),(1206,76171182131347190535807180),(1207,1540287703517159503),(1208,129206643695786),(1209,136355885252797),(1210,544757697290793403921059741836),(1212,8043748806618770489490),(1213,1139547061341618381),(1215,113652309244507547402813512),(1216,1139536064882999453),(1217,626470506366937860168507170961),(1218,203424885522482),(1219,139104865845468),(1220,1085494518957662409),(1221,927841589400092687),(1222,132506990485703),(1226,70730204155700334916419614),(1227,7785431122),(1229,139104396075209),(1230,990912328907784394),(1231,1121528814205788361),(1232,1540278906014392339),(1233,70730278001254219290099916),(1234,136904500150425),(1235,7583948832),(1236,1026942225773822109),(1237,1247046469598402444111371694853481335094474440399318722874562088394824),(1238,1044962122311057576),(1239,1139544862318362829),(1240,119857371365409),(1241,1085496718383489169),(1242,1139543211507310793),(1243,1085496717980852429),(1245,136904500240588),(1246,1121523315976560841),(1247,188022595969094),(1248,128653464518689),(1249,1139544860908806325),(1250,1139547609687875765),(1251,1612416766616059942),(1252,1139543211641249949),(1254,97318256050320),(1255,188022595969046),(1256,129758144053347),(1257,8892393620597372199057),(1260,8855256877040266960950),(1262,1139547061341356205),(1263,1612347497450889254),(1264,1044962122311327951),(1265,1035945575999725770),(1266,129207314849999),(1267,990912328907743437),(1268,71335294353922738880110792),(1269,8670996655768945770638),(1272,8412701696994047139994),(1273,13651072556336153288754),(1274,9335137998015013822650),(1276,13208337187767973437495),(1277,16175112368),(1278,121510666248348),(1283,1360214646317441038),(1284,9298244509318241714379),(1285,9187564043225576104141),(1286,1058460275534569670),(1287,1080983771161509969),(1289,1080977170870444062),(1290,16644751565),(1293,14631461010),(1295,9298276032309361516649),(1296,21476384800),(1297,100067437764751),(1299,120410617364555),(1300,1062978719843827884),(1301,5903674262249538740366),(1302,9298240006267967209642),(1304,1441288232415461408),(1306,1139544861982884049),(1307,9335174030110165172429),(1311,136355549880497),(1312,1751958532116537354),(1313,262473513392650549699564290058),(1314,6973711533054328791094),(1315,6715331001493094449206),(1316,13355924648408021327914),(1317,136351656902713),(1318,579421832554398342737652990090),(1319,124806650757288),(1321,1116992771535577142),(1322,1441220608355901472),(1323,1085497266528559277),(1324,1026919682631073959),(1325,1035927979517337616),(1326,120960977551507),(1327,1139544860908757149),(1328,76472675500278829288685715),(1329,10551947455322220896270),(1332,990912328102273181),(1334,9187564043226314096808),(1335,968388282986668167),(1336,963870386016215063),(1337,1117019163639873575),(1338,1085494517682217105),(1339,50180385245267462592221979176201240582),(1340,1441184869798633497),(1341,8120623136),(1344,1360250921812328486),(1345,15053106169082238533698),(1349,1058466873409659027),(1350,1058466322915647623),(1351,100954161428869262558674958),(1352,1121530463808970936),(1354,117570471175457090184601610),(1356,9187564045425673085073),(1357,76473708761173775380611253),(1358,767614100285683726121861111835),(1359,491576),(1360,9335174032310597722319),(1362,1080990366620844071),(1363,491552),(1364,136350046027809),(1365,1548320),(1368,58830784905258),(1369,487304290122605574901487157182466651111458),(1370,5132066196407620030196673905549516),(1371,1116992773615460380),(1372,100066161770529),(1373,188030850195478),(1374,936862535503691847),(1375,1121528813870096557),(1376,122407096840658888262115343),(1377,1121528812259319953),(1378,139100905865373),(1381,188029843759191),(1383,1116992772810154000),(1384,995410430440046736),(1385,15052993575241854238749),(1386,76473708761182573486997692),(1389,76472675437228434505547921),(1390,309515236398254127625273671714),(1393,76472675473257231524511897),(1395,9298240005716868702286),(1396,68916483177718935928864908),(1398,1117005969499996217),(1399,9150404814659709632569),(1400,1121530463137374361),(1401,66528037625912),(1402,66498779238544706291048588),(1403,75264524660127115456929945),(1404,1080962878159519856),(1406,936862535504150543),(1407,8523382168583667310797),(1408,1612347497450889271),(1409,10604445729),(1411,9335137998015013798060),(1413,9150666051479267893455),(1415,936862535235281035),(1417,596757829619378413292138127536),(1418,15052930516600733884422),(1419,12483493921),(1420,226506979254304),(1421,1585317101915709472),(1423,1139539912234213546),(1424,626466576730762747728709083290),(1425,1058460275534078091),(1426,1139531116342124698),(1427,126454441230369),(1428,711649014735487009),(1429,175930249314333),(1430,129207314800841),(1431,235851351777350),(1432,138550948093984),(1433,1558295504688332826),(1434,9335137963375833579550),(1435,1117021358502240355),(1436,995415378242396298),(1437,936862535234707471),(1439,1288047087694594065),(1440,126456320933902),(1443,353),(1444,76473450479740094089068732),(1445,1932092074401251350),(1449,14362001441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa442de82b7154d 0xcb43b68939052a 0x1d7456989e71032 0x1264150809d0766) (w 0x1d943ad872b0ec6 0x115c3b0844f0036 0xd3c4ce401b8df6 0x2d1c00d42a185ee)) (q (w 0x267200dc6fb031e 0xcb617b834f08da 0x6c37d818f1235 0x6c27b876e8037) (w 0x1db452589188037 0x273c43286ae88af 0x292c48c876e88bf 0x3544dd876d14be))) (q (q (w 0x2fc17d857b07c6 0x1d940ad815906ee 0x2fe1f7801b0272 0x3560098a710b15) (w 0x55c22b83771375 0xb24160876f11ae 0x29a447983ef017e 0x241400d81390eca)) (q (w 0x4e436f818301aa 0x62455340bf8036 0x27c41bb815b0562 0x1d94402841b08de) (w 0x35605f801b0272 0x298408c88770edd 0xf8c21180cd0672 0x113c06b88f307de)))) (q (q (q (w 0x6c09c891b0b16 0x624211c76d0026 0x15c2231c0d5017e 0x11bc4f883e306ee) (w 0x2694210841f11f6 0x4e405f80d508c6 0x2cca05fc01b0eca 0x16bc092816b007e)) (q (w 0x236c48d832508a2 0x171422f80e301d2 0x62406ac8390c8a 0x4c41c863f072e) (w 0x1c443ad872b0ec6 0x44c052441f8ec2 0x17c05e815d1002 0x2740c3875d0d82))) (q (q (w 0x113c522897b0ed6 0x236c48d876f074a 0x20e44288189127a 0x1d9420f8805083a) (w 0x2f63b087110036 0x1bbc02f89c512e9 0x297a089c2c905ee 0x35c21541878af6)) (q (w 0x61c0ac811b1296 0x109c16480cf1436 0xbec36f8183017e 0x235400d81130eca) (w 0x6c16485a707f2 0x44c4dd4187889e 0x6c3b2844f030e 0x1d8436f84310026))))) (q (q (q (q (w 0x1b7c0c1891b017e 0x27141c189748227 0x26ec20a84750b52 0x6fc02441878592) (w 0x24142d388d504d6 0xb2408981870dde 0x4c0c1801b0eca 0x2fc3b086df0862)) (q (w 0x12449e876e8093 0x1d8405e86df0306 0x2412024c711017e 0x1243ac40bd8312) (w 0x29402c80f68093 0x21c455c40bf82f6 0x291c2b8872c8227 0x25e04b807b00fe))) (q (q (w 0x43e04b810f02f5 0x1d94087814d11fd 0x10a40f88118821f 0x191c16582cd01ee) (w 0x25c051810f02ba 0x5ec0a888fe8147 0x25c051805901ee 0x7c413240978eca)) (q (w 0x54407b81190b4e 0x29405f80590296 0x18ca02cc0970156 0x13343b58767075a) (w 0x24342aa876d0026 0x7b40fb805f100a 0x10a40ab81f10546 0x2b6c57180cd0fda)))) (q (q (q (w 0x1d7407b8a470e5a 0x194041807b00fe 0x1663b2809700b2 0x291c56d8ae30851) (w 0x16602c802d0062 0x205a04bc22305a1 0x164440b40a388aa 0x3de0f48adc817f)) (q (w 0x274a035c06b10d1 0x174c482410f878a 0x70443584f1021e 0x158208cc4710a6a) (w 0x1624491414b84de 0x16a411185510232 0x62a08cc5350232 0xac413686fd074e))) (q (q (w 0x4644ee82cd058e 0x53616689dc8233 0xbec19b87fd0aad 0x70447b83f7142a) (w 0x6fc46a89230a6a 0x6fc163884c82a3 0x61e03288688307 0x295c1e188050325)) (q (w 0xb3429a81c10ba6 0x1bf20a8c15113ba 0x210c16a818b831e 0x43e278810e83ef) (w 0x70408789811391 0x11d44d2410f8a6a 0x7dc08780c51392 0x29b20a8c1510382)))))) (q (q (q (q (q (w 0x24144e441f78372 0x47c1f5426582a2 0x178c2de868f0cd2 0x24e408fc283050e) (w 0x15043bc872f0547 0x197c0a8820f0b1e 0x132a166c6af0d16 0x69449c811f04de)) (q (w 0xb1c2d285670ac2 0x83c2c78541059a 0x1a2c32f81510a6a 0x22fc45142cd8d5e) (w 0x267c3d843378382 0x7043ce83838b12 0x1ac36843c38a6a 0x16942b983c309c6))) (q (q (w 0x127c36c82c70b52 0xcdc2bf8535059a 0xac416f406b8946 0x60e4ee8183074e) (w 0x107400942cd8a6a 0x1ee4243887d05bf 0xf0c1c1879a8787 0x113c49c82890dda)) (q (w 0x1f5c16385a90b4a 0xb3419b806b0efa 0x54429a81c104da 0x205a035c4a30232) (w 0x27f42d442c7889e 0x139c55f84a110ea 0x60c29a81c103ee 0x46429a826d00d6)))) (q (q (q (w 0x582035c26502a2 0x2d4c41c863f0c8a 0x2c0c4d882fb0836 0x11d42388473089e) (w 0xf544ca41199086 0x2d4c4cd871b136a 0x11c42278b030836 0x210c239847505f6)) (q (w 0x1cb208cc2e50232 0x250c3b287a514ba 0x6c23782f102a3 0xee40a841618692) (w 0x6c178846f0692 0x294c498858082a3 0x163c3b289bb0eda 0x23ca0c1c6af0ffe))) (q (q (w 0x13fc3ac859112ce 0x19b40c189e3067a 0x1abc49d844f0d16 0x6c089880b1236) (w 0x1d940a888190ed2 0x7de333897e8307 0x1ffc2c083290c46 0x1abc46d836b08ba)) (q (w 0x1acc3b68a531236 0x44c3ad87630972 0x996250876b0b1e 0x206413288df0305) (w 0x1d94089876b02a2 0x60e08988de82a3 0xbec1f788f30eb1 0x246c22787650036))))) (q (q (q (q (w 0x11427f42cd8226 0x1da43b3880b0f52 0x1cec3b5862d0a2e 0xbcc19189bd10c6) (w 0x1d742c7875b0ec6 0x206416684a10ed2 0x236c1b581830eba 0x11743b2893b0cda)) (q (w 0x44c49e87611236 0xb8413f8adc808b 0x44c3ad872b0ec6 0x1141d485c90c1a) (w 0x1b7c08988db1236 0x119a022c765134a 0x1d9c3d9896f07a2 0x1284422875b0ec6))) (q (q (w 0xeb41d4876b1146 0xdac00d8145070e 0x1d944dd8013134a 0x12842ee427f8ede) (w 0x1d94451833109ce 0xb36022876f0306 0x26fc38882fd0519 0xcc640c87610862)) (q (w 0x1dac1db86c1156a 0x4c2278183059a 0x1d944d286df1376 0x11413f875d0ede) (w 0x246c46d86af10ca 0x60c19842cd8226 0x269436f89bb0026 0x11413f875d0eca)))) (q (q (q (w 0x246c46d86af10ca 0x10b439f43318226 0xfb44cb43378eca 0xf5424d438387a2) (w 0x202c1c184670c46 0xecc1db86c10662 0x6c0a2875b0ec6 0x44c46d891b06d6)) (q (w 0x4c2bf86af0d16 0xb3402287651376 0xc0619483008663 0xcdc405838308ce) (w 0x1d9c198876b1146 0x1dbc13f875d059a 0x1d8c4dd8013008a 0x6c0a287650eb6))) (q (q (w 0x236c48d836b0306 0x1abc32f88650226 0x94c1eb8248808b 0x24642ff89970ac2) (w 0xc04233862314a6 0x1d8c3b3880b0706 0xdac00d81450eb6 0x197c08988db1236)) (q (w 0x9fe3b686af0d16 0x199c4bf8add0129 0x160419481e90c46 0x1d8c22e8a531232) (w 0x1db41b5875b0e56 0x1d0c25f8012859b 0xc0621684b90eba 0x1dba198ca370c79))))))) (q (q (q (q (q (q (w 0x246c227833104ca 0x269c3b588db074a 0x294c0fb43318226 0x1db43ad876308c2) (w 0xe0e4c48694866f 0xcdc23383e705f6 0x12e42508331008a 0x1d943ad8763070e)) (q (w 0x113c00d81450ec2 0x246c1b586af0ffe 0x44c46d89a70ed6 0x19c40f780268663) (w 0xc2c4bf43b993c2 0xc02185c3ed07d2 0xc2c233873b0c42 0x21941b583b90026))) (q (q (w 0x1abc46d81830ffe 0x163c45184a11236 0x44c3ad87630972 0x1d7400d81450eca) (w 0x1ffc19b43018a82 0xc043b7891b0d5e 0x1db408984b90a82 0x206416687688603)) (q (w 0x1d9425c893d0ec2 0x44c46d891b0eba 0xc2e02286af0ffe 0x66c3b084230eb1) (w 0x236c1db86c1084e 0xf0e089876b0036 0x4c1e1894f08a1 0x219448d875b0ec6)))) (q (q (q (w 0x44c46d83b30d5e 0x16bc22843c38ed6 0x5ac3b080d9024a 0x19438888190bbe) (w 0xa3436f84a1015e 0x2014585847d0742 0xecc36083c3062a 0x60c02285c5076e)) (q (w 0x12e448d883911b6 0x44c3ad872b0ec6 0x3663b5875d0eca 0x26fc1658a9b0ec1) (w 0xee453a80130852 0xc94250814d0d82 0xc044518323076a 0xc2c06c88650ede))) (q (q (w 0x1d7435788db008a 0x36600d87650226 0x44c19883a911b5 0xcdc3b7414d81b2) (w 0x5343ff83a91146 0x246c35788db008a 0x1d9408984b9085a 0xe5a0a6c54101b2)) (q (w 0x2014518418381aa 0x21c438881830026 0x172402288650c1a 0x1cac3b187610d5e) (w 0x60e3b281130eb6 0x22ac44e832908cd 0x1d6c3b184571496 0x1abc3ff801b028a))))) (q (q (q (q (w 0x44c48d88db06d6 0x1d9440283018eda 0xc2e0228183085a 0x36606c881904fd) (w 0x66c36083af0eba 0xc2c00984270092 0x60c216801b0eca 0x9fe022811311b6)) (q (w 0x10b43b2838701b1 0x112206cc0450306 0x1dac0a687670bf2 0x4c06c875d134e) (w 0x246c2278765100a 0x4bc35788650226 0xc040c1827f0036 0x1160c1842d008a))) (q (q (w 0x85c0f48259057d 0x252417182e10ca6 0x170c32b8617075a 0x107a06cc09d0ca2) (w 0xb242d4862705aa 0x1d64022801b08ea 0x164024414d8ede 0x1bbc00d84750336)) (q (w 0x1d8c06c4049808a 0x13fa02cc1130e56 0x24ec3368997085e 0x44c49587611236) (w 0x202c3b485150ace 0x257c02c875d10b2 0xbc417b869d0ed6 0xdd40a681450eca)))) (q (q (q (w 0xb242d4852d06f6 0x1dbc00d84750eb2 0x1243604059808a 0x1dac02c88db076e) (w 0x1dbc3ac82c90d3a 0xbc400d87650226 0xb32024c04505ee 0xbbc31c83db093e)) (q (w 0x1db43ff85810652 0x1d6c1b2876311b6 0x246c22e86af0d16 0xffc089893d14a6) (w 0x276202cc045142a 0x1643b481c50c3e 0x196c31c83db093a 0x1604194846105de))) (q (q (w 0x1d8422e87ff0d16 0x24f448d86af11b6 0x1db450a8a5307fe 0xd94089875b0ec6) (w 0x248202cc049008a 0x24f43b0804502c2 0x44c46d83a50092 0x187c132880a81b3)) (q (w 0x24f43b08045093a 0x3643b581130092 0x9944d58766828b 0x197c02c857f0ed2) (w 0x24ec33686af0d16 0x18e42308667028a 0x5443ae83a905de 0x236c49e876101b2)))))) (q (q (q (q (q (w 0x44c48d845d0ec6 0x1d6c02283650092 0xd3c294838480b3 0xebc360805f00b2) (w 0x3643b581510eba 0x236c3b0844f074a 0x6c089893d1236 0xe4a00dc049008a)) (q (w 0x6543644045940e 0x16612f824a8093 0x17a206ccb1711f9 0x145c3d4414587aa) (w 0x54626d8582829b 0x24620b0c2130401 0x1d5c16987d115de 0x60e0e181c1037a))) (q (q (w 0x27c0e2c2b1153d 0x4e40e081bd047a 0x45414086550e06 0xa94448854f13f6) (w 0x12d425982d30306 0x70c0e081bd0eae 0x60e16a82e4813f 0x12cc2a783a50146)) (q (w 0x7040de8757096a 0x1dec04f87b70386 0x1c0c0c78aaa813f 0x27c3bd886f0592) (w 0x60e0c1877a813f 0xecc07b41bd9236 0x129c2ca85470a8a 0x24e4553878b0e82)))) (q (q (q (w 0x1f342e4867b0306 0x1f5204fc1bd013e 0x6f4227809f0b56 0x12dc0c18aa70562) (w 0x2194202409f896a 0x20e207bc7190d5e 0x1b2424b41839696 0x7063738938837b)) (q (w 0x20aa0e1c2fd0305 0x92e04f840f082e 0x99617b846f07c9 0x9fe4db809f06e1) (w 0x20a2152c09f05f5 0x27c40242cd813e 0xbbe04f88f685cb 0x3217dc09f10d5))) (q (q (w 0x27c005400d813e 0x1e04f80068017 0x26ea180c09f12d5 0x27c3a7430b813e) (w 0xcde04f88a28663 0x28d21b2c09f1351 0x27c4d24371813e 0xa3e04f828e875f)) (q (w 0x5ca1dac09f1301 0x27c3434173813e 0xf0e04f86b48773 0x22d21e8c09f11a5) (w 0x27c25243db813e 0xfa604f898287cb 0x1f221f6c09f13d1 0x27c57b43f9813e))))) (q (q (q (q (w 0x107e04f89f0881f 0x2c820cfc09f033d 0x27c4744423813e 0xeee04f83ba884f) (w 0x2d22120c09f0481 0x27c574442b813e 0x115e04f873e885f 0xe0212dc09f04b5)) (q (w 0x27c4184381813e 0xef604f83bc88c7 0x2962028c09f00a1 0x27c295446f813e) (w 0x67604f819c88e7 0x1b1a23ec09f0d7d 0x27c3d8449b813e 0x129e04f87a4894b))) (q (q (w 0xff2017c09f005d 0x27c4f543fd813e 0x12d604f870e8967 0x9a25bc09f0ff5) (w 0x27c43a4027813e 0x28604f80a08997 0x20620fcc09f03f1 0x27c40644db813e)) (q (w 0x27e04f834c89c7 0xc82182c3050725 0x9c449c434d8816 0x1e1c0758aba89e3) (w 0x14a6505830a89ef 0xc541aa89e5033d 0x11c416a8842833f 0x169c22784350f12)))) (q (q (q (w 0x20e453d85670c8a 0xba417582e7132e 0xbac36642e78f1e 0x71417342e985d2) (w 0x1e3c14582e90f22 0x1b8c581895a838b 0x1abc43284f7083a 0xb5438a85c90c1a)) (q (w 0x84452141c5838a 0x7160e2877085cf 0x1dc2174c4690661 0x7160e2875b05a6) (w 0x5aa175c2ef10b1 0x2a32092c06f024a 0x11a64b6835512ba 0xa9227bc3e1051d))) (q (q (w 0x10f41f2452b87ba 0x153e2ed8798887b 0xf922a8c3c114dd 0x4a1f2c47707e2) (w 0xfc617e83150d4e 0xe223bcaed1271 0x8d40d084f10ec6 0x21742f3848f00ee)) (q (w 0x20ba2aac1c50b5a 0x15ee3b68767075a 0x11dc2bd8a7b0e71 0x1d403885ae8af7) (w 0x29ec3f24589838a 0x15ec2cac76b0b23 0x4c06b81728af7 0x65e0cb8a2a8b87)))))))) (q (q (q (q (q (q (q (w 0x7140b68ac102d1 0x136626c858082db 0x12d625a883b119d 0x14822edc4631645) (w 0xda401f82190b72 0x51c2ce80b5002a 0x21b40b484890872 0x183c2eb86050baa)) (q (w 0x51e0e2845b0c1a 0x1fba09fc13f0f01 0xe2c46d421980be 0xa3a1c5c5df0222) (w 0x3ac2ef418d831a 0x1226392875f08b7 0x220c24b888d0919 0x113c39288510b8a))) (q (q (w 0x1c9407588ca892f 0x125a290c7af0ed6 0x1ebc46c852105fa 0xf3c37444978ed6) (w 0x1dac392863f092e 0x179a24bc2d50f5e 0xb5439287a7030a 0x177c4078182830b)) (q (w 0x1c9444183cf01d6 0x1ebc1ef846305aa 0x614169876b07c2 0xb4c24b41858f02) (w 0x1c9224bc8390f02 0x1dac15882d514f2 0xb9437885c90c1a 0x4fc3c088fb05a6)))) (q (q (q (w 0xaba290c497030a 0x24c0fd8521031a 0x125c0c887d9093e 0x1e04169844d067a) (w 0x61447587df0942 0x61609f8009000a 0x1dac0c288830911 0x6363d782d505a6)) (q (w 0x123a244c2d51105 0xf84147888301ae 0x4fc16a8725031a 0x1f7a09fc1850f3e) (w 0xf7c1524185893e 0x6361b284490542 0x1e02147c2891271 0x20c0bd43df827e))) (q (q (w 0xf3c4c241998332 0x14860e2889a892f 0x29222eac0eb08bd 0x229a292c3410a4a) (w 0x7142da45f9838a 0x60e280008b6b 0x16ea2dcc1c50b71 0x71423345bb838a)) (q (w 0x17fe0e2862288cf 0x1792302c1c50e75 0x7142d745e5838a 0x16ce0e285b28b5f) (w 0x166a307c1c512d1 0x71431d459b838a 0x72e0e281ca8c23 0x29da230c1c508c1))))) (q (q (q (q (w 0x7145414623838a 0x18ce0e286928c5b 0x49a31cc1c51529 0x71401c4127838a) (w 0x18ee0e287f08073 0x17f2320c1c510fd 0x71409445fd838a 0x191e0e28adc8253)) (q (w 0x352228c1c508a1 0x150419f40d5838a 0xcfe0798aa6838b 0x194619f82d71085) (w 0xe6a1dcc3570771 0x129c18686538666 0xd5c004808d06ae 0x129e1698651026e))) (q (q (w 0x18c17d84230ca5 0xd5c004808d0896 0xc343354063894e 0x2aac33b430d85f6) (w 0x210c47887f30936 0xd5c186844507ba 0x12c09b84a705ae 0xc361ab890100c6)) (q (w 0x12c18687f305f5 0x18e253835700c6 0xc3607588670d01 0x108e3948b2b0ded) (w 0xd5c1cd83330339 0x112c175834d0772 0xd5c22683570006 0x6761ab8009011a)))) (q (q (q (w 0x1ca2028c4a300a1 0x1b3a175c6f70212 0x2cfc3688a5b103e 0xf4441c85c505d6) (w 0xbf41d283db07ba 0x1a343f9839f0b62 0xd5c001855b0746 0x12c09b811b00c6)) (q (w 0xd36028819d027a 0x1d621dcc0eb0eb1 0xf46031819d0282 0x16ec26a8b15103d) (w 0x1df4397889f03a2 0x3843bf84458f02 0x5ac00a83b907a2 0x1abc4a585c50cbe))) (q (q (w 0x46c01b83871072 0x6740a08051069a 0x17cc0ce43b980c6 0x744081844487a3) (w 0x5bc3be877f00e6 0x1abc32f85e70c0e 0x5bc0b28b4082df 0xee408983d107fe)) (q (w 0xe1c028834d0e26 0x50408d8063006e 0x1bf201bc19d027a 0x67409b814102fe) (w 0x67409e81410e26 0x50409e871280a3 0x3ac4a54165833a 0x1440a0811b0eb2)))))) (q (q (q (q (q (w 0xdc34d801302ca 0x18c0ce804b06ae 0xdc54581aa806f 0x12e52e8037035e) (w 0x277a028c1890e51 0x4dc20f40638132 0xc941b5861a8133 0xa2c13b8584826f)) (q (w 0x5961778a0c8283 0x173433d84bb0a89 0xa542db416f8b92 0x295455389390572) (w 0x60a0bfc5c90c1a 0x16bc2db419d87aa 0x2a341aa804a8357 0x3c60788196835f))) (q (q (w 0x20e20cbc4550a6d 0x60a13bc3031046 0x107436d434d8866 0x276325809c86af) (w 0xee616583b50ea5 0xe4a0a9c23b02a5 0xa9a1e8ca8f141e 0x36c24742a788aa)) (q (w 0x111631981b28867 0x5ca226c5b30c51 0xd4420f424b8496 0x12ee0ca86d6894f) (w 0x1d1448c85530dd5 0x18dc25d80d1012e 0x20e44c3815702b6 0xcf41ba8377059a)))) (q (q (q (w 0x1e34132856b083e 0x247420b86c50ba6 0x5dc16a82f505ca 0x1fc043841d05ae) (w 0x21e0be800500ca 0x3ba04bc1950d9d 0x9e405980010ba2 0xe9c0e883ff1186)) (q (w 0x21a441a81a3007a 0x44c2f386070b8e 0x57c20e80110efa 0x616a82d70216) (w 0xc6c2d0812f0315 0x21c0bd82d50002 0x2c5c082800502fa 0xbd41b2400185aa))) (q (q (w 0x45818843010f 0xe1428a894881df 0x1a082c91d0886 0x220c11d8b4101ba) (w 0x8c07e84cd020a 0x89c2e4867b004a 0x215c48e8443070a 0x29403281390102)) (q (w 0xb9402f80ad01de 0x2c0c016817d1086 0x28fa011c001128a 0x110c1c280230a96) (w 0x2b420e80ef123a 0x210c172805f014a 0x2514581802d02fa 0x1d1444140238002))))) (q (q (q (q (w 0x20e431b841f067a 0x34411180070476 0x215c011839102b6 0x29405680650102) (w 0x5f420d82e500be 0x2514016884301de 0x2942b580011606 0xb9402f817d005a)) (q (w 0x2c0c00089451086 0xc6c3da40238002 0x220c20e8aa9074a 0x25145818417084e) (w 0x104a012c0010046 0x2b60008b0301fa 0x107455483a5105d 0x2c0c20b84271106))) (q (q (w 0x3760008023128a 0x2c9c2b48407132d 0xf3c2d1805101ba 0x2aa41778025015a) (w 0x109c172837b083a 0x8c4a28b03082e 0x105c20e89730002 0x25e2012c0011606)) (q (w 0x29a44178b270636 0x2aa407e83a5000a 0x109c44182cd083a 0x8c1778945082e) (w 0x2b60008b031086 0xc6c26681db074d 0x20bc2c08b2709a2 0x14434b89190ad2)))) (q (q (q (w 0x2b446a85ab0b92 0x220c012815d01a2 0x2aa4213837d06f6 0xbbc20e841705ca) (w 0xe945818843128a 0x60be80010046 0x8e1f08133088d 0x4011888b1651)) (q (w 0x21c58140239086 0x142011c8430046 0x210c1f081330c2a 0x2b61a882e4804b) (w 0x2c0c00080251652 0x2b458140258046 0x56412f8228815b 0x3341f080cb010e))) (q (q (w 0x40be80ad1652 0xb3c2c788431606 0x44218023004a 0x40409d84f68047) (w 0x94000882c804b 0x106c20f40878046 0x5f407c817b009e 0x21e0118087162e)) (q (w 0x3e40bd807b03bd 0x404381930ba6 0x21e011817d004a 0x21c09e812f03bd) (w 0x8e0008023004a 0x5ea012c0f908a5 0x20c000817d10aa 0x4ac2b84087804a))))))) (q (q (q (q (q (q (w 0x40be8731015b 0x1dfa06ec05f00fa 0x1eb43b98777090e 0x1fbc02c80cb079e) (w 0xdfc398812b019a 0x114c06e844f1672 0x9403e82d70002 0x62c02f8023010e)) (q (w 0x1cc40568b16804b 0xb94229405982fa 0x4b40424025804a 0x12840b282e480fb) (w 0x21a404b8191062a 0x194062800104da 0x44c007812b02f6 0x40be807d05ae))) (q (q (w 0x22a042c0c501f2 0x3c000817d0256 0x21e06280f90002 0x1e34045c28b1231) (w 0xe4c1bf886112b2 0xed431b84bb07ca 0xbf4189883915a2 0x44c032831f0b42)) (q (w 0x2409682d702f6 0x5f404286c5010e 0x21606280f90002 0xbf441c863707a1) (w 0xb4429685330b42 0x19436280090456 0x11c0ab815b04ce 0x21406280f902f6)))) (q (q (q (w 0x94043812d0046 0x124a065c18b02fa 0xe942e4864b0092 0x11c02780cb070a) (w 0x3e40be812d02f6 0x62c0428087018a 0x2352024c0250046 0xf2402489af083a)) (q (w 0x99c02780cb070a 0x5ec023815702b6 0x8c04280c501f2 0x5f40128087025a) (w 0x9406282e50316 0x25c0c3839e808f 0x2b41bb837d10b2 0xb5c08982e5001e))) (q (q (w 0x3e4042804700fa 0x5f40c58025018a 0x3e07f80230002 0x8e06882c102a9) (w 0xd7423180d3085d 0xaba012c031014a 0x1261698047849a 0x13a459481350406)) (q (w 0x5f40df805d058a 0x210c581800f0002 0x8c024404f928a 0xaaa024c17d001e) (w 0x1454153405d8476 0x270425383531362 0x2aa402e8489012a 0x5f420d841d05ca))))) (q (q (q (q (w 0x13c0058031026a 0x14415889451606 0x124421800f0592 0x210c09a80230012) (w 0x1260be800f1606 0xa941bc82a90db9 0x29421780d30666 0x2c0188049009a)) (q (w 0x3c0be81350046 0x13c4a288431606 0x1d2c0f882408017 0x8c0ab800d0062) (w 0x2c5948131019a 0x2c0c007800102fa 0x602789451086 0x2514000805f05c9))) (q (q (w 0x3c16a8b031086 0x1b944d386f08003 0x179a005c001083a 0x110c1b1400d8072) (w 0xc64526400f80a6 0x1dfa011c003112a 0x1382024c9c105aa 0x252a026c5ff0cce)) (q (w 0x6440f404f8246 0x10c0494017802e 0x157413d40418082 0x1efa028c1d10c12) (w 0xdb448d405d939e 0x21940a0840480fb 0x2cba042c7ff0b82 0x4da043c48301aa)))) (q (q (q (w 0x246c46d87970e6a 0x177c01d80190716 0x20e431f84051296 0x65c3c240958222) (w 0x188422840978eee 0x18fc4df8325097e 0x32e41c891b11b6 0x9da063c0c70e31)) (q (w 0x10fc037816b0086 0x18d41b383a90f26 0x236c074883310ca 0x179c35785ad1236) (w 0x1dda021c303029e 0x21402e406f87aa 0xf7c33c405d90ca 0x1de4397804281a7))) (q (q (w 0x10e3ba87130ee6 0x1ee406ac7ab08bd 0x68c0d0823681bb 0x1a2427d80ca81d3) (w 0x8f2077c0131276 0x167c1f485790376 0x3e629389dd013e 0x1de401c40fd9442)) (q (w 0x179c2e3807701d2 0x26c2080c15f01fe 0x29d4562410582be 0x1bf429080f90d86) (w 0x1dcc3bc872f1026 0x4043b9410b8202 0x17c04d81428223 0x2c4c38f8335161e)))))) (q (q (q (q (q (w 0x26e1e083150e86 0x2b1404d80870ee9 0x204c29086fd0d86 0x20440af87790e5e) (w 0x21e08584a10222 0x26e3d088c10eb9 0x3bc07d88df1625 0x42c23b84a10972)) (q (w 0x21e5988101010e 0x1e0c1d389190f09 0x406565839a81f7 0x105c17283db1419) (w 0x21c3bb410b8dea 0x4460af8856810f 0xa4a043c189010d 0x21c47e412b868e))) (q (q (w 0x4b631c85b6810f 0x123c099c1670019 0x1cbc3b981378cba 0xa5c171413b8ef2) (w 0x117c03287750496 0x4cc2f386170bbe 0x1dd2099c72f0ef2 0x35c03281730196)) (q (w 0x1714099894b02d6 0x1de41c384b91072 0x1de429086c28267 0x4cc3bb41418e5e) (w 0xe9c49c4087810e 0x21e0c480868267 0x50e25584ad0a89 0x6ba0a7c5b90be1)))) (q (q (q (w 0x6ba0aac3bd05f6 0x21c09d890511be 0xefc1cd41578312 0x2aac2d3415b861e) (w 0x2624152416587e6 0x18f449281651346 0xcfc0ab84a1010e 0xf741974165817a)) (q (w 0xee4152846f000e 0x18f44e489250706 0x11840fb41778942 0x15a43bc84b91236) (w 0x24dc3c185c90d2e 0x1dcc3c2848310a2 0x128440881770a82 0x21c0ab80bd02ca))) (q (q (w 0x18f4295892482cb 0x21c07d84a11312 0x5de0ab8165017a 0x5dc07d863d0d29) (w 0x2f40ab808702ca 0x111205ec18911fa 0x5965538039056e 0x18cc31185eb03a9)) (q (w 0xa44553803900e6 0x171c25c801f052a 0x13200fc0af04da 0x11742c082950652) (w 0x7c3c285691232 0x246c46d844f06d6 0x12e43bc872f0e62 0x1a5c2f38541006e))))) (q (q (q (q (w 0x1e0c25089510b92 0x7e0438157017a 0x1e0c00f8a7b0eb1 0xbc1f38466803f) (w 0x2bc032864702ca 0x1cc40068b190766 0x1cbc0a086b1092a 0x1724325842d0ef2)) (q (w 0x2a9c3c1829504b2 0x254406989390bce 0x2f45858087006e 0x7e0ab84a1003e) (w 0x4ca017c11b0b15 0x252a00fc189003e 0x684118402f805e 0x442d78672809b))) (q (q (w 0x49406085250526 0x1d6436c8b1b0682 0x1cbc3b987830efe 0x17142e4864b0eee) (w 0x12d449d866d1072 0x15042c7801f0946 0x7c25188e2810f 0x46c482844a817b)) (q (w 0x30400183610cba 0x2f43b987830eb2 0x21e00f80870c7a 0x1f205eca7b0f05) (w 0x2f40434125874e 0x5064db8336810f 0x596043801f0946 0xc5c4a3885305f1)))) (q (q (q (w 0x148436183c10aa2 0x1e0c39787790182 0x24ec33681250efe 0x21c00f87830db2) (w 0x714099408782ca 0x21c00f87830f02 0x49625181f8810f 0xa4c2d783d30c09)) (q (w 0x59649e87768267 0x16a0bbc0871111 0x46c05884490492 0x150c21e848f0cba) (w 0x9b40608003020e 0x54413440038946 0x18040018759074e 0x10c2b4863b14aa))) (q (q (w 0x1e0c3c2877d0ee6 0x18340af87790e5e 0x1a2c2e486970c96 0x187c00f80870d5e) (w 0xe00f84a302ee 0x1e1449e81250eed 0xe0018087003e 0x1e143be85691041)) (q (w 0xc00f87830f02 0x17ec0bf4003810e 0x92413680fa8087 0x29542b080bb0086) (w 0x265c35786170d16 0x1e1436c85e70ad2 0x7c3bc872f0f06 0xa72001c003010e))))))))) (q (q (q (q (q (q (q (q (w 0xa544638549042e 0xe8200fc4d30522 0xe940d7404387b6 0x16e24a8499089e) (w 0x5fa043c2b9154d 0xa083c06d0b5e 0xccc26540038312 0x4964258aa70562)) (q (w 0x212c1b88573084d 0xebc37041518a4e 0x5fe20a842682ef 0x54c050829b14d9) (w 0x6020a9c4e7011e 0x139c0a98427082a 0x61e2b982a482a7 0x3a62e380e90071))) (q (q (w 0x65e3c083ad0ee5 0x112a0d7c28705c5 0x86c04f41c592c2 0x7564fa88c5160e) (w 0x139c0a884a102a5 0x76e20e86e082a7 0xfc42ef888d11b5 0x36c0ed877483bf)) (q (w 0x10540eb41f181d6 0x7c42ef41d78972 0x67c1fe84da83e3 0x108425282a083ef) (w 0x2cb41b24203875e 0x88e19e8ab08437 0x39c070844d0611 0x9142fc40e781d6)))) (q (q (q (w 0x177c13d8073048e 0x17e2113c6af0b82 0x91c12285cd060e 0x9ec41f822989ae) (w 0x1df43bc81d1113e 0x197c2e0877f0eb2 0x59c43442378d5e 0x1ddc2e787728483)) (q (w 0x16cc2e542498efa 0x97e00a807980f2 0x2a2a01dc03b0162 0x244c45283a5058e) (w 0x7442e640b1917a 0x99e1ea891e84cb 0x554293898d1225 0xd6c0464155877a))) (q (q (w 0x1c92004c009027a 0x9a638b813d934e 0x24a0ebc41903ad 0x1a2c2b283cf144e) (w 0x145428842918d5e 0xa5e0008b52852b 0xa760fc84971049 0xa741aa815b06c9)) (q (w 0x97e01f825e853b 0x1e02150c9190e51 0x1e0c145877d15e6 0x212a153c4a311c6) (w 0x159c26888cd05de 0x1e12155c815113a 0xa9e3c182a70116 0xade25189350615))))) (q (q (q (q (w 0x188a163c7f9075d 0x9b416c42cd80e6 0x20d401e82e6859f 0x964397877d10d2) (w 0xb4655381af1272 0x179c2e385c90c1a 0x24d418584fb05cf 0x1a2c27e84a303f2)) (q (w 0x158217ac2a70d5e 0x1e5a17cc4af0952 0xb9c25587c313f2 0x9b44ad800b0026) (w 0x1abc32f85c90c1a 0x2e15384fd05ea 0x84410080b3029d 0x9e401e80150346))) (q (q (w 0x744434883504ea 0xb9e16e877d029f 0xe9426884730741 0x143428a85470a8a) (w 0x21a441a806503f6 0xa043be82f5926a 0x19ec30684fd05ce 0x179c30385c70b92)) (q (w 0xb9e3c082a70946 0x255a187c14f05b9 0x7ec3b98949052a 0xa5c3be84a3106a) (w 0x171c2e4867b0f02 0x2c41c86370bce 0x1de4168400b85ce 0x179c2e385c90c1a)))) (q (q (q (w 0x11a44b0804a852b 0x13f414a42d186aa 0x11fc26a860e852b 0x1dcc0cb89f91292) (w 0xa0c4348065058e 0x65418786c3050e 0x1df43c28b170f02 0xa5c00584fd0e5e)) (q (w 0x19ec325860d052a 0x179c30385c70b92 0x2e15386af0cbe 0x5043c281f902c9) (w 0x25a153c00b0946 0x9b400986e101be 0x1e14133877681bf 0x22b41e0839e84cf))) (q (q (w 0x99c0ca833d0d86 0x3fc0af8297070e 0xa9c251814103f2 0x16ec31d41418016) (w 0xe5403280f0854f 0x150c07a833d0e62 0x1b0c0048303025e 0x3fc3be818b0ee6)) (q (w 0xa5c000817d0946 0x114c0ca88390c6e 0x190a163c2950282 0xd0c07680e5024e) (w 0x1e14133824908aa 0xb1c39787730eee 0x20e431f818f0312 0x128c0ea8295052e)))))) (q (q (q (q (q (w 0x1dca005c00b0282 0x2a2a0a0c77d0c12 0x190c3bb41d58436 0x1dcc248803b053a) (w 0x9cc4a485470466 0xafc31182170422 0x97426f80ed01ca 0x19ec2e3868b010a)) (q (w 0x2a7c3618815113a 0x63c2e485e70d5e 0x1e040c58919032a 0x2c0ab872f0ef2) (w 0xee14580bd052e 0x1e0a0abc3550119 0xf04146403b8076 0x926097841e8437))) (q (q (w 0x1e0c1d382ab01f5 0x1b6a01dc03b04da 0x1940eb40fb875e 0xec005813b03e2) (w 0xa3623a8a5e83e3 0xb2c1d7852d0b49 0x209c3d642958aea 0x14b4236834f0b52)) (q (w 0xec4ad8176853b 0xb3c14e85c90c1a 0xebc291845e8557 0x26b426885450f7a) (w 0xb1e2e4867b04da 0x132426381ed08e5 0x145416342cb89de 0xb1e514852d0596)))) (q (q (q (w 0xdcc27681871091 0x87428589ad0a1a 0x61e0df81b90a5e 0x183401d895b03b5) (w 0x27406541db8b92 0x1a2c27d87810eee 0x2c25c85c90d5e 0xaac0ed826d0026)) (q (w 0x2742738124813b 0x2c0a04ec00b0076 0xa5457c4125875e 0x14542a287090d72) (w 0xbec180867b043a 0x26b426884ed0b92 0x76e00086990596 0xec00582c7052d))) (q (q (w 0xec13681db030e 0x114a0c3c09d0016 0xcb401d81db875e 0x76a10ec09d0002) (w 0x265a0edc575051a 0x14bc44b406f80de 0x1bc2b38af1149e 0x8740c581db08a6)) (q (w 0x2c01d8187093a 0x1ba0c3c09d052e 0x211424e83af053a 0x251406285671542) (w 0x149c425815106e2 0x414b818709ce 0x1be005803b013a 0x28a204ec30b0025))))) (q (q (q (q (w 0x21120a8c06f0a7e 0xec0a881f70616 0x14c40e241518016 0x1bc0a8861f069e) (w 0x61e09d871282a3 0xdc1aa82090a1d 0xec1d780d8838b 0x366037853f038a)) (q (w 0x13ac0798193154d 0x293c01083af07f6 0xf1c11d84b7054a 0x139c4ac88d10666) (w 0x1bc0a880d903ee 0x232010c00b0076 0x11ec0ee8149000a 0xce4447823d1446))) (q (q (w 0xbbc29d83f70cb2 0x842838901094a 0x9b406c84e70616 0x544005806f0076) (w 0xc4412486fc8043 0x1e043c28773030e 0x82404c818b00de 0xd3c178850f038a)) (q (w 0x25243b940998042 0x2bfc2e4867b0f02 0x26428a86270cfe 0x266010806f0016) (w 0x25544ce840b03e9 0x201c4d984b7139a 0xd3c04c84e70cea 0xec01082f105ee)))) (q (q (q (w 0x7c407740218016 0x12e413687770e26 0x1cc204cc3870016 0x14f436188ad01e2) (w 0xe941db86e10d6e 0x2a9c051828901e6 0x1e043c287771272 0x57c1c3806f0016)) (q (w 0x35c0e140998132 0x46c19e817b0746 0xf54456864304ce 0x1e143bb819508aa) (w 0x57c14b817d070e 0x1bc04c80ff01b3 0x65c22a84928133 0x172432587850eee))) (q (q (w 0x84037809901df 0x37e1d780de81e7 0x840b2806f0f09 0xebc54c86c28043) (w 0x3cc0108b17032a 0x52a010c03b0016 0x17b40f38a810b26 0x16dc33d85c70d16)) (q (w 0xa1c2e485e70d5e 0x1e1449c8aa70506 0x13f439787790f02 0xec2bf800b0972) (w 0x2640fc849d00de 0x37a079c021041e 0x14a41fe806f03ee 0x37e005803b01e6))))))) (q (q (q (q (q (q (w 0xacc54840f391fa 0x24411c83cb0afa 0xec06f80f3011e 0x840df806f0016) (w 0x1cc432c818c81bf 0x4bc36180f503ba 0x2c5c0c581950012 0x40be81b901fe)) (q (w 0x37c010803b04da 0x2bd42e940098016 0xf0411284b7018a 0x24455f833307b6) (w 0x2c01d8099011e 0x2406f817d0042 0x2403780ee8133 0x45454840098132))) (q (q (w 0x174c1e5815d0afa 0x8e411284b7018a 0x23c0488abf0666 0x37c0be80990012) (w 0x2c01d8021037e 0xbcc174400980de 0x860c287d88017 0x17e42f182471151)) (q (w 0x8c410880170077 0x135c1708283046a 0x1e0449c81d109a6 0x1df436c889f0efe) (w 0x1834136872f0ef2 0x197c2f385c70b92 0x163c00486af0d16 0x159412b899680df)))) (q (q (q (w 0x39411884010bf2 0x74445c84d701da 0x227c3bf8781046e 0x9b43bc877d0db2) (w 0x1a2c32f85e70b8e 0x1bc14b80090d5e 0x1941ce877280df 0xbf419e838d074a)) (q (w 0x22e449488ef046a 0x1dfc3c0878503a2 0x172433d877d0db2 0x1abc32f85e70b8e) (w 0x1bc004893b0cda 0x182c17d833080df 0x1360d1804c8123 0x182c04cc0cb0eed))) (q (q (w 0x23f41c3847d0026 0xebc17b87790972 0x172430682e3074e 0x145c15c81e6818b) (w 0x1b8406287850197 0x2a9c53d895b0506 0x1cbc3bf878105c6 0x1bc25c84a104da)) (q (w 0x242e4867b0c1a 0xbec42d8330818b 0xfd406683e281bf 0x3be2388b2502b2) (w 0x8cc281894904bd 0x39415f85f90a32 0x21426f856d01da 0xe9c2c382dd0b0a))))) (q (q (q (q (w 0x1834357826d0f06 0x171c2e486970cf6 0x1de449d866d0bce 0x92076c0090efe) (w 0xf8c03d8057164a 0x2b402c88410416 0x11d402f8ae315b6 0x3d40c5800105ee)) (q (w 0x960be80ff162e 0x2ccc01183410ee5 0x2154097807f0eee 0xeba02bc77f0236) (w 0x1b0c0768057004a 0x62c0af818f032a 0x20e432280ff162e 0x1e04004858f052e))) (q (q (w 0x171c02680c500de 0xdc0d440258bce 0x14f406c84c901e2 0x65433e86c30106) (w 0x128407f8b170316 0x23bc1d280c500de 0x1e1428b854509a2 0x172433d877f004a)) (q (w 0x79a012c7810012 0x172414182b90cf6 0x16653d8939154e 0x86a001c0030e25) (w 0x22e40a086c305fa 0x1be3be86d9032a 0x1ee0048297004a 0x2f400186af0cbe)))) (q (q (q (w 0xc7427a89ac80ff 0x35c07a81990732 0x9b4250808500ae 0x1b0c26880250012) (w 0x2c5c0c581950b0e 0xa5c000817d0006 0x1a5c41c86450d5e 0x1e0c05e807f0b92)) (q (w 0x1fe0fe883480af 0x942a086d90545 0x1de4397857f0b1e 0x1fc357868b0cbe) (w 0x1df402b85e70b8e 0x1092041c0090efe 0x14cc0f683af0616 0x13240f58a6d0bba))) (q (q (w 0x2b6250808589ce 0x94004826d0106 0x9b4056408380ae 0x2b601280570012) (w 0x1abc32f807b01fd 0x2aca03dc0ad0106 0x24e41418083850e 0x1b643be81d100fe)) (q (w 0x150439787790efe 0x197c2f385c7004a 0x2f42bf80090d5e 0x9403780fe815b) (w 0x1abc32f80ad052e 0x271c504406f8012 0xf6c021839f05fa 0x9425086b2815b)))))) (q (q (q (q (q (w 0x15c136806f00f6 0x9600d80098012 0x302005c2f70015 0x19ec00f402b8056) (w 0x7e2e48aa71272 0xe01282d70005 0x158a02bc2d70049 0x10c40bb406f874a)) (q (w 0x1943fc830b0eea 0x1ddc290800d0d86 0xc39787790e26 0x2f625181f900f7) (w 0xbec261815b0111 0x22601b83550096 0xd2c58f83bb0fed 0x12a060c30b03ae))) (q (q (w 0xb640148355120a 0x12e07f807b0006 0x18cc2fe869107d5 0x96403dc07300da) (w 0x24ec553800d0d12 0x1b6449c8731015e 0x15fc004872f0ef2 0xb6400180290096)) (q (w 0x316389858f006e 0x53405780730bf1 0x1e14398800d03c6 0x1de43bf877d0db2) (w 0x2a9c12c86af0cbe 0x179c2e3804d1272 0x34c02580c50e26 0xdc16c80030052)))) (q (q (q (w 0xf6405985648053 0x1a2412c807b009e 0x1ddc49d8aa7001a 0x1de438986d91272) (w 0xc2bf80090e5e 0x17fa004c0290096 0x1a0c1d881b30ade 0x78c22a81fd0d5a)) (q (w 0x145c4778aa704b2 0x1b6449c8777029a 0x1de43bf87810efa 0x19ec2e3865f009a) (w 0x17242f386af0012 0x32a004c0290096 0x24404c402984b2 0x75c3ba80290f0a))) (q (q (w 0xb84006893900ca 0xe1c3bc877f0f02 0x19ec30684b90afe 0x179c2e3804d0b92) (w 0x2400184a1137a 0x1c4c0c487130096 0x1dd4030802e8013 0x113c51b830b075e)) (q (w 0x15d42d5402f9236 0x272456285331082 0x2b0c017887908ae 0x14841d2844f0d86) (w 0x1cbc3bc88db1236 0xbe0018009017a 0x180c025c06501d1 0x1b6429086c30782))))) (q (q (q (q (w 0x2439787790efa 0x1abc32f85e7005e 0xbe0178889017a 0x1034263827d08e5) (w 0x139c0aa860b0942 0xff419b40998a52 0x2afc55085aa817b 0x7642378535011e)) (q (w 0x129405e84a1081a 0x139c14d8099136a 0x12c1cf40998a52 0x148436183c11412) (w 0x139c39787790bce 0x2640fb804b8006 0xc16c8009005e 0x1dd40308096818b))) (q (q (w 0xb6404c80c5081e 0xc004802f0a52 0xc01780990096 0xe7a001c00905b2) (w 0xc38940099412 0x4ec01282d701fe 0x11e2001c0ff0e26 0x15c0014025821e)) (q (w 0x1f6c0a687e88007 0x1aa445886f2805f 0x1a5c3b487e10fc6 0xbc3f2404b8b92) (w 0x1f64111808c805f 0xa02bc003027e 0xb0400140618586 0x2661028002812f)))) (q (q (q (w 0xa062c2070005 0x4d400140cb8272 0x366098800281a7 0xa076c2af0005) (w 0xb4c00140f18592 0x3d616a800281e7 0xa07fc2ad0005 0xb14001410f8552)) (q (w 0x4be4888002822b 0xa098c9c50005 0x239c00140cf819e 0x4e64798002826b) (w 0xa09dc1ad0005 0x1764001413f84b6 0x52643980028283 0xa0a5c6250005))) (q (q (w 0x257c00141518a72 0x576130800282b3 0xa0afc9c30005 0x11c414f4003808e) (w 0x1592023c0f102ba 0x38405980b51016 0x1dbc529855e8167 0x2cdc3ed415d9016)) (q (w 0x1d9c0a6876e82cb 0x39c33281e482ef 0xbf40ce417b8c72 0x34c06c81b6830b) (w 0x2443d83a081a7 0x5dc3b54187893e 0x249c37b41778ed2 0x62e39384b10e52)))))))) (q (q (q (q (q (q (w 0x17140b580151295 0xe5c00941939072 0x2c020cbc8390c7e 0x1dbc3ee87e3143e) (w 0xa2c00f87668333 0x13449c814314e6 0x21742e4867b0462 0x163c0fd801f8b5a)) (q (w 0x2c9a0cec59509fa 0x16b442e81fb106a 0x22da0cec19d0226 0x6a63928aa50dd6) (w 0x43c426822111e9 0x20d42a7419d833a 0x44c0d6c2310466 0xb442d6857b10ba))) (q (q (w 0x116409541b98946 0x1b42b486310c66 0x29cc44c85bd0366 0xae415a81430466) (w 0x2a9c026801f0462 0x16b442e85c90cf6 0x7042bd83870b2a 0x20d406a88988257)) (q (w 0xa5c2d6885d0462 0x6e409580d58226 0x13f404c83f903c2 0x29ec0bb412b83f6) (w 0x2c9a017c04b005e 0x12c02b8199029a 0xbc00085ad0cc2 0x7ec095802f01aa)))) (q (q (q (w 0x9040b54057833a 0x163c00f859481ab 0x3542ef401f89fa 0x96411782cc81ab) (w 0x78417c8939001a 0x52412183c3015e 0x2a9c15880ed0006 0x1a2442e801f0346)) (q (w 0x128c49d85ad0382 0x7a42a2401f80ae 0x83c28a81b30257 0x16e447a884d029b) (w 0xc039806d015e 0xac412c8143001a 0x19ec5538939009a 0x16542d6885d0b92))) (q (q (w 0x7e02b801f0382 0x1c8439384b1061d 0x183442e85c10312 0x44c2e485ad0d5e) (w 0x3b40788842833b 0x172064c6150192 0x1c9a02ec29701d6 0x67402e8721109e)) (q (w 0x1abc33085c10352 0xa5c08980c90b5a 0x28b200fc057003e 0x1760a1850d029a) (w 0x66428b812b0bf1 0x18cc02e804b005e 0xe40018073015e 0x13415882590286))))) (q (q (q (q (w 0x21743308aa71272 0x16b42f381c10cf6 0x7c02b84a30b92 0x90c07640578b2a) (w 0x624373870080bb 0x15c14b81130352 0x172435786970b82 0x374009401f803e)) (q (w 0x6b449a84b30616 0x188a02bc4a3106a 0x8bc064c003015e 0x6bc02b812b83f6) (w 0x964158860d003e 0x1cc0328aa71272 0x217402685e70072 0x172433d81430b5a))) (q (q (w 0x12f44d0807a80af 0x172433d854502de 0x5362d6885d0462 0x6cc0e580e302d9) (w 0x2174118814d042e 0x2a9c49c82590b5a 0x50c2f3803900da 0x78409585c90cf6)) (q (w 0xc2c3b084290026 0x1d7449a84b30292 0x19403980570ece 0x15fc25185550072) (w 0x17142f3858f003e 0x24ec34488390c7e 0xac42d6885d009a 0x50c553893904b2)))) (q (q (q (w 0x2a0202bc5c90cf6 0x53610880e3879a 0x1c440e88835035e 0x183427e80570e42) (w 0x9642d6885d009a 0x19ec0a18aa71272 0xcc10f40578b92 0x2c01b80df08c6)) (q (w 0x1b3c20e801301ba 0x7ec41a81ad0dda 0x179c01c80650a42 0x50c2d6885d009a) (w 0x1724306895b0cf6 0x6cc0e881b08017 0x2bc2dc86230cce 0x15fc0d7800b0006))) (q (q (w 0x964158860d003e 0x1cc02b8aa71272 0x1342f3803900da 0x19ec0a185ad10ba) (w 0x2dc148400b8b92 0xc4a5876103f6 0x1ec05780b3009e 0xe4005880b0ed2)) (q (w 0x179c2c7801f0afe 0x2174026893b0d12 0x24e412c82b10b5a 0x172433d8143154e) (w 0x5c064400b80ae 0x20d443481af03f6 0x1c84388872303a2 0x9640a180570016)))))) (q (q (w 0x2a9c49c804d0562 0x16b4306867b10ba 0x524423400b8b92 0x84c1e681608067) (w 0x1ee3118aa680af 0x3ac45b804f0506 0xc2c57c801303c2 0x24d425981490f7a)) (q (w 0x354032875f00e6 0x1abc2e2885d0b82 0x7c25188390b5a 0x1dac39287cb0e9a) (w 0x13e0058aa50fb2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1761313),(1,6936795525814429106322),(3,98967590600839),(4,76171219020335036124225678),(5,5132043910462679653209418658357280),(6,450378656582459406),(7,1053958324973297819),(9,14362787926),(11,58830784421895),(13,1490998),(15,74962256289190371350790298),(16,1080992568865325155),(17,70730683825116388485349511),(18,76473745654628384809033758),(19,8523413693780991590568),(20,7464236255425580095622086169927714),(21,1035941726030602273),(23,623996742056138889707431215136),(25,76473229078252421897240606),(26,128103306305670),(27,14698537099),(28,15975330746489054158862),(29,33798608172832755457072685920832505210084893409286),(32,58830448975883),(33,1085484072321990798),(34,100956448816204169169461262),(35,1139531116073803933),(36,15704342561),(37,76171477301774766809989226),(38,2474019),(39,5132043911975607824178075395112992),(40,886458763679773548575596142614),(42,936862535705043083),(43,269902968788015713165857013770),(44,37783101313562658608529440),(45,1585396276149215264),(46,103365502779443),(48,16980091061),(49,58830852251686),(53,139104395567159),(55,932323193627697223),(60,193128923104871765245213884422),(61,6125535304028173109758605433913350),(62,139096341544992),(63,1360145918250639405),(65,3991996744684384869592982976155753736374108194),(66,9335174030110903517366),(67,8388976672),(68,76473229100791863128080518),(69,8389599287),(70,986405979695562898),(71,1121528813870252205),(72,626472924366164547869358022856),(73,58830449360938),(74,927789354141868054),(75,12685058205),(76,15772000427),(77,11807033213143613030432),(78,136902889357398),(79,1139543212648005808),(80,9187564043223227007144),(81,68725584298016),(84,8744693534779314937998),(86,7261726632733512506316498951528486),(88,71032472508617733045485598),(89,111834272426507666664382483),(94,9335174030111171854543),(95,563014282167058464),(96,626472924181683594133886976134),(98,15771984011),(99,8486484176286730403870),(101,14698127515),(103,990891434562527379),(105,99516339675270),(106,10552001511162200186894),(108,10537361555),(113,747747823952172499826674810914),(115,193140409412957761349448032266),(116,1950113616380551182),(118,103366039781530),(119,626463856463079548295373340825),(120,16980091037),(121,183),(122,159),(123,963857187179053078),(124,76473708761182573554008221),(125,1121508468004732952),(126,792358098851404558508993257504),(127,1400987),(128,12618509808952836579415),(129,1396146123604934675),(130,119852807495711),(131,2535600812170365878114905330147334),(132,68724845707293),(133,623994626251401542333050617880),(134,9335174029561348718773),(135,1548459),(136,113254932422687),(137,12214255649),(138,12684992669),(140,1139543211708235809),(143,4126125166683064166212123992908129399002726434),(146,136902889160737),(147,10276976397484404739489798),(148,389297983337212001704737635417069237452806),(149,27587939922424928331756902991766246337564576440326),(150,2028377149487147582856308617043978),(151,139103993290957),(152,139104932823221),(153,136128068420455625160248293924660001718278),(154,139104932954293),(155,450403395728310303),(156,120960977617053),(157,86871821565985),(158,1080950777289375774),(159,1058466322848481437),(160,990878789373354017),(161,24696987749),(162,63777782030386),(163,3579439764158967585178246059538173872339894287),(165,132506923581613),(166,6125550173816529196003893243592738),(167,93702893330992471053107255),(168,1139547610694459545),(169,9335174030110903353489),(170,1139543212648259791),(171,8670956120623520366738),(172,139104597278877),(173,1040445326933696657),(174,916151800548456154392152391734),(175,139104597278901),(178,1117021365884354659),(180,1288047087694594070),(181,1288047087694594062),(182,122414291183437625738649622),(184,127008760782983),(185,1040449725315334286),(186,202324166189164),(187,76171182126845787447410730),(188,113808983597131),(189,32702437332454480851705722888155690388986840408074),(191,1121528812796518545),(192,8560329705974331482318),(193,47834259308566),(194,109407514583062),(195,7261726632733512488302100442079335),(197,792357796619683900137452863518),(198,71032472540144030755012755),(200,8523413693780991590534),(201,17594266632199),(203,981902378726047814),(206,9150620988540395012129),(207,8892389116448727556303),(212,6288161067935538878933655857324087),(213,247603725516224686323537100806),(214,91282385811019998484160554),(215,175925551767584),(216,111234457600773039487164461),(217,14905419600110310195234),(218,72846488431799449416040480),(219,99515601338502),(222,106394770266964405961097232),(224,1116992773749473310),(229,31133529438102815655477258),(230,13208413748962376736809),(234,1058466322848129171),(235,1121523315238363278),(238,100066833784966),(239,69823103854476721492582422),(241,1612345298024603689),(249,15638102220),(250,127006882013353),(251,9187564045425673199823),(256,1342130966025822218),(257,75264524660127664608821401),(262,128654404575370),(266,753744),(268,61964384938171274156474513),(275,2170465432222902431273703849582614),(276,18777515918288069213027238458257989670),(287,72543223819644666194804872),(293,1040449725315358862),(294,100067639189650),(295,515045622238861879591110434838),(305,1139543212111134889),(306,6912663594),(308,1080977170870042654),(315,463918595677175822),(319,1085496717980836020),(322,123617129618052973334986786),(327,3691249689),(329,409868250168680467),(331,704545),(332,1558357079889764378),(336,1134993975636590622),(337,4126125166683064166212123992908128298752819232),(338,14228750536),(339,7139717695721269563367513435226118),(347,9335174026812301435087),(349,1135033560404377661),(351,307039355139001662269479469084),(360,9298240006267967594703),(367,136901412724822),(370,14430077081),(373,9297870667658014490654),(378,500945827596528493688457040518708980408375),(380,24831107122),(383,297137346941367964621597106216),(386,55497297290311987246705503494408912910),(388,12027664488512367419398),(389,16711868620),(390,26297162157928485549760538),(391,96725503910641402393329719),(400,126458200121478),(405,7584153680),(411,139104396075212),(413,1085481322938507406),(418,12175256455500821782538),(422,3357699275819103510550),(427,1121514515318685720),(428,29922832695026112912244742),(434,121510733349021),(440,139104597410001),(448,121509995208846),(455,1085494517682487497),(459,12618554831202262114374),(460,1040455772025569414),(469,66528037429321),(471,16711778457),(493,132505379938511),(495,131956093378672),(502,8707921672962383143112),(513,188022327492678),(514,188022327492630),(516,1540278906820018198),(520,1058470171944542378),(527,986399382491603098),(529,11807051201152098238494),(532,819754099772031030),(533,9335137998013873062076),(537,355814609279770649),(538,1558296054712647754),(539,9298140884735168348190),(540,1558296054712582170),(541,1116976278861160472),(544,128657693171867),(552,1747451637243011144),(557,391843406298734606),(559,6107619350),(561,116562259992721),(567,98967590600871),(571,1117005969499996192),(572,9335174030106943537182),(575,1585335794150318160),(576,7564079388915934544008),(578,76171514199765411257778348),(581,481941790816591927),(582,10551929453568162258958),(583,43432857034774),(585,23623073872),(589,1067469673812541582),(592,1917155),(593,1884387),(600,819742001720664094),(601,1058466322848104590),(607,103375185313604048674996296),(620,1693419988130259017),(625,1139547061341741275),(626,891425031574052344718489354278),(632,30239187271703),(636,139102986346675),(637,203424282624101),(644,9335137998015349203089),(656,450378656582459409),(660,1121528813870309583),(678,17594266632206),(680,1085485721588998279),(682,100060859990047),(684,68727060914255),(693,119861197004935),(701,9150666050928169631776),(707,206716307046455),(708,1751943688038268943),(712,1117024656499859488),(714,1117024661197946912),(717,14942272545964605792262),(719,1139544862318485692),(726,424),(730,1787947744971800582),(731,14315123789751604543522),(732,1823976541990764550),(733,1841990940500246534),(735,563016480049299488),(736,3449143),(737,8523328107241766830103),(738,3514655),(739,3547439),(740,413),(742,344102),(743,12618036867212570648598),(746,50033617985567),(747,3383583),(749,1058462474557333643),(750,1044962122311057585),(751,17594266599438),(752,277331515939561726010775109666),(754,1769969634775760968),(755,432),(756,7785300018),(762,56628540162062),(763,113813212414094),(764,32342455257716895141478406),(766,16322417255883433553510406),(770,1747451636638908488),(771,3547447),(776,262474119331511576285208133664),(777,130304208887976),(779,3547457),(780,30790016974870),(781,2028471242300489109506482273075206),(782,503638508511075218679651362702857299361826),(785,6125535306748698934758688518455302),(790,1837537374155546696),(793,1823976542863245327),(795,3514703),(799,3514711),(800,15975330746489054158865),(801,50583642497050),(802,3514715),(804,711649014735487006),(814,43432857034778),(815,3449191),(816,3481959),(817,129207784546474),(822,3416427),(823,3481963),(824,1040455773166624934),(828,1080944184179867760),(832,10551929453568162258970),(834,113260302041103),(836,3416435),(837,3449203),(847,1116991675178483832),(848,1053941280395296874),(850,68727597662268),(853,8486430102296889712670),(855,420),(857,76171514199766513923932342),(883,1116992773749678110),(884,1540278906819895327),(892,9150404802557564420126),(899,1053929184693141537),(901,9150287688078612226075),(921,1396182408629755942),(923,927840490828922958),(926,65889777709046191922167814),(932,136351656902688),(943,1080977170870697999),(972,1035941176207327271),(979,1080950781652107279),(980,59380809392170),(994,1035926881885814886),(1013,1504264403250921542),(1014,55616380669045303061651592),(1017,113813011112078),(1018,8388870173),(1020,1058459725644046478),(1023,3449209),(1025,11807033228536776048672),(1028,544999332760715296),(1029,1053968768856514614),(1037,981902930159517831),(1038,1080950781651853342),(1039,58830784872486),(1047,66528037625936),(1049,3547423),(1050,166033168457770),(1051,936862535235256395),(1052,428),(1054,114363101986887),(1057,10604478497),(1058,9187564043226314358990),(1059,810742502202261534),(1062,1139547061005811892),(1064,3514721),(1067,113260301500449),(1070,3481903),(1071,136902889349273),(1076,6912663566),(1078,3416445),(1086,1035947767908458579),(1088,13208413754460539248678),(1089,131951999451169),(1090,1053929181136314398),(1091,8855491084563197567006),(1098,1040445877024596103),(1106,932325396946477086),(1109,206716306890808),(1111,1135043456143368222),(1112,1117021357562339383),(1113,136349642858551),(1115,11437373169657520111647),(1116,1612345298024710199),(1117,129207784136843),(1120,175929981067296),(1122,1139543212648317098),(1124,8892141388778314014750),(1127,1139543212648267957),(1128,1121528814205984944),(1133,655392),(1134,8671010166567827783815),(1136,1085497268072161425),(1142,1139547609218121885),(1143,1657393389933256784),(1148,1135026963468754974),(1153,1058466322915647630),(1156,28521611278),(1158,117661570228358),(1163,819734300642762767),(1164,8389599288),(1167,68725584314442),(1172,13356005721448725102666),(1174,1040449725517127830),(1175,1558314196654440474),(1180,458784),(1181,416),(1182,8389353504),(1186,10604380193),(1188,202317723697231),(1189,17594266632214),(1190,13208413754460270772294),(1196,1121528814205984976),(1197,175925551693849),(1201,9298240006267967471818),(1208,129206643695786),(1215,113652309244507547402813512),(1221,927841589400092687),(1222,132506990485703),(1227,7785431122),(1232,1540278906014392339),(1240,119857371365409),(1241,1085496718383489169),(1243,1085496717980852429),(1246,1121523315976560841),(1254,97318256050320),(1255,188022595969046),(1256,129758144053347),(1264,1044962122311327951),(1273,13651072556336153288754),(1286,1058460275534569670),(1289,1080977170870444062),(1296,21476384800),(1302,9298240006267967209642),(1312,1751958532116537354),(1313,262473513392650549699564290058),(1319,124806650757288),(1321,1116992771535577142),(1329,10551947455322220896270),(1341,8120623136),(1344,1360250921812328486),(1358,767614100285683726121861111835),(1359,491576),(1362,1080990366620844071),(1363,491552),(1365,1548320),(1371,1116992773615460380),(1374,936862535503691847),(1377,1121528812259319953),(1383,1116992772810154000),(1386,76473708761182573486997692),(1395,9298240005716868702286),(1398,1117005969499996217),(1406,936862535504150543),(1408,1612347497450889271),(1409,10604445729),(1413,9150666051479267893455),(1427,126454441230369),(1433,1558295504688332826),(1434,9335137963375833579550),(1437,936862535234707471),(1439,1288047087694594065)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521676 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2174330807f0545 0x1f7c49d85ad0d12 0x1dac3ec804f0042 0x163c005874d0f96) (w 0x6ca005c01f0afe 0xae4027c7b90b36 0x13c43ee82d11296 0x2a9c2e68835035a)) (q (w 0x24e4141860d035e 0x19ec0a1800d00e6 0x16b442e804d0b92 0x34039812b0193) (w 0x6bc0a182b10506 0x128c5538939009a 0x21742e4867b0c1a 0x4cc21a40dd8b5a))) (q (q (w 0x11541d983b1067a 0x1fe43b089630146 0x1cc036898b05a2 0x148400686c100ca) (w 0x37439587630ede 0x28e41c86450946 0xad42db803d1481 0x6bc11882350572)) (q (w 0x1c4439481d1154e 0x28c386871d0e42 0x17242d6860d10ba 0xa43ee40a389fa) (w 0x2bc00140298fae 0x20d406ec62303f6 0xa0c039802903a2 0x6bc0a180390562)))) (q (q (q (w 0x179c5538939009a 0x21742e4867b0c1a 0x1bc4c540df8b5a 0x24a4117881f00ca) (w 0x5dc3b4800d11de 0x1d8c3b3876f1016 0x24ec33680df0e56 0x1c5a037c5c90cf6)) (q (w 0xe2411a833d15fa 0x23bc49482fd074a 0x1ca40e88885103e 0x1bc39087110e46) (w 0x16b4336867b10ba 0x15fc051893b0b92 0x914141827480df 0x2a9c15c8a808147))) (q (q (w 0xcf414985b50bde 0xb443fc87bd12c6 0x1943af807300da 0x1b4c3f384fd01aa) (w 0x1f2c392874d0a42 0x24e206fc5ad10ba 0x843ef807f0106 0x170405180df0107)) (q (w 0x1abc2e2885d0cc2 0x1f6455288390b5a 0x1bc3a687cb0ed6 0x7c2bf84a30016) (w 0xa0417a88568017 0x128c07588b70b9e 0x20e431f8883052e 0x16b442e85c90cf6))))) (q (q (q (q (w 0x2c9c0e886af0b82 0x210c07880ef1362 0x1be0be8b030002 0xc01880c30fd9) (w 0x7ec140803301da 0x13f40378231061e 0x21742e4860d0946 0x251435785c10b5a)) (q (w 0x74442180f11606 0x27ca019c113164e 0x12440f80630452 0x74427d89b10066) (w 0x2c0c59380f101de 0xa5c000817d1086 0x24ec34488830226 0x151c248859c8067))) (q (q (w 0xb6c143803d00ae 0xc3c0518231046a 0x1c74390872903a2 0x44c27e81890e1a) (w 0x183449d886d1106 0x16b442e85c90cf6 0x2cea024c6af0b82 0x8d417e86ab074a)) (q (w 0x74440f88ef1252 0x1c843918729110a 0x217401980490312 0x17242d6866d0cf6) (w 0x220c08982971276 0x3ba005c01f0016 0x5f44218b0301e2 0x43c426401f8002)))) (q (q (q (w 0x128c019c8c50a4e 0x59408f40498016 0x2a9c53d82110f9e 0x150413281a31272) (w 0x1abc34585ad0cc2 0x1be53d87da80c7 0x2132061c58f00c6 0x4ae3d485151556)) (q (w 0xcea099c22f01d1 0x155401c875d00ca 0x4ac09984c505fa 0x202c3b486410d82) (w 0x30c39587630ece 0xe62d686610bce 0x9d415881fb00b9 0x12c437c81d10256))) (q (q (w 0x1c8438887270e46 0x12435785c10072 0x9fc19b40398016 0x1a84561879c8093) (w 0x12ac08f405d8da2 0x24e424f8b0100fe 0x21a403b806900ba 0x15fc2a088350346)) (q (w 0x1a2c2d6866110ba 0xb7c376405d8d5e 0x123c21980eb0187 0x19043678ac30f36) (w 0x1743a387c30f8a 0x6c2f3858f00d6 0x1c440358b3480bb 0xe42bf804900ba)))))) (q (q (q (q (q (w 0x1fa201cc00b0946 0x171406a404994f6 0x21c1ac40d59072 0xcf417e8293098a) (w 0xf043df839f0742 0x1b5405181e10966 0x1a453d869f0f42 0x194039807700da)) (q (w 0xe40e8804901aa 0x198400584a30296 0x21e35785c10b5a 0x47e3ed808b0fb9) (w 0x21e0e08039010e 0x4ae2f3876301d1 0x1d841cf833d0525 0x262c08384b30782))) (q (q (w 0x1b04095806500e6 0x1c443b7876d0a42 0x2c043872b0ec6 0x4b411340878072) (w 0x7342e681ff03fa 0x1d543e987e3093e 0x74439985ad0cc2 0x160a0a4c6af0b82)) (q (w 0x2cc14581070956 0x1abc34585c90d2e 0x58606a80730ad2 0x5820b7c3c11079) (w 0xa2c13c8275034a 0x74435785c10292 0x1dc19d87a08293 0x21a436a82fd00ca)))) (q (q (q (w 0x1d440b285211172 0x16b433081490f9e 0x6aa0b0c11f0293 0x24c00b851b007e) (w 0x21a201fc5f50f52 0x91c01f85f90032 0x73445c85610e66 0x1c8c394888503a2)) (q (w 0x1c7439088af0e4e 0x16b433081610e1a 0x66357868b0b82 0x1a942cc836f0c35) (w 0x58605d85fd04aa 0x5840e9801d103d 0x17142ef816b0082 0x1a2c2b086a31072))) (q (q (w 0x172434b84d90d5e 0x95431686a4803b 0x1cc03685fd0b76 0x158426c80bb003a) (w 0x202c3b68a530ed2 0x1d9c388815d0ede 0x1a2c00c872b0ec6 0x21c2e486af0d2e)) (q (w 0x27200ec0390016 0x74413d804181d6 0x22da043c6af0b82 0x1394193830903d2) (w 0x2ee0e888b90982 0x5761d283c10379 0xe820b0c1830139 0x57603284b302ba))))) (q (q (q (q (w 0x2ec254828700f5 0x18cc2dd86670c56 0x1b4039857f0a82 0x91c06a807710ba) (w 0x10413c8087048a 0x1abc2e085ad0cc2 0x1ee04381a503a2 0x177c24680db0185)) (q (w 0x1b3a061c8390b8a 0x1dc034879b1586 0x1ec3e280c302cb 0x2c00e827f0296) (w 0x21a4390407b8946 0x173415880dc8307 0x172430680a305c2 0x1abc2e085ad10ba))) (q (q (w 0x3760f0871d0e1a 0x7440a58847002a 0x2c03d87210306 0x19c35d41998946) (w 0x1212033cac301ba 0xa0403386851192 0x17040c1819904f2 0x211c0e884f30d5e)) (q (w 0x128c0a5807b0e42 0x19e005801d0072 0x1574368816f02c1 0x199c31580bb093e) (w 0x69412386330b76 0x2b417b8041010e 0x16b4330857f0a82 0x1940e886af0b82)))) (q (q (q (w 0x1a4036807700e6 0x78c2fc803e80f7 0x9e413d80b704a6 0x207c193817b1296) (w 0x1e5c39a849f1602 0x1b403d879d0f46 0x74406a807300ee 0x16b4330857f0a82)) (q (w 0x30c01fc6af0b82 0x1408b80348187 0x8b40548003014e 0x242a9822b0c26) (w 0x1b3c3e283c10472 0x1dc03481650f36 0x1601f80c300ca 0x2fc22483cf132d))) (q (q (w 0x10dc17584ff08d6 0x61c1d183a5067a 0x16b43378661015a 0x1c8444287290e46) (w 0x5fc2ab400980ca 0xe3400984ff0a2a 0x1a1438b86ab1192 0x134417e88690012)) (q (w 0x22140e88b011172 0x19bc00287210e46 0xe403385ad0cc2 0x4aa002c00b003a) (w 0x14843608ac31316 0x1d8c395814b0852 0xf040c340358e22 0x4ac032898b122e))))))) (q (q (q (q (q (q (w 0x16b433080350ed2 0x7400287670e22 0x1600584a30072 0x12cc1d082fd032d) (w 0x19403b81110782 0x44c000894510d2 0x14593800b000a 0xa2c0f184e4803b)) (q (w 0xd62a088b1093e 0x1ac1d080070641 0xd403d83c11586 0x18cc33389450222) (w 0x91c434806500ee 0x74413c827b034a 0xa5c08980eb0002 0x1abc2e085ad0cc2))) (q (q (w 0x14005801d164e 0xcc25882a0800f 0x49200ec4a30e4e 0x76251801d04fe) (w 0x9e407285f90b99 0x1c7439981cd0962 0x1abc2e085ad0cc2 0xce0e8881f060e)) (q (w 0x1941d083c11289 0x207c38b82fd10d2 0x74400e87230916 0xa5c08980070e42) (w 0xb92002c00b000a 0x17340fd87490cc6 0x188a003c1d10946 0x2a9c005c04d0f9e)))) (q (q (q (w 0x29ec0d7827b016e 0x1c00980eb0d02 0x94406a81d100e6 0x183441c85c5000a) (w 0x17042d6885d0b92 0x1632003c06f0d5e 0x22dc14083f703e6 0x17040e8830b0026)) (q (w 0x762ba81310d5e 0x744ad81510dd9 0x1400381350a5a 0x28b2003c5c90c1a) (w 0x128c064401d837e 0x17140e880de806b 0x7ec01a87d91072 0x142518007003a))) (q (q (w 0xa1c0a68230800f 0x74400ecaa705c6 0x1c386871d0e42 0x1724306800504a2) (w 0x6c27e85ad10ba 0xd619380e6800f 0x89c580881f03fe 0x200c11883870286)) (q (w 0x1654171804d050e 0x1834030810d0af6 0x198442e85c90cf6 0x89a01cc1d10b5a) (w 0x68c26b813701ce 0x2c0419384ab03fe 0x74440f85ad0cc2 0x12c017859100cf))))) (q (q (q (q (w 0x19c0368a42805f 0x8c443481430422 0x2a9c171804d050e 0x21742e4867b0c1a) (w 0x20a025c1d10b5a 0x15fc025874d0f96 0x9440e88039005e 0xbe2d6866110ba)) (q (w 0xac4014810d0fb5 0x1f6455382e30516 0x19ec306802f0e8e 0x2d42b240298b92) (w 0x5c2fc824704f6 0x2c0426b823110d2 0x1c94391888503a2 0x944014871d0e42))) (q (q (w 0x17042d6866110ba 0x24a014c6af0d16 0x8bc17e83a5106e 0x1984440894d105e) (w 0x207a017c0650b5a 0x4cc1d2833d157a 0x1dbc0bb88ef1252 0x262c017876d021a)) (q (w 0x2a9c00682b100ca 0x1c443b5880b0ed2 0xa439587630ece 0x179c33d866f000e) (w 0x1e00285c90b5a 0x13a014c9090b59 0xae43cd81690966 0x73c0e484f100ca)))) (q (q (q (w 0xa455385550b8a 0x1412888390b9a 0x1f7439087c30e8e 0xebc14786ec805f) (w 0x128c01781fb0cc6 0xbc2938134805f 0x47c017c007000a 0x159c1e281b48073)) (q (w 0x27c2cf8ad5139a 0xe403088c50a4e 0x128c01787db0516 0xbe00380050376) (w 0x21c1218a2101d9 0x128c13281fb0cc6 0xe601785c90c1a 0xa1c15c87cf01c5))) (q (q (w 0x68c49c8aa714f6 0x16b442e81d104ca 0x40a027c4fd0092 0xe4027406781c2) (w 0xe6017800504a2 0x7ec144866301f5 0xbc25182651272 0xe601c81c10072)) (q (w 0x2314027c1fb04c9 0x1c251802f0072 0xe62f88a80805f 0x10e4149859b0396) (w 0x1d841cf8455067a 0x262c15c84b30782 0x1b04032807300da 0x94429080e9154e)))))) (q (q (q (q (q (w 0x1c443b1872b09fa 0x217441c86450bce 0x1c002876f0b5a 0x10a03dc02f0ece) (w 0x2b54032898b131a 0x7ec09a85770466 0x18446285270b3e 0xbc2d6885d00f6)) (q (w 0xbe00380050946 0x7f40ff81c90259 0x217401482350bbe 0x268404e40438b5a) (w 0x6cc06886330432 0x1c1415882b90dda 0x1fd45538289050e 0xf041d082fd1272))) (q (q (w 0x1dc034879b0d9e 0x18fc128804300ca 0x1f743e187471072 0x1c8400380050032) (w 0x4c203dc02f0fae 0xf0403780838702 0x1dc034879b0d9e 0x1d1c128804300ca)) (q (w 0x1c843eb807b0f86 0x10e0178007000a 0x1be100821105c1 0x18ac33480bb093e) (w 0x1dc2da85bb0bde 0x7442a0806700e6 0x1ee01e81a30afe 0x21e49c828906ad)))) (q (q (q (w 0xbf400486ab0026 0x21a403d8723103e 0x19842e4860d04ca 0x74435785c10b5a) (w 0x1c01780190086 0x6fc03d84788013 0x1834132886900c6 0x17042d686610b92)) (q (w 0x10c004858f0d5e 0x260178007000a 0x7fc0fe80b30395 0x217401482350bbe) (w 0x66357868b0b5a 0xbf42828133103d 0xf041cf83a1067a 0x64032898b122e))) (q (q (w 0x16b433785e704a2 0x202c38887670ec6 0x1c01780090ed2 0x2ccc0824007800a) (w 0x144c088833d0966 0x1940b180770c8a 0x994434883903f6 0x2614b84a3164e)) (q (w 0x494373814f153d 0x7ec42e85c10cc6 0x1c8413285ad0d5e 0x13f408984a30012) (w 0x61c3834009800e 0x44407683c1012e 0x7ec03280770486 0x744132886904f6))))) (q (q (q (q (w 0xa5c0758945164e 0x1abc2e085ad0cc2 0x1c9c2fb81248033 0xcc032871705fa) (w 0x744434848b103e 0x643908723110a 0x1c0898009052e 0x8641d74019800a)) (q (w 0x9ac0a0820c805f 0x233c27c815f01da 0x6fc00c80610232 0x1a00cc007000a) (w 0x6240034033964e 0x23bc0bc87168087 0x2214394848b1252 0x19ec44180430e46))) (q (q (w 0x642d6866f0b92 0xcc4348065052e 0xce00381130012 0xc1c39380670b71) (w 0x13425584d70366 0x1fc40f81ff1102 0x6a40ce82311602 0x184593810d03a2)) (q (w 0x217433085c10066 0x6400485ad0d5e 0x94400382970226 0x46c2a64005800a) (w 0xc32004c005000f 0x51c170403390fa 0x154406987050576 0x1ee417e80330026)))) (q (q (q (w 0x1b3c1e089030742 0x13f4004806500d2 0x1e6c3ee87470a82 0x26002811b0cba) (w 0x1c0b2808b0fb5 0x52c3ee80090f8a 0x1b52003c0050946 0x1a435e86cb020e)) (q (w 0x41c49787be8013 0xcf445c81a70952 0x240c1d0839f05fa 0x10402480090782) (w 0x3540328193136e 0x16b433088390c8a 0x1e82004c94b01c2 0x1b9439a8107083a))) (q (q (w 0x4c00487a30f2e 0x64c07580db01c2 0x197400380d51296 0x1e25180050236) (w 0xcf438d88f90871 0x1408d85130822 0x26390804f0946 0x32c009830b0315)) (q (w 0x144c19e835f04ee 0x22ec2fa81fb0cc6 0x172430684a3000a 0x20e432280090e2e) (w 0x1022019c0070e42 0x394153404180a2 0x104021c71d0e1a 0x10638b87210d56)))))))) (q (q (q (q (q (q (q (w 0x128c07f86630615 0x1d402080130382 0x2438b803300e2 0x191442886610b82) (w 0x20e42d686af0c7e 0x1e00280070e52 0x240c1cf82990ec1 0x19141e0816b00ca)) (q (w 0x20e43ae86c10b8a 0x1c443b7865d0a42 0x46c003872b0ec6 0xad402b4007800a) (w 0x2a9c02c80c9035e 0x1d1c3e187dd0fb2 0xce2e4860d09fa 0x10541a5849b07d9))) (q (q (w 0xe2020c4190616 0x13455386330572 0x217427e80410092 0x1944a580e10b5a) (w 0x1714340801302d6 0xe60e8811b1072 0x28c17081af0c45 0x74401c87970e6a)) (q (w 0x5ac070806d0066 0x128c32e894b0326 0x20e42e280050236 0x16b442e85c90c1a) (w 0xce00386af0b82 0xb840d782b901c5 0x1c8439481d10146 0x13f4019870d0e3a)))) (q (q (q (w 0x16b442e85c90c1a 0x258a019c6af0b82 0xb443fc87610532 0x34032898b122e) (w 0x1cac3b187110ede 0x1c41c86450066 0x1e002811b0946 0x6bc14182710c45)) (q (w 0x1f0c006c2e305c2 0x6bc00540338e8e 0xadc55380a314f6 0x18340c9803303a2) (w 0x17042d6885d0b92 0x3ac00980e10d5e 0x1408d80071296 0x17c40378230800f))) (q (q (w 0x1c3cc87350c66 0x2174070816b00da 0x16b44a585c50c1a 0x46c32e88390b92) (w 0x72003c4fd000a 0x21742e0800b8146 0x17242d686af0c1a 0x74438e870d09fa)) (q (w 0x1e00d80070e42 0x2c0440f84d501cd 0x22e401a84c08073 0x16b4330874d0042) (w 0xd440f402183a2 0xd63ce87351602 0x21742e4860d0065 0x46c4a581930b5a))))) (q (q (q (q (w 0x10401f81488083 0x1a2c08d894b0166 0xfe00280070d5e 0xfc01080a30095) (w 0x2cc036804103a2 0x46c32e894b02d6 0x170441c85c5000a 0xfe00386af0d16)) (q (w 0x3c1b1813905d5 0xe841d280530882 0x702007c3a30bee 0x3c3558013010e) (w 0x207c17e886900ca 0xfc39081d10e46 0x172007c007000a 0x1b441e080630106))) (q (q (w 0xf0435e403f8b1e 0xbf419383a101ce 0x198401f8b01103e 0xd201fc1d10b5a) (w 0x74401c403583a2 0xe43e3800a8073 0xd401f8021009a 0x194036803303a2)) (q (w 0x19740c9816b0166 0x183408d894b167e 0x181c41985c70b92 0x1abc345865f0bce) (w 0x24e40f4803a8017 0x2c04345801714f6 0x17340fe86af0cbe 0x179c30381d10146)))) (q (q (q (w 0x7442f385c7046a 0x1c3438e8723110a 0x3c2c7800b0e42 0x1e00d8007000a) (w 0x4c0b987970019 0x252c34080d701c2 0x183403b807300ca 0x171c02688330b92)) (q (w 0x50c311400b8bce 0x19ec3068aa7035e 0x362f385c70b92 0x32007c1d71615) (w 0x19c13d827904a6 0x171c026860700e6 0xbf41a640178bce 0xcf41b483a3068a))) (q (q (w 0x24ec33680930a02 0x19ec0ba824e8043 0xa0c30c40338b92 0x18bc0108359048a) (w 0x1cc03680650b6a 0x724117816700ee 0x8405c84048043 0x5c11780330a32)) (q (w 0x171c02688390c7e 0x1ef200bc1670bce 0x26f4048803388be 0x3c00980170b2a) (w 0x2c0b380650942 0x6c40d94017800e 0x11c37f40358cce 0x2bc08e87950006)))))) (q (q (q (q (q (w 0x43401a863302da 0x2a9c0d782830562 0x1e7c23b82e314f6 0x19ec30680770f2e) (w 0x171c02688330b92 0xe0b3811b0bce 0xa0c3dd859b0069 0x2a9c0d789bd0122)) (q (w 0x1f1c40182e314f6 0xc00780170fbe 0x1c25c804d0016 0x183403980650942) (w 0x179c2e385c90cf6 0x1f3c2fc82308007 0x9e4051828b050e 0xf0410b824e802f))) (q (q (w 0x2a9c00986d50042 0x71c117867114f6 0x171c0348073002e 0x128404285e70c0e) (w 0x3bc3df401782ce 0x2b3c078819b0ce2 0x2adc0e3828b1166 0x48c08e80670c32)) (q (w 0x46c0b38017016e 0x2142f3860700d2 0x1a042e140178942 0x862f388331296) (w 0x68c0d281a11539 0x171c0328021002e 0x1e8200bc5e70c0e 0x200a01cc07714f6)))) (q (q (q (w 0xc0428039002e 0x128400385c90c1a 0x3c0b881908007 0x179c2e38234801f) (w 0x9cc17c80e8802f 0x179c357868b002e 0x13c411a40178bbe 0xe00180168077)) (q (w 0x117c38d403f827a 0x7044de80910076 0xfc38b800f0e32 0x179c2e384a1000e) (w 0x1b9c03e403f8006 0x1ac59a84a1010a 0xfc020c0070006 0xc0208268807f))) (q (q (w 0x9c4072800c808f 0x17dc17e8409002a 0xa0c38d83af07aa 0xb8c4de80910db6) (w 0x3c38c81c112b6 0x1940208725008e 0x20e4306863f007e 0x1c001870d0b92)) (q (w 0x2cd2001c01b0942 0x1872006c06b14f6 0x1a2c108801d04de 0xa1c141860d0b8e) (w 0x179c55386af0052 0x12e453d89390b92 0x1c3427e858f002b 0xfe00380030e3a))))) (q (q (q (q (w 0x222006c00d04d1 0x13c422f404191ba 0x171c0eb801d0e32 0x179c0e082830c1a) (w 0x10438d89390b92 0x1c7401f8065001a 0x1c00184fd0e1a 0x1bfc07880f8801b)) (q (w 0x1e5430685d714c6 0xfe27185550136 0x11e1ad80c50a1d 0xc006803f000d) (w 0x10ac2b381b4807f 0x1cda024c5270b3e 0x238402480610a12 0x1dc34287a115da))) (q (q (w 0x1ac0068007007e 0x25c201fc0030a4e 0x98c19982a5021e 0x54c1b8823d0ae6) (w 0xfc04288d112b2 0x1c001806b0a4e 0x12600b800c807f 0x122025c45b0025)) (q (w 0x1e52027c00d0072 0x1b940b683af025e 0xa1c1448283006a 0x2a9c33d883302ce) (w 0x17242f3800b1272 0x1cd43cb857f0972 0x13c024875f00ee 0x340038003007e)))) (q (q (q (w 0x304097856a807f 0x1ba2027c1d70616 0x50c01a863307ae 0x18fc2e3867b009a) (w 0x179c2e482870506 0xd649c8aa71072 0x10401a85d50f79 0x4c05e804b00ca)) (q (w 0xc25c857f009e 0x10601f800d000e 0x19412588b31271 0xfc0068007002e) (w 0x29ec01a404b8082 0x12e40248595006b 0x4c020800d000e 0x3f438540498096))) (q (q (w 0x252c30b88c10f7e 0x3ac02481550bce 0xfc020804b0026 0x6c0038003001a) (w 0x7ec4e885608007 0x164c014823504de 0x16449c8aa70a2a 0x1abc34585e70b8e)) (q (w 0x1c343948725001b 0x1c00184b9002e 0xfe4d983ae8053 0x139c14782030db5) (w 0x1044e7871a8083 0x10638c88390c7e 0x171c01480870076 0xa600b80070bce))))))) (q (q (q (q (q (q (w 0xa401dc08b0e4d 0xa600180170e52 0x18cc13780b90bd1 0xa0c2c981b3003a) (w 0x185c2e3851f050e 0x2c02c8939154e 0x1e5c25c875f0bce 0xc2a024c0770e6a)) (q (w 0x1a1400384e71366 0x4c07580948097 0x1dc3d180490096 0x1c27e80290006) (w 0x102024c0290072 0x1c404387190086 0x1c5c41c885100ea 0x9a400380030e52))) (q (q (w 0x1ca401d80290092 0x162014c0030092 0x1d7c39a87a315ce 0x1c25c801700ee) (w 0x5a020c0290006 0x1c02086b30072 0x5e01484a10006 0x12e4392888700b1)) (q (w 0xa401cc70d000e 0x10600b80030e52 0x10401dc6b30075 0x1ca401484a1000e) (w 0x5200bc0170006 0x5627e87d30eaa 0x24e40d88283057d 0x185c53d81af05c2)))) (q (q (q (w 0x199c2e4867b0bce 0x12cc3e0812102da 0x194010811b02ce 0x1f4c3aa84b9002a) (w 0x563f388390b8a 0x20e42e280350919 0x128400780130fce 0x8d200ac4b9002a)) (q (w 0x12741e7856504e6 0x3ac009800f125a 0x177c2e3868b01ae 0x1d22014c5e70d5e) (w 0x1c00b81d70496 0xd4019404180ca 0x59c25980410026 0x19425c800b0236))) (q (q (w 0xce00380170052 0x71c08480670251 0xc6444a84cf074a 0x10b401b83df0cf2) (w 0x179c30388390b8a 0x1ef40c28398806f 0xd43d380370046 0x4c2e38167009a)) (q (w 0x128400785e70016 0xa403280730066 0xc00b80150972 0xb9421d400b800e) (w 0xf6c24e8a0d132e 0x42c1e783ef0322 0xc54294892d1036 0x36c0758013033e))))) (q (q (q (q (w 0x5c00585df01ae 0x1cf2007c0070006 0x10241ea87c10fea 0x10417e80131342) (w 0x46c0b3815d0966 0x20e4010863f10a2 0x1c00180170016 0x1a4039806d00ca)) (q (w 0x7bc013400b801e 0x77a007c67113c2 0x1284007801301d6 0x2e00380170016) (w 0x236c38d80b11039 0x1fca007c315127a 0x108c006813f00ca 0x179c30b870d0972))) (q (q (w 0x2c00380030e52 0x2c392801706aa 0x741378144801b 0xb8449c82b50b26) (w 0x179c2e3861700b2 0x3c38c800d0e36 0x1c3400b84b90e4a 0x1c00187290e3a)) (q (w 0x25fa006c4fd0016 0xa142f0866905da 0x160412c82bd03d2 0x1ffc2df88090b2e) (w 0x1934327846510da 0x1c9c09f805b0dee 0xd540fb838f115e 0x1c7438680170972)))) (q (q (q (w 0x2c00380030e52 0x3e006854109fa 0x22bc39386e71011 0xc003852911f2) (w 0x3c006800b002e 0x12e447c8610801b 0xc3868017070e 0x3438c84fd000e)) (q (w 0x36005800f0e36 0xc00587290072 0x1ca400684a10076 0x6c00180070016) (w 0x32c421400381e6 0xa003c003003e 0xfc250400b8312 0x107a006c4e7108a))) (q (q (w 0x4e2007c0cb02b6 0x210c1b282a507de 0x5607980048027 0xc00081d502ad) (w 0x45407640178196 0x204011401b8132 0xdfc06781b6803b 0x23c1d780a100aa)) (q (w 0xf0444a8ac312b2 0x16241918604803f 0x8606580af031a 0x177411f81f5149d) (w 0x78423740238156 0xbf417f84cd0036 0x120442f87eb049a 0x1924046802d067a)))))) (q (q (q (q (q (w 0x15fc02280650042 0xc14b800102fa 0x32c005871d0e1a 0x1b9c48c401b89a2) (w 0x1474023801b0e4e 0x19ec23f89490a2a 0x1c8c31b88510b8e 0x20e42f385c90656)) (q (w 0xa5c00387290ab2 0xc5818843128a 0xbf4201401b8016 0x18fc1ea81dd099a) (w 0x243401140219072 0x190a011c00102fa 0x91c1b8812711f2 0x12742af85650ace))) (q (q (w 0xf5438680010302 0x1abc345800b0e36 0x8a013c003052e 0x251401081bb0062) (w 0x9c032871b1606 0x171c022807100ea 0x145441c86370bce 0x13442e4867b1292)) (q (w 0x284c00d82970656 0x63c39281130e2e 0xeba010c00b0006 0x8401680a500be) (w 0x210c4a2817d004e 0x1454089818f1606 0x1942e4867b1292 0x171c022807500e2)))) (q (q (q (w 0x134441c86370bce 0x284c001801b0656 0x8600587170e4a 0x39422885890609) (w 0x3dc1d582151156 0x1a5c01087270dce 0xf5441c85c90c6e 0x4089801b0e36)) (q (w 0x1c743868003052e 0x2c50987170e4a 0x32c063401b81e6 0x26f400940218002) (w 0x3c00b83490942 0x3e0018843128a 0x4ec32480cd005d 0x23b423185db112a))) (q (q (w 0x2c0c421894501e2 0x402009c00b0006 0x247c19e8493074a 0x18fc009872911f2) (w 0x1c6c1ea883910a2 0xc14b800b001e 0xe6417e83968027 0x251400984a1003a)) (q (w 0xa5c00788390c7e 0x1792007c0f30006 0x85c31485470762 0x1c4d882bf097e) (w 0x137c26e872904ba 0xb7448c85851156 0x1c3408986e70b0e 0x20e431f818f0e3a))))) (q (q (q (q (w 0x1a5c33d85e70c2e 0xa5c39383870b92 0x3c079800b0006 0x2c39284b90036) (w 0x210c0108014800f 0x1c0058003001f 0x1e407289ce8027 0x4ec01e871b0022)) (q (w 0x1443482650196 0x654421870d0226 0xc14b88390c7e 0xe1c00580070e42) (w 0x562002c0f30026 0x161439485670232 0x3cc25840079232 0x1a5c0068727000e))) (q (q (w 0x1a000c0010b92 0x1c9c37385c90d2e 0x210c5818001003e 0xc0be8005128a) (w 0x3c000c0f30016 0x61a006c0030016 0x2406c8723114a 0x3cc01281130032)) (q (w 0x197c41c86451086 0x2c00087210d5e 0x2514002800d0782 0x1b9c00340098006) (w 0x3400487270056 0x1400085c90d2e 0x3d400580031086 0x0)))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h24 h29 h32 h48 h55 h57 h59 h61 h95 h96 h97 h108 h112
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1048 u29 29),Z2185,Z3561⟩,⟨Z333,Z1394,(R u63 (R u48 Z2390 48) 63),Z3830⟩,⟨Z551,Z1754,(R (R Z2722 u55 55) u61 61),Z3950⟩,⟨(R u32 Z783 32),(R u98 Z1949 98),(R (R (R Z3092 u44 44) u59 59) u64 64),(R Z4061 u29 29)⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1109 82),(R u108 Z2269 108),Z3637⟩,⟨Z399,Z1436,Z2511,Z3868⟩,⟨Z622,(R Z1796 u97 97),Z2776,Z3975⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2009 u111 111) u119 119),Z3223,Z4112⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1233 u87 87) u96 96),Z2311,Z3733⟩,⟨(R u65 Z443 65),Z1532,(R (R Z2616 u55 55) u59 59),Z3901⟩,⟨Z664,Z1866,Z2859,Z4002⟩,⟨(R u82 Z912 82),Z2047,Z3333,Z4132⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1323 82),(R u48 Z2343 48),Z3789⟩,⟨Z524,(R (R u32 (R (R Z1630 u24 24) u31 31) 32) u64 64),Z2670,(R Z3924 u29 29)⟩,⟨Z725,(R Z1901 u97 97),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4040⟩,⟨Z970,Z2103,Z3488,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1070 u87 87),(R Z2196 u59 59),Z3602⟩,⟨(R Z347 u87 87),(R u32 Z1400 32),(R u63 Z2398 63),Z3835⟩,⟨Z564,Z1768,Z2736,Z3957⟩,⟨(R u48 (R u32 Z787 32) 48),Z1959,(R u108 Z3111 108),Z4083⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1119 82),(R (R u108 Z2274 108) u112 112),Z3644⟩,⟨Z403,(R u95 Z1475 95),(R u34 (R u18 Z2551 18) 34),Z3880⟩,⟨(R Z643 u29 29),(R u34 Z1811 34),Z2782,Z3980⟩,⟨(R u82 (R u65 Z859 65) 82),(R u48 Z2016 48),(R (R Z3227 u125 125) u128 128),Z4117⟩⟩,⟨⟨(R u65 Z225 65),(R Z1256 u29 29),(R (R Z2325 u111 111) u125 125),Z3756⟩,⟨(R u65 Z452 65),Z1536,(R (R Z2642 u119 119) u123 123),Z3908⟩,⟨Z701,Z1880,(R (R (R Z2884 u24 24) u55 55) u64 64),Z4006⟩,⟨(R u23 Z922 23),(R Z2061 u112 112),Z3341,Z4144⟩⟩,⟨⟨(R u23 Z308 23),(R u82 Z1332 82),Z2361,Z3800⟩,⟨Z530,(R u34 (R u1 Z1668 1) 34),Z2679,Z3930⟩,⟨(R Z747 u31 31),(R u34 Z1911 34),(R u57 Z2966 57),Z4045⟩,⟨(R u18 Z985 18),(R u34 Z2122 34),Z3496,Z4167⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1081 18),Z2211,Z3616⟩,⟨(R Z378 u24 24),(R u32 Z1407 32),(R u48 Z2450 48),Z3848⟩,⟨(R u108 Z598 108),Z1779,(R Z2751 u125 125),Z3964⟩,⟨(R u48 Z795 48),(R Z1982 u55 55),Z3194,Z4101⟩⟩,⟨⟨Z184,(R (R (R (R u23 Z1151 23) u24 24) u31 31) u55 55),Z2283,Z3670⟩,⟨(R u1 Z417 1),Z1500,(R u98 (R u82 Z2577 82) 98),Z3884⟩,⟨Z650,(R u98 Z1829 98),Z2789,(R Z3986 u29 29)⟩,⟨(R u18 Z890 18),(R u48 Z2025 48),Z3318,Z4122⟩⟩,⟨⟨(R u65 Z237 65),Z1288,(R u48 Z2330 48),Z3761⟩,⟨Z497,(R Z1548 u96 96),Z2647,Z3913⟩,⟨Z705,Z1887,(R (R Z2907 u119 119) u128 128),Z4013⟩,⟨(R u23 Z935 23),(R u57 Z2067 57),Z3427,Z4150⟩⟩,⟨⟨(R u23 Z316 23),Z1349,Z2365,Z3809⟩,⟨Z539,(R u98 Z1735 98),Z2690,Z3936⟩,⟨(R u95 Z753 95),(R u98 Z1932 98),Z2991,(R Z4051 u29 29)⟩,⟨(R u82 Z1007 82),(R u98 Z2148 98),Z3524,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1095 18),(R u108 Z2257 108),Z3620⟩,⟨Z385,Z1423,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3860⟩,⟨Z612,Z1791,Z2757,Z3970⟩,⟨Z808,Z1997,(R (R Z3199 u61 61) u64 64),Z4107⟩⟩,⟨⟨(R u1 Z199 1),Z1224,(R Z2300 u61 61),Z3703⟩,⟨(R u1 Z424 1),(R u32 Z1515 32),Z2594,Z3896⟩,⟨Z654,(R u108 (R u98 Z1840 98) 108),Z2799,Z3995⟩,⟨(R u82 Z906 82),Z2040,Z3325,Z4127⟩⟩,⟨⟨Z275,(R u18 Z1299 18),Z2337,Z3765⟩,⟨Z517,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2655,Z3918⟩,⟨Z720,Z1894,(R u57 Z2920 57),(R Z4034 u29 29)⟩,⟨Z952,(R u57 Z2083 57),Z3463,Z4154⟩⟩,⟨⟨Z322,(R (R Z1366 u31 31) u59 59),(R Z2377 u112 112),Z3823⟩,⟨Z545,(R u98 Z1742 98),Z2697,Z3942⟩,⟨(R u95 Z767 95),(R u98 Z1942 98),(R Z3013 u121 121),(R Z4057 u29 29)⟩,⟨(R u82 Z1012 82),(R u108 (R u98 Z2157 98) 108),Z3543,(R u82 Z1012 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1057,(R (R Z2191 u44 44) u59 59),Z3572⟩,⟨Z335,(R u32 Z1395 32),(R u63 (R u48 Z2392 48) 63),Z3831⟩,⟨Z554,Z1763,(R (R Z2724 u55 55) u61 61),Z3954⟩,⟨(R u48 Z784 48),(R u98 Z1950 98),(R (R Z3093 u59 59) u64 64),(R Z4063 u29 29)⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1113 82),(R (R u108 Z2270 108) u112 112),Z3639⟩,⟨Z400,Z1440,(R (R Z2538 u97 97) u121 121),Z3873⟩,⟨Z631,Z1799,Z2778,Z3976⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2010 u111 111) u119 119),(R (R Z3224 u125 125) u128 128),Z4113⟩⟩,⟨⟨(R u1 Z212 1),Z1235,Z2320,Z3735⟩,⟨(R u65 Z446 65),Z1533,(R (R Z2619 u55 55) u59 59),(R Z3902 u29 29)⟩,⟨Z670,Z1867,(R (R Z2880 u55 55) u64 64),Z4003⟩,⟨(R u82 Z914 82),Z2053,Z3335,Z4141⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1325 82),(R u48 Z2344 48),Z3792⟩,⟨Z525,(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64),Z2671,Z3926⟩,⟨Z726,(R Z1903 u97 97),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4042⟩,⟨(R u18 Z972 18),(R (R Z2114 u97 97) u121 121),Z3491,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1071 u87 87),(R u108 Z2198 108),Z3613⟩,⟨(R Z349 u87 87),(R u32 Z1401 32),(R u63 Z2399 63),Z3837⟩,⟨Z565,Z1769,(R (R Z2747 u119 119) u125 125),Z3959⟩,⟨(R u48 Z790 48),Z1965,(R u108 Z3113 108),Z4088⟩⟩,⟨⟨Z139,(R u82 Z1120 82),(R (R u108 Z2275 108) u112 112),Z3651⟩,⟨Z404,(R u95 Z1476 95),(R u34 (R u18 Z2557 18) 34),Z3881⟩,⟨Z645,(R u98 Z1826 98),Z2783,Z3983⟩,⟨(R u82 (R u65 Z862 65) 82),Z2017,(R Z3229 u128 128),Z4118⟩⟩,⟨⟨(R u65 Z231 65),(R Z1283 u121 121),(R (R Z2326 u111 111) u125 125),Z3758⟩,⟨Z455,Z1545,(R Z2643 u119 119),Z3910⟩,⟨Z702,Z1881,Z2898,Z4008⟩,⟨(R u23 Z924 23),(R Z2062 u112 112),Z3384,Z4145⟩⟩,⟨⟨(R u23 Z310 23),(R u82 Z1334 82),Z2362,Z3801⟩,⟨Z531,(R u34 (R u1 Z1669 1) 34),Z2680,Z3933⟩,⟨(R Z748 u31 31),(R u34 Z1916 34),(R u57 Z2968 57),Z4046⟩,⟨(R u82 Z997 82),(R u34 Z2125 34),Z3505,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u18 Z1083 18),(R (R Z2222 u111 111) u123 123),Z3617⟩,⟨Z380,(R u32 Z1411 32),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3849⟩,⟨(R u108 Z606 108),Z1780,(R (R Z2752 u119 119) u125 125),(R Z3965 u29 29)⟩,⟨(R u48 (R u32 Z796 32) 48),(R Z1983 u55 55),Z3195,Z4103⟩⟩,⟨⟨Z185,(R (R (R (R u23 Z1153 23) u24 24) u31 31) u55 55),Z2294,Z3680⟩,⟨(R u1 Z420 1),(R u32 Z1512 32),(R u98 (R u82 Z2583 82) 98),Z3885⟩,⟨Z651,(R u108 (R u98 Z1836 98) 108),Z2793,Z3991⟩,⟨(R u18 (R Z900 u2 2) 18),(R u48 Z2028 48),Z3319,Z4123⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1290 18),(R u48 Z2331 48),Z3762⟩,⟨Z498,(R u127 (R u95 Z1592 95) 127),Z2652,Z3914⟩,⟨Z706,Z1888,(R (R Z2909 u119 119) u128 128),Z4014⟩,⟨(R u23 Z936 23),(R u57 Z2070 57),Z3445,Z4151⟩⟩,⟨⟨(R u23 Z317 23),Z1355,Z2374,Z3810⟩,⟨Z542,(R u98 Z1736 98),Z2691,Z3938⟩,⟨(R u95 Z756 95),(R u98 Z1936 98),Z3003,(R Z4053 u29 29)⟩,⟨(R u82 Z1008 82),(R u98 Z2151 98),Z3536,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1103 82),(R u108 Z2258 108),Z3632⟩,⟨Z387,Z1424,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3861⟩,⟨Z618,Z1792,Z2762,Z3971⟩,⟨Z814,(R (R Z2005 u111 111) u119 119),(R (R Z3200 u61 61) u64 64),Z4108⟩⟩,⟨⟨(R u1 Z205 1),Z1227,(R Z2302 u61 61),Z3716⟩,⟨(R u1 Z426 1),(R u32 Z1516 32),Z2598,Z3897⟩,⟨Z657,(R u98 Z1841 98),Z2802,Z3996⟩,⟨(R u82 Z907 82),Z2041,Z3327,Z4128⟩⟩,⟨⟨Z277,(R u18 Z1303 18),Z2339,Z3773⟩,⟨Z518,(R u32 Z1618 32),Z2656,Z3919⟩,⟨Z721,Z1898,(R u57 Z2922 57),Z4036⟩,⟨Z963,Z2086,Z3464,Z4156⟩⟩,⟨⟨Z328,(R (R Z1367 u31 31) u59 59),(R Z2381 u112 112),Z3826⟩,⟨Z546,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2699,Z3944⟩,⟨(R Z772 u111 111),(R u98 Z1943 98),(R Z3015 u121 121),(R Z4058 u29 29)⟩,⟨Z1023,(R u108 (R u98 Z2158 98) 108),Z3553,Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1058,(R (R Z2193 u44 44) u59 59),Z3575⟩,⟨Z341,Z1398,(R u63 Z2394 63),Z3832⟩,⟨Z556,Z1764,(R (R Z2726 u55 55) u61 61),Z3955⟩,⟨(R u32 Z785 32),Z1955,(R (R (R Z3094 u44 44) u59 59) u64 64),(R Z4064 u29 29)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1114 82),(R (R u108 Z2271 108) u112 112),Z3641⟩,⟨Z401,(R Z1441 u96 96),(R (R Z2539 u97 97) u121 121),Z3874⟩,⟨Z633,(R u34 Z1800 34),Z2779,Z3977⟩,⟨(R u18 (R u1 Z838 1) 18),Z2011,(R (R Z3225 u125 125) u128 128),Z4114⟩⟩,⟨⟨(R u1 Z213 1),(R u57 Z1239 57),(R (R Z2323 u111 111) u125 125),Z3739⟩,⟨(R u65 Z449 65),Z1534,(R (R Z2620 u55 55) u59 59),Z3906⟩,⟨Z671,Z1874,(R (R (R Z2881 u24 24) u55 55) u64 64),Z4004⟩,⟨(R u82 (R Z916 u66 66) 82),Z2056,Z3337,Z4142⟩⟩,⟨⟨Z300,(R u82 Z1329 82),(R u48 Z2345 48),Z3793⟩,⟨Z528,(R u34 (R u1 Z1663 1) 34),Z2673,Z3928⟩,⟨Z729,Z1905,(R (R (R u57 Z2938 57) u59 59) u61 61),Z4043⟩,⟨(R u18 Z974 18),(R (R Z2115 u97 97) u121 121),Z3493,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1072 u87 87),(R u108 Z2200 108),Z3614⟩,⟨Z353,Z1403,(R u63 Z2401 63),Z3841⟩,⟨Z593,Z1777,(R (R Z2748 u119 119) u125 125),Z3961⟩,⟨(R u48 Z792 48),Z1971,(R (R Z3119 u123 123) u128 128),Z4095⟩⟩,⟨⟨Z172,(R u82 Z1121 82),Z2276,Z3661⟩,⟨Z405,(R u95 Z1487 95),(R u34 (R u18 Z2560 18) 34),Z3882⟩,⟨Z646,(R u108 (R u98 Z1827 98) 108),Z2787,Z3984⟩,⟨(R u82 (R u65 Z864 65) 82),(R u48 Z2019 48),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4119⟩⟩,⟨⟨(R u65 Z232 65),(R Z1285 u121 121),(R (R Z2328 u111 111) u125 125),Z3759⟩,⟨Z486,Z1546,(R (R Z2645 u119 119) u123 123),Z3911⟩,⟨Z703,Z1882,Z2904,Z4009⟩,⟨Z926,(R Z2063 u112 112),Z3385,Z4146⟩⟩,⟨⟨(R u23 Z314 23),Z1341,Z2363,Z3803⟩,⟨Z532,(R u34 Z1719 34),Z2681,Z3934⟩,⟨(R Z749 u31 31),(R u34 Z1917 34),(R u57 Z2969 57),Z4048⟩,⟨(R u82 Z998 82),(R u34 Z2134 34),Z3517,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1093 18),(R u108 Z2252 108),Z3618⟩,⟨Z382,(R u32 Z1412 32),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3854⟩,⟨(R u108 Z607 108),Z1789,Z2753,Z3967⟩,⟨(R u48 (R u32 Z797 32) 48),(R Z1984 u55 55),Z3197,Z4104⟩⟩,⟨⟨(R Z191 u66 66),(R (R (R (R u23 Z1154 23) u24 24) u31 31) u55 55),(R Z2297 u61 61),Z3684⟩,⟨(R u1 Z421 1),(R u32 Z1513 32),(R u98 (R u82 Z2586 82) 98),Z3886⟩,⟨Z652,(R u98 Z1837 98),Z2794,Z3993⟩,⟨(R u82 Z901 82),(R u48 Z2029 48),Z3321,Z4125⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1293 18),(R u48 Z2332 48),Z3763⟩,⟨(R Z509 u66 66),(R u127 (R u95 Z1595 95) 127),Z2653,Z3916⟩,⟨Z718,Z1892,(R (R Z2910 u119 119) u128 128),Z4015⟩,⟨Z941,(R u57 Z2076 57),Z3452,Z4152⟩⟩,⟨⟨(R u23 Z319 23),(R (R Z1363 u31 31) u59 59),Z2375,Z3813⟩,⟨Z543,(R u98 Z1737 98),Z2692,Z3939⟩,⟨(R u95 Z758 95),(R u98 Z1937 98),Z3004,(R Z4054 u29 29)⟩,⟨(R u82 Z1009 82),(R u98 Z2152 98),Z3540,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1107 82),(R u108 Z2259 108),Z3633⟩,⟨Z389,Z1428,Z2488,Z3864⟩,⟨Z619,(R Z1794 u97 97),Z2767,Z3973⟩,⟨(R (R Z826 u96 96) u112 112),(R Z2006 u111 111),(R (R Z3201 u61 61) u64 64),Z4109⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1229 u87 87) u96 96),Z2307,Z3719⟩,⟨(R u65 Z437 65),Z1520,Z2604,Z3898⟩,⟨Z659,Z1852,Z2804,Z3997⟩,⟨(R u82 Z909 82),Z2043,Z3328,Z4129⟩⟩,⟨⟨Z287,(R u18 Z1306 18),(R u48 Z2341 48),Z3784⟩,⟨Z519,(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),Z2664,Z3921⟩,⟨Z723,(R Z1899 u97 97),(R u57 Z2932 57),Z4038⟩,⟨(R Z964 u87 87),Z2091,Z3465,Z4157⟩⟩,⟨⟨Z330,(R u95 Z1372 95),(R u63 (R u48 Z2385 48) 63),Z3828⟩,⟨Z547,Z1746,Z2700,(R Z3945 u29 29)⟩,⟨Z777,(R u98 Z1944 98),(R Z3016 u121 121),(R Z4059 u29 29)⟩,⟨(R u23 Z1027 23),(R u98 Z2160 98),Z3559,(R u23 Z1027 23)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1069,(R (R Z2195 u44 44) u59 59),Z3579⟩,⟨Z344,(R u32 Z1399 32),(R u63 Z2396 63),Z3833⟩,⟨Z558,Z1766,Z2732,Z3956⟩,⟨(R u48 Z786 48),Z1958,(R (R (R Z3096 u44 44) u59 59) u64 64),Z4081⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1115 82),(R (R u108 Z2272 108) u112 112),Z3642⟩,⟨Z402,(R Z1442 u96 96),Z2541,Z3875⟩,⟨(R Z639 u29 29),(R u34 Z1802 34),Z2781,Z3979⟩,⟨(R u18 (R u1 Z840 1) 18),(R u48 Z2013 48),(R (R Z3226 u125 125) u128 128),Z4116⟩⟩,⟨⟨(R u65 Z221 65),(R u57 Z1251 57),(R Z2324 u111 111),Z3745⟩,⟨(R u65 Z450 65),Z1535,(R (R Z2641 u119 119) u123 123),Z3907⟩,⟨Z695,Z1875,(R (R (R Z2883 u24 24) u55 55) u64 64),Z4005⟩,⟨Z917,(R Z2059 u112 112),Z3339,Z4143⟩⟩,⟨⟨(R u23 Z306 23),(R u82 Z1331 82),Z2354,Z3799⟩,⟨Z529,(R u34 (R u1 Z1666 1) 34),Z2678,Z3929⟩,⟨Z735,(R u34 Z1910 34),Z2965,Z4044⟩,⟨(R u18 Z984 18),Z2117,Z3495,Z4164⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1076,(R u108 Z2205 108),Z3615⟩,⟨(R Z377 u24 24),Z1404,(R u63 Z2402 63),Z3847⟩,⟨(R u108 Z595 108),Z1778,(R (R Z2750 u119 119) u125 125),Z3962⟩,⟨(R u48 (R u32 Z793 32) 48),(R Z1979 u55 55),Z3177,Z4099⟩⟩,⟨⟨Z175,(R u23 Z1141 23),Z2281,Z3665⟩,⟨Z406,(R Z1498 u125 125),(R u34 (R u18 Z2561 18) 34),Z3883⟩,⟨Z648,(R u98 Z1828 98),Z2788,(R Z3985 u29 29)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u48 Z2020 48),Z3317,Z4120⟩⟩,⟨⟨(R u65 Z233 65),(R Z1286 u121 121),Z2329,Z3760⟩,⟨Z491,(R Z1547 u96 96),(R (R Z2646 u119 119) u123 123),Z3912⟩,⟨Z704,Z1886,(R (R Z2906 u119 119) u128 128),Z4010⟩,⟨(R u23 Z934 23),Z2064,Z3397,Z4149⟩⟩,⟨⟨Z315,Z1343,Z2364,Z3806⟩,⟨Z534,(R u34 (R Z1729 u2 2) 34),Z2682,Z3935⟩,⟨(R Z750 u31 31),(R u34 Z1922 34),(R u57 Z2971 57),Z4049⟩,⟨(R u82 Z1000 82),(R u108 (R u98 Z2145 98) 108),Z3521,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1094 18),(R u108 Z2253 108),Z3619⟩,⟨Z383,(R u32 Z1413 32),(R (R u48 Z2459 48) u64 64),Z3858⟩,⟨(R u108 Z609 108),Z1790,Z2755,Z3969⟩,⟨Z805,Z1985,(R (R Z3198 u61 61) u64 64),Z4106⟩⟩,⟨⟨Z194,(R (R (R u23 Z1155 23) u31 31) u55 55),(R Z2299 u61 61),Z3686⟩,⟨(R u1 Z423 1),(R u32 Z1514 32),(R u98 (R u82 Z2587 82) 98),Z3895⟩,⟨Z653,(R u108 (R u98 Z1839 98) 108),Z2795,Z3994⟩,⟨(R u82 Z903 82),(R u48 Z2031 48),Z3323,Z4126⟩⟩,⟨⟨Z244,(R u18 Z1297 18),(R u48 Z2333 48),Z3764⟩,⟨Z512,(R u127 (R u95 Z1598 95) 127),Z2654,Z3917⟩,⟨Z719,Z1893,(R Z2911 u128 128),Z4016⟩,⟨Z951,(R u57 Z2080 57),Z3460,Z4153⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z1364 u31 31) u59 59),(R Z2376 u112 112),Z3816⟩,⟨Z544,(R u98 Z1739 98),Z2696,Z3940⟩,⟨(R u95 Z764 95),(R u98 Z1938 98),Z3010,(R Z4055 u29 29)⟩,⟨(R u82 Z1011 82),(R u108 (R u98 Z2154 98) 108),Z3542,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1108 82),(R u108 Z2265 108),Z3635⟩,⟨Z395,Z1430,(R u57 Z2499 57),Z3866⟩,⟨Z620,(R Z1795 u97 97),Z2768,Z3974⟩,⟨Z830,(R (R Z2008 u111 111) u119 119),Z3220,Z4110⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1232 u87 87) u96 96),Z2309,Z3722⟩,⟨(R u65 Z441 65),(R Z1525 u29 29),(R (R Z2615 u55 55) u59 59),Z3899⟩,⟨Z663,Z1854,Z2805,Z3998⟩,⟨(R u82 Z910 82),Z2044,Z3331,Z4131⟩⟩,⟨⟨Z288,(R u82 Z1319 82),(R u48 Z2342 48),Z3787⟩,⟨Z522,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2665,Z3923⟩,⟨Z724,(R Z1900 u97 97),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4039⟩,⟨(R Z966 u87 87),Z2097,Z3467,Z4158⟩⟩,⟨⟨Z331,(R Z1391 u123 123),(R u63 (R u48 Z2388 48) 63),Z3829⟩,⟨Z548,Z1751,(R (R Z2721 u55 55) u61 61),Z3949⟩,⟨(R u48 Z781 48),(R u98 Z1948 98),Z3071,(R Z4060 u29 29)⟩,⟨(R u23 Z1039 23),Z2170,Z3560,(R u23 Z1039 23)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
