import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2570493 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15436374118) (lf 90119) (lf 90119)) (lf 30239724199943) (lf 35738222010417) (lf 128108608643271)) (node (node (lf 2080497675) (lf 15369683030) (lf 2080497675) (lf 2080497675)) (lf 7315267629) (lf 99740291233316286277107722) (lf 63228563054643)) (node (lf 100615582834835) (lf 133602810945683) (lf 1089988771796639890) (lf 3277079)) (node (lf 103914386186389) (lf 106115288719541) (lf 50583642456138) (lf 10939990040))) (node (node (node (lf 9597689991) (lf 126455514972206) (lf 9597689991) (lf 9597689991)) (lf 1384489) (lf 680003) (lf 136904835915977)) (node (node (lf 14027202721) (lf 15705350250) (lf 14027202721) (lf 14027202721)) (lf 26941189349391) (lf 7315628109) (lf 7852679253)) (node (lf 119307817394327) (lf 7852204085) (lf 16443449557) (lf 3326247)) (node (lf 18144022421519) (lf 7084382990303170461848) (lf 6241869909) (lf 10469269532))) (node (node (node (lf 1138699) (lf 136351656640566) (lf 1138699) (lf 1138699)) (lf 12416524425) (lf 5839052807) (lf 59380809351210)) (node (node (lf 12013707411) (lf 136355683172466) (lf 12013707411) (lf 12013707411)) (lf 11879702701) (lf 5369315398) (lf 66527500640313)) (node (lf 17044376608779) (lf 31339772796951) (lf 118761685926086) (lf 3178821)) (node (lf 10625612834976808796184) (lf 102816351084699) (lf 6241787937) (lf 1335326))) (node (node (node (lf 13624500363) (lf 15369502784) (lf 13624500363) (lf 13624500363)) (lf 96218878664843) (lf 14564270279) (lf 1067481769849749676)) (node (lf 954862087519248530) (lf 1466419) (lf 63227757748243) (lf 7785513052)) (node (lf 120407060603019) (lf 1515577) (lf 5973286937) (lf 3342691)) (node (lf 827445) (lf 4094124061) (lf 827491) (lf 11678277678)))) (node (node (node (node (lf 1335431) (lf 1966243) (lf 1335431) (lf 1335431)) (lf 88858040197222780681601030) (lf 35738154893360) (lf 15504007367)) (node (node (lf 3154239495) (lf 133055269191766) (lf 3154239495) (lf 3154239495)) (lf 12684992683) (lf 129207314768011) (lf 63228495937586)) (node (lf 118209782161559) (lf 133603213598867) (lf 5973385299) (lf 3326235)) (node (lf 103914654638221) (lf 106115288719513) (lf 121510733439131) (lf 105563317338136))) (node (node (node (lf 10134610055) (lf 136351119769646) (lf 10134610055) (lf 10134610055)) (lf 7046766631) (lf 1679561) (lf 132506789159081)) (node (node (lf 936845490254889100) (lf 16242221170) (lf 936845490254889100) (lf 936845490254889100)) (lf 26391433527310) (lf 15906480331) (lf 112434528969722038816768052)) (node (lf 119307817394325) (lf 12685058227) (lf 16443416725) (lf 3178801)) (node (lf 17594266599438) (lf 1531963) (lf 6241820701) (lf 102265050841116))) (node (node (node (lf 2885902347) (lf 119859250413626) (lf 2885902347) (lf 2885902347)) (lf 1400875) (lf 118210990497927) (lf 15772442827)) (node (lf 14161207443) (lf 132503030849705) (lf 1712209) (lf 66527433523256)) (node (lf 32437673615379) (lf 30790016974870) (lf 118211594469526) (lf 3293509)) (node (lf 12953329817) (lf 103366643761306) (lf 6174670880) (lf 12885426206))) (node (node (node (lf 11610988683) (lf 133053792796736) (lf 11610988683) (lf 11610988683)) (lf 102816082649227) (lf 15638077641) (lf 1925351)) (node (lf 30238650343447) (lf 32439284424723) (lf 102158438020455122562727954) (lf 3162371)) (node (lf 837755303000948874) (lf 35737953558553) (lf 119311441764505) (lf 3342697)) (node (lf 1482915) (lf 4362575901) (lf 1876195) (lf 12483584058)))) (node (node (node (node (lf 89070240874630) (lf 16644333688) (lf 89070240874630) (lf 89070240874630)) (lf 100616656707719) (lf 869298094524989600) (lf 1044962122311188646)) (node (node (lf 95667109314694) (lf 126458467762266) (lf 95667109314694) (lf 95667109314694)) (lf 11879686285) (lf 128657491845258) (lf 133605898215603)) (node (lf 963853893275631750) (lf 8929061900174174208146) (lf 5973385237) (lf 3227941)) (node (lf 121508719730829) (lf 136901614297241) (lf 120960977617050) (lf 10201374744))) (node (node (node (lf 13355901063) (lf 117659958689846) (lf 13355901063) (lf 13355901063)) (lf 7046897705) (lf 1876173) (lf 9150634525732254580904)) (node (node (lf 1812111379) (lf 16108011622) (lf 1812111379) (lf 1812111379)) (lf 11745452199) (lf 14027432077) (lf 1117027414004498644)) (node (lf 119309428007049) (lf 12416622741) (lf 48934106488855) (lf 3277107)) (node (lf 35736342749213) (lf 32439015923739) (lf 121510733455517) (lf 10469810204))) (node (node (node (lf 10403029131) (lf 128655343566906) (lf 10403029131) (lf 10403029131)) (lf 32438747488267) (lf 5436416071) (lf 1062978719843958954)) (node (lf 7748434236364146507923) (lf 12953460909) (lf 16174948553) (lf 136905574121688)) (node (lf 50031738740763) (lf 101717107957911) (lf 5973401673) (lf 3342667)) (node (lf 352291) (lf 35738222026805) (lf 106993846205060452603936802) (lf 827422))) (node (node (node (lf 112711552835723) (lf 1876035) (lf 112711552835723) (lf 112711552835723)) (lf 8633859947400709554314) (lf 8560262142083443769480) (lf 16175145169)) (node (lf 47830836371475) (lf 92484965266054652776169490) (lf 133605361361107) (lf 3260675)) (node (lf 981886983751221386) (lf 35737953542169) (lf 136903762026649) (lf 3309941)) (node (lf 1482925) (lf 103916399665309) (lf 1892455) (lf 14362001443)))) (node (node (node (node (lf 2617368583) (lf 117659421818926) (lf 2617368583) (lf 2617368583)) (lf 127005875298439) (lf 106115221553312) (lf 13282128667113555558440)) (node (node (lf 11879440521) (lf 136354072559706) (lf 11879440521) (lf 11879440521)) (lf 15906218125) (lf 7315497035) (lf 133605831098546)) (node (lf 3246879176145877778440) (lf 4094074931) (lf 14832804051) (lf 3162407)) (node (lf 8117414157133615939724) (lf 106115288604825) (lf 6241869909) (lf 16107372568))) (node (node (node (lf 11342651529) (lf 126456051843126) (lf 11342651529) (lf 11342651529)) (lf 15637749927) (lf 5839069255) (lf 59930565173291)) (node (node (lf 3422773267) (lf 133056611369066) (lf 3422773267) (lf 3422773267)) (lf 35737416622121) (lf 5436432455) (lf 2039929)) (node (lf 7969822190145161576584) (lf 16443154581) (lf 48384350666774) (lf 3211577)) (node (lf 4362346527) (lf 32438948806682) (lf 121510666272924) (lf 16107405340))) (node (node (node (lf 11476787339) (lf 12885450816) (lf 11476787339) (lf 11476787339)) (lf 90067113590792198824411146) (lf 7047094345) (lf 13429720636300764741676)) (node (lf 117108257235091) (lf 132504104607913) (lf 63227757764691) (lf 136904768684216)) (node (lf 85232590957988797898440714) (lf 101167352135830) (lf 66526426882073) (lf 3342675)) (node (lf 1400995) (lf 33539064504349) (lf 1053968771944571042) (lf 1966110))) (node (node (node (lf 112711552966797) (lf 16241279043) (lf 112711552966797) (lf 112711552966797)) (lf 4094009387) (lf 7181393995) (lf 1085497268139327664)) (node (lf 47832447049751) (lf 100617462112403) (lf 133605092909203) (lf 3350935)) (node (lf 3394471143134332092428) (lf 66524816023577) (lf 1117012018962530456) (lf 3219847)) (node (lf 1368103) (lf 864795044787683500) (lf 57181517660198) (lf 1876003))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15704342563) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628540203047) (lf 35738222010401) (lf 15638257863)) (node (node (lf 3154239499) (lf 126458199326806) (lf 3154239499) (lf 3154239499)) (lf 7315365933) (lf 129207314784459) (lf 63779392733266)) (node (lf 118207768879251) (lf 102816619585683) (lf 1089990970819895442) (lf 3244315)) (node (lf 121506572230805) (lf 101717107974297) (lf 50583642456090) (lf 95667712540696))) (node (node (node (lf 10134560903) (lf 128654538260526) (lf 10134560903) (lf 10134560903)) (lf 3288670247) (lf 811075) (lf 136904835915945)) (node (node (lf 792721504878035080) (lf 1966181) (lf 792721504878035080) (lf 792721504878035080)) (lf 26941189316623) (lf 7315496973) (lf 7852679221)) (node (lf 101715094462601) (lf 4094074901) (lf 14564368533) (lf 3162411)) (node (lf 17044242358287) (lf 9150449853405433594024) (lf 6241869901) (lf 10940022812))) (node (node (node (lf 1812062219) (lf 105565599039546) (lf 1812062219) (lf 1812062219)) (lf 15637881001) (lf 6912794631) (lf 59380809154602)) (node (lf 14161191059) (lf 132503030849709) (lf 5369315342) (lf 66528238960728)) (node (lf 32437673631771) (lf 31339772698647) (lf 972895731106496662) (lf 3195205)) (node (lf 10805813401) (lf 846779546229620890) (lf 5973352481) (lf 11677319198))) (node (node (node (lf 7453250302387237781643) (lf 126456722931776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 102815948431499) (lf 15638012103) (lf 1974507)) (node (lf 1237015) (lf 32439284441139) (lf 63228026183699) (lf 7785513020)) (node (lf 120409073885339) (lf 35737953558581) (lf 8120901657) (lf 3178857)) (node (lf 10773348927599370633250) (lf 35738221977629) (lf 860261) (lf 12214255651)))) (node (node (node (node (lf 1204363) (lf 16241279011) (lf 1204363) (lf 1204363)) (lf 88859811084653856798556166) (lf 35738154893344) (lf 15504007335)) (node (node (lf 3154370575) (lf 136353804124246) (lf 3154370575) (lf 3154370575)) (lf 11611234445) (lf 128657491853515) (lf 134706483716307)) (node (lf 118209782145171) (lf 6863008549520194945170) (lf 6241820755) (lf 3293473)) (node (lf 121508719763613) (lf 136902151184567) (lf 120410684874907) (lf 10201096216))) (node (node (node (lf 11208351879) (lf 102266795671606) (lf 11208351879) (lf 11208351879)) (lf 3825606697) (lf 1745097) (lf 136904835670185)) (node (node (lf 936845490254889096) (lf 16643981413) (lf 936845490254889096) (lf 936845490254889096)) (lf 26391433494542) (lf 13758980237) (lf 136905641320661)) (node (lf 101715094446217) (lf 12148170901) (lf 9003002018649834406036) (lf 3211569)) (node (lf 17044175241230) (lf 33539064487979) (lf 761933) (lf 105563585773596))) (node (node (node (lf 5033385995) (lf 12483076154) (lf 5033385995) (lf 5033385995)) (lf 32438747504683) (lf 127008023044231) (lf 15772442795)) (node (lf 12013756563) (lf 12953460911) (lf 663629) (lf 136905641238745)) (node (lf 50029859659795) (lf 30790016876566) (lf 1777753) (lf 3342661)) (node (lf 105563922071704) (lf 846779546229620890) (lf 5906235424) (lf 548894))) (node (node (node (lf 13758472331) (lf 136352327729216) (lf 13758472331) (lf 13758472331)) (lf 129205167055019) (lf 15638143177) (lf 1925295)) (node (lf 47830836387863) (lf 63225878470707) (lf 120410953392339) (lf 3187075)) (node (lf 981870491076804746) (lf 66524816023607) (lf 136903762043081) (lf 3244397)) (node (lf 1417385) (lf 106115557187765) (lf 1908965) (lf 12885426211)))) (node (node (node (node (lf 1105927) (lf 100067235512366) (lf 1105927) (lf 1105927)) (lf 127005875314855) (lf 106115490054320) (lf 1908841)) (node (node (lf 9597722761) (lf 128657491050586) (lf 9597722761) (lf 9597722761)) (lf 15906250925) (lf 1679437) (lf 134156727894226)) (node (lf 963870385950048390) (lf 8929061901273685835922) (lf 7852499029) (lf 3260709)) (node (lf 6936696433977169445004) (lf 106115288703129) (lf 120960977551514) (lf 15369175064))) (node (node (node (lf 13356032135) (lf 119858981978166) (lf 13356032135) (lf 13356032135)) (lf 11879653543) (lf 1876181) (lf 9150666052578913616040)) (node (node (lf 1812127763) (lf 133056342933606) (lf 1812127763) (lf 1812127763)) (lf 792729753094504590) (lf 15906611405) (lf 1117027414004498612)) (node (lf 6789122479188201341064) (lf 16443187381) (lf 47834326425623) (lf 3309875)) (node (lf 2214846493) (lf 32989308665898) (lf 121510733389981) (lf 15369207836))) (node (node (node (lf 11476770955) (lf 16107651130) (lf 11476770955) (lf 11476770955)) (lf 58827831894059) (lf 5973286983) (lf 1941613)) (node (lf 46732801187861) (lf 132504104607917) (lf 131955422757064) (lf 136905574121656)) (node (lf 50031738707987) (lf 101717107859607) (lf 8120901719) (lf 3162451)) (node (lf 417827) (lf 35738222026797) (lf 106994141352965631956762658) (lf 1875998))) (node (node (node (lf 11611119757) (lf 15435874371) (lf 11611119757) (lf 11611119757)) (lf 8633913990596238000266) (lf 1663051) (lf 16175145137)) (node (lf 47832446984211) (lf 92487031301390908245950482) (lf 120410819158163) (lf 3285391)) (node (lf 1286173) (lf 66524816023605) (lf 136903761928345) (lf 3342709)) (node (lf 1876141) (lf 103916399599773) (lf 57731273482311) (lf 14362632278)))) (node (node (node (node (lf 4764852231) (lf 119858445107246) (lf 4764852231) (lf 4764852231)) (lf 8486285992611741450374) (lf 869298094524989600) (lf 13282196222757233557544)) (node (node (lf 14027202703) (lf 15435874405) (lf 14027202703) (lf 14027202703)) (lf 8707709976289488486540) (lf 6241787981) (lf 2007157)) (node (lf 84122774184073) (lf 7852171315) (lf 16443416787) (lf 3211559)) (node (lf 8117414155484147122316) (lf 136902151184553) (lf 6241869901) (lf 133051108442136))) (node (node (node (lf 13490135177) (lf 128655075131446) (lf 13490135177) (lf 13490135177)) (lf 12416589993) (lf 6912811079) (lf 59930564976683)) (node (node (lf 5570256915) (lf 136355146301546) (lf 5570256915) (lf 5570256915)) (lf 1369121227842879528) (lf 5436432399) (lf 66528306077785)) (node (lf 7969822190145161560200) (lf 9002857885867424759956) (lf 47834259308566) (lf 3309881)) (node (lf 2214830105) (lf 103916399648939) (lf 121510263619740) (lf 133051376877596))) (node (node (node (lf 13624270987) (lf 117660629778496) (lf 13624270987) (lf 13624270987)) (lf 90068884478223274941366282) (lf 7047159881) (lf 132507057873101)) (node (lf 99516339658901) (lf 16174686377) (lf 63228026200147) (lf 7852630109)) (node (lf 102814874558611) (lf 828762948696850582) (lf 8120901717) (lf 3211609)) (node (lf 1466531) (lf 4094124085) (lf 1089997568963535010) (lf 16241279006))) (node (node (node (lf 918828892453707914) (lf 16643981379) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315234859) (lf 6107521035) (lf 1990771)) (node (lf 47832446984199) (lf 133602945179827) (lf 133605361344659) (lf 3178765)) (node (lf 103914654638235) (lf 94298575369917379513745432) (lf 1117012018962432152) (lf 85772107743256)) (node (lf 30239724216359) (lf 851282596235411612) (lf 57181517430822) (lf 1335397))))) (node (node (node (node (node (lf 1138823) (lf 15704809578) (lf 1138823) (lf 1138823)) (lf 56628003266567) (lf 35738221944865) (lf 15638257831)) (node (node (lf 25840603750407) (lf 128657222615126) (lf 25840603750407) (lf 25840603750407)) (lf 7315234829) (lf 120410282221707) (lf 63779392733234)) (node (lf 100615582834823) (lf 133603213631667) (lf 1089990970954113170) (lf 3277083)) (node (lf 103914386186381) (lf 136901614297269) (lf 50583642390554) (lf 100065759117336))) (node (node (node (lf 11208302727) (lf 16107552814) (lf 11208302727) (lf 11208302727)) (lf 3825541159) (lf 696397) (lf 136905372803273)) (node (node (lf 936836692953890952) (lf 1966309) (lf 936836692953890952) (lf 936836692953890952)) (lf 25841409253391) (lf 14027432139) (lf 8121131093)) (node (lf 119307280507017) (lf 7852236853) (lf 16443482325) (lf 3244331)) (node (lf 17594266632214) (lf 9150418326558640242840) (lf 6241869853) (lf 95667980976156))) (node (node (node (lf 2885804043) (lf 12482797626) (lf 2885804043) (lf 2885804043)) (lf 15637749897) (lf 98531217821732469624815622) (lf 58830449360938)) (node (lf 10403111059) (lf 106114751783081) (lf 5369282574) (lf 66528238960696)) (node (lf 50029859676187) (lf 30239992635415) (lf 118761685926038) (lf 3227973)) (node (lf 106113677893785) (lf 103366643826858) (lf 6174736464) (lf 12214255646))) (node (node (node (lf 1207006484530044938) (lf 128655746220096) (lf 1207006484530044938) (lf 1207006484530044938)) (lf 129205167038635) (lf 13490512009) (lf 1974503)) (node (lf 17044108140563) (lf 63225610018867) (lf 102157552558725185994768402) (lf 7785381948)) (node (lf 120409073868947) (lf 66524279136309) (lf 103972048106303450790821912) (lf 3211625)) (node (lf 1384611) (lf 4362575925) (lf 893029) (lf 12215148598)))) (node (node (node (node (lf 1335435) (lf 16241680498) (lf 1335435) (lf 1335435)) (lf 88859811120682653817520134) (lf 35738154827808) (lf 127008828350631)) (node (node (lf 11745222795) (lf 14630559834) (lf 11745222795) (lf 11745222795)) (lf 15906218155) (lf 119860459298954) (lf 134706483716275)) (node (lf 118209782145159) (lf 8929061901273753084066) (lf 7852433491) (lf 3178789)) (node (lf 103914386137229) (lf 101717107875993) (lf 120960977617098) (lf 117657945423896))) (node (node (node (lf 13355835527) (lf 105565330604086) (lf 13355835527) (lf 13355835527)) (lf 3288670217) (lf 1876169) (lf 9150666052579048063176)) (node (node (lf 936845490254872712) (lf 16644874360) (lf 936845490254872712) (lf 936845490254872712)) (lf 25841342136334) (lf 14832771277) (lf 136905641320629)) (node (lf 119307280490633) (lf 16443154611) (lf 1761367) (lf 3244337)) (node (lf 1318945) (lf 33539064487963) (lf 6241755165) (lf 117658213859356))) (node (node (node (lf 5033517067) (lf 15369453626) (lf 5033517067) (lf 5033517067)) (lf 58827026571307) (lf 126457260597382) (lf 15772246187)) (node (lf 14161240211) (lf 132504104607919) (lf 663625) (lf 136905641238713)) (node (lf 32437673615371) (lf 30239925518358) (lf 5973401685) (lf 3211591)) (node (lf 1335331) (lf 102816283967642) (lf 1859683) (lf 14362001438))) (node (node (node (lf 95118293049483) (lf 14362001475) (lf 95118293049483) (lf 95118293049483)) (lf 129205167022219) (lf 14564270217) (lf 1892527)) (node (lf 47832447000599) (lf 63225610002451) (lf 133605092925651) (lf 3195139)) (node (lf 981886983818403986) (lf 66524279136297) (lf 119311441666201) (lf 3309933)) (node (lf 1482921) (lf 106115557187757) (lf 1941733) (lf 12886237248)))) (node (node (node (node (lf 1006706695) (lf 105564793733166) (lf 1006706695) (lf 1006706695)) (lf 100617059360903) (lf 106115490054304) (lf 66527500755017)) (node (node (lf 11879440525) (lf 16107913306) (lf 11879440525) (lf 11879440525)) (lf 12684992653) (lf 5436448843) (lf 134156727894194)) (node (lf 1253401) (lf 1482805) (lf 7852433429) (lf 3309861)) (node (lf 8117288054694580748428) (lf 136902151184565) (lf 120410617757850) (lf 126454038577176))) (node (node (node (lf 10268778631) (lf 12214640694) (lf 10268778631) (lf 10268778631)) (lf 12416524455) (lf 125358554317000) (lf 1925227)) (node (node (lf 3422740499) (lf 136354877866086) (lf 3422740499) (lf 3422740499)) (lf 1450033) (lf 14832738445) (lf 1103514964915290292)) (node (lf 7969714099905612644488) (lf 12685058197) (lf 48384350765126) (lf 3326259)) (node (lf 35736342749209) (lf 32989308665882) (lf 121510666338508) (lf 126454307012636))) (node (node (node (lf 13624254603) (lf 133053390143546) (lf 13624254603) (lf 13624254603)) (lf 58827026554891) (lf 7047028807) (lf 7315742797)) (node (lf 10182981059645284720658) (lf 16174686381) (lf 1728595) (lf 136905573990584)) (node (lf 85231410240267290920763402) (lf 100617327796375) (lf 5973401625) (lf 3277139)) (node (lf 811043) (lf 35738222026781) (lf 106994141370980030466244642) (lf 15435874334))) (node (node (node (lf 13758603405) (lf 15704342595) (lf 13758603405) (lf 13758603405)) (lf 1417261) (lf 6107537483) (lf 132507057856721)) (node (lf 30238650327047) (lf 92487031319405306755432466) (lf 133605361377491) (lf 3293443)) (node (lf 3394471143134332141588) (lf 35737953443865) (lf 1117012018962530504) (lf 3252619)) (node (lf 1876149) (lf 106115557138589) (lf 57731273482279) (lf 14630469667)))) (node (node (node (node (lf 2617434119) (lf 11677769774) (lf 2617434119) (lf 2617434119)) (lf 8486322021408760414342) (lf 581699) (lf 136905372803303)) (node (node (lf 11879424137) (lf 15436914790) (lf 11879424137) (lf 11879424137)) (lf 1433647) (lf 7315529805) (lf 8121131123)) (node (lf 101715094462613) (lf 4094107701) (lf 14295916693) (lf 3260711)) (node (lf 8117414157133615890572) (lf 136902151184537) (lf 761947) (lf 136349643374616))) (node (node (node (lf 13490266249) (lf 16107618358) (lf 13490266249) (lf 13490266249)) (lf 11879653513) (lf 56630687899719) (lf 58830516477995)) (node (node (lf 5570453523) (lf 16242311282) (lf 5570453523) (lf 5570453523)) (lf 1369129474381414440) (lf 5436399631) (lf 66528306077753)) (node (lf 1269787) (lf 1499191) (lf 119311441748119) (lf 3326265)) (node (lf 4362346525) (lf 103916399648923) (lf 6241853521) (lf 136349911810076))) (node (node (node (lf 11476885643) (lf 119859653066816) (lf 11476885643) (lf 11476885643)) (lf 90068884532266470469812234) (lf 3837319128084159971336) (lf 132507057627309)) (node (lf 117108525703317) (lf 16174817457) (lf 63228026216531) (lf 7852630077)) (node (lf 120407060603027) (lf 101167352037526) (lf 5973385241) (lf 3318163)) (node (lf 1859747) (lf 33539064438813) (lf 1089999767986790562) (lf 16643981342))) (node (node (node (lf 1171471) (lf 119861129461846) (lf 1171471) (lf 1171471)) (lf 4094042157) (lf 7181262859) (lf 64329148555347)) (node (lf 84022336846697872777953286) (lf 102816485367955) (lf 1089990970954121427) (lf 3277077)) (node (lf 121506840682651) (lf 94300641405253634983526424) (lf 1117012018828214424) (lf 10200793112)) (node (lf 56628003282983) (lf 864795044384964764) (lf 56631426072614) (lf 1876131))))) (node (node (node (node (node (lf 1204359) (lf 1966115) (lf 1204359) (lf 1204359)) (lf 56628540137479) (lf 35737953509409) (lf 128108608413863)) (node (node (lf 2080497671) (lf 16107880534) (lf 2080497671) (lf 2080497671)) (lf 11879686315) (lf 129206375243915) (lf 63779392602162)) (node (lf 118207768879239) (lf 133602945163411) (lf 1744981) (lf 3293467)) (node (lf 121508719730843) (lf 106115288719529) (lf 50033282596890) (lf 102264782405656))) (node (node (node (lf 13355786375) (lf 133052584837166) (lf 13355786375) (lf 13355786375)) (lf 2751782921) (lf 11953940565911115726914) (lf 136905372803241)) (node (node (lf 936845489046913160) (lf 16241279077) (lf 936845489046913160) (lf 936845489046913160)) (lf 26391433527334) (lf 14832738507) (lf 8121131061)) (node (lf 119309428007063) (lf 12416622771) (lf 14832803989) (lf 3309867)) (node (lf 17594266632206) (lf 9150449853405299277976) (lf 761941) (lf 100066027552796))) (node (node (node (lf 5033287691) (lf 117660227125306) (lf 5033287691) (lf 5033287691)) (lf 8560118009301034123400) (lf 127008023060679) (lf 15906726115)) (node (lf 12013723795) (lf 11879702697) (lf 4966629390) (lf 66528238829624)) (node (lf 50031738724379) (lf 30790016974886) (lf 118761685827734) (lf 3260741)) (node (lf 12953329821) (lf 103366643826842) (lf 6174736416) (lf 12482723870))) (node (node (node (lf 10537246859) (lf 16107700288) (lf 10537246859) (lf 10537246859)) (lf 129204227498123) (lf 14564335817) (lf 1974447)) (node (lf 17044108140551) (lf 63225878454323) (lf 102158438002440724053245970) (lf 7248511036)) (node (lf 120409073868939) (lf 35737953558569) (lf 136903762043093) (lf 3309929)) (node (lf 1417379) (lf 4362575917) (lf 958565) (lf 12482723875)))) (node (node (node (node (lf 1335443) (lf 16643981347) (lf 1335443) (lf 1335443)) (lf 100617059377319) (lf 35737886392352) (lf 15503777959)) (node (node (lf 11745222791) (lf 15369715802) (lf 11745222791) (lf 11745222791)) (lf 12685025453) (lf 128656552321162) (lf 134706483585203)) (node (lf 819738705199775878) (lf 8929043885775664726162) (lf 7852466261) (lf 3195173)) (node (lf 121508719730837) (lf 136901614297257) (lf 990912328639266970) (lf 119856968712216))) (node (node (node (lf 11208417415) (lf 12214362166) (lf 11208417415) (lf 11208417415)) (lf 7046832169) (lf 1745101) (lf 8855486620552901755048)) (node (node (lf 1204243) (lf 128658296356966) (lf 1204243) (lf 1204243)) (lf 97318524510375) (lf 15906513101) (lf 134706483601589)) (node (lf 119309428007061) (lf 12685090997) (lf 48934106587159) (lf 3162419)) (node (lf 18144022470681) (lf 33539064422427) (lf 761885) (lf 119857237147676))) (node (node (node (lf 9597722763) (lf 126456320278586) (lf 9597722763) (lf 9597722763)) (lf 58827831877675) (lf 1646665) (lf 129207851638955)) (node (lf 14161436819) (lf 16174686383) (lf 16174948557) (lf 136905641107641)) (node (lf 50029859659787) (lf 101717107957927) (lf 66526426882133) (lf 3244363)) (node (lf 319523) (lf 1548349) (lf 63229100089443) (lf 14630469662))) (node (node (node (lf 112710479093899) (lf 14630469699) (lf 112710479093899) (lf 112710479093899)) (lf 8633913991695816810658) (lf 15638012041) (lf 131957100691630)) (node (lf 30238650327059) (lf 63225878437907) (lf 118211795902611) (lf 3227907)) (node (lf 981886983818403978) (lf 66524279136281) (lf 136903762043033) (lf 3285391)) (node (lf 1876137) (lf 106115557187741) (lf 2007269) (lf 1335363)))) (node (node (node (node (lf 1543626759) (lf 11677491246) (lf 1543626759) (lf 1543626759)) (lf 127005875364007) (lf 106115489988768) (lf 66527500754985)) (node (node (lf 14026924173) (lf 133055537627226) (lf 14026924173) (lf 14026924173)) (lf 15906349229) (lf 6241755211) (lf 134156727763122)) (node (lf 3246879176145877778452) (lf 3825639475) (lf 14564368595) (lf 3326245)) (node (lf 8117414157133615939732) (lf 136901614280857) (lf 1810525) (lf 128653061865496))) (node (node (node (lf 92919001325703) (lf 15369420854) (lf 92919001325703) (lf 92919001325703)) (lf 11342766217) (lf 1630279) (lf 59930565173323)) (node (node (lf 5570224147) (lf 16108044394) (lf 5570224147) (lf 5570224147)) (lf 35737416622125) (lf 8707854109071898132620) (lf 1117027413064843444)) (node (lf 7969822190145161576596) (lf 16443220149) (lf 48384350765078) (lf 3178809)) (node (lf 2214846489) (lf 32989308600346) (lf 121510666338460) (lf 128653330300956))) (node (node (node (lf 10403045515) (lf 136351925076026) (lf 10403045515) (lf 10403045515)) (lf 58827831861259) (lf 5973352521) (lf 7315742765)) (node (lf 86321931657363) (lf 12953460905) (lf 50033618231379) (lf 1121530463204868280)) (node (lf 85232590831888008332066826) (lf 101167352135846) (lf 66526426882121) (lf 3293523)) (node (lf 1368227) (lf 4362575931) (lf 133606435250403) (lf 15704342558))) (node (node (node (lf 13758734477) (lf 1966147) (lf 13758734477) (lf 13758734477)) (lf 3288703019) (lf 7181279307) (lf 132507057856689)) (node (lf 47830836371463) (lf 102816619602099) (lf 120410953375891) (lf 3326211)) (node (lf 3394471143134332141580) (lf 66524816023593) (lf 977398781112287384) (lf 3187075)) (node (lf 1026919682631073954) (lf 106115557073053) (lf 57181517660230) (lf 14631067738)))) (node (node (node (node (lf 4764917767) (lf 15369355310) (lf 4764917767) (lf 4764917767)) (lf 8486322024707295297670) (lf 614467) (lf 132506789404841)) (node (node (lf 14027202701) (lf 15704342629) (lf 14027202701) (lf 14027202701)) (lf 26941189349415) (lf 5436448781) (lf 66528306159701)) (node (lf 119307280507029) (lf 3825639445) (lf 14832836821) (lf 3309863)) (node (lf 18144022454287) (lf 136901614182553) (lf 6241869853) (lf 10469228572))) (node (node (node (lf 900812294652502150) (lf 133053121708086) (lf 900812294652502150) (lf 900812294652502150)) (lf 15637815465) (lf 6912925767) (lf 59380809351242)) (node (node (lf 10403094675) (lf 16644964472) (lf 10403094675) (lf 10403094675)) (lf 106114751783085) (lf 5033746447) (lf 66528305946681)) (node (lf 17044376608787) (lf 31339772796967) (lf 119311441649815) (lf 3350935)) (node (lf 4362346521) (lf 103916399583387) (lf 6241853473) (lf 286750))) (node (node (node (lf 13624369291) (lf 12885729344) (lf 13624369291) (lf 13624369291)) (lf 102816082665643) (lf 14027399367) (lf 1080994218402152620)) (node (lf 954862087250813074) (lf 8855301943827497320616) (lf 50033618214931) (lf 7852499005)) (node (lf 102814874558603) (lf 100617260679318) (lf 8120901705) (lf 3309923)) (node (lf 434221) (lf 4094124077) (lf 1876069) (lf 11677319203))) (node (node (node (lf 25840603750411) (lf 14362124374) (lf 25840603750411) (lf 25840603750411)) (lf 3288702989) (lf 58829979607051) (lf 64329148424243)) (node (lf 84023517546404981246148614) (lf 133603213615283) (lf 981902380739747986) (lf 3211543)) (node (lf 86322065875085) (lf 94300641436780481642561560) (lf 1794139) (lf 10200834072)) (node (lf 56628540153895) (lf 1581121) (lf 15638257891) (lf 15435874339))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e52461c4670869 0x158c3cc48c58ac6 0x692464c8bf118f 0x231445a48cb82a2) (w 0x233609e83c6918b 0x10d2467c4670af9 0x6e42e548d18ada 0x22440a8884e91a7)) (q (w 0x235e1b0835891ab 0x10d246cc4a51185 0xc1c1ac48db896e 0x80c15348dd8202) (w 0x22542cf87b891bf 0x238e1ea87b891c3 0x151a472c0e306b1 0x5440d348e7820e))) (q (q (w 0x23ae12982a891d3 0x42476c5530b95 0x1cba477c1db0612 0xbcc386872f8eee) (w 0xdac1a348f183c6 0x23d61eb840891e7 0x1b8a47bc3330d6d 0x151a47cc6a707b6)) (q (w 0x86a47dc45f08ce 0x151a47ec033088e 0xf3c46648ff8c1e 0x240607481a8919b) (w 0xc9c1854903836e 0x241e1eb840a920b 0x15bc36c49098372 0x24363f980109217)))) (q (q (q (w 0xd32487c38d0265 0xb6420c49118762 0x5740b080109227 0x4248ac7e91092) (w 0x56c0af87f78fee 0x4248ac91502c6 0x1fa400847ed8fda 0x109c37c874a8fd3)) (q (w 0x15a446849178e2e 0x246627a854091a3 0x5b60b7800b02d9 0x5be21a87fd0021) (w 0x423fec2e10769 0xafc20b47e58fca 0x20c41b5888a9237 0x85c1af491d90b6))) (q (q (w 0x20c42a98840923f 0x248e1ce813a9243 0x7da492c56f0da9 0x1de438749278472) (w 0x1cc2494c1e30e72 0x1bce38982f50de6 0x1c4e44087f303ed 0x1c5a3f9c741084d)) (q (w 0x1d2c37cc1e30df2 0xf1218fc427063e 0x1c5e1f68413050e 0x1b642f786ad124d) (w 0x1a52493c1d70daa 0x24b62f4892b8bde 0xf1c497c05d0789 0x24ce27b85449263))))) (q (q (q (q (w 0x24d60eb81db06bd 0x24de443861d1105 0x1b6419b823f03ed 0x105a49cc28f0daa) (w 0x63c070493b85a6 0x18a49ec3350a4e 0x1374448493f82da 0xfa420649419166)) (q (w 0x25161f487a49287 0xdf6455892906f9 0x424a3c7e10021 0x173c3eb4935926a) (w 0x3824a5c7db1293 0x16cc0ca494d8656 0x17a42f78692929f 0x15a4277854492a3))) (q (q (w 0x86e0eb821a92a7 0x213c3ea81430f69 0xfac17b83c492ab 0x17ac2f786d292af) (w 0x404181835892b3 0x20642a9882892b7 0x257e12983b692bb 0x7c41d2496187c2)) (q (w 0x164051496383d6 0x80c448496580a6 0x90c23849679066 0x25ae2f6866092d3) (w 0x25b6193832f078d 0x1c344b7c7770dd1 0x9544b8c1e30006 0x1a743ee4973849a)))) (q (q (q (w 0x25de12982ac92eb 0xa4bcc52301c1 0x1b8a374c6eb0dd2 0x1a7434346eb8d36) (w 0x25f628c85ba92f7 0x25fe1b4836b0f39 0x260642b82531051 0xab24c1c4370a85)) (q (w 0x80c2fe49858406 0x7742f485da930f 0x26262d786e08bb7 0x150a4c5c36b0f91) (w 0x16422a1c8d10206 0xbac1da498d82ca 0x26461018346931f 0x1d043a9c7770ea5))) (q (q (w 0x26561b7886a9327 0x15224cbc4f50b29 0x10d24ccc02f0066 0x11b421a499b8a3e) (w 0xb841af499d8a42 0x26860f583a6933f 0x1b4436c83330d69 0x26962ac86c69347)) (q (w 0x269e43185cf10c9 0x18ba1d0c3270741 0x26a636886d50486 0xd644d5c2350435) (w 0x424d7c35f135b 0xad420c47818f02 0x106419784169363 0xc4b787409367)))))) (q (q (q (q (q (w 0xca420a4741884e 0x19b433585d892df 0xb8c1748970936b 0x26e619b86b6936f) (w 0x26ee03683f70325 0xe920f2c1e50021 0x26f620b84150476 0x26fe36885ef1345)) (q (w 0xd7a4e0c5cd0d29 0x184c36949c3860a 0x27161a585f906c2 0xf224e3c3050799) (w 0x245c0f149c987da 0x10641478414922f 0x17662f485d89397 0xf60f7803d0869))) (q (q (w 0x16de2db842f0b71 0x239a2dcc4f50a89 0x149434949cd91a2 0x27462788591139f) (w 0x274e36882430da9 0x27562a484610a89 0x29a379c6f303c5 0x245a4ebc4ad096a)) (q (w 0xddc28a84a3050a 0x5dc37286e706e6 0x692142c40b02ea 0x129c2c844a3827a) (w 0x3ac0d245158b2a 0x276e182869893b3 0x16024eec69d0d8d 0x13742c149df8b3a)))) (q (q (q (w 0x11d423d874093c3 0xfa40a2828493c7 0x17c24742858362 0x102a4f2c5910b1a) (w 0x12cc33049e787d2 0x9c232803e8cc3 0x27ae0e2841493d3 0x1d024f6c1510b09)) (q (w 0x16124f7c4df09ae 0x1b1a4f8c479028a 0x19124f9c5c70806 0xcdc1e249f588f2) (w 0x50c0d249f7865a 0x2a4010803e93f3 0x16742c24021815a 0x1a744f986e493f7))) (q (q (w 0x22c0d349f38aa6 0x27fe182869493fb 0x1a4c34c832d0d6d 0x280e17083489403) (w 0x281621f85590a71 0x2052503c1450349 0x3e429c4a0985ba 0x283607685389417)) (q (w 0x18a507c0f90349 0x9b44e34a1180ce 0x285626685ca9427 0x106250bc5630b8d) (w 0x16742e34a1985ae 0x28762cb85c69437 0x1e0a50fc2330435 0x10fc29c4a21836e))))) (q (q (q (q (w 0x28962d785c69447 0x289e108838d06b9 0x109a514c3ef13d5 0xd4099474b8e96) (w 0x28b60df840a9457 0x286a517c07d0351 0x6aa518c7c3036e 0x11342a04a33810e)) (q (w 0x28de0e48418946b 0x28e6076836f0691 0x1512518ca310f05 0x171a51dc5410062) (w 0xe4436a4a3d837e 0x29060dc840a947f 0x86a51aca3b1469 0xd5c1ac8a43805e))) (q (q (w 0xd640f68a42948b 0x184c2fb4a4386ae 0x29261eb83b2948f 0x14d2525c1b90f85) (w 0x13544ef4a4d887e 0x20542aa8a3c949f 0xe1c1ab4a518f06 0x2956064835894a7)) (q (w 0x295e35682fb0d29 0x1b423a2c745084d 0xe2c1ae4a598c3a 0x2976243865094b7) (w 0x40c510ca210f85 0xd6252fc7e10022 0x24e420c4a618d9e 0x1e9440a839d13d6)))) (q (q (q (w 0x6dc0d981b90f06 0x17142e4854b035a 0x1f8640f87e10b3a 0x18ba49cc0350149) (w 0x1a6c3724a638472 0x299e3a4842694cb 0x186a534c99906b9 0x29ae2fb85fd0452)) (q (w 0x20924c9c993084d 0x159c51a4a6d8cc6 0x28260dc8a0894df 0x1632538c5710da9) (w 0x59c2ca4a738a3e 0x29de07587c294eb 0x14aa53cc0f90691 0xa0c372452b81ba))) (q (q (w 0x1d243ae876d0cb2 0x28d23a4c4cb084e 0x6dc0d24a7b8a42 0x29fe2ce85c894fb) (w 0x104a540c3ef078d 0x10fc2604a838486 0x2a1e1b4840e950b 0x2532544c38b0da9)) (q (w 0x7742ec494d8182 0xc460ed83108bb3 0x1ac210fc1d7043d 0x17bc35a46b18bde) (w 0x17760ee85dc8d6b 0x9ba187c1db061d 0x764139426f83b2 0x9c60ec827084e7))))))) (q (q (q (q (q (q (w 0xc4a10ec1d70439 0x17bc359431383b6 0xc360ed830c8d67 0x23da185c1db0615) (w 0x17bc35b48f78bde 0x18b62f5862c8d6f 0x18ca317c5eb0c5d 0x17b432f46338bd6)) (q (w 0x18c62f586308cbf 0x2672482c1db1209 0x7744da499d8bde 0x26e629289b8936b) (w 0x23f212dc1d104b5 0x178c30c48fd83ae 0x111620e84448c33 0x972240c41f0901))) (q (q (w 0x178c30d425d83a2 0x1aa62f386a88c37 0xbca17ac1d305e9 0x74c17842f383a6) (w 0x8260e7820885e3 0x13a232cc5e50cb1 0x108427244e98842 0x139e21084e689cb)) (q (w 0x83212cc1d104b1 0x73c105420d839e 0x174e0ea85d28417 0x17522e8c1d50ba1) (w 0x40c4a945d583aa 0x289e0828a2692a7 0xdf2478c1d311e1 0x7444b9437d901e)))) (q (q (q (w 0x278e20f89e292e7 0x28324f7c42113dd 0x1bd40014a8b8aaa 0x1bde37b80028deb) (w 0xa376c6ed0005 0x1bc400146ef8dde 0x1bc638681e28007 0x78a386c70f03c5)) (q (w 0x1c540f1470f8e22 0x1c463a1842683c7 0x1c62213c747084d 0x1ddc39147158eee) (w 0x1bb63bc86ec8e33 0x1c42386c7790e19 0x1dd437747118ef2 0x1c3e3ba870e8ddf))) (q (q (w 0x1c72391c7750e89 0x1dbc001471d8ede 0x109e3b784268007 0x1c2a383c75d0e0d) (w 0x1d743ab470b8eba 0x1bd63ae86f48e87 0x1c223a2c75d14cd 0x1cfc39047098e7e)) (q (w 0x1cd639f87348e43 0x1bda39ec73f0e79 0x75c00846f78e7e 0x7a60f4801083af) (w 0x420eec1dd0021 0x76400841cd839a 0x76e0ed801083b3 0x420f3c1e70021))))) (q (q (q (q (w 0x1fec008473f8fde 0x1d5e3e080108e8f 0x423aec8010021 0x2024008476f901a) (w 0x1dde3d180108eeb 0x423bcc8110021 0x240fb4011900a 0x3600681f68013)) (q (w 0x174a007c00f03ed 0x108c2e841f78846 0x174e21185d48ba3 0x17420fbc5e103ed) (w 0x17842e945d18bc2 0x17562f485dc8ba7 0x26e22eec5e91369 0x68c26347a38bde))) (q (q (w 0x13fa3e0c5870a76 0x1fbe06781db0896 0x24123fdc4791509 0x9410d480186a2) (w 0x3400481da900b 0x20361ea840a9013 0x204630a8617122d 0xd7a4dac05d04e1)) (q (w 0x3244d749b99356 0xa241384a67800e 0x2a361e68a85878e 0x160a547c00b019a) (w 0x1cca548c6e5119a 0x5145074a938dea 0x273e28c89ce952b 0x2a5e34a851b0d31)))) (q (q (q (w 0x6a407b80f10ded 0x2a6e1f386f89533 0x2a7622084390e81 0x13fa4f8c5a513e1) (w 0x1bdc3ac4a9f8192 0x3c00489469543 0xe4c1698aa3801a 0x207c20a84170732)) (q (w 0x2a9e26a8696954b 0x235a4e0c2e11381 0x13542c848d785c2 0x271a554c537027a) (w 0x1522542c305150a 0x112c2a44aab89f2 0x2abe27189e2955b 0x1602558c3610829))) (q (q (w 0x18dc3704ab388f2 0x1b9255ac5810d06 0x27c20b4ab78cfe 0x1b9255cc3ef0332) (w 0xb844724abb87d2 0x2af61b786c691cb 0x1db255fc7450ecd 0x18623b6c6590e8a)) (q (w 0x251a560c70d0eca 0x2b0e2a28a3b018a 0x1644062805f128d 0x2b162a28a3b0b1a) (w 0xfb420b4ac789d6 0x13542a24ac985a6 0x2b3634d86d49597 0x2b3e0a285a50b05)))))) (q (q (q (q (q (w 0x105a533c0cf14cd 0xb42a44ad1856a 0x2b563a6844495a7 0x139a551c81f1545) (w 0x12e42e24ad79326 0x111256cc5350b02 0x21c3a044458036 0x1b0c118861895b7)) (q (w 0x28243e14add8d8e 0x17240cf87c295bf 0x2b8623c85850986 0x1112571c2d51545) (w 0x1c4426184c10e9a 0x1b82222c55f0b7a 0x324281474d8d3a 0x2052572c5470a82))) (q (q (w 0x1962552ca4b154a 0x1a7437086e50506 0x172426587230ed6 0x2ba6536882295cf) (w 0x1bda32cc76b0cb1 0x53c263876b810e 0x205c2a087c3086e 0x135423c85850fbe)) (q (w 0x132c3a58ab309c6 0x157c2ad8ae915c2 0x205c40e854b12ba 0x195c0f14aeb9052) (w 0x1b84372831d0462 0x1a744ee87450d86 0x198c4118ab309b6 0x2bac2e284cd0996)))) (q (q (q (w 0x20a43ef8817103a 0x292c40a4aeb904a 0x2bb626a85829497 0x105a577c4930e89) (w 0x17443424af185ba 0x2bae2ce8aea95e7 0x1f0c0a5875509cd 0x2b842658585084e)) (q (w 0x205c40e84791566 0x2b84331882295c3 0x20942af85530ab6 0x239a570c82915d6) (w 0x143437048e78896 0x13342658ad70ca6 0x2acc2c285c50176 0x2074331882308f2))) (q (q (w 0x19e257ac52d102e 0x1b0c3098af795be 0x13342658ad70a1a 0x16142e280bb0992) (w 0x208c23c8ab30b8e 0x20742968af514da 0x2b845758829102e 0x5c2634af5904a)) (q (w 0x7da57cc4410a72 0x2bee2638645087e 0x2be437480430092 0x132c3a287f30ebe) (w 0x11e42c285c5099a 0x137c26b86631046 0x207457a881915b2 0x2b8457587df102e))))) (q (q (q (q (w 0x4242a34ae1904a 0x2b862ce8ae095d7 0x89c00a83430411 0x117426285fb0d92) (w 0x1c7421384cd0c2a 0x1e0a113c817103a 0xf9c40a89eb14ee 0xf3c18e874503c6)) (q (w 0x1b8c1b082310c2a 0x13a434e89dd0d86 0x16ac3d282270eaa 0x205c40e86530b5e) (w 0x14e405b850b0fbe 0x130222ec43f0a6a 0x279238ec49b092e 0x8242fe4a778cc6))) (q (q (w 0x11cc2e7836b15f2 0xb742c68823102a 0x20a426486790cc6 0x10fc4ae853509aa) (w 0x5c37b4af59032 0x2bf626284c1008e 0x14e429a80b715ea 0x1f7c40c843f12ba)) (q (w 0x1c443a5871b102e 0x1b0c11886130c2a 0x1d54274869d13ba 0x2dc22e871d044e) (w 0x10fc29a85390a16 0x206c4148817103a 0x257440c859715c2 0x14e405b84e8844f)))) (q (q (q (w 0x1994410445d8a6a 0x1d62113c22715eb 0x14e405b84e915fa 0x2b7c20d4aff8a6a) (w 0xd841e78403102a 0x1c443b28adc95bf 0x2c064c9845c95bb 0x2092581c34105e1)) (q (w 0x2f42724227844e 0x2b0a582c6850d06 0x1644244848311a2 0x251a583c81f0b1a) (w 0x16342c984f702c2 0x2c2e1fa800c9613 0x1032586c1070a91 0x78c1f386e30502))) (q (q (w 0xb7420c4b0f86e6 0x2054589c1c71623 0x1f7c40e85c1161e 0x2c3e1b085af0f4a) (w 0x131426080470901 0x2c142f985cf162b 0x1fcc3a78753161e 0x185c30a87230e8a)) (q (w 0x20744ee869d0d86 0x2c3e2d385ab102e 0x234458bc4ab0149 0x39401387830386) (w 0x20407186f70a92 0x1d2c0d381a500fa 0x207c26484cd0b82 0x16ac3ef8817103a)))))))) (q (q (q (q (q (q (q (w 0x4c2d787a50b4e 0x10dc58687828b83 0x17042e584c1036e 0x5743e189471586) (w 0x1644239813d00be 0x1e942cb84f50b1a 0x2c3c41045c18b5e 0x209c29688290cca)) (q (w 0x2b8440d82270b82 0x41c5104ac3904a 0x4345564a2194be 0x11cc4738b0894bf) (w 0x205c40e8821088a 0x158c3c1855b0a5a 0x251a222c5970a96 0x207c58389cd09ee))) (q (q (w 0x2c22473c4890906 0x10dc2a388e7020e 0x11142e78823162a 0x2074391874f0b7a) (w 0x1e0c2af855b102e 0x206c2cb854b0ac6 0x2c142d787a50b56 0x16ac34e87f30ea6)) (q (w 0x157c2968817103a 0x10dc2a344458ab6 0x128424b863e8e47 0x2b84222822691cf) (w 0x2b12222c8291586 0x11144134aad89ea 0x89c561854b155a 0x89e570881b0b2e)))) (q (q (q (w 0x205420dc2dd0835 0x1b944f98361079e 0x171c0d689dd0d3a 0x89c41288191052) (w 0x27ce37c8768888b 0x1b92561caf51049 0x2b160d686c715be 0x10fc56286a51601)) (q (w 0x20a440b881d1586 0x1114412881915c2 0x171426584cd0b8e 0x198c2ec4445844e) (w 0x13d43498ac38cca 0x2b1434d869d104e 0x89c41488250b8e 0x1116570881b088a))) (q (q (w 0x173c32a89931609 0x208437086631046 0x2074413869d0cca 0x156c2a9855f102e) (w 0x17644e78a009327 0x13d45568a6d0cca 0x152c113881f1326 0x1114570881b12ba)) (q (w 0x5844cb42279052 0x89e1138824888b 0x290a414c42b0d6d 0x1ada4aec6b711ee) (w 0x2043a04993866e 0x2b1622585469487 0xf2456fc329061d 0x57c1e44ae1879a))))) (q (q (q (q (w 0x342586c26d160f 0x3342804b0f81ae 0x4f43fe4b198b26 0x103258dc5910d2e) (w 0x135429a4b1d87ae 0x2c8635f86e4963f 0x2a3a142c5a50509 0x9941e44a8f819e)) (q (w 0x38c5654b2387da 0x2c9e26a8686964b 0xb845934b298b22 0x2cae2398592964f) (w 0xd5a596c48f0b25 0x16c421a4b2f860a 0x1c9412d4b318b66 0xe2c2094b338e1e))) (q (q (w 0x1b6e36d863e966b 0x1e0a59bc5af0b91 0xc9c1884b398aaa 0x209259dc35f06ba) (w 0x152c36a4b3d8cca 0x2cfe20585c706c2 0x2b8a5a0c361081d 0x3c429d4ae38476)) (q (w 0x132c5214b4389c2 0x130426384d9099a 0x10fc57c8b430a6a 0x15ac2b384349487) (w 0x169c2a685c4968b 0x2d260db8a0e968f 0x2d2e2b985710869 0x20545a6c39d0831)))) (q (q (q (w 0x20456d4b4f8f06 0x2d0c52184c70a9a 0x290e26584cd087e 0x171a56dc5ab0b91) (w 0x14944d14b518a96 0x230a5a9c61d14b2 0x268a461c51f095a 0x1b525aac42b0c4a)) (q (w 0x2c642c64b578d6a 0x2d661ce86d89633 0x16425adc1c70829 0x251c27b8b5d82ba) (w 0x251e3d28b09090a 0x1b44217851b14ed 0x1ba253bc81f1346 0x6a40d280b90102))) (q (q (w 0x6cc00289469613 0x1a843f98b091442 0x38c34186890926 0x2b1c2a384d5086a) (w 0x110c21d88190a82 0x184c2fb8437087e 0x207440f8b5514ee 0x173c11387df102e)) (q (w 0x208c4138b3d1042 0x12e436d8b04928f 0x1d4c36dca6b087e 0x169c3a287f30ece) (w 0x172c2e384cd0996 0x28245a74a218b9e 0x28840d681b70372 0x208441289470a96)))))) (q (q (q (q (q (w 0x1ae440b881d167a 0x1f0c40d8827044e 0x13024a3ca6d1046 0x1c7a504c43f1486) (w 0x8a400e82090dea 0x2d0c505853908fa 0x10fc50485f70bfa 0x173c3ef8817103a)) (q (w 0x1d143b38a6a8413 0x82423b85510a9a 0x205c40e843f1412 0x2c22104c5cf0fbe) (w 0x10dc221854701c6 0x124c26685f70fe6 0x10d42e486a10c26 0x6cc34186891346))) (q (q (w 0x28d43d284d50a32 0x82440c8b551662 0x2cf441085cf104a 0x1f7c40b881d103e) (w 0x208c41382270d72 0x15bc40c4a098b2e 0x171c0db82090f06 0x28242a58b3d1042)) (q (w 0x208c41382270d72 0x206c53689470b2e 0x32c18742098f86 0x176a4a3c3c50792) (w 0x1bdc3a845db8cd2 0x131458a8081010e 0x1a0a504c43f1686 0xc0c1af4a218b9e)))) (q (q (q (w 0x29de19b86b49487 0x1f0a563c0e90945 0xe3c36c47c38fc2 0x4e2584c6230fc3) (w 0x19543a04b158072 0x18fc221843b0092 0x20842e785f70c8a 0x138c4fd88250c3a)) (q (w 0x205c40e8ab309b6 0x11e441382270fbe 0x184c104859d1046 0x20943328a34969f) (w 0x137440c89a30856 0x89c40f8ab309aa 0x8242ce8823104e 0x2aba4d1ca6d169e))) (q (q (w 0x13745264aaf89b6 0x2d3e5368b4e96bf 0x132440a82dd0cf1 0x286c2e281bf16c3) (w 0x15bc3c1859d104a 0x89c2a58b5f1032 0x18fc3298b4f1346 0x2cf441088270b9e)) (q (w 0x824536882308f2 0x268e53086948413 0x298618282650789 0x19e25a7c4fb0d31) (w 0x29425b1c65d05aa 0x89c36c83910716 0x18742ec4a518b3a 0x2d963658693104a))))) (q (q (q (q (w 0x16325b3c0e90349 0x172a5b4c4b30952 0x2da45a24b6b837e 0x18744124b6989ea) (w 0x15042318a3516db 0x2dc6256843496df 0x1e0c40a855516d5 0xf1a5b5c3910716)) (q (w 0x15bc5184b73860a 0x2bea518c54b044e 0x1d1402480430ebe 0x27ec26684cb13de) (w 0x208c23c85c515f2 0x206456c84d714da 0x205c40e859d1462 0x152c104867b0fbe))) (q (q (w 0x28f45b088249463 0x1e0c2e08b650b8a 0x13d42b78b6914da 0x206c2a58227103e) (w 0x1a4a2e0c2091462 0x20842ec843f163e 0x1b2c53688250c3a 0x2064104854b044e)) (q (w 0xbfc34b4ad98b82 0x2d1c57f4afb8d5a 0x1b843298af695ff 0x2c0257bc4c90b8e) (w 0x13342658af70b4e 0x1354349869b15fe 0x17c421f85d90a6a 0x2b64536882515ea)))) (q (q (q (w 0x207451885c11032 0x82433d87df102e 0x2db411345c18a96 0x2acc26a86929463) (w 0x82433188230bb2 0x2b662ce8825167a 0x1dc16a8aa50041 0x1b9421a8aa3079e)) (q (w 0x2b6434d86ab0d5a 0x6b426486270c4a 0x207c50d85c5104a 0x2a962ce8209044e) (w 0x2bde1a883491025 0x2ec56b84cd0f85 0x11e455989fb0a12 0x10d424986631046))) (q (q (w 0x2b6435588250c4a 0x19ec40b881d103e 0x2a942ce82270412 0x14242298ad68f87) (w 0x19e2552c5c50982 0x2a9456cc4c915c6 0x2acc32a89fb0176 0x2094331882308f2)) (q (w 0x1a6c35686e10ca6 0x20743e186d10db2 0x89c104867b102e 0x1d023e1c59d0b82) (w 0x133426580430032 0x27ec26384d709be 0x167423c8ab30ff6 0x17ec57487fb887e))))))) (q (q (q (q (q (q (w 0x184c5188821087e 0x28c63ef8817103a 0x1fec34c82e1068d 0x204c33288210bb2) (w 0x209436c8a5106c2 0x29b44118ab309aa 0x8243ef8817103a 0x28c42ce85c1044e)) (q (w 0x13d45b747c38f86 0x1a641708af68ff7 0x29b441286650bb2 0x38c3fd86d906c2) (w 0x170411384f50a8a 0x1fee10487c31036 0x2bf41f285c30815 0x204c0ff80f30df2))) (q (q (w 0x1e0c1ce8391102a 0x155424982750e96 0x10d455185510a9a 0x13c419385350a76) (w 0x1a4c34a836109aa 0x205c40e881f0daa 0x206c2e082270fbe 0x28c621f82090f86)) (q (w 0x25142e381c31671 0x104c0548815035a 0x132403e867300ee 0x18dc1e784c1098e) (w 0x1b8437284351546 0x1a6c35586ad0d9a 0x10fc2fb85fb1462 0x189c31288210bb2)))) (q (q (q (w 0x29b441188250c3a 0x824113881f0c26 0x292a03bc7fb1032 0x17242aa8783073a) (w 0x1b843298ad90b8a 0x1b4436c869b0d5a 0x1fec40c8077104a 0x1de2e082270412)) (q (w 0x130423984cf096d 0x19742d787a500f2 0x1aac21a86ad1546 0x184c21f85fb1462) (w 0x187441086630bb2 0x165c55688190c4e 0x17043e1881b00ee 0x89c41286250412))) (q (q (w 0x16f45804673903e 0x208421f8673099a 0x205c40e88250c3a 0x20642d585a70cf6) (w 0x89c03b8597155a 0x170410487c31036 0x1e9621f8af48ce7 0x19ec3ef881715fe)) (q (w 0xd2c07982f48ff7 0xf9437c8223068e 0x9d4207840b07ae 0xe7c1ce8aa3102a) (w 0x16fc3a587830e6a 0x204c3fd85510aaa 0x1f7c40b881d16d6 0xd8436886ad0cf6))))) (q (q (q (q (w 0x206433988250db2 0x169c2d58597155a 0x89c2e0881b00ee 0x1172113c2090f86) (w 0x16f421387550f4a 0x20644128227099a 0x165c2d385ab155a 0x19ec40b881d00ee)) (q (w 0x8242e087c31036 0x82603980a280ef 0x2912113c3ed0825 0x1408745c1860a) (w 0xaec386872a8ce7 0x189c30e821a8e57 0x69c0a08a988f4b 0x1f7e19b83c68f87))) (q (q (w 0x1a123fdcb310b25 0x34240ac6a305ca 0x1a7437240d981b2 0x208626a8548903b) (w 0x208e30b81ff0bf1 0x23c2412c0f90351 0xe2c20a4945862e 0x1d143b886a89463)) (q (w 0x292e253899a8ee3 0x2946192850f0ee1 0x29b627c810b0a89 0x13b4551c6ab0d25) (w 0x1b9c52886e0954b 0x10a4217857494a3 0x2b662358574955b 0xf32571c3290615)))) (q (q (q (w 0x1cc41784ae98612 0x2bde12b864495eb 0x140a57fc4fb16b9 0xe7c36c4b018a2e) (w 0x137429b4b1f8c46 0x2cf626e85349673 0x1d2a5a3c8ef078d 0x1b625aec2f10e6a)) (q (w 0x149453b4b618736 0x2da629086b496cb 0xb4420b4b6b8da6 0x11ac11f863296db) (w 0x2b3656686e48c67 0x2dbe01780c903ad 0xc7a5bac2690791 0x8ac13f849f0a22))) (q (q (w 0x1f120bac17702ea 0x1a5c41f41778372 0x127e1bc8840863f 0x762288c26b0799) (w 0x158c50d4b7780ba 0x1a6c34e831e96f3 0x2dee1bc840a863f 0x2df60a4814d0ded)) (q (w 0xdcc5bfc3e50815 0x102c19086e49703 0xae43784b8387ca 0x53c37a4b85856e) (w 0xdc42054b878296 0x78a5c5c3d11713 0xf325c6c2b70572 0x1f925c7c3c90652)))))) (q (q (q (q (q (w 0x2441b800f001a 0x148428b86929723 0x13fa5cac5d71727 0x145c54f4b978a2e) (w 0x2e6617f83c4953f 0x15e62bc842b0af5 0x1f122bdc8371721 0xe4c20a4b91836e)) (q (w 0x2e7618483c69737 0x15ea5cfc3f50829 0x6725d0c3f707ea 0x825d1c199017e) (w 0x2e96056824508de 0x2e9e3f288ef169d 0x2ea617f86ad0d29 0x2eae1e480cb0789))) (q (q (w 0x2eb61c983990af5 0xaaa5d7c145034d 0xbac3424bb183f2 0x2ed634d86d69767) (w 0x2ede2a08b6f0a8d 0x2ee621a851f0b21 0x76a5ddcb010a8d 0x14645b84bbd818e)) (q (w 0x1b8a5b8c5950b26 0x11842264bbf8cae 0x2f0e2a485451783 0x13d434c4bc589ee) (w 0x1a4c1968698978f 0x9e44b84bc989ea 0x2f24185869884f3 0x9a4570430b89ea)))) (q (q (q (w 0x2ee628a8bb89797 0xf241e683eb061d 0x2f3e2238434979b 0x7b411a831106b1) (w 0x25c25e8cb3b0436 0x22b25e9c20503fa 0xbac1a34bd592b2 0x108c2f0897097af)) (q (w 0x2f6e169822697b3 0x2f7623584630a8d 0x2f025efc29f0765 0x2f062a48545005a) (w 0x15242a284471771 0x140428c859297c3 0x14642804be394ea 0x2f9e064869697cb))) (q (q (w 0x2fa617183db0765 0x1a124cfc1f9133d 0x10fc2624beb8b9e 0x2fbe0d685c697db) (w 0x6a25f8ca1b1129 0x286c42e4bf38116 0x2fde07c853697eb 0x13125fcc0750159)) (q (w 0x22c3e64bfb8116 0x26464c8807697fb 0x1ee25ffc1b70f99 0x300642987d90286) (w 0x22c4601c43f098d 0x301e04587c8980b 0x96612c86f50e4d 0x22a400680090edd))))) (q (q (q (q (w 0xb1415f80089813 0xb1415f88089817 0x9ce1448272981b 0x213400680090fd1) (w 0xacc336821c981f 0x30463e9800c843b 0x1d5a609c7d30011 0x303a608cc131822)) (q (w 0x14642814c0f801e 0x3c6084c138b12 0x3c3f64c118fa6 0x30564308009001a) (w 0x305e34a8a9711ed 0x216a60cc0cf0b29 0xf1260dc863087e 0x146427f4c1d865e))) (q (q (w 0x30761938c1c983f 0x308611d82350565 0x1dea611c5dd0d29 0x1e3a612c7bd0ac6) (w 0x18c2613c8990ac6 0x1d840fb4c2997ba 0x1302616c6f91857 0x11e42614c2f88f2)) (q (w 0x30ce27c8bc29863 0x123a10ecc210439 0xd7a247c5950a2a 0x16742c14c21842a) (w 0x16742d787ae986b 0x30e62e78838986f 0x28c05584b100f5 0x30ee1f5841480f7)))) (q (q (q (w 0x30f623d847513dd 0x2a9a61fc0390265 0xe6c20c4aa78d36 0x2e7406686969883) (w 0x151451d810e9887 0x23c0468756988b 0x312604782b2988f 0x12bc234867509a5)) (q (w 0x1b542358a628ceb 0x298c36c4c4b8da6 0x312c35a85210856 0x313e0b08592989b) (w 0x3042628c05d078d 0x4d2629c2d505b6 0x315e0e48c558076 0x2c0e18b80b51605))) (q (q (w 0x18c262cc05f02d1 0x1612318c6790cca 0x134421a4c5b88f2 0x317e0b1859098bb) (w 0x140c57280070899 0x318e5a28b9698c3 0x1f3a632c2530c81 0x9140534c678b3a)) (q (w 0x1cbc3784c69847e 0x31b602f817098d7 0x2a1a637c38b044d 0x173c2fe4a87837e) (w 0x31ce1c586d898e3 0x1e7263ac55317a9 0x1e3263bc5530aaa 0x158c3be4c798ac6))))))))) (q (q (q (q (q (q (q (q (w 0x31f61c3841898f7 0xcb434780cf0621 0x11a4333862e98ff 0x31dc63c888a9903) (w 0x320e196835698f3 0x32162a084631469 0x104a643c5550f35 0x31c1884c898596)) (q (w 0x1062645c35d06ae 0x4243e64c8d8596 0xfdc1fa8c10991f 0xb641698c109923) (w 0xe6c1ca8c109927 0x6be0d78b66992b 0x325e2a084630db1 0x32662cb8591186d))) (q (q (w 0xe7464dc3ef0829 0xb64169857a993b 0xb4416b857a993f 0x328e06d813a9943) (w 0x32963a5807f0ded 0x15f2653c0750869 0x328a654c52301b6 0x2a7a655cb4b072e)) (q (w 0x3346094a9f8a7a 0x19862f686609827 0x2eb2531c5eb14c5 0x71464e4bad8712) (w 0x2d8e2678b62993b 0x3082404c00f1011 0x10b45aa4c21821a 0x2f660ea8bd896ab)))) (q (q (q (w 0x280264bc56b192d 0x108456b4a0192a2 0x1dc62f3877095af 0x312a12cc1d104b1) (w 0x6f45124c4b92b2 0x32ae0fa8caa995b 0x20425e9c1cf17a5 0xc2462148118bc6)) (q (w 0x2f2e0058bca9887 0x2dea55cc1c71571 0x21346074b7b837e 0x2a5c35b8694981f) (w 0x2b4e0148ad2995f 0x5a2658c2151675 0xaca0b4c005000e 0x165c2c8427384e6))) (q (q (w 0x32d62e785f89967 0x17ea65bc3810825 0x1d842e94cb9887e 0x32f619483589977) (w 0x32fe18880070435 0xd72660c44d0a8d 0x194c3754cc38052 0x1c3439c837a8dd7)) (q (w 0x331e21e89ee998b 0x3326369832d06b1 0x24006800f0ef1 0x11e42c34ccb915a) (w 0x333e34e8888999b 0x31ba237c46f007d 0x148453b4cd185a6 0x189c59a8c730da6))))) (q (q (q (q (w 0x3141e34a7785b2 0x26d64da83c699a7 0x33561f581f112ae 0xd6266bc2dd0825) (w 0x323c3be4cd98212 0x336e1828c16991f 0x337665782130bb1 0x1a0a66fc305165e)) (q (w 0x230c2c84ce189ba 0x33965618cda99c7 0x339e2e08233165d 0x33a6456869d1151) (w 0x3c3bc869d1811 0x33ae6748009001a 0x33b6159834f0789 0x24006800f03b9))) (q (q (w 0xbdc4044cef8bd2 0x33ce00781d699e3 0xafc1134cf5801a 0x33e628d86b499ef) (w 0x104a67dc69d1179 0x33f61f58957055e 0xf1a67fc69d1081 0x1a4a60cc1651832)) (q (w 0x13d451d4d0189ea 0x50409f86f69a07 0x341607386f6827f 0x3042683c1630b25) (w 0x10641f683eb05ae 0xe46084d09882a 0x34243e44d0b8156 0x3f2686c1ad037a)))) (q (q (q (w 0x1052687c6ed0dfe 0x122453a4d118392 0xf241f98cf09a27 0x176c3284d15879a) (w 0xb4416b8cf08bb7 0x34660e384169a2f 0xf12032c06502f1 0xbc1ac4d1b860a)) (q (w 0xd6268ec305165e 0xbe017821119e2 0x1d5a68fc2d70825 0x348601480c500ae) (w 0x15142a484611335 0x1186230857c9a47 0x34962a285490a3e 0x1ad2661c02b1985))) (q (q (w 0xaca693c30505ee 0x34ae11f8d29811a 0x1df2696c2b51a51 0x11cc2ca4d2f8212) (w 0x34ce08583589a63 0x33c2659c4d51965 0x34d61ac835d0426 0x1b9269bc53d13b5)) (q (w 0x31ca553c583154e 0xe643be4d3996d6 0xfbc3cf81bb1a1a 0x34361f683eb1822) (w 0x1d143ee86a703c5 0x195c34d850f13a6 0x132c2a586e70dca 0x1f5c2e485c708ae)))))) (q (q (q (q (q (w 0x1efc3e58d0d0cc6 0x304411083cf0fa2 0x1e7c2d783ed07d6 0x1b62686c7d907de) (w 0x34ee3698b6996d2 0xd2269ec39b0c46 0xe3c6774d3f85d6 0x1f7c4ff4d41870a)) (q (w 0x17403089968fbf 0x3400787809a87 0x35163c980090f26 0x3c00680090021) (w 0x97c5d54d479142 0x3c00481d89757 0xe1c6778cae9a93 0x50c3d74d4b8716))) (q (q (w 0x186a6a6c1a711d2 0x11e44f64abf957e 0x3e4074878c9a9f 0x354e50b87869aa3) (w 0x1e7a6aaca170f35 0x1ea26abc14702a2 0x3ac4184d59828a 0x1e526a8cd510f0a)) (q (w 0x17126adc20301d2 0x243ae4d5d8ac6 0x357e44e800d001e 0x22d2604c00f1811) (w 0x16426b0c8410406 0x358e27a85151a46 0x3596231846b1231 0x359e22f84671231)))) (q (q (q (w 0x273c48c86011909 0x265c6b284351496 0x292e27a85910a2a 0x10fc6b2c08b098d) (w 0x35ae07c834a9ad3 0xaac153804504f1 0x35be1b084109adb 0x27026b8c143035d)) (q (w 0x1b1447985f90d36 0x35ce0da840a9383 0xbc1ae4d7586d2 0x35de174834c805f) (w 0x2ef45f34d798166 0x89419081e297cf 0xe2c1ab4d7b8bce 0x35fe3118b609afb))) (q (q (w 0x1ac26c0c08b0555 0x1d42da46b18a42 0xaaa6c1c1970326 0x17d45eb4d8583f6) (w 0x1cd43b94d878d8a 0xc6e18d82f30d52 0x1aa62f785eb0da1 0x23ac41d8203115d)) (q (w 0x8ec16f47738556 0x29411e82de9b13 0xdac207423d8152 0x363616584169b17) (w 0x15126c7c3050d2d 0x7c44d04d91818e 0x364e2cb81989343 0x216c6cac1b90f99))))) (q (q (q (q (w 0x36662d387449b2f 0x2b5a54dc3e51535 0x169c3a54d9b8d4a 0x157c50a4d9d8b56) (w 0x36662d58d98942b 0x367e10c810506b9 0x30b634e86a71859 0x102a6d0c9d10869)) (q (w 0xbf41e34da3923a 0x1be26d3c15b1b4b 0xbd26d4c36d06ca 0x56c4864dab816a) (w 0x36be05d8ad69b5b 0xf1a6d8c0670325 0x27dc6574db382b6 0x22246678bb29b6b))) (q (q (w 0x36e627d898c9b6f 0x29561838a550d31 0x1be46ce8b210b8d 0x36ee5c0840b142a) (w 0x171a6dec1c30155 0x14242734dbf8ab6 0x370e0a686e89b83 0x19626e2c61d0da5)) (q (w 0xb0c38946598e1e 0x20442fc42c38592 0xed41a081a48593 0x21f40a883b49b8f) (w 0x2a5c27f4dc98f9a 0x18ec2c24dcb8d32 0xfdc389463b8dce 0x373e33388869b9b)))) (q (q (q (w 0xfdc6e8c3990e25 0x27aa6e9c4170832 0x374c6eac3f50726 0xb2c68c4dd3838a) (w 0xb1415f87129baf 0xaca15fcdd31baa 0xd841a44dd983f2 0x37361fa8dcc9bb7)) (q (w 0x377635683950da9 0x1caa6efc0f50dd1 0x50c1da4de186c6 0x10626f2c3e11bc7) (w 0x2ca26edc1c71bb6 0x2ca66e483b5027a 0x6a26e4cc790d8d 0x1ba40428de781ea))) (q (q (w 0x371c5c28149029a 0x37a60dc8a41081a 0x37a66f483631481 0x37ae4418665110d) (w 0x1fc443f886d1bd1 0x216c1eb88191062 0x37a66e788470f9a 0x17e42fe84550c35)) (q (w 0xba46bc83b49bdb 0x23d419f82a69af3 0x1d7c2e988229bdf 0x37c637486f50de2) (w 0x78c2e886a30d09 0x2cc37b86f50ec2 0x2f5c69f820103f6 0x50c1db4df385d6))))))) (q (q (q (q (q (q (w 0x25c26fac1c50f5a 0x3bc07a8df786da 0x32bc19b84109bf3 0x220c2eb8695182e) (w 0x37d417082b50406 0x175e1d982a9055a 0xec40d580f51be1 0xd946fb42e385c6)) (q (w 0xb8c1a6834701ea 0x92c12882031af2 0xb8c334888285c7 0x22c481878d0bae) (w 0x20c43f8887f10da 0x18d433d888b1032 0x175e15a8dd285c7 0x37a46e788190552))) (q (q (w 0xdb40fd83469ba7 0x3d437486f11be3 0xebc1d581ab01de 0x240c3c68dd304a2) (w 0xf7c1ed87ad0116 0x21fc43682e307c2 0x373c40c88310fe2 0xb8e423888b1bd2)) (q (w 0x71c6e9c3610831 0xad40d1834b1beb 0x220c10182a7055a 0x7dc1408c649bef) (w 0x2df437487610de2 0x23ac156820103f6 0x1eb46fb85f10116 0xedc0a48143029a)))) (q (q (q (w 0x19ec3f8887f10da 0x37de442825317d2 0x1c3e387872d0579 0x21fc47582ad03f6) (w 0x94c5f483ff0fe2 0x2b44153472d87be 0xee2568c3cf04a6 0x2b426fdc14905d2)) (q (w 0x1ba437881c703f6 0x37ec396807f010a 0x37dc1f083df0f5a 0xb8c442825317d2) (w 0x20c43f8887f10da 0x211c6f48dcf1032 0xab40d1834c85c7 0x8040fd8bd88e5b))) (q (q (w 0xecc0a683df0e5a 0x2b465f48dfb0772 0x2ca640e85971651 0xdb407780f517b1) (w 0xbac1018d87069a 0x1be40fd8bd69b0f 0x361c2e887611b52 0x21fc31a8b2907b6)) (q (w 0x2b4412582510fe2 0x2212594c7cd05d6 0xbac5688b2904a6 0xb8c4448ccf1b6e) (w 0x373c40c88311116 0x37aa171c7cd108e 0x206404582ad0406 0x1042568c8311b9e))))) (q (q (q (q (w 0x5246e14b29838e 0x1eb41108dcc9b0f 0x6b40d989b70822 0xec40d581a701ea) (w 0xec63f8887f10da 0x1d8c3af85d31bd9 0x3d411586e90dea 0xe741d8834d068e)) (q (w 0x240c155878d056a 0x94c35c87f110da 0x80c6bc824b04a2 0x20c433488830116) (w 0xec612988850cf6 0x104437882b51b09 0x3d40d6839d0dd2 0x6ac0d3878d01de))) (q (q (w 0x1fc443f886d1206 0xf3c1ed83af0116 0x37a441883b11af3 0x211c568824b04a2) (w 0x1bc21d8cdcf1032 0x8040fd8ad19b0e 0xecc5f4872d07be 0x175c1554d858772)) (q (w 0x1f344c781430f5a 0x1d846bd8af28baf 0x8046f98b7d0dea 0x240c3c685d70406) (w 0x9444c781490116 0xbac6c282530496 0x21b443f87f10f9a 0x3614128824b1af2)))) (q (q (q (w 0xb8c1d8888905d6 0x20c43f8887f10da 0x37a44238dcf1032 0x3bc6ef42e38f9a) (w 0x8040fd89b68763 0x17122ebc24b04a2 0x16743724af38abe 0x36de12983b29af3)) (q (w 0x370e042807f0de9 0x1f326efc24b054d 0x17543084de99aa2 0x5445534deb8cd2) (w 0x24244234df38b3a 0xadc6dd4df78f9a 0x21fc43683d7163a 0x373c40c83770fe2))) (q (q (w 0x211c44587cd0372 0x37f66cc8b8c9bf7 0x37ca6fbcdfb1bed 0x15926f9c1510ffa) (w 0xa9a2b2c7110eb6 0x1d6e4788bd30572 0x31726fdc3611481 0x1bac33c4c5d899e)) (q (w 0xd46de46eb8da6 0x1b5448685771986 0x14542c98c7f090a 0x291421a8b31060e) (w 0x220437586270c4a 0x27443d68c5d05c6 0x211c440813d0286 0x2b0c4848361034e)))))) (q (q (q (q (q (w 0x94c15482b50cca 0x23a443e8663110a 0x6e46e788190116 0x211c1eb8df70f9a) (w 0xd8420546eb910e 0x37fe17d8a449b7b 0x380616d82d50e25 0xedc1d980b91289)) (q (w 0x2cfe5328b3e928b 0x120421d84cd0981 0x1d9a701c7510e96 0x17e46f684551b32) (w 0x2a2702c5cf18e2 0xf5c6fd4e0780e6 0x2cfe1eb8b3e9bf7 0x1914702804b17a5))) (q (q (w 0xb9c15c82b7076e 0x94c6db8b1d05de 0x220c44285cf167e 0x21b444386650cc6) (w 0x222435c83d710fe 0x37dc4238dcf1032 0x3132375c85b0dd6 0x1baa6fbcc4b065a)) (q (w 0x1a22375c85b1b2a 0x4044864d958b9e 0x38260e181989c0b 0x1be4705c7691bd9) (w 0xca419783569c1b 0x384604588e89c1f 0x322a709cdc31719 0x2db43894e15841e)))) (q (q (q (w 0x1bac1c083871b9a 0xb5c6e64e1785c6 0x1bac70b84150832 0x385e34e87ba9b9b) (w 0xbd270cc36b0f4d 0x167444c4a939526 0x2c1e1348b069c37 0xff270eca250f4d)) (q (w 0x387e1e383cd0512 0x562710c5531449 0x2092711c6ef0e06 0x38c0d44e258116) (w 0x38a609e89fc9c4f 0x38ae2bd86271079 0x38b620e84210a75 0x2a4e0e980b91525))) (q (q (w 0x261a717c0e30349 0xd8c3784e31887e 0x2040438e229c67 0x38de4fe80769c6b) (w 0x1f2403b8c070351 0x89c14389c89c73 0x38f626e8ace9c77 0x349a71fcbf300ed)) (q (w 0x11ac2bb4e418a4a 0x390e36a86d30a3e 0x1f12722cd5117e5 0x127c3c24e478116) (w 0x26543c4449f92fe 0x1fd4711497f92fe 0x3544076877c932b 0x3ac5f94e498a5a))))) (q (q (q (q (w 0x35260068d489c97 0x5aa726c52f0b05 0xaaa727c00f001a 0x2146524e518406) (w 0x2ebc2718509092a 0x171c22b85830b0a 0x32960a2859f0b92 0x394e16a82db1011)) (q (w 0x227c43a88031949 0x69272ac8b90f6e 0x22a2726c5c71c9a 0x10fc6384e5792a2) (w 0x26d41e24e598406 0x30264548c08936b 0x3472dc1d706ad 0x250c4334e5d8012))) (q (q (w 0x11e44fd49438f72 0x39860458bae9cbf 0x1ee24a6c5291299 0x51444a4e6387d2) (w 0x393c1e64e658f72 0x16a43a54e4f9a92 0x2acc43a45a98b5a 0xab22d6c42110de)) (q (w 0xd72733c1d1039e 0xf3c6de4bb19762 0x39ae1f4881c9cd3 0x69a726c1511c99) (w 0x38c5d84e6d8286 0x114422e4bb18352 0xedc15088e89cdf 0x39c60a883d7163a)))) (q (q (q (w 0x1b0a1d7c3af0551 0x1ea2739c5e70bc6 0x102a73ac8491cc2 0x1f743e28e7786d6) (w 0x21f407c88329cf3 0x39f60a587409cf7 0x381a3a4c7490dc1 0x12542c24e0785aa)) (q (w 0x3a062cd85c91cff 0x2912741c2630791 0x57c6d64e8599e2 0x3a1e03981989b5b) (w 0x21f43d68ca51111 0x3a26436887f0fe2 0x2772727c8091c9d 0x2a6c6ce4e8b8aa6))) (q (q (w 0x3a3e09e81a69d1b 0x3a46002800702e1 0x44a749c1511055 0x3740ca4e958052) (w 0x36c0994e978b62 0x39764048e5c9d33 0x393272dc1db1cb5 0x260445d4e9b8b3a)) (q (w 0x3a7605c8dc29303 0x3fa58ac38d1629 0xec45c240ff8dfe 0xe0c17d8cd88dff) (w 0x3a8606d81369d3f 0x2ec60458b411761 0x1b52751c0670149 0x1c0c0aa4ea59a4e)))))))) (q (q (q (q (q (q (q (w 0x4043ab41558dde 0x13345794703820a 0x1614557858295e7 0xe5c35686d4955f) (w 0x32e61018cb89d4f 0xf1a754c43f0bf9 0x291c36c4eab85fe 0x3abe02286f49d5b)) (q (w 0x3ac61f983f11821 0x1c4a759c8c30329 0x38643de4eb587e2 0x2400787769c33) (w 0x3c3ba4eb7801a 0x245a75cc00d0012 0x3aee44687f510de 0x201c4518877122d))) (q (q (w 0x166c2cc874a9d7b 0x201611b88049d7f 0x652760c59d1125 0x2f5a761c3f9052a) (w 0x28a5efc2eb17be 0x1ae0928b4b00d6 0x1b4a494c92906fd 0x13643a046ad8d5a)) (q (w 0x3b1e34686d29d8b 0x14e429a80b71a1d 0x14dc66385389a1f 0x331c0d08a1a998f) (w 0x331e2a9808500fe 0x171c2e2819f1cfd 0x331e2a98cc70b36 0x161a73fc1b30f55)))) (q (q (q (w 0x277223fc14f08fe 0x57c3f64ec986c2 0x3b361438d489d97 0x3b3e045820312ed) (w 0x32d2768c1b30f51 0xf3c6884ed38406 0x3b5e2a986c69dab 0x1ebc04581b31a99)) (q (w 0x69276cc8490f9e 0x20246e54edb8366 0x3b7e19b86949dbb 0x3b62770c4d51565) (w 0x94c45b4baf975e 0xfb45b64ee390a6 0x39760078e5c9dcb 0x1f1a773c1c91621))) (q (q (w 0x4244434ee98116 0x3bb60d989f89dd7 0x2ebe6a68baf0f51 0x7926a6c5af1039) (w 0x6cc54a4eef8912 0x3bc66488414952b 0x3bce3cc81bf10cd 0x3bd60dc81b70f11)) (q (w 0x3bde0dc81bf0ef9 0x3b760078cef1db9 0x3c00680090fed 0x6dc1688d449df3) (w 0x6dc0d9877a9df7 0x1df40dd879e9dfb 0x229475c4eff9dfa 0x3c0621f88b09d73))))) (q (q (q (q (w 0x3c0e44c815110ad 0x215a77cc88f1df1 0x39d43e34f058ac6 0x3c1e61b85c69ceb) (w 0x1ef2782cf050f0d 0x16bc3dc4f098b5e 0xb4416e8eb89e17 0x2de65bc87dc9e1b)) (q (w 0x3102787c299014d 0x1062788c2d7038e 0x3c5616b8f13838e 0x8cc11f8b2f1a71) (w 0xd72119c38703da 0x38c5f94f179bee 0x3c6e46485c69e33 0x1ee278ec9dd1811))) (q (q (w 0x1b9278fc7990376 0x37a790c88b199e 0x3c8e0c981990a4e 0x2022792c29d1c71) (w 0x19945618a4514ae 0xd6410c81109e4f 0x3042794ca4506ae 0x392c3cf4f2b9c96)) (q (w 0x2c4472587d89e5b 0x3cbe2d78f2d038e 0xb4468cc3f71a31 0xe047968f2b1e63) (w 0x1042795c5af1e5e 0x2aa40d24f2d85a2 0x2c6a797c0eb1553 0x1a6c36f80df09e2)))) (q (q (q (w 0x3b5c5d1819d0fb6 0x30443ee807313ba 0x3bc41b083810716 0x6dc3e38c910b2e) (w 0x45479581ad1dfe 0x2bc43ec4ed78b8e 0x3bfc0db8c911e57 0x3b5e08a8ed7035a)) (q (w 0x3cce1fb83f51df1 0xfea79ac1c715e1 0x3a79bc4131626 0x1c5c794860b14ae) (w 0x25641828b2f0b82 0x192c5424f298716 0x299c0628ae913b6 0x84c542c1110016))) (q (q (w 0xc145978d1d06b2 0x171c2cb8f2e9e73 0x1702797c555036e 0x2982672c66519ca) (w 0xa44e14a6187da 0x3cf60db8bf29e77 0x345c5224f3f81d6 0x104c1fb87ac9e83)) (q (w 0x1c4c42382d31bca 0x10d43658b629e87 0x17bc64b8aa5146a 0x1e8c21789e4954b) (w 0xb4c2098aa50d6e 0x340427a85ef1012 0x291417082fb1e86 0x2d8e33186650bb2)))))) (q (q (q (q (q (w 0x272c6f281c70f59 0x3d161708713108e 0x5f40b48e2f1785 0x3d1e2ca858d027a) (w 0x12240f3810d14d1 0x254440489cb1e8e 0xbec1838f4509ea 0x2f0a534c669148a)) (q (w 0x3d161ae85490066 0x35f47a3c60b0d31 0x3b1e2ff8ec69e93 0x3d2e63986031231) (w 0x183e1ae860f0a91 0xd547a6c53f0c21 0x3b1c6808f4b0d96 0xd5a7a5c4f51e92))) (q (q (w 0x128c2ca4f479e8e 0x71c28f85ba9e9f 0x111c3048da09ea3 0x17c4f28f511232) (w 0x2ef44e58f4f090a 0x38c7a382fb1012 0x13d452f89510c1e 0x368614e866f110e)) (q (w 0x28027a8c5971e35 0x10ac53d4f539726 0x23dc292858c94f7 0x3d5660b86970c92) (w 0x2cc45c986490b19 0x2f0c0b484490afa 0xd446b185490a8a 0x13d44a886691eaa)))) (q (q (q (w 0x18245c9857c8c93 0xd442a48545088e 0x29ee53d88f69eab 0x23dc217852513c9) (w 0x2d8c5348da09eaf 0x29a614e81b71e7e 0x1b1c2e386df1b6d 0x211c4458c79110a)) (q (w 0x13d453d8d0096c7 0x176465782e116c6 0xe041b086650cc6 0xe2c3244b638716) (w 0x17c539857c8c93 0x15242a28935088e 0xc1c1a88a5f1ac6 0x3d5c34986970bb2))) (q (q (w 0x221c27a89510c92 0x454534838b16c6 0x3cda534cf3f036e 0xe1c0f581ed05b2) (w 0x3cfc534888714e7 0x42c7778f4e9b43 0x19a47a280e3021a 0x1642777c38709ea)) (q (w 0x3d3c5de805f1ea2 0x183c7a380e31e96 0xe1c14e866f14be 0x29cc6d08eef09ea) (w 0x29a60db811514d2 0x347a539c1c71b99 0x347e0f581ed07f6 0x368643e8e11108d))))) (q (q (q (q (w 0x2a24369856b0c5d 0x71c7834dcd8716 0x325c3178c730a96 0x20244e58dcd18fe) (w 0xe2c4ac8a4505f6 0x37363348663053a 0x194414b82930825 0x29140ed8eb904ce)) (q (w 0xa440cd4e11853a 0x104a79bc3f70826 0x3d1616880a7052a 0x15f4467842d1012) (w 0xd7401980250a8e 0x27b27a7c10d1986 0x3d6677c8c0f0b3a 0x3cdc7adcc371e35))) (q (q (w 0x11cc63685b51eb2 0x3d3c0ed8e11090e 0x291417d869101be 0x37343348663053a) (w 0xa6a636c4ed09f2 0x3d6c1fb806d05a2 0x71c6c14e1183ba 0x191c1fb8e111d22)) (q (w 0x198c60b8d4b0c96 0x672323c38101be 0x12cc52e4e11838e 0x1b41338e110b6a) (w 0x1234328426787ee 0xa2e14580790532 0x5c414581c70325 0x1a4475c83f704ce)))) (q (q (q (w 0xe0406f8f5b0c8e 0x45427c84ed18da 0x3cfc6d08dcd0cc6 0x3d6a133c1b714d2) (w 0xbec40489cb038e 0xa6614e8a450517 0xb4405380731eb5 0x27a42be842f09a6)) (q (w 0x2f042a485450892 0x1a5c67783511786 0xa641c08a7b0d26 0x19a46e6826712a2) (w 0x29a46d081150cc6 0x1242133c1b71e7e 0xd7425b821b000a 0x14f463186710b6e))) (q (q (w 0x1b4c1fb8295052e 0xb4c63f84131512 0x25643328f27148a 0x31ca14cc4f90716) (w 0xd646be8a9f0c0a 0x18141ae448d8716 0x31fc54486d30a7a 0xe2c14c866f091a)) (q (w 0x3c9c55286928533 0xe2c4ac86651586 0x31cc30185408c8f 0x180c3658f4c8c07) (w 0x3d1c1aa8ec70d26 0xa64323866f0c1e 0x11e47ac42998716 0x2eba301cef91a8e))))))) (q (q (q (q (q (q (w 0xb4c20983f70116 0xa7452282fb0c06 0x191e2ce8ab28c07 0x3462338cef91a8e) (w 0x5442c146cb85a6 0x30dc73a8ed914bb 0xcdc5ad4a7b836e 0xd5c3058caf0d2a)) (q (w 0x303c2ce8a5c954b 0x71c4e54baf9df2 0x2a9417d8baf1783 0x368414c84d514f6) (w 0x99c14e81b71e7e 0x3d447084aa594d2 0xd7c08681e700da 0x305c6a5860b07ee))) (q (q (w 0x318e1c080df0cca 0x10d43f78bdd0c21 0x1b60f9807900da 0x10a416881c70041) (w 0x1b470885b5095a 0xd3c1a88baf07ee 0xe0406f8c630d22 0x13b427c8115154a)) (q (w 0x368414c84d514f6 0x99c14e81b71e7e 0x1b2c338402194d2 0x8433786030702) (w 0x6dc13384d514f6 0x3d1a010c29d14d2 0x99c14c81150516 0x29a40db8f3f1b42)))) (q (q (q (w 0x19940108951053a 0x1adc290854080db 0x3d5460b86970c12 0xa6408a806d0702) (w 0x6dc79f8da104ce 0x1b6010829d14d2 0x28042158b931469 0xa64010806d0bb2)) (q (w 0x29a46d0829d04ce 0x1522010c1b71e7e 0x3c5468f406d8c1a 0xa2e313824684cf) (w 0x8414cc38704cd 0x3c147768c248043 0x7b466e8a52869f 0x18361c08d4a8c07))) (q (q (w 0x30dc5a88c731e35 0x3bbc209823907de 0x19a42e08ce71e72 0x29843068b2f0cc6) (w 0x12347a4460d860a 0xe2c7948a451e96 0x128c1e3448d860a 0x12346578cef07da)) (q (w 0xc143068cd501c6 0x336c30585d8891b 0xc141ac89c30716 0x772246c60d091a) (w 0x2a7a338c10b021a 0x31cc4ed8f3909ea 0x8e466f83590bb2 0x12341c38a530426))))) (q (q (q (q (w 0x84182860d19aa 0x860db8115053a 0x1452246c2b51b01 0x3c7466546cb8946) (w 0x294e0718f3c8fdf 0x2cd2530c3f71615 0x332469c4a6985ba 0xca45344a7b8716)) (q (w 0xa743d280070622 0x1e943028df68f4b 0x25641ac835d14f6 0x183c10d47a58716) (w 0xc447a18007019e 0xb8416e84130652 0x294c14e835906ba 0x2222307cf3f0042))) (q (q (w 0x29a64458c7913ba 0x1c06786651785 0x1fba53dcb3b06be 0x19e23f7cccb0ac6) (w 0x151c28b88cf1e1e 0xcc015899905a6 0x86c61487ef004a 0xe045348a7b0cca)) (q (w 0x1e9414e860f06c2 0x45479f802114a6 0x19a45e18a688c1f 0xd7c00380cf06c2) (w 0x294c3d28b3b06ba 0x233e08a8f3f0042 0x10bc40484d31e89 0x27a447e857d0866)))) (q (q (q (w 0x33c04885490a8a 0x23f61ac83110016 0x171a53dc9dd1179 0x12342094aa59e16) (w 0x12361c083590652 0x2ebe2e38a7b1e11 0xd641b08c639e62 0x10b424683110012)) (q (w 0x151c2a585170afa 0x1c01988871332 0x233c0fc86690436 0x8452987a5053a) (w 0x183c08a81b71e7e 0x86424688fc919f 0xa74443835d03f2 0x8452987a50c1e))) (q (q (w 0x3c22246c1151e7e 0x3cc478d8baf0ac6 0x12341b083810fde 0x4540db8a530f4a) (w 0x385a246c60f0042 0xa9a47ec6c70b5e 0xca420982b51dc6 0x7e410d80070622)) (q (w 0x266614e835906ba 0x23f62e388fd1e11 0x30940a189611175 0x3cc447e8f050ac6) (w 0x26641b083810fde 0x1e9430788cf091a 0x840db811514a6 0x1ba426687f2891b)))))) (q (q (q (q (q (w 0x21dc40388a30b4e 0x183e2e385cb0936 0x1fc1568049034d 0x123614c848c8f4b) (w 0xe2c4ac8cd11d09 0xcc2be8bb6919f 0x86c2168433000a 0xd7417b8cf10e26)) (q (w 0x23f64678a4517b6 0x19e41468e290791 0xb4c1f685cb0992 0xe0453487ef1852) (w 0x45452988fd06c2 0x19944678f3f036e 0xa36010829d091a 0x31ba47ec2f719a9))) (q (q (w 0x34e24ccccf11a2e 0x19a41c588fd0c0a 0x256414e89991afa 0x345c11346058716) (w 0x318c3f7499999e2 0x26623f7c3610702 0x1fbc1ac8a69914a 0x84246860514a6)) (q (w 0x7a23f7c28d036e 0xbdc4ab83eb18a2 0x29ee53d88be92af 0x3c5c5224baf86c2) (w 0x2912612c38b12b2 0x30945d7829d14d2 0xa343f7848d0042 0x2d5a146ca53053a)))) (q (q (q (w 0x34e4317842b08d6 0x1fbe1c58a4505ee 0x25aa529c38714ed 0xc0c0f28679090a) (w 0xd642c982110472 0x38c331813d06ba 0x30dc0458bf3034e 0x172c2e384c90b2e)) (q (w 0xb6420983ef03d6 0xfbc5944a69870e 0x24d4020860e94ef 0x39c1ac802f0606) (w 0x7ac5f980e301ca 0xa34534838703de 0x1d02017c1b7091a 0x131c26284950096))) (q (q (w 0x39c0d38547086e 0x2fcc04580e301ca 0x15842ae854b036e 0x203c43d811518f2) (w 0x233c146c5631156 0xbc246829d0cca 0x8430288be8c1f 0x183c0178563091a)) (q (w 0x21ec3f7828c90f7 0x1234010829d0c1e 0x294c146460f805e 0x21ee307802f0042) (w 0x7bc0f58f191a69 0x32144434a69870e 0x1b5435a851b0a96 0xe1c0f6854b18e6))))) (q (q (q (q (w 0x183c43d8a69051a 0x6dc010848d005e 0x244d740219e7e 0x24679402f9012) (w 0x39843de428d801a 0x11842a4448d9132 0x71c0cb44618a8a 0x21ee16b8f408c1f)) (q (w 0x16bc534cb130f3d 0x841c585c71653 0x319c14c8ed696af 0x29a214cc0210b8e) (w 0x171c3e785af16c6 0x8414c81151436 0x171c1b08b288533 0x1f7414c87db13ba))) (q (q (w 0x843ec802116ae 0x2bc41c38c908533 0x6b477f87d91626 0xa6601081150532) (w 0x18745228c7f1469 0x1b543ec86270c4a 0x158c3ee838b18e6 0xa642a585550f9a)) (q (w 0x2dda14cc021053a 0xf1c1e28359018a 0x29a61828d1d1a1a 0x84594c6650fb1) (w 0x1e7c6868b5a96af 0x233a5b1c5c70b5e 0x343459a48cf94a6 0x31cc46787ef047e)))) (q (q (q (w 0x294e2a585630fba 0x2d8c0d68c9b1dfd 0xa745348b5714a6 0x294e0108299022a) (w 0x27743ed8ce50fb1 0x1f741c38361053a 0x1f742b182990716 0x860108a530716)) (q (w 0xa666ea83f71d71 0xa6460089610f71 0x1eda14cc853116e 0x7245a64a53944a) (w 0x2d5e332879894d3 0x199414c4b638042 0x99c3348b631a22 0x2dde6f287b88533))) (q (q (w 0x10425d7ca250f51 0x2e7c6a24c2587f6 0x30a615a8410973f 0x31464ac8c4d1915) (w 0x3bb2631c0330435 0x23963bd8de511ca 0x71c5e08267173d 0x99e010878711ca)) (q (w 0x1064472c2d71e19 0xfea5cfc1c91baa 0x10644e582d71bfe 0xb5c6124c6d882a) (w 0x31b2612c1ed03d6 0x72414c829d173e 0x32fc6454b9f84ce 0x375450c8c6f948a)))))))))) (q (q (q (q (w 0x25bc6374c7f8392 0x2e7c63f8c25148a 0xa6414e82670392 0x22dc67d8bea84cf) (w 0xb5c648496f917a 0x1df40e289eb0832 0x31b25cfc2670042 0x1df414e8b9f0392)) (q (w 0x31b613382990042 0x6b47738c250c5d 0x1b4c2a585730b8e 0x1b943ee869b1512) (w 0x1e7c2d783e1103a 0xa6463687db173e 0x84133877d0f8e 0xe047988d4484cf))) (q (q (w 0x841338389070e 0x31e4324878e8533 0x20743cd85c7154e 0x50c17089610f2e) (w 0x1dec2d783e11bca 0x1e1c3ce82991dfa 0x99c1c4838b0efa 0xb5c75b42678042)) (q (w 0x27e446587ae8533 0x2a261f78b5a8c93 0x3ce42ec8d37124d 0x1704306871706b2) (w 0x2d6e1c58305165e 0x2d8c5ad88cf0f31 0x99c010829d0f3a 0x3d1c0068b6e96b7)))) (q (w 0x19a45ea871711fa 0x2cbc109830506b2 0x30961c48ee6973f 0x152c6bf860504cd) (w 0x22fc1338c9d154a 0x2d6c1c48b9f184a 0x302c29d04ce 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1053922586415644778),(16,106115153387545),(23,569521333595312034896233693334),(30,116561924137097),(50,5435913577717680563731221985787914),(53,5050884557557899757635861214249099),(54,8523418197380820164758),(59,1425454),(61,53199082463666751589662856),(108,64383048328715367900954771),(127,118477903405421912725274630),(159,123615100178952994481725446),(170,1338782645162543749576811622776838),(180,102265051635847),(182,119859250954395),(183,7822338331537795268742),(186,9135411188751258165245873797788206449078548275226),(187,100059920646177),(215,247715023881977881),(230,80273610948643),(235,91819019944070),(236,94018043199622),(237,98416089710726),(238,124804368777350),(241,14905419600110310195234),(242,92918531571846),(243,95117554827398),(244,99515601338502),(251,194621209362531),(260,6494033124652764741768),(261,10847144907794660253702),(262,10847144912192706764806),(269,1035923583082487942),(270,55919534564749182701256838),(271,1035927981531652230),(275,869297544769175725),(281,9187347846252058779817),(286,594274090083935937877033205900),(300,163425616307353245215308726278),(301,10994736874783114616842),(302,10994736881380184383498),(307,106115355828271),(311,1053944579064430763),(312,1053937981860438154),(313,579413066993516285054074077322),(316,16616688737389691836617105506075492358),(322,2454419177555428222005336946761757),(325,75264524430413293931511944),(326,1026919682631073959),(332,68915892971991566094925852),(351,7896075754493575372886),(353,8892294512816187367510),(356,20106662767097666646072554816033570850),(369,117660227911766),(376,11289668611578937106450),(377,11289920813158069854226),(378,11289920815357093109778),(389,73450582456316567458594962),(390,1089973376620331187),(391,1089971177462849682),(392,1089973376486105234),(393,1089973376620322962),(397,36272091640008663909163026),(399,7748452263954849112118),(423,74960263707547539511435286),(446,614054529363309102598229131288),(464,7084382990303103352984),(471,2250768515762013560846),(472,117570471175457090184601610),(525,1085473625686343840),(531,14794739153262386675778),(546,8966104026352293486731),(558,102158438020457321854566470),(560,9150553451042148909206),(567,1049431082355728518),(575,481935193410887691),(576,12175328519691929477130),(582,74961444299150661918130207),(583,1053962723422060682),(591,1116992773347090489),(593,85214298890262),(626,12470404365078758055954),(627,12470512451469814947858),(628,12470512453668838203410),(648,1058448728716075162),(650,120410617782426),(661,73752592536779443454320793),(673,68916704763853643288092819),(690,2434136767347830231678982132613144),(700,136354006220952),(701,819754099772031030),(724,15052993575241854238749),(726,128657490935875),(731,14832844956),(732,1094495120471548054),(736,73450729886136926427529384),(744,194620672491619),(745,194621209395299),(746,16242262243),(747,2028404386284037923464322595741730),(748,15705358563),(749,1090000867967975594),(750,1859759),(769,74962366987675259633025193),(770,69822587350181992387051551),(774,4929207423843390744692209223991327),(775,8117436690524915581076),(780,1621353597059530792),(781,1621361843598065704),(790,1117024664621465800),(791,1080992019110232232),(792,74962293209714411527602344),(793,1117024664621359281),(797,3948017612971368079386),(803,7181394002),(804,8043483010116975058966),(812,269902968788123804504984715298),(815,131957302050988),(816,130307833176236),(824,1022435325195247754),(825,819738705199775883),(826,15906709713),(852,16711983320),(854,1121529913448792245),(856,136355885498585),(857,136355885498548),(858,134706416484532),(859,136355885252788),(869,8080619772908620996630),(877,32887555829238513279856572366180244096503817838664),(884,14351864145614343323654),(885,117660630597718),(886,14499438098204019736582),(887,14647012050793696149510),(888,14315123789751604543522),(889,2312442300355490579888528234397714),(890,14942159955973048975366),(891,15089733908562725388294),(892,15089887040847405711394),(895,136123914217833424300824916365043906568202),(897,824242854582894622),(899,3318043),(900,3350811),(901,3318049),(902,14499591230488700059682),(903,30225506907821285801525282),(904,14499591248083033849922),(905,963869287847886934),(906,3186983),(907,869297544769192109),(908,3186987),(910,6241755206),(912,3350823),(913,118761685434439),(917,30225064172451068622733346),(918,16624574905800796888358939),(919,3186995),(922,3350835),(926,3350841),(927,80273610948675),(928,2028448957264014187361744988487686),(929,3318099),(930,14942313105852063088706),(931,80273610948709),(932,287234129338191203542279716930),(933,15052993570294320398402),(934,66528171884636),(937,3187027),(939,80273610948638),(941,10414347790484321837123991943414690491953320181770),(942,1035908187906162790),(949,123615100178952993743429642),(950,269902968788159846498022473772),(951,1089951383434608754),(952,297140974714950986839901093940),(953,70730646769417284110114830),(954,131951194357894),(955,702641815480746012),(956,1116972981198831736),(960,684627416971264024),(977,136355885326525),(978,211690075355078667),(992,3357699279667662995487),(993,1012661248707141040763291541518),(1007,73450582312183786861117594),(1008,1121523865061089449),(1010,819735405792378934),(1012,837749804301860922),(1014,864771402066083904),(1015,5050919226832315608065118324506792),(1017,14315123807345938333762),(1019,981864992377716826),(1021,8412701696994047139994),(1022,98410317701146),(1024,837771247530205330),(1026,126455515504777),(1028,1026919683100868776),(1030,292766415130460189),(1032,2454431560583041301546289728946210),(1034,63228495716405),(1038,66528171753532),(1040,118210788769875),(1041,544992186337779753),(1042,391843406298734606),(1044,136355885162676),(1085,569521333964278447066112729262),(1121,125359158403281),(1122,1117019161626460249),(1123,131951596871769),(1124,136355549216857),(1125,409860003831472150),(1126,102816283074587),(1127,616567288468572639522555617454),(1128,1026940026482163865),(1129,48383880863775),(1130,8486484160886587252763),(1131,100615380738099),(1132,1026940026280878283),(1133,584376615431939793531317059724),(1134,1094475876802961555),(1135,463901001410535466),(1136,131956026343517),(1137,1080949676838461499),(1138,12953485489),(1139,58830449516621),(1140,409860003831472142),(1141,481917598943272974),(1142,66526292607008),(1143,1094477525801844870),(1144,282280554095039643588122443794),(1145,544971292731129894),(1146,35738087784496),(1147,136355885252793),(1148,66527701721141),(1149,118211527385238),(1150,8633945524040772264110),(1151,1040450275608158358),(1152,247715573772001294),(1153,30238650343438),(1154,837771247731761298),(1155,35738087784480),(1156,35738087784479),(1157,1121523864993988761),(1158,963850593868234838),(1159,55314591967526261657600136),(1160,2176963522319282823190),(1161,1085473625417785504),(1162,707150362641645626),(1163,2028448957264014187371642338213922),(1164,1094495120471548102),(1165,869298093920985248),(1166,9150548936445525671993),(1167,1040432131183337622),(1168,1117010367546597430),(1169,75263602133733207933354120),(1170,1121530462063755417),(1171,9187573042176412975271),(1172,2434136759790973803798492227059736),(1173,133606032556210),(1174,16309330098),(1175,846779546229497995),(1176,103366643826827),(1177,986407080079573139),(1178,824241204979908742),(1179,1121524414682021974),(1180,7674566194725722882183),(1181,1085473625686253728),(1182,121508719665298),(1183,539802914745270831757384581259),(1184,8929260079443331440723),(1185,1080969474154561568),(1186,2312442300960211771139970346336296),(1187,8929070911221921120426),(1188,1053905541636317214),(1189,1089999759597133854),(1190,134702188167317),(1191,66196252509633430609363084),(1192,16309330130),(1193,118211795427475),(1194,1035930179346415643),(1195,7121285486199667048582),(1196,16711983288),(1197,842274297670213779),(1198,74962440756647601322213550),(1199,481918149437284378),(1200,481917598876016666),(1201,1116994424628682904),(1202,792727553399939208),(1203,8486484158686758821927),(1204,65289669010057027776749704),(1205,130307833036972),(1206,102816753819802),(1207,8929305124236973367346),(1208,2028404384168011861222355525255174),(1209,2170465435547780508135207559380998),(1210,136347294523422),(1211,481917598876090382),(1212,977380085656101010),(1213,66528171671602),(1214,121510196510876),(1215,1116998270905163831),(1216,9150639005139001606187),(1217,972895731106103367),(1218,463901001343385614),(1219,463924642386993199),(1220,7785512989),(1221,864757652734271518),(1222,990912328639144083),(1223,517946946456313882),(1224,783682963769843762),(1225,136355885252797),(1226,4421788142752551492939548494741510),(1227,1094495120404332698),(1228,68915893003520612515602600),(1229,1026942225639637192),(1230,134704738697353),(1231,100615380688935),(1232,1116998273120706712),(1233,75264598406563314047271062),(1234,544999332425170969),(1235,8634112159971199967296),(1236,75264635363109006095352008),(1237,1035929630799093894),(1238,69519986937908557633470598),(1239,8486326530506415587462),(1240,106115221422129),(1241,106115020226720),(1242,8633923006042299809964),(1243,16616688732438838669006218255830958086),(1244,69520060747405050101547142),(1245,58337054090517623562469515),(1246,74960522106096258303393944),(1247,1121529363693240532),(1248,601675432936124829964601581606),(1249,1094477526070509718),(1250,75264634746043277766869014),(1251,1094477526070542490),(1252,869297544030929050),(1253,106115221528736),(1254,8412683683694915035271),(1255,133605831188693),(1256,1094498968963555482),(1257,136905573990569),(1258,118211594494102),(1259,995408229403050120),(1260,391830761847865369),(1261,1094498968359362743),(1262,66528171720760),(1263,6107578442),(1264,517964540790104090),(1265,247615514018863101733507317766),(1266,1053963273782313164),(1267,35737886261277),(1268,109412682498185),(1269,869298094524833945),(1270,414381198463688735),(1271,2028466291749516060052333485178886),(1272,58829979246621),(1273,13318999609771288756258),(1274,58830449500202),(1275,134702725243050),(1276,265729972281516054),(1277,6107512858),(1278,25840670990362),(1279,1099011914909311159),(1280,1117026313418997970),(1281,98410049232918),(1282,544992185599336470),(1283,409845160357371926),(1284,19109802629869004883880629267339690015),(1285,396364600662482975),(1286,396364600662482969),(1287,391843406298734618),(1288,7453250304037310546059),(1289,8966176068551893532811),(1290,8120770592),(1291,66526627758105),(1292,106115221495968),(1293,6107627552),(1294,14831779872),(1295,1035925232752582790),(1296,522480785875066962),(1297,56630755123222),(1298,5905842205),(1299,100616656593031),(1300,869297544769020057),(1301,6789122479188201341063),(1302,35738154893337),(1303,78617229123606),(1304,1121502422705299616),(1305,17044175241223),(1306,1035946675981140168),(1307,106115221553305),(1308,544983387359035417),(1309,118761685926023),(1310,50583440990233),(1311,1121530462130856089),(1312,35738154893343),(1313,842273746773524627),(1314,8486331036855090659496),(1315,128100017651782),(1316,35738087735338),(1317,8966167083895043580058),(1318,56630755123282),(1319,14160715850),(1320,2434171435411844410366175868420162),(1321,1053928081825923104),(1322,1094498966614499475),(1323,1121529913046130869),(1324,1121530463808970968),(1325,1121502422369616022),(1326,414381199000559647),(1327,1040449725516931207),(1328,8412584596254762442891),(1329,1080992019110232231),(1330,16442425404),(1331,1035943925054292115),(1332,136902151110809),(1333,108807751447820059793752134),(1334,1094493471136735379),(1335,9187514494833447813320),(1336,1121530461929537689),(1337,963876435612901462),(1338,986403780672577675),(1339,869297544769175709),(1340,391843957598208031),(1341,1117025764601692216),(1342,17044175265814),(1343,6107562016),(1344,869297544366366874),(1345,1049444828667314345),(1346,4929195050789858443866263400931462),(1347,35737819283481),(1348,106115422945437),(1349,47833453879321),(1350,8633918497494601515146),(1351,1053958323832209555),(1352,6899883988078893424722),(1353,282270278373146871828672757766),(1354,409875398537764893),(1355,133605831123122),(1356,1012661248707141040763291418634),(1357,15089887047995372142626),(1358,2028456387322249135360833805762570),(1359,119861331779735),(1360,12507189738243388162054),(1361,1121529913046376658),(1362,131951865036832),(1363,8965919311140156309530),(1364,66499000149073487504597014),(1365,1094492920239800467),(1366,136354006221005),(1367,284756435575738605669514952710),(1368,106115489857593),(1369,58830046847058),(1370,4280162597887810429010),(1371,517964540253012019),(1372,8117508750869745868954),(1373,63777848959005),(1374,544999332492271641),(1375,297137347420983308888509530152),(1376,259998239548003133278107533346),(1377,1974499),(1378,1040450275608019079),(1379,698088180959928345),(1380,1085473625619144864),(1381,118761685434451),(1382,1121515066819838012),(1383,50033282244637),(1384,16616688732437931716369072554770653190),(1385,118211594018951),(1386,14462706768234112671750),(1387,282280555275775397087943393298),(1388,1117020815256895700),(1389,5369339936),(1390,2454458794962264474872131665592386),(1391,1089975025887764626),(1392,8929066404872709161106),(1393,851282596369686674),(1394,8929206035155875692742),(1395,2454456320291111741740609283047456),(1396,1094477525197996179),(1397,972895730301067417),(1398,116004651491354),(1399,14942785992609566883906),(1400,132504104698016),(1401,8120926281),(1402,14757656497436332810258),(1403,481939041164943371),(1404,48384350699527),(1405,1121529911972421813),(1406,123615616849935886723506194),(1407,1094495670428213395),(1408,1089990971155439762),(1409,1378133375638200343),(1410,102158511920029105136517204),(1411,846779546028187787),(1412,1121523315305275561),(1413,68915893012521213693763723),(1414,1058449279075721355),(1415,63475173277808086433841299),(1416,132504104665248),(1417,132504104665245),(1418,7969817691493806317718),(1419,7674768884197953224840),(1420,8929215044004330766538),(1421,73753441105024531137265723),(1422,35738087718944),(1423,1121523315305160857),(1424,544986138419888185),(1425,1058452027854921882),(1426,118761684885527),(1427,116010490167411),(1428,1892382),(1429,120960977158219),(1430,8634067138824306376842),(1431,1094477526137757862),(1432,1026942225773822109),(1433,2150183021712667094620374800023562),(1434,1121502422705299632),(1435,5368971293),(1436,517963990832963606),(1437,8929061901822569136274),(1438,517963990832963654),(1439,1121446889112690720),(1440,101709188038688),(1441,517961790601289747),(1442,1121521666105204940),(1443,8965964399367460831366),(1444,391843406231584793),(1445,1121521666105114777),(1446,1121502421899804825),(1447,1094498968963268755),(1448,14563377184),(1449,75264561580636860640370904),(1450,1121529364297220297),(1451,15503392792),(1452,1121523865061171353),(1453,58337422989349952587825183),(1454,16617053857906804222975521130776256530),(1455,517970588104065111),(1456,1121523865061171369),(1457,1040437629076832303),(1458,134706416558269),(1459,247715573772009497),(1460,9187582063672540201140),(1461,9187568547375093317812),(1462,106115489964192),(1463,116009685147786),(1464,8412701700842472407194),(1465,1094478076094898330),(1466,846779546028163211),(1467,1080949676435718175),(1468,1116942737514676249),(1469,66524816048153),(1470,123615100291544634567647238),(1471,35737886433312),(1472,66524815990816),(1473,50581897388064),(1474,117269494144196338226946082),(1475,122407096840658888262115334),(1476,292766964684947481),(1477,292766414929133593),(1478,122105197422654854925770786),(1479,102816485294234),(1480,100059182276633),(1481,133605831155925),(1482,1094503917571219669),(1483,981904030141407378),(1484,1094478076094881962),(1485,869298094323531929),(1486,1094478076094660755),(1488,7121294492848293650486),(1489,8117414157133615882380),(1490,8597119583838906024076),(1491,601707171482019217629267410998),(1492,1121529913046163637),(1493,846779546028318867),(1494,869296444452053046),(1495,837755298503933984),(1496,6751801091344908419103),(1497,522480785270726711),(1498,1121523865061097589),(1499,972895730300936330),(1500,8412701705241055789210),(1501,73148055835491134084399250),(1502,98416425255046),(1503,63778855551021),(1504,106115221528733),(1505,1035946125889290374),(1506,8486488680432355401862),(1507,1094498968963571890),(1508,1094498968963571893),(1509,8929066404873044705419),(1510,73147133372170714242826386),(1511,8523422700980582056135),(1512,599232499111764944048062873734),(1513,2089335797133173826439968242941962),(1514,15369437304),(1515,517946396499173414),(1516,29922832695026112912244742),(1517,1085473625619234989),(1518,128107534688406),(1519,34758831188952601950822447),(1520,69823878784448976383066262),(1521,599229175598864247485581377675),(1522,1089992620221554834),(1523,9003105565702706249862),(1524,32439284441130),(1525,522480785875066930),(1526,56630687957006),(1527,10805280856),(1528,131956025786400),(1529,25840670990358),(1530,981890277789138976),(1531,396364601467789343),(1532,7674768869354546372744),(1533,43985163116575),(1534,117653515919375),(1535,117653515804697),(1536,131953878859803),(1537,56630687907854),(1538,1080990360245190670),(1539,105557411618831),(1540,1089970077414260850),(1541,8412584591307564245127),(1542,68915892971992665942253714),(1543,837768498281513018),(1544,98967590600734),(1545,133055739748507),(1546,864790096045736000),(1547,1117026313418776754),(1548,986399381686542483),(1549,1035945574924869696),(1550,102816753819818),(1551,995415378779332754),(1552,968374537145409671),(1553,134156727500975),(1555,1117012564556595289),(1556,869298094524858417),(1557,224308023312483),(1558,299616854350871959857212489762),(1559,58829979648070),(1560,58829979648014),(1561,8966153565944704819334),(1562,6107578394),(1563,14631010397),(1564,8486321992267675230262),(1565,869297544769216672),(1566,247615514129579596624601300998),(1567,6789163015433339715732),(1568,1121502421899878560),(1569,1099011912359174291),(1570,7969961829223346929810),(1571,96217066496030),(1572,792729753094504583),(1573,9187577558973266985127),(1574,616567288431679170616388649127),(1575,990912328102027403),(1576,616567288431679147526644490420),(1577,132503232192542),(1578,7969898751338826875028),(1579,7969898769480768733332),(1580,914332989407846546),(1581,58830046847002),(1582,132506453704913),(1583,990912328639144093),(1584,599232500292505206097327055048),(1585,1035937327380496551),(1586,486447590205251631),(1587,14630494238),(1588,1049453073729175692),(1589,11326751249810657181730),(1591,599232499111769452597506064552),(1592,517972787932479526),(1593,1121523865061171383),(1594,125906430140503),(1595,136349643120727),(1596,136353804386393),(1597,83571004612638),(1598,869295345208991904),(1600,1049465171041706152),(1601,1103483076057931942),(1602,1049465171511795922),(1603,1089954680358510679),(1604,106115490054319),(1606,106115221545120),(1607,824241750708305944),(1608,869298643206905886),(1609,1085473625149415454),(1610,1121502422503882782),(1611,1121514518809747640),(1612,115459191160925),(1614,1121502422637977753),(1615,8892199938323725557814),(1616,869294795721678902),(1617,65288783476248604570755208),(1618,2332724719933296752947333439938589),(1619,1026937276696076429),(1620,9150562451642387767445),(1621,75263159357832243644145800),(1622,5906112541),(1623,1117026313418735794),(1624,73146875099735434166681735),(1625,120406858768467),(1626,517972787999858726),(1627,869298094457921712),(1628,468430991934283823),(1629,224308023345251),(1630,851281496925184150),(1632,8486475169636828758150),(1633,101167351849095),(1634,2028399433919380983149711151349784),(1635,2454426607916448099260399517687823),(1637,1116991675178483832),(1638,58829979664410),(1639,1089988765688963158),(1641,846779546229465235),(1643,132504104698040),(1644,968375087236792473),(1645,9150679559526753444023),(1647,614091710363008705866069606569),(1648,522480785270988887),(1649,8412701705241055862938),(1651,73450729886136926427553966),(1652,136355684065397),(1653,9150675030637351862389),(1654,465521978879489530049099808910),(1655,124806650757288),(1656,8412557571359201657000),(1658,8412526040113757872262),(1659,869297544769167533),(1660,134706416476340),(1661,133057014079605),(1662,58337570707452373950128295),(1663,1116992770998689846),(1664,1099011914909573335),(1665,1094495120471548039),(1666,1012654900665982928595003260938),(1667,990912328102273181),(1668,869297544769044510),(1669,515037464498629473723766390814),(1670,106115557187614),(1671,14623272696601147065647139783452999686),(1673,1058466323049701515),(1674,68915671624569631903293594),(1675,8412584595156257628337),(1677,1094478076094898346),(1678,1094477526137757831),(1680,85222285762590),(1681,8412710711340798935190),(1682,9150580474289180573846),(1683,1103498469489172659),(1684,792729753094504587),(1685,8596970961753272008843),(1686,788223404419407921),(1687,968374535332282392),(1688,120410617364555),(1689,968375087236792467),(1690,69823878640316744065187990),(1693,1121529363692978356),(1694,9187568546823726858409),(1695,517946396499173398),(1696,1121521114201645228),(1697,1094495120404078731),(1698,810742502202212376),(1699,1053941280395296874),(1700,1026919682631098536),(1702,66528171491357),(1703,481935743770910751),(1704,963870386016215063),(1705,6862873409089941487648),(1706,8928908745346887942176),(1707,85768014356507),(1708,6862891406993494630427),(1709,69518842685763405895426071),(1710,66526628151321),(1711,1035926881885814886),(1712,9150620988537844391975),(1713,8966144560948835467414),(1714,40686628233247),(1715,1094495120404390089),(1716,463918595341410335),(1717,391843957598109727),(1718,136123914136696357036982884273683326713862),(1719,869298093987987513),(1720,265742616665235481),(1721,292766964886265881),(1722,292766964819157017),(1723,265742617134940179),(1724,7785373756),(1725,14905496164052754554914),(1726,1121502422369714342),(1727,1121523315305357481),(1729,65894279435249244284600468),(1730,2028404386284037918960722901221407),(1731,117570471193471488694116358),(1732,8855301948225745174700),(1733,544971292731113504),(1734,106115489980576),(1735,1099011913835569335),(1736,972895731106341011),(1737,6936696433977169379421),(1738,517972787932577842),(1739,117660629778465),(1740,1824012830908153922),(1741,2454461274469120495468819977404434),(1742,1837523629790265410),(1743,1040432681274515591),(1745,614082944101267425730824208416),(1746,846779546430816403),(1747,846779546430840979),(1748,123617129618052973334986786),(1749,11289920815357093109783),(1750,7896048723000072126550),(1751,282280555275775397087943393307),(1752,6936696433977169445003),(1753,846779546229514387),(1754,74962440815202093327859882),(1755,481918149437308975),(1756,1094495670428459155),(1757,2454419169999383567963730437488672),(1758,101709188136992),(1759,66526628192288),(1760,12470512453119216607250),(1761,122406174417886809864421391),(1762,1121530463808970936),(1763,18136064266755552825303066),(1764,9150548914451199721528),(1765,8966135553199758000274),(1767,14362730582),(1768,64684652625860011387723862),(1769,106114684551225),(1770,106115020071065),(1771,106115489980573),(1772,792729753094307879),(1773,7121235932301658308630),(1774,1121529912375124149),(1775,265738769448411174),(1776,2028401909799496433888709266702370),(1777,270248416590946333),(1778,32438948716573),(1779,247715573771911175),(1780,963870386016665623),(1781,1089998668676251814),(1782,13282196221657587449894),(1783,19647221532264442089562154),(1784,544965794837422121),(1785,1094424741257109535),(1786,106114684526649),(1787,616567288431679170616388640935),(1788,164713282278461703394822068178980731805706),(1789,101709188128799),(1790,2028471238975574139169477541355554),(1792,1085485170021507158),(1793,8275485592711739642850351350562826),(1794,64684283546847403920375894),(1795,8892267487368991449230),(1796,8117414155484147163276),(1797,15053083652733704405030),(1798,2434144198313054525625848377425954),(1799,103916131229862),(1801,16616688747293212372292601788047179791),(1802,73146875104243433854066857),(1804,9150404801458388541468),(1805,136354072559709),(1806,819740899994419232),(1807,7084391996402779259034),(1808,66526292213789),(1809,1825580289944514897476308764278790),(1810,391843407305375775),(1811,83015275634702),(1812,85215305531423),(1813,9187527987488173162550),(1814,5839020054),(1815,83015275634714),(1816,463924643527843887),(1817,960671696029278924051612762146),(1818,1825580289944514910987658006249487),(1819,95659659354138),(1820,864786790261981206),(1821,869297544769151130),(1822,517963990765395997),(1823,95659659354134),(1824,1103503417291497651),(1825,9187577548526832779416),(1826,7896026202245907611679),(1827,100059182391311),(1828,819738700904062999),(1829,391839008252223513),(1830,3394610784961363705887),(1831,68916815340722098231640220),(1832,463901001410535438),(1833,1085492866602918065),(1834,599233706930433091446711255071),(1835,15369650290),(1836,4243233078744013266991),(1837,828762946549137542),(1838,8412544060560386654376),(1839,7181393946),(1841,131951864848445),(1842,1080983767805583387),(1843,3154403342),(1844,103916264497184),(1845,544998783004975133),(1846,265729972281516046),(1847,836881924263586380632608612425),(1848,3357600187829664874527),(1849,8121000024),(1851,544971293066715168),(1852,9150404751430273728542),(1853,8043744286519219970071),(1854,136128068440738034159215693611858126782470),(1855,864776894657339423),(1856,50032946708506),(1857,846779545893945483),(1859,8117414164280642871450),(1860,599228873367202122712909873183),(1861,66528171712568),(1862,247616118039010515035940519970),(1863,85214298890254),(1865,6863008500583537827867),(1866,963870385950048399),(1867,66196547657538609962229900),(1868,55617266144289887205113992),(1869,409875398806208543),(1870,1002751380978961247444312219663),(1871,1094492919233421465),(1872,65288783476248604570755222),(1873,7674566196924746129544),(1874,75263602219316446341030067),(1875,1121529912375025817),(1876,56631426211878),(1877,1094478076094881946),(1878,9187451427388851503174),(1879,122406174399872410482499590),(1880,851283145185796126),(1881,564566249851307184059699069068),(1882,64684505060910222651138134),(1883,8412526040113757782044),(1884,131953476337832),(1885,539769061058762446553242501160),(1886,72538648572195291275821096),(1887,15052993575243129356354),(1888,128657491050589),(1889,4462605538907061055616509398958228),(1890,156546505898354161178027518096747805097990),(1892,101712946683992),(1893,58035339130936131205513280),(1894,1026919682966642856),(1895,3948067134974747598879),(1896,837755296490463263),(1897,4243233079294842822703),(1898,106115221364797),(1901,17044376600598),(1902,73450656238788712510881960),(1903,1094498966950027442),(1904,116005658132571),(1905,1080992565912002603),(1906,106115422855328),(1907,132504104665241),(1908,102258474082319),(1909,1080964526151753814),(1910,32437673631766),(1912,7121271967153038532638),(1913,131954281480225),(1914,105563317084191),(1915,10201079841),(1916,981883686357368922),(1917,58337312421501896340283423),(1918,85772107784223),(1919,10470228001),(1920,131956831084615),(1921,9150566947541339070491),(1922,1116994972370542650),(1923,119857237131296),(1925,16107405405),(1928,136902151053469),(1929,106115221553309),(1932,83016282275871),(1933,1117024659184517152),(1935,131951865561121),(1936,9150675049323680153660),(1937,465519862336850895076083253388),(1938,864726315981602838),(1941,106115489857566),(1942,869298094524965024),(1943,120402361966617),(1944,12953428125),(1945,8043649714780571410522),(1946,132504104698013),(1949,8965959893569615552647),(1961,1117026313419038930),(1963,9150688571126202384569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570493,get4 s2570493 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570493 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1de450981670919 0x10640908c730c06 0x339c4ad83590472 0xc145978d1d0b82) (w 0xe245148605053a 0x28da11cc26716b6 0xa7446787ef0466 0x22fa246c2670712)) (q (w 0xe2411c848d1dce 0x28c211cc60516b6 0x6b477e879d07de 0xfb41198eb6891b) (w 0x25645188b4d07d6 0x1de2119c389193a 0x29dc6cf8d171262 0x8cc45687bd07de))) (q (q (w 0x29da302c38912b6 0x8cc45687bd10f6 0x6cc24683890c0a 0x8414e8239035a) (w 0x180c6a2423384ce 0x8e618288fd0e2e 0x99a246c4e11c45 0x183411c46039512)) (q (w 0xf3c66b8f1a8473 0x16bc11c879b103a 0x99c14e86030ef6 0x8e611980210d72) (w 0x180e66d860d0bb1 0x2c8c34185cf0f2d 0x69c2a2813d09aa 0x152c04581a901c6)))) (q (q (q (w 0x1e6c34e89dd1b92 0xa745b187950c06 0xd8411986b904ce 0x8e41c083871a8a) (w 0x2bc43cc42398042 0x6b477e83ef0c07 0x8e613380210472 0x1c4c302c1c91395)) (q (w 0x3bac1ae821311fe 0x23f4552854b0aa6 0x8e41c48a290cca 0x99c334829d0466) (w 0x98c0af89c88467 0x3ae40f989988c1b 0xa7452282f71dce 0x99c11c83890466))) (q (q (w 0x1fbe0e48a188467 0x8ce11c83890466 0x104243dc7b31d6d 0x3cb247ec3ef038a) (w 0xe2451448ff87da 0xfac1f682989333 0x26643d984150832 0xe2411981ad0366)) (q (w 0x255a119c2670472 0x345c6088a451b3e 0x34344ad841105ae 0xe243e981c911fe) (w 0x8413382330efa 0x15544434021853a 0x155442342338f32 0x15543d642398f0e))))) (q (q (q (q (w 0x3c7c2e342678ef6 0x1ece1fb893a8533 0x292a237c24508dd 0x73c6bd48ff8bd6) (w 0x255e1f88da69277 0x1baa4ccc33d1c91 0x31c6694a1994e6 0x28de0f68d3c9463)) (q (w 0x2f9a3efc2f70fbd 0x3bec77a4a4b800e 0x2a261978cbc94e7 0x30b23b6c5e50ed9) (w 0x179432c4b5b83aa 0x175e0e985d68cb3 0x26da4cac86f1329 0x256462649b783a6))) (q (q (w 0x2e7e0f68cde96c7 0x2d6a5f3c9591bed 0xe0467e4b5b8bce 0x281e0d98a06984b) (w 0x3292035c12100d5 0x25bc45841218366 0x10bc596496f917e 0x2cb624785010a32)) (q (w 0x2eee569802d1775 0x31f2616c28704e1 0xb9c4084c4d85ae 0x1a1432a865709b2) (w 0x1a742e78c650d06 0x31b621f87d489b3 0x16442c6830718b1 0x135462f4c598d32)))) (q (q (q (w 0xfb41f58c0898fb 0xfbc0b183c898ff 0x326e716886c9917 0x76a652c2c500ed) (w 0x154c4234cbd8606 0x2bd60018af4908f 0x8465fc66700ed 0x32bc6128b2e9993)) (q (w 0x334e165807699a3 0x31e40e381ad1549 0x225479787d8954b 0x335644387991436) (w 0x3352552c1c91549 0x26cc75c4cd598f2 0x3c7c1658c4d1e62 0x2a94010807719aa))) (q (q (w 0x246e1fb891a989b 0x2a9462683891919 0x2a96664802100ee 0x3ae2626c02100ed) (w 0xd7417b8cd5841e 0x3ae266bccf706b2 0x6b40d24cdd858a 0xfac1e18415027a)) (q (w 0xd5c07182af0fb2 0x33dc66e82f706b2 0x1dd41348d28855f 0x3ae4086810b041e) (w 0x104c1f58cf719ae 0xabe6268aa5055e 0xabc1b088c714f5 0xc1466842af917e)))))) (q (q (q (q (q (w 0x19ac2ec82af19b6 0x33dc66a42af989a 0x4241ae82f7189a 0x2a94157838919b2) (w 0xf0e3358c4c855f 0xb22463c2cb1899 0x1a0c1ab850b03f2 0x195c2e782e105ce)) (q (w 0x214c40e86e30caa 0x21dc67d88b712de 0xf3c45888bd100e 0x231c1578413117e) (w 0x33464648a7a8593 0xb26164838906c2 0x6b451281c91191 0x231c20c81c70f72))) (q (q (w 0x340427a8f568713 0x51c31d83b6918f 0xf8446388950b4a 0x3cc43dc463b916e) (w 0xe1c4298eb90c76 0x176455283890702 0xabe1e182c9055e 0x3852164c5971039)) (q (w 0x13d42c6438983da 0x231e3368c4c8c77 0x152c56542af855e 0x31644e78a00954b) (w 0x33241574c5989ea 0xe261c38388855f 0x332a038c071096d 0x221a66ac7130aa6)))) (q (q (q (w 0x215a66bc8bf0aa6 0xb1420c4847908e 0x1a244cf85fc99bb 0x15142a384d5086e) (w 0x337e1818d32933f 0x1182672c5cf133d 0xc1c08586970a42 0x24ca673c4f914da)) (q (w 0xde43c04cf38216 0x3bdc3e44cfd8fda 0x8dc10d4d119dea 0x2ac0c480a68437) (w 0x33441bc87988313 0x27da11bc2af10ce 0x336c6578b2f0562 0x27de18285dd1846))) (q (q (w 0x1f7e2ec87df195d 0x270a611c3051426 0x2a144d6c305135a 0x19ba542c23713ee) (w 0xf5c5bd4cd18912 0x346643388530f32 0x26ba542c2af150a 0x3c1a68fc3030216)) (q (w 0x34a6611816702be 0x128c6114d378eea 0x34dc2b187810efa 0x27dc67389af01c6) (w 0xabc11b83051a22 0x1a746bc4237950a 0x8dc1578d18950b 0x256c4d58a42846f))))) (q (q (q (q (w 0x33442c9495b8202 0x1ee444a859702be 0x26ae5128a1b0b8e 0x26ac668c1b90fb1) (w 0x219c11b895b0eea 0x2e3420649ab855e 0x36746cc8a9b19cf 0x18546688d198b8e)) (q (w 0x31f43414d378d86 0x173c2cb87b9112a 0x22dc2e38a251436 0x22f43358cd11162) (w 0xabc43389ab19f6 0x151459389ae9357 0x216c34e8b278212 0x42449a4d3990d2))) (q (q (w 0x154c2a58d389a7b 0x22f45938cd69a73 0x26ac2a5823719f6 0x33960848ce4964f) (w 0x22dc6a5c4d51441 0x335c33581090a8a 0x2c9c4588cfb117a 0x26ae11b89ab0a96)) (q (w 0x6cc611815f0f55 0x308a593c7c90fda 0x6e43ab879f02be 0x396a593cb27037a) (w 0x34a466dc1dd19b6 0x256c5938eeb0aa6 0xabc4d589f7135a 0x33ec69b49ab846e)))) (q (q (q (w 0xdcc40388771162 0x219c53d8e7306ee 0x37f24fbc2af00ee 0x6e4206881d05ce) (w 0x22f43ec83d70d0e 0x21dc451885319f6 0x151426a8867100e 0x154c2af86eb0212)) (q (w 0xabc03b89f70a96 0x10324fbc9ab046e 0x1b8c408828119a2 0xdcc2d585a70d86) (w 0x21dc4038a7b103a 0xf5c45e8cfb1162 0x26ac42982af10ce 0x102c1eb88549a53))) (q (q (w 0x2cea69bc6bf0d3a 0x22da6bdc35f019e 0x22c445e8c710cd6 0x151c21b8d7b03f2) (w 0x154c37581090a8a 0xabc4fb8d290a96 0x1fea4fbc9ab046e 0x113c771848902c2)) (q (w 0x2bfc68c89450eea 0x1ee444a82b9056e 0x2c745c0840b0b2e 0x19ec2e38a251436) (w 0x22944518877100e 0x1dc668885307ae 0x19c0544d29867a 0x1dd46c0c1c3011a))))))) (q (q (q (q (q (q (w 0x1ee444a82b515fe 0x286c58e85970992 0x33442e385cb144a 0xabc43388531a52) (w 0x34a64fb89ab046e 0xa0424c81fd1d79 0x1a9c37385fb11ea 0x277c6bc86bb0d7e)) (q (w 0x22c42af855b00ee 0x367e2ce885307ae 0x1aec37386370bed 0x19ac45b89df1af2) (w 0x22541eb859d1b3e 0x10dc43388b110a6 0x15142a384d509ea 0x152c2a986eb0212))) (q (q (w 0x8dc4d589f71a52 0x56c7654237855e 0x26ae3e481b30f56 0x1dec3c781210f35) (w 0x1e443bf878b0efa 0x224409088b293ef 0x21cc44d87d50f6a 0xc0c0ec41218ffe)) (q (w 0x3812439c3c9078e 0x3a243e648b38212 0x367e0af879e9a53 0x1bac3c481091265) (w 0x24ce2a585530ac6 0x368606b81c30265 0x1baa6d3ce7f0f91 0x37262a585530a8a)))) (q (q (q (w 0x373606288b30f01 0x38c084834f0ef9 0x3c144658c26869f 0x37de07181090efa) (w 0x323e07181a5191d 0x64a69ecd3d0f01 0xc0c1e64dff8386 0x4541d34e0584d6)) (q (w 0x34f472d81e503d2 0x6f40dc879e874f 0x6b46d88d3d9b4e 0xc4618883290656) (w 0x369e43181b90fa9 0x1fb4708c1b90ead 0x26ac0ad8e109c2b 0x5c75749ab9a7a))) (q (q (w 0x2bb45e14e1183c6 0x2d3e1838b4e95db 0x385e2e38aa50b05 0x385a11bc237117d) (w 0x235a716c1a501c6 0x69452083b501c6 0x39260dc87dc91af 0x1f343ed855316bd)) (q (w 0x398661187d50f9e 0x140c21585171981 0x13544ba86869983 0x4244d7854505c2) (w 0x171c2a585630efa 0x39d611b86670fb6 0x1df273fce6118ce 0xf3c4d6810916f6))))) (q (q (q (q (w 0xc141e683c704d2 0xabc73087c91cfe 0x154c2cf85c69cc3 0x1eb22cfc85b0f56) (w 0x1fc4436887f050a 0x30dc2e385530abe 0x3afa142c2af0b3e 0x2cf42e386f7087a)) (q (w 0x154c59c80f701e2 0x1fac431886910b6 0x1a222cfc85910be 0x2d7273fc1d303aa) (w 0x1b8434284e3093a 0x3c8466783e5156a 0x2ad6444887f10da 0x22142e7859d14fe))) (q (q (w 0x157c742c8831112 0x3a2650d85530ab6 0x1041d4833d0b3e 0x3c822cfcc23055e) (w 0xf3c50d85530b3a 0x3984142859f161a 0x2f45ae42859846 0x1b0c34286830c2a)) (q (w 0x239c5c085a70d3a 0xcf444985cf0b8e 0x2244446886f0752 0x225c331887d0aa6) (w 0xabc611828510ba 0x33943dd4285846e 0x152c2b1814513ee 0x395461b85c71c5a)))) (q (q (q (w 0x1eda090c0770242 0x1dec3da87bb19ca 0x38b42a58563028a 0x8dc3318c370b8e) (w 0x1e222cfc2851cc2 0x3c644cf477b9a72 0x2b9a4fbc54b0b9e 0x27dc44f88751d82)) (q (w 0x66a43ac55f0ab6 0x140c28e83f30a32 0x26bc2a28b1519e2 0x147603381090386) (w 0x27de00588a90f36 0x21d444e851d1189 0x286c2a5856313ee 0xa14730800b00ee))) (q (q (w 0x199c11b451d8b3e 0x1dea28ec51d0b3f 0xe4053477b8ac6 0x231635f8d7890eb) (w 0x308c11b86630a39 0x267c5808bc28a3b 0x224444b8bf301c6 0x225c00588930b9e)) (q (w 0x3984142851d1122 0x39aa142c2370cc6 0x206a4fbc7af186e 0x147411b82850cce) (w 0x173c55a42859846 0x156c2af8883110a 0x30dc2e385c90aa6 0x2ad668f83a68a3b)))))) (q (q (q (q (q (w 0xcf4744877b1435 0x13746ca4ae7855e 0x2ad41d48ae699cb 0x1722573c285055e) (w 0x21fc667859d0e92 0x154c2ad855f10da 0x2ad457386351436 0xf32573c2af050a)) (q (w 0x34e6702826b03b6 0x156c2af8e8510b5 0xabc19e8a1b0aa6 0xa145738d390752) (w 0x21a463888649b2b 0xf3c4394e0590c6 0x151c21b8e050816 0x290c0fc8a1b0a96))) (q (q (w 0xe9c66f83610216 0xabc5738d391b2a 0x9ac3ef4a43850a 0x35e23efc305079a) (w 0x26b466d8a4b0d36 0xc141e383cf0fbe 0x3462521c2851486 0x2e0436183770c2a)) (q (w 0x154c525c69d13ba 0x21bc40d8ab510fa 0xa1444887f5111a 0x290c44b82af10ba) (w 0x1a1430a8b5c95cf 0x1a745c085a70d86 0xea419e85c711ce 0x173c057888d10de)))) (q (q (q (w 0x22cc4cf48e79122 0x152c2a98c2710fa 0x34e444985cf11ce 0x1fdc448889715ce) (w 0x290c157885d050a 0x1f3c1bc8a409167 0x2e744ad83cf0f1e 0x21743fb88b30fbe)) (q (w 0xa1615782851486 0x2f0a3efc5531435 0x239e6fb88b39982 0x7440e983b90fcd) (w 0x290e55987d6933f 0x1512573ce1702a2 0x152c42381091dc2 0x21442ce8a1b1aa6))) (q (q (w 0x372426a8ae696bb 0x16742b182af1bee 0x2d743ef86eb1436 0x103a573c285055e) (w 0x1d243a286bf171a 0x2e044ef85c9092a 0x2d762af855b0b3a 0x211c6fb8dc909aa)) (q (w 0x21143f38a1b0ac6 0x1dc31a88431096 0x1efc5ae4845855e 0x277c20f87d10f92) (w 0x372470b84d502a2 0x158c2ce86351bee 0x211450d85530dd6 0xa14157807715ce))))) (q (q (q (q (w 0x3682422c2370cce 0x35e2573c35d0436 0x76c6574cc187ae 0x1baa66fc1dd03d2) (w 0xa044084d398fbe 0x2c745c086c30dc6 0x126c2d3869d07ae 0x37f26a9c5cb0b8e)) (q (w 0x2c745c0881d0abe 0x3aea6cac3d71496 0x156c2af85ab06ee 0x207420586e30502) (w 0xf5c58e8d531702 0x21743fa886f0d3a 0x212444b8891055e 0x39ba702c285108a))) (q (q (w 0xae45c68d190e86 0x171c58e85a71702 0x21bc72ac5530b96 0x19ec42487f5111a) (w 0x3aec22885fa9cc3 0x39ae3fa886f1022 0x360615a84c91b01 0x1e3c6c088dd0fed)) (q (w 0x30dc2058b7b06c2 0xf5c2e385cb163a 0x1bac2a98e6100ee 0x39aa46ec84910ba) (w 0xadc15c8945053e 0x2c745c085a70816 0x172c24d888d07ae 0xabc42e833d0b8e)))) (q (q (q (w 0x1b926c0c8910cf6 0x102c5c686bf1b32 0x157c1eb8b1d1702 0x217403b8d811cc3) (w 0x21243fa888d10de 0x38143338d81855e 0xa1611b8285108a 0x2116030800b17c5)) (q (w 0x31f25bacb7510e5 0x171c34187ab0b2e 0x218c43285cf144a 0x8dc33182af10d2) (w 0xabc434869d050a 0x218c510886498fb 0x4242a284d50cc6 0x154c2b1885b0f12))) (q (q (w 0x21a434e8c7d0a96 0x222263ec237055e 0x326c44187f11496 0x202c6dd4e058a6e) (w 0x39ae34e8dbb90f2 0x116443c880b1a31 0x172c73586c30d0e 0x103415c82b71ce6)) (q (w 0xf3c170840b06e6 0x346603083c9079a 0x73439f8a4b0edd 0x2a3c68c8e6b8eba) (w 0x16442c98e7309aa 0x167c03b85c70b2e 0xf2268ccc7d050a 0x39aa422c873108a)))))))) (q (q (q (q (q (q (q (w 0x198c68c48738e8e 0x37f42064d19846e 0x333c5c083cf0dca 0x21143f8886d10fe) (w 0x21d2667c55f0aa6 0x25ec6048d5505b6 0x13542cb85c90992 0xb8417b85950b26)) (q (w 0x98c030805300b2 0xa1411b83c9078e 0xb843438dba90eb 0x164c26a8061079a) (w 0x1b8c2cb85e50b22 0xadc15c86bf0dca 0x21d41e7840d0816 0xabc03b8ccf156a))) (q (q (w 0x199c68c8c7d050a 0x13dc67e46bf846e 0x14d408a84890dd6 0x173c2f9837b10ca) (w 0x1cf44bd868305ce 0x16442c9874b09aa 0x16ac2d384590c2e 0x171c2e586c30b2e)) (q (w 0x1a7442f885913ba 0x21a419e877b1086 0x38c5e845f390c6 0x135403b8e731c0a) (w 0x2dec36f86c68e7b 0x36523bdc5c706f2 0x1e543cd878b0efe 0x39cc084877b0f0e)))) (q (q (q (w 0x17cc005873d17a2 0xabc35f8077050a 0x25ec0e98a4a8e7b 0x2c745c08dfc8ef7) (w 0x395243ac7ff109e 0x21d43bd88551016 0x1bac29a841d08a2 0x1dee73985cb0b8e)) (q (w 0x1cf43bd84f710e5 0x171c2cb859109aa 0x1afc2f980770afe 0x214239ec285055e) (w 0xf5c42788551442 0x21423bdcd370dca 0x108c2f085cf1b2a 0x21ce4bd868303a6))) (q (q (w 0x229c43c880b1cc1 0x178443a4a2190aa 0x288434188730846 0x108e2af8d370ef6) (w 0x42440e83d71e09 0x13542c88dc90b2e 0x154c3758a210846 0x12243c0477b855e)) (q (w 0x158c6e485950212 0x152c2a986eb19e6 0x1cf4331877a90e7 0xa1435f85f300ee) (w 0x8dc33382af046e 0x1afe6118cda8be7 0x1bac21f88751835 0x39cc29a8451083a))))) (q (q (q (q (w 0x1bac2a985c70b96 0x13d435f859f00ee 0xabc2c884d509f6 0x363a2cfc2850be6) (w 0x1afc1e384fb0f46 0x16c450046bf860a 0x1514439834f0bb2 0x154c2b186eb09ea)) (q (w 0x17cc35f85c70a96 0xabc2cf8597050a 0x18a401e8470850b 0x34a46478544807b) (w 0x171c2a585530ac6 0x4f40af8c3700ee 0x167e50d87f6869f 0x167e2cf815b1e0d))) (q (q (w 0x216c43e851d1111 0x2ad42cf85531b5a 0xea414282af067a 0x21744fb88968a3b) (w 0x30dc2828e750242 0x1474005815f069e 0x1baa090c285055e 0x154c2b18dc91bee)) (q (w 0x22445258896869f 0x286c739885d10de 0x1bac06688e68a0b 0x14142a98563069e) (w 0xabc0908077133e 0x8dc3338285027a 0x1fb41f48d4c8243 0x5940b387770ede)))) (q (q (q (w 0x16bc3d5434f82c6 0xedc1298a528a0b 0x2ebc2e3850507ae 0x4f40b08505997e) (w 0x1d740e68d528a3b 0x1fa43b787ed0e7e 0x7340ae8504839b 0x7361a7813d0a3a)) (q (w 0x210c43289610f55 0x372426a8cbf0846 0x154c2b1813d191e 0xd6a211c161055e) (w 0x1fa43f687571bf6 0x108c6e681db03ae 0x154c2b186eb19e6 0x4841a781cd0a96))) (q (q (w 0x4861428237055e 0x23c20e6c5530b8d 0x198c090434f84ee 0xe9c4864121846e) (w 0x218c5af88688847 0xe9c02e8db48a0b 0x27fc54b80cd09fe 0xa14157830513b6)) (q (w 0x23721d3c5d90242 0xe9c09082af1a72 0x48450d8d808b3f 0x167470b45f3874e) (w 0x167c142813d1bee 0x158c1d381211b02 0xe9e11b86670be6 0x1d5c07185531551)))))) (q (q (q (q (q (w 0x59c4d685890846 0x176414282af13b6 0x3952211c121074e 0x1fa43f687470e7e) (w 0x15fc09e851d133e 0x108c03b86eb0aa6 0xa14090867b074e 0x1a62211c237055e)) (q (w 0x316228ec0cb019a 0x2f1c4ed81db02c2 0xe9c28e842309ea 0x48614281210bb2) (w 0x482142c3d711ad 0x2f0a090c2370cce 0x198c11b43a7819a 0x147c51a41218242))) (q (q (w 0x167e62d87d68847 0x21722f9c7cf18ce 0x1f6a282c1b90a0a 0x14143e787d516be) (w 0x1f1c4ba8cc08a0b 0x18a63e787db0f92 0x365c282c5530a09 0x22ca35fc2af0242)) (q (w 0x217239ecd110212 0x6e41e78869150a 0x34f40d686291b06 0x1cf468f80d712a6) (w 0xabc6888d3d0d7e 0x57c4d546298242 0x141437546bf9a7a 0xe9c39e45058d7e)))) (q (q (q (w 0x18a468885050212 0x2c9a1d3c121055e 0xdea282cd1112b6 0x1b0c2fd832103fa) (w 0x14cc4f786150d92 0x27ec2e28583092a 0x1cec2a98e730b3a 0x6ac07880f70dea)) (q (w 0x21743e48cc702a2 0xcf442c87eb1086 0x1bac2a98e730082 0x23c41bb86c88a67) (w 0x195c1db80b91022 0xf5c73982531b6e 0x81415b8dde8c53 0x10fc5798d0f0eda))) (q (q (w 0x1a9c352849d0c52 0x17141eb8d790dce 0x1f3c2a9804118ce 0x6e43e387bf0f96) (w 0x19ec19e86eb0a66 0xabc6d38d11022a 0x18a62ce8aec8a67 0x210c42e87c902a2)) (q (w 0x36dc32b875a8e7b 0x1f5a3adc3d704a6 0x1a9c3ad875d8cc6 0x18a46bc86e702a6) (w 0x10433d8c6707ae 0x1f1c3e587d10f9e 0x42439e875b8372 0x8dc19e8e150a66))))) (q (q (q (q (w 0xabc0908da71a22 0x1bac2a98a4c8e7b 0x34426a84f90eef 0x1cf4183810101ae) (w 0x344469e8da70a0a 0xe9c09082af00ee 0xabc314885c8e7b 0x14cc084875b0212)) (q (w 0x4f411b833d1c2a 0x48435f8da71a22 0x86c0994533855e 0x31405f89b906b6) (w 0x344403b85330196 0x6b415783a70e7a 0xf3c16440bf8242 0x86e280884518be))) (q (q (w 0x15b446884850ff5 0xbc1318d14874f 0x26bc17b83a7162a 0x21a410d802f8212) (w 0xe9e0338e9710c2 0x1f4c017821b0fb5 0x19c74b83a70372 0x34f40d68d111c2a)) (q (w 0x36741ed881c805f 0x1b0c118861506f6 0x1bdc39c869d13ba 0x14e45a180f70dda) (w 0x10437585531836 0x21a43f5885f10b2 0x4244d7421b9086 0xcf43e4821b06f7)))) (q (q (q (w 0xc446888da7022a 0x48405f8e15005e 0x19f4363421b855e 0x81415585fd080e) (w 0x14e429a8d0f002e 0x1f2c0208553087e 0x1baa1d3c1b90f7e 0x6e43ed83a706f6)) (q (w 0x385401783110436 0x369c6888115067a 0xabc09080bf00ee 0x86e4ad8d10805f) (w 0x24cc4ee836115cd 0x34f4688810110d2 0x48405f802f0436 0x13643ae4311855e))) (q (q (w 0x1efc3e589750d86 0xdee2a987c700ee 0x1f6c1bd8bc50dd5 0x40410d83110372) (w 0x369c6888237005e 0xbe1578121017e 0x165424485d91401 0x135427a87768437)) (q (w 0x6b40338e970436 0x86e6d38d3d1a22 0x13ec1838101161d 0xbc282821b1c2a) (w 0x48405f8d3d1a22 0x57470a402f855e 0x34f4017821b82c2 0xbe09082af017e))))))) (q (q (q (q (q (q (w 0x204205fc5cf13e9 0x1a942e289fb092a 0x167436386c90d4e 0x8dc333802e8243) (w 0x1f4c0dc8860805f 0xdee2708ec48623 0x358a1d3c3d71be5 0xcc2a344d98216)) (q (w 0xf5c1f487a88a0b 0x17f60038bba8a67 0x18a6005816717c5 0x2c622c6c4850b19) (w 0x2f1233ec42f0952 0x59c2c946bf8216 0x118c2264739890a 0x7743388aaa8e7b))) (q (q (w 0x16344f245d58baa 0x19c64cc8de88b1b 0x1d6e21784f113c9 0x1a523aecbcf1231) (w 0xe8636a89d30742 0x1dde128824b136d 0x20b23bdc0c301bd 0xa42a347ab92fe)) (q (w 0x3a43c94845805a 0x290c3e74859906e 0x21ce0458e5090c3 0x21d63eb883b115e) (w 0x242246ec3d71cf1 0x6e443248e786d6 0x1f3c0dc885c9213 0x256e48487d69267)))) (q (q (q (w 0x28724b0ccd110cd 0x353c3ec497f8a96 0x1ff45534999912a 0x10a421585b48ffb) (w 0x26ae16c8c40933f 0x21824d7c945120d 0x199451a84d514ba 0x29024dcc99f0b2e)) (q (w 0x26ba4fbc5c71642 0xaa415c82b7130a 0x199c03b82530116 0x1f3c44986651122) (w 0x19ec1eb89b9111a 0x1f246a78864935f 0x26be2cb89af10ba 0x26e6579865515ad))) (q (q (w 0x13544308d4f1211 0x267c2cb8665146a 0x26be4d78933135e 0x132c2668b830ee1) (w 0x35e450d85c90a1e 0x26be33189ae93f7 0x29fc47484bb13d9 0xd845664a218b2e)) (q (w 0x292e56589de9487 0x54c35289b90dcd 0x19ec43087fd1af2 0x28024dcc7d70fa2) (w 0x176443089cf09aa 0x2182529c5970cca 0x165c3328a3509aa 0xf3c5784a85933e))))) (q (q (q (q (w 0x6b42cb87fd152f 0x2a14510c1511442 0x20ca542c663135e 0x199c15780771d9e) (w 0x224c3e786651122 0x19e45a68ba49553 0x12cc25682dd038e 0x273c2da8aab896a)) (q (w 0x2aa455ac6650bb2 0x26bc54286630b6e 0x1f8631387e0935f 0x1ff462d83d710c9) (w 0xf840a387fc950b 0x1ff64cc88b6828f 0xd2a4ccc9af0b2e 0x1f62554c36d03fe))) (q (q (w 0x165c51a84d514ba 0x26bc4cc8669133e 0x26644d788949333 0x200606388009333) (w 0x26a24d7c39119b1 0x3a446546a98d52 0x1f741eb89b89353 0x26e654281510f92)) (q (w 0x26e4542c9330b8d 0x1f624dcc54b0a5a 0x2a143318867074e 0x26642a585971372) (w 0x26e61b48944874f 0x2a162b78d110b8d 0x26642a58597074e 0xe9c5108a52874f)))) (q (q (q (w 0x2b2510c5970ffa 0x225416e86310072 0x16dc2be81c51442 0x12d425984ad133e) (w 0xe9c4cc851f0b6a 0x165c55587fc9443 0x288428f85b50b6e 0x6aa3fec3a71332)) (q (w 0x11ec25d81211bf2 0x37cc4f683db07be 0x21dc458883d02a2 0x1f6445f88a3100e) (w 0xabc33188950b8a 0x6dc3ec41218a96 0x28862e3879913db 0x165c2a5856f1556))) (q (q (w 0x16dc2da86690242 0x1ff42cb89990a3e 0xe6466e4121874e 0x1ff622489cc874f) (w 0x2acc45d8a170f2d 0x1e3c6138a3c9333 0x40c09a49cd90ba 0xdcc3784a1781ae)) (q (w 0x2aae0468e1494a7 0x2a0e3188a830cf1 0x2282566c1ad1b19 0x1ee24a8c9511dc2) (w 0x238c43341bd837a 0x2b9e24f840e91c7 0x2572576c2d71881 0x26b24aec9ff060a)))))) (q (q (q (q (q (w 0x6ba282c9c30a0a 0x2b3c3eb41af828a 0x26b62c084790f6e 0x20b2587c08b1309) (w 0x2c666038863130a 0x2c8617f825f1011 0x2d1a593cd911889 0x3a45f94b47960e)) (q (w 0x2ebe0dc87c696f7 0x2c861e48b21078d 0x21842f9855b1b5d 0x27ea2f9c7dd0fa2) (w 0x23bc54649fb93ee 0x13342f985c69777 0x260a2f9c5c90996 0x11e455984c709aa))) (q (q (w 0x2f162ad8ad69307 0x200c44f88bb16ba 0x38c0d3814b1306 0x16b42a584570996) (w 0x14b42e385c917e6 0x9c25aec08b0cf6 0x16025e7c06700e6 0x152c5f1c54509aa)) (q (w 0x309e2e380e31847 0x310610c810d1385 0x2dcc02e815b03b1 0x9040514c599a36) (w 0x2ebe5d7884298fb 0x104263801902a9 0x40c70a84370696 0x151451d854101c6)))) (q (q (q (w 0x323e3df87cb1a22 0x234436384931b35 0x2bcc05d8c8f0a96 0xdac55984d518b6) (w 0x1f743e887c508f2 0x344429681b90fae 0x33061208964991f 0x331e2cb8ab310a1)) (q (w 0x24264308ab31211 0x21845598b5d10c9 0x1dc2ec8a0109aa 0x280426a86671212) (w 0x19942ec89cf0b2e 0x333e5a88be296bb 0x1f1c0dc8c2717e5 0x2144421807708f2))) (q (q (w 0x309e33381210b2e 0x20ec43a804b0dfd 0x160c5f98803113e 0x13544308ab313be) (w 0x16b42a58a351706 0x38c5f146ff8b8e 0x152c4328e3908f2 0x165c03b85c70dfe)) (q (w 0x21d63338665133e 0x15bc51a84d51211 0x267c2cb88751a22 0x268a43ac66516ba) (w 0x345464909953e 0x43462c818707e6 0x276c48487e10a0a 0x16d42188875060a))))) (q (q (q (q (w 0x2d743338c271752 0x19942ec89cf0b6e 0xb3c04780a88a0b 0xf3c58381c30fee) (w 0x12b425a893313ee 0x165c3e785b5139a 0x31aa43ac89910ba 0x1b9417a86170506)) (q (w 0x1a6c18a86c50dc2 0xb8405a8695195e 0xdac10188f30696 0x21d440d895d1066) (w 0x165c500889909f2 0x1fd444689cf0cf6 0x21d6448885d1092 0x69c07780f51c45))) (q (q (w 0x24cc04587a517e6 0x21bc0b982030f9e 0xa1c33c47a58fea 0x17041f986cd078a) (w 0x27fc48487e11df2 0x1e94419830513b6 0x12b425986671036 0x224443a8ba90b6a)) (q (w 0x17644e785051092 0x14162db81210cca 0x17644e78ee11401 0x4842cb88510cca) (w 0x12cc16e8a828b83 0x273c4cf85b5095a 0x1e961f786650bb2 0x2ad42db85050b82)))) (q (q (q (w 0x21222e0c5050b6e 0x141409085c10f4a 0x16dc2828ab50b6e 0x17060ad81dc8a0b) (w 0x19ec2968bf30be5 0x22c4c188b68f4b 0x323c3d285f301c6 0x19ec2cb852d10ce)) (q (w 0x19b403b85e902e6 0x17ce09085b70a0a 0x152c4338c8f0b8d 0x5cc33d85970be6) (w 0x17a409085b70a0a 0x33bc6c48cc08be7 0x62c2ea8b2f138e 0x182c0c383f107e6))) (q (q (w 0x17cc6208c590c12 0x16dc28288530cda 0x2acc45b45d58242 0x273c50085f389aa) (w 0x175628285970baa 0xe7c305c0390275 0x206e09e85828f4b 0x23bc0ad81d90789)) (q (w 0x21d65838b4710df 0xf141e4815f11dd 0x1b5c1cf8c449213 0x28c413889310d1a) (w 0x1a362a28afb19de 0x98c4778db303b1 0x28ec62c89090d1a 0x19b442985410c02))))))))) (q (q (q (q (q (q (q (q (w 0x175409085050b6e 0x24265f78f228d1b 0x24222e0c15f0b81 0xfc4eb49838a96) (w 0xf2c138828703d6 0x260c00583090122 0x15bc57d85970b82 0x260e2f48b45096a)) (q (w 0x24244d1c17d0149 0x112c56985490046 0x230c25a8983000e 0x1a342a5856f168a) (w 0x214c2f4899f15f6 0x14142db85d50cda 0x22da346c5970242 0x206c1e5824913ea))) (q (q (w 0x214c34684d50d22 0x165c09085050b9a 0x242662d88b68d1b 0x3114593800b1519) (w 0x273602c823c9307 0x7742da83cd095a 0x260c27c85190d22 0x275e3d2812110a6)) (q (w 0xc146a0821306ad 0x275e090885313ae 0x61c4eb854b1509 0x33bc0c5818f0322) (w 0x214c34683f307e2 0x165c09085050b6e 0x8f24ebc66d0baa 0x1a4451d8ad31186)))) (q (q (q (w 0x62c4eb8005151a 0x1a340c3819107e6 0x141409085e910a6 0x316211ec66d0b6e) (w 0x57c437468d9882 0xe8634783a090df 0x352458f89d7988a 0xf1c1e488ef04c6)) (q (w 0x2ea4218886f173a 0xe841e34a8390a6 0x211408380231346 0x12b45418a3b158a) (w 0x214c3468853096a 0xf343d289d68047 0x2eec00689cd0016 0x321d0c3f31752))) (q (q (w 0x2ea41d08bbb1612 0x188c30843a187e6 0x142258009176e 0x63c1f9818b0742) (w 0x12b42188023030e 0x8e4298ba9096a 0x1e621d0c86f1775 0x184641e87d916f6)) (q (w 0x1a362b7854b1441 0x273c2da80230b2e 0x4842ea866d047a 0x141444a85050b6e) (w 0x98c4a8800c8047 0x21bc5dd83c912da 0xfbc20b84150476 0xe6416b88fc847b))))) (q (q (q (q (w 0x15f23d2c9830bab 0x1a443d2851f0baa 0x2662348c3ef078e 0x135411e81ad038a) (w 0x165c34889cf1402 0x8f61f78c5910de 0x165c11e89511a91 0xbfc1d083c904c6)) (q (w 0x214c1f7886f078e 0x484282899f0cda 0x15f211ec5b70046 0x28ec2a4851f020e) (w 0x13542cb881a8a3f 0x1a464cf844b0a3e 0x105c71d81c50749 0x9c417f81eb050e))) (q (q (w 0xfbc34883c9078e 0x4844298c41000a 0x141401185b70cda 0x8f62828895047a) (w 0x14c17f81c71e45 0xe841e48b9d078e 0xa1e64e83ef10de 0x242409e8c2d0791)) (q (w 0xa1c00281c7082e 0x214c33683ef0b2e 0x484011823d112a 0x24e2011c5050b6e) (w 0x266211ec1c3011e 0x27ea11ec23d1a22 0x218443385ad0372 0x165c11e8875079e)))) (q (q (q (w 0x280426a8cc70cf6 0x12b409085b70a0a 0x17644e785b5096a 0x6e437f423d8046) (w 0x257403b886110ce 0x13546638597047a 0x8c2ec89cf1402 0x8f64cf81210a0a)) (q (w 0x2662143c39911f9 0x30341438f23035a 0x4f41e38b2105fe 0x20ea1d0c3ef0b06) (w 0x2acc04588af130a 0x160c09e83c90492 0xe844ae886100ee 0x10c425a823d07de))) (q (q (w 0x4842cb8cc70b6a 0x280427c84d50b6e 0x225401185d9139e 0x9a40ec423d8a0a) (w 0x28d434786a88743 0x1a342f98a34896b 0x1414011823d133e 0x141444a40238b2e)) (q (w 0x8f633580238046 0x214a211c5190845 0x48601181210cc6 0x8a282c36b1381) (w 0x356c3ea45ad8cc6 0x17ce1a483470406 0xf341f8864b195d 0x192c500468f878e)))))) (q (q (q (q (q (w 0x61c2c183c509aa 0x1a462cb868f027a 0x22fa37fc9911161 0xb8437f87a586d6) (w 0x219c211883d0d22 0x19a44cf81210b6e 0x16b611e85ad0046 0x23dc013853f0265)) (q (w 0x28d434b851f0afa 0x60c437858309aa 0x165c1e3813d02fa 0x26f20bec42307de) (w 0xb440044183838e 0x71451484170732 0x5f417f88ef0306 0x19a44cf83ef161a))) (q (q (w 0x16dc09085ad0046 0x10c421985b482fb 0x192c0c38d1a8307 0x16dc211895d0d1e) (w 0xc140118669133e 0x48411e818302fa 0x135434d8a9082fb 0x60e51a86a9096a)) (q (w 0x61e45882031079 0x198c2cb868d0305 0x267c334812102fa 0x2c3c3ec41218046) (w 0x1da0bec8b1107a 0x198c44a41838cd6 0x346a011c1210046 0x318202ecb7300ba)))) (q (q (q (w 0x4860118a350846 0xd7c610810b03b1 0x371430e8b68847b 0x2dac3138b60896b) (w 0x147e0f686270736 0x14fe6a886710f89 0x35622bec43f0a75 0x37b22d6c1a51196)) (q (w 0x97c389464b83f2 0x17f601485fc8ce3 0x1d2a346c0670329 0x1da347c55d0ac2) (w 0x320c36a46918cda 0x22c3ed46ff870a 0x1c632e807090df 0x2426265859b0b91))) (q (q (w 0xd642a2832d19f1 0x254625284d29273 0x33b24aec0e50ded 0x34524c1c25f0582) (w 0x6e43ed499982c6 0x142c05d8740933f 0x26f611282a69347 0x12400e822504f1)) (q (w 0x69c15582a90166 0x2f0a13cc31d0352 0x10324e0c00714ce 0x69213cc40f04f2) (w 0x2c607281170162 0xd7249cc9390dad 0x151c49c846314c6 0x10224e6c56f0722))))) (q (q (q (q (w 0x1bd40f1836307a2 0x7ec100824b04a2 0x17124ebc2ab0552 0x22c0d549fb8aa6) (w 0xe641c98c0894cf 0x654461813a9507 0x2a0c58988bc950b 0x4d446180ac9523)) (q (w 0x1eec7988a90953f 0x267c43481b31523 0x6dc3ed499f8fb6 0x267e4cf8ab58f36) (w 0x6aa562c09f0339 0x12bc2ed4afb827a 0x65409680ac895f 0x37a587c075161b))) (q (q (w 0x664291832b0252 0xf241e380530336 0xfa029c15f0016 0x94c1dc4b1388da) (w 0x2d1e59c885c963f 0x2d7618180c50799 0x2d860b280c9091d 0x75a5b4c02f10d5)) (q (w 0xd741ac82150606 0x269634e89a496d7 0x2b25dbc4dd0b0d 0x22ea5ddc28f052a) (w 0x30744a34bef8b9e 0x309e17588529843 0x31ae13880610c51 0x392a24fc49f0f55)))) (q (q (q (w 0x321436847ab836a 0x318427e4a5994b2 0x9be635826e89fb 0x1dcc4278e511055) (w 0x318626e853a8ee7 0x16b632485ad1091 0x27620a3c5a5028d 0x11fc73e4649836a)) (q (w 0x10e42d185a10b0e 0x11e43e08ab30882 0x179c2f086828883 0x7440ea864488ff) (w 0x11fc20e84408b47 0x11e42d184dd0f82 0x6ac25f853a8883 0xfbc6eb447f8b0e))) (q (q (w 0x23c01a80aa93b3 0x24346d68da498d7 0xe640dd878c9907 0x6cc3d641bb8f5a) (w 0x1e3250cca190f9a 0xfac20a839317fe 0x6ea5ffca19035a 0xb5c20b841907de)) (q (w 0x28647728bff0e26 0x20620ddcd97035a 0x1bac17182bf0042 0xdc082890e857f) (w 0x28662a58a1a921f 0x4f43e681bb1c5d 0x323e0dd8a1897ff 0xf9c37880810761))))))) (q (q (q (q (q (q (w 0x1fc443f840b1702 0xe7c44581bb10da 0x694110883106c2 0x6ec09e87cd034e) (w 0x330464781389983 0x2ffc6d6803710b6 0xde15f816310fa 0x2ffe4438e010159)) (q (w 0xde15f85d5006d 0xafc0b18c8f10f9 0x38bc5a081389983 0x36b401a813d0376) (w 0x58c43e87cd191e 0x221a5a0c85b057e 0x331e0568c8f98ba 0xd444080dd02fe))) (q (q (w 0x4d2676c2b51b5a 0x2d046768cc11c5e 0xd409e87cd0376 0x1c4a15fc2bf1b5a) (w 0xdc15f8f311baa 0xafe1f98eb4806f 0x3aca5a0c1c3006d 0x389c09a4097812e)) (q (w 0x330603e87cd0376 0x4e4033823b198d 0x374440811303ca 0x70c01c8cc101ae) (w 0x2b42388ca6998f 0x4e411d8243191e 0x3746638029005a 0xe40e188811982)))) (q (q (q (w 0x1fc443f8278994f 0x175442d81bb10da 0x198c4b54cc185c6 0x15d2663c1eb0cf2) (w 0x90c235813301ba 0x4bc04b8cc699db 0x70c5568ced048e 0xe7c1454cc78072)) (q (w 0x330415a8887198e 0x23c014802b1032 0x1f45a080391102 0x1d426780ac8517) (w 0x13c3338090998f 0x37462e404f815a 0x220402781c3012e 0xa2c5a080390386))) (q (q (w 0x13e44387cd194e 0x65204bc4c911a5 0x330440c428b81ae 0x1f402782b5058e) (w 0x25c055404f8f9a 0x7b40e188871c02 0xb8c2ea885b0072 0x172204bc04f0f9a)) (q (w 0x102c1e781970b2e 0xd8411d80ab0992 0xe40e181bb0276 0x2d0417185d510b6) (w 0x175604b854b009e 0x175406e8881191d 0x10d40188470994f 0x19c03a813903ca))))) (q (q (q (q (w 0x2ac052823b047e 0x175406e80d7194e 0x220402780970a96 0x328a027c0390386) (w 0x6ec4b6819712fe 0xc3c06d82e3057e 0x70c44083c71642 0x1c171804f057e)) (q (w 0x25e0e18037006a 0x2c1c1e48c830ce1 0xafc0e18037012e 0x243204bc2e3009e) (w 0x1cc0c980d71d06 0xdc171804f057e 0x19c64145d58386 0xdc38980db0326))) (q (q (w 0xb8c02782bf0386 0x6ec5f945d58baa 0x25c07188190f9a 0x1cc64780a4812f) (w 0x220406e80db0e26 0x25fc09a46718386 0xd404b8671032e 0x13c15f81bb0baa)) (q (w 0xde0e1803705c6 0x165c0498b510269 0x70c0dd81970326 0xdc171804f057e) (w 0x13245ff4097812e 0x17560dd80350b92 0x175448680590791 0x1c4c03981990b2e)))) (q (q (q (w 0x2d0404b80d701b6 0x70c02782bf006e 0xfbc1e4403785c6 0x25e01b878c809f) (w 0xb7a2eac0370f59 0x1ab216fc1ed03e2 0xfb43894671872a 0xa8c1a546ad87d6)) (q (w 0xda404b87ac921b 0x6ec206840f07d2 0x2c8642d80979062 0xc3a10fc02b043d) (w 0xe4c6e84b41819e 0x6ec72287cc97ff 0x323e29f834a9907 0x1bca651c0b50de5))) (q (q (w 0x8bc5604ca78632 0x216c48e840e9583 0xe4c77342cd859a 0x1a3c54d8a2c9983) (w 0x1eb401b878d06d2 0x1fc443f85ab0b5e 0x206415c883110da 0x6ec2e585c9012e)) (q (w 0x2ae2516cdcf0992 0x16bc43e87ad02c6 0x165c516885b0b3a 0x13240dd82e30b92) (w 0x2ae616e8886945b 0x33b64448ed31109 0x19864b586610cf9 0x19840f88297128d)))))) (q (q (q (q (q (w 0x18fc124847910fa 0x173c17186530c82 0x22243328883110a 0x2c82330c8870cc6) (w 0x198433c82b51572 0x19944418ced0c26 0x221c33188311032 0x4fa330ca2d1b9e)) (q (w 0x19f60d381a901ea 0x14642c480cd09fd 0x6ec3138da289ff 0x279a2c4c85b110e) (w 0x1eb44b5c85b0376 0x152c5124a2d857e 0x2c8648e86d51573 0xafc3d68a2d06c2))) (q (q (w 0xf3c17181bb0b12 0x72463c8a24857f 0x90c3d684190376 0x1ab41f782d90c4e) (w 0xafe1718887057e 0x26122c4c1bb1641 0x1b8c2fc863917fa 0x198c44188850406)) (q (w 0x221c41886398cca 0xafc34d83cf0c26 0x25b215fc887197e 0x72429f83a50946) (w 0x6ec20b84130f9a 0x1752356c2bf05c6 0x279c2ea496b92d6 0x6a474e83488bab)))) (q (q (q (w 0x2e045738b8d034a 0x21b43f8887f0a7e 0x216c44588310376 0x17523f8c7cd123a) (w 0x25ac3f845d58376 0x1ab465f87f1923a 0x175464746ad910e 0x20c4101836b0bab)) (q (w 0x220c4458dcf1032 0x104c42d88870c3e 0x187e15f86ad0486 0x221a356c5cd0bf1) (w 0x4a40cc486d8cc6 0x58c59880790336 0xda43d684350f1a 0x216c2c48517172e))) (q (q (w 0xd1c1b08bdb0daa 0x1a5434982e10612 0x189415f88811062 0x19841718ba90e26) (w 0x18e2094c8870c4e 0x20c430980970802 0x2f6c42d85d5110e 0x1c4c094869b0d9a)) (q (w 0x80c43685d91752 0x189c17186611062 0x187c49b88870c3a 0x176204bc887197e) (w 0xbfc5d483c504d6 0x1ab45d441298586 0x4a440c82031c02 0x1984418861d126e))))) (q (q (q (q (w 0x25c15f861305c6 0xb743f84129910e 0x66e0948097110e 0x4a40cd82cd00ed) (w 0x221c0dd8097056a 0x4a6773853e812f 0x20c41a3834d06c2 0xdc641419b910e)) (q (w 0x24745a886d8806f 0x1eb42d789e706c2 0x25c0dd885b006e 0xd045f987cc806f) (w 0x4a444340978376 0x2ffc0e48ac88253 0x25c1a581291906 0x20c410188870336))) (q (q (w 0x26d201bc03705c6 0x7c43318ac31dbe 0x1994441409785fe 0x206201bc887006e) (w 0x333201bc0371b9e 0x4a6419883b09ba 0x11400b824f12e1 0x66e0d281a7076e)) (q (w 0xafe2a685510e95 0x105c20a823b1d99 0x9f419189708587 0x2c408b822d002a) (w 0x560d48119081e 0x2032058c3d70dcd 0xcbc1ac41178362 0x83c4528cf11d72)))) (q (q (q (w 0xd641b089e68233 0x219c1de87d90362 0x4641f987b907da 0xb845f3896e845b) (w 0xf3c205836106b2 0x8b44e3866b037a 0xfb414483f310ce 0x2dd208cc2170232)) (q (w 0x221a116c119042a 0x27842c184371042 0x1ee445b85a518e2 0x59c0af88950cd6) (w 0x22c40fc80cb0eea 0x22f410a822d027a 0xb3608c8d1b042e 0xb8e0ad815f0ee9))) (q (q (w 0xb32191c1191755 0x15c4c1835904be 0x8b408c83230eea 0x33ec55d42cd842a) (w 0xe144338c43117e 0x2dac3dc83810666 0x1dd40b288950b4a 0xb346788eb9125e)) (q (w 0x1ee408c820f114a 0x46610a822d05c6 0x34b4204422d86ba 0xe2c15742cd90ce) (w 0xb361e78361059a 0xc8e11682690232 0x22cc23c8bb7110d 0x22dc09e8167112a)))))))) (q (q (q (q (q (q (w 0x22f4336866b16ea 0x46400580051386 0x296c15743238646 0x19ac4b745898232) (w 0x4644e185a58cda 0xad462445d585c2 0x6d43ec461d881e 0xd842c488670c3a)) (q (w 0x3ae412f83910f32 0xbdc11685d5071e 0x46419183030eea 0xe0c1c68eb8845b) (w 0x464116835e8647 0x5600a840a8233 0x6d40d481a50086 0x228c40388770fb2))) (q (q (w 0x9a411e422d90ce 0x156403e88870566 0x1f6411681b50352 0xd441a9836101c6) (w 0xe1c433823b0232 0xc8c75c8799117e 0x16260da81a8870f 0x8b22eac2691839)) (q (w 0x307411e88870ab2 0x22fc1c383810baa 0xd441a9836101c6 0x8b619187990232) (w 0x8b41c2838f1d71 0x1f641e78d72845b 0x4641a88361078a 0xe2c433822d04be)))) (q (q (q (w 0x1dd211ec3910f32 0xfb44d08105059a 0x97c1e28b5d047a 0x4641a98351045a) (w 0x69211ec357045b 0x1f6443382cd8362 0xfac38b8eb886a7 0x85417187b906a6)) (q (w 0xf3409e823d041e 0x8f608c822d01c6 0xc141c0c2e10b49 0x30341a9423d847a) (w 0x2c1c02b87b90566 0xf2409e83c5114a 0xf1468d838086a7 0x17644ed423d847a))) (q (q (w 0x9ac597821716de 0x110444a438184d2 0x4345968887070b 0xd5c1818bbd0782) (w 0x1f641c088bd0562 0x8f41358269116e 0x3ab211ec22d0232 0x10fc2e78a230a96)) (q (w 0x2cbc5b786988703 0x22c41c088bd060a 0x464071866d0bba 0xe1e45b823d045a) (w 0x1696085810d0ee9 0x4642d28387110d 0x2fac45b43878cd6 0xb8445e88b10cd6))))) (q (q (q (q (w 0x8b4597869b06ae 0x175469586d28bab 0x8f41c382690cda 0x6c4517423d845a) (w 0xa3c3dc88670566 0x8f46788d1519ee 0x46407188a5077a 0xd5c3ec838704d2)) (q (w 0x2c1a941b1845a 0x46407181b104d2 0x8b41ab82f7070e 0x57c16687b88363) (w 0x9a407183cd027a 0x4641aa87d9070e 0x32da08cc8670362 0x33dc75c83eb0596))) (q (q (w 0x8b40d8820f0232 0x215c1b588428233 0x1f6c4cf88248363 0x544429422d907e) (w 0xbac1dc423d912a 0xd4e235862e859b 0x14e429d850909d1 0xf4c56881a6870f)) (q (w 0x103407a836306ce 0x1bc21dcc1a9081e 0x68c1d883b507a2 0xd246c38e328bab) (w 0x21c4db85d5034a 0xee41e983670102 0x2c5a1dcc40d081e 0x2a3c24745d5894a)))) (q (q (q (w 0x315230ec00b02ca 0x11b44cd461f8386 0x64a31cc133026e 0x284562466182b6) (w 0x1a4e0e480ac8143 0x1ab62c9897d0b29 0x29a366c2b50159 0x3a92237c46f1902)) (q (w 0x34ec317842b08d6 0x1f5a317c2f7060a 0x1f6c3e687d50702 0x1e5238bcbf30703) (w 0x10623c6c7d5036e 0x1eb60d68d111a2e 0x69403f848d0a6d 0x21f42aa8a250352))) (q (q (w 0x390a246c78f0f9e 0x2fcc3ec47f19c82 0x140428b86d4901b 0x1554512481999f2) (w 0x6943be87cd0f3e 0x317c4ac87ad01c6 0xbdc40c8591027a 0x4343f883050606)) (q (w 0x1fc61a88cbd020a 0x20662e38cb30a6d 0x123644b87f50919 0x344424682331435) (w 0x198c406448d9936 0xea424648218e2e 0x41400980e3060a 0x1eb44108665021a)))))) (q (q (q (q (q (w 0x4343f8810512b2 0xc140718351197a 0x1dc3338118891b 0xeec209448d891a) (w 0x25646268c0d0566 0xd5465e8cc3091a 0x123618182f706a2 0x216a3f8c43f18c1)) (q (w 0x12942574821968e 0x10ec57781e2895f 0x13540fe8541168a 0xe04226850d0d46) (w 0x1a1434485f70bf2 0x199c03b86631296 0x189c3ea880904ea 0x34ec25a86130c4a))) (q (q (w 0x1407182f705c2 0x1efc1a88959091a 0xc143ed87d10f96 0x2d145a581108703) (w 0x20c60af8d148223 0x1c5e03b80e30e2d 0x4f41e482950145 0x72c0d481a500fa)) (q (w 0x34f438b8109007e 0x233c313862501c6 0x1441882d50cc6 0x189c40482630702) (w 0xc1417b84b51a76 0x12341a889590cce 0x72e5f58892807f 0xe0651189410a6d)))) (q (q (q (w 0x19b415982c70c5d 0x1234134835106aa 0xd56246808d007e 0x1da25ac51b0a05) (w 0x47c752435586aa 0x57c033819301ba 0x6b420a87ad1a7a 0x146e1a88959091a)) (q (w 0x1f6238bc1a70fb1 0x1c5e38b87ad8116 0x19ba42dc53d14e9 0xfc1aa829d0c46) (w 0xc1417b83511a76 0xf2409e871690db 0xbdc436880904c6 0xd444ac803f091a))) (q (q (w 0x18ba28dc51b06aa 0x176c33a866918d2 0xf2402b805f00a2 0xc1469d851b04da) (w 0xfc1a8848d05ee 0x16dc42d862880bf 0x176c33786231062 0x1b4c08884a70966)) (q (w 0x25640028b650daa 0x44467c86d48a37 0x256400287390b22 0x2c0425a86d48b6f) (w 0x34f45178062896b 0x2c2440483ed052a 0x38c24587d90cde 0xeec28d85b712b2))))) (w 0xd5414e805f077a 0xc0c17b848d007e 0x1b54693842f060a 0x5db86a2)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1053922586415644778),(10,136127569615129002432285129600678718783498),(16,12953509935),(17,133605495619799),(23,1117019163707097209),(27,14362787926),(30,596752388752168830615831494825),(31,9187564019034172579991),(39,869297543829495962),(41,8117544776917985763467),(46,1094478076094898315),(47,9187325328253921943703),(50,5435913577717680563731221985787914),(53,616563056342517056409858850955),(54,8523418197380820164758),(56,72845898136035275971076235),(59,1425454),(61,53199082463666751589662856),(75,1094507213153018030),(80,8117508748120295710868),(88,59379802447931),(95,517972787932651562),(108,64383048328715367900954771),(127,118477903405421912725274630),(136,75264044963701557141061766),(139,292766415130451997),(140,131953946189999),(144,8486497689285307326664),(148,70730204047590304023756826),(159,123615100178952994481725446),(163,133596770164765),(170,1338782645162543749576811622776838),(180,102265051635847),(182,119859250954395),(183,7822338331537795268742),(186,9135411188751258165245873797788206449078548275226),(187,100059920646177),(190,1080990366620311594),(193,1925166),(195,1080990366620311591),(196,7674696811760306995336),(205,1193225992035504769351963476334033625973735442),(215,409857804741091353),(216,9150449853946866901047),(221,14362001441),(222,131951864848417),(229,70730203750352729691340850),(230,66526628208672),(235,91819019944070),(236,94018043199622),(237,98416089710726),(238,124804368777350),(241,14905419600110310195234),(242,92918531571846),(243,95117554827398),(244,99515601338502),(251,194621209362531),(260,6494033124652764741768),(261,10847144907794660253702),(262,10847144912192706764806),(269,8080538681735304495137),(270,55919534564749182701256838),(271,1035927981531652239),(275,869297544769175725),(278,1089971173032910862),(281,131955757875289),(283,1117024664419754118),(284,963872585039945786),(286,1080983769818849307),(300,163425616307353245215308726278),(301,10994736874783114616842),(302,10994736881380184383498),(307,963856092365529116),(311,73148646149317538956542123),(312,1053937981860438154),(313,579413066993516285054074077322),(316,2028404388097168380447688350752782),(322,6751801097391215730714),(323,7121285482350571135129),(325,66496823744058005826723980),(326,1026919682631073959),(332,1080949682677186648),(343,16644579511),(351,15052993573043837698114),(353,8412584595705812050080),(356,121504155983932),(358,517946396431958042),(367,1080969475833340078),(369,1080966725443477638),(376,11289668611578937106450),(377,11289920813158069854226),(378,11289920815357093109778),(389,73450582456316567458594962),(390,1089973376620331187),(391,1089971177462849682),(392,15369502753),(393,1089973376620322962),(397,36272091640008663909163026),(399,7748452263954849112118),(401,1080965627676819609),(423,2312442299146564760276648040136722),(425,1080992019110371496),(426,9187320822455002652718),(445,19109680895795185690677187267669344262),(446,614054529363309102598229131288),(448,8929260079442391916566),(450,8855419003328451502111),(451,102158438020456770957393938),(452,8929093428670369226921),(464,842269349062525062),(467,869290946692645017),(471,2250768515762013560846),(472,117570471175457090184601610),(476,2028404388097574244853803695472671),(481,15772164279),(525,1085473625686343840),(529,1035949424760234184),(531,14794739153262386675778),(544,517972787127312415),(546,8966104026352293486731),(558,102158438020457321854566470),(560,9150553451042148909206),(567,4726370943268103663863954989482118),(575,3357699279664776953878),(576,12175328519691929477130),(582,9187320822455002652810),(583,1053962723422060682),(591,1116998272919207993),(593,85214298890262),(599,1090000316467355818),(602,9187568539678109270162),(620,73450656243292862095245459),(626,12470404365078758055954),(627,12470512451469814947858),(628,12470512453668838203410),(638,73148498570862451714842824),(639,121510397894811),(642,73446708122085550532780070),(648,1058448728716075162),(650,120410617782426),(653,22747317947838994871267914539085172422241684701323),(654,133605830647955),(655,1121529364297031849),(661,73752592536779443454320793),(665,102265050898493),(671,117659959230487),(673,68916704763853643288092819),(690,2434136767347830231678982132613144),(700,136354006220952),(701,819754099772031030),(702,56630687973398),(708,292751019887214606),(710,1053963273782313099),(719,1053892896446726170),(721,7181254691),(722,1080982120351064202),(724,15052993575241854238749),(726,8043618171432110120982),(731,338961451062799590379322218530060207538315),(732,1094495120471548054),(736,1022419930287661190),(744,194620672491619),(745,194621209395299),(746,923349534779752584),(747,247607957310063223079140941863),(748,15705358563),(749,616564869694402546296656461975),(750,1859759),(761,8486186851839771033647),(766,1089990971020664967),(769,869298092914180120),(770,106115221528729),(773,7969822195093433688212),(774,869297544030822539),(775,8117436690524915581076),(776,1080963976327979040),(780,1621353597059530792),(781,1621361843598065704),(782,1053962721878720659),(783,7969898749689559433364),(788,8929210537655118815371),(790,1117024664621465800),(791,616566683599640802854310404264),(792,74962293209714411527602344),(793,1117024664621359281),(796,564567458592767445992035500180),(797,1094495670428688586),(803,7181394002),(804,391848903789723673),(805,13282407900186258718760),(812,32947139636544433371283490),(815,131957302050988),(816,56826413324833400558870668),(824,1121529913448865973),(825,819738705199775883),(830,1012654901440759694338514198542),(838,8117288054694580748427),(839,15052993573043099418649),(840,1892398),(841,7674714826158548025480),(852,9187577558973267247304),(854,986400482137440410),(856,136355885498585),(857,136355885498548),(858,134706416484532),(859,136355885252788),(863,8486488680434569994374),(869,8080619772908620996630),(870,936836692819640369),(877,32887555829238513279856572366180244096503817838664),(884,14351864145614343323654),(885,117660630597718),(886,14499438098204019736582),(887,14647012050793696149510),(888,14315123789751604543522),(889,2312442300355490579888528234397714),(890,14942159955973048975366),(891,15089733908562725388294),(892,15089887040847405711394),(895,1121515066753458342),(897,824242854582894622),(899,3318043),(900,3350811),(901,3318049),(902,14499591230488700059682),(903,30225506907821285801525282),(904,14499591248083033849922),(905,963869287847886934),(906,3186983),(908,3186987),(910,6241755206),(912,3350823),(913,118761685434439),(917,30225064172451068622733346),(918,16624574905800796888358939),(919,3186995),(922,3350835),(926,128108541304966),(927,80273610948675),(928,2028448957264014187361744988487686),(929,3318099),(930,14942313105852063088706),(931,80273610948709),(932,287234129338191203542279716930),(933,15052993570294320398402),(934,66528171884636),(937,3187027),(939,80273610948638),(941,1094503367077224661),(942,601708682971479263127449272524),(949,123615100178952993743429642),(950,32947139672586426409041964),(951,1089951383434608754),(952,297140974714950986839901093940),(953,70730646787499302584705038),(954,131951194357894),(955,2028404386284037923464322595749894),(956,1116972981198831736),(957,954879131560116373),(960,684627416971264024),(966,126454038577185),(977,136355885326525),(978,1117024653345759287),(981,391848904863506457),(982,16106512399),(985,1085473624679514269),(992,3357699279667662995487),(993,1012661248707141040763291541518),(1007,66526561099808),(1008,1121528812863414441),(1010,819735405792378934),(1012,837749804301860922),(1014,864771402066083904),(1015,106115221495961),(1016,517970588104056854),(1017,14315123807345938333762),(1019,981864992377716826),(1021,8412701696994047139994),(1022,8412683683695116361863),(1024,102266997989527),(1026,126455515504777),(1028,1026919683100868776),(1030,131944549711894),(1032,2454431560583041301546289728946210),(1034,63228495716405),(1036,8080367507011749019670),(1037,85218325913682),(1038,66528171753532),(1040,65894353240215193989414934),(1041,544992186337779753),(1042,391843406298734606),(1044,136355885162676),(1058,118761685377159),(1059,1117010367815032890),(1068,1031424380426772503),(1072,1053962165746810910),(1079,133048557756431),(1081,463901001410535455),(1082,8965964399368870273158),(1085,810742502202245148),(1113,73148498570861897797746822),(1121,125359158403281),(1122,544985588664074297),(1123,15503728823),(1124,136355549216857),(1125,409860003831472150),(1126,102816283074587),(1128,1026940026482163865),(1129,48383880863775),(1130,8486484160886587252763),(1131,55310754594347282367504410),(1132,1026940026280878283),(1133,584376615431939793531317059724),(1134,9150404751430206619678),(1135,463901001410535466),(1136,131956026343517),(1137,1080969474154668091),(1138,12953485489),(1139,544971292999606303),(1140,409860003831472142),(1141,481917598943272974),(1142,66526292607008),(1143,1094477525801844870),(1144,282280554095039643588122443794),(1145,544971292731129894),(1146,35738087784496),(1147,136355885252793),(1148,66527701721141),(1149,118211527385238),(1150,7121285486749087408281),(1151,1094502817254269082),(1152,247715573772001294),(1153,30238650343438),(1154,837771247731761298),(1155,35738087784480),(1156,6107537440),(1157,1121523864993988761),(1158,2066283061176164335631),(1159,6752269527285920596103),(1160,2176963522319282823190),(1161,1085473625417785504),(1162,707150362641645626),(1163,2028448957264014187371642338213922),(1164,1094495120471548102),(1165,869290946961080477),(1167,1040432131183337622),(1168,1117010367546597430),(1169,75263602133733207933354120),(1170,1121530462063755417),(1171,9187573042176412975271),(1172,2434136759790973803798492227059736),(1173,133606032556210),(1174,16309330098),(1176,103366643826827),(1177,119859653066785),(1178,824241204979908742),(1180,616567288136468207895427080342),(1181,1819518574713471015),(1182,121508719665298),(1183,539802914745270831757384581259),(1185,1080969474154561568),(1186,2312442300960211771139970346336296),(1187,8929070911221921120426),(1188,1053905541636317214),(1189,1089999759597133854),(1190,134702188167317),(1191,66196252509633430609363084),(1192,131955422748872),(1193,118211795427475),(1194,1035930179346415643),(1195,102816485187731),(1196,16711983288),(1197,128655746220065),(1198,1012654900665982928595003195398),(1199,481918149437284378),(1200,16107700257),(1201,1116994424628682904),(1202,792727553399939208),(1203,8486484158686758821927),(1204,65289669010057027776749704),(1206,102816753819802),(1207,9150675063626861953074),(1209,2170465435547780508135207559380998),(1210,136347294523422),(1211,481917598876090382),(1212,977380085656101010),(1213,66528171671602),(1215,14832836640),(1216,9150639005139001606187),(1218,463901001343385614),(1219,463924642386993199),(1220,7785512989),(1221,864757652734271518),(1222,990912328639144083),(1223,517946946456313882),(1224,783682963769843762),(1225,136355885252797),(1226,539769060099315557196938428422),(1227,1094495120404332698),(1228,68916852234211894783967389),(1230,134704738697353),(1231,16241279009),(1233,16617236416925606785221221818539524102),(1234,544998782669357081),(1235,8634112159971199967296),(1236,3357573164031870754841),(1237,1121528811319795872),(1238,1053928080886423634),(1239,1121514516997619865),(1240,106115221422129),(1241,106115020226720),(1242,8633923006042299809964),(1244,18943527341845757527287830577192173593),(1245,58337054090517623562469515),(1246,256731570193645609),(1247,1121529363693240532),(1248,8486470648443270512787),(1249,1094477526070509718),(1250,75264634746043277766869014),(1251,1094477526070542490),(1252,869297544030929050),(1253,106115221528736),(1254,616567288431679163469495738518),(1255,133605831188693),(1256,1094498968963555482),(1257,136905573990569),(1258,118211594494102),(1259,16616688747295328213842367020271812622),(1260,106115422871709),(1261,1094498968359362743),(1262,66528171720760),(1263,6107578442),(1264,517964540790104090),(1265,247615514018863101733507317766),(1266,1053963273782313164),(1267,35737886261277),(1268,109412682498185),(1269,869298094524833945),(1270,16106397721),(1271,2028466291749516060052333485178886),(1272,58829979246621),(1273,13318999609771288756258),(1274,58830449500202),(1275,4464526432741584273439),(1276,265729972281516054),(1277,66526628208720),(1278,25840670990362),(1279,1099011914909311159),(1280,1117026313418997970),(1281,98410049232918),(1282,544992185599336470),(1283,50029859676182),(1284,19109802629869004883880629267339690015),(1285,396364600662482975),(1286,396364600662482969),(1287,391843406298734618),(1288,7453250304037310546059),(1289,8966176068551893532811),(1290,8120770592),(1291,65289927079803932852248712),(1292,14563368992),(1293,6107627552),(1294,14831779872),(1295,1035925232752582790),(1296,131951596634200),(1297,56630755123222),(1298,5905842205),(1299,100616656593031),(1300,869297544769020057),(1301,6789122479188201341063),(1304,103366643605651),(1305,17044175241223),(1306,1035946675981140168),(1307,1121529363625943209),(1308,544983387359035417),(1309,118761685926023),(1310,50583440990233),(1311,1121530462130856089),(1312,35738154893343),(1313,1121515060645560377),(1314,8486331036855090659496),(1315,128100017651782),(1316,35738087735338),(1317,972895727079088202),(1318,56630755123282),(1319,14160715850),(1320,2434171435411844410366175868420162),(1321,960678044181140015910979174434),(1322,1094498966614499475),(1323,1121529913046130869),(1324,9187577559522083528914),(1326,414381199000559647),(1327,1040449725516931207),(1328,8412584596254762442891),(1329,1080992019110232231),(1330,16442425404),(1331,25840603840534),(1332,136902151110809),(1333,108807751447820059793752134),(1334,1094493471136735379),(1335,9187514494833447813320),(1336,1121530461929537689),(1337,6641625096038660710431),(1338,986403780672577675),(1339,869297544769175709),(1340,391843957598208031),(1341,1117025764601692216),(1342,17044175265814),(1343,6107562016),(1344,869297544366366874),(1345,8929093428119875035250),(1346,37887237359087562859652910133361606792),(1347,35737819283481),(1348,103916131229846),(1349,47833453879321),(1350,8633918497494601515146),(1351,1053958323832209555),(1352,1089977222964330524),(1353,282270278373146871828672757766),(1354,409875398537764893),(1355,132504104468541),(1356,1012661248707141040763291418634),(1357,15089887047995372142626),(1358,2028456387322249135360833805762570),(1359,4624936612328584705021965742735496),(1360,12507189738243388162054),(1361,1121529913046376658),(1362,118207567044691),(1363,8965919311140156309530),(1364,544992183451983894),(1365,7084337934513204150305),(1366,136354006221005),(1367,284756435575738605669514952710),(1368,106115489857593),(1369,58830046847058),(1370,133051108442145),(1371,517964540253012019),(1372,14562885661),(1374,544999332492271641),(1375,297137347420983308888509530152),(1376,259998239548003133278443110434),(1377,1974499),(1379,698088180959928345),(1380,1085473625619144864),(1381,118761685434451),(1382,106115489980449),(1383,50033282244637),(1384,16616688732437931716369072554770653190),(1385,118211594018951),(1386,14462706768234112671750),(1387,282280555275775397087943393298),(1388,1117020815256895700),(1389,5369339936),(1390,2454458794962264474872131665592386),(1391,1089975025887764626),(1392,8929066404872709161106),(1393,851282596369686674),(1394,8929206035155875692742),(1396,1094477525197996179),(1397,972895730301067417),(1398,136902151053472),(1400,132504104698016),(1401,8120926281),(1402,1338782651207984607975840436797446),(1403,481939041164943371),(1404,48384350699527),(1405,85214231707662),(1406,123615616849935886723506194),(1407,1094495670428213395),(1409,1378133375638200343),(1410,102158511920029105136517204),(1411,846779546028187787),(1413,68915893012521213693763723),(1414,4462667441651053942844626727805068),(1415,4462667441652123926060145388503193),(1416,132504104665248),(1417,977373488317800582),(1418,7969817691493806317718),(1420,8486367065094702358570),(1421,73753441105024531137265723),(1422,35738087718944),(1423,481917599077490714),(1425,1058452027854921882),(1426,118761684885527),(1427,7969961829223347151000),(1428,1892382),(1429,120960977158219),(1430,73148646149317537614151818),(1431,1094477526137757862),(1432,1026942225773822109),(1433,2150183021712667094620374800023562),(1434,1121502422705299632),(1435,5368971293),(1436,517963990832963606),(1437,8929061901822569136274),(1438,517963990832963654),(1439,1121446889112690720),(1440,1089987120515678387),(1441,517961790601289747),(1442,1121521666105204940),(1444,391843406231584793),(1445,1121521666105114777),(1446,1121502421899804825),(1447,1094498968963309715),(1448,14563377184),(1449,75264561580636860640370904),(1450,1121529364297220297),(1451,15503392792),(1452,1121523865061171353),(1453,4464639043075850993704),(1455,517970588104065111),(1456,8634062617628936134794),(1457,75264561576132708304060583),(1458,134706416558269),(1459,247715573772009497),(1460,9150620994039631102016),(1462,106115489964192),(1464,8412701700842472407194),(1465,1094478076094898330),(1467,1080949676435718175),(1468,1116942737514676249),(1469,247723820176367641),(1470,123615100291544634567647238),(1471,35737886433312),(1472,66524815990816),(1473,50581897388064),(1474,117269494144196338226946082),(1475,122407096840658888262115334),(1476,292766964684947481),(1477,292766414929133593),(1478,122105197422654854925770786),(1479,102816485294234),(1480,100059182276633),(1481,133605831155925),(1482,1094503917571219669),(1484,1094478076094881962),(1485,869298094323531929),(1486,1094478076094660755),(1487,74962366987671961165291689),(1488,7121294492848293650486),(1489,8117414157133615882380),(1490,8597119583838906024076),(1491,601707171482019217629267410998),(1492,1121529913046163637),(1493,846779546028318867),(1494,869296444452053046),(1495,105565598990369),(1496,6751801091344908419103),(1497,522480785270726711),(1498,1121523865061097589),(1500,8412701705241055789210),(1501,936852637953032328),(1502,98416425255046),(1503,63778855551021),(1504,106115221528733),(1505,1035946125889290374),(1506,2454453842597238586166346861051922),(1507,1094498968963571890),(1508,1094498968963571893),(1509,8929066404873044705419),(1510,73147133372170714242826386),(1511,1053937981793214605),(1512,599232499111764944048062873734),(1513,2089335797133173826439968242941962),(1514,15369437304),(1515,517946396499173414),(1516,29922832695026112912244742),(1517,1085473625619234989),(1518,128107534688406),(1519,34758831188952601950822447),(1520,69823878784448976383066262),(1521,7969961796231957798986),(1522,1089992620221554834),(1523,75264561576132708304052391),(1524,32439284441130),(1525,522480785875066930),(1526,56630687957006),(1527,9150638968851158327395),(1528,131956025786400),(1529,25840670990358),(1530,981890277789138976),(1531,396364601467789343),(1532,7674768869354546372744),(1533,43985163116575),(1536,131953878859803),(1537,56630687907854),(1538,1080990360245190670),(1539,105557411618831),(1540,1089970077414260850),(1541,8412584591307564245127),(1542,68915892971992665942253714),(1543,837768498281513018),(1544,98967590600734),(1545,133055739748507),(1546,864790096045736000),(1547,1117026313418776754),(1548,986399381686542483),(1549,1035945574924869696),(1551,995415378779332754),(1552,8929070911222122463402),(1553,7932775542222855282762),(1554,7121285486199667286183),(1555,1080966172868272179),(1556,869298094524858417),(1557,224308023312483),(1558,1053939631262097546),(1559,58829979648070),(1560,58829979648014),(1561,8966153565944704819334),(1562,6107578394),(1563,14631010397),(1564,8486321992267675230262),(1565,869297544769216672),(1566,247615514129579596624601300998),(1567,6789163015433339715732),(1568,8966158069546815512711),(1570,7969961829223346929810),(1571,96217066496030),(1573,9187577558973266985127),(1574,12953510062),(1575,990912328102027403),(1576,616567288431679147526644490420),(1577,132503232192542),(1579,7969898769480768733332),(1580,8965964399369407144070),(1581,58830046847002),(1582,132506453704913),(1583,990912328639144093),(1585,1035937327380496551),(1586,486447590205251631),(1587,14630494238),(1589,7674638264415596781703),(1590,126449676247070),(1591,599232499111769452597506064552),(1592,517972787932479526),(1593,1121523865061171383),(1594,125906430140503),(1595,136349643120727),(1596,136353804386393),(1597,83571004612638),(1598,6826088033726422433932),(1599,8929093430319905046642),(1602,1049465171511795922),(1603,1089954680358510679),(1604,106115490054319),(1605,986394433816969373),(1606,106115221545120),(1608,869298643206905886),(1609,1085473625149415454),(1610,1121502422503882782),(1611,1121514518809747640),(1612,115459191160925),(1614,1121502422637977753),(1615,8892199938323725557814),(1616,869294795721678902),(1617,2312442300355490579888528234397719),(1618,106114751733806),(1619,2312442301262406305528384630046738),(1620,9150562451642387767445),(1621,75263159357832243644145800),(1622,5906112541),(1623,1117026313418735794),(1624,73146875099735434166681735),(1625,120406858768467),(1626,517972787999858726),(1628,468430991934283823),(1629,224308023345251),(1631,1974318),(1632,132504104640665),(1633,101167351849095),(1634,2028399433919380983149711151349784),(1635,8892253978219376779400),(1636,16174817463),(1637,1116991675178483832),(1638,58829979664410),(1639,7932775542222855159840),(1640,16106659873),(1641,12953460782),(1642,9150548929847785488473),(1643,136355549724761),(1644,968375087236792473),(1645,74962366776000577105117318),(1646,869295894897696928),(1647,1117026308049682566),(1648,522480785270988887),(1649,8412701705241055862938),(1650,4243233078744281964594),(1651,1000285777286424601998200684576),(1652,136355684065397),(1653,9150675030637351862389),(1655,124806650757288),(1658,8412526040113757872262),(1659,869297544769167533),(1660,134706416476340),(1661,133057014079605),(1663,1116992770998689846),(1664,1099011914909573335),(1665,1094495120471548039),(1666,1012654900665982928595003260938),(1667,990912328102273181),(1668,869297544769044510),(1669,515037464498629473723766390814),(1670,106115557187614),(1672,12886147105),(1673,1058466323049701515),(1674,68915671624569631903293594),(1677,1094478076094898346),(1678,1094477526137757831),(1680,85222285762590),(1681,8412710711340798935190),(1682,9150580474289180573846),(1687,968374535332282392),(1688,120410617364555),(1689,968375087236792467),(1690,69823878640316744065187990),(1693,1121529363692978356),(1694,12886179873),(1695,517946396499173398),(1697,1094495120404078731),(1698,810742502202212376),(1699,1053941280395296874),(1700,1026919682631098536),(1701,950323300767981671),(1704,963870386016215063),(1706,8928908745346887942176),(1707,85768014356507),(1709,69518842685763405895426071),(1710,66526628151321),(1711,1035926881885814886),(1712,9150620988537844391975),(1713,8966144560948835467414),(1714,40686628233247),(1715,1094495120404390089),(1716,463918595341410335),(1717,391843957598109727),(1718,136123914136696357036982884273683326713862),(1719,869298093987987513),(1720,265742616665235481),(1722,292766964819157017),(1723,265742617134940179),(1724,7785373756),(1725,8929174493463661822102),(1726,1121502422369714342),(1727,1121523315305357481),(1729,65894279435249244284600468),(1730,2028404386284037918960722901221407),(1731,117570471193471488694116358),(1733,544971292731113504),(1734,106115489980576),(1737,6936696433977169379421),(1740,1824012830908153922),(1742,1837523629790265410),(1743,842258351797813276),(1744,6789108968389319221384),(1747,126456722931745),(1748,123617129618052973334986786),(1749,11289920815357093109783),(1752,6936696433977169445003),(1755,481918149437308975),(1756,1094495670428459155),(1758,101709188136992),(1759,66526628192288),(1760,12470512453119216607250),(1761,122406174417886809864421391),(1763,18136064266755552825303066),(1764,7748497304351115518041),(1765,8966135553199758000274),(1769,106114684551225),(1770,106115020071065),(1771,106115489980573),(1772,792729753094307879),(1773,7121235932301658308630),(1774,1121529912375124149),(1775,265738769448411174),(1776,2028401909799496433888709266702370),(1777,270248416590946333),(1778,32438948716573),(1779,247715573771911175),(1781,1089998668676251814),(1782,13282196221657587449894),(1783,19647221532264442089562154),(1784,544965794837422121),(1785,1094424741257109535),(1786,106114684526649),(1791,6936682921528952782988),(1793,8275485592711739642850351350562826),(1795,8892267487368991449230),(1796,8117414155484147163276),(1797,15053083652733704405030),(1798,2434144198313054525625848377425954),(1799,103916131229862),(1800,16616688715104353277841031299877453839),(1801,16616688747293212372292601788047179791),(1802,864771402066083873),(1804,9150404801458388541468),(1805,136354072559709),(1806,819740899994419232),(1807,7084391996402779259034),(1808,66526292213789),(1809,1825580289944514897476308764278790),(1810,391843407305375775),(1812,85215305531423),(1813,9187527987488173162550),(1814,7932514332890752081946),(1816,463924643527843887),(1818,1825580289944514910987658006249487),(1819,95659659354138),(1822,517963990765395997),(1823,95659659354134),(1825,9187577548526832779416),(1826,7896026202245907611679),(1827,100059182391311),(1828,136347495440417),(1829,391839008252223513),(1830,3394610784961363705887),(1831,68916815340722098231640220),(1832,463901001410535438),(1833,1085492866602918065),(1835,15369650290),(1836,4243233078744013266991),(1837,828762946549137542),(1838,8412544060560386654376),(1839,7181393946),(1841,131951864848445),(1842,1080983767805583387),(1843,3154403342),(1844,103916264497184),(1846,265729972281516046),(1848,3357600187829664874527),(1849,8121000024),(1851,544971293066715168),(1852,9150404751430273728542),(1853,8043744286519219970071),(1855,7718191139),(1856,50032946708506),(1857,846779545893945483),(1859,8117414164280642871450),(1861,66528171712568),(1862,247616118039010515035940519970),(1863,85214298890254),(1865,6863008500583537827867),(1866,963870385950048399),(1867,66196547657538609962229900),(1868,55617266144289887205113992),(1869,409875398806208543),(1871,1094492919233421465),(1872,65288783476248604570755222),(1873,7674566196924746129544),(1875,1121529912375025817),(1876,56631426211878),(1877,1094478076094881946),(1880,851283145185796126),(1884,131953476337832),(1886,72538648572195291275821096),(1888,128657491050589),(1889,4462605538907061055616509398958228),(1892,101712946683992),(1894,1026919682966642856),(1896,837755296490463263),(1897,4243233079294842822703),(1898,106115221364797),(1901,17044376600598),(1902,73450656238788712510881960),(1905,1080992565912002603),(1906,106115422855328),(1907,132504104665241),(1908,102258474082319),(1910,32437673631766),(1912,7121271967153038532638),(1913,131954281480225),(1914,105563317084191),(1915,10201079841),(1916,981883686357368922),(1919,10470228001),(1920,131956831084615),(1921,9150566947541339070491),(1925,16107405405),(1928,136902151053469),(1929,106115221553309),(1932,83016282275871),(1933,1117024659184517152),(1935,131951865561121),(1938,864726315981602838),(1941,106115489857566),(1944,12953428125),(1945,8043649714780571410522),(1946,132504104698013),(1949,8965959893569615552647),(1961,1117026313419038930)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570493 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18bc0f5802107f9 0xd5402f85db0cd2 0x176e1a882f7007e 0x18be3dc8a071129) (w 0x176c2a58d3d0b8d 0xeec28d85b7186e 0xd5414e805f077a 0xc14181848d007e)) (q (w 0xd5401082f706a2 0x19bc25784d28043 0x20340d68067015a 0x18ac3118245047e) (w 0xbdc0108d151a76 0xeec1de895901c6 0xfc1aa829d00be 0x861828351091a))) (q (q (w 0x6b469e815f0d19 0x17e2348950807f 0x1a12122c1ad0145 0xd463ed87d51296) (w 0xd561c786271a75 0xd541ae8d3517cd 0xbdc1828809071e 0x154c51143558042)) (q (w 0xe2c5ea8e5c891b 0x84c59744af8d72 0x25b46a44213871e 0x4f40ca451b846a) (w 0x35f42358a628b6f 0xbee17d8ddd0ce2 0x83c10a8c2519e9 0x313467b835506ae)))) (q (q (q (w 0x176e157838b12b2 0x35f4010c02106b9 0xc44e146238716 0xac79d40318066) (w 0x146c677892a8067 0x8d418289c70512 0x28c40ec4235865e 0x8d45b9451b9a36)) (q (w 0x8d6182835906be 0x21944318beb10d1 0x8601083568c57 0x4e21c7c211071e) (w 0x1b42ec467192f2 0x1042036cbc709ea 0x25a33ac2d70732 0x72433a40978cce))) (q (q (w 0x1afe00386be8ceb 0x1ff228dc05d0a35 0x2c5b047178852 0x108e21584228e73) (w 0x2b023fec1d11665 0x10ac01e48318bc6 0x216e21089a2807b 0xdea436c1c3161d)) (q (w 0x1ae4017437b8842 0x10862168716805f 0x270201ec4d10079 0x4244e644d18216) (w 0x21f62b78d028e2f 0x22061cc83930011 0x20c2445c98b0f89 0x3e42be48cf856e))))) (q (q (q (q (w 0x24761ef8bbe8afb 0x24ae2c3868113e9 0x364a497c65d0c61 0x24de2c38581027a) (w 0x1b4a257c4af055d 0xe2419686ff06a6 0x3134336838b18a2 0xd4e15786231afa)) (q (w 0xf0c60582731669 0xe2c35c8bd51986 0x19b41a982fb0c46 0x31c72d82af189a) (w 0xabc1c58d7d06ba 0xabc1c58a5484e7 0x176413982150eea 0x322217dcc4d0cda))) (q (q (w 0x312c17d8b63066e 0x9cc157866d0716 0x9ce626866b189a 0x23642bb863b127d) (w 0x2c4c05384671186 0xac4034846f18e6 0xcdc62884af0d56 0x1ae45ea8c4b041e)) (q (w 0x9cc04685db000a 0x10640e481c7166a 0x1a6157838b0596 0x383c159826107f5) (w 0x2cd420c81c700d2 0xabc1c582cb011a 0x231c62685db04e6 0x129424540699992)))) (q (q (q (w 0x9864008696841f 0x1f3a139c3690815 0x20ca157c77d16f2 0x672158c78f01d2) (w 0x1460b8816d00a2 0x4da0b6cec3032d 0x71448d42fb8392 0xe260a88ccc86a7)) (q (w 0xe2e27c83090d31 0x5c21e1c47111b5 0x319c2e4446f80ae 0x122e0cf84c288e3) (w 0x2b5a257c3171525 0x66469e45778a12 0x392443545db835a 0x1bfe44587dc8c47))) (q (q (w 0x219a0d8c1b11055 0x1ada3d2c83d0f4a 0x27c43dc48c78a42 0x24fe1b5890691b7) (w 0x40c6d049419132 0x25464688a169297 0x25ae34d83cf1af1 0x40c06849718826)) (q (w 0x146028819692f3 0x20c24bec4bb034d 0x1d40cc49839022 0xdd61ba840e9317) (w 0x266e2c98be50b29 0x2a405381c313d1 0x20e407c87d49343 0x1bac03480369347)))))) (q (q (q (q (q (w 0x26de77985c68dd7 0x268a222c4890889 0x268e29b8535087e 0x171c2e584cd1b39) (w 0x2e0c14086f09383 0x1034205822b0dce 0x1ff613b87fc939b 0x27a61da83b30092)) (q (w 0x285e3be83790fb9 0x5e20bac45702e9 0x1bf437c80d504fe 0x346a06ac4270e96) (w 0x1f620bcc05d04e2 0x2d6c320427f8cce 0x1f3429f8a048dfb 0x198606b8660940b))) (q (q (w 0x1df2516c0350411 0xcc409a4a05940a 0xda442e4a2f8272 0x3a4c4194a558f1e) (w 0x234c2a885a894b7 0x265c0114a638b92 0x2b060038c329577 0xb0a562c67b16a9)) (q (w 0xb0e1e383c905fe 0xd9c5c28ddf0de1 0x20c4c24ae786c6 0x3cc6bb4aef84a2) (w 0x125424e863e9603 0x8c411285f89613 0x13b42b48544961f 0x94c6f78db69627)))) (q (q (q (w 0x173c4274b1787ae 0x30e441d4b2190a2 0x2cd612988de9667 0x38c25a3c7690c35) (w 0x10fc26389850c7a 0x2d6e393825c96ab 0x1d025aec4f515a5 0x136c4fa80490886)) (q (w 0x131c584845109c6 0x30c455985cf18b6 0x114c2e244db88f2 0x13342e4819f098a) (w 0x2d8e1f58eaa96c3 0xeda5b5c3eb1731 0x27ea5b7c3b50bae 0xe441ae4b738b3a))) (q (q (w 0x5442c34b75820a 0xfa43da4b7989ba 0x229c670887e972f 0x21fe2f385e1111a) (w 0x22425ccc0071961 0x3a625dbc7d51ce2 0x12cc0cc43838706 0x8d203cc0790536)) (q (w 0x276c6e580cd0192 0x318c2a3429b860a 0x122e24585848967 0x14ce1e7805d0a65) (w 0x231620588c50b8d 0x25ea4edcf531475 0x1e8c34b4bbf89aa 0x13b451a4be595c6))))) (q (q (q (q (w 0x1b5a2b3c42b0ace 0xfdc007426184c2 0x135c55946d787ea 0x2a6c5c444d78b42) (w 0x229c4058b898df2 0x2b465c58ad097cf 0x2a0c20a87ef18fd 0x20fa541c1c91dca)) (q (w 0x1f6c3cd80691202 0x21bc5418ab51506 0xfbc79a4901904e 0x2ad60b18a809507) (w 0x2ac61a483cf1561 0xaa415585d716de 0xd845b7834a8baf 0x2dbe20b8419079e))) (q (q (w 0x19e22ebc5d7056a 0xa5614b8295174a 0x22c0348903107d 0x267c7368a90974b) (w 0x1f6c0458ba50f36 0x2406413890110aa 0x144c22c84cb1305 0x1b242e5832504fa)) (q (w 0x102c6aa840f0d8e 0xde40df88791016 0x24043cd856310d2 0x2e341ba86f88a27) (w 0x202c5288b830cae 0x21a441388a710f2 0x1a3c3a288b91202 0x15742b084cb0cc6)))) (q (q (q (w 0x229c43c85c70b92 0x2404434879b037e 0x1f6a4c1c513117a 0x10dc2a380e317e6) (w 0x209c4378827098a 0x152c64385bd1112 0x260c434879b037e 0x6fc58e49839202)) (q (w 0x241a548c90110d2 0xadc15c83d71372 0x6fc45382531522 0x209c48088b910d2) (w 0x21e45f389c09173 0xadc43481bf114e 0x240443488270572 0x7e443782aa9373))) (q (q (w 0x103c41f83610042 0x22e442a89b9150e 0x1e6c43481bf1306 0x209c48085131182) (w 0x1d2a0dfc8bd0cc6 0x171c2e58599099a 0xdd2289c9090d1e 0x2dc2c343758572)) (q (w 0x2b623cdc14b034a 0x243c1c6824701ba 0x2b41c180731812 0x6fc0e180350056) (w 0x21560e18b0c907f 0x4b43b7883f0155 0x20fe0df81c301ae 0xec3a285070869))))))) (q (q (q (q (q (q (w 0xd841b98133171a 0x20fc0cb83cf1482 0x2304116885500ce 0x21b44688b4b1112) (w 0xad45f980e31152 0x229c405887904f2 0x209c04581a7027a 0x132c26481bf0386)) (q (w 0x171c2cb85cb099a 0x8b64808869133e 0x20fe09b8e69032d 0xb4039803d1811) (w 0x331c05580ad086a 0xf60e188a9006a 0x10d4604865d096d 0x2b402d803b0072))) (q (q (w 0xf43b780670152 0x20fc06b80dd01b6 0x171c2648597045a 0x38c45e88a90b96) (w 0x21e413c82b517e6 0x69c09e88a71016 0x21a44cf88270116 0x8b60df81c31202)) (q (w 0x302403c818f00e1 0x16c01d8039086a 0x19c05480ad00b2 0x36c62e803d0ede) (w 0x70c45480d701ba 0x360c283874a807b 0x2d841e784cb1536 0x165c598840b0b92)))) (q (q (q (w 0x187c09b883f06c2 0x70c116854b007a 0x38c45e81bf1152 0x9e415c82b517e6) (w 0x4f4453880b10f2 0x267c413808b034e 0x19201ec90110d2 0x2e3437d80d307c6)) (q (w 0x1bd4374874b0b52 0x114400f84cb027e 0xadc0458d650986 0x352032c1410166) (w 0x2e0c1f486e50a1e 0x171c2e48b610996 0x19423985930b2e 0xf43dd8145112e))) (q (q (w 0x69c15c813d0166 0x202c0458bf304f2 0x45441388a710f2 0x6fc4808869133e) (w 0x2cdc0ba840a807b 0x2afa032c5af144a 0x1c6118845b0d82 0x283201ec03d0fb5)) (q (w 0xe441ac40d38ab2 0x137c078847e81ab 0x6a425e8538827f 0x7dc32241758b96) (w 0x8b64ae868e837f 0xf601e86671179 0x115c2ad8325122d 0x102c36486c504fa))))) (q (q (q (q (w 0x85410b802e87c7 0x102c1d68348842b 0x1b743424217834a 0x156627a8b1a88ff) (w 0x241a1f0c3e11039 0x1b6232ec3d71486 0x340401146c19002 0x5143c745dd8bba)) (q (w 0x16642cd87f2828b 0x166c26585c48df7 0x1dbe1298d848b37 0x16cc2d88b450eb9) (w 0x1f6e5e3803c8f77 0x105c19982d714e5 0x3112405c1ad082a 0x148627a8aff0a42))) (q (q (w 0x3bdc3c4880b0ef9 0x264c29086b2904f 0xfdc1fa8d451e22 0x3bdc3c48069104e) (w 0x1ace7888d448a43 0x202c1fb87a307ea 0x3bdc3c4877d0a42 0x1e240d686028a43)) (q (w 0x31c69146039dee 0x156434b8be50b66 0x32ca2acc3cf09ea 0x263c40e8687027a) (w 0x156401e869d05d6 0x1e1c6a28f110f3a 0xf3c1f783f707ea 0x1e143c985210c06)))) (q (q (q (w 0x3bfc77b878900d2 0xedc11087768a43 0xf3c07a8d45076a 0xb745788b6f1366) (w 0x1e443c587990f66 0x3bdc3c480690f0a 0x1df4290878f02a2 0xf2110c1ad1dfe)) (q (w 0xf3c4c785599be6 0x1e3c3be8151159a 0x1e2403487850a42 0x88611087831dee) (w 0x3b63cc80ed1079 0x32d2301c7631bd9 0x27d477c47778c26 0x1a6634c803c8f07))) (q (q (w 0x1e2e3e78d570b3d 0x13542e686810d31 0xf6417383b48d03 0x106e0d6841a87b3) (w 0x14ea3d9c0691941 0x199c45f480b89aa 0x20fe574803c904f 0x1032434cac10079)) (q (w 0x214c43388e3037a 0xed455b858290df 0x122e23c848a90f3 0x6b477a891b1dfd) (w 0x225e77b87889113 0x22da453c2cb1699 0x19621c2c7d9070a 0x73c1a648a98502)))))) (q (q (q (q (q (w 0xa6c01b48b983a6 0x52c09f429b8dd6 0xbac1b189e8827f 0x23450848bd8456) (w 0xbac152834c811b 0x22c60842a5859a 0x24061ca8c3a9183 0x1f7248bc2dd0f59)) (q (w 0x13d401e491b98f6 0xbfe17f803c89eb 0xf2180c3010079 0x1a5401e46af8d5e) (w 0x1a5e34b803c8d2b 0xf235ac67b0d69 0x1a2c01e48ef91de 0xc3e33d830e8d17))) (q (q (w 0xf2281c67b0a05 0x13c401e44ed89da 0x140633d850089e3 0xf227dc4fb0079) (w 0x19ec18944f989f2 0xc16182803c8627 0xf2186c67b0619 0xc2401e46ab8d56)) (q (w 0xc1e183803c8613 0xf2493c9270079 0x19ec4df495d932e 0x264e4e8803c9307) (w 0xf24cbca010079 0x270c01e499f9426 0x26fe33d8ae49373 0x2d4a4e1c9cf0079)))) (q (q (q (w 0x246401e49cf8cf6 0x2746536803c9233 0xf2500cb930079 0x2bfc01e4a0d972a) (w 0xc2e185803c9423 0xf2509c67b17a1 0x19ec59d4a439792 0x2a465d4803c94db)) (q (w 0x2f2a55bc67b1799 0x2e9c01e4abf8cf6 0x2b3633d8b649583 0xf2572c67b1825) (w 0x305c01e4ae9973a 0x2c36657803c95ff 0xf258dcd030079 0x19ec6744b3b9a02))) (q (q (w 0x2d8633d8cfa96a7 0x33aa5b2cd1d0079 0x27fc01e4b6f8cf6 0x2e4e68d803c93ff) (w 0xf2597cb2f0079 0x19ec51b4b95973e 0x2e766a1803c946f 0xf2553caa70079)) (q (w 0x359c01e48ff91fe 0x2e966b1803c973f 0xf252bca570079 0x36e401e4ba79b96) (w 0x2f1e74f803c9753 0x31ba53dc67b14f5 0x19ec4b74bc98cf6 0x2d3e5a7803c92df))))) (q (q (q (q (w 0x35ea2fec67b0bf9 0x337c01e4bcb8cf6 0x22ce33d88b2979b 0xf25e8ccdb0079) (w 0x19ec31444d989b2 0x147628e803c8c53 0xf2011c0230079 0x21d401e4be59882)) (q (w 0x1d6e3ad803c90eb 0xf231dc63b0079 0x316401e405d80ba 0x2b7e33d8ade97cf) (w 0xf23aec75d0079 0x51c01e45058a0a 0x147e33d851e828f 0xf25f5c67b1bd5))) (q (q (w 0x19ec13749c7938e 0x2cb633d8b2c84df 0x1c5a49cc67b1271 0x3b7401e47178cf6) (w 0x2ffe33d8c2097fb 0x13f24a3c67b128d 0x377401e44fd8cf6 0x302e33d8cf89813)) (q (w 0xe0204bc0970079 0x84c01e43818cf6 0x1ac633d86b08427 0x12d2609c67b1a75) (w 0x19ec31544b58cf6 0x8d611a803c8c57 0x2b8228dc51b0079 0x1b401e4ae18cf6)))) (q (q (q (w 0x21f643e803c80db 0xf21a8c67b06a1 0x24b401e40338066 0xc6018803c925b) (w 0x266a551caa30079 0x2aec01e499b8cf6 0xb0e161803c9577 0xf20bcc1790079)) (q (w 0xe2c01e4445888a 0x14ce299803c8717 0xf25b1cb630079 0x19ec43f4b6b96d6) (w 0x2e6633d8b9890ff 0xf2130c2610079 0x2c4c01e45b98b72 0x19ee33d8b409627))) (q (q (w 0xf24edc9db0079 0x2d7401e45678ace 0x17762ee803c9683 0xf23ddc7bb0079) (w 0xa6c01e4b5d9d4e 0xa6e4718852807b 0x24aa471c1c3129d 0xe841e4492b88f2)) (q (w 0x13d424743a195d2 0xb1c160800c929f 0xb1e2e786408583 0x1f543eb894918c9) (w 0x2e8c0b88198982f 0x213c769882a82e3 0xbac3154c1d90a2 0x3b4c4164c21905a)))))))) (q (q (q (q (q (q (q (w 0x1f5a612c86310ca 0x2c7a619c7b70366 0x2bcc5574c3985d6 0x310e55c87a69883) (w 0x310c624c1b30f89 0x16bc1f04c438f4e 0x312e24f89dc87c3 0x2d141958841156a)) (q (w 0x12ac061850101be 0x152c41b8199032e 0x37e28b8c4302c6 0x312e2a58c4b1081) (w 0x313601b8d511031 0x65462584ab1689 0x37c1f783f10ef6 0x20dc6838c5f0a2e))) (q (q (w 0x313450e8c4302c6 0x58c2a58785036e 0x184c33c40df9886 0x1b0c41e82b5189b) (w 0x20b467f81b9081a 0x12ac0cc83cf07de 0x1fec42084a50952 0x23442b6856f0b66)) (q (w 0x310c0b1854b106e 0x3b2409944a981be 0x14042ba80d708da 0x165c0718c5f0a2e) (w 0x58c2a585c71032 0x11b642080371886 0x20b41f78af11079 0x310c2368af18372)))) (q (q (q (w 0xa2a236c4a901be 0x16cc3fd85010956 0x2d2c2b985710a2a 0x58c06f84a908da) (w 0x310a06fcc43106e 0x1f142a58a1b15e2 0x37e3e280df1066 0x1e14416839d0829)) (q (w 0x1a4a145c1b70372 0xfd45d08ca10072 0xa2c3c2882d0322 0x310c4bf81b70372) (w 0x11b641b88c30f8a 0x8c41ef83db1989 0x33fc4ee881d0d86 0x21042a587e3106a))) (q (q (w 0x11b42e381b70372 0x20ac3e2854b0b2e 0x327c20c423181be 0xd8420a83f5107a) (w 0x310c2a5882d13ba 0xa0437c446d9082 0xf5c58e8d9d0dc6 0x20d41b983770d7a)) (q (w 0x2104415882f0fc6 0x12a622c854b0b8e 0x241c254869d0d85 0x234c2a588411056) (w 0x1f142a5846d0372 0x6b45a640df81be 0x12a662487a688db 0x140621785270c71))))) (q (q (q (q (w 0x5dc41682dd1079 0x15c60bb882c8a4f 0x1af606d85739942 0x149e0d685270155) (w 0x6b40c684110ae1 0x61467148d38952 0x145c41688330822 0x210421a817716e6)) (q (w 0x23445a58467006e 0x6b441b88d30276 0x27c25484b10992 0x12c61fa8ca0813f) (w 0x4ec46180a10ae2 0x1af425481ad106e 0x6b4293809f0146 0x191c41d40a18952))) (q (q (w 0x1524334883309aa 0x2b6406f862d0c76 0x91c09c846900be 0x2e84015802d0052) (w 0x5dc41684110952 0x2074553405f835a 0x164c419859d02a2 0x210402f87e500b6)) (q (w 0x63c0c0882b15c6 0x104453b846d079e 0x31743e28177105a 0x28404d80dd01ae) (w 0x17e41b81ad0952 0x15c06280290fc9 0x17c54281330137 0x12a40d68837013e)))) (q (q (q (w 0x12c46ff405f8142 0x27e25481ad015a 0x1f140d680df0ab1 0x20ac2c8883308da) (w 0x104453b83cf0322 0x5dc416809f012a 0x12a43f280c9018a 0x4cc014813b00be)) (q (w 0x2aea04ac0a1035a 0x15c08981950462 0x254005806700b6 0x6b409d81330052) (w 0x2b204ac0a10952 0x25402f81ad11a6 0x12a404a80db0ae6 0x2e8454f819c80bf))) (q (q (w 0x20dc1c983991942 0x4bc09384a9035a 0x27e0658696812b 0x15c45d680730129) (w 0x15c204ac05f0952 0x17c2548073175a 0x63e14783f88143 0x2e84051809b0325)) (q (w 0x6b41c983991942 0x2842b8811d0952 0x317441e405f80be 0x5dc4168ca1015a) (w 0x37441b80a1145e 0x2540d6805f026a 0x16403c405f8952 0x37406b84350fca)))))) (q (q (q (q (q (w 0x12a40d688370326 0x2565d0857080f3 0x15c203cc4a900f2 0x15ec06d8dff07ea) (w 0x1ada03cc4a900f2 0x1b1a04dc6970a4a 0x4c42a2831f1242 0x32c5d0841106c2)) (q (w 0x1f9441680c5019a 0x210403c805702ee 0xd401d84a9035a 0x17c04980990072) (w 0x1e4236857080f3 0xe8a03cc05f0132 0x2542544099865e 0x6aa04ac05f0072))) (q (q (w 0x64c409813d1c8e 0x46c208809d0596 0x5dc41680e30246 0x12a404a81ad0f8a) (w 0x24842e240a180be 0xb4405485450992 0x8c45728137175a 0xa2c0bb882d00f2)) (q (w 0x64c05085970f8a 0x8c60d680950952 0x1a5c2e080cb1209 0x12b421a85251386) (w 0x20dc5d682d10152 0x15d218fc4a9035a 0x13fc18f82fb0a02 0x6b42548193106e)))) (q (q (q (w 0x1e401a82310046 0x2540d687c50516 0x12a45988177105a 0x28402f803b106e) (w 0x1cc5d6863880f3 0x6b441b807900ea 0x2840bb882d0952 0x4ac650841080f3)) (q (w 0x28625481ad01b6 0x1cc04e8bad0821 0x20b40508079033a 0x6b402f809502ee) (w 0xb8434b405f8952 0x256329867880f3 0x17e02f8b910f09 0x2860e383ef0585))) (q (q (w 0x18c20bbc13d131d 0x7ac14a8bbb0076 0x2f5c3e34231851e 0xae4706428b9ad6) (w 0xb0e1b586c4852b 0xb5616a80730159 0xc7e1c983990019 0x1eba152c2a50355)) (q (w 0x30c34c432f8366 0x14a419c894d01c2 0x14740638ba481c3 0x265a185c30b0fb6) (w 0x17644c98837168a 0x29a19cc4f50a2a 0x29e41b883d1ca6 0x1f94232805b00aa))))) (q (q (q (q (w 0x2e7c19c8b1b1232 0x264c4ae8515086a 0x1f6c1848a4309ea 0x15641b85d90616) (w 0x13d402f8c5f1c39 0x20dc18589190a96 0x1f9468980548673 0x14545a28b1b0eba)) (q (w 0xc2c3ed830909ea 0x2d4458d4055906e 0x265c02a81671582 0x20dc18584f500be) (w 0x29a02ac9c30b2e 0x280446c84350956 0x2d0458d8449004e 0x164419c81671582))) (q (q (w 0x290c18580550c76 0x9e27a88370fb6 0x1d2202ac69b00f1 0x1e62e485c70aba) (w 0x9e0138ac31079 0x288a053c6651079 0x152c01b88390a7e 0x20dc5a58b450cca)) (q (w 0x10f42fb4339907a 0x116456e43a388b2 0x20d42d38cff0d86 0x210424d854b105e) (w 0x37c0e38c4a87f3 0xce4621883711a2 0x70c19c80de88d3 0xce462184690af2)))) (q (q (q (w 0x2c142e783f881bf 0x1b0c22c84270eaa 0x124c41a85cb1082 0x33fc2e385a7105e) (w 0x14b402f854b1436 0x20f219cc0df155a 0xce619c883b0cc6 0x20f433180a71665)) (q (w 0x29c36d883887f3 0xfe419c86b91076 0x109c3aa8d990ece 0x20d42e58a1b099a) (w 0x17c2a585c70b4e 0xce641780df0926 0xce4241865b096d 0x165c264883d00ea))) (q (q (w 0x286c2e385cb1066 0x37c621805f0a96 0xcac060830e81bf 0xc3219cc3c7032e) (w 0x2ffc20843f98652 0x199444e442780d2 0x11b61b0840888d3 0x24b2254c151131d)) (q (w 0x22c3e944ab85c2 0xd1c1b08c748963 0x1dc6af8203149a 0x20dc38986670cca) (w 0x27fc59d82e109aa 0x17a40fa892d1cae 0x13fe0f985ef03de 0x92432284bf1309))))))) (q (q (q (q (q (q (w 0x26d41fe816315c2 0xcf4101830f18e2 0x173c03b81f303ea 0xc4420545019142) (w 0x26d452283cf06c2 0x7cc0fa81ef182a 0x152c51e87928a3b 0x304c4c183910b2e)) (q (w 0x1a1426a8b5313ca 0x20dc28e82e10d12 0x357c30e85cf0a02 0x198c33386651142) (w 0x30542f584330862 0x7d40f981ef09fe 0x13241888a7e8867 0x223c2f582cf0cf2))) (q (q (w 0x136a188c5ed0866 0x21c43fc85df0962 0x1dc219888f0b3a 0x198c45043118622) (w 0x2f52188c4690622 0x80c1a388f306c2 0x199c03b86651abe 0x7cc0fa81ef182a)) (q (w 0x24b44ff82e1106e 0xc462f785e90622 0x7cc60a846d1791 0x2922219c1f503de) (w 0x10cc234c92d05c2 0x30541eb8b17106e 0x94c0f981f503de 0x3052219c077109a)))) (q (q (q (w 0x7cc0fa81ef08d2 0x55a234c84d04a6 0x1bd40b98977010e 0x2e343568bd30e0e) (w 0x11cc02584790f06 0x191405c82e7027a 0x11a42e78db712be 0x357c1298433056e)) (q (w 0x1dc33186651142 0xc4442683d70cce 0x21c43fc85df0862 0x7cc0fa81ef182a) (w 0x10c60868b988623 0x4241c8856f1271 0xc4618888a48867 0x2562234c8590fa5))) (q (q (w 0x28d2236c311073a 0x27742a58cd51a96 0x198c450842d0d3a 0x7cc45286651abe) (w 0x10b635c81f503de 0x80c21684ab068d 0x7bc0f986651abe 0xc44034883703ea)) (q (w 0x10b6452866700ee 0x11b477388ad06c2 0xd2a236c311114a 0x357c101836108d2) (w 0x7d40f781f30cca 0x20dc4528667103e 0x7be236831100d2 0x7bc5ea836f0859))))) (q (q (q (q (w 0x1a441b846d0f26 0xfbc20b41ef8622 0x38c57d8d2083e7 0x70c34641f580fa) (w 0x1f1c0db87868623 0xd5e1b08356885b 0x32234ce790f91 0x11b60f78f311baa)) (q (w 0x12b416b8b0b00a1 0x1bc5e080a50146 0x7bc0af816100ae 0x12ae0f788d1038a) (w 0xfdc00682d70d25 0x12ac0c98a8507ea 0x49c09288d100de 0x43c0e28113023e))) (q (q (w 0x1be0f78069000a 0x1a40028039021d 0x12ae0f78a60823f 0x36c2256c5030045) (w 0x43c0e2811f0956 0xc7a08fc069000a 0x71408f813b1376 0x1bc0348005021e)) (q (w 0x19d4006411f83de 0x47c06d811d1782 0x7bc0348005021e 0x12c43f784aa8963) (w 0x14087811f023a 0xc7c305411f80d2 0x7141fb84ab0302 0x19d423644ab83de)))) (q (q (q (w 0x43c037811f0956 0x242a037c069000a 0xe64489446d8c4e 0x5443ed87f68957) (w 0x2b8c3f485d71a7e 0x1dc045841707de 0x1d5c0ee81c506c2 0x1a43f287470e7e)) (q (w 0x199c03780e3020e 0xa410488808963 0x71403484b10226 0x12c616e81ef0246) (w 0x13fe21785b30959 0xb4e21482d3125d 0x234221ac1ef0869 0x7bc2a1450183de))) (q (q (w 0x3e0f7800e8a3b 0x22006c1ef0019 0x7bc4e7400983de 0x14a60f78b448a4f) (w 0x2cc22a1c1ef1185 0x7bc5a5457183de 0x15d60f78b708ae7 0x2ee22bcc1ef1011)) (q (w 0x7bc5f045d783de 0x17a60f78c0c8bbf 0x2e922f5c1ef1a45 0x7bc6a445ed83de) (w 0x1ae0f7806a8bdf 0x1362305c1ef0ff5 0x7bc3ae44d983de 0x1a360f78c5c8c63)))))) (q (q (q (q (q (w 0x2ff2349c1ef153d 0x7bc72746bd83de 0x1c4e0f78a848db7 0x3b3239fc1ef1331) (w 0x7bc31c474783de 0xd560f783548c73 0x442146c1ef0519 0x7bc440411183de)) (q (w 0xf0e0f783c28ebb 0x1eea36bc1ef0dad 0x7bc160478383de 0x2860f780a08583) (w 0xc7a3c9c1ef12a1 0x7bc185431f83de 0x2ec55084e883df 0x10fc511853b0a12))) (q (q (w 0x6a40d28043010e 0xacc0fc83468617 0x2eac1e28c4705c2 0x104c1b08c9504be) (w 0x343403487c50596 0xd0c20744e98f8e 0x1eee3d186968f5f 0x1f4e2b8815d032d)) (q (w 0xf5c48388bd1639 0x22c33388168fcb 0x21dc20f841d098e 0x152c32e441d8f96) (w 0x1f2e1ea8de2883f 0x69a3f4c5bb13c9 0x34123fbc081029e 0x1daa3fcc41d01ca)))) (q (q (q (w 0x1fe40d281a90296 0x1e2468885130fee 0x10743e487eb10be 0x2d9411d8c7c8ed7) (w 0x102a3fdc0090066 0x1e040eb81b506ae 0x1fb45e88ba7135e 0x58c0ad85c10eae)) (q (w 0x1fec182806902be 0x5ec0c283f107e6 0x1be20bdcb93079e 0x177a0dac2b70572) (w 0x75e26884f70216 0xd5e27584230b21 0x362268c4eb0869 0x14642f540d989de))) (q (q (w 0x216c29b45b58b6a 0x35ac02184ae8f03 0x10745078825069a 0x1fb63d2840a895f) (w 0x73c3d7883504f1 0x10745f9808b0556 0x22404186e88ff7 0x1241d84089883a)) (q (w 0x1f64404c41d13fa 0xc645c28089055a 0xd2c1a38d8b016a 0x20f40c388bf0f4a) (w 0xffc3f688a3100e 0x21415184ae8fdb 0x12be07c81a9081e 0x204e07a82071389))))) (q (q (q (q (w 0x18542fb84530d85 0x16042de84c088a7 0x178c2f085f68983 0x10c38e8740902f) (w 0x278c26385810b0e 0x107426e85570a9e 0x75475487fe8a9f 0x7244534741839e)) (q (w 0x1fdc1d886fa903f 0x10742e585c7099a 0x1bb42668ad4905f 0x6a407a84c3098e) (w 0x107454e4837883a 0x1dc0db8610909b 0x2f943ec87990cda 0x293c2a44859820e))) (q (q (w 0x225423c844b10b2 0x184242cc669116e 0x184603b856f1de6 0x27c43dc82e30141) (w 0x19a445b86110fb2 0x2b2050c859112a 0x4b6654812d11ca 0xb8c0118013155d)) (q (w 0x4b46ff819d027a 0x6cc3dc83ef00ea 0x2bcc2e284c90fb2 0x225445188070b3a) (w 0x22fc280856d0a96 0x225450d81ad0ade 0x61c1a3412d8a96 0x19ac1e2807705c2)))) (q (q (q (w 0x1846132883d07da 0x21c60b281670ee9 0x21de433829b0815 0xbac3dc8de50fb1) (w 0x20f40b2815d10a6 0xd641b081169103 0x32c062806910ce 0x1ee40b288530fb2)) (q (w 0x3844736488f82ba 0x21bc17382770456 0x6941da83b710ee 0x214c3ec88a3100e) (w 0x219c0de829b0f72 0x223c440429b883a 0x21de062886890df 0x21dc440ca0f110d))) (q (q (w 0x223c41e87d9027a 0x6cc3ec486f90de 0x57443788778f72 0x39b43d6869090df) (w 0x1ee40b288530fb2 0x596437815d10ee 0x1034205822b1289 0x223e08c8a8c90df)) (q (w 0x123c31a89ed00f1 0x1a6c2928435089e 0x40c06387990d2e 0x1454451800b0bda) (w 0x13ec0b285910b2e 0x8cc40c4079883a 0x1e4443816501da 0x8ec1488eb881db))))))))) (q (q (q (q (q (q (q (q (w 0x2ac0528cab0276 0x15c406b81c30076 0x694264807d1802 0x15cc2cb85c90352) (w 0x221c3ec80f90fb2 0x59428a859100f2 0x3b641e80ed09f6 0x6e4433803b1245)) (q (w 0x15c43cc857301ae 0x6b43ec887713da 0x5942c8851501da 0x23dc34b40ed89f6) (w 0x71c30f813b018e 0x1a4a148c03b01ae 0x49c4728eb900e6 0x49e0e383930732))) (q (q (w 0x23aa44ec8c70d2d 0xf7c0f186591b86 0x1b8424e836d0dca 0xb2c03b89fb0d8e) (w 0xcec208869b056a 0x31c44e831507ea 0xec14881270c72 0x228c40380af01ae)) (q (w 0x10740e388bf0b2e 0x3e44f68818824f 0x49c3cc42918fb2 0x14542d885710522) (w 0x214c27d81650b22 0x1e466b88870fb2 0x1ee443b89f8824f 0x3e442981270523)))) (q (q (q (w 0x1e603c88870fb2 0x1f6403c88e710cd 0x299203cc8bf10a6 0xc1c433869707ae) (w 0x1e2093c4fb00d2 0x214a03cc83d01da 0x5942c88597024e 0xf3203cc4fb00f2)) (q (w 0x1c47786990c9e 0x59427d859500f2 0x594005848f0016 0x1da430c407989f6) (w 0x49e5b086c681db 0x172a165c0751bfd 0x8cc327c539097a 0x221c3cc80eb0352))) (q (q (w 0xe4445f48a18372 0x165c2d98639103a 0x1ee40e1816d07ae 0xb840b287d90f96) (w 0x1c0058bbd0182 0x219c17c807910a6 0x27e43dc42f980d2 0xa4231cc1ad0386)) (q (w 0x18e4099803b0fa6 0x1c0058bbd0182 0xc9c3ec80f90fb2 0xbe441e83f9061a) (w 0xa46443807910a6 0x1b4c36a846b0bad 0xb840b28a39117e 0xa4441e8799019e))))) (q (q (q (q (w 0x1e41868327110e 0x165c11989b685f3 0x33c0b280690b22 0x1afa17cc2f90522) (w 0x1c0058bbd0bbe 0x29ea1fcc165019e 0x3a43ec45d78f4a 0xbe42ef8bc28c73)) (q (w 0x1c0058bbd02ca 0x81c37a42f9819e 0x3e453c834d1276 0x1fb40c146d3883a) (w 0x1c5de85ea8f97 0x33c0058515131a 0x30a2452c2f902ca 0x20941548361035a))) (q (q (w 0x1dc3ec87ad14f2 0xb8412483bb04d6 0x2c2478303107a 0x20921ddc165019e) (w 0x1f643d688a790ee 0xeec027866b00ee 0x2c2478303107a 0x20921ddc165019e)) (q (w 0x1dc456c7d90f5a 0x123c181883d0cd6 0x221c1dd886719a2 0x2c06782f9114a) (w 0x2ad443343bb82ca 0x22963ec88770372 0xc0e0058303111d 0xa9a14dcc010535)))) (q (q (q (w 0x223e20e89771c26 0x1e417c832d0619 0x27ac1d386d685f3 0x335c093430d838a) (w 0x40c2f54127917e 0x263429286b4865b 0xbf41dd80cf00f2 0x5f2292c165078e)) (q (w 0x177c0eb83cd0492 0x387a0bec29d02ca 0x20f43cc806901ae 0x5f444380f91c96) (w 0x2fcc07180d1066a 0x5f60b285250fb2 0x5f20ebc4c90d99 0x1444247417d914a))) (q (q (w 0x594005817d00ee 0xcd6453883c82fb 0x177e3ec806907de 0x36841b0839f024d) (w 0x7ac0f6807907fa 0x1e6406481278072 0x1eb42ef88670f56 0x144403b87d90a4a)) (q (w 0x5940be84f7110e 0x2a241f8833487fb 0x13dc44380c90a4a 0x1dc3d687d902fa) (w 0x3ae413283cc866b 0x59428883fd066a 0xfb41f98e1e87fb 0x9dc32141f183e2)))))) (q (q (q (q (q (w 0x8ac39584bf0cae 0x250c14e89e70352 0xcd443387b910ee 0x3ae418a83eb07e2) (w 0x1494451880703e2 0x20f407c853b116e 0x13543ec83fd0606 0x5940be84f7110e)) (q (w 0xcd6456869083e3 0x219c0938d750f31 0x7c419a8877156a 0x20f407c853b1e02) (w 0xf3c3ec83fd0606 0x221c06484d50a4a 0x49e0b2817d09ee 0x33c1dd8acd0b21))) (q (q (w 0x1e40b28525024e 0x219c14888a0819f 0x33c17c806907f2 0x173c45b41278fb2) (w 0x20f4327890282fb 0x3ac0db886700d2 0x1f643cc88a10466 0x1c742e440eb910e)) (q (w 0xafc10584cb087e 0x193c37a86f70e3e 0x6940d4814d010e 0x1da0f8c41d17e6) (w 0xeca148c7ad061a 0x36742e242f9879e 0x14dc21c837b0996 0x107445188070a72)))) (q (q (q (w 0xdfc18a8eb88607 0x152c66b85531afe 0x361c5be87370606 0xc3403b8201030e) (w 0x2f0414881ab029a 0x8940f881b910ce 0xd84776834d0f72 0x228c40380af0692)) (q (w 0xbac19e80eb022a 0x3e403c80cf10a6 0x7c620e87d9110e 0xa461cc83931d71) (w 0x368415a82090645 0x1eb413c81c30076 0x2c00380770122 0x4043ec88a3100e))) (q (q (w 0xc0e20e806910ce 0xc8e48f80d5046d 0xc0c21a807511c5 0x35c068832309e6) (w 0x40443381b90536 0x3ac0f8883d00d2 0x33c0b280af000e 0x3ae09387d900f2)) (q (w 0x35c1b08d11120d 0x219c14d80d11a66 0x2bc00580690b4a 0x3ac27b812702ca) (w 0x2be067885300f2 0x22fc64b85710b21 0xd243dc836106de 0x1f643cc80e91ae2))))) (q (q (q (q (w 0x2dda068c83d05d6 0xbac068897901ae 0x214c0b280af107a 0x49c3ec8079019e) (w 0x214a03cc0eb09ee 0x1c1e783d717ce 0x6aa057c06910ce 0xd62068c7d90f5a)) (q (w 0x219c0dc83071b7a 0x3ae08087d900d2 0x1a443380af1cc5 0x1e45f840af81d6) (w 0x1a443381b901d7 0x49e4e8854b0fb2 0x1e640938649110d 0x1f640348867015e))) (q (q (w 0xc340688076815f 0x219c3cc87b9073a 0x22040dc81b70366 0x2bc41e888701f2) (w 0x31c44e40d18fb2 0xe46d0813b0192 0x49e0f681c501ae 0x368409b8aad1339)) (q (w 0xcec3578d83018a 0x49c36b8eb90602 0x2a543dc81c501ae 0x20f403c889501a2) (w 0x2f043ec8887015e 0x1e444a8a950f72 0x1f6444380af107a 0x32c066809a82cb)))) (q (q (q (w 0x1b5c039819d0326 0x5941cc83930522 0x2a543dc80d7038a 0x20f403c889501a2) (w 0x26e3ec8887015e 0x20f443381b9141d 0x26c5a4879881a3 0x20f43ec888701a2)) (q (w 0x8c5d1409b815e 0x1514280807500f2 0x1e6404d84f90206 0x1f640d987b9036e) (w 0x49a068c0eb035a 0x3441fb86d70522 0x6cc43387990f72 0x1f6407581b9036e))) (q (q (w 0x3ae081854481a3 0x13e4068854b1192 0x29f43cc40d18136 0x5960db8b66824f) (w 0x5943cc856f01d5 0x20f404d84f901a2 0x25e204dc7d9015e 0x10744b940af89f2)) (q (w 0x59620e86ee81a3 0x1bd2001c41d0005 0x107437b41ed883a 0xa4620e8a9883e3) (w 0x1fca14dc41d0e89 0x10743a54301883a 0xc1e20e87108607 0x1bb2186c41d0dd1))))))) (q (q (q (q (q (q (w 0x107457e4323883a 0xeee20e8a50866b 0x28221fcc41d0ee1 0x10745c343fd883a) (w 0x144620e8b7c89e7 0x2f4a12cc41d04b1 0x10744084525883a 0x17ae20e876c8bbf)) (q (w 0x35b2321c41d1b31 0x10746ce4649883a 0x1abe20e8e028c9f 0xec235ac41d1b85) (w 0x10746c343b1883a 0x16a620e85a88d9b 0x1d22374c41d1c45 0x107454946ed883a))) (q (q (w 0x1bd620e87c28ddf 0x55237bc41d1c69 0x107413c4155883a 0x1a3e20e868e84f3) (w 0x66a388c41d13ad 0x107433e419b883a 0x5620e80148cfb 0x15921dcc41d0771)) (q (w 0x107415f4565883a 0x1c7e20e89c0857f 0x136a39bc41d14c5 0x107428944db883a) (w 0x1c620e80708a27 0x2bd23a2c41d15a1 0x10740324749883a 0xf8e20e83e280cb)))) (q (q (q (w 0x1bea3a5c41d1d19 0x107411646fb883a 0x1db620e876e845b 0x1502185c41d0615) (w 0x17fc05086d10d16 0x2392050c0690c12 0x219c5a6841d9202 0x6f60d68f1f037a)) (q (w 0x17fe4e9839b12e1 0xd1c3b7cdab0695 0xd220ffcebd03fe 0x1cd40ff83190c72) (w 0x35e437086550d1e 0x1574034883d1146 0xd220ffc59d0ac2 0x1b441708bdd01c6))) (q (q (w 0x7fc34d86950d52 0x22c430888b70bb2 0x9d4034883d0752 0x286c119879906c2) (w 0xe741f68417035a 0x43c52541ff844e 0x21641c588b708f2 0x7fc33680a10cd2)) (q (w 0xe740d68a1b0466 0x15fc1f68227082e 0x17fc75c40a180d2 0x6f2050cc090142) (w 0x152c50d81ad03e6 0x6b420e40a18142 0x152c60488e4837b 0x28605081bd1436))))) (q (q (q (q (w 0x20f403b81870695 0x5ee0bd89c6837b 0x399403b83ef10e9 0x135423c85871aca) (w 0x10dc2dc8545112a 0x2fca0ffc8b70896 0x1f64336807710ee 0x21c42f6811f01c6)) (q (w 0x47e184844b03b6 0x225423c8d650d21 0x22dc3ec8437023e 0x89e2428a74823f) (w 0x225208fc669023d 0x140429e8a07044e 0x47c1e6422781c6 0x13d42a08871173a))) (q (q (w 0x10767328eda8467 0x43c3dc82270466 0x1f64034800b00de 0x2a04732422781c6) (w 0x31403c809b0467 0x89c29ec77511de 0x2e741e642278fb2 0x1ee4071841d10e2)) (q (w 0x1f6429e800b00de 0x2c037862e883b 0x16ea2aec0e30a7a 0x21c42c885150846) (w 0x1574184806f09ea 0x1f64113841d0a7a 0x107643885ec844f 0x225473288e10b05)))) (q (q (q (w 0x13c47289648a7b 0x1134232853d038a 0x2f0c09684d50a8e 0x15761138b63083a) (w 0x14f40d98aa50b8d 0x61c1a6456191c2 0x2a041d082e100ee 0x3a40d787b907de)) (q (w 0x225441e855d0f32 0x6be0348227083a 0x6bc17185610f71 0x8ca0d7c227083a) (w 0x1dd4477809b027a 0x14c27684ac8467 0x2a0408f85470a92 0x8cc0d7800b07de))) (q (q (w 0x22dc46d8227083a 0x225411981af0cd2 0x14e3ec8227083a 0x20f43cc8f1f16cd) (w 0x151a08fc7d900d2 0x19a408f812d03fe 0x26c0b587d9035e 0x1074029813d05c6)) (q (w 0x21dc55c4053844e 0x143dc816b1636 0x49a04dc053000e 0x47e02980e3020e) (w 0x16740968acb0b05 0x3a4093416b912a 0x58c08f816b0f32 0x4f4034883d0136)))))) (q (q (q (q (q (w 0x7144c5409b8fb2 0x1354011853d07de 0x2c4c21a812d0a8a 0x26c21081070fb2) (w 0x280c540411f80a6 0xdbc07481271cca 0x1e6444a80a1117e 0x26c3ec8069107a)) (q (w 0x165c51040a1823e 0x17b42c8854b020e 0x26c05084f51636 0x28742c8405380a6) (w 0x6e458d854b09ea 0x58c65687b88137 0x152c02988670136 0x1e8a04dc7d91636))) (q (q (w 0xb0410e85dd1216 0x2fcc03b83a1171e 0x271c3ec8cd1021e 0x23fc0718b9d00b6) (w 0x10743ba85950b22 0x14c433809b10e2 0x177a04dc07909ea 0x191c45b40a187ce)) (q (w 0x151426a844d0cd2 0x47e04d88950a8e 0x22dc58388e11565 0x39dc3e58077079e) (w 0x22fc11b883d0fda 0x1b42093c89510ce 0x9b432986510d16 0x11cc23a88b70776)))) (q (q (q (w 0x135445189df1566 0x49c50d859d0d72 0x47c227844708c6 0x14c4b088950eea) (w 0x151c2a284d509f2 0xec45f9411f8136 0x1dc3ec8e51170a 0x22dc5c184bb0cd6)) (q (w 0x11ec23c859d14fe 0x201c4518a1b0982 0x14c4b0889510ce 0xc441e809b1162) (w 0x10dc26a811f10b2 0x286404d85470a8a 0x14c4b0809b112a 0x1b1c02a83488063))) (q (q (w 0x47e029896080ab 0x47c0d288cd0815 0x14c433834905c2 0x49e3ec803101c6) (w 0xc342ce83cf1399 0x4f40a580870742 0x201c45181a50352 0x38c44a805310ce)) (q (w 0x1dd4020809b0fb2 0x26e0188103020e 0x49c04d83690f31 0x20f408f805310ce) (w 0x14c4b0880c8137 0x26c03b803101c6 0x1f643d685888137 0x46408480770f32))))) (q (q (q (q (w 0x219c01880e30136 0x2c037403180a6 0x1be2f1807080a7 0xb4a038c4ad183d) (w 0x1a455b409b83d6 0x49e0348dc8823f 0x69c096c3af0819 0x210c4c7882c82d7)) (q (w 0x214449f88ba835f 0x1e7a0ffc83b10ca 0xbb41a6421d966e 0xc9413e8830844f) (w 0x1b24520840f099a 0x8ce0dc88ed0d8e 0x7ba169c4f50b21 0xd42ea42e38716))) (q (q (w 0x18fc13d8258864b 0x182a12cc47913ea 0x146c1ac427b82c2 0xd221acc30516ca) (w 0xe861b586c70cfe 0x103c1f383770de1 0x1bda1d7cb81081a 0x10763f8843f1686)) (q (w 0xed2227c47d15ed 0x1b9a231c3b30092 0x25223ac4c9012a 0xf3c1d286e70486) (w 0x25620c84171366 0x252121c30d0de1 0x1e642e284c905ba 0x1e3c2ce8897035a)))) (q (q (q (w 0xe960478aaa812b 0x105e1cf85730275 0x2a463580671c29 0xe9469e8d11035a) (w 0x16fc4f043a58d1a 0x15442a689e2895b 0x2d7c26e813f0f82 0x19420644c1887e)) (q (w 0x3c04069406587d2 0x309c41e40d38f32 0x14f6485877c8a37 0x694043814b03e1) (w 0x20d428987f90352 0x17222aec7f70fc6 0x125e26584c3092e 0x2aba261c4cb15b5))) (q (q (w 0x210a2b0c1a7010e 0x3fa2c4c85d02a2 0x232c04380ff8646 0xc022eac7f711d2) (w 0x156c18045dd9b7e 0x17fe3fb83b1105e 0xf441e982230e55 0xf4673b8d8b11e6)) (q (w 0xf4e0838035145d 0x1f1a167c2cf0749 0x6dc3ee43a59da2 0x12a43c346118f3a) (w 0x2af2254c3cf07de 0x2772317c91b12ea 0x18e6034805f06de 0x34943c68a0d0eb5)))))))) (q (q (q (q (q (q (q (w 0x2c9c071899108c2 0x13d434b805505c2 0x6b4795405580be 0x199c02a4461836e) (w 0x11d46ae405580d2 0x1a6c309805518ce 0xb5c55e86c913da 0x18e423083cf1922)) (q (w 0x3bfc308891b06de 0x156034805f036e 0x3bc21b7cac31619 0x2ac44c744619e22) (w 0x3254230447585d6 0x15477f84619e62 0x1e6202ac1ad036e 0x18461fa841b8836))) (q (q (w 0x18e602a8eff072a 0x191e1e785590f0d 0x15477f86390d65 0x2f0231cceff1e62) (w 0x1042328c06912c6 0x1e3c16b8a770c8e 0x191c3088d448c8f 0x19440d685210efa)) (q (w 0x184602a8eff0c72 0xcce19983270d2d 0xccc0cb84d51035 0x4f46c143318662) (w 0x1354276877b0b06 0x28d441486968667 0xcc43348333164e 0x152c2e1848b0f2e)))) (q (q (q (w 0x1df40d68023012a 0x184477f863900d2 0x154290878f0b3a 0xfbc1108786812b) (w 0x25677f8055012a 0x1e4462080f51a7d 0x8860a8879d0efe 0xcc62168a830f31)) (q (w 0x3bfc3be84a90835 0x882199c06900be 0x1a402f877d0b3a 0x18e404a833306c2) (w 0xcc402a85210f1e 0x1bc202ac0551dfe 0x944342830d0bce 0x2560e882eb0496))) (q (q (w 0x19c0c9832b1261 0x3ba40d5422187ea 0x14c0f242a5854a 0x167444a41e5820e) (w 0x129434685750b8a 0x152c2b685010992 0x37449e818d10aa 0x79409981810272)) (q (w 0x19d401c83991296 0x6060d6805505ae 0x1d7403a88fb02dd 0x82405180ab063e) (w 0x14406e812b023a 0x2e8c02b816f8822 0x3be4039819902e2 0x167479984110726))))) (q (q (q (q (w 0x165c0c081ad00aa 0x674097884480af 0x1dd20f2c07303ce 0x37409580ad0d1a) (w 0x7d409a432b833a 0x1d4049817f0a02 0x10440f2875d0656 0x42049c16102ba)) (q (w 0x1dc61c87750cc6 0x17bc14681ef0566 0x17c677875d181e 0x4f402a839300d2) (w 0x79a0bfc16102ba 0x584049817f145a 0x15c2cb818102ba 0x24e02a81ad0822))) (q (q (w 0x2ac04886670ee9 0x1d7421a854708be 0x4bc09580d7023a 0x1d4039806701ba) (w 0x104404981990c1e 0x24e2cb81ad00aa 0xd841ce89dd1995 0xbac5b78686823b)) (q (w 0x5fe26a8c0b124a 0x4740bf81770b21 0x33bc60781ef0b7e 0x24c1e783f507ee) (w 0x1a402f859700ae 0x332a02bc18100aa 0x33bc0f78a69103a 0x1541e783f507ee)))) (q (q (q (w 0x24e02b818100d2 0xd24343854b1649 0x303c175869d0d8e 0x17c6778ccb03de) (w 0xe741b0818100d2 0x6b404984110726 0x15c40f2411d80aa 0x79c01a84210412)) (q (w 0x4ac47d80ac82ef 0x5840cc81930ae2 0x474039817700a6 0x6b4049841100aa) (w 0x1f4c2b68c56823b 0x24c08e810301ae 0x1512049c1ad00aa 0x37fc34980cd0262))) (q (q (w 0x35c007807302e2 0x1c2066c00b0206 0x47602885450a32 0x1404098854317f1) (w 0x33ba08ec051023a 0x5bc586846f1d0e 0x4bc2a2850300e2 0x24141ce811d01ba)) (q (w 0x1a42088393019a 0x12c40f38eb880e3 0x334038810700a6 0x6b402a84110726) (w 0x21e2038c0930302 0x303c0a88aa702a2 0x324436b8f3315c6 0x1c41e783f507ee)))))) (q (q (q (q (q (w 0x60403480570126 0x15e42138afe80af 0x822038ccef0bde 0x98c0ec80350bfa) (w 0x792049c3ef084e 0x79c01a82090046 0xfbc30688fd0126 0x1cc306866102ee)) (q (w 0x32741f7839300e2 0x6b402a805711fa 0x15e41e240578302 0x28aa038c2d10e8e) (w 0x57c1104093820e 0xe4c06d809303d2 0x15c0c081ad00e2 0x255c007407180aa))) (q (q (w 0x15c168818100e2 0xcec358802280e3 0x1f4c5d181930196 0x4dc01d809d0ade) (w 0x27606d81031296 0x8c18986b10675 0x64c0ce856f02c2 0x7a40298067026e)) (q (w 0xe4c06d8093013a 0x15403888e500d2 0x2392038c057035a 0x15e02b807107ea) (w 0x1c643d81b31821 0x1540d6867516da 0x2b0c3ec409d80ae 0xe940a387cf03de)))) (q (q (q (w 0x3b941d283e10f3e 0xe641ce80710fba 0x1e7c02a8069035a 0x40c2f640cd80ae) (w 0x1a6c34b8ae30196 0x51c3e786e509ea 0x6b44e540cb879e 0x34341fd40cd819a)) (q (w 0x33604e8057019a 0x33408ec1b30f71 0xe64773812b80ae 0x4be02b805500e2) (w 0x1ec4175876d197d 0x17c0d983a50f42 0x3343318c3300d2 0x274097805707da))) (q (q (w 0xe643f740cd8256 0x2b242558070825f 0x20041b74131835a 0x2d34118868d1626) (w 0xb7406681ad1dce 0xa5c02a812b0262 0x4c41fd8057013a 0x15c02a809d0256)) (q (w 0x33602a8cc1013b 0x1f742d783e10195 0x1a408e879f0f8e 0xe4c19b892500aa) (w 0x15c0668055013a 0x15404e8393082a 0x2741c98c3b035a 0x182a02ac055035a))))) (q (q (q (q (w 0x13e404f4057890a 0x7740ed8b0c813b 0x32e2ec8996813f 0x18ec68883250a01) (w 0x2d0458d8055035a 0x15c42b68d10819b 0x15469e8b1b019a 0x34f42108570819b)) (q (w 0x22095c0551a22 0x198c16d87730706 0xac0838beb12c2 0x162c25b8293005a) (w 0x1dc0b180cd15a6 0x29403e82b5011e 0x140403a80ad0256 0x344401a81ad1a7a))) (q (q (w 0x19dc31940cd80aa 0x2b4c2c584b7019a 0x294056856f0256 0x6b469e850100ea) (w 0x33602a8d11006a 0xb6c098c05512c1 0x66406d828f0012 0x1d405680cd11c6)) (q (w 0x34f409581ad0a02 0x33602a8d11006a 0x10d4004844912d1 0x292095c07500e6) (w 0x3740958137908a 0x3341e981350272 0x344469e8107006a 0x4da066c055035a)))) (q (q (q (w 0x15468881ad006a 0x51e02a8d10826f 0x4e409a80dd0255 0x51c083803507a6) (w 0x15469e81ad026e 0x24c04c819c8257 0xb6c00480db0706 0x2b42b7810705aa)) (q (w 0x140403a81ad006a 0x24e02a812b1a7a 0x14019818f02e1 0x29404780ad05be) (w 0xce69e8075035a 0x197a04cc07d1ca1 0x19a424884b70526 0xcc02f80991b4e))) (q (q (w 0x2b4c2fe84ff0126 0xad40668007000a 0x2940478077015a 0x140403a81ad006a) (w 0x344409580551a7a 0xd4688403380aa 0x1a344b0408f80aa 0x41c09a80dd0127)) (q (w 0xcc69e8d11011e 0x256a047c1ad00aa 0x15a404940998cd2 0x1540198d11011e) (w 0x13dc0ae858e8067 0x23c6278e14811f 0x23e02a8d3d0066 0x394447580991b4d))))))) (q (q (w 0x2b403b807d056a 0x6b434682cf014a 0x34f40198e1500ce 0x258402a8d110076) (w 0x8da066c055175e 0x34223839105aa 0x2c542a3813911f6 0x33402f81090706)) (w 0x16cc28085b1035a 0x23c68885710076 0x15469e80331c2a 0x19b)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1053922586415644778),(10,16617134960305701081391665401383010314),(16,1121499123901980838),(17,121510666362994),(19,986406528108871734),(23,126456119214201),(24,131955825270898),(25,14429511713),(27,14362787926),(30,1017933376915390550),(31,8117432186374928293921),(39,869297543829495962),(40,544759510679549847462585991314),(41,106113409409163),(42,14429986849),(43,8080597252170094690443),(46,846779546564911218),(47,12214255649),(50,3689641567411534798874),(52,1581239),(53,75263638950656313262194827),(54,70730241089731879131857010),(55,472926894779105337),(56,810742502202245153),(59,1425454),(60,16107921555),(61,53199082463666751589662856),(68,1751926095852224527),(70,7453272829182474403979),(71,990912328974811169),(73,116562259869729),(74,19109640261642872821061423401869131782),(75,132503701987442),(76,127006478778401),(77,9150670542433102078125),(78,1098996516981465202),(79,9150395788766475239538),(80,2454431560583041301545740577177634),(83,15503638582),(87,64986330538815023928729714),(88,59379802447931),(95,517972787932651562),(101,9150639029330808291442),(102,8080642289267826114593),(103,131956093706387),(104,264949393471234821048244518918),(105,8855473066865884586039),(106,1121496924475826326),(108,64987621918987124745617555),(111,119309226369078),(112,1103506163989913714),(117,972895731106128019),(118,1837526379173314600),(127,212942008510136900825406062598),(136,9187455941986816770182),(139,292766415130451997),(140,131953946189999),(142,131951864586271),(143,7121285479051029528691),(144,8486497689285307326664),(147,7748470281104083853401),(148,70730204047590304023756826),(150,19647221500737044600807438),(151,12953395353),(152,16107888673),(159,50033617788947),(162,8043464980325101428760),(163,14429650977),(170,143611321533501596293037899782),(178,1787947744971800582),(180,102265051635847),(181,19647221500737044600840206),(182,544751652587908354480348020884),(186,396364598112149526),(188,70729097265501268822294642),(189,842273747042017394),(190,1080992561147732067),(193,1925166),(195,1080990366620311591),(196,7674696811760306995336),(199,864795044787683505),(205,145657469609199642671983077534381105168402),(215,58035302350015978734583834),(216,9150449853955188408377),(218,123616354697173141394153506),(221,14362001441),(222,8855473083362115518486),(223,13060808273374600577066),(229,70730203750352729691340850),(230,66526628208672),(235,720652915320692785),(236,94018043199622),(237,98416089710726),(238,124804368777350),(241,14905419600110310195234),(246,1823976541990764550),(247,8338914727845095194738),(248,1841990940500246534),(249,869297544232173725),(251,194621209362531),(255,74962034757126900153139232),(261,10847144907794660253702),(262,10847144912192706764806),(263,128657491894475),(265,9187518983037898793074),(266,100617059360889),(267,19647221536770239666315286),(269,8080538681735304495137),(270,85767275937822),(271,1035927981531652239),(275,517944196267687955),(278,2028461336663004930983957629059078),(281,299612320362481005447891664927),(282,842273745968218226),(284,963872585039945786),(286,1080983769818849307),(289,247603725516224686323537100806),(290,792711609139134497),(300,264948790447220592726694248454),(301,10994736874783114616842),(302,10994736881380184383498),(304,616567892599378012461369319538),(307,963856092365529116),(311,70730241085226080816947315),(312,1053937981860438154),(313,292766964819165209),(316,247607654672743911656362598414),(317,986399382491603083),(319,1433630),(322,6751801097391215730714),(323,7121285482350571135129),(325,6862706757209615163430),(328,123615874942204640172818442),(330,163352651960979809514113675835368307736610),(332,1080949682677186648),(333,1824012830304206920),(338,56219293610941029929926678),(343,1117012564556120094),(344,8043600154838469697559),(351,1837523629521952844),(352,98967926202507),(353,544999333566095415),(355,517973337956999210),(356,121504155983932),(357,7564011833272860614804),(358,517946396431958042),(361,990912328974418034),(362,8892267487368991449224),(369,8338914727844826472562),(376,11289668611578937106450),(377,11289920813158069854226),(378,11289920815357093109778),(380,103907808657450),(381,7969862735735947444372),(383,102816485367922),(384,1747451636638908488),(385,1837523629186318408),(386,102816619585650),(387,1769969634775760968),(388,102816350888050),(389,282281462117727544507394940950),(390,1751918947952836614),(391,819754100241612915),(392,8117274542246364086411),(397,36272091640008663909163026),(399,869296444452053131),(401,1769933346462318598),(406,8154429269961918849171),(407,981870486713802783),(410,15089796978749791723538),(412,544750443698991235197847158899),(423,2312442299146564760276648040136722),(424,8634112118189757710366),(425,869290946961055897),(426,1121499123834839212),(427,1035948325248606362),(428,846779546632380530),(442,292759817054060569),(445,2332724718724998253256490438705158),(446,614054529363309102598229131288),(448,8486484121852985401366),(449,55315034689386229911437448),(450,1080992568060043351),(451,102158438020456770957393938),(452,481935193411117087),(453,1017931725836279922),(455,1121499123834757255),(464,36574249190841887035416598),(465,463924643528056905),(467,869290946692645017),(471,117270269065080567744446496),(472,14351814606019314769930),(476,247607655078608317771707318303),(477,297140067799297413374777327688),(481,39216931939441972540383522010923368584),(488,2454419169696930729616489429876768),(492,517946396297633818),(497,164713947582120949846141235124074658938912),(508,36272091640008665385730100),(510,2332739578841431260239334627098655),(523,75263159303789047847223432),(526,19109741743016439309604697009566171151),(527,9186892928805704785952),(529,126458670014677),(531,58337607614447471222325363),(536,7932937721842857205875),(537,9187523502030688821363),(538,14228750536),(544,517972787127312415),(546,8670956121169920614514),(551,58830449238027),(553,544999333499256905),(558,102158438020457321854566470),(560,1121502420826038302),(561,32989308665867),(564,9150449851747977658398),(566,9187564034427402395801),(567,981886983751221391),(568,119852136398878),(570,58336574272455841167917078),(575,517973887108489266),(576,12175328519691929477130),(582,66527366406166),(583,1053962723422060682),(587,5167644686),(591,1116998272919207993),(593,85214298890262),(597,1085473624411078809),(598,4243161013453393764378),(599,2312410116030310727779912348074015),(601,69521204589650608743833750),(602,9187460449436949430387),(608,284757342565251230067086057478),(609,630816),(616,986406530055766216),(619,58829979705429),(620,8080642278820318175346),(621,284758551601791844287768707086),(626,12470404365078758055954),(627,12470512451469814947858),(628,1121502421831860254),(630,118211795902578),(632,120410819158130),(633,14942272545964605792262),(634,120410953375858),(637,120410684416114),(638,69521278381151396816289907),(640,119311441690777),(642,36574212369422328770519078),(648,15089702383366206349318),(649,1837523629655719961),(650,120410617782426),(653,1080966177365057587),(654,7933045819780329840787),(655,1121528811319795827),(658,255045873156951779398740230154),(659,9187564043225978830963),(660,136903762043084),(661,73752592536779443454320793),(665,6752210968943274762301),(670,9187523502030754922520),(671,117659959230487),(679,20106906160966786723153420287257755654),(684,513460389326315551),(686,6715024700085329190937),(688,2332724720236450657644666895458330),(690,297135835857889432578000748568),(691,1121522765482598514),(696,121510733349021),(697,136903761952921),(699,282280555386464868729455443986),(700,98968060395688),(701,819754099772031030),(702,463918595878346783),(708,8043645209524696244251),(710,1053963273782313099),(717,6107627597),(719,1053892896446726170),(721,7181254691),(722,1080982120351064202),(724,1837523629790265373),(726,8043618171432110120982),(730,995415378846384278),(731,8117288054694178029595),(732,986407080079573106),(736,1022419930287661190),(744,194620672491619),(745,194621209395299),(746,1845912217452707334802205072097298),(747,9150666030035837542488),(748,15705358563),(749,8117432186925086769185),(750,117270269065095413030780960),(751,299613227610234533879222730786),(756,7121253958802984001682),(757,4021867635813772754988),(758,986406526230118514),(759,98967590625448),(761,8486186851839771033647),(767,20106601902535277141803227785355059223),(769,14315213889785322340390),(770,106115221528729),(773,986399382491603098),(780,1621353597059530792),(781,1621361843598065704),(782,1053962721878720659),(783,7969898749689559433364),(785,136352327729185),(788,8080637785668265795699),(789,70730646814484620961644594),(790,1117024664621465800),(791,74959009171304197057134617),(792,69823546729544850863652978),(797,990912328974811250),(801,222657816272968),(804,16616587303057544092882480982233595910),(805,13282407900186258718760),(807,224307083714632),(808,1116998822071083160),(812,32947139636544433371283490),(814,9187451376808766169120),(815,131957302050988),(816,56826413324833400894414988),(824,3732409073848838952774638649884808),(825,819738705199775883),(826,106115489931417),(829,950359589014364275),(830,123614694350583922761637902),(832,97863179329587),(838,16174973137),(839,1837523629521862681),(840,1892398),(841,547222696003848361992449523848),(843,134154512908402),(844,124258908258418),(852,9187577558973267247304),(853,136905641074802),(854,986400482137440410),(855,1010191112391569780621380780042),(858,14942074387581001416719),(859,136355885252788),(862,8043744285425212391538),(863,1035948325248360595),(864,9187523502580646174871),(869,8080619772908620996630),(870,14351832620417824284678),(873,19442048741961762173820298255419981834),(877,8043622688235273388188),(884,222846737750257574251306500102),(885,14362820694),(886,35062759928978418401157192),(887,34456525915544701768908806),(888,14315123789751604543522),(889,2312442300355490579888528234397714),(890,123615874942204640172941326),(891,222846737750271085600548470799),(892,15089887040847405711394),(893,1747451637243011144),(894,299616854572264415588386160680),(895,1116998272918429726),(897,824242854582894622),(899,3318043),(900,3350811),(901,3318049),(902,14499591230488700059682),(903,30225506907821285801525282),(904,2028401910403959339192973311229966),(905,4239479217460481894408915371786376),(906,3186983),(907,75264487744112170787610739),(908,3186987),(910,6241755206),(911,224307083673632),(912,3350823),(913,118761685434439),(917,30225064172451068622733346),(918,16624574905800796888358939),(919,3186995),(922,3350835),(923,1010189298412454462578980282397),(924,1053962721878532243),(926,128108541304966),(927,8080516178031825715357),(928,15435751459),(929,3318099),(930,136123747942612255256235573757687325990918),(932,143617366974359995321851920390),(933,30226576909058350736801826),(934,66528171884636),(937,3187027),(939,80273610948638),(941,1053963273782337650),(942,869296444452053127),(949,105563317559360),(950,264949393729525270725957795871),(951,757653760568586289539243728934),(953,70730646787499302584705038),(954,131951194357894),(955,1049401942277414950),(956,1116972981198831736),(960,136128400828893854692802060166774313271302),(961,75264155662188648540119154),(965,8634058096982918389790),(966,126454038577185),(969,64987289796530653948436616),(973,409868250168680467),(978,1117024661869609017),(982,16106512399),(983,2398324453952643661847),(985,106114953125942),(989,9150580471538992431218),(1005,1017933926738837618),(1007,66526561099808),(1008,1121528812863414441),(1010,284758249259498832056902074400),(1012,8634062631376791371932),(1014,74962256289190363632361504),(1016,517970588104056854),(1019,50029926801419),(1020,15089589791725851959306),(1021,6714907603197489315871),(1022,262473513392673069347169959946),(1024,102266997989527),(1026,126455515504777),(1028,963133975028233171429191049239),(1029,116004315774998),(1033,75264634746043277766811655),(1034,63228495716405),(1035,6913040454),(1036,8080367507011749019670),(1038,66528171753532),(1039,136902151102617),(1040,65894353240215193989414934),(1041,544992186337779753),(1042,391843406298734606),(1043,16644431992),(1047,247615514166346961439781281815),(1048,31738066224962816346259490),(1051,16949401416715341221958710562371256330),(1055,842266599142613106),(1059,1117010367815032890),(1062,247614305093047990154204168202),(1069,2028471242300489109506482273075206),(1072,1053962165746810910),(1076,1035946121862733938),(1078,544759209186050283942687490201),(1079,2312442302471405948153603488563232),(1081,463901001410535455),(1083,16107405345),(1084,4243165518150721036314),(1086,9187464955233519591538),(1087,119861129666661),(1092,788225052746457119),(1093,864791192133902366),(1095,145657469710611690690499720103245050535954),(1108,32947139636544433706827810),(1110,1080911743016099872),(1113,69521278376613707965841523),(1116,3691274262),(1120,810742502201352207),(1122,4464526447035571208224),(1123,136355885293748),(1125,409860003831472150),(1127,259998238514953939953316651042),(1130,8486484160886587252763),(1131,55310754594347282367504410),(1134,9150404751430206619678),(1135,463901001410535466),(1139,544971292999606303),(1140,409860003831472142),(1141,481917598943272974),(1142,66526292607008),(1143,842271545871089778),(1144,282280554095039643588122443794),(1145,544971292731129894),(1146,35738087784496),(1147,136355885252793),(1148,66527701721141),(1151,1049459124130234482),(1152,1121502422638174368),(1153,30238650343438),(1155,35738087784480),(1156,6107537440),(1157,1121523864993988761),(1158,2066283061176164335631),(1159,6752269527285920596103),(1160,2176963522319282823190),(1162,707150362641645626),(1163,106114750734351),(1164,986407080079966322),(1166,63778855542829),(1168,1117010367546597430),(1170,1121530462063755417),(1171,9187451427393482580082),(1172,2434136759790973803798492227059736),(1173,4243233072144527474714),(1177,119859653066785),(1178,824241204979908742),(1179,56825417187133271686398026),(1181,1819518574713471015),(1182,121508719665298),(1183,544971292999606304),(1184,74961444001882850747408416),(1185,1080969474154561568),(1187,6936818044912748806259),(1188,1053905541636317214),(1189,7932928700348475007112),(1191,8634062633022300176498),(1193,118211795427475),(1194,1035930179346415643),(1197,128655746220065),(1198,986406529451376754),(1199,481918149437284378),(1200,16107700257),(1202,792727553399939208),(1203,8486484158686758821927),(1205,16443220059),(1206,102816753819802),(1207,9150666053128802951218),(1210,136347294523422),(1211,481917598876090382),(1212,64987511238522682488291475),(1213,66528171671602),(1214,364832803650789402),(1216,9150639005139001606187),(1217,1121523865061326963),(1218,463901001343385614),(1219,463924642386993199),(1220,7785512989),(1222,990912328639144083),(1223,517946946456313882),(1225,1017933926604423282),(1226,539769060099315557196938428422),(1227,1117016966630621298),(1229,8080637785666051260531),(1231,8670811988389457387634),(1232,62871485216827957417459852),(1233,1035927975759634514),(1234,544998782669357081),(1235,8634112159971199967296),(1236,3357573164031870754841),(1237,1121528811319795872),(1238,1053928080886423634),(1240,106115221422129),(1241,106115020226720),(1242,8633923006042299809964),(1244,842273746773524594),(1246,256731570193645609),(1247,8043753311868605218931),(1249,124259646742642),(1251,842273747041992818),(1252,869297544030929050),(1253,106115221528736),(1254,117269494265800675729621024),(1257,136905573990569),(1258,118211594494102),(1260,106115422871709),(1261,9150602992287317287026),(1262,66528171720760),(1263,6107578442),(1265,247615514018863101733507317766),(1267,35737886261277),(1268,2150183024130998385228195511517224),(1271,2028466291749516060052333485178886),(1272,58829979246621),(1273,13318999609771288756258),(1275,4464526432741584273439),(1276,265729972281516054),(1277,66526628208720),(1278,25840670990362),(1282,7896026202250874249246),(1285,396364600662482975),(1287,391843406298734618),(1288,990912325082046578),(1289,569508639874179046496250413171),(1290,8120770592),(1291,1116976274834137118),(1293,6107627552),(1295,1035925232752582790),(1297,56630755123222),(1298,5905842205),(1299,100616656593031),(1300,869297544769020057),(1302,53199119357155449502810247),(1304,103366643605651),(1305,17044175241223),(1306,1035946675981140168),(1307,1121523313761656947),(1309,118761685926023),(1311,1121530462130856089),(1312,35738154893343),(1313,1017933926738862194),(1314,8486331036855090659496),(1315,128100017651782),(1316,35738087735338),(1318,56630755123282),(1319,14160715850),(1321,960678044181140015910979174434),(1322,8043645190834743615543),(1323,1121520564311597170),(1324,9187577559522083528914),(1325,8043618185727237677083),(1326,414381199000559647),(1327,1040449725516931207),(1331,25840603840534),(1332,136902151110809),(1333,108807751447820059793752134),(1334,6863013045421294633075),(1335,9187514494833447813320),(1336,1121530461929537689),(1337,6641625096038660710431),(1338,986403780672577675),(1340,391843957598208031),(1343,6107562016),(1344,869297544366366874),(1345,132504104689821),(1347,35737819283481),(1349,47833453879321),(1351,1053958323832209555),(1352,1121520564580032626),(1355,132504104468541),(1357,15089887047995372142626),(1361,1121520566325100658),(1364,544992183451983894),(1369,58830046847058),(1370,986394433817034909),(1375,6899902034917157068915),(1378,1121528812863561843),(1379,698088180959928345),(1380,1085473625619144864),(1382,134705007009907),(1383,50033282244637),(1387,282280555275775397087943393298),(1388,1117020815256895700),(1391,851280397144834163),(1392,6899902032168378056819),(1393,851282596369686674),(1395,7869822533871926741820353624195106),(1396,846779544618819698),(1397,972895730301067417),(1398,136902151053472),(1399,463903200903553035),(1401,8120926281),(1404,48384350699527),(1407,1117016964818419826),(1408,391845606865551379),(1409,1378133375638200343),(1412,58830449418317),(1414,1117016964482875506),(1415,56631425966121),(1416,132504104665248),(1417,968391028141899890),(1418,7969817691493806317718),(1419,3947895998188907528239),(1420,8486367065094702358570),(1422,35738087718944),(1423,481917599077490714),(1424,8634112156672665083962),(1425,1058452027854921882),(1426,118761684885527),(1428,1892382),(1429,120960977158219),(1430,70730241085215083955568755),(1431,842274297670320242),(1433,8634112154473641828406),(1434,3948067134974747607087),(1435,5368971293),(1436,517963990832963606),(1437,1099002568590942322),(1438,517963990832963654),(1439,1121446889112690720),(1441,517961790601289747),(1443,1837534625711849512),(1446,1121502421899804825),(1447,1017933924591100018),(1448,14563377184),(1450,3948067150367910387726),(1451,15503392792),(1452,1121523865061171353),(1453,14905446625006609326090),(1454,1121515066619011186),(1455,517970588104065111),(1456,131949516464243),(1457,869297544567668850),(1460,9150620994039631102016),(1461,869297544567799922),(1462,106115489964192),(1465,66526561099856),(1466,1121496923670519943),(1468,4243161012353009934367),(1469,247723820176367641),(1471,35737886433312),(1472,66524815990816),(1473,50581897388064),(1474,117269494144196338226946082),(1476,1012665177679206340555211800601),(1477,292766414929133593),(1478,122105197422654854925770786),(1479,102816485294234),(1482,74962034734607802572284018),(1483,1035913683047817277),(1485,869298094323531929),(1486,986406527370879090),(1487,986406529921523826),(1492,990912327095312498),(1495,105565598990369),(1496,6751801091344908419103),(1497,522480785270726711),(1498,1121523865061097589),(1499,69521277867660214989611040),(1503,116006597845042),(1504,106115221528733),(1505,1035946125889290374),(1506,2454453842597238586166346861051922),(1507,968374537346556018),(1509,7785363769252576936051),(1510,1116972981198831730),(1511,1053937981793214605),(1515,517946396499173414),(1516,29922832695026112912244742),(1517,1085473625619234989),(1519,34758831188952601950822447),(1521,7969961796231957798986),(1523,6936818045460960821362),(1524,32439284441130),(1526,56630687957006),(1527,9150638968851158327395),(1528,131956025786400),(1529,25840670990358),(1530,981890277789138976),(1531,396364601467789343),(1533,43985163116575),(1536,131953878859803),(1537,56630687907854),(1538,1080990360245190670),(1539,105557411618831),(1540,1121515067424546930),(1541,134704335847539),(1544,98967590600734),(1545,1121523862913581171),(1546,864790096045736000),(1547,70730646467703047849369630),(1548,986399381686542483),(1549,1035945574924869696),(1550,579425458483194323611368767535),(1552,579425458704555253046377447483),(1553,7932775542222855282762),(1554,579425458704555252495883436079),(1557,224308023312483),(1558,1053939631262097546),(1559,58829979648070),(1560,58829979648014),(1561,128653330300961),(1562,6107578394),(1563,14631010397),(1564,4243233054552609906714),(1566,247615514129579596624601300998),(1567,6789163015433339715732),(1570,7969961829223346929810),(1574,1085497266528452713),(1577,132503232192542),(1581,58830046847002),(1583,990912328639144093),(1585,1035937327380496551),(1586,486447590205251631),(1587,14630494238),(1590,126449676247070),(1592,517972787932479526),(1595,136349643120727),(1596,136353804386393),(1602,1049465171511795922),(1605,986394433816969373),(1606,106115221545120),(1609,1085473625149415454),(1611,1121514518809747640),(1612,115459191160925),(1614,1121502422637977753),(1617,2312442300355490579888528234397719),(1618,106114751733806),(1619,2312442301262406305528384630046738),(1622,5906112541),(1626,517972787999858726),(1628,468430991934283823),(1629,224308023345251),(1631,1974318),(1635,8892253978219376779400),(1639,7932775542222855159840),(1640,16106659873),(1641,12953460782),(1643,136355549724761),(1644,968375087236792473),(1646,869295894897696928),(1650,4243233078744281964594),(1651,1000285777286424601998200684576),(1655,124806650757288),(1663,1116992770998689846),(1667,990912328102273181),(1668,869297544769044510),(1669,515037464498629473723766390814),(1670,106115557187614),(1672,12886147105),(1673,1058466323049701515),(1687,968374535332282392),(1688,120410617364555),(1694,12886179873),(1695,517946396499173398),(1698,810742502202212376),(1699,1053941280395296874),(1704,963870386016215063),(1709,69518842685763405895426071),(1711,1035926881885814886),(1712,9150620988537844391975),(1714,40686628233247),(1716,463918595341410335),(1717,391843957598109727),(1719,869298093987987513),(1724,7785373756),(1727,1121523315305357481),(1733,544971292731113504),(1734,106115489980576),(1743,842258351797813276),(1744,6789108968389319221384),(1747,126456722931745),(1748,123617129618052973334986786),(1755,481918149437308975),(1760,12470512453119216607250),(1763,18136064266755552825303066),(1769,106114684551225),(1770,106115020071065),(1771,106115489980573),(1772,792729753094307879),(1773,7121235932301658308630),(1776,2028401909799496433888709266702370),(1779,247715573771911175),(1782,13282196221657587449894),(1784,544965794837422121),(1786,106114684526649),(1795,8892267487368991449230),(1796,8117414155484147163276),(1797,15053083652733704405030),(1798,2434144198313054525625848377425954),(1802,864771402066083873),(1804,9150404801458388541468),(1805,136354072559709),(1808,66526292213789),(1810,391843407305375775),(1812,85215305531423),(1813,9187527987488173162550),(1814,7932514332890752081946),(1816,463924643527843887),(1819,95659659354138),(1822,517963990765395997),(1823,95659659354134),(1825,9187577548526832779416),(1826,7896026202245907611679),(1827,100059182391311),(1830,3394610784961363705887),(1832,463901001410535438),(1836,4243233078744013266991),(1839,7181393946),(1841,131951864848445),(1842,1080983767805583387),(1843,3154403342),(1846,265729972281516046),(1849,8121000024),(1851,544971293066715168),(1853,8043744286519219970071),(1855,7718191139),(1856,50032946708506),(1857,846779545893945483),(1861,66528171712568),(1863,85214298890254),(1866,963870385950048399),(1867,66196547657538609962229900),(1869,409875398806208543),(1872,65288783476248604570755222),(1873,7674566196924746129544),(1880,851283145185796126),(1886,72538648572195291275821096),(1888,128657491050589),(1897,4243233079294842822703),(1898,106115221364797),(1905,1080992565912002603),(1906,106115422855328),(1907,132504104665241),(1908,102258474082319),(1910,32437673631766),(1916,981883686357368922),(1919,10470228001),(1920,131956831084615),(1921,9150566947541339070491),(1925,16107405405),(1928,136902151053469),(1929,106115221553309),(1932,83016282275871),(1933,1117024659184517152),(1938,864726315981602838),(1945,8043649714780571410522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570493 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35c2b885010c3d 0x23c2d980cd0206 0x23e02a8d3d1a22 0xc440cc80db031d) (w 0x24c05240cd80ce 0x121474b84350076 0x34440d6806700b6 0x1e4a049c0551a7a)) (q (w 0x4ae2d985710076 0x4ac0cb832902d9 0x385406b84f712f2 0x344401981ad0126) (w 0x23c10d80551a7a 0x23e01980551a7a 0x24e26281d70555 0x4ae4c784031a7d))) (q (q (w 0x24cc2648c2f0131 0xcc2268437011e 0x4c204cc05508be 0x15468885690d1a) (w 0x4d627685408263 0x38c28c85b70255 0x4d40d685470a82 0x2bac02f868d01ba)) (q (w 0x15469e80671a22 0x2ebc0198e1512c2 0x4d604c80550262 0x4c409a81030a8d) (w 0x26602a8d110132 0x15404c868d10cd 0x2c09080508263 0x1540478d3d035a)))) (q (q (q (w 0x3854277851c826b 0x2bac0d783cf026a 0x23c2c48033089a 0x15a4217842b0f92) (w 0x15469e8d1101ba 0x157c51989e2826b 0x171431180e309c6 0x149c2da8a5d0b0a)) (q (w 0x4de02a89330b2e 0x13542a28109035d 0x1f245d78d1114ba 0x1441e7859d00aa) (w 0x23c2c48933035a 0x4dc02a8d3d0f92 0x162442f87eb175e 0x254c02a87c9011e))) (q (q (w 0x15a4283842f026a 0x15469e8d1101ba 0x1444b5852a826b 0x4d401184ed12a6) (w 0x10bc2b480dd09a6 0x24cc04c81310856 0x1540d68d111a7a 0x313204cc4c9011e)) (q (w 0x198c4b041318ca6 0x35e209bc055026b 0x173c05f86850756 0x154311869d12b6) (w 0x23c4998da7026e 0xc0a09bc055175e 0x40c434415d8df2 0x12dc32d896082db))))) (q (q (q (q (w 0xad4204416f890e 0x4f4017886d0dfe 0x24dc2c387c9079e 0x5bc4ad84790712) (w 0x188c01981ad0a02 0x3320b7c05500ce 0x119405680a508de 0x5bc066c547089a)) (q (w 0x2640d68bc309aa 0x23c4998baf0046 0x51c0b68e1500ce 0x15409b8d3d0066) (w 0x1f4728807682df 0x2b405282b50582 0x46e03380db0236 0x15449984d51869))) (q (q (w 0x5c40928a3482e3 0x4f423780a50076 0x42402f811b032a 0x369c70a806702de) (w 0x34f404c8033035a 0x5b4047802300aa 0x17a092c147026e 0x38c08483611a7e)) (q (w 0x1e4c39e88b30db2 0x108c214803b137e 0x34f401980230242 0x1540d68d110ade) (w 0x12d4642890a8243 0x42402f8d3f06c2 0x15bc01988b301c6 0x2f0c30f84fc826f)))) (q (q (q (w 0x4dc08180d712a6 0x34442b78d3d0066 0x49402a8baf00aa 0x11bc0544137811e) (w 0x19c0288311031e 0x42408d805e80a3 0x19c02880cd035a 0x4dc5ae816d1c2a)) (q (w 0x34f404780330242 0x34442b78da7175e 0x49402a81ad0132 0x23e332896080a3) (w 0x3a8a028c05500a2 0x385401d8b9f00b6 0x257428a832d0ae2 0x6b40b184f505a6))) (q (q (w 0x15469e8d110066 0x8c0cc409980a2 0x6b40af8067019b 0x35c057411b80a2) (w 0xcc70a88ef02b6 0x15469e8d1100a2 0x57c13683cc815f 0x1540288d3d015e)) (q (w 0x101c07781c08243 0xd1c1a681650e16 0x97422187250e4e 0x2614049827703a2) (w 0x1f46d382031ca2 0x234031866900ee 0x5cc6888115035a 0x18d469e80670082)))))) (q (q (q (q (q (w 0x117c5278540824b 0x16c2808435014a 0xb840928473090e 0xfc400680390242) (w 0xea40d6811b07e6 0x19c04c89331a22 0x57c4cf805f04da 0x14402a8d3d015e)) (q (w 0x374011803e8237 0x14404c8d110236 0x46e02a8d3d015e 0x39441e184471b4d) (w 0xad411f8501086a 0x17c0d680ad096e 0x1f4046807702f6 0x3401c803f01ba))) (q (q (w 0x8c2ed83f307e2 0x19c0af809900c6 0x34440288d3d015e 0x1324618408d80aa) (w 0x256c499865f011a 0x176c1f9807d0236 0x57c04c80630046 0x34f402880af00ce)) (q (w 0xb6c056406380aa 0x3401c80630d1a 0xfc1f983f101ba 0x34440d680230bb6) (w 0x19c028815f0132 0xfe02a8d3d015e 0x18e06d83f10325 0x2364b282db12c1)))) (q (q (q (w 0x18c131800d0072 0x34f4057815f00ce 0x6b402880551a22 0xe410780a48243) (w 0x341f980cc824b 0x48401f805b024a 0x57c033811b00c6 0x1440d68099015e)) (q (w 0xfe02a8d3d1a22 0x198470a815f1d05 0xcc0d6807307e6 0x15469e8d1100a2) (w 0x258416d8cc680b7 0x3401c81ad0a02 0x15469e8d1100b6 0x2c570803e8133))) (q (q (w 0x14402a8d3d02be 0xfc0848b14807f 0x154688805b001a 0x57c0318099035a) (w 0x6b40288d111a7a 0x3401c808d00aa 0x1440d6815f00c6 0x16c02a8d3d1a22)) (q (w 0x252c11d8692807f 0x18c0ca800f0072 0x38540ad810301ae 0x14401981ad007e) (w 0x16c02a8d3d1a22 0x3c17e80d8807f 0x35c30f8039086a 0x14043c9815b0206))))) (q (q (q (q (w 0xfc03380751c2a 0x6b46888d3d00b6 0xce028803300aa 0x2e0c266850f07f1) (w 0x286c6bc8879118a 0x3a041eb859d14fe 0x1e5c0db87d6807f 0x92c19f83b280a3)) (q (w 0x1c4404486f115ce 0x101c1b383630806 0x3684062871280ab 0x1a3445b405b81ae) (w 0x16c74a813301ba 0xcc03480a3015a 0x351c1cc82d70072 0x6b44ad83f707ea))) (q (q (w 0x1a5c59c889280b7 0x10d428b80638b22 0x2b8c74a818908ce 0xfbc03480330376) (w 0xfdc1fa8d4705ae 0x19e071854b12b6 0x19c06380c900c5 0x105c2a580e3118e)) (q (w 0x61403a813b0266 0xe402d8191031a 0xfd41fb8d470732 0x256c01981bb035a) (w 0x18e09e8a6680b7 0x6b420882dd116d 0x351a033c95b00b6 0x6b4033839316da)))) (q (q (q (w 0x1444ad805b0cea 0x18146a340519866 0x15bc1ce8b5d1afe 0xb8c0b3801080b7) (w 0x19e43e88ff03de 0x29743db8a2910a1 0x12742b28509159e 0x286c53f86e108ae)) (q (w 0x1f5c08a8051113e 0x176403388931d82 0x1ae4296806900b6 0x249434d856f16b2) (w 0x2c942c1405b873a 0x3b543724067834a 0x32743db869b0b5e 0x1eda046c39d124a))) (q (q (w 0x40c4fc801100a6 0x13542a28a3b01c6 0x23442882eb0d0e 0xe74492869b00b6) (w 0x1a441d80510ade 0x14c008405b8fae 0x462a28a3b0206 0x20ec42882eb177e)) (q (w 0x37c412d405380d2 0xec40f686f10e4e 0x263c1ec804507ba 0x50c07a80ef059a) (w 0x1161758eed1cda 0x214402280530f6d 0x20ec028889f1006 0x16c45d87d700d2))))))) (q (q (q (q (q (q (w 0x127414185ea808b 0x35e4370855f0ab6 0x3b0434e8a1b14fe 0x2efc1708ab51126) (w 0x16c45d80510022 0x156c3764011808a 0x2cdc2d7855f008b 0x14444f869d144a)) (q (w 0x16c45d80110f6e 0x5943a784808023 0x23633288b680a7 0xb7425589b31a8d) (w 0x172c264809b0392 0x14042a5805b00a2 0xb4a008c8b70022 0x3b043db81ef02c6))) (q (q (w 0x1442e38a250b2e 0x2662ec801100d2 0x1cb424b88090601 0x27f40458bf305c2) (w 0x1dc04b8203161a 0x14444f88030cce 0x443eb80691076 0x156c2af88af0bb2)) (q (w 0x16e02d88bb0132 0x224c760815100cd 0x152c02d885103de 0x1f5c03480510132) (w 0x23445b85d90022 0x16e40f80768023 0xafc29c84510b95 0x22da033c5ab0c9e)))) (q (q (q (w 0x1442e3408d9dce 0xe6416284108133 0x26c1a98d468137 0x65c06d8e3f038a) (w 0x4444280f900a2 0x7143eb80691076 0x26e2cb85af0f6e 0x221407c80511c7d)) (q (w 0xfd46a3839919ba 0x1a441d809b07ee 0x1edc0e280110fae 0x3e402884a30b5e) (w 0x1a441d8011110a 0x7c415f409b8fae 0x22ec1ce808c8147 0x4600888850aa6))) (q (q (w 0x46008809b0131 0x1442046c667116d 0x13d44ed4099810e 0x1445bd87d68137) (w 0x443cb80691076 0x692008c08d00ee 0x6c638408d8296 0x12c32240ad8032)) (q (w 0xbac1a640af8092 0x3262798b8c818b 0xcd2066c22b1379 0x1da06bc0f10a62) (w 0x173452340d984be 0x1fd4185889081bb 0x4861eb82728237 0x1a02092c13d0b3d))))) (q (q (q (q (w 0x80c718834d05c2 0x4de59c88988267 0x14e200ac0430029 0x32ec1d1413b98da) (w 0x14da0a3cc3d03e2 0x126c3c0415b8742 0x171c228801b0086 0x172c29c81a50352)) (q (w 0x6e59c87f5111a 0x6940d48a550029 0x1fd4446885d1066 0x57e2788aa2802b) (w 0x1f343ea8b5f0f9d 0x11743a9830082cb 0x172c38e85a7099a 0x5d409d416d8b8e))) (q (q (w 0x69c0258c028277 0x1334526837b0102 0x171c2e580f70e3a 0x6aa0b7c43f1446) (w 0x1c6c1918081029a 0x34fc1a6836d0416 0xe5c750417185d6 0x20840ad813682ef)) (q (w 0x31607c80c4826f 0x5ba0adc0790ee9 0x1d0466b88b11146 0x21244238a1a82ff) (w 0x61607b81f08303 0x20d407c87e302dd 0x1d040b7418d81f2 0x6360c6813a831f)))) (q (q (q (w 0x4a20c9c1ed1719 0xc2c45a4129941e 0x154c0ba4195901e 0x3e40ba4195832a) (w 0x67615b886e832f 0x6ae2e981f10ec1 0x16120d7ce731155 0x17fa0e0c5c90976)) (q (w 0x215c41581d7942a 0x7020f2c9091096 0xc0a0f3c1a70b3a 0xb0c10641e98ab6) (w 0xc0c38d86190d3e 0x740f883230ed2 0x397c42841f58572 0x2bcc5e28ab28413))) (q (q (w 0x212c42b8851039a 0x52c484859d1436 0x20d43fe420b82a2 0x215c0d889dc841f) (w 0xbcc35a87328437 0x8c64fe86908443 0x79a11bc3b10de1 0x8f411841e782a2)) (q (w 0x7b4399423b8cca 0x8ee0dc823a847f 0x8ec12dc66510cd 0x97e347871e8477) (w 0x9b626183710df2 0x1cc7038e970d19 0xdc467342738386 0xa36116871e8507)))))) (q (q (q (q (q (w 0x39c0f68283120d 0x9b41be428387ae 0x1b34529428f85ce 0xadc0d78e670466) (w 0x27f40b580f70572 0x8ce2a9808b02ea 0x21c28884c3057d 0xa4e0d48175034a)) (q (w 0x215a0cbc553032d 0x3e41494297839a 0x22ac40788410567 0x73445f42c1839a) (w 0x164402b84d08587 0xafc38f42c582c2 0x68c168c291059f 0xb7e14984c3029a))) (q (q (w 0x228c45b81f512ed 0x399c24b814d0292 0x8c45f98a1502d6 0x22fc42985f10116) (w 0x1994334866d00ee 0x156c38f41f58372 0xbf62618a150606 0xaa20fac1f504b5)) (q (w 0x199445f4311833a 0xf546e381168627 0x12741fc41178286 0xf5c2e480b10dca) (w 0xfe448e86f88163 0x153405885ab00ce 0xd9c1b188190aa2 0x3e40d28217027a)))) (q (q (q (w 0x2c6332885280cf 0x28442c681dd132d 0x39b43dc42178eb6 0x7743ed43238116) (w 0x42478d432583b6 0x85c2cb857113aa 0x1bac27a8a5f0646 0x17c433680770466)) (q (w 0xc4c0fa823b0cd2 0x8ce0dc86650162 0x88c39a876f11e5 0xf9413e872b05fa) (w 0x1f9c4258d8b1482 0x8cc18981b11056 0x9a191c29d03ea 0x14440cd432991ce))) (q (q (w 0x2e0432787e306ee 0x3c407b83d7120e 0x6bc0ba84cd01f2 0x8cc16088ed03fe) (w 0x19a418986eb0aa6 0x8ec19181ff8652 0xb06119831303ea 0x4f4191c5ed0dd5)) (q (w 0x2fcc4fe84af01c6 0x1dc0ff882b0362 0xc4c0fa823b0582 0x20620fac1b90466) (w 0x6920ffc1a5027a 0x7c204cc1a90132 0x8ce04c80f501de 0x2e120fac1f504b5))))) (q (q (q (q (w 0x69c0968e670d9a 0x2c741eb819c825b 0x214c4518ee3033b 0x96e6ec80768477) (w 0xba160c23d13f9 0x223437843138862 0x69a194c1510d9a 0x5fc375432b8102)) (q (w 0x5245c580fe82ff 0x1eb44fe812d029a 0x4c189807717e6 0x228c403833d005e) (w 0x146c1e8412d8a5a 0x5fc09687ed107a 0x4b60fa88071146 0x1120bfc2ef0a49))) (q (q (w 0x167453f8a1b142a 0xfe0a8803e808b 0x1bc2177c8a90dc5 0x4b445f43138d9a) (w 0xbf2096c66310a6 0x2c242e4432d8e6a 0xf9c3a5855b0bbe 0x39dc411821b0d8a)) (q (w 0xcb4178833d06d6 0x2e042298685017a 0x213c590869d0d06 0x212c3f3885710a2) (w 0x247414786848437 0x1902147c80f1156 0xdf2196c24f0cae 0x22ac147826d0d46)))) (q (q (q (w 0x1494447428f901e 0x36dc0a6814905ce 0x22ac03b898112be 0xa3a198c8bb101e) (w 0xf5c205822b067a 0x3784420428f963a 0xcb4198829d051e 0x173c58e840b0456)) (q (w 0x22ac40788b51176 0x7d4096821b07ae 0xdcc1bb82ee851f 0x2c744fb840b0b56) (w 0xcc640182ef87ae 0x5340a481d30485 0x199c03b895f1b6e 0x1b8c2f282810662))) (q (q (w 0x2c74205837306ee 0xcce1eb802f0026 0x20d43f1845302b9 0xddc48e8b331072) (w 0x16ac2d3836b06e6 0xf5c4fb840b0662 0xa3c34e83330d3a 0x5760fa812d0436)) (q (w 0x22c475e85cf08a5 0x16ac2d38281116e 0x1a745c089f70dc6 0x2c74483822b117e) (w 0x7d410d815d07ae 0xa04320412d825a 0x9dc395415d849e 0x2d4173819a8437)))))))) (q (q (q (q (q (q (q (w 0x2baa0cdc1a5076a 0x89441685fb086e 0x193c3c481e31b52 0x157c2b186eb0c86) (w 0x1b14361854b0aa6 0x16ac2d383df0bbe 0x1fac3a686e311f2 0x93e34e884310be)) (q (w 0xa3e331812d10cd 0x5341d6885b1039 0x1b0c2d385de8663 0x69407181270b8e) (w 0xbc32a80130662 0x218c42f87eb049e 0x210c173869d123a 0x114c4328c2109aa))) (q (q (w 0x18ac4d3868310c6 0x210c435869d051e 0xd72093c1f5025a 0x68c185412d842a) (w 0x43401742159806 0x3e4191424f8bda 0x7c43ac428f81c6 0x16340ed432389ce)) (q (w 0x156444c41db8d32 0xcc6093885707ae 0xcce4208dc70815 0xbc17e801303e1) (w 0x21240a7814b066b 0xcd219bc84b0fce 0x5340a487f5111a 0xcde19b833b82a2)))) (q (q (q (w 0xcc419b89fd0305 0x1aec1f1433783ea 0x29fc02284c31552 0xdac6c581e51436) (w 0x24fc42487e71096 0x24fc427863514b6 0x794424404594b6 0xddc107436f8fce)) (q (w 0x2c74483893f076e 0x27f4040836f07ae 0x69c0d28b810c6a 0x7d419b8331008a) (w 0x83e1f3840c808b 0x29e40a782070ddd 0x20ac0d88a0f1ad6 0x49c0fa884f1092))) (q (q (w 0xcde10588488663 0x1e6c2c385a10645 0x5c040847918b6 0x214419b81a5034e) (w 0x49c02287e71092 0x64c03b40458a5a 0x424017812d0026 0xd841b983790f1e)) (q (w 0x1fd44468b1d0816 0x5440a681491132 0x1141eb88d707ae 0xcec44c419383ea) (w 0x6041eb88d702a2 0x38b20c0c1f50326 0x5444a041938b3a 0x1754419432394b6))))) (q (q (q (q (w 0xed46e381d3016a 0x127c08a8323034a 0x14b402283d7120e 0x2e0419840458302) (w 0x3a6c419433190ae 0x1bac1988323141e 0x215a022c181008a 0x13545264181849e)) (q (w 0x211c14b85970b22 0xa5e375813d109e 0x1ba42cb83e91399 0x2cc07b8593061a) (w 0x85418584730096 0xa5a10ac13d0afe 0x49c022813d0302 0x19ac2ec418183ea))) (q (q (w 0x113477489db00ee 0xa5e27a89d50a92 0x1f9c42580810669 0xc345c683ae8647) (w 0xcc65c0807f0d6a 0xa5c37580f10645 0x6040d281a701c6 0x7d442b8045024e)) (q (w 0x125402580528303 0x32a029cbed098e 0x1ef43bc85b10912 0x2574169810d049e) (w 0x4f427a84d90bda 0x68c07b80528197 0x22d44078195087e 0x93e0a4857f0c6a)))) (q (q (q (w 0x29340d18291057d 0x203c45581950986 0x264c4cb84d5116a 0x4f42bf824f0bb2) (w 0x50c06586eb029a 0x78c2f382ee849f 0x1cc41798a4904ee 0x65407b800303da)) (q (w 0xdcc58e822b0e82 0xa5e19e83d70816 0xbcc6db812d00ed 0x38c07b80030e62) (w 0xd8419e8741032a 0xa5c1eb840b06e6 0x1bac0a4814d0afe 0x32e0a180cb049e))) (q (q (w 0x4b62f385e50dc5 0x11409381f50195 0x359403b40cb8302 0x176431d866b08e6) (w 0x276c0b48571086e 0x17b45e189d50a92 0x5a627a81a501c6 0xc5c13b812d11e1)) (q (w 0xed41db822b01e2 0x1bac58e840b034a 0x6041eb80cb02d2 0x11409381f5067a) (w 0x6a405c86f68197 0x1f9c2dd81730692 0x14541ab80e31056 0x7d427a85ed05a6)))))) (q (q (q (q (q (w 0x6c409380450afe 0x7fa0b4c13d0196 0x60637580f9108e 0x32c415804502d2) (w 0x16cc3d44169834a 0x14042418cad0c76 0x3a42dc87870a96 0x7bc2ec816901c6)) (q (w 0x20ac022812703ea 0x11441581810196 0x40c3bc41698196 0x4f422285ed020e) (w 0x24fc6e385d91c32 0x102c01381ef022e 0x3e4185410387ae 0x15fc40788b51082))) (q (q (w 0x102c24f81030dd6 0x7d4065816907ae 0x14d2083c127008a 0xa4426a864f08a2) (w 0x20642cb81a30b22 0x1f8c49081cd11da 0x4f40a68107127e 0x127c08186eb025a)) (q (w 0x32c0b483d70816 0x1160fa8127008a 0x6941b980b5069d 0xccc6e383b5076e) (w 0x102c115812d008a 0x32c0b483d7163a 0x7044744045824e 0x162442e88430b3a)))) (q (q (q (w 0x8cc41640cb808a 0x5340a482fd066a 0x40e421885f0fd6 0x41e022866310cd) (w 0x3c45b4809b0dd5 0xbf411981f1105a 0x6940d380870102 0x210c42f87eb0206)) (q (w 0x176409380cb10d6 0x1160fa8045020e 0x4fc3f880f70a9d 0x300a04dcb5f087e) (w 0x155c4f740cb88f2 0x68404380811446 0xcc0dd85871806 0x316c23c871d0207))) (q (q (w 0x41e01981bb087e 0x2fb2093c1b90089 0x11ec0d080f7028e 0x137c3a081071446) (w 0x293408180330376 0x6ec2a9809b0b36 0x2b6412341038066 0xe341088b150a46)) (q (w 0xe0c60a890f05b6 0x1324433803505aa 0x68402f8bed16d2 0x6b45118a0b01c6) (w 0x21ac2a98d1110c6 0x41e0198c1b0376 0x11409381f51a7a 0x49e7338278808b))))) (q (q (q (q (w 0xfe44a803f10a5 0xfa0a3c0871bcd 0x293c51a403f8cca 0x1fc40d486eb0976) (w 0x5a650d854b14fe 0x1134283801313c5 0x28d42a38be309fa 0x1bac07b84c08303)) (q (w 0x52c0b480e30302 0x13342a58561158a 0x213c2ce8a7f1436 0x21e20b4c84b0fce) (w 0x5a40a883d70b3a 0x35a42bb4181808a 0x11e4559814b00ee 0x198c42882090cce))) (q (q (w 0x29fc50d84cb099a 0x656425884f0b3a 0x6540d0c3d70ab1 0x151a0c0c03f0302) (w 0x10cc2b780130e7a 0x38c136878f01fe 0x2fcc15b814d0292 0x14b4333807713fa)) (q (w 0x8ac44687f5067a 0x6564248907163a 0xff42a585bd0cb9 0x18d40ca86eb031e) (w 0x130c44687f51092 0xb9c292418f9122 0x5240458db712ee 0xcb40cd8077089e)))) (q (q (q (w 0x63c44986670b9e 0xf5c58e89070456 0xfc4488849008a 0x63e0c0888d0fea) (w 0xa32085c10b10d1 0x94c18841958a22 0xcf433380770116 0x224c42483d7111a)) (q (w 0x6060c0818f0cc6 0x197418185bd01ad 0x152c2a8854d0986 0x5440c940d782da) (w 0x6040cdc853031f 0x7c415f8b3c8363 0x11c00b80f1109a 0x232c4748e810b32))) (q (q (w 0x214c0a88e4d16f2 0x1bac43f84dd1cfe 0x60444a81810362 0x6c674d86ea802f) (w 0x5c0c081a110a5 0x212200bc181112a 0x39ec08d416982d2 0x214c0c781b08303)) (q (w 0x1120d0c663112a 0x64c375416982d2 0x4a60a881290383 0x543c741f582d2) (w 0x13942a5856f01de 0x1354419852d14b2 0x1bac27086d2802b 0x1a6c2868759002a))))))) (q (q (q (q (q (q (w 0x5740e586890466 0xee417585cf089e 0x1fd444688331126 0x1140b481f51122) (w 0x214c0948894802b 0x68400b803f002a 0x286c6e089de802b 0xafc29c41298a5a)) (q (w 0x4a4375843f01f2 0x51c00181f10eaa 0x11e43cd89090fee 0x1f9c427882b10a2) (w 0x6c40c781299096 0x9d477c41698252 0x15bc5ae846d0652 0xd846e3836706c6))) (q (q (w 0xf5c09089070f1e 0x1baa0e5c1470fea 0x212441981cb0302 0x6c40cd816982d2) (w 0x5a444a816910a6 0xfc02281a1002a 0x30040d34015802e 0x29b201fc571002f)) (q (w 0x1e40ad85a50432 0x396072828282b7 0xfc00b82c502b5 0x1dc04580450c42) (w 0x5e00a86650cda 0x1e6402080e517e5 0x10cc40388a302b6 0x11400b866d00ee)))) (q (q (q (w 0x5e33280b1002a 0xfe40388a305bd 0x2c400b86eb0462 0x15ac31840178cca) (w 0x15a072c4290856 0x8ec03b405782c2 0x1994334833d0cda 0x2dd43c34017802e)) (q (w 0x151c3478c630e7a 0x152c37c87e11306 0x165c21185c71706 0x1d220adc7e71096) (w 0x1a246b286a30886 0x164c26a84730d06 0x214459080af0b22 0xae415b815b0cc6))) (q (q (w 0x9e409e80b301c6 0x1dc77489fd17e6 0x1f9c425833d0cce 0x1bb20adc84f0986) (w 0x29ac2e783fd0b7a 0xc1c51f87650d36 0x152c2a682390aa2 0x56c375816f087e)) (q (w 0x212c3f3884f0986 0x56e022857f0d72 0x2b120b0c4eb14dd 0x227c3a241818ad6) (w 0x4c0fc80ff12ee 0xadc7338a1314da 0x5340a480e30572 0x22c4fe8bf302d6))))) (q (q (q (q (w 0x1afc333866300ee 0x5c0ad833d0a5a 0x226c167419b802a 0x7e45e5858e8343) (w 0x300c0298c7108e6 0x2cfc2cb81a1087e 0x3c407b813d0a22 0x125c0d481a701c6)) (q (w 0x235a0d8c7410afe 0x226c1eb82930346 0xafc0b741cb8e82 0x2d0c0f8881702df) (w 0x2cfc0e5843f0e3a 0x1d040d880870102 0x165c5958c028363 0x1baa0e5cb3f0342))) (q (q (w 0x540ad819b0362 0x31c20adc017008a 0x171c45b854b0e46 0x8bc1908ebc8337) (w 0x169c19686830876 0x31c465a8b1d120e 0x7e40cd88b70b9e 0x2f0c536866b09aa)) (q (w 0x1afc24b81a901c6 0x1b34394419b8862 0xcb446b822b0576 0x173c1eb8b1d120e) (w 0x21c3358807116e 0x214c458829d0336 0x66e00a801702b6 0x228c3cc80e70e89)))) (q (q (q (w 0x399c0b582b9056e 0x1c5c04589fd17e6 0x214c022819b00ee 0x5ba0b5c01702b6) (w 0x69c07b85111146 0x5ba0cdc4970352 0x7c41eb84c3025a 0x2d0c0cd80870102)) (q (w 0x1bac3a088b1087e 0x5c0ad885302d6 0x1f6c4008c96810f 0x16ec2b8866b0bb2) (w 0x159c2c885ed0a2a 0x4f446b415b89ea 0x5c42983d702b6 0x11400a80870cce))) (q (q (w 0x5ae01f81a682b7 0x22c418581a30509 0x1bac429816b0e82 0x199c00b857f02b6) (w 0x1b020adc015010e 0x23fc28a810d0222 0x1a6474784f50bda 0x42c42986630bb2)) (q (w 0x8544fe410b89ea 0x1f9c427810b0dd6 0x17b2085c08b1096 0x4360458e8f1e32) (w 0x3dc3a085110395 0x27f45f98497027a 0x22c085810d0dd6 0x5c022815b00ee)))))) (q (q (q (q (q (w 0x1cda00bc015010e 0x10740f8837b0996 0x15445a1853b0102 0x3e44128a0f028e) (w 0x213c415818d087e 0x180a040c84b0fce 0x1fec5f982b91012 0x1dc7748203130a)) (q (w 0x20ac3318b210cce 0x21e35c87e7109e 0x189c39e802d1341 0x1e9c4c1854700ea) (w 0x169c4e6402d81be 0x22bc44f86af07ae 0x4361298a488217 0xbac11983b10216))) (q (q (w 0x38c733868d005a 0x22c15a8143029a 0x1dc3fd89fd17e6 0x124c043857f0cce) (w 0x6040b084350cc6 0xf5c0968292805b 0xcac0f8408781f2 0xafc5a180f70a22)) (q (w 0x63421f84c30526 0x1d040438839106a 0x199401686eb0102 0xb600b8015008a) (w 0x20f2040c8a30771 0x214a043c017005a 0x524121410b805a 0x118c1b3836304ee)))) (q (q (q (w 0xf5c4838a49131e 0x51c40388a30102 0xb4043810b05d6 0x1aac36586308103) (w 0x2464071860104c2 0x21e0f784f50b72 0x14a43c38ac70a29 0x9c27a80870ade)) (q (w 0x1e6443e81dc810f 0x1ee40908783058a 0x21c08b80e500f2 0x5401381ef0cca) (w 0x21e0228081002e 0x3e40d2803f10a5 0x21c3758665107a 0x15fc06b4087802e))) (q (q (w 0x1bac3f1882b106a 0x1bac21f830b004e 0x15fc41c87e3004e 0x375c7888f3281af) (w 0x2fcc03b88cb0b5a 0x2f0430080e081cb 0xe745ac82fb124a 0x13541c482b11df2)) (q (w 0x30246bf85450a8e 0xac2070c0e300d2 0x42e2a5856f1436 0x394334801101c2) (w 0x28a070c0690162 0x5d40a3808d1212 0x10c42587e71092 0x3e40d481a501ca))))) (q (q (q (q (w 0xbf2051c0e10dd6 0x232c44687f50132 0x38605188cb1132 0x2124334820b0349) (w 0xcaa070c0a301c2 0x223417e82330a22 0x3d40f388990fea 0xdbc07080a30223)) (q (w 0x28e051806901c2 0x38641981e71055 0xac2051c0690146 0x1a6c36a839d031e) (w 0x42c2a284d50d0e 0x3e437580e300d2 0x39605182eb01ca 0x7c4289881f0f0d))) (q (q (w 0x212c5f9808d00ee 0x12d2085c7f70fce 0xe742a282fb0186 0x20bc37587870a96) (w 0x42c07180f901d2 0x212c3f38849028e 0x5c2061c0a301ca 0x3c0c0a487f50032)) (q (w 0x6944658bf3069a 0x17c408882eb0352 0x1772051c0c30146 0x794046830d0df6) (w 0x285448481470fee 0x212c3f388571092 0x23603480c30146 0x29a051c06901c1)))) (q (q (q (w 0x23405140c380d2 0x7ec13e82bc811b 0x12046db897711d6 0x5343a88729106e) (w 0x27f424b85110d9a 0xbac348808b1cce 0x3e42bf85f107fe 0x23405880f501de)) (q (w 0x2c65f986908147 0x85c78540a38146 0x152c33385c70b2e 0x13d42a4844b0b72) (w 0x4f43348e3701c6 0x1bac051808d0bda 0x2c605880e301f2 0x2d5a070c55303fd))) (q (q (w 0x3a437585b90ade 0x2c404680e301f2 0x1dc04581a90146 0x29c2046c0c30cda) (w 0x7c461540a38d56 0x2c612985a30c8a 0x3232061c8eb00a1 0x174404a40e5835a)) (q (w 0x104204ac2a911d6 0x42e15a829f05f2 0x2542e883210d09 0x14443b0810b11d6) (w 0x22e4062820103f6 0xd240cf814906c2 0x6b42f882eb054a 0x6ec034805f01f2))))))))) (q (q (q (q (q (q (q (q (w 0x1a44429808d0066 0xd8453c40958cca 0x17942a683008217 0x319421c8bf708ee) (w 0x16540fb838709aa 0x144423987610eb2 0x25dc10080b10d9a 0x67c0a681491172)) (q (w 0x6ec02880f9027a 0x3e4533857f0066 0x2542f880330376 0x1a4046805f00ee) (w 0x3e411e8a668163 0x17c05880330376 0x19a403b808d00d2 0x7dc0ae40b18cda))) (q (q (w 0x14443948761057a 0x25dc11182010d9a 0x67c45c80c30223 0xcc0dd805101f2) (w 0x45c54b895e822f 0x6b42f883ff00a2 0x254046806900be 0x2c433180770162)) (q (w 0x23633288530cda 0x73c101889b0ed9 0x2561758c390e5a 0x2340348253107a) (w 0x1a441e40b18022 0x1cec2aa837e822f 0x206407080cd17d2 0xffc40381bd0d6a)))) (q (q (q (w 0x3e4008825300d2 0x20945078149027a 0x7bc375811700ee 0x1a42ec80770162) (w 0x261445840cd811a 0x35bc1a5412184a6 0x22c459a8203056a 0x4840cf895f079e)) (q (w 0x3e4034805f035a 0x1bac066812180be 0x2342ec806903de 0x2c603b80b10022) (w 0x296c4198e9b0381 0x2252066c0690162 0x283c37581438326 0x2c605880cd047a))) (q (q (w 0x2c401981210375 0x44046806900ee 0x1a1428684e48163 0x204c00140cd8d12) (w 0x1a6c28684e50eaa 0xcb434486850da6 0x22c4403896f0b9e 0x5340a8808d05d6)) (q (w 0xfc37541218292 0x1764034812103de 0x8f404681170022 0x3342e788b0807f) (w 0x74412b80030eaa 0x15fc0f782eb059a 0x2242090c6eb00d2 0x4840a1415b8326))))) (q (q (q (q (w 0x69437580ef01ea 0x442ec803f141e 0x357a01fc08d022e 0x37541a981c5074e) (w 0xfc058878d12aa 0x123445f4121811a 0x2c40db8799103e 0xcc02f81bb01f2)) (q (w 0x4860908069007e 0x35120a1c0f908e9 0xe741cd83951112 0xb8457f815d81ca) (w 0x6ec072836114f2 0x6dc034805f0066 0x17c09081430bb2 0x6b401981bb00d2))) (q (q (w 0xfe04680b1007e 0x15bc2a340b18cd6 0x12046b284370f32 0x399c24b85110ea2) (w 0x38c0d180f501d2 0xd9445f4121829a 0x2f5c125822b17b2 0x174410189851ca2)) (q (w 0x4843b08759019a 0x5240d18e670a22 0x3d42bf8635029a 0xfc5f980f90dd6) (w 0x27f4058807705d6 0x394201fc0b100ee 0xac41b081c91362 0x259c1a68bd70346)))) (q (q (q (w 0x1dc034815111aa 0xfc4fe82eb011a 0x2fca01fc0b100ee 0x4864fe813d051e) (w 0xb020a1c1d50355 0x2c403b803f0242 0x234458403f822e 0x80c4888984822f)) (q (w 0x3e40cf811702d7 0x2c403b805f0376 0x45e034803f0066 0x45c0b8c0f914cd) (w 0xcc0dd80b100ee 0xfe034803f00be 0x6ec07c819f02d5 0x199c01f40b18066))) (q (q (w 0x2341298094822f 0xa3c4c28890812b 0x5445f9813d0346 0x27f40468253012a) (w 0xf6c6db416b80ee 0x391c4bb418d85ce 0x3fa0c7c07700d2 0x2fcc38f816f045a)) (q (w 0x20d40a681490a22 0x20e416384990fc6 0x27f4046806904a6 0x2ccc322818f040a) (w 0x5ac41c807704a6 0x36da07fc069011a 0xaf40ef83df05e6 0x7b40fe87290e66)))))) (q (q (q (q (q (w 0x3dc3b989770d9a 0x1f8c41c83ff0346 0x9c3758149029a 0x2fcc0348a5b011a) (w 0x63e07f816b00ee 0x2d418c8221034d 0x63c58f895f034a 0x1dc0b587e301fe)) (q (w 0x198c0348011022e 0x142c2e340ff807e 0x1a1c272850902d7 0x92c11581e30642) (w 0x80c4c28e5117ae 0x1d6406685e10ba2 0x399c28881ed0ec2 0x54417580f50346))) (q (q (w 0x38fc07c8149029a 0x5ba0a8c0770c6a 0x25403b418f8522 0x3fc02f8011022e) (w 0x25601f866300d2 0x2c445c81110551 0x6ec07c83ff033e 0x1a4019825300be)) (q (w 0x44333807714ce 0xcc0dd80f9007e 0x25407f806900be 0x6ea01fc03f0cc6) (w 0x25602f803302e2 0x1fc058c3170ddd 0x6a41a6834b010a 0xfc429407f834a)))) (q (q (q (w 0x7bc094884881ff 0x176441580f90dd6 0xfc04680690223 0x20ac427820300fe) (w 0x1fe0468069007e 0x32fa058c0b10695 0xaf203fc0ff00fe 0x934404822f0e52)) (q (w 0x307477489851ca2 0x214442787e707fe 0xfc415808d00fe 0x1fe07f8cbf00d2) (w 0x1fc0d48ee9197d 0xd2a03fc0ff007e 0x1dc16e82031ba6 0xcc0dd866701f2))) (q (q (w 0x213c07f807f035a 0xfc034882b011a 0x214058834c807f 0x2d6a03fc0430406) (w 0x3944024827703da 0x3bc07a81a3130a 0xfc33180fe811b 0x69403f81a8807f)) (q (w 0x305c2e7847e80ff 0xfc3ec40b18faa 0x2fc208bc66301ff 0x4a61618e1b0aa6) (w 0x36da075c4f701d5 0xbac33380770162 0x4401f87c70163 0x5c607f81170cca))))) (q (q (q (q (w 0x3ec099c1330a75 0x38c45778b010286 0x66e31a8203087e 0x1f745a68b5d1925) (w 0x2a2c2a585530efa 0x7bc3758c6d02da 0x1a42bf86650bb2 0x1f720cfc03f0fa2)) (q (w 0x54c56b8461039a 0x21842cf84570a12 0x319c53f8a1b0f16 0x1f1c261819f0f9e) (w 0x45c07f803f0fa2 0x1d7c0df415382e2 0x5b432184b9087e 0x28544768553039a))) (q (q (w 0x5b650d816c82e3 0xfc03481530f89 0x67e0f786ea82a7 0x1f720d1c6091231) (w 0x19120d5c77d0c5e 0x6c634484d51a62 0x16bc2aa819f0f15 0x2c40e3879f144a)) (q (w 0x1a43e381c90efa 0x4407f8153007e 0x3fc33281170bb2 0x25244ba8bb28163) (w 0x1da0a9c7c70faa 0xa7413841bd84d6 0x7061348076837f 0x19ba048c29d0121)))) (q (q (q (w 0xa7454741c5853a 0x73655f80768397 0x29120eac5e900ed 0xa7450f41dd853a) (w 0x79614e880483bf 0x2f3a0f3cd8d00ed 0xa7413741f5853a 0x7f64ec807683ef)) (q (w 0x1da0ffc3a700ed 0xa7410f41198232 0x82614e861c8403 0x1da105c29d1859) (w 0xa740bc421184fe 0x85e14e84b282f3 0x26d210fc82700ed 0x13a403b4221853a))) (q (q (w 0x54614e81508447 0x1da0aec15d00ed 0xcc0dd407781ca 0x6ee312843481cb) (w 0xa041ef864f0dcd 0x185430b8bd903e2 0x32e47188aef17d2 0x3ec65f8253166a)) (q (w 0x1a44d1848d016e 0x1f5c3ea87d10f7e 0x1f742a987c7022e 0x3fc05880e5007e) (w 0x1dc4d88b3481ff 0x31b4545877d073a 0x1f5408b87d701fe 0x3940d6803f0f8e))))))) (q (q (q (q (q (q (w 0x34c3ce40778162 0x2c6072843f1516 0x1f1403b803f1651 0x1f6201fc03f00d2) (w 0xfc02280778cc6 0x74407d864881a7 0x80c46f834d1602 0x178434240ff8756)) (q (w 0x80c14541178bce 0x8b6072803f1b4e 0xc4a118c03f10cd 0x3145078019039e) (w 0x184c5da4019904a 0x10dc26a85fb0d0e 0xd3407185470a8a 0x210c04087c68467))) (q (q (w 0x1f941184239807e 0x8e41758635022e 0x1f240a889fc8473 0x2043ec4151807e) (w 0x8e4429803f02a2 0x8ce2b7823282a3 0x45c11887bf00a9 0x80c17580c51602)) (q (w 0xfc6d38baf045a 0x1560c1815101ca 0x51c04c81431c15 0x74c6e3814d1162) (w 0x27a41748341067e 0x241c58e822b06c6 0x18d43ec83d7025a 0x8c402a80d30d72)))) (q (q (q (w 0x48400a409990a6 0xfc04c82310fb2 0x66c5d7409980aa 0x39402a803f1b4e) (w 0x64a02ac1830132 0x286a04cc85d0b12 0x3fa069c59d083e 0x103c46f831d06ce)) (q (w 0x6ec36c40ff881a 0x1f1a051c5730146 0xb601f8843005a 0x14a456281610869) (w 0x1fac15987c88243 0x55c00187048287 0xed423180f301f6 0x198c02a40f38692))) (q (q (w 0x54601f8bae80ab 0x1520b0c4c30341 0x2f7c47a40558cd2 0xfc043419b87ae) (w 0xfc02287d88343 0x3ae2b780ea8377 0x219c3ec803f0101 0x534095422d807e)) (q (w 0x73c11286d31252 0x39407c80c514f2 0x1f64062c2eb022e 0x1a1434e832d0d46) (w 0xbac2e7868909c2 0x544688811501ca 0xfc116895b1b4e 0x5f4458412b80aa))))) (q (q (q (q (w 0x8a4103824282fb 0x1a8c63885f709c2 0x306c196844f0d12 0x218c43289a71842) (w 0xbac08b833d0fd6 0x2cd42008bd6839f 0x81e1758db70406 0x4aa086c2eb0219)) (q (w 0x1db445b412b8d22 0xbac3ec8117100e 0x4ae02a812b10a6 0x26601f81ef0131) (w 0x22dc11e8067033d 0x241c0968dc7100e 0x214c095833d07ae 0x176411881bb0d72))) (q (q (w 0x1f62033c7d900aa 0x19e11880670342 0x19c095c03f12c1 0xcfc044897680cf) (w 0x10346db8b8505d2 0x27cc30d419f86c6 0x93415b88de8343 0xc3420084628377)) (q (w 0xdc07d8b0101fe 0x200c3cb8ae70466 0xcf41018207069a 0xda41b082eb022e) (w 0xfc022815281ff 0xb4033415380aa 0x1e242b78544805b 0x29e407180e9006e)))) (q (q (q (w 0x81e175833d1a7e 0x1d0c0d2814909c9 0x640f180e91352 0x13541038b0f1252) (w 0x1a84351832d0d12 0x18ac43189a70f92 0x45c35c87eb10ca 0x74410d401985d6)) (q (w 0xd8c1b38b1d1492 0xbac08b8019120e 0x54c02a803f005a 0x103c1f282948033) (w 0xd9c706402d8816 0x6ec01683630293 0x210c590884f0406 0xfc3f3884b10a2))) (q (q (w 0x1b7463241d180aa 0x219431589a71b6e 0x3fc0cd420785d6 0x744103810d115e) (w 0xfc0a986b90032 0x3fe0a8801980aa 0x263c49d870702ad 0xf5c06280f318e2)) (q (w 0x13843a0844f087e 0x1a240e7869d0d46 0x5cc08a832d0d0a 0x34f468885cf19ca) (w 0x394019803f1b4e 0xbac02a801900a2 0x85401b401981fe 0x4440b481a503de)))))) (q (q (q (q (q (w 0x1764033833d008a 0x212c3f3801900aa 0x1f1c427803f1086 0xf9415c8ca2818b) (w 0x102c20783470696 0x2640a1803681e7 0xcf401f885f0f92 0x31402a80190bb2)) (q (w 0xfc02288dc8133 0x32fc03340ff867a 0x200c15987d6821b 0x36dc0e9819e8223) (w 0x17640f780370222 0x4b400c833d021a 0x31402a890707ae 0x21419440198132))) (q (q (w 0x224c3fa89771b8e 0x2edc06982030f9e 0xadc1eb80ff0032 0xd8c0868b1d0572) (w 0x2640628055120e 0x94c19e8b188033 0x14401f8843021a 0x6204cc01900aa)) (q (w 0x2245c240c582a2 0x2fa44c281d305d2 0xf5c0968b171492 0x31408682531b4e) (w 0x15401f80510132 0x8bc15340198032 0x1461b681fb0d92 0x20c43a1845508b9)))) (q (q (q (w 0x3b202ac2b7171a 0x199403340899536 0x195c75e40198032 0x5404380d680cf) (w 0xfc41687c5008a 0x5c3ec40878032 0xfc11680870462 0x7940ef8244810f)) (q (w 0x26403e80928133 0x10fc0d681f903ca 0x1a62049c0e51b4e 0x152c26a86d901ba) (w 0xd6c0718a230a76 0x4ac0434099887e 0x20743218b8c810f 0x1f1c58e8b8107ae))) (q (q (w 0x32fc3e487d10f7e 0x1143ee8087142a 0x2c4c37540c5807e 0x21c264868d11da) (w 0xb545138c1081a7 0x4141c180c501a6 0x1f74043802f006a 0x6401f80450f8a)) (q (w 0x34e3328086818b 0x285c48340c5818a 0x1f243e380c501bb 0x372062c03f008a) (w 0x1f243e380c50386 0x21a062c03f008a 0x132c0f440dd997e 0x28542d485c90b8e))))) (q (q (q (q (w 0xdcc1bb82b70df2 0x1efc3ee840b081a 0x1f1c3e483d50fa2 0x3143cf803f008a) (w 0x31601f804501ba 0x300c202804b076d 0xc12880830552 0x293405b80fd0e02)) (q (w 0x4c07280191446 0x1f143ee802f0aa6 0x1f243df87c70032 0x1f5406e80c501ca) (w 0x344408a803f008a 0x4e069803f018a 0x5c00a808101ad 0xd7200ac019007e))) (q (q (w 0xe442b7846d042e 0xc0c0b58a4c802f 0x2fb414884cd057e 0x38c0a680170dd6) (w 0x21c5f989fd092e 0x217c4168c0710c6 0xfc00a88430fd6 0xbe00980dd0032)) (q (w 0x125c073814d0329 0x1fac4218f2513fa 0xfc3c48c0710be 0x4c06e8015005e) (w 0x1df46978016802b 0x241c15b826c805f 0x1efc3e38375163a 0xbc01f87c90fa2)))) (q (q (q (w 0x5400c87c501ba 0x5fa017c0870026 0x36dc6388045889e 0x198c3eb8949031a) (w 0x21c1eb8b1d056e 0xfc3e487d10f8e 0x1bac3ea8c6d01ba 0x17ea040c015005e)) (q (w 0x130c14f854d00de 0x2c740ce816d120e 0x1f1c00c80dd0102 0x31b43ea87c90fa2) (w 0x54017803f0dd6 0xbe261825e802b 0x17da00ac0d30029 0x173c63282b50262))) (q (q (w 0x2ebc043895b0186 0x198c043406f807e 0x2fb4264806f0103 0x22c0728da7087e) (w 0x1be06e803f002a 0x63419680451b6d 0x2044ad894918e2 0x1f243e887c707ae)) (q (w 0xfc0378c6d0faa 0x199406e801501ca 0xd40484045810e 0x24cc66380a904f6) (w 0x256c0618479056a 0x22c6b484730cc6 0x2ebc0728da7197e 0x28c26780750852)))))))) (q (q (q (q (q (w 0x6b469e8d110722 0x11400c805f007e 0x1be0098015010e 0x314c012802b0311) (w 0x295c04c85db1c2a 0x39402b85b3169e 0x6402f8d110722 0x133c69e80750852)) (q (w 0xc6a012c03f010e 0x944998d7909ae 0x36dc09e82e10172 0x2044ad85d912be) (w 0x32fc03787c907ae 0xe4405186651b4e 0x17c0228d11175e 0x4c35c801501ca))) (q (q (w 0x4e0438019007e 0xb844b740158752 0x960098ab50033 0x19f2015c1b30421) (w 0xbf459b86450976 0x201c45187d902fa 0x22fc015803f907a 0x92400880250f72)) (q (w 0x5f45b08682804b 0x1ee40b1848f09aa 0x4c45b88bf007e 0x9240e0802512c2) (w 0x322c00940258026 0x26242ad8066808b 0x2854512882305ca 0x5f44b78b610986)))) (q (q (q (w 0x22fc02bc83d1162 0x4402287b90056 0x398a033c183004a 0x258473b8ae102c6) (w 0x20f40678867117e 0x4c0c1802500ce 0x19e0db815c804b 0x1e62037c1fd0025)) (q (w 0x2cdc25d805b1206 0x20f40be87b90c8a 0x19c008824900de 0x5401282230306) (w 0x73433d848e80df 0x1d60098b8f079a 0x20f4074805b0f31 0x1bc03a813d034a))) (q (q (w 0x940c1822300ce 0xbdc0094025802a 0x20617f801280df 0x4a043c3eb0025) (w 0x994009409987e2 0x30e0de80128153 0x4a062c8ef0025 0x58c00940cf82ce)) (q (w 0x35e1e0801281a7 0x4a06ec3bd0025 0xf2400940ed87de 0x3fe1e5801281fb) (w 0x4a086c3c70025 0x5412e4111879a 0x4ae00a82f4822b 0x562096c01505e1))))) (q (q (q (q (w 0xc140094131802a 0x36606c80128287 0x4a0a6c1c10025 0xc24009415187da) (w 0x55e131801282a7 0x4a0acc3f30025 0x5448a415d877e 0x59e4dc801282c7)) (q (w 0x4a0b4cac90025 0x2c8c009416b8396 0x6264c6801282ff 0x4a0c6c83f0025) (w 0x2a44009419594ea 0x47e08f80128337 0x4a0cecae90025 0x54581419f9392))) (q (q (w 0x6de62f80128367 0x4a0dec96d0025 0x327400941c19a26 0x73659780128397) (w 0x4a0e7cb950025 0x343400941d19832 0x7a65d4801283bf 0x1ba20f7c0151329)) (q (w 0x540aa41fd802a 0x81e758801282ab 0x4a10bcbdb0025 0x3424009421b9dca) (w 0x8a63148012844b 0x4a116cd9f0025 0x17400942318b82 0x8ce5f3801280bb)))) (q (q (w 0x4a11cc2870025 0x271c009423b9a0e 0x91636d8012847b 0x4a125c9470025) (w 0x1cfc009424f8e72 0x13e027801284a3 0x4a129ca810025 0x82400941198232)) (w 0x95e51880128413 0x4bc0970025 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1805962143481282566),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,15705055338),(9,186),(10,59),(11,616566985831221806749401137199),(12,9150666053128803475571),(13,65890700316498841330507798),(16,1121499123901980838),(17,121510666362994),(18,72544035665546090357088302),(19,986406528108871734),(21,3087278109),(22,163352651960979809514261240779109059280928),(23,224307083214873),(24,131955825270898),(25,1761313),(27,14362787926),(30,1017933376915390550),(31,39881586526902159338690846167807557661),(34,120409476645021),(39,106114281873562),(40,4464508412844644319273),(41,17614360255194815228671485333272117254),(42,10414370093957429029241157672581455443211504181282),(43,41210936227062726796265417653623193629),(45,136902150922286),(46,103366375071858),(47,12214255649),(49,85215305523222),(50,3689641567411534798874),(51,1121502413174611999),(52,1581239),(53,75263638950656313262194827),(54,70730241089731879131857010),(55,12282405043),(56,810742502202245153),(58,70730240941108692509417518),(59,1925150),(60,16107921555),(61,53199082463666751589662856),(63,282281460936991815748733362198),(64,12148170866),(67,12953559221),(68,259998239548003140426073964578),(70,2150190451166623591223145204506647),(71,15503720481),(72,78624343506991),(73,69520318929743594591215649),(74,819680972919529498),(75,16174719090),(76,12685058205),(77,299616249924855636294883360799),(78,1098996516981465202),(79,9150395788766475239538),(80,2454431560583041301545740577177634),(81,9187564028380088311922),(83,15503638582),(84,15772000427),(86,517972787932028935),(87,58830448975883),(88,74962256289173873508147233),(95,517972787932651562),(97,15771983918),(98,98415552807026),(100,16617195807533303664053200469329403910),(101,481941791085092878),(102,102158474949975365736874002),(103,14698111115),(104,264949393471234821048244518918),(105,14698127515),(106,1121496924475826326),(107,12013887643),(108,11611234350),(110,12685041819),(111,119309226369078),(112,8080218887670598983702),(114,704545),(117,1121516718168154259),(118,12953559197),(121,155185375984395492996616628391890229936160),(126,12617859226),(127,103366039781530),(129,4665253821462920873272096546086938),(131,74961887183158359638679583),(133,833213763510747167),(134,12617924762),(136,11946770586),(138,1342130966025822218),(139,7718346802),(140,16107626542),(141,569518308734706944346763288598),(142,131951864586271),(143,869288196906827891),(144,75264524637602519377870963),(146,1053927531130609694),(147,30225543783293934394138638),(148,1117024663613661216),(149,1378164161628233746),(150,1378131176279400466),(151,12953395353),(152,10404368996933625331722),(153,3800421130838347210774),(154,15772155937),(155,5030577388247358108008081149845526),(157,1035876298645569558),(159,50033617788947),(161,12282388594),(162,8043464980325101428760),(163,30238717501447),(164,163352651960979809514298170300451946545186),(166,11476754478),(168,12953559213),(169,12013690994),(170,10276976397484404739489798),(171,11611234443),(172,12684992669),(173,69521278376587312035520538),(174,12684976283),(175,1121520566727778418),(176,1837595098650173472),(177,86322065752154),(178,8486484176280622923806),(179,100616455241842),(180,132504104575136),(181,128657021624367),(182,4206308057152865484832),(183,8275507875632446766180099787325471),(184,299615947840974684677510348832),(186,396364598112149526),(187,75263602079690012673384598),(188,70729097265501268687601711),(189,842273747042017394),(190,1080992568865349731),(191,129205569691802),(192,1121528812796452979),(193,1925166),(194,123615874942204089880166410),(195,1080990366620311591),(196,120960977617043),(198,93468824330354),(199,19109741775211646592756805408236093450),(201,968323949811458074),(202,120410617757835),(203,544983387358887967),(205,136904365744242),(206,103364428980338),(207,106114483306650),(208,297137347420929252496962289698),(209,8523418199580246466674),(213,1116976278189563934),(215,16643825752),(216,66194370739048437453832234),(217,168229104672791),(218,123616354697173141394153506),(219,120960977617053),(221,3948067138273282482221),(222,12416622746),(223,1053936882281431087),(224,129207314825355),(226,131957100691503),(229,136902150955161),(230,101167352037490),(231,9150639004040094359666),(232,120410080772243),(234,7121253958802983764014),(235,2454419177555575746401288157650967),(236,94018043199622),(237,579424250811919991410277793906),(238,8486331036855090610223),(239,12953559070),(241,14905419600110310195234),(242,126455045496879),(243,106115489857582),(244,120960977100914),(246,1823976541990764550),(247,65889777709046191922167814),(248,1841990940500246534),(249,869297544232173725),(250,1053936331586117679),(251,70730241085224981237751855),(254,27202085446041802861789190),(255,869287647553724462),(256,1035927981061693487),(259,103915124400158),(260,128657558495279),(261,1053939631060500527),(262,10847144912192706764806),(263,35737349496864),(264,376862),(265,9187518983037898793074),(266,298106297011017832525619079657623679918107),(267,132504104665261),(269,12953428128),(270,85767275937822),(271,16643981358),(272,8633923006042299793455),(273,1121502413980024862),(274,106115221422110),(275,517944196267687955),(276,986405979695439987),(278,85221479530524),(280,124805107114118),(281,846777345796784242),(282,842273745968218226),(283,2028377149487147582856308617043978),(284,869291496448434329),(285,120960977551517),(286,100616723710066),(287,1382623778508455942),(289,247603725516224686323537100806),(290,981883686357368988),(293,846776797584769139),(295,128657558528147),(296,986388935117963421),(297,106114818744474),(299,12617703571),(300,264948790447220592726694248454),(301,792727002435403815),(303,1837523628649087001),(307,963856092365529116),(310,247607655004771797482921525273),(313,72845861084894750093549710),(316,247607654672743911656362598414),(332,1080949682677186648),(333,1824012830304206920),(343,1117012564556120094),(344,8043600154838469697559),(351,1837523629521952844),(355,517973337956999210),(356,121504155983932),(357,7564011833272860614804),(360,247614304797710912349823680522),(361,990912328974418034),(369,8338914727844826472562),(382,224308493058080),(391,819754100241612915),(399,869296444452053131),(402,8080642258478279213170),(407,981870486713802783),(408,20106601838153628984715113385521438726),(412,544750443698991235197847158899),(424,8634112118189757710366),(426,1121499123834839212),(428,846779546632380530),(442,292759817054060569),(448,8486484121852985401366),(450,1080992568060043351),(453,1017931725836279922),(455,1121499123834757255),(472,14351814606019314769930),(477,297140067799297413374777327688),(523,75263159303789047847223432),(531,58337607614447471222325363),(537,9187523502030688821363),(538,14228750536),(544,517972787127312415),(553,544999333499256905),(560,1121502420826038302),(564,9150449851747977658398),(566,9187564034427402395801),(568,119852136398878),(582,66527366406166),(583,1053962723422060682),(587,5167644686),(597,1085473624411078809),(598,4243161013453393764378),(599,2312410116030310727779912348074015),(609,630816),(621,284758551601791844287768707086),(626,12470404365078758055954),(633,14942272545964605792262),(634,120410953375858),(637,120410684416114),(642,36574212369422328770519078),(650,120410617782426),(655,1121528811319795827),(658,255045873156951779398740230154),(660,136903762043084),(665,6752210968943274762301),(670,9187523502030754922520),(671,117659959230487),(686,6715024700085329190937),(696,121510733349021),(697,136903761952921),(700,98968060395688),(701,819754099772031030),(702,463918595878346783),(710,1053963273782313099),(719,1053892896446726170),(747,9150666030035837542488),(748,15705358563),(758,986406526230118514),(759,98967590625448),(761,8486186851839771033647),(773,986399382491603098),(780,1621353597059530792),(785,136352327729185),(790,1117024664621465800),(801,222657816272968),(805,13282407900186258718760),(808,1116998822071083160),(812,32947139636544433371283490),(824,3732409073848838952774638649884808),(825,819738705199775883),(826,106115489931417),(829,950359589014364275),(838,16174973137),(839,1837523629521862681),(840,1892398),(852,9187577558973267247304),(854,986400482137440410),(858,14942074387581001416719),(859,136355885252788),(862,8043744285425212391538),(889,2312442300355490579888528234397714),(890,123615874942204640172941326),(892,15089887040847405711394),(894,299616854572264415588386160680),(895,1116998272918429726),(897,824242854582894622),(900,3350811),(902,14499591230488700059682),(903,30225506907821285801525282),(906,3186983),(907,75264487744112170787610739),(908,3186987),(911,224307083673632),(912,3350823),(917,30225064172451068622733346),(919,3186995),(929,3318099),(932,143617366974359995321851920390),(934,66528171884636),(937,3187027),(939,80273610948638),(942,869296444452053127),(949,105563317559360),(955,1049401942277414950),(966,126454038577185),(978,1117024661869609017),(982,16106512399),(983,2398324453952643661847),(985,106114953125942),(989,9150580471538992431218),(1005,1017933926738837618),(1007,66526561099808),(1012,8634062631376791371932),(1014,74962256289190363632361504),(1016,517970588104056854),(1019,50029926801419),(1020,15089589791725851959306),(1021,6714907603197489315871),(1029,116004315774998),(1034,63228495716405),(1038,66528171753532),(1041,544992186337779753),(1042,391843406298734606),(1069,2028471242300489109506482273075206),(1072,1053962165746810910),(1081,463901001410535455),(1083,16107405345),(1086,9187464955233519591538),(1087,119861129666661),(1093,864791192133902366),(1110,1080911743016099872),(1120,810742502201352207),(1127,259998238514953939953316651042),(1135,463901001410535466),(1145,544971292731129894),(1147,136355885252793),(1152,1121502422638174368),(1156,6107537440),(1158,2066283061176164335631),(1163,106114750734351),(1164,986407080079966322),(1168,1117010367546597430),(1171,9187451427393482580082),(1173,4243233072144527474714),(1177,119859653066785),(1178,824241204979908742),(1182,121508719665298),(1185,1080969474154561568),(1188,1053905541636317214),(1191,8634062633022300176498),(1197,128655746220065),(1200,16107700257),(1202,792727553399939208),(1203,8486484158686758821927),(1207,9150666053128802951218),(1210,136347294523422),(1213,66528171671602),(1214,364832803650789402),(1218,463901001343385614),(1219,463924642386993199),(1229,8080637785666051260531),(1233,1035927975759634514),(1234,544998782669357081),(1235,8634112159971199967296),(1237,1121528811319795872),(1238,1053928080886423634),(1241,106115020226720),(1249,124259646742642),(1253,106115221528736),(1257,136905573990569),(1261,9150602992287317287026),(1262,66528171720760),(1263,6107578442),(1267,35737886261277),(1271,2028466291749516060052333485178886),(1272,58829979246621),(1277,66526628208720),(1278,25840670990362),(1282,7896026202250874249246),(1287,391843406298734618),(1293,6107627552),(1298,5905842205),(1299,100616656593031),(1302,53199119357155449502810247),(1307,1121523313761656947),(1312,35738154893343),(1313,1017933926738862194),(1318,56630755123282),(1331,25840603840534),(1332,136902151110809),(1337,6641625096038660710431),(1343,6107562016),(1345,132504104689821),(1347,35737819283481),(1357,15089887047995372142626),(1369,58830046847058),(1382,134705007009907),(1391,851280397144834163),(1392,6899902032168378056819),(1398,136902151053472),(1404,48384350699527),(1412,58830449418317),(1414,1117016964482875506),(1415,56631425966121),(1416,132504104665248),(1417,968391028141899890),(1428,1892382),(1430,70730241085215083955568755),(1433,8634112154473641828406),(1437,1099002568590942322),(1443,1837534625711849512),(1446,1121502421899804825),(1448,14563377184),(1450,3948067150367910387726),(1455,517970588104065111),(1456,131949516464243),(1457,869297544567668850),(1461,869297544567799922),(1465,66526561099856),(1469,247723820176367641),(1471,35737886433312),(1472,66524815990816),(1473,50581897388064),(1474,117269494144196338226946082),(1476,1012665177679206340555211800601),(1478,122105197422654854925770786),(1479,102816485294234),(1483,1035913683047817277),(1485,869298094323531929),(1486,986406527370879090),(1496,6751801091344908419103),(1505,1035946125889290374),(1507,968374537346556018),(1510,1116972981198831730),(1527,9150638968851158327395),(1529,25840670990358),(1530,981890277789138976),(1533,43985163116575),(1537,56630687907854),(1538,1080990360245190670),(1539,105557411618831),(1541,134704335847539),(1544,98967590600734),(1545,1121523862913581171),(1553,7932775542222855282762),(1554,579425458704555252495883436079),(1563,14631010397),(1567,6789163015433339715732),(1570,7969961829223346929810),(1577,132503232192542),(1587,14630494238),(1590,126449676247070),(1592,517972787932479526),(1595,136349643120727),(1596,136353804386393),(1602,1049465171511795922),(1609,1085473625149415454),(1612,115459191160925),(1618,106114751733806),(1619,2312442301262406305528384630046738),(1626,517972787999858726),(1631,1974318),(1639,7932775542222855159840),(1640,16106659873),(1641,12953460782),(1644,968375087236792473),(1655,124806650757288),(1663,1116992770998689846),(1669,515037464498629473723766390814),(1672,12886147105),(1694,12886179873),(1704,963870386016215063),(1709,69518842685763405895426071),(1711,1035926881885814886),(1712,9150620988537844391975),(1714,40686628233247),(1717,391843957598109727),(1733,544971292731113504),(1747,126456722931745),(1773,7121235932301658308630),(1782,13282196221657587449894),(1784,544965794837422121),(1786,106114684526649),(1796,8117414155484147163276),(1797,15053083652733704405030),(1798,2434144198313054525625848377425954),(1805,136354072559709),(1808,66526292213789),(1810,391843407305375775),(1812,85215305531423),(1813,9187527987488173162550),(1822,517963990765395997),(1825,9187577548526832779416),(1826,7896026202245907611679),(1827,100059182391311),(1832,463901001410535438),(1836,4243233078744013266991),(1842,1080983767805583387),(1843,3154403342),(1851,544971293066715168),(1853,8043744286519219970071),(1861,66528171712568),(1897,4243233079294842822703),(1919,10470228001),(1920,131956831084615),(1925,16107405405),(1928,136902151053469),(1929,106115221553309),(1933,1117024659184517152),(1938,864726315981602838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570493 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x4a12ec3550025 0xe3c00942138426 0x86010801284c3 0x4a11ac2350025) (w 0x54379426395c2 0x5e60bc801284cb 0x4a134c38b0025 0x2d8c009426b9506)) (q (w 0x9c65b5801284df 0x4a13dc0150e91 0x2e3c009427d9202 0x886110801284ff) (w 0x4a140c4270025 0x7cc00942838672 0x88e00a822283e7 0x12ba0bdc17b0025))) (q (q (w 0xc40094285802a 0x96600a82588063 0x852009c3590025 0x540464215802a) (w 0xa1e00a8ca6811b 0x3ca03fc01500fd 0x60c45b4015802a 0x17240fe897c81e7)) (q (w 0x8ec0d8859705da 0x51c2bf817301a6 0x6c6322847d08e6 0x279c5c183670e55) (w 0x6c43dc8f0b1286 0x22c40be82c70cae 0x20f440388a310ce 0x940c180f30fb2)))) (q (q (q (w 0x3ce01289610492 0x2d405b8b330d11 0x1943dc41b181de 0x34c40388a310ce) (w 0x940798075027a 0x9601289610306 0x1d63ed80d7129d 0x123c26a8f010a75)) (q (w 0x1f6407c8a0f027a 0x53403a8037107a 0x1d601281830bb2 0xb8c52189db013d) (w 0x1f412d409f89ea 0x1adc4e1858c81af 0x290c59d84f5013e 0x15e42328416813f))) (q (q (w 0x10d40ac818b1232 0x43c49e87e90a52 0x17b41698515000a 0x3ce27a80fd129e) (w 0x77a087c0250061 0xf3c73b8867032e 0x1f620c5c21f01fa 0x62c09e8197941e)) (q (w 0xd320c5c037107a 0x20f407c882501ae 0xb8411181d501af 0xad4206886683ab) (w 0x35c3ec423b879e 0x63417081d50476 0x14fa06bc0fd0222 0x16e11181a500b6))))) (q (q (q (q (w 0x20d441680650f4d 0x34c02d81970fc6 0x66c01b80d7027a 0x176403a810f0316) (w 0x1ef202dc0250306 0x329463b85530472 0x9bc26a85ef1346 0x1d60a680d9091e)) (q (w 0x6b403a815d03cd 0x16c0c1802b01ca 0x3e44054025804a 0x34c108843f091e) (w 0x5340128d3d1b4e 0x16c0c1805f01ca 0xae0228876804b 0xb84083836b0691))) (q (q (w 0x34c108811101f2 0x9401586231a7a 0x9602d805f01ca 0x944b080670445) (w 0x22d2012c11900b6 0x24842a987dd0afa 0x1a0a015c0371346 0x22d202dcb3319fe)) (q (w 0x32fc012407597de 0x35e73b883c804b 0x1b142ad8b090141 0x175c0be8a7f05ca) (w 0x20f45b087a512de 0x35c40388b1112a 0xb8408640a1916e 0xfc3dc80ed12de)))) (q (q (q (w 0xe0201fc8bf0306 0x154c26e81651cf6 0xae01980e50056 0x60c00888bf007e) (w 0x22fc0508866807f 0xfc4338cd10143 0xfe01281830492 0x60c02b804f0f71)) (q (w 0x60c008802b043e 0xf3c07e402b843e 0x3344433821f01ae 0x9401f802b10ce) (w 0x4a401880368057 0x123201fc0250056 0x394019878d0a7e 0x9bc0ff85ee81af))) (q (q (w 0x22fc06b896101b2 0xae015803f035a 0x67c77f812f00e1 0x258406bc27f009e) (w 0xf2015c02b007e 0x1f6441e8031141e 0x25bc4958894807b 0x94015813d0022)) (q (w 0x30c05080c30492 0x334c140403f804a 0x15c3dc80ed038e 0x60c01f8011117e) (w 0x1f146c587c8807f 0x60c01f80a080af 0x176401e403f804a 0x4f4012803f0306)))))) (q (q (q (q (q (w 0x40c44a403d8056 0x6bc40388b10fb2 0x39409e88bf0aa6 0xae0158025007a) (w 0x5f445b814704b1 0x60c0c9814b029e 0x209425d8580807b 0x167401e803709ba)) (q (w 0x1f6441e889514fe 0x16744f78ab2807b 0x228c45b81471212 0x10c2a8811b100e) (w 0x283c07c882502ea 0x60c41e8031006e 0x96012803d0fb2 0xac03381b910cd))) (q (q (w 0x1b82012c211004a 0x92015c5e70bca 0x32fc08c4025997e 0x6140b74025804a) (w 0x22bc44287f1027e 0xc9c209403d8fee 0x1f3a01fcadf061e 0x10e3ea87d7017e)) (q (w 0x1e9a033c0570fb9 0x1f1441d883313e2 0x2194220885c8143 0x1eec0f440bf8f92) (w 0x2d442a240c389f6 0x3f61ca841281b3 0x3c6a012c6910049 0x31e42e241039e16)))) (q (q (q (w 0x165c0558bc30992 0x95c14182410cf6 0x71c11c8f1304a6 0x1c005809101da) (w 0x2e054800f05ae 0x94c007ceff0205 0x2a42f7812f061e 0x2ac005800e8157)) (q (w 0x9405485ef025e 0x512005c025038a 0x6c0d282670aaa 0x14fc20981ad03be) (w 0x3c4409782d715da 0xa62007c0370736 0x165c354801b8a96 0x1ab42c98c0b0852))) (q (q (w 0x302c64240ab8b2a 0x30dc00d89d30db2 0x4bc32680ab001e 0x2a42f7839b1e22) (w 0x2e01281c50016 0x13c63c8eff0275 0x2f0c01b812f0a7e 0x98c0038111018e)) (q (w 0x5fc08885790cf6 0x72461f401b8016 0x6408840a98732 0x390a00cc00b0036) (w 0x2a40078189159a 0x3040638bc30736 0x4442bc80070cf6 0x6e0bf824b04c6))))) (q (q (q (q (w 0x326403c80d9001d 0x31c0b58aed035a 0x67c13181110af2 0x2c00c801b009e) (w 0x3e409b400b804a 0xdc435882d0aa6 0x663f68866801f 0x1f640c387a51ad5)) (q (w 0x6a404681a68037 0x940058018809f 0x1e617080fe8033 0x64072801b00bd) (w 0xd1a00cc00b004a 0x13a00dc2e506c6 0x1f6440386350f5a 0x6ec0a4802c8157))) (q (q (w 0x2ac060c17d116e 0x22c40c388670036 0x9440388a3107a 0x258400c86b90016) (w 0x92403c400b8016 0x6e1cf846c8033 0x2a03cc795006e 0x399c02740c78cc6)) (q (w 0x22206cc08b009f 0x39dc36286c708b6 0xd941a340ff86d6 0x178c0f1410385ca) (w 0x173c76981ed1046 0x6c407a8255049a 0x6a47338985009e 0x22c083c2030206)))) (q (q (q (w 0x382a08cc025021f 0x3d4117825503e2 0x6a472889850362 0x22c08dc2030bf2) (w 0x46440780751176 0x13cc2724119804a 0x18643b187670ea6 0x1b14343850908b6)) (q (w 0x7ec1a1834513ba 0x1b12094c0f50d3a 0xab4068836d045e 0x4a609481030556) (w 0x20940d381b101ea 0x22bc44d87ff0352 0x46445a808b0d3a 0x11c1214119804a))) (q (q (w 0xb1c32280ad0cae 0x110c0684047930a 0x1a1408182ed008e 0x25241018823130e) (w 0x1f544ba87dd0fae 0x9408c87bf0fa2 0x1b8c250885a815b 0x2f413d8319103a)) (q (w 0x81400f8c70817b 0x6a40d380af017a 0x391c05ec4530d0a 0x2ccc4208cff1076) (w 0x20d441c87c500b6 0x9406380ad0fc6 0x209407480788207 0x173c08d40798352))))))) (q (q (q (q (q (q (w 0x11a027ce67009e 0x22c027404781a2 0x46601286b9009f 0x13cc0cc85711121) (w 0x2e5c5c681c300e6 0x102c20783cf07ca 0x184c1b0839d184a 0x151460586d10daa)) (q (w 0xdc3ca81810ade 0x357c07180f501d2 0x1e40d48825034e 0x46444d87ff004a) (w 0x68203cc0250116 0x39444c2822f049a 0x133c09084708233 0xdc31f86530cf2))) (q (q (w 0x31b462984bf097a 0x184c22a88150232 0x1f5c4a48ed3130e 0x1e43df87d10faa) (w 0x40c35c8025018e 0x54408640798016 0xc64205882d018f 0x1a8c34282e10366)) (q (w 0x1cc441a82750a4a 0x46e3f182050006 0x115411781f1168d 0x31c465a82ab003e) (w 0x49c5bf8b8c8243 0x147c36c882d06c2 0x46c0f6857b1c56 0x6c40578121040a)))) (q (q (q (w 0x1f8c35c81a9034e 0x2ccc41c80df106a 0x1f143318e471076 0x2c012810300f2) (w 0x9dc42f870e80f3 0x39444c284070456 0x6b472882b50832 0xb9404580df86c2)) (q (w 0x80c1a5834d03a6 0x94072805f01f2 0x22d41b089a48207 0x12ac4d584190f2a) (w 0x369c0b48d5f05b2 0x3940d6800b0206 0x39643eb410380f2 0x17c08187d50cc6))) (q (q (w 0x2c012807901ca 0x9405588b08017 0x92413f4079907a 0xbb404280468157) (w 0x22dc4b781071046 0x201c45188bf02fa 0x3942023c8b1062a 0x21c07e82b5122e)) (q (w 0x22fa023c0471162 0x3044334103821e 0x40c35c88071146 0x11c45883150406) (w 0x9403c883d0fb2 0x3bc11340478016 0x2ae05588de80f3 0x30604382dd01f9))))) (q (q (q (q (w 0x11a07ec08701f9 0x7ec11b41038cc6 0xaac0d4824d04aa 0xc54012808b0552) (w 0x5da083c89b0ffe 0x5042b787b50386 0x3a41d880370f2a 0x6a441281a701c6)) (q (w 0x1e435a410f8ffe 0x2e345c2810f0546 0x41c15a80fd10c6 0x940058315015a) (w 0x22bc3ea889b0ffe 0xda429e40798206 0x1f24083c40f06c2 0x184c63680c1006e))) (q (q (w 0x22c3eb8ed318e2 0x1e4101800b1ca2 0x11c08180ad004a 0xae415b8e0c808f) (w 0x1efc3e889490f92 0x11c15a80fd009e 0x2c18a80ad0d72 0x9403c82030206)) (q (w 0x9340d88524808f 0xaa415581a904aa 0x20b415b8524809f 0xc5435c80fd0242) (w 0x1e615a88350fc6 0x210402d8cff0179 0x13c0d880af00f2 0xc5472381a9034e)))) (q (q (q (w 0x1f1441c88350fc6 0x40c023883b1666 0x1052023c00b004a 0x369a027c087037a) (w 0x1f5202dc02510e6 0x17c012805b0156 0x2c02381ad009e 0x74c60380de80b7)) (q (w 0x80c6b5834d080e 0xc5401280f91b4e 0x6b4027805f01ca 0x5da03cc00b008e) (w 0x36c3ee82cb0ae6 0x14fc69e8e8b0132 0x80c203834b01c6 0x13c03c87d50f92))) (q (q (w 0xcc0d6800b004a 0x16c023805f01ca 0x11e4fe87c48017 0x13e0128e290015) (w 0x34202dc6630fb2 0x1a74411868505da 0x115440a89850232 0x1e6769820318e2)) (q (w 0x1e425e826b0439 0x31c422187d10f7e 0x25243ec80250406 0x13c3ea805b0fae) (w 0x222c00f834a8133 0x1f443df811900f2 0x80c6388455102a 0x41c03340799da6)))))) (q (q (q (q (q (w 0x12fc01b86450542 0x184c4a4807918da 0x80c3eb8c711da6 0x13c04c87c90faa) (w 0x4f4023802500b6 0xaaa023c0250016 0x19a4023404f8f5e 0x2e141b189e680b7)) (q (w 0x11f423c83b103fa 0x15bc2a384371aca 0x13c45188b70f32 0x3a407780e31cce) (w 0x31c2f7404f81ea 0xaa415a80fd007e 0xfe104811f0492 0xfc73281cb0f31))) (q (q (w 0x4f40278867146e 0x3a44128037034e 0x94023805b0352 0x4a201fc0250116) (w 0x228c45b88bf16c2 0x3d40778e670be2 0x940d388250352 0x16c023803f0116)) (q (w 0x344156403f804a 0x16e1b18343009f 0xfa033c479199d 0x19943ec80470cca) (w 0x3d4279403f808e 0x2e040da407983c6 0x29c02340998ff6 0x2e04064403f807e)))) (q (q (q (w 0x2ae54d825e808f 0xdd415b826d1482 0x1eb43cc84971762 0x1c5c43388a3100e) (w 0xfc012866900d2 0x3060da82fc815b 0x31e45f82791702 0x219c40388a30f5a)) (q (w 0xfc0128069015a 0x69c025818e815b 0x221c4588c05092e 0x9440388a30f5a) (w 0x2b63ec80ad0cd2 0xe4421986070041 0x1a3c2a587990a8e 0x1e62064c8a30e3e))) (q (q (w 0x1c7c34780c90212 0xab2064c4c31146 0x4c41248001041a 0x619e857f04a2) (w 0x228c2058a9b0191 0x1a443382b9100e 0x181c2a340c9804a 0x3462b784330212)) (q (w 0x84068826d0f31 0xadc15c80c906c2 0x219c40388a3004a 0x228c012812700d2) (w 0xb42064c06910ce 0x82409e8b2d0082 0x221c1c2849713fa 0x1063d688071146))))) (q (q (q (q (w 0x1e6405787f904bd 0x1c5c24b81a913fa 0x228c01280c902fa 0x10406388b7100e) (w 0x228c40387ad10ce 0x2b4012803f00d2 0x2b605e86828083 0x1994020c0410fb1)) (q (w 0x5bc3b580cc817b 0x7c41c882e10eaa 0x814010835f0006 0x2cc057812103f2) (w 0x2fcc4fe849701c6 0x217c4328863134e 0x1ae40348c070fd6 0x3dc01e80528007))) (q (q (w 0x22144578497087e 0x2ac205403d8166 0x1ed2029c4c304da 0x1c8437a88910002) (w 0x58422081eb0e12 0x5c06a888304ba 0x226c45780530f2a 0x27f45f980b301c6)) (q (w 0x399c5d882b9056e 0x1e5a000c08b0cc6 0x2bc29240ab80a6 0x2ac2e783e5005a) (w 0x399c15c82b70166 0x39c13d402d8816 0x227c08b8791015e 0x31e05985e103c2)))) (q (q (q (w 0x2bc01081f90241 0x2ac01685cf06c2 0x2cc35c833d018e 0xae415b89fd17e6) (w 0xb60458e671762 0x45c60987770079 0x84170806f03f2 0xb400b839101aa)) (q (w 0x27f40718e670002 0x6045866317e6 0xbc15b82b91711 0x1c54106804e802f) (w 0x192a016c2b9170a 0x2c3c38680210eca 0x103c1f383e506c2 0xa017c6b9081a))) (q (q (w 0x9405e86630002 0x308a000c041007e 0x21745fa84790b3a 0xab431e86848007) (w 0x7c00e812d1aca 0x765c2802d0e5e 0x7200fc1150559 0x25ea00ec08b1cce)) (q (w 0x21419880bb0172 0x1a1a016c1a50352 0xcc201ec0b5016e 0x269c056404f810a) (w 0x21ac34e866310ca 0x301c3f5885f10c6 0x10401f8069067a 0x1be00080bd004a)))))))) (q (q (q (q (q (q (q (w 0x109428586590e99 0x1cbc096897b09ca 0xae45c68b850e86 0x2e047338279056e) (w 0x149438c801e810b 0x399c13c82b7170a 0x14bc2fa86c2803f 0xab4096897b0d0a)) (q (w 0x53c024872f010a 0x69c13c801f170a 0x7e016803d1702 0x1ccc34281b30815) (w 0x14940f686a307ca 0x2bc15b8121040a 0x22ec45a807504f2 0x2cc0458e671156))) (q (q (w 0x9e2016cbf313fa 0x399c44d88af003a 0x2fcc4fe80b30116 0x7c2e780ac803b) (w 0x9ea00fc69d1cce 0x45c65a80af040a 0x7c2f185e1113e 0xb434e8b81003a)) (q (w 0x2fcc4fe8e670166 0x2f403786630116 0xfc19e80250002 0x18408840018082) (w 0x77200ec48f0b2a 0x1e7c13089e706c2 0x7406780d30eae 0x7603487c90412)))) (q (q (q (w 0x743e78c6709b5 0xd4434182e109aa 0x1f443df89490fae 0x10433180bd0faa) (w 0x7e000803f004a 0xb1c1b086dd0815 0x37b40fc829f0042 0x1ae4351870d0eca)) (q (w 0xb601782b9056e 0x1354150801d0085 0xd44341801f05c2 0x1f5c4a4802f005a) (w 0x1f443df80410cc6 0x9401f80690f92 0x7600080bd0faa 0x30200fc6f905f9))) (q (q (w 0x1a43e487d10f7e 0xf9c1bb801e805b 0x2e04016840d081e 0x1a43e487d10f7e) (w 0x743ee8025007e 0xcc00740018002 0xcbc71e87b8801f 0xad46fa401d81ca)) (q (w 0x92417082a90692 0x299c09e80d704a6 0x7407280f90116 0x1c2007c05f001e) (w 0x7da00ec1ad0436 0x34c0228b2d02ae 0xcc433811d0412 0x7e01280010cd2))))) (q (q (q (q (w 0x7ca016c0bf01c9 0x9f400e81cb14e6 0xb451b802f835a 0x3c00f80010cd2) (w 0x6e40128001003e 0x26cc00e400f8002 0x6b477f82dd025e 0x3e332800e803f)) (q (w 0x200fc26b003d 0x2c09e8025012a 0x1a4433400f801e 0xb600081b9001e) (w 0xb2010c3910041 0x79409c402d8cca 0x38c2a583910042 0x26c3f88b5f0c46))) (q (q (w 0x6b46d38d111266 0xcc072887f00d2 0x2440c880a4807b 0x182c00381d10076) (w 0x11cc2c9899b0452 0x34c5fd8c030992 0xcc0d68d3d1a22 0x9404580e5087e)) (q (w 0x1a4000802d1b4e 0x399c01e4007801e 0x3c016808b000e 0xba003c001004a) (w 0x592007c1ad15da 0x4f406987cf095a 0x1f22016c0e50066 0xbe003800119a2)))) (q (q (q (w 0x31c43eb403b8cca 0xf6010866303f2 0x100c26a82c9036d 0x154c4ee8165149a) (w 0xb4005803d0fba 0x34f43e4803318da 0xec3ea802f1a22 0x2e00080e5000e)) (q (w 0x6b413e8aed0039 0x1052016c1ad08c2 0x12ac1b08c11010e 0x5a43ee81ab13ba) (w 0xb43ee85530fb2 0x1a402f80e5035a 0x600080070016 0x20b2003c43f0265))) (q (q (w 0x2e3c487c916f6 0x69c071813d0469 0x22c000802517e6 0x2fcc012402f804a) (w 0xf600080308077 0xfe3be83690f89 0xf2020cd110015 0x80c1a540438cc6)) (q (w 0x9401d87c50faa 0x11401d803e808b 0x344402080430a7e 0x5201fc669004a) (w 0x1162078041856e 0x1da024c24902f5 0xfe01f8d11005e 0x2e688800b0049)))))) (q (q (q (q (q (w 0xc600086650061 0x17b44a7824f0ce5 0x1be29f803a80c3 0x52018cd110062) (w 0x1fec15b82b900b6 0x356c3c8877f0f2e 0x2fcc07780e901ea 0x56012808b0002)) (q (w 0x1c6013855d1065 0xfc00080150f0a 0x1bc018800b1a22 0x5c54340159a22) (w 0x344401287d10f7e 0x543be800b0f8a 0x5c10780528017 0x1f443be87c906ea))) (q (q (w 0x2c012802f0f7e 0x224204400b9a22 0x5e0468192802b 0x15a018c36700b5) (w 0x943e887bf0082 0x11201fc7c50002 0x94455880f1ac2 0x3a401d40418002)) (q (w 0x16e33187d900a7 0x1f6402d80d90f29 0x198c01286690c6a 0x2c3318069107a) (w 0x1e003802480b7 0x20f433280530f31 0x2c03486651652 0x104c16c857880a7)))) (q (q (q (w 0x311406e86cf042e 0x18427a87db1676 0x186134809700d2 0x38c158859d00cd) (w 0x714034806117e6 0x9402985d90002 0x3914005805b0022 0x46012800b00d2)) (q (w 0x4343e78c670249 0xd2c170853f0fb6 0x77c20983610be6 0x1f5410185d90002) (w 0x9400580690f8a 0x71404b80111926 0x16c005800100a6 0x125c0eb4011804a))) (q (q (w 0x1e443ce82b100c3 0x35440748e67013e 0x1a42ec80010076 0x19e012808b0016) (w 0x1e145f980711aa1 0x9402d800100ce 0x2c034801100a6 0x281404f82ae80cf)) (q (w 0x176403387d50fba 0x402d801100a6 0x22008c00b00d2 0x1fc012405384e2) (w 0x55c0cf405b8002 0x3e007802c80cf 0x17c33480b10f19 0x3bfc007826b00d2))))) (q (q (q (q (w 0x376a016c00b0022 0xb84040857905ae 0x4012802d0442 0x1a4019853f00be) (w 0x3bfc007865101da 0x882005c00b0022 0x92008c081010e 0x20f401e8037115a)) (q (w 0x3ac0e08324805b 0x4005887d09ea 0xdc07c803a80df 0x1d601e883d00e3) (w 0x218c03bc0f900b5 0x389401b407f905a 0xdc00b805a8103 0xb401787d8802f))) (q (q (w 0x217403f8016805b 0x943f5882d10c6 0x1fe04c82fc802f 0x23cc2f181d3050d) (w 0x2102042c2030a0a 0x1fe3f1883500fe 0x16c45a87df1121 0x198c016408d81f2)) (q (w 0x40408281d88123 0x4d404840958016 0x9401e8080812f 0x129c2dd403d8cca) (w 0x1f6c06281db032a 0x2c43e84f501d6 0x3ca040c00102be 0x2040b180c5173a)))) (q (q (q (w 0x2c43e80eb0fb6 0x17640af819b0afe 0xf403880998002 0x8544fe409b812e) (w 0x9c01b80a71072 0x26c3f18835105a 0xa013c001004a 0x5c431805b01c6)) (q (w 0x11404580308007 0x26b43fa889312ce 0x3d42a284d50056 0x401d80e301de) (w 0x30dc005856f004a 0x7bc0268984802f 0x22c4fe8d651122 0x12c1d840318b3a))) (q (q (w 0x1fec6b28e67170a 0xac5c1808b13fa 0x3d42a384370062 0x15bc01d80e301de) (w 0x5c0b980250016 0x9c01e80970006 0x564704400380e2 0x8c050813d00e6)) (q (w 0x2c00d81930af6 0x5e000819b1066 0x5c01b8e470195 0x20f441c80251066) (w 0xc053883b0bb2 0x1f64001c097004e 0x31b40b640178cca 0x1f4404c8037057e))))))) (q (q (q (q (q (q (w 0x14244ef401b8002 0x115c1dd829b0c6e 0x1f3c63384711436 0x124c3b48ded0036) (w 0x6ec05181e30df2 0x1141b0836706c6 0x5c3ea82030fb2 0x1f443e487c50fae)) (q (w 0x9435c80030f7e 0xe04b800b0002 0x1fac60380611e49 0x384435401790be) (w 0x21ac00b885c8037 0x8e3328074802f 0x16c142836b1169 0x9400080f90036))) (q (q (w 0x14d421e86428037 0x6dc09384d5171a 0x165c3d38b81009e 0x3842e38a2501e2) (w 0x20b442088391242 0xdc00d87e3106a 0x942ec8001013e 0x6e0018023012e)) (q (w 0x6c00180170049 0x2e0c1b38078802f 0x10402d81bb0326 0x203c45d88991c36) (w 0xdc01288ab116a 0x24340d44027811a 0x2244023815a8057 0x92018c89b0ffe)))) (q (q (q (w 0x3d40188001010a 0xadc15c802b01de 0x9c1b58d8b1cee 0x6c00b808d006e) (w 0xc0118097004a 0x5c03f882c802f 0x1bf200bc003004a 0xa7c15b80ff0dba)) (q (w 0x15c23481fb0406 0x943e887bf007e 0x1f7437f87c50f92 0xc00b80970fae) (w 0x42403681668007 0x5e00081430016 0x27420585331269 0x23dc2ec82190462))) (q (q (w 0x59c11a8b1306c2 0x2f1c0848cd9161a 0x6e00081430016 0x249a011c02f0005) (w 0xa2420682b500d6 0xf3c005800100b2 0x4f4032822c804f 0x1c0c0098027047a)) (q (w 0x2c06a83910042 0x1f443df80010286 0x1243cf40138f92 0x5c3e68e2102e2) (w 0x1f5c3e880010afe 0x6c3e640178fba 0x1f3c3ee8a1b0aa6 0x8c3e48013002e))))) (q (q (q (q (w 0x23c001c0970006 0x4c0038da68027 0xc072805f01f2 0x1f41398d0a802f) (w 0x1f643468c5316aa 0x17646d3819b02be 0x6b400580d30026 0x5c4ad80011a7a)) (q (w 0x9400180e500be 0x20c0aa401b812e 0x2d5426f852f15f2 0x21842cf8479000e) (w 0x1efc69e817312b6 0x24cc04b802501ca 0x4c6d38c670006 0xc02f80170036))) (q (q (w 0x37c400c8050800f 0x1b7c4fd84590112 0x34c02a8409079e 0x1b2400080250afe) (w 0x154c36386a70d4a 0x95407d823e8027 0x1441a580b50256 0x401281fb1be2)) (q (w 0x116446780148033 0x34f4009893316e6 0x6436487c90fa2 0x1bfc2a986c70d4e) (w 0x1c31180170f7e 0x25c4ad802500be 0x992009c00301ca 0x6ec479834b016a)))) (q (q (q (w 0x1a9c00c80130406 0x1f2437f85530d8e 0x188c00b87bf0fa2 0x394000805f000e) (w 0x25c012800312b6 0x48c4b28094800f 0x7e415a8167039a 0x401282ad0552)) (q (w 0x73a009c2490016 0x2c0008213071a 0x8cc1058a2c802b 0x2c012805d02f2) (w 0x73200bc00102f6 0x289c1c680150126 0x1c0bd81f50016 0x469e8097004a))) (q (q (w 0x81c00b40158006 0x54009807d0116 0x6b469e800702f6 0x25c00080250006) (w 0x15bc0d180808007 0xc00580010396 0x86c0088cee800f 0x7240008025025e)) (q (w 0x1c04f800b0006 0x1e001800100d2 0x8943d988c11049 0x9f45a68aed0436) (w 0x724012800f073a 0x32008c00b0006 0xc00080cf04de 0x2f340df8052801b)))))) (q (q (q (q (w 0x94097821b001a 0x2c00181c90002 0x2a407686708027 0x3418f86750072) (w 0x2f34067826f00ce 0x72403480010226 0x4a006c00b0006 0x1a400380370022)) (q (w 0xc01286690412 0x1ecc03b8d5e800f 0x9f410d8225006e 0xe740378a6915da) (w 0x7240038069001e 0x672007c00b0006 0x4600081530186 0x91c09c846b0c59))) (q (q (w 0x2c01282010052 0x1ea00ac00300d2 0x2416b80151e26 0x72400280350eba) (w 0x32002c00b0006 0x5fc13780050022 0x2e6a002c0030002 0x4bc00e8009810e)) (q (w 0x34c00580030392 0x10c003800f000a 0xc048801f0122 0xe7458881c4800b) (w 0x4c001800b004a 0x940e480050412 0x1600380030016 0x4bc10d80090489)))) (q (q (w 0x1e00580030392 0x1a004c00304d6 0x42c4e54007800a 0x9bc08686bd05c2) (w 0xc33a81c90002 0x39407c80630016 0x24016803300be 0x3b4002802500d2)) (q (w 0x243ec8003000e 0xa 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h39 h48 h55 h56 h59 h61 h62 h72 h79 h95 h97 h103 h112 h119 h123 h125 h126
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u119 Z3250 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2570493 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4006,(R u1 Z8 1),(R u1 Z8 1)⟩,Z934,Z1617,Z2623⟩,⟨⟨(R u39 Z315 39),Z4117,(R u39 Z315 39),(R u39 Z315 39)⟩,(R u18 Z1089 18),Z1877,Z2932⟩,⟨Z541,Z1271,(R Z2114 u97 97),Z3427⟩,⟨Z703,Z1421,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3921⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4028,(R u65 Z115 65),(R u65 Z115 65)⟩,Z970,(R u34 (R u1 Z1668 1) 34),Z2681⟩,⟨⟨(R u72 Z399 72),Z4144,(R u72 Z399 72),(R u72 Z399 72)⟩,Z1132,(R u34 Z1922 34),(R u62 Z2971 62)⟩,⟨Z598,(R u18 Z1303 18),(R u98 Z2157 98),Z3506⟩,⟨Z729,Z1441,(R u62 Z2335 62),Z3941⟩⟩,⟨⟨⟨Z194,Z4048,Z194,Z194⟩,(R u82 Z1010 82),(R u39 Z1764 39),(R (R (R Z2722 u55 55) u61 61) u181 181)⟩,⟨⟨(R u65 Z440 65),Z4165,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u72 Z1211 72),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3091⟩,⟨Z620,Z1344,(R (R Z2217 u111 111) u123 123),Z3632⟩,⟨(R Z798 u8 8),Z1490,(R u48 Z2450 48),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4072,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1052,(R u98 Z1827 98),(R Z2804 u126 126)⟩,⟨(R Z510 u66 66),Z1235,Z2080,(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190)⟩,⟨Z653,Z1394,(R u48 Z2241 48),Z3774⟩,⟨(R u18 Z898 18),(R u62 Z1510 62),(R u34 (R u18 Z2551 18) 34),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4010 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,Z938,(R (R (R Z1628 u31 31) u64 64) u160 160),(R u119 Z2632 119)⟩,⟨⟨(R u39 Z319 39),Z4121,(R u39 Z319 39),(R u39 Z319 39)⟩,(R u82 Z1107 82),Z1898,(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨Z548,Z1280,(R u34 Z2119 34),Z3449⟩,⟨Z711,Z1426,Z2309,Z3925⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4032,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z974 18),(R u98 Z1735 98),Z2692⟩,⟨⟨(R u72 Z403 72),Z4148,(R u72 Z403 72),(R u72 Z403 72)⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),(R u98 Z1937 98),Z2989⟩,⟨Z604,(R u82 Z1319 82),(R u98 Z2163 98),Z3545⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),Z1447,(R u48 Z2342 48),Z3945⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4055,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1023,Z1781,(R u119 Z2738 119)⟩,⟨(R u65 Z447 65),Z1215,Z2011,(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z630,(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R Z2222 u111 111) u123 123),Z3639⟩,⟨(R u72 Z820 72),(R (R Z1497 u95 95) u125 125),(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R u72 Z276 72),Z4076,(R u72 Z276 72),(R u72 Z276 72)⟩,Z1063,(R u98 Z1837 98),(R u127 (R u119 Z2843 119) 127)⟩,⟨Z518,Z1247,Z2089,Z3317⟩,⟨(R Z665 u79 79),Z1400,Z2253,Z3800⟩,⟨(R u82 Z903 82),(R u62 Z1516 62),(R u98 (R u82 Z2577 82) 98),Z3986⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4014,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z951,(R Z1653 u95 95),(R Z2644 u123 123)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4127,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R u82 Z1114 82),(R (R Z1904 u97 97) u103 103),Z2958⟩,⟨(R Z560 u79 79),Z1286,(R u34 Z2132 34),Z3491⟩,⟨Z717,Z1430,(R (R Z2325 u111 111) u125 125),Z3932⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4039,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z985 18),(R u98 Z1740 98),Z2697⟩,⟨⟨(R u1 Z411 1),(R Z4154 u56 56),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u119 Z1168 119),(R u98 Z1944 98),(R Z3012 u126 126)⟩,⟨Z611,(R u82 Z1328 82),Z2179,Z3559⟩,⟨Z780,Z1464,Z2362,Z3953⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4060,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1037,(R u34 Z1800 34),(R Z2751 u125 125)⟩,⟨Z455,(R u72 Z1222 72),(R u72 Z2056 72),(R (R Z3118 u123 123) u128 128)⟩,⟨Z634,Z1370,(R u48 Z2228 48),Z3670⟩,⟨(R u18 (R u1 Z836 1) 18),Z1501,Z2511,(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z283,Z4088,Z283,Z283⟩,Z1072,Z1850,(R u119 Z2891 119)⟩,⟨Z525,Z1256,Z2096,Z3323⟩,⟨(R Z670 u79 79),Z1406,Z2265,Z3848⟩,⟨(R u82 Z910 82),Z1532,Z2594,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4023,(R u1 Z100 1),(R u1 Z100 1)⟩,Z963,(R (R Z1657 u95 95) u128 128),(R Z2670 u56 56)⟩,⟨⟨(R u72 Z385 72),Z4131,(R u72 Z385 72),(R u72 Z385 72)⟩,(R u82 Z1121 82),(R u34 Z1911 34),(R (R Z2964 u123 123) u125 125)⟩,⟨(R Z590 u140 140),(R u18 Z1293 18),(R u98 Z2148 98),Z3498⟩,⟨Z721,Z1437,(R u48 Z2330 48),(R Z3936 u56 56)⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4044,(R u72 Z184 72),(R u72 Z184 72)⟩,(R u82 Z1000 82),(R u39 Z1751 39),Z2707⟩,⟨⟨(R u1 Z423 1),Z4159,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1187,(R u39 Z1959 39),Z3071⟩,⟨Z616,(R u82 Z1334 82),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3582⟩,⟨(R u48 Z787 48),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R Z2379 u112 112) u126 126),(R Z3957 u56 56)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4065,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1044,(R u34 Z1811 34),(R Z2776 u56 56)⟩,⟨Z489,Z1226,Z2067,(R (R Z3122 u123 123) u128 128)⟩,⟨Z643,(R (R Z1390 u95 95) u123 123),Z2233,Z3706⟩,⟨(R u82 (R u65 Z862 65) 82),Z1506,(R Z2537 u97 97),(R (R Z3977 u56 56) u79 79)⟩⟩,⟨⟨⟨Z293,Z4097,Z293,Z293⟩,(R u18 Z1081 18),(R u39 Z1866 39),(R Z2911 u128 128)⟩,⟨Z531,Z1264,Z2106,Z3328⟩,⟨(R Z697 u142 142),Z1413,(R Z2272 u112 112),Z3868⟩,⟨Z917,(R Z1548 u126 126),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4007,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z935,Z1618,(R u119 Z2626 119)⟩,⟨⟨(R u39 Z316 39),Z4118,(R u39 Z316 39),(R u39 Z316 39)⟩,(R u18 Z1094 18),Z1886,(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨Z542,Z1273,(R Z2115 u97 97),Z3445⟩,⟨Z704,Z1423,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3922⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4029,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z971 18),(R u34 (R u1 Z1669 1) 34),Z2682⟩,⟨⟨(R u72 Z400 72),(R Z4145 u56 56),(R u72 Z400 72),(R u72 Z400 72)⟩,Z1135,(R u34 Z1924 34),(R u62 Z2972 62)⟩,⟨Z599,(R u18 Z1305 18),(R u98 Z2158 98),Z3517⟩,⟨Z735,Z1442,(R u62 Z2337 62),Z3942⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4050,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1011 82),(R u39 Z1765 39),(R (R (R Z2724 u55 55) u61 61) u181 181)⟩,⟨(R u65 Z441 65),Z1212,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z621,Z1349,(R Z2218 u111 111),Z3633⟩,⟨(R u72 Z814 72),(R Z1494 u95 95),(R u48 Z2453 48),(R Z3963 u79 79)⟩⟩,⟨⟨⟨Z244,Z4073,Z244,Z244⟩,Z1057,(R u98 Z1828 98),(R u127 (R u119 Z2834 119) 127)⟩,⟨Z512,Z1236,Z2083,(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190)⟩,⟨Z654,Z1395,(R u48 Z2242 48),Z3793⟩,⟨(R u18 (R Z900 u2 2) 18),Z1512,(R u34 (R u18 Z2557 18) 34),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4011,(R u65 Z28 65),(R u65 Z28 65)⟩,Z940,(R (R (R Z1629 u31 31) u64 64) u160 160),(R u119 Z2633 119)⟩,⟨⟨(R u39 Z320 39),Z4122,(R u39 Z320 39),(R u39 Z320 39)⟩,(R u82 Z1108 82),(R (R Z1899 u97 97) u103 103),Z2946⟩,⟨Z554,Z1282,(R u34 Z2122 34),Z3473⟩,⟨Z713,Z1427,Z2320,Z3926⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4034,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z981 18),(R u98 Z1736 98),Z2693⟩,⟨⟨(R u72 Z404 72),Z4149,(R u72 Z404 72),(R u72 Z404 72)⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),(R u98 Z1938 98),Z2994⟩,⟨Z605,(R u82 Z1322 82),Z2166,Z3546⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),Z1452,(R u62 (R u48 Z2343 48) 62),Z3946⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4057,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1025,Z1792,(R u119 Z2739 119)⟩,⟨(R u65 Z449 65),(R u72 Z1216 72),(R u48 (R u39 Z2013 39) 48),Z3111⟩,⟨Z631,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2223,Z3641⟩,⟨(R (R Z826 u79 79) u112 112),(R Z1498 u125 125),(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u72 Z277 72),Z4077,(R u72 Z277 72),(R u72 Z277 72)⟩,Z1064,(R u98 Z1839 98),(R u127 (R u119 Z2847 119) 127)⟩,⟨Z519,Z1248,Z2091,Z3318⟩,⟨(R Z666 u79 79),Z1401,Z2257,Z3813⟩,⟨(R u82 Z906 82),Z1527,(R u98 (R u82 Z2583 82) 98),Z3987⟩⟩⟩,⟨⟨⟨⟨Z88,Z4017,Z88,Z88⟩,Z952,(R (R Z1654 u95 95) u128 128),Z2647⟩,⟨⟨(R u72 Z380 72),Z4128,(R u72 Z380 72),(R u72 Z380 72)⟩,(R u82 Z1115 82),Z1905,(R (R Z2959 u123 123) u125 125)⟩,⟨(R Z564 u79 79),Z1287,(R u34 Z2134 34),Z3493⟩,⟨Z718,Z1432,(R (R Z2326 u111 111) u125 125),Z3933⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4040,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z997 82),(R u98 Z1742 98),Z2699⟩,⟨⟨(R u1 Z417 1),Z4155,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1176 u95 95),(R u98 Z1948 98),(R Z3013 u126 126)⟩,⟨Z612,(R u82 Z1329 82),Z2185,Z3560⟩,⟨(R u48 Z781 48),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2364,Z3954⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4061 u56 56),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1038,(R u34 Z1801 34),Z2753⟩,⟨Z478,Z1223,(R (R Z2058 u103 103) u112 112),(R (R Z3119 u123 123) u128 128)⟩,⟨Z637,Z1375,(R u48 Z2229 48),Z3697⟩,⟨(R u18 (R u1 Z838 1) 18),Z1502,Z2512,(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4091,(R u72 Z287 72),(R u72 Z287 72)⟩,Z1074,Z1852,(R u119 Z2892 119)⟩,⟨Z528,Z1259,Z2097,Z3324⟩,⟨Z671,Z1407,Z2269,Z3849⟩,⟨(R u82 Z912 82),Z1534,Z2597,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4024,(R u1 Z101 1),(R u1 Z101 1)⟩,Z966,(R Z1658 u128 128),(R Z2673 u56 56)⟩,⟨⟨(R u72 Z389 72),Z4141,(R u72 Z389 72),(R u72 Z389 72)⟩,Z1126,(R u34 Z1916 34),Z2965⟩,⟨Z593,(R u18 Z1297 18),(R u98 Z2151 98),Z3500⟩,⟨Z722,Z1438,(R u48 Z2331 48),Z3937⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4045,(R u72 Z185 72),(R u72 Z185 72)⟩,(R u82 Z1007 82),(R u39 Z1752 39),Z2710⟩,⟨⟨(R u1 Z424 1),Z4160,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1205 u8 8) u56 56),(R u39 Z1962 39),Z3085⟩,⟨Z617,Z1337,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3586⟩,⟨(R u48 Z790 48),Z1478,(R (R Z2381 u112 112) u126 126),Z3958⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4068,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1046,(R u34 Z1813 34),Z2782⟩,⟨Z497,(R u72 Z1227 72),Z2070,(R u62 Z3194 62)⟩,⟨Z650,(R Z1391 u123 123),(R u48 Z2235 48),Z3726⟩,⟨(R u82 (R u65 Z864 65) 82),(R u62 Z1507 62),(R Z2538 u97 97),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4099,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1083 18),(R u39 Z1867 39),Z2912⟩,⟨Z532,Z1265,Z2109,Z3372⟩,⟨Z700,Z1415,(R Z2274 u112 112),Z3918⟩,⟨Z922,(R Z1551 u126 126),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4008,(R u65 Z24 65),(R u65 Z24 65)⟩,Z936,Z1620,(R u119 Z2627 119)⟩,⟨⟨Z317,Z4119,Z317,Z317⟩,(R u18 Z1095 18),Z1887,(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨Z546,Z1274,(R Z2116 u97 97),Z3446⟩,⟨Z705,Z1424,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3923⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4030 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z972 18),(R u34 Z1723 34),Z2690⟩,⟨⟨(R u72 Z401 72),(R Z4146 u56 56),(R u72 Z401 72),(R u72 Z401 72)⟩,Z1141,(R u98 Z1932 98),(R u62 Z2977 62)⟩,⟨Z600,(R u18 Z1306 18),(R u98 Z2160 98),Z3521⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),Z1444,(R u62 Z2339 62),Z3943⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4051,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1012 82),Z1770,(R (R (R Z2726 u55 55) u61 61) u181 181)⟩,⟨(R u65 Z443 65),Z1213,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨Z622,Z1355,(R (R Z2219 u111 111) u123 123),Z3635⟩,⟨Z815,(R (R Z1495 u95 95) u125 125),(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u8 8),Z4074,(R (R Z270 u2 2) u8 8),(R (R Z270 u2 2) u8 8)⟩,Z1058,(R u98 Z1829 98),(R u127 (R u119 Z2837 119) 127)⟩,⟨Z513,Z1239,Z2086,(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190)⟩,⟨Z663,Z1398,Z2247,Z3794⟩,⟨(R u82 Z901 82),(R u62 Z1513 62),(R u34 (R u18 Z2560 18) 34),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4012,(R u65 Z29 65),(R u65 Z29 65)⟩,Z941,(R (R (R Z1630 u31 31) u64 64) u160 160),Z2636⟩,⟨⟨(R u72 Z329 72),Z4125,(R u72 Z329 72),(R u72 Z329 72)⟩,(R u82 Z1109 82),(R (R Z1900 u97 97) u103 103),Z2947⟩,⟨Z558,Z1283,(R u34 Z2125 34),Z3488⟩,⟨Z714,Z1428,(R (R Z2323 u111 111) u125 125),Z3929⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4035,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z982 18),(R u98 Z1737 98),Z2694⟩,⟨⟨(R u72 Z405 72),Z4150,(R u72 Z405 72),(R u72 Z405 72)⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),(R u98 Z1942 98),Z2995⟩,⟨Z606,(R u82 Z1323 82),Z2170,Z3547⟩,⟨Z777,Z1453,(R u48 Z2344 48),Z3950⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4058,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1027,(R (R Z1795 u97 97) u103 103),(R u119 Z2742 119)⟩,⟨(R u65 Z450 65),Z1217,(R u48 (R u39 Z2016 39) 48),Z3112⟩,⟨Z632,(R (R (R Z1367 u31 31) u59 59) u155 155),(R u48 Z2224 48),Z3644⟩,⟨Z830,(R (R Z1499 u95 95) u125 125),Z2488,(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z281,Z4081,Z281,Z281⟩,Z1069,(R u98 Z1840 98),(R u127 (R u119 Z2850 119) 127)⟩,⟨Z522,Z1251,Z2093,Z3319⟩,⟨(R Z667 u79 79),Z1403,Z2258,Z3816⟩,⟨(R u82 Z907 82),Z1528,(R u98 (R u82 Z2586 82) 98),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4019,(R u1 Z89 1),(R u1 Z89 1)⟩,Z960,(R (R Z1655 u95 95) u128 128),Z2655⟩,⟨⟨(R u72 Z382 72),(R Z4129 u56 56),(R u72 Z382 72),(R u72 Z382 72)⟩,(R u82 Z1119 82),(R u34 Z1906 34),(R (R Z2960 u123 123) u125 125)⟩,⟨Z565,Z1288,(R u34 Z2137 34),Z3495⟩,⟨Z719,Z1433,(R (R Z2328 u111 111) u125 125),Z3934⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4042,(R u72 Z172 72),(R u72 Z172 72)⟩,(R u82 Z998 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2700⟩,⟨⟨(R u1 Z420 1),Z4156,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1182,(R u98 Z1949 98),(R Z3016 u126 126)⟩,⟨Z613,(R u82 Z1331 82),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3561⟩,⟨Z783,(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R Z2376 u112 112) u126 126),Z3955⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4062,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1039,(R u34 Z1802 34),(R u62 Z2761 62)⟩,⟨(R Z483 u2 2),(R u72 Z1224 72),Z2064,(R (R Z3120 u123 123) u128 128)⟩,⟨Z639,Z1381,(R u48 Z2230 48),Z3703⟩,⟨(R u18 (R u1 Z840 1) 18),Z1503,Z2513,(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u72 Z288 72),Z4093,(R u72 Z288 72),(R u72 Z288 72)⟩,Z1076,(R u39 Z1854 39),Z2897⟩,⟨Z529,Z1260,Z2102,Z3325⟩,⟨(R Z694 u142 142),Z1411,(R Z2270 u112 112),Z3854⟩,⟨(R u82 Z914 82),Z1538,Z2598,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4026,(R u1 Z102 1),(R u1 Z102 1)⟩,Z967,(R u34 (R u1 Z1663 1) 34),Z2678⟩,⟨⟨(R u72 Z391 72),Z4142,(R u72 Z391 72),(R u72 Z391 72)⟩,Z1129,(R u34 Z1917 34),(R u62 Z2966 62)⟩,⟨Z594,(R u18 Z1299 18),(R u98 Z2152 98),Z3503⟩,⟨Z723,Z1439,(R u62 (R u48 Z2332 48) 62),Z3938⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z4046 u56 56),(R u72 Z186 72),(R u72 Z186 72)⟩,(R u82 Z1008 82),Z1754,Z2719⟩,⟨⟨(R u1 Z426 1),(R Z4162 u56 56),(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1208 u8 8) u56 56),(R u39 Z1965 39),Z3086⟩,⟨Z618,Z1341,Z2200,Z3587⟩,⟨(R u48 Z793 48),Z1479,(R u48 Z2446 48),Z3959⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4069,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1048,(R Z1824 u164 164),Z2795⟩,⟨Z498,(R u72 Z1228 72),Z2076,(R u62 Z3195 62)⟩,⟨Z651,(R (R Z1392 u95 95) u123 123),(R u48 Z2236 48),Z3756⟩,⟨(R u82 (R u65 Z866 65) 82),Z1508,(R Z2539 u97 97),(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z300,Z4114,Z300,Z300⟩,(R u18 Z1087 18),(R u39 Z1868 39),Z2920⟩,⟨Z533,Z1267,(R Z2111 u97 97),Z3417⟩,⟨Z701,Z1418,(R Z2275 u112 112),(R Z3919 u79 79)⟩,⟨Z924,(R Z1552 u126 126),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4009 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,Z937,Z1623,Z2630⟩,⟨⟨(R u39 Z318 39),(R Z4120 u56 56),(R u39 Z318 39),(R u39 Z318 39)⟩,(R u82 Z1103 82),Z1888,(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨Z547,Z1277,Z2117,Z3447⟩,⟨Z707,Z1425,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3924⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4031,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z973 18),(R u34 (R Z1729 u2 2) 34),Z2691⟩,⟨⟨(R u72 Z402 72),Z4147,(R u72 Z402 72),(R u72 Z402 72)⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),(R u98 Z1936 98),(R u62 Z2978 62)⟩,⟨Z601,(R u82 Z1316 82),(R u98 Z2161 98),Z3524⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),Z1446,(R u62 (R u48 Z2341 48) 62),Z3944⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4054,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1021,Z1780,(R u119 Z2727 119)⟩,⟨(R u65 Z446 65),(R u72 Z1214 72),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z628,(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R Z2221 u111 111) u123 123),Z3637⟩,⟨(R u72 Z817 72),(R (R Z1496 u95 95) u125 125),(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u72 Z275 72),(R Z4075 u56 56),(R u72 Z275 72),(R u72 Z275 72)⟩,Z1059,(R u98 Z1836 98),(R u127 (R u119 Z2841 119) 127)⟩,⟨Z517,Z1242,Z2088,(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190)⟩,⟨Z664,Z1399,Z2252,Z3799⟩,⟨(R u82 Z902 82),(R u62 Z1515 62),(R u34 (R u18 Z2561 18) 34),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4013,(R u65 Z31 65),(R u65 Z31 65)⟩,Z948,(R (R (R Z1631 u31 31) u64 64) u160 160),(R u119 Z2639 119)⟩,⟨⟨(R u72 Z332 72),Z4126,(R u72 Z332 72),(R u72 Z332 72)⟩,(R u82 Z1113 82),(R (R Z1901 u97 97) u103 103),Z2948⟩,⟨(R Z559 u79 79),Z1285,(R u34 Z2131 34),Z3489⟩,⟨Z716,Z1429,(R Z2324 u111 111),Z3930⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4036,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z983 18),(R u98 Z1739 98),Z2696⟩,⟨⟨Z406,Z4153,Z406,Z406⟩,Z1156,(R u98 Z1943 98),Z3001⟩,⟨Z607,(R u82 Z1325 82),Z2174,Z3553⟩,⟨Z778,Z1455,(R u62 (R u48 Z2345 48) 62),Z3951⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4059,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1032,Z1799,Z2745⟩,⟨(R u65 Z452 65),(R u72 Z1218 72),(R u72 Z2053 72),Z3113⟩,⟨Z633,Z1369,Z2226,Z3665⟩,⟨(R u18 (R u1 Z833 1) 18),Z1500,Z2499,(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z282,Z4083,Z282,Z282⟩,Z1071,(R u98 Z1841 98),(R u119 (R Z2855 u103 103) 119)⟩,⟨Z524,Z1254,Z2094,Z3321⟩,⟨(R Z668 u79 79),Z1404,Z2259,Z3823⟩,⟨(R u82 Z909 82),Z1529,(R u98 (R u82 Z2587 82) 98),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4020,(R u1 Z99 1),(R u1 Z99 1)⟩,Z961,(R (R Z1656 u95 95) u128 128),Z2656⟩,⟨⟨(R u72 Z383 72),Z4130,(R u72 Z383 72),(R u72 Z383 72)⟩,(R u82 Z1120 82),(R u34 Z1910 34),(R (R Z2961 u123 123) u125 125)⟩,⟨(R Z588 u140 140),(R u18 Z1290 18),(R u98 Z2145 98),Z3496⟩,⟨Z720,Z1436,Z2329,Z3935⟩⟩,⟨⟨⟨Z175,Z4043,Z175,Z175⟩,(R u82 Z999 82),Z1746,Z2706⟩,⟨⟨(R u1 Z421 1),(R Z4158 u56 56),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1184,Z1955,(R Z3017 u126 126)⟩,⟨Z614,(R u82 Z1332 82),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3581⟩,⟨(R u48 Z784 48),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R Z2378 u112 112) u126 126),Z3956⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4063,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1043,(R u34 Z1810 34),(R u62 Z2762 62)⟩,⟨Z486,(R u72 Z1225 72),Z2065,(R Z3121 u123 123)⟩,⟨Z640,(R (R Z1389 u95 95) u123 123),Z2231,Z3704⟩,⟨(R u82 (R u65 Z859 65) 82),(R u62 Z1504 62),Z2525,(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u72 Z289 72),(R Z4095 u56 56),(R u72 Z289 72),(R u72 Z289 72)⟩,(R u18 Z1077 18),(R u39 Z1855 39),Z2898⟩,⟨Z530,Z1262,Z2103,Z3327⟩,⟨(R Z695 u142 142),Z1412,(R Z2271 u112 112),Z3866⟩,⟨(R u82 (R Z916 u66 66) 82),Z1540,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4027,(R u1 Z103 1),(R u1 Z103 1)⟩,Z969,(R u34 (R u1 Z1666 1) 34),Z2680⟩,⟨⟨(R u72 Z395 72),Z4143,(R u72 Z395 72),(R u72 Z395 72)⟩,Z1130,(R u34 Z1918 34),Z2968⟩,⟨Z595,(R u18 Z1302 18),(R u98 Z2154 98),Z3505⟩,⟨Z726,Z1440,(R u48 Z2333 48),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4047,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1009 82),(R u39 Z1763 39),(R (R (R Z2721 u55 55) u61 61) u181 181)⟩,⟨⟨(R u65 Z437 65),(R Z4163 u56 56),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1210,(R u39 Z1971 39),Z3087⟩,⟨Z619,Z1343,Z2205,Z3613⟩,⟨(R u48 Z796 48),Z1481,(R u48 Z2448 48),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4071,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1051,(R u98 Z1826 98),(R Z2801 u126 126)⟩,⟨(R Z509 u66 66),Z1230,Z2077,(R u62 Z3196 62)⟩,⟨Z652,(R (R Z1393 u95 95) u123 123),(R u48 Z2240 48),Z3773⟩,⟨(R u18 Z894 18),(R u62 Z1509 62),Z2541,Z3981⟩⟩,⟨⟨⟨Z314,Z4116,Z314,Z314⟩,(R u18 Z1088 18),Z1872,Z2922⟩,⟨Z536,Z1268,(R Z2112 u97 97),Z3424⟩,⟨Z702,Z1420,Z2276,Z3920⟩,⟨Z926,Z1606,(R u119 Z2621 119),Z4005⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
