import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s1872410 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 108807456308923179341512744) (lf 1161964990027087878) (lf 1161964990027087878)) (node (lf 10773348927599370633250) (lf 3490139) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 1515577) (lf 13825720398) (lf 1515577) (lf 1515577)) (node (lf 7583965257) (lf 138553901154406) (lf 7583965257) (lf 7583965257))) (node (node (lf 1466519) (lf 134156727894194) (lf 1466519) (lf 1466519)) (node (lf 12416524455) (lf 3285391) (lf 12416524455) (lf 12416524455)) (node (lf 8389107741) (lf 1425475) (lf 8389107741) (lf 8389107741)) (lf 1540279456911376406)) (node (node (lf 14429905047) (lf 139104664395965) (lf 14429905047) (lf 14429905047)) (node (lf 96218744414351) (lf 3391869) (lf 96218744414351) (lf 96218744414351)) (node (lf 47834058006599) (lf 15436529766) (lf 47834058006599) (lf 47834058006599)) (lf 120960977617050)) (node (node (lf 87971601793174) (lf 3309861) (lf 87971601793174) (lf 87971601793174)) (node (lf 16308953267) (lf 12215058456) (lf 16308953267) (lf 16308953267)) (node (lf 50033081278475) (lf 13825065027) (lf 50033081278475) (lf 50033081278475)) (lf 133056343867619))) (node (node (node (lf 24740152582155) (lf 1630361895557480490) (lf 24740152582155) (lf 24740152582155)) (node (lf 1482925) (lf 3440993) (lf 1482925) (lf 1482925)) (node (lf 101717107875993) (lf 1876126) (lf 101717107875993) (lf 101717107875993)) (lf 50033618231379)) (node (node (lf 1728691) (lf 2007157) (lf 1728691) (lf 1728691)) (node (lf 15637881001) (lf 3482023) (lf 15637881001) (lf 15637881001)) (node (lf 139100906021021) (lf 1876142) (lf 139100906021021) (lf 139100906021021)) (lf 118211594469526)) (node (node (lf 119309428072601) (lf 3187075) (lf 119309428072601) (lf 119309428072601)) (node (lf 96218677297294) (lf 83572547584016) (lf 96218677297294) (lf 96218677297294)) (node (lf 56630151012359) (lf 16912924796) (lf 56630151012359) (lf 56630151012359)) (lf 6241869909)) (node (node (lf 1318945) (lf 3547567) (lf 1318945) (lf 1318945)) (node (lf 12685058227) (lf 126454038577176) (lf 12685058227) (lf 12685058227)) (node (lf 14832738507) (lf 16107044931) (lf 14832738507) (lf 14832738507)) (lf 1908965))) (node (node (node (lf 113810124972175) (lf 139104127639725) (lf 113810124972175) (lf 113810124972175)) (node (lf 1368103) (lf 3539297) (lf 1368103) (lf 1368103)) (node (lf 103916399648939) (lf 16241639538) (lf 103916399648939) (lf 103916399648939)) (lf 16309215443)) (node (node (lf 47830433718279) (lf 7852433461) (lf 47830433718279) (lf 47830433718279)) (node (lf 129205167038635) (lf 3473779) (lf 129205167038635) (lf 129205167038635)) (node (lf 1441184869865881632) (lf 16912859260) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 5973401625)) (node (node (lf 102815008792731) (lf 3449251) (lf 102815008792731) (lf 102815008792731)) (node (lf 132503030849709) (lf 12214992912) (lf 132503030849709) (lf 132503030849709)) (node (lf 126458200129735) (lf 14631256154) (lf 126458200129735) (lf 126458200129735)) (lf 8389369885)) (node (node (lf 2214797329) (lf 3440975) (lf 2214797329) (lf 2214797329)) (node (lf 16443220149) (lf 12215091228) (lf 16443220149) (lf 16443220149)) (node (lf 1504246261309030414) (lf 119861129461846) (lf 1504246261309030414) (lf 1504246261309030414)) (lf 1612345298024710182))) (node (node (node (lf 82209907429036952849072140) (lf 1085497268139327664) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 127005875364007) (lf 3211625) (lf 127005875364007) (lf 127005875364007)) (node (lf 103366643826842) (lf 1523747) (lf 103366643826842) (lf 103366643826842)) (lf 16443482325)) (node (node (lf 100615985504407) (lf 206715166064696) (lf 100615985504407) (lf 100615985504407)) (node (lf 7315234829) (lf 3424633) (lf 7315234829) (lf 7315234829)) (node (lf 811075) (lf 14362787926) (lf 811075) (lf 811075)) (lf 1558296054712647754)) (node (node (lf 120409073901723) (lf 3277079) (lf 120409073901723) (lf 120409073901723)) (node (lf 168228769128482) (lf 133050571571216) (lf 168228769128482) (lf 168228769128482)) (node (lf 1663051) (lf 15704997994) (lf 1663051) (lf 1663051)) (lf 1859683)) (node (node (lf 88521357631633) (lf 3424599) (lf 88521357631633) (lf 88521357631633)) (node (lf 101167352135846) (lf 1425566) (lf 101167352135846) (lf 101167352135846)) (node (lf 1712209) (lf 126458467762266) (lf 1712209) (lf 1712209)) (lf 127008761233574)))) (node (node (node (node (lf 4764803079) (lf 132506789404841) (lf 4764803079) (lf 4764803079)) (node (lf 1417385) (lf 3318163) (lf 1417385) (lf 1417385)) (node (lf 466997) (lf 14362591318) (lf 466997) (lf 466997)) (node (lf 7583965201) (lf 133057014022256) (lf 7583965201) (lf 7583965201))) (node (node (lf 1728663) (lf 134156727763122) (lf 1728663) (lf 1728663)) (node (lf 15637749927) (lf 3375473) (lf 15637749927) (lf 15637749927)) (node (lf 139100906021045) (lf 13825851470) (lf 139100906021045) (lf 139100906021045)) (lf 1540278906820018198)) (node (node (lf 118209782210711) (lf 2072817) (lf 118209782210711) (lf 118209782210711)) (node (lf 96768768688294) (lf 3416479) (lf 96768768688294) (lf 96768768688294)) (node (lf 56630151028807) (lf 15704965226) (lf 56630151028807) (lf 56630151028807)) (lf 120960977551514)) (node (node (lf 87971601793166) (lf 3326259) (lf 87971601793166) (lf 87971601793166)) (node (lf 16308986035) (lf 12483493912) (lf 16308986035) (lf 16308986035)) (node (lf 129207314800843) (lf 14362001475) (lf 129207314800843) (lf 129207314800843)) (lf 133056612303075))) (node (node (node (lf 1171471) (lf 129207851638955) (lf 1171471) (lf 1171471)) (node (lf 1876141) (lf 3473761) (lf 1876141) (lf 1876141)) (node (lf 101717040857240) (lf 15436333158) (lf 101717040857240) (lf 101717040857240)) (lf 63228026216531)) (node (node (lf 945853788618670228) (lf 8389566579) (lf 945853788618670228) (lf 945853788618670228)) (node (lf 1400875) (lf 3506545) (lf 1400875) (lf 1400875)) (node (lf 1135011022027194524) (lf 15436464230) (lf 1135011022027194524) (lf 1135011022027194524)) (lf 1777753)) (node (node (lf 1269787) (lf 3227907) (lf 1269787) (lf 1269787)) (node (lf 1450033) (lf 85771570872336) (lf 1450033) (lf 1450033)) (node (lf 127008023109831) (lf 1523779) (lf 127008023109831) (lf 127008023109831)) (lf 8389369947)) (node (node (lf 2214830097) (lf 3178821) (lf 2214830097) (lf 2214830097)) (node (lf 12685090997) (lf 133051108442136) (lf 12685090997) (lf 12685090997)) (node (lf 1695823) (lf 119860592590926) (lf 1695823) (lf 1695823)) (lf 2007269))) (node (node (node (lf 113811198828687) (lf 1974385) (lf 113811198828687) (lf 113811198828687)) (node (lf 100617059377319) (lf 3359079) (lf 100617059377319) (lf 100617059377319)) (node (lf 103916399583387) (lf 16912728188) (lf 103916399583387) (lf 103916399583387)) (lf 16309248211)) (node (node (lf 152833727062022) (lf 1135041811574325428) (lf 152833727062022) (lf 152833727062022)) (node (lf 129205167055019) (lf 3506547) (lf 129205167055019) (lf 129205167055019)) (node (lf 581699) (lf 1523894) (lf 581699) (lf 581699)) (lf 729113)) (node (node (lf 120407194837147) (lf 3482023) (lf 120407194837147) (lf 120407194837147)) (node (lf 132503030849705) (lf 12483428368) (lf 132503030849705) (lf 132503030849705)) (node (lf 14027399367) (lf 1523813) (lf 14027399367) (lf 14027399367)) (lf 193520221224992)) (node (node (lf 270361) (lf 3457359) (lf 270361) (lf 270361)) (node (lf 101717107957927) (lf 12483526684) (lf 101717107957927) (lf 101717107957927)) (node (lf 114363102478478) (lf 126458199326806) (lf 114363102478478) (lf 114363102478478)) (lf 127558852821190))) (node (node (node (lf 82209907429036952849072136) (lf 1990771) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 126455515512999) (lf 3359083) (lf 126455515512999) (lf 126455515512999)) (node (lf 103366643761306) (lf 15435874339) (lf 103366643761306) (lf 103366643761306)) (lf 1761367)) (node (node (lf 118208171548823) (lf 2072701) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879686315) (lf 3449251) (lf 11879686315) (lf 11879686315)) (node (lf 11953940565911115726914) (lf 14631223386) (lf 11953940565911115726914) (lf 11953940565911115726914)) (lf 1558296054712647706)) (node (node (lf 14698373275) (lf 3244315) (lf 14698373275) (lf 14698373275)) (node (lf 102816619602099) (lf 138548129792016) (lf 102816619602099) (lf 102816619602099)) (node (lf 50033081294923) (lf 16107651184) (lf 50033081294923) (lf 50033081294923)) (lf 63229100089443)) (node (node (lf 88521357598865) (lf 3473751) (lf 88521357598865) (lf 88521357598865)) (node (lf 101167352135830) (lf 1491102) (lf 101167352135830) (lf 101167352135830)) (node (lf 7583965263) (lf 133055537627226) (lf 7583965263) (lf 7583965263)) (lf 1908841)))) (node (node (node (node (lf 1543626759) (lf 1049465172316979368) (lf 1543626759) (lf 1543626759)) (node (lf 1482921) (lf 3375457) (lf 1482921) (lf 1482921)) (node (lf 466969) (lf 14631026778) (lf 466969) (lf 466969)) (node (lf 132505178595529) (lf 138554706460786) (lf 132505178595529) (lf 132505178595529))) (node (node (lf 1466523) (lf 1099011914909499570) (lf 1466523) (lf 1466523)) (node (lf 12416589993) (lf 3441009) (lf 12416589993) (lf 12416589993)) (node (lf 103916399599773) (lf 14362722390) (lf 103916399599773) (lf 103916399599773)) (lf 118761685926038)) (node (node (lf 1253401) (lf 2064624) (lf 1253401) (lf 1253401)) (node (lf 96768768688270) (lf 3441021) (lf 96768768688270) (lf 96768768688270)) (node (lf 56630687948871) (lf 16107618416) (lf 56630687948871) (lf 56630687948871)) (lf 120410617757850)) (node (node (lf 87971601760398) (lf 3350935) (lf 87971601760398) (lf 87971601760398)) (node (lf 1482805) (lf 10201096216) (lf 1482805) (lf 1482805)) (node (lf 128656686547147) (lf 15435874371) (lf 128656686547147) (lf 128656686547147)) (lf 860261))) (node (node (node (lf 43431850270731) (lf 129758144512170) (lf 43431850270731) (lf 43431850270731)) (node (lf 1876149) (lf 3490145) (lf 1876149) (lf 1876149)) (node (lf 101717040758936) (lf 15704768618) (lf 101717040758936) (lf 101717040758936)) (lf 133605361377491)) (node (node (lf 954862087519273109) (lf 7852679253) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 102816082665643) (lf 3359091) (lf 102816082665643) (lf 102816082665643)) (node (lf 499769) (lf 16107552880) (lf 499769) (lf 499769)) (lf 729175)) (node (node (lf 155033018785802) (lf 3260675) (lf 155033018785802) (lf 155033018785802)) (node (lf 7583703057) (lf 9663963152) (lf 7583703057) (lf 7583703057)) (node (lf 117661570236615) (lf 13825949774) (lf 117661570236615) (lf 117661570236615)) (lf 6241869853)) (node (node (lf 270365) (lf 3342661) (lf 270365) (lf 270365)) (node (lf 12416622741) (lf 138548666662936) (lf 12416622741) (lf 12416622741)) (node (lf 1504246261309063238) (lf 133054732320846) (lf 1504246261309063238) (lf 1504246261309063238)) (lf 1612345848116297766))) (node (node (node (lf 113261375783055) (lf 1657386792527724592) (lf 113261375783055) (lf 113261375783055)) (node (lf 127005338443943) (lf 3408231) (lf 127005338443943) (lf 127005338443943)) (node (lf 102816351084699) (lf 1425443) (lf 102816351084699) (lf 102816351084699)) (lf 16443416787)) (node (node (lf 10671562903) (lf 206715971502168) (lf 10671562903) (lf 10671562903)) (node (lf 128654538801323) (lf 3252619) (lf 128654538801323) (lf 128654538801323)) (node (lf 614467) (lf 1491011) (lf 614467) (lf 614467)) (lf 5973286937)) (node (node (lf 12550660251) (lf 3547567) (lf 12550660251) (lf 12550660251)) (node (lf 132503030849681) (lf 9664225296) (lf 132503030849681) (lf 132503030849681)) (node (lf 14564270279) (lf 1876154) (lf 14564270279) (lf 14564270279)) (lf 193520221159456)) (node (node (lf 270353) (lf 3539279) (lf 270353) (lf 270353)) (node (lf 101717107859607) (lf 10469531676) (lf 101717107859607) (lf 101717107859607)) (node (lf 114363102445710) (lf 133055269191766) (lf 114363102445710) (lf 114363102445710)) (lf 127558852821158))) (node (node (node (lf 114910844690577) (lf 1666395641519816786) (lf 114910844690577) (lf 114910844690577)) (node (lf 7046897705) (lf 3391851) (lf 7046897705) (lf 7046897705)) (node (lf 102816283967642) (lf 1491118) (lf 102816283967642) (lf 102816283967642)) (lf 1540279456911474758)) (node (node (lf 12282224791) (lf 1711436585662906428) (lf 12282224791) (lf 12282224791)) (node (lf 12684992683) (lf 3187075) (lf 12684992683) (lf 12684992683)) (node (lf 1745097) (lf 1491045) (lf 1745097) (lf 1745097)) (lf 1558296054712582170)) (node (node (lf 1286173) (lf 3277083) (lf 1286173) (lf 1286173)) (node (lf 12550856883) (lf 10604445720) (lf 12550856883) (lf 12550856883)) (node (lf 58829979623499) (lf 16241868914) (lf 58829979623499) (lf 58829979623499)) (lf 133606435250403)) (node (node (lf 88521156264080) (lf 3490135) (lf 88521156264080) (lf 88521156264080)) (node (lf 101167352037526) (lf 1523870) (lf 101167352037526) (lf 101167352037526)) (node (lf 5436465169) (lf 128658296356966) (lf 5436465169) (lf 5436465169)) (lf 7584161895)))) (node (node (node (node (lf 5033271307) (lf 1080992018976014504) (lf 5033271307) (lf 5033271307)) (node (lf 1876137) (lf 3408225) (lf 1876137) (lf 1876137)) (node (lf 101717107974297) (lf 1294437) (lf 101717107974297) (lf 101717107974297)) (lf 1728595)) (node (node (lf 1728667) (lf 133605831098546) (lf 1728667) (lf 1728667)) (node (lf 15637815465) (lf 3457393) (lf 15637815465) (lf 15637815465)) (node (lf 139100906021037) (lf 14631157850) (lf 139100906021037) (lf 139100906021037)) (lf 118761685827734)) (node (node (lf 119309428007061) (lf 3162371) (lf 119309428007061) (lf 119309428007061)) (node (lf 96768768655502) (lf 3383707) (lf 96768768655502) (lf 96768768655502)) (node (lf 47834057990151) (lf 16241836146) (lf 47834057990151) (lf 47834057990151)) (lf 1810525)) (node (node (lf 87421510402190) (lf 3522881) (lf 87421510402190) (lf 87421510402190)) (node (lf 12416622771) (lf 117657945423896) (lf 12416622771) (lf 12416622771)) (node (lf 7315496973) (lf 15704342595) (lf 7315496973) (lf 7315496973)) (lf 1876195))) (node (node (node (lf 96217938927759) (lf 132507057873069) (lf 96217938927759) (lf 96217938927759)) (node (lf 125356406571176) (lf 3514795) (lf 125356406571176) (lf 125356406571176)) (node (lf 101716906541208) (lf 16107421808) (lf 101716906541208) (lf 101716906541208)) (lf 14698602707)) (node (node (lf 1237015) (lf 8389566549) (lf 1237015) (lf 1237015)) (node (lf 129204361732267) (lf 3391859) (lf 129204361732267) (lf 129204361732267)) (node (lf 466993) (lf 16241770610) (lf 466993) (lf 466993)) (lf 5973401625)) (node (node (lf 10671595675) (lf 3293443) (lf 10671595675) (lf 10671595675)) (node (lf 97318524526737) (lf 11678122000) (lf 97318524526737) (lf 97318524526737)) (node (lf 126457663258823) (lf 14362820694) (lf 126457663258823) (lf 126457663258823)) (lf 68725718605853)) (node (node (lf 2214797329) (lf 3359055) (lf 2214797329) (lf 2214797329)) (node (lf 16443187381) (lf 10604478492) (lf 16443187381) (lf 16443187381)) (node (lf 1504246261309063182) (lf 138552290541646) (lf 1504246261309063182) (lf 1504246261309063182)) (lf 1612345848116068390))) (node (node (node (lf 1187857) (lf 1657386792259289136) (lf 1187857) (lf 1187857)) (node (lf 127005875314855) (lf 3178857) (lf 127005875314855) (lf 127005875314855)) (node (lf 103366643826858) (lf 1490979) (lf 103366643826858) (lf 103366643826858)) (lf 14564368533)) (node (node (lf 12282175639) (lf 206715971371064) (lf 12282175639) (lf 12282175639)) (node (lf 128655344107691) (lf 3375481) (lf 128655344107691) (lf 128655344107691)) (node (lf 680003) (lf 13825917006) (lf 680003) (lf 680003)) (lf 1794139)) (node (node (lf 14698143899) (lf 3522833) (lf 14698143899) (lf 14698143899)) (node (lf 1466419) (lf 119856431841296) (lf 1466419) (lf 1466419)) (node (lf 15638012103) (lf 15436562534) (lf 15638012103) (lf 15638012103)) (lf 193519952724000)) (node (node (lf 88521357631641) (lf 3359063) (lf 88521357631641) (lf 88521357631641)) (node (lf 828762948696850582) (lf 117658213859356) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 113813011087502) (lf 138552827412566) (lf 113813011087502) (lf 113813011087502)) (lf 127558852591782))) (node (node (node (lf 1269911) (lf 1666395090623021106) (lf 1269911) (lf 1269911)) (node (lf 7046766601) (lf 3457387) (lf 7046766601) (lf 7046766601)) (node (lf 1548349) (lf 1523886) (lf 1548349) (lf 1548349)) (lf 1540279456911474710)) (node (node (lf 14429708439) (lf 16980353213) (lf 14429708439) (lf 14429708439)) (node (lf 12685025453) (lf 3219847) (lf 12685025453) (lf 12685025453)) (node (lf 1630279) (lf 1876150) (lf 1630279) (lf 1630279)) (lf 121510733439179)) (node (node (lf 88521357582479) (lf 3195173) (lf 88521357582479) (lf 88521357582479)) (node (lf 133603213631667) (lf 11678187544) (lf 133603213631667) (lf 133603213631667)) (node (lf 58829979639883) (lf 16912957564) (lf 58829979639883) (lf 58829979639883)) (lf 128658297356515)) (node (node (lf 417827) (lf 3359067) (lf 417827) (lf 417827)) (node (lf 100617260679318) (lf 1294403) (lf 100617260679318) (lf 100617260679318)) (node (lf 62127843434513) (lf 133056342933606) (lf 62127843434513) (lf 62127843434513)) (lf 7584161865)))))
set_option maxRecDepth 65536 in
private def p1872410 : Prog := (q (q (q (q (q (q (q (q (w 0x5ca1c3c0cd059d 0xa4a0a9c17702a6 0x9541334293858e 0x99e15d82b884ab) (w 0xa9615c82bb0549 0xae41c4c2bb0511 0x8dc1c6c1d70717 0xe4614982b6871f)) (q (w 0x5421c9c0a101f5 0x7020a9c17702a6 0x4c17e439580ae 0x1dc17b4397863e) (w 0x6cc1b882e7039a 0x1a40eb81d5035a 0xe66021806685ef 0x7d21cdc0ef0465))) (q (q (w 0xb0c143439d8132 0x4c19b439f8582 0xaa413943a1863a 0x9fe163827e84e7) (w 0xaec13c43a3850a 0x9de16382768577 0xe9611b81a1056e 0x3fa138c2bb04e1)) (q (w 0x6b419c42bb8132 0xea613b8284874f 0x4ea160c2c30581 0x9408b43ab84d6) (w 0x18208dc0ad0236 0xebe02a83ad806a 0x6921d8c1eb0441 0x4c03343b3831e)))) (q (q (q (w 0xede15b8236876b 0x9ba1dcc03f00c1 0xeee142826f858e 0xefe0ea83bd82e2) (w 0xc321e0c09903ed 0x3ea1e1c31103b6 0xf1e01b83c581ba 0xa6a129c253054d)) (q (w 0x214085429b858e 0xb1c1564085821a 0xec03b80608217 0x7140b48164821b) (w 0x37408c41658382 0xa9e15b823882d3 0xae411e82510589 0x39c075811884a3))) (q (q (w 0xae615e8246855b 0xada157c2c3055d 0x8ac18942bd8216 0x9241238000858b) (w 0x2ee05d80b6848f 0xa7a0f0c1e703c1 0xb0c14e42498552 0xa7e1148236853b)) (q (w 0xb2154c22b06dd 0xb601580ed032e 0x6a40d28155029d 0x5561c9809a829f) (w 0xeda0cbc01302e5 0xaf411b42c38456 0xb1e0d88236857b 0x26a1c9c01302ed))))) (q (q (q (q (w 0xae413543b78142 0x8ca135c13b0002 0x3fa120c24101e2 0x37c08e42b981be) (w 0x77e0f381de8793 0xaaa1e5c18303ad 0x37c11342ab851e 0x56c0b0826a879b)) (q (w 0xf4602c8118879f 0x1640e2820b0239 0x6841d481d680b3 0x6260c4826a8753) (w 0x7f40d9838d0471 0x52e0a581a884d7 0xe360dd83a303a5 0xa321e9c07b00c9))) (q (q (w 0x37c110428d8556 0xf5601e80668557 0x5b21ebc03f00cd 0x74a1ecc1d70776) (w 0x4ea13cc2790712 0x1040d2413b84da 0x9f6147827c84db 0x3ea1c4c2790341)) (q (w 0xe8c0ea43db8082 0xf7e04b81f487bb 0xca078c0f10231 0xef40eb4033808a) (w 0xa061478280808b 0xe6a147c03d00c1 0x7ac119439b83d6 0x81e0f482068467)))) (q (q (q (w 0x902102c1e90409 0x79410042418332 0x1fe03f80d883cb 0x62206cc135079d) (w 0x93c0004189826e 0x92e12580008403 0x202000c24d0001 0x984040424d84be)) (q (w 0x93e13482568103 0x92a126c2bf0499 0xa84000424b856a 0x80614182008003) (w 0x78a12bc26504c5 0x7ac12041e383ce 0x46405e80b483d7 0x90601380b5823a))) (q (q (w 0x6561108195044d 0x38412fc03d01f5 0x98e160829484c3 0x484128c251046d) (w 0x3ea132c22b039e 0xca40474269803e 0x79604e81e48507 0x8da150c03b0349)) (q (w 0x74a0f2c23503ca 0xafe11e82b5873e 0x55e0fc815703e9 0x6721cfc02501f5) (w 0xa412043bd828a 0xf3e08f823c8483 0xa0a1f0c0df01f1 0x37407f43e3824e)))))) (q (q (q (q (q (w 0x74c1d181bc87cb 0xfa614681d487cf 0xf8a1f5c0df0231 0xa3410a43e381d6) (w 0xfb613b819c842b 0x74a1f7c22b0479 0x644136438b8716 0x64c02d81c484db)) (q (w 0xf3e11483ce87e3 0x88a1f9c2290445 0x85a1e7c119079e 0xa360c183cb051a) (w 0x67a1c3c2cf070e 0x95c09d43f58316 0x60c10a83ca8277 0x95e1158250842b))) (q (q (w 0x6060c081ff042d 0xb820ffc1af0649 0x13c1d643f7806a 0xfdc03043ad80ee) (w 0xe9a1fbc06900de 0xfc419d43f98336 0x8bc11580d9068e 0x8be0ac833d062e)) (q (w 0x91c12680090031 0xa6404e8103025e 0x79411a8237052e 0x5040a28147045e) (w 0x9bc133817102de 0xa441428289049e 0x9140be821303ae 0xfdc19e8317066a)))) (q (q (q (w 0xfe411d833300aa 0x3c16883a10016 0x40c11b4009863a 0x91c04083ab0462) (w 0x59c001809f0402 0x60410b80070172 0x6400d817102de 0x93c137825304ce)) (q (w 0xa44142828b0512 0x60c06683cb042a 0xd2412183a7068a 0xccc02a83f70012) (w 0xc741d0800f05a2 0x2c19e8317066a 0x46419940038336 0x13c1784007823e))) (q (q (w 0x26034806b00c2 0xefa00cc03b05c1 0xcec0d481cd027e 0x13c02b802705e2) (w 0x241d0817d0016 0xb440018339007e 0x11200dc31d001e 0x6940d481ab027e)) (q (w 0x1ae059811c8077 0x5bc0af83430666 0x754040c28504de 0x20419d409d839a) (w 0x2401d8029031e 0xe8400782d102fa 0xc7401f801b0016 0x75a040c0030672))))) (q (q (q (q (w 0xeb417080810366 0x63c19d809d05e2 0x2400d803b0052 0xb441d0800b02fa) (w 0xce418e803f001e 0x6cc00c40038006 0x1541994009874e 0x6e1ca833a8033)) (q (w 0x19c01181c70396 0xe2401dc0030032 0x6bc0318069005e 0xd4170803f0672) (w 0x206001801900ce 0xbc40e381cd0035 0xb44142807903a6 0xea40d0818304ee))) (q (q (w 0x2041a48243068a 0xfc1708339035e 0x19c01780350046 0x4fc00c806300d2) (w 0xcca00dc00302ea 0x1a040c019079e 0xd1c1f780078032 0xec14382c10102)) (q (w 0x19c0eb80230042 0xc00c806300d2 0x19c004801b02f2 0xcea04ec0030032) (w 0xd1c0f1818b02c6 0xd040bb822303e6 0x9ac09f81fb0452 0xea40cf8239046e)))) (q (q (q (w 0xce413b8267020a 0xfc142828905c2 0x75c01a80230042 0xd241218009068a) (w 0xbc00d8179013a 0x64031806900ce 0x164199401b8006 0x78c1a3818b0676)) (q (w 0x7ec11481f30446 0x99c0cf8239046e 0xa14144813f04ee 0x9ac0eb83a90682) (w 0x90c1a2810502f6 0xcdc0318069005e 0x2401080230036 0xfc19c803505c2))) (q (q (w 0x6e001801900ce 0x41412b8081068d 0x1c0e982870582 0xb8400d83490076) (w 0xd401180210012 0x64031806900ce 0xcfc04740038006 0x2606a80c4800f)) (q (w 0x6606380bb0191 0x7d200dc0d5018d 0xc17d403b812a 0x206009817480b3) (w 0x6e204ac277054d 0x7ba04ec1d30746 0x4140fe82390722 0x2e6121830e813f))))))) (q (q (q (q (q (q (w 0xf5205dc09901f9 0x98c11e40d58026 0x88c0ec822903e2 0xa7414a4103844e) (w 0x3e2097c1f10412 0x542010c0fd0042 0x15403340fd830a 0x5460a281708283)) (q (w 0x6f20b3c17f042d 0xe320bac1cd07ba 0x46c0474181835a 0x69418141858612) (w 0xc420cdc1ab035a 0x73c132825107e6 0x16c01383050336 0x30c07a80f3023a))) (q (q (w 0x49405e831305de 0x614047811f024e 0x42408382f90202 0x49618482fb05fa) (w 0x49404780bf0235 0xbec084810705f2 0x23a05fc30905fa 0x6541cd411b8612)) (q (w 0x15408e41258442 0x67e01a81408337 0x6f6150804900c9 0x26a0f2c38b046d) (w 0x2f408c409b8026 0x55c0a641ef823a 0x29405080c2829b 0x6060c5818083e7)))) (q (q (q (w 0x5140fd83c106ad 0x99c0b88239027e 0x75c142828904de 0xd340be834f035a) (w 0x2c00982d30542 0x19c034807b0092 0xc7c05f810100c2 0x32405780188093)) (q (w 0x37401480488033 0x2c4120420181fe 0x7bc14140b1823a 0x3cc0848107063e) (w 0x3040cf41ef8402 0x6b41de419f823a 0xfbc1ae8191069e 0xa1414382770582))) (q (q (w 0x61c09081d103aa 0x8560a283ec8427 0xbdc1a78285035a 0x8be0c381930322) (w 0xd6405782110419 0xa8c14981ed03b6 0xd6c0fe80cd042e 0x8bc0f0835d0486)) (q (w 0xd5c0be821306be 0xe5c033420d80d2 0x84e03380be8423 0x12403b820d05e5) (w 0x84c00782d300c2 0xd540478211069a 0x3cc0f78099033e 0x41c05f82010122))))) (q (q (q (q (w 0xc05f40498212 0x2fc01a8049033f 0x7341f48216806b 0xd440fe818300ea) (w 0xd6c1ab82d305e6 0x26402a804f00ae 0x32406580d1019e 0x2fc0cf8035018a)) (q (w 0x50c0c4834e8093 0x6ec1ab814f0292 0x9bc13f809902e2 0x56c0b0828501fe) (w 0x5f40e6817503aa 0xd34179835100ea 0x9c1a9831905a6 0x154027802500ae))) (q (q (w 0x4c007800b0096 0xd4024819f0072 0xe40de4049817e 0x32e02a831e818b) (w 0x12605f80350092 0x56e02a8355011d 0x42408380350092 0x892024c0bf033e)) (q (w 0xa241ae8267053e 0x2640e9818103be 0x640d681cd00da 0x2bc1a7804b0202) (w 0x41c084815b063e 0xbcc0138025033e 0x12402b8351009e 0x3fa00cc035017e)))) (q (q (q (w 0xc7c01280190182 0x2fc01a819f0072 0xd405f80550092 0x3fc06080c48033) (w 0x15418f8025004e 0x67c01c80490032 0x43a00cc0bf006a 0x40c1ae40358142)) (q (w 0xd7c09081cf04ca 0xd5c04f835b0486 0xb8c17983510132 0x13c00c8101063e) (w 0x9407f809100ae 0x6a409f81a50356 0x52024c043004e 0x26a00ac14f0132))) (q (q (w 0x6403e409b8296 0x3c0218061015f 0x11205fc0490732 0x6ac09f804582fa) (w 0x3fc01481a50352 0x184034800b0132 0xb4c009834d0086 0xe32062c399001e)) (q (w 0x40e4825d009a 0x9bc0b7816101b2 0x11414281490286 0xd440d9817d03ae) (w 0x2fc0c3818f00ba 0xb4c062814f06ae 0xd4c18c82e3069a 0x1a400580190696)))))) (q (q (q (q (q (w 0xe64009800f00c2 0x9aa024c0430092 0x12418f40bf8306 0x1c603880be8093) (w 0xb7c167832b065a 0x3160e682f2817f 0xee2024c0490665 0x30408e40d980aa)) (q (w 0x41e06e80ff0207 0xb42016c02d0349 0xfc033800f020e 0x2ba083c04900aa) (w 0xa057c107002e 0xf5c02f80c107ca 0x36402480af00a2 0x541f2405f8092))) (q (q (w 0x4c0838017010a 0xfc024805500ce 0xa408e40178032 0x12402f8055002e) (w 0x26c03c8014802f 0xf9401680670142 0x10c02a80d901ba 0x2c41568282802b)) (q (w 0xf94050831d01ba 0xc7400a804300aa 0x5600c8049002e 0xb6200bc2a906d9) (w 0xfd2016c2db0456 0xa408c403f84f2 0x57c182805b038a 0x7b4185404982b2)))) (q (q (q (w 0x20c05b81f280b7 0x674138816c80bf 0x26e0b18172810b 0x2be0d681b305cd) (w 0x10c0d2802901f5 0x3660ef82268163 0x28e05380a3018d 0x882053c03d0789)) (q (w 0xe4a083c1950466 0x53a07ec19701fa 0x48600a80fb0052 0x50e1b781450701) (w 0x3fa074c0e901f5 0x4820a4c03d01c2 0x55c10341218086 0x2540d0414b83ea))) (q (q (w 0x53e01c8060812b 0xc2a0abc1cd07cd 0x56e09f81450782 0xe7a0a6c14d03f1) (w 0x5b601e83b5007a 0x5ce1ba822b06ed 0x8e20bac01501f5 0x37c09241818716)) (q (w 0x60e0f3808e824b 0xdb20c4c0db011d 0xe920cac2d902fe 0x2a41e081b1027e) (w 0xab411481df0236 0x7c1818223044e 0xae401780410046 0x2b405982fb01be))))) (q (q (q (q (w 0xb7408082fd05f2 0x6c404a419f8032 0xf94020802f0606 0x7d40fc81fb027e) (w 0x6416e810105fa 0x3fc00f82ac812b 0x2b4184811b0312 0x6a617c82fd05f6)) (q (w 0x8e416281fd0171 0x9dc15b80b9846e 0x8fc12b8312837b 0x46408f81c1038e) (w 0x6c40de83f5060a 0x8c00f802f0606 0x40406e83e50082 0xc2c188801905ba))) (q (q (w 0x2cc17d81e3012a 0x2560cf82f905fa 0x2e2024c04905f9 0x8b409d40b98202) (w 0x1fe10f821d00fe 0x12409dc1770601 0x7c4104813f02b2 0x2e415b82930536)) (q (w 0x24c060811b01d6 0x2b405580950122 0xbe417e80b3061a 0xe74185404985f6) (w 0x86c0f182fb0092 0x12617c82fd0166 0x24404c829300b5 0x2a411c81a9056e)))) (q (q (q (w 0x40417c82fb03f6 0x77c077822080b7 0x67c04980990236 0x2b405982fb01be) (w 0x1220bbc2fd05f2 0x26418583c300b6 0xbe417e80b305f6 0xabc03f40498436)) (q (w 0x4bc182829502ba 0x4fc0c3818f03e2 0x6ac0da81a7034a 0xc2c07283c30092) (w 0x24c04c80f50236 0x2ac18382ff0122 0xbf4059830d015a 0x86c00c82dd05f2))) (q (q (w 0x4ea024c09505f6 0x82409f815b02b2 0xadc149829b03e2 0xf0c0d8805b0172) (w 0x24404c80c10616 0xc3405582fb012a 0xb7417c82fd0166 0x124181821b0032)) (q (w 0x64075810e8093 0xbf4044818480b7 0x3fa03fc05b05f2 0x1241884089803e) (w 0x8ec0ef81250093 0x25617c82fd0166 0x46404a80990111 0x22617c82fd022e)))))))) (q (q (q (q (q (q (q (w 0x22204ac1b107e9 0xc2402d807f0312 0x5dc024405b85fa 0x1fe17e81170093) (w 0xbf417c80db0309 0x3ac093811a8113 0x16c18980890173 0xc4c05c807f05fa)) (q (w 0x30a02dc2fd00b6 0xbe405280a10092 0x472024c2fb00b6 0x37402480fb003e) (w 0x9a202dc2fd05f6 0xbec02482fd022a 0x714182407f80b6 0x5a417d408982b2))) (q (q (w 0x82203fc07f05fa 0x9dc14d80950112 0x6c4161805b0156 0xbe4059830d020a) (w 0xbf403f81130622 0xb7405983c300b6 0x3ec0178023078e 0x24c08d81230626)) (q (w 0xbec024811101f2 0x1fc02d82f9015a 0x26407c408985fa 0xf6c18180890616) (w 0xbec024807f0222 0x1fe17e805b05f2 0x3ec04c802301b1 0x2cc03f80df07c2)))) (q (q (q (w 0xbec02482fd05f2 0x10c05d404980b6 0x1fe07882aa80b7 0x5bc0a2815f06f9) (w 0x37c111408982e2 0x260078008812b 0x52a01dc2030075 0x1aa051c1f50146)) (q (w 0x2b606e83e5003e 0xf92031c00f00c5 0xf415c40b9807a 0x36606e811c8177) (w 0x3fc072c0c10281 0xce41a7819b007a 0xce406e83250092 0x3340b340f1869e))) (q (q (w 0x44605483de81f3 0x4aa089c0930041 0x45608c811d017a 0xb5a08bc1cb0479) (w 0x13208dc2db0396 0xb2a026c24b04b6 0xb8a091c06d00ea 0x1c416941258366)) (q (w 0xd42038c35706b6 0x6bc1a740c5818a 0x1c4171412785c6 0x4ae02b828e80e3) (w 0x1fa097c04302e9 0x3ac074407f81b6 0xb4c0fe828c81b7 0xd3a074c35b06ae))))) (q (q (q (q (w 0x374097413b835a 0x56e02282d28297 0xeca0aec0e107b5 0x41405f415f8082) (w 0xfbc17540bf85be 0x59e082812d05da 0x41a0b7c07305c5 0x55415c407f80fe)) (q (w 0x1e4147410781be 0x64053804882eb 0xf1c1db83e482ef 0x1ec1d74037806e) (w 0x61600783d280f7 0x45e0e582b5022d 0x3a2014c02901fd 0xf92074c2d3019a))) (q (q (w 0x5020aac0dd02aa 0x5ec1918011007a 0x1cc08280bf04d6 0x4619582f905be) (w 0xe1a03dc07b05f1 0x4403d82cf00ea 0xb7a008c32b03fa 0x4600881b3006e)) (q (w 0x184094800f00f9 0xf402a811900ce 0x64053403781ba 0xde024803700f7) (w 0x2be0a5807b015d 0x4612280370021 0xed404d804f0189 0x324067803d016e)))) (q (q (q (w 0x4fc04f8091018e 0x5e40bd834d0102 0x1c40c0826b001e 0xd5c0fe82e3020a) (w 0x61407440718092 0x12418f80710072 0x6405840398022 0x1240d581250276)) (q (w 0x53c02782f280e3 0xe4034816f00da 0x46008804900e2 0x441ad80370659) (w 0x6940784011848a 0x36201bc1ab035a 0x4a40b440398166 0x2061dd815080e3))) (q (q (w 0x24c0768047021d 0x57413680ff0056 0xae02080e10322 0x552020c077029d) (w 0x1f2023c2f9007a 0x184033800f00f6 0x1ee0248077807a 0x5c016817d0111)) (q (w 0x3c0b381e502e6 0xed413782c10016 0xf4142828700ce 0x11200bc04903a6) (w 0x46c1b781430016 0xf40ba80d500ce 0x10400b81cb06ee 0x124057804900f6)))))) (q (q (q (q (q (w 0x1240388076802f 0x12200bc047002e 0x5e00b802d8296 0x5a038c11f02d1) (w 0xbe200bc0470072 0x1fa023c107007a 0x47405981df0486 0x4400b804701be)) (q (w 0x3c02282d6802f 0xdac03381450016 0x2bc06a803d06e2 0xde402483270296) (w 0x11e18f8017802e 0x45c03bc12d03c9 0xd741af822b0396 0x90c07881ad00f7))) (q (q (w 0x48203fc0170022 0x11c03f804901aa 0x3c0a2815a80ff 0xf4033834d0016) (w 0xac078804901aa 0x5c023807f06ae 0x1fc01580f1035a 0x24c061402b808e)) (q (w 0xac1a8404781a6 0x41415e4017802e 0xab400c80348057 0xf406e80a701fe) (w 0x8ac15f40358092 0x6b40af80f080ff 0x1dc03f40898356 0xac17140778456)))) (q (q (q (w 0xbcc0c38041043a 0x1dc0e381d10382 0xd64024822b03b6 0xae1ab835d06be) (w 0x5141ec817d05a5 0x4841a6817501e2 0x70c179815902c6 0x12403b81c703a2)) (q (w 0xac1ab835d06be 0x5c0448017006a 0xa1410a834c8057 0x71c0df81d301fa) (w 0xaa01ac18706ae 0x702015c0110486 0x1de00b802b0326 0x4640c981eb0129))) (q (q (w 0x1dc18f807f81be 0xe6a044c0170056 0x38413082230332 0xd407840918092) (w 0x124048818d0276 0x22400b807f0022 0x44121802b00ee 0x5c02a82f8802f)) (q (w 0x154024402b863e 0xd4203bc017006b 0xda03bc07700f6 0x5c03b801f004e) (w 0x1dc02b804880ef 0x1de0088243002e 0x1ee0128027044d 0x1fe0ef8077002e))))) (q (q (q (q (w 0x83c1c781790431 0x4f40c1820501a2 0x404077839b0126 0x3ec07f80370452) (w 0x7c013807b0446 0x1fc0158243004a 0x5e008801700ee 0xae034828f05f1)) (q (w 0x5a01bc069051d 0xae17c80cb0056 0xde00b80370091 0x13c032800f0245) (w 0xdc0248069003e 0x2d200bc02b002e 0x5c199401f81c6 0xde06682d88057))) (q (q (w 0x1de028807900c1 0xb1a03dc09707c9 0x264008407f8456 0xf4187401187ca) (w 0x940e240118022 0x2460bd826a8113 0x5c204ac1ff05bd 0xab4047409782fe)) (q (w 0x32c024409b8142 0x2be01e831c813f 0x2f4047807b002d 0x5a406e80db023a) (w 0xc74194831f015e 0x12203dc049013e 0x27e02c808f807a 0x5b2057c04f0769)))) (q (q (q (w 0x194057807d0032 0x12402c809f0026 0x4bc093409f80f6 0xbcc1a8802502ae) (w 0x12e025814100ae 0xed4032806902b2 0x61400e81970026 0xf4009806500f2)) (q (w 0x5640978152803b 0x31c04c804b004a 0x1940348079003a 0x27c01e83b5030a) (w 0x16403d80490026 0x12402a834c803b 0x960248067003a 0x741a6810300f5))) (q (q (w 0x9402a80dd01fe 0x164024801d069a 0x960248059007a 0x2f404d81830761) (w 0x3ac05080df0792 0x37c07d80ff07d6 0x1961f1831e8097 0xb8a022c0450049)) (q (w 0x35c15d407b820a 0x86c0ec81e1043e 0x5600a8048813f 0xf3401380230095) (w 0x2be1568114804f 0x264024814903c5 0x774056835c8163 0x2b602c80990162))))))) (q (q (q (q (q (q (w 0xcbc0ee8055003d 0x7e02480ad063e 0x9e18f8027065d 0x2b6012816b0299) (w 0x5402d40b18132 0x2d604c814d00b7 0x12402c801f004e 0x2d200fc02502d6)) (q (w 0x2ba013c02502d6 0x2b4057c0f300aa 0x8ec0248027063e 0x124013831f014e) (w 0x124013831f005a 0xc7c0578048815b 0x42c15b807e815f 0x3fc06b821f00ff))) (q (q (w 0x40400c82df015e 0xc940c581d9014e 0x124056831f005a 0x12401e801f0476) (w 0x62c03f809e815f 0x6408080f105c6 0xf41f28049007a 0x2bc04c805b0042)) (q (w 0xc00f8049015a 0x78c013401f8092 0x14401c80bb00ff 0x52403f40398132) (w 0x77405840ad8132 0x51c01881a2815f 0x6e40dd8161009a 0x27c159827d0502)))) (q (q (q (w 0xd74013818b007a 0x8400c82e3015e 0xc641a580f1015a 0x9404c805b0072) (w 0x584026402780ba 0xfc04e838d0062 0x1a404a80318316 0x940258061065e)) (q (w 0xb7c18a832100ba 0xc9418f80510082 0x9c18f802d007a 0x72c02c801f0092) (w 0x9e0278048803f 0x9e01383d50091 0x5f403a808103a9 0x3c4016c0250396))) (q (q (w 0x2c00782d30242 0x940b58049004e 0x9e199801f06ae 0xb54018c1af0061) (w 0xb416c82c9059a 0x17407881cb004a 0x2c03b80410296 0x12c030806900ce)) (q (w 0xf4024802700a2 0x39408e402d8092 0xfe06e83e50073 0x1cc018804b06fd) (w 0xdcc012808f0396 0xba400f831b06ca 0x1640a5802d0082 0x12402e802700a2))))) (q (q (q (q (w 0x3040334027803e 0x47408a82ad01ee 0x9c02a804901ba 0xc047823b0092) (w 0x7c00b40278092 0xc72013c0270666 0xc740aa8027011e 0x7e013831f003e)) (q (w 0x1bc12a80710261 0x640a882eb04ea 0x29c1bf83750202 0x1541a3807f0296) (w 0x3c1b682d9032a 0x3c01b800b0026 0x1ac1a3803d00ce 0x9e024835d065e))) (q (q (w 0x9c1ae80dd068d 0x9c01a835c804f 0x594011803e804f 0x5ac1c2801f06f6) (w 0x1ac0248347004a 0xe0c121835d065e 0x1241ae8055004e 0x8c06e835c8047)) (q (w 0x26400b4023868e 0xb6009814c804f 0xd7a018c00f00cd 0x7740114035803e) (w 0x8e0a48022806f 0x7e198801f064d 0xf6201ac03506a1 0xb4051403f82f6)))) (q (q (q (w 0x7a41ce8016805b 0x21c003828303ce 0x1e04d808b011a 0x4cc0be81b307b1) (w 0x1a408682e5026a 0x13c030807905aa 0xc8200bc3350086 0xe6400b83610026)) (q (w 0xb92009c335009e 0xcd41a581af02ee 0xb5403c8062802f 0x14400b808502fa) (w 0x741b0834b0642 0x4d4099801306c6 0x8241b34013826e 0x92400480ab0166))) (q (q (w 0x5f413d836905aa 0x5c042819d007e 0xd2c190814b06c6 0x4e409a8133004a) (w 0xbd40368335026e 0xd6a004c0490026 0x122008c32d0022 0x43a009c3330256)) (q (w 0x6a00bc01901ce 0x5f4169800f004e 0x9413b828503ae 0x6618f80490666) (w 0xc7c02480570061 0x964019807c8037 0x14033800100a6 0xb4c022800d0016)))))) (q (q (q (q (w 0x640d0802f0036 0xd5c0a280690632 0xd440048049004a 0x8e415280f88003) (w 0x16012807b03fa 0xc7c04c80230091 0xaea004c3330056 0x12401e8021002e)) (q (w 0xc7c199802b0132 0x24c02f8020801b 0x5e006831f0666 0x62c15d808906a1) (w 0xdc01e80f10416 0x84088801503e6 0x340498049002e 0x3200bc333063e))) (q (q (w 0x6618f83330226 0x1a400080910021 0x940c583510026 0x49c171810106ae) (w 0x3c400683330212 0x5c0118019002a 0xccc00680930092 0x9cc04b4017863e)) (q (w 0x7dc04f813f0562 0xb4c0028357005a 0x2c0078009007a 0x2940548127018e) (w 0x1240128109002a 0x4418f800d0126 0x1600b80190666 0x714105803b0001)))) (q (q (q (w 0xd40db801300ae 0x54121812701e2 0x11c05b80190212 0xc7c1998049000a) (w 0xa2000c00d0106 0x340498049007a 0x6000831f0666 0x16024825f01ba)) (q (w 0x2602480550001 0x2e00080b90091 0x122006c11d0001 0x2c07a80f30072) (w 0x3e0048001000a 0x2400080650231 0x1400580f30142 0x2f40034011801e))) (w 0x34008801f07a2 0x2400580f3001e 0xc0008049000a 0x92))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1872410 : (runProg 5 (evenMask 217) (s1872410,get4 s1872410 0) p1872410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h23 h31 h32 h48 h55 h59 h60 h61 h67 h73 h95 h96 h97 h112 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have good : Claims4 f s1872410 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z2670,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,⟨(R u18 (R Z900 u2 2) 18),Z3739,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1394,(R Z3969 u15 15),Z1394,Z1394⟩,⟨(R u48 Z2028 48),Z4157,(R u48 Z2028 48),(R u48 Z2028 48)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R (R Z2960 u123 123) u125 125),(R u73 (R u65 Z446 65) 73),(R u73 (R u65 Z446 65) 73)⟩,⟨(R u82 Z998 82),Z3823,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u32 Z1516 32),(R Z4020 u23 23),(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R (R Z2195 u47 47) u59 59)⟩,⟨⟨(R u73 Z554 73),Z3222,(R u73 Z554 73),(R u73 Z554 73)⟩,⟨Z1167,Z3874,Z1167,Z1167⟩,⟨Z1751,(R Z4044 u27 27),Z1751,Z1751⟩,(R (R Z2325 u111 111) u125 125)⟩,⟨⟨(R (R Z773 u95 95) u111 111),Z3495,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R u73 Z1277 73),(R Z3923 u27 27),(R u73 Z1277 73),(R u73 Z1277 73)⟩,⟨Z1867,Z4079,Z1867,Z1867⟩,(R (R Z2538 u81 81) u97 97)⟩⟩,⟨⟨⟨Z250,(R (R Z2726 u55 55) u61 61),Z250,Z250⟩,⟨(R u82 Z910 82),Z3760,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1428,(R Z3974 u15 15),Z1428,Z1428⟩,Z2065⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z2965,(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,⟨(R u82 Z1011 82),Z3830,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1536,(R Z4027 u23 23),Z1536,Z1536⟩,(R (R Z2222 u111 111) u123 123)⟩,⟨⟨Z610,Z3318,Z610,Z610⟩,⟨(R (R Z1181 u95 95) u119 119),Z3895,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1765,(R Z4049 u27 27),Z1765,Z1765⟩,(R u48 Z2330 48)⟩,⟨⟨Z777,Z3620,Z777,Z777⟩,⟨(R u82 Z1319 82),Z3934,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u98 Z1936 98),Z4095,(R u98 Z1936 98),(R u98 Z1936 98)⟩,(R u98 (R u82 Z2583 82) 98)⟩⟩,⟨⟨⟨Z335,Z2788,Z335,Z335⟩,⟨Z917,Z3764,Z917,Z917⟩,⟨Z1478,(R Z3978 u15 15),Z1478,Z1478⟩,(R u73 Z2106 73)⟩,⟨⟨Z521,(R u60 Z2981 60),Z521,Z521⟩,⟨Z1058,Z3839,Z1058,Z1058⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z4033 u23 23),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,(R u60 Z2233 60)⟩,⟨⟨Z647,Z3333,Z647,Z647⟩,⟨Z1212,(R Z3901 u27 27),Z1212,Z1212⟩,⟨(R (R Z1796 u67 67) u97 97),(R Z4055 u29 29),(R (R Z1796 u67 67) u97 97),(R (R Z1796 u67 67) u97 97)⟩,(R u48 Z2345 48)⟩,⟨⟨(R u48 Z795 48),Z3683,(R u48 Z795 48),(R u48 Z795 48)⟩,⟨(R u82 Z1332 82),(R Z3944 u27 27),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R (R Z1983 u47 47) u55 55),Z4114,(R (R Z1983 u47 47) u55 55),(R (R Z1983 u47 47) u55 55)⟩,(R (R Z2620 u55 55) u59 59)⟩⟩,⟨⟨⟨Z377,(R Z2908 u119 119),Z377,Z377⟩,⟨Z961,Z3794,Z961,Z961⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z3985 u29 29),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R u98 Z2160 98)⟩,⟨⟨Z544,(R (R u60 (R Z3096 u59 59) 60) u64 64),Z544,Z544⟩,⟨(R u18 Z1095 18),Z3860,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u34 (R u1 Z1669 1) 34),(R Z4039 u27 27),(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩,(R (R Z2297 u47 47) u61 61)⟩,⟨⟨Z660,Z3427,Z660,Z660⟩,⟨(R (R (R Z1256 u9 9) u27 27) u29 29),Z3915,(R (R (R Z1256 u9 9) u27 27) u29 29),(R (R (R Z1256 u9 9) u27 27) u29 29)⟩,⟨Z1852,(R Z4060 u29 29),Z1852,Z1852⟩,Z2488⟩,⟨⟨Z805,Z3719,Z805,Z805⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z3963 u15 15) u23 23),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z2011,Z4127,Z2011,Z2011⟩,(R (R Z2646 u119 119) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z2680,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u82 Z906 82),Z3756,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R Z3970 u15 15),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨(R u48 Z2031 48),Z4162,(R u48 Z2031 48),(R u48 Z2031 48)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R (R Z2961 u123 123) u125 125),(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,⟨(R u82 Z1000 82),Z3826,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1533,(R Z4022 u23 23),Z1533,Z1533⟩,(R (R Z2196 u47 47) u59 59)⟩,⟨⟨Z557,(R u128 (R u127 Z3292 127) 128),Z557,Z557⟩,⟨(R (R Z1177 u95 95) u119 119),Z3875,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1752,(R Z4045 u27 27),Z1752,Z1752⟩,(R (R Z2326 u111 111) u125 125)⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z3561,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R u73 Z1280 73),(R Z3924 u29 29),(R u73 Z1280 73),(R u73 Z1280 73)⟩,⟨Z1892,Z4081,Z1892,Z1892⟩,(R (R Z2539 u81 81) u97 97)⟩⟩,⟨⟨⟨Z300,Z2745,Z300,Z300⟩,⟨(R u82 Z912 82),Z3761,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z3975 u15 15),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,Z2076⟩,⟨⟨(R u73 Z455 73),(R u60 Z2966 60),(R u73 Z455 73),(R u73 Z455 73)⟩,⟨Z1023,Z3831,Z1023,Z1023⟩,⟨(R Z1552 u96 96),(R Z4028 u23 23),(R Z1552 u96 96),(R Z1552 u96 96)⟩,Z2223⟩,⟨⟨Z618,Z3321,Z618,Z618⟩,⟨Z1182,Z3896,Z1182,Z1182⟩,⟨Z1789,(R Z4051 u29 29),Z1789,Z1789⟩,(R u48 Z2332 48)⟩,⟨⟨(R u48 Z792 48),Z3632,(R u48 Z792 48),(R u48 Z792 48)⟩,⟨(R u82 Z1325 82),Z3937,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z1958,Z4104,Z1958,Z1958⟩,(R u98 (R u82 Z2587 82) 98)⟩⟩,⟨⟨⟨Z346,Z2859,Z346,Z346⟩,⟨Z948,Z3784,Z948,Z948⟩,⟨Z1481,(R Z3980 u15 15),Z1481,Z1481⟩,(R u73 Z2109 73)⟩,⟨⟨(R (R (R Z533 u9 9) u15 15) u27 27),(R Z3017 u124 124),(R (R (R Z533 u9 9) u15 15) u27 27),(R (R (R Z533 u9 9) u15 15) u27 27)⟩,⟨Z1064,Z3840,Z1064,Z1064⟩,⟨(R u34 (R u1 Z1663 1) 34),(R (R Z4034 u27 27) u29 29),(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩,(R u60 (R u48 Z2242 48) 60)⟩,⟨⟨Z648,Z3335,Z648,Z648⟩,⟨Z1215,(R Z3902 u29 29),Z1215,Z1215⟩,⟨(R u98 Z1826 98),(R Z4057 u29 29),(R u98 Z1826 98),(R u98 Z1826 98)⟩,(R (R u48 (R Z2458 u47 47) 48) u64 64)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z3684,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1369,(R Z3945 u29 29),Z1369,Z1369⟩,⟨(R (R Z2008 u111 111) u119 119),Z4118,(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩,(R (R Z2641 u119 119) u123 123)⟩⟩,⟨⟨⟨Z378,Z2912,Z378,Z378⟩,⟨(R (R Z966 u67 67) u81 81),Z3801,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R (R Z1497 u95 95) u125 125),Z4005,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,Z2170⟩,⟨⟨Z545,Z3177,Z545,Z545⟩,⟨(R u82 Z1103 82),Z3861,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u34 (R Z1729 u2 2) 34),(R Z4040 u27 27),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,(R (R Z2299 u47 47) u61 61)⟩,⟨⟨(R u73 Z663 73),Z3445,(R u73 Z663 73),(R u73 Z663 73)⟩,⟨Z1262,Z3917,Z1262,Z1262⟩,⟨Z1854,(R Z4061 u29 29),Z1854,Z1854⟩,Z2499⟩,⟨⟨Z808,Z3721,Z808,Z808⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z3964 u15 15) u27 27),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u48 Z2019 48),Z4130,(R u48 Z2019 48),(R u48 Z2019 48)⟩,Z2647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z2697 u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u82 Z907 82),Z3758,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R Z3971 u15 15),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨Z2043,Z4166,Z2043,Z2043⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R Z2962 u123 123),(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,⟨(R u82 Z1007 82),Z3828,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1534,(R Z4023 u23 23),Z1534,Z1534⟩,(R (R Z2219 u111 111) u123 123)⟩,⟨⟨Z565,(R u128 (R (R (R Z3316 u96 96) u112 112) u124 124) 128),Z565,Z565⟩,⟨(R (R Z1179 u95 95) u119 119),Z3876,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1763,(R Z4046 u27 27),Z1763,Z1763⟩,(R (R Z2328 u111 111) u125 125)⟩,⟨⟨(R (R Z775 u95 95) u111 111),Z3613,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨Z1288,Z3926,Z1288,Z1288⟩,⟨(R (R Z1901 u69 69) u97 97),Z4091,(R (R Z1901 u69 69) u97 97),(R (R Z1901 u69 69) u97 97)⟩,(R u34 (R u18 Z2557 18) 34)⟩⟩,⟨⟨⟨Z304,(R (R Z2748 u119 119) u125 125),Z304,Z304⟩,⟨(R u82 Z914 82),Z3762,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z3976 u15 15),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,Z2102⟩,⟨⟨(R Z511 u66 66),(R u60 Z2968 60),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1051,Z3833,Z1051,Z1051⟩,⟨(R u32 (R u31 Z1607 31) 32),(R Z4030 u23 23),(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩,(R u60 (R u48 Z2229 48) 60)⟩,⟨⟨(R (R (R Z639 u9 9) u15 15) u29 29),Z3323,(R (R (R Z639 u9 9) u15 15) u29 29),(R (R (R Z639 u9 9) u15 15) u29 29)⟩,⟨(R u32 Z1202 32),Z3898,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R Z1794 u67 67) u97 97),(R Z4053 u29 29),(R (R Z1794 u67 67) u97 97),(R (R Z1794 u67 67) u97 97)⟩,(R u48 Z2333 48)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z3641,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u82 Z1328 82),Z3939,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R (R Z1979 u47 47) u55 55),Z4111,(R (R Z1979 u47 47) u55 55),(R (R Z1979 u47 47) u55 55)⟩,(R (R Z2616 u55 55) u59 59)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z2883 u55 55) u64 64),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z950,Z3786,Z950,Z950⟩,⟨Z1490,(R Z3981 u23 23),Z1490,Z1490⟩,(R u98 Z2151 98)⟩,⟨⟨(R u73 Z539 73),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R u73 Z539 73),(R u73 Z539 73)⟩,⟨(R (R Z1072 u69 69) u81 81),Z3854,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R Z4036 u27 27),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,(R u60 Z2243 60)⟩,⟨⟨(R u73 Z656 73),Z3339,(R u73 Z656 73),(R u73 Z656 73)⟩,⟨Z1218,Z3904,Z1218,Z1218⟩,⟨(R u98 Z1827 98),(R Z4058 u29 29),(R u98 Z1827 98),(R u98 Z1827 98)⟩,(R (R u48 (R Z2459 u47 47) 48) u64 64)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z3688,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1375,Z3947,Z1375,Z1375⟩,⟨(R (R Z2009 u111 111) u119 119),Z4121,(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩,(R (R Z2642 u119 119) u123 123)⟩⟩,⟨⟨⟨Z399,(R (R Z2933 u59 59) u61 61),Z399,Z399⟩,⟨(R u18 Z985 18),Z3803,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z4017 u23 23) u27 27),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R (R Z2191 u47 47) u59 59)⟩,⟨⟨(R u73 Z550 73),(R (R Z3200 u61 61) u64 64),(R u73 Z550 73),(R u73 Z550 73)⟩,⟨(R u82 Z1107 82),Z3866,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u98 Z1736 98),(R Z4042 u27 27),(R u98 Z1736 98),(R u98 Z1736 98)⟩,(R (R Z2300 u47 47) u61 61)⟩,⟨⟨Z671,Z3446,Z671,Z671⟩,⟨(R u73 Z1273 73),(R Z3919 u15 15),(R u73 Z1273 73),(R u73 Z1273 73)⟩,⟨Z1860,(R Z4062 u29 29),Z1860,Z1860⟩,Z2525⟩,⟨⟨(R (R Z829 u96 96) u112 112),Z3722,(R (R Z829 u96 96) u112 112),(R (R Z829 u96 96) u112 112)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z3965 u15 15) u29 29),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u48 Z2020 48),Z4153,(R u48 Z2020 48),(R u48 Z2020 48)⟩,(R u60 Z2652 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),(R Z2699 u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u82 Z909 82),Z3759,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1423,(R Z3973 u15 15),Z1423,Z1423⟩,Z2064⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R (R Z2964 u123 123) u125 125),(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,⟨(R u82 Z1009 82),Z3829,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1535,(R Z4024 u23 23),Z1535,Z1535⟩,(R (R Z2221 u111 111) u123 123)⟩,⟨⟨Z607,Z3317,Z607,Z607⟩,⟨(R (R Z1180 u95 95) u119 119),Z3881,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1764,(R Z4047 u27 27),Z1764,Z1764⟩,Z2329⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z3619,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1316 82),Z3929,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u34 Z1924 34),Z4093,(R u34 Z1924 34),(R u34 Z1924 34)⟩,(R u98 (R u82 Z2577 82) 98)⟩⟩,⟨⟨⟨Z334,Z2783,Z334,Z334⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z3763,(R u82 (R (R Z916 u66 66) u81 81) 82),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z3977 u15 15),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,(R u73 Z2103 73)⟩,⟨⟨Z512,(R u60 Z2977 60),Z512,Z512⟩,⟨Z1053,Z3835,Z1053,Z1053⟩,⟨(R u32 (R u31 Z1611 31) 32),(R Z4031 u23 23),(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩,(R u48 Z2230 48)⟩,⟨⟨(R u73 Z645 73),Z3325,(R u73 Z645 73),(R u73 Z645 73)⟩,⟨Z1211,(R Z3900 u23 23),Z1211,Z1211⟩,⟨(R (R Z1795 u67 67) u97 97),(R Z4054 u29 29),(R (R Z1795 u67 67) u97 97),(R (R Z1795 u67 67) u97 97)⟩,Z2339⟩,⟨⟨(R u32 Z794 32),Z3680,(R u32 Z794 32),(R u32 Z794 32)⟩,⟨(R u82 Z1329 82),(R Z3940 u15 15),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R (R Z1982 u47 47) u55 55),Z4113,(R (R Z1982 u47 47) u55 55),(R (R Z1982 u47 47) u55 55)⟩,(R (R Z2619 u55 55) u59 59)⟩⟩,⟨⟨⟨Z353,(R (R Z2884 u55 55) u64 64),Z353,Z353⟩,⟨Z952,Z3793,Z952,Z952⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z3983 u27 27),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R u98 Z2158 98)⟩,⟨⟨(R u73 Z541 73),(R (R u60 (R Z3094 u59 59) 60) u64 64),(R u73 Z541 73),(R u73 Z541 73)⟩,⟨(R (R Z1074 u69 69) u81 81),Z3858,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R Z4038 u27 27),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,Z2276⟩,⟨⟨(R u73 Z657 73),Z3399,(R u73 Z657 73),(R u73 Z657 73)⟩,⟨Z1235,Z3908,Z1235,Z1235⟩,⟨(R u98 Z1828 98),(R Z4059 u29 29),(R u98 Z1828 98),(R u98 Z1828 98)⟩,(R (R u48 (R Z2460 u47 47) 48) u64 64)⟩,⟨⟨Z804,Z3716,Z804,Z804⟩,⟨(R Z1388 u95 95),Z3950,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2010 u111 111) u119 119),Z4123,(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩,(R (R Z2645 u119 119) u123 123)⟩⟩,⟨⟨⟨(R u73 (R u65 Z443 65) 73),(R (R Z2938 u59 59) u61 61),(R u73 (R u65 Z443 65) 73),(R u73 (R u65 Z443 65) 73)⟩,⟨(R u18 Z986 18),Z3806,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1500,(R (R Z4018 u23 23) u29 29),Z1500,Z1500⟩,(R (R Z2193 u47 47) u59 59)⟩,⟨⟨(R u73 Z551 73),(R u128 Z3219 128),(R u73 Z551 73),(R u73 Z551 73)⟩,⟨(R u82 Z1113 82),Z3868,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1746,(R Z4043 u27 27),Z1746,Z1746⟩,Z2307⟩,⟨⟨Z755,Z3489,Z755,Z755⟩,⟨Z1274,(R Z3922 u23 23),Z1274,Z1274⟩,⟨Z1866,(R Z4064 u29 29),Z1866,Z1866⟩,(R (R Z2537 u81 81) u97 97)⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z3733,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z3967 u15 15),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z2021,Z4155,Z2021,Z2021⟩,(R u60 Z2664 60)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1872410 ok1872410)
