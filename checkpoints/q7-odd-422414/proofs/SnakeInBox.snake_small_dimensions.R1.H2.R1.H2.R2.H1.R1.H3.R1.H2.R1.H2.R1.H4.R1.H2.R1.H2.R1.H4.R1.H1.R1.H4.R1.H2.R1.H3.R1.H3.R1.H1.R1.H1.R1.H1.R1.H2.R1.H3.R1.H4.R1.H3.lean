import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 133056611369066) (lf 548871) (lf 548871)) (lf 7852204085) (lf 12617996332616565440534) (lf 3195205)) (node (lf 30238247673863) (lf 4094124077) (lf 1777873) (lf 3441009)) (node (lf 10805813393) (lf 126457663258823) (lf 1941613) (lf 10201464856)) (node (lf 15772115115) (lf 936862535504150670) (lf 778303) (lf 12483076154))) (node (node (lf 1269901) (lf 11437260579116744491030) (lf 12691760790363645214744) (lf 3539279)) (node (lf 7969714099905612644488) (lf 516151) (lf 893029) (lf 3473785)) (node (lf 56628003282983) (lf 15638143177) (lf 1657386792527921232) (lf 10469900316)) (node (lf 8707709976289488486540) (lf 14027399313) (lf 3424537) (lf 16241279043))) (node (node (lf 43433863536647) (lf 66524279136297) (lf 12765570287955625000986) (lf 3440987)) (node (lf 14698373275) (lf 1441185969377509408) (lf 127558852591782) (lf 3539327)) (node (lf 3288670247) (lf 14698537163) (lf 134156727894194) (lf 983075)) (node (lf 62125695688745) (lf 119861130461395) (lf 3424553) (lf 126458199326806))) (node (node (lf 7674638256168252850316) (lf 33539064422427) (lf 68725718491165) (lf 3506535)) (node (lf 10738679958) (lf 125358554317000) (lf 1925227) (lf 133050571571216)) (node (lf 15637749897) (lf 15906611405) (lf 134705476960436) (lf 102266795671606)) (node (lf 63225878454323) (lf 14832836821) (lf 3522871) (lf 15704342629)))) (node (node (node (node (lf 2617368583) (lf 983152) (lf 2617368583) (lf 2617368583)) (lf 12685058227) (lf 118211661586583) (lf 3342661)) (node (lf 12282175639) (lf 68723570860061) (lf 1859683) (lf 3359091)) (node (lf 417827) (lf 5973286983) (lf 68727060930637) (lf 10469269532)) (node (lf 4094009387) (lf 1712209) (lf 3195139) (lf 12483166266))) (node (node (lf 1400975) (lf 100617327796375) (lf 14564384921) (lf 3195219)) (node (lf 50029725442067) (lf 4228309039) (lf 1941733) (lf 3375485)) (node (lf 56628540137479) (lf 50033081294923) (lf 1990771) (lf 11677319203)) (node (lf 11142112670088899674126) (lf 63227757764691) (lf 3326235) (lf 119860592590926))) (node (node (lf 11745239183) (lf 3825541145) (lf 121510733439131) (lf 3244381)) (node (lf 85837127663781805736280084) (lf 680003) (lf 62129454243913) (lf 95667175669776)) (node (lf 7046897705) (lf 5436448843) (lf 68727597867123) (lf 11677491246)) (node (lf 7583703085) (lf 1744981) (lf 3359023) (lf 14362280022))) (node (node (lf 3422773267) (lf 11584834534455803985946) (lf 14832853149) (lf 3359083)) (node (lf 1318945) (lf 56630687899719) (lf 1630362445917470794) (lf 10200834072)) (node (lf 58827831877675) (lf 44535523139655) (lf 1693419988130267224) (lf 119858981978166)) (node (lf 92487031301390908245950482) (lf 16443416725) (lf 3473723) (lf 16241279077)))) (node (node (node (node (lf 13745036271623) (lf 1015928) (lf 13745036271623) (lf 13745036271623)) (lf 12685058197) (lf 118211594469526) (lf 3244363)) (node (lf 117659959230615) (lf 8389107741) (lf 106994141370980030466244642) (lf 3539315)) (node (lf 1482921) (lf 7047159881) (lf 110016824868412175078228012) (lf 10469531676)) (node (lf 7315365933) (lf 62127843418129) (lf 3326211) (lf 13825065027))) (node (node (lf 1663147) (lf 101167352037526) (lf 1794139) (lf 3408215)) (node (lf 1286299) (lf 4228259873) (lf 1612345848116297766) (lf 3473789)) (node (lf 100617059377319) (lf 12175328519691929477186) (lf 1666395641519816786) (lf 13825064995)) (node (lf 792729753094504590) (lf 63227757748243) (lf 3195173) (lf 128656685744206))) (node (node (lf 1695887) (lf 101717107974297) (lf 120960977617050) (lf 3514795)) (node (lf 8117414157133615939732) (lf 630857) (lf 66528037642313) (lf 113259361976336)) (node (lf 12416524455) (lf 7315529805) (lf 68727597867093) (lf 11677769774)) (node (lf 97318524526737) (lf 6241853525) (lf 3522863) (lf 126458467762266))) (node (node (lf 46732801122323) (lf 103916399583387) (lf 6376087639) (lf 3506539)) (node (lf 2214797329) (lf 56630687883271) (lf 130307900334283) (lf 10201096216)) (node (lf 10994736881380184383522) (lf 52232104534031) (lf 68727329366109) (lf 12214730806)) (node (lf 133603213631667) (lf 48934106587159) (lf 3375425) (lf 1015909)))) (node (node (node (lf 110512261177481) (lf 31339772796951) (lf 48934106505241) (lf 3408207)) (node (lf 84628054252200188107210772) (lf 103916332548252) (lf 133056612303075) (lf 3375481)) (node (lf 1876149) (lf 15638012103) (lf 130307430383788) (lf 10469810204)) (node (lf 12685025453) (lf 114912858316945) (lf 3482023) (lf 1876035))) (node (node (lf 112710479126669) (lf 66524279136309) (lf 51133398278171) (lf 3539287)) (node (lf 14698127515) (lf 3825606689) (lf 127008828350631) (lf 3408255)) (node (lf 100067236446375) (lf 129207314784459) (lf 134706483716275) (lf 15435874339)) (node (lf 96218677297294) (lf 120410953392339) (lf 3326245) (lf 13825441870))) (node (node (lf 44532435656719) (lf 101716906541208) (lf 68725718605909) (lf 3359079)) (node (lf 10805797007) (lf 1876169) (lf 108807751488355205353373736) (lf 15369109520)) (node (lf 11879653513) (lf 15906480331) (lf 112434528969722038816768052) (lf 11677859886)) (node (lf 1466419) (lf 14564368595) (lf 3359031) (lf 14630715482))) (node (node (lf 116560313385109) (lf 103366643761306) (lf 1810649) (lf 3342701)) (node (lf 10805780625) (lf 127007486189767) (lf 129758144512170) (lf 10201374744)) (node (lf 12550774955) (lf 12322848423038629232654) (lf 1711436585663037500) (lf 12482797626)) (node (lf 1482805) (lf 52232641470487) (lf 3506497) (lf 133056342933606))))) (node (node (node (node (node (lf 548883) (lf 15704457322) (lf 548883) (lf 548883)) (lf 7852236853) (lf 119311441748167) (lf 3227973)) (node (lf 47832447000599) (lf 4094124061) (lf 1777825) (lf 3457393)) (node (lf 10805780625) (lf 126458200129735) (lf 68727060930667) (lf 133051108442136)) (node (lf 1053944579064430763) (lf 114363102478478) (lf 25636356158) (lf 15369453626))) (node (node (lf 1400973) (lf 101717107957927) (lf 14564384981) (lf 3244369)) (node (lf 7969822190145161576596) (lf 516143) (lf 958565) (lf 3539321)) (node (lf 56628540153895) (lf 15638012041) (lf 1657386792527921200) (lf 133051376877596)) (node (lf 1433647) (lf 941365585509941392) (lf 3490073) (lf 983107))) (node (node (lf 1187983) (lf 66524279136281) (lf 12765570287955624935450) (lf 3473755)) (node (lf 14698373275) (lf 1441184869865881632) (lf 127008761233574) (lf 83572547584016)) (node (lf 3825541159) (lf 15772278987) (lf 134156727763122) (lf 1015843)) (node (lf 3288719377) (lf 133055269994707) (lf 3162411) (lf 128657222615126))) (node (node (lf 7674638256168252850312) (lf 32439015923739) (lf 12839352759550854397980) (lf 3539303)) (node (lf 10738679950) (lf 1630279) (lf 59930565173291) (lf 9664659472)) (node (lf 1400875) (lf 15906480269) (lf 66528306077785) (lf 12214362166)) (node (lf 32439284424723) (lf 16443449557) (lf 3359035) (lf 15705350250)))) (node (node (node (node (lf 4764852231) (lf 1015920) (lf 4764852231) (lf 4764852231)) (lf 16443154611) (lf 118761685926086) (lf 3211591)) (node (lf 14429659287) (lf 4094074909) (lf 63229100089443) (lf 3391859)) (node (lf 811043) (lf 7047028807) (lf 68727060930605) (lf 95667980976156)) (node (lf 7315234859) (lf 62127843434573) (lf 3227907) (lf 133053390143546))) (node (node (lf 1663119) (lf 828762948696850582) (lf 119311441666201) (lf 3277139)) (node (lf 50031738724379) (lf 4228358201) (lf 2007269) (lf 3391869)) (node (lf 88858040197222780681601030) (lf 58829979623499) (lf 64329148555347) (lf 12214255651)) (node (lf 11142112670088899641358) (lf 63228026200147) (lf 3490077) (lf 13825253454))) (node (node (lf 13892722831) (lf 8120639529) (lf 120410684874907) (lf 3162463)) (node (lf 121508719763613) (lf 811075) (lf 62129454243881) (lf 100065222246416)) (node (lf 7046766601) (lf 6241755211) (lf 66528306159701) (lf 113261375242286)) (node (lf 3288670225) (lf 5973385299) (lf 3440943) (lf 14362312790))) (node (node (lf 5570256915) (lf 11584834533905444192282) (lf 14832803997) (lf 3391851)) (node (lf 18143888220177) (lf 56630687948871) (lf 1630362445917470762) (lf 95667712540696)) (node (lf 58827831894059) (lf 52232238784587) (lf 1693419988130267192) (lf 12214640694)) (node (lf 92487031319405306755432466) (lf 1761367) (lf 3506491) (lf 16242221170)))) (node (node (node (lf 22541666230281) (lf 16443220149) (lf 1777753) (lf 3293515)) (node (lf 1253401) (lf 103916399665309) (lf 133606435250403) (lf 3309941)) (node (lf 1876137) (lf 7047028745) (lf 130307900154029) (lf 113260167282716)) (node (lf 11879686315) (lf 62127843385361) (lf 3350935) (lf 14362001475))) (node (node (lf 909820593553129612) (lf 100617260679318) (lf 52233044189267) (lf 3424599)) (node (lf 12550643867) (lf 4094107697) (lf 1612345848116068390) (lf 3539325)) (node (lf 127005338443943) (lf 120410416455883) (lf 1666395641519816754) (lf 14362001443)) (node (lf 96768768688294) (lf 63228026183699) (lf 3227941) (lf 13825343566))) (node (node (lf 13892968591) (lf 101717107875993) (lf 120960977551514) (lf 3162467)) (node (lf 8117414157133615939724) (lf 11953940565911115726914) (lf 66528037642281) (lf 117657408552976)) (node (lf 11342766217) (lf 7315628109) (lf 68727597867061) (lf 15369355310)) (node (lf 97318457409680) (lf 7852466261) (lf 3162419) (lf 128657491050586))) (node (node (lf 29139004497941) (lf 846779546229620890) (lf 6376087631) (lf 3539307)) (node (lf 10805813401) (lf 98530627489893313900199942) (lf 130307900137643) (lf 113259898847256)) (node (lf 102816082665643) (lf 12322848423588720623686) (lf 68727329366077) (lf 133053121708086)) (node (lf 102266796671155) (lf 52232775721031) (lf 3408193) (lf 1876092)))) (node (node (node (lf 109962438246537) (lf 11437260579666835947558) (lf 66526426882073) (lf 3440975)) (node (lf 84628054252200188107210760) (lf 103916332482716) (lf 1876069) (lf 3408249)) (node (lf 125356406571176) (lf 13490512009) (lf 62129722695761) (lf 15369207836)) (node (lf 15906250925) (lf 14027448521) (lf 3514795) (lf 15435874371))) (node (node (lf 1171471) (lf 3825655849) (lf 52232909905995) (lf 3342681)) (node (lf 120409073885339) (lf 1441185969646010416) (lf 127558852821190) (lf 3441023)) (node (lf 126455515512999) (lf 14698520779) (lf 134706483585203) (lf 15704342563)) (node (lf 1450033) (lf 133605092925651) (lf 3162407) (lf 119861129461846))) (node (node (lf 6493974569610265067656) (lf 1531963) (lf 68725718605901) (lf 3408231)) (node (lf 10805764239) (lf 1745101) (lf 128108608430249) (lf 126453501706256)) (node (lf 15637815465) (lf 14832771277) (lf 112434676543674628493180980) (lf 133052584837166)) (node (lf 32439284441139) (lf 14832804051) (lf 3408183) (lf 14630748250))) (node (node (lf 116560313417877) (lf 102816283967642) (lf 1810641) (lf 3285391)) (node (lf 1319065) (lf 127008023060679) (lf 129758144315562) (lf 15369175064)) (node (lf 12550791339) (lf 114912858300615) (lf 1711436585662906428) (lf 113262180548666)) (node (lf 3825639475) (lf 12617996333166656897094) (lf 3522881) (lf 15436021862))))) (node (node (node (node (node (lf 1161964990027153414) (lf 15704490090) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 93091568025198314593337364) (lf 119311441748119) (lf 3260741)) (node (lf 47832446984211) (lf 8389107771) (lf 1712289) (lf 3482023)) (node (lf 319523) (lf 1646665) (lf 62129722712141) (lf 10201530392)) (node (lf 1417261) (lf 114363102445710) (lf 3162371) (lf 126456320278586))) (node (node (lf 1663117) (lf 101717107957911) (lf 119311441764505) (lf 3293521)) (node (lf 7969822190145161576584) (lf 4228341815) (lf 1876195) (lf 3187075)) (node (lf 30239724199943) (lf 8560262142083443769480) (lf 1657386792527724592) (lf 10469965852)) (node (lf 25841409253391) (lf 1728595) (lf 3522841) (lf 1015875))) (node (node (lf 11745239183) (lf 3825639449) (lf 12765570287405265141786) (lf 3490139)) (node (lf 1286173) (lf 581699) (lf 1908841) (lf 85771570872336)) (node (lf 7046766631) (lf 15772377291) (lf 133605831098546) (lf 100067235512366)) (node (lf 7583703087) (lf 133055538430163) (lf 3244331) (lf 14362214486))) (node (node (lf 1812127763) (lf 11584834534455804051498) (lf 14832853205) (lf 3309929)) (node (lf 10738647182) (lf 47834058006599) (lf 59930564976683) (lf 9664692240)) (node (lf 32438747504683) (lf 8707854109071898132620) (lf 66528306077753) (lf 113261912113206)) (node (lf 63225878470707) (lf 16443482325) (lf 3391803) (lf 917605)))) (node (node (node (node (lf 2617434119) (lf 16241328242) (lf 2617434119) (lf 2617434119)) (lf 12685090997) (lf 118761685926038) (lf 3293511)) (node (lf 118209782161559) (lf 8389107765) (lf 106993846205060452603936802) (lf 3424627)) (node (lf 10773348927599370633250) (lf 5973352521) (lf 62129722466349) (lf 100066027552796)) (node (lf 4094042157) (lf 62127843434569) (lf 3285391) (lf 12483231802))) (node (node (lf 1400987) (lf 101167352135846) (lf 14564368537) (lf 3342675)) (node (lf 50031738707987) (lf 4228358193) (lf 1892455) (lf 3416479)) (node (lf 88859811084653856798556166) (lf 58829979639883) (lf 64329148555315) (lf 12482723875)) (node (lf 11142112669538808283150) (lf 63228026216531) (lf 3522845) (lf 15369617486))) (node (node (lf 113811198713999) (lf 8120639513) (lf 120960977617098) (lf 3211615)) (node (lf 6936696433977169445004) (lf 598083) (lf 66527500755017) (lf 102264245534736)) (node (lf 89464347826477860678582280) (lf 7315497035) (lf 66528306159669) (lf 117659421818926)) (node (lf 7583703081) (lf 6241820755) (lf 3457327) (lf 14630559834))) (node (node (lf 5570453523) (lf 103916399648939) (lf 14832738461) (lf 3441003)) (node (lf 2214830105) (lf 47834057990151) (lf 1630362445917274154) (lf 100065759117336)) (node (lf 10994520702001000833058) (lf 52232238784583) (lf 1693419988130136120) (lf 15369420854)) (node (lf 102816619602099) (lf 52232775721043) (lf 3522875) (lf 983141)))) (node (node (node (lf 40133852274697) (lf 1499191) (lf 66526426882133) (lf 3342667)) (node (lf 48930482233367) (lf 103916399599773) (lf 128658297356515) (lf 3342709)) (node (lf 1482925) (lf 14027399367) (lf 130307833233612) (lf 117658213859356)) (node (lf 12684992683) (lf 12396576851988690042896) (lf 3416479) (lf 14630469699))) (node (node (lf 13758505101) (lf 1515577) (lf 52233044189259) (lf 3473751)) (node (lf 14698127515) (lf 4094107681) (lf 1612345298024710182) (lf 3359103)) (node (lf 127005875314855) (lf 129206509478091) (lf 1666395641519685682) (lf 14630469667)) (node (lf 96768768688270) (lf 102157552558725185994768402) (lf 3260709) (lf 133054732320846))) (node (node (lf 13892968591) (lf 833265998702641304) (lf 120410617757850) (lf 3309923)) (node (lf 8117414155484147122316) (lf 1679561) (lf 108807456308923179341512744) (lf 119856431841296)) (node (lf 15637749927) (lf 14027432139) (lf 66528305913909) (lf 126455514972206)) (node (lf 97318457376912) (lf 7852499029) (lf 3277107) (lf 14630649946))) (node (node (lf 46731190542357) (lf 103366643826858) (lf 6376054863) (lf 3244397)) (node (lf 10805813393) (lf 98531217821732469624815622) (lf 129207851638955) (lf 117657945423896)) (node (lf 11745468587) (lf 12322848423588720623630) (lf 68727329235005) (lf 12214796342)) (node (lf 133053122248883) (lf 52232775720983) (lf 3440961) (lf 128658296356966)))) (node (node (node (lf 109962438312073) (lf 11437260579666835947542) (lf 66526426865689) (lf 3457359)) (node (lf 101715631349911) (lf 103915929829532) (lf 827491) (lf 3424633)) (node (lf 1368103) (lf 14564335817) (lf 62129722695729) (lf 126454307012636)) (node (lf 15906349229) (lf 14027448465) (lf 3547567) (lf 15704342595))) (node (node (lf 43431850270727) (lf 3825655833) (lf 50033349713947) (lf 3359067)) (node (lf 1532059) (lf 1441185969646010400) (lf 127558852821158) (lf 3473791)) (node (lf 126456052383911) (lf 15772262603) (lf 133605898215603) (lf 917539)) (node (lf 3288719405) (lf 133605361361107) (lf 3211559) (lf 14362124374))) (node (node (lf 7674566190327676371080) (lf 33539064487979) (lf 68725718605853) (lf 3424615)) (node (lf 10403111055) (lf 1876173) (lf 1049465172316979368) (lf 128652524994576)) (node (lf 12416524425) (lf 15906513101) (lf 112434676557187076642734132) (lf 11677925422)) (node (lf 63225610018867) (lf 16443416787) (lf 3424567) (lf 15435874405))) (node (node (lf 1237015) (lf 1548349) (lf 14832771233) (lf 3375473)) (node (lf 1319057) (lf 127008023109831) (lf 1062978719843958954) (lf 126454038577176)) (node (lf 129205167055019) (lf 114912858267791) (lf 1711436585126035516) (lf 117660227125306)) (node (lf 4094074931) (lf 12617996333166656897046) (lf 3547567) (lf 15436054630))))) (node (node (node (node (node (lf 1543626759) (lf 16241279088) (lf 1543626759) (lf 1543626759)) (lf 12416622771) (lf 119311441649815) (lf 3293509)) (node (lf 47832446984199) (lf 68723570860085) (lf 120960776274080) (lf 3539313)) (node (lf 352291) (lf 5436416071) (lf 62129722712109) (lf 10201563160)) (node (lf 3288703019) (lf 113813011087502) (lf 3187075) (lf 128655343566906))) (node (node (lf 1269903) (lf 101717107859607) (lf 14564384969) (lf 3162451)) (node (lf 1269787) (lf 4228341807) (lf 1908965) (lf 3219847)) (node (lf 56628540203047) (lf 1663051) (lf 1657386792259289136) (lf 10469998620)) (node (lf 11142112670088899674150) (lf 50033618231379) (lf 3244315) (lf 117661569302606))) (node (node (lf 13892722831) (lf 8120639541) (lf 121510733439179) (lf 3539291)) (node (lf 51129505521691) (lf 614467) (lf 66528037642343) (lf 9663963152)) (node (lf 3825606697) (lf 1679437) (lf 2007157) (lf 102266258800686)) (node (lf 62125695688721) (lf 133055538446547) (lf 3326251) (lf 133055269191766))) (node (node (lf 3422740499) (lf 11584834534455804051482) (lf 14832853197) (lf 3342697)) (node (lf 10335993998) (lf 56630151028807) (lf 58830516477995) (lf 85772107743256)) (node (lf 58827026571307) (lf 1695823) (lf 66528305946681) (lf 117659958689846)) (node (lf 92484965266054652776169490) (lf 14832803989) (lf 3440955) (lf 1876080)))) (node (node (node (node (lf 4765048839) (lf 16241361010) (lf 4765048839) (lf 4765048839)) (lf 16443187381) (lf 118761685827734) (lf 3162443)) (node (lf 14429905047) (lf 8389107757) (lf 106994141352965631956762658) (lf 3506547)) (node (lf 1417385) (lf 7047094345) (lf 110016382146554406048989228) (lf 102265050841116)) (node (lf 7315267629) (lf 62127843434513) (lf 3293443) (lf 12483264570))) (node (node (lf 1663131) (lf 101167352135830) (lf 14564270233) (lf 3359063)) (node (lf 1270046982634954770) (lf 4228325425) (lf 1612345848116297798) (lf 3441021)) (node (lf 88859811120682653817520134) (lf 12175256455500821782594) (lf 64329148424243) (lf 548899)) (node (lf 96218744414351) (lf 50033618214931) (lf 3178789) (lf 126457662455886))) (node (node (lf 1433743) (lf 66524279021593) (lf 990912328639266970) (lf 3318163)) (node (lf 8117288054694580748428) (lf 630851) (lf 66527500754985) (lf 9664225296)) (node (lf 11879653543) (lf 6241787981) (lf 68727329415221) (lf 119858445107246)) (node (lf 7583703057) (lf 7852433491) (lf 3506479) (lf 15369715802))) (node (node (lf 15944596496403) (lf 103916399648923) (lf 995415378645057692) (lf 3457387)) (node (lf 2214830097) (lf 56630151012359) (lf 1630361895557480490) (lf 102264782405656)) (node (lf 10994736874783114616866) (lf 52232238784527) (lf 1693419987324829752) (lf 128655075131446)) (node (lf 133602945179827) (lf 48934106587207) (lf 3350935) (lf 1876088)))) (node (node (node (lf 110511187435657) (lf 31339772796967) (lf 66526426882121) (lf 3359055)) (node (lf 84626873552489231146975240) (lf 103916332548268) (lf 133056343867619) (lf 3252619)) (node (lf 1876141) (lf 14564270279) (lf 130307833233580) (lf 119857237147676)) (node (lf 15906218155) (lf 14027448525) (lf 3449251) (lf 827459))) (node (node (lf 13758603405) (lf 3825655861) (lf 51133398278219) (lf 3490135)) (node (lf 12550643867) (lf 4094042145) (lf 128108608413863) (lf 3383707)) (node (lf 127005875364007) (lf 13893214411) (lf 1666395090623021106) (lf 1876003)) (node (lf 96768768655502) (lf 102158438002440724053245970) (lf 3309861) (lf 13825409102))) (node (node (lf 1187857) (lf 101717040857256) (lf 1810525) (lf 3342691)) (node (lf 10805797015) (lf 1745097) (lf 108807751456828358694338600) (lf 9664503824)) (node (lf 12416589993) (lf 14832738507) (lf 68727329169461) (lf 128654538260526)) (node (lf 97318323159184) (lf 7852433429) (lf 3391797) (lf 133055537627226))) (node (node (lf 117108525703317) (lf 103366643826842) (lf 1576312102422495310) (lf 3309933)) (node (lf 1319069) (lf 118211393167559) (lf 129758144512202) (lf 119856968712216)) (node (lf 129204361732267) (lf 12322848423588720590862) (lf 1711436585663037532) (lf 12214829110)) (node (lf 133053390684339) (lf 48934106488855) (lf 3473729) (lf 15435956326)))) (node (node (node (lf 1171597) (lf 11437260579666835849238) (lf 66526426767385) (lf 3490127)) (node (lf 119307280507017) (lf 516155) (lf 860261) (lf 3449251)) (node (lf 30239724216359) (lf 15638077641) (lf 62129454063665) (lf 128653330300956)) (node (lf 15906218125) (lf 14027432081) (lf 3383707) (lf 917571))) (node (node (lf 43433863553039) (lf 8120639543) (lf 12765570287955625001034) (lf 3391835)) (node (lf 1794203) (lf 1441185969645944864) (lf 1044962122311188646) (lf 3506559)) (node (lf 1384489) (lf 129207314800843) (lf 134156727894226) (lf 16241279011)) (node (lf 3288719401) (lf 133605361377491) (lf 3309863) (lf 15369683030))) (node (node (lf 7674638247921714299016) (lf 33539064487963) (lf 68725718556701) (lf 3457383)) (node (lf 87971266216078) (lf 1876181) (lf 128108407095464) (lf 9664593936)) (node (lf 15637881001) (lf 14027432077) (lf 134706483601589) (lf 11677958190)) (node (lf 32439150206995) (lf 14295916693) (lf 3473719) (lf 15436914790))) (node (node (lf 30238247673875) (lf 4094124085) (lf 1810593) (lf 3408241)) (node (lf 10805813401) (lf 117661570236615) (lf 129207784521898) (lf 128653061865496)) (node (lf 15772016811) (lf 114363102478534) (lf 14020088509751603462204) (lf 119859250413626)) (node (lf 4094107701) (lf 12617996333166656798742) (lf 3178821) (lf 15704391786))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1442409c3bf0815 0x71436448158942 0xb2c2574817839e 0x14ec2064819858a) (w 0x42c258453b845e 0xc74170481b820a 0x207e17184ae903b 0x1962410c8170a4d)) (q (w 0x22c20648238d6e 0x209e35b85f0904b 0x17ea1ccc3990705 0x29c13b45fb8b3a) (w 0x20ae34f869c9053 0x1a7c340482d8bea 0x73c160482f8d3a 0x20ce24984ba9063))) (q (q (w 0x1722215c42b05c1 0xa843a248358d6e 0x131c2b448378546 0x20ee35f85829073) (w 0x1ad42c1459b8b36 0x1a6441fc59f107b 0x210e35b86989083 0x21162cb869d0ad9)) (q (w 0x1a62423c6b70d69 0x20e425788499046 0x1adc2f1484b898e 0x181c32785b68bc7) (w 0x15b2426c2d3021a 0x20b4160484f9082 0x166432f48518ada 0x8ba42ac4b510a7)))) (q (q (q (w 0x211c34c485782a2 0x21664208838908f 0x172242dc6990ad5 0x210c2ec45c9904e) (w 0x2176044822e9087 0xcfc226485f8dea 0x218e11a822e90c3 0x1132432c15509bd)) (q (w 0xd5440e4867877e 0x1adc33e481d870a 0x149c435c6b510d3 0x6aa436c4c70b06) (w 0xa7c41e486f8546 0x2fc229483d8b3e 0x19d2439c34110e3 0x43428885b30d2e))) (q (q (w 0x19d60be81b88a23 0x9e243ac127034d 0x7c4117487782c6 0x21ee41a867c90f3) (w 0xb0243ec1f104e9 0x1674360487f838a 0xa0c39048818b06 0x221617183fa9107)) (q (w 0x1d82443c11d0465 0xe1a444c29f0542 0x57c116481d903a 0x223609a84c11117) (w 0x6a2410c4c71041 0xa7c3a3488f82d6 0xbf43e848918546 0xe741c248938f76))))) (q (q (q (q (w 0x225e07e80e4912b 0x16bc2e9c6a50ba5 0x39a0f4c10d03d2 0x8fc10d4899811e) (w 0x10341f1853e9137 0xa1415d489d8776 0x22861078560913f 0x228e2a982870af1)) (q (w 0x7060e084d30a45 0x229618a831d081d 0x1484453c8690cb1 0x15bc41785229153) (w 0x22b628184c71157 0x17c2414c27d1051 0x1a5c30148af8bc6 0x118c16986491163))) (q (q (w 0x192609b84bc88c7 0x382459c08b01c9 0x22c3b348b58116 0x38a45bc0e10112) (w 0x13c3a248b980aa 0x22f62cf86a89177 0x187245fc29f057d 0x194430f48c18d0a)) (q (w 0x17722e7c5cf0c3f 0x1ab42f945dd8b2e 0x231615f88c38d56 0x1792463c6b70c79) (w 0x2e43bf48c98d5a 0x231c35448cb816e 0x233e1cd82e0919b 0x233a468c2fd06fd)))) (q (q (q (w 0x1aec2c148cf88ce 0x220644085e091a7 0x1ea2212c4250855 0x1eea215c74f00aa) (w 0x173246ac47308ea 0x17dc0d588d78b32 0x236e1cb82e091b3 0x23763b384710ed1)) (q (w 0x11cc23a80bf0f75 0x238635b85d891bf 0x17c2471c82d0ad9 0x239e10f88e591c2) (w 0x18ba474c69f0c65 0x23b634c88eb8d6e 0x1734477c6850d79 0x23c60d585cd8b06))) (q (q (w 0x186a2e8c59d0ba1 0x5d40da48f391d2 0x1d9c11f87c882eb 0x23de09b823291eb) (w 0x38a47cc6ad0d55 0x23f605e88fb80a2 0x175247fc0550369 0x7ae2da81eb0b1a)) (q (w 0xb4a2c6c7bf0235 0x1fcc08d45d58bfe 0x4342c985b89203 0x16e602981b88b27) (w 0x1502481c04f01c5 0x241e25289058956 0x242613b802d04e9 0x39a485c02904f5)))))) (q (q (q (q (q (w 0x13c3a5490d8182 0x13c073490f80a2 0x13ea489c0bd1223 0x154073491582fa) (w 0x246624984f8922f 0x185a48dc8d9057d 0x1ab431f491d8d6e 0xe1248fc6310c7f)) (q (w 0x1974259492185fa 0xd0422649238b2e 0x249e09b81b8924b 0xe141c183030062) (w 0xa0c393492980a6 0x209c35a492b850a 0xa44413c583057e 0x1e14141871c925b))) (q (q (w 0x24c60bd81b8925f 0x24ce38582910ebd 0x149a49ac4c70965 0x12ac29f4937914e) (w 0x5ec0da4939894a 0x1afa49ec0531277 0x1664341493f8ca2 0xbc27d84989283)) (q (w 0x6540ce84fa9287 0x12a41ae8518928b 0x19a635b8668928f 0x70c16049498d32) (w 0x70c46c82c09297 0x21ec29148d98b02 0x1a3634f868c90f7 0x3824a6c6b70d11)))) (q (q (q (w 0xaf24a7c08b01e6 0x254e2bd89519186 0x1aa246cc12711b1 0x255e27489558cd2) (w 0xb824acc94d0cf9 0x76413a495b8772 0x22f645e868892bb 0x1a642b7495f8af6)) (q (w 0x15ec2cb86ae92c3 0x83413b45978d3a 0x23e434d4963840e 0x25962b585770d37) (w 0x99a4b3c0c101c5 0x25a615e88af915e 0x16bc4b5c6a50b09 0x15b24b6c10d000a))) (q (q (w 0x1ab4345454b8a96 0x15b41fa821c92df 0x167c2ca86990bb6 0x16562c086890d16) (w 0xfb410e88430ad9 0x16042ca853507f2 0x1a2c356865a87db 0x200a1fcc537096a)) (q (w 0x172415f4595847e 0x76411545db8352 0x1614002422b823a 0xc5418145858b0e) (w 0x1a2647c867e8b0f 0xe0a345c5490a69 0x1c122c3c3870b0e 0x1d12421c23d047e))))) (q (q (q (q (w 0x3042284971847e 0x16762ce85ec92e7 0x39a4bac5490af5 0x49c25a497780fa) (w 0x125e252849692f3 0x177a4bdc5e30d51 0xbc27f497d8b32 0xac27f497f805a)) (q (w 0x15241f649818052 0x8fc16043ed83ca 0x261626389609307 0x185a4c3c4c70add) (w 0x16642fb486990d2 0x160414189688b33 0x16662cc868292d3 0x25a24c4c5250582))) (q (q (w 0x79429b496983ca 0x263601480e29317 0x87243dc87b0351 0x19ba4c7c2bd11ca) (w 0x264e2f489918d0a 0x26560ca81990369 0x197a4cbc14f0369 0x794133497d92fa)) (q (w 0x19ae356866a9333 0x264e134899309d5 0x189a4cdc59d04c9 0xed42ff86278d4a) (w 0x1a94307499d85a6 0x183e169832f0bfe 0x233a4cfc5490f71 0x160441848cf88ca)))) (q (q (q (w 0x1d640e186de9063 0x268e20d856e9343 0x26960d181c51341 0x15f24d0c8171341) (w 0x108c17049a78a06 0x26a6208840d05ee 0x104420683170601 0x26b61df84549357)) (q (w 0x19724d7c5030a49 0x215c09d49b18d3e 0x26ce17e838690af 0xb824dac46708a5) (w 0x119c22649b788ce 0x6d401680e29373 0x26f602a83829377 0x11424dfc48501c9))) (q (q (w 0x4540eb49c186ae 0x108c21382e09387 0x271e24180e0938b 0xb824e4c10f04b1) (w 0x12c40b49cb87b6 0x273e23289b6939b 0x15244e8c41b0ad9 0x75408781d293a7)) (q (w 0x7562c0899283a7 0x38a4c9c37d01c9 0x257c29a49d588fe 0x102a4afc1e50512) (w 0xbc1c149d786f6 0x87a4edc9d513b3 0x6e24bec4b312fa 0x255c2be49dd82fe))))))) (q (q (q (q (q (q (w 0x236e1cd88da92af 0x4ea4efc055070d 0x215c11949e182a2 0x1eb423987ce93c7) (w 0x167c354857c93cb 0x144b585fe93cf 0x54008896b85a6 0x26404d807500de)) (q (w 0x78c4b6401581d6 0x24dc258407583b6 0x158249bc4c7024e 0x11cc3ec49e98426) (w 0x10c07149eb8f6e 0x1da4239876493db 0x1bcc23986f693df 0x27ce244854093e3))) (q (q (w 0x1e9a4fac1f10465 0x27de46a87a908e2 0x27e63df84750f59 0x21324fdc1f104f5) (w 0x1f0a4fec5530aa2 0x1b424ffc7b108ea 0x1d32500c6d308ea 0x1eca501c74b08ea)) (q (w 0x1dfa502c7c508ea 0x1d6a503c77d08e2 0x87c0f287f9024e 0x17c42cf85d9043a) (w 0x1f422cfc5810582 0x1d3a2ecc7c108e2 0x1bda504c74d08e2 0x1baa505c6f508e2)))) (q (q (q (w 0x1bf2506c745047a 0x884506823d024e 0x15f2506c581043a 0x1f52507c50308ba) (w 0x38a508c7c508e2 0x28560218a1381fa 0x125250bc2130539 0x1440724495894a)) (q (w 0x286e1df840c9433 0x114450ec3e50a7d 0x22bc45f4a1f877a 0x236c19f837e915f) (w 0x124c3aa82eb0e96 0xb02510c2e30ea6 0x432511c21d11ca 0x6d44d041eb83d6))) (q (q (w 0x270422a4a258376 0x289e0f885449383 0x213a514c4b9092d 0x18fc35c4a2b8a92) (w 0x28be2c1843f145b 0x93e009824f0135 0x1302518c32912d5 0x14fa519c31f062a)) (q (w 0xbc2264a358926 0xa4415e4a3788a2 0x238e47182bc9473 0x160a51dc0c104ed) (w 0x279c31e4a3d906e 0x13d413d49e7887e 0x13a227ac0c108aa 0xc6c00e4a3f8a06))))) (q (q (q (q (w 0xb4c45886229483 0x188e18683cb072a 0x22c61d783a712d5 0x25ae217842d05c1) (w 0x1afc29182ad0b05 0x191435b86510cfa 0x18f621f89e70c7a 0x10fc33786850c85)) (q (w 0x1afe196866f89de 0x290e105821304e9 0xe0a4cbc9970371 0x160a522c02f004e) (w 0x166c3224a478d72 0x29260ae801a8b37 0x292e375824d0add 0xe62526c0f901c9))) (q (q (w 0x73429143998666 0x16dc08684cb149f 0xa3c16986070c9e 0x15dc2be83d30406) (w 0x1502528c67d0d52 0x20dc4488a5383e2 0x8042a782bd0eb6 0xa342bc828d0a8e)) (q (w 0x3d405980e28a9f 0x134c5274a558096 0x295e05a80e2949f 0x160a440c8810439) (w 0x9f413c4a598d7a 0x2976150821c94b7 0x160a52fc18113f5 0x3543854a619122)))) (q (q (q (w 0x15dc2bc845d04fa 0x160c49f863681ab 0x298e3568a46927f 0x299e2bb8a658d56) (w 0x1ae635586ad0d71 0x1baa304c60905a5 0x122427f4a698146 0x29b6047840c94d7)) (q (w 0x12bc2c188ef0cbd 0x26a2477c759098e 0x1baa537c753011e 0xb6c5374a71811a) (w 0x212c0cb8a6a94df 0x29ae3a987590a32 0x1adc34c89710ad5 0x13fc24484af0cb2))) (q (q (w 0x1d6428c84c7032e 0x151c1f1840b05c6 0x29ce3aa82db0ea6 0x131c25788490add) (w 0x39a424c7550eb2 0x230c2be4a7580a2 0x22a645484ae94ef 0xe0c1c48759098e)) (q (w 0x271420582e300a2 0x1d74539853f0912 0xb6c280875314de 0xa143a34a6f8eaa) (w 0x160a539c27d04ea 0x15ac3af85790556 0xd9c48742ab8a8e 0x29bc181838714f3)))))) (q (q (q (q (q (w 0x1d4c4e2840a94df 0x3a40704a7b85b6 0x29fe328863694fb 0x2a062c186b90af9) (w 0x29aa541c45d0e15 0x160a535c2db0a8e 0x1af429182af855e 0x197c35b86850cfa)) (q (w 0x212426384af0cb2 0x14fc24487550eb2 0xbac239850114d6 0xc0453d874d0eba) (w 0x1d543a78a6f0e96 0x1aa435e82aa94d7 0x197c35b86850d32 0x13fc24484af0cb2))) (q (q (w 0x1d6428c84c7032e 0x11cc16d85010ea6 0x29443af42ab8e96 0x1b24081848708ae) (w 0x14841c4838f0716 0x12bc32c86b70cfa 0x1d443948749098e 0x12243ac8a858826)) (q (w 0x106c37582ab0a7e 0xbac2808a6b082e 0xc0453d874d0eba 0x1d543a78a6f0e96) (w 0x29ae07d80908557 0x160c135859d0d81 0xaac05f845484d7 0x102c1a183008557)))) (q (q (q (w 0x24cc41b88e294df 0x38c4b880e901ee 0x116c00388b094f7 0xffc1fd8379099a) (w 0x18cc30e85690aee 0x1a7c34286990d52 0x1ad435d86bd0d6e 0x29ec0f88a6105d6)) (q (w 0xd0c3a5802b005e 0x14043a887290e92 0x1d742a38545064e 0x14fc3af874f0eaa) (w 0x3ec24344cd89e2 0x18641b983890c67 0xbc06a86ab0d5a 0xd0c3a582eb004a))) (q (q (w 0x2824266841b0dd6 0x151c19385010e9e 0x1d7c1f283e907c6 0x1d54278853f0eba) (w 0xf8c53783450e9a 0x35615584f10a7e 0xaae41c882f0a41 0x38a1f4c5fb1471)) (q (w 0x17f42f044cd81d2 0x1aae01580e289e3 0x1d74410886b1479 0x148c156857894c3) (w 0x1aec34086af0b06 0x131c41c869d0d3e 0x1d742a387550eb2 0x211c2b54a7b8ebe))))) (q (q (q (q (w 0x15e2423c971147a 0x99a35cc5830d72 0x3ec0704a878512 0x2a2e07d86ea9513) (w 0x137c25e82290271 0x43c28c4a8d8926 0x1d4c16d840d151a 0x124c29f854507c6)) (q (w 0xd0c17f4a8d81aa 0x65c26f84ff0976 0x14642498a8f821e 0x3543a982db151a) (w 0x2a36180840a81ab 0xdfa548c4130815 0x1441c14a938606 0x19f44e68522952b))) (q (q (w 0x131c25786590d6e 0xa427f84890eba 0xe0c17187550eb2 0x3dc38549cd86fe) (w 0x82c2b04a9788ba 0x1d3254dc7531533 0x12bc20982eb081a 0x1a7c34c865d0ade)) (q (w 0x1ad435d807d0d6e 0x25c441b8a3d1102 0x34a54ec4c70e8a 0x1174053870b01ea) (w 0x148c2be8267102e 0x17f433e86a90bda 0x160c35a86c10d6e 0x1d1c14b829f050a)))) (q (q (q (w 0x131c54e81ef03e2 0x2a6c29f84890eba 0x1d543ac836303b2 0x27343a584730ebe) (w 0xd641b0835d0a26 0x140406a875305c2 0x131c2a388468a27 0x2a6e09d822c908f)) (q (w 0x22842b08111108e 0x11cc28985430eba 0xd6428089cd0e96 0xb843aa875906ba) (w 0x4ea289c75301aa 0x1d3a423c22d0222 0xd841ac8513089a 0x144e3a980d505c2))) (q (q (w 0x273629f8a990a89 0x3542898a998926 0x7c444840d58ea6 0x2a7605a870a8a27) (w 0x28f254fc93f07f5 0x15bc34e869f0d76 0x160a550c7450486 0x2f44e3486b90d6)) (q (w 0x1a7c35d85831122 0x1bac126856f0d3a 0x1a7620984050852 0x934551c1030dd5) (w 0x148c2b78aa5902e 0x103a553c67d0d32 0x2aae0478aa98602 0x4045414aad947a)))))))) (q (q (q (q (q (q (q (w 0x148c186881714a2 0x1adc33e8aa70a42 0x1a742438aad0d6a 0x1d3c54a874b08e6) (w 0x1d443948749077e 0xd1c3aa8759098e 0x194c35285fe8d3b 0x15442488a8385a6)) (q (w 0x148441c84af071a 0x194433e86990cc2 0xfec31786370d6e 0x22a231bc2eb098e) (w 0x193c1c786550922 0x1bac08186070d92 0x105420d848705a6 0xbac31b8413082e))) (q (q (w 0x1d34549874b1406 0xd841ae875f0d3a 0x1ca43a4834706b2 0x140427085290ea2) (w 0x1d6426380d5074a 0x18f231bc7550eba 0x131c5498327152e 0x1d741dd8a090eb2)) (q (w 0x121c28083a50eaa 0xf6c1de874f0ebe 0x18dc06a82e107b2 0x23ac553463d8ea6) (w 0xc9c4f3469d87f6 0x1c2c49984ff08ba 0x1bac54280ff0912 0xbac34e84170836)))) (q (q (q (w 0x14640cb863d0e96 0x1d6426384870ebe 0x1d3c1dd8a090e9a 0xb841ec83db077a) (w 0x1d543ae86370ea6 0x18f628080d5074a 0x674530887d1121 0x1d4c28c8583032e)) (q (w 0x1a1435e839d0eb2 0x131c1c485210d06 0x2a0a34ec5010eb2 0xfec1948491082e) (w 0x1d2c17583731152 0x1adc31a86170d3a 0x1484341867d0d0a 0x28243a6863d0712))) (q (q (w 0xf241de83bb0e9e 0x1d64263863705c2 0x1d4c3a887290e92 0xe9428084e10a52) (w 0x18de3aa875d01aa 0x1b2231ec4c7095d 0xc9c27f46838206 0x22a609a84bc8d3b)) (q (w 0x298627f802d08a5 0xef4170835906c2 0x180e30182d2950b 0x131454bc2ff0975) (w 0x12ec43284c2955b 0x179653185e490cb 0xb40734a6384d2 0xb841ac84ff0052))))) (q (q (q (q (w 0x3543a983bb0812 0x84c13b4aaf8926 0x10c41e080d49563 0x1d4c2498865155e) (w 0x2a3c28c4ab38c6e 0x21945578ab305b6 0x2a3e31b87530926 0x1d4c5478a850e9d)) (q (w 0x35631b849301aa 0x236c31bc3351525 0x24cc2bd4a8585c2 0x2abe05e80e0951f) (w 0x1d3c4dcc3391371 0x13760aa84dc9567 0xb4a55ac0c11121 0xa41c14ab78c0e))) (q (q (w 0xcd41cb84fb1573 0x1d7412688489577 0x21263a989cd0912 0xb8c208808f1541) (w 0x1d7426384731092 0x1bac55987550eb2 0x1d2c54684130852 0x1d4c17080d51576)) (q (w 0x228442385609093 0x20dc44881f10a86 0x197c34286bd0b06 0x2a143a582eb095e) (w 0x1d643ae84c708e2 0x1d4c4e684890eaa 0xb8455988490e9a 0x3b415e465f8ea6)))) (q (q (q (w 0x51426c4849849a 0x191226cc4af096a 0x144c41b46458ca2 0x2a8606184548a27) (w 0x1d62559ca6f09ed 0x23bc3aa4abb90b2 0x2aee55d875491df 0x99a55ec48911dd)) (q (w 0x108c54645e58bca 0x23ba560ca03157f 0x1d741758ac38a26 0x15ba562c74d0eaa) (w 0x1d144b8821d07ee 0x58c1a184fa958f 0x7c43a3828504ca 0x1a642f085ed158e))) (q (q (w 0x1ad436086b70bfa 0x1d6426385130b06 0x17860ec87551586 0x1d7406a8ac50e96) (w 0x14fc24485430e9a 0xc427b45ed8ebe 0x2aba563c4f9158b 0x1bac564c08901f6)) (q (w 0x23bc20d8891106e 0xbac56384891096 0x2b2e3ac87550e96 0x2b36284845b0aed) (w 0x1a9435485ff05a6 0x105c35a86530d6e 0x178455d85830922 0x1d4439487490a26)))))) (q (q (q (q (q (w 0x17863ac84e10a52 0x20da2ffc089155d 0x8b2564c8911592 0x12c411a8971023a) (w 0x1a7c34c865d0ad6 0x197635a86bb0d6e 0x4ac116813f04b1 0x193c25885bf023a)) (q (w 0xb4c35b86070cb2 0x142434c82e905e2 0x106c53d85691096 0x28f41508ac90dd6) (w 0x1514244865d0b06 0x1d642638acb0bc2 0x3543a887290e92 0x151c3aa875d0792))) (q (q (w 0x17b432f875f0abe 0x122456142e98e9a 0x2aca2afc53f0a86 0x23c41b45398a72) (w 0x151424488ef0b7f 0x102c171855f0a72 0x197c06a8423081a 0x18f43ac45398eba)) (q (w 0x93453845e18eaa 0x14e4174460792e2 0x1d2c175855e85d3 0x14e63aa846510c2) (w 0xe241c78683090d 0x149c157856a8abf 0x1a1433e86990d7a 0xdcc30b861d0d6e)))) (q (q (q (w 0xabe3aa8759098e 0x121c30bc0fd0d91 0x1d641578389071e 0xc9c3a5875505d6) (w 0x151c1f2844d10c2 0x1d3c3ae865f0bda 0x14e2157c74d05d2 0x197c3a682af07c6)) (q (w 0xabe174874f0eba 0x108c23288611519 0x197c174874f055e 0xba62328860855f) (w 0x121407145399412 0x13ec01680290706 0x2b0429c842314de 0xabe32f80d5055e))) (q (q (w 0x110229cc0a70881 0x2ac2f6c583145a 0x1976477875c8c3b 0x208232fc2eb11dd) (w 0xbac1b94683873a 0x24642498ac48d0b 0xabe06a82af0d77 0x38235ec2fd0815)) (q (w 0x2f413d4a2d814e 0x29be01380e4947b 0x9344714a7181c2 0x2ace171837694f7) (w 0x221a561c23d0581 0x19641fe84b100fa 0x15bc34c86b70c5e 0x2b24375841b049a))))) (q (q (q (q (w 0x1d743ac84c7106e 0xe9428985410912 0x1d4c17083dd0eaa 0x14f4563462f855e) (w 0x197232cc2af01aa 0x1a0a443c75505d6 0xac1c246838712 0x19f43418a93158b)) (q (w 0x1ad447786b705c6 0x1d2c3ac85830eba 0x28243aa874d110e 0x18bc32c85410912) (w 0xabc3a982e107ba 0x2282317ca090e9a 0x12ac2b046598956 0x137e25384de8ac3))) (q (q (w 0x145228cc4a90a31 0x12a428b45158952 0x1ad61f289e88a2f 0x13520b7c10702dd) (w 0x128c2ad44d5893e 0xbd616282f48ab7 0xcba198c2c70661 0x41c0b8432f858e)) (q (w 0x135e24f84d682e3 0x15622aec4a30ab9 0x4240f345598946 0x4ae082812a83cf) (w 0xed2287c4a10a1d 0xb241db43b58592 0x5b6083816c876f 0x4b2097c105025d)))) (q (q (q (w 0xb14179412d820a 0x123e085848e85e7 0x1242246c10b0919 0x13c4ee44918216) (w 0x221e14f889e8d6f 0x7a244dc2a11135 0x1444ed41e98212 0x188e1648622913f)) (q (w 0x22c2450c2c71461 0x163c00248b18592 0x16462c880048b1f 0x122c4c5890009) (w 0x16bc08640058b16 0x16be2d8810c8b17 0x4322d8c5b30219 0x16dc08645b38b6a))) (q (q (w 0x5362e0814c821b 0xb4a102c5d70409 0x181416945b58c02 0x16de326847685a7) (w 0x160a23bc64b08ed 0x1ab410245838d82 0x168634f85a0840b 0x168a0a6c69f0299)) (q (w 0x19442d545a38ca2 0x16962fe85a48b57 0x194a2d6c5fd0b59 0x1a942dd45c18d4a) (w 0x170e35285c28b77 0x18a223bc6a508ed 0x1a9c2c445d78d4e 0x16be35385ae8b13))))))) (q (q (q (q (q (q (w 0x122dac6a70b69 0x1a5c2d840058d2e 0x17f634b86028b63 0xb4a2d9c67b0b65) (w 0x193c30642d38cf6 0x180e32786128c03 0x163a302c64f0c49 0x193c55b458f8c9e)) (q (w 0x16a62f785a88c1b 0x16422e3c5ef0b8d 0xb2c24745918bde 0x1236165848c891f) (w 0x123a248c2cb0921 0x1274246448f893a 0x124624e8490891b 0x1ad224cc4a50931))) (q (q (w 0xb44a145ef8956 0xeec1de862e8c27 0x18963a982af05c2 0x20dc1e085bf13c5) (w 0x2ad422946298a26 0xb6c31484670672 0x105c20a860c8c5f 0x1954326c3fb0c97)) (q (w 0x23bc469849111d2 0x14a43a487510eba 0x18bc1a383a509c2 0x1d2c17582af0c4a) (w 0x1d4c504874d150a 0x193e31282db0eaa 0x1d2c1cb83351529 0xe7c410465188e6)))) (q (q (q (w 0xcf427b46538712 0x2a4450433d8a7a 0x11b421f84410e16 0x19ee394875108ae) (w 0xaf42b9857514a1 0xf4c33d848701d2 0x103c303856f0ad6 0x23bc17182e705de)) (q (w 0x1d4419e85410912 0xd1c1d287290e92 0x291c31f883f098e 0x234c41585830bf6) (w 0x18bc52c89410ca6 0x19ee3aa87590ca2 0x1a5e20984291495 0x23bc34fc2e306fd))) (q (q (w 0x15043a58489066a 0x20ac34b833d0cf6 0x250432984c711a6 0x18bc3aa875914b2) (w 0x14ec4b8433d8ca2 0x151c32c856b0c0e 0x234c4158697067a 0x1d7c3ac875d098e)) (q (w 0x35431782db0eaa 0x193c31282af0ca2 0x122432e433d8e9e 0x2884501833909ee) (w 0xce43a68a8509ee 0x1d4c317833d077e 0x189416d82af01aa 0xcf406a86ba867b))))) (q (q (q (q (w 0x14ee1968684867b 0x131c29085030ebd 0x1d643ae833d0eae 0x18be31f86188c4b) (w 0x15aa327c0ab150d 0x1a6429185790566 0x291c41f894111f2 0x13c4506465194b2)) (q (w 0x22c2b587450d46 0x227403e8607011e 0x131c28186511412 0x1d740ec85470a26) (w 0x151429f875f0eb2 0x1d4c1708755092a 0x189232ec33d0eae 0xe243aa8a591282))) (q (q (w 0x106c55188168c4b 0x121c4a08aa70a46 0x131c3128a59107e 0x1d643ae85130a06) (w 0x1d3450485410ebe 0xf6c1dd83d907ba 0x1d5c3aa84950cba 0x18963a982e1067a)) (q (w 0x24ac133897b0af1 0x144c06080b50e8e 0x151c3af87590a06 0x151429f80a703b2) (w 0xb8431283bd143e 0xcf43ab84950ea6 0x197614182bc8c4b 0x213233dc24d1471)))) (q (q (q (w 0x9341604685861a 0x1a962f789088d2f 0x17c2353c1950539 0x20a422046ad907e) (w 0x291c354863f0af6 0x21ac29246b5907e 0x227613084ec8d83 0x8c24a1c0510709)) (q (w 0x8d44b88607023a 0xc34183856f0966 0x7342c983c10c12 0x154429085230392) (w 0x19f434c88530aa6 0x1d4441f8a590ca2 0x25ee26387290e92 0xe5c02883370705))) (q (q (w 0x18a44bd84730e96 0x1d643ae89cd0a06 0x12543a9874f0ebe 0xb6c19e87570eaa) (w 0x114a314c625068e 0x2ad441f497b8676 0x194c2298a030cfa 0x276e2338355072e)) (q (w 0x4324eecab512f5 0x148c32581c9039a 0x194433e8aa70aa6 0x1ca43a48751107e) (w 0x287e1998a9293d3 0x29fc243841307f5 0x280c175883b13d2 0x276c4ee8a1f0e96)))))) (q (q (q (q (q (w 0xe941df84c70e9a 0x27343ac875d0a06 0xd1c31484670ebe 0x12543a9862505b6) (w 0x189619e87570eaa 0xde2314c0b301a1 0xf6c50e48f391e6 0x15041ee854493b7)) (q (w 0x287648f844487bb 0x149250fc0a701c5 0x1af43a54a31839e 0x2962525c4731412) (w 0x1d5c3ac8a3f1322 0xeec51b874e94a3 0x2a1e3a58a0308e6 0x2a9e1de83bb1411))) (q (q (w 0xcb42be8955147d 0x276c3a789330912 0x140c22b846508d6 0x2cc13b4ab78ebe) (w 0x151c2bc827d1266 0x144c44886b10a86 0x140c51f8a511322 0x2b263ac87570ebe)) (q (w 0x144c2a384c50ca1 0x12241ee853f152e 0x1d7c281875d1592 0x1d7a565c7590eae) (w 0x12f2567c5bf14a2 0x19443a284c50452 0x151c0ec807d1102 0x2b3c24483dd0a7e)))) (q (q (q (w 0x2b2c20685bf0c0e 0x1d7451b874f065a 0x1d2c55b875f0a06 0x18943a982e10eb2) (w 0x33a567c33d0eae 0x9ec38580f70046 0x111421f80a708ba 0x294433888910c8a)) (q (w 0x1d64244853d147e 0x2192568c3a50eae 0x1d3c1968ad105fe 0x1d4c1de83bb07be) (w 0x1d643a58ab70ebe 0x2b4e19e87570c4a 0x1d3c211832d1595 0x2adc5698a37159e))) (q (q (w 0x189419e87570e96 0x2b2e3ac875305c2 0x150c2be851314c9 0x115c23583e51266) (w 0x58c53943e58ebe 0x19a447c84eb0af2 0x1492567c67d0cfe 0xe241ce8ad3902e)) (q (w 0x12e406d823295ab 0x2b54243837f0706 0x151c5648327159e 0x20dc2a285430912) (w 0x1d5c3af85030a26 0xc9c54a4acf8eb2 0x20fc33e8ad515af 0x2b663ac875f0a06))))) (q (q (q (q (w 0x134c56dc28f0b25 0x195c2a386510af2 0x1224247853f0a9e 0x17c429487290ea2) (w 0x2b222a7c83f0d52 0x121c074854f15b2 0x2b3c41f867d15aa 0x140c1f2875d095a)) (q (w 0xf963ab875f0eb2 0x14fc2448ad71591 0xf961f2848107c6 0x12142a7c0bd01c5) (w 0x14456883270706 0x1d7c289889107ba 0xef43a783df07b6 0x159415e4ac987ca))) (q (q (w 0x58c4f48a730af2 0x14f456884eb0656 0x17c43ac85030912 0x29644c8883f0d52) (w 0xafa195c0e90eae 0x3fc4f4c8171266 0xfec20d86eb0206 0x3a4195886505c6)) (q (w 0x19f44748ad5090e 0x2b2441f88d30be2 0xf641ef874f0e9a 0xe941de83db0776) (w 0xb843128acb07ca 0x1d7c281875d0ea6 0xcae3ac833d0eae 0x1d5c3a58ab7150d)))) (q (q (q (w 0x119435e8a0887cb 0x24945044a8787c2 0x2adc21186bc956f 0xcac55383e5150e) (w 0xb84312833d0eb2 0xb8c432432b8ea6 0x294430f848906e6 0x33a1f2c7531076)) (q (w 0x2a1e05880e3003e 0x2132553c3bb0d79 0x148255bc4d309a2 0x25042924ac990d6) (w 0x150c1d289e69597 0x115c23686a51266 0x122443246a58656 0x19a41b984e905c6))) (q (q (w 0x205c292867d123a 0xb0a568c389073e 0x9341c785250b32 0x1bac36488171266) (w 0x3a407d80fd01ee 0xcb43528ad1090e 0x22443ae85130ea6 0x189419587590a06)) (q (w 0x2a52352c33d0eae 0x248256bc39706ae 0x2b3c1e0892180a2 0x1a943a5839715ae) (w 0xcac16d8625067a 0xa442be46a58862 0x19a424484e8959f 0x15f41d286a9139a))))))))) (q (q (q (q (q (q (q (q (w 0x115c236893313ce 0x262256bc2db0ea6 0x1b2440b824d071e 0x3a407f81010dd6) (w 0x17ec40b82be9313 0x11742be86b301fa 0x3a44c4870b1266 0x140c5688ad7090e)) (q (w 0x1d4c19687590eba 0xcf43ab832b0c4a 0x24cc54049898d4a 0x2a02568c45708da) (w 0x2b5e385893308ba 0x93456cc6ad0581 0x3fc08086eb102e 0x3a43ae8ad715bb))) (q (q (w 0x1d642818ad1090e 0x1a944c4874b072e 0x1a9619e87570656 0x1e24c4c4891559) (w 0x33e06780d30422 0xf042df8a6f138d 0x84c48442118906 0x144c10885430ac2)) (q (w 0x10c419582db1122 0x1a242bc42118d4a 0x11741488a80955b 0x58c522827895a3) (w 0x9f414284eb0e8e 0x10dc4e6857d0912 0xdfc17183fb074a 0x1d4c193832d0e96)))) (q (q (q (w 0x21941d2888495af 0x28fc56fc489139a 0x19ac47c8a7f15ae 0x1d4c3a68a471076) (w 0x33a56bc7590a06 0x120c16d8ae1806e 0x2b5c058842908f2 0x18942408ad10e16)) (q (w 0x1a94209832b05b6 0xcf43ab87590a06 0x20b42b742118422 0xe942a146a58582) (w 0x2b5e08e84c095a3 0x1d7a571c2e3098a 0x5a442642118422 0x27ce0ec89f295cb))) (q (q (w 0x1d5c3ac85031501 0x218e0ec88629503 0x2772573c66b09d1 0x140c36049dd88ce) (w 0x1d6440b875f0d83 0xcf43ab8389073e 0xcac108874f13ba 0xe3419784e895d3)) (q (w 0x195c30a8609091e 0x15940e485210b26 0xafc125824708be 0x24cc51c857d0af2) (w 0x1ca43a487510e16 0x15e2575c75f0a06 0x29cc0e681c913fa 0x13ac1b481630a4a))))) (q (q (q (q (w 0x122429e82e509d2 0xb8c1bf88650e96 0x1d4c22683a507f6 0x1d7439487490ea2) (w 0x2942172c7590a06 0x1d4c172832715be 0x291c47c866b0e9a 0x20ec53f883f0cfa)) (q (w 0x2baa172c7570ebe 0x121c37580e901fe 0x19f417284130836 0x20fc33588f90be2) (w 0x12b4294874d148e 0x119c1a382db0c4a 0xcac108874f13ba 0x1d5c3ac8ae90eba))) (q (q (w 0x2ec3a342e5867a 0x28e415e870b050a 0x27f40768a9c93fb 0x122452849fd849a) (w 0x11344e68327153b 0x1d4c3af82e5077e 0x277423382db067a 0x84619582110e9e)) (q (w 0x2482172c14f0459 0x2824239874b072e 0xefc501433d8e9e 0x119c1aa8397089a) (w 0x280c1998a9493bb 0xefc19d844c8667 0x119c4ee83330677 0x18941958211067a)))) (q (q (q (w 0xf417783768423 0x110c1d988a085df 0x10fa195c4730882 0xb8c1b943338c5e) (w 0xece04480a2867b 0x15ac11a824d0dd6 0x1abc41f882b106e 0x11fc499857b0d52)) (q (w 0xf9c1f0875f08ae 0x1d7c3ad854908d6 0x131c108875305c2 0x2b02312c7550eb2) (w 0xb841ed8625113e 0x233422046258ea6 0x11ec312875c8c5f 0x22862df883e8c4b))) (q (q (w 0x1002466ca650af5 0x38417189dd80fa 0x14c4053848910ca 0x2b063a983ad0882) (w 0x2b043a688a10819 0x1aa447588c7129a 0x115c23f89330af6 0x8443ad875d0a92)) (q (w 0x11ac1ed83e10ebe 0x1d4c17084650e9e 0x292c3a748a18c4a 0x2b7e2808ac69497) (w 0x1aa429885770912 0x110432088c70d1a 0x189452588a08c83 0xb8423283db07c2)))))) (q (q (q (q (q (w 0x2b9c30c46258ea6 0x122c281853b065a 0x1d3c3a58ac70eae 0x140c19689e68a77) (w 0x279e35682bc9143 0xa24055862f0af5 0x231c4a68ac08c5f 0xde2560c6a911d6)) (q (w 0x17ec1614ae79182 0xc0c1c24ae98d66 0x14bc2204aeb8056 0xdca297c57b0c9e) (w 0x14d2327c52110d2 0x291c35a896f03b2 0x65c34e864e8d6b 0xbac56385010a32))) (q (q (w 0x1d643aa8497098e 0xb8c326464f8e96 0x122424688650caa 0x20ec4b78a7f0a62) (w 0x15ea326c4ad148e 0x152422e82911582 0x2cc50a469d8eba 0x1aa45664ac19122)) (q (w 0x1c2c560883f0c9a 0x1d4c1d1864f0d3a 0x13843ac87490ea2 0x1d6c3af8549075a) (w 0x193e1c4875d0422 0x1d5435889411041 0x1174148869d0af6 0x2b363ae85490eb2)))) (q (q (q (w 0x2244576c0b311f5 0x1bac03b80d095df 0xb0415f824d04fa 0x122428084f681a3) (w 0x10fc2988577064e 0x17cc463894d11f2 0x2cc3a34af18be2 0x34615f80d1050a)) (q (w 0x221c11a83b312e1 0x1bac03b8aed0e8e 0x1b243af80d101e2 0x1ab45778487073a) (w 0x205c566870b15de 0x121c1c4864f073a 0x1d64312875305c2 0x1d74108875b0ebe))) (q (q (w 0xb0c1268a8a80ef 0x117407e8af1102e 0x3a407b870b1266 0xeb43af854900ee) (w 0x1d64108875b0eba 0xa44462857a80ef 0x1902068c54908ba 0x103407083a5014e)) (q (w 0x15ec354883f0b7e 0x102a1d9c45d0522 0xcf61d28437067a 0x14640cb8a730af1) (w 0x7642448ac70a02 0x19063af85350a62 0xa3c2848ab70ad5 0x15ec2bb8607051a))))) (q (q (q (q (w 0x19041d2833d081a 0x1a64354896f0c3e 0x2b0441f8a471076 0x1d2c1d183b30e16) (w 0xf2439487490ea2 0x15243ac875305c2 0xe24108875b0ebe 0x103a19ec625090e)) (q (w 0x3421d9c5bf1326 0x65c28c464f81de 0x13dc4c9c4ff12e3 0x1af41bd849714e7) (w 0x9345344a8b8816 0x1d1a534c2350c0e 0xaec443827d0c52 0x2a2c1ef8a690d5a))) (q (q (w 0x205c1d9864f0e16 0x121c19e839d0d92 0x1d64312875305c2 0x1d6c3af80770e9a) (w 0xb0a19ec75d0422 0x9341d2845d15e2 0x10343858933102e 0x16fc07b80fd0dd6)) (q (w 0x3a43af854901f6 0x17ec33d86ea8c53 0x15ec40b86b30206 0x152422e829101a2) (w 0x2b7438540d181d2 0xcf4074862901a2 0x1d7403b874d0ebe 0x1de3ac82110eb6)))) (q (q (q (w 0x1c2a19ec8650ea9 0x14ec56087550d3a 0x10c4108875b0746 0x14ee1c4875f0eb2) (w 0xe745778acd0e15 0x1d7c108875b0a76 0x2a5c3aa453b8712 0x13142638ad50c53)) (q (w 0x14ec41f86510cfa 0x1d7c2a487590e9a 0x14ee3ae82110eb6 0xecc07280430745) (w 0xcb41f243b38b7e 0x2b543aa874b07cb 0x20fc328867d098e 0x121c1c4853b0766))) (q (q (w 0x152428a84990c4a 0x140c3ae82110eb6 0x1dc3ab87590ebe 0x1174461857e8767) (w 0x1c2c49988170586 0x1bac07b80fd049a 0xecc074875f01f6 0x1d5c3af85490a06)) (q (w 0x8443ad875d00ee 0x93451540778eb2 0x8cc43289e08767 0x7642448745045e) (w 0x14c403e808305c6 0x25341fe83fb0a6a 0x15242b6869911d6 0x104c3ae875f049a))))))) (q (q (q (q (q (q (w 0x1d341d6842d0dd6 0x1d4c17080770846 0x15b203bc2110eb6 0x152422e82910b2e) (w 0x13542c886668a77 0x14c44c485688aff 0x143c30686768b2f 0x19de35584528a1f)) (q (w 0x106c422467b956a 0xee4161874d0bea 0x3dc2a484511266 0x205c3af8ab5049a) (w 0x3f407d86eb01d2 0xb84108875b0cf6 0x19ee3ac86250ea6 0x122c41c8949147d))) (q (q (w 0x19ec3ae469d8a92 0x114a33dc0770e9e 0x1ab44fe46ab8182 0x25261dc8a36908b) (w 0x140428184f70ead 0x112c05c89330af2 0xbac19e444b8ebe 0x114a19ec75305c6)) (q (w 0xcf41b983270896 0x28dc1d285310912 0x20ec354868d0c3e 0x1d643a5883f11a6) (w 0xe243ae875f0a92 0x21942458754867b 0xdec3ab849914a2 0x1d6c3a98327067e)))) (q (q (q (w 0x19ec3af833d10e2 0x189424382110eb6 0x24b219ec0770e9e 0x3dc3858a39154a) (w 0x1d643ae883f0be2 0x140c35c437b81d2 0xdec19e444b8eae 0xb843af89490e9a)) (q (w 0x1dc3a786250ea6 0x21143af433d8cf6 0xf6421686eb08a2 0x1dc3a7867b067a) (w 0x1d74312875305c2 0xe0c1a1875680ef 0x25042f086830916 0x15ac34c86a11046))) (q (q (w 0xb8c303854900a2 0x131c205840d0ebe 0x1d645048a4b0eaa 0xcf63a784730e96) (w 0xe1a1bdc0fb1165 0x38c0728409005e 0x344385442d80a2 0xcf43af842d01ee)) (q (w 0x2824239874b0eb2 0x38a068c5810e9e 0x10b6028833d817e 0x10b424283410705) (w 0x2524501842d80a2 0x280a068c75b01a2 0x108c1ec8a09124a 0xb84108807701a2))))) (q (q (q (q (w 0x1de3ae86250ea6 0x392068c45d0c5d 0x142442645e180fa 0x3c456c46078a16) (w 0xa4453d4625849a 0x19ee1d6874c8c5f 0x209a341c33f14e5 0x2ac29746a1850a)) (q (w 0x1664293452f88ba 0x283a438c2c10d73 0x22ce2c08291118a 0x1baa35cc6b9057d) (w 0x3a407f88170d2e 0x76413b46978202 0x249647c8a8e918b 0x10a44a4c3b30dd5))) (q (q (w 0x1a3441585969313 0x28ba2cbcabb11a6 0xe942054a0f865a 0x46a517c43f05c6) (w 0x28bc1b94a4b8ea6 0xbd600582f4945f 0x2462534c3a5087d 0x51c2b54a7382c6)) (q (w 0x15da53dc4d30a4e 0xf142054a8b8a06 0x2ad6045840e954b 0xbd61ba82f506e5) (w 0x103a560c49309ed 0xd2c1b94acd811a 0xb8c25d4ad5869e 0x14940c6857895bb)))) (q (q (q (w 0x14cc0fd810d0a16 0x13443068655091a 0x15245158a7b0ad2 0x23e4469882b0d1a) (w 0x2bb652c8941148e 0x14cc298806d0769 0xdca578c94d15df 0xa142bc43318662)) (q (w 0x2bd6171840e95e7 0x2bde1a9834b09d1 0x102a333c5930ccd 0xb5c1574af985f6) (w 0x2a2a57dc7531532 0x3040704a8b8a92 0x2bfe1a2845295fb 0xb5428c4b018186))) (q (q (w 0x2b0427f80d5032e 0xc6425e40d58926 0x8240fa4b038986 0x9ec582c27903eb) (w 0x2c262f882c0960f 0x604585c0b704f1 0xb6c1e189b8961b 0x2c461a2844c961f)) (q (w 0x11a438582891199 0x2c4e3ae854908ae 0x2526209842f1291 0xb5c58983c31621) (w 0x1d7c3ad8b0f00ee 0x1d5432984869623 0x25042cb864d0826 0xd1c3ac80f714b2)))))) (q (q (q (q (q (w 0x1d243a8875300ee 0x13843ae854906ce 0x165e3a6874f075a 0x291c34688f90c81) (w 0x15242cb82d511a6 0x1d343a783ad0ebe 0x3442cbc70b0eba 0x1d3c1d6875f0a92)) (q (w 0x15ea326c75d0e9a 0x23e429a844104be 0x234c523868d0c7e 0xeb4326845704bf) (w 0x15243a68b110e9e 0x19363ae875f0eb6 0x15243ac850315e5 0x291c47c875d0eb6))) (q (q (w 0x1d1c3af864d0eae 0x124c2628adc8c9b 0xf3455d856907f6 0x15ec2848463082a) (w 0xc143a487510af2 0x1d5256ec7590422 0x2bce17584c50976 0x2b5429082e31442)) (q (w 0x1d442b884630716 0x84418282d70e92 0x92c44345718862 0x14742b54b11839a) (w 0x164c12382bb1627 0x142c284845f0c12 0x1d442bc857b15ba 0x84418287290e92)))) (q (q (q (w 0x15942914add8eb2 0x18242c981c9110e 0x181c2be857108c2 0x2c4456e85530aa2) (w 0x23e430f8941050a 0x29642fd88e91056 0x160c4698a471076 0x1ca43a487510eb2)) (q (w 0x844182874d0eba 0xb8c57945718862 0x2bdc56a85210912 0x31c45f4ad58716) (w 0x164c0b481c904d2 0xf5456a84630c12 0xa145888a810af2 0x25043ac85031146))) (q (q (w 0x167433588f90c3e 0x291c41d8a590bf6 0x1d442b887570b06 0x1d343ae87290e92) (w 0x15c62188211060a 0x1d7a32fc65f0ea9 0x15c632687470ae2 0x29a256ac3a51399)) (q (w 0x35457d8a69864e 0x10fc194864a95bb 0x19544e683a507f6 0x197c17584890922) (w 0x1d4c2708add0eaa 0x1d343ae87490ea2 0x193410882d70a52 0x234c47485710e9e))))) (q (q (q (q (w 0x110a194ca470c7e 0x2a041968503113a 0x1d1c3af83290eae 0x19ac31f85710e9e) (w 0x2bea194c759148e 0x1384248865f0782 0xb5c294874d0eba 0x1d4422c860d0caa)) (q (w 0x1d7c194845b0e92 0x84418285710e9e 0x5a4086465f8c9a 0xcb428188a309da) (w 0x1ca4588865f0eae 0x160c2fd87470eba 0x1d6452388f90cd6 0x1d243a884590c1a))) (q (q (w 0x1d3c3af832908b6 0x193410883050ae2 0x15c62448ad48653 0x115c2348925148d) (w 0x115c2348a8e8c9b 0x227617583fa8cbf 0x194426284c70c51 0x15243ab84990a06)) (q (w 0x11742cb46298eb6 0x1d3c1d686b508ae 0xd9c03b8629161e 0x15243ac83290e9a) (w 0x165e3ae875f0eb6 0x2bb419383ef06e5 0x14c41d283a9089a 0x12ec28185090912)))) (q (q (q (w 0x208440b87550a4a 0xe241d0831f062a 0x1d3439487490ea2 0x20ec30f88d30d1a) (w 0x1d742a48a591282 0x1c2c40b892c8753 0xfbe07480ff0206 0x121a1d9c41b0765)) (q (w 0x1bac1f789490752 0x197c3ae874d0766 0x15243ac8a4711f2 0x165c3ae875f0eb6) (w 0x140c1d08ad28753 0x115c3ab855f090e 0x1d3c1d686b50c82 0xecc37583ef0752))) (q (q (w 0x15242cb82d51292 0x1d343af875d0eb6 0x23e4469868d0652 0x1d6452c8941148e) (w 0x1c2c49988488753 0x1c2c07789e88767 0xecc55143ef8d92 0x170424743ef87de)) (q (w 0xa3c196858b14a2 0x181c56e857d0eae 0x134c2a985510eaa 0x9342b7884f098e) (w 0x1d44209842f0dd6 0x1d7c3ae87290e92 0x23e431f88d31056 0xc142948759148e)))))))) (q (q (q (q (q (q (q (w 0x140c3ab455f8422 0x20cc54e84ba8b2f 0x114c26383270eaa 0x1bac12689fd0ade) (w 0x104c21783170642 0x165a314c2110eb2 0x205c3aa85251066 0xe8418f83151042)) (q (w 0x4322cbc2110712 0x154c30682bb0392 0x116c22c857509a6 0x9342af856f109e) (w 0x10bc31486eb0e9e 0x1d243a884870826 0x17ec3af875d0e52 0x1d64469882b0b06))) (q (q (w 0xaea2afc211060a 0x1544303824b039a 0x15d62be857b0aa6 0xcb45078571147d) (w 0x1d5a2b8ca470cd6 0x11a43a78571161a 0x115c2ba827d1266 0x1ca43a487510ea6)) (q (w 0x160c2fd875f0eba 0xca43ac8a4711f2 0xea4108830505ae 0xfbe34b83ee8653) (w 0xea42cb83290abe 0x160c2fd875f0eba 0xca63ac8a591282 0xea62a483ad0d69)))) (q (q (q (w 0x1d4c06a84471531 0xc8418f848681ab 0xe2c28485208abf 0x13dc1ae84868c53) (w 0x14c437584890852 0x26e422983a5108a 0x234c34685490672 0x12ec24485308c83)) (q (w 0x20842058755074a 0x121c1c483a1062a 0x190403b89c50abe 0x17ec346894107de) (w 0x1d642c188d314b2 0x1d6c2a483290ea6 0x2622320c75d0ebe 0xc9c17a465f8826))) (q (q (w 0x43405d860108a6 0x134c26883890e8e 0x24cc147828d098e 0x15e43288487050a) (w 0x197c3ac850307de 0x20ec2fd88f90c3e 0x19043ab8583148e 0xca41f587290ea2)) (q (w 0x1d743af875b0a92 0x1d7c3ad85490c9a 0x10dc19542f58eba 0x14c401e83ab087a) (w 0x12241bb837309a2 0x205c27b82e30a4e 0xd741aa8aa50d92 0x1ca43a882db073e))))) (q (q (q (q (w 0xf61c4874f0eb6 0xcae16b83151549 0xf43aa83e50ead 0xe2419580770ca6) (w 0x187c4a083ef090e 0x197c2fd868d0c7e 0x234c523883b14b2 0x152419487590b06)) (q (w 0x1d3c3ae875f0eb6 0xbec552403d85ea 0x125c56343e585ae 0x1404236807707ca) (w 0x15ec2bb87571266 0x291c32f88f91516 0xbd401e84570eb2 0x1d7c3ae875b0a92))) (q (q (w 0x21ac2cb403d8652 0x121c35683ee85eb 0x1d743ac82f5087b 0xf410884270ebe) (w 0xbec55e42f58652 0xefc40989cd05c6 0x109c16b875d0ea6 0x2c343a345978422)) (q (w 0x1d5c2ba827d050a 0x291c2b885fb11f2 0x1d243a887530b06 0x11bc22b83050e52) (w 0x165c3a782d505ae 0xbd4108875d0eb2 0xf63af8329007a 0x28da17ac48d0a61)))) (q (q (q (w 0x7c411643298786 0x3841d289dc8ae3 0x58c132459788a2 0x13fc1b089708c03) (w 0x17140b7464189ee 0x4e425e464d8b62 0x8c410381f68ca7 0xec55946b58466)) (q (w 0xaf2410c0e7081e 0xa1445f4845850a 0x162c2e1816c9093 0x234c346853082db) (w 0x25260b78268924b 0x25c616b82db00ed 0x24fc44ec3ad1139 0x2626541848e927f))) (q (q (w 0x9da4eec35b05c1 0x2a0c24849e983e2 0x29461e0853e93fb 0x162a541c1f11535) (w 0x1a7a547c4910b82 0xa24297469f864e 0x12c07a80e28a5f 0xfec34f843e953b)) (q (w 0x12ea551c8eb118e 0x12c0714ab385fa 0xb5c17b8aa4957b 0xd0c55c84fe954b) (w 0xcfc522845295a7 0x182e2da860a95ab 0x2b760e481cd0b25 0x133e26781230961)))))) (q (q (q (q (q (w 0x7a2551c3ad1545 0x1a4c2ac4aed83f6 0xb8c54f46938c1a 0x2bce1978a3e953f) (w 0xe0a57dc0c314bd 0xcd41bf4b0f8686 0x18de16a8636962b 0xaba562cac511a1)) (q (w 0xabe3a982e10776 0xe1c58bc02f01c5 0x2c6e2a385429633 0x15ba4e5c3571395) (w 0x97c3a348419082 0x97e3ae85490752 0x263a1d4c1d90a81 0xf641e24b1d83ca))) (q (q (w 0x12ec1908864963f 0x2c8e53f868e9643 0x1112592c3ad07f9 0xe1419382fd0cf6) (w 0xeb454f467b8706 0x10e41fd874c953f 0xe1433d82e305fa 0x2ad221cc64514fe)) (q (w 0xeb41fd467b884a 0x1aa45458756956b 0x1d3403b8aa3066a 0x22541c182fd062e) (w 0x1d643a9897111b6 0x20ea551c75d0826 0x1d6c2a48abb0872 0x236c44a83170422)))) (q (q (q (w 0x1d4c01e874b12e2 0x238a21cc4130eba 0xc5c03b4b278a92 0x2aea1ccc8950732) (w 0x8443ad85491546 0x1d2c44a8439062e 0x12c209875d007a 0x1d4c4b888db090e)) (q (w 0x10e601e874b0202 0x10e43a780470731 0x1d2c4b888db090e 0x4043af8753007a) (w 0x10e635485748733 0x2aea551c83f0be2 0x10fc28485730c46 0x191429385230aea))) (q (q (w 0x6ec2f8867d0d52 0x18c263883f1076 0xbe418d83270eaa 0x1d243a888950706) (w 0x1d2c4b888db0e52 0x1d6402b8753007a 0x1d3c02583050eba 0x115c236846900ee)) (q (w 0xf43a581010732 0x20fc4c241018ebe 0x10fc48f84008637 0x188e32f875c8733) (w 0x21941bf83350931 0xcd62948a9f05aa 0x1bac078824d10a1 0x188c3a6833512d6))))) (q (q (q (q (w 0x25c446d84131576 0x15243a9803d0e96 0xeb412f43358eba 0x11b403b8aa50e9a) (w 0x14a419a848708ae 0xf43a5897111b6 0x1d3c4d086c90ea6 0x10bc31286ea84bf)) (q (w 0xbdc4a143358eba 0x25c446d89428c4b 0x197e01e874b0ea6 0x23bc24483c11399) (w 0x189432f82e305f2 0x236c12f875b0422 0x1d4c01e874b12e2 0x97e3af875d0202))) (q (q (w 0x97c32fc6ad0d2d 0x1d3212fc75d0eb2 0x12ec20983cd110a 0x121c1a784630c46) (w 0x1a5c2928a8b0eaa 0x29fc26284c709a2 0x19442f8867d0d52 0x152424c883f1076)) (q (w 0x236c3a487510a52 0x1d4c01e874b12e2 0x1d5c281875d018a 0x197c24344638eb2) (w 0x118c3ad8211066a 0x97c218846915aa 0x1b243ac89a10eba 0x1d2c4b888db0202)))) (q (q (q (w 0x4063af8753007a 0x1c2c3a7845d1199 0x1d742a481011266 0x112c3ac425f8ebe) (w 0x1dc17c8496866b 0xcfc233837f0c82 0x152412f833515aa 0x236c294875d1266)) (q (w 0x1d4c01e874b12e2 0xeca12fc1010ebe 0x10bc3ae86eb0d5a 0x97c3ad82110202) (w 0x122451088ee866b 0x10f206ac0d50d06 0x1d2c4b888db08de 0x84416a8753007a))) (q (q (w 0x1d743ac825f0eb6 0x204a1d9c3350202 0x35456a443d85ee 0xb543a9897111b6) (w 0xecc21e874d0eba 0x97c3ad8211066a 0x121a06ac03d0e96 0x160c22b85fb07de)) (q (w 0x236c19a80d51502 0x1d4c01e874b12e2 0x24cc3ae87590ebe 0x106c3ae403d8202) (w 0x4060ec822c81ab 0x39212fc3d9146d 0x154430343358112 0x2ac22043b38aa6))))))) (q (q (q (q (w 0x10f6249886487df 0x112e2b081150a31 0x2654104814f0235 0x9e413d81b9036a) (w 0x118e41b888902f6 0x188e13e82790ec1 0x7143a288bb0369 0x22ec231465f8376)) (q (w 0x13ea231c76d0546 0x5ec13c469782fe 0x140c27d876e8d5b 0x212431147298a02) (w 0xc9c3944623857e 0x2504460852506ea 0x22160b181a890a3 0x214652c88d710a2))) (q (q (w 0x214244ac429081d 0x1dc44d28837071e 0x11d436587450eee 0x1744442862290a3) (w 0xec42846238bf6 0x1d9202bc0570346 0x1b2a02bc05700a2 0x15e45d80570086)) (q (w 0x1492428c24d0ee9 0xac3b28729071e 0x22dc37648cd80a2 0x1a1c31180e901e2) (w 0x28543658029119a 0x1dc415181c5004e 0x15e02b803b0eee 0x22ea311c17d04f5)))) (q (q (q (w 0x124c27f405780ae 0x22c46e8a46919b 0x17ec42480ed0dda 0x1ca42be86b311f2) (w 0x1ddc495877108ba 0x1d8438687691112 0x2c4016802f017e 0x11743bb48ef817a)) (q (w 0x1dc4016865e923f 0x2616144857c8cbf 0x1b2c44b865f11dd 0x134c303465f80ae) (w 0x29dc42448ef89a2 0xb401787610e52 0x197c3b881cf017a 0xa4405f8769123e))) (w 0x1ca6058870d0eee 0x1ca405880ef0e19 0x65f8cbe 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1787965338231652358),(10,381132868086438622484051445136945460723729),(30,95663820357678),(43,12214984758),(58,2028404386284037923462673126932486),(59,112163609231406),(103,66498742218954119836795020),(104,37783211930970660580843549),(106,783675269268750361),(128,101167352037427),(134,14905419600110310195234),(149,10846928735012546469894),(150,10847144907794660253702),(151,10847144912192706764806),(166,127243279689435022388150280),(182,247605539200129040543652315170),(183,1342130966160048171),(184,1342130966965354539),(186,96768768712846),(224,13577348635934796931113),(233,11879694480),(234,267427390867306544109615136794),(243,11289668611578937106450),(244,282280554095039643588122443794),(245,2312442300355490579888528234397714),(250,133053592027315),(258,126034796609696959604080660),(264,133604085973038),(277,828762946816860199),(295,693282995252667918627511648273),(303,120960977674453),(309,3468267141473241481242),(341,299616552525281457371286798416),(343,73450914479689449346547758),(361,14794739153262386675778),(370,828762948696940713),(372,1058466323251216591),(375,100949106390483070995275783),(377,12027664488512367419398),(378,111838699131638170830815314),(397,36574175471425635465281592),(404,1089992070801309908),(405,8929206035155875668169),(407,1486237360290627659),(408,6775141880085588885621298107613254),(409,12359741918334014865482),(410,100616052613262),(413,1094495670428688589),(414,14698152078),(445,14429659278),(460,232760536037201907819716591638),(468,134156727894067),(473,20771641895413477735266988153133924386),(474,12470404365078758055954),(475,12470512451469814947858),(494,133605831123122),(498,8929264583050610270409),(500,15975443351874511831069),(502,309521584070567438007828676663),(503,104575551798932480008347677),(508,34760417784597621097512998),(530,1026940026482163865),(533,981863339888590894),(534,1794255),(540,4594389093098609053895618868417870948171481122),(542,8966176092744169619654),(549,134706080940236),(561,100065893408822),(571,1751952487889944654),(582,194620672491619),(583,194621209362531),(584,194621209395299),(586,15705358563),(587,16242229475),(588,16242262243),(614,10335928353),(615,13208413748962376736809),(618,13282160193960348811304),(619,13282196222757367775272),(620,7302553858654636807934968194465862),(622,1049465172316979367),(623,15638003880),(632,3547447),(634,8670992152169519997106),(647,2271899778577775247328590166507564),(648,2515288693821595256373964144181282),(649,133602676686911),(650,15906717900),(651,15906717868),(652,15906472108),(663,63145348290970495287153816260730904605),(668,12765845008632473411666),(669,37783396492986990253768733),(677,13872496542212319518776),(679,12550668430),(684,13724918087124272185396),(685,13724936101522781667380),(686,13724936103172250435636),(687,128107870232736),(688,16443408564),(696,1094477526137757862),(698,4237577169922119083631047376055497164075794466),(703,2271889873847502045919047011418118),(705,28991799358),(706,1751936541212688390),(707,1035945575932575886),(708,1769950939722170374),(709,14315123789751604543522),(710,963869287847886934),(711,1823994135250616326),(712,1842008533760098310),(713,15089887040847405711394),(714,128649974456375),(715,846817485871673477529476980806),(716,3023169),(717,23287545918),(718,3547451),(719,40213812257534392876033887065721798678),(720,3449113),(721,3514649),(722,3547417),(724,3350811),(725,3514653),(726,3547421),(727,14499591230488700059682),(728,14647165183078376472610),(729,14794739135668052885538),(730,14499591248083033849922),(731,1765463286772056142),(732,113811198918822),(733,3186983),(735,118209178165311),(736,3187043),(737,3186987),(739,3350827),(740,2629935),(742,20334755902),(743,2744623),(744,3547439),(745,3186995),(746,14315123807345938333762),(747,3219795),(748,1035947775424774239),(749,18740564029514220810010638),(750,3449143),(752,10738581527),(753,3383611),(754,3468267142023601340442),(758,3468402267056396288026),(759,16443482301),(765,3547457),(766,14647165200672710262850),(767,102816619430041),(768,11585325427914766245938),(769,3318091),(770,3318097),(771,20771479616325677961960456857401491490),(772,15052993570294320398402),(773,12064621030353373036610),(774,14942313105852063088706),(775,247615211787421711076870914114),(777,1090000867498418331),(779,95668316520464),(782,28413151371725998391779357),(783,3514703),(785,1058448728716075162),(786,118211460325577),(787,3187027),(788,13577366650333038239821),(791,309521584107429387212148678681),(793,120960776274073),(795,8671005660219488985293),(798,13208413754460270772294),(799,3416411),(800,129207784677578),(802,3514715),(804,1044962122311065775),(805,122408203798455938494070850),(806,262473513392659557448776220706),(807,309521584070549409864685428753),(808,309521584107542002496432750654),(809,8560329705972183711912),(812,16443408569),(814,11806195462790361382941),(815,12215083062),(819,13318999609771288756258),(820,3383659),(821,3416427),(823,264948790558054204299589271594),(826,1058448728514674830),(827,120960977207450),(829,1026938926232289433),(833,1058470171944542412),(834,16617155289764583561958767352223170594),(836,3121521),(837,13651153631026661179442),(838,3449203),(841,2434178864865468816033824912195636),(843,129758144315567),(845,3121529),(846,309521584070648513799190675530),(847,114363101438023),(848,4612109390881181007904),(850,36573843362460719949152288),(851,103915929821340),(853,120960977551547),(854,103366643802266),(858,1089973376687325334),(859,15772016806),(860,34155991687202664849211424),(861,133606502392039),(862,1040450275608510671),(863,264948790558054204299589312554),(864,37783101309054662612598832),(1033,1094495120471548102),(1034,13429788191944845393964),(1035,95667176218673),(1036,196819561537603),(1037,196819561537571),(1038,8412692695292820635790),(1039,1612398074985767010),(1040,827009236169686802115452338255),(1041,3383655),(1042,118761685926041),(1043,423372453860212768),(1044,102816283074587),(1045,3449209),(1046,3088705),(1047,3088753),(1048,11806425166162566578193),(1049,1094503917638443206),(1050,3383599),(1051,12215238719),(1052,13872496542763753201752),(1053,28723363902),(1054,27716730939),(1055,27716730942),(1056,4464580491881910616120),(1057,10201014327),(1058,11806479191216354689056),(1059,8486331036855292018862),(1060,1441220604195110944),(1061,36574286196931022469922886),(1062,2028448957264014187371642338213922),(1063,4464634535077439062072),(1064,100059383775257),(1065,3481959),(1066,1914086473058533414),(1067,8486326530506415726742),(1068,36574286196931022201487422),(1069,1855549574715605048),(1070,101167352135833),(1071,7896035226496384286744),(1072,1058466873409683663),(1073,100615380738099),(1074,1040456873416392902),(1075,1094495670428688586),(1076,3023183),(1077,24763940926),(1078,36574175471425634928410672),(1079,1360113478899384334),(1080,34155991687202664580775968),(1081,14765744335),(1082,91277699689437103546294314),(1083,103366643630123),(1084,1094477526137757846),(1085,279807093712827554014836375566),(1086,1094478076094898346),(1087,11806425148020624842784),(1088,3468267139824309649430),(1089,85769423659067),(1090,11142603570144931602446),(1091,1441220604195176496),(1092,12483739711),(1093,1049439330438029478),(1094,1040440377856114857),(1095,91277847263391892245962766),(1096,12483674175),(1097,8043712770668483002454),(1098,118210788794518),(1099,10067517582),(1100,118209782169742),(1101,1396182408629731366),(1102,846785747288966696202599587919),(1103,14832763087),(1104,2535581007247571375893920432644156),(1105,14020088512500382261301),(1106,118211527385238),(1107,3023207),(1108,1044962122311065769),(1109,36574175493949131160223792),(1110,309521583996834513706558095408),(1111,18740564079055466381180954),(1112,247615514129579597174357114886),(1113,309519165923780305768411299869),(1114,118208238665881),(1115,720660613042978870),(1116,113811198836890),(1117,100065155137582),(1118,3121523),(1119,1441184870067208224),(1120,3481935),(1121,3121473),(1122,103366643630131),(1123,3383643),(1124,3416379),(1125,86322065391674),(1126,1094503917571096746),(1127,1026942225773895887),(1128,1040449725382910154),(1129,28186492990),(1130,119861129502799),(1131,3481903),(1132,255044362147287244147764895758),(1133,125358554357967),(1134,981902378725531702),(1135,117658146824271),(1136,3383607),(1137,36574286084318489246892064),(1138,2629943),(1139,11843088949288445984790),(1140,3449175),(1141,3383639),(1142,3088727),(1143,20771641885508748347590385332159676450),(1144,3468267135425726169102),(1145,12654889816365401161742),(1146,117659958689849),(1147,1040432131183337622),(1148,3416445),(1149,13892845722),(1150,13893066912),(1151,113811266068650),(1152,98967590600828),(1153,11745362074),(1154,133606032556210),(1155,16309330098),(1156,12617998514),(1157,102816283836559),(1158,120409073827982),(1159,9597206574),(1160,11745312918),(1161,12550791318),(1162,1062978718233223343),(1163,113811198787734),(1164,1094504467595583658),(1165,18740564029514220541575182),(1166,3383631),(1168,127008023118031),(1169,1896072624640409638),(1170,4280162592940142247998),(1171,1040432130981970062),(1172,7896143326083057901743),(1173,10469482555),(1174,4612109390880442679325),(1175,1035930179346415677),(1176,102816082608270),(1177,95667981099054),(1178,13208413754460270542886),(1179,299615645461936815731579945007),(1180,16309330130),(1181,102816149790862),(1182,113812004274351),(1183,284757342343890301735884415038),(1184,3481969),(1185,13960339654),(1186,129206173802669),(1187,15906513068),(1188,6369414459848860486064506218577946),(1189,11806195461140489961489),(1190,3383667),(1191,118208037339289),(1192,1715905546915610656),(1193,37783211921947516931080224),(1194,3121515),(1195,37782916841616125345742908),(1196,3039601),(1197,8412701704141611303112),(1198,103366643761203),(1199,309520072913279406173699104797),(1200,1855549573910167608),(1201,102816753819802),(1202,37783396497499936804012088),(1203,120409073909902),(1204,284754923200821343185275166746),(1205,125358889861273),(1206,247607957051759260403119570950),(1207,3416435),(1208,14295613486),(1209,120960977617083),(1210,14020088512500852293692),(1211,10335928343),(1212,13208332681418425950255),(1213,120960977576090),(1214,257522660594037598166517596182),(1215,15772434587),(1216,15772434575),(1217,11806461176817576706080),(1218,14020088505352482938909),(1219,13872496541113814548536),(1220,282281160255261593010564563010),(1221,13651108582383788974135),(1222,11476926618),(1223,18740564065547416412356630),(1224,3481963),(1225,1067482319471345866),(1226,103915594293390),(1227,96218677321870),(1228,94904919870141509616984090),(1229,15975159623998677336106),(1230,2028463815567242959403672777801746),(1231,927808051544481870),(1232,11678122033),(1233,13872496536164938219545),(1234,9664077871),(1235,14020088508102268911676),(1236,8412683686994054316182),(1237,1035946125889749142),(1238,1094495120404332698),(1239,13577366650333239574576),(1240,3449191),(1241,1040449725315760270),(1242,120410282213530),(1243,1026942225773920456),(1244,129207314825421),(1245,96768768606350),(1246,114363102478511),(1247,14026981518),(1248,120410617782426),(1249,99517681959056),(1250,125358889951436),(1251,14563885206),(1252,101716906582168),(1253,1026942225236975816),(1254,1094500068944937170),(1255,125359158419656),(1256,13872496542762007986201),(1257,113643639274792352479641625),(1258,14832320654),(1259,7969961829225159319755),(1260,114363102093454),(1261,133605831188693),(1262,1026942225304133832),(1263,113813011087535),(1264,126456253759655),(1265,1035928531555958934),(1266,125908712800351),(1267,423372453860278304),(1268,1094478076094898330),(1269,119860592836703),(1270,10738679953),(1271,981897980679020598),(1272,981897978665754648),(1273,134156726853683),(1274,1094477526070509718),(1275,119861130412127),(1276,125908444364895),(1277,1094477526070542490),(1278,282282369181081207639739269186),(1279,1053959974374162527),(1280,963883579619401744),(1281,963883581632667694),(1282,117661569515615),(1283,981902378993967162),(1284,981902378188660782),(1285,981902376712265752),(1286,6288116484562634050352753722933270),(1287,32342234076958386819817534),(1288,119861129642079),(1289,10335953038),(1290,1261713),(1291,134702859387036),(1292,13892845718),(1293,1094495120471548054),(1294,12654889822963007832090),(1295,10738581531),(1297,18740416487088478195286038),(1298,93468153200689),(1299,1094498968359362743),(1300,133056142303399),(1301,37783396492988639521259576),(1302,10738647067),(1303,57495885677360311363502085869878763594),(1304,1657386792527724561),(1305,127007620407462),(1306,1099011915513651410),(1307,14765744338),(1308,11806479191216153165853),(1309,120409141239986),(1310,12550815914),(1311,13356005721448725102666),(1312,109412682498185),(1313,134702725243050),(1314,13960339611),(1315,27918057534),(1316,109963579097225),(1317,810743601982406702),(1318,84122707042446),(1319,1657391190910009385),(1320,9003105606939157643476),(1321,1099011914909311159),(1322,113812004118673),(1323,120407261945998),(1324,28454928446),(1325,102815746965565),(1326,1396146674501828630),(1327,1094503914618151066),(1328,1058470172011749578),(1329,3468267142023601274906),(1330,25569247294),(1331,4612208495364099768382),(1332,12766097270135124099163),(1333,117659959304343),(1334,118761685926071),(1335,10738688150),(1336,1310870),(1337,1094504467595583531),(1338,13892796566),(1339,1445724207111176252),(1340,13892706350),(1341,113652604392412726822567977),(1342,10335993889),(1343,3514711),(1345,73450729886136926427529384),(1346,71032878431571747421151432),(1347,120957017759892),(1348,10336018582),(1349,114852565094406983399596124),(1350,8486475169637500305608),(1351,282282369181081190045405478946),(1352,118211594469465),(1353,8486466158589753508040),(1354,13960339658),(1355,8560329705974331457736),(1356,8966176092744169717970),(1357,8486331036855090659496),(1358,113809990828177),(1360,120410617757883),(1361,170161290326065380217912093907499444830242),(1363,8966158070098450620623),(1364,8486475169637231820950),(1365,8486475169637231820983),(1366,1661896989761962044),(1367,12550668438),(1368,1103484725191131290),(1369,1044962122311327951),(1370,103367400751576146292432966),(1371,20106865608529699711243525526577840162),(1372,114363102478507),(1374,113810192154769),(1375,8486470664938361307336),(1376,1094504467595583690),(1377,11806195460590801256473),(1378,1040449725382910150),(1379,15839617250),(1380,4169450606599028211774),(1381,1914091971287842864),(1382,972895730301067417),(1383,1711436585126035485),(1384,134156727500883),(1385,129207784571087),(1387,127558852591655),(1388,423372453591777312),(1389,123617277192007761833295906),(1390,15089945614031377539106),(1391,15772434541),(1392,66498742421617752537251992),(1393,127000640020519),(1394,145657470096019569166547312004427082432546),(1395,15680155844453767626766),(1396,1715904447135481888),(1397,8486466158589753516232),(1398,282280554205729115229634494482),(1399,916177787583101432530488442964),(1400,1022640630961644136171813126228),(1401,7343049354730934353507200694599756),(1402,118761685434439),(1403,1630361895557636173),(1404,1040450275608510665),(1405,1094503916765667511),(1406,120409073909910),(1407,129207382007962),(1408,129207382007995),(1409,127008761258150),(1410,8929066404873313271962),(1411,1089973926376063130),(1412,1855517135095595040),(1413,103366643761309),(1414,129205234262173),(1415,129206576603278),(1416,11806479223655571611689),(1417,113643491678320666631143473),(1418,1058460275534569670),(1419,13624410254),(1420,113812742340750),(1421,133604757094517),(1422,284744949599716521992184397846),(1423,133055538471123),(1424,1040456873416532166),(1425,3039575),(1426,103367400751576146292432918),(1427,309521584070535899066608844832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ca623085090af9 0x1d8448fc18104f5 0x440ec859103be 0x23bc0398097040a) (w 0x182429285270ac6 0x1ca400a841f083a 0x1cac3b189af0ede 0x17cc47c807d0ed6)) (q (w 0x17dc4a085f50b42 0x1bb43ba824d0586 0x1b2c3b881cf01f6 0x1ddc14880e901fa) (w 0x39c07180f70e1a 0x160a04bc0570cbe 0xd043b787691166 0xe3c3b28383161e))) (q (q (w 0xb0c2fd8463012e 0x1bb4148824d039e 0x1dd43b886cb0e1a 0x121407b80fb0eee) (w 0x197c07180e901fa 0x16644d7405780ae 0xa54149811a812f 0x91c14682bc88c7)) (q (w 0xaf4100857a8b33 0x6fc2c5465f851a 0x11ac1704729837a 0x1db408d472b88da) (w 0x28862a485308ed7 0x124c1f183d90a7d 0x265c09e81b887c7 0x2a0603681e8827b)))) (q (q (q (w 0x38a54fc3e1136d 0x2aee0598aa581ee 0xf0256ac0550709 0x23ac4b04b2987b2) (w 0xbac479889c92c3 0xeb450e889c91e7 0x1840ac8a40913b 0x1340db4a1d80ba)) (q (w 0x1a9626386a49483 0x124c4c94b2b838a 0xf8422849939582 0x4740d543e185c2) (w 0x2cbe0f28532965b 0x24224acc9590a41 0x8f44c74b3183b2 0x82414e498f8b02))) (q (q (w 0x263a599c1990413 0x8a413d4b358506 0x288e11e8a22966f 0x103a59cc8e70581) (w 0xf6c4ee4b1f963e 0x277618a845508a6 0x151429f820b03e5 0x2cf6016813c9677)) (q (w 0xaf259fc02d0371 0x82c2a248e791ce 0x1512105c3bf0a7e 0x82e1df820b03e6) (w 0x288a5a0c17b160d 0xc5c1f04a238b02 0xf86208840d1382 0x2d0e0e780971091))))) (q (q (q (q (w 0x239a5a2c1370461 0x1df2473c5811086 0x2d1e13e828504ee 0xe0c17e80310279) (w 0x8f459c4b49870a 0x2c660288b189697 0x12ec26181550271 0x2d3e0b581a6969b)) (q (w 0x2d4614180ef117d 0x14625a9c0f11061 0xbf42614b5586c2 0xe1c4ee838296af) (w 0x2d6617d82e093bb 0x1f4a5adc2fd1699 0x7dc1174b5d89fe 0x1ad409d811102a2))) (q (q (w 0x104658f841096bf 0x14c258fc1c5034d 0x71c3664b618916 0x2d960f2853496c7) (w 0x2ce25b3c50109f5 0x182c1794b398b02 0x140427e42f3858a 0x2da64b785348c17)) (q (w 0x69a49bc1c7126d 0x79410d4b6b8ba2 0x129c55987de96db 0x7145614b6f894a) (w 0x17262e481a69587 0x2dc6165849d12d9 0xce0cb819f0065 0x2bd25b9c19d0a31)))) (q (q (q (w 0xbec2074af58826 0x20d4442827a96eb 0x2b0c51185f103b2 0x114a442c1c50b02) (w 0x2a84561c3c307b6 0x99408e810096ef 0x4062e8859d034e 0x255a34dc69b0af1)) (q (w 0xa1c13249578a06 0x13aa143c2a503b6 0x1f6a152c16b0916 0xe025bcc7d70a92) (w 0x79459a4381943a 0x1614286858a966b 0x44039806f0a4a 0x5404d80990722))) (q (q (w 0x2dee1a185868a1b 0x15e20d0c1a10235 0x9343ec4b7d8a06 0x1bc008857e96ff) (w 0x26404d850d05a2 0x29144bb824f002a 0x1e5439a87cd095a 0x4620d805108e2)) (q (w 0x442ec84c71421 0x168407b871713ee 0x20ac4d185f71282 0x70c07482c10bea) (w 0x9342c080fd0daa 0x3ec50584710fb2 0x106c3ec4011890a 0x20c2127c471002b)))))) (q (q (q (q (q (w 0x93c28685a30bf2 0x17843ca87350f9a 0x11c44fb80510022 0x20c2286c1c701d6) (w 0x3ac28686870bf6 0x26a286c47116fe 0x9242fa85a1049e 0x2f450385e116a2)) (q (w 0x4c0e380eb01c6 0x1440088a110a1a 0xe741c0424f93ee 0xbc010824f0daa) (w 0x144238809301c6 0xc0a127c01113ee 0xe741c14381862e 0x27dc0288b1713ee))) (q (q (w 0x27dc0288b168a1b 0x1f4c4c987d68aff 0x281c11f8b4312d2 0x29c05e80ef11ba) (w 0x38c2c387d90112 0x28441c4839701ca 0x1b544fb87db00a2 0x15fc1c1857f0a1a)) (q (w 0x144238824f0dee 0x38a127c01113ee 0x93c38b850d8162 0x11c44fb80510022) (w 0x3bc5a18b5c8023 0x6e438b8a070972 0xbc05880bd0606 0x1b543ed8b19005a)))) (q (q (q (w 0xe241ce839b1422 0x11c421580e313ee 0x29140088a0911aa 0x2354238842b01c6) (w 0x1f5a127c9f70022 0x106c59388e31636 0x16043ed87d90522 0xf042388b7f08e2)) (q (w 0x244114892905ae 0xbc01880e70372 0x282446a842b0706 0x1c5c07489f70022) (w 0x3ec505847101ee 0x106c3524011849e 0x42181c581049a 0x322008c24f090a))) (q (q (w 0x13fa037c0a900de 0x21ea054c4f906b2 0xbac1bb40c9838a 0x10ae1c78526849f) (w 0x26d22bfc5cd0359 0x168606083398672 0x9e22d1c0b301c1 0x2dcc13c45cd8182)) (q (w 0x160a2ecc0a909f2 0x1a9614285e19336 0x9ea43dc7eb0235 0x9c0da48d58182) (w 0x266e05e827891bb 0xf124d1c8dd04f1 0x269a4dac44907b6 0xa44077845d15d2))))) (q (q (q (q (w 0x1a6e34d856a940f 0x1962504c503098e 0xbfa32cc54107ba 0x124c2614a0b9606) (w 0x2ba624984bc9423 0x6ca58dc20d04e9 0xf025aec15702a2 0x265413c4b7387b6)) (q (w 0x22ec071417382e6 0xa8c5448089013a 0x81c58d409d8542 0x55c0a881b09513) (w 0xa7c05e87608363 0x39258dc09d0542 0x2e060448b7f81f6 0x224258dc04f1636))) (q (q (w 0x27658d809d017a 0x96408a81d711b9 0x394016809d01fa 0x23c4488151004e) (w 0x2c6c0dc88909637 0x226258dc027005a 0x224458d8b83809e 0x2e1632b848e9637)) (q (w 0xcb41b94b878b26 0x2c6e58d88889713 0x954103820d04e5 0x2b9c32142558362) (w 0x15a573c43f05c6 0xa8445d4b8b8542 0x2c6a2a7c54f0346 0x23c55748bb82f6)))) (q (q (q (w 0x226412a454f8a9e 0x2c6c45d80bd009e 0xa843b44255813a 0x292e1518a4a9177) (w 0x2c6c0a88a8904b1 0x3dc14e4b8d813a 0x3841038259021e 0x2741198b1b04de)) (q (w 0x9be12a8837011e 0x9e25c7c4830819 0x2c6c5c6826f01b2 0x95441b808f155e) (w 0xa8c4b8426f9636 0x23c4fa80c1078a 0x39444c8b8f106e 0x20dc0478b1b04de))) (q (q (w 0x2262137cb8d04aa 0x2e3e0148b8d817a 0x39a5c8c94d0a69 0x9ba5c9c08f0052) (w 0x2c6c12a8837171e 0x1604199837884ab 0xcce4cf87b484df 0x1b824cfc5491001)) (q (w 0x9e258dc6e50a92 0x2e3e05e80e30052 0x1daa5cac02b1359 0x151c5684b978542) (w 0xb5416b846e95a3 0xe7c1d082e09733 0x7fc1a786849737 0x15dc290818d028e))))))) (q (q (q (q (q (q (w 0x6da0c6c5230af2 0x55c0a88b5d0052 0x2e7626385228d0b 0xcb42214b9f838a) (w 0x2e8e05d84509743 0x13aa564c5031591 0xc5c4194ba582d6 0x137c32943218642)) (q (w 0x173e2e781aa974f 0x162a5d4c23103e5 0x1341c145d38ba6 0x45414d4bab873a) (w 0x215452c42998532 0xeb41cc429b8916 0x1e3420d86ee90ab 0x2ebe18f84de975b))) (q (q (w 0x2ec616b82db0745 0x6ca45ec8bd0af1 0x7dc1164bb38052 0x2d260298b4883ef) (w 0x14da5d9cbb3036d 0x2c8e1d68b251646 0x39a5dac04f1275 0xa843b34bb7817a)) (q (w 0x2a7e2138a9e9773 0x2ca2008c3eb0021 0x129c26e4405880a 0x227e23d889e89bb) (w 0x184a592c4711649 0xc741954613894a 0x2ca60858b708657 0x1a4a4e6c9391399)))) (q (q (q (w 0x11cc49f46938946 0x2cd60768b34927f 0x2832064c2a30191 0x11cc35f4a0d842a) (w 0x181e25086068d7f 0xe6244ec4731139 0x127c477439988e2 0xece25083b291df)) (q (w 0x1a822edc2a30bb5 0xa845a546a1853e 0x1a9614f86a49697 0x402595c2a31655) (w 0x11c455a4101854e 0x283e2398a0e854f 0x281a479c47511e5 0x11c442a4a07839e))) (q (q (w 0xf742b0854090ab 0x2ad619f8baa8ac3 0x1e3c5b8c29112a5 0x25de01d89769777) (w 0x12c25dec2ff1065 0x14144264bbf8916 0x3c0954bc18a0e 0x2f1617584b29787)) (q (w 0x2f1e3dc82eb0ff9 0x137a46ec02d11b9 0xffa5e4c4bd1606 0x160417584c712c2) (w 0x1ff426388109797 0x26ee02789ba979b 0x4aa5e7c08901c1 0x199c26b4bd18b7a))))) (q (q (q (q (w 0x199e010805c89af 0x225a5e9c13b0461 0x2a428c4bd58092 0x131c4064bd789f2) (w 0x1fbc08d4bd98ff2 0x130e50584c297b7 0x282e3e385490f95 0x8ba5eec32d09dd)) (q (w 0x2341174bdf84aa 0x2f8e0f8865897c3 0x27125f2c3ad0a61 0x10741794be788da) (w 0x1fac2a487f297d3 0x2fb608d8beb8fde 0x46a5f7c4a50235 0xe3c3da4bf183da))) (q (q (w 0x15244034bf38dc2 0x11743ec4bf59016 0x6240b64bf78e4a 0x2fee263856a97f3) (w 0x14fa5fec17d1345 0xd145504bff877e 0x2fc414a82789543 0x269c34489ae9803)) (q (w 0x3006600827a8d13 0x300e14981ed04e5 0x9d2602cadd0c11 0x106c5924c0784fa) (w 0x9ec01389949813 0x300e05b8c029817 0x148a605cc0b04e9 0x66c27c4c0d8a02)))) (q (q (q (w 0x56c5e44c0f97ae 0x304e09b822c9823 0x8bc118813517e1 0x305e5328974982b) (w 0x1aa42208ad10af5 0x2b4641d883f0c8a 0x181c47784170ad1 0x306e0478b449833)) (q (w 0x14ca60ec1e50439 0x2d745f748bd917a 0x79445e4a899512 0x2ac45294b5d850a) (w 0x2b3e2818ace9563 0x1ae260fc3431529 0x16040778291039e 0x308642189528d73))) (q (q (w 0x11fc0704c238522 0x1bd44f884490812 0x309644f86f308ea 0x3082611c0e91845) (w 0x308c5c7827d01de 0x1c142a4895f0dde 0x1bb450a86c30b02 0x1c0c612840f011e)) (q (w 0x1b9c1d28449077e 0x119c4e2870708d2 0x11d437a86fb13e2 0x257e22b889f0de6) (w 0x2fc4ea802b08a9 0x257e44f89f112be 0x46a610c7e30235 0x49c3b24c238f5a)))))) (q (q (q (q (q (w 0x224401e4c258f5e 0x6ce0b181b2984f 0x25f2614c03f0f69 0xa7c5b6497d824e) (w 0x30ae3ef811a96db 0x160a616c32709d9 0x49c3fd4b6b96d6 0xefc1f04c2f8eea)) (q (w 0xc5418e881287c3 0x30c614f8a58863b 0x27ca2f2c29f0bc9 0x15ac44d84b10a8e) (w 0x27ce41585dd1362 0x69a606c1bb1819 0x71415f4c3382c6 0x78e0f18220986b))) (q (q (w 0x30de14f816f04c9 0x4321b1c3630a31 0x142c2914c398402 0x2d961d68b649877) (w 0x686014801f0341 0x221a61ec8871009 0x140c5d24a7794ee 0x2b6611f8ad8974b)) (q (w 0x272261fc1f10a85 0xe3c36049c9822a 0x16403086d29883 0x34a621c0e90712) (w 0x2e7c3e24c4588ae 0xdc42c387a6988f 0x324151803b107e 0x12b419387c5098e)))) (q (q (q (w 0x196442385608193 0x32433e8c4686e3 0x7c41b840c989ce 0x15407243718efa) (w 0x154c54748478112 0xa3456d4a8f8a92 0x121c22b8aa295b7 0xafc1c4830d01d2)) (q (w 0x160c4a085fb0a4e 0x27f2551c41314b2 0x15242a8830d0a12 0x25042b585270a46) (w 0xaec2fa85f71056 0xf44186860693fb 0x25042bd85790a4e 0x31262f985f711f2))) (q (q (w 0x211c45b88df0f4d 0x312415f80e9108f 0x9342b382470dea 0x27f411f824b11ea) (w 0x1ccc3de87931546 0x20b415d45678f92 0x142c547482d8ade 0x20ac4a088390a46)) (q (w 0x237e26385f50bee 0x296454789411875 0x3a442384c710b2 0x93437a88df057e) (w 0x20b411f824b11ea 0x131c39987bd0ace 0x268a2b3c7c50f92 0xa143be817d181e))))) (q (q (q (q (w 0x12242b3884784fa 0x31222b3c7cb0f86 0x237c54789fd048e 0x142c0b181a70242) (w 0x2e7c28087cb09f2 0x17c42fb88351282 0x122439987bd0f26 0x1f243e284c70f86)) (q (w 0x2dfa2b3c5670e9a 0x22dc04488df804e 0x23d412686f501d2 0x159c15f82bb047e) (w 0x3a45c745678f92 0x1df413e82c11547 0x2c3438a4c3b850a 0xa14148877d1893))) (q (q (w 0x1f0c2b3827d0f96 0x20b64fe882c8acf 0x17ec15e80e91375 0x1ef4547856b0d46) (w 0x27f63e587c90e66 0x93437a81031375 0x73c36989fd1897 0x7240e681c50e9a)) (q (w 0x1f143e484c70376 0x211c3e549fd8ace 0x1d343e1848913fa 0x159e3e28567038a) (w 0x2f5c607819d1345 0x282a4fec17d09f2 0x1d32626c54714a6 0x1df44fe8c4f8546)))) (q (q (q (w 0x12243e18567053e 0x30ee61d82ba8acf 0x29c45b4c518f96 0x151c2a081d904ce) (w 0xa14424857901d2 0x1df4044887898a7 0x93437a8c5318ab 0x314411a823f11ea)) (q (w 0x19fc2fd859d11f2 0x1f2c3e485230d0e 0x115c209848698af 0x15f42b780e918b3) (w 0x17ec47c882b057a 0x316e2c18a4711a6 0x1acc0da859d0c01 0xd3c3d389a7008e))) (q (q (w 0x2bac5d540478716 0x1834182838d0f4e 0x150408681d9008e 0x1a6c2a385530aa2) (w 0x1ef43c9877d050a 0x140c26384ad0e66 0x1244b340478712 0x316c49e89f701fa)) (q (w 0x9f40bd89a28c03 0x131c1c480470c02 0x1240da40478a06 0x9944b3c1630c03) (w 0x4745d94aeb850a 0x31343b3889b1757 0x15040ec8aeb0efa 0x1674415856b0a8e)))))))) (q (q (q (q (q (q (q (w 0x1484343868109e2 0x1f2c28184c7008e 0x7240e686d31896 0x131c62b81bb039e) (w 0x11e3e585030f92 0x13b447a816b06e1 0x19f42fd866918a2 0x7145cf80c90d0e)) (q (w 0x12b424480470e9a 0x140c3e4848b0f8e 0x30b2064c5670f96 0x1340da838302c6) (w 0xdc604486f4809b 0x2e7e11a824d0462 0x1f12616cadd0d29 0x3041e040c98192))) (q (q (w 0x84c2b04c5184ee 0x7c451383dd18a2 0xa7c3be8bb914a6 0x122c3e380c918a3) (w 0x1562064c4890ace 0x2f5a2b3c201185a 0x30dc132818502c6 0x13441a7860c98b7)) (q (w 0x15f429185250aa2 0x250456385010af2 0x31762f985f711f2 0x6145eb802d116d) (w 0x91c07485930dea 0x2124588823f049a 0x1df41428c5d110e 0x122439987bd0f26)))) (q (q (q (w 0x123432b86550f86 0x317e3e487c50192 0x15e2630c489158d 0x318428081c115b6) (w 0x123432b87330f7a 0x1d343e487c50192 0x12243e18c5f13fa 0x17dc4a085f311f2)) (q (w 0xa3c262882c98c3 0x47c08e8a8f097a 0x1d9c47a81d90436 0x151c5058c4d0a82) (w 0x1f0439987bd0f26 0x27f43a687c90192 0x1f1424487c318be 0x17c44708c61105b))) (q (q (w 0x6140c08bd698c3 0x1ef412582470b26 0x195c3e184890e66 0x318e3e480c9091a) (w 0x15aa632c171034d 0x172c41585dd105a 0x134c5e4811d18ca 0xa341478593027e)) (q (w 0x1d346308c630576 0x1ef462f825b13fa 0x1f0c3e084890e66 0x32424686570b8e) (w 0x290a416c7c90f8a 0x294c0f885610302 0x22de05888b69487 0x7cc0b1811517ad))))) (q (q (q (q (w 0x317e2a081d904ca 0x1d9c0ec811f1135 0x2c4c4514c618a82 0x73456e8a8f048e) (w 0x1ef43e287c90392 0x32424686570e66 0x20ac2f988f9105a 0x7143a64b138bea)) (q (w 0x20b4631c7c513fa 0x2c4c3be84890f86 0x76444587669627 0x4cc62d8287097a) (w 0x5dc351858d0b3a 0x147427c856b02c6 0x1f0c3e084890a02 0x32424686570b8e))) (q (q (w 0x222e0fc87c50e9a 0x192462d81db0ecd 0x1a6c35984c50b3a 0x2a3c123888b1146) (w 0x1f1458881c915ba 0x1f0424487330f7a 0x1f2414285c70f86 0x123432b882d1626)) (q (w 0x1f122e3c74d0192 0x171e41685c7038a 0x12242e38c630ef9 0x7da2e3c82d0f86) (w 0x15244c4482d8a52 0x148c187834f07aa 0x140c4d789a70af2 0x2b742a48b849117)))) (q (q (q (w 0x140c44588a30af2 0x1ef43c982850f8a 0x17cc47c80c90e66 0x171c3e485f71282) (w 0x1e4c44587c49313 0x17cc47c80c90f7a 0x171c3e485f71282 0x15242a98b86951f)) (q (w 0x7240e685791627 0x2a3c3e28b858a06 0x23e406487330f7a 0x2a3e2e387c90be6) (w 0xf3446588c50a69 0x15241a7860908b2 0x164c32b848f1516 0x26bc29184d109a6))) (q (q (w 0x134430445358a06 0x15b42b5834b07a2 0x58c545854909da 0x1d3432b89a3091e) (w 0x6ec15981c515ba 0x1c543e285030a6a 0x9f41468291051e 0x1f244c4877d151e)) (q (w 0x253447c882b1282 0x17cc2fa85f70cd2 0x1ccc3de87930be2 0x314a462c5c70192) (w 0x222c50586870b3a 0x12243de87930af2 0x8fc28182850192 0x171c3e4824d0dea)))))) (q (q (q (q (q (w 0x1d32445c8c5110e 0x12f4324811d169e 0x17444a08523098a 0x23d444586b30d62) (w 0x3243e08489110e 0x222e2e38503118a 0x123c0ed8add0cad 0x1d9c47a8b6d1136)) (q (w 0x13c45d9811d026e 0x1d343e48b850d66 0x1f1444581bb038a 0x3243e087330f7a) (w 0x222e3be82850b8e 0x1e9c3698a4513d9 0x1d340d5836f00b2 0x131425e8649023a))) (q (q (w 0x25044d785230712 0x1aa435885d1107e 0x23d462685790d66 0x122415f82bb01d2) (w 0x222c3e480c90f82 0xdbe2e38503118a 0x2f524c4c1371765 0x474547c21f00fa)) (q (w 0x23d434d84c5097a 0x1acc27889890ece 0x2e143a686d31626 0x7140e781cd0392) (w 0x1f14281836f0376 0x1f0424487330f7a 0xdbe2e387c90192 0x282c58984d318ad)))) (q (q (q (w 0x1f2424487330f7a 0x140c064836f051e 0x2542104b4f8b8e 0x4743b3863b043e) (w 0x134c25e86490b26 0x15ac1e884c509a2 0x1ccc3de82b50ada 0x108606487c10912)) (q (w 0x262432481371821 0x1a0441584208c77 0x1ef43c985350aee 0x140c3e4825b0e66) (w 0x23d416087c5169e 0x1c5424487c10c76 0x9f4146828f0522 0x3242e3888b06de))) (q (q (w 0x10864a688e1118a 0x11a417082f913ed 0x12ec243846b08da 0x15b41c484c50826) (w 0x250441589af0a46 0x20fc21086b10d5e 0x1f145a785030f92 0x18ec47a82c101d2)) (q (w 0x1c543df84890f82 0x3242e3836f0522 0xe2462c4421918a 0x26bc2b68577170b) (w 0x108433e86990d52 0x18ec47a82c101d2 0x1f243e08489169e 0x1f1428180c9118a))))) (q (q (q (q (w 0x318458944218b8e 0x1ef42a38a0b189a 0x2d3e06484890e66 0x2a5c22d836708ed) (w 0x164c2c583150c12 0x134426984870976 0x15ac20983d1098a 0x122407482b50ada)) (q (w 0x2d3c2bb8457107e 0x140c210874d11c2 0x1f1429a86811056 0xa4438a87c904b6) (w 0xdbc13e828d051e 0x1f042e3894d1116 0x1e4c3de87330192 0x1bd407f8b8e88ef))) (q (q (w 0x1f2423b82c1049a 0x231413e82910e2a 0x2aea23bc88b06de 0x12f408e81ab0076) (w 0x1ac44a08523098a 0x1f04244883508ee 0x222c1b782910e2a 0x171c3e285030192)) (q (w 0x9e223bc4210e9a 0x18240b184591196 0x174408e834f034e 0x164c34884bd0aee) (w 0x14d426284d11626 0x1aa44d785230382 0x10843a684770cfa 0x1ef43c987c50a06)))) (q (q (q (w 0x96c3e084890e66 0xa3c14887150f92 0x222c1b7827d051a 0x4ba210c0c90b8e) (w 0x4be0d381a90012 0x1d3436980491575 0x1c543e281c5039e 0xdbc210888b0522)) (q (w 0x36006812c86df 0x32096c36f0f95 0x3644d821d0b76 0xdbe12082390b25) (w 0x12f42628adf0a45 0xa8c31d874c8843 0x3243e084891772 0x5ec60540c9825a))) (q (q (w 0x148c5058aac825b 0x211c563850118ae 0x1f2431d87c1098e 0x115c22687ba88ef) (w 0x2a2c1d2843b064e 0x253447c8b61147e 0x19f433f86510cd2 0x11c29187c71416)) (q (w 0x32423b87c30a06 0x1f2431d87c1098e 0x317c50540478f96 0xa1a21dc77d0a8e) (w 0xf4430384f902c6 0x15b426884d30a02 0x10ec2b585790af6 0x17d42f188f91056))))))) (q (q (q (q (q (q (w 0x1df415d85f10be6 0x1ccc3c989fd108e 0x2ada23bc7c90ece 0x228c29181690aa2) (w 0x25042758af70af2 0x17cc2fb866911f2 0xa144438a770be2 0x134430745358a06)) (q (w 0x10d41a5855106d6 0x269c2bc89af0a46 0x20fc47c8941147e 0x17c42f985f70cd2) (w 0x2c2a1a5c5030576 0x171e33484eb02c6 0x5b6281816d09d5 0x19cc2788b310435))) (q (q (w 0x1f0425e811d02da 0x148c26284c709a6 0xa3c38a85c70cfa 0xd2c13e828d0522) (w 0x1f0c28185350efa 0x1ccc3de879308ee 0x1f243b381a30192 0x11e02388f50f96)) (q (w 0x23e44518c5d0219 0x17dc4a081c10be6 0x11de01785d882db 0x2f5c0c2816d0efa) (w 0x4740d3816309fe 0x250462387c10842 0x1ccc3de87930bee 0x310a0b6c7c90e9a)))) (q (q (q (w 0x108408e81ab0076 0x1f2462385250f82 0x15e46298a0a8843 0x176615d824d0dea) (w 0x13e45eb819f0841 0x4044a08163181e 0x8542ec86b30d62 0x2b7c2f188350f92)) (q (w 0x108615d8235057e 0x1f1c29981d910b9 0x10843be8c4d1486 0xaec11a824d0dea) (w 0x20d44a68adf02da 0x5b63e4874d0192 0x148c210c5650af1 0xaec56385010bb3))) (q (q (w 0x5b42f8867d0d52 0x3dc5c7416d8f92 0x1df4307c7150bc7 0x9f414286918522) (w 0x5b6023816d108f 0x43c08e8c3317ad 0xeca445c653097a 0x15ac2b78527061a)) (q (w 0x47c3e0888b098a 0x13e40b181a7024e 0x1d3439987930a02 0x25042fa882b0ece) (w 0x131444548c58bee 0x231462385230f82 0x222e3a685f71282 0x30ea348c27d0d21))))) (q (q (q (q (w 0x148a445c8351116 0x30ea462c56b0ae6 0x1f2447a888b0be2 0x5b602387c302da) (w 0xe5425e80591659 0xdac26284d10f82 0x26bc2918c470692 0x17ec4a08605057e)) (q (w 0x92c35986b1021a 0x1e4c1a58579048e 0x140c06487330f7a 0xa442e3871486d7) (w 0x31341b5839584fa 0x2e94275877d02ce 0x20d4334883f147e 0x59e28187c90192))) (q (q (w 0xdae28184210695 0x2d1c5d181f10785 0xf2422c87bb1196 0x15dc22b834f0c1a) (w 0x4343be8715189a 0xa341428291051e 0x148c0e084d106d6 0x59c33e86a9135e)) (q (w 0x1ccc3de87930f92 0x140c023874d0192 0xa44307404782da 0x1a441a5416784fa) (w 0x1e4c3e488f50a6a 0x5b406487330f7a 0x16ec0974047808e 0x49c258412f8b16)))) (q (q (q (w 0x1f2a0b6c7c1098e 0x14c33a4047808e 0x16e60bf85b88843 0x15e42b583cd11dd) (w 0x23e441589750b8f 0x8d415d85f30bea 0x14cc0ec81e1045a 0x4dc3e38a0b0a62)) (q (w 0x32439987930926 0x1e9a302c7cb050a 0xb8c1c4836d15aa 0x1a465cf82ba8c1f) (w 0x183c29386870bf6 0x131c31e84b1023a 0xa1441f86050f82 0x1f244a688230192))) (q (q (w 0x76427a46058f96 0x14c429989f7074a 0x4dc3e38a0b0842 0x19d2210c0c90926) (w 0x188c08e89f501ba 0x125c26381f10962 0x32441f84210f82 0x1df43e4894d1046)) (q (w 0x3763a687c30c0a 0x10863e38a0b165d 0x131c31e860f0a4d 0x250421084930f82) (w 0x1f2447a88870bee 0x208c02380c9107e 0x13d63e58767129a 0x23e441585c70af5)))))) (q (q (q (q (q (w 0x9f415d85f30bea 0x14cc0ec81dd04ea 0x1e4c3e38a0b0a62 0x171e3e580c90e66) (w 0x17ec302c1670575 0x18f430785270d0e 0x171c24987c1098e 0x253441180c9107e)) (q (w 0x23d43e587c902fa 0x1d9c02384f50efa 0x1f0c023874d01ba 0x1e9c1c682d281bb) (w 0x23bc430862b0a4e 0x10cc1e687bb076a 0x15e42bd850908ae 0x17cc2fb88f91282))) (q (q (w 0xe9439987bd0f26 0x8d4126885e85a7 0x78416982bb09eb 0x14c4299806d03b2) (w 0x253406487c71416 0x1f2c142883f0f92 0x15a41e8857a8b8f 0xc1c1b683b305e6)) (q (w 0x250462385270a12 0x17d42fb88f91056 0x1ccc3de87930be6 0x1a44179c7c9098e) (w 0x12c4007811d0242 0x124c3e084c70c7a 0x208c06482850b8e 0xc1e41f87c90f96)))) (q (q (q (w 0xdb621983cd1339 0x25d414685d303cd 0x1344284850b06da 0x1b4293852514f6) (w 0x17d441585f311f2 0x181a0f3c5f71282 0xf2c18682470496 0xf362b4856b0a46)) (q (w 0x146c2bb834f06d9 0x25040f383cd09a2 0x17d42fb88f91056 0x1f220f3c06d0be6) (w 0x7640f382bb09ea 0x1f1c50585310a66 0x32439987bd0f26 0x1df40b387c9042a))) (q (q (w 0x8d415d41e78f96 0x474090857105e6 0x131c31e84b1001e 0x59c0f384930f82) (w 0x20fc3e483070efa 0x1f2c4a688230192 0x59c16982ba8243 0x14cc3be806d03ba)) (q (w 0x1f1c50584210a62 0x59e3e487cb0192 0x23d40b3849302d9 0x208c064883f0f92) (w 0x11c0908767129a 0x242206ec7c301ba 0x4860f882bf04fa 0x14d41a583950ef9))))) (q (q (q (q (w 0x32439987bd0f26 0x2d120b3c7c90a06 0x2e9462a416d8112 0x93437a816d0e9a) (w 0x1f240b3823511ea 0x125424c86690192 0x1f2c02380dd09c2 0x117c45b871481bb)) (q (w 0x149c186856882cf 0x164c0b388ef0c12 0x25d42bc83530a16 0x1e4c24987c71416) (w 0x59e3e587330f7a 0x15d418283431525 0x18dc4b5848708ae 0x1ccc3df87bd0f26))) (q (q (w 0xf4441c416d8f92 0xe342ba83b30c0e 0x148c1c4816d0f4e 0x59c3e084c70a4e) (w 0x2c4412682470dea 0x1ef43c987c9047e 0x1a6433e80470e66 0x212407482850d52)) (q (w 0x1f2c06e85f1110e 0x3a415a816682db 0x93437a824b048e 0xa446244167842a) (w 0x1f2c0b382bf04fa 0x11c3e4860511ea 0x1aa434c867d0be2 0x5b43be87cb01ba)))) (q (q (q (w 0xdc443c41678f86 0xaec11a88f5049a 0x11c2f884970f92 0xad446241e781ba) (w 0x1f24263869903ce 0x79e3e080dd0cfa 0x79c160812111e9 0x5b43be8167092e)) (q (w 0x3742f880470f96 0x211c1b540478f86 0x1e4c3e585030a46 0x1aa433e80c90f7a) (w 0x11e02387c901ba 0x216a06ec17d0c01 0x10845ae894d0a3a 0x1f2c064876711ea))) (q (q (w 0x4863e48a0b0f8e 0x1f2c3e48adf0d35 0x1f0426381679896 0x6ec50581210c76) (w 0x73c36981c50e9a 0x1f2c14287c9008e 0x79e02480e282db 0x32169c0e9014e)) (q (w 0x154c2a0858b03b2 0x20ac2ee856b0a8e 0x9a42808a72801b 0xaf421d82d30af2) (w 0x342fa85e70d5e 0xa143a687330f7a 0x1d9c25687cb0efa 0x7642ee889a801b))))))))) (q (q (q (q (q (q (q (q (w 0x151c21d85410bce 0x1d9c3e5877d050a 0x1acc2788a8e85e7 0x12f408e82f30af2) (w 0x23d400684c50a3a 0x7340e4863b0ece 0x73c36981c50e9a 0x1f2c14287c9008e)) (q (w 0x12c2006c77d02da 0x214c183c63d1786 0x17142dd8c370bd2 0x15042d8858b03b2) (w 0xc3626385470aa6 0x59a183c4c7060d 0x1ccc3de8215061a 0x7340e481bb0192))) (q (q (w 0x73c36981c50e9a 0x5b43e58285008e 0x59e3e484c70f86 0x9a2179cbab05e5) (w 0x16740b182bd05a6 0x140435184f90bf6 0x23d4179869b0ad6 0x343e084c702ce)) (q (w 0x7143a681bb02da 0x1f0c02381cf0da6 0x1f2c3be82850f92 0x59e02481b6801b) (w 0x1a44a4416d826e 0x198c2ce8aeb03d2 0x162c2e285bb060e 0x1b4c3a681bb0b62)))) (q (q (q (w 0x7343e48285039e 0x32402381c9038a 0x9a20f4c7bd0e66 0x12c4169811d0366) (w 0x17ec2ce8823057a 0x154c2b586a30d32 0x1d340dd80c903d2 0x11c0e786d3038a)) (q (w 0x312c3e484c7050a 0x5b43e084970a52 0x7143a681bb042a 0x1f2402381cf0da6) (w 0x5b600687cb0efa 0x15d4304834f0a41 0x15441848add0766 0x18f42b5856f0aa6))) (q (q (w 0x214c2fd88f91056 0x160c52388d31282 0x131c14281cd1862 0xc241d985208367) (w 0x250431e89870c1e 0x17d42fb88231056 0x32439987930be2 0x29043d341e9898e)) (q (w 0x18f425882e7023a 0x2522179c4c70192 0xecc17986630b3a 0x154c2d885c50376) (w 0x7a415e82d30392 0x1f240d98285039a 0x1e4c3de87330192 0x7143a681cf0da6))))) (q (q (q (q (w 0x4740b342d3808e 0x59e26380c90962 0x15f42908b85130d 0x208c47c867d0d32) (w 0x3a416981670cb6 0x7340dd81e9057a 0x73c36981c50e9a 0x1f040d984c7050a)) (q (w 0x343e181210926 0x1f2c3be816d11ea 0x1ccc06480470f92 0x59a0d9c7930f7a) (w 0x6cc2b586991046 0x48424987c1098e 0x1df4006816d11ea 0x1b4c0e2874d0376))) (q (q (w 0x1f243e18047039e 0x7143a681bb01ba 0x1f0c02381cf0da6 0x3760bf81b4801b) (w 0x259c27541219302 0x6ec0648c311322 0x73c36981c50e9a 0x59e0068503008e)) (q (w 0x58c0ea80a71425 0xa140b38049036a 0x1d340dd80c90a06 0x11c0e786d3038a) (w 0x24ea006c7cb001a 0x7143a681bb0092 0x1df402381cf0da6 0x1140ba400d801a)))) (q (q (q (w 0x59e4c884ea808f 0x1f120b6c0b113d9 0x13d45dc400d801a 0x2f43114175801a) (w 0x2ee414f877d03e2 0x6ce00682a30e9a 0x2ee40eac1370d6d 0x7a600682a30e9a)) (q (w 0x6cc0f4849713f9 0xa8c3a6829f0efa 0x5ec54441b3801a 0x15c404481e99392) (w 0x314424a813713ea 0x1d345dc829f0efa 0x2172169c00d0546 0x5d450442f3813a))) (q (q (w 0x18ec45e87c103b2 0x140c3e384991416 0x1f0c3e287c905a6 0xa8c5dc874d0366) (w 0x2eda064c00d0192 0x13c0dc4175835e 0x27220d9c131035f 0x2cc35642d3813a)) (q (w 0x1df41488715060f 0x32413e800d053e 0x360068c4f0f96 0x32628181671861) (w 0x39a0b3c0a7122d 0x73c2154309814e 0x15141ee83c0861b 0x15f427284428697)))))) (q (q (q (q (q (w 0xdc608e889a86d7 0x209a1cac4931605 0xf3c2ae43cd853e 0xf3614183cc8843) (w 0x179221dc29f1331 0x71435044f583ca 0x15760e288868a6b 0x16c614f816b0bc1)) (q (w 0x14da2ddc5c10919 0x1a5424685330842 0x10862c585930b82 0x434246854d0a65) (w 0x5940d345c58caa 0x174e03e8a7c8b8f 0x196411745e1814e 0x260401689dc8bcf))) (q (q (w 0x66c27d45e989fe 0x1a457646018326 0x1a614f826904ca 0x156a302c15f1151) (w 0xf4e2b5856f07a6 0x156e39185490e4d 0x260a307c23f0e19 0x2dc60046378386)) (q (w 0x1cce17184c08d23 0x1a9e13b86a704f5 0x10023ddc3a5187d 0xb023dfc2c50592) (w 0xa4438941cb8396 0x211e17589788f8b 0x216e41f85f11295 0x1bb242ec1d10369)))) (q (q (q (w 0x1cca428c84310a2 0xa8c3754733823a 0x2186124810c90bf 0x23c243cc1c5104d) (w 0xfc2ed488b824e 0x8fc36548a98386 0xd1427d48b78dc6 0x1c84148880a917b)) (q (w 0x1e54507879c91e3 0x173c12748f58592 0x7642f245cf824e 0x7de09a81f69277) (w 0xb0408e82350461 0x1ec05149498356 0x252e0b18c0680f7 0x259e15e887f11e1))) (q (q (w 0x94612881ef17c1 0x2b62349c30f0d25 0x23bc2934999838a 0x142d380ae933b) (w 0x169e0938bc4800b 0x27763d885030f65 0x1eda307c60f0e49 0x2f6a4f6c765047e)) (q (w 0x246a3b5c76b047e 0xeb429b491b8546 0x1e544264a0983ca 0x4ea505c7cd0e6a) (w 0x122c1fc4a4182a6 0x67427c43f985d6 0x29ee056858e94e7 0x46a544c1530149))))) (q (q (q (q (w 0x2fec3c641938326 0x2f22547c7850f12 0x223c3d84a978272 0x5ac3ff4aad8ef6) (w 0x2241184ab78f12 0x2bb65b1878895d7 0x1fda585c7e70235 0x1f3c08d4b2d85d6)) (q (w 0x2d1e36c811a965f 0x2d3e46681971581 0x2d763d4803f0da9 0x1b545ae81c70355) (w 0x27743dc4b5d8faa 0x2e161118bc896c7 0x2e7e3dc89dd0af9 0x33406983e700f1))) (q (q (w 0x3362498a4280f3 0x290e4058a2b100d 0x2e963c7816b1009 0x2ebc1f2834111a1) (w 0x2dbc5598b2110ca 0x7da5d5c4ad05fa 0x140c15241f78222 0x1b7c37086e50d9a)) (q (w 0x129c25d42a58dba 0x290e52188088977 0x103a5d7c94709f5 0x60427f4bb785fa) (w 0x2f0e17e881c9773 0x149232ccb850cb1 0x21ac215499d933a 0x140c5ce486b838e)))) (q (q (q (w 0x1b9436e86df170b 0x267e281899e978b 0x1fe43fa854916f9 0x46a5bec7f70ffa) (w 0xd0454a4bd78e36 0x2f6e4d387d4952b 0x2d3a47dc0b111f5 0x12a444c811b005e)) (q (w 0x7bc09a8ac71302 0x124c047822f0462 0x2f86021833c969f 0x39258bc043162d) (w 0x1962603c043011e 0x23c53846598926 0x1b8c01f87b69817 0x30a661486e09823))) (q (q (w 0x2f7a0cfc19f06c5 0x7440234363811e 0x74614f8266808f 0x992133c29f04d1) (w 0xa7c4474265853e 0x93e23a824e84d3 0x5b2447c4731711 0x7b4558416d81ea)) (q (w 0x135e24f84d69563 0x143a5c4c10717f1 0x42c589450f8942 0x2f7e14f82ba9627) (w 0x18da1b6c2c906d9 0xaa444546378546 0x266615489989117 0x25f2135c29f04d5))))))) (q (q (q (q (q (q (w 0xa8456c497d8552 0x1d6084807495b3 0x14ba531c29f14c5 0xa7c60e452f853e) (w 0x21fe151887e97f3 0x2c4a5d0c4731741 0xa1453b4b138946 0x11c62388b2294ef)) (q (w 0x2dda2e7c2a90b9d 0x3645c64b238056 0x65e0cb811a81b3 0x3076366838f0ef5) (w 0x1df2619c1d904e5 0x2ac393477d975a 0x1dfc22e870e9877 0x21045158bcc9887))) (q (q (w 0x10c5cd8666988f 0xbac3e84667942a 0x93a624c3ff164a 0x30443db824f871e) (w 0x1e4a608c6e30ff6 0x106c37f47bf8f7e 0x15245ec47c38f86 0x106c3804c4b979a)) (q (w 0x21046238bd8989b 0x1f0420d86fc988f 0x1ff41448b7c989f 0x31460c6856a96fb) (w 0x290a629c05316f5 0xe4c3064a43988e 0x50c0ff8b88988f 0x12c427585790ad6)))) (q (q (q (w 0x208c33488f91056 0x148c33e867f0d02 0x131c281848b0a92 0x1d7c3aa875b0eae) (w 0x19fe3ac87510eba 0x30aa5c4c04f1719 0x2c2c5f6856b098e 0x1e145be871c9617)) (q (w 0x4060b5810096fb 0x2a32623c391188d 0x31561df89b9138a 0x2eaa0c6c6070319) (w 0x2d5e5598b5702aa 0xb825d5c0b101c1 0x11743d44af995f2 0xb961728a9a98af))) (q (q (w 0x2c3a039c0730409 0x37254dc343175e 0x2ac42b04baf808a 0x316e0f88a5f092a) (w 0x215e0f8885713e9 0x251a62ec0bd18b5 0x6d427d83830336 0x66e0bf834300a6)) (q (w 0x2f3a62fc2a30eb1 0x1e743034c618166 0x2b6c3044c638e76 0x30166028b9c98cb) (w 0x207a633c0491499 0x9f42ed481f9046 0x9ec13b85db82c6 0x17262e482be98d3))))) (q (q (q (q (w 0xf4a635c52916bd 0x18040eb4c2d985a 0x31b619f85868c03 0x1ed2637c0f3179d) (w 0xa8c42d4c7185d6 0xb5c1ec8aa890b7 0x42c29b4aa9878a 0xc455c41098212)) (q (w 0xffc63887f89573 0x2aa44d54c71964a 0x72e12581ca9553 0x4860bf8c0f0241) (w 0x303e2e6803116ed 0x161a639c34516ed 0x173263ac02f004e 0x7425c9cc0f1726))) (q (q (w 0x17e42f582bd10c6 0x218e2c088ae8bd7 0x218a457c0f701c9 0x2fa42b74c0f9256) (w 0x17d4411882b095e 0x20c41c883930be2 0x160426381cf10e2 0x440064be9849a)) (q (w 0x1f4423987ae98ef 0x1f5423987b298f3 0x31f623986d498f7 0x2de6199847316f1) (w 0x2eee2c08bbb0e1d 0x22aa63fc0bf14e9 0x131c4ee824d0836 0x1edc3d787b90de6)))) (q (q (q (w 0x280c0e2800d08ea 0xc0c3db4c81940a 0x11d43d786f31907 0x3a4643c00d190b) (w 0x73c0448c811206 0x281405f8a151402 0x5ec13d4c89885a 0x3ec05f8bce9917)) (q (w 0x2442640c42d1902 0x32066448c81017e 0x31b6640805118d9 0x3c423a8c830f5d) (w 0x28044af800d039e 0xd1405f8a1508a6 0x230c4c24c838112 0x1ee438985011092))) (q (q (w 0x14f423a84fd0ef6 0x205c4f18457001a 0x297c07480f70052 0x39c488845508a6) (w 0xd1405f8a1501c2 0x32046368a051906 0x113423289cc9903 0x26aa641c3bf0682)) (q (w 0xefc6418c89811e 0x2eec49589529907 0x26e44e28a6c9777 0xefc49c8c83092a) (w 0x10144e64a6d9902 0x231415d44058846 0x208c2fd867d0d32 0x9344384c818cc6)))))) (q (q (q (q (q (w 0x23c63b4c83898e 0x16046414c8d94da 0x236c1dd89a89907 0x291444c49a9872e) (w 0x12145368c7700a2 0x323e646805101ca 0x32344e3848314dd 0x303c60e8c82938f)) (q (w 0xb407489f1144a 0x2dfc44b80a70162 0x27ac63d889901ca 0xecc21587b894df) (w 0x20642b58b9d178a 0x208c41589411036 0x4fc2f885f50bee 0xa6412681a10582))) (q (q (w 0x3a407d80f713e2 0x9c0e989a101c2 0x131c5378043009e 0x14544f581d903de) (w 0xb5418285e718ba 0x16044e3840f0602 0x31dc63d8c7913ca 0x6865368c8f191a)) (q (w 0x74e4c0897f1131 0x6865368c770342 0x6cc0da802f0c01 0x13c5ea891102fe) (w 0x68424a853d13c6 0x323c6468c771356 0x1aa462841a194da 0x19b4334882b0cfa)))) (q (q (q (w 0x131c34e8a3f083a 0x2dda0d9c48b0a06 0x2b0c22a42998186 0xb8c1d28a908a2b) (w 0x20ac31e8b610ad2 0x1aa43578823129a 0x1132300c4c70916 0x2a2a226c3b913ae)) (q (w 0x2fac3f789c78c02 0x1f9c3f587e30fe6 0x18042bb49d78fbe 0x140c3f58beb0fde) (w 0x15244e346018fe6 0x16041268bba938f 0x1a7434f884a94db 0x1fac3f18beb0916))) (q (q (w 0x2fac28182aa8d3b 0xaae26387e30fe6 0x1a7e281895916c1 0x1eda425c4750de5) (w 0x29be3e4895988ea 0x39c545c02b08a5 0x2b0e0478a91817e 0x2d86636808f18fd)) (q (w 0x22407481cf190d 0x280450280e701c6 0x2d865b080bf142a 0x2d845bbc02b0a29) (w 0x2f4a5b0c1a1017e 0x2e4c104810f1392 0x3dc5c18b5f13c6 0x23c05f80e101f6))))) (q (q (q (q (w 0x31dc4e4c1a116c2 0x2d7c24289bc96c3 0x22645c680e5005e 0x6845b0808f00a2) (w 0x12cc57a898696bf 0x20ac2f88823098e 0x23c5544af58bea 0x27245af89f716c3)) (q (w 0x93429d41a18342 0x25ee05f897a8a77 0x18ba4e4c29111c5 0x1edc37987130a92) (w 0x3423a87b50f72 0x160407480fb01ee 0x3420d89588c5f 0x3ec006884b0c5e))) (q (q (w 0x1dec239877e8c5f 0x1f6c23987b89097 0x1dec22e898492b3 0x2c824c2c7a90e26) (w 0x10b463b44bb8976 0x9344ee8a769643 0x11d43db877b0f72 0x123c5794b5f801a)) (q (w 0x311c2fe86550c22 0x25045cf89af08c2 0x13442a8866911f2 0x238c2f885f30bee) (w 0x73c4188b271156 0x2804126841b0522 0x3dc07e86f30e26 0x10c42c080e901f6)))) (q (q (q (w 0x1e443d58a0513ee 0x11d43dc89dd13fe 0x17f605f8676891f 0x2fc57f461193ee) (w 0x12b4308848f1157 0x31a2579c9f70342 0x14544668b5f03e2 0xac014895f01d6)) (q (w 0x280450189a10076 0x285448189d5179e 0x11a423f8713017e 0x11d43db8af308ae) (w 0x2c844fb81a1001a 0x3ac49081a081d7 0x100c24c886495e7 0x11fc56180ea95ff))) (q (q (w 0x3ac04780bf01c2 0x11cc1c786d49643 0x1d2c239874e964f 0x2eee63e86d096bf) (w 0x1dfa4c2c9dd1309 0x11cc1c787d31686 0x193c3894985930a 0x6ac5ae8c29007e)) (q (w 0x12f408e83c512e2 0x25642c084990c76 0x23c241840d01ee 0x17c441a81cf0342) (w 0x17d4415856b098a 0x31ec07e8bbb1062 0x3ec4f8824d01d2 0x2c8407589eb16f2)))))))) (q (q (q (q (q (q (w 0x67414e464f95e6 0x9ec13c84fb03da 0x2e340c080bd0056 0x1ad451481d296bb) (w 0x120c207864f16ba 0x302c075808f01ee 0x2f448541d381d6 0x31ea327cb8d03e2)) (q (w 0x181432c490b930a 0x242a32cc493169e 0x2eec12688311186 0x3dc07d80fd13e2) (w 0x193c32c8c0b01d2 0x6844f5895903a6 0x2bcc5908c7b01d6 0x1c4c239871681d7))) (q (q (w 0x236c4e28aa683a7 0x3aa32cc4ad16de 0x230e0478a71090a 0x230c07584850c21) (w 0x2fc5bb80e28c23 0x3ac4fb861108fa 0x18140fb46119186 0x11ec43986108c0b)) (q (w 0x18464618c7701d6 0x230e0478b6f1351 0x27dc047848514e1 0x32485cb2101d6) (w 0x3ac256890b1186 0x68459080110c22 0x6862c08b1c81d7 0x15e2308c11d097d)))) (q (q (q (w 0x2e42461c58112a2 0x15b44dc8699074a 0x1a2a485c413138a 0x17c4206894d074a) (w 0x3a40d082bd00fa 0x794142890b090e 0x68611f85490b02 0xaae3ef82ab0fcd)) (q (w 0x242e11f81271671 0xb824a8c3410531 0x246a4c2c4270fde 0x1c943ae8291185e) (w 0x1902553c0eb1022 0x2bce4ed89cd1396 0x49c0e28c810961 0x2c7611f84c70b02))) (q (q (w 0x1b2c3b0838f1685 0x1dc43bb87650ede 0x2fd447888e29643 0x2d3e07b80e90b02) (w 0x27225aec5231011 0x27262c0895916f2 0x15f40c2845d1415 0x315a28bc5010a2e)) (q (w 0x2dde292857d164e 0x154c5bb850318c5 0x2eec0e782910aa2 0xa445c7878e9723) (w 0x2b2a5e2c27d1256 0x2c6c2fb838f039e 0x160447182bd0666 0x2f4e07786c29597))))) (q (q (q (q (w 0x100c1c784bb0555 0x28dc3f387ad0db2 0x1264209897b138a 0x25ec4c24c0f97c2) (w 0xefc51b4c1d8846 0x2722607cc1d181e 0x5b40e94c1d81da 0x74c0588ae09853)) (q (w 0x134c2688b9115c3 0x20ac4a0856f0ada 0x17cc2fa85f711f2 0x108c2098bbb16a6) (w 0x256421489f10906 0x2e464f289c518f6 0x145c58b803506c9 0x20ac2b784d309a2))) (q (q (w 0x154c2f985f511f2 0x3b447182bd0aa2 0x27c420985810522 0x27141a389590852) (w 0x120c5c88c7b13ca 0x303c4f58b911852 0x3ac02b84831086 0x12a456345178852)) (q (w 0x25ec4e28b91894a 0x100c4194c0f8a2e 0x108c20989c91532 0x10a44f8824313ca) (w 0x31e44f580eb13de 0x20ac2b78987098a 0x16040768a390bea 0x10a44f882430826)))) (q (q (q (w 0x25644f580eb13de 0x27142418c7b15c2 0x10a428b8c0f13ca 0x11cc3e945178846) (w 0x31ec4ee8503130f 0x145e23c851695c3 0x15a4c3c9870f61 0x2b2a607c0eb047e)) (q (w 0x160414888e3133e 0x2f02628c0fd01d2 0x15b42a585250a9a 0x20ac4a084d309a2) (w 0xe3c2fa85f710e2 0x1b943dc81cf16a6 0x20143a187a50fe2 0x16045a78c51101e))) (q (q (w 0x1e222a5c0fd01d2 0x2db405f81d91916 0x22a40a287591136 0x2bbc24584e309aa) (w 0x175430686270cca 0x25d42b588c306a6 0x1f943ff86df17ea 0xfac40387b30f3e)) (q (w 0x2bbc40041458862 0x17043138503091a 0x158c26385d51186 0x2fcc2904353893e) (w 0x13562b5899f0a92 0x14241a9c79d06a5 0x13542b188c30a06 0x23e44158941028a)))))) (q (q (q (q (q (w 0x17d42fb88e1129a 0x28e414885f10be6 0x51621883eb0b02 0x183408681dd1135) (w 0x12f42828507023a 0x13145e684d30a4a 0x17dc43888e11282 0x73c5a9838f0be2)) (q (w 0x1fc440586e50f72 0x203c40287430f4a 0x152c20e841f028a 0x126407e80e90b02) (w 0xa442a488c2828b 0x1c1c38087030a06 0x3ec07481450dfe 0x138e1c78096828b))) (q (q (w 0x1b9c38f81cf16a6 0x1c8439387130d8a 0x189e06b84508bab 0x17540a283bf1436) (w 0x15c07b80fb01fa 0x145c60780eb090e 0x112622480e0828b 0x3b437d808b104a)) (q (w 0xa445f5895301d2 0x12ac3f9871b17fe 0x119423482e1094a 0x16040a2845708ce) (w 0x26da0a2c517181e 0x3ec051848707ce 0x3ac11a88510116 0x73c27143e78fde)))) (q (q (q (w 0x202439286e31472 0x121c07480f701fa 0x20441f389cf0b02 0x5143db87ef1006) (w 0x256c22841458a2e 0x6843c480c10672 0x2c6a1f3c7e7100e 0x230c2b18333061a)) (q (w 0x138e07e80e91596 0x2b1a313c6270819 0x14044bd82e1094a 0x28e42fb894109c6) (w 0x3a460785810522 0xf9c24386270772 0x145c0a280eb00ae 0xce4060870e87cf))) (q (q (w 0x1c6c39182e10342 0x3dc075805707ce 0x51424386270772 0x25a43c741a18a2e) (w 0xb8419c80a70182 0x6843f9880f0e4e 0x3a40758057181e 0x121c31383b901ee)) (q (w 0x189c1df8517028a 0xb820d0c517090e 0x68423384651722 0x25ec1704145828a) (w 0x121c31383b90343 0x5143f789cf0fde 0x77403941458a2e 0x1e5439a87d70c0e))))) (q (q (q (q (w 0x107420f845d09a6 0x2de44e4857b0ad6 0x20ac2f988f90522 0x8fc2c08a390bea) (w 0xee64ac80eb13de 0x31e21d4c4930751 0x534267811d15d2 0x4fc009849109be)) (q (w 0x107c62386070caa 0x1cc4477856f0d72 0x3ac4f7823f0f22 0x140c250882b039e) (w 0x15442948ae118f6 0x23ba1f3c9eb0aa6 0x11cc18687950e6a 0x27ac2a8855307ce))) (q (q (w 0x1aec63c43e798f6 0xee41f3856b098e 0x25045bb850115c2 0x17dc41188f91056) (w 0x73c2f885f30bea 0x27c45dd82911472 0x3ec07e8c7b03a6 0x160424380e901ee)) (q (w 0x27ac07589ef047e 0xee60a2851712b2 0x2eec108808b18cd 0x3b407781c513e2) (w 0x1acc2fd8a390576 0xf9e2c08291134e 0x7140458c6716bd 0x3bc15d89f11776)))) (q (q (q (w 0x1acc4a985fb01da 0x31ec1f389a716f2 0x27bc11f8581130e 0xa4422b89eb01d6) (w 0x25641dc872b03a6 0x1a5a233c14513ca 0x2c74170821106c2 0x2a3463c83bb1396)) (q (w 0x2bcc63d84890926 0x25644f580eb13de 0x5144f283b90a2e 0x26d4070446788ce) (w 0x27c4267c08b104a 0x2de44a980e901da 0x1cac0e9829108ce 0x8fc4ac83b908ae))) (w 0x5144f789e513d6 0x51607585810a2e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,19949415999091713996111878),(6,1753174),(8,14630510679),(10,981834202763419673),(25,1067464173972308110),(30,95663820357678),(35,11745468561),(38,896331460222980056011221336171),(43,1490998),(52,52174511276858908223245567086349860904),(55,703177750965524787600633831443),(57,1032477053826637493076628840473),(58,247607957310063223078939590662),(59,112163609231406),(60,56826155070416369027842188),(61,534854176828936409132123234454),(75,11843372707404541722672),(78,12416393279),(84,129207784546474),(100,37783101309056862575353898),(102,1094503917570973879),(103,66498742218954119836795020),(104,37783211930970660580843549),(106,783675269268750361),(108,968376736504094875),(110,129204428857486),(117,1499231),(128,1072111691360831840131811246127),(132,203417369329699),(134,14905419600110310195234),(144,15772434607),(149,10846928735012546469894),(150,102816284008621),(151,3367551376800435427685103380448792050972033058),(158,1035927981598785678),(162,968388282920009823),(166,127243279689435022388150280),(179,113811198754843),(182,1286289),(183,1342130966160048171),(184,1342130966965354539),(185,842269349196808334),(186,842269349062697110),(198,2329668603827925542803029412029136331589442111276283396130),(201,1026919682966642856),(203,1067478468093370536),(205,15772278959),(207,1941645),(208,1026941676018106568),(215,11745444006),(216,833262149740863630),(217,1393961290849892376354790209204789168790847513),(224,13577348635934796931113),(229,11806461176816637050897),(232,1414163272303001626),(233,981897978934190108),(234,129208119910575),(241,93694038682141518159069203),(243,96218006110353),(244,1022419932166873240),(245,2312442300355490579888528234397714),(250,133053592027315),(251,8929264565456276480169),(258,126034796609696959604080660),(260,103915862720668),(261,8966135553749580988598),(264,133604085973038),(277,828762946816860199),(295,100949475365900790123339790),(296,1094492919233421465),(298,14429921343),(303,120960977674453),(306,1414163272303001642),(307,1414163272302936090),(308,11142315338119512449038),(309,423370803921633306),(311,227808473316528056540720521230),(323,11585118260682304167978),(332,1089991520709853371),(333,34760565381074805980643366),(338,896341737088615979290546528272),(339,12618090910408166268998),(341,73148646198865377637367888),(343,73450914479689449346547758),(361,12416557119),(370,8486331036855090684078),(372,1058466323251216591),(375,100949106390483070995275783),(377,100617260572735),(378,111838699131638170830815314),(385,299615645461923308780518637593),(387,103366643802269),(388,10067492891),(390,1657386792259280913),(397,36574175471425635465281592),(398,1094495120404390089),(400,1094503917571219657),(404,1089992070801309908),(405,1089990971021205705),(407,1486237360290627659),(408,6775141880085588885621298107613254),(409,1089984367642452046),(410,100616052613262),(412,129207314784410),(413,1094495670428688589),(414,14698152078),(421,1094498968896454834),(425,1246997098132935810436471631060156605172000196742339624050788441456672),(433,118209782366271),(437,63145347823023719496319548222385512474),(438,247616723276773655335487995922),(439,123617129618052973334986786),(440,1396207701826396210),(445,14429659278),(448,126458401571015),(458,1094503917571088550),(460,27808651550416138681237526),(468,1099011915513651251),(473,2535600817311215543840439949131810),(474,12470404365078758055954),(475,12470512451469814947858),(486,423370803787333661),(489,931043344219167655751412285492),(494,133605831123122),(496,8966144560948835467414),(497,1094503917571219669),(498,8929264583050610270409),(499,2709837303572606828348494976642769476479549469),(500,15975443351874511831069),(502,309521584070567438007828676663),(503,104575551798932480008347677),(508,284758551601733291994249576486),(514,8966135553199959629975),(520,1089990971021115542),(528,4125806661722910743014263376384913609589063714),(530,1026940026482163865),(533,13577312602188029493265),(534,1794255),(540,4594389093098609053895618868417870948171481122),(541,11585073225236054728730),(542,8966176092744169619654),(548,995415928333402262),(549,134706080940236),(550,66499000725604620700360911),(561,1026924631440031901),(568,34760233285634986286137366),(571,1058470170870636714),(582,194620672491619),(583,579420623517691055749278195799),(584,194621209395299),(586,15705358563),(587,16242229475),(588,16242262243),(605,127008761389254),(609,1040455773099507878),(614,10335928353),(615,8929219545954757378201),(618,511845829245820097466151720729152194412600),(619,297137347494716228791800496162),(620,7302553858654636807934968194465862),(622,128108541313191),(623,15638003880),(625,500935857433068944751533246073924888264760),(632,3547447),(634,4243174508307478405146),(646,10738704526),(647,277331515939597768003812868140),(648,2515288693821595256373964144181282),(649,133602676686911),(650,1089991520709853338),(652,15906472108),(663,7708172398800109287982643586490397),(666,4612194976866287083552),(668,12765845008632473411666),(669,37783396492986990253547545),(677,40213893466420919560575485497584099353),(679,968376735967215679),(684,13724918087124272185396),(685,1089956879851757596),(686,11806479219253901197359),(687,128107870232736),(688,133605830852786),(691,2434178864865948503441732438204450),(696,1094477526137757862),(698,4237577169922119083631047376055497164075794466),(703,3468267134875634810894),(705,28991799358),(706,1751936541212688390),(707,1035945575932575886),(708,1769950939722170374),(709,14315123789751604543522),(710,963869287847886934),(711,1823994135250616326),(712,1842008533760098310),(713,15089887040847405711394),(714,128649974456375),(715,846817485871673477529476980806),(716,11806479223652149010464),(717,23287545918),(718,3547451),(719,40213812257534392876033887065721798678),(720,129207314784443),(721,102815075901590),(722,3547417),(723,108202698242195238399959087),(724,3350811),(725,3514653),(726,3547421),(727,14499591230488700059682),(728,3948026603128125538351),(729,14794739135668052885538),(730,14499591248083033849922),(731,1765463286772056142),(732,129206509232294),(733,213862125977699),(735,118209178165311),(736,3187043),(737,3186987),(738,549957784193497929607120731413282958934050),(739,91276187042908412123127846),(740,18740564029514220810059808),(742,120409141239978),(743,2089320948200596116642836349575182),(744,3547439),(745,10335035415),(746,579418203821336899367240925212),(747,3219795),(748,7708226811039945284971416212938800),(749,6973639401789924311054),(750,3449143),(752,2214813719),(753,12617998493),(754,423371354281492506),(755,1094498966547349654),(756,8670996659618042208458),(757,1059731987518835362877464117274),(758,3468402267056396288026),(759,16443482301),(765,3547457),(766,14765744288),(767,102816619430041),(768,73148461663806873517482076),(769,3318091),(770,8929264587446643253417),(771,2535581007851665260734022372622370),(772,15052993570294320398402),(773,1058470170803388525),(774,14942313105852063088706),(775,100066027577372),(776,1044962122311188519),(777,133056746512539),(779,95668316520464),(782,28413151371725998391779357),(783,3514703),(785,1058448728716075162),(786,118211460325577),(787,8117553799512282775713),(788,13577366650333038239821),(791,1089988771393577055),(793,120960776274073),(795,11806461172968749006865),(797,127008761110703),(798,13208413754460270772294),(799,3416411),(800,129207784677578),(802,3514715),(804,1044962122311065775),(805,122408203798455938494070850),(806,262473513392659557448776220706),(807,133605092712631),(808,309521584107542002496432750654),(809,8560329705972183711912),(812,8966158069548292104396),(814,11806195462790361382941),(815,114859759342597480827494432),(819,1026937274011623560),(820,3383659),(821,3416427),(823,264948790558054204299589271594),(826,1058448728514674830),(827,120960977207450),(829,1026938926232289433),(831,73148646198835136839417902),(833,1058470171944542412),(834,12416573609),(836,37783101309053563100954672),(837,13651153631026661179442),(838,3449203),(840,8412557571358597644445),(841,2434178864865653283477311055216692),(843,129758144315567),(845,37783396497499936803749944),(846,40213893523380369419058556848378273880),(847,2535588437306359771240771785211984),(848,563001634427633696),(850,563001634427650090),(851,842272098311438490),(853,120960977551547),(854,103366643802266),(858,1089973376687325334),(859,15772016806),(860,37783101295544413486030865),(861,133606502392039),(862,1040450275608510671),(863,32342381650910976496230442),(864,37783101309054662612598832),(916,14315123789751940145186),(917,125359158263965),(921,127558851551271),(949,819754099772031033),(958,963872585039945786),(989,1099011912292032595),(991,1540348726613663766),(993,8634040080387332194393),(994,927827293534535741),(1033,1094495120471548102),(1034,13429788191944845393964),(1035,95667176218673),(1036,196819561537603),(1037,196819561537571),(1038,8412692695292820635790),(1039,1860096054491144290),(1040,827009236169686802115452338255),(1041,3383655),(1042,118761685926041),(1043,423372453860212768),(1044,102816283074587),(1045,3449209),(1046,6863017558368784269427),(1047,3088753),(1048,11806425166162566578193),(1049,1094503917638443206),(1050,3383599),(1051,12215238719),(1052,13872496542763753201752),(1053,28723363902),(1054,27716730939),(1055,27716730942),(1056,4464580491881910616120),(1057,10201014327),(1058,11806479191216354689056),(1059,108202661326189092844003375),(1060,1441220604195110944),(1061,981897980947456058),(1062,2028448957264014187371642338213922),(1063,4464634535077439062072),(1064,12215058489),(1065,3481959),(1066,34760011924705551143452694),(1067,8966153550553756844182),(1068,36574286196931022201487422),(1069,423369154452783121),(1070,788225053955334286),(1071,95667712679960),(1072,122105197386626057571155993),(1073,28714202090876157072506906),(1074,1040456873416392902),(1075,1094495670428688586),(1076,3023183),(1077,34155991750262405615443985),(1078,36574175471425634928410672),(1079,1360113478899384334),(1080,34155991687202664580775968),(1081,14765744335),(1082,91277699689437103546294314),(1083,103366643630123),(1084,4169387533112218869792),(1085,1089970077414260850),(1086,1094478076094898346),(1087,1441214006924009504),(1088,3468267139824309649430),(1089,85769423659067),(1090,31073828172354533782437102365253484558),(1091,1441220604195176496),(1092,12483739711),(1093,3800452647788931833870),(1094,1040440377856114857),(1095,12322906976431257542726),(1096,12483674175),(1097,8043712770668483002454),(1098,118210788794518),(1099,10067517582),(1100,118209782169742),(1101,1396182408629731366),(1102,284757342233196325944452268058),(1103,1810639),(1104,2535581007247571375893920432644156),(1105,14020088512500382261301),(1106,118211527385238),(1107,3023207),(1109,15772385499),(1110,309521583996834513706558095408),(1111,10537320590),(1112,247615514129579597174357114886),(1113,309519165923780305768411299869),(1114,118208238665881),(1115,100065222270992),(1116,113811198836890),(1117,119858981978175),(1118,129758144454826),(1119,1441184870067208224),(1120,3481935),(1121,37783211994023252910866464),(1122,7627097172625338603273428251639856),(1123,3383643),(1124,3416379),(1125,86322065391674),(1126,1094503917571096746),(1127,1026942225773895887),(1128,1040449725382910154),(1129,28186492990),(1130,120409074057386),(1131,3481903),(1132,255044362147287244147764895758),(1133,125358554357967),(1134,11812593819),(1135,10403127446),(1136,3383607),(1137,36574286084318489246892064),(1138,2629943),(1139,45942686296976130216034326),(1140,3449175),(1141,3383639),(1142,3088727),(1143,2535600816102142132265419658395682),(1144,10469900349),(1145,284757342233196325944452268046),(1146,8634058061797673951294),(1147,1040432131183337622),(1148,3416445),(1149,13892845725),(1150,13893066912),(1151,113811266068650),(1152,98967590600828),(1153,11745362074),(1154,133606032556210),(1155,16309330098),(1156,12617998514),(1157,299612622852046201602590375958),(1158,120409073827982),(1159,9597206574),(1160,11745312918),(1161,12550791318),(1162,1062978718233223343),(1163,113811198787734),(1164,1094504467595583658),(1165,2213825487468333629454),(1166,3383631),(1167,129205167079578),(1168,127008023118031),(1169,1896072624640409638),(1170,4280162592940142247998),(1171,1040432130981970062),(1172,7896143326083057901743),(1173,10469482555),(1174,4612109390880442679325),(1175,1035930179346415677),(1176,102816082608270),(1177,95667981099054),(1178,13208413754460270542886),(1179,299615645461936815731579936785),(1180,16309330130),(1181,806196014372839450),(1182,113812004274351),(1183,34760417753075723381891134),(1184,3481969),(1185,13960339654),(1186,129206173802669),(1187,15906513068),(1188,6491118844266153455190125421264910),(1189,102816283074603),(1190,3383667),(1191,118208037339289),(1192,1089991520709894331),(1193,37783211921947516931080224),(1194,3121515),(1195,37783101309056862441259068),(1196,119860592869471),(1198,103366643761203),(1199,121506236194840),(1200,1544801199621603384),(1201,102816753819802),(1202,37783396497499936804012088),(1203,11806618802804601774112),(1205,125358889861273),(1206,247607957051759260403119570950),(1207,3416435),(1208,14295613486),(1209,120960977617083),(1210,14020088512500852293692),(1211,10334953487),(1212,13208332681418425950255),(1214,31435871654542306642878486),(1215,15772434587),(1216,15772434575),(1217,11806461176817576706080),(1218,977399330868134008),(1219,1053962173397418079),(1220,127005875372207),(1221,13651108582383788974135),(1222,11476926618),(1223,28714202072861757489225750),(1224,3481963),(1225,1094503917571113162),(1226,103915594293390),(1227,96218677321870),(1228,4464621024276342235168),(1229,12617998506),(1230,61147023406922231373257586619848196130),(1232,11678122033),(1233,846779546095444138),(1234,9664077871),(1235,14020088508102268911676),(1236,8966144558749409992854),(1237,1035946125889749142),(1238,1094495120404332698),(1239,13577366650333239574576),(1240,3449191),(1241,1040449725315760270),(1244,129207314825421),(1245,11812593824),(1246,114363102478511),(1247,14026981518),(1248,120410617782426),(1249,99517681959056),(1250,125358889951436),(1251,532352000289206517292780544092),(1254,133605831114962),(1255,125359158419656),(1256,13872496542762007986201),(1257,113643639274792352479641625),(1258,14832320654),(1259,8929278100447434563676),(1260,114363102093454),(1261,133605831188693),(1262,1053955570891857998),(1263,113813011087535),(1264,126456253759655),(1265,1035928531555958934),(1266,125908712800351),(1267,423372453860278304),(1268,1094478076094898330),(1269,119860592836703),(1270,113261912113209),(1271,981897980679020598),(1272,981897978665754648),(1273,1042418959786412277014991396902),(1274,1094477526070509718),(1275,119861130412127),(1276,125908444364895),(1277,1094477526070542490),(1278,129207784399023),(1279,1053959974374162527),(1280,963883579619401744),(1281,963883581632667694),(1282,117661569515615),(1283,37783101309053011734274065),(1284,111829881506892948957519927),(1285,539769061058762446553242501160),(1286,767592344011715148639780618262),(1287,3948017612972844769342),(1288,1094503917571063974),(1289,10335953038),(1290,1261713),(1291,134702859387036),(1292,13892845718),(1294,62871485144761566481203340),(1295,10738581531),(1296,13651153631026661310546),(1297,28714017582901922745229334),(1298,93468153200689),(1299,1094498968359362743),(1300,133056142303399),(1301,37783396492988639521259576),(1302,10738647067),(1303,57495885677360311363502085869878763594),(1304,1657386792527724561),(1305,127007620407462),(1306,1099011915513651410),(1307,14765744338),(1308,11806479191216153165853),(1309,120409141239986),(1310,12550815914),(1311,13356005721448725102666),(1312,126455515504777),(1313,73148498133946209327890488),(1314,13960339611),(1315,27918057534),(1316,109963579097225),(1317,810743601982406719),(1318,84122707042446),(1319,1657391190910009385),(1320,9003105606939157643476),(1321,1099011914909311159),(1322,113812004118673),(1323,120407261945998),(1324,28454928446),(1325,102815746965565),(1326,1396146674501828630),(1327,1094503914618151066),(1328,1058470172011749578),(1329,423371354281426970),(1330,25569247294),(1331,4612208495364099768382),(1332,12766097270135124099163),(1333,117659959304343),(1334,3772914461354864234992746438590489),(1335,117661569581151),(1336,1310870),(1337,1058470169930997930),(1338,13892796566),(1339,4612172457768638677040),(1340,13892706350),(1341,122407096840672632358789126),(1342,10335993889),(1343,3514711),(1344,282280555164959807612756787240),(1345,73450729886136926427529384),(1346,71032878431571747421151432),(1347,120957017759892),(1348,65288783422209257534333078),(1349,120960977158287),(1350,8486475169637500305608),(1351,13872987473606244515896),(1352,14765744278),(1353,8486466158589753508040),(1354,14698545359),(1355,1040455770951762088),(1356,8966176092744169717970),(1357,1058459723429658766),(1358,113809990828177),(1359,1026942225773961431),(1360,129207314825403),(1361,12617998369),(1362,10537353358),(1363,569505012100352798005385232398),(1364,8929260079450915717270),(1365,8486475169637231820983),(1366,6125867118507732276264404146053134),(1367,12550668438),(1368,8966135536155247419546),(1369,1044962122311327951),(1370,1058466322848276625),(1371,1053944574902657067),(1372,13960339627),(1373,12550643854),(1374,113810192154769),(1375,8486470664938361307336),(1376,1094504467595583690),(1377,120960977658039),(1378,1040449725382910150),(1380,37783101309060161110409278),(1382,972895730301067417),(1383,14020088508102268911645),(1384,4929066278123741773621262914387994),(1385,129207784571087),(1386,114363102445743),(1387,127558852591655),(1388,544987235649716256),(1389,15089999657227509891106),(1390,15089945614031377539106),(1391,15772434541),(1392,8634058124472924086367),(1393,127000640020519),(1394,145657470096019569166547312004427082432546),(1395,492728548786953075409384194062),(1396,1094503917638443174),(1397,101167352037529),(1398,837748699420827695),(1400,1022640630961644136171813126228),(1402,794822490518586642600475164710),(1403,1630361895557636173),(1404,69823878770938177635631308),(1405,1094503916765667511),(1406,120409073909910),(1407,599233709697994210938191503560),(1408,129207382007995),(1409,127008761258150),(1410,8929066404873313271962),(1411,1089973926376063130),(1412,1855517135095595040),(1413,931004058041005668197806841912),(1414,129205234262173),(1415,129206576603278),(1416,11806479223655571611689),(1417,37783396502000237560561704),(1418,1058460275534569670),(1419,13624410257),(1420,13893157024),(1421,1089950282781990928),(1422,309521583996816496559739297839),(1423,11142342361366476963878),(1424,70729761343783770968735776),(1425,8929210537654111912079),(1426,12618090910408166268950),(1427,8043428996612488831055),(1428,3652689537967054798854),(1429,36574175471422334782791712),(1430,1035889492785487943),(1431,981883686357368922),(1432,12617998387),(1433,103915862761628),(1434,34760122461037210118594582),(1435,6899906535768877908119),(1436,28714054498908068703895574),(1437,1094498968359354550),(1438,1035927981598662798),(1439,96218408771726),(1440,1089973926376104090),(1441,37783101309046964621672465),(1442,1040432681274695830),(1443,810742502202146832),(1444,968388282986971311),(1445,2029358041783033077782),(1446,1040455772025569454),(1448,1441184319573041169),(1449,11806425166162566520849),(1450,15906611372),(1451,1089998118585032911),(1452,8523422700980582056135),(1453,8523413693780991590574),(1454,1657390640818618416),(1455,981897980142149678),(1456,8929260079450915717303),(1457,128656685768782),(1458,111829918476942290041921591),(1459,129206173646957),(1460,1878064824006098994),(1461,3468267135425726201894),(1462,11437499272096421175334),(1463,125908511481958),(1464,37783211921947516662448157),(1465,121510666354899),(1466,1040450275608436886),(1467,4237642519590567436391828755464481756949119005),(1468,8929206029652008542303),(1469,1058472370632253582),(1470,940907578503087850663820861542),(1471,10268885134),(1472,12282175630),(1473,118209782341786),(1474,111225787635561995961163824),(1475,282281160255261575416230772770),(1476,118210050842799),(1477,1491007),(1478,118210050842766),(1479,12617998496),(1480,1925349),(1481,8929210523360460988570),(1482,1094495120403939471),(1483,819754099772031039),(1484,121510666248348),(1485,125358554357905),(1486,13577348635934797389872),(1487,14020579451587936239676),(1488,12765628834750780792858),(1489,990912328639144093),(1490,1053944575707963435),(1491,8523413685532976595112),(1492,6863017556719449718934),(1493,10738704534),(1494,837753099548024890),(1495,129204428857489),(1496,117112015798416),(1497,11812593830),(1498,12550799535),(1499,1040450275608486038),(1500,129207784521915),(1501,981897978128883728),(1502,73450914556265487358607560),(1503,13208386729564038815782),(1505,69823878775441777262977166),(1506,87971399704605),(1507,1035941172315086919),(1508,127008760987814),(1509,2454451367623817491130021256298518),(1510,126452159619177),(1511,100616052621465),(1512,14462490573459618586630),(1513,684626310412345368),(1514,11745280145),(1515,810742502202245148),(1516,1089997561312190569),(1517,114855996206814692429742140),(1518,13355924648408021327914),(1519,1441184870067273776),(1520,14698152081),(1521,1094498966815842487),(1522,13651113095330339184727),(1523,1026942225639727261),(1524,1349348909256789893604516292838356022550732806),(1525,16242221173),(1526,1089970077414260853),(1527,124806650757288),(1528,8412557571359201657000),(1529,8929151952371149840465),(1530,133049028092016),(1531,981870489063325789),(1532,11437499272096421175318),(1533,13872496542763753201720),(1534,1058449279075877039),(1535,1099011914909573335),(1536,68915671624569631903293594),(1537,842273747780321437),(1538,4103501831972760588003893858323376422833782818),(1539,118209782218897),(1540,103367622207080622914215958),(1541,14429905056),(1542,1657454966879428712),(1543,8120950841),(1544,827013467077969007503118884911),(1545,1040432681274720431),(1546,69823878640316744065187990),(1547,37783396492988639789695036),(1548,4192710258614144095408718211193115768867061794),(1549,1040449723772100783),(1550,4908882928204976918504677908389913),(1551,15772287183),(1552,1053941280395296874),(1553,927840490828922958),(1554,8486430115490425069607),(1555,102266259095598),(1556,981897978195992604),(1557,1035926881885814886),(1558,511805285337479961771746383858466466177058),(1559,1035927977906790439),(1560,28454928443),(1561,846779545692618803),(1562,11806425148020893278240),(1563,777516413555760094553181634604),(1564,122105824769582096451960866),(1565,702629717698109467),(1566,11806970107764993884208),(1567,1099011913835569335),(1568,309519165923775795572653817873),(1569,8043618171438351753274),(1570,6936696433977169379421),(1572,6937153602757642903437406078885910),(1573,8929260026118024339561),(1574,684613671330717783),(1575,8486466127797655748697),(1576,329432215276920174250119540114106133970973),(1577,1058472370632253615),(1578,601709891971126388097375912136),(1580,114359947468889),(1581,1094501165839081626),(1583,11677859903),(1584,842273746370928793),(1586,2535548813854562320350263904632866),(1587,96217536315537),(1589,8486340044054076768371),(1591,100615851294873),(1592,6937183316948720518830955654995990),(1593,8929282597998741119130),(1594,126458200187035),(1595,14631485535),(1596,1035947774887903327),(1597,119860592771167),(1599,14698537110),(1601,299615645461923304932227940377),(1602,569514683359304237254332252192),(1604,1035946125889749175),(1605,102816284008602)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc0a1dcc3bd146d 0x123c3798a01039e 0x281407480fb01fa 0x273c0d0430388ea) (w 0x6860a289f713f2 0x27dc4fc89cf0772 0x151c1d443b9828a 0x73c471898f190a)) (q (w 0x280414880830836 0x3ec07e87130de6 0x11d42c080e901ee 0x11d43dc43a9847e) (w 0x97c2434467801a 0x273c00683030342 0x51453789f913ee 0x97e20d86f28343))) (q (q (w 0x1ee41f68b010ef5 0x15c23a823f0f6a 0x29bc1dc81a1001a 0x5144fc89f7139e) (w 0x281c36d414581d6 0x224c38e87f50343 0x1f4093840f0fee 0xfac2c0821d1136)) (q (w 0x3b407886c48773 0x12542028a18891f 0x1f457a440591a2 0x214451c45179216) (w 0x3ac2c080e901f6 0x200450387d69127 0x156c2a48b1b17ea 0x140c26389649153)))) (q (q (q (w 0xa44478871f0e3a 0x23462c088a912a6 0x2d2a4adc0eb1691 0x73c5f481290102) (w 0x3ec07e86fb0db2 0x3ac3b6849b01d2 0xee45a487588103 0x151c470854103b2)) (q (w 0x224c22e89530be2 0x1c8440588f10faa 0x3f407b80e90b02 0x3ac02b80fb1086) (w 0xee62418921092a 0x1f443fe81a10e39 0x3ac5a482108343 0x269428b887e92cb))) (q (q (w 0x145e0758057024e 0xee428b81a10fe9 0x210c07e80f701d2 0x2484075805701f6) (w 0x1c9445988088773 0xee43ec88111006 0x3dc0748965134a 0x23421dcc14501fa)) (q (w 0x202c3ea887f88ba 0x20c436248b38e42 0x1a6c35182910bf6 0x1a6e28188a90ad6) (w 0x2d4c56a881f0be1 0x1c1c372875f0916 0x131c28b869b101e 0x1f4a0d0c8b30342))))) (q (q (q (q (w 0x68438f880510fe 0x1b8c50388088343 0x1f6440888030e4a 0x24841dc81a10d37) (w 0x3dc07d80fd1086 0x3ac02b814501d2 0x207e44f84868773 0x207c4e283370809)) (q (w 0x22ca202c3b9028a 0x21fe39086df01de 0x15c11f848f0341 0x276407148a981d6) (w 0x12c454869a9167 0x133c4af88b31086 0x3ac02b84870e56 0x12640a28b570772))) (q (q (w 0x2f4c37344cf880a 0x68645481a10d37 0x15b42b78c4b17e9 0x1b7c07887009153) (w 0x1c1c45686fc9167 0xa9436448ad8dfe 0x22cc4568b530db6 0xb0415d827d0bc6)) (q (w 0x6862c089a10342 0x108c07284071039 0x17ec33481a0854b 0x2d5c45486a30d32) (w 0x3ac02b88430932 0x1d7407888d88343 0x68438286e30ff6 0x210c152803b0096)))) (q (q (q (w 0x133c209842912b6 0x514202849916ae 0x6861dc80eb00ae 0xa9640f84031271) (w 0xa944eb8c590d39 0x2dbc3f389211286 0xee40d087ef0fe6 0x2dc436241a1828a)) (q (w 0xa962c08b1b0dca 0x6860a28c1f0341 0x6841dcc9cf10e5 0x122c5784405828a) (w 0x1fac5f5869907a2 0x2acc58586010d3a 0x1a0c3b58bff1842 0x1fbc5b787f30fce))) (q (q (w 0x12ac08b82dd094e 0x3ac08c84a50226 0xd9c21885b70bae 0x5140d0840507d6) (w 0x4c091814c8343 0x441dc81448027 0x26f20a6c1a1001a 0x51407586530682)) (q (w 0x12940d0800d0022 0x5360a684a70226 0x440a683411525 0x5160a281a1001a) (w 0x5363da84730fad 0x2b844428a771095 0x3c40e7899316be 0x2eec01d802b009e)))))) (q (q (q (q (q (w 0x2e640b6850d0162 0x3ac4f7845708fe 0x19ec4f88c7b12b2 0x103c03e82d505b2) (w 0x27dc21383e505f6 0x2c0c2498ae08343 0x23e44a0811d16ee 0x73c2f985f711ce)) (q (w 0x74c5dd8a390522 0x121c07480f701fa 0x19ec207807d0342 0xb542c083e505f6) (w 0x303c07589ef05b2 0x5144fb842713d6 0x27c20d0cc7b12b2 0x2d7c045851701e2))) (q (q (w 0x2c45dd804f01c2 0x11fc5cc816d0a1a 0xeca1f2cc7b13ee 0x1cc42b58b770026) (w 0x23e441589410f22 0x17cc2fa85f7164e 0x28e414886b9039e 0x3f40e989f11776)) (q (w 0x160407480f701f6 0x4e26380eb13de 0x31e400983e5090d 0xc144ac8c7b0342) (w 0x27dc21389eb181e 0x18940064013828a 0x4e0098011028a 0x1dd43ae8c2f1671)))) (q (q (q (w 0x73c34441a181d6 0x23c45fa857a87cb 0xa9437144059016 0x131c1868b6288e7) (w 0x23e41528405173a 0xb042fb89410be6 0x73c64142a58b02 0x9ec4858b7c899f)) (q (w 0x6842cf81d90cfe 0x23e458181b9141a 0x17c42f9811d11c2 0xc451282c11672) (w 0x1f406b80db08a6 0x3f407b80e90b02 0x3ac02b80fb10a2 0xefc548849908fe))) (q (q (w 0x22ac213847f0c4e 0x35e0a2801308fe 0x9ec55382a516f9 0x17cc0ec8b4d11f2) (w 0x3b41608a230812 0xa42ea89a108aa 0x12645f0804f0056 0x2fc4ea803b172a)) (q (w 0x1f4045885112be 0x115c07580570b02 0x112420641a188d2 0x25042918404854b) (w 0x10162f985f711f2 0x17dc202894116b9 0x1304262848f0582 0x140428c810f0272))))) (q (q (q (q (w 0xa4204849709f6 0x26b422a86411342 0x2f841a2890313aa 0x684428895f017e) (w 0x115c23482a50116 0x160421380d7090e 0x4c0a282d501d6 0x4e6181800c81af)) (q (w 0x3402b83a91409 0x1c4a0d0ca6f01d6 0x4e2152c71508ea 0x35c2338a6f0342) (w 0x199a09cc0d70c5e 0x257c00bca01002e 0xaf40d0c0ed01de 0x8fc4d386b30bf6))) (q (q (w 0xa945e28057140a 0x3ac2c0845708d2 0x29bc0a282d905ae 0x4c06b89ff08ce) (w 0x2b5c64243038272 0x20c07881cf1672 0x28021d4c4750de6 0xc5c11f83a917c2)) (q (w 0x3402b8a05085e 0xc0c18bc4870abe 0x29bc009814501d6 0x15ba181c13901ae) (w 0x23e4415857d11de 0x15442a985f30bea 0x106c07688e31472 0x4741ca43a98b02)))) (q (q (q (w 0x124431e8b390f5e 0x15bc32a83f307ea 0xecc477860d039a 0x23e4415857d0a12) (w 0x17d42a885531046 0x28e44a985f10be6 0x138429483050b02 0x1cc43c887ab047e)) (q (w 0x3bc00b439588ea 0x1cc41d4895f072a 0x281423a823f0f22 0xa945e2800d00ae) (w 0xb5c075845708d2 0x4e4537814505b2 0x4c18180d708ce 0x4c0a280eb062e))) (q (q (w 0x5e09c80d714de 0xc0e3e384750f69 0xa4460781a112a5 0x160422b8469054a) (w 0x4c0a282d905ae 0x35c53785490272 0x3041e184508273 0x11d411f83ed0ef6)) (q (w 0xc0c09c800d00ae 0x51416b80eb002e 0x35c2338a6f0026 0x35e64287c0802f) (w 0x38209cc2911185 0x227c00b41458122 0x4c43980168343 0x2d6440940138342))))))) (q (q (q (q (q (q (w 0x1d9c23a8764802f 0x11d437a41a181d6 0xc3436e43038de6 0x1e24567878e862f) (w 0x2dc21cac70f0f0e 0xe2426743a98b02 0x11ec00943ed8026 0x73c04b8b5287e7)) (q (w 0x27c45dd8843012f 0x4c1c480fb01fa 0x282a1fac0eb13de 0x14840e681c909a2) (w 0x117c2a98941135e 0x230c2fb845d08c2 0x3b41488a3907ce 0x27dc00983890b02))) (q (q (w 0xf9e07589ef0486 0x25e0098389012d 0x25c5dd83e71851 0x27ac07589ef0486) (w 0xf9e4c38c7b15c2 0x22c1bd802701c1 0xf9c217c9f1080b 0x31ec4ac83f513ee)) (q (w 0x3b409c43e7930e 0x25c5dd8c290273 0x10bc07589ef0486 0x2b841fa83e716f2) (w 0x31ec4f589f712b2 0x25c63d43e7930e 0x90c00983a11776 0x25644f580eb13de)))) (q (q (q (w 0x261c4fb867b13e2 0xf9c18a82d513ca 0xfb43fa43e78026 0xe7443f880887eb) (w 0x200a217c01307ce 0x21c45e6809711a2 0x123c2178473039e 0xe24075858110a2)) (q (w 0x24c00983e7073a 0x4c1cb86588893 0x25c1fa8802899f 0x16040e78871179a) (w 0x24c42880130712 0x121400943f581d6 0x38c05e8b3a8a2f 0xdf428b855f81d6))) (q (q (w 0x236c4e283bb0816 0x133c24a8013072e 0x90c04b440b87ce 0x1f8c3f987e70db2) (w 0x3ac20587ef0eda 0x102e00983e7073a 0x73c2af80e910e1 0x1c044288051098e)) (q (w 0x22c38286fd0d86 0x160446d89a90776 0x4c1ce838901d6 0x6c052455f899e) (w 0x95c214808b01f6 0x157c08c81130df6 0x4c1cd839d01d6 0xf9c26784950816))))) (q (q (q (q (w 0x1b9422e86c48817 0x10bc22483f50daa 0xf9c1ce80e901ee 0x3ac04988510026) (w 0xf9c47d842e8893 0xfd607883f4885f 0x1b6c4e384350365 0x1b5c37286e11636)) (q (w 0x1b1c36786dd0daa 0x2d5c1ce83f50dc6 0x4c1f3840b0932 0x3ac4288449085e) (w 0xf9c205849916ae 0xaac4c240938126 0xe242098423138a 0x4c24c8b57072e))) (q (q (w 0x1c044218a068367 0x1bdc37f86ed0d86 0x3dc07d86e70e0e 0x4c1f3839d01d6) (w 0x202411f842e8557 0x271c219869e885f 0x1bfc38184c70a92 0x1c1438386fd0dee)) (q (w 0x4c24c8b570712 0x10ce1f3840b0126 0x10cc33d837d06f5 0x12645ab8397085e) (w 0x24c15580570026 0xdf607583e70816 0x6e00d808b0149 0x46408986fb04ae)))) (q (q (q (w 0x6cc04982ab06fa 0xe6c1ce80eb0816 0x24e63b83e70026 0x6ce0098389126d) (w 0xafc11e82910dcd 0x26bc34385fb1062 0x73c00983890b02 0xdf60bd813c8557)) (q (w 0xc741df89cf146d 0xea218ec0930026 0x2e6c39086df01de 0x4c22b846508d2) (w 0x202411f8bf50bfa 0x24c18e80eb0ee2 0x2e3c3c143e78a2e 0x202c3f383e68817))) (q (q (w 0x20045a1878a87cf 0x117c1a9442f8dc2 0x25d426885090a06 0x10c426a8c5109c6) (w 0x175414880e90126 0xd4e07e80fb01ee 0xd4c40182ab0dc5 0x4c1c48b21085e)) (q (w 0x23e42f8894d01d2 0x25042fa882b0be6 0x21442ea88930bee 0x3f407d80f701d6) (w 0x17340fa827a8557 0xaac06084530062 0x24c00980eb08fa 0x1c0a155c3e707d6)))))) (q (q (q (q (q (w 0xd4e3708801012e 0xea404b85491005 0x123c2ea835308e6 0xc5433d895f10a2) (w 0x119423489cf1736 0x4c075845706b6 0xd4e18e83e70126 0xd4c1d4c5fd0125)) (q (w 0xfd2155c31d0556 0x1f44af88e70c22 0x1b940778bc50cf6 0x1c9c18f8315114a) (w 0x119423489cf1736 0x24c009847d06b6 0x1ca1a9c0eb0eee 0x18242c981dd0516))) (q (q (w 0x158c29285070a0a 0x17dc438894109a6 0x107c0e7841d0be6 0x1c1c372854b16a6) (w 0x3dc07d80fd0e4e 0x4c1c4858101d2 0x1fc43d28743100a 0x3ac3bb823f101e)) (q (w 0x12641a983a880e7 0xc74155881100e6 0x3f45f0407387ce 0xb6416e83a303bb) (w 0x1ce049801300e6 0x1132145c8cf0025 0xe6c1cb82e1138a 0x1cc049828b0026)))) (q (q (q (w 0x15459e80e28517 0x2040d987530557 0x21ec55987df0916 0x1f8c3f386d917fe) (w 0x45c25387ef0eda 0x46425281130956 0x1cc1b3839d0516 0xfac049801301d6)) (q (w 0x20614883e480e7 0x119c5cd8a051402 0xe2415289ff13f2 0x1194009845700e6) (w 0xb820d9c09308d2 0x20438d428b8fce 0x233c3f186d90fe6 0xe7423484570712))) (q (q (w 0x11940d9839b0516 0x6ce009835b0126 0xc0c42180971401 0xea40d080fb01fa) (w 0x1cc50289ff0366 0x24c439807308ce 0x124c56f40738366 0xfb40e78c7916ee)) (q (w 0x17cc47c80731776 0x160451c85f71282 0x3ac4f789eb0486 0x24e63d895901da) (w 0xeec54684931675 0x12040498b9b0742 0x279400980eb03a6 0x25644fb828500e6))))) (q (q (q (q (w 0x2b7c29240939096 0x17dc63c89410926 0x3c441883ed039e 0x27bc12180130712) (w 0x25e4f5807301d6 0x31ec04b816d1775 0xdb434540938126 0x107c2508461129a)) (q (w 0x4e453685f100fe 0x3b451c8b35183a 0x2564008858103a6 0x5340f28b790486) (w 0x1fe42580eb13de 0xd7c43180a7019d 0x2ec41d180f1039e 0x31ec4f880131776))) (q (q (w 0x1fc195816d01ee 0x27dc4ac8013050a 0x24c0a681e513d6 0x3ac4f783f313e2) (w 0xd14433407f9096 0x12142fe409380e6 0xfcc03f81398026 0x53605e8a1480ff)) (q (w 0x27c463d80971776 0xfb406b409780fe 0xc5407881cf1066 0xb845028a01063e) (w 0xc0c53783bd1736 0xfcc049845113f2 0x4c04b80c10672 0x13ea049c07300fe)))) (q (q (q (w 0xd541ae80978302 0xcac4f2807305c2 0x2ec206bc01313ee 0x1fc00980d7029a) (w 0x7d448f40d78126 0x11f45c7807301d6 0x35c09c80c10026 0x1d203fc07f0126)) (q (w 0x47c3ee87850f36 0x288c5a58127024a 0x2c743804093891e 0x24c38287070dfa) (w 0x1f42448a9b030a 0xabc4d0897f005a 0x66c07180e50a1a 0x3ac02b848500a2))) (q (q (w 0x4c1cd839d072e 0x24e03f84cf00e6 0x129454283bd05d1 0x4419f86831326) (w 0xe5c0398093001a 0x24e009807f0736 0x38c4d9849712fd 0x121403980510686)) (q (w 0x1fc008800d0026 0x12941dc40938126 0xe5c03980930d06 0x23f4009807f0736) (w 0x38203fc51700fe 0x10144fb409391be 0x24a06bc07f01f6 0x24e03f808b01f6)))))))) (q (q (q (q (q (q (q (w 0x309415280ef1235 0x264c50184690076 0x114c07188171402 0x2f841a289030672) (w 0x1fc07d80eb017e 0x35c0498a0500e6 0xa1405f83450a2a 0x11d43bd846700e6)) (q (w 0x1fe06b8093001a 0x35c03f847b1601 0x3203fc0730026 0x233c43940938126) (w 0x24c0088683094a 0x1cc009807f072e 0x4e247869a8023 0x1ce37780ed0e1d))) (q (q (w 0x1f6a03fc011107d 0x24e40287b91742 0x1f4a06bcc3b0fb5 0x24c22080eb97b6) (w 0x4e600888f90c7e 0x128c31581470b65 0xedc424865f030e 0x1b415e857b079e)) (q (w 0x99c09c81d1020e 0x1b647c88c91256 0xa1459088430579 0x6161d28a0e8273) (w 0x1a820cdc29f1089 0x3b438b41a18022 0x9844d341b38dee 0x191435484ed1742)))) (q (q (q (w 0x30c441d883f1322 0x74e0088503053e 0x18720fac28501d5 0x2b42130ca8d074a) (w 0xa2e008829f1276 0x124c1b089db08dd 0x2ac14542a58d76 0x44093857e855f)) (q (w 0x24e2cd809285bb 0x183a174c285173d 0x268405582351836 0xfac350806d0336) (w 0xa7c2c185fb148e 0xa14145406d8022 0x74e19681d28607 0x306c070808b0271))) (q (q (w 0x1a8403689a101ee 0x160c2fd819b046a 0x1b6008829f04b6 0x2144045804301bd) (w 0x66c03680fd180e 0x29c2c185fb0a52 0x4422b829f0606 0x1c840e9871e80db)) (q (w 0xc560e786dc8273 0x2144459888703a6 0x4414f85830bf6 0x302c0b680e9116a) (w 0x4e4053806d01d2 0x23e417483030156 0x4422b829f148e 0x74e49c8af880db))))) (q (q (q (q (w 0x15d218ec0111141 0xa1418fc72b060a 0x1cec3f087ff1006 0x4e4163832d0fc6) (w 0x23e4055843f05d2 0x291c18185fb0c7e 0x4414f84570b06 0xba65cc8aaa8273)) (q (w 0xba4181c0f71755 0xe9409c42e9811e 0x1b424a89db139a 0x1b453281f480db) (w 0x1b6008829f08ae 0x1c4a09cc289055d 0x4e42fd88f9063e 0xa7c22b8583148e))) (q (q (w 0x1eb439887910f56 0x1ecc3db8011050a 0xd341a88a2e83eb 0x8fc443818f0a1e) (w 0x154435d82e90ee2 0x15f42bd83050a02 0x1e7c39082850e56 0x1b40fa84e10fce)) (q (w 0x160c2fd84570272 0x187c52388f90c7e 0xabe008829f1076 0x12cc38681291651) (w 0x154c17382e9095e 0x15d426380ad0a16 0x1c74145857d0af6 0x1c2438882851622)))) (q (q (q (w 0x1b40fa82a50e32 0x160c2fd84570272 0x234c4d88a4711f2 0x4a600882af053e) (w 0x1ce439583050c0d 0x18f218fc7df0f36 0x164c17386570922 0x131c40d88190aea)) (q (w 0xa7c22b8b11063e 0x154435d850b0942 0x15f42bd85010aa6 0x17ec270852908ae) (w 0x26c452388f90b06 0xc7e008829f11a6 0x4454c8a691325 0x7d4142831e8657))) (q (q (w 0x4a609482af00da 0x2f7c0a48a7b1871 0x73c1c7830d05de 0x142c3fd816d0dc6) (w 0xa2c2be857b0656 0x1c94142846b08da 0x1d043d187ed1012 0x187c33e81290fde)) (q (w 0x4e42fd863f11f2 0x160c523883b107e 0x1b40fa829f08ae 0x8a42b041298022) (w 0x1464581840f022a 0x7d635d849305f6 0xa2e1208123043d 0x1f4430182e70661)))))) (q (q (q (q (q (w 0x142c2a986bb021a 0x15ec168838d0a02 0x187c58885750afa 0x291c41d85fb11f2) (w 0x138414f84570b06 0x1ea439a87cd0f2a 0x1f643ea8011050a 0x24a036c06d0252)) (q (w 0xa7c22b82a501ae 0x2012049c01100da 0x291c507863f0656 0xe9406bc0110fe6) (w 0x24c235846d03a6 0x1f6c3dc829f08ae 0x984393409380da 0x1f6c14f84571732))) (q (q (w 0x4a6008806d0126 0x19f4186816d0dc9 0x1ee414f8bcd107e 0x24c09480111016) (w 0x28fa036c47900da 0x6144e64093865a 0xc32094c805092a 0x4441e4261898e)) (q (w 0xb9e0e282ba855f 0x124c18fc2fb1699 0x24e40c287e28663 0x214416041858f5a) (w 0xd56008882686a7 0x27341adc4890125 0x1aa41d2835f8cd2 0x1e241488395063a)))) (q (q (q (w 0x1dec3c3878f0e1e 0xe5600889e686db 0xe86008885113cd 0x3b4077814d0d85) (w 0x2f450a848e829b 0x2e3a0a6c14d0dce 0x302c5c583a104fa 0xe8e3e287b88743)) (q (w 0x115c03683a106d9 0x1b41b6814d08fe 0x22c55743a988ae 0x2e7a1dcc0fb076f) (w 0xea21dec01114ca 0x1b422b836d0772 0x24c4aa8ace86db 0x1e1c3c7870f0f12))) (q (q (w 0xee41d043a98ef6 0xe84412814c8743 0x108c24483a908fe 0x115c1b683db13b6) (w 0x8fc1f4414d80da 0x4444487610b06 0x22521b6c70f1816 0xdb4039808b0602)) (q (w 0xdb6036878f1732 0xdb21d0c3db157d 0xa94036878d08fe 0xd5c04b436d829a) (w 0xe841b6846f06c2 0x25e5cc814d054a 0x1bda0a6c2a31869 0x291a1b6c0ed076e))))) (q (q (q (q (w 0xdb40a682110a9e 0x1acc47c85fb08fe 0x2e6422b87d501d6 0x1c5c148806d0efe) (w 0xea600880970fb6 0x4415180e910f1 0xedc1b68878876f 0xd5c48a82110546)) (q (w 0xe843ea846f06c2 0x1c5c14883a9054a 0x1b404b87db0efe 0x20204bc0111732) (w 0x49c3654211871e 0x7a45f142a58db6 0x4dc1198571011a 0xe9457341e983e2))) (q (q (w 0xd5e008840d081e 0xd8643e802d13d1 0x2c4a1b6c0b3129d 0x1aa40498577149e) (w 0x190c46389411322 0xcb418e843f051e 0x74a1d0c0110a06 0xea6235846d17ce)) (q (w 0x1e243c683a1074a 0x1e0c3bd87870f1e 0x14e21dbc4ad08ae 0x9f452382770c7e) (w 0x15d21dcc011077a 0x23e42f884411052 0x1ffc523883f0c7e 0x1e7439d87e11006)))) (q (q (q (w 0xc141dc80d7141e 0x115c252853d0e56 0x441d2846d08d6 0x2c0c2ee8370879f) (w 0xee439588d303b2 0x115c3d687b70eca 0x118c18343718022 0x4ce3958b030266)) (q (w 0x1f8c3f383a10fdd 0xdc406b8133060f 0x2e2c0e983a5079e 0x12b422b81e908f2) (w 0xf3a0e9c46d08d6 0xbec207808f106e 0x12945f3872b0752 0xc7c39543a183a6))) (q (q (w 0x35c18383a103a6 0x12b422b883706e2 0x27341d281d308da 0xd8206bc46b0742) (w 0xe8406b8a530bde 0x35e04b806d076e 0x23e4275894b01d5 0x122429e8a470cd6)) (q (w 0x115c0f481331176 0x1f543ed87d30a06 0x4ce00887cf0752 0x1da411f8b311101) (w 0x74e00887d906c2 0x136c36a80190649 0x1a245978389071e 0x74c13e8293052a))))))) (q (q (q (q (q (q (w 0x4cc3a785bf038a 0x1cac17d840f00fa 0x1f6c3e7845717ce 0x1ea43bf87d50fa6) (w 0x6604b806d01ae 0x190c4a082ad1739 0x140c18e8a0f087e 0x1e243c68785065a)) (q (w 0x115c3bd87870f1e 0xecc3ff40d78022 0x15f42bd873b1006 0x23e45078305027e) (w 0x4a447a872b0236 0x2e2c0c28a47077a 0xa4c14a85ef14a6 0x27341d2845704fa))) (q (q (w 0x178c008849513b6 0x276c4e683a501ae 0x25c0368019092a 0x1aa445d883e81af) (w 0x9f42f780eb14a6 0x12542f1801108ae 0x1b406b877f0fb6 0x182200cc019012e)) (q (w 0x131c5ce8add0c52 0x1e1410185510ae6 0x1a641958575151e 0x18fc47c85f10cfa) (w 0x222411f8a47107e 0x1e0439687830ec2 0x1e243c7878d0ef2 0x11b423584570022)))) (q (q (q (w 0x35e3c1872b060a 0x35c17481f50031 0x25c2368be70e56 0x1b43bd87830032) (w 0x3ae059890281af 0xaf40dd827d1345 0x25c23f80ea8253 0x27ca099c0d701d7)) (q (w 0x269415d413f847e 0x178c0b6885104fa 0x4441f85f106da 0x4cc06b8837007a) (w 0x234a099c011012e 0x2dc62d413f827e 0x6404b8133019a 0x49c3b840b781ae))) (q (q (w 0x131c09f40cd8fee 0x1d3c3ea87d1024e 0x25c39580eb0662 0x1b43bf87cf0032) (w 0x2dc3ec87691176 0x232c52f40d78022 0x1b406b80970efe 0x234a00cc0b70032)) (q (w 0x4456c406d8022 0x2de0458a4c812f 0x17b206bc1290581 0xccc3db40eb8022) (w 0x4ce00883fa8253 0x10fa09fc0110885 0x441ff41858022 0x7a6008840083a7))))) (q (q (q (q (w 0x11120fac01107f9 0x441ba42938022 0xab60088376852b 0xde2174c01106e5) (w 0x4449643078022 0xc960088a2a863f 0x342195c0111101 0x4442740d18022)) (q (w 0xcce00886508663 0x291a1b6c0110b05 0x4441d43718022 0xdd60088a5886e7) (w 0x14ba135c01104d5 0x4417743778022 0xde6008882085df 0xf21d0c0110b2d))) (q (q (w 0x44337403d8022 0xece00886a48753 0x2b221dbc01107dd 0x4414d43b98022) (w 0xef600889248537 0x21621e6c0110799 0x4453343cf8022 0xf9e0088c2687cb)) (q (w 0x17921f4c011182d 0x4462043ed8022 0xfce0088c3087df 0xdaa064c0110191) (w 0x442d8436b8022 0xfee00886c087eb 0x2daa1fec0110a69 0x4444543ff8022)))) (q (q (q (w 0x107600885ce8803 0x266220fc01114c5 0x4443c442f8022 0x10d600884f48867) (w 0xc6a21fc0111485 0x44435431b8022 0x110e0088c488883 0x1efa222c0111081)) (q (w 0x4442d44498022 0x11460088c70889b 0xa4a008c01110d9 0x6d401e445f814e) (w 0x119e53f81d288c7 0x612239c3a503d1 0x262401e4475864e 0x11f615f814d0376))) (q (q (w 0x69a247c0bb1801 0x91443041438286 0x2cc07a80e08967 0x5ac424881481eb) (w 0x50e0a1812e899f 0x13562fd85d11291 0x43411b827f0575 0x47c09281650b1e)) (q (w 0x17ec2e881ab0352 0x23bc2be44db8542 0xcc40ed86a90aa2 0x138e195807f088a) (w 0x10e227ac0bd123d 0xa141b6807f0bf6 0x76427a4439853e 0x8fc1fd832b1002)))))) (q (q (q (q (q (w 0x31bc03e87731716 0x10e43c580b301c2 0x115c39f87a10fd2 0x201c0e78305101e) (w 0x1fac07787230e56 0x203444f8bf301d2 0x138a182c6e1100e 0x203421c823f082e)) (q (w 0x2243c587731716 0x39405e87c700fa 0x1fa40218a1506f6 0xa4422b873f0f42) (w 0x3a4182816d0e46 0x1fc2f84305901e 0x201a271c2bb0873 0x3a458b4305860a))) (q (q (w 0x3a4243896b06ca 0x25ac01a87eb060a 0x1fac0748305090e 0x141e47c837086cb) (w 0x10c02e809f01c9 0x3a42438365033e 0xa8c03f409f860a 0x1494023867d0eb6)) (q (w 0x11e40385010a32 0x67e14f80bd0f15 0xb427f880107f6 0x11c50a802f0c26) (w 0x27c1cf8389101e 0x6ec46e4047900e 0xac440381c5007a 0x71401e81e7008e)))) (q (q (q (w 0x3a440380470562 0x34c13e84e2808f 0x2e2c00f81cf047e 0x38c40688070ee6) (w 0x1c8c18280e918de 0x2c402386e101de 0x11c37080ef0e46 0x3b40b68722808f)) (q (w 0x11c38180f10dc2 0x27e08884de808f 0x9aa158c2a30865 0xa440a6430582d6) (w 0xe7e158875a86cb 0x2742219c0f70b45 0x11a414e450f91da 0x30242a4850e8a2f))) (q (q (w 0x5cc4cb811a8a1f 0x304591452f82f6 0x14e66058b8a8a6b 0x3aa2a5cb330369) (w 0xeb414940eb875a 0x157e0d5803c8a9f 0xa6213ac2750f11 0x70c37142998062)) (q (w 0x227401d83088ac7 0xa640c1430991e6 0x15ce03f8b088533 0xf22bac3ad03d1) (w 0x1fc33e457f906e 0x117409c45818a4e 0x160e4b783708273 0x5dc42e45978a6e))))) (q (q (q (q (w 0x166e53f81e882ef 0xdca2cfc5070af1 0x7142b945a394fe 0x16ce5b483708b63) (w 0x33a2dbc8c106e9 0x26441ba45cf9762 0x167e281859e8bab 0x7aa2ebc85306e9)) (q (w 0x86c10f828d00ce 0x7242fd84f1057a 0x17962b9836d039a 0x35a0f5c1fd03d5) (w 0x141c2be45ed82fa 0xe341c586088bdf 0x2ac141841e8be7 0x18060e783548bfb))) (q (q (w 0x180e077828306a9 0xdca068c54901a1 0x682233c2eb08ce 0xa142f74611839e) (w 0x184e2a483e48bdf 0xc2230ec8b10265 0x2f46454309865a 0x6c4013827a8c4b)) (q (w 0x8a40d741b182f6 0x18960bd89130c4a 0x1e322eac5d509dd 0x6045824627847e) (w 0x49c1ff462b89ea 0x17560b585d48c5f 0x24d2328c1630765 0x794135465987ee)))) (q (q (q (w 0xb2c274879c8cbf 0xf542ac4667858e 0x1aa414285ef0af2 0x5fc27f455980fe) (w 0xcfc2f446698686 0x17a60c0899a867f 0x26ba337c4c712f9 0xbac2ba467f838a)) (q (w 0x1a0e02889308aeb 0x201a344c2a306e5 0x1b121cfc047073e 0x5f427c469b8522) (w 0x1a7e07e8c068d3b 0x46a350c38f0559 0x74a351c15112c6 0x274c3ae46a58106))) (q (q (w 0xa7c05e87468d73 0x11c606a84708d77 0x23e4360c9750eb9 0x117403e8b250c62) (w 0x3dc385893301aa 0x1d1c29489510e9e 0x1d34375875f053e 0x1d1402880e3011e)) (q (w 0x27ec2428ab881ab 0x14407180d50eb6 0x29d43a2829f0e8e 0x3540448a7481ab) (w 0xa843a2874b0d76 0x26540eb40d58546 0x21543c5427384e6 0x75c006854502e6))))))))) (q (q (q (q (q (q (q (q (w 0x6e41e084950452 0xb5c17c88ff132e 0x23c01789291572 0xc9c02a829f00fa) (w 0x10c456a82e3137a 0x189414f878882e7 0x4fc46386a9159e 0xc9c0b98917014e)) (q (w 0x245a09fc4e1137a 0x2cdc3bf41d7948a 0xbc55c8a950372 0x15414f813f03ae) (w 0x2a543e9413f937a 0x5cc48941d7983e 0x75c14f8c1f0f0e 0x5fc493413f827e))) (q (q (w 0x5ce02a808f18a6 0x1e2217cc055137e 0x20636687870102 0x1a0c4cb822904e5) (w 0x244c49e80bd02f6 0xe2417c808104e7 0x1545c5829f027e 0x154139408181aa)) (q (w 0x341718472827f 0x277c227807d11d6 0xd0463f867d1706 0x310c0e789af017e) (w 0x4fc36687870f12 0x2e2c06a829f0712 0x4fc3bf427388ae 0x2e2c14f8273152a)))) (q (q (q (w 0x26fc0eb427381aa 0x117413984e102e6 0x35402a8b8b0102 0x2f43874081818a) (w 0x15414f88b90a1a 0x3dc09f870e83af 0x2e2c040829f03ae 0xa7c3c7408181aa)) (q (w 0x3545c58081027e 0xb44938c748103 0x1540478a15027f 0x2e2c06a808117aa) (w 0x1dec48980d48103 0x1dea0ebc29f0102 0x68c487829f1262 0x5ec59b808101aa))) (q (q (w 0x2043bd81d7017a 0x20614f80d51716 0x137206ac4070701 0x7c451e41d7896e) (w 0xbe6074898c84e7 0x5ec01e81c50b92 0x9f4139816304e2 0x242408e87b30102)) (q (w 0x106c0e9434183e2 0x23ac171808f0f4e 0x53424a85f1111a 0x60417c803d17c6) (w 0x94c37987b70362 0x9cc13881951846 0x1f4484827d041a 0x1ecc1a089f50ae2))))) (q (q (q (q (w 0xe520d8c1f10102 0x15c41b0823504fa 0xd841388029099a 0x289a138c1f1147a) (w 0xe1c2c384950812 0x2ac4255811a84e7 0x9cc09a84b90a82 0x6540148031070e)) (q (w 0x9c405e89fb14be 0x2412138c36103e2 0x27ec0ca86a317de 0x9ce106815103e2) (w 0x12e45f7812d13c1 0xbc013838717c6 0x8bc0a8820d04e6 0x7c41b082710466))) (q (q (w 0x27a2096c0810362 0x7c4117823304e6 0x9c60148aba8363 0x65a139c5b1100d) (w 0x71455b41978952 0xd06154887485f3 0x31ca137c26f0101 0xa7c32e43818182)) (q (w 0x113e1518b1e880f 0x2ab2239cbcb0101 0x41c32644b78102 0x151614f860289bb) (w 0x4fa2e4c29f0bdd 0x2f45c9413f804e 0x14be05e852e8bdf 0x133a301c2a312cd)))) (q (q (q (w 0xa7c2f544cf8316 0x135615184d48bd7 0x19361ce804b0705 0x14ba16ec2a905b9) (w 0x30c645452f809e 0x1e600f80788cbb 0xa4c0c280a71889 0x75e18c81d6830b)) (q (w 0x1e32127c5b7049d 0x1d8218cc6ef049a 0x8fc40446278c4e 0xa443c746bb8ee2) (w 0x4ca363c92b0e1e 0x65c27f46cb85d6 0x2cb43d9419789ee 0x13fe01d830689ef))) (q (q (w 0x1b5e5ce88a70c79 0x137238ac9a106a9 0x2b1226ec265030e 0xbf435e83db11b6) (w 0xfc0e3841c8e57 0x1dbc4c18802838f 0xbac245863c883b 0x1cd628185208e63)) (q (w 0x107a39cc2830e25 0x57c260474582d6 0x1aea3a3c1350ae2 0x13a20a6c2bd029a) (w 0x28c23a5c3751322 0x7142924765871e 0x1da612686e68ecf 0x8ec39485c70b15)))))) (q (q (q (q (q (w 0x2140f145c7846e 0xd241a884e883c7 0x17c410b88868693 0x5ac03f83f507fe) (w 0x291453a43f5850a 0x8240ce84fc89d3 0x11141fb821e89fb 0x12c4248865706de)) (q (w 0xdb4278837510a6 0xfde1ce89a486df 0xc861f1832105c1 0x1ef2050c3d90141) (w 0x12743e687e917ca 0x2e1440043e38946 0x12c63fc880d101e 0x15123b7c9a10ae5))) (q (q (w 0xf7c05047a7839e 0x1eae0f8834a8143 0xdf234bc3430d2d 0xbac49a437d80a6) (w 0x1ef65888c188f5f 0x118a3dfc3fb0e3d 0xcd2231c1bb038a 0xafc3b4860f01d2)) (q (w 0x10e43e0c7250576 0x7144dd803c8873 0x17ec07482bb0376 0x1f16307836d072a) (w 0x140c290836909d9 0x1c7c263893502c6 0x1145d7871d08c6 0x2ecc362811d026e)))) (q (q (q (w 0x19f439281bb039e 0x214c1b8866b00fe 0x13c3e0436986ea 0x1c9c1b685fb06d2) (w 0x2f3c3b443698f8a 0xff42fd80e90576 0xda401e81c506da 0x1f063e287270e4a)) (q (w 0xb401384630871 0x17fc3b444398f82 0xac42fd80e90576 0x1f1439281c506da) (w 0xf221cc4390e1e 0x270a1b4c43906d2 0x2ed450a84398222 0x1f0605e852f8a5e))) (q (q (w 0xa7c151870f0e16 0x1d9a1b4c71b06d2 0x13ec03f85010cfa 0x1c7c0c08279005e) (w 0x9f439386c707f6 0x1d9e0e282a306d2 0x20e40a180bd10ed 0xdb42e88215064a)) (q (w 0x23123e2c07f0d32 0x17cc56d84d30496 0x19f434c87c50796 0x1c8c2ad85b300fe) (w 0x1c44384871906c2 0xa3c0e282a30e4a 0x24240ec8727051a 0xda413e87670d8e))))) (q (q (q (q (w 0x1c9455180968ab7 0x714363855b0e1a 0x1b1a2adc36904fa 0xda42ad870b0f82) (w 0x14438943698e36 0x1b5c38e455b86d2 0x118c28084b90912 0x5fc34b85b90cd2)) (q (w 0xda438980810e4a 0xa3415d45b985c6 0xfdc1e4899d048e 0x1fc2f8867d11b6) (w 0x1c9438887090e36 0x1efa146c3830712 0xe7436285b9039e 0xa3438583830712))) (q (q (w 0x1c4c393855b070e 0x1c3a146c3690102 0x13340d0835514b6 0xac017872708c6) (w 0xda4040828d0062 0x9f41b086c6851b 0xa36146872086d3 0x2f221c3c85307e5)) (q (w 0x137a0afc4bd02be 0x15da0b0c32302c2 0x18242a8833107a2 0x1aa42f882bb15b6) (w 0x19f429184d100fe 0x14742bc432380fe 0x7ec2e243318576 0x48c32c844483f7)))) (q (q (q (w 0x13c426382410516 0x102459d412386da 0x1445e14241969a 0x14ec3ae428b894a) (w 0x1d621e4c70b0dd6 0x4dc26143d1863a 0x147618c82c287ef 0x1cc5ee86730bf6)) (q (w 0x249c0b1817b0f0e 0x2ecc02783690376 0x1224040829f0112 0x96229dc1370932) (w 0x23dc04e868503de 0x1adc24c853b168a 0xea212ccb8b026e 0x1a9c0b182130f76))) (q (q (w 0x7c41b080bd13f6 0x124c3ab8081065a 0x1c2c448875b08ba 0x2e2c151848904b2) (w 0x7c41b187aa84b3 0xea615188910eb6 0x14ee04083670985 0x95460d455b826e)) (q (w 0x16e609b84c30aef 0x10c45c582590752 0x16e212cc08106ce 0x1d5a2dcc08106ce) (w 0x11743a683ad07a2 0x2fc21e8c9330e16 0x13d42f4818114e6 0xf442e2c753026a))))))) (q (q (q (q (q (q (w 0x16e444880810a76 0xf221e8c2a304b2 0xcb41ab84130852 0xa8c385845d0102) (w 0xd5c2e2875686af 0x23c1188b8d0076 0x16e444883d104aa 0x10421abc2590546)) (q (w 0x95404782311452 0x251432284748793 0x76429b85e90d1e 0x13d21e8c22f182a) (w 0x1ae2208c8910446 0x76429b894d0d32 0x27437584110466 0x129424483d1046a))) (q (q (w 0xeb424c870b08ba 0xd5c44883c90e9a 0x96415184310a52 0x13d40ec847087a3) (w 0xf4403e80890dd6 0x10c444883c90e9a 0xd5c24c84890546 0x12640ea82590a52)) (q (w 0x2e2c12c852906ae 0x96624c85b883ab 0x9640f889070a5d 0xd5e09b80b30d6e) (w 0xbb417485f30f11 0x2e8405780050b52 0xebc338861f0c8a 0x58c35f8bdd074e)))) (q (q (q (w 0x156c244804f124e 0x1cb40408787065a 0x3414f87790f02 0x4dc1ab86b70aee) (w 0x9c44fd4005818a 0x1a42057c8910166 0x23c60a810f02f2 0x10cc44840c584aa)) (q (w 0x1d74126850e84e3 0xbb6151874d0dd6 0x1f417680af0eb5 0x2cc63780c504e2) (w 0xa8c00287531122 0x33a002cb8b03aa 0x25c455d8c6f003e 0xa8c44880b301ee))) (q (q (w 0x3160588902815f 0x115c05782ed81ee 0x160ea8b8b000a 0x9ea0eac04f1575) (w 0x25dc1cc417582ea 0x3f40f3426f84de 0xd5e07d8bce83cf 0x19ac4d8809309b1)) (q (w 0x183430c861b0cca 0xec20c841b060e 0x116c24580e70612 0xbac1d6826f08b2) (w 0x2152184c081065a 0x18945c5439985d6 0xebe07e86cc874f 0x132c285824512d9))))) (q (q (q (q (w 0x1d9403782ef0586 0x1bbc1c781cf0856 0x250407e80fb0d9a 0x1ac42fd85ad123a) (w 0x1cb404086b30d52 0x3a414f87790f02 0x18242ab810c848b 0xb0a1e4c4c90996)) (q (w 0xc3434385fb0966 0x2042c785910792 0x187c03782ef039e 0x1be040838f0b56) (w 0x73c03785f90a39 0x3f407d86cd0dde 0xa7c3bc87810e5a 0x15f4285850901d2))) (q (q (w 0x143c282450af6 0x1b1c2188c430e1e 0x1e2414f83a705da 0x1df2037c29f074e) (w 0x13c072424581f6 0x1e24239807d05db 0x343c6877d0632 0x1e14444806f1816)) (q (w 0xbbe1d3829f000a 0x22241e4c08914e1 0x1be1d3806f05de 0xa8c44885ff0afd) (w 0x26ac3a642ef80de 0x2041b383a5075a 0xbbe07d82ee874f 0xa741fc85e90ead)))) (q (q (q (w 0x4ec554810f0e9a 0x8c40ec81ed023a 0xd9c21883a7045e 0xa8c3aa857f0102) (w 0x15f20f6c5291122 0x1d5c47c81810c16 0x7a4193832d0c62 0x1d3417583ad04de)) (q (w 0x1d54040807d0b7e 0x1c2c22e89331122 0x14a424b806f0546 0x13f42f443a7800a) (w 0xc2419387570052 0x1d3417583ad04de 0x39c0f689e304aa 0x2042948497074e))) (q (q (w 0x224400287550afe 0x1bac22e87490ea2 0x1bc151870b05de 0x27ec0c0849483db) (w 0xa8c2bf875b0752 0x10c40f6826f9122 0x224405e806f000a 0x2d843a641ed80de)) (q (w 0xa8c2bf808106ce 0x2ba177c26f0a52 0xa8c037857f08ae 0x9f436040af83da) (w 0xcb447c8757161a 0x1f40f483990c62 0x204151875505d6 0x2cc13782ef075a)))))) (q (q (q (q (q (w 0x14037889103da 0x7b413880af0862 0x21a4215400580de 0x2be34a855880df) (w 0x13ac1d98add0a5a 0xfcc4c88503050e 0xa142cf836d0b3a 0x2b7405741ed853e)) (q (w 0x1a4c29140af853e 0x13ac1d981ed0a5a 0xfcc4c88941050e 0x167c1ea836d0b3a) (w 0x17241a7829f050a 0xc3c57242718a06 0x148c11d834f04e2 0xfcc4a0888707f6))) (q (q (w 0x167c1ea836d0bf6 0x140c2e4829f050a 0x1edc5ab800c84e3 0x139c29582e90266) (w 0xa1e2948a7f0c3e 0x163c156800703a5 0x10dc035832f076a 0x1fec1438537147e)) (q (w 0x182418583110992 0x187c3f687a30e82 0xfcc4c8837314fe 0x167c1ea837112de) (w 0x140c2e4829f050a 0x1e31686150f1a 0xb4457b848b09ad 0xfcc4c8851f000e)))) (q (q (q (w 0x140c0578add0b92 0x1d040e4810d0f1a 0x1eda003c7ed039a 0x1c1dc85f311fe) (w 0x14a40f2843b0932 0x2b74057803d02c6 0x9c40dd81c503da 0x16743f687a30e82)) (q (w 0xa142cf83d506da 0x200c28185c9053e 0x17841f640078f1a 0x8dc0ed819b043a) (w 0xdb427885fb000e 0x1e3c68285053e 0x47411f819b0bc9 0x1d6c32484bd0ee6))) (q (q (w 0xee40e284c517b2 0x12643f4873f07f6 0xdb42fd880d09c2 0x15442f987b480d7) (w 0x1d6c3708333009a 0x7140e7851f15ba 0x1fa43d0873f0376 0x11ca026c3890a06)) (q (w 0xe7a057c24d0836 0x1e2c13b827d0cba 0x203c00287d7053e 0xa8c356875a83b7) (w 0x1c0a0f6c29f0f16 0x2243fc880d015e 0x13c489892700fa 0x9b43b98b890f8e))))) (q (q (q (q (w 0xa8c0f682a10eb6 0x67c0ed829f0f16 0x9242b9419f900e 0x3c422641db837e) (w 0x926126880c83db 0x11c3ad819f04e5 0x926381824904db 0x9c63ad81c5100d)) (q (w 0x1e2c39180ff18c1 0xd5440788490522 0x203411f877304e2 0x67c03f85f10492) (w 0x30b207fc04704da 0x9263f4873f0566 0x92c136c3510a21 0x92416085230a4e))) (q (q (w 0x1fa439f828104fe 0x303434e4249833e 0x131c124878b17fa 0x92613e84e101fe) (w 0x2f407f87eb0a5d 0x3fc01681e684e3 0x6d40dd81a084e7 0x3fc5f9804504e6)) (q (w 0x203c138878b008e 0x1dcc11f821e808b 0x2f645d98649023a 0x26bc39a81bb098a) (w 0x250440680ff033e 0x9ce400849907e6 0xdb4278807d008a 0x9c43c5880f033e)))) (q (q (q (w 0x2e742698b86808b 0x5a40da81bb0a46 0xc9c2768a3f02c6 0x25043f4873f0706) (w 0x140c45183f31322 0x203c0cf807f0d52 0x15407f41b581fe 0x6d41c48272850f)) (q (w 0x1f44008045050e 0xdb4278880f101a 0x1160cf82710f16 0x6820dac243043d) (w 0x9c43c5880f008e 0x9cc0dd80dc84e7 0x3fc022804f01fe 0x8fc4c48772808b))) (q (q (w 0x67c0d083950376 0x1e2c407828501fe 0x9ce20d86a481bb 0x1e2a103c20711ed) (w 0x3fc0cf85ed0336 0x2c52143c23f008e 0x16dc44742ad872e 0x9c406e880c8583)) (q (w 0xce457f40dd808e 0x2ee21380bb1746 0x11c0cf806b100d 0x2fec2a9804c84e3) (w 0x2644035823f012e 0x201c407880d0d32 0x11c0cf807f06ea 0x1ae40080dd0ff2)))))))) (q (q (q (q (q (q (w 0x1a6414382490729 0x67c03f85f10cfa 0x37424b87f9008e 0x203411f880700d6) (w 0x136026827080d7 0x8bc2e181d9186e 0x2c440e482350b16 0x1cfc14281a10336)) (q (w 0x167407f81a30fd2 0x1141ba899106da 0x11c407880d0b32 0x1dcc403807f0be2) (w 0x12c2022c19f00d6 0x1e2c4fe8801009a 0x3fc4068599008a 0x17c44078497008e))) (q (q (w 0xdd44c8807f0cfa 0x1160cf80dd100e 0x38a023c06f0d41 0x2694134404d80f2) (w 0x271419b86f280d7 0x8c4428406f8df6 0xb8c06a8935023a 0xdfc11a86fd0e0a)) (q (w 0x214c03787010636 0x236c040841306ea 0x1bf421186fb0de6 0xa2c25d406f8e0a) (w 0x1bcc211806f05fa 0x1bbc2d086f680df 0x15241e7829f000a 0x1e638280450e0e)))) (q (q (q (w 0x1418d8c0b10a1 0x315437b84830e0e 0x2714213841300f2 0x1bf403783670df6) (w 0xbd203cc7010e0a 0x23bc2c583ab0b82 0x319206ac5490322 0x7fc06a861308b2)) (q (w 0x1a3437c86f10dd2 0x356268814900da 0x142c477860d03f5 0x3542bd857908b2) (w 0x152437c86f10dd2 0x1b4346807f0d52 0x12ea06ac4d10292 0xe9420185310912))) (q (q (w 0x15a406a86f71372 0x1fc03686990d1a 0x104c0228549064a 0x138437d89c5068e) (w 0x1c043828079095a 0x10f42018a9881ab 0x108c21386fb01aa 0x14e203cc70700f2)) (q (w 0x1e603c80d58906 0xdd417188c1111d 0xd6a06ec38f10ca 0x3761ba80dd1322) (w 0x12ec17184ff1439 0x23044c880930912 0x1c0401c8375065a 0xd7c02240398e0e))))) (q (q (q (q (w 0xc7430986a9074a 0x140c22e8291159e 0xe406e86c28127 0x271421380930dce) (w 0x1bc38284230df6 0x1c04241848101aa 0xe603c86ff0e0e 0x24e5d183bf0175)) (q (w 0x11405dc5490b3d 0x24c37782850676 0x35438286fb138a 0x1bfc383870108f2) (w 0x24e01c86f700f2 0xc9c4e684890e95 0x2ec0228867077e 0x1bdc049828d0522))) (q (q (w 0x1c1c38085030072 0x1c1421180d508f2 0x301201cc0790dfe 0xe3433e82010aa2) (w 0xee403f8445079e 0x1be437886e90a06 0x1bec4e283470826 0x131c03c806f0dfe)) (q (w 0x1c1c01c86fd0e0a 0x217a01cc0d50e02 0xa8437786ed1712 0x1bec3e0406f853e) (w 0xdcc30f837880f3 0x1bf2049c6f3071e 0x1bfa06ac6ed0802 0x1d9458384e5119a)))) (q (q (q (w 0x187c33e81a9052a 0xdb41b9807f0ba2 0x23c379838f01aa 0xec01580510052) (w 0x71403780e301c2 0x1b0c38080790dd6 0x24a06ac0bd142a 0x24e05e80db00a2)) (q (w 0x7140378a5b06a9 0xfbc38340db8e02 0x1bf206ec06f0e02 0x37437989b30c5e) (w 0x58c01881810dfe 0x24c5c686ed01b6 0x285436180d501d2 0x1e437581c5017a))) (q (q (w 0x1e603787010072 0x1bbc38083fd0e0d 0x1e9c373409380f2 0xf40f38aa50d86) (w 0x1bbc03787010126 0x119400b409380f2 0x24a00bc72b0032 0x4e43834093899a)) (q (w 0x1b9c1418435008a 0x29c05f80b10dee 0x1e437786ed0126 0xedc22e87068127) (w 0x73c5a885f1118e 0x1b0c1d286f70dce 0x1a7c20680bf0162 0x1bbc049808f1132)))))) (q (q (w 0x1e601c870100f2 0xde407484d50c41 0x1a82049c08f01c2 0x230426281ab0e66) (w 0x1bf41ba858111ae 0xe3c04986ed0802 0x1b0c37986eb1342 0x10c028804f004e)) (w 0x1c0401c80790076 0x2780de 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,8389353535),(3,8633913964754291793975),(6,1753174),(8,4464621029225822404656),(9,85772108693537),(10,981834202763419673),(11,73450766964293001748865228),(12,1094496220117393614),(13,534855084113614949259534344336),(19,14429650968),(25,1067464173972308110),(30,11677450286),(34,1982578),(35,34155991682703462462791694),(38,6936786507619185672344),(43,1490998),(52,52174511276858908223245567086349860904),(53,11142481997694742421518),(54,3440702),(57,837755302798901281),(58,247607957310063223078939590662),(59,112163609231406),(61,534854176828936409132123234454),(63,3383358),(64,639039),(75,66524144861216),(78,12416393279),(79,15638003893),(80,7859263322892843270280),(84,129207784546474),(87,36574175471421785496559638),(91,118207768830094),(93,37783396492999086156791868),(98,11745362077),(100,4612194984015730008106),(102,1035927977369919527),(103,66498742218954119836795020),(104,37783396492986989851140125),(107,96720965439677298788204576),(108,968376736504094875),(117,4243165518152533000218),(122,102814874517649),(128,1072111691360831840131811246127),(132,203417369329699),(134,14905419600110310195234),(144,15772434607),(145,886401642303803698613202640937),(148,133054732345422),(149,10846928735012546469894),(150,133603213631566),(151,3367551376800435427685103380448792050972033058),(153,1540279456911474758),(158,1035927981598785678),(159,963884131993116827),(161,3367551376800435435113348226649338853659590690),(162,963870386554093720),(166,11806735896395181842464),(175,127008761127078),(176,1908873),(179,113811198754843),(182,1286289),(183,1342130966160048171),(184,1342130966965354539),(185,1058459724167897239),(186,6899884020519520125078),(187,1058442131310518414),(194,856711332602670283501880361034),(198,2329668603827925542803029412029136331589442111276283396130),(201,1026919682966642856),(203,1058470170803470504),(205,1441220604195176480),(208,68723436552224),(215,11745444006),(216,1094477526070411414),(217,981870490875019297),(218,93696215411453014768295958),(224,13577348635934796931113),(227,279805581928444819058503049233),(229,11806461176816637050897),(232,1414163272303001626),(233,1540279456911376406),(234,12550791325),(235,15637995687),(237,279249018171949081),(238,1794193),(241,93694961032858202682998803),(243,11745312913),(244,1540278906820018198),(245,2312442301262406305528384630046738),(246,30789479899153),(250,1540279456911474710),(251,8929264565456276480169),(258,126034796609696959604080660),(259,8523229028602338467990),(260,103915862720668),(261,8966135553749580988598),(264,37783101309053563033591825),(277,828762946816860199),(288,601708682897674255939212263575),(290,963872585643925562),(295,34155954825249060804501518),(296,1094492919233421465),(298,14429921343),(300,8929278100994103042111),(303,7600743172038122463310),(304,13577348635934461648913),(306,1414163272303001642),(307,1414163272302936090),(308,11142315338119512449038),(309,32438948806682),(310,2515288693821595278891962281033762),(311,8486484154293007827007),(313,12618117929805699014681),(314,846774597889949754),(326,1277980),(329,1558295504352788506),(330,1504246261309063182),(332,73148646149317538956542123),(333,4243233078742872473638),(338,8486322008206566809616),(339,12618090910408166268998),(341,1035941725963935904),(342,129206509478086),(343,3383355),(344,62126433886240),(352,3948013103325702045758),(361,12416557119),(366,463901001343385614),(370,8486331036855090684078),(371,11806425148020893351983),(372,1504246261309063238),(374,11745362070),(375,8486484154293007597631),(377,100617260572735),(380,1053944570674798635),(385,1286294),(386,481917599077490714),(387,1504245711217672206),(390,1657386792259280913),(394,1053921485226065969),(395,111229809129352856005836879),(396,102264782405689),(399,562984041503260701),(400,8966176092744169758924),(401,1393961290351289868872409633420785229786054690),(402,4612231017210124419128),(404,1089992070801309908),(405,279253966913945622),(408,7708107968795989421022639668297784),(409,37783396497502685851615294),(410,100616052613262),(414,14698152078),(415,1058471271926030543),(416,11142297321521979711530),(420,1630361895557537869),(421,1094498968896454834),(425,11806735945873339318304),(426,34088887386144),(427,12282183833),(432,133603280773303),(433,118209782366271),(434,11806479219253095694365),(436,133602944974909),(437,7708172341677700124820318760296474),(438,3539006),(439,11053877419088275192193349978912437587221630205986),(440,3407934),(441,3506238),(442,3473470),(443,940939013525403965817992208413),(445,14429659278),(446,1035941726299537583),(448,1090000317138518203),(451,2940987),(458,34088887451680),(464,103371275130819516299927622),(465,113260167282749),(471,102265386385424),(473,68723436568618),(476,4612194984016132833342),(478,522480785270915134),(484,12282232985),(486,32438814507037),(487,4464634545523806371902),(489,931043344219167655751412285492),(494,133605831123122),(496,8966144560948835467414),(497,1666464917665529957),(498,563013732344234046),(499,12483674158),(500,4612231017210392854588),(502,32989308665882),(503,37783101309046415067316241),(505,3473467),(506,37782879745444551734984751),(507,8523413693231168676015),(509,4612194984014522073136),(510,563012079788089376),(511,279249568330498086),(514,14429716633),(515,1441184320109936669),(517,125906699157562),(526,96722699465110240505495584),(527,32989308600346),(528,4125806661722910743014263376384913609589063714),(530,1026940026482163865),(534,1794255),(535,544997681010171936),(537,12550643862),(538,517946946456313882),(540,12148154512),(541,11585073225236054728730),(542,8966176092744169619654),(543,8929260026116077764664),(544,4169432578454475628561),(545,846820508149126327687409426454),(546,544992735422562360),(548,188030850195478),(549,134706080940236),(550,30789479956497),(551,1360149213027319846),(552,846824135369716858559388114966),(559,1558330689328922698),(561,765690009562366001),(563,3800425643785434152982),(569,299615645461891783584133873686),(571,1058470170870636714),(574,96722588789153246166351904),(582,194620672491619),(583,68916852234211894783967389),(584,194621209395299),(586,15705358563),(588,16242262243),(603,747786513489713412628992614414),(605,127008761389254),(609,1040455773099507878),(615,7383589410300383433029353218596896),(618,130872972157180921396854798),(621,71946493676244855658828510660783128590),(622,52174349017582079009859655311515041832),(623,15638003880),(625,34088887451696),(628,13960339606),(632,3547447),(634,15772115122),(635,1035941171509780551),(643,3121214),(646,10738704526),(649,133602676686911),(650,1089991520709853338),(651,995415926857171116),(652,15906472108),(666,1089991520709730447),(669,1040455773099180095),(674,32438814482449),(677,6973675500414187045006),(679,12765664862997775466522),(686,11806479219253901197359),(687,11142617080943813640206),(688,133605830852786),(689,79172890665007),(691,2434178864865948503441732438204450),(696,1094477526137757862),(697,34088618950688),(698,103367400792108542871592982),(704,508963937866727472),(705,3039294),(706,1751936541212688390),(707,1035945575932575886),(708,1769950939722170374),(709,14315123789751604543522),(710,963869287847886934),(711,1823994135250616326),(712,1842008533760098310),(713,15089887040847405711394),(714,128649974456375),(715,517967838720802866),(716,11806479223652149010464),(717,1932092074401251350),(718,3547451),(719,4612208498113751007292),(721,2809918),(722,3547417),(723,108202698242195238399959087),(727,14499591230488700059682),(728,508940846511808544),(729,522480784197009458),(730,14499591248083033849922),(731,2744382),(733,213862125977699),(736,3187043),(737,3186987),(739,64473683330875471024555292341729280034),(740,68726725247035),(742,120409141239978),(743,4462647634005372157630106764968076),(744,3547439),(745,10335035415),(746,3948044625223417815087),(747,2940990),(748,7708226811039945284971416212938800),(749,6973639401789924311054),(750,3449143),(753,12617998493),(755,1094498966547349654),(756,15772123323),(757,129361814882669232803545114),(759,1089991518964900023),(765,3547457),(766,50031738830877),(768,508940846780121105),(769,1441237646424006688),(770,8929264587446643253417),(771,2535581007851665260734022372622370),(772,15052993570294320398402),(775,100066027577372),(776,563012079787966481),(779,95668316520464),(782,56826525286097205461726660409856114694),(783,3514703),(785,1058448728716075162),(786,12550856879),(787,102266795671609),(788,13577366650333038239821),(789,1090000314990772378),(793,120960776274073),(795,11806461172968749006865),(797,127008761110703),(798,13208413754460270772294),(799,3416411),(800,129207784677578),(802,3514715),(804,1044962122311065775),(805,122408203798455938494070850),(806,13893189777),(807,133605092712631),(808,94016633266226),(809,8560329705972183711912),(815,517946396431958042),(819,199027308986435),(820,129207784562863),(821,3416427),(823,299615645461810701747874029590),(826,1058448728514674830),(827,120960977207450),(829,1026938926232289433),(831,13577366650333239574575),(833,113812004266150),(836,3506223),(837,13651153631026661179442),(838,3449203),(845,702640715096104976),(846,1062978719843836079),(849,8412557572458243481754),(853,120960977551547),(854,103366643802266),(858,1089973376687325334),(859,15772016806),(861,12214730809),(862,1040450275608510671),(867,12483526717),(869,12618036865563303231567),(906,783705504160907296),(916,14315123789751940145186),(920,886401642377635721902182555727),(924,927827290380279867),(930,481918149437284378),(931,8966158060200966676649),(946,1657386792527716369),(948,702645112874147868),(949,819754099772031033),(951,783705504160874528),(958,963872585039945786),(983,108203325476538537428508710),(990,34348856766669273864434039286932209923561584230434),(993,8634040080387332194393),(1033,1094495120471548102),(1035,95667176218673),(1037,196819561537571),(1041,3383655),(1042,118761685926041),(1045,3449209),(1046,6863017558368784269427),(1047,3088753),(1049,1094503917638443206),(1050,3383599),(1052,13872496542763753201752),(1057,10201014327),(1059,108202661326189092844003375),(1060,1441220604195110944),(1062,2028448957264014187371642338213922),(1064,12215058489),(1065,3481959),(1067,8966153550553756844182),(1071,95667712679960),(1074,1040456873416392902),(1079,1360113478899384334),(1080,34155991687202664580775968),(1081,14765744335),(1089,85769423659067),(1091,1441220604195176496),(1096,12483674175),(1099,10067517582),(1100,118209782169742),(1101,1396182408629731366),(1103,1810639),(1106,118211527385238),(1109,15772385499),(1111,10537320590),(1113,83572548304929),(1114,118208238665881),(1115,100065222270992),(1116,113811198836890),(1118,129758144454826),(1119,1441184870067208224),(1120,3481935),(1122,7627097172625338603273428251639856),(1124,3416379),(1126,1094503917571096746),(1130,120409074057386),(1131,3481903),(1133,125358554357967),(1134,11812593819),(1137,36574286084318489246892064),(1138,2629943),(1140,3449175),(1141,3383639),(1144,10469900349),(1147,1040432131183337622),(1148,3416445),(1149,13892845725),(1150,13893066912),(1151,113811266068650),(1152,98967590600828),(1153,11745362074),(1155,16309330098),(1156,12617998514),(1158,120409073827982),(1160,11745312918),(1161,12550791318),(1163,113811198787734),(1164,1094504467595583658),(1169,1896072624640409638),(1171,1040432130981970062),(1172,7896143326083057901743),(1175,1035930179346415677),(1178,13208413754460270542886),(1183,34760417753075723381891134),(1184,3481969),(1187,15906513068),(1191,118208037339289),(1192,1089991520709894331),(1195,37783101309056862441259068),(1198,103366643761203),(1200,1544801199621603384),(1201,102816753819802),(1209,120960977617083),(1212,13208332681418425950255),(1216,15772434575),(1220,127005875372207),(1221,13651108582383788974135),(1222,11476926618),(1224,3481963),(1225,1094503917571113162),(1232,11678122033),(1234,9664077871),(1235,14020088508102268911676),(1236,8966144558749409992854),(1240,3449191),(1241,1040449725315760270),(1245,11812593824),(1248,120410617782426),(1250,125358889951436),(1255,125359158419656),(1257,113643639274792352479641625),(1262,1053955570891857998),(1265,1035928531555958934),(1268,1094478076094898330),(1270,113261912113209),(1274,1094477526070509718),(1277,1094477526070542490),(1278,129207784399023),(1284,111829881506892948957519927),(1288,1094503917571063974),(1289,10335953038),(1290,1261713),(1291,134702859387036),(1295,10738581531),(1296,13651153631026661310546),(1298,93468153200689),(1302,10738647067),(1305,127007620407462),(1306,1099011915513651410),(1307,14765744338),(1308,11806479191216153165853),(1309,120409141239986),(1311,13356005721448725102666),(1312,126455515504777),(1314,13960339611),(1316,109963579097225),(1317,810743601982406719),(1320,9003105606939157643476),(1321,1099011914909311159),(1322,113812004118673),(1323,120407261945998),(1326,1396146674501828630),(1327,1094503914618151066),(1328,1058470172011749578),(1333,117659959304343),(1338,13892796566),(1340,13892706350),(1342,10335993889),(1343,3514711),(1344,282280555164959807612756787240),(1345,73450729886136926427529384),(1347,120957017759892),(1348,65288783422209257534333078),(1349,120960977158287),(1351,13872987473606244515896),(1354,14698545359),(1355,1040455770951762088),(1356,8966176092744169717970),(1358,113809990828177),(1359,1026942225773961431),(1360,129207314825403),(1362,10537353358),(1364,8929260079450915717270),(1370,1058466322848276625),(1371,1053944574902657067),(1372,13960339627),(1373,12550643854),(1374,113810192154769),(1376,1094504467595583690),(1377,120960977658039),(1382,972895730301067417),(1383,14020088508102268911645),(1385,129207784571087),(1390,15089945614031377539106),(1393,127000640020519),(1396,1094503917638443174),(1397,101167352037529),(1398,837748699420827695),(1405,1094503916765667511),(1406,120409073909910),(1411,1089973926376063130),(1415,129206576603278),(1416,11806479223655571611689),(1419,13624410257),(1420,13893157024),(1426,12618090910408166268950),(1428,3652689537967054798854),(1429,36574175471422334782791712),(1435,6899906535768877908119),(1437,1094498968359354550),(1439,96218408771726),(1440,1089973926376104090),(1442,1040432681274695830),(1443,810742502202146832),(1446,1040455772025569454),(1448,1441184319573041169),(1450,15906611372),(1453,8523413693780991590574),(1458,111829918476942290041921591),(1459,129206173646957),(1462,11437499272096421175334),(1465,121510666354899),(1466,1040450275608436886),(1469,1058472370632253582),(1471,10268885134),(1472,12282175630),(1473,118209782341786),(1476,118210050842799),(1477,1491007),(1479,12617998496),(1480,1925349),(1483,819754099772031039),(1485,125358554357905),(1486,13577348635934797389872),(1489,990912328639144093),(1490,1053944575707963435),(1491,8523413685532976595112),(1492,6863017556719449718934),(1494,837753099548024890),(1495,129204428857489),(1497,11812593830),(1499,1040450275608486038),(1500,129207784521915),(1502,73450914556265487358607560),(1503,13208386729564038815782),(1507,1035941172315086919),(1508,127008760987814),(1510,126452159619177),(1511,100616052621465),(1512,14462490573459618586630),(1514,11745280145),(1515,810742502202245148),(1520,14698152081),(1523,1026942225639727261),(1525,16242221173),(1526,1089970077414260853),(1530,133049028092016),(1531,981870489063325789),(1532,11437499272096421175318),(1533,13872496542763753201720),(1537,842273747780321437),(1539,118209782218897),(1540,103367622207080622914215958),(1541,14429905056),(1544,827013467077969007503118884911),(1545,1040432681274720431),(1546,69823878640316744065187990),(1548,4192710258614144095408718211193115768867061794),(1549,1040449723772100783),(1554,8486430115490425069607),(1557,1035926881885814886),(1559,1035927977906790439),(1561,846779545692618803),(1566,11806970107764993884208),(1567,1099011913835569335),(1569,8043618171438351753274),(1574,684613671330717783),(1575,8486466127797655748697),(1577,1058472370632253615),(1583,11677859903),(1587,96217536315537),(1589,8486340044054076768371),(1594,126458200187035),(1604,1035946125889749175),(1605,102816284008602)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xffa01cca110089 0x1722037c41f056e 0x20c3b840798a02 0x5437b40938e02) (w 0x560e981e9075a 0x240a06ac68d0841 0xe3c0e340db817e 0x149c15c844481bb)) (q (w 0x1fc33e84d1071a 0x92c30385d881ff 0x182456e82bb048e 0x526002878e8273) (w 0xeb40cfc5490779 0x116c28483e4838f 0x79411b84dc83f7 0x24640224201828e))) (q (q (w 0x9c61df80448493 0x1120f7c1ef0089 0x14fc02242878a82 0xae62a180448517) (w 0x1262168c4930089 0x14f402242f58a52 0xc2e29483c48613 0xf0a187c3bb0089)) (q (w 0x14a41e343118a52 0x7c60f880448637 0x11218ec5130089 0x27d4022432f94be) (w 0xce654c8044866f 0x11219dc8330089 0x2b04022434787ba 0xd6e4098044869f)))) (q (q (q (w 0x112194c5290651 0x2a0c022435f94a2 0xdfe21e804486f3 0x1ad2105c20b0089) (w 0x264c022438d8a52 0xe662948b40872f 0x1121cfc5610089 0x14a45f543a7977a)) (q (w 0xeae2948bf48753 0x1121dac52917d9 0x15c402243b794a6 0xef661f80448777) (w 0x1121dfcb3b0089 0xd2c02243c387c2 0xf1646680448697 0x1121e3c5e70089))) (q (q (w 0x14a421f425184a2 0xf7651a804487a3 0x14d20fbc52903ed 0x14a422843e18a52) (w 0xfe64d4804487cb 0x17ba1ffc5291551 0x14a430244018a52 0x104632780448807)) (q (w 0x11220cc52912a1 0xd8402240198032 0x4a6294812886c3 0x1121c0c5290701) (w 0x14a414c442793f6 0x10ae57480448533 0x18aa218c9e90089 0x4b402244378a52))))) (q (q (q (q (w 0x6c60d88044825b 0x11221ec529160d 0x14a428a443f920e 0x11463a38044888b) (w 0x11222dc8570089 0xc84022436986d2 0x96629482588643 0x1121f1c52907c5)) (q (w 0x2bec02242418482 0x5e00b804488e3 0x1e22022c8170abd 0x5ac22744759106) (w 0x11e63bf87d50fa6 0x9ec02781d50a95 0x75605e817b04f2 0x1174144836b04cd))) (q (q (w 0x5fc09e42678156 0x2c4488413d809e 0x9c076828c84f3 0x3a4062808b0513) (w 0x1d3a176c0e905da 0xdae3af803d000a 0x52614f81490efd 0xf9a22ec4c7177d)) (q (w 0x11e608e813708f2 0x194a145c3a50515 0xb444fe448193fa 0x124e1d685b28907) (w 0x1f6224bc2a10655 0x1c6a24cc7250156 0x10f2258c6fb01da 0x2f5a259c0bd131a)))) (q (q (q (w 0x1c92264cb4701de 0xe62265c6e301de 0x19d417a4399817a 0x1346126844c899b) (w 0xdca269c23f0579 0x4dc34144d78b36 0x29ac48143998732 0xfda26cc913017a)) (q (w 0x13c26c8137099a 0x2aec10443998732 0xa642e688d507c2 0xdac1c0839906d6) (w 0x141c4d343998732 0x105c11c818c87ef 0x126c1e78bfb082a 0x20ac26387990e6e))) (q (q (w 0xdd44a0837111f2 0x48e03689b10246 0x6363c181d50079 0x30419485170d59) (w 0x2e2425583b705be 0x292c14f8783094a 0x45c08c8113172e 0x1f3c00287f28473)) (q (w 0x9f405d42398472 0x7645c887e31212 0x1fbc1da87e70b66 0xedc3e7858d075a) (w 0x240411c84a50956 0xca608c81170226 0x9f414885e30519 0xd540748c0a8937)))))) (q (q (q (q (q (w 0x1f9c0e2849b099b 0x714266449b8472 0x240424d8328899b 0xf408b81190226) (w 0x2d1a194c23903aa 0x46425880f102da 0x126e37d81170226 0xd7a26ec2850fe5)) (q (w 0xd7e16f84ab094a 0x11640f087bd0af1 0x16cc41588f90be2 0x1b41b8807f07d2) (w 0xeb411c87990e6e 0xd7c48083b50fce 0x13743e7858d0fde 0x46408983290f06))) (q (q (w 0x9e438d41e1822e 0x2f5436c81cf0a8a 0x137411c84cd007a 0x11663c187e7011e) (w 0x1f9a0f0c32903c2 0x4643b54329838a 0x12ca266c1170226 0x1fcc4e986fb01f6)) (q (w 0x1fbc036882b099a 0x16341af823903c2 0x12ce0898119022e 0x21c2a681871651) (w 0x138c056814104ca 0x7945fc8b651412 0x1e0c26e843516da 0x1f3c2c6835f0966)))) (q (q (q (w 0x45c08c8113099a 0x1a341b6859d09e2 0x7843b687ef00da 0x10a441240ad8472) (w 0xb64214801a8283 0x73c3f3401b8226 0x6c37d80f10ae6 0x8e407b816d0db2)) (q (w 0x4640898257099a 0x63200dc0ad03c2 0x1b642648637080e 0x8e408b81190226) (w 0x28e43f941878e36 0x7841b685fb099a 0x63600d871b0472 0x12c4214808b00f5))) (q (q (w 0x6c0c380fd031a 0xb7c1b685fb015a 0x44c12b84cd0472 0x7843b687ef0232) (w 0x1e0c26e83948037 0x1ee3f7823f0472 0x75401e8329012d 0x1ee3f7823900f6)) (q (w 0x226414e80290b99 0x45c08c80c10866 0x1db422c808f0036 0xb7c18840ad80f6) (w 0x6362348ba2830f 0x12ac1db818712e5 0xca418f41e1894a 0x45c08989010472))))) (q (q (q (q (w 0x61c0c6871b0232 0x1db425284ab076e 0x95e00d80ad00f6 0x1a743f183f70fcd) (w 0x78422b8257007a 0x61c0c6871b0522 0x12ac25283b71202 0x2b400d82390952)) (q (w 0x1db40898119022e 0x2ad43d6418780f6 0x117449a87e305d6 0x4740e78b470fde) (w 0x8d44d8882d0fce 0x30ac1ca806d06aa 0x8e425384a50c92 0x137403d876d0036))) (q (q (w 0x45c056858d0f06 0x1ee0c381130232 0x1ec01e832906a9 0x61c3c184dd0472) (w 0x137411c835480f7 0x79a056c1870f06 0x73c5a383ed014e 0x2b4194803d0fce)) (q (w 0x137403d843f03b2 0x46408981870f06 0x34a03dc239022e 0x31c229871b004a) (w 0xfb405380e908ae 0xa5c0ec84dd0b92 0x12941db843f0f06 0x1f8c281807b0956)))) (q (q (q (w 0x46408b81131202 0x3062012c01b0fce 0xccc1258247082a 0x1e6439b856b079e) (w 0x131c11c806d1056 0x76432884f8815b 0xedc21f80250f06 0x1f9c3f780ad0752)) (q (w 0x12a425584a51202 0x44c08c81170b1a 0xcac03e8afc804b 0x46421f81d903e6) (w 0x48c3f340ad8eda 0x13343f780ad076a 0x3a411c80250eda 0x163400d890100f6))) (q (q (w 0x960898119022e 0x4745b684d90f05 0x1db426684bd015a 0x129401287df0c92) (w 0x1ec074801b094e 0x9611c806d0bba 0x9601282ed00f5 0x138c13e84dd0815)) (q (w 0xca403d80e9099a 0x9611c8025007a 0x44c08c8be10991 0x1ec074801b022e) (w 0x2e45e7849a815b 0x6c056807b01d2 0x106418d401b804a 0x7d2012c367025a))))))) (q (q (q (q (q (q (w 0x16c43c4407b92c2 0x2e61c48010815b 0x31e20484851631 0x31c069c8730635) (w 0x31e00d88db07b6 0x7cc089c4b9073d 0xb463a84390372 0x22e405e8b191376)) (q (w 0xc3c02a839d090a 0x15600d88db018e 0x29fc0f482e31631 0x1f41b3808106e6) (w 0xc3c0068485074a 0x23f2063c01b11b6 0x7b43774117890a 0x4664218bf90d9a))) (q (q (w 0x13c408c808b01a5 0x20401e807d06da 0x15408b805706ce 0x236c1ed80c7073a) (w 0x102453540558036 0x144522838501c6 0x24a438a405580aa 0x2a9416b80e90d8e)) (q (w 0x29141e080e3142a 0x20454a8051004a 0x9602a808f06ce 0x38c09f80130e29) (w 0x23f454380510d8e 0xe741b38081090a 0x6c46d83db07be 0x154044808f004a)))) (q (q (q (w 0x1562238b72804b 0x32063c23d0ae5 0x1f4171840903d2 0x3cc06240d3874a) (w 0x4661858018822f 0x1092091c01b05c1 0x6c4e241878036 0x78600d8864831b)) (q (w 0x46a0f4c01b0671 0x6c1bf411b8036 0x95e00d867a8473 0x305214bc01b1735) (w 0x6c1e1429d8036 0xb7e00d83f885b3 0x2f9a170c01b139d 0x6c24742ed8036))) (q (q (w 0x64e00d81928617 0xc82194c01b0d45 0x6c19f43218036 0x5e00d80168657) (w 0x6d200dc01b153d 0xf542b341b58106 0x167c1fb839506aa 0xb241658a208673)) (q (w 0xb1c2ea83e6867f 0xd7e3bc829f0596 0x9635e8025176d 0x20c07280fb0de1) (w 0xa14269437f80fa 0x66c1008848873b 0xb2c4c54201850a 0x67a1d4c5830592))))) (q (q (q (q (w 0xa4a0cfc2c90596 0x59e16482c702ce 0xb1409385d70969 0x25e21dac79b0596) (w 0x226a1e1c2cb058a 0x28fc3d243e792ba 0x102e1ba899107f3 0x1e7c15482cb058e)) (q (w 0x1e8c0cf87a4882b 0x10963a482a90833 0xd0413e816307cd 0x17ec2e884f105ce) (w 0xb14093863d0cc6 0x1e7c0e282a90596 0x20bc2b54435847e 0x162c26282030a46))) (q (q (w 0x1e5c08e811f0856 0x18a101c79f0e5e 0x10ac329814f02a6 0xe2402c84c50d9e) (w 0xec4a085250a46 0x8541f381ab0bbe 0xb443cf81c50552 0x1e6c124850101d2)) (q (w 0x7aa0a7c749086a 0x177433e821b0382 0x80c0a785cb106a 0x9240b885010b86) (w 0x1cbc3cb81630312 0x71412d82a90006 0x10d43cd823f0f3e 0xe13e87490f3a)))) (q (q (q (w 0x194c37881511511 0x131420980950856 0xa1c2a3856b0ada 0x87c10d807d03b2) (w 0xb443a482a9042a 0x53e2ee882b01d2 0x10ac26288c50f49 0x20ac33e814f023a)) (q (w 0x5463cf85cb106a 0x29410e80950de1 0xf7414380d303b2 0x15ac2b785470826) (w 0xb4441585dd11d2 0x18c367409581d2 0x1a04293838900b2 0x13140b0815b012a))) (q (q (w 0xe42158bc902be 0x69c0d4811d0076 0x714154800302a2 0x1e6c168823f0f3e) (w 0x1e743a487a3086a 0x58404a400381d2 0xe4215815f098a 0xaec2fa814f023a)) (q (w 0x1e7c0e282a90006 0x10d43cd82d1047e 0x10bc3ce87490f46 0x10943d187490f3e) (w 0x1b3a001c749082a 0xec01f80a71426 0x230432283070526 0xb143ca837506e6)))))) (q (q (q (q (q (w 0xf0a02cc2c9058e 0x82c168879b070e 0x1d24154821500b2 0xc1af879d0ef2) (w 0x1de43a482a90752 0x225c36740598006 0x1f4183803b007e 0xb141ba84d71182)) (q (w 0x1d2415482c9058e 0xcaa02cc0590f26 0xaa41b9406385a2 0x2d6a04aca7f0e92) (w 0xaa410a83b505a2 0x109402c87910e92 0x296001835f0f3a 0xcac3ca8a2d0525))) (q (q (w 0x19141e1879b05a2 0x3ec1f9837310a6 0x112403e80830de2 0x2543ce80a50f26) (w 0xb24163835f084a 0xc3bc87490552 0x1e8a001c0590f22 0xb1403689b10c7a)) (q (w 0x2043cf80598596 0xea204ac79b06ce 0xa7c02c40a5853e 0x1663bc879f0f36) (w 0xec28d86750ccd 0x12d418382e9023a 0x26c44608991095e 0xb1c162806d06ea)))) (q (q (q (w 0x1e7c3cd80030596 0xa8402c80950f22 0x256150837280b3 0x29c14980c30f29) (w 0x34e16482c70c46 0x34c0a7c40b0f39 0xa843cf82cb058e 0x34e00180950c8a)) (q (w 0xb2c06981d90b2d 0x1de2069c2a10592 0x632052c0d3014a 0x2a9438840d3855a) (w 0xb1c14980a70156 0xdfc22441518592 0x5443ca820b0f26 0xb4404a864514fe))) (q (q (w 0x16405284830ef2 0xa0a8c2150006 0x16405282d10cd2 0xc1c01d81508007) (w 0xb1c16280030f22 0xb1c0a780950c3e 0xe150879f0596 0x9c40c680bf1381)) (q (w 0xbec1708a3680b3 0x166138805906b6 0x256168834514c1 0xd143bc8079069d) (w 0x25422b87a508e2 0x1e7a03cc0030ec6 0x11a43d2836912ae 0x1d8c16582c708ae))))) (q (q (q (q (w 0xd7a04ac79d0006 0x2fc2298031084e 0x1e740018763012a 0x1f419b407980f2) (w 0x23a41f984490ef2 0x1e7451f866d1322 0x1e7c3d2863b05a2 0xb1c02c8079026e)) (q (w 0x16600187630596 0x18f432d866b07f1 0x1e7c16582c7058a 0x1643cd879d0f46) (w 0x5f40f888d480f3 0x18f442983f30ef2 0xb143cf80790f46 0x1e6c00187630596))) (q (q (w 0x175c31e407980b2 0x1e6c15182cb058a 0x16403c87a30e92 0x83414e40598f3e) (w 0x45447b818306c2 0x117c0d8407983de 0x135c1b8807d0c7e 0x1d8c16482c7058a)) (q (w 0x1643ca80050006 0x1e6c168879c812b 0x214c4c8863d147e 0xf1c05382930c86) (w 0xb2c16382c50362 0x1d8c0f8879f0592 0x1e543d287a30006 0x2543c9808f00b2)))) (q (q (q (w 0x25600187630f4a 0xb3c16285a30c39 0xb34000872f0f2e 0x1e5404a8779053e) (w 0x117c1ab400180b2 0x106c37883710c7e 0x1d8c16482c70002 0x2543bc829f0006)) (q (w 0x1e4c3d180590f2a 0x1c4414185ea8003 0x9e405380e90c8a 0x23c5c180e502ce) (w 0x1643ca80950ef2 0xc3b180010f22 0xd7a029c79100a6 0x2e43cd40a5812a))) (q (q (w 0x1e741a189b30706 0x2543bc829f014a 0x7143d180010f22 0x1443cf80530e92) (w 0x17ec5a840018f22 0x1c443678647039e 0x29c07b80fd0526 0xb1c047889901ca)) (q (w 0x2543bc879f0592 0xc3b180590f2a 0x18fc22f80e680a7 0x1e4c26b837100fa) (w 0xb2416382c500a6 0x1e5404a8779053e 0xa7c2db405380b2 0x4029803b060e)))))))) (q (q (q (q (q (q (q (w 0x2543bc82c7058a 0x415184188003 0x106c37840538e92 0x30453f83570266) (w 0x1419f87950d1e 0x1e4c00082c9058a 0x14c14f87791712 0x1e940cf80030ec6)) (q (w 0x7a2000c0010f46 0x4845a640038782 0xb5c0f4400585a2 0xb5c11c40538472) (w 0x8a4225828680b3 0x14c02c83c1081e 0xb4412480a90642 0xe5a002c0050072))) (q (q (w 0xc426f805385aa 0xe419d8155000a 0x48c17d8002800b 0xe00282d10152) (w 0x43c26f8343074d 0x92418780398a32 0xc16b80a9078a 0x12041df405985a2)) (q (w 0x10345e484df0452 0x92428c8039021e 0xb5c0548321078a 0x1641688003068e) (w 0xc018834e8007 0x13cc16d83968073 0x194a02cc0030072 0x256168811103de)))) (q (q (q (w 0x2540cb813503e5 0x2ea204ac2d10856 0x75c26f815f0222 0x2e9a052c2d1012a) (w 0x2941cf83c70222 0xbfc20481210302 0x13cc00282d103d2 0x1602c80030072)) (q (w 0xc01c84f300a5 0x48c1ae8ad28007 0xe4001800505a2 0x18943c4400380b2) (w 0xe60768406800b 0x14e091832116e9 0x1dc4404839d0f11 0x27c04a40599016))) (q (q (w 0x44454b409583e6 0xd640bf8095073e 0xc3c02982d50152 0x103204ac2d1077e) (w 0x14e1908053061e 0xb441ac8bb90129 0xd3c4c0889900a6 0x14c054802d0062)) (q (w 0x17c40a6405385a2 0x16c204ac2a300fe 0x15a04fc7b313da 0x235c0d58c2f012e) (w 0x183a052c1c506ea 0xff41b2878d1576 0xec02b842f1022 0x1fc2f885b1014a))))) (q (q (q (q (w 0x40208584814b 0x58c12e82748083 0x7f43948041035a 0x86c04b81d900ce) (w 0x33440486bb043e 0x2943f2873d0ee2 0x235c03685dd013e 0x10604a827d06ea)) (q (w 0x1dbc033c04b112d 0x33435d821f00fa 0x1dc40d1806d0bba 0xa7c0028c5e814b) (w 0x52406d8890800b 0x15bc417830c8153 0xa7c3c68319098e 0xa7c12240b98102))) (q (q (w 0x44405c87888223 0x3f4366878504aa 0x45614f80a901f6 0x23c00680af0f11) (w 0x1e1408a823100fa 0x3ec37782a10ec2 0x45614f878d0152 0x208c20782e31269)) (q (w 0x104c088867d011e 0x47426380b9061a 0x1e14040878d022a 0x2a407e86cd01f6) (w 0xa8414f8761000a 0xf5c1a6884c822b 0x15b40c883130296 0x26c04c84eb09de)))) (q (q (q (w 0x16944c886990586 0x18e431a88eb0bf6 0x1e0439681f500f6 0x6ec3c3878d01d2) (w 0x44400681f902c6 0x122403c807d0152 0xd9c59f88990986 0xbcc18c86ef0102)) (q (w 0x13c493819303de 0x4dc35b82591766 0xa843b081151122 0xae203cc001053e) (w 0x304c1078079074a 0x249c12c819303de 0x4dc02786b71766 0xa8414f8761022a))) (q (q (w 0x11540a440799122 0x13c4938b3f0062 0x224415087610262 0x1203dc29f00f2) (w 0xc64006877d08e6 0x8c403e8089011e 0xa843b080790262 0x1e1414f878d1122)) (q (w 0x2e41d74099853e 0x1df400280a9053e 0x1e1404c825304aa 0xa7c3b0807900f6) (w 0x55c5d9407b8542 0x1d8444880790262 0x14ea04cc2a1053e 0x304c60d81f70612)))))) (q (q (q (q (q (w 0x4c403d8099022a 0xa7c3b0889100f2 0x11fc22940798542 0xa4018836b067a) (w 0xa8c0f884271826 0x1da03dc079017a 0x66416b82db1312 0xe64188831b0802)) (q (w 0x1de03c82a300f6 0x1d74415824d13a5 0x2b3c04486af10be 0x1d5c22b870b121a) (w 0xe0451b830b07c2 0x1dc0bc836b0ebe 0x1d3403c8399021e 0x1adc12c407b8546))) (q (q (w 0x46a03dc07b026e 0x2f41098b3702f2 0xeec117813506c2 0x1dc03d83bd03e2) (w 0x1203bc00500f2 0x115c27d87570422 0x1aac364819d0e16 0xac02184010616)) (q (w 0x36444c836b0ebe 0xa7418e810f02f2 0x23c605836303aa 0x1e4151808100ee) (w 0x43c065820880ef 0xbbc09d8ac30802 0x754118845b01b2 0xfac0478c0b06c6)))) (q (q (q (w 0x243203dc07700f2 0xa8c1b5807907c2 0xa6446a409980f6 0x198453f85750e9e) (w 0x13d43ab848b096a 0x43c04c807d0452 0x1d3417580790276 0x1dc151875500f6)) (q (w 0x1204cc11d0102 0x1f4044885f015e 0x1d3404c82310eba 0x1dc151875500f6) (w 0x114c0658a1680f7 0xa401883b701c6 0xcbc1378427092a 0xde41b0810f017a))) (q (q (w 0x1de03d807700f2 0x1e203dc0791226 0x1ec11480771916 0x6ba03dc079017a) (w 0x1dc03c807b02f6 0x1ee151836a80ef 0x1e204cc0bd00f1 0x954151874d1226)) (q (w 0x894645409b80ee 0x1d3404c80790136 0x26e03b82550546 0x2040e784c7008d) (w 0x2a60bd8078808f 0x1b2407889a10585 0x28cc31c805f0bf6 0x114417182ff03a6))))) (q (q (q (q (w 0x9f408d815702ba 0x6c4218896300fa 0x8d404083670732 0x217c04d809904aa) (w 0x8c0bc8077013a 0x8e05482a300f2 0x6c434c88230e61 0x2bc263807d0ade)) (q (w 0x1dc11a80790102 0x1404d841b0132 0x26c20d80230eaa 0x1d5c03b809d10be) (w 0x2a415180790302 0x8e05482a30eba 0x1415180470c2d 0x8e0148022800b))) (q (q (w 0x12023c2d30731 0x1ec48680e10076 0xa8c3aa82eb0eba 0x9ec11280810136) (w 0x1dc03c80990046 0x17e13d8078800b 0x95415180470009 0x1dc04c8023084e)) (q (w 0x894489400580f2 0x1e4011807704f6 0x5d2002c0050132 0x1dc00282270446) (w 0xca2011c09900f2 0x17c1b58a3b032a 0x26400282230046 0x2e2c03c82a300ee)))) (q (q (q (w 0xdb2011c373000b 0x1403f4047800a 0x1de17e84ba80bf 0x6041e282d108ed) (w 0x1423a839480f3 0xaf40a3806880f7 0x142fd859d117e 0x1fe002837080d3)) (q (w 0x20600289a5018d 0x6a204cc00501d5 0x140d3409b800a 0x2a600281ac813b) (w 0xaea057c005057d 0x1410f40b9800a 0x32e002821a818f 0xc7a06cc0050441))) (q (q (w 0x1447140eb800a 0x4460028324821f 0x1b208ac0050665 0x141ba406d800a) (w 0x4c6000864a8237 0x1642099c0010b1d 0x430441358002 0x52600085b48277)) (q (w 0x16220a5c0010b09 0x1449f414d8002 0xf6002803c829f 0xee20a8c0050b31) (w 0x1414d4153800a 0x56e00283ce82ab 0xfba0aec00507d1 0x141fd415f800a))))))) (q (q (q (q (q (q (w 0x59e002835482c3 0xf4203ac00100e9 0x140974171800a 0x5d60028440825f) (w 0x420bcc00510e1 0x141a94011800a 0x35e00280d682fb 0x11f20a1c0050285)) (q (w 0x142b94183800a 0x65600084da8313 0x119a0cbc0050395 0x142cf4199800a) (w 0x69e002824e833f 0x18020d4c0050e29 0x141ca41ab800a 0x6be00281e2835b))) (q (q (w 0x171a0e5c0050839 0x140ed41d3800a 0x76e00285b083af 0x16020f1c0050edd) (w 0x1423141eb800a 0x7ce002833083df 0x7d600080050645 0xdba0fbc00507e9)) (q (w 0x140fd41f9800a 0x1be002806e83f7 0x600080050271 0x71a09cc0050581) (w 0x1402241c7800a 0x2ee00280ba808b 0x3fa0fec00505cd 0x1426b40ff800a)))) (q (q (q (w 0x82600283f68407 0x2b2105c00509c5 0x140da40ad800a 0x8360028338836b) (w 0x27a02cc00500b1 0x14020409f800a 0x29600280a48083 0x31a002c0050925)) (q (w 0xf4066804709e2 0x8f40ea80cd8ee2 0x3b4301420f8ee2 0x7b436f80f50e42) (w 0x83c03e81d5007a 0x17c2f88771047a 0x30e06182d883db 0x1c0400d801703d9))) (q (q (w 0x2f404589731382 0x5e0618271011e 0x3b445980f50e41 0x23c40d6401b8e02) (w 0x1c04404824d0866 0x17c200dc4290036 0x5ec06b80c380be 0x9f407e8b8e81af)) (q (w 0x1dc411e81ad0102 0x35c01e80818e02 0x1c042088771047a 0x40c0c2860281eb) (w 0x17ec13e803d006a 0x6b406b89a10c8a 0x1aec04b8023008e 0x8ca01ac8090ee2))))) (q (q (q (q (w 0xd40f882510226 0xbec3ff8123065a 0xe9420787d500a6 0x3d400d840d061e) (w 0x18ca01ac0170f66 0x6401a8301114a 0x3d400d840f002e 0xdf4052803c806b)) (q (w 0xd41b38025025a 0x6ec0db40358036 0x3bc39040a5807a 0xa5c36f843301af) (w 0x6207ac0e9090e 0xc3c01a80f5113e 0x5e00b801b081a 0x22ca00dc1d50079))) (q (q (w 0x22c05e8081142a 0x23c0ea803d002e 0x4645b94017802e 0x2062008360806b) (w 0x59a07ac7690e49 0x292405141038376 0x2861ec83df0142 0x28e0e1803f0135)) (q (w 0x1b1a089c8530235 0x240c08cc0bd0162 0x5ee0c4820b01d2 0x47411481550695) (w 0x23c3e5813f178e 0x20143fe80bf01ca 0xb40278927092a 0x4fc0748166827f)))) (q (q (q (w 0xb402781190372 0x148a09fc8dd0376 0x17dc4a0880b179a 0x140408c80e9015e) (w 0xbc46e84fb0376 0xbe016804f124e 0xcd438380ed02cd 0x13c08c80b10e4e)) (q (w 0x4fc01788dd0376 0x5ec11f8810805f 0x23740dd802f0eee 0xa3c125858a805f) (w 0x17c40a881670312 0x151c14540af80be 0x81209fc8390d96 0x91c2aa807103be))) (q (q (w 0x5340a485af04fe 0x22f2038c12b0b7a 0xcc5aa412b82fe 0x4ac1a280bf009e) (w 0x81c5a240339156 0x4ee56e813a8257 0x33a0a4c1770079 0x64a0a6c42305da)) (q (w 0x55e0db81b902ae 0x3a445a8be10025 0x5dc234867682ef 0x720bbc0e9017e) (w 0x7602e806102b2 0x103417b80a10245 0x61c04580e904ae 0xf6c0a0801280bb)))))) (q (q (q (q (q (w 0x3c4366406188de 0x23ec0ae80188143 0x3c437186e5050a 0x6605080e908ae) (w 0x9c0a0805d0069 0x121c030846b0032 0x53200cc0e9031a 0x121c21480b1006e)) (q (w 0x4a01ac0e908da 0x1760748037880a 0x6602e80350031 0x7c23d894f0b9d) (w 0x3a405888fb0a1a 0x5dc07480370032 0x640b682888033 0x6600c8043016e))) (q (q (w 0x15aa003c0071021 0x9f4619403583e6 0x15c03e820b092e 0x3a400c80e1011e) (w 0x3840478057047a 0xa4045802701d2 0x285407180e1134a 0x75401e80e9017a)) (q (w 0x8f406340198032 0x7e4491806c806f 0x186140814280bb 0x802045c11d018d) (w 0x1fc464805f0be2 0xeb406840a187fa 0x3460ab8b44816f 0x1a2091c2850419)))) (q (q (q (w 0x4d432b4069837a 0xbe443741358922 0x4ac06840a98152 0x93401c40d1826e) (w 0x2044142843a8073 0xbf4069412b8eea 0x1dc01240d3804a 0x127c2508522804b)) (q (w 0x2024050881080ef 0x7a2050c7ed0eea 0xb44232864100aa 0x414227873c80ab) (w 0x5361fe87b88283 0xe2c0fa82b50bb1 0x140c0e2867f0382 0x1e343c387890f1e))) (q (q (w 0x1aa433e87810ef6 0xa14034415780be 0x1f944058ab70342 0x1e3a034c0470f12) (w 0x1e343c387890176 0x1aec11f80068177 0x5a40c784ea82b3 0x149c0c8826c82ef)) (q (w 0x91c12582b3173a 0x1c2438c817b898e 0x3c5e8418588ea 0x5dc0e285af0c7a) (w 0x1ba437e848b08ba 0x3e37f87010df2 0x5de1a485050a41 0xe9449a822b0d15))))) (q (q (q (q (w 0x234566840d05c6 0x142c0868131001a 0x189c18c824b0a12 0x15ac08a8151046a) (w 0x17c434c89b10d1a 0x17c03684c70826 0x1cb43c2878902b6 0x76a046c5490f02)) (q (w 0xf4a0a8c2b102f6 0x1ea0adc5930d2a 0x15e20c3c701049a 0x2c3a0c6c4a30942) (w 0x15d43ec418f85be 0x105c07f41938ff6 0xd207fc019001a 0x60a01ac2470aa6))) (q (q (w 0x3243a141838186 0x326083810b0e76 0x4d20dbc25f0f6d 0x90c2b7410b8216) (w 0xd040c5805c826b 0xd14222405d973a 0x4d43c6418b817e 0x99c36a41358dde)) (q (w 0x169a0e1c6e50d8a 0x1e143c6877b098e 0x131c02e41d58f12 0x1cb43c4878d15da) (w 0x19f402385d10f02 0x1f6202ec12700be 0x77e3c6881106ee 0x1dec366838f02a5)))) (q (q (q (w 0xe3c09c41538f1e 0x1b943dc8bc70fb6 0x86459241399016 0x123432a81310222) (w 0x15240e381fb000a 0x1e243c7878d0efe 0xf2002c02314fe 0x6e401e411182fe)) (q (w 0x4de09b803c8263 0xf2027c04f0079 0x1adc01e40498092 0x6e60d18c6a82ff) (w 0xf20f4c1a313c5 0x2f5401e41ed922e 0x7ce0d182e483e3 0xf20fcc9030079))) (q (q (w 0x314c01e41fb9222 0x486090803c8403 0x2902102cbaf0079 0x23fc01e42078346) (w 0x83e45c803c841b 0xf2108cc670079 0x68c0d4417382e6 0x78e0d181e28353)) (q (w 0xf2109c1a30481 0x79c01e40c5818a 0x1160d1804483cf 0xf208bc1170079) (w 0x2cfc01e413d827a 0xbe017803c8433 0xf2066c1a30199 0x34401e40338066))))))))) (q (q (q (q (q (q (q (q (w 0x68e155803c81a3 0x3201ec0db0079 0x1445bd40db8032 0x6407481448437) (w 0x9cc57181b4843b 0x1e343778bad026a 0x62408e80a4826b 0x29602384f116da)) (q (w 0x56a079c0f311f5 0x1a640e681c904fe 0x8fc02f8097035a 0x6bc085884682b7) (w 0x11c03684f11362 0x37c01d82dc8217 0x5e206fc0a704c6 0x2c40f34179871e))) (q (q (w 0x12405241b58d9a 0x1fc45e686e502b6 0x1b1c0da819b0e86 0x8fc04b81ad039e) (w 0x17c2f8821500b2 0x17c2f88059085e 0x73c0bc40a5842a 0x1e243bd86cd098e)) (q (w 0x85409e415b8f0a 0x1e3c2a48a8e827b 0xfc434587fc82f3 0x2db40f28bf9024e) (w 0x17c34c817102f2 0x1b4346804709e2 0x82c12e809c82e3 0x32c2e889a500ba)))) (q (q (q (w 0x17602384f1024e 0x97408581fd0f65 0x19c0ea80df00de 0x31c03e808700ba) (w 0x17c407481270196 0x26c402384f100be 0x138411f817100da 0x17605280db027a)) (q (w 0x1e143fb855d0ff9 0x17c2f8823f00ba 0x794248405d827a 0x21c00580d912f2) (w 0x74c0d785c10296 0xff40fe886f01b6 0xa1409e8c2f038a 0x174427889b11022))) (q (q (w 0x17c023806d0be2 0x1d043c684e1042a 0x17440487fb0fda 0x128c24e85328017) (w 0x19e0e7818880bb 0x6b40e781b50d8d 0x1e343138789012e 0x3dc062406f842a)) (q (w 0x6b411f80a0812f 0x1bc04b86c7042a 0x3a4062409d89c2 0x12052c09d0143) (w 0x3bc36681e7017e 0x13843c080a50e1e 0x2c04e80db095a 0x29c36383ec814b))))) (q (q (q (q (w 0x79411f84970ba6 0x4ac05381e68197 0x167405080cb0996 0x29404e8215008e) (w 0x1c9c07786e4813b 0x1e3421787888143 0xa0406a40a5813a 0xac4036823b046e)) (q (w 0x1fb440481db07fa 0x17c402c40cb8e82 0x27410a842f055e 0x2940f280cb014a) (w 0x27400584ad09c2 0xadc0d28194814b 0x29f405383ed0cbe 0x2145b6805d020a))) (q (q (w 0x125c278868d00fa 0x79406d804700da 0x13840c5800480bb 0x36c00c800b095a) (w 0x8fc02e8781014a 0x14da002c0a5013a 0x49424681330762 0x4342c580d90b82)) (q (w 0x99405381650ba6 0x13c42ce868d07da 0x1b415a823b046e 0x1fb40f2805d008e) (w 0x36c002878d0e82 0x2c25684e1014a 0x3e40484005813a 0xb44109805280bb)))) (q (q (q (w 0x216168812080a7 0x14c00180551155 0x1410a800b010a 0x2e0e28522800b) (w 0x1b6a029c14d0f65 0x50202ac7fd0c22 0x7140e54085820e 0x10bc3c640918ffe)) (q (w 0x4ea037c78900de 0x3fc5ce86290aa6 0x1e3431384c717f6 0x1a6433e87810e5a) (w 0x66410183cb00be 0x1d9436681f100fa 0x1e140d1877b05d6 0x1e3c28180e9042a))) (q (q (w 0x17c33e87870f12 0x27603780db000a 0x2fc08c8c430411 0x1e3c3c3820f01e6) (w 0x1f40458218814b 0x7c40f380490117 0x1dec3b286cd0197 0x8543138135014a)) (q (w 0x143c3878f0a06 0x1a642788a7f013a 0x17c02380230cfa 0x1bc06d80e90f12) (w 0xe3c2728294813b 0x28e0518765007e 0x2c41c88a9d0d99 0x70410581f50d8e)))))) (q (q (q (q (q (w 0x19f43c6862702ae 0x1e3c02f850302c2 0x1e24037809d038a 0x85439687810f0e) (w 0x5640ed406f800a 0x16602f85f100b2 0x1b1a04ec125018d 0x8540ac81ad012e)) (q (w 0x22c10740a5800a 0x22e53c80fb16fe 0x14052821500b1 0x1ffc1fe880480b3) (w 0x201405186e4814b 0x1b74077871e81ab 0x29c0b7841e81bf 0xd42c581e70b86))) (q (q (w 0xa1458881c9062a 0x3243f08805187a 0x17c35486990be2 0x11c27880ca81e7) (w 0x3fc23080008197 0xf540e786d10d8a 0x67c01a820b031a 0x45c36380a10412)) (q (w 0x56407980cb0116 0x1c03780c9042a 0x1aa434c867d0be2 0x16402384f100be) (w 0x3c43834001800a 0x31400940078dca 0x56407480010196 0x60028059042a)))) (q (q (q (w 0x3a436f80c501ad 0x8540ac80010196 0x1c82000c059000a 0x9aa01ac70101da) (w 0x1d40a5849700ca 0x113c004811f0b16 0xa043f88ba504d2 0x7f44438c3d04fe)) (q (w 0x17c2f8806f038a 0x1402385d1010a 0x21c04e40098002 0xecc0de81bf00ea) (w 0x202c3ff8ab703ee 0x8540ac80090fca 0x36c02384f100de 0x6000800500b2))) (q (q (w 0x1bfa002cc4302b9 0x15a004c6dd01e2 0xc540d040598002 0x5cc0724065900a) (w 0x3a463a81f880df 0xc6403340758032 0x77a033c7890d9a 0x21e013828d0072)) (q (w 0x1f6437b80390e2d 0x342c383270a9e 0x167432286a9010e 0x11c011805f0bf6) (w 0x7b405388af085a 0x5cc5bf81f100ce 0x802043c05914f2 0x29e40b98087031e))))) (q (q (q (q (w 0x29e4037408780b2 0x404380e900ae 0x9345c0800e80df 0x77c0b38147048e) (w 0x1b1c14680bb035a 0x191435489b10cd6 0x17c036807f0b3a 0x25c21680470046)) (q (w 0x1bc02c800114f2 0x23c16f84e8801f 0xc4081820c80df 0x25c363806f0b0e) (w 0x1d402c800f14f2 0x2ae4242820e801f 0x4dc53c81310432 0x542007c00f00b2))) (q (q (w 0x23c0dc403187fa 0x3c02c821b00df 0x86c047818e80eb 0x1d6028807500b2) (w 0x1e1c3ff80310fe9 0x21402f867d0fc2 0x1da2018c0470ba2 0x19c4d281e3079a)) (q (w 0x3944578b7f01fa 0x22e18c80ac810f 0x76c1fe824d0e0d 0x1f546048700813b) (w 0x224216808b013a 0x8c53f808700fa 0x3c02c806f001a 0x2860588aa48117)))) (q (q (q (w 0x20240e283cd0e4a 0x144007808b0f1a 0x29c0ec83048117 0x1aa056c0e703d2) (w 0x200a035c03b0096 0x22418c40318062 0x1e243c681db010e 0x404e8068810f)) (q (w 0xc404380ad0112 0x164007808b00ea 0x20240918810813b 0x22c043809d0fda) (w 0x174404280750062 0x21e0078059008e 0x19c045c08909a9 0xec025806b134a))) (q (q (w 0xc402385d1010e 0xc6007807500b2 0x24033cb170c99 0x1d602880e9066a) (w 0x4a043c0b100e5 0x3a419a850d00ce 0xc602880590062 0x2c0f58351099d)) (q (w 0x19e424685330aca 0x4bc2c9825d0cae 0x17c433e85d10d1a 0x1b413f82810496) (w 0xac40ed805f008e 0x9fc0304067838a 0x11c15881db0ba2 0x75c3824061838a))))))) (q (q (q (q (q (q (w 0x71c2dd80ae813b 0x1e243c7877f038a 0x2e02056c72d0f02 0x19a028c70100a2) (w 0x2be1fe87430fe2 0xa14126841b021d 0x2bc40583ab00a2 0x34c216800d015a)) (q (w 0x1384256800f0002 0x1b9a056c0590062 0x2be38386f7016e 0xc405680630005) (w 0xec5c0831880c7 0x17443c480a903b6 0x18402840ad808e 0x1463e1841b02d6))) (q (q (w 0x2de0f0839b0709 0xb8c1538b8100a1 0x2b4054803b016e 0x11e41f183ad0212) (w 0x47453f85d10d1a 0x8c023806d001a 0x421680251792 0xbd420184ad001e)) (q (w 0x9602c803100c6 0x47411a8aeb0631 0x1463c480ad03b6 0xff40b587f100c1) (w 0x1440348085014a 0x3c00080470ba2 0xc40128063095a 0xff4404402580b2)))) (q (q (q (w 0x943c6800f1022 0x1b1c002878e804b 0x3b41e480ae800b 0xc14680db000a) (w 0x15c07488fb085a 0x1460188001004a 0x204424c8bf70131 0x23ec028878d0fb2)) (q (w 0x10b400180db01d2 0x1762018c031004a 0x1e3c0e281fd0a06 0x1d12028c7870f12) (w 0x14403a806b143e 0x19f435485d10d8e 0x3c02f80470be2 0x402b88fb0062))) (q (q (w 0x1c12007c02501d2 0x132c076804b066a 0x3a447d800f0e4a 0x3e000802500ae) (w 0x9604780bf03f5 0xffa018c0890421 0x23c1c68137004a 0x269426a4025801e)) (q (w 0x12e047803b0086 0x622028c04f01a1 0x18e0d0816702f6 0x1a63c6808d0f1d) (w 0x1ae02c80250315 0x1b8c39281cf0799 0x1ee44ee811480eb 0x214c26387310252))))) (q (q (q (q (w 0x1844408408d8236 0x154032808d0dc6 0x34007806900d6 0x79a035c059004a) (w 0x1ae035808d817e 0x1ac02c808f07fd 0x9843664099801e 0x3c3c6877b0f0a)) (q (w 0x206c4a08062814b 0x18e08d8853098e 0xbac49a811d02fd 0x138403181cf0da2) (w 0x1c2031c11b10a6 0x5dc0c8839305e2 0x2e740b385270c7a 0x73c0cb848b08ba))) (q (q (w 0x3c00086d10f62 0x17ec4c8894100fe 0x214c263881b008e 0x1cc418b40718236) (w 0x3c263806300e2 0x18e08d88531282 0x151401d88af0e49 0x1edc37181cf034e)) (q (w 0x18e0f8800f00c6 0x93449781170df9 0x1b6c0e7818902ce 0x7c405280630ff6) (w 0xf92031c11b1282 0x110a038c7a9036e 0x1c41758193189e 0x1f40448071802a)))) (q (q (q (w 0x26400683e300c6 0x8c0368a7f0d1a 0x18e02c800f00d6 0x1f40448c4d0331) (w 0x1ffc0aa811d071a 0x9400684f70316 0x1fdc00787b300b2 0x2dfa035c0631012)) (q (w 0x1f420d8701009e 0x940068575029e 0x8c53f806b0faa 0x18c3d987f71012) (w 0x59a012c00f00b2 0x6aa031c1cf125e 0x1ae00786d10e72 0x15c04cc2711911))) (q (q (w 0x54a054c00f0002 0x3c3c68787098e 0x1b0a056c033011a 0xc3420d804f1702) (w 0x29fc03a84c7027e 0x8c03589410d32 0x1ae24a811b00be 0x2b201ec0f70079)) (q (w 0xf4046800d00d6 0x9405480590066 0xcc03186da8067 0x7ea019c08d007a) (w 0x93438080bf0112 0x1dc4404803d00f6 0x2892019c0010066 0x6ec1028111009e)))))) (q (q (q (q (q (w 0xf604b86c702ce 0x23c3be83190add 0x29426381f10062 0xd2a027c78d0f0a) (w 0x73c0e1406383b2 0x17ec3638065117e 0x17c35480470b3a 0x7ba032c0230c8a)) (q (w 0x22fc0f38049005a 0x250402786c700ca 0x1a6402385fb0236 0x25c019803d00be) (w 0x5a4540402d80b2 0x17f4123829307da 0x22fc0a3832d0156 0x1ecc3ea88090ffe))) (q (q (w 0x1c8403d87e50f12 0x404b802d08ea 0x8c32280470bf6 0x94019800f007a) (w 0x940378058804b 0x3c0298024805b 0x2d41d0403380d2 0x61201ec0f708d2)) (q (w 0xbac01e87250e62 0x19f40d0803300aa 0x29fc08d8853055e 0xa0c016800d0046) (w 0x944d281890352 0xf423a403380d2 0xb4006803309ee 0x77401181a914fe)))) (q (q (q (w 0x22a016c025001e 0x1b343438319007e 0x1e343bd80a502b6 0x269402c800f0f12) (w 0x3c0294033804a 0x14e01281dd0066 0x1c94362838f0021 0x6a453f8283007a)) (q (w 0x295a008c2eb0046 0x3dc23480b51516 0x944d28010807b 0x34019805300aa) (w 0x16401681dd0132 0xcc0d0880b001e 0x4601281dd134a 0x1e1418c877d1655))) (q (q (w 0xa0c07a402d8f1a 0xb4029c2b103b6 0xb40c38808805b 0x301c021816d066a) (w 0xb6012805901fa 0x250402a813902f5 0x22bc02940558236 0x23c023804b06f6)) (q (w 0x12e02c8033004a 0x1dc04280551821 0x76c4a088d71182 0x2694007811b0562) (w 0x34012803307fa 0x68440540338096 0x269401987890097 0x460088025005a))))) (q (q (q (q (w 0x4404b86c70305 0x2240c3402580b2 0x25c012880900a2 0x57a012c01100b2) (w 0x1b343c78787039e 0xf22016c00f0ef6 0x274210403381f6 0x1a340ed81ff00ce)) (q (w 0x5ac14083fd00da 0x250403b806104ba 0x15615881c50236 0xec1e280d5096d) (w 0x154286802b02da 0x184029816301ee 0x214019831907fa 0x187c4a088d700ee))) (q (q (w 0x434481db0236 0x164008800f095a 0x1c02008c025038a 0x10c39083350072) (w 0x12a01cc0fd02da 0x17c401c8789134a 0x44404878900be 0x1e1a008c059004a)) (q (w 0x3c3bd86cd0146 0x251c16a801c804b 0x44401084fb0a32 0xc40f38149162e) (w 0xddc017401d8092 0x23e4027828d0366 0x2504322882b1192 0x46c011806d00fe)))) (q (q (q (w 0x79c0ee80970062 0xbe000801100ae 0x2324363806303a1 0x774017807f010e) (w 0x29c00e8495012e 0x3a400c81e70062 0x76000801100ae 0x7cc116820700b5)) (q (w 0x7f41f6823503b2 0x21c02f85f10232 0x28540108335014e 0x4402b80e90086) (w 0x30f200ec01d0002 0x8640186ff049a 0x3a404b83c90025 0x74008800100ae))) (q (q (w 0x15c07483c8805f 0x5d2018c0010022 0x1bf436186f3098e 0xc40038887049a) (w 0x23042f880a51822 0x36c08d805f1282 0x744d28011001e 0x12410c400f805e)) (q (w 0x2ba00ec1e7026e 0x3b40ef80050066 0x191446488f9051a 0x36c001802300fe) (w 0x15c00781dd02da 0x17f2002c0010022 0x6cc010828d02d6 0x17c40e2803300e6)))))))) (q (q (q (q (q (q (w 0x1400e816d00be 0x4402b800f03ba 0x40401040058002 0x11c10585f1046a) (w 0x224028401d80be 0x148a017c0970026 0xb8c26084c516ce 0x250400c818b002a)) (q (w 0x36c0118a7f0236 0x5ac01040338022 0x26c08e8033004a 0xac014807d008a) (w 0x2c428680e10076 0x235c46085f10026 0x3a408d805f1282 0x15c007802f134a))) (q (q (w 0xc400280110002 0x9601e80028043 0x9401682850039 0xc40108013000e) (w 0x3c002802f134a 0x16000801100ae 0x20243c480c30071 0x22ca003c00100ae)) (q (w 0x15c07480070792 0x600280010022 0x30400040058302 0x3e05e8000800f) (w 0x2008c0b30001 0x2e3c000401d84ee 0x9655080008043 0x2016cc030001)))) (q (q (q (w 0x178c000402f87c2 0xce21380008063 0x201cc4310001 0x17a4000403d886e) (w 0x12e09680008093 0x2027c1b10001 0x6c0004051887a 0x14e46a80008037)) (q (w 0x202ac0810001 0x23f4000405994aa 0x18603c800080b7 0x148a000c0170001) (w 0x30243834017898a 0x1f92031c7db1022 0x2e24f84a10016 0x7602985db0039))) (q (q (w 0x10c073805d01c5 0x309401b86f280a7 0xa60148050806f 0x6c024827d0351) (w 0x3f455e4049942a 0x6b434d86e480a3 0x2854428805d889a 0xa405040658036)) (q (w 0x9342b1406580ca 0x10c023805d09aa 0x23c44c83030076 0x134437a4027804e) (w 0xb2021c7c90da6 0x50c07b804d02c6 0x854075828f051a 0x202a016c1ff04fa))))) (q (q (q (q (w 0x1c2026c7b901aa 0xa34256830300fa 0x15402680eb005a 0x624021800b04fa) (w 0x28544d280850352 0x17440118a7f0c3e 0x9c02f867d008e 0x2e00d804900ca)) (q (w 0x10a013c08f14e9 0x269414680eb00c6 0x1f407b802314fe 0x9c2168a7500b6) (w 0x6c005805100ca 0x3ec01480e28017 0x1aea005c00b06ae 0xb6c06740238146))) (q (q (w 0x6740098b550a32 0x7c0158bcf09f6 0x2854071803d000a 0x1600580e90042) (w 0x4742818017097d 0x26940228009009a 0x54171803b1166 0xbc17a807d00e2)) (q (w 0x38c50a80e10032 0x1a2453f861f01d2 0x17c33e80470ba2 0x2c06d80050036) (w 0x141ab8028800b 0x16c00580e901c6 0x16007800b01d2 0x22da004c8f10129)))) (q (q (q (w 0x24404f81890046 0x17ec344861f134a 0x17c33e80470ba2 0x4e13880248017) (w 0x7200ac0410035 0x31c0ec82a5007e 0x1c00d8a5d006e 0x1bf406e86c2802f)) (q (w 0x7604980830de6 0x5a00fc00500c1 0x269400e817d11ca 0x1c50a801b10a2) (w 0x7c0028013001a 0x4e07e8144801b 0x1400d80030081 0x1c10e400d801a))) (q (q (w 0x1c4c175866e800f 0x36c07680830e3a 0x31c13e8c2f0062 0x3342f884f103fa) (w 0x36c041805f008e 0x26c42d340178036 0x1c0437e806d098e 0x214400b86f30e0a)) (q (w 0x1c001801b01b6 0xe02b8005001a 0x4a003c27d0041 0x400580090022) (w 0xc002801b03b6 0x4410e400190a2 0x1c0fe4003806a 0x3a402f85f10006)))))) (q (q (q (q (w 0x214400d80010007 0x9f450a81a88003 0x3c00d80050072 0x263401940078002) (w 0x1c074800f000a 0x16447840018002 0x214404a81e303b6 0x6c00283670096)) (q (w 0x214400140078002 0x41b3804b000e 0x30ba000c0050036 0x177424b80d9047e) (w 0x3c029400380da 0x7c00a40078032 0x360078a148013 0x16c004801b0016))) (q (q (w 0x1b6a004c00101f6 0x1b7c15286d10f5e 0x1c7406e87128017 0x4606d80ef0e42) (w 0xe8c14880a30d89 0x37c11f820b11e2 0x230446b804d0996 0x1652009c11b1282)) (q (w 0x1aec4f688b70146 0x4c018827d0416 0x46c4a088d71182 0x15c00f8007134a) (w 0x2a003c01b0012 0x36c26580110226 0x85c001400b80ae 0xec03e886f0172)))) (q (q (w 0xc0c46b85fb04fa 0x46c02380310142 0x6c00389a50016 0x16c004800d00ae) (w 0x13a001c00101f6 0x140018089001e 0x2 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h32 h55 h59 h61 h69 h79 h95 h96 h97 h111 h112 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u112 Z3293 112) 127) 128)
  have u124 := (R u128 (R u127 (R u112 Z3296 112) 127) 128)
  have u120 := (R u128 (R u127 (R u112 Z3298 112) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4159,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z1303 18),(R Z2196 u59 59),Z3633⟩,⟨Z520,(R u32 Z1502 32),(R u128 (R u112 Z2478 112) 128),Z3828⟩,⟨(R u112 Z818 112),(R (R Z1795 u67 67) u97 97),Z2753,(R Z3936 u120 120)⟩,⟨(R u69 Z1069 69),(R Z2006 u111 111),(R u63 Z3246 63),Z4057⟩⟩,⟨⟨(R u69 (R u65 Z225 65) 69),(R Z1367 u59 59),(R Z2245 u48 48),Z3688⟩,⟨Z613,(R u63 (R u32 Z1560 32) 63),(R u34 (R u18 Z2560 18) 34),Z3862⟩,⟨Z924,(R u98 Z1839 98),(R (R Z2880 u55 55) u64 64),(R Z3957 u120 120)⟩,⟨Z1126,(R u112 Z2055 112),Z3434,Z4097⟩⟩,⟨⟨Z319,Z1403,(R Z2299 u61 61),Z3737⟩,⟨(R u79 Z660 79),(R (R u32 Z1631 32) u64 64),(R (R Z2645 u119 119) u123 123),Z3886⟩,⟨(R u18 Z971 18),(R u69 Z1893 69),(R (R Z2960 u123 123) u125 125),(R Z4013 u124 124)⟩,⟨Z1189,(R (R Z2112 u73 73) u97 97),Z3510,Z4118⟩⟩,⟨⟨Z403,Z1455,Z2349,Z3791⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2700,Z3915⟩,⟨(R u82 Z1012 82),(R u98 Z1948 98),(R (R Z3017 u124 124) u126 126),Z4034⟩,⟨Z1242,(R u98 Z2154 98),Z3579,Z4143⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z4163 u120 120) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1319 82),Z2211,Z3641⟩,⟨(R u79 Z544 79),Z1510,Z2488,Z3833⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1801 34),Z2767,Z3941⟩,⟨(R u18 Z1081 18),Z2011,Z3319,(R Z4061 u120 120)⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),Z1381,(R u112 Z2256 112),Z3699⟩,⟨Z625,(R u63 Z1571 63),(R u98 (R u82 Z2586 82) 98),Z3873⟩,⟨Z937,Z1854,Z2912,Z3981⟩,⟨(R Z1153 u55 55),Z2067,Z3449,Z4104⟩⟩,⟨⟨(R u79 Z334 79),(R u32 Z1411 32),Z2309,Z3745⟩,⟨Z694,(R u34 (R u1 Z1668 1) 34),Z2653,Z3900⟩,⟨(R u18 Z985 18),(R u34 Z1906 34),Z2966,Z4020⟩,⟨(R u32 Z1197 32),Z2117,Z3536,(R Z4122 u124 124)⟩⟩,⟨⟨(R u1 Z423 1),(R Z1471 u61 61),(R u112 Z2359 112),Z3801⟩,⟨Z777,Z1754,(R (R Z2721 u55 55) u61 61),Z3920⟩,⟨Z1032,Z1959,(R (R Z3092 u59 59) u64 64),Z4040⟩,⟨Z1259,(R u98 Z2163 98),Z3594,Z4147⟩⟩⟩,⟨⟨⟨⟨Z146,(R (R Z4167 u124 124) u126 126),Z146,Z146⟩,(R u82 Z1331 82),(R (R Z2222 u111 111) u123 123),Z3665⟩,⟨(R (R Z562 u67 67) u73 73),(R u32 Z1516 32),Z2513,Z3841⟩,⟨(R u82 Z907 82),(R u34 Z1813 34),Z2778,Z3947⟩,⟨(R u18 Z1094 18),Z2027,Z3327,Z4079⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R (R Z1392 u95 95) u123 123),Z2276,Z3718⟩,⟨(R u79 (R u69 Z646 69) 79),(R u32 Z1614 32),(R (R Z2616 u55 55) u59 59),Z3877⟩,⟨Z948,(R Z1877 u5 5),(R (R Z2933 u59 59) u61 61),Z3993⟩,⟨(R Z1176 u95 95),Z2080,Z3489,Z4109⟩⟩,⟨⟨(R u79 (R u69 Z341 69) 79),Z1423,(R (R Z2325 u111 111) u125 125),Z3763⟩,⟨Z720,(R u34 Z1719 34),Z2664,Z3906⟩,⟨(R u82 Z998 82),(R u34 Z1917 34),Z2977,Z4026⟩,⟨Z1211,(R u34 Z2128 34),Z3543,Z4127⟩⟩,⟨⟨Z469,Z1481,(R u63 Z2394 63),Z3808⟩,⟨(R u32 Z794 32),Z1766,Z2732,Z3926⟩,⟨(R Z1048 u5 5),Z1973,Z3194,(R Z4046 u120 120)⟩,⟨Z1274,Z2174,Z3614,(R Z4151 u126 126)⟩⟩⟩,⟨⟨⟨Z186,Z1344,Z2232,Z3682⟩,⟨Z588,(R (R Z1549 u96 96) u126 126),(R (R Z2539 u81 81) u97 97),Z3858⟩,⟨(R u82 Z914 82),(R u98 Z1828 98),(R (R Z2805 u120 120) u126 126),Z3953⟩,⟨(R u82 Z1113 82),Z2041,Z3335,Z4088⟩⟩,⟨⟨Z288,Z1398,Z2283,Z3724⟩,⟨(R u69 Z653 69),(R u32 Z1623 32),Z2636,Z3882⟩,⟨(R (R Z964 u67 67) u81 81),Z1886,Z2947,Z4005⟩,⟨(R (R Z1181 u95 95) u119 119),Z2091,Z3496,(R Z4113 u126 126)⟩⟩,⟨⟨Z362,(R (R Z1446 u96 96) u124 124),Z2335,Z3784⟩,⟨(R u79 Z752 79),(R u98 Z1737 98),Z2673,Z3911⟩,⟨(R u82 Z1008 82),(R u98 Z1937 98),Z2989,(R Z4030 u120 120)⟩,⟨Z1235,(R u98 Z2145 98),Z3572,(R Z4131 u124 124)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R Z1497 u95 95) u125 125),(R u128 (R u112 Z2473 112) 128),Z3817⟩,⟨(R u79 Z808 79),Z1778,(R (R Z2748 u119 119) u125 125),Z3932⟩,⟨(R u69 Z1057 69),(R Z1984 u55 55),(R (R Z3199 u61 61) u64 64),Z4051⟩,⟨Z1288,Z2183,Z3618,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4160 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u18 Z1306 18),Z2198,Z3635⟩,⟨Z522,(R u32 Z1503 32),(R u128 (R u112 Z2480 112) 128),Z3829⟩,⟨(R u112 Z821 112),(R (R Z1796 u67 67) u97 97),Z2755,Z3937⟩,⟨(R Z1071 u81 81),(R (R Z2008 u111 111) u119 119),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4058⟩⟩,⟨⟨(R u69 (R u65 Z226 65) 69),Z1369,(R u112 Z2250 112),Z3691⟩,⟨Z614,(R u63 (R u32 Z1562 32) 63),(R u34 (R u18 Z2561 18) 34),Z3864⟩,⟨Z926,(R u98 Z1841 98),(R (R Z2881 u55 55) u64 64),Z3958⟩,⟨Z1129,(R Z2060 u120 120),Z3437,(R Z4099 u124 124)⟩⟩,⟨⟨(R u79 (R u69 Z328 69) 79),Z1404,(R Z2300 u61 61),Z3738⟩,⟨(R u69 Z664 69),(R (R u32 Z1632 32) u64 64),(R (R Z2646 u119 119) u123 123),Z3895⟩,⟨(R u18 Z972 18),(R u69 Z1894 69),(R (R Z2961 u123 123) u125 125),(R Z4015 u126 126)⟩,⟨(R u32 Z1190 32),(R (R Z2114 u73 73) u97 97),Z3517,Z4119⟩⟩,⟨⟨Z404,Z1464,(R Z2351 u48 48),Z3792⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1746,Z2707,(R Z3916 u124 124)⟩,⟨Z1023,(R u98 Z1950 98),Z3085,Z4036⟩,⟨Z1247,(R u98 Z2157 98),Z3589,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z4164 u120 120) u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1323 82),(R (R Z2217 u111 111) u123 123),Z3644⟩,⟨(R u79 Z545 79),(R u32 Z1512 32),Z2499,Z3835⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),Z2768,Z3943⟩,⟨(R u18 Z1083 18),Z2014,Z3321,Z4062⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R Z1388 u95 95),Z2258,Z3703⟩,⟨Z628,(R u32 Z1607 32),(R u98 (R u82 Z2587 82) 98),Z3874⟩,⟨Z938,Z1860,Z2920,Z3983⟩,⟨(R Z1154 u55 55),Z2070,Z3456,Z4106⟩⟩,⟨⟨(R u79 Z335 79),(R u32 Z1412 32),Z2320,Z3750⟩,⟨Z713,(R u34 (R u1 Z1669 1) 34),Z2654,Z3901⟩,⟨(R u18 Z986 18),(R u34 Z1910 34),Z2968,Z4022⟩,⟨(R u32 Z1199 32),(R u34 Z2119 34),Z3539,(R Z4123 u126 126)⟩⟩,⟨⟨(R u1 Z424 1),(R Z1473 u61 61),(R u112 Z2368 112),Z3803⟩,⟨Z788,Z1763,(R (R Z2722 u55 55) u61 61),Z3922⟩,⟨Z1038,Z1960,(R (R Z3093 u59 59) u64 64),Z4042⟩,⟨Z1260,Z2170,Z3595,Z4148⟩⟩⟩,⟨⟨⟨Z158,(R u82 Z1332 82),Z2223,Z3668⟩,⟨Z565,Z1532,Z2525,Z3848⟩,⟨(R u82 Z909 82),(R u34 Z1815 34),Z2789,Z3949⟩,⟨(R u82 Z1103 82),Z2030,Z3328,Z4081⟩⟩,⟨⟨(R u69 Z244 69),(R (R Z1393 u95 95) u123 123),Z2277,Z3719⟩,⟨(R u79 Z647 79),(R u32 Z1617 32),(R (R Z2619 u55 55) u59 59),Z3879⟩,⟨Z950,Z1880,(R (R Z2934 u59 59) u61 61),Z3995⟩,⟨(R (R Z1177 u95 95) u119 119),Z2083,Z3491,(R Z4110 u120 120)⟩⟩,⟨⟨(R u69 Z342 69),Z1428,(R (R Z2326 u111 111) u125 125),Z3765⟩,⟨Z721,(R u34 (R Z1729 u2 2) 34),Z2665,Z3907⟩,⟨(R u82 Z999 82),(R u34 Z1922 34),Z2978,Z4027⟩,⟨(R (R Z1232 u96 96) u120 120),(R u34 Z2131 34),Z3553,Z4128⟩⟩,⟨⟨Z471,(R Z1494 u95 95),(R u63 Z2396 63),Z3809⟩,⟨(R u79 Z804 79),Z1768,Z2736,Z3928⟩,⟨Z1051,(R Z1979 u55 55),Z3195,Z4047⟩,⟨(R (R Z1282 u73 73) u81 81),Z2175,Z3615,(R Z4152 u126 126)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z1363 u59 59),Z2233,Z3683⟩,⟨Z590,(R (R Z1550 u96 96) u126 126),Z2541,Z3859⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1829 98),Z2871,Z3954⟩,⟨(R u82 Z1115 82),(R u112 Z2042 112),Z3337,Z4091⟩⟩,⟨⟨Z300,(R u32 Z1399 32),Z2287,Z3732⟩,⟨Z654,(R (R u32 Z1628 32) u64 64),(R (R Z2641 u119 119) u123 123),Z3883⟩,⟨(R (R Z966 u67 67) u81 81),(R u69 Z1887 69),Z2948,Z4007⟩,⟨Z1182,Z2093,Z3498,Z4114⟩⟩,⟨⟨Z400,Z1447,Z2337,Z3786⟩,⟨(R u79 Z755 79),(R u98 Z1739 98),Z2683,Z3912⟩,⟨(R u82 Z1009 82),(R u98 Z1942 98),Z2990,Z4031⟩,⟨Z1236,(R u98 Z2148 98),Z3574,(R Z4132 u126 126)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z1499 u95 95) u125 125),(R u128 (R u112 Z2475 112) 128),Z3823⟩,⟨(R u112 (R u79 Z810 79) 112),Z1780,(R (R Z2750 u119 119) u125 125),Z3933⟩,⟨(R u69 Z1063 69),Z1985,(R (R Z3200 u61 61) u64 64),Z4053⟩,⟨(R u18 Z1290 18),(R Z2191 u59 59),Z3619,(R Z4156 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z4161 u126 126),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1311,Z2200,Z3637⟩,⟨Z528,(R u32 Z1504 32),(R u128 (R u112 Z2481 112) 128),Z3830⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,Z2756,(R Z3938 u124 124)⟩,⟨Z1076,(R (R Z2009 u111 111) u119 119),Z3317,Z4059⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),Z1370,Z2253,Z3694⟩,⟨Z616,(R u63 Z1566 63),(R u98 (R u82 Z2577 82) 98),Z3866⟩,⟨Z934,Z1850,(R (R Z2883 u55 55) u64 64),(R Z3959 u124 124)⟩,⟨Z1141,Z2064,Z3439,(R Z4101 u126 126)⟩⟩,⟨⟨(R u69 Z329 69),(R u32 Z1406 32),(R Z2302 u61 61),Z3739⟩,⟨Z671,(R u34 (R u1 Z1663 1) 34),Z2647,Z3896⟩,⟨(R u18 Z974 18),(R u69 Z1898 69),(R (R Z2964 u123 123) u125 125),Z4017⟩,⟨(R u32 Z1191 32),(R (R Z2115 u73 73) u97 97),Z3521,(R Z4120 u120 120)⟩⟩,⟨⟨(R u1 Z417 1),(R Z1469 u61 61),(R u112 Z2356 112),Z3799⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z1751,Z2710,(R Z3917 u126 126)⟩,⟨Z1025,Z1955,Z3086,Z4038⟩,⟨Z1248,(R u98 Z2160 98),Z3591,(R Z4145 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4165 u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1325 82),(R (R Z2219 u111 111) u123 123),Z3649⟩,⟨Z548,(R u32 Z1513 32),Z2511,Z3837⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1810 34),Z2769,Z3944⟩,⟨(R u18 Z1087 18),Z2017,Z3324,(R Z4063 u124 124)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R (R Z1389 u95 95) u123 123),(R u112 Z2262 112),Z3706⟩,⟨Z637,(R u32 Z1608 32),Z2594,Z3875⟩,⟨Z940,Z1866,Z2921,Z3985⟩,⟨(R Z1155 u55 55),Z2076,Z3458,Z4107⟩⟩,⟨⟨Z336,(R u32 Z1413 32),(R (R Z2323 u111 111) u125 125),Z3752⟩,⟨Z718,(R u34 Z1714 34),Z2655,Z3902⟩,⟨Z995,(R u34 Z1911 34),Z2969,Z4023⟩,⟨(R u32 Z1200 32),(R u34 Z2122 34),Z3540,Z4125⟩⟩,⟨⟨(R u1 Z426 1),Z1478,(R u112 Z2370 112),Z3805⟩,⟨(R u32 Z789 32),Z1764,(R (R Z2724 u55 55) u61 61),Z3923⟩,⟨(R Z1044 u5 5),Z1963,(R (R Z3094 u59 59) u64 64),Z4043⟩,⟨Z1262,Z2171,Z3596,(R Z4149 u124 124)⟩⟩⟩,⟨⟨⟨Z159,Z1341,Z2226,Z3670⟩,⟨Z572,Z1534,(R (R Z2537 u81 81) u97 97),Z3849⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),(R (R Z2800 u120 120) u126 126),Z3950⟩,⟨(R u82 Z1107 82),(R Z2033 u48 48),Z3331,Z4083⟩⟩,⟨⟨(R u69 Z277 69),Z1394,Z2278,Z3721⟩,⟨(R u79 Z648 79),(R u32 Z1618 32),(R (R Z2620 u55 55) u59 59),Z3880⟩,⟨Z952,Z1881,(R (R Z2935 u59 59) u61 61),Z3997⟩,⟨(R (R Z1179 u95 95) u119 119),Z2086,Z3493,Z4111⟩⟩,⟨⟨(R u79 Z346 79),(R Z1441 u96 96),(R (R Z2328 u111 111) u125 125),Z3773⟩,⟨Z722,(R u98 Z1735 98),Z2670,Z3908⟩,⟨(R u82 Z1000 82),(R u98 Z1932 98),Z2981,Z4028⟩,⟨(R (R Z1233 u96 96) u120 120),(R u34 Z2134 34),Z3559,(R Z4129 u120 120)⟩⟩,⟨⟨Z472,(R (R Z1495 u95 95) u125 125),(R u63 Z2399 63),Z3813⟩,⟨(R u79 Z805 79),Z1770,Z2745,Z3929⟩,⟨(R u69 Z1052 69),(R Z1982 u55 55),Z3196,(R Z4048 u124 124)⟩,⟨(R (R Z1285 u73 73) u81 81),Z2177,Z3616,Z4153⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z1364 u59 59),Z2239,Z3684⟩,⟨Z597,(R (R Z1552 u96 96) u126 126),(R u34 (R u18 Z2551 18) 34),Z3860⟩,⟨Z917,(R u98 Z1836 98),Z2872,Z3955⟩,⟨(R u82 Z1120 82),(R u112 Z2046 112),Z3339,Z4093⟩⟩,⟨⟨Z307,(R u32 Z1400 32),Z2294,Z3733⟩,⟨(R u79 (R u69 Z658 69) 79),(R (R u32 Z1629 32) u64 64),(R (R Z2642 u119 119) u123 123),Z3884⟩,⟨(R (R Z967 u67 67) u81 81),(R u69 Z1888 69),Z2958,(R Z4009 u120 120)⟩,⟨(R u32 Z1184 32),Z2096,Z3500,Z4116⟩⟩,⟨⟨Z401,Z1452,Z2339,Z3787⟩,⟨(R u79 Z761 79),(R u98 Z1740 98),(R Z2696 u120 120),Z3913⟩,⟨(R u82 Z1010 82),(R u98 Z1943 98),Z2991,(R Z4032 u124 124)⟩,⟨Z1239,(R u98 Z2151 98),Z3575,Z4141⟩⟩,⟨⟨Z512,Z1500,(R u112 Z2476 112),Z3826⟩,⟨(R u112 (R u79 Z812 79) 112),Z1789,(R Z2751 u125 125),Z3934⟩,⟨Z1064,Z1991,(R (R Z3201 u61 61) u64 64),Z4054⟩,⟨(R u18 Z1293 18),(R Z2193 u59 59),Z3620,(R Z4157 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),(R Z4162 u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1316 82),Z2205,Z3639⟩,⟨Z532,Z1507,(R u112 (R Z2483 u111 111) 112),Z3832⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1800 34),Z2757,(R Z3939 u126 126)⟩,⟨(R u18 Z1077 18),(R (R Z2010 u111 111) u119 119),Z3318,Z4060⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),Z1375,(R u112 Z2254 112),Z3697⟩,⟨Z618,(R u63 Z1568 63),(R u98 (R u82 Z2583 82) 98),Z3868⟩,⟨Z935,Z1852,(R (R Z2884 u55 55) u64 64),(R Z3960 u126 126)⟩,⟨(R Z1151 u55 55),Z2065,Z3445,Z4103⟩⟩,⟨⟨(R u69 Z330 69),(R u32 Z1407 32),Z2307,Z3741⟩,⟨Z675,(R u34 (R u1 Z1666 1) 34),Z2652,Z3898⟩,⟨(R u18 Z981 18),Z1905,Z2965,Z4018⟩,⟨Z1192,(R (R Z2116 u73 73) u97 97),Z3525,Z4121⟩⟩,⟨⟨(R u1 Z420 1),(R Z1470 u61 61),(R u112 Z2357 112),Z3800⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1752,Z2719,Z3918⟩,⟨Z1027,Z1958,Z3087,Z4039⟩,⟨Z1256,(R u98 Z2161 98),Z3593,(R Z4146 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4166 u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1329 82),(R (R Z2221 u111 111) u123 123),Z3661⟩,⟨(R u79 Z557 79),(R u32 Z1515 32),Z2512,Z3840⟩,⟨(R u82 Z906 82),(R u34 Z1811 34),Z2776,Z3945⟩,⟨(R u18 Z1089 18),Z2021,Z3325,(R Z4064 u126 126)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R (R Z1390 u95 95) u123 123),(R u112 Z2267 112),Z3716⟩,⟨(R (R Z639 u5 5) u15 15),(R u32 Z1611 32),(R (R Z2615 u55 55) u59 59),Z3876⟩,⟨Z941,(R Z1874 u5 5),Z2922,Z3989⟩,⟨Z1167,Z2077,Z3488,Z4108⟩⟩,⟨⟨(R u79 (R u69 Z340 69) 79),Z1414,(R Z2324 u111 111),Z3756⟩,⟨Z719,(R u34 Z1715 34),Z2656,Z3904⟩,⟨(R u82 Z997 82),(R u34 Z1916 34),Z2972,Z4024⟩,⟨(R u32 Z1202 32),(R u34 Z2125 34),Z3542,Z4126⟩⟩,⟨⟨Z460,Z1479,(R Z2380 u126 126),Z3806⟩,⟨(R u32 Z791 32),Z1765,(R (R Z2726 u55 55) u61 61),Z3924⟩,⟨(R Z1046 u5 5),Z1967,(R (R Z3096 u59 59) u64 64),Z4045⟩,⟨Z1265,Z2172,Z3613,(R Z4150 u124 124)⟩⟩⟩,⟨⟨⟨Z185,Z1343,Z2231,Z3680⟩,⟨Z586,(R (R Z1548 u96 96) u126 126),(R (R Z2538 u81 81) u97 97),Z3854⟩,⟨(R u82 Z912 82),(R u98 Z1827 98),(R (R Z2801 u120 120) u126 126),Z3951⟩,⟨(R u82 Z1109 82),(R u112 Z2039 112),Z3333,Z4087⟩⟩,⟨⟨(R u69 Z282 69),(R u32 Z1395 32),Z2281,Z3722⟩,⟨(R u69 Z652 69),(R u32 Z1620 32),Z2630,Z3881⟩,⟨Z961,(R u69 Z1882 69),(R (R Z2938 u59 59) u61 61),Z4002⟩,⟨(R (R Z1180 u95 95) u119 119),Z2088,Z3495,(R Z4112 u124 124)⟩⟩,⟨⟨Z353,(R (R Z1442 u96 96) u124 124),Z2329,Z3774⟩,⟨(R u79 Z751 79),(R u98 Z1736 98),Z2671,Z3910⟩,⟨(R u82 Z1007 82),(R u98 Z1936 98),Z2984,Z4029⟩,⟨(R (R Z1234 u96 96) u120 120),(R u34 Z2137 34),Z3564,Z4130⟩⟩,⟨⟨Z498,(R (R Z1496 u95 95) u125 125),(R (R Z2404 u15 15) u48 48),Z3816⟩,⟨(R u112 (R u79 Z807 79) 112),Z1777,(R (R Z2747 u119 119) u125 125),Z3930⟩,⟨Z1053,(R Z1983 u55 55),(R (R Z3198 u61 61) u64 64),(R Z4049 u126 126)⟩,⟨(R (R Z1286 u73 73) u81 81),Z2179,Z3617,(R Z4154 u120 120)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R Z1366 u59 59),Z2243,Z3686⟩,⟨Z600,(R u63 (R u32 Z1557 32) 63),(R u34 (R u18 Z2557 18) 34),Z3861⟩,⟨Z922,(R u98 Z1837 98),Z2878,Z3956⟩,⟨(R u82 Z1121 82),(R u112 Z2052 112),Z3341,(R Z4095 u120 120)⟩⟩,⟨⟨Z310,(R u32 Z1401 32),(R Z2297 u61 61),Z3735⟩,⟨(R u79 (R u69 Z659 69) 79),(R (R u32 Z1630 32) u64 64),(R Z2644 u123 123),Z3885⟩,⟨Z970,Z1892,(R (R Z2959 u123 123) u125 125),Z4011⟩,⟨(R u32 Z1187 32),Z2102,Z3505,Z4117⟩⟩,⟨⟨Z402,Z1453,Z2348,Z3789⟩,⟨(R (R u79 Z772 79) u111 111),(R u98 Z1742 98),(R (R Z2699 u120 120) u124 124),(R Z3914 u120 120)⟩,⟨(R u82 Z1011 82),(R u98 Z1944 98),Z3001,(R Z4033 u126 126)⟩,⟨Z1241,(R u98 Z2152 98),Z3577,Z4142⟩⟩,⟨⟨Z515,(R u32 Z1501 32),(R u128 (R u112 Z2477 112) 128),Z3827⟩,⟨(R u112 Z816 112),(R (R Z1794 u67 67) u97 97),(R (R Z2752 u119 119) u125 125),Z3935⟩,⟨(R u69 Z1065 69),(R (R Z2005 u111 111) u119 119),(R Z3203 u64 64),Z4055⟩,⟨(R u18 Z1299 18),(R Z2195 u59 59),Z3632,(R Z4158 u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
