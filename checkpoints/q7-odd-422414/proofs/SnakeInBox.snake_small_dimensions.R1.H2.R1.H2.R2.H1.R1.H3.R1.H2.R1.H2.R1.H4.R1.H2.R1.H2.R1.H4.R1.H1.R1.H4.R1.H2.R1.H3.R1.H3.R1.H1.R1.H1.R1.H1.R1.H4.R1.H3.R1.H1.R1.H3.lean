import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2523580 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3375485) (lf 90119) (lf 90119)) (lf 58827026571307) (lf 113813212455051) (lf 1630362445917274154)) (node (node (lf 9731956875) (lf 12215148598) (lf 9731956875) (lf 9731956875)) (lf 7583703081) (lf 132505178546321) (lf 8121131093)) (node (node (lf 48932092846101) (lf 16107044931) (lf 48932092846101) (lf 48932092846101)) (lf 1515577) (lf 66526426882121) (lf 3244315)) (node (lf 1335331) (lf 680003) (lf 1585318751787155488) (lf 3457359))) (node (node (node (lf 4764917767) (lf 95667175669776) (lf 4764917767) (lf 4764917767)) (lf 8633913991695816810658) (lf 6241755149) (lf 7584194605)) (node (node (lf 7600842263877932630150) (lf 16107044899) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 63225878470707) (lf 118211795902611) (lf 1693419987324829752)) (node (node (lf 10404368996933625331722) (lf 128657222615126) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 136901614297257) (lf 977398781112287384) (lf 3162411)) (node (lf 1876137) (lf 56629748359175) (lf 1876195) (lf 3539291))) (node (node (node (lf 2885804043) (lf 10939990040) (lf 2885804043) (lf 2885804043)) (lf 15906218155) (lf 12322848423038629232654) (lf 132507057856689)) (node (node (lf 7674638256168252850316) (lf 131953073193006) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094074931) (lf 5973385237) (lf 7852630109)) (node (node (lf 1286173) (lf 16108003440) (lf 1286173) (lf 1286173)) (lf 12685107371) (lf 990912328639266970) (lf 3424567)) (node (lf 100617059377319) (lf 963883583378350214) (lf 1044962122311188646) (lf 3539303))) (node (node (node (lf 86321394720907) (lf 95667980976156) (lf 86321394720907) (lf 86321394720907)) (lf 97318524510351) (lf 44535523123217) (lf 1666395090623021106)) (node (node (lf 945853788618653843) (lf 113262180548666) (lf 945853788618653843) (lf 945853788618653843)) (lf 9002857885867424759956) (lf 12617996333166656897094) (lf 3326211)) (node (lf 1310862) (lf 4094009373) (lf 121510666338508) (lf 3522881)) (node (lf 2751782921) (lf 14564335817) (lf 132506789404841) (lf 3391859)))) (node (node (node (node (lf 1335431) (lf 3506557) (lf 1335431) (lf 1335431)) (lf 58827026554891) (lf 129206509461643) (lf 15906726091)) (node (node (lf 96216999387271) (lf 13825064995) (lf 96216999387271) (lf 96216999387271)) (lf 132503030849709) (lf 50033618231379) (lf 136905641320629)) (node (node (lf 119309428072601) (lf 119860592590926) (lf 119309428072601) (lf 119309428072601)) (lf 8120639543) (lf 8120901705) (lf 3375389)) (node (lf 811043) (lf 1679561) (lf 106993846205060452603936802) (lf 3162451))) (node (node (node (lf 11208351879) (lf 113259361976336) (lf 11208351879) (lf 11208351879)) (lf 3288703019) (lf 13758980237) (lf 132507057627309)) (node (node (lf 82209907429036952849072140) (lf 16643981347) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 92487031319405306755432466) (lf 133605361377491) (lf 136905574121688)) (node (node (lf 14698127515) (lf 14630559834) (lf 14698127515) (lf 14698127515)) (lf 833265998702641304) (lf 52233044189211) (lf 3359023)) (node (lf 1026919682631073954) (lf 56630687883271) (lf 1892455) (lf 3440993))) (node (node (node (lf 5033517067) (lf 10201096216) (lf 5033517067) (lf 5033517067)) (lf 15906349229) (lf 113813078204559) (lf 132506990739632)) (node (node (lf 5570207763) (lf 12214362166) (lf 5570207763) (lf 5570207763)) (lf 7852204085) (lf 14832804051) (lf 208914994790492)) (node (node (lf 103914654638229) (lf 16644874360) (lf 103914654638229) (lf 103914654638229)) (lf 12550758555) (lf 761947) (lf 3359035)) (node (lf 127005875314855) (lf 5436416071) (lf 66528037642343) (lf 3359083))) (node (node (node (lf 918828891648401546) (lf 113260167282716) (lf 918828891648401546) (lf 918828891648401546)) (lf 96768768688270) (lf 7583965261) (lf 134706483585203)) (node (node (lf 99516339626131) (lf 15369453626) (lf 99516339626131) (lf 99516339626131)) (lf 31339772698647) (lf 119311441748167) (lf 3514795)) (node (lf 2214830105) (lf 103916399599773) (lf 778327) (lf 3227973)) (node (lf 7046897705) (lf 15638012041) (lf 136905372803241) (lf 3277173)))) (node (node (node (node (lf 89070240874630) (lf 3408255) (lf 89070240874630) (lf 89070240874630)) (lf 90068884532266470469812234) (lf 1679437) (lf 15772246187)) (node (node (lf 113811198713999) (lf 14630469667) (lf 113811198713999) (lf 113811198713999)) (lf 132503030833297) (lf 50033618214931) (lf 1117027413064843444)) (node (node (lf 972878684850651272) (lf 128656685744206) (lf 972878684850651272) (lf 972878684850651272)) (lf 8120639541) (lf 136903762043093) (lf 3195173)) (node (lf 1859747) (lf 1876173) (lf 1053968771944571042) (lf 3359063))) (node (node (node (lf 9740205152083657170950) (lf 15369109520) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 4094042157) (lf 15906611405) (lf 1974385)) (node (node (lf 97317584773263) (lf 11677491246) (lf 97317584773263) (lf 97317584773263)) (lf 102816485367955) (lf 981902380739747986) (lf 136904768684216)) (node (node (lf 120407060603019) (lf 131956025983066) (lf 120407060603019) (lf 120407060603019)) (lf 33539064487979) (lf 12765570287955625000986) (lf 3506479)) (node (lf 56628540153895) (lf 118211393167559) (lf 1612345848116297766) (lf 3162467))) (node (node (node (lf 10403045515) (lf 10201374744) (lf 10403045515) (lf 10403045515)) (lf 26941189349415) (lf 114363102445710) (lf 1990771)) (node (node (lf 3422773267) (lf 12214640694) (lf 3422773267) (lf 3422773267)) (lf 12685058227) (lf 16443449557) (lf 3129438)) (node (node (lf 8117414157133615939724) (lf 136354877866086) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4094124077) (lf 6241869853) (lf 3506491)) (node (lf 127005875298439) (lf 7047094345) (lf 66527500754985) (lf 3309933))) (node (node (node (lf 43431850270731) (lf 126454307012636) (lf 43431850270731) (lf 43431850270731)) (lf 3288719405) (lf 7583965201) (lf 133605898215603)) (node (node (lf 954862087250813074) (lf 133053390143546) (lf 954862087250813074) (lf 954862087250813074)) (lf 1396146124410372118) (lf 14497276102) (lf 3326221)) (node (lf 2214797329) (lf 4094042145) (lf 6376054863) (lf 3162439)) (node (lf 15637749927) (lf 58829979639883) (lf 9150666052578913616040) (lf 3375481)))) (node (node (node (node (lf 1543626759) (lf 3539327) (lf 1543626759) (lf 1543626759)) (lf 102816082649227) (lf 6241787981) (lf 62129722712109)) (node (node (lf 11745222791) (lf 15435874339) (lf 11745222791) (lf 11745222791)) (lf 1466419) (lf 102158438002440724053245970) (lf 66527500640313)) (node (node (lf 50031738724379) (lf 119861129461846) (lf 50031738724379) (lf 50031738724379)) (lf 94300641405253634983526424) (lf 136903762043033) (lf 3326245)) (node (lf 1417379) (lf 47834058006599) (lf 827491) (lf 3211609))) (node (node (node (lf 900812294652502150) (lf 133050571571216) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315234829) (lf 43435743043599) (lf 1657386792527921232)) (node (node (lf 114910844559501) (lf 11677769774) (lf 114910844559501) (lf 114910844559501)) (lf 8929043885775664726162) (lf 6241820755) (lf 1925339)) (node (node (lf 12550627467) (lf 15436914790) (lf 12550627467) (lf 12550627467)) (lf 1414163272303001626) (lf 14698569931) (lf 3277107)) (node (lf 56628540137479) (lf 127008023109831) (lf 128108608413863) (lf 3408231))) (node (node (node (lf 13624369291) (lf 131951596797976) (lf 13624369291) (lf 13624369291)) (lf 1360113478899417102) (lf 62127843434573) (lf 63228563054643)) (node (node (lf 14161191059) (lf 131953610063926) (lf 14161191059) (lf 14161191059)) (lf 16443187381) (lf 9003002018649834406036) (lf 3227907)) (node (node (lf 10738679950) (lf 133057014022256) (lf 10738679950) (lf 10738679950)) (lf 4094124077) (lf 6241755165) (lf 3408193)) (node (lf 8486322024707295297670) (lf 14027399367) (lf 108807751456828358694338600) (lf 3457393))) (node (node (node (lf 43433863536651) (lf 136349911810076) (lf 43433863536651) (lf 43433863536651)) (lf 62125695688721) (lf 132505178595529) (lf 66528306159701)) (node (node (lf 47832446984211) (lf 14630469699) (lf 47832446984211) (lf 47832446984211)) (lf 12349530290) (lf 66526426882133) (lf 3490065)) (node (lf 10805813393) (lf 175925887369248) (lf 5973352481) (lf 3162443)) (node (lf 15637881001) (lf 99740291179273090748661770) (lf 59930564976683) (lf 3506553))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3391869) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831877675) (lf 129207314784459) (lf 1630361895557480490)) (node (node (lf 96216999387275) (lf 12482723875) (lf 96216999387275) (lf 96216999387275)) (lf 7583703057) (lf 941365585509941392) (lf 8121131061)) (node (node (lf 48932092846089) (lf 16241279043) (lf 48932092846089) (lf 48932092846089)) (lf 3825655861) (lf 66526426882073) (lf 3277083)) (node (lf 319523) (lf 811075) (lf 1585317652275527712) (lf 3490127))) (node (node (node (lf 4765048839) (lf 100065222246416) (lf 4765048839) (lf 4765048839)) (lf 8633859947400709554314) (lf 14027432139) (lf 110016382146554406048989228)) (node (node (lf 1187857) (lf 16107462768) (lf 1187857) (lf 1187857)) (lf 63225610002451) (lf 133605361361107) (lf 136905641238745)) (node (node (lf 10537361555) (lf 131955757547606) (lf 10537361555) (lf 10537361555)) (lf 136901614297241) (lf 1117012018962432152) (lf 3244331)) (node (lf 1482925) (lf 56630687948871) (lf 1908965) (lf 3318163))) (node (node (node (lf 5033287691) (lf 95667712540696) (lf 5033287691) (lf 5033287691)) (lf 12685025453) (lf 114912858300615) (lf 132507057660081)) (node (node (lf 7674638256168252850312) (lf 133052584837166) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7852171315) (lf 7852499029) (lf 7852630077)) (node (node (lf 33537319477275) (lf 16241279077) (lf 33537319477275) (lf 33537319477275)) (lf 102816351084699) (lf 1810525) (lf 3522871)) (node (lf 96218610196615) (lf 1035941177416278150) (lf 127558852591782) (lf 3211625))) (node (node (node (lf 95118293082253) (lf 100066027552796) (lf 95118293082253) (lf 95118293082253)) (lf 97318524477583) (lf 7583965263) (lf 16443662563)) (node (node (lf 10182981059645284720658) (lf 117660227125306) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1499191) (lf 12617996333166656897046) (lf 3350935)) (node (lf 1261710) (lf 499757) (lf 121510666338460) (lf 3547567)) (node (lf 7046766631) (lf 15638077641) (lf 136904835915977) (lf 3424627)))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (lf 58827831861259) (lf 981897982156300426) (lf 15906726059)) (node (node (lf 113809185431687) (lf 13825761358) (lf 113809185431687) (lf 113809185431687)) (lf 97318524493969) (lf 63227757764691) (lf 136905641074869)) (node (node (lf 119309428007049) (lf 13825253454) (lf 119309428007049) (lf 119309428007049)) (lf 66524279136297) (lf 5973286937) (lf 3490077)) (node (lf 1368227) (lf 1745097) (lf 106994141352965631956762658) (lf 3277139))) (node (node (node (lf 13355835527) (lf 117657408552976) (lf 13355835527) (lf 13355835527)) (lf 4094009387) (lf 14832771277) (lf 1080994218402152620)) (node (node (lf 82209907429036952849072136) (lf 16644333688) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 102816619602099) (lf 120410953375891) (lf 136905574121656)) (node (node (lf 102814874558611) (lf 15369715802) (lf 102814874558611) (lf 102814874558611)) (lf 1116994424628740264) (lf 51133398278219) (lf 3408175)) (node (lf 1368103) (lf 98530627489893313900199942) (lf 57731273482311) (lf 3490145))) (node (node (node (lf 9597722763) (lf 113259898847256) (lf 9597722763) (lf 9597722763)) (lf 15906218125) (lf 114363102478534) (lf 132506990543024)) (node (node (lf 1812127763) (lf 113261912113206) (lf 1812127763) (lf 1812127763)) (lf 7852236853) (lf 16443416787) (lf 208914994790460)) (node (node (lf 6936696433977169445004) (lf 128658296356966) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 846779546229620890) (lf 6241869853) (lf 3391803)) (node (lf 100617059360903) (lf 5973286983) (lf 62129454243913) (lf 3391851))) (node (node (node (lf 918828892453707914) (lf 117658213859356) (lf 918828892453707914) (lf 918828892453707914)) (lf 96768768655502) (lf 5436448785) (lf 16309313747)) (node (node (lf 117108525670547) (lf 126456320278586) (lf 117108525670547) (lf 117108525670547)) (lf 1396146674501828646) (lf 118761685926086) (lf 3547567)) (node (lf 2214830097) (lf 103916332548268) (lf 778319) (lf 3260741)) (node (lf 11879653543) (lf 1663051) (lf 9150666052579048063176) (lf 3309941)))) (node (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (lf 102816082665643) (lf 5436448843) (lf 1062978719843958954)) (node (node (lf 11745222795) (lf 14631067738) (lf 11745222795) (lf 11745222795)) (lf 132503030800529) (lf 63227757748243) (lf 2039929)) (node (node (lf 972878685320454280) (lf 131955220676686) (lf 972878685320454280) (lf 972878685320454280)) (lf 3825541145) (lf 119311441764505) (lf 3227941)) (node (lf 434221) (lf 1876181) (lf 1089997568963535010) (lf 3408215))) (node (node (node (lf 84122371432583) (lf 126453501706256) (lf 84122371432583) (lf 84122371432583)) (lf 3288702989) (lf 8707854109071898132620) (lf 62129722695729)) (node (node (lf 114909770817679) (lf 113261375242286) (lf 114909770817679) (lf 114909770817679)) (lf 102816619585683) (lf 1089990970819895442) (lf 1990891)) (node (node (lf 120409073885339) (lf 133055537627226) (lf 120409073885339) (lf 120409073885339)) (lf 33539064422427) (lf 12765570287955624935450) (lf 3522863)) (node (lf 30239724199943) (lf 127007486189767) (lf 1612345848116068390) (lf 3309923))) (node (node (node (lf 11476787339) (lf 15369175064) (lf 11476787339) (lf 11476787339)) (lf 26941189349391) (lf 113813011087502) (lf 64329148555347)) (node (node (lf 5570256915) (lf 15369420854) (lf 5570256915) (lf 5570256915)) (lf 16443154611) (lf 14564368533) (lf 3162371)) (node (node (lf 8117414155484147122316) (lf 131957099724906) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 4094124061) (lf 761941) (lf 3522875)) (node (lf 6715398561535624495238) (lf 7047159881) (lf 66528037642313) (lf 3285391))) (node (node (node (lf 25839664226311) (lf 128653330300956) (lf 25839664226311) (lf 25839664226311)) (lf 3288719401) (lf 101553901283135817486237712) (lf 1099011914909499570)) (node (node (lf 954862087519273109) (lf 136351925076026) (lf 954862087519273109) (lf 954862087519273109)) (lf 101717107957927) (lf 14430126278) (lf 3211535)) (node (lf 270361) (lf 3825606689) (lf 6241853521) (lf 3211591)) (node (lf 12416589993) (lf 50033081278475) (lf 1925227) (lf 3408249)))) (node (node (node (node (lf 2617368583) (lf 83572547584016) (lf 2617368583) (lf 2617368583)) (lf 129205167055019) (lf 7315529805) (lf 7315742797)) (node (node (lf 13892706439) (lf 15436374118) (lf 13892706439) (lf 13892706439)) (lf 32439284441139) (lf 102158438020455122562727954) (lf 1693419988130267224)) (node (node (lf 50031738707987) (lf 14362124374) (lf 50031738707987) (lf 50031738707987)) (lf 101717107974297) (lf 136903762026649) (lf 3162407)) (node (lf 1482915) (lf 56630151028807) (lf 860261) (lf 3359067))) (node (node (node (lf 1138699) (lf 136349106503696) (lf 1138699) (lf 1138699)) (lf 11879686315) (lf 12322848423588720623686) (lf 1657386792527921200)) (node (node (lf 114910844559497) (lf 15369355310) (lf 114910844559497) (lf 114910844559497)) (lf 8929061900174174208146) (lf 7852433491) (lf 1925307)) (node (node (lf 14698111115) (lf 15704342629) (lf 14698111115) (lf 14698111115)) (lf 1414163272302936090) (lf 120410684874907) (lf 3309875)) (node (lf 88858040197222780681601030) (lf 118211393151111) (lf 127008828350631) (lf 3424615))) (node (node (node (lf 13624500363) (lf 133051108442136) (lf 13624500363) (lf 13624500363)) (lf 1360113478899384334) (lf 44535523155985) (lf 1666395641519816786)) (node (node (lf 12013756563) (lf 133053121708086) (lf 12013756563) (lf 12013756563)) (lf 12685058197) (lf 1761367) (lf 3260675)) (node (node (lf 10738679950) (lf 136355548954736) (lf 10738679950) (lf 10738679950)) (lf 4094124061) (lf 761885) (lf 3440961)) (node (lf 1384489) (lf 14564270279) (lf 108807751488355205353373736) (lf 3482023))) (node (node (node (lf 43433863536647) (lf 11677319203) (lf 43433863536647) (lf 43433863536647)) (lf 3288702993) (lf 114912858284177) (lf 66528306159669)) (node (node (lf 47832446984199) (lf 1876035) (lf 47832446984199) (lf 47832446984199)) (lf 101167352135846) (lf 5973401673) (lf 3277077)) (node (lf 10805780625) (lf 175925618933792) (lf 1585318752055656528) (lf 3244363)) (node (lf 15637749897) (lf 99740291233316286277107722) (lf 58830516477995) (lf 3539321))))) (node (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (lf 32438747488267) (lf 129207314800843) (lf 15906726115)) (node (node (lf 113809185431691) (lf 12483584058) (lf 113809185431691) (lf 113809185431691)) (lf 91882494582086001678942224) (lf 1080978823225868432) (lf 112434528969722038816768052)) (node (node (lf 119307817394325) (lf 16643981379) (lf 119307817394325) (lf 119307817394325)) (lf 3825655849) (lf 8120901717) (lf 3293467)) (node (lf 352291) (lf 630857) (lf 1859683) (lf 3539279))) (node (node (node (lf 11208302727) (lf 102264245534736) (lf 11208302727) (lf 11208302727)) (lf 8633913990596238000266) (lf 14832738507) (lf 132507057873101)) (node (node (lf 44532435656719) (lf 16241279011) (lf 44532435656719) (lf 44532435656719)) (lf 92484965266054652776169490) (lf 120410819158163) (lf 136905641107641)) (node (node (lf 10537361547) (lf 133055269191766) (lf 10537361547) (lf 10537361547)) (lf 136901614280857) (lf 1117012018828214424) (lf 3309867)) (node (lf 1876141) (lf 47834057990151) (lf 1941733) (lf 3375457))) (node (node (node (lf 2885902347) (lf 100065759117336) (lf 2885902347) (lf 2885902347)) (lf 11879686285) (lf 114912858300559) (lf 132506789224625)) (node (node (lf 7674638256168252833928) (lf 136351119769646) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094107701) (lf 7852433429) (lf 7852499005)) (node (node (lf 85837127663781805736280084) (lf 16242221170) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12550824107) (lf 6241869909) (lf 3211577)) (node (lf 127005338443943) (lf 1035945575462789254) (lf 127008761233574) (lf 3309929))) (node (node (node (lf 112710479126669) (lf 102265050841116) (lf 112710479126669) (lf 112710479126669)) (lf 96218744414351) (lf 5436465169) (lf 16443662547)) (node (node (lf 86321931657363) (lf 119859250413626) (lf 86321931657363) (lf 86321931657363)) (lf 31339772796967) (lf 12617996333166656798742) (lf 3449251)) (node (lf 1318945) (lf 499741) (lf 121510666272924) (lf 3178821)) (node (lf 3825606697) (lf 14027399305) (lf 136904835915945) (lf 3506547)))) (node (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (lf 90067113590792198824411146) (lf 1053955576194228362) (lf 130307900137643)) (node (node (lf 11745239183) (lf 14362001443) (lf 11745239183) (lf 11745239183)) (lf 132503030849705) (lf 63228026200147) (lf 1117027414004498612)) (node (node (lf 972865490711117960) (lf 15369617486) (lf 972865490711117960) (lf 972865490711117960)) (lf 66524279136281) (lf 8120901657) (lf 3522845)) (node (lf 1400995) (lf 1876169) (lf 106994141370980030466244642) (lf 3293523))) (node (node (node (lf 13356032135) (lf 119856431841296) (lf 13356032135) (lf 13356032135)) (lf 3020251149) (lf 15906513101) (lf 1067481769849749676)) (node (node (lf 82209907429036952849055752) (lf 100067235512366) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 100617462112403) (lf 133605092909203) (lf 136905573990584)) (node (node (lf 120407060603027) (lf 126458467762266) (lf 120407060603027) (lf 120407060603027)) (lf 1116994424494424216) (lf 12765570287955625001034) (lf 3440943)) (node (lf 30239724216359) (lf 98531217785703672605851654) (lf 57731273482279) (lf 3514795))) (node (node (node (lf 10403029131) (lf 117657945423896) (lf 10403029131) (lf 10403029131)) (lf 8707709976289488486540) (lf 936862535504150670) (lf 132506722107568)) (node (node (lf 3422740499) (lf 117659958689846) (lf 3422740499) (lf 3422740499)) (lf 7852171285) (lf 14295916693) (lf 208914994659388)) (node (node (lf 8117288054694580748428) (lf 131956831289446) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1548349) (lf 6241869909) (lf 3440955)) (node (lf 127005875364007) (lf 7047028807) (lf 62129454243881) (lf 3457387))) (node (node (node (lf 1171471) (lf 119857237147676) (lf 1171471) (lf 1171471)) (lf 96218677297294) (lf 7583965257) (lf 16309313715)) (node (node (lf 99516339658901) (lf 128655343566906) (lf 99516339658901) (lf 99516339658901)) (lf 1396146674501828630) (lf 14497276114) (lf 3383707)) (node (lf 2214830097) (lf 4094107697) (lf 6376087639) (lf 3293509)) (node (lf 12416524455) (lf 50033081294923) (lf 8855486620552901755048) (lf 3342709)))) (node (node (node (node (lf 1006706695) (lf 3473791) (lf 1006706695) (lf 1006706695)) (lf 96218878664843) (lf 6241755211) (lf 1941613)) (node (node (lf 13892706443) (lf 1876003) (lf 13892706443) (lf 13892706443)) (lf 797232803100295312) (lf 63228026183699) (lf 66528306077785)) (node (node (lf 1269787) (lf 133054732320846) (lf 1269787) (lf 1269787)) (lf 8120639529) (lf 136903762043081) (lf 3260709)) (node (lf 10773348927599370633250) (lf 125358554317000) (lf 1089999767986790562) (lf 3424599))) (node (node (node (lf 92919001391241) (lf 128652524994576) (lf 92919001391241) (lf 92919001391241)) (lf 7315267629) (lf 1695823) (lf 62129722499121)) (node (node (lf 114910844559503) (lf 117659421818926) (lf 114910844559503) (lf 114910844559503)) (lf 133603213631667) (lf 1744981) (lf 1990875)) (node (node (lf 12550627475) (lf 136354072559706) (lf 12550627475) (lf 12550627475)) (lf 32439015923739) (lf 12765570287405265141786) (lf 3211569)) (node (lf 56628540203047) (lf 113812943986823) (lf 1612345298024710182) (lf 3342691))) (node (node (node (lf 13624270987) (lf 126454038577176) (lf 13624270987) (lf 13624270987)) (lf 25841409253391) (lf 1712209) (lf 64329148555315)) (node (node (lf 5570453523) (lf 126456051843126) (lf 5570453523) (lf 5570453523)) (lf 12685090997) (lf 16443482325) (lf 3187075)) (node (node (lf 8117414157133615890572) (lf 133056611369066) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 499771) (lf 6241820701) (lf 3350935)) (node (lf 8486285992611741450374) (lf 5973286921) (lf 66528037642281) (lf 3375473))) (node (node (node (lf 43431850270727) (lf 131951865233436) (lf 43431850270727) (lf 43431850270727)) (lf 3288719377) (lf 132505178595533) (lf 2007157)) (node (node (lf 30238247673863) (lf 13825065027) (lf 30238247673863) (lf 30238247673863)) (lf 101167352135846) (lf 1777753) (lf 3326223)) (node (lf 270353) (lf 175925887434800) (lf 6241853473) (lf 3342663)) (node (lf 15637815465) (lf 58829174300683) (lf 59930565173323) (lf 3424633)))) (node (node (node (node (lf 4764852231) (lf 85771570872336) (lf 4764852231) (lf 4764852231)) (lf 129204361715851) (lf 5436448781) (lf 7315742765)) (node (node (lf 113811198697607) (lf 15704342563) (lf 113811198697607) (lf 113811198697607)) (lf 63225878454323) (lf 120410953392339) (lf 1693419988130267192)) (node (node (lf 50031738707979) (lf 15369683030) (lf 50031738707979) (lf 50031738707979)) (lf 136901614297269) (lf 136903761928345) (lf 3260711)) (node (lf 1417385) (lf 43435608825863) (lf 893029) (lf 3391835))) (node (node (node (lf 2885787659) (lf 85772107743256) (lf 2885787659) (lf 2885787659)) (lf 12684992683) (lf 12322848423588720623630) (lf 1657386792527724592)) (node (node (lf 114910844690577) (lf 126455514972206) (lf 114910844690577) (lf 114910844690577)) (lf 1482805) (lf 6241853525) (lf 1794235)) (node (node (lf 14698373275) (lf 15705350250) (lf 14698373275) (lf 14698373275)) (lf 1414162721943142426) (lf 14698569883) (lf 3326259)) (node (lf 88859811084653856798556166) (lf 127007486173319) (lf 127558852821190) (lf 3457383))) (node (node (node (lf 7453250302387237781643) (lf 136349643374616) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1360112928808026126) (lf 5436465225) (lf 1666395641519816754)) (node (node (lf 14161240211) (lf 136351656640566) (lf 14161240211) (lf 14161240211)) (lf 16443220149) (lf 48934106587207) (lf 3285391)) (node (node (lf 1310874) (lf 136355683172466) (lf 1310874) (lf 1310874)) (lf 4094074909) (lf 121510733455517) (lf 3473729)) (node (lf 3288670247) (lf 15638012103) (lf 136905372803303) (lf 3506545))) (node (node (node (lf 9961593089371192508422) (lf 11678277678) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 7583703085) (lf 132505178595473) (lf 7852679253)) (node (node (lf 10256632912558071889926) (lf 15435874371) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 12349530278) (lf 8120901719) (lf 3162391)) (node (lf 88521223381137) (lf 581699) (lf 1585318752055656480) (lf 3342667)) (node (lf 1400875) (lf 120410416455883) (lf 1630362445917470794) (lf 3187075))))) (node (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (lf 58827831894059) (lf 120410416439435) (lf 130307900334251)) (node (node (lf 9731956871) (lf 1335363) (lf 9731956871) (lf 9731956871)) (lf 97318524526737) (lf 1728595) (lf 136905641320661)) (node (node (lf 119309428007061) (lf 117661569302606) (lf 119309428007061) (lf 119309428007061)) (lf 3825655833) (lf 5973385241) (lf 3326235)) (node (lf 417827) (lf 11953940565911115726914) (lf 63229100089443) (lf 3244369))) (node (node (node (lf 13355786375) (lf 9664225296) (lf 13355786375) (lf 13355786375)) (lf 1417261) (lf 15906480331) (lf 132507057873069)) (node (node (lf 82208726765350394861289480) (lf 16241680498) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 92487031301390908245950482) (lf 133604958691475) (lf 136904835801273)) (node (node (lf 12550643867) (lf 136353804124246) (lf 12550643867) (lf 12550643867)) (lf 136901614182553) (lf 1794139) (lf 3326251)) (node (lf 1876149) (lf 56630151012359) (lf 2007269) (lf 3408225))) (node (node (node (lf 5033385995) (lf 102264782405656) (lf 5033385995) (lf 5033385995)) (lf 15906250925) (lf 114912858267791) (lf 132506990739664)) (node (node (lf 1204243) (lf 102266795671606) (lf 1204243) (lf 1204243)) (lf 3825639445) (lf 14564368595) (lf 7315628093)) (node (node (lf 85837127663781805736280076) (lf 16643981413) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12550824091) (lf 6241869901) (lf 3326265)) (node (lf 100616656707719) (lf 1646665) (lf 1908841) (lf 3342697))) (node (node (node (lf 112711552868493) (lf 10469531676) (lf 112711552868493) (lf 112711552868493)) (lf 96768768688294) (lf 62127843434513) (lf 134706483716307)) (node (node (lf 99516071190675) (lf 12483076154) (lf 99516071190675) (lf 99516071190675)) (lf 31339772796951) (lf 12617996332616565440534) (lf 3482023)) (node (lf 2214830105) (lf 103916399665309) (lf 778331) (lf 3195205)) (node (lf 7046832169) (lf 15638143177) (lf 136905372803273) (lf 3539315)))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (lf 90068884478223274941366282) (lf 1053962173263995018) (lf 15772442795)) (node (node (lf 13892722831) (lf 14362632278) (lf 13892722831) (lf 13892722831)) (lf 132503030849681) (lf 63228026216531) (lf 1103514964915290292)) (node (node (lf 972878685320454292) (lf 126457662455886) (lf 972878685320454292) (lf 972878685320454292)) (lf 3825639449) (lf 103972048106303450790821912) (lf 3178789)) (node (lf 1466531) (lf 1745101) (lf 133606435250403) (lf 3342675))) (node (node (node (lf 891803995215036551) (lf 9664503824) (lf 891803995215036551) (lf 891803995215036551)) (lf 7315234859) (lf 14027432077) (lf 1080994217999302828)) (node (node (lf 79724190736521) (lf 102266258800686) (lf 79724190736521) (lf 79724190736521)) (lf 133602945179827) (lf 1089990970954121427) (lf 1121530463204868280)) (node (node (lf 102814874558603) (lf 128657491050586) (lf 102814874558603) (lf 102814874558603)) (lf 1531963) (lf 104575551798932480008470554) (lf 3457327)) (node (lf 56628003282983) (lf 98531217821732469624815622) (lf 1612345848116297798) (lf 3539297))) (node (node (node (lf 11476770955) (lf 119856968712216) (lf 11476770955) (lf 11476770955)) (lf 1433647) (lf 114363102478478) (lf 1085497268139327664)) (node (node (lf 5570224147) (lf 119858981978166) (lf 5570224147) (lf 5570224147)) (lf 12416622771) (lf 14832836821) (lf 208914457788476)) (node (node (lf 8117414157133615939732) (lf 133056342933606) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094124085) (lf 6241869901) (lf 3473723)) (node (lf 127005338427527) (lf 5973352521) (lf 66527500755017) (lf 3244397))) (node (node (node (lf 25839664226315) (lf 15369207836) (lf 25839664226315) (lf 25839664226315)) (lf 1450033) (lf 5436416017) (lf 16309182643)) (node (node (lf 117108525703317) (lf 131953878499386) (lf 117108525703317) (lf 117108525703317)) (lf 1396146674501730326) (lf 118761685926086) (lf 3293449)) (node (lf 270365) (lf 4094107681) (lf 6376087631) (lf 3342661)) (node (lf 11342766217) (lf 58829979623499) (lf 9150634525732254580904) (lf 3252619)))) (node (node (node (node (lf 2617319431) (lf 3506559) (lf 2617319431) (lf 2617319431)) (lf 129204361732267) (lf 7315497035) (lf 7584194667)) (node (node (lf 113811198697611) (lf 1335397) (lf 113811198697611) (lf 113811198697611)) (lf 1080961228892078224) (lf 102157552558725185994768402) (lf 66528305946681)) (node (node (lf 32437539397643) (lf 136353267253326) (lf 32437539397643) (lf 32437539397643)) (lf 8120639513) (lf 119311441666201) (lf 3309861)) (node (lf 1384611) (lf 1630279) (lf 1876069) (lf 3490135))) (node (node (node (lf 900812294115631238) (lf 131951059927056) (lf 900812294115631238) (lf 900812294115631238)) (lf 7315365933) (lf 44535523139655) (lf 62129454063665)) (node (node (lf 114909770817677) (lf 119858445107246) (lf 114909770817677) (lf 114909770817677)) (lf 133602945163411) (lf 5973385299) (lf 1990843)) (node (node (lf 14698111123) (lf 15435874405) (lf 14698111123) (lf 14698111123)) (lf 1414163272303001642) (lf 14832853195) (lf 3162419)) (node (lf 56628003266567) (lf 127008023060679) (lf 128108608643239) (lf 3359079))) (node (node (node (lf 11476885643) (lf 128653061865496) (lf 11476885643) (lf 11476885643)) (lf 1360113478899417126) (lf 5436465229) (lf 64329148424243)) (node (node (lf 12013707411) (lf 128655075131446) (lf 12013707411) (lf 12013707411)) (lf 12416622741) (lf 16443416725) (lf 3195139)) (node (node (lf 10805797007) (lf 136355146301546) (lf 10805797007) (lf 10805797007)) (lf 4094124085) (lf 761933) (lf 3375425)) (node (lf 8486322021408760414342) (lf 99135754527527676485877768) (lf 108807456308923179341512744) (lf 3408241))) (node (node (node (lf 43433863553039) (lf 133051376877596) (lf 43433863553039) (lf 43433863553039)) (lf 7583703087) (lf 114912858316945) (lf 8121131123)) (node (node (lf 47832447000599) (lf 14362001475) (lf 47832447000599) (lf 47832447000599)) (lf 101167352135846) (lf 5973401685) (lf 3375377)) (node (lf 10805813401) (lf 175925887434784) (lf 6241787937) (lf 3424585)) (node (lf 12416524425) (lf 99739700883462732043010058) (lf 59930565173291) (lf 3449251)))) (node (node (node (node (lf 2617434119) (lf 10939924496) (lf 2617434119) (lf 2617434119)) (lf 6862972516324592599178) (lf 7315628109) (lf 7584194637)) (node (node (lf 13892968591) (lf 15704809578) (lf 13892968591) (lf 13892968591)) (lf 32439284424723) (lf 133605092925651) (lf 1693419988130136120)) (node (node (lf 10404224881745549475850) (lf 126458199326806) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 101717107875993) (lf 1117012018962530504) (lf 3326247)) (node (lf 1482921) (lf 56630687899719) (lf 958565) (lf 3490139))) (node (node (node (lf 1812062219) (lf 10200834072) (lf 1812062219) (lf 1812062219)) (lf 11611234445) (lf 12322848423588720590862) (lf 1657386792259289136)) (node (node (lf 7674638247921714299016) (lf 128654538260526) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3825639475) (lf 7852466261) (lf 133056612221114)) (node (node (lf 8043618171440365453450) (lf 16107044965) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 12685107379) (lf 14698504347) (lf 3359031)) (node (lf 88859811120682653817520134) (lf 127008023044231) (lf 127558852821158) (lf 3506535))) (node (node (node (lf 9887797121271134789642) (lf 10940022812) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 97318524510375) (lf 62127843434569) (lf 1666395641519685682)) (node (node (lf 14161436819) (lf 12482797626) (lf 14161436819) (lf 14161436819)) (lf 16443154581) (lf 48934106488855) (lf 3293443)) (node (lf 10738679950) (lf 499765) (lf 121510733389981) (lf 3506497)) (node (lf 3825541159) (lf 13490512009) (lf 132506789404873) (lf 3359091))) (node (node (node (lf 9961593105863866925062) (lf 12214255651) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 3288670225) (lf 132505178579089) (lf 7852679221)) (node (node (lf 10256777027746147745798) (lf 15704342595) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 12282380454) (lf 5973401625) (lf 3162395)) (node (lf 88521156264080) (lf 614467) (lf 1585318752055590944) (lf 3359055)) (node (lf 32438747504683) (lf 129206509478091) (lf 1630362445917470762) (lf 3219847))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x257e14182771041 0x118c4b0c56b0875 0xdf41c185ae92c7 0x60c0c485b092cb) (w 0x25a61f0839492cf 0x25ae22983d9089d 0x25b62d7839709d5 0x21524b7c80f0f6d)) (q (w 0x25ce2e489718a1a 0x21624bac80f0ead 0x113a4bbc95b0a1a 0x25ee048897988ee) (w 0xdec3b0c6eb0ec1 0x25c64b8895092fb 0x1d6c4bfc7f70fe9 0x26062c785bc8eb7))) (q (q (w 0x1ca228bc5170729 0x1fdc3d44983901e 0x1a6a3fac7f5130b 0x205c36849878b92) (w 0x1bb440686d09313 0x1e924c6c7f11317 0x203c406498f901e 0x16044c8c6d10f4a)) (q (w 0x26564b787f09327 0x1e943a4c80f0e91 0x25342388832932f 0x1db43d187169333) (w 0x26761c3899b832a 0x1ef24cfc98d0d3d 0x268e2da89a18dce 0x261a4d2c1ed05f1)))) (q (q (q (w 0x1fc434e49a7931a 0x1ca64ba87289353 0x17c24d5c30105f1 0x108c4b449ad83e2) (w 0x1f524d8c451135f 0x26d640689b3901e 0x26de2e486d10c7e 0xe524dcc389081d)) (q (w 0xbe223bc47708f6 0x1eb437c447b856e 0x9b24ddc7dd0df3 0x6d412b49bd8436) (w 0x27064c187d4937f 0x21d24e1c27706f5 0x20624e2c9310a96 0x21d24e3c6d10dd6))) (q (q (w 0x5c42c049c986a6 0x15a448c49cb88e2 0x26c422949cd8ace 0x273e10382589363) (w 0x238c47984fd1325 0x152c0bb886a93a3 0x13f42868919109a 0x274e0b285810afe)) (q (w 0x16044eac6990c7d 0x1d5c3d287d506f6 0x24641dc892c93af 0x1c3c3fe873693b3) (w 0xbaa153c195054e 0x16e42f747378612 0xd541ba49db87ba 0x1a4616c869093bb))))) (q (q (q (q (w 0x277e34183570d95 0x2786326842d0c91 0x13c24f1c0250071 0x1eda4f2c3d907c2) (w 0x17242d986391366 0x11d41ca47b78c2e 0x1d5a4f3c3d90786 0x131c4d749e98e92)) (q (w 0x27ae0e685be935f 0x1e9a4f6c5190d61 0x241a4f7c803100a 0x27c0af49f1813e) (w 0x27d6447801093e7 0x27de456809f1195 0x1eaa4fcc6ed1001 0x27f63af89fb8f5a))) (q (q (w 0x1f6c3c049ff8afe 0x1e0e3d687829403 0x1d62372c6e50e81 0x423a0c803100a) (w 0x1e6a501c12d0262 0x281e3d28a05901e 0x1d2a374c6e90ea1 0x1ba43cf4a09900a)) (q (w 0x221450188e48dd3 0x224e44980109407 0x280c099812b025e 0x282e50288009407) (w 0x494442c8850021 0x1f4c38a4a0d8246 0x38e07181950df6 0x1b4237dc3b90895)))) (q (q (q (w 0x271c3a148139026 0x145e2898516938f 0x283e45b809f1211 0x284644980951211) (w 0x96c509c6e70e5d 0x2540084a158eba 0x15ac2b4888f120e 0x28662b488b4942f)) (q (w 0x1cfa50dc5671255 0x1d6c34f473f901e 0x287e39f8756943b 0x1e42510c7f70f29) (w 0x22040084791901e 0x28963ed88149447 0x96c397c6d10e5e 0x1cce3758732944f))) (q (q (w 0x28a64668309124d 0x2372515c1cd05fd 0x200a516c8cd09fa 0x14643564a2f900a) (w 0x1d143ff87109463 0xc8c17c4745832a 0x28d604a815e9467 0x1ce251bc09f04d1)) (q (w 0xaa638a82a90dba 0x1b7648e888f0351 0x1c6239cc765070d 0x266a371c1950dc6) (w 0x57a38cc387058e 0x4d40ae488f8126 0x28e62b388929337 0x238a51dc9fd06f1)))))) (q (q (q (q (q (w 0x12ac2764a3d8ad2 0x62c0c782fe947f 0x4e409a88929483 0x24c0b14a43827a) (w 0x58a523c139148b 0x27bc2c14a49813e 0x293650a83789497 0x42527c13702b9)) (q (w 0x203c3bf4a51826e 0x1e7252ac7a514a7 0x177448f479d900a 0x17842e14a579246) (w 0x1edc45e4a59838a 0x1ede46288c1117e 0x24b252dc1cd04d9 0x203252ec94f091e))) (q (q (w 0x297e368837912ea 0xd944304a6186ca 0x29961b2887294c7 0xc62533c5c90b65) (w 0x423a2c9470e8a 0x29040084a6990fa 0x222e44580109483 0x25c535c21904d1)) (q (w 0x29be4f3864c94db 0x144c538c4a109d9 0x7560c581d494e7 0x192c32483e30bdd) (w 0x205e3d6881694eb 0x29de2d185a70d55 0x193253cc2b305f1 0x121253dc3e107ce)))) (q (q (q (w 0x114422983e10846 0x29fe37387d894fb 0x2a0645a84fd1189 0x2a0e2d2842d0c5d) (w 0x2a161c5838f0909 0x11423e4c80f0f91 0x81c19d4a87877a 0x9d41bd4a8986b6)) (q (w 0x9d450a837a9517 0x1f8e3fb87e2942b 0x114c546c423081d 0x203c3ef4a8f88a2) (w 0x2a460bb815c901f 0x20b2549c1f30529 0x283c04781b5142a 0x1b42b585671212))) (q (q (w 0x2a5e04d8010952b 0x2a66366874106ed 0x24b254dc55b06ca 0x2a6a54ec8cf036a) (w 0x203c3ea4a9b82de 0x1b344fc87de953f 0x1f7e150835b0cba 0x1a824fcc12302b9)) (q (w 0x192c4a94aa18fe2 0x2a962d2862c9547 0xdda4cbc9970b05 0x27a419c4aa78eae) (w 0x1b4a555c3771553 0xc3878aad8ffa 0x8041048aaf832a 0x238404788249563))))) (q (q (q (q (w 0x290c043882c9567 0x20143f04ab5827a 0x2ade40787f08fc3 0x97255cc26f0c95) (w 0x1ca41bc4abb840e 0x9d41aa872984b2 0x2afe14c82f4957b 0x1b4e36a86d30005)) (q (w 0x1ee236ac3d90789 0x28bc3eb4ac19412 0x2b0e33b865e8faf 0x1b5622986d5089d) (w 0x1caa562c23b0449 0x2172563c74b100a 0xcea564c3070612 0x81c46249e993d2))) (q (q (w 0xc1c4634acb91e6 0x21a41848a9a959b 0x245254dc6770ad6 0x15ac4654acf8ad6) (w 0x2b4e2b5891695a3 0x2b562b3856b1211 0xcf256bc4790729 0x6d412e4ad98542)) (q (w 0x1bae375875295b7 0x1b323a9c6770d99 0x16d256ec55b06b6 0x16842c94adf836a) (w 0x1d2440045938322 0x2b8e04d816095c3 0xdea572c569120d 0x17245504ae78612)))) (q (q (q (w 0x11c413c863e9543 0x18fc4d9877e95d3 0x1b9e373875c8eff 0x1f623aec3531555) (w 0xa8433046e78dce 0x26ce54f86608fb3 0xbb254fc56b15c9 0x1f3250fc377143e)) (q (w 0x7ac13447cd8fb6 0x16d45608ad89557 0x2b962c381b5040e 0x1f2a575c2a10671) (w 0x15ac44547cb900a 0x2bbe23c845095db 0x962578c6eb066d 0x25454b49c19382))) (q (q (w 0x2382440c88115a2 0x159c5084a978ad6 0x2bce56a84350136 0x4d457ac56711c9) (w 0x18543234af7826e 0x2bee137864c95f3 0x24ba57ec5671259 0x15ac4874aff8ace)) (q (w 0x2c0e1848ad29603 0x1d943c4c7fd0f11 0x2c1e1c38497160b 0x1d943bcc7fd0ef1) (w 0x24d2584c38707ee 0x27c5344a5194a2 0x9d441b4b0b8136 0x93c13b8b0d9182))))))) (q (q (q (q (q (q (w 0x2c364af8b0c961f 0xbe2588c6170d9d 0x26c0b14b138532 0x2c5e1ed83c2962b) (w 0x114258cc4f309da 0x185c31e4b1b8052 0x1eee3fb87ba963b 0x114a4d2c9a503a9)) (q (w 0x1442274b1f8772 0x2c8e01684f29643 0x13b4592c4cf0729 0x113a593c42b13ca) (w 0xb42264b29813e 0xf6c2764b2b8052 0x2cbe09b8162965b 0x13c2598c1a3052d))) (q (q (w 0x7d42f749af935e 0x13ca599c6470c96 0xa6417f4b358776 0x2ce60ce832c966f) (w 0x1aa435882d90d1d 0x2cf61fe844c9677 0xc0459fc5c70d61 0x1ab40fc85ec9683)) (q (w 0x8741364b438d52 0x2d1e3e68600968b 0xbfa5a4c09f08a5 0x2d3606d8b4b934a) (w 0x21040084b4f82ba 0x1bb440086ce9083 0xc55687648ddb 0xa7c5574765870e)))) (q (q (q (w 0x65c0084aad8536 0x1aa42d38b3a832f 0x2d4e040815e96a3 0x1aaa5aac2b505fd) (w 0x2b625abc3010b8e 0xc1c4214b59958e 0x16842c84b5b915a 0x2d762b589108b23)) (q (w 0x15f25afc56b1165 0xe3c2b24a3b9476 0x11c42c045638ac6 0x1f763d687dc8acb) (w 0xde25b0c4a909d9 0x1ab2554c3531552 0x13ca5b1c6a903f2 0xaa40ca4b2d965a))) (q (q (w 0x2d962dd85928553 0x267a5b3c2ad05f1 0x26442be4b698cee 0x2db63ce881096d7) (w 0x15245b7c6d10a5a 0xfcc3b24b718ace 0xf642e14b7387da 0xd941bb4b7587c6)) (q (w 0x287650e837696ef 0x1e6a316c4310c59 0x15ea376c52d0dda 0x2de6231843d14aa) (w 0xe25bdc6170bf9 0x2df60fb802707be 0x1d925bfc5dd0c99 0x19325c0c4910912))))) (q (q (q (q (w 0x1a845c1c26f0b8e 0x18b25c2c31706f6 0x2e1e3268647048e 0x29ec32486290729) (w 0x2e2e1dc84f29713 0x9b25c6c5490a65 0x1645904aab9556 0x2e3e40886d09643)) (q (w 0x2e462988a070af9 0xfe437087550ef9 0x5ec0b04b938006 0x1eaa5cbc08f172b) (w 0x11b431c47dd8fba 0x4a40af4b998b96 0x271e4e382ec9737 0x2045cec17b02b1))) (q (q (w 0x160452a843a973f 0x205640a86d09743 0x15f23c0c7810fb6 0x18e23cac795130a) (w 0x17842df47db88c6 0x11742c049858392 0x2e962a18b6a9747 0x205e36888170f2d)) (q (w 0x2e3a5d3c55b16d5 0x2eae4018ba9900a 0x15245b54bad8d92 0x200c4028810975f) (w 0x1dbe3b783869007 0x16bc3688a250f79 0x58a3dec8c10b92 0x1d043674805812a)))) (q (q (q (w 0xd540b983770e83 0x289622a857e9023 0x5725d8c355115d 0x263c2bd4bb382ca) (w 0x1eb43cb480d901a 0x1b4440186ce8f2f 0x263e22a843a9007 0x1b4419e86eb1031)) (q (w 0xce457086ce867b 0x5940af4ae186b6 0x1d0e3b18742976b 0x112a5dbc17316d5) (w 0x1b3a5dcc44f0056 0x1eae3d587ad1012 0x20825ddc35b0671 0x2ee41e24bbd811e))) (q (q (w 0x118c31e4bbf8896 0x26d64da86d09783 0x1ac25e1c1f305f9 0x2f162f285bf03da) (w 0x17945e3c1c90b7d 0x1da63b483869793 0x1f5e31c87d70d91 0x2f2e2df802d0781)) (q (w 0xef42e24bcd8b7a 0x16f44d685c4979f 0x1d2e5d4874a935b 0x17743544ba98676) (w 0x2f4e3d2857e97a3 0x17b25eac3ff177d 0x19d43664bd783e2 0x1db63b6838697b3)))))) (q (q (q (q (q (w 0x16bc2da81e30bb5 0x2ef60ba8bbc97b7 0x1b425eec4f509d9 0x2f7e22a880d901a) (w 0x58409180870021 0x5744308821024a 0x21f40b2816f02ea 0x2c16582838690fb)) (q (w 0x1e7a5f0c51b0d59 0x25d43cd479f8f5a 0x25d64d388c08f37 0x22f23dec7bd1179) (w 0x3bc26c497592ea 0x1d2e3a5833897c7 0x14c24c8c9910afd 0x10ea5b6c6d116da))) (q (q (w 0xe8c4b14be58746 0x2f9e1dc84ea92c7 0x5825f4c5dd0c8d 0x2fb60ae8beb80a2) (w 0x10fa5f7c2f91159 0x7bc4f14bf1872e 0x16460c8859083df 0x74a15dc18f0575)) (q (w 0x62c0ec41d38316 0x1a3e2d3868e83b3 0xae22cac1910b29 0x63410f42b9831e) (w 0x8860c68220843f 0x88a112c18d0449 0x62c0eb4223831a 0x276e2d189da83af)))) (q (q (q (w 0x1a42346c5a70d19 0x168c2f546918b4e 0x17b62d185ec8bd7 0x18ba2f8c5a30be1) (w 0x1694315462f8b4a 0x17be2d185ee8c57 0x2b124f1c0951615 0x6141074ac5831a)) (q (w 0x175e2cd85d6841f 0xfea1d7c37d075d 0xdfc1fc43fb86fe 0xfde1bf83f687f3) (w 0x1762108c1850421 0x166c2ed45d98b36 0x1a162cf86848bb7 0x6ea152c1870549))) (q (q (w 0x167431141bb8306 0x126e1c0849a8c47 0x126224bc381092d 0x61410644998702) (w 0x6fe0c181be841b 0xeb20dec1830379 0xdf41d543ad86fa 0x162e0c4858a8757)) (q (w 0x16322c4c1890b11 0x24c5a2458d8312 0x2d162b38b8c9617 0xa9a528c8ab14a1) (w 0x22a43a242a7830e 0x2e361bf8b928e8b 0x2ac24e9c9cd13a5 0xdfc5b94ab1830a))))) (q (q (q (q (w 0x2e4e2b58ba096e7 0x2e025d0c567175d 0x159c5c84b818702 0x2fce23885829723) (w 0xa36fc6df0005 0x1b5c00146e18dc2 0x1b6636c80028daf 0x652001c6db0005)) (q (w 0x1c440ca46db8e1e 0x1c4638981948e1f 0x652389c7150329 0x1d9c1c341958e2e) (w 0xe1e3b583868e2b 0x1b421ebc77707ad 0x1fdc1eb46d19032 0x1c2e3d6870a87af))) (q (q (w 0x1ec2386c7630e19 0x1ff43b847178ffa 0x1bf63fe86fc8ec7 0x1c6a37fc7fd0dfd) (w 0x1ff4390471b8ffa 0x1b5e3ff86d68e43 0x1c52387c7ff0e1d 0x1fbc36c47158ffe)) (q (w 0x1c463f787108db3 0x1c723b3c7ef0ed1 0x1f4c001471d8fa6 0x1c4e3e987128007) (w 0x1bba1c3c7d3070d 0x1e8c38246ef8f46 0x1da63d1878c8e0b 0x1db236fc7a30dbd)))) (q (q (q (w 0x1d54378476b8f46 0x1bd63aa86f48de3 0x1c7a383c7550e0d 0x1d54393471f8eaa) (w 0x1cf63aa873c8e4f 0x1b823a3c7550e8d 0x62c00846e18eaa 0x66e0cd80108317)) (q (w 0x420c8c1910021 0x63400841818302 0x63e0c78010831b 0x420ccc1990021) (w 0x225c0084755910e 0x1dc644d80108edb 0x423bbc8a70021 0x217c008478d9146))) (q (q (w 0x1eb645580108f47 0x423d8c89f0021 0x240d44011903e 0x3600681a88013) (w 0x162a007c00f0351 0xe0c2c441a98706 0x162e1c1858c8b13 0x16220d4c5990351)) (q (w 0x16642c545898b32 0x16362d085948b17 0x2de22cac1f113b5 0x28f44e847d38ad6) (w 0x140427c876a8fdf 0x14061f88be489f3 0x91c0ce85ef0c99 0x4645dd47f7954a)))))))) (q (q (q (q (q (q (q (w 0x1b2c1b6869c8ffb 0x29fc51787f10c76 0x1ffe40a8b8f1316 0x63a40cc02b0785) (w 0xdda40fc00d0012 0xf3c4ce485f86a6 0x173c2e8899c910f 0x226e0038b4a912f)) (q (w 0x18f244fc98b0ead 0xccc30048a3936a 0x22ae0d582fc914f 0x57a4e8c3fd177d) (w 0x2de603689db822a 0x103a5ddc2830c79 0x2f96228844b00aa 0x191c32682471549))) (q (q (w 0x2dec3e6881497eb 0x1b8a5fbc8bf1182 0x282c2994bf986c6 0xd6c2a881190d9e) (w 0x2fee3438bd09417 0x2ff61d283990ec9 0xde25ffc26f06f1 0x18e2600c3550dce)) (q (w 0x121c5c549b5936a 0x301644f837a9807 0x1ed23a0c74106f1 0x1e0421e4c078dc2) (w 0x54608a81508f03 0x30261bd875b0d41 0x34007800914d1 0x3036003813e9817)))) (q (q (q (w 0x200a607c2031339 0x200e45f88c10c2e 0x26aa608c5dd170d 0x9bc3a04c138532) (w 0x1774323864d0c2a 0x305630b88c08e83 0x22da451c6171145 0xe9c21f4c178d6a)) (q (w 0x12545b94c1980ea 0x30765d586cc9837 0x192a60fc89f06ed 0x308613786cf0c2a) (w 0x308e5c78a61145e 0x14b432d85f50d91 0x28142984c25945e 0x141e28450984f))) (q (q (w 0x195c298405580aa 0x1e74614c6cd0ffa 0x262c5c788011412 0x1b32615c11906b6) (w 0x3dc2714c2d8cae 0x30c6014818a985f 0x1f12619c6750cb5 0x1dac3e84c358ed6)) (q (w 0x30de11b87d18c46 0x30e638787c30bad 0x582603cc070b11 0x18543094c3b810e) (w 0x30fe0368160987b 0x3106310861f1339 0x310e09d813714d1 0x185c31c4c458a82))))) (q (q (q (q (w 0x31262ee8bcc988f 0x1ab2625c48709d9 0x313636683010cea 0xd5452f4c4f96ee) (w 0x154408c8c2898a3 0xdec373863e9853 0x226e06f889a98a7 0x191a62ac02b09e5)) (q (w 0xfc45b74c578b8e 0x1c543b983ae98b3 0x2dbe1f58b6e98b7 0x28ea605c8bb1815) (w 0x2c1424c4c5d82de 0x14b421b857a8933 0x28843ce89fb09c2 0x2c164098b8f1312))) (q (q (w 0x15ea1d7c01d075d 0x118c4064c5f93f6 0x318e0f485d698c3 0x2c12632c99f0d36) (w 0x312c32d4c67891e 0x31ae6258c5898d3 0x2066278881902c1 0xeba636c2911815)) (q (w 0x1c5421e843b0ee6 0x210a1d7c5090ae6 0x4540ae4c6f82e6 0x31ce0b9837698e3) (w 0x11545994c75862e 0x18fc0f2869c98ef 0x17242c44c798baa 0xb04162865d0d3a)))) (q (q (q (w 0x1dac3d98c79032a 0x1b2436686210c3e 0x28bc53f85090a0a 0x205463087e312fe) (w 0x118c33b8813171e 0x31f630b86c898f7 0x28bc2a4867718f6 0x22c443d88c5171e)) (q (w 0x121c2754c7b9172 0x32062968c7f872e 0x1b2436682370c45 0x115c3b387cf0cee) (w 0x22c445c887d0afe 0x14142848b8f145e 0x5ec4104c83918a 0x32160b2857f08ca))) (q (q (w 0x16f2311c7cf0c45 0x320a3e7c3b70bbe 0x31ec27a8a8118d6 0x2be2641c98913f6) (w 0x1a6c3648c878b8e 0x28bc409897f0cee 0x27ec2bd8455171e 0x23044628c831312)) (q (w 0x13c263dc54918f6 0xedc2de4c8387ba 0x322e35988be9913 0x230c27a8c6b98d6) (w 0x323e35988c2991b 0x323663d8c8d1501 0x324632583e30c91 0x652649cc8d18c1)))))) (q (q (q (q (q (w 0x12ec3644c9586c6 0x117422b84990c2a 0x27ec299857b01a6 0x2e3c4c4879d145e) (w 0x323c45f83f118b2 0x325e26d88b11172 0x1a6a64ccc7b191d 0x115c24c84bb18ae)) (q (w 0x15ec069845508ba 0x25fc3ce89fb0a66 0x31644098b8f1312 0x325c64c88bf07e2) (w 0x231445888b909b6 0x324c4608c8d18f6 0x139400c844098af 0xe8c0d443a5874a))) (q (q (w 0xfc02284410c06 0x1ce43d983a50da6 0x15ec22e84570ed6 0x1f2c3c189fb0a66) (w 0x2e3c4c48a210f3a 0x323c45f83f11026 0x22d458284910912 0x22c445c8c57074b)) (q (w 0x15246468c7b10f6 0x6ee17481ba960b 0x16cc35081e1002a 0x11742e783d7087e) (w 0x22c445c871d070e 0x325200ac97f0f76 0x7a42e782c50ed6 0x19dc5b4869b0d96)))) (q (q (q (w 0x155c00a878b0936 0x21ec45888b90c2a 0x1e0c5c78a2f12fe 0x139406784b91312) (w 0xe8c4098a2109c2 0x106420a843a83c3 0x10c03a86e087af 0x120421f843b1042)) (q (w 0x21ec458864708aa 0x16a445d8c768e3b 0x10c00c86e098af 0x315a63bc43f0876) (w 0x13840678c770e3a 0x22d41d18a8109ca 0x173c3b788b110f6 0x126c33b869b0b8e))) (q (q (w 0x7841eb80150f16 0x138427284b9019e 0x2624510897f0f06 0x22c445c83a31026) (w 0x2a0445a8b05118a 0x1394067849a802b 0x1ad446141e189c2 0x319238ec8b70937)) (q (w 0x2e6a62bc81312fe 0x315a632c16500da 0x10fa62bc7150f86 0x11741cc858118ca) (w 0x155c33b886118ae 0x22c445c871d0ab6 0x22d458288b7118a 0x1e0c00a86311502))))) (q (q (q (q (w 0x562a9898913f6 0xe6634d8c630d3d 0x1b2a38ec7150f86 0x654310863d0462) (w 0x1ecc2c4865d057e 0x31e434d85d30ed6 0x25fc3f1867716d2 0x29fc5c78a2f1026)) (q (w 0x1b0434d4c63902a 0x318c6474c658c72 0x21ec45888b90be6 0x31ee1b98b6898f3) (w 0x8a40ca89df0419 0x6a45fb85ff07ea 0x22fc30b863d18f6 0x1f2c43d88b918f2))) (q (q (w 0x205453f8b8f145e 0x1c8c2e487b31182 0x17542e987670ed6 0x22e42ab855318ca) (w 0x29fc409897f1162 0x26244fd8581102a 0x2fba2e9c8c108c6 0xc0432f829905ce)) (q (w 0x2a0400a85d293bf 0x35424b4015918a 0x160206ac65d0cb6 0x19dc62b845d10fa) (w 0x26244fd88b11172 0x231424d85a90c62 0x154c2ab8b05116e 0x1b2c11a83788937)))) (q (q (q (w 0x15dc188819506c6 0xfea2e9c87b1172 0x10e21f843b0086 0x174c06a85ab0b0e) (w 0x1dac39c877b0f12 0x1a6c2e885cf0ece 0x22c445c8b690cee 0x25fc3f186d10ec2)) (q (w 0x1e0c5c78a2f1026 0xfee2a985571312 0x22e422e846318ae 0x19dc2a985571162) (w 0x126c1fd88bc8ba7 0x1ad446184db118a 0xfee58288b7002a 0x318c30b8c7b0c79))) (q (q (w 0x16041fd88c1130e 0x1ad446186770ba6 0x22c445c85570aa6 0x2c1445b88c510f6) (w 0x204c4bf801509b6 0x205453f898913f6 0x126e2558a6887f7 0xebc2fa83550d95)) (q (w 0x1af445f88af0b0e 0x136c45888b90d72 0x22dc33b85570a0a 0x1f8c517878301aa) (w 0x1e244098b8f1312 0x22e42ab86770e72 0x141428484db1162 0x2c1400a88c507f6))))))) (q (q (q (q (q (q (w 0xebe1cb84f0802b 0xfee20f84150bf9 0x22dc35a80151185 0x277c2714015960a) (w 0x1dee37187c68ba7 0x15f24efc87d16d5 0x27f42be4bef93de 0x1ae445b4c5786ee)) (q (w 0x1b3435e8bb098c7 0x19dc45b8b8f145e 0x22dc00a86b51186 0x31f200ac8c5160a) (w 0xf742df4b058cee 0xd4c62e4bb18b8a 0x31961df84f098bb 0x277263cc0db05f1))) (q (q (w 0x14ca63dc281062a 0x185432748a7914e 0x323e1d184e0991b 0xdd2649c6970d99) (w 0x1a0462083150502 0x325636786cd0d06 0x323264bc61f0c71 0x177c5fa4c8d8b8e)) (q (w 0x121c32f4c998712 0x1b8c3f64c9b8532 0x327e1808376993b 0x32862af855d0729) (w 0x1b3418086750d55 0x1e9c3b08a2f06ee 0x1d0422a857f0f5e 0x1c44391820e8e83)))) (q (q (q (w 0x1d062ee8740841f 0x328e02187790e71 0x154c2ab8c350bb1 0x15fc2c081e707a6) (w 0x29fc4fd86390c7a 0x17f2652c8151312 0x298c6274ca78d82 0x1b443b08b8f145e)) (q (w 0x1eac2bf4a6390c2 0x5723d5c55b06b6 0x156c4308c4f82f2 0x298a654c4651042) (w 0x2dac27a815d02f2 0x119441080151952 0x156c1ad8c2294c7 0x2304531812910c2))) (q (q (w 0x572531c45508c6 0xc3c3714c238252 0xddc3b781e504f6 0x210c1aa850b06f2) (w 0x308c0bc81771042 0x156c2a9855710c2 0x1d84531857f0b02 0x22bc4c486d113f6)) (q (w 0x21ec45888b90d7a 0x4a45d94a63916e 0x32ae0b788611953 0x298a656c06d02bd) (w 0x74a531c8b71956 0x32ae2df85bd005a 0xbfc17e82cf0575 0x13c2658c1d1195f))))) (q (q (q (q (w 0x1ab2659c3b70a2a 0x32de1808cb589ea 0xdea65cc37716d6 0x1b45f84cbb8602) (w 0x120a5f8c16309e2 0x192432381f318da 0x32f618086aa98db 0xe5265fc5e70729)) (q (w 0x196a660c5150a22 0x178c2de4cc389ba 0x32262f18c88998b 0x331e2a984f70af5) (w 0x2f32664c2a1115d 0xe52665c5bd07b6 0x2cea666c51d0a36 0x13562ee8bd109aa))) (q (q (w 0x25a6267842b12d1 0x333e1c585e71675 0xdda24dc49b09d5 0xd541bc4cd186aa) (w 0x10dc65380d499a7 0x2afa653cbdb0746 0xf8c59d4abf8602 0x18d43674cd58716)) (q (w 0x1b6c390820c99af 0x204c3f1865a99b3 0xbfa66ec58719b7 0x171c2d94cdf8566) (w 0x338e18e86ac99c3 0x14c2672c2dd0d1d 0x15fc5d981151896 0x262c4c487a50f3e)))) (q (q (q (w 0x572673c8b50a92 0x13fc08a8843190a 0x1e942478c670a62 0x298c4c4879f1316) (w 0x31c42984c859186 0x5e4276848719d3 0x1e7c67384651042 0x230c61588611312)) (q (w 0x298c2a48c85116a 0x1ac2642c6bb115e 0x8ec14a4ceb8642 0x3006600863e99db) (w 0x118c30b86530fad 0x31641f888c117ee 0x22fc4618a630a92 0x11430d87648faf))) (q (q (w 0x180c2fe83a70736 0x177445e85870b5e 0x1eec3e58b450fae 0x2e3c24684950f3e) (w 0x22e462c89891026 0x230c00a887b1162 0x298c2a488bf07e2 0x31b446047d78b8e)) (q (w 0x1a2c36486150c2e 0x1ac41c5838f0cea 0x262c4008b3b0d52 0x22fc00a84351176) (w 0x32143eb8a630a92 0x306e2468c1a8faf 0x210c636c1731741 0x319c45a8c858a32)))))) (q (q (q (q (q (w 0x1f5c27a88c3002a 0x28ea3ebca630a92 0x11543264a6386aa 0x205c2478c8e98cf) (w 0x323e3448ce2902f 0x193a671cbc51955 0x1d02677c6290522 0xf8464c4cf186aa)) (q (w 0x33d63148c0a99e7 0x1ab267bc1730b01 0x13fc67b4cf98646 0x31b267bc3231086) (w 0x33ee28c884309ea 0x321627a8c850029 0xe9267ec6b30fad 0x22c445c8549190a))) (q (q (w 0x13d43eb865110f6 0x118c62343a5982e 0xe961d287d6990b 0x15ec364845515f1) (w 0x2be62a487a51002 0x23043ea8c851915 0x542e385dd1316 0xc946374cff8fae)) (q (w 0x31ac3eb4c0b9816 0x31ae45a8549074a 0x115c01f801b0ec9 0x1104244849108ba) (w 0xfc462c8501168a 0x26243cf87830a92 0xe8c2d98c8b0746 0x33fc40988bd0f76)))) (q (q (q (w 0x21ec45888b90b8e 0x1aa400a44898fae 0x17346204015874a 0x191c26e898e874b) (w 0x2004364861515f2 0x316430b88c10a92 0x1b2467e88bf07e2 0x20043c180150cea)) (q (w 0x12242a4898b1312 0x563eb8c1718d6 0x5bc430813302bd 0x163c644413382ca) (w 0x162c38b86da8913 0x263e1ad8c288faf 0x2be6047817902bd 0x305e08a811910c2))) (q (q (w 0x2182614cbbd089d 0x1e7c6744c6b824e 0x123c5d0898902ca 0x30a2644c8b518df) (w 0x322e28d839507fa 0x200c30b83710c75 0x18941ca4ce99182 0x33fe1dc85bc99fb)) (q (w 0x322627a8cfb1911 0x4a467dc08f02bd 0x5a40b888611042 0x14746454d0182ca) (w 0x22cc45d8d011086 0x15ec22a8b6b002a 0x322445b898b0f4a 0x2c2228ec4f51186))))) (q (q (q (q (w 0x109c6224b098092 0x22ec3238b8717ea 0x112c1ed8bbe988b 0x1dd41c283ac9913) (w 0x11c06586e1171a 0x138429685310042 0x21f45d0477589c6 0x322e625852c971b)) (q (w 0xe5c45e85870b5d 0x340e22586fb1a03 0x121c5f38d0109d5 0x340c1f58b711a03) (w 0xbfc5ad8cd09a0b 0x13b40ae80df02ee 0x16cc0d589e30246 0x113c37d8397117a))) (q (q (w 0x2d6e00a88b30896 0x341e1f58c4b16e1 0x341c5ad857919cd 0x1aec4578c2b10c2) (w 0x1eec4c5875709b6 0x341445f8c2b9026 0x2e342e380151166 0x339e46188130f76)) (q (w 0x1ab2682c4a113c5 0x1c3c39a4d078d16 0xeec2784285850a 0xd5c1e983a48e6b) (w 0x1aec5c688af1856 0x22fc43d88b11172 0x12d432388c10c2e 0x544598be7117a)))) (q (q (q (w 0x1b3445d8b3b0996 0x262c40086c90c2a 0x339c35486751186 0xfac680852c874b) (w 0x21f42bf4b8d9a06 0x262c1d284550f4a 0xee427843a58a3a 0x22c0428a689857)) (q (w 0x1ce43bc83f899cf 0x5d4031882087f3 0x218460580ef0296 0xd340a186ad16c6) (w 0x1b2436783950cea 0x59408a88bb19aa 0x105c209857f1852 0x22e42f983f90822))) (q (q (w 0x11c1f588b31162 0x17a42ee81d48287 0x230435882fd0297 0x208445684710646) (w 0x32c369808f01f6 0x30a41cb857f09ce 0x22c4225844f1772 0x1de600a88b310f6)) (q (w 0x171c2ee8c471181 0x1ac467b8ce29817 0xea42d74c0b9816 0x34435486d30b8e) (w 0x161c32d86610cea 0x311c60588bc988f 0xfbc39c877908aa 0x22e40a188bf0b1a))))))))) (q (q (q (q (q (q (q (q (w 0x13ec00a887b1162 0x20043ea87a509ee 0x1f8c3dd87971316 0x31bc27f88431026) (w 0x14b4298804707d6 0x230c24789890f3e 0x5945de815e8287 0x5bc63588ae87df)) (q (w 0x1ab467b88ad0542 0x196c33083ef0cea 0x1de61f58c2887df 0x22d2614cbbd08a1) (w 0x50e28e83a50286 0x544598c2b1169 0x30be27f8c2e874b 0x200a623c14318c5))) (q (q (w 0xc8c6714c6386aa 0xa043714c6b8d62 0x1dbc118867f19c7 0x185c234863b0d92) (w 0x171c2ee88c11006 0x13dc27f884318d6 0x21ec45888b909f6 0x1e943ea8c0b1002)) (q (w 0x33a2401c8bf1316 0x210c63585c70bba 0x1f544018b6b02e6 0x311c2c688bf1316) (w 0xe9628e88c3074a 0xe3c3648bf51829 0x22ec3548b3b0cea 0xe5c24d4803917e)))) (q (q (q (w 0x161c68185af080e 0xebc2d7449b8e6a 0x19d463443af916a 0x22d41d785c70d52) (w 0x161c40987bb0fc6 0x230c45b86b9117e 0x2dac3618cc29677 0x192c1378bbd06f2)) (q (w 0xfac5fb85fd0c2a 0x16bc1cb844b08a2 0x5445988030b8e 0x262c40087570b0e) (w 0x1f2c40987e30f76 0x1ae446188bf171e 0x200e45b88bd1676 0x22b45de81331991))) (q (q (w 0x1ac433a8cf70cba 0x13742d785c70d52 0x11542bf857b07de 0x1e943dd87e31006) (w 0x22fc2c3898b1026 0xe9445e8b3b0d72 0x544598143116e 0x1aba099c51d1186)) (q (w 0xeb20a1c6750602 0xe9627184e10042 0x1b321d6c48f0ee9 0x22bc33b83ef86aa) (w 0x230c5c78a2f0d76 0xfba28ec133118a 0xec427843ef945e 0x200e029844e8eeb))))) (q (q (q (q (w 0x29a259dc4f509e1 0x121c5b74c0b8e6a 0x22cc1dc86fb09e6 0x2e2a5b7c8b7002a) (w 0x305600a88b31a0a 0x114c1f58c030a59 0x15ec3d28a05182a 0x11d41ca8455116e)) (q (w 0xf8c09983b9135a 0x14742c68cff16de 0x2dbe45d80151166 0xff41ca849d1715) (w 0x22ec61586fb07ce 0x25fc33b869a9807 0x300c22a857b0f52 0x33fc2e38b3b16de))) (q (q (w 0x230c09988c50772 0x54459851d0b1a 0x300e63788b696df 0x544598bbd16d5) (w 0x305600a88b3089e 0x23044c588011609 0xfbc3f94c47917e 0x2fd433b85c70d36)) (q (w 0xff462386bd115e 0x300c00a88b3182a 0x2a045ef88c3116a 0x147409988c516de) (w 0x1fce3fa857c87df 0x1c5401187730755 0x11b423486790b62 0x23043de89750b92)))) (q (q (q (w 0x22f400a88b11172 0x13ca3dec8130f76 0x112c1f5852d090e 0x18543bc85fc8feb) (w 0x1fd43bcc3b11666 0x2dac2bd87bd1176 0x1e942c380151166 0x1f2c4c4879f1316)) (q (w 0x136c46288bd171e 0x2dbe34a8c688feb 0x22dc3fa84f5171a 0x1e7c2c380151166) (w 0x204c3f187bb1312 0x1fd646188c5117a 0xff45c6c51709e1 0x5cc42188bb0896))) (q (q (w 0x2dac2bd87bd0ef2 0x161c00a88b31176 0x2e3c3e5898b0f4a 0x1de626d88c5117a) (w 0x121c32d86950935 0x1fd43bc84f517ba 0x1eec2c380151166 0x231445e88130fc6)) (q (w 0x2dbc1d7449b9186 0x126c22a857b09ea 0x262c3d2858709b6 0x22f440987e30f76) (w 0x17fa1d7c8c3118a 0x65430c863b0452 0x1a842d8876b03be 0x11b423486790cf6)))))) (q (q (q (q (q (w 0x22e446089750b92 0x1f542c3887b1162 0x204c3dd898b0fe2 0x126e45e8b8f0f96) (w 0x18662bd84551851 0x17fc20980490ec9 0x173c32386150bfa 0x122c249801f0b8e)) (q (w 0x16d427084e50b5e 0x115424d8619072e 0x22d45408b6b0af6 0x21ec45888b9075e) (w 0x1e942c380151166 0x1eec4c487971316 0x22f45c787cb1026 0xebe46188bf118a))) (q (q (w 0xeba24dc7150ee5 0x4ce099851d07de 0x16c21d7c27d19c5 0xa9a1f7c5d10362) (w 0xa40e942a7857e 0x1dac3f586848a3b 0x1acc63188ae8c33 0x58233cc1330d6e)) (q (w 0x3274342477382ca 0xb2c25f86188ef3 0x1fae1ee844a8f7b 0x13b23fac409089d) (w 0x1ef43644975895a 0xffc4bc47bd8d9e 0x2dbe213864692f3 0x2f7623a85dd0df6)))) (q (q (q (w 0x2f7e2008095089d 0x2b5a601c3ff0895 0x199c67f4ad788ea 0x2f9e2ee8bd117ce) (w 0x302a60ac49f09d9 0x2fd25efc47517be 0x302e1ca84790bce 0x29a2614c97519cd)) (q (w 0x30a4227840112ea 0x29a61c48bd48803 0x2fd434481f319e9 0x2f4435886470c9a) (w 0x4545d94bd58bba 0x15435a840e9853 0x311e605838b177e 0x322c25685f512d9))) (q (q (w 0x171c35a88b717be 0xf3c3de86150c8e 0x194445888b90afe 0x1e7c4c588010f4a) (w 0x22f440987bb1312 0x13d435988bf17ce 0x104400a88b3118a 0x5d4200882092db)) (q (w 0x22cc27a873512da 0x30546054401802a 0x1acc45d840112db 0x5445988c509ea) (w 0x100423a896c8803 0x5445988bb0d66 0x29a200c4f5118a 0x17c5d9801b002e))))) (q (q (q (q (w 0x47408c88210dc2 0x22c435b88af182e 0x16cc08a86f110f6 0x124426e85c704de) (w 0x14b429986470c96 0x22dc1f584270c3a 0x27445df876f0f7a 0x22c445c83890822)) (q (w 0x22d427b84fb0ca2 0x1e7c3dd8c47117a 0x262440986f71002 0x1acc45f8bd51316) (w 0x231427a84011176 0x264202fc0151166 0x115423e882102ea 0x22cc09989df00be))) (q (q (w 0x193202fc679002a 0x13d44ef40a783e6 0xe241c7851e8803 0x21841f58b5a8923) (w 0x1b3c34a835b114e 0x115459986150d92 0x1a4c45d857d0afe 0x1f2c3ce88130f76)) (q (w 0xec45f244dd971e 0x137422a83890de3 0x1e94400887d0afe 0x22dc45f898b0eae) (w 0x1adc35a86b3115e 0x137600a88b31856 0x277a37bc4270fed 0x2fd23fbc6931502)))) (q (q (q (w 0x1bdc599487d96de 0x2f941ee8bf48def 0x11e41c486b50d66 0x100426e87f6914f) (w 0x17e02f86790266 0xeb2099c98d0d41 0x15f43d28791140a 0x10063ee8580875b)) (q (w 0x29fc2ff8b991611 0x2e3c40a8bf70f96 0x5445888b90b0e 0x137645f88c10c2e) (w 0x33fa33cc4fd0b01 0x171c5fa47f78bba 0x113c1cb83fd0b5e 0x11242a0496d88a2))) (q (q (w 0xee459d498d89e6 0x2a061e885ae93bf 0x1c72584c3bd08a5 0x160438ec69b07a2) (w 0x263259dc7a50fe2 0x287a5adc9e30956 0x58a50fc3550542 0x32925adc12916b6)) (q (w 0x1e94238856509fa 0x230426e86171316 0x137645f88b11172 0x121c0b184471889) (w 0xef41cb85dd09c2 0x18a40f5829496df 0x11545fa86470c9a 0x2dbc51087a90b02))))))) (q (q (q (q (q (q (w 0x16342ee85bd0b7e 0x4a457c882109ba 0x156c4308b5b116a 0x1ae400a88b30a86) (w 0x154c2ab88c3116e 0x58a3d4c05f0a92 0x2dbe24385410892 0x1a7c2e385d30b7a)) (q (w 0x1a3426c45d38d36 0x3840bb82ad0a46 0x74c1ca80eb02ba 0xa429c83fd13c6) (w 0x171422584510bc2 0x163409488bb0b7a 0x1382075c6b91932 0x1154075839716de))) (q (q (w 0x174c3fc89fb0b02 0x19dc59d8791101e 0x22e42d487a9118a 0x1374318858d1162) (w 0x22d40948af91042 0x150c2ad886116b6 0x22dc35c80151166 0x15242a985571186)) (q (w 0x82c30140eb80be 0x112c37083eb09b3 0x2da21d4c3970752 0x2f6c00f81e30376) (w 0xea42da85af09ca 0x278c38f87c5018e 0x11bc4b6876f0ed6 0x1f2c3dd858108aa)))) (q (q (q (w 0x2e3c40987a50f2e 0x22f42c3898b1312 0x21ec45888b901d6 0x18c445f86bd115e) (w 0x4a457c882109ba 0x156c4308b5b116a 0x1ae400a88b30a86 0x154c2ab88c3116e)) (q (w 0x210a075c05f0a92 0x22d407584ff1522 0x54459854316b6 0x21842a488b70252) (w 0x22dc35a805f0ab6 0x2f3a02fc05f0a92 0xef42e140eb83a2 0x23c22841bb83a2))) (q (q (w 0xea626384b283c7 0x26b226ec0dd1715 0x1ac2291c5bd07ce 0x331229cc5e5064e) (w 0x7ac0e945d38766 0x1b8621683948d1b 0xdea38fc4270895 0x1d5c2c086a10c6e)) (q (w 0x204c4c589fb12fe 0x123c27147919312 0x1fe6091815a8f53 0x17a407c48f09c1) (w 0x22cc02f8bbd0ee6 0x19dc50e4015802a 0x210e4c58aa080bf 0x1dba43dc6e90675))))) (q (q (q (q (w 0x191a39ec2a50e7a 0x16f2459c3950862 0x134434749ad8bba 0x582550c6ab143b) (w 0x1a046204b3b811e 0x13342a04b5b8d06 0x2dbe08c8530899b 0x1c8636d87210421)) (q (w 0x38a531c54914c5 0x40426082c70192 0x51429881e50466 0x28141bb8379028e) (w 0x1ebc3d287610e1a 0x130438c40c986a6 0x5140f28233083a 0x48c51140e3828e))) (q (q (w 0x8ce1a98a5e8203 0x652163c31711b9 0x130611b8315058a 0x1c362a489ff19a5) (w 0x1b3a38cc89f13b9 0x7f413449ff86b6 0x2f5629d8452977b 0x26c25efcb350776)) (q (w 0x2cd41dd84f1098e 0x406092810097cf 0x2daa373c6e71639 0x11f42274bf78a1a) (w 0x143418b8c56982b 0xc441af8376982f 0xddc16486cc988b 0x9cc36d4c4786be)))) (q (q (q (w 0x27a46694c5784e2 0x14ba631c35513d3 0x3172297c57f140e 0xc3c1bb4c5d8a96) (w 0x9cc0ca4c69869e 0xffc4bd4c6b84e2 0x3c0068a2298df 0x19dc32d4c8b91a6)) (q (w 0x327623288229933 0x1a3601482630d19 0x322a5c8c54b1721 0x2241354c8b8012) (w 0x330e3218268994b 0x9a2662c64504d5 0x25c2294cc98512 0x2aac0eb826c99c7))) (q (q (w 0x33a6016826c99cf 0x33d61358ac504d9 0x192a67bc1c50b7d 0x27c2284d018c16) (w 0x15f4503852c9a0b 0x4e409a8a22940f 0x322e4698c8a9a13 0x302613b85c91811)) (q (w 0x172435089950b65 0x7c40eb4995862e 0x343601584f09a17 0x7141334d0f82c2) (w 0x27dc0468c9c9a23 0x4645444c9d915a 0xece1d983949a27 0x34561dd808b0899)))))) (q (q (q (q (q (w 0x345e3a4880115b9 0x34661dd808b08a1 0x292e2388a4b1621 0x112a68dc2a10cb9) (w 0x19d43574d1d88f2 0x348616982b89a3f 0x29d2691c6b90b19 0x9a2692c19d0512)) (q (w 0x6ac1364d278c8a 0x34ae39982589a53 0x270658e82071381 0x34b632689e10905) (w 0x1032697c4230905 0xd4c4f44d318d72 0x9ac136826f03fa 0x9bc55449e982ca))) (q (q (w 0x2ef456c4aa982ca 0x13c25dec2a11552 0xeec59a8d338752 0x75c0ce82249a6b) (w 0x2d2269bccf519ce 0x34e64f4802d0a7e 0x34ee67380571a6d 0x2a365a48a8d08a1)) (q (w 0x25ee084897b02fd 0x33d269ec32302fd 0x114269fc26d00ae 0x2cd45a489af935e) (w 0x2fc0bf4d418776 0x351630e86ca9a87 0x24c04c8a4f15d9 0x2c626a3cad502c2)))) (q (q (q (w 0x8ac5574d498956 0xa64180875c9a97 0x212a3aec2ff05fa 0xbac5818519060e) (w 0x2ef4150874d0dca 0x2c8c27884a9159e 0x351c4f481ab005a 0x21a409e88e1022a)) (q (w 0x15a448381630252 0x2c0e2b58ad50132 0x222c5dec05702c5 0x2b542b58b2f04da) (w 0x14645694d4d9606 0x15ac483817f1536 0xa0c6004a9b8ad2 0x2fa42e3891308e2))) (q (q (w 0x17c2c68ad30b7e 0x1ae42068423084e 0x32844258541060e 0x5941aa8a9b02ee) (w 0x2b5427a8829159e 0xf6c1e1856b121a 0x2bb425584f309da 0x3534049808d02ae)) (q (w 0x2b542b4856b120e 0x238254dcb031a8e 0x2b542b58a9b0d7a 0x2bb254dcad50d6a) (w 0x300656a813b026e 0x1b9e14186e719a5 0x244a6a6c16508e2 0x23845ae8d4d1a5a))))) (q (q (q (q (w 0xf0c2dc86bd0d72 0x23413183db1052 0x12ac59784f309da 0x15a42b589070316) (w 0x2c0c54d8d4715aa 0x2a6e5818c01148a 0x238443481cb13d1 0x4f409481571802)) (q (w 0x351c56a856b022a 0x15024f4ca9b15a2 0x14941c784cf081a 0x73417e85bf0d4e) (w 0x13cc27683db0786 0x24c04c8a410956 0x241c54d8ad102c6 0x1ad42c685690ad6))) (q (q (w 0xbf2206cad50d72 0x4241e18b03839a 0x12ac27984ed07b6 0x103404980991482) (w 0x2a6c56889e902c6 0x15a44838ad51a8e 0x62c136440d8ad6 0x292420649e9831a)) (q (w 0x28f469c886a9537 0x58409481150ad2 0x4f409d813713d2 0x34b6206809f1536) (w 0xeec59a853b1691 0x4ec09b89e91a5a 0x2a6e206809f1536 0x350a696c09f1a81)))) (q (q (q (w 0xbe4214810916fa 0x184469b840f158a 0xc745284ac58886 0xa1c498800f132a) (w 0x4240bf884f051e 0x339c13481ab05f2 0x13d4562826d1556 0x2bf427984ed072e)) (q (w 0x137409180db01ba 0x290c0b080591126 0x2464696809f02c6 0x159c54d892b0ad2) (w 0x4240bf4ac5881a 0x339c13482f9017a 0x265423e893096fb 0xe5c594816102fe))) (q (q (w 0x48c5628b4913b2 0x58c06e84ed09ea 0x15a448c840d013e 0x294454d8567109e) (w 0x6ac084897b1982 0x37427682ff05f2 0x224c0b1812301b6 0x24646968161158a)) (q (w 0x159c54d892b0ad2 0x265a4bdc40d013e 0x1acc4998ad90ab6 0x7f44bd88cf1a76) (w 0x4540b0816516fa 0x2d241dc8a4311ca 0x36c5628b2908aa 0x13b427a812310da)))))))) (q (q (q (q (q (q (q (w 0x24ac696889301ba 0x2464206809f02c6 0x25ee2b485671536 0x239408a82991551) (w 0x9a4092886d1486 0x15c4958d2d02c2 0x103404f816312f6 0x15a42b38a9b1232)) (q (w 0x16cc2e48930932b 0x1d5c006896f0512 0x5fc49a837b0636 0x265417c83011a7a) (w 0x9a40d5826f017a 0x15c1368aab19ce 0x27641dc897b024a 0x2b145a48b29072e))) (q (q (w 0x27c0b0816302ca 0x24ac2b489191a5a 0x103620685671536 0x5840ae84dd15e5) (w 0x74a4b7c9cd15aa 0x25ee2de85c503e2 0x9d4498847d1059 0x109c227499584ee)) (q (w 0x13b406e8af2932f 0x24d40ae851902c2 0x27341838309109e 0x2a5654a81609537) (w 0x2a540ba8b3b1059 0x2aa60b9884e952b 0x2bf456a8a9b1529 0x26c5a64a9592de)))) (q (q (q (w 0x10340b0815d15e6 0xcea4b7c96f15aa 0x2a544674a9b958e 0x13c24b7c56712de) (w 0x2a561dd8b35098e 0x2b42543c09b150d 0x2b1614c82a105fe 0x964563cac7066d)) (q (w 0x9d45ac825895b3 0x2df61dc85c496b3 0x285a69bc13b02bd 0x2a7c0b0809b149e) (w 0xee44bd4a1792de 0x4545ac88809a73 0x1ddc103815d1482 0x26c44287b10022))) (q (q (w 0x1af44f18095011e 0x25bc52786b50d72 0x14f462a488180da 0x220450b896f1802) (w 0x1ec2440c16102ba 0x26842da85870d72 0x25be1a983390e9e 0x25ba50bcac10b69)) (q (w 0x13ca4b7c1b50542 0x25bc3b84ac197aa 0x1ddc56083970772 0x22145208a230d6a) (w 0x4ec09b8c430f46 0x25be08a813d0252 0x184c30a855b15c1 0x22dc1508ae5125e))))) (q (q (q (q (w 0xbe2560c40d0ace 0x7540cf81ed0576 0x2b044678ae1995e 0xe5c4ec83b90b26) (w 0x15c08a84db08a6 0x2394092886d00b2 0x25bc51c81390ace 0x13ca560c651081a)) (q (w 0xd4c19d4b599a66 0x284c4ca825697ab 0x159c20688b70e9e 0x454497820717aa) (w 0x26562068567116e 0x114c4ec81b50d66 0x22dc02c84db1642 0x159c472812510da))) (q (q (w 0x276609c840d12de 0x1acc4ca81ab0eb9 0x21b408a81651642 0x233c09c88e5024a) (w 0x1034440896f13b2 0x159c56089330ace 0x1d76206896f1472 0x26560db81af155d)) (q (w 0x8e41e881e91339 0x1b3c16684c5083a 0x51c2c182eb0d9a 0x1b9440085b3028a) (w 0x1d244d0870b13f6 0xce43a787510e9a 0xd6c35989330542 0x4540b2892f0ab6)))) (q (q (q (w 0x23e444889291102 0x10342b388b7036a 0x19d468b8a88828b 0x2b942c889330ce6) (w 0x21b446781450be6 0xe5c27a8567116e 0x2bf45a584f309da 0x2bdc09180db01ba)) (q (w 0x10344b7875d09ba 0x1f742c14145822a 0x286c5f34147963a 0x9e44124239828a) (w 0x5145ef8238859b 0x8e653b8948828b 0x10761be849b0755 0x197a242c42b0909))) (q (q (w 0x1ccc12b449b8fc2 0x13762b3882c898b 0x22da3aec567109d 0xa8417547dd8ace) (w 0x168c67f893892df 0x159c46749d98b42 0x1f7620687dc9473 0xee458f89af1715)) (q (w 0x131c27489b0935f 0x2a262b389309363 0x2aba560c5671265 0x24d2557c3830b32) (w 0x285c19b4af78ace 0x2b2c1ad85870542 0x58a50bc95712ba 0x15ac4864145828a)))))) (q (q (q (q (q (w 0x310e1f38c8297bf 0x1ad429e8b23195d 0x2b540b1813d1802 0x2b945804c83828a) (w 0x2b3c2798397077e 0x1ae435a853d16ba 0x4542068b5f15aa 0x23846418ad11802)) (q (w 0x2b540b1813d0ad6 0x51456a8b2f028a 0x2b962b5884a828b 0x193a600c56b1225) (w 0x13b456986a7164e 0x19dc17e85411802 0xfac30a8617090e 0x198432e826f0356))) (q (q (w 0x96412e86030bfe 0x1d3450987cd0fc6 0x55c03683370e9e 0x2f7c56a8881028a) (w 0xd542068b5f040e 0x2b140148b4a8e9b 0x514206874d0532 0x2b1a3a6cb010b0e)) (q (w 0x1d345688adb0542 0x514036820706aa 0x1d36580840d16be 0x13cc276802b162d) (w 0x2b1635e8a968e9f 0x1d3656a8acf0e9a 0x12a43a686b916b9 0x1d3656a81450e9e)))) (q (q (q (w 0x2b1e5708029195d 0x1712568c3171811 0x1a72580c0290056 0x15ac4144b178cee) (w 0x5946698ac4964f 0x2c9c13a8ad51102 0x2f7e2068b5f0102 0x260c12c82071589)) (q (w 0x2c9c13a8bdf0eae 0x10345af806d0102 0x2b165ae814515aa 0x2c0427984a90b19) (w 0xc5c02f4b278056 0x17741aa8ad317bf 0x1af4567864d152e 0x12ac27684f50d6a))) (q (q (w 0x5ec0588ae515da 0x2b1459380a10166 0x2b543a68165081a 0x2b5435c8881028a) (w 0x81c13b87288e9b 0x1ae454b8b5d06aa 0x51403681650d7a 0x10345af8ad51102)) (q (w 0x1f02394c74d1802 0x9d43ee474d9a56 0x2b161038abc952f 0x1ae435e87b1110a) (w 0x594579801113c6 0x23c04a888100da 0x278e0a287290136 0x2e1c2c1847112b1))))) (q (q (q (q (w 0x161c2e389451072 0x1eec4fd85b50b66 0x81c56d872d0e62 0x23c036888102ca) (w 0x6d42a181450e52 0x19d45ab8a16959f 0x2b743a982eb0b66 0x1cb451786e50f76)) (q (w 0x285e1ad82a10e56 0x96c13782791545 0x32842188873142e 0x24f44aa8835072a) (w 0x23c036840d159e 0x1ad435e81450e52 0x23ba50bc1b50a86 0x96c13782790c96))) (q (q (w 0x10c42da87c10e66 0x2acc47883950b0e 0x6d450b88e911da 0x1ca421a814500da) (w 0x2c1a50bc6b50d7a 0x1f842c1866108de 0x340c3df87b913f6 0x292c4608b870b8e)) (q (w 0x21843ef835b0cfa 0x32842c382a10822 0x22fc4618821072a 0x22e445888bb115e) (w 0x136c0b2840d142e 0x514394808f1102 0x150c35a86bd0a4e 0x2ae44a645378a6e)))) (q (q (q (w 0x21c41ad8a4b15b2 0x328410382a10862 0x20cc4a5894f072a 0x14dc4ec88bd11d6) (w 0x23c0368165081a 0x150c35a86bd018e 0xe5c0ab898d099e 0x1ca427984470762)) (q (w 0x278c25584ed09ea 0x16ba29bc881028a 0x192c2e3826f0e9a 0xd6c52588d9170e) (w 0x81c2c3843110c6 0x231c46d83951942 0x22b441188d511ae 0x1b40b2840d11a6))) (q (q (w 0x150c35a86bd011e 0xe5c0ab898d099e 0x1ca427984470762 0x278c25584ed09ea) (w 0x14de29b8881028a 0x20c449e8ac511d1 0x4240bf8ca11176 0x13b41d8853705fa)) (q (w 0x12ac35e898d09e6 0x55c0368165081a 0x514394808f1102 0x133c276453793c6) (w 0x279437845838942 0xadc5a546f18712 0x1b40b28ac48e9b 0x23c26e87dd1102))))))) (q (q (q (q (q (q (w 0x14dc57f81450e52 0x1ccc13a825a8f73 0x1efe1cb85b50f82 0x37c51c84f3036a) (w 0x13743ee806d0566 0x1f7e0a28729011e 0x23c26e806d0f7d 0x1f740da81450e52)) (q (w 0x11d438f864a8f7f 0x1f7413782791512 0xeac07a82ee8e3f 0x1aac3b1875d0602) (w 0xf3457b87390a32 0x19dc33e837d0b8e 0x16d42d8859f0cea 0x1f8437287bb0cb6))) (q (q (w 0x1c7c12d872b0e5a 0x121c26383950822 0x6d43df84f309e2 0x161c3ef8b4b1472) (w 0x1ee457a86b71582 0x137457e8aff0de2 0x103429b8a1b0fba 0x23c21a806d09b6)) (q (w 0x278c0a287290136 0x2a2453d839481eb 0x286c13782790e3e 0x1ca404784dd0fba) (w 0x51427884f3098e 0x260c3ab8cd28757 0x6d41d5853784b6 0x13cc06f8b4b1472)))) (q (q (q (w 0x22040368165081a 0x1ca43ee89e30136 0x1aec57a8afd028a 0x9d4669467d8d72) (w 0x5944c187570e3f 0x23c26e87dd1102 0x3d435c86bb15ea 0x1b7a396c729028a)) (q (w 0xce40ca852911f2 0x1b3c14c859f0cfe 0x28e430a8b4b0d96 0x6bc3098749145e) (w 0x1d5c3ac81b5036e 0x6140fe820503fe 0x2af41aa871f04b6 0x19f4224872d04ea))) (q (q (w 0x2bf42c98ac115ea 0x1acc35d87dd09ba 0x278c06380f50d72 0x22040368165081a) (w 0x514394809b011e 0xa844d9863e81eb 0x11d457a8a391512 0xbfc1d58ac108aa)) (q (w 0x37c2558c030d76 0x171c62183950b1a 0x131c33585850322 0x170c4ec84f1090e) (w 0x16a41dc8b8b0b8a 0x1ca404d809501ea 0x2a5c26e40f5828a 0x6be3948145011e))))) (q (q (q (q (w 0x198415086bb15e9 0xb8c4bd85850b1a 0x2b0424383b9081a 0x2540c58b8b095a) (w 0x1cac3f087290136 0x3d40d581af04b6 0x6be0a2806d0fba 0x28e417c83011429)) (q (w 0x5945c580df035e 0x3d40c581ab00da 0x1f74440809b012a 0x514394808f09ba) (w 0x2bdc34786aa835f 0x2a2431785c9071e 0x161c57f86130c9a 0x2bf40d585b50b66))) (q (q (w 0x7ac0f881ed055a 0x7540ce82b3043e 0xe5c15b8ac10b26 0x37c2798449088e) (w 0x10340d781d91696 0x26c04a80f50316 0x96a0d7c1450e52 0x6bc3e08733152e)) (q (w 0x23c03687dd09ba 0x51439480f50356 0x23045628952835f 0x2aca0dbc8ef106e) (w 0x1d5c1bc835517e6 0x10d4398898313f6 0x2c3427684f50a86 0x26342c18a6f036e)))) (q (q (q (w 0x6840f884f303d6 0x1ae42558b8b03aa 0x3d40c581af0d7a 0x23c0ab809b012a) (w 0x5940a2806d0e52 0x1eda10fc40d1102 0x87c12d882108e2 0x1a3c3558b0d036e)) (q (w 0x7b40f881eb14de 0xe5c5a582ad0342 0x13cc0ec81d50b06 0x1ae435a8b8b131a) (w 0x62c0d784ab0d7a 0x23c04d80f50356 0x1b40ab8729012a 0x22040b2840d028a))) (q (q (w 0x3d42068a1881eb 0x6be0fe805c828b 0x6de07a86bd1399 0x87e07a86b91399) (w 0x17fc1d5c6550d95 0x1d243e48a2f066e 0x334c1aa87570eb2 0x81c35a89250c2e)) (q (w 0x6dc51e821f1242 0x22040b2856904ee 0x6de0a280f5139a 0x87e036811502c5) (w 0x6dc07a85691245 0x10361da8aee836f 0x58a224c5dd0b7d 0x23c0b144dd80da)))))) (q (q (q (w 0x113c29f81628a53 0x318a2c1c08f08fa 0x20ac13a8abd043e 0x2a7c44081650b06) (w 0x15a44908207036e 0x1af451e81450d72 0xcda07ac0f5139a 0x33f20a2c29b06ae)) (q (w 0x6ac59b41b794f6 0xd5e1ee83c4843f 0x57a2c1c3db0789 0x161c32e466b824a) (w 0x1ca62f386468cfb 0x18fa395c3a3087d 0x1cbc12e472d88ce 0x57455a81608e5f))) (w 0x15240b2884f1396 0x1cc6231857b0b02 0x18ea3aec55b0af9 0x7b784ee))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,11677712430),(33,6775141880085588885621298107613254),(42,69521130771167260804972683),(47,4464630028177397710880),(83,1085495067505270953),(100,480495319349086733075527955512539163631642),(106,916177787583101432530488442964),(113,212523165492200682788326650029407069528578917757329434),(117,1040455772629557383),(122,95),(128,819741454247182390),(153,544992735825428536),(161,1121523865060548665),(162,1414162722278776874),(163,34156102421724597628305440),(165,9187564044322335940742),(168,8117414157133615824923),(192,80273610948643),(197,91819019944070),(198,94018043199622),(199,98416089710726),(200,124804368777350),(202,14905419600110310195234),(203,92918531571846),(204,95117554827398),(205,99515601338502),(212,194621209362531),(215,7453178238195995861035),(219,72846525446943617425506480),(221,1044962121035997319),(222,10847144907794660253702),(223,10847144912192706764806),(233,819750800968704134),(234,1035923583082487942),(235,1035927981128999046),(236,1035927981531652230),(240,6937420966373282454330931436748870),(241,114363102445713),(247,109962371203209),(262,10994520702001000833034),(263,2150183021712667094620374800023562),(264,10994736881380184383498),(271,12281339943),(272,1053944579064430763),(273,1053937981860438154),(274,1053944578930204810),(281,423370803787333661),(284,15369437304),(322,2271877479334687806636249575604240),(338,11289668611578937106450),(339,282280554205729115229634494482),(340,2312442300355490579888528234397714),(348,1089971177462849682),(349,1089973376486105234),(355,1116992766971658265),(358,6862837375892594237487),(414,423370803921633306),(427,1049465171377447046),(451,14794739153262386675778),(460,931039717331005828323848421448),(466,6937391252185562137352696987500616),(468,1089990971155439762),(469,14020043469356679004211),(470,1282437145588649029115706445979239337519497248),(471,15089945614031377539106),(473,8523422699330979070151),(491,12322848430735546228806),(503,13208413748962376736809),(507,12175256455500821782538),(508,2150183031385254387290908018622474),(509,1630361895557636173),(512,1661879945452453920),(518,1085481323139809415),(526,247614002861602096447494873094),(548,1121528813870399654),(571,1026937277300465809),(573,133603012305043),(578,1080985420631179408),(580,9187573052624927908041),(584,136354006221005),(587,12470404365078758055954),(588,2312442308819152052944432278290450),(589,1878064824006098994),(608,122105972384090723415695394),(610,1950085030084952102),(614,8117553797862142460053),(618,75264561580636860640370904),(620,13355924648406880313355),(622,1261583),(636,122408203798455938494070850),(640,826976288808761382545797021775),(651,1026940026482163865),(654,819750800968704143),(657,74962256293719262833090758),(660,13892796561),(663,232760536037179388722067800090),(667,2176931999320914526222),(668,1121523315305160857),(689,14832844956),(690,12987016786332369551377),(705,1035947225669755014),(708,194620672491619),(709,194621209395299),(710,16242262243),(712,15705358563),(713,16242229475),(714,136355079839911),(745,1121523315976560841),(747,13282160193960348811304),(748,13282196222757367775272),(749,13282196226605859799080),(757,1117024664621465800),(758,1080992019110232232),(759,1117020816129196200),(760,1117024664621220008),(780,2434178864865468816033824912195636),(785,14610325769466728251436),(789,131957302050988),(790,1067481769849888940),(791,131957301805228),(821,87971467477131),(828,12987052815129321799712),(830,13651113095330943262770),(834,13724918087124272185396),(838,100067437764751),(839,134706416484532),(840,136355885252793),(872,3539038),(873,14351864145614343323654),(874,8486466158039661658246),(875,14499438098204019736582),(876,14647012050793696149510),(877,14315123789751604543522),(878,963869287847886934),(879,14942159955973048975366),(880,1067478470241165512),(881,15089887040847405711394),(882,3449143),(883,4169446089802912104465),(884,2842939),(885,3547451),(886,32644465531862044113453116),(887,3318025),(888,1053962174002225353),(890,3350799),(891,614091105900292577526392905928),(892,3514641),(893,1040449725382910154),(894,3186967),(895,3186971),(898,3318043),(899,3350811),(901,3514653),(902,3468397757407911346208),(903,14499591230488700059682),(904,14647165183078376472610),(905,14794739135668052885538),(906,14499591248083033849922),(907,3187043),(908,51681006387248),(909,3186983),(910,511804786775564539325184919369362681987138),(911,1441184319505956881),(912,2150183023526277184971203076702218),(915,3350827),(916,1121528814205796553),(917,100949106390486919353589774),(918,13577312602188029493265),(919,423364206314962958),(920,871575681013843603658453483599),(921,3547439),(922,118761685901447),(923,1396182408629731366),(924,14315123807345938333762),(926,16617053857906804222975521130776256530),(927,3383607),(928,75264524642037391272935456),(929,3547447),(930,614054529363309102598229131288),(931,3350841),(932,3383611),(933,423371354281492506),(934,8966153548354129387654),(935,1035946125889749135),(937,1711434386572542012),(938,80273610948675),(941,3088705),(942,1585318751786762269),(944,3547457),(945,3187015),(946,2028448957264014187361744988487686),(947,14647165200672710262850),(948,3318099),(949,14942313105852063088706),(950,80273610948709),(951,15052993570294320398402),(952,1035908187906162790),(953,1163297),(954,118761685901513),(955,1089951383434608754),(956,2434178864865468816020628893401122),(957,13318999609771288756258),(959,1508768004556062768),(960,423382350740144142),(961,3514703),(964,3187027),(966,1080944184179867760),(968,4464621024278556901408),(970,1544786355409322016),(971,3514711),(973,2842945),(974,3416411),(975,3514715),(977,702641815480746012),(980,103367400751576146292432918),(981,3984920102270660771869),(982,1116972981198831736),(984,1053922586415644778),(987,1657386792527921199),(989,3449191),(990,63140763971218915807341201539184787522),(997,3416427),(998,3481963),(999,1085494518957662409),(1000,2271899778577775247328590166507564),(1001,4169378540207890579470),(1003,282282369181081190045405478946),(1004,13651108582383788974135),(1005,1657386792527921231),(1008,3416435),(1009,3449203),(1013,1049453076279804105),(1015,9150548933140145455136),(1017,1697908742739918880),(1018,1058460275534053515),(1019,9187564043226314367183),(1020,87971467518094),(1022,1414180314733232157),(1023,4464634545524142047326),(1025,936862535503929483),(1026,13892796555),(1030,51683221241936),(1031,103367400751576146292432966),(1032,486439341250773017),(1033,3440734),(1034,3473502),(1035,34760417766588171598618703),(1036,8486475169637231820960),(1039,8412526043962317013138),(1056,684627416971264024),(1057,4464621029226762141752),(1071,1441184320109936669),(1085,1562782060006162458),(1086,1085496168627699915),(1090,837749804301860922),(1091,16617155289764583561958767352223170594),(1093,927821796849270862),(1095,96218006110347),(1097,981864992377716826),(1099,20106703344301110340738612848971055138),(1101,1035943925054292115),(1103,2629726),(1105,508965588073840688),(1107,133606837706953),(1109,12349530151),(1113,72846340947973834312122568),(1199,95667176218673),(1200,1504246261309063238),(1201,12322934004626561294410),(1202,196819561537603),(1203,196819561537571),(1204,125359158403281),(1205,113813011112078),(1206,7261699395936474623288240319029346),(1207,11437499272096421175334),(1208,1117019161626460249),(1209,8486186887577791701081),(1210,133605160050835),(1211,1117024659184681049),(1212,1058459725644046478),(1213,8523413684433464967302),(1214,238048025903136),(1215,3449209),(1216,1094503917638443206),(1217,3383599),(1218,1085494518957400233),(1219,13872496542763753201752),(1220,3506270),(1221,3383390),(1223,940939013525358918276846411805),(1224,51683221176352),(1225,51682952740896),(1226,17115838850114959986196219847254360074),(1227,1067467474789310606),(1228,1080990364070625361),(1229,12550668435),(1230,2028448957264014187371642338213922),(1231,544999332895195192),(1232,3481959),(1233,1914086473058533414),(1234,8486326530506415726726),(1235,4464634545523806421080),(1236,1855549574715605048),(1237,12282380345),(1238,1121528813870399686),(1239,1040456872678252686),(1240,8412692696942356586638),(1242,508966138500857936),(1243,4464621029226762076208),(1244,1053962173196869770),(1245,3023121),(1246,1058448728514674830),(1247,11142297321521979711530),(1248,34156102367665457033764878),(1249,1441214006924009504),(1250,1080983767806247005),(1251,423369154989801494),(1252,1080949679992578107),(1253,12987016786332369494033),(1255,11142315338119512449038),(1256,69521315265630145689002184),(1257,12987489730268840796240),(1258,111225640025567413313937456),(1259,124523824041331083014701088),(1260,125908511481958),(1261,10738581531),(1262,175925820325936),(1263,127008023109721),(1264,132506722082992),(1266,14430118089),(1267,72846267160992591470190726),(1268,788210208669253766),(1269,1044962122311065775),(1270,1121523864993988761),(1271,3121505),(1272,963866537121988686),(1273,113811198836890),(1274,963850593868234838),(1275,819733752497750062),(1276,10738704531),(1277,3514721),(1278,2892097),(1279,1711427238203187229),(1280,3481935),(1281,707150362641645626),(1282,3383643),(1283,28413151371729298268962848),(1284,3416379),(1285,3984920108318981578781),(1286,837755852756664378),(1287,981863339888590894),(1288,8043438020307035308110),(1289,3481903),(1294,134706416525492),(1295,4243016880121228558358),(1296,3449175),(1297,819735405792378934),(1298,1585381974108504096),(1299,423364756406321166),(1300,1117010367546572857),(1301,127005875388591),(1302,1117010367546597430),(1303,3416445),(1304,1121530462063755417),(1305,136901480038553),(1306,113810192154763),(1307,113811266068650),(1309,3468402265405652336672),(1311,120411020517523),(1312,100615112966278),(1313,102814740168794),(1314,11745312907),(1315,12550791307),(1316,13892968602),(1318,2213825487468333629454),(1319,14698152083),(1320,9150283194377475915866),(1321,3383631),(1322,2892111),(1323,9187528005075795230806),(1324,1085494517078286505),(1325,1040432130981970062),(1326,8929260079443331440723),(1327,51681073430560),(1328,51680267993117),(1329,3468397761805957857312),(1330,128653330300989),(1331,13208413754460270542886),(1332,8671005660219488985293),(1333,842269899086741643),(1334,932347939015483531),(1335,596757225119620152176533700742),(1336,118761685950611),(1337,118211795427475),(1338,74962293209726508034556072),(1339,16711983288),(1340,102816686727315),(1341,132505715417264),(1342,8855414550312466382990),(1343,3481969),(1344,13208332681419164295238),(1345,131957301846188),(1346,131955691233424),(1347,127007553347719),(1349,1441182670238515217),(1350,70730204160225930346872970),(1351,8634058125027579117706),(1352,10537353369),(1353,833263249520951440),(1354,118211795869831),(1356,522468138336845856),(1357,1364623676401860634),(1358,8486484158686758821927),(1360,9187568547375093317812),(1362,130307833036972),(1363,226503422312480),(1364,119856968712225),(1365,96218677321870),(1366,16616688732438838669006218255830958086),(1367,245127845437653925773738852358),(1368,2170465435547780508135207559380998),(1369,837748151007264784),(1371,3088755),(1373,11142315338119445266446),(1375,100616454479923),(1377,1666398390298755122),(1379,73148498426729119146459279),(1380,136349642858551),(1381,9150422825756194070571),(1382,837769590141820953),(1384,36574175471422334178689049),(1387,1085492868750647503),(1391,13208332681418425950255),(1392,73148498426729119146459270),(1393,13892845703),(1395,1441218404903419936),(1396,1657386792259018769),(1397,11585073225236054728730),(1400,1950091627960090666),(1404,113809990828177),(1405,132506722107441),(1408,127008760782983),(1409,127005942538415),(1410,14020070494803673833564),(1412,1040445326933213319),(1413,129204361674891),(1414,131953073455153),(1415,131951059410991),(1416,1711429987989159996),(1417,12349530163),(1418,13892796551),(1419,1693419988063158328),(1420,1035946125889749126),(1421,936862535235461255),(1422,1657386792460615728),(1423,1040449725315760270),(1424,114363102093451),(1425,118211594215559),(1426,1026942225639637192),(1428,114363102478511),(1429,936862535503896711),(1430,14430126281),(1431,14698045582),(1432,1080963428250878096),(1433,74962293209726508034818248),(1434,118211594543239),(1436,1116994424494465176),(1437,13892845713),(1438,8080610766820489085070),(1439,136903694680169),(1440,136903694032953),(1441,75264635363109006095352008),(1442,190221619118106),(1443,1914089222441615402),(1444,113813011087535),(1445,1035928531555958918),(1446,8486326528306117238918),(1447,8486326528306452783238),(1448,1121529363693240532),(1449,87971266175115),(1450,133603213631654),(1452,1089990971021115538),(1453,2454461274167221145002836253540386),(1456,133605361385687),(1457,136905573990569),(1458,133056142303399),(1459,101167352160403),(1460,544998783139381304),(1461,51683221241888),(1462,423388948615282714),(1463,104575551798932480008347677),(1464,6107578442),(1465,2028466290842674116885172300431366),(1466,127007620407462),(1467,175925618802717),(1468,10737639439),(1469,1630365194696540234),(1470,1040455773166624934),(1471,1121528813870252208),(1472,2028466291749516060052333485178886),(1473,132505110650929),(1474,931027632500442595834974175257),(1475,8892384613399460028624),(1476,72846340947971635288604845),(1477,127008023134415),(1478,1026938926232289433),(1479,3407966),(1480,3357703783264471457818),(1481,3246987288378746650656),(1482,10268844174),(1483,13892788369),(1484,1657386792527913033),(1485,120407261945998),(1486,84672664182926),(1487,84672664182923),(1488,6107627552),(1489,12986931214640310984736),(1490,121502343823392),(1491,51682952347677),(1492,423371354281426970),(1493,3121246),(1494,63778922938460),(1495,51683154133024),(1496,127008761258150),(1497,1261601),(1498,10335928353),(1499,51683221241881),(1500,114363102478471),(1501,1657386792527724561),(1502,11476779147),(1503,8486466158589753508040),(1504,1657386792527716400),(1505,100617193595046),(1506,1121523315976634537),(1507,1044962122311065769),(1508,1121523315976364201),(1509,70126220951341723301773511),(1510,8560329705974331457736),(1511,1040455772629418119),(1512,1121530463808970968),(1513,1855534729697820704),(1514,1414162721406165018),(1515,8855486620552901755047),(1516,208923651702844),(1517,7302553858654636807934968194465862),(1518,9187564043225576104141),(1519,4464630028177397514265),(1520,1121530461929537689),(1521,73752592536779443454320793),(1522,8634058125577939419334),(1523,1026938926433157255),(1524,1121528814205984976),(1525,10738688139),(1526,1310859),(1527,1715923141249400864),(1528,100953275899619967203147855),(1530,1085496168627699916),(1531,544987238132613145),(1532,15089887045795744907298),(1533,9187573055923462799573),(1534,16617114724944771795730637837180223498),(1535,175933739204640),(1537,1058460275534569670),(1538,51680804995104),(1539,262474119589653374185372729350),(1541,75264524655621865488376012),(1542,8043618171440365387911),(1543,145657470096019569166547312004427082432546),(1544,75264524655623515829674192),(1545,12281389107),(1546,1085481323206942862),(1547,4464535454784245989401),(1548,100949106390483070995275783),(1549,2332724719933924086383570313297926),(1550,63777983397948),(1551,51681073496096),(1552,14020610977884839313457),(1553,14698152093),(1554,69293514628531661270652851772896010322),(1555,15237433993832704917530),(1556,270363),(1557,127008090284239),(1558,14020043460559512240179),(1559,12617996332616565317657),(1560,91819019985034),(1561,1666466560019808338),(1562,13318999627365622546498),(1563,2271899778577775247328590166507581),(1564,2271889873848535090615370251567138),(1565,10738606215),(1566,1058470170803388525),(1567,1310735),(1568,2292182186367447838471540521107490),(1569,15638126793),(1570,175929981050912),(1571,1711543786435682336),(1572,75264524642109967228846280),(1573,14497275987),(1574,14020647011079904788537),(1575,10537353361),(1576,51681006321696),(1577,4169432579003828797472),(1578,118211594018951),(1579,14315123789751940145186),(1580,3948026620722459328591),(1581,2069053393575331976329668780900358),(1582,3468397761805957857309),(1583,1932095923363184720),(1584,508958441114107983),(1586,127008090284167),(1587,132506721845329),(1588,1441184319908610073),(1589,14905419600110645796898),(1590,6107627545),(1591,1058459725644292241),(1592,1310747),(1593,175925887434777),(1594,175929981108249),(1595,67963555842068352477073370509482319890),(1596,101167351947411),(1597,1441218408795824169),(1598,1711431637659377756),(1599,118761684885575),(1600,856719797112265680849350508615),(1602,1657386792460812367),(1603,132505110683753),(1604,8486479672687237652682),(1605,819754099772031030),(1606,1085481871217631337),(1607,1121529912375042229),(1608,132506990485680),(1609,14020070482157679116345),(1610,63144820470472317848695823777978089506),(1611,1657386792259289165),(1612,1666398390298886226),(1613,1666447872617250931),(1614,819733752699076654),(1615,175934276075552),(1616,1026942225773822109),(1617,3724368744495445259213762556098501381221564482),(1618,792729752825897095),(1619,1247046469598402444110914919839952431605977935049799202810015844524104),(1620,14698127393),(1621,8560329705972183711912),(1622,10738679823),(1623,1089973376687325330),(1624,8929264565456209068167),(1625,136904701567177),(1626,136905573728345),(1627,136905572950073),(1628,96723253146649033632612384),(1629,175934275977248),(1630,136905574121529),(1631,9187564044325960188108),(1632,1121521666105204940),(1633,8892398111550401233038),(1634,8892380097151891718286),(1635,1585318751720087632),(1636,1085463729074946190),(1637,8560329705974532849870),(1638,1121521666105114777),(1639,9187568552323634102473),(1640,175925820325920),(1641,175925820260384),(1642,9187568545176003158217),(1643,14020034453360123281457),(1644,2028384577127457100133599765872650),(1645,522480785271013458),(1646,4280162597888548651090),(1647,102816619479187),(1648,1612416766616059942),(1649,932356186829086859),(1650,134706416484541),(1651,8486322025257252274310),(1652,896312544523829383),(1653,1121523865061089449),(1654,797232803033186448),(1655,8892375593004521857169),(1656,75264524642037391272927264),(1657,1085496168560664777),(1658,8633913992245169733770),(1659,1044962122311000233),(1660,1121530462130856089),(1661,113810192154769),(1663,1044962122311327951),(1664,1085496716772638891),(1666,114363102445743),(1667,1121515068766748853),(1668,842273196279382070),(1669,1049465169229701254),(1670,118761685377159),(1671,118761685516423),(1672,1040428282691272873),(1673,11585037213481465929757),(1674,7933036814230610911367),(1676,968388282986668167),(1677,13651113095330338922551),(1678,1085481323207401670),(1679,1121523865061097589),(1680,1103514961828012178),(1681,16242204891),(1682,74962293209726508034547885),(1683,8892380097151891751054),(1684,96218677100583),(1685,1950085030084952078),(1686,1026938926433427591),(1687,941365585442832528),(1688,986401581783670922),(1689,8929206034605851328658),(1690,8929206034605582467207),(1691,120407261823115),(1692,69823804979453883109982342),(1695,8633913992245169840270),(1698,1711431637256339501),(1700,8486488680436113498246),(1701,16616688737389691836617105506075492358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2523580,get4 s2523580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2523580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd543dccaf10da1 0x83436f87248f7f 0x3400487768f83 0x2444247c9928a) (w 0x5823eec8e9001a 0x62c13347df8132 0x20860068009031a 0x9a413380511861)) (q (w 0x1f7600787dc90c3 0xae61a586b70571 0x2a92410c00f1041 0x19243268881885a) (w 0x22e609a8162915f 0x66a45dc34904d9 0x63245ec0930132 0x99c13582150132))) (q (q (w 0x4240b048bf8512 0x1fcc34f48c189da 0x26365d883c08fe7 0x26ce17f80db02b9) (w 0x99a4e6c58f0b89 0x30ea4f1c1f303da 0x13c42584a1582f6 0x9b410b8cf48963)) (q (w 0x286604c8162942f 0x286e23284711225 0x28e63a781cd0141 0x28f643c850d1079) (w 0x292e49a850d109d 0x2192544cc430bdd 0x294c21e4a978a96 0x1b8c3da81a8953f)))) (q (q (q (w 0x10ee1f8843a9547 0x4255ac4ad1631 0x2ae604c808d0126 0x2af6591802d1a65) (w 0x2902560c1cb05fd 0x58a562c081010e 0x2840b14acf8056 0x15242ad886c95a7)) (q (w 0x245c232883a95ab 0x2b6e33b891495b3 0x20e256ec67712a9 0x1adc5ac4ae58cee) (w 0x1e563ca87a895db 0x2e02577c58711a9 0x2f32579c3f307da 0x9aa57ac38d0b46))) (q (q (w 0x2bf65808af7839e 0x1aec35b858d0b7d 0x184c359859295ff 0x1ab41f38bd6960f) (w 0x2f5c3584b278d56 0x2c9c34784d10716 0xb1420c8886966f 0x1b2431c823103ca)) (q (w 0xc231cc63b0d96 0x652018c3d5002e 0x2ac11680310dde 0xe3c24140318152) (w 0x1bbe12f82f6845b 0x892443c4630afd 0x6744f1826b00a6 0x18ea0f6c1f303da))))) (q (q (q (q (w 0x2d5e13b89e38b92 0x1e025acc5dd0c91 0x9a23c0c56f07e2 0xfc42994b5d80da) (w 0x2fce240839496bf 0x30724bec26f12f9 0x1c1e14c018cea 0x26d2604c4b309e2)) (q (w 0x3d453149b58c2e 0x7e41f385f094c7 0x81c2ff4c318d4e 0x320e2f285be98c7) (w 0x2f92202c405089d 0x33f65df83c5084a 0x340e0b983071809 0x268e2c389a31029))) (q (q (w 0x1eb268bc3e30be1 0x2172281c8410a06 0x2132699c4fd09fe 0x37c15d4d3b8a1a) (w 0x17b2334c2d30cd2 0x2ca2693c3e31a4e 0x4ec0c54d3d87d6 0x34ec4934d41826e)) (q (w 0x13fc4834d339a66 0xb4c17b4d3b9096 0x351e27f88569a87 0x99a6a6c4ff10b5) (w 0x6da6a7c26b00a6 0x1ac445786ab09a2 0x7d40f8826a836f 0x354e09a8a409aa3)))) (q (q (q (w 0x11426aac1630272 0x25aa6abc3571a4e 0x1c326acc389081e 0x17a44574d5b82de) (w 0x29ae0498a6a9abb 0x357e09c81350315 0xe4c2d185210d51 0x58a6b0c38d0b4e)) (q (w 0x118c4654d5f9abe 0x16943164d6391b2 0x2f5e2d18bd68c5b 0x207a677c47f19dd) (w 0x11e4394481f801e 0x1ca62b687a888f3 0x14023d4c2171991 0x15a466345018ade))) (q (q (w 0x333e1c68cce998f 0x1262557c189155d 0x1c65844998702 0x18662cf86189963) (w 0x205a1fcc37f07f1 0x6143e048178ade 0x2c9e53b8b268f83 0x2e226aec19d1ab9)) (q (w 0xe244e84b89834a 0x31062ce8c4093a3 0x14ba386c5670e19 0x16745ad452f8ace) (w 0x26560c1899496b7 0x356a44bc59b112d 0xa451c4d5b8ace 0x1cc62b587309473)))))) (q (q (q (q (q (w 0x30ba1d6c5670759 0x15b44074c2f8ad2 0x1dd628a8774901f 0x221a576c6bd15d9) (w 0x159c62e48878ad6 0x34960d28d2498bb 0x3162630c56b18c1 0x5cc60b4c598ade)) (q (w 0x2a3604f8a8c982f 0x355a698cd310815 0x4640644d579556 0x119403b843e8193) (w 0x1f726b2c5690746 0x72c65747dd91d2 0x26042c78bca9acf 0x2f2e2c385b09303))) (q (q (w 0x342a606c0051819 0x21a26b4c02d0b72 0x8926b5c81d08ca 0x35b61338d4f0482) (w 0x16ca6b7c3891549 0x171c4574d718746 0x35d616882f89ae7 0x35de15d800703a9)) (q (w 0x35e62d185a50c91 0x29d26bdc3c309e1 0x17ba6bec1cd0382 0x7345934d6f9ade) (w 0x360615b82fe9aff 0x2a346c1cd590789 0x361e308840e9b0b 0x17c26c4c05710c1)))) (q (q (q (w 0x3a2f8c5bf1762 0x31e40ae4bb196ce 0x36363bd85d89b17 0x10326c7cac702c5) (w 0x62c17e440d8136 0xbf40e5818a9b23 0x365616e86aa9b27 0xbe2076c0ed02a9)) (q (w 0xbda6cbc6ab05a6 0x366615786891afe 0x366e4a785c912b9 0x1eb26cec00f13d1) (w 0x2524004800d001e 0x26364c685c49b3f 0x368600284090da9 0x368e6c98c791491))) (q (q (w 0x180a6d2c6771249 0x85c1334da787e2 0x36ae04880be9b53 0x25126d6c48f0cb5) (w 0x1f226d7c9490cee 0x3400787ad0cee 0x2aa6d7cdaf0012 0x3c0c849bb9376)) (q (w 0x36c62d08009001a 0x62a6d9c2ab103d 0x132c3474db5801e 0x36e633b89589b6f) (w 0x21e46ddc5511269 0x33661158cd89b7b 0x2372024c1850092 0xf8c3f54dbf8cee))))) (q (q (q (q (w 0x172434e47eb8bda 0x2c2604e8b089b83 0xd2a6e1c28f04d1 0xbe26e2c3670556) (w 0x36cc17c4dc7856a 0xebc3b74dc9838e 0x373635d858c9b97 0xf6c5924dcf8b8a)) (q (w 0xbf2592c4ed09e6 0xf843584dd18052 0x4bc6e24dd387c6 0x35be6b788ae9b8b) (w 0x1d4a5d5cbab0ea5 0x1ac26eac57d13de 0x3c4204dd7943a 0x214c0048853001a))) (q (q (w 0x3400487b09bb3 0x6326edc93d001e 0x222a6eec00f0012 0x2434007800d0012) (w 0x243c0da88ca9bbf 0x378e2ee8caa9bc3 0x24b261acc350bb5 0x7f41334de58b0e)) (q (w 0x81c46b4de78356 0x2fdc4234de9918e 0x2fdc42d4deb81ea 0x152c4494bf781ea) (w 0x5b40084ded8f46 0x5a440d4def8f46 0x894134416d82da 0x426f8c0050052)))) (q (q (q (w 0x243b84df3801a 0x37d649c800d001e 0x1b423e4c00f0f91 0x6d44a844c5898a) (w 0x11f43264df791ba 0x95c0208d4a9bf3 0x13443484d4b84b6 0x37ee13b83788d23)) (q (w 0x32c6fec29f05e1 0x32d633a8cb49bff 0x38062d385a30d51 0x10f41d183f11295) (w 0x6d44a54e03887e 0x381612d89cf11ae 0x370a602c3091809 0x68c59c4e07811a))) (q (q (w 0x382623388a29673 0x262a43dc87b0a65 0x1a0c3eb4e0b81ea 0x1b3436782350cee) (w 0x1a5c11a86ca8faf 0x1dac6228377032a 0x28bc3eb85570aea 0x14143688b8f0ec2)) (q (w 0x154c3b547d78a12 0x383e2ba86cc9c1b 0x27d25fcc35f17f1 0x384e0af8e11824a) (w 0x1fb264bc469192d 0x1041084e15875e 0x335e66b89909c2f 0xd5466985771621))))))) (q (q (q (q (q (q (w 0x1f5458e88010eae 0x155c2a9876e9c33 0xb2470a86849c37 0x38765fc86ca9c2b) (w 0x385e12b8e1704b5 0x38325d1c5091745 0x1a0c5514e0d8aae 0x73c5e74aa38cee)) (q (w 0x96400d81be979f 0x7c0de41bf84ae 0x6f60938af8803f 0x1262095c12b13e9) (w 0x1c6c0df449981a6 0x369468d41bf8db6 0x2340af4d1b924a 0x388610e82689c3f))) (q (q (w 0x15fa711c7cd0bfd 0x25c1344e258a92 0x38a6580898c9c4f 0x9aa715c55b10d5) (w 0x2daa716c09d0396 0x324e4c588011926 0xddc5d186e31c36 0x38be4c587a5188a)) (q (w 0x2a9a5a9c12516a5 0x38ba649c98b1926 0x27d2717c98b0eae 0x17743554e31826a) (w 0x320e0e28c829c67 0x22ba311c7110c45 0x2052388cb590482 0x1b7271ac6171c46)))) (q (q (q (w 0x277271bc28d0512 0x189c36e4e3984de 0x38f63f686849c77 0x339c002802d1519) (w 0xa0c3964e3f84da 0x5ac4fc886a9c83 0x264049882b13ea 0x2642721c165011a)) (q (w 0x5dc435855b08ca 0x20ac4fa8a4f01ea 0x241c04680990126 0x7f413782689c8b) (w 0x20aa723c7bf18a2 0x32d43664e4988ca 0x28a42a48ba1196b 0x582725c3770602))) (q (q (w 0x392c721c1651c86 0xd5470587571002 0x1d5a726c6b51232 0x39461bb8e4f9c16) (w 0x17e42994e5386aa 0x39344714e558d9e 0x9bc07a87189c9b 0xcdc0d581fd04ce)) (q (w 0x1d5c39f874912de 0x2494150835506ee 0x1d5c72589189caf 0x262c517809f1c8a) (w 0x213407a8b8f1c8e 0xa841aa8e57060e 0x393472188cd124a 0x34cc4c94e4591c6))))) (q (q (q (q (w 0x11c47124e4781ea 0xfa41f2864c9c4b 0x392e2348dca87cb 0x2dba726c0291a15) (w 0x3d452f4e578a96 0x1b6a72dc26f1cb3 0x3d4368471b8e36 0x1fe43ef8e129cbb)) (q (w 0x24c09189f49c27 0x5dc3ef8e1302ba 0x397e727837a9c27 0x11c431e4e6184de) (w 0x399607a874a9cc7 0x2baa733c2a10e95 0x113a734c7570e92 0x192a242c96b090a))) (q (q (w 0x152c4c84a25944a 0x1ac42688b889cd7 0x295c5ac8e33036e 0x2e2648f891d1246) (w 0x3842736c27718a1 0x20ac57c8a150246 0x5cc0ba886b109a 0x81c2c54e1182de)) (q (w 0x64010825d0b6a 0x315c38b86fd01fe 0xbbc4b7829b053e 0x2da2737c1b505d6) (w 0x1acc4928d1b0fae 0x223448d88f70be6 0x1c6440987e306aa 0x369c48c47d781ea)))) (q (q (q (w 0x2be435a81a9120e 0x315c08a89250e2e 0x1efc0a2833b0542 0x1bac3eb8921040e) (w 0x20ac1398b8f0f96 0xddc0b7886b04ea 0xd543b08c731cde 0x1ccc3a188130f76)) (q (w 0x1c6448d888d0da2 0x22d44938a2901ea 0x1f5e47188cd1c8a 0x179c2288a150789) (w 0x37e423e808f109a 0xddc137882b060e 0x1d841aa8c510e3e 0x9dc4914d1b8da2))) (q (q (w 0x39c67088c511a36 0x16c45d083d30bb5 0x194435a858b1232 0x11742ed4e738d26) (w 0x842d9843f1ceb 0xbc46ff825301fe 0x24941508aeb0f7e 0x1c5c37e87c71ce6)) (q (w 0xc0c1838c570dc6 0x31441bb827304e2 0x1a4c1aa888d1236 0x1d844c48783036a) (w 0x1eec36886eb0e86 0x46c3a540ff9026 0x2e6c3698919053e 0x7fc036807b0db6)))))) (q (q (q (q (q (w 0x96c1828303040a 0x246c47b871904ae 0x1ccc0da8355111a 0xdcc7374dff8da2) (w 0x5bc0b9886b1bfe 0x1ccc446891b02ca 0x204c3dd86d10e86 0x314413b80fe9bff)) (q (w 0x17cc73889071bfe 0x384468d40ff923e 0x248c369807b120e 0x9dc14f8c57007e) (w 0x1efc0a2833b04ba 0x3fc490820704ae 0xd54446891b11ee 0x1b443758733036a))) (q (q (w 0x1d8465c40ff923e 0xf342ed4cb98da2 0x2e2268dc5b10b6a 0xddc13782770602) (w 0x1b443b0835518a2 0x189423f8be89bff 0x295c3588ccd1cdf 0x39c62d4891d1246)) (q (w 0xf342bd85490085 0x1b8c6c684f50efa 0x171c310861f0d62 0x39c4231863f0c7a) (w 0x1c6418083050606 0x16a4349888d1236 0x1f544c489fb0f06 0x38ea738c5f31316)))) (q (q (q (w 0x2e245ac8327064a 0x39c413782771246 0x5cc4268e11120e 0x16a46ff81751056) (w 0xb9412b4dff81fe 0x1efc36887330e32 0x6a430a8c629c23 0x315c491871716b2)) (q (w 0xa84708826f04ee 0x248410387bf028a 0x2e3c37587cb1bfe 0x16a4446891b0da2) (w 0x238c07a87d701fe 0x3fe72288b5119a 0x192c53d84310729 0xc2c0d682ea8faf))) (q (q (w 0x37fe2c585b094f7 0x1ee2708c5090af5 0x1acc49047b9840e 0x162433d865c9c77) (w 0x95a722c7b3032a 0x133c3eb4e7183fe 0x21ac0b78c928faf 0x152460b884d1c26)) (q (w 0x238c1aa80f51232 0x290260bc9270d6a 0x57443581250246 0x21340b2816f142a) (w 0x9d463a83771056 0x3d44c587190eae 0x1c6607f88e306aa 0x305e60b88b5124e))))) (q (q (q (q (w 0x5645cf808713e9 0xd547218a989ce7 0x5cc02f4e4391c6 0x39de493884d1a66) (w 0x384e7218e131c55 0x39dc70987191169 0xd5460b89251b4a 0x386238cc92711c6)) (q (w 0x4a45484c179316 0x156c48c886b1c27 0x1445204e198a92 0x5740b0882b010e) (w 0x3864649816502ea 0x3fc471835501ea 0x213418080ff08f6 0x324e4938719062e))) (q (q (w 0x324c4928e191755 0x249c38c8317109a 0x1c66471835501ea 0x324e18e83210db9) (w 0x143e38a87990a1d 0x192c3268629197d 0x1e6623f8bf28e2b 0x18545124bf38e2a)) (q (w 0x1d7c40889fb144b 0x324c1bb884d0512 0x3d407f83010646 0x204638c88e306aa) (w 0x298c36e84f5191d 0x238c1378289051a 0xabc17c4c8f81fe 0x854715c6dd197f)))) (q (q (q (w 0x24c6478d5d04d2 0x1acc408847b1b26 0x3fc35a89190a92 0x81c19b48118e32) (w 0x64c16187d1191f 0x1b3420d84bf0c32 0xf3c3a48a2f0d9e 0x1c3453187570eb2)) (q (w 0x64e2a4835506f2 0x28bc4fd8a250d9d 0x38aa3e8c7590ebe 0x192c32686270bd2) (w 0x1b346238778944b 0xe543d384b5145e 0x115423f84810afe 0x202c14c8af088ff))) (q (q (w 0x248436782f9040e 0xc043258a250c2a 0x20ac3e8837708fe 0x9bc13a827304e2) (w 0x152440888b50326 0x246c47b86b51232 0xd5407a888d123a 0x194438c869311c6)) (q (w 0x314223fc63101fe 0x344153477981ea 0x27d2068c33b066e 0x11ec7398125142a) (w 0x21ac426882b0646 0x5940b7817302ea 0xa9e07f871908fe 0x1d645178b111c75)))))))) (q (q (q (q (q (q (q (w 0x9a410a86dc88ff 0xbf46c98ab90382 0x9bc1418d9908f6 0x11fc1bb8cd30602) (w 0xa9c49188e306aa 0x1c6435a89190a92 0x39b445a447f81fe 0x248c07a88e308fe)) (q (w 0x2f64593447f854e 0x27d43a481d11002 0xa6408a81250672 0x11ec17c82fd1ce6) (w 0x213441583231c32 0x5bc0b9817510d6 0xd54153847f02ca 0xa9e07f871911c6))) (q (q (w 0x238c23fc3551cb5 0x1f465ec8cb88f4f 0x346c1e68e0d0f89 0x20462c389a30b62) (w 0x3244583809f1a5d 0x381c1348b590c96 0x364a512c2170c4e 0x1b745d888bd1c42)) (q (w 0x289464982fd0382 0x3fc38c891d0f4e 0x3d41808c1e917b 0x238c578c355144b) (w 0x1f440f288109763 0x1d5c40087bb06ee 0x6ac628898b1026 0x1e9c5d882fd1712)))) (q (q (q (w 0x23dc31888bd1242 0x238c1aa80f51236 0x249407f87190d26 0x24623d3c8b5054e) (w 0x18c06048118d72 0x11540468179050e 0x263c2bf882b10d6 0x281451789fb1c4a)) (q (w 0x1d5c3ac875f0e92 0x3fc1808c9306ee 0x1c64471835501ea 0x22f62a482a7124a) (w 0x22f417e8c011afd 0x3d435c89190a92 0x3fc38c88e306aa 0x22f63d38923116a))) (q (q (w 0x248447180f5182d 0x2e263d38923117a 0x7f448f85871c69 0x2341358269039a) (w 0x2e2413782831056 0x1e9c49188bd1242 0x249407a80ff116a 0x152440842a7854e)) (q (w 0x3d44c588010fa2 0x1e9e38c88e306aa 0x3d45d88b130f71 0x238c49080ff06aa) (w 0x1d2a153c7a7054e 0x238c1aa80f518e2 0x3fc19182f90532 0x2c9c1698b368f4f))))) (q (q (q (q (w 0x5cc3d3884c8fa3 0xa9e38c82a702ca 0x99a38cc5870cc1 0x2f1a3d3cd4f044a) (w 0x6ac17d481183f2 0x2e263b08c9e917b 0x12062ef84810c99 0x27d22efc27714bd)) (q (w 0x5740b08a1500a2 0x1f2c3014bb193f2 0x20aa5e3c587171e 0x5d4435884d1762) (w 0x2ec60b2816f02e6 0x2f6637187c71a35 0x7f4600c08d04d1 0x307e0e082fc982f))) (q (q (w 0x2a6e1038a9b139d 0x21da0dbc1b70c91 0xc244314c918cee 0x327e2478ac29927) (w 0x24d265ccba1119d 0x9d45734d2f8a92 0x366602383f89aff 0x15fc27e8465122d)) (q (w 0x106c3674e198afa 0x38861818c6b0ed6 0x38ae1be838109cd 0x1dba57bc09d15ed) (w 0x38ee27d84f708d6 0xc14721c27f06f5 0x39e604b8aaa9cef 0x1b3273dc04f02a5)))) (q (q (q (w 0x123c5b64e7d8a92 0x3a061b288689cff 0x2d62741c3a315bd 0x9b2742c2490486) (w 0x13f441d4e87813a 0x19e270cce190afa 0x38642ad88791ad6 0x23542ee88d88cf3)) (q (w 0xfa61f480369c33 0x286c4148463106d 0x3a2623288329437 0x1ac2745c5e50b85) (w 0x13f45b54aa19542 0x262c3ab8a8a9d1b 0x3a4623289089d1f 0x3a4e2be85810a92))) (q (q (w 0x193260ec5491839 0x3a5623e85e90526 0x84c74bc28704d1 0x2b2416388449d33) (w 0x3a6e232882c858f 0xa2e14581c104d5 0x1ab26eec00d1bb9 0x6d45134e9d864a)) (q (w 0xa44149881e944f 0x3a861cb880e9d3f 0x3a8e0da83a31345 0x264a3e4c9450f91) (w 0xc244114ea588c6 0xddc13a8ea79076 0x171c6334ea986f2 0x2f0613b8bc098cf)))))) (q (q (q (q (q (w 0x20b2755c3f11689 0x10ac2414ead8a92 0x15642aa876e9d5f 0x3ace18a8bf89d63) (w 0x78275ac1c905f9 0x166c34d4eb78792 0x7ac3244eb98b3e 0x3af618082fc9d77)) (q (w 0x3afe12d837b0356 0x38ea760c5dd0d61 0x106c61b4e3b8dc6 0x14ca61bc6c90d9a) (w 0x2e3c4c8879d0826 0x4bc0954ec38a8e 0x4be5fc8e1a8257 0x37ce004800f1be5))) (q (q (w 0x11ca126c34d0499 0x255a239c7670f0e 0x104c6cc47879596 0x366618d8cbe9597) (w 0x3012762c3d10c31 0x118c4514ec784ee 0x3b2e0b78a609d93 0x1b6636c8701023d)) (q (w 0x1c060b781751039 0x39fa766cd6512a1 0x249c43c895d0a96 0x3b3e0d584c49cff) (w 0x14c2708c45d1c21 0x1ab260dc5331836 0x35c2768c3250d12 0x13f43504d71836a)))) (q (q (q (w 0xe8c2da4ed38612 0x56604381589dab 0x3b5e48886171225 0x245a649cc9310f1) (w 0x367a76cc8cb0612 0x2e7a645cc8b0612 0x3bc0aa4edb824a 0x8ce0b782329dbb)) (q (w 0x264a76fc62517d1 0x1e32770c4fb08ba 0x3b8e0068009001e 0x1982772c16f10d1) (w 0x2672773c2a1091e 0x3ba6494889111f2 0x228449f89011339 0x192412488ae933b))) (q (q (w 0x3bae2a4892e8493 0x46e08d811d0dbd 0x3a8208ec48b0ec9 0x2b5c76f4ea189ea) (w 0x1774358851b199a 0x8ec6ee4edf8646 0x3bbe0da8bca9ddb 0x252c4a98dc112ad)) (q (w 0x23bc6e088f29de3 0x81c4ab4dc191d6 0x344c49a4ef391e6 0x344e479895710f2) (w 0x3bd6477820712a5 0x20a2166c2cd11dd 0x2c4277bc91304f2 0x5cc42c4ef99002))))) (q (q (q (q (w 0x3400488929df7 0x25047714efd801e 0x3bfe1d1894c9dc7 0x3c06425850d122d) (w 0x23ca77ec92b1df9 0x143440d4f038a1a 0x15fc78084651076 0x20c46f94f058afa)) (q (w 0x20f40b8881c9be7 0x3c0c423416d82da 0x3c1e2ad88789e07 0x21d2784c55b10d1) (w 0x15247824f0b8ab6 0x3c3e27f88549e1b 0x3c46425816910d1 0x5c4789c549109d))) (q (q (w 0x34cc50d880d1d5a 0x21640b48874901b 0x20ec766892682d3 0x3c5676b86ce9d9b) (w 0x3c5e4938da50d99 0xbf4279802d1631 0x3ab45258e929e33 0x13c2786cf051e1a)) (q (w 0x10ac2b045238a46 0x3c761c785249e37 0x20e278fc1310a81 0x1502790c91508ca) (w 0x2da44ac4f238886 0xee44ec85229e4b 0x32444c388708a47 0x148e2d485229923)))) (q (q (q (w 0x226c657802d15c1 0x3ca6792895a9e4f 0x36cc6d789871271 0x24e61558ee31b3e) (w 0x266441b8ae5130d 0x119454f49999076 0x246da4a9f8f4a 0xf6c2924ae5801a)) (q (w 0x23921edc4ed09e6 0x17844574a97952e 0x3b3e76782f69b6b 0x2cde53b8b3705f9) (w 0x752574c5c915d1 0x35dc17e4f2b805a 0x36e433e4d7785f2 0x2b72796c95912a6))) (q (q (w 0x11c458e4add8c2e 0x3cc630b8bac9e5f 0x398e41d8e6312b5 0x248a799c55b1ad5) (w 0x24c279ac85909fe 0x114450d4f379622 0x351c4904f3988aa 0x286c40689929a8f)) (q (w 0x28d60928a34901b 0x3cee42384ff11c5 0x3cf641e84ff10d5 0x49479fcdd11b21) (w 0x3d0623d815d02c2 0xbf27a1c0811a6d 0x3d1e6c88f4583a2 0x5827a4c677134d))))))) (q (q (q (q (q (q (w 0x31847884f4b958a 0x26ba0b4cb6b02d2 0x210c3c64f11812a 0x245a7a6c7710f5a) (w 0x1caa7a7c83b00ee 0x15bc21d472b8ae2 0x395e2b38e568877 0x2d4a7a8c1770ff1)) (q (w 0xc746cb4b5382f2 0x2e8e2b58ba29b2f 0x29d2712c5671c49 0xe3466a4a759af2) (w 0x335616a8d74871b 0x33626bac59b1b19 0x6245514cd9830a 0x188e2ce86229547))) (q (q (w 0x380a537cd7914dd 0x61c556456d8ada 0x36360bd8e72955b 0x2fca38ac1a50e29) (w 0x159c3ca4bf3834a 0x15c62b88ea28f2b 0x19e23e8ca770fa1 0x35e40db45698ad2)) (q (w 0x19e6202896c836f 0x3842018c1850061 0x15bc5af456b8ad6 0xe361f0838c92db) (w 0x1f5a1f0c59f1545 0xa445f947d79af2 0x159e2b38c1c9547 0x245a2b7c56f1835)))) (q (q (q (w 0x119421e4b5f9d9a 0x306e232872a97e7 0x261a116c38b0459 0x3076489890f15b6) (w 0x380e4ad8f2d1299 0x23da4ccc4711331 0x38461be8903101e 0x55c09e8abd1aa9)) (q (w 0x20b42a5881c82af 0x35561208ddc957b 0x244a5c8c1191721 0x88a6b2c94d1aca) (w 0x2ba44984e738476 0x2ba6496882d126a 0xce2751c11910e5 0x362c79f4ecd8dd6))) (q (q (w 0x3cb60ae816100a2 0x30963ce87e11849 0x81c77a82791069 0x3cfe6c58f4684f3) (w 0x3d32613c115184d 0xe8c49645038a06 0x3d4e27287291e9b 0x63a7aace2b11ed)) (q (w 0x7342f84f578566 0x238e27e88e29eb3 0x3d6e0998b691b35 0xda53acd6f14e9) (w 0x3d6c794403787ca 0x29d40f887a687cb 0x11c47564d6f915e 0x9a40fe833a9e53))))) (q (q (q (q (w 0x2c1c130844e9eb7 0x3d7e27a8c4a9ebb 0x367a7b0c2070679 0x248a7b1c6dd09fa) (w 0x23ca7b2c95b09fa 0x19ec44b4f6791c6 0x198410f85b48cf7 0x13b42788487072e)) (q (w 0x3da61098ddc843f 0x256c4ab86171cc5 0x25fc4cc89929cc7 0x3d2447849999026) (w 0x353a7b5c8ef11d6 0x172458b4f6d8382 0x25c44bb87f110b6 0x3dbe1f2898b0a1a))) (q (q (w 0x21027b8c4630e55 0x9dc12b4f73862e 0x3dde0ba8ab89eeb 0x215442d8677130d) (w 0x262c18b87f110b2 0x3de669989879ede 0x2d527bdc173108d 0x3de24d2c2b5134a)) (q (w 0x1ad44724f7d8d6e 0x2e8473688e49eff 0x154c34188969f03 0x4cc13889930832) (w 0xc5c6288bb7133e 0x24044a688ef10b2 0x3e025dbc0151142 0x31d25dbcbb70d6a)))) (q (q (q (w 0x2d4c56a4f8186aa 0x3dcc2814f8396d6 0x2b546278f288a07 0x3de44c98b6b0d6a) (w 0x3e0442c4f739a66 0x48c2814f8191de 0x1ad456a8f291f06 0x2dac3ab8f811ee6)) (q (w 0x3df4153898b1326 0x2032794cf791a66 0x5846998081012a 0x140a7b9c6b5101b) (w 0xa9c0b28f73169e 0x3dce7948f790d6e 0x20360498d371019 0x27e40b0808d02d9))) (q (q (w 0xa9c7b9880d0a06 0x3de479481650d6e 0x140e1598b4a82db 0x214442b86170c71) (w 0x25c44bb896512ce 0x1a6434b850d0a0a 0x261c3ea88010f76 0x18e64c588131ede)) (q (w 0x2a0a406c6b70d76 0x9a4583844f048e 0x34de10e8409012e 0x216c1aa86770acd) (w 0x261c2868f031496 0x2edc31cc6390d72 0x29024c3c80d002a 0x261c0b28b4f17da)))))) (q (q (q (q (q (w 0x213c18b8842930f 0x3e0435a8549125a 0x2ede4c58b6b0eae 0x27c7bb80dd0e9d) (w 0x2edc0b2816102ba 0x20340b68639130e 0x314462283ae82db 0x325c64a876f0aea)) (q (w 0x262c53f87571002 0x20fc424881506aa 0x3c0c4bb897310a2 0x5b428685050a12) (w 0x291c3c6416d901a 0x3ddc0b0463994f2 0x25ce53c880d82ca 0x261e3bb8f490ee1))) (q (q (w 0x2ecc09c8b9f1331 0x5b428189870272 0x2e8435e8930973f 0x21d45a98836976f) (w 0x1e345db816f02ea 0x266a5cfc503173e 0x31ac52f4bed82f6 0x2dac70d8e0d17f2)) (q (w 0x297c1a6834a992b 0x39e474c826f1272 0x20c60e8a6d1642 0x266475287f108aa) (w 0x24e610c898b1326 0x266653c830107c9 0x261a073c0e70221 0x24e65cf89391332)))) (q (q (q (w 0x26660b2899b1019 0x25ca49ccb9f1272 0x24e45db8f250602 0x326c5a54939973e) (w 0x23fc620497389da 0x3cc435d8a6d913a 0x1a6434b83150c76 0x275c4e182c50ae6)) (q (w 0x142428282770bbe 0x262c3ea8757002a 0x23f45fc876e973f 0x175430f8bab1132) (w 0x18f42cd8d9b0b92 0x15d42bc82770c7e 0x542848505173e 0x3d922bac98b0faa))) (q (q (w 0x15d46dc895912e6 0x24e427a8b8f0fc2 0x253c6e589e28aeb 0x2b7464b88a51206) (w 0x14142cf86950cee 0x185c3ff49738a12 0x247c49085c90fff 0x366c3ff895495bb)) (q (w 0xebc70d8b048fff 0xbe4180837b1de2 0x6241c185990532 0x121c3ff865b0cbe) (w 0x31144b98add09da 0x1d5c28484fd09ea 0x262c40087f10faa 0x1aec3ffcb8f0fc2))))) (q (q (q (q (w 0x121c66e49739332 0x3d9435d84ed12a6 0x25cc4a68db912b2 0x1adc49c84f50aea) (w 0x58402889868aeb 0x39b40b289f902ba 0x24e613b82331922 0x25ce0b28c710675)) (q (w 0x173c44b8c9503fe 0x1b3434d85570aa6 0x24044a68db906aa 0xc5418889391142) (w 0x547b583e51d72 0x1bac4c588010fe2 0x310249cc5750da2 0x18ec1aa88df1106))) (q (q (w 0x177c34c83150622 0x262c3ea87571386 0x261e13b85090a0a 0xa9c2788f2709d9) (w 0x24e44ccc4f509fa 0x2345ca49398aea 0x19dc31a86ca95bb 0x2c164a7835518a2)) (q (w 0x6541d7835114bd 0x269c261876b0ede 0x2c142e4896512ce 0xc44234846d1d72) (w 0x1fc440087bb062a 0x204c1f2899316d6 0x27e44064b059316 0x1fc40b2816f1922)))) (q (q (q (w 0x24e47b5898b160a 0x25cc52f49398aea 0x1b2c44b8235045e 0xc442ab85530d36) (w 0x2eac3f888010dd6 0x22844c586d107ca 0x25646dc894d1202 0x2fbc73e497386aa)) (q (w 0x24e44b94a5f8a92 0x23c249cc5751ed6 0x19dc4b9c37706aa 0x304c32f4b058d2e) (w 0x3ba25cfc8f11b82 0x9f42b386cd0aae 0x2e7c6288c7b06aa 0x1ffc62286b9160a))) (q (q (w 0x13b424385090a0a 0x1d5c27e82a709ea 0x1f844c588010fe2 0x37c65747ff971e) (w 0x19dc7074b0585fe 0x23ac4a787ff06aa 0x204c40087bb14ce 0x6ac27883971316)) (q (w 0xa9c27a84ed160a 0x1ffe2ba893909fa 0x254c35c85671261 0x36e44ac83551346) (w 0x6ac3ff894d11de 0x13b42788397160a 0x24e427a84fd054e 0x2d5c47547ff8aea))))))))) (q (q (q (q (q (q (q (q (w 0x2dac3ea8e6d0d8e 0x2d6a49cc98b0bbe 0x269c4f1863f08da 0x1f542e4896512ce) (w 0x269e40987bb1316 0x20cc5a78b530ee1 0xc544d349e390e2 0x5d44f189a79086)) (q (w 0x9dc49c816502de 0x3dfa49cc575002a 0x1ad47744b5b9742 0x11b4140827d188a) (w 0x31443ab85570aa6 0x262c5b589931742 0xdcc4d34b5b96b6 0x2b7441949a79086))) (q (q (w 0x24e45ad8175134e 0x24e60b685750ffe 0x269e5d086b51261 0x2d3c5adcb530f19) (w 0x5bc0ba8875106e 0x3025cfc9a702ca 0x3060be808300c2 0x269c0ba8add106d)) (q (w 0x1ffc0b68939173e 0x5d44db89e282db 0x9dc0b2857902de 0x15d40b68015130e) (w 0xbf41d78cba82fb 0x325c2cc81ab0ede 0x25944b385af14ce 0x2c4249ccc450b92)))) (q (q (q (w 0x24b44a583550a92 0x203449c496591d6 0x1f5440087bb12ca 0x14144c588130eae) (w 0x13d427883970a12 0x5f435984fd054e 0xa9c27684a912ea 0x1ffc0b684f509fa)) (q (w 0x17d42d7417d8aea 0x20043dd86950d9e 0x2dc44c588130ace 0xd542a486b312a6) (w 0x5f44a688ef1262 0x13c424384a9072e 0x13d427e82a709da 0x5b62ba87ff02da))) (q (q (w 0x58a0bec08d02fd 0x49c3d145758102 0x194457045f5826a 0x1006200863e8d2b) (w 0x13d427e84ed054d 0x24e609b8a408fff 0x27124b2c17b10b1 0x3d6a4b3c1370246)) (q (w 0xfac0d749878dd6 0x245c5bd85ff010a 0x18430b8ec90b0e 0x21e435d8e6312ae) (w 0x2e3c76587d50f96 0x254435b895d1316 0x186462895b04ee 0xd2c18081fd1d9d))))) (q (q (q (q (w 0x177c3ab834d1386 0x1843d682b31316 0x1864ad88c504ee 0x1844798e6d1189) (w 0x291c030c16d12b6 0x269e35e8934835f 0xd9436782811881 0xaf429684b71d96)) (q (w 0xa2c2278d9f07d6 0x245c41d80911d32 0x221c22a847108da 0x22a42a58b6b1322) (w 0x262c40087a5120a 0x3824f1c9890f3e 0xfac074852d090e 0x3a64145844f1b3e))) (q (q (w 0x20ec22a89170122 0x15247128991110e 0xacc4ad89e310f2 0x1e7c4c587a50f5a) (w 0x5b40d789a71312 0xafc6e541af80c2 0x3b0c3a5846d096e 0x39ac72b837716d6)) (q (w 0xd4c2a582330232 0x26243cf898b0eae 0xd542a48cd6896f 0x1d2e4c5880118a2) (w 0x269e030809702c5 0x31441418b531075 0x269c48b88871e0e 0x23cc4ad898b0f4a)))) (q (q (q (w 0x1820d7c16d035e 0x6427349a79492 0x221c27b852b16e6 0x3b841d1872b12c6) (w 0x269c48b84631d4a 0x31c4a388a9126a 0x1e9449381af0f5a 0x26243cb87831316)) (q (w 0x278e0b6895b12a2 0x118c395806d165d 0x1e0c4f189a7122e 0x256c4a889271312) (w 0x6be0b681af0f5a 0x1e7c5b58f5f0a61 0x41c19649a79312 0xbfc07081c105ae))) (q (q (w 0xadc256847b12ea 0x3a9427a8bf093c7 0x1e0c524891708c6 0x256c03081af1312) (w 0x6be09c806182da 0x24d425b812510f1 0x23cc4a389051152 0x256c03081af0276)) (q (w 0x4d43d641af82da 0x299e030816d035e 0x22a425b812310f1 0x24d44798947120a) (w 0x1a463488672973f 0x6bc3d68b9f12b5 0x4dc0b68a6700c2 0x1840b681af0f5a)))))) (q (q (q (q (q (w 0x4d409c87ac80c3 0x27e45a987ac835f 0x5bc0ba88791076 0x1860b6806102ca) (w 0x34cc4838d8d1c91 0x20144c88b6b09fa 0x2eba533cad50016 0x2e7e5338a911a66)) (q (w 0x2aac6e282891df9 0x2ede10c809314d6 0xc5c5db8e8f116d 0x2a445cf884f105a) (w 0x22de0308a6716a6 0x12cc1c584c71af5 0x2544d2874f14cf 0x26960058163148a))) (q (q (w 0x62433048b7916e 0x106c39e4b9f830e 0x30945d6865d092a 0x2e3c78b8da506be) (w 0x262c40088130fc6 0x2ede492891b11ee 0x370a401c05b1005 0x3a344fa4bef8106)) (q (w 0x140c5204c1d9bda 0x161c5db8990984b 0x247c49289210a92 0x2e8427e85050a12) (w 0x123c38c4bb785c6 0x2ede1978bb68e33 0x2eda612c8b71849 0x9bc5374bb78d76)))) (q (q (q (w 0x128444fc89f06f6 0x2e8427a84ed09e2 0x7045448a790602 0x30945db8a4119be) (w 0x29be35b88b700c2 0x1a6c32e85cf0e79 0xfec33b8c450aa6 0x23e419782e316d6)) (q (w 0x25fc2c380c71252 0x262c3ab88130fc6 0x173e4968b8f0f96 0x13d427e821f1231) (w 0x204c3dd87e30b9e 0x24cc35d892f0b0e 0x29bc45b8893125a 0x2a4442d421f8d6e))) (q (q (w 0x1cf60058ae08b9f 0x1cf245bca671631 0xc547214a67843e 0x299e5228a6694df) (w 0x25c2278cc30c25 0x2d2a5dbc21d0812 0x87c53387ff0cde 0x3db2533ca451742)) (q (w 0x2e1407e4c25851a 0x841e487390dfa 0x173a07ec729101e 0x2e822e7c877170a) (w 0x25d237ec21f1332 0x11ec15b889b0d22 0x13f415389999482 0x87c2c88a671742))))) (q (q (q (q (w 0x13f45d04c7b8dfa 0x19dc1aa8a5e9923 0x31ec35986fc94bf 0x2e1454888408dfb) (w 0x262c3f88757183a 0x307627e899308aa 0x3ae422a82e301f9 0x384460e85cf018e)) (q (w 0x15142a5854708aa 0x264c3ab87f10f2e 0x1844c5898916d6 0x87c53382a709fa) (w 0x221452f877681fb 0x2a2457d837a8b9f 0x2c1417c81c10602 0x11545248b1901be))) (q (q (w 0x29044c589930eae 0x299c37e80fd00c2 0xc0444f4a5f843e 0x37c58282f90b2a) (w 0x13d43ff84f10942 0x87c07e8a4114be 0x290207ec06114ce 0x3244153489f93c6)) (q (w 0x299c37e80fd113e 0x8d444b40fd843e 0x3144622869b0d96 0x1d5c2a9867706aa) (w 0x10644c588010fe2 0x23e437ec99316d6 0x24cc472892d1122 0x99a4f1c2a709fa)))) (q (q (q (w 0xbe252fc28d0382 0x3ba2156c2ad0636 0x14142848557062a 0x2eac1bb86cb046a) (w 0xd5462886fd188a 0x1d5c44888f90cee 0x24cc496898b1002 0x1bf610f80fd11ca)) (q (w 0x31ac64a87691d6d 0x31442a98c4504e6 0x1d5c27e899316d6 0x23e44c487971316) (w 0x194447288911252 0x3ba41e485b294cf 0x2a2644888f9112e 0x2a2413d80c11059))) (q (q (w 0x9bc22a8d4f0356 0x30423d88928183 0x31d41808315109e 0x155c2a98c4506ee) (w 0x31443ab87bb15aa 0x262c4098b6b1326 0x13f4533801506aa 0x306472892d054e)) (q (w 0x9cc06882511511 0x31142a9837704e2 0x1d5c494835518a2 0x1bac40987bb1316) (w 0x2dac4c984190da2 0x1b46496865105c6 0x31ac34b8e0d0d99 0xd546288c4506ee))))))) (q (q (q (q (q (q (w 0x14244c588010eae 0x24a447c80150da2 0x227a368c8e51122 0x1bf406086d1148a) (w 0x38ba07ec21f01fa 0x19dc56d8903114a 0x240c4528c94843f 0x1a6c64686ca8dfb)) (q (w 0x299e35e80fc913f 0x150c2a0889b15c1 0xf1c37e4a8996d6 0x1a6c37b83150cee) (w 0x21f42e385a30266 0x3ae422a8a89188a 0x1fc43ab80611326 0x5407e86b91316))) (q (q (w 0x28fc57046fd94ce 0x1bf427a84fd054e 0x387237eca6701fa 0xe0c3238e1b0c2a) (w 0xc540c385c707a2 0x2da4561869b19b6 0x204c3f188010cee 0x262c3f88eb908aa)) (q (w 0x1654225821e9513 0x193444f82271ada 0x9bc18a8d6f0c96 0x23c41aa8c5106ee) (w 0x1d5c2a084871512 0x11545b585431002 0x262c3f88eb91326 0x180410186e2843f)))) (q (q (q (w 0x240c45289551c36 0x1b0433b83c711e2 0x4cc34d86f7062a 0xfac43e85c70b46) (w 0x11546228eb9043e 0x264c3ab87f10f96 0x87e4c58b8f16d6 0x87a44fc0df05f1)) (q (w 0x3f453386fd0d72 0x2914520421f80c2 0x299c27e82a7147e 0x3f437e821f09ea) (w 0x112a07ec0fd0d6a 0x4e407e421f95ae 0x1afc37ec0fd1aa6 0x173e2e7889294cf))) (q (q (w 0x299c49cc13b1271 0x2a2635d8a6781fa 0x278e5448baf13c5 0x22da39eca890e79) (w 0x278c39ec73d176e 0x164c53380610016 0x13f439e82a693c7 0x299c2c9800b13c6)) (q (w 0x2b522c9ca8900c2 0x164c2e78b6b0246 0x29022e7c0fd1512 0x164c2e787ff01ba) (w 0x299c35c8a8901fa 0x173e1f8890e8b27 0x1eba39ece911059 0x14436a497d92fa))))) (q (q (q (q (w 0x3d8443949e380b2 0x2e840604a67952e 0x1bf42c982a709fa 0x49414c8a668183) (w 0x164408a89991696 0x4544d3854b002a 0x164c36880c101fa 0x15244d346d18dfa)) (q (w 0x266462888e49333 0x14402b826904de 0x30407e81151482 0xbe2368c6fd0da2) (w 0x3744ba86918d22 0x3f406086d101b6 0x164c35a85910b26 0x206a060c5930d66))) (q (q (w 0x30207ec17502e6 0x5bc2fa45939766 0x5945f546d18272 0x1bf45a68a408dfb) (w 0x1e8a37ec5930182 0x234380499982de 0x594406812302c2 0x30637e80c10b26)) (q (w 0x363a2c9c80516bd 0x20545008593134a 0x164e06088c50f5a 0x194435b819311e5) (w 0x18c441d82750b26 0x2ecc4a3890500c2 0x15d406088c5126a 0x1eb452280c10f5a)))) (q (q (q (w 0xc0445e41938182 0x23cc38f88c48b27 0x4644d38e7e8dfb 0x20ec0bc88790a96) (w 0x1d5c28188f30dfa 0x57449a8bb31316 0x64c3a680c10326 0x10fc1e58b728e9b)) (q (w 0x1e0c2a28bf31832 0x22a44c489911326 0x3044a880c7128e 0x23448b883b08ca) (w 0x58c036874d1492 0x2ecc06089350326 0x231438f883a8327 0x262c3ab857511e6))) (q (q (w 0x1eb40c98bb30d7a 0x124c08e474d8182 0x1eb4522874c823b 0x3ac45b5474d8182) (w 0x24144938d331dc2 0x12ac3a7480d928e 0x9c413986e3101a 0x217448b823318d2)) (q (w 0x5e40bd808f10f2 0x262c3ab86fd1076 0x251c454850311e6 0x58c0c98a4f1766) (w 0x1bf606088c50e9a 0x13d43958a3f054d 0x1af44c489930f06 0x254403681931766)))))) (q (q (q (q (q (w 0x58c046883b08ca 0x1d3437e8a49122e 0x1aec4ab41938182 0xddc60983388dfb) (w 0xa5a3a6c75f0ea2 0x27467a480d83e6 0x7cc7b448bd8396 0x58a462c26b04da)) (q (w 0x21924d2cb230a7a 0x34d24d3c35506ca 0x30c417d4a67800e 0xbee5be86710b86) (w 0x27a22e1c13b1009 0x3c40a94671813e 0x1bdc2d1887c9513 0x168c2d286468def))) (q (q (w 0x2bee1ee83c295c3 0x3ad23fac0950fe9 0x185c53648119022 0x2d36002840e94db) (w 0x2a625afc6bb17c9 0x2a625d7c3650cee 0x1ac435483010cea 0x6841948a76976f)) (q (w 0x17746654beb834e 0x30c60f58d5c983b 0x31ee6f185dd0b7e 0x1e32646c6bb01fd) (w 0x339a64ac1350272 0x103c2294c978432 0x32ee14188249937 0x301a661c9410729)))) (q (q (q (w 0x192c5874c078706 0x3cdc4974cd784de 0x19bc2ca82fe99bb 0x1c322cac4ed09e2) (w 0x3142337c83508ca 0x1584218864b04de 0x3d40b284ed0992 0x31441168f1a98a3)) (q (w 0x309a628c56302f2 0x13b43ab815d090e 0x5d41aa8ed906ee 0x31442a189091052) (w 0x31644494c2781ea 0x12b468681250f62 0x13b40b0815d090e 0x38e43254d358d66))) (q (q (w 0x1bb43d086150ec2 0x1bb607a83550a5a 0x1d5c4008c2113b9 0x309a4c5c98b06aa) (w 0x158c2a185951a6a 0x1acc5708b8718a2 0x30442f388189843 0x2b845c38c511842)) (q (w 0x3b644c548198d66 0x165469a898b81ea 0x378410384c48b2b 0x1bb2610c0f51222) (w 0x30843d8889307e2 0x192c703826f002a 0x1ab421882250602 0x19947a585611546))))) (q (q (q (q (w 0x13b424384ad0992 0x20645a985951822 0x1acc2a18ae1170e 0x314468785630d6e) (w 0x1324276459581ea 0x16562ca842b0ac2 0x294c5028c810875 0x15fa332c0f507e2)) (q (w 0x19943d280f502ea 0x244c3a589088ddb 0x19945e9474b81ea 0x19ba40cc0f51436) (w 0x20644a988350506 0x24c450d86e68cdf 0x19be337892f105a 0x118c44386650f49))) (q (q (w 0x343c449878d0f62 0x1d2c337817916a6 0x1d2e0ba88288cdf 0xd540ba8b11106d) (w 0x5d441648199002 0x2066332881897a7 0x2064610c1751069 0x20663a58a1b17a6)) (q (w 0x118c1aa86651df1 0x222c449878d0f62 0x594687881916a6 0x1acc2a189750cde) (w 0x27022cac5950ac6 0x286c00a806d1dee 0x4945a9888f0cd6 0x3d448889131116)))) (q (q (q (w 0x19ae092815c8ccb 0x2212337c1650f1a 0x20660bc8b531a1e 0x2062376c4650dd9) (w 0x1bb441286b712ea 0x238447285630a86 0x1adc2ca86b311da 0x10f45bc896c8b2b)) (q (w 0x3d41f88a53140a 0x14646cc898a8ddb 0x5cc148884b1bbe 0x13d44848a630e96) (w 0x13d45d2481984de 0xd5454d498b81ea 0x5d450a88349383 0x3ddc00a89c10f62))) (q (q (w 0x1b408a81250246 0x3d40b2816102ba 0x2a6e0b988569383 0x2ecc08a8aa912da) (w 0x262c4e089890f3e 0x206407a85630a86 0x2e1c3eb826f03ea 0x10ac1c886b30a86)) (q (w 0x10ae2ca84cf0ac2 0x28540ae81230cc9 0x5943a581731096 0x3c5440489fb0afa) (w 0x3372332c0f506aa 0x13d45b547d786aa 0x2854586481981ea 0x48c3e9866f1eee)))))))) (q (q (q (q (q (q (q (w 0x27040b0815d00da 0x1bb43d2466f82ca 0x19bc77d84630af6 0x19be07a816507e2) (w 0x1f5c2318c5f1011 0x1ec2376c0f51262 0x1f4e5a98a1513f2 0x5d40b9883510ae)) (q (w 0x20640b286ed0cde 0x150c215866509ea 0x16542b184f50d66 0x2814638896c8857) (w 0x19be54885248ccb 0x2fcc60c80710db1 0x2092376c0f508ca 0x304447586ed189e))) (q (q (w 0x14cc08a80d30cde 0x281c3d28a53140a 0x133c27a85430afa 0x23b41f888df1106) (w 0x23a44b486b30282 0x22120a0c0f50d6e 0x57476d8a150246 0x5947bd8175104a)) (q (w 0x51c0bc8cba8cdf 0x1e94477866508c6 0xe24337857d0282 0x13d42a185630ac2) (w 0x23b44728595099e 0x1adc21588e10d66 0x2a7c2bf414181ea 0x51e07a846500ee)))) (q (q (q (w 0x1cba215c68917a1 0x33aa2b1c0f5036a 0x38045a145958bd2 0x19be18380d08ccb) (w 0x24c2376c9f91e95 0x2dea397c90908c6 0x395c43447d787e2 0xd4c55348099212)) (q (w 0x2706147826a9317 0x432240c28f0901 0x5bc4364a0781ca 0x2a7e13b837494a7) (w 0x3184553c16f10e9 0x2d0e07a8b6b1dca 0x208a5bcc4631df5 0x36d25c3c833036a))) (q (q (w 0x73c6524ba5833a 0xa4414987dc9823 0x309e0938a908527 0x1712628c1c51d15) (w 0x63262fc3bf039e 0xe4c2b04c818432 0x6d446c43938722 0x3d44094ca5929a)) (q (w 0x301607a8c049027 0x2db265dc16f10e5 0x5f40b14b6d81ea 0x17a4323417d82ba) (w 0x2b6e56d891699d7 0x13823f9c0f50fe5 0x3d42c044e181ea 0x15f607a857c8b03))))) (q (q (q (q (w 0x14ca4e5c0f51395 0x3d4298453381ea 0x14b607a852c8a63 0x15ea2bfc0f50afd) (w 0x3d4272457b81ea 0x139e07a84e689cb 0x14d2271c0f509c5 0x3d44eb453581ea)) (q (w 0x10f607a843c93af 0x110221fc0f5087d 0x3d4530444181ea 0x2dae07a8b6a94c3) (w 0x159251dc0f51475 0x3d45b4456581ea 0x271e07a89c696d3 0x2e3a4cfc0f5133d))) (q (q (w 0x3d44c44b8f81ea 0x205607a88149313 0x31da021c0f50085 0x3d419e4c7781ea) (w 0x78607a81e0867b 0x282a4c7c0f5131d 0x3d460c4a0b81ea 0xf5e07a83d69833)) (q (w 0x2fc2678c0f519e1 0x3d43d54bf181ea 0x1d0607a87408f57 0x322651c0f51945) (w 0x3d400a40c981ea 0xe9607a83a4802b 0x1efa4c9c0f51325 0x3d45b747bf81ea)))) (q (q (q (w 0x26d607a89b496df 0x336a4d1c0f51345 0x3d46814cdb81ea 0x264607a89909a07) (w 0x2eaa5d6c0f51759 0x3d443d4bab81ea 0x343e07a8e0890f7 0x395269ac0f51c69)) (q (w 0x3d43dc4d5381ea 0x228e07a88a28f73 0x39aa6bdc0f51cd9 0x3d45e34d8d81ea) (w 0x131607a84c4978f 0x3a4a513c0f5144d 0x3d47614d8f81ea 0x2ea607a8ba89b37))) (q (q (w 0x3c126dac0f51c55 0x3d41194db981ea 0x370607a8ec68467 0x399a2efc0f50bbd) (w 0x3d41f24dc581ea 0x210e07a884287cb 0x2fca6e5c0f51ea5 0x3d43ae4bf381ea)) (q (w 0x377e07a8f0c8ebb 0x2e9a099c0f50265 0x3d40b44ba781ea 0x382607a8f5482d3) (w 0x3752200c0f50801 0x3d40604dd581ea 0x383e07a8e8e8183 0x5b2030c0f500c1)))))) (q (q (q (q (q (w 0x3d4752416d81ea 0x1e4607a87909c23 0x12da4dbc0f5136d 0x3d40c944b781ea) (w 0x38cc2ee8dd681eb 0x1c403a8b808327 0xfc4280844108b6 0x9a400a40718746)) (q (w 0x1406036807708b7 0xbf26ebc79709c9 0x38ae2288e1d805a 0x75a717c11910f5) (w 0x1ba45b74e358052 0x99c72682688dd3 0xfc42b6892096df 0x18f411b8d748adb))) (q (q (w 0xb646db4e398c7e 0x1dba721cbd11d82 0x2e6a724c5070a16 0x30c457f4e4d82f2) (w 0x52618c5dd0d76 0xddc1808e559606 0xef46e74e639bf6 0x1af44784dcf83a2)) (q (w 0x18f2735c9331ccf 0x1e943ea857f083e 0x1af44994e6d88d2 0x2cfe59f863a9cff) (w 0x3a2e22b85470afd 0x54a621cc430bd9 0x27ec2c0424b8496 0xc746a18e329d1b)))) (q (q (q (w 0x12e406987649a87 0x3a3e0ef82568973 0x3a465f4824716fd 0x226e003889b1631) (w 0x2d62749c127189d 0x7a46ba4ea58c4e 0x6fe74781be9d63 0x3a3e3b087331d7d)) (q (w 0x1ac41ee8bd705f9 0x3ade28c832309e2 0x3afe0ae81230eed 0xdd2761cedb142a) (w 0x1b7c0ca8303069e 0x6b40d981ff040a 0x1d84399825b04b2 0x21c04087769d8f))) (q (q (w 0x3b2e70587a49d93 0x3b0c41c4ecf8af6 0x216c0b7887702ea 0x3b3a761c16502e6) (w 0x112c48a4ecf89fa 0x3b6e0498cc88897 0xdd2770c6bb12a9 0x28bc5c74ee99c9e)) (q (w 0x3be61aa8ba89def 0xd2a6c4c00b1b11 0x81c19e4f0583fa 0x160452a843e9e1b) (w 0xd946fd4f1588c6 0x12de0b784b69e2f 0x26f20abcdc702ad 0xc8417c4f1b8396))))) (q (q (q (q (w 0x15fc52a8bf29e4b 0x9944c64a5588ca 0x17160e685c49e4f 0x58a6afc1cf1abd) (w 0xb45474f299176 0x4d40ab82fc9e63 0x3cde2478b6c82af 0x102a7a4c48f0a69)) (q (w 0x96c00a4425884a 0x340048d9c9ea7 0x14c23d4c7a91b3b 0xc946ee4f55822a) (w 0x2fa45344327864e 0x29a623c8ad7072a 0x3d6e1378a371619 0x3a8a7afc2a111dd))) (q (q (w 0x323c19c892f191e 0x160c5a68c889d47 0x20ea2c1cbe51982 0x1a9c4f54b4d84ea) (w 0x3d864a688d91606 0x1b8a604cc09095d 0x5cc6ec4f6984f6 0x3dae1cb8d049bb3)) (q (w 0x38144758a27118d 0x3db624785309c0b 0x139a7b7cb211009 0xd347284f73891e) (w 0xb40028c9a9ef3 0x1c6574c9b8296 0x262e705898a9efb 0x382c3ea4f7f91c2)))) (q (q (q (w 0xc5c4254f818c7e 0x2f341ec85bc9f07 0x3e161cf85ae979b 0x205472f8a7f13a9) (w 0x3e1e3ce8b8e93ab 0x19847c4c7e1171d 0x3e3615089c69f17 0x139a74bc2171d2d)) (q (w 0x3bdc3654f8f8f2e 0x3e4e3cb89889f23 0x10f27cac2771cbd 0x126c5c7456d8ada) (w 0x3e5e50088148937 0x39627ccc47d0c95 0x2d1c40a4f9b84ea 0x2a4409382a6968f))) (q (q (w 0x3e7e2a4857c9f3b 0x3012072c0e50299 0xb546ca414d84de 0x3e867ce884c9b2b) (w 0x3e427d1c7cd1029 0x38d41334f918c2e 0x1af448c4e3584d2 0x3e9e2a488869f4b)) (q (w 0x397c43583071f41 0x23345d88fa194c2 0x11441fe83b29f53 0x15fa1d9c477089e) (w 0x3341544fab88e2 0x3ebe23185809f5b 0x19d4365836d167d 0x323449086170d5a))))))) (q (q (q (q (q (q (w 0x20043ea8a290602 0x3e7c7d24b3f9c16 0x2ec407f8b3f09ea 0x14ca59fce0b0f4a) (w 0x73c7434fa58a96 0x21ac749882a9f63 0x1d5c72f8b770506 0x3fc5d88b3f1c16)) (q (w 0x3cbe1418f2e967f 0x9ac32684470b81 0x1b7471b85e1038a 0x30e60f38c388b83) (w 0x97c1a581391c61 0x68c6ca82cf115e 0x84c22382689c63 0x16f471b85c116fe))) (q (q (w 0x38c42e0c9270bba 0xb43558bd11996 0x249c2ee85bf0b7a 0x333c2e08c489c63) (w 0x170649386a505b2 0x6dc43e868d089d 0x287426881a315ae 0x38c42e08ec11996)) (q (w 0x17742df891d01fe 0x1aec59f8923124e 0x2ec40a645c181fe 0xd2a48ec8cd0d1b) (w 0x21ac1a682990256 0x1d0c5bb837705d6 0x28a434e87fb0ec2 0x1a4c4668bb101fe)))) (q (q (q (w 0x99c0d582690052 0x16f42238bcc8257 0x9a409585c70c9a 0x2ec40a68b3f1246) (w 0x382c4d4412b919a 0x171c0a6c6931452 0x84c48e87fb915e 0x17046d28c8d0256)) (q (w 0x4ae59f892301fe 0x3fc10d82130ff5 0x22ba2e0cb3f1246 0x38d45b7819d0d76) (w 0x2cfc49180ff0b82 0x170609588cd0d1a 0x19743e382e51a35 0x26843f1830517f2))) (q (q (w 0x20544098e5f1cb2 0x223448d89210b0e 0x9bc35d891f1762 0x38d435d8d5c8d1b) (w 0x1fee59f892301fe 0x65436f83f513e1 0x6c430e82a304d6 0x17fc32e80230356)) (q (w 0x1f8c2d782bd0b62 0x171c36e89a10f9a 0x161c5e388151026 0x84c49088af1aba) (w 0x1a343fd81fd0436 0x233447b888d1236 0x2cfc49180ff124a 0x1704493812b123e))))) (q (q (q (q (w 0x192c22a89908363 0x1f342ff86150d82 0x86c4908587102a 0x2ec407f87fb03fa) (w 0x249c48f8b3f1246 0x1242ff45c18cee 0x1f3418286c30bfa 0x161c40a8e5f1cb2)) (q (w 0x170413786bb1242 0x4ac48f81b10cfe 0xcbc4668bb11236 0x3734127892501fe) (w 0xc24728404981fe 0x6c65fc8c728257 0x3e7442683071c92 0x246c2ab855b10d6))) (q (q (w 0x9cc46688f7111a 0x382c3ab8fa9116a 0x11545d889931322 0x36940a645c18092) (w 0x3bbc52b8926829b 0x2cfc46685c7029a 0x20544d088b5124a 0x9bc7d040498092)) (q (w 0x323449080490c9a 0x2cfc49188cd1762 0xfc45a340498b82 0x3fc35b8048829b) (w 0xda41b388208093 0x17061f8853481ff 0x233c46588d7091e 0x1b7677b86ce8d1b)))) (q (q (q (w 0xb323fdc1651cb1 0x9e612d825d04f2 0xb3627b84fb0edd 0x22363ab87f11709) (w 0x116622f84590edd 0x3e9222fc55b1321 0xd4c5d448b58232 0xa0c72c48cd8232)) (q (w 0x5ac1a98e58923b 0xe8c6eb89889353 0x28a6080815c93e3 0x2eb236ec3550db9) (w 0x2e042704a578cee 0x14c66258530967f 0x36cc77182d505f1 0xbe25a3c1c11282))) (q (q (w 0x1d841bb8301067e 0xda4553834d1cba 0xbcc31c4b47968e 0x2d1c0e582130696) (w 0xd2c13281628c73 0x7044a086391b66 0x18e60e58c95168e 0x2644624b4785fa)) (q (w 0x25045a382ab0c72 0xbfc52382b30f1a 0x20c14b46398c72 0x21ca041cd4f04da) (w 0x3e8c30148c58aa2 0x2e0618488f2968f 0xcf25c2c207168d 0xa34688433d8542)))))) (q (q (q (q (q (w 0x2c8402b8d26991b 0xc746d18163013e 0x33126d2c19f013e 0x27c00288031a16) (w 0x375e7948224998b 0x9ac322844f0c22 0x342e662809f1a16 0x34143088d691bad)) (q (w 0x361a6ebc09f089e 0x35a458a84530a7e 0x375c23a864504d6 0x331604f8cc51a16) (w 0x9b46938d691a09 0x27c2ee8da5198a 0x23fa662c1a3033e 0x342e1bf83830bfa))) (q (q (w 0x29a21f3c3e70bd9 0x383c41c4a698c4a 0x1b2c26186849a4f 0x382c40083550dba) (w 0x9a40f589bc9b0f 0xa2440f421b8436 0x375e23188a29b4b 0x264a1a2c34504d9)) (q (w 0x1c644834e3182e6 0x242448a8911121e 0x3b8e27f881a9c6f 0x3dca7cec2771639) (w 0x19f44974f738746 0x9d4530467d9266 0x197c247867c9f43 0x19f66e589088cbf)))) (q (q (q (w 0xea435684cb0965 0x29dc1918d608967 0x3cd42318d3a9ac3 0x38cc28d83289b97) (w 0x68c551868717f6 0x119c21f4329833a 0x3e8e1e88eb09547 0x58265fc31d197d)) (q (w 0x2cac17e4fa5813e 0x278e00289e29f53 0x2c866c480bd1641 0x70641081c10f4d) (w 0x108e229842308a1 0x1fae5eb89b90fd5 0x26e60ea8f2b1635 0x2f5a58dc09108a1))) (q (q (w 0x12b42794d898b72 0x13f42be4fb38772 0x3ede2f4864c9f6b 0x3ee60e3832105f9) (w 0x3bd26aac5a51aa9 0x4e42fa4fbb84ee 0x140e00385028beb 0x3522627c123189d)) (q (w 0x85476d4d49800e 0x2cce5708b329db7 0x2d3a02ac055177d 0x6141074b4f800e) (w 0x3ef606f84ec841f 0x361261cc59b1871 0xe0425c4d85813e 0x4761c0811c8973))))) (q (q (q (w 0x388217dc2fb1715 0x1a4c0604e2186da 0x64e0d181928183 0x5b20abc1571e59) (w 0xee417d416d8d26 0xf9634983e485f7 0x2d645bf83291101 0x220651b80148653)) (q (w 0x9c461c4fbf84de 0x3f0e23b8d189f83 0x113a3f9c30d0fe5 0x13aa370c96b0dc2) (w 0xd646a244eb8cce 0x10fc7a6891886b3 0xf746c4456d8ada 0x199e03b883687bb))) (q (q (w 0x1eaa1f3c3e70d55 0x2c9a3d5c4630c2e 0x117c79e496b8cd2 0x3ccc5b54b279326) (w 0x197c52e4d459326 0x3c4a32fc49b0fc2 0x29762c0857f09fe 0x3626423831711e5)) (w 0x2e960e981eb1749 0x3aee2f08ebb0b7d 0x7d667b81f51a21 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,1425454),(15,10847144907794660253719),(24,24846642993039092099235815724867576661325478240270),(27,8892123369431062618246),(33,827043686533867342118183862342),(36,14362787926),(42,8486466158589753491595),(47,4464630028177397710880),(48,1117024664419754118),(56,454635022720153215127120197213664087130129),(65,72542006312016154497171595),(83,1085495067505270953),(96,126456119214201),(100,7159938205905548295119050396401693),(104,52174511276858908223245567086349860904),(106,916177787583101432530488442964),(113,212523165492200682788326650029407069528578917757329434),(114,66496823744058005826723980),(115,7969822201690033643656),(117,1040455772629557383),(118,66497856869815823421874316),(122,1117019163707261062),(126,10201727009),(127,68915745429563624255717533),(128,819741454247182390),(141,122407096840672632358789126),(142,2332724718724998253256490438705158),(149,66524480462880),(151,30226576909058900492615714),(153,66527433523256),(160,1094496220117393614),(161,1121523865060548665),(162,1414162722278776874),(163,3394556734618204373009),(165,9187564044322335940742),(166,486447589735653418),(168,8117414157133615824923),(171,968376736571383963),(172,87971266175111),(180,8855364982675931365464),(182,1080990366688133241),(190,96217737674904),(192,80273610948643),(197,91819019944070),(198,94018043199622),(199,98416089710726),(200,124804368777350),(201,9187568552323835166893),(202,14905419600110310195234),(203,92918531571846),(204,95117554827398),(205,99515601338502),(212,194621209362531),(215,1116995522328051832),(216,123624471422193758974001177),(219,9187564043773251289260),(221,1044962121035997319),(222,113812004118673),(223,411078048925822023393198867443441444667426),(224,579424854020289055635369484460),(233,819750800968704134),(234,1035923583082487942),(235,1035927981128999046),(236,1035927981531652230),(240,846853145309220565352855535686),(241,114363102445713),(246,1053944579802652841),(247,109962371203209),(250,1040455770481967273),(262,10994520702001000833034),(263,262473513392659557448776220682),(264,10994736881380184383498),(269,1058448728514699406),(271,8892357580805170086086),(272,1053944579064430763),(273,1053937981860438154),(274,1053944578930204810),(278,117112015798416),(281,3959816221),(284,15369437304),(292,1085496168627544240),(293,71636972226331059042861204),(294,8707655931444491026493),(316,747788327911460538984306098190),(322,2271877479334687806636249575604240),(325,824254950418817166),(329,8892168412026620747834),(338,11289668611578937106450),(339,14362820694),(340,2312442300355490579888528234397714),(342,100617461899411),(348,56826413423925238221193362),(349,1089973376486105234),(355,136351656902713),(358,15052993573043837698114),(381,601711403165244852735802007718),(403,9187505471138766872729),(404,616567590700045578468744102033),(414,517946396431958042),(418,842271548354379918),(427,1049465171377447046),(428,1711431637256331309),(451,14794739153262386675778),(454,136905439715529),(457,15369740506),(460,931039717331005828323848421448),(466,846849518089030855946956030024),(468,1089990971155439762),(469,14020043469356679004211),(470,156547503123609431374476603121202731696160),(471,15089945614031377539106),(473,69823878784447326914224270),(491,1504253408134668358),(493,1117010919316668568),(494,131957033328807),(496,4464639043075850993704),(498,8929305122037949988920),(499,75264635363109005356892328),(500,1049431081818857606),(503,13208413748962376736809),(507,12175256455500821782538),(508,262473514573395310948597170186),(509,1630361895557636173),(512,4169432583403485921312),(514,1058466322915647630),(518,132505044328583),(526,247614002861602096447494873094),(529,113813212414094),(530,995415378242396298),(533,9187573055923462799541),(541,12322906976431257542726),(542,1504246261309063182),(543,1504246261309030414),(544,1504245711217672206),(548,1121528813870399654),(549,8929160991461878939726),(556,123314603015258981840576578),(557,96768432914478),(559,5368971293),(569,2271877489007275099306782794203152),(571,1026937277300465809),(572,1121528814205788361),(573,133603012305043),(575,11878752288),(576,1085494517279613073),(578,8855432564711244300430),(580,9187573052624927908041),(584,136354006221005),(587,12470404365078758055954),(588,282280555275775397087943393307),(589,63779392602162),(600,8043753310219270668434),(601,9187568539678109270162),(603,34155844162791870029905949),(604,2028471242300489109506482273075206),(608,122105972384090723415695394),(610,26391433527334),(614,8117553797862142460053),(618,75264561580636860640370904),(620,13355924648406880313355),(622,1261583),(624,1540279456911474758),(625,1540279456911474710),(626,1540279456911376406),(627,1540278906820018198),(629,9039999095636198351046),(636,122408203798455938494070850),(640,792726998207307791),(641,1035930730914758803),(647,2434136767347830231678982132613144),(651,1026940026482163865),(654,819750800968704143),(657,9150666051479267893455),(660,13892796561),(662,1558296054712647754),(663,27808651527897041032445978),(664,12766119794730196492314),(665,1558296054712582170),(666,1558295504352788506),(667,2176931999320914526222),(668,1121523315305160857),(689,463901001343385614),(690,1585329197147226129),(691,7785373756),(692,106394622638975222121422880),(693,1585333595462557769),(694,827014676889565655717609332750),(695,57491443542417847953778846112267059206),(696,34760565381070958293868591),(698,10335953035),(701,193520221225040),(702,193520221224992),(703,193520221159456),(704,193519952724000),(705,5050899416769298818574337200218316),(708,194620672491619),(709,194621209395299),(710,16242262243),(712,15705358563),(713,100617259786279),(714,1121528812863414441),(736,12765628834200420999194),(737,14698537099),(738,1040455772025577647),(743,8486430074260350001227),(745,1121523315976560841),(747,13282160193960348811304),(748,13282196222757367775272),(749,13282196226605859799080),(751,62126433886240),(757,1117024664621465800),(758,1080992019110232232),(759,1117020816129196200),(760,9150666051479267508390),(762,102814740168732),(780,297140974714950986839901093940),(785,277331515939561726010775109666),(789,131957302050988),(790,130307833176236),(791,131957301805228),(796,1080966727188471920),(815,8458364038432407622417266235858994),(818,9187577558973267247304),(819,8855085735304879267855),(820,134704335896755),(821,10738704523),(823,52174511276858908223245561588657487897),(824,932341339932147846),(828,886437913989574825051809439842),(829,20106946762928426961919654196513439778),(830,6937153602761000305435512970862614),(834,13724918087124272185396),(838,7018293144695921571928420030791706),(839,134706416484532),(840,74962366951659658565574834),(842,69520097640890996618215539),(872,102814740168737),(873,14351864145614343323654),(874,8486466158039661658246),(875,14499438098204019736582),(876,163425615864559321056148537350),(877,14315123789751604543522),(878,7248511035),(879,14942159955973048975366),(880,8744783628215493673102),(881,15089887040847405711394),(882,3449143),(883,4169446089802912104465),(884,11621863147636018077725),(885,3547451),(886,100616052646033),(887,6789226075725338370219),(888,1053962174002225353),(890,3350799),(891,74962293200719307437859016),(892,3514641),(893,1040449725382910154),(894,136351992184938),(895,3186971),(896,10470162465),(898,3318043),(899,3350811),(901,3514653),(902,409871550515642400),(903,14499591230488700059682),(904,75264524655624065786445995),(905,14794739135668052885538),(906,9187564032779745624237),(907,3187043),(908,111829881547431942942285874),(909,10884029392041627942946),(910,511804786775564539325184919369362681987138),(911,1441184319505956881),(912,2150183023526277184971203076702218),(915,3350827),(916,12618090910408166268950),(917,12322888959833724805134),(918,13577312602188029493265),(919,1080983771161509969),(920,106393515748760205524664399),(921,3547439),(922,118761685901447),(923,1396182408629731366),(924,14315123807345938333762),(926,981897978128842833),(927,3383607),(928,9187564043217320509472),(929,3547447),(930,614054529363309102598229131288),(931,3350841),(932,3383611),(933,113259361976353),(934,15791237118816493502490),(935,1035946125889749135),(937,1711434386572542012),(938,80273610948675),(941,3088705),(942,193519952330781),(944,3547457),(945,3187015),(946,2028448957264014187361744988487686),(947,14647165200672710262850),(948,3318099),(949,14942313105852063088706),(950,80273610948709),(951,15052993570294320398402),(952,1035908187906162790),(953,1163297),(954,136903627759817),(955,1089951383434608754),(956,3959816224),(957,13318999609771288756258),(959,1508768004556062768),(960,481935193277063182),(961,3514703),(963,9150639005139001606187),(964,3187027),(966,1080944184179867760),(968,544997683224838176),(970,34760011924706101771370518),(971,3514711),(972,1085492868750647441),(973,2842945),(974,3416411),(975,3514715),(977,702641815480746012),(979,8633913992795529773222),(980,72846451628415734097707150),(981,4169446089253156290589),(982,1116972981198831736),(984,1053922586415644778),(987,1657386792527921199),(988,481918149437308975),(989,3449191),(990,63140763971218915807341201539184787522),(991,3959832618),(992,163425616307353245215308726278),(996,1089970077414260850),(997,3416427),(998,3481963),(999,1085494518957662409),(1000,75264561576132708304052391),(1001,8633796888758381060202),(1003,13355951674954057736271),(1004,13651108582383788974135),(1005,1657386792527921231),(1006,837768498281513018),(1007,11745362055),(1008,3416435),(1009,3449203),(1013,4868357731243201936440578415059082),(1015,9150548933140145455136),(1017,36574286102347181071794201),(1018,129206576603275),(1019,9187564043226314367183),(1020,87971467518094),(1021,10805018672),(1022,1414180314733232157),(1023,115461204156505),(1025,114363102224523),(1026,13892796555),(1028,104580127104908851625443387),(1030,1080965627274166416),(1031,12618090910408166268998),(1032,127008761110697),(1033,420),(1034,424),(1035,4243215057748501389391),(1036,14563377184),(1039,1026919683100868776),(1040,8412526042313250930856),(1056,684627416971264024),(1057,544997684231733304),(1071,1441184320109936669),(1072,792729753094414482),(1085,27808651491857247890653210),(1086,1085496168627699915),(1088,113811266027566),(1090,837749804301860922),(1091,1585329197416046624),(1093,927821796849270862),(1094,124528251687765581851000857),(1095,96218006110347),(1097,981864992377716826),(1099,2454431560583041301546289728946210),(1101,8486470661088258408595),(1103,116010826260627),(1105,62129588273200),(1107,133606837706953),(1109,12349530151),(1111,1085496168627437740),(1113,72846340947973834312122568),(1114,1558295503815794717),(1115,73148498570861901555843206),(1116,12550561934),(1117,842269348727054478),(1118,70729798237272470224715911),(1119,1085463729074913426),(1120,968389381021966478),(1122,1053928081825964123),(1126,50031738830877),(1137,963872582959571002),(1166,62126433763345),(1180,120408805433478),(1199,95667176218673),(1200,1504246261309063238),(1201,12322934004626561294410),(1202,1080952430986657816),(1203,1080949132585992285),(1204,125359158403281),(1205,616566683599748890344946032807),(1206,12765628834750780792858),(1207,11437499272096421175334),(1208,1117019161626460249),(1209,11807006180546168946720),(1210,133605160050835),(1211,1117024659184681049),(1212,1058459725644046478),(1213,8523413684433464967302),(1214,194075681030176),(1215,3449209),(1216,73450914556265487358607560),(1217,3383599),(1218,1085494518957400233),(1219,130872714015405558066536474),(1220,428),(1221,32439351377949),(1222,8523413693231168536710),(1223,114860719424482289627127837),(1224,6174670880),(1225,5906235424),(1226,2089335797133173826439968242941962),(1227,1067467474789310606),(1228,702641815480746017),(1229,12550668435),(1230,594245071879327059109264850984),(1231,66528238829624),(1232,3481959),(1233,517972787932479526),(1234,986406527102468231),(1235,12483526717),(1236,32438814482449),(1237,12282380345),(1238,1121528813870399686),(1239,1040456872678252686),(1240,8412692696942356586638),(1241,100616455323795),(1242,62129588469840),(1243,544997684231667760),(1244,8486439136440018600103),(1245,111526358554691710335696904),(1246,1058448728514674830),(1247,11142297321521979711530),(1248,1085463728604979342),(1249,1441214006924009504),(1250,1080983767806247005),(1251,30790016974870),(1252,1080949679992578107),(1253,1585329197147168785),(1254,1094503917571063974),(1255,11142315338119512449038),(1256,8486488679886492393677),(1257,12987489730268840796240),(1258,4464621021529240895520),(1259,15200662114419358433312),(1260,125908511481958),(1261,10738581531),(1262,175925820325936),(1263,127008023109721),(1264,132506722082992),(1265,1035945575932190859),(1266,14430118089),(1267,72846267160992591470190726),(1268,788210208669253766),(1269,1044962122311065775),(1270,1121523864993988761),(1271,3121505),(1272,463919145969901590),(1273,113811198836890),(1274,963850593868234838),(1275,819733752497750062),(1276,10738704531),(1277,3514721),(1278,2892097),(1279,1711427238203187229),(1280,3481935),(1281,707150362641645626),(1282,3383643),(1283,7969714102104837218440),(1284,3416379),(1285,486438792501616669),(1286,837755852756664378),(1287,981863339888590894),(1288,8043438020307035308110),(1289,3481903),(1290,10268844167),(1291,6862977020473640075402),(1292,11745312903),(1293,131955220938833),(1294,134706416525492),(1295,4243016880121228558358),(1296,3449175),(1297,819735405792378934),(1298,12415631392),(1299,463901001410535438),(1300,819743103648841782),(1301,127005875388591),(1302,1117010367546597430),(1303,3416445),(1304,1121530462063755417),(1305,136901480038553),(1306,113810192179339),(1307,113811266068650),(1308,532377693099126095157325324426),(1309,414379548256632864),(1310,1116978479696125980),(1311,120411020517523),(1312,100615112966278),(1313,102814740168794),(1314,11745312907),(1315,12550791307),(1316,13892968602),(1317,1117012564556595289),(1318,2213825487468333629454),(1319,14698152083),(1320,9150283194377475915866),(1321,119857237147681),(1322,3394556734617197617166),(1323,66528171884636),(1324,1085494517078286505),(1325,1040432130981970062),(1326,12987489696179013943328),(1327,1085468127255675049),(1328,3221487645),(1329,409875948562153504),(1330,128653330300989),(1331,1089990971021189255),(1332,616566986015747811328042590413),(1333,102816149790859),(1334,70726329902555008782991400),(1335,1441218403963764753),(1336,118761685950611),(1337,118211795427475),(1338,74962293200719305290121384),(1339,16711983288),(1340,102816686727315),(1341,11437526291494759424041),(1342,8855414550312466382990),(1343,3481969),(1344,13208332681419164295238),(1345,131957301846188),(1346,131955691233424),(1347,127007553347719),(1348,4462655056206179551408873255616652),(1349,1441182670238515217),(1350,8634058125027579388042),(1351,8634058125027579117706),(1352,10537353369),(1353,833263249520951440),(1354,118211795869831),(1355,981886983817895994),(1356,522468138336845856),(1357,128653061865505),(1358,8486484158686758821927),(1359,1441214007192518703),(1360,1121529363692978356),(1361,12322933991431280402446),(1362,130307833036972),(1363,131951865233441),(1364,119856968712225),(1365,96218677321870),(1366,2028404386284037923462673126735878),(1367,29922832695026112912244742),(1368,2170465435547780508135207559380998),(1369,837748151007264784),(1370,8966153565948462915718),(1371,3088755),(1372,96217066496016),(1373,11142315338119445266446),(1374,981870490338172944),(1375,100616454479923),(1376,100617260753031),(1377,1666398390298755122),(1378,100615113023631),(1379,73148498426729119146459279),(1380,136349642858551),(1381,262473514573408822846990909467),(1382,837769590141820953),(1383,13355925639),(1384,36574175471422334178689049),(1385,7600842269375557877894),(1386,14631010397),(1387,1085492868750647503),(1388,1117005966950203473),(1389,1117025762320228430),(1390,11745304721),(1391,13208332681418425950255),(1392,16175112400),(1393,13892845703),(1394,1026919682631073959),(1395,1441218404903419936),(1396,911198831170329092485899042863),(1397,11585073225236054728730),(1398,118210789073042),(1399,8486321992267675230262),(1400,12415623200),(1401,2028466291749516073564784185065478),(1402,1040457423172321486),(1403,1040445325188653191),(1404,113809990828177),(1405,1049465170840576134),(1406,1040455770549117063),(1407,127558852501670),(1408,127008760782983),(1409,127005942538415),(1410,1089987120784138406),(1411,1062978720112394410),(1412,1040445326933483655),(1413,129204361674891),(1414,131953073455153),(1415,131951059410991),(1416,1711429987989159996),(1417,12349530163),(1418,13892796551),(1419,1693419988063158328),(1420,1035946125889749126),(1421,936862535235526801),(1422,1657386792460615728),(1423,1040449725315760270),(1424,7637740264971633303691),(1425,118211594215559),(1426,1026942225505468620),(1427,963856092365455392),(1428,114363102478511),(1429,936862535503896711),(1430,14430126281),(1431,14698045582),(1432,1080963428250878096),(1433,9150670557827942711496),(1434,118211594543239),(1435,75264561576132708304085172),(1436,136351858401432),(1437,13892845713),(1438,8080610766820489085070),(1439,465522895143708307142464802077541291606022),(1440,136903694032953),(1441,1080977170736316504),(1442,190221619118106),(1443,58830449360938),(1444,113813011087535),(1445,1035928531555958918),(1446,1116971880478548015),(1447,1035928531287408787),(1448,1121529363693240532),(1449,10537279627),(1450,133603213631654),(1451,13577348635934797389871),(1452,1121528814205984944),(1453,8855144300796162654320),(1454,96768768688143),(1455,8043717278673002873019),(1456,133605361385687),(1457,136905573990569),(1458,133056142303399),(1459,101167352160403),(1460,66528171720760),(1461,6174736416),(1462,50583642456090),(1463,8597218666330316988586),(1464,6107578442),(1465,2028466290842674116885172300431366),(1466,127007620407462),(1467,175925618802717),(1468,1080947478889095201),(1469,1630365194696540234),(1470,1040455773166624934),(1471,1121528813870252208),(1472,1116994966062047287),(1473,132505110650929),(1474,481939041164943407),(1475,8486322008206566809616),(1476,238056683044896),(1477,127008023134415),(1478,1026938926232289433),(1479,416),(1480,3357703783266283421725),(1481,3246987288378746650656),(1482,10268844174),(1483,13892788369),(1484,1657386792527913033),(1485,120407261945998),(1486,84672664182926),(1487,203417369329699),(1488,6107627552),(1489,1585333594590093344),(1490,72846414748439485005226118),(1491,5905842205),(1492,32989308600346),(1493,66528171753532),(1494,7785513052),(1495,4464630030376152334365),(1496,14362001441),(1497,1261601),(1498,10335928353),(1499,9187523502574336966688),(1500,114363102478471),(1501,1657386792527724561),(1502,11476779147),(1503,8486466158589753508040),(1504,1657386792527716399),(1505,100617193595046),(1506,1121523315976634537),(1507,517972787932512298),(1508,1121523315976364201),(1509,13208386729564038815782),(1510,8560329705974331482318),(1511,1040455772629491847),(1512,1121530463808970968),(1513,119856431841313),(1514,1414162721406165018),(1515,1080992019110232231),(1516,487304290122605574901487157182466651111458),(1517,7302553858654636807934968194465862),(1518,9187564043225576104141),(1519,4464630028177397514265),(1520,1121530461929537689),(1521,73752592536779443454320793),(1522,8634058125577939419334),(1523,1026938926433157255),(1524,1121528814205984976),(1525,136904567079064),(1526,102814606057617),(1527,1085463728873414795),(1528,12323397936965327913039),(1529,1504245711217238030),(1530,1085496168627699916),(1531,8928908745346887942176),(1532,1842027227269890082),(1533,9187573055923462799573),(1534,16617114724944771795730637837180223498),(1535,175933739204640),(1536,96768768688273),(1537,1058460275534569670),(1538,66524144861216),(1539,32040297801453765893636102),(1540,599232500292505204447992463560),(1541,75264524655621865488376012),(1542,981886983818403975),(1543,145657470096019569166547312004427082432546),(1544,1040428282691068039),(1545,12281389107),(1546,1085481323206942862),(1547,96768768483371),(1548,12322888955985366491143),(1549,12322888959833657188366),(1550,75264524642109967430238414),(1551,101167352111273),(1552,128652524994593),(1553,14698152093),(1554,1085468127255666827),(1555,12550643865),(1556,270363),(1557,127008090284239),(1558,14020043460559512240179),(1559,1540278906819895321),(1560,1121528813870080169),(1561,1666466560019808338),(1562,2434166482744992868098160277864488),(1563,63140682836628136580608174587552268354),(1564,277330306866150144393750085666),(1565,10738606215),(1566,1058470170803388525),(1567,1310735),(1568,279807395206457740615961870370),(1569,1080992019110355112),(1570,175929981050912),(1571,1711543786435682336),(1572,75264524642109967228846280),(1573,14497275987),(1574,14020647011079904788537),(1575,10537296017),(1576,1121523314097250473),(1577,4169432579003828797472),(1578,118211594018951),(1579,14315123789751940145186),(1580,481935743771099215),(1581,2069053393575331976329668780900358),(1582,409875948562153501),(1583,1040455773166362759),(1584,62128581705807),(1585,13355929156955920621615),(1586,127008090284167),(1587,132502963167313),(1588,1441184319908610073),(1589,14905419600110645796898),(1590,6107627545),(1591,1058459725644292241),(1592,1310747),(1593,175925887434777),(1594,175929981108249),(1595,8296332496021207130562548075782162),(1596,101167351947411),(1597,75264524655623515695136942),(1598,1711431637659377756),(1599,118761684885575),(1600,842269349062525062),(1601,1121523315976298665),(1602,1657386792460812367),(1603,132505110683753),(1604,8486479672687237652682),(1605,9150404814659709632569),(1606,1085494515534741673),(1607,11585037196439035723823),(1608,66526561099808),(1609,1116992773615460380),(1610,1080966725309087856),(1611,69520134529876093897367686),(1612,1666398390298886226),(1613,41377110008946352954966460263096967310),(1614,819733752699076654),(1615,13651135613328006242354),(1616,1026942225773822109),(1617,454634856505781752285016908601761049657410),(1618,8855473083357954695207),(1619,1247046469598402444110914919839952431605977935049799202810015844524104),(1620,14698127393),(1621,8560329705972183711912),(1622,10738679823),(1623,1089973376687325330),(1624,1089998115900416135),(1625,136904701567177),(1626,14020646993487718981692),(1627,136905572950073),(1628,981884780230918176),(1629,128653330300961),(1630,136905574121529),(1631,136905506611381),(1632,1121521666105204940),(1633,1080980472493310064),(1634,9187564044324550647983),(1635,193519885656144),(1636,1085463729074946190),(1637,8560329705974532849870),(1638,1121521666105114777),(1639,1121529364297220297),(1640,175925820325920),(1641,175925820260384),(1642,12685074613),(1643,1062963870932803631),(1644,247606446115881703097323814922),(1645,63779392733266),(1646,114856808354507317928738876),(1647,102816619479187),(1648,1612416766616059942),(1649,932356186829086859),(1650,134706416484541),(1651,8486322025257252274310),(1652,896312544523829383),(1653,1121528814205796521),(1654,797232803033186448),(1655,1085495067303846033),(1656,9187564043217320501280),(1657,1085496168560664777),(1658,8633913992245169733770),(1660,1121530462130856089),(1661,113810192154769),(1662,4746653366473757432139193024839814),(1663,1044962122311327951),(1664,1085496716772638891),(1665,3691380761),(1666,114363102445743),(1667,1121515068766748853),(1668,842273196279382070),(1669,199027308986435),(1670,118761685377159),(1671,508965587066945553),(1673,777501306706093033125370069039),(1674,7933036814230610911367),(1675,1117024664621293736),(1676,968388282986668167),(1677,891425031574052344718489354278),(1678,1085481323207401670),(1679,1121523865061097589),(1680,1103514961828012178),(1681,16242204891),(1682,9150670557827942441133),(1683,8928872712697685598240),(1684,96218677100583),(1685,1950085030084952078),(1686,1026938926433427591),(1687,136354072559709),(1688,113263389532298),(1689,136353804386393),(1690,62129588420650),(1691,8855495627750747005067),(1692,69823804979453883109982342),(1693,963883580156223566),(1694,114363102257227),(1695,8633913992245169840270),(1696,120407731691654),(1697,9187564043223428407462),(1698,927827294809686048),(1699,1053959970750283865),(1700,1035948325248549011),(1701,3367548648892260790728930442054176270729756678),(1702,1089954680358510679),(1703,96768768655499),(1704,128104850071694),(1705,940939005888303287318314573850),(1706,130304208887976),(1707,576949579437753854169768378502),(1708,8634058125027780444298),(1709,409871550515642397),(1710,1121528814071316649),(1711,1040434330005201038),(1712,136904567341239),(1713,1080977172481056822),(1714,827016490278240978391219429393),(1715,8929061901823173083271),(1716,128106460790951),(1717,927827294809628700),(1718,8744810635517526139046),(1719,614091105900292554434501009580),(1720,108202698242195238399959087),(1721,1085496164869308521),(1722,297137347494716228791800496162),(1723,599232499111769452597506064552),(1724,16175112368),(1725,62126366777376),(1726,614091105974070521880817033383),(1727,11806461172968749006865),(1728,133602945056915),(1729,4746653365566915461945481910894726),(1730,579425459663930110099156189318),(1731,13724918085474601885748),(1732,1116994972370288697),(1733,101167351988371),(1734,50033148035101),(1735,12987489725865894608913),(1736,828762946549137542),(1737,828762948495360138),(1738,136904768463029),(1739,136904768413877),(1740,133602945179801),(1741,50032946708506),(1742,8412526041763293757582),(1743,1116991675178483832),(1744,8671005660219421343883),(1745,932346290217803914),(1746,72846193157825370428661928),(1747,13355924648408021327914),(1748,1058442681200779430),(1749,62871780364736984255660168),(1750,13651113095330339184727),(1751,9150675030637351862389),(1752,124806650757288),(1753,8412557571359201657000),(1754,188022327369750),(1755,134706416476340),(1756,106394622638973023098208288),(1757,1117012562409136157),(1758,1117012564825276509),(1759,1116992770998689846),(1760,544997681010171936),(1761,1085463728873414798),(1762,517946946456313882),(1763,133603213639863),(1764,68915671629080378624761991),(1765,8855401038960740999249),(1766,16242204859),(1767,8929264577001349898375),(1768,101167351849095),(1769,136903225057464),(1770,4464630030378300047392),(1771,62129588265008),(1772,810742502202212385),(1773,1053941280395296874),(1774,1026919682631098536),(1775,106394622693045905977901088),(1776,8486430115490425069607),(1777,75264524642109965081100456),(1778,8486484121854260568154),(1779,96768767647783),(1780,8633913996085943459883),(1781,6862873409089941487648),(1782,8043483057952845250653),(1783,5756041755717075517473),(1784,70729023428980979902242951),(1785,810742502202146832),(1786,1035926881885814886),(1787,9150620988537844391975),(1788,1085495067438088337),(1789,1441214007192444960),(1790,11437247068317056942099),(1791,108211921663782136115421222),(1792,16711983320),(1793,916150591401302634678472015922),(1794,747786514375157185341655736334),(1795,132502896590993),(1796,188030850195478),(1797,413),(1798,1824012830908153922),(1799,30789479956497),(1800,62128313196576),(1801,14698127513),(1802,2434178864865948503441732438204450),(1803,747805852612901954708832616486),(1804,9187527987483609186358),(1805,1837523629790265410),(1806,109413756493959),(1807,96218006110353),(1808,4237277715955412646778460564567175162835099682),(1809,1914089222441812010),(1810,1585329197348552721),(1811,932341891634380939),(1812,8523413693231168536719),(1813,7674777880953391005831),(1814,932345739992227975),(1815,27808651491857247890653213),(1816,5906235417),(1817,1121530463808970936),(1818,8486322025807343861928),(1819,7505090787060779112545627602010162),(1820,500915584819723041118006952914951292125218),(1821,16617155297192223428673112734328700945),(1822,15053083660431359901748),(1823,579425459663898571157869510798),(1824,1657386792259280913),(1825,9187568552323835429075),(1826,549957784193497929607120731413282958934050),(1827,1117010365533257760),(1828,15052993573043099418649),(1829,2292159898610926742703633380810786),(1830,120407060521102),(1831,321),(1832,4026990624),(1833,3959881760),(1834,127005942538286),(1835,1558295504352665629),(1836,4026925088),(1837,11878760480),(1838,432),(1839,3758489632),(1840,11878727712),(1841,11806956639300933353504),(1842,32989308665882),(1843,133055604736058),(1844,11843327642267988451354),(1845,133048558108730),(1846,1855545174051389472),(1847,9187564045425673085073),(1848,11142099159290017587238),(1849,1053939631262097546),(1850,108807751488355204078362664),(1851,1441182120080048145),(1852,932341341543014539),(1853,66497856824778177679360139),(1854,208914994651196),(1855,133053457252442),(1856,113260167282749),(1857,108202661326189092844003375),(1858,1121528813870096557),(1859,932341341542989959),(1860,1035907085978181711),(1861,1585317101915709472),(1862,235851150393376),(1863,15975704552955713945614),(1864,1121528813870252205),(1865,12550643857),(1866,1121528812259319953),(1867,1058442131310518414),(1868,842269349196734606),(1869,981863889644429391),(1870,1121530462130839705),(1871,8892357563211104788625),(1872,12618550336945597931607),(1873,777497074875149279111913291823),(1874,9187564045425672847533),(1875,1116992772810154000),(1876,96723215973965194959642656),(1877,1558304301049831450),(1878,119856431865872),(1879,995410430440046736),(1880,297137347494716231541116469282),(1881,15089981642829000548386),(1882,127005942538409),(1883,9187559539076192723097),(1884,206716307021912),(1885,1085497268072366249),(1886,12282282041),(1887,8928944793936727162994),(1888,1121528813870317752),(1889,16241279009),(1890,2434178864865653283477311055216692),(1891,71946493676244855658828510660783128590),(1892,1089951383904444530),(1893,353),(1894,1950091627960090650),(1895,66526628208720),(1896,1121529912375025817),(1897,1693419987324821559),(1898,13208332681419566997542),(1899,1080992567254687822),(1900,1117005969499996217),(1901,132502896615563),(1902,66498779238544706291048588),(1903,616566986015761329823170355353),(1904,133053457252458),(1905,684626314170916880),(1906,113260167282721),(1907,111829881506892948957519927),(1908,4026990640),(1909,128657491050589),(1910,1026919682966642856),(1911,108203104088588605979025455),(1912,931005871798913197877985361976),(1913,9150639005135377129515),(1914,8855491099955487432747),(1915,381),(1916,3959767066),(1917,131951596797985),(1918,981883686357368922),(1919,8855473044873370263623),(1920,1117005967486820430),(1921,1116994972370542650),(1922,846779546229489707),(1923,136349911810141),(1924,113260167405646),(1925,131951865233501),(1926,481917599077490714),(1927,1035911484024758359),(1928,1040456872678252683),(1930,4169360520860974448654),(1931,1441214006319906845),(1932,8486470663288825249975),(1933,8670811988390866698375),(1934,1117012018358452376),(1935,8117553796212875042955),(1936,1089984369185931345),(1937,66499000698579723998519450),(1938,136901480038569),(1939,571996610354788214841436921990),(1940,102816082608270),(1941,1035937327380496551),(1942,12349530272),(1943,202317723688977),(1944,70730204160208885702017159),(1946,1080981568514555993),(1947,517964540790104090),(1948,1080972771884908625),(1949,963872585039945786),(1951,1040432681274572938),(1952,1094475876803018909),(1953,120407261847691),(1954,127005942538375),(1955,1040432681274458250),(1956,12765664862997775466522),(1957,100616052555921),(1959,9150512881256066572303),(1960,86321931640974),(1961,1360182748199043086),(1962,1558330689396105298),(1963,842273747645841542),(1964,74962256293718160435437736),(1965,1080977721432080433),(1966,584378731421040985658298343599),(1967,8855274888140710928435),(1968,616566683452201953300887420982),(1969,9150548929847785488473),(1970,1117024663345430617),(1971,1117010367815032890),(1972,123616354638624696366809105),(1973,114363102257223),(1974,12765664863547799822362),(1975,13960339595),(1976,12322934004626561294350),(1977,103367400792108542871592982),(1978,1360149213027319846),(1979,96217066496033),(1980,12684034080),(1981,102264782405665),(1982,1089973376687325319),(1983,7600896270783738019869),(1984,62129386946608),(1985,927825094242844729),(1986,13208337187768711700553),(1987,347),(1988,371),(1989,63228495937586),(1990,517946396499173398),(1991,1932092074401251350),(1992,63779258589244),(1993,343),(1994,62126165450784),(1995,335),(1996,1085497266461343889),(1997,32988503212049),(1998,1657386792460615727),(1999,193520154116128),(2000,25840670973969),(2001,297137347494756763937762803746),(2002,13892968608),(2003,1585329197348937760),(2004,7674777890849063100551),(2005,1585329197415661585),(2006,2312442300355490579888528234397719),(2007,1585329197147611168),(2008,1040445325121503367),(2009,1094501717474140307),(2010,1585333595462623264),(2011,1121528812326486185),(2012,136901479964807),(2013,8855491099951259574315),(2014,118761685672083),(2015,113810862383150),(2016,277330306866150144393750110242),(2017,8412683688093565460615)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2523580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33de412870d1059 0x2f0a688c2171c69 0x2e0446341eb83d6 0x2364184895a9703) (w 0x245c708895a9787 0x3cce1848cd09e27 0x281a67bca1b19ed 0x3c045684a078a2e)) (q (w 0x243c489884b122e 0x3cf62a489089e03 0x36927a6c8971871 0x5e461d4da5851a) (w 0xebc189837a9f8b 0x143c3b5876f032a 0xfe620983f89f8f 0x244a0b8c1711325))) (q (q (w 0x25a44594eff9dfe 0x2de42bd44cf899e 0x118c47748b38afa 0x2de61468fb692d3) (w 0x328a675c62519d5 0x328e4b0841506fe 0x2e6a041c21d0105 0x2c3472c4fb782ee)) (q (w 0x160422e8e1a9f93 0x8a41074fcb8afa 0x8a619c8337008a 0x9b2071c3cf01c5) (w 0x3e4c3944fcd839e 0x3f4645585b29f9f 0xadc23d86a50ce5 0x3ecc2c8869112ea)))) (q (q (q (w 0x12b64ba82b7095a 0x133e2ee84cf09a9 0x16462e4877f0e55 0x1a4646b8ae712ad) (w 0x10f2352c9a11029 0xd4c434472b87e2 0x2b9e10389108eff 0x2ea27d9c2751351)) (q (w 0xc1c4274fd3840e 0xddc6fd8bc29fab 0x2eee2338bba9faf 0x24c44a987191299) (w 0x18f238cc92312b2 0x13d47cf4fd984ee 0x3f760ba883a9fb7 0x1cf255ac0071569))) (q (q (w 0x2dac4c98d6b0a96 0x21e40bc883a8e7b 0x3f8618b883c9fbf 0x33227f1c651199d) (w 0x39c436d4fe58426 0x39c6181830518ae 0x3f9e10280790ac5 0x17f26fec0f91bf9)) (q (w 0x16c2209c4130836 0x2dfa20dc1e903be 0x29a27f4cb59085a 0x26ec31f4a69871e) (w 0x13b21eac3d307aa 0x31ca4ddc49f0a26 0x27727f5c85d1592 0x1ee4262875705ca))))) (q (q (q (q (w 0x3fb61aa82071c16 0x5cc7f7c16f1079 0x23b42c388ea9fe3 0x2bbe57788d69fe7) (w 0x38fa7fac4fd1325 0x81c4df4e3f813e 0x3fe63c184409fef 0x204c2fd87bb1d05)) (q (w 0xe8c7cb84410ac6 0x1141d387649ff7 0xf2424a848d1b4e 0x161c4b684410826) (w 0x28041f8872b18b2 0x26243cf88150f9a 0x3ff60b78a3a8ecb 0xbf20fdc1fb07d1))) (q (q (w 0x102467143e98646 0x40062a48ece9fff 0x308a6becd7d04d5 0x11940b84c2382f2) (w 0x400e0b28ae282e3 0x3c6a802c4f5101d 0xaac1964f1b813a 0xbfc17e803303ee)) (q (w 0xd9443841f7805e 0x373e35b8dcea00f 0xe241da83e317c9 0x1aec20745ed8bda) (w 0xe241da8d1d2013 0x18a42074d1d800a 0x18a60028bb90c96 0x383c4fd8a5d1055)))) (q (q (q (w 0x52805c4551312 0x18a48058e2d9c5a 0xc7435d80091cc2 0x1af468e85ef0646) (w 0x400c0fc83010b46 0x1aec2f64d1d9b9e 0x373c0fc86bd1a3a 0xbf435d87ea8bdb)) (q (w 0x2d7a3f5c0051f72 0x17ac1c483b507c6 0x108c64d43b58fd6 0x1aec6e881cb005a) (w 0x36b448d43e385fa 0x167c2cc89291286 0x17bc0f882fc8bd7 0x373c1da83e31ab2))) (q (q (w 0x374435e85ed000a 0x327c41d41f18bda 0x3e8443543b5905a 0x298443643e39056) (w 0x1aec0f845ed9e92 0x2c3c8018e5e83e3 0x84c40647eb8602 0x2740e58e8704d6)) (q (w 0x2e3a3f5c7eb002a 0x3874547465f8cbe 0x1af4002809d1e36 0x49c1f1480d8fd6) (w 0x203400a8bb1162a 0x1154361863c87c7 0x177c2f683eb1f52 0x2c540938165022a)))))) (q (q (q (q (q (w 0x1fac1f1865f15c6 0x26243cf8b0d002a 0x1f8438c8e0b0faa 0x1af46e7880d171e) (w 0x3c5c43b43e38d6e 0xf8c7618b15024e 0x39743b080150e32 0x373c4068b8f0fc2)) (q (w 0x1fac58986bd0d6e 0x11544c943e38d76 0x2c52361d0030cbf 0x24d42a58879024e) (w 0x1154361899109fa 0x2b8a361c6bd2006 0x27ec361892713a6 0x1b0e22a86bd1312))) (q (q (w 0x2a8418083232015 0x1adc80186c31b2e 0x4022361c1f10d7a 0x1b0c5dc8647084e) (w 0x7c435e8005002a 0xd1417f41f187c6 0x7c60f8809d0396 0x391a1a2cb0d1cbd)) (q (w 0x19ea1f1c4552006 0x240445082310986 0x31d472f869f12b2 0x1d8418b86a115a2) (w 0x106470587f11cba 0x21e233dc99316d6 0x1fae2a586c39f8a 0x2dac0f8867b126a)))) (q (q (q (w 0x1dac260467b8d7a 0x177c5ab879108da 0x20fc42488590a8a 0x106433d884f10ba) (w 0x382c3ea899316d6 0x1af45c787e10bd6 0x1e42260cd332006 0x25444a68855062e)) (q (w 0x548018d330982 0x151423944c18d6e 0x264c5b5839f0832 0x1e5c8018d33101e) (w 0x2154424885b1312 0x10d4427884d10a2 0x18c435e81f10146 0x34cc705888c873f))) (q (q (w 0x2daa1cfc39f2006 0x34cc1cf89350fd6 0x7c41f184c12006 0x7c450a86b70d7a) (w 0x22c0e881f6873f 0x7de0f8839f077a 0x400c72f83011b25 0x9ac1378005000e)) (q (w 0x22c0fb839f8396 0xc6c17a41f783e2 0x18a217aceed1b66 0xc6e23e86bb1d3e) (w 0xbe46e482ab0fa2 0x7c435e8dc705fa 0x1aec38c43bd83ee 0x39743b082991386))))) (q (q (q (q (w 0x5415a8b8f0fc2 0x7c480186bd0636 0xef418e80090602 0x18a215ac1f71f72) (w 0x11f41488f990c4e 0xf8e0d582fe8637 0x161c37187c71a36 0x394438c89530582)) (q (w 0x17ac13988151342 0x25644a68b8f0fc2 0x1aec72f82771142 0x89c15a831b0d6e) (w 0xef4180831d0012 0x547dc86930d7a 0xad60f881f72006 0xad218dc6b71b99))) (q (q (w 0x35840fb42b59b9e 0x7c4045839f056a 0x285c6b0800883e3 0x2740e5800503e2) (w 0x7dc0f98d9283ef 0x72c1358005000e 0x1c6c941f7813a 0x7de00281f7063a)) (q (w 0x374c35684d70729 0x108c6b08ccd0222 0xa40fb83231372 0x9401681c703a2) (w 0x3f144e4402587d2 0x394472f827711de 0x38aa0e3c015068a 0x272c22a88250116)))) (q (q (q (w 0x23bc4238f3b1326 0x7c44c489fb004a 0xa641aa8338856b 0x1bac58a82f9022a) (w 0x71a15ac2b51cba 0x7c40fb82b50602 0xad62ee81ba838f 0x3ae07586b51a45)) (q (w 0x74463282fb14cd 0x216479a8e3085f7 0xad407582fb004a 0x3d141808c52873f) (w 0x9dc80181bb0b8e 0x3ac17d81f7002a 0x115454340eb856a 0xe7a075c0eb0377))) (q (q (w 0x359a075c0eb0376 0x14fc58a41bb800e 0x398431442b59772 0xc7419086b30012) (w 0xb470e8f7d0602 0x7c4570809b08a2 0x2f9a15ac2b52006 0xad657082b50136)) (q (w 0x400c2c0830112f9 0x13d46608a771af2 0xad423a84550e6a 0xe7e1aa8f9a85f7) (w 0xa9c79d84ff1036 0x54801899308fa 0xbec0f881f7004a 0x29f2012c2b508aa))))))) (q (q (q (q (q (q (w 0x1cd41dd80250136 0x330a15ac025038e 0x264c13b8455167a 0x299c27a85151cbe) (w 0x9439a83bb152a 0x940e382b50116 0xbee01281c68117 0xef63af84551d19)) (q (w 0x250420789c31a2a 0x9321c8c0050722 0x9361bd837704de 0x12a435983911f85) (w 0x1cd459a8a9509ea 0x94180808b05f6 0x25ac17c408b856a 0x940758b3505fa))) (q (q (w 0x387457640eb838e 0x22c075800703e2 0x2ec228408b804a 0x1cd41dd8a7d005e) (w 0x2740e5826b03ee 0x22c00a4025804a 0x22f2012d003004a 0x9dc200402f800a)) (q (w 0x1404b8c968117 0x84c14482668177 0x18d436e40eb8396 0x2cc20e3c7791322) (w 0x27544c941f7833e 0x1a5c2b342b584ee 0x17c217dce5116d6 0x210a0fcc5bf03f2)))) (q (q (q (w 0x27f47d7439189fa 0x3a3c72e44019386 0x12a604789ae88e7 0x130609281230f59) (w 0x20d229fc9fd19a1 0x13ac3e746298506 0x12245fa839507b2 0x33045fd8bd1072a)) (q (w 0xf662ee8d791fd2 0x12265728db10891 0x2df469c851d17cd 0x108e211839489d7) (w 0x29e2f480a70d61 0x108a28ecd7b0f19 0x32c2211c3b913b2 0x17144c6802b1e52))) (q (q (w 0xb3c77645c5839a 0x64404c8cf48cf7 0xbfc0f5867a8d2f 0x115464341eb9b26) (w 0x7ae12f81ea8cf7 0x19543e7c7ed1b0d 0x5142ff87bf075e 0x1bac40a87cd0c2e)) (q (w 0x1f461aa8f911cba 0x18ea3e7c3af0f9d 0x1efc3e886551d8a 0x1f3453f81450bfe) (w 0x130c72e86eb102a 0x1b7420c83551f22 0xf4460746558c2e 0x18ec18284190caa))))) (q (q (q (q (w 0x205453f89dd1146 0x3e442618e5d0ec2 0x195630b86dd06aa 0x138448b8523054d) (w 0x1e0c2fd865312c2 0x6427245fb8f2e 0xfdc24b86df087e 0x19845bd852b01a6)) (q (w 0xf4c2e589510bf6 0x2414454876f079a 0x26243cb8783128e 0x2e3c3f088150f9a) (w 0xd547c884c30c62 0x23cc10586170dba 0x35d21fbc78f0efa 0xfdc1c283fb0b0e))) (q (q (w 0x1b7440a87cd0c6e 0x23cc30b87cf075e 0xa04454827d032a 0x28dc48b4385928e) (w 0x16341c289b508b2 0x7f432882a115d6 0x1f441d787cf002a 0x22a432a826f04ee)) (q (w 0x39743758947120a 0x1b741aa8f910986 0xe1647989570c2e 0x33441fbcc291cc9) (w 0x1d841c283030536 0xe1647983551cba 0x28e44d183a3054d 0x26ac23d80df12ba)))) (q (q (q (w 0x25443d68e510602 0x6ac0e681cb0126 0x255c600826704d2 0x28dc48b88f30666) (w 0x11663c381fd04de 0x1b7c0108465087d 0x24144548303032a 0x79406588dd128e)) (q (w 0x14040d582eb05e2 0x9bc51b891704ce 0x280472e874311ba 0x1fec70f4497902a) (w 0x45441d8c1704de 0x14063c388f30666 0x1162295c1751cb1 0x140429584971766))) (q (q (w 0x80c3c3820b03fa 0xccc19a811512ae 0x25c3d6420b91e6 0x116609c87768667) (w 0x1d7224bcb531d7d 0x11640af450189fa 0x11664cd8ec9142a 0x3d32295ca4f0eed)) (q (w 0x8c426183d108ae 0x267c09989930596 0x22947288bf71cbe 0x143418b81731206) (w 0xdb4068423190b6 0x1d764a18cd10bf7 0x39743b0817319a5 0xd543378cd08f0f)))))) (q (q (q (q (q (w 0x81c3c3827104e6 0x1d844aa81731286 0x399c4618e5d0dd6 0xbaa337c6b910b6) (w 0x253c37181b50582 0x9c41398b7f0ede 0x1b9422a845704de 0x39444ae85070a16)) (q (w 0x2dac40989911a06 0x250c48188a50462 0x230c1838f9512b2 0x38f2118c85b02e6) (w 0x18545fc8bad06be 0x141c13782731f32 0x2fdc5b58d031ca2 0x3e544ac8943114a))) (q (q (w 0x24540b988c3060e 0x216c49985490462 0x31b449942318cde 0x8ac4558f748f0f) (w 0x284c3ab8e6d1f8e 0x20547058301061e 0x229413b8f950bbe 0x5cc46189431206)) (q (w 0x1e3e286850b0a0e 0x1f4676081d505f9 0x140c05f80850331 0x9bc478887700c6) (w 0x393c1bd8cd116ee 0xc0418e87c91d22 0x11f405380390fa2 0x1dd439a878f12b2)))) (q (q (q (w 0x3534286892512ba 0x216c0b9878709ea 0xe611888db0cde 0x5cc7cf8bf91c91) (w 0xc041bd8c7304e6 0x230c4a18903114a 0x1d5c4c489fb02e6 0x22ac12b40639c16)) (q (w 0x1dba042c8c30456 0x2dac4c9854508ba 0x26244fd8e8b1c92 0x9c40428e5884af) (w 0x21640a8a131186 0x2294371830f0361 0x250c12b8e0b0eae 0x3a2c03180851206))) (q (q (w 0x2454499898913f6 0x19bc11888db0072 0x397a01cc85b02e6 0xe4031c2730626) (w 0xe642d81731186 0x40c72484210159 0x262437c89911326 0x1dac2a98b6a815b)) (q (w 0x2b4235846f1c92 0x236c04286e3032a 0x383c6818301061e 0x5cc4a18903114a) (w 0x216c461883904ea 0x5cc69340858072 0x216c01c80850626 0x5ec24b40399186))))) (q (q (q (q (w 0x14aa042c039142a 0xe40bd8a151e86 0x40e7cd8838815b 0x21676188c3010a) (w 0xd944788c2710ed 0x39640d8c03906aa 0x6c404242319d86 0x230c0568102810b)) (q (w 0x38a056c1b11d86 0x2e9c22f8e510e16 0x464081c55b1312 0x20e40bd845911e2) (w 0x2b4499823104ea 0x22940d8808510ee 0x3b0c46189431206 0x1a6461a40398072))) (q (q (w 0x582042c1e907a6 0x49444740ad82f2 0x5dc3ef8ebf0363 0x97c45742318072) (w 0x108604f80388627 0xc041848b0311b5 0x23c41aa80391ca2 0x125e35c893288b3)) (q (w 0x1dda295c46308bd 0xb82098c12d0262 0x8c442d466f864a 0x118c26f843e8d33) (w 0x17745e647779c22 0xb3c51547879d22 0x1e3e0b78d8c859f 0x1f46229805b151d)))) (q (q (q (w 0x3b0c3f5c5491321 0x3e441648e508fdb 0x386c164c3af17f2 0x240c4c8899307a6) (w 0x1f5458e89b503ce 0x250c76189551c16 0x1fb449986b9114a 0x3b0c35d89728fdb)) (q (w 0x26442a484968ff7 0x177438844979d86 0x1bd41d1807e8e23 0x742788e1b124a) (w 0x171c2d983970796 0x250c48182410c92 0x9ac0d584f5049e 0x9a40fe8ef9007e))) (q (q (w 0xe435e88f100da 0x17ea03fc5491266 0x33443bc835903ca 0x16cc17183cb0c32) (w 0x37c42e382bd03ae 0x253c03f88af0f92 0x9ac0fe81ab0e22 0x250c481806d04d2)) (q (w 0x382c40087570f76 0x1a4c4aa8b8f1412 0x125c6ae86bd11e2 0x204c4c984bd0aae) (w 0x24cc3f689590072 0x1fe76189910a92 0x1b2c0f282350bf5 0xd5466887790cea)))))))) (q (q (q (q (q (q (q (w 0x75c171831d0d5a 0x1f2411280051a9e 0x1d5c76180391286 0x2e3c5048e0b1002) (w 0x35322fdc1fd11e2 0xe5c27889250462 0x204c3dd81ab0b66 0x108448a423189ea)) (q (w 0x13c449244218746 0x253c27a83970842 0x2b5c22284cc8843 0x9ac210843f122a) (w 0x19240a985c70462 0x90411e823f0c96 0x7f477c81150bf6 0x13d440a8a01128a))) (q (q (w 0x357435e88f10a86 0x264c22f8877092e 0x24cc3f689590072 0x1fc76189910a92) (w 0x17dc3ae407f929e 0x16c433a83590d96 0xc0404281e50d5a 0xb8c1aa8cd10ef2)) (q (w 0x1fc1338e350356 0x1eec4a18903129e 0x282470588010eae 0x23c44aa84f5171e) (w 0x155c24b8d5d0d7a 0xe44098993097a 0x152449987ed12b2 0x92a03fcec31322)))) (q (q (q (w 0x4c412488af09ae 0x17745ac8bd1072a 0x333c03f8fe915fa 0x264c2a184f5128a) (w 0x163401c87ed12b2 0x24cc22f8877092e 0x1fe76189910a92 0x1a62098cbf90255)) (q (w 0x21dc03f895d0a1a 0x1fe761899308be 0x2c0c17e802d0181 0x334c735423189e2) (w 0x264403f826f0a92 0x1fe70587571d86 0xb340fd87351249 0xc1442d8bf90222))) (q (q (w 0xb7c17c88db1a06 0x1ab4358846b05a6 0xa3441c8f210f92 0x240c452828f0512) (w 0x396403f80391286 0x13d47618e5f0602 0x1ef430b8ee0847b 0x250c48189591cda)) (q (w 0x1d5c66988f11002 0x15cc1e78ec31c16 0x18545d6423f80fe 0x8f4356864b0cea) (w 0x3b0c72f830108aa 0x8fc03f857309ea 0x8c446d423d8d26 0x257427e8c05124a))))) (q (q (q (q (w 0xc0401c84f5047a 0x39fa118cec31cbe 0x334c47882311742 0x8c67618e0b0eae) (w 0x11541cb84370895 0x2c6c41c423d87d6 0xe42318471122a 0x1ef45b5423f88aa)) (q (w 0x11bc23581951c1a 0x24415e883904f6 0x774133826b1aaa 0x250c48188a50356) (w 0x1a4c70588011d86 0xe4325861516f2 0x1fc22a823104de 0x9247b585b28493))) (q (q (w 0x2dfc4a788130f76 0x115401c864d0b8e 0x926118826f00fe 0x2552125c08d0071) (w 0x9a40fe8d010c02 0x20543e6823d0496 0x9bc01c864b0c2a 0x92479084550462)) (q (w 0x234135423d80fe 0x3c8411e85b30356 0x19344a785c70492 0x115440987bb16fe) (w 0xe4118826f00fe 0x1dac2828b6a847b 0x11bc23581951c1a 0x1d5c6228a6f04f6)))) (q (q (q (w 0x73406042499c16 0x3a4c47842df8396 0xc245bb8cd110ee 0x92c13582df11b6) (w 0x382c3ab803904de 0x8f44ae82491072 0x250c761807f0462 0x1f3a11ec8a51206)) (q (w 0x236c18188f108b2 0x25540e687fb0d76 0x7f42d98601129e 0x9ac13483eb0356) (w 0x20e41cb8091089e 0x18d431b823f122a 0x8f44ac846308e2 0x250c452823104de))) (q (q (w 0x204c3dd8ec30072 0x20543e68e0b0eae 0x114201cc07f08aa 0x2a0a03fc26b1ad2) (w 0x2d9430982470c86 0x2d12118cb491652 0x193211eccd30f36 0x111c2de407f80fe)) (q (w 0x10ea11fcb7f0bba 0x2c3c4e742479f2e 0x92e35980388493 0x2ffa210c6b50071) (w 0x18543d0864b0ec2 0x154450581190a66 0xd6c5d5443786aa 0x112e33b8f90888b)))))) (q (q (q (q (q (w 0x1e1222cc6b70071 0x5745f881651d1e 0xd546268cd0892f 0x15ce7c3896c899b) (w 0x1bac4b78de7066d 0x37e22fbc2a10e86 0x273401c45fb851e 0x494091818c8c33)) (q (w 0x15e457989608c87 0xe8c4f884e709f6 0x139e4c487970f06 0x1ce22bcce7112dd) (w 0x5822a3c5450a8e 0x59461d4699811a 0x2d4c4fc88408d67 0x59407e8fef0d66))) (q (q (w 0x1ad65a78f4a8d67 0x1bd613882730c45 0xa844b78251066d 0x1e163c2843e8ebb) (w 0x1e6e42c80f711b1 0x1e862b28abd0af9 0xcda3a7c74f02c5 0x3ec40d747c9955a)) (q (w 0xe44d186fc8fdb 0x338c35b81ab072e 0x254404b805904da 0x1fee09e8a8e8dfb) (w 0xd3404f8e5b04d1 0x180c1f58ce2901b 0x161c1cb841b19b2 0xec35d89571346)))) (q (q (q (w 0x26843e68a790f5a 0x396440a8301058a 0x6ac0e589511cbe 0x9a41368a5b04de) (w 0xe4127832f128e 0xacc1a548398d6e 0x25c04e87ad026a 0x3a1a406c80d1072)) (q (w 0x1fea04ec09d1e62 0x4d443082630d76 0x339c524802d000a 0x218440682630fda) (w 0x9b23fdca49026a 0x4d43fd8e870666 0x27c55543339492 0x203609a8a488ff7))) (q (q (w 0x1bf204ec09d0f59 0x1af435d809d0fda 0x3d405d46fd901a 0x191468b47ed800a) (w 0xcca322c5bd08a2 0x17405c883b02ea 0x163471386450886 0x25c37e87ed0ff6)) (q (w 0x1adc35d880d013a 0xfac5b8405d8d7a 0x249c247805d089e 0x1bf43f686450772) (w 0x163404e80971c4e 0x1adc35d89350072 0x1763fd880d0d7a 0x25e4ab87811269))))) (q (q (q (q (w 0x17f462c86c119b5 0x2761f888150f9a 0xe9c3b38a81048d 0x2d1c10687c10e46) (w 0xcce40987bb07e2 0x123419980451689 0x186c30e809d092a 0x2d1c3cf87cd0bfa)) (q (w 0x24d41f88989102a 0x1aec4ab86bd0b0e 0x24144a886b70072 0x245c127832f128e) (w 0xf2462d409d80ba 0x402080970882 0xfc42f98947120a 0x370c41d4001926a))) (q (q (w 0x91c220846100da 0x1f043918767073a 0x186c4ad8001041a 0x93c4a389050fae) (w 0x17f411789890f06 0x20543e68da707e2 0xd9c6cf4001926a 0xd343668dbd06d2)) (q (w 0x1b422a80968667 0x18546d28cc90c96 0x34bc63e8bad12b6 0x382c40089491b3e) (w 0xbaa1cec1f50be6 0x9b455781ab060a 0x20ec5f9806d00ea 0x185c30e895b17de)))) (q (q (q (w 0x237415e893507e2 0x15245d6403b8076 0xaac15887ad0076 0x1964199834b073a) (w 0x7d462f80010ca6 0x245c19785f30b1a 0x26243c1865100ba 0x382c4008e5d0e86)) (q (w 0x123c493848d092a 0x604e85a9126a 0xa1c4ad8d0f1075 0xee4a4826f1b4a) (w 0x1b404b83c90881 0x1c8c3b3803b04d2 0x1b040a68045041a 0xda41a582990936))) (q (q (w 0x15346de854f0a6a 0x262462c87830f3e 0xe44ab800107e2 0x251c48286b70d76) (w 0x17448b824f065e 0x649a8d9f044e 0x25a01dc08d02c5 0x245c03686bd08ca)) (q (w 0x23441d86bb013e 0x25e55a803880eb 0x39945b688011859 0x10ac244409d9c16) (w 0x375c477420d9d22 0x336a134c8ed11c2 0x2eb2143c48f0cee 0x8a2155c54f0c3e))))))) (q (q (q (q (q (q (w 0x8a60f282a10606 0x3c7a15ec2891b51 0x3782199c4071942 0x244a1cecb8700ee) (w 0x194415d43a78cce 0xabe15780388577 0xe2203c6890071 0x163c01c442b8ce6)) (q (w 0x1256328868e88c3 0xe22a6c6510b19 0x198c01c454f8cda 0x127e24f80388b1b) (w 0xe2251c4a30071 0x194425744a7894e 0x163e32886be895f 0xe230dc6870071))) (q (q (w 0x19445a842b7856e 0x19165aa80388c3f 0xe2329cbfb0071 0x194426a447b88f6) (w 0x19663288cb089ab 0xe21c6c6510719 0x19446574663914e 0x19b63288ce48ccf)) (q (w 0xe2339c651158d 0x19446d746879302 0x1a3e3288a1c8d13 0xf9235bcd990071) (w 0x194459b43e58ca2 0x1b063288d768d7f 0x380a37ecf410071 0x194458247238ca2)))) (q (q (q (w 0x1f063288a668ecf 0xe23ebc651116d 0x25d401c41418282 0x1fee3288ada8fdb) (w 0x3df241cc6511c85 0x19440c948418ca2 0x21363288c088327 0x36da42dc6511a41)) (q (w 0xca401c48618ca2 0x21de3288aa08653 0x38da259c6510965 0x19441d4488f8ca2) (w 0x229665f80388753 0xe238cc6510e31 0x194426744ad895a 0x17ae32885ea899f))) (q (q (w 0x17120ddc6510375 0x2d8401c45c58ca2 0x22ae4dd8038914f 0xe21ecc3d90071) (w 0x194411848b79b02 0x83610680388463 0x3d4a01cced10071 0x8bc4df465192be)) (q (w 0x1dac3e281950bb2 0x3f6431f841f07a6 0x24144548a7f1426 0x23ba117c277128e) (w 0x27c4d7441f9392 0x3ca40168aec917b 0x15ca461c099000e 0x290c2fa81150aa2))))) (q (q (q (q (w 0x19c435d87b11116 0x15ce09a81391186 0x222c0368bf31571 0x230c4f488c30ce2) (w 0x222c1f889890f06 0x224a46dc8c30ce2 0x236e46188db0d7a 0x230c46d86bb0f61)) (q (w 0x52416d80f291b7 0x13b4070810509a6 0x4184805e81e7 0x59427a817f0a32) (w 0x2edc5d58000820b 0x99c08284f11ad2 0x5941718ddb0486 0x15cc0b1808d1336))) (q (q (w 0x23141a0834d08b2 0x635d86bd125e 0x5fa082c309175d 0xb5408289571462) (w 0x59446288730002 0x1af44978163011a 0xcfc07984a10cda 0x15340fa85731336)) (q (w 0x61a084590d76 0x41b383691bb5 0x116435d854d03ea 0x35744a940018682) (w 0x9bc31489571c6a 0x47288e590612 0x594171834d0682 0x236c0b1808d1336)))) (q (q (q (w 0x1cc2000c6bb0ae6 0x2d8c4a984f50a32 0x35cc34e40f39aba 0x1d418486771de2) (w 0x67c43080f2820b 0x1cb42d58aa281e7 0x13c20a4c8350c52 0x254c4578afb0d46)) (q (w 0x244433a8cdb0292 0x1e0c70587d51296 0x2fe412b41499312 0x19bc18088571ca2) (w 0x3cc6ee814905c2 0x39dc1098261020a 0x1d5c3d287f10696 0x382c24380d901be))) (q (q (w 0x266c0b288c30e9e 0x23441a892f00da 0x23fc49d893d02c6 0x15cc5248911113a) (w 0x1d41848b1681b3 0x171c72089530892 0x1534046883515fe 0x1fc43ea86bb08b2)) (q (w 0x1a3c355895681e7 0x13b41808d690e6e 0xac406f82eb09e6 0x6ac132834b0532) (w 0x382c40986e501e6 0x2924488816305c6 0x116435d80d90ae6 0x646d80010d7a)))))) (q (q (q (q (q (w 0x26d4489872b1261 0xc1c72840d99436 0x58c03680d881bf 0x3664c487830d7a) (w 0x2dac4c984651d59 0x3cc6c7882881e7 0x177457d84f109ea 0x59470587a501b2)) (q (w 0x3662e386bd1336 0x3ce76c87fb0d39 0x41670587f1162d 0x4120a4ce0b0fe1) (w 0x171c06c80750612 0x58c0468a491186 0x30e206cc57308b2 0x9ec141835f0b0e))) (q (q (w 0x121c6028e5119b6 0x1a7c27a83d309da 0x20a43fd814901e6 0x266c0b28a491112) (w 0xb8c22c8163011a 0x24c2079c6930ae6 0x18dc220864d07e2 0x13c45f8839708aa)) (q (w 0x526137816300da 0x1e0c0a484f516d1 0x3cc0828989180a 0x116435e899b02ca) (w 0x264a079c0d90ae6 0x2fac66089e11436 0x41617184f50a32 0x52627684a10c3d)))) (q (q (q (w 0x52472f826f0209 0x59452480f300ea 0x11640b1808d1336 0x3f52079c0d90ae6) (w 0x5244f684f51742 0x3cc180830900ea 0x58c35e845901b2 0x3664cd81650ae6)) (q (w 0x2079c4f50d5d 0x288a000c8db01b2 0x32743c040d99482 0x233c12789f700da) (w 0x235c35e857302c6 0x3de41a541058d76 0xacc66f830104ca 0x58c0b2810514f2))) (q (q (w 0x230c00080d91336 0xcea000ca470ae6 0x4642a8835b1aa6 0x52637487fc820b) (w 0x14049821d19cd 0xb8622a857e83eb 0x1eba1a0c1251489 0x28ec2be826f130e)) (q (w 0x2864522818a8ae7 0x18a61638e5e8b57 0x232a31bc0571cf5 0x152c79b464d829a) (w 0x20542c38e228cdb 0x1a3e48789110cdf 0x1f340a68de50bfd 0x13f449a46a3902a))))) (q (q (q (q (w 0x7f430a86a28dd3 0x1efc1aa83aa8d47 0x20043e685ff1fe6 0x1a8c35e8e0b102a) (w 0x1a3c30581fd0c2a 0xeae30a81fd0c16 0x295a351c84d09d9 0x1cae35e892f0a92)) (q (w 0x13d45d085191535 0x185439589570d46 0xe241d586bd125e 0x182c1208aa5071e) (w 0x19d419386ac8e57 0x3bac27e8bad12ae 0x248440b84f51a8e 0x169435e892f0e56))) (q (q (w 0x18540fe868f0482 0xeae30583ab1296 0x89402b8a450441 0xeae1d5860b0482) (w 0x54a347c7331cb9 0x97c38840e981d2 0xc4c2df425f8892 0x35b432085be8627)) (q (w 0x23840a688e48e57 0x1cc61808e5e8e5b 0x22e23c0c0531779 0x2bf40c680011e4e) (w 0x153411183130c82 0x1e04112862b0756 0x23b21d5c2410c16 0x534434472d8e5a)))) (q (q (q (w 0xdda2a8c551118a 0x1b3c4058761176a 0xb5c31b89a70aa2 0x7b46aa82d50c5a) (w 0x89402b80530442 0x182c1d584590482 0x1b3a02bc61503fa 0xd6c705880115aa)) (q (w 0x18dc02b88e510da 0x7b46aa82d505ae 0x89431682210c2a 0x116421082410c16) (w 0xabc37740578756 0x30945818d5514ea 0x18ac22c8221044a 0x35ba0f6c2410c16))) (q (q (w 0x23944ee82d784de 0x13d427882a68aa3 0x35a43d986a109f2 0xc4c39581a90b8e) (w 0x17fc2c285510b52 0x20543ab87f10f9a 0x23e4494892f1c16 0x18ac11081fd0c2a)) (q (w 0x182c1208aa50822 0x15c0f684590842 0x193446b43138756 0xa64258842a8aa3) (w 0x19d427a855105d6 0x397434e86a10e86 0x35a42db800b0842 0x171c3208d4f0356))))))))) (q (q (q (q (q (q (q (q (w 0x18ac11081fd0c2a 0x2a941c78459044a 0x15c0f6860b0482 0x15e3f883130756) (w 0x9bc189c9dd0e59 0x18543ab8057115e 0x18ac22c842103fa 0x382c1d582410c16)) (q (w 0x1d8416b831280af 0x7f430a80571cba 0x904305862b0442 0x15e1d584590842) (w 0x7f430a83090aa1 0x15c18081ed0c16 0xc2446742d78756 0x15c18081ed05ae))) (q (q (w 0x24d202bc3ab0842 0x15c48b8957029a 0x108430581fd0c2a 0x393c18940578756) (w 0x1c44719826f0602 0x8845bc8d55080e 0x18ac02b8aa5085a 0xeac22c84210482)) (q (w 0x53630a81fd0c16 0x9bc3208cbd0625 0x75c72e8d6d0ec2 0x140fe8615029a) (w 0x35544528407044a 0x10b422c822116f2 0x9043158057154a 0x15e30583ab0842)))) (q (q (q (w 0x200c227809f0445 0x182c5528475084e 0x21c20a6c0570482 0x23aa0f6c8731346) (w 0x18aa110c8ed1346 0x5363058241029a 0x2f2a120ce5710f1 0x3e8c31d42d78b92)) (q (w 0x11b472543138c7a 0x10ae0b986b28757 0x2382216ca9716d5 0x3e32258c8ef1c22) (w 0x154642c88d9060e 0x28a22dbc2a11e19 0xb1c5b4460b942a 0x27ec2b5856e8c57))) (q (q (w 0x20622b5c9890f3e 0x218c0b788630ab6 0x18de1c48f1c8c5b 0x1112320ce1111b1) (w 0x18ac46e44458ab6 0x594305462b89ea 0x182c0b788628c17 0x182c0b988448c17)) (q (w 0x182c0ba88228c17 0x1936121836a8c17 0x394a377c421119d 0x383a388c8c70c16) (w 0x3d44511472b858e 0x1d6451786ca8e5b 0x1e060f4812e8eb3 0x21e2105c20b066d))))) (q (q (q (q (w 0x5bc43247fb82de 0x230e3ef80148ffb 0x264a46dc48f0935 0x238c21648f189ea) (w 0x90449a490391e6 0x246e13a8258922b 0x24964c88ff51b79 0x389a499cf7f10d1)) (q (w 0x9cc5ec4215842a 0x6741098e349287 0x253e1378b58928b 0x255643c81191269) (w 0x25663af89fb0afd 0x7e176801f05d5 0x49c3808a150da1 0x35ea4aec16502ba))) (q (q (w 0x1af446388ad0c16 0x31ec37d849092bf 0x4b451146fb88ea 0x274427483330a82) (w 0x2ee435c854d0df6 0x157c1fe8475043e 0x18b44698389071e 0x330428b862a825b)) (q (w 0x1af46f4421f91a6 0x87c64483eb178e 0x4b435c88d711aa 0x25fc38e412d849e) (w 0x204c4c984190aa6 0x31ec46e8dbf16d6 0x182c46488d10b52 0x87e2a688d909ea)))) (q (q (q (w 0x1ae410f865f0259 0x93c27a860b11b2 0x13d4305865e825b 0x11c461188228667) (w 0x182c27a862d1326 0x2bbc04f867887fb 0x22b45fa85dd1c32 0x1ae41fe88d9025a)) (q (w 0x204c3dd83331196 0x182c27a8ba1119e 0x2f6c35c8aee87fb 0x2344274c8d50746) (w 0x118c02488130f76 0x13d4305899308ba 0x38cc13787308abf 0xe54268855f16fe))) (q (q (w 0x234c66086930666 0x118c46c8ba1119e 0xff422e876b0f8a 0x10642a988c911a2) (w 0x13d4305899316d6 0xde4031812e8abf 0x2dfc240826f115a 0x182c464887f11a2)) (q (w 0x157c2748e0b0eae 0x2364411876b0f8a 0xff4231846508ba 0x23445d08553119e) (w 0x2dac20c83331192 0x1eec27a860b1326 0x330402486931026 0xcce4698ccd108a)))))) (q (q (q (q (q (w 0xff624584c319b5 0xa92245c3d11f09 0xafc249889706b2 0x1cec66d865d0d36) (w 0x122c3b58dbf16d2 0x234446a8aef07fa 0x2dac20c88c910fe 0x25fc27a860b1326)) (q (w 0x28bc40987e30f76 0xa9646b88dd171e 0x1f141cc812f0895 0x1a6c1e881e90ed6) (w 0x23442a98dbf16d2 0x106427a88c910fe 0x123c1d242bf91ba 0x1ae415f88d686b3))) (q (q (w 0x2dac2d48ba1119e 0x25fc27a860b1326 0x2e821ccc3331026 0x233c30583a589ea) (w 0xe6435c82a487fb 0x145c024833307fa 0xa96199862b11a6 0x1e2c06a8587057d)) (q (w 0x25fc34d83d1070e 0x1044468899311ba 0x154c40987e31192 0x13d45d08dbf16d6) (w 0xa9424884db0c16 0xafc35c88d6857f 0x182c27a8ba1119e 0x2e844af88ce857f)))) (q (q (q (w 0x2bba199c4f50c16 0x2e8446786b9043e 0xe66199860b09ea 0x235c10f8ca711a9) (w 0x1f8c3dd82bf0d26 0xe645c787cb1026 0xe1c3c58e0d0f8a 0xccc09688cb08ba)) (q (w 0x264c5d088cf115a 0x13d45b5855311a2 0x232415284110c16 0x100c3128432843f) (w 0x11944118065043e 0xccc46c812d1196 0x264c467854308aa 0x182c27a8ba116d6))) (q (q (w 0x4b645682a50c5a 0x2a440bb87df0201 0x5c4411421f8c6e 0x34b40b088cb02f2) (w 0x211446984f50132 0xa94096821f0a32 0x32740b1421f8c5a 0x93c30584f51326)) (q (w 0x18b410f8101025a 0x1f7c64e872c843f 0x14840bb89930362 0x18b430584f5043e) (w 0x93c152838f0712 0x35446ce412d825a 0x7f469482ea843f 0x1b94575833d06de))))) (q (q (q (q (w 0xa845c78a091026 0xafe0ba8eac854b 0x2daa199c4c7095d 0x232a1c3c9911b96) (w 0x2da21ccc60b0c82 0x3dc7e78935061a 0x2da4173849a861b 0x21742478fcf0cee)) (q (w 0x1f721fec845109e 0x26f42a64403864a 0x122e0ba80108867 0x44a248c5a115e9) (w 0x2647e640338066 0x147c7f48394895f 0x147e03b8e8e89d3 0x3b045e882d90911))) (q (q (w 0xe1a16cc28d0512 0xfc4445438795aa 0x4d45218f490f62 0xdda2afcf87022a) (w 0x3e3c4c4462b8612 0x203452386708c5b 0x190635d854d179e 0x19044c686bb0a99)) (q (w 0xac40c546798132 0x26435d855f0696 0x73402482650126 0xccc070818a8df7) (w 0xb6c024855f0d5a 0xb5416e82d10d7a 0x1d456a8baa85a3 0x3fc35e86bb05a2)))) (q (q (q (w 0x124457286fb069a 0x19e40e281cd04c6 0x3fe32080990126 0xb1a168c8b90335) (w 0xb567748e5912ba 0x7146a8854d0b7d 0x2bd46ce421b8436 0x86e320821b1b62)) (q (w 0x9ac53581cf05a1 0x86e10d82d504de 0x17b474083f11269 0x5943468691180a) (w 0x58408a813d024e 0x1d845c7879d02c6 0x9bc35d80491cba 0x190410d8d5f04d6))) (q (q (w 0x4f41c3421b81fe 0x2b7474981631fe2 0x19041358449052e 0x3f8a168c54d1906) (w 0xb4216acc49183a 0x3fc10d86bb1abe 0x73421985c48437 0x5432080ff0436)) (q (w 0x4dc09d888481ff 0x3cdc362849a8437 0xb46150848f1b8a 0x19ba16dcef71621) (w 0x1aec49e42dd8c2e 0xe1e1808ee88667 0xa3c3f581751061 0x168c3238d7908aa))))))) (q (q (q (q (q (q (w 0x10ce35e892b0b4a 0x1fac05a8b951bb1 0x191c6bc8455052a 0x69c0d085a50b46) (w 0x10cc35e892b034a 0x12464fe837a8867 0x1de211cc3010471 0x9bc147883102ea)) (q (w 0x157e21988e91af2 0x159c4378b9b1255 0xd544a48689088a 0x17b60d381a50342) (w 0xd542f6838714ed 0x21ec0a8886e870f 0x15246ad83f1040e 0x92c4958393127a))) (q (q (w 0x24341aa83870842 0x11f405e80b9016a 0x35e422a826f052a 0xdac2d285a30c8e) (w 0x6940d0843311d2 0x2d62af8015034e 0x4540b98a9110a5 0x8cc7e98e5910de)) (q (w 0x4a470f40b9802a 0x5bc0ba886f1be6 0x6940d381a102ca 0xdae0dd806082a3) (w 0x2d42d185a113d6 0x21bc5488dd8870f 0x27425b81c7022a 0x23ec44a85970a92)))) (q (q (q (w 0x6840d288e906aa 0xe4e05a8941034e 0x5418086bf070d 0x382c3ab8d7b19a2) (w 0x69c05a894111d2 0x54435a8df2870f 0x6841c3816502ea 0xe4c49581a5034e)) (q (w 0x1b413b8a26870f 0x5940a8815b002a 0x8e2219c0b51282 0x4542198cd10c56) (w 0x24ac1c388d31b8a 0x382c3ab83550726 0x6840d28df511d2 0x152404e4239834e))) (q (q (w 0x5940ae892b022a 0x250400a8d7b0d72 0x2764748355016a 0xbac18086ab1915) (w 0x6842d38e5d0e86 0x16fc0d581a7034a 0xa8446985a10b46 0x168404e89eb11a6)) (q (w 0x27611c88e90b46 0xeac18080f30b01 0xa8432a82eb02a2 0x27ac2df88d30356) (w 0x168c2cb85a70b42 0x27ec11c88fb112a 0x154c22589491312 0x39743a18f910cfe))))) (q (q (q (q (w 0x24f416d85491256 0x25044748355013a 0x9dc05c40f3816a 0x27449e80f3002a) (w 0x23a41aa80b51282 0x1524210892a813b 0xd5405a894105b6 0x24f205cc09d11d2)) (q (w 0x27604e80b90496 0x5bc4298c2710dd 0x27b205cc09d02e6 0x404e40f38646) (w 0x322c39a816c82a3 0x24343578cff1292 0x16845b5888709ea 0x3e5418085a30b4e))) (q (q (w 0x2e40d281a70342 0x54400a8e0b0f4a 0x1e020b6c0b51282 0x1b1c7ec863b08da) (w 0x9dc47d88950b2e 0x1f5405c8f950bbe 0x25040a880151c16 0x24aa05cc16d016a)) (q (w 0x54604e85490d7a 0x318427a8e011ec5 0x2e405a8941121a 0x5440d081a7034a) (w 0xd9416d83328173 0x27405a894110de 0x11c44c8416d82a2 0x5b40de883102ea)))) (q (q (q (w 0x250404e81510172 0x115431e409d816a 0x2e67ca88ee816b 0xde20a8c3011f29) (w 0x3ab42bf416d961a 0x69618082f68343 0x23ca0d3c3071cbd 0x5dc0d84239922a)) (q (w 0xcce12587b085ef 0x1dc43d881b51345 0xe7469543879446 0x32e21c9c4c51cba) (w 0xe761fe830d0c16 0x279a1cac09d0729 0x27428b43ab813a 0x3e04e800e87fb))) (q (q (w 0x22006c09d0019 0x2746054009813a 0x112e04e84d48867 0x333226ac09d1981) (w 0x2745c64517813a 0x165e04e8be68abf 0x26c22d0c09d103d 0x27456b45a3813a)) (q (w 0x169e04e88208b4b 0x2c922f6c09d1b91 0x2746ee4641813a 0x19e604e8ede8cab) (w 0x1ea2344c09d1e21 0x27419346b5813a 0x1afe04e8798864f 0x160a37dc09d1b39)))))) (q (q (q (q (q (w 0x2747764583813a 0x11de04e84768e3b 0x2b920e0c09d0381 0x274370472d813a) (w 0x1cee04e8da48dc3 0x29a21d9c09d0765 0x2742674781813a 0x13ae04e84ea899f)) (q (w 0x35f2244c09d0911 0x274254478b813a 0x7ae04e81ea8953 0x83217ac09d05e9) (w 0x27445e420d813a 0x1ea604e8a068f33 0x13a210fc09d043d 0x27416c44e9813a))) (q (q (w 0x39642618e14813b 0xb667c882db1ca2 0xbf2261c0fb09c9 0x13960d1831d0bda) (w 0x32622f6c2e91cbd 0x52406c3810706 0x237c1c1837f170a 0x7f45ae8440903f)) (q (w 0xdf44c48b470f06 0x2412410c38306fe 0x29430a8c0517d2 0x11044b08d0b08aa) (w 0x26245c787830f96 0x209c2f9837f06fa 0x296410826f051e 0x2fa448287731809)))) (q (q (q (w 0x1b412984550c2a 0x1f2c22089611a16 0x26245c78b470f06 0x17cc1c1837f06fa) (w 0x29647a80a5002a 0x2f74410c4d51855 0x27c7f280fe9063 0x93c22c80a509b6)) (q (w 0x203455b86a090a7 0x13d42e389050612 0x23dc6158cff0fee 0x11642a680a510a6) (w 0x3aec27546a18be6 0x2f4427e890489d7 0x13ac47b84e109ea 0x1f2c33a8d0b0c2a))) (q (q (w 0x26245c78cdb0f2e 0xdf422c854d0d42 0x17cc17183810706 0xd4c43344eb814a) (w 0x58408a817715d6 0x3dc424809f1492 0x1f9437587971b6a 0xe0c15086610fce)) (q (w 0x115410646a18702 0x13f429784f5120a 0x219c47c8b910a96 0x5dc0e781c51a82) (w 0x212408a8d3f02ca 0xdfc07b8a4902c2 0x237c35085f30702 0x294275881f013e))))) (q (q (q (q (w 0x73c6a088f8838b 0xdfc08a8d3f0a6a 0x1e4c3ce8a490702 0x17cc04f81c51b6a) (w 0x71605284eb103e 0x207c0e2879911ed 0x334a052c0a509d6 0x7161aa8cd10452)) (q (w 0x8361c083830fb1 0x23fa275c6bb11bd 0x832297c0a50496 0x13ac297820d9f12) (w 0x1382052c0a511fe 0x83446f44e19f26 0x3822106c24b0d76 0x16bc17485c713da))) (q (q (w 0x212440987bb0b6a 0xdf41848307120a 0xc0405288fd0706 0x258433d85fc85d3) (w 0x1eec50087cd0b5e 0xdfc1be8813102a 0x23fc05288fd0706 0x5d41bd44eb841a)) (q (w 0x39743b08a2105d2 0x11f4413864904de 0x1eec2d785c70c8e 0x17f430a837d1026) (w 0x23fc1c188150f9a 0xdfc05288fd041a 0x2dea052c4eb11ea 0x1c82174c8150f9a)))) (q (q (q (w 0xba447f44eb8456 0x14be14c8f8a85d3 0xe0c1bf820d05d1 0x1382052c0a51202) (w 0x2dc2106c38106fa 0x108447c838106fe 0x138627a84cc85d3 0x12b229acfdb0999)) (q (w 0x9d424b45b58496 0x12ac3aa8a451162 0x13b4686854911f2 0x119452a8b9309ea) (w 0x1b40b28179104e 0xdfc1be816302ba 0x13c21bec0a51192 0x1d54591802d0752))) (q (q (w 0x49c09281230cce 0x29446482e90252 0x11ca1bec37d06ff 0x23d404f88b104ea) (w 0x5940b1806d06fa 0xdfc0ae8179104e 0x23da1bec0a51192 0x28ca106c37d041a)) (q (w 0x13fc48288490a5e 0xe041c1820d09fa 0xdf447b80a51192 0x5e470f420d85d2) (w 0xe041c18f8a86fb 0x3942174c29905d2 0xba417c830106ca 0x2324106886702de)))))))) (q (q (q (q (q (q (w 0x3ee432a40a5814a 0x19d465b420d89ca 0x1794190887685d3 0xe0631c88ee86ff) (w 0x58a1c1c68b0729 0x26c2cb4497810e 0x14be0bc86ec89cb 0x13262b084c90c81)) (q (w 0x14822fec19d1a21 0x11c4771467b8c36 0x1e945d08a5d1e6a 0x2b34423468b9c16) (w 0x1ebc3b08a6306f6 0x12447d546a19f3e 0x313c569449182ea 0x1bb6091800b000e))) (q (q (w 0x1cba0b3c16710bd 0x1c865b589930a96 0x23644ad8f3311dd 0x382c3ab8fd68eab) (w 0x244c76c8f948f27 0x235423189b68f33 0x8ba3ecc27711ba 0x3c4c2318887097a)) (q (w 0xb143ec8dc1060a 0x26244fd88151f2a 0x1b4a117c7990f26 0x1f66052807b00f2) (w 0x49c2a4896d14c9 0xd2c49886bb022a 0xcc4477834d0d7a 0x315c3ec825d03fa)))) (q (q (q (w 0x301414c80cd0582 0x256c5e182ef05d6 0x24fc45088d9194a 0x2e3c3ce8799045e) (w 0x205450988130dca 0x5e43fc422f8f26 0x95c03186e28f3b 0x228449f87e5814a)) (q (w 0x11623fbcefb10b2 0xb0416588ef11b6 0x248c1b187f7069e 0xb2e00080148583) (w 0x22623fbc1770ad1 0x1fe60c181891daa 0x2c9c6a284651dc5 0x207e27e8580901b))) (q (q (w 0x187a413cff5122d 0x1602424cb7f045a 0xd6c6ea485389fe 0x2945fe48678ab6) (w 0x21ee20f8e5090df 0xde41bb81e501a1 0x2daa44ac7610dd6 0x1f1c2eb48979eca)) (q (w 0x21d450d845e8baf 0x293c548816502f6 0x3cd445947c7826e 0x547b08f58915b) (w 0x153440887bf1dea 0x352451f85a90d72 0x23bc14c842105c6 0x254c34789ce9163))))) (q (q (q (q (w 0x254c26e8aba8d1f 0x4dc40a8a130d72 0x23bc3df829907c6 0xf8e35c80151dea) (w 0xf8c46c82a10f7d 0x1ae421080151dea 0x4dc52443e391de 0x3121f1c6bd07c6)) (q (w 0x5c2062c45504de 0x18226ec8591e6a 0x1f1a459ca2b1466 0x1bb443d47c787c6) (w 0x352417c8a2b0602 0x59435e83e31162 0x11744ce48b1949e 0x214c2aa855904e2))) (q (q (w 0x18c43a88ad0466 0xf8c48980150dda 0x293c0b28c690f4a 0x1af44778e0b0eae) (w 0x22c449187c710b2 0xec50d88528ab3 0x59445889230ab2 0x1e941f18137149e)) (q (w 0xee3e388591c16 0x248c2acc4f517e1 0x20dc50d879b02e2 0x1e0c48981790aa2) (w 0x69a2a8c8591312 0x154452741a7961e 0x2364183816710ea 0x1d5c3e388590076)))) (q (q (q (w 0x23bc1f181371c16 0x38a01dc4210d7a 0x5ec67d43e38e12 0xc0c1b08e3a8aa3) (w 0x5b473b857d0afe 0x22843ab87a51516 0x29441b8015127e 0x5dc43a89c51c16)) (q (w 0xec2a8815d02ca 0x107a384c92311b2 0x5dc0b680a11172 0x2c003816502f6) (w 0x5b6705875702ba 0x27144c847098e12 0x5740b281771436 0x1c243cdca4915ba))) (q (q (w 0xec3cd47098076 0x23ba0b6c16d0f37 0x1cc45c86d30af2 0x284c372806d00de) (w 0x329440a8813144e 0x31c3f68c2b129a 0x236400a893f1142 0x2a444e2406f814a)) (q (w 0x2a2c3af89fb0afa 0x13d428c8bc302ea 0x154441b8b0d00de 0x1c243cd801502da) (w 0x29e420f406f8076 0x21d427a81091ffa 0x182039c03b138a 0x1c0398c2b1d6e)))))) (q (q (q (q (w 0x123c0a488ee80e7 0x28cc14c82b71eae 0xec498800b000e 0xec4e288968293) (w 0x2c3403989230292 0x5740bd81651492 0x1bc54889c510ea 0xa6476640738076)) (q (w 0x22cc3d7841f0232 0x2842bf86390702 0x21d44e280731436 0x2a440b2817b02c6) (w 0x2c003806f02ba 0x1d32037c03b1262 0x5bc3ff857d13f6 0x107c43a88ef138a))) (q (q (w 0x92c77a407392b6 0x45451980728293 0x1c64a80dd01b6 0x1ce03781230076) (w 0x2ea20b6c96700dd 0x45449882d10292 0x54477835b0076 0x13d46e287ec8293)) (q (w 0x23bc08a841f16d6 0x2a9c0b68007192a 0x2364491806f0246 0x7f47ad438180e6) (w 0x2ca41f58e2f047a 0x15cc064857f08aa 0x107c0a4809f15ba 0x454498893f1142)))) (q (q (q (w 0xec0038c9511de 0x2a9c1c088d910ea 0x1bc039816d0246 0x8cc1f1878e80e7) (w 0x2a9c5a18e0b10f6 0x21d40b68073083e 0x45464a812311de 0x24fc450800700de)) (q (w 0x1be052803b1262 0x3342039c1cd116d 0x27e20a4c54912b2 0x304c732416d82ca) (w 0x107c08c8167047b 0x382c3ab832f10ea 0x540368e8e865f 0x29240b18165161a))) (q (q (w 0xcbc09189f9189e 0x24c403788591cba 0xc1c0b343818076 0x1d5c037885910ea) (w 0xe0446c83e39c16 0x5740b281a6883f 0x48c524801515f2 0x21641c088d9083e)) (q (w 0x137441b438180de 0x31a47b48256883f 0x5e441b8d031cee 0x382c3ab89f902ca) (w 0x1bc42c893f1142 0xe04489803b1262 0x257814a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14429937839),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,1425454),(15,767611684168065468537604784168),(18,136903090692231),(23,8634008573885799587975),(24,24846642993039092099235815724867576661325478240270),(25,7969822190145161535623),(27,8892123369431062618246),(28,1121515066619011186),(29,131956093378672),(33,827043686533867342118183862342),(36,14362787926),(42,8486466158589753491595),(43,15906488491),(46,9150517408498885935224),(47,4464630028177397710880),(48,1117024664419754118),(49,25841274978329),(55,131951664193648),(56,454635022720153215127120197213664087130129),(57,1040432130981781618),(58,1116995523670302840),(63,72845455409661261185933454),(65,72544219934816898037104779),(66,277330306792439746886575341625),(69,4169432583403485913120),(75,1035946125620830322),(78,9187564043225642967215),(82,67),(83,1121528812863619241),(86,10537279630),(90,1657439569421631536),(92,8855274856800871374880),(93,8486434621845811880075),(96,126456119214201),(98,5903611202507966652465),(100,7159938205905548295119050396401693),(104,52174511276858908223245567086349860904),(106,916177787583101432530488442964),(108,80273610948662),(111,32989040082969),(113,25942769225122153660669548427196984680334556897306),(114,66496823744058005826723980),(115,7969822201690033643656),(116,66497856869814173953056908),(117,8892172917275381571719),(118,66497856869815823421874316),(121,1121523864993980569),(122,1117019163707261062),(126,10201727009),(127,8523359635189950996526),(128,819741454247182390),(129,247607957346929680281940238362),(130,114860719424477891580616733),(141,122407096840672632358789126),(142,2332724718724998253256490438705158),(149,66524480462880),(150,119309226369078),(151,30226576909058900492615714),(152,123617129618051872816644128),(153,66527433523256),(160,995415378846400626),(161,1121523865060548665),(162,1414162722278776874),(163,3394556734618204373009),(164,409871550515707936),(165,9187564044322335940742),(166,1941675),(168,101712409255968),(171,968376736571383963),(172,87971266175111),(179,1441184320109912089),(180,8855364982675931365464),(182,10537295905),(184,48383813427217),(190,96217737674904),(192,80273610948643),(197,91819019944070),(198,94018043199622),(199,98416089710726),(200,124804368777350),(201,9187564043223495450739),(202,14905419600110310195234),(203,92918531571846),(204,95117554827398),(205,99515601338502),(208,12987489691780497276944),(210,100617260679225),(211,8855085703966650269721),(212,194621209362531),(215,1116995522328051832),(216,96218006134923),(219,9187564043773251289260),(221,837770147750010995),(222,113812004118673),(223,411078048925822023393198867443441444667426),(224,70729023460508926341406892),(226,6491148534273734228532374280716320),(227,62128581468192),(233,819750800968704134),(234,1035923583082487942),(235,1035927981128999046),(236,1035927981531652230),(240,846853145309220565352855535686),(241,114363102445713),(245,6752305564330484711562),(246,70730646652354481600380956),(247,109962371203209),(248,963884132261617799),(250,1058472368484507787),(251,131953543487632),(252,9150666051479267647654),(253,128102769434758),(261,6369290704535133238451958136061979),(262,9187320822454533054599),(263,262473513392659557448776220682),(264,10994736881380184383498),(266,932341891634405515),(269,986390583378493498),(271,1049437680969285774),(272,70730646787462470421659686),(273,1053937981860438154),(274,1053944578930204810),(276,52174531574135881641439197620817240110),(278,117112015798416),(279,74962256289203565623631904),(280,581894387828575625393760166003),(281,3959816221),(284,104581233963612967367802962),(286,824191721117523994),(287,75264524642109966758838415),(288,104581233684353502224728123),(291,481935193277063238),(292,91282754466637057448337422),(293,1925234),(294,96722773211589328304013344),(299,8855144301343703261239),(303,75264524655623515695079595),(308,8855491110955569856560),(316,747788327911460538984306098190),(322,2271877479334687806636249575604240),(323,544998783407841367),(325,824254950418817166),(329,8892168412026620747834),(338,52895744001403356337938458),(339,14362820694),(340,2312442300355490579888528234397714),(341,63779258458189),(342,100617461899411),(343,100617462112370),(346,544997682687893536),(347,100617327632498),(348,56826413423925238221193362),(349,837768498751094899),(350,1085496714558021798),(351,119856431865889),(352,594275901996646566211476758575),(355,136351656902713),(356,1012669108237898796818969673760),(357,14429937710),(358,15052993573043837698114),(359,1040433231030558895),(360,4243161012352003268634),(362,75264524642109967228846195),(363,108203325485551235583762470),(364,297140067983796383705364447264),(365,62129588371516),(366,517976086736068650),(367,100617059360889),(368,193528072994848),(372,136897050124345),(378,463044889579901707345624088729),(379,96217804775563),(381,544986138554105888),(390,74961444114485487694438425),(393,61146921975065661993044060364001869858),(397,1859771),(403,1121498023584948377),(404,616566985978867816384903127154),(407,72542301387831848806604825),(409,657601420891930730),(414,517946396431958042),(416,11745337483),(418,1080959577744670752),(427,1049465171377447046),(428,6937391256114866212516770131591240),(437,74962256289192570575511667),(446,96217804783761),(447,9187518980838674210931),(448,1080977719888314427),(449,1121531011081502901),(450,9150639005135377670199),(451,4746653354684074017435684610555951),(454,136903225057395),(456,544997684231725112),(457,69520835506133846121111594),(458,14228750536),(460,1080977172481114166),(462,74961444416261848979669079),(463,32438747398161),(466,14563368992),(467,8855364976076176875535),(468,981904029939548275),(469,8892366588004559020166),(470,156547503123609431374476603121202731696160),(471,15089945614031377539106),(473,8523382166934332252302),(474,916150590515426508145647042576),(478,176485642731552),(490,279801350429790208583092281358),(491,1504253408134668358),(492,9187564043225575850098),(493,1117010919316668568),(494,131957033328807),(496,4464639043075850993704),(497,8855139797744075890743),(498,8855473049823051710520),(499,75264635363109005356892328),(500,136901479940249),(503,13208413748962376736809),(507,32989308665889),(508,262473514573408822846990909450),(509,1630361895557636173),(510,119311441690777),(512,4169360520860035047456),(513,75262495293066586417733690),(514,1058466322915647630),(515,136905640812658),(518,132505044328583),(521,1630361895557537869),(525,1612345298024603689),(526,247614002861602096447494873094),(527,8855401009273390366799),(528,1794162),(529,69823399137573463825432678),(530,995415378242396298),(533,1245217),(534,8043618171435868438560),(537,9187564044874642219212),(539,72845454887184322930147357),(541,12322906976431257542726),(542,1504246261309063182),(543,1504246261309030414),(544,1504245711217672206),(546,66528171483165),(548,1121528813870399654),(549,9187564043225978830963),(556,1532018),(557,96768432914478),(559,5368971293),(560,129208120270962),(569,824185123242246158),(571,116562259992721),(572,1121528814205788361),(573,101167351881842),(575,11878752288),(576,1085494517279613073),(578,8855432564711244300430),(580,9187564043223227007144),(581,657604719695413281),(584,508957339186233361),(586,134704402956403),(587,10335953031),(588,282280555275775397087943393307),(589,63779392602162),(591,118211795902578),(593,120410819158130),(595,117112149532786),(596,127008023109777),(598,8634044614227690414194),(599,127005338452103),(600,8855364999164310536224),(601,9187460449436949430387),(603,34155844162791870029905949),(604,2028471242300489109506482273075206),(608,1116979029653635192),(609,12617969311017995788295),(610,26391433527334),(612,121510666363084),(614,114859759901112006355673120),(615,9187564043225978699891),(618,136903762043084),(620,13355924648406880313355),(624,114859759901043836433424416),(625,1540279456911474710),(626,14430101639),(627,2089335804690251615226250368565254),(628,72846304004942242701181104),(629,2150183024433192946639856491315210),(636,122408203798455938494070850),(640,1585333595126628381),(641,1035930730914758803),(647,2434136767347830231678982132613144),(651,136903761952921),(654,72540936247717693487439904),(655,130872971837425347853549585),(657,9150666051479267893455),(660,13892796561),(661,62127708831773),(662,1558296054712647754),(663,12282208401),(664,12766119794730196492314),(665,1558296054712582170),(666,940940827136052750355679109152),(667,2176931999320914526222),(668,1121523315305160857),(671,194067762184224),(675,14315123812294747291714),(678,15705333875),(679,15235178610),(680,113809789493393),(684,12323393399826233819215),(687,118211191816345),(689,463901001343385614),(690,1585329197147226129),(691,7785373756),(692,106394622638975222121422880),(693,2454456318477427859907135211257862),(694,827014676889565655717609332750),(695,57491443542417847953778846112267059206),(696,34760565381070958293868591),(697,433321934011076674869470167066),(698,10335953035),(701,193520221225040),(702,193520221224992),(703,193520221159456),(704,193519952724000),(705,616564870211051010642616639692),(708,194620672491619),(709,194621209395299),(710,16443531378),(711,128657491705971),(712,299615645461887276137289482254),(713,100617259786279),(714,1121528812863414441),(715,118211392684167),(720,98968060395688),(721,977399330801049742),(722,132505379938511),(723,810744701695393960),(725,96218475872402),(730,968387731620257906),(731,4243233054552609906714),(736,12765628834200420999194),(737,14698537099),(738,69823804974949733793914995),(743,8486430074260350001227),(745,1121523315976560841),(747,15053047625036465766440),(748,13282196222757367775272),(749,13282196226605859799080),(751,62126433886240),(757,1666451723256750181),(758,247724370401951767),(759,1117020816129196200),(760,9150666051479267508390),(762,102814740168732),(763,1072109273214080734491128037431),(765,1085495067438080145),(766,8671005642625155195053),(773,12214255649),(780,1058472919313989746),(781,136905641074802),(783,1121523865061326963),(785,277331515939561726010775109666),(788,1116992773346951200),(789,1441218405239021600),(790,47834259308566),(791,131957301805228),(795,136354006147224),(796,1080966727188471920),(800,121510464995532),(801,94018781536390),(802,102816619479154),(806,103916332548273),(808,11142617126028152455182),(809,9187564043225643262066),(810,98967590625448),(812,1040433780785995891),(815,14026473504),(817,132505044328562),(818,9187577558973267247304),(819,837770147146121331),(820,134704335896755),(821,10738704523),(822,517963990765379610),(823,517973337956999210),(824,932341339932147846),(825,69520097640890996618289267),(828,75264524660127114047447193),(829,75264672153005564112339058),(830,6937153602761000305435512970862614),(834,13724918087124272185396),(835,71032952232058840738758770),(836,127008023109771),(837,594277113210042619103594340384),(838,7018293144695921571928420030791706),(839,72544182757539843632652302),(840,96723216208173269390852128),(842,69520097640890996618215539),(843,70730536107031019956355210),(844,11745362065),(848,56221765911520263945977888),(849,569518312498405754068088193139),(850,359),(857,10200817688),(858,8892389088408227872910),(859,100617461899378),(863,132505379938449),(864,569508639911113083534869594227),(865,1116972431241576476),(872,102814740168737),(873,14351864145614343323654),(874,8486466158039661658246),(875,14499438098204019736582),(876,163425615864559321056148537350),(877,14315123789751604543522),(878,7248511035),(879,14942159955973048975366),(880,1067469673812541582),(881,15089887040847405711394),(882,3449143),(883,4169446089802912104465),(884,1117012560395837527),(885,3547451),(886,113261375889555),(887,100063209275446),(888,1053962174002225353),(890,277331515939561726011110711330),(891,74962293200719307437859016),(892,3514641),(893,810744151738220686),(894,828762947488817266),(895,3186971),(896,10470162465),(898,3318043),(899,3350811),(901,3514653),(902,409871550515642400),(903,14499591230488700059682),(904,102266795655222),(905,14794739135668052885538),(906,9187564032779745624237),(907,3187043),(908,7505085835300621971024521898885170),(909,10884029392041627942946),(910,98967926169768),(911,1441184319505956881),(912,8855419053354955046941),(913,916150591327488634579128811570),(915,3350827),(916,12618090910408166268950),(917,9150404799258157121553),(918,98967590600871),(919,1080983771161509969),(920,12415533088),(921,3547439),(922,118761685901447),(923,1396182408629731366),(924,14315123807345938333762),(925,1085466478256726191),(926,8043708243432174190624),(927,3383607),(928,9187564043217320509472),(929,3547447),(930,614054529363309102598229131288),(931,3350841),(932,3383611),(933,113259361976353),(934,15791237118816493502490),(935,1035946125889749146),(937,1711434386572542012),(938,96723216235197071279128608),(940,176479401771068),(941,3088705),(942,6369444173129812637842476311650351),(944,3547457),(945,3187015),(946,19109822912281631034617071769791774734),(947,950361788238839923),(948,3318099),(949,14942313105852063088706),(950,80273610948709),(951,15052993570294320398402),(952,1035908187906162790),(953,1163297),(954,136903627759817),(955,100949475293838794884833294),(956,3959816224),(957,13318999609771288756258),(959,927827290380279867),(960,9187564045424532250829),(961,3514703),(962,1945599024791339022),(963,75264524642109967228846253),(964,3187027),(965,74962293209700666021634190),(966,1080944184179867760),(967,6107562013),(968,544997683224838176),(969,9150666024530091565088),(970,34760011924706101771370518),(971,3514711),(972,74962256181103973447884832),(974,86321528971406),(975,3514715),(976,106393515609144219029667872),(977,702641815480746012),(979,8633913992795529773222),(980,64987289796530653948436616),(981,4169446089253156290589),(982,1116972981198831736),(984,1053922586415644778),(987,1657386792527921199),(988,481918149437308975),(989,3449191),(990,63140763971218915807341201539184787522),(991,3959832618),(992,981902930159394931),(996,427411269541433626037819477481425268195334),(997,3416427),(998,3481963),(999,2434171436923296868801944423374882),(1000,8634058125027579355278),(1001,8633796888758381060202),(1003,69521278376644494291419251),(1004,14351922699557398528015),(1005,1657386792527921231),(1006,837768498281513018),(1007,11745362055),(1008,3416435),(1009,3449203),(1010,2028466289330520592070722787213337),(1013,6107562016),(1014,118761685409906),(1015,9150548933140145455136),(1017,36574286102347181071794201),(1018,129206576603275),(1019,871584748658507542568461066272),(1020,1612415116274950179),(1021,136349911810081),(1022,102265050841121),(1023,115461204156505),(1025,114363102224523),(1026,13892796555),(1028,104580127104908851625443387),(1030,529900602249921688370739273760),(1031,12618090910408166268998),(1032,127008761110697),(1033,420),(1034,424),(1035,4243215057748501389391),(1036,14563377184),(1039,1585333595127021600),(1040,1121523315238363340),(1043,9150512849917301080096),(1048,1121528813870309583),(1052,9187564043225643245683),(1056,837770147146031219),(1057,544997684231733304),(1060,5050916748534422395156693915926643),(1062,569518312498392242719450267763),(1065,1585314902959194137),(1069,1103481976277581939),(1071,1441184320109936669),(1072,134704335847539),(1075,4464630028177330405405),(1079,2028456387322359838346022978994186),(1083,1121523862913581171),(1085,8855274910680699306016),(1086,1085496168627699915),(1088,113811266027566),(1090,837749804301860922),(1091,1585329197416046624),(1093,927821796849270862),(1094,124528251687765581851000857),(1095,7505070978810781986970028349177906),(1097,981864992377716826),(1098,8782565638935489725668479102959648),(1101,8486470661088258408595),(1103,116010826260627),(1105,62129588273200),(1106,136901480063090),(1107,120411020517490),(1109,118211795427442),(1111,1085496168627437740),(1114,1558295503815794717),(1115,100616455217266),(1116,12550561934),(1117,842269348727054478),(1119,1085463729074913426),(1120,968389381021966478),(1121,10738524206),(1122,1053928081825964123),(1126,50031738830877),(1133,522480784801194034),(1137,963872582959571002),(1144,14563278880),(1153,74961444560395731504414752),(1165,1360112928807854094),(1166,62126433763345),(1170,9150566931046450462752),(1177,7600896313666168094752),(1180,120408805433478),(1185,3991996744684384869592982791661288652735299618),(1186,8486344547104082747565),(1191,1121528814205984817),(1194,9150566931048664883227),(1201,12322934004626561294410),(1202,1080952430986657816),(1204,1080966170586767418),(1206,12765628834750780792858),(1207,11437499272096421175334),(1208,1117019161626460249),(1211,1117024659184681049),(1212,1058459725644046478),(1213,8523413684433464967302),(1215,3449209),(1217,3383599),(1218,1085494518957400233),(1220,428),(1221,32439351377949),(1222,8523413693231168536710),(1223,114860719424482289627127837),(1224,6174670880),(1225,5906235424),(1226,2089335797133173826439968242941962),(1227,1067467474789310606),(1228,702641815480746017),(1229,12550668435),(1230,594245071879327059109264850984),(1231,66528238829624),(1232,3481959),(1233,517972787932479526),(1234,986406527102468231),(1235,12483526717),(1236,32438814482449),(1237,12282380345),(1238,1121528813870399686),(1241,100616455323795),(1242,62129588469840),(1246,1058448728514674830),(1247,11142297321521979711530),(1248,1085463728604979342),(1249,1441214006924009504),(1250,1080983767806247005),(1251,30790016974870),(1252,1080949679992578107),(1255,11142315338119512449038),(1259,15200662114419358433312),(1261,10738581531),(1262,175925820325936),(1263,127008023109721),(1264,132506722082992),(1265,1035945575932190859),(1266,14430118089),(1268,788210208669253766),(1269,1044962122311065775),(1270,1121523864993988761),(1271,3121505),(1273,113811198836890),(1274,963850593868234838),(1276,10738704531),(1277,3514721),(1279,1711427238203187229),(1280,3481935),(1281,707150362641645626),(1282,3383643),(1284,3416379),(1286,837755852756664378),(1287,981863339888590894),(1288,8043438020307035308110),(1289,3481903),(1290,10268844167),(1291,6862977020473640075402),(1292,11745312903),(1293,131955220938833),(1295,4243016880121228558358),(1296,3449175),(1297,819735405792378934),(1298,12415631392),(1299,463901001410535438),(1301,127005875388591),(1302,1117010367546597430),(1304,1121530462063755417),(1305,136901480038553),(1306,113810192179339),(1309,414379548256632864),(1310,1116978479696125980),(1311,120411020517523),(1312,100615112966278),(1313,102814740168794),(1314,11745312907),(1315,12550791307),(1316,13892968602),(1317,1117012564556595289),(1318,2213825487468333629454),(1319,14698152083),(1320,9150283194377475915866),(1321,119857237147681),(1324,1085494517078286505),(1325,1040432130981970062),(1326,12987489696179013943328),(1327,1085468127255675049),(1328,3221487645),(1329,409875948562153504),(1330,128653330300989),(1334,70726329902555008782991400),(1335,1441218403963764753),(1336,118761685950611),(1337,118211795427475),(1340,102816686727315),(1341,11437526291494759424041),(1343,3481969),(1346,131955691233424),(1347,127007553347719),(1348,4462655056206179551408873255616652),(1349,1441182670238515217),(1350,8634058125027579388042),(1351,8634058125027579117706),(1352,10537353369),(1353,833263249520951440),(1356,522468138336845856),(1357,128653061865505),(1358,8486484158686758821927),(1359,1441214007192518703),(1363,131951865233441),(1364,119856968712225),(1366,2028404386284037923462673126735878),(1367,29922832695026112912244742),(1368,2170465435547780508135207559380998),(1369,837748151007264784),(1373,11142315338119445266446),(1375,100616454479923),(1376,100617260753031),(1377,1666398390298755122),(1378,100615113023631),(1380,136349642858551),(1381,262473514573408822846990909467),(1383,13355925639),(1386,14631010397),(1388,1117005966950203473),(1390,11745304721),(1391,13208332681418425950255),(1393,13892845703),(1395,8634004010904221769771),(1396,911198831170329092485899042863),(1397,11585073225236054728730),(1398,118210789073042),(1399,8634112154473641828406),(1400,12415623200),(1403,1040445325188653191),(1404,113809990828177),(1406,1040455770549117063),(1408,127008760782983),(1409,127005942538415),(1411,1062978720112394410),(1412,1040445326933483655),(1413,129204361674891),(1415,131951059410991),(1418,13892796551),(1420,1035946125889749126),(1423,1040449725315760270),(1424,7637740264971633303691),(1427,963856092365455392),(1429,936862535503896711),(1430,14430126281),(1431,14698045582),(1433,9150670557827942711496),(1434,118211594543239),(1436,136351858401432),(1437,13892845713),(1439,465522895143708307142464802077541291606022),(1440,136903694032953),(1442,190221619118106),(1443,58830449360938),(1444,113813011087535),(1445,1035928531555958918),(1446,1116971880478548015),(1447,1035928531287408787),(1449,10537279627),(1452,1121528814205984944),(1453,8855144300796162654320),(1459,101167352160403),(1460,66528171720760),(1461,6174736416),(1462,50583642456090),(1463,8597218666330316988586),(1464,6107578442),(1465,2028466290842674116885172300431366),(1466,127007620407462),(1467,175925618802717),(1468,1121528812326477993),(1469,1630365194696540234),(1470,1040455773166624934),(1471,1121528813870252208),(1472,1116994974383554617),(1473,132505110650929),(1475,8486322008206566809616),(1476,238056683044896),(1477,127008023134415),(1479,416),(1480,3357703783266283421725),(1482,10268844174),(1483,13892788369),(1484,1657386792527913033),(1485,120407261945998),(1486,84672664182926),(1487,203417369329699),(1488,6107627552),(1489,1585333594590093344),(1490,72846414748439485005226118),(1491,5905842205),(1492,32989308600346),(1493,66528171753532),(1494,7785513052),(1496,14362001441),(1497,1261601),(1499,9187523502574336966688),(1500,114363102478471),(1501,1657386792527716369),(1503,8486466158589753508040),(1504,1657386792527716399),(1505,1117024661197946937),(1506,1121523315976634537),(1508,1121523315976364201),(1509,13208386729564038815782),(1510,8560329705974331482318),(1511,1040455772629491847),(1512,1121530463808970968),(1513,119856431841313),(1514,1414162721406165018),(1515,1080992019110232231),(1516,487304290122605574901487157182466651111458),(1519,4464630028177397514265),(1520,1121530461929537689),(1521,73752592536779443454320793),(1522,8634058125577939419334),(1524,1121528814205984976),(1526,102814606057617),(1528,12323397936965327913039),(1532,1842027227269890082),(1537,1058460275534569670),(1538,66524144861216),(1539,32040297801453765893636102),(1542,981886983818403975),(1544,1040428282691068039),(1545,12281389107),(1546,1085481323206942862),(1548,12322888955985366491143),(1549,12322888959833657188366),(1550,75264524642109967430238414),(1551,101167352111273),(1552,128652524994593),(1554,1085468127255666827),(1556,270363),(1557,127008090284239),(1559,1540278906819895321),(1560,1121528813870080169),(1561,1666466560019808338),(1563,63140682836628136580608174587552268354),(1564,277330306866150144393750085666),(1565,10738606215),(1566,1058470170803388525),(1567,1310735),(1568,279807395206457740615961870370),(1569,1080992019110355112),(1570,175929981050912),(1571,1711543786435682336),(1572,75264524642109967228846280),(1573,14497275987),(1575,10537296017),(1576,1121523314097250473),(1578,118211594018951),(1579,14315123789751940145186),(1580,481935743771099215),(1582,409875948562153501),(1583,1040455773166362759),(1585,13355929156955920621615),(1587,132502963167313),(1588,1441184319908610073),(1589,14905419600110645796898),(1591,1058459725644292241),(1592,1310747),(1594,175929981108249),(1595,8296332496021207130562548075782162),(1596,101167351947411),(1597,75264524655623515695136942),(1599,118761684885575),(1600,842269349062525062),(1601,1121523315976298665),(1602,1657386792460812367),(1606,1085494515534741673),(1607,11585037196439035723823),(1608,66526561099808),(1609,1116992773615460380),(1610,1080966725309087856),(1617,55497419007054343473973257905663180870),(1618,8855473083357954695207),(1620,14698127393),(1621,8560329705972183711912),(1622,10738679823),(1625,136904701567177),(1626,14020646993487718981692),(1628,981884780230918176),(1629,128653330300961),(1634,9187564044324550647983),(1635,193519885656144),(1636,1085463729074946190),(1637,8560329705974532849870),(1640,175925820325920),(1641,175925820260384),(1642,12685074613),(1643,1062963870932803631),(1645,63779392733266),(1646,114856808354507317928738876),(1647,102816619479187),(1648,1612416766616059942),(1651,8486322025257252274310),(1652,896312544523829383),(1653,9187564045424129581225),(1654,797232803033186448),(1655,1085495067303846033),(1656,9187564043217320501280),(1657,1085496168560664777),(1658,8633913992245169733770),(1659,594277112915047836308685979664),(1660,1121530462130856089),(1662,4746653366473757432139193024839814),(1664,1085496716772638891),(1665,3691380761),(1666,114363102445743),(1667,1121515068766748853),(1668,842273196279382070),(1673,777501306706093033125370069039),(1676,968388282986668167),(1677,891425031574052344718489354278),(1679,1121523865061097589),(1682,9150670557827942441133),(1687,136354072559709),(1688,113263389532298),(1689,136353804386393),(1690,62129588420650),(1691,8855495627750747005067),(1692,69823804979453883109982342),(1693,963883580156223566),(1694,114363102257227),(1695,8633913992245169840270),(1696,120407731691654),(1697,9187564043223428407462),(1698,927827294809686048),(1700,1035948325248549011),(1701,3367548648892260790728930442054176270729756678),(1703,96768768655499),(1707,576949579437753854169768378502),(1710,1121528814071316649),(1713,1080977172481056822),(1714,827016490278240978391219429393),(1716,128106460790951),(1717,927827294809628700),(1720,108202698242195238399959087),(1725,62126366777376),(1727,11806461172968749006865),(1729,4746653365566915461945481910894726),(1730,579425459663930110099156189318),(1732,1116994972370288697),(1733,101167351988371),(1735,12987489725865894608913),(1736,828762946549137542),(1737,828762948495360138),(1738,136904768463029),(1739,136904768413877),(1741,50032946708506),(1744,8671005660219421343883),(1745,932346290217803914),(1749,62871780364736984255660168),(1752,124806650757288),(1756,106394622638973023098208288),(1757,1117012562409136157),(1759,1116992770998689846),(1760,544997681010171936),(1762,517946946456313882),(1765,8855401038960740999249),(1770,4464630030378300047392),(1771,62129588265008),(1773,1053941280395296874),(1775,106394622693045905977901088),(1777,75264524642109965081100456),(1780,8633913996085943459883),(1781,6862873409089941487648),(1782,8043483057952845250653),(1783,5756041755717075517473),(1787,9150620988537844391975),(1788,1085495067438088337),(1789,1441214007192444960),(1790,11437373171306787553299),(1791,108211921663782136115421222),(1794,747786514375157185341655736334),(1795,132502896590993),(1797,413),(1798,1824012830908153922),(1799,30789479956497),(1800,62128313196576),(1801,14698127513),(1803,747805852612901954708832616486),(1805,1837523629790265410),(1807,96218006110353),(1808,4237277715955412646778460564567175162835099682),(1810,1585329197348552721),(1811,932341891634380939),(1812,8523413693231168536719),(1814,932345739991900206),(1815,27808651491857247890653213),(1817,1121530463808970936),(1818,8486322025807343861928),(1820,500915584819723041118006952914951292125218),(1823,70730646931628243549544618),(1826,549957784193497929607120731413282958934050),(1828,15052993573043099418649),(1830,120407060521102),(1832,4026990624),(1833,3959881760),(1834,127005942538286),(1836,4026925088),(1837,11878760480),(1838,432),(1839,3758489632),(1840,11878727712),(1841,11806956639300933353504),(1842,32989308665882),(1844,11843327642267988451354),(1846,1855545174051389472),(1847,9187564045425673085073),(1848,7870322672225898957079418149060642),(1849,1053939631262097546),(1850,108807751488355204078362664),(1851,1441182120080048145),(1852,932341341543014539),(1854,208914994651196),(1856,113260167282749),(1857,108202661326189092844003375),(1858,1121528813870096557),(1859,932341341542989959),(1860,1035907085978181711),(1861,1585317101915709472),(1863,15975704552955713945614),(1864,1121528813870252205),(1865,12550643857),(1866,1121528812259319953),(1867,1058442131310518414),(1868,842269349196734606),(1869,981863889644429391),(1870,1121530462130839705),(1872,12618550336945597931607),(1873,777497074875149279111913291823),(1874,9187564045425672847533),(1875,1116992772810154000),(1876,96723215973965194959642656),(1877,1558304301049831450),(1878,119856431865872),(1879,995410430440046736),(1880,297137347494716231541116469282),(1881,15089981642829000548386),(1882,127005942538409),(1883,9187559539076192723097),(1884,206716307021912),(1886,12282282041),(1888,1121528813870317752),(1891,71946493676244855658828510660783128590),(1893,353),(1895,66526628208720),(1897,1693419987324821559),(1899,1080992567254687822),(1901,132502896615563),(1902,66498779238544706291048588),(1905,684626314170916880),(1906,113260167282721),(1907,111829881506892948957519927),(1908,4026990640),(1909,128657491050589),(1911,108203104088588605979025455),(1913,9150639005135377129515),(1914,8855491099955487432747),(1917,131951596797985),(1918,981883686357368922),(1919,8855473096552094556231),(1920,614090803521155593098198638624),(1921,1116994972370542650),(1922,846779546229489707),(1923,136349911810141),(1924,113260167405646),(1925,131951865233501),(1926,481917599077490714),(1927,1035911484024758359),(1929,9150666037728257966112),(1930,4169360520860974448654),(1931,1441214006319906845),(1932,8486470663288825249975),(1937,66499000698579723998519450),(1938,136901480038569),(1941,1035937327380496551),(1942,12349530272),(1943,202317723688977),(1945,1441218405171912736),(1946,1080981568514555993),(1947,517964540790104090),(1948,1080972771884908625),(1949,963872585039945786),(1950,119860592615502),(1951,1040432681274572938),(1955,1040432681274458250),(1956,12765664862997775466522),(1957,100616052555921),(1959,9150512881256066572303),(1962,1558330689396105298),(1963,842273747645841542),(1964,74962256293718160435437736),(1966,584378731421040985658298343599),(1967,8855274888140710928435),(1970,1117024663345430617),(1971,1117010367815032890),(1974,12765664863547799822362),(1975,13960339595),(1976,12322934004626561294350),(1977,103367400792108542871592982),(1978,1360149213027319846),(1979,96217066496033),(1981,102264782405665),(1984,62129386946608),(1985,927825094242844729),(1992,63779258589244),(1994,62126165450784),(1996,1085497266461343889),(1998,1657386792460615727),(1999,193520154116128),(2002,13892968608),(2003,1585329197348937760),(2005,1585329197415661585),(2006,2312442300355490579888528234397719),(2007,1585329197147611168),(2009,32438747373585),(2010,1585333595462623264),(2011,120407060586638),(2013,8855491099951259574315),(2014,118761685672083),(2015,113810862383150),(2016,277330306866150144393750110242),(2018,10537279623),(2020,1080959577744703520),(2021,123323420558928413895180320),(2023,517963990832963606),(2024,13208697519719769235526),(2025,481918149437284378),(2026,981868287690743863),(2030,136349106503713),(2031,1116981226327212048),(2032,702645112874147868),(2033,1121528812863561843),(2035,3800385095994014294027),(2036,1121528813870227632),(2037,11807033183452638183479),(2038,481917599413043247),(2040,10470228001),(2041,8634112156672665083962),(2042,66526292607008),(2043,91277847448039477437923375),(2044,1932087675817869326),(2045,32342566095827116572925966),(2047,1058459725174530187),(2048,66526561099856),(2050,12618550290764498919494),(2051,126454307012669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2523580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x244c0378c4f083d 0x15644c9441f8702 0x5b420f852f1436 0x95c46c89890f06) (w 0x95e1c089130246 0x95c037832f10b1 0xf8a197c03b1262 0x95e19788d904ae)) (q (w 0x115c1ae83611339 0x18c06f85070a16 0x21d44e281691322 0x1c48980a11d26) (w 0xec03788590016 0x400a813502c6 0x95c477899b02ca 0x5a404781a682d3))) (q (q (w 0x4d40b1806f10b2 0x266c0b28001002a 0x9720b4c25711de 0x3944399834d1e0a) (w 0xc040d581a79cba 0x23641598a7919be 0x540b2806d02d2 0x4d4000899b02c6)) (q (w 0x2e82000c25711de 0x3cd401d89311df6 0x2ac2000c06f0002 0x29427c403b814a) (w 0xe052800280df 0x1daa0b4c0a50dbd 0x29439c4257814a 0xd76052876e865f)))) (q (q (q (w 0x1b5a1b0c0a50da5 0x29463b4381814a 0x107e05287bc87c7 0xeb226ec0a51881) (w 0x2944ca43ad814a 0x15660528e0c89f3 0x386a2bcc0a51a95 0x29455646d3814a)) (q (w 0x1b7e0528e208daf 0x46a384c0a5186d 0x29436c411b814a 0x12de05284b68db3) (w 0x3b1a39cc0a51c91 0x294287476b814a 0xb3605282cc8a1f 0x3f2a071c0a501c5))) (q (q (w 0x2943b2476f814a 0x21605280848ecb 0x4ba081c0a50205 0x2943e4412f814a) (w 0x29605285468f37 0x2120b5c16b10e9 0x2e940ec40858b36 0x30ac1d48b8a83b3)) (q (w 0x1ef60e886668a8f 0x235c46386e71045 0x156c54c46e791b2 0x353c6b488ae8f8f) (w 0x23b479989568f93 0x268c419489791ae 0x2f2a456c835170e 0x1ac417e85c70356))))) (q (q (q (q (w 0x22ce1b0832e9163 0x22f613a807704b1 0x2f2a464c1cd1a85 0xf5c16646a58d4a) (w 0xf8e07c84df07c6 0x1f540f4834f1c71 0x382c7c08e5f1cb2 0x1a7c32b82ec89bf)) (q (w 0x4944d342ed8612 0x27442446578272 0x16d404b48498bba 0x237e137825a91a7) (w 0xce2044c0891381 0x1bea474c377157e 0x23d613582fd03e6 0xce226cc3f509b1))) (q (q (w 0xde247bc337008a 0x27c41448f99cd2 0x15243ca48fb811a 0x23f627b8b728f2b) (w 0x40e1b281031cb1 0x262247fc1ab1345 0x2362480c3a31ff2 0xf4c75849059ebe)) (q (w 0xdec7d782c507a7 0x24363ab87a506f2 0x15fa2d6c5ad0cb9 0x13545e8491593de) (w 0x64c0db49239fd2 0xb3c58141938bba 0x3c0c3f98846836f 0x30e434e42cf91e6)))) (q (q (q (w 0x24ae7ea88ce8fe7 0x18fc31e82371219 0x18f66358e54846f 0x2d4c61d85491125) (w 0x1b6a49ec9f91d5a 0x81432e83610b3e 0x25060c282a103fe 0x2ea40ff82050dad)) (q (w 0x1b5e72e86eb0672 0x6524a4c3b70729 0x25b419949598ab2 0x2db2199c9890f3e) (w 0x31542438bd3057e 0x384c0b2815d022a 0x13ca15fc0870e02 0x20ca1d4c4f10752))) (q (q (w 0xafc0b0495d82ea 0x21c07e42bf82ca 0x52043c2bf0ee6 0x7cc38e42bf99ea) (w 0x26620f9c26b04da 0x32a4380815b0102 0x257e0b28a4f010e 0x257c09d81291331)) (q (w 0x257e0438165149e 0x39140b481b30e6d 0x3ae458c8a7b0b52 0x21c27a85190ff6) (w 0x39743a18e0b0fe2 0x81400a88130fc6 0xa842db818503fe 0x3740638115067a)))))) (q (q (q (q (q (w 0x1fee00a895f027e 0x1ccc21f80c504b5 0x19c4c48e5d0f06 0x72408583970e5a) (w 0x362c5a784f30356 0x1fec30582ad1366 0x2b7400a87fd02ca 0x13b41fe8ee500da)) (q (w 0x257c09f80dd011e 0x32ea033cff10e02 0x26243c1844107e2 0x19c12584f3072e) (w 0x1c04036808f1dca 0x257c529813f01ba 0x3164d38dc480cf 0x5740b2806702c1))) (q (q (w 0x2040b0406782ca 0x59438080670217 0x542db88aa80cf 0x5cc7bb87b10d66) (w 0x5844fc8115141a 0x182c043816502ba 0x1eda156c0670a5e 0x382c2e3878d0faa)) (q (w 0x18543eb86a91bc6 0x6340cd86130656 0xd425084cb0322 0x434087801509da) (w 0x2b74455851301de 0x102c297808702ca 0x257c156842b071e 0x2cec0338b5300ce)))) (q (q (q (w 0x23c3b9403582ca 0x39609180e4821b 0x224c051893d0665 0x59403280e51116) (w 0x3712051c08716a6 0x182c4af80a306aa 0x19407288850a5e 0x4340438b5302ca)) (q (w 0x1ec2032c16518e2 0x184c15083550f72 0x27e40c8818d110a 0x19421281410862) (w 0x5942158add002a 0x2d4c297860b010e 0x196033895f021a 0x59444280e51ef5))) (q (q (w 0x39659683948147 0x316454f84170de9 0xd5436e8b7113ba 0x1d0c175829b0a92) (w 0x6d47058e5d0eae 0x121c08987710602 0xe541fe83b707be 0x2b7400a855f01ca)) (q (w 0x224c0c0888b0856 0x257c043816502da 0x2d4c086852f0c16 0x1e7405787a881cb) (w 0x3944428f7b0146 0xd45a9808702ca 0x1942b0806500ce 0x122a01ac03512be))))) (q (q (q (q (w 0x594335808702da 0x5201ac067006a 0x43c640659c0e 0x28e048801480cf) (w 0x52057c6e306b9 0x1b440ae40e5851e 0xd601a808702ca 0x1ec435c87d70495)) (q (w 0x30fc3b88563040e 0x10fa043c9f9110a 0x118c70884df0796 0x26243c18dc104ee) (w 0x122479987ac821b 0x1e340cd81970332 0x1b47058757021a 0x5404385a9015a))) (q (q (w 0x6044428a23006a 0x27e45a98b3b1116 0x1a6429781791876 0x13ca043ce9302f2) (w 0x103a056c4f10b46 0xcda086c0590a76 0x1b6c73881ff05ca 0xc0c1b7876b0fb2)) (q (w 0x43e3998373060a 0x30840b787d310e5 0x4ca089c1651536 0x2dc20a0c99318ce) (w 0x744d1416d9596 0x11c5a3401b8036 0xa2400a401d808a 0x84e1098014808b)))) (q (q (q (w 0x18f2075c0eb0029 0x314400a42ad84ae 0xede1aa80de8667 0x23521efc7291269) (w 0xff646588cf102e 0x6fa02fc35500bd 0xd441bc41bf86a2 0x105e29f8f9e881f)) (q (w 0x1b9451082ed09c5 0xd5473142ed92fe 0x10c63ca88e4884b 0x292220cc8d0911) (w 0x203c1e483590ec6 0x26245b589930f2e 0x11541378b7e814b 0x7843c4832e86b3))) (q (q (w 0x28041eb855308ba 0x20545b589931442 0x3f3c33e43c99026 0xff440980f71442) (w 0x132e664801487fb 0x8a226fcb790029 0xbb41ef422986da 0x20447ac42ed9442)) (q (w 0x138e2ee85fa87bf 0x144e4728f671741 0x251229fc8171d35 0x38444a642898512) (w 0x241438c455f921e 0x264a2b0cb8f0fc2 0x1d5c0e245a388da 0x7165c78a091c16))))))) (q (q (q (q (q (q (w 0x60c12e45fb9af6 0x244c6463d830a 0x47608e862c8013 0xb62316c1f31605) (w 0xc8c58142d986aa 0x235c3d588d88cd7 0x19f646588c710c6 0x231c46b82d911b1)) (q (w 0x245a34cc8d110fe 0x7a368c8871f6a 0x9c444a401f8e36 0x1de41038e5d0deb) (w 0xa64175471986aa 0x9747dd825a8e37 0x7340db862c8ec7 0x59e18b81668c5b))) (q (q (w 0x23b23cac3630fe5 0xd5457547a99d56 0x1d9c3ff47ab91ba 0x213c5258bde8fa7) (w 0x277c15347e1926a 0x245c79988ca8fe7 0x2e045b447fb91c2 0x1f4c48b480f91e6)) (q (w 0x24162a483ac9157 0x3e7a49ec18b16f9 0x1d6c34d49459ece 0x191c13785c719a6) (w 0x1a6a323c6770c96 0x1d844bf8cd31706 0x1854365880b100e 0x191e33b83550c8e)))) (q (q (q (w 0xad400a81cd0fa5 0x24d449884631c22 0x11c44eb469b9212 0x30ac7b3475b8506) (w 0x30ac15347d389ea 0x18fa403c4f509fa 0x52405c463121a 0x151412b462d8c5a)) (q (w 0x31fc21d4545832a 0x166c2ce863a8877 0x257e37182cc921b 0x258622b85570afd) (w 0xc3c37187390edd 0x156c5d5430f92c2 0x1c9239cc865134e 0xd7c3ca472582d2))) (q (q (w 0x203c72887f10a12 0x19dc5c088831c16 0x1f54405479591e6 0x22ac75e87909017) (w 0x1e4648b8913039a 0x7a1efc3df0029 0x22ae1a8834f0502 0x103e3ab840f1015)) (q (w 0x1b467da86d112b5 0x16e52d805b19e9 0x1e5646387951809 0x1f6e2cd859d0fb5) (w 0x1dba455c8ab0c55 0x25845d1835d0a0a 0x12962528f2292cf 0x225613882071129))))) (q (q (q (q (w 0x25ae0c18f751141 0x96a3c5c78b0029 0xd5437a497384ee 0x24fc77a86f58ef2) (w 0xeca4bace5d11de 0xc241c240918122 0x3743eb43b39786 0x38ba4becb1901ea)) (q (w 0x54a4bfc54b06a6 0x165c06040ef81de 0x124614184909303 0x30141848dc11155) (w 0x24dc44c88d50542 0x1b947058757129a 0xfec20e46e59026 0x3fd44c884b50a12))) (q (q (w 0x10d422a84771326 0x14142848708883b 0x20042a487eb1742 0x1ae447244779c16) (w 0x80c30e85fe8a0b 0x1c265cc86d28c3b 0x80e10182350bfd 0x8d630a875906ed)) (q (w 0x1142136c26d0029 0xabc0f945ff8b4a 0x7ce0e58ac105fa 0x233c46b85c11195) (w 0xbe0178014855f 0x17062cf859d0d95 0x3b023acc3f11201 0x189426a88491526)))) (q (q (q (w 0x22ae7488b7f17d2 0x2dfc760809d1525 0x17745e68787183a 0x101c19286aa8f0f) (w 0x24de140837a9203 0x23824c3c7eb11c9 0xc1449b496992d2 0x265618e8b66926f)) (q (w 0x3e4466885c70285 0x1bea0a1c355136a 0x192a145ce970516 0x145422546fb829a) (w 0x21842764999899e 0x21867f4892309aa 0x334413783010325 0x171c352492399a6))) (q (q (w 0x145628a8fe28d4b 0x334430e81e5061d 0x2daa4d7c5870ef2 0x382c400875709c2) (w 0x26de1908c1e9363 0xc0433a823516b1 0x3b045e8809d06aa 0x24ec0e24235825a)) (q (w 0x26e633a8a309277 0x382c3ea82371cb1 0x19942438c32846f 0x34d444e466589da) (w 0x1c220c4c1850312 0x1a1c19447098592 0xa3e2ee828f0902 0x12062c08f9f0e5d)))))) (q (q (q (q (q (w 0x13b4278849d1291 0x10a62148152893b 0x108a343c1911279 0x108e2d48c2b0a22) (w 0x44a288c61b17c1 0x105425c493d939e 0x23646f48d34882b 0x339a25ccaef11ae)) (q (w 0x107a4a4c45319d2 0x14242d149bb88d2 0x23947b988e08b47 0xe0437949cb91d6) (w 0xe0600c807d80fa 0x1bce07d8c071dcd 0x27ec5b58fb50fe5 0x34f45a247f39312))) (q (q (w 0x2736472898708aa 0x2dc223bc67708ed 0x389465249d1891e 0x389441d49d3970e) (w 0x2ba45d08f6509fa 0x382c3ea898913f6 0x25164a288e493ab 0x23944128e2511dd)) (q (w 0x23bc23887ee93af 0x1f6c65147ef904a 0x13dc23188870746 0x25a44c349d989f6) (w 0x3ec07c88fc93bf 0x272c22e8ba116e2 0x26243cb88e1130e 0x204c3f1848f173e)))) (q (q (q (w 0x1f7e3ef87ac93cf 0x1b4469784fd0901 0x14c608a853093df 0x26d635485c71369) (w 0x19d466d843b01a9 0xf1c1978789136a 0x13d425e83fb0cca 0x3fcc2588969110e)) (q (w 0x27ec3c188e711de 0x1f2c40987e31312 0x47206ac4db171e 0xf8c1eb83f50036) (w 0x258c7b8888709f6 0x23bc25889690746 0x27ec3c188e711d6 0x204c3dd87f91312))) (q (q (w 0x4760fa87de8037 0xcbe48b8f3d1f69 0x25a4397810510e9 0x1e7c56a8991110e) (w 0x3974375898913f6 0x10b21f1ce0b1002 0x2e841e443f59e06 0x13d461589708793)) (q (w 0x108e3ba842287f7 0x117a21dc55b13fd 0x23bc412886508e2 0x19962c486608963) (w 0x156c1ad8cb5174d 0x2b521adce0b1002 0x26244fd857d0d72 0x21947818ba68e5f))))) (q (q (q (q (w 0x238478181708eeb 0x21a23c4c847104a 0x20f440e8a3d02e2 0x2384232845e8fbf) (w 0x36e24b1c82510ca 0x34ca3efc7df0ab6 0x16b434e43fb87f6 0x16b6150867712de)) (q (w 0x24d2038c0711075 0x1ca24b8c8f3131e 0x1ecc0378b6905ce 0xa1c15588db0b12) (w 0x23bc47988e50cee 0x74a037c9890f2e 0x87400a41d3849e 0x85e10b8014843b))) (q (q (w 0x520e5c1cb0029 0x70c00a41cf839e 0x26604c80148387 0x52050c24f0141) (w 0x9ac00a426784ce 0xa1e146801484d7 0xa52111c24f0445 0x86400a428d849e)) (q (w 0x7360e680148433 0x52049c0930029 0x99400a408d811a 0x98e131801484cb) (w 0x5204fc09f0029 0x93c0ea426184c2 0xa565a4801483ab 0x32aa155cb0b0029)))) (q (q (q (w 0x296400a42e7849e 0x1ece63780148e53 0x2d2a34ac24f0d29 0x2a3400a498f849e) (w 0x27a64f48014936b 0x25ea4f8cd250029 0x93c339497b849e 0x27de1278d388ce7)) (q (w 0x5245dc8bb0029 0x22fc00a49fd942e 0x26f64de8014917f 0x522d3c5a70029) (w 0x364c00a49ff9492 0x28266d18014940f 0x520a5c24f0295 0x36ac00a4a0b9a0a))) (q (q (w 0x287652d8014942f 0x52510cd850029 0x27ac00a4a299aae 0x28be73c801493d7) (w 0x52518ce870029 0x93c3604a379d32 0x28e67ae80148d83 0x2d3a281c24f0a05)) (q (w 0x297c00a4a49849e 0x295e69b801494ab 0x52522ca450029 0x291c00a4a59984a) (w 0x296e1278c7a948f 0x520bec17d0029 0x317c00a4a5f9906 0x29a6608801494cf)))))))) (q (q (q (q (q (q (q (w 0x52535c24f19d9 0x2dbc00a46b58d6a 0x29de70f801494eb 0x226a53dc24f1e55) (w 0x3b6c00a489b849e 0x27ce4f9801494fb 0x52515ca2b0029 0x38d400a46398c72)) (q (w 0x2a0e56e80149503 0x52546c24f1ce5 0x331400a4a9395ee 0x2a5e5908014952b) (w 0x5254cce270029 0x286400a41c18382 0x2a6e1278fc89433 0x520ecc24f03b1))) (q (q (w 0x1cec00a40838106 0xd1612783448e77 0x52550cafd0029 0x7ac00a4aa39c7e) (w 0x17162e2801483d7 0x520ddc1bb0029 0x1a5c00a49c19382 0x2ee05d80148d2f)) (q (w 0x520d8c1b10029 0x1d400a42318462 0x17602e801480eb 0x522fbc5f70029) (w 0xaf400a407f80fe 0x19461278650857b 0x5216fc2df0029 0xbdc00a4aa59902)))) (q (q (q (w 0x16ae2d5801485ef 0x52152c2a50029 0x15cc00a421f843e 0x27604e80148ae7) (w 0x52555cbcf0029 0x85400a42898512 0x2ab67ff8014842b 0x5212fc25f0029)) (q (w 0x12bc00a41f583ea 0x19c63388014895f 0x521a0c3410029 0x34fc00a4ab19eee) (w 0x1e9e3d38014956b 0x1bb22fec5fd0029 0x1cc00a424f849e 0xdf61be801480e7))) (q (q (w 0x52376c7c90029 0x232400a47c99092 0x19ae33580149093 0x52271c4e30029) (w 0x22400a48c991ea 0x6de0db80148113 0x5247acfa50029 0x23ec00a44418882)) (q (w 0xdae1b5801491f7 0x52145c28b0029 0x47400a49b7936e 0x16e02d8014823b) (w 0x5255bcb090029 0xa3c00a49499292 0x1e463c88014851f 0x5211ac2350029))))) (q (q (q (q (w 0x24400a49cd939a 0x560f980148123 0xe520f9c0351761 0x9c1ab45e78bce) (w 0x2546d040278186 0xc3627f830c8187 0x1182004cdb10011 0x1221abc5851dce)) (q (w 0x118627a84ff1856 0x160208dc11b0329 0x5dc0bc8f3912ee 0x9bc1358161005a) (w 0xdee3ab87a506f6 0xe46475839111dd 0x27fa55cc17711e9 0x2a0c4124abd822a))) (q (q (w 0x7cc3ad8f031b82 0x23ac1c88e0b1086 0xb8c5c088f311de 0x382c1bd887a8723) (w 0x2ac44f4437b8132 0x2a0c461870113f2 0x5ce0b281730d66 0x396255fc1fd1f7d)) (q (w 0x11543f54ac1869a 0xc247298390958f 0x2b360b288f49597 0x7cc27e83e50495) (w 0x92a1f2cacb0612 0x256c4a385f30bf6 0x81400983609597 0x37f47ba8e710f5a)))) (q (q (q (w 0x23c0da8a9f0f3a 0x251c45480c31572 0x37f40874ad192a2 0x1e7408e81b5153e) (w 0x2b4448b8f7100da 0x7cc7ee816f10f2 0x3fac5658165006a 0x1ccc3a186eb0f06)) (q (w 0x39744c483550eae 0x251c4ad89511c16 0xb8c1f288f31152 0x17bc3068648823b) (w 0x103401681c3052a 0x220413589ff0c86 0x3014728826f134e 0x70e04f8309023a))) (q (q (w 0x269c20280871289 0x382c728847d0f4a 0x10d470788251566 0xc2408e81c31ca6) (w 0x4cc0438f668387 0x4c413f85d1104a 0x39443d289a712ce 0x23ac4708c051c16)) (q (w 0xf96184888311ce 0xf94202c3091ca5 0x1b42b141c38386 0xcd608a833502b6) (w 0x3ba21f2c1f502e5 0x334154836304e2 0x1744341873705de 0x4cc5b4899f0e86)))))) (q (q (q (q (q (w 0x239c47581b51cba 0x1b5a2f7c3091106 0xbbc07d8335866a 0x39743a181b50e6e) (w 0x18361848ee904e6 0xf443b4900103c1 0x226461c8c6b079a 0x1a0434182710c1a)) (q (w 0x267c77487970b36 0x13f44c4813316d2 0x17bc306c3550612 0x7cc27e81650c62) (w 0xb8c08e81c307ca 0x19264fc87008387 0x251c2f981c50495 0x70c17188f307ca))) (q (q (w 0x9ec237895887cb 0x1b5e3bc899316d6 0x24d441d808d1f6d 0x2e9c5d086d710f2) (w 0x10fa44cc9471152 0x8448b85b31cea 0x32c1298aaf0aa2 0x1efc17888f7022a)) (q (w 0x346c2c582a11b8a 0x9c438b870f0f86 0x3aa418283031ce2 0x22a41718e510ef2) (w 0x382c3ab8355128e 0x397437587430e66 0x204c3dd89890f06 0x3ec13983348043)))) (q (q (q (w 0x1d0c1778ee905d6 0x4c3d642539cba 0x814061879d00fa 0x289c262891700da) (w 0x21e41298373021e 0x3f740b781751bfa 0x840b2803503e6 0x1d5c3a186eb1fd6)) (q (w 0xf946fb8e0b1cba 0x22a44a3895106aa 0x47431881c311e6 0x1e32010c5f305c6) (w 0x2a0c423410f9186 0x20940d582ef01ee 0x397c137828304d6 0x15e208ece5d0e86))) (q (q (w 0xbc46fe818501f6 0x70e19881b5137e 0x289c4df804109d5 0x1972198c88311d6) (w 0x1c9219ac59f0b32 0x6141158211019a 0xbac17780410032 0x6d451389bf12de)) (q (w 0x209200cc277153e 0x397c08e8283011a 0x24dc18183308083 0x23bc05c82770bbe) (w 0x1ccc705875711ce 0x171c68f411d9cba 0xe5c24385b30936 0x204c3dd84f109da))))) (q (q (q (q (w 0xcc625a850e8423 0xa0c1f2c0871049 0x10472f88650092 0x382c3ab82e316ee) (w 0x12c40bd88f48083 0x1ae44ef443f9572 0x1041838847087e 0x2ae44d3443f91de)) (q (w 0xcd42f981c48963 0x12d615088130fc6 0xcd40e2443f887e 0x84628c8210838b) (w 0x2164275c1150aa1 0xd541db8a9b1b8a 0x15e62f9811d1af6 0x1b7421d85490241))) (q (q (w 0xc0c37f86230196 0x3f9c6e2827104e6 0x334473882f112c2 0x329448983550ef2) (w 0x15e46bd88a1129a 0x1ccc3a187e3066a 0xa843ab87a51002 0x4747058e5d1026)) (q (w 0x4762f982e3087e 0xdf22bcc3eb1879 0x5d44618825141a 0xa922c5c1650ffa) (w 0x59404f89f3022a 0xd546388dc4854b 0x4742c5870f82ca 0x221428b80328e4b)))) (q (q (q (w 0x1372019c0c312f2 0x35c45e08cc70b96 0x1e7401988e112d2 0xc141818a2700da) (w 0x6413b88250602 0x3dec3fe88ef02ea 0x5942f9888311d6 0x1d5c08e81f3006a)) (q (w 0x1ccc70587d50f4a 0x204c3dd8e5d0e86 0x199200cc0210e4a 0x1b6c1b087b50926) (w 0x1c3c00c40338dc6 0x23dc1b04019823a 0x39c41788dfd01f6 0x124e08a8102823b))) (q (q (w 0x92a26ec6230db9 0x2af44e640198032 0x172e4c4879f0d72 0x12842d985c70c3d) (w 0x13c42768885072e 0x188e40987bb0e6a 0x123c79b84f702d9 0x13d43fa86230092)) (q (w 0x15245d08455079e 0x1ae40da88e5130e 0xb8c47388eb0b96 0x5b601084350be6) (w 0x204c3f182a10389 0x172e1ad8120838b 0x1d5c2a484e11741 0x172c270ce0b1002))))))) (q (q (q (q (q (q (w 0xbc437f80cb0b97 0x23dc0c282510db6 0x9cc18083031b8a 0x33441aa87bf04e2) (w 0xa8419a81c50ef2 0x382c3ab85f302da 0x1f8c72e86eb0e86 0x5b612580211026)) (q (w 0x26fc16283050385 0x1d0c3998e591cbe 0x28e432541c39cba 0x188e312847507fe) (w 0x14d22fec0450bf9 0x1d244fd87571002 0x3dc21845358ea2 0xb8c02488471e76))) (q (q (w 0x14442f386b08863 0x274447245e78a2e 0x20945598c148ccb 0x10d4332817507d6) (w 0x5b435c870f03e6 0x258a0b6c24b0032 0x287a36ece131506 0x19207bc30701ee)) (q (w 0x119441280e51a02 0x1ae4470898708aa 0x1dc2392c16d0032 0x1f0e0bb88c313f2) (w 0x5cc2f981c50e49 0x7d612582e303ea 0x3ec09080030e05 0x271c73288f701f2)))) (q (q (q (w 0xcc2001ce5d0dd6 0x13b44d3884d01be 0x13d44128515010e 0x2e84232845d0092) (w 0x23944c3896113ce 0x1a4c17188e711c2 0x172a198ce0b0f4a 0x31ac17880cb0e0a)) (q (w 0x61410282511b8a 0xd543bc83010606 0xa8419a8cd10f7e 0x1d0c70587570662) (w 0xcc640987e31cba 0xcc2381c0fb0091 0x64010816d0d72 0x1b6479b401983ea))) (q (q (w 0x15241f980fb01f2 0x238447286651396 0x5bc35c870f1106 0x640f989890f2e) (w 0x3a0c470401982da 0x64125402191d6 0x5b627e80a48033 0xd3c0ee8183003d)) (q (w 0x394472f896f06a2 0x1f8c19a8e5d0e86 0x2a6200fc2a11026 0x16410e82ab0462) (w 0x17cc35c806e83bb 0x230c506406f8b52 0x14120fac1771522 0x8c60fa82cf0a92))))) (q (q (q (q (w 0x8c44d387c710c9 0xb8c4798b810cee 0x230c260815c8463 0x71411842cf82ee) (w 0x6c40b941c58be6 0x2a0c7f8423182ca 0x714118c2310e02 0x17dc1378374838b)) (q (w 0x370447743318ec2 0x256a1bac1c511e6 0x1d5c3aa45059af6 0x7141718dc11c16) (w 0xdd60e283750a0a 0xcf41b882550ed5 0x60c5d981151cca 0x1f8c07c896f066a))) (q (q (w 0x397440989c70e86 0x620c1c2a103e6 0x239c1ba81f300de 0x1bac3ae89dc80df) (w 0x9561aa87610e86 0x714184818300dd 0xdbc1fb406f86ea 0x1bc47982a10306)) (q (w 0x23ca037c1c506ea 0x642d482e30f2a 0xdd620283718c62 0xfde04386b912a9) (w 0xfdc2c487031281 0x1b8c17887b50196 0x9c4139830304a2 0x334c66887bf1076)))) (q (q (q (w 0xdd445487ab0e3e 0x1d0c37587e3066a 0x382c72e88130eae 0x17cc17183710542) (w 0x1bc0e280190b52 0x32e23e81e280df 0x1f9c3a488f70de5 0x287c12a875701f2)) (q (w 0x9461aa82a119a2 0x203a1b8c6df0afd 0xbc21bac0351ece 0x60a1fbc0fb0366) (w 0x7fc01945898612 0xc1418188f70067 0x22a40c183550f7e 0x1f8c1fb83350b12))) (q (q (w 0x397440987430dd6 0xdd415081f30be6 0x71400c85a905c6 0x1004470406f80de) (w 0x13dc36f41c591de 0x1de4728880109f6 0xd547058ba10fd6 0x20041b8837886eb)) (q (w 0x46a1b8c7570f4a 0xfdc19b833903fe 0x92a08dc73f0e92 0x3a8429c406f80de) (w 0x332c5e243338666 0x9dc11b43398bca 0x220c47788e112d2 0x16266bd89128803)))))) (q (q (q (q (q (w 0xe0a2f2c13713fd 0x39424143838bc6 0x178e5f48b59071a 0x1ab22fbc2a50969) (w 0x1f7419286b10706 0x30bc42385170666 0x23944108049091e 0x1ae400c806f05c6)) (q (w 0x20c2dd86128667 0x8745178409155a 0x17dc3cb83328107 0x145c74e43339312) (w 0x102c02c8a448707 0x102e25a89de80b3 0x38a22fbc3330d72 0xcf408a815f04ca))) (q (q (w 0x16602c861303fa 0xd5c5e98a831551 0x6440987e300b2 0xd40b2862f0d72) (w 0xccc2fb858b03e6 0x211c258837880b3 0xa0c3d783070ec2 0x20942a489d70922)) (q (w 0x23e2199c8ef11ca 0x20b41aa8283157a 0x187c3cb900486f3 0x9ac19b8d690ea2) (w 0x297c309829703fa 0x16ec1364297872e 0xde41aa82970c1e 0x12404186710002)))) (q (q (q (w 0x27c14a84230dc2 0x1bc17183330542 0x2adc3d9838f0d72 0x20e00c805907fe) (w 0xa5607e8ab90e01 0x16602c87b30106 0x2f4c1be81151cc9 0xb42041ca5306aa)) (q (w 0xa840f980831852 0x1ae402c840b0b16 0x2acc3ce888480b3 0x11c43fa8a87104a) (w 0x177c3f589a708aa 0x10d400c88ef11ca 0xcd42fd8930852f 0xb4615088130fc6))) (q (q (w 0xdc2199c5f309c2 0x13ec18183050236 0xa841d684f704a2 0xa5a08dc54906aa) (w 0x3cda128c06f0666 0x5d42a48ab313b6 0x7cc0b2843511ca 0x23dc0c28032852f)) (q (w 0xdbc1818305066e 0x1f8c1fb83350306 0x397440987430dd6 0xa5c019c2a103e6) (w 0x642d485f304a2 0x9cc18184dc84a3 0x9542a488a103fe 0x35ec74587bf0ef2))))) (q (q (q (q (w 0x277c150858905a2 0x382c3d28e5d0be6 0x6b42ec42d184a2 0x95c39387c51c2e) (w 0xfb431084fb059a 0x2f04663857b1f02 0x25a433282770a92 0xcc47788e511c2)) (q (w 0xb4401a81f30bd6 0x1e943ea87330fc6 0x9447058e5d1026 0x642d485f300b2) (w 0x16635c806f0d26 0x145c76085390805 0x20c43c086b90862 0x95e00c806f00b2))) (q (q (w 0x642718295096a 0x53a14ac06f00b2 0x2dfc26b8153016e 0xe5404e8bd10f92) (w 0x2de28a899909aa 0x9bc27a85190d41 0x2dc1c78fe90c3e 0x1d044d3834d0bba)) (q (w 0x2745bf40b78a92 0x261c5d0845509ea 0x183c257409d91ca 0x269c05b8a0d14ce) (w 0x1f2205bc5490e82 0x10c45d08a8309ea 0x1ae417188e5016e 0xa5400c806f00b2)))) (q (q (q (w 0x53e2a48cf0816f 0x16047ea83310f5d 0x1f2422a84f50a32 0x3b2198c0871156) (w 0x5dc21780ed9b2a 0x213c5f485e30882 0xb5407b86050c1e 0x150c56a83310092)) (q (w 0x17741718cf1029e 0x1ae400c80b706aa 0x2de14a806f00b2 0x10bc07e80ed0e01) (w 0x194220838d1d5e 0x18143078be90bc6 0x2dc0b2803505aa 0x6402c85dd052a))) (q (q (w 0xc9424440b780de 0x3b628b8ec10a72 0x213c428883f0235 0x95c02480ed01ee) (w 0xb8c21a88310f02 0x16435c85a90be6 0x46e05b801900de 0x29c7608403108d)) (q (w 0xd8c22a84f50fca 0x1d044c88b6b06be 0x239c47288e10a92 0x1d5c49140a79106) (w 0x46c05382579c16 0x16435c806f0032 0x39bc41240a7816e 0x3b67bd817501da))))))))) (q (q (q (q (q (q (q (q (w 0x3b42d485f30065 0x6402c80b7014e 0x27c211405980de 0x10fc35c8250814f) (w 0xc043b0824c816f 0x145c2bf8ec10f5e 0x1ae447284310a92 0x115441887810c4e)) (q (w 0x3a9411d82451d22 0x16400c806f016e 0x213c0778ad481db 0x23e408a8cf1029e) (w 0x133c076835501ee 0x169413782450092 0x3a947428831071a 0xb8c05b86b91d22))) (q (q (w 0x2de02c801900de 0x1df41ae83cb0085 0x1ae4168840a8087 0x1cc471940ed816e) (w 0x9bc148822d092a 0x2dc0768e911d4a 0x1640d1801900de 0x2dc152858a816f)) (q (w 0x3f476e870081db 0x169423e8245099e 0x3a447528e85071a 0x6403780ed04a2) (w 0x1ae405b816500b2 0x14b41ab857881db 0xd542a4848f0d9e 0x20c400879f0fc6)))) (q (q (q (w 0x7cc70589891026 0x6410b858b0542 0x20e35c80b700b2 0x161408f82a30cc1) (w 0x171c16682e70e0e 0x18fc1f683f31eda 0x5bc2a4848f0af6 0x23844b4866504ee)) (q (w 0xcc2f588ef11ca 0x1e943ea879f0fc6 0x20c70589891026 0x642d485f305c6) (w 0x7cc01a8059033a 0xce07686b9016e 0x125430f81071c65 0x3f4380822d02aa))) (q (q (w 0xe341488245099e 0x17747488ea51d0a 0x2dc0b280ed0066 0x6403780590346) (w 0x2e644ac40198496 0x6c06a80488067 0x6447682e311c2 0x7f41f5808d1292)) (q (w 0x3cbc16e8b7b104a 0x3fcc476839111de 0x382c3ea82e311d6 0x6e00c8b8f0f96) (w 0x2a8c0fe8abd0679 0x1be372895080b3 0x312041c0871435 0xe1205bc1150252))))) (q (q (q (q (w 0x1c8c1d9806f0b5a 0x1d0c70587f105c6 0x6440987e31cba 0x19fc019406f8542) (w 0x197430e8617038e 0x2e3c3e587d50b0e 0x204c3f182a1066a 0xce7058757126e)) (q (w 0xc0c642827d07a5 0x7c2af890f081e 0x382c3ea81890066 0x3062019c6931276) (w 0xa141b0876f079e 0x1b8c25d80d3133a 0x371418183050db6 0x2584330865d09b2))) (q (q (w 0x161c1aa8cd10406 0x22844a687791226 0x1e943ab806f0066 0x1f2c4c487831c16) (w 0x204c3f18335171e 0xa8405b89ff1276 0x162019c01b0032 0xcc00d801905c6)) (q (w 0x2b5408a837c80b3 0xd540e38ead1b8a 0x24ec70587d51e5e 0x1be00d80190066) (w 0x24c41f180830fd5 0xb8c03785611226 0x6401980591276 0x286c2b6401b8036)))) (q (q (q (w 0x223c3b9806d011a 0x204c3f189890f06 0x572019c2a1006a 0x162c47a8033016e) (w 0x6e00c801b02ca 0x1d5c315820b1b89 0x6472e86eb1c16 0xdb44b740338542)) (q (w 0xa843dc81b51fee 0x1be61485b680b3 0x1154036844d11c1 0x1d8c1cb83eb0872) (w 0x6d456f8b7b1f3a 0x23ac7f988ed11de 0x39743998e0b0faa 0x2e3c3e588130f76))) (q (q (w 0x254a041c01b0032 0x6c00c80b79af6 0x81c3df40c58106 0x7ca06ac2a101a7) (w 0x9541aa81b5023a 0x35444e894b018a 0x6c04182a1066a 0x1ccc3a186eb0fc6)) (q (w 0x6e00c8e5d1026 0x21e2041c397048d 0xcc5648353059e 0x3162d4801f0612) (w 0x13d4114808309e1 0x1e942318faf081e 0x192455840838612 0x277a076c08d02ca)))))) (q (q (q (q (q (w 0x29dc08a821b139a 0x2094423817b142a 0x1f540208f2f060e 0x23b44c4879f1c16) (w 0x482020c8ef0032 0x23ec063852b0106 0x65422d85ab0e0a 0xa0c0fe811504ce)) (q (w 0x371447b826f04fa 0x6241aa87790f7e 0xcd472e86eb1c16 0xc0c40987e30542) (w 0x116a00fc01f060a 0x1efc049826f03fa 0x7c000878d0ef2 0x15342d482a114ce))) (q (q (w 0x23ec3bb82f0803f 0x99c22d81ab00da 0x1efc137828303fa 0x1e0c72e87430ef2) (w 0x1e32041c2a11312 0x7f4550845b0126 0x43bc87bf04de 0xb8c00f80490106)) (q (w 0xa8400c801b0a9a 0x25aa00fc2310082 0xd8c1894083830a 0x370418180ef8c2e) (w 0x23bc13b89c30bbe 0x6c2d4888311da 0x7c70587d50eae 0x17ec4a940f78032)))) (q (q (q (w 0x204c3f182a1066a 0x7c00c80f701aa 0x1e742e1818a81ef 0x23c54382970b7e) (w 0x1ff40ba8269104a 0x115407b801b0a9a 0x9dc31d85c71f3a 0x382c3ea88ed0c2e)) (q (w 0x6e4778019003e 0x6407b80d30225 0x6e00d82a1003e 0x2daa00fc4bf0d09) (w 0xc14400812f083e 0x177c705846d08d2 0x370413b88a31f2a 0x239c441801b0c2e))) (q (q (w 0x104477801911da 0xe02069c58b0083 0xdbc17782eb019a 0x3e746eb857705b6) (w 0x6d451384c50412 0x34c13b888311d6 0x382c3ea817511de 0x644768e5d0e86)) (q (w 0x28342a840f78082 0x9a44518455150e 0x1ff40ba882501ee 0x10400c88ed1ef6) (w 0x10647780d304ee 0x1dc23385f90879 0x2092069c8bd1776 0x6c408740f795f2))))) (q (q (q (q (w 0xecc66841078002 0x641718e0b0eae 0x46e118810f8082 0x256a08ec2771fd9) (w 0x594020811d0c1a 0x46c087811303e6 0x47408d411f8032 0x43c02080190226)) (q (w 0x5a41e684c2823b 0xa7c1f08c39003a 0x9c41398fd318d6 0x5143df8ed30d3e) (w 0x256c7b28fed06aa 0x7cc01a811d127e 0x1fc44c48797040e 0x20c17183b30dd6))) (q (q (w 0x44c705811f0b52 0x39743998041021e 0x2f8a087c11b0032 0x186c2ae851b0946) (w 0xe842d940918122 0x29b4319894b0372 0xb642a9820f0f36 0x6240e3827d0f9e)) (q (w 0x204c3dd8e5d0dd6 0x20041aa85c10ef2 0x1d5c66883050606 0xb946ff411b9c16) (w 0x23dc31987b51296 0x46c3e783af05b2 0x1eec72e86eb0312 0xd542e087791026)))) (q (q (q (w 0x1d5c66883031002 0x12fc4ce411b9c16 0x1b3413d83cf08d6 0x3c2c41b8ba708be) (w 0x23d455c817b10ea 0xc0c3bc83551002 0x382c3ab8cd1060a 0x1a4c08d83b710b2)) (q (w 0x6400d8041021e 0x24c450d87ea823b 0x47408fc4211506 0x6c1db811b10b2) (w 0x43c34980190082 0x2440218ed68237 0x21cc42b88351326 0x15242ab86351dd6))) (q (q (w 0xebc16c855b0aa6 0x6240e3891d0f9e 0x26243c187790d26 0xd5470588010b82) (w 0x170c0828cdc8087 0x2a4c0c688751e16 0x200400088811572 0x1e7c72e86eb1c16)) (q (w 0x254c3bc826f1312 0x3944181804310b2 0x6c087811b06aa 0x47c00c8041076e) (w 0x3944181804310b2 0x43c00c801b076e 0x10e02083550236 0x2460218d7b0081))))))) (q (q (q (q (q (q (w 0x45412e806d1739 0x3944399885905ca 0x39741db87bf1fa6 0x3bd47f68b0f06aa) (w 0x10c020809112a6 0xa6c00140438032 0x152445183730f9e 0x62430b82db0aee)) (q (w 0x20041aa85c102de 0x2a9a001c1f31c16 0x44c0b28003020e 0x4160d982ee8123) (w 0x454000815916b5 0xc7e98b0f154e 0x44c0b283551fda 0x10408786930122))) (q (q (w 0xe02180190036 0x59441b810702d5 0x10607d81048037 0x37e423e802703c5) (w 0x2cbc5558670804f 0x9a021c09f0b86 0x1f6455d4027811e 0x41621089348123)) (q (w 0x315c14f82e50121 0x39743998e590f72 0xe5c06540918606 0x5d456f8021104a) (w 0x1312010c8eb1fe6 0x3ec154803b04e2 0x1cdc17782c3019a 0x3b4c0da899f0ba2)))) (q (q (q (w 0x220c47388eb1ece 0x1d0c70587f10612 0x1dec2ed403b9cba 0x80413889be8197) (w 0x264c1ac8e5e819b 0x43e17b87c2820f 0x70c1b0836d11ed 0x84402480fb1bfa)) (q (w 0xbc444e88571ce2 0x1ccc17181b500b2 0xcd472e86eb0e86 0xc0440987e30542) (w 0x9bc03f4059860e 0x7d439c407f88aa 0xb8c479880f1e06 0x46c1aa80328237))) (q (q (w 0x3d9c1f287388067 0xb8c479880f1afe 0xb8c44b803301aa 0xce00c8e0b0eae) (w 0x185436382e10c95 0x357454081fd0cde 0x1d5c1bb8e5f04de 0x117a08dce0b0f4a)) (q (w 0x219472c809f00fe 0x2a0c0fa89a712c6 0x23ac08d8307108e 0xcc00c82e311da) (w 0x3574540407f8006 0x1de43df826f03fa 0xc171807f0542 0x250a03fc0330032))))) (q (q (q (q (w 0x1d5c1bb8e5f06be 0x46e40987bb1c16 0x46c181830517b1 0x3fcc47581b5019a) (w 0x18c444188e711da 0x1eec72e87330006 0x95208dc0191026 0x46c06a894b00b2)) (q (w 0x3974019869300fe 0x842c540598032 0x1eec02c81f30006 0x162010c0191026) (w 0x44c01080d50462 0x1c52010c01900b2 0x1b144cf4059808a 0x269c0fa8f031bd6))) (q (q (w 0xb8c4798b810c56 0x2a0203fce0b0eae 0x211a06ac4df0df6 0x11468187dd0072) (w 0x13d426f80d504de 0x23943f58ba108aa 0x84171807f0842 0x21c4d340398006)) (q (w 0x35fc3158f67104a 0x3eb208dc8f30bde 0xbac177835f04e6 0x382c3ab83771cbe) (w 0x265a08ece5d0e86 0x239208fcf99011e 0x1ab433a84210ace 0x47c470876f09ea)))) (q (q (q (w 0x9bc13a88250d7e 0xc1437187a51cb2 0x211c2f385110606 0x33408e8301060e) (w 0x6d44768e5d0e66 0x8444188e711d6 0x1d5c01c811b0006 0x21f208fc0191c16)) (q (w 0x17fc227839719c2 0x21c02441558b4a 0x1dbc03b82cd104a 0x3814036815511c2) (w 0x104408f89a706da 0xb8c08d85110bce 0x382c3d287570006 0x211c18088130f76))) (q (q (w 0xc0c18286e3060e 0x8447381b5023a 0x39743998039019a 0x220c00c88ed11d6) (w 0x1b2c4dc8bbe8073 0x11d43258615084e 0x1082066c5e70712 0x159c082411b8042)) (q (w 0x9ec38987e9003e 0xc1454188991076 0x33444548feb0606 0xd542e08f330ef2) (w 0x20043ab8021003f 0x26c2082c0391c16 0x25c2b6811d9e7a 0x1e9c13588bf00da)))))) (q (q (q (q (q (w 0x1e0c0668a1903ae 0xc0440084211312 0x1154705875719a2 0x2ea408a802101aa) (w 0x4146ae8a8103fa 0xb8c3bc826f0006 0x25e01c83550032 0xedc04b84e1109d)) (q (w 0xe401081050842 0x21c1ba8048812f 0x22a46898d2f126a 0xd542e08f331d52) (w 0x20043ab82e30236 0x6472e86eb1c16 0x215a06ac0970072 0xfc2e540cd819a))) (q (q (w 0xb9462b8abb0dfe 0x3f4c3dc8187053e 0x170472e8733019a 0x9bc1db880106aa) (w 0x334418183010ef2 0x24ba01fce0b0eae 0x24408e40cd89c2 0xfc06687b9030e)) (q (w 0xd542e08cd10236 0x1d5c010800301aa 0xe400c8e0b1002 0xec4794039812e) (w 0x7cc01a80210b16 0xee01c80190226 0x94a01fc2310071 0x25e0f98165036a)))) (q (q (q (w 0xdcc04b860d12a1 0xfc1aa85c11fda 0x200400186310076 0x44c0f981651c16) (w 0xe0a01dc0390032 0xa4c0aa8407071e 0x204c3dd8027011e 0xe401a81650032)) (q (w 0x35647580210006 0x1ea462c80cf0db1 0x3edc472854909ce 0x3fec03c807b00da) (w 0x5bc41280d511c2 0x3dec3fe81b502ea 0x220c473858b11d6 0x44c0f989890f3e))) (q (q (w 0xee01d80390032 0x745a385cf0241 0x20cc0d4816f004e 0x315c04b87170dfe) (w 0xdcc13a8187053e 0x1efc0a28fd304de 0x81c1aa85c11fda 0xc089803b007e)) (q (w 0x1bac70588010042 0xd40b280191cba 0x1d5c00f40218072 0x1fc0628e0b1002) (w 0x2acc5cd401f8042 0x21c0bc8967128a 0x269c13988250262 0x23cc3158c051afe))))) (q (q (q (q (w 0x1e943ab888311ce 0x2d1a01cc01f1c16 0x23c0d4844f07d6 0x315c3fd871708fa) (w 0x33440a28ea90122 0x251c45483550ef2 0xe41038033080a 0x397437580210b52)) (q (w 0xc7058757112e 0x7e00f82e30032 0x79c26240338462 0xe618581ad0266) (w 0x30e43b483cd03c1 0x175a01dc27118d6 0x32b412d403f97f2 0x3b3c1e8803f035a))) (q (q (w 0x4a401d8ee90d8a 0x1e5c72e87330a4e 0x1a043418ed31312 0x382c3f883090d3e) (w 0x2cfc437807c8077 0x161407d80f90826 0xb9c177825b0412 0xfc0ed81ad0072)) (q (w 0x40041e88fc11dd2 0x1a0c340803b11ca 0x3b4c407869f0b8e 0x239c3fe88e302ea) (w 0x16a431882e31106 0x1ccc70587f10042 0x26243cb8e5d0e86 0x5940018b8f0f96)))) (q (q (q (w 0x44c01981f3006a 0xe6184801f0032 0x6a400e80410f35 0x61c37187b5003b) (w 0x9c41398fd30b82 0x3fb41aa87bf028a 0xc2401c82070306 0x382c40080210b52)) (q (w 0x7cc72e86eb0e86 0x7c00c81130066 0x3f4c38b801c8073 0x315c1b9827104e6) (w 0x3fb41aa814500de 0x23cc4a388a91de6 0x842d481130072 0x6472e86eb0e86))) (q (q (w 0x76019801f03e6 0x2f3200fc4e3051d 0x3fa424e85410886 0x20e42258a0316fe) (w 0x397c27a89a704de 0x17742de81071ca2 0x8400180190a9a 0x4ba019c527003a)) (q (w 0x2dac72c882508de 0x13d413780e51326 0xc041828ec10326 0x220c473809d0066) (w 0x642a68449039e 0x95c010801d0006 0x8c400e80210006 0x13ec73b812e8067)))))))) (q (q (q (q (q (q (w 0x12441286150d92 0xf641948b590cea 0x397c27a826f17a2 0xc17181071ca2) (w 0x20043ab801d0042 0x239c44180191c16 0x11414387dc8073 0x186c20389ed09d2)) (q (w 0x3b04719884719e6 0x6401c8301060e 0xc010801d0bba 0xfe729803b8066) (w 0x186c1ca847f1fd1 0xc047608e3319e6 0x6401d803f0083 0xcc0108003003a))) (q (q (w 0x1c0417b81728077 0xec01a801f01fa 0xc01082e30066 0x1634719401f803a) (w 0x296c2a680390602 0xb8c0108003003e 0x394a019c019003a 0x296c2a680330082)) (q (w 0xb8c0108003003e 0xca2019c019003a 0x5d448088250526 0x296c2a685dd1ef6) (w 0xb8c0108003003e 0xe60198019003a 0x18545ac826f1fd9 0x2e3c3e5803918c6)))) (q (q (q (w 0x296c2c280330226 0x6400182e3003e 0x1692001c01d0042 0x146c3294019894a) (w 0x7622a85a514ba 0x7e0c8818b0891 0x23644678549038d 0x2322010c003118e)) (q (w 0x72c71689fd03ee 0x5840bc81230ce2 0x182019c9ff013e 0x844ff8033181a) (w 0x282a01cc6b914ae 0x208c0118397083a 0x1d6c16b85c90b5e 0x237446a88d715de))) (q (q (w 0x382c00188d111b2 0x2e3c3e588130f76 0xbc030403b8072 0xee01c803b007f) (w 0x72c71681eb1461 0xca020c005000e 0x108401040338682 0xe601d8039007e)) (q (w 0x1ae40248c91119d 0xc46e812d1856 0xe404f862d0077 0x1be02188ce807f) (w 0x23440248a2d014a 0xfc2a683df0a46 0xe42d484350006 0x201c2108cb8807f))))) (q (q (q (q (w 0xe401f807991ba 0xe404f862d0006 0x8635c80208073 0xc8c18e828b02fd) (w 0x5840198a571412 0xfe01c809f0042 0x1de40e3841b0e11 0x1f543dd87110c2e)) (q (w 0x235c5778e0b1026 0x21fc46888d911aa 0x1f601f8003118e 0x116c227826f0169) (w 0x7f41f588250146 0x185c16e8b7b1e5e 0x23b447788eb1fe6 0x2e3c3e58e0b0faa))) (q (q (w 0x254c77581c680ff 0x28844f189fe8123 0x396455f8ba8812f 0x58c0198115134e) (w 0x17944f4409d813e 0x1fa051c09f0b86 0xfe03e803f013a 0x1f634980210d31)) (q (w 0x1fe001803f0072 0x1fac5d08b991375 0x23ac47286170a92 0x1f5447388ed11de) (w 0x70204ece0b1002 0x19a435740b5842a 0x146417e84ed17ae 0x2a5c0bf8a330646)))) (q (q (q (w 0x19c40b080330de2 0x28c04f85b502c6 0x92c04b824b004a 0xfc03f80250146) (w 0xc7472a40338072 0x26dc50e826b0e3a 0x2ae4422403f839a 0x233a03fc86308c2)) (q (w 0x31635c809789c2 0x10d425b807f0149 0x1bc468887f0b52 0x231c46c80c50a9a) (w 0xe405382a70006 0xcc04f803f0066 0x11c4373406f8072 0x1fe00188d91046))) (q (q (w 0xc01c806f00f9 0x3c4326815280fb 0x2a140fb848502fe 0x27cc401804f017a) (w 0x9b413582bf00b6 0x27c3358073156a 0x1bc03e81cd0496 0xce11880390066)) (q (w 0x18b201ccd83151d 0x14c44ff404f813e 0x1d4c0248801140a 0xd5409688dd1922) (w 0x16e2a48003118e 0x16c5db8a95043d 0x4b404f80330a92 0x17f400188c706aa)))))) (q (q (q (q (w 0xc35c824b119e 0x8d4125405b8066 0x16c00188c70066 0x1bc01d824a80df) (w 0x2ae4431403b80b6 0x231c3888445058e 0x1a9202dc00311ba 0xc0415f86b10356)) (q (w 0x16c2c787110b86 0xec46a88d7025a 0x1bb202dc003013e 0x27c43bc822504de) (w 0x231a037c003118e 0x1f440a6806f012e 0x16c2108aa3013e 0x16e019803b0006))) (q (q (w 0x2e44431810113fd 0x28b402188cf091e 0x2aac0968c2b054e 0xc01988c7046a) (w 0xee01d854d00b6 0x2e82021c14f0ddd 0x53c00188dd100e 0x16c01d8421119e)) (q (w 0xee0198003118e 0x145426a8d070729 0x1354538839480b7 0x13441ca406f8a2a) (w 0x28a423c86ab0d62 0x16c36a86110c12 0x188c01286b5063a 0x39423e8a1680b7)))) (q (q (q (w 0x7bc59c817f00d6 0x36c539812305fe 0x27fc47a8a090ce2 0x27c05683b1072a) (w 0x1ae4ff81dd0f82 0x22a449a80c910f1 0x3042b9857f128e 0x21e422a843680fb)) (q (w 0x2b54060807d126a 0x1b5409183eb134e 0x45404f80330ce2 0x1ae428989ff03ba) (w 0x1f601d80410076 0xe3c460852509d9 0x1ac50483b101ba 0x1f43e080ad01b2))) (q (q (w 0x1ae404f80330006 0x1ae01d89ff03ba 0x1ac01780a30b1d 0x16c2c7406b8076) (w 0x1ac01289b70146 0x16e01d8033013e 0x296400680450169 0x12b44f4400d8066)) (q (w 0x2a5c0bf40338072 0x58c35b81610682 0x28c019800d013e 0x16c04f824b005e) (w 0x13c01d400d8076 0x2362006cacd001a 0x231c305802f9af6 0x19c00d0006))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16107331696),(1,1523767),(4,69823362217048873356296358),(6,13893058606),(7,98967590600851),(8,657604719695413264),(10,824236806195003438),(12,596753597936247367525700157587),(13,1080943082922688545),(14,58491082731284530119060893120712073248),(15,9187564043220945027206),(16,1080993115668922400),(18,136903090692231),(19,72846267097939445693022353),(23,8855256842951983489056),(24,24846642993039092099235815724867576661325478240270),(25,131955288391862),(26,1761313),(27,8892123369431062618246),(28,579425459663930110096941596806),(31,1121523313090347054),(32,113811735502894),(33,616566985867966638169656836128),(34,132503030833198),(36,14362787926),(42,8486466158589753491595),(43,15906488491),(44,9187564032779745599534),(46,9150517408498549981230),(47,4464630028177330602016),(48,1117024664419754118),(49,25841274978329),(50,132502560841774),(51,131950657454192),(55,9187564034428744392819),(56,30511612167709800151641673470340260763679257591842),(57,1040432129102463022),(58,1116995521522630702),(60,614088082589421177294459158560),(63,8855491099960185847840),(65,166042362306595),(66,4132543599405718667321),(67,14429692049),(68,1085458779393286190),(69,4169432583403485913120),(70,9731956782),(72,8855491117547270922272),(73,9597706286),(75,9187460433485641465888),(76,9597673518),(78,4868357730336064705708817048354848),(79,13892706350),(80,7600707155339020124207),(87,247613398103517349159771635746),(91,8855491055971465551904),(92,8855274856800871374880),(93,8486434621845811585070),(96,126456119214201),(97,1058472370632253579),(98,9187536994679306764320),(101,2434166482744992814041768730624034),(102,9187532510874042851360),(104,52174511276858908223245567086349860904),(105,911224825362320089969479507985),(108,80273610948662),(111,32989040082969),(113,3166841946426044148029137236295895989476368410),(114,132503030603822),(115,7969822201690033643656),(116,66497856869814173953056908),(117,8892172917275247042606),(118,9596944417),(119,61146921975065359761607173854265212962),(121,1121523864993980569),(122,1117019163707261062),(123,7637789802368443301904),(126,10201727009),(127,8523359635189950996526),(128,819741454247182390),(129,450378656582443034),(133,10738606219),(134,1053958324973297819),(135,1035914236226486318),(137,15704342561),(149,66524480462880),(150,119309226369078),(151,3689767689093768347682),(160,8892123343588780605472),(161,792356888744416792031225405472),(163,3394556734618204373009),(164,409871550515707936),(165,9187564044321865908271),(166,1941675),(167,9187564043217253392416),(168,101712409255968),(171,968376736571383963),(179,1441218405171699737),(182,299616249887962148147464618016),(184,48383813427217),(190,85772242976814),(192,80273610948643),(197,91819019944070),(198,94018043199622),(199,98416089710726),(203,92918531571846),(204,95117554827398),(205,99515601338502),(208,12987489691780497276944),(210,100617260679225),(211,463043377573554475933295181838),(215,1116995522328051832),(216,87971467452462),(219,127005875413038),(221,837770145065492526),(222,113812004118673),(223,3367551376800415157656411500290138221190660130),(224,70729023460508926341382190),(226,594273485399277829430834487328),(227,62128581468192),(229,100616522227758),(230,127005875298350),(233,819747502366441519),(234,1035920284480225327),(236,8892384585907574980655),(246,70730646652354481600380956),(247,109962371203209),(248,963884132261617799),(249,704545),(250,837755852621824046),(252,9150666051479267647654),(253,128102769434758),(262,9187320822454533054599),(265,102815948431406),(267,129204227498030),(268,102815813951534),(270,129204093018158),(272,70730646787462470421659686),(273,1053936882281431087),(278,117112015798416),(279,74962256289203565623631904),(280,376865),(281,3959816221),(282,5050916748230382704389428429045792),(283,297139765346391501690844233760),(284,104581233963612967367802962),(286,824191721117523994),(287,75264524642109966758838415),(288,104581233684353502224728123),(292,91282754466637057448337422),(293,1925234),(295,113260234956847),(303,75264524655623515695046702),(304,97318255845422),(305,97317987409966),(306,94019452526638),(307,96768433111086),(309,96768164479022),(310,93469629595694),(316,747788327911460538984306098190),(323,132503030800430),(324,8892366574258851520558),(326,797231703320035375),(339,14362820694),(341,129203757473838),(342,38385190794772798360790299043072188450),(343,856725237389638863758578597914),(346,544997682687893536),(347,100617327632498),(348,56826413423925238221193362),(349,837768498751094899),(350,1085496714423746606),(352,594275901996646566211476758575),(355,136351656902713),(356,1012669108237898796818969673760),(357,14429937710),(358,1837523629521952844),(362,75264524642109967228846195),(364,297140067983796383705297338400),(367,100616522113070),(368,193528072994848),(372,136897050124345),(374,1042420474522404676952757035030),(378,463044889579901707345624088729),(381,544986138554105888),(390,9150566908506461888537),(391,7139655792371633129678117485674521),(397,1859771),(403,1121498023584948377),(407,106394622693045901615284256),(412,9187519004480456212649),(416,10537230382),(418,1080943079164600352),(429,1121497466244694045),(430,1837523629186318408),(437,74962256289192570575020078),(445,614090801897522337046505832480),(446,86321998733358),(447,9187518980838674210931),(451,4746653354684074017435684610555951),(454,136903225057395),(457,69520835506133846121111594),(460,1080977172481114166),(462,74961444416261848979669079),(463,32438747398161),(466,14563368992),(467,8855364976076176875535),(468,981902929555505267),(469,8892366588004559020166),(470,19109802627393729415829663466943430688),(471,15089945614031377539106),(474,916150590515426508145647042576),(478,176485642731552),(484,34458075604196274656034848),(490,279801350429790208583092281358),(491,1504253408134668358),(493,1117010919316668568),(494,131957033328807),(499,75264635363109005356892328),(500,136901479940249),(503,13208413748962376736809),(506,74961444434278448995188768),(508,262473514573408822846990909450),(509,1117006517242740825),(510,569518312129322200471960215577),(512,594273485399421968808300372000),(518,132505044328583),(519,8356649896469834601653363630424096),(522,2028471242300452216018334853971974),(523,409875948562219040),(528,1794162),(529,1121523315238363278),(530,11806956639300933345312),(532,66498484158208914511577236),(533,1245217),(534,8043618171435868438560),(537,9187564044874642219212),(541,208914457518109),(546,66528171483165),(548,1121528813870399654),(556,1532018),(557,96768432914478),(559,5368971293),(569,824185123242246158),(571,36574249298940924825133088),(573,101167351881842),(576,12987588811662685831200),(580,9187564043223227007144),(581,657604719695413281),(585,698112920105779229),(587,10335953031),(588,282280555275775397087943393307),(589,63779392602162),(591,118211795902578),(595,117112149532786),(596,127008023109777),(599,127005002620974),(601,9187460449436949430387),(603,4169414570652834480157),(604,594281949503770031258660683823),(608,1116979029653635192),(612,121510666363084),(613,1085462629361762350),(614,114859759901112006355673120),(615,9187564043225978699891),(618,136903762043084),(623,1121528812326428718),(624,136895305048096),(626,14430101639),(629,113809722318875),(636,255045873156951779398740230154),(640,1585333595126628381),(641,1035930730914537519),(642,9150665990445163995168),(647,297135835857889432578000748568),(649,9150566962938931265568),(650,1121528812796452979),(654,72540936247717693487439904),(655,130872971837425347853549585),(657,9150666051479267893455),(660,13892796561),(662,1558296054712647754),(663,12282208401),(665,1558296054712582170),(666,11622570213327875039264),(667,2176931999320914526222),(671,539785382701146982605474373711),(674,2028471244718340748745637368234018),(675,8523377664983972331635),(678,15705333875),(679,15235178610),(684,222657816272968),(689,463901001343385614),(690,1585329197147226129),(691,7785373756),(692,106394622638975222121422880),(693,2454456318477427859907135211257862),(695,57491443542417847953778846112267059206),(696,34760565381070958293868591),(697,351602779697796339931573125146),(698,10335953035),(702,193520221224992),(703,193520221159456),(705,616564870211051010642616639692),(708,8855364939788736389152),(711,128657491705971),(712,299615645461887276137289482254),(713,100617259786279),(714,1121528812863414441),(715,118211392684167),(720,98968060395688),(721,66528037380128),(722,132505379938511),(723,810744701494034478),(725,91819556880430),(730,968387731620257906),(736,25502195772),(737,14698537099),(738,69823804974949733793423406),(745,1121523315976560841),(751,62126433886240),(757,1666451723256750181),(758,247724370401951767),(760,9150666051479267508390),(762,102814740168732),(773,12214255649),(780,1058472919313989746),(781,136905641074802),(783,1121523865061326963),(788,1116992773346951200),(789,1441218405239021600),(790,127005875093550),(795,136354006147224),(796,1080966727187955758),(798,166029410197518),(800,121510464995532),(801,94018781536390),(802,102816619479154),(803,72845455022314853686009888),(808,11142482000992471924750),(809,9187564043225643262066),(810,98967590625448),(811,10403012669),(812,1040433780785995891),(815,14026473504),(817,132505044328562),(818,8043618148895813091386),(819,837770147146121331),(821,1121523313090437166),(822,517963990765379610),(823,517973337956999210),(825,69520097640875603253944367),(828,75264524660127114047447193),(829,75264672153005564112339058),(830,594281948618326315723353669664),(835,8523364149782950002822),(836,127008023109771),(837,594277113210042619103594340384),(838,7018293144695921571928420030791706),(839,72544182757539843632652302),(840,96723216208173269390852128),(842,69520097640875602649964591),(843,70730536107026070811787310),(845,41210936219631460668830779014474580000),(849,569518312498405754068088193139),(857,10200817688),(864,569508639911113083534466506799),(865,1116972431241576476),(872,106394622792125093753053216),(873,224307083714632),(875,247614606402057586692533256209),(878,66196289520212962873557024),(884,1117012560395837527),(885,3547451),(890,1072090532096612891804014297120),(891,74962293200719307437859016),(892,3514641),(894,828762947488817266),(896,10470162465),(901,3514653),(902,409871550515642400),(904,102266795655222),(908,34458333912641107277504544),(909,1396214294534086694),(911,1441184319505956881),(912,8855419053354955046941),(916,1085494517078237230),(917,9150404799258157121553),(918,98967590600871),(919,129203085967392),(920,12415533088),(921,3547439),(922,118761685901447),(923,1396182408629731366),(924,837755300718993466),(925,1085466478256726062),(926,8043708243432174190624),(928,9187564043217320509472),(929,3547447),(930,614054529363309102598229131288),(931,3350841),(932,3383611),(933,113259361976353),(934,15791237118816493502490),(935,1035946125889749146),(937,1711434386572542012),(940,3948067152569081389070),(941,1855549574513688593),(944,3547457),(946,2332742054721878788405404268511246),(947,950361788238839923),(950,80273610948709),(952,1035908187906162790),(954,9150422815862736502816),(956,3959816224),(959,927827290380279867),(961,3514703),(962,1945599024791339022),(963,75264524642109967228846224),(964,9150512904347959033914),(965,74962293209700666021363758),(966,1080944184179867760),(967,6107562013),(968,41210936219627833153488623993807552544),(969,9150666024530091565088),(971,3514711),(972,74962256181103973447884832),(975,3514715),(976,106393515609144219029667872),(977,702641815480746012),(982,1116972981198831736),(984,1053922586415644778),(987,1657386792527921199),(989,3449191),(990,8523233532199616700531),(992,981902930159394931),(997,3416427),(998,3481963),(1001,9150625505885796638778),(1003,69521278376644494291419251),(1005,202317723639887),(1007,106394622638975222658760736),(1008,74961444281133517515489312),(1009,3449203),(1013,6107562016),(1014,118761685409906),(1015,74962256217134973919379488),(1017,8523328109439380848672),(1018,129206576603275),(1019,871584748658507542568461066272),(1020,1612415116274950179),(1022,102265050841121),(1023,115461204156505),(1026,13892796555),(1027,1040445325859299417),(1028,104580127104908851625443387),(1029,8356649896469834601647316048035872),(1030,529900602249921688370739273760),(1032,127008761110697),(1033,420),(1034,424),(1035,4243215057748501389391),(1036,14563377184),(1039,1585333595127021600),(1043,9150512849917301080096),(1048,1121528813870309583),(1056,837770147146031219),(1057,544997684231733304),(1060,9187564043223428407342),(1065,1585314902959194137),(1069,1103481976277581939),(1071,1441184320109936669),(1072,75264524642103917632946291),(1075,4464630028177330405405),(1083,1121523862913581171),(1085,8855274910680699306016),(1086,1085496168627699915),(1090,837749804301860922),(1091,1585329197416046624),(1093,927821796849270862),(1094,124528251687765581851000857),(1095,7505070978810781986970028349177906),(1097,981864992377716826),(1098,71946777731502781677783662595364216864),(1101,8486470661088258187311),(1103,116010826260627),(1106,136901480063090),(1107,120411020517490),(1110,579425458335449234233570484240),(1111,1085496168627437740),(1112,886440331730425490280893210727),(1113,247613398103517339262421909510),(1114,1558295503815794717),(1115,100616455217266),(1116,12550561934),(1117,842264400186425390),(1118,1360130521329647633),(1119,1085462629093359662),(1121,10738524206),(1122,1053928081825964123),(1126,50031738830877),(1129,1035946124077326450),(1133,522480784801194034),(1135,1360184397399375886),(1137,963872582959571002),(1140,792376532571739085830801850394),(1144,14563278880),(1149,78620316254224),(1150,16617195866965004757603847772827697158),(1151,752164366870962246),(1153,74961444560395731504414752),(1154,2332739578539236703331272804810784),(1158,202317723639856),(1162,209463139762208),(1165,1360112928807854094),(1170,9150566931046450462752),(1173,981884784526180409),(1177,7600896313666168094752),(1180,120408805433478),(1182,91282532722869768208785422),(1186,106394622693050306305409056),(1191,1121528814205984817),(1194,9150566931048664883227),(1198,126453501706273),(1199,247614909666638251466359636002),(1200,193519348719648),(1202,1080952430986657816),(1203,15054128497742993547296),(1204,1080977172749492282),(1206,12765628834750780792858),(1208,7708172398804647650946117236842525),(1209,1360149213027287054),(1210,594281947880132255112048795680),(1211,1117024659184681049),(1213,8523413684433464639535),(1214,614087780763925260846740062323),(1215,409868251980709917),(1216,8486470661638013960313),(1217,3383599),(1218,1085494518957400233),(1219,981886978717335584),(1220,428),(1221,32439351377949),(1222,8523413693231168536710),(1223,1035928531555631151),(1224,6174670880),(1225,5906235424),(1226,136901480063123),(1229,12550668435),(1230,594245071879327059109264850984),(1232,3481959),(1233,517972787932479526),(1234,986406527102468231),(1235,12483526717),(1236,32438814482449),(1237,12282380345),(1238,1121528813870399686),(1239,4036914051678120043425878233678740787344703513),(1241,100616455323795),(1242,8634058125027579084846),(1243,136901479964718),(1246,1058448727910498350),(1248,1085458779393343534),(1249,1441214006924009504),(1250,1080983767806247005),(1252,1080949679992578107),(1255,11142315338119512449038),(1257,7140002461224194863013769129549856),(1258,5030631862445749619777675742011424),(1259,106394327545129730971222048),(1260,500954136914040568625366261630482141274144),(1264,132506722082992),(1265,1035945575932190859),(1266,14430118089),(1269,1044962122311065646),(1271,106394622792131698473230368),(1274,963850593868234838),(1275,69823804979453883109654575),(1276,10738704531),(1277,3514721),(1279,13892796462),(1280,3481935),(1282,3383643),(1283,828762946549137454),(1286,837755852756664378),(1287,981863339888590894),(1288,8043438020307035308110),(1289,3481903),(1290,10268844167),(1292,10335871022),(1293,131955220938833),(1294,1040432130646196270),(1297,819735405792378934),(1298,12415631392),(1299,463901001410535438),(1301,127005875388462),(1302,1117010367546597430),(1306,113810192179339),(1307,842268247806033966),(1309,414379548256632864),(1310,1116978479696125980),(1311,120411020517523),(1312,100615112966278),(1313,102814740168794),(1314,10335903790),(1315,12550496302),(1316,1035928530347778095),(1317,1117012564556595289),(1318,2213825487468333629454),(1319,14698152083),(1320,9150283194377475915866),(1321,119857237147681),(1322,1085468126920122414),(1325,75264524655623515695136815),(1326,12987489696179013943328),(1328,3221487645),(1329,409875948562153504),(1330,128653330300989),(1332,1040428280677720110),(1333,797231153564221487),(1335,1441218403963764753),(1338,8597218666330316947502),(1339,87971266175022),(1340,102816686727315),(1341,1035937326977835055),(1342,132502762119214),(1343,3481969),(1345,10268844078),(1347,127007553347719),(1348,4462655056206179551408873255616652),(1349,1441182670238515217),(1350,1053939631060500527),(1351,8634058125027579117706),(1352,10537353369),(1357,1080943079433035808),(1358,8486484158686758821927),(1361,70730646931628243549503534),(1362,842267148361449518),(1373,11142315338119445266446),(1376,12683968544),(1377,1666398390298755122),(1378,100615113023631),(1379,14026498080),(1383,13355925639),(1386,14631010397),(1388,1117005966950203473),(1393,13892845703),(1395,8634004010904221769771),(1398,118210789073042),(1399,8634112154473641828406),(1400,12415623200),(1404,113809990828177),(1408,127008760782983),(1411,1062978720112394410),(1415,131951059410991),(1418,13892796551),(1420,1035946125889749126),(1423,1040449725315760270),(1427,963856092365455392),(1429,936862535503896711),(1433,9150670557827942711496),(1434,118211594543239),(1436,136351858401432),(1437,13892845713),(1440,136903694032953),(1446,1116971880478548015),(1449,10537279627),(1453,8855144300796162654320),(1459,101167352160403),(1461,6174736416),(1462,50583642456090),(1464,6107578442),(1466,127007620407462),(1467,175925618802717),(1471,1121528813870252208),(1475,8486322008206566809616),(1476,238056683044896),(1477,127008023134415),(1479,416),(1482,10268844174),(1483,13892788369),(1487,203417369329699),(1488,6107627552),(1489,1585333594590093344),(1491,5905842205),(1492,32989308600346),(1493,66528171753532),(1494,7785513052),(1497,1261601),(1500,114363102478471),(1503,8486466158589753508040),(1505,1117024661197946937),(1508,1121523315976364201),(1514,1414162721406165018),(1522,8634058125577939419334),(1524,1121528814205984976),(1526,102814606057617),(1528,12323397936965327913039),(1532,1842027227269890082),(1537,1058460275534569670),(1542,981886983818403975),(1545,12281389107),(1549,12322888959833657188366),(1557,127008090284239),(1560,1121528813870080169),(1565,10738606215),(1569,1080992019110355112),(1570,175929981050912),(1571,1711543786435682336),(1572,75264524642109967228846280),(1573,14497275987),(1575,10537296017),(1582,409875948562153501),(1588,1441184319908610073),(1589,14905419600110645796898),(1594,175929981108249),(1596,101167351947411),(1607,11585037196439035723823),(1608,66526561099808),(1609,1116992773615460380),(1610,1080966725309087856),(1625,136904701567177),(1628,981884780230918176),(1640,175925820325920),(1642,12685074613),(1643,1062963870932803631),(1645,63779392733266),(1647,102816619479187),(1653,9187564045424129581225),(1655,1085495067303846033),(1656,9187564043217320501280),(1659,594277112915047836308685979664),(1660,1121530462130856089),(1662,4746653366473757432139193024839814),(1665,3691380761),(1668,842273196279382070),(1673,777501306706093033125370069039),(1676,968388282986668167),(1687,136354072559709),(1688,113263389532298),(1689,136353804386393),(1693,963883580156223566),(1696,120407731691654),(1698,927827294809686048),(1700,1035948325248549011),(1713,1080977172481056822),(1714,827016490278240978391219429393),(1717,927827294809628700),(1725,62126366777376),(1732,1116994972370288697),(1733,101167351988371),(1735,12987489725865894608913),(1736,828762946549137542),(1739,136904768413877),(1741,50032946708506),(1752,124806650757288),(1757,1117012562409136157),(1759,1116992770998689846),(1760,544997681010171936),(1765,8855401038960740999249),(1770,4464630030378300047392),(1771,62129588265008),(1773,1053941280395296874),(1775,106394622693045905977901088),(1780,8633913996085943459883),(1782,8043483057952845250653),(1783,5756041755717075517473),(1787,9150620988537844391975),(1789,1441214007192444960),(1797,413),(1799,30789479956497),(1800,62128313196576),(1801,14698127513),(1812,8523413693231168536719),(1817,1121530463808970936),(1830,120407060521102),(1832,4026990624),(1833,3959881760),(1834,127005942538286),(1836,4026925088),(1837,11878760480),(1838,432),(1839,3758489632),(1840,11878727712),(1846,1855545174051389472),(1854,208914994651196),(1856,113260167282749),(1858,1121528813870096557),(1860,1035907085978181711),(1863,15975704552955713945614),(1864,1121528813870252205),(1866,1121528812259319953),(1873,777497074875149279111913291823),(1875,1116992772810154000),(1876,96723215973965194959642656),(1878,119856431865872),(1879,995410430440046736),(1881,15089981642829000548386),(1882,127005942538409),(1883,9187559539076192723097),(1884,206716307021912),(1886,12282282041),(1888,1121528813870317752),(1893,353),(1905,684626314170916880),(1911,108203104088588605979025455),(1913,9150639005135377129515),(1914,8855491099955487432747),(1918,981883686357368922),(1919,8855473096552094556231),(1920,614090803521155593098198638624),(1923,136349911810141),(1924,113260167405646),(1926,481917599077490714),(1927,1035911484024758359),(1929,9150666037728257966112),(1930,4169360520860974448654),(1931,1441214006319906845),(1932,8486470663288825249975),(1938,136901480038569),(1942,12349530272),(1943,202317723688977),(1946,1080981568514555993),(1947,517964540790104090),(1949,963872585039945786),(1950,119860592615502),(1951,1040432681274572938),(1955,1040432681274458250),(1956,12765664862997775466522),(1957,100616052555921),(1959,9150512881256066572303),(1962,1558330689396105298),(1963,842273747645841542),(1971,1117010367815032890),(1974,12765664863547799822362),(1975,13960339595),(1977,103367400792108542871592982),(1978,1360149213027319846),(1984,62129386946608),(1985,927825094242844729),(1994,62126165450784),(1996,1085497266461343889),(1998,1657386792460615727),(2003,1585329197348937760),(2005,1585329197415661585),(2009,32438747373585),(2010,1585333595462623264),(2014,118761685672083),(2016,277330306866150144393750110242),(2018,10537279623),(2024,13208697519719769235526),(2025,481918149437284378),(2026,981868287690743863),(2030,136349106503713),(2031,1116981226327212048),(2032,702645112874147868),(2033,1121528812863561843),(2040,10470228001),(2042,66526292607008),(2051,126454307012669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2523580 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xee24b8fc51819 0xa9c0b0817913a9 0x1458a813f1302 0x3435c8061000e) (w 0xcc030809b0066 0x5dc6998564809f 0x1f047e281611076 0x12dc03088790136)) (q (w 0x23cc4a3895b126a 0x27ec35c8083009e 0x3472e87331312 0x36c34a404f8066) (w 0x263a02dc163131e 0x13c125406b856e 0x29245718a40809f 0x13c0b280350186))) (q (q (w 0x23b2027c00d0066 0x184019407d816e 0x14ec32f8b2a8147 0x1cd459a884109ea) (w 0x1fba052cb150f82 0x29e05c8d89142a 0x2b67ca85931ee9 0x29c10383550675)) (q (w 0x1bac027807d014a 0x2c5408a800d1cba 0x3c32052c0a30066 0x58c4c781150532) (w 0x1b40478248814f 0x2e65878e8e816b 0x1d6c6c48a151049 0x382c47788f31f2a)))) (q (q (q (w 0xa640568974817b 0x1ccc05e82071e1a 0x45403e80031cba 0x3405280a3162a) (w 0x28a019c033009e 0xce019816515c6 0xfac30086151665 0x1cac411404f9772)) (q (w 0x4040ad817902ee 0x38c2be407d8006 0x217c2a581190f1e 0x27ec38583530466) (w 0x28e70587571312 0x231c051807d10c5 0x233c00688d110fe 0x2112052c0030d72))) (q (q (w 0x59c7e98ea909d6 0x231c03e886306a6 0x382c3ab800311ba 0xc05288d7001a) (w 0x96c10284f880fb 0xd3c1a880c704b2 0x208c7548a2304ea 0x1f4036808f012a)) (q (w 0x382c72e87570e66 0xc46a88d1118e 0x9bc013407d801a 0x29604381790ef2) (w 0x1cba056c71f1045 0x11f468c80a5145a 0x2967058757015a 0xeec277810d08a5))))) (q (q (q (q (w 0x264c02484f5162a 0x11d404d88dd1fea 0x37a446b804f08aa 0x1f43e5840d014a) (w 0x3400188c7171e 0x304479404f8066 0x28c43c407d809e 0x22a449a84c1014b)) (q (w 0x2b606080f5128e 0x2f6027807d0d72 0x273a064c2751d1d 0x58c036808f169a) (w 0x255c29385c314a2 0x397439980c1015a 0x3bcc48d883a819f 0x13c067807c81ab))) (q (q (w 0x251203ec00d017a 0x27ec03e84e50d72 0x5dc43c40bd9312 0x20ec42e82751352) (w 0x115423e8ff510a6 0x23a2067c98913f6 0x26c228802d06aa 0x1f458a80bd022a)) (q (w 0x39743758e0b0eae 0x2b8c00680cf009e 0x1f405e84e5054e 0x1bdc5dc40bd8066) (w 0x26041538ff508aa 0x26c019840d11e6 0x13e02780bd00fa 0x33c5dc840d0ded)))) (q (q (q (w 0x3405e8ae3054e 0xcc04d8597009e 0x313c43c403380fa 0x3040b78fdd0f5a) (w 0x2544f1815e809f 0xd43058ae3009e 0xce001803302ca 0x3e54399834f037d)) (q (w 0x13e13b8e5d0bbe 0xd3c18a84190a89 0x168c15a87f303fe 0x233c02785df1f2a) (w 0x21fc46385a90d72 0x2374006800311a2 0x1f6019800311b2 0x36242388b971049))) (q (q (w 0x23bc3e98f951326 0x19a04dc033001a 0x264c22a87f51af6 0x1964019800d100e) (w 0x141403e809b0066 0x19e125800d0136 0xcc40386b91971 0x3a203ec00311ba)) (q (w 0x2ce4196806919aa 0x300c08484c902fe 0x3742d281c902ba 0x12a42a38767113e) (w 0x30ac5c584c70d12 0x1a635c80330772 0x21b40bb8a351e7d 0x17c64887e10602)))))) (q (q (q (q (q (w 0x144c153835510ce 0xcc40386b900d2 0x2a4202fc06700fa 0x1e7c3a6409b8982) (w 0x26c1208955017b 0x123c1aa83ad07f6 0x17c49a88a91a5e 0x1ae403482a70a26)) (q (w 0x17cc2d484350cb2 0x92c019807d00ce 0x236422a864680bf 0x231c2d4804f1326) (w 0xcc40388d110fe 0x19e006800311ba 0xcc033800300f1 0x17c00680031bd2))) (q (q (w 0x1b4047827880cf 0x6ac6a081630e66 0x196400685f11cba 0x1a6019854d1022) (w 0x3a3c13a86471049 0x4dc0b1806d011e 0x39744c984551482 0x17c006880700d2)) (q (w 0x170c03380330cb2 0x23c39980d480d3 0x29440b18e5d00da 0x3429385c300d2) (w 0x19c019865900be 0x1e6092816280d3 0x1a6034805f0b1d 0x383c756407d8842)))) (q (q (q (w 0x290423d8c4f0602 0x2b5422a8a871ede 0x3440387f31326 0x1f403480670066) (w 0x19e37a8e5c8067 0xcc47989471de6 0x1a402f800d0006 0x59459d87008067)) (q (w 0x27e451a8a4080bf 0x182c0b28ae300be 0x296a019c0030066 0x1a4c04e40698a9a) (w 0xb14077407d8066 0x33e38f80108137 0x19bc13786151f31 0x1d5c3b880cf0ef2))) (q (q (w 0x13b2067c2071c16 0x38e21984d5093e 0x2252074c87d089d 0x283457c40ef9252) (w 0x9435c89a713ae 0x3c60198003118e 0x269c7978a0d01ed 0x27ec3ea80f111da)) (q (w 0x9dc4c48e0b1cb2 0xc46388ef004a 0x16a078c00d0066 0x3c43bc8b0f011e) (w 0xcc0108025001a 0x3400184b88043 0x2dc05a80a681ef 0x940068e5d0e66))))) (q (q (q (q (w 0xcc078802101ee 0x231a05ac24b0043 0x34017c003005e 0x1f42e1888481e3) (w 0x3c40108033004a 0x254053407d816a 0x9403e851d016e 0x2d4078800d0066)) (q (w 0x25d47ca830108f6 0x2d4078800d0006 0x11544c340218042 0x1f644287f50b86) (w 0x29e7a381510f19 0xeb45878b951e69 0x228449885490e1a 0x2c7c22a82a71af6))) (q (q (w 0x10243fa80950b86 0x16a421a807d014e 0x3c400680250be6 0x58a010c0210066) (w 0x3a3c180806d18f2 0x1f672e82771f2a 0x3c400680210002 0x147444240218496)) (q (w 0x2d4c6bd89d6814f 0x29c2e185df134e 0xcc4c489fb004a 0x2c3a05ac0f1001a) (w 0x23343bc887516a6 0x2d447789311dea 0x3c401280a70b86 0x8600680210066)))) (q (q (q (w 0x4078807d0019 0x10ec43140218042 0x3e64013861502f2 0x200413782751046) (w 0xca013ce0b0ef2 0x29e00188c7018a 0x25a05ac5c3012d 0x34204bc12d147e)) (q (w 0x15240f282710a6a 0x13d4467841714c6 0x288c04b87ed0842 0xd5446884e5016a) (w 0x9c0348042812f 0x231c0538de9012e 0xcc010800d0006 0x13ec27b83f8804f))) (q (q (w 0x192c5358b068087 0xffc312847519d6 0x16c34a808f00de 0x92c012800d1062) (w 0x11c021405b8066 0x152479b8ba10fd6 0x10d447388e50cca 0x16c15386b90be6)) (q (w 0x10e01080270496 0x20b45b38e950d81 0x394444982750602 0xd5401284e10ef2) (w 0x1ae4125805b0186 0x340198021004e 0x3cec48240438086 0x11e153888311ca))))))) (q (q (q (q (q (q (w 0x10d450880791125 0x1c7c1de8e9080d3 0x365c416837f1dfa 0x213c27f8069189e) (w 0x11c678814f15aa 0x10c2d485dd0cf2 0x17cc012800d086a 0x92c02d82a70d72)) (q (w 0x10e0198021004e 0x943d880cf1109 0xcc2c7800d0b86 0x11e01080270086) (w 0x209441a8355191d 0x1b40478e8f04ea 0x4dc4c781630532 0x3472e86eb008e))) (q (q (w 0xcc013858f004a 0x3a4414640478086 0x58c00c808f047e 0x174c6a0818b099e) (w 0x11c2248bc9135a 0x342a6858f0b86 0xcc0108027004a 0x11d47b740198086)) (q (w 0x942da80d901c6 0x1565638054808f 0x221202dca9114b9 0x108401288e500aa) (w 0x10c00c80470cc6 0xc0198021004e 0xd540778778808f 0x397402380cd09c2)))) (q (q (q (w 0x1084021800d0006 0x3403580330032 0x640198027004a 0x3b0433d8e32808f) (w 0x1ebc3b08a8b0602 0x2a444128f3b0afa 0x1d044d3865715f2 0x3447288850a92)) (q (w 0x643318421004a 0x840238831004e 0x2e24719400d8066 0x7430d87af06aa) (w 0x7c04a80e90b4a 0x10840218025001a 0xa9c2ee80270032 0xcc01080471062))) (q (q (w 0x48c4d38376801b 0x134c3d780e10ec2 0x169400e84a70ca6 0xc04190872d1d22) (w 0x3423d88b7056e 0x22940238831054e 0x9c01080190842 0x2cec245400d8066)) (q (w 0x2b8c02f89f9146a 0x2112006c00d02ca 0x1d6c28688231506 0x236446e8e0b0732) (w 0x1e4200cc00d0006 0x427a83971e2a 0x199c03684ed09e6 0xdac0e6862d0ece))))) (q (q (q (q (w 0x28547c1401d801a 0x243c0308a1b1086 0x245c3c8882709fa 0x6400e82a7001a) (w 0x20ec14187788043 0x3fd46998f671506 0xa9c01084631c22 0xdaa010c019003a)) (q (w 0x9e006854d0b8a 0x286c18b8a1510b1 0xaac3c68ff506f6 0x844ad800105be) (w 0x6400e82a7004e 0x1fac4674019801a 0x50a00ec0030d72 0x231c00c8e0b0eae))) (q (q (w 0x358c00e88d7025a 0x7600188d9001a 0xc03f80870cf9 0xe2c30f4021801a) (w 0x264c27a84f10786 0x644db8c43001a 0x283a013c01d0376 0x3c5413788e10e1a)) (q (w 0x85c27a839704ce 0x168435c84ed09e6 0x28ac0db876700da 0x3401381cd007e) (w 0x9e00e8019136e 0x14bc0b1849310d1 0x286c444890b011a 0x74006802708c6)))) (q (q (q (w 0x3cf47098f08804f 0x43c78740339a76 0x1fac22f89d910e2 0x1e944c989910066) (w 0x26243c18e0b0faa 0x3cf47268f08807f 0x25a450d81c7011a 0x3cea021c00d08c6)) (q (w 0x264c01f866b084a 0x3470587570086 0x17cc0138047854e 0x20a2013c01d0032) (w 0x7b41ae852f07ae 0xa741a98283075e 0x397c11083c70b32 0xf0c66d849b1ca2))) (q (q (w 0x13c433a8301072e 0x12f45cf86a90d62 0x26443c187e309ea 0x121c4c488131326) (w 0x16aa02ac00d1632 0x15202fcd491272 0x3740b1808d1436 0x1d9c0d5805f0fae)) (q (w 0x644db8b191886 0x740dd800d004e 0x1d9c35384ec80ab 0x1540e68e5513d6) (w 0x9c2a68019003a 0x264c01989908033 0xce00c8043001a 0x375c36982810591)))))) (q (q (q (q (q (w 0x221c3ed84fb007e 0xcc23187f91c22 0x204c3d287d50f76 0x6415385c51c16) (w 0x7400680270a9a 0x73402f87d68033 0x9e00681bb0cce 0x281c049821d08b5)) (q (w 0x1de4668826f0602 0x6ac33340338002 0x1d5c01989531346 0x23bc4a68eff1c16) (w 0x401382a7001a 0x153202ac01d0032 0x19642e2878d0556 0x40138055039a))) (q (q (w 0x66006801d0032 0x9dc7ca8b411f01 0x358c15a88dd025a 0xc46c800d0032) (w 0x13d45618f12803b 0x3c6453d848709e2 0x26ac14c88130fc6 0x1567ca830105fa)) (q (w 0x67c02a86571e8d 0x1b40b18c790576 0x397418089ab1d1e 0x740068f950bbe) (w 0x269a02ac01904ee 0x67c53d83a90252 0x202c092877e80bf 0x17c2d48f470802)))) (q (q (q (w 0x36c7ba82bb0456 0xbf417c81630356 0x3a3c041830100da 0x1ccc13b8f950bbe) (w 0x3400c8e0b1cba 0x15602a8693003a 0x17e0068ae711c1 0x2382034ce8f0f09)) (q (w 0x13b444384871012 0x1d7c27a8a0513f6 0x269c6fd8a3b0eae 0x1ae13b800d15aa) (w 0x209c7808a151435 0x154153800d0032 0x1d1203cc01d00c2 0xb147b384ff06a2))) (q (q (w 0x384415a8f8103d2 0x1e42318f950bbe 0x9dc02a82a70006 0x35ec47040798032) (w 0x22a411b407f801a 0x25e2318277056a 0x6403c85a900fe 0x342c488e080f3)) (q (w 0xc62053c01900ff 0x8dc16685cd0e8e 0x118c7088f8110a6 0x3e542ef82c51cda) (w 0x9dc70587d5121a 0x1ccc04180a7016b 0x1a4c4c48e5d13f6 0xc02a82a700f2))))) (q (q (q (q (w 0x31d44b240558032 0x4a44c989c91436 0x58427883a909ea 0x184339802d02c6) (w 0x64705875712b6 0x433388ef001a 0x2e203cc01d00aa 0x21d2053c06d158a)) (q (w 0x24e4092869b0146 0x19643c680a702c6 0x24fc450801d00f2 0x15472e800111de) (w 0x216203cc00d0032 0x3f1450a89c918ea 0xc0418882ac816f 0x21d443d8e590aaa))) (q (q (w 0x1e340308b531392 0x1b4450d8457016e 0x2e8c03c82a71fea 0x256c70587570f4a) (w 0x23bc49f88a1003a 0x15400689130002 0x1554138899c80f3 0x272443a845d1cb2)) (q (w 0x4a44c98b6b0822 0x13c41d484f509aa 0x58c3ab806318d2 0x19cc7058859005a) (w 0x23bc00c8eb70d2a 0x4333800d1226 0x2de00e807900aa 0x1b45628b0f0a6d)))) (q (q (q (w 0x4477893902c6 0x2fc4fd82e08173 0x271408a804d0e9a 0x2b1429781631392) (w 0x136000826f161e 0x244c50d83a700d1 0x1e7c285856e817f 0x29343a68c5d00f6)) (q (w 0x272443a89c5022a 0x2fc562852f02c6 0x3cc42c81ef009a 0x24c41d4839707ba) (w 0x1964659878d0172 0x6433381ab016e 0x4477893f1142 0x1e402a800d1226))) (q (q (w 0x1ae4606404d803a 0x3f1424b89a312a6 0x20dc33386950356 0x44a68eff1aca) (w 0x3415389890f06 0x22f42ba883680f3 0x244c35c813b1dea 0x1e340068e5d0e66)) (q (w 0x6402680790cb2 0x1ee02a8001003a 0x2d4c54882c11535 0x24c40518875024a) (w 0x1e432c878d00f6 0x23bc0008913009a 0x7402a88a1127e 0x8200cc00d0032)))))))) (q (q (q (q (q (q (q (w 0x5200ec0190496 0x8603080158132 0x18b40fc80930d2d 0x92c0e680731caa) (w 0x14bc4eb404d8042 0x2384443842115aa 0x3470587a50032 0x229c02188f080ab)) (q (w 0x5452040798032 0x10c4c88ad50682 0x6400e88d300f2 0x121c7aa8a44802b) (w 0x290203ccb191482 0x1ee31680990126 0x7400a807380e6 0x21fc16c40158032))) (q (q (w 0x92c46b8ff511a2 0x3400188c71ac6 0x7600a82a70032 0x38a2010c0190042) (w 0x7343168a2b0a9e 0x7400a800d0042 0x17cc02340218032 0x11e00a801d0042)) (q (w 0x13d40a186dd108d 0x1e944c9803f10a6 0xa9c70580430eae 0x5600a8021001a) (w 0x1d5c4c984f50285 0x382c021809d0122 0x11c00c80210d26 0x6400e8073002a)))) (q (q (q (w 0x9dc38688ce802b 0xc4638d630842 0x147c2c4401d801a 0x14bc67b80551cba) (w 0x74210800d00d6 0x7600a82770032 0x22a010c02f0029 0x13f42e48a151436)) (q (w 0xbe48b8f01121e 0x13f46998a151e9d 0x9dc1d180691326 0x184017809708c6) (w 0x74153800d002a 0x20c05a40218042 0x262472e89fb0e66 0xbe349807f0006))) (q (q (w 0x5400e82a70042 0x358c15a88dc8043 0xfe00a800d0006 0x2384001805f009d) (w 0x92c006890b1112 0x2092021c5a90032 0x1b403b816102f6 0x362440f87af1d1e)) (q (w 0x3447988e3038a 0x10c2318277054e 0x54010801d007e 0x3f7c08a8bd4807f) (w 0x22f4036816102c6 0x103c4c18749139e 0x3fd44548ef312ae 0xfc125846304ee))))) (q (q (q (q (w 0x10c15385a90032 0xbc00a8021003a 0x5600a801d054e 0x5446c80190099) (w 0x1d84019401d8006 0x5446c88ef1cba 0x1403c40218006 0xc043d28a07140a)) (q (w 0x162a481490afe 0x21d408a80bd1169 0x286c046852f02c6 0x24c41f88355000a) (w 0x1648980010842 0x258419180851fa1 0x1e9479a84f719a2 0x382c1e489a10ec2))) (q (q (w 0xa9c77f88151cba 0x23bc49f894d000a 0x6400188d91226 0x844a9800d003a) (w 0x2364000807b002a 0x15d2002c003002a 0xe9c239401d8276 0x3400188d9161e)) (q (w 0x1082010c015000a 0x3f145ad402f8032 0x3bd41f8897f10ea 0xbc498824b12a6) (w 0x447780190042 0x1400a800d1226 0x346a48026800b 0x46411e885e802b)))) (q (q (q (w 0x66416881d06a6 0xea43eb802d0ccd 0x23b2010c00d1136 0x34470882501a6) (w 0x59461d8060805f 0xce00180050c16 0x1b407682770b21 0x3f744ae8a1b02c2)) (q (w 0x7cc0b2800d0e96 0x3fc201fc033000a 0x2a0c53b8a1d0c86 0x10e0b28c3b01da) (w 0x29044d981ab12e5 0x5740b0806d00a2 0x284c001860b02ca 0x2902023c005102a))) (q (q (w 0x10a026cc4f16a6 0xfc0b28c3b008e 0x10e00180050c16 0x284c500893d005d) (w 0x2c3c40a861914fe 0x1b432c81d10056 0x4940b0848b00f6 0x1c0407e89f91522)) (q (w 0xc002860b02ca 0x20da017c043007e 0xce002803302ea 0x59461d810b0f19) (w 0x1864347403f8002 0x1e3432c81d10056 0x2c3c0ae816100a2 0xcc01f801b074e)))))) (q (q (q (q (q (w 0x3401788ef0002 0xc002860b02ca 0x362c0288d908037 0xbe191815d02c2) (w 0xce0b28c3b0856 0x281c37e8f3f0ce5 0x2a44092832302c2 0xcc38080fd13f2)) (q (w 0xfe001860b02ca 0x31aa002c0050036 0xd543a9801b8ab2 0xc3a021c779188a) (w 0x11e3bc8cd104e2 0x26dc2a682bd1b61 0x13e4f58849039a 0x140018235118d))) (q (q (w 0x13e00285dd009e 0xb1c422850d0281 0x146002800311ba 0x156002814d0f15) (w 0x15202fc64306f9 0x14032808d01ca 0x1454180e500a2 0x233c2f9847680a3)) (q (w 0x454243853d055e 0x3fd41538bf109da 0x26242328a010f3e 0x23740968823102a) (w 0x3400188d11196 0x15a202ac0050c62 0x1860068e0b0f4a 0x15400a8e13054e)))) (q (q (q (w 0x230c06084c080d7 0x25f203cc1771522 0x184153807b8376 0x1540358079001a) (w 0x343d28dde80c3 0x1ae403fce0b00d7 0x3fd2030c05100c2 0x255c488883508ca)) (q (w 0x1ee006807a810b 0x245c4a880710471 0x13f427d86e91152 0x1ec15385eb010a) (w 0x1e7c40a8a010e7a 0x3440987e31312 0x1ee06087ac80e3 0x264c22a864715b1))) (q (q (w 0x15a403c8d330f12 0x3470587a5000a 0x22e02a8015054e 0x22c035807900e1) (w 0x14402a80611c16 0x20045d1804280a3 0x10e70587570f4a 0x21fc46888cb11ba)) (q (w 0x1560068003118e 0x285400e8a4f00f5 0x18c023406182f6 0x22a448b885d00e3) (w 0x58a045c8f3128e 0x59c42b40918ce6 0x4547e988ed10e6 0x3f1424b89a70eea))))) (q (q (q (q (w 0x22c70587570182 0x1d5c4c489fb00c2 0xc2030c00d1c16 0x22f412d89930622) (w 0x9d42328e0f14de 0x239c470882500ee 0x1d5c4c486f9001a 0xc672e87331c16)) (q (w 0x22e41a8fb310e5 0x24e4148fb310d1 0xd4c42f8c13066d 0x81c04988bd103a) (w 0x1ccc70587570116 0x22e0068e5d0dd6 0x2760068f4f01a9 0x3439c8e130f11))) (q (q (w 0x22c0948090816b 0x2740608007016a 0x1ae472e873300c2 0x2b52030c05100aa) (w 0x22e0608fb51f8a 0x22c4b886c30159 0x382c40082a7128a 0x1e7c0108e5d0dd6)) (q (w 0x22e02a898913f6 0x5dc048c67302c1 0xa9c0358569049e 0x27ec70580550042) (w 0x156045800d1312 0x152045c53f1d11 0x262a028c05100c2 0x73443188c7058e)))) (q (q (q (w 0x39453489c100be 0xc032808d1506 0x14240574055800a 0x9ec2ab8c450aa6) (w 0x264c4c8876104fe 0x208c2328e5d0ef2 0x21fc46888cb11ba 0x1860068003118e)) (q (w 0x28fc057c1090659 0x9c72a81b71366 0x1ae42a689850b8a 0x3402a8061039a) (w 0x15ca02ac00500a2 0x14341a9854b0232 0x2374467884510c6 0x17c4e081cd118e))) (q (q (w 0x23454180e514d2 0x17e002800300ca 0xd542a489151cf9 0x208c46784651b7e) (w 0x3400188c71196 0x2dd41ed83c080c3 0x2614303864f045a 0x295439485e1063e)) (q (w 0x28ac3b3800f0e76 0xaac72a8a41036e 0x1964002800d057a 0x2bc4d940b7839a) (w 0x39543b384ed036e 0x15344c285c5004e 0x17c03081cd016e 0x14028800d00aa))))))) (q (q (q (q (q (q (w 0x3402188ca80ab 0x231c43f88d100aa 0x2902021c00311ba 0x17e0bd801d149e) (w 0x1862228fe11ca1 0x18dc3208d310a81 0x745208a3f0956 0x7602f800d1272)) (q (w 0x1dd45b580611e0d 0x269c02f801d1a66 0x1440218659009a 0x1861cf8822803b) (w 0x2b0a057c003118e 0x39444d584870532 0x384c6a289a70ffe 0x2de40987e3001a))) (q (q (w 0x3a3c55d82751069 0x58c333806d0356 0x4a412786b90e66 0x39743d280b70fbe) (w 0x2bc00680b51c16 0x23cc1cf883a815f 0x7602a801d015e 0x13b40ae80dd1e95)) (q (w 0xfd4216817b09ea 0x1ffc0a040af9206 0x3cfc13780dd0602 0x1b40408e8f027e) (w 0x140bd816102ba 0x214405140b59cba 0x14345258a3d107e 0x213c051883c816f)))) (q (q (q (w 0x3ae422a888d107e 0x1405a80b71326 0x1540578e0b0fe2 0x10c0288659009a) (w 0x29449a40b5803a 0x2d4052c9471152 0x10c32c804d015e 0x1aa05ac051003a)) (q (w 0x93c52081251522 0x10c32c8055001a 0x7470580b500a2 0x23cc286803080a3) (w 0x9d423280688063 0x13c400c839700ee 0x382c3ab84fd054e 0x1cf4018809309ea))) (q (q (w 0xc40528019801a 0x15400680510e7a 0x7605a8043003a 0x1a5433989a50ccd) (w 0x23b403b87588063 0x238441288e511d6 0x1dc0644043801a 0x34470882500a3)) (q (w 0x1a6118801c80ab 0x3412781650121 0x290203bc0030c16 0xc00e860b0f7a) (w 0x10ac548812500ee 0x74034800d049e 0x2b5479b8a5280d3 0x1c0461d81f300be))))) (q (q (q (q (w 0x5947f8815d022a 0x1a400e80030c16 0x214c5f882a6803b 0x208c2328a91108a) (w 0x34465810106fa 0xc70587a5025a 0x230a02fc8151402 0xc04388406982ee)) (q (w 0x286427681290966 0x208c2328853054e 0x1a442288c302f2 0x382c3d2805f000e) (w 0x3400188cb025a 0x1a60bb802e80bf 0x66c2d381a51cc1 0x6c40cc818b031e))) (q (q (w 0x17c0dd89b713f2 0x199a03bc01d007e 0x306c42a40918316 0x1b5a049c84b1036) (w 0x31a43bc8cd103ca 0x2384444890b11f6 0x2967058757001a 0x20bc41989af1069)) (q (w 0x2943fc8171104a 0x58c036809309fe 0x28043ab804f001a 0x1e9440a87cd1342) (w 0xa9c00e803f1c16 0x13c35c8129002a 0xfc02f81bb00d2 0x5603b8179003a)))) (q (q (q (w 0x120c27886a713c1 0x98c02c83ab13ca 0x12843b3800f02c6 0x2c644ca8123113e) (w 0x26dc027800d004e 0x1401f805f0376 0x3e03b8179003a 0x13fc429808b0149)) (q (w 0x48c0b1806d0126 0x1dc0bc800d0122 0xa9c02f81bb00d2 0x20545008e0b0f4a) (w 0x7401f804f002a 0x3dcc42a400f801e 0x3a00ac84b109e 0x404548400f8682))) (q (q (w 0x1c442240598006 0x382c3ab87a500b2 0x234443f88c7007e 0xc00688cb003a) (w 0x28540304059801e 0xc00e88c7007e 0x11a02cc059001e 0x382c03187570f4a)) (q (w 0x23444658059108a 0x3400188c710fe 0x11e007801d007e 0x3a141168eaf1511) (w 0x365c02584891d22 0x177465981c902c6 0x290434a8667024a 0x341278005010e)))))) (q (q (q (q (q (w 0x238438f88288097 0x1660068e0b0eae 0x17e006824f0d29 0xe3411685210c3d) (w 0x1e1c2a6860517d2 0x17c2ee801f16a6 0x7400280690096 0x3c0068047049e)) (q (w 0x3b8c40b882c8097 0x146028805f9066 0x8472e82a700b2 0x5840b181770252) (w 0x12c32c8fc50ce6 0xfc0078047049e 0x1052007c01d001a 0x180c26680230736))) (q (q (w 0x235c2d8865b0b5e 0x233c08b86b915de 0x29d40fe88cd1752 0x1ab435886750b8e) (w 0x20044d087cd0fc6 0x204c13783010eae 0x39647288e0b102a 0x218c027835311aa)) (q (w 0x234430588cb025a 0x3400188c710fe 0x341ad88e08047 0x21c44588872808f) (w 0x1b746a2835b09ea 0xfc541800d0d72 0x19ac40a89a10646 0x12e00e800f0046)))) (q (q (q (w 0x19d456a89a70d99 0x12c39e84f519f2 0x2a0c0068e0b1002 0x740078023007e) (w 0x2c6406e817c8097 0x9e0dd800d004e 0x21a44998301008d 0x15c3254047801a)) (q (w 0x203422a806501ca 0xa9c002800d164e 0x8c01f8027008e 0x9e025801d001e) (w 0xd400489b3117d 0x13c0e6884902ca 0x3401189b7004e 0x26007801d000a))) (q (q (w 0xd4c728830106b5 0x74463800f10c6 0x2422011c0030c16 0x238444488690146) (w 0xb4c3604027801a 0x142ca86ad05f2 0x39441808819006b 0x11e35c8ad5134e)) (q (w 0x24011889b0061 0x2e9c4344031801a 0x21c41d181ec8097 0x3af40d58ba7009f) (w 0xc0401a84f50096 0xc415389a71ca2 0x240118047001a 0x3a8a018c01d001e))))) (q (q (q (q (w 0x13c1a982f90532 0xbf427a81ab085a 0xd672e86eb006a 0xd418089a71ca1) (w 0x842f582a7004e 0x204c3f180470062 0x8c00e8009001e 0x3b02010c01d007e)) (q (w 0x4b44318353144a 0x8e0028003118e 0x58c430806d11bd 0x6ac6a08d970e66) (w 0x153422482d51cba 0x1774004800d0d72 0x14010801d0cb2 0x269c72d88608013))) (q (q (w 0x8c00285dd1b2e 0x9e00e800f0042 0xb5472c8605129d 0x1400689a70b1e) (w 0x840118009004e 0x7401f801d001e 0x15241aa82fa8013 0x231c0048421119e)) (q (w 0x3e00188dd0006 0x3cb200ec0090841 0x1e40bb805515e2 0x21c7058e5d00d6) (w 0x272010c00f003a 0x6672e87330032 0x8e01d80ad015d 0x8e40608c0d159d)))) (q (q (q (w 0x13d427684f1090e 0x1e7c00680230e7a 0x3c00e80211312 0x394c18086fc8043) (w 0x2b401d806b02ee 0x382c3d2801d128a 0x9e0108009001e 0x7401380230ad1)) (q (w 0x340078e0b0f4a 0x132010c021054e 0x1cc01040238076 0x2092013c00f0012) (w 0x3cfc1808e0f1ca6 0x1fc5488177024a 0x8400e8023004e 0x241254031801e))) (q (q (w 0x2045ca80b6806b 0x646898b6b015e 0xc0423d8f47006a 0x269c72e8e510dd6) (w 0x84004803115aa 0x3e013801d001e 0x20941f88549028d 0x209200cc8e511da)) (q (w 0x92c0898f0d02ea 0x290401482ff0532 0x2a440b08115024a 0x34011824f01fa) (w 0x182c004801d02ca 0x8600782310006 0x92c4d38fd30225 0x843fe815d022a))))))))) (q (q (q (q (q (q (q (q (w 0x3c00481650462 0x182c46384e1001f 0x86001801d119e 0x141c27f84570931) (w 0x2dc43cf85330a16 0x211c2a48ba10fd6 0x7d4476898907e2 0x3447388e111ca)) (q (w 0x74007803f0496 0x29f450340238012 0x9bc18081c108f6 0x229401f877919a2) (w 0x1401080090496 0x860078e0b0eae 0x21c00c40238046 0x3c00e803f0496))) (q (q (w 0x9e00688e10012 0x10c01d8b531109 0x241258027054e 0x9e006824f003a) (w 0x20041aa85c100cd 0xc606682071c16 0xfc1258003004e 0x8c004800f003a)) (q (w 0xec5a9801e804f 0x2382002c00f000a 0x14018800d0032 0xc011824f004e) (w 0xfc004824b001a 0x159a002c01d001e 0x23942168e5105d2 0x269c00e800f007e)))) (q (q (q (w 0x66010800d800a 0x269c06685c10e31 0x647058801001a 0x241258003000a) (w 0xe00e800f007e 0x1af400140058d76 0x3615880028013 0xa007c3670005)) (q (w 0x4f40014019868e 0x8609c8002803b 0xa011c3430005 0xd240014027824e) (w 0xd609a80028063 0xa01dc34b0005 0x84c001403f88b2 0x11e10c80028087))) (q (q (w 0xa025c2b30005 0xda4001404d867e 0x1564cd8002809f 0xa02bca430005) (w 0x342400140598c8a 0x18e45d800280c3 0xa032caed0005 0xae400140679172)) (q (w 0x1ae4de800280d3 0xa038c31b0005 0x140c0014073946e 0x1e653c800280ef) (w 0xa03fcbed0005 0x6bc001408b948e 0x2762fa80028123 0xa051cc950005))))) (q (q (q (q (w 0x30c400140a599be 0x2be0ab8002815b 0xa05ac6390005 0xbd400140b78176) (w 0x2ee0f880028173 0xa05ec0eb0005 0x174001407580ea 0x2fe552800280bb)) (q (w 0xa061c2890005 0xb2c00140c5837a 0x33607f80028193 0xa067cf570005) (w 0x69c00140d1841a 0x24fc08188748007 0x140443140d39142 0x384443440d591ba))) (q (q (w 0x29d445740db8e42 0x16745d640dd8186 0xfbc5fc40e18b3e 0x24bc315858712ce) (w 0x24d44488929125a 0x39743b088cf1212 0x20544d08e0b0f4a 0x104060805c81c7)) (q (w 0xbfc1cb88fe80bb 0x25444ab8023151e 0x30407a804700ea 0x2482011c04100ba) (w 0xc7417e4041810a 0x26dc02182650caa 0x10c06880be808f 0xb403189fe80bb)))) (q (q (q (w 0x2dc04f8039136a 0xe60648009000a 0x2dc2031c47712ad 0x18e247806307e2) (w 0xcbc4f7863101c6 0x17ac70587a50092 0x32400288130fc6 0x37ba01cc0090072)) (q (w 0x154045815d004e 0xc343598a831186 0x3240b280490c16 0xe601f80090072) (w 0x2daa042c54b12d9 0x1401140b79a66 0x286407a4023807e 0x241c042886a8183))) (q (q (w 0x21a2042c9211232 0x2e2068c9090cda 0x9b4135817f050e 0x118c05a80bd0112) (w 0x1e7c042892501a2 0x230c02c806b1312 0xd403d80990396 0x30408a80270042)) (q (w 0xe400480230192 0x13fc1fe40238462 0x195401b80e68073 0xde05f8261064e) (w 0xdc06e826f14c1 0x286c6b580c309be 0x2b5427a899108aa 0x23404981771a8a)))))) (q (q (q (q (q (w 0x8c0ae816300da 0x1401c89890f06 0x324024800913fe 0xe400a4037807e) (w 0xde50c8036802b 0x2400280311545 0x37b47b64031806e 0x84013811500ae)) (q (w 0x28544164059806a 0x3cdc035c465109e 0xe402c8ad51322 0x454004804901a2) (w 0x26243cf8037004e 0xc601f80c90062 0x1e7c5d988c300b1 0x59406480491312))) (q (q (w 0xc60188009007e 0x281a01bc04702c5 0xd34512804780f2 0x286401b80cf0076) (w 0xde01180310116 0x26403dc05913e9 0x397c3cf826f08b6 0xd401080c91312)) (q (w 0x11c02e803f0602 0x2401b8021006a 0x3f201bc0230062 0x59401988c3005e) (w 0x8e0118031006e 0xbe74080df1095 0x3cdc7a483f11189 0x21b47ea8b768063)))) (q (q (q (w 0x26243cf802f0062 0x1cb2017ce5d0ec2 0x3752007c04f001e 0x23744318a2d0ab6) (w 0x8fc4308c488067 0x3a4402284cb071a 0x153412f80ad0912 0xde0118005007e)) (q (w 0x8c02184af0331 0x16a023c0350042 0x26244fd837d1436 0x16e00480c90092) (w 0x264202ec08d00e5 0x2402d8a1b15aa 0x33402e804713fe 0x11c5d980230192))) (q (q (w 0xfc0648023019a 0x13c095803280b7 0x1cdc4674033869a 0xcc01d829911b6) (w 0x12472e87430cee 0x6ac26580750012 0x334021804504ce 0x11c01b8bb30192)) (q (w 0x32401180cd0346 0x38a2019c03f00b6 0x2874002809f0a9a 0x73406480cd0086) (w 0x8e01f80230066 0x32a019c9d31539 0x289c2b181e70402 0x20545098258806f))))) (q (q (q (q (w 0x1162f6825a8087 0x26c2ea812f1f69 0x270c2ef87b708da 0x26244fd82771f3a) (w 0x382c3ea8e5d0ec2 0xc8475a40478c2e 0x3cc2dc84f0809f 0x170400d405b8a32)) (q (w 0x3f0434e836d1756 0x1fc44c489fb1746 0x1d846228e0b1002 0x397a00dc6771cba) (w 0x259c00d8e591d66 0x24fa02ec98913f6 0x1ce2cd859d0f6e 0x21da03ac2f30075))) (q (q (w 0xbf40a581d5033e 0x22e1df83a88113 0x23602b878f0139 0x24e01180a102c5) (w 0x2663c68f170f45 0x37ec04dc8871d01 0x2456a80990002 0x1d844c489fb0046)) (q (w 0x125c04385751cba 0xce40e9409f8092 0x153401180ad931a 0x125c04f84db000a) (w 0x13b427a8d8e813f 0x397c0d083010966 0x286c587898913f6 0x8c049800b0012)))) (q (q (q (w 0xefc032409f813e 0x2b2032c09f000e 0x8c00280650a9a 0x194580816280cb) (w 0x177a032c0050a9a 0x27ec000809b8136 0x21c56a87d71312 0x222c7d3878c813f)) (q (w 0x372c24040ad9126 0x1fc02489fb14ba 0x2404f8575015a 0x8c032898913f6) (w 0xf9c356409f892e 0x1a6034885b033e 0xc0401d80930016 0x2a6c1a281fd069a))) (q (q (w 0x27c58780650726 0x1a401d40938046 0xd140fe834d0602 0x24c00383931536) (w 0x8c032809f161e 0x34c4fd809a80cb 0x740138ad51312 0x8c0328069822a)) (q (w 0x29c13b800080cb 0x39740b1806d1d1e 0x19601180650127 0x19202dc05b07d1) (w 0x1a1a032c02300d2 0x376a034c423012a 0x6640c08005008e 0x1db43c6819b032e))))))) (q (q (q (q (q (q (w 0x1a402488050046 0x27da023c0650b52 0x24aa034c02300e2 0x257a04ac0490d16) (w 0x96c3d0822b03be 0x15403681770086 0x4736809500ce 0x26244fd8e0b0092)) (q (w 0xb1472e87330106 0x1cc2948009012b 0x1f5413b8e591cbe 0x11c00080691c16) (w 0x19458a80650046 0x6340c7803a808f 0x3142ba809880d3 0xd3440280688133))) (q (q (w 0x1d8404c8a9b0137 0x26603280231cba 0x12f400b803d1165 0x159405580a907aa) (w 0x2e1c73684711f56 0x1f540c28651121a 0x10c37c89fb0e66 0x2c3c4c48e5d1c16)) (q (w 0x31c0b1806d011e 0x11c03280230002 0x5e0328b150132 0x2dac2468d030a1d) (w 0x366c13b846d1e6e 0x2343b68ded16da 0x45403080570146 0x7401a80270042)))) (q (q (q (w 0x177c1b2886c807b 0x12456a80d31e6e 0x9c08a80650f82 0x1a4c00b803d003a) (w 0x1f404d40178046 0xf601280230bbe 0xf400088050f19 0xf600b8065004a)) (q (w 0x2902023cf3713e9 0x9401e8021006a 0x16200bc065002e 0x3fc44c48a150f3e) (w 0x7cc00e80270e02 0x5c012c16502ba 0x16a404b8798802f 0x6c72f403d845e))) (q (q (w 0x16a401e8bc312b6 0x1ccc041822f0f32 0x6e01180171cba 0x2c03f80a100cd) (w 0x96c291803280b3 0x58c036808f00e2 0x2014034800104ee 0x1e4c4fd8733069a)) (q (w 0x8c00489891cba 0x252019c01b002e 0x9dc7ca862900fe 0x1cc40280690002) (w 0x382c3c987d5069a 0x5c01180330012 0x600d8b150036 0x24c44e280130ad5))))) (q (q (q (q (w 0x1e64039895b0f1a 0x20c70587d5007a 0x28a00dce5d0e66 0xce04880611b82) (w 0x324c2bf82b51b75 0xf64c489fb1f2a 0x27ec01e89c50afd 0x11c4753403d9312)) (q (w 0x9dc7ca8629142a 0x2dac5cb897680c3 0x1845e189c5068a 0xd400d8033007a) (w 0x454010801d004e 0x600b80230002 0x6e00080930045 0x249a019c731015d))) (q (q (w 0x285450d82b5124a 0x9dc01980db1a66 0x8401a8a410046 0x6c00e80270002) (w 0x27142b54033802e 0x24fc450895b1262 0x7408a80331226 0xd45208013004e)) (q (w 0x5c000801b0042 0x4c3e080ba8027 0x8400e80351482 0x601280010036) (w 0x1f5c009ca5b0045 0x2400080050a9a 0x142b88dda802f 0x6644458a230ee2)))) (q (q (q (w 0x8c00f819b032e 0x1b3c30a8cd68037 0x11546b5836514c2 0x382c4008ad51322) (w 0x206c2328a5c803f 0x7c54880339096 0x1244c489fb0072 0x15d4002854d0f0e)) (q (w 0x2400b80490036 0x1a8a00bc0010046 0x128428a8ad51032 0x2cc5bf874f0956) (w 0x58c05080b1010e 0x14b200dc00b00aa 0x205c247854911fa 0x215442780fb08ba))) (q (q (w 0x297441f88451096 0x1e7c3cb8039002a 0x1534009898913f6 0x204c3f185eb000a) (w 0x16400d80490012 0x40118017018e 0x2dac5bb8a3c802b 0xb1c6ef808715aa)) (q (w 0x39743b0898913f6 0x5740bd801e802f 0x2401180171522 0x7644c64017802a) (w 0x38c031832e8037 0x17ac00d898913f6 0x142a680170092 0x8c00488130fc6)))))) (q (q (q (q (q (w 0x5600a80010c62 0x5e0038acf0751 0x6e0248d330739 0x285401ec7f702b9) (w 0x5a00dc0490036 0x5dc00f40178012 0xe40ae84970066 0x4009898913f6)) (q (w 0x5c02480090a9a 0xce00a8023000a 0x5c0198ecb0035 0x377a00ac0150012) (w 0x1d443b4017807a 0x14c0bf8d97001e 0x13c02d84490bba 0xb8c3eb80d9158a))) (q (q (w 0x1222007c15d02c6 0x28479285dd19de 0x12c03b899500de 0x4011800f0016) (w 0x174414400f82c6 0x18f413a882f1076 0x16a472e87331d1e 0x6e03687d7158a)) (q (w 0x88c3968cd50075 0x29403c8b39130a 0x2c025805900ee 0x8c0b1800f0036) (w 0x14004854d0c62 0x20aa005c001002a 0x20444780511c1e 0xc8c0b18299019e)))) (q (q (q (w 0x397440987e3131e 0x8c16a80890602 0x5400280090a9a 0x7a007c00b0002) (w 0x26244fd8ddf1522 0x5ec56a80b68037 0x3c0ae801b0a5e 0x5400480230016)) (q (w 0x20a402f882a8017 0xfa41808e5f04ea 0x3e2a682d505fa 0x246448f8ad50ec9) (w 0x5c0208a91120e 0x18f44c489fb1bbe 0x1f8c2f58e5d0e66 0xea40078b011026))) (q (q (w 0x58c036802b0052 0x240058007092e 0x8c00a80050a9a 0xe5c1d440078002) (w 0xe947de400b870e 0xd340fe8a9d0076 0x1ccc72c804304b6 0xf2c01b400f9cba)) (q (w 0x22b46238ba11dde 0x208c41688331d5a 0x3c13a882f106a 0x1eec70588010ec2) (w 0x3974399863d1026 0x15344fb86930016 0x560b1806d100a 0x208c5c3871b0005))))) (q (q (q (q (w 0x39743a1827506da 0x2c754800f002f 0x20140b1806d002a 0x39743b085290012) (w 0x1c318802313ee 0x2e002854d0002 0x2a3414682430075 0x21f421385e90c96)) (q (w 0x3e1e28be5177e 0x561c485831fc5 0x9d4560401b801e 0x46011801100d2) (w 0x2f9402680d70851 0xf145df8cfd001e 0x5fc52e8455002a 0x153400980490046))) (q (q (w 0x82427c400f8002 0x89c1628a65200e 0x397c72c804304b6 0x109c2f48cd70b42) (w 0x2efc0068be510fa 0xb8400a801b078a 0x4c007817715aa 0x27ec2a680010046)) (q (w 0x57472e87331312 0x1f8c00485eb00da 0x23c00880c71026 0x14005880502c6) (w 0x2a34325400f800e 0x1141764015829a 0x5dc08880d509ea 0xed419582750c52)))) (q (q (q (w 0xec14c800d01ae 0x111c2f081fb002a 0xd340ec897b0b7e 0x26244fd854d1d52) (w 0x1f8c72e87330ec2 0x1b40ae88051026 0x5b2006c163011e 0x82454e8df709f2)) (q (w 0x10c12d82c50456 0x3aa400b86911cbe 0x44063800f001a 0x1b404780090bd6) (w 0x1ccc3f1880502c6 0x12472e88130ec2 0x10d400080230016 0x1c58a8005000e))) (q (q (w 0x6ac18080028013 0x33c03682ff05f2 0x24011880502c6 0xe0038b15000e) (w 0x2743b681810205 0x1e01a8021022a 0x2601a801d0115 0x2244005c10310d9)) (q (w 0x15a2006cad51e6e 0x124346802f142a 0x26243cf89fb0012 0x7401381150026) (w 0x15340008003000e 0x2db40054001800a 0x38440987e3173e 0x2b545b584f51896)))))))) (q (q (q (w 0x2608a801d004e 0x3443fc80310015 0x1f8c00480490bd6 0x2624409879f0f76) (w 0x9c08a80050002 0xbfa000c003003a 0x741d4802d0032 0xd4171802101b2)) (q (w 0x1ea000c0010006 0x2600e80350042 0x3cdc06884ff00d5 0x1e7c2bf857d010a) (w 0x2456a898913f6 0x1400089890f3e 0xc00e8027022a 0x139400380028003))) (q (w 0x17ac00640058002 0x45402488130fc6 0x14001801d004e 0x15c6f68046800f) (w 0x400280070176 0x8400e8027006a 0xfc0128003022a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  intro h31 h32 h48 h55 h59 h61 h62 h75 h79 h95 h96 h97 h112 h123 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2523580 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3873,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1027,Z1882,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R u79 Z328 79),Z3984,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u32 Z1200 32),Z2056,(R u62 Z2977 62)⟩,⟨⟨Z581,Z4095,Z581,Z581⟩,Z1394,Z2231,Z3445⟩,⟨Z830,(R u34 (R u1 Z1668 1) 34),(R (R u48 Z2460 48) u64 64),Z3684⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3900,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1071,(R u34 Z1923 34),(R u62 Z2768 62)⟩,⟨⟨Z349,Z4009,Z349,Z349⟩,Z1248,Z2094,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R Z640 u15 15),Z4119,(R Z640 u15 15),(R Z640 u15 15)⟩,Z1429,(R Z2271 u112 112),Z3517⟩,⟨(R u82 Z909 82),Z1756,(R u98 (R u82 Z2577 82) 98),Z3741⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3921,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1109 82),(R Z1984 u55 55),Z2898⟩,⟨⟨Z403,Z4030,Z403,Z403⟩,(R u18 Z1293 18),(R u34 Z2132 34),(R u62 Z3194 62)⟩,⟨⟨Z671,Z4146,Z671,Z671⟩,(R u125 Z1482 125),(R Z2324 u111 111),Z3575⟩,⟨Z948,(R Z1794 u97 97),(R Z2643 u119 119),Z3792⟩⟩,⟨⟨⟨Z275,Z3943,Z275,Z275⟩,Z1158,Z2018,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R Z455 u75 75),Z4053,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1337,(R Z2191 u59 59),Z3327⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u95 95) u111 111),(R u32 Z1514 32),(R (R Z2376 u112 112) u126 126),Z3619⟩,⟨(R u18 Z973 18),(R u98 Z1836 98),Z2680,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3878,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1039,Z1894,(R u125 Z2734 125)⟩,⟨⟨Z332,Z3993,Z332,Z332⟩,Z1212,Z2065,Z2995⟩,⟨⟨Z610,Z4104,Z610,Z610⟩,(R u32 Z1401 32),(R u48 Z2240 48),Z3451⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1735 98),Z2511,Z3697⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3906,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1077 18),(R u98 Z1938 98),Z2795⟩,⟨⟨Z377,Z4013,Z377,Z377⟩,Z1260,Z2102,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u79 Z648 79),Z4125,(R u79 Z648 79),(R u79 Z648 79)⟩,(R Z1441 u96 96),Z2280,Z3536⟩,⟨(R u82 (R Z916 u66 66) 82),Z1766,Z2594,Z3760⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3926,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1120 82),Z1997,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z415 1),Z4036,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u18 Z1303 18),(R u98 Z2148 98),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨Z709,Z4150,Z709,Z709⟩,(R u125 Z1493 125),(R u62 (R u48 Z2332 48) 62),Z3589⟩,⟨Z952,(R u34 Z1800 34),Z2652,Z3801⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3949,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1179 u95 95) u119 119),(R u48 Z2025 48),Z2948⟩,⟨⟨Z491,Z4058,Z491,Z491⟩,Z1349,Z2198,Z3337⟩,⟨(R u48 Z790 48),Z1534,(R u63 (R u48 Z2388 48) 63),Z3635⟩,⟨(R u18 Z985 18),(R u98 Z1841 98),Z2691,Z3847⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3882,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1048,Z1905,(R u125 Z2746 125)⟩,⟨⟨Z336,Z3997,Z336,Z336⟩,Z1224,Z2077,(R Z3017 u126 126)⟩,⟨⟨(R Z615 u75 75),Z4109,(R Z615 u75 75),(R Z615 u75 75)⟩,(R u32 Z1407 32),Z2252,Z3489⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1740 98),(R Z2537 u97 97),Z3716⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3911,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1087 18),(R u98 Z1948 98),Z2859⟩,⟨⟨Z387,Z4020,Z387,Z387⟩,Z1267,(R Z2112 u97 97),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z653,Z4129,Z653,Z653⟩,Z1452,(R Z2299 u61 61),Z3542⟩,⟨Z926,Z1777,(R (R Z2616 u55 55) u59 59),Z3765⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3932,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1130,(R (R Z2009 u111 111) u119 119),Z2912⟩,⟨⟨(R u1 Z423 1),Z4042,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1319 82),(R u98 Z2157 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z721,Z4156,Z721,Z721⟩,(R u32 Z1502 32),(R u62 Z2339 62),Z3595⟩,⟨Z963,(R u34 Z1811 34),Z2656,Z3816⟩⟩,⟨⟨⟨Z304,Z3955,Z304,Z304⟩,(R u32 Z1184 32),(R u48 Z2031 48),Z2958⟩,⟨⟨(R Z509 u66 66),Z4062,(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1367 u31 31) u59 59),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3380⟩,⟨(R u48 Z795 48),(R u32 Z1620 32),(R u63 Z2399 63),Z3642⟩,⟨(R u82 Z1000 82),Z1866,Z2699,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3886,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1063,(R u34 Z1916 34),Z2757⟩,⟨⟨(R u79 Z343 79),Z4005,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1235,Z2088,Z3091⟩,⟨⟨Z628,Z4114,Z628,Z628⟩,Z1418,Z2259,Z3496⟩,⟨(R u82 Z902 82),Z1751,(R u34 (R u18 Z2551 18) 34),Z3726⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3915,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1095 18),Z1971,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z395,Z4026,Z395,Z395⟩,Z1285,(R u34 Z2122 34),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨(R u79 Z658 79),Z4142,(R u79 Z658 79),(R u79 Z658 79)⟩,(R (R Z1470 u31 31) u61 61),(R u125 Z2319 125),Z3559⟩,⟨Z937,Z1789,Z2630,Z3786⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3936,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1153 u31 31) u55 55),Z2014,Z2932⟩,⟨⟨(R u65 Z441 65),Z4046,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1329 82),Z2166,Z3321⟩,⟨⟨(R (R u79 (R Z771 u75 75) 79) u95 95),Z4162,(R (R u79 (R Z771 u75 75) 79) u95 95),(R (R u79 (R Z771 u75 75) 79) u95 95)⟩,(R u62 Z1509 62),(R u48 Z2344 48),Z3615⟩,⟨Z969,(R u98 Z1826 98),Z2671,Z3829⟩⟩,⟨⟨⟨Z316,Z3959,Z316,Z316⟩,Z1192,Z2043,Z2968⟩,⟨⟨Z528,Z4083,Z528,Z528⟩,(R (R (R Z1390 u75 75) u95 95) u123 123),Z2226,Z3397⟩,⟨(R u79 Z805 79),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u48 Z2453 48),Z3661⟩,⟨(R u82 Z1011 82),Z1875,Z2710,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3874,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1032,Z1886,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z329,Z3985,Z329,Z329⟩,(R u32 Z1202 32),(R Z2059 u112 112),(R u62 Z2978 62)⟩,⟨⟨Z585,Z4097,Z585,Z585⟩,(R u32 Z1395 32),Z2233,Z3446⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1669 1) 34),(R (R u48 Z2461 48) u64 64),Z3686⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3901,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1072,(R u98 Z1932 98),Z2776⟩,⟨⟨Z353,Z4010,Z353,Z353⟩,Z1251,Z2096,Z3111⟩,⟨⟨(R u79 Z645 79),Z4120,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1430,(R Z2274 u112 112),Z3521⟩,⟨(R u82 Z910 82),Z1763,(R u98 (R u82 Z2583 82) 98),Z3756⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3922,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1113 82),Z1985,Z2901⟩,⟨⟨Z404,Z4031,Z404,Z404⟩,(R u18 Z1297 18),(R u34 Z2134 34),(R u62 Z3195 62)⟩,⟨⟨Z674,Z4147,Z674,Z674⟩,Z1490,Z2329,Z3579⟩,⟨Z949,(R Z1795 u97 97),(R (R Z2645 u119 119) u123 123),Z3794⟩⟩,⟨⟨⟨Z287,Z3944,Z287,Z287⟩,Z1161,(R u48 Z2019 48),(R u125 Z2943 125)⟩,⟨⟨(R Z483 u2 2),Z4054,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1341,(R Z2193 u59 59),Z3328⟩,⟨(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111),(R u62 (R u32 Z1515 32) 62),(R (R Z2378 u112 112) u126 126),Z3620⟩,⟨(R u18 Z974 18),(R u98 Z1837 98),Z2681,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1043,(R Z1900 u97 97),(R u125 Z2735 125)⟩,⟨⟨Z333,Z3994,Z333,Z333⟩,Z1214,Z2067,Z3007⟩,⟨⟨Z611,Z4106,Z611,Z611⟩,Z1403,(R u48 Z2241 48),Z3456⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1736 98),Z2512,Z3703⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3907,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1081 18),(R u98 Z1942 98),(R Z2801 u126 126)⟩,⟨⟨Z378,Z4014,Z378,Z378⟩,Z1262,Z2103,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z650,Z4126,Z650,Z650⟩,(R Z1442 u96 96),Z2281,Z3538⟩,⟨Z917,Z1768,Z2597,Z3762⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3928,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1121 82),(R (R Z2005 u111 111) u119 119),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4038,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1306 18),(R u98 Z2151 98),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨Z718,Z4153,Z718,Z718⟩,(R Z1494 u95 95),(R u48 Z2333 48),Z3591⟩,⟨Z960,(R u34 Z1801 34),Z2653,Z3803⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3950,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1180 u95 95) u119 119),(R u48 Z2026 48),(R u125 Z2955 125)⟩,⟨⟨Z492,Z4059,Z492,Z492⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2217 u111 111) u123 123),Z3339⟩,⟨(R u32 Z791 32),(R (R Z1548 u96 96) u126 126),(R u63 (R u48 Z2390 48) 63),Z3637⟩,⟨(R u82 Z997 82),Z1852,Z2694,Z3848⟩⟩⟩,⟨⟨⟨⟨Z88,Z3883,Z88,Z88⟩,Z1051,(R u34 Z1906 34),(R Z2749 u119 119)⟩,⟨⟨(R u79 Z340 79),Z3998,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1227,Z2080,Z3071⟩,⟨⟨(R Z616 u75 75),Z4110,(R Z616 u75 75),(R Z616 u75 75)⟩,(R u32 Z1411 32),Z2253,Z3491⟩,⟨(R u18 Z894 18),(R u98 Z1742 98),(R Z2538 u97 97),Z3718⟩⟩,⟨⟨⟨Z172,Z3912,Z172,Z172⟩,(R u18 Z1088 18),Z1955,Z2872⟩,⟨⟨Z388,Z4022,Z388,Z388⟩,Z1273,(R Z2115 u97 97),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z654,Z4130,Z654,Z654⟩,Z1455,(R Z2300 u61 61),Z3543⟩,⟨Z934,Z1778,(R (R Z2619 u55 55) u59 59),Z3773⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3933,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1132,(R (R Z2010 u111 111) u119 119),Z2920⟩,⟨⟨(R u1 Z424 1),Z4043,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1323 82),(R u98 Z2158 98),Z3317⟩,⟨⟨Z722,Z4158,Z722,Z722⟩,(R u32 Z1503 32),(R u62 (R u48 Z2341 48) 62),Z3596⟩,⟨Z964,(R u34 Z1813 34),Z2664,Z3823⟩⟩,⟨⟨⟨Z306,Z3956,Z306,Z306⟩,(R u32 Z1187 32),Z2034,(R Z2962 u123 123)⟩,⟨⟨(R Z511 u66 66),Z4063,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1369,(R (R (R Z2222 u75 75) u111 111) u123 123),Z3384⟩,⟨(R u48 (R u32 Z796 32) 48),(R u32 Z1623 32),(R u48 Z2446 48),Z3644⟩,⟨(R u82 Z1007 82),Z1867,Z2700,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3895,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1064,(R u34 Z1917 34),(R u62 Z2761 62)⟩,⟨⟨(R u79 Z344 79),Z4006,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1236,Z2089,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z637,Z4116,Z637,Z637⟩,Z1423,Z2265,Z3498⟩,⟨(R u82 Z903 82),Z1752,(R u34 (R u18 Z2557 18) 34),Z3733⟩⟩,⟨⟨⟨Z194,Z3916,Z194,Z194⟩,(R u82 Z1103 82),(R Z1979 u55 55),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z398,Z4027,Z398,Z398⟩,Z1286,(R u34 Z2125 34),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨(R u79 Z659 79),Z4143,(R u79 Z659 79),(R u79 Z659 79)⟩,(R (R Z1471 u31 31) u61 61),Z2320,Z3560⟩,⟨Z938,Z1790,Z2636,Z3787⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3937,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1154 u31 31) u55 55),Z2015,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z449 65),Z4047,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1331 82),Z2170,Z3323⟩,⟨⟨(R (R u79 (R Z772 u75 75) 79) u111 111),Z4163,(R (R u79 (R Z772 u75 75) 79) u111 111),(R (R u79 (R Z772 u75 75) 79) u111 111)⟩,(R u62 Z1510 62),(R u62 (R u48 Z2345 48) 62),Z3616⟩,⟨Z970,(R u98 Z1827 98),Z2673,Z3830⟩⟩,⟨⟨⟨Z319,Z3981,Z319,Z319⟩,(R u32 Z1196 32),Z2044,Z2969⟩,⟨⟨Z532,Z4088,Z532,Z532⟩,(R (R Z1391 u75 75) u123 123),(R u48 Z2228 48),Z3417⟩,⟨(R u79 Z808 79),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u48 Z2456 48) u64 64),Z3665⟩,⟨(R u82 Z1012 82),Z1877,Z2719,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1037,Z1892,(R u125 Z2731 125)⟩,⟨⟨Z330,Z3986,Z330,Z330⟩,Z1205,(R Z2063 u112 112),Z2989⟩,⟨⟨Z604,Z4099,Z604,Z604⟩,(R u32 Z1399 32),(R u48 Z2235 48),Z3447⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1719 34),Z2488,Z3688⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3902,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1074,(R u98 Z1936 98),Z2782⟩,⟨⟨Z362,Z4011,Z362,Z362⟩,Z1256,Z2097,Z3113⟩,⟨⟨(R u79 Z646 79),Z4121,(R u79 Z646 79),(R u79 Z646 79)⟩,Z1436,(R Z2275 u112 112),Z3524⟩,⟨(R u82 Z912 82),Z1764,(R u98 (R u82 Z2586 82) 98),Z3758⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3923,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1114 82),Z1988,Z2904⟩,⟨⟨Z405,Z4032,Z405,Z405⟩,(R u18 Z1299 18),(R u34 Z2137 34),(R u62 Z3196 62)⟩,⟨⟨Z694,Z4148,Z694,Z694⟩,(R u125 Z1491 125),(R u48 Z2330 48),Z3582⟩,⟨Z950,(R Z1796 u97 97),(R (R Z2646 u119 119) u123 123),Z3799⟩⟩,⟨⟨⟨Z288,Z3945,Z288,Z288⟩,Z1167,(R u48 Z2020 48),(R u125 Z2944 125)⟩,⟨⟨Z486,Z4055,Z486,Z486⟩,Z1343,(R Z2195 u59 59),Z3333⟩,⟨Z777,(R u62 (R u32 Z1516 32) 62),(R (R Z2379 u112 112) u126 126),Z3632⟩,⟨(R u18 Z981 18),(R u98 Z1838 98),Z2682,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1044,(R Z1901 u97 97),Z2736⟩,⟨⟨(R u79 Z334 79),Z3995,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1215,Z2070,(R Z3013 u126 126)⟩,⟨⟨(R Z613 u75 75),Z4107,(R Z613 u75 75),(R Z613 u75 75)⟩,Z1404,(R u48 Z2242 48),Z3458⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1737 98),Z2513,Z3704⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3908,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1082 18),(R u98 Z1943 98),(R Z2804 u126 126)⟩,⟨⟨Z379,Z4017,Z379,Z379⟩,Z1264,Z2106,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z651,Z4127,Z651,Z651⟩,(R Z1446 u96 96),(R Z2297 u61 61),Z3539⟩,⟨Z922,Z1769,Z2598,Z3763⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3929,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1126,(R Z2006 u111 111),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4039,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1308 18),(R u98 Z2152 98),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨Z719,Z4154,Z719,Z719⟩,Z1500,(R u62 Z2335 62),Z3593⟩,⟨Z961,(R u34 Z1802 34),Z2654,Z3806⟩⟩,⟨⟨⟨Z300,Z3951,Z300,Z300⟩,(R (R Z1181 u95 95) u119 119),(R u48 Z2028 48),(R u125 Z2956 125)⟩,⟨⟨Z497,Z4060,Z497,Z497⟩,(R (R Z1364 u31 31) u59 59),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3341⟩,⟨(R u48 Z792 48),(R u32 Z1617 32),(R u63 Z2394 63),Z3639⟩,⟨(R u82 Z998 82),Z1854,Z2696,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3884,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1052,(R u34 Z1910 34),Z2753⟩,⟨⟨(R u79 Z341 79),Z4002,(R u79 Z341 79),(R u79 Z341 79)⟩,(R Z1229 u96 96),Z2083,Z3085⟩,⟨⟨Z618,Z4111,Z618,Z618⟩,(R u32 Z1412 32),Z2257,Z3493⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2539 u97 97),Z3719⟩⟩,⟨⟨⟨Z184,Z3913,Z184,Z184⟩,(R u18 Z1089 18),Z1958,Z2875⟩,⟨⟨Z389,Z4023,Z389,Z389⟩,Z1274,Z2117,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R u79 Z656 79),Z4131,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1464,(R Z2302 u61 61),Z3546⟩,⟨Z935,Z1779,(R (R Z2620 u55 55) u59 59),Z3774⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3934,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1141,Z2011,Z2921⟩,⟨⟨(R u1 Z426 1),Z4044,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1325 82),(R u98 Z2160 98),Z3318⟩,⟨⟨Z723,Z4159,Z723,Z723⟩,(R u62 (R u32 Z1504 32) 62),(R u48 Z2342 48),Z3613⟩,⟨Z966,(R u34 Z1814 34),Z2665,Z3826⟩⟩,⟨⟨⟨Z307,Z3957,Z307,Z307⟩,(R u32 Z1190 32),Z2040,Z2965⟩,⟨⟨Z520,Z4079,Z520,Z520⟩,(R (R Z1388 u75 75) u95 95),Z2223,Z3390⟩,⟨(R u48 (R u32 Z797 32) 48),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u48 Z2448 48),Z3651⟩,⟨(R u82 Z1009 82),Z1868,Z2706,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3896,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1065,(R u34 Z1918 34),(R u62 Z2762 62)⟩,⟨⟨Z345,Z4007,Z345,Z345⟩,Z1242,Z2091,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z638,Z4117,Z638,Z638⟩,Z1424,Z2269,Z3503⟩,⟨(R u82 Z906 82),Z1753,(R u34 (R u18 Z2560 18) 34),Z3735⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3918,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1107 82),(R Z1982 u55 55),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z399,Z4028,Z399,Z399⟩,Z1288,(R u34 Z2128 34),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R u79 Z660 79),Z4144,(R u79 Z660 79),(R u79 Z660 79)⟩,(R (R Z1473 u31 31) u61 61),(R u125 Z2321 125),Z3561⟩,⟨Z940,Z1791,(R (R Z2641 u119 119) u123 123),Z3789⟩⟩,⟨⟨⟨Z244,Z3938,Z244,Z244⟩,(R (R Z1155 u31 31) u55 55),(R u48 Z2016 48),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z450 65),Z4048,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1332 82),Z2172,Z3324⟩,⟨⟨(R (R (R u79 (R Z773 u75 75) 79) u95 95) u111 111),Z4165,(R (R (R u79 (R Z773 u75 75) 79) u95 95) u111 111),(R (R (R u79 (R Z773 u75 75) 79) u95 95) u111 111)⟩,(R u32 Z1512 32),Z2362,Z3617⟩,⟨(R u18 Z971 18),(R u98 Z1828 98),Z2678,Z3831⟩⟩,⟨⟨⟨(R Z322 u15 15),Z3982,(R Z322 u15 15),(R Z322 u15 15)⟩,(R u32 Z1197 32),Z2047,(R u62 Z2971 62)⟩,⟨⟨(R Z533 u15 15),Z4091,(R Z533 u15 15),(R Z533 u15 15)⟩,(R (R (R Z1392 u75 75) u95 95) u123 123),(R u48 Z2229 48),Z3422⟩,⟨Z814,(R u34 (R u1 Z1663 1) 34),(R (R u48 Z2458 48) u64 64),Z3670⟩,⟨Z1023,Z1880,(R (R Z2721 u55 55) u61 61),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1038,Z1893,Z2733⟩,⟨⟨(R u79 Z331 79),Z3991,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1211,Z2064,Z2994⟩,⟨⟨Z607,Z4103,Z607,Z607⟩,(R u32 Z1400 32),(R u48 Z2236 48),Z3449⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R Z1729 u2 2) 34),Z2499,Z3691⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3904,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1076,(R u98 Z1937 98),Z2783⟩,⟨⟨Z374,Z4012,Z374,Z374⟩,Z1259,Z2100,Z3117⟩,⟨⟨(R u79 Z647 79),Z4122,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1440,Z2276,Z3525⟩,⟨(R u82 Z914 82),Z1765,(R u98 (R u82 Z2587 82) 98),Z3759⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3924,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1115 82),Z1991,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z406,Z4034,Z406,Z406⟩,(R u18 Z1302 18),(R u98 Z2145 98),(R u62 Z3197 62)⟩,⟨⟨Z695,Z4149,Z695,Z695⟩,(R u125 Z1492 125),(R u48 Z2331 48),Z3587⟩,⟨Z951,Z1799,Z2647,Z3800⟩⟩,⟨⟨⟨Z289,Z3947,Z289,Z289⟩,(R (R Z1177 u95 95) u119 119),Z2021,Z2946⟩,⟨⟨Z488,Z4057,Z488,Z488⟩,Z1344,(R Z2196 u59 59),Z3335⟩,⟨(R u32 Z789 32),Z1532,(R u63 (R u48 Z2385 48) 63),Z3633⟩,⟨(R u18 Z983 18),(R u98 Z1839 98),Z2690,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1046,(R Z1903 u97 97),(R u125 Z2744 125)⟩,⟨⟨(R u79 Z335 79),Z3996,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1218,Z2076,(R Z3016 u126 126)⟩,⟨⟨(R Z614 u75 75),Z4108,(R Z614 u75 75),(R Z614 u75 75)⟩,(R u32 Z1406 32),Z2247,Z3488⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1739 98),Z2525,Z3706⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3910,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u18 Z1083 18),(R u98 Z1944 98),(R Z2805 u126 126)⟩,⟨⟨Z380,Z4018,Z380,Z380⟩,Z1265,(R Z2111 u97 97),(R Z3121 u123 123)⟩,⟨⟨Z652,Z4128,Z652,Z652⟩,Z1447,Z2298,Z3540⟩,⟨Z924,Z1770,(R (R Z2615 u55 55) u59 59),Z3764⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3930,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1129,(R (R Z2008 u111 111) u119 119),(R Z2911 u128 128)⟩,⟨⟨(R u1 Z421 1),Z4040,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1316 82),(R u98 Z2154 98),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨Z720,Z4155,Z720,Z720⟩,(R u32 Z1501 32),(R u62 Z2337 62),Z3594⟩,⟨Z962,(R u34 Z1810 34),Z2655,Z3813⟩⟩,⟨⟨⟨Z303,Z3954,Z303,Z303⟩,Z1182,(R u48 Z2029 48),(R u125 Z2957 125)⟩,⟨⟨Z498,Z4061,Z498,Z498⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2220 u75 75) u123 123),Z3357⟩,⟨(R u48 (R u32 Z793 32) 48),(R u32 Z1618 32),(R u63 Z2396 63),Z3641⟩,⟨(R u82 Z999 82),Z1860,Z2697,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3885,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1053,(R u34 Z1911 34),(R u62 Z2755 62)⟩,⟨⟨Z342,Z4003,Z342,Z342⟩,(R Z1234 u96 96),Z2086,Z3087⟩,⟨⟨Z626,Z4112,Z626,Z626⟩,(R u32 Z1413 32),Z2258,Z3495⟩,⟨(R u82 Z901 82),Z1746,Z2541,Z3722⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3914,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1094 18),Z1959,Z2878⟩,⟨⟨Z394,Z4024,Z394,Z394⟩,Z1277,(R u34 Z2119 34),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R u79 Z657 79),Z4141,(R u79 Z657 79),(R u79 Z657 79)⟩,(R (R Z1469 u31 31) u61 61),(R u125 Z2310 125),Z3553⟩,⟨Z936,Z1780,Z2624,Z3784⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3935,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1151 u31 31) u55 55),(R u48 Z2013 48),Z2922⟩,⟨⟨(R u65 Z440 65),Z4045,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1328 82),(R u98 Z2163 98),Z3319⟩,⟨⟨(R u79 Z752 79),Z4160,(R u79 Z752 79),(R u79 Z752 79)⟩,(R u62 Z1507 62),(R u62 (R u48 Z2343 48) 62),Z3614⟩,⟨Z967,Z1824,Z2670,Z3827⟩⟩,⟨⟨⟨Z310,Z3958,Z310,Z310⟩,(R u32 Z1191 32),Z2041,(R u62 Z2966 62)⟩,⟨⟨Z522,Z4081,Z522,Z522⟩,(R (R Z1389 u95 95) u123 123),(R u48 Z2224 48),Z3392⟩,⟨(R u79 Z804 79),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u48 Z2450 48),Z3654⟩,⟨(R u82 Z1010 82),Z1874,Z2707,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3899,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1070,(R u34 Z1922 34),(R u62 Z2767 62)⟩,⟨⟨(R u79 Z346 79),Z4008,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1247,Z2093,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R Z639 u15 15),Z4118,(R Z639 u15 15),(R Z639 u15 15)⟩,Z1428,(R Z2270 u112 112),Z3506⟩,⟨(R u82 Z907 82),Z1754,(R u34 (R u18 Z2561 18) 34),Z3739⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3920,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1108 82),(R Z1983 u55 55),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z402,Z4029,Z402,Z402⟩,(R u18 Z1290 18),(R u34 Z2131 34),(R (R u125 Z3175 125) u126 126)⟩,⟨⟨Z669,Z4145,Z669,Z669⟩,(R u125 Z1480 125),(R u125 Z2322 125),Z3572⟩,⟨Z941,Z1792,(R (R Z2642 u119 119) u123 123),Z3791⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3942,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1156,Z2017,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z452 65),Z4051,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1334 82),Z2179,Z3325⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u62 (R u32 Z1513 32) 62),Z2364,Z3618⟩,⟨(R u18 Z972 18),(R u98 Z1829 98),Z2679,Z3833⟩⟩,⟨⟨⟨(R Z326 u15 15),Z3983,(R Z326 u15 15),(R Z326 u15 15)⟩,(R u32 Z1199 32),Z2053,(R u62 Z2972 62)⟩,⟨⟨(R Z534 u15 15),Z4093,(R Z534 u15 15),(R Z534 u15 15)⟩,(R (R (R Z1393 u75 75) u95 95) u123 123),(R u48 Z2230 48),Z3441⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 (R u1 Z1666 1) 34),(R (R u48 Z2459 48) u64 64),Z3680⟩,⟨Z1025,Z1881,(R (R Z2722 u55 55) u61 61),Z3868⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
