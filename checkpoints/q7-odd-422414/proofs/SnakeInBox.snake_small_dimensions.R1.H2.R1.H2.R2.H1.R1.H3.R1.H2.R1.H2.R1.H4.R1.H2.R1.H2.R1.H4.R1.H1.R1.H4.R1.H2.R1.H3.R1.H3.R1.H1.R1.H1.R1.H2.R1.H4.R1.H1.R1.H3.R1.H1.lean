import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3539315) (lf 90119) (lf 90119)) (lf 56628540203047) (lf 14564335817) (lf 132506789404841)) (node (node (lf 43432789794827) (lf 86871887822876) (lf 43432789794827) (lf 43432789794827)) (lf 15906218125) (lf 14027448525) (lf 1666395090623021106)) (node (node (lf 118207768879251) (lf 102266258800686) (lf 118207768879251) (lf 118207768879251)) (lf 1482805) (lf 52232641470535) (lf 3187075)) (node (node (lf 85835946946058649289785356) (lf 14630559834) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 68723570860061) (lf 14832803997) (lf 3440961))) (node (node (node (lf 4765048839) (lf 3473789) (lf 4765048839) (lf 4765048839)) (lf 7046766631) (lf 129206509478091) (lf 129758144512170)) (node (node (lf 114361021636748) (lf 10469965852) (lf 114361021636748) (lf 114361021636748)) (lf 11745444006) (lf 8855378520966094717072) (lf 68727597867061)) (node (node (lf 7896026205551422750854) (lf 117659958689846) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3691405335) (lf 66526426882073) (lf 3490065)) (node (node (lf 18144022421519) (lf 983141) (lf 18144022421519) (lf 18144022421519)) (lf 499761) (lf 1802456) (lf 3440975))) (node (node (node (lf 110512261243017) (lf 102264245534736) (lf 110512261243017) (lf 110512261243017)) (lf 58827026554891) (lf 5167996941) (lf 139104127639757)) (node (node (lf 14161207443) (lf 133051511095326) (lf 14161207443) (lf 14161207443)) (lf 132503030849709) (lf 133605361377491) (lf 133056343752886)) (node (node (lf 50029725442059) (lf 128655343566906) (lf 50029725442059) (lf 50029725442059)) (lf 991285) (lf 12765570287955625001034) (lf 3178789)) (node (node (lf 2214846481) (lf 16241328242) (lf 2214846481) (lf 2214846481)) (lf 125358554317000) (lf 1876195) (lf 3244381))) (node (node (node (lf 86321394720907) (lf 10939990040) (lf 86321394720907) (lf 86321394720907)) (lf 1417261) (lf 12322848423588720623630) (lf 13577380161131920359472)) (node (node (lf 17044108140563) (lf 1876003) (lf 17044108140563) (lf 17044108140563)) (lf 32439284424723) (lf 14564368595) (lf 139104127525053)) (node (node (lf 120407060603019) (lf 15369617486) (lf 120407060603019) (lf 120407060603019)) (lf 103916399583387) (lf 68725718605901) (lf 3211569)) (node (lf 10773348927599370633250) (lf 118211393151111) (lf 15504007335) (lf 3391851)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (lf 88859811120682653817520134) (lf 14564270217) (lf 1049465172316979368)) (node (node (lf 43433863667727) (lf 100066027552796) (lf 43433863667727) (lf 43433863667727)) (lf 26941189349391) (lf 132505178595529) (lf 134706483716307)) (node (node (lf 100615582834823) (lf 119858445107246) (lf 100615582834823) (lf 100615582834823)) (lf 7852171315) (lf 12617996333166656798742) (lf 3285391)) (node (node (lf 121506572230797) (lf 131956025983066) (lf 121506572230797) (lf 121506572230797)) (lf 8389107757) (lf 139103053717661) (lf 3178821))) (node (node (node (lf 13355786375) (lf 3408255) (lf 13355786375) (lf 13355786375)) (lf 860201) (lf 120410416439435) (lf 68727060930667)) (node (node (lf 1812127763) (lf 95668115193886) (lf 1812127763) (lf 1812127763)) (lf 3288719401) (lf 63228026200147) (lf 139104664576213)) (node (node (lf 119307280507017) (lf 126456051843126) (lf 119307280507017) (lf 119307280507017)) (lf 100617327796375) (lf 14564384969) (lf 3277079)) (node (node (lf 10551960966121102950414) (lf 128658296356966) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 581699) (lf 63229100089443) (lf 3342673))) (node (node (node (lf 1138699) (lf 119856431841296) (lf 1138699) (lf 1138699)) (lf 90068884532266470469812234) (lf 14027432139) (lf 139104127393965)) (node (node (lf 7748434236364146507923) (lf 11678277678) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030833297) (lf 981902380739747986) (lf 8121032793)) (node (node (lf 32437673615371) (lf 138550948364346) (lf 32437673615371) (lf 32437673615371)) (lf 11511308763640348606488) (lf 121510733439179) (lf 3309861)) (node (lf 2214797329) (lf 56630687899719) (lf 1892455) (lf 3260771))) (node (node (node (lf 112710479126669) (lf 10201096216) (lf 112710479126669) (lf 112710479126669)) (lf 7315234859) (lf 114363102478534) (lf 132506789224625)) (node (node (lf 47832447000599) (lf 15436374118) (lf 47832447000599) (lf 47832447000599)) (lf 92484965266054652776169490) (lf 14832836821) (lf 139104060407996)) (node (node (lf 102815008776331) (lf 133054732320846) (lf 102815008776331) (lf 102815008776331)) (lf 103366643826842) (lf 68725718491165) (lf 3309875)) (node (lf 1417385) (lf 1035945575462789254) (lf 1908841) (lf 3342701)))) (node (node (node (node (lf 89070240874630) (lf 3449251) (lf 89070240874630) (lf 89070240874630)) (lf 100616656707719) (lf 58829979639883) (lf 58830516477995)) (node (node (lf 82209907429036952849072140) (lf 117658213859356) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1360113478899417102) (lf 132505178595473) (lf 1099011914909499570)) (node (node (lf 100615985488007) (lf 128654538260526) (lf 100615985488007) (lf 100615985488007)) (lf 12148170901) (lf 14430134471) (lf 3449251)) (node (node (lf 846763051944411276) (lf 15435874405) (lf 846763051944411276) (lf 846763051944411276)) (lf 139100906021045) (lf 6376087631) (lf 3342661))) (node (node (node (lf 891803995751907463) (lf 3539327) (lf 891803995751907463) (lf 891803995751907463)) (lf 15637815465) (lf 981897982156300426) (lf 68727060930637)) (node (node (lf 5570256915) (lf 113260301500446) (lf 5570256915) (lf 5570256915)) (lf 62125695688721) (lf 63227757748243) (lf 1103514964915290292)) (node (node (lf 972861642219094152) (lf 12214796342) (lf 972861642219094152) (lf 972861642219094152)) (lf 100617260679318) (lf 14564270233) (lf 3408159)) (node (node (lf 10671571094) (lf 138553901154406) (lf 10671571094) (lf 10671571094)) (lf 696397) (lf 1053968771944571042) (lf 3408215))) (node (node (node (lf 2885902347) (lf 128652524994576) (lf 2885902347) (lf 2885902347)) (lf 129205167038635) (lf 14832771277) (lf 9298226494919463764140)) (node (node (lf 117108257235091) (lf 12483584058) (lf 117108257235091) (lf 117108257235091)) (lf 1080961229026328720) (lf 1744981) (lf 68727329366077)) (node (node (lf 50031738707979) (lf 15435874371) (lf 50031738707979) (lf 50031738707979)) (lf 33539064422427) (lf 120960977617098) (lf 3162411)) (node (lf 352291) (lf 56630687883271) (lf 1612345848116297798) (lf 3408231))) (node (node (node (lf 17043571204107) (lf 10201374744) (lf 17043571204107) (lf 17043571204107)) (lf 11879686315) (lf 13893189830) (lf 132506722107568)) (node (node (lf 30238650327047) (lf 16107462768) (lf 30238650327047) (lf 30238650327047)) (lf 102816485367955) (lf 14832803989) (lf 25636634718)) (node (node (lf 120409073868939) (lf 14362124374) (lf 120409073868939) (lf 120409073868939)) (lf 4094124085) (lf 16980353243) (lf 3359035)) (node (lf 1876141) (lf 7047028807) (lf 66527500755017) (lf 3441009)))) (node (node (node (node (lf 2617368583) (lf 3375485) (lf 2617368583) (lf 2617368583)) (lf 8486285992611741450374) (lf 99739700883462732043010058) (lf 1630361895557480490)) (node (node (lf 114908697043081) (lf 126454307012636) (lf 114908697043081) (lf 114908697043081)) (lf 96768768688294) (lf 16174948553) (lf 66528306159669)) (node (node (lf 7895918115861830975622) (lf 138550143057966) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16443154581) (lf 972895731106496662) (lf 3383707)) (node (node (lf 990895282651824268) (lf 16107044965) (lf 990895282651824268) (lf 990895282651824268)) (lf 139100905971869) (lf 6375989279) (lf 3342663))) (node (node (node (lf 92919001325703) (lf 9663963152) (lf 92919001325703) (lf 92919001325703)) (lf 58827026571307) (lf 1679437) (lf 110016824881924623227781164)) (node (node (lf 12013707411) (lf 15369224222) (lf 12013707411) (lf 12013707411)) (lf 7583703081) (lf 120410953392339) (lf 1990839)) (node (node (lf 17044376608787) (lf 119859250413626) (lf 17044376608787) (lf 17044376608787)) (lf 991287) (lf 51133398278219) (lf 3522847)) (node (node (lf 18144022470681) (lf 138554169589866) (lf 18144022470681) (lf 18144022470681)) (lf 1876169) (lf 827491) (lf 3359067))) (node (node (node (lf 13624254603) (lf 138548129792016) (lf 13624254603) (lf 13624254603)) (lf 129205167022219) (lf 14832738445) (lf 62129722499121)) (node (node (lf 954862087250813074) (lf 14362001443) (lf 954862087250813074) (lf 954862087250813074)) (lf 32439284441139) (lf 6241853525) (lf 14020102025498824769596)) (node (node (lf 120407194837147) (lf 983107) (lf 120407194837147) (lf 120407194837147)) (lf 1414163272302936090) (lf 120410617757850) (lf 3440943)) (node (lf 1400995) (lf 127007486189767) (lf 15638257863) (lf 3260777))) (node (node (node (lf 25840603766799) (lf 131951596797976) (lf 25840603766799) (lf 25840603766799)) (lf 11879686285) (lf 62127843434569) (lf 64329148424243)) (node (node (lf 84022336846697872777953286) (lf 1335416) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 133603213598867) (lf 52232775721043) (lf 8658034801)) (node (node (lf 8043618172539877081226) (lf 131955757547606) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 33539064504349) (lf 139103053766861) (lf 3522875)) (node (lf 30239724216359) (lf 14027399367) (lf 108807456308923179341512744) (lf 3359091))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3277173) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628003266567) (lf 15638077641) (lf 128108608430249)) (node (node (lf 43433863536651) (lf 10469269532) (lf 43433863536651) (lf 43433863536651)) (lf 8707709976289488486540) (lf 132505178595533) (lf 16443662563)) (node (node (lf 87421443301511) (lf 11677491246) (lf 87421443301511) (lf 87421443301511)) (lf 434227) (lf 47834326425623) (lf 3195139)) (node (node (lf 85837127663781805736280084) (lf 15369715802) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4094074909) (lf 16980353229) (lf 3473729))) (node (node (node (lf 79187223900077411688054791) (lf 3539325) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 401449) (lf 113813212455051) (lf 129758144315562)) (node (node (lf 114361021636744) (lf 138548935098396) (lf 114361021636744) (lf 114361021636744)) (lf 1450033) (lf 1728595) (lf 112434528969722038816768052)) (node (node (lf 1253401) (lf 119858981978166) (lf 1253401) (lf 1253401)) (lf 3691307031) (lf 66526426865689) (lf 3522833)) (node (node (lf 17044242358287) (lf 1876088) (lf 17044242358287) (lf 17044242358287)) (lf 499745) (lf 1802448) (lf 3457359))) (node (node (node (lf 900812294115631238) (lf 9664225296) (lf 900812294115631238) (lf 900812294115631238)) (lf 58827831861259) (lf 6241787981) (lf 139104127639725)) (node (node (lf 12013756563) (lf 10604183582) (lf 12013756563) (lf 12013756563)) (lf 97318524493969) (lf 120410953375891) (lf 66528306077785)) (node (node (lf 50031738724379) (lf 131953878499386) (lf 50031738724379) (lf 50031738724379)) (lf 335897) (lf 12765570287955625000986) (lf 3195173)) (node (node (lf 18143888220177) (lf 138554706460786) (lf 18143888220177) (lf 18143888220177)) (lf 1630279) (lf 1908965) (lf 3318163))) (node (node (node (lf 95117487743115) (lf 95667712540696) (lf 95117487743115) (lf 95117487743115)) (lf 3288703019) (lf 12322848423588720590862) (lf 132507057856721)) (node (node (lf 17044108140551) (lf 1335397) (lf 17044108140551) (lf 17044108140551)) (lf 63225878470707) (lf 14832804051) (lf 139104597410012)) (node (node (lf 120409073885339) (lf 126457662455886) (lf 120409073885339) (lf 120409073885339)) (lf 102816351084699) (lf 51133398229021) (lf 3309873)) (node (lf 1384611) (lf 127007486173319) (lf 127008828350631) (lf 3457387)))) (node (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (lf 100617059377319) (lf 15638012041) (lf 1080992018976014504)) (node (node (lf 81605370723237347941498886) (lf 102265050841116) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 26941189316623) (lf 114912858284177) (lf 16309313715)) (node (node (lf 118207768879239) (lf 11677769774) (lf 118207768879239) (lf 118207768879239)) (lf 499765) (lf 12617996332616565440534) (lf 3293443)) (node (node (lf 121508719730843) (lf 133055537627226) (lf 121508719730843) (lf 121508719730843)) (lf 8389107741) (lf 139103053652125) (lf 3227973))) (node (node (node (lf 11208417415) (lf 3441023) (lf 11208417415) (lf 11208417415)) (lf 11879653543) (lf 129206509461643) (lf 62129722712141)) (node (node (lf 3422740499) (lf 100066161770526) (lf 3422740499) (lf 3422740499)) (lf 62125695688745) (lf 63227623530515) (lf 134706483601589)) (node (node (lf 84122707067016) (lf 128655075131446) (lf 84122707067016) (lf 84122707067016)) (lf 12282388647) (lf 14564384921) (lf 3375389)) (node (node (lf 10551960965571011592206) (lf 131956831289446) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 614467) (lf 106993846205060452603936802) (lf 3162451))) (node (node (node (lf 1812062219) (lf 9664503824) (lf 1812062219) (lf 1812062219)) (lf 102816082665643) (lf 14832738507) (lf 9298240007368016167116)) (node (node (lf 10182981059645284720658) (lf 12214255651) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 132503030800529) (lf 1089988771796639890) (lf 13872528070710125199448)) (node (node (lf 50029859659787) (lf 14362001475) (lf 50029859659787) (lf 50029859659787)) (lf 1531963) (lf 121510733439131) (lf 3326245)) (node (lf 10625473221738958618640) (lf 56630687948871) (lf 57731273482311) (lf 3309923))) (node (node (node (lf 112711552868493) (lf 113259898847256) (lf 112711552868493) (lf 112711552868493)) (lf 4094042157) (lf 114363102478534) (lf 132506990739664)) (node (node (lf 30238650327059) (lf 15704342563) (lf 30238650327059) (lf 30238650327059)) (lf 92487031301390908245950482) (lf 16443449557) (lf 1139544861982818492)) (node (node (lf 120407194820747) (lf 13825409102) (lf 120407194820747) (lf 120407194820747)) (lf 103366643761306) (lf 12839352759550854397980) (lf 3424567)) (node (lf 1482921) (lf 1646665) (lf 66528037642343) (lf 3285391)))) (node (node (node (node (lf 1105927) (lf 3473785) (lf 1105927) (lf 1105927)) (lf 100617059360903) (lf 50033081278475) (lf 1630362445917470794)) (node (node (lf 82209907429036952849072136) (lf 119857237147676) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1360113478899384334) (lf 16174948557) (lf 2007157)) (node (node (lf 118208171532423) (lf 131953073193006) (lf 118208171532423) (lf 118208171532423)) (lf 16443154611) (lf 118211661586583) (lf 3482023)) (node (node (lf 990878240020267148) (lf 15436914790) (lf 990878240020267148) (lf 990878240020267148)) (lf 103916399599773) (lf 6376087583) (lf 3162439))) (node (node (node (lf 9740205152083657170950) (lf 83572547584016) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1044931881915957384) (lf 1053955576194228362) (lf 68727060930605)) (node (node (lf 5570453523) (lf 117658348077086) (lf 5570453523) (lf 5570453523)) (lf 3288702993) (lf 63228026183699) (lf 1135041811574325428)) (node (node (lf 118757524684936) (lf 138550679928886) (lf 118757524684936) (lf 118757524684936)) (lf 450613) (lf 977398781112287384) (lf 3440927)) (node (node (lf 1302682) (lf 131957099724906) (lf 1302682) (lf 1302682)) (lf 11953940565911115726914) (lf 1089997568963535010) (lf 3424599))) (node (node (node (lf 5033385995) (lf 131951059927056) (lf 5033385995) (lf 5033385995)) (lf 102816082649227) (lf 15906513101) (lf 9298240007367613317292)) (node (node (lf 99516339658901) (lf 1335363) (lf 99516339658901) (lf 99516339658901)) (lf 1080961229026295952) (lf 5973385299) (lf 68726792364093)) (node (node (lf 87421711769747) (lf 15704342595) (lf 87421711769747) (lf 87421711769747)) (lf 32439015923739) (lf 990912328639266970) (lf 3244331)) (node (lf 417827) (lf 98530627489893313900199942) (lf 1612345848116297766) (lf 3424615))) (node (node (node (lf 43431850270731) (lf 15369175064) (lf 43431850270731) (lf 43431850270731)) (lf 12684992683) (lf 1712209) (lf 1085497268139327664)) (node (node (lf 47830836371463) (lf 16241279011) (lf 47830836371463) (lf 47830836371463)) (lf 133603213615283) (lf 16443416725) (lf 8658067577)) (node (node (lf 6862900449933387776138) (lf 15369683030) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 4094124077) (lf 14832853149) (lf 3391803)) (node (lf 1876149) (lf 5973352521) (lf 66527500754985) (lf 3457393)))) (node (node (node (node (lf 4764852231) (lf 3391869) (lf 4764852231) (lf 4764852231)) (lf 8486322021408760414342) (lf 99740291179273090748661770) (lf 130307900137643)) (node (node (lf 114910844559497) (lf 128653330300956) (lf 114910844559497) (lf 114910844559497)) (lf 96768768688294) (lf 14027399313) (lf 68727329415253)) (node (node (lf 7896026205551489900690) (lf 102266795671606) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1098981675319574676) (lf 1777753) (lf 3522823)) (node (node (lf 1302559) (lf 16108003440) (lf 1302559) (lf 1302559)) (lf 139100905906333) (lf 14832836817) (lf 3244363))) (node (node (node (lf 110511187370119) (lf 10939924496) (lf 110511187370119) (lf 110511187370119)) (lf 58827831877675) (lf 5436448843) (lf 139104396091627)) (node (node (lf 14161191059) (lf 126454441230366) (lf 14161191059) (lf 14161191059)) (lf 7583703057) (lf 118211795902611) (lf 1892567)) (node (node (lf 32437673631771) (lf 12483076154) (lf 32437673631771) (lf 32437673631771)) (lf 8120623145) (lf 51133398278171) (lf 3178785)) (node (node (lf 18144022470673) (lf 133057014022256) (lf 18144022470673) (lf 18144022470673)) (lf 1745101) (lf 860261) (lf 3391835))) (node (node (node (lf 11476885643) (lf 85772107743256) (lf 11476885643) (lf 11476885643)) (lf 6862972516324592599178) (lf 1695823) (lf 13577380161132188991568)) (node (node (lf 954862087519248530) (lf 14362632278) (lf 954862087519248530) (lf 954862087519248530)) (lf 63225610018867) (lf 7852466261) (lf 14020102025498287898684)) (node (node (lf 102814874558611) (lf 117661569302606) (lf 102814874558611) (lf 102814874558611)) (lf 1414162721943142426) (lf 1810525) (lf 3457327)) (node (lf 1466531) (lf 113812943986823) (lf 15638257831) (lf 3309929))) (node (node (node (lf 43432789811215) (lf 133051108442136) (lf 43432789811215) (lf 43432789811215)) (lf 15906250925) (lf 44535523123217) (lf 1666395641519816786)) (node (node (lf 84023517546404981246148614) (lf 16912449571) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 6863008549520194945170) (lf 48934106587207) (lf 1056889)) (node (node (lf 1286173) (lf 133055269191766) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 121510733389981) (lf 3350935)) (node (lf 56628003282983) (lf 14564270279) (lf 108807751456828358694338600) (lf 3391859))))) (node (node (node (node (node (lf 1138823) (lf 3309941) (lf 1138823) (lf 1138823)) (lf 56628540137479) (lf 14027399305) (lf 132506789159081)) (node (node (lf 25840603750407) (lf 10940022812) (lf 25840603750407) (lf 25840603750407)) (lf 1433647) (lf 114912858316945) (lf 16443662547)) (node (node (lf 100615985504407) (lf 113261375242286) (lf 100615985504407) (lf 100615985504407)) (lf 4094074931) (lf 12617996333166656897094) (lf 3227907)) (node (node (lf 85837127663781805736280076) (lf 126458467762266) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 8389107765) (lf 14832738461) (lf 3522881))) (node (node (node (lf 10134560903) (lf 3359103) (lf 10134560903) (lf 10134560903)) (lf 7046832169) (lf 129207314784459) (lf 129207784521898)) (node (node (lf 1204243) (lf 10603487262) (lf 1204243) (lf 1204243)) (lf 3288719405) (lf 50033618231379) (lf 112434676543674628493180980)) (node (node (lf 5972893719) (lf 12214640694) (lf 5972893719) (lf 5972893719)) (lf 30239992635415) (lf 14564384981) (lf 3178773)) (node (node (lf 10551960966121102983190) (lf 16912449637) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 401441) (lf 1769680) (lf 3490127))) (node (node (node (lf 900812294652502150) (lf 113259361976336) (lf 900812294652502150) (lf 900812294652502150)) (lf 90067113590792198824411146) (lf 7315529805) (lf 139104396091597)) (node (node (lf 14161240211) (lf 138549069316126) (lf 14161240211) (lf 14161240211)) (lf 132503030849705) (lf 133605361344659) (lf 8121131113)) (node (node (lf 32437673615379) (lf 133053390143546) (lf 32437673615379) (lf 32437673615379)) (lf 991273) (lf 12765570287955624935450) (lf 3227941)) (node (node (lf 2214830105) (lf 16912449656) (lf 2214830105) (lf 2214830105)) (lf 47834058006599) (lf 1941733) (lf 3514795))) (node (node (node (lf 112709673787531) (lf 100065759117336) (lf 112709673787531) (lf 112709673787531)) (lf 4094009387) (lf 12322848423038629232654) (lf 132507057856689)) (node (node (lf 30238650343447) (lf 1876131) (lf 30238650343447) (lf 30238650343447)) (lf 63225610002451) (lf 16443416787) (lf 139104597409980)) (node (node (lf 102815008776339) (lf 128656685744206) (lf 102815008776339) (lf 102815008776339)) (lf 846779546229620890) (lf 68725718605853) (lf 3162419)) (node (lf 1417379) (lf 1035945575865450695) (lf 15503777959) (lf 3178861)))) (node (node (node (node (lf 1335435) (lf 3408249) (lf 1335435) (lf 1335435)) (lf 96218610196615) (lf 1663051) (lf 1925227)) (node (node (lf 1187857) (lf 10469531676) (lf 1187857) (lf 1187857)) (lf 25841409253391) (lf 16174948559) (lf 16309182643)) (node (node (lf 100615985488019) (lf 15369355310) (lf 100615985488019) (lf 100615985488019)) (lf 958517) (lf 14564384979) (lf 3326211)) (node (node (lf 121506572181645) (lf 14630715482) (lf 121506572181645) (lf 121506572181645)) (lf 68723570810909) (lf 9298154428528259072156) (lf 3260741))) (node (node (node (lf 13355901063) (lf 3473791) (lf 13355901063) (lf 13355901063)) (lf 15637749927) (lf 129207314768011) (lf 62129722712109)) (node (node (lf 5570224147) (lf 102265185058846) (lf 5570224147) (lf 5570224147)) (lf 3288719377) (lf 63228026216531) (lf 139104664330421)) (node (node (lf 972861642219094152) (lf 131953610063926) (lf 972861642219094152) (lf 972861642219094152)) (lf 12282388631) (lf 119311441666201) (lf 3522845)) (node (node (lf 10671571094) (lf 133056342933606) (lf 10671571094) (lf 10671571094)) (lf 680003) (lf 106994141370980030466244642) (lf 3293523))) (node (node (node (lf 2885804043) (lf 15369109520) (lf 2885804043) (lf 2885804043)) (lf 129204361732267) (lf 15906480331) (lf 9298240007368016167084)) (node (node (lf 86321931657363) (lf 12215148598) (lf 86321931657363) (lf 86321931657363)) (lf 797232803100295312) (lf 1089990970819895442) (lf 2072701)) (node (node (lf 50031738740763) (lf 14630469699) (lf 50031738740763) (lf 50031738740763)) (lf 33539064487979) (lf 121510733373595) (lf 3162407)) (node (lf 1335331) (lf 47834057990151) (lf 57731273482279) (lf 3342691))) (node (node (node (lf 918828891648401546) (lf 117657945423896) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315267629) (lf 13960339658) (lf 132506990739632)) (node (node (lf 47830836371475) (lf 15704809578) (lf 47830836371475) (lf 47830836371475)) (lf 92487031319405306755432466) (lf 14564368533) (lf 1139544861982818492)) (node (node (lf 120409073901723) (lf 138552290541646) (lf 120409073901723) (lf 120409073901723)) (lf 102816283967642) (lf 14832853205) (lf 3522871)) (node (lf 1876137) (lf 5436416071) (lf 62129454243913) (lf 3375473)))) (node (node (node (node (lf 2617319431) (lf 3187075) (lf 2617319431) (lf 2617319431)) (lf 127005875364007) (lf 58829174300683) (lf 1630362445917470762)) (node (node (lf 82209907429036952849055752) (lf 10469810204) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1360112928808026126) (lf 14027432081) (lf 68727597867123)) (node (node (lf 118209782210711) (lf 133052584837166) (lf 118209782210711) (lf 118209782210711)) (lf 12685058197) (lf 14430134423) (lf 3514795)) (node (node (lf 990895282651873428) (lf 15704342629) (lf 990895282651873428) (lf 990895282651873428)) (lf 139100906021037) (lf 6376054863) (lf 3211591))) (node (node (node (lf 84122371432583) (lf 85771570872336) (lf 84122371432583) (lf 84122371432583)) (lf 1400875) (lf 1053962173263995018) (lf 110016382146554406048989228)) (node (node (lf 10134659219) (lf 119857371365406) (lf 10134659219) (lf 10134659219)) (lf 7583703085) (lf 102157552558725185994768402) (lf 1990887)) (node (node (lf 118757524668552) (lf 113262180548666) (lf 118757524668552) (lf 118757524668552)) (lf 450601) (lf 1794139) (lf 3473695)) (node (node (lf 1302678) (lf 133056611369066) (lf 1302678) (lf 1302678)) (lf 1679561) (lf 1089999767986790562) (lf 3473751))) (node (node (node (lf 5033517067) (lf 133050571571216) (lf 5033517067) (lf 5033517067)) (lf 129205167055019) (lf 14027432077) (lf 1974385)) (node (node (lf 117108525703317) (lf 13825064995) (lf 117108525703317) (lf 117108525703317)) (lf 1080961228892078224) (lf 6241820755) (lf 14020102025498824900700)) (node (node (lf 87421711769739) (lf 16107044931) (lf 87421711769739) (lf 87421711769739)) (lf 1414163272303001642) (lf 120960977617050) (lf 3309867)) (node (lf 811043) (lf 98531217785703672605851654) (lf 1612345848116068390) (lf 3457383))) (node (node (node (lf 17043571204103) (lf 126454038577176) (lf 17043571204103) (lf 17043571204103)) (lf 15906218155) (lf 62127843434573) (lf 1990771)) (node (node (lf 47832447049751) (lf 16241680498) (lf 47832447049751) (lf 47832447049751)) (lf 102816619585683) (lf 9003002018649834406036) (lf 8658067569)) (node (node (lf 8043492070650799079562) (lf 126458199326806) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 4094124061) (lf 139103053766869) (lf 3440955)) (node (lf 1026919682631073954) (lf 7047094345) (lf 66528037642313) (lf 3482023)))) (node (node (node (node (lf 2617434119) (lf 3416479) (lf 2617434119) (lf 2617434119)) (lf 1384489) (lf 99740291233316286277107722) (lf 129207851638955)) (node (node (lf 96766755176584) (lf 131951865233436) (lf 96766755176584) (lf 96766755176584)) (lf 11812593834) (lf 132505178546321) (lf 68727329415221)) (node (node (lf 7896026202252887867526) (lf 12214362166) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1499191) (lf 66526426882133) (lf 3293449)) (node (node (lf 18144022454295) (lf 16241279077) (lf 18144022454295) (lf 18144022454295)) (lf 851282596235411612) (lf 14765719760) (lf 3342667))) (node (node (node (lf 92919001391241) (lf 95667175669776) (lf 92919001391241) (lf 92919001391241)) (lf 32438747488267) (lf 6241755211) (lf 132507057873101)) (node (node (lf 10403111059) (lf 128653464518686) (lf 10403111059) (lf 10403111059)) (lf 91882494582086001678942224) (lf 133605361361107) (lf 1892535)) (node (node (lf 50029859676187) (lf 15369453626) (lf 50029859676187) (lf 50029859676187)) (lf 8120623129) (lf 51133398212635) (lf 3244321)) (node (node (lf 2214846493) (lf 16107110512) (lf 2214846493) (lf 2214846493)) (lf 1876173) (lf 893029) (lf 3440987))) (node (node (node (lf 13624369291) (lf 86871619387416) (lf 13624369291) (lf 13624369291)) (lf 8633859947400709554314) (lf 43435743043599) (lf 13577380161132188991536)) (node (node (lf 954862087519273109) (lf 14630469667) (lf 954862087519273109) (lf 954862087519273109)) (lf 63225878454323) (lf 7852499029) (lf 139104664527069)) (node (node (lf 120407060603027) (lf 119860592590926) (lf 120407060603027) (lf 120407060603027)) (lf 103916399648939) (lf 68725718605909) (lf 3506479)) (node (lf 1859747) (lf 127007083520135) (lf 128108608413863) (lf 3342697))) (node (node (node (lf 43433863553039) (lf 10201530392) (lf 43433863553039) (lf 43433863553039)) (lf 12684992653) (lf 62127843434513) (lf 1666395641519816754)) (node (node (lf 87421443301523) (lf 16912769148) (lf 87421443301523) (lf 87421443301523)) (lf 8929043885775664726162) (lf 48934106587159) (lf 1056881)) (node (node (lf 33537319477275) (lf 14362280022) (lf 33537319477275) (lf 33537319477275)) (lf 33539064438813) (lf 139103053766813) (lf 3375425)) (node (lf 56628540153895) (lf 15638012103) (lf 108807751488355205353373736) (lf 3424627))))) (node (node (node (node (node (lf 1204359) (lf 3342709) (lf 1204359) (lf 1204359)) (lf 88858040197222780681601030) (lf 15638143177) (lf 1080992019110461640)) (node (node (lf 43432789794823) (lf 95667980976156) (lf 43432789794823) (lf 43432789794823)) (lf 26941189349415) (lf 14027448521) (lf 16443662515)) (node (node (lf 118208171548823) (lf 117659421818926) (lf 118208171548823) (lf 118208171548823)) (lf 3557187605) (lf 12617996333166656897046) (lf 3260675)) (node (node (lf 103914386186389) (lf 128657491050586) (lf 103914386186389) (lf 103914386186389)) (lf 4094009373) (lf 16980353181) (lf 3547567))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (lf 335881) (lf 129207314800843) (lf 1941613)) (node (node (lf 3422724115) (lf 10940039198) (lf 3422724115) (lf 3422724115)) (lf 62125695688749) (lf 63227757764691) (lf 112434676557187076642734132)) (node (node (lf 119307280507029) (lf 15369420854) (lf 119307280507029) (lf 119307280507029)) (lf 1396146124410372118) (lf 119311441764505) (lf 3211543)) (node (node (lf 10551960966121102983182) (lf 16913309820) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 1441222253529661472) (lf 1859683) (lf 3244369))) (node (node (node (lf 900812294652559497) (lf 117657408552976) (lf 900812294652559497) (lf 900812294652559497)) (lf 90068884478223274941366282) (lf 7315628109) (lf 139104396091565)) (node (node (lf 14161436819) (lf 11677319203) (lf 14161436819) (lf 14161436819)) (lf 132503030849681) (lf 1089990970954121427) (lf 8121131097)) (node (node (lf 50029859659795) (lf 12483231802) (lf 50029859659795) (lf 50029859659795)) (lf 991257) (lf 12765570287405265141786) (lf 3260709)) (node (lf 2214830097) (lf 56630151028807) (lf 2007269) (lf 3162467))) (node (node (node (lf 95118293082253) (lf 102264782405656) (lf 95118293082253) (lf 95118293082253)) (lf 3020251149) (lf 114912858300615) (lf 132507057660081)) (node (node (lf 47830836387863) (lf 15435874339) (lf 47830836387863) (lf 47830836387863)) (lf 63225878437907) (lf 14295916693) (lf 139104597278908)) (node (node (lf 120407194820755) (lf 131955220676686) (lf 120407194820755) (lf 120407194820755)) (lf 103366643826858) (lf 68725718556701) (lf 3277107)) (node (lf 1482915) (lf 1035941177416278150) (lf 1044962122311188646) (lf 3244397)))) (node (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (lf 127005338443943) (lf 50033081294923) (lf 59930564976683)) (node (node (lf 44533509398537) (lf 113260167282716) (lf 44533509398537) (lf 44533509398537)) (lf 1360113478899417126) (lf 14027448465) (lf 133605898215603)) (node (node (lf 118208171532435) (lf 126455514972206) (lf 118208171532435) (lf 118208171532435)) (lf 12685058227) (lf 14564384967) (lf 3350935)) (node (node (lf 121508719730837) (lf 138553095848026) (lf 121508719730837) (lf 121508719730837)) (lf 103916399665309) (lf 6376087639) (lf 3293509))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (lf 11879653513) (lf 1053962173398221003) (lf 68726792478765)) (node (node (lf 3422773267) (lf 10603749406) (lf 3422773267) (lf 3422773267)) (lf 7583703087) (lf 50033618214931) (lf 1135041812513980596)) (node (node (lf 118757524684948) (lf 133053121708086) (lf 118757524684948) (lf 118757524684948)) (lf 12282290327) (lf 14564368537) (lf 3359007)) (node (node (lf 10671571094) (lf 15436021862) (lf 10671571094) (lf 10671571094)) (lf 811075) (lf 133606435250403) (lf 3342675))) (node (node (node (lf 5033287691) (lf 126453501706256) (lf 5033287691) (lf 5033287691)) (lf 102815948431499) (lf 13758980237) (lf 8855504637150434525356)) (node (node (lf 99516071190675) (lf 12482723875) (lf 99516071190675) (lf 99516071190675)) (lf 1080961229026328744) (lf 1089990970954113170) (lf 68727329366109)) (node (node (lf 50031738707987) (lf 1876035) (lf 50031738707987) (lf 50031738707987)) (lf 33539064487963) (lf 120410684874907) (lf 3211559)) (node (lf 319523) (lf 56630151012359) (lf 56631493189671) (lf 3359079))) (node (node (node (lf 918828892453707914) (lf 119856968712216) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315365933) (lf 13960339654) (lf 132506990543024)) (node (node (lf 47832446984211) (lf 16107044899) (lf 47832446984211) (lf 47832446984211)) (lf 102816619602099) (lf 16443482325) (lf 1056863)) (node (node (lf 120409073868947) (lf 119861129461846) (lf 120409073868947) (lf 120409073868947)) (lf 1548349) (lf 14832853197) (lf 3211577)) (node (lf 1482925) (lf 5973286983) (lf 62129454243881) (lf 3408241)))) (node (node (node (node (lf 1543626759) (lf 3219847) (lf 1543626759) (lf 1543626759)) (lf 127005338427527) (lf 58829979607051) (lf 1630362445917274154)) (node (node (lf 97316510998665) (lf 15369207836) (lf 97316510998665) (lf 97316510998665)) (lf 97318524510375) (lf 132505178579089) (lf 66528306159701)) (node (node (lf 118209782145159) (lf 11677925422) (lf 118209782145159) (lf 118209782145159)) (lf 16443220149) (lf 14430036119) (lf 3547567)) (node (node (lf 990895282651873420) (lf 15705350250) (lf 990895282651873420) (lf 990895282651873420)) (lf 139100906021021) (lf 6376054815) (lf 3293511))) (node (node (node (lf 110510650499207) (lf 86871082516496) (lf 110510650499207) (lf 110510650499207)) (lf 32438747504683) (lf 1053962173398212746) (lf 110016824868412175078228012)) (node (node (lf 10403094675) (lf 10604027934) (lf 10403094675) (lf 10403094675)) (lf 3288670225) (lf 102158438020455122562727954) (lf 1990871)) (node (node (lf 1269787) (lf 117660227125306) (lf 1269787) (lf 1269787)) (lf 450585) (lf 52233044189267) (lf 3490079)) (node (node (lf 10671571094) (lf 15704457322) (lf 10671571094) (lf 10671571094)) (lf 1745097) (lf 1876069) (lf 3490135))) (node (node (node (lf 10403029131) (lf 9664659472) (lf 10403029131) (lf 10403029131)) (lf 129204361715851) (lf 15906611405) (lf 62129722695729)) (node (node (lf 117110136316053) (lf 13825761358) (lf 117110136316053) (lf 117110136316053)) (lf 1466419) (lf 7852433491) (lf 14020102025498824900668)) (node (node (lf 102815008792731) (lf 16241279043) (lf 102815008792731) (lf 102815008792731)) (lf 1414163272303001626) (lf 120960977551514) (lf 3359023)) (node (lf 1368227) (lf 118211393167559) (lf 1612345298024710182) (lf 3178857))) (node (node (node (lf 43431850270727) (lf 128653061865496) (lf 43431850270727) (lf 43431850270727)) (lf 12685025453) (lf 44535523155985) (lf 64329148555315)) (node (node (lf 47832446984199) (lf 983075) (lf 47832446984199) (lf 47832446984199)) (lf 133603213631667) (lf 1761367) (lf 1056893)) (node (node (lf 8043618171440365453450) (lf 128657222615126) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 8389107771) (lf 121510733455517) (lf 3506491)) (node (lf 1368103) (lf 5973286921) (lf 66528037642281) (lf 3539313)))) (node (node (node (node (lf 4764917767) (lf 3441021) (lf 4764917767) (lf 4764917767)) (lf 335911) (lf 120410416455883) (lf 129758144512202)) (node (node (lf 114358941221000) (lf 133051376877596) (lf 114358941221000) (lf 114358941221000)) (lf 11812593830) (lf 16174948497) (lf 68727597867093)) (node (node (lf 7896026205551489900678) (lf 113261912113206) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3691405351) (lf 66526426882121) (lf 3244303)) (node (node (lf 18144022454287) (lf 16242221170) (lf 18144022454287) (lf 18144022454287)) (lf 1135011022027194524) (lf 14765719760) (lf 3359055))) (node (node (node (lf 110511187435657) (lf 100065222246416) (lf 110511187435657) (lf 110511187435657)) (lf 58827831894059) (lf 7315497035) (lf 132507057873069)) (node (node (lf 12013723795) (lf 131951999451166) (lf 12013723795) (lf 12013723795)) (lf 97318524526737) (lf 120410819158163) (lf 1761463)) (node (node (lf 50029725442067) (lf 126456320278586) (lf 50029725442067) (lf 50029725442067)) (lf 434201) (lf 50033349713947) (lf 3326241)) (node (node (lf 2214846489) (lf 138554572243056) (lf 2214846489) (lf 2214846489)) (lf 1876181) (lf 958565) (lf 3490139))) (node (node (node (lf 13624500363) (lf 10200834072) (lf 13624500363) (lf 13624500363)) (lf 8633913990596238000266) (lf 12322848423588720623686) (lf 13577380161132188794928)) (node (node (lf 1237015) (lf 14631067738) (lf 1237015) (lf 1237015)) (lf 63225475784723) (lf 6241820693) (lf 139104664395965)) (node (node (lf 102814874558603) (lf 13825253454) (lf 102814874558603) (lf 102814874558603)) (lf 103916399648923) (lf 51133398294557) (lf 3522863)) (node (lf 368681) (lf 127008023109831) (lf 15504007367) (lf 3359083))) (node (node (node (lf 25840603750411) (lf 138548666662936) (lf 25840603750411) (lf 25840603750411)) (lf 15906349229) (lf 12396576851988690042896) (lf 1666395641519685682)) (node (node (lf 100615582834835) (lf 100067235512366) (lf 100615582834835) (lf 100615582834835)) (lf 8929061900174174208146) (lf 52232775721031) (lf 3162371)) (node (node (lf 51129505521691) (lf 138552827412566) (lf 51129505521691) (lf 51129505521691)) (lf 68723570860077) (lf 16980353237) (lf 3408193)) (node (lf 30239724199943) (lf 13490512009) (lf 132506789404873) (lf 3473779))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x271e15d82af1079 0x27261d483af0ba1 0x272e0e781d50ba5 0x11b24e6c4010781) (w 0xfe423649cf88e6 0xf0c2e849d188e2 0x27564e3866093a7 0x1f3a4ebc0790521)) (q (w 0x209c39749d9904e 0x1d624edc77d0e5f 0x209c3be47599022 0x277e4ed83a693bb) (w 0x11b24f0c14d0349 0x1c5c3c249e3890a 0x279609b83688f0b 0x1e044f3c811101d))) (q (q (w 0x203c40887f093d3 0x14b629683c08fe3 0x1b2a407c2bb0cc1 0x53449f49eb8bd6) (w 0x20bc37849ed930a 0x1cdc4f8c71513df 0x1bc24fac1a913e7 0x202c4fbc719104a)) (q (w 0x17444ec880a93f3 0x1dc24fdc5eb13d6 0x1f0c3a44771904e 0x27f61d981e10f1e) (w 0x175c3eac7130fa9 0x28064fc89ea93ff 0x15423abc9dd0ead 0x11244e64a03884e)))) (q (q (q (w 0x1fb2503c46f140b 0x19844128a09904e 0xf02505c5eb0de2 0xf02242c4850916) (w 0x1c5c39c44238846 0x1d1440487e68917 0x1c8231bc1e10c6e 0x95415047218f8a)) (q (w 0x2836100828e8e73 0x2272507c3751141 0x9544564a1186ea 0x27e43654a139152) (w 0x285608181b493f3 0x11c250bc14d034d 0x17ac4ea4a07940e 0x286611f829093ab))) (q (q (w 0x286e0ed82f90021 0x1d9250ec48f08dd 0xbac3a08765902a 0x4540db42eb83c2) (w 0x1f3e50487ce943f 0x1df24f2c36f13c9 0x18ec3354a218ee2 0x223c213889a9447)) (q (w 0x13845024a259126 0x155c2aa85a10b46 0x28a6404878a944f 0x15ae2b583b30f82) (w 0x16923e0c63b0c3d 0x12342d24a2b8a62 0x28be1cb8368945b 0x6c2518c1070369))))) (q (q (q (q (w 0x41c4904a33820e 0x4251ac1b1020a 0x1fd43d14a3791b6 0x28ee24c85a49473) (w 0x1d743d2c7c50f49 0x1c46388876a8ebb 0x4251ec58f1169 0x1ee251fc15d02c2)) (q (w 0x1c543bb47b9904e 0x290640e87728eef 0x1ddc3df4a438e62 0x234451f89388eef) (w 0x237e46f8010947f 0x28fc0b1815b02be 0x1ee63dc8818947f 0x42522c8fd0021))) (q (q (w 0x54c0aa88d191a2 0x292624383c0948f 0x16842d285830afe 0x29262b78a489497) (w 0x168a415c82b0de1 0x14bc1e085830902 0xf02526ca4b0a62 0x14b2527c5830afe)) (q (w 0x16544b745278a4e 0x29344ad452d8b22 0x29462c7859112e6 0xf02529c7130eb5) (w 0x165c4bf4a558902 0x165c4ad4a57918a 0x16544594a599162 0x248a52cca590b32)))) (q (q (q (w 0x260a52dc9210b1e 0x4252ec9730b1e 0x5ac00848e591ca 0x165446d896f02ce) (w 0x16f43094a5f8b22 0x171c3714a618b72 0x20443d94a638b8a 0x1424532c7330f67)) (q (w 0x2336466801094cf 0x1bc43ad87f51059 0x1d7a534c2930eb7 0x1ecc3d0475f8e2e) (w 0x248419c897c94d7 0x29be2bc83c094db 0x1cda538c81d1035 0x205c3a147158e2a))) (q (q (w 0x6ca39bc1e10ede 0x2934499476f82d2 0x1d9a539c927123e 0x1c263a382ed0e12) (w 0x236e4b988db03e9 0x1b9253ac7890765 0x7d253bc5c50b8e 0x1d2a47ec9a711fa)) (q (w 0x155a387c1e10e1e 0x3042aa474b8852 0x29ee07e81b094f3 0x59446f4a7d82ca) (w 0xa6a53fc16d02d2 0x5a40db4a8184aa 0x2a1612a86229507 0x42543c1670361)))))) (q (q (q (q (q (w 0x12645274a8982ce 0x2a3640e87ba9517 0x1bcc4624a8f8f62 0x2a4e37d897c9523) (w 0x249c4998a8b1259 0x1cd651c87349517 0x36a3acc7590ed5 0x1dae18a84f1031e)) (q (w 0x2a564548597120d 0x2a5e45c859712e5 0x168c234844b0781 0x28f44594a998902) (w 0x165c2c9896e947b 0x8541504a3d947a 0x26b425689849537 0xddc1ba88a2953b))) (q (q (w 0xe9c4ee8824953f 0x27761c588258de2 0x2a8649f83751131 0x2a8e44f83751289) (w 0x2a96443838b1231 0x2a9e46185931319 0x25aa554c5eb0ba9 0x25f2555c8c30b32)) (q (w 0x1982556c8c30b2e 0x1cdc1a447cf8f9e 0x232400843499342 0x232646b80108e6f) (w 0x230446bc5a91179 0x2ac6129829c955f 0x182210cc1d70431 0x2ace337866d0806)))) (q (q (q (w 0x19c2417c7c5105d 0x1fca55ac401080e 0x209c3ef4ab78e26 0x11ba55dc80b1573) (w 0x8fc1ac4abd87c6 0x119c3354abf8702 0x1ff640887fc88cf 0x112421a47758eea)) (q (w 0x1f7a560c46f08e2 0x18543efc65d1412 0x209e41387f89587 0x15542ac844b0865) (w 0x248c1008984958b 0x184c55c8818958f 0x25e435b89ba9593 0x2b362e286509597))) (q (q (w 0xa52406ca711019 0x9cc12e47598eb2 0x1bfa567c36906da 0xc3a08ad1902a) (w 0x8e41208ad383c2 0x2b5e34a88c295ab 0x2b1256cc81d0ff5 0xa8c3374adb8986)) (q (w 0x2b7e11f829495bb 0x1f463fd881d0fa1 0x25f23fdc1870255 0x26da570c9af0d76) (w 0x2b5c4624ae38672 0x2b9635c897a95af 0x1adc4974ae79242 0xe9a573cae70d7e))))) (q (q (q (q (w 0xa3abc2910eae 0xfa237fc7010dfe 0x29c43f7470187f2 0x2bae016846e95d3) (w 0x29e60b38a79036d 0x11b2576c6950cfd 0x97a380c4710e02 0x119c2f34aef84e2)) (q (w 0xa84577829e88cf 0x75c0ec82a095df 0x21f2577caef15e3 0xd62579c3370672) (w 0x8fc48b4a219442 0xce447f4af5928e 0x2be60b6855495ef 0x11c257dc3e11581))) (q (q (w 0x12241e04afd883e 0x1c5e38b877895ff 0x21b23bcc6950db1 0xce44b54b01866e) (w 0x2c1610085d69607 0x2c1e0ee85c10b65 0x1b5a584c7711031 0x1743124b0b86ee)) (q (w 0x109c2384b0d80b6 0x2c4631d8620961f 0x1e0a3cfca090f3d 0x1a4c37147138e26) (w 0x282612a829c8f07 0x1b9a389c7130fe5 0x18ec3714b1386de 0x1ae435e85b2962b)))) (q (q (q (w 0x29be2ba8a6e962f 0x13ac3584b198aa2 0x149c08085189637 0x19ec3138782963b) (w 0x2c7e34986e68f07 0x1f8a590c16f0aa9 0xc5c37147e38fea 0x9ec14e4b238dd2)) (q (w 0x9dc14e4b2584ea 0x1ba4594c273164f 0x8ac14e4b2b964a 0x8ac015821a965b) (w 0xa82597c29d0542 0x2cce5778b3180b6 0x1cda59ac2e306ad 0x1f8239bc01115e2))) (q (q (w 0x139426547e1903a 0x2ce6244846e966f 0xa7a59dc6670c9d 0x1c5c1aa4b3d8586) (w 0x2d062ff866a967f 0x1ba25a1c16d06d9 0x20543d54b4589de 0xecc25a87890f57)) (q (w 0x2d2634a896c968f 0x2922544ca891319 0x16842d28a498ada 0x2d36246859c9697) (w 0x109c2ac4b4f8ae2 0xdb40ec8ace96a3 0x15440b784ca959f 0xab44294b538aae))))))) (q (q (q (q (q (q (w 0xa141578b559226 0x2d564e38b5496af 0x197a5acc6290db5 0x20443e94b5b8c52) (w 0x20461ef84708fa7 0xf025aec56f0781 0x15bc2a84b5f89d2 0x2d8e0f782d496c3)) (q (w 0x19ac33782310c11 0x2d9e27583c096cb 0x2da629285290781 0x19ba5b5c2770739) (w 0xfec1e04b6d891a 0x2dc65b4851896df 0x16a438c87f90cf5 0x1fe62b68b5c8e33))) (q (q (w 0xb4616981e905a1 0xa82169c7830c25 0x2b2436d478384ae 0x1f8c30b4ac98dde) (w 0x29562438a5496e7 0x11a25baca530521 0x163c51b4b77891a 0x21840084b7991be)) (q (w 0x25842c8898290c3 0x2df63f6865e96f7 0xecc0018ad10f11 0xb641708ad28f13) (w 0x8043e785d295a3 0xc5c35947cf8bd6 0x16444c646b38dbe 0x1bbc3e746df92d6)))) (q (q (q (w 0x2dfe27185a08f9f 0xf020f1c1e30021 0x164448f4b818932 0x16444374b839246) (w 0x11442d04b8590d6 0xeec2998b878b4a 0x163c4ad4b89876a 0x28da296c52d12ba)) (q (w 0xdb25c5c8c90b2a 0x10042d04b8d85ee 0x13ac3714b8f8b46 0x24dc2c789389723) (w 0x241c2c789089727 0x21b42c7886e972b 0x25e42c78988972f 0x16c62e085b09733))) (q (q (w 0x1b9a5cdc42708d1 0x1e441f4b9d8ae2 0x1c2638481e0973f 0x2e862ac844b0aa9) (w 0x2e8e2cb80e70349 0x1cc22f1c5e3160d 0x2a344144ba5903a 0x2ea63788541174f)) (q (w 0x16ce35b86bb0b65 0x2eae20784130f11 0x10ca5d6c27f0dc5 0x2ebe2aa855100ba) (w 0x1a02328c4570ca1 0x184a5d8c61906a6 0xffc0224bb38c52 0x2e943dd4bb58052))))) (q (q (q (q (w 0xecc51487a68f77 0x12943c447a788fe 0x14bc1e04a29895e 0x17a43384ba58a62) (w 0x124c5c04bb78546 0x104409e85449703 0x19ac13d86509773 0xc5c1b34bbb8ce2)) (q (w 0x4ec0d24bbd8626 0x2cb659682a0977f 0x1bc25e0c05d08d9 0x27c43df48299052) (w 0x2f0e320861e93e3 0x1bc25e2c1590365 0x1fd63fa882d905a 0x2f1e23287a38f46))) (q (q (w 0x27d25e4c9f30349 0x299c0d24bcb80f6 0x20bc3db4a6781ea 0x2f36284882f8de2) (w 0x20a25e7c9f313c1 0x206e40d881d903a 0x35c0984bd18daa 0x1e463c883b281af)) (q (w 0x196c3f9c7f50fe5 0x1ede3e287b68feb 0x245a5e6c0f51799 0x20c257bc6b915ee) (w 0x2f4e378835b0e2e 0x2f564f587f10cb5 0x221a3b6c7870ed9 0x11cc32d4bd78702)))) (q (q (q (w 0x2f6e23985a497b3 0x16825eeca4f0b41 0xe041ab4bdf8a36 0x2f8e246846c97c3) (w 0x6d25f2c0df0361 0x11cc2d14be7805a 0x2fae3b6832697d3 0x16725f6c0f50349)) (q (w 0x17425f7c45708a6 0x1e2c1d94bf18bd6 0x196c57486d48f17 0x1dce40e877297e7) (w 0x13845bf481d86b2 0x2fde210846c97eb 0x1b625fcc3c114aa 0x10945b04bfb954a))) (q (q (w 0x2ff606f81b496c3 0xf1c3c7c78f0765 0x17f21e3c5d10f86 0x8862e885d70442) (w 0x15623dfc7c50f7d 0x280448947c582e2 0x1dcc1ab4bff921e 0x30062ba86e28ee7)) (q (w 0x188430f805f0861 0x3016239859e9807 0x1b8a603c56d1405 0x302e3548c098afe) (w 0x2e9e3788ba70a85 0x30362d184e90b49 0x1b8a607c5e90cd9 0x123c4ea4c11949e)))))) (q (q (q (q (q (w 0x30561e5845e9827 0x305e1ae827304b5 0x304a60cc07b034d 0x7742d84c1388e6) (w 0xbfe0ed82fe8b63 0x16d2358c5c70d61 0x76c17e45b583ba 0x96e0ec825a85fb)) (q (w 0x97212fc1d904bd 0x75c10d425d83b2 0x1abe2e386ae8437 0x193a17dc1db05f5) (w 0x170c303464f8b8a 0x182e2e1860a8c0f 0x192a329c5c50ca5 0x1714326464b8b8a))) (q (q (w 0x18262e186088c9b 0x2c5a58dc5c71635 0x13bc3594b1783ba 0x16ce0ee85b28d67) (w 0x91a60bc1db182d 0x1be44f5424783a2 0x17e62dd85f893d7 0x1072352c5bf0d49)) (q (w 0xeac20d441d8756 0x10661d584188837 0x17ea124c1d10491 0x16ec2fe45fb8b76) (w 0x1a9e2df86a68bfb 0xbb2351c5bf0d45 0x74c17442ed83a6 0x81e0e7820685d3)))) (q (q (q (w 0x18d231cc5bd0c71 0xeb425b46358b7a 0x12d61d684b4896f 0x822122c1d10489) (w 0xea41ea4209839e 0xf4e1d483d287ab 0x16b22d5c1d50b55 0x171459d45ad83aa)) (q (w 0x27862c989e09677 0x2cba4fdc6f913f5 0x23e45444af195e2 0xbae0e982ea9513) (w 0x2b521a4c8f70691 0xeac5d54ad583a2 0x28a61d68a28965f 0x277254cc3b51531))) (q (q (w 0x1c2c00149dd8dee 0x1c3638680028e17 0xa381c7030005 0x1c1c00147058e0a) (w 0x8e38d80228007 0x782383c74103c1 0x1d140f0471b8e86 0x1d0e3a381e08e83)) (q (w 0xeca0f0c74903c1 0x20c437843b38f1a 0x1c8e3c387228de3 0x8a396c7870e59) (w 0x20543e340238f0e 0x1d1e40a87928e8b 0x1d423a4c8150e99 0x205c381474d902a))))) (q (q (q (q (w 0x1c6e40b871a8e07 0x1d02382c8090e09 0x20243c547419012 0x1e1e3f587c88ea3) (w 0xa3c5c7eb0fb1 0x1fac3a140038fd6 0xece3f583b28e87 0x1e5a38ec7c30e39)) (q (w 0x1f0c3d6478d8f86 0x1c2e3e1870a8f27 0x1cfa3c7c7c30f1d 0x1dec386473f8ef6) (w 0x75e0eb80108e1b 0x420f3c1e70021 0x73400841dd83ba 0x7660ec8010839b))) (q (q (w 0x420edc1db0021 0x234c00841e583ca 0x1e5e47180108ef7 0x423d6c8a70021) (w 0x23d400847c391d2 0x1f2647880108f8f 0x423ecc8850021 0x23b400847eb91f2)) (q (w 0x4641d80109013 0x7d2004c00903e9 0x3c0fa400d801a 0x7d61d785aa801f) (w 0x7d22d5c3af0b59 0x16e42d541f58b72 0x16b62e085b48b57 0x2cea2dac5c70d65)))) (q (q (q (w 0x165c5f646b388a6 0x205e37c89d4902b 0x2a62418c5971799 0x14743c7483b877a) (w 0x125440b48858a3e 0xf0c23448a788e6 0x142c0d1846491a7 0x2a343d98a390a8e)) (q (w 0x238e414882b105a 0x3052474c6fb122d 0x182433848ed8822 0x23c6566827b03d2) (w 0x50c5f048f596ca 0x27561d086d691f3 0x20a455b8a710cba 0x240ed4a99905a))) (q (q (w 0xfcc4fe4b3b801a 0x2f3615183a69757 0x27f2406c80d13d5 0x1da25f0c5f10be6) (w 0x2f5c36c4bed8f26 0x305602d825c97af 0x2b3a139c273073d 0x1df260dc00b018a)) (q (w 0x27942a14c1d93ee 0x206454689e58db2 0x197a60fc9f71052 0xd4430b4c218fe6) (w 0x2a343f086d70a8e 0x308e4fb88291032 0x11b2612c70b0ed1 0x4f440a4c27883e)))))))) (q (q (q (q (q (q (q (w 0x30ae3228b649853 0x6ca39ac735034d 0x15144548c2d826e 0x10444f787bf1772) (w 0x19c413d8acc985f 0x9fc3274c318cd6 0x302461ac6e71867 0x271e4e3865e9813)) (q (w 0x1e2261bc3890e1d 0x6ca61cc3cd078a 0x15845144c3b82aa 0x6cc09b85450a8e) (w 0xf1403d80731152 0x117c230883d079a 0x242c2d18473093e 0x15945dc4073918e))) (q (q (w 0x2d418a80d8907b 0x30f60d88193032e 0x168a3d1c7a308c1 0xbaa61fc585092a) (w 0x1c343d74c418446 0x31161e28a289887 0x1ec23e873508c1 0x311e11d89fc8e6b)) (q (w 0x1552610c6291841 0x1542624c1370946 0x29c436c4c4b8892 0x300c6098aa50fde) (w 0x2fcc31489110c4e 0x16042ad89130bd6 0x246448a86950ada 0x243c48683c10afe)))) (q (q (q (w 0x1fbe2398af7160e 0x1de03b83cf08c5 0x1b62609c4b3165d 0x313e5528c4d9036) (w 0x1fbc24689050b22 0x15b448485810ab6 0x2bdc48a89170d2a 0x24341e0857f1232)) (q (w 0x243460683c08fdf 0x150c547850698a3 0x314e256852101ce 0x313a3f7c7ef18a1) (w 0x245c34a85810ab6 0x15fc48c8af7122a 0x2e52628c90d0782 0x15b43f78c510d76))) (q (q (w 0x19ba3f7c90d0782 0xfa42374c518c4e 0x315e21a8c55800a 0x1b6447c86790a85) (w 0x2b6416b867e98b3 0x1b9a60fc829183e 0xe5c3734c5b89ca 0x317e13a865298bb)) (q (w 0x318e30f8c618c4a 0x196a3f7c7ef0b41 0x1af447f4c658c4e 0x218c1a3891698cf) (w 0x24341e087ef0a5e 0x31a61e28b2e8fdf 0xd1c4314c6b879a 0x31be31d8c0298db))))) (q (q (q (q (w 0x141430987e30f69 0x12b420883cb0b52 0x27ac55d8bb28f6b 0x4c255dc6950b52) (w 0x27cc60c4c718086 0x31ce08881b493e7 0x31d6319863113f9 0x155a61acc350dc5)) (q (w 0x318a63bc40d026e 0xddc4124c79884e 0x15940a18c5898f7 0xe9c389866098b3) (w 0x4f42b285428e27 0x31fe18b86e898fb 0x1fba18bc3170d61 0xb5c1b44c81970e))) (q (q (w 0x49c0c94c83826e 0x17a44fc41278362 0x27e634a863d0cd6 0x1ff428383210cfd) (w 0x1af441588ff0f66 0x2ea2642c69517fe 0x24442ad8ba98822 0x321424989f90b46)) (q (w 0x2bdc48a87ef095a 0xcf447f4c85922e 0x321e29586bf10c6 0x245c28d8c85120e) (w 0xc5c3744c85920a 0x168c22983178dc6 0x2bdc64289190b06 0x320448487ef0776)))) (q (q (q (w 0x3226225861e990b 0x184a2fcc2290bf1 0xf02645c4110b52 0x1ba42c4c5890b16) (w 0x323638787e88b17 0xc5c5c8c4e91721 0x17dc1118660991f 0x324e31486d49923)) (q (w 0x19aa31ac7e70c69 0x19b264ac3fd07f2 0x78264bc66f0806 0x5c2324c998712) (w 0x187a64dc3cd0a12 0xc343524c9d8b5e 0x1ad448a46a58d96 0x110c21e845e993f))) (q (q (w 0x141c1908c669943 0x11342194c678cfe 0x17e62fc86ca9947 0x1b5a652c32105d1) (w 0x784319865f04d6 0x1f2c0fa867d0606 0x324436585f50f1e 0x20ac4f387fd0d2a)) (q (w 0x20b455b882914e2 0x240c485860d193e 0x12d264fc90f118e 0x329e33e867b0166) (w 0x32a631e84250c3d 0x184a655c44f013d 0x1f72656c447087a 0x1a546494caf8e1e)))))) (q (q (q (q (q (w 0xdb41ca825c9927 0x32ce34186209963 0xbf265ac749040d 0xdb41b58cb7861e) (w 0x10042038a229973 0x32f60af836a9977 0x3142654cbf84b2 0x10945b08cc18aae)) (q (w 0x31b2661c3bb0ade 0x2e04636c59d0a62 0x331e1db8cc5921a 0x327c24d8631138d) (w 0x218c5d28c050b3a 0x20b455b890d068e 0x20ac4f3869513d6 0x245c3f78cc71226))) (q (q (w 0x1a545ff8c67094e 0x331c41587fd0f66 0x271e48b89070fde 0x1c3c318837f0dad) (w 0xb743e587cd110a 0x13ec33d867f03ea 0x301422f8c910796 0x231c481890b0a36)) (q (w 0x2adc4e38c9f8d2a 0x20b43fe8a710f4a 0x244c415882913de 0x241c2a8840d198e) (w 0x271e3f7860d122e 0x15cc44383811899 0x313648b86950ab6 0x33161db8cc5122d)))) (q (q (q (w 0x327c633cc6717fd 0x1ff453887a5156e 0x20a44f7882d0f66 0x103466289131056) (w 0x128c26580c50aae 0x1fbc1db8c4d138e 0x245434a89071986 0x271e30689171232)) (q (w 0x124c640851b13f1 0x32124fcc7ef122e 0x2e042d14c4d88b6 0x31365c78c4c9903) (w 0x19fc2a1834f0db1 0x20a43fe8a8d14e2 0x12b4626855b1056 0x1a5448389c71212))) (q (q (w 0x271e48b8919122a 0x313648683bb1901 0x327e6268cc50fdd 0x327c48986291615) (w 0x29c448b89150d2a 0x2f5a585c9111052 0x1a54585855b0ae6 0x20a45388917122a)) (q (w 0x18a403989129617 0x10445d48c230ab6 0x1e945858909095a 0x244441489ef151a) (w 0x245434a8907138e 0x2bdc48089171232 0x1a7c1a28c7480e7 0x240636d86d90d42))))) (q (q (q (q (w 0x1fba4e3c9f91229 0x12b45d449f9989a 0x27e42ad856f1212 0x241c3f789c71222) (w 0x15cc62749c7922a 0x1a5466289f98ab6 0x24644e38917122a 0x33142ad8c1e9617)) (q (w 0x241c5858909095a 0x271c48b89150d2a 0x2fea4e3c91900e6 0x2cba585c55b0ae6) (w 0xf2c2824bd781e6 0x271e57b89c697f7 0x15bc2d1844916a5 0x116c64287ef0776))) (q (q (w 0x2c2c6364b5380e6 0x246434a882914e2 0x306e0638c1a9617 0x31d444284a718cd) (w 0x9bc1c6863103c2 0x15cc36c86d5110e 0x11cc6488b8f0ab6 0x231c481890b1616)) (q (w 0x1ff43d98913120e 0x2adc4148a711056 0x246448a8695105a 0x156c4f2438d87d6) (w 0x12b433f82d7171e 0x241c5a9838d1212 0x2a3441587fd00e6 0x1a544e3882914e2)))) (q (q (q (w 0x2bdc48b8919122a 0x11d4318865a80e7 0x320429285a0871b 0x1cc64385a09207) (w 0x1a544fc89c7922e 0x279648b8919122a 0x27e664285291475 0x300a5a9c07308b6)) (q (w 0x189c2c286bb160e 0x1b6436a8911154a 0x244c4148a711926 0x27944e3855b16a6) (w 0x245c22d89150d2a 0x1cc35b80731232 0xed42ff8c3080e7 0x114c1dd8316938f))) (q (q (w 0x27965c785a30fde 0x142c28e83cd165d 0x22a40d880df0a0e 0x150409b813d027e) (w 0x20a43d98a8d0a86 0x231c48584ad1056 0x300a09fc3eb122e 0x30bc55b891118ca)) (q (w 0x2c1c23985eb105a 0x1aec2d28913121e 0x4fc483852913f2 0x161c2b888871212) (w 0x27942ad8a4f0b06 0x2454039845b121a 0x10cc2ab4073922e 0x132c00580c5027f))))))) (q (q (q (q (q (q (w 0xdbc5ce4887975e 0x203e23e880e9153 0x36a039caf700e5 0x2d60998135016a) (w 0x36e2bd85770781 0x187c312845718bd 0x1d043a982468aef 0x128c20682d28af7)) (q (w 0x142a169c5550aae 0x187a463c4b101da 0x11444e6490b8c7a 0x18f4335490f89d2) (w 0x244e66085509223 0xe9a4e6c15d0aa9 0x10945e149e586ee 0x190c1ca86e893f3))) (q (q (w 0xdac06182fc954b 0x1d341224b5386ce 0x1ff433d4bc38e0e 0x28142d14c1f9056) (w 0xeec3f74c239226 0x12a46094c2f876e 0x2fee2568bfa9827 0x2fea488cb811221)) (q (w 0x3940d24c4d905e 0x115c2268550989f 0x319622883c098bf 0x1b92633c0670139) (w 0x10344694c6d8c8e 0x31661c08c5891a7 0x31e42bb83bb1225 0x280c2708912990b)))) (q (q (q (w 0x327e2708a02990f 0x96a660c41f1225 0x1c6c3b0425b84ea 0x13945014761857a) (w 0xeec6604a0389de 0x32162138c84998b 0xc5a663c0db0aad 0x327a664c3c10c82)) (q (w 0xf642344c9f89d2 0x242e210890a9997 0x333615a82b90e1d 0x333e2f981fd0ba5) (w 0xbaa668c0f50351 0x10342364cd38606 0x1e3c40286a299ab 0x33662258b5e99af))) (q (q (w 0x19aa4f1c42113c5 0x120c57f4cdb889a 0x32ec5c883c095ff 0xf7c2374cdd8c76) (w 0x338602e81b299bf 0x3d44f04ce388e2 0x23c622688f099cb 0x2d9266dccdb1861)) (q (w 0x1d9c17448f191e2 0x33a616b868099cf 0x11c2675c3f50ba1 0x191418b4ced87c6) (w 0x114c1e04cef8776 0x1b8c2298c3299e3 0xeec3274c338dce 0x33d61ed846e99e7))))) (q (q (q (q (w 0x141267bc4ad0a0d 0x1a545ff4cf9895a 0x33ee1fd846e97ff 0x24146178a550b45) (w 0x6c267ec90d00e6 0x33ec2d24cff821a 0x295467e85850fde 0x24340398905185e)) (q (w 0x20be4178cf899fb 0xf7c48b8b6517fd 0x1cc4828c2f14aa 0x241a5ffc51b121a) (w 0x115c1e18bff105e 0x146c2c683b51076 0x30bc52a85a50b46 0x24244868073120a))) (q (q (w 0x187a417ccfd1232 0xd6241dc675160e 0x2c2c48b49098eee 0x30bc52a856f0fde) (w 0x20bc4868073120a 0x24146178a550b46 0x33023f7c90d00e6 0x2bdc48a482f8ade)) (q (w 0x293c2d147ef8fde 0x30bc52a87ef122f 0x1fbe0398905121a 0x1fba48cca4f1991) (w 0x24146178a5519f6 0x29542d2890d00e6 0x24340398905185e 0x1fbe2b885a280e7)))) (q (q (q (w 0x1b92039c8e900e5 0x4140da48e984f6 0x1a8434f8c74920b 0x1a86227806c8d3f) (w 0x22aa57bc1430a85 0xdaa585c1bd0366 0x54c4664bff84a6 0x33061ba8824985f)) (q (w 0xdb2664c3471261 0xe2c4994cfd84aa 0x2b0e3148ac29a03 0xa72681c3810db5) (w 0x17dc63a4d05846a 0x55461745f78bea 0x341e0e38888985f 0x34261c2830d0db1))) (q (q (w 0x342e15282a90e0d 0x34360a3814b0e15 0x343e2c285810781 0x111431c4d118b3a) (w 0xa9415481e09a27 0xdac187836c9a2b 0x3c00688cc9a2f 0x34044444d19924e)) (q (w 0x346268dc5850b06 0x176c14d4d198012 0x2a14333829c9a3b 0x19a414f4d1f84aa) (w 0x138426445db8bb6 0x2cb410d82a09a43 0x349618786e69a47 0x178a693c02f0541)))))) (q (q (q (q (q (w 0x109c64345e38cea 0x2d762748b5c990f 0x34a62ab80c50aa1 0x10ca695c1570365) (w 0xdb45d0855904aa 0x16c434886c09a5b 0x151c54785049a5f 0x5a40b288cc951f)) (q (w 0x188422684309a63 0x249c68c4d338c4a 0x34d624785a29a33 0x2dba17cc2f906d1) (w 0x2dbe236846f0896 0x65269bcc3f1749 0x2ed269cc39702b6 0x2ed604f80a1045e))) (q (q (w 0x86a69dc5e50435 0x16bc6304d3d845a 0x83c14d45af993a 0xdac061836698c3) (w 0x350613b866e9a7f 0x64c0ca827d00d9 0x4f42c981a680db 0x1a1427286b084fb)) (q (w 0x2afc5848b589a87 0x29bc2aa4abf8702 0x351624484689613 0x19ea6a3c6270c29) (w 0xc4c17e47d18fa2 0x352e3a0879a9a93 0x35360f482c11565 0x19742e982870c29)))) (q (q (q (w 0x1bbc55b87d50fc6 0x35463af82909a9f 0xe9a6a9cd4f1041 0x2fc0ed4a219442) (w 0x155c2718c649aab 0x7a412f4c658ab2 0x16c5778d230436 0x43c5434d579a46)) (q (w 0x356e1328ad29ab3 0xa826aec2531971 0xe9a6afc1d903ae 0x187a6b0c375038e) (w 0x6c212dc62504b6 0x43c4304d63821e 0xfe46324d6590da 0x6ca6b3c47108da))) (q (q (w 0x128c3404d6982d6 0x80c0fd8ad29ad7 0x35be2d4867a9adb 0x19fa3bac7750cfd) (w 0x189c3114d7185c6 0x1c1a6bac40d1ae7 0x2b6433f4d778e9a 0x1f3e15887ce9af3)) (q (w 0x2b4a6bdc75f051d 0x22726bec3af0b72 0x9fc3294d7f8702 0x360e15689e49b03) (w 0x36160b380c1036d 0x361e088810d146d 0x35ca658ccb106d1 0x11cc32f4d89846a))))) (q (q (q (q (w 0x132c27185569b17 0x4723e2c7c51b1b 0x21b26c7c0050016 0xf6c59c4d91868e) (w 0x30c41fe846e9673 0x316c5844d938912 0xd522bac3b70aea 0x295216cc2d906f6)) (q (w 0xdee2d085a50b02 0x316e07e810311bd 0x2dba6caccd90b45 0x34d45b7c5a5181a) (w 0xce44c64d97891e 0x366e52d858f1b33 0x28f4088810d16f1 0x366c6cec1b516f3))) (q (q (w 0x1a544c74d9b947a 0x36861ec8a4e9b3f 0x1c026d1c38b0db5 0xfa26d2c0050856) (w 0xd1c4c64da787fa 0xfec2114da98b1e 0x16942d1846d09d2 0xfa2211c48d08de)) (q (w 0x338451e4dab87f6 0x20643bc898c9b5b 0x262c17183570ee2 0x2afc4c38da50d6a) (w 0x29fc52d8b930702 0x6d40d98105026e 0x1437785a10ab6 0x108c5cc8a4d131e)))) (q (q (q (w 0x14b42408ba5147a 0x21bc6d6846d14ba 0x14b46cd858f1b52 0x108c61d88928847) (w 0x108e2c78a3d1b36 0xfa43b8c5e50541 0x316c0818ce300b6 0x108c5ca81b3036a)) (q (w 0x14b4243858f147a 0x363c54d83e894bb 0x6d40028ce300b6 0xcf44c64abf8366) (w 0x2e5c55f8b7914b6 0x108c5ca81b514ba 0x14b4243858f147a 0x2f0401688de8847))) (q (q (w 0x6cc05e842308de 0x14b451e858f036a 0x296e2d4867c8847 0x2976310844d0c49) (w 0x2afe03e8089106d 0x2afc45880791089 0x2de61e58462957f 0xa525c9c47d0cc1)) (q (w 0x2244fa475b8eb6 0x2e6607a8506972b 0x24d4458813b111d 0x22fc09d889c98b7) (w 0x18fc3104d9b9286 0x36a637a865a8c7f 0x29743108d8106d5 0x2cfe59f86f09b03))))))))) (q (q (q (q (q (q (q (q (w 0x1c2c3aa4dad86ee 0x243e34daf848a 0x29ea6d8c99f001a 0x75c14d4db382ce) (w 0x340048db583b2 0x159437489329b6f 0x5a41b54db98ab6 0x36de0078db69b77)) (q (w 0x13326dec24b0539 0x1eb26dfc54b09c6 0x3c45c8009001a 0x13bc3584dc19172) (w 0x37163748dc38dca 0x19b433884531599 0x372606385589b8f 0x2a926e5c6b90995))) (q (q (w 0x190e1ca86431b86 0x1ac2552c39516a5 0x9345774b45968a 0x191c6a64dc38542) (w 0x92c594836a9a9b 0x1abe5a286ae9b9b 0x19b25a2cb810ce1 0x104422f4dcf8c76)) (q (w 0x374e20884609ba3 0x97a6eac1531ac5 0x5946b14dd780b6 0x37665a489689ac7) (w 0x16326edc6951369 0x247a6eec5a1170e 0x16a44944ddf8796 0x104c2078a289bc3)))) (q (q (q (w 0x379622b864e9bc7 0x34ca6f3c39106cd 0xac0da4de984aa 0x37b612a86249bd7) (w 0x1632697c6b51a5d 0x2e3c6f7c3b5076e 0x37ce31488bc9be3 0x37963728de50dcd)) (q (w 0xa7a6fac55b17bd 0x83414f4df7842e 0x94c0ec8dc11bf3 0x22d26fdc29d0496) (w 0x22e42ad8565144e 0xb0c10682989bfb 0x125424d83c0841b 0x3806015829e9bff))) (q (q (w 0x380e16282c11b81 0x2eaa702c24d0c7d 0x9ac111830b0886 0x197436b86d50cb6) (w 0x540194bab8dea 0x1c740f0401587ee 0x2440498267002a 0xce2f5865c802b)) (q (w 0xb2c6e04091855e 0x29ac22f40938592 0x2ac65242c98a0a 0x2e044e343f78606) (w 0x31fc58a471d876e 0x293c37449c78c76 0x164420887a294d7 0x31fe5c0859c8f47))))) (q (q (q (q (w 0x22d2652c63b0dc9 0x2abc45d4e078822 0x382e20885449c13 0x1552706c49d0781) (w 0x1f442e84e0f82c6 0x1bd431487f48fa3 0x384611f86148feb 0x1ba2709c75d0525)) (q (w 0x109c2364e158ab6 0x3866247846c9c2f 0x27fe2d489ff1059 0x386e4a3852110cd) (w 0x3876498852110c9 0x1faa70fc4030c15 0x2aca710c8610a42 0xc2711c1f104fe))) (q (q (w 0x26e2712c1110426 0x193c3764e278822 0xa72714c3bb0afe 0x2e9451d4e2b84ae) (w 0x127c55f4e2d876a 0x1ad44604e2f891a 0x8c4116829e9c63 0x364e1da8d929c67)) (q (w 0x38d61da843513a1 0x3552627c1b9189d 0x38de1b4836b04a6 0x289a71cc05900dd) (w 0x2da42d24e3b8ae6 0x38fe06981349c7b 0xf02720c089123d 0x14a45ae4e438d5a)))) (q (q (q (w 0x3f408188cc96bb 0x2c5e2e08b169c8b 0x108a2d9c5c10b65 0x9ec359442389ee) (w 0x36fe0628dbe8d67 0x194202cc0590d41 0x4546c346518b8a 0x34ee0178d3a8d43)) (q (w 0x30026c3c1051c89 0x1bdc4f24c018d52 0x2d6e37a8b5a93cb 0x1de259dc00f1675) (w 0x1bd45ac47798de6 0x2e662cb8b9896b3 0x353267bc58f19ed 0x16445dc4d4d83e2))) (q (q (w 0x23b62c888ec9773 0x306263ec59318f9 0x164441e4c198b32 0x285e2c98a16907b) (w 0x231a5fdc59117f5 0x100467d48c78b2e 0x33462cb8cd09c8b 0x190a6bec1d51af9)) (q (w 0x1be4048464383de 0x314e2c78c528123 0x313266bc5bf19ad 0x7446d74c4d8b22) (w 0x15d61df85749b5f 0x2fca500c6f91401 0x165464d4bf38dea 0x1cd62cc87349937)))))) (q (q (q (q (q (w 0x31d2648c6f91921 0x163c5474c758b7a 0x17de2dd85f6951f 0x1a7a684c6f71a11) (w 0x73c6b6469f8b7a 0x2f862dd8be09adb 0x238a164c5950591 0x1bcc54c48e38b32)) (q (w 0x46c003811e9533 0x47e37a838c8237 0x324a1c6c58f19f1 0x1bdc6c14c938df2) (w 0x35760058d5c99f3 0x31ea5d4c5911751 0x1bdc6d64c7b8dee 0x1ed62ca87b49b07))) (q (q (w 0x22a6d6c2750c9d 0x2c1a045c7050e3e 0x10d238fc5e10d16 0x5ca723c05d0a9a) (w 0x38620b9c005000e 0x16a42e94e49884e 0x39362138d669c97 0x177601785dd1a79)) (q (w 0x97a69ec021040d 0x393e30d805f04ea 0x1752728c3b51599 0x7dc14f45d58796) (w 0x39563e685aa9ca7 0x395e2e185c50cd9 0x39664b683cb1361 0x396e0f586bd0431)))) (q (q (q (w 0x397610a820b1565 0x33fa728ce510c11 0x38d41f44e5f82a6 0x17c3804e619582) (w 0xf0c2068a8e9cc7 0x16c14e4a8f88da 0x399e2ad8be89ccb 0x39a64d885eb1389)) (q (w 0x81a735c1050361 0x32bc2fd4e6d8e9e 0x4340888d5e9cdf 0x39ce2138aee9ce3) (w 0x194a73ac3810ef1 0x270273bc62114ba 0x26da73cc9ad0bd6 0x357a73dc9a90bd6))) (q (q (w 0x3c3f54e7d801e 0x39fe4d18009001a 0x25ec740c69512fd 0x3a1620886189d07) (w 0x5d2743c3b707cd 0x93414d4e89817a 0x31f43dc86d89d17 0x3a3e05e83689d1b)) (q (w 0x31b2748c4ad0cf5 0x1ba2636c6470d5e 0x16145b44e938ae2 0x4f42b28c529d2b) (w 0x267c34a89a698a7 0x1a546d84e979346 0x3400787eb148a 0x77274cce970012))))) (q (q (q (q (w 0x1704004800d001e 0x3a761778b3a9d37 0x26ea74fc00f03ad 0x2632750c9bf0d2a) (w 0x2f0a751c8a10aca 0x1a544984ea584ca 0x3aa656b88c09d4f 0x34fc1b5805d02e9)) (q (w 0x3ab60738cf69d57 0xda270ece1d1241 0x24aa6e4c16f1b92 0x3abe3138629150a) (w 0x11ba758c217160d 0x58c2ab4eb3805e 0x3ade1c58b589d6b 0x2d6a754c6b91d51))) (q (q (w 0xa72574cb5915d2 0xe4c74e4eb9858e 0xd9a75dc36d06d6 0x38043d64ebd85ee) (w 0x3b062908cf69d7f 0x1ac2761c5330b39 0x33ce6f28dc519e6 0x3b16679827b1b89)) (q (w 0x3b1e73b827b0c41 0x371a764c71b1cd9 0x10342ac4e519ca2 0x1bcc40d87789d97) (w 0x3b361e588b09037 0x31d42fb851f0d95 0x354c36b4ecf8de6 0x18a437a86950bd6)))) (q (q (q (w 0x3b461c883689aa7 0x2e5c2948cd908d9 0x3b4e2cd8873170a 0x21b42ca846f10d5) (w 0x18a43798da29dab 0x71c6cb88329daf 0x1bcc439838b074e 0x208c3c282af1b2f)) (q (w 0x2e5a76cc55b1dae 0x103423688111492 0xa8c14e82350c2e 0x218c3c28ab91b2e) (w 0x3b5c76c88231032 0x218e314855b10e6 0x16045cb8a5519bd 0x21dc431885b0ae6))) (q (q (w 0x1aec5cb486390e6 0x21f266fc8731492 0x2e6c38e887910c6 0x15c41e0887f07b2) (w 0x1aec5cb856d0ade 0x3b52431c87319be 0x15b41e085a507f6 0x11ba5cbc56f10e6)) (q (w 0xf045cb8cdf87ae 0x2e5e2b788730ada 0x2e5e5cb8ed30b49 0x71c1c582bb0e25) (w 0x216c43e85eb0dde 0x21e42c0883310fe 0x123452a848f149e 0x21d45cb8473090e))))))) (q (q (q (q (q (q (w 0x3592389c87310c6 0x21cc5b881131ad2 0x14540d8486390da 0x166442e88630a96) (w 0x15bc2b683c107f2 0x16544368b8510e6 0x2da42d2871310d6 0x2e142ca856f10da)) (q (w 0x152e439871310d6 0x1c4e27b81131ac9 0x218e086811110c1 0x21cc006800f10c1) (w 0x1b9a5b8c8730012 0x1dd41ad4b97975a 0x155c2a881370946 0x34004880886b7))) (q (q (w 0x34fa3bac997001e 0x240ec4bad8496 0x244644d65801e 0x365e4b0800f001a) (w 0x3b4e4b18201123d 0x285c76ac13b1125 0x16a44c24ed7834e 0x3b560a68ed49db3)) (q (w 0x3b6e07a80e510d9 0x3b7648d823f1255 0x3b7e002825f0539 0x3b860a1814d1101) (w 0x24da771c13d1115 0x3b9643388ad01ce 0x3b6c43280e71241 0x24ac6e9891e9dcf)))) (q (q (q (w 0x3ba600680109ba7 0x3400780090f85 0x3c6d84eeb9326 0xa443ae84609b63) (w 0x35ee6bd86f08ebb 0x3bb64988201135d 0x20b2777c4910ce1 0x2242324ef18dea)) (q (w 0x1346ad4ef38796 0xe9a77ac293051e 0xb841934ef7855e 0x87c18681e09df3) (w 0x42c0ec4efb8b7e 0x12b46b84efd8202 0xf2c20889a89ae3 0x26a277fc46308c2))) (q (q (w 0xa4c50c892b0402 0x1bf437d89bc9e03 0x3c163148e109e07 0xb3a783c5851749) (w 0x3c26050809f045e 0x3c2e43a81bf1175 0xe2c2b286f71d19 0x3c3627585329d1b)) (q (w 0x282484c9090a89 0x65a140c28104f6 0x1bdc36d4f0f8ab6 0x3c4e03c88b29e23) (w 0x28da61bc385186d 0x3c5e50a8f1582aa 0x296278acf150365 0x167a78cca3d190a))))) (q (q (q (q (w 0x1341244f1b8a36 0x3c7e21686249e3b 0x3c761478f1d0525 0xa3c14880190411) (w 0x197436286d69e43 0x3c960a98a7a9e47 0x3c8638387491e41 0x14de29b84d5168d)) (q (w 0x17ac5f88d3d0ba5 0x2d1e38389d90e92 0x34a269ec7e30c29 0x52437f4f27884e) (w 0x3cae2138be29e53 0x169231ac7410c69 0x127c3374741974a 0x18f421086229e5b))) (q (q (w 0x18f421286229e5f 0x3cce24785a49e63 0x16046ff4d379a6e 0x3cde2d28f358b42) (w 0x224479ccc3f174a 0x25cc0e081bd108e 0x28da79dc1bf10da 0x2f414e8e0100b6)) (q (w 0x1b6c30785449e7b 0x21b478b88909e7f 0x6cc05e81c9038e 0x34141ac4f17836a) (w 0x309e2408c269e83 0x20ba7a0c7171e81 0x297c0d9482f8776 0x3c437f4a5f942a)))) (q (q (q (w 0x3d162408ba49e87 0x256a6e7c6011b9d 0x10143384f479832 0x3d043784f498816) (w 0x3d2e64b8a6e9e83 0x16727a6c4531749 0x3d1c4234f4f94aa 0x3d4626b86a69e8f)) (q (w 0x28f2065c4df0195 0x285478a44df8ae2 0x3cf40d94f159e4a 0x13b40cc4f3d836a) (w 0x3d5633385a29ea7 0x16842d1852f1bfd 0x3d6617187729eaf 0x17f27adc2af18f5))) (q (q (w 0x3d762e985d707e2 0x2ad47afc4570781 0x32042d28f618cde 0x211c7b1c49f181a) (w 0x2e042b6852c9ecb 0x16842d28973145a 0xa540d183269ecf 0x3ca60a28f289ed3)) (q (w 0x2db44bc4f6b8e0e 0x3d0a5b6c6270c52 0x8fc59f4f4381d6 0x19f47a88680967f) (w 0x1d1440381f51ea3 0x1c2a7b6c7070e1e 0xa3a7b7c08500fe 0xfd42fd4f71846e)))))) (q (q (q (q (q (w 0x9ac137865f0cba 0x3dce31d866e8bf7 0xab44bc8847093e 0x168a7bac2a3055e) (w 0x3b9c4594f77893e 0x3d862748f609ef3 0x168c2d08f4d191d 0x12343384f4d8ae2)) (q (w 0x25bc2c38a269ef7 0x4dc09d814d1122 0x38b45ee4a2792e6 0x3dfe35c8a6c9efb) (w 0x3e06312805b1acd 0x3e0e138827b0c45 0x334a706c4971c19 0x3e161ac8355015e))) (q (q (w 0xa7a7c3c5a90d01 0x12745a04f898416 0x323664686389f17 0x19c27c6c43f0c71) (w 0x11aa24ec5ff093a 0x1fa431c4f8f881a 0x384430c870f087e 0x162e7c5858a9f23)) (q (w 0x16a441487e10c31 0x3e4e3ee8f5c9f17 0x1b5c223826d0c69 0x1ae44bd8e831036) (w 0x27dc40c8341068a 0x23644b8865518f6 0x24dc4bf83770dee 0x28027cac60d14da)))) (q (q (q (w 0x25ec741881b1bea 0xddc7ca89790d72 0x25d4536893712fe 0x7845f083c69beb) (w 0x2db431784d512b6 0x16a436b8cad0cf6 0x3dfc4bd8e831036 0x2b643e98341068a)) (q (w 0x20ac15188190fc2 0x25dc63d89f71052 0x25c44a589751bea 0x25fc1bb86f711b2) (w 0x29b435e897d126e 0x37d64828a3c878f 0x37d46618ba51ecd 0x25f44b9834710da))) (q (q (w 0x21b27b3ca6d0d72 0x3c647cac347120a 0x25f435c8b071ece 0x1b2a78cc3c714da) (w 0x2f8429b85d107de 0x2cc16e8cad0c5e 0x296c3bc86d709aa 0x209c53889e71ade)) (q (w 0x1dfc3c089d91572 0x2b2229bc5a90efa 0x2f8c5a6840d0ab6 0x25cc6138b6d174a) (w 0x256c52f8a588f03 0xd1c4368df50f02 0x16a429b89e50546 0x252c35c897b1d06))))) (q (q (q (q (w 0xddc37b88d912e2 0x29b44be893712fe 0x3c644bb8975078e 0x206415a8b468f03) (w 0x1b5c1a089e5068a 0x25ec74185a90a6e 0x1e044bc86290d72 0x252c4ba8f1912ee)) (q (w 0x1bdc18e88d912e2 0x25f449b897f06ee 0x29b435e83c714da 0x297e2b985a28f03) (w 0x2b2653686bd1e31 0x33e44bc82a31ec9 0x16a429b8d5313ca 0x23644b989711296))) (q (q (w 0x25d229bc3770dee 0x2b244bb85370d7a 0xf1c7bf897b1d06 0x24dc4bf897d0f02) (w 0x2e942ce43c794da 0x18ec32084a08a6f 0x29342d18b8f1e72 0x224443685870dd2)) (q (w 0xe9c1b78375068e 0x3d023c0c6fb12e6 0x1df43c082a30742 0x25f437d83c713ee) (w 0x2b2649b896f029a 0x21b45268f391e8d 0x25cc66083471122 0x1c044ad4b478df6)))) (q (q (q (w 0x8d47c5840d0822 0xa8c14f829d0426 0x25d44f78715168e 0x24dc0a6897d0df6) (w 0x29b41e386b912f6 0x29b456489770d7a 0xa8c79e4ac992de 0x1bec5138f4096db)) (q (w 0x25f449b83c70742 0x3cf44594a278546 0x1df43c082a3144e 0xf1c4be86fb13ee) (w 0x3c544364a27926e 0x1bec66083471122 0x2b244598b6d96da 0x375a564c93712fa))) (q (q (w 0x2d1c151829d1656 0xb4c09b8b6d1166 0x20a438a87e115b2 0x1af44ba85a913de) (w 0x289c4bb8ac90ae2 0x29b449b86b912f6 0xb4e4be86fb078e 0xf1c7ba8c1d0f01)) (q (w 0xb4c483897d0df6 0x3dbc68a4a27926e 0xb9c50b8b471593 0x27bc5e9871505ba) (w 0x1bec46c89711296 0xf025a3c14d047e 0x2d1c5724b6d8c0a 0x289c4bb893714da)))))))) (q (q (q (q (q (q (q (w 0xf1c4be82d3120e 0x22cc7ca8a6c944f 0x3072513c97d144e 0x1e025a3c97d0df6) (w 0x2cdc37147819eea 0x10343138d290aa2 0x1f842d48f8b1c22 0x25ec35e882912ea)) (q (w 0x24dc11f8a6d0d72 0x15c45a3878112ee 0xb4c4838a2712de 0xf1c49b897d0df6) (w 0x1bec1d0803285a7 0x241e2728bae8f03 0x289e2b88c8f0b41 0xf1c4b78a511b21))) (q (q (w 0x3642169c97d05a6 0x335430b4b47974a 0xd1c7a6886c97c3 0x25cc4be82d30d72) (w 0x2b92169c3c714da 0x29b449b83771036 0x22421e3c55b12fa 0x1a844368155038a)) (q (w 0x211c0da81b31eae 0x3cec45989731e2e 0x28aa49bc2d314da 0x71c43688471bfe) (w 0x15bc44883c1038a 0x2b964b985730ada 0xf1e4bf83c7126d 0x28aa60ec129013d)))) (q (q (q (w 0x21b44238cc18936 0x293c44881c5038e 0x25cc1e389370b0e 0x56444843c785a6) (w 0x211c24081c70a5a 0x25cc7ab8a35174a 0x16842d18f3b1166 0x14b40ac81b0926f)) (q (w 0x224461d848f0d42 0x21b40e481c5108e 0x22cc18e85a3126e 0x241445946a19e76) (w 0x2ed450349379e76 0x3ccc2c081b30312 0x7144238891091e 0x14b449b886d0392))) (q (q (w 0x3cec45986a115ca 0xb4c5368973078e 0xb4e03e82908313 0x2bb21e3c3391111) (w 0x309417646a1895a 0x24de1298cbc85db 0x9ce1b4827306d9 0x7dc145829f00e5)) (q (w 0x2bc1764a078546 0xf2c58242ed83a6 0x2b961998706946b 0x34325dac4ad18f9) (w 0xafc14e4c25810a 0x39044554cbd8496 0x2bcc664886499ab 0x3b9c074885c9993))))) (q (q (q (q (w 0x2240d440e989ee 0xb0c7c44cf981ce 0x375e15788249aa7 0x5d26b2c00d1ac9) (w 0x29a26fac00f001a 0x18ec4db4a698402 0x2c7c33f4e41937a 0xf2c4ff4b1f8ab6)) (q (w 0x267c6d84f158402 0x215c19c883e9b63 0x3c661d382ad1e2f 0x328e02f861b1945) (w 0x3cf644e838b137d 0x3d0644e813d1311 0x3d1e59d8d6506d9 0x22ac7b2c3391185))) (q (q (w 0x8047098b789ecf 0x1c541448a169eeb 0xddc4f78c7b103a 0x16ec3654f7f829a) (w 0x3d44914f958b7e 0x51c3c44f9792de 0x3e6e38a827c9f33 0x5d27cec3ef07a9)) (q (w 0x3b427cfc005000e 0x3ba27d0c00d1d3a 0x246a774c009001e 0x1a40c94fa3829a) (w 0x2bd657a89b69f4b 0x335a07dc72701f5 0x1d64193472787ea 0x335e37b8f7e8eb3)))) (q (q (q (w 0x1eb26ebc6fd1bad 0x8042ea4f7f81fe 0x3e9e1e585d68bab 0x37027d4c04d0e15) (w 0x259a7d5c393071e 0x236a7d6c9650c52 0xf1c4504faf871e 0x2c0e581891e878f)) (q (w 0x3ec668c83391cfd 0x34004800f0fb1 0x6b60aa81ac9f67 0x1f227dac57d0dd1) (w 0x3ede0068009001e 0x3ee617184ad0d01 0x23bc4cc895513f9 0x19b413f8dc693fb))) (q (q (w 0x53c0a8870a9f77 0x5463148bf2829f 0x12b467b819d0a85 0x52c20b85469f7b) (w 0x8c41388d64882f 0x3efe1008e4a84e3 0x3f06208813d0e69 0x3f0e4a1823f1365)) (q (w 0x3f164b382b11089 0x3c006800911bd 0x3f26073887c9f8f 0x26aa7dbc99b1f6d) (w 0x5344a34fcb8796 0x260c7e34fcd931a 0x3ba64268ee89f8f 0x2e8a7e7c0b901b1)))))) (q (q (q (q (q (w 0x25b262dc86b18b6 0x3a0c36c4fd19f5a 0x3627e9c97f12fa 0x3660c8819709e2) (w 0x263a0cbc42704b5 0x26e27eac949029a 0x25f27ebc949047e 0x9643124fd98d7e)) (q (w 0x340048e9e9fb7 0x23a64748de49d3f 0x1ba43588649120d 0xc4c17f46498dce) (w 0x18063008dc68d63 0x241e445813d1271 0x1fce15887f31725 0x296a10cc02f0431))) (q (q (w 0x3f764dd89b31d42 0x224a6edc6291bb5 0x2f427efcbbf13c2 0x7643124fe18c52) (w 0x3ece44b8fb29fc7 0xeec21285771225 0x192c22982809fcb 0x59c67f42818c9a)) (q (w 0x28420280448c9b 0x1f44b5409d813a 0x112c7234fe790ae 0x1c4e08387129c8f) (w 0x3bea431c10510c5 0xc740744efb839e 0x1c761dc871c81d3 0x37425bcc59516f1)))) (q (q (q (w 0x1bf44074dd18b22 0x105e2c98416901f 0x3a3a488c3bd1221 0x16547794e8f817e) (w 0xce37c80329de7 0x3022559ce571565 0x16ec7374c098afe 0x31b60f78c6c9cdf)) (q (w 0x3a925e1c1d11785 0x59467f4ea583a2 0x18d62de86349fd3 0x299a67cc59519f1) (w 0x6ec7e04a678b2e 0x32362de8c8c9f83 0x17ea77fc58f1dfd 0x74c56841df83be))) (q (q (w 0x2b462cc8b948bf7 0x2f1a5cac5951e29 0x16644f94bc78b22 0x163e2c78fbc93e7) (w 0x240200ac1d10029 0xee471649018dfa 0x16462c88e0a9c5b 0x3082354c6a91811)) (q (w 0x395c7b04c098dea 0x32a66548fe49843 0x382e088810d03b1 0x3c564de8fdd1355) (w 0x132c27183bb027d 0x76c1b6413f958a 0x3ef601989889ec3 0x390a7eec2751ac9))))) (q (q (q (q (w 0x7cc53786e719de 0x3fae0fb83309fcb 0x20ca766cecd1175 0x2efa7f6c8570a42) (w 0x28e45bc4fef81ce 0x169460685329fe3 0x3fd65c484a11fe7 0x396e1878e5b0661)) (q (w 0x3d4e2c08f530b41 0x227c03c81bb04f9 0x3fde46088551316 0x22727fcc55b1ead) (w 0x1d027fdc8bf0372 0x3d5c2b6856f1bfe 0x3ff62978c808e83 0xf2c4c24fff8b42))) (q (q (w 0x400e2848cf72003 0x33ee2d28cfb1fe5 0x2de2802c6290065 0x3f9c4b5900788fa) (w 0x39da804c857135e 0x1fc44f5500b84fe 0xbd40ed47f18066 0x339e0018ce6a01b)) (q (w 0x403e4ba852110e9 0x10a728ce511565 0x3fbc45d4f499e92 0x25d449f88751132) (w 0x388e7118e50a023 0xf4a7fdcffb10f1 0x1545e147998f32 0x14f629e8616a027)))) (q (q (q (w 0xd5a5d5cc751755 0x405e1c090158276 0x263273ac5651ce9 0xd527dec9851f7a) (w 0x316c4585019846a 0x406e31387f098b7 0x40767708ed51169 0x218280fc1d91ced)) (q (w 0xabc1474861868e 0x408e67b8e78a043 0x3fa67f48a830f91 0x622812c1571cd5) (w 0xe547d050278d7e 0x93c7d0502986d6 0x35541b6424fa052 0xda417a81d89f43))) (q (q (w 0x4147bf502986d6 0x5940ab87d89eff 0x3c7e12b8f1ea057 0x40b612a82f506d9) (w 0x40be0ed81d906d9 0x3ea2818c57d0aa9 0x3a7d4c1e1002e 0x15f445050338416)) (q (w 0x5940b487eaa06b 0x40e661d87eaa06f 0x11b281dc3cb12d1 0x12b47c3503d80be) (w 0x40b412a8f609f0f 0x142481d89ac9ec3 0x30ac1e0502d99ee 0x120e1dd84831857))))))) (q (q (q (q (q (q (w 0xa6a81dc24306b1 0x40a281fc2c50416 0x1b847a54bff97fe 0x3492814ce571e97) (w 0xffc0984d258626 0x98c17543ff87f6 0x410e02e8700a083 0x411645e85911161)) (q (w 0x11ba823c5a91d09 0x165c4bb50498922 0x18a43ef504b917a 0x21723efc6ef1e0a) (w 0x1a4c80d4f05868e 0x132a80dc6e70dd2 0x9fc80d504d89c2 0x2d2c513851b0c9e))) (q (q (w 0x17ac3ef88c509be 0x2ab454b88bf055e 0x16a44568a59105e 0x413e82585971182) (w 0x2ce44788c0d1855 0x22ec8278be3091a 0x140cb81890b2e 0x1ae435e8b17152e)) (q (w 0x30ae6398a9514b2 0x385c52a8c9f1695 0x14615821315de 0x30ae6398a59152e) (w 0x13e627c84ff0fa1 0x1fc227fc3952035 0x1fc631487d189f2 0x289c28d84ff0c9d)))) (q (q (q (w 0x296454b84df1696 0x2a5445f82af155a 0x1fc452b44ff8b2e 0x17ac55784ff1d52) (w 0x22fc45d88c1055e 0x412c6158aad0b2e 0x296435e8c270d72 0x406a3f8cc73152a)) (q (w 0xa4c1d3801506de 0x1e143af87230522 0xd1c1a2834100f2 0x123c40b88470fee) (w 0xabc5a3859d08e6 0x2a5c37784df1e76 0x25c454a8a59184e 0x2ab435e89751166))) (q (q (w 0x563f8897918e6 0x2cc6538bed05d1 0x296c649830309aa 0x353c3ff88210cf6) (w 0x5452b8e830c52 0x25d44bc85a90bd6 0x14d418e87f115ce 0x412c615834b155a)) (q (w 0x31cc54a86bd0d72 0x123426f85a2802b 0x101c5a5472394b2 0x123439188f519b6) (w 0x309c54b801517c6 0x566398a590d7a 0xe446a183b71611 0x1ba4371831706c2))))) (q (q (q (q (w 0x1f42391ca9709be 0x3aa431485eb155e 0x165c45f88bb1182 0x2b0a3e8c6bd0d72) (w 0x25d44bc85a90bd6 0x1c8c52b87d115ce 0x2ab418e86ef1b5a 0x1af461386b92096)) (q (w 0xa7c15182a1046a 0x296400a8c2b0426 0xe447f247d198e6 0x2ce416288f50012) (w 0xa7c12587d1091a 0x309c00a82130542 0x296454b86b90d7a 0x2e7200acc2b18e6))) (q (q (w 0x109c3128c7906c2 0x31945018b170fa3 0x11b4243848114aa 0x30ac00a842717c6) (w 0x566398a9714b2 0x25823f8c21315dd 0x258a47ac8b90b32 0x21aa513c8bb0b32)) (q (w 0x16644b34ac3837e 0x16644354b47917e 0x1afc00a4bed90ba 0x146ce8a3c802b) (w 0x19046084015802a 0x1afc00a4641876a 0x30ae129836c802b 0x3196462859912d9)))) (q (q (q (w 0x329e51b85970f59 0x350e4ba85971175 0x3f964bc8597117d 0x27ec40585010e31) (w 0x3c12280c4f913d6 0x17ac3ef8a571e9a 0xabc51e8a97155a 0x2abc4568597152a)) (q (w 0x2964417859709fe 0x13fe8258fe5147a 0x5bc38cc2f51961 0x329c51e84ff0312) (w 0x204c4f544ff802a 0x2abc7548d4f09f2 0x1f7e2f585971182 0x128c2ad8b210311))) (q (q (w 0x1ffc4108d6f1926 0x25ec74185a91a9e 0x13fc52b86290fbe 0x412c51e86b9152a) (w 0x546538aad0bd6 0x40ca27fcd431fca 0x13d45778b2b0d5a 0x167452a84bf01a2)) (q (w 0x2a5c1a3885d174a 0x137c5568a59105e 0x13fc35c8597147a 0x1c8a068c015194e) (w 0x5bc17a836d1b5a 0x13d651e8a59105e 0x1ae427a80d10311 0x1402068c015194e)))))) (q (q (q (q (q (w 0x165c4608aaf1d52 0x27645f844f58bd6 0x324c23488190786 0x16a4694855b1492) (w 0x20644ea803289ff 0x10345d98ab90fda 0x25ec74185a909fe 0x34452b862909ea)) (q (w 0x2a5c377904b155a 0x350c51e86b914b2 0x34600a8ca71fca 0x109c64284df1a51) (w 0x2c1c00a8ca701a2 0x34652c8a3d0d72 0x137e00581710f89 0x410c27acd8d0ab1))) (q (q (w 0x1ae451e800b0852 0x34652c801501a2 0x192227fc5710ca5 0xc5c32781ef04fe) (w 0x14062b88baf0972 0x16a42acc59912d1 0x1fb455c8bb3155e 0x192637786290cb6)) (q (w 0x1c8e45e859912c9 0x35ba2acc5591181 0x1fb42a888270946 0x1a54324865b081a) (w 0x1c8c31486ef0bd6 0x1afc06846498ab2 0x11b455b8bd881a3 0x2aec4f5840d1026)))) (q (q (q (w 0x17ac31486ef0a36 0x2aec46989fa8f8b 0x267c4cb8e970b52 0x3a5c3148bd48fbf) (w 0x17ac3778997134e 0x9fc58d8b9c8fff 0x204e2b88c8f03de 0x323c4098c870c9d)) (q (w 0x1ae45a5882f0ae2 0x1d2a410c57114c6 0x1afc410474b82d6 0xeec22689129043) (w 0x13d40b58b8a904f 0xd1c43548d39a52 0x10b43268b8a93ab 0x323c40988270c9e))) (q (q (w 0x3442b8882111a6 0x15c42d080150d72 0x25f42ca896a9027 0x204e35f88129043) (w 0x1f0c3e386950f89 0x29143e487eb1012 0x204c64280150c9a 0x3443a586b9160e)) (q (w 0x13e440647c58b42 0x18a436a85eb0b52 0x20243e187c70d2a 0x29143e48a370fd6) (w 0x193406844f98dde 0x5ac21484f48dab 0x34400a86d509f2 0x1ae45838813190a))))) (q (q (q (q (w 0x13e635f87c50ab6 0x342377c9d512d5 0x5436a8b8b1ad2 0x62227cc6bf09f2) (w 0x6dc02f832d06da 0x108c00a90430e02 0x3446ce80d109f2 0x14b2068c6bf09f2)) (q (w 0x34627c80d10d7e 0x13e647885c319b5 0x545168dab08dd 0x19aa068c0d1091a) (w 0x34236ac5c30b8a 0x35a45c540d18d7e 0x296429680150c9a 0xff41f3401581a2))) (q (q (w 0x5635f801481a3 0x323a3e2c4c31641 0x1684406cb6908a6 0x5635e80149027) (w 0x544558599123d 0x14ac19e8bec8b33 0x166452c8aab0b3a 0x23c66258bae91a7)) (q (w 0x140618b8bef0a01 0x192425c8b81168d 0x23d4469847311e2 0x296435d8a271556) (w 0x323c2868c5e8c93 0x2e0428048d396d2 0x234c2ce88f10972 0x296447a864918ca)))) (q (q (q (w 0x2da42868b608a03 0x296447a85010b42 0x192620f8b688a03 0x266a469c3391155) (w 0x268a3ffc9930ffe 0x264c4cd89a70fbe 0x192635d851b0c92 0x5445585971241)) (q (w 0x31e435d87fe8fbf 0x146c5b485c11346 0x11cc24684810b42 0x204a280c5010b46) (w 0x14062d1850114c6 0x137a409c33d10b9 0xce43ef44df8852 0x14062808aad13b3))) (q (q (w 0x5445585931245 0x164c19c8aa68b27 0x292a280c5010b27 0x14024fdc48116d2) (w 0x165c43645018d6e 0x12045d2833d10ba 0x1f7c54b8a590b46 0x14062d08501155a)) (q (w 0x2952074c0e91ef1 0x165e24684810d52 0x14042b788f51c79 0x28f636a8b5c8fbf) (w 0x295e29489a30781 0x31e4287864908d1 0x15c451e86bb160e 0x169428087df0ade)))))))))) (q (q (q (q (q (q (q (w 0xcf42a546498d6e 0x152421685191dfa 0x18a439185770c42 0x1a542f58bf30c4e) (w 0x16cc35d8aab144e 0x2e041e08b4707f2 0x23d42ac859918ca 0x15b42b785710ab6)) (q (w 0x1404324859b08e6 0x265c2f581508ab3 0x269c4d18e971326 0x31e452481519336) (w 0x156424685b30d76 0x14042b785710ab6 0x140635b864908e6 0x164c2808aad13b2))) (q (q (w 0x15660e388328a03 0x14042c9c1130369 0x2da42608b608b33 0x19262928a631232) (w 0x6c2391cd5911c9 0x1fe42d147df9b7e 0x23d6290886a91cb 0x269e0e281c91069)) (q (w 0x14ac4ecc0151991 0x156442d4a278b4a 0x214c0e488788ab3 0x29660f2901e947b) (w 0x2a56211801514d9 0x268a513c8e5144e 0x2a9e4938a978672 0x2962513ca27002a)))) (q (q (q (w 0x9e40374a5983ba 0x3322037c09f0146 0x289e51380151456 0x544908595123d) (w 0x20fc407892c9557 0x18a430b4aad923e 0x97c0f48d3a9573 0x41c0974abb95de)) (q (w 0x2cae513859b0a02 0x2cac5a3c33d1709 0x2e0c5bd83c109e2 0x1b7c5138451002a) (w 0x1f7c28c4b7b8a5a 0x1f7e513859b0a02 0xfe43ef8107168d 0x140436f86b716f6))) (q (q (w 0x289c00a8b830a5a 0x2dee29585a0968f 0x1b7c00a833d1705 0x2d1c2968b7b170a) (w 0x1b7e09189d88a5b 0x14945b487ff14ad 0x1aec24084730a36 0x1f223ffca27091a)) (q (w 0x168252bc16502d2 0xce44de4b479a1e 0x152a5c2c92d1707 0x295427886df1656) (w 0x1ffc2d0855b02a2 0x289c296848d08e6 0x292a0a8c6bb0d6e 0x2da22a5c015154e))))) (q (q (q (q (w 0x12042a5859b14c6 0x5462968151144e 0x152e51384730f9d 0x348a0a8c1511529) (w 0x143447846df84a6 0x112421947cf8b42 0x1f7c0838cc88fff 0x140400a87f907f2)) (q (w 0x289c3e78151144e 0x1c8a1fcc6b702a2 0xfe42808d690b32 0x292451343f982a2) (w 0x16645bd89d88b33 0x355a2ccc15107f2 0x6cc0da816d0226 0x264c2d4854b121a))) (q (q (w 0x213435b8db10d76 0x268c49389971336 0x16640f981ed03e2 0x541fc848d091e) (w 0xfe60a88a270a02 0x2aaa2a5c99b0781 0xfe441083f90672 0x166619c892c87f3)) (q (w 0x1c8e2408ba51695 0xce449347cf944e 0x544ec87cf0fbf 0x2bca410c3f902a2) (w 0x208449889a30f9e 0x5461fc8151002a 0x14021fccb0d0365 0x14023e7c9d91462)))) (q (q (q (w 0x285446448219ad2 0x27642808db31042 0x14b43e78a6d0b2a 0x1f3c536452d802a) (w 0x285452c4595802a 0x1704524874b1a52 0x1654211842718f2 0x27642968481091a)) (q (w 0x16560a88a270a02 0x5da3a5c4530c3d 0x6d40d9810f06c2 0x1b9430f86210856) (w 0x292c2e085c70b8a 0x289c280859b0b0e 0x14060a8852d0b2a 0x140453189fb144d))) (q (q (w 0x2c02280c52d0b2a 0x1404490896f14a2 0x562ca80150846 0x298c52a8c9f0b41) (w 0x165429680150ae2 0x156200aca2702a2 0x7144454151934e 0x544fb442390ce)) (q (w 0x1be437989be8a03 0x1bcc37a89bc8a5b 0x7040de88348ab3 0x22c45d488bc8b2b) (w 0x5342a147cf916a 0x1ec42c4821802a 0x24360e4885c91e3 0x27c2490c01518f5)))))) (q (q (q (q (q (w 0x6f444949a7802a 0x6fc42d49d9916a 0x27de51d8d0e93e3 0x1d6e00a82010eb5) (w 0x1146228845716c9 0x1ee65ac87b90b21 0x21424fdcdf3117d 0x14b44e24a278b22)) (q (w 0x27c60de89f08a5b 0x360a528c4111765 0x17ac4074a95802a 0x2c0624d85a49557) (w 0x2cae45881c11089 0x26325a5c6fb12d5 0xb1c14f4b7b8df6 0x1276163849c9717))) (q (q (w 0x1c1a5eac63b192d 0x71c4244bd98682 0x2fce5f888ba97db 0x2092625cee106ad) (w 0x1bec4e24825802a 0x7144404c658dee 0x228a63dc9f110ba 0x15642964c85837a)) (q (w 0x223c63e88b08a5b 0x226c63e88bc990f 0x542a08c870822 0x324e044875a990f) (w 0x329e4278201107d 0x32c6179824b1675 0xda2300c1e90c01 0x36d2658c36b1962)))) (q (q (q (w 0x37e26a1c15f02b6 0x14ac2d24d4f858a 0x57c0ad81dc9adf 0x57c0ad88c89b07) (w 0x367612981d89b1b 0xa420c5c18b06cd 0x70460c4db5957e 0x26ac100892c9be7)) (q (w 0x24b464988be9d07 0x544154c939356 0x22040e388369057 0x2e9e00a8ba69d2f) (w 0x29aa703ce071179 0x3a5a77eca770c76 0x169424f8e978b2a 0x37666ec896a9ef3))) (q (q (w 0x6a20d2c0150349 0x5428241a9802a 0x69e00a81a68a0b 0x15120d5c0150355) (w 0x542a14545802a 0x150600a85408a87 0x142a284c0150a11 0x54283450b802a)) (q (w 0x151e00a85468a0f 0x118a230c01508c1 0x5422f4463802a 0x119600a846488bf) (w 0x27724fac01513e9 0x545df49dd802a 0x2a6600a8a98977f 0x20a2378c0150de1))))) (q (q (q (q (w 0x544f74829802a 0x20b600a882c93df 0x2f225e9c01517a5 0x5462c4bc9802a) (w 0x1de00a807698b3 0x1ca650c0151941 0x5457b4073802a 0x1fd600a87f495ef)) (q (w 0x307a4ffc01513fd 0x545004c1f802a 0x313e00a8c4e9403 0x1d726e9c0151ba5) (w 0x545e8475d802a 0x3b5e00a8ed697a3 0x1dca40dc0151035 0x544844773802a))) (q (q (w 0x3bc600a8ef09213 0x2cfa79fc0151e7d 0x546044b3f802a 0x3d6e00a8f5a9813) (w 0x35ea7c5c0151f15 0x545344d7b802a 0x3dd600a8f7494d3 0x2072503c015140d)) (q (w 0x545e5481d802a 0x335e00a8cd69797 0x3d626ebc0151bad 0x547f04f59802a) (w 0x1fce00a87f29fc3 0x3f7a7f2c0152005 0x548084fdf802a 0x3fbe00a8feea007)))) (q (q (q (w 0x282a808c0152059 0x545e74a0b802a 0x2f3e7cd89ee802b 0x3e6e37b89a71079) (w 0x19bc236844d18ad 0xa74039501b891a 0x1422816c07d203f 0x3a445550338f6e)) (q (w 0x281c5bc40e99dce 0x24260a18908a097 0x142a827ca650a15 0x1ddc57b50518796) (w 0x104477f89768eef 0x6944f08ee295ef 0x3b8e789884693c3 0x6a26facdf51e8d))) (q (q (w 0x3aac3124eff80f6 0x1e40d44f1384aa 0x35844ed81a69e8f 0x30842d249db8276) (w 0x414e04484629ac3 0x227a0ccc5890331 0x69a82ac9c30716 0x58c75d50578276)) (q (w 0x1400581189d77 0x13540588788a0b3 0x417610f828ea0b7 0x14400e821f1ab5) (w 0x69c14982910152 0xc2c245875f0352 0x35063238d409ab7 0x39ba82fc6291385))))))) (w 0x41747904e6f8452 0x1e146ad83a69e43 0x6c40a987c69ab7 0xd6c1ad142a)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,4722776342873476685846),(17,130868802688602808906743815),(25,13577348635934797389872),(44,111611974123661),(54,66498447057536491931697290),(55,7674764354758795935880),(57,1425454),(59,12322888955985366491143),(69,1582191371073917348503010435743750),(72,13577348635934797389871),(73,8892141388778314014750),(78,6494010602255776055430),(90,7969948301930045579400),(101,10183021592041931055122),(104,1049465170840576134),(107,7969952806079227412616),(108,56826155056903920744022156),(109,1026942225773822109),(116,963870386419859479),(125,118477903405421912725274630),(141,963870386419859607),(143,13577366650333038239821),(147,66498926681891257304948876),(159,599233709255209296722970951818),(167,122407096840672632358789126),(168,85772108693537),(185,837756402579759239),(196,14362820694),(197,8154303151577884762267),(203,71032730817082911062605962),(204,76472970706746196960116876),(210,1288047087694594070),(211,1288047087694594062),(212,1288047087694561294),(213,1288046537603203086),(214,8928940290338106556530),(230,80273610948643),(235,91819019944070),(236,94018043199622),(237,98416089710726),(238,124804368777350),(239,911232676960712175905661231149),(240,14905419600110310195234),(241,92918531571846),(242,95117554827398),(243,99515601338502),(250,194620672491619),(259,10846928735012546469894),(260,10847144912192706764806),(262,788223404620783751),(268,1035937327380496551),(269,1035927981128999046),(272,7302553858654636807934968194465862),(290,10994520702001000833034),(291,10994736874783114616842),(292,10994736881380184383498),(295,76472970648196653763477643),(301,8670987639222433071242),(302,1053937981860438154),(303,1053944578930204810),(312,1049464069583937707),(313,9298001285247925452954),(318,10551947455322220896270),(320,1135039063399415953),(356,26599578134329822517215302),(360,131953275027600),(361,11142189231282564972561),(364,11585118260682304167978),(372,11289668611578937106450),(373,282280554095039643588122443794),(374,282270278373146871828672757766),(380,1094478076094660755),(381,837769598330101906),(382,1089971177462849682),(383,1089973376486105234),(395,1139543762471190740),(420,4427461800660425834520),(429,544759813427198308464242081834),(445,125358822776989),(454,12618090910408166268998),(473,14794739153262386675778),(483,12215091228),(489,12027664488512367419398),(490,12027736546106405347334),(507,168229171781655),(508,129207784169611),(511,905332936777318548),(523,12765628834200420605963),(524,12175256455500821782538),(525,12175328513094859710474),(526,12175328519691929477130),(529,837755302798901281),(552,8892366596801457397960),(559,1504246261309063238),(560,1504246261309063182),(561,1504246261309030414),(562,1504245711217672206),(563,596758434119240261596547211430),(577,76473450457222095818039496),(578,1026937277300465809),(581,3547423),(590,1085494517279613073),(602,12470404365078758055954),(603,12470512453668838203410),(623,8929210537655454359691),(634,8929210537655118545042),(636,76171219020333936612565192),(639,8855504630003004965036),(640,3383424),(642,1540279456911474758),(643,1540279456911474710),(644,1540279456911376406),(645,1540278906820018198),(659,1026940026482163865),(662,16913399937),(667,1026941675279843481),(670,109411771653780155100643355),(672,1558296054712647754),(673,1558296054712647706),(674,1558296054712582170),(675,1558295504352788506),(677,1080980472493310064),(684,16107184253),(693,247616118703174372530829410332),(698,1139531116543705242),(699,9298240006267967611082),(701,2150183021712667094620374800023562),(708,1139536064882999453),(709,626470506366937860168507170961),(711,7018560508610361091499881717309471),(712,12765628834750780792858),(713,14429708423),(714,85771570913311),(715,9335147004664647131343),(716,131953610137712),(725,194621209395299),(726,16242262243),(727,76171292834334579537576138),(728,15705358563),(729,1859799),(730,16443482301),(746,108202698242195238399959087),(749,1085495618804785327),(750,128106460790951),(753,124807925784691),(763,2535600816102142132265419658395682),(764,7627077366491404415415201427030088),(765,2028404386284037923462673126735878),(766,13282196226605859799080),(768,9298244509318174343337),(771,131957033582792),(772,128108541313192),(773,131957033337000),(794,277331515939561726010775109666),(795,2515288693821595256373964144181282),(796,13429788193594314162220),(799,1085496717980573866),(800,1139544861915775181),(801,1139543762403811501),(804,76473229051252267898560712),(805,1135039063399416012),(806,120408805466259),(807,1080994218401956012),(808,1135037413930541228),(809,1135039063399170220),(847,2535600817311215543840439949131810),(848,111830250545370408986271794),(849,13724918087124272185396),(850,7627107077052457967525339046019156),(851,13724936103172250435636),(852,9335147007963584700620),(855,1103514965451964596),(856,1103514962096447634),(857,130307833077937),(874,16175112400),(879,8486344547104015343750),(887,13825671246),(888,3539072),(895,14351864145614343323654),(896,1035945575932575878),(897,14499438098204019736582),(898,14647012050793696149510),(899,14315123789751604543522),(900,2312442300355490579888528234397714),(901,14942159955973048975366),(902,15089733908562725388294),(903,15089887040847405711394),(904,3449143),(905,968361341193633816),(906,3514655),(907,3547451),(908,626468388938756412872705859722),(909,14499591230488700059682),(910,1135039612953878729),(911,15235178663),(912,3514641),(913,1026941125591163033),(915,2434178864865653283477311055216692),(918,3547421),(919,3383583),(922,34155069322960886986653713),(923,80273610948654),(924,129205167055014),(927,3350817),(928,125359023661201),(929,14794739135668052885538),(930,3187043),(931,3187015),(932,3186983),(933,1058470171273437386),(934,3186987),(936,14647165200672710262850),(939,38687840053155602192662542),(940,16624574905800796888285198),(941,4722830383870988599310),(942,24181431311148993462222862),(943,3547439),(944,2271877479334687806636249575604240),(946,3186995),(949,121508719665298),(950,3547447),(951,12550660235),(952,127006949105834),(953,576493741612089370),(954,1053941280395296874),(955,11621863147636018077725),(956,14020088512500852293692),(957,80273610948675),(960,13577348635934797389885),(961,129204361674891),(962,3547457),(963,3285347),(964,2028448957264014187361744988487686),(965,3285353),(966,3318087),(967,14942313105852063088706),(968,15052993570294320398402),(969,3318099),(971,80273610948709),(972,15052930516600733884422),(975,3023183),(977,4722848418062922276878),(978,3514703),(979,247613398288011824690650169360),(981,3187027),(982,711649014735487006),(985,3449175),(986,284758853980834210783664201807),(987,3514711),(988,309519165923766794971609792538),(989,2842911),(991,3514715),(992,1139543212648317130),(993,1035908187906162790),(994,990912328974688403),(995,1089951383434608754),(996,1080944184179867760),(999,579421832443497163427190292510),(1000,4949502225542595383057993164087451),(1001,3449191),(1002,3481959),(1004,702641815480746012),(1007,15369420921),(1008,3416427),(1009,3481963),(1013,80273610948728),(1015,16980336848),(1016,8633913996643820191879),(1017,4722875446807444709393),(1018,563012083009781840),(1020,125359158419656),(1021,6973576410226127716488),(1022,3449203),(1023,1053957225595887754),(1028,1053922586415644778),(1030,76473487341698646607061201),(1031,1657386792259280913),(1032,127008023109834),(1033,711652312128872478),(1034,10551929453568162258970),(1035,111227595520068409375907920),(1037,563016481593065532),(1038,576493741612023834),(1040,12765561280206010277919),(1042,70372771102752),(1043,8929291605748087439565),(1044,3408000),(1045,3440768),(1046,3473536),(1047,1089991520709894349),(1048,4722762847470307696671),(1053,1062978720112394355),(1054,104576695564619044209549341),(1072,684627416971264121),(1073,824246153117777944),(1090,122408203798455938494070850),(1091,599233709292125307270466224332),(1107,111228887066902283909210215),(1108,139104597270589),(1123,12618090908207934595091),(1124,927821796849270862),(1126,819735405792378934),(1128,837749804301860922),(1129,100066162319390),(1131,8633787858466026315806),(1133,963869287847886934),(1135,981864992377716826),(1137,316940156329556390618482655263),(1138,125359024111816),(1140,9335151511563211866289),(1142,100949254004974105169363023),(1144,9297807599670978142223),(1146,7600743172038122463310),(1148,11585118278274758623261),(1150,1135006073687965820),(1152,63140865400599605772963154063977316386),(1153,132506453770455),(1154,12282224793),(1155,8043618171433854951451),(1156,27808651491857247890653213),(1157,1085496717980852429),(1158,711652306223087633),(1159,125359158403281),(1160,1085496718383546573),(1161,8929215044004330766538),(1163,139103523438792),(1164,9335142501614775599304),(1168,68723436552224),(1179,846779546028187787),(1235,2842752),(1251,1139543212648267957),(1252,196819561537603),(1253,196819561537571),(1254,990912328638898323),(1255,13893189713),(1256,13893189833),(1257,1612398074985767010),(1258,113259899199566),(1259,11142049619144025038865),(1260,981871590655082529),(1261,316930483483928229463072055310),(1262,68722698223645),(1263,1292603465826435104),(1264,86445058993852977741291542),(1265,129206509478033),(1266,1441220604195110944),(1267,3449209),(1268,3088705),(1269,13872496542763753201752),(1270,8486484160886587252763),(1271,3506304),(1272,85772107784223),(1273,4722722284834474115089),(1274,576478346570022926),(1275,1085492869354684573),(1276,1139539913509396685),(1277,8855491084563197567006),(1278,594245071879327059109264850984),(1279,4722884455657577693222),(1280,544999334170386520),(1281,1103511116020621519),(1282,1026940026280878283),(1283,3288653839),(1284,129205167063215),(1285,4722911480553876881456),(1286,11142297321521979711530),(1287,85769960529979),(1288,1080949679992578107),(1289,8670739917045080899614),(1290,10671562887),(1291,10551947470165694996494),(1292,11142315338119512449038),(1293,1094477525801844870),(1294,13893157009),(1295,118209782210714),(1296,38687840102695747849551898),(1297,1139543212648366288),(1298,7490080713748104462364),(1299,856725234659007280464064102416),(1300,2028466291749516060052333485178886),(1301,13960290457),(1302,16175005903),(1303,1139513522008596634),(1304,14429708441),(1305,118208171557017),(1306,108202661326189092844003375),(1307,963850593868234838),(1308,3481935),(1309,16175005897),(1310,1080947483117223969),(1311,707150362641645626),(1312,3416379),(1313,2580767),(1314,1134987379708313724),(1315,6862904954082770862138),(1316,1026942225773895887),(1317,139103523504335),(1318,139103523430553),(1319,139103523545288),(1320,109412398870107956041179215),(1321,3481903),(1322,125358554357967),(1323,8855279415932480438384),(1324,9298240006262598221958),(1325,13651113095330943262770),(1326,129207784546474),(1327,14698545309),(1328,199018786103370),(1329,16980418780),(1330,2810143),(1331,26599578080272879938953242),(1332,4722830383871055749134),(1333,1139540463399272636),(1334,14362787926),(1335,1139536064883155144),(1336,3416445),(1337,819739253143093302),(1338,14315123807345938333762),(1339,16980418748),(1340,120960977199251),(1341,87421510426771),(1342,102815008759955),(1343,842260551895662682),(1344,1058448728581857446),(1345,102815008735371),(1346,1062978718233223343),(1347,120407194779795),(1348,5866762749257175728218),(1349,8154402232965622792246),(1350,3416411),(1351,515045625596097268704669745178),(1352,1134993976173994014),(1353,14362353750),(1354,68723436568618),(1355,1876023),(1356,4612231017761558331496),(1357,127005875364010),(1358,8929260079443331440723),(1359,138548934582331),(1360,1035930179346415677),(1361,1089973374874959933),(1362,76473487157030168680571050),(1363,1876150),(1364,13208413754460270542886),(1365,13577348635934461648913),(1366,111230030769542853118722102),(1367,8929278060856559296542),(1368,102816149790859),(1369,1085497268004847784),(1370,132505715417264),(1371,3481969),(1372,13356005721448724906026),(1373,70729503089366741116346506),(1374,127007553347719),(1375,927828394320977935),(1376,1053962173465280650),(1377,927825091356794911),(1378,8634062630277010899082),(1379,8486484158686758821927),(1380,2028404384168196360188290884845583),(1381,131949046661206),(1382,1135037413930401964),(1383,8633918497494601515146),(1384,4722722293080878473238),(1385,2028404384168011861222355525255174),(1386,2170465435547780508135207559380998),(1387,1134993975368638494),(1388,3416435),(1389,70730241089747271422206090),(1390,132506990542897),(1391,11142315338119445266446),(1392,8053899350),(1393,15704342583),(1394,14315123791400871985186),(1395,7651115062),(1396,37783101309053563100954672),(1397,114363102060679),(1398,13651153631026661179442),(1399,1053944579131490442),(1400,1035927981598785687),(1401,1245239),(1402,1053944579064004651),(1403,6774904233079173723743311811403790),(1404,990912328639144095),(1405,8634058129426229575815),(1406,120410416455878),(1407,1085492868750647503),(1408,14497161361),(1409,13825917006),(1410,13208332681418425950255),(1411,16242229475),(1412,9335079442422691332250),(1413,819739798200918045),(1414,129207784136843),(1415,129207314800838),(1416,1139543212648317098),(1417,139104597278781),(1418,1139544862318485724),(1419,1859767),(1420,9335079442422691348680),(1421,134706416525492),(1422,68916704763853643288092819),(1423,111834973213594453799485490),(1424,990912328639144083),(1425,139104060407989),(1426,15906234541),(1427,103915594293418),(1428,12685009069),(1429,927828394321231905),(1430,11745444009),(1431,2028466290842674116885172300431366),(1432,96218408771723),(1433,1053944579131490459),(1434,11585073225236054728730),(1435,1103514963975757970),(1436,132505044328583),(1437,1026919683100868776),(1438,96218610188433),(1439,4722848401019082522671),(1440,1085497268072218825),(1441,986391134678106271),(1442,1085495068847669424),(1443,125358822719645),(1444,9298086821201158496334),(1445,13825482830),(1446,132505916866767),(1447,1139543211574493391),(1448,1058466323049865370),(1449,8929070911221921120426),(1450,131953073455153),(1451,131951059410991),(1452,14020088508102268911676),(1453,13577366650333239574576),(1454,1026942225773961431),(1455,1026942225639637192),(1456,129207314825421),(1457,1080963428250878096),(1458,8892393619499203035336),(1459,1103507267595632840),(1460,125358889951436),(1461,851282596235452572),(1462,8892380107599735521449),(1463,125359158329551),(1464,810742502202212376),(1465,1914089222441615402),(1466,1914056233065988110),(1467,132505044336838),(1468,12322888959833724805134),(1469,14630789210),(1470,15200693639618629337136),(1471,14497259731),(1472,132506453704913),(1473,16107044919),(1474,16107618416),(1475,1769677),(1476,14362976408),(1477,132502896558225),(1478,1094477526070542490),(1479,1802441),(1480,139104060383445),(1481,111225898279992691517685777),(1482,316947410622438421332469669935),(1483,139104597278893),(1484,12617969311018801094687),(1485,1058466322915647686),(1486,139104597270716),(1487,6715263390866586460175),(1488,120410617782426),(1489,10551929440923711389721),(1490,125358889861273),(1491,576511335945879578),(1492,4722848418613416312911),(1493,284383374490713567236697926273087931102226819888513058),(1494,846779546028318867),(1495,8634067138824709456076),(1496,7505387856700126030729720984199195),(1497,13356005721448725102666),(1498,104576695600647841765384221),(1499,132505110650929),(1500,104576031414278396255133725),(1501,76171219020335037466517712),(1502,134702725243050),(1503,10551803340134145040406),(1504,114363102093451),(1505,247605539200129040543652315146),(1506,14698143901),(1507,4722776353871411855374),(1508,576478346570055702),(1509,4722722284834474082321),(1510,1441249196128043040),(1511,4722776328030002585614),(1512,576529479565672540),(1513,576493191252230170),(1514,1139543212648112304),(1515,136128068501605072126751667825461470355474),(1516,14315218391732058390562),(1517,1769553),(1518,139103523504328),(1519,1802329),(1520,13356379571894910541866),(1521,16174932170),(1522,10671570967),(1523,13355966599),(1524,1802321),(1525,1950088878576943126),(1526,981863889644036125),(1527,15906570445),(1528,13208413754460270772294),(1529,886434587192676242981432901662),(1530,1745107),(1531,129206576603341),(1532,1058471270986408136),(1533,103367400792108542938767439),(1534,1302551),(1535,6936818045462168944774),(1536,1139544312226996437),(1537,8707921672962785788108),(1538,14765719633),(1539,1058466323251216591),(1540,563012083009585200),(1541,139104530301141),(1542,1745104),(1543,132506990280809),(1544,1139544861982884040),(1545,2332724719933924086383570313297926),(1546,1053937981860438171),(1547,851278747542053002),(1548,10551893412126692425745),(1549,1053958323832209555),(1550,8006823760835212615820),(1551,576524531696156754),(1552,1085489020795486384),(1553,73148424792895005734387924),(1554,1002758937318736161087940681743),(1555,14698537165),(1556,86441553801710807428620317),(1557,842270998598467723),(1558,1302555),(1559,6715331001493094449206),(1560,9298244509318241714380),(1561,9335151511563212128465),(1562,9335151511563212128460),(1563,15089999657227509891106),(1564,16617114724944771795730637837180223498),(1565,10671595659),(1566,66498742214450520209424524),(1567,13758603409),(1568,282280554095039643588458020882),(1569,12507189738243388162054),(1570,16617195862012035674647215093927985158),(1571,145657470096019569166547312004427082432546),(1572,120960976576539),(1573,94906506713487256108621874),(1574,38689869442725882091987023),(1575,10551785325185745502233),(1576,132505111232621),(1577,309521584070549423607439925273),(1578,8486466158589753491595),(1579,4746653365566915466453483746058440),(1580,7708172398800220013494626989596701),(1581,5801279234161443803774831741747232),(1582,1139544860908806301),(1583,130306826453197),(1584,1040428282691272873),(1585,9298240006267967471818),(1586,2064513),(1587,792728652710289544),(1588,16617195862012337906097615151594356742),(1589,2028466291749552967052931537059858),(1590,1139543762806472877),(1591,76473450479738995181469900),(1592,534850549461060152197859377286),(1593,12282224775),(1594,2535581007851665260734022372622370),(1595,120960976511003),(1596,76171182131347190535807180),(1597,86871888822305),(1598,12765709898993713274909),(1599,1085492869287575764),(1600,132506453770452),(1601,103366642786331),(1602,1134992876326101023),(1603,7018293141067373108565363972071506),(1604,1062978719844114637),(1605,109412029912708484048838735),(1606,307042983687456028022492430370),(1607,1139543762471190745),(1608,1657391190909780009),(1609,4868347812306426716789043829792810),(1610,132506990485703),(1611,132506990485680),(1612,122106119917489475364913186),(1613,103375480398456633684475911),(1614,1094504467595583690),(1615,1058466323519676623),(1616,1504253408134668358),(1617,130305953980587),(1618,1139544862318485692),(1619,8486322008206566809616),(1620,76171255918323485374070989),(1621,936861436059197576),(1622,1630361895557636173),(1623,13318999609771288756258),(1624,73450656103665879947215002),(1625,1103515515208163498),(1626,14351810109017361276934),(1627,1089975025887764626),(1628,8929066404872709161106),(1629,1139543212648243401),(1630,102816082665617),(1631,1058449279075721355),(1632,13490135185),(1633,1090000317138518221),(1634,8929215044004330725581),(1635,8412701696994047139994),(1636,1491096),(1637,1040445877025063113),(1638,15089945614031377539106),(1639,13208413748962376736809),(1640,10551929453568162258958),(1641,34458075451054093767082002),(1642,7600878300365559554063),(1643,4612095878432226017311),(1644,1026942225639629000),(1645,9298244509318241714379),(1646,9335137998015148269772),(1647,118211460325577),(1648,13624402059),(1649,113812742332555),(1650,86441553801713007995387935),(1651,1338782651207984607975840436797446),(1652,1666430276136091730),(1653,13208332681419164295238),(1654,127007486197895),(1655,1139543762806735053),(1656,1067478470241165512),(1657,76473487395749536770457772),(1658,114363102470279),(1659,12618090910408166268950),(1660,86441406191725022686732313),(1661,117661704511640),(1662,1058448728716075162),(1663,100615985512595),(1664,1135007165749575709),(1665,114852675792881974466011165),(1666,11812593707),(1667,819740897712545809),(1668,208915598639157),(1669,14315123789751940145186),(1670,122407096840658888262115334),(1671,125359158263965),(1672,1026939476256555165),(1673,13429788193594314203180),(1674,14905419600110645796898),(1675,102816485294234),(1676,819754099772031030),(1677,995408229805039670),(1678,1049465718582927530),(1679,8892389104352958570671),(1680,981904030141407378),(1681,1035927981598785670),(1682,139102986346675),(1683,109413152407687),(1684,120960977551507),(1685,12550660253),(1686,542281213413427157804422217866),(1687,73753441168072177142382770),(1688,6899902026121131114550),(1689,8670987648019868237962),(1690,14765645969),(1691,1026934525031293073),(1692,9335043396029929128083),(1693,109413622153383),(1694,1914089222441812010),(1695,103366643761299),(1696,1139543210836074669),(1697,6899875013319594303622),(1698,1085481323207401670),(1699,1630433364417462314),(1700,1103514961828012178),(1701,12212194965348715659298),(1702,1139543212312354989),(1703,132502896582791),(1704,1950085030084952078),(1705,100617059377297),(1706,98416425255046),(1707,70730646787499311108415622),(1708,120410952949907),(1709,71947061667895795938931637699494535182),(1710,8929066404873044705419),(1711,96217066455174),(1712,132505983910064),(1713,118210050646163),(1714,1026919682631098536),(1715,1026941125456904346),(1716,14698143883),(1717,1666447868322136114),(1718,2089335797133173826439968242941962),(1719,14430109849),(1720,111829918476942290041921591),(1721,129206173646957),(1722,129204025663563),(1723,11031603344631304355874),(1724,1878064824006098994),(1725,576487143736950822),(1726,29922832695026112912244742),(1727,8855139785649448001595),(1728,76171182131347188388020378),(1729,1022419930287661190),(1730,120410684514451),(1731,716156463526002742),(1732,129206173147179),(1733,13577744960948678787120),(1734,7600900817820719300686),(1735,963870386017198219),(1736,117657945710678),(1737,1135039612953682121),(1738,1026940026012393672),(1739,927840490828922958),(1740,14630469687),(1741,8855274911783164182555),(1742,842269349062525062),(1743,9298140864396686942298),(1744,9335092958170114023623),(1745,14020102025498287898653),(1746,1058472370632253579),(1747,1049465171377447046),(1748,13577366650333306880080),(1749,1035947225669755014),(1750,1080994218401956011),(1751,163425616307353245215308726278),(1752,1089970077414260850),(1753,120407194804371),(1754,91281500151110780208930858),(1755,8412526042313250930856),(1756,71333560152741101678542877),(1757,846779545692659851),(1758,102816149790893),(1759,133055739748507),(1760,810742502202261534),(1761,837765749569536138),(1762,1139543762470928564),(1763,9298244509318241452204),(1764,986399381686542483),(1765,963886882651299986),(1766,102816082665626),(1767,9335137998015349260457),(1768,12322906976431257542726),(1769,827014676003959742973000204302),(1770,118208171581587),(1771,62126433886240),(1772,1135040160829710414),(1773,73148645725928042867335277),(1774,1135026967362044060),(1775,7600878270131204579382),(1776,8486321992267675230262),(1777,2028466291749516073564784185065478),(1778,9335151511563211866284),(1779,1139513522210095274),(1780,71032730812578761746538634),(1781,11208482951),(1782,1058470170803527855),(1783,1135028616763613340),(1784,138553096478876),(1785,1288072926217846801),(1786,564566551271195428713596698780),(1787,127005405601927),(1788,96768768680071),(1789,56523923687580201645129758),(1790,5829864750360551473181),(1791,125358554357905),(1792,96768768532615),(1793,8892141388779454971934),(1794,1085496717980590253),(1795,8634058098081557733406),(1796,8929278100442668883998),(1797,824252750724522122),(1798,1085492868750647441),(1799,990912328639144093),(1800,13355929156955920621615),(1801,1508732266602610702),(1802,139104060145757),(1803,129207314809039),(1804,13893189777),(1805,837753099548024890),(1806,963870386016690230),(1807,131957033410728),(1808,5608467799828595417175),(1809,76171219020333935337275560),(1810,7305734908138730094727),(1811,9298212923638247186507),(1812,76473561182725833286451372),(1813,129204428857483),(1814,16174882969),(1815,1085482419764977679),(1816,127004197142558),(1817,15637799081),(1818,1053962173465305226),(1819,6936818041062713122950),(1820,918845935957803149),(1821,125359023693978),(1822,125358755676364),(1823,972877035851686024),(1824,1139541005906608234),(1825,9335156008563756302517),(1826,14564319433),(1827,128657693171867),(1828,129207314800785),(1829,13208386729564038815782),(1830,1058471271456170138),(1831,130305752514731),(1832,76171219020333934464827560),(1833,11812593703),(1834,224308023345251),(1835,16175112368),(1836,9298194954321929101383),(1837,6973693518111499796614),(1838,72846488521905530851418279),(1839,100615985537171),(1840,70730646931632093517660294),(1841,8486466158037581258886),(1842,96768768565387),(1843,761937),(1844,1135033558256984169),(1845,100615985512601),(1846,14462490573459618586630),(1847,36271648864101102147436578),(1848,824254949747777674),(1849,66196326490280453752537226),(1850,114852565094406981922807837),(1851,9298240006267967209642),(1852,1089997561312190569),(1853,1053968764226060393),(1854,68915413334124902462079110),(1855,98967590600824),(1856,9298122849998177460310),(1857,8855473083357954695207),(1858,13355924648408021327914),(1859,1035945026109628550),(1860,8043492070650799120522),(1861,1058442681200779430),(1862,4612208486017445126173),(1863,103366643605651),(1864,13651113095330339184727),(1865,139104060399804),(1866,1026942225639727261),(1867,86871888756769),(1868,9298248983227028275317),(1869,124806650757288),(1870,8412557571359201657000),(1871,1026919682631073959),(1872,9298249016208954138736),(1873,981870489063325789),(1874,247606446115881703097323814922),(1875,819723859510845494),(1876,1135007722015465502),(1877,65893947393870761792094364),(1878,103367400738063698075312153),(1879,500184299868763656465291255862),(1880,1089995916138832007),(1881,114363102191751),(1882,990912328102273181),(1883,14020088508102268911645),(1884,132502896590993),(1885,68916852234211894783967389),(1886,1094478076094898346),(1887,53199193135121246081597470),(1888,103367622207080622914215958),(1889,8117531279314652823704),(1890,76473487395749536770457777),(1891,9298240006267967250602),(1892,2028374673607142817089751238328326),(1893,120410617364555),(1894,8486430102296889712670),(1895,4192710258614144095408718211193115768867061794),(1896,1139513522210095258),(1897,8486430115490425069607),(1898,981870484633411611),(1899,86446239585456102966550542),(1900,8486484121854260568154),(1901,963853886832238615),(1902,8633913996085943459883),(1903,8633913992795529773191),(1904,711654509138894875),(1905,7895918111459421577231),(1906,7896044219949998620695),(1907,963870386016215063),(1908,810742502202146832),(1909,1035926881885814886),(1910,1035927977906790439),(1911,1085495067438088337),(1912,28455182449),(1913,100949106358957323512569887),(1914,3367548648892260790728930442054176270729756678),(1915,11806492730052850343968),(1916,11437247068317056942099),(1917,222109200908327),(1918,1139543212648104124),(1919,10551893412126692392977),(1920,747786514375139103323181146126),(1921,1966209),(1922,86871620132894),(1923,1026942225639252121),(1924,8855373999772133367948),(1925,1035914785915191329),(1926,1103501220080320664),(1927,846763051944345693),(1928,1711436585126035516),(1929,581900130816564151434351984796),(1930,916151800327122249307646722098),(1931,12214992912),(1932,96720780832601883365728288),(1933,14765654105),(1934,747805852612901954708832616486),(1935,1058470171944280203),(1936,50180425894264476946820393908281098274),(1937,7708226811946787259666526789664816),(1938,87421711753363),(1939,1058466873409659027),(1940,117570471193471488694116358),(1941,132506923524303),(1942,132506990280849),(1943,1085496716705767594),(1944,1085496717511073962),(1945,14497210513),(1946,1026939476323311761),(1947,125358822367377),(1948,125354862911633),(1949,117653515804703),(1950,1135039057962598461),(1951,63145347830456800377835441619514777626),(1952,8855419025868774957083),(1953,117570471175457090184601610),(1954,1026940026079535257),(1955,10551749296938616537105),(1956,8892123369431062618246),(1957,76473450448211049077776560),(1958,1139543761934311577),(1959,1026941675816779983),(1960,921139219441970303187357696050),(1961,117110606110860),(1962,132507057750193),(1963,125359090770065),(1964,4722884429816101527578),(1965,563012079788089376),(1966,891425031574052344718489354278),(1967,1067478470845169864),(1968,71031291808897980798419078),(1969,132506453409937),(1970,10603651102),(1971,12215107614),(1972,6288294709540321106910483858055195),(1973,16616688732437931716369072554770653190),(1974,4125806661722910743014263376384913609589063714),(1975,122406174417886809864421391),(1976,11142099159290017587238),(1977,1139543212648169648),(1978,255041945181199821217651351566),(1979,16175038609),(1980,1085486268056567841),(1981,132506722099376),(1982,1139543212178473113),(1983,6752197464743073595422),(1984,71032804635591001771688075),(1985,129206173704365),(1986,6368958896100940945218756199923752),(1987,111829881547431942942285874),(1988,100617126535337),(1989,4722884455657577725994),(1990,13429788193594314154028),(1991,114363102445643),(1992,33067857343278268256500813882572209388418291269666),(1993,1010267275345448851108805279782),(1994,1693423836756484184),(1995,8043744286519219970071),(1996,136128068440738034159215693611858126782470),(1997,4612167953620597465117),(1998,12027736552154121953286),(1999,981871590655615111),(2000,6899847980176555196550),(2001,6863008500583537827867),(2002,8117490716677812420753),(2003,13208332681419566997542),(2004,16616688715104353277841031299877453839),(2005,6973711525362110013470),(2006,8855491110951476633678),(2007,64684505060910222651138134),(2008,100067639132328),(2009,810742502202245148),(2010,1139540462795194525),(2011,1080962878159519856),(2012,111829881506892948957519927),(2013,9298244509318241558704),(2014,111230030877649032968880176),(2015,108203104088588605979025455),(2016,34156102417216046910119953),(2017,8855491099955487432747),(2018,8855364976073895190575),(2019,981883686357368922),(2020,684613119896707095),(2021,8855473044873370263623),(2022,981886981401468955),(2023,954862089062776981),(2024,9298240005716868702286),(2025,940910601112712702931940065340),(2026,9298140900131283918875),(2027,9298212957725321977899),(2028,12281905238),(2029,1058470170803527819),(2030,1067478468093370536),(2031,86446239585456102966550550),(2032,4722929496602325114972),(2033,8670987639219748421766),(2034,846820508149126327687409426454),(2035,927820696128970767),(2036,72542449083407470905311344),(2037,100617260548135),(2038,684626314170916880),(2039,86441406101644783734988825),(2040,15680196381248863199246),(2041,117661704454296),(2042,8855401038963962740880),(2043,708174850526816272957429399599),(2044,125354594410589),(2045,8855148809893817745441),(2046,1085492869287583897),(2047,132506453770393),(2048,8486484108109022879815),(2049,5801338663746843266007961497813024),(2050,111225787635561995961163824),(2051,100949475365900790123339790),(2052,827013467077969007503118884911),(2053,76171182140359338062487722),(2054,842273747645841542),(2055,8486466127797655748697),(2056,846824135369716858559388114966),(2057,247610677356250354299502420008),(2058,11584825526706189361181),(2059,11585118260681968443421),(2060,1414224295265525810),(2061,596757829582484924594896044208),(2062,981871590654828571),(2063,11812552750),(2064,1360149213027319846),(2065,6937183316945289473972841579470870),(2066,842273746303819929),(2067,12483747926),(2068,9335137990317962666160),(2069,6899798441129537486876),(2070,792726998207307791),(2071,842257802512646278),(2072,1139531116342124698),(2073,1932092624492609558),(2074,1139532216457429020),(2075,842260551895662712),(2076,716158662213681272),(2077,11585037196439035527179),(2078,114363102224523),(2079,1085468127255675049),(2080,2312442299146564760276648040136722),(2081,8486466158036507517062),(2082,856725236946700783730016108570),(2083,109412029908202684592807978),(2084,132505044304017),(2085,100949106358957873603944487),(2086,1089990421198299282),(2087,1292580927314640918),(2088,12618036865013211848726),(2089,12322785372643577421855),(2090,1135040157474242621),(2091,10551803340134145040398),(2092,963857191877664907),(2093,16617236416925606785221221818539524102),(2095,9298248946939184652395)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f40818c3b0f8d 0x40c07e87c6a0bb 0x418e24586f0a0c3 0x2c0442a50658356) (w 0x293c44f8531038e 0x2402833c99f0b0e 0x1bdc1bb85011032 0x39ac19c892ea0d3)) (q (w 0x2674834894502ae 0x270c2ad88f312ae 0x419c1f581c11182 0x227c6878e2d1376) (w 0x21544e0899f038e 0x6b682e81aca0d7 0x140440c8d731a05 0x262c3dc8945136a))) (q (q (w 0x338409b805b02d2 0x1bdc2ad81b31ad2 0x270c0d6889f0716 0x41840da41ada0ce) (w 0x307479941ad835a 0x6cc0da906100ae 0x41ac0d68969091e 0x6f479c889e835b)) (q (w 0x41ac4cf81ad1182 0x24bc35e8b64835b 0x2e9422b8e2d0672 0x26ec24f85a51382) (w 0x6b6835899f035a 0x3d5a60eca711051 0x49a6b9c1ad133e 0x227c0e088c108aa)))) (q (q (q (w 0x2e946b98855038e 0x168c0d685a1133e 0x28543e34127835a 0x227c093815302aa) (w 0x21540e088c1038e 0x8d440e41279ae6 0x2df62808b7c835b 0x35ce43d83471381)) (q (w 0xcdc4974127824e 0x419e11f8bd2a0bb 0x41ae28c86bb07cd 0x3bda836c36f1049) (w 0xfec5cd506f8716 0xac44eb44018802 0x41c6109873893af 0x181680d86051ef5))) (q (q (w 0x41ce0b780c11589 0x94c83ac3290541 0x41e612a8d22a0ef 0x29aa83dc4ad174d) (w 0x117a83ec63b17aa 0x12b42a3507f88e6 0x420e2d489b6a103 0x39f2842c44b0861)) (q (w 0x1682006c00d0012 0x1bec4e04e7d8ff2 0x40f421a846ca10f 0x422e37e854aa113) (w 0x97c731c0051cc5 0x398e731825c84bf 0x31926d0cda108dd 0x120484583bf1496))))) (q (q (q (q (w 0x1b52240c5a5090e 0xa745aa508b891a 0x1034840508d8546 0x12065168480a11f) (w 0x39fa848c6fb136d 0x391424050938df6 0x425615080728903 0x422c240891718c9)) (q (w 0x3032240cf03091a 0x2c8c8494917891a 0x4266014846ea12f 0x422c5278e451475) (w 0x1efc2c84e458b46 0x42763f28638a137 0x26ba84fc4811695 0x2e4464050a18df6))) (q (q (w 0x428e72b859b18ca 0xb142cd909718c9 0x332284bd0a30582 0x2c03650a38d7a) (w 0xbee17d80c3073a 0x1714851cba52145 0xa72852c493212e 0x349435c82fb06ba)) (q (w 0x191c24f86910dce 0x138427684eb0cce 0x124c2e2859b1902 0x425c31d90a50b62) (w 0x1ed454950a798ca 0x429485090a7210e 0x2da42708baf16f6 0x18ec84f90911902)))) (q (q (q (w 0x319484b85c50c4e 0x124c2cd851b0902 0xab47098460a12f 0x7dc37d88571fce) (w 0x198c3da90a10bce 0x1cc24f84810c4e 0x12b416483c3212e 0x427c20884731526)) (q (w 0x124c6328cdd2122 0x2ebc5bd8c8f0a36 0xefc2928cdd0b5a 0x124c2cd848118ca) (w 0x298c63242c9a10e 0x2e0427082c88cc7 0x34ba164c59b0cc6 0x3a237dc691162e))) (q (q (w 0x1ecc28480df0362 0xf2c476835f0f42 0x1ad435c90a105f6 0x3194692909f0a36) (w 0x1b9c3238b7b0df6 0x302c5499091175e 0x337427584e109da 0xb246408b69174a)) (q (w 0x166c249849f0cc6 0xb262408c6508e6 0x9a41ac42fb981a 0x15c444344ed84de) (w 0x323c2ad85408cc7 0x12b43d88627151a 0x2dec2088bfb0f6a 0x2da48508a930cc6)))))) (q (q (q (q (q (w 0x12045a5851b18ca 0x7c48494481a122 0x33ba37dc1f303da 0x428c24047a18b06) (w 0x319437d87a119ba 0x168a17dd08705f6 0x1ae466442c98592 0x1bec1648a4f0a62)) (q (w 0x24b2164cc6505f6 0x37fc2d142fb8d7a 0x1ec60df8cf88903 0x1682164c2c91e05) (w 0x2c045ee47b58b0e 0x2c0639c80729527 0x2f725a5c3371259 0x1bee37d8b7b9476))) (q (q (w 0x167436e8b41149d 0xb2437d8f029683 0x4f445042c998ca 0x2f7625689768df7) (w 0x11825fdc4ad15c1 0x93a605c59d08e6 0x1e40d3424f82d2 0x24fc534891a98cb)) (q (w 0x12b42a14d2f9e02 0x3c0616489f49c27 0x142a525c6d51495 0x391c0644f03895a) (w 0xb2428050878a92 0x3f7c4f08938a123 0x292e2468a4a93c3 0x3f7e30f84491805)))) (q (q (q (w 0x1fb26dec2c11b79 0x1742849c6610a02 0x39c28350978792 0xaec32f509f8a42) (w 0x428e1648bd2a143 0x2a34852c2c91051 0x42a656c90a4a14f 0x27ba855c5a90d02)) (q (w 0x6fc5d150ad8592 0x42c63db850aa15f 0x307a859cc1d0dad 0x1edc85650b58592) (w 0x42e607a8bc8a16f 0x1f3a85dc1bd111d 0x20a42568ad9163e 0x1f3e16488b31182))) (q (q (w 0x1c542c88bdd1fed 0x20a44f78ba7151a 0x2bdc2304b1f8592 0x2f766bc882895ef) (w 0x15742a384171f31 0xf341e28a8d0ac2 0x104447188291752 0x16fc2dc8c1e878b)) (q (w 0x7440ea8618882f 0x105c1d483c49af3 0x1f846bc84ad11c6 0x6aa1e2c4111052) (w 0x117428544178112 0x3ac2471c5470356 0x2c1a758c73905e6 0xb244124f998bc2))))) (q (q (q (q (w 0x42f651c882c9fef 0x69a85fc4910cdd 0x28a860c8b31dc6 0x35847bb50c3806a) (w 0x3cec45950c5893e 0x28543b78a369e77 0x6240de88b314fa 0x20b2863c1c510da)) (q (w 0x16147d24b7396e6 0x43260d98f3a9f4b 0x62486481571e75 0x3ffa79dd0c71122) (w 0x4aa863ce2d1a1e 0x42b201cc0390212 0x432e0d290c98e2a 0x64a7d7c3931f5d))) (q (q (w 0x7bc16750cd819a 0x1f8c41650cf83d6 0x18a437a90b2a1a3 0x434e13d8a08a167) (w 0xbf2534c2c914d1 0x330452750d5818e 0x85c15050d79eae 0x436e3138780a1b3)) (q (w 0x1b9286ec36f1fed 0xa7a5dec391177a 0xc7c7ae50df841e 0x2dce2088b72863f) (w 0x2ad61e08ab518fd 0x30561b48c1506cd 0x1bc2870d063034d 0x2a4446150e38592)))) (q (q (q (w 0xe4c1c78db69523 0x12b42088546a1cb 0x248c48f892b21cf 0x2302875c92f21d3) (w 0x22c445a88bd21ce 0x2e643638d70a1db 0x12b43de87fd0f66 0x43be60e86da8f7b)) (q (w 0x315e236844b18ad 0x2b4a878c43b0831 0xd6402680170476 0x27bc38a8bc9034e) (w 0x246a569c8291482 0xdbc11a8361103a 0x42f447650f3826e 0x11e423a8790a1eb))) (q (q (w 0x43e62a681b2a1ef 0x2bc287dcb691699 0x2bc61298d5d0d6a 0x179a87ecd310365) (w 0x387a87fc6b50b5a 0x44062f386691c66 0x1efc4998e150a89 0x207487989ef06ee)) (q (w 0x246c1648235026e 0x248c56082550c36 0xac15081b3000a 0x38560168471081a) (w 0x11c470a816d1ce5 0x6cc002802b005a 0x1dc46914e15836a 0x1dc402f8aba8ee3))))))) (q (q (q (q (q (q (w 0x6ca739c46f08da 0x43f43b88abb00b6 0x43e453c4abb9c2a 0x112467188cd086a) (w 0x43f47398abb08e2 0x2f40da4a799c2a 0x2334671c1b31577 0x38543b884710856)) (q (w 0x2aec4664e7394f2 0x385453c8e7304ae 0xdd440e4a798366 0x269c8754e158286) (w 0x1aec2f08a6d1a66 0xa84596821b0d6a 0xdd40a181ad14f2 0x248c164800b1236))) (q (q (w 0x6b453e8cc8835b 0x6b40b381b2835b 0x207411a8d22835b 0x23346b489230286) (w 0x246c1ba82c9035a 0x2c2c58690ea934f 0x5ac4f788250f7e 0xa8415185e1026e)) (q (w 0x29b40d9805b1cca 0xdd44d386b50d76 0x6b44668a790592 0x2bc454149a79236) (w 0x23344d38d311507 0xdd451041ad835a 0x269e09b88891236 0x189c4f78db92135)))) (q (q (q (w 0xd84495892316e6 0x7144d3873902da 0x4dc53c891f0592 0xa8c08188650366) (w 0xac15082351c02 0x20920d6c889035a 0x6d24d3c2c90576 0xdd47fb41ad835a)) (q (w 0x27ba578c1c71443 0x24826dcc3cb2066 0x38746dc4e738576 0x29b435a89290592) (w 0x40ce76089309c3b 0x40ca84dc2c91055 0x29b470e892f216e 0x6d443280df0226))) (q (q (w 0x30bc0ac8a151246 0x6b453c891f0366 0xfc04b8198835b 0x6661bb90ee812f) (w 0x1fe253cc69517a1 0xadc5ec4c2f8932 0x19225ecc3a70566 0x23a414e46498a52)) (q (w 0x16a43fe867d0d26 0x189416489b31056 0xb5c4dd8b0700ba 0x34fc1b38ebd0f92) (w 0x84c5ff82151356 0x12b42d48c1e91d3 0x5bc4bc89bb1312 0x1afc35c86930592))))) (q (q (q (q (w 0x94c4d98de50f92 0x26ac47482550496 0x23a61098bff042a 0x38761c883951f6d) (w 0x307a474c20b11d2 0x1f242d480c90946 0xdb467e82531366 0x140c60f4ebd9356)) (q (w 0x26cc2d489ff1792 0x3af409b83611cee 0x3a847f488bf037a 0x2c5c4bc89bd1376) (w 0x1afc44e82c90d72 0x3a747db838f062a 0x84c10581f71336 0x2ca410a89ab11d2))) (q (q (w 0x3af6195836c842b 0x3fa610a821317fd 0x40ce0ad815f0f91 0x854125832b06cd) (w 0x43ce02d8366a1d7 0x25e4296907b1375 0x26242b286bf0d72 0x3a7487987c902de)) (q (w 0x26fc105899b21d6 0x227409b821511d2 0x8561098fe92066 0x33cc296c7fd1e29) (w 0x2a0414d835d1056 0x14b441548e985ae 0x2a0639c852d9d8a 0x23a4540835d0541)))) (q (q (q (w 0x14b2474c2d703d2 0xa6c13b827b0c42 0x2c1c4748fb70496 0xb5c10a86b90d7a) (w 0x85419882c905de 0x1f2452b8c2a842b 0x14b610a810d0222 0x2f22474c6bf12f1)) (q (w 0x227445f82c9037a 0x4dc15082132066 0x85406f852d06da 0x2272296c21520ea) (w 0x6f443c88531e72 0xa8c41281bf0382 0x22fc4cd832f053e 0x94c70582c906de))) (q (q (w 0x21e252bc2150a5a 0x1f240848a81868e 0x26f41968369017a 0x14b452b821504a6) (w 0x14b6854867c842b 0x22d252bd0d10c31 0x30ae1c685091f2e 0x34d278ac339128d)) (q (w 0x3fa6799853119b2 0x2282819c6b91155 0x3fa470c5075837a 0x26240a689429fd3) (w 0x43ae2238634a1a3 0x1a141b485b50aa9 0x1b8432845b58d0e 0x2fac37846e184fe)))))) (q (q (q (q (q (w 0x43ce1648a5697d7 0x2cfa87cc3772165 0x191c5594b3f8592 0xb8c5e9464783d2) (w 0xf761ee85e69567 0x27ba5e9ca43202d 0xb1463050fd8dea 0x440e1a3885698c3)) (q (w 0x12da882c2c91af5 0x441e284850b09a6 0x66436b84dd0d45 0x1a8e280881906ee) (w 0x69a50bd063142d 0xccc19a83731ed6 0x27d4412848b01e2 0x2702831c2c90de2))) (q (q (w 0xdc438351098672 0x442e0d18f4306ae 0x442c5e48f2915c9 0xb2437887170bf6) (w 0x10ac12b862495cb 0x2040438ae4a217 0xe9c8318373066a 0x2b9616485010efa)) (q (w 0x2bfc5378a031629 0x109c7c044898912 0x32ae2248caa9f03 0x4c2831c0331381) (w 0x8c4511510d8076 0xaec6c5510f9ee6 0x44462c385a29b17 0x95414e822b0e71)))) (q (q (q (w 0x4bc2048b5ea227 0xa8c6e74b5f8256 0x14bc2988918a22b 0x36ee12c8dba9233) (w 0x3d1a88bc08908c9 0x42fc6014f478382 0x125e31d8f73092e 0x277e15d89df1831)) (q (w 0x2cea610c90f1841 0x2d5c6da50bf8582 0x22fc5c988369b6b 0x258c7c3895aa233) (w 0x446e4ae896912ca 0x2b426dcc2c91b71 0xabc5ad4ad18592 0x23144fd865c96b7))) (q (q (w 0xf2c781511d917e 0x113e2278e38a23f 0x296e4c58a5b130d 0x296a71cc2ad13b9) (w 0x209233fc67f095a 0xb2451e8a5b96aa 0x133627284cca243 0x22ea79ecf3d074d)) (q (w 0x30745ac51238112 0x22ec557852c983b 0x954310452d9182 0x44964f3882a955f) (w 0x2312893c4e70995 0x44a64a488a320ae 0x126c24789610781 0x44b623e8462a257))))) (q (q (q (q (w 0x196a737c3f51cdd 0x2fe2897c3ed07e2 0x2b025fcca5519ea 0xfec2ce5131805e) (w 0x44d66d585a4a267 0x39c46d282571535 0x1afc1f45137822a 0x44ee0029042a273)) (q (w 0x2a6e02d8a9b2085 0x11ba6dbcf891b6d 0x2efa7c4c4710892 0x4dc0c94bd397a6) (w 0x86610c846ea087 0x3fb603c8fed1dc5 0x1b9a722c48d1c89 0x1412786c6bf1e1a))) (q (q (w 0x205c461513d8946 0x2b0e56188b0902f 0x2a9289fcc091189 0x2db45a24aa583de) (w 0x15c45b48c7e96db 0x36b4552864ea283 0x2bf61f08afca287 0x6da89ec3cb2279)) (q (w 0x203461151458222 0x13ae2d087ef09d6 0x3f72406ce8f036d 0xabc7e14c238b8a) (w 0x24461dd89109fbb 0x40aa7bfc1091efd 0x94431f502b82d2 0x44ae24a912a8c7f)))) (q (q (q (w 0x3fba354c3bb0d51 0x15e467741b98372 0x33be37e8ef68af3 0x209a320c3bd0c81) (w 0x1bf4837482788ae 0x3bde00590728dfb 0x2aba38cc00b0e31 0x395c6104fefa1a6)) (q (w 0x2eee36a8bba9843 0x29aa837c6d516c9 0x27e46544a6b94ee 0x11461da845094ef) (w 0x276a2bdc1d10af5 0x3cec86049db837a 0x3fb60cd8fec9953 0x3f82325d1430c95))) (q (q (w 0x1be45054fe18dea 0x41ae083906a9417 0x30aa82dc3ad20b5 0xb1486f4c2b89ee) (w 0x3cf61648f3ca0e7 0xe9a5a0c5c71681 0x1cbc3be90c18592 0xef422850d38352)) (q (w 0x1bce3798a7888a3 0x2a6a0ccc6f70331 0x22403946f7800a 0x2a6e13f8acc94f3) (w 0x6da2dac5b50d21 0xe4474d4acd8206 0x33c423650df872a 0x12e48a04cf193a2)))))))) (q (q (q (q (q (q (q (w 0x41fe206907ea283 0x124c2708cdd175d 0x450e3f78a631902 0x1e3a8a3ca071551) (w 0x25ba2afc5630abe 0x158e57b84632002 0x2bde774807b1b81 0x22fc45d8ecd1551)) (q (w 0x230a800c8b31186 0x3c3a8a4c8b50d42 0x3c3e2a38541026e 0x21244c490071309) (w 0x146c284514b92de 0x23c647888c4a29b 0x401a8a7c07d10a5 0x3fc44165007a17a))) (q (q (w 0x10be224842e9fe3 0x2f7456c867f1539 0x2a766928b3a8cff 0x150e2a187bb034d) (w 0x19aa3ddc6531805 0x18f47ef866f04e2 0xd1c4a3427194ba 0x53449a463d90ce)) (q (w 0xa728a8c8b112ba 0x241c0d35153849a 0x4f444449079dae 0x389e713898e9daf) (w 0xbb28aac19f08c1 0x456619391578606 0x20728adcf151235 0x9c4637515d9dc2)))) (q (q (q (w 0x22fc15d883684e3 0x22fc0448966a2bf 0x222c1c58948a2c3 0xce44e24a9f953e) (w 0x42fe16290bea2c7 0x18928b2c3cb0a09 0x3cca611c61f1846 0x37c42478e191b2a)) (q (w 0x40f6246903c9b2b 0x459e83785290b39 0x431a8b4c2c91565 0x393c336516b8daa) (w 0x44028b6ca09053a 0x188230ec61d052e 0x199c30e82a10bc2 0x11bc2ed847122da))) (q (q (w 0x3f2e7e58966a203 0x45b649480f51175 0x45b201dc03b0265 0x141c2828b991bbe) (w 0x24a401989309bbf 0x377c766516f925a 0x98c2bd4ddf8a0a 0xd5c1aa805122e3)) (q (w 0x21741a388c2a2e7 0xafc1618dc0a2eb 0x45e61cb8c7aa2ef 0x3f3a8bdc1631c75) (w 0x3f3e0ca836909e6 0x31747e7815b1bf5 0x45dc8bc8c7b0b0e 0x3f3c45c90d69f9f))))) (q (q (q (q (w 0x45f627881349f9f 0x3d5c2ad881b1185 0x45fe46288b91182 0xbe474780b70255) (w 0x3ce4440838b22fe 0x37ec01e88c51172 0x3ce41cf4dfba2ee 0x3f3c0f488b91bf6)) (q (w 0x3f3e223856a9bf7 0x27ea8bfccbd1b81 0x1b6c3138f2d150a 0x1fe4842882914e2) (w 0x22e47ab8cc10ab6 0x3fa4462836f1562 0x2828c0c2c91172 0xe448c05183889e))) (q (q (w 0x460a8bfd17522fe 0x32f62478e19197a 0x113c03580630865 0x1fe429785a080c7) (w 0x28424d8dff085e 0x282465e88b900c6 0x22e424d8e7c80c7 0x10be2b28c1c80d7)) (q (w 0x23141c5806b116a 0x127c29788bf21ae 0x22f416488b91bfe 0x189c877444f9412) (w 0x159460e88bf1e5a 0x282445a88bd0716 0x32f486b88c4997b 0x1eb265ec2c91172)))) (q (q (q (w 0x430c65e8dc91562 0x22048bf8063089e 0x7ac6fd4063a2ea 0x3304472444fa2ea) (w 0x1aa65ec8b911cb 0x22d465e8dff0a5e 0xb2445c88bd085e 0x1ae462838b117e)) (q (w 0x20a456c8ad70cf9 0x169c16b82f31182 0x1ac5098e7706ce 0x435c164834b050a) (w 0x22e48bb82bf058e 0xdbc6fe8c1c80d7 0xe4446282c906c2 0x307645c8ff8885f))) (q (q (w 0x1ee423988e51169 0xdb409b8c1d15d2 0x22c445f82a3085e 0xc3c1b788b91fd2) (w 0x45dc1c888c5117a 0x2c5c7b3442f858e 0xe442178a131cee 0xb1c15f917700d6)) (q (w 0xd2c142888100c6 0x3b1a031c44f22ea 0x45dc1b387ad1d62 0x282465f8d3f058e) (w 0x1ae1a582851426 0x3862217c2ef1ecd 0x1f844588617081a 0x22f4164882916e6)))))) (q (q (q (q (q (w 0x3eac03588c513f6 0x58c45a8063089e 0x10bc1b38369046a 0x1ee6031844f1f56) (w 0xb1c6a1849f2185 0xbc475f8b5e95d3 0x6441b4819500d2 0x34c3dc82c715d2)) (q (w 0x3eac49b91751172 0xa020c8c44f00c6 0x92c03382831b7a 0x1ac0c891771b82) (w 0x1ae031844f1f56 0x64609581091ecd 0x34c49b815b0f5a 0x10bc76842819f56))) (q (q (w 0x3eac45c80970502 0xd40c8409781a6 0x34c1898ed11a86 0x64650481ef1bca) (w 0x1624610803f1c7d 0x383486142819172 0x317469c86ad0f5a 0x34c04b81910502)) (q (w 0x25e7d589371172 0x2eb43d6803518cd 0x24dc04b91771b82 0x113c0318fab00d6) (w 0x2e3c5b34063a2ea 0x3cd2035c5870f6a 0x25e61f8e3d16d2 0x206a069d0b719ed)))) (q (q (q (w 0x206475b41918716 0x22042ad88bd0a02 0x231445f86f51a1e 0x230a140c8b9149e) (w 0x2314460855b0322 0x343c44086b5149e 0x156c0c842839172 0x230c6878881118a)) (q (w 0x2304189c8b9149e 0x45746c48d02885f 0x1cc68f88ad0702 0x20dc45e807d081a) (w 0x127c87a8b7908be 0x368a227c88108e6 0x113c4408b650c4e 0x20644168a391d9a))) (q (q (w 0x22c435b88b30a02 0xa0c45d842f1522 0x1fe445a8a4f118a 0x113e2ad88b91a1e) (w 0x12346068f5f20dd 0x113e14188b9089e 0xa822c4c6b7085d 0x284c67e8a1b1d66)) (q (w 0x230a3dcc8ad00e6 0x140c8ac4a139552 0x1ee41008a1307a2 0x3b840a086b91156) (w 0x10342a08545026e 0x156c457846d18aa 0x343c44087f9116a 0x22ec87e87bf0cea))))) (q (q (q (q (w 0x1f54378876d0506 0x231445f86f5105a 0x10bc22788b9149e 0x284a0a0c5891166) (w 0xa0c45d90330402 0x22fc37a882d0faa 0x113c45c8a4f118a 0x1542fd47b9885e)) (q (w 0x312c68184ed0a8a 0x22b41c08ee122ba 0x7dc0fe82050e72 0x1cc35c88ab1426) (w 0x22cc0a08ecd0f72 0x156c45b88af0b12 0x343c44087f9116a 0xa0c45d90fd0f7e))) (q (q (w 0x1bc438b85011032 0x22fc37a882d0faa 0x113c45c8a4f118a 0x5062278281085e) (w 0x14043f6915f0cc1 0x40020fec8bf0dea 0x7f479988b12096 0x1f5487e87a51166)) (q (w 0x230c2f58661105a 0x1bd428087ed1176 0x11cc48786b7117e 0xa0c217844f0282) (w 0x50645c8a4f118a 0x7f641b880f117d 0x174420685a70aed 0x81651c87d508be)))) (q (q (q (w 0x12b41c681250a15 0x22e40de8896824b 0x1f41588f748503 0x20fc7e0892a8507) (w 0x2b02217c92d1112 0x2b8c4954577800a 0x1ee61648ba88b13 0x41ea509d0a70a81)) (q (w 0xb244164a918592 0x11825b3c7d515d3 0x16a45f84c558822 0x36a265ec3cb18cf) (w 0xb244f94cbf8c52 0x7c436a82d493e7 0x3b8444546d583da 0x225c5274d03827a))) (q (q (w 0x5040de8d1f8b0e 0x3b5468189389a73 0x2996532909e9a07 0x20fa6c4c375111d) (w 0x3d438a891f1832 0x20726d1cbc913de 0x7d460f4da9847e 0x37ee85e85629b93)) (q (w 0x20fa4efc1c113bd 0x7044244dfd8382 0x3ac67d189229c7f 0x3ace4dd880f10a9) (w 0x11cc229865b0a95 0x3b34781454b8c4e 0x373a75fc8b51182 0x7046ad4ec7858a))))))) (q (q (q (q (q (q (w 0x25541648b5710a6 0x2f3a4aac8ef1332 0x262444e8089037a 0x21ba76ac2c9117e) (w 0x2e12781c98d068e 0x280444c4f3599de 0x22ea7afc89d1142 0x6f446188bf13d6)) (q (w 0x3dd641589e71ebe 0x22fc4618ecd17e5 0x22fc0de889c97e7 0x324e1648c929f47) (w 0x16827e0c47d2141 0x2c6e0f78b971636 0x26244d98f871355 0x197a5cbc9791376))) (q (q (w 0x273c32f4ff9855e 0x2adc5cb8e19211a 0x1afc415882d0ffa 0xd9c16b8e470592) (w 0x189c13a839506d6 0x371458d85710d7a 0x40ce321839503de 0x412e1ca81ef1b89)) (q (w 0x6d2846d1031065 0xd9c69f8175065a 0x9f444d50a186d6 0x164486b808913e2) (w 0x42945468b1f0f9e 0x3ef416489ef0e2a 0x1cc55b8ed5055e 0xb2435f8b25105a)))) (q (q (q (w 0x4dc1b382d70ab6 0x9d4850824f06d6 0x190c819904b0c4e 0xe5458d85870ae2) (w 0x2612127c1e903e2 0x26344c3896f197a 0x41ec35f895a8f9f 0x4dc127895d12d2)) (q (w 0xb24825827506d6 0x2c6c2b8855b072a 0x320c5ee424fa066 0x93a58dc4ad20f6) (w 0x1ae41ca8c6d0d7a 0x9e404f82d0849f 0x2c7e11a8d7a84f3 0x2c96461852110b9))) (q (q (w 0x215a488c91116d1 0x7140e3887d21ae 0xc1c6204c839346 0x60c1d38267014e) (w 0x29e3968785030a 0x1c1a0c1c34710b5 0xccc19a8d0b1ee2 0x8f4041875a860f)) (q (w 0x1cb60778ef88107 0x310621d84450c25 0x3b56114821f0ba5 0x21340df8ba51065) (w 0x16a449f4ef9906e 0x37844954f719282 0x348c01785769bc3 0x8fc50645778542))))) (q (q (q (q (w 0xa6e14d8072a067 0x100664f84010781 0x168a64fc5b30c49 0x2f040db504b9a1e) (w 0x42863ee85fca0f7 0xb32861c2c92179 0x922877cf73221e 0x322463751038eaa)) (q (w 0xf3c3c44c6f8c76 0x12cc2548e8500a2 0x16442328c4107da 0x104462a8ba90b52) (w 0x1efc41687e31472 0x70445f4c4193de 0x37f44554c8990a6 0x20cc42690c69bfb))) (q (q (w 0x45de0df81c122b3 0x20828bfc1c11e2d 0xa7a3dec4ad0f7a 0x123c60651819cba) (w 0x274e2f489d2a307 0xcc48c2c48d15d5 0x92c0f582ef05aa 0x461e109829f0542)) (q (w 0x11c41b1802d0661 0x84c15086b909ea 0x462e31489b0a313 0x3b3a8c6c6171f16) (w 0x26e40198ddb0682 0x254c47589b71352 0x3b141e084d1231a 0xcc4018835d07b6)))) (q (q (q (w 0x1af415182350592 0x26bc1a388749bb7 0x198473d8f8b231b 0x376c0848aeb08e6) (w 0x20b43f6880b0fc6 0xb1411782150a02 0xb248c3800d043a 0xa8c150824b046a)) (q (w 0x1ae483886bd053e 0x417c10a4ddb8426 0xcc417790bf1d8a 0x1f8c43d86170212) (w 0x2094416834706de 0x376c09389b51382 0xb248c4840d083e 0xa7c15182a1046a))) (q (q (w 0x376e35c90710426 0x39ee7c5840d2311 0xb244cf8993132e 0x1af410982a1046a) (w 0x25ea82fc6b920e2 0x376c4ba89771cf6 0x41c411a86bd20be 0x1ae416482130542)) (q (w 0x9bc6a584189bb7 0x22626a5c5bd087e 0x16e42d48f21070e 0x73c10f8d4b0c2a) (w 0x1d7c1488d7b009e 0xc2c41687e30de2 0x213c22080949a97 0x3b5411390f10832)))))) (q (q (q (q (q (w 0x12c43868ad50f3a 0xb5c33e86810b7e 0x8d4308824106ce 0x20b43ea8d4b03a2) (w 0xdbc185882915b2 0x356a04ac3ab104a 0x230442a822780f2 0x2544ce88f30883)) (q (w 0x25674b86f10756 0x33a21d5c9570881 0x8d456a83670962 0x1f542d48f8b1daa) (w 0x11064148ad9105a 0x1bc422082271175 0x35e4412836f0616 0x22ba674c82d0fc6))) (q (q (w 0x213a674cce918ca 0xeac67488430882 0xdbc1858ca90de2 0x20b43f18d79104a) (w 0x32a474b809514c2 0x14d409b816302da 0xeaa04ac82d0fc6 0x16f41d78f210882)) (q (w 0x185c52b82611dc6 0xdac11a825d0522 0xc74412830b06de 0x35e4378875f00e6) (w 0x986164882d0fc6 0x15cc2aa912700d9 0x103420f82611d2e 0xc7404a84f5228a)))) (q (q (q (w 0x1c5439080130592 0x376c03986bd215a 0x174a036c45b0d72 0x184c1438627181e) (w 0x16a45f1840d1f16 0x2d5c1568855109e 0x1f8c3ea806d0546 0x376c03986bd105a)) (q (w 0x89a036c6b90592 0x5b48a24095855a 0x22f40e08094844f 0x254c4ca88eb10a2) (w 0x89c16486f100da 0x3c72036cddb00e6 0x1d5442783831ada 0xf8c52d8b57070e))) (q (q (w 0x20e45f188350e16 0x1fc587884b1086 0x32a40d380ed00f2 0x1bc45e487150ebe) (w 0x4c1a582c9215a 0x3a5c09b860d00e6 0x98621384f502c6 0x12246788a030fa1)) (q (w 0x220415689dd118a 0x187c2e28261106e 0x3a5c35e8b0714ee 0x109c27a846d02c6) (w 0x1ae46ed807300da 0x41342aa406d844e 0x89e0b185730b3e 0x20bc113909900dd))))) (q (q (q (q (w 0x1b6036848f0d72 0x2262113c4f908d9 0x1b2130c9b10716 0x2a72036c005000e) (w 0x12b46cf438394c6 0x11ba220c6810cfa 0x13e630383db0806 0x254447389910129)) (q (w 0x3a444b84607909e 0x16fc2dc8981133a 0x1824118901a8e43 0x1435e84f91c6a) (w 0x1a8442c47d180da 0x2154350c84910ae 0x26068a488c49087 0x1af427c848d08dd))) (q (q (w 0x224471c897e9407 0x245c1e04a61908e 0x1f444858a0307b6 0x1ae435e8b0709f2) (w 0x38fc45a43db8b86 0x1f46754852c89f3 0x26d233fc67f1051 0x26b44e089c3200a)) (q (w 0x26340928348922f 0x280e18586950712 0x27144c786c70719 0x704412867f1406) (w 0x27bc3db831d1086 0x1b1e164882915b2 0x25d44be8c6712ed 0x3b143e889170d8e)))) (q (q (q (w 0xb5c1b1835d228a 0x8743f687d50662 0x20b41e1802d03d6 0x2b0415182d50a02) (w 0x41c410a829f0496 0x1416482130542 0x1b1e35e806d0d72 0x298456a8d470dc9)) (q (w 0x45140ab86930966 0xc2c459867d0d02 0x2542d48ed506de 0x23644b789771bae) (w 0x211c4ba8f3b1296 0x1f5437880730026 0x2e5c390882d0fc6 0xb24363882915b2))) (q (q (w 0x1f4635c806d0d7a 0x280e4278f8710a1 0x1a0450181c11c11 0x22f2530c4f9095a) (w 0x29de45d88b51f0e 0x1e44a988eb1ab5 0x181e3038a031f0e 0x23744a680951091)) (q (w 0xb245308a770c0e 0x2d5403987d118e6 0x20a456c87210de2 0x1b435e82c90d8e) (w 0x31cc1d546078d72 0x1cc30388f3024e 0x2b6439086f116aa 0x1ae416486c71052))))))))) (q (q (q (q (q (q (q (q (w 0x2c7c1b3460780da 0x1f46164833103ee 0x2536002802d1581 0xb5c4a691310661) (w 0x181e03680050c0e 0x31cc3138ff91911 0x11cc41282350c42 0x84410c836f1af6)) (q (w 0x2c1c19887d103ee 0x1fb45aa80730d72 0x45e210cc2c90a02 0x36048a285c5149a) (w 0x305c1af88250c42 0x2d5400282c906de 0x103409b90808fa3 0x3c3a4a6c62506d6))) (q (q (w 0x8ca02cc40d00b2 0x8ce61184710052 0x12b44a6825100b2 0x3cec0938e9709f2) (w 0x27bc3df82d107b6 0x1f4419582ef0592 0x1af458386c70c0e 0x260202cc06d0d72)) (q (w 0x186c6e2884300f2 0x73c77183ab0466 0x1d7c11a8d7b0522 0x20a456c87210de2) (w 0x253447983aa8467 0x189c09b8ca91f7a 0x164119862106d6 0xb445aa807307b6)))) (q (q (q (w 0x27bc3df87150de2 0x2b6439085010fda 0xbbc16b82c91052 0x1b1c30387d10656) (w 0x1b435c86bd160e 0x26ec04889c080b3 0x2444be4233935a 0x8cc4a6897512f2)) (q (w 0xd8c31086271f7a 0x2c1c3e88059228a 0x27bc3df8b5500e6 0x1af436385010fda) (w 0x181c03686b90592 0xd9c1b7912080b3 0xb24313861b0cbe 0x214c03c88be8467))) (q (q (w 0x1f4640b88ba85a3 0x3d1c7f690231091 0x3b8c16890930fa2 0x8cc31082350522) (w 0xb4237847108e6 0x86406f81110212 0x1d7c3f6860700b2 0x1bc428087150f6e)) (q (w 0x1b1c0398b5513de 0x1af4583806d0592 0x8668c280598d72 0x2302119c48d00b1) (w 0x32a44218c651302 0x2b641b7836b026e 0x27bc41488250e2a 0x3be2303c6b90592))))) (q (q (q (q (w 0x28b48639177121a 0xb5c63986071d2e 0x8ac887861b0662 0x9ec22682cd086a) (w 0x19c436a866b0546 0x1cc10c823308da 0x1641ed806d000a 0x1af424682268433)) (q (w 0x16410c90711672 0x1b5424190888457 0x2ce435e822b091a 0x1b4109829f0542) (w 0x16602c821920e2 0x3ab44614219891e 0x25f44e0898d10fa 0x111434b87a68457))) (q (q (w 0x282c04889eb0792 0x21e4119c38d055e 0x21bc436886910f6 0x1edc046822b068e) (w 0x140440587ed215a 0x31cc4148ad90e42 0xb24036918d00b2 0x11143d343db88b6)) (q (w 0x14741578a0b0122 0x21b443488790a3e 0x1a02303c3470907 0x51c77a8ce70b9e) (w 0xc2c1a181250096 0xabc6eb90af1ab6 0x21f44de88c3095a 0x25644e0898d11ee)))) (q (q (q (w 0x46341ed860712fa 0x2341a58013063a 0x1d7c85687b70e2a 0x1c8428087ed0de2) (w 0xb2422d882915b2 0x49602c8c7300da 0xf6e43e81bf1185 0x21a443c84830465)) (q (w 0x3c2c1ed834710de 0x31cc0928f3b024e 0x1fb44058ad90e42 0x42b428088290f6e) (w 0x1cc02c808d0592 0x49603686b908b6 0x8640928b391fe5 0x45ac655806e824b))) (q (q (w 0xd4002849117c6 0xb3a10cc059024a 0x28c7f4827903da 0x49401a8219091e) (w 0x3b0a092c6bd00b2 0x123c8448c570776 0x1af415080051c6a 0x16409282130e72)) (q (w 0x32ac844421980da 0x86401a848f1c32 0x49410982a10e72 0x1bc202cc05900da) (w 0x42bc43c406d812a 0x2bc2092c8bf21a2 0x1ae417f42198576 0x9e657f846e8467)))))) (q (q (q (q (q (w 0x1fc2119c2330661 0x1436f42cf800a 0x120e0de87d885ff 0xa0474b8fe918f5) (w 0x3d5c22c8ba48c0f 0x7ec34f44598b4a 0x2de4554809108f2 0x22647ba889d0796)) (q (w 0x22344418c9d16ca 0x7ee41687d5156e 0x52c88b8c9b1889 0x226c64385910822) (w 0x1efc2c7812703f6 0x22485687a50f6e 0x220c44a82810592 0x146c74b8cc1111e))) (q (q (w 0x7ee63d85a520ea 0x151234fccc11cf9 0xf2c10246c7a2aa 0x226c35a88990bd6) (w 0x2a3451c86c70822 0xb2483a90a5105a 0x3a5c63d828121ae 0x11cc44e855b1102)) (q (w 0x3ccc7ab85a5111e 0x276474b8c7b0502 0x181c44742059ef2 0x5ce08881728d8f) (w 0x2eaa36ac1eb16c5 0x1b7e1a083450d92 0x225428087ed1032 0x1a5437c888d1106)))) (q (q (q (w 0x129c35d88908fa3 0x1c3c3e681f5183e 0x1bcc18586330bee 0x223444188951036) (w 0x8a434a8fe10df2 0x1a5450086f90d96 0x1be432a8f5f224a 0x19823f8c8a10d2a)) (q (w 0x1be42fa83f30742 0x1d1455581f487e7 0x20d4648888f0e0e 0x377434f847314aa) (w 0x220c44a88970b4a 0x216c5ee8c1f060a 0x1f44268852309a6 0x1bcc3f6863307e6))) (q (q (w 0x1fc428d85011036 0x1a5436686f91fc2 0x362c41a43f39142 0x1b4c44b8f570b46) (w 0x1be428087ed0ab6 0x224c2ae85f68a47 0x14ac3658cc30682 0x226c2d0851b174a)) (q (w 0x225c29190b30dae 0x156c33a888d1106 0x1be428088191016 0x60c450869507e6) (w 0x402c31043f39142 0x17de7f78e768a47 0x1b4e2d18f450b41 0x1be620881432101))))) (q (q (q (q (w 0x44e089810f0fd5 0x1f460aa81530fd5 0x37223f8c07d18a9 0x1c2c59787cb0d36) (w 0x2e4a40bc4130822 0x3a14475479f8f3e 0x1a8a421c1d103aa 0x2a546668677100e)) (q (w 0x1f8c31482d90c2a 0x42cc37887171de2 0x1c9c32e46a386ee 0x185454a86a30cee) (w 0x3bc43f18ab705b2 0x42cc26e86f10e2e 0x18a40cc844306ee 0xb641fa8c4685b3))) (q (q (w 0x302432e83350886 0x42cc26e8ef1156e 0x666314819906ee 0x1ca16cc6bb0311) (w 0xa8c15786a31a0a 0x26844ac88f70332 0x251c4db86550ab2 0x30b446141998666)) (q (w 0x69403a8f288ab3 0x19c71440758352 0x30fc6ff806b1ea6 0x3daa033c5870b46) (w 0x9542fb406b867e 0x38b43fc8ffe8bef 0x1a8e7c081968cef 0x1c9e41687e317c1)))) (q (q (q (w 0x3e12434c57d1d69 0x35842d1486d8742 0x4312486c2a31123 0x3d8c42a494d8546) (w 0xa8c15782ad1376 0x3df24a9c915133e 0xe2c4e187a1174a 0x35cc4cf90c7113e)) (q (w 0x3acc35e8e789407 0x267c86b8a4d12d2 0x25a2530c9bb1ae6 0xeac6ad80891fd2) (w 0x251444f90251182 0x29844e189e50716 0x24bc4a988251406 0x255c47989c10672))) (q (q (w 0x35cc48a899f133a 0x1df44168ab70de2 0xeae09382c90a02 0x51c5e480ad0a8d) (w 0x31b248ac9ef0f7e 0x24ba4a9d0ef1a82 0x21ea501d1090d7a 0x111431b4a61868e)) (q (w 0x18de65186e8888b 0x2c67e90771971 0x1ce254ec3ab04a6 0x2f467e4b1f8056) (w 0xeac58f87c71aaa 0x1ce254eca9d16ab 0x2d5454e8b0d1f32 0x49c8654a9d8756))))))) (q (q (q (q (q (q (w 0x5a4460813701be 0x2d8e55883aa96ab 0xb5c1948327125d 0xd925b2c1f701be) (w 0xa8c1508b6520da 0x94c378876d16c6 0x49c5aa82c90756 0x2d5682e887a86cb)) (q (w 0x3e825b1d061021a 0x2d961b287c7017a 0x18bc412821d0579 0xe3c4e18db10c52) (w 0x4f43b1889f072e 0x2f2c0d280871a1a 0xa144ab88f313ea 0x27bc38a836f0756))) (q (q (w 0xaf45b188c0857b 0x25a477b898b16e6 0x2a744da80df024e 0x38dc5b2824b046a) (w 0x1f1c05e82c90756 0x14f45ac42bd86ca 0xa8c7bd89bb0c52 0x270c6d888251c66)) (q (w 0x4f444f8397071e 0x140440c83ab06de 0x14f6164882d0fc6 0x2d641fe8c311375) (w 0x29243fc89c308de 0x15545d0855b0ae2 0x23040d2853d1316 0x140438a881916c6)))) (q (q (q (w 0x37c093899f13de 0x8d40608a9d136a 0x38dc1b78b650496 0xd943e380bd0592) (w 0x2d5215ec3ab057a 0x141d590611c4a 0x24ba1b2c025005a 0xdbc1b4832d2212)) (q (w 0xeac70082a3104a 0x37c1648bc9026e 0x49c15e83651182 0xcb62b88554857b) (w 0x415a1b2c5e11c09 0x282229ed0171486 0x2c523b1c8250546 0x23b44bd47c79e96))) (q (q (w 0x23ce64b8a6a91db 0x20724abce790cc1 0x93c552481d8592 0x3b4471497b8496) (w 0x17c56048e3895e 0x17c71a49f588e2 0x42ca521c3e90e02 0x2a766668c37061a)) (q (w 0x19c414f85dd08dd 0x2c561ec8d448bbb 0x37425aac2170e71 0x33745bd4b63a186) (w 0x343c82a4b658f42 0x32fa5c9c99f149e 0x2e5e2398a031cf2 0x2eae36d8bcd18a1))))) (q (q (q (q (w 0x4ba5e4c587171d 0xa725e5c5a109e2 0x2e9453046658cca 0x186c6d64a61933e) (w 0xaec42a8e19053a 0x160c4e080330546 0x26ec28087ed0756 0xb2450189ad1c8a)) (q (w 0x2e946b94be18c4e 0x418a60bc99f181f 0x113470c88550576 0x189c5f0859d182e) (w 0x39144dd85010fda 0x2f861648a03135a 0x167460b83bb062e 0x38540538356987f))) (q (q (w 0x26744a28aa30286 0xb243788717024e 0xa82053c89f2212 0x391c75e4aa39486) (w 0x11b42378a431546 0x1afc0538aaf00b2 0x156c2c385711316 0xeac5838be1187e)) (q (w 0x2a8e884892f1406 0x123c42a82bb12ad 0x14043f68aa308e6 0xb245018e451376) (w 0xd1c482887a9547 0x1e945bc807b1182 0x2a8c4b482c913de 0x2b9c2398a03135a)))) (q (q (q (w 0x2154884892f1382 0x451c5bc4be1893e 0x1fb43d287d312ae 0x26ec28089ef1056) (w 0x2b9c1e589c117c2 0x25a488482c908e6 0x255e50189ad1546 0xd1c75990d710f5)) (q (w 0x280c4d6899f0bd6 0x270432a8aa312d2 0xb2428087ed10f7 0xed4322906e97c3) (w 0x4dc0d788c0987f 0x31bc4da85911772 0x280c5518969160e 0x161c44f855b0f7e))) (q (q (w 0x6be15e85711316 0x29c0d7887b1375 0x156c2c385711316 0x1fb44f789570b3a) (w 0x29820d7c2c90a02 0x280c4ab89c1187e 0x6be5f089bb035e 0x209453083b51725)) (q (w 0xa8c16481271382 0x26d215ec5a31842 0x262c5ac80a7155e 0x15bc22b88191726) (w 0x305c28083b50b0a 0x168c2ad82bd1376 0xb245018b070756 0x2512053c1af1386)))))) (q (q (q (q (q (w 0xaec4da89210bee 0x12543f68855172e 0xeac4dd8c170a02 0xb245018b07024e) (w 0xaf605381af1386 0x29c15e8493181d 0x23b44da40a7933e 0x262c3138aaf0d7e)) (q (w 0x156c6178b930db6 0x2c1c4d6899f0b42 0x29c0d789c31406 0x1e9428088190756) (w 0x442449782c913de 0x12344b4849908e6 0x40b45bc8ae6857b 0x88c159886d046a))) (q (q (w 0x25141bb8921179a 0x127c4b48855057a 0x49c4ce8473091a 0x6bc4e18a03135a) (w 0x1bc438b85010efa 0x442416489ef0f4a 0x270c0938baa857b 0x140440c877d035e)) (q (w 0xaf42ce855b0592 0x431c6b942bd814e 0x267c15e838b113e 0x245a15ec1af1386) (w 0xeac49089450bee 0x6bc4e18b07024e 0xaf44dd85010fda 0x1fd2093c2c91406)))) (q (q (q (w 0x17dc4da8e7917b6 0x6bc4e18b070756 0xaf44dd8a03014e 0x6be2b985a0814f) (w 0x29c4a28d0510d9 0x49c15182b50572 0x1bc438b83ab133a 0x442416482bd1376)) (q (w 0x49e3cf912c814f 0x1d4416f84ab0d01 0x32343f287e70dfe 0x9b411286570c72) (w 0x35ec1f8804f0036 0x1bc43af8e4b052a 0x20a456c882d0faa 0xaf62d48a57087e))) (q (q (w 0x5f60bf817d0ef1 0x42ca0bfc3811035 0x1adc05342df8d2a 0x12ae15688328757) (w 0x37422b7c48d1fbd 0x1afc4324639a17a 0x1bc638981b08db7 0x31ea36dcaf30db5)) (q (w 0x70449047138f6a 0xe94330479f8576 0x1f9e2d48a508fcb 0x1bd637a83810ee5) (w 0x18ec65d8b910a65 0x20a685385908feb 0x156c2c3885b0286 0x1fbc43b886f0b46))))) (q (q (q (q (w 0x21e443586db0fea 0x1ad635a80a690ab 0xb8c5598c4917b9 0x20fc03d891e90db) (w 0x215c03d896a90f7 0x21bc290898c913f 0x2306284850b095a 0x30e06186871a91)) (q (w 0x15c4722914316f5 0x2dec5278ffc8d0f 0x39436d48ed9c5a 0xffc0148042922f) (w 0x29a014c5190262 0xff413c40438b52 0x3db213cc609076e 0xb741ab43ff8ffa))) (q (q (w 0x245c76d460986f2 0x1a0e34180a6922f 0xa0a497ccb30dc5 0x10c52b428388fa) (w 0x8d412a89b70d6e 0xf84238840d135e 0x149c66440438592 0x14560854f0a32)) (q (w 0x268c1f084711f12 0x199c5be89bc8a4f 0x16cc2938aaf0c4e 0xa8414e802b0546) (w 0xf8423784730086 0x1bac4e240438592 0x19f431386d10d26 0x20b43fe87e30c26)))) (q (q (q (w 0x3d64164836f1056 0x24c405382e30b52 0x26dc72382cf0d6e 0x11c42068137135e) (w 0x149e164894707c2 0x2c3c0bc81130369 0xf8400380050a4e 0x44c35f80428227)) (q (w 0x34fc1b787628087 0x38d489c41138592 0x44c69181799582 0x17240b7800b000e) (w 0x56c0b288c320ea 0x149e85c89308227 0x26bc35d86bd12fa 0x56c46190750226))) (q (q (w 0x44e164813702ca 0x12b405983870e11 0x142c1d383350666 0x1c443d9877d064e) (w 0x3d440a87330e5e 0x11c449881f70786 0x41d44c688a10542 0x57c02e86f712fa)) (q (w 0x1fac35d88c302e2 0x23dc4d090d9206e 0xa74151834b026e 0x16429343878592) (w 0x4dc27b913b0fd6 0x26da1d3c2c9070e 0x29c58389ff1bda 0x11c435c81f70786)))))))) (q (q (q (q (q (q (q (w 0x26bc02e82ff0542 0xe9c4be405d8592 0xe1c02e87eb0086 0x345c5938e7e8087) (w 0x17659681131a7e 0x345c1b58b291cfd 0x41d40214113965a 0x2cb413b8e7f071e)) (q (w 0x10a1c3c05d053a 0x4ac1ed43a780ba 0x24dc3f5802b004e 0x39fc18883a720ea) (w 0xd9c150819b165a 0xae02e8113070e 0xafc42b81c10085 0x174089829d0056))) (q (q (w 0x40dc6f582a08057 0xae089802b1186 0xb244db87a31319 0x2ea43678c1e8087) (w 0x104441687e30c26 0x33ac31c405d8592 0x36bc3a983cf0ea2 0x1f4c2088a57048a)) (q (w 0x2092122c2c91056 0xb244a18a111f46 0x3a5c1408740870f 0x6f410243a798f6) (w 0x31ec34f86b71e76 0x1f92102ce970502 0x2404293c5f508f2 0xe2c28087ed1032)))) (q (q (q (w 0x230c86b88c5183a 0x22bc45288bf1162 0x3ccc1028881116e 0xb2463d8e970502) (w 0x153e0a08f56840b 0x8142988e970502 0x1fb4293463998f6 0x3c8a293c2c90a02)) (q (w 0xb241a0834518ea 0x24042ae83a50d3f 0x1fb440c85270746 0x223444a86c70a02) (w 0xb240de8fa31106 0x37fc64288e513b2 0x14bc31c907521ae 0x31ec74b8281040a))) (q (q (w 0x1e44666869e840b 0x153e716854e8a03 0x31ec31cce970502 0x7ec03946eb840a) (w 0x115c3378fe9058e 0x156c66c8ba50872 0x3cec7168f571ef2 0x19dc35b88a313b2)) (q (w 0xa0437581bd21ae 0x3a5c102849f18f6 0xb2404490e083f7 0xa060e0884e840b) (w 0x18d235bc2c92125 0x6fc41946eb84da 0x70442e4709906e 0x3ac2384c7090392))))) (q (q (q (q (w 0x27bc38a8da319a2 0xb247f847638592 0x74c0e78758904b 0x1a5460f475983a2) (w 0xd5a415c2c9095a 0x2f42416c14d06ee 0x223616485610c62 0x22be0a584130a8d)) (q (w 0x24fa471c14711c5 0x1182472c94317e2 0xccc8b9490198d6 0x3a2a49bc22305c6) (w 0xa345f549458582 0x255e1648ab305c6 0x25a6653807d1da5 0x29a4c5d14f12cd))) (q (q (w 0x1ae405344c18982 0xbce17980a68d73 0x29a355c6ab014d 0x286c05346918d22) (w 0x16b633a85ac933b 0x29a347c68f014d 0x1a24053468b8d16 0xbf633a82fc8d13)) (q (w 0x29a365c2c90d95 0x19d426344bd897a 0x132e33a84ca898f 0x29a267c675099d) (w 0x1a3405344c5898a 0x197e164865e8d1b 0x197232dc2c90cb5 0xb2436b465d8592)))) (q (q (q (w 0x1b6616486d88daf 0x29a360c6750d81 0xbdc05346858d0a 0x1986164866085ef) (w 0x2c1a4cfc675166d 0xb2441849ad8cea 0x1aa635480a69063 0x17e218bc675062d)) (q (w 0xb2435245f98592 0x26d660080a68d4b 0x29a4ddc2c918b1 0x19d444349c1993a) (w 0x244e33a8912910f 0x31324e1c6751985 0x19d464749ef8592 0x1d5e16487569407))) (q (q (w 0x35722d7c5af014d 0x19d43574a1b8cea 0x294633a8dbe8d5f 0x27fa3d1c2c90f45) (w 0xbe405349ff8592 0x190e33a864285f3 0x3a8252bc67518d9 0x19d474c4a618cea)) (q (w 0x2ace33a8dc49547 0x1dca583c67519e5 0xb245e347738592 0x2cde33a8f4c964f) (w 0x20ba5bec2c91e7d 0xb240ef482f8cea 0x2e4e1648f8a83bf 0x2e525cbc2c91f29)))))) (q (q (q (q (q (w 0xb247e94b958592 0xb247ac4ba98cea 0x1fce16487f29757 0x525e3c6752021) (w 0x19d441340158592 0x15e633a8578904f 0x1d6a26fc67509bd 0x32c4053475b8592)) (q (w 0x2f4633a8cb6979b 0x37625d3c2c9174d 0x19d43d04bdb8cea 0x2f861648d5a8f43) (w 0x4fa5c6cb8d014d 0x19d4331413f8cea 0x2d4e33a8b528cc7 0x35225f5c2c91a5d))) (q (q (w 0xb244ed4c018cea 0x2b4e1648ad293b7 0x2f62607c2c91e31 0xb241e24bd98592) (w 0x2f3e1648bce878b 0x43b25b9c2c916e5 0x19d46624c178cea 0x307e16490f4983b)) (q (w 0x4192325c6750c95 0x19d488d4c218592 0x311e164912e988b 0x4472624c2c92231) (w 0x19d465c4c4d8592 0x13ae33a84ea98a3 0x14b248cc6751231 0xb245ee452d8cea)))) (q (q (q (w 0x16d62da80a697bb 0x277a62bc2c9200d 0x19d426649df8592 0x2a9633a8aa4899b) (w 0x37ea27ac67509e9 0xb246d14c598592 0x296e1648a5a98cf 0x3f02635c2c91c29)) (q (w 0xb248334c6d8592 0x285e1648a16990f 0x2c6a647c6751d7d 0xb248ae4b1b8592) (w 0x152e164854a9923 0x1b2041c2c90105 0xb246d4406d8592 0x31061648c409937))) (q (q (w 0x19fa4a9c67512a5 0x1c8233fc6750592 0x19d411547218cea 0x25616480948457) (w 0x205a64ec2c91ff1 0x19d435848178592 0x32a633a90d48d63 0x1c9a2cbc597014d)) (q (w 0xb2448a47278592 0x25ee33a897a922b 0x49a33ac67516c9 0xb2415e41278592) (w 0x1f9616487e4857b 0x29a164c2c910d9 0x7ec053486d925e 0x35a450a8a88814f))))) (q (q (q (q (w 0x14d457983390366 0x24be508894283f7 0xbe617c8d9d06d5 0x40da414c5651051) (w 0x164c35f8d310672 0x358c2c9902f1423 0x2d9450f8a8296cb 0x2df41ac4a119422)) (q (w 0x287e0a185650702 0x348a3bbc77711f1 0x390a12bc00504ae 0x7cc37486e70c8a) (w 0x2a0e5b9891e91f3 0x2d9657485a91a79 0x18525bec96312ca 0x2ba43f18b731db2))) (q (q (w 0x32c63af90e29957 0x24fa541ca831255 0x392a659c94113fe 0x39bc32e4cb78bd6) (w 0x3efc48d4cb98cbe 0x3d4265fc941127e 0x2d2c43c4cc39006 0x321e1718c86998b)) (q (w 0x29965d184ad14c9 0x294628c8a510755 0x20fa66cc52b1991 0x11a448f4ce9a1ae) (w 0x189c229844d18da 0x20fc3d08a03125a 0x14c45d290d7149e 0xf0c84887ed124e)))) (q (q (q (w 0x146c85687b7071a 0x332466c892314da 0x1544270891299d7 0x209c5d2886499e7) (w 0x249c4988a03068e 0x33ae675857119b2 0x159c6408ecf1259 0xd043bc86d70ab6)) (q (w 0x232c664852f0716 0x20644448927123a 0x424440586cb0452 0x24c466c8a6d1d4e) (w 0x336628d8ceb1266 0x1bfc794903b03e9 0x18cc2fc4ceb8e8a 0x1b5c67587d70e0e))) (q (q (w 0xe2416f47d786ee 0x1e2c3a181f50bf2 0x1f5c17487670f0e 0xfc457690b50b96) (w 0x247446589250a06 0x1c5c84d87fd1032 0x202c365822921c6 0x146c1a086952122)) (q (w 0x246a2e5c0ed01e6 0x383c495892d21f2 0x14144e184a3218e 0x17e653689271856) (w 0x1e442b58c371035 0x172c67b8507094e 0x343c21c85f907e2 0x14ac2988ba514da))))))) (q (q (q (q (w 0x249c48e88cb124a 0x1edc4558cd902f6 0x202c3658229215a 0x172e28d86952122) (w 0x1a543bc8fcf0dad 0x24c42e58cc88bf3 0x1e9462a89228b97 0x2cdc495887b08e6)) (q (w 0x1b4c88890ad14e6 0x161c664891921ae 0x249c45585cb1266 0x114c50145cb99b2) (w 0x14c46878ba52096 0xeca3c5ccd9124e 0x205c39485410aba 0x2bb400f80ab01f2))) (q (q (w 0x24942568cf7071a 0x48c0cd891d1196 0x2e9421c852b14da 0x1ff485687bf0f6e) (w 0x343c369891f2136 0x1b2c2fa8a010a62 0x202c3c589331d4e 0x431c496851b2122)) (q (w 0x24c449385cb19b2 0x64c05d84ca81f3 0x3e449181590aa6 0x343c825844908aa) (w 0x14ac2988ba50a5e 0x3e666c85cb124e 0xece1e084551879 0x222207cc0f91991)))) (q (q (q (w 0x10e64328587038a 0x10e449381c719d1 0x10e42c388888873 0x332449390d68873) (w 0x17ac35a89288893 0x24b449882bb0d6e 0x1ed4863847301f2 0x249c0e488650b46)) (q (w 0x341c224883f0872 0x24a221cc449107e 0x13c45af44499382 0x282c49845538776) (w 0x23fc15786b51252 0x16c09b829d1522 0x361c536892d1616 0x41ac239849f0136))) (q (q (w 0x13a42718c0d0aa6 0x248c7ab855b1982 0x6f445587411b2a 0x20fc01a89270872) (w 0x22240e28865038e 0x377409481b48137 0x71c41f87410136 0x22ac0e28865124e)) (w 0x26e21c8889037a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682832433320),(7,1026919682631073939),(8,657604719695413264),(10,409860003831472150),(17,130868802688602808906743815),(20,534855084482477764892679110800),(21,932347938948333688),(25,13577348635934797389872),(28,824251650810216583),(29,972888030699503751),(33,8634058077190903947278),(44,963884132261617799),(46,37783175096033157212422223),(49,6899870500373311791134),(51,76473413581748345632956561),(53,16616688732435513717128867459444711430),(54,30225580672271335360290833),(55,7674764354758795935880),(57,1425454),(58,7890565457472423925014783756255249),(59,12322888955985366491143),(65,3800385095994014294027),(69,1582191371073917348503010435743750),(72,13577348635934797389871),(73,8892141388778314014750),(74,1072086299601811589398001868817),(75,125358755258513),(77,819740903282753569),(78,6494010602255776055430),(83,86871888511009),(90,7969948301930045579400),(97,134702389682331),(101,10183021592041931055122),(104,1049465170840576134),(105,517963990832963606),(107,7969952806079227412616),(108,56826155056903920744022156),(109,1026942225773822109),(116,963870386419859479),(124,119309226369078),(125,118477903405421912725274630),(137,842269348995481720),(141,963870386419859607),(143,13577366650333038239821),(146,708174246064032567532456902743),(147,34155991682703462462791694),(159,579422134970316159343226077299),(160,121509457936414),(167,122407096840672632358789126),(168,85772108693537),(185,6863013039924072079495),(188,70730646931628243616350342),(190,114852565094406978030247963),(191,4612231017210392829981),(193,85772108505116),(196,14362820694),(197,8154303151577884762267),(200,563016481593065501),(203,71032730817082911062605962),(204,8633913964754291793975),(210,1288047087694594070),(211,1288047087694594062),(212,1288047087694561294),(213,1288046537603203086),(214,100067303481398),(215,14698610845),(220,10551929455767118389273),(230,80273610948643),(235,91819019944070),(236,94018043199622),(237,98416089710726),(238,124804368777350),(239,111234457600773039487164461),(240,14905419600110310195234),(241,92918531571846),(242,95117554827398),(243,99515601338502),(250,194620672491619),(253,14698143799),(254,111230030553349177599451166),(258,355810211233259546),(259,10846928735012546469894),(260,10847144912192706764806),(262,788223404620783751),(266,1080966727188471920),(268,62126366629905),(269,1035927981128999046),(272,7302553858654636807934968194465862),(275,76171219020333936612597960),(277,846816881224287221180772802648),(281,6863013053118949802130),(290,80076315231497168894443141128726043989931039884722186),(291,10994736874783114616842),(292,10994736881380184383498),(295,139100771770541),(299,1058472368484507787),(301,8670987639222433071242),(302,1053937981860438154),(303,70730646913613845308473515),(304,1135033560404377661),(312,626470506330030860124707995828),(313,9298001285247925452954),(316,8892380108700320915624),(318,10551947455322220896270),(320,1035907085977788447),(321,34155954825249060334985233),(333,96768433111086),(350,1382802750310584181911351040286974821047517218),(356,66499000275189672045895722),(359,1053944579668435079),(360,8855148803294063091727),(361,11142189231282564972561),(364,15503671382),(367,4612231017211802509372),(372,11289668611578937106450),(373,282280554095039643588122443794),(374,282270278373146871828672757766),(377,102816485367922),(379,102816619585650),(380,6936818041062712983666),(381,131956898398262),(382,819754100241612915),(383,1035930730847658123),(387,960732748074450555184060088354),(393,995405479415799838),(395,1139540462862499955),(399,7302553858654636807933865796984872),(406,139102919475354),(420,4427461800660425834520),(429,544759813427198308464242081834),(434,8892389116445774422183),(445,125358822776989),(449,1139531664017686696),(451,8855274911783164182576),(454,12618090910408166268998),(467,120407127719969),(469,1761394),(473,4624934147330646503386432945733784),(482,37783175096029308653264927),(483,12215091228),(489,12027664488512367419398),(490,12027736546106405347334),(493,86871620124705),(494,8560329705973458714759),(505,702630269064978460),(507,168229171781655),(508,129207784169611),(511,4694475664285441633123424192337446827991564322),(512,8670996655769617293516),(523,10551893420373029634070),(524,12175256455500821782538),(525,12175328513094859710474),(526,12175328519691929477130),(529,837755302798901281),(535,4868357715826667284900997350473759),(540,139100435169313),(544,916151799441142539984130727986),(546,2515288693821595278891962281033762),(548,71335294236804952735137846),(551,1085489019654225950),(552,132506587996365),(556,1026935074518605965),(559,1504246261309063238),(560,1504246261309063182),(561,1504246261309030414),(562,1504245711217672206),(563,596758434119240261596547211430),(576,125359091253393),(577,5756041752418271371295),(578,1026937277300465809),(580,76473450479740094760231119),(581,3547423),(587,76473450479738995181224081),(590,1085494517279613073),(597,684626311486234648),(602,12470404365078758055954),(603,12470512453668838203410),(606,120410819158130),(608,120410953375858),(610,120410684416114),(611,981902380739747955),(613,963886882650996851),(614,1103501769634365555),(615,981902380672106611),(623,8080637788417044865139),(629,9335156008564830199923),(630,1414190210337841178),(634,8080637785666051260531),(636,981871589849776161),(639,8855504630003004965036),(640,34714767393886764268060934544181138075913166422050),(642,1540279456911474758),(643,1540279456911474710),(644,1540279456911376406),(645,1540278906820018198),(657,9298240006267967348906),(659,544997682620997665),(662,70730646661362233630933022),(667,1026941675279843481),(670,37781108803955435071840270),(672,1558296054712647754),(673,27808651527870649867649038),(674,1558296054712582170),(675,1558295504352788506),(677,111230030909170938604486760),(679,8892357551114731790366),(681,1026942225370783894),(684,8053309467),(687,122407429003680743806222365),(689,827014676889565655717609332750),(693,247616118703174372530829410332),(695,8892393622247847968977),(698,1139531116543705242),(699,70730646931628243549544618),(700,1139543211574403187),(701,262473513392659557448776220682),(708,15704965226),(709,626470506366937860168507170961),(711,7018560508610361091499881717309471),(712,12765628834750780792858),(713,14429708423),(714,85771570913311),(715,9335106468968190828658),(716,131953610137712),(725,194621209395299),(726,15705333875),(727,76171182131349938308202610),(728,15705358563),(729,1859799),(730,68312389427989571186147442),(746,108202698242195238399959087),(749,1085495618804785327),(750,8892267506062165672111),(753,124807925784691),(763,9298240006267967332527),(764,517249969361716922252197566683401400320028),(765,2028404386284037923462673126735878),(766,13282196226605859799080),(768,9298244509318174343337),(770,596757829582484924594895847593),(771,113810057953313),(772,11585073224685896048666),(773,131957033337000),(782,581901641641864836435907305643),(794,277331515939561726010775109666),(795,9335043406478376927403),(796,8892042298041303310366),(798,12483493946),(799,1085496717980688557),(800,139104597401805),(801,1139539910891774067),(803,1139543212312363181),(804,9335110968170442858711),(805,72544293987523164351414387),(806,120408805466259),(807,1080994218401956012),(808,1135037413930541228),(809,1135039063399170220),(813,1657386792527921232),(814,1657386792527921200),(815,1657386792527724592),(816,1657386792259289136),(817,626468390119487666072776704115),(818,1085497817961980074),(826,1139543212648333427),(827,132506453762201),(831,70730646931578211273465906),(833,16443531378),(834,16443400306),(835,139104396017883),(836,134705409843314),(837,15235178610),(838,14161436786),(839,124808731189362),(840,1099002567986659442),(847,517290344743233386695702624854111047516194),(848,916151799441246122774821748752),(849,71032804635591001771557038),(850,931043344219167655751412547668),(851,13724936103172250435636),(852,1139542662825287794),(853,134704470073458),(855,1103511663695790195),(856,1103484175300837491),(857,130307833077937),(858,1892466),(859,62129386946608),(860,1499250),(864,126458199982195),(867,711654508266266652),(869,1693419988130267224),(873,125359091212441),(874,131953543487632),(875,1711436585663037500),(876,1711436585662906428),(877,14429650968),(879,4237642504136567911247601883830629527078846498),(880,130307833176253),(885,277331515939561726011110653986),(887,13825671246),(888,968361341394960408),(889,563016481593196636),(890,4612194957624229470234),(891,7896138809287613046923),(892,856689267750810177992959418397),(893,702627518674624539),(894,11806479219253095694365),(895,14351864145614343323654),(896,1035945575932575878),(897,14499438098204019736582),(898,14647012050793696149510),(899,14315123789751604543522),(900,86871620321313),(901,14942159955973048975366),(902,15089733908562725388294),(903,15089887040847405711394),(904,3449143),(905,1139529463584981025),(906,3514655),(907,3547451),(908,76473192009125538680750227),(909,14499591230488700059682),(910,1135039612953878729),(911,15235178663),(912,1666451723256750181),(913,1026941125591163033),(915,936862529195171882),(918,11437373171306787553299),(919,3383583),(922,34155069322960886986653713),(923,80273610948654),(924,129205167055014),(927,3350817),(928,125359023661201),(929,14794739135668052885538),(930,3187043),(931,3187015),(932,3186983),(933,1058470171273437386),(934,3186987),(936,14647165200672710262850),(939,2213825487468602064910),(940,247723820377620494),(941,463901001343385614),(942,24181431311148993462222862),(943,3547439),(944,2271877479334687806636249575604240),(945,4422075381114015604583023365054478),(946,3186995),(949,121508719665298),(950,3547447),(951,12550660235),(952,896316393150300294),(953,32989308665882),(954,1053941280395296874),(955,37782326473739374294351901),(956,14020088512500852293692),(957,80273610948675),(960,13577348635934797389885),(961,129204361674891),(962,3547457),(963,3285347),(964,2028448957264014187361744988487686),(966,3318087),(967,14942313105852063088706),(968,15052993570294320398402),(969,3318099),(971,80273610948709),(972,15052930516600733884422),(975,563012079787958289),(976,139104395829363),(977,481935193277063182),(978,3514703),(979,247613398288011824690650169360),(981,3187027),(982,711649014735487006),(984,10551929466763308425241),(985,3449175),(986,16980312221),(987,3514711),(988,481935743771099215),(989,623994324019996184319509495980),(990,299616249518986732075724759071),(991,3514715),(992,1139543212648317130),(993,1035908187906162790),(994,990912328974688403),(995,626471413245788026278073835696),(996,1080944184179867760),(999,7261682063566961941832633420562511),(1000,716158662817661048),(1001,3449191),(1002,3481959),(1004,702641815480746012),(1007,15369420921),(1008,3416427),(1009,3481963),(1010,1657386792259289121),(1011,896306371617738378730550288463),(1013,80273610948728),(1015,16980336848),(1016,100949253950924861789822993),(1017,508963937799495697),(1018,9335137998014410047640),(1020,125359158419656),(1021,6973576410226127716488),(1022,3449203),(1023,1053957225595887754),(1028,1053922586415644778),(1030,846779544954421395),(1031,1657386792259280913),(1032,127008023109834),(1033,711652312128872478),(1034,10551929453568162258970),(1035,11419263973348417458889450578661860031988794277894),(1037,563016481593065532),(1038,32989308600346),(1040,12765561280206010277919),(1042,463918595744325646),(1043,1067473522573025395),(1044,4612167953620597448730),(1045,4612231017210795745367),(1046,11585118278274758623263),(1047,986405980031524979),(1048,396364600662482975),(1053,1062978720112394355),(1054,104576695564619044209549341),(1057,1630431714076123171),(1066,626463251778889872488496848920),(1072,684627416971264121),(1073,824246153117777944),(1076,1139531115805499549),(1078,9335115480016474161266),(1085,7600878292668978028559),(1090,122408203798455938494070850),(1091,579422437386274564424498511987),(1094,563013732679770189),(1096,16174940336),(1103,927820696128839695),(1107,111228887066902283909210215),(1108,139104597270589),(1111,12765556771658379026443),(1120,103371201042077302919839766),(1123,12618090908207934595091),(1124,927821796849270862),(1126,819735405792378934),(1128,837749804301860922),(1129,100066162319390),(1131,8633787858466026315806),(1133,963869287847886934),(1135,981864992377716826),(1137,856757880895007686586643243027),(1138,886437612163849164542370693178),(1140,131953677172822),(1142,139104396017817),(1144,9297870661063897899023),(1145,1139543212715114672),(1146,7600743172038122463310),(1148,9335137989766931775669),(1150,1135006073687965820),(1152,454633859402235799525011484646539853447182),(1153,132506453770455),(1154,12282224793),(1155,86446239720617418101612558),(1156,27808651491857247890653213),(1157,1085496717980852429),(1158,16174940209),(1159,125359158403281),(1160,8892389116999087366359),(1161,8117553798412569755763),(1162,409868250168680467),(1163,83566574952471),(1164,9335110972568354627699),(1168,68723436552224),(1175,1080966175620202557),(1179,6368961373795883989433495669055534),(1186,1085496714558021798),(1190,16174424113),(1193,76473450479729096623521907),(1194,130875075059018910893596686),(1195,34758794277445106273533967),(1204,69520835506133846053937167),(1213,1139513521807401075),(1216,916151799441309173169604935710),(1221,8855364976076176875535),(1230,842271545871089778),(1231,1103499570611110003),(1235,62126433763345),(1238,15436898419),(1242,1139540462795399282),(1245,940939013525403965817992208413),(1248,1062978720179503218),(1249,1058466323318284403),(1251,1139543212648267957),(1252,196819561537603),(1253,196819561537571),(1254,990912328638898323),(1255,13893189713),(1256,13893189833),(1257,1612416773058781282),(1258,113259899199566),(1259,11142342353119804121105),(1260,981871590655082529),(1261,2176931990524217401358),(1262,68722698223645),(1263,4169319978016350355473),(1264,86446239720617418101612566),(1265,129206509478033),(1266,1441220604195110944),(1267,3449209),(1268,3088705),(1269,13872496542763753201752),(1270,8486484160886587252763),(1271,4243215057748501389391),(1272,85772107784223),(1273,355801964828901393),(1274,1053962173465280683),(1275,1085492869354684573),(1276,1139539913509396685),(1277,8855491084563197567006),(1278,594245071879327059109264850984),(1279,517972787932479526),(1280,544999334170386520),(1281,1139540462862540915),(1282,1026940026280878283),(1283,3288653839),(1284,129205167063215),(1285,544997684231667760),(1286,11142297321521979711530),(1287,85769960529979),(1288,118210050777247),(1289,50583642456138),(1290,10671562887),(1291,409860003831472142),(1292,11142315338119512449038),(1293,6899902034917157068915),(1294,13893157009),(1295,940939013525403961419945697309),(1296,32438814507037),(1297,1139543212648366288),(1298,7490080713748104462364),(1299,856725234659007280464064102416),(1300,2028466291749516060052333485178886),(1301,13960290457),(1302,16175005903),(1303,1139513522008596634),(1304,14429708441),(1305,118208171557017),(1306,108202661326189092844003375),(1307,963850593868234838),(1308,3481935),(1309,16175005897),(1310,1080947483117223969),(1311,707150362641645626),(1312,3416379),(1313,579425459663930110100767072390),(1314,1134987379708313724),(1315,6862904954082770862138),(1316,1026942225773895887),(1317,139104395919567),(1318,139103523430553),(1319,139103523545288),(1320,8154433776309922652310),(1321,3481903),(1322,125358554357967),(1323,1139543209493766259),(1324,9298240006262598221958),(1325,1080959577744703520),(1326,129207784546474),(1327,14698545309),(1328,9298239943588489093232),(1329,16980418780),(1330,299616249482075199291347124249),(1331,26599578080272879938953242),(1332,463901001410535438),(1333,139104060244156),(1334,14362787926),(1335,1139536064883155144),(1336,3416445),(1337,819739253143093302),(1338,14315123807345938333762),(1339,7505070978810781734718419558088734),(1340,95662813470735),(1341,87421510426771),(1342,102815008759955),(1343,842260551895662682),(1344,131951596871792),(1345,70729761325728686972256298),(1346,1062978718233223343),(1347,120407194779795),(1348,5866762749257175728218),(1349,8154402232965622792246),(1350,3416411),(1351,515045625596097268704669745178),(1352,517964540790104090),(1353,139103523504273),(1354,68723436568618),(1355,1876023),(1356,4612231017761558331496),(1357,1135037413930401981),(1358,1012672735236750122826550542370),(1359,138550948626493),(1360,1035930179346415677),(1361,9297969755651815940211),(1362,9334894774494520754291),(1363,1876150),(1364,13208413754460270542886),(1365,13577348635934461648913),(1366,111230030769542853118722102),(1367,1062978719843836079),(1368,102816149790859),(1369,1139540460714754163),(1370,8892357585203552157872),(1371,3481969),(1372,13356005721448724906026),(1373,10671579283),(1374,127007553347719),(1375,927828394320977935),(1376,1053962173465280650),(1377,927828394858102817),(1378,8634062630277010899082),(1379,8486484158686758821927),(1380,2028404384168196360188290884845583),(1381,131949046661206),(1382,87421510426759),(1383,8633918497494601515146),(1384,355810211233259542),(1385,1193225992035504769351963476334033625973735442),(1386,2170465435547780508135207559380998),(1387,1134993975368638494),(1388,3416435),(1389,70730241089747271422206090),(1390,132506990542897),(1391,11142315338119445266446),(1392,8053899350),(1393,15704342583),(1394,2028436574840827119644608366379039),(1395,7651115062),(1396,424),(1397,114363102060679),(1398,13651153631026661179442),(1399,1053944579131490442),(1400,32438814482449),(1401,1245239),(1402,1053944579064004651),(1403,54408008319311277428695055),(1404,990912328639144095),(1405,8634058129426229575815),(1406,986406529787338887),(1407,1085492868750647503),(1408,129205166981166),(1409,13825917006),(1410,13208332681418425950255),(1411,76473413581726354863652979),(1412,9335079442422691332250),(1414,129207784136843),(1415,129207314800838),(1416,1139543212648317098),(1417,139104597278781),(1418,1085494517682487497),(1419,1859767),(1420,9335079442422691348680),(1421,56826413126651923451830359),(1422,68916704763853643288092819),(1423,1058448728514551943),(1424,990912328639144083),(1425,139104060407989),(1426,711652309981650974),(1427,409871001766641678),(1428,12685009069),(1429,927828394321231905),(1430,11745444009),(1431,2028466290842674116885172300431366),(1432,96218408771723),(1433,1053944579131490459),(1434,11585073225236054728730),(1435,1139536064748396659),(1436,132505044328583),(1437,1026919683100868776),(1438,96218610188433),(1439,481918149437308975),(1440,9335156015712393953488),(1441,986391134678106271),(1442,1085495068847669424),(1443,125358822719645),(1444,9298086821201158496334),(1445,131953610063897),(1446,132505916866767),(1447,1139543211574493391),(1448,1058466323049865370),(1449,6936818044912748806259),(1450,1058472918575865991),(1451,131951059410991),(1452,14020088508102268911676),(1453,13577366650333239574575),(1454,1026942225773961431),(1455,8412710705289659334804),(1456,129207314825421),(1457,481935193277063238),(1458,517973337956999210),(1459,359),(1460,125358889951436),(1461,851282596235452572),(1462,8892357580804968546473),(1463,125359158329551),(1464,810742502202212376),(1465,486447589735653418),(1466,1914056233065988110),(1467,132505044336838),(1468,12322888959833724805134),(1469,139104396017880),(1470,70730646877534465519370282),(1471,14497259731),(1472,132506453704913),(1473,16107044919),(1474,16107618416),(1475,1769677),(1476,14362976408),(1477,132502896558225),(1478,842273747041992818),(1479,1802441),(1480,139104060383445),(1481,517972787932512298),(1482,34760565381070958293868591),(1483,206716307021912),(1484,12617969311018801094687),(1485,1058466322915647686),(1486,139104597270716),(1487,6715263390866586460175),(1488,120410617782426),(1489,10551929440923711389721),(1490,125358889861273),(1491,50583642456090),(1492,114857250986236469561704508),(1493,517946946456313882),(1494,846779546028318867),(1495,8634067138824709456076),(1496,7505387856700126030729720984199195),(1497,13356005721448725102666),(1498,104576695600647841765384221),(1499,132505110650929),(1500,104576031414278396255133725),(1501,9298244509318241820880),(1502,1139540460647653546),(1503,10551803340134145040406),(1504,114363102093451),(1505,247605539200129040543652315146),(1506,14698143901),(1507,846820507706404471567714803734),(1508,16980189341),(1509,118761551241366),(1510,68915708536074926610923634),(1511,409845160357371918),(1512,851280397144834163),(1513,37781108803955435071840278),(1514,1139543212648112304),(1515,136128068501605072126751667825461470355474),(1516,960738189015586722443776229393),(1517,1135020363647705166),(1518,63779392602162),(1519,1802329),(1520,8782530966338077492384473463119886),(1521,16174932170),(1522,10671570967),(1523,13355966599),(1524,1802321),(1525,747786514375157185341655736334),(1526,981863889644036125),(1527,15906570445),(1528,13208413754460270772294),(1529,886437612163939256875883356190),(1530,1745107),(1531,129206576603341),(1532,1058471270986408071),(1533,540495184048906323),(1534,1302551),(1535,6936818045462168944774),(1536,1103481976277581939),(1537,8707921672962785788108),(1538,14765719633),(1539,1058466323251216591),(1540,563012083009585200),(1541,12323415951908559994894),(1542,1745104),(1543,11806735941475158581280),(1544,1139544861982884040),(1545,2332724719933924086383570313297926),(1546,8633923006042299809964),(1547,7018293144695921463842028973703194),(1548,10551893412126692425745),(1549,1053958323832209555),(1550,8117553798412234236019),(1551,3948067152569081397327),(1552,17044175241230),(1553,1058470170803470504),(1554,1002758937318736161087940681743),(1555,14698537165),(1556,86441553801710807428620317),(1558,1302555),(1559,1085492869354709201),(1560,9298244509318241714380),(1561,9335151511563212128465),(1562,9335151511563212128460),(1564,16617114724944771795730637837180223498),(1565,10671595659),(1567,1139543212312625357),(1568,19109822912281631034617071769791774734),(1569,12507189738243388162054),(1570,7505070978810781986970028349177906),(1571,1657386792527667271),(1572,911196410293036462894704099358),(1573,94906506713487256108621874),(1574,911200040096166688525549699102),(1575,10551785325185745502233),(1576,6899902032168378056819),(1577,309521584070549423607439925273),(1578,12322906976431257542670),(1579,4169428079254035374094),(1580,70730646931632084994351118),(1581,5801279234161443803774831741747232),(1582,1139544860908806301),(1583,130306826453197),(1584,1085494515534741673),(1585,9298240006267967471818),(1586,10551749296938616569873),(1587,62266394973562410019053594),(1588,16617195862012337906097615151594356742),(1589,50031738830877),(1590,1657386792527716369),(1591,76473450479738995382894798),(1592,534850549461060152197859377286),(1593,12282224775),(1594,2535581007851665260734022372622370),(1595,120960976511003),(1596,76171182131347190535807180),(1597,86871888822305),(1598,12765709898993713274909),(1599,1085492869287575764),(1600,132506453770452),(1601,139096274247709),(1602,1134992876326101023),(1603,4243233054552609906714),(1604,1080950781652107297),(1605,109412029912708484048838735),(1606,307042983687456028022492430370),(1607,6937153602761000499104040775565334),(1608,5829873738865894187050),(1609,594280738806936846278479700010),(1610,132506990485703),(1611,132506990485680),(1612,122106119917489475364913186),(1613,481918149437284378),(1614,1657386792527724591),(1615,129207046324394),(1616,1504253408134668358),(1617,130305953980587),(1618,1139544862318485692),(1619,8486322008206566809616),(1620,950359589014364275),(1621,69521277926230652866912298),(1622,1630361895557636173),(1623,13318999609771288756258),(1624,303),(1625,70730646787462470421659686),(1626,14351810109017361276934),(1627,108203325485551235583762470),(1628,7464223873909382567507512227364898),(1629,1139543212648243401),(1630,886401642377635721902182555727),(1631,7261682063565781206096727329161263),(1632,13490135185),(1633,990463861641951598581708652594),(1634,131953610391664),(1635,8412701696994047139994),(1636,1491096),(1637,1040445877025063113),(1638,15089945614031377539106),(1639,13208413748962376736809),(1640,10551929453568162258958),(1641,34458075451054093767082002),(1642,7600878300365559554063),(1643,4612095878432226017311),(1645,9298244509318241714379),(1646,9335137998015148269772),(1647,118211460325577),(1648,13624402059),(1649,1302675),(1650,86441553801713007995387935),(1651,1338782651207984607975840436797446),(1654,127007486197895),(1655,1441214007192444960),(1656,1067478470241149130),(1657,8117553800061971415155),(1658,114363102470279),(1659,12618090910408166268950),(1660,86441406191725022686732313),(1661,117661704511640),(1662,1058448728716075162),(1663,100615985512595),(1664,1135007165749575709),(1665,8043618172539943247899),(1666,11812593707),(1668,208915598639157),(1669,14315123789751940145186),(1670,122407096840658888262115334),(1671,125359158263965),(1672,1026939476256555165),(1673,13429788193594314203180),(1674,14905419600110645796898),(1675,102816485294234),(1676,819754099772031030),(1677,995408229805039670),(1678,1049465718582927530),(1679,139103053611036),(1680,981904030141407378),(1681,1035927981598785670),(1682,139102986346675),(1683,109413152407687),(1684,120960977551507),(1685,12550660253),(1686,542281213413427157804422217866),(1689,8670987648019868237962),(1690,14765645969),(1691,1026934525031293073),(1692,1139532215182671905),(1693,109413622153383),(1695,103366643761299),(1697,6899875013319594303622),(1702,1139543212312354989),(1703,132502896582791),(1704,1950085030084952078),(1705,100617059377297),(1706,98416425255046),(1707,70730646787499311108415622),(1708,120410952949907),(1711,96217066455174),(1713,118210050646163),(1714,1026919682631098536),(1715,1026941125456904346),(1716,14698143883),(1717,1666447868322136114),(1718,2089335797133173826439968242941962),(1719,14430109849),(1720,111829918476942290041921591),(1722,129204025663563),(1723,11031603344631304355874),(1726,29922832695026112912244742),(1727,8855139785649448001595),(1728,76171182131347188388020378),(1729,1022419930287661190),(1730,120410684514451),(1731,716156463526002742),(1732,927827290380279867),(1734,7600900817820719300686),(1735,963870386017198219),(1736,117657945710678),(1737,1135039612953682121),(1739,927840490828922958),(1740,14630469687),(1741,8855274911783164182555),(1742,842269349062525062),(1744,9335092958170114031823),(1746,1058472370632253579),(1747,1049465171377447046),(1749,1035947225669755014),(1750,1080994218401956011),(1751,163425616307353245215308726278),(1753,120407194804371),(1754,91282754745888277596069930),(1755,8412539555311223431340),(1756,463919145969901590),(1757,1058449279075737739),(1758,132503701938349),(1760,810742502202261534),(1761,837765749569536138),(1763,9298244509318241452204),(1765,963886882651299986),(1766,102816082665626),(1767,9335137998015349260457),(1769,827014676003959742973000204302),(1770,118208171581587),(1771,62126433886240),(1775,846820507706706249576388157522),(1776,8634112154473641828406),(1777,2028466291749516073564784185065478),(1778,9335151511563211866284),(1779,1139513522210095274),(1780,71032730812578761746538634),(1781,11208482951),(1782,1058470170803527855),(1783,1135028616763613340),(1784,138553096478876),(1785,1288072926217846801),(1786,564566551271195428713596698780),(1787,127005405601927),(1788,96768768680071),(1790,819742003264143393),(1791,125358554357905),(1792,96768768532615),(1793,8892141388779454971934),(1795,8634058098081557733406),(1797,824252750724522122),(1798,1085492868750647441),(1799,990912328639144093),(1800,13355929156955920621615),(1801,12765664863547799822362),(1803,129207314809039),(1804,13893189777),(1805,837753099548024890),(1806,9335133469124001595504),(1807,131957033410728),(1808,5608467799828595417175),(1809,76171219020333935337275560),(1811,9298212975317508284491),(1813,129204428857483),(1814,16174882969),(1815,1085482419764977679),(1816,127004197142558),(1817,15637799081),(1818,1053962173465305226),(1821,125359023693978),(1822,125358755676364),(1823,981863889644036127),(1824,1139541005906608234),(1826,16980517071),(1828,129207314800785),(1829,13208386729564038815782),(1830,1058471271456170138),(1831,130305752514731),(1832,76171219020333934464827560),(1833,11812593703),(1834,224308023345251),(1835,16175112368),(1836,9298194954321929101383),(1837,6973693518111499796614),(1838,72846488521905530851418279),(1839,100615985537171),(1840,70730646931632093517660294),(1841,70730646913613844503167147),(1842,96768768565387),(1843,761937),(1844,1135033558256984169),(1845,100615985512601),(1846,14462490573459618586630),(1848,824254949747777674),(1849,563012079787966481),(1850,114852565094406981922807837),(1855,98967590600824),(1856,9298122849998177460310),(1857,8855473083357954695207),(1858,13355924648408021327914),(1859,1035945026109628550),(1860,8043492070650799120522),(1862,4612208486017445126173),(1863,103366643605651),(1865,139104060399804),(1866,1026942225639727261),(1867,86871888756769),(1869,124806650757288),(1870,8412557571359201657000),(1871,1026919682631073959),(1873,981870489063325789),(1874,247606446115881703097323814922),(1875,819723859510845494),(1877,65893947393870761792094364),(1879,500184299868763656465291255862),(1880,8043618185727237677083),(1883,14020088508102268911645),(1884,132502896590993),(1885,68916852234211894783967389),(1888,103367622207080622914215958),(1891,9335137998015349252265),(1892,2028374673607142817089751238328326),(1893,120410617364555),(1894,8486430102296889712670),(1895,4192710258614144095408718211193115768867061794),(1896,1139513522210095258),(1897,8486430115490425069607),(1898,196819494387753),(1899,6715317454403549782043),(1902,8633913996085943459883),(1903,8633913992795529773191),(1904,711654509138894875),(1906,7896044219949998620695),(1907,963870386016215063),(1908,810742502202146832),(1909,1035926881885814886),(1910,1035927977906790439),(1911,1085495067438088337),(1912,28455182449),(1913,100949106358957323512569887),(1914,3367548648892260790728930442054176270729756678),(1915,8634062628076712550547),(1917,222109200908327),(1918,1139543212648104124),(1919,10551893412126692392977),(1920,17594266599438),(1921,14630977626),(1922,86871620132894),(1923,1026942225639252121),(1924,8855373999772133367948),(1925,1035914785915191329),(1926,76472675635408810423017624),(1928,1711436585126035516),(1929,581900130816564151434351984796),(1930,12482723895),(1931,12214992912),(1933,14765654105),(1934,747805852612901954708832616486),(1935,1058470171944280203),(1936,50180425894264476946820393908281098274),(1938,87421711753363),(1939,1058466873409659027),(1940,117570471193471488694116358),(1941,132506923524303),(1942,132506990280849),(1943,1085496716705767594),(1944,1085496717511073962),(1945,14497210513),(1946,11806997171144266997792),(1947,125358822367377),(1948,125354862911633),(1949,14362001441),(1950,96723363809133163582980128),(1952,8855419025868774957083),(1953,117570471175457090184601610),(1955,1288055334031769617),(1956,8892123369431062618246),(1959,1026941675816779983),(1960,921139219441970303187357696050),(1962,132507057750193),(1963,125359090770065),(1965,563012079788089376),(1966,891425031574052344718489354278),(1968,71031291808897980798419078),(1970,10603651102),(1971,12215107614),(1972,6288294709540321106910483858055195),(1974,4125806661722910743014263376384913609589063714),(1975,122406174417886809864421391),(1976,8634112156672665083962),(1977,1139543212648169648),(1979,16175038609),(1980,1085486268056567841),(1981,132506722099376),(1983,824242854582894622),(1984,8670996659618042208395),(1985,129206173704365),(1987,111829881547431942942285874),(1990,13429788193594314154028),(1991,114363102445643),(1992,33067857343278268256500813882572209388418291269666),(1993,1010267275345448851108805279782),(1995,8043744286519219970071),(1997,4612167953620597465117),(1998,12027736552154121953286),(1999,981871590655615111),(2001,1080950782457413665),(2002,923324245609709713),(2003,13208332681419566997542),(2004,16616688715104353277841031299877453839),(2005,6973711525362110013470),(2006,8855491110951476633678),(2007,7896057746692873887830),(2008,100067639132328),(2009,810742502202245148),(2010,1139540462795194525),(2011,1080962878159519856),(2012,111829881506892948957519927),(2013,9298244509318241558704),(2014,111230030877649032968880176),(2015,108203104088588605979025455),(2017,8855491099955487432747),(2018,8855364976073895190575),(2019,981883686357368922),(2020,684613119896707095),(2021,8855473096552094556231),(2022,981886981401468955),(2024,9298240005716868702286),(2026,9298140900131283918875),(2027,9298212957725321977899),(2028,12281905238),(2029,1058470170803527819),(2030,8855491099951259574315),(2031,8707921672962785812686),(2033,8670987639219748421766),(2034,846820508149126327687409426454),(2035,927820696128970767),(2036,125358218354833),(2037,100617260548135),(2038,64683139808148346313629711),(2041,117661704454296),(2042,8855401038963962740880),(2043,4026925088),(2045,8855148809893817745441),(2048,886437612163975312065207517214),(2049,5801338663746843266007961497813024),(2052,827013467077969007503118884911),(2054,842273747645841542),(2055,8486466127797655748697),(2057,247610677356250354299502420008),(2058,11584825526706189361181),(2060,1414224295265525810),(2062,981871590654828571),(2063,11812552750),(2064,1360149213027319846),(2067,12483747926),(2068,9335137990317962666160),(2069,842260551895662620),(2070,792726998207307791),(2072,1139531116342124698),(2073,91277847448039477437923375),(2074,1139532216457429020),(2075,842260551895662712),(2076,716158662213681272),(2078,132505044082827),(2079,1085468127255675049),(2080,2312442299146564760276648040136722),(2081,990878239617548315),(2082,856725236946700783730016108570),(2083,109412029908202684592807978),(2084,132505044304017),(2085,125358285848733),(2087,1292580927314640918),(2088,12618036865013211848726),(2089,12322785372643577421855),(2091,10551803340134145040398),(2092,963857191877664907),(2093,2028471242300489109506482273075206),(2100,2535600816101810032318700660940834),(2101,534855084482648927517646463110),(2103,1085497268005109960),(2105,132506654728361),(2106,85769960300575),(2108,8671005645374336917638),(2109,936862532618076299),(2110,9335137998015148032176),(2111,1504317188130594886),(2112,12765664862997775466522),(2113,1053908291220725859),(2114,995415378242396298),(2115,579422739617679909790434885779),(2117,16175112399),(2118,10201726992),(2119,12766061192959392145434),(2120,413),(2122,11409866798),(2123,13208337187768711700553),(2125,420),(2126,14315231909132372639788),(2127,12618117929806504124441),(2128,15053083657681976754216),(2129,32438948806682),(2130,416),(2131,347),(2132,371),(2133,517972787932577842),(2134,428),(2135,1288077324264357913),(2136,1932092074401251350),(2137,563013732679901244),(2138,63779392733266),(2139,343),(2141,927827290380050463),(2143,8892357563211104788655),(2144,175925887369248),(2145,335),(2147,132506453254297),(2148,287),(2149,17594266632214),(2150,8117274542246364078220),(2151,131953543487662),(2152,8855419042361449373723),(2153,2213825479221526577166),(2155,139103522988177),(2156,127005338452103),(2157,13577871057889954422845),(2158,12683968544),(2159,1139535512979595432),(2161,432),(2162,68915745429563624255717533),(2163,104576326629737570555781146),(2164,7018293144695921571928420030791706),(2165,277331515939638287204440408098),(2169,58830449360938),(2171,123314603015258981840576578),(2173,8892357585203753509068),(2174,28723617905),(2175,1053969871657287846),(2176,8892389116447922110639),(2177,14905446625006609326090),(2178,26391433527334),(2179,846853145309220564801958363154),(2181,1058470171138973835),(2182,7969898747490334834823),(2183,1139543212648169641),(2184,16980246685),(2185,129205167055017),(2186,9335137998015349202993),(2187,12322780866295170981919),(2191,103367400792108542871592982),(2193,8486213898727913283599),(2196,708177871660773688811612012558),(2197,116562259484750),(2198,12322933991431280402446),(2200,8634058125025498710151),(2201,120960239345863),(2202,1035945575999660166),(2203,8670902060383414247575),(2205,1035945575932190859),(2206,12618523262569463603279),(2207,76168156315814517358854174),(2208,76473450448209949297893580),(2210,100615985512583),(2213,6774919088359793276237139554197518),(2214,1540350375411367958),(2216,8043708259925788049435),(2217,129204428857517),(2219,34456821090471478885957638),(2220,1085453831522942992),(2221,12483739706),(2223,1080950781651591198),(2224,8855364983772758269967),(2225,16912449591),(2226,12618036865563303231567),(2227,8892393619498666221776),(2228,517946396431958042),(2229,132505111077017),(2230,8486322015906839584791),(2231,111230030877629241759285296),(2232,262473513392673069347169959946),(2234,10604445726),(2235,1085453831523016735),(2236,9334903784441547784225),(2237,125359023939741),(2238,995414279200120968),(2239,100065222074399),(2240,8892393618396671246511),(2241,14295883921),(2245,9298194903193631940710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a6487917d1bfd 0x26c0948459013d 0x71c432883f1eae 0x26e4938889038a) (w 0x167a094cfa51749 0x35606a818d1bfe 0x6364938f390135 0x343c03480990a6d)) (q (w 0x17ac224403f807e 0x24c460486b71256 0x281423982bb08a6 0x24b407c8ba50a5e) (w 0x249c86385a10b46 0x20fc04d84391266 0x101409a4099831a 0x249c68785311456))) (q (q (w 0x233204cc0990136 0x26c04c80cd142a 0x26461d809a8133 0x4b204cc18d1bfa) (w 0x1a60348ba501aa 0x332204cc0991991 0x5204dc9271e72 0x35604c88ab01d2)) (q (w 0x22aa0c6c6bb01d1 0x2332224c8ff035a 0x332450a8c3b1e4a 0x24a44e08dd289d3) (w 0x2abc495453798ae 0x23fc48d86270c52 0x2494036879f1532 0x22ac04c891d1196)))) (q (q (q (w 0x172e49684e90bd6 0x3a9c2e5809b107d 0x24cc49489ad1262 0x16822e5c0f90f6a) (w 0x3e449385cb13ee 0x3bfc863818c8b97 0x264493809b107e 0x1c5448f85cb1156)) (q (w 0x339a2fac4e9215a 0x7d433d86810612 0x7c29f8d0d0f96 0x315423080a90296) (w 0x3bfc60c912d142e 0x2474465883f10f6 0x1e9438a891f0132 0x11f484d87fd215a))) (q (q (w 0x24b404d891f107e 0x13a445589230bea 0x16722e5c5cb0b92 0x17d62e5857301f2) (w 0x21ec60c8c7708c1 0x13a44558099107e 0x1e9438a8573123e 0x11cc2e590ad0136)) (q (w 0x121c5a345cb8bea 0x172e2e580f9124e 0x172e2e580f90b49 0x33243698f0706f5) (w 0x172c57345f5924e 0x1d8c09b8e3a8d6f 0x247c04c892713e6 0x17d404d887b107e))))) (q (q (q (q (w 0x1ade35b84e91156 0x4444394c4530dd1 0x114c29b4763872e 0x168c4968473140a) (w 0x29b4297883f218e 0x17d443d891f0a56 0x2e945748a391156 0x1adc493917b1246)) (q (w 0x26c2d084e90b96 0x14de49390c688a7 0x374c230840d0b5d 0x2ba44128a391252) (w 0x21ec1d5847d14da 0x14dc49685f5123e 0x22ac22985870b0a 0x248c04d883f09d2))) (q (q (w 0x172c35b892722f6 0x7c4343409b9992 0x13a664188a088a7 0x2bca29bc5830781) (w 0x2f722d7c1f111da 0x40cc4d745f5895a 0x1e453446b7928e 0x1f5e5b385d28f17)) (q (w 0x2eaa412c0f52195 0xc7c7a848ed86ea 0x1d0c38788030fba 0x263218fc333066a) (w 0x81247fc8a10286 0x2b52487c1bd027a 0xcd456a49c1879e 0x2b524f9c2db05ca)))) (q (q (q (w 0x1a0419983350966 0x16ec1d483cf13e6 0x3efc1008e850bae 0x426c3fe87d30b52) (w 0x26ba4f9cae90fc6 0x2b8c4f989f78672 0x333c4e089fe93e7 0x27062d482011d0a)) (q (w 0x262502c9571841 0x71444b4ae78d7e 0x15c0d9487390e6 0x10246ff806f013e) (w 0x54463d88731526 0x15fc2c18873149e 0x71c7d940578b0e 0x10405a406f9dd2))) (q (q (w 0x1bc0f685370a62 0x13a2020c57f00ae 0x414037c4390672 0x14c451584050266) (w 0x1042bf81f30a6e 0x101405a404180ae 0x7c429b85311456 0x15fc02b804103de)) (q (w 0x330469c40419d2e 0xa4a05ac04100ae 0x3d0c38381f90556 0x285481b44398342) (w 0x42d229bc1b10672 0x425a2bfc4a709ba 0x1aec53643f587ea 0x29041d18b3490e7)))))) (q (q (q (q (q (w 0x12b43dc4b0ba14a 0x131e27184c6968f 0x3db2604c1691435 0x5944064c2b86e6) (w 0x20341c88fb0901b 0x83c10b8c0903ae 0x30f639c8c378d7a 0x420440484111191)) (q (w 0x4dc0b28a7f18af 0xce40d64165a14e 0x439c4c64c778d7a 0x1fac566813702da) (w 0x42946648a8d14fa 0x302463b896b136e 0x2b3635e8a6d187a 0x179c33482311c3d))) (q (q (w 0x3672118cabd07c6 0xa7c566823119c6 0x30dc61e85ad0542 0x85c1184acd80e6) (w 0x16b46718d5f1bee 0x17da118c6bd1812 0x43643b885e12202 0x8c435e82550e72)) (q (w 0x1dc685890ac8463 0x302614e83610365 0x40c0d9816903cd 0x332404c853714fa) (w 0xdbc60482a31fee 0x14dc695839e8a6f 0x5960b281b28a6f 0x36ec40690d903ad)))) (q (q (q (w 0x75a604c2550e72 0x20363b78217101a 0x29b4664810302c9 0x59615082531812) (w 0x6d2604c4111319 0x8c429b880d02ca 0x1cc35e8165959a 0x59c0b588d08463)) (q (w 0x20362b28e128a6f 0x2b365ac8a712149 0x25846018c1f132d 0x260c2e283bd0b82) (w 0x30de2b88a6296b3 0x206c2b9838b112d 0x24f244bc55b1346 0x2a4458d8aed069e))) (q (q (w 0x1ff444b8983095a 0x2a8c40d909b06de 0x7c40f688fd1346 0x2a9a44bc55b03e6) (w 0x225e44b8aa78d72 0x225c4b986bf0fbd 0x2f7c5cc47df9346 0x35c449e82311b82)) (q (w 0x7c40f681f3095a 0x8c618e84f70d82 0x2adc28e851f0dbd 0x42945748a0114e2) (w 0x1afc5518eeb11b6 0x2a5c49386b90d7a 0x268c4a788e10b6e 0x7cc0f881ed11fa))))) (q (q (q (q (w 0x244c206845e912f 0x2ba45ac83cb1472 0x7cc35c86bd1dd6 0x1f7c1df81f103da) (w 0x17142e1866b08e6 0x225c4cd908b12c2 0x7ec57b48e189ee 0x7b40f98b5916f2)) (q (w 0x170c335847303e2 0x2ba451c89610b8a 0xf0c30e807283f7 0x1884230845f00fa) (w 0x17044898887081a 0x11cc2e283bf077a 0x265a30ec6b512c2 0x260c60182310fe2))) (q (q (w 0x264c35a8aa30c3a 0x1ecc3fe8a3903f6 0xef42e0909b15d2 0x1f7c0f981f103da) (w 0x127c42684731cae 0x25842e285c30cd6 0x13dc44b899b2116 0x1ca0fdc8e1124e)) (q (w 0x2bdc49e82319422 0x8d423082c9141a 0x308c3108c03081a 0x25842e283bd0b82) (w 0x3bac35f89270756 0x7cc0f681f10d76 0x2ba451c90e30ebe 0x27041188af68593)))) (q (q (q (w 0x2ebc49e898318aa 0x128c05982db05c6 0x265c2d490b50cfa 0x1ff43f08a390592) (w 0x426c8528ae90fa6 0xeac4938eeb1546 0x7ec4b986bf0d76 0x422c23982a312c2)) (q (w 0x266c3358e57093e 0x7b40f987df112e 0x170c2db83bd03e2 0x7ee4d1894f0b8a) (w 0x24f450889f300e5 0x1aec45c8143124e 0x25cc5dc85910d7e 0x1ee485284ad151a))) (q (q (w 0x298c2ad83b91a3e 0x265c0fd8c371306 0x198415d884c8593 0xf0c23784732256) (w 0x3bac2d485eb17e2 0x7c40f681f30d76 0x426c3e989a3077e 0x422c4cd8ae9156e)) (q (w 0xefe4cb82c912c2 0x213402082bb2181 0x12b42a0840d1c32 0x1e1454683bf11b6) (w 0x422c4cd90e3214a 0x7b40f982c912c2 0x1b941b7858703e2 0x298c2ad85c50b8e))))))) (q (q (q (q (q (q (w 0xb260fd8c371306 0x15c05a8e6b1f61 0x2abc1b080731bae 0x422c484899b127a) (w 0x1884601840d046a 0x17040f982c91846 0x347c1de81f103da 0x1b941b785870772)) (q (w 0x298c2ad85c50b8e 0x2a9c0fd8c371306 0x7c63148b6483db 0x196a0f9c2690491) (w 0x15cc70741fb88e6 0xee628d86ca8593 0x435a158c2b10f15 0x3dfc59243bd83da))) (q (q (w 0x22fc8af913e877f 0x295424684cf0d52 0x11c4237842908e6 0x133a2dbc1ed117a) (w 0x16da2e0c6b909be 0x426c3d9850b0786 0x37c25188b31b4a 0x141c28d8f330182)) (q (w 0x22cc7bf909b0f66 0x141a2dbc0df0946 0x16dc82c83bf216e 0x1af445984a301be) (w 0x11cc32f43bf8a2a 0x141c2478fec8b6f 0x1cc780909b0f66 0x2bac0c48b0f059e)))) (q (q (q (w 0x128c06f811900b2 0x46628a83bf0182 0x1e5c0368a1d0021 0x357c039877b039a) (w 0xefc06081190212 0x73626786b88233 0x46628a81190182 0x3cdc2478a5f1a41)) (q (w 0x7b40608c7b0e12 0x120c69b8010899f 0x4640e084cf0212 0x7b428a83bf0182) (w 0x30428a81cc8233 0x7342148470839b 0x128c3b841198232 0x37c2e081890786))) (q (q (w 0x73608c85130182 0xf0c2518771146d 0x464289802d039a 0x12f208cc0df0182) (w 0x4845758a550d82 0x7360f681190182 0x46c0e687231579 0x7b408c80c10242)) (q (w 0x960128134839b 0x9209acf471e2d 0x3484264812109ce 0x46408d81cd0182) (w 0x27d415040258a2a 0x26fc7eb89d68233 0x12e452a846e8237 0x2fd452a412183da))))) (q (q (q (q (w 0x34821dfc1ed039b 0x28ac2d285a30ff2 0x2bac0f680c1023a 0x372a08ec3bf0a2a) (w 0x454060859d09c6 0x372a1dfc025023a 0x45406083bf09c2 0x3fda012c025023a)) (q (w 0x7340124115953e 0x25a46a8402583da 0x244a08ed10521c6 0xf020e6c3bb084a) (w 0x7b452643bf83da 0x10960f68a4e8783 0x2c72264c1ed14dd 0x7b452a44cf83da))) (q (q (w 0x144e0f68b6889c7 0x2e922e0c1ed1701 0x7b400745c383da 0x260f68008801f) (w 0x33722e2c1ed1821 0x7b448145c783da 0x18860f68c808c3b 0x344206dc1ed01b5)) (q (w 0x7b46b3465b83da 0x1dee0f68b3a8e47 0x2c223c5c1ed1631 0x7b46ff479783da) (w 0x1f7e0f68c7e8f73 0x2bfa426c1ed1491 0x7b45a2489783da 0x236e0f68e9c9173)))) (q (q (q (w 0x2cda470c1ed1cb9 0x7b42c5490383da 0x24260f68f568b17 0x3592489c1ed1e71) (w 0x7b4663492783da 0x253e0f68bcc927b 0x3a523fcc1ed0ff1 0x7b4687496183da)) (q (w 0x25ce0f68e0c92d3 0x37d2006c1ed0019 0x7b483e498383da 0x265e0f68a929327) (w 0x12024cdc1ed1e6d 0x7b45bd448183da 0x27060f68eba9347 0x431a4f9c1ed21c9))) (q (q (w 0x7b471e4a1d83da 0x29360f68fe89493 0x2d7a527c1ed1c75 0x7b42424a5583da) (w 0x12260f68488890b 0x3e02531c1ed185d 0x7b45b64a6f83da 0x2a5e0f68db69527)) (q (w 0x13aa551c1ed1d3d 0x7b45fc44eb83da 0x24660f68918954f 0x33c2575c1ed2281) (w 0x7b48bd4af783da 0x24460f6891095ff 0x3932584c1ed217d 0x7b404b4b0f83da)))))) (q (q (q (q (q (w 0x9c60f68270812f 0x3d3a58cc1ed16dd 0x7b48c04b1b83da 0x2cde0f6904a963b) (w 0x19da369c1ed0da5 0x7b4033467783da 0x165e0f6859680cf 0x1f1a351c1ed0d45)) (q (w 0x7b420047c783da 0x11660f684588803 0x2ad23a0c1ed0e81 0x7b413c4ab583da) (w 0x153e0f6854e84f3 0x19d2343c1ed0d0d 0x7b46d0467583da 0xece0f683b29677))) (q (q (w 0x4a22a9c1ed0aa5 0x7b401f412983da 0x1a60f68068807f 0x43ea1bdc1ed06f5) (w 0x7b45ae4b4583da 0x2c462184b683db 0xf2c6dc877109a6 0x3c04865804b010e)) (q (w 0x118e4808462896f 0x2562269c0631d2d 0x24dc4f249018672 0x430c2324b5986ee) (w 0x2d7e64a906e96bb 0x2da648086b91239 0xedc2b88cbb0fbd 0x2dbe59d859c96db)))) (q (q (q (w 0x2dee48086bf1239 0x240648086bd1239 0x2d3248ec3752029 0x1b0c4e44b818ff2) (w 0x426c3db87d30a0a 0x252c4ac90ad216a 0xea4480895116f6 0xea65b483ad075e)) (q (w 0x1d8c2d18a1d0941 0x161c5c783bd0782 0x2040a581a6875b 0x21ac857895a875f) (w 0x258c6f9884e8a0b 0x1d8e10a89428d87 0x385a480c5730b3d 0x1d2e63c84270e96))) (q (q (w 0x23243d68d5f14f1 0x25468918ed29297 0x324accd2505f9 0x9548898dcd1a2e) (w 0x29e62a686e89393 0x2da663d80970e11 0x3344193804b22ad 0xea4245876d102a)) (q (w 0xf7c4188a6c96f7 0x103469443df8786 0x32325d2c5a921e6 0x2ee613682af0552) (w 0x2f36848877d1e69 0x73c191892517c1 0x438c56880890526 0x2f7e1d48ae914a6))))) (q (q (q (q (w 0x33044848d1b077d 0x43dc5568bf589a2 0x24a43878a0b0bd6 0x3bb41328339124a) (w 0xa4c14881cf043e 0xc2c5748a53156e 0x332458182af179a 0x2fd43c7421f8752)) (q (w 0x282c0f0847508f2 0x24c4494826f068a 0x2adc465892522de 0x332418582af15d2) (w 0x34ac1e34bf58752 0x27147ad86fd128e 0x2fd419c8cc9077a 0x3d9c10f807d1e2e))) (q (q (w 0x42443be82af17be 0x87e5c28b03179a 0xea40d48c250349 0x25e407a80d297eb) (w 0x17441f786ca97f3 0x31bc4e345f18be2 0x96612c8b109807 0x1e22608cca3062d)) (q (w 0x15042a3804b1942 0x147c28e8b2f164e 0x239a3c4c3a9095a 0x2c9e0e781d51f4e) (w 0x30e2138cc0304e1 0x236c6f34b2f8752 0x430c8294c238012 0x334295812e984b)))) (q (q (q (w 0xe4c1288b52985f 0x6ec1de8852986f 0x6ee44e88bf1ff6 0x415a61cc28920ad) (w 0xb7413182231f52 0x1dcc40e83870e2a 0x266447790ad2196 0x24bc44e8943117e)) (q (w 0x1ae41c3c3a91f46 0x5bc0b38137014a 0xcec4de4c3d82ba 0x3c402686ff0e0e) (w 0x26fc0dd90cb20ae 0x1c541be838106f2 0xb8c856877322d2 0x4dc4cc88ef014a))) (q (q (w 0x5bc4a18167117e 0x30f4496815d113a 0x20944bc41bb8752 0x59c45f81370756) (w 0x29c0dd8c3d125a 0x5760ae81670376 0x59e86583210ee5 0x2e120ddc215159d)) (q (w 0x5fc4de433b8d72 0x15cc196889d137e 0x5744a185550ab6 0x2e121bcc33b018e) (w 0x366c1c3437d8d7e 0x21e261ec0a5070f 0x2956496833714aa 0x3e8a621c2c91139)))))))) (q (q (q (q (q (q (q (w 0x2e452a4c558592 0x5745d082f51642 0xde4003800b1aaa 0x3d478040b9818e) (w 0x2e6a1bcc8bf22c2 0x406252ac3d909c6 0x200431183810e2e 0x1a0444e8827137e)) (q (w 0x169c49e83bf0992 0x250c005819714aa 0x152425f84a30676 0x1524391480182ba) (w 0x6ea49ec15d0a93 0xe1a0ddc00b05ea 0x5740528cff0ae6 0x2d442aa81bb0676))) (q (q (w 0x35fc4df4a5582ba 0x11ba06dc79701b6 0xedc5cdc3d909c6 0x250c0ae855501b6) (w 0x1b4437689be81b7 0x1a4c20686170c4e 0x128c49e8bdd0aae 0x2ba41b787e301b6)) (q (w 0x5744d98fc3167e 0x1cc19d894305c6 0x2d4435d880081b7 0xb8c0ae80db1e4e) (w 0x26aa06dc33b1286 0x16a40fb84030bce 0xf0c340832708de 0x426c3b88ad90e22)))) (q (q (q (w 0x25e425180f5214a 0x3040db88bf0986 0x57458785ad1366 0x42ac4d546d18676) (w 0x128c368892d0d7a 0xcec0ae8b0f1366 0x1b4625f841f077e 0xa8c04581c11fed)) (q (w 0xd344ff829d0036 0x2e4c0fb82350486 0x1af43b189ab15de 0x23bc052800b0376) (w 0x6dc45f828508b6 0x57458789b30182 0xea4368840d0676 0x2e4c5cd89aa8117))) (q (q (w 0x250c1b68243846a 0x1b44045892d05c6 0x12fc206841f077e 0x57458789b3018e) (w 0x5742a485570676 0x152436885568117 0x90c1df429d82ba 0x155c60e836d081a)) (q (w 0x31c25f82e31286 0x2c3c4d985490986 0x90e14e833b02ba 0xf0c644848508dd) (w 0xd4c38a89ff034e 0x2bbc5d290ad03ee 0x1af410a87631356 0x26cc14e8243125a))))) (q (q (q (q (w 0xcec0058b0f0a92 0x5740db88bf097e 0x26f2045c08b0182 0x3224780424394c2) (w 0x5745878c1a853b 0x29a44d543538116 0xd4c045807301b6 0x1cc6c282d081b7)) (q (w 0x32c450c42d18116 0x1b4603985499366 0x65c06d82fb1359 0x1cc0058b570da2) (w 0xcec1a989430116 0x2b24882408b85a2 0xea45748a5315be 0x361452f838681b7))) (q (q (w 0x12fc0458485014a 0x21e2045c33b06a6 0x29544964197866e 0xda2045c08b1706) (w 0x324a168c15d0172 0x1aec35f836d046a 0xbee045896702ba 0x33413985711641)) (q (w 0xbec4bc8cf910f2 0x2b4406f80c9062a 0x42b438a82d1117e 0xbee0ae808b12ce) (w 0x13c40c78a7d01b9 0x37657c80c9062a 0x37470580fd1989 0xb4400582fb1686)))) (q (q (q (w 0x71462140dd82ba 0x29f462a418f90f2 0x1ca06ec0dd031e 0x22c00580dd1a5a) (w 0x3e8c66840dd82ba 0x4a4096418f925a 0x7a40f5815d073e 0x3041de803d807a)) (q (w 0x21e487189550176 0x22fc16891610f62 0x130c4bc8cfd00e6 0x259c856871501ba) (w 0x63a094c15d0116 0xb440038e5b071e 0x37426189790182 0x458445f90ad0e2a))) (q (q (w 0xdb2096c08b00e6 0x4a40968fb704a2 0x9ca094c15d19fa 0x185a0c7c1ef0726) (w 0x1d8422e862f04c6 0xa147808eff0446 0xe3c0968fa31e7a 0x26fc0c78fb70602)) (q (w 0xb444cc88ef1c3a 0x1f8c38a90910efa 0x3d428589b315d2 0x22fc09481bb125a) (w 0x37426189790946 0x22c4b390ad0f6e 0x83c59e412d82ba 0xde477f807310a6)))))) (q (q (q (q (q (w 0x3d4856871512ce 0xf40cb418f917e 0x63c7d18c89072e 0x3d42858fcb025a) (w 0x22fc09481bb125a 0x2ec06084a305a2 0x1edc06e84c312f2 0x6c40ae808b215a)) (q (w 0x2e40ae80dd0182 0x22e2d489b2807b 0x5740528a4f070d 0x1a205cc03d0676) (w 0x29ec05c403f807e 0xd1c4de406982ba 0x331432680b88177 0x14c44b4406980d2))) (q (q (w 0x30607e81b48173 0x117c06ec53922c9 0x3f2c85687a50f6e 0x118a07ec9671356) (w 0x21e2094d0ad0f4a 0x3f2a05dc0c10176 0x1edc67b85090d6a 0x24b2096c989215a)) (q (w 0x11cc094415d8d72 0x65e03d829c831f 0x22fc07a837b12ce 0x6ee05d8acb10a6) (w 0x170c2c286d30259 0x3d403481bb0a36 0x22fc19b88791596 0xcdc43c89130176)))) (q (q (q (w 0x2e605c86d2825b 0x5720ddc07b142d 0x2e41bd412d825a 0x2e40dd89668173) (w 0x299443c891310a6 0x1afc4bc812d137a 0x262405d88bf21a2 0x26f20aec94300d2)) (q (w 0x21e44c480d30a42 0x4b403480df01fe 0x32426381928377 0x427c43c80cd007e) (w 0x1b43db8853137a 0x13dc25681bb215a 0x1cc4c4899911de 0x5740ad82f5042a))) (q (q (w 0x2ec45f812d00d2 0x1ca0aec8e90752 0x32220c9c3a900da 0x6ee0df88791226) (w 0x57605d88bf02ba 0x262428d852b17f1 0x24b405d88bf00d2 0x259a096c12d02ba)) (q (w 0x214c0cb812d06f6 0x57449680f51226 0x30ba096c0bb117e 0x4b44bc81978202) (w 0x21e40ae8b4a825b 0x90c746412d825a 0x26fc1be8979095a 0x1a445f889d1312))))) (q (q (q (q (w 0x30f20aec0bb025a 0x64a0f4c0bb025a 0xef442981e9042a 0x266447780e710f2) (w 0x2e0c4968fa3117e 0x432c0ae80bb025a 0x3e8c03488bf1e82 0x168a05dc0bb025a)) (q (w 0x23a2096ca490b06 0x2ee5c1892d0176 0x2b520aecb850d72 0xea444241938752) (w 0x90e1d4870483d3 0x1c2a001c3a90005 0xea4386429d8752 0xbd61d4875085a3))) (q (q (w 0x29d217dc3a90f1d 0xea43c8433b8752 0xde61d486fe86a7 0x15aa1bec3a90e05) (w 0xea463a445f8752 0x131e1d48d0c890b 0x35b2278c3a91b5d 0xea476745218752)) (q (w 0x160e1d48ef48ad7 0x3d0a2c2c3a91edd 0xea42fd46d18752 0x1bfe1d48f288bf7) (w 0x53a176c3a905d9 0xea45f0414f8752 0x1c161d490688e07 0x2b92385c3a915a5)))) (q (q (q (w 0xea43d3470d8752 0x1d8e1d490f68ea3 0x1b22afc3a90abd 0xea4620406d8752) (w 0x1b7e1d486de8f1f 0x1aa04ac3a90129 0xea440b406b8752 0x1e9e1d48ce68f23)) (q (w 0xaf203ac3a900e9 0xea412242bd8752 0x14061d48500848b 0x17e234fc3a90d3d) (w 0xea421c45f98752 0xea61d484b68873 0x62225bd0910ef9 0x66c68147b19f5e))) (q (q (w 0x181e0cd86069003 0x30da324c1ed0c91 0xd944a2481783de 0x596508816486cb) (w 0x69c86083510521 0x438c38a87850ebe 0x44ec27a4351a15a 0x1ae4214800b09ee)) (q (w 0x23a68bb8e96910b 0x221635e8885204d 0x1ae444286bf09bd 0x221609d881c89bf) (w 0x3fda49ec4290e45 0xaec78b49458546 0x29bc6ab49559fee 0x204417f85b30e46))))))) (q (q (q (q (q (q (w 0x284626f8429000a 0x11c42f28b310e45 0x10a40028a110e02 0x3d482788148bcb) (w 0x295640d89b69423 0x16c2148c9f1b49 0x10a45f14a75927a 0x24f41d5913a94fb)) (q (w 0x1e7431584189593 0x246c1688e1121e6 0x3784495892d1dba 0x1f8407a80ed1196) (w 0xdd41ac4acba14a 0x4dc76e88891236 0x5c4871871702c2 0x1cc53a84df127a))) (q (q (w 0x1e644ff4ad38bca 0x32fc10082d10bda 0x321c4a1893f119e 0x2504476889a8f33) (w 0x2b2c56980eb0f32 0x1c543e981a7002e 0x2b24856909b2196 0x4dc024853508b6)) (q (w 0x29f42f2807302c2 0x137c49e817114ea 0xf4400b91069597 0x29b438385fb0f56) (w 0xb8413587b70556 0x1d6c88283ab060a 0x321c8518c9b215a 0x22b445f823f0402)))) (q (q (q (w 0x22dc45288bd1176 0x29a135c5351156 0x44ec49e42ab82c2 0x1eae172832685c3) (w 0x250404282010f32 0x1db45028c21127e 0x281684d87d321c6 0x226c15386090871)) (q (w 0x2fac47589951282 0x3ac07881a10f32 0x1f4c17084f7140a 0x438c84d875f0e2e) (w 0x2b2c04c8fa31592 0x116c53a8a7d04d6 0x179403984df0092 0x5ac0b88161026e))) (q (q (w 0x123c4204049927a 0x4dc610895700f2 0x1794039846d02e2 0x2044536809901ea) (w 0x137c49e84290092 0x24f40b582aa84d7 0x169c6b5878a854f 0x1bd43fe8a6f118a)) (q (w 0x321c171909b117a 0xa9c1358881115a 0x1cc04c8a7d1f46 0x5c40b081370bca) (w 0x24f421489d102d6 0x128c603426b89be 0x169c57b90a90d02 0xb8c45e8a6f0c46))))) (q (q (q (q (w 0x4dc2f28073190e 0x10a426f88ab00b6 0x24f40b8816b115a 0x24f4024816b1c62) (w 0xaae35a8048854f 0x3b7448d8b131039 0x1324251899f1422 0x1794039800b0f16)) (q (w 0x11c41e189d1026e 0x204453682a704d6 0xaac26f84290092 0x2072155c93d02e2) (w 0x222448d89330702 0xaac41280731dba 0x5c40b081370bca 0x204453682a704d6))) (q (q (w 0x137c49e84290092 0x9ac2ef8a6e84d7 0x126214804908e2 0x7740248f271fc5) (w 0x26e2135cd290092 0xa9e47d89a50e16 0x3212155c1c110b1 0xaac2e188c51336)) (q (w 0x6fc43f42ab918a 0x13c2155c8c50556 0x1044742861304d2 0xb4e15682d285c3) (w 0x438a1c0cb671c95 0x8d440e44298e06 0x132658c85a28873 0x5560b48155153d)))) (q (q (q (w 0x1c1a26fc26319a5 0xd047fb8389068a 0x169e64788b289ef 0x18f41a38a9510fd) (w 0x251c1ed89208bbf 0x1d045ce85df138a 0x1ae416b86b1061e 0xa8c15082350662)) (q (w 0x1ce411986d5036a 0x177e109829f000e 0xf9401880351711 0x2a9a2f2c7bb076a) (w 0x8cc36a85e52306 0xa7c00380051b86 0x1ce435f8b170d7a 0x2c922f2c5df0426))) (q (q (w 0x12b44f78ee51042 0x3ef48018c5b1182 0x122c3db87bf0786 0x438c85680310fda) (w 0x393c4e880372122 0x109402b85870c4e 0xef41c186e50ab6 0x1ac418781890bca)) (q (w 0xa8419886bf0d72 0x1b540da81eb0546 0x1c0028dc30466 0x1ce42ef86bd053e) (w 0x199c7ef40378426 0xfec018430f891a 0x177e2d28ff30812 0xa7c35e89ad061e)))))) (q (q (q (q (q (w 0x84c01b86b90d7e 0x2ce430d906e8bcb 0x3a5c08a462397c6 0xa8c2f28a1d036a) (w 0xdc39c829f1716 0xc3c3118c030426 0x26b4119829f0542 0x1c01b86b90d7a)) (q (w 0x271a08ac2130e72 0x101c335430f8ae2 0x1674679861b20de 0xc433b8046880f) (w 0xa84203849907ca 0x1afc35e8b8b03d6 0x1c11981151e56 0xdc35c82130e72))) (q (q (w 0xcc4188910c808f 0x1fe42ef82130b86 0x4544e1804714c6 0x8cc01b86b90d7e) (w 0xde1098739000e 0x23ec0d2834300d5 0xdcc462887f134a 0x122c7fb863d1242)) (q (w 0x2712023c01321c6 0x11a08ac87f068e 0x44406f829f0546 0x84c39c80370212) (w 0x534527886e808f 0x21fc1bb881d026e 0x31ec8ba81bf10ce 0x4441508235008e)))) (q (q (q (w 0x84c39c80370212 0x341cc8f0c808f 0x31ec3898d53171e 0xd6a119c70900ae) (w 0x1a4c7278f03069e 0x1b9c37480152196 0x3fdc1b7863d22ea 0x169a1a1c2350b0e)) (q (w 0x42b424587b713c2 0x267c2aa835ba1c6 0x1af400390dd0dce 0x370c119834302e6) (w 0x45c0848047000a 0xa7c15180df0222 0x84c39c80370542 0x5cc2b8835a82e7))) (q (q (w 0x370c11983430d7a 0x45c0848047000a 0xa8c01b80df0222 0x84c39c82a1053e) (w 0x186c1b78a6a822f 0x11bc2388ff7090e 0xa7c15182a1022e 0x4240238233005a)) (q (w 0x1ce46e180370222 0xde35c8213000a 0x11e1aa805106ad 0x42645f81bb1f45) (w 0x3c4208bc04d0af5 0x1c1a0b9c37f09da 0x37ac6af41bb86f2 0x1c5c1d183548467))))) (q (q (q (q (w 0x2a42150c2e321c6 0xaf45b243438ab6 0xd6e1e58b5c857b 0xba21bfc53f0ee1) (w 0xcfc35343e5867e 0x3ee1be80fa880f 0x207411b823d0bf5 0xd5e871871706ae)) (q (w 0x121e42c81c31145 0x126640d856507e5 0x70e45081c310ad 0x22721bec37d0f29) (w 0x4ca276c8a307e6 0x26841ab41338a56 0xd5e19c83a3066a 0x2da22efcaef00e5))) (q (q (w 0x16822f2c5931ade 0x1c2474b852b12d2 0x10162f284050b26 0xd42f2c09718f5) (w 0x2da201ac593080a 0x42c09944058b26 0x6ba01ac035080a 0x1eb40df86db0a56)) (q (w 0x584527410b806a 0x2732085c3a70216 0x42c26183a70ae6 0x4ce2b985548217) (w 0x1ee4243881b0385 0x16942ad856d0756 0x5420b0c6db0b42 0x58429281ed0902)))) (q (q (q (w 0x6c40838133065a 0x4ce1968133153e 0x1f6404c88ed0755 0x5ac0ac86bf0a6e) (w 0x356401a8133026e 0x1f6447680988267 0x5ac0ac86bf0a6e 0x13046ac8035026e)) (q (w 0x71437841618266 0x35a46ac80350fb2 0x2e3c1d98b36835f 0x5840d78a330ae6) (w 0x42e08581330972 0x34ca099ca9f1755 0x1120b0c1dd03b2 0x11604f80a1045e))) (q (q (w 0x210204fc1532199 0x28c436d40a18392 0xd40a9c0110392 0x5420d7cc3b1baa) (w 0x4ba0d7c1af1462 0x126c3dc906b09ce 0x41c2958035091e 0x228a083c52b0b4a)) (q (w 0x2a7c0e288a11036 0x4b42d1855b12c2 0x41c36d85a50756 0x7144cd8fb28363) (w 0xd40f381e503c6 0x70c08781b48387 0x6c424a85130db6 0x262087c1af020e))))))))) (q (q (q (q (q (q (q (q (w 0x6c635f86db066e 0x144c0d88b7f20d5 0xd424a849b0f72 0x19402241b1835e) (w 0x35bc2d285290a26 0x123c0d84045806a 0x1160d7810f008a 0x321446240658bca)) (q (w 0x6be80e8baa821f 0x6bc44581bd1159 0x29c54f86bf0132 0x42c03283bd012e) (w 0x27120d8c04500cb 0x70400841998332 0x2c2c1d541c38f5a 0x13e40e08841029a))) (q (q (w 0x42e02281b10216 0xfac46287051185 0x1684250855b0b0e 0x22dc45288ad170e) (w 0x2874644852b0216 0x1140d887091d2e 0x2e474b410b95ce 0x42c24781b18e12)) (q (w 0x35bc384410b808a 0x8be0de84ec83db 0x42c022806503d9 0x1961638072808b) (w 0x2942085c4950a25 0x33c09741ed87ce 0x14ac01a81e70202 0x31440c58482819f)))) (q (q (q (w 0x1ee2097c1d905fa 0xc4c09781010aa6 0xeac66085a10b4a 0x14ac02280350d7e) (w 0x65c0e140cf819e 0x2da401a80cf1d2e 0x14ac7998e96819f 0x3a5a080cb690172)) (q (w 0x1145b483ad077a 0x33041178312825f 0x16841d58e971ef2 0x4be0978b690a56) (w 0x1d7c11a8db500e5 0x1afc8718c511436 0x4bc0af8a1d012e 0x2c0228b690756))) (q (q (w 0x3d9a067c101019e 0x54a080cf170382 0xd402280cf1ac6 0x332408380ce806b) (w 0x33c3b786bf006a 0x433c04e4035808a 0xabc214404583d6 0x90c3cd841c813b)) (q (w 0xcec3a383d4819f 0x4be0a390ca820f 0x54e00c801b13fd 0x62e028805321e5) (w 0x1ca0cbc2c100e5 0x373403941c38496 0x92e8898072845f 0xb0646e83a91309))))) (q (q (q (q (w 0x1ca189ccf71319 0x36e4785433b9392 0xf144b543d59586 0x26344db88c3138a) (w 0x248c76b90ca880b 0x39541fa441d8136 0x22d21facde305a2 0x22cc45d88b113de)) (q (w 0x120e6f680728903 0xc4a243c3a1126d 0x4302189c7b30672 0x1a43e444959856) (w 0x126e17d8efa80d3 0x1c0a260cd0b09ed 0x1496871807316ae 0x231445e84ad00b9))) (q (q (w 0x17645988d7116a 0x2904848877d16b1 0x33944a44529a14a 0x248a2a9c98f1266) (w 0x22222c9c92b078a 0x179604d8923176a 0x146c0ce83430b3d 0x42b43db838d0ee2)) (q (w 0x73c14a4343895a 0x5f4406459f83a2 0x17ee04d888882fb 0x454a311c81521d1) (w 0xb443e646a7857e 0x3f7414946b18b56 0x2e5c4d046f1852a 0x1abc0f582cc8deb)))) (q (q (q (w 0x295c4c98ca50b16 0x445473f42cd8c76 0xdbc1cc839b2182 0x188c16c42cd859a) (w 0x1af419c891a85b3 0xef448b439b928e 0x3cb22c5c931113e 0xce431d887b058e)) (q (w 0x1af40a6845b05b2 0x1c5435e858b00e6 0x42948568205151a 0x53422d8015142e) (w 0xddc59a42c78736 0x45c216cc931138a 0x324416e8223124a 0x2a7c6258ff7035e))) (q (q (w 0x245a357d0a51482 0x3ea389c09b143a 0x18344998593068e 0x1abc0d781d305ce) (w 0x543898a9f1896 0x21c040814d040a 0x66c8528a41142e 0x429452086bd05b2)) (q (w 0x6be1cd814d058e 0x1edc2ad851b0b1d 0x42b42d185a5151a 0x3cec474849f214a) (w 0x1ad40cd81af006a 0xb1e1de8cc8835f 0x287443746af90f6 0x1c4e0cd89d9037e)))))) (q (q (q (q (q (w 0x263435e83391245 0x6220d7c1af0e73 0x21023a3c0f50756 0xce448f478b877a) (w 0x3e41ef846e8f2b 0x2c0c2468b6f0a36 0x386a1efc1af0d7a 0x2e64672888b0172)) (q (w 0x12b42a985e518fa 0x1edc58186bb0312 0x42948568a8d0e2a 0xf7e0d783df0d7a) (w 0x1ad22a9ca8f08dd 0x27a436543df87be 0x19ac15185e913ca 0x1b2a3ccc6950cde))) (q (q (w 0x1e144f389e5176e 0x189c36b8823103e 0x1e6634a83770f32 0x1ce23d9cd991245) (w 0x287485d43df87be 0x1ef23ddc19b1586 0x168c1ed88670ab6 0xd479d81bf149a)) (q (w 0x66c47484910e26 0x1af404c81af0f76 0x24520d7c6b507be 0x1b4438343df8836) (w 0xdcc1b8804d0572 0x428c3868a17002a 0x24c44de82e30ee6 0x106e0a689a111ee)))) (q (q (q (w 0x1b460d786bd1709 0x1aba3dec33910f5 0x24ca3e6c3bd122e 0x207e1bb88118672) (w 0x2eac2e584991265 0x543de87cd103e 0x53420d86d1142e 0x2c0c0d786bd22b6)) (q (w 0xef442440158d7a 0x5600a87388837 0x332239cc5871a69 0x156c69a47bd8172) (w 0x33942e588888f9b 0x122c1ba86bb0312 0x62240fd0e312aa 0x1efc35d846d211e))) (q (q (w 0x24ca411c14d215a 0x123c41148ed877a 0x54368839b103e 0x5635e87b30d7a) (w 0x6bc368c19b0211 0xf341c641af802a 0x7d43e581e9053a 0x20ac44688e3115e)) (q (w 0x1edc3df8695078a 0x438c85689490916 0x251c4208867077a 0x12b449d88cf126a) (w 0x6c28e8106871b 0x1dc406981ab07de 0x10f4871848b082e 0x12b485687bf0a8e))))) (q (q (q (q (w 0x53458541079522 0x3cec0df81c1071a 0x1af404c8d99006a 0x6be00a85c9035e) (w 0xe36420891310cd 0x11bc28d83d90cb5 0x534080848f0aa6 0x12b435e86c7071a)) (q (w 0x6f40e08f3b0336 0x116c00a8035037e 0x244c43741af835e 0x6bc4ec841789f2) (w 0x1ad40cd8015037e 0x16ec2de865c802b 0x10f611f8f20835f 0x154e1ed891310ad))) (q (q (w 0x196e28f851d0ea1 0x1ece4208a4d10cd 0xefc3e384e50f2d 0x13962bc899317aa) (w 0x1b5c36c834121d5 0x2f7a398c73114e2 0x248440847978546 0x91c14e87548f8f)) (q (w 0x23dc0368856848f 0x3b1c73f481f9342 0xabc38b84869047 0x24c44de870d21c6) (w 0xa52386c9a111ee 0x27249bc20900a2 0x122470b493d8112 0x2b443a08fc88913)))) (q (q (q (w 0x207e0c4896b103e 0x22844e2889f0a79 0x1fe42b98571093a 0x29c43bc8810893b) (w 0x22e415190c10efe 0x15cc2b885ff153e 0x14f62ad87f90ada 0x114e22989c71045)) (q (w 0x2f4c43e8a1d1141 0x127422989c5066e 0x207c07a82e300e6 0x114e0c489471262) (w 0x276c15982b70e61 0x127c43d883f034e 0x3e4499859d0d2a 0xf1c09d83391196))) (q (q (w 0x332224ec655153e 0x1a1c24e8731943a 0x1aec229853d0736 0x114e35e80150c1a) (w 0x12764b5870d128d 0xdd44aa89091991 0x20d229ec889125a 0x20482b470d877a)) (q (w 0xae41a087150af6 0x1f1c856881d056a 0xce41028925125a 0x1e542768a9f0276) (w 0x14f22bdc5730ae2 0x15ec19c853d8b96 0x1af4229849d22b6 0x114e35a80150c1a))))))) (q (q (q (q (q (q (w 0x332a24ecb151701 0x9aa2bdc7f9109a 0x114c213857b19da 0x3ddc474426b802a) (w 0xb742b544538336 0x33242b989088af7 0x66c1d386bd0202 0x2e62135c01504d6)) (q (w 0xb8c48e477fa16e 0x1e564a389311142 0x59a408c6bd0131 0x6a240fc13b06ea) (w 0x4084477482381e2 0x2c740394957839e 0x3d6c4b649c79c5e 0x13ac61987ee9393))) (q (q (w 0x1fe2275c5710d0e 0xb7a4e6c4530e3a 0x25044a189490746 0x165c3f749d1928e) (w 0x1d0440f887a93b7 0x456c66483c720ae 0x1af400a90ad0e2a 0x524f0c6bd0e62)) (q (w 0x24ca4f2c26b09d6 0x1e544f4c33905be 0xce40cc4795953e 0x16243ca85cb0333) (w 0x438c38b89e5170a 0x1ad435e826b13c2 0xc0c055870a8b97 0x24745df89251196)))) (q (q (q (w 0xf1c111813b103e 0x42b438a8a9f1fee 0x33223cad0e30e2e 0x15e45a789e18b86) (w 0x279635e80150b96 0x2dbc1ba848f12a9 0x26c07c8889125a 0x332405c83c6891f)) (q (w 0x27941cd848f103e 0x123e35a86bd0b96 0xf1c1e1813b14cd 0x14ac20f818908d2) (w 0x146c2468cc90b86 0x1fe45a680f90736 0x54247826b0e3a 0x1af439886bd0b96))) (q (q (w 0x26c3ca892a8737 0x1af4135848f1236 0x6660cc8b8488d3 0x123c35e839b08d2) (w 0x2621cdc6b504d6 0x273435e84eb0332 0x54135839b09d6 0x2e469a8708802b)) (q (w 0x5600a86b48737 0x2212234ccab16f9 0xdbc4a2448f86ea 0x4ec81a85568b97) (w 0xf2c3c44885826e 0x273607684ad22ca 0x10f208cc11900e5 0x10f64d4899111ce))))) (q (q (q (q (w 0x409a4f2c3391251 0x148406d456b8ad6 0x2cfc0a4814505ba 0x26840398af51936) (w 0x17c206dc9b711ee 0x1ed445041458b52 0x1e8411a85c7091e 0x43ca502c9ad1622)) (q (w 0x3d441a686151f1a 0xdcc38787e9100e 0x284684d87fd06e2 0x4dc0a6832d1319) (w 0x128c17382dd0e16 0x23dc4d090b50cfa 0x185250bd09b0ffa 0x3d7211dc23b04da))) (q (q (w 0x1c3c06d87dd1ca6 0xa8c50b830d0476 0x268476a8a111fee 0x26dc2d4865511ee) (w 0x281484d87d3135e 0x42943f08947138a 0x2fa432f4a05802a 0x22842c386e90c4e)) (q (w 0x251c1b783750742 0x2284527898c9423 0x2e8c0dc8137029a 0x24c41de8fd910fa) (w 0x375c15d848710ae 0x251c4d08a111fee 0x42b438a90910fda 0x6e630690e30e2e)))) (q (q (q (w 0x43cc00b804f0539 0xd3c1a690cb034e 0x7844038f5105ce 0x1c541b883730e1e) (w 0x13e84d87fd215a 0x208420688851319 0x19e426e870b1762 0x21f47a8840705ce)) (q (w 0x215c66683bd100e 0x3fdc50b82bb061a 0x23dc4d08ed5009e 0x1f4c85687bf138a) (w 0x26dc2d4909b0ffa 0x26f485287e10372 0x26bc4a389c5140a 0x287443a404f802a))) (q (q (w 0x13942b741b99132 0x207415181371ee6 0x2c4411a863b1fee 0xa7403881a6861b) (w 0x1d407180e100d6 0x1c60f087070ec2 0x21fa070c51b1335 0x38e54f8a1d068e)) (q (w 0x123c144804d22e1 0x21fc50e88a32252 0x3fdc1a08347068a 0x66c856871501c6) (w 0x4c21a6c9a51292 0x19d41a641318b86 0x1f7a1a6c04f0c1a 0x15e42b885750b86)))))) (q (q (q (q (q (w 0x1ec60c8907026e 0xf5c0c4434f943a 0x11bc49c88011c26 0x2d345a7855b084a) (w 0x24d42468c3f0b86 0x28741de8841069e 0x101e85687bf0e2a 0x17cc5b290130c25)) (q (w 0x7dc4708e4b0c4e 0xa144a0893b053e 0x2eba26eca970602 0x15be2bc857115d6) (w 0x101e1b784070c79 0xacc0398d4d09b9 0xa8c1de884100da 0x101c7fb915b0c7a))) (q (q (w 0x24ec467893f1ee2 0x426c3e9834d009e 0x101e00a90a50fc2 0x81c364801d1b71) (w 0x16a41e589ff0ba2 0x15d6722886a89bb 0x1c6c0c4874f09ba 0x21dc438885f0db6)) (q (w 0xa140dc909b0fa6 0xf5c54881888cf3 0x109423788931002 0x170c5a68b4f0ab6) (w 0xd3c447848d187e 0x28741a7c3bd106a 0x5485687150cf2 0x15d4888870c8cf3)))) (q (q (q (w 0xd440448e2f00f2 0xd141d0867900e6 0xdbc0cd8339068e 0xd461b9837106ea) (w 0x161c55a83b711f1 0x3e422bac8e10c8a 0x220c44a85a9047e 0x13a33cc89b1132)) (q (w 0xd46203834d06a2 0x4ec48e82e70e15 0x60c43b887110be 0xd1c1a090e30e2e) (w 0x19140984761868a 0x1d44708f4901be 0xa7c0f583150e0e 0x2a5c11d88351dbe))) (q (q (w 0xf1c1a785a9077a 0x6e444d8883112a 0x353415190ad0e2a 0x1d4682848e80eb) (w 0x30e424740758546 0x1d403982a50cf2 0x42b438a86550ec2 0xd141a383411fee)) (q (w 0xa7c1cc857480eb 0xa8c00a8d4d152e 0xab48ac434f8136 0x161c7bb834f00e6) (w 0x3fdc19c834700ea 0x42943f0840706a2 0x1d61a6804f002a 0x4ec48e82e7054d))))) (q (q (q (q (w 0xd1443f8a1d1146 0x1c5c0718341068e 0xd3403a894921c6 0x9bc2224075809e) (w 0xd141d080330cc2 0x1fb4071c5eb0682 0x233c49d82a7a122 0x24fc02780751286)) (q (w 0x1e2a1a6c60d002a 0xd3e7fb863d0576 0x2104316806d1d91 0xd141d083bd0066) (w 0x1fb431e83390682 0xd3c467893b2122 0x3dc465b88e50042 0x250c1a7834d1282))) (q (q (w 0x1f4c03a804f127e 0x21d21a6c0152136 0x21e4438885f01c6 0x24643da4351868e) (w 0x38a203c8990733 0x11164978883112a 0x18341a884070732 0x42443f6837506a3)) (q (w 0x123c08b9056880f 0x7ea08bd0ad0e2a 0x1ed450185a30c4e 0xad408b81830b0e) (w 0x21c443a85eb055e 0xd0484887ed10f2 0x1c320fdc345068e 0x91a2bac89d0576)))) (q (q (q (w 0x98c026801705ce 0x415c48e81d10512 0x42b438a848f177e 0x15d2123d0e30e2e) (w 0x3fdc0fd82470732 0x1d4027860d080e 0x28020fdc34d002a 0x18ac37681e90d26)) (q (w 0x6240f085870c4e 0x217c43a81830066 0x21dc43c86db10e2 0x1d3c0368206880f) (w 0x1c6c5f88021106a 0x22542d48cb7077a 0x24bc550889b1106 0x101c19c909b0fa6))) (q (q (w 0xdbc1a383450742 0x1b0a322d0910fda 0x26141de80b9029a 0x2e407e8a908cf3) (w 0x198207ed0d11312 0x62433c80fd0bd6 0x1684239851b0a56 0x19142c3911109d6)) (q (w 0xd1c1a283a1080e 0x42b438a90910fda 0xdcc1b8837506de 0x2fc40108e6c8c8b) (w 0x32dc11d82af0e36 0x21c442f88750b52 0x2642361c87710f2 0xe1c38581f7196e)))))))) (q (q (q (q (q (q (w 0x8d417380730532 0x24741238c9b03a2 0x66c2ba813b091e 0x438c38b909b0fa6) (w 0x3fdc15183450682 0x17ac2a58a028533 0x14ac297818901fa 0x168423986790a36)) (q (w 0x161c5e4911109d6 0xd1c1a286c30532 0x19147fb83390682 0x1d4027834d03f6) (w 0x42b438a90910fda 0x42943f0909b0fa6 0xa9c4d840fd802a 0x18344df88fb134a))) (q (q (w 0x216448984ec83f7 0xd1c15d824710fe 0x13c30681fb1fee 0x3f44df8949002a) (w 0x46c23f41fb80ea 0x18ac1f68207040a 0x19843d4874f0dfe 0x1c3c38d87070066)) (q (w 0x1fb419c83450742 0x2694871875f2122 0x844dc89bf11f6 0x32dc4a4837306e2) (w 0x26c44dc85a917e2 0x46e4df909b0fa6 0xd041a282b51d91 0x46c7fb83391bae)))) (q (q (q (w 0x16a465b8bf10042 0x26fc73481fb1372 0x3f44d889a511f6 0x13c00a909b0fa6) (w 0x191c1ce404f80ea 0x2db41878efd16d6 0xd64131807080eb 0x42b438a814d19ae)) (q (w 0x88c1bb90e30e2e 0x1c207ec33f1242 0x3ddc42b806d0566 0xcfc07e898d0ae6) (w 0x91c4508a1d10fa 0x23dc4a389210446 0x42b438a86551342 0xd142b486ea81fb))) (q (q (w 0x222c7fb881b0dae 0x233c31e8a1d153e 0x1a5440c86550d9a 0x424430680fd0682) (w 0x17a44e5411b809e 0x111c0dc866d0c6a 0x91c1a3862704da 0x206c36b82a30446)) (q (w 0xd0408d83771242 0x20643e980fd0d2a 0x13c00a90912136 0x1e6207ec60d0caa) (w 0xcfc038411b9e36 0x18241a440718446 0x1e54450831d0276 0xa14038887d143a))))) (q (q (q (q (w 0x1c5c3f0823b01b6 0x438c85282230e2a 0xddc49090ad0b52 0x23dc4d78947136e) (w 0x13c36680151342 0x1d0a038c0fd0caa 0x2a7c3b386d70c5e 0xce41a28a1d05d2)) (q (w 0x233c49d86cd0c7a 0x1ff41a0867d0166 0x424484d90b51032 0x36e34a89411ee2) (w 0x6242f8857f06a5 0x21d436d85a90e1e 0x4244405887710be 0x18d20fdd09b0fa6))) (q (q (w 0x17a41dc420791d6 0x3ea11dc6730b3a 0x20d40a48b7900ee 0x2a40dc8883111e) (w 0x271c7809057034e 0x1c5400a819b0f2a 0x123423990ad0f4a 0x81c11d8a1d093e)) (q (w 0x16f4223826d03f6 0xd1c2ad86d70c4e 0xa8c11183390682 0x248440d880b1032) (w 0x1a5432a86cd2122 0x3f403880db06ee 0x25aa038c04f002a 0x3c044c680871c92)))) (q (q (q (w 0x2e8c073814d00d6 0x23dc4d086bf0312 0x410a035c223128e 0x342401f87730ab6) (w 0xd2407f80cd05ba 0x38ac3f5806b10fa 0x14a42768931006e 0x2684366860d048e)) (q (w 0x1e7c42b8f5b00e6 0x88c15190911032 0x251c49082b506ee 0x311c2e8403f937a) (w 0x32b434d83530bda 0x16a456690b3153a 0x88c01f89b70c52 0x1c5455b87d50fc6))) (q (q (w 0xddc87e8ef11242 0x23dc4d78947137a 0x7a4813403f9342 0x18c431981e100d7) (w 0x2a641a0915b068a 0x24fc4a18a010bd6 0x1de34a893b119e 0x195c0f0806b0d95)) (q (w 0x9b42de89ab11ce 0x36e477863480d7 0x27ac4e584d90ad5 0x26c03580db0bd6) (w 0x202c366824709da 0xce4111909b0fa6 0x9b440d84470682 0xddc84888190dae)))))) (q (q (q (q (w 0x1ae490803f0d2a 0x42d42f884d513f9 0x1ac31489ab0b52 0xd0436b844704da) (w 0x202c40c87d30446 0x424484d89211036 0xfc03b83770d2a 0xfe027801500e2)) (q (w 0x18f2027c29f00e5 0x436c374406b943a 0x4344038c34f06de 0x42443f6858700d6) (w 0x200400a8947127e 0x38c6eb406b9faa 0x1ee45c78ff281b7 0x3f62c383bd012e))) (q (q (w 0x263419c86b91d61 0x1ae01f806b029a 0x1a1c4a1857100e1 0x252449f90910fda) (w 0x11ba038c015128e 0x293c45040ff912e 0x1ae20a4c13b026e 0xce404d41fb807e)) (q (w 0x4ec0fd83c7040f 0x1ae03580710292 0x1c643a83bd109d 0x18ec51183fd20dd) (w 0x62440a86ae8293 0x42b438a81a70756 0x8ee035803f03f6 0x29ca123c03f0755)))) (q (q (q (w 0xeac0c480e9102a 0x7ec85690cb0e2a 0xfc0cd823b08b6 0x109458d423b80d6) (w 0xa66167807284db 0x432c11d87471265 0x1ae035803f03f6 0x137a11dc1671261)) (q (w 0x20743b9822301da 0x91c0c489212196 0xddc0a6823b063a 0xfc4d08947131a) (w 0xe247fb429f80d6 0x20740769040859f 0x3ac449290cb0ee6 0xddc3e38339068a))) (q (q (w 0x6241a081fb22b6 0x1b3401f829f048e 0x364c113424780d6 0x345427b4227891a) (w 0xd0403f858506f2 0x10ec02980ce853f 0x3cc067cb7908ca 0x16fc2de86d685bb)) (w 0x61f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(4,98967590600839),(6,98967791960232),(7,98967590600851),(8,657604719695413264),(10,15503671327),(17,130868802688602808906743815),(18,14161666199),(20,534855084482477764892679110800),(21,932347938948333688),(25,13577348635934797389872),(26,1761313),(27,129204898619527),(28,824251650810216583),(29,972888030699503751),(30,1080984319642722416),(31,102262299164703),(32,1139532212229767201),(33,8634058077190903947278),(34,72542227681942341118165126),(35,1414163272303001611),(36,14698537099),(39,11812519982),(43,139103053217825),(44,963884132261617799),(46,5111746641952959591896167779786782),(49,6899870500373311791134),(50,132503030603822),(51,9335133493863080239249),(52,1080984316354281584),(53,102262903144479),(54,3689560502618242146321),(55,139100436004897),(56,1139537156407230480),(57,1425454),(58,76473450479741194271670428),(59,72544035516889915164876858),(65,3800385095994014294027),(69,8855491060922825105507),(72,13577348635934797389871),(73,8892141388778314014750),(74,130869909533786226404089873),(75,14429692049),(76,12214255649),(77,12215099446),(78,34155843964615892427595790),(79,8117283551094886260876),(80,837748699420696601),(83,86871888511009),(90,1139532212364083233),(92,13892821145),(93,131951261278320),(96,10671562899),(97,134702389682331),(101,10183021592041931055122),(103,3724368744993824620565539639631362904876498950),(104,1049465170840576134),(105,517963990832963606),(106,64684246675877801239207990),(107,7969952806079227412616),(108,56826155056903920744022156),(109,61147003124512628533347503398608715808),(110,846782120142559458392667709515),(112,10537279577),(113,7464233779847732975262146411077666),(116,963870386419859479),(124,119309226369078),(125,212942008510136900825406062598),(126,139102449279121),(127,132505379922118),(128,100066162507809),(131,20106906165921267037176037952750567446),(132,131951999451169),(133,119311441731729),(135,1134993977985957921),(137,842269348995481720),(138,16912679036),(139,17614299331203142851646336048474349597),(140,8634058125027579314222),(141,596753597530040648250752983072),(142,69520835506133846121111594),(143,13577366650333038239821),(144,986406530055790790),(146,708174246064032567532456902743),(147,34155991682703462462791694),(148,2028466291749552971558727704526862),(150,16980304080),(151,409845160357314579),(152,918818446690648200),(153,76169189527141825707958298),(154,10552357344462036525078),(159,579422134970316159343226077299),(160,121509457936414),(162,931039112868096022658864177225),(164,9335137998015282413767),(167,14942272559708702466054),(168,85772108693537),(169,517972787932028935),(170,1134994527674785853),(174,16107331696),(176,8670951612621752713350),(178,571984822147315738251050770478),(179,2213875031461878554650),(185,114859537981668596111482906),(188,70730646931628243616350342),(190,7708172341678216737237175869120541),(191,4612231017210392829981),(193,85772108505116),(196,14362820694),(197,58830448975883),(198,1040431580085157911),(199,4239271222677328702707396220436494),(200,563016481593065501),(201,264949393471234821048244518918),(203,132503030833198),(204,9298240005715527122999),(210,1288047087694594070),(211,1288047087694594062),(212,1288047087694561294),(213,1288046537603203086),(214,100067303481398),(215,202317723639856),(216,113810057855009),(220,1085493960878817304),(221,247603725516224686323537100806),(225,102815948431406),(230,8670960626972396986483),(235,91819019944070),(236,94018043199622),(237,98416089710726),(238,124804368777350),(239,111234457600773039487164461),(240,14905419600110310195234),(241,92918531571846),(242,95117554827398),(243,99515601338502),(244,14942407690241203429452),(246,4665501443627175622582528554221702),(248,4612203994514123972650),(249,10994750418568285085706),(250,194620672491619),(253,102266862567455),(254,111230030553349177599451166),(258,355810211233259546),(259,12215099513),(260,10847144912192706764806),(262,788223404620783751),(266,1080966727188471920),(268,62126366629905),(269,1035927981128999046),(271,8855473096556791848992),(272,7302553858654636807934968194465862),(275,1135039612953870543),(277,846816881224287221180772802648),(279,102815948292142),(280,118210050646062),(281,788221754682261642),(285,55010552281291733124505626),(289,1787947744971800582),(290,9774940824157369249809953751065154881345405730826),(291,119859249938463),(292,10994736881380184383498),(293,129205167005742),(295,139100771770541),(299,1058472368484507787),(300,9335137998015013806219),(301,8670987639222433071242),(302,1053937981860438154),(303,70730646913613845308473515),(304,1135033560404377661),(309,129208119935007),(310,1139529467209310408),(312,9335137998015014060238),(313,9298001285247925452954),(316,1085495618737660072),(318,10551947455322220896270),(320,1035907085977788447),(321,34155954825249060334985233),(332,1053944579668107310),(333,96768433111086),(334,1823976541990764550),(335,20771641853303566356222539050877313030),(336,517946396431958049),(339,307045703918259249557937823778),(341,1135019266887614497),(344,4169428061659701960721),(350,20605366676720917908702815054700265506),(352,4665493985154719288114523450630166),(355,16980033681),(356,120410617634973),(358,53174251877784490639404667739873108000),(359,68722698330144),(360,1841990940500246534),(361,1360130521329647633),(364,94909974818482650425548826),(366,30510028758989411291672900727860142936095195283470),(367,4612231017211802509372),(368,60149737269758787654810196241998233606),(372,11289668611578937106450),(373,282280554095039643588122443794),(374,34456525915544701768908806),(377,102816485367922),(378,1787984033285242952),(379,102816619585650),(380,6936818041062712983666),(381,1824012830304206920),(382,819754100241612915),(383,1035930730847658123),(387,960732748074450555184060088354),(390,626470506330021791891953508384),(391,208915598712892),(393,127247485812818199500480534),(395,1139540462862499955),(399,4126125166683064173642484422404038145540980770),(406,139102919475354),(413,129205166882862),(417,62868385780973069826007071),(420,4427461800660425834520),(424,500937685811348322397530410663866534436892),(425,1837523629186318408),(427,2176963524517970526214),(429,463918595677175822),(434,1085496718316134573),(444,1751918947952836614),(445,14497210525),(446,1472695771055865862),(447,3357699275819103510550),(448,517972787999858726),(449,1139531664017686696),(454,837755846246203408),(460,1139539908878344307),(461,990905728079470625),(467,120407127719969),(468,2312449737668424247267662166745110),(469,1761394),(470,139100771557529),(471,10551947481160811274251),(473,544757698065646726459652522136),(478,16979796113),(479,14228750536),(480,16980238489),(482,37783175096029308653264927),(483,12215091228),(489,12027664488512367419398),(490,569514683580840802676023500822),(493,86871620124705),(494,8560329705973458714759),(495,6693457639999320171120349900070922),(498,11289668611578869784594),(505,702630269064978460),(506,2194618929131117547133707317349356692469336431889643290630),(507,168229171781655),(508,129207784169611),(511,4694475664285441633123424192337446827991564322),(512,1058466323519627468),(514,623992510003987358885954347095),(515,2256022775155815755586689310515466556902216975941135204376),(523,8043492071196191891480),(524,12175256455500821782538),(525,1139530562760556560),(526,8043600100958507622422),(529,837755302798901281),(530,16980353224),(532,30224916589484681816432654),(535,4868357715826667284900997350473759),(540,94012271190042),(542,50183103494211076549632043348065116204),(544,916151799441142539984130727986),(546,61149356044971853850940829029401862172),(548,100059182383134),(551,1085489019654225950),(552,132506587996365),(553,132505915367455),(556,114359478132877),(559,30226576990133590396829724),(560,1504246261309063182),(561,55497297290311987246705503494408912910),(563,596758434119240261596547211430),(564,579425459663894030720105799722),(576,569518312424578215683681878046),(577,1058470170803527726),(578,309519165997517732022256468002),(579,777461105199692869253869215790),(580,1139543212648259791),(581,3547423),(583,32438411845661),(586,2268332864237751696078384669001728166583506698423408803872),(587,76473450479738995181224081),(588,47152719195987749615919164),(589,35364769950886800243654695),(590,8892371095452946915530),(597,684626311486234648),(602,12470404365078758055954),(603,321),(606,120410819158130),(608,960679253881880504874335223840),(610,120410684416114),(611,14942272545964605792262),(612,1704143),(613,963886882650996851),(614,1103501769634365555),(615,7933045819780329840787),(617,6899870500374049988638),(622,487333201014085295931335507339718091456552),(625,14228791503),(626,76473450479735144071774323),(628,139098690879521),(629,139103926182003),(630,1135039057962623004),(632,17531121683048928624328710),(634,8080637785666051260531),(636,981871589849776161),(639,8855504630003004965036),(640,4237642504136567903816032048850236581129650210),(642,86446092236734625036361754),(643,1540279456911474710),(644,1540279456911376406),(645,1540278906820018198),(649,14564384972),(656,255045873156951779398740230154),(657,9298240006267967348906),(658,594263812443248440205612670990),(659,544997682620997665),(660,309519770349819125342000234528),(662,70730646661362233630933022),(667,8080511661237051899962),(670,72543666563988540744974368),(672,1558296054712647754),(673,27808651527870649867649038),(674,1558296054712582170),(675,1558295504352788506),(676,72544182757539843632652302),(679,1085454381883727902),(681,711655060840652816),(684,8053309467),(687,14942313110800872046621),(689,827014676889565655717609332750),(695,76473450475231547062075507),(699,70730646931628243549544618),(700,1139543211574403187),(701,34346682438567068470162948962914397682197705588770),(705,411077715827796721407849408258558233034758),(706,14942074387581001416719),(708,15704965226),(709,76472158968904768595091471),(711,7018560508610361091499881717309471),(712,12765628834750780792858),(713,4746623644122356301449358861582367),(714,85771570913311),(715,1139539362612633714),(716,131953610137712),(719,166029410197518),(723,6937153602761295863205643621220374),(725,194621209395299),(726,15705333875),(727,139104395567159),(728,15705358563),(729,1859799),(730,68312389427989571186147442),(731,1657439569421631536),(736,16174973137),(737,14564294809),(738,139104597409992),(739,1139543212648243404),(741,12685025312),(746,108202698242195238399959087),(749,1085495618804785327),(750,8892267506062165672111),(751,1053944578527281198),(753,124807925784691),(754,856720400357830003531671060511),(760,113652235457531251960594505),(762,522480784801194034),(763,9298240006267967332527),(764,63140865400600210235863960776782348316),(765,12214255644),(766,13282196226605859799080),(768,9298244509318174343337),(770,596757829582484924594895847593),(771,113809922727967),(772,11585073224685896048666),(773,131957033337000),(782,16175038679),(784,16175038676),(785,470998320466051795553780915749505871372314),(794,277331515939561726010775109666),(795,9335043406478376927403),(796,8892042298041303310366),(798,12483493946),(799,1085496717980688557),(800,139104597401805),(801,1139539910891774067),(804,1139539913039618263),(805,72544293987523164351414387),(806,120408805466259),(807,1080994218401956012),(808,1135037413930541228),(809,1135039063399170220),(813,299611715936464695078293176336),(814,1657386792527921200),(815,1657386792527724592),(817,626468390119487666072776704115),(818,1085497817961980074),(826,139104396075123),(827,16175030425),(831,70730646931578211273465906),(833,16443531378),(834,16443400306),(835,16980517083),(836,134705409843314),(837,15235178610),(838,14161436786),(839,124808731189362),(840,1099002567986659442),(847,63145794036039231774377761822608850978),(848,916151799441246122774821748752),(849,8670987648569691291822),(850,931043344219167655751412547668),(851,129204361732241),(852,1139542662825287794),(853,134704470073458),(856,34458297014635613919461382),(857,130307833077937),(858,1892466),(859,747785303825726813419417763887),(860,1499250),(864,126458199982195),(867,711654508266266652),(869,1693419988130267224),(872,131948911796255),(873,14765645977),(874,131953543487632),(875,1711436585663037500),(876,1711436585662906428),(877,14429650968),(879,517290344743233387603467026834793643442210),(880,130307833176253),(887,13825671246),(888,91282754872004453815599118),(889,563016481593196636),(890,25233760344),(891,7896138809287613046923),(892,856689267750810177992959418397),(893,702627518674624539),(894,11806479219253095694365),(896,1035945575932575878),(897,1072086298937728802744458010638),(898,309521583996802982460778831906),(899,14315123789751604543522),(900,86871620321313),(903,15089887040847405711394),(904,3449143),(905,1085487363003785247),(906,3514655),(907,3547451),(908,76473192009125538680750227),(910,1135039612953878729),(911,15235178663),(912,1666451723256750181),(913,120410416431258),(915,936862529195171882),(916,1139531666031222972),(918,11437373171306787553299),(919,3383583),(920,16174727325),(922,34155069322960886986653713),(923,80273610948654),(924,139102113734801),(927,3350817),(928,14698094737),(929,14794739135668052885538),(930,3187043),(932,3186983),(933,9298240006267967594703),(934,3186987),(936,30226244908204568443682832),(939,2213825487468602064910),(940,247723820377620494),(941,463901001343385614),(942,24181431311148993462222862),(943,3547439),(945,15053052125886106181711),(946,3186995),(949,121508719665298),(950,3547447),(951,12550660235),(952,47834259308566),(953,32989308665882),(954,1053941280395296874),(955,37782326473739374294351901),(956,14020088512500852293692),(957,98968060395688),(959,396364601467789343),(960,13577348635934797389885),(961,129204361674891),(962,3547457),(963,3285347),(964,31608697296444705490859237808514012121835503763462),(966,3318087),(967,2332742054721878788405404268511246),(968,1393953121746632990587091135090559083788517382),(969,3318099),(971,6715412023398185041951),(976,139104395829363),(977,481935193277063182),(978,3514703),(979,143617366974359995321851920390),(981,11437499269896189689875),(982,711649014735487006),(984,963874235381686358),(985,932347381339586576),(986,16980312221),(987,3514711),(988,14228791441),(989,1085480765128712223),(990,13893025949),(991,3514715),(992,1139543212648317130),(993,1035908187906162790),(994,990912328974688403),(996,1080944184179867760),(998,13892722781),(999,7261682063566961941832633420562511),(1000,716158662817661048),(1001,3449191),(1002,3481959),(1003,57181517660198),(1004,702641815480746012),(1007,132505916866772),(1008,3416427),(1009,3481963),(1010,1657386792259289121),(1011,896306371617738378730550288463),(1013,80273610948728),(1015,16980336848),(1016,100949253950924861789822993),(1017,508963937799495697),(1018,9335137998014410047640),(1020,14832853192),(1021,6973576410226127716488),(1022,3449203),(1023,1053957225595887754),(1024,981886983817388059),(1028,1053922586415644778),(1030,104576695600647841765367834),(1031,1657386792259280913),(1032,15502589985),(1033,711652312128872478),(1034,10551929453568162258970),(1035,8670811987840976789619),(1037,563016481593065532),(1038,32989308600346),(1039,265742616732360733),(1041,10551785325735635435527),(1042,391843406298734618),(1043,1067473522573025395),(1044,4612167953620597448730),(1045,4612231017210795745367),(1046,11585118278274758623263),(1047,986405980031524979),(1048,396364600662482975),(1053,1062978720112394355),(1054,104576695564619044209549341),(1057,1630431714076123171),(1062,121510733422799),(1066,626463251778889872488496848920),(1072,684627416971264121),(1073,824246153117777944),(1076,1139531115805499549),(1078,9335115480016474161266),(1081,15503638614),(1085,7600878292668978028559),(1091,579422437386274564424498511987),(1094,563013732679770189),(1096,16174940336),(1103,927820696128839695),(1107,111228887066902283909210215),(1108,139104597270589),(1111,12765556771658379026443),(1116,132506722140336),(1120,103371201042077302919839766),(1123,12618090908207934595091),(1124,927821796849270862),(1126,819735405792378934),(1128,837749804301860922),(1129,100066162319390),(1131,8633787858466026315806),(1133,842273747646120104),(1135,981864992377716826),(1137,856757880895007686586643243027),(1140,1085454381278830623),(1142,819739254552756278),(1144,9297870661063897899023),(1145,1139543212715114672),(1146,7600743172038122463310),(1148,9335137989766931775669),(1150,1135006073687965820),(1151,981870488727281691),(1152,120411020460189),(1153,139102919008371),(1154,12282224793),(1156,14765203601),(1157,1085496717980852429),(1158,16174940209),(1159,409870999954382877),(1160,1085496718383587543),(1161,10537345169),(1162,409868250168680467),(1163,83566574952471),(1164,1139539912904876147),(1168,68723436552224),(1171,98967590625448),(1175,1080966175620202557),(1179,50184320121860138040179832348880232454),(1182,34155844108738227463258143),(1186,11878760480),(1189,7600770207383070752783),(1190,16174424113),(1191,6936818041063652671602),(1192,569514684466311547505743290383),(1193,76473450479729096623521907),(1194,819734304602423328),(1195,1360219032015683619),(1196,9335043393282626437235),(1200,121510599254173),(1204,14832697501),(1209,132505379938449),(1213,1139513521807401075),(1216,916151799441309173169604935710),(1217,65893357062023359596052636),(1221,8855364976076176875535),(1225,1139543212648005808),(1227,16980312209),(1229,14496800913),(1230,842271545871089778),(1231,1103499570611110003),(1233,16980517080),(1235,62126433763345),(1238,15436898419),(1242,1139540462795399282),(1245,940939013525403965817992208413),(1248,8080516178031825715357),(1249,1058466323318284403),(1252,76169927203229649147912224),(1253,196819561537571),(1254,258939181378331225745441353314291429497358996488773638),(1255,13893189713),(1256,76171182126821593695338529),(1257,1612416773058781282),(1258,113259899199566),(1259,11142342353119804121105),(1260,981871590655082529),(1261,1139539363283722354),(1262,68722698223645),(1263,4169319978016350355473),(1264,14564294838),(1265,129206509478033),(1266,126456051998822),(1267,3449209),(1268,76169041795563252697882684),(1269,13872496542763753201752),(1270,8486484160886587252763),(1271,4243215057748501389391),(1272,85772107784223),(1273,6973711529761297465501),(1274,1053962173465280683),(1275,15435874359),(1276,1139539913509396685),(1277,8855491084563197567006),(1279,517972787932479526),(1280,544999334170386520),(1281,1139540462862540915),(1283,3288653839),(1284,129205167063215),(1285,544997684231667760),(1286,11142297321521979711530),(1287,85769960529979),(1289,50583642456138),(1290,10671562887),(1292,11142315338119512449038),(1293,6899902034917157068915),(1294,16174522521),(1295,940939013525403961419945697309),(1296,32438814507037),(1298,7490080713748104462364),(1299,856725234659007280464064102416),(1300,2028466291749516060052333485178886),(1301,13960290457),(1302,16175005903),(1303,1139513522008596634),(1306,108202661326189092844003375),(1307,963850593868234838),(1308,3481935),(1309,16175005897),(1310,1080947483117223969),(1311,707150362641645626),(1313,579425459663930110100767072390),(1314,1134987379708313724),(1315,6862904954082770862138),(1316,14430109900),(1317,139104395919567),(1318,13892788369),(1319,14698127514),(1321,3481903),(1322,8633639239678524358716),(1323,1139543209493766259),(1324,9298240006262598221958),(1325,1080959577744703520),(1326,129207784546474),(1327,14698545309),(1328,9298239943588489093232),(1330,299616249482075199291347124249),(1332,463901001410535438),(1334,14362787926),(1336,3416445),(1339,7505070978810781734718419558088734),(1340,9335115471219240435867),(1341,87421510426771),(1343,842260551895662682),(1344,131951596871792),(1345,70729761325728686972256298),(1346,1062978718233223343),(1347,120407194779795),(1348,5866762749257175728218),(1349,8154402232965622792246),(1350,3416411),(1352,517964540790104090),(1353,1085484072120484009),(1354,68723436568618),(1356,4612231017761558331496),(1357,1135037413930401981),(1359,138550948626493),(1360,1035930179346415677),(1361,98967590600871),(1362,9334894774494520754291),(1363,129206845038727),(1364,13208413754460270542886),(1365,13577348635934461648913),(1366,111230030769542853118722102),(1367,1062978719843836079),(1368,102816149790859),(1369,1139540460714754163),(1370,1085488470704095408),(1371,3481969),(1372,13356005721448724906026),(1373,10671579283),(1374,127007553347719),(1375,927828394320977935),(1376,1053962173465280650),(1377,927828394858102817),(1378,8634062630277010899082),(1379,8486484158686758821927),(1383,8633918497494601515146),(1384,355810211233259542),(1387,1134993975368638494),(1388,3416435),(1389,70730241089747271422206090),(1390,132506990542897),(1392,8053899350),(1393,15704342583),(1396,424),(1398,13651153631026661179442),(1400,32438814482449),(1401,1245239),(1405,8634058129426229575815),(1406,986406529787338887),(1407,14698373277),(1408,129205166981166),(1409,13825917006),(1410,13208332681418425950255),(1411,76473413581726354863652979),(1412,1085466478256726191),(1413,517946396431884314),(1414,129207784136843),(1415,129207314800794),(1416,1139543212648317098),(1418,1085494517682487497),(1419,1859767),(1421,120960776306895),(1423,1058448728514551943),(1425,139104060407989),(1426,711652309981650974),(1427,1612415116274950179),(1428,12685009069),(1429,927828394321231905),(1430,11745444009),(1431,2028456387322359838346022978994186),(1433,1053944579131490459),(1437,1139537714150506703),(1439,481918149437308975),(1440,9335156015712393953488),(1442,1085488470905446604),(1443,4243233072696968011855),(1444,9298086821201158496334),(1446,132505916866767),(1448,1058466323049865370),(1449,6936818044912748806259),(1450,1058472918575865991),(1451,131951059410991),(1453,13577366650333239574575),(1455,1085497268005109959),(1456,129207314825421),(1457,481935193277063238),(1458,517973337956999210),(1463,1139537713814962383),(1464,810742502202212376),(1465,486447589735653418),(1466,1914056233065988110),(1467,132505044336838),(1468,12322888959833724805134),(1469,71946777681972486200700469567958466566),(1470,70730646877534465519370282),(1473,16107044919),(1474,16107618416),(1475,1769677),(1476,14362976408),(1477,132502896558225),(1478,842273747041992818),(1479,1802441),(1480,139104060383445),(1481,517972787932512298),(1482,34760565381070958293868591),(1484,12617969311018801094687),(1486,139104597270716),(1487,6715263390866586460175),(1491,50583642456090),(1492,114857250986236469561704508),(1493,517946946456313882),(1494,846779546028318867),(1495,8634067138824709456076),(1497,13356005721448725102666),(1500,37480722140563735369343010),(1501,9298244509318241820880),(1502,1139540460647653546),(1504,114363102093451),(1505,247605539200129040543652315146),(1506,14698143901),(1507,846820507706404471567714803734),(1508,16980189341),(1509,118761551241366),(1510,1080963970153963552),(1511,409845160357371918),(1512,851280397144834163),(1515,136128068501605072126751667825461470355474),(1516,960738189015586722443776229393),(1517,1135020363647705166),(1518,63779392602162),(1519,6714970653592272502815),(1521,16174932170),(1522,10671570967),(1523,13355966599),(1526,981863889644036125),(1527,15906570445),(1528,13208413754460270772294),(1529,886437612163939256875883356190),(1530,1002817873374779577945752330262),(1531,129206576603341),(1533,540495184048906323),(1534,1302551),(1535,6936818045462168944774),(1536,1103481976277581939),(1538,14765719633),(1540,981850696645730379),(1541,12323415951908559994894),(1542,1745104),(1543,11806735941475158581280),(1544,76472675612894111827583091),(1545,2332724719933924086383570313297926),(1546,8633923006042299809964),(1547,7018293144695921463842028973703194),(1548,10551893412126692425745),(1551,3948067152569081397327),(1552,17044175241230),(1553,76471457997162163891142791),(1554,360331405596942367),(1555,14698537165),(1556,86441553801710807428620317),(1558,1302555),(1560,9298244509318241714380),(1562,9335151511563212128460),(1565,10671595659),(1567,1139543212312625357),(1570,7505070978810781986970028349177906),(1572,911196410293036462894704099358),(1574,911200040096166688525549699102),(1575,10551785325185745502233),(1576,6899902032168378056819),(1577,309521584070549423607439925273),(1579,57493857411620293063866376159171895322),(1580,70730646931632084994351118),(1582,1139544860908806301),(1583,130306826453197),(1584,1085494515534741673),(1585,9298240006267967471818),(1586,10551749296938616569873),(1587,62266394973562410019053594),(1588,16617195862012337906097615151594356742),(1589,50031738830877),(1590,1657386792527716369),(1592,534850549461060152197859377286),(1593,12282224775),(1597,86871888822305),(1598,12765709898993713274909),(1602,1134992876326101023),(1603,4243233054552609906714),(1604,1080950781652107297),(1605,109412029912708484048838735),(1609,594280738806936846278479700010),(1610,132506990485703),(1611,132506990485680),(1612,122106119917489475364913186),(1613,481918149437284378),(1614,1657386792527724591),(1616,1504253408134668358),(1617,130305953980587),(1618,1139544862318485692),(1619,8486322008206566809616),(1620,950359589014364275),(1623,13318999609771288756258),(1625,70730646787462470421659686),(1626,14351810109017361276934),(1627,108203325485551235583762470),(1628,7464223873909382567507512227364898),(1630,886401642377635721902182555727),(1631,7261682063565781206096727329161263),(1632,13490135185),(1633,990463861641951598581708652594),(1636,1491096),(1640,10551929453568162258958),(1642,7600878300365559554063),(1645,9298244509318241714379),(1647,118211460325577),(1648,13624402059),(1649,1302675),(1655,1441214007192444960),(1658,114363102470279),(1659,12618090910408166268950),(1660,86441406191725022686732313),(1661,117661704511640),(1662,1058448728716075162),(1663,100615985512595),(1664,1135007165749575709),(1669,14315123789751940145186),(1673,13429788193594314203180),(1674,14905419600110645796898),(1675,102816485294234),(1676,819754099772031030),(1678,1049465718582927530),(1681,1035927981598785670),(1683,109413152407687),(1684,120960977551507),(1693,109413622153383),(1695,103366643761299),(1697,6899875013319594303622),(1703,132502896582791),(1706,98416425255046),(1711,96217066455174),(1716,14698143883),(1722,129204025663563),(1723,11031603344631304355874),(1726,29922832695026112912244742),(1728,76171182131347188388020378),(1729,1022419930287661190),(1731,716156463526002742),(1732,927827290380279867),(1734,7600900817820719300686),(1735,963870386017198219),(1736,117657945710678),(1739,927840490828922958),(1740,14630469687),(1742,842269349062525062),(1746,1058472370632253579),(1747,1049465171377447046),(1749,1035947225669755014),(1750,1080994218401956011),(1753,120407194804371),(1756,463919145969901590),(1758,132503701938349),(1763,9298244509318241452204),(1767,9335137998015349260457),(1771,62126433886240),(1775,846820507706706249576388157522),(1776,8634112154473641828406),(1778,9335151511563211866284),(1780,71032730812578761746538634),(1783,1135028616763613340),(1784,138553096478876),(1788,96768768680071),(1792,96768768532615),(1793,8892141388779454971934),(1795,8634058098081557733406),(1801,12765664863547799822362),(1803,129207314809039),(1804,13893189777),(1807,131957033410728),(1808,5608467799828595417175),(1809,76171219020333935337275560),(1811,9298212975317508284491),(1814,16174882969),(1815,1085482419764977679),(1817,15637799081),(1818,1053962173465305226),(1823,981863889644036127),(1824,1139541005906608234),(1826,16980517071),(1829,13208386729564038815782),(1832,76171219020333934464827560),(1833,11812593703),(1836,9298194954321929101383),(1839,100615985537171),(1840,70730646931632093517660294),(1841,70730646913613844503167147),(1842,96768768565387),(1843,761937),(1844,1135033558256984169),(1845,100615985512601),(1848,824254949747777674),(1849,563012079787966481),(1850,114852565094406981922807837),(1855,98967590600824),(1856,9298122849998177460310),(1857,8855473083357954695207),(1859,1035945026109628550),(1860,8043492070650799120522),(1863,103366643605651),(1865,139104060399804),(1867,86871888756769),(1869,124806650757288),(1873,981870489063325789),(1874,247606446115881703097323814922),(1875,819723859510845494),(1877,65893947393870761792094364),(1879,500184299868763656465291255862),(1880,8043618185727237677083),(1883,14020088508102268911645),(1884,132502896590993),(1888,103367622207080622914215958),(1893,120410617364555),(1894,8486430102296889712670),(1896,1139513522210095258),(1898,196819494387753),(1904,711654509138894875),(1907,963870386016215063),(1909,1035926881885814886),(1910,1035927977906790439),(1911,1085495067438088337),(1913,100949106358957323512569887),(1915,8634062628076712550547),(1917,222109200908327),(1918,1139543212648104124),(1920,17594266599438),(1921,14630977626),(1922,86871620132894),(1924,8855373999772133367948),(1925,1035914785915191329),(1928,1711436585126035516),(1929,581900130816564151434351984796),(1930,12482723895),(1931,12214992912),(1934,747805852612901954708832616486),(1935,1058470171944280203),(1938,87421711753363),(1943,1085496716705767594),(1944,1085496717511073962),(1949,14362001441),(1960,921139219441970303187357696050),(1962,132507057750193),(1965,563012079788089376),(1968,71031291808897980798419078),(1970,10603651102),(1971,12215107614),(1972,6288294709540321106910483858055195),(1974,4125806661722910743014263376384913609589063714),(1976,8634112156672665083962),(1979,16175038609),(1981,132506722099376),(1985,129206173704365),(1987,111829881547431942942285874),(1991,114363102445643),(1993,1010267275345448851108805279782),(1995,8043744286519219970071),(1997,4612167953620597465117),(1998,12027736552154121953286),(1999,981871590655615111),(2005,6973711525362110013470),(2006,8855491110951476633678),(2010,1139540462795194525),(2011,1080962878159519856),(2012,111829881506892948957519927),(2013,9298244509318241558704),(2015,108203104088588605979025455),(2018,8855364976073895190575),(2019,981883686357368922),(2021,8855473096552094556231),(2022,981886981401468955),(2024,9298240005716868702286),(2026,9298140900131283918875),(2028,12281905238),(2029,1058470170803527819),(2034,846820508149126327687409426454),(2035,927820696128970767),(2037,100617260548135),(2041,117661704454296),(2042,8855401038963962740880),(2043,4026925088),(2048,886437612163975312065207517214),(2052,827013467077969007503118884911),(2054,842273747645841542),(2055,8486466127797655748697),(2063,11812552750),(2064,1360149213027319846),(2067,12483747926),(2068,9335137990317962666160),(2069,842260551895662620),(2070,792726998207307791),(2072,1139531116342124698),(2073,91277847448039477437923375),(2075,842260551895662712),(2076,716158662213681272),(2078,132505044082827),(2079,1085468127255675049),(2080,2312442299146564760276648040136722),(2082,856725236946700783730016108570),(2083,109412029908202684592807978),(2084,132505044304017),(2088,12618036865013211848726),(2093,2028471242300489109506482273075206),(2105,132506654728361),(2106,85769960300575),(2108,8671005645374336917638),(2109,936862532618076299),(2111,1504317188130594886),(2112,12765664862997775466522),(2113,1053908291220725859),(2114,995415378242396298),(2115,579422739617679909790434885779),(2118,10201726992),(2120,413),(2122,11409866798),(2125,420),(2126,14315231909132372639788),(2128,15053083657681976754216),(2130,416),(2131,347),(2134,428),(2138,63779392733266),(2139,343),(2141,927827290380050463),(2144,175925887369248),(2148,287),(2149,17594266632214),(2153,2213825479221526577166),(2156,127005338452103),(2158,12683968544),(2159,1139535512979595432),(2161,432),(2163,104576326629737570555781146),(2169,58830449360938),(2175,1053969871657287846),(2177,14905446625006609326090),(2178,26391433527334),(2179,846853145309220564801958363154),(2181,1058470171138973835),(2182,7969898747490334834823),(2183,1139543212648169641),(2184,16980246685),(2187,12322780866295170981919),(2191,103367400792108542871592982),(2200,8634058125025498710151),(2201,120960239345863),(2202,1035945575999660166),(2203,8670902060383414247575),(2205,1035945575932190859),(2206,12618523262569463603279),(2210,100615985512583),(2213,6774919088359793276237139554197518),(2214,1540350375411367958),(2216,8043708259925788049435),(2221,12483739706),(2223,1080950781651591198),(2224,8855364983772758269967),(2225,16912449591),(2226,12618036865563303231567),(2227,8892393619498666221776),(2228,517946396431958042),(2229,132505111077017),(2230,8486322015906839584791),(2234,10604445726),(2236,9334903784441547784225),(2239,100065222074399),(2245,9298194903193631940710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6621a6c1fb22b5 0xea44b58b0f044e 0x23dc4d7893101ea 0xeac0c485350d9a) (w 0x91c00a806b03f6 0x4ec1e38207007e 0x81e0fd834d026e 0x432c1a080ab2081)) (q (w 0x8ec0b38773103a 0x88c40c830f040e 0xd341bb89212122 0xfe01f806b03f6) (w 0x238c88f80f30f11 0x1e9438a89ef0796 0x1ae85687bf0f6e 0x59e4d7911f1319))) (q (q (w 0x447c49c83770bf1 0x59c28f851d13da 0x3f9428d87b51faa 0x66c0ce880122a2) (w 0x424440c81bd1e76 0x1ff439090ad0f6e 0x63a0fdc0352136 0x27bc1a184d90342)) (q (w 0xf2c548911f11c6 0x23dc4d7898d12d6 0x1efc3db87151e76 0x426c3fe8721215a) (w 0x244c785418f806a 0x6f41408899040f 0x5401f823b8336 0xd3628e86de848f)))) (q (q (q (w 0x1a541a7ca010a3e 0x21bc4c483bd131e 0x91c035871309f2 0x1fb40df8f3b164e) (w 0x1c843e990911032 0x63c01a909b0ffa 0x5401f819b03f6 0x2a641a2857a86b3)) (q (w 0x25b4576855d0bd6 0x12b454889671692 0x258c46a87bb077a 0x2b0c595893512ba) (w 0x3cec0fd818f06b2 0x426c3fe90911016 0x5401f80350336 0x6fc0e087b283f7))) (q (q (w 0x1f94318865a86b3 0xddc34a86d71402 0xef42f58fd5070f 0x1c4c27c886f1312) (w 0x27b47e68359029a 0x1fb40df81c11e76 0x1ff439090911032 0xd400a819b2136)) (q (w 0xd660fd845b007e 0x66c83a80b907b5 0x66c1cd89f0873b 0x3cec548855b0da6) (w 0xe1c4c743b9806a 0x21bc4c483bd0bd6 0xee449c871309f2 0x116c1ac839d0476))))) (q (q (q (q (w 0x20643fe872103f6 0x3cec848909b0fda 0x6fc0e08015006a 0x23a20fdc03f0336) (w 0x3c4211dc19b149a 0x28a21acc5451aea 0x21c0408db90a3e 0x3cec2a3835b0342)) (q (w 0x147c5eb4081806a 0x20429c91650ee2 0x1edc47185610aba 0xf2c85687bf0e2a) (w 0x1a921c3c0351e76 0x1514252840f03d2 0x1efc848880b174e 0x1e1c40187cb215a))) (q (q (w 0x2040f480dc873b 0x1e943e5839d1942 0xf2c85687bf0f6e 0x20206ec0351e76) (w 0xf2c2c884111942 0x262040c0351e76 0x64554439d8d72 0x147c27d81ab1452)) (q (w 0xe94019401989fa 0xa020d5c9eb0d9e 0x7ec0538015040e 0x154a103c03f0336) (w 0x7ec05383b98382 0x142a1f6c03f0336 0xff61e5835b0a7e 0x5341fe87b322a1)))) (q (q (q (w 0x70479d819d033e 0x1edc103819b037e 0x53601f8035215a 0x68407983f516f1) (w 0x2c9c0408db90826 0x1f4c85687bf0f4a 0xd479d84af2136 0xfd423687ba87eb)) (q (w 0x2e9c2a286f5081a 0x3ddc2d2855b0a36 0x202c0cd88e9093e 0xff685687bf2122) (w 0x210443383bd1291 0x168c23987e4881f 0x16aa21dc5eb0b0e 0x1efc3d2808101ba))) (q (q (w 0x426c3e989cb215a 0x25b472c8bf1134a 0x3cec08485eb0876 0x1fb40cd80a7006a) (w 0x20684d87d32122 0xfb40a683fd0da1 0x5401f81fb040e 0x104c00c83f481bb)) (q (w 0x1fb401a8f3b023e 0x17ac4e587152122 0x15145d3909b0fa6 0x141200cd0ad0f7e) (w 0x641facb2b1226 0x42b438a819b014e 0xfb40a683fd0102 0xfc01a81fb040e)))))) (q (q (q (q (q (w 0x140200cc0dd002a 0x24d428f83770682 0x15842ae83870356 0x202c3f68f3b0032) (w 0xff404090911032 0x17ac4e581fb029a 0x1f4c10383ed01ba 0x5401f80352136)) (q (w 0x16f43c0830e8033 0x20406e8019070f 0xff484888190fda 0x7ec10383ed029a) (w 0x21fa00cc015007e 0x10ec42c8081949a 0x29c0df81c10212 0xff484887ed0336))) (q (q (w 0x7ec10383ed029a 0x37600c8015007e 0x3cec0928a4d1911 0x20c41754125806a) (w 0x5cc1a083c90a3e 0xe341a2882d0e0a 0x424440c8ba7095e 0x17ac4e590e30e2e)) (q (w 0x1f920b9d09b0fa6 0x15740d5851f0ea2 0x70479d81730ac2 0x424440587ed037e) (w 0xe1c2f5845b006a 0xff400c80dd024a 0x7ec05383ed029a 0x20643f682070336)))) (q (q (q (w 0xfc85687152122 0x13640d54019802a 0x149c08f870508be 0x17ac848880b0fda) (w 0x6fc00c841681bb 0xfc0cd81fb014e 0xf6c48189c48033 0x49652783a6823f)) (q (w 0x1a1c1d3843b0211 0x734155414d80e2 0x15cc0848cbd1372 0x21fc4b68c850cee) (w 0x66c08f814d1362 0x640df81c11e76 0x426c3e990910fda 0x47e00a803f006a))) (q (q (w 0x42443f6814d0aa5 0x244c43f414d814e 0x47c053814d10b2 0x640df81c10336) (w 0xe9a08fc015007e 0x640cd803f0772 0x146c2398900829b 0xd479d8db916f2)) (q (w 0x149c1a68a0082e7 0x20643f6893b1286 0x426c3e98b272122 0x4220d5c0351e76) (w 0x6ac1bb830f01ba 0x206429a8f3b164e 0xd484d87d32122 0x6f41d3857308a6))))) (q (q (q (q (w 0x5400c803f0336 0x91c0a6811f0d2a 0x147c28e848481bb 0x17ac5008a990682) (w 0x3744b388d5068a 0xd479d8695048e 0x66c1d3857308a6 0x53408f8019007e)) (q (w 0x1ee428d890081bb 0x155425184bd0a0e 0xd479d8137033a 0x5cc595411f8ae6) (w 0x66c0ce819f023e 0x240483f8550823f 0x1424285851b0946 0x146c89e414d8ae6))) (q (q (w 0x11cc20689010aa2 0x5340d08b7906b6 0x1e9401a8f3b0796 0xfd42b990ad0f6e) (w 0x1c5406e8247023e 0xd485687b70f4a 0x6401f819b074e 0x66c1d385730736)) (q (w 0x27e200cc019007e 0xfe5b086410d12 0x1c0a06ec0b90e11 0x208a08fc75f0b3e) (w 0x1e94067414d810e 0x265429489b8819f 0x6ae54a89b082e7 0x128c61a8c5f0dc5)))) (q (q (q (w 0x16a433e86810d26 0x7ee47a896a839b 0x1282103c5650eed 0x348a123c5a3171e) (w 0x2e4a155c4711a4e 0x754358430f881a 0xe1e24885dc869b 0x426c3888e53064d)) (q (w 0x3ac1be83d2871b 0xaf21bec0f501e2 0xb6c0c943b983e2 0x3c04193808505ca) (w 0xbb21e4d09b0e22 0xf440c942ed8606 0x17bc17282db0772 0x80465f83271966))) (q (q (w 0x246c49f88cf1276 0x426c3e987111282 0x21417683268773 0x440a176c04b0402) (w 0x29a40288263053a 0x3ac07881a30eb6 0x69417681a887a7 0x24d20d4c48b0eda)) (q (w 0x42dc49f8939223e 0x219c19e894685db 0xfd6217891e87db 0x6cc67182331665) (w 0x6cc2bb805b0467 0x338c12b8d5e80b7 0x104e50a87ea87fb 0x2c0b5842d09e9))))))) (q (q (q (q (q (q (w 0x104e12b8412882f 0x10b64c6833d10dd 0x10be42d89bb10dd 0x43ca229c1831141) (w 0x1ff434084a31d96 0x8f408e445fa136 0x1f5c1e88fc5069a 0x1f4c2f58aa90baa)) (q (w 0x1db4100872d2136 0x3dc011411da1c6 0x2de4534834d011e 0x262c4298083146a) (w 0x80439689671f96 0xa0c42b40238eda 0x438c011811d12d6 0x426c3e990ad0f4a))) (q (q (w 0x27144dd898c8047 0x11f45b14083928e 0x21644b68e59131e 0x28ec4b4408f937e) (w 0xea08ec61d12c2 0xc8467b403b8206 0x17d40fa87cb03d2 0x24e434a882b111a)) (q (w 0x1edc4a18949128e 0x82c0394103a15a 0x93612680728417 0x1ca12ac25500e5) (w 0x85c03942138426 0xa0e1628072842f 0x1ca12ec28504b9 0x83c039425384a6)))) (q (q (q (w 0xb0e1618072841f 0x1ca15fc2bf00e5 0x2ac40394297852e 0xc865998072858b) (w 0x1ca1a6cb2900e5 0x2cb403943d18f06 0x11fe14288a688cb 0x1ca242ca8500e5)) (q (w 0x176c03944a59a3a 0x13666918072895f 0x1ca12dc28504b5 0x380c03944df9436) (w 0x836106807289ef 0x1ca27dcde900e5 0x3ae403945019ce2 0x142675780728a0b))) (q (q (w 0x1ca285ce0100e5 0x37e403945399c66 0x15465d680728a97 0x1a8a2a9c2851e11) (w 0x40fc0394561850a 0x15d65ff80728ad7 0x1ca2bdcf1f00e5 0x350c039457f9ec2)) (q (w 0x176e4a780728bab 0x398a2eec285159d 0x3403945f5850a 0x17e67898072801b) (w 0x1ca30ece6500e5 0xa1438c462f99fa 0x19164f980728c83 0x1ca323c2851829))))) (q (q (q (q (w 0x85403941ad835a 0x195e5578072842b 0x1ca32dd07300e5 0x28240394661a216) (w 0x19ce6a780728cdb 0x1ca33ccc6100e5 0x1bdc0394689a1b2 0x1a8e89b80728d37)) (q (w 0x296a031c06300e5 0x2c2403946a5850a 0xd961b280728d5f 0x1ca358c28512a5) (w 0xbfc03945778aee 0x17de2fb807285ff 0x1ca361cb1f00e5 0x199403946cf92f6))) (q (q (w 0x1b465aa80728ccb 0x1ca089c11300e5 0x3674039402b8056 0x1bae6de80728da7) (w 0x1ca17cc2f900e5 0x594039425784ae 0x134e269807282cb 0x149237ad07900e5)) (q (w 0x2e2c0394525850a 0xde01b80728def 0xb32022c2850089 0xe1c0394285850a) (w 0xe1e1c68072859b 0x1ca1c6c41300e5 0xff403942338466 0xaae155807287fb)))) (q (q (q (w 0x1ca209c6a700e5 0xd479d405b80b6 0x16c024823280e7 0x10be217887e80b7) (w 0x11ba353c47d0fe1 0x647b341498292 0x2d42d046ff863a 0x12340a447058f6a)) (q (w 0x47450e87f48293 0x10e41ac470b8f6a 0x1144200858c86b3 0x123451685a3181a) (w 0x2bcc060838c8873 0x64461838d863a 0xf0466444518672 0x8a38cc21f0e1b))) (q (q (w 0x2e4450184e301fa 0x161c2398c9d0c4e 0x1cc27487b52222 0x183418e84510e32) (w 0x1fb44de89af128e 0x16aa011c3392122 0x6c1938b0505c6 0x1cb43a2837901ee)) (q (w 0xa4c11e8073060e 0x3bb415790211eb6 0x1f4c01189c5071a 0x438c84d875f0eda) (w 0x230c4a3860d063a 0x26bc4d088f70032 0x171200dc339137a 0x2eac66486831c5a)))))) (q (q (q (q (q (w 0x1d447f837504e2 0x390438581491142 0x19544a3860d063a 0x2632011c3390036) (w 0x19dc47f8ea306b2 0x332440c87bf143a 0xddc18e9091215a 0xce44a38023138a)) (q (w 0x2534607401b8036 0x19f2011c3771242 0x2c2a11ec5bf0b72 0x5c1bc4307985a) (w 0x804534872d064e 0x74411b8f6d0e0e 0xcd4199804706aa 0x8f403982af0746))) (q (q (w 0x3d6c462435985c6 0x194166438d917e 0x285479287c2859b 0x121c47b849488a3) (w 0x14a419c83350666 0x1df438b87fd047a 0xb8c84890e32136 0x6c2e4860d1e2a)) (q (w 0x6c1358f64890f 0xfb41cc8102892b 0x1cc2e4860d178a 0x6c24384951276) (w 0xef429b81028a53 0x28540e388410366 0x24ec29484231116 0x125403985c90c1a)))) (q (q (q (w 0x53a081c01b090e 0x2c2c19387710042 0x3ee40fa87cb17fa 0xce447b898d095a) (w 0x1cc2e4860d178a 0x426c3fe90e30eda 0x30b416c402185c6 0x1c5c010833909d2)) (q (w 0x121c00d831d21c6 0x1682010c103092a 0x10648c83bd0082 0x6cc6c780bd02ed) (w 0x18e205ec035036a 0x3c945224103943a 0x1faa0bbcc3b142a 0x30ec50a87d114f6))) (q (q (w 0x121e18e873085b3 0x19dc4c68bfb040d 0x228433a89c515e6 0x3c5417184870672) (w 0x86010801b0b92 0x81e45181c710b1 0xffa24acbed1125 0x426c19a833306e6)) (q (w 0x26844de8f5b1bae 0x3c54171833911ee 0x8400d85c90c1a 0x1061cc804087ff) (w 0x7d414e84b10d01 0x1c1c193874503fe 0x4dc11b8be503c2 0x1ff43b98355008e))))) (q (q (q (q (w 0xcd4199876d0e2e 0xb8c871909b0746 0xce44a388f71342 0x18347b283ff00e6) (w 0x8400d826b0b92 0x109c200849c808f 0x303a0fac6bb1386 0x22842e38375132e)) (q (w 0x8c4e282850f42 0x3c54848877d0672 0x11c010801b063a 0x3dc0ff83268047) (w 0x222c0be8948846f 0x10440c87bf1272 0x42448568677143a 0x251c039804707da))) (q (q (w 0x287447f417d8046 0x2bcc19c83570cee 0x84871876d046e 0xb8c0118073008e) (w 0x6e00d86b502fa 0x259a010c2af0cb9 0x73451240239392 0x11c455083750a9a)) (q (w 0x4dc0ac802f1756 0x37c54381b70e6e 0x1242ef81f7064e 0x1ff4871876d0a6a) (w 0x116c171801b2136 0xb428b8a42805f 0x27d48b48137036e 0xc740178577046a)))) (q (q (q (w 0x27944d7402d8036 0x4dc0ac8132805f 0x4ce00d84ea808f 0x2f0a0bec3851d49) (w 0x5f47fb8333056a 0x25240f88bb300aa 0x25044a183350266 0x1f8449d893f1ee2)) (q (w 0x26aa0e6c01b214a 0x2e444c408b8116 0x22ec19b881f10ea 0x9ae00c8ad6846f) (w 0xd5618e85a9005d 0xd541abc26b0cf9 0x6c84d87fd02e6 0xd5609981cd05c6))) (q (q (w 0xe664d88e73109d 0x6c0ccc31d0331 0xd5402381b287ff 0x22b2023c1cd0266) (w 0x6c18e801900b6 0x196486e86ec8267 0x1342c884610ab6 0x12cc34982450316)) (q (w 0x1e94340867d09ae 0x426c3fe90ad0f7e 0x18ac3168627208e 0x42943f084110c26) (w 0x118426a8762839b 0x62c02685910a8e 0x73416d8bc30e1e 0x411c20886130c5a)))))))) (q (q (q (q (q (q (q (w 0x1efc3d28133126a 0x233c85287e1215a 0x25047b8893f1276 0x250c19a80471272) (w 0x269c42041338036 0x15449a8e1902fa 0x7c45d987e7081a 0x24e419a81331292)) (q (w 0x24fc7b889411286 0x6c85287e11276 0xb437f4055808e 0x16a41ab402d80aa) (w 0x5cc84d87fd046e 0x15400d802d05c6 0xb600d831d00b6 0x4b2099c01b15c5))) (q (q (w 0x3d42085c9970216 0x8f43a188030672 0x426c3fe85a9066a 0x4b61b9837105c6) (w 0x74446e904711a9 0xce42ac8baa82e7 0xbc0b9812d02fb 0x4cc85287e1063a)) (q (w 0x11c02a802d0d9a 0xb61ff86ff0336 0x29da017c3c107d9 0xb8c023c3070032) (w 0x1ff42758073005e 0x32ca017c01b2136 0x24d41e58f87064a 0x24fc4a0893905da)))) (q (q (q (w 0x11c03940558036 0xb8c00d909b0ffa 0x1ff4275802f00aa 0xb4039801b2136) (w 0x330a016c01b0332 0xbe0c9874305ca 0x1bc4810826502a6 0x17ac2f78cef0666)) (q (w 0x32fc4a089430402 0x233c49d893f1ee2 0x1d7c848877d063a 0x426c3fe87d321c6) (w 0x40ca023c02d0036 0x1561718b3f0742 0x189c0a78fb5158d 0x408465c81e103fe))) (q (q (w 0x279455082af066a 0xdc41b980551356 0x321c59f895706de 0xb8c11e8133047e) (w 0x42443f6831d008e 0x426c3fe90e30ebe 0x42d2023c6cd005a 0x140c0c986810612)) (q (w 0x17bc07b80ef2042 0x250c1dc8201160a 0x24fc7b88cbf1282 0x438c3af831d1276) (w 0x6c84d87fd0fa6 0xce41ac40ef805a 0x438c38b876d1366 0xb400d909b0ffa))))) (q (q (q (q (w 0x11c03980ef0d9a 0x4b611f82a081ef 0x11c03980ef01ee 0x11ac49a4047805a) (w 0xf0c206845d08e6 0x2c145d98b5b0de2 0x25044a189490402 0x42443f6893f1ee2)) (q (w 0x426c3e990e30ebe 0xb400d90a50fc2 0x1540d540ef808e 0x3bc09982e3047e) (w 0x438c3af802d008e 0xdd416c88a0805b 0x540be8af31ece 0x3c5400ac339063a))) (q (q (w 0x64456402d805a 0x1560e88956808f 0x65427380cd0995 0x32e2066c57d2062) (w 0x424419983890fda 0x3be19c82af1bae 0x1f423e860f08c1 0x1f6207bc2d318da)) (q (w 0x35a400887c90432 0x28545e283bd1b66 0x27e04f87ea8267 0x161c2e1833908aa) (w 0x285461d87b52222 0x53e18e80191ece 0xc7419c8a0f12a9 0x3c540a783bd170a)))) (q (q (q (w 0x66418e8cc9063a 0x1fbc05e414f8036 0x5ce1de80fd0f72 0x114422a843b013d) (w 0x161c8888c3b048e 0x71c44d409f942a 0x307c422419590a2 0x307c44c419b909e)) (q (w 0x1cc0cd81c7111e 0x6ae21285a28337 0x6540cd84731456 0x4cc04fc09f092a) (w 0x4ce35a90910fda 0xd40a88bc91fe9 0x7340998b84839b 0x16c3548f1502e6))) (q (q (w 0x53c00d802d0d6a 0x21fa02dc31d0dfe 0xffa099c8590392 0x5dc103405b80b6) (w 0x5de18e82c682e7 0x161c8888729048d 0x286419c8fe683ff 0x44440a84207855e)) (q (w 0x2b8c10383c10b2e 0x1d7c0168f1502ee 0x16c00d814f21c6 0x21e40e2889c840f) (w 0x262a07ec3bd01fa 0x2d5c51e85490782 0x6c354820701fa 0x16c0a78f15005a)))))) (q (q (q (q (q (w 0x170a016c01b0332 0x16e4d188910926 0x23dc4d785a9063d 0x5f41b98339136e) (w 0x1f4c00c86cd0caa 0xb8c84d87fd047a 0x54016801b1e2a 0x1acc4da40159e2a)) (q (w 0x15dc69d846f01fe 0x97c80f8465212a 0x1ad42d7801b063a 0x453207ec02d0756) (w 0x2bca0a7c7b517fa 0x228451082a300b6 0x26bc4b583cb029e 0x42b43db8f150672))) (q (q (w 0x1ad407e83ab14da 0xb418e80150dfe 0x29c50e881280b7 0x11cc0d5417d9186) (w 0x125471681950336 0x6c18e80bd077a 0x53a05ec02d0d0e 0xce44d7896b0796)) (q (w 0x3f485687b7017a 0x16c039817d0d6a 0x560168019002a 0x1ad202dc5871eed) (w 0x102421240bd825a 0x3ddc24f89970146 0x1adc15182ad10ae 0x544db90e30ebe)))) (q (q (q (w 0x303a051c02d0036 0x121c450837502ee 0xce44a390910efa 0x3f6016831d002a) (w 0x28747bb80a110cd 0x71c20740a18b0e 0x1b34050888b038a 0x26dc05e80a28143)) (q (w 0x5407e80a10672 0x17f200ac02d0036 0x5cc09940a1995e 0x5600a91628147) (w 0x19dc4508a1f1319 0xc742c4887d143a 0xce419b802d0036 0x1c5c8488819002a))) (q (q (w 0x3c5485687bf21c6 0x127c0328890802b 0xb650e8e968037 0x2f642881c910ed) (w 0x6b207ec4bd0aa9 0x22aa096c6b9002a 0x4ce00c80150d7a 0x1242808a870e6d)) (q (w 0x5ce35181b4829f 0xd4119913b0365 0x5f600a881082ef 0x98c15c8303022d) (w 0xdd42478ff70ee6 0x246c30681178276 0x26c444892d124a 0x65600a8449002a))))) (q (q (q (q (w 0x420477080b922e9 0x1c042068427116a 0x22b401b86bf0312 0x65400c90ad0f7e) (w 0x6540b981950d72 0x157428f86de832b 0x10ec13588c513d6 0x12b484085411dc2)) (q (w 0x1cc2068427116a 0x1fb445b88a51186 0x22ec84888191016 0x66685687bf0032) (w 0x22fc0cc8e190361 0x1ae40ca80470032 0x540ca809902e6 0x5400c8448808f))) (q (q (w 0x177c0248118832b 0x392c2e881f70786 0x426c2f585a90fa6 0x230c45e88bb117e) (w 0x65208cc0470032 0xcbc84a419b8d7e 0x44ec02f81b70357 0x53c0cd87011cc2)) (q (w 0x11c0ca81190532 0x3132023c1950d72 0x17ac74b915f0876 0x1af40ca405f917e) (w 0x189c5af4047808e 0x2f8c237840d0c26 0x39140234119891a 0x206c2ad811a8337)))) (q (q (q (w 0x12340cd88c506ee 0x11c00c88c3115a 0x5260a480468237 0x10d481e81ab20f5) (w 0x53c2468be3187e 0x65402381490532 0x1afc89a411b8236 0x11c246803708de)) (q (w 0x11c08d8227032a 0x65435e81950d72 0x52624684c88237 0x28b45fb85c30e11) (w 0x53e0b9848d0036 0x168c3848531089d 0x5dc246801b145a 0x46c04c8047029e))) (q (q (w 0x26435e8019002a 0x2f32023c0150236 0x24a47ad811b854e 0x249404c892d1262) (w 0x11c00a891b1196 0xa9c6eb414f8c1a 0x229445b88bb1eb6 0x6445f88c3115a)) (q (w 0x1f247ad80da82e7 0x42443f688d10f86 0x11c871875f00aa 0x5de08681b481b7) (w 0x4dc67f40db81b6 0x36c4c687eb2102 0x36943908701081a 0x26b42b086bf0312))))))) (q (q (q (q (q (q (w 0x426c3fe90ad0f7e 0x11c306814f02e6 0x53c306817318e6 0x36e0a786b9008e) (w 0x6445681991075 0xabc01986270d72 0x6445f88c31176 0x11c06d90910fda)) (q (w 0x3b043f54173829e 0x444086886311be 0x26b42b081b501be 0x11c85687b700e6) (w 0xd40b98da5029e 0x36e0a786b901b6 0x24b47ad870d1265 0x11c00a891b0132))) (q (q (w 0x11cc8888880829f 0xabc1c68a0b1442 0x22fc46188ad1176 0x65602381738032) (w 0xd141a3840710fd 0x28841b7837106e6 0x1fb41578dd71eb6 0x3b0443c4199a122)) (q (w 0x12431e81991312 0x37c086810510c2 0x42b43db80db036a 0x11c0a786bf0312) (w 0x1f440d94199832a 0x26f41578a211142 0x6540238199128e 0x66e7f590208333)))) (q (q (q (w 0x6540cc8c73029d 0x31ea0cac14f0d72 0x17ac626843b0782 0x22fc46188bb055e) (w 0x38620ccd0910fda 0x43405e880919c2 0x108a0d5c1b5120a 0xe8c64d41ad948e)) (q (w 0x24140d98137035a 0x11c00c81990356 0x31cc06d814f032a 0x36c0a781950332) (w 0x45d206dc019008e 0x52406d414f943a 0x65643087ea81b7 0xf04384873918f5))) (q (q (w 0x2884246890c8333 0x22241ba8dd7125a 0x11c00a891b0136 0x3fda023c0db0d7a) (w 0x204402341ab921a 0x375a023c01501b6 0x36e04d888906ea 0x1d5a034c04900d1)) (q (w 0x3d6c52241ad86de 0x6de66d846c8363 0x71e61d8e5f0361 0x24b20d8c1b10f91) (w 0x36e00a891b01b6 0x2ab43bc89971265 0x1fb440c855b06ea 0x424429e88890bd6))))) (q (q (q (q (w 0x26c07c89291262 0x11c00a891b125a 0x187c27f8d288393 0xa6c1ad824d081a) (w 0x81e0fb82a3140e 0x81c49080e31fed 0x1afc0c490011386 0x183401b857b0f5a)) (q (w 0x22dc45288c3135a 0x42443f688bf1162 0x1f5400c88ad1176 0x81e02381c915d2) (w 0x81c45e8cbd204d 0x22fc45d88c31162 0x72457487d50032 0xb9c4c04207808e))) (q (q (w 0xf2c5928789077a 0x6248008481003a 0x81c45a86bf0b4e 0x2b6454688b7114a) (w 0x2ba43ea8a39214a 0x20dc0e490ad0f6e 0x22c446185eb101e 0x22b445d90910fda)) (q (w 0x81e00c88bf008e 0x1dc4a489030c79 0x2bc44504219928e 0x25b47d68a988467) (w 0x1f542f58cbd17b6 0x38846dc423795d2 0x4340b587c31192 0x6cc48280df0222)))) (q (q (q (w 0x11c35f8189036a 0x7220b5c2070392 0x2aac420423f8d7e 0x11c4a38935127e) (w 0x25740fd8bc6849b 0x59c8078fe483f7 0x59e46081fb0796 0x6240da80df020a)) (q (w 0x5ac85687b7047e 0x5ae10381c9008e 0x1afc0c48bfd223d 0x13ac4b641c99312) (w 0x11c42282bb1242 0x39ac1dd83b2840f 0x5641238b8f0b46 0x36244d341598ae6))) (q (q (w 0x3b9a11fc047108a 0x4ec1d48c670e82 0x247c1d588890312 0x246c46588ab0136) (w 0x1ae429a8047002a 0x1ae4494413b82d6 0x4ee0b580150276 0x35408b882911d9)) (q (w 0xdd44ef883f0756 0x247c4918eb11112 0x2494455892d0136 0x5ac02380151236) (w 0x50448440d58276 0x4ee8ba81179982 0x4b406a816b0d71 0x4b606d80d582d6)))))) (q (q (q (q (q (w 0x21820a0c17301a9 0x23440d8816b877a 0x19346b48c730fd6 0x5ce06a812d0282) (w 0x81a0d8c6bf0259 0x24844b5802306a2 0xdd484887ed16ae 0x86402380d50d4a)) (q (w 0x97e65e8444840f 0xa6602381591142 0x26bc1cc83510879 0x4b400a82070532) (w 0x294c84887ed1242 0xdcc1858ae90faa 0x1a941ba81b10312 0x50410c80d516ae))) (q (q (w 0x6c40ac892e8363 0x50402381730d4a 0x4b435c80d5025a 0xdd41a8806682b3) (w 0x25ac0118d891eb6 0x11c5748ab7126a 0x8e06a8dd706de 0x251c03b8347081d)) (q (w 0x71c0b587ea80ef 0x5ae6398e5f1876 0x5ac450825f1541 0x8c03b8f5b06ea) (w 0x4b46eb86bf0312 0x2adc0a0808d01aa 0x26aa011cae90faa 0x1edc01189670392)))) (q (q (q (w 0x5040ac8047215a 0x8e09686b9025a 0x2adc1cc808f01c5 0x11fc21e407795d2) (w 0x161c8888351048e 0x6bc185801500ee 0x294c02a8b57156e 0xdd47ad804715d2)) (q (w 0x1afc0c48dd706e6 0x224a03bc0d5025a 0x2a84222823f0d4e 0x6248048077106a) (w 0x9347ad83750d7e 0x2ba46eb8ab71472 0x1ae409680d5008e 0xdbc0ff4077825a))) (q (q (w 0x18344df8ab7088a 0x248457486a515e2 0x26f4429898b0a92 0x2d5c03b89431356) (w 0x56406a80470046 0x5445586bd0047 0x18746c340778032 0xa8c66481b50366)) (q (w 0x26c44483751fee 0x1dc35e80151236 0x8c35e80db0046 0x1de4828a808047) (w 0x4ea046c127106d 0x1fb40fe408f8032 0x11c4589091011e 0x6446188bb0bd6))))) (q (q (q (q (w 0x22c455f808c811f 0x23c0be8022811b 0x140419783d0811f 0x3f940fd40d5836a) (w 0x1cc4cb84eb0a36 0x354197832081b7 0x26404781b50366 0x327206ac0150046)) (q (w 0x280c2d1862708e6 0x49e4cb83bd00ae 0x96c52c864d0861 0xd40238b8907f2) (w 0x241400a80230132 0x26b45748ab7024e 0x54011809918e6 0x26435c80d5011e))) (q (q (w 0x36a093c0150046 0x42b43db83bd17fa 0x26206dc023008e 0x4b600a8023120a) (w 0x26dc09dc34710ed 0xddc0aa8a448283 0x4340d981371936 0x27440968141036a)) (q (w 0x8c04c8c7301b6 0x49c06a808f002a 0x8c00a80990d72 0x36e02081cc81ab) (w 0x54472f8c3b14b1 0x35402380db120a 0x8c04c808f18e6 0x5404c86b9002a)))) (q (q (q (w 0x27c0e640db8046 0x27e5748ab709d6 0x54416f8e5f2071 0x28c1bb8905017a) (w 0x2ba455b824d013e 0x8c04c8c73008e 0x26406d86b9002a 0x354011808f002a)) (q (w 0x5401180990d7a 0x22fc03b89bc811f 0x5401180990032 0x45d450e8023811e) (w 0x137481340778032 0x22c4456830d117a 0xd1457487d51176 0x153c41b8bd90e92))) (q (q (w 0x230c01180151156 0x2294848877d116e 0x26b400c804722ea 0x18d40a28352811f) (w 0x5fc36b85690ace 0x195404788c504d6 0x1f548528a711176 0x1c3c84d89e715d2)) (q (w 0x45d42a788370566 0x22941a08ff70046 0x22b41ba8345116e 0x22ac35c80191186) (w 0x220435e8019002a 0x5400c88ab00ee 0xab42a78836811f 0x22b41ba80231fee))))))))) (q (q (q (q (q (q (q (q (w 0x1dc44091750032 0x8a03bc019011e 0x23e03b80190206 0x3ddc2b984810d71) (w 0x23c3848c7b164a 0x1cc00a88ab0046 0x11c00c8077006a 0xd045dc40198266)) (q (w 0x297c54f81aa80ef 0x23e011849f0d0e 0x287472f8c3b0329 0x27e00c8c730046) (w 0xef40c48b470275 0x3ddc2ad810b0cea 0x1de44a440a38046 0x24d449c80a3153e))) (q (q (w 0x8c7bb855b008e 0xef41a388548147 0x127c2d28655008e 0x8c84888190146) (w 0x115c56e8ff68147 0x3034051858d153e 0x3e47bb808f013e 0x54011849f0b4a)) (q (w 0x20c08581888147 0x263447f88a11c26 0x1efc04f80a3128e 0x438c85688190e2e) (w 0x3e4047855b2122 0x3ddc00a849f0b4a 0x2f1400c408f8046 0x1d42bc8bae813f)))) (q (q (q (w 0x1742051c023008e 0xf2c2d491650d92 0x128c1a386ef10ea 0x1d405181890276) (w 0x11c2b886bd0d7e 0x8c33b8cc9178a 0x1edc57487d50032 0x137431a4075a15a)) (q (w 0x5fc3a486d70ad2 0x6245ec82b30d2a 0x217c435883310fe 0x60c35f887110ea) (w 0xd041a283470c7a 0x1d454f8ff70d7a 0x2ba43be88190faa 0x195402380152122))) (q (q (w 0x19dc6648bc5011e 0x12aa051c0190046 0x1d454f8ff7068e 0x19dc051809f011e) (w 0x2a2467f40758046 0x14d401b84170fd6 0x281c23d8b788147 0x26dc2d489ff0442)) (q (w 0x6241e587dd0146 0xcfc35f89af0e1e 0x28e43ea82b70566 0x19545748af10d7a) (w 0x11c4b588f71342 0x228443e808f10ae 0x8c33b8cc9178a 0x28e03a89470032))))) (q (q (q (q (w 0x28c04f82ad0465 0x23c03a894710ae 0x39d454585a480eb 0x424444485a11032) (w 0x26c49880f91246 0x8c32a80151236 0x1f0c71089ee8147 0x30ec0c488df1192)) (q (w 0x287408e8e5f18e6 0x1d400c8023008e 0x17042978bca817b 0x18f206ac1051122) (w 0xa8c1a380d5085e 0x11c1388a9f1fee 0x2f44d690e30e2e 0x424440c90ad0f7e))) (q (q (w 0x6401180750146 0x36e482801881ab 0x21ba081c04713a9 0x6241a381830df2) (w 0x35409d863d0d7e 0x42b43df80db0206 0x1af403a80a3017a 0x157a06ac0750146)) (q (w 0x26dc021878f08f6 0x88c138902d03c2 0x20c11a82630546 0x1efc3048c6b15e2) (w 0x23fc45088190e2e 0x2f484890e3215a 0x8c05189ad135e 0x25ac47b89a1128e)))) (q (q (q (w 0x215c03a898d008e 0x28c35e808f01aa 0xf2c807404380ea 0x2ff40fd88c11fca) (w 0xd403990ad0f6e 0x8c50e8019008e 0x26435e8043013e 0x40e203ac0150086)) (q (w 0x26472f807518e6 0x1d600c80150086 0x5402180db0131 0x19346b48a44811f) (w 0x3fcc54f8df11036 0x3ddc24f855b00ae 0x8c00a8099006a 0x10c00c808f02a2))) (q (q (w 0x31cc04c405780ea 0x20a00cc019002a 0x1efc38b887d0cee 0x42b487181c51032) (w 0x15c27488a12122 0x8c02180750032 0x26e472c89fe8033 0x19dc66440439362)) (q (w 0x41440c440238046 0xbac1d580ab0166 0x1edc13182230682 0x50c8568ff70ee6) (w 0xdd4011892318d6 0x24c4494809b1112 0x5448d8925123e 0x1ae2011c019008e)))))) (q (q (q (q (q (w 0x6435a80230032 0x5600c8015073a 0x109c15540198696 0x26b435c801504aa) (w 0x8e00a84270906 0x11c4325854d062d 0x76435683e115fa 0xd840b78de5160e)) (q (w 0x11e00a82530386 0x15e4d781f11389 0x26f203ac0350d81 0x32a4562408380ae) (w 0x5468b836d09be 0x26ac18784f4811f 0x231201ec015007a 0x16a44d8409f83e2))) (q (q (w 0x2f617780148147 0x5206ac2f10029 0xe4400a40db85e6 0x4161c780148207) (w 0x52086c2510029 0x267400a411d84aa 0x4b60b88014824f 0x52099c16f0029)) (q (w 0x5b400a413b82c6 0x50e0b480148283 0x520a2c3630029 0x57c00a415586be) (w 0x55e0ab801482b3 0x520adc15b0029 0xdac00a415f86ce 0x5a61b4801482c7)))) (q (q (q (w 0x520b5c3970029 0x64124416d86da 0x5c600c82e882df 0x520b9c2f70029) (w 0x94c00a417d8386 0x60e1ae801482ff 0x520c4c3950029 0xd8400a41ab8726)) (q (w 0x70e00c8a3e8363 0x520e2ca7f0029 0x121400a41c7858a 0x73669f80148393) (w 0x520fdcd810029 0x6427841fd89be 0x81e27d801483ff 0xfda10cc6430029))) (q (q (w 0x2c0400a42218032 0x8be11780148467 0x5211fc8db0029 0x3aac00a42478a12) (w 0x93600c8f1c8493 0x52128ced10029 0x3eac00a42538aa2 0x96e2ba801484ab)) (q (w 0x5212fc57f0029 0x40ac00a4263a06e 0xa666c6801484d7 0x52150cd830029) (w 0x176c00a42a78baa 0x9ce13980148567 0x5215bc5dd0029 0x2e3400a42b99fb6))))) (q (q (q (q (w 0xb664c18014858b 0x5216dcb530029 0x18bc00a42e38bf2 0xba677b801485cf) (w 0x52175c9c10029 0x2ef400a42ed8c82 0xbc6322801485df 0x52179c6470029)) (q (w 0x195c00a4215842a 0xc1e336801485ef 0x52125c24b0029 0x192c00a43099d1e) (w 0xc3e3e28014861b 0x52190d0df0029 0x120c00a432598a2 0xcfe31f8014866f))) (q (q (w 0x521a5c5b50029 0x18c00a4351954a 0x93e127801480c7 0x521a9caff0029) (w 0x317400a4355a2f2 0xbfe17f801486af 0x521acc0190f4d 0x16400a435d8bee)) (q (w 0xd7e361801480b3 0x521b0c6cf0029 0x44c00a43638da2 0xd9e68b80148227) (w 0x52122c0190489 0x1b4c00a402b8056 0x7ce00c81f286d3 0x521b5c6eb0029)))) (q (q (q (w 0xb2400a42f985f2 0x8c611880148593 0x520b2c1650029 0x134c00a436d8ede) (w 0xdce806801486e3 0x521bac3ad0029 0x21a400a43778dea 0xcee19d8014871b)) (q (w 0x521c7c01916f5 0x308c00a425984b2 0xe4e40b80148723 0x52170c01905c1) (w 0x641f24015945e 0xe5e00c83d2872b 0x18da00cc0190351 0x6a60b5838d0afa))) (q (q (w 0x20fa1c6c4650019 0x1a021ccc92d134e 0x3ac05580ad1bc2 0xd9c117838c873b) (w 0x49c262834a845f 0x2ae44e2434b86d2 0xb0c2a543a3936e 0xeb635f80588753)) (q (w 0x155a1d9c6bf1165 0x249c21982832052 0x5fc08e81030af2 0x24cc753867a8773) (w 0x227c0d343d19bc2 0xf4e03283391ece 0x43021f2d083135d 0xce468c43ed8f0a))))))) (q (q (q (q (q (q (w 0x172c80f43f78506 0xffe109833087f3 0x2c1a200c20b0661 0x10260c1840781aa) (w 0x3792207d131009d 0x27a42cc44119802 0x24a40f88932882f 0x10be1b781628847)) (q (w 0x30244db4431882e 0x247a219c3a312d6 0x10ee4948923208e 0x26ac4c4904712cd) (w 0x11165868206887b 0x11260e6841102bd 0x113e4ae87cf1311 0x4aa228c5b306b9))) (q (q (w 0x3d41cc412b86be 0x42047cb43999e02 0x29b485690cb0f7e 0x11140fe820688ab) (w 0x3a241af82a088af 0xb8648a82e088bb 0xcea235cfd116f9 0x25720d2c1a5026e)) (q (w 0xbbc1c642c18582 0x115a23fc11d0c76 0x16a41704457935a 0x1f8c4d889b91c4e) (w 0x438c24583af15d2 0x6dc4e9846e85c3 0x62412944818b52 0x2f9c730400f801e)))) (q (q (q (w 0x94e11882ff1582 0x94e129835f07f9 0x9ac0e288291191 0xff655d8143026e) (w 0x249a129c2530369 0xbae17581050356 0xc3c4268cdf0ff1 0xc3e26c83690d82)) (q (w 0xcb436083e10241 0x48442685548907 0xf2242c3e108de 0x162430b8b932316) (w 0x89c57487e3090a 0x1c8c11a840d0906 0x8c1878007064a 0x47456d8368807b))) (q (q (w 0xc3c19d808e861f 0x23e01e86c103fa 0xc3e2b88c110aad 0xb5c22f8aed0145) (w 0x20c20b836f02d2 0x12e418782350b12 0x2b1484d87fd0946 0x7f4192811d027e)) (q (w 0x28e0478007007a 0x325c20582970061 0x1f7c3fc86511776 0x143428880a30b82) (w 0x12e4187817d0a2a 0x7f408e813f158a 0xf40478007064a 0x138c67a83be8063))))) (q (q (q (q (w 0x23e2b680fc807b 0x16c41a58c270079 0x23c0248023045e 0x28e0bf834a811f) (w 0x8ba07ec3991ecd 0xc419d85b10146 0x155c3ff859c83fb 0x142c8868cc8861f)) (q (w 0x42b43db8ddf0a36 0x1fe43b5894514da 0x1edc6ef851b061e 0x1c0b4836f215a) (w 0xcec0028ac50946 0x7f404783ab14da 0x14562868d0062 0xc4047833b03fa))) (q (q (w 0x13cc0c180c8800b 0xeec1868c350dd2 0x144428b850f1636 0x5fc71a89f5084a) (w 0xc6002833b0d82 0x1092047c183160d 0x1e845a2846f07ae 0xf844fa41fd891a)) (q (w 0x1b040fe803106d2 0x2552018c0050676 0xe661b7834b858e 0x57420483bb82d2) (w 0x33241f384ce87af 0xa0c54983b70976 0x1b043d08251124e 0xcec0be836907ae)))) (q (q (q (w 0x14647438a928813 0x355449386af0817 0x144c20480d5018e 0xda41eb87a10d82) (w 0xf5e0bf817d0676 0x10421ddc3bb1709 0x249a1ddc3bb17a2 0x10260be82510ce6)) (q (w 0x1b9431384690b11 0xeec2048bd11802 0xcec01883d7000e 0xc60be8235000a) (w 0x27e45d809f1179 0x26144c781f1130d 0x108c19c80828777 0x102611a83d78b12))) (q (q (w 0x8d41b483d702b9 0x23021ebc33b0062 0x24ca20bca6d01d2 0x3d9c04183390bca) (w 0x27d41f08a6d0b12 0xcec85687bf07ae 0x89c0188235000a 0x462a1ebc0310676)) (q (w 0x8b4027445fa08e 0x2622116cdc71ca2 0x117c21e43bb8776 0x11ac1dd858908d2) (w 0xcec57487e3046a 0x22c482388b4887b 0x263a22fc8bb117a 0xf1c13089dd208e)))))) (q (q (q (q (q (w 0x3fdc2c48a1d1606 0x98657487e31992 0x10f413082a30459 0x8d40be803107ae) (w 0x1622018c0050676 0xe640ae42618862 0xc419281630733 0xc4089833b04c2)) (q (w 0x1abc0fe840a84c3 0x1c06380bf001e 0xd9c0b686c10a26 0x3e205fc7a1064a) (w 0x9e45dd8b4d0672 0x21ec5e74325891a 0xce4491809b1112 0x194141832511a6))) (q (q (w 0x44c13080bf203e 0xc6002833b0062 0x4741d5840f1cc1 0x91c54140bf82fe) (w 0xc400280be8227 0x1ba41b783ec817f 0x11b401e8425089a 0x2fc1518e351cc2)) (q (w 0x1aa40bf800521c6 0xc41d5811d0b2e 0xbe41cc8368817f 0x98606d8250848f) (w 0x33447cb809b07e9 0x29b485687151e02 0x249c2a58246864b 0x91e0be803104c2)))) (q (q (q (w 0x21ec1ccc339113d 0x91c16183ab064a 0x2fc08e80051ece 0x5f40188261124e) (w 0xc41d58e60817f 0x91e002811d02fe 0x441c29f83390745 0x73c05882d10f5e)) (q (w 0x33441c787710096 0x1c5487180f5102a 0x2ba43f190ad0f6e 0x24cc1c590c08097) (w 0x2e12192c09b1112 0xc947b3804b8096 0xa8c1e183e114da 0x91c009840f13ea))) (q (q (w 0x1df40bf82350062 0x47400280bf2122 0xe3c0a68b02848f 0x7dc027438f81ea) (w 0x44c49943d7871e 0xc41d541139246 0x42b438a83d687eb 0x2e140898a6d21c6)) (q (w 0x2fc11a803107ea 0x4740028247086e 0x27ec5b9411382fe 0x22f446288b1116a) (w 0xbe686e82f887eb 0xcd486083331931 0xb040e78e59098e 0x20541c7804b035e))))) (q (q (q (q (w 0xeac5368b8501ea 0xa8c19282f90026 0x1c5412383f50226 0x42b4871877d0fda) (w 0xc400280bf2122 0x21ea025c11d046a 0x107413e80e9077a 0xf5c491809b1112)) (q (w 0x29b485690e30e2a 0x18147b382830756 0x1413089270506 0x12c1d5817d023a) (w 0x4f42fd40058062 0x3c040d38cd11f2e 0x2fe856871514da 0xa8c14190dd0565))) (q (q (w 0x5f40258005045a 0x247a002c031023a 0x24ac4448933107a 0xce4018c9230136) (w 0x16002822e8097 0x1ba402388270619 0x11e0d8811d0ae2 0x44e49584231259)) (q (w 0x14ac1f081210a31 0x37c40a891714da 0x48685687152196 0x48404fc09f117d) (w 0x4cc1b480470226 0x47411a8005026e 0x38d4287826c808f 0x1b040bf811d1582)))) (q (q (q (w 0x5f46f28b070d5a 0x11c08e80050362 0x44c2048b82808f 0x11e0238235023a) (w 0x11c36081fd044d 0xcf41f24047823a 0x3e4295867b0db6 0x209c62f8bef0946)) (q (w 0x37943748693061a 0x7f684d87fd0ae2 0x214c42881f1109d 0x245c3a081f191e2) (w 0x1c540d390cb1832 0x44c235809f215a 0xf4c19241fd83fa 0x42443be822d0546))) (q (q (w 0x6ea123d0ad0e2a 0x15bc12341bb882a 0x8d409b81fd0d82 0x11c00281b102fa) (w 0x3142664261823a 0x9f621d892a84db 0xc6413681eb0051 0x14ac6f28b07077a)) (q (w 0x33047cf81ec8053 0x25e29580971212 0xa42358c1903e2 0x1c543118a6d034e) (w 0x245c06f90ad0f7e 0x117c09b90cb04fa 0x22e2014cae90fc6 0x3441f383b707a6)))))))) (q (q (q (q (q (q (w 0x5d43d080c5099e 0xa450e82471f3e 0x432c536827d122e 0x1f8c130845f0c46) (w 0x42b457487150f7e 0x5f40bf81b1008e 0x1409b8235023a 0x1b0432485a08053)) (q (w 0x1b04488859c808f 0x11c1ae86650cce 0x189417b901f0a9a 0xd2c4964047935a) (w 0x346081838c818b 0x15c44ac81ed82be 0x14014813306c2 0x24ac65b892c83e3))) (q (q (w 0x425409081f71252 0x98657487d509b2 0x22ec45f85eb1899 0x89c84887ed04c2) (w 0x4dc015901f0546 0x7c40028029008e 0x245c3a0839884c3 0xb7c496426d834e)) (q (w 0x9f6498892b1266 0x32a136c36f04da 0x9f40c28181189e 0x7fc392826504ce) (w 0x7f40e8804d06f2 0x9b416d81ef0602 0x69c865839d002e 0x1c54848872b026e)))) (q (q (q (w 0x98484d87fd215a 0x7c42768029008e 0x32e7b380050276 0x984065836b048d) (w 0x1409b804703e2 0x1ce416a40478052 0xddc23283071f3e 0x32e4d6835d06c2)) (q (w 0x32c2468a490d81 0x1362065c9ad14ba 0x32c36082ff15f6 0x6060238029000a) (w 0x162c1b783390189 0x42b438a90cb034e 0x4dc1b084491ece 0x60422b8029000a))) (q (q (w 0x25c1cc4185808e 0x69c53680df122e 0x4dc31180312196 0x42b43df8715000a) (w 0x614023818108ae 0x28747cf40979ece 0x21ec14189170436 0x69c2829095203e)) (q (w 0x42b438a81372196 0x2c8c27b901e830b 0x1efc45a90450ab6 0x184c3138137215a) (w 0x22ec46b88b11c0e 0x115c45e8ae90fc6 0x459c23987a283df 0x91402681ef00ba))))) (q (q (q (q (w 0x12a4259862704d2 0x151c309855b088e 0x381c22f904511ae 0x22ec45e88b1116a) (w 0x1f8c04b8185116e 0x115c8568ae90f7e 0x4dc01480470302 0x6241c64029800a)) (q (w 0xd5a023c11d0206 0x57c0ba80c30b0e 0xbfc0028047039a 0x35a023c11d0046) (w 0x2a9c00684210b86 0x8cc1a680e9004e 0x11441bb84650556 0xd7422e811d034a))) (q (q (w 0x8c17f8005008e 0x1a2c0af400da192 0xd7408e8029001a 0x47401588d3008e) (w 0x57c0828438801b 0x11fc80f83f701b6 0x474015800d06d6 0x36b4374400d8052)) (q (w 0x3982023c571184e 0x4dc40a809b1f3e 0x3d9c026ca6d05fe 0x1c540d883ab008e) (w 0x20541924047a15a 0x249c2a58f670546 0xf425e86910d56 0xeac613836914da)))) (q (q (q (w 0x5f42d881370266 0x438c3c290ad0e2a 0xa40068047028a 0xeac026403d800a) (w 0xf47b390ad0e2a 0xf600680050052 0x3401e8e45044d 0x4843c28324807b)) (q (w 0x57c0938f6721c6 0x407c15189db21ba 0xbfc0148005026e 0x342bb800d007a) (w 0x27842ce400d807a 0xfb43fb865f08e6 0x57c0618b9c807b 0x11c1b7803c808f))) (q (q (w 0xfc5c2886d0c4e 0x407c15180290ae2 0x332201ec005023a 0xc5411980270256) (w 0x1dea01fc277073e 0x3c5a023c4130586 0x1362068b030e6a 0x21ea04bc6530392)) (q (w 0x3e0a061c1a7102a 0x2d840238097009a 0xfc0af80db0d1e 0x3d9c5c2835d023a) (w 0x4cc80f803d14b2 0x1409b813b025a 0xf6006811d0052 0x1a2c0af824b0641)))))) (q (q (q (q (w 0xf4222811d0052 0xeaa01ec00d000a 0x2094536403f8052 0x13625b8324808f) (w 0xa8c02680471ecd 0x4dc01e803f060e 0x15347aa403d800a 0x47480f862505ee)) (q (w 0x9e0138232812f 0x9c06bc1311991 0x3a6c0af835f062a 0xa0c04b868b03ba) (w 0x4b4099901f1e62 0xf41b5811d000a 0x3e7c1bb40978052 0x57c1418e9b020a))) (q (q (w 0x25c222868b060e 0x1408e803d06d6 0x3a201ec00d0052 0x29b463390cb0e82) (w 0x341d58137012f 0xa67b380050052 0xc204bc0971ecd 0x432c40a80e9077a)) (q (w 0x42b43df871518ce 0x399c60f40db94da 0x22c445a904501d3 0x29b406d88bb117a) (w 0xa485687bf007e 0x1409b800d007a 0xcec09d80a6800b 0x3600280350d82)))) (q (w 0x47422b80cb0675 0x37421c4029801a 0xf60028199059a 0xa8455385810735) (w 0x66401e835d014e 0xf619d8029000a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1805962143481282566),(2,1035927980456919072),(4,98967590600839),(6,8671005662966522822702),(7,1139509673046728750),(8,657604719695413264),(10,139100167577754),(12,1072090532207275337998464704534),(13,16174424110),(16,1657386792527921199),(17,1058472370967797806),(18,14161666199),(19,129201811284014),(20,8671005642623946743854),(21,113810862964782),(22,1085454381883719713),(23,2268186199260011093222982293004695722995455806136694095878),(24,856730678146176996344949293087),(25,13577348635934797389872),(26,1761313),(27,129204898291758),(28,824251650810216583),(29,972888031102181511),(30,8671005656369453056046),(32,1139539908609597473),(33,623992510446709197962950139942),(34,72542227582859300689723439),(35,7896026148918587023386),(36,14698537099),(37,856730678146176996344949841951),(38,1135007165279764512),(39,11812519982),(42,166042362306595),(43,76170812678490729187467306),(44,117661637206151),(45,139104395436177),(46,5111746641952959591896167779786782),(47,7464521016090661965712512698818590),(49,711648458804830238),(50,132503030603822),(51,9335133493863080239249),(52,1080984320984793200),(53,2454456319384417372527687511588895),(54,3689560502618242146321),(55,139100436004897),(56,1139537156407230480),(57,704545),(58,126456051949601),(59,37481165011053486241341474),(64,1135020915282640920),(65,76171182108770911302541354),(69,8855491124144945102947),(70,4178567610930157226200157911375902),(71,626470204061466269696270884979),(72,13577348635934797389871),(73,8892141388778314014750),(74,130869909533786226404089873),(75,66196584758206084403167258),(76,12214255649),(77,12215099446),(78,34155843964615892427595790),(79,623994323983120677579142807582),(80,2434166482744992814041768730624034),(81,68312389252331040823722030),(83,86871888511009),(90,1139532212364083233),(92,13892821145),(93,131951261278320),(94,12282405043),(95,8043744286515327655950),(96,10671562899),(97,708163968866211079652318109722),(98,9335133465267187138592),(102,626463856463079546645904564339),(103,4783654141924029219788486257582160076410568710),(104,1139514621117677614),(105,517963990832963606),(106,12148170899),(107,918834389609250952),(108,56826155056903920744022156),(109,4746623653796751532686537748897818),(110,932331994821558305),(112,10537279577),(113,7464233779847732975262146411077666),(116,3948067153668861517903),(119,309519165960705299321945604128),(123,911224825362320089969479507985),(124,119309226369078),(125,212942008510136900825406062598),(126,594266230811594691050371022862),(127,132505379922118),(128,100066162507809),(129,16980091061),(130,12685058205),(131,20106906165921267037176037952750567446),(132,131951999451169),(133,16980304017),(134,15772000427),(135,1134993977985957921),(137,623994323983120690773282439210),(138,16912679036),(139,86871687438366),(140,13356528203333641265250),(141,326701314696323438259327957123744573702176),(142,15771983918),(143,130869909538296972857040910),(146,120407127703585),(147,98415552807026),(148,2028466291749552971558727704526862),(150,14698111115),(151,409845160357314579),(153,14698111123),(154,10552357344462036525078),(157,14698127515),(159,579422134970316159343226077299),(160,14698143899),(161,10671579275),(162,12013887643),(164,1974479),(166,10551893424771143294983),(167,132501755633694),(168,85772108693537),(169,517972787932028935),(170,12685041819),(171,10671595675),(172,10537361547),(173,10537361555),(174,16107331696),(175,12617924778),(176,8670951612621752713350),(177,12617859226),(178,8523215511754665517102),(179,6937153602761295863202345086803990),(180,12617924762),(181,16980091037),(182,11946770586),(183,1342130966025822218),(184,1378131176279400466),(185,12282388594),(187,12282224787),(188,70730646931628243616350342),(190,11611234350),(191,11476754478),(193,12685041835),(197,58830448975883),(198,1040431580085157911),(199,569518312129042977291371798554),(200,563016481593065501),(201,264949393471234821048244518918),(202,83572682735750),(203,132503030833198),(204,139102113742881),(205,91280651690958685013925930),(211,1288047087694594062),(212,1139531116073803933),(213,12684992669),(214,6973085458485666381838),(215,202317723639856),(216,12684976283),(219,9298244509318241714383),(220,1085493960878817304),(221,17780452880200810451998235929377652742),(225,86322065752154),(226,87421577379930),(227,11812298798),(230,12617859219),(235,91819019944070),(236,94018043199622),(237,98416089710726),(238,124804368777350),(239,111234457600773039487164461),(240,14905419600110310195234),(241,92918531571846),(242,95117554827398),(243,99515601338502),(244,14942407690241203429452),(246,1139508573803724846),(249,1342132619454013450),(250,8892389116448727490675),(253,9298240006267967193242),(258,355810211233259546),(259,8670987648019867975726),(260,10847144912192706764806),(261,100616656707630),(262,765704855117422638),(263,127004935774254),(265,100616522227758),(266,131953677172782),(267,127004801294382),(268,139103992914035),(271,8855473096556791848992),(272,20535730199),(275,1135039612953870543),(277,846816881224287221180772802648),(278,76171219020333934464827438),(279,11409768494),(280,14429708334),(281,15771942958),(283,41875550224947928927269833718874562647),(285,1085481319917690911),(286,203417369485362),(287,100617327837352),(289,1787947744971800582),(292,8043694750227223527580),(294,91284894117780385517895718),(295,16980041901),(296,139100369076378),(297,8486484172436829102126),(298,851272699154243614),(299,1058472368484212782),(300,1139543212648317067),(301,846777345595457582),(302,1053936882281431087),(303,8670793958046955520046),(305,87421577379960),(309,87421577379868),(312,9335137998015014060238),(313,1135006074090520730),(316,1085495618737660072),(318,76171182126819394672099382),(320,1035907085977788447),(321,132503030800430),(322,53174251877784490639328086204906594336),(331,97318256042030),(332,927827845304074318),(333,96768433111086),(334,1823976541990764550),(335,20771641853303566356222539050877313030),(336,124805107114118),(339,792719856482959406),(344,4169428061659701960721),(347,1053940179675463727),(348,129207784521867),(350,20605366676720917908702815054700265506),(351,97318390079534),(353,97318121644078),(354,100616723710066),(355,16980033681),(356,14698561693),(359,68722698330144),(360,1841990940500246534),(361,1360130521329647633),(364,8043591158639566766236),(365,846776797584769139),(366,30510028758989411291672900727860142936095195283470),(367,4612231017211802509372),(368,2810212437530023265389119348874583009011163142),(369,71032730812568864195575854),(371,129204562903086),(372,1053962723153600659),(373,986392234525261981),(374,9335106444225487724591),(375,139104060088490),(376,851277097871843374),(377,1053945678844493871),(378,1787984033285242952),(379,129758144512046),(381,1824012830304206920),(382,819754100241612915),(388,12617703571),(390,8855504637148823732339),(391,70730278001255318398648458),(393,127247485812818199500480534),(395,1139540462862499955),(399,4126125166683064173642484422404038145540980770),(402,11807051214339392798752),(406,139102919475354),(411,129207784521774),(413,15771844654),(415,132506923581613),(417,62868385780973069826007071),(420,4427461800660425834520),(421,1139510768866656288),(423,63145794036039231885188847699174809634),(424,1139510772894089331),(425,1794205),(426,1139514620178006049),(428,16322417255883433553510406),(429,463918595677175822),(430,1135039063265132590),(431,129202750808110),(433,129208119517230),(434,1085496718316118062),(435,12148097178),(436,94018043166766),(438,1302667),(440,711654506118783006),(441,100617327558790),(442,16979828889),(444,1751918947952836614),(445,14497210525),(446,193140409412957761349448032266),(447,3357699275819103510550),(448,517972787999858726),(449,1139531664017686696),(451,792663774342791190),(456,9334876754598251790471),(457,1058445979601313907),(458,1378131176212078610),(459,262474420197709230964178378775),(460,927820691766763535),(461,990905728079470625),(462,916146359717950851494646571027),(465,109417084888045381011193898),(467,120407127719969),(468,92918464438318),(469,1761394),(470,13893034119),(471,10551947481160811274251),(473,100615917846558),(476,42041723969692448393505756393937723438),(477,623994323983120710564492034090),(478,16979796113),(479,14228750536),(480,16980238489),(482,37783175096029308653264927),(483,12215091228),(484,156547669236452464418905822690118446866454),(488,916151800031929279537000103990),(490,569514683580840802676023500822),(493,86871620124705),(494,8560329705973458714759),(495,6693457639999320171120349900070922),(498,1053968764695896163),(505,702630269064978460),(506,623994323983066660774779109406),(507,72844496057369489302298670),(508,103915257708576),(510,7600774715930231939179),(511,824256598411108398),(512,824256599686299694),(514,623992510003987358885954347095),(515,626470204061502298493289652339),(520,5132043911671826842771677682745459),(523,846816881224395310872512061510),(524,12175256455500821782538),(525,1139530562760556560),(530,16980353224),(532,30224916589484681816432654),(534,119856968712247),(535,11409768509),(537,896344759403309165137561002026),(540,9298244509867863302300),(544,916151799441142539984130727986),(546,8670987648019868114990),(551,7261696920056801925937160990384218),(553,10470227996),(554,539806541374907979988367302682),(556,114359478132877),(559,7342811701981568587523265040564254),(560,1504246261309063182),(561,55497297290311987246705503494408912910),(563,596758434119240261596547211430),(564,579425459663894030720105799722),(565,623994323983120703967422169130),(575,1139543212647874606),(576,7261726632733512488302098630140007),(580,1139543212648259791),(581,3547423),(587,76473450479738995181224081),(588,47152719195987749615919164),(589,35364769950886800243654695),(594,1049465718582886446),(599,1085495618804785198),(602,12470404365078758055954),(608,960679253881880504874335223840),(611,14942272545964605792262),(625,14228791503),(626,76473450479735144071774323),(629,139103926182003),(630,1135039057962623004),(634,8080637785666051260531),(636,981871589849776161),(643,1540279456911474710),(656,255045873156951779398740230154),(657,9298240006267967348906),(658,594254743876049161220111196174),(659,544997682620997665),(662,70730646661362233630933022),(668,15637749806),(672,1558296054712647754),(673,27808651527870649867649038),(674,1558296054712582170),(675,1558295504352788506),(679,1085454381883727902),(681,8855373998670809759791),(689,827014676889565655717609332750),(693,1085468126920122414),(695,76473450475231547062075507),(700,1139543211574403187),(705,411077715827796721407849408258558233034758),(706,14942074387581001416719),(708,15704965226),(711,7018560508610361091499881717309471),(712,12765628834750780792858),(713,4746623644122356301449358861582367),(714,85771570913311),(719,166029410197518),(726,15705333875),(728,15705358563),(731,1657439569421631536),(737,14564294809),(753,124807925784691),(754,856720400357830003531671060511),(760,113652235457531251960594505),(762,70730646913613844368941103),(768,9298244509318174343337),(771,113809922727967),(773,131957033337000),(784,16175038676),(785,470998320466051795553780915749505871372314),(794,277331515939561726010775109666),(807,1080994218401956012),(813,132506654679086),(815,1657386792527724592),(816,1058470171138678830),(817,626468390119487666072776704115),(825,132502493650990),(826,139104396075123),(827,16175030425),(828,1085494515199189038),(831,70730646931578211273465906),(834,16443400306),(836,127005002620974),(845,7896138809286270738478),(847,63145794036039231774377761822608850978),(848,916151799441246122774821748752),(855,1085466478256726062),(856,76473450479729094610018351),(858,1892466),(860,1499250),(867,711654508266266652),(869,1693419988130267224),(874,131953543487632),(875,1711436585663037500),(876,1711436585662906428),(880,130307833176253),(889,563016481593196636),(891,132502292406318),(893,702627518674624539),(894,11806479219253095694365),(896,1035945575932575878),(897,1072086298937728802744458010638),(898,139102717722657),(899,14315123789751604543522),(900,86871620321313),(903,15089887040847405711394),(904,3449143),(905,1085487363003785247),(906,3514655),(910,1135039612953878729),(911,15235178663),(912,1666451723256750181),(913,120410416431258),(915,936862529195171882),(919,3383583),(920,16174727325),(923,80273610948654),(927,3350817),(928,14698094737),(932,3186983),(933,9298240006267967594703),(934,3186987),(939,2213825487468602064910),(940,247723820377620494),(941,463901001343385614),(942,24181431311148993462222862),(943,3547439),(945,15053052125886106181711),(946,3186995),(950,3547447),(952,47834259308566),(954,1053941280395296874),(957,98968060395688),(959,396364601467789343),(962,3547457),(966,3318087),(967,2332742054721878788405404268511246),(968,1393953121746632990587091135090559083788517382),(969,3318099),(971,6715412023398185041951),(976,139104395829363),(978,3514703),(981,11437499269896189689875),(982,711649014735487006),(984,963874235381686358),(987,3514711),(989,1085480765128712223),(990,13893025949),(991,3514715),(992,1139543212648317130),(993,1035908187906162790),(996,1080944184179867760),(998,13892722781),(1001,3449191),(1002,3481959),(1007,132505916866772),(1008,3416427),(1009,3481963),(1011,896306371617738378730550288463),(1013,80273610948728),(1017,508963937799495697),(1020,14832853192),(1021,6973576410226127716488),(1022,3449203),(1028,1053922586415644778),(1030,104576695600647841765367834),(1034,10551929453568162258970),(1037,563016481593065532),(1042,391843406298734618),(1043,1067473522573025395),(1045,4612231017210795745367),(1047,986405980031524979),(1057,1630431714076123171),(1081,15503638614),(1091,579422437386274564424498511987),(1094,563013732679770189),(1103,927820696128839695),(1108,139104597270589),(1111,12765556771658379026443),(1123,12618090908207934595091),(1124,927821796849270862),(1126,819735405792378934),(1129,100066162319390),(1131,8633787858466026315806),(1137,856757880895007686586643243027),(1140,1085454381278830623),(1145,1139543212715114672),(1148,9335137989766931775669),(1150,1135006073687965820),(1153,139102919008371),(1154,12282224793),(1156,14765203601),(1157,1085496717980852429),(1159,409870999954382877),(1161,10537345169),(1162,409868250168680467),(1164,1139539912904876147),(1171,98967590625448),(1179,50184320121860138040179832348880232454),(1182,34155844108738227463258143),(1189,7600770207383070752783),(1190,16174424113),(1192,569514684466311547505743290383),(1194,819734304602423328),(1209,132505379938449),(1225,1139543212648005808),(1227,16980312209),(1229,14496800913),(1231,1103499570611110003),(1233,16980517080),(1238,15436898419),(1254,258939181378331225745441353314291429497358996488773638),(1255,13893189713),(1259,11142342353119804121105),(1260,981871590655082529),(1262,68722698223645),(1265,129206509478033),(1269,13872496542763753201752),(1274,1053962173465280683),(1275,15435874359),(1279,517972787932479526),(1280,544999334170386520),(1281,1139540462862540915),(1285,544997684231667760),(1286,11142297321521979711530),(1289,50583642456138),(1290,10671562887),(1294,16174522521),(1299,856725234659007280464064102416),(1302,16175005903),(1307,963850593868234838),(1314,1134987379708313724),(1317,139104395919567),(1318,13892788369),(1319,14698127514),(1321,3481903),(1322,8633639239678524358716),(1323,1139543209493766259),(1324,9298240006262598221958),(1326,129207784546474),(1328,9298239943588489093232),(1330,299616249482075199291347124249),(1332,463901001410535438),(1334,14362787926),(1340,9335115471219240435867),(1352,517964540790104090),(1353,1085484072120484009),(1357,1135037413930401981),(1361,98967590600871),(1369,1139540460714754163),(1370,1085488470704095408),(1373,10671579283),(1374,127007553347719),(1375,927828394320977935),(1377,927828394858102817),(1378,8634062630277010899082),(1379,8486484158686758821927),(1384,355810211233259542),(1387,1134993975368638494),(1388,3416435),(1392,8053899350),(1393,15704342583),(1396,424),(1398,13651153631026661179442),(1401,1245239),(1409,13825917006),(1410,13208332681418425950255),(1411,76473413581726354863652979),(1415,129207314800794),(1416,1139543212648317098),(1418,1085494517682487497),(1419,1859767),(1429,927828394321231905),(1431,2028456387322359838346022978994186),(1437,1139537714150506703),(1440,9335156015712393953488),(1442,1085488470905446604),(1446,132505916866767),(1448,1058466323049865370),(1451,131951059410991),(1458,517973337956999210),(1463,1139537713814962383),(1464,810742502202212376),(1466,1914056233065988110),(1467,132505044336838),(1474,16107618416),(1475,1769677),(1476,14362976408),(1482,34760565381070958293868591),(1484,12617969311018801094687),(1486,139104597270716),(1487,6715263390866586460175),(1491,50583642456090),(1492,114857250986236469561704508),(1495,8634067138824709456076),(1501,9298244509318241820880),(1504,114363102093451),(1510,1080963970153963552),(1511,409845160357371918),(1516,960738189015586722443776229393),(1517,1135020363647705166),(1518,63779392602162),(1519,6714970653592272502815),(1527,15906570445),(1528,13208413754460270772294),(1529,886437612163939256875883356190),(1530,1002817873374779577945752330262),(1538,14765719633),(1541,12323415951908559994894),(1543,11806735941475158581280),(1545,2332724719933924086383570313297926),(1547,7018293144695921463842028973703194),(1552,17044175241230),(1554,360331405596942367),(1555,14698537165),(1556,86441553801710807428620317),(1560,9298244509318241714380),(1570,7505070978810781986970028349177906),(1572,911196410293036462894704099358),(1577,309521584070549423607439925273),(1579,57493857411620293063866376159171895322),(1580,70730646931632084994351118),(1585,9298240006267967471818),(1586,10551749296938616569873),(1587,62266394973562410019053594),(1588,16617195862012337906097615151594356742),(1592,534850549461060152197859377286),(1593,12282224775),(1597,86871888822305),(1598,12765709898993713274909),(1605,109412029912708484048838735),(1609,594280738806936846278479700010),(1610,132506990485703),(1614,1657386792527724591),(1617,130305953980587),(1618,1139544862318485692),(1619,8486322008206566809616),(1626,14351810109017361276934),(1627,108203325485551235583762470),(1636,1491096),(1642,7600878300365559554063),(1655,1441214007192444960),(1660,86441406191725022686732313),(1661,117661704511640),(1664,1135007165749575709),(1669,14315123789751940145186),(1673,13429788193594314203180),(1674,14905419600110645796898),(1676,819754099772031030),(1723,11031603344631304355874),(1726,29922832695026112912244742),(1736,117657945710678),(1739,927840490828922958),(1740,14630469687),(1747,1049465171377447046),(1749,1035947225669755014),(1750,1080994218401956011),(1767,9335137998015349260457),(1771,62126433886240),(1776,8634112154473641828406),(1778,9335151511563211866284),(1783,1135028616763613340),(1784,138553096478876),(1795,8634058098081557733406),(1801,12765664863547799822362),(1803,129207314809039),(1807,131957033410728),(1809,76171219020333935337275560),(1811,9298212975317508284491),(1814,16174882969),(1815,1085482419764977679),(1823,981863889644036127),(1829,13208386729564038815782),(1832,76171219020333934464827560),(1840,70730646931632093517660294),(1844,1135033558256984169),(1855,98967590600824),(1856,9298122849998177460310),(1857,8855473083357954695207),(1860,8043492070650799120522),(1865,139104060399804),(1867,86871888756769),(1875,819723859510845494),(1883,14020088508102268911645),(1894,8486430102296889712670),(1898,196819494387753),(1907,963870386016215063),(1909,1035926881885814886),(1910,1035927977906790439),(1911,1085495067438088337),(1913,100949106358957323512569887),(1917,222109200908327),(1918,1139543212648104124),(1920,17594266599438),(1921,14630977626),(1922,86871620132894),(1925,1035914785915191329),(1931,12214992912),(1943,1085496716705767594),(1944,1085496717511073962),(1960,921139219441970303187357696050),(1970,10603651102),(1971,12215107614),(1972,6288294709540321106910483858055195),(1979,16175038609),(1981,132506722099376),(1991,114363102445643),(1993,1010267275345448851108805279782),(1997,4612167953620597465117),(1998,12027736552154121953286),(2011,1080962878159519856),(2013,9298244509318241558704),(2015,108203104088588605979025455),(2019,981883686357368922),(2021,8855473096552094556231),(2024,9298240005716868702286),(2028,12281905238),(2041,117661704454296),(2043,4026925088),(2052,827013467077969007503118884911),(2063,11812552750),(2064,1360149213027319846),(2084,132505044304017),(2093,2028471242300489109506482273075206),(2106,85769960300575),(2114,995415378242396298),(2115,579422739617679909790434885779),(2118,10201726992),(2120,413),(2122,11409866798),(2125,420),(2126,14315231909132372639788),(2128,15053083657681976754216),(2130,416),(2131,347),(2134,428),(2138,63779392733266),(2141,927827290380050463),(2144,175925887369248),(2149,17594266632214),(2153,2213825479221526577166),(2158,12683968544),(2161,432),(2163,104576326629737570555781146),(2169,58830449360938),(2175,1053969871657287846),(2178,26391433527334),(2183,1139543212648169641),(2187,12322780866295170981919),(2191,103367400792108542871592982),(2201,120960239345863),(2205,1035945575932190859),(2210,100615985512583),(2213,6774919088359793276237139554197518),(2224,8855364983772758269967),(2225,16912449591),(2229,132505111077017),(2230,8486322015906839584791),(2234,10604445726),(2239,100065222074399)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568064 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb5c66487fb02bd 0x1db411981f7064e 0x1cc07a811d21c6 0x9c1af8f670132) (w 0xf405384450542 0x1400680290676 0xa603a8004801b 0xdec05c859b19f5)) (q (w 0x29c01ec0350736 0x26c201fc029000a 0xb438440cb878a 0x4ec1d3401b8036) (w 0x5ac0338708805b 0x146c1ea406786ea 0x45fc039899b1226 0x29c04c807301ea))) (q (q (w 0x230c031805e8243 0xea4493405f9176 0x17a095c17d06d2 0x6c84887ed0242) (w 0xa4006803f000a 0x22ec02e88b0800b 0x447c06589a8801b 0x6ca014c3bb08d6)) (q (w 0x1201fc0050282 0x57a02ec03f04a6 0xa8c119871f21ba 0x47412b8207203e) (w 0x1201fc05d007e 0x3a42c840cb8366 0x71440488c90f86 0x4dc1188a6d142a)))) (q (q (q (w 0x3a60028abb0286 0xfc85687bf1992 0x3a201fc0cb00ba 0xd7c0da405da14e) (w 0x2aec02e820703ba 0x32c0a082530286 0x2bcc04c4005800a 0x23f2002c005007e)) (q (w 0x1dd47db8d970fce 0xb6201fcfc71dd6 0x5ac0818e890802 0x31c202ec11d02be) (w 0x5d42ce80b71bde 0x2e42e18a4d1d12 0x29945b840cb891a 0x4140e182550f62))) (q (q (w 0x1afc0658439026e 0x1741ae856b0036 0xdcc12f815f04fe 0xbdc52e86610056) (w 0xdc01186b9135a 0x1cda011c11d000a 0x1401b8133025a 0x2c5c222405d8676)) (q (w 0xcec011800500ba 0x82c01283308047 0xdcc12d82eb0592 0x9600283ad0092) (w 0x15c419684bf062d 0x11bc843913280bb 0x12fc27183bf0e46 0x5b41b48c270192))))) (q (q (q (q (w 0x96c18a804906e6 0x13a064c005075a 0xa8c00280c9065e 0xdbc02e82731fee) (w 0xda46138dad04b6 0xeb4024837302da 0x8c01280050d72 0x27c5278606804b)) (q (w 0x309c6d6805d004a 0xdcc0b6823506d2 0x1ae41d680230092 0x37c1984025800a) (w 0xa8c0e381788193 0xeb412d836f1fee 0x9600280250046 0x1fb402f803d0c0d))) (q (q (w 0x9601180252122 0x3c25f82831525 0xda4113832d0206 0x96c1b9816d184e) (w 0x3e00283ad0092 0x3984074c6bf0009 0x4c600283ad02fe 0x65c0c0c23f02d9)) (q (w 0x4c42b582790ce2 0x942468005001e 0x280c342400f8046 0x155c1878ca30dc6) (w 0x960bf8ac50ae2 0xd2442c82df10a1 0xc3a0c2c1230e82 0x29520c4c7f90a66)))) (q (q (q (w 0x156c5d480431d6e 0x6140c483b5110e 0xbac49384ed0602 0xaec19881f70416) (w 0xc747fb8223056a 0x3a48488819042a 0x12fc174837302fa 0xdbc0bf8ac506d2)) (q (w 0x28c012800504b6 0xd4c1d340258b62 0x96011800f004a 0x94003813f0d71) (w 0x3c074800502fe 0x5ca003c22f0046 0x13a012c0bd011e 0x1652027cff70546))) (q (q (w 0x13c051c355077a 0x1ae457487e308be 0x541b789270416 0x14012816904a2) (w 0x8d40038023001e 0x21c14e402582fa 0xc0427681e1179e 0x88c15a803f05e2)) (q (w 0x13c7fb820b052e 0x1c540be8215075e 0x2ba43f18843215a 0xdbc11a83bb08d6) (w 0x389c0358790810f 0x31642a3818f08f2 0x12b40d0819d01e6 0x1efc3db80730052)))))) (q (q (q (q (q (w 0x2ba43f18843215a 0x1ff439083bb08d6 0x8540438029a136 0x426c3fe8721046a) (w 0x84c02740878d72 0x294471836900e6 0xeec0b4836f010e 0x1efc3db871508d6)) (q (w 0x1435c8235215a 0x5ce3508846810f 0x1ee03d847d18b1 0xeec03988e30051) (w 0x1efc3db871508d6 0x21c0064029a15a 0x1c01280e90d72 0x21e0118005001e))) (q (q (w 0x8fc1b983a902e5 0x1ff403d808705ae 0x1ae4006846b2136 0x5f40bf802501d2) (w 0x854011800f046a 0x17a012c007000a 0x21e0b580230146 0x21c7fb82a30535)) (q (w 0x5b41b7823f0416 0x42443f6824f02c6 0x8fa043c005004a 0xdca051c2c3057e) (w 0x28c0e3829b0426 0xb5c622807b02e6 0x21c35f800d02da 0x94162909b0ffa)))) (q (q (q (w 0x854011800f000e 0x93c0c04007800a 0xdbc105804e801f 0x5f41288169124e) (w 0x8fc3398372804b 0x14003801b004a 0x3942012c17f02fa 0x1ee0be820b052e)) (q (w 0x21e027836f02d1 0x21c05e86af0459 0x6c0be802500f6 0x960118005000e) (w 0xdbc7fb82a31c45 0x15ac0078163010f 0x1c00d8023004a 0x209c35c4007800a))) (q (q (w 0x14749864f0d7e 0x1c0d8817d0046 0x141d68178801f 0x96007817f0046) (w 0x37c74480672195 0x23646094067826e 0x15145d383eb12b6 0x1efc2ad84251c26)) (q (w 0x146c50040a3a15a 0x11a45f789b71352 0x432a0b9c6270c9e 0x42b438a81a7002e) (w 0x5c15380b4802f 0xa5c0b986e90146 0x1c8403383310426 0x9422f86bf089e))))) (q (q (q (q (w 0x426c3ea87e30ffa 0x5fc11a813715d2 0x1a4c0028215028a 0x6c40be80231bca) (w 0x1435c800f000e 0x9606490ca801f 0x4cc1b48213005a 0x27c0038145026e)) (q (w 0x8c0028235001e 0x15e02b89b680cf 0x140b9c3ad1cc1 0x12620bcc17f0046) (w 0xda20c0c4ed0716 0xb840c0815b07fe 0xa4865801701be 0x15c074817908d6))) (q (q (w 0x4dc04f80670776 0x8540038145046a 0x1ae40078023000a 0xeb45d7400f800a) (w 0x15c45ce8369133e 0x6c401180050266 0x1b7455a4029800e 0x23cc05b831b0d5a)) (q (w 0x84c14b8aa306d2 0x432c06f83310416 0x4c457487e308be 0x4dc01187a10052) (w 0x6c40a2817d046a 0x3c35f86b90036 0x2f62014c005000e 0xe2c4ff8345196a)))) (q (q (q (w 0x231476688bd106e 0x22ec46188811166 0x1e1401288a5116e 0x4c1d686f721c6) (w 0xc7409d813306d2 0x1ae400d8145026e 0xa403d80070d7e 0x15e0028023001e)) (q (w 0x15c09880250019 0x1ae435f802900f6 0x8c0a2800f0036 0x360038137000a) (w 0x3e00683f902bd 0x7b405e8155160d 0x93c011800d000e 0x9600286b9000a))) (q (q (w 0xa6003802d001d 0x3c01a869b1cc1 0x8c0028007075a 0xe438440578052) (w 0x6ac01f81e3041a 0x8c0028187020a 0x57c003815902b6 0x3c02f81bd09da)) (q (w 0x94006802900ae 0x2ba43f190910fda 0x2b5c29640078046 0x341959094801f) (w 0x1435c8005000e 0x40c551804e800f 0x96127815f06de 0x940af856b010d))))))) (q (q (q (q (q (q (w 0x34003801b0ad6 0x407a011c0050046 0x1c01180bd0d5e 0xda2003c005001a) (w 0x1c002914502ee 0x4252011c16d001b 0x3401181b50652 0x1cda006c007000a)) (q (w 0x8e55d8143006e 0x50c0a0823102e5 0x71462b8a36804b 0x42b43df802998e6) (w 0x50c55d8023004a 0x1435c800d026e 0xe8a002c0070462 0x1f8c3918339081a))) (q (q (w 0x5a41b7827d15d2 0x20bc186805d05ce 0x57417380050d76 0x105c5268954800f) (w 0x1aec1b789f50786 0x3685687b7000a 0x8e13e8c291b31 0xe2c4998c29131d)) (q (w 0x8e2768f670046 0x574173800d02d1 0x1b1a003c235000e 0x116c01e8371037a) (w 0x182a003c007001b 0x11bc2f384030a72 0xda4012c21707c6 0xb9c00285ad000e)))) (q (q (q (w 0x3f2003c0050d6a 0x3140958f670732 0x227a01bc00704a2 0xce405f81050256) (w 0xdc13e83f50046 0x29b48568715046a 0x1aec0bf8007027e 0x14173816906de)) (q (w 0x540958e96806f 0xf14428403984a2 0x4ac5958e3f10b2 0x6f40e084ed020a) (w 0x4fc01b803907ea 0x1435d8a6d02d2 0xb9c003817f046a 0xe620a829c806f))) (q (q (w 0x23dc1d1814d0375 0x2b8c19982b51342 0xcd47fb83391606 0xdbc7b3834b04fa) (w 0x1f8c8568715046a 0x294173800715d2 0xf60b4803702ba 0x2d463d89091d2d)) (q (w 0xce42194015802a 0x1f8c11a8125007f 0x57400a82e715d2 0x1c01b803d0132) (w 0x1e0b680050d6a 0x2af40f58e1f21fd 0xda417e821707c6 0x23a01bc11d000a))))) (q (q (q (q (w 0x1c01b80d5023a 0x180c87f403d82fa 0x1fe42aa404f87b2 0x15c3de802280af) (w 0x1c5435d8a6d009e 0xf4063811d215a 0x5f406a8927041e 0xde0028007006e)) (q (w 0x4740c1817d0821 0x4740c1817d080e 0x332448986d4807b 0x8c01880f5070e) (w 0x1aec536813f07ea 0x42b43df871505fa 0x4740bf8037007a 0x1400382d7046a))) (q (q (w 0x10cc02583f48047 0x8c063815d158a 0x2ba43df87e3007a 0x5fc11a8037215a) (w 0x1a011c11d000e 0xfc0844031807a 0xd40bf8235027e 0xde08e8ae90fc6)) (q (w 0x31c0ae8ac5007d 0x3457487e3006e 0x8d401180990062 0x1ad4003817f023a) (w 0xc4c3994007800a 0x1e003822e8047 0xc61a883670ef5 0xf8c2f384af08dd)))) (q (q (q (w 0x17642374037842e 0x107c54d84670cd2 0x47400282970e46 0x20bc54d866e807b) (w 0x16b435d803d091a 0xf60028007023a 0x12344fa85d9036d 0x249c1288169007a)) (q (w 0x1c08e80050cb6 0xdc1b480d502fa 0x1c002865b124e 0xf608e85ad02fa) (w 0x4fa01fc2830c01 0x4740bf80050d76 0x146c3bf80f88097 0x29b438e87f90fbe))) (q (q (w 0x128c02584bf0986 0x1c0028ac50772 0xf47b3817f02fa 0x196c493404f823a) (w 0x247a02bc17d04a2 0x263202ec9330b26 0x27144db896b078a 0x1aec536805d0672)) (q (w 0x15c0b48f67009e 0x14003811d007a 0x248c7cd8888809f 0x22ac4958933123e) (w 0x10942ff83dc80af 0xe0c06a8369042e 0x1c002865b124e 0x13c08e85ad02fa)))))) (q (q (q (q (q (w 0x17e398800680bb 0x101402f833900ad 0x35402586bb14da 0x13c02e803f124e) (w 0x5f40038005007a 0xc40b6403d823a 0xd9c1b2877a8063 0x14003867905ce)) (q (w 0xf40b6403f807a 0x1abc2528fba8097 0x19e4018816306ce 0xf400280070096) (w 0x1e00286b5007e 0x3e407a80231029 0x138c5b780238a36 0x1aec5368de50d5a))) (q (q (w 0x5f409b8f670063 0x941b481330362 0x14003811d0b5a 0xfe2b28a90807b) (w 0x9f2025c8b5118a 0x13b402588251a02 0x56c099803d009f 0x1aec536802506d2)) (q (w 0x4dc08e85ad000a 0x2c1c027403d800e 0xda4099815b007a 0x1435d8a6d004a) (w 0x1c0d8817d026e 0x25a01ec11d0b5a 0xf409b80050d76 0x1aec002404f800e)))) (q (q (q (w 0x29b43118c1680af 0x1c543df804f00ae 0x1c09b803d215a 0xfc087403d823a) (w 0x56c0cc84ed13b2 0x1401283690266 0x1cc08e85ad026e 0xc4c28d8704804b)) (q (w 0x4dc2758c1701ea 0x289c27c403f80e6 0x16844cd855b1656 0x7040de851b09da) (w 0xb460b80f50626 0x42b484d87bf007e 0xf40398099004a 0x9608e8007026e))) (q (q (w 0xb65368c671ecd 0x85c35d80370dee 0x4dc002813306d2 0x9408e85ad000e) (w 0x2cec58a88f8806f 0x5fc3d0848d086a 0x5f432d89270362 0x14012811d006e)) (q (w 0x17645dd403d800e 0x12342d1804f88de 0x9408e8005007a 0x1aec09b80da807b) (w 0x1c08e8005007a 0x429c60b405d806e 0x1435d8a6d00ba 0xdc08e8007026e))))) (q (q (q (q (w 0x1ad4012801b007a 0x77419b4025800a 0xde2138133025a 0x79c52c816b05b5) (w 0x11c201ec15b02b2 0xb8c12490950bc6 0x17e1a880d080bb 0x1a2401b803d00ba)) (q (w 0x19e0128007000a 0x148c03dc5e12129 0xdc01e805d00ce 0x9400380050d12) (w 0x1fac19c88cc807b 0x176003812d0266 0x17602e83630009 0x1112033c5e10465))) (q (q (w 0x9401e805d00f6 0x1eb201ec005000e 0x1a2435d88cd008e 0x14099812d008f) (w 0x1760128007026e 0x4dc0ad8159008d 0x13b4412804a808f 0x29b41b7805f04fa)) (q (w 0xc4469405f8d76 0x17c0158351160e 0x9401e805d008e 0xc60028007026e) (w 0x248c31485650de5 0x2094496892b1266 0x11c01884ed0096 0x1401586bb14da)))) (q (q (q (w 0xf40128007026e 0x188c439403180ba 0x42b43df8715026e 0x1740038f67000a) (w 0x11fa018c03d0062 0x79c1fb404786a2 0xe4c0ad8159054e 0x3fca025c0050d12)) (q (w 0x12345e080cb1be2 0x15c01b8f2f0cf2 0x1c01280050d12 0x1c01580470096) (w 0x430201bc0250062 0x11e397877d06de 0x11c0af831101ad 0x1aec5368f670186))) (q (q (w 0x1cdc1af80270012 0x407c1518065032e 0x4dc099812d1e62 0x940188679000e) (w 0x1112004c037000a 0x1c01b800900ce 0x7941fb4009800a 0x4cc096901f03ce)) (q (w 0x76a013c0050d12 0x57c0e686671782 0x407c1fb810305de 0xde002868906a2) (w 0x123402780230b39 0x1aec53681371ece 0x1c0158027006e 0x2400280250062)))))))) (q (q (q (q (q (q (q (w 0x19435d802c8013 0xc40038137203e 0x260048005004a 0x439c404400d801a) (w 0x56c0ac81c30532 0x4b44a54023826e 0x3d44ec8c210266 0x13b40878063101a)) (q (w 0x1cc09b80231d2e 0x426c85687bf007e 0x14006803d0d12 0x2404c8025000e) (w 0x1435a80090036 0x1ad2003c0050d7a 0x140be800982ca 0x792006c22f000e))) (q (q (w 0x50c002817d0d12 0x3400480071576 0x1435e8007000a 0x26bc1588856800b) (w 0x39a47df40079186 0x2649989b11372 0x60c00a8bcd0009 0x87c002400d86de)) (q (w 0x87c4e78c9c802b 0x1fb455986270c36 0x24a200dc0052122 0x6bc77683390236) (w 0x1fb4157902100aa 0x8e5748a532122 0x6e5c2800d0035 0x11cc78584590aa5)))) (q (q (q (w 0x189c1578c9d141a 0x1fb408682351566 0x145748a532122 0x2e1400d800d0132) (w 0x2acc13a8b068037 0x3d9a006c01b001a 0x294c7418ca713ae 0x145ab8ae9220a)) (q (w 0x2542006c235001a 0xabc8108291141a 0x6c64989668037 0x2ba400a8a530132) (w 0x5600289ad0e96 0x1e742c2888d07bd 0x1c3c0f0807f0d2a 0x6bc1488eed158e))) (q (q (w 0xabc8108389070a 0x1fb45e680550046 0x2e145748a532122 0x967b3821f08b6) (w 0x22ec8b6819f020d 0xa445068eed158e 0x2ba452982af2042 0xd4390809900e6)) (q (w 0x2e1400290a515b2 0x249c10e8015004a 0x8d4002860d021a 0x20c19c8112802b) (w 0x3411a80150b12 0x561cb81a6801b 0x3c02011c0231709 0x10bc5e64015802a))))) (q (q (q (q (w 0x402012c00d000a 0x94013ccc9077a 0xb64d681fa8057 0xcc1ed8a4d000d) (w 0x18a415789f7000a 0x1e84887ed000a 0x27dc5ca823712d5 0xb42c48009000e)) (q (w 0x940398099170a 0x340158ae90faa 0x35dc1264007800a 0x7ca006c2650013) (w 0x782012c2691aee 0x432c1c48985098e 0x6c19189b10e96 0xcd46eb9105141a))) (q (q (w 0x6bc04e80850666 0x15484887ed055e 0xc9200dcae914a6 0x1d340b7402b855e) (w 0x3fdc1c4824c805b 0x90c2c287531a2a 0x2624631840d122a 0x21403f874b13c6)) (q (w 0x26fc306801522c2 0x22fc477806d10a6 0xc65748a531332 0xa8c60784e5092d) (w 0x148488ff70efa 0x18ec559836f135a 0xce47764033800e 0x11c446a4037800a)))) (q (q (q (w 0xf0c2dd840d057a 0x16a44ff838121e6 0xf63ad808915c6 0xaa41c085bb0325) (w 0x29a400a839d01e2 0x1ff485687151e02 0xfe0e8909b0666 0x9944d083e5063d)) (q (w 0xfc1448ff70672 0x1f5432a803d03a2 0xf684d87fd15d2 0x14366803713ee) (w 0xdbc03b8ff6806f 0x43cc313843f1566 0x47a023c6cd16ca 0x19f2025c28d050e))) (q (q (w 0x3ec34c8767072a 0xf2c001c1930006 0x3c0448f839d003e 0x1ff415182891dde) (w 0x232c04a883f2136 0x17a42eb892b0482 0x249402585d30be6 0x2ba43ea8de121c6)) (q (w 0x412448f404f9252 0x175c1e1804f17be 0x25441f80470096 0x24a46f089311256) (w 0x438c01b88cb124a 0x3d9c0028ae90faa 0x4272019c0070066 0x43cc101843f06f2)))))) (q (q (q (q (q (w 0x2ba4529829516ca 0x1c542cf8014806f 0x565748a53215a 0xb3a027c0891605) (w 0x175c2c28d7d1a2a 0x11bc20683c3122a 0x2c3c248898d08da 0x25ac42b8333043a)) (q (w 0xce44d088f71cfe 0x214044807f00f2 0x141009163002a 0x26b419f860d0066) (w 0x27dc57487d5000e 0x2d4458140579ece 0x131c0298923222e 0x232c10185210b9e))) (q (q (w 0x1440b74053924a 0x19f42518053052a 0x1d343b2817117ba 0x2a41528d151a16) (w 0x183478081a7023e 0x1c5487189251196 0x2ba452990ad0f4a 0x2452029d09b0ffa)) (q (w 0x1244491846d081a 0x335414f805d961e 0x20fc1a08053010a 0x24cc4988ea700da) (w 0x232c49289291156 0xcc003800500ae 0x9041688f9280af 0x1d6c1ce80f1044a)))) (q (q (q (w 0x426c3fe8f0114d2 0x2ba43ea82010ba6 0x224824896a80bf 0x2c1402f88570786) (w 0x23dc1f289b700da 0x1f5432a83391342 0x144fb805f95d2 0x111c82d40639ece)) (q (w 0xd64182881b0dae 0x7c4ff40658166 0x69c0c580650406 0x206485687151e02) (w 0x17c484d87fd0cfa 0x42444058ae90faa 0x1941138cd480cb 0x37844988ea71256))) (q (q (w 0x24a445583d11266 0x1ff403188cb124a 0x1c00280572136 0x38bc23740078066) (w 0x8e40504033800a 0x15e534875b044a 0x4282033c2210cf9 0x7c1f8822505a2)) (q (w 0x1de4ff83810526 0x2e7c03dc4910901 0x6fc0dc408399aa 0x1d40034087837a) (w 0x141448022800f 0xd9a011c6cd0c1a 0x8c8828075846a 0x183400a8201000e))))) (q (q (q (q (w 0x26842c14023800a 0x8c4fb408f80aa 0x25e4d6801a8047 0x42b438a82010061) (w 0xd9c11a80971356 0x1c18089ad0046 0xb43834023800a 0xcd40069020805b)) (q (w 0x804006c2af1bae 0x229445b88bb117e 0x294c00383010046 0x8e306800515d2) (w 0x1b34018c0e31261 0x148204bc9251196 0x8d42069021122a 0x24cc1b38c630712))) (q (q (w 0x2c3c4f18923012e 0x27403f8cd5173e 0x24a4455892d1bae 0x183401188cb124a) (w 0x1fb40038301135a 0x145748a532122 0x25e1f8837c8047 0xf247df89ff0482)) (q (w 0x40841d0845b035e 0x2e1402a83350b12 0x42443f68bcd043e 0x80457487d514a6) (w 0x24f41be83c8813f 0x16ec12081d10bde 0x2ba43ea8fbf07e2 0xb2050c20113fe)))) (q (q (q (w 0x6bc13280a100fe 0x15419a9021007e 0x42443f682af1bae 0xb61008ae914a6) (w 0x1a0201fc09f13ed 0x64c1728327015a 0xabc8108a6902a6 0x235c1008fbf0bde)) (q (w 0x22dc45d88bf117a 0x1f545298301007e 0x426c3fe871115d2 0x11cc7c790f2807f) (w 0x2fc4505828d0786 0x27e57487d5196e 0x2741578cd51262 0x22ac4968de11256))) (q (q (w 0xfc46589251252 0x8e00380050046 0x2ba201fc2012209 0x268400440a196ea) (w 0x3fdc19c83350712 0x294c100803f03a2 0x14306916315d2 0x2d607587aa814b)) (q (w 0x175c1e18033009d 0xaa415280b51afa 0x54042807f014a 0x183401180070602) (w 0x1c4457487d50402 0xce00289f72136 0x3d9a03ac075007d 0xa8c01f40338066))))))) (q (q (q (q (q (q (w 0x40c5888993046a 0x26b400289f70066 0x932019c023000e 0x1742c2403f8eaa) (w 0x14c68a8cd5173e 0xc044998ea7009a 0x24944658023000e 0x1401989291156)) (q (w 0x14e64a80fe809b 0x1ab41488efd19aa 0x264c65282350546 0x1340818b110c76) (w 0x140198ae914a6 0xce0118007135a 0x13601980630045 0x90411c839d0a41))) (q (q (w 0x294c05082931e02 0x17684d87fd15d2 0x22ac57487d50105 0x3a9c03240639256) (w 0x24cc031893107a2 0x2494465909b0ffa 0x24ac6f088ab1252 0x186402589fe80c7)) (q (w 0x11b4237840d0786 0x17466a8b9f0922 0x2ba43f190e30602 0x37844558929124a) (w 0x7c2eb405d9256 0xe740c5829d0a42 0x42b438a8f01034e 0x426c3fe8ae90faa)))) (q (q (q (w 0xa2415e85d68107 0xa9468a80830516 0x24ac03186cd00ba 0x249449488ab1bc2) (w 0x2ba43ea804d1196 0xc0400280230066 0x1d445d4023800e 0x1403a80868067)) (q (w 0x8c04c80050066 0xe940114033800e 0x244c1f940338066 0xa044d581bd1e16) (w 0x8c01988bb1362 0x8c03a80988067 0xe940198005000e 0x1e01180270046))) (q (q (w 0x20e4425829f10ad 0x293443e402380f2 0x2c140ea85b9053e 0x8c248846f0786) (w 0x183400a801722c6 0x3ac0728ae90faa 0x25aa013c0052196 0x25b44af88d5053e)) (q (w 0x432c00b80eb004e 0x1410289f7002a 0x563068007026e 0x3d9a013c55b1689) (w 0x9c22a4015802a 0x11b4491840d0a8a 0x1efc48584911c2e 0x1b4856891f107e))))) (q (q (q (q (w 0x232c49288ab040a 0x4dc4d68005002a 0xe140124015800e 0x375c077801b066a) (w 0x239c4c889b11356 0xabc01f401b8c1a 0x2f345c285850712 0x294c306916300aa)) (q (w 0x69c86580eb15d2 0x80409b90ad0e2a 0x69c03f801b000a 0x1c540038137135a) (w 0x6e0028015215a 0xabc19a83890011 0x22fc100833319de 0x229445b88bb118a))) (q (q (w 0x42443be860d0036 0x1400a8ae914a6 0x24015892c8013 0x1400a90910efa) (w 0x13bc02983be8013 0x1b942a6844b210a 0x9643e081b10dd2 0x564d68b110c76)) (q (w 0xcd419983230b05 0x26444d58cef055e 0xcd4047401b91ce 0x2f341998339055e) (w 0x5c00d8201170a 0x2ba452990910efa 0x2400a90cb01d6 0x6e0038137000a)))) (q (q (q (w 0x18ec3e081b114f1 0x3d92012c2711622 0xc46eb401b8036 0x1b3430690910fda) (w 0x1449489251196 0x1c0048015125a 0x17b41be40098036 0x174a00acfbf13fe)) (q (w 0x23bc0458b05012e 0x6e1008ae90faa 0x26444d8829f15c1 0x69c002801711ce) (w 0x4dc8568715102a 0x432c1ce805f004f 0x2484d87fd026e 0xb2015c007000a))) (q (q (w 0x9c015801b0666 0x432c0d3839d00fe 0x1c540038137040a 0x2484d87fd215a) (w 0x27fa013cf67000a 0x1b3401e402b857a 0x80400a402d8402 0x2654199800c802b)) (q (w 0xb400d8055002a 0x39403f80710402 0x432c6328205034e 0x438c245875f026e) (w 0x36002909b0fa6 0x54c19c8229005d 0x426c3e98fbf0ffa 0x804199802b0472)))))) (q (q (q (q (q (w 0xabc19c8056802b 0x1d7c19980150526 0x1f4c7df83f121c6 0x235c10089ff2136) (w 0x22ec45288b7117a 0x1c01386cd001a 0x3d42006c009000a 0xabc110830b013e)) (q (w 0x5684d87fd1bae 0x378400a8a4b1259 0x247c495892901f2 0x16144028769040a) (w 0x426c3fe90cb073a 0x122c0038137034e 0x232c004800521c6 0x56366800d1156))) (q (q (w 0xa3476a830b0b05 0x24b40898dd7055e 0x426c3e990e30ebe 0x24a449288cb1bc2) (w 0x24a484d87d300f6 0x20fc48f80151256 0x81400b81a7073a 0x3445590cb18ca)) (q (w 0x438c84d848b0ffa 0x140038009026e 0x122c40a88728013 0x6bc2c1400da1c6) (w 0x1fb46eb8335055e 0xc0c871875f2122 0x1db404280b5064e 0x56871875f00aa)))) (q (q (q (w 0x11c420c83c306fd 0x43cc30a840d087e 0x1c9a00bd0a50fc2 0x6e84887ed0b6e) (w 0x1e6c00b83331af9 0x224042807f0486 0x140fc828d0346 0x136c1f7849a802f)) (q (w 0x2c4463850717ba 0x18b43158017015e 0xa2c14681af0036 0x1edc84887ed002a) (w 0x438c3af8055215a 0x29b45c281a3000a 0x56004800d0d76 0x6e3ed81df03c1))) (q (q (w 0x25740b181a9111d 0x6c2c28bf50272 0x375c19a833306de 0x2244af89670672) (w 0x15424590910fda 0x68c09b90e30ebe 0x9c00a8588804f 0x1400485c9001a)) (q (w 0x64c68a828e802b 0xccc19c83351342 0x12441378726804f 0x3fdc5368857002e) (w 0xa2c14686bb0672 0x1e40428585004e 0x5e00290e30ebe 0x5ac35d80cd1319))))) (q (q (q (q (w 0x4e41e3833915e6 0x5e09b8017028e 0x7440e981cf1ed1 0x1d7c002800d002e) (w 0x13c2c490e30eda 0x360048005002a 0x5678080f510e5 0x367b38009001a)) (q (w 0x1b441f83bd0319 0x232c45580091e02 0x5e002800d124a 0x1449288cb0139) (w 0xb1c5cf4027925a 0x344558017005b 0x54004400d800a 0x1aec00440179ece))) (q (q (w 0x3d9c0278016805f 0x3e745cc4031800a 0x1e342c284b1118e 0x1fb402a81af0036) (w 0xcd419987b70ebe 0x375c85690e32122 0x1ac200dc085055e 0x6a019c48d077a)) (q (w 0x5c5c2801b8672 0x3d9c00485c9000a 0xbc536803108b6 0x263414286fa802f) (w 0x438c86587850672 0x29b407a80170912 0x147b38031005e 0x346200bc009001a)))) (q (q (q (w 0xbe6e789930206 0x335401382190f2e 0x344558005123e 0x1201ec0170012) (w 0x249446588ab013a 0x12345a0403f802e 0x136869836f194a 0xa8c02680330319)) (q (w 0xfc4968219005e 0xf4455800d000a 0xb400b80f90012 0x3600280171156) (w 0x6a00bc1930529 0x29b45c2800508b6 0xc42e480150d76 0x3d9c01881490012))) (q (q (w 0x1aec33b8ee6802b 0x6e002891f15a2 0x248c04d8bcf1111 0x1466a80270036) (w 0x6e00a88ab0012 0x1e1404d86fd1111 0x24cc002892d21c6 0x2e7a013c015001a)) (q (w 0x12b44328543149a 0x248c2ad8c53027a 0x7d45a689311112 0x29b449980050136) (w 0x1792016c0f90d76 0x1efc38e8b4d0ff2 0x29b4013802d215a 0x22ac499801b0d76))))))))) (q (q (q (q (q (q (q (w 0x24006801501f2 0x25aa006c6bd0013 0x2200ac96301c6 0x24f400a401b8d7e) (w 0x1fb46eb82af035e 0x3b416e4015a122 0x3c040d3806b1f96 0x259c4de89791356)) (q (w 0x15400a899922c2 0x438c38a87a50ebe 0x183400286cd215a 0x24f200ac00d0036) (w 0x42443f682af035e 0x1ac7e582dc804f 0x26644de89791356 0x2b4410280a9004e))) (q (q (w 0xb685687a50112 0x18cc1a281e903c1 0x2441a089eb0c62 0x259c4b5895b17b6) (w 0xb44b1895f12da 0x1d7c3f6880b00aa 0x6c00a90e32122 0x56006860d000a)) (q (w 0x3b3442e81170119 0x1afc2f588b3068e 0xabc00688bb1186 0x540028009117e) (w 0x3f441de886a802b 0x1b40488347108a 0x9c0d7896312d6 0x1d7c3f68055055e)))) (q (q (q (w 0x1400690e32122 0x33e44bc4027802a 0x141de88790d7e 0xbe03290b4805b) (w 0x26f40168a61137e 0x26ac85685250e2a 0x259c4d986bd0116 0x9c4cc88ef22c2)) (q (w 0x540028009063a 0x1f4c5f983b2804f 0x3445d85a92136 0x2400a8027117a) (w 0xdc1438076802b 0x167c05485a90316 0x5a013d0e30ebe 0xaa468587490412))) (q (q (w 0xa743a48936802f 0x167c1548d151a16 0xa54308867c805b 0x7c00e8171222e) (w 0x5e68580170eca 0x74018c16f0529 0x342c016874d0002 0x5a000c2a50152)) (q (w 0x426c3fe90ad0f4a 0x224871875f0b3e 0x2c40578aec802f 0x432c7808085053e) (w 0x2f7200ed09b0ffa 0xa7a019c0ab015a 0x10341ad403d810a 0x27144d787c11fb2))))) (q (q (q (q (w 0xfe0028089135a 0xdbc887823f02d1 0xa8c3ae875708e6 0x94272840d046a) (w 0xcfc00287c11622 0x3b4067404d84e2 0x814856806b01e6 0x1afc4bf83cb15a2)) (q (w 0x1344d889a511f6 0x144d68089007e 0x8fc128403f8c1a 0x6b202bcd9700a7) (w 0x7ac1658ab3157e 0x139411a82a300ae 0x2c44012863b04e2 0x2419f803f12da))) (q (q (w 0x1400689ad002a 0x1c0c1528026807f 0x2b444d089b7135e 0x1d7c044859f040a) (w 0x10346054027a1c6 0x15c433184f509c2 0x15e3d0856f065a 0x243c427805b1131)) (q (w 0x167c4c8898500da 0x16e871875f0112 0x16a43c7853b2169 0x3c0a02ec97712de) (w 0x167c02e806b0836 0x438c3af80050112 0x25dc645896e80bb 0x3cc01c898680bf)))) (q (q (q (w 0x344c02f806b1de6 0x1a6468a870f0fd2 0x1c0c15282a900ba 0x1f8485687a500da) (w 0x1d7c044859f214a 0x2b4410280a921c6 0x1afc2b18721000a 0x1e94176805700b6)) (q (w 0x22484d87fd215a 0x19540138205026e 0xf3c0014039800a 0xdc14389ff0086) (w 0x16a415282a90316 0x26c44d289b90e06 0x167c05480270072 0xc740448ad1040a))) (q (q (w 0x1ff4871875f0caa 0x64a001c0052136 0xb5c00f867d0d32 0x8d4143816d13fe) (w 0x62c15282a9006e 0x69c38181370152 0x42b438a90e31e02 0x7e2d4909b0ffa)) (q (w 0x9e144828b0055 0x11c362804b1c95 0xbcc16b80bd0cfa 0x9c7fb836f14ae) (w 0x25b44b285a9003e 0x258c4af88d512d6 0x426c3e987fd0006 0x1954004803f21c6)))))) (q (q (q (q (q (w 0xe0068005002a 0x26bc38183410001 0x63af859f1322 0xae05483cb05b9) (w 0x1b4381894d10ad 0x2243af859f1342 0x1bca01bc00521c6 0x12d41d884d50c6a)) (q (w 0x1e4c3b2817115da 0xa941548d151a16 0xd043af859f0e06 0xe435f89708073) (w 0x42b43d2831d0056 0x2242cf909b0ffa 0x81405490e30ebe 0x1d34018402b95a2))) (q (q (w 0x1c0c1528d0b0a42 0xd62018c75f0b3e 0x16e411e85d1079e 0xac1d780310b76) (w 0x2a400080370682 0x22456882050b3e 0x42b438a8655063a 0x1ff43e990e30ebe)) (q (w 0x630680052136 0x19f427e85cd0d95 0xe414a817115da 0x342c0a580510eca) (w 0x1c540d387030062 0x4244405875f215a 0x438c1a0909b0ffa 0xf4015c01d0066)))) (q (q (q (w 0x25ac5ed801d0066 0x44b1895f11aa 0x1432a831d0c1a 0x1da403340018d9a) (w 0x80c290829d0d3a 0x1c0c0c582a500ee 0x26844db89af07ca 0x2242cf909b0ffa)) (q (w 0x81405490e30ebe 0x5c381403195a2 0x2242cf89911352 0x81405490e30ebe) (w 0x16a4017401795a2 0x438c3af859f0056 0x80c1ac402b8d2a 0x265411e8e4b0316))) (q (q (w 0x5c01585bb0b72 0x2a401886950682 0x22456882050b3e 0x1ff43e990e30ebe) (w 0xcc01e4017a136 0x25ac5ed802b003a 0x5c4b1895f11aa 0x3400186cd0002)) (q (w 0x1954004831d000a 0x14c0494001802a 0x1342728abf0596 0x22c4004802504e2) (w 0x26b419f80050002 0x3c12001c015001a 0x5e15688370a9e 0x5c4ee814f1101))))) (q (q (q (q (w 0x1400a8003118a 0x2eba001c0011186 0x235c85a84a30ae2 0xef478240179176) (w 0x446182ad106e 0x22a47fb4025800a 0x15e400b8693004a 0x540018001001a)) (q (w 0x381c1ad83b2802f 0x22c40018009002e 0x5e000800d1176 0x11c362828d1c95) (w 0xbcc16b80bd0a5a 0x9c7fb836f14ae 0x229400a88c5002e 0x22f44618009116e))) (q (q (w 0xc84d87d311ae 0x400688bb000a 0x5c43b284c0802b 0xd0400790b50166) (w 0x235c00a86cd0d2a 0x3445d88c30006 0x1400088a5116e 0x2662000c009063a)) (q (w 0xe2dd85bd0042 0xada007c0ed025d 0x56002804906e6 0x3a0400e8033053d) (w 0x5e042897d12fe 0x1f22010c42b0571 0xc240cd40258176 0xdbc0af823503b2)))) (q (q (q (w 0xbe1b980051bae 0x84871875f004a 0x1a2012c3ad135a 0x2c1a018c049005e) (w 0xde12782f3017a 0x213c1a38a4d10e9 0x16a404f4039935e 0x7a01fc9c51372)) (q (w 0x26ac4d989bd004e 0xdc1b790c11bae 0x1d7c02a87850d9a 0x11406c401fa1c6) (w 0x2c0028061149a 0x3c424400b82b2 0xba011c0850046 0x1bf427680230016))) (q (q (w 0x5c1b78039007e 0x1e1404e8dd7055e 0x1c8402a801f00da 0xc484d87fd0d7e) (w 0x1401290e30ebe 0x22c41589be8017 0x2c4de89791312 0xc435f8721003e)) (q (w 0x438c3af909b0ffa 0x40068025000a 0x2400083ad0012 0x69c01684288017) (w 0x7407680f3053e 0xd043af90ad0e2a 0x110446c401fa1c6 0x202011c1d303aa))))))) (q (q (q (q (q (q (w 0x1c02012c859068e 0xaa013c059084e 0x8aa016c0f3053e 0x31f452688a101c2) (w 0x263403684ad10ae 0x1edc47b897d138a 0x19d484d87fd0e42 0x1afc85680270f7e)) (q (w 0x140048001001a 0x5c01540318016 0xb400f401792ea 0x1a5400e8033002e) (w 0xc4011806d004a 0x1afc01387210cea 0x2c32a831d000a 0x4006909b0ffa))) (q (q (w 0x75c06440178012 0xdcc09b81332196 0x5d200ec049002a 0x17d40e681632276) (w 0x9ec61886e10b0e 0x3dec33583b5169a 0x11bc6d383e91b56 0x6c02c801d091a)) (q (w 0x14005800d002e 0xba005c0010012 0x27744624017875a 0x20dc3588881055a) (w 0xd1c42e8a4d143a 0x5c45f88c3091a 0x26b401090e30ebe 0x2c0008005001a)))) (q (q (q (w 0x4cc3d640178012 0x2b5a00ac049002a 0x22d4256867b006e 0x1afc4598059002a) (w 0x235c45f8dd706de 0x3445d909b0ffa 0x4002800b002e 0x42943f081190012)) (q (w 0x22f400688bb11ae 0x6000800b002e 0x240c004c35318f5 0x11d4094400b8002) (w 0x1dc4457851d165e 0x12b406988e30112 0x26fc4e2896d11f6 0x1efc3db8715131e))) (q (q (w 0xd4c276400da15a 0x2e00081bd0016 0x1504230855b1809 0x1dc41f783cd0f22) (w 0x2246cc84ad11c6 0x1efc3db87a50e2a 0x438c3af8055215a 0x1484887ed0006)) (q (w 0x3d484d83130a36 0x1c140068b0300e6 0x1fb418980030a36 0x3d400590912136) (w 0x172400080730132 0x4dc0924003800a 0x1cc04c80f51842 0xc00087bb0112))))) (q (q (q (q (w 0x110c2a0400b800a 0xf345978c6908c6 0xf6c8b59074801b 0x34268851d12e6) (w 0x51c0a587710e42 0x34c3d287bf0ffa 0x42b484d8c21095a 0x2243ac800b0e26)) (q (w 0x1400188e90f76 0x1cc04c80f5006a 0x13c61040038002 0x4039809901ea) (w 0xc0038137000a 0xef427640038d7a 0x40de859518f6 0xd4c1d38000800f))) (q (q (w 0x21d44e6886e8017 0xf6c0b380e701e6 0x42b43df87b70f4a 0x1cc84d87fd0e42) (w 0x1ac8a5400d806a 0x42448982812012 0xd484d87fd0e42 0x1e940448007001a)) (q (w 0x438c3af8055215a 0xc002800b00e6 0xd3c4b6400d8002 0x258c1ba8bdb12d6) (w 0x3485d89671586 0x20643fe80550e42 0x424484d875f0fda 0x1cc01a800b21c6)))) (q (q (q (w 0x3600280030002 0x400686770011 0x309423983428013 0x1eec1e580090e26) (w 0x14001800d010e 0x21ba001c00100e6 0x163a004c1bf0172 0x1edc1bd851b0f9a)) (q (w 0x37403990ad0f7e 0x400180070012 0x103450940078016 0xfec3898b77095a) (w 0x31ec7f9855b0ae6 0x124411d8a2d0b46 0x4039803511d2 0x3a5a001c003000e))) (q (q (w 0x1a7a003cc7b022e 0x2b5c1c586d90ace 0x3a5c44083bd118a 0x1fb415788a518f6) (w 0x400290911032 0x3d9a004c0031186 0x18c432f400b8006 0x1cfc39e82f50ec6)) (q (w 0x2f741108506801b 0x1d94006851d094e 0x1fb485687b70e76 0x1af4005400da122) (w 0x2b5c00681ca8017 0x241de817b118a 0x149c0918c490fe6 0x22c446191750bd6)))))) (q (q (q (q (q (w 0x42443f682af116e 0x40398005117e 0x26001800b1176 0x231456b834f1185) (w 0x2c45d80090332 0x22fc84887ed1032 0x22dc452800100e6 0x53c00340098006)) (q (w 0x600180010012 0x25f2001c2ad21b9 0xab484640079b22 0x2608a845313ba) (w 0x248a005c0f71709 0x6cc000400d885a 0x79c1cf815e802b 0x50c0ed81e503b2))) (q (q (w 0x400a8abb02ae 0x2aec0a18160802f 0x6e00080150282 0x400d8c731991) (w 0x44001815e8037 0x50c00281db03b2 0xe00080151576 0x50c40483fd1489)) (q (w 0xc3450140119576 0x34548855b1eee 0x1efc0148b8914da 0x4dc0858997215a) (w 0x540a08abb0286 0x5a006c0010036 0x40068cc918e6 0x2aec0a18194801b)))) (q (q (q (w 0x263200ec001002a 0x11dc05182fb0d2e 0x9943738efb08f6 0xb4c34982930ac6) (w 0xb5c622867f00fa 0xab4860836f0662 0x1afc0038721211a 0x1e943c2875f0ffa)) (q (w 0x1af485690e32136 0x4c08883910422 0x3324127825d003a 0x6c0a08143026e) (w 0x55c0068151000a 0x22003c001002a 0x34003815702a2 0x1e0008015000a))) (q (q (w 0x1694001803b0941 0x246402089a3170e 0xe0008007077a 0x1c0018a15002d) (w 0x2c78b40038002 0x42b43d285891606 0x42443f690e30ebe 0x268c3d085c28013)) (q (w 0x1400180088017 0x2414003800b077a 0x42004c001000e 0x1c0018009142a) (w 0x72001c001002a 0x1e0018cc9075a 0x2aec52285650321 0x71413581430782))))) (q (q (q (q (w 0xc0038a1504c6 0x1ae4000c001002a 0x1e00083aa8007 0x438a004c0010d69) (w 0xc664400b8032 0x400580048007 0x3604a883e8017 0xa005c00b13ed)) (q (w 0x3d409a401386ea 0x5600290ad0e2a 0x5446589250019 0x36871800514da) (w 0x3d9c00183bd000e 0x343a08002802b 0x3d4005400d800e 0x24cc007803c8017))) (q (q (w 0x232c49289311246 0x1c53680bf0016 0x540028009001a 0x2e409040079ece) (w 0x400380a70012 0x435c8f670006 0x285400881b2800f 0x5040b0400b8006)) (q (w 0x30450a81b30286 0x14bc310400d8006 0x87c71689a3084a 0xc00283c10012) (w 0x2c0068006800b 0x57c0ab839e8013 0x7640f281e702da 0x2e50a836d024e)))) (q (q (w 0x1c0608001000a 0x4c03740058006 0x160038009000a 0x30400283c10015) (w 0x1ae400380030002 0x2 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  intro h28 h31 h32 h55 h59 h61 h71 h80 h95 h96 h97 h112 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3841,(R u1 Z8 1),(R u1 Z8 1)⟩,Z935,(R u98 Z1836 98),Z2680⟩,⟨⟨Z315,Z3940,Z315,Z315⟩,(R u82 Z1121 82),(R u112 Z2039 112),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z542,Z4018,Z542,Z542⟩,Z1288,Z2181,Z3318⟩,⟨⟨Z692,Z4125,Z692,Z692⟩,Z1510,(R u112 Z2368 112),Z3616⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3877,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z974 18),Z1881,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R (R Z403 u71 71) u80 80),(R Z3959 u124 124),(R (R Z403 u71 71) u80 80),(R (R Z403 u71 71) u80 80)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2060,Z2978⟩,⟨⟨Z564,Z4039,Z564,Z564⟩,(R u28 Z1344 28),Z2233,Z3397⟩,⟨⟨Z729,(R Z4149 u124 124),Z729,Z729⟩,(R u32 (R u28 Z1617 28) 32),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3683⟩⟩,⟨⟨⟨Z187,Z3902,Z187,Z187⟩,Z1039,(R u34 Z1912 34),Z2787⟩,⟨⟨(R u65 Z447 65),Z3978,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1212,Z2102,(R (R u123 Z3068 123) u124 124)⟩,⟨⟨Z627,Z4060,Z627,Z627⟩,(R u32 (R u28 Z1407 28) 32),(R Z2297 u61 61),Z3488⟩,⟨⟨(R u32 Z785 32),(R Z4165 u124 124),(R u32 Z785 32),(R u32 Z785 32)⟩,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R u82 Z2577 82) 98),Z3745⟩⟩,⟨⟨⟨Z275,Z3921,Z275,Z275⟩,Z1076,(R Z1982 u55 55),(R Z2884 u55 55)⟩,⟨⟨Z513,Z4002,Z513,Z513⟩,Z1247,(R u98 Z2145 98),Z3223⟩,⟨⟨Z653,Z4107,Z653,Z653⟩,Z1481,Z2337,Z3546⟩,⟨(R u18 (R Z900 u2 2) 18),Z1790,(R u123 Z2635 123),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,Z941,(R u98 Z1840 98),(R Z2697 u124 124)⟩,⟨⟨Z320,Z3944,Z320,Z320⟩,Z1132,Z2043,Z2946⟩,⟨⟨Z546,Z4024,Z546,Z546⟩,(R u18 Z1297 18),(R Z2195 u59 59),Z3324⟩,⟨⟨Z706,Z4129,Z706,Z706⟩,(R u32 Z1515 32),Z2374,Z3632⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u28 (R u18 Z985 18) 28),Z1893,Z2755⟩,⟨⟨(R u1 Z417 1),Z3963,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1187 32),Z2070,Z2997⟩,⟨⟨Z600,Z4044,Z600,Z600⟩,Z1381,(R u112 Z2254 112),Z3427⟩,⟨⟨(R Z749 u31 31),Z4153,(R Z749 u31 31),(R Z749 u31 31)⟩,(R u34 (R u1 Z1663 1) 34),Z2499,Z3696⟩⟩,⟨⟨⟨Z194,Z3908,Z194,Z194⟩,Z1048,(R u98 Z1932 98),Z2799⟩,⟨⟨Z455,Z3982,Z455,Z455⟩,Z1224,(R Z2112 u97 97),(R u28 Z3091 28)⟩,⟨⟨Z632,Z4064,Z632,Z632⟩,(R u28 Z1418 28),Z2307,Z3495⟩,⟨(R u32 Z794 32),Z1754,Z2594,Z3771⟩⟩,⟨⟨⟨Z288,Z3926,Z288,Z288⟩,(R u18 Z1083 18),(R (R Z2005 u111 111) u119 119),Z2904⟩,⟨⟨Z522,Z4006,Z522,Z522⟩,Z1256,(R u98 Z2154 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z658,Z4111,Z658,Z658⟩,(R (R Z1496 u95 95) u125 125),Z2349,Z3560⟩,⟨(R u82 Z906 82),(R Z1796 u97 97),Z2647,Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3861,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z951,Z1866,Z2719⟩,⟨⟨Z377,Z3950,Z377,Z377⟩,(R (R Z1153 u31 31) u55 55),Z2047,(R Z2963 u125 125)⟩,⟨⟨Z555,Z4029,Z555,Z555⟩,(R u82 Z1322 82),(R u123 Z2210 123),Z3333⟩,⟨⟨(R Z718 u80 80),Z4141,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1533,(R u63 Z2396 63),Z3641⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3886,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u82 Z1009 82),(R Z1900 u97 97),Z2767⟩,⟨⟨(R u1 Z424 1),Z3969,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1192,Z2080,(R Z3015 u124 124)⟩,⟨⟨(R Z615 u92 92),(R Z4048 u124 124),(R Z615 u92 92),(R Z615 u92 92)⟩,(R (R Z1388 u92 92) u95 95),(R u112 Z2267 112),Z3462⟩,⟨⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z4157,(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,(R u34 Z1723 34),(R Z2537 u97 97),Z3718⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3913,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1058,(R u98 Z1942 98),Z2804⟩,⟨⟨Z489,Z3986,Z489,Z489⟩,(R Z1232 u96 96),Z2117,Z3195⟩,⟨⟨Z638,Z4091,Z638,Z638⟩,Z1455,(R (R Z2323 u111 111) u125 125),Z3517⟩,⟨(R u18 (R u1 Z836 1) 18),Z1766,(R (R Z2615 u55 55) u59 59),Z3786⟩⟩,⟨⟨⟨Z302,Z3932,Z302,Z302⟩,(R u82 Z1103 82),(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z529,Z4010,Z529,Z529⟩,Z1267,(R u98 Z2161 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z664,Z4116,Z664,Z664⟩,(R u32 Z1501 32),(R u112 Z2358 112),Z3589⟩,⟨(R u82 Z912 82),(R u34 Z1802 34),Z2655,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3873,(R u1 Z100 1),(R u1 Z100 1)⟩,Z966,Z1874,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z392,Z3955,Z392,Z392⟩,(R (R Z1176 u71 71) u95 95),(R u112 Z2054 112),Z2969⟩,⟨⟨Z560,Z4033,Z560,Z560⟩,(R u82 Z1334 82),(R Z2218 u111 111),Z3341⟩,⟨⟨(R Z723 u80 80),Z4145,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1545,(R u63 Z2402 63),Z3651⟩⟩,⟨⟨⟨Z175,Z3898,Z175,Z175⟩,Z1027,Z1905,Z2779⟩,⟨⟨(R u65 Z440 65),Z3974,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1200 32),Z2091,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z619,Z4055,Z619,Z619⟩,(R u32 (R u28 Z1401 28) 32),Z2281,Z3467⟩,⟨⟨Z778,Z4161,Z778,Z778⟩,(R u98 Z1737 98),(R u34 (R u18 Z2551 18) 34),Z3733⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3917,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1069,(R u98 Z1949 98),Z2875⟩,⟨⟨(R Z509 u66 66),Z3995,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1236,(R u34 Z2128 34),(R Z3200 u61 61)⟩,⟨⟨Z648,(R Z4099 u124 124),Z648,Z648⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2328 u111 111) u125 125),Z3539⟩,⟨(R u82 (R u65 Z862 65) 82),Z1778,(R u123 Z2628 123),Z3797⟩⟩,⟨⟨⟨Z308,Z3936,Z308,Z308⟩,(R u82 Z1114 82),Z2017,Z2922⟩,⟨⟨Z533,(R Z4014 u124 124),Z533,Z533⟩,Z1280,Z2171,(R u63 Z3269 63)⟩,⟨⟨Z670,Z4120,Z670,Z670⟩,Z1506,Z2363,Z3596⟩,⟨Z922,(R u98 Z1826 98),Z2670,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3847,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z936,(R u98 Z1837 98),Z2683⟩,⟨⟨Z316,Z3941,Z316,Z316⟩,Z1126,Z2040,(R u123 Z2940 123)⟩,⟨⟨Z543,Z4020,Z543,Z543⟩,(R u28 (R u18 Z1290 18) 28),Z2185,Z3319⟩,⟨⟨Z694,Z4126,Z694,Z694⟩,(R u32 Z1512 32),(R u112 Z2369 112),Z3617⟩⟩,⟨⟨⟨Z113,Z3879,Z113,Z113⟩,(R u28 (R u18 Z981 18) 28),Z1882,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R (R Z404 u71 71) u80 80),Z3960,(R (R Z404 u71 71) u80 80),(R (R Z404 u71 71) u80 80)⟩,Z1182,Z2064,Z2989⟩,⟨⟨Z565,Z4040,Z565,Z565⟩,(R u28 Z1349 28),Z2239,Z3399⟩,⟨⟨Z735,(R Z4150 u124 124),Z735,Z735⟩,(R u32 (R u28 Z1618 28) 32),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3684⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3904,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1043,(R u34 Z1916 34),Z2788⟩,⟨⟨(R u65 Z449 65),(R Z3979 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1214,Z2103,Z3085⟩,⟨⟨Z628,Z4061,Z628,Z628⟩,(R u32 (R u28 Z1411 28) 32),(R Z2299 u61 61),Z3489⟩,⟨⟨Z788,Z4166,Z788,Z788⟩,Z1746,(R u98 (R u82 Z2583 82) 98),Z3756⟩⟩,⟨⟨⟨Z276,Z3922,Z276,Z276⟩,(R u18 Z1077 18),(R Z1983 u55 55),Z2897⟩,⟨⟨Z517,Z4003,Z517,Z517⟩,Z1248,(R u98 Z2148 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z654,Z4108,Z654,Z654⟩,Z1490,Z2338,Z3550⟩,⟨(R u82 Z901 82),Z1791,Z2636,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,Z948,(R u98 Z1841 98),(R Z2699 u124 124)⟩,⟨⟨Z323,Z3945,Z323,Z323⟩,Z1135,Z2044,(R u123 Z2953 123)⟩,⟨⟨Z547,Z4026,Z547,Z547⟩,(R u28 (R u18 Z1299 18) 28),(R Z2196 u59 59),Z3325⟩,⟨⟨Z707,Z4130,Z707,Z707⟩,(R u32 Z1516 32),Z2375,Z3635⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z997 82),Z1894,Z2756⟩,⟨⟨(R u1 Z420 1),Z3964,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1189,Z2074,Z3001⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4045,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,(R u123 Z1382 123),(R u112 Z2256 112),Z3451⟩,⟨⟨(R Z750 u31 31),Z4154,(R Z750 u31 31),(R Z750 u31 31)⟩,(R u34 (R u1 Z1666 1) 34),Z2511,Z3697⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3910,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1051,(R u98 Z1936 98),Z2800⟩,⟨⟨(R Z483 u2 2),Z3983,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1227,(R Z2114 u97 97),(R Z3092 u59 59)⟩,⟨⟨Z633,Z4081,Z633,Z633⟩,Z1447,Z2309,Z3496⟩,⟨(R Z799 u48 48),Z1763,Z2597,Z3773⟩⟩,⟨⟨⟨Z289,Z3928,Z289,Z289⟩,(R u18 Z1087 18),(R (R Z2006 u71 71) u111 111),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z524,Z4007,Z524,Z524⟩,Z1259,(R u98 Z2157 98),(R Z3228 u125 125)⟩,⟨⟨Z659,(R Z4112 u124 124),Z659,Z659⟩,(R (R Z1497 u95 95) u125 125),(R Z2351 u48 48),Z3575⟩,⟨(R u82 Z907 82),Z1799,Z2652,Z3823⟩⟩⟩,⟨⟨⟨⟨Z88,Z3862,Z88,Z88⟩,Z960,Z1867,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z378,Z3951,Z378,Z378⟩,(R (R Z1154 u31 31) u55 55),(R u112 Z2051 112),Z2965⟩,⟨⟨Z556,Z4030,Z556,Z556⟩,(R u82 Z1323 82),Z2211,Z3335⟩,⟨⟨(R Z719 u80 80),Z4142,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1534,(R u63 Z2398 63),Z3642⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3895,(R Z165 u2 2),(R Z165 u2 2)⟩,(R Z1021 u92 92),(R Z1901 u97 97),Z2768⟩,⟨⟨(R u1 Z426 1),Z3970,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u32 Z1196 32),Z2083,(R Z3017 u124 124)⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4049,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,(R u32 (R u28 Z1395 28) 32),(R Z2273 u124 124),Z3463⟩,⟨⟨(R (R (R (R Z774 u71 71) u80 80) u95 95) u111 111),Z4158,(R (R (R (R Z774 u71 71) u80 80) u95 95) u111 111),(R (R (R (R Z774 u71 71) u80 80) u95 95) u111 111)⟩,(R u34 (R Z1729 u2 2) 34),(R Z2538 u97 97),Z3719⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3914,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1063,(R u98 Z1943 98),Z2805⟩,⟨⟨Z497,Z3991,Z497,Z497⟩,(R Z1233 u96 96),(R u34 Z2119 34),Z3197⟩,⟨⟨Z645,Z4093,Z645,Z645⟩,Z1464,(R Z2324 u111 111),Z3521⟩,⟨(R u18 (R u1 Z838 1) 18),Z1768,(R (R Z2616 u55 55) u59 59),Z3787⟩⟩,⟨⟨⟨Z304,Z3933,Z304,Z304⟩,(R u82 Z1107 82),Z2011,(R Z2911 u128 128)⟩,⟨⟨Z530,Z4011,Z530,Z530⟩,Z1268,(R u98 Z2163 98),(R u63 Z3265 63)⟩,⟨⟨Z665,Z4117,Z665,Z665⟩,(R u32 Z1502 32),(R u112 Z2359 112),Z3591⟩,⟨(R u82 Z914 82),(R u34 Z1810 34),Z2656,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3874,(R u1 Z101 1),(R u1 Z101 1)⟩,Z967,Z1875,Z2736⟩,⟨⟨Z398,Z3956,Z398,Z398⟩,(R (R Z1177 u95 95) u119 119),(R u112 Z2055 112),Z2971⟩,⟨⟨Z561,Z4034,Z561,Z561⟩,(R Z1337 u92 92),Z2223,Z3349⟩,⟨⟨Z724,Z4146,Z724,Z724⟩,Z1546,(R u112 Z2472 112),Z3665⟩⟩,⟨⟨⟨Z176,Z3899,Z176,Z176⟩,Z1032,(R u34 Z1906 34),Z2781⟩,⟨⟨(R u65 Z441 65),Z3975,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u32 Z1202 32),Z2094,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z621,Z4057,Z621,Z621⟩,(R u28 Z1403 28),Z2283,Z3469⟩,⟨⟨Z779,Z4162,Z779,Z779⟩,(R u98 Z1739 98),(R u34 (R u18 Z2557 18) 34),Z3735⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3918,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1070,Z1958,(R Z2880 u55 55)⟩,⟨⟨(R Z510 u66 66),Z3996,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1239,(R u34 Z2131 34),(R Z3201 u61 61)⟩,⟨⟨Z650,Z4103,Z650,Z650⟩,(R (R Z1473 u31 31) u61 61),Z2329,Z3540⟩,⟨(R u82 (R u65 Z864 65) 82),Z1779,(R u123 Z2629 123),Z3799⟩⟩,⟨⟨⟨Z309,Z3937,Z309,Z309⟩,(R u82 Z1115 82),Z2018,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z536,Z4015,Z536,Z536⟩,Z1282,Z2172,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z671,Z4121,Z671,Z671⟩,Z1507,Z2364,Z3613⟩,⟨Z924,(R u98 Z1827 98),Z2671,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3848,(R u65 Z24 65),(R u65 Z24 65)⟩,Z937,(R u98 Z1838 98),Z2692⟩,⟨⟨Z317,Z3942,Z317,Z317⟩,Z1129,Z2041,(R u123 Z2941 123)⟩,⟨⟨Z544,Z4022,Z544,Z544⟩,(R u18 Z1293 18),(R Z2191 u59 59),Z3321⟩,⟨⟨Z695,Z4127,Z695,Z695⟩,(R u32 Z1513 32),(R u112 Z2370 112),Z3619⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z983 18),Z1886,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z406,Z3961,Z406,Z406⟩,(R u32 Z1184 32),Z2065,Z2990⟩,⟨⟨(R u28 Z575 28),Z4042,(R u28 Z575 28),(R u28 Z575 28)⟩,Z1355,(R u112 Z2250 112),Z3412⟩,⟨⟨(R Z747 u31 31),Z4151,(R Z747 u31 31),(R Z747 u31 31)⟩,(R u32 (R u28 Z1623 28) 32),(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3686⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3906,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1044,(R u34 Z1917 34),Z2793⟩,⟨⟨(R u65 Z450 65),Z3980,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1215,Z2109,(R u28 Z3086 28)⟩,⟨⟨Z630,Z4062,Z630,Z630⟩,(R u32 (R u28 Z1412 28) 32),(R Z2300 u61 61),Z3491⟩,⟨⟨(R u32 Z789 32),(R Z4167 u124 124),(R u32 Z789 32),(R u32 Z789 32)⟩,Z1751,(R u98 (R u82 Z2586 82) 98),Z3763⟩⟩,⟨⟨⟨Z277,Z3923,Z277,Z277⟩,(R u18 Z1081 18),(R Z1984 u55 55),Z2898⟩,⟨⟨Z518,Z4004,Z518,Z518⟩,Z1251,(R u98 Z2151 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z656,Z4109,Z656,Z656⟩,(R Z1494 u95 95),Z2339,Z3553⟩,⟨(R u82 Z902 82),(R Z1793 u97 97),(R u123 Z2640 123),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3859,(R u65 Z29 65),(R u65 Z29 65)⟩,Z949,Z1852,Z2700⟩,⟨⟨Z353,Z3947,Z353,Z353⟩,Z1141,(R u112 Z2045 112),(R u123 Z2954 123)⟩,⟨⟨Z550,Z4027,Z550,Z550⟩,(R u28 (R u18 Z1303 18) 28),(R u123 Z2199 123),Z3327⟩,⟨⟨Z715,(R Z4131 u124 124),Z715,Z715⟩,Z1519,Z2380,Z3637⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3884,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1000 82),Z1898,Z2757⟩,⟨⟨(R u1 Z421 1),Z3965,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u32 Z1190 32),Z2076,Z3010⟩,⟨⟨(R Z613 u80 80),Z4046,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u123 Z1383 123),Z2258,Z3458⟩,⟨⟨(R (R (R Z771 u71 71) u80 80) u95 95),Z4155,(R (R (R Z771 u71 71) u80 80) u95 95),(R (R (R Z771 u71 71) u80 80) u95 95)⟩,(R u34 (R u1 Z1668 1) 34),Z2513,Z3704⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3911,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1053,(R u98 Z1937 98),Z2801⟩,⟨⟨Z486,Z3984,Z486,Z486⟩,(R Z1229 u96 96),(R Z2115 u97 97),Z3177⟩,⟨⟨Z634,Z4083,Z634,Z634⟩,Z1452,Z2311,Z3498⟩,⟨Z830,Z1764,Z2598,Z3774⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3929,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1089 18),(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z525,Z4008,Z525,Z525⟩,Z1260,(R u98 Z2158 98),(R Z3229 u128 128)⟩,⟨⟨Z660,Z4113,Z660,Z660⟩,(R (R Z1499 u95 95) u125 125),(R u112 Z2356 112),Z3579⟩,⟨(R u82 Z909 82),(R u34 Z1800 34),Z2653,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3866,(R u1 Z91 1),(R u1 Z91 1)⟩,Z961,Z1868,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z379,Z3953,Z379,Z379⟩,(R (R Z1155 u31 31) u55 55),(R u112 Z2052 112),Z2966⟩,⟨⟨Z557,Z4031,Z557,Z557⟩,(R u82 Z1331 82),(R u123 Z2212 123),Z3337⟩,⟨⟨(R Z720 u80 80),Z4143,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1535,(R u63 Z2399 63),Z3644⟩⟩,⟨⟨⟨Z172,Z3896,Z172,Z172⟩,Z1023,(R Z1903 u97 97),Z2776⟩,⟨⟨(R u65 Z434 65),Z3971,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1197 32),Z2086,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4053,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,(R u32 (R u28 Z1399 28) 32),Z2276,Z3464⟩,⟨⟨(R (R (R (R Z775 u71 71) u80 80) u95 95) u111 111),Z4159,(R (R (R (R Z775 u71 71) u80 80) u95 95) u111 111),(R (R (R (R Z775 u71 71) u80 80) u95 95) u111 111)⟩,(R u98 Z1735 98),(R Z2539 u97 97),Z3721⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3915,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1064,(R u98 Z1944 98),Z2859⟩,⟨⟨Z498,Z3993,Z498,Z498⟩,(R Z1234 u96 96),(R u34 Z2122 34),(R Z3198 u61 61)⟩,⟨⟨Z646,Z4095,Z646,Z646⟩,(R (R Z1469 u31 31) u61 61),(R (R Z2325 u111 111) u125 125),Z3524⟩,⟨(R u18 (R u1 Z840 1) 18),Z1769,(R (R Z2619 u55 55) u59 59),Z3789⟩⟩,⟨⟨⟨Z305,Z3934,Z305,Z305⟩,(R u82 Z1109 82),Z2014,Z2912⟩,⟨⟨Z531,Z4012,Z531,Z531⟩,Z1273,Z2166,(R u63 Z3266 63)⟩,⟨⟨Z666,Z4118,Z666,Z666⟩,(R u32 Z1503 32),Z2361,Z3593⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1811 34),Z2664,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3875,(R u1 Z102 1),(R u1 Z102 1)⟩,Z970,Z1877,Z2745⟩,⟨⟨(R (R Z400 u71 71) u80 80),Z3957,(R (R Z400 u71 71) u80 80),(R (R Z400 u71 71) u80 80)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2056,Z2972⟩,⟨⟨Z562,Z4036,Z562,Z562⟩,Z1341,Z2226,Z3357⟩,⟨⟨Z725,Z4147,Z725,Z725⟩,(R Z1547 u96 96),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3670⟩⟩,⟨⟨⟨Z184,Z3900,Z184,Z184⟩,Z1037,(R u34 Z1910 34),Z2782⟩,⟨⟨(R u65 Z443 65),Z3976,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1205,Z2096,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z622,Z4058,Z622,Z622⟩,(R u28 Z1404 28),Z2285,Z3471⟩,⟨⟨(R u32 Z780 32),(R Z4163 u124 124),(R u32 Z780 32),(R u32 Z780 32)⟩,(R u98 Z1740 98),(R u34 (R u18 Z2560 18) 34),Z3737⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3919,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1072,Z1971,(R Z2881 u55 55)⟩,⟨⟨(R Z511 u66 66),Z3997,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1242,(R u34 Z2134 34),Z3220⟩,⟨⟨Z651,Z4104,Z651,Z651⟩,Z1478,Z2335,Z3542⟩,⟨(R u82 (R u65 Z866 65) 82),Z1782,Z2630,Z3800⟩⟩,⟨⟨⟨Z310,(R Z3938 u124 124),Z310,Z310⟩,(R u82 Z1119 82),Z2021,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z539,Z4016,Z539,Z539⟩,Z1285,Z2174,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z674,(R Z4122 u124 124),Z674,Z674⟩,Z1508,Z2365,Z3614⟩,⟨Z926,(R u98 Z1828 98),Z2673,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3849,(R u65 Z25 65),(R u65 Z25 65)⟩,Z938,(R u98 Z1839 98),(R Z2694 u124 124)⟩,⟨⟨Z318,Z3943,Z318,Z318⟩,Z1130,(R u112 Z2042 112),(R u123 Z2942 123)⟩,⟨⟨Z545,Z4023,Z545,Z545⟩,(R u18 Z1296 18),(R Z2193 u59 59),Z3323⟩,⟨⟨Z703,Z4128,Z703,Z703⟩,(R u32 Z1514 32),(R u112 Z2371 112),Z3620⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u28 (R u18 Z984 18) 28),Z1892,Z2753⟩,⟨⟨(R u1 Z414 1),Z3962,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1186,Z2067,Z2991⟩,⟨⟨Z595,Z4043,Z595,Z595⟩,(R (R Z1367 u31 31) u59 59),Z2253,Z3424⟩,⟨⟨(R Z748 u31 31),Z4152,(R Z748 u31 31),(R Z748 u31 31)⟩,(R u32 (R Z1630 u31 31) 32),Z2488,Z3691⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3907,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1046,(R u34 Z1922 34),Z2794⟩,⟨⟨(R u65 Z452 65),Z3981,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1218,(R Z2111 u97 97),(R u28 Z3087 28)⟩,⟨⟨Z631,(R Z4063 u124 124),Z631,Z631⟩,(R u32 (R u28 Z1413 28) 32),(R Z2302 u61 61),Z3493⟩,⟨(R u32 Z791 32),Z1752,(R u98 (R u82 Z2587 82) 98),Z3765⟩⟩,⟨⟨⟨Z287,Z3924,Z287,Z287⟩,(R u18 Z1082 18),Z1985,Z2901⟩,⟨⟨Z519,Z4005,Z519,Z519⟩,Z1254,(R u98 Z2152 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z657,Z4110,Z657,Z657⟩,(R (R Z1495 u95 95) u125 125),Z2348,Z3559⟩,⟨(R u82 Z903 82),(R Z1795 u97 97),(R Z2643 u119 119),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,Z950,Z1854,Z2710⟩,⟨⟨Z372,Z3949,Z372,Z372⟩,(R (R Z1151 u31 31) u55 55),(R u112 Z2046 112),Z2958⟩,⟨⟨Z551,Z4028,Z551,Z551⟩,(R u82 Z1319 82),(R u123 Z2204 123),Z3328⟩,⟨⟨Z716,Z4132,Z716,Z716⟩,Z1532,(R u63 Z2394 63),Z3639⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1008 82),(R Z1899 u97 97),Z2762⟩,⟨⟨(R u1 Z423 1),Z3967,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u32 Z1191 32),Z2077,(R Z3013 u124 124)⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4047,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,(R u123 Z1387 123),(R u112 Z2262 112),Z3460⟩,⟨⟨(R (R (R Z772 u71 71) u80 80) u111 111),(R Z4156 u124 124),(R (R (R Z772 u71 71) u80 80) u111 111),(R (R (R Z772 u71 71) u80 80) u111 111)⟩,(R u34 (R u1 Z1669 1) 34),Z2525,Z3706⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3912,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1057,(R u98 Z1938 98),Z2802⟩,⟨⟨Z488,Z3985,Z488,Z488⟩,(R Z1230 u96 96),(R Z2116 u97 97),Z3194⟩,⟨⟨Z637,Z4088,Z637,Z637⟩,Z1453,Z2320,Z3500⟩,⟨(R u18 (R u1 Z833 1) 18),Z1765,Z2610,Z3784⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3930,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1094 18),(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z528,Z4009,Z528,Z528⟩,Z1262,(R u98 Z2160 98),(R u63 Z3235 63)⟩,⟨⟨Z663,Z4114,Z663,Z663⟩,Z1500,(R u112 Z2357 112),Z3582⟩,⟨(R u82 Z910 82),(R u34 Z1801 34),Z2654,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3868,(R u1 Z99 1),(R u1 Z99 1)⟩,Z962,Z1872,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z391,Z3954,Z391,Z391⟩,Z1156,Z2053,Z2968⟩,⟨⟨Z558,(R Z4032 u124 124),Z558,Z558⟩,(R u82 Z1332 82),(R u123 Z2216 123),Z3339⟩,⟨⟨(R Z721 u80 80),Z4144,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1536,(R u63 Z2401 63),Z3649⟩⟩,⟨⟨⟨Z174,Z3897,Z174,Z174⟩,Z1025,(R Z1904 u97 97),Z2778⟩,⟨⟨(R u65 Z437 65),Z3973,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1199 32),Z2089,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z618,Z4054,Z618,Z618⟩,(R u32 (R u28 Z1400 28) 32),Z2277,Z3465⟩,⟨⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R Z4160 u124 124),(R (R (R Z776 u71 71) u95 95) u111 111),(R (R (R Z776 u71 71) u95 95) u111 111)⟩,(R u98 Z1736 98),Z2541,Z3722⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3916 u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1065,(R u98 Z1948 98),Z2872⟩,⟨⟨Z501,Z3994,Z501,Z501⟩,Z1235,(R u34 Z2125 34),(R Z3199 u61 61)⟩,⟨⟨Z647,Z4097,Z647,Z647⟩,(R (R Z1470 u31 31) u61 61),(R (R Z2326 u111 111) u125 125),Z3536⟩,⟨(R u82 (R u65 Z859 65) 82),Z1777,(R (R Z2620 u55 55) u59 59),Z3793⟩⟩,⟨⟨⟨Z307,Z3935,Z307,Z307⟩,(R u82 Z1113 82),Z2015,Z2921⟩,⟨⟨Z532,(R Z4013 u124 124),Z532,Z532⟩,Z1274,Z2170,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z669,Z4119,Z669,Z669⟩,(R u32 Z1504 32),Z2362,Z3595⟩,⟨Z917,(R u34 Z1814 34),Z2665,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3876,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u28 (R u18 Z972 18) 28),Z1880,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R (R Z401 u71 71) u80 80),Z3958,(R (R Z401 u71 71) u80 80),(R (R Z401 u71 71) u80 80)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u112 Z2057 112),Z2977⟩,⟨⟨Z563,Z4038,Z563,Z563⟩,(R u28 Z1343 28),Z2231,Z3385⟩,⟨⟨Z726,Z4148,Z726,Z726⟩,(R Z1552 u96 96),(R u112 (R (R Z2483 u80 80) u111 111) 112),Z3680⟩⟩,⟨⟨⟨Z185,Z3901,Z185,Z185⟩,Z1038,(R u34 Z1911 34),Z2783⟩,⟨⟨(R u65 Z446 65),Z3977,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1211,Z2097,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z625,Z4059,Z625,Z625⟩,(R u32 (R u28 Z1406 28) 32),Z2294,Z3475⟩,⟨⟨(R u32 Z783 32),Z4164,(R u32 Z783 32),(R u32 Z783 32)⟩,(R u98 Z1742 98),(R u34 (R u18 Z2561 18) 34),Z3739⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3920,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1074,(R Z1979 u55 55),(R Z2883 u55 55)⟩,⟨⟨Z512,Z3998,Z512,Z512⟩,Z1245,(R u34 Z2135 34),Z3222⟩,⟨⟨Z652,Z4106,Z652,Z652⟩,Z1479,Z2336,Z3543⟩,⟨(R u18 Z890 18),Z1789,(R u123 Z2634 123),Z3801⟩⟩,⟨⟨⟨Z314,Z3939,Z314,Z314⟩,(R u82 Z1120 82),(R Z2033 u48 48),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z541,Z4017,Z541,Z541⟩,Z1286,Z2175,Z3317⟩,⟨⟨Z675,Z4123,Z675,Z675⟩,Z1509,(R u112 Z2367 112),Z3615⟩,⟨Z934,(R u98 Z1829 98),Z2679,Z3839⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
