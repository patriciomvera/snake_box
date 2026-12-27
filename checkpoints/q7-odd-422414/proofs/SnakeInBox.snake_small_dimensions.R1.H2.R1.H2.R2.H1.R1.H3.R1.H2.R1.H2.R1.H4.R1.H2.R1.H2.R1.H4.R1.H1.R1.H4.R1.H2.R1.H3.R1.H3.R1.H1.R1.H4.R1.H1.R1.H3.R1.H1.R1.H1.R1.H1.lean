import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126456051843126) (lf 90119) (lf 90119)) (lf 1417379) (lf 8560262142083443769480) (lf 136905641238713)) (node (node (lf 918820095555379338) (lf 16241279082) (lf 918820095555379338) (lf 918820095555379338)) (lf 7315267629) (lf 14430150867) (lf 3326259)) (node (lf 86321931657363) (lf 12148170901) (lf 136903761928345) (lf 3482023)) (node (lf 102815008792731) (lf 35738222026781) (lf 7315742819) (lf 131951865233436))) (node (node (node (lf 4764852231) (lf 548928) (lf 4764852231) (lf 4764852231)) (lf 100617059377319) (lf 15906480331) (lf 16376496316)) (node (lf 96216999387271) (lf 1360113478899417126) (lf 7852433429) (lf 3178821)) (node (lf 47832447049751) (lf 828762948696850582) (lf 1843297) (lf 3416479)) (node (lf 33537051025429) (lf 175926222979120) (lf 1892559) (lf 131951999451166))) (node (node (node (lf 9740205152083657170950) (lf 16241279043) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3288670217) (lf 53331750412365) (lf 3457297)) (node (lf 10035389090457605750792) (lf 62126769446929) (lf 972895731106496662) (lf 3211601)) (node (lf 118209782210711) (lf 35737953443865) (lf 958565) (lf 9664544784)) (node (lf 720663361889681550) (lf 98530627489893313900199942) (lf 7852679251) (lf 15033172003))) (node (node (node (lf 5033517067) (lf 136353804124246) (lf 5033517067) (lf 5033517067)) (lf 1400875) (lf 114912858284177) (lf 3227941)) (node (lf 3422773267) (lf 133602945163411) (lf 66526963769369) (lf 3539297)) (node (lf 119307280490633) (lf 4094124083) (lf 66527500755017) (lf 10201374744)) (node (lf 1008894837821505688) (lf 5436416071) (lf 13724904574675183108148) (lf 113261375242286)))) (node (node (node (node (lf 1204359) (lf 136351656640566) (lf 1204359) (lf 1204359)) (lf 1482925) (lf 13893214411) (lf 136905574121656)) (node (node (lf 25840603766799) (lf 136355683172466) (lf 25840603766799) (lf 25840603766799)) (lf 11879686315) (lf 16309215443) (lf 3473719)) (node (lf 954862087519248530) (lf 12685058197) (lf 9150562459341049888920) (lf 3277173)) (node (lf 10537361547) (lf 103916399665309) (lf 7181459531) (lf 10940039198))) (node (node (node (lf 9597689991) (lf 827456) (lf 9597689991) (lf 9597689991)) (lf 127004935774343) (lf 15906480269) (lf 3227907)) (node (lf 96217938911371) (lf 11879702699) (lf 14564368533) (lf 3293509)) (node (lf 118207768879251) (lf 101167352037526) (lf 15101264080) (lf 9663963152)) (node (lf 103914654638235) (lf 811075) (lf 1974385) (lf 11678277678))) (node (node (node (lf 92919001325703) (lf 13825253454) (lf 92919001325703) (lf 92919001325703)) (lf 7046766601) (lf 62128917192783) (lf 3424537)) (node (lf 6493974569610265067656) (lf 132503030833297) (lf 1777753) (lf 3359063)) (node (lf 7896026202252887867526) (lf 136901614297269) (lf 1612345848116297766) (lf 85772107743256)) (node (lf 87421510402190) (lf 113812943986823) (lf 134706483716307) (lf 868387))) (node (node (node (lf 10403045515) (lf 131956428636256) (lf 10403045515) (lf 10403045515)) (lf 102816082665643) (lf 132506252353741) (lf 3162407)) (node (lf 10403094675) (lf 8929061900174174208146) (lf 123709622509769) (lf 3424615)) (node (lf 7969714099905612644488) (lf 3959775259) (lf 136905372803303) (lf 133051108442136)) (node (lf 319523) (lf 5436416009) (lf 16443662549) (lf 126455514972206)))) (node (node (node (node (lf 1335443) (lf 117660227125306) (lf 1335443) (lf 1335443)) (lf 56628003282983) (lf 1679437) (lf 942187)) (node (lf 43432789794827) (lf 12685025453) (lf 1089988771796639890) (lf 3350935)) (node (lf 30238650343447) (lf 31339772698647) (lf 1720522) (lf 3375481)) (node (lf 102815008776331) (lf 12685107357) (lf 13429720636300764741676) (lf 10603724830))) (node (node (node (lf 10134610055) (lf 16241279040) (lf 10134610055) (lf 10134610055)) (lf 127005875298439) (lf 1504246261309063238) (lf 3350935)) (node (lf 113811198828687) (lf 35737416622125) (lf 1540279456911474758) (lf 3293511)) (node (lf 100615582834823) (lf 66524279136309) (lf 123709555343520) (lf 102264245534736)) (node (lf 846764701413228684) (lf 1745097) (lf 1657386792259289136) (lf 12483584058))) (node (node (node (lf 110512261243017) (lf 133054732320846) (lf 110512261243017) (lf 110512261243017)) (lf 15637749927) (lf 53331750395921) (lf 3391773)) (node (lf 7674638256168252850312) (lf 1080961229026295952) (lf 66526963769431) (lf 3539287)) (node (lf 10330573028832560988180) (lf 136901614280857) (lf 128108608643239) (lf 95667712540696)) (node (lf 88521357598865) (lf 127008023109831) (lf 134156727894194) (lf 16241279011))) (node (node (node (lf 13624369291) (lf 16107044965) (lf 13624369291) (lf 13624369291)) (lf 783720904639398026) (lf 123709085524113) (lf 3359023)) (node (lf 12013723795) (lf 7852171315) (lf 119311441666201) (lf 3211625)) (node (lf 7969822190145161560200) (lf 102816351084699) (lf 136905372803273) (lf 95667980976156)) (node (lf 1368227) (lf 14027399367) (lf 1117027414004367540) (lf 136351119769646)))) (node (node (node (node (lf 1543577607) (lf 12483117114) (lf 1543577607) (lf 1543577607)) (lf 56628540137479) (lf 7315529805) (lf 1999084)) (node (lf 87420906365067) (lf 15906218125) (lf 6241853525) (lf 3473729)) (node (lf 47830836371475) (lf 1396146674501730326) (lf 14094516378) (lf 3506553)) (node (lf 12550627467) (lf 35738222010417) (lf 131957301805228) (lf 123155906297886))) (node (node (node (lf 13355901063) (lf 15033172035) (lf 13355901063) (lf 13355901063)) (lf 3288670247) (lf 14027448523) (lf 3547567)) (node (lf 1187857) (lf 62125695688721) (lf 119311441748119) (lf 3440975)) (node (lf 118208171532435) (lf 66524279136297) (lf 16242204834) (lf 117657408552976)) (node (lf 157232243359766) (lf 47834058006599) (lf 16175145169) (lf 13825064995))) (node (node (node (lf 1812062219) (lf 126458199326806) (lf 1812062219) (lf 1812062219)) (lf 12416524425) (lf 101553901283135817486237712) (lf 3490079)) (node (lf 3422724115) (lf 133602945179827) (lf 66526963769429) (lf 3440993)) (node (lf 101715631349911) (lf 1116994424628740248) (lf 1044962122311188646) (lf 10201096216)) (node (lf 123705863938201) (lf 1035941177416278150) (lf 2007157) (lf 100067235512366))) (node (node (node (lf 86321394720907) (lf 131956831289446) (lf 86321394720907) (lf 86321394720907)) (lf 4094009387) (lf 8855378520966094717072) (lf 3522863)) (node (lf 14161436819) (lf 7852236853) (lf 136903762026649) (lf 3285391)) (node (lf 32437673631771) (lf 102816283967642) (lf 1117024664621465800) (lf 117658213859356)) (node (lf 434211) (lf 14564335817) (lf 1693419988130267192) (lf 113261912113206))))) (node (node (node (node (node (lf 155655) (lf 12214681654) (lf 155655) (lf 155655)) (lf 1482915) (lf 1663051) (lf 136905641107641)) (node (node (lf 918828891648401546) (lf 16643981418) (lf 918828891648401546) (lf 918828891648401546)) (lf 4094009357) (lf 133605092925651) (lf 3424565)) (node (lf 99516339658901) (lf 16443154611) (lf 9150593986187843240136) (lf 3506545)) (node (lf 10671595675) (lf 35738221977629) (lf 7315742795) (lf 133051376877596))) (node (node (node (lf 2617434119) (lf 13825065024) (lf 2617434119) (lf 2617434119)) (lf 96218610196615) (lf 13758980237) (lf 3162371)) (node (lf 113809185431687) (lf 1360113478899417102) (lf 14564368595) (lf 3195205)) (node (lf 47832446984199) (lf 101167352135846) (lf 193520556802136) (lf 3383707)) (node (lf 33537051025421) (lf 581699) (lf 1892527) (lf 133051511095326))) (node (node (node (lf 84122371432583) (lf 16643981379) (lf 84122371432583) (lf 84122371432583)) (lf 7046832169) (lf 62127843434573) (lf 3490065)) (node (lf 97316511015053) (lf 97318524526737) (lf 118761685926038) (lf 3162451)) (node (lf 118209782145159) (lf 66524816023593) (lf 1892455) (lf 131951059927056)) (node (lf 87971601793174) (lf 98531217785703672605851654) (lf 7852679219) (lf 15033720928))) (node (node (node (lf 9597722763) (lf 15033213024) (lf 9597722763) (lf 9597722763)) (lf 58827026571307) (lf 132506252353743) (lf 3260709)) (node (lf 5570256915) (lf 133603213598867) (lf 123709622509781) (lf 3309923)) (node (lf 119309428007061) (lf 4094124075) (lf 66527500754985) (lf 126454038577176)) (node (lf 1008894837821505680) (lf 7047028807) (lf 16712114419) (lf 117659421818926)))) (node (node (node (node (lf 1335431) (lf 12482773050) (lf 1335431) (lf 1335431)) (lf 98967590600866) (lf 13758980235) (lf 136905573990584)) (node (lf 43432789811215) (lf 12684992683) (lf 14430134419) (lf 3506487)) (node (lf 1237015) (lf 16443220149) (lf 9150593986187843141784) (lf 3309941)) (node (lf 12550643867) (lf 12685107381) (lf 7181459499) (lf 95668115193886))) (node (node (node (lf 10134560903) (lf 15435874368) (lf 10134560903) (lf 10134560903)) (lf 100617059360903) (lf 1062963875027697804) (lf 3285391)) (node (lf 113810124955787) (lf 11745452175) (lf 16443416725) (lf 3342661)) (node (lf 87421443301511) (lf 100617260679318) (lf 15101264032) (lf 10939924496)) (node (lf 103914386186389) (lf 696397) (lf 1657386792527921232) (lf 12214255651))) (node (node (node (lf 110511187370119) (lf 126457662455886) (lf 110511187370119) (lf 110511187370119)) (lf 11879653543) (lf 53331750412305) (lf 3490073)) (node (lf 7674566190327676371080) (lf 132503030800529) (lf 53332287348821) (lf 3424599)) (node (lf 7896026205551422750854) (lf 101717107875993) (lf 1612345848116068390) (lf 86871619387416)) (node (lf 88521357631641) (lf 127008023060679) (lf 134706483585203) (lf 1335402))) (node (node (node (lf 11476787339) (lf 133055940280416) (lf 11476787339) (lf 11476787339)) (lf 102815948431499) (lf 123709085556881) (lf 3211559)) (node (lf 12013707411) (lf 1482805) (lf 136904298930391) (lf 3457383)) (node (lf 7969822190145161576596) (lf 103916399648939) (lf 136904835915977) (lf 136349643374616)) (node (lf 352291) (lf 7047159881) (lf 16443662517) (lf 11677810734)))) (node (node (node (node (lf 89070240874630) (lf 123157785346106) (lf 89070240874630) (lf 89070240874630)) (lf 30239724199943) (lf 6241755211) (lf 942139)) (node (lf 25840603750407) (lf 11879686285) (lf 1744981) (lf 3375425)) (node (lf 47830836387863) (lf 30239992635415) (lf 1720474) (lf 3424633)) (node (lf 10671579275) (lf 12685058205) (lf 16175177933) (lf 10603749406))) (node (node (node (lf 11208351879) (lf 16643981376) (lf 11208351879) (lf 11208351879)) (lf 8486322024707362447522) (lf 1504246261309063182) (lf 3449251)) (node (lf 7600842271574581174410) (lf 35737416622121) (lf 1540279456911474710) (lf 3342663)) (node (lf 118207768879239) (lf 35737953558569) (lf 1859683) (lf 9664200720)) (node (lf 1302559) (lf 1745101) (lf 16175177961) (lf 524323))) (node (node (node (lf 900803498022609030) (lf 136353267253326) (lf 900803498022609030) (lf 900803498022609030)) (lf 12416589993) (lf 62128917192777) (lf 3359007)) (node (lf 7674638256168252833928) (lf 1466419) (lf 53332287348761) (lf 3244381)) (node (lf 10330573028832560988168) (lf 136901614182553) (lf 15504007367) (lf 100065759117336)) (node (lf 123705863954585) (lf 118211393151111) (lf 134156727763122) (lf 16241680498))) (node (node (node (lf 13624500363) (lf 16241279077) (lf 13624500363) (lf 13624500363)) (lf 837764100167843978) (lf 132505178546321) (lf 3440943)) (node (lf 14161207443) (lf 4094107701) (lf 136903762043033) (lf 3309929)) (node (lf 1269787) (lf 103366643826858) (lf 136905372803241) (lf 100066027552796)) (node (lf 1400995) (lf 14564270279) (lf 2039929) (lf 102266795671606)))) (node (node (node (node (lf 2617319431) (lf 131953878499386) (lf 2617319431) (lf 2617319431)) (lf 88858040197222780681601030) (lf 7315628109) (lf 16376496316)) (node (lf 96216999387275) (lf 8707709976289488486540) (lf 7852466261) (lf 3506497)) (node (lf 47832446984211) (lf 1396146124410372118) (lf 53332555767837) (lf 3539321)) (node (lf 6862900449933387776138) (lf 1441187618913452080) (lf 1974503) (lf 10604027934))) (node (node (node (lf 13356032135) (lf 15435874371) (lf 13356032135) (lf 13356032135)) (lf 3825541159) (lf 13893197967) (lf 3178761)) (node (lf 44533509398543) (lf 62126769446957) (lf 119311441649815) (lf 3457359)) (node (lf 118209782145171) (lf 66524279136281) (lf 827491) (lf 123154966773776)) (node (lf 157232243359758) (lf 56630687899719) (lf 1085497268139327664) (lf 13825761358))) (node (node (node (lf 5033287691) (lf 14362165334) (lf 5033287691) (lf 5033287691)) (lf 15637881001) (lf 123709085573325) (lf 3522847)) (node (lf 1812127763) (lf 133603213615283) (lf 53332287332377) (lf 3473761)) (node (lf 119307817394327) (lf 1116994424628641944) (lf 1908841) (lf 113259898847256)) (node (lf 123705863938193) (lf 1035945575462789254) (lf 66528306159701) (lf 102266258800686))) (node (node (node (lf 95118293082253) (lf 133056342933606) (lf 95118293082253) (lf 95118293082253)) (lf 3020251149) (lf 1728595) (lf 3162419)) (node (lf 29139004497941) (lf 93091568025198314593337364) (lf 136904298930377) (lf 3375473)) (node (lf 32437673615379) (lf 1548349) (lf 1117024664621465768) (lf 123155772080156)) (node (lf 434217) (lf 15638077641) (lf 1693419988130136120) (lf 117659958689846))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131953610063926) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1417385) (lf 58829174300683) (lf 136904835801273)) (node (node (lf 918828892453707914) (lf 133057014022256) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315365933) (lf 16309199059) (lf 3359031)) (node (lf 117108525703317) (lf 12685090997) (lf 8265118743802991411352) (lf 3539313)) (node (lf 102814874558611) (lf 35738221912093) (lf 7315742763) (lf 136349911810076))) (node (node (node (lf 4764917767) (lf 14362001472) (lf 4764917767) (lf 4764917767)) (lf 100616656707719) (lf 15906513101) (lf 3187075)) (node (lf 96217938927759) (lf 1360113478899384334) (lf 16443416787) (lf 3227973)) (node (lf 87421443301523) (lf 101167352135830) (lf 193520556802128) (lf 83572547584016)) (node (lf 51131384569877) (lf 614467) (lf 1695919) (lf 136350046027806))) (node (node (node (lf 92918464454791) (lf 117661569302606) (lf 92918464454791) (lf 92918464454791)) (lf 3825541129) (lf 53331750412361) (lf 3522833)) (node (lf 114908697059469) (lf 97318524493969) (lf 118761685827734) (lf 3277139)) (node (lf 6715326495144419672198) (lf 66524816023577) (lf 57731273252903) (lf 133050571571216)) (node (lf 87971601793166) (lf 98531217821732469624815622) (lf 7718330451) (lf 1335397))) (node (node (node (lf 10403029131) (lf 126458870415456) (lf 10403029131) (lf 10403029131)) (lf 58827831894059) (lf 123709085573265) (lf 3309861)) (node (lf 5570453523) (lf 6863008549520194945170) (lf 136903762043093) (lf 3342691)) (node (lf 119309428072601) (lf 4094124059) (lf 108807456308923179341512744) (lf 10201415704)) (node (lf 1008894837687255184) (lf 4899528713) (lf 136905641320661) (lf 123156980039726)))) (node (node (node (node (lf 1204363) (lf 12482797626) (lf 1204363) (lf 1204363)) (lf 1368103) (lf 13893197963) (lf 136904768684216)) (node (lf 43433863553039) (lf 11611234445) (lf 133605092909203) (lf 3522871)) (node (lf 17044108140563) (lf 16443154581) (lf 9150593986187708924056) (lf 3342709)) (node (lf 102815008776339) (lf 103916399599773) (lf 7181262891) (lf 100066161770526))) (node (node (node (lf 11208302727) (lf 868416) (lf 11208302727) (lf 11208302727)) (lf 127005875364007) (lf 1695823) (lf 3293443)) (node (lf 96217938911367) (lf 792729753094504590) (lf 1761367) (lf 3162439)) (node (lf 100615985504407) (lf 1515577) (lf 15101198496) (lf 95667175669776)) (node (lf 720662262378037388) (lf 11953940565911115726914) (lf 1657386792527921200) (lf 12215148598))) (node (node (node (lf 92919001391241) (lf 13825294414) (lf 92919001391241) (lf 92919001391241)) (lf 12416524455) (lf 62127843434513) (lf 3522841)) (node (lf 7674638247921714299016) (lf 1080961229026328744) (lf 66526426882133) (lf 3473751)) (node (lf 1253401) (lf 136901614297257) (lf 1612345298024710182) (lf 10200834072)) (node (lf 88521357631633) (lf 118210990497927) (lf 133605898215603) (lf 16107044899))) (node (node (node (lf 13624270987) (lf 136354475212896) (lf 13624270987) (lf 13624270987)) (lf 102816082649227) (lf 132505178579089) (lf 3309863)) (node (lf 14161191059) (lf 3825639475) (lf 123709622509721) (lf 3506535)) (node (lf 7969822186296669536392) (lf 103916399648923) (lf 136904835915945) (lf 86871887822876)) (node (lf 417827) (lf 5973286921) (lf 16712114389) (lf 131953073193006)))) (node (node (node (node (lf 1105927) (lf 12483076154) (lf 1105927) (lf 1105927)) (lf 56628540203047) (lf 7315497035) (lf 876603)) (node (lf 43432789794823) (lf 15906250925) (lf 6241820755) (lf 3408193)) (node (lf 47832447000599) (lf 1396146674501828646) (lf 1654938) (lf 3449251)) (node (lf 12550660251) (lf 12684992669) (lf 16175177901) (lf 113260301500446))) (node (node (node (lf 13355835527) (lf 13825065027) (lf 13355835527) (lf 13355835527)) (lf 8486285992611741450374) (lf 1504246261309030414) (lf 3482023)) (node (lf 7600842271574581174406) (lf 35737416622097) (lf 1540279456911376406) (lf 3342667)) (node (lf 118209782161559) (lf 35737953558553) (lf 106994141370980030466244642) (lf 9664225296)) (node (lf 17044242358287) (lf 14228750536) (lf 16175177937) (lf 1335360))) (node (node (node (lf 1138699) (lf 123159664394326) (lf 1138699) (lf 1138699)) (lf 11879653513) (lf 62127843385361) (lf 3440927)) (node (lf 1204243) (lf 92487031319405306755432466) (lf 66526426882121) (lf 3318163)) (node (lf 10330573028832560971784) (lf 833265998702641304) (lf 15504007335) (lf 102264782405656)) (node (lf 123705863954577) (lf 127008023044231) (lf 1099011914909499570) (lf 16643981347))) (node (node (node (lf 24740957888523) (lf 16643981413) (lf 24740957888523) (lf 24740957888523)) (lf 837765199679471754) (lf 132506252353681) (lf 3457327)) (node (lf 12013756563) (lf 7852204085) (lf 136904298930389) (lf 3342697)) (node (lf 17044376608787) (lf 103366643826842) (lf 132506789159081) (lf 102265050841116)) (node (lf 1466531) (lf 15638012103) (lf 66527500640313) (lf 12214337590)))) (node (node (node (node (lf 1543626759) (lf 133053390143546) (lf 1543626759) (lf 1543626759)) (lf 88859811084653856798556166) (lf 7315496973) (lf 1999036)) (node (lf 113809185431691) (lf 1433647) (lf 7852499029) (lf 3522881)) (node (lf 30238650327047) (lf 101717107957911) (lf 53332555702301) (lf 3187075)) (node (lf 1286173) (lf 175926223011896) (lf 1974479) (lf 126454441230366))) (node (node (node (lf 7305658333200028598407) (lf 868419) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 2751782921) (lf 936862535504150670) (lf 3293449)) (node (lf 44533509398537) (lf 35737416572945) (lf 118211661586583) (lf 3490127)) (node (lf 100615985488007) (lf 35737953542169) (lf 860261) (lf 9664503824)) (node (lf 157232243326990) (lf 56630687948871) (lf 1990771) (lf 14362001443))) (node (node (node (lf 2885902347) (lf 131955757547606) (lf 2885902347) (lf 2885902347)) (lf 15637749897) (lf 114912858316945) (lf 3178789)) (node (lf 3422740499) (lf 102816619585683) (lf 66526963769417) (lf 3490145)) (node (lf 101715094462601) (lf 1116994424494424216) (lf 66528037642343) (lf 117657945423896)) (node (lf 123705863905425) (lf 1035945575865442438) (lf 66528306159669) (lf 11677466670))) (node (node (node (lf 112710479126669) (lf 136354877866086) (lf 112710479126669) (lf 112710479126669)) (lf 7315234859) (lf 47834460741651) (lf 3277107)) (node (lf 46731190542357) (lf 12416622771) (lf 123709622395033) (lf 3441009)) (node (lf 32437673615371) (lf 35738222026805) (lf 1080992019110232232) (lf 126454307012636)) (node (lf 10773348927599370633250) (lf 15638143177) (lf 1693419987324829752) (lf 123157516910646))))) (node (node (node (node (node (lf 1138823) (lf 133053121708086) (lf 1138823) (lf 1138823)) (lf 1482921) (lf 12175328511995280900106) (lf 136905574121688)) (node (node (lf 1171471) (lf 136355548954736) (lf 1171471) (lf 1171471)) (lf 7315234829) (lf 14295916691) (lf 3424567)) (node (lf 954862087250813074) (lf 16443187381) (lf 9150593986187843240088) (lf 3195253)) (node (lf 10537361555) (lf 11658617006051033448476) (lf 59930564976683) (lf 10603487262))) (node (node (node (lf 4765048839) (lf 15033172032) (lf 4765048839) (lf 4765048839)) (lf 127005875314855) (lf 14027432077) (lf 3195139)) (node (lf 113810124972175) (lf 1360112928808026126) (lf 16443449557) (lf 3260741)) (node (lf 100615582834835) (lf 828762948696850582) (lf 193520556769360) (lf 86871082516496)) (node (lf 10478020865789331144716) (lf 680003) (lf 131956832059566) (lf 11677319203))) (node (node (node (lf 110510650499207) (lf 123159127523406) (lf 110510650499207) (lf 110510650499207)) (lf 7046897705) (lf 62127843434569) (lf 3326229)) (node (lf 114910844559503) (lf 132503030849705) (lf 118211594469526) (lf 3342675)) (node (lf 7895918115861830975622) (lf 101717107974297) (lf 1612345848116297798) (lf 136349106503696)) (node (lf 87971601760398) (lf 118211393167559) (lf 7718199347) (lf 15436374118))) (node (node (node (lf 13624254603) (lf 15033253984) (lf 13624254603) (lf 13624254603)) (lf 58827026554891) (lf 132505178595473) (lf 3326245)) (node (lf 10134659219) (lf 8929043885775664726162) (lf 119311441764505) (lf 3359079)) (node (lf 6789122479188201341064) (lf 3959840795) (lf 108807751456828358694338600) (lf 131951596797976)) (node (lf 1335331) (lf 7047094345) (lf 136905641320629) (lf 11677769774)))) (node (node (node (node (lf 1335435) (lf 113262180548666) (lf 1335435) (lf 1335435)) (lf 30239724216359) (lf 113263389532298) (lf 1121530463204868280)) (node (lf 25840603750411) (lf 15906218155) (lf 16309182611) (lf 3277117)) (node (lf 17044108140551) (lf 1499191) (lf 14161633435) (lf 3252619)) (node (lf 10671579283) (lf 12685107373) (lf 1941613) (lf 102265185058846))) (node (node (node (lf 13355786375) (lf 16107044928) (lf 13355786375) (lf 13355786375)) (lf 127005338427527) (lf 44535523106831) (lf 3326211)) (node (lf 113810124955783) (lf 1450033) (lf 48934106488855) (lf 3211591)) (node (lf 118208171548823) (lf 35737953558581) (lf 123709555343520) (lf 100065222246416)) (node (lf 846764701413228692) (lf 1679561) (lf 1657386792527724592) (lf 12482723875))) (node (node (node (lf 110512261177481) (lf 131955220676686) (lf 110512261177481) (lf 110512261177481)) (lf 11342766217) (lf 62128917192781) (lf 3244315)) (node (lf 7674638256168252850316) (lf 1080961229026328720) (lf 53332287348809) (lf 3490135)) (node (lf 48929945346057) (lf 136901614297241) (lf 15638257891) (lf 10939990040)) (node (lf 123705863954589) (lf 127007083520135) (lf 134156727894226) (lf 16107462768))) (node (node (node (lf 11476885643) (lf 868453) (lf 11476885643) (lf 11476885643)) (lf 837765199746654370) (lf 132506252353737) (lf 3326247)) (node (lf 10403111059) (lf 4094074931) (lf 136903762043081) (lf 3539303)) (node (lf 7969822190145161576584) (lf 103916399583387) (lf 128108608430249) (lf 10940022812)) (node (lf 811043) (lf 7047028745) (lf 16712114357) (lf 133052584837166)))) (node (node (node (node (lf 1006706695) (lf 126456320278586) (lf 1006706695) (lf 1006706695)) (lf 56628003266567) (lf 6241787981) (lf 16443613373)) (node (lf 43433863667727) (lf 15906349229) (lf 7852433491) (lf 3440961)) (node (lf 30238650327059) (lf 1396146674501828630) (lf 14094516378) (lf 3473785)) (node (lf 12550627475) (lf 851282596235411612) (lf 15906480301) (lf 117658348077086))) (node (node (node (lf 11208417415) (lf 14362001475) (lf 11208417415) (lf 11208417415)) (lf 1384489) (lf 1504245711217672206) (lf 3514795)) (node (lf 7600842271574514024582) (lf 62126769446959) (lf 1540278906820018198) (lf 3359055)) (node (lf 100615985488019) (lf 66524816023607) (lf 15436898466) (lf 113259361976336)) (node (lf 1288046537603203086) (lf 1630279) (lf 16175177905) (lf 1335363))) (node (node (node (lf 1812045835) (lf 14362124374) (lf 1812045835) (lf 1812045835)) (lf 15637815465) (lf 62128917192721) (lf 3473695)) (node (lf 1812111379) (lf 102816619602099) (lf 66526426882073) (lf 3375457)) (node (lf 101715094462613) (lf 1116994424628740264) (lf 127008828350631) (lf 10201071640)) (node (lf 88521223381137) (lf 963883583378350214) (lf 133605831098546) (lf 16644333688))) (node (node (node (lf 42333143965709) (lf 15435907174) (lf 42333143965709) (lf 42333143965709)) (lf 1417261) (lf 8855446076609906966728) (lf 3506479)) (node (lf 14161240211) (lf 4094074901) (lf 123709622493337) (lf 3244397)) (node (lf 17044376608779) (lf 103366643761306) (lf 136904835670185) (lf 10469507100)) (node (lf 1859747) (lf 13490512009) (lf 1693419988130267224) (lf 12214362166)))) (node (node (node (node (lf 2617368583) (lf 136351925076026) (lf 2617368583) (lf 2617368583)) (lf 88859811120682653817520134) (lf 14027432139) (lf 1933500)) (node (lf 87420906365063) (lf 26941189316623) (lf 6241820693) (lf 3547567)) (node (lf 47830836371463) (lf 100617327796375) (lf 1567303803253391388) (lf 3219847)) (node (lf 15944730714125) (lf 175926223011888) (lf 1974447) (lf 10604068894))) (node (node (node (lf 9740205152083120300038) (lf 16107044931) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 3825606697) (lf 1712209) (lf 3326217)) (node (lf 10035389090457605750796) (lf 62126769446953) (lf 118761685926086) (lf 3539279)) (node (lf 118208171532423) (lf 66524816023605) (lf 893029) (lf 126453501706256)) (node (lf 88521357582479) (lf 47834057990151) (lf 7852679267) (lf 14362632278))) (node (node (node (lf 5033385995) (lf 133055269191766) (lf 5033385995) (lf 5033385995)) (lf 8560118009301034123400) (lf 123709085573321) (lf 3195173)) (node (lf 5570224147) (lf 133603213631667) (lf 53332287234073) (lf 3514795)) (node (lf 119307280507017) (lf 1531963) (lf 62129454243913) (lf 123155503644696)) (node (lf 725166411895472272) (lf 1646665) (lf 66528305913909) (lf 11677491246))) (node (node (node (lf 774704907479523466) (lf 16107044970) (lf 774704907479523466) (lf 774704907479523466)) (lf 4094042157) (lf 12470512450370236071954) (lf 3309875)) (node (lf 10182981059645284720658) (lf 12685058227) (lf 136904298930329) (lf 3457393)) (node (lf 10404224881745549475850) (lf 35738222026797) (lf 1117024664621220008) (lf 10469851164)) (node (lf 1384611) (lf 14564270217) (lf 136905641238745) (lf 12214640694))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1642445c489097d 0xb043ee488d8a7e 0xadc399488f8572 0x10c2447c88f0e5a) (w 0xea42a348918892 0x7bc2a448938746 0xfe41da489583d2 0x226644785b0912f)) (q (w 0x1b9a44dc0890545 0x1c8c32946e78e46 0x6e444ec6930ca7 0x21942ae886c913f) (w 0x228e39186929143 0x1c5a452c0ef06e9 0x229e37585f90c6a 0x1a6a34ec6390d39))) (q (q (w 0x22a632c83a10c6e 0x1a5c455c7150e25 0x1c4c38a86fc915b 0x1c6a457c5b10dfb) (w 0x22c632d85fb0c72 0x19c2278c4f10769 0x194c38848b38e46 0x1c4c38a86d8916b)) (q (w 0x17ec45cc527116f 0x22f62ae85f69177 0x6f445fc6530dad 0x230e39187109183) (w 0x1c4e31987130bf5 0x1c42462c8ab1179 0x115c39f48c78dce 0x1b5433248c990f2)))) (q (q (q (w 0x232e1d681fd0d52 0xe82466c7150d2d 0x1baa467c5fb115a 0x228c33846eb8c6a) (w 0x230e46186848ce3 0x1442453c8a70a91 0x107c44b48d18912 0x234e39186fa912f)) (q (w 0x118622e84610769 0x196a46ac2e10649 0x1c3c37b465b8c72 0x7f42c8866111af) (w 0x164446b86a491b3 0x1b7c3214591875a 0x235e10a82a08c87 0xb0422b88af1179))) (q (q (w 0xb7c19248af8aba 0x237645986fa91b7 0x195a46fc2b70741 0xc92470c6750e02) (w 0x83419548e38216 0x239e09984c491cb 0x2262474c0690a29 0x99415148998aba)) (q (w 0x149c2fa85b091d7 0x1a4c36b86fb0742 0x7d4171801291db 0x23be0ea81c685c7) (w 0x72233dc71d0cf5 0xcdc18a48f18282 0xfc41fc84c491e7 0x23de47081ba91eb))))) (q (q (q (q (w 0x186a47cc2fd05c9 0x225a47dc28b051e 0x144c295852d0946 0x13cc30648fd8a2a) (w 0x24062f185d291ff 0x240e1cf889d0379 0x59a482c7bf0025 0x1b7c36e49078696)) (q (w 0x1aea485c69b1213 0x1b7c35e490d8e02 0x1a1a487c6770d7b 0x1ed400949118c66) (w 0x1f0e3e180128f6b 0x14b23d8c7b10025 0x13f427b83b508b6 0x102428a49138a56))) (q (q (w 0x139e27384f0922b 0xa94278c6350ce9 0x16943ee46758d32 0x116c1da49179046) (w 0x1a1639186849233 0x1a4a48dc8ad0bf5 0x247e18c891d8d0a 0xc64490c6370d15)) (q (w 0x225c28849238cb2 0x1c5436549258a5a 0x12d4494c655124f 0x24b639186c89257) (w 0x244432a492f8e22 0x16c431c87049263 0x1964490831a9267 0x1eb63d68012926b)))) (q (q (q (w 0x1ae231cc6390cf1 0x10d425a8937924e 0x1fec19b88609273 0x8b4195493b904a) (w 0x1fec2688808927b 0x24b436b493f8ffa 0x18de31b86589283 0x21b232cc8a30d91)) (q (w 0x1b263fe8827066e 0x19f2451c1910025 0x18ae33182d50c56 0xeb24a1c7bf0415) (w 0x18c433349458d42 0x103428a463183fa 0x251e05481c48ccf 0x6344a4c1250385))) (q (q (w 0x25362f1860a9297 0xdda3dfc7bf1145 0x1bc1b948a38332 0x242c1cf494f86ea) (w 0x254e0ca81c892a3 0xcaa4aac48b0985 0x7224abc1f103ea 0x7224acc1910152)) (q (w 0x17d42a5495b8162 0x257e2f185d092bb 0x1ada4b0c675073d 0x258e36b87238e46) (w 0x15c41da84690a51 0x2596305860d0bda 0x195a4b3c5e30c0d 0x1bac3664969921a)))))) (q (q (q (q (q (w 0x25b649581bc92d7 0x24e63cb89390f29 0x1df24b7c40d0a21 0x152a3bec8170702) (w 0x22a40de49718aba 0x12d421a884492e7 0x18cc31a86cb0d76 0x24e40de86550cae)) (q (w 0x1b2e3d480128c67 0x4a3d4c9570025 0xc0408447bb8f76 0xa9447081bc8603) (w 0x8d60f882349273 0x255e09382dd0649 0x1fc24bac6350dfd 0xd624bbc7e309a2))) (q (q (w 0xe821acc35b040e 0x23742d6435b856a 0x25e60e581c291bb 0xf24bdc24d0465) (w 0x12041da497d87a6 0x2606169837292ff 0x260e17e830506e9 0x19744c2c71d0c45)) (q (w 0x99c4c3c1fd000a 0x13842fd426784c6 0x262e25481089313 0x20b24c6c693073d) (w 0xe7a4c7c883066e 0x124c8c2a30ce2 0x17f2311c6250c46 0xe72312c3191186)))) (q (q (q (w 0xcdc3b5499386f6 0x7c41194995866a 0x1f6419b87dc8467 0x26660ca8512932f) (w 0x26224cdc33b0bf5 0x8542a649898676 0x267e05781c6933b 0xe844d0c91d11e5)) (q (w 0x269619b83a09347 0x1ada4d3c55d0bf9 0x234e2d886b791a6 0x186231ac6350d31) (w 0x9544be49a98bb2 0x18d437f42558496 0x187237fc3a10c6b 0x1e424d5c5d906f6))) (q (q (w 0x237415149ad866e 0x26be25385f091bb 0xe744d8c91d062d 0x26d62c789a89367) (w 0x26de3cc80890e75 0x144a4dcc5d90c39 0xc2c30c49bb832e 0xc2c2f849bd8c3e)) (q (w 0x12424dfc61f0c32 0x163c30f49c1894a 0xe724e2c37b1387 0xde2343c687119a) (w 0x1c7436148cd832a 0x271e2ad85468d87 0x1b2a4e4c4630a51 0xdd24e5c0af0162))))) (q (q (q (q (w 0xad43a149cd9326 0xa7415b89cf8fda 0x273e44789ce93a3 0xf624e9c33b1065) (w 0x131c26189d587e6 0x2766244851893af 0x131a374c7150dd1 0x10f24edc0370076)) (q (w 0xed24eec0330076 0xed24efc4a707fe 0x131a271c4e309d2 0x13ec1da49e187a6) (w 0x2796102835c93c7 0xb3a4f3c4d70bf5 0xd52167c2d1040a 0x96c2be42d185fa))) (q (q (w 0x17e24f4c6070c16 0x117c48c49eb8bb2 0x27b627882a29233 0x8d233cc9330cf1) (w 0x27be1928933849a 0x1d3c00949f18656 0x144c286a08e9f 0x168c29b46a1875a)) (q (w 0x7fe0ff8012930b 0xed24f9c46f0769 0xb7c19549f587f6 0xcb42ad860893ef) (w 0x14b444b852a93f3 0x27f616f837893f7 0x27fe29683f90a55 0x1862500c37b0c3d)))) (q (q (q (w 0x16d41da8a03894e 0x7540e24a0588d2 0x13c1da4a078132 0xf5e1f983d6809f) (w 0x149a4a8c9510a45 0x1b7c3814a0988ae 0x283624484c29417 0x144a473c4e711cd)) (q (w 0x74c4a54a0f890a 0x284e26985229423 0x2856303825b0c15 0x285e26383f30985) (w 0x286618b891d0741 0x1f643ee87f1132e 0x2876044872e9437 0x170c315c62b03f9))) (q (q (w 0x24a42594a1f85e2 0xa1c4654a218372 0x289614b85989447 0x289e30e86190842) (w 0x28a607a836d0335 0x175a515c1130371 0x1c42074a2d85be 0x6f2517c5130a22)) (q (w 0x17c2518c3171262 0xe72519c3030b96 0x76c23c491b9236 0xecc1d885290a56) (w 0x28de0ca8374946b 0x12d44a0c9410a4d 0x13f427b83b49473 0x278e27a89e29477))))))) (q (q (q (q (q (q (w 0x103a4f9c46913e5 0xc2c1b94a3d80e6 0x22fc2934a3f8606 0x22c22581bb117f) (w 0x138445c85fc9483 0x134c49548b98aba 0x71a521ca2b0226 0x282c36e4a4583a2)) (q (w 0x282e16f85d08dbb 0x157e2af84530b55 0x10c2523c1830389 0x1b3a524c52712c6) (w 0x12d4490c3171242 0x293649883169497 0x24a40de4a4f8372 0x22fc0dc4a518966))) (q (q (w 0x295622485aa94a7 0x484495c92b0371 0x29662f485ce94af 0x246a52dc24b0469) (w 0xd2c1944a5d865a 0xeb2530c22514bf 0x5cc0dc46ab8d56 0x1b3e36f86ce94c7)) (q (w 0x130a346c69f0d19 0x332532c4bf0072 0x273c50d4a67808a 0x1a3418d4a1b8fba) (w 0x29ae264860c94d3 0xf6653283d9097d 0x27a2536c4490b5d 0x13ac2944a6f89d6)))) (q (q (q (w 0xc9401b823494e3 0x4840dc4a738646 0x29de212852894eb 0x178435486d50e15) (w 0x15742a34a79875a 0x29f649384b294f7 0x181a352c6a50759 0x12943034a7f8ad2)) (q (w 0x2a0e2f186189503 0x1d42542c2510af9 0x1aa41d64a878226 0xa0614085908d53) (w 0xe722c8c8b70bed 0x195c0dd4a89932e 0x10d435dc6bb0e02 0x48418b4a8b8116))) (q (q (w 0x2a2654487dc951b 0x2a3e2fe88ad0739 0x2242548c323132d 0xf4425f4a93877a) (w 0x2a5e49784b0952b 0x6ea54cc3451235 0xedc21a4a9b8116 0x2a7e19a83a0953b)) (q (w 0x14da075c0eb0601 0x7d4174430183ee 0x14de0fb853885d3 0x9ba173c1f505cd) (w 0x7cc139426f83e6 0x9c60f9827084e7 0x9d2172c1f505c9 0x7d447c427583e6))))) (q (q (q (q (w 0x23e605589ca8a73 0x26124bdc1f112f5 0x14f42b2498583ee 0x17862a085e08acb) (w 0x101a1e2c3a30789 0x14f42b34407874a 0xb560f682d48acf 0x11fa10dc1e90435)) (q (w 0x7a410f447f874e 0x8760f4821c843f 0xf021e1c3a30785 0x7bc29a43c18746) (w 0x14d60988a6083df 0x99a4e5c541143d 0x18b4002426783d6 0x18be31780048c5b))) (q (q (w 0x12313c6270009 0x19740fe40058c52 0x197632f81fc8c53 0x7f232fc66103f9) (w 0x19940fe46618cc6 0xbee34182fa83fb 0xeb2331c6a30759 0x1c8432843ad8d4e)) (q (w 0x192638a86488ca3 0x190217dc71505f5 0x1b7c32546418e02 0x191634f86448c97) (w 0x1ab2326c69f0c99 0x1c7433446658e3a 0x1a0e38f87068cd3 0x1972313c71f0c4d)))) (q (q (q (w 0x1c7c331465d8e3e 0x1638780048cc7 0x1a9232fc70f0cbd 0x1be4330469f8e1e) (w 0xeb637c83ac8cc3 0x1ac231ec6d50c79 0x1b5431646a38daa 0x1a9636a86a88c5b)) (q (w 0x191a31fc6910c7d 0x1a4433746478d22 0x1a0634886808cdf 0x4a317c6910c5d) (w 0x80c00941f183e2 0x7de0fb80128407 0x4a0f3c1e70025 0x7d400941f383e6))) (q (q (w 0x806100801283eb 0x4a348c7b70025 0x1e2400946a78f8a 0x1ab63e380128d53) (w 0x4a358c7d30025 0x1dbc00946d58f9e 0x1be63eb80128dbf 0x4a380c7cb0025)) (q (w 0x2c10540138e56 0x3e007820a8017 0x7ba008c0110415 0x28ca0f7c53b0752) (w 0x7b44e5420b894a 0x1c3e2378a048e0f 0x1c5626a84cd0d49 0x17e238eca971179)))))) (q (q (q (q (q (w 0x121452c471f8732 0x8d2390c301076a 0x2c0fa402d805a 0x116c2d3472b801e) (w 0x158c465476f88d2 0x3cc4f845618ac2 0xa2c13845638012 0x1ede1bc878986ea)) (q (w 0xe7a3e2c00d01ee 0x18b433f47c78d3a 0x1f7454c87508cff 0xdb40d4819b03a6) (w 0x3d43f8861f06f6 0x178c2e785d90bae 0x107c29685290992 0x173c288840b0842))) (q (q (w 0x14523e5c3010a26 0x248425947cf8816 0x14240e9878b0242 0x14b429489970992) (w 0xb4c16f87d90ede 0x1f8c23d87210766 0x12ca3e9c7f10912 0x4843ebc5fb125e)) (q (w 0x1e2c19287d9132e 0x14240b281d302b6 0x1dbc29685290992 0xc043e985d10bb2) (w 0x12243f1847b0766 0x1f4e3f887210f96 0x1f4c490c6150fb5 0x74c28447d38fd6)))) (q (q (q (w 0x1dbe3b785289397 0x1a3418b83350fb9 0x1f6408a84b30da2 0x1744502c2d305be) (w 0x1d4430a87db0bc6 0x1f4c3b784c909fe 0x1f2c23d84890fc6 0x1c8639083010fd6)) (q (w 0x175a3b7c71503f9 0x10da3e5c5d1094a 0x10b451747d38d76 0x28ce2d087e0943f) (w 0xed42428721143e 0x1864512861c943f 0x29862f28a7e944b 0x16ba548c32d1521))) (q (q (w 0xc240834a9792ea 0x70c0d681b101ce 0xc260ed852c820f 0x1ac1384aa188d6) (w 0xe8445685fc9547 0x4400586ca915b 0x11ec2e94aa5801e 0x1aec2194aa785a6)) (q (w 0x2aa6045844d0d77 0xc8a555c0870375 0x135c53e45518aa2 0x4c40db87510caa) (w 0x22c11889f70216 0x6540cc878b0d96 0x8c436541b782e6 0x29f616f81990646))))) (q (q (q (q (w 0x265c045812112e5 0x6540db878b0fb2 0x1fac44789210fba 0x123c3f1872d0e42) (w 0x1fb43f0847b0912 0x11a422d85110a2a 0x1fc450f846b083e 0x10cc2c185ae836f)) (q (w 0x1a4c391808b089a 0x265a556c69912ea 0x1f8455683a111b6 0x273c30a87db0b42) (w 0x1e2c396859b0fda 0x74c0b2815b03ba 0xecc39087eb0a12 0x1f74294852d0fe2))) (q (q (w 0x1b2a390ca1f036e 0x246a46dc13b0286 0x186430f85d906f6 0x1d4428883450842) (w 0x1f7439084ed0912 0x1fc450f85290992 0x92c19141b7836e 0xb7c3c489fc8e43)) (q (w 0x122420f85108f13 0x44c5104aaf94e2 0x1e2c0ca89209563 0x1d440b987eb1562) (w 0x14a423d84c909fe 0x108421285110a2a 0x6dc55787e31506 0xf5426341b7943e)))) (q (q (q (w 0x298627a8a60943f 0x18723ebc1150fad 0xe4430e4aaf894a 0x2ad608584c49567) (w 0x16aa55bc1150965 0x1f5a55cc6190b1e 0x44c52847d78676 0x26ac2fd4a5189ae)) (q (w 0x2af63888abb873a 0x2afe368892d0d3a 0x1bc632e86f10ac9 0x71a560c4d70e25) (w 0x65428a4ac3813e 0x2b1e30887ea958b 0x130c53280ef0d95 0x2b26288851300e2))) (q (q (w 0x2ac432a85c10e25 0x2afc2594acb9456 0x2b3e08581c6959b 0x16e651785b91501) (w 0x144a540c5ed1449 0x5cc28a4ad182e6 0x1fba56ac40315a7 0x2b5e0db8ac7958e)) (q (w 0x144256cc5ed0c31 0x2b7623d8adb8806 0x2b7e1d086350b61 0xdd22b1c0f90ac5) (w 0x131a570c17305a6 0x841e24ae3806a 0x2b9e09784c295cb 0x2ba61ce869d0d7d)))))))) (q (q (q (q (q (q (q (w 0x10c2501ca03137d 0x1782572c43315ca 0x173a17ac5fd05ea 0x17da575c5e90906) (w 0x17ac2e842f585ea 0x105c209843095db 0x16c00e862e8827 0x11fa00ec4350862)) (q (w 0x2bbe25884b501be 0x37c23f801d0d8d 0x103a06fc4b1096a 0x1b4c28f4af18842) (w 0x4cc263451f8d3e 0x16c203469f87aa 0x287a02dc4350862 0x106c14046d38286))) (q (q (w 0xa062ae85ab0b62 0x1bd250fc4891591 0x242c2914ac98c62 0x1543114af3873a) (w 0x2bde484852695eb 0x7602d801d0d69 0x1e2a02dc0eb02d9 0x17042594af994ea)) (q (w 0x1f6411889f695f7 0x8a4548891a95fb 0xe3c5148aa50fba 0x187c2ec85eb06f6) (w 0x65c21086cb0c32 0x28bc0cc818b032a 0x1f6c21685130a22 0x9c2548c7eb0c2a)))) (q (q (q (w 0x2b1a57fc379071e 0x2a463f889771522 0x186430f85cb15fd 0x2bfe207850f0842) (w 0x2884085812115f9 0x14540b981950f16 0x18543ed86cb15fe 0x2bf6247847b0fd6)) (q (w 0x7442cd82d31435 0x7141bc810b0292 0x265c55f4a1b8392 0x4842598b018fba) (w 0x27f43ec8a1b0f16 0x66428a807300da 0x1f8c3f88afd000e 0x1fac30a87db12ee))) (q (q (w 0x2a44216848f08f6 0x172c1ba4a1b958e 0x18543f54a918c3a 0x28b2581c7db15fb) (w 0x295c3ec4b058602 0x5cc0ca878b160a 0x2c0c3f483bd0a26 0x1f8c4bb8ac71436)) (q (w 0x2c1e0c583749607 0xddc544c37b1511 0x145457f807313fa 0x2bfe368869d085a) (w 0x146c22280910d41 0x148c29381bb0826 0x1e2c00a8a630232 0x62c0ca86cb0ee2))))) (q (q (q (q (w 0x1f6c57f81730332 0x1f7c3f387eb0c2a 0x1b4432d848f0f4e 0x249c36c86cd121a) (w 0x1fa41de847b0962 0x25dc5818ac70fe2 0x1312209c7e31436 0xbfc17346a187aa)) (q (w 0x1e9e1bc83770ee3 0x187a3f3c3cd0989 0xc042eb8a1b86da 0x143409984c707aa) (w 0x28bc1d783b30842 0x2bf43ed81970d96 0x287c289851100e2 0x14842168ac70912))) (q (q (w 0xb6c2e844138826 0x3dc2484a638bd6 0x27cc2964afd8a2a 0x2c0e1de84b095ff) (w 0x1f12584c47b0961 0x2c2e24887c581f2 0x11be294846f15ad 0x2b5a586c4030a29)) (q (w 0x2c3e20987e513fe 0x2c462098ad70fc9 0xdd43c581731535 0x1d442f8830303a6) (w 0xe841bd83450c3a 0x1c1434e865b073e 0x1fc43ee888f0b5e 0x1f6c39684130fca)))) (q (q (q (w 0x103c28a4b138c26 0x124400680f7162b 0xebc2168b17945e 0x1fba58ccb110762) (w 0x2c3c4df858f1626 0x11bc3f6843f0762 0x2c64274852908e2 0x2c4620987e51622)) (q (w 0x132427e8a870965 0x2c4e16f8322950f 0x5bc0b880e70211 0x2c661c78aa481cf) (w 0x28124d5c9ab0739 0x28f41bc4a0588f6 0x2c6e0ca8a3d8a2a 0x1e2c55881731479))) (q (q (w 0x28bc23d8a051636 0x1d443f586150fb6 0x132427484fd0fc6 0x6dc1d7842d08de) (w 0x11be20987e51622 0x2c6c3a884d71409 0x6dc1d78a2f03a6 0xdd453e85a6940b)) (q (w 0xcb44cb837b05be 0x1e2c55683a1073e 0x1f6c3ee888f140a 0x1fac5178615091e) (w 0x10b429484710e5a 0x2c440db83af0fe2 0x1fb458784130fca 0x287c3f14a0588de)))))) (q (q (q (q (q (w 0x16ba502cb11140a 0x22ac4ba85fb136a 0xd141d086970d32 0x1cb43ee888f089a) (w 0x27f458049b583aa 0x5cc28a840f00e6 0x28bc23d8a871562 0x13a43f184c9075e)) (q (w 0x1f6c0db84fd0ea2 0x26d43c587eb0c2a 0x281426484fd0ea2 0x1fc4216846f0fda) (w 0x104c3f28b11036e 0x18c43864413961e 0x26d6048898688df 0xba2502c5930c31))) (q (q (w 0x28f6195832905fa 0x72426280871539 0x13bc27283b494fb 0x1a860a186a089cb) (w 0x2a7628084f90769 0x11ec556cad114e9 0x2bf657e85109603 0x144a587c3051549)) (q (w 0x17fc55c4b11830e 0xe3c30f4ab98ab6 0x17bc1c5861c9637 0x2c7e04280cc963b) (w 0xdcc1bb80f505cd 0x2c8e16e832a9643 0x15b4592c34d0c19 0x2ca6026816e964f)))) (q (q (q (w 0x29c256bc3b115ad 0x4543ec4b2b883e 0x2cb61a683530ea2 0xe4e1c983951549) (w 0x149a597c48f0bad 0xa5c30e4b319216 0x2cd62b483009667 0x144259bc1110371)) (q (w 0x12242728b398842 0x2bde57b87029677 0x15a43f684491572 0xb7c1ba4ab98992) (w 0x2cee59d8a82967b 0xe3c59fc19506ed 0x484552878b11f6 0xb7c3ec8317165a))) (q (q (w 0xcb42f182d305fa 0xc5c55384b291f7 0xe743498685125a 0x1f74596834d0fb2) (w 0x18241968305154a 0x18741bd82971572 0x178c26487e51506 0x104c5638b3b0fc6)) (q (w 0x164c44887ec954b 0x151c1da85891506 0x23ec304855b07fa 0x243437586150fb6) (w 0x12c436886cd0d1a 0x173c2e8847b0946 0x2a943f48301077a 0x178c3f58b3b0fc6))))) (q (q (q (q (w 0x1f942098ac70992 0x2a962ca861a91f7 0x2a0a553c3051631 0x121455cc3b50b26) (w 0x187414b8b0e9633 0x178c50a860b1506 0x23ee2098ac711f6 0x178c30383fb0a51)) (q (w 0x2b1c47d81b709f6 0x7340e244138826 0x102457e40a7814e 0xec42f689e8839b) (w 0x27a625283b491f7 0x2c3e051809d0d95 0xed255bc4d3156d 0xecc0e64b2d9502))) (q (q (w 0x2b6656c83b4839b 0xf6c01c802f02d9 0x12c401283c29683 0x82c31040258966) (w 0x22de45b85229687 0x2d1615d82bf0c61 0x5cc0dd4b478742 0x2d2e09081bc9693)) (q (w 0x254a5a6c4890b9d 0x103446848f991f2 0x236e20987e111b6 0x17642e882df132d) (w 0x185445e85fd0fb6 0x265e2ae86d91156 0x2d3e246813b0985 0x130a5a8c5e50b9d)))) (q (q (q (w 0xecc281448d891a 0xdb42894b53875e 0x121430e85d516ab 0x1a9438545d58bd2) (w 0x2d6657b85aa96af 0x2c425adc4d10a4d 0x16442934b11891e 0xecc2c989be8b23)) (q (w 0x2d7e1a9860c96bb 0x22d44c44b618ada 0x236c3c587d90372 0x1b2c263813f0216) (w 0x14342ec80f5078e 0xc0457585cf0bae 0x5cc27387510b42 0x25bc28987f10812))) (q (q (w 0x287c2448b3b0a22 0x104c3f08ac70fca 0x236e2098a328d97 0x115c50486dd0b61) (w 0x2a9c14b83968dbb 0x1d4430e839306a2 0x178c5418a150c16 0x1f8c264897709a6)) (q (w 0x24541b689208727 0x18742e882970b32 0x1fac20987e10c32 0x65457c87d89243) (w 0x25de2898a2d02e6 0x143c1ba87891511 0x2c3c1db843d081a 0x11ec24785cb0e3a))))))) (q (q (q (q (q (q (w 0x1cb434e865b12ee 0x149c504871b087e 0x18544cb88bd0fb6 0x24842ec85e30fe2) (w 0x1fac180859d0fda 0x1f8c46d87e90726 0x104c3f08ac70d96 0x4dc0e143938fca)) (q (w 0x1e2c08588f88d97 0x11ec2478a870966 0x1f6c32d892d12ee 0x22f430a871b0e22) (w 0xc043f689210bb2 0x1f8c2d0859d0fd2 0x6dc27d84e90fe2 0x14a426487eb158e))) (q (q (w 0x1f841c98ad71232 0x17bc30541b78826 0x104e0888a308727 0x278a274c0f90921) (w 0x108c041471d88b6 0xdc07981f08107 0x1e2e09f81c88e5b 0x7ba3edc3d30989)) (q (w 0xdda2dfc5bf0b02 0xd1440447e184da 0x1a4c39184348fcb 0x13841a28af28fd3) (w 0x1fb633882a28fd7 0x1fc60bd817d0c5d 0x236e1be833d0739 0x23e615882b303f9)))) (q (q (q (w 0xdda490c1950a31 0x28ec0ef49778316 0x129c25185ce932f 0x28ce1c88376943f) (w 0x1442543c2ff0c39 0x25b2544c51501ee 0x11bc2f0496d8226 0x258e4b1843288df)) (q (w 0x141e28383b10a15 0x6ba17acb5705e9 0x22b20c2c391030a 0x152a285c2b70aba) (w 0x1574456c5fd118e 0x28c04e87ac918f 0x1eb41718b2e954f 0xb6c2f385d0958f))) (q (q (w 0xddc07a837295af 0xbc438585e095e7 0x2c3e18182e695f3 0x2d5e078803103e9) (w 0x145233cc6790549 0xc7c1bc4b6380e6 0x247e48f83a096cb 0xb925b3c0f103e9)) (q (w 0x2da62eb85cf0606 0x175a5b5c48b13ad 0xc0c2eb4b6d8912 0x261a5b7c4890b9e) (w 0xb942eb4b7184f2 0x1e9a5b9c48916de 0xcd448f4b7584da 0x2dde1c0839e923f))))) (q (q (q (q (w 0xf4c4f084a30989 0x1d7409c874e96f3 0x2df61e583b496f7 0x81c12682e90649) (w 0x261a5bfca3d046a 0x1cc210bc2170422 0xadc54f4b818572 0x19c633882a0953f)) (q (w 0x2e0e1fe83f50989 0x2e1634986850629 0x182c50a830506a9 0x130c01a89d4970f) (w 0xdec4c849d5898e 0x63c07981c89713 0x2e360c185149717 0x2e3e09e81371209))) (q (q (w 0x2e46003800d0291 0x2d9a5c9c5d91179 0x2e561948323027a 0x21925cbc3010ba1) (w 0x283c1da4b99842a 0x2abe55785129737 0x187a5cec20d0541 0x178c5054b9f8b2e)) (q (w 0x1ce455887249417 0x11345454ba18e4e 0x203c398878f1517 0x237615b88dc9747) (w 0x2e9604680970e4d 0x2e943ca80890e6d 0x2e9e1de8434974b 0x2d625d4c44d0b61)))) (q (q (q (w 0x2e643fe4b598892 0x11244b185269733 0x25b61de896c92c7 0x1d725d5c1210965) (w 0x25ca5d6c825153e 0x4845184baf8222 0x1e445748a929763 0x1e5c3d0879d0f2a)) (q (w 0x2ba622484329527 0x2ece41180970f21 0x1b9c25885c50a8d 0x1ac22e2c3bd125a) (w 0x1ec25dac00f0016 0x71a5dbc00f0016 0x25225dcc12b015a 0x16945174949831e))) (q (q (w 0x2ede0088bb69777 0x44005800f0d51 0x3c00887b4977b 0x4c41954bbf8016) (w 0x6340e44bc18456 0x5940e34125824a 0x22dc2fd4ae795ce 0x267c0588234916f)) (q (w 0x6443da40b1838e 0xef44124bc3831a 0xc141b94bc59056 0x2f260e88ac2978f) (w 0x9c25e5c38f1641 0x187c14785990b3e 0x2ccc30c4bcd8766 0x2f3e29b85589667)))))) (q (q (q (q (q (w 0xab217ec2fd178d 0x213a5e3c253049a 0x71a5e8c44b08ae 0x4b45734bd383a6) (w 0x2b4174848915cf 0xba61a380091782 0x22e25e0c9850ba1 0xb0c3954bd588ae)) (q (w 0x2b40e44bd78e82 0x144a5edc13f17b3 0x6545ed81f30916 0x8ac1954bdd84da) (w 0x2f86225852697bf 0x1ea25f1c42109c5 0x2f960a08099013e 0x6440e2806b06ed))) (q (q (w 0x2fa62cd830097cf 0xdd25f5c2e706f1 0x186a5abc1c516ae 0xef43fc4bed8bc6) (w 0x2d5e5f38b5697df 0x1240b7898b02cd 0xe2c1b9498b8256 0x130c532814497e3)) (q (w 0x88c05082ac828b 0x11c41da4bf3858a 0x6c020446b88d6 0x18f40fe401b87da) (w 0x2fc060827b0036 0xfb6224852484f7 0xadc5fac55d0b59 0xb241658bbc97ef)))) (q (q (q (w 0x25de1c8897697f3 0x1e7a5fdc5950c3d 0xe3c5fec78f0c2a 0x66a5ffc5950c3e) (w 0xe2c30d4c0180e2 0x18443d14c038bde 0x2854602c79f0bc6 0x3026308879e980f)) (q (w 0x28ba605c9f30a51 0x2adc23d8c0d8b3a 0x1e5c1ce8693125a 0x13943c8874b0f1a) (w 0xcb41a9834d06f6 0x1864304861d0b26 0x30243d14c0f8ae6 0x30166028c0e9813))) (q (q (w 0x2fe41c881df0a59 0x11a42c985bb0c3e 0x30143cc89e309fe 0x2c745de8c070ae6) (w 0x3016182861c97f3 0xed25fccbf917f9 0x62c289447388e6 0x96c1fe857e980f)) (q (w 0xb64576457f8c0a 0x1f5e26b87d68c0b 0x303e40f84d70ea9 0x304640484d70ea5) (w 0x304e26884d70ebd 0x304c3b584d310d9 0x2154270875c982b 0x3066270874a982f))))) (q (q (q (q (w 0x306e1d883b308f1 0x30760c7819303e1 0x307e60a8c1710c1 0x30863ad84d31089) (w 0x308e25f83f507b1 0x309643384d30ec9 0x309e3b484d310d5 0x20ca614c3010bad)) (q (w 0x6343d44c2b89a2 0x30b60a088f10322 0xdd41bb826d16cd 0x270e4e185ae985f) (w 0x30c640284490ff1 0x14ba619c0670109 0x25c3fc4c3589c6 0x30e62248526986f))) (q (q (w 0x141261dc1830361 0x20a61ec3af0766 0x5045c7408380ce 0x304e6098c16971f) (w 0x1caa00dc23d0035 0x170c57c423d8022 0x2be60958bc88e57 0x262a5e4c14317bd)) (q (w 0x7a410b498b840e 0x158629e8560842f 0x2ce05980070169 0x262a05ac00d16e9) (w 0xa3c2cc498b8012 0x112c046843496eb 0xc45714bdf877a 0x1c004819a95c7)))) (q (q (q (w 0x30fe3e78b9a982f 0x159a620c12d0385 0x15542e84ac99592 0x2e5411581f09887) (w 0x1cec2268846988b 0x23be05288ee988f 0x312643d855d1111 0x312e43b855d1105)) (q (w 0x146629b85cd0a31 0x2122e6c4a50985 0x4d419244298852 0x313e1478372989b) (w 0xa6a628c55b0ab1 0x440fb40818102 0x8f214dc00b001e 0x19843474c5385ae))) (q (q (w 0x315660887fa8d1f 0x299262bc55d0bf1 0x5d43174c598912 0x62c28a4c5b82ee) (w 0x317e16f837298bb 0xb7c58980370649 0x894629832498c3 0x5341ae4c63806e)) (q (w 0x319e18385d098cb 0x5b2634c20b0c39 0xef425b4c6b8262 0xcc018832898db) (w 0x31c623d851298df 0xc94194822718a5 0x31d621f843498e7 0x37a63bc3bd0f29))))))))) (q (q (q (q (q (q (q (q (w 0x45431240df877a 0xa6a312c33b09ae 0xdd263cc349069a 0x1cc4ec4c7b8716) (w 0x4fc5bd4c7d80de 0x2c3804b7b895a 0x7ca63fc011001e 0x1eea640c0110016)) (q (w 0x320e008800f0016 0x321642582150ff1 0x290a643c5e30c11 0x9d40404c89877a) (w 0x184c30888188103 0x484088875c84eb 0x1d4c08987fa9917 0x445da4c8b9916))) (q (q (w 0x323610a8938976b 0x243e151890f0865 0x323e404821510f9 0x222a648c4890a25) (w 0x10da1fac3f507fa 0x32561de8c93812e 0x24d264bc1210631 0x1bfc5d44c998242)) (q (w 0x326e01881c28dff 0x1a4c64ec2b7073d 0x328619a839c993f 0x24e2651cc630651) (w 0x2244b94ca5812e 0x1a043864ca7856a 0x2744447882e8d03 0xd441a98c82911f)))) (q (q (q (w 0x32a616f85d293a3 0x26c619a89b1153d 0x9c254fc0f10985 0x8244f24cab930a) (w 0xa6414a80ce93cb 0x32be0448796995b 0x1c325abcb570385 0x4c41944cb1968a)) (q (w 0xa8c00f821e9967 0x184442f4cb58542 0xce41988630996f 0x32ee08589f69973) (w 0x32d631486691969 0x26ea65ec10b0371 0x2940e24cbf891e 0x1e5c04b81ba9983))) (q (q (w 0x15a62b486089987 0x14aa662c4ff0c15 0x2ea2663caa11476 0x4743114ba98582) (w 0x270e4ba89c29993 0x178c30e4ccb8d32 0x204430a885a999b 0x321c59a895e999f)) (q (w 0x334632981ba966b 0x183a669c9190a51 0xc02307c3530ae6 0x11ac2984cd58ada) (w 0x11aa298c4ff0bda 0x335e295852d09ee 0x22e266cc5a51089 0x196c54d4cdb8892))))) (q (q (q (q (w 0x332608b8cc899bb 0x18b2384c7090bc1 0xc2266fc093011e 0x322c3cb430988ea) (w 0x338e264852899c3 0x11ca470c8e10545 0xb244a1447388da 0x49c4824ce58596)) (q (w 0x17f424d85e099cf 0x163c541449b8bf2 0x15ac280860c99d3 0xc141914ceb869e) (w 0x337c47c4ced85fe 0x2cbe1708b2e99df 0x2fd2678c9c10c31 0x1ce238fc55d0e3e))) (q (q (w 0x77466b4cf383aa 0xad404682a299af 0x33de19b839c99eb 0xb5267cc3370ee5) (w 0xad44d2467f8cfe 0x1b841bd87c6934b 0x149a67dc52706ee 0x24c464b48c19182)) (q (w 0x2b86570831699fb 0x16002864f02fd 0x6641bc417f81c2 0x32a623d8ca88c9f) (w 0x7c267fc43f0199 0x18444414d018332 0x341604489389a07 0x12da683c89d0375)))) (q (q (q (w 0x19fa684c3a3074e 0xe8233fc1ed01c2 0x145a685c333057a 0x1b5c201892d1612) (w 0x29d228bc5271492 0x5fa526c121149a 0x1a3c1c3417f80b2 0x1a3e0448902870f)) (q (w 0x2672584c32f11f1 0x1340b64d0d877a 0x344619786289a1f 0xee426784451471) (w 0x31ae0218c6a8773 0x148a689c2b50d1d 0x11243a14d1589a2 0x26ca5e8cbd10e6e))) (q (q (w 0xed268bc335022a 0x30dc3c64d1980fa 0x26543f28752986f 0x26544e987568fcb) (w 0x322c08a874a93a7 0x25c0de4d1b895a 0x320268fc1131a3b 0xd443054c81801e)) (q (w 0x24c62d43518bde 0x1341a9816c9a43 0x26e64dc85fa9a47 0x349e34b8d259156) (w 0xd0c19f838503f9 0x34a615b88df073e 0xb2616482cb0479 0x313a695c2f10cfd)))))) (q (q (q (q (q (w 0x24a45a54c4f871e 0x18444284d2d9756 0x253c1384d2f909a 0x1844442494f86e6) (w 0x2ed2699c87f1a63 0x18444164d358c22 0x219a69cc8311a6f 0x264269dc86b0c22)) (q (w 0x2fea69ec2b5011a 0xcdc3974d3f871e 0x242c4d24d418e8e 0x2a5e54b86569a87) (w 0x48415b8a011205 0x1cc5784d45812e 0x29b615b8a6c95e3 0xc8a6a3c2df1a65))) (q (q (w 0xb7c69c4d4983e2 0x353616f8d3a9a97 0x353e411808d0e65 0x354635886110e01) (w 0x21da681cd031111 0xef46a9c87b0c22 0x3a425581089aab 0x355e25580ea81d3)) (q (w 0x242e1f6890b11bd 0x1aaa6acc279070d 0xe726adc51d0a36 0x184442d4d5d8706) (w 0x356a6b0c85f1abf 0xd8c4f64d638c5e 0x185440149ed8cae 0x359e30a884c9acb)))) (q (q (q (w 0x20b25ffcbff17f1 0x219a6b4c80b0c2a 0x35b64098d6b8c2a 0x2644349836919a1) (w 0x1cf44654cd1873e 0xd940dd47298e52 0x18543a0473d93da 0x35be30a877e93db)) (q (w 0x17da6b8c6151105 0xca26b9c5410a7a 0xa941d0820d065a 0x188c12286289aeb) (w 0xdcc6278c809aef 0x247648e8c969af3 0x2a7422e807d0195 0x35ee48e83a088bb))) (q (q (w 0x31ea03dc07b0361 0x126bec00f18a6 0x4040c24d7f80ba 0x1d143088740830b) (w 0x1ac430987b09b03 0x35260fa8d489b07 0x33426c2c24f0651 0xf1239ec0970e7a)) (q (w 0xd2c59443c587c2 0x2c26584839c9653 0x33461d183a50fa5 0x10ca6c3c0790195) (w 0x2c741734d898b1a 0x313e627861e9b17 0x3636180823103ed 0x37e391892d01bd))))) (q (q (q (q (w 0x363e19b84d10bf9 0x1e121c4c3891285 0xcdc4294cf999f2 0x15b43044d918ff2) (w 0x4436a4d9386a6 0x232a007c00f0016 0x463e68871107e 0x5ba016c24f0059)) (q (w 0xe3c62748cb9b0a 0x185463f4c4f85be 0x22026cacbb71b0b 0x9d613a881d0c2a) (w 0x207643b8bdf0e81 0x185440b8bdf0e61 0x359c407481d903a 0x359e6b8881e97bf))) (q (q (w 0x18e43918d890545 0x187a6b8c6e10dae 0xc2c2e84d799af2 0x1fca6ccc2ff1b2f) (w 0x99443f4d659aca 0x16c6264d9b9036 0x25c3c7405b826a 0x2e0440d4c4d901e)) (q (w 0x36762f5861c9703 0x21e26cfc449117d 0x13844294da1877a 0x138440f4da38eb6) (w 0xe4e1a483929b4b 0x1d526d3c55d1055 0x8f44af4da59b4a 0x287c2bb85049b53)))) (q (q (q (w 0x206a282cc87129a 0x27da6d5c87f0c2a 0x25c4b64dad8062 0x205c30a887692db) (w 0xdd455784e89b5f 0x275a274c18b180e 0x36c619484c70076 0x97a2abc557098d)) (q (w 0xecc2864db38ae6 0x36de2aa83009b6b 0x36e609d814303ed 0x36ee428844b0e89) (w 0x2dfa6dec09712c5 0x2dfe2b18a3d0076 0x6ba6dfc4210a29 0x11244604dc186f6))) (q (q (w 0x15fe2bf85589183 0x14326e1c3d10989 0x371626184c707e6 0x17c26e3c55d1095) (w 0x1b5a2e6c9af0b9a 0x171622485270b8a 0x372601c84bb07ad 0xa8a6e5c2b90db9)) (q (w 0x10346a448f791ee 0x3096612885a9b9b 0x373e04c81930389 0x2e566a482311729) (w 0x3242561c13d1585 0x63c3654dd18326 0x1d1c04688528d97 0x375605581c89ba7))))))) (q (q (q (q (q (q (w 0x3a2214c2990851 0xa7444740e9861a 0x223e0978b7a861b 0x22925bdc30f1a35) (w 0x14f456440f181e2 0x2b260eb8cc6914b 0xbd2274c39109d1 0x7ac13d42f59ae6)) (q (w 0x331e2f48a2484f7 0x145268dc44b0865 0xecc58a4dd780da 0x32026ecc5130922) (w 0x157436e4ddb851e 0x207c39886dd8572 0x14526eec81b102e 0xa241384dcd9b9a))) (q (q (w 0x31de63b879c8513 0x1d526efc5d91549 0x1d026f0c7650c2a 0x9961328d9b0572) (w 0x2bf26cdcc0f1021 0x2bfa6f1c52d112e 0x20da27bc52b09ee 0x135c3b24d099a12)) (q (w 0x1bf445e4de590b6 0xb740fa46fd97ea 0x204426888129bcf 0x216426b87629023) (w 0x37ae1b685149bd3 0x29ca55ac3b71569 0x184c5da47218e42 0x13444344ded976e)))) (q (q (q (w 0x28e26f7c88710ba 0x203c6f8c3bd0892 0x37c44334df39026 0x37c66f98615109a) (w 0x37926f9c811103d 0x366e6cd8d670c2a 0x142a4aac13b12a9 0x1b543a78df5868a)) (q (w 0x8d26fbc6ad0f6a 0x369c2fe424f849e 0x1b6434e88ab11be 0x27da6d3c5270dc2) (w 0x27c24f7c2df13de 0x2c8a4f8c2dd0276 0x24ce09389571266 0x29126fcc1350f51))) (q (q (w 0x62428a4dfb814a 0x37fe5b183789bfb 0x38061bb838f1af9 0xb7c327c26d0c9d) (w 0x37fe16f8dfe9c07 0x4dc3da8e059a72 0x31f41bc4bc39786 0x66469b883105be)) (q (w 0x1eda69bc7b5028e 0x34703c2dd01de 0x34e25e1cbc31a6e 0x2f0e5e18d3793de) (w 0x382616e81970f6d 0x6647024e0b801a 0x34de69b81270f6a 0x35f2687c34b1a1d))))) (q (q (q (q (w 0x2f0a6bece0104d6 0xd143924bc39a6e 0x34de2ae850b1b96 0x1d8c46483451b4d) (w 0x199c3ad48c99a6e 0x1d743b485c51a6f 0x17162ae850b068a 0x380628a840d1095)) (q (w 0x1d8c1a28da70892 0x17160a08dff0b8a 0x17140e480991191 0x6f22e2cbc3036e) (w 0x112404b88ed0ca6 0x1d2c69b88c9856e 0x34de085850b068a 0x369e3ce88c91c01))) (q (q (w 0x38060858d379a6e 0x1d92702c58f0c41 0xd14706c7690c22 0x38044f78d530a16) (w 0x17165e181b70b8a 0x17146fb82dd0f6d 0x65c6fb45c5836e 0x17160db85c50332)) (q (w 0x1d2c46486671b45 0x148460f81411bef 0x2632700c10b09c2 0x664700498d86f6) (w 0x1ac51981e49c03 0x28ce0e481c30132 0x383e1e389150769 0x25c21a872311d9)))) (q (q (q (w 0x12047078da30892 0x138415b8a330e96 0x307c26283b70986 0x38040cc84c90a42) (w 0x138460f89f10e9e 0x2f0c0db85210b8a 0x1ac5e88cfa8b8b 0x9845c449f18156)) (q (w 0x4a5c4c37906ea 0x2e2416e86ad0dba 0x7240e8808713e2 0x6dc15b812d1882) (w 0x11241de8a488dbb 0x100c2068d611a5e 0x4d46ff89f18a2a 0x6dc0858da70b8a))) (q (q (w 0x1b765e185c50dba 0x145402d840b09cd 0x25dc3338db10902 0x27c4194824f16c6) (w 0x27bc0db850b065a 0x354c5e185c50dba 0x7ca02dc6dd13de 0x1b761bb837505ba)) (q (w 0x142c19689331a91 0x24cc3e286ac9267 0x6dc5e1805b0a26 0x24ce0cc805b8b8a) (w 0x34a4291849d0d49 0x22ac34986d7117a 0x1954329844f08a6 0x1ea24f8c1b914a6)))))) (q (q (q (q (q (w 0x1aa436f89f10216 0x1ab435381e70d22 0x24cc0cb81950316 0x6dc5e1805b02e6) (w 0x2324206884480b7 0x4d409687970a2a 0x2ac2d341e78216 0x343c0f146918392)) (q (w 0x35f4353c34b1196 0x3584261848101d6 0x1a445b1837912ee 0x6dc29081e713de) (w 0x134426485c51786 0x4d467341e780b6 0xc844598b9c8d23 0x32041cf834b0d26))) (q (q (w 0x31ec1bd838f04c2 0x1ea416e86dd06f2 0x2f0c15b81e70d22 0x16c26885c5036e) (w 0x1a440cb87a883cf 0x16c26881e70332 0x37fc699405b8b8a 0x158c28941e780b6)) (q (w 0x19c6338839e8b8b 0x16c0f385c50da9 0x17160cb86d483cf 0x16c0f386df8332) (w 0x79e309887a80b7 0x142c464c3451bc1 0x50460f8d691b5e 0x232e02d81b70a42)))) (q (q (q (w 0x199c4118bb31181 0x42c3ab879109c2 0x42c2708df69183 0x6dc46588c11a6e) (w 0x14846f848c18216 0x14542068daf09a2 0x42c4608135199e 0x375c0e448c180b6)) (q (w 0x24ce57b85b09197 0x2bde224866717bd 0x2e762ae82b71266 0x130c262848916fd) (w 0x13242688ccf16ff 0x212a5cec1b7173a 0x1454201840d1b7a 0x130c24481e69787))) (q (q (w 0x2f0c26484d1199e 0x35a45ce88170f3a 0x16c0db88c11196 0x230602d8d6883cf) (w 0x7fc10082031b09 0x49e0938b9d8f62 0x2f0e0fa81f1064d 0x49c5e188d504e9)) (q (w 0x142c19683451bc2 0x32446f64127836e 0x25540ff82010406 0x49c26484d1199e) (w 0x21ec2478512824f 0x49c40b86ad0c26 0x49e46081e700b6 0x132426884c3199d))))) (q (q (q (q (w 0x1d2c4f8874883cf 0xd143b0874d0eb2 0x11ec28846ad8a16 0x333c5fe8a211183) (w 0x1ab608586ad026a 0x33246ac9ed1bb9 0x23541948a5b049e 0x24cc196843f0d5a)) (q (w 0x5cc2ae850b1b96 0x64c0328071056e 0x16c6b480690312 0x16c6d78127036e) (w 0x2dfc09a8de080cb 0x132426884e1199e 0x2e72032c05b00ca 0x63c5e1424f81de))) (q (q (w 0x3dc61482748d5b 0x2f0a0cdc19b01ea 0x93c356819b030e 0x6dc6d7850b065a) (w 0x63c5c787a88337 0x3bc348874e849f 0x3dc2448d828d23 0x1384667869103ce)) (q (w 0x35a4032819b09a2 0x36aa032c05b024e 0xc9202dc06500b6 0x34d45eb4065865a) (w 0x79415680b9058a 0xe441c5838f063e 0x9b46ff8c2f06f2 0x37c46d740b9801a)))) (q (q (q (w 0x2e46678515081a 0x714085812d183e 0x148405481c911e2 0x352c1bc40a980b6) (w 0x375c15640b984da 0xddc1bd839f055e 0x16644df412784da 0x144c20584810337)) (q (w 0x149c2688d610a2a 0x1124093869b1212 0x35f411085a51a5e 0xde41c782df0172) (w 0x126a05cc26d06ee 0xe741d082f91962 0xca42de832d0bf2 0x29ec106853b147a))) (q (q (w 0x49e2ae889512e2 0x148428a840d1be1 0x15242df8bf48a77 0x19ac372821b0576) (w 0x18bc1a1833f0c52 0x22f42fe86230c4e 0x22ac44988951ae6 0x1b6c36c86e712ea)) (q (w 0x149a2dfc55d0dae 0x4642df469195ee 0x1a4402a853b023e 0x1ab624482748a77) (w 0x4d409383b7098e 0xd1429d8ccf1bc2 0xa74187855d0bfa 0x1b9c370869d001a)))))))) (q (q (q (q (q (q (q (w 0x1a4436c88ab0dae 0x49e6b48bfd1b5e 0x378409a86ad03cd 0x49c26884e1199e) (w 0x2a602d80a90172 0x35a205cc4830ba5 0x16946f841278332 0x149c2248bde8a77)) (q (w 0x47c08c85bf0d23 0x14842d2853b17fa 0x14ee1878ccf053a 0x66403888d104e9) (w 0x134429d45bf8152 0x49c0c985bf199e 0x16c054819900aa 0x2a605481991b5e))) (q (q (w 0x1d3a093c13b1645 0x7cc1bc453b9bf2 0x80c63245bf83ea 0x14ee29d8d4903fe) (w 0x3202356c5bf1739 0x3cc59188938442 0x3cc4dd4895945a 0xc841968a8e91ab)) (q (w 0x34e426882dd11aa 0x22546b08c810442 0x31ec180837b071e 0x235616e86dd06f2) (w 0x27c61808b2f04e9 0x224a46ac55d11aa 0x2c8c1bc8c7b071e 0x27c409d82dd0dba)))) (q (q (q (w 0x184444a887a9127 0x31ec1808877071e 0x36bc16e86dd06f2 0x16c356889311aa) (w 0x32ec51046ad8152 0x7dc516847b03e2 0x6543548d511127 0x2e740b9890509a2)) (q (w 0x14cc45348d58a76 0x175c2ec820d065a 0x9d42e9832b064a 0x176452e48a78aba) (w 0x21ec3be85d3064a 0x20ac40b8613030e 0x3dc0cb81e7114e 0x1ab446a80f501de))) (q (q (w 0x351c1bc40a98152 0x34c20c3cdab04da 0xde4180887f112a 0x1b7416e838b071e) (w 0x16c0c38dab0daa 0x1b7c6d5405b8152 0x340a02dc0a900b6 0xde2054cd671bfe)) (q (w 0xe2c44a418784e2 0xc0444186111112 0xb741bc828b030e 0x16c05486f90dba) (w 0x1be2054c05b1ace 0x2a402d81970332 0x310202dc05b1ace 0x13406640a98396))))) (q (q (q (q (w 0xb842b185d6830f 0x184e3f086dc8ac7 0x1da2356c1f50f6d 0x2a1a0c3c745030e) (w 0xfdc0b646dd8606 0x2f1441143f787e6 0xb7c6ff87b68fc3 0x1edc16e85be912b)) (q (w 0x1f2441e85608b7f 0xa7c0c386110a96 0xe7c21b82af0562 0x2434375833f068a) (w 0x1b443668abf0d3a 0x12c421f844b0882 0x12441de84930a2e 0x1d022a5c47b1ac2))) (q (q (w 0x1d122b0c79f1a26 0x158430887a31a26 0x12f425c8401009e 0x139c35348a78216) (w 0x4340878d628d4f 0x1e7c3b285610fd6 0x1f24437883d0efe 0xad46b88526821f)) (q (w 0x43c30887451b76 0x1a9c0f080cf174a 0x16cc2db83df114e 0x23c41da80eb0b6a) (w 0x100c290854b0902 0x43e6978d390a2a 0x16cc45386a71c19 0x23c41da80eb0b6a)))) (q (q (q (w 0x13442708d610902 0x82c30c8d53021e 0x25dc1bb837906f6 0x1cc033840d1afa) (w 0x16fc3e2805500da 0x144c0db85211a72 0x9d402d8b5d0a2a 0x1002033c05b0b3e)) (q (w 0x1862027c575009e 0xd7453985950416 0x4b4283804f1b2a 0x207464a8bfd0392) (w 0x12c421f86cd121a 0x2f7c1ee83bd0a2e 0x1b4206840b187e 0x100c0db86050a42))) (q (q (w 0x11ec2448ccf0a2a 0x283c02d88951b5e 0x7fc6ca410f8602 0x134408785078402) (w 0x27c42898489199e 0xc040338605112a 0x2412033c05b0b3e 0x6646a8410f8a76)) (q (w 0xf6a28bc067032e 0x64c12743db87ee 0x145c13a424f895a 0x3d407b85d68a2f) (w 0x1aa4268889281ef 0x5cc0ca8199021e 0x12c2087c51700ce 0x6ec32a89271182)))))) (q (q (q (q (q (w 0x1c40c98bfd012e 0x2f7c1de8b9d02e6 0x19c02d859d1b5e 0x43c0db8ccf09a2) (w 0x7d40388510821f 0x43c2448b6d0a77 0x19c28b830101ee 0xed2033c05b0b3e)) (q (w 0x117c294410f8946 0x2ccc1cb861c8a2f 0x15860c98dd48a97 0x2e22bac26d06f1) (w 0x179453740b98bd2 0x17964e08a248b7f 0x1442353c1990a29 0x12041ec47eb8816))) (q (q (w 0xecc2108afc903b 0x122c03687a89127 0x93c4eb81c90a2a 0x4b41ae424f8282) (w 0x7c40fa8d490656 0x1f3a101c20303fe 0x4ec5b547cf8326 0x229e20586a6912b)) (q (w 0x230646f82b70ce9 0x28ba46ac48b1375 0xadc2d647eb8fd6 0x138c2128a02941f) (w 0x10242714a3d89d6 0x297620686a694b7 0x3382537c2c115bd 0x331c48c4a8796f6)))) (q (q (q (w 0x6545ab4af788b6 0x2dae5ee83789647 0x2dfe1d98485145d 0x722246c1390919) (w 0x4ac4cf4b8f9722 0x2f0e2d08300933f 0x17425becb7d1115 0xb463058a1505a2)) (q (w 0x20125ebcba90e81 0x30a63fc872f1752 0x2e1e2f18b871999 0x6360c681910da9) (w 0x2a0a25fc3f1097d 0x117c5964c2f884a 0x274e4e987f498cb 0x131601a80310989))) (q (q (w 0x32ee6508111113d 0x239a670c5731649 0x248c0dc48e7879a 0x1e5422487a099cf) (w 0x1f9e0a187e699f7 0x23da687c2b70735 0x8544b04d3584c2 0x2a7e54f81449a6f)) (q (w 0xa8a6a5c1111a39 0x8544024d63974a 0x248c68e4d8390f2 0x1bfe16086fe9247) (w 0x361604582c112e5 0x248a2c0c58117e9 0x4bc5224da78222 0x369e10a8da6948b))))) (q (q (q (q (w 0x21de3cf88770eca 0x1e344028a8b0e5d 0x36a614d8da89517 0x1be59e806f18bd) (w 0x6e444ec89d1939 0x2f2409d81f29b77 0xc145da4dd58656 0x17b450a860b0c3a)) (q (w 0x37762c98595076a 0x2a1e6458a870f19 0x20026f6c929096d 0x37c642c879d1762) (w 0x16e26fbcba51761 0x167460585290766 0x37e648684328b73 0x1e5c3fd8c8d10b1))) (q (q (w 0x32be6578738991b 0x20c2700c08b0379 0x196c7004e0f856e 0x2ad655a84349c23) (w 0x240a709cdfb036d 0x1aaa70ac08b0582 0x328226dc4db09be 0x168c0db44df8d3a)) (q (w 0x101a70ccc9d1c2f 0x110c2b385ad0b0e 0xefc21a8437088e 0x1bd4334821f0002) (w 0x9e431886290d6a 0x25d4278890d0546 0x25cc32b823b05e6 0x44c68f8ca51206)))) (q (q (q (w 0x18c2000c2b7012e 0xf5c2ac421f8682 0x16ba1dfc56d164e 0x1b5c37d85250836) (w 0x50c3ed43d7889e 0x19a60f080c8888f 0x1834305857113d1 0x27a604b84348fb7)) (q (w 0x1ac2652c4570181 0x2d941564e1b8276 0x35f25b2c26d0332 0x50c70d4e1d8332) (w 0x387e16087449c37 0x6f2665cccb0741 0x388604488e191c2 0x388e003800d028d))) (q (q (w 0x3472000c0011109 0x8ec1504d9f9b3e 0xa0c00c8d769c4b 0x3040dd80db00ae) (w 0xbcc04481bd017e 0x8c11d8b708507 0xa9415180db00ba 0x196c31c81bd0376)) (q (w 0x1743174b7185e6 0xa9415180db0046 0x194c4598d1d0376 0x6445194023812e) (w 0x91e12388a49467 0xe7a452ce251969 0x2dc634e83a116e2 0x4340a880d70371))))))) (q (q (q (q (q (q (w 0x1a7431c8d7481af 0x27604e8d86821b 0x1f40d6816101a5 0x2cc62248b3082c3) (w 0x62c24880f906e9 0x279a65ac391180e 0x194c45586931356 0x2aea6bac3450caa)) (q (w 0x195432988ab0d26 0x2af63498abc9577 0x10fc224852910d5 0x1884011898c9aef) (w 0xf8c2c784150d56 0x27a421985b10b5e 0x124c25184a51aee 0x25c5b887050d7e))) (q (q (w 0x21cc42087d1056e 0x29b41bd8e04882b 0x1b6c34e8975073e 0x112415b85270dc2) (w 0x178434082d48927 0xecc2d48a248d03 0xecc606498d894e 0x26364c688850946)) (q (w 0x2fc244dc2b91135 0x12ca5f8cbb518a6 0x1c4423d8c0d925a 0xb74077837898a7) (w 0x381607985129b0f 0xc9411582dd03e1 0x24bc4f34e258652 0x389e2da8528925f)))) (q (q (q (w 0x1faa714c4a30c32 0x1adc2194e2b8bca 0x32a62ec8ca88d6f 0xd341924e2d8966) (w 0x38c65c584909c5f 0x5cc218896914e9 0x10c628885130806 0x1a9a4b4ca870371)) (q (w 0x1fd2719c27100e6 0x274a71ac757022a 0x6a41cb49d38fca 0x38e6235852c9c6f) (w 0x5cc5104e3b83aa 0x108459c851508f6 0x384670886be9c7b 0x29fc611cc230c0d))) (q (q (w 0x39062c98a2e9c7f 0x2fae006807317d5 0x10da137ce3304dd 0x249c48684b715ba) (w 0x2d2c09086550cae 0x100c0b987d29c67 0x35f2721c5110a26 0x165430c4e458322)) (q (w 0xe4e67083931906 0x34ba300c60114e5 0xe4e2ce83930bc6 0xb92539ce410c31) (w 0x274407c8aa5071e 0xb442e785d106a2 0x16741c9894d0bc6 0x166c2ce83011a5e))))) (q (q (q (q (w 0xe4e088891e85a3 0x27460478cc90371 0x12ca552cd911045 0x16ba723c4d70226) (w 0x1dc46c4e498582 0x16bc17983850476 0x237c1cf82a5017e 0x1a7431c86450df6)) (q (w 0x6ea03bc6bf0e46 0x333a11dc797195e 0xdec1bb41818302 0x1b45624e4b873e) (w 0x70c0e2812b120a 0x6040e58ccf1296 0x12409889068303 0x39360c58cce920f))) (q (q (w 0x6ea727c46b01a1 0xe341c448a99152 0x31606281ac8713 0xe74177827f070d) (w 0x28c44b986530d26 0x5a4196810b037a 0x1fec3de885702e2 0x209411b819d06be)) (q (w 0xe360438797199e 0x333c0ff806d18b9 0x75c026838d0202 0x34662008d189ca3) (w 0x45c6bf4e5381a6 0xa8c3298d1d0376 0x217415b88ed1166 0x2184729843f08e6)))) (q (q (q (w 0x5bc1a9825304b6 0xc401a87e3108a 0x394400a80a10146 0x20dc3de838d020a) (w 0x75c0ce835f0ff6 0x20940268ac910aa 0xd60438797199e 0x1a4c24e80230d55)) (q (w 0x218449d83a10bf6 0x21746728161153a 0x10fc22284490882 0x1b8438d85270a46) (w 0x20dc3de885716e2 0x81c564885503ae 0x5862648e4d104a 0x97c0b18391035d))) (q (q (w 0x59c082850282c7 0x75c0b1825b07fa 0xd4c6d94163809a 0xabc15b885d02c6) (w 0xcc3f1884502c2 0x2b2405080a30062 0x39346678825009a 0x11b40694163810e)) (q (w 0x167c05b438d80fa 0x2de2ce80d300c6 0x75c062810508e5 0x393402681d7016e) (w 0x2de3cb803502c6 0x7fa476cdc10739 0x333c0eb8063030a 0x6163cb803502c6)))))) (q (q (q (q (q (w 0x1a7404d8c9d0fc5 0x404370837b03fe 0x10fc06285270362 0x2dc42e818501a6) (w 0x134564885503ae 0x58c2648e4d104a 0x6b204dc797006a 0x211404e81ff0202)) (q (w 0x30c06387e302c2 0x58c04d82af058a 0x1340eb8087006a 0x216201ac7971c9a) (w 0x218449d850b0b42 0x32c422807d153a 0x75c293843f0892 0x20940268ac910aa))) (q (q (w 0x26e16287e3006a 0x25c49d845d1089 0x1b8434e8b7111be 0x20dc3de88570136) (w 0x1e5c412804d03ae 0xb143f182af006a 0x237c306893a8137 0x3464065409d904a)) (q (w 0x1a6c4848527087e 0x4040a58039013a 0x26c0b8816f020a 0xb1412982570fc6) (w 0x134564885503ae 0x156c04e409b806a 0xadc46f85b1065a 0x55c12f40b7904a)))) (q (q (q (w 0xfec1f88223007a 0x41408083b503fe 0xbe42e1867e8187 0xc5c18c8059003e) (w 0x218452981bd1176 0xcb41a9810b073a 0x6dc061817102d2 0xd7c3fd8837016e)) (q (w 0x1b84346865b0d3a 0x10fc29386db12ea 0x23b205bcccf104a 0x2a741da893b020a) (w 0x1b8434e80b707f2 0x10fc03c807d0a4e 0x75c04d80d10192 0x20940268ac910aa))) (q (q (w 0x26e01a87971c9a 0x2a740d7893b1325 0x167c0db40b7904a 0x5a40858d1d0187) (w 0x1b8434e865b016e 0x119c2938105108a 0xe34068843f08e6 0x75c04d885d19ca)) (q (w 0x1341038ac910aa 0x26e01a87971c9a 0xc5c18c801f02fd 0x194c34281bd0372) (w 0xcb408588ed0d26 0x20dc3de817102d2 0x75c0ce835f0ff6 0x39346678825009a))))) (q (q (q (q (w 0x2de04d84c90f2e 0x7fc1da83f10079 0x934064807900fa 0x1340eb815704a6) (w 0x27d2062c101020a 0x31e064825f00fa 0x211434986531a39 0x95c3f18461013a)) (q (w 0x52c01b80c7058a 0x2174062816f0216 0x1e5c02681d708e6 0x41404d84c9006a) (w 0x100204ec0b70202 0x7fc1da80c58072 0x95c03c807d02de 0x27406880cb04a6))) (q (q (w 0x132405b81050202 0x1340eb80350136 0xe240d740358302 0x75c7268ccf006a) (w 0x40c03d89428137 0x333c01a83890136 0x240a01ac1d71c9a 0x6f432986931612)) (q (w 0x9c45518b8e80f7 0x2760ea852c8137 0x217421f844d0e72 0x149c1968a6a816f) (w 0x1c0c34e89090742 0x179c30e40c78e0a 0x250a064cccf0716 0x1e5a080c205071e)))) (q (q (q (w 0x159c05b86f50046 0x16b42d7885507ce 0x16a441b87bd14da 0x211467482b70be6) (w 0x1a4c34c89750b42 0x250c11b8825193a 0xdec2d187e30202 0x33340648543199e)) (q (w 0x16bc2c2889a816f 0xae432b897509e2 0x237c04b87ec8193 0x98470b8101856e) (w 0x25c6834103908a 0x5cc2d187e311be 0x40e422810306ee 0x47421b83c50865))) (q (q (w 0x8c68e858d0d66 0x194c15b80970202 0xe743498e170e46 0x1684422810306f6) (w 0x333c3fd88370f7a 0x24ec412885b0a86 0x2e22081c797016e 0xdec04389b305a6)) (q (w 0x70c5ab81c50216 0x2342c18d1a820b 0x74442a873914da 0x1134679415783a6) (w 0x1634574843310aa 0xb4c3db41618546 0x7240858b911362 0x55c3ae8161010e)))))))))) (q (q (q (q (q (w 0x16840ca8845020a 0x1a64459872312ea 0x1f8c15b88df0d26 0x209449d81030b46) (w 0x2dc66787fb10b6 0x40e15b8392816f 0x1d7448f810b12a5 0x7120abc2b7010e)) (q (w 0x4940e88af90f7e 0x4ac52e890482c3 0x23442281950392 0x55c09281610e72) (w 0x21c3f187fb042a 0x25320abc825199e 0x157c1e04163953a 0x162c2c281718a9a))) (q (q (w 0x45c31386af10b6 0x1b9c4ba82a10632 0x1a4c34c88b30d0a 0x85441b87bd11be) (w 0xadc04b8093011e 0x25d40f7817082ff 0x1a64131827d0dce 0xe1464e86710d26)) (q (w 0x189c37181fd0d5e 0x24c047809719be 0xc044af4171856e 0x1954488831b05a6) (w 0x5c40ba81170372 0xccc1978d5f10be 0xd43bc817f1276 0x215c41281030eba)))) (q (q (q (w 0x8542a188370f7a 0x55c3cb8caf0ff6 0x247c3ae41578fc6 0x7240e2810b03a6) (w 0x6060e9891282e3 0x21c657819502e1 0x247a0b8c825056e 0x5840e3875d0216)) (q (w 0x24ec285418583aa 0x14bc26484ff10c2 0x21143ae846503ba 0x6143cb80970206) (w 0x215441282b702e2 0x854667808702ae 0x33220abc7e30ff6 0x1e5c64681bb02ee))) (q (q (w 0x6163fd88370f7a 0x252c57c8be71209 0xe14314818503a2 0x1d7431b80350ef2) (w 0xccc197867706f6 0x23041528961066a 0x215c6678825056e 0x1fec10a85430f7a)) (q (w 0x6160ab80358fc6 0x924020c3ef0081 0x190c22b8ca50cf2 0x6b615c82a50cee) (w 0xe140fe832f1181 0x215c41289611a16 0xa9445986930f7a 0x1ef40bb862d0572))))) (q (q (q (w 0x18dc11d80db106e 0x47410a82a50cee 0x1ce415c8157191a 0x1fec2a187e3030a) (w 0x76429641af8f2e 0x10fc22b8855038f 0x209446089610506 0x323454381af0ef2)) (q (w 0x20dc3de88570f2e 0x19dc31b86430a86 0x61439c82b9054a 0x55c3f187fb042a) (w 0x113444c8860835f 0x267c0b7884509fe 0x70c03489050052 0x1ce40e98a1117a6))) (q (q (w 0xa608587e3175a 0x12640d6863f0d55 0x149400c83ef029e 0xf5c6528a090cf2) (w 0x215c014885508ae 0x19dc4848643106e 0xa9445986fb0d26 0x1f8c10a87390572)) (w 0x33 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,181107822734608056341721159860339536172075386732273689),(2,163425615864559321056148537350),(5,98967590600839),(7,1080962878159519856),(8,594245071879327059109264850984),(9,657604719695413264),(12,2386434298029006974147550918506195622813687822),(13,1188999232510689289),(14,55497418957532510145617503549334413330),(17,1022662088029662530512739385375),(18,846849518089030855946956030024),(22,126455515504777),(26,529893349359055245010486870030),(32,9740353770871360397318),(39,4888595568657767060404891605606545),(45,9150666050926625734753),(50,100617260548153),(51,9150620989088540336225),(55,1094478076094898315),(59,3735528645998027023593271840337698645522653198),(61,67128042189048957772431842428108062734),(64,39216363952735839507381492535377657994),(65,111611974123661),(77,529893349359176874090021732504),(78,123709018071185),(83,932332544577454225),(84,824246153520562329),(88,69520872336584250657857686),(89,927837191354318991),(90,8929066404873044705419),(91,8966158068996723581014),(92,133605092925618),(97,1974318),(98,70125667467947568205463687),(99,111532594382886693956493360),(100,86744597003439445391958033),(107,86448526675474818955157523),(111,68623707732133345900019043124610875426),(115,534854176828936409132123234440),(116,134700644655253),(117,116560246309013),(120,103366643605651),(123,133605830647955),(128,34155069282441685553725471),(129,34154552728566677006180377),(130,3793206784755916910587081742745647),(131,64078972113837596066644108),(134,130872972157190267312922638),(135,119311173255368),(146,842260551761551502),(147,968376736504135827),(162,65289927304997658451706002),(171,64684246747913955605921807),(176,64684431147822691342467158),(177,1121529911569744025),(184,37388878280139040574480148210758500367),(191,291300483519092162199400298352145716207631),(192,123708950962329),(194,64684246747931548463194198),(195,4908858160339018662918310913572880),(198,8855279415932480438384),(205,9150675063625385345196),(215,64684246747938695288774742),(219,1425454),(227,123709018054809),(230,133055269953741),(243,7748470262960195641433),(247,194621209395299),(248,91819019944070),(249,94018043199622),(250,98416089710726),(251,124804368777350),(254,14905419600110310195234),(255,92918531571846),(256,95117554827398),(257,9150409306712719835270),(261,136355885244595),(267,2089335797133173826439968242941962),(269,10846928735012546469894),(270,10847144907794660253702),(271,1012665177679264893948108488729),(281,1035927981531660455),(282,1035923583082487942),(285,86446092020557445413068826),(286,98968060395688),(291,297137347494716231541116469282),(295,8486470661088258285702),(298,64987400553562886739443847),(306,72542412014223955658661931),(307,2170465435547780508135207559380998),(311,11678351531),(312,95669055742090),(313,102266125508746),(314,1982650),(317,3033037474736217297269997036726999103628779534),(320,500915750973232424705161973518060919259202),(324,97318457401482),(333,124806650757288),(356,1085466478256726161),(359,131953275027600),(360,136905372663886),(362,11289920815357093109778),(369,1094477525801844870),(370,837769598330101906),(371,1089971177462849682),(372,532370438769445160685529145479),(378,7626485626920758319577906935300162),(381,127243722429311588778786836),(382,102816753819818),(384,1884387),(388,132506251927697),(390,131951059410991),(424,136903694655641),(428,136351858475160),(429,1441187618644942865),(451,247606446115881701997610811420),(457,2398324453952576544793),(470,14794739153262386675778),(476,436896997912944662),(479,5050891987919620723782104919621766),(481,12027736546106405347334),(491,1855545175393804336),(492,8486475169637500305608),(493,569517102945257196904988704902),(502,1585329197751697487),(506,133606300901577),(507,7416487435122425118868),(515,1486246156249423882),(521,2066283061724846432270),(522,4908870550315483165863029546278943),(532,130302598029450),(536,63471815623568262731063327),(547,972895730905047175),(560,116562259992721),(565,123709286916241),(567,289712427268365146958739079202),(569,132505379938449),(575,1522279351851835410),(582,1094493471136538771),(585,73748644397550585684434991),(589,113652751966364216383176756),(607,972895731106586825),(610,118761685377159),(621,123314123386405014953541657),(623,1950094376806309913),(625,123709622509772),(626,136903762043084),(627,119311441690777),(628,133055269789853),(632,3481903),(635,132506251952281),(642,616567590146598210915469172888),(643,837768496536436870),(645,36574175471422335386845231),(651,123709555335369),(652,124808127209626),(655,30226576963107594317611036),(664,9187582054321859272849),(666,100616656593031),(667,1982691),(668,837771247731761298),(669,945854338441560198),(677,134152902312092),(680,8597223194669492920498),(683,8523418197380820164758),(688,113810125013131),(689,8966153571994233585811),(690,13282160193960348811304),(692,1121530463808970936),(698,842270998598467723),(703,72544072590572630381633702),(704,111225640025577310462435376),(712,4464634540575601393744),(732,136905372737752),(735,616567590663134072626495529160),(738,8855279413732316332144),(742,9150688575523980214422),(746,133605831123131),(752,1675403390463148084),(754,8929305113247897714834),(768,616568194867789439816921628840),(770,133605830877365),(775,9187577559522083152025),(777,6936818045462168944774),(785,14351864145614343323654),(786,4464580488031405129753),(787,14499438098204019736582),(788,14315123789751604543522),(789,2312442300355490579888528234397714),(790,14942159955973048975366),(791,15089733908562725388294),(792,15089887040847405711394),(793,529900602323420399103912361998),(794,3023169),(795,3514655),(796,3547439),(798,3318025),(799,3350793),(800,3481873),(801,3514641),(802,3547409),(803,3350805),(804,3449113),(805,3514649),(806,3547417),(807,102816284008587),(808,3416349),(809,3383583),(812,2810177),(813,3547423),(814,14499591230488700059682),(815,14647165183078376472610),(816,14794739135668052885538),(817,14499591248083033849922),(818,3187015),(819,13892796555),(820,4543695553870128572376666044727432),(823,3350823),(824,2398346971951317467174),(826,1445681871819423758),(828,34155991687194967395319822),(829,3186995),(831,282270278373146871828672757766),(832,35365286459710967164330002),(833,3219829),(834,3383607),(835,170978420686904),(838,3547447),(839,19647258394225191952760849),(840,12987435671676928139352),(846,3547457),(847,1040449725516685447),(848,1040450275608289415),(849,3318087),(850,14942313105852063088706),(851,13557522571),(852,711649014735487006),(853,15052993570294320398402),(854,6899865994574729134214),(856,1089951383434608754),(859,1661872248267030542),(861,2951834876848101343246),(862,3514703),(865,3187027),(868,1117015865104793657),(869,100616052662419),(871,3514711),(873,1040449725516931207),(874,1080944184179867760),(878,1482931),(879,1080966725309087856),(883,3383655),(884,3449191),(885,3481959),(888,2271889873848535090615370251567138),(892,1116972981198831736),(894,36574286196933771584536624),(895,4169432578454677028881),(896,80273610948714),(899,4316799350066922192914),(900,1801504180029521972),(903,132506252419281),(905,1896081971361808440),(906,122408203798455938494070850),(910,1121520016837714127),(911,7627097171416228316220263823319101),(912,8486331036855090684078),(913,3383631),(916,2920874979824687686025321394798608),(917,222109201236019),(918,116009685147786),(926,2914878330060702867487),(935,684627416971264024),(951,20106601897586841678289148997976522786),(952,1089975025887764626),(958,8486340029205837258813),(964,8965959893570152513674),(965,968361341394993287),(979,8929066404872709161106),(980,824241204979908742),(982,819735405792378934),(984,837749804301860922),(986,80273610948672),(987,842270998531358858),(989,927821796849270862),(993,1008886590141939808),(994,116011027513491),(995,238048629981232),(997,133605831123122),(999,13758619787),(1001,2914918868503522131982),(1003,4464634531228745654297),(1005,9187564034978970435768),(1008,1035945575864393792),(1010,1116992773347090489),(1011,972895730502393991),(1012,1445699466153213966),(1013,14094549131),(1016,123615100291544634567647238),(1032,8265105217604838694970),(1038,8486475169637701632200),(1083,569500176249437327708670844975),(1093,133605160050886),(1094,1639370194860736556),(1095,968361341193633816),(1096,12322934001327489499206),(1097,133056813514957),(1098,8486470661088258187398),(1099,119311240405195),(1101,11142342353119804121105),(1102,1292595219824869423),(1103,176473696845846),(1104,9150621011627119288416),(1105,103366643761291),(1106,411078048925822023393198867443441444667426),(1107,13758849163),(1108,2398328957551734112270),(1109,3449209),(1110,36573843430029008950460454),(1111,299616552525258935523852427281),(1112,1292599621294161976),(1113,3383599),(1114,3088671),(1115,4464634536726975152184),(1116,36574175471427284195803161),(1117,4464634536726706651192),(1118,13872496542763753201752),(1119,157786428866640),(1120,4169256925423617753102),(1121,3088695),(1122,15532703509397612847192),(1123,36574175471422335722389542),(1124,837753101695328313),(1125,87421510402187),(1126,102816283967647),(1127,4464634531777360625712),(1128,16309215434),(1129,1508768004556062768),(1130,14429937811),(1131,11142297321521979711530),(1132,269902968788123804504984715298),(1133,1441187618846318617),(1134,34156139369243293977493518),(1135,1441214007528063023),(1136,1771099123350428106766),(1137,101167352135703),(1138,100617260548135),(1139,968386083560824967),(1140,13557162123),(1141,11142315338119512449038),(1143,1013406134097330321),(1144,968374535870169230),(1145,11437526296992653131814),(1146,118211527385238),(1147,1771099123350428139534),(1148,122105197422654854925770786),(1149,1121528264047395029),(1150,15100805274),(1151,1121523864993988761),(1152,136905506832562),(1153,2398346971950243561486),(1155,6752269527285920596103),(1156,3514721),(1157,34155733486838174628380719),(1158,3481935),(1159,24181431311148993462222862),(1160,3449143),(1161,123708950970521),(1162,13893214362),(1163,5235015726),(1164,123709286916303),(1165,4464634531777360658488),(1166,11843201539279130247199),(1168,115462278439071),(1169,23878351220449002249248790),(1170,1013429227398774944),(1171,3449175),(1172,2810143),(1173,3247018808625449877526),(1174,3383639),(1175,12655011433897177579545),(1176,2547999),(1177,4169432588351825379376),(1178,1292563332980850710),(1179,2810191),(1180,1771099121151404851214),(1181,1117010367546572857),(1182,1040432131183337622),(1183,9150593984536427307062),(1184,188572754444368),(1185,963869287847886934),(1186,14315123807345938333762),(1187,788217906391629963),(1188,87971601784979),(1190,136905506881720),(1191,846779546229653676),(1192,3579082729848245289008),(1193,102815008735374),(1194,118761685704851),(1195,842274297670213779),(1196,842269348257251467),(1197,932341340804694166),(1198,108203325431494843432378406),(1199,136905506963634),(1200,2398346971951317434382),(1201,4169401058206027431950),(1202,1121528813467664568),(1203,136905507012824),(1204,86446092128651537480409114),(1205,2941271),(1206,31133086873890275574669337),(1207,14094557323),(1208,13208413754460270542886),(1209,2398328957551734079502),(1210,3481969),(1211,12550750365),(1212,716158662750707862),(1213,1035929631336022183),(1214,64987400504012844940984455),(1215,118211661627592),(1216,103366643761203),(1217,102816753819802),(1218,1859759),(1219,2028404384168011861222355525255174),(1220,13872496542762679066649),(1221,55616823422433217888854151),(1222,133055471329394),(1223,136346555850807),(1224,2398346971951317467150),(1225,175934544551992),(1226,1116976274834137143),(1227,68010084159073726296719504),(1228,14094393503),(1229,13872496542762075086873),(1230,13208332681418425950255),(1232,11843354666614263267366),(1233,36572404372303933834919974),(1234,11806461178466844139537),(1235,13872496541113814548536),(1236,1933429),(1237,175929712713784),(1238,711635265403674654),(1239,1117027414004408500),(1240,34154552728568326877552662),(1241,2398346976349900914710),(1242,136126074233601554334350604022784301588486),(1243,8264852992934283698191),(1244,1693456822105210936),(1245,14094393491),(1246,1933493),(1247,136355684122836),(1248,1103514963975757970),(1249,1914133203309428784),(1250,892989),(1251,1612416766616289350),(1252,132506252411087),(1253,614086269569752754112901161119),(1254,11806758478171301486648),(1255,1080959577744744497),(1256,7890565457472276409610088747319311),(1257,136351656902713),(1258,8486470663288824971407),(1259,8486470663288824971398),(1260,133605092835482),(1261,118211594215559),(1262,936862535503896711),(1263,134704738697353),(1264,968389382498336903),(1265,136904298930380),(1266,136351858401432),(1267,13872496542762007986201),(1268,12322785372643577421855),(1269,1693488158186733624),(1270,9664159760),(1271,73450729886136376067539078),(1272,126456320942227),(1273,132506252378321),(1275,1094477526070509718),(1276,136905573081145),(1277,123709286867104),(1278,1094477526070542490),(1279,15101141152),(1280,1933373),(1281,136355684122841),(1282,16376537293),(1283,1013397337668722827),(1284,1585329197751664657),(1285,1121529913046163639),(1286,133605160050838),(1287,13577312604388730609711),(1289,1585320401323089945),(1290,136905573990569),(1291,118211594494102),(1292,2398328961401300058134),(1293,129754922901659),(1294,6715263390866586460175),(1295,133605831155925),(1296,3247018815222519644182),(1297,18112759891526742782501742838389424141),(1298,16376529100),(1299,16376529099),(1300,6973675491067398676618),(1301,1288077324264357913),(1302,1094498968359362743),(1303,14094549196),(1304,2066283061724846407694),(1305,8264983605573573591179),(1306,8855450584058294812829),(1307,103366643826847),(1308,3579064714900986707990),(1309,123709622419609),(1310,1089994819446169809),(1311,134702725243050),(1312,3579064710499651502097),(1313,3579060201952221806617),(1314,968361341327909006),(1315,87971601817742),(1316,3579064711052628934726),(1317,26599578080273431238426646),(1318,3209985700644520189978),(1319,2066283061724846440470),(1320,4464503924087350042638),(1321,3579064711049407315990),(1322,13577312604388730871887),(1323,3247018808627060531226),(1324,133605831123154),(1325,1013429227600077003),(1326,13893066891),(1327,824251651682672790),(1328,9187573055923462873301),(1329,133605830910133),(1330,118761685926023),(1331,62870636635062723996123271),(1332,1950088878576943126),(1334,111225344855148633803726895),(1335,4169432579004432842769),(1336,136904298914000),(1337,134156593545422),(1338,1288077325875011610),(1339,130307229155533),(1340,289712427268365160154757873716),(1341,13208413754460270772294),(1342,827009236169709322316370542671),(1343,1121530463808970968),(1344,136905305530572),(1345,16712098028),(1346,1080992019110232231),(1347,963870386419859479),(1348,1654931),(1349,594266230811594686652995780634),(1350,11437373169657520209951),(1351,4464580488581832212536),(1352,1094490720545759386),(1353,39881505357656918394772647877559123998),(1354,1040450275608510671),(1355,1292595222710714416),(1356,4464634531777360658457),(1357,1288072926217846801),(1358,136903761952921),(1359,65289927304997659861041304),(1360,123708816728209),(1361,95669055742095),(1362,1117005969499996217),(1363,7637771781922016583734),(1364,4169319985712931749905),(1365,157239759593498),(1366,1288144947987800095),(1367,14295728282),(1368,3247018815222519644185),(1369,16376094877),(1370,100953275899579284265820174),(1371,12618009843415447429145),(1372,1121529914053001416),(1373,1292599619414925368),(1374,1855549572836237368),(1375,1544801198547673144),(1376,15532703509395867631641),(1377,824246703410520199),(1378,13557522591),(1379,73450582312183234219262006),(1381,299616249371394748043229347865),(1382,36573253062157757336453142),(1383,87971601694743),(1384,1720347),(1385,1654811),(1386,614427),(1387,1121529913046163637),(1388,136905037021384),(1389,1720395),(1390,680011),(1391,4169432579004432842800),(1392,93698687838109396166205462),(1393,118211594018951),(1394,827042477460455760500823244872),(1395,64987511270063823201181838),(1396,12322934001327489499150),(1397,133605831139541),(1398,133605830860978),(1399,103375628089503363965288518),(1400,130305953980587),(1401,103366643761299),(1402,14352192925980401221638),(1403,1094506665947570383),(1404,87421443252359),(1405,12618099930801560543254),(1406,133055269994698),(1407,132506252378272),(1408,1288077327754256415),(1409,12618036865563303231567),(1410,1094501167382618295),(1411,103366643826845),(1413,8929188018558074314926),(1414,1261643),(1415,1103514961828012178),(1416,16308740243),(1417,1094477526137757862),(1418,113263389130890),(1419,1089988771796598988),(1420,1121529914052993224),(1421,15839223981),(1422,16711639221),(1423,4219246330294658328979492876402824),(1424,8929070911221921120426),(1425,103366643679391),(1426,1121523865061089449),(1427,1121523315305275561),(1428,65288746528717261354746001),(1429,1121520016703463627),(1430,136905305456840),(1431,133605830877331),(1432,1445717609303179343),(1433,1999021),(1434,1121529914052772018),(1435,1288059732078313497),(1436,15906521293),(1437,136905506889943),(1438,1094478076094898330),(1439,103366643761311),(1440,569517707961641409315949715604),(1441,1117022464121471155),(1442,123616834470152191827386402),(1443,1012731670370424791560442249250),(1444,157240564899854),(1445,1288077325875011598),(1446,134156727894231),(1447,1094493471136735379),(1448,1121529913046376658),(1449,1117015867454570701),(1450,115461406023859),(1452,4169450606599229603919),(1453,1585333595798167632),(1454,136355684163789),(1455,1121523865060974745),(1456,1121523315305160857),(1457,11476877451),(1458,56524034368044643432644747),(1459,98416425255046),(1460,8966135548799832473746),(1461,7932942222693705703578),(1462,133605831139506),(1463,133605831139509),(1464,8782530966338704686193726175043598),(1465,8966135551548611543186),(1466,131957301805227),(1467,1441187618846277661),(1468,968391031765778567),(1469,711652309847171095),(1470,8966158070098450612428),(1471,16309199054),(1472,8855274904080005603375),(1473,128107534688406),(1474,1445686270402904102),(1475,1121529912375034008),(1476,56523849801464234482458638),(1477,116009148244110),(1478,13557293213),(1479,64684246680382504472526987),(1480,963870386017198219),(1481,13873054991866326212696),(1482,8523224525001234464906),(1483,134156727926962),(1484,8486511180284925698087),(1485,133604354621594),(1486,102264380407942),(1487,13758857389),(1488,529886094992476300647285866512),(1489,510087517066008461280727744538),(1490,927828394320977935),(1491,12322888959833724805134),(1492,13577312602188029632529),(1493,12617969311018801094687),(1494,96721961460243153203683375),(1495,19647110851798349423779854),(1496,3209985700644520189966),(1497,927828388952268815),(1498,1089970077414260850),(1499,837768498281513018),(1500,788217906391621767),(1501,14094532783),(1502,810742502202261534),(1503,98967590600768),(1504,134156727500975),(1505,1859791),(1506,1035945567341568064),(1507,833262149740863630),(1508,968374537145409671),(1509,8929066404873380405418),(1510,117110606225546),(1511,1089998668676251814),(1512,1080977169931051089),(1513,1013397337601654926),(1514,36574175471427282584936465),(1515,111226488575804151412940865),(1516,788217356300238983),(1517,968370137823658119),(1518,968376735967305887),(1519,13825949774),(1520,1585320401054588945),(1521,1067476821309317323),(1522,7932924197847889485967),(1524,1974499),(1525,73147502307052189104947339),(1526,136905507045564),(1527,7600878270131204579382),(1528,73146911993221933660700786),(1529,788223404620783751),(1530,13577348635934797389872),(1531,111225640025577860217970735),(1532,1121528809910419486),(1533,16174776493),(1534,12483543070),(1535,136905372188702),(1536,7490215850328657715346),(1537,136905036882101),(1538,16376078517),(1539,14094393501),(1540,16241639454),(1541,132506252411092),(1542,1860035030454779926),(1543,9150422813659485626426),(1544,9150404799260976144438),(1545,1008923974476701785),(1546,1117015863091470423),(1547,837756402579759239),(1548,5829855740962542395422),(1549,1080981022584717456),(1550,91819892498566),(1551,1117015867252736089),(1552,7896134288640320413774),(1553,75264635318065312367788238),(1554,1008923974476578905),(1555,8929233021562488823895),(1556,911196412064095052748571549750),(1557,1116946039875231808),(1558,7932942225441410891910),(1559,136905506824397),(1560,8855364996965891448886),(1561,918845935957803149),(1562,1013428127618662560),(1563,7600878300365559554063),(1564,1585329197751664719),(1565,846764701547470988),(1566,1008925627905581208),(1567,133604085809291),(1568,824246703410593945),(1569,1099011915244781735),(1570,6789226074074862731402),(1571,8265069165717538734161),(1572,9150675058121249792105),(1573,1117019159009247337),(1574,7600896314764337471503),(1575,133603213631661),(1576,1040455772025438313),(1577,1697973063901700118),(1578,9150548930945954291766),(1579,13872496542763753201720),(1580,133605160050823),(1581,123615100178952994481725446),(1582,13557522589),(1583,1094478076094898346),(1584,1094477526137757831),(1585,6899911046515666509959),(1586,9187559536327011197132),(1587,1094498966681591986),(1588,136353603354803),(1589,65288783485251954930753671),(1590,12618036865013211848726),(1591,101167351849095),(1592,1261651),(1593,8523238036351483216022),(1594,1504317179809021966),(1595,8486430102296889712670),(1596,1121521114201645228),(1597,102816485359770),(1598,133605092581515),(1599,98967590600810),(1600,98967590625448),(1601,927840490828922958),(1602,8486430115490425069607),(1603,136905507012792),(1604,31133418915283601272815641),(1605,963870386016215063),(1607,9150620988537844391975),(1608,16309215386),(1609,12322780866295170981919),(1610,100949106358957323512569887),(1611,11437373169657520111647),(1612,10588822941716789379103),(1613,720663361889624199),(1614,1441214007528095791),(1615,1855545173246181423),(1616,1441187618913443865),(1617,6899911046515666370695),(1618,82211125134830995513655304),(1619,2398328957001978265617),(1620,1094477526070108243),(1621,124806113878154),(1622,8744693534779314937998),(1623,7895918111459421577231),(1624,112736502093620529255030818),(1625,828762947891437703),(1626,1089988771796443293),(1627,133055269134422),(1628,123617129618052973334986786),(1629,2398346975798534291481),(1630,157240296464410),(1631,16308986003),(1632,788217906391629969),(1633,86446092020525559106101274),(1634,1121530462734844057),(1635,133606770647244),(1636,117570471175457090184601610),(1637,6936484722457511919664),(1638,16712097980),(1639,14362820694),(1640,355821206282387470),(1641,123709555376335),(1642,136904835883177),(1643,15100747921),(1644,117659488927822),(1645,36574175471427284128694297),(1646,1950102071441309713),(1647,122406174417886809864421391),(1648,1121528812863414441),(1649,15101198425),(1651,2066283055127776673814),(1653,1121523314298642585),(1654,103916131229862),(1655,16616688747293212372292601788047179791),(1656,1090000866558763154),(1658,11142189240628413808657),(1659,1441218405574606903),(1660,9150404801458388541468),(1661,8855364983771751915550),(1662,10588822942266880737311),(1663,6493907013966452818001),(1664,842264949942272134),(1665,16644980856),(1666,1771099121151404851217),(1668,188030850195478),(1669,1441187618577784849),(1670,108202661326189092844003375),(1671,11806425149670160793647),(1672,960671696029278924051612762146),(1673,2398346971400487747601),(1674,1585333595798208599),(1675,3210026235790281293849),(1677,12322861933837510909966),(1678,1288072927291629590),(1679,10551929466763308425241),(1680,1012654901145611788609271324687),(1681,75263602025642968384438417),(1682,1896118805336883256),(1683,1445758842599833656),(1684,8194885798074592952549515871928349),(1685,289712426013869455805281026054),(1686,3247018815224130297870),(1687,16242032718),(1688,133057014005867),(1689,16242311280),(1690,6309002671831384277006),(1691,31132238202052500923998222),(1692,1982528),(1693,16242180192),(1694,2914878330610391531537),(1695,16174768301),(1696,9150404794861318774800),(1697,13023946287331674546193),(1698,584341853907192891960415608863),(1699,1080966727188504688),(1700,828762946549137542),(1701,10551893424772149927961),(1702,1008909133150576736),(1703,927820692370874383),(1704,133050705985670),(1705,16242229350),(1706,1089997559499972679),(1707,134702188167317),(1708,247606446115881701447854997532),(1709,123314123386407213708361757),(1710,1441187618644992029),(1711,14362239062),(1712,16242098262),(1713,91281500151110780208930858),(1714,12483739702),(1715,16644522104),(1716,1523776),(1717,15033172027),(1718,15033909344),(1719,10469466140),(1720,106691651544554202632413198),(1721,206716307021912),(1722,1292599619347816473),(1723,8929196971874681757775),(1724,846779546363904168),(1725,26296534905579585715617823),(1726,842273746907775115),(1728,16241524752),(1729,8855473083357954695207),(1730,34155069282441684479819793),(1731,842273747041968275),(1732,12322906970383876186126),(1733,9187568522633732841618),(1734,1022417731935420554),(1735,113643491624268673533354039),(1736,9150512902143969075257),(1737,1121530463137374361),(1738,102266662387880),(1739,1094498966950027442),(1740,133605830926517),(1741,1117010367815549017),(1742,16308994229),(1743,34155733468823774910734358),(1744,8855473044873370263623),(1745,9150512885652569923662),(1746,9150422813660022513722),(1747,31132754692872166214721561),(1748,1121529909959033000),(1749,16107651184),(1750,8965959893569615552647),(1751,15436562534),(1752,69521167673662056447795350),(1754,9150593986187239162008),(1755,1859751),(1756,1022435325195247754),(1757,34154552751084674673229846),(1758,34155733468823776722804767),(1759,15906480282),(1761,1040450275608486038),(1762,74961665925842512922214550),(1763,8486430081957669707854),(1764,119310837670039),(1765,4169432588351825109009),(1766,7637780809462840443014),(1767,87971601719435),(1768,133605092483211),(1769,9150512881256066572303),(1770,64986515114354248252702858),(1771,10335936651),(1772,8929188015255713890442),(1773,130304208887976),(1774,75264561580640158369775730),(1775,132503769030773),(1776,12483493912),(1777,8929237560902955991200),(1778,963853891262038105),(1779,842273747645841542),(1780,8486466127797655748697),(1781,111063359512755),(1782,1292580927314640918),(1783,9150666047630171045977),(1784,569517102317950776764696772622),(1785,9150593984536695742522),(1786,36574175471422335386771481),(1787,4178567610929197779327296697917471),(1788,1914073827399778318),(1789,788217356233130129),(1790,13557276811),(1791,1094477526070411403),(1792,1288072926217814033),(1793,1094477526070583435),(1794,10336002195),(1795,6899906537966827364490),(1796,842273747310370954),(1797,102816619544723),(1798,16241590296),(1799,1089933789570146351),(1800,1508749307958968337),(1801,716156463458951214),(1802,34155069282443883503075345),(1803,1892398),(1804,1441278881935401020),(1805,8929192506210756149362),(1806,102816619495563),(1807,8928872712701510950961),(1808,1771099123350428106769),(1809,963857191877664907),(1810,6899911046515867697290),(1811,132507057791192),(1812,1099010815330787539),(1813,73148867487724029300850827),(1814,846824436014648203379881992214),(1815,1121496924475957398),(1816,8929188018558074085518),(1817,3210089291682622464014),(1818,819738700904136727),(1819,6973707028360491966619),(1820,123709286514833),(1821,123709286506641),(1822,8744679977246288764950),(1823,75264635367604908268863694),(1824,132507057668302),(1825,945799357154975758),(1826,842273746907816075),(1827,12618117929806504124441),(1828,13577312604387119996945),(1829,11806758473773254975536),(1831,68009899565531649006485640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9241f784991445 0x19e42d78525017e 0x115c1eb8ca51412 0x1bec33b89090c86) (w 0xa615c82a51166 0x1bdc4468c87196d 0x107414388610cbe 0x19e42d7855b0aba)) (q (w 0x22cc37d87bd10ae 0x2fc1228215054a 0xa9433b86430182 0x2eb20a7c2150572) (w 0x53c22688450302 0xc6c176802910aa 0x1a4c0d780190632 0xa9433988b31222))) (q (q (w 0x55c0c287390572 0x1ef442b8ccf042a 0x663f187fb106e 0x3582014c19511f9) (w 0x640a7c859016e 0x55e1d98a808033 0x1d74543833512e5 0x32920c0c7970ff6)) (q (w 0x14a20c2ca090036 0x1134422891302ca 0x10406041ad887e 0x61442a81ad0b62) (w 0x4441078cc90c76 0x604460805d023a 0x32bc11d8ca71136 0x1fec41b87bd0f2e)))) (q (q (q (w 0x1a4c4598653056e 0x242434c864112ea 0x6419688df0d36 0xa92020c7390fc6) (w 0x2dc42c821502e2 0x22cc15b87fb1ac2 0x6419688df0d26 0x2e2202ecccf0fc6)) (q (w 0xd4c0e4820b010e 0x144c08281e502b2 0xe3c30c8943032a 0x332c2c783050722) (w 0x17442a84570b5e 0x333c3fd87390082 0x237c34c8975056e 0x1063f18019065a))) (q (q (w 0xc5413082d31199 0x1fec0a782150542 0x1a4c34288b3056e 0x1f8c00c832d11be) (w 0x774489405d999e 0x25c5438845020b 0x1fec10a80350632 0xcb446f86930d0a)) (q (w 0x1e5c02087e30032 0xd20b8c14f00ba 0x6419687fb02fe 0x5c442a814f0fc6) (w 0x2094020805d0f2e 0xe74177862a8033 0x1c1c2fc871b0d3a 0x152201ac2bf0576))))) (q (q (q (q (w 0x1a6437389750b02 0x157401a83a10d26 0xb4c06e895f10c2 0xd642f87bd10ae) (w 0x21842ae89eb0c39 0x1a4c1ce837b0e22 0xdec6668825065a 0x20943428693073a)) (q (w 0x10619680b710b2 0x10418a80350631 0x1fec196885b0602 0x2dc42c882506be) (w 0xd2020cccf10be 0xc6442c885b0602 0x218201ac35f062a 0x33342c785d90e3e))) (q (q (w 0xe741bd861f0c3a 0x25d4349871100bb 0x217c01a86890d0a 0x30e442a403590b2) (w 0x2d6206ec4c909fe 0x156c54188550b1e 0x253464384c909fe 0xcd43ae85a5108a)) (q (w 0x2dc02080351276 0x333c00c87fb10be 0x37466c4035904a 0x357c01a40418032) (w 0x774298860a806b 0x18742f6891881bb 0x17bc30e414f8a52 0x2e445e68e4e82e3)))) (q (q (q (w 0xab407781490056 0x29447781d5038a 0xd601a820d0032 0x1e5c5438ae1166d) (w 0xabc66787fb006a 0x1d7201accd70eba 0x24ec19a894d0082 0x17441287fb065a)) (q (w 0x1c446b080b710b2 0x209434986d70df6 0x1a1432980348083 0x1ce41ce837b0082) (w 0x215441283a10582 0x211430f858f14aa 0xe741bd80190b4a 0x17e438b8975104a))) (q (q (w 0xe741bd861d0bb2 0x2dc42c855d104a 0x295442a40359ac2 0x1864512858f14ee) (w 0x17642648cd90b52 0x22ac4ba85f90bfa 0x157401a86970d32 0x646b080b710b2)) (q (w 0xd61b68dbe8033 0x178c6668a83144a 0x218402ec95f0083 0x2dc18085a90032) (w 0x24ea00ccccf1ac2 0x2dc180801900ba 0x6666785a91ac2 0x1761c58a3f0c35)))))) (q (q (q (q (q (w 0x13da052c2430de1 0x15c00240b783b2 0x14545a4879680af 0x47462d417f958a) (w 0x2b120c0c1bb037a 0x167c42e4185881e 0x18fc6ad41ad8032 0x24ec2b98c86835f)) (q (w 0x358400c885d065a 0x1e5c0b0809a8477 0x2a8c1b882a7012e 0x5863f18ccf04c2) (w 0xddc59f81731985 0x1a4c1ad873902c2 0x1a2c34284f10c6e 0x253c16983150d12))) (q (q (w 0x1f8c4128ccf0ff6 0x1e5c04b817e82c3 0x1eda0bfc1950a1e 0x5fc122c37916c6) (w 0x1a1418a82d30bae 0xdec1ce86930ca6 0x8544a1823b02c2 0x2fa442c884514c6)) (q (w 0x6b43f1859b0b3a 0x358400c885d0ff6 0x217469f8825199e 0x253a00ccccf0032) (w 0xb6c1048be91b2e 0x5fe61487f482c3 0xa9415382651701 0x132c26786aa835b)))) (q (q (q (w 0x103c21089be8477 0x92628985150902 0x99640489a71001 0x12c424b85c115dd) (w 0x1224173427d8d8e 0x134c29342838916 0xeac23e801c850f 0x1c8c49680df0962)) (q (w 0xef429386d70c2a 0x9fc17b8986803b 0x35c0a88241002e 0x37e0de81530742) (w 0xbde2888c010a25 0x2bcc1b8c1990da9 0x17121c4c22b0c26 0x8ac309838904da))) (q (q (w 0xe2c1c7800e8713 0x34ca1c4c2210712 0x3a1c4c38913ee 0xe721c6c3470696) (w 0x6342ba40df81be 0xe2409b813d0daa 0x21744978e468757 0x17445b6847b0bb2)) (q (w 0x261430888850bae 0x1e8443f8887065a 0x1d9c1c4831d0756 0xd34007438d871a) (w 0xe721c6c38d0692 0xe3c1b943ab913e 0xe2418e838d04d2 0xdc21e0c323071b))))) (q (q (q (q (w 0x361c1bc83c10456 0x2c121b8cd470712 0x9b4589822d0e5a 0x21fc1c4838d1a62) (w 0xcdc405437186e2 0x7fc1664389903e 0xcdc46f42018402 0xe3640388311112)) (q (w 0xfa150c2b70541 0x18d4536403f8482 0xa6614c861e8483 0xf0647b83651321) (w 0x34406980630109 0x2a5c0dd4063809a 0x1cf21e2c08908ae 0xfac35543d7856e))) (q (q (w 0x16c429384990836 0x21ac22485250b5e 0x45c3a2862f19ae 0x6e454d8091012a) (w 0x194c4ba89090376 0x1a4c34c869b0ed2 0x21043e8839f1976 0x1adc2d743f190e6)) (q (w 0x65c3e2851287f7 0x11764a084b2883b 0x5b2120c2411939 0x35d451544678096) (w 0x11de51a847688fb 0x124407980ed02d9 0x14454e835311fe 0x3b62bb83b1075e)))) (q (q (q (w 0x27fa245c13302d9 0xcd45d7452f839e 0x157e19b89a28a63 0x2b7a06ac0d50c5d) (w 0xc444b045678aba 0xcd420943119206 0xdcc0b98d348827 0x22740dd45759712)) (q (w 0x2e242ba817306f6 0x6bc00d4575856e 0x304292852707ca 0x190448482a5086a) (w 0x1a6434d88b30e46 0x1f5a00dc44b0d26 0x101a060c5c30b8e 0x110c08086b500c2))) (q (q (w 0xc62011c0231926 0x4060888061866a 0xad4044867506b5 0x1c8c01189e8835f) (w 0x8e15b83a10d26 0x11245b887050b61 0x1ea21f2c2b7012e 0x37b45a544079afa)) (q (w 0xc346b144438242 0x1fbc613896c8b03 0x21ec3d1876910be 0x1da4000885e8b53) (w 0x1f4443988510f46 0x38346448d2e8003 0x5cc6048d531ac2 0x17162ce859b1bb2))))))) (q (q (q (q (q (q (w 0xcf40088a090e51 0x9dc18683a10682 0xdb430f8599195a 0x102424a84170a26) (w 0x1a4c36b843d1426 0x194c1d183bb087e 0x6e45218ab114a6 0x383456884d31a72)) (q (w 0x13a40f08d531ac2 0x55c248829d0b4e 0x2cb4449861e8023 0x16842b58dd906da) (w 0x30220abc5370ab2 0xb7c2e281570022 0x31bc18f810b05ba 0xe40a18131063a))) (q (q (w 0x466a68de7027a 0x34bc1de8a431a75 0x5cc6a98d611c1a 0x16942d18dd91812) (w 0x50c09882dd05be 0x379c008813d036e 0x55e2118c328023 0xa36066828d04e1)) (q (w 0x171648c871d11f5 0x171429481cd13c5 0xe3c5cf45c58b4e 0x15ac0058b2d0bcf) (w 0x187a2f7cbcf0ada 0x18ee5aa861b9672 0x2c5a31fc3b30922 0x169431f89e311f6)))) (q (q (q (w 0xb7416f85ef0b8a 0xe40a1831f05ae 0x77a2e2cde70022 0x8f41c885bb0596) (w 0x179c296861f0bfe 0x278c3878593140a 0x4c400885c512ca 0xc7416b8de7027a)) (q (w 0x17161028e1c8023 0x392a2f7c01117f2 0x34e413086930332 0x18fe0de88e10ca6) (w 0xb2c31f80891b01 0x11b42dd42cb855e 0x57c4ef80530b26 0x6da029c25f07fe))) (q (q (w 0x182402982c70596 0x171411e857319c2 0xc7c08582d705be 0x17bc18e8011000e) (w 0x139454e814680a7 0x18244e0899882bf 0x14c0a08e450ae6 0x4418e82dd05be)) (q (w 0x29742058e2a80a7 0xb7416f81410d4e 0x375a163c0530022 0x57a165c0110332) (w 0x8f412b860d114e 0x184c1658b650522 0x1c16b82dd0332 0x6dc18e82c70022))))) (q (q (q (q (w 0x17fc5e785a68523 0x169a165cdc90c3a 0xb5c2cb823d164e 0x11b60298291053a) (w 0xb2c2368b751145 0x440298291053a 0xb2e30f82df063e 0x169c0af8b271af9)) (q (w 0xb2c1b68007114e 0x14c1638291053a 0x209a029c2dd0022 0x34746cf8653193e) (w 0xe7c68e879082bf 0x21a2148c69d0cb6 0x3732163cbd1188e 0xc74165c0070332))) (q (q (w 0x4616e801100a6 0x55218fc4250c3d 0x6e43d041558c9a 0x11b634e865b11be) (w 0x91a2e2c6531979 0x260c640424787ce 0x45425a45ef849a 0x14b231fc4d30c27)) (q (w 0x44194464388c6 0x19d630b85ba8cbf 0x19e62e8825304b6 0x2c4c39082510ce9) (w 0x313c4a78c830cf2 0x17442cf859b02c2 0xb7c5f487cb13e6 0x2a6442946758b3a)))) (q (q (q (w 0x5345b68c211416 0x17644118675108e 0x34fc4a7837b0ba2 0xb7c2ce8be90b3e) (w 0x35240cc8dfe8ceb 0x19d43ad834b0a6a 0x5842b18d3f1906 0x167c2cd859d17d2)) (q (w 0xec01c89f68ac7 0xce0198dac8077 0x19d66c3828b01e1 0x388a33cc4d71235) (w 0xa2c2f7468998fa 0x3c40f945ef93fa 0x279c3ab40f198be 0x22ac349839d1066))) (q (q (w 0x28b235ac6550ca6 0x361c07986751956 0x17bc59e4675801a 0x17be16f83250656) (w 0x3dc4c2855513dd 0x2433a832b0bde 0x36dc195467585be 0xe3c00546b785be)) (q (w 0xc9412685d1060e 0x187a363c2df0656 0x1bc662f86e39bb6 0xc1c195824d0d8e) (w 0x340416f83250ba2 0x1adc19585ef0cea 0x310c11a46b785be 0x81c1858ced1782)))))) (q (q (q (q (q (w 0x27f46ff81f2840f 0x1adc33a813d032a 0x21c23080d0846b 0x5640ae89030026) (w 0x8046a482b71a26 0x1eec3e585a5036e 0x1ed436a86a903ee 0x19d40a3810b05be)) (q (w 0x158c35b837b0332 0x1a3c4134013846a 0x2464186873b0f32 0x6dc2d3843d08c2) (w 0x282c25e805b1c06 0x1a405c8301145a 0x158c1bd810b00e2 0x1adc00982df046a))) (q (q (w 0x16946dd81b68027 0x1ed436a86a90f76 0x19d42b181730026 0x8d41bd86b70216) (w 0xd3402d89b68027 0x2644338820d1626 0x1e44710873280d3 0x118448c830d00d2)) (q (w 0x42c0a384bd087a 0x1a41a582ca80d3 0x169c51687cb1902 0x1cc1368301036e) (w 0x27f413081f300d6 0xe3c1bd86750026 0x81c11a85630d6e 0x1a244fe401385be)))) (q (q (q (w 0x1a4c32981b902e6 0x2c4c196834b0736 0x1e543dd82b7044e 0x6dc42788231906) (w 0x81c00985a30b42 0xdec085867505be 0x8d42b186b7071e 0x1a66548e468027)) (q (w 0x1a4c26b892d1236 0xadc1a6839b10a6 0x320c3ca875b108a 0x51e196884f1046) (w 0x246c36884b310c1 0x2ac4412415988da 0x5640aec7910eae 0x10f41a68919183e))) (q (q (w 0x11ec2ec850f0016 0x28b42e887cb02e6 0x51c2d083010f12 0xec00382df036e) (w 0xee630832d0066 0x17641a6867910a5 0x245c641875b108a 0xec14e85a51782)) (q (w 0x4c40a1832d060a 0xe3c11a801318c2 0x42c2b182df06f6 0x35d442940138d6e) (w 0xc1c6408a2b069a 0x245c3ca875b108a 0xa7413485a51782 0x2cf40b98c5f05be))))) (q (q (q (q (w 0x4f40a1813118c2 0x1adc009806f01e2 0xb7c102894e8077 0xd746558c66828f) (w 0xa3c5f6415993ca 0xec0a38159129e 0x317c0788c610262 0xb7c35b801300de)) (q (w 0xee0dc87908027 0x101a0a3c65b08da 0x13945c187e7164a 0x108430f4159876a) (w 0x440ac42018a2a 0x17c430e415985ba 0x2cf4557837505ae 0x5642488512840f))) (q (q (w 0xb745578201040e 0x1da20accb3d06ea 0x169c5218e25069e 0x332100c42d077a) (w 0xf1414a8745008e 0x10e42c784290b32 0xadc288861f0876 0x34bc2d28d39036e)) (q (w 0x30240c581730402 0xed42488d61032a 0x6640cb81f50022 0x8066a9888502b2) (w 0x53e4f1814f162d 0x33ac0db80011a71 0x8042a185a30b42 0x17cc0ac8195061e)))) (q (q (q (w 0x2d540a7886b076a 0x12442d48d2f0b3a 0x2c5a000c27505ba 0x53e1da89e30a2e) (w 0xca4075802d02d9 0x441a78a9d09d2 0x103c21d81c8805b 0x449081951466)) (q (w 0x1244008814f005a 0x2eea000c27505ba 0x80613a82dd0922 0x4103c5a1162d) (w 0x15dc30040018402 0x78439080d08403 0x8042008a9d0c06 0x1d142308047144a))) (q (q (w 0xf242ba8089010e 0x65c0ca86b11812 0x6dc3db88851a72 0x2c5c2d28a5d0b3a) (w 0x9d40a783b509d2 0x340a000c2070002 0x132461384d70b72 0x192c31b869301be)) (q (w 0x40c3458685110a 0x85469c83350202 0x21cc42087d1100e 0x30247068113011e) (w 0x16745964201836e 0x81e0e680010762 0x1da43a2832d18d5 0x13446fa88af0a16)))))))) (q (q (q (q (q (q (q (w 0x10e40db852910d6 0x14444dd86b10b4a 0x176425584a5094e 0x73452e8885144a) (w 0x12b410388891a72 0x81e13a85a11aa6 0x2d7451784a5162d 0xa3e55d8b36846b)) (q (w 0x29d214ac19516d5 0xc2e26883371576 0x12437489c704bd 0x1da42c486550696) (w 0x25c4b687d30376 0xef40b981951812 0x220413a8d2f1bb2 0xb9a1cdc009000e))) (q (q (w 0x1cc3db83c58dba 0x2b143e287a7080f 0x101a236c999032a 0x101e28985150f8a) (w 0x6641b78bfb04e1 0x8245e544ab880e 0x253c1818b208a2f 0xc0e25585170c3a)) (q (w 0xb4454e84f30399 0x167c23645639a5e 0x138c60545a984ea 0x346c4358b5d0b73) (w 0x34f4086858d0d7e 0x27543a28481056a 0x504478808717ca 0x18644c68e268c03)))) (q (q (q (w 0x102c4358b17046a 0x376400386a700ce 0x6dc44088890c02 0x167420e8d2f0b36) (w 0x56469c837b0b3e 0x180613a81950b52 0x2c2c4788c6f049d 0x33841a6898d1332)) (q (w 0xe2c1c78bb50c02 0x9d40ca85a902b2 0x93e2ce859b0b3e 0x229c1948c630d61) (w 0x33841a684e50972 0x10740ac838f176a 0x144c13a8b1d0b3e 0x101e20387a68973))) (q (q (w 0x9d42cf841d0972 0x145c6918bb48973 0x98427981330e8a 0xa941538769056a) (w 0x16a640382150202 0x1f9c5da8ddd1635 0xc82300cb1d19c2 0x180c1c7836d18c6)) (q (w 0x13942c98a050c3e 0x13c42d48e1b0c02 0x1ac432a86571222 0x62c0cc81bb0212) (w 0x354c58e84b902e6 0x25c13a841d0b36 0x1674697824f1812 0x12e669c859f036e))))) (q (q (q (q (w 0x20722d4c1990d61 0x166c25c83b1131a 0x33c472144b98b3a 0x48449146019bba) (w 0x1834403832d042a 0xebc1d885710002 0x25c13a841d0c02 0x167c0db824f1812)) (q (w 0x34bc25c8d61077a 0x18062cd8d530b3a 0x18044c68b0b1c85 0x9d425c8d61077a) (w 0x302404b859b1aa6 0x6dc2ce8d2f049e 0x43c72144b98b3e 0xec458b410f96ba))) (q (q (w 0x302404b810f075e 0x12e42cf81b7049e 0x16746978d61077a 0xe6a087c59b1aa6) (w 0x21ac2688067044a 0x16d42db8bb50a52 0x1864403838b071e 0x43c11a8e330c3a)) (q (w 0x354c13a8d61077a 0x93c60480970b36 0x167c0db859d1a5e 0x28ba087c4b91112) (w 0x34a1cdcb5d12fe 0x21401e80b303c2 0x9c4194897704b2 0x1c1028535044a)))) (q (q (q (w 0x16541388bf081a7 0x1c2ce80d30b76 0x34c2db89be81a7 0x1f9c47a84e307fa) (w 0x93c13a8143079a 0xe6c1d883af0b3e 0x19c25c859d021e 0x16e443588890b36)) (q (w 0x12e41cd83af0762 0x1da2069c10f0b3a 0x66465d86b111ce 0xdec3d38d3902e6) (w 0x167c20e83030956 0xebc1278c0904ea 0x167425c810f0736 0x24e2069c0d3100e))) (q (q (w 0x239c00c410f9c1e 0xebc08881210ed2 0x15ac1c6424f861e 0x34c44285370ab2) (w 0x1a4c6a983cf061e 0x43c329820d042a 0x34c1278885037a 0xc0e26888bc821f)) (q (w 0x152469c858b0541 0x2224280860d0ab6 0x195c2ec84f10606 0xbb433f8a75144a) (w 0x1ba418c831b065a 0x210413a835f1222 0x5406988851102 0xf3e4558215075e)))))) (q (q (q (q (q (w 0x21ac1e786551559 0x12b41008b0b19ae 0xa74127830f0366 0x16846a9808f04ea) (w 0x34bc1d880890e8a 0x20c2100c10f012e 0x644738e0d0206 0x16846a982150402)) (q (w 0x221408780971a5e 0x43e18783af01a6 0x80613482a9163d 0x145c5da859900b9) (w 0x11c4334405d97e6 0x9a41d78201010a 0x17462e82018552 0x103c0458745008e))) (q (q (w 0x1c06985a51a5e 0x6dc18781b3075e 0x1760438275021e 0x284023818b0401) (w 0xdec3a2837506e6 0xcd46508d8505a6 0x34c4428d390826 0x1a4c13a81b3000e)) (q (w 0x383408881bd0ca6 0x239c02e85a51a5e 0x11e08781b7075e 0x1765ba85170b31) (w 0x11e18780470031 0x43c0db83af1775 0x2402384ad0922 0x16145fb40478762)))) (q (q (q (w 0x83411882a11aa6 0x25d406988851102 0x32cc3b4410f89e2 0x806444832d068a) (w 0x42c043804b0079 0x28ac0dc81bb0ed2 0x80446f86930ca6 0x337a100c0d3110a)) (q (w 0x34a40dc81bb0232 0x80408786990cae 0x221443988410fa2 0x6da087c88901a6) (w 0x5cc08782018b4a 0x32d428983c90f06 0x12440008d39162e 0xec41d780091ac2))) (q (q (w 0x613a8047100e 0x354c0508bd50e89 0x221411585a3007a 0x1562087c14301a6) (w 0x6dc6fa8d530462 0x21ac69c8345021e 0x139427183ff1112 0x1f9c5c18e0d0992)) (q (w 0x41e6814311ce 0x221429b8047100e 0x612000c3af01a6 0x1c09e81c9015e) (w 0x8241734047832a 0x2400387b704e2 0x2f747188512821f 0x11c3d3810f015a))))) (q (q (q (q (w 0xec400087a3032a 0x60048275075e 0x11e0048cf10a25 0x194c3498a010739) (w 0x5cc0ca8c0914ea 0x222469c8337008e 0x40698b2d00ba 0x11e13a8d61100e)) (q (w 0xe3c1b78bf31769 0x300c127c61f030b 0x30245548745137e 0x37644cc840302e6) (w 0x224c2488afd1a5e 0x9d402383b3039a 0x2400380d3110a 0x34e46a28c08808f))) (q (q (w 0x224c2488d2f1332 0x221413a83b3039a 0xf3e6b0800901a6 0x654087c10f0f4d) (w 0x2408743ff8012 0x194c349838c821f 0x3024087817314ea 0x6dc1e78b2d07fe)) (q (w 0x221413a8d61008e 0x11e403800101a6 0x263434985c50981 0x1204517838d07a6) (w 0x34c44283b5165a 0x30240db80470002 0x10f2087c27507fe 0x1d1423083d30812)))) (q (q (q (w 0x21c04b80891a5e 0x1dc430f43cf8766 0x104e13a8d390aea 0x34e41c68d8b0ae9) (w 0x1a4c069888504ea 0x43c1e781bb0ca6 0x30240db80470012 0x43e0b9827507fe)) (q (w 0xed41e784210825 0x43c28985150902 0x9d40db83ff1812 0x400480d3110a) (w 0xb040c3410f808e 0x316c34e84db073e 0x258c57486bb0d7e 0x112443988410fa2))) (q (q (w 0x104e5338744871b 0xaac154838d0116 0xe44595878310d6 0xdd42f88bb506f6) (w 0xecc00a8b0f18f6 0x108c20f84030822 0x186400487a704d2 0x2f746978c091a72)) (q (w 0x14543d389150842 0x11c00480d3110a 0x26d2134c275021e 0x6ec15f82bb022e) (w 0x1a7432d83a10372 0x31242ec85f90e36 0x222419b85a30c3a 0x1f44175838b163a))))))) (q (q (q (q (q (q (w 0x34c44288731082 0x5cc0878807002a 0x34e413a81951812 0x387c1f842bf9a5e) (w 0x18740c2c37b030a 0x22142f882eb82e6 0xecc087880701a6 0x34e413a81951812)) (q (w 0xe3613482bf1a5e 0x3343828cdd0e89 0x163c21484250b56 0x35dc156836f0c3e) (w 0x95c2ff825d098a 0x22142ad8a850afa 0x95e2d18173000e 0x104a063c0c70b5d))) (q (q (w 0x21ac22480c70582 0x10a42128ddb14e2 0x187c15582a90b1e 0x95c0c280071642) (w 0x34bc15f838d05d6 0x201c00080d3110a 0x62c0b9810f008e 0x9d413481951812)) (q (w 0x31e08785a51a72 0x31c1da84811775 0x11e0008047021e 0x3582063c14316f1) (w 0x1872063c0c7040e 0xecc2f889bf006a 0x2ed201acbc905ae 0xb5c01a834d0bce)))) (q (q (q (w 0x1c0a18bc91c4a 0xc8a01ac275008e 0xe2c16b8621060e 0x30245548745049e) (w 0x2bf40b981950806 0xecc01a8dd91126 0x2400380d3110a 0x34bc023822b04ea)) (q (w 0x12042f240358b4a 0x2406983b5145e 0xd601a85a50002 0x8c41ea857f0651) (w 0x43e0a185a70d42 0xdb40c2c0970ae9 0x224c0ca861f1812 0x14dc697810f1bb2))) (q (q (w 0x2400380d3110a 0xd40db8275008e 0x165c651410f9a72 0x187430f8c690c06) (w 0x30241e7857506da 0x50c0ca8511088e 0x43c0e689150812 0x9d402380d3110a)) (q (w 0x43e69c8035036e 0x28bc56284151811 0x221413a8d2f081e 0xed401a81b7000e) (w 0x34c000810f1a72 0x11c08783b5018e 0x1ac2000c0d30002 0x82c1bc40359c12))))) (q (q (q (q (w 0x14544538073144a 0x34c023c1990a26 0x9d4000829d006a 0x31cc25d8bce818f) (w 0x16842b68227077e 0x43e1a68205164e 0x31c0878a5d0b4d 0x14dc01a81991afa)) (q (w 0xa7400080d304ea 0x1e9c135826e806b 0x107435840c7801a 0xa740008275018e) (w 0x65c2d44035806a 0x43e5c288de818f 0x413a80c70069 0x81e4538b2c806b))) (q (q (w 0xf2c28988a712fd 0x14c1058a24849f 0x14540368bc70652 0x8842d287eb114e) (w 0x2d41368d7d06f2 0x6dc00080c701a6 0x61a029c275006a 0x12dc70a86d109be)) (q (w 0xef45c58c090242 0x168c6a982ab0552 0x358423d80d3110a 0x201c1bd837911aa) (w 0x31ec5da80f31c5e 0xd40db8375071e 0x34bc358851301f2 0x14c2078423083e)))) (q (q (q (w 0x9d400080c70a2a 0x3e463d84870be2 0x31c02986b10a26 0x328201ac2750002) (w 0x21ac7068ab70cb2 0x24541da814f01da 0x17c47178807006a 0x3584079848708f6)) (q (w 0x31ec5da837b11aa 0x144c07c8375071e 0x406380530d62 0x224c30c403584ea) (w 0x23540698035144a 0x402986b104ea 0x224c0a740019a72 0xd630e85ed0c3e))) (q (q (w 0x2dc2029c5ed0c39 0x68c02b40c7812e 0x380405f80db023e 0x309202bca9b0116) (w 0x149c6a984c916c2 0x194c48686d7174e 0x219c2568b4b0cae 0xc8a069c0010c22)) (q (w 0x13944e040db8cbe 0x352416587eb114e 0x94430686091c16 0xd3406d822118c6) (w 0x4308838f18fe 0x38a20a7c2750716 0x11c58b8513046a 0x61e353840b0332)))))) (q (q (q (q (q (w 0x166c43f8b311c31 0x61c43384d100ce 0x53c441837b1ac2 0x43088d2f000e) (w 0x30220c3c2751a72 0x2f3c0a0855b07ca 0x93c639822710fe 0x1f2443780670b36)) (q (w 0xe2c1c78c7f107a 0x1844003814f1106 0x9d469c81990002 0x2d7424085b88347) (w 0x68c43380470a26 0x43088d2f030e 0x9d40cc81b7029e 0x2bea0d1c27514ba))) (q (q (w 0x3794349891b125a 0x42c0a1839d1ac2 0x8947068329068a 0xdec0d181ff0a6a) (w 0xe2c1c78c7f1a72 0x4308814f1106 0x7220d1c2751c16 0x29740c34227815e)) (q (w 0x1204289418784ea 0x138c0338866846b 0x23d41db84010ab2 0x34bc18e8c091926) (w 0x1b42068379185a 0x14541da840300e6 0x14dc0c38235114e 0x93412c825b036e)))) (q (q (q (w 0xcb41ce86930e46 0xe2c1c78c7f0346 0xdec69c814f1106 0x66400380010c22) (w 0x89c6ec424f84ea 0x12cc604810b032a 0x37944f385c11c8e 0x430882751ac2)) (q (w 0x10ec4be42519c1a 0xcac1b685150492 0x93c0ff82510286 0x1a4c34b892d1156) (w 0xd2c12c824d073a 0xdec70581a3065a 0xe2c1c78c7f1a72 0x18440a7888304ea))) (q (q (w 0x2f5c69741a38002 0x354c2d28bf30aba 0x34e45e485a306d6 0x31fc0d1814f1106) (w 0xe2c0008611071e 0x8d40cd424984ea 0x9243808199114e 0xd141ce869912ea)) (q (w 0x53c4418d3906f6 0xe3c63f8221024e 0x167c43f82750716 0x49e00086110346) (w 0x49c3b2813514bd 0xe3c63f81a30442 0x9d41c580010c22 0x14d44ab81fe824f))))) (q (q (q (q (w 0x31fc1a58127030e 0xe2c0008611071e 0x3554697413584ea 0x30240ca895b0b46) (w 0x12c42598e470216 0xe742e08693125a 0x38346f283451236 0xdec0938d61026a)) (q (w 0x53c44182751a72 0x49e0d180010c22 0x213416881cd18c9 0x168c6a941358a52) (w 0x309409a83bd029f 0x12cc25b88830992 0x345c08a85c70182 0x1a4c496814d1ac2))) (q (q (w 0x49c4018335073a 0x34e41bd80010c22 0x2cac26d88668183 0x2d428a840f0822) (w 0x32ec10c817318b6 0x2c3c14a8c090202 0x21bc2648a1511aa 0xe3c63f883d0f92)) (q (w 0xe7434986850716 0x1dfc0938803066a 0xdec00086110722 0x16942d18d531a72) (w 0x77a0c3c0c104ea 0x23ec587846b052a 0x13ac29588d5142a 0x61c61c886714e2)))) (q (q (q (w 0x167c2d2887f1a5e 0xe2c1c78c7f0b46 0xe7434d8909029a 0xe440938803066a) (w 0x34e41bd80010c22 0x21fa0c3c0c104ea 0x13242ae88671816 0x246c2fc8989043a)) (q (w 0x8d431385c30cd6 0x5dc0ba89b3003e 0x32ec08881bd02e6 0xb9c14a8c090202) (w 0x3040c3888311aa 0x8dc41e87c9053a 0x194c1c5838f18fe 0x1a5c45586930d0a))) (q (q (w 0x49c4018335073a 0x430883910efe 0x30613a8d3906f6 0x34746a985a11099) (w 0x30240808111042a 0x3040db868508da 0xcd41ce86930ca6 0x34e41bd81271006)) (q (w 0x306000861104ea 0x1ab2080c46d1811 0x266456287c517d6 0x8a0bbc19507fe) (w 0x2f3c697887f076e 0x156c6a985a10b36 0x23cc2fe820d042a 0x1a4c34b86851156))))))))) (q (q (q (q (q (q (q (w 0x1f2448d839d0b86 0x200c19b837b107a 0x34e40008611024e 0x8c0bb8c088047) (w 0x9d4093838b036e 0x34bc68d88668047 0x256c043874103a6 0x42c0e48dfb0386)) (q (w 0x170c34989b30e46 0x1d941bd891b073a 0x100c0ca80230182 0x49c4018337158a) (w 0x9d469c80010c22 0x29dc2cf8598830f 0x66e1c784ed0c32 0x18bc07f8075034d))) (q (q (w 0x356c323863118b6 0x219c293852307ce 0x4842fe80190336 0x22ac484811d022e) (w 0x1a6c60489b30ca2 0x17742ed86950d2e 0xe740c385d90b86 0x220c19b80231236)) (q (w 0xdec41e87c910de 0x8dc1c8877f1a72 0x9d41c5838f18fe 0x3043b281271006) (w 0x122a011c0010c22 0x81c46a87010212 0x167c47d857704ba 0xe4427988ff0b46)))) (q (q (q (w 0xe2c1c78c7f06a6 0x302423d892080eb 0x24b409084030962 0x112436b8a391492) (w 0x169469783bd1872 0x168c2cf8d5310fe 0x1d46b081271006 0x184406087650046)) (q (w 0x240a07fc2750002 0x16ec0908097055e 0x2bf40bb841f1812 0x182454e84f90c2e) (w 0x200c69c837b0c1a 0x35842b181b7024e 0x31fc1a9857311fe 0x1d9413a838b071e))) (q (q (w 0x61e00086110182 0x27420d1c0ff0046 0x356c4a281811a42 0x5dc2938c0908a6) (w 0x146c28e86531212 0x32744a886930d36 0x6dc0d1887f056e 0x20f43e4886f01fe)) (q (w 0x1dfc69c838b06f6 0x49c40182750722 0x34da07fc0010c22 0x18ca0d1c2b50112) (w 0x48421683bd0116 0x6dc03a8d61026a 0x74c21f8c090346 0x14ac29487411aa6))))) (q (q (q (q (w 0x219c27f80dd16c2 0xdec011835301fe 0xe2c1c78c7f1a72 0x1d94093880304ea) (w 0x8e00086110182 0x306a06ec3bd1c65 0x1d42f883b10736 0x10b406e80190336)) (q (w 0x49c40182750716 0x430880c10eca 0x37601184c90a52 0xb0444183370acd) (w 0x117c43f859915b2 0x37442689c908b6 0x34e41c78529087e 0x1324093880304ea))) (q (q (w 0x430887410046 0x1aac228852481bb 0x194c48481811ab6 0x13641ce86930d36) (w 0x34a07fc33709ba 0xb0443f85630896 0x1d46b081211206 0x37443380ff1106)) (q (w 0x20f43e4886f0e82 0xe3c63f8d3906f6 0x9d41c8877f0716 0x3043b281271006) (w 0x37601180010c22 0x21fc5a2844f0475 0x20f43e4886f0b3e 0xb445a2887e826b)))) (q (q (q (w 0x4d429280d31ab6 0x1a4c36b839d065e 0x4845a589030ca6 0x21bc03a8d61099e) (w 0x34e41bd883d0f92 0x1dfc1c5838f18fe 0x49c40182750722 0x8c26480c10eca)) (q (w 0x34e000861110ce 0x213443f83c7009d 0x110422783b5087e 0x1aac11a85250822) (w 0x6ec0c081731ab6 0x1a4c34d86531212 0x137426c839d0032 0x34c441833709a2))) (q (q (w 0x20f43e4886f10ce 0xe443bf8d3906f6 0x8c26481271006 0x4308838f18fe) (w 0x1d9466b82750716 0x13e00086110182 0x13e02780dd029d 0x1844069c5a51099)) (q (w 0x35411d40dd8002 0x10c41d984110922 0x15dc43f8b2d0892 0x35841de8b5f0ae6) (w 0x20f43e4886f00ea 0x200c1c5838f18fe 0x13240608765024e 0x24404a82750046)))))) (q (q (q (q (q (w 0x4308804f01ba 0x112414083ec80eb 0x3542cf887e81ab 0x1a6434d89751212) (w 0xcdc26e84d9073a 0x21bc6a980751106 0x200c69c837b107a 0x184406e8023024e)) (q (w 0x34a03ac5a30002 0x219c66b87410116 0x3043b2804f00ea 0x7fa027c0010c22) (w 0x1d60e481250256 0x144c07c82ab06f1 0x2d403a80ad0e02 0x31fc0278c09032a))) (q (q (w 0x1d94093838b071e 0x9d400086110182 0x67c2ee82fa809f 0x220c0dd80bf04f6) (w 0x1a645b086530c82 0xc4c6a986930d2e 0xe7c4b089910622 0xad468980890346)) (q (w 0x5dc21f87411812 0xdec437852919ae 0x49c40182370efe 0x8c264804f036e) (w 0xe3c63f80c10eca 0x9d41c88d390716 0x3fa03ac0010c22 0x1f2443781010112)))) (q (q (q (w 0x13c0db877f107a 0x49c401807510ce 0x430883910046 0x2fe13a8d3906f6) (w 0x65409781d10385 0x13c20e840681a7 0x149206ac275024e 0x147412a808519fe)) (q (w 0x42c4a2884d0822 0x27443808087012e 0x65c0cc81bb0372 0x20f43e4886f02e6) (w 0x6dc09388030efe 0x31fc0268391009e 0x1d9413a838b071e 0x35400086110182))) (q (q (w 0x2fc3a080d31812 0x1a4c34d86531212 0x137426c839d0032 0x200c1bd833709a2) (w 0x8c03a8867024e 0x9d469c80c10eca 0x348a026c0010c22 0x1c040f181090266)) (q (w 0x39c103817711aa 0x61c47d857704ba 0x13c03a812711fe 0x220c5b083530722) (w 0xe2c1c78c7f009a 0x1844060876504ea 0x21601184c90002 0x424075819706f1))))) (q (q (q (q (w 0x17b43078b2c817f 0x78a069c3b10766 0xd4c691816b08da 0x34bc04b807a81ab) (w 0x10440e68c090d4a 0x1f2443783b502ee 0x6dc401837b107a 0x219c6b084cb099e)) (q (w 0x34c05f80d50216 0x134441808504de 0x132469c804f00ea 0x49c06087650046) (w 0xe441c5838f18fe 0x37613a80010c22 0x103423080c51aa1 0x2bf458b89bb03c6))) (q (q (w 0x3b402880e702ee 0x35406e83af0aee 0x21413780d3017e 0x1d4026888306a6) (w 0x8c264804f024e 0xe3c63f80c10eca 0x184413a83910716 0x4f40e440238002)) (q (w 0x2b02026c195015a 0x6e47068655068a 0xc1c190810b0262 0x5c430e88830bb2) (w 0x8ac0ca8c0902e6 0x8244a78bc91ac2 0xdd40cc81970e02 0x430882750046)))) (q (q (q (w 0x37941a28aca809f 0x5cc00086111c1a 0x358413a81951812 0x8941a5832080eb) (w 0x1c041b986e30262 0x2161ba8199032e 0x2fe13a80231af1 0x253c6ea80751105)) (q (w 0x2fc10282251c5e 0x6640cb870106e6 0x8c027808506ea 0x2fe13a80010c22) (w 0x3060a881a50739 0x309419680c59426 0x1b5c01a80db10ce 0x194c44186490d26))) (q (q (w 0x6e46b080750caa 0x2fc0858143006e 0x1dfc02780851c1a 0x62c0cc87011812) (w 0xdd40b98197032a 0x9d401180010c22 0x220c03a8158809f 0x184413a81430022)) (q (w 0x4602780230002 0x216011815904e9 0x21403a85cd0c39 0x8c00086111106) (w 0x4413a804f05ae 0xed427287e68023 0x8941a680da817f 0x14c5cf80be81a7))))))) (q (q (q (q (q (q (w 0x356c19e821e817f 0x1b5c1f08a130182 0x290c52986490d26 0x219c61286550ca6) (w 0x358401a81131456 0x34c63f8277017e 0x6540c58c090efe 0x3834008815902e6)) (q (w 0x184441e87c910de 0x13c16b80230002 0x2e7c016401184ea 0x36c7128c7f0462) (w 0x1c16b805301a6 0x10c0f1402d8262 0x355c4d7816d02d6 0x1844196802d0c3a))) (q (q (w 0x13c16b80230002 0x9d427480110262 0x1d0402180cc80a7 0xabc05d8087087e) (w 0x1b641d081bb0a4e 0x10a469286970caa 0x430888830c3e 0xb205dc0070046)) (q (w 0x14c05d802d869e 0x8c000861110ce 0x13c04281730022 0x14e0d9827509d2) (w 0x21fc6a982c10df9 0x1d0451789c90b42 0x176410589af1106 0xd466b88930b1e)))) (q (q (q (w 0x1844029861f0c3a 0x13c16b80230002 0x1442029c01104ea 0x14a41058a2f0872) (w 0x187c30e803514ee 0x14c264804f0046 0x134401688828177 0x9d402980bb10ce)) (q (w 0x13c01180010c22 0x1732016cd610022 0x14d430e8c7f017e 0x2140ca8c09005a) (w 0x430880110262 0x9d402782d70046 0x1c040cc81588023 0x9d402782dd0022))) (q (q (w 0x34e401180010c22 0x129c51e8de28023 0x220a016c52b0a5a 0x13e70689d3051e) (w 0x200c26484ed09d6 0x430881730022 0x14e13a81951812 0x11ac2328481145d)) (q (w 0x13041e98a2e810b 0x1204605805c8177 0x2140ef81330176 0x440298a770a52) (w 0x664380818b032a 0xb413a861f032e 0x430880230c3a 0x2724160887e805b))))) (q (q (q (q (w 0x335c51d83a10e82 0x194c03a83370d26 0x224c53a8883145e 0xb46b080351382) (w 0x65c0b980111006 0x65460480010c22 0x8c30e82750c3e 0xd602e8274805b)) (q (w 0x383461283350189 0x1a4c36b80350ac6 0x1954329842d0c92 0x48453a8a2f1106) (w 0x35844e088930616 0x65c0b980111006 0x654604818b0efe 0x8c30e82750c3e))) (q (q (w 0x4308802d10ce 0x13bc273804e806b 0x5cc00888030992 0x65460480010c22) (w 0x119a027c03504ea 0x262418387650266 0x14e2ec88830be2 0x167c1968877036d)) (q (w 0x4440188e70fb6 0x184424083b50b36 0x42c23340758002 0x196c59b81b90eca) (w 0x17c402983070e36 0x12041da804f00ea 0x200c2ce8d2f1c82 0x66438081730022)))) (q (q (q (w 0x187c0ca8c09032e 0x62c011861d01d2 0x1844016886704ea 0x4402e80350002) (w 0xd613a80230c3e 0x33c066804303c1 0xb0454b8a9a809f 0x284154804e80a7)) (q (w 0x34bc22480530e82 0x21fc1b9894f0b4a 0xd42cb84250b26 0x10a4587802d10ce) (w 0x8c30f861d0b1e 0x66438081730022 0x4308818b032e 0xb613a81951812))) (q (q (w 0x144c1ba80f90789 0x440118275005a 0x60008611105a 0x381a008c06f01e1) (w 0x28b418081f7045a 0x2d8a011c0010e5a 0xc94011801106de 0xb60008c611626)) (q (w 0x8c016819913f9 0x46308b13064a 0x1aa41d587b48047 0x5cc1bd81950332) (w 0x1ad40348832805b 0x2efc3ab8825069a 0x194c4938693073a 0xd619681b90caa)))))) (q (q (q (q (q (w 0x24b44558e2d0bf5 0x1e94349869709ae 0x1e5c3c8834d073a 0xe3c01a874b177a) (w 0x8c000837b065a 0xb40a18131027a 0x27f417e8d8702e6 0x8c196800118be)) (q (w 0x32ac576402d8216 0xd600080070412 0x2e8422682c11995 0x14a40278c1f02ba) (w 0x16641d784250a12 0x62c1b8861f0852 0x1f2c2cf801308f6 0x9c41548985145a))) (q (q (w 0xcc0038023065a 0x5cc09e81310002 0x2794016814306de 0x2fb2029c1310046) (w 0xd402980d31bb6 0xd6016800106de 0x1d1a029ca930f31 0x11244b188bb0116)) (q (w 0x209c48d886c80bb 0x13c60f805300ba 0x108c20f85090a52 0xdc4201840f075e) (w 0x167c00985d90a2a 0x1f2c4af85a30b4a 0xaa44c283910ba2 0xd459e87b706f6)))) (q (q (q (w 0xcc0a18131027a 0x8c1968001000e 0x19d40f94033805a 0xb4000803304da) (w 0xd434487b6806b 0xcc008802d06de 0x2d8c0f940358002 0xd2c1b78035026e)) (q (w 0x44182828b1902 0x8c000802d0066 0x2c1c786f08023 0x65c6c68a6303e2) (w 0x27dc12685ef0332 0x4601180010022 0x8e0008db712bd 0x17642eb8c5313cd))) (q (q (w 0x42c6218555005b 0xd140a08d9b199e 0xc940968de11ad2 0x419180231ace) (w 0xb42e840338022 0xd140198301005b 0x37840118d671b36 0x42c0a0812d199e)) (q (w 0x46b48323064a 0x36dc57640238022 0x8c000824d06ba 0x292019c14d0be6) (w 0xd625085e11962 0xe840a888db06fe 0x16f440c87c9073a 0x14e1ef8d690002))))) (q (q (q (q (w 0x54413f82f90069 0x18543d7839d0742 0x17ec6b985fd00a6 0x24b434e864d0e22) (w 0x35a400085bd0da2 0x31c4259403587be 0x64c61f803500a7 0x4f4011832d03ee)) (q (w 0xcac0a08ccf026e 0x150c00880010066 0x504667802d0602 0x400880330656) (w 0x3012016c023065a 0xcac126835d0bd6 0xb2019c0230002 0xcc08581411b36))) (q (q (w 0xb62f98011029a 0x14aa019cd6b1be5 0x1344019403583a6 0x1ea2019c5f3199e) (w 0x37442448b4f14ca 0x426480350066 0x155c180405d825a 0x175a034cb6d0912)) (q (w 0x1742037c0011b6e 0x1c442fd85d91b6e 0x174011832d125a 0xb46f0812d0656) (w 0x80a03ac0010022 0x17cc1188c1d1196 0x273a042c12d0656 0x1a7411583a10b3a)))) (q (q (w 0x2c438d81f103a2 0x17645ef85fb0ac2 0xc046d785d1077a 0x123c03a84b1010a) (w 0x1a4667806f08f6 0xd2c096832b00ba 0x46b4802d1bc2 0xb6011832d0022)) (q (w 0xd242f18b331b29 0x8c0168d67069a 0x12011c0110002 0x5c0d087af101a) (w 0x5441b28059005b 0xe740de80d702a6 0x1b4434e865b0c9a 0x1760898a210966))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,242),(2,163425615864559321056148537350),(5,98967590600839),(7,1080962878159519856),(8,12550856882),(9,133603213631566),(12,14362787926),(13,436939176444021644564850537494545839562766),(14,155185875094005305429377127046689518272535),(17,12282380447),(18,846849518089030855946956030024),(20,123707608793247),(22,3772679232494424118425318567526409),(25,1008923976758403161),(26,123709554942105),(29,1288116359141736470),(31,9740205157030922625030),(32,1121529913985687731),(35,136355549503627),(38,842273747377578119),(39,4543774787472882829970784222544007),(41,1540315740862341142),(43,3189376805062066332831583849902155996778979345),(45,9150666050926625734753),(46,460540294192295783837110362137),(48,11437274089914821189654),(49,4219246330294658387534535309074577),(50,100617260548153),(51,9150620989088540336225),(52,1094492918897762454),(59,3735528645998027023593271840337698645522653198),(61,67128042189048957772431842428108062734),(64,39216363952735839507381492535377657994),(65,111611974123661),(77,529893349359176874090021732504),(78,123709018071185),(82,2271889873848535090615370587144226),(83,932332544577454225),(84,824246153520562329),(89,927837191354318991),(90,8929066404873044705419),(91,132506251927705),(92,133605092925618),(96,6491064347701306574378929165115414),(97,1974318),(99,8782530970267750569991162705494047),(100,86744597003439445391958033),(107,86448526675474818955157523),(111,29233222134314316329596799643072931737703702249482),(117,116560246309013),(123,133605830647955),(129,34154552728566677006180377),(130,123708950913169),(131,64078972113837596066644108),(134,130872972157190267312922638),(135,34154552733074675485499430),(162,65289927304997658451706002),(163,130875075122038519351164950),(170,15975276715387683766280),(171,111611974221965),(175,554631293001237250760939659286),(176,1094507213153018030),(177,1121529911569744025),(184,16711647413),(191,111230030769542853118722102),(194,56523849616824347482513439),(198,8855279415932480438384),(214,91282754655808581957632014),(215,2398328957002448101393),(219,1425454),(227,123709018054809),(243,7748470262960195641433),(247,194621209395299),(249,94018043199622),(250,98416089710726),(251,124804368777350),(254,14905419600110310195234),(256,1695790),(257,9150409306712719835270),(261,136355885244595),(267,2089335797133173826439968242941962),(269,10846928735012546469894),(270,10847144907794660253702),(275,932332544376094855),(281,1035927981531660455),(282,14430150810),(286,98968060395688),(288,34156139337725794375401519),(290,102816284000410),(291,297137347494756763937762803746),(306,931005871429744064899861381174),(307,2170465435547780508135207559380998),(312,95669055742090),(313,102266125508746),(318,15054083459546891345990),(321,968389930576674995),(323,1585320400987488281),(324,97318457401482),(326,515036255499018370953050669192),(328,130872049500228259512967190),(332,12617883789),(333,124806650757288),(336,11142342363015744405542),(355,1080987069696835665),(356,1085466478256726161),(359,131953275027600),(362,11289920815357093109778),(369,1094477525801844870),(370,837769598330101906),(372,532370438769445160685529145479),(378,7626485626920758319577906935300162),(379,945858186933665938),(384,1884387),(385,113643491678320666228826199),(388,132506251927697),(389,36573585103541737588252698),(390,131951059410991),(399,14027432124),(424,136903694655641),(428,136351858475160),(429,1441187618644942865),(451,247606446115881701997610811420),(452,1116994966062047287),(457,2398324453952576544793),(470,14794739153262386675778),(476,436896997912944662),(480,19647221500737045271928846),(481,12027736546106405347334),(491,4169319980767008645151),(492,8486475169637500305608),(493,569517102945257196904988704902),(506,133606300901577),(507,7416487435122425118868),(509,34156139261164601313984526),(526,12550783123),(545,3210102802481504575502),(547,972895730905047175),(558,3579064714901121007638),(560,116562259992721),(563,65289410679054060817121415),(565,123709286916241),(567,289712427268365146958739079202),(569,132505379938449),(571,594276508710496062912792690845),(574,4464503914741501214745),(575,1522279351851835410),(582,1094493471136538771),(585,73748644397550585684434991),(589,113652751966364216383176756),(607,972895731106586825),(610,118761685377159),(625,123709622509772),(627,119311441690777),(632,3481903),(635,132506251952281),(642,616567590146598210915469172888),(643,837768496536436870),(645,36574175471422335386845231),(652,124808127209626),(655,30226576963107594317611036),(663,123708548309149),(664,2398324453952106733582),(666,100616656593031),(668,837771247731761298),(669,945854338441560198),(677,134152902312092),(680,8597223194669492920498),(687,4464404830053416173606),(690,13282160193960348811304),(692,1121530463808970936),(698,56523849616816649693028366),(704,91282754745888277596069930),(712,4464634540575601393744),(735,616567590663134072626495529160),(746,133605831123131),(752,1675403390463148084),(755,13758849197),(759,1094477526070411414),(770,133605830877365),(777,12617969311017995788313),(781,14094540988),(785,14351864145614343323654),(786,4464580488031405129753),(788,14315123789751604543522),(789,2312442300355490579888528234397714),(790,14942159955973048975366),(791,15089733908562725388294),(792,15089887040847405711394),(794,3023169),(795,3514655),(796,3547439),(797,115462479765683),(798,3318025),(799,12618009843414642122777),(801,132506252337312),(802,3547409),(804,3449113),(805,3514649),(806,3547417),(807,102816284008587),(809,3383583),(813,3547423),(814,14499591230488700059682),(816,14794739135668052885538),(817,14499591248083033849922),(818,3187015),(819,13892796555),(823,3350823),(829,3186995),(831,282270278373146871828672757766),(832,35365286459710967164330002),(833,3219829),(834,3383607),(835,170978420686904),(838,3547447),(840,12987435671676928139352),(846,3547457),(847,1040449725516685447),(849,3318087),(850,14942313105852063088706),(852,711649014735487006),(853,15052993570294320398402),(854,6899865994574729134214),(858,86749577827021124096458808),(861,2951834876848101343246),(862,3514703),(865,3187027),(868,1117015865104793657),(869,100616052662419),(871,3514711),(873,1040449725516931207),(878,1482931),(879,1080966725309087856),(883,3383655),(884,3449191),(885,3481959),(892,1116972981198831736),(895,4169432578454677028881),(896,80273610948714),(899,4316799350066922192914),(900,1801504180029521972),(905,1896081971361808440),(906,122408203798455938494070850),(913,3383631),(917,222109201236019),(926,2914878330060702867487),(935,684627416971264024),(951,20106601897586841678289148997976522786),(958,8486340029205837258813),(965,968361341394993287),(979,8929066404872709161106),(982,819735405792378934),(984,837749804301860922),(986,80273610948672),(987,842270998531358858),(993,1008886590141939808),(995,238048629981232),(999,13758619787),(1001,2914918868503522131982),(1003,4464634531228745654297),(1008,1035945575864393792),(1010,1116992773347090489),(1012,1445699466153213966),(1013,14094549131),(1016,123615100291544634567647238),(1032,8265105217604838694970),(1093,133605160050886),(1095,968361341193633816),(1096,12322934001327489499206),(1098,8486470661088258187398),(1099,119311240405195),(1104,9150621011627119288416),(1106,411078048925822023393198867443441444667426),(1107,13758849163),(1108,2398328957551734112270),(1109,3449209),(1110,36573843430029008950460454),(1112,1292599621294161976),(1113,3383599),(1114,3088671),(1115,4464634536726975152184),(1116,36574175471427284195803161),(1117,4464634536726706651192),(1118,13872496542763753201752),(1119,157786428866640),(1121,3088695),(1122,15532703509397612847192),(1123,36574175471422335722389542),(1124,837753101695328313),(1127,4464634531777360625712),(1128,16309215434),(1129,1508768004556062768),(1130,14429937811),(1131,11142297321521979711530),(1132,269902968788123804504984715298),(1134,34156139369243293977493518),(1135,1441214007528063023),(1136,1771099123350428106766),(1137,101167352135703),(1138,100617260548135),(1140,13557162123),(1141,11142315338119512449038),(1143,1013406134097330321),(1145,11437526296992653131814),(1147,1771099123350428139534),(1148,122105197422654854925770786),(1150,15100805274),(1152,136905506832562),(1153,2398346971950243561486),(1155,6752269527285920596103),(1156,3514721),(1157,34155733486838174628380719),(1158,3481935),(1159,24181431311148993462222862),(1160,3449143),(1161,123708950970521),(1162,13893214362),(1164,123709286916303),(1165,4464634531777360658488),(1166,11843201539279130247199),(1168,115462278439071),(1169,23878351220449002249248790),(1170,1013429227398774944),(1171,3449175),(1172,2810143),(1173,3247018808625449877526),(1174,3383639),(1176,2547999),(1177,4169432588351825379376),(1178,1292563332980850710),(1179,2810191),(1180,1771099121151404851214),(1182,1040432131183337622),(1183,9150593984536427307062),(1186,14315123807345938333762),(1187,788217906391629963),(1188,87971601784979),(1190,136905506881720),(1191,846779546229653676),(1193,102815008735374),(1194,118761685704851),(1196,842269348257251467),(1198,108203325431494843432378406),(1199,136905506963634),(1200,2398346971951317434382),(1201,4169401058206027431950),(1203,136905507012824),(1204,86446092128651537480409114),(1205,2941271),(1206,31133086873890275574669337),(1207,14094557323),(1208,13208413754460270542886),(1209,2398328957551734079502),(1210,3481969),(1211,12550750365),(1212,716158662750707862),(1213,1035929631336022183),(1216,103366643761203),(1218,1859759),(1219,2028404384168011861222355525255174),(1221,55616823422433217888854151),(1223,136346555850807),(1224,2398346971951317467150),(1225,175934544551992),(1226,1116976274834137143),(1227,68010084159073726296719504),(1228,14094393503),(1229,13872496542762075086873),(1230,13208332681418425950255),(1232,11843354666614263267366),(1234,11806461178466844139537),(1236,1933429),(1237,175929712713784),(1238,711635265403674654),(1240,34154552728568326877552662),(1241,2398346976349900914710),(1244,1693456822105210936),(1246,1933493),(1249,1914133203309428784),(1250,892989),(1252,132506252411087),(1253,614086269569752754112901161119),(1254,11806758478171301486648),(1257,136351656902713),(1258,8486470663288824971407),(1259,8486470663288824971398),(1260,133605092835482),(1261,118211594215559),(1262,936862535503896711),(1264,968389382498336903),(1265,136904298930380),(1266,136351858401432),(1267,13872496542762007986201),(1268,12322785372643577421855),(1270,9664159760),(1272,126456320942227),(1273,132506252378321),(1276,136905573081145),(1277,123709286867104),(1279,15101141152),(1281,136355684122841),(1282,16376537293),(1283,1013397337668722827),(1284,1585329197751664657),(1286,133605160050838),(1287,13577312604388730609711),(1289,1585320401323089945),(1290,136905573990569),(1291,118211594494102),(1292,2398328961401300058134),(1293,129754922901659),(1294,6715263390866586460175),(1295,133605831155925),(1296,3247018815222519644182),(1298,16376529100),(1299,16376529099),(1300,6973675491067398676618),(1303,14094549196),(1304,2066283061724846407694),(1307,103366643826847),(1308,3579064714900986707990),(1309,123709622419609),(1312,3579064710499651502097),(1314,968361341327909006),(1315,87971601817742),(1316,3579064711052628934726),(1317,26599578080273431238426646),(1318,3209985700644520189978),(1319,2066283061724846440470),(1320,4464503924087350042638),(1323,3247018808627060531226),(1324,133605831123154),(1325,1013429227600077003),(1328,9187573055923462873301),(1330,118761685926023),(1332,1950088878576943126),(1334,111225344855148633803726895),(1335,4169432579004432842769),(1336,136904298914000),(1337,134156593545422),(1338,1288077325875011610),(1339,130307229155533),(1340,289712427268365160154757873716),(1341,13208413754460270772294),(1342,827009236169709322316370542671),(1343,1121530463808970968),(1345,16712098028),(1347,963870386419859479),(1348,1654931),(1349,594266230811594686652995780634),(1350,11437373169657520209951),(1351,4464580488581832212536),(1352,1094490720545759386),(1354,1040450275608510671),(1356,4464634531777360658457),(1357,1288072926217846801),(1358,136903761952921),(1359,65289927304997659861041304),(1360,123708816728209),(1362,1117005969499996217),(1363,7637771781922016583734),(1365,157239759593498),(1369,16376094877),(1370,100953275899579284265820174),(1371,12618009843415447429145),(1372,1121529914053001416),(1373,1292599619414925368),(1374,1855549572836237368),(1375,1544801198547673144),(1377,824246703410520199),(1378,13557522591),(1379,73450582312183234219262006),(1382,36573253062157757336453142),(1383,87971601694743),(1384,1720347),(1385,1654811),(1386,614427),(1387,1121529913046163637),(1389,1720395),(1390,680011),(1391,4169432579004432842800),(1393,118211594018951),(1394,827042477460455760500823244872),(1395,64987511270063823201181838),(1396,12322934001327489499150),(1397,133605831139541),(1399,103375628089503363965288518),(1400,130305953980587),(1402,14352192925980401221638),(1403,1094506665947570383),(1404,87421443252359),(1407,132506252378272),(1408,1288077327754256415),(1409,12618036865563303231567),(1411,103366643826845),(1414,1261643),(1416,16308740243),(1418,113263389130890),(1420,1121529914052993224),(1425,103366643679391),(1428,65288746528717261354746001),(1430,136905305456840),(1431,133605830877331),(1432,1445717609303179343),(1433,1999021),(1434,1121529914052772018),(1435,1288059732078313497),(1436,15906521293),(1437,136905506889943),(1439,103366643761311),(1440,569517707961641409315949715604),(1441,1117022464121471155),(1442,123616834470152191827386402),(1443,1012731670370424791560442249250),(1445,1288077325875011598),(1446,134156727894231),(1447,1094493471136735379),(1448,1121529913046376658),(1449,1117015867454570701),(1452,4169450606599229603919),(1453,1585333595798167632),(1456,1121523315305160857),(1459,98416425255046),(1460,8966135548799832473746),(1462,133605831139506),(1463,133605831139509),(1464,8782530966338704686193726175043598),(1465,8966135551548611543186),(1466,131957301805227),(1467,1441187618846277661),(1469,711652309847171095),(1470,8966158070098450612428),(1471,16309199054),(1475,1121529912375034008),(1478,13557293213),(1479,64684246680382504472526987),(1480,963870386017198219),(1481,13873054991866326212696),(1482,8523224525001234464906),(1483,134156727926962),(1484,8486511180284925698087),(1485,133604354621594),(1486,102264380407942),(1489,510087517066008461280727744538),(1490,927828394320977935),(1491,12322888959833724805134),(1492,13577312602188029632529),(1493,12617969311018801094687),(1496,3209985700644520189966),(1497,927828388952268815),(1499,837768498281513018),(1500,788217906391621767),(1504,134156727500975),(1505,1859791),(1506,1035945567341568064),(1512,1080977169931051089),(1513,1013397337601654926),(1516,788217356300238983),(1517,968370137823658119),(1519,13825949774),(1520,1585320401054588945),(1521,1067476821309317323),(1524,1974499),(1527,7600878270131204579382),(1530,13577348635934797389872),(1531,111225640025577860217970735),(1532,1121528809910419486),(1534,12483543070),(1535,136905372188702),(1539,14094393501),(1541,132506252411092),(1542,1860035030454779926),(1543,9150422813659485626426),(1544,9150404799260976144438),(1545,1008923974476701785),(1546,1117015863091470423),(1547,837756402579759239),(1548,5829855740962542395422),(1551,1117015867252736089),(1552,7896134288640320413774),(1553,75264635318065312367788238),(1557,1116946039875231808),(1558,7932942225441410891910),(1559,136905506824397),(1560,8855364996965891448886),(1562,1013428127618662560),(1563,7600878300365559554063),(1564,1585329197751664719),(1565,846764701547470988),(1566,1008925627905581208),(1567,133604085809291),(1568,824246703410593945),(1570,6789226074074862731402),(1571,8265069165717538734161),(1573,1117019159009247337),(1574,7600896314764337471503),(1576,1040455772025438313),(1578,9150548930945954291766),(1579,13872496542763753201720),(1580,133605160050823),(1581,123615100178952994481725446),(1582,13557522589),(1583,1094478076094898346),(1590,12618036865013211848726),(1592,1261651),(1594,1504317179809021966),(1595,8486430102296889712670),(1596,1121521114201645228),(1597,102816485359770),(1598,133605092581515),(1600,98967590625448),(1602,8486430115490425069607),(1603,136905507012792),(1605,963870386016215063),(1607,9150620988537844391975),(1608,16309215386),(1609,12322780866295170981919),(1610,100949106358957323512569887),(1611,11437373169657520111647),(1612,10588822941716789379103),(1613,720663361889624199),(1614,1441214007528095791),(1616,1441187618913443865),(1619,2398328957001978265617),(1621,124806113878154),(1628,123617129618052973334986786),(1629,2398346975798534291481),(1631,16308986003),(1632,788217906391629969),(1634,1121530462734844057),(1635,133606770647244),(1638,16712097980),(1639,14362820694),(1640,355821206282387470),(1641,123709555376335),(1642,136904835883177),(1643,15100747921),(1645,36574175471427284128694297),(1647,122406174417886809864421391),(1649,15101198425),(1651,2066283055127776673814),(1655,16616688747293212372292601788047179791),(1658,11142189240628413808657),(1659,1441218405574606903),(1660,9150404801458388541468),(1661,8855364983771751915550),(1662,10588822942266880737311),(1666,1771099121151404851217),(1668,188030850195478),(1669,1441187618577784849),(1670,108202661326189092844003375),(1671,11806425149670160793647),(1672,960671696029278924051612762146),(1673,2398346971400487747601),(1674,1585333595798208599),(1675,3210026235790281293849),(1678,1288072927291629590),(1679,10551929466763308425241),(1683,1445758842599833656),(1685,289712426013869455805281026054),(1686,3247018815224130297870),(1694,2914878330610391531537),(1695,16174768301),(1696,9150404794861318774800),(1697,13023946287331674546193),(1700,828762946549137542),(1701,10551893424772149927961),(1703,927820692370874383),(1708,247606446115881701447854997532),(1709,123314123386407213708361757),(1710,1441187618644992029),(1714,12483739702),(1715,16644522104),(1716,1523776),(1718,15033909344),(1719,10469466140),(1720,106691651544554202632413198),(1721,206716307021912),(1722,1292599619347816473),(1725,26296534905579585715617823),(1729,8855473083357954695207),(1730,34155069282441684479819793),(1732,12322906970383876186126),(1735,113643491624268673533354039),(1736,9150512902143969075257),(1737,1121530463137374361),(1738,102266662387880),(1740,133605830926517),(1741,1117010367815549017),(1742,16308994229),(1743,34155733468823774910734358),(1744,8855473044873370263623),(1745,9150512885652569923662),(1746,9150422813660022513722),(1747,31132754692872166214721561),(1748,1121529909959033000),(1749,16107651184),(1751,15436562534),(1752,69521167673662056447795350),(1754,9150593986187239162008),(1756,1022435325195247754),(1758,34155733468823776722804767),(1761,1040450275608486038),(1762,74961665925842512922214550),(1763,8486430081957669707854),(1765,4169432588351825109009),(1767,87971601719435),(1768,133605092483211),(1769,9150512881256066572303),(1775,132503769030773),(1776,12483493912),(1778,963853891262038105),(1780,8486466127797655748697),(1781,111063359512755),(1783,9150666047630171045977),(1784,569517102317950776764696772622),(1786,36574175471422335386771481),(1787,4178567610929197779327296697917471),(1788,1914073827399778318),(1790,13557276811),(1792,1288072926217814033),(1794,10336002195),(1800,1508749307958968337),(1801,716156463458951214),(1802,34155069282443883503075345),(1803,1892398),(1808,1771099123350428106769),(1818,819738700904136727),(1819,6973707028360491966619),(1820,123709286514833),(1821,123709286506641),(1822,8744679977246288764950),(1823,75264635367604908268863694),(1824,132507057668302),(1825,945799357154975758),(1828,13577312604387119996945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c0d087af0009 0x54c0a8836500b2 0x19340dc81bd01ae 0x17ec48d871b0cb6) (w 0x174c2ec85e31ace 0x44c02e847b074e 0x440118bfd0002 0x1541b2802c800b)) (q (w 0x6e40de815302a2 0x35c195810b1b72 0x246c38d865b0c9a 0xd746b3824d0bf6) (w 0x174c2ec83070bc6 0x146678b6d0912 0x8c5fe80011ad2 0x5e19680111bc2))) (q (q (w 0xc040fb83d10fd5 0x12245a78c591116 0x31e2016c00116da 0x366c4af85e31666) (w 0x400b84c9005a 0x154418040178022 0x4037cc8712be 0xd140024075802e)) (q (w 0x37846678d9b000b 0x4403a8d691ace 0x6dc46f8daa810b 0x17ec38d869d0b46) (w 0xc042e984c90bb2 0x2145b68489005a 0x1d46b38d69068a 0x1d60088de10002)))) (q (q (q (w 0x146678be916d9 0x446f080750002 0x13240168d9a800b 0x146b4402d8022) (w 0x2cd40088d67005a 0x16000801700ea 0x14000834f00dd 0x17a424285d2802f)) (q (w 0xc042aa8322805b 0x1d64f6873080df 0x1724042c919145d 0xebc27e8a250a52) (w 0x107c67140a18002 0x17642e485111236 0x165c30f861906f6 0x302c05040b1876a))) (q (q (w 0x28600080b109fa 0xbdc48d80ef03cd 0x17241bd83950a26 0x165c30c861f0bb2) (w 0x168451740b1876a 0xebc51285c90177 0x35a40508d6d0162 0x8c00b8d67065a)) (q (w 0xd2c1a38d950b36 0xb4180806f000a 0x25c2037c0010022 0x1c445ef86e7077a) (w 0x8342ae85f90b4a 0xcac6d58daf065a 0x359c2cf893d064a 0x333c2e885d9002e))))) (q (q (q (q (w 0x44000806f16da 0xcb447281ae8143 0x446b4802317fa 0x12c2058c0a1036e) (w 0x1b4437781af12ba 0x1ebc19380c7041a 0x1cf440688150162 0x2ff466b8075056a)) (q (w 0x11ec6b380050046 0x6dc00b8d690bae 0x333c6d783bd0142 0x44000806f16da) (w 0x6ec56a84368163 0x1b44366865b121a 0x2c401980bf8962 0x11ec6b38daf077a))) (q (q (w 0x1bc5b68ccf0bae 0x2ff404b80170002 0x2840db80110046 0x3162cd8daa8163) (w 0x312067c6d71872 0x5cc28a84031b7a 0x25c06786530376 0x2db46b38d6d0066)) (q (w 0x2ff400b800100de 0x2840db80110046 0x1942fd40b18162 0x12bc63a852880cb) (w 0x1afc38d80650992 0x1ebc4068815018e 0x335c03a82b50e7a 0x8c5fe80970162)))) (q (q (q (w 0x17442ec8d67000a 0x40378b6d199e 0x6dc00880171ad2 0xc92069c10b0142) (w 0x2464489852902ca 0x36e2ca8daa81ab 0xdec34e861f11be 0x17ec48d8d950e36)) (q (w 0x1814471832d0696 0x2840db8d690bb2 0x34c5ef80d50066 0x1401685d10216) (w 0x40378b6d1ace 0x2f7a069c011002e 0x1d423584610162 0x2ff4192832d194e))) (q (q (w 0x35a4000802d0046 0x2840db80d30022 0x22ac264806481bb 0x347405886550a52) (w 0x5c6b3802317fa 0x403785d10bb2 0x2840db80d30022 0x1c4403240a181ba)) (q (w 0x35401984b3125a 0x359c00280a117be 0x11ec2e885d9005a 0x1bc5b68ccf0bae) (w 0x34c00b80110002 0x35b42d0806680cb 0x56c29440a19ace 0x28609880a11226)))))) (q (q (q (q (q (w 0x2c6294815b0a59 0x19c259892d019d 0x2f7c0588d6d0066 0x4c46678d670142) (w 0x35b4019845c8143 0xdec4e140cf999e 0xb047008e150cae 0x27cc5ef80751b56)) (q (w 0x10fc067891908d6 0x35a406980650142 0x359c002802317fa 0x445b6802d002e) (w 0x403785d708f6 0x460168000800b 0x16c200bc3371ad1 0x6b415c820d18a2))) (q (q (w 0x36bc2d181b7011a 0x25d425883b7077a 0x1c4438b8639125a 0x172400b85fb0e36) (w 0x1d400c86190bb2 0x234423d84251b56 0xed457f846b17be 0x4448c8897124a)) (q (w 0x146b280011ace 0x14ac26489ff087e 0x5c61789e2802f 0x166200bc0010a56) (w 0x2a0c599842517d2 0x8e000895f0bc6 0x103a016cd6f0ee9 0x19603e8079014e)))) (q (q (q (w 0x173a037c391160d 0x167c0b040798bc6 0x2861d98cc680fb 0x1faa053c0091129) (w 0x25bc51740d392de 0x3761d885be81ab 0x11da052c53d0149 0x23400d40e78762)) (q (w 0x19e2f980668037 0x3162073c3b301cd 0xf5418040e989da 0x2db4078c4c701db) (w 0x6e400c810b0912 0x3fe002800114ea 0x8742b28d9f0785 0x11fc072831b0a8a))) (q (q (w 0x19bc37986c50cca 0x356c35283ad128a 0xf8c291851d092a 0x17ec00f8d2a8203) (w 0x7e02c8c97151a 0xed2092c2b51c41 0x22c22141278792 0x4ac5ec4135877a)) (q (w 0x97c1d78578826f 0x2b142d282a9081e 0xe3c64085a30b3e 0x31ec002835904da) (w 0xac01b837506f2 0x32ac4af414f8392 0xdd41c78001029e 0x12b40a4837904da))))) (q (q (q (q (w 0x72470281c9000a 0x144c24781f28293 0x40a480ad029f 0x1a020a4c37904da) (w 0xc5c17884a101b2 0x45419d899b02a2 0x1b44346864d09ae 0x5220acc92d0e22)) (q (w 0xe3c04d4149832a 0x5240ca8a3706f2 0x91204dc4ad000a 0x4dc0a74149832a) (w 0x6541bc814904da 0x25e204dc09b0002 0x13244dc41378306 0x4ac004810902da))) (q (q (w 0x6c403280828293 0x1960c181cb171a 0x103a041c2050292 0x5bc47e80af16a6) (w 0x60c0e58b8d0382 0x1a5c4558083072e 0x1c15782530742 0x20e1028d670256)) (q (w 0xcc5ef8be100e9 0x23f4057809f1ada 0x72c34d81c11212 0xdec1cb839d0306) (w 0x1920a4c2050256 0x24245f04065840a 0x2694057869b17be 0x18c1f98075007a)))) (q (q (q (w 0x14b46b68b530a06 0x6dc1028d670256 0x13244c5824d1772 0x5c1fc850280c7) (w 0x146b2816900c6 0xab2031c0110256 0x2692057c0ad0446 0x1d405781b71a4e)) (q (w 0x18c0e981d10066 0x20c0a480650212 0x24003820504e6 0x35946b383370022) (w 0x282406d4063800a 0x1a6c5a989090102 0x1d408489a502da 0x7440e58d6d0066))) (q (q (w 0x4ac004800703a6 0x30ea032c29d1ace 0x1940b381090532 0x17ea032c12b0012) (w 0x22ac26480819352 0xe74084869702da 0x20e1bd8395052e 0x167c1de88c71b55)) (q (w 0x8341178bdf1b5e 0x140c1fb803d0b4a 0x2f4c084803302da 0x2425680ad026e) (w 0x17ea056cd670256 0x74426482cf1bbe 0x30ea057c16702da 0x22ac05781090396))))))) (q (q (q (q (q (q (w 0xabc14983a10d2e 0x20c05681b700ca 0x12b403183571b2a 0xcdc008812b0012) (w 0x1404d8d651ace 0x1a5c455808080c7 0x132401a803280cb 0xb042cf8daa8103)) (q (w 0x1944d283a1036e 0x1d46ca83b50b2e 0x18c02580430092 0x146b283370022) (w 0x12b404d8d670102 0xdec032839c80c7 0x19600085eb0c42 0x2f7a041c1d30a59))) (q (q (w 0x142c2498daf0b42 0x2b45e081b6815b 0x19421280831ada 0xcdc1da8a051b56) (w 0x42f580051aca 0xef42cd8dae80cb 0x12b40408abf0962 0x8242cc859d17be)) (q (w 0x11ec03289bd075e 0x20403185eb0ba6 0x46b38011066e 0x26c0028d65095a) (w 0x1965e18bde80c7 0x237c34d89091872 0x2c642808a7e8103 0x124c03240ad8bc6)))) (q (q (q (w 0x2b46d585a3036e 0x178c2e9895f0602 0x13fc01a40658002 0x2d84599829a815b) (w 0x35b403284c906a2 0x257c2f18301015a 0x18e04d800100c6 0xcd426980810189)) (q (w 0x168c0db8d651bc2 0x132460640658602 0x8c1ce85290d26 0x1946b6861d06f6) (w 0x257c2f185d308f6 0x378419a81150002 0x1404d8d6500c6 0x19f468586608047))) (q (q (w 0x1c6c40a82d50d3a 0x246c1c183850702 0x60c2ec802d13ce 0x144c2e981e901ca) (w 0x1d423d8319062e 0x2af471d84b30d0a 0x45400085bd157e 0x146b28de1066a)) (q (w 0x8c6cd80111ace 0x19625680630136 0x144c06081830059 0x1c6c23d869d0c9a) (w 0x4544f387d7116e 0xd8418b4081866a 0x56434e868d073a 0x174c23d84b30da2))))) (q (q (q (q (w 0x1946b680810bb2 0xcd40118d671b36 0x16f40318de1022a 0x26c6b284ad0002) (w 0x20343524023800a 0x105c24e83e703fa 0x7a411c836105de 0x148c6b985fb0bfa)) (q (w 0x1b5c3888319062e 0x12cc368892d0d1a 0x134429084ad019e 0x2bd4314406384fe) (w 0x2063d787b100cb 0x18543e480650e01 0x384c03a40658102 0x702040c2bd0566))) (q (q (w 0x6240e58b8d00da 0xdf41c187b1005a 0x21bc30a8814815b 0xe7403183a0815f) (w 0xcdc25986d10d3a 0x1854406406389a2 0x29e2062c83d0183 0x149c1f08417093a)) (q (w 0x242425885fb0a46 0x1a5c34d892d1156 0x192067c4d10d26 0xe741d0827f0102) (w 0x2bc00085bd019e 0x1540fb4065818a 0x36bc35585590c5e 0xedc1f0855b082e)))) (q (q (q (w 0x148c293820d0a8a 0x242418a84b10bfa 0xbc4342892d1156 0x1a4c34b869b0bbe) (w 0x7e4056839d1236 0x46c0918de100ca 0x123c031810b022a 0x314057800108f6)) (q (w 0x1ec202ac4d1066e 0x60c0c7802d0702 0x176448d80d30a26 0x426880550ba6) (w 0x35946b383370046 0x141a02ac0050136 0x144c06985eb031e 0x20a032c0010ba6))) (q (q (w 0x2b32040c1d3002e 0x2046f08d9b022a 0x1546b6806508f6 0x35942568d67066e) (w 0x156011809b000a 0x1b4434e89931999 0xcb46b68de1156e 0x259c64384fb153a)) (q (w 0x64c61f83af0ad6 0xc0423d848f03ee 0x1544af85e30ba6 0x146b280010046) (w 0x5c29640238136 0x26c0118d68802f 0x8542ae86248047 0x19626888b680ab)))))) (q (q (q (q (q (w 0x2f7a02ec4d700b9 0x14a46d589191b0a 0x1d456684c91816 0x5c02e8de103ba) (w 0x11ec24280631ada 0x8c5fe81210002 0x35a40028d65066e 0x14a420f8084802f)) (q (w 0x17a426480330a22 0x425680170ba6 0x7a4177898680bb 0x8e407180590042) (w 0xc5c5d584b504fe 0xe8453a8b4b0632 0x1a7432d868d125a 0x246c2fd871b0e22))) (q (q (w 0x5c2e985d900ba 0x3140578001066e 0x8c5fe81211ad2 0x1a4200bc0051aca) (w 0x58c6b68dab122a 0xcb46f08cc50ad2 0x18741bd839d1942 0x1b44496869d0dae)) (q (w 0x48451084b302e6 0x365202ec0010bc6 0x18745418305052e 0x174264894d142a) (w 0x178c2e9830108f6 0x35a400b8d6712be 0x140008d6517fa 0xe2c14d40178046)))) (q (q (q (w 0x18e30e805d871e 0x44af85e3142a 0x2fa45124081802e 0x10bc48a88528107) (w 0x29d425b85af02e6 0x1a64329892d12ea 0x4841cf89030d26 0x26e4c281b6810b)) (q (w 0x28144438085056e 0x202423d858f0106 0x174430e861906f6 0x8c3d288330002) (w 0x20e00284c90102 0xe7411f82bb1a21 0xdd4311837b073e 0x196c53a817302ea))) (q (q (w 0x110c36880910d3a 0x221c43e83bd096e 0x210c23d859f0b46 0x1e1409088750faa) (w 0x193c37c801500de 0x16944294085891e 0xe421e4085810a 0x10c3db816d0a1e)) (q (w 0x103421e4091800e 0x2440a586f907b6 0x1d1c2308d7b065a 0x40c04380890ed6) (w 0x167444382b70aea 0x6dc25685a1191e 0x144048833010a 0x1bc08480230f4a))))) (q (q (q (q (w 0x204242848f002e 0x404185eb0992 0x166c2ba88868107 0x25c22183bd10fa) (w 0x6dc404883308f6 0x24404188528123 0x1e944048833010a 0x1400084c90102)) (q (w 0x6da041c0170046 0xe74197808519de 0x1e141bd8175073e 0x196c5a5806f06ea) (w 0x288436881730d3a 0x1f5443a81211756 0x1e9440488331086 0x5c01180050002))) (q (q (w 0x2732042c08308f6 0x1b44510869d02e6 0x1fe2048cbab0242 0x2b60488805030a) (w 0x2b43fa8bb31a59 0x2dec27f8798815b 0x24b448484b31872 0x1e8446f86930d36)) (q (w 0x2b43c687910f2a 0x16840db8c87065a 0x257c4c28be90a9e 0x36e6668000819f) (w 0x257c04080cf0601 0x423d8083010a 0x20600b8023000a 0xcb42a7804904bd)))) (q (q (q (w 0xe74114876b055e 0xdec02e8cbb073e 0x29d432986930c3e 0x32fc59c817303ee) (w 0x1e9400b851301a6 0x20cc00288090046 0x17a41da85d70602 0x404089010ba6)) (q (w 0xebc0408a2e8107 0x28ba041c42d0106 0x2f0c2eb4085875e 0x240404188530002) (w 0xf2040c0010102 0x335c05880490166 0x8a42a985290a12 0x144414d81f7083e))) (q (q (w 0x168c0cc8197075e 0xc042898a2f0bce 0x2f446238dee8107 0x1afc38d84330bf6) (w 0x5a4196810b028e 0x2e942f9804904be 0x1c6c2fd4049885a 0x2a1c60a89d30522)) (q (w 0x78c167830d0092 0x1260db85f3095a 0x274c35a891b0075 0x17cc2568a87182a) (w 0x20bc090815e8077 0x2ce48d87910fea 0x37bc41381850f31 0x33e2f984ad09a2)))))))) (q (q (q (q (q (q (q (w 0x20bc3e686a500f5 0x12542178cfb100a 0x148c2938c391ae6 0x1c6c68484b50966) (w 0xa441dc86d10dc2 0x97c0b682af0216 0x33c059832d0d92 0x17402480450076)) (q (w 0x5cc201861f06f6 0x2ce40db810903ee 0x144c603851101a6 0x2fa42aa854f083a) (w 0xc042ec8005130a 0x10b42f580830a06 0xed42088023002e 0x17cc25685d30bd2))) (q (q (w 0xee00085d70102 0x292022c9ad0f19 0x17ec1ce83eb05de 0xadc45586930bf2) (w 0x195432981e90562 0x347449189731762 0xea024c121012e 0x31b201dc42d010a)) (q (w 0xbe43b7405d8242 0x1241ce827f0a82 0x83c0f4809712e6 0x347432986931246) (w 0x8dc10e407b8242 0x380409a80c919ce 0x1ccc0b9800b002a 0x14544de882f0f6a)))) (q (q (q (w 0x11c66b843f083e 0x179c2948a771816 0x1c543ab88270cda 0x17cc26484d709a2) (w 0x20a4410882d0242 0x2d2a005c3b50822 0x196c3468711003e 0x12cc51086d1125a)) (q (w 0x42de88210016 0x872005c12106be 0x325c25b866d077a 0x1a14496862d03f6) (w 0x1a4c0f680e10cfe 0xdd41bd839d1366 0x29d402c809502e6 0x4841af8d1d1696))) (q (q (w 0x198c29e849a808f 0x1ec10e866b0d06 0x8e417783b50822 0xe841ce8027077a) (w 0x1a4c64b8a8d096e 0x194c4558911124e 0x133409080470caa 0x1cd2013c09109aa)) (q (w 0x20e4221808b19ae 0x134401383a30eb2 0x16f4005809109ae 0x123c23d8081002e) (w 0x2e000803b090a 0x335c20f8ad31515 0x24fc60885291816 0x12c2013c4ad0992))))) (q (q (q (q (w 0x9e2f98027157e 0x1b8445d869d1355 0x201203dcc390892 0x2b40db40838b36) (w 0x10b4042c59b0b46 0x1cbc6c28804812b 0x30442578cd70b36 0x17cc2568095127e)) (q (w 0x9c1de88010fea 0x1400587f5076a 0x11ec04080170046 0x2e000803b090a) (w 0x12c41de80851001 0x20400b8023157e 0x1fd401d847b085a 0x12bc3f44027800a))) (q (q (w 0xb046c2808b0742 0x302c397843f100a 0x24fc6088cd70a52 0x143fa80270992) (w 0x121404085f3095a 0x2b4a013c0010076 0x196c3278a75081e 0x12dc04b86d1036e)) (q (w 0x11ec21680170886 0x48400583af0076 0x12470b4085804e 0x12b44138def1142) (w 0x6da024c4d10be6 0x15642d1820d1246 0x1cfc6c28878812b 0x14a42388095178a)))) (q (q (q (w 0x484256855b0092 0x1261de83b70992 0x6dc2d180471789 0x17e438d865b1a3a) (w 0x172404283a30092 0x42de8a250bb2 0x11ec0408017095a 0x48400583af0076)) (q (w 0x166c432400b804e 0x196c0234049877a 0x12441c84b70da2 0x16f40058c0b104e) (w 0xec242847b002e 0x132401381210002 0x2082005c08109a2 0x1c445a5801f0122))) (q (q (w 0x1b44496865b0d1a 0x4840058bab1442 0xd7c00085bd004e 0xec23d8081002e) (w 0x2e946c485808017 0x168c39381b7089a 0x1e8403d879919ae 0x2af439188b3085a)) (q (w 0x12c463b859b0f22 0x2b345bd8abd125a 0x7e3c8847b085a 0x168c2c28581036d) (w 0x22cc4ba879d0b5e 0x2b7c34986990aba 0x1c9c21f82c10742 0x302c66b85290f42)))))) (q (q (q (q (q (w 0x135c268874b0f32 0x1e443cf801f0992 0x8c002800b0f1a 0xec242842d0102) (w 0x15c1cf400b8002 0xb0434e865b0c8a 0x5fc402843f0e0a 0x24fc2fa8c0b0a52)) (q (w 0x1fdc21684ad0992 0x17cc6a083370f56 0x5cc5868432803f 0x3240638a9b0d7e) (w 0xef440085a3036e 0x1ffc3d587f7017e 0x20c22682c10116 0x22c05f83bd1002))) (q (q (w 0x17cc1af8d41003e 0x25c061401f866e 0x166c40083bd017e 0xadc6b8402788f6) (w 0x20042d181b7012e 0x1b5c49684b1077a 0x9c40284491872 0x200c00f8cd70ffa)) (q (w 0x11ec2428023008a 0x17cc4e98001002e 0x20400583370076 0x7c66b893f000a) (w 0x5c25683371006 0x401d848508f6 0x2c02285f313a6 0x7e00280230102)))) (q (q (q (w 0x30e40db859f105d 0x24b432d86d71a3a 0x209c2688bab0da2 0x6da013c12119ae) (w 0x168c21f882f0192 0x134436485291816 0x19544938bab0992 0x1ccc09a8e011056)) (q (w 0x1fd44168121004e 0x2c4e98045003e 0x401d847b090a 0x2042f98023000a) (w 0x272457b85288017 0x1d5c48a8a3a803f 0x2eac510815902e6 0x2492013c4c90242))) (q (q (w 0x14442f48409132e 0x7c013847b0ba6 0x8c00085bd00de 0x1fd4040801706be) (w 0x9e0058823000a 0x17ec2fb83390201 0x194c45589110dae 0x29d452b80150caa)) (q (w 0x17643bb81730f6a 0x174c603851301a6 0x20a441085bd08f6 0x134400287f50242) (w 0x400b8cbf0102 0x28242ce882e8077 0xec5d5892d0dae 0x2c41180050fea))))) (q (q (q (q (w 0x9c41384d10e66 0x132445840278102 0x335c00f8a7513a6 0x144c41385d902e6) (w 0x423d803b0ba6 0x143fa80810be6 0x9e013800b1046 0x103401dc5a50f6d)) (q (w 0x48451081730a2a 0x208c00b80050fea 0x209a013c0270016 0x9c26484d1003e) (w 0x2c04080011046 0x103401d8016804f 0x15141e1403b8a2a 0x11c07284b6808f))) (q (q (w 0x1c3433d849b05aa 0x7f431886290d46 0xe8417783850472 0x22ac4938693073a) (w 0x1dec32a8653002a 0x29d45268ce70f86 0xec0b981990316 0x1f0449f86c90242)) (q (w 0x16f4002801f10c6 0x2c2f9835f095a 0x135426884c9004e 0x400b8cbf0102) (w 0x2b7c2d18dc68077 0x213c65382c1036e 0x2dfc21f89f30e6e 0x36442948cd70242)))) (q (q (q (w 0xec423875b0ff2 0x426484d709a2 0x2c04085f3000a 0x2aec580403b804e) (w 0x246a023c121159a 0x1642ec867f05de 0x2d2c54680210ba6 0x2aec34284b508f6)) (q (w 0xc2c55e8abf159a 0x5c1af80010b7a 0x11a010c1210102 0x17cc00287f91b22) (w 0xec013800b0102 0x17ec45a8a74808f 0x174c28985d902e6 0x5c000809108f6))) (q (q (w 0x12601d80270102 0x114c6ad869d168d 0x22ec032871b0706 0x174202bc5fb1236) (w 0xe143e3407b9726 0xbd45a286310e36 0x105c28d84530d56 0x1ea041cd150a4e)) (q (w 0x157404186d91156 0x42de83011002 0x1bc67c8343067e 0x1eac3fb85f3002e) (w 0xcdc00288050ffe 0x11c01d85a10102 0x16845cb407b804e 0x1ec02b40838002))))))) (q (q (q (q (q (q (w 0x1eac3fb803b100a 0x176403787730ffe 0x24540b9830b0106 0x1400b8081004e) (w 0x216023859d008e 0x1ec51285d900ad 0x1ffc3b9859d100a 0x20400287f70f56)) (q (w 0x5c037803b004e 0x8202bc047010a 0x48419b8acd074e 0xec013808100ae) (w 0x20419b80488043 0x28ec4b44049804e 0x1444289840902e6 0x10f40b98aaa80af))) (q (q (w 0x322c51d8409122a 0x11ec25884b3076e 0x12b455f8abb00ae 0x169430b894e80af) (w 0x179c03f80830856 0x335c51d8409114e 0x2464037805713a6 0x8402487fd003e)) (q (w 0x14000803b008e 0x2042f980170046 0xe72008c0270022 0xe0c17885451342) (w 0x11ec57785e1004a 0x174c33286c30e16 0x17644a286a50a3e 0x17ec20b849d07ce)))) (q (q (q (w 0x1c6c68a85270bfa 0x42de86d10dc2 0x1e4c3c8878d0016 0x8c00880450f36) (w 0x8604084d1000a 0x18c43608d0b08b1 0x105c6ad8663168a 0x16743d040278a36)) (q (w 0x3454293802708a6 0x1e543cd87930f0e 0x1c1c479402789a2 0x12cc012811b0a8a) (w 0x1acc13e847b07c6 0x90c2ec86310ba6 0x24b445585fd0bf6 0xe0c01386d70db2))) (q (q (w 0x1e3400b835f0002 0x1344005879b0f0e 0xe741d0827f0d1a 0x1143c880210d3a) (w 0x1401180810022 0x6dc28587a08043 0x16843ce85a50b3a 0x843cc801f0992)) (q (w 0x1143ca806f0eda 0x400580110f22 0x20400b8023000a 0x176424485d28017) (w 0x1c4400bc5fb0023 0x4002800b0032 0x8e1808b6c8043 0xc5414f821d0a86))))) (q (q (q (q (w 0x16f432e862b0cd6 0x4002800b0032 0x640118000804b 0x6dc2d180050016) (w 0x45c08e80250566 0x194c34281b90376 0xe841c183850042 0x22ac00b4021873a)) (q (w 0x2c00c80210d2e 0x7da00bc001000a 0x3fc6488199032e 0x1c6c32d8b6d0043) (w 0x6400b88151ae6 0x5e00080050016 0x641c080111235 0x4600080050016))) (q (q (w 0x65c011c3d503ed 0x42c64884c70332 0x17ec38d865b0372 0x2db42e983010bb2) (w 0x4400b87f30912 0x4002800b0032 0x102c07781f6802f 0xc045be85130a22)) (q (w 0x12245b68c590986 0x1400580190172 0x5c26480258002 0x65c07f81f6802f) (w 0x324431b8b6d0332 0x23cc30a868b0f5e 0x7b40f487ab0f92 0x140058019002e)))) (q (q (q (w 0x1a7c0fb40178002 0xc0427388a711aa 0x35942448b6d004a 0x2c00c89d3066e) (w 0x9e2f98001000a 0x131c0cc83d50d51 0x51a01dc4891922 0xc335821d17d2)) (q (w 0xc5c11c862b0cba 0x1e6c3c3868d0632 0x32440cb803a8007 0x28dc3c680030216) (w 0xe2a18b6d0b7a 0x3244263818f0045 0x18aa011c4891ba2 0x378411c815101b2))) (q (q (w 0x42c0978319062e 0x2bc5fe87af0046 0x1a341d080031aca 0xe0c1c2869d0c9a) (w 0x17ec48d871b06f6 0xc0426485d90022 0x12245b680250ba6 0x1400580190b7a)) (q (w 0xe01380170002 0x4e40fb81930a25 0x2db41808023027e 0x1400580190912) (w 0x34c0fb40118002 0x2ff401680ff1622 0x645b684891aca 0x5e00080050016)))))) (q (q (q (q (q (w 0x1bc3b680210ee5 0x17ec38d865b002e 0x942e984c90bb2 0x2c00c848916da) (w 0x440138001000a 0x274c38940038006 0x131c07f81330caa 0x23542a987910f6a)) (q (w 0x2db4180899901a6 0x174c2ec80250992 0x400580190912 0xc00285f30fea) (w 0x221a001c0031ad2 0x6dc3d28853030a 0x168c4cc85a10b36 0x24041808d671066))) (q (q (w 0x2c00c848916da 0x2b440018001000a 0x1400580190912 0x2f8c28a40038002) (w 0x128c51740059406 0x462968aff08d2 0x5e3aa8345103d 0x333454182970479)) (q (w 0x1143d2402192be 0x9e1c487f2804b 0x20144178337110d 0x1161a288b88077) (w 0x20cc3ab8cdb105d 0x11e41388231056 0x12666682971505 0x15e2198ae9188d)))) (q (q (q (w 0x1ee3fe85310ebd 0x1d6c4298da31be9 0x213a03fc84b109e 0x2af2040c7a1012e) (w 0x20e47983370d0a 0x2042c40d1bf9 0x36844274091890a 0x2004090879c812b)) (q (w 0x200408a8762815b 0x208a059cb030966 0xa05fc82f0892 0x241c6a440cf8dba) (w 0xe5c04281a90356 0x156c1728b5917be 0x321c6d585151512 0xd4c55c8d6d0842))) (q (q (w 0x140427c84ff153a 0x1324541858f199a 0xc36e823d142a 0x21600085e30092) (w 0x141428a8e370a59 0x2cb41808421084a 0x321c1fe85730ada 0x285459d8ccd1506)) (q (w 0x12400186dd047a 0x21604280010bc6 0xd3429c8b11072d 0xc36e823d010a) (w 0x2160008ccd0092 0x12c45d58bef0159 0x2b62588c770966 0x13242688c59199d))))) (q (q (q (q (w 0x3860c588fc81b3 0x1194235847501cd 0x38e5508c3509c6 0x3962ae88d3174d) (w 0x1c92073cc5504c9 0x178c50a40ff88d6 0x40e16980028203 0x392208bc1011b51)) (q (w 0x32c167411b889a 0x28ec01a40cb8526 0x416d8002823b 0x4041828da88247) (w 0x1ed209acccd129a 0x209cc1290266 0x10ec20741478bde 0x144c1b6861f0842))) (q (q (w 0x5266b4800300da 0x10842cc859d081d 0x2c520a7c6191666 0x53c6f5415d940a) (w 0x35a400185cb0c3a 0x5260a48510829f 0x5240a7806d11d1 0x53e2448ae28293)) (q (w 0x4d20afc0851855 0x326c52341358092 0x4c00041618306 0x2dc20b2c42d02c7) (w 0xa320b3c2b50112 0x2774194416b8512 0x5be21e803902db 0x5b60b7803102d9)))) (q (q (q (w 0x216443e8b5b10c9 0x2d4c254812682df 0x92c4838b29007a 0x4c406880cb059a) (w 0x28e0518043020a 0x2065c1650109 0x142c6d741058912 0x49e6d58d670066)) (q (w 0x2e6c1da850f14b1 0x13242238d9a82ef 0x400182df0196 0x35a46f083450a16) (w 0xb7c6d580cb1ace 0x5fe2ce80010006 0x16846d785350402 0xc16f82d91b2a))) (q (q (w 0x16846d741818002 0xb7c2d281b702fe 0x10020bfc0010006 0x49a0c2c3c90096) (w 0x6dc6b48447003e 0x400182df0b4a 0x49e065859d0b42 0x49c19684c90a15)) (q (w 0x35a42d281b7065a 0x32c6b385a11b5e 0x400182df1b56 0xcc49941278b3a) (w 0x421f8af71ada 0x61e6d58d69056e 0x6140b6840902ed 0x16940db8447030e))))))))) (q (q (q (q (q (q (q (q (w 0x1574102857b0602 0x32c6b385a11b5e 0x5fc093859d1b56 0x400182df0302) (w 0x2ccc105851282ef 0x28c0e881d7182e 0x139c6b68dcb00ea 0x6dc0b684091476)) (q (w 0x359c6d7855d0b4a 0x49c2ce8dab0196 0xc16f818102fe 0x168400081770992) (w 0x2bdc4998d6c8147 0x5dc26480a3087e 0xadc2d08daf0aba 0x359c6d585a5036e))) (q (q (w 0x400182df1ad2 0x24ca051c59d0196 0x304c54c40cb856e 0x2e741708002824f) (w 0x28e00080a302ca 0xc16c820b0a95 0x21428885150312 0x28c000840d02ca)) (q (w 0x59659888de8147 0x2dca0b6c4c91755 0x3244011818f032a 0x1d04160882c8047) (w 0x5fe25f83d882ef 0x31020c0c1d51981 0xe4462f418583a6 0x38e0ed80e2830f)))) (q (q (q (w 0x6261de84d10969 0x144c0b98adb0d75 0x65e20c88d8831f 0x184a0cdc33b0631) (w 0x8b4033419f89ae 0xcdc34341a18456 0x168c3ee41a391e6 0x13ac6488004834f)) (q (w 0x1459c8a1a800b 0x378409182df0506 0x1600084e30006 0x14a4605848302fd) (w 0x3bc3a741a99392 0x8d406a84c314ca 0x14a460584690902 0x1343a740d5800a))) (q (q (w 0x25543a9814112b2 0x2662026c0050ea6 0x2d60c880b50912 0x2d45ed88d50e9d) (w 0x1360ca804d061e 0x2d6002848d0001 0x72405a84c50e9d 0x2d64478005032a)) (q (w 0x504077c9d90f4d 0x7140e1806d00d6 0x6ae05a8191001a 0x3bc08686bf14f9) (w 0x2ac035875b089a 0xadc043806d037e 0x1ae0c8800d0eae 0x1da055c00d01dd))))) (q (q (q (q (w 0x10cc1fd890f0b0a 0x10343ad844d011a 0x1d843a680ab0806 0x3543b38757056e) (w 0x31f400040778e92 0x73c0358c2d00ee 0x64450387250356 0x1343a880b5000e)) (q (w 0x378406a8767000a 0x2e42418a9e809b 0x13421689190026 0x4e00285291bc2) (w 0x42c05c8d8501fd 0x3543b384c3153e 0x14a4026874b0eae 0x4d44e980130eb6))) (q (q (w 0x82c0014013800a 0x120c23581df1566 0x14ac0268de10026 0x4e00281350a52) (w 0x61c30f8a7716e9 0x2e423581df0722 0x13406a801305be 0x1429585291bc2)) (q (w 0x2ad470040058002 0x2db400040138116 0x1cbc04587f8809b 0x1de35f843480d7) (w 0x2ae3b381151009 0x2d607a80f90a25 0x2e600186dd05ca 0x83c64b823f0549)))) (q (q (q (w 0x195c27886551222 0x190c008852a81ab 0x2a1c08880048023 0x3e62eb800081df) (w 0x251a07fc47b0a66 0xa0c28941878326 0x6ae64c8b4a8323 0xc0d6c2e30001)) (q (w 0x12ca0d8c00d0012 0x312c43f41bf8992 0x72e60c87a48383 0x20e6c2d90001) (w 0x178c00041df8b9e 0x79e2f4800083c3 0x20f6c5cb0001 0xb8400041f185be))) (q (q (w 0x7e6541800083e7 0x2050c0a10001 0x2bac00041fb94c2 0x81e445800083ff) (w 0x2104cb3b0001 0x2a44000420f9632 0x87650f80008433 0x210fc5d50001)) (q (w 0x2dcc00042219622 0x8965b780008447 0x2114cad70001 0x2b1c000422b9736) (w 0x8be4af8000845b 0x2118cc590001 0x30fc0004235969a 0x8e66438000846f)))))) (q (q (q (q (q (w 0x211dcb690001 0xfd4000423f9922 0x9164a680008487 0x2124c6050001) (w 0x3674000424d9b32 0x9462828000849f 0x206ec0dd0001 0x3dc0004253965e)) (q (w 0x9565bf800081ef 0x212bc8d10001 0x1e40004259970e 0x96e4b3800080f3) (w 0x212ecab90001 0x1f400040418082 0x7e00f800080fb 0x2034c0690001))) (q (q (w 0x2d44000425f8b7a 0x126024800084cb 0x208bc1170001 0x40400040218042) (w 0x36606c80008203 0x2011c0230001 0x3a400041498292 0x4d609a800081d3)) (q (w 0x2134ca0d0001 0x6a4000414f829e 0x6a66a087328003 0x16b2135c195047d) (w 0x2922123c5af048e 0xebc6da426d8892 0xed4213810684df 0x73c0c188fc820f)))) (q (q (q (w 0x347c26988be84e7 0x41420f8a2e84eb 0x27c3d6427784ae 0x11ec0ef409f8132) (w 0x11d4050846a84f7 0x2b3213fc1db0a5a 0x274c07081cf150e 0x2e4603847b0fea)) (q (w 0xa06404801918aa 0x31742408a5b19a5 0xa0614080b9180e 0xa263fa89d31325) (w 0xa2e0828c071ac9 0x29441d7847b145d 0x95414580190a12 0x9cc3c688090ea6))) (q (q (w 0x9cc3c6428b8502 0x9fc397828b0116 0x2b7a145c2810ff2 0x181c160832d0ab6) (w 0x334c25288050c16 0x29c421f8a950b36 0x194c3918012851b 0xef42cd88008027)) (q (w 0x7ec000428f8032 0x244a0fdc4eb1816 0x3802140c28103b2 0x71a148ca871aea) (w 0x35920e3c391063e 0x4c34940e181c2 0x14a43ec843f06b6 0x62000c0010b46))))) (q (q (q (q (w 0x274c3fc80010522 0x1e3440482810516 0x1fd413f872f04e6 0x607081d90ea6) (w 0x359421b840318b9 0x2a1c7008657121a 0x1fe403581fb051e 0x9fc39782730f1a)) (q (w 0x4e00080e103b2 0x14a427d84f504b9 0x6000801308c6 0x13ac14680dd19a5) (w 0xd0419e8d588027 0x2a1c65381251a26 0xa042d287d90026 0x1e340ce87ab0ffe))) (q (q (w 0x1cbc6b2835f04e6 0x7643a987f504fe 0x3842009c00101c2 0x100c0828433150e) (w 0x1ac6b28c5d180e 0x4c3fc844d0f1a 0x9fc3978001100a 0x607081d904e6)) (q (w 0x144a009c00b0031 0x4a035c23b01ee 0x1ac1058105061e 0xc3c69f8b3317d2) (w 0x3dc11f40138092 0x332035c2230093 0x112c402872f0592 0x18ec27140dd8892)))) (q (q (q (w 0x2012070c04d020a 0x6e42ce8655118a 0x90c2ac8801145e 0x1e4404826f0a1a) (w 0x874264810b0bb2 0x5cc11a820701c2 0x4cc01b89990f1a 0x1ac2898199045a)) (q (w 0x292201bc105098e 0x1fe43fe842301ba 0x8740708897076a 0xf341e9802f0992) (w 0xedc116814f0462 0x144c01b84030332 0x134112806b04ae 0x7e4286402f820a))) (q (q (w 0xa2430f40378a42 0x13ac0dc86530d26 0x42c09980370ffa 0x2ce418083d5098e) (w 0x5cc01783af0766 0x26643c682310a26 0x2ec1804037820a 0xde01b8105005e)) (q (w 0x2ee017810501e1 0x1fe42cd8c391009 0x1ff436b83010b42 0xbdc0dc80010ca6) (w 0x2ec085813f0f1a 0x2411884c9006e 0x4142898173005e 0x1eb40d88d648003))))))) (q (q (q (q (q (q (w 0x95c28980710002 0x30844234001820a 0xde21f85aa805f 0x1c600181ed1449) (w 0x1c205dc1ed0005 0x2ec30c40718b3a 0x1c4204843d084a 0x3cc0a580310072)) (q (w 0x2892018c1050146 0x102403840398842 0x12dc00c40718a2a 0x11ec08583b7097a) (w 0xc36e82e48177 0x65405180f301bb 0x66a018c0710062 0x17640ef4071822a))) (q (q (w 0x3ce3648a8c81e3 0x1fdc11f8443106d 0x324c0b988350146 0x19dc31b86bd0376) (w 0x3de1d383a50746 0x1fdc10a85a11075 0x5cc66888350146 0x20da092c0f7054a)) (q (w 0x7c43fb84430322 0xe8c09280030246 0x3dc475880d074e 0x20dc0908d0881ef) (w 0x2a540188dc28247 0x7445678d08824b 0xcd4410414b948a 0x1e4c39a814b0eb2)))) (q (q (q (w 0x10dc6498087011a 0x1bb436786bd074a 0xea43ef82150a9a 0x52e2cd883b0746) (w 0xc540a5859d1069 0x1bbc346800305a6 0x167c3ef82150a9a 0xea41d1859b1076)) (q (w 0xea41d1899c8297 0x9844c088f28323 0x1a3468788d706f6 0x29ec377869d0c72) (w 0xadc1d483a3042a 0x66e19b814b107e 0x16b40f089f90629 0x235c001858505a6))) (q (q (w 0x210c31c868d0df6 0x6440cd86ef0dce 0x52c41f82b7042a 0x26c43ac4191907a) (w 0x71439a810b03a2 0x20fc043808d0392 0x27441c419b8296 0x46c536843f0e6a)) (q (w 0x1bec15185850b5e 0x10dc35f87230c72 0xe941d181950336 0x2760a5883f056e) (w 0x2743c9809701ed 0x20fc15b800305a6 0x168441a883d0296 0x1f7c41081911076))))) (q (q (q (q (w 0xd441c409d818a 0x132426887930eb2 0xe8c2588123033e 0x27201ac837074e) (w 0x25ac01a40f78b4a 0x2c201ac84314f6 0x41454f826902fe 0xc3c180800301c2)) (q (w 0x78411a40b184d6 0x29ec42181238602 0x20e444886b90dd2 0xea41d283a30162) (w 0x20d40a5883f1076 0xa058c0c501ee 0xea41d180350082 0x2c441d814b107e))) (q (q (w 0xd604e85a3018a 0x1fdc06081f10005 0x11e201ac83d006a 0x244c0e3852d016e) (w 0x1e2a020c9ff19ae 0x11ac294409d832a 0x94466a82388163 0x24440818316816f)) (q (w 0x3d41ea853a8183 0xc082823f098e 0xc0f88daa818b 0x29617c80a481eb) (w 0x1c207bc8c30bf5 0xd4133414b842a 0x66e01a862c8323 0xeb20cec0350a3d)))) (q (q (q (w 0xd435241c7806a 0x81e01a86aa83f7 0x1fc210ec0350cc5 0xd410b4223806a) (w 0x8e601a8c5a842f 0x356a11dc03519bd 0xd433f4243806a 0x97601a8b7084a3)) (q (w 0x7206fc03501bd 0xd4063401d806a 0x6e01a801a818f 0x8fa01ac03502cd) (w 0x69429141678dbe 0x194c32486d702a2 0x44465d8b370caa 0x50c1954267866a))) (q (q (w 0x894007427f83e2 0xc040db82c3058a 0x390c2118081009e 0x290413b85110e86) (w 0x131c42783b707aa 0x1d9c09984e713c2 0x5cc0c5878104ce 0x21a441781b3047e)) (q (w 0x201411884c9029e 0x3e08289db04fe 0x53c007809d0f41 0x2654060400f82ce) (w 0x50c32a84eb100a 0x1b7c0dc823101d2 0x3c417823f02e6 0x634289404f8216)))))) (q (q (q (q (q (w 0x41402787a1027e 0x131c07680e0809f 0x3c027816704d2 0x6cc077400f820a) (w 0x20613582e8809f 0x25b202bc42d00ad 0x3406e409d89a6 0x3633381990146)) (q (w 0x1d52070c1d309ed 0x3a6407878f1a3e 0x3b60198cd71bc9 0x22f458185d904f5) (w 0x1a4c496805281df 0xfa405e803e80a7 0x2f6224818e807f 0x414134812905ed))) (q (q (w 0x22ac26485fa8253 0x59e50b83b4827f 0x3120c6c13313c1 0x71c38442258216) (w 0x3f407d83ef082e 0x149c291899b0bfa 0x2424388815102a6 0xc5c34586850c96)) (q (w 0xcec001825f05a6 0xb4c07f40fb89c2 0x3f610a8d0d0636 0x28e207fc4170339) (w 0x30436c41c7803a 0x99604882648463 0x192c31b869301bd 0x99e0cd88f881bf)))) (q (q (q (w 0x9ee0f581e9054d 0xa126c24d049d 0x33f45a5424f85fe 0xa060cf875684ff) (w 0x29d2144c23116b5 0x1a5c32a8cf706ca 0x1a5a145c3370182 0x385a146ccf70182)) (q (w 0x6cc082818f189a 0xadc12e418f901e 0x1b842d181b7012e 0x11240c78ccf16b6) (w 0x203c409859b1036 0x63e6b388150f5e 0x34c0fa81f70099 0x3d20fbc1050442))) (q (q (w 0x168c0db8bdf07ae 0xa2a0c7c59b031e 0xa2e6678d650242 0x4a2147c23f199d) (w 0x132406c8da503ee 0x1b6408580c08253 0x4a4148cc39018a 0xa22094c0270fe6)) (q (w 0x11240948ccf0242 0x203c3f980271036 0x166c0c78d670366 0x293c1b2828c804f) (w 0xc06282d30216 0x9c1458001066e 0x9e6b6818f1ace 0x4a60f482a10f99))))) (q (q (q (q (w 0x9e6b485a1004d 0x4ec03489e5064d 0x13b417b8a29072e 0x14a40fb89bd0c3e) (w 0x28bc36980d31672 0x1a60828277047e 0x3a460780171575 0x46c2c1843281d3)) (q (w 0x3a466b8075089a 0x206406386bf0e0a 0x25c1eb82b70f5e 0x359c5ef80af01ea) (w 0x168c66781b70b36 0x35a40d9802700d2 0x132405840278146 0x9e01380b880d3))) (q (q (w 0x494058ca5b04ad 0x16c41428196824b 0xcfc1a1839917ea 0x1d843a687630aba) (w 0xda09dc3450ece 0x132430c85290b1e 0x25d462b85fd0bb2 0xe7434b86991156)) (q (w 0x76c71c40378aba 0x65e0d08328831f 0x8fa0d0c14300cd 0x24dc64941db82e6) (w 0x145423d84031606 0xef40b984d10a26 0x76c66780a3101e 0x7a62cf81b7102e)))) (q (q (q (w 0x1cc464980350d7d 0x145407481dd0806 0x6dc0f488130022 0x20540b981b30b3e) (w 0x28c40783bd0f5e 0x205c40f81db199e 0x7b45134011804e 0x144c28a800303bb)) (q (w 0x144a008c1730022 0x7a61bd861d03da 0x14a008c0110171 0x5cc1cf8991036a) (w 0x144c0f6815c83ef 0x5cc03380070006 0x34f403a415d8146 0x35b43bf884d0612))) (q (q (w 0x167c0db8d6702ba 0xda41b281790c2a 0x6d422e415d8146 0x86a0dac9630892) (w 0xe7464a854d0686 0x7bc34e890d0dd6 0x1b9433686d10d9a 0x254111819b1606)) (q (w 0x5f40da87cd10f2 0x4c43ad409582f6 0x4c61968345032e 0x7f40db82bb03ed) (w 0x2a3c19f83430262 0x21243dc855d0336 0x100c04a884f1096 0x333c289851508f6)))))))) (q (q (q (q (q (w 0x19c11f80d9002a 0xc3c0bd817d02e6 0xdc0ec88c8812b 0x36bc6d58d6d13f6) (w 0x144c0488515005a 0x18540b98d67012a 0x28c1b4836502f2 0x4412f802702ba)) (q (w 0x26cc090828e806f 0x37204accf90ee6 0x30c45ad40dd8442 0xdc06e80948263) (w 0x440bc836706ca 0x115c537401182e6 0x3e406981f4806f 0xc040828143012b))) (q (q (w 0x131c1db8e4281a7 0x6dc04b80d301bb 0xbda07cc1050b3e 0x2f440980e381c6) (w 0x195c4ba8ba90e62 0x204a0a1c1b30376 0xedc201818f04da 0x131c2648511182e)) (q (w 0x7fc11f826913ae 0x22c398830101a6 0x3e440d855d0286 0x207c0d98105014e) (w 0x34e051880f102e 0x19c04e85350ea9 0x3e6051880f102e 0x3e44098cd701d1)))) (q (q (q (w 0x156c2dd8595176e 0x33d42a382af0e62 0x9242c6858911ee 0x27a421f83011032) (w 0x195c37484f1121a 0x25c0dd87d30caa 0x207c0d9859f036e 0x203c0698ccf077a)) (q (w 0x9b2074c8170146 0x19c06c8b590b06 0x335c23e8de081f3 0x2e8c40c80f91026) (w 0xef4074881b0aba 0x205c40780d3199e 0x34e05181b3103e 0x37608281a101b9))) (q (q (w 0x3746b6830905ed 0x2f7c39e82b50e82 0x6dc30a81b31ace 0x28c05381050b3e) (w 0x3a604b8bde814f 0x167c0db80a3014e 0xf041b1839e814f 0x325456e8b0281f3)) (q (w 0x359c6d78bdf01da 0x1a4c07c82b50e82 0x195c3298927121a 0x28c01381bb0caa) (w 0x333c2cf81b70c2a 0x167c0db80a701d2 0x9c00880d30146 0x35b403488bc814f))))) (q (q (w 0x8d40ff80dd0bb2 0x28c5ef8daf0602 0x333c07680ee80d3 0x25d45d4874100d2) (w 0x195432b88ab124e 0x2f7c6d783010376 0x11242c840698146 0x35b206ec05b01b2)) (w 0x8d42ec80dd01c6 0x27c46b38301020a 0x3760518bdf01ea 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14429896758),(1,178),(2,123709487775768),(5,1458263),(6,1695883),(7,131955825270896),(8,1116994966531596315),(9,16174653495),(11,9150422813657874776121),(12,14362787926),(13,6510901100099409209559073666826257),(14,18943588268311194510422012578471624727),(15,15101264079),(16,136904365736104),(17,1040449723637686422),(18,1116992773749678110),(19,136354945515551),(20,123707608793247),(22,12483526684),(23,8265105228602035347534),(24,14161666199),(25,1008923976758403161),(26,130869909614858166656557073),(27,4169432588350281678865),(28,134156526657739),(29,1117024661197946937),(31,1188994835135143942),(32,1013412731234263193),(34,36574175471427284195876889),(35,614090803521236687583271452728),(36,15168364691),(38,15168364722),(39,8301854571868054609943),(41,1445740148687560726),(42,36574175471421784959868953),(43,100953570727747032017616910),(45,9150666050926625734753),(46,103366957998188231465033759),(48,11437274089914821189654),(49,134155653832872),(50,4464634536726975143992),(51,1035928528602734689),(52,313090685830145958794177984227248911368206),(53,124259243868342),(55,12550815901),(56,11437526309087280939033),(58,12483428368),(59,1945599024791339022),(60,16711958738),(61,554652149332885408491537424398),(62,16174768309),(63,5030631862445306618670890688716847),(64,64986588923848540422348935),(65,4464508418342739394598),(66,2039994),(72,1745107),(74,124258907996294),(77,1859630),(78,31133418915283602346598425),(79,6715330995445109481526),(80,1966293),(81,1695927),(82,2373319253934111589751169952874530),(83,9150670530336996728863),(84,824246153520562329),(85,8855256894083166822423),(86,846820507706706249576388157522),(87,1523813),(88,123709622509775),(89,846820506821127387566534443087),(90,1466515),(91,9187487472683981283480),(92,1523894),(93,1540347084393595031),(94,7748141471047520346126),(95,1080977166776803392),(96,231450956193814),(97,1974318),(98,15503909014),(99,1072086300081508007805330931743),(100,86744597003439445391958033),(101,34155991763778153507987503),(103,181),(105,614087779583189447417293692954),(106,86743637538542289527496718),(107,86448526675474818955157523),(108,837743755846754393),(109,2039996),(110,5030631862445638813233889160601704),(111,583992998906572183929797398953037060554762),(112,132506251944089),(114,299615645461887276137289482254),(115,7626800098753644282063944331755574),(117,116560246309013),(118,7896044212801093058649),(120,15168323701),(121,6288161063098064325695458599387167),(122,16107626608),(123,1400686012351053880),(125,36573695829036676816248854),(126,7261870192064704909931283600498710),(127,3689767695692180553756),(128,16711876777),(129,51),(130,1761491),(131,524949750410494393777518755992),(134,130872972157190267312922638),(135,34154552733074675485499430),(139,136903694647468),(141,13577312604387052888081),(142,123708749635737),(145,16711991511),(146,127008694264015),(147,554661820739554943554306932761),(148,11142914320168420458531),(152,871582330806962871306946273334),(154,2040024),(155,87421711753366),(156,968358042658750528),(157,7464521014881514681577958692855865),(159,1896134748255715384),(162,65289927304997658451706002),(163,102816619380886),(164,1171520),(165,93696215596118192817561625),(167,14429577351),(170,15975276715387683766280),(171,111611974221965),(172,103669853657478479611355161),(175,837722862978261056),(176,87971601817735),(177,12550856782),(178,34155733468823776118898735),(179,968390482211733654),(181,62870562857093628412641416),(182,12618550275370731888671),(183,106394622747099001271402576),(184,16711647413),(187,79172421369905),(191,8486475169637500330190),(192,1013406134097363089),(194,1013410532143874201),(195,96218006151307),(196,103367622153040725921095702),(198,968389382498361479),(200,264949393471234821048244518918),(203,6789226074074258546785),(206,3689767695691845009436),(207,12618117929805699014681),(208,8486470648441726771297),(209,4464404832802530803750),(211,15502671918),(212,1116992772810154000),(213,3209981194295308443662),(214,102816350814342),(215,2398328957002448101393),(216,1532051),(219,1425454),(223,1540350375411466262),(224,1117024664419123305),(227,18943588268311194510422012579210027042),(229,9150296712870456139806),(230,12282405043),(237,1761307),(238,131955556966579),(239,16376414418),(240,2040053),(243,2007253),(244,12013748285),(246,16443400371),(248,12550856883),(249,12282388627),(252,2040044),(253,1824012830304206920),(255,15168364757),(256,1695790),(257,9150409306712719835270),(259,1837523629186318408),(260,16711885015),(261,136355885244595),(263,136905372623048),(267,255045873156951779398740230154),(268,116011094728858),(270,1769969634775760968),(271,15168348347),(274,15503908887),(275,932332544376094855),(276,136904365793461),(277,13691846810),(278,8338770594511855861814),(279,16711958706),(280,194067560849430),(281,1035927981531660455),(283,13423034507),(284,15089589791726120427526),(285,14942074387581001416719),(286,98968060395688),(287,1761434),(288,34156139337725794375401519),(289,15052993577442286829597),(290,16711876792),(291,61146921975065661993044060364001869858),(292,15168102581),(294,1851573),(295,1548469),(296,34456525915544701768908806),(297,15168102547),(298,1745102),(300,136903694663832),(301,16712007896),(302,1072086299564922611997169934350),(303,115),(306,16711958741),(307,2028401908288117789427740214116358),(308,14497276054),(309,14429937823),(311,1117015867454496920),(312,95669055742090),(313,15100797085),(314,29319661219454987001913369),(315,14430118094),(317,166029410197518),(318,15054083459546891345990),(319,3209985700643714883598),(320,103368765932232590506852407),(321,968389930576674995),(323,1585320400987488281),(328,571993282082051031527563132983),(336,11142342363015744405542),(355,1080987069696835665),(356,1085466478256726161),(384,1884387),(385,113643491678320666228826199),(390,131951059410991),(429,1441187618644942865),(451,247606446115881701997610811420),(457,2398324453952576544793),(481,12027736546106405347334),(526,12550783123),(563,65289410679054060817121415),(567,289712427268365146958739079202),(569,132505379938449),(645,36574175471422335386845231),(652,124808127209626),(663,123708548309149),(677,134152902312092),(687,4464404830053416173606),(781,14094540988),(792,15089887040847405711394),(794,3023169),(795,3514655),(796,3547439),(798,3318025),(799,12618009843414642122777),(804,3449113),(805,3514649),(809,3383583),(813,3547423),(834,3383607),(838,3547447),(846,3547457),(854,6899865994574729134214),(862,3514703),(868,1117015865104793657),(869,100616052662419),(871,3514711),(884,3449191),(892,1116972981198831736),(895,4169432578454677028881),(913,3383631),(917,222109201236019),(958,8486340029205837258813),(986,80273610948672),(987,842270998531358858),(999,13758619787),(1001,2914918868503522131982),(1008,1035945575864393792),(1010,1116992773347090489),(1032,8265105217604838694970),(1106,411078048925822023393198867443441444667426),(1108,2398328957551734112270),(1109,3449209),(1110,36573843430029008950460454),(1113,3383599),(1117,4464634536726706651192),(1127,4464634531777360625712),(1131,11142297321521979711530),(1134,34156139369243293977493518),(1135,1441214007528063023),(1136,1771099123350428106766),(1143,1013406134097330321),(1147,1771099123350428139534),(1148,122105197422654854925770786),(1153,2398346971950243561486),(1156,3514721),(1157,34155733486838174628380719),(1160,3449143),(1162,13893214362),(1165,4464634531777360658488),(1166,11843201539279130247199),(1168,115462278439071),(1171,3449175),(1172,2810143),(1173,3247018808625449877526),(1174,3383639),(1176,2547999),(1178,1292563332980850710),(1180,1771099121151404851214),(1183,9150593984536427307062),(1188,87971601784979),(1193,102815008735374),(1200,2398346971951317434382),(1209,2398328957551734079502),(1210,3481969),(1211,12550750365),(1213,1035929631336022183),(1223,136346555850807),(1224,2398346971951317467150),(1228,14094393503),(1234,11806461178466844139537),(1240,34154552728568326877552662),(1241,2398346976349900914710),(1250,892989),(1253,614086269569752754112901161119),(1257,136351656902713),(1258,8486470663288824971407),(1262,936862535503896711),(1264,968389382498336903),(1265,136904298930380),(1277,123709286867104),(1279,15101141152),(1282,16376537293),(1287,13577312604388730609711),(1289,1585320401323089945),(1292,2398328961401300058134),(1294,6715263390866586460175),(1296,3247018815222519644182),(1298,16376529100),(1300,6973675491067398676618),(1303,14094549196),(1304,2066283061724846407694),(1309,123709622419609),(1317,26599578080273431238426646),(1318,3209985700644520189978),(1319,2066283061724846440470),(1323,3247018808627060531226),(1332,1950088878576943126),(1334,111225344855148633803726895),(1337,134156593545422),(1338,1288077325875011610),(1347,963870386419859479),(1350,11437373169657520209951),(1359,65289927304997659861041304),(1362,1117005969499996217),(1363,7637771781922016583734),(1374,1855549572836237368),(1375,1544801198547673144),(1377,824246703410520199),(1378,13557522591),(1384,1720347),(1391,4169432579004432842800),(1394,827042477460455760500823244872),(1395,64987511270063823201181838),(1400,130305953980587),(1404,87421443252359),(1409,12618036865563303231567),(1425,103366643679391),(1430,136905305456840),(1436,15906521293),(1439,103366643761311),(1440,569517707961641409315949715604),(1441,1117022464121471155),(1445,1288077325875011598),(1453,1585333595798167632),(1459,98416425255046),(1467,1441187618846277661),(1479,64684246680382504472526987),(1480,963870386017198219),(1482,8523224525001234464906),(1484,8486511180284925698087),(1490,927828394320977935),(1492,13577312602188029632529),(1493,12617969311018801094687),(1496,3209985700644520189966),(1497,927828388952268815),(1519,13825949774),(1524,1974499),(1531,111225640025577860217970735),(1532,1121528809910419486),(1534,12483543070),(1535,136905372188702),(1541,132506252411092),(1546,1117015863091470423),(1551,1117015867252736089),(1553,75264635318065312367788238),(1560,8855364996965891448886),(1563,7600878300365559554063),(1564,1585329197751664719),(1566,1008925627905581208),(1570,6789226074074862731402),(1573,1117019159009247337),(1582,13557522589),(1592,1261651),(1595,8486430102296889712670),(1602,8486430115490425069607),(1607,9150620988537844391975),(1614,1441214007528095791),(1628,123617129618052973334986786),(1639,14362820694),(1641,123709555376335),(1643,15100747921),(1651,2066283055127776673814),(1658,11142189240628413808657),(1666,1771099121151404851217),(1674,1585333595798208599),(1675,3210026235790281293849),(1678,1288072927291629590),(1695,16174768301),(1697,13023946287331674546193),(1701,10551893424772149927961),(1703,927820692370874383),(1710,1441187618644992029),(1714,12483739702),(1715,16644522104),(1716,1523776),(1718,15033909344),(1720,106691651544554202632413198),(1722,1292599619347816473),(1729,8855473083357954695207),(1735,113643491624268673533354039),(1737,1121530463137374361),(1743,34155733468823774910734358),(1747,31132754692872166214721561),(1749,16107651184),(1751,15436562534),(1752,69521167673662056447795350),(1762,74961665925842512922214550),(1765,4169432588351825109009),(1767,87971601719435),(1769,9150512881256066572303),(1776,12483493912),(1780,8486466127797655748697),(1784,569517102317950776764696772622),(1787,4178567610929197779327296697917471),(1788,1914073827399778318),(1801,716156463458951214),(1803,1892398),(1818,819738700904136727),(1822,8744679977246288764950),(1823,75264635367604908268863694),(1824,132507057668302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x335c6b684490039 0xef449581131bc2 0x1d0406e8ccf01da 0x7043e480690116) (w 0x359c6d780f517be 0x9c0698615014e 0x6cc12f80a30022 0xcdc5268cce803b)) (q (w 0xc6b2806b05a6 0x4400e83011ace 0x6840cb4011804e 0x333c2688b02803b) (w 0x9e289823f08f6 0x972008c0111ad1 0x42034c63904f6 0x271446e406b810a))) (q (q (w 0x4d2045c2b71322 0x82471f40a78412 0x308a069c10503c2 0x37608281e10412) (w 0x38e29689ff08f1 0xc6c18c82ed04a1 0x16602c82150126 0x196c34681b9037a)) (q (w 0x1b44346814a8127 0x3b61de81c681d3 0x8ca077c47b0165 0xa7413840f5853a) (w 0x44e14e85a681f3 0x1eda0a1c29d12f5 0x2040db414b853a 0x57662281b68103)))) (q (q (q (w 0x1ab20bcc8ef036d 0xa7420e417b853a 0x5ae14e816a82fb 0x6da0c0c181036d) (w 0x61c0db401d803a 0x1c644848c38830f 0x3b20c7c55d0bfa 0x1f84140419789a2)) (q (w 0x1cc42ae86fe8337 0x68640b881b101e 0x2e420d9c37b01b5 0x7ac09441b583a2) (w 0x6f648a8b2c836f 0x7e20e0c30f0171 0x7be0d982410b1e 0x23422685870865))) (q (q (w 0x1e5208dccf50236 0x1e443cc87a103de 0x460088bfc83eb 0x7de13182b111ad) (w 0x2ff2051c0a30171 0x4b4709406b80d6 0x1de086807683fb 0x741968081008d)) (q (w 0x28c0d3883300b6 0x21403581c10fea 0x1f840af81c6803b 0x69c415801d199e) (w 0x202c3d98823017e 0x1d200ec25f0146 0x15746f0803703fa 0x36bc6b38449008a))))) (q (q (q (q (w 0x57419680a317be 0x1ac02d80070012 0x21470b80b9003a 0x760e080008013) (w 0x4140c7832d1b61 0x20ac051882301b2 0xde02d81411066 0x1324196816500fd)) (q (w 0x9a40a78db115ce 0xdc02d8141020a 0x28c004806b003a 0x7bc49f4037810a) (w 0x1fe4618880101da 0x7043fa87f30f56 0x333c004825f0146 0x65c4194045806e))) (q (q (w 0x1ecc41180bf1056 0x32a040c0a31016 0x13442ae8af9058e 0x1fe429807f1096) (w 0x204440b855d0195 0x2be46e940d9903e 0x1f520a7c4d1183e 0x53c07680cb0aba)) (q (w 0xadc09e83bd00ee 0x4dc09d40ed8892 0x1a744ba8c9d0efa 0x185437086db02ca) (w 0x3b443e816f09a2 0x20403f844901b2 0x2412f805b027a 0x11401b8ccf0146)))) (q (q (q (w 0x31201bc08500d6 0x1ac00e80458282 0x2640e4401d806e 0x1fe0518bde80b7) (w 0x2e5404381930391 0x7cc370832d021a 0xcc0058b5b02ca 0x1ac15b8ccf1ace)) (q (w 0x35a405c807f0892 0x2060048037003a 0xbcc1bf83631149 0x1a7431c8c9d036e) (w 0x32c00b86e10a7a 0x4b460a81651872 0x2e403f84490102 0xdc2a1806b0382))) (q (q (w 0x35a415b801d199e 0x266d580850012 0x35b200ec19300b5 0xecc08340098012) (w 0x38c297852d030a 0x4d201bc1cf0306 0x64c101405b89fe 0x1fe0bc8181027a)) (q (w 0x5c08e87cf02b9 0x28c40f81a1065a 0xc04129807f1ad2 0x5e004806b0172) (w 0x5dc5d4863516ed 0x1d45ef802d1896 0x80a040c0a30c2a 0x3660e7818702c2)))))) (q (q (q (q (q (w 0x1fc6b48081002d 0x2e4180825301b2 0x2146d5800900d6 0x1fe169822e802f) (w 0x1b2c6e78ac30405 0x28c089408183aa 0x1afc2194017802e 0x27ec4e5852881b3)) (q (w 0x28bc28883af083e 0x73401b854b03da 0xc05080450102 0x2e405180090022) (w 0x1be2004c085002e 0x2be400e894900ce 0x1da008c12d03a2 0x5e04682b50896))) (q (q (w 0x36bc1a28abf004d 0x37845ef8d671ada 0x28c11f8c1f1ad2 0x1ac05c81830152) (w 0x2b9c1378a2e803b 0x9a40828db113aa 0x28c03580b90282 0x49c2ec854a804f)) (q (w 0x1b5c496827c806f 0x1b82022cb5b1176 0x284c03284a102aa 0x111401f824303f6) (w 0x18c431e80450882 0xfe1a282b311f2 0x17ec23d85d914e5 0x1a5c49688ab1606)))) (q (q (q (w 0x11600480a30d26 0xe041d087af007d 0xdc1c28383008a 0x1d40088de1068a) (w 0xef400a813d002e 0x36bc019824900ce 0x2f7c6b380af1ada 0x30c5f4802d1ad2)) (q (w 0x28c03580b90012 0x460138ccf003a 0x1a5c60585d9027d 0x9241ad82550a96) (w 0x37846b48d67068a 0x3840618be900ea 0x2e405182730102 0x166c004801100d6))) (q (q (w 0xe72004c0850012 0xd7c00440118366 0x144c5788b42802f 0x62c1c88c5d00de) (w 0x6b4004401d8012 0xb60cc8008804f 0x22019c18b0011 0xdb40044037832a)) (q (w 0x1161bb8008807f 0x22032c3910011 0x7c4004406786f2 0x1be1b5800880d7) (w 0x2203ac38f0011 0x87c00440778432 0x21611480088103 0x22050c14b0011))))) (q (q (q (q (w 0x2cfc00440a3845a 0x2be4bb80088153 0x2205cc017070d 0x266400440e182f6) (w 0x3b6562800881c7 0x22083cb230011 0x5f400440298052 0x1f603e8008821b)) (q (w 0x2208ec9210011 0x51c004412782c6 0x4ee00b8158826f 0x22031c0630011) (w 0x6c4004413d9a7e 0x5061358008827f 0x22020c0410011 0x3c004414792a6))) (q (q (w 0x3e00b80588013 0x59a00bc0170125 0xe428a40598c36 0x24e01f80da8073) (w 0x214a035c06b0005 0x13443d2887d00ba 0x17600c80ad127e 0x144a056c13b033d)) (q (w 0x1bc001414b8122 0x1862037c51300ee 0x82c01cc0c30072 0x19e289806f00ce) (w 0x187c0f68b39145d 0xb40198a290c3a 0x19c1008003005b 0x1be049822e80cf)))) (q (q (q (w 0x19c04d81e10072 0x144c0f6803880cf 0xe603380370006 0x20ca033c0e71009) (w 0x74c01440778336 0x26e07987fc8127 0x28c2061c91d0739 0x17404d40e78216)) (q (w 0x26e00c8911124e 0x12da022c37b0089 0x4a43d940f381fa 0x2fc5ad40fd83d6) (w 0x135c19d80f68253 0x74057407180e2 0x3de19f8d5c803b 0x5c20a7c0690dc1))) (q (q (w 0x24a40c44155849e 0x283c43841599a3a 0x3820aec53d0a7e 0x57e01c81c50132) (w 0x3840e88099171d 0x7120afc03902be 0x26604c81c9036a 0xa8c1bd82610151)) (q (w 0x58634e8639193a 0x18664280610eb5 0xe40068b670141 0x3ce1de80f28143) (w 0x37c43fe809d0ea5 0x4ec31f41639462 0x1e643c68c770f4a 0x369c41541678e96))))))) (q (q (q (q (q (q (w 0x1d5c3c887f51046 0x1e640e5816482df 0x1d5c05f827482e3 0x1fe20bbc8271046) (w 0x20120bcc75b066a 0x25cc32a82b70182 0x5ee01c80971a3a 0xe419a80f30ec5)) (q (w 0x3ce37489271222 0x1ff43a9809d1001 0xe468e865501e6 0x20ac0748076813b) (w 0x8244e940778eae 0xb4c1418317028a 0x3a600180cf027e 0x352c32a89110222))) (q (q (w 0x1d5c41187f50f22 0x166c0bb40f38072 0xe43c880f30032 0x274c03f831a81e7) (w 0xc04415816f042a 0x44432a891101e6 0x1fd441187571a96 0x1ea03fc0390f22)) (q (w 0x34c00482b703de 0x203dc039012e 0xc06282d301ce 0xe404b807b13a6) (w 0x3ce08189b081cf 0x40e079859b109d 0x39c3ad87f90222 0x237c40240e78072)))) (q (q (q (w 0x18c0104145951a 0x18e0f080b70043 0x18c196859b0289 0x5ea05bc0190072) (w 0x1a4c05b89d30b36 0x195432982d31222 0xe468e800b019e 0x40c3fc40b78032)) (q (w 0x39c54380b70eb6 0x3a205bc07f0072 0x39e01c8d1d1262 0x39c08581051b89) (w 0x1ec05b830103fe 0x339a03dc00100fe 0x5e408880e983b6 0x1ec3ad87f9190a))) (q (q (w 0x1ee05b807f0072 0x27400582d302c5 0x2a1c00c8039012e 0x1a1404780de813b) (w 0xbc030827f0d16 0x1d6c3fc8c8502f2 0x2a1c04e88490f72 0xe405b807b0032)) (q (w 0x5c4004407b80fe 0x1e5401c859b03ea 0x1d2c03f878d066a 0x72c55e408f80f6) (w 0x1e8434280d30f4a 0x1e6419a80f30632 0x371204ec0390e96 0x7fc001828301ba))))) (q (q (q (q (w 0x42c05bc301049a 0x23c3ce8215013a 0x1ec03f878d0072 0x2fe42cd8166811f) (w 0x2a1c07987a10026 0x1d2c3c6808f0032 0xe412f807f00f6 0x1fe02780e680f7)) (q (w 0x23e03d87f51046 0x3a203fc07f0001 0x3cc004859b190a 0x1fc3fc8179009e) (w 0x23c03d80050072 0x11ec0b68258800b 0x249c518851313a6 0x2c32a82d3005a))) (q (q (w 0x208c3ab8bb31a96 0x2a1c00c80390fea 0x38f44f1404f800a 0x1f9412281f90992) (w 0xb4c04b8a31065a 0x96203fc0390016 0x144c404847b037e 0x1fc3a9802d1aea)) (q (w 0x34740058655124e 0x7a44d9407f8072 0x5e400582d3005a 0x1ec027807f0ff2) (w 0x160028a870032 0x13e001802d047d 0x1e942cd8c770159 0x2a1c07987a117fe)))) (q (q (q (w 0xe412f804f0032 0x143c8878d0e96 0xa44023400580d6 0x20cc27088230012) (w 0x1dda023c757104e 0x2dc00e810b01f6 0x274c41980470b36 0x1fd43ab8829014e)) (q (w 0xcb40314047904e 0x33c34682d3062e 0x209c14386e10016 0xb4c534404f8eae) (w 0x85431f800b0da2 0x2fc2cd882b0fc2 0x38d43fa8039009e 0x1d5c41380470032))) (q (q (w 0x209c1188128809f 0x20cc03b859b1066 0x6471a804f13a6 0x11e3fa8039008e) (w 0x278c30c842101d9 0x13e00281e1026a 0x1dc00c407b808e 0x11346fc86cc80ef)) (q (w 0x11ec3998d4f0966 0x145428981d50806 0x20bc41180370052 0x6471a84d70072) (w 0x11c3ab80050282 0x1da014c07b1066 0x20cc014859b0282 0x1401c87f500f6)))))) (q (q (q (q (q (w 0x11e01b81368053 0x3ca014c06b0051 0x1d7c3fe8077822a 0x40461e8a2480f7) (w 0x7840aa806306aa 0x100c076407f814e 0x8743578ae5011f 0x2b7c20d849907d6)) (q (w 0x11244858a6d1872 0x1a4c39182b7095a 0x25d40ae869b1212 0x3ca04ec8df0d32) (w 0x1d7c3fe80a7844a 0x29c3fc40ad8072 0x150c056809d0eb6 0x274c01c8029000a))) (q (q (w 0xe4089800900fe 0x1d6c03b87f8813b 0x1e0203bc07b02ca 0x221c438801d01f6) (w 0x201443487670156 0x27400c8c1f00ee 0xa401c807f13a6 0x1b4434e801080ef)) (q (w 0x11ec08084c90166 0x18c03c832d06aa 0x34c03e8be90032 0x4603b859b0052) (w 0xfa40d2849f01fd 0x5442918527073a 0x192c484869302a6 0x454030868b0d0a)))) (q (q (q (w 0x1d6c3fc8179005e 0x6401c80111092 0x1dc2cd802901a6 0x12dc23d80788023) (w 0xef418c868b0d9e 0x2e644328115066a 0x443af88470ffa 0x166c5f480d30032)) (q (w 0x4603b80290072 0x3e2017c1410009 0x14541bd80a900e6 0xb4c01b80391a2e) (w 0x85404140618016 0xe4030876b0ec6 0x64009800b05a6 0x44017859b183e))) (q (q (w 0x186002802900ee 0x176449680ef14e5 0x18e1ce891b0d26 0x11cc0a3802b02d5) (w 0x79404f809902be 0x18c1bd81070152 0x166c180801d0102 0x43403087f91012)) (q (w 0x274c03b8029006e 0xe40088c1f0032 0x13c008c005005e 0x640ee800a8053) (w 0xdc0a085150a26 0x1b40a3400b800a 0x14241d7840f1722 0x52c0a085151816))))) (q (q (q (q (w 0x14014800b006e 0x20ca002c06b0022 0x1fd4417882b00aa 0x8ec395400b8eae) (w 0x12cc24b897301ae 0x37a4467879d0ec6 0xc5c18c8c8f042a 0x22ac32480fd00ce)) (q (w 0x194c4598685125a 0xadc46f86930d2e 0x644e9800b150e 0xa62d080048023) (w 0x1c6c2fe402b8246 0x44400b855d09c2 0x1fd4413882b1066 0x274c01c87910eae))) (q (q (w 0x97c002842d024e 0x37140858316805f 0xb4c00081050d0a 0xbc46f80030d26) (w 0x10b409389d30072 0x2c454f402f800a 0xac0178003020a 0x24014830103fe)) (q (w 0xae002842d024e 0xac017c59d0009 0x13e48a8a248057 0xa418081e100de) (w 0xbe42374055800a 0xac41598bab092e 0x30c26b813b00e2 0x1f344438d830726)))) (q (q (q (w 0x1e84402876710e2 0x1544e9800b0022 0xac00c80390052 0x97c002842d024e) (w 0x89c070400b805e 0x4601c8037001a 0x4fc008803101c5 0x16002800b0053)) (q (w 0x20aa005c0970179 0xae411883302b2 0x392007c00f14e9 0x200461b82b71862) (w 0x1ff440488050ff2 0x18dc007402f8fea 0xe433986771222 0x323a007c12104be))) (q (q (w 0x25cc49c8055866e 0x7846c9802080c3 0x83a010c00502aa 0x4c03c81170a02) (w 0x62009c085000a 0xe2031c121047e 0x1c14123400b8016 0x1a419782790b0a)) (q (w 0x4845d8890311c2 0x44c01c4067856e 0x1c40f0804e80e3 0x4c010830100de) (w 0x78a009c0210602 0x50c0b4803d154e 0x140423383c90096 0x340de80310146)))))))) (q (q (q (q (q (q (w 0x7bc05a80eb0ff2 0xe4117807900de 0x9943fe87f5000a 0x36a025c8050602) (w 0x96a025c04b00ca 0x1e410785010ae2 0x84180804b000a 0x3441140138026)) (q (w 0x31408281390016 0x1684411404b800a 0x6409084d11b3e 0x20bc41980390096) (w 0x34552404b904e 0x4cc0058a19004e 0x31408282b70216 0xb4c00280390012))) (q (q (w 0x1f5404b80668013 0x263c19b8aa510ea 0xc16982b71432 0xec0bd400b8242) (w 0xe42a1800b109e 0x642d0800b8242 0x62004c0030012 0x28640858121018a)) (q (w 0x2443486c9056e 0x12c01c800305a6 0x53c09840098026 0x201415b87ff186e) (w 0x202400080190b42 0x4c3fe87f50072 0xadc50c40098012 0x13e5528df68097)))) (q (q (q (w 0x3472004c59b0011 0xfc02c4065926a 0x194031c10b00c6 0x19e16981050072) (w 0x3409c89e10f69 0x20ac10a80671046 0x19e08280050072 0x25c03280551461)) (q (w 0x2a940ed8a4e80ab 0x134169803900aa 0x7fc08280630602 0x1340338301009a) (w 0x4c18081ff0092 0x63401340498012 0x4140268049001a 0x1260048301000a))) (q (q (w 0x81c31b823914e9 0xeec20b868b033a 0x2d6c18d8015092a 0x1ed45d584b51a2a) (w 0x3436886e105a6 0x85400b8003027e 0x20cc415802b09a2 0xe43d98829104e)) (q (w 0x20a00bc12104be 0x214c423802b89a2 0xc1698055190a 0x642026c1210072) (w 0x29d464e80b902ea 0x18dc34981f70542 0xcbc3458685001e 0x43c18d80610666))))) (q (q (q (q (w 0x220c4438c8f056e 0xe443a887d0faa 0x3e00182d30242 0x5cc3678c711755) (w 0x13445468a4d0d16 0xc169800f066e 0xc01380150b3a 0x1674434400f801a)) (q (w 0x1b2400182d3021e 0x5c026800f1732 0x2401c80490032 0x2afc02e400f8026) (w 0x1a4c07b8216802b 0x1dcc32982b1080a 0xcc0dd88a90fa6 0x11ec28987ff02e6))) (q (q (w 0x24fc40187f5002a 0x56408c83bd186e 0x4c40487fd0ff2 0x6401c80091002) (w 0x85a00bc00f0002 0x6ec21b82b100be 0x1b4432a86b900d2 0x641de805d0136)) (q (w 0x23dc20282668067 0xcc23d8ad10fa6 0x84400b833f0322 0x200c3fa87ff0f56) (w 0x46408f83bd186e 0x20243fe87f902b2 0xe400488010026 0xb4c00780010032)))) (q (q (q (w 0x39042dd40178006 0x11ec2ad82c908e6 0x6bc00a88ad0e5e 0x24fc40487fd0fea) (w 0x20440087f9077a 0x400c8013005e 0x241808039001e 0x5600b8003019e)) (q (w 0x1af42a68589086d 0xa9c33986770dd2 0x541a1833f0322 0x200c3fa87ff002e) (w 0x46408f83bd186e 0x20243fe87f902b2 0xe400488010026 0x5600780010032))) (q (q (w 0x5cc1e489150455 0x11ec0188a21007a 0x14c0228c9c802f 0x3c4181402f8072) (w 0x5cc0dc86551156 0x75c0ab402f805e 0x92c10280cd01a2 0x10c01c80f513ba)) (q (w 0x5c0174031800a 0x2d040578108802f 0xbe00280910a06 0x10241da81e703bd) (w 0xf41e4802f0a22 0x5ac01880170216 0x10fc3978aa70086 0x142c0658dcb065a)))))) (q (q (q (q (q (w 0xc0400280390aba 0x6440088090ffa 0x4fc0678001127e 0x60068003004e) (w 0x24000859d1009 0x5400780130fea 0x1e84085804a8003 0x1e3401c859b018a)) (q (w 0x17ec1f080a48013 0x1b643888b5b1b1e 0x292c34282b70562 0xc5c50c89b30182) (w 0x3626885430072 0x1e540b2859b0f41 0x642d084d10072 0x252004c2d30012))) (q (q (w 0x1408280590266 0xac00c400f8102 0x8540d1837b001e 0xb4c00483010f3a) (w 0x1e3401c8003027e 0x1e643d280250f22 0x603580130002 0x14a2004c05b0009)) (q (w 0x14276812504ee 0x1acc1e18a56801f 0x16b465c81750bea 0x25d422a844d0322) (w 0xcc4109858504c6 0x238432b80d50192 0x4845a58bb11a0a 0x20bc186800f0032)))) (q (q (q (w 0x1ddc419859b0112 0x20a43fa882d0e66 0xc16980390f66 0x242a1800519ae) (w 0x113406c40138002 0x1cbc3fc80c70806 0xc3428a87ab0ffe 0x2e94016800b100a)) (q (w 0x3c00c85a10b36 0x1466b80030072 0x2e00980010012 0x3e00281d90081) (w 0x414669817f0a51 0x62009c00509da 0x85404480130356 0x1fd441587330102))) (q (q (w 0x335c00182d30072 0x3c0058301000a 0xfc30f40158002 0x132451d89151c7a) (w 0x48402a804f003e 0x335c00182d30072 0x4c00c8015000a 0x3c00583010102)) (q (w 0x22a009c0010012 0xe42ae8bf70b0a 0x7b40168512802f 0x302c51d8a050b3a) (w 0xd43828017100a 0x1cbc50e88091002 0x4c3d587ff1006 0xc01c80810012))))) (q (q (q (q (w 0x2c180800519ae 0x2e00a8001001e 0x166c3ca811b0f41 0x22cc39189750b42) (w 0x85434986990f3a 0xad43d2855f134a 0x1e7c66b87270012 0xb4c00587910f1a)) (q (w 0x400280390006 0x23c02b400180d6 0x2615b81610d7e 0x4a44118d4f1ae1) (w 0x1ccc00c80a108ae 0x744097812b061a 0x52401b81c5028e 0x209c4168833105e))) (q (q (w 0x2e00080050072 0x14642b780bb0ab1 0x1b411b86d1023a 0x8f40138161041a) (w 0x1d4095808712c2 0x41c0e181c506f6 0xe415b8037000a 0x140978022801f)) (q (w 0x6a40858a188027 0x21c04681470e5e 0xadc00182d30012 0x1fe46a18b5a8013) (w 0x24423873710a6 0xe400781d1058e 0x2c0678003000a 0x400980190042)))) (q (q (q (w 0x1d0c00d83a08013 0x42c0e181d1061a 0x213c3e68887001a 0xec43488710f02) (w 0xe400e8009100a 0xc1698005029a 0x6401b80210016 0x282004c0010026)) (q (w 0xdc00480110256 0x166c09f8001000a 0xe401481128013 0x2005c0090002) (w 0x56c200400d8282 0x1b41ee81c50392 0x8ac2078051000e 0x186450285b50b66))) (q (q (w 0x3b409e81ed047a 0x33c001800501c6 0x340058001006e 0xa400040038012) (w 0x1400080930006 0xc09680468007 0x50002 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h16 h59 h61 h95 h96 h97 h109 h110 h111 h114 h117 h123 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4044,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z902 82),Z1850,Z3112⟩,⟨⟨(R Z295 u66 66),(R Z4159 u117 117),(R Z295 u66 66),(R Z295 u66 66)⟩,(R u18 Z1089 18),(R u109 Z2091 109),Z3561⟩,⟨Z486,(R u82 Z1322 82),Z2269,Z3830⟩,⟨Z647,Z1503,(R u61 Z2705 61),Z3957⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4065 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,Z948,(R u98 Z1937 98),(R u126 (R (R Z3228 u110 110) u125 125) 126)⟩,⟨Z332,(R (R Z1151 u31 31) u55 55),(R u34 Z2137 34),Z3632⟩,⟨Z531,(R Z1388 u95 95),Z2435,Z3875⟩,⟨Z677,(R (R (R Z1631 u16 16) u31 31) u64 64),(R u127 (R u119 Z2849 119) 127),Z3977⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4097,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z982 18),Z2013,Z3395⟩,⟨(R Z378 u16 16),Z1202,(R Z2218 u111 111),Z3690⟩,⟨Z557,Z1411,(R u34 (R u18 Z2561 18) 34),(R Z3913 u117 117)⟩,⟨(R Z772 u111 111),Z1768,(R u61 Z2918 61),Z3999⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4122,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1023,Z2044,Z3491⟩,⟨(R u1 Z423 1),Z1277,Z2242,Z3764⟩,⟨Z606,(R u61 Z1454 61),Z2655,Z3932⟩,⟨(R Z826 u96 96),(R u34 Z1800 34),(R Z2990 u62 62),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4048,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z910 82),(R u109 Z1880 109),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z308,Z4165,Z308,Z308⟩,(R u82 Z1103 82),(R u109 Z2102 109),Z3577⟩,⟨(R Z510 u66 66),(R u82 Z1331 82),Z2273,Z3847⟩,⟨(R u109 Z653 109),Z1532,(R u61 Z2717 61),Z3962⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4071 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,Z953,(R u98 Z1950 98),Z3321⟩,⟨Z340,(R u119 Z1159 119),(R u98 Z2158 98),Z3639⟩,⟨Z542,(R (R Z1392 u95 95) u123 123),(R (R (R Z2482 u110 110) u111 111) u128 128),Z3898⟩,⟨Z700,(R u34 (R u1 Z1669 1) 34),Z2859,Z3982⟩⟩,⟨⟨⟨Z175,Z4106,Z175,Z175⟩,(R u18 Z986 18),Z2019,Z3434⟩,⟨Z400,Z1224,Z2223,Z3716⟩,⟨Z562,Z1424,(R (R Z2616 u55 55) u59 59),Z3918⟩,⟨(R (R Z776 u95 95) u111 111),Z1779,Z2946,(R Z4007 u117 117)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4137,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1051,Z2051,Z3498⟩,⟨(R u65 Z437 65),Z1286,Z2254,Z3787⟩,⟨Z613,(R u61 Z1467 61),Z2678,Z3937⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1812 34),(R u126 Z2997 126),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4054,(R u65 Z31 65),(R u65 Z31 65)⟩,Z924,Z1905,(R u63 (R u61 Z3135 61) 63)⟩,⟨Z315,(R u82 Z1113 82),(R Z2114 u97 97),Z3613⟩,⟨Z518,Z1349,(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3858⟩,⟨Z658,(R u126 Z1536 126),(R Z2778 u62 62),(R Z3966 u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4076 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,Z963,(R (R Z1979 u47 47) u55 55),Z3328⟩,⟨Z346,Z1184,(R (R Z2191 u47 47) u59 59),Z3649⟩,⟨Z546,Z1398,(R (R Z2487 u110 110) u128 128),Z3902⟩,⟨(R Z721 u110 110),(R u98 Z1736 98),(R (R Z2884 u55 55) u64 64),Z3986⟩⟩,⟨⟨⟨Z187,Z4111,Z187,Z187⟩,(R u82 Z1000 82),Z2026,Z3452⟩,⟨Z404,(R Z1233 u96 96),Z2229,Z3724⟩,⟨(R Z588 u16 16),Z1436,Z2624,Z3922⟩,⟨Z808,Z1789,(R (R Z2960 u123 123) u125 125),Z4011⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4145,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1072 u117 117),Z2055,Z3536⟩,⟨(R u65 Z446 65),(R u18 Z1297 18),Z2258,Z3794⟩,⟨Z617,Z1490,Z2690,Z3943⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1826 98),(R Z3015 u114 114),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z4060 u117 117),(R u1 Z90 1),(R u1 Z90 1)⟩,Z937,(R u34 Z1917 34),(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128)⟩,⟨Z328,(R u82 Z1121 82),(R u34 Z2128 34),Z3617⟩,⟨Z525,(R (R Z1366 u31 31) u59 59),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3863⟩,⟨(R u109 Z664 109),Z1617,(R (R Z2802 u114 114) u117 117),Z3972⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4085,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z971 18),(R u119 Z1987 119),Z3339⟩,⟨Z353,Z1192,Z2200,Z3683⟩,⟨Z551,Z1403,(R (R (R Z2539 u97 97) u114 114) u117 117),Z3907⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1751,(R u119 Z2891 119),Z3993⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4118,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1010 82),Z2034,Z3465⟩,⟨(R u1 Z414 1),Z1265,Z2235,Z3760⟩,⟨Z597,(R Z1443 u96 96),(R Z2644 u123 123),Z3926⟩,⟨Z816,(R Z1795 u97 97),Z2965,Z4017⟩⟩,⟨⟨⟨Z275,Z4154,Z275,Z275⟩,(R u18 Z1081 18),Z2060,Z3543⟩,⟨(R u65 Z452 65),(R u18 Z1306 18),Z2265,Z3823⟩,⟨Z621,(R (R Z1499 u95 95) u125 125),(R Z2694 u114 114),Z3950⟩,⟨(R u18 Z887 18),(R u98 Z1836 98),(R (R Z3093 u59 59) u64 64),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4045 u117 117),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z903 82),Z1852,Z3113⟩,⟨⟨(R Z296 u66 66),(R Z4160 u117 117),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1093 18),Z2093,Z3566⟩,⟨Z497,(R u82 Z1323 82),Z2270,Z3831⟩,⟨(R u109 Z648 109),Z1512,(R u61 Z2708 61),Z3958⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4067 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,Z949,(R u98 Z1938 98),Z3317⟩,⟨Z333,(R (R Z1153 u31 31) u55 55),(R u98 Z2145 98),Z3633⟩,⟨Z532,(R (R Z1389 u95 95) u123 123),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3881⟩,⟨Z679,(R u34 (R u1 Z1663 1) 34),(R u127 (R u119 Z2850 119) 127),Z3978⟩⟩,⟨⟨⟨Z172,Z4099,Z172,Z172⟩,(R u18 Z983 18),Z2014,Z3397⟩,⟨Z382,Z1211,(R (R Z2219 u111 111) u123 123),Z3697⟩,⟨Z558,Z1412,Z2594,Z3914⟩,⟨(R (R Z773 u95 95) u111 111),Z1769,(R u61 Z2919 61),Z4000⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4133,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1027,Z2045,Z3493⟩,⟨(R u1 Z424 1),Z1280,Z2250,Z3773⟩,⟨Z607,(R u61 Z1456 61),Z2656,Z3934⟩,⟨(R Z827 u96 96),(R u34 Z1802 34),(R u126 Z2992 126),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4050 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),(R u109 Z1887 109),(R (R Z3120 u123 123) u128 128)⟩,⟨Z309,(R u82 Z1107 82),(R u109 Z2103 109),Z3578⟩,⟨Z512,(R u82 Z1332 82),Z2274,Z3848⟩,⟨(R u109 Z654 109),(R u126 Z1533 126),(R u61 Z2718 61),Z3963⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4073 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,Z960,(R Z1955 u110 110),Z3324⟩,⟨Z341,(R u119 Z1171 119),(R u98 Z2163 98),Z3641⟩,⟨Z543,(R (R Z1393 u95 95) u123 123),(R (R (R Z2484 u110 110) u111 111) u128 128),Z3899⟩,⟨Z703,(R u34 Z1723 34),(R (R Z2880 u55 55) u64 64),Z3983⟩⟩,⟨⟨⟨Z176,Z4108,Z176,Z176⟩,(R u82 Z997 82),Z2020,Z3437⟩,⟨Z401,Z1227,Z2224,Z3719⟩,⟨Z564,Z1428,(R (R Z2619 u55 55) u59 59),Z3919⟩,⟨Z804,Z1780,Z2948,(R Z4008 u117 117)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4138,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1057,Z2052,Z3500⟩,⟨(R u65 Z440 65),Z1288,Z2255,Z3789⟩,⟨Z614,Z1478,Z2681,Z3938⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1813 34),(R u126 Z2998 126),(R Z4029 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4056,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z934,(R u34 Z1910 34),(R u63 (R u61 Z3137 61) 63)⟩,⟨Z317,(R u82 Z1114 82),Z2117,Z3614⟩,⟨Z519,Z1355,(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3860⟩,⟨(R u109 Z659 109),(R u126 Z1545 126),(R u126 Z2793 126),Z3967⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4077 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,Z965,(R (R Z1982 u47 47) u55 55),Z3333⟩,⟨Z350,Z1187,(R (R Z2193 u47 47) u59 59),Z3651⟩,⟨Z547,Z1399,Z2488,(R Z3903 u96 96)⟩,⟨Z724,(R u98 Z1739 98),(R u119 Z2886 119),(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4112,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z1007 82),Z2028,Z3460⟩,⟨Z405,Z1235,Z2230,Z3745⟩,⟨(R Z590 u16 16),Z1440,(R u119 Z2632 119),Z3923⟩,⟨Z810,Z1790,(R (R Z2961 u123 123) u125 125),Z4012⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4147,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1074 u117 117),Z2056,Z3539⟩,⟨(R u65 Z447 65),(R u18 Z1299 18),Z2259,Z3799⟩,⟨Z618,(R (R Z1495 u95 95) u125 125),Z2691,Z3944⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1827 98),Z3071,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4061,(R u1 Z91 1),(R u1 Z91 1)⟩,Z938,(R u34 Z1922 34),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z329,Z1126,(R u34 Z2131 34),Z3618⟩,⟨Z528,(R (R Z1367 u31 31) u59 59),Z2342,Z3864⟩,⟨Z665,(R (R Z1628 u31 31) u64 64),(R u127 (R u119 Z2837 119) 127),Z3973⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4091,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z972 18),(R u119 Z2000 119),Z3351⟩,⟨Z363,Z1197,Z2205,Z3684⟩,⟨Z554,Z1404,(R u34 (R u18 Z2551 18) 34),Z3909⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1754,(R Z2911 u128 128),Z3994⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4119 u117 117),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1011 82),Z2039,Z3467⟩,⟨(R u1 Z417 1),Z1268,Z2236,Z3761⟩,⟨Z598,(R Z1445 u96 96),Z2647,Z3928⟩,⟨Z818,(R Z1796 u97 97),Z2968,Z4018⟩⟩,⟨⟨⟨Z287,Z4155,Z287,Z287⟩,(R u18 Z1082 18),Z2064,Z3553⟩,⟨Z471,Z1311,Z2266,Z3826⟩,⟨Z630,Z1500,(R Z2695 u114 114),Z3952⟩,⟨(R u18 Z891 18),(R u98 Z1837 98),(R (R Z3094 u59 59) u64 64),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4046,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z906 82),Z1868,Z3117⟩,⟨⟨(R Z298 u66 66),Z4162,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1094 18),(R u109 Z2096 109),Z3572⟩,⟨Z498,(R u82 Z1325 82),Z2271,Z3832⟩,⟨Z650,Z1514,(R u61 Z2709 61),Z3959⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4068 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,Z951,(R u98 Z1943 98),Z3318⟩,⟨Z334,(R (R Z1154 u31 31) u55 55),(R u98 Z2151 98),Z3635⟩,⟨Z539,(R (R Z1390 u95 95) u123 123),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3895⟩,⟨Z690,(R u34 (R u1 Z1666 1) 34),(R u127 (R u119 Z2852 119) 127),Z3979⟩⟩,⟨⟨⟨Z173,Z4103,Z173,Z173⟩,(R u18 Z984 18),Z2016,Z3399⟩,⟨Z383,Z1214,(R (R Z2221 u111 111) u123 123),Z3703⟩,⟨Z559,Z1413,Z2604,Z3915⟩,⟨(R (R Z774 u95 95) u111 111),Z1770,(R u61 Z2929 61),Z4003⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4135,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1038,Z2046,Z3495⟩,⟨(R u1 Z426 1),Z1282,Z2252,Z3774⟩,⟨Z610,(R u61 Z1457 61),Z2670,(R Z3935 u117 117)⟩,⟨(R Z829 u96 96),(R u34 Z1803 34),Z2994,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4051,(R u65 Z28 65),(R u65 Z28 65)⟩,Z917,(R u109 Z1893 109),(R (R Z3122 u123 123) u128 128)⟩,⟨Z310,(R u82 Z1108 82),Z2106,Z3579⟩,⟨Z513,(R u82 Z1334 82),Z2275,Z3849⟩,⟨Z656,Z1534,(R u61 Z2720 61),Z3964⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4074 u96 96) u117 117),(R u65 Z117 65),(R u65 Z117 65)⟩,Z961,Z1958,Z3325⟩,⟨Z343,(R Z1176 u95 95),Z2170,Z3642⟩,⟨Z544,Z1394,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3900⟩,⟨(R Z719 u110 110),(R u34 (R Z1729 u2 2) 34),(R (R Z2881 u55 55) u64 64),Z3984⟩⟩,⟨⟨⟨Z184,(R Z4109 u117 117),Z184,Z184⟩,(R u82 Z998 82),Z2021,Z3439⟩,⟨Z402,(R Z1230 u96 96),Z2226,Z3721⟩,⟨Z565,Z1429,(R (R Z2620 u55 55) u59 59),Z3920⟩,⟨Z805,Z1781,Z2958,Z4009⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4139,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1063,Z2053,Z3505⟩,⟨(R u65 Z441 65),(R u18 Z1290 18),Z2256,Z3791⟩,⟨Z615,Z1479,Z2682,Z3940⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1814 34),(R u126 Z3003 126),Z4030⟩⟩⟩,⟨⟨⟨⟨Z88,Z4057,Z88,Z88⟩,Z935,(R u34 Z1911 34),(R u63 (R u61 Z3139 61) 63)⟩,⟨Z318,(R u82 Z1115 82),(R u34 Z2122 34),Z3615⟩,⟨Z522,(R (R Z1363 u31 31) u59 59),(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3861⟩,⟨(R u109 Z660 109),(R u126 Z1546 126),(R u126 Z2794 126),Z3969⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4079,(R u65 Z127 65),(R u65 Z127 65)⟩,Z966,(R (R Z1983 u47 47) u55 55),Z3335⟩,⟨Z351,Z1190,(R (R Z2195 u47 47) u59 59),Z3670⟩,⟨Z548,Z1400,Z2513,Z3904⟩,⟨Z735,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u119 Z2888 119),(R Z3988 u96 96)⟩⟩,⟨⟨⟨Z194,Z4115,Z194,Z194⟩,(R u82 Z1008 82),Z2030,Z3463⟩,⟨Z406,Z1260,Z2231,Z3756⟩,⟨(R Z591 u16 16),(R Z1441 u96 96),(R u119 Z2633 119),Z3924⟩,⟨Z812,Z1792,(R Z2963 u125 125),Z4013⟩⟩,⟨⟨⟨Z255,Z4149,Z255,Z255⟩,(R Z1075 u117 117),Z2057,Z3540⟩,⟨(R u65 Z449 65),(R u18 Z1303 18),Z2261,Z3800⟩,⟨Z619,(R (R Z1496 u95 95) u125 125),Z2692,Z3945⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1828 98),Z3091,(R Z4035 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4062,(R u1 Z99 1),(R u1 Z99 1)⟩,Z940,(R u34 Z1924 34),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128)⟩,⟨Z330,Z1129,(R u34 Z2134 34),Z3619⟩,⟨Z529,Z1370,Z2344,Z3866⟩,⟨Z671,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u127 (R u119 Z2840 119) 127),Z3975⟩⟩,⟨⟨⟨Z139,(R Z4093 u117 117),Z139,Z139⟩,(R u18 Z973 18),(R Z2006 u111 111),Z3357⟩,⟨Z372,Z1199,Z2211,Z3686⟩,⟨Z555,Z1406,(R u34 (R u18 Z2557 18) 34),Z3910⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1763,Z2912,Z3995⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4120,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1012 82),Z2041,Z3488⟩,⟨(R u1 Z420 1),Z1273,Z2240,Z3762⟩,⟨Z599,(R Z1446 u96 96),Z2652,Z3929⟩,⟨Z821,(R Z1798 u97 97),Z2969,(R Z4019 u96 96)⟩⟩,⟨⟨⟨Z288,Z4156,Z288,Z288⟩,(R u18 Z1083 18),Z2068,Z3559⟩,⟨Z472,(R u82 Z1316 82),Z2267,Z3828⟩,⟨Z632,Z1501,(R Z2696 u114 114),Z3955⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),(R (R Z3096 u59 59) u64 64),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4047,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z907 82),(R Z1877 u45 45),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z300,Z4163,Z300,Z300⟩,(R u18 Z1095 18),(R u109 Z2097 109),Z3575⟩,⟨(R Z509 u66 66),(R u82 Z1329 82),Z2272,Z3843⟩,⟨(R u109 Z651 109),(R Z1525 u62 62),Z2710,Z3961⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4070 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,Z952,(R u98 Z1944 98),Z3319⟩,⟨Z335,(R (R Z1155 u31 31) u55 55),(R u98 Z2157 98),Z3637⟩,⟨Z541,(R Z1391 u123 123),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3897⟩,⟨(R Z692 u16 16),(R u34 (R u1 Z1668 1) 34),(R u119 (R Z2855 u117 117) 119),Z3981⟩⟩,⟨⟨⟨Z174,Z4105,Z174,Z174⟩,(R u18 Z985 18),Z2017,Z3420⟩,⟨Z389,Z1215,(R (R Z2222 u111 111) u123 123),Z3706⟩,⟨Z560,Z1423,(R (R Z2615 u55 55) u59 59),Z3916⟩,⟨(R (R Z775 u95 95) u111 111),Z1777,(R u61 Z2931 61),Z4006⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4136 u117 117),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1039,Z2047,Z3496⟩,⟨(R u65 Z434 65),Z1285,Z2253,Z3784⟩,⟨Z612,(R u61 Z1466 61),Z2671,Z3936⟩,⟨Z830,(R u34 Z1811 34),Z2995,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4053,(R u65 Z29 65),(R u65 Z29 65)⟩,Z922,(R (R Z1901 u97 97) u117 117),(R Z3123 u128 128)⟩,⟨Z314,(R u82 Z1109 82),(R u109 Z2109 109),Z3602⟩,⟨Z517,Z1341,(R u109 Z2320 109),Z3854⟩,⟨(R u109 Z657 109),(R u126 Z1535 126),Z2753,Z3965⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4075 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,Z962,Z1965,Z3327⟩,⟨Z344,Z1182,Z2179,Z3644⟩,⟨Z545,Z1395,(R (R Z2486 u111 111) u128 128),Z3901⟩,⟨(R Z720 u110 110),(R u98 Z1735 98),(R (R Z2883 u55 55) u64 64),Z3985⟩⟩,⟨⟨⟨Z186,Z4110,Z186,Z186⟩,(R u82 Z999 82),Z2025,Z3445⟩,⟨Z403,(R Z1232 u96 96),Z2228,Z3722⟩,⟨Z574,Z1430,(R u119 Z2621 119),Z3921⟩,⟨Z807,Z1782,(R (R Z2959 u123 123) u125 125),Z4010⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4143 u117 117),(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1071 u117 117),Z2054,Z3506⟩,⟨(R u65 Z443 65),(R u18 Z1293 18),Z2257,Z3792⟩,⟨Z616,Z1481,Z2683,Z3942⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1815 34),(R u126 Z3004 126),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4059,(R u1 Z89 1),(R u1 Z89 1)⟩,Z936,(R u34 Z1916 34),(R u126 Z3221 126)⟩,⟨Z320,(R u82 Z1120 82),(R u34 Z2125 34),Z3616⟩,⟨Z524,(R (R Z1364 u31 31) u59 59),(R (R (R u109 Z2327 109) u110 110) u125 125),Z3862⟩,⟨(R u109 Z663 109),(R Z1547 u96 96),(R u126 Z2799 126),Z3970⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4081,(R u65 Z128 65),(R u65 Z128 65)⟩,Z970,(R (R Z1984 u47 47) u55 55),Z3337⟩,⟨Z352,Z1191,(R (R Z2196 u47 47) u59 59),Z3680⟩,⟨Z550,Z1401,(R (R (R Z2537 u97 97) u114 114) u117 117),Z3906⟩,⟨(R (R Z746 u16 16) u47 47),Z1746,(R u119 Z2889 119),Z3991⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4116,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1009 82),Z2031,Z3464⟩,⟨(R u1 Z411 1),Z1262,Z2233,Z3758⟩,⟨Z594,(R Z1442 u96 96),Z2636,(R Z3925 u96 96)⟩,⟨Z814,(R Z1794 u97 97),(R (R Z2964 u123 123) u125 125),Z4014⟩⟩,⟨⟨⟨Z262,(R Z4153 u117 117),Z262,Z262⟩,Z1076,Z2058,Z3542⟩,⟨(R u65 Z450 65),(R u18 Z1305 18),Z2262,Z3813⟩,⟨Z620,(R (R Z1497 u95 95) u125 125),Z2693,(R Z3946 u96 96)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1829 98),(R (R Z3092 u59 59) u64 64),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4063,(R u1 Z100 1),(R u1 Z100 1)⟩,Z941,(R u98 Z1932 98),(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128)⟩,⟨Z331,Z1135,(R u34 Z2135 34),Z3620⟩,⟨Z530,Z1381,(R (R Z2354 u45 45) u62 62),Z3868⟩,⟨Z676,(R (R (R Z1630 u16 16) u31 31) u64 64),(R u127 (R u119 Z2841 119) 127),(R Z3976 u117 117)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4095,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z981 18),Z2011,Z3359⟩,⟨(R Z377 u16 16),Z1200,(R (R Z2217 u111 111) u123 123),Z3688⟩,⟨Z556,Z1407,(R u34 (R u18 Z2560 18) 34),Z3912⟩,⟨Z755,Z1764,(R u61 Z2917 61),Z3996⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4121,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1021,Z2042,Z3489⟩,⟨(R u1 Z421 1),Z1274,Z2241,Z3763⟩,⟨Z600,Z1447,Z2653,Z3931⟩,⟨(R Z824 u96 96),Z1799,Z2981,Z4020⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4158 u117 117),(R Z294 u66 66),(R Z294 u66 66)⟩,(R u18 Z1087 18),(R Z2089 u45 45),Z3560⟩,⟨(R Z483 u2 2),(R u82 Z1319 82),Z2268,Z3829⟩,⟨(R Z643 u45 45),Z1502,(R Z2699 u114 114),(R Z3956 u117 117)⟩,⟨(R u82 Z901 82),(R u98 Z1840 98),Z3111,Z4042⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
