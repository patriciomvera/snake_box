import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2511130 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15369207836) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315234859) (lf 44535523139655) (lf 13872528070710125068344)) (node (node (lf 113809185431691) (lf 12482986042) (lf 113809185431691) (lf 113809185431691)) (lf 4094074931) (lf 12617996333166656798742) (lf 3244315)) (node (node (lf 14429642887) (lf 138553901154406) (lf 14429642887) (lf 14429642887)) (lf 11584834533905444192282) (lf 6376087631) (lf 3293523)) (node (lf 1876141) (lf 56630151012359) (lf 62129722712109) (lf 3424633))) (node (node (node (lf 11208302727) (lf 13825761358) (lf 11208302727) (lf 11208302727)) (lf 26941189349415) (lf 7583965261) (lf 14020102025498824900668)) (node (node (lf 10035389090457605750792) (lf 16107044928) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 34638441930803) (lf 8120901717) (lf 3309867)) (node (lf 32437539397651) (lf 33539064438813) (lf 893029) (lf 3375457)) (node (lf 100616656707719) (lf 1646665) (lf 1974503) (lf 3539327))) (node (node (node (lf 2885787659) (lf 16912769148) (lf 2885787659) (lf 2885787659)) (lf 35737416622125) (lf 5704933395) (lf 8658067521)) (node (node (lf 14161207443) (lf 126457662455886) (lf 14161207443) (lf 14161207443)) (lf 100617260679318) (lf 1117012018828214424) (lf 3326265)) (node (lf 51131384569883) (lf 1135011022027194524) (lf 1044962122311188646) (lf 3309929)) (node (lf 7046766601) (lf 15638012041) (lf 13577380161132188991536) (lf 131951059927056))) (node (node (node (lf 24740957888523) (lf 12214337590) (lf 24740957888523) (lf 24740957888523)) (lf 3691421747) (lf 5973385237) (lf 3449251)) (node (node (lf 47832447000599) (lf 15704342618) (lf 47832447000599) (lf 47832447000599)) (lf 136901614297269) (lf 68725718605901) (lf 3227973)) (node (lf 352291) (lf 680003) (lf 136905372803241) (lf 3457393)) (node (lf 58827831894059) (lf 5436448843) (lf 8121131093) (lf 126454038577176)))) (node (node (node (node (lf 1204363) (lf 136349911810076) (lf 1204363) (lf 1204363)) (lf 7315365933) (lf 12322848423588720623686) (lf 136905641107641)) (node (node (lf 11745239183) (lf 128655343566906) (lf 11745239183) (lf 11745239183)) (lf 7852204085) (lf 972895731106496662) (lf 3178789)) (node (node (lf 1253401) (lf 136355548954736) (lf 1253401) (lf 1253401)) (lf 102816351084699) (lf 1585337443887579224) (lf 3473751)) (node (lf 30239724216359) (lf 98531217821732469624815622) (lf 68727060930605) (lf 3375485))) (node (node (node (lf 13355835527) (lf 1335386) (lf 13355835527) (lf 13355835527)) (lf 11142112670088899674150) (lf 7583965201) (lf 139104597410012)) (node (node (lf 1812127763) (lf 14362001475) (lf 1812127763) (lf 1812127763)) (lf 11437260579666835947542) (lf 8120901657) (lf 3506479)) (node (lf 50031738707987) (lf 35738221912093) (lf 1941733) (lf 3490145)) (node (lf 127005338427527) (lf 5973352521) (lf 1925327) (lf 10939924496))) (node (node (node (lf 2885902347) (lf 11677491246) (lf 2885902347) (lf 2885902347)) (lf 62125695688721) (lf 6107586579) (lf 1056881)) (node (node (lf 7748434236364146507923) (lf 138552290541646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737953558569) (lf 50033349713947) (lf 3522875)) (node (lf 12684861581) (lf 4228341815) (lf 62129454243881) (lf 3441003)) (node (lf 15637749927) (lf 58829979623499) (lf 16175177905) (lf 10200834072))) (node (node (node (lf 112710479126669) (lf 12214550582) (lf 112710479126669) (lf 112710479126669)) (lf 3959873587) (lf 16443416787) (lf 3383707)) (node (node (lf 10256777027746147745798) (lf 15435874405) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 136901614280857) (lf 6241820701) (lf 3162439)) (node (lf 1400995) (lf 1745097) (lf 9150666052578913616040) (lf 3359091)) (node (lf 90068884478223274941366282) (lf 7315529805) (lf 112434676557187076642734132) (lf 138548666662936)))) (node (node (node (node (lf 1105927) (lf 12214255651) (lf 1105927) (lf 1105927)) (lf 15906218155) (lf 13893165199) (lf 136905573990584)) (node (node (lf 113811198697611) (lf 548928) (lf 113811198697611) (lf 113811198697611)) (lf 12148170901) (lf 1777753) (lf 3309861)) (node (lf 10330573028832560988168) (lf 103366643761306) (lf 1859683) (lf 3359067)) (node (lf 56628540203047) (lf 118210990497927) (lf 139104127639757) (lf 3506557))) (node (node (node (lf 7305658333200028598407) (lf 15436374118) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524510351) (lf 132505178579089) (lf 1139544861982818492)) (node (node (lf 5570256915) (lf 15704342595) (lf 5570256915) (lf 5570256915)) (lf 101717107957911) (lf 136903762043081) (lf 3309875)) (node (lf 10537361547) (lf 68723570745373) (lf 57731273252903) (lf 3342691)) (node (lf 8486322021408760414342) (lf 7047028745) (lf 1695919) (lf 9664200720))) (node (node (node (lf 11476770955) (lf 11677769774) (lf 11476770955) (lf 11476770955)) (lf 62126769446953) (lf 14228807826) (lf 3187075)) (node (node (lf 10182981059645284720658) (lf 126458199326806) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 66524279136281) (lf 12765570287405265141786) (lf 3408193)) (node (lf 10335993998) (lf 35738222010417) (lf 66528037642281) (lf 3178861)) (node (lf 15637881001) (lf 58829979607051) (lf 7852417075) (lf 102264782405656))) (node (node (node (lf 25839664226311) (lf 128655075131446) (lf 25839664226311) (lf 25839664226311)) (lf 102816619602099) (lf 14564368533) (lf 3293455)) (node (node (lf 12282175639) (lf 16107044965) (lf 12282175639) (lf 12282175639)) (lf 1116994424494424216) (lf 105181121517887267174711324) (lf 3440973)) (node (lf 10773348927599370633250) (lf 1876181) (lf 1630362445917470794) (lf 3506547)) (node (lf 129205167038635) (lf 14832738507) (lf 1117027413064843444) (lf 100066027552796)))) (node (node (node (node (lf 4764852231) (lf 524323) (lf 4764852231) (lf 4764852231)) (lf 12684992653) (lf 5436465225) (lf 2072701)) (node (node (lf 7600842263877932630150) (lf 827456) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 16443187381) (lf 8120901719) (lf 3309863)) (node (lf 10268876937) (lf 35738222026797) (lf 128658163130530) (lf 3490139)) (node (lf 88859811084653856798556166) (lf 127008023044231) (lf 139104127393965) (lf 3408255))) (node (node (node (lf 900803498022609030) (lf 16107462768) (lf 900803498022609030) (lf 900803498022609030)) (lf 11745452175) (lf 1728595) (lf 210015311609918)) (node (node (lf 12013707411) (lf 117661569302606) (lf 12013707411) (lf 12013707411)) (lf 101167352135846) (lf 136903761928345) (lf 3424567)) (node (lf 12550627475) (lf 139100906021037) (lf 1612345298024710182) (lf 3457383)) (node (lf 7046766631) (lf 14564335817) (lf 62129722695729) (lf 9664413712))) (node (node (node (lf 11476885643) (lf 131953073193006) (lf 11476885643) (lf 11476885643)) (lf 132503030833297) (lf 6241820755) (lf 3293443)) (node (node (lf 30238247673875) (lf 138552827412566) (lf 30238247673875) (lf 30238247673875)) (lf 66524816023593) (lf 8389369947) (lf 3522881)) (node (lf 10537345169) (lf 11806492703664705568816) (lf 136905372803303) (lf 3285391)) (node (lf 32438747504683) (lf 128656686547147) (lf 203417436438578) (lf 117657945423896))) (node (node (node (lf 43433863536647) (lf 12482773050) (lf 43433863536647) (lf 43433863536647)) (lf 819754100241744018) (lf 48934106587207) (lf 3277077)) (node (node (lf 12282159251) (lf 16913309820) (lf 12282159251) (lf 12282159251)) (lf 32439015923739) (lf 778331) (lf 3457359)) (node (lf 1417385) (lf 56630151028807) (lf 1062978719843958954) (lf 3342709)) (node (lf 8633859947400709554314) (lf 15906611405) (lf 66528305946681) (lf 113260167282716))))) (node (node (node (node (node (lf 1138823) (lf 126454307012636) (lf 1138823) (lf 1138823)) (lf 4094042157) (lf 44535523139599) (lf 13872528070709319761976)) (node (node (lf 9731956871) (lf 12483076154) (lf 9731956871) (lf 9731956871)) (lf 7852171315) (lf 12617996332616565440534) (lf 3375389)) (node (node (lf 14429905047) (lf 131957099724906) (lf 14429905047) (lf 14429905047)) (lf 103916399648939) (lf 6376054863) (lf 3359063)) (node (lf 1876149) (lf 56630687883271) (lf 68726792478797) (lf 3449251))) (node (node (node (lf 13355786375) (lf 14362001443) (lf 13355786375) (lf 13355786375)) (lf 26941189349391) (lf 5436448785) (lf 14020102025498824769596)) (node (node (lf 7674638247921714299016) (lf 16643981376) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 31339772796967) (lf 5973385241) (lf 3359023)) (node (lf 50029725442067) (lf 68723570860061) (lf 958565) (lf 3408225)) (node (lf 127005875314855) (lf 5436416071) (lf 1974479) (lf 83572547584016))) (node (node (node (lf 1812062219) (lf 100067235512366) (lf 1812062219) (lf 1812062219)) (lf 35737416622121) (lf 6107619411) (lf 8658034801)) (node (node (lf 12013756563) (lf 128656685744206) (lf 12013756563) (lf 12013756563)) (lf 1515577) (lf 51133398278219) (lf 3359035)) (node (lf 51131384569869) (lf 4362592315) (lf 1908841) (lf 3342697)) (node (lf 11879653543) (lf 1663051) (lf 13577380161132188794928) (lf 136349106503696))) (node (node (node (lf 86321394720907) (lf 12214362166) (lf 86321394720907) (lf 86321394720907)) (lf 3959857203) (lf 7852499029) (lf 3482023)) (node (node (lf 47832446984211) (lf 16107044954) (lf 47832446984211) (lf 47832446984211)) (lf 101717107875993) (lf 51133398229021) (lf 3260741)) (node (lf 417827) (lf 811075) (lf 136904835670185) (lf 3482023)) (node (lf 58827026554891) (lf 6241755211) (lf 8121131061) (lf 128653061865496)))) (node (node (node (node (lf 1335435) (lf 138548935098396) (lf 1335435) (lf 1335435)) (lf 11879686315) (lf 12322848423588720623630) (lf 136904835801273)) (node (node (lf 13892722831) (lf 131953878499386) (lf 13892722831) (lf 13892722831)) (lf 7852236853) (lf 118761685926038) (lf 3195173)) (node (node (lf 48929945346069) (lf 138554572243056) (lf 48929945346069) (lf 48929945346069)) (lf 846779546229620890) (lf 1585337443887579216) (lf 3490135)) (node (lf 56628003282983) (lf 118211393167559) (lf 110016824868412175078228012) (lf 3391869))) (node (node (node (lf 11208417415) (lf 1876003) (lf 11208417415) (lf 11208417415)) (lf 11142112670088899674126) (lf 114912858316945) (lf 139104597409980)) (node (node (lf 3422740499) (lf 737347) (lf 3422740499) (lf 3422740499)) (lf 11437260579666835849238) (lf 103972048106303450790821912) (lf 3522863)) (node (lf 50031738707979) (lf 68723839311917) (lf 2007269) (lf 3514795)) (node (lf 127005875298439) (lf 7047094345) (lf 1925295) (lf 95667175669776))) (node (node (node (lf 5033385995) (lf 113261375242286) (lf 5033385995) (lf 5033385995)) (lf 35737416605713) (lf 102157552558725185994768402) (lf 8657969217)) (node (node (lf 15944596496403) (lf 14362034262) (lf 15944596496403) (lf 15944596496403)) (lf 35737953558553) (lf 12765570287955625001034) (lf 3277117)) (node (lf 8117414155484147122316) (lf 4228341807) (lf 66527500755017) (lf 3457387)) (node (lf 12416589993) (lf 58829979639883) (lf 16175145137) (lf 10939990040))) (node (node (node (lf 918828892453707914) (lf 12214640694) (lf 918828892453707914) (lf 918828892453707914)) (lf 3691405331) (lf 14295916693) (lf 3162383)) (node (node (lf 10268893331) (lf 15436914790) (lf 10268893331) (lf 10268893331)) (lf 136901614182553) (lf 8389369933) (lf 3211591)) (node (lf 1466531) (lf 1876169) (lf 1925227) (lf 3391859)) (node (lf 90068884532266470469812234) (lf 5436448781) (lf 139104933028053) (lf 10469269532)))) (node (node (node (node (lf 2617319431) (lf 12215148598) (lf 2617319431) (lf 2617319431)) (lf 12685025453) (lf 936862535504150670) (lf 1121530463204868280)) (node (node (lf 11745222791) (lf 13825065024) (lf 11745222791) (lf 11745222791)) (lf 16443154611) (lf 5973401685) (lf 3326245)) (node (lf 12416393367) (lf 102816283967642) (lf 7181492323) (lf 3391835)) (node (lf 56628003266567) (lf 127008023109831) (lf 139104127639725) (lf 3539325))) (node (node (node (lf 84122371432583) (lf 15704342563) (lf 84122371432583) (lf 84122371432583)) (lf 11879702699) (lf 132505178546321) (lf 1056863)) (node (node (lf 5570453523) (lf 16107044931) (lf 5570453523) (lf 5570453523)) (lf 101717107859607) (lf 119311441666201) (lf 3326259)) (node (lf 12550643867) (lf 95509714816837451367415836) (lf 1612345848116297798) (lf 3359079)) (node (lf 1384489) (lf 14564270279) (lf 1080992568866095278) (lf 9664225296))) (node (node (node (lf 10403045515) (lf 15369355310) (lf 10403045515) (lf 10403045515)) (lf 62126769446929) (lf 14363025554) (lf 3195139)) (node (node (lf 954862087519248530) (lf 128657222615126) (lf 954862087519248530) (lf 954862087519248530)) (lf 35737953542169) (lf 1810525) (lf 3440961)) (node (lf 1286297) (lf 96718788228421268288241712) (lf 108807456308923179341512744) (lf 3244397)) (node (lf 15637749897) (lf 99740291233316286277107722) (lf 6644457523) (lf 10201071640))) (node (node (node (lf 43431850270727) (lf 131953610063926) (lf 43431850270727) (lf 43431850270727)) (lf 100617462112403) (lf 16443482325) (lf 3490065)) (node (node (lf 14429659287) (lf 16108003440) (lf 14429659287) (lf 14429659287)) (lf 1531963) (lf 139103053717661) (lf 3359055)) (node (lf 1384611) (lf 125358554317000) (lf 1630362445917470762) (lf 3539315)) (node (lf 102816082649227) (lf 15906480331) (lf 1135041811574325428) (lf 102265050841116)))) (node (node (node (node (lf 2617434119) (lf 1335360) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 7583965263) (lf 68727329366109)) (node (node (lf 1187857) (lf 1876032) (lf 1187857) (lf 1187857)) (lf 16443220149) (lf 5973401625) (lf 3326247)) (node (lf 14564139161) (lf 35738222026781) (lf 1876069) (lf 3539291)) (node (lf 88859811120682653817520134) (lf 963883583378350214) (lf 9298240007368016167084) (lf 3441023))) (node (node (node (lf 900812294115631238) (lf 16643981347) (lf 900812294115631238) (lf 900812294115631238)) (lf 11745419407) (lf 50033618231379) (lf 8658067577)) (node (node (lf 14161191059) (lf 13825163342) (lf 14161191059) (lf 14161191059)) (lf 101167352135830) (lf 977398781112287384) (lf 3473719)) (node (lf 12550627467) (lf 139100906021021) (lf 15638257831) (lf 3506535)) (node (lf 3825606697) (lf 15638077641) (lf 62129722499121) (lf 15369109520))) (node (node (node (lf 13624369291) (lf 136351119769646) (lf 13624369291) (lf 13624369291)) (lf 132503030800529) (lf 7852433491) (lf 3326211)) (node (node (lf 47830433718291) (lf 827482) (lf 47830433718291) (lf 47830433718291)) (lf 66524816023577) (lf 6241869853) (lf 3547567)) (node (lf 10470228112) (lf 11806492703664571351088) (lf 136904835915977) (lf 3375473)) (node (lf 58827026571307) (lf 113263389532298) (lf 203416228479026) (lf 10201284632))) (node (node (node (lf 9961448974183116652550) (lf 12482797626) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 837768498751226002) (lf 48934106488855) (lf 3162391)) (node (node (lf 14429642899) (lf 128658296356966) (lf 14429642899) (lf 14429642899)) (lf 11584834534455804051498) (lf 778327) (lf 3490127)) (node (lf 1482921) (lf 56630687899719) (lf 1941613) (lf 3252619)) (node (lf 1417261) (lf 15906480269) (lf 66527500640313) (lf 117658213859356))))) (node (node (node (node (node (lf 1204359) (lf 128653330300956) (lf 1204359) (lf 1204359)) (lf 3288702989) (lf 44535523106831) (lf 136905641238745)) (node (node (lf 96216999387271) (lf 15369453626) (lf 96216999387271) (lf 96216999387271)) (lf 4094107701) (lf 119311441649815) (lf 3490077)) (node (node (lf 118209782145159) (lf 136355146301546) (lf 118209782145159) (lf 118209782145159)) (lf 103916399648923) (lf 6241853521) (lf 3408215)) (node (lf 1026919682631073954) (lf 98530627489893313900199942) (lf 59930564993069) (lf 3187075))) (node (node (node (lf 10134610055) (lf 14362632278) (lf 10134610055) (lf 10134610055)) (lf 34637904994319) (lf 7583965257) (lf 14020102025498287898684)) (node (node (lf 1204243) (lf 16912449600) (lf 1204243) (lf 1204243)) (lf 31339772796951) (lf 8120901705) (lf 3408175)) (node (lf 32437539397643) (lf 35738221977629) (lf 1876195) (lf 3440993)) (node (lf 100617059360903) (lf 5973286983) (lf 1974447) (lf 85771570872336))) (node (node (node (lf 2885804043) (lf 102266258800686) (lf 2885804043) (lf 2885804043)) (lf 35737416622097) (lf 50033618214931) (lf 1056889)) (node (node (lf 14161240211) (lf 131955220676686) (lf 14161240211) (lf 14161240211)) (lf 35737953558581) (lf 51133398278171) (lf 3391803)) (node (lf 10478164998020038606868) (lf 4362592311) (lf 66528037642343) (lf 3359083)) (node (lf 12416524455) (lf 50033081294923) (lf 13577380161131920359472) (lf 138548129792016))) (node (node (node (lf 95117487743115) (lf 113261912113206) (lf 95117487743115) (lf 95117487743115)) (lf 3557187603) (lf 14564368595) (lf 3514795)) (node (node (lf 47832446984199) (lf 16643981402) (lf 47832446984199) (lf 47832446984199)) (lf 136901614297257) (lf 68725718605853) (lf 3293509)) (node (lf 811043) (lf 11953940565911115726914) (lf 9150666052579048063176) (lf 3506545)) (node (lf 58827831861259) (lf 7315497035) (lf 8389566549) (lf 131951596797976)))) (node (node (node (node (lf 1335443) (lf 11677319203) (lf 1335443) (lf 1335443)) (lf 12684992683) (lf 12322848423588720590862) (lf 136905574121688)) (node (node (lf 11745222795) (lf 136351925076026) (lf 11745222795) (lf 11745222795)) (lf 12416622771) (lf 118761685827734) (lf 3227941)) (node (node (lf 48932092846101) (lf 138555109113976) (lf 48932092846101) (lf 48932092846101)) (lf 103366643826858) (lf 1585337443887546448) (lf 3539287)) (node (lf 56628540153895) (lf 113812943986823) (lf 110016824881924623227781164) (lf 3416479))) (node (node (node (lf 13355901063) (lf 1335397) (lf 13355901063) (lf 13355901063)) (lf 11142112670088899641358) (lf 114912858284177) (lf 139104597278908)) (node (node (lf 5570224147) (lf 1876035) (lf 5570224147) (lf 5570224147)) (lf 11437260579116744491030) (lf 136903762043093) (lf 3162419)) (node (lf 10404224881745549475850) (lf 68723839311901) (lf 1892455) (lf 3539297)) (node (lf 6715398561535624495238) (lf 7047159881) (lf 1892559) (lf 100065222246416))) (node (node (node (lf 9597722763) (lf 117659421818926) (lf 9597722763) (lf 9597722763)) (lf 62126769446957) (lf 14363033811) (lf 1056833)) (node (node (lf 29139004497941) (lf 14362124374) (lf 29139004497941) (lf 29139004497941)) (lf 66524816023607) (lf 12765570287955625000986) (lf 3350935)) (node (lf 1269911) (lf 4228309039) (lf 66527500754985) (lf 3506539)) (node (lf 15637815465) (lf 50033081278475) (lf 1085497268139327664) (lf 95667712540696))) (node (node (node (lf 1171471) (lf 15369420854) (lf 1171471) (lf 1171471)) (lf 3959840787) (lf 14832836821) (lf 3211535)) (node (node (lf 100615582834835) (lf 15704342629) (lf 100615582834835) (lf 100615582834835)) (lf 833265998702641304) (lf 6241755165) (lf 3342663)) (node (lf 1859747) (lf 1745101) (lf 59930565173323) (lf 3424627)) (node (lf 102816082665643) (lf 7315628109) (lf 139104933028021) (lf 10940022812)))) (node (node (node (node (lf 1543626759) (lf 12482723875) (lf 1543626759) (lf 1543626759)) (lf 11879686285) (lf 1712209) (lf 136904768684216)) (node (node (lf 13892706439) (lf 14362001472) (lf 13892706439) (lf 13892706439)) (lf 12685090997) (lf 48934106603545) (lf 3162407)) (node (lf 14563877015) (lf 1548349) (lf 106993846205060452603936802) (lf 3440987)) (node (lf 56628540137479) (lf 118211393151111) (lf 139104396091597) (lf 3359103))) (node (node (node (lf 92918464454791) (lf 15704809578) (lf 92918464454791) (lf 92918464454791)) (lf 96218744414351) (lf 941365585509941392) (lf 1056831)) (node (node (lf 82814444134824463330082835) (lf 16643981379) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 100617327796375) (lf 136903762043033) (lf 3359031)) (node (lf 102814874558611) (lf 139100906021045) (lf 1612345848116297766) (lf 3408231)) (node (lf 3288670247) (lf 15638012103) (lf 1974385) (lf 113259361976336))) (node (node (node (lf 11476787339) (lf 126455514972206) (lf 11476787339) (lf 11476787339)) (lf 97318524526737) (lf 1744981) (lf 3227907)) (node (node (lf 954862087519273109) (lf 131955757547606) (lf 954862087519273109) (lf 954862087519273109)) (lf 66524816023605) (lf 6241869909) (lf 3473729)) (node (lf 1286289) (lf 11806492703664705601592) (lf 108807751456828358694338600) (lf 3309933)) (node (lf 8560118009301034123400) (lf 129206509478091) (lf 203417436569682) (lf 10201096216))) (node (node (node (lf 43433863553039) (lf 136351656640566) (lf 43433863553039) (lf 43433863553039)) (lf 102816485367955) (lf 16443416725) (lf 3522833)) (node (node (lf 100615582834823) (lf 16643981413) (lf 100615582834823) (lf 100615582834823)) (lf 33539064487979) (lf 139103053652125) (lf 3408207)) (node (lf 1417379) (lf 1630279) (lf 1630362445917274154) (lf 3277173)) (node (lf 129205167055019) (lf 14832771277) (lf 2039929) (lf 10469507100)))) (node (node (node (node (lf 4764917767) (lf 1335363) (lf 4764917767) (lf 4764917767)) (lf 8707709976289488486540) (lf 5436465169) (lf 68727329366077)) (node (node (lf 44533509398541) (lf 15435874368) (lf 44533509398541) (lf 44533509398541)) (lf 16443154581) (lf 48934106505241) (lf 3162411)) (node (lf 7969822186296669536392) (lf 68723839311931) (lf 827491) (lf 3244381)) (node (lf 100617059377319) (lf 1035941177416278150) (lf 8855504637150434525356) (lf 3473791))) (node (node (node (lf 900812294652502150) (lf 16644333688) (lf 900812294652502150) (lf 900812294652502150)) (lf 792729753094504590) (lf 5839167571) (lf 8658067569)) (node (node (lf 10403111059) (lf 13825253454) (lf 10403111059) (lf 10403111059)) (lf 828762948696850582) (lf 1117012018962530456) (lf 3522871)) (node (lf 837755303000948874) (lf 139100905971869) (lf 128108608413863) (lf 3178857)) (node (lf 7046832169) (lf 15638143177) (lf 62129454063665) (lf 126453501706256))) (node (node (node (lf 13624500363) (lf 138550143057966) (lf 13624500363) (lf 13624500363)) (lf 1080961228892078224) (lf 6241853525) (lf 3350935)) (node (node (lf 30238247673863) (lf 1876058) (lf 30238247673863) (lf 30238247673863)) (lf 94300641405253634983526424) (lf 68725718605909) (lf 3178821)) (node (lf 1335331) (lf 581699) (lf 136904835915945) (lf 3408241)) (node (lf 58827831877675) (lf 128656552321162) (lf 2007157) (lf 10201374744))) (node (node (node (lf 9961593089371192508422) (lf 113262180548666) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1482805) (lf 12617996333166656897094) (lf 3293463)) (node (node (lf 118209782145171) (lf 131956831289446) (lf 118209782145171) (lf 118209782145171)) (lf 11584834534455804051482) (lf 778319) (lf 3539279)) (node (lf 1876137) (lf 56630687948871) (lf 68727060930667) (lf 3375481)) (node (lf 3288703019) (lf 8707854109071898132620) (lf 13872528070710125199448) (lf 10469720092))))) (node (node (node (node (node (lf 1335431) (lf 131951865233436) (lf 1335431) (lf 1335431)) (lf 7315267629) (lf 43435743043599) (lf 136905641238713)) (node (node (lf 113809185431687) (lf 126456320278586) (lf 113809185431687) (lf 113809185431687)) (lf 3825639445) (lf 118761685926086) (lf 3522845)) (node (node (lf 7896026202252887867526) (lf 138554169589866) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 103916399583387) (lf 12987084340327049003088) (lf 3424599)) (node (lf 1368103) (lf 98531217785703672605851654) (lf 68727060930637) (lf 3219847))) (node (node (node (lf 11208351879) (lf 737315) (lf 11208351879) (lf 11208351879)) (lf 34637770711055) (lf 5436416017) (lf 139104664527037)) (node (node (lf 5570207763) (lf 13825065027) (lf 5570207763) (lf 5570207763)) (lf 11437260579666835947558) (lf 5973286937) (lf 3457327)) (node (lf 50031738724379) (lf 68723839311925) (lf 1908965) (lf 3473761)) (node (lf 127005875364007) (lf 7047028807) (lf 1925351) (lf 9663963152))) (node (node (node (lf 5033287691) (lf 11677466670) (lf 5033287691) (lf 5033287691)) (lf 62126769446959) (lf 5839151123) (lf 8658034753)) (node (node (lf 14161436819) (lf 136353267253326) (lf 14161436819) (lf 14161436819)) (lf 66524279136309) (lf 51133398212635) (lf 3506491)) (node (lf 10478164998020038606860) (lf 4362592303) (lf 62129454243913) (lf 3391851)) (node (lf 11342766217) (lf 58829174317131) (lf 16175177937) (lf 85772107743256))) (node (node (node (lf 95118293049483) (lf 117659958689846) (lf 95118293049483) (lf 95118293049483)) (lf 32439284424723) (lf 14832804051) (lf 3547567)) (node (node (lf 10256632912558071889926) (lf 16912449626) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 136901614297241) (lf 8389369941) (lf 3342661)) (node (lf 1368227) (lf 1679561) (lf 8855486620552901755048) (lf 3539313)) (node (lf 90067113590792198824411146) (lf 6241787981) (lf 8389566517) (lf 136349643374616)))) (node (node (node (node (lf 89070240874630) (lf 11678277678) (lf 89070240874630) (lf 89070240874630)) (lf 11611234445) (lf 12322848423038629232654) (lf 136905574121656)) (node (node (lf 13892706443) (lf 138550948364346) (lf 13892706443) (lf 13892706443)) (lf 12685058227) (lf 118211594469526) (lf 3260709)) (node (lf 10330573028832560988180) (lf 103366643826842) (lf 1585337443753328720) (lf 3211609)) (node (lf 30239724199943) (lf 127008023060679) (lf 139104396091627) (lf 3441021))) (node (node (node (lf 13356032135) (lf 15435874339) (lf 13356032135) (lf 13356032135)) (lf 11142112669538808283150) (lf 132505178595473) (lf 139104060407996)) (node (node (lf 3422773267) (lf 15435874371) (lf 3422773267) (lf 3422773267)) (lf 101717107957927) (lf 119311441764505) (lf 3277107)) (node (lf 10537361555) (lf 68723570810909) (lf 57731273482279) (lf 3162467)) (node (lf 8486285992611741450374) (lf 5973286921) (lf 1892527) (lf 102264245534736))) (node (node (node (lf 10403029131) (lf 11677679662) (lf 10403029131) (lf 10403029131)) (lf 35737416572945) (lf 117661972979858) (lf 3162371)) (node (node (lf 46731190542357) (lf 15369683030) (lf 46731190542357) (lf 46731190542357)) (lf 66524279136297) (lf 12765570287955624935450) (lf 3375425)) (node (lf 1237135) (lf 35738356260921) (lf 66528037642313) (lf 3539307)) (node (lf 12416524425) (lf 58829174300683) (lf 7852548179) (lf 100065759117336))) (node (node (node (lf 25839664226315) (lf 126456051843126) (lf 25839664226315) (lf 25839664226315)) (lf 92484965266054652776169490) (lf 16443449557) (lf 3244303)) (node (node (lf 10268893319) (lf 15705350250) (lf 10268893319) (lf 10268893319)) (lf 1116994424628740264) (lf 8389369885) (lf 3162443)) (node (lf 368681) (lf 1876173) (lf 59930564976683) (lf 3473779)) (node (lf 102815948431499) (lf 100344827939109294114947084) (lf 1135043461982748852) (lf 95667980976156)))) (node (node (node (node (lf 2617368583) (lf 12483584058) (lf 2617368583) (lf 2617368583)) (lf 15906250925) (lf 5436465229) (lf 1121530463204868280)) (node (node (lf 13892968591) (lf 737344) (lf 13892968591) (lf 13892968591)) (lf 12416622741) (lf 5973401673) (lf 3211559)) (node (lf 119307280507017) (lf 35738222026805) (lf 126459139874978) (lf 3473755)) (node (lf 88858040197222780681601030) (lf 127007486173319) (lf 139104396091565) (lf 3383707))) (node (node (node (lf 92919001325703) (lf 16107044899) (lf 92919001325703) (lf 92919001325703)) (lf 11745452199) (lf 1080978823225868432) (lf 778303)) (node (node (lf 10403094675) (lf 16912449603) (lf 10403094675) (lf 10403094675)) (lf 828762948696850582) (lf 136903762026649) (lf 3408183)) (node (lf 102814874558603) (lf 103916399599773) (lf 1612345848116068390) (lf 3424615)) (node (lf 3825541159) (lf 13490512009) (lf 62129722695761) (lf 117657408552976))) (node (node (node (lf 13624270987) (lf 128654538260526) (lf 13624270987) (lf 13624270987)) (lf 97318524493969) (lf 5973385299) (lf 3260675)) (node (node (lf 1237015) (lf 136353804124246) (lf 1237015) (lf 1237015)) (lf 35737953443865) (lf 6241869901) (lf 3506497)) (node (lf 1253521) (lf 11806492703664705601584) (lf 108807751488355205353373736) (lf 3342701)) (node (lf 1400875) (lf 113813212455051) (lf 203417436569650) (lf 113259898847256))) (node (node (node (lf 43433863536651) (lf 138550679928886) (lf 43433863536651) (lf 43433863536651)) (lf 102816619585683) (lf 1761367) (lf 3522835)) (node (node (lf 118209782161559) (lf 16644874360) (lf 118209782161559) (lf 118209782161559)) (lf 33539064422427) (lf 121510263619740) (lf 3440975)) (node (lf 1482915) (lf 47834058006599) (lf 1630361895557480490) (lf 3309941)) (node (lf 129205167022219) (lf 15906513101) (lf 66528306077753) (lf 10469531676)))) (node (node (node (node (lf 4765048839) (lf 13825064995) (lf 4765048839) (lf 4765048839)) (lf 1433647) (lf 62127843434513) (lf 14020102025498824900700)) (node (node (lf 10035389090457605750796) (lf 15704342592) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1499191) (lf 66526426882073) (lf 3244331)) (node (lf 1269787) (lf 33539064504349) (lf 860261) (lf 3318163)) (node (lf 96218610196615) (lf 1035945575462789254) (lf 1974507) (lf 3506559))) (node (node (node (lf 1138699) (lf 16912449571) (lf 1138699) (lf 1138699)) (lf 1450033) (lf 6107603027) (lf 1056893)) (node (node (lf 12013723795) (lf 15369617486) (lf 12013723795) (lf 12013723795)) (lf 101167352037526) (lf 1117012018962432152) (lf 3211577)) (node (lf 1286173) (lf 139100905906333) (lf 15503777959) (lf 3211625)) (node (lf 7046897705) (lf 14564270217) (lf 13577380161132188991568) (lf 128652524994576))) (node (node (node (lf 7453250302387237781643) (lf 102266795671606) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1466419) (lf 7852466261) (lf 3416479)) (node (node (lf 47830433718279) (lf 15435874394) (lf 47830433718279) (lf 47830433718279)) (lf 101717107974297) (lf 51133398294557) (lf 3195205)) (node (lf 319523) (lf 614467) (lf 136905372803273) (lf 3441009)) (node (lf 32438747488267) (lf 1679437) (lf 8389599349) (lf 15369175064))) (node (node (node (lf 9731956875) (lf 117660227125306) (lf 9731956875) (lf 9731956875)) (lf 3825639475) (lf 12617996333166656897046) (lf 3522841)) (node (node (lf 12282159239) (lf 136354877866086) (lf 12282159239) (lf 12282159239)) (lf 11584834534455803985946) (lf 6376087639) (lf 3162451)) (node (lf 1482925) (lf 47834057990151) (lf 62129722712141) (lf 3408249)) (node (lf 4094009387) (lf 1695823) (lf 13872528070710125199416) (lf 10469810204))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x211a487c5210b15 0x1ec2488c24904a6 0x244648887ab048e 0x106c489c4fd0811) (w 0xd741b18532922b 0x57c0b28534922f 0x246e1dc83729233 0x1cca48ec375090d)) (q (w 0x12a43f0491f8f2e 0x1b3a491c5451243 0x12a43f249258f2e 0x199c36c49279212) (w 0x248649088fe8db3 0x1b4c494c7830f01 0x1e043c1875e8da7 0xdca495c5c50ebf))) (q (q (w 0x1e5c35144b38966 0xd1c1a28842925b 0x24c63c18724925f 0x24d628689338f02) (w 0x15142fe49378c02 0x19a43ca86389273 0x24f63cb87209277 0x1c8449fc7970f29)) (q (w 0x250e28689418c72 0x1ef2361c7970d85 0x1ce24a2c8fd0852 0x252629c89478cc6) (w 0x18e449fc93f0ef9 0x1a8e49286a29297 0x1d6a4a6c2c30575 0x25463ca894f8f2e)))) (q (q (q (w 0xdca4a9c6390b8a 0x1d4a215c42b085a 0x162c34689558ef6 0x162c4aa86e092af) (w 0x1cac339458b86ca 0x8a24aac7650ce7 0x24ac49c49598322 0x24ae2a282530852)) (q (w 0x201a4adc24706b1 0x18e24aec8e309b6 0x199c3d0495f8f3e 0xc6c40349618c72) (w 0x2596214850c92c7 0x217a4b3c34b108d 0x232a4b4c343068a 0x21124b5c4f909f6))) (q (q (w 0x25b61a38343012e 0x21124b7c1e10455 0x250a4b8c3470686 0x25ce43f888d0932) (w 0x1f6426d81530ff5 0x142c24c84a91196 0x17ec2e249758a1a 0x1d6c1ac850d12ef)) (q (w 0x1ab24bcc6cf0e42 0x40c0a846ad8f0a 0x25f616682a692f7 0xf24bfc31d06a5) (w 0x253c39949818042 0x180c3af85c08e67 0x1d7e31d857d0a8a 0x260e10682110c55))))) (q (q (q (q (w 0x18524c2c6c30d9d 0xcec43c4987896a 0x1e343914989914a 0x2094007498b8f16) (w 0x210c04b8864931b 0x2646046800e931f 0x21724c9c8431026 0xd5a4c8c8411322)) (q (w 0x1cac39449958686 0x1be24ccc6d7132f 0x1cac37d46f98ec6 0x1ae2354c6a90df7) (w 0x1e5c388499b8cc2 0x1b1a4cfc721133b 0x1e3436246658cca 0x199633287188d8b))) (q (q (w 0x225a4d0c64d10f1 0x20a400749a38c9a 0x26964ce87889053 0x3a4d3c841001d) (w 0x205c007481b9036 0x19e43ac868e902f 0x1b9a068c0d102e2 0x19e634983650cba)) (q (w 0x1af23cdc79b0c71 0x12bc259496192c2 0x20a404788ba895f 0x26a633186a68967) (w 0x211a4d5c6d5045a 0x1ad24d6c8930b62 0x1ad615586cf0f2e 0x26be294852b0c51)))) (q (q (q (w 0x1c0a4d8c7830e0d 0x204c00747038f2e 0x26ce3b1879c9027 0x8b4353c6390d4e) (w 0x1aae33386aa936b 0x235a4dbc9b10ded 0x26e644a8867059a 0x21d24ddc1a70581)) (q (w 0x1c824dec8670932 0x1e343c549bf8e06 0x1afc3c3868a9383 0x20940c246bf82e2) (w 0x1b741b24825919e 0x14a4295862a9387 0x23e44208184938b 0x5c432e86929083))) (q (q (w 0xd9414386e70cbb 0x197c3b585d88d27 0x23e627c88288cbf 0x21fa4e3c99906ad) (w 0x23c40d49c989f6 0x23c046884a9397 0x59c0b582c0939b 0x4ec09c8828939f)) (q (w 0x274e046815093a3 0x272c44949d58276 0x275e1a688469397 0x27664498861012e) (w 0x27641a38345131d 0x206c1a28812931f 0x276e04b815093b3 0xbf24abc95702e1)))))) (q (q (q (q (q (w 0x26ac1ab49dd84d2 0x277e3cb86f29357 0x278e20689e18e42 0x1c14389c78d0e25) (w 0x225a4f3c4cd13cb 0x191445149e98886 0x1e0c37b49eb8c9a 0x27be22188de93db)) (q (w 0x27c618e831b1015 0x18e41ab89250f29 0x200a4f9c32d124b 0x21724fac8870636) (w 0x241a4fbc7ef065a 0x14da4fcc805065a 0x1afc16e49fb8a8a 0x203c00746bf91ea))) (q (q (w 0x273e4e7800e901f 0x34a410c821001d 0x59c0d749fd8522 0x27fe149827a835f) (w 0x24223cfc72b0f3d 0x183a500c6490c8a 0xaea501c5270a56 0x281e0768a0584ee)) (q (w 0x216a504c6630ec1 0x10da505c84d0932 0x1d1221bc36906da 0x9141ac47458f2e) (w 0x283e3c1876c941b 0x188a3b4c7970ed1 0x1409e47978bbe 0x21a40c888de827b)))) (q (q (q (w 0x12ce27c84b29423 0x1e3a509c77d0c05 0x1e063c086230cc2 0x1e3e27e84f91175) (w 0x28561468295061d 0x187c3bfc9c10efd 0x1e143274a178bfe 0x5c400086891433)) (q (w 0x28760ed81e31437 0x220250fc5e10c01 0x13e44704a2189f2 0x289618a830e9447) (w 0x2402513c78d0ed5 0x7841174a298bbe 0x1dac3c687349457 0x28be2ed8539145b))) (q (q (w 0x1a8e11586a306ad 0x193e328864f0001 0x1d72328c6c50e69 0x177c2ec47359382) (w 0x28c63c686a48ebb 0x1f9a519c2690551 0xbfa51ac2cb059a 0x78442d4985930a)) (q (w 0x9a41804a37911a 0x199c3644a398c6e 0x1b2606b81508ccf 0x145a51dc1910a71) (w 0x1aea28bc16d0a4a 0x14bc1534a3d8cc6 0x29061668358947f 0x143e28789330c05))))) (q (q (q (q (w 0x290e21482490b89 0x1b52379c94f0de5 0x18b2331c7610cc6 0x17123b0c5dd062a) (w 0x17c24a7c5450852 0x28c43b54a4588de 0x134c2ee862c8ed7 0x291e3b1874a9463)) (q (w 0x2926317829b0c51 0x1ce2525c2930be1 0xa6c2f84a3d947a 0x28e2526c62f0c52) (w 0x6440f085390ca2 0x1e343a346518a26 0x18ba51cc6b70e8f 0x1e0c3a44a4f8af6))) (q (q (w 0x17542b8876d8eda 0x294e33382fa94a3 0x198633086b9054d 0x237a35cc08b02b5) (w 0x2542594a5589f2 0x2882259c78f07fe 0x11cc3174a578272 0x1bfe3c286fe94b3)) (q (w 0x143e21485450a1d 0x203a377c7850ddd 0x1f0252dc095012e 0x91c52ec859048a) (w 0x244452e4a5f843e 0x29862be862494bb 0x352531c2d11145 0x356064829708e2)))) (q (q (q (w 0x122c14bc3b30739 0x13e444b4a65891e 0x29a6002845094cf 0x1cda535c57d0b85) (w 0x71415d47838f06 0xc8c3fa4a6d835e 0xac017848e94df 0x9c017841294e3)) (q (w 0x224c04a89ca94e7 0x29d63b585da9397 0x29de23783bf06e5 0xf7253cc48f1129) (w 0xafc4304a7b80b6 0x123a53ec2c305a2 0x97c1604a7f872a 0x2a0e0bc82f09503))) (q (q (w 0x145a542c1e110f1 0x17ca543c5790b4e 0x2a2630686150532 0x2a2e2ef849f0c01) (w 0x2a3644e8513113d 0x183251eca3d0555 0x2a462a18a8f8bba 0xb0c549c5430c29)) (q (w 0x2a5e2338450952b 0x183430881d10acd 0x2a6e0e281ae9533 0x3a54eca6d0581) (w 0x1e2431247cb8f96 0x286436e46698cd2 0x3a36ec3650002 0x314228417382e6))))))) (q (q (q (q (q (q (w 0x18342958a889433 0x2a862328450953f 0x2a962478aa3891a 0x19e40b84aa78052) (w 0x2aa623786288cf3 0x2aae46581270ff5 0x2292556c5630c19 0xe6a557c63f0c9a)) (q (w 0x271c284439b8766 0x1d963958764938f 0x2ac630681d10c21 0x24fe31c893f0c01) (w 0x25042844ab38bbe 0x2ade3898798956b 0x1b7255cc6390996 0xd521e2c3c5079a))) (q (q (w 0x176a55dc641065a 0x1c4255ec57705f2 0x15c2334c4cb0cd2 0x26fc28647118afa) (w 0x10ec36e4abf8902 0x1d8c38b443b888a 0x11162bb84cb0e96 0x1d2e149829b0619)) (q (w 0x151425489350c05 0x24d61c9848e8ec7 0x1422560c4d9099d 0x1dc2561c4cd133e) (w 0x2b1638c85d50e56 0x16fa394c7650e51 0x10223b2c547084a 0xc42563c50d13c2)))) (q (q (q (w 0x24c42844ac9862a 0x106c2df47078e0e 0x2b2e26d8ab49263 0x1422566c4190a19) (w 0x1c7c34c4acf8952 0x40dc81970cb2 0x1c2a34cc5390a66 0x18e23cfc6390f3e)) (q (w 0x13bc55a4ad18f32 0x217419d87ee95a7 0x2ad256ac4d909b6 0x1e343cc4ad789b2) (w 0x1e3631c878b8f16 0x1b9c1b247998c3e 0x2b663c486208dcf 0x14cc31c89b30e71))) (q (q (w 0x141a39cc8590a8a 0x1c2a283c795127a 0x1e2c312470b8e56 0x199c3d0478b8c72) (w 0x24f631c83010f2b 0x1e8435ec6db0d79 0x122a4d9c6390552 0xbf256dc487005a)) (q (w 0x1bcc2df4add8646 0x121a56fc41b122a 0x170a570cadb073a 0x252c49c4ae38836) (w 0xaec01581ae9297 0x267c2854ae58572 0x25464a8863895cf 0x11fa574c5450a65))))) (q (q (q (q (w 0xd92575c7251362 0x1cd430f46e18dc2 0x156430647358b7e 0x2bbe0e4856695db) (w 0xd92578c5dd0c45 0x81c2c546e58dca 0x2bce49985fc8b17 0x14cc29c81b90aad)) (q (w 0x141e28386388373 0x2bd620589e10a15 0x1c624f1c9e30a19 0x1e5431c47198e56) (w 0x2bde4a588588f2b 0x215239cc73910a9 0x1e5417e4af795ee 0x2be6081892e8f2b))) (q (q (w 0x133239bc9ed0e6d 0x10224f6c639156e 0xdf448a4ab786fa 0x2bf61c9848695f7) (w 0xd6257fc3750819 0x71c4c04b018596 0x27f605c89fc9303 0x6b213dc16b04f5)) (q (w 0x14ac2f841ad82ce 0x17ce29585f28be3 0x9e20b6c16d0a31 0x5a40fc427982d6) (w 0x6c60b381b083f3 0x167228cc52b0bdd 0x149c2b2459d8a52 0x159e29385668acb)))) (q (q (q (w 0x166a2b4c5270ad1 0x5ac4ff459b8a52 0x27fe0478a5a8bdf 0x291252dc52b14ed) (w 0x14ac5254a458a56 0x7a60b081e89497 0x154a49cc6431271 0xd741c445538a3e)) (q (w 0xf4e1af83d28713 0x15520f5c16103d5 0x147c2ab45558a3e 0x17a629185e88aaf) (w 0x65a137c16304dd 0x14842c6419782be 0x112e1b0844a8b1b 0x66a0f3c16103cd))) (q (q (w 0x57c0cc419b82be 0xe1e1ae83868333 0x14521c2c35d0709 0x13e4560451582ca) (w 0x2596324896494ef 0x25f24bfc34312fd 0x191c495497d868a 0x1afe41d86be9257)) (q (w 0x2b7a53ec2db14f9 0x25ac4ba4ac18c92 0x28760b08a1c92eb 0xf1255fc4fb157d) (w 0x19344e343c586be 0x2b1e27e8ac6938f 0x10ea56bc4f915ad 0x13e4561443b86c2)))))) (q (q (q (q (q (w 0x27ce32089f29587 0x25e23b1c6450ec5 0x192428749798c8e 0x196632c80008a1f) (w 0x232dc65b0001 0x195400046538ca6 0x632b80008cab 0x5c205ac6770169)) (q (w 0x1a2c0b846578d12 0x1a2634681708cef 0x5c2345c68f02e1 0x1b7c1b241718d22) (w 0xd9637183648d1b 0x18e21f7c6f107dd 0x1e7431c468f8f42 0x1a1639586848c73))) (q (q (w 0x19fa33ac6db0ce9 0x1b6c343467f8db6 0x2d636d80b48d0f 0x1ba2348c7850e5d) (w 0x1e1433546db8f0a 0x19ee3c2867a8cd7 0x1a7234ac7850d29 0x1e1c329469d8f0a)) (q (w 0x19de3c386768ca7 0x1952346c7870d19 0x1dec34446558ef6 0x1b7e3bd86e08d13) (w 0x1a2a000c7590001 0x1d641b2468b8eb2 0x19c638f867086cb 0x1c0233ec71f0cf9)))) (q (q (q (w 0x1c7c32c46e18e3e 0x1b8e38f86e48cb3 0x1aca34dc6cd0d35 0x1b3436046b38d9a) (w 0x196e366865a8d83 0x3a0b3c167001d 0x574007417782ee 0x5a60b4800e82bb)) (q (w 0x3a0b5c16b001d 0x2074007417582ea 0x1b96416800e8d9b 0x3a374c831001d) (w 0x1fb400746f19072 0x1c7e41e800e8e03 0x3a395c835001d 0x1c0c2400f8f52))) (q (q (w 0x2e0058184800f 0x1452006c00d0309 0x5b20c2c51d06c6 0x11a4525416d8a4a) (w 0x1496320897e8a2b 0x2b5a397c64512e9 0x27244b947598c7e 0x1e161e58ab68ef7)) (q (w 0x2b723c3c7130de9 0xd442ff479d824e 0x27043be85c10c42 0x18e4568893b1412) (w 0x1ea601382c08f43 0x1fb6005800702d5 0x19e240ec31b06a9 0x153433c482d8752))))) (q (q (q (q (w 0x1640fc48318a96 0x20e654d82c0906b 0x20f600280c11539 0xc4c187820d03f1) (w 0x25d600480c512e7 0xd5a4bfc93b0d9d 0x25442e149c98db2 0x2ade32c86b09497)) (q (w 0x134256bc9b7081d 0x291c31c4add93ca 0x2b7e42b88590e22 0x2c0e316821b0b39) (w 0x1972582c133061d 0x26942674b078656 0xdfc1bb86dc9613 0x2c363898ad09617))) (q (q (w 0x1972587c97f06b1 0x1b3c4ca4b11837a 0x2c562d6884a9627 0x1b4e1ac86d30c05) (w 0x2c0068007101d 0x21642be878a962f 0x97c4a6478b90ae 0x2c662be8858929b)) (q (w 0xae2525c57d1495 0xe642474b1b8386 0x175450786f6963b 0x1cc1c0840c963f) (w 0x2c8e22483c49643 0x215a592c7870995 0x1c642664b278b4e 0x1e343114b298ee2)))) (q (q (q (w 0xc3409c82789657 0xf2c3344b2d8622 0x1c6439d4b2f8afa 0xf2c1be85330996) (w 0x2cce4bf83549663 0x132c2ea856d0c3d 0x1be4207456d9382 0x2cde36c835a966b)) (q (w 0x188c3ce85d10999 0x3fc07c880e9673 0x2cf619d862c9677 0x180259fc0e108fd) (w 0xddc1e247818f02 0x17525a1c37f1683 0x1b8c3a04b458bba 0x2d262d08854968f))) (q (q (w 0x2b825a5c47d06fa 0x1cfc2a94b4d8b42 0x291c38445538cee 0xdf4289847d0ae2) (w 0x19e239fc4430796 0x16fa2c3c5890b0e 0x15f42df4b4f92a2 0x2d4e221884c96a3)) (q (w 0x17ac581cb030c51 0x2d5e21c848a96ab 0x24925acc5dd0c21 0x49c59c4b5b863a) (w 0x198c2e24b3989ca 0x31c41e466386b2 0x2d7614d85f0907b 0x2d7e08f825f061d)))))))) (q (q (q (q (q (q (q (w 0x132a5b0ca0f0e29 0xf2c55c4ac5958a 0x18a45ae862e9573 0x2c5e4298b1696bb) (w 0x2d8e2698ad50c5d 0x102c48a80190711 0x106c28343898836 0xf2c28985708a0f)) (q (w 0x2d962bd858f10ae 0x1bb25b3c355108d 0x112402180190cb6 0x133c48a840b0712) (w 0x122a1c4c41b0996 0x13d41b946ed81e6 0x19743ab44f389e6 0x2aa62368aa896d3))) (q (q (w 0x187a5b5cabd09a1 0x24444bc4b6d8afa 0x1fbc3e68159108e 0x142c28684db0952) (w 0x2dc621c848696df 0x265c5b74b7386ea 0x216c20d895f1276 0x121c060845096df)) (q (w 0x55c3d54b75891a 0x1f345bbc50b083a 0x216c4af89970952 0x54c3f74b79956a) (w 0x12a43e68b7b89b6 0x2d225becb7910b6 0x2b825a4c85d16ca 0x18a41b48aa908d2)))) (q (q (q (w 0x214c5a485a1149a 0x2d2a5a4c85d07fe 0x1d1c5a4884d0886 0x134c4af8ad10e16) (w 0x2dbc42c8b7909b2 0x3cc2464b4996fa 0xf9c1f184089697 0x11c00a865a96cb)) (q (w 0x5c25b7c40d0812 0xa941374b7985b2 0x2df619e8b16854b 0x13c636f871d09e1) (w 0x175c2ea80b30895 0x102402383d28e3b 0x2d2442743d3881a 0x2c760828b1c9693))) (q (q (w 0x16fc2e283ed0b15 0x12325bfc5450b17 0xf8c2b84b8186ea 0x19743a14b8387da) (w 0x188c4c58508970b 0xd544cc85089317 0x2db62ef8b6c970f 0x7e25c4c9fd0239)) (q (w 0x14225c5c3130672 0xc6c4e34aeb95d6 0x2e3e1cc848c971b 0xc445c8c28f04f1) (w 0xd625cac3131727 0x4dc1884b978d9e 0x30c15d4b9983ee 0x94416c85249737))))) (q (q (q (q (w 0x2e7e1be847c973b 0x5c25d0c0c712e9 0x10e42ec4ba3849a 0x2c5a5d3c25f174b) (w 0x1d841aa4ba98672 0x19743bc4761927e 0x2eb616183549757 0x1a7e344869f03d1)) (q (w 0x270a5d7c9410a15 0x15521e9c3d30dde 0x165431446ef968e 0xafc146827a9763) (w 0x3fc0d58bb38582 0xe3c258848c976b 0x2ee62488610976f 0x2eee1aa8ab50586))) (q (q (w 0x544246806d15fd 0x12c4256837295ff 0x2efe0828b8e977b 0x12de25c84b706e5) (w 0x12e623683f51235 0x1bba48dc31d06a9 0x14f415f4bc1837a 0x2f0e07b8615091a)) (q (w 0x6b25e2c31d1329 0x150401581c50566 0x97c15e41ad891a 0xb8430742bd8586) (w 0x11643734bc78bda 0xe3c0d6861488b3 0x164c19c862e835b 0x17b419a862c871f)))) (q (q (q (w 0x1e6c50785d49793 0x2dda5e6c5131797 0x106c2854b778e42 0x2f462cf8859179f) (w 0x213c26c893b0e42 0xdd448a4bd390ba 0x2f5621c84c9090e 0x3f45ebc2770581)) (q (w 0x187c54885be97b3 0x1c8c4e087271412 0x164c19f862e9523 0x18b45588b7c97b7) (w 0x2f1c1728b1696fb 0x164c2df85430c2a 0xb9430a4bdd8af6 0x18525f0c55d17bf))) (q (q (w 0x28fc2eb4be38396 0x9341aa81710502 0x150c30a82c3108e 0x170c2df88430dc6) (w 0x21442bd8bdd0eca 0x21640d9880d1092 0x7a417f4a3f8b3e 0x1d441e684c70d3a)) (q (w 0x16fc1bc890f122a 0x93430a85430b16 0x21441aa83570586 0x106c26a84d71092) (w 0x18bc4228315108e 0x216420d8a3f16c6 0x17742f68b170b3e 0x136c3f78bdb16fa)))))) (q (q (q (q (q (w 0x15ac26984d709aa 0x1b3c5e98b490c32 0x257c37d893b0eb6 0x1b143cd8a0f1336) (w 0x169c42a884f15a2 0x162e2cf885883d3 0x7a45e84a3f8836 0x1cd20f4c93b0e42)) (q (w 0x2b7c20d857d0b9e 0x136455c83cb10b2 0x1b722e7c857109e 0xe041bc80490b06) (w 0x144c29985770ae2 0x29dc2e7855910aa 0x112438c87830e8e 0x257c3cd8ad1087e))) (q (q (w 0x203442488511572 0x136442b83cb1692 0x21622c1c543109e 0x177430f857d169a) (w 0x2134544860d06d2 0x24ec21c84430f12 0x2d241ff88531572 0x160c42784d910ae)) (q (w 0x142a2c1c1e910ba 0xcfc58b45cf9522 0x136c3f7862f067a 0xe941c44a7789a6) (w 0x29dc55c85070886 0x106c48a85bf0af6 0x14b42ac855d10b2 0xf2c5a4880d1092)))) (q (q (q (w 0x24ec3ad85430b06 0x215c4af87190df6 0x196a1c4c84f03d2 0x21145b581e50892) (w 0x135c26a8b630dce 0x15dc406884910a2 0x2ae2283c5710af6 0xde4426850716e2)) (q (w 0x14cc1ba837d0702 0x1d1c1c488550a26 0x2b4438c8783141e 0x215c1e5895f0f36) (w 0x150c2c1884f03d2 0x133c5ea84ca8713 0x16fc1d38bc09513 0x216420d89150b86))) (q (q (w 0x2124428857b0b42 0x1502548c52d0bea 0x24541ba8a77038a 0x185454885a110b2) (w 0x2d9a53bc4d509ae 0x177416185d705ea 0x2d8c422860d0c2a 0x144c2b885770af6)) (q (w 0x283c3a38a7710aa 0x2b44367875b0df6 0x5b449d895f0f36 0x213c0f488570796) (w 0x160e1c48b490b06 0x213454485a110b1 0x2ae437d87190886 0x7a442b83cb12be))))) (q (q (q (q (w 0x211253bc583109e 0x175c12f82f90626 0x47c0eb860d0bba 0x283c3a384cf0aee) (w 0x257c3cd8ad10e32 0x160c53b88550a26 0x215c1e58b490712 0x2c8a0f4c84f03d2)) (q (w 0x12443ac42f9887e 0x267c267438983d2 0x106c28645838a12 0x12442d0885914ef) (w 0x2a2649d872103d2 0x2e7a1c4c389109d 0x28fc2864a918886 0x7a4248893b0e42))) (q (q (w 0x2c8e2488ab4947f 0xde428341e983d2 0x2d2628983cb0702 0x14e420c80170a0d) (w 0x7a45a48409081e 0xf2c289838910ba 0x283c3a38a3f10ae 0x2b4437d87190f06)) (q (w 0x2a2442a895f0f36 0x1e7c54841e9909e 0x28fe12c85cc8713 0x1d32544c7290a15) (w 0x106c5a84b49932e 0x2d464a38532969b 0x2ea25b1c5970c55 0xc8c59c4b67852a)))) (q (q (q (w 0xdd428985329673 0x179c0da867896d7 0x16fc1f081ff0bca 0x15cc30f85c10eca) (w 0x144c2be8adf0a6a 0x215c42a88590f16 0x1d1c2d485ad0b46 0x2b443ad87890f06)) (q (w 0x2124428893b0f36 0x150c0f4884b101a 0x2c6442b478b90ba 0x1e2430f85a90b46) (w 0x21740f4884b1276 0x1e2e3c5860d0bba 0x2b7e1b485eb1531 0x211a58cc1951085))) (q (q (w 0xb0c28585bd06b2 0xdd429985430c2a 0x21642898adf16ea 0x16b42d1885710aa) (w 0x1b3c39087830b52 0x212c429893b0f36 0x1e2e591878b03d2 0x2df62b08559035d)) (q (w 0x193c2a183830a65 0x176c2ee80af0c1a 0x17a25cfc5130baa 0x2ea62ea85db0506) (w 0x21541e48b9f1385 0x12c2d485ad10ae 0x1e0c50784cb099a 0x1e6c24b84930e32))))))) (q (q (q (q (q (q (w 0x21244288ab512be 0x110c0f4884b101a 0x2f062c9862a973f 0x2c8c3c58b9f1099) (w 0x2c8e24d8b3e8f17 0x142a59fcb5506e5 0x1e2c4274b558852 0x177416186128f17)) (q (w 0x11f400e8386973f 0x282c55a438788fe 0x7a42d4884a97a3 0xda41c58b7497a7) (w 0x2c560f48b148717 0x2d2a499c9330a11 0x2154289873906ea 0x168c25487cd0922))) (q (q (w 0x216c0f4884b156a 0x17040fe857297ab 0x1b8c0db81710b02 0x17842f186030a6a) (w 0x2bdc2a284250842 0x2034424885110b2 0x24ec3be875b0a26 0x2b443a3879b0f06)) (q (w 0x2f545e84af790aa 0x1a343754bd190ae 0x2f4c58a8bd08dd7 0x94432e478b8f16) (w 0x63429a4bd1849a 0xdd42994bd58a9a 0x2f764ff815097b7 0x9ba5f2c0f10575)))) (q (q (q (w 0x1b8c3bb46af8d5e 0x2fa6394850c97cf 0x12642864beb8b7e 0x7960f2857697db) (w 0x1e2c42e84d9109d 0xfce1f9862e97df 0x2fc606280bd1269 0x16dc29a801f0a65)) (q (w 0x2ea426185710a0e 0x215430c851315ee 0x289c3a3895f0e32 0x1ddc3cd878315a2) (w 0x214442c84250dc6 0x1e2c26b84d51092 0x2bdc5e9885695ef 0x2fbc49d87210a1a))) (q (q (w 0x212c4278b150b46 0x40c58c4af783d2 0x10e4261848b0a0e 0xeb430685dd0baa) (w 0x14cc29c885b0a86 0x12445f7878b0e72 0x1d1c4af87190a26 0x1e6c3c18ad1144e)) (q (w 0x2dc45d4450790aa 0xe1400f85350a8a 0x270c37186db0eee 0x21642838375074a) (w 0x2fbc30c884910a2 0x21343c584d509ae 0x289c289849103d2 0x21543cd878315a2))))) (q (q (q (q (w 0x2f4c42b85ad0b46 0x213c0f4884b15ee 0x141e579850c83d3 0x2d7239cc70b0ee1) (w 0x1852579c36d0b2a 0x1e2a58ac55d05d6 0x2bdc24d87cd16f6 0x2ea20f4c84f03d2)) (q (w 0x15240cb478b97ce 0x2c6616a865c95ef 0xd625aec36d0b39 0x1b3c28686030b7a) (w 0x1e6c49d89971252 0x1ca42e245bd92be 0x2dee214896516e3 0x2d2a5e9c44308fd))) (q (q (w 0x110c23e4b4b895e 0x132c4f2848297cf 0xbfa5f7c44313cb 0x97c15c4bf38cca) (w 0x9bc35986e697eb 0x18425fbc2830d67 0x19344234bf98bda 0xf2c592878497f7)) (q (w 0x2ffe37d874c97fb 0x17ca0f4cbfb03d1 0x16a442b4bfb88de 0x300e14d860e9803) (w 0xae415f80f904f5 0x262e277898a980b 0x175c22082a104dd 0x1cc435681850baa)))) (q (q (q (w 0xa862c3865d0cae 0x301e31a85df0f01 0xc8c2a8854f0541 0x17f449c8331065e) (w 0x188c5b6861f0c02 0x1c843b486350bbe 0x1c9449487231382 0xcc609384cc8543)) (q (w 0x59a2a7c49b1099 0x1e5a2a8c02b0182 0xe542464c0989de 0x195c34e81ea9817) (w 0x21dc19d87f08d3b 0xc42606c4d909b6 0x29c0684c0f83e6 0x8140868461050e))) (q (q (w 0x51c0a284cd0376 0x1a1c4ce8355132a 0xc6c39687210db2 0xfac2308692814f) (w 0x51c0a281bb040a 0x4364bf899481a3 0x21d2102c4431585 0xa140b8428785b6)) (q (w 0xc4a1f5c20905b2 0x2cdc37e446183ea 0x2cde0fb83128d27 0x2e1a608c3cb10d1) (w 0xd525c3c4a905b6 0x195a609c2d5064e 0x163260ac2410486 0x136c5c64c1787d2)))))) (q (q (q (q (q (w 0xc5c1698354971b 0x90412181709833 0xc4414783129837 0x24ec18d8b12983b) (w 0x3400588129627 0xb6432e4c1f90da 0x308e26d8ac29843 0xc4260fc007183d)) (q (w 0x7d41884c258676 0x40407d8812984f 0x30ae147862c9853 0x279e5f3844313cd) (w 0x2b1a616c7031425 0x267c2654c2f883a 0x2b5c548499f8a12 0x2b745484ad786fa))) (q (q (w 0x4e44094add8886 0x27842054c318276 0x12f41b484be9867 0x12fe4368c1e897b) (w 0x307e4af870b17a5 0x1b4e12385450da5 0xc321e3c3c70ae9 0x15ca61ac3110186)) (q (w 0x28b42ea4c378af6 0x184a61cc539145b 0xa4c13c4c3b8bba 0x1d6c2bd85c2987b) (w 0x121c2a8848c987f 0x3106355822a8aa3 0xd024c2c9851329 0x31161098c43851e)))) (q (q (q (w 0xd62623c2b50625 0x2fc0b546b58d6a 0x312e173815a9893 0x1e3a626c1ff1435) (w 0x7cc5ca4c4f8b62 0x1ad616586b498a3 0x8a2629c269054d 0x11942464c5583c2)) (q (w 0x1f2a1cac39514fe 0xaea62bc7d901f6 0x6bc0bd81c504f6 0xdd45524c599766) (w 0x295462c88690ca2 0x47c2d485ad11c2 0x4ec27c8881109e 0x23e6627814d11f2))) (q (q (w 0x286e0c9818b1435 0x194427c85a911c1 0xdd427c884f10d2 0x31452a8a9d091e) (w 0x23e45f88a570186 0x19460a6811f189e 0x18b431583f909ed 0x29fc1ca8a6891f3)) (q (w 0x19460a6865114af 0xe161ae86eb0709 0x1d7a375c2470d69 0x21a23afc4a905b6) (w 0x19444bd8a6989f2 0x316e355822897e3 0x299a62ec4f90f71 0x2fc406b81910dd6))))) (q (q (q (q (w 0x1f6a319c6330c6e 0x13e442746eb89f2 0x313c375863314cf 0x18ce328815101e6) (w 0x299a328c2471601 0x16b452a46eb989e 0x13e447146338c66 0x18ce31985a314cf)) (q (w 0x2c061de83b50919 0xa5a319c6330f1d 0x2fc6247848b0052 0x317e62c80271765) (w 0x17fa5c0c4911701 0x29d41164c618bbe 0x29a4510819104d2 0x92454e89750a26))) (q (q (w 0x31745118a55018e 0x18dc3758a670966 0x254045806d189e 0x123c21c85ad0b46) (w 0x18cc0a7878f0822 0xd5a259c78f0b52 0x2632319c245063a 0x17a375c0ff01f2)) (q (w 0x2e2c187478f83ae 0xc004810692eb 0x28863758150820f 0x8a417d818717e9) (w 0x3122511c6ab0cce 0x295615f82b901fe 0x8a23bfc77f0c41 0x12a43c04a67830e)))) (q (q (q (w 0x12cc4b547818bbe 0x25ae0eb8c348967 0x2a02534c2790619 0x144c4704a75830e) (w 0x2e2e1da839e9503 0x5121cfc3b3073d 0x175a5fac1230196 0xdf42064c4f8a26)) (q (w 0x318e20f85c498bb 0x275e49789d710c1 0x2fae324841b17d5 0x192420d8c330a19) (w 0x29de3248a769867 0x183a632c4ef0a11 0xdf42074c678396 0x24c2634c8c511fa))) (q (q (w 0x294c34749318c92 0x24ea635c31d14a7 0x247c2068537044e 0x133a113c37d13be) (w 0x18dc31a84db15ce 0x79c32c86a095cf 0x2c003881683cf 0x1c4144c6d910a)) (q (w 0x16bc0d84c6f8016 0x1e1c20541b1847a 0x31c631b84cf0f0f 0x21a2639c4991585) (w 0xf2c6384c7589b6 0x31de1e58ae698e3 0x134c272862f10ed 0x31ee0f9816898f3))))))))) (q (q (q (q (q (q (q (q (w 0x102a63ec13b0621 0x107c1e58a6b0de6 0x18ac23985f08de7 0x2982640c62f18ff) (w 0x18dc31a83cb1612 0x18d43bf85fe9613 0x320e006881a8eff 0x226c0f681f3000e)) (q (w 0x1c0058c82990b 0x3d41604c839136 0x18d43794c87834a 0x15143bf46f38c6e) (w 0x32262ef877f8afa 0x24c40d4c8b9142 0x1da43c48c08991b 0x18d4160825f0bae))) (q (q (w 0x30262ef80f1062a 0xd2c43c83370fea 0x1dfc45085a5108e 0xc5444e85df0a26) (w 0x31c2647cc831146 0x225c277841d00ea 0x55c08f87f50f62 0x9c43c8151066e)) (q (w 0x224c42381af0696 0x1dfc45085a30b4a 0x3c46418c8f0bbe 0xc5444e82c305c6) (w 0x322a638c8a3052a 0xb0c63889d70b4a 0x31c64518315113a 0x47c44b84d91611)))) (q (q (q (w 0x16944d681511142 0x87c18a809301de 0x46c27785ce9917 0x1ec4450841f0afa) (w 0x6c4044898f0b4a 0x21e419b87f51916 0x320c1a4820d0426 0xb9c17589d710c2)) (q (w 0x18dc31a829518e2 0x1ec420f8ae68b9f 0x225c3fa83cb02ae 0xc44450811f0266) (w 0x275c10f85a5135a 0x31c6430834910f2 0xd2443c89d7190a 0x4e40a84c8b90c2))) (q (q (w 0x225a648c0eb191f 0xdd45608c938796 0x32440b480ef0062 0x7cc11c857d0a8a) (w 0x16944d68c711142 0x227417581cf1146 0x21e44eb821f0b9e 0x285a560c8610692)) (q (w 0x225c3fa85df09ca 0x2284099857d0a8a 0xb0c31a85a5061e 0x285e45185cf113a) (w 0x31c61e5841d15cd 0x322c14682e9142d 0xd2443c85cf1582 0x2282560c9d710c2))))) (q (q (q (q (w 0x17fc2a28c958b4a 0x144c2eb87690efa 0xb0c31a825f0bbe 0x2b0417388a3113a) (w 0x21e41a588470582 0x325e56080f117ae 0xb02646c08d1919 0x10742854c9981e2)) (q (w 0x55c3fa87b109de 0x265c0a889cb02a6 0x177c28985d70ee2 0x326e07886370c6a) (w 0x1fd42ec84e51651 0x47c31b8133112e 0x1dfc0a98a6e9653 0xd2c42385a51142))) (q (q (w 0x327608d86ec8eff 0x225c21c8443112a 0x1dfc43c4c9f9652 0x228c1618c9b193e) (w 0x326412f85df05ce 0x2b0417388a3192e 0x285c43c477f913a 0x21841778349051a)) (q (w 0x17d43bf81c513ae 0xdf42218c3885df 0x18dc26c8ac4942f 0xa5e14b86ec9583) (w 0x2b0421c848f14e2 0x22742898a17112a 0x285e1e583ff030e 0x31c214bc297091d)))) (q (q (q (w 0x55c3fa87b1024e 0x3c450b4ac182a6 0x285e2ef877f05de 0x1264499c9330c01) (w 0x1fd437684e5112a 0x18dc31a81530236 0x25c0d74c398586 0xcbc33c4c97804e)) (q (w 0x142c311854d0846 0x24a439087890bfe 0x1c544ce84a50942 0x54408f84cd1586) (w 0x1ec421c84e5192e 0x54c0ab8c390fea 0x18dc31a8a171126 0x206444c88910586))) (q (q (w 0xb7c64181fb01e2 0x177c3bf82ef038a 0x126444a42ef913a 0xbbe1778896865f) (w 0x228c17382e91915 0x173c3bf81c505de 0x4e409d881a85df 0xc4c106830e8a9b)) (q (w 0x15341a588788b9f 0x1dfe0d381ab108e 0x6a41a4854d10f1 0x6a63bf89d710c2) (w 0x18d420e83cb15e9 0x259c43c477f8c6e 0x285e2d6889292cf 0x54408f8c71112d)))))) (q (q (q (q (q (w 0x1fd40ab87b1142e 0x1dfc44b4af582a6 0x13bc50b8af500da 0x55c08987f50f62) (w 0x327a177c2ef02a6 0x177c0a882c104be 0x228c423834b10f2 0x143a50bc9d705ce)) (q (w 0x46c3d8848d065e 0x13942cf88a102ae 0x227444b802f0fea 0xc4c0d4854d0266) (w 0x228c1618a17055e 0xb7c64181f105ce 0x211c1a5887905c6 0x6a6177889f13ae))) (q (q (w 0xabc013854d0625 0x10e42218a78942f 0x153459488970052 0x30e253cc2c104be) (w 0x301c248848d08a6 0x9dc161889709ca 0xcdc3fa83150582 0x228c2ef8a790622)) (q (w 0x7c40d48a1705ce 0xb7c64182ef113e 0xd2c43c89d705c6 0x2bd60d48029108e) (w 0x15c2bc85111811 0x86c3fa8af51036 0x177c53c8311066e 0x6a450b82c104ee)))) (q (q (q (w 0x21e464188a303e2 0xd2c16f82e705c6 0xbbc44f884713ae 0x14460a987f48353) (w 0x285e44e837d1129 0xbbc44f85ab0351 0x3c42d589d68353 0x6a6177889f0352)) (q (w 0xe3a177c2950619 0x320c19c859318fe 0xb7c17382e310f2 0x16ac42389d70696) (w 0x2a2253cc1a9114a 0x247c29a4af589b6 0x2b0656088969653 0x302631a844318e5))) (q (q (w 0x263a61cc9490e2d 0x2cb2639c06d0efe 0x8e44eb4c7f8672 0x17c2645c2771922) (w 0x260c1088a5994b2 0x9e417382e31906 0x2294188830f1916 0x16b444e4c8b8352)) (q (w 0x17fc1e585451126 0x1da438c877d09a2 0x165c2ec88a10ee2 0x11cc44a862f0886) (w 0x14542f88a450dda 0x97c31b86350bba 0x302444a4c999146 0x13dc269846d0dda))))) (q (q (q (q (w 0x18b43158a970b32 0xb8c4518c831932 0x2294161827905ce 0x47c53c889f0352) (w 0x16942ce4599912e 0x18b431581f907f2 0x16940fc4c999306 0x11cc31782110b3a)) (q (w 0x275a64dcc9906da 0x17c417382eb190a 0x16641868c991936 0x322c09d81390266) (w 0x166653c81a9114a 0xc3c186813b1931 0x22942cc828d0532 0x8f22ccca790352))) (q (q (w 0x15341838c8b8126 0x110c26d8bfc993f 0xa5c20f8895112e 0x22407580c70f62) (w 0xc4c11e82790126 0x1fd453c889f0c6e 0x26b42d882f31312 0x22842d7889d043e)) (q (w 0xb8c4eb8c9f0b4a 0xce464181cb038a 0x166414a81a9114a 0x544077881a852f) (w 0xa5c11c81f31922 0xb8c0e289d7193e 0xa5419c8c830396 0x6a60d488a50b32)))) (q (q (q (w 0x26b453c8ac1113d 0x6a60d488790696 0x10341be85af110d 0x1264286872113be) (w 0x1bb443e841d10fe 0x46c03680970f5e 0x18dc31a815102ae 0x25c41a182e7111a)) (q (w 0xb0413b80c70352 0xc4c0f88ba0852f 0x25c42e78b168b33 0xb8c16f81a9068e) (w 0x18a22e7c297055e 0xdc4294834109ee 0x340a9852b06de 0x29e6189830f03da))) (q (q (w 0x142c129841d1189 0x1e4436c899706b6 0x18dc31a86230f26 0x2b0626d877e8f27) (w 0x1f043de8c890f7d 0x2222644c7c50f86 0x14d42898c9f8b56 0x94c2e2875b123e)) (q (w 0x10742d2888b0a8a 0xd0c443888d0c6a 0x25b64b681509943 0x1eba651c41d13c5) (w 0x21f40a880891942 0x173c0d38a7912da 0xd0c14b8187055e 0xb8c17382df0352))))))) (q (q (q (q (q (q (w 0x173e0498150852f 0x544049808d139d 0x169c0b6496d852e 0x180c2a18a798a82) (w 0x282c28687251252 0x216c31b8635171e 0x282c1be89e2971f 0x123431b8635109a)) (q (w 0x9c0148b8f10aa 0xda422849e380da 0x32862468b8f873a 0x2642652c4db109d) (w 0xc4418a8b670f2e 0x7bc173885b0c6a 0xb7c58b8971101e 0x270417181a9068e))) (q (q (w 0x278c652850b0e46 0x46c3f787ab083a 0x18dc31a815302ae 0x27fc42582e70586) (w 0x25b40d48347052e 0x16ac438429782a2 0xd1449784db18e6 0x1fc43d688690352)) (q (w 0xa5c0a8815302ae 0x44e08981a9068a 0x219214bc28d05dd 0x7d44388c710b62) (w 0x24bc0ab87ad023e 0x217c43481330fe2 0x6a41a281130686 0xd0c14b885e85df)))) (q (q (q (w 0x25b617781a9068a 0x72e0e581c50479 0x1b641ad831514d1 0x94c214850b0e5a) (w 0xbbc4b685a510e6 0x1fc40ab87ad09b6 0x217c09c813310d2 0xb0c31b8635125e)) (q (w 0x44c0d483450686 0x146652c851885df 0x142c196841d1191 0x267436c872106b6) (w 0x24be31b86350e36 0x25b620e84291189 0xcb44868c0911b1 0x142c39686d906b6))) (q (q (w 0x133421c86ed12da 0x24be31b8635125e 0x24bc3e2832d1911 0x15142148734925f) (w 0x20143d285df0afa 0x202c4048803100e 0x202a39ac635125e 0x1cd4405c4d909b6)) (q (w 0x13bc2ef87928e6b 0x23943fe87b9065a 0x1464315873511ce 0x9540a9811b023e) (w 0x16c411f8213042e 0x169411e85ab0b5e 0x44c0d482c3034a 0x1cd617782e705be))))) (q (q (q (q (w 0x1ebc3f98c711101 0x4ec3c9c88910fa 0x4e43c9492f823e 0x31c44e84793823e) (w 0x1cac4108701102e 0x47c4978793001e 0x16ac2d8815302ae 0x136c54485c48f27)) (q (w 0x1fcc44085450852 0x223444588870f5e 0x18dc31a8139025e 0x2bd4440492f8686) (w 0x10a409885c50fe6 0x221c3d788170a8a 0x18dc31a888d1116 0x1e4a497c92f0686))) (q (q (w 0x44c0d483430e6a 0x15142d2888a8e6b 0x103c37b87830a6e 0x221c5f8887f06fa) (w 0x3c431b8187034e 0xbbc173888d00da 0x6a41a1809710fa 0x16ac44483cb0582)) (q (w 0x30c062887d1102 0xbbc07880970272 0x6a41a181130e6a 0x1cd4049808d02ea) (w 0x13344ce8b768e6b 0x2d4a3c9c6370c6a 0xd1c4278439193a 0x302c42549918352)))) (q (q (q (w 0x2b0c3c984911416 0x203c3f784db1322 0x213c09d81390266 0xd1c31a873512e2) (w 0xb9c089811f0352 0x97239ac2ef01e2 0x273c0d2823d0b4a 0x3140ab8c6d0276)) (q (w 0x3c417182df193a 0x4e4442800c84bb 0x97404989ce8f27 0x1e4c636813b01e2) (w 0x302212ec2df05c6 0x200446e89e389b6 0x273c52cc00711ee 0x4ec099825d104a))) (q (q (w 0x1cd458b879318da 0x47c0d483470686 0xb8c17382df0226 0x296212ec2ef01e2) (w 0x20940b48c6d0266 0x16408f83430f26 0x136c5058ac28e6b 0x213c08f86351322)) (q (w 0x7b41a381330fde 0xb9c171825d0e6a 0x6a408982ef05be 0x26460d28bb28f27) (w 0x3c4002879312e2 0x278a3c9c1a905de 0xb9c43f888d023e 0x220409787f305de)))))) (q (q (q (q (q (w 0x97402c8793102e 0x278e0d483430226 0x278c09c81ed101d 0x6a41a387350f26) (w 0xbbc17182e705be 0x1cd6089825d00b2 0xb04017811b0aa1 0x16409c830902d2)) (q (w 0x9ec643479381e2 0x327216fc2df000a 0x25c416f89cf018a 0x97402c87350f26) (w 0x6a408982ef01e2 0x69c2d8839c8227 0x122c1d980c30582 0x40c4e780c5091e))) (q (q (w 0x97629f8a9c8353 0x123c06182c10352 0x6a608189cf018a 0xb7e5f881a70131) (w 0x308a177c935192d 0x2a8465047358c6a 0x24d60048aa08f27 0x278e081825d0919)) (q (w 0x296647284a90fb5 0x278c0d385b1171d 0xabc0048935091a 0x299249ac1030352) (w 0x40c0d389e38b62 0xabc49a848f04ba 0x25c44b3425d8206 0x2412e8bb2926b)))) (q (q (q (w 0xb020d4c1030352 0x25c5f880c70476 0x25ec081808d139e 0x18d465141a98352) (w 0x16bc0d4425d8c6e 0x259e063827a8353 0x29a642c84290ec5 0x2ed20d4c1a91269)) (q (w 0x29a442a4a89800a 0x29a642d87cd0f56 0x6a400289911269 0xd2443041a98206) (w 0x278a4b4c96910f2 0x136c3f949e38b5e 0x12441ba825c95eb 0x102a5a9c48b091e))) (q (q (w 0xf2c2044b7793be 0x2ed61e5840a971f 0x3a605c1a912d1 0x31b60498089011a) (w 0xbb414682950615 0x27640f98c738396 0x44c0808103029a 0x2a8a643cc6d1816)) (q (w 0x325e5388c89805e 0x228463bc41b18ed 0x225c3fa8893113e 0x21cc1968b089943) (w 0x21a463c887710e2 0x32841a288650fe2 0x7d42d28c990b36 0xa6414a85b1052e))))) (q (q (q (q (w 0x4ec099811f02fe 0x302c6368c8702a2 0x21c463b88728533 0xd1443287f110d2) (w 0x16c40fa85a51942 0x44c14c82ed0396 0x321c0a88133023e 0x1fb214ccc0b18da)) (q (w 0x166e47787bf04aa 0x23744008c7711e5 0x56c12a87ed117e 0x16942d585b10b36) (w 0xa3418481cb047a 0xa644e781a50582 0x54408f813b0266 0x302c0898c6d190e))) (q (q (w 0xb0411a83128533 0x354245459b84ee 0x1eb41a287b081ab 0x544044859b1613) (w 0x302c14c813901f6 0x166e08085ce8533 0x31de44f834510e1 0x132c1ba8b350e2d)) (q (w 0x31e608189ce966b 0x56a643c1a50581 0x326614c809b0226 0x25ec0a880fb13b1) (w 0x3264099859b0472 0x264a4eccc0b03e6 0x87c0498c8d068a 0x2344bd8c729327)))) (q (q (q (w 0xa5c1764c738276 0x302c4ec89930396 0x4cc0ad4c998226 0x326408189cf0b36) (w 0x276463982990136 0x263a64cc1131816 0x2f5a5a9c06d16a6 0x26c5a9800505be)) (q (w 0x25c4ec8c730532 0x3ec605813902a2 0xc4a14cc1131932 0x4e414c8b53818e) (w 0xa6660589d91932 0x27666418347162d 0x31ce09d8c97139d 0x18d44278ad51585))) (q (q (w 0x225c61187f49933 0x12342488c99068e 0x273c538802f0872 0x47c09d81390266) (w 0x18d41578313061a 0xa644eb81031816 0x276419b815a9933 0x32864eb811305ca)) (q (w 0x213c2548ad5180d 0xb0c42d87cd10ba 0x1e02603c3150226 0x225c4c488a309b2) (w 0xcec60383470fa6 0x44c161863502b6 0x1e06650831505e6 0x40c03f8083139d)))))))) (q (q (q (q (q (q (q (w 0xc140a88781180f 0xb041468c0b17ae 0x1e0614c89d70206 0x167c2bd87651141) (w 0xf2c17c889f0af2 0x267450484cf0786 0x1cd428487210e4e 0x1fd4449889d09b6)) (q (w 0x18d444c8819112e 0x1032650c5170c6e 0x195420c866f00f6 0x267426783cd05f2) (w 0x1124284872113be 0x212c3f7873509b6 0x2144424880d109e 0x328203dc6370c6a))) (q (q (w 0x12441ba807b068e 0x122c2478b1d14fe 0x228203dc01113ae 0x106c44f8a7f8b3e) (w 0x1c842ed850b0a26 0x133438a899d141e 0x1fd4449889d09b6 0x2c7631b8635112e)) (q (w 0x144c20d858b10ad 0x283c39085db0a16 0x136c2668715133a 0x2154427884b0fde) (w 0xe545df8b1d068e 0x1ec21c845108ca 0x4cc4e7815b0136 0x18d44bd811f0276)))) (q (q (q (w 0x97c6058bd70c6e 0x40c0898c990582 0x56a03dc29913ae 0x273c09d804d0296) (w 0x11ac233848d0052 0x1144603810308ca 0xa463e89ce809b 0x1e0403d804d091e)) (q (w 0x44c6058c9917ae 0x13614c89d70206 0x1ee02a8029139d 0xc244e78a710581) (w 0x123c03d897b0276 0x55416f43958206 0x3540a881c505de 0x2409c827717ae))) (q (q (w 0x3560818395000a 0x9dc2cc8a1513b1 0x4e45eb81c513ae 0x275c02680d50206) (w 0xb7e0898c0b0532 0x40c0a8807b1545 0xa644eb804d01aa 0x1ee16f81131816)) (q (w 0xc244e78c890581 0x35416f807b0276 0x44c4eb8103009a 0x542026c2991816) (w 0x2640a8407b9892 0x103a14ccc4901ab 0x239a16fc637164a 0xbbe40587fd09de))))) (q (q (q (q (w 0x24ca1cac5df0f89 0x2132232c6370c6a 0x2f4a2c5c867069a 0x144c43745998e0e) (w 0x1e0622187348e0f 0x202e31b863515d5 0x1672499c233052d 0xcd418643f987f2)) (q (w 0x2bae1be825c9547 0x2c7644e834510dd 0x2c966418345097d 0x302e3f883450fe9) (w 0x32264348345112d 0x3266452834510ed 0xfe631583f90c59 0x95c0cf80850479))) (q (q (w 0x13cc1fa84f6810b 0xef4577419f88e6 0x18521fac60f0c22 0x17cc237836915de) (w 0xf9c416446f87ea 0x16fc10181bb050a 0x18f42e086210c3e 0x20b62a285c08c3f)) (q (w 0x26dc2044ca1848e 0x2ac152440988fa 0x67c31742a584fe 0x1bec205419f8c56) (w 0x328e28083cb12be 0x329e2f683350c55 0xdca654c3cb099d 0x28b42994cab8866)))) (q (q (q (w 0x2dd4002839c945b 0x15f45a74cad88a2 0xef42b44b4f8c7a 0x15ca2b4c60b03a2) (w 0x1aa4116460b83c2 0x1ab635686568d53 0x2c3a657c4d30c5d 0x18e2658c64d0596)) (q (w 0x21824a4c5131292 0x29521a4c3490686 0x126c3f34cb382ce 0x12a43ec4cb58932) (w 0x32e61498966996f 0x32ee0bd819d1809 0x18dc2218b1f0f09 0x126c44a4cbd8a26))) (q (q (w 0x228a65fc3430fa6 0xaec65c86110952 0x32fc08181a90916 0xd0c17984910fa6) (w 0x32dc46b41a98692 0xf2c4834cb7996a 0x1f5c24d88b89973 0x330614982b8997f)) (q (w 0x17be15d80c30bdd 0x330e24383b515c1 0x273a662c49b0fc5 0x122c15d808d018e) (w 0x331e081897b0b36 0x2252664c46908a1 0x185445184991696 0xec1b383c1076e)))))) (q (q (q (q (q (w 0x124415f819d034a 0x228a5a5c0f11136 0x11d43768611065e 0x2d2c08e89fd08d6) (w 0xaec248815702a6 0x24d4089896901e2 0x6a60d4834305e6 0x110c5e987390bb5)) (q (w 0x25a609c89ce865f 0x27f6081897b0276 0x2d2e24383b50c29 0x542502c0f91409) (w 0x323e64781670276 0x27ba665c37d157d 0x333623f848106fa 0x333e2488615196d))) (q (q (w 0x334609d813902cd 0x1342669c34510c9 0x18dc1e585131872 0x149c25d860c9873) (w 0x33561b5852b06e2 0x87c4d685b119a5 0xc440f98c4899a7 0xd1444a4cd7861e)) (q (w 0xddc3774cd990ce 0x170a377c51f06ba 0x1d6c527c4d3149e 0x21cc20d886499b7) (w 0x2a5e0628a9699bb 0x1baa577c52715dd 0x19045e246eb8206 0x29ae31e8a6a978b)))) (q (q (q (w 0x1e5a3f6c00d0fd9 0x18f453047978c76 0x2f4e27f8bd294c3 0x321a4c9c99313ad) (w 0x14043c24c87820a 0x2a462808a908f0b 0x3062609c63b1825 0x13f45f54c198686)) (q (w 0x28864bd8a2097d7 0x32825e7c649179d 0x19341aa4ca18c86 0x2d2e2588b4a99bf) (w 0x2d3256fc37115bd 0x14041c44b4d8c92 0x2e361a18b8c8713 0x79a319c3470c65))) (q (q (w 0xd1432841e782c2 0xfd650183f48ca3 0x252a377c37d0ddd 0x18ec559494b8c86) (w 0x161e29085869567 0x2e1a56ec50115b9 0x13fc4f24b878c8a 0x1a8e1a386a293cb)) (q (w 0x1ad25adc34316b5 0xd0c63546b5868a 0x286e0af8a1a98d7 0x29a2418c51f1061) (w 0x140c2044a698966 0x141e32285068813 0x1b4a658c3451961 0x193455a46d3868e))))) (q (q (q (q (w 0x1dee500877a99c3 0x1e82500c5031661 0x13f453b47a18c76 0x288e1a58a2294ef) (w 0x1d92053c1a9014d 0x13ec59147658c92 0x2cc627f8be69647 0x2f3a1c5c4b10715)) (q (w 0x190c5b64bcf89fa 0x2e3627c8b8c96db 0x18ca5f3c4fd1865 0x2462846338c82) (w 0x194632586509867 0x279a55cc5011571 0x140c56b49e789fe 0x2ff62818bfc95af))) (q (q (w 0x31aa5adc64116b5 0x13fc5f74c518c82 0x1cfe281873e97df 0x89a369c64b0da5) (w 0x190c5bf42278a06 0x29e09380a696ff 0x10322cec2110b39 0x13ec1be841d00ea)) (q (w 0x9bc0258ab698d7 0x132c05480df0506 0x2f4c2ed85d5099a 0x2ade31b85130886) (w 0x21ca364c06d0d91 0x82433c4ce38b4a 0x339e289853499cb 0x65a09ec0030279)))) (q (q (q (w 0x10743e24ce9803e 0x10743fc4ceb9192 0xdf429b4ced8f4a 0x33c62d2893499df) (w 0xf2c56b4cf385e6 0x1b404b8893112e 0x212a04bc89f02a2 0x31c5324cf58b4a)) (q (w 0x13415d89cf19ef 0x9ec00281ae99f3 0x33f614782ba99f7 0x262e31b86351315) (w 0x54267fc1a707e9 0x144c60045ef8bde 0x323406180969803 0xd2c64989ac812f))) (q (q (w 0xbcc49a85ab113e 0x2b7444b4c938686 0x16bc44e81a9023e 0xd2c4d682f3126a) (w 0x2bea680cc930686 0x35c24087090df2 0x22741be81a90c6e 0x26b417989350b5e)) (q (w 0xb021a5c3430696 0xd2c0a8823b012e 0xd240d48c931a02 0x24d42d7889d0b56) (w 0x1fd204bc34305e6 0x4c421c88970e6a 0x54467c89e3023e 0x40c15f823b034a))))))) (q (q (q (q (q (q (w 0x16c404b8895009a 0x24d41a481a90b5e 0xd0c450834305e6 0x3e40b4409799e6) (w 0xd0e57587c28353 0x12021a4c0930de1 0x18d41be8545185a 0x18d4665434b8c6e)) (q (w 0x15144864aeb8836 0x68c6024c2d9202 0x332e5c285549927 0x59a21dc37b0875) (w 0x160a679ca55034a 0x16c4449458389b6 0x1c843818bd299f3 0x2c006871e9a03))) (q (q (w 0x2eca681c8f7000e 0x3e45cd4d0581fe 0x341e2d5889e9737 0x542684c5af1139) (w 0xf2c2684d0b81f2 0x343e2ef88d89a1b 0x160a688c3cb0aed 0xaea2c1c6370c6a)) (q (w 0x11a42454d13809a 0xf61e0803c9a2b 0xc3a68bc19d056d 0x3dc15d4d19817a) (w 0x34762cb862e9a37 0x2d8a68fc4430ba9 0x150228cc5970a32 0xc32690c3750a86)))) (q (q (q (w 0x282691c23d055e 0x9c43f6495592aa 0x349e2ef890a9a4b 0x2ba2365c68b0d95) (w 0x15142ff4d298a26 0x18dc31a8b549a57 0xc4419b8d2496ab 0xa842844d2d8626)) (q (w 0x34c609a830a9a5f 0xaea699c02d057d 0x34d601581a11a4a 0x2b3a69bcbd10dcd) (w 0x18b231bc6370c6a 0x2f4a28ac515152e 0xa5c5964acf893e 0x32045ae85f09a73))) (q (q (w 0x9415f4b5d87f2 0xe342094d3b804e 0x17ce13885f2871b 0x34f65ae82171901) (w 0x349269fc0fd0575 0x350615d82bf0346 0x1e5a6a1c27116b9 0x185231dc63b0f1a)) (q (w 0xc3a3c6c60f17f6 0x1bec2074bfb866a 0x40462b4d4592be 0x3fc3e54c5788ee) (w 0x7b461a4d4781f2 0x340038168986b 0x2c00388209a93 0x21926a5c8bf001a))))) (q (q (q (q (w 0x21126a6c8c10322 0x175a6a7c1e9012e 0x1db6289860b0eda 0x1dac1144d5184d2) (w 0xd3442f476b8bae 0x28e41534d53812e 0xd3428981910c16 0x116c5a34a3984d2)) (q (w 0xe9c0de855707ca 0x14e42bb85db0bae 0x78451c82290a6a 0x291c4a389a90a26) (w 0xa9c35b8a270d76 0x1ade1a6819104d2 0x1aee42f81e110e1 0x20a251cc645175d))) (q (q (w 0x250a5a3c70109b6 0x25c6294d558c8a 0x258604b896118a7 0x2ed64388bb510c9) (w 0x2c00680070dd1 0x6446294d5791d6 0x316e62d868e9ab3 0x356e43a819111fd)) (q (w 0x357604b863d0c71 0x8b411480451899 0x1e5604b8794989b 0xab26afc24706ad) (w 0x25c0548d6184ce 0x359607c8cf29ac7 0x18325dcc5dd1771 0x23ea6b3c52b0a4e)))) (q (q (q (w 0x1034205837d0796 0x297c48888a09ad3 0x2c3e1668b0e9ad7 0x2a0a6b6ca0519e5) (w 0x2fcc2674a8382fe 0x35be27386e297e7 0x2c1a6b8c2db19bd 0x177c4a54b07864e)) (q (w 0x128425286e29ae7 0x28242df8d550afe 0x95c4124d758c72 0x139c3734d7784aa) (w 0x12945664d7989d6 0x35be2758d6e959b 0x3d60d580f5057d 0x8a411580170335))) (q (q (w 0x6e00d81989af7 0x256c18c83171841 0x19720ccc24706ae 0xb1e2c482cf058e) (w 0x162632b86951af5 0x2ad46bd84631271 0x195c35584a10d2a 0x66418c868f0dce)) (q (w 0xb6416a835703c2 0x1ab4137419992b6 0x1ab616c858684df 0x14d2610c3cb1195) (w 0x2ba62a28ae919d2 0x142a674ca470ae5 0x44c5f24d7b89b2 0x2a0e0898a8297cb)))))) (q (q (q (q (q (w 0x35f62be8ce91ab9 0x5426bfc4d91195 0x94c6314d81823e 0x361625987949b07) (w 0x133a6c3c41d0f6d 0x1eda6c4c6250ade 0x32dc6aa494f929e 0x35ea6c5c4b311ae)) (q (w 0x1e526bdc63d0852 0x169446a4aab9556 0x142c2bd8cae9b1b 0x1b5c50489970b86) (w 0x108469b4d8f8daa 0x364e04b893a9b23 0x24926cac4db0661 0x116c2f44d97812e))) (q (q (w 0x1a5634a86569b33 0x366e17585610c2d 0x367628985af11a1 0x36325d2c5dd1749) (w 0x12cc3db8cb104a6 0x4ac49e4d9f82aa 0x54c6cf87d89b43 0x170a6cfc89510ce)) (q (w 0x25c4ee4da38852 0x12cc1348aaa93bb 0x367c3fd831b10ce 0x3632555c89510fe) (w 0x2aae55588950c96 0x1eda6cfc2690f29 0xc8432b4da582aa 0x36a620d87629b4f)))) (q (q (q (w 0x2eba6d5c6431a55 0x183a6d6c09709b6 0x2d6a6d7c5c50a86 0x55c3ec4db1848e) (w 0x18cc1aa87b70596 0x190434786d9063a 0x1b645dd4db3812e 0xe9c2ab4bbb8d1e)) (q (w 0x1e526dac5350a72 0x1a3c35e82671ac6 0x36cc46c4267812e 0x2134433887f0966) (w 0xa9a6b1c8951556 0x18ea167c2cf0312 0x7845294db39afe 0x4a44654a53812e))) (q (q (w 0x1a3c35e8d589b6f 0x91c2cf88d49b73 0x5c432c8015045a 0xab446981df03b2) (w 0xb141348a5305f6 0x1aac35e8d590592 0x2b4434782670d8a 0x25c41188cd1152)) (q (w 0x219c0c8864d0966 0x2254555884d10fe 0x219c4b0887e84cf 0xd4a4b0c64d0966) (w 0x1b6417d8d598442 0x9a4568868f0d8a 0x219c43f809712c2 0x19342598aab109a))))) (q (q (q (q (w 0x176a4b0c8951372 0x6146ccc5d71b32 0x195c32e86910ef2 0x36f616482c51b77) (w 0x7646de8d59054d 0x289c36c86bd05f6 0x294c568868f0d8a 0x25c41188cd04d2)) (q (w 0x2aac426886710fe 0x19342598d630c32 0x225413389610bea 0x193404b8db884cf) (w 0x19640ef8da092c3 0x176c2f080ad0896 0x25c5688a270bae 0x305c2ba444b8dc2))) (q (q (w 0x4240258d8b0ca2 0x24f405480e90cb2 0x1d5c225818503c2 0x195c32e867d0d22) (w 0x314c167818f02e2 0x26cc3a386d90d7a 0x25841348ad10d1e 0x25c41188cd1152)) (q (w 0x1864555884d10ce 0xc6432684b31ac6 0x225443f8267062e 0x2b0a025c9b911ae) (w 0x17a4465845f08c6 0x5432c80ad0bb2 0x8b43bc81df05ee 0xd440b8865d0452)))) (q (q (q (w 0x9a462982ad0592 0x1a3c51386ab0d7a 0x2334454819115a2 0x12cc30c80971046) (w 0x17d418b83190c9a 0xd4462a8dbc81d3 0x9a418c8097054e 0x112e09588ca85ef)) (q (w 0x24f42258db70cb1 0x1de46cc818503c2 0x5c432b865d0d22 0x1af417b818f0312) (w 0x2b443478a270d56 0x233445480e904d2 0x12cc30c80971046 0x17d418b83190c9a))) (q (q (w 0x21fc44a82670096 0x358c555884d10ce 0x3a60ec82288097 0x25c18e84b31b65) (w 0x99e46b887f11b2 0xbde346870f0955 0xbea225c4311955 0x96441244ab83c2)) (q (w 0x2bc45dd467d84b6 0x24ec3c48d7f0c9a 0xc7432684b3012e 0x2254133887f11b2) (w 0xfd4149846e84cf 0x1b8628985da8d23 0x25e2387c4db1195 0x3b44c649619276)))))))))) (q (q (w 0xc5c34a8ae89557 0xd542898251049a 0x1e6c367878306b2 0x208c46688d11276) (w 0x1934025829f012e 0x1842574c87f11ae 0x2f1c2f68567077a 0x2ad4210845895e3)) (q (w 0x98c248865d1286 0x7ec2eb8bcb0c2a 0x17742a185470a92 0x6741fa8535104a) (w 0x23344548c05030e 0x289c02585b51046 0x23443cd878315a2 0x22cc87f012e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(13,10847144907794660253719),(30,1049431082355728518),(37,117660227911766),(38,14429921343),(61,806229005225246854),(66,788223404620783751),(75,516155),(83,480499971768771389965455659907018444259357),(90,130869245464505973024653331),(104,25942769225122153660684405521167855167062856146970),(106,62266099870727869073277062),(116,91276187042908412123127846),(122,1040432681274515591),(131,963870386017198219),(134,38689094508322055652859952),(137,12416393279),(158,102265051635847),(174,80273610948643),(179,91819019944070),(180,94018043199622),(181,98416089710726),(182,1917155),(184,14905419600110310195234),(185,92918531571846),(186,95117554827398),(187,99515601338502),(194,194620672491619),(203,10846928735012546469894),(204,1267249140149159756276875935781409413504899205358774808219741740982306),(205,10847144912192706764806),(207,9335115476167445512380),(212,824252750187544710),(214,616564265785070719723181252782),(215,1035923583082487942),(216,55012618834602977764950150),(220,7302553858654636807934968194465862),(229,833262149740863630),(242,13355924648406880313355),(243,163425616307353245215308726278),(244,95663820357678),(245,10994736881380184383498),(252,1053937981860438154),(258,4722780864069048655898),(275,1022577161913338461127598268463),(302,3246982779830578323470),(307,138552827920470),(311,2028384577732141402395546015252498),(316,100067639189650),(317,102266662445202),(323,9150404751430072582169),(331,102816753819818),(332,62266284428242797739458694),(336,480499473734250616438069772547065448251421),(338,1378133375638200343),(350,824250001340702771),(355,8295815049477530046913680240992290),(359,93696215411453015573782569),(367,227808473316528056540720521230),(375,16912711773),(379,2434136767347830231678982132613144),(380,247615513981987629636415406086),(407,29622150978320222617223190),(408,104575551798932480008347677),(417,5030394144708503468740749942054926),(420,8855225365589321138288),(421,2454451367623817491130021256298518),(434,14794739153262386675778),(450,247614002861602096447494873094),(451,6937391252185562137352696987500616),(452,38689426666823268199686206),(453,136903627759817),(454,7674777890850203615367),(455,1139539913106481325),(458,1134986279055695888),(461,977398780709625990),(463,1035947225669755014),(482,2028466290842674116885172300431366),(483,13355929156954645700650),(489,3724368744495445259213762556098501381221564482),(501,1000292125770471208420668547106),(503,126941195970631135958482956),(505,1139531665762771132),(506,9187577558973266985127),(508,9335151511563211866284),(516,26599578134329822517215302),(533,1026937277300465809),(539,131955691233424),(541,17115838912022541379696567684838801414),(546,264948790558054204299589271594),(549,1085492868750647441),(556,2776755872555251715556704616298799440857907286),(560,1058448728716075162),(562,4464634533977927442488),(567,623997044287575777866839130279),(597,94904624722236330264117295),(599,1026940026482163865),(601,95),(603,1121521666105114777),(604,125359158403281),(606,136354006220952),(607,819754099772031030),(632,2515266406971510306941989988876316),(633,1139536064882999453),(643,4464634540575400067152),(647,36574175471424535953604625),(648,10268180508),(650,9335169510015715664027),(651,1884387),(652,9335169526508390088877),(658,11806479192865622130736),(678,102814740168768),(679,963865983741968409),(680,972895730300936330),(681,2271889873848535090615370251567138),(682,13282196222757367775272),(683,13282196226605859799080),(690,1117024664621465800),(691,1080992019110232232),(692,131957033476281),(694,567652471836961082712777659827956138860626),(705,3357703778868505321498),(707,2535581007851665260734022372622370),(708,3367551376800435427685103380448792050972033058),(709,963870387493060671),(710,13429788193594314162220),(716,38689094629935190389743638),(717,118209245298823),(718,1080994218401956011),(734,316949224232488240312916361272),(743,96217603424391),(756,13724936103172250435636),(759,9039742366815723110542),(760,136355885252788),(761,9298262511619103187123),(773,13355929156955920621615),(783,34714767393885933500583382057903757640672481845282),(793,11806479192865622056977),(795,1585333595462426649),(796,233105055793214),(797,4612231005665520762940),(807,14351864145614343323654),(808,11806425149669825175577),(809,14499438098204019736582),(810,14647012050793696149510),(811,14315123789751604543522),(812,14942159955973048975366),(813,15089733908562725388294),(814,15089887040847405711394),(815,229255959691314),(816,15532437764030356406310),(817,316946806048744554688426737712),(818,2842939),(819,3547451),(820,2596457946921700691196017059119164),(821,3186959),(824,3318031),(825,3514641),(826,3547409),(827,14499591230488700059682),(828,2028448957264014187371642338213922),(829,3186967),(830,8892294512816187121750),(831,3547417),(834,3514653),(835,3547421),(836,14647165183078376472610),(837,14794739135668052885538),(838,14499591248083033849922),(839,237503102304318),(840,623997044287575777866839122087),(841,12359895025875857899568),(842,10884029392041627942946),(844,487301465229079083184048208329127470645254),(845,3350823),(846,2150183023526277184971203076702218),(847,2150183021712667094620374800023562),(849,38688024574640084908064782),(851,166584602312766),(852,12359597778953730048014),(853,3547439),(854,170161290326087660115566784930778454589474),(855,14757656497436332810258),(857,16617053857906804222975521130776256530),(858,38688024552122086167093270),(859,19940691831599649017217128282678812719),(860,113809923702927),(861,8633913996085943459883),(862,3547447),(863,614054529363309102598229131288),(864,3350841),(865,3383611),(866,3416379),(868,10334953487),(869,11695686131284848214050),(870,80273610948675),(873,36574175471422335386845231),(876,3547457),(877,3187015),(878,2028448957264014187361744988487686),(879,14647165200672710262850),(880,1666390692912054322),(881,14942313105852063088706),(882,80273610948709),(883,15052993570294320398402),(884,1035908187906162790),(885,100615448510550),(886,118761685926041),(887,297137346941367964621597106216),(888,1080944184179867760),(889,2535581007247460636867287574519822),(892,3481935),(893,3514703),(895,3187027),(896,702641815480746012),(897,3383639),(899,1035927977034801206),(901,3514711),(903,117653986000925),(904,13356005721448725102666),(905,3416411),(908,3514715),(910,111838108835818465202454612),(911,1116972981198831736),(916,3023201),(917,1053922586415644778),(919,193528408776784),(921,3023207),(922,3357703783266551832602),(923,2941263),(924,3039575),(927,32644945196747556865630287),(930,3383659),(931,3416427),(933,134702725243050),(940,68725584363582),(942,1666400589724663858),(943,309521583996834513705014525977),(944,53174251825758666165099982740552925240),(945,36574175471425634928361497),(946,1657386792527913033),(948,3383667),(949,287231710084410253704163573798),(950,35062833747485956266934319),(957,74962256217134969624444986),(959,32342160285471894008897550),(960,3357703786015330902042),(961,3449191),(962,100949254004974105169363023),(963,12802463769505168965646),(965,61479310120979048118855463603131711554),(966,1135044010865787060),(967,7453178238195995861035),(969,69521167678165653793161350),(970,4722789854223926706202),(971,1711436585998450748),(972,38690238436163497690366014),(973,230906032537662),(974,94905288935628472513347613),(975,188574834868286),(976,2535600817008984084450777093382206),(980,824256598411174023),(997,684627416971264024),(1014,1026919683100868776),(1029,3394597274164025352214),(1031,783706608773414958),(1033,819735405792378934),(1035,837749804301860922),(1037,80273610948672),(1038,96718788228421268221132829),(1040,927821796849270862),(1042,963869287847886934),(1044,80273610948698),(1046,111225898316026438285582384),(1048,2454431560583041301546289728946210),(1050,1053937981860438171),(1052,69520060747405050101547142),(1054,1035943925054292115),(1056,1135006073687965820),(1148,1139544860371943580),(1159,13429788191944845393964),(1160,95667176218673),(1161,1504246261309063238),(1162,1504264403250921542),(1163,196819561537603),(1164,196819561537571),(1165,96718788498638895332155448),(1166,118761685925959),(1167,3383655),(1168,1117019161626460249),(1169,8486186887577791701081),(1170,4722789856972907184176),(1171,1117024659184681049),(1172,3449209),(1173,36574286196931021798645777),(1174,3383599),(1175,41210936217145907301946027787164311600),(1176,1657386792527921231),(1177,842274847292006575),(1178,12483674175),(1179,38690090862203211029807160),(1180,13872496542763753201752),(1181,227057741840446),(1182,38689094494809606832078874),(1183,38690090862203211029659704),(1184,194072393007166),(1185,576512435256164414),(1186,1080990364070625361),(1187,3481959),(1188,38689574294822350798438438),(1189,36574286196931022201487422),(1190,100615380738099),(1191,7464456616006681276377449464774704),(1192,202868486029374),(1193,38689795660254835611516976),(1194,13614057440757258764296),(1195,2515288693821595256373964144181282),(1196,91277699689437103546294314),(1197,96718788444595699803684911),(1198,131951865233501),(1199,235304079048766),(1200,316949224232488235914869850160),(1201,8855139778499468304443),(1202,1585329197550338065),(1203,116010960453811),(1204,6899906527521399718022),(1205,103366643572779),(1206,131955220422673),(1207,91277847263391892245962766),(1208,102266258858047),(1209,8633918497494601515146),(1210,76473192009122789901680778),(1211,911162559004888571988586995760),(1212,1020099166546584232057572409392),(1213,118209782169742),(1214,11437526296992653131814),(1215,176480206962750),(1216,109962371203209),(1217,139104596893867),(1218,316932297389292601654705995802),(1219,1121523864993988761),(1220,851266649557827642),(1221,4612208484366902853661),(1222,963850593868234838),(1223,100065155334207),(1224,6863013050369096958087),(1225,100065357193279),(1226,11806492703664571375664),(1227,3514721),(1228,2892097),(1229,3449143),(1230,3383643),(1231,38689094629935190389702730),(1232,12483305530),(1233,1056858),(1234,3121499),(1235,1134987379708313724),(1236,3481903),(1237,316932297389292595607324901390),(1238,5235015726),(1239,16980418780),(1240,3449175),(1241,38689094494807957900247062),(1242,38689094494803559316766734),(1243,2810191),(1244,1117010367546572857),(1245,1040432131183337622),(1246,1117010367546597430),(1247,2892119),(1248,3416445),(1249,14315123807345938333762),(1250,16980418748),(1251,28413151358205853660839984),(1252,15975456864323064266800),(1253,80273946034240),(1254,78624410157102),(1255,824241204979908742),(1256,102814740168794),(1257,96217603424395),(1258,102816082477195),(1259,12215238719),(1260,810743601982406719),(1261,113811198787734),(1262,1414163272303042586),(1263,3383631),(1264,2892111),(1265,968389380350853254),(1266,27808651550416138681237526),(1267,3394610785512998879258),(1268,5839151168),(1269,2031745),(1270,38689094629935189986885658),(1271,126450683011155),(1272,1134992872366907451),(1273,4612109392530649776157),(1274,8486340029205837258813),(1275,9297942725251046023214),(1276,9298212941231439749181),(1277,13208413754460270542886),(1278,968376736503939206),(1279,113809252540462),(1280,2170475350252355925755882562535503),(1281,16711983288),(1282,102816686727315),(1283,842274297670213779),(1284,3481969),(1285,1117010367009726510),(1286,96718788228421268019732497),(1287,3449203),(1288,1035927975893524519),(1289,15200693644016407478328),(1290,102816753819802),(1291,1035945567341568064),(1292,14228807835),(1293,2089335797133173826439968242941962),(1294,2170465435547780508135207559380998),(1295,13872528070708245995576),(1296,824243403734728790),(1297,1072111691360620170398830813226),(1298,102816283836477),(1299,3416435),(1300,1135033558055690342),(1301,91277847263391892178780174),(1302,4280113056093288677446),(1303,3800470677032324710438),(1304,139100838338653),(1305,11437260581316170539030),(1306,1116976274834137143),(1307,9150422825756194070571),(1308,544987238133006398),(1309,13208332681418425950255),(1310,13245041498890371907606),(1311,8892393620597372199057),(1312,96718788480624496822640688),(1313,13577380161131920089105),(1314,136355885293748),(1315,3481963),(1316,139104060407989),(1317,316950433158366405036788400176),(1318,9335169523762295701716),(1319,911200340408682802216799174704),(1320,4280131072690821414986),(1321,38689574254271261716135983),(1322,101167352037514),(1323,118211392749703),(1324,136349643128921),(1325,134704738697353),(1326,1080959577744744497),(1327,1080943079768596527),(1328,14020088508102268911676),(1329,1116927895785627673),(1330,8486470663288824971398),(1331,11142585555746422120490),(1332,614090803521011477914552041518),(1333,13577366650333239574576),(1334,69519986937908557633470598),(1335,702630265642000443),(1336,118211594215559),(1337,936862535503896711),(1338,100615380688935),(1339,193521630511183),(1340,127558852591782),(1341,128656552321179),(1342,747680009636225049),(1343,15771500608),(1344,128649773473882),(1345,136351858401343),(1346,837728358858350635),(1347,129758144315562),(1348,127006076756103),(1349,113643749973274491781316633),(1350,128658296299584),(1351,136904768684149),(1352,12618036867212637823055),(1353,136903694680169),(1354,136903694032953),(1355,14832787611),(1356,75264635363109006095352008),(1357,1035929630799093894),(1358,8486326530506415587462),(1359,1135044010866049236),(1360,14564352146),(1361,1139513522210095274),(1362,118210788769938),(1363,968356393055805575),(1364,139104060383445),(1365,64684283546847403920375894),(1366,1121530462131003561),(1367,2064513),(1368,136905573990569),(1369,4612231005665252327480),(1370,576512435524665406),(1371,2268352339660362682511913623595129562200166366323748913177),(1372,38689574245281106435366974),(1373,11806479192865823457309),(1374,916185040805901156987932467227),(1375,4722762847470978908182),(1376,32342123337931752686624782),(1377,4722780864069048614938),(1378,35062464754051641753878602),(1379,4722762843622621134918),(1380,102815746965565),(1381,4722789871268303192093),(1382,12987084355170590122057),(1383,12618117932005862875158),(1384,228707009282110),(1385,4722929484506019119133),(1386,6973711528656282279982),(1387,31133197558862717653696526),(1388,15200693646216236204092),(1389,118761685926023),(1390,31133197558862717653696538),(1391,9335174029561080512725),(1392,8486475169637500305608),(1393,13577380161132188786736),(1394,8486331036855090659496),(1395,3357667750071486357530),(1396,337598327631345975119187657942967739940910),(1397,34155954829757059619610646),(1398,1121530463808970968),(1399,1080992019110232231),(1400,626472924366146514227314466984),(1401,1139547061341618381),(1402,837755298839748666),(1403,727942899128487870845396770822),(1404,968369587530244159),(1405,12322934004626561294410),(1406,1040450275608510671),(1407,827009236169686802115452338255),(1408,128107534688406),(1409,9335151511563212128460),(1410,103366643826845),(1411,123617277192009961460531234),(1412,100065222320144),(1413,16617114724944771795730637837180223498),(1414,190773858123838),(1415,38690090763108074564018224),(1416,123616539322239865447612450),(1417,38689094508322055585660957),(1418,1121523315305160857),(1419,810743601982406702),(1420,1012671525831125987456742391842),(1421,828762948696940713),(1422,126456051843135),(1423,184175983083602),(1424,100949106390483070995275783),(1425,1540278906819895321),(1426,819754099772031039),(1427,127005270818862),(1428,1860043827621675046),(1429,38690238436155800974508092),(1430,846779546498138282),(1431,21270183513565901537836806884918157372),(1432,1540281106246066246),(1433,4722789856972907184184),(1434,492728548786953075409384194062),(1435,1058448728715903115),(1436,63145348290971402350453408706802966557),(1437,824254399454986286),(1438,1139544860908806301),(1439,626472924366164552817562976456),(1440,16617195862012337906097615151594356742),(1441,2028466291749552967052931537059858),(1442,203426093613138),(1443,702641815480746077),(1444,2974049),(1445,1121514518809747640),(1446,13577366650333239771215),(1447,37783101309060161110409278),(1448,1914087023150121030),(1449,950362337122140307),(1450,1585329197415915537),(1451,118761685434451),(1452,136903694680181),(1453,563001634830377008),(1454,76473708756678421285077164),(1455,103366642786331),(1456,3039579),(1457,1139544862318100653),(1458,12322848430735546228806),(1459,76471531802160004332847150),(1460,13466573562360965169186),(1461,1612398075187101799),(1462,14020088512500718198876),(1463,67963555842068352477073370509482319890),(1464,13023977838920633810992),(1465,118761684885575),(1466,118761685942470),(1467,15237433987234829778958),(1468,1000292125438272184708288053282),(1469,38689795660254836148273169),(1470,9187564044322335940742),(1471,4103505916690493054526937070523963172245274690),(1472,118207567044679),(1473,1630361895557636173),(1474,13318999609771288756258),(1475,36573474445595293937795097),(1476,534854176828931903333271257224),(1477,1049465171377447046),(1478,3357703773920434716701),(1479,100949253964441708053258310),(1480,103916064104594),(1481,6899902037117254189202),(1482,842273197286178962),(1483,15200693613227263066160),(1484,1058449279075721355),(1485,101167351947411),(1486,96718677800186443045756969),(1487,1121523865060548665),(1488,1053958323832209555),(1489,1000289707586632952700958212130),(1490,203426094538802),(1491,203423812575348),(1492,112443752373287389384835154),(1493,13761721467540317995042),(1494,11806749443478283337788),(1495,576512435524599870),(1496,1139544862318362829),(1497,837770147146154130),(1498,6774904225824438227951665614864398),(1499,1121523315238314134),(1500,136901546647641),(1502,1121521666105204940),(1503,1040450275608289415),(1504,1139544861915447469),(1505,75264155639668449299849369),(1506,1441220604597854256),(1507,1139547610493149365),(1508,1139547609687875765),(1509,4722888954308798857278),(1510,38689906354235025492951102),(1511,193521630543951),(1512,123616834470152191827386402),(1513,1540281106246066198),(1514,13208413748962376736809),(1515,842273746773524627),(1516,968376736504135827),(1517,1612398074985767010),(1518,932329795328557102),(1519,1121523865061089449),(1520,1121523315305275561),(1521,1121523865061040297),(1522,100617260572735),(1523,508955141706694670),(1524,1661898637552844880),(1525,508966138500808783),(1526,12987084355170590187600),(1527,3394610784962370650134),(1528,8486470663288824971407),(1529,1906774311216278323433512003518490),(1530,85837127803408787347546131),(1531,19441987887311658655405553198144315410),(1532,1139547609419415733),(1533,1139513522210095258),(1534,264950301641537240492568870991),(1535,2974031),(1536,932340787290333230),(1537,1121523863249158325),(1538,837770698043064486),(1539,968374534997680271),(1540,4464526447037047627802),(1541,100066027626524),(1542,6973711533054328791094),(1543,846779546028163211),(1544,819713961355730998),(1545,11806479223652350410805),(1546,117269494144196338226946082),(1547,13429788193594314203180),(1548,11806492703664504217625),(1549,122105197422654854925770786),(1550,102816485294234),(1551,38689094625429941427617814),(1552,963829149901381707),(1553,4722776358819750715418),(1554,1139513521471725722),(1555,1058449279075868826),(1556,968373985577353270),(1557,1139544860908757171),(1558,9298276032309361516649),(1559,4722762843072529743889),(1560,842273196279382070),(1561,842273197621723275),(1562,846779546028318867),(1563,1630433364417462314),(1564,2170472870744909541782744895635482),(1565,1121523865061097589),(1566,134702389682322),(1567,15201184540224685473840),(1568,15975159617400802197518),(1569,1135011021960085660),(1570,1135011021960126620),(1571,6899906535768877908119),(1572,98416425255046),(1573,1121498024323022992),(1574,27586958531725566733702461551460960173513735553030),(1575,1666395640982986802),(1576,4612109392530448465962),(1577,1396148323836420134),(1579,968357492902936600),(1580,69520097640890996886749318),(1581,38689094494803559316799526),(1582,100949106390486919353589774),(1583,69520097640890996886749327),(1584,13872528072909483999288),(1585,111225898279992691517685777),(1586,12987084357369613451293),(1587,1121530463204548777),(1588,6774919088359350094984720541106190),(1589,12322888959833657434129),(1590,96217066496016),(1591,8412526040113757700186),(1592,32342123337931752686698513),(1593,64986662710820436945584274),(1594,100061799694365),(1595,128655075131455),(1596,968374534997622918),(1597,842269349062525062),(1598,103366643761291),(1599,9334894774494990540970),(1600,1139547061005811892),(1601,98967590600768),(1602,6899893027719043416128),(1603,968374537145409671),(1604,12214550591),(1605,792729753094504583),(1606,96217066496064),(1607,842264949606695046),(1608,102814606057614),(1609,8523233532751855911081),(1610,11744968768),(1611,968365739173101703),(1612,138550679928895),(1613,9335106460720444039306),(1614,118211594363033),(1615,102266326302778),(1616,111225640025577860217970735),(1617,38689574240771459292577806),(1618,95663753117725),(1619,1139547610761617589),(1620,104576031423286146071388186),(1622,69521204589671502350762184),(1623,139104060145757),(1624,423374102792110105),(1625,828762946549137542),(1626,136349643120727),(1627,136353804386393),(1628,9298212923638247186507),(1629,837770698043023529),(1630,287234431680322069691403722815),(1631,963883580156223566),(1632,1103483076057931942),(1633,8597218685024632193230),(1634,1053925882802675799),(1635,7969961814929763066010),(1636,16443400338),(1637,2434149150677748454006948261855266),(1638,103371643502711450154688534),(1639,1044952773643403353),(1640,102815545647238),(1641,100067302817855),(1642,136904567341208),(1643,6936818041062713122950),(1644,117659958689855),(1645,1020139063865796266407922106416),(1646,1080977172481056822),(1647,1441187619047702584),(1648,423388948413816894),(1649,100067303096374),(1650,18112759891526742782501747786997104674),(1651,1612347497450889254),(1652,1914089222441812010),(1653,1135020365459718225),(1654,927827294809628700),(1655,13208337187767973437478),(1656,16174759999),(1657,828762948495360138),(1658,132504976212014),(1659,69521167655632812249342086),(1660,11744690240),(1661,69520097627382948394500263),(1662,851281496925184150),(1663,75264635363083714307678375),(1664,1589820702147141654),(1665,1116991675178483832),(1666,837770147146121351),(1667,11744919616),(1668,11744886848),(1669,100615649910926),(1670,104576031423285595711594522),(1671,1135024761962668118),(1672,13355924648408021327914),(1673,968374537145204799),(1674,1103500670391722134),(1675,6789226075725204103318),(1676,846779546229465235),(1677,968375087236792473),(1678,1139543211641372845),(1679,1666395640378908759),(1680,1040455769877454919),(1681,465521978879489530049099808910),(1682,8412557571359201657000),(1683,1135039055613829232),(1684,13208413754460539248710),(1685,113643749955257346237980728),(1686,68915671624569631903293594),(1687,1427417853996285946438503881615460229932400669),(1688,6936818042713054355603),(1689,896317493198766215),(1690,68915671629080378624761991),(1691,18777373889419200718953653516160606242),(1692,846779546699481258),(1693,101167351849095),(1694,76473708756678421285077169),(1695,968375087236792467),(1696,69823878640316744065187990),(1697,5132063720527541265758797658742956),(1698,38689094571379048176926734),(1699,824242304827080728),(1700,8412526040113959207050),(1701,927840490828922958),(1702,8486430115490425069607),(1703,102266259095598),(1704,35062833747485956266975279),(1705,102266795712559),(1706,544987237864570942),(1707,1035926881885814886),(1709,9150620988537844391975),(1710,1909594969065898043),(1711,96718788444595699803717679),(1712,93694038682141518159069203),(1714,828762948495401098),(1715,16711983320),(1716,6774904233074746505169469876854798),(1717,1080959577744613423),(1718,842274297670393994),(1719,14942425704639981224002),(1720,11806461178467314008089),(1721,37783396483986388471709758),(1722,551278704514304238297966990062480758685758),(1723,7896017208799139078230),(1724,15053106169082238533698),(1725,12987070839973661597713),(1726,37783101309056862575353898),(1728,10067492891),(1729,111225898279992691517825041),(1730,576493741612089370),(1731,963849490866511951),(1732,517286689427102108695301729244003095109658),(1734,117659489140822),(1735,794833976715857056376348606512),(1736,18777373889420711876228171802628988962),(1737,227057741840443),(1738,12765570287405265018909),(1739,4722789856972772958256),(1740,112443752373287389384572978),(1741,9187577559522083152025),(1742,963866534706176086),(1743,4722789854223926747162),(1745,13577380161132188532753),(1746,117658280968208),(1747,960671695881713977011655163933),(1748,36574175471425634861252633),(1749,13872496542763753201720),(1750,4722789871267766296605),(1751,911199133549150733669906382896),(1752,4612194976866689835055),(1754,891425031574052344718489354278),(1757,503638508511075218679651362702857299361826)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2511130,get4 s2511130 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2511130 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16324bfc97f12b5 0x10940cc4b6996d2 0x16320ccc9790842 0x91c6cb4bbb87ca) (w 0x1b3c3be819898ab 0x91c32680971276 0xf943ab858c8333 0x25c18a810c9957)) (q (w 0x35663268d96821b 0x3662086c64d0219 0x286c32e826d0ef2 0x25bc11481b7008e) (w 0x289c4d483590aee 0x2b4431c86cf0e8e 0x233445485131276 0xc5c0f080971046))) (q (q (w 0x18644688d970632 0x234c46a82470bea 0x35fe0ac87b69ac7 0x254a6c5c64d0d4d) (w 0x1d1c2bb49538a8a 0x21fa6d0c51315a2 0x336c5d74d599ab2 0x106c6ac83151276)) (q (w 0x213446a88b9048e 0x25c2d5859f0b52 0x2e8a66dc64d10fe 0x249416c82d51aea) (w 0x22e4574841b0a8a 0x16bc2d888d511a2 0x2334454884d0b4a 0x21fc32680971046)))) (q (q (q (w 0x32ac3054ba391ae 0x98c2898da10cba 0x2b4412182410e8e 0x23440cc8a53124a) (w 0x25c41188cd1152 0x235c326804b053e 0x2352655c87f03c2 0x2e8c65585a118aa)) (q (w 0x25e25d1c64d10fe 0x2ba420d893b06a2 0x16bc2d888d51172 0x193404b884d0b4a) (w 0x2ba65d188d710fe 0xb6c03a8d7f0fb1 0x21fc04b835912de 0x31541228da498ab))) (q (q (w 0x1b3c4d485a31172 0x66449d863911aa 0x25c41188cd1152 0x1934259804b053e) (w 0x21fc18d87fb11ae 0x234c30c8ba315d2 0x21fa0ccc4b319b6 0x17b46d7410d821a)) (q (w 0x24ec6ce875b08b2 0x4346c783590586 0x106c43f864d012e 0x36742f68458821b) (w 0xd54161861108b3 0x24ec4a186cf0922 0x21fc469864d012e 0xc5446a841b0b5e))))) (q (q (q (q (w 0x6642d285b11172 0x99c44a84b319b6 0x18b4161845895d3 0x2ebc36784d306aa) (w 0x21fc32680971276 0x15ec3b286e688b3 0xc5c5c1862f17a2 0x1d6c3a384d308ba)) (q (w 0x2b445d7894308b2 0x2334454893b1b3a 0x21fc32680971046 0x106c0868ae911a2) (w 0x16bc2d888d51172 0x12cc66d88d30b4a 0x43644a82670332 0x116632e87431b69))) (q (q (w 0x9b413187831436 0x3684529879b079e 0x23542d188b90a26 0x365c12382430482) (w 0x208c46688a911a2 0x6642fa864d012e 0x21fc086884d03c2 0x12cc1338cdb11a6)) (q (w 0x1b723b2c315112a 0x2bc1d6857f08ba 0x17142e18bcf0a1a 0x28244cb82fb05fe) (w 0x1b5c03b80790d86 0x265435186cf0daa 0x235445c82470836 0xc543b285a10b5a)))) (q (q (q (w 0x25c41188cd1152 0x43442681e10c9a 0x99c66d88d310fe 0x3682361c8950966) (w 0x21fc0f080971842 0x23446b185a31172 0x301236ac8d310fe 0x17b46c5876594ce)) (q (w 0x1d92574c2470c5a 0x156c3968bc70d56 0x2ba426984f3179e 0x256c18d82c30ff6) (w 0x91c20d8d8f06ae 0x16842d688d51172 0x21340f086c30daa 0x336c4698199021a))) (q (q (w 0x12c43f8097119e 0x99c44a864d0966 0xa3c14a82b8821b 0x99e1bc85328333) (w 0xa3e4528759112d 0x262a361c2cd0fe1 0x1d6443446d58bbe 0x262e1228a408ecb)) (q (w 0xc4439683151391 0x35c5e949c98a1a 0x2ba609b8d2c9483 0x142c24c841d118d) (w 0x8341a04ba38a12 0x14225e3c30f0626 0x120a4a0c94105de 0x1d9262ac35d06c2)))))) (q (q (q (q (q (w 0x108c37347658922 0xd62211c4970926 0xcca127c2c9049e 0x110c4f643338d96) (w 0x32ae248811c8d97 0x176266dc32d0ff1 0x126455a4bb99772 0x142424c87c29ab3)) (q (w 0x33b45f64ba39746 0x33ac5f64d639012 0x2e8c6b184ef121a 0x2fb61e0803a9747) (w 0x25b43da841b0f81 0x358e20e87bc92db 0x142421484991211 0xa845aa4d758a16))) (q (q (w 0x8fc4924d7f89de 0x11ce23985f29b17 0x363e49d86cf1419 0x22ea6cbc49b0fa5) (w 0x143426c8daf883a 0xef425d4db38a12 0x36de308860f08da 0x2caa6dcc4d90b31)) (q (w 0xa1c3e74b2b89b2 0x298c3e94287946a 0x1d643ed4a35946a 0x10743dc4a638fd2) (w 0x1f4c1a387cc9b7b 0x370612389249b7f 0x18426a4c00b1a91 0x18ba6e1c5ed05d2)))) (q (q (q (w 0x371627983730b2a 0x1c824dac1911369 0x96c3f64b299652 0x12645654dc784b2) (w 0x6441be89489597 0x372e20d89429b93 0x1eb26e6c3391a39 0x9146e7c7c3059a)) (q (w 0x2b8a6e8c35706aa 0x1d43d84ae3848e 0xd1c40d4dd39126 0xd1c4514dd5901e) (w 0x375e23b84991416 0x213c4258a9110a9 0x2dc23a80d29bb3 0x106c5b88bce816f))) (q (q (w 0x242c26c88e296e3 0x1f1426c87b89bb7 0x201c196890a9bbb 0x2f3c4cc895a9bbf) (w 0x37865e788a09333 0x13a627684e90dcd 0x2252276c3250cb9 0x1aa462e4de38c9a)) (q (w 0xcfc68e46a98322 0x148c28f85fc9a3b 0xb6418c81709bcb 0x283449286e305aa) (w 0x2c641aa4de7884e 0xb0c15f4b1989d2 0x37a61168359030e 0x37ae161825f1a35))))) (q (q (q (q (w 0x108a512c25f1449 0xf8426744238cba 0x135c5688baf0e26 0xd544ad8dde9bdb) (w 0x2c6928bfa9bdf 0x37ce14987ec9be3 0x19e210ec3150439 0x28dc4824df589ae)) (q (w 0x1a9e353822e946f 0x37de3238247161d 0x37026fcc2890c41 0x106c5254dc18c96) (w 0x1954340812c9bf7 0x1332340c0b1025b 0x23fa17cc4cf05f2 0x136c3654dfd98d6))) (q (q (w 0x33ba365c8d71012 0xdf429c4cef8322 0x230c2be88c49bff 0xd1c32689249c03) (w 0x1b0e36188089c07 0x381643282cd118d 0x340e25f82cd1a05 0x26aa703c15714b9)) (q (w 0x10644a149ab868e 0x343784e09892e 0x2c4a705c00b000e 0x22ac33c4b138c9a) (w 0x19e2706c8db104e 0x383e41b88f11166 0x384648384d911c1 0x18ba709c12b0cb1)))) (q (q (q (w 0x144c5174e1587e2 0x4a47094a2f86fa 0x385e4c487f49c27 0x1b7260fcc1f112d) (w 0x10ec2404e19887a 0x136c3fa443b88fe 0x38761058d489c37 0x15da70fc19119cd)) (q (w 0x2412608c5131822 0x388647d89031a56 0x221c4458d2b1119 0x22340f089049a57) (w 0x222c0f089029c47 0x3dc5c48d1a9c4b 0x1bbe37785c49713 0x250a5c4c3691711))) (q (q (w 0x36dc3164e278852 0x31ba715c5ed1c53 0x23cc7054c6f801a 0x38b61be88fc9c17) (w 0x38be3eb84a9118d 0x2232637c8dd18dd 0x12a43d14e318952 0x142c717841d0f86)) (q (w 0xb845fc4e338a12 0x38d63858bd297f3 0x243271bc7810fe9 0x1f4271cc7e90952) (w 0x13646754e319c62 0xe32675c50d0a12 0x136471c438d87ba 0x126c46c4e3b9c66))))))) (q (q (q (q (q (q (w 0x38ec6754e3d8fd2 0x38bc20d89269c77 0x1f8271fc5090a16 0x38044644e418936) (w 0x390e09983109c03 0x239c41382a111c5 0xa8645588e50ffa 0x37f63e18dfd11ad)) (q (w 0x236446b8d0f0c45 0x242c6dc88e29c8b 0x123c0178a649b73 0x29646d94e47857e) (w 0x38cc71d8ddd11ce 0x38ce1b684c09b67 0x1b9a71dcab31215 0x392621084250946))) (q (q (w 0x20f45d9802f18b1 0x3936245848d1c97 0x24e2649c17b1925 0x1f0c4a287c1072a) (w 0x1c8420e8b769273 0xe4e1c9848c96ef 0x1fe2509c93b1425 0x1302727c8bb09b6)) (q (w 0x1306245848f0766 0x2202728c5451425 0x34542f84af595ea 0x89c3904d15948a) (w 0xe6a113c41b0a1a 0x318a242c02d090a 0x290a4a8c24912a2 0xbc0d74a438a8a)))) (q (q (q (w 0x2b9467d8c0498c7 0x240c6938c4e99f7 0x39562148a6a9ca7 0x2dea5e1c4b51785) (w 0x15f43cc42498492 0x2e265c4839c9caf 0x39663e18da31211 0x396e3f2849b11a9)) (q (w 0x234a72eca6111c5 0x126c43f4e5f998a 0x389c4854e618fa2 0x6ac52a4e278f8a) (w 0x1d44634e639966 0x23c0a84e658f86 0x39a622884c09ccf 0x1f5c40f8ab71175))) (q (q (w 0x31544f7837d1186 0x29ea405c80b0902 0x74c01e4a7b87e2 0x2de14e80b6807b) (w 0x275a14ec1031a25 0x87c6b54ab799a6 0x315e0798c5698ab 0xbf2669c0f11a8d)) (q (w 0x25c17f42fd812e 0xc0604b830085ff 0x1e7217dc09705f5 0x25c4b7479d812e) (w 0x31762818c5c92df 0x360a5c7c501171d 0x13e46ca4d138c96 0x346605f8d189a8f))))) (q (q (q (q (w 0x2b324adc64b12b5 0x190c41644fd89fa 0x2b3627c8d7a905b 0x93a506c3471419) (w 0x190c521424f868a 0x33f614a8cfc9487 0x1462665c51f1995 0x25c5f9451982fe)) (q (w 0x262e1a3898a97e7 0x37da4dac34d1369 0x14845b44d6b869a 0x24f604b893c96d3) (w 0x2dea49bc645126d 0x13fc6b44b7b8c92 0x2c3e1a28b0e9ad3 0x2662595c63f1655))) (q (q (w 0x13ec6ba49998c9a 0x166627c85989aeb 0x2ce2281c5031b91 0x280c2374b39812e) (w 0x35162808d4488df 0x2e8a348ca030d21 0x236c15044fb89f6 0x10ee27f843a8543)) (q (w 0x256a519c0971465 0x191427e495b868e 0xb3e1a682ce89fb 0x12aa5d1c5011951) (w 0x19245b844ab812e 0x2b8e3258ae296e3 0xcba4c5c6471315 0x191c587432f89fe)))) (q (q (q (w 0x292e31e8a4a89ff 0x266227cc4f91655 0xd342814999868e 0x1aa61a686a88a07) (w 0x231a17cc50105f1 0x107420545019bfa 0x2cae20e8c5c961f 0x6a2654cdb911a9)) (q (w 0x394c47e41a981fe 0x10a449c4d7b9212 0xd7459888a89273 0x36560b583129b07) (w 0x31ca6dcc13902e9 0x136c3d24c738206 0x8144c647a58f72 0x4ec08f89d1168e))) (q (q (w 0x308e0938c22840b 0xada6e4c54516f5 0x15141244df7830e 0x23f463588c49bfb) (w 0x39ae10581f89ca7 0x259e15d89671c8d 0xbf2736c1271009 0x289c2b64e6f8cce)) (q (w 0x150c2e6456d8e26 0x39ce289832e9ce3 0x39d654385a907b5 0x1fca3cfc79f159d) (w 0x30b273bc88109ca 0x317273cca131566 0x49c46f4e7b883e 0x2b3c4274e7d9006)))))) (q (q (q (q (q (w 0x27044058e449cff 0x1c8c381899d0ed2 0x1662405ce3f0e42 0x9dc0b54e8189b2) (w 0x38ee73c8e3a9d07 0xe54693850f1451 0x177c616446588ca 0x1c9449b89290c06)) (q (w 0x376c287c9650852 0x1eba232c4651bba 0x25c44588871b92 0x136449c88e29453) (w 0x2ad471389430efa 0x21fa6e4ccb71276 0x25c514887f8932 0x600086ae9bb7))) (q (q (w 0x1abe468849f0fc1 0x353a713c61f0bfd 0x1b543f74e798b4a 0x236236ac1e910ba) (w 0x7c1c24e858932 0x2344fe401f8a6a 0x9dc15f8cf3034a 0xe16081829d009a)) (q (w 0x70e60281c319f5 0x231a743c1030575 0x151c33c4e898b62 0x10a42834e8b8a92) (w 0x1ebc2ef85450952 0x238a746c8870fa2 0x12445ab4e8f8eb2 0x2c6e58d8ae496af)))) (q (q (q (w 0x253e24c894f11a1 0x3a46484849911a9 0x239243fc87f1119 0x3a564048e9389b6) (w 0x27ea74bc5e31061 0x14e274cc375030e 0x10e41ba85db14ea 0x34fa53ac48b091a)) (q (w 0x13bc6974e9b84ee 0x24142be8e589a5f 0x2dea72cc909121a 0x242c3e28e39185a) (w 0x24a449c8942985b 0x144c53a49398f36 0x223c746888a9d3b 0x35cc4434e9f911a))) (q (q (w 0x3182750c88f1116 0x38e4493877d0a8a 0x318671d893b1242 0x1b4a751c41b18b9) (w 0xb6c3e546d385b6 0x37f43d84ea59036 0x3a9e1a3889d1142 0x3a9c42382db14d1)) (q (w 0x34bc3fa4a699b7e 0x226440c88a1114a 0x27dc36a4ea99122 0x29a40aa8ea9068e) (w 0x25060aa89408dab 0x2292755c1c7035d 0x25046e44d739ae6 0x22824a0ccb70daa))))) (q (q (q (q (w 0x1f6a6b9c89d1ae6 0x384446f88970ebe 0x8fc4058c2d09b2 0xc542d5823d0b62) (w 0xa7c1898311056a 0x32a406b82f3196e 0x23409d815101ae 0x32dc2328ea503e6)) (q (w 0x1e5c3f444659282 0x343a1a7c2db069e 0x24a41a7860117a6 0x1c9415087031382) (w 0xbbc28487210e46 0x54406b81551d52 0x4cc10242a1996e 0x22465b82a1040b))) (q (q (w 0x349a150c94108ca 0x25b449b83950a1e 0xb0c0a889db0112 0xa8450280f90272) (w 0x298a150c941196e 0x35cc1a7cc6105b6 0xa861508cb7072b 0x119669781550fe5)) (q (w 0x220c43d88151d3e 0x32dc04b888f1116 0x32dc1a742a18542 0xa8665b82a11ae6) (w 0xe146df84a90da9 0x3f454e42a18542 0xa14356434f84ee 0x177c6e08c610f42)))) (q (q (q (w 0x248c3e487d50fa6 0x12842528e39124e 0xa840f483950952 0x1f8c2be861e8a1f) (w 0x249c48b89190fba 0x12a425089211c72 0x1e243c185fb0bf2 0x1e6c63083950eb6)) (q (w 0x16ac287461f9276 0x3a32150c2a10c3e 0x21ec40a8e3108ca 0x25c447888b1106) (w 0xc742ef84f888cb 0x38c471c8a590fa6 0xe5623283950952 0x225c3ed82db1ca1))) (q (q (w 0xa841ca446591be 0x21246bf88588543 0x1fbc42e8851101a 0x55c0a98ea70f56) (w 0x34bc0a98700872b 0x1b940ae86cd134e 0x44c0788a0513aa 0x2754378450f872a)) (q (w 0x187e08980f1140a 0xe5615083950a1e 0x143e44a8bd3112d 0x1bb43978729129d) (w 0x2444047846b12da 0x55c0a8815301a6 0x9c4755813b023a 0x281c15d82bf1baa)))))))) (q (q (q (q (q (q (q (w 0x34e07884910226 0x11ae450834710b1 0x27544e740d381a6 0xe5406980f1140a) (w 0x24e2069c2a10226 0x2a6c5eb439582ae 0xe5415046ad940e 0x22dc33c439581a6)) (q (w 0x1ab607686ac8d9b 0x34c1ca8e8f1215 0x2c1c60d8924872b 0x152c55a8d791ade) (w 0x2a723afc5fd0dab 0x1e5e07b848b174e 0x202e45288950bbe 0x161e41988b10b0d))) (q (q (w 0x161c2d48b990ff1 0x1b322c3c9f31cae 0x14841048587107e 0x17ec2fc82d90b82) (w 0xa14282841b0842 0x37044bc895b062a 0x1264248880b048e 0x1b3c0f484a50942)) (q (w 0x2b44513893b0eb6 0x17ee07b89ce8b0f 0x12643568587131a 0x1264248880a8b0f) (w 0x349c3cb8e908d9b 0xa845688a270b0e 0x161e1ca849101a6 0x15142ef857d1c4d)))) (q (q (q (w 0x206444e88a5113e 0x1e823cbc8911132 0x234446985450afa 0x2f446bc8b6c8f43) (w 0x346c16183591c42 0x5941b1851d04be 0x122c21c85d50bb2 0x304c2ef87a101ee)) (q (w 0x1b3c25284990922 0x289c49d87890efa 0x3dc74e47a195a2 0x1e844808e85120e) (w 0x128424885ab0f2e 0x24ec3c4877d0eb6 0x1e6c3c18ad1144e 0x240c21c8bcc8f2f))) (q (q (w 0x3a442d580f70916 0x161c3cb88fd1a4e 0xa8406983950922 0x252c2f086e281a7) (w 0x1084212831902e2 0x370441f88b71202 0x1d7a1cacdb11aaa 0x22cc48588fd1a4e)) (q (w 0xb6416a8395106e 0x3a846b98e3b1bca 0x24d449d877d1a9e 0x61c15e439581a6) (w 0x27ec2ef85d90bfe 0xaf644e88a50a8a 0x126408680f71c99 0x34c15083950922))))) (q (q (q (q (w 0x24bc2488cc6872b 0x1ebc129892b1bb6 0x222c44385df02ae 0x25c0898879111e) (w 0x177c2dd86208b0f 0x1d7e480831d16b6 0x5c45e883191249 0x252c23186e30dce)) (q (w 0x1d7c2a289171232 0xb5421084251bca 0x1df43c4878305b2 0x1e6c71d8d55156a) (w 0x161c6b98ea11276 0x1d7e15080d3072a 0x188441882071249 0xb5427584e70bfa))) (q (q (w 0x38ec31d877d0f12 0x23f445988371276 0x35cc485831d1a4e 0xe542c38ea10ebe) (w 0x1762273c2a101a6 0x38323afcd2b1bd6 0x93427c862309d6 0x1d7c5ad8b9d063a)) (q (w 0x12942508c130bbe 0x3dc248848b0872 0x1df43678499021a 0x2b44513893b0f12) (w 0xb040638bb28ebf 0x27ec3af89008f2f 0x1df45138783057a 0x10e449d8ad10f36)))) (q (q (q (w 0x1e5c0c3848d06ea 0x43407b84910916 0x139c15085870932 0x238a15ec39501a6) (w 0x222c693831d09f2 0x161c15e88a11216 0x34e06982a1072a 0xa863d782531451)) (q (w 0x166415ec1551c35 0xe5606b8103112a 0x139e13b8a6d17ad 0x13e60a8807f1baa) (w 0x13e41cac395112d 0x3a9a27cc54d14d2 0x13e642384f902ae 0x54c0478eab1711))) (q (q (w 0x123402689cf057e 0x1f4c35680f713fa 0x124424c84a9112a 0x35c73f44f989f2) (w 0x54409c82048b0f 0x22c4fe884d0b0e 0x1df420d87031096 0xb6c53486030ec6)) (q (w 0xd1c42a85451b7e 0x2dec3d5458789f2 0x15142c381571222 0x161e27c834710aa) (w 0x24445b88ca50fdd 0x273c0ab89cd02a6 0x36fc35680f713fa 0x15142c384a91416)))))) (q (q (q (q (q (w 0x13e627c834710aa 0x197448f82670dcd 0x160439082890bc2 0x14343b185070afe) (w 0x224c289841b17d6 0x16ac0d985b1113e 0x335c18983391a4a 0x206444c889b1122)) (q (w 0x26b2133c1f30a8a 0x16ac2c1889f0796 0x47c09b87f5112e 0x26b2133c21f04ce) (w 0x3f4283c89515d6 0x87c06b82671036 0x29f46d4889284cf 0x37c22c3c19d0b62))) (q (q (w 0x2f6a3afc3110672 0x144c390848f123e 0x227c31b88950872 0x16ac26d87810e6a) (w 0x47c09b87f5112e 0x226c0f985870ebe 0x8dc14b45878a8a 0x2f5c15d819d05e2)) (q (w 0x99c2c3881b04ee 0x136c2cc42378fa6 0xc4c5fd8c8484cf 0x4d471b8896852f) (w 0x227209ac297023e 0x3dc2834237846e 0x141e44e821f01ae 0x227c28485131651)))) (q (q (q (w 0x1fd444b85ab09b6 0x61c0ce875f026e 0x4de15f81f31136 0xadc44a819d0269) (w 0x4dc40d82771d36 0x8dc089889d0a0e 0x145209ac89d0a8a 0x3214005875f0672)) (q (w 0x281c138816b033a 0x122c08982bb057e 0x12a444a87d301ee 0x4d444d84910932) (w 0x352c5758d56826b 0x8f42d88d7704ae 0xcd419c82b502b6 0x35c66b83130676))) (q (q (w 0x7cc4ea813b011a 0x16c44104137870a 0x3a9437487630836 0x2240ad42378f96) (w 0x4e418781510676 0x8dc13b80f90a0f 0x94c5bd4137826e 0x55c374800f0a8a)) (q (w 0x44c0788a0513aa 0x27544c64137826e 0x32dc08980f1140a 0x4dc11bc3850932) (w 0x4d606984f9026a 0x1d8c20d85b110f9 0x25c44387d105b6 0x4dc0ab82a0826f))))) (q (q (q (q (w 0x25c09a8879126a 0x1ebc129892e826f 0x21fc0898cc702ae 0x4dc04b84911c62) (w 0x25c09a893510f2 0x56c12b823c826b 0xc4c3af833b056a 0x7cc09d808d19ae)) (q (w 0x4de47980f90de2 0x275437882770a0d 0xd1c42c861f026e 0x25c09a88a11116) (w 0xe543d8413581a6 0x12a444e85450492 0x54209bc1e90fa6 0x206c150c54d00fe))) (q (q (w 0x151412487b1026e 0x7a43e984a9113a 0x15340458150872b 0xd3c44a82271126) (w 0x9243d88137072a 0x12a444e854503d2 0x2bfc4e541378fa6 0x12644ef88950d5a)) (q (w 0x290c124875b0922 0x5440ab87b10852 0x22742a2854d01e2 0x926543889e844f) (w 0xe563af81ef1be1 0x4d409b822703d1 0x89e2bd8630826f 0x177426983151942)))) (q (q (q (w 0x252c55a89250eb6 0x25fa27cc2471276 0x7a427c87e105b6 0x13e609b80d3026a) (w 0x56a283c103196d 0x54403f8055184a 0x141c30fc13b0b0f 0x12a465b834f0f96)) (q (w 0x272227cc0d309f2 0x141e047805512da 0xc3c0eb83150d45 0x37f400746318626) (w 0x141c31882770dd2 0x3c40a8815700da 0x350a007c1e9048e 0xc4418781f703de))) (q (q (w 0x3702318c0d30a0f 0x7a409b8631062a 0x9dc0b44631826a 0x4da31bc311061e) (w 0x3e27c8135001e 0x3c44b446a38276 0x3e27c800f0d46 0x299a351c0f71555)) (q (w 0xb8c36782b7125a 0xce40eb8d4906ae 0xc4c5fd88cf062a 0x273c13b834f0c6e) (w 0x91c06986310d46 0x13e409a81e9026e 0x25a209bc00f0932 0x126409b813b0d46))))))) (q (q (q (q (q (q (w 0x1c02007c4f9001e 0x4de09d81390266 0x40c46a879f11c5 0x4d43f2858701ae) (w 0x380a27cc00f01a6 0x7a47038507062a 0x34c00788a1026a 0x25745c344f989f2)) (q (w 0x1b452f89aa8a0f 0xadc0c3815102ae 0x141c3f282e301da 0xc5419d83391a92) (w 0x9dc31b831317f6 0x4d40f484f90de2 0x3c47988a101a6 0x4ec09c86f081db))) (q (q (w 0x3e00780ed09f3 0x3b64af8e3508c9 0x3b2232c9f51b81 0x4d4081810d196e) (w 0x141e07880d7001e 0x272c3d8854512a1 0x24440f48961113a 0x54403f808f12da)) (q (w 0x2fa42e246318012 0xb542908ce48d5b 0x108448b891905b2 0x25e43c1895b1942) (w 0x1e6c6e086cf0eb6 0x1d7e2a282471276 0x141e28381350c61 0x5540458e1b1c7d)))) (q (q (q (w 0x1d6c52187b102ae 0x3e40a8893b0e42 0x227440d81e9112e 0x252a283c507026a) (w 0x10943af84a10bc2 0x7a4318c24712a6 0x5544a289608ebf 0x3c3af8465048e)) (q (w 0x119609a81e90a0e 0x16a42098b6b113d 0x35546e584151126 0x141e3cd87830a8a) (w 0x1f4c3afc0f718b1 0x141c24c84a9021a 0x16c0298009113a 0x136c09787f480a7))) (q (q (w 0x432283cab5112e 0x1e7e24884990916 0x206c05e80c50a0e 0x2de44ad405380a6) (w 0xc5c26a84250dc6 0x35546f686cf0632 0x141e49d8dc1156a 0x22bc417811f11be)) (q (w 0x14c318888711d2 0x3c09a81e908ca 0x24843af810c8f43 0x7a431887a10932) (w 0x4d4007846500a6 0x20bc283475f8012 0x18c444388e9115e 0x3143cf88df03d2))))) (q (q (q (q (w 0x47c31886e9017a 0x7a4007846500a6 0x1f2a029c75f026a 0x379a232c0bd0d46) (w 0x13540aa87c114be 0x355455a83e712ba 0x1b3c47888b3106e 0x201a283c8e31276)) (q (w 0x249c70381531626 0x222c45081e90a0e 0x3e029800f026a 0x1e7c55a812f12b9) (w 0x25ec60f889480a7 0x141e046815101ae 0xc5415a8d8b0479 0x18c60f98cd70626))) (q (q (w 0x141c31880ed0219 0x25ec06b80f1196e 0x3c09a808d02a2 0x372c7278ab481db) (w 0x18c626d8bce8a0f 0x20b2283c5b10a0d 0x2f4432e89250412 0xb6416a84630dce)) (q (w 0x245c48c8e511296 0x1e6c3c1875b0a8a 0x1d7e49d877d1bca 0x1e864fd81871765) (w 0x1fd444b8b0d1a8d 0x1e0c3d0480b90f2 0x29c28547a18f36 0x237c0ab84db128a)))) (q (q (q (w 0x23a444389211006 0xdd440587a1105e 0x40c3cf848d0872 0x141c2488499021a) (w 0x29e004813b0262 0x2ad421084250ebd 0x4d405345079aaa 0x2252053c0ed001e)) (q (w 0x26b2076c49917b2 0x674076875f9b96 0x87c40d8277052e 0x341618d1681db) (w 0x2fec18a833906aa 0x233c13b86370d46 0x32ca14bc98d0fb2 0xc541aa82c31d36))) (q (q (w 0x126425482970c6e 0x24ec36780ed0a0e 0x9342128b1881db 0x24946aa8ab50d9e) (w 0xb8c68d42979276 0xa5c24c892111a2 0xce46a488030366 0xc4c5fd83150676)) (q (w 0x23ac37482770c6e 0x20bc45788e9113a 0x87c3af40ed81da 0x123474c8796852f) (w 0x434171c0fd0f3e 0x206c14b84910932 0x1f2a14bc79b0f06 0x43417185fb8bf6)))))) (q (q (q (q (q (w 0x141c24884990952 0xa5e3cd8783052e 0xb8e6e585b11181 0x200c12981590f79) (w 0x1c641618d4706b2 0x257c69f88df0d9e 0x1e7c21c80c71276 0x1264490810d01ee)) (q (w 0x2274374888705c6 0x4d406980ed052e 0xc4a069c0a7001e 0x1a8e0fa80ed84ee) (w 0x5cc0bb810905e1 0x273a084c5fb1966 0x141c24c84a908ca 0x225a232c81b0dd2))) (q (q (w 0x17ee55a85079c36 0x4d4053813908c9 0x1e7c171475f81a6 0x34c23280c5017a) (w 0x3c053875f052e 0xcec31b40a7826a 0x225c686889281a7 0x16c44624297913e)) (q (w 0x2354748848106fa 0x5444bd870b01ae 0xb8e47e808d12be 0x1bec2488aff1d21) (w 0x23144b6895f1aaa 0x3e40a889db0112 0x3c09a82e30de2 0x278462e400f814e)))) (q (q (q (w 0x1a0c04e814685c7 0xc6c49d8b131b5a 0x2e1c3f281570f82 0x201c471895d0636) (w 0x228409d81311116 0x4e4029409d823e 0x27437880bd018a 0x3e0538135001e)) (q (w 0x306450983191061 0x24ec36782db1ae2 0x27618a8bac80a7 0x15cc04083c30f1d) (w 0x37ec28988c70e22 0x396448280630afa 0x1d1c18a88091732 0x2b446e089f30eb6))) (q (q (w 0xd1c47f890d1276 0x2eaa031c909048e 0x144c2b98d990b02 0x97c0eb81f7120a) (w 0x256c1878311050a 0x1b3c3a38a27062a 0x20ec49d8ad11b82 0xe540d9834711ea)) (q (w 0x23fc47b80630c32 0x18da031c90910b6 0xd1c0318dc1062a 0x37d2031c90910b6) (w 0x2ebc22e85490a8e 0x1c8421489650b8a 0x1f0a053c93b0eb6 0x2394053813582aa))))) (q (q (q (q (w 0xc6447a88b51076 0x2c4c4048dc1062e 0x24241a38247111a 0x18c47f885b1146) (w 0x99a031c00f1146 0x235c06b80f1196e 0x3a22053c38513aa 0x136c0538baf0836)) (q (w 0x29e031800f1212 0x32dc2d88aeb118d 0x27540a988d701ae 0x3a220a3c909070a) (w 0x151e26c8465979e 0x1c842a38c251219 0x29c40481471276 0x7cc007890911fe))) (q (q (w 0x29e00788e500c6 0x231c03680890685 0x44c4ed8151196e 0xe1450280f911ae) (w 0x1c8426d8464828f 0x151c48643439276 0x24241a1880901a6 0x51c472893b0e42)) (q (w 0x3c47f80a70e3e 0x9fc69b40a780c6 0x37b43ca842508ae 0x36b46a38355156a) (w 0xc6c26d8b13024e 0x257c38c893b0d9e 0x32dc4b2427f812e 0x1c840aa81530f86)))) (q (q (q (w 0x9fc40480971276 0x22d447a888d11ca 0x18c048897b1076 0x3c45180a71212) (w 0x135c26a8e8a8123 0x231c20d8bcf0b8a 0x249418c83170122 0x228c47a88b51076)) (q (w 0x23fc49d875b0e42 0x29c44680971212 0x4d2048c00f11ca 0x9fc404809104a6) (w 0x23d445a883b11ca 0x2424053888d1146 0x37e41aa4091801e 0xd0e18c865c826b))) (q (q (w 0x276a22bc08d12f5 0x1c7c031846581f2 0x120a2a3c00f0122 0x124c26183c5002a) (w 0xdf462e8afb179e 0x231c20d8dcb1c12 0x23d441d88e50a8e 0x235c048871f014a)) (q (w 0x1c2c37d893b0e42 0x29c446809712be 0x151e007890911fe 0x1c6455a8b570999) (w 0x124457f468392be 0x1194463841b1b96 0x151c07e895f0df6 0x223404b80910e3e))))))))) (q (q (q (q (q (q (q (q (w 0x3c4848063014e 0x2022048c13b00c7 0x20ec472827f0262 0x29e44688f5116a) (w 0x29a2a3c1030d05 0x242445180630122 0x4e438f4091801e 0x29e031800f0122)) (q (w 0x20ec13f812f1011 0x239444688f5116a 0x24438f88a31212 0x3e00780a700c6) (w 0x18e09c813b0e3d 0x23c4e58c6b1bb1 0x27544ef87030f62 0x35c39082a102a2))) (q (q (w 0x2426d82670a12 0x1022048c897113a 0x224c50b841d0796 0x1ec444a84430b46) (w 0x1fd42cf889f02aa 0x225c44a84990122 0x14244df8dd88123 0x361a053ca0b109a)) (q (w 0x126465b88b902ae 0x29c1a38a39156a 0x3c40ad40a78b46 0xe242d187f88d07) (w 0x200c3fd83470932 0x161a3afc4db0fde 0x107406b87b902ae 0x1c2c2d188bb199a)))) (q (q (q (w 0xd1c24c895f1aaa 0xbbc3af884f1196 0x30ba053c5a5014e 0x212c3d5837d0796) (w 0x21545058857109a 0x11d40a54587868e 0xa4c2f8805108eb 0xcec3168311061e)) (q (w 0x1c8455a8ceb09a6 0x168c00740519276 0x16942c380508be3 0x54c65b81550be2) (w 0x167c0078091014e 0xd1c6c74051801e 0xb6c2d2884f0b0f 0x54c02887db0f72))) (q (q (w 0x3c04880a702aa 0x23c3c98bf080a3 0x246004897b0206 0x2b2c3fa405180a2) (w 0x5942ed40a7912a 0xfa435945f182c6 0x15b43cc85d70892 0x39147428d0f064e)) (q (w 0x1e243cd8a0f15a2 0x15b646688a91276 0x1b3625486cd0fa5 0x1e3e6ea80f909cd) (w 0x234446985130ad9 0x2ebc24c84a1094a 0x26323cac2ef156a 0x1e523d0cb471ab2))))) (q (q (q (q (w 0x29c3d0827712ea 0x4223cac2f3053e 0x1b343ac47a1869e 0x178c35946cd914a) (w 0x2945e585db0746 0x269c289844308fa 0x135c70888d91202 0x1d646c18de509aa)) (q (w 0x257c3858ab51aaa 0x1ace3cd8a0f1252 0x1364289856d175d 0x129474288d111a6) (w 0x1b3435984990942 0x15b63cd8a0f053e 0x15b2359c4430dc1 0x1e84179879501a6))) (q (q (w 0x3c2cf80510f1e 0x1a8c0fa8d948adb 0x22744a4889e8d47 0x3c2d2856c8d9b) (w 0x22412e87b88adb 0x22ec0a8837d00da 0x8dc23280f91196 0x8de1a3884f070a)) (q (w 0x304c2fe82d90da9 0x1e6c49485df1566 0x25d22fec93b0d9e 0x12642fe88e70b3e) (w 0x3c42787a11196 0x9dc41388db1156 0x14441488df046e 0x3c2d2856d112e)))) (q (q (q (w 0x8de2d1889280a3 0x242b6ca4118b1 0x43424c895f0e16 0x1b56007805119e2) (w 0x24370c10318b1 0x299236ac0510daa 0x35c4e9478f8f26 0x12644af870b17a6)) (q (w 0x1446788457021a 0x1ec236ac6d5001e 0x306a3c9c89318d6 0x1e56599892505aa) (w 0x2fda3d0c9cb12f5 0x2cc42ed8bcb0746 0x283c4af870b0886 0x168c532480b8f36))) (q (q (w 0x434418c0fd107a 0x143426a84d71016 0x24ec390829f0a12 0x29443d8883126a) (w 0x3c44388890a26 0x21fc0818a749017 0x283c3c1880b0922 0x144c40b89350f36)) (q (w 0x1f1a405c8871112 0x55c05387eb00a6 0x3e40a8809902aa 0x136c26a85a30ada) (w 0x24ec390850909ae 0x257c3858d83021a 0x3c36a880b126a 0xf3c268405380a2)))))) (q (q (q (q (q (w 0x1b6c32783870256 0x2cc400e83a31386 0x27bc47d80a517a6 0x360c029882f0dd2) (w 0x257c38c870b021a 0x379428686d51016 0x142426b84d50efa 0x14449a893b0e42)) (q (w 0x14c418810880a7 0x1e7a029c00f0daa 0x434081848d1c96 0x14402984910932) (w 0x3c2d2800f0b3e 0x3824371879480a7 0x18bc45d8455062a 0x15cc2bd85a3149a))) (q (q (w 0x134c1f381e10a26 0x2ad44a188e10e8e 0x17f4473859f15a2 0x237441388db1156) (w 0x1264440809711be 0x3c44b810d1cf2 0x14e0288053014f 0x4ae3708831001d)) (q (w 0x14c09585a5001d 0x1b3c3b0405180a2 0x303c31b40539276 0x15b60b589748257) (w 0x30aa2fec4150b99 0xedc08e46d58526 0x285c44943b38766 0x1b86081878e876f)))) (q (q (q (w 0x14409d81090409 0x2632102c0510272 0x14409d81098212 0x14409c82050932) (w 0x29c2d2875e840b 0x1e3a053c205001e 0x29c3afc1030b46 0x3c67885fb156a)) (q (w 0x168c41040a7840a 0x1ba408480970712 0x29c0988829102e 0x29e102800f00a2) (w 0x29c24c875f0219 0x2e6a053c205001e 0x2f406185a51072 0x8166d787b88213))) (q (q (w 0x1440538109001d 0x29e2898d1080a3 0x225c44f81099126 0x3c465b8bd28bf7) (w 0x1404047815101ae 0x26c437c809111ae 0x1c7c472879b0c72 0x14442d88a3068e)) (q (w 0x32dc26d8ce08123 0x5540ab897b1012 0x216c1a3809100fe 0x14438f88e51146) (w 0x37da048c00f0b4a 0x167c51b45018586 0x216c1a382450456 0x49c2a386ca8ebf))))) (q (q (q (q (w 0x1f0c0aa880909b6 0x1aac273888d0ebe 0x1b4472800f0d1e 0xd1c04880f902a2) (w 0x151e028885b1146 0x257c1e586fb161d 0x243518147120a 0x10341d283c4828f)) (q (w 0x1bec26a8b0f1642 0x25c4af8baf1286 0x23d441d8147111a 0x107402888ff014a) (w 0x119404488c70f86 0x3e40a8806d0a8e 0x24602888e50122 0xbf20a3c4471c31))) (q (q (w 0x1b5c3638355129a 0x11960028aa6888f 0xc4a2a3c36d08a1 0x72c17846a383e6) (w 0x1b2e13b89748d8f 0xbc23afc1e105fd 0x5ac65982c101e2 0x1d860bb817302ce)) (q (w 0x280a3cac32d14c1 0xbb60c1817d05da 0x234c46a879511b1 0x2540a847958ff6) (w 0x24ea40bc1011017 0x28d443048318966 0x23245d188e69073 0x397447048ab920e)))) (q (q (q (w 0x270438988ab099a 0x25c48d48b78966 0x24860808c489237 0x107403a8b770a15) (w 0x64435349238966 0x15845ef46a78966 0x24be2598b2e9257 0x2e8a49bcd671531)) (q (w 0x238a49cca61134a 0x1c4249dc8bb0836 0x91c1a949418796 0x192432688a0928b) (w 0x241432189029297 0x25462598ab4929f 0xd624b0c9631141 0x336c4644963850e))) (q (q (w 0x25fe1a38d5e92d3 0x26963de81910f59 0x1a02491c3cb1245 0x132c5d1804300e6) (w 0x1c844ef899d0816 0x12cc1e5841d0a16 0x227c49187b080e7 0x10e459a46819126)) (q (w 0x248e259848b091a 0x2b824e4c1330b35 0x21ca4e7c46708da 0x27b2505c8fd0322) (w 0x1e1c26549ed8966 0x11f23c3c4b30796 0x12cc286447d8966 0x142625985088a1b))))))) (q (q (q (q (q (q (w 0x133a4b2c4b312c9 0x12cc26644cf8966 0x132e25984ca899b 0x1202285c4b30a15) (w 0x12cc24144818966 0x11fe259847e8907 0x25e2268c4b309a1 0x12cc20549798966)) (q (w 0x1036259840c8817 0x27ca207c4b3081d 0x12cc33449f38966 0x271e25989c68cd3) (w 0x26ca3b1c4b30ec5 0x12cc49f49b38966 0x1a3e259868e927f 0x2b423cdc4b30f35))) (q (q (w 0x12cc4af4a298966 0x18e6259863892bf 0x2dba51ac4b31589 0x12cc49e4a378966) (w 0x29062598b38927b 0x2d92521c4b31641 0x12cc57f4a4d8966 0xf4e25983d294c7)) (q (w 0x7a2533c4b31b25 0x12cc22241e98966 0xe1e2598386888b 0x2d6a534c4b318d1) (w 0x12cc4a14a6d8966 0x29d62598c509287 0x2d3a198c4b30661 0x12cc4a44a7d8966)))) (q (q (q (w 0x2a662598bca9293 0x32c2553c4b319c1 0x12cc5d74aab8966 0x2ad62598bb49567) (w 0x353a3ccc4b30f31 0x12cc31d4ac58966 0x2b2e2598bf28c77 0x355227fc4b309fd)) (q (w 0x12cc51c4ad18966 0x2bfe2598d5c9473 0x3622586c4b31af9 0x12cc5294b198966) (w 0x292e2598a4a94a7 0x2492590c4b31b61 0x12cc6d649258966 0x2cbe2598da09653))) (q (q (w 0x26d2599c4b318b5 0x12cc35449b58966 0x2cd62598dec8d53 0x2c4a59cc4b31c7d) (w 0x12cc6b54b138966 0x2d6e2598dc0969f 0x39425b2c4b31b3d 0x12cc72b4b6b8966)) (q (w 0x2dbe2598ccc96db 0x3192587c4b3161d 0x12cc6d94b718966 0x284e2598a1296ef) (w 0x1ab2569c4b315a5 0x12cc02846ad8966 0x161e259858680a3 0xa5a366c4b30d99))))) (q (q (q (q (w 0x12cc00742978966 0x2de62598dca801f 0x254a2dec4b30b79 0x12cc13f49538966) (w 0x14e259805284ff 0x2424cfc4b3133d 0x1c644af40918966 0x2dee38584808967)) (q (w 0x12aa5c3c02f1a65 0x227c3fa88790646 0x49c5654b89914a 0xcc633283309597) (w 0x19961e58d6911a5 0x2e6646f8c5d1195 0x1b9a5cec02508c9 0x18425d3c4a3094e))) (q (q (w 0x15025d5c2e11982 0xe6e2ae8be10736 0x1d6c28583ed0b85 0x142a2a0c4210e42) (w 0x159a2aec41709ae 0x9dc6984b019602 0x2ebe0db8228975b 0x35e432e8b070269)) (q (w 0x1441e8a64826b 0x7845e2890e976b 0x2f360df8cca9797 0x37a25d7cbaf0b11) (w 0xafa5edc6d90d56 0x123430a83b515de 0x2cda5f0c4b505ce 0x27045144b378276)))) (q (q (q (w 0x2fae36c868e97d3 0x2d6a5f9c1d70615 0x78449e4b5b868e 0x303e196897e97ef) (w 0xd641aa81b5160d 0x47405b86109827 0x8444a87810922 0x54408f854d18e6)) (q (w 0x21e450382bf1396 0x3c408987f5012e 0x40c1338894983f 0x1ae40a84c2581ae) (w 0x281c4ea8cf28d73 0x1f4a615c11301e2 0x30be24d8c2d82ae 0x17ea628c41d0f61))) (q (q (w 0x1bd4188874703ae 0x1fd43c2833b0266 0x136426d841d114a 0x15ac1ff809710f2) (w 0x316c15e87b098b7 0x26c4617847c857b 0xf2c15e84cb0e2a 0xaf45fe8c5106fa)) (q (w 0x22540788d96857b 0x2bac44e4bfd8206 0x167c2d388931142 0x40c44a8bfd0b52) (w 0x315461f4aeb81ae 0x2a1c20e89df1142 0x211c3d887930b3e 0x227404789cb00ae)))))) (q (q (q (q (q (w 0x169c0a889d50542 0x240018aeb0c6a 0x44c69d42a183ee 0x1ec412e849b0fa6) (w 0x5ac4e58083142e 0x1e4e036847704ee 0x7d43d4c7a91539 0x169c0a887930626)) (q (w 0x1e020facaeb0542 0x3782150c7d30936 0x26742cf8c1f0e42 0x126c26688a30fa6) (w 0x47c3c084431812 0x225c09987f509b6 0x1346398a548f27 0x4ec09c8793112a))) (q (q (w 0x2ff62d789d68f27 0x18d4449841d0a15 0x110c266899d0e42 0x302644b811f112a) (w 0x30243d881570541 0x302644b8895023e 0x1342617c4430579 0x228a5b0c5db16c2)) (q (w 0x9dc0b34c3f80a2 0x59e15f82bb034a 0x227a5d6c3371759 0x31464f48897057a) (w 0x224c22182bd1a0d 0x31862ef88a498b7 0x316a632cc450479 0x225c4eb889d0b62)))) (q (q (q (w 0x31a607c89d70b5e 0x225c44f8c2f1a11 0x32164eb85b11126 0x32146138b9108c1) (w 0x25c43c89d7029a 0x2bac6284c8598d2 0x1bbc2414c51990a 0x6cc26f84e3159e)) (q (w 0xe543fa89b10eb6 0x22944c486f713be 0x107c37987870816 0x110c2d088a118aa) (w 0x1ec444b889d0796 0x272c03f884718a2 0x18d444d806d011a 0x1f4c634881b01ae))) (q (q (w 0xc44575889f01e2 0x21e464280ff0a9a 0x127c61244e3812e 0x18d42d6839b1146) (w 0x2bac0b680f10fa6 0x11dc44b8313056a 0x206c02f81490fea 0x153418884e318d2)) (q (w 0x25c43c8c8501fe 0x1bbe24d832e8293 0x225c0a4889d0a26 0x227c07887d301ae) (w 0x1534189825f15d6 0x25c43c8c8501fe 0x35c37788968293 0xc4c12f80f10fa6))))) (q (q (q (q (w 0x25c43c80ff0a9a 0x227c44e8513190a 0x1ab2379cc8515d6 0x106c1128ac71a42) (w 0x127c112c63517ce 0x224c3c3c39b1146 0x16842d688471142 0x5241e186f30b5e)) (q (w 0x5b407887d308ee 0x153418982b515d6 0x25c43c8c8501fe 0x228424d82248293) (w 0x5b407887d30b42 0x311411e884715d6 0xf0c15a8d2d072a 0x524692821900be))) (q (q (w 0x138c18883131136 0x206c04b88790a9a 0x224c6348c8501fe 0x2dc44df8480844b) (w 0x8941db86350936 0x3c43e980d708ee 0x34b41ca87f5114a 0x21e42a6889b0292)) (q (w 0x321407f881b012e 0x1364334422598d2 0x228444b857d0886 0x17c1e182250b46) (w 0xe5469288a50432 0xc4418a84e30292 0x153431a889b0626 0x227c63480ff1036)))) (q (q (q (w 0x25c43c8c8515d6 0x176c51286248293 0x1d243a28a0f0f12 0x18d42be857309b2) (w 0x2ac210cc09710f2 0x175445184910bba 0x26c45078acf17a6 0xe5407887d301ae)) (q (w 0x225c2218219114a 0x22842d6889d0a26 0x227c0a481d70b46 0x226c634881b15d6) (w 0x21e464280ff0a9a 0xa0c1374225812e 0x9be04b85db0baa 0x125424e83830db9))) (q (q (w 0x1dc43858bd30906 0x1bba24ac44304de 0xf242668495015e 0x224440c8899088a) (w 0x3c43e9829f01ae 0x22941ca81b3007e 0x226c44b84430432 0x1d242b985810e2a)) (q (w 0x153440d8513044a 0x16b444e8c6901fe 0x168c450814903ae 0x21e46428aeb113e) (w 0x127433c43c9812e 0x1c2c05a8bd304ca 0x1dcc3b880cb09be 0x17744c485d50fea)))))))) (q (q (q (q (q (q (w 0x131c24a86290c5e 0xf242bb857f09a6 0x1d242b9857b0b02 0x22941ca81b3044a) (w 0x144c44b84430432 0x168c2d688a1113a 0x224440c88991136 0x3c43e9829f01ae)) (q (w 0x75c01f8aeb113e 0x1534634881b0292 0x25c43c8c8501fe 0x1f4c0d18786816b) (w 0x5b40f9884701e2 0x227c23b88970796 0x228404b887915d6 0x524628889d0b42))) (q (q (w 0x31a464280ff1036 0x24ba10cc0b51126 0x229418784d9062a 0x228410c83951a4a) (w 0x225c44e84430b42 0x227c31a889b18a2 0x206c0a481ef15d6 0x321407f854d18d2)) (q (w 0x2d4449809710f2 0x52617282ba816b 0x107428589e1161d 0x1c8439742198c6a) (w 0x89623b840b13be 0x8921e4c5a11139 0x107c53f4225883a 0x111644b83cb113e)))) (q (q (q (w 0x125662e89b71521 0xf140a980db0fa5 0x226426d84d50fea 0x176226fc8971032) (w 0x287c2f086b1054a 0x18d404b83c50cb2 0x137c26642a5879a 0x24a45e982a50152)) (q (w 0x1c941bb837f0e06 0x1264397825d0e42 0x11dc44888191132 0x89422288970886) (w 0xeda271ca270e26 0x138c37a840d0b4e 0x8941e5889f088a 0x8961ff889708ee))) (q (q (w 0x24a459883770549 0x1c8439287030ed2 0x48c06f899f0a12 0x1fd4133878109b6) (w 0x55c0aa87d30932 0x18d444888191132 0x2272133c8970886 0xffc152c89718b6)) (q (w 0x8946e988470b5e 0x8961ff82670f62 0x2f1a133c4990e69 0x111613b863719fa) (w 0x47c09982670fe9 0x25c43c809502a2 0xbc2133c897016a 0xaec0d18113142a))))) (q (q (q (q (w 0x5444e5827717ae 0x275c133854d187e 0x17d411288930b62 0x2d404b88790c6a) (w 0x4b2112c8970886 0x267c56180df07a2 0x7c426c889f0b32 0x4fc0698bad114a)) (q (w 0x1f4c0ad89d90936 0xaec0a4811305c2 0x23c04580a504ee 0x20640a889cb012a) (w 0x2d404b88791122 0x275c31a88970886 0x44c150426787fe 0x4ec0998e630fea))) (q (q (w 0x25c43c811f0272 0x4b456142a1912e 0xf3426f84e381b6 0x277c381840b17a6) (w 0x143412e872106ee 0x56c20e849b027e 0x20c08987b10fa6 0x224440c80111a76)) (q (w 0x225c2218635012e 0x138c2cc437780da 0x229412e84d906fe 0x1f4c01f861f0936) (w 0x5540a987b10132 0x21e44488819027e 0x224c44b8443012e 0x2d431a815100da)))) (q (q (q (w 0xf2c2d3889e84bb 0x18d43e9849b133e 0x137e44b87f509b6 0x55c271c5a70d01) (w 0x9743fa84db09be 0x224c150815106ee 0x225c22180b50b5a 0x9764eb8635108e)) (q (w 0x224c61781f5113d 0x225c04b887904ce 0x7d612e889d13ae 0x1e0415e8c1f1b2d) (w 0x4cc3c987f5113e 0x97444e81f5023e 0x110c04b887913ae 0xffc60441f5912e))) (q (q (w 0x21e409987f508ee 0x1fd426d8cf9012e 0x225c04b88790266 0x16bc152425d83ea) (w 0x2d40fa825d13b6 0x385a05ac2251146 0x7d604b84d909b6 0x29ea112c3cb05bd)) (q (w 0xafa12ec4130b52 0x16c44eb826798e6 0x224c0808139009a 0x40409c82668543) (w 0x40407d881a84cf 0xaf635180b5112a 0x310c62281790361 0x24840a68c328363)))))) (q (q (q (q (q (w 0x40c4eb809710f2 0x25021bbc0b5112a 0x22842898bcf1692 0x169444e889f156e) (w 0x13644eb85af0b56 0x138a26fc8a5112e 0xffc44b878f09b2 0x5443d08d3b180e)) (q (w 0x3a6c42382bf18e6 0x18d445284df070a 0x21e405a8895009a 0x30fa26fc377012e) (w 0xe540d181c9130e 0x301c1ff82990c3e 0x31cc0a887a11a76 0x226c1c28e9b057e))) (q (q (w 0x2d444a804d0c6a 0x137c1bb809710f2 0x16ac1e5889e8533 0x5444eb898f112e) (w 0x17ea26fc29906ee 0x225c2d581f512d6 0x86420586f50e8e 0x10742d7889d09be)) (q (w 0x264c4c780890f62 0x275c0a889db00da 0x25c43c83770532 0x2b9c20d8c9486ef) (w 0xa6426fc9d70796 0x225c09987f5023e 0x341c04b887906ee 0x1534150829913ae)))) (q (q (q (w 0x21e405a889506ee 0x33e44eb4299812e 0x2d444a8299053a 0x1cc0fa830e8543) (w 0xa8431a88911032 0xa744eb8461113e 0x5543d8813f0532 0x25c43c80b5112a)) (q (w 0x22456087b083eb 0x118444f82a100da 0x275c44b81f50fea 0x2d444a8299053a) (w 0x5420fac09710f2 0x25c43c81f5057a 0x225414c829d13ae 0xa7426f41f5816a))) (q (q (w 0x225408f82a10532 0x225c09987f5016a 0x341c04b887903ea 0x225414c829d13ae) (w 0x110c4f640b5816a 0xa662fd889c83eb 0x2802150c44309a1 0xfc41ed42bd8a26)) (q (w 0xf6e11681e886ef 0x21821f8c64d1905 0x224444e889f0d6e 0xfc2230c64d1132) (w 0x137e0c1817d0302 0x329c315833907e1 0x168c4a544e3955e 0x19e62b084e28cd3))))) (q (q (q (q (w 0x3522340c64d1139 0x1fd2174c2eb05d2 0x227a358c64d1596 0x193443046b78c9a) (w 0x1bce186888a8ddf 0x222a397c3390621 0xb841f8473584d2 0x39b23a2c46105ca)) (q (w 0x12ac17e88e10956 0x1e1e38c8ba28ed3 0x224c2fd81270e9a 0x2ef427a864d0fea) (w 0x137c4f58669155e 0x1adc0f084d31346 0x19a432688928bf7 0x1e8632688988f27))) (q (q (w 0x1e4c248873f1345 0x16545de89219bc6 0x183c161874492d7 0x16842da89eb0bea) (w 0x252c2d281e90b3e 0x138a3a2c9a10c6a 0x1d12271c9eb18ce 0x12c449047458426)) (q (w 0x1adc2d0868113d6 0x2ec24c4c94b0b3e 0x2abc4908bbd0bf6 0x168434084df13d6) (w 0x16940f4859f0d6e 0x17ee4d086351296 0x173412f8b1b0ddd 0xdcc2ca8d510eda)))) (q (q (q (w 0x17742f586050c12 0x27ac55789a10bf6 0x1adc2d0868109be 0x252c2d281e90b3e) (w 0x1b722fdc9890c6a 0x14e40f1807906f2 0x1aac3c18229045a 0x29443a78749087e)) (q (w 0x144c31a83cb0ae2 0x1e843c98891112e 0x167c35b85a10d02 0xf7c31a85a503d2) (w 0x9ac326823f1296 0x1684340819102c6 0x18d44a585a503d2 0x14e420385708e9f))) (q (w 0x1aac4a38a47045a 0x1d3c2eb87730ede 0x1e4c58d86ef0322 0x144c31a85a503d2) (w 0x167c35b85a10d02 0x3a7c23f1296 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,9150666050926625734784),(13,10847144907794660253719),(15,487301631484064890391735115939970007236679),(30,128103306305670),(37,117660227911766),(38,14429921343),(40,9150620989088540393593),(41,626464155521392690510996947000),(49,1116995522328051832),(57,21269818378194717900985311825171283985),(61,806229005225246854),(66,788223404620783751),(72,9150620989089882620032),(75,516155),(78,11806767489217102094398),(83,13355924651156800397354),(90,524351),(91,134700644655253),(104,25942769225122153660684405521167855167062856146970),(105,76471457997153916479946886),(106,62266099870727869073277062),(116,91276187042908412123127846),(118,842273747041992851),(122,1040432681274515591),(131,963870386017198219),(132,109415387215624099731079210),(134,14362820694),(137,12416393279),(149,6936818045462168944774),(150,163425615864559321056148537350),(154,284378990019264941660099759375291865058432663249289250),(155,102814740168732),(158,102265051635847),(163,2028456387020017684960776139390982),(164,1121496924475957398),(174,80273610948643),(179,6899911046515867697290),(180,94018043199622),(181,98416089710726),(182,1917155),(184,14905419600110310195234),(185,92918531571846),(186,95117554827398),(187,99515601338502),(194,194620672491619),(203,10846928735012546469894),(204,103916131229862),(205,10847144912192706764806),(207,9335115476167445512380),(212,100616790794378),(214,616564265785070719723181252782),(215,1035923583082487942),(216,5111635216467800335646038409986182),(220,7302553858654636807934968194465862),(225,69520097645399546329964718),(229,833262149740863630),(242,13355924648406880313355),(243,163425616307353245215308726278),(244,11677450286),(245,10994736881380184383498),(250,4722780864068981342234),(252,1053937981860438154),(258,113259362074705),(268,3394556734619277991950),(270,8707655931444491026493),(274,264946977058599275319421034510),(275,1139544860908814445),(283,16173875264),(292,1062960574143217728),(295,11806492703664235683857),(302,8154397743114857177230),(307,7932942225992777425031),(311,61478823288673757292613076900626317330),(316,100067639189650),(317,102266662445202),(319,2596428233942795405267833366790173),(323,1116992773347090489),(327,138544371204158),(331,12766200854575015526426),(332,13356496678136182210602),(334,118209782366271),(336,1558295504688332826),(338,8486430111642738491455),(350,264950604278825019570458869839),(355,8295815049477530046913680240992290),(359,11437526291494759424041),(367,227808473316528056540720521230),(369,13023865234634687766542),(372,9187505471138766872729),(374,136904567079064),(375,16912711773),(379,2434136767347830231678982132613144),(380,7017961338679986557122570189225990),(381,1414163272303001642),(382,1414163272303001626),(383,1414163272302936090),(384,1414162721943142426),(407,3615971714397513334806),(408,11621863147636018077725),(409,2515266397298923014271456770277404),(417,1012665177679282912195445588002),(420,8855225365589321138288),(421,2454451367623817491130021256298518),(423,69521167570066619963170950),(434,14794739153262386675778),(443,121509860958346),(450,968376736504209471),(451,846849518089030855946956030024),(452,38689426666823268199686206),(453,136903627759817),(454,579418810166048820720061988999),(455,1139539913106481325),(457,1040450275608486038),(458,76472970648196653763477643),(461,5050891987919620723782104919621766),(463,1035947225669755014),(473,7416487435122425118868),(475,1035945575864393792),(482,2028466290842674116885172300431366),(483,13355929156954645700650),(484,16174071872),(489,454634856505781752285016908601761049657410),(493,11142617080943813640206),(501,1000292125770471208420668547106),(503,126941195970631135958482956),(504,98967590600833),(505,1139531665762771132),(506,9187577558973266985127),(508,9335151511563211866284),(516,26599578134329822517215302),(517,1504246261309063182),(518,1504246261309030414),(519,1504245711217672206),(529,16617155297192223428673112734328700945),(533,1026937277300465809),(539,131955691233424),(541,465523393786755840861655188370248951742470),(546,5111630265009026004214617572720774),(547,8681324441756734285429564993134618),(549,1085492868750647441),(555,968374536943911051),(556,487304290122605574901487157182466651111458),(560,4746653354683446747060286807015471),(562,118207567487111),(565,131953073193023),(567,76171514195260712118812839),(569,9298262516566905512115),(570,74054823978158554413744268),(574,1540279456911474758),(575,1540279456911474710),(576,1540279456911376406),(577,1540278906820018198),(578,119310837670039),(586,31133197558862717720846350),(597,11585037196439035723823),(599,1026940026482163865),(601,23287824446),(603,1121521666105114777),(604,125359158403281),(606,136354006220952),(607,819754099772031030),(608,9150553451042148909206),(613,1558296054712647754),(614,1558296054712647706),(615,1558296054712582170),(616,1558295504352788506),(623,1876097),(625,9003074085038220255361),(627,69520134534379144305860742),(628,15052993575241854238749),(630,1012665177679282903948303024157),(632,2515266406971510306941989988876316),(633,1139536064882999453),(636,1080966725309087856),(637,871585959134056323021737558103),(638,193522167308361),(639,66524816007216),(640,824256598410469415),(641,38689574294818503111663663),(643,10469744704),(644,193522637176920),(645,193522637176912),(646,193522637144144),(647,1540348726210986006),(648,10268180508),(650,9335169510015715664027),(651,1884387),(652,1139547061341356205),(658,11806479192865622130736),(672,1855553422804754480),(675,14161649810),(678,102814740168768),(679,963865983741968409),(680,972895730300936330),(681,2271889873848535090615370251567138),(682,13282196222757367775272),(683,13282196226605859799080),(686,1585337443686146125),(690,1117024664621465800),(691,1080992019110232232),(692,131957033476281),(694,626468388938715869480406302854),(705,3357703778868505321498),(707,576496490189807633),(708,3367551376800435427685103380448792050972033058),(709,963870387493060671),(710,13429788193594314162220),(716,4722780864069048655894),(717,118209245298823),(718,1080994218401956011),(734,38690090848689112069161016),(743,96217603424391),(756,13724936103172250435636),(759,9039742366815723110542),(760,24830951459),(761,9298262511619103187123),(765,977395480831991916),(766,1085497268139065425),(773,13355929156955920621615),(783,1139513520263708811),(792,1585329197348937757),(793,11806479192865622056977),(795,6936818045460759527558),(796,28455206974),(797,563016480049315900),(807,14351864145614343323654),(808,11806425149669825175577),(809,14499438098204019736582),(810,14647012050793696149510),(811,14315123789751604543522),(812,14942159955973048975366),(813,15089733908562725388294),(814,15089887040847405711394),(815,229255959691314),(816,15532437764030356406310),(817,316946806048744554688426737712),(818,6774904233079173723743311811403790),(819,3547451),(820,1695873),(821,3186959),(824,3318031),(825,3514641),(826,3547409),(827,14499591230488700059682),(828,75264635367615904592912513),(829,3186967),(830,8892294512816187121750),(831,3547417),(832,15436095590),(833,100615784161424),(834,3514653),(835,3547421),(836,14647165183078376472610),(837,14794739135668052885538),(838,14499591248083033849922),(839,28992077886),(840,76171514195260712118804647),(841,12359895025875857899568),(842,10884029392041627942946),(844,487301465229079083184048208329127470645254),(845,3350823),(846,2150183023526277184971203076702218),(847,2150183021712667094620374800023562),(849,842270998598467723),(851,38689426536200734379425806),(852,255041945181199821217651351566),(853,3547439),(854,4722875446808048959536),(855,8486466127797655748697),(856,386276283509331995374016487466),(857,13651072556336153288754),(858,38688024552122086167093270),(859,15704531050),(860,932330895108669590),(861,8633913996085943459883),(862,3547447),(863,614054529363309102598229131288),(864,3350841),(865,9150404801458388541468),(866,3416379),(867,74960226922158432969752718),(868,10334953487),(869,626468388938756412872705859722),(870,70730646526228952619925542),(873,36574175471422335386771481),(874,139102986346675),(876,3547457),(877,3187015),(878,2028448957264014187361744988487686),(879,14647165200672710262850),(880,8486470661088258179206),(881,14942313105852063088706),(882,80273610948709),(883,15052993570294320398402),(884,1035908187906162790),(885,100615448510550),(886,118761685926041),(887,12214870070),(888,1080944184179867760),(889,8855283929978474725434),(892,3481935),(893,3514703),(895,3187027),(896,702641815480746012),(897,3383639),(899,1035927977034801206),(901,3514711),(903,117653986000925),(904,13356005721448725102666),(905,3416411),(908,3514715),(910,111838108835818465202454612),(911,1116972981198831736),(916,3023201),(917,1053922586415644778),(919,1139513521673158810),(921,3023207),(922,1080966172666945587),(923,2941263),(924,3039575),(927,32644945196747556865630287),(930,9003056047000143667329),(931,3416427),(933,134702725243050),(935,61964237458806919427686508),(940,68725584363582),(942,1666400589724663858),(943,11585037196439035699226),(944,1116993322700849286),(945,4464621029225822355481),(946,977381183086641206),(948,94909310618569417463054383),(949,287231710084410253704163573798),(957,74962256217134969624444986),(959,32342160285471894008897550),(960,3357703786015330902042),(961,3449191),(962,100949254004974105169363023),(963,15827788350986566361114),(965,61479310120979048118855463603131711554),(966,1135044010865787060),(967,8486470661086043586694),(969,1056846),(970,7707939643711617809718839538794561),(971,950361788238839958),(972,4722929496601989447742),(973,28186771518),(974,11585118278274758623261),(975,945858186396508249),(976,1056869),(978,85771571404816),(980,8486326530506415587471),(997,684627416971264024),(1014,1026919683100868776),(1029,113809789468807),(1031,783706608773414958),(1033,819735405792378934),(1035,118211392782471),(1037,80273610948672),(1038,96718788228421268221132829),(1040,927821796849270862),(1042,963869287847886934),(1044,80273610948698),(1046,13577348635934797389872),(1048,27717009470),(1050,1053937981860438171),(1052,1116992773347082297),(1054,1035943925054292115),(1056,1135006073687965820),(1087,1117010367815032890),(1109,104581381609634144050708506),(1115,8458388799046729579340905774022682),(1148,1139544860371943580),(1159,13429788191944845393964),(1160,95667176218673),(1161,1504246261309063238),(1162,1504264403250921542),(1163,196819561537603),(1164,196819561537571),(1165,11806492736650255753272),(1166,118761685925959),(1167,3383655),(1169,534855082268526168386226962446),(1170,576496490592567344),(1171,1117024659184681049),(1172,3449209),(1173,1121528812863414441),(1174,3383599),(1175,2596457948433337581060219975884860),(1176,1657386792527921231),(1177,842274847292006575),(1178,12483674175),(1179,9187577558973267247304),(1180,309519165923766794971609792538),(1181,131955220496465),(1182,576493191252230170),(1183,4722911482202137542712),(1184,109412398870107956041179215),(1185,70374650413118),(1186,792320314938127972792055300143),(1187,3481959),(1188,4722848424659320815654),(1189,1966209),(1190,100615380738099),(1191,1117024664687747178),(1192,70374918914110),(1193,38690090848697359413002288),(1194,13614057440757258764296),(1195,2515288693821595256373964144181282),(1196,91277699689437103546294314),(1197,1441214007528063023),(1198,131951865233501),(1199,28723642430),(1200,1080949679992578107),(1201,792356585258758943291015151664),(1202,193521630511121),(1203,569517405434975541838115930262),(1204,9298086840439994327101),(1205,42041886283448009949576570083358892135),(1206,131955220938833),(1207,11142315338119512449038),(1208,102266258858047),(1209,8633918497494601515146),(1210,76473192009122789901680778),(1211,911162559004888571988586995760),(1212,124523824041323385426788400),(1213,118209782169742),(1214,11437526296992653131814),(1215,11806492730053185994799),(1216,109962371203209),(1217,139104596893867),(1218,316932297389292601654705995802),(1219,1121523864993988761),(1220,119310501552236),(1221,11806461178466844139537),(1222,963850593868234838),(1224,6863013050369096958087),(1226,11806492703664571375664),(1227,3514721),(1228,4169378535259148582959),(1229,3449143),(1230,3383643),(1231,4722780864069048614986),(1232,12483305530),(1233,1056858),(1234,8486322008206566809616),(1235,1134987379708313724),(1236,3481903),(1237,38688024574640084908032014),(1238,5235015726),(1239,16980418780),(1240,3449175),(1241,4722645736836559159318),(1242,4722830383871055749134),(1244,1117010367546572857),(1245,1040432131183337622),(1246,1117010367546597430),(1247,2892119),(1248,3416445),(1249,14315123807345938333762),(1250,16980418748),(1251,3394597262068055244848),(1252,968376735967191175),(1253,80273946034240),(1254,78624410157102),(1255,8486497687635838484680),(1256,102814740168794),(1257,96217603424395),(1258,102816082477195),(1259,12215238719),(1260,810743601982406719),(1261,113811198787734),(1262,1414163272303042586),(1263,3383631),(1264,2892111),(1265,968389380350853254),(1266,27808651550416138681237526),(1267,3394610785512998879258),(1268,5839151168),(1269,2031745),(1270,4722780864068645797914),(1271,126450683011155),(1272,1134992872366907451),(1273,562985691710357533),(1274,8486340029205837258813),(1275,9297942725251046023214),(1276,9298212941231439749181),(1277,13208413754460270542886),(1278,968376736503939206),(1279,113809252540462),(1281,16711983288),(1282,102816686727315),(1283,842274297670213779),(1284,3481969),(1285,8855473083357954695207),(1286,11806492703664302841873),(1287,3449203),(1288,1035927975893524519),(1289,4722911475605067776056),(1290,102816753819802),(1291,1035945567341568064),(1292,14228807835),(1293,2089335797133173826439968242941962),(1294,2170465435547780508135207559380998),(1296,824243403734728790),(1297,1072111691360620170398830813226),(1299,3416435),(1300,27918336062),(1301,91277847263391892178780174),(1302,4280113056093288677446),(1303,32342566095828767451004966),(1304,139100838338653),(1305,1396148323836420118),(1306,4280086028447740739658),(1307,8296332496021207130562548075782162),(1308,66526628151358),(1309,13208332681418425950255),(1310,13245041498890371907606),(1311,8892393620597372199057),(1312,940939013525417482114432458781),(1313,12322888955985366491143),(1314,136355885293748),(1315,3481963),(1316,139104060407989),(1317,4612194984014522073136),(1318,1504253408134668358),(1319,911200340408682802216799174704),(1320,4280131072690821414986),(1321,4722848401019082522671),(1322,101167352037514),(1323,118211392749703),(1324,136349643128921),(1325,134704738697353),(1326,1080959577744744497),(1327,1080943079768596527),(1328,14020088508102268911676),(1329,100953275899619970961244239),(1330,8486470663288824971398),(1331,27717009467),(1332,827016490278240978391219650574),(1333,13577366650333239574576),(1334,68723839295536),(1335,702630265642000443),(1336,118211594215559),(1337,936862535503896711),(1338,562985691509047338),(1339,193521630511183),(1340,127558852591782),(1341,128657693171867),(1342,4612194984016132833342),(1344,128649773473882),(1345,136351858401343),(1346,837728358858350635),(1347,129758144315562),(1348,127006076756103),(1349,113643749973274491781316633),(1350,128658296299584),(1351,136904768684149),(1352,12618036867212637823055),(1353,136903694680169),(1354,136903694032953),(1355,14832787611),(1356,576524530555174974),(1357,1035929630799093894),(1358,8486326530506415587462),(1359,1135044010866049236),(1360,14564352146),(1361,1139513522210095274),(1362,118210788769938),(1363,50583440990270),(1364,139104060383445),(1365,35737819283481),(1366,1121530462131003561),(1367,2064513),(1369,70374918848574),(1370,827014676003959742973000204302),(1371,12214452287),(1372,38689574245281106435366974),(1373,11806479192865823457309),(1374,916185040805901156987932467227),(1375,4722762847470978908182),(1376,32342123337931752686624782),(1377,4722780864069048614938),(1378,12483674158),(1379,4722762843622621134918),(1380,102815746965565),(1382,1585335795895197713),(1384,66526359715902),(1385,576529477686247453),(1386,6973711528656282279982),(1387,31133197558862717653696526),(1388,15200693646216236204092),(1389,118761685926023),(1390,31133197558862717653696538),(1391,9335174029561080512725),(1392,8486475169637500305608),(1393,13577312604387052888111),(1394,8486331036855090659496),(1396,68915671624569631903293579),(1398,1121530463808970968),(1399,1080992019110232231),(1400,626472924366146514227314466984),(1401,1139547061341618381),(1402,102265051127866),(1403,727942899128487870845396770822),(1404,968369587530244159),(1405,12322934004626561294410),(1406,1040450275608510671),(1407,233104854622267),(1408,8855486620552029077654),(1409,9335151511563212128460),(1410,103366643826845),(1411,123617277192009961460531234),(1412,100065222320144),(1413,16617114724944771795730637837180223498),(1414,4612194984015730008106),(1416,123616539322239865447612450),(1417,292768064599359517),(1418,1121523315305160857),(1419,810743601982406702),(1420,63145347830456800377835441619514777626),(1421,8486331036855090684078),(1422,126456051843135),(1423,184175983083602),(1424,563012080190840879),(1425,1540278906819895321),(1426,819754099772031039),(1427,127005270818862),(1428,576510785451679773),(1429,12322888959833657188366),(1430,846779546498138282),(1431,4722848424659589251114),(1432,1540281106246066246),(1433,4722645732437975711782),(1434,576510785250377754),(1435,129205167079563),(1436,106394622792125097779920988),(1437,824254399454986286),(1438,1139544860908806301),(1439,626472924366164552817562976456),(1440,16617195862012337906097615151594356742),(1441,2028466291749552967052931537059858),(1442,203426093613138),(1443,702641815480746077),(1445,1121514518809747640),(1446,13577366650333239771215),(1447,544997681681326127),(1448,1914087023150121030),(1449,950362337122140307),(1450,1585329197415915537),(1451,118207567044691),(1452,136903694680181),(1453,62126769537071),(1454,76473708756678421285077164),(1455,103366642786331),(1456,3615971711098106036250),(1457,1139544862318100653),(1458,576493741612130330),(1459,76471531802160004332847150),(1460,307042983687456028022492430370),(1461,38690090848697359949873208),(1462,38690238436166247341850686),(1463,12618608822715979259926),(1465,118761684885575),(1466,118761685942470),(1467,106394770402106484475428992),(1468,576522880616620094),(1469,1932092624492609558),(1470,9187564044322335940742),(1471,4103505916690493054526937070523963172245274690),(1472,118207567044679),(1473,1630361895557636173),(1474,13318999609771288756258),(1475,109413756493959),(1476,777502515631768516067619913775),(1477,1049465171377447046),(1478,3357703773920434716701),(1479,12322906976431257542726),(1480,103916064104594),(1481,6899902037117254189202),(1482,842273197286178962),(1483,15200693613227263066160),(1484,100953792403915246131601422),(1485,101167351947411),(1486,14429577351),(1487,1121523865060548665),(1488,1053958323832209555),(1489,12765628834750780792858),(1490,203426094538802),(1491,15052993573043099418649),(1492,112443752373287389384835154),(1493,1121515066753458342),(1495,3367551376800435435113348226649338853659590690),(1497,837770147146154130),(1498,69521167655635012883234963),(1499,1121523315238314134),(1500,13651712112013326565426),(1501,13429788193594314154028),(1502,1121521666105204940),(1503,1040450275608289415),(1504,1139544861915447469),(1505,9187518998431128805529),(1506,1441220604597854256),(1507,9298001285247925452954),(1508,1139547609687875765),(1509,60486364449180741304786930597185814571),(1510,297137347494716231541116469282),(1511,193521630543951),(1512,123616834470152191827386402),(1513,1540281106246066198),(1514,13208413748962376736809),(1515,842273746773524627),(1516,968376736504135827),(1517,8782736489774992637549300444160014),(1518,932329795328557102),(1519,1121523865061089449),(1520,75264487744112170787610774),(1521,1121523865061040297),(1522,100617260572735),(1524,25569525822),(1525,21542993982),(1526,1049431081818857606),(1527,3394610784962370650134),(1528,8486470663288824971407),(1529,846779546229489707),(1530,85837127803408787347546131),(1531,4722848400468722704410),(1532,1139547609419407541),(1533,1139513522210095258),(1534,15503638591),(1535,2974031),(1536,932340787290333230),(1537,1121523863249158325),(1538,837770698043064486),(1539,968374534997680271),(1541,100066027626524),(1542,6973711533054328791094),(1543,96718788498665283812450333),(1544,109414501771908560867213354),(1545,67963271972527425215304689419437793314),(1546,117269494144196338226946082),(1547,13429788193594314203180),(1548,11806492703664504217625),(1549,122105197422654854925770786),(1550,102816485294234),(1552,963829149901381707),(1553,4722776358819750961181),(1555,1058449279075868826),(1556,968373985577353270),(1557,842273747377528895),(1558,9731309592),(1560,842273196279382070),(1561,842273197621723275),(1562,846779546028318867),(1563,1630433364417462314),(1564,2170472870744909541782744895635482),(1565,1121523865061097589),(1566,134702389682322),(1567,9150620989088540393536),(1568,15975159617400802197518),(1569,1135011021960085660),(1571,6899906535768877908119),(1572,98416425255046),(1573,1121498024323022992),(1574,27586958531725566733702461551460960173513735553030),(1575,1666395640982986802),(1577,1396148323836420134),(1578,131951059410991),(1579,118207634554904),(1580,69520097640890996886749318),(1583,69520097640890996886749327),(1584,138546586230848),(1585,1035937327380496551),(1586,623978908149531051570102501518),(1589,12322888959833657434129),(1590,96217066496016),(1591,98967590600794),(1592,32342123337931752686698513),(1593,7932942225441947869330),(1594,100061799694365),(1595,128655075131455),(1596,968374534997622918),(1597,842269349062525062),(1598,103366643761291),(1599,9334894774494990540970),(1600,1139547061005811892),(1601,98967590600768),(1603,968374537145409671),(1604,12214550591),(1605,792729753094504583),(1606,96217066496064),(1607,842264949606695046),(1608,102814606057614),(1609,1040433780853498025),(1611,968365739173101703),(1612,138550679928895),(1613,9335106460720444039306),(1614,118211594363033),(1615,102266326302778),(1616,111225640025577860217970735),(1617,38689574240771459292577806),(1621,6789090952341407989849),(1622,69521204589671502350762184),(1623,139104060145757),(1626,136349643120727),(1627,136353804386393),(1628,9298212923638247186507),(1629,837770698043023529),(1630,287234431680322069691403722815),(1631,963883580156223566),(1633,8597218685024632193230),(1634,1053925882802675799),(1636,16443400338),(1639,1044952773643403353),(1640,102815545647238),(1641,100615448510488),(1642,136904567341208),(1643,6936818041062713122950),(1644,117659958689855),(1646,1080977172481056822),(1647,1441187619047702584),(1649,100067303096374),(1651,1612347497450889254),(1652,1914089222441812010),(1654,927827294809628700),(1655,108202698242195238399959087),(1657,828762948495360138),(1658,132504976212014),(1659,69521167655632812249342086),(1661,69520097645399546329940136),(1662,103916131229846),(1663,75264635363083714307678375),(1664,1589820702147141654),(1665,74960116241692341310070841),(1666,837770147146121351),(1669,100615649910926),(1672,13355924648408021327914),(1673,13577312602188029632529),(1674,1117027412192166038),(1676,103366643605651),(1678,1139543211641249949),(1679,1666395640378908759),(1681,465521978879489530049099808910),(1682,8412557571359201657000),(1684,13208413754460539248710),(1690,68915671629080378624761991),(1692,846779546699481258),(1693,101167351849095),(1694,76473708756678421285077169),(1696,69823878640316744065187990),(1698,38688983890914605919617038),(1699,1558295504352665629),(1700,1026919682631098536),(1701,927840490828922958),(1702,8486430115490425069607),(1705,102266795712559),(1707,1035926881885814886),(1709,9150620988537844391975),(1712,93694038682141518159069203),(1713,1035907085978181711),(1714,828762948495401098),(1718,842274297670393994),(1719,14942425704639981224002),(1720,11806461178467314008089),(1722,106394622792082212799569937),(1724,15053106169082238533698),(1725,916151800548483178192161341490),(1728,10067492891),(1730,576493741612089370),(1734,117659489140822),(1736,18777373889420711876228171802628988962),(1740,112443752373287389384572978),(1741,9187577559522083152025),(1742,963866534706176086),(1745,13577380161132188532753),(1746,117658280968208),(1747,960671695881713977011655163933),(1749,13872496542763753201720),(1754,891425031574052344718489354278),(1755,9187577548526832779416),(1756,842268248477089926),(1757,503638508511075218679651362702857299361826),(1758,79170877661263),(1759,95667712679960),(1761,1139547609419391129),(1762,76473450448206100000374941),(1763,8892357563211104788625),(1766,1139543211641364653),(1767,9150404794861318774800),(1768,6490985146439458115534816769703983),(1769,927820692370874383),(1770,783706608773414975),(1771,1116988371072901183),(1772,103371644007161887487352878),(1774,138548129538064),(1775,9298239962829606625341),(1777,14362353750),(1778,1693423836756484184),(1783,6490995067489639504846908025143343),(1785,1103507265045233832),(1791,13208332681419566997542),(1792,9298240005716868702286),(1794,9150512902143969075257),(1797,1080962878159519856),(1799,594245071879327059109264850984),(1801,122407096840672632358789126),(1802,1139540461855793340),(1806,1026919682966642856),(1807,13208350699117684908079),(1808,7626800101776696917023053826572344),(1809,9150639005135377129515),(1810,8855491099955487432747),(1812,76473745668169972097417368),(1813,76473745533047689356681368),(1814,8855473044873370263623),(1815,1117005967486820430),(1816,1116994972370542650),(1817,1117012018358452376),(1822,1135024764043100249),(1824,1035911484024758359),(1825,103366643761309),(1827,69521167673662056447795350),(1828,123314603015261730619539481),(1833,827016490278240978391219429393),(1834,13577366650333239312401),(1837,1080981568514555993),(1839,1053959970750283865),(1840,963872585039945786),(1841,1040432681274458250),(1842,9150512881256066572303),(1843,113809789468811),(1844,9150553451038256578706),(1845,1053939631262097546),(1847,1950091627960090650),(1848,1085497266528452713),(1849,32342566113846465032241174),(1850,1062978718367301770),(1851,837755300987248698),(1853,100949475365900790123339790),(1854,1035913683047768091),(1856,4722929482856751882262),(1857,842273747645841542),(1859,118209849516210),(1864,1117024663345430617),(1865,136347495669789),(1866,136349911810141),(1867,2454461271749148072789298374869026),(1869,968376736571383955),(1873,12322934004626561294350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2511130 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x291c2b883cb1345 0x1d3c12f85d70ede 0xdcc2ca85130b9a 0x17742f586050c12) (w 0x1e4c26f89eb155e 0x167c35b85a10d02 0x138a3a7c9891296 0x138e4a585cb0b92)) (q (w 0x252c4f586790b99 0x1d3c271896b0cf3 0x137c4f58aaf0bf6 0x167c35b85a10d02) (w 0xf2c35845fb9296 0x13d44d089a303c2 0x19e41b9831509a6 0x18141de862b0c52))) (q (q (w 0x1e4c26f89eb0b9a 0x16940f4859f0d6e 0x15ec55486351296 0x18aa1decaaf0bf6) (w 0x172c55784e30e8a 0x9a43b544e39296 0x1bba2e5c6350322 0x26840f085cb0386)) (q (w 0x144c11f863503d2 0x19346e941c38d02 0x1dcc355822b0b97 0x18d412f8dc70bae) (w 0x8fc26f894b0cd2 0x1d1c68889a28cf3 0x1bbc0c882290d4a 0x7a43c986791636)))) (q (q (q (w 0x177411f86350b4a 0x138c28986090bda 0x2abc2fd857b077a 0x1adc2d0868113d6) (w 0x378a33cc94b0b3e 0xfa403c8bbd0d52 0x9845b48a1d07be 0x17542eb83610166)) (q (w 0x1e4c2da84df0c32 0x1a04289823f0f42 0x18d40f481db02c2 0x31fc1f881b30dde) (w 0x18240e1867903ae 0x16942cf86b70bba 0x138c2f6894b0b42 0x27ac2fd857b077a))) (q (q (w 0x172c11641b3955e 0x96c0d987730d56 0x1bbc63f819107e2 0x18d40f486810cd2) (w 0x17b430481c3047e 0x138c2ee8aaf13d6 0x1adc1de85fb0af6 0x252c2d085a50b3e)) (q (w 0x172a0d9c67903ae 0x40c6f141c38cd2 0x103c0c3837d057e 0x1aac37c81c3045a) (w 0x371c2eb87730ede 0x15bc0d98b1b04be 0x17b430485130cf2 0xef411f84e30bba))))) (q (q (q (q (w 0x1adc0f485fb0af6 0x16842cf85a50d02 0x252c4f58aaf0c6a 0x268a0d9c79309be) (w 0x252c2d08681092a 0x12b46f184150f26 0x124426f89eb0896 0x15da1dec1b31296)) (q (w 0xf2c0f0840b17fe 0x26842cf86b70a26 0x56a256c7931296 0x12d431784ad0676) (w 0x1a044d184951bc6 0xef421a83f70b42 0x27ac2488669155e 0x12e420a87931296))) (q (q (w 0xee60d983b909be 0x2aa44a585c70365 0x2abc26f81b30896 0x6ce1dc81c31296) (w 0x252c0d985a503d1 0x38443041b38c6a 0xa1c41c41c38fa6 0x5c05781e68773)) (q (w 0xcbc2bb8abd0402 0xdf439f85390086 0x22cc47e8a690a26 0x1c2452389470df2) (w 0x1c1438984d1144e 0x2be1e5844308fe 0x2b5c56e806d1b01 0xef62d581e883cf)))) (q (q (q (w 0x2c7a1fbc4430905 0x10d622187850a26 0x2d2a24ac11f052d 0xb0c51e44ad8586) (w 0x6442898b4b0a72 0x227c2d0889d15c2 0xdd431a81e90cd2 0x6cc24580d7090e)) (q (w 0x21844f5859f090f 0x193444a848b0206 0x10e44a581b30b4a 0x330c30644b98886) (w 0x121a2e3caed09c7 0x1bbc2d2859f0c9a 0x121e0d9848b0206 0x1ea225cc4b91345))) (q (q (w 0x20f4227897b0206 0x18540f482c308c2 0x18d42d0859f0b4a 0x27ac0d985f50b6a) (w 0x113c4b989a0889f 0x2406385a50b3e 0x11862338a9708a2 0x3145d0844f1341)) (q (w 0x18a42f58451018e 0x2abc4f5859f0b4a 0x1132227c94b08c2 0x172e2f58461995a) (w 0x6cc3348aaf0c52 0x252c22785590abe 0x119c23045fb93d6 0x113c2af85590bf6)))))) (q (q (q (q (q (w 0x27ac4a581b30cd2 0x13441c08e12889f 0x1ddc2998919122e 0x1d342f487830e32) (w 0x144c2b88a510e92 0x119c13e8bc91342 0xdcc1f8868108aa 0x150c2af85610ab2)) (q (w 0x137c4a58aaf0c32 0x1adc1e589eb0bea 0x144c5478a5084fb 0x11564f581b30796) (w 0x9f422a85a10d01 0x165c2ca858f0d6e 0x252c557844f0af6 0x252a13ec9a30972))) (q (q (w 0x39c4516444f8b42 0x17741f8837d0426 0x18bc3148a491bc6 0x144c25c8aaf090e) (w 0x113c340859f0d6e 0xfc64a589eb04fa 0x18a46f185dd0869 0xfc420a8435890e)) (q (w 0x1adc34089a3155e 0x27ac13e844f0b3e 0x10d455743f19296 0x167c35b86811346) (w 0x252c4f5827d089e 0x10545f185cc886b 0x6cc1f88561086a 0x18321f8c94b13d6)))) (q (q (q (w 0x378c2ee82bd0a86 0xfc42698487146a 0x167c35b83cb0a26 0x1a044d184b90366) (w 0x252c4f5827d089e 0xdf42e38de2857b 0x17743a487830a66 0x115452885710a86)) (q (w 0x163c35b83cb0a26 0x113c34082bd0af6 0x2abc4f589a304fa 0x12e44a581b30cd2) (w 0x92e125865c8367 0x26454e80c302a1 0x9f607c8009000a 0x2e5a0d9c1b30f25))) (q (q (w 0x4ec1ca42bd9062 0x10d622184cc87e3 0x7a2227cbeb06a9 0x14682445593ae) (w 0x21f4093875e88c3 0xc5419f83390ff2 0x22e4081848a88cf 0x352a243c4390886)) (q (w 0x184431582e108ce 0x199c2438a990bba 0x144c1a388bb0d1e 0x167c2d288c31096) (w 0x352c2cb892b1182 0x1684449892b17f2 0x1e6a233c5a30366 0x2522243c5d7141e))))) (q (q (q (q (w 0x2dd442583751a9a 0x110c45c88c10b4a 0x177454c85eb1176 0x168444983450366) (w 0x12e62d1846710ca 0x150c29a8d4d19e9 0x1e0c46084b90c1a 0x224c43283450f36)) (q (w 0x6cc2d185a108ce 0x16842d188c10a26 0x12e42cf88c28973 0x20c43ad44b98b46) (w 0x198a2acc5c509bf 0xdec299458f848e 0xe1e221838686f7 0x25da2e3ce051125))) (q (q (w 0x17ee31c82bd1412 0x2a62314c70b0905 0x91c15e46638bba 0x1996332840a8cd3) (w 0x18e232fc65f1451 0x136428446798df2 0x1a9614a8c028d03 0x18e2354c1590fb1)) (q (w 0x20c456c46b1948e 0x2aaa35bc57d0c7a 0x266403e46ef848e 0x26c32a84db0cde) (w 0x56c02287fb1196 0x24b40a882290266 0x1b3c06b80dd01b2 0x1f6432882cb0d6a)))) (q (q (q (w 0x192403688a91046 0x136c559409b848e 0x10a4465864901b3 0x54c3fd81570f6e) (w 0x219c0c8858b0136 0x1c8204dc04b109a 0x26c44a40dd9062 0x1956724850a8137)) (q (w 0x6cc44a82471369 0x26e04d884d10ce 0x19d40a18075013d 0x1a3c5ad8ab31172) (w 0x1fec3db84290b5a 0x1bbc3ec815302ae 0x225442682470c92 0x26c468858b10ce))) (q (q (w 0x50e26c8bce8137 0x19be3fd82cb0d51 0x19d643389f3057a 0x142a354c0c704f1) (w 0x192c33446b58852 0x1d160d988308ddf 0x16ac04d474999b2 0x5c41d58d6e8e9b)) (q (w 0xd4419585c30b82 0x18442ee8b6d0c42 0x23343a688d30afa 0x33640d988a91046) (w 0xb1416489b90586 0x1e243ad889510ce 0x232a195c8d90e92 0x236419584910d02))))))) (q (q (q (q (q (q (w 0xcae3a487210366 0x1edc0ac870f0ff5 0x1886248850912ca 0x1c3c5e785b11171) (w 0x1fec3a487210136 0xccc1048da28e1f 0x5643db825306ae 0xcac30c870f027e)) (q (w 0x1f643a486cf0eb6 0x233416582c9058a 0x12c17988671046 0xcae44a8cd90366) (w 0xccc3cd82810cc1 0xd541ac820304a2 0x233409f88310d9e 0x198630c82f31046))) (q (q (w 0x1334212843f0dc5 0x1c4c26d8b350a16 0xc3c08f88cb1452 0x1e6c4cd82a704be) (w 0x80c192825102e2 0x1c841aa8359062a 0x22a441188cd0d9e 0x225419586610ff6)) (q (w 0x12c43381b319b2 0x198666c81b31062 0x2aec1298da50ff5 0x236441886cf057a) (w 0x336444a832b0cc2 0x13bc3ca432b8366 0x3662330c7fb11b2 0x209458a88d10a26)))) (q (q (q (w 0x186419c83350c42 0x1edc3bc81590cc2 0xa8c1298bd10fb2 0x26e416582cd058a) (w 0x12c18a835506ae 0x16d44338823119a 0x1b3c2b588950656 0x1e6c50787890e42)) (q (w 0x313a387c1b319b2 0x2c541fc88d10bba 0x142a3a4c56b02f2 0xa8c26982bd0b76) (w 0x20942bd87490c5e 0x2cb40eb81ed0ae6 0xcac04d85b510ce 0x283c31c8a47112a))) (q (q (w 0x18840258cd90f36 0x17b41fc46218366 0x367431045ed82fe 0x16d42b585ed0136) (w 0x13a42108a388c43 0xc940b8865d0dc6 0x94412684a1094a 0x26e427f85bd06aa)) (q (w 0x22a441188cd11ae 0x225466c81b310ce 0x195632a8aa68e93 0x1d3621284a70a19) (w 0xc9432e865509d2 0x2aac1aa8251049a 0x1d2431087d90596 0x219c4548823119a))))) (q (q (q (q (w 0x1b3c44a8cd90366 0x1fea310c70f0e42 0x1ad2310c62102aa 0x1edc1298429149e) (w 0x1c8444a81b30c42 0x3952310c70f0eb6 0x1d3409a470f84a6 0x304c128824d0caa)) (q (w 0x5643ec82cb1556 0x19842be870f0f6e 0x208c466862111b2 0xcac2da88671152) (w 0x15ac44a8cd90366 0x1e243ad87210d9e 0x4d666c81b31062 0x26c09a85ab11a5))) (q (q (w 0xcd43a5862a8137 0xcae0de8552826b 0x36322a9c2a31b69 0xb4449f46218136) (w 0xd64196866e85a3 0x337a32ac86706ae 0x1f641658ba7160e 0x13ac27787fb02b2)) (q (w 0x219c4548823119a 0x18b404e86108cc3 0x13b4274409d8bd6 0x13f41aa81590ff6) (w 0x27446b89b9196e 0x90c120866111b2 0x162c4548823119a 0x2354467844b109a)))) (q (q (q (w 0x13b624884d30136 0x13fc46c809d11ad 0x1b3c43384ed0cea 0x233c22588310e42) (w 0x250c2488ab309a6 0x162c20a809b11aa 0x1e6a04ec8950c42 0x13b64698e1f0f06)) (q (w 0x19862bd8c210ae1 0x234c28985a31172 0x18e452385a111a2 0x162c04d88d50b3e) (w 0x19543db466f8c42 0x8fc4da889500ea 0x22e446c866f0b9a 0x234427685430b46))) (q (q (w 0x1b3c433884d0b42 0x26c46a859f1062 0x19f232ac6210b16 0x1d40eb87b7026a) (w 0x8fc2e489b50452 0x23440c885a31172 0x19842e641358b42 0x22e40258655026a)) (q (w 0x150c46985130b46 0x21342d088d109da 0x291c34786ab10ce 0x26c46a859f0c72) (w 0x102a025c6210b16 0x2743db80751842 0x257c37d804b082a 0x167c2d188d31172)))))) (q (q (q (q (q (w 0x21342c5809b11aa 0xc32025c1b30c42 0x173204dc30f106a 0x27a414b409d8896) (w 0x110c1e584d0826b 0x21a4432887109db 0x17265f486248b17 0x188624984970dcd)) (q (w 0x143232ac6790f09 0x23e2330c49b1a02 0x13bc5594437886e 0x2dec4af466f8c7e) (w 0xc742e4467586fa 0x69427c812a8b93 0xcd419c8e0a8cfb 0xaea33ec19d0cfa))) (q (q (w 0x23cc6928e0b052a 0x69427c4295833a 0x97c3488d7a8e93 0x1b641aa82c30576) (w 0xc543cd868f141e 0x139422182248e9b 0x1b446288e306fa 0xe140a889db11aa)) (q (w 0x1d242d589030e9a 0xcdc0d988a1100e 0x242c0d388fd052a 0x8d40a842258cfa) (w 0x8940d2812a852b 0xd22112c1a509f2 0x275411281cb17ae 0x79e1e581e68693)))) (q (q (q (w 0x240c1e5851316c1 0x16ac46288fd023e 0x24c2d885af02a2 0x275412f82770de2) (w 0xe1446a88e30886 0x35ea33ec2250582 0x1d2669e879b141e 0xaf23a6c9d502cd)) (q (w 0xc0c1a4474f847e 0x9c44798d2516ba 0x1e6c5078d7b0e9a 0x16ac2d7867d0366) (w 0x1d24645430384be 0x35ec18181ed0672 0x16bc2d5879b141e 0x9c412f867d044a))) (q (q (w 0x6cc4ea82770de2 0xaf411f8c8a8607 0xb0c45081b30cfa 0xc0c1728e0b03da) (w 0x9dc37882710e9a 0x894160822513aa 0x1bc427c86a2844b 0xac411280f901fe)) (q (w 0x2bc4714303844a 0x40c3f288d5093e 0x16ac462890301e2 0x35c10f85b10b5e) (w 0x892057c2251212 0x33fa1a4c3031aca 0xc2c1ca846f0536 0x89447982b5033a))))) (q (q (q (q (w 0xc27c80af0606 0xa6e1a481f30b5e 0x1854248832f11c5 0xc441098e0b039a) (w 0x97c13889030a26 0xa6c15c85ab047a 0x23446a85af11fa 0x89406b810309f2)) (q (w 0x7cc00180af0606 0x139440240af8692 0x1ac42bb4225920e 0x223416688788537) (w 0x2cdc0fb8b928607 0xd26134893c865f 0x390a33ec2470451 0x16c52a46b18676))) (q (q (w 0x2c1202dc311165a 0x7dc63e47498676 0x1d8e20d87628ebf 0x292a243c513090d) (w 0x1acc45c476b8836 0x1db645d88c31182 0x36da3b7c31516b5 0x126c3d1478588e6)) (q (w 0x1e561238a6a8f27 0x225c3e986611129 0x396c2a185c5048e 0x1e860d9850d199e) (w 0x7e21fbc37d07ed 0x3a0a41ac0a3041e 0x10c42e6483981fe 0x45c52d80390b2a)))) (q (q (q (w 0x238201cc1d5077e 0x313c4024117989e 0x11cc23a85f2877f 0x1e14238814a8863) (w 0x40c19b80670976 0x157c41c813b01e2 0x280c3c685610fda 0xf62238c2710562)) (q (w 0x371c05183d9885e 0x9c40a7815b00be 0xf41b6813b01e2 0x7bc2cf800301e2) (w 0x1e342b087ed1072 0x11c415882711406 0x2154739884e885f 0x2d2239c84d10ae))) (q (q (w 0x19d43db4475868e 0x27bc23f47858f7a 0x9144f9483d8cea 0x10bc032815a90cf) (w 0x157c07884710976 0x15843f688390206 0xac41388a030f1a 0x36fc23a854e885f)) (q (w 0xcdc033843088e3 0x28c1ec805e80cf 0x4ec6e3807f00ca 0x7bc00180f1007a) (w 0x19c34182710fda 0x10bc30885f306da 0x1e342b087ed0b3e 0x4ec1588a0304e2)))))))) (q (q (q (q (q (q (q (w 0xd5c44a403d9072 0x283c367876d107a 0x11d43cd88311362 0x29e42cf81b308e6) (w 0xc4418a85a3090a 0x17e248810301ae 0x1db2032c0750f09 0x1aac11580650b46)) (q (w 0x11d43cd868f141e 0x75c0fb85a108e6 0xe411f825b00be 0x24ac0d9860f0922) (w 0x4ec01e83f10ac2 0x97c50185a50206 0xc15a82b101ae 0x17402d40399072))) (q (q (w 0x10544bf8413062a 0x25444a1895d0a0e 0x20c4367808f02aa 0x1e8201ec1b308ea) (w 0xc4402e8413082a 0x31542878925062a 0x26c44cb875b007a 0x11d43cd895f1062)) (q (w 0x124409d808f0366 0xad415880d704e2 0xc1cf803901e2 0x250a02fc1031072) (w 0x19620a81b308ea 0xf42878c551249 0x16c18a81b308ea 0x9c4032841300ba)))) (q (q (q (w 0x18545c58039011e 0xad42d8847300be 0xc158825f01ae 0x257a01ec1031072) (w 0x1c2c02dc1b308ea 0x35c12f8473007a 0x2db201ec1030b62 0x6cc23a8a7d0a0a)) (q (w 0x10ac62a85c480bf 0xdcc1eb8413082a 0x38f41f88adf0ac6 0x1d6c248808f00be) (w 0x397c0d984751062 0x149c0018b8b0a86 0x2d6424886151cb6 0x20e407882b10922))) (q (q (w 0x17e01e81030072 0xf402f854f0f99 0x16b42d880f10206 0x397c5a68e3c807b) (w 0x11c426f8cbf1cb6 0x11d44a8405f8366 0x1982032c2ef0366 0x213442c884f0836)) (q (w 0x17c032884b0f9a 0x1e340f7854315d2 0x16cc1cd83f10fda 0x3c4081800301ae) (w 0xe401e81b302da 0x9c415882b51072 0x1e34358815a807b 0x84c3f681cd04ae))))) (q (q (q (q (w 0x7cc046823d0256 0xad41588271007a 0x20e409d80f10006 0x149c25d8612807b) (w 0xf41b5852b06e2 0xf607881030562 0x344c29985130f7d 0x1c241528a09128e)) (q (w 0x6cc5b7867506fa 0x22ec73988c280bf 0x110c08b405f80be 0x2dbc45d40658bb2) (w 0x23e385806797a6 0x6cc2388ad50b31 0x213c08bc84d03d2 0x1dbc3af41cd8ebe))) (q (q (w 0x2ee428741cd839a 0x16c3cd870b141e 0x225442388970886 0x7360d981cd016a) (w 0x16c3858e5b17a5 0x734471885911aa 0x35c12f803d0b56 0x3c408180390562)) (q (w 0x91c45240399072 0x3324308403d9216 0x315415e41cd9542 0x280c1738cd4854b) (w 0xdae20f840c866f 0x2d21cdc3ab1799 0x1e043f7439f868a 0x25c422811f0266)))) (q (q (q (w 0x9dc1588bdc87af 0xf5c42743d9861e 0x134238884d07b2 0xf6604b88450226) (w 0x1c8442c8b550f55 0x11c44ce846702ae 0xf5c26684911bae 0x136c133884d0886)) (q (w 0x4cc4278dd50fde 0x211408f813b0272 0x16b4048442f812e 0x27fc0a880ff0072) (w 0xf64217830f04ee 0x212c04b88450c6a 0x45c06b86b887b3 0x27fc0898a06822f))) (q (q (w 0x5aa218c0f102a2 0x25ec74d84650c3e 0x45c57c804d053a 0x211419d80b50862) (w 0xf5a08bc84f012e 0xa74089884d08e2 0x45c182842f109e 0x212c04b884507b2)) (q (w 0xf5e53982be822f 0x144c29a81bd04dd 0x2fd41ad85a910ae 0x2d44ec89f703f6) (w 0x1f34545885b05c2 0xb0c08981c5030e 0x203431a82bb0582 0x217427288511086)))))) (q (q (q (q (q (w 0x176a137c4430fde 0x283c137825f1802 0x1b6434389471252 0x133438d87170e2a) (w 0x139452b884d0886 0x4cc3f7885510ba 0x213c09d8b3b101e 0x2114421811f0272)) (q (w 0x3a02137c5ad012e 0x2174427863508e2 0x210c081884d01ae 0x1440d18bd687b3) (w 0x834006814910b6 0x18dc13b8cfd0626 0x399c0a8809513fe 0x25c422863507b2))) (q (q (w 0x27fa0a4c84310a6 0x399c0a88095088a 0x9bc0a4815301e2 0x2114421884b022e) (w 0x11d408bc39f012e 0x2082106c5b10293 0x9be049823b17ae 0xd6c2668caf12d1)) (q (w 0x2d436c8719042e 0x1dcc3b8823f1a96 0x110c3b68d230396 0x97c1848271060a) (w 0x22ec41081a50582 0x54408f81390266 0x16bc0b382c304de 0xe1445c86350b56)))) (q (q (q (w 0x2adc0a4809710fa 0x21f40a489d5041a 0x17a0b3c097041a 0x231c12b849f0a8a) (w 0x84c12f80391a4a 0x16940958313118a 0x22e445f85ab047a 0x3c43eb80d7070a)) (q (w 0x7cc2d788c10276 0x20844e6809710fa 0x2adc0b380ff01f2 0x311c1068149043e) (w 0x3e4410813b03e6 0x83443e816701fe 0x17e04b8149156e 0xafa0a4c53d15dd))) (q (q (w 0x19ac39e41678072 0x144c0238db500fa 0x23041218245165e 0x6ac33e8229045e) (w 0x440d482c1030e 0x1aac44981d70bea 0x6cc3cd87830d1e 0x1644618db900be)) (q (w 0x6a618681f1061e 0x2f437886691035 0x2f60f481b3153a 0x37bc01e866f0fe9) (w 0x28c20a842b1936 0x1a3c59986d918aa 0x1ea40c380210266 0xb0c05e80ff0582))))) (q (q (q (q (w 0x6a42d185ad15ca 0x1640f8820b041e 0x6cc187830d03ae 0x6040bc805f03d2) (w 0x22543598896807b 0x238a02cc89f113a 0x2f648188fd0d66 0x6cc44f84871139)) (q (w 0x83636a82788353 0x1422107c17f18fd 0x59c15c42138932 0x240c04e87be82cf) (w 0x59a04ec247048a 0x6860d0821785ca 0x3892114cd1902a1 0x45c0f4426f848e))) (q (q (w 0xf665b38ac4822f 0x246a1a7c005069d 0x192c4bf442f8c82 0x11161a689588863) (w 0x1a02232c6490d69 0x31c402f44678c7e 0x1216560805e88e7 0x14216fc2df00bd)) (q (w 0x1427340518c8a 0x12ee3258c0e890f 0x17a26fc6490a81 0x2436542198432) (w 0x14f604b881c89cf 0x67a2a0c3470cf9 0x32f402f419f938a 0x17663bf805e8a9f)))) (q (q (q (w 0x2c4a1a5c34b00bd 0x192435645f3812e 0x187e05a86cc8c27 0x273a31bc63d125d) (w 0x6cc61f436986d2 0x19160b0869e8c7b 0x1722195c51f0655 0x30e402f45c9812e)) (q (w 0x19a631f8ad28cc3 0x3742335c64312a5 0xd840a3467d868e 0xcbe004832e828f) (w 0x6a2340c3471bdd 0x19342de41a9816a 0x1a0e1008bca8b7b 0x2722c7c64b0b1d))) (q (q (w 0x18142e5409d847e 0x111e04b84468b97 0x14a325c34717b5 0x6cc1ab40538c8e) (w 0x1462fa805086af 0x187a321c64316d5 0xd34353461f8366 0x172632085c88c8f)) (q (w 0x3882320c2e115e1 0x4e4639469f929e 0x19263248b788d4f 0x2f82356c0fd1769) (w 0xd1c2c746b581ee 0x276477809c8b1f 0x173a13fc64d04fd 0x16c40f445cf81de))))))) (q (q (q (q (q (q (w 0x1ae628f85348c9b 0x522332c6651731 0x1d43e04149876a 0x1b2e0bd846e876b) (w 0x106c39089df0cc9 0x19e473d46cd979e 0x289c03289ee8e7b 0x13643ed40658cbe)) (q (w 0x1434285849b1c7a 0xb6c446477388ee 0x32e4473477f8fa2 0xc0e181885e8f43) (w 0x21cc45082cd1211 0x1f4c3b188a08fa3 0x1d8e449889d1146 0x2ce240ec6491211))) (q (q (w 0xb3421740dd81ba 0x231c71786d29073 0x20f646088c50fae 0x21166888bff081d) (w 0x1f4a425c4d91191 0xcb444748cf8952 0x22ea48bc9f10fe6 0xdf423e484b9096)) (q (w 0x103439b89fa9233 0x246e71688c48e6f 0x11fc43780e10fc1 0x106c44949219232) (w 0x5543d7492f9142 0x252e20d888a927b 0xf4a1e0c3c10239 0xf4e48983e306be)))) (q (q (q (w 0x253e53b89bf1231 0x35e24a9ca5d1249 0x2566284850d0832 0xbec02481fd0c89) (w 0xb0c74341fd85fa 0x3461d480d08c8b 0x25ae31c86f9081d 0x34a24bbc3cb0815)) (q (w 0xc6c449497f86fa 0x78446149898ff2 0x6cc2598134931f 0x12ce0c38a78826b) (w 0x264e3ed82cb112d 0x2352229c0c108a5 0x91c2e140bd817a 0x7d45af865e9343))) (q (q (w 0x7c29949a38886 0x3d617380f4803f 0x81240ec81d118d 0x25444a18ced09b6) (w 0x30540748656840b 0x191a074c2c50592 0x35820efc1df00ee 0xfa42b849b781c6)) (q (w 0x6dc29a43e187c2 0x25542e241b7837e 0x1e621d7c3ad075e 0x144c443463f8c7e) (w 0x1c1c43847999112 0x255624c89428e0f 0x29924dcc1e10889 0xc4c063848f0822))))) (q (q (q (q (w 0x1e3a208c151173a 0x2e74208881b1cce 0x245ca441182a2 0x2f3c2d088a0937f) (w 0x55441885070e42 0x2d40d988930132 0x26fc4e6c5ad02a2 0x10460a88b9d0822)) (q (w 0x323418985af19ed 0x5445ce841113b6 0x191c4e6889c8823 0x75c02a823903d2) (w 0x6cc4308b9d0822 0x10460a8806d016a 0x2f6411a89cd1535 0x2e7402a81691d36))) (q (q (w 0x3512208c1510822 0x248c550848f06ea 0x6cc44b83cb09b2 0x2292491c89f016a) (w 0x1e3c49181a3072a 0x3b440d89cb1cce 0x1b4081889b004e 0x107c65140ed92f6)) (q (w 0x2e743c785a11142 0x1b408181b3112e 0x272c1ff80b5113e 0x3b45eb8c070f62) (w 0x1e3a076c10312f6 0x272c1ff8b9d0b4e 0xe56081897b17ae 0x1e3c543821b1a81)))) (q (q (q (w 0x272c40d83ff00ae 0xc4c1888277055e 0x9c081889b0822 0x3b21cac97b072a) (w 0x3b608183950822 0x2d40d98a1712d5 0x310c10d8578872b 0x227c1e583948437)) (q (w 0xe0436e4395912e 0x112421f8d110092 0x2e8c20783e10746 0xf2c4bb8ab90a26) (w 0x1c6431c8a470df2 0x151470f441192be 0x74e0e98bec8dbb 0x16244dc41d1285))) (q (q (w 0x2542491c2c104be 0xffc02f81550a0e 0x198c306496b8366 0x228c4b5849108f2) (w 0x339c4a485430a8a 0x144c4508895030e 0x17c31c8947113e 0x1752331c1b307fe)) (q (w 0x144c30685dd13d2 0x25ae248889d113e 0x197438887790bd1 0x320c20981fb0786) (w 0x117c49b8aad085a 0x2a642ed85dd0506 0x14cc0c5837508f2 0x2eac4b5854319ce)))))) (q (q (q (q (q (w 0x21c40c88990bea 0x144c2d188a1135a 0x251c2d6889d113e 0x28a45138639148e) (w 0x6cc1ff805f0b52 0x1264451442d8922 0x35c287442d885a 0x16b42d4892288bf)) (q (w 0x289c331842d08be 0x22744af8a290e16 0x17c2d485ad0b46 0x225440d81b307fe) (w 0x47c12f8bf6885b 0x117e07f880b0582 0x11e64508c5514d5 0x784599818708bd))) (q (q (w 0x17c2d189ad18aa 0x227c43c81b307fe 0x3fc405445f9036 0x117e2d4845e8bd3) (w 0x47c099850703e9 0x225c0d9805f0bd2 0x117c40d83ff112a 0x9c4178442d885a)) (q (w 0xb0415f8033039e 0x39ac41a40318062 0xcc5648b5a8067 0xcb440141cf83d2) (w 0xb41eb445f9202 0x16c452e402d8826 0x168c1ff805f057a 0xc002842d0366)))) (q (q (q (w 0xeec1c646638586 0x159a1c6c00306ce 0x34ec1c685650342 0x347c466438d8b52) (w 0xeee291851d11b6 0xa0c2b2c0ab0001 0x16b42d1838c8acf 0x219c46c438d8cc6)) (q (w 0x1ff2331c7b70ff6 0x20d615088e713e6 0x10b40d9805f0549 0xb0c1ff8003000a) (w 0xa961ff805f0c9a 0x18aa032c0651451 0x11243318a1d186e 0x176c2f481330bba))) (q (q (w 0x6dc18a82850bae 0x234c2c38b5b0a26 0x1edc46888a91196 0xc002842d0022) (w 0x18e4523894703d2 0x28a451380bd0776 0x16b40d9805f0b62 0x10dc016444987fe)) (q (w 0x2d6c18a862d14f6 0x10de04a85e90266 0x96016802507ad 0x19ac30e860f1219) (w 0xf0c01284150b86 0x47c5ad883508be 0x177421b85e90266 0xa941c6844900ca))))) (q (q (q (q (w 0x142168a5d03d2 0x1d6c4af87190006 0x28a451380bd1062 0x16b40d9805f0b62) (w 0xac15c402587fe 0xa94012825f0576 0xaf2012c5a30b52 0x118c74b402b94ba)) (q (w 0x180445988370406 0x180c3698d71057a 0x1df434786d905b6 0x250c4a883e71062) (w 0x136c0aa8808805b 0x14216802d11ca 0x6cc4a880250006 0xfaa016c3ff00be))) (q (q (w 0x32842de84250dc6 0x1f543f284d516b6 0xb43ed87e70f92 0x10b44a1895107ce) (w 0x20c43ad8003000a 0x17c5148a270776 0xb665b81b307fe 0x23f43f082db0b79)) (q (w 0x17c65b802d11fe 0xc002842d07fe 0x168c1ff805f03d2 0xc2016c02502ae) (w 0xb40d5839701fe 0xb62d88025010e 0x73c1ee825d07e5 0x17ac05e842b0826)))) (q (q (q (w 0x1a441fa8a270672 0x17c2d485a31452 0x1421681b307fe 0x2e1c01280870006) (w 0x97c0b38d350042 0x8601681a115ca 0x97c4ad85a90179 0x28a4513868f0db2)) (q (w 0x7a40d983ff00be 0x10b42d183ff00be 0x841618003000a 0x113c18a803c804b) (w 0xb0c1708007004a 0x1421681b30042 0xffc02f81a10006 0xb2010c5ad005a))) (q (q (w 0x862d88021066e 0x91c445815512c1 0x6cc015844f057a 0x17bc1fa402583d2) (w 0x8404a80ff08c2 0xb41618024805b 0x16c40018005085a 0x9601083ff00be)) (q (w 0x295a016c0051321 0x168c0128031820a 0x8fc10e40258b5a 0x184a01ec35906aa) (w 0x318c2464087848e 0x2acc2dd85c8817b 0x17ec56841cf94da 0x1c0210ec24708ea))))))))) (q (q (q (q (q (q (q (q (w 0x1bb2152c0f901fe 0x2c8440d4337896a 0x21621aac9a70de2 0x169c2d088570c6e) (w 0x27dc02f884d0886 0x16bc3f784e5016a 0x17621c6c4750c32 0x2c9c23a87ef09ca)) (q (w 0x27f40368c070f56 0x40c74d82bf0356 0x16bc49a838d009a 0x4b21c6cbfd08ea) (w 0x2b0c06d80df079a 0x4b62218599133e 0x11c44cf439788e2 0x11d442684430c6a))) (q (q (w 0x1eaa1e6c05f0796 0x25ec0aa806d0432 0x169c42b83cb079a 0x4cc0a9847500be) (w 0xe5a10cc5af126a 0x4fc02f8635012e 0x54c3e6880d1092 0xe321cbc475109a)) (q (w 0x86626c8bfd0432 0x1ebc26c8073193d 0x4fc02f863502aa 0xe3604b887b102a) (w 0x142a1e6c0ff02a1 0x18d426c841d05c6 0xe404842e380be 0xc0f989d30626)))) (q (q (q (w 0x27921ebc1330c6a 0xdf422183cb09b2 0x126c09643dd8e56 0x1e8c3d387b3025b) (w 0x17c31a809705c6 0x1b346c642e389b2 0xe1409f84d905c6 0x544036815502a6)) (q (w 0x8641c681330b56 0x16ac1ee42e380be 0x35c07c80ff0dd6 0xe341eb805f05c6) (w 0x136409642e38432 0x1cc2d58c7687af 0x218c0aa8b0909b2 0x17c31a80971022))) (q (q (w 0x1ce09f80b5068a 0x17c31a809707ad 0x86441788af11a2 0xe1417181530fc2) (w 0x86409f838d00e6 0xb7c36489e480e7 0x18dc2d280ae85bf 0x17c05a832d09ca)) (q (w 0x1e0c4a081b885c7 0x1bd437b87410e8e 0x127424f840f0dc6 0x144c0a881e700da) (w 0x110c16f84dd09c2 0x6e602f83cb06fa 0xe3616081a519a1 0xb8a1ebc37d17dd))))) (q (q (q (q (w 0x1bac2d5872b0886 0x3192171c0ff01f2 0x4ec0958313056a 0xf7607f808d03e6) (w 0x18641ee82e30549 0x1c6426542a580e6 0x1acc22183cb0ee2 0x9dc374898d0e56)) (q (w 0xa5415b42e384be 0xb8c1898bc7142a 0xa561c2805f0b56 0xa542d582e30719) (w 0xe14039821900be 0xa5627282a50c32 0x234c3688443116d 0x2bc161893906b6))) (q (q (w 0x8f411f85a5057e 0x18d408f838d0612 0x13941c2805f07fe 0x16ac0d280b5065a) (w 0x186415282950126 0xa9414a809302a2 0x186417782de852b 0x17c1e5844306fa)) (q (w 0xe143fd85ab100a 0x179c2b242b79006 0x120c2ea85db008a 0x26c4507840f1a22) (w 0x1c5c38a86f9148e 0x110c1e5851309a2 0x4dc00885ab100a 0x1fec1be82b7023e)))) (q (q (q (w 0xa5440187eb0fee 0x25c1c282a513aa 0x86405a834500be 0x24e4671429580e6) (w 0x139402f85ab10e2 0x47c0398c0b065a 0xa9614a80b5068a 0x1b404484851611)) (q (w 0xa942d5887102a2 0xa5460580b5068a 0x6c466b42a580e6 0x53400181f30626) (w 0x30a4025414f829e 0x16ac43883cb07ae 0x139415280d7029e 0x17c14a886f1816))) (q (q (w 0x86405a83450c32 0x265c5e7414f80e6 0x16944458a610f22 0x245c04b8e7700be) (w 0x2d40398619029e 0x1ce0a78097193e 0x26c40a2810b0905 0x133438d87150d0e)) (q (w 0x2132085c44313ce 0xffc21c84431c8e 0x1b4206414580be 0x48c1e2815106f2) (w 0x51426684cb023e 0x270452186230bca 0x1c8439189df133a 0x55c3d5841d0a16)))))) (q (q (q (q (q (w 0x17c31a811301e2 0x214410c885508aa 0x186405a89f7101a 0x1cc23a87ef09ca) (w 0x28bc3af88568247 0x1e3c0bc884d0682 0x9c40c381af101e 0xafc2438d3b04be)) (q (w 0xffc0a881450576 0x11d442a845500be 0x15ec2bc4145926a 0x215c4e081f70c4a) (w 0x120c1e183cb0e0a 0x21341be844305be 0x18d406b8af91676 0x24d442a845500be))) (q (q (w 0x139430c80b513ee 0x145c03984750fde 0x86c3af414f8432 0x1a4c1b541b180aa) (w 0x1eac2cf885914ba 0x215c0d8880f0106 0x110c16f81b90786 0xb0c026884d06fa)) (q (w 0x5440a2806d0f52 0x18d428b814f090e 0x86442a845500be 0x27dc4248851126a) (w 0x48c3e684e50c32 0x1cc23a87ef016a 0x17c1be810a828b 0x213402682668217)))) (q (q (q (w 0x4e409d880f0216 0x48c3e68145023e 0x18643f789f709ca 0x11d442a8455016a) (w 0x42e03989350432 0xd3c3c78b9d12f5 0x17c1ff884d0206 0x48e49a847508aa)) (q (w 0x48c23b84d9072d 0x1cc49a810b0266 0x354c56240738432 0x5160e986168217) (w 0x53e16d849f0695 0x2d8a0d8c3750965 0x6e62cb85cd0c0e 0x250c26a84190dcd))) (q (q (w 0x265c2ae8ba712a2 0xb5c15e41d392be 0x1a1406842198486 0x257c334866f089e) (w 0xfa44ab421b89de 0xa9620d866e852b 0x85a15bc2e70575 0x1d2c6928b5d033a)) (q (w 0x113a10bc3f9061a 0x2f4458386b70512 0x6cc2fb844e8513 0x3b62a680ec85af) (w 0x25ba16fc5af108d 0x11042ed42e398aa 0x1d4c32786df04ca 0x16e42c68b690ea2))))) (q (q (q (q (w 0x11c00c8207037a 0x339c1178b33074e 0x18e44a3868f0d56 0xa6c1f28a29144e) (w 0x19e45c742658a26 0xd163bb8ba88683 0x25021a5c13b1865 0x3a462943978a26)) (q (w 0x135426b89c287af 0x314c11082fa87bb 0x1bf420643eb84d2 0x10de0eb8b2c87e7) (w 0x11063f280e110e5 0x110c3ed849f11c9 0xea224c4810906 0x122408e83b30046))) (q (q (w 0x12165f881508767 0x31ba244c52b1be5 0x239224ecd4b1a22 0x24c1e644b397a6) (w 0xc440028b91079b 0x1acc4f188d689bb 0x137438f80c71892 0x97c3cd8a0f11fe)) (q (w 0x16ac48288e50366 0x1c7c13b8875073e 0x1ce435944dd89ba 0x3c41be88e50892) (w 0x115c4ea88d701ae 0x23fc2d888c71866 0x13742d5890504be 0x2ae430d8a988893)))) (q (q (q (w 0x1cc31c8a470ae2 0xc4a26ec1b30796 0x1cc44744498892 0x145e0d9894489c3) (w 0x1562295c1b312bd 0x177c54c45598366 0x102a2b2c1b30886 0xb140fe45799686)) (q (w 0x35320ddc1bb04d2 0x23120fec9a500ea 0x28c44a843b5876a 0xb460d984a905a2) (w 0xd6a1acc1b306b1 0x6cc1a9435b8366 0x14360d9850c86a7 0x1802284c1b30a11))) (q (q (w 0x6cc301458d8366 0x16ee0d985fe8b33 0x16fa2e1c1b30b85 0x6cc2e045bf8366) (w 0x142e0d9850a8b83 0x26522e2c1b30b89 0x6cc55f45c98366 0x17960d989508bb3)) (q (w 0x26ca2f3c1b3158d 0x6cc49f45e98366 0x17ee0d9868e8bdf 0x28a22ffc1b30f35) (w 0x6cc31c46018366 0x184e0d98ab88c07 0xe2230bc1b31481 0x6cc53343898366))))))) (q (q (q (q (q (q (w 0x188e0d98c188c37 0x2522312c1b31285 0x6cc54c46358366 0x18e60d98ab28c6f) (w 0x2c62331c1b31b09 0x6cc52946698366 0x1a1e0d989248cf3 0x2cba347c1b31651)) (q (w 0x6cc59946918366 0x1b260d98de48d27 0x26d2366c1b31419 0x6cc59a46d18366) (w 0x93e0d9824e8da7 0x13ea36fc1b31ae9 0x6cc28144fb8366 0x1bb60d989aa8a07))) (q (q (w 0x308a37ac1b316c9 0x6cc5bb46f78366 0x1c6e0d98a128dfb 0x3a2c3c1b30b0d) (w 0x6cc223400f8366 0x2460d98090888f 0x258a323c1b30c8d 0x6cc4f647238366)) (q (w 0x15760d9855c8e73 0xaf20fac1b303e9 0x6cc32542bd8366 0xd260d983488c97) (w 0x19f229ec1b30a79 0x6cc33a467d8366 0xa6e0d9829a8ceb 0x84a32ac1b30ca9)))) (q (q (q (w 0x6cc3c242138366 0x1d460d987728e97 0x1cf232fc1b30cbd 0x6cc340473d8366) (w 0x8160d982048d03 0x254a06ec1b301b9 0x6cc22747718366 0x1dce0d98bf6889f)) (q (w 0xeba3c2c1b312b1 0x6cc4d143af8366 0x77e0d981de8f23 0x8623a7c1b30e9d) (w 0x6cc01542198366 0x10460d984108057 0x8720e7c1b3039d 0x6cc032421d8366))) (q (q (w 0x4b60d9812c80cb 0x26820e9c1b303a5 0x6cc01e479b8366 0x1e9e0d9889a807b) (w 0x261210dc1b30435 0x6cc06c47a98366 0xa260d9828881b3 0x9923d9c1b312a9)) (q (w 0x6cc1a042658366 0xd0648883da8367 0x11121edcdcf0f61 0x1d040b885550402) (w 0x17141f683ad0dc6 0x20ec50489a90f36 0x80612388f5116a 0x18521f6c9611115))))) (q (q (q (q (w 0x55c01d453b8a76 0x2e4002811d038e 0x1ad201dc2af017e 0xf0205fc2e71786) (w 0x185413d803b0172 0x326201dc2e717f2 0x29c20e3cc8900e6 0xc01785511542)) (q (w 0x271410b43c1800a 0x2e3c12987b8842f 0x27e44b48ddf0aa3 0x1c6414b82bd089e) (w 0x7322aac52b0df6 0x13431c4741800a 0x25b44e482ef0e82 0x11423a0c5b10b4a))) (q (q (w 0x140ad84b515be 0x1d042d785a51392 0x2b6c25a815a88a3 0xaf2228c9c908a2) (w 0x474161869f0aa2 0x2574248848d0046 0x25b42ee80b7040a 0x14ac37d87450efa)) (q (w 0x16942a38b028aa3 0x36ac46345478b56 0xdd42a888c11c0a 0x8144ae8491091a) (w 0x10e414b85470bba 0x16c42d2811f000a 0x14ac38c87450efa 0xbbc26985ab0b5e)))) (q (q (q (w 0x2b6c2488624852f 0x16c42d2896d052e 0x16c42d2896d0c72 0x2c242398c88852f) (w 0x47c14b8c771816 0xdd42aa42978b56 0x332421c848d0a8e 0x3274161811b152e)) (q (w 0x56c14b82bf070a 0x2724002896d08a2 0x16c42d28101023e 0xa5e1e0859b0b56) (w 0x321c14683090d8d 0xfe40e3428d857e 0x8fc12a8489057a 0xc14184823d010a))) (q (q (w 0x71c19a8b2488a3 0x21411f8255057a 0x1302239c23d061a 0x71c1fc8c9b1992) (w 0xc64d8e688a8f 0xbbc06e4551800a 0x1400185470aa2 0x114423981ed060e)) (q (w 0x272414683b90ec6 0x16ac2d885af0b4a 0xa5c0ab83c10b36 0x122a146c0930202) (w 0x2b6a228c6050b96 0x114466481d50c12 0x1ce2228c00507f2 0x124449d848b0872)))))) (q (q (q (q (q (w 0xbbc0e385e50c72 0x11420e3c5b10b4a 0x1c24780350722 0x71c1fc85ed1992) (w 0x1411981ed060e 0x16bc2d585a5023e 0x1a9400341c78b62 0xc3404282551602)) (q (w 0x166c4e481c7047a 0xbb41e085af0b4a 0xa5c0ab828d0126 0x24cc30741c78202) (w 0x9545808489000e 0x71c184823d010a 0x16bc2d2859b05da 0x40414b81570782))) (q (q (w 0x320a042c28d0126 0x8f411f8255057a 0x68416182e10612 0x21415f8385190e) (w 0x166c1e08297051a 0x225a042c0930202 0x2e8a084c89d0212 0x13f417c41c78a0e)) (q (w 0x21a403988768467 0xa5e26c8638851b 0x1cc27287870a55 0xf06165844e85db) (w 0x40c62b8c31164a 0x5cc2d8854d0f1e 0x4ec0bb8175062a 0xc342d780850272)))) (q (q (q (w 0x21409c8c7b02d6 0x5a45ca41738276 0x5d6042829f02e6 0x5de11c8b5313c5) (w 0x2140ba80fb02a2 0x31e4409417582e6 0x544042817688a3 0x5d4228817301f6)) (q (w 0x1b641ad4085810a 0x115c61941758ece 0xbfa042c08502e6 0x49c27283230cd2) (w 0x95c12a800a82e7 0x95e198879c82ef 0xaf2191c4150a15 0x144c6744287850e))) (q (q (w 0x1cc42743318c06 0x220222bc85d03d2 0x200a239c09709c2 0x221a244c8050c6a) (w 0x3a270c8890c6a 0xa2c32f40bf817e 0x17ec33382630956 0x13962a28ce68957)) (q (w 0xe6e2e1839b0b81 0x19022a3c1570f71 0x387c42f455182f6 0x2d422aac889110e) (w 0xdf420487090b6e 0x102639f83cb1232 0x6a22cdc4251b21 0x21822dbc86104d2))))) (q (q (q (q (w 0x2bd42f246419c3e 0x1a7e3ba8d988cd3 0x190644e8641113d 0x21f2352c41b0bcd) (w 0x1dca363c88b0c92 0x265c119473f84d2 0x1eb2119c52b0e32 0x2144eb47418f4e)) (q (w 0x21bc38384088ec7 0x16ac43985af10e2 0x110c02f84910b4a 0x1d8c02589d710d2) (w 0x1792204c09710be 0x10243f8849118ea 0x1e1e1b38e328ecf 0x21923cdc64910e5))) (q (q (w 0x26c42ff479d8b5a 0xd5a3fbcbd30f9b 0x10942cd86e70686 0xc6458882bc8687) (w 0x178c16b85f70dce 0x10042bb42d78bc2 0x150c0f485330d76 0x21bc2d288710e0e)) (q (w 0x21cc2d0859f0b9a 0x291c2ff87830c92 0x124431284150c06 0x614180008bc3) (w 0x18543d882c30079 0x173412c8e1d042a 0x5fc31c8415083a 0x1b642af818102f2)))) (q (q (q (w 0x10cc51f403d8bf6 0x5fc19c8c80842b 0x8562af82148507 0x13cc25c85970079) (w 0x3474269839f0302 0xf424885e4807b 0xf61cf8d1d09a6 0x1462219c4430cbd)) (q (w 0x3a5201ec03d067e 0x166219fc6390f66 0x1bd225cc9290a86 0x154c6cc48098636) (w 0x1a2c32e87750e86 0x10422a9c2c50592 0x21f422a8d110446 0x18bc26985a30b4a))) (q (q (w 0x154c15e844f062a 0x21ec40a88891102 0xa7c30c85b51106 0x283c3c1859703f6) (w 0xe7c3018a470bfe 0x203612184588e87 0x11540c886b90322 0xa7c2da82bd0b4a)) (q (w 0xe7c2ff878303f6 0x154c15186b8901f 0x175c0b18261101e 0x1d0c19c862b0bba) (w 0x165c0fd86190b6a 0xe7c2ff8a0f0f06 0x1ae62d188c282c7 0x172e30285cb1985)))))))) (q (q (q (q (q (q (w 0x12c349809d0abe 0xffc107879103ae 0x17ac22a81910d72 0x18ac2d284d30bba) (w 0x1e6447083390c5e 0x165c14f81630a26 0x2762cf85f5073e 0x8dc44f84371a21)) (q (w 0x21e444f83390a26 0xa7c2cf809d112e 0xe7c3018a4702fe 0xc542278878813b) (w 0x165c28c82830606 0x17342e5804a82c7 0x168c10a844b0f22 0x6043a785870f7a))) (q (q (w 0x177431784d311be 0xce42cb862b0bd6 0x27bc19b804a842b 0x8de46f86130872) (w 0x1f8411b85a31181 0x134c22a82150596 0x227419c862f0b4a 0x167c04e888711f6)) (q (w 0xe7c2cb829f02c6 0x200c404889c813b 0x2a042a941639cfa 0x49c0b088db0b3e) (w 0x14f44ee82fb059a 0x7ec30c85b50636 0x17ec33386d904d2 0xe7c2ff8a0f0f06)))) (q (q (q (w 0x85601e809d02c6 0x167c31585dd0b6d 0x225c09386f5062a 0x2742cb829f042a) (w 0x8de2898804842b 0x18ac2ee859f077d 0x8dc2a942838b2e 0xc54227859f059a)) (q (w 0x1fac3fa87ff0506 0x1e0c5078163042a 0x16d404e82690bfe 0xe7c01e81fb0c32) (w 0x374c1ca403d8b42 0x90c1a9409d9126 0xc3450e83150592 0x75c12f826104d6))) (q (q (w 0xaa400d82a682c7 0x2f4c4b287b88037 0x227210ac70b132e 0xd041b5853114f2) (w 0x156435586fb0a86 0x315405a85fb0a56 0x1ec420f88470b6a 0x3234013802900da)) (q (w 0x92211bc9cb0106 0x170c205857b0ade 0x1aac3ad86fb0456 0x2d42fd87450a56) (w 0x107c42385b518aa 0x15c02a807f0f62 0x272c64682371036 0x10f4278423780da))))) (q (q (q (q (w 0x21ac43789211522 0x106443985a110c6 0x1d9c09f84910836 0x2ef402584b707ce) (w 0x1d943ce824990da 0x179431285ff1362 0x16a443242838922 0x17fc4d887650492)) (q (w 0xcde24885e50c4a 0xd4e21e84630c6d 0x13c437184430689 0x109419b870706a6) (w 0x1d9c09f886310d6 0x124431285e507ce 0x12c2fa85ff141e 0xa0c3b2886d177a))) (q (q (w 0xcde1d5837a8507 0x219414185a310e5 0x18942f287650492 0x9262ff89b10922) (w 0x1e7420d85a110e5 0x12f2141c4910c4a 0x25c42f81530ec6 0x167465743458ece)) (q (w 0x1ac40968c270b4a 0x12c3e789d70266 0xcec1a28bbd096e 0x25c02f828d10be) (w 0x4fc43688631022 0x2912096c8690ece 0x30343a4862d0daa 0xc021a2c4d30ece)))) (q (q (q (w 0x39c0ee826d0252 0xf74371867b02e2 0x167c00e83a310e2 0x12c43987f71662) (w 0xb6416a84af0686 0x204443583b905b6 0x1354312886d10c6 0x1b142ff89b109ae)) (q (w 0x21d43a286cf0c02 0x1d6443b834510be 0x124409685e50492 0xb5a073c86110d2) (w 0x39c38d85ef0756 0x218c408886b10c2 0x217c43a84d70c4a 0x9243ac8877068a))) (q (q (w 0x21a4248812d0bca 0x6fc142833281cf 0x256c21880870412 0x1cb436c841b15c6) (w 0x21e53b87271412 0x39c3c381590ecd 0x10a457988728253 0x124431281290f5a)) (q (w 0x4a6073876709ea 0x135450784c30f15 0x17942ff829b084e 0x218c43587070c4a) (w 0x278455a412d90e2 0x219420e80750a1a 0x210c35d812d0b5a 0x167c439412d8216)))))) (q (q (q (w 0xd5c36b899712ca 0x18bc18a8861048a 0xf7c09684f50b22 0x17d408588771086) (w 0x12fc12d85e0825b 0x34742ca862f067a 0x1d9c27a841b10e6 0x1c1c14d415981ce)) (q (w 0xf5443886bb0506 0x42c42180e70786 0x21c435d83308493 0xff4437857b0b22) (w 0x56443282490b5a 0x4b43d68069082a 0x42c43481290922 0x210c43b876709ea))) (q (q (w 0x1244085862501ce 0x21ac043886080d3 0x15c2043c2f31022 0x18043a386370986) (w 0x15ec2ee88690bca 0x21942d6870710e2 0x37144398b3d010e 0x210c436836706da)) (q (w 0x18bc2c88491027e 0x1d9c27a80690676 0x21c02f80e710ee 0x21cc421813f0922) (w 0x1a41b6833b1b8a 0x39c1b3876710ee 0xa343b2806990da 0x34c0690c32)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2373205349243847972272472651284486),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1117024664419754118),(13,6288274916705013683695291581448232),(15,59485062437019639940397353020015870024),(16,963884132261617799),(18,136903090692231),(21,8855220860884947025976),(22,837770147750133895),(24,118211393020039),(25,579418808948415062281202778248),(28,1121499123834839191),(29,5132066189152294008878099034480790),(30,139104395567159),(37,14362787926),(38,14429921343),(40,126456119214201),(41,76472675203001665288912952),(44,13651644583316071907378),(45,3506223),(47,639039),(49,1116995522328051832),(50,8634112118187878760498),(51,12618608887587232473110),(52,119309226852406),(57,8389353535),(61,806229005225246854),(66,14429937839),(71,15828342356412694454294),(72,1117019163707261062),(75,516155),(77,8633923006042299809964),(78,70730646913613292733202479),(83,13355924651156800397354),(87,1080966727188471920),(90,524351),(91,134700644655253),(94,69521204589650608743833750),(95,8855473101504662151302),(104,3166841946426044148030950735741819418986127386),(105,76471457997153916479946886),(106,62266099870727869073277062),(108,50033148280861),(110,9150666037730405482558),(116,528168413846539287180160827843960281284642),(118,968376736503873600),(122,1121523313090437255),(131,963870386017198219),(132,13356478650536889417770),(134,14362820694),(137,12416393279),(139,11677581358),(145,1035923582142300223),(149,6936818045462168944774),(154,8634004015852359761946),(155,102814740168732),(158,102265051635847),(161,1585335795895197775),(162,75264635254997320633229446),(163,247614305056154502556540813318),(164,131957033328807),(167,299615645461887267889878343702),(174,80273610948643),(177,3568373780755809412627733012843836130921373702),(179,1121499123901980838),(180,94018043199622),(181,98416089710726),(182,1917155),(184,14905419600110310195234),(185,940939013525403961419945697309),(186,1661864000654606384),(187,8412526042863006523531),(194,194620672491619),(203,10846928735012546469894),(204,103916131229862),(205,10847144912192706764806),(207,1139540462124204220),(208,1121499123834757255),(212,1053968764427042866),(214,616564265785070719723181252782),(215,1035923583082487942),(216,127558851551271),(217,3948013103325702045758),(219,1612345298024603689),(220,626472924402940925382088851629),(221,52174349017583590204059190791487496238),(225,819738700904136727),(227,104577839262751614202019866),(229,833262149740863630),(230,136903359135890),(231,4612194975767178231867),(233,123314123359377918960058393),(239,3800385095994014294027),(242,13355924648406880313355),(243,45338666302701163200045135),(244,11677450286),(245,10994736881380184383498),(250,414381199336128538),(252,1053937981860438154),(254,69520835506133846053937167),(256,38823902697361039916030325054208784787661100802088),(258,927827294809686078),(262,1139531664219070610),(263,1139513522277163178),(265,193522167414871),(266,15827954995717449900054),(267,5132043911671826865291875044393130),(268,292768063793995801),(269,20771215838527408199069822110725808154),(270,544997682688041007),(274,9298212941231439978587),(275,1139544860908814445),(276,846779544618819726),(281,2454419177858360711728941091733510),(283,80273946320960),(293,1012665177679242374300435759121),(295,1441187618577784849),(299,37782326473739374294351901),(302,8154397743114857177230),(306,1382794583201389943367179211998806058018848802),(307,7932942225992777425031),(311,72544183090809514660061227),(316,100067639189650),(317,102266662445202),(318,8486430116046624153744),(319,279804675381591002585202180125),(323,9150404799259365326896),(324,67959316865511071794822345626707361826),(327,138544371204158),(330,2515288693821595278891962281033762),(331,68725584298046),(332,13356496678136182210602),(333,481939041164967978),(334,118209782366271),(336,1558295504688332826),(338,563012081130389533),(347,1121496924475826326),(350,35738289111088),(355,8295815049477530046913680240992290),(359,11437526291494759424041),(360,9334899244551593451545),(367,15502671918),(369,91282754466637057448337422),(372,9187505471138766872729),(374,4612167953620597448730),(375,16912711773),(379,2434136767347830231678982132613144),(380,7017961338679986557122570189225990),(381,1414163272303001642),(382,1414163272303001626),(383,1414163272302936090),(384,1414162721943142426),(385,1116994974383554617),(401,23624032348),(405,277330306866150144393750085666),(407,1058448728984338571),(408,486447590540820522),(409,2515266397298923014271456770277404),(411,13208332681419567013961),(415,1116978475333976126),(416,91280319496422626523660302),(420,32439284351002),(421,102816552444043),(423,8486470650642897944723),(425,441403896612167742),(426,76171181730478439482744879),(427,1441187619047702576),(428,1441187619047669808),(429,1441187618913452080),(434,14794739153262386675778),(436,1035949424760234190),(443,121509860958346),(450,968376736504209471),(451,846849518089044367295929499720),(452,3800439155134609088574),(453,136903627759817),(454,6899906540167461298326),(455,1139539913106481325),(457,1040450275608486038),(458,8634112172063411666958),(459,109412398870107956376723535),(461,61146921975065661993044060364001869858),(463,516151),(471,34155438284886500071055374),(473,4381532852081048213366829793575056),(474,8855364976076176875535),(475,1035945575864393792),(476,136351656902713),(477,24832032869),(478,15771090990),(480,292768064666525721),(482,2028466290842674116885172300431366),(483,13355929156954645700650),(484,16174071872),(486,100617059254407),(489,55497419007054343473973257905663180870),(491,528169747171668468743226188090221653180450),(492,9334903783343110029358),(493,1116992772810154000),(494,14315123812294747291714),(496,1630361895557537869),(501,777520038636113978410867761199),(502,1080966175620202557),(503,126941195970631135958482956),(504,9335079424828693086347),(505,1945599024791339022),(506,9187577558973266985127),(507,12618036867212570648598),(508,9335151511563211866284),(516,119309225943094),(517,1504246261309063182),(518,1504246261309030414),(519,1504245711217672206),(520,17780513779428242430732519522720563214),(529,16617155297192223428673112734328700945),(533,1026937277300465809),(534,7896138809285666750528),(535,1441220604597854264),(536,1441214007528095791),(537,522467590393020466),(538,1558296054712688666),(541,465523393786755840861655188370248951742470),(544,8855256894083166822423),(546,11142297321521979711530),(547,129361814882671981649944602),(548,74961887160650264221007992),(551,35738289143864),(552,968354193495605302),(553,14363025559),(554,12215238702),(555,16912859182),(556,487304290122605574901487157182466651111458),(559,9298194926832661831741),(560,102266863665287),(562,193521630543889),(563,193522435842136),(565,131953073193023),(567,76171514195260712118812839),(568,963865987970179135),(569,16912957503),(570,516143),(572,911196409776442062087251296303),(574,1540279456911474758),(575,1540279456911474710),(576,1540279456911376406),(577,1540278906820018198),(578,8486470663288825004182),(579,8486344547653704138899),(580,70730646652329742051885084),(586,12766200854579914620992),(590,896330854763928050466967797802),(597,3947972561032108744751),(598,1121514518809747513),(601,12618689905101525147670),(604,1896143544348508216),(605,11806479219254303776797),(608,9150553451042148909206),(613,1558296054712647754),(614,1558296054712647706),(615,1558296054712582170),(616,1558295504352788506),(622,4612167957469693886543),(623,226506979254320),(624,70730646787437730873163814),(625,75264635318065312367788238),(626,13208413754460539248678),(627,76473192009125538680750227),(628,15052993575241854238749),(630,12765628834200756543514),(632,2515266406971510306941989988876316),(633,1139536064882999453),(636,1080966725309087856),(637,106394770402106484743864407),(638,193522167308361),(639,66524816007216),(640,824256598410469415),(641,3948067150369521066031),(643,10469744704),(644,23623073880),(645,23623073872),(646,23623041104),(647,1540348726210986006),(648,10268180508),(650,9335169510015715664027),(651,96718234826099057001693231),(658,11806479192865622130736),(661,3506238),(669,1121523315305283751),(670,1441187618846343197),(672,11142342363015744405542),(675,10268393488),(678,102814740168768),(679,35062796835976815147876415),(680,9335174029561080242357),(681,33801217365467661649609719749903432066527603818530),(682,886435798775119776134115835951),(683,13282196226605859799080),(684,508963937866727472),(686,193520154042445),(690,4612231007864477114430),(691,2373205349243847972272472986828806),(692,131957033476281),(694,626468388938715869480406302854),(700,454633859402235799525011484646539853447182),(705,3357703778868505321498),(707,35737886384145),(708,3367551376800435427685103380448792050972033058),(709,104580717400733504317603866),(710,1693419988130136120),(711,4169432579004432842799),(716,1693419987324829752),(717,2292159898610926715681485860773922),(731,8634112154473708650555),(733,1693419988130267192),(734,4464621020978478563384),(735,1657386792527921232),(736,1657386792527921200),(737,1657386792527724592),(738,1657386792259289136),(739,1117005969499996217),(740,1441187618913476656),(743,96217603448967),(748,396364601333694486),(754,6174736446),(755,396360752975921222),(756,279253966913945622),(758,9335174029561348718773),(760,24830951459),(761,35738087718941),(765,3539006),(766,1085497268139065425),(767,3440702),(768,3407934),(769,3473470),(773,13355929156955920621615),(779,114860719424487787185266717),(781,3383355),(783,1053968761340035110),(784,15052993573043837698114),(785,1441187618846318617),(786,5906235454),(788,1932092074401251350),(792,1585329197348937757),(793,11806479192865622056977),(794,481941789675601958),(795,63778251751486),(796,6174670910),(797,563016480049315900),(798,1117019163707097152),(799,563013732344234046),(800,108207494967663784039546927),(801,4464621029226359275576),(802,118209782366265),(803,463901001343385614),(804,62128313196606),(805,130872972157190267312922638),(806,13892042798),(807,14351864145614343323654),(808,11806425149669825175577),(809,14499438098204019736582),(810,32342566113845914806902846),(811,14315123789751604543522),(812,14942159955973048975366),(813,15089733908562725388294),(814,15089887040847405711394),(815,63777177845810),(816,264950301604603210601379184666),(817,32989308665882),(818,100953940049993599566864398),(819,3547451),(820,837755298503966778),(821,4464621029225822404656),(823,68724845953053),(824,3318031),(825,3514641),(826,3800425643785434152982),(827,14499591230488700059682),(828,481918149437308975),(830,96723215973965195295293487),(831,3547417),(832,96723363809133160428929071),(833,7383589410300383460056998363914283),(834,3514653),(835,35738289143856),(836,14647165183078376472610),(837,14794739135668052885538),(838,14499591248083033849922),(839,50033148256285),(840,481941789944037418),(841,279249568330498086),(842,10884029392041627942946),(844,487301465229079083184048208329127470645254),(845,3350823),(846,2150183023526277184971203076702218),(847,120906233110589793607516210),(849,842270998598467723),(850,508955141706694726),(851,968376736504144027),(852,116010692018355),(853,3547439),(854,8486470661088258408595),(855,8486466127797655748697),(856,139100771664029),(857,13651072556336153288754),(858,9187559539076192723097),(859,4612208498113751007292),(861,8633913996085943459883),(862,3547447),(863,614054529363309102598229131288),(864,3350841),(865,9150404801458388541468),(866,3416379),(867,8855364999164310569018),(868,206716307021912),(869,76171514195260712118722727),(870,1441187618644942865),(872,463901001410535438),(873,50032946954266),(876,3547457),(877,3187015),(878,108203325476540737525309487),(879,12987624852546682282001),(880,8486470661088258179206),(881,14942313105852063088706),(882,80273610948709),(883,15052993570294320398402),(884,1035908187906162790),(885,100615448510550),(886,2398346971951317434382),(887,508942496181977135),(888,1080944184179867760),(889,8855283929978474725434),(890,32989308706842),(891,409875950105747485),(892,3481935),(893,3514703),(894,12987642871350889218192),(895,3187027),(896,702641815480746012),(897,3383639),(899,1053968768856514614),(901,3514711),(903,13577366650333239451665),(904,13356005721448725102666),(905,3416411),(908,3514715),(910,111838108835818465202454612),(911,1116972981198831736),(913,96723215973969593341820976),(916,3023201),(917,1053922586415644778),(919,1139513521673158810),(921,3023207),(922,1080966172666945587),(923,299615645461855750389538013198),(924,414381199000584218),(926,34155954825249060804501518),(927,481917599413035034),(928,6715263409560431870006),(930,3383358),(931,3416427),(932,139100771729565),(933,569517100915682962544873619472),(934,842274297670394006),(936,1585405617500774480),(940,68725584363582),(942,1666400589724663858),(943,129205234262155),(944,1116993322700849286),(947,119309226704950),(948,94909310618569417463054383),(949,4612194984014454964272),(950,111834272426525270594928690),(951,103911432658991),(952,8855220860884947025980),(953,481917599077490714),(957,74962256217134969624444986),(959,9150422813657874776121),(960,3357703786015330902042),(961,3449191),(962,123323420671525002253295682),(966,1135044010865787060),(967,8486470661086043586694),(969,684626314170916880),(970,111225787599529898595065903),(971,950361788238839958),(972,1053968769124950074),(973,8855256858896579936310),(975,945858186396508249),(976,1135035757279961163),(978,85771571404816),(979,48383813730321),(980,19647332235251280530194458),(985,66526292607038),(997,684627416971264024),(998,2809918),(1000,1117024661197946937),(1014,1026919683100868776),(1019,409875950441316374),(1029,113809789468807),(1030,32702437332454480851705718958408879864043574444066),(1035,118211392782471),(1037,80273610948672),(1038,9150666037728257966142),(1040,927821796849270862),(1042,963869287847886934),(1044,80273610948698),(1046,13577348635934797389872),(1052,11806479223652350386231),(1054,614090803521155593098198786095),(1056,1135006073687965820),(1058,264948790447315183715521740814),(1061,138552290287694),(1087,1117010367815032890),(1109,104581381609634144050708506),(1127,83571004612672),(1148,1139544860371943580),(1159,13429788191944845393964),(1161,1504246261309063238),(1162,1504264403250921542),(1163,1135009371148263485),(1164,12618036865563303231567),(1165,8855473096552094556231),(1166,118761685925959),(1167,3383655),(1171,1117024659184681049),(1172,3449209),(1173,1121528812863414441),(1174,3383599),(1175,131955220422720),(1176,1657386792527921231),(1179,9187577558973267247304),(1181,131955220496465),(1182,102265117949968),(1187,3481959),(1189,1080966170586767418),(1190,100615380738099),(1191,4169428079804328591439),(1197,1441214007528063023),(1198,131951865233501),(1200,1080949679992578107),(1202,193521630511121),(1203,569517405434975541838115930262),(1204,9298086840439994327101),(1206,131955220938833),(1207,11142315338119512449038),(1208,102266258858047),(1209,8633918497494601515146),(1210,76473192009122789901680778),(1212,124523824041323385426788400),(1213,118209782169742),(1214,11437526296992653131814),(1215,108203325476540737525571663),(1216,109962371203209),(1217,139104596893867),(1219,1121523864993988761),(1220,927827290380279867),(1221,11806461178466844139537),(1222,963850593868234838),(1223,8634004010904221769771),(1225,83568923975735),(1227,3514721),(1228,4169378535259148582959),(1229,3449143),(1234,8486322008206566809616),(1235,1134987379708313724),(1236,3481903),(1239,16980418780),(1240,3449175),(1243,93694961032858202682998803),(1244,91277847448039477437923375),(1245,1040432131183337622),(1246,1117010367546597430),(1248,3416445),(1249,14315123807345938333762),(1250,16980418748),(1251,3394597262068055244848),(1256,102814740168794),(1258,102816082477195),(1259,12215238719),(1260,810743601982406719),(1261,113811198787734),(1263,3383631),(1274,8486340029205837258813),(1276,9298212941231439749181),(1278,968376736503939206),(1281,16711983288),(1282,102816686727315),(1284,3481969),(1285,8855473083357954695207),(1287,3449203),(1288,1035927975893524519),(1290,102816753819802),(1292,14228807835),(1293,2089335797133173826439968242941962),(1294,2170465435547780508135207559380998),(1296,824243403734728790),(1297,1072111691360620170398830813226),(1299,3416435),(1301,91277847263391892178780174),(1303,32342566095828767451004966),(1305,1396148323836420118),(1307,8296332496021207130562548075782162),(1308,66526628151358),(1309,13208332681418425950255),(1315,3481963),(1318,1504253408134668358),(1323,118211392749703),(1324,136349643128921),(1326,1080959577744744497),(1327,1080943079768596527),(1328,14020088508102268911676),(1329,100953275899619970961244239),(1330,8486470663288824971398),(1333,13577366650333239574576),(1334,68723839295536),(1335,702630265642000443),(1338,562985691509047338),(1339,193521630511183),(1340,127558852591782),(1342,4612194984016132833342),(1345,136351858401343),(1346,837728358858350635),(1347,129758144315562),(1348,127006076756103),(1350,128658296299584),(1352,12618036867212637823055),(1353,136903694680169),(1354,136903694032953),(1358,8486326530506415587462),(1359,1135044010866049236),(1361,1139513522210095274),(1362,118210788769938),(1365,35737819283481),(1373,11806479192865823457309),(1382,1585335795895197713),(1389,118761685926023),(1391,9335174029561080512725),(1392,8486475169637500305608),(1394,8486331036855090659496),(1399,1080992019110232231),(1401,1139547061341618381),(1402,102265051127866),(1403,727942899128487870845396770822),(1405,12322934004626561294410),(1406,1040450275608510671),(1407,233104854622267),(1408,8855486620552029077654),(1413,16617114724944771795730637837180223498),(1414,4612194984015730008106),(1418,1121523315305160857),(1419,810743601982406702),(1422,126456051843135),(1424,563012080190840879),(1425,1540278906819895321),(1426,819754099772031039),(1429,12322888959833657188366),(1430,846779546498138282),(1432,1540281106246066246),(1435,129205167079563),(1437,824254399454986286),(1439,626472924366164552817562976456),(1440,16617195862012337906097615151594356742),(1442,203426093613138),(1443,702641815480746077),(1447,544997681681326127),(1451,118207567044691),(1453,62126769537071),(1460,307042983687456028022492430370),(1463,12618608822715979259926),(1465,118761684885575),(1470,9187564044322335940742),(1471,4103505916690493054526937070523963172245274690),(1472,118207567044679),(1473,1630361895557636173),(1474,13318999609771288756258),(1476,777502515631768516067619913775),(1478,3357703773920434716701),(1479,12322906976431257542726),(1482,842273197286178962),(1485,101167351947411),(1486,14429577351),(1487,1121523865060548665),(1488,1053958323832209555),(1489,12765628834750780792858),(1490,203426094538802),(1491,15052993573043099418649),(1492,112443752373287389384835154),(1495,3367551376800435435113348226649338853659590690),(1497,837770147146154130),(1499,1121523315238314134),(1501,13429788193594314154028),(1502,1121521666105204940),(1503,1040450275608289415),(1504,1139544861915447469),(1506,1441220604597854256),(1507,9298001285247925452954),(1508,1139547609687875765),(1510,297137347494716231541116469282),(1511,193521630543951),(1512,123616834470152191827386402),(1513,1540281106246066198),(1514,13208413748962376736809),(1515,842273746773524627),(1516,968376736504135827),(1519,1121523865061089449),(1522,100617260572735),(1529,846779546229489707),(1532,1139547609419407541),(1533,1139513522210095258),(1538,837770698043064486),(1539,968374534997680271),(1544,109414501771908560867213354),(1546,117269494144196338226946082),(1547,13429788193594314203180),(1549,122105197422654854925770786),(1550,102816485294234),(1557,842273747377528895),(1558,9731309592),(1560,842273196279382070),(1562,846779546028318867),(1565,1121523865061097589),(1566,134702389682322),(1568,15975159617400802197518),(1571,6899906535768877908119),(1572,98416425255046),(1573,1121498024323022992),(1574,27586958531725566733702461551460960173513735553030),(1577,1396148323836420134),(1578,131951059410991),(1579,118207634554904),(1580,69520097640890996886749318),(1583,69520097640890996886749327),(1584,138546586230848),(1585,1035937327380496551),(1589,12322888959833657434129),(1590,96217066496016),(1595,128655075131455),(1596,968374534997622918),(1597,842269349062525062),(1601,98967590600768),(1607,842264949606695046),(1608,102814606057614),(1609,1040433780853498025),(1611,968365739173101703),(1614,118211594363033),(1621,6789090952341407989849),(1626,136349643120727),(1627,136353804386393),(1629,837770698043023529),(1631,963883580156223566),(1633,8597218685024632193230),(1634,1053925882802675799),(1639,1044952773643403353),(1641,100615448510488),(1643,6936818041062713122950),(1646,1080977172481056822),(1647,1441187619047702584),(1651,1612347497450889254),(1655,108202698242195238399959087),(1657,828762948495360138),(1661,69520097645399546329940136),(1665,74960116241692341310070841),(1666,837770147146121351),(1669,100615649910926),(1672,13355924648408021327914),(1673,13577312602188029632529),(1674,1117027412192166038),(1676,103366643605651),(1681,465521978879489530049099808910),(1682,8412557571359201657000),(1690,68915671629080378624761991),(1692,846779546699481258),(1696,69823878640316744065187990),(1699,1558295504352665629),(1700,1026919682631098536),(1701,927840490828922958),(1702,8486430115490425069607),(1707,1035926881885814886),(1709,9150620988537844391975),(1713,1035907085978181711),(1718,842274297670393994),(1720,11806461178467314008089),(1724,15053106169082238533698),(1740,112443752373287389384572978),(1741,9187577559522083152025),(1747,960671695881713977011655163933),(1757,503638508511075218679651362702857299361826),(1758,79170877661263),(1759,95667712679960),(1761,1139547609419391129),(1766,1139543211641364653),(1769,927820692370874383),(1770,783706608773414975),(1772,103371644007161887487352878),(1774,138548129538064),(1791,13208332681419566997542),(1792,9298240005716868702286),(1799,594245071879327059109264850984),(1801,122407096840672632358789126),(1802,1139540461855793340),(1807,13208350699117684908079),(1809,9150639005135377129515),(1810,8855491099955487432747),(1812,76473745668169972097417368),(1813,76473745533047689356681368),(1816,1116994972370542650),(1822,1135024764043100249),(1824,1035911484024758359),(1827,69521167673662056447795350),(1833,827016490278240978391219429393),(1837,1080981568514555993),(1839,1053959970750283865),(1840,963872585039945786),(1841,1040432681274458250),(1842,9150512881256066572303),(1843,113809789468811),(1847,1950091627960090650),(1850,1062978718367301770),(1853,100949475365900790123339790),(1857,842273747645841542),(1864,1117024663345430617),(1865,136347495669789),(1869,968376736571383955),(1873,12322934004626561294350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2511130 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16c443281550e81 0x1d9c03484090922 0x21e3cd886480d3 0x36ea073ca0f0bfd) (w 0x1bdc403410b8632 0xb6c2c341299116 0x264c2218b22825b 0x68c0b38c9282b3)) (q (w 0x1c0c598884e8493 0xa0e08b8a770e42 0x216c53c849f06ea 0x213417281a303a2) (w 0x36fc22a85a110b2 0x37520e8c1e90226 0x2cec09c82c10356 0x2c5c69283f1142a))) (q (q (w 0x115442981e903a2 0x1c9425c8a7883a3 0x45c1418a7706ea 0x59c42d82db093e) (w 0x2cec6df83f10346 0x21640e88d4101e2 0x211c429884d0b42 0x208208bc45503d2)) (q (w 0x2744150872b0796 0x337a0d1c11f0272 0x16bc08b41d1859a 0xa0e314852a822f) (w 0x45e08b85af08ad 0xa3648b8a6f1149 0xb5e53089c10c01 0xcc219ec7f711b9)))) (q (q (q (w 0x126c4a743438afa 0x30ac2d287df11e6 0x110c2d78d5700be 0x25c4428385104a) (w 0x23740be81830302 0x60c0be8b2513b2 0x35c19e43458302 0x2a7c0108491153a)) (q (w 0x137412f88f7117e 0x355c28986b30aca 0x110c420852706e2 0x20942ff8a0f11ba) (w 0xcf60be81830302 0x23ba1b3c5a111d5 0x47c4bd436b877a 0x22fc2088ba300da))) (q (q (w 0x20ac28d833d0b46 0x210446e84d9115a 0x16940c1818102fa 0x14b41a286010e26) (w 0xcf42cf88ee867b 0x168c0b1849c867b 0x23bc2898635003a 0x64415382ab0b3e)) (q (w 0x22b428d833d10da 0x60c0c0817d1906 0x17fc4cd85a503d2 0x1d1436786010e8e) (w 0xd9a0b1c367068a 0xb0c5018d03067a 0x6040be8c8302c6 0x1d1c24e41638306))))) (q (q (q (q (w 0x355c0f085130c02 0x167c2d085a311de 0x58c44285a503d2 0xd140c0818302fa) (w 0x18e411f85fc82c7 0xd1429485270d0e 0x27144d784d3062a 0x60c0be8c8302c6)) (q (w 0x12642de41638302 0x414016433d859a 0xd9e26c88dc820b 0x21021bdc2e7130d) (w 0x60426989af06ce 0xdaa1b3c17d0306 0x210419682d716b6 0xdbc40084f7135e))) (q (q (w 0x60c0be8c8306e2 0x58c47983450302 0x10a431c417d86ce 0xd9c0be81550f76) (w 0x58e1a2816311e6 0x206040842b0825 0x5f644586ef10f1 0xd5a040c1630101)) (q (w 0x245c43c418194ba 0x37742854183851a 0xb5e0818452851b 0xb0c1dc80c10399) (w 0x73606b82ab0183 0x282c3f086511139 0x1bba0e6c1cd0322 0x73443088730182)))) (q (q (q (w 0x1d1436785ff1336 0xb5c1ff805f0c9a 0x1ca456640c18b5a 0x168c06041cd94d6) (w 0xb5e16582bc8183 0x21a43f884db08c9 0x114a1a2c8730f5a 0x732060c0c101e6)) (q (w 0x64431a41cd8852 0xdae2b0898686cf 0x1a4c2fd81fd1881 0xdbe0b1837283fb) (w 0x2a006c1630019 0x58c003400b82c6 0xdc60b18bbc800f 0x13ca1b9c163167d))) (q (q (w 0x58c3f643ab82c6 0xefe0b18d24877b 0x35021eac1631a69 0x58c6a443df82c6) (w 0xba60b182e887fb 0x10aa1f8c16307e1 0x58c0bb440982c6 0x193c18f8da682c7)) (q (w 0x9a409281210cf2 0x4960c4818f0e7e 0x59a0bbc5790819 0x10ae0bf82e107aa) (w 0x10de57e80c10725 0xc7421781bb1789 0x112e4a386028377 0xd341b344538a72)))))) (q (q (q (q (q (w 0x167c45885a51092 0x11561ae85a1115e 0x2452231c1ff0d39 0xd7c1ae86030df2) (w 0x127622a88b3069a 0x16a445783671161 0xd7424e88a70b5a 0x14aa1a6c849069a)) (q (w 0x16c41a64367873e 0x39e07385da869b 0xd741a68915114d 0x1bec22a88b306be) (w 0x1f3423e434d86ce 0x1f521b3c36106ba 0x25c43d849b1856 0x218c44883471092))) (q (q (w 0x16944594455869a 0xe1445484550d4a 0x17c1a3887b1092 0x22441af835d012e) (w 0xd9c1afc34d10c6 0xd841b180e686cf 0x3c415b80e784be 0x126424d88b50faa)) (q (w 0xd34431835f06ce 0x39e1af80e686c3 0xd761b1835d08a5 0x224437785a11165) (w 0xd7445789bb1092 0xaec16082c3030e 0xd84454810301ce 0x39e1a6886306be)))) (q (q (q (w 0xd3621581a107f9 0x1a1aec49b0a1d 0x4d444a41a18342 0xd86057888a86bf) (w 0x16642c685e30655 0xd8e04181508657 0xd9e245846d0981 0x81c123824316d1)) (q (w 0x140aa80d4870b 0x35607c812f0012 0x86412082810cb9 0x2aac0e985e9089e) (w 0x24ea229c0e70596 0x11562f2862509b6 0x1b3c21887d1089d 0x1bba236c4750e8a))) (q (q (w 0x19aa23ec8c50b8e 0x91c43a886f0836 0x2f3c22e8200893b 0x2d3c164881d0836) (w 0x180c3778285093a 0x11f4236852b132e 0x1e403b864e8403 0xbd4379407781ce)) (q (w 0x305403b822f03ae 0x13fc12f80ab0502 0x24243e882ab054e 0x23c441b88731416) (w 0x17fc4cd847d0402 0x11b418a86031352 0x74c10c865c8403 0x20dc47880e7068e))))) (q (q (q (q (w 0x1a6c0cd449d8fca 0x74c555869301be 0x5bc12081ff0fee 0x1f9446a88f1068e) (w 0x37e0738e5b0a5a 0x1274140828b0865 0x37e46a834701be 0x5be04b836108d5)) (q (w 0x66e05a85af12e1 0x142420e893d15e9 0x2a4438187210a1a 0x220404b888700be) (w 0x9cc3c74281812e 0xa74026802d12ce 0x217c02f83ff0206 0x2d44b8839f012e))) (q (q (w 0xa2e04b887e805b 0xb9c078803b057d 0xa2c2398e6117ca 0xb408682810922) (w 0x66c04b839f10be 0x66e1728cba805b 0x398c140c3f108ad 0xb408b817904ee)) (q (w 0xa0459d428b88ea 0x45c0bc828b0576 0xa2e2d7802d08ea 0xf7c73181790501) (w 0xa2c08180851d36 0x48a0bcc02d08ea 0x40c04282bf0d4e 0x48e0bc802d08ee)))) (q (q (q (w 0x189c307873710b5 0x15c3d58a87083e 0x11d402f806d00fe 0x544016875f03ee) (w 0x28bc42b859f02de 0x21341be884f0886 0x17c23a88550246 0x2a7412f802d0276)) (q (w 0x11d422b800302f2 0x1c2c1fb884e80af 0x215c28985390e76 0x15c06b82b5166e) (w 0xb400181af0392 0x2154091884d06fa 0x61c02f817908ea 0x39d470a8a8680af))) (q (q (w 0x28bc42b81f10b26 0x115c42783390886 0x375415d83d504be 0x17c0c380571676) (w 0x2154091884d005a 0x213a02bc17908ea 0x289c2cf88570d66 0x127c0b784810e0a)) (q (w 0x3c412f8dbf029e 0xafc15c885b01ae 0xb405a805702ce 0x2154091884d06fa) (w 0x15e02f817908ea 0xb402b80f9090d 0xb43a6805782f2 0xb46b680568503))))))) (q (q (q (q (q (q (w 0x15c01686a30517 0x33ca14ec281056a 0x15c502829d0276 0x53c0b7429d805a) (w 0x1bac66986e90b4a 0x5e405a813b00c6 0x3fc06b8057140a 0xa7401681670502)) (q (w 0x344c399897e868f 0x15140a787a30fc6 0x2dba1eac0b500be 0xb6c1ad86cf0e06) (w 0x17c1ea87e10d5e 0xd6e18a823f016a 0x151416d81751a25 0xd6c46887d90f6e))) (q (q (w 0x58c0b78cd7062a 0x8f42d28449047e 0xa2c0f9808d0b56 0x59c15c8271068e) (w 0xb405a805f053a 0x35c02b812302f2 0x15e14080f101fe 0x5402280db0001)) (q (w 0x344424186b30baa 0x291c4d88a0f081e 0x144c38b87150df2 0x1cac0d184430796) (w 0x25c4e8815d0f96 0x4e409d839f07fe 0x39c02f837d005a 0x175402285668003)))) (q (q (q (w 0x144c68886b3081e 0xdf41cf80970796 0x25e073844300be 0x15c089804d1cbd) (w 0x291c50780968247 0x57c38b87150df2 0xdf41e586610542 0x1e0204bc44300be)) (q (w 0x47c04b88050246 0x16ac00080110266 0x25e02b8113005a 0x13341e584db1009) (w 0xfdc382871309a2 0x4cc08f8443012e 0x25e02f802d0b56 0x29341f0858507dd))) (q (q (w 0x1a3433b8061079e 0xec40cb86970ca6 0x70406680cf0196 0x44408785390a66) (w 0x19fc37c8947148e 0x2dbc38687091362 0xdf42968475073e 0x186073851300be)) (q (w 0x15c089849b0fb5 0xf3c48f86988197 0x17c28685e70e42 0x209c0088475073e) (w 0x33607388e10a26 0x17c1ff85a51275 0x32c03080db019a 0x236c3fe87db11c2))))) (q (q (q (q (w 0x40088097104e 0x15c08982c30b56 0x17c1be802d0266 0x18621581a08003) (w 0x15c089804d08e1 0x213c3f78781012f 0x47c23a80010197 0x32a000c02d0266)) (q (w 0xb4099811f08ea 0x200c1e585828197 0x16ac2d788fb11be 0xb4099811f00be) (w 0x3342d78e40819b 0x402b81130196 0xbc412a8c4a8003 0xc140e5823d042e))) (q (q (w 0x16941c682710612 0x69403985ab11b2 0x263437588cb0126 0x4e40998001109a) (w 0x13401684750276 0xf34000c0570226 0x33600081508197 0x3e41588c7b0625)) (q (w 0x32c000802d019a 0x15c0268475109a 0x32c5eb898c819b 0x2134066808d0dd6) (w 0x15c016804d08ea 0x3a0c0008312819f 0x32c01680cd011a 0x15c0268475109a)))) (q (q (q (w 0x23411a80ce811b 0x13423a884d019a 0xf2c422408d80ae 0x1cc41440cd80be) (w 0x5445fd80f9134e 0x1ce000802d04e2 0x1ba4172814f0e3d 0x5bc06b80f919a6)) (q (w 0x1cc1fe85a502a2 0x7b40f98239022e 0xb405a84750196 0x2340008057009a) (w 0x54407f805080e7 0xb9442d81170002 0x285459d81ef0016 0x134016847502a2))) (q (q (w 0x2d603980570002 0x5bc3be85450b31 0xffc6ec859f0e06 0x23402b82c300be) (w 0x216c067c47510aa 0x15c0f889d905ca 0x213a087c475005a 0x75c42b8513019a)) (q (w 0x1cc23a80b500da 0x33602f808d06fa 0x276424f82e510b5 0x215406681f1021e) (w 0x44c6df808d005a 0x336039847500ae 0xa44c1860714f1 0x2f5c541816908ae)))))) (q (q (q (q (q (w 0x2cec02b804d022e 0x1cc23a80b500aa 0x28540664073805a 0x402b802d00e6) (w 0x216c24f80ce80e7 0x44c6df89d905ca 0x450a808d08ea 0x115a05ac057005a)) (q (w 0x1cc18880b50672 0x2d623a8001005a 0x17c427809703cd 0x215423a8857011a) (w 0xb2046c475016a 0x1cbc22b40978626 0x25c158808d022e 0x4039804d08ea))) (q (q (w 0x3a0a026c02d00ae 0x15c18982b113aa 0x32c000802d00e6 0x8ec647404d809a) (w 0x15c02682b30196 0xf641874073805a 0x714000802d08ea 0x1cc02b804d055e)) (q (w 0x623a807308ae 0x275c042839f1379 0x1a92026c02d0002 0x16bc1e58b1d06fa) (w 0x16ac2d28c7710e6 0x275c042804b00be 0xe7c000802d10d2 0x1842026c04d00af)))) (q (q (q (w 0x153c3e785dd0226 0x16bc58e841b0936 0x16ac2d28c7710e6 0x275c042804b00be) (w 0xb41cf800110d2 0x602b8491009a 0x20ba016c15309f5 0x1360af81651bfe)) (q (w 0x14d202bce4111a1 0x231a02fc0010896 0x14aa039c0010f66 0x42fd408d8002) (w 0x2d60008744812f 0x1074065c49b0a19 0x33e0008624819b 0x2a8a087c0e71615))) (q (q (w 0x19ba088c007077e 0x430041138002 0x48e00083c0822f 0x240a0a7ce5b0f4d) (w 0xadc007415d8a26 0x315416b41639376 0x108a0b7c0011142 0x142428582c50652)) (q (w 0x1c843668181049e 0x7a447888370d9e 0x2d400080e70f82 0x55c0a9880712ba) (w 0x5d646a88731142 0x60404c8c9107d9 0x24002815702a6 0x2d436780011142))))) (q (q (q (q (w 0x25b44ae863882f3 0x5d44ed815702a6 0x1a3a0bac00101d6 0x222c0a9880712da) (w 0x238c4ed808502ae 0x5e40c0c17501d6 0x193c1eb888a82f3 0x1b403780711922)) (q (w 0x17fc36889a91336 0xe4c47e8a0b0c06 0x3ac4788837014a 0x39c000887303d2) (w 0x14240a9895c80df 0x1f4436686d7132e 0x29740378491096a 0x7a40bc81570f82))) (q (q (w 0x445081750302 0x271c74d83ec80df 0x257445084910236 0xe4c05f40718002) (w 0x242a038c00500e2 0x110c445803b04ae 0x97c7418273180a 0x2400282b705ce)) (q (w 0x3a442f240bf91c6 0x4a208dc00112ba 0x2fc74184910886 0x1c446a811b056e) (w 0x2400289db14ba 0x55c07588a111c6 0x1bc0a9895d100e 0x49c12f8e6e80e3)))) (q (q (q (w 0xd840b1872d07da 0x25b404c850b015e 0x544403895d00e2 0x14037815302ae) (w 0x1be07588e30012 0x1e7c2848997088d 0xfb4450888b12ba 0x47c07582b71212)) (q (w 0x1427c80c50186 0x1792038c06f025e 0xfb437a40bf8002 0x1427c888b023e) (w 0x1c4439806f025e 0x1c600081f480df 0x1b3208dc95d0a11 0x253433141298596))) (q (q (w 0x201c1f681270a7a 0x22843a286cf05e6 0x1b432541638002 0x4bc0aa815114ba) (w 0x17ec2d881e902c6 0x58e00088a111c6 0x22840bac2cb0a79 0x21cc3a286cf100e)) (q (w 0x403787e502c6 0x7a40aa816e82f3 0x21cc0bc812f13b6 0x403787e502c6) (w 0x1f04094864c82c7 0x1f940ba880702aa 0x1d1436788a10002 0x1bc0b180f910e6)))))))) (q (q (q (q (q (q (q (w 0x396c08d41298002 0x53e000814e82c7 0x93c311824b03a5 0x5543e088a11556) (w 0x23c441b87450d9e 0x2314471806f0fca 0x5d600080e70252 0x1bc0aa814f0f81)) (q (w 0x298a0a7c129118a 0x5544b686250922 0x3e429586fb029e 0x2314097817510e6) (w 0x351a097c0010252 0x238c0b1811b16ae 0x396c22a414f900e 0x1c640a741758002))) (q (q (w 0x43a2852b0e42 0x4bc403817501f6 0x383a094c06f0252 0x129c20b83250652) (w 0x18e410c81230946 0x201c4ae88a10bca 0x14462809902aa 0x54403787e50012)) (q (w 0x2140f480fb0272 0x4be00081291116 0x1f94097808b02dd 0x3ec09c815100de) (w 0x4a4445808503d2 0x2fcc117412f8002 0x17ec22786ab062a 0x3b416181870002)))) (q (q (q (w 0x21cc13b8e9b17b2 0x5440f4806d025e 0x4e400280fb010a 0x4be00081291116) (w 0x1794485874912b9 0x222c47182770eb2 0x1bc0978e5b0252 0x11043fb41298002)) (q (w 0x4bc46a8e5b0252 0x1be000806f11c6 0x8b2094c0010ef5 0x4115412f8002) (w 0x5be000822e829f 0xd5a0bac00106b1 0x415441798002 0x65e00082aa8303))) (q (q (w 0x25e20d0c00119bd 0x415341a38002 0x71600082ac8383 0x271a0e5c0e71439) (w 0x455d41e78002 0x7d6000875883e7 0x180a10bc0010bfd 0x39c32c422b8002)) (q (w 0x8be073865a845b 0x13c211cc0e716fd 0x39c1b2423b81ce 0x92e07386e2847b) (w 0x1b9a127c0e71385 0x39c327425581ce 0x9ce073865284af 0xe22140c0e7146d))))) (q (q (q (q (w 0x40f4428b8002 0xa760738a1a83d3 0x18d2153c00114f9 0x431b42a98002) (w 0xab600086388557 0xabe00080e71899 0x35c2158c0010c75 0x39c6bc42b38002)) (q (w 0xb5e0008a388573 0x1a4216dc0010d0d 0x434942f18002 0xc2607384e885e7) (w 0x384a194c0010da5 0x4321434781ce 0xd66000858886af 0x9fa1adc0010c91))) (q (q (w 0x4029427f81ce 0xa3e000828e80a7 0x1ce21b0c0010e45 0x45d743658002) (w 0xe360738ba68713 0x19d215ec0010579 0x39c17b43938002 0xe7e00086b685ef)) (q (w 0xa6a1d8c0e70c41 0x432a429b8002 0xf36000874a8783 0x1cf21eac0010cbd) (w 0x410243d78002 0xf66000881c840b 0x37209ac0010269 0x43b840dd8002)))) (q (q (q (w 0xfb6000844e87bf 0x3421f7c0e70b35 0x44db40d181ce 0x107e0738784881f) (w 0x862074c00101d1 0x437742198002 0xae000802a8847 0x104600080e70821)) (q (w 0x18fa0e7c001039d 0x4032442b8002 0x39c00081d280cb 0x10ce000855883a7) (w 0x86e07380010435 0x362152c0010549 0x43b540d98002 0x112600087a88883))) (q (q (w 0x996073800104c9 0xf72144c0010511 0x40d943dd81ce 0xd0600083408367) (w 0x145a225c0010f65 0x4168444f8002 0x115e000848885a3 0xa1a19fc001067d)) (q (w 0x40fe42878002 0xcf6000833c83fb 0xd0a0e8c00103a1 0x414143438002) (w 0x11ae00087f68507 0x1b1a238c0010cd1 0x414b44738002 0x8ce0008232852f)))))) (q (q (q (q (q (w 0x28aa198c0010661 0x427044758002 0x120e00084aa8903 0x21a00dc0010035) (w 0x41a940878002 0x5f6000817c86a7 0xd7a073c0e70249 0x422941258002)) (q (w 0x114e000845486bf 0x80222ac00108f9 0x1af40cb40018002 0x7a45058201812e) (w 0x9b43b9447d90e6 0x21cc23287ac84db 0x222441c8904890f 0x12264838871113e))) (q (q (w 0x23224ec257049d 0x1d40a7449f8df6 0x251c11544a3848a 0x16ac3d044ab99ce) (w 0x127c635891303d2 0x127e46c837d083a 0x11ec1408a4d0761 0x17440c040e381c6)) (q (w 0x7920c0c2cd0b1a 0x54c3f241e5879e 0xbec02482fc8503 0x251c50785528093) (w 0x85c15e85130632 0x13fc53682db0456 0xbee41b88f11206 0x195a17eca85113d)))) (q (q (q (w 0x994198447b84ae 0xf1624983c4895f 0x86e196821b05b5 0xaf225bc73510e5) (w 0xeb45e644b98586 0x5e40ba8a77050a 0x175a1d6c6cf0e42 0x134c02944bd8a5e)) (q (w 0x102c1f182ac80a7 0xf8e04686fb082e 0x17142e182090759 0x12fe2d781e88817) (w 0x370a260c187025d 0x16940f444c3896a 0x6441658200899b 0x65a100c0d718ae))) (q (q (w 0x1dc32b44dd8596 0x1f5c1ad87e480ef 0xb0c30a89870922 0x13a61cc8aa489c3) (w 0x2e0420644f18202 0x1bec449892f06b6 0x6415444f3811a 0x7b40f444f5802e)) (q (w 0x13de18e812283db 0x2194434828b10dd 0x14e02980be89f7 0x1722286c3190711) (w 0x16ac0f445178632 0x26c40c0847e8a33 0xf720c0c9291336 0x2cc41d183870db6))))) (q (q (q (q (w 0x23405f80cf0e16 0x37740aa82ee870f 0x3844d880668747 0x12ca033c4fb042e) (w 0x26c428789b10302 0xf7619e88e28303 0x23f2259c28b1b79 0x25b227dc8c106b6)) (q (w 0x1094067451b82ae 0x2d436781ba8a4f 0x2c840ddc1170d8a 0x5840af816e8a53) (w 0x14be4de80868a57 0xf020a3c1470505 0x242447f89050836 0x231a141c8c711ca))) (q (q (w 0x6a298cbcf0426 0x9bc097401b8d2a 0x1b2447a416f82de 0xab420184ce84df) (w 0x69c3cb879e8807 0x29640f4810d01ee 0x106c1ad821d0896 0x3de45d88e511c6)) (q (w 0x68e12984290345 0xeb620d83ad0b89 0x133e0b884d50495 0x17022a7cb73171d) (w 0x142a2acc51f0a42 0x107a20bc41709d6 0x105c169865d071a 0x60c27782b085a7)))) (q (q (q (w 0x1a82158c88f0fe6 0x1d6c1d6438d845a 0xc5c128801a875b 0x145c1d644178632) (w 0x14c4484441f8d9e 0x148449844eb8426 0x105c0e844ef8a3e 0x57c2a0883683a3)) (q (w 0x145e59088c8882f 0x47c47284ed118d 0x8e2276c09100a2 0x14c63ad84a1094a) (w 0x2f3c27e84a10471 0x8e6277841b06b6 0x7422afc5b103d1 0x9a427f82cd169e))) (q (q (w 0x23f4474882f10de 0x85c4cd80b50d9e 0x15cc5dd829a83a3 0x1d5c3bc8d9905ea) (w 0x283c18b83190cba 0x81c2b94565842e 0x6d425541dd83ba 0xfb415e8565037a)) (q (w 0x82414a42078a26 0xb641a8882d0b8a 0x95214ac54505aa 0x92c3aa42d5874a) (w 0xea460b84a10957 0xea615680bf07c2 0xf865ad82950845 0x23438c84db0805))))))) (q (q (q (q (q (q (w 0xd6c29882d68807 0x76426744a1816a 0x5d20ecc44903ce 0x252c43e417584a2) (w 0x5d6164817483cf 0xe7c2178543173d 0x6b21cfc31d054e 0x7742a941ad8962)) (q (w 0x241a224c513040e 0x24020ddc8ed0376 0x102c16d44b194ea 0x2d12205c0b50eb6) (w 0x133e57089370872 0x14d4165854309c1 0x57c0b2882f18a6 0x14c610b87831336))) (q (q (w 0x20fa224c44905f5 0x5840b28833161a 0x14d62ee83d482cb 0x72a252c4a50a4d) (w 0x19b2293c26b04c2 0x28ea139c07d04e6 0x1774113426584ca 0x131426383d50aea)) (q (w 0x89e08b874709a6 0x26945058acd1201 0x10a409444c58322 0xc02094c7af1116) (w 0x199c13184830992 0xd1c1364301812e 0xf441808171053a 0x1c1c19885770b02)))) (q (q (q (w 0x45c3a3881110d6 0x9b643781930316 0x37606e851b0559 0x2f3c1be84ef07a5) (w 0xa7624b84930836 0x7a1e8c49906b5 0x151426b84d5094a 0x22ec46288c70a26)) (q (w 0x85c3c188c1117a 0x150c1538ba8803f 0x17d4271860d0872 0xaac2a7871c854f) (w 0x1bfc3ba82a70bba 0x133c1d0824f047a 0x2f3c248845d1706 0x222c3cc847303ce))) (q (q (w 0x2344cb86fb1106 0x45c3a38217141e 0x13d40a3424f88ee 0x125c0718a4d079e) (w 0xdf457d8ea3179e 0x221c445847303ce 0x2344cb86fb1106 0x51e10b8783009a)) (q (w 0x11d2132c2650c15 0xc7c190812100ee 0x9a433c873f01ce 0x201a03bc0970d56) (w 0x79c49d890b02e6 0x1c6417782ad179e 0x25c333808d132e 0x21a2073c0b50f12))))) (q (q (q (q (w 0x138a090c877052e 0x12f42dd41738872 0xa9e13485df18a6 0x7a20cec19d03d1) (w 0x24c0f441a5834a 0x26610f80988127 0x7a20fcc21f03f1 0x2240f441a7834e)) (q (w 0x8d611a81e88113 0x16ca118c23103d1 0x87c0d7431f843e 0xc8610f8ba0835f) (w 0x2a721e7c21f18b1 0x87c4ba43d3843e 0x11d610f8c5e88e7 0x7a2241cc6d03d1))) (q (q (w 0x87c5be44bd99e6 0x132610f8ae4898f 0x33ea2a7cc3503d1 0x348c0f44567843e) (w 0xd3e10f834e8adf 0x15b2095c12b03d1 0x87c4b9456d843e 0x15ce10f8c628ae3)) (q (w 0x9f22bac21f0d59 0x87c273427d843e 0x26e10f809a89cf 0x7a2057c0af03d1) (w 0x87c1ef45798b9e 0xae10f802a87bf 0xca05ec21f0179 0x87c1a04033843e)))) (q (q (q (w 0x15f663d81e88683 0x7a2042c08503d1 0x87c06a434b8696 0x11f610f847c81ab) (w 0x7a20d6c21f0359 0x4140f4419b8336 0x126c21b804a820b 0xf0443441e98922)) (q (w 0x24bc2508892843f 0x10de44c889d1142 0x128614f80010a31 0x16a430c856b086e) (w 0x10dc25088a2886f 0x1eba21bc59f0b52 0xd5c0d18e3102ae 0x22344458887016a))) (q (q (w 0xc0e14f830310f2 0x1ec21abc31505b5 0xb1c15344a1985a 0x1af450782b90b7e) (w 0x129416b8a090efa 0x2bfc05a8097042e 0x228449788a50a8a 0x21e440c8899113a)) (q (w 0x2402153c5a9086e 0x1d6c48588c90472 0xfb405a831d0e42 0x16a415382cd0606) (w 0x14a2153c4370ad6 0x243448488f50ad6 0x10dc153888d1146 0x2e9466142a78b3e)))))) (q (q (q (q (q (w 0x1f4a163c6150c22 0x39415742d782a6 0x11140e2840f02c2 0x129617a84378322) (w 0xe2c1b88adf06dd 0x1114022846286df 0xdc640a88870da2 0xc6421b882f1b75)) (q (w 0x108c142837104d2 0x1b3c1238b5b02ea 0x25c35e86ab016a 0x12a1c5c217141e) (w 0x124407182c3058e 0xd6c5e781c1038a 0x224c49782690322 0x206444c889d1142))) (q (q (w 0x2d4390829f10f2 0x23437d80970d7a 0x175a071c217141e 0x1a2221bc5230a3a) (w 0x243c1b887530a62 0x1704290820907d2 0x186427085430866 0x25c35580b50eb6)) (q (w 0x22f2104c285048e 0xe2c28f88e919de 0x5d421182090096 0x17d414f865116b6) (w 0x1e0c05a86cf0c32 0xb1a104c0e3042e 0x39412b42c7896a 0x1f94163804b081e)))) (q (q (q (w 0x3a40ef82c30596 0x231425b8c53038a 0x23c447e888b1416 0xa7c0718209106e) (w 0x283c04b86bd0d56 0x14642b585a9042e 0x2ac1c640e3854e 0x540b081ff03d6)) (q (w 0x314c0e08197008a 0x560c886d1088a 0x314c18b81891b75 0x221c41782690632) (w 0x56123844f002a 0xdc2022c19100bd 0x91c5ad8175058a 0x220c43c888b02fa))) (q (q (w 0x25c35580b50d9e 0xf542a18c3a80bf 0x122c1ba84390a6e 0x1af40e280d7091a) (w 0x62610b8783012e 0x2b343fa81550f61 0x228445288970c2e 0x24bc14b889683bf)) (q (w 0x12d40c441eb914a 0x644104c04b0313 0xb0c480838b0fd2 0xa7c2118b210ca2) (w 0x10dc05a86cf0bea 0xb1e1348217141e 0x13dc1ef81570fc9 0x77c163890b063a))))) (q (q (q (q (w 0x1c842b5805f01c6 0x25c33380b50f12 0x1464153808d0e32 0x5c41a38a1080bf) (w 0xb5c3fa40e3831e 0x17e2cf805e83bf 0x111414282c90949 0x1af435582db057a)) (q (w 0x63432e42a7812e 0x48c3118c530632 0x2d436781d30596 0x283c21b80970d7a) (w 0xe1a0c6c269042e 0x228c44b82d78932 0x17e2d3805e86e3 0x77a1c3c3dd11c9))) (q (q (w 0x225c1ad868f0952 0x228c450892f1126 0x22841e8889283bf 0x57c00d438d9146) (w 0x314c18c8317036a 0x25c35e83ed057a 0x9a410b8a0f086e 0x38607087e68037)) (q (w 0x6d624c835b06e1 0x1af433383eb0a49 0x17021b8c31d0db2 0x91c20543d1848e) (w 0x21e4445887d03ce 0x145c46243dd902a 0x5d4162810a87d7 0x12a085c42316b6)))) (q (q (q (w 0xa7c43e8147049e 0xc0c2af805f1112 0x230c11c88fa828f 0x1d6c3908903120a) (w 0x74447f4239816a 0x1774248817283a3 0x16dc02c8a770bb6 0x77c4508893151a)) (q (w 0x85c50780b50e42 0x93418b847a82e7 0xfb40af8195015a 0x1af46298a33057a) (w 0x283c1348437012e 0x2d43678175042e 0xbdc1bc81b2815b 0x2b42fc82cb11ca))) (q (q (w 0x7c53b841b03ca 0x116c21b80b50e42 0x85c50785d70bb6 0x45c3a38b8304d2) (w 0x7e14f81d10a26 0x7e00f833d0505 0x178c27e81dd1c1d 0x242417d88c517aa)) (q (w 0x1c8406e8b83003e 0x45c3a38783016a 0x144c2eb85db08b6 0x85c507829f03a2) (w 0x201200fc23904d2 0x63413f87e302a6 0x240c46188fb11c2 0x283c13484371066))))))))) (q (q (q (q (q (q (q (q (w 0x5544b640dd842e 0x12443fc80cf032b 0x207c45d84e304fe 0x85c50784370eda) (w 0x125c125877683a3 0x138c162804b1b32 0x7942488b83015a 0x17740e88a77179e)) (q (w 0x176c2eb843908b6 0x2d4390829f0a26 0x9a421b81170e8e 0x2b62fa8217141e) (w 0x15740d984d505a9 0xb1420d8bcf17a2 0x13ec460841f11be 0x1c84056882f0036))) (q (q (w 0x283c1348437016a 0x6e06e85f5042e 0x1e0c41b844911f9 0x9a421b81170e8e) (w 0x37400d8217141e 0x157c0b9801f0bea 0x9a402f829f0c32 0x54c3f4401b828e)) (q (w 0x232447380e7031a 0x7e02f81bb1202 0x7c38783a3039d 0x6ec05a875b02ca) (w 0x17c00d855f03d6 0x65414b401f828e 0x242c46288e301ce 0x157c0f581bb003e)))) (q (q (q (w 0x6e0a3805f0036 0x1f8200fc15d11f9 0xe5c44f40ad8596 0x22944508893112e) (w 0xf5c3df40dd913a 0x1a7a073c8c311f6 0x51e0e5868b04d6 0x5bc2a081ff09ea)) (q (w 0x15142a48431058a 0x21e4445817d0322 0x221c3cc85551112 0x1b3c14f88151106) (w 0x1e0c04b86ab016a 0x6c02f8217141e 0x26e42dc860a82bb 0x228444f8a8d0c82))) (q (q (w 0x8220b2c29f113a 0x1f8c1c581910586 0xa7c48188fb002a 0x10dc35e80b50d9e) (w 0x5740b28a0f04d2 0x1e0c08b87470036 0x17c04b86ab042e 0x2d3c32889050bea)) (q (w 0x59405a86cf1206 0x45c3a3801b02ba 0x25c35582170f06 0xd44629401580be) (w 0x9a433c81911372 0x5d4071854082e7 0xc5c18c817311fa 0x78439f8679082e))))) (q (q (q (q (w 0x9a421b8165002a 0x2d4367829f02ba 0x1e0c04b86bd0d56 0x45c3a38217141e) (w 0x5630c801b00be 0x25c355816510f1 0x45c3a382170f06 0x21f2071c01b00be)) (q (w 0x101c20a806d0826 0x1e540b783750786 0x223c0c88a3b0e22 0x221c3cc88891116) (w 0x25c35580b50eb6 0x45c3a382170f06 0x54071801b00be 0x240c163848882bb))) (q (q (w 0x17c05a86cf053e 0x57400a80e30036 0x7840b984b082cb 0x5740b2818d84d2) (w 0x1af400d80e3002a 0x12fc00ac0970d56 0xe940d988968037 0x5760b0841681c7)) (q (w 0x2d3c29685ad07b9 0x6c00a88791116 0x11940f484a082cb 0xa7c44b8227017e) (w 0x227c45080b50e42 0x8ec2bf83c6832b 0x38c22e82270282 0x224c4978a77179e)))) (q (q (q (w 0x2d43908015032a 0x283c21b81170e8e 0x7844508619042e 0x227c33c83150e7e) (w 0x6c0b2826900be 0xd840a986c281c7 0x2d4367824712b6 0x50614f846d0636)) (q (w 0x242427f815514bd 0x11b418d8141100e 0x42c4814141853e 0x9a421b80b50d9e) (w 0x1aac0ae8217141e 0x14d4315410b812e 0x10c2bd82570162 0x25bc32b839b031e))) (q (q (w 0x91c0ba895b0a82 0x10dc05a875b0d9e 0x1aac0ae8217141e 0xc5439f81e1012e) (w 0x9a433c8319062e 0x2fc0f482808087 0x1f02058c8e3044e 0x2c446284a302aa)) (q (w 0xc5418d8043100e 0x42c0f0873f0cf2 0x14b414f81410bea 0x186413480970d56) (w 0x17c00d801501c6 0x10a423c401582ca 0x1d6c0aa88a10f62 0x25c3338b89016a)))))) (q (q (q (q (q (w 0x227c00a88a504d2 0x10e00d805f02ca 0x10dc4818529120d 0x2c610b8a0f04d2) (w 0x5c40c7834711cd 0xc6448581750a82 0x1cfc33c8a75062e 0x10c0ae80b103c2)) (q (w 0x5941348437002a 0x25c35580b50d9e 0x17c00d8217141e 0x240c5908906802b) (w 0x10e28382ac8037 0x52058c4cd0029 0x1dc28840e38b46 0x226440c80e31126))) (q (q (w 0x228c04b86bd059e 0x227c058887904d2 0x6441e4407780be 0xa7c03b83b918a6) (w 0x2c404b86bd10f2 0x5543dc4077802a 0x8840b88349068e 0x314c21b815f031e)) (q (w 0x161c49e831704d2 0x85c50780970d7a 0x2c427f82430482 0x38e03b82cd07da) (w 0xc240e583a90661 0x98432e854b003a 0x1fcc2aa84810156 0x205444188890f32)))) (q (q (q (w 0x644629819712fa 0x16d402f829f13ea 0x1af416683ed002a 0x1d1c10b8783012e) (w 0x13fc1218241022e 0x5430c80e30b42 0x14a055c0770162 0x5cc47f40538932)) (q (w 0x2c4482888d00ee 0x2ac04b86bd0d56 0x1de00a85a100be 0x155a055c2610665) (w 0x90c05540e3970a 0xfb415e81c10406 0x1112055c0970d7a 0x2032085c1db0482))) (q (q (w 0xfb415e80ab064a 0x542da87990aa6 0x220c40a85f50c32 0x85c50787830322) (w 0x1dc04b86ab0216 0x17c4448879110e 0x2ae00a80b10b42 0x2a340f0819104c9)) (q (w 0x1e0c40c889f113a 0x9a421b81170e8e 0x237a0a0c217141e 0x306c1a48165868e) (w 0x6440c783170442 0x314c1f682bd02be 0x9a421b80970d7a 0x2c40a08217141e))))) (q (q (q (q (w 0x5d602f86190156 0xa9c12b83510091 0x62402580e5081e 0x71441987e301d2) (w 0x1aac14f819102e6 0x10dc04b86670d7a 0xb0c10b8a0f04d2 0x5c0b240498596)) (q (w 0xd440b8896f05e6 0x7843b986790632 0xb2402488fb105e 0x10dc0a08175058a) (w 0x1aac30c805f04d2 0x2ac10b8a0f012e 0x542d080b100ee 0x228c63081a8802f))) (q (q (w 0x262c49e82b080ef 0x2ae00b8879111a 0x2ac134818d00ed 0x1b3c14f84890162) (w 0x25c35e86ab016a 0x203203bc05f002e 0x1b3c0d082bd064e 0x2ae10b8783016a)) (q (w 0x2ac16282c908b1 0x221c44781910216 0x220c44488790f32 0x1aac00a85b5102a) (w 0x5c10b8783012e 0x187430540ab80be 0x6a454681410cf2 0x9a408b8747113e)))) (q (q (q (w 0x23ec024837081d3 0x2ac074818d120e 0x1af403b85f50162 0x17c00b80970d56) (w 0x5c2d08014802f 0x1ec40e68896802b 0x55409e4017913e 0xf82024c0ff06c6)) (q (w 0x30c1e7405f9642 0x1de081897b07a6 0xc00280310859 0x1f402382f08157) (w 0x5c44b786710346 0x62c18b83190d56 0xbcc05a80970326 0x21bc438846d048e))) (q (q (w 0x21ac43986bb10ea 0x54430885f1022 0x11e2d4855f07fe 0x2224481805f11f5) (w 0x57405a875b11da 0x11a02fc0970d56 0x2ac023407d801e 0x1dfc0ab81288157)) (q (w 0x14042a040b182fa 0x12ac60b40e98846 0x7c1988353066e 0xc6412f80e911fa) (w 0x78417f8773063a 0x112c13783e70162 0xc408684990426 0x2344cb85a900be))))))) (q (q (q (q (q (q (w 0x199c35580b50efa 0x157c10b8783012e 0x11c07f880b023e 0x3a202fc07d0156) (w 0x388c482877304be 0x2ac02f888d1212 0x1f407f880b023e 0x16a42af80970d56)) (q (w 0x97c3b94047808e 0x25ec02fc3d3023e 0x17c0a8407d8206 0x1b404582e280bf) (w 0x36406885088157 0x17cc29e84db024e 0x2344cb86850636 0x1f3a058c0b50d9e))) (q (q (w 0x168c02340d182ae 0x1f0c122814e808f 0xfa4341410b9c46 0x175c2fb83d10866) (w 0xbd43988757030a 0x1aac50783590cba 0xc6416c86cf0eb6 0x2d404b8217062e)) (q (w 0x49e1238b5b0846 0x108c35583170a19 0x4a6123809716b6 0x11a09ec1550a0d) (w 0x2cc13940478b5a 0x642ea85d712ca 0x14e42ee849103c6 0xfd45ef854102de)))) (q (q (q (w 0x30142b381870392 0x2344cb83ff0aa2 0x283c3c180970d56 0x662af8047042e) (w 0x223c0c1870f1279 0x16a444487990032 0xb0c05a82db0eb6 0x222c443817d048e)) (q (w 0x5440a885f10f2 0x9b443440198abe 0x1aec438824705e6 0x157c00a886110e6) (w 0x3c41ae87d28167 0x1f402f810d01ae 0x1c2c012889f0156 0x157c04b86ab011a))) (q (q (w 0x1dc0864141808e 0x177417a806d00ca 0x61c1fa854102de 0x108c5ad82c3180a) (w 0x1aac0598551004a 0x1de023855f012e 0xb0c2b283851445 0x81c0db83e50602)) (q (w 0x240c00f83310536 0x23c447e88e31c4a 0x1d1c0a0815d00ee 0x85c08b86ab0f06) (w 0x2cc2af85f5012e 0x186402380190b52 0x38f40c9843a803f 0x1504094842111ce))))) (q (q (q (q (w 0x25c355870b1642 0x1de04689970ea2 0x238c4858e5b03e9 0xd5401f83bb00ee) (w 0x43406b80f901e2 0x2ac0f0807d00be 0x1aac507815d0036 0x5404b82170282)) (q (w 0x16a405980250abe 0x6600f80470032 0x398c37882c30845 0x126c56684a08037) (w 0x342a00fc28f112e 0x192c161806d1736 0x16b400c40478846 0x17e28380708033))) (q (q (w 0x91c07c8047012d 0x662d18018808f 0x103203bc2450c95 0x6b203ec12f0362) (w 0x10e424a40ab8ab6 0x4140818a6514c6 0x1c6437d80191126 0x5443082df011a)) (q (w 0x1a6c27a8af68167 0xec4751861f0a66 0x2e0c059810d076e 0x124428c889f151a) (w 0xab437d87830e8e 0x23410b811706b6 0x224c49782df113a 0x6400a88991142)))) (q (q (q (w 0x12a406887ac8167 0x21d405a80870346 0x2cc00c801510e6 0x140d28d0481a3) (w 0x34606884bf001e 0x2ea415e84390959 0x8f4311877517a2 0x133c1d082f704aa)) (q (w 0x20442fa87071706 0x21c4034887310d6 0x186c367845d08ee 0x1d1c10b8a0f10be) (w 0x12fc00c8015022e 0x186c15686cf073e 0x1a442f80d1010e 0x6466e851910e2))) (q (q (w 0x21e00a80b310e6 0x43425f821f10dd 0x337428c8871010e 0x21e00c801510ca) (w 0x1fa424f81570f89 0x54c72041419202 0xa5c089829d1006 0xab4065884b0282)) (q (w 0x2d43ad8721019e 0x73a089c08d0df6 0x106c0f388c91096 0x29343da41658032) (w 0x2f4422b825502aa 0x1474131831b04a6 0xfb415e84810742 0xdd41ce82ab07aa)))))) (q (q (q (q (q (w 0x185424685dd0586 0x124422e85f10c1a 0x33c15686fb141e 0x299421c808d042e) (w 0x2244b681030032 0x61c3c780c512f6 0x2cc5328b010f2e 0x6428c80d10336)) (q (w 0x12fc0438103020a 0xadc01d8c04818b 0x2fe40b7c2e701e2 0xab42488cbf1096) (w 0x5c20b9c019019e 0xfbc12582bd036e 0x1f5c05f862306a6 0x352c0fd8157197e))) (q (q (w 0x109421081650aa2 0x2304289817312da 0x21f4461881f117a 0x21c25f819b0166) (w 0x85c3c180b50d9e 0x6428c80c5021a 0xf043ed416581a2 0x15440b78e5f00ae)) (q (w 0x124420d810d097e 0xae4128828880af 0x15c08981410882 0x2f3c27780cb092e) (w 0x59420d804d06b6 0x85c390875b0f06 0x31408684bf016a 0x34405980190a32)))) (q (q (q (w 0x69c3c74057810e 0x6408281031766 0x3c472d83928167 0x61c5d980c581ae) (w 0x246c28c89030552 0x43400c88c511fa 0x21c02b806f0166 0x2a542194057897e)) (q (w 0x1a4043c2470846 0x15c66e821d10ea 0x5443988610032 0x374c2548c2c80d3) (w 0x224c27988a306b6 0x1a4081801900ae 0x1d7427282948167 0x123424883d909f6))) (q (q (w 0x2d6c72385730872 0x97c10b8a0f0f06 0x2d43ad85590c8a 0x25c355815d048e) (w 0x108c16182bf030e 0x14fc55240d18206 0x2e6c13d817b01a2 0x192c15f806d12f6)) (q (w 0x108c04b82c30c8a 0x91c03481030032 0x374a059c0570166 0x224c2798bcf027a) (w 0x16c4cb80690206 0x2a92068c01900ae 0x4160bd81030ae6 0xf741d681311311))))) (q (q (q (q (w 0x7fc082852d1cc6 0x61c061854104f6 0x1b415f82bb12f6 0x2d6c325815d0586) (w 0x1aac06882470846 0x6402b80b5012e 0x2cc2fa80690206 0x644c7887c8167)) (q (w 0x34632583f28187 0xadc15f803b03d5 0x126c3e982e701e2 0x224c1ad838d0922) (w 0x2cc08680690032 0x1cc28d883c8077 0x2cc086801900ae 0xc6435f40738076))) (q (q (w 0x6fc142887f0936 0x2d6c1ad821d0866 0x54039841b0846 0xec12380b3021a) (w 0x784093407380ae 0x231c40f88bd0252 0x41600c801510fa 0x91c10e883b0815)) (q (w 0x14b408281138836 0x1ce01d805700e6 0x3c40aa8ccf0429 0x301415d81c901ae) (w 0x154406a827b0ace 0x16c43e83eb1312 0x2d6c21182c30032 0xb72082c10d00ae)))) (q (q (q (w 0x102c1d885490d82 0x106c1ad84330196 0x108c5ad828509be 0x91c05a875b0ab2) (w 0x169c0618388824f 0x21f408283190a5a 0xa142ac815d024e 0x2d6c4cb875b0d56)) (q (w 0x16c05a80970846 0xec12380730bea 0x15c00a80b3021a 0x3a01dc0690032) (w 0xec0378bb3192e 0x192a039c0690206 0x40c0368c0718aa 0x3dc05888068167))) (q (q (w 0x1bc4059897b0262 0x20dc03480731512 0x1bc44588a111e2 0x6402b803b012e) (w 0x258415987e480e7 0x25b4450815502ae 0x1b3c039810d0896 0x6444589090c36)) (q (w 0x325c1e740738076 0x1bc0818bb300ae 0xc8a061c0690076 0x13c22380a3132e) (w 0x25ec4b0895d023e 0x8fc52f8c0702aa 0x13e081806f1142 0x23144b683b501a1)))))))) (q (q (q (q (q (q (w 0x1c6425382f881a3 0x1bb42238b8d00f2 0x2584403895d023e 0x344603815512f6) (w 0xdec3f28981009e 0x238c55283750292 0x30c5448bb70de2 0x15c0818bb3030e)) (q (w 0x222c45088f1106e 0xec00c88c500de 0x198a027c06900e6 0x258408f89190ba6) (w 0x5541b185391cb6 0x2ecc1e7818702ae 0x246c72987c1018a 0x2314037888b11fa))) (q (q (w 0x1e0c02d870b0df6 0x1ce00c810d042e 0x5540a980df07bd 0x1cc47180b1100e) (w 0x228444588c5009e 0x1a401d883711e2 0x208201dc01900ae 0x2eca027c82907ee)) (q (w 0x15d4552878f005e 0x225a02bc0190206 0x2f415f405f80be 0x1a617384b506d6) (w 0x29b4217824105a5 0x1e62d0803a80e7 0x112a05ec4cd0075 0x230c3df80c3883a)))) (q (q (q (w 0x1aec60840c5920a 0x8ac523859f10e2 0xec00a886510de 0x399408540d18032) (w 0x241206fc0191146 0xec2cf805109da 0x16c38c8057021a 0x12606880490032)) (q (w 0x272028c59f0075 0x4b43da405b8032 0x12cc6b140f78fae 0x4140a980f6820b) (w 0x1264225820500b6 0x1aac024805101be 0x34402b810d012e 0xec2d08019017a))) (q (q (w 0x1f4c06687b08093 0x1f8202dc0191126 0x3363eb87a31656 0x1f5c3ed83f70fc1) (w 0x23e047808c81a3 0x15dc1f2838505b5 0x21c435d860b0aca 0x188c039859f0e0e)) (q (w 0x291c0a987cf0432 0x2d411586cf0e42 0x217c43085f50b6a 0xec024886b1022) (w 0x2f400a801910ca 0xf3a039c03b0b42 0x35401d81030b42 0x10f411d40df8032))))) (q (q (q (q (w 0x11fc213863307ce 0x1ed405f80cf17a6 0x1b3c43e88bd197e 0x1c8402d808d0e16) (w 0x3de0868019016a 0x332082c7930799 0x41403a841d0196 0x1c8409f815501ee)) (q (w 0x6411586f9016a 0x3541e780d7021a 0x54c2d080df0032 0x32e05e80730076) (w 0x36c26b82af03b1 0x8643118245084e 0x3dc45d80bf019e 0x207c65f87d70f6a))) (q (q (w 0x25c35586cf10fa 0x43405a872100b6 0x6410b8a0f0776 0x1e4c14587b8819f) (w 0x1d403b40db8f7a 0x16c067807781b6 0x2d404b810d0e42 0x5440a9811f00ae)) (q (w 0x5542308475030e 0x32c0088a8901fe 0x4fc05e807301aa 0x2c445d405b8032) (w 0x32e103880480e7 0x21ac40880b110d1 0x218442f805b0fe2 0x1cc3fc4015802a)))) (q (q (q (w 0x1ce00c887d103e 0x184426482930acd 0xa62058c03b1256 0x641158a4705fa) (w 0x1ffc0658802819f 0x291c05a86cf0a7a 0xdf422b40cb8456 0x35c04740df9006)) (q (w 0x6405882bf0922 0x32c730847081ef 0xec2da82c305ce 0xeec039804d0bea) (w 0x8ac4a38217141e 0x97c3b4403b821a 0x37c06b831b0576 0x12440c38471011e))) (q (q (w 0x25c33380b101ee 0x18640c140198032 0x64161803b07da 0x15c1dd810d00e6) (w 0x85c5078051019e 0x5402480bd00b6 0x66138801580f2 0x5201dc2750029)) (q (w 0x7c400a4049866a 0x15e0fb801480a3 0x5202dc13b0029 0x4cc00a4073860a) (w 0x2c609c801480f3 0x5205ec30d0029 0xc3c00a40cb8622 0x37e19d8014819f)))))) (q (q (q (q (w 0x5207bc3130029 0x7b400a41058616 0x43613b80148217 0x52093c1ef0029) (w 0xc1c00a41298672 0x4c64e88014825b 0x52099c3210029 0x2f2400a4139871e)) (q (w 0x4f661880148277 0x5209fc4730029 0x324400a41418a9a 0x5761df80148293) (w 0x520b2c9fd0029 0x153c00a416f97f6 0x5ce2b7801482e3 0x520bac34f0029))) (q (q (w 0x15b400a412b8256 0x60e502801482fb 0x52031c0630029 0x4dc00a40d381a6) (w 0x6165e38014826f 0x520c4c4f90029 0x2f6400a418b8ae2 0x63e69c8014831b)) (q (w 0x520c9cb2d0029 0x99c00a4195966e 0x68627380148337 0x520d1c3f10029) (w 0x26c00a41a58d62 0x2be05780148137 0x520d3cd190029 0x1d7c00a41a9865e)))) (q (q (q (w 0x59e0b38014835b 0x5201cc0390029 0x2e5400a41b18452 0x6de3a480148367) (w 0x520ddc20f0029 0x8400a41c99b9a 0x3b607680148043 0x520e5cc1d0029)) (q (w 0x21400a41cd8afa 0x73e1a58014810b 0x520e8ce830029 0x18400a41d9869a) (w 0x776623801480c3 0x520efc72f0029 0x86c40340158222 0x20dc47888a11216))) (q (w 0x78609480148223 0x676172819d02cd 0x796437834310ed 0x2192090ccdd0241) (w 0x79e4378869014e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,74962256289203565623779375),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1117024664419754118),(10,9334876754598251790471),(11,8633724813569472069680),(12,12282405043),(13,594281041075231209185006329903),(15,12987642803724682453056),(16,117661637206151),(18,136903090692231),(21,1080943079768653871),(22,106394770402106484542537815),(24,118211393020039),(25,579418808837617502599097942063),(28,136901480046743),(29,12148170899),(30,139104395567159),(33,10469638208),(34,468430992672481327),(35,824239553497276463),(36,16980091061),(37,14362787926),(38,1612415116274950179),(39,846813251937981101379456524310),(40,15772000427),(41,1139477232017219640),(43,15771984011),(44,13651644583316071907378),(45,1269899),(47,85767745962010),(48,136901479989383),(49,136349844815992),(50,1053968764427231282),(51,8486430115491096485913),(52,616566985831221806749401137199),(55,16107331696),(56,50583642497050),(57,12685041819),(59,71949130679199410599382389820452511791),(60,1286299),(61,806229005225246854),(62,6775072593529606585026371066912782),(64,7822351843439678726283),(66,1761326),(67,9187451388354644942895),(68,9731956782),(70,428),(71,1035941169899167766),(72,1117019163707261062),(73,9597673518),(75,432),(76,7600707155339020124207),(77,1053945678844493871),(78,70730646913613292733202479),(83,13355924651156800397354),(85,9187519004480523280431),(86,8486186877129209618487),(87,131953677172782),(88,1269907),(89,1072128617503240386513985871919),(90,413),(91,134700644655253),(94,12617924778),(95,753752),(96,14161666199),(97,66526292598801),(98,9150639016132104503383),(101,12617859226),(102,827013467078005049492532035598),(103,12617924762),(104,103371644007149792791822358),(105,9334876746350840594566),(106,927842139089559599),(108,6107562013),(109,8486186900220430376976),(110,109417084915129658791018560),(111,16980091037),(112,9150269673679834505239),(113,2434166482744992814041768730624034),(115,579425459220892948674533580814),(116,747771098652333547635289219114),(118,118209782005824),(122,1121523313090437255),(123,11946770586),(130,103366039781530),(131,963870386017198219),(132,13356478650536889417770),(133,11611234350),(134,12282388627),(135,2028456387322359838346022978994186),(136,1135039057962598426),(137,9150094023398225616943),(139,416),(141,1585399020699648088),(144,1135039061318615094),(145,35738154885145),(146,1053959974373818394),(147,11611234443),(148,16980091053),(149,846777345595457582),(150,12684976283),(151,1360113478899384334),(152,10402971738),(153,128657021624367),(154,1053955568341352474),(155,10402971676),(156,139103993299117),(157,139104932823221),(158,100065961099318),(159,9335106441476708581423),(160,10402971712),(161,1585335795895197775),(162,75264635254997320633229446),(163,276878198151845932704339443063459993365985138363875334),(164,10268860558),(167,1360113478899417102),(172,12618257541393275084825),(174,100617327837352),(177,12987588809460307656816),(178,118209782071430),(179,136901547188390),(180,94018043199622),(181,98416089710726),(182,1917155),(183,139100369076378),(184,103365704048686),(185,56826339641450343987003438),(186,1035946124077326383),(187,55497297290311987246705503494408912910),(188,175926223011888),(190,76473191860486407596326959),(192,127248593063318985183256598),(193,12349530259),(194,1135006074090520730),(196,131951798304880),(197,1053940179675463727),(198,118209782268051),(199,103366509641898),(201,103366308298922),(202,15772041355),(203,1396146674501730326),(204,103916131229862),(205,968375087236604039),(206,136901479964718),(207,1139540462124204220),(208,9335106444225487724591),(209,139100503212171),(210,16979935389),(211,12617703571),(212,129204831338635),(214,15772123275),(215,1035920284480225327),(216,103364428980366),(217,100066967896210),(218,74957865437135686240755776),(219,16980000925),(220,626472924402940925382088851629),(221,139100436144298),(224,1396146674501828646),(225,819738700904136727),(226,1396146124410372118),(227,104577839262751614202019866),(228,139104395952301),(229,12148097178),(230,94018043166766),(231,12214951982),(232,100617327558790),(233,1837523629656104985),(236,1121496924073320583),(238,824252201505603735),(239,139099832139930),(240,9334903782243329966215),(242,76170812957712806169722922),(243,109416273105239432682192938),(245,138554572914752),(249,1441220604597829661),(252,1053936882281431087),(254,69520835506133846121111594),(256,64985334342549956213530671),(258,113260167823448),(262,1139531664219070610),(267,420),(269,4612136414126534795290),(270,544997682688041007),(274,9298212941231439978587),(277,424),(278,1823976541990764550),(279,1841990940500246534),(280,97318255845422),(281,299611716047163172816595140614),(282,94019452526638),(283,80273946320960),(292,1121523313157791913),(293,1824012830304206920),(302,8154397743114857177230),(316,100067639189650),(318,8486430116044812189743),(321,74962256307231159883858007),(323,1116992773347090480),(325,463920795304517711),(326,1585405616963846160),(327,16912154688),(336,1558295504688332826),(338,68727060684829),(340,58830784872486),(342,753744),(350,4362534960),(360,1139514067938369561),(363,4464571487981392289870),(365,4362567728),(372,1121498023584948377),(374,4612167953620597448730),(375,16912711773),(377,26391433527334),(379,297135835857889432578000748568),(399,1080992568866095151),(404,6107537434),(405,62476170250782487533876831007606669346),(414,544997683157803063),(415,136349911539792),(416,11142482000992471924750),(417,563012083009773610),(418,12987588791868121546806),(427,12684107824),(429,7584022607),(431,2028466289331000243447085521903638),(433,84672462856327),(434,50583642456090),(435,9150580474289180573846),(436,1035949424760234190),(437,9187564034427402395801),(439,76473745650164371493085388),(441,76473745650166570851860680),(443,121509860958346),(451,9150665973954368774199),(454,1117024662808354880),(458,8634112172063411666958),(469,139103053611165),(471,34155438284886500071055374),(473,4381532852081048213366829793575056),(474,8855364976076176875535),(475,1035945575864393792),(476,136351656902713),(477,24832032869),(478,98968060395688),(482,16617195866965004757603847772827697158),(488,13577312604388730609711),(489,8486326530504804843567),(493,1116992772810154000),(495,1080943079768686639),(497,5302231054),(502,4362567736),(508,9335151511563211866284),(510,98967590625448),(513,409870998746382351),(516,116562259992721),(517,297139765346391501691985199138),(520,264950301936689651470370619406),(523,11142914320168420458531),(529,62126769504303),(533,68727262249052),(536,1441214007528095791),(538,1558296054712688666),(549,8120885328),(552,968354193495605302),(553,131955220480029),(554,74962256181103973448032303),(559,9298194926832661831741),(562,193521630543889),(563,193522435842136),(565,50033685356566),(566,9150666024530427215919),(567,76171514195260712118812839),(574,72544035498868365467181078),(577,80273945772048),(578,8486470663288825004182),(579,12987588791867315814454),(590,247613398103517339262421909510),(599,2515283741154743727621145616498722),(604,12415672368),(605,11806479219254303776797),(606,828762946549137454),(607,1892398),(608,1360178899908419598),(609,1139547609352282265),(610,58491143576037157435588129696873046055),(611,9187564044321865908271),(612,8486331036855090610223),(613,1558296054712647754),(614,1974318),(616,1558295504352788506),(622,11437274089914821189654),(623,226506979254320),(628,1040449721490096263),(629,12987624852554332733527),(632,127008022610055),(633,72543482204653439783796750),(634,58830784421895),(637,1080990368231374936),(638,193522167308361),(639,66524816007216),(641,3948067150369521066031),(643,10469744704),(644,23623073880),(645,23623073872),(647,1540348726210986006),(650,9335169510015715664027),(652,1925166),(659,264949393581933302088236072966),(661,166029410197518),(663,9150666042132076609590),(669,1121523315305283751),(672,11142342363015744405542),(675,10268393488),(680,9335174029561080242357),(684,202317723639856),(687,1695790),(692,131957033476281),(700,84672664100910),(707,35737886384145),(709,104580717400733504317603866),(711,4169432579004432842799),(737,1657386792527724592),(738,1657386792259289136),(748,396364601333694486),(758,9335174029561348718773),(760,24830951459),(783,1053968761340035110),(792,1585329197348937757),(798,1117019163707097152),(800,108207494967663784039546927),(803,463901001343385614),(805,130872972157190267312922638),(808,11806425149669825175577),(818,100953940049993599566864398),(825,3514641),(830,96723215973965195295293487),(832,96723363809133160428929071),(852,116010692018355),(853,3547439),(857,13651072556336153288754),(858,9187559539076192723097),(862,3547447),(865,9150404801458388541468),(869,76171514195260712118722727),(872,463901001410535438),(876,3547457),(878,108203325476540737525309487),(879,12987624852546682282001),(880,8486470661088258179206),(882,80273610948709),(884,1035908187906162790),(885,100615448510550),(888,1080944184179867760),(893,3514703),(894,12987642871350889218192),(896,702641815480746012),(901,3514711),(908,3514715),(917,1053922586415644778),(931,3416427),(936,1585405617500774480),(944,1116993322700849286),(950,111834272426525270594928690),(951,103911432658991),(961,3449191),(966,1135044010865787060),(967,8486470661086043586694),(978,85771571404816),(997,684627416971264024),(1000,1117024661197946937),(1029,113809789468807),(1035,118211392782471),(1037,80273610948672),(1040,927821796849270862),(1044,80273610948698),(1109,104581381609634144050708506),(1127,83571004612672),(1148,1139544860371943580),(1166,118761685925959),(1171,1117024659184681049),(1173,1121528812863414441),(1174,3383599),(1175,131955220422720),(1197,1441214007528063023),(1198,131951865233501),(1202,193521630511121),(1204,9298086840439994327101),(1206,131955220938833),(1213,118209782169742),(1214,11437526296992653131814),(1217,139104596893867),(1222,963850593868234838),(1225,83568923975735),(1227,3514721),(1228,4169378535259148582959),(1234,8486322008206566809616),(1235,1134987379708313724),(1236,3481903),(1263,3383631),(1276,9298212941231439749181),(1287,3449203),(1288,1035927975893524519),(1292,14228807835),(1296,824243403734728790),(1309,13208332681418425950255),(1315,3481963),(1323,118211392749703),(1339,193521630511183),(1340,127558852591782),(1347,129758144315562),(1350,128658296299584),(1353,136903694680169),(1362,118210788769938),(1365,35737819283481),(1382,1585335795895197713),(1389,118761685926023),(1391,9335174029561080512725),(1399,1080992019110232231),(1401,1139547061341618381),(1418,1121523315305160857),(1432,1540281106246066246),(1440,16617195862012337906097615151594356742),(1443,702641815480746077),(1447,544997681681326127),(1453,62126769537071),(1485,101167351947411),(1486,14429577351),(1489,12765628834750780792858),(1503,1040450275608289415),(1504,1139544861915447469),(1511,193521630543951),(1513,1540281106246066198),(1519,1121523865061089449),(1539,968374534997680271),(1549,122105197422654854925770786),(1566,134702389682322),(1572,98416425255046),(1578,131951059410991),(1596,968374534997622918),(1614,118211594363033),(1621,6789090952341407989849),(1626,136349643120727),(1627,136353804386393),(1631,963883580156223566),(1634,1053925882802675799),(1655,108202698242195238399959087),(1674,1117027412192166038),(1702,8486430115490425069607),(1709,9150620988537844391975),(1741,9187577559522083152025),(1769,927820692370874383),(1792,9298240005716868702286),(1807,13208350699117684908079),(1812,76473745668169972097417368),(1813,76473745533047689356681368),(1833,827016490278240978391219429393),(1837,1080981568514555993),(1841,1040432681274458250),(1843,113809789468811),(1853,100949475365900790123339790),(1864,1117024663345430617),(1865,136347495669789)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2511130 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x7a6229835b0ff1 0x7b62458adf1431 0x7be29185210855 0x234a0f8c26b045d) (w 0x30c46540c5818a 0x732061c8bb0f72 0x5c20fac10b03b2 0x1c2006c00d0252)) (q (w 0xa2c462417189b6 0x126419e838709f6 0x1334141852f071a 0x157c04285190096) (w 0x7ee26d8ba283ef 0x5420ffc0eb0399 0x80e04880ff0126 0x232c45c81fb0ff5))) (q (q (w 0x5c43fc420791a6 0x133405741719176 0x81c19f81710836 0x1e428c808d0e32) (w 0x157c0428203023e 0x51408e41f783ee 0x2ee05d844d08d2 0x142c08482530f49)) (q (w 0x1bc4b680e70b8a 0x4640ea85430ac2 0x1b40b783fd0192 0xba40eb815302a2) (w 0x17746cd896c8193 0x1941fe80e78cca 0x32412f803b0eda 0x8d411882e90176)))) (q (q (q (w 0x7dc042810b039a 0xee0a8808900da 0xef43b680e700c9 0x3dc0e581bb04be) (w 0x54c10284910076 0x1d6c390804b03ee 0x291c04686fb016a 0x146410b8a0f0456)) (q (w 0x22403680850abe 0x126c033403b82a2 0x1b404480cc80cf 0x23437d81510076) (w 0x214025855f00ce 0x3440ff80f68077 0x73c01d80d71892 0x157c033808d0e16))) (q (q (w 0x224a01dc0850096 0x13344b640bb872a 0x3340a982ef055a 0x1bec0a8806d0112) (w 0x12c2af8067011a 0x1ba201dc03b010a 0x7340d9404f809e 0xec06b80d101d6)) (q (w 0x234385804b00ce 0x34201dc55f010a 0x54406b808980ce 0xec38580930af2) (w 0x214025855f011a 0x4c45a384348077 0x2c402d8079023e 0xdc65582048193))))) (q (q (q (q (w 0x1f6a01bc15705d2 0x3360b187c70c62 0xfe400380b7006e 0x2d439080790bda) (w 0x3bc0444037825a 0x133401b40b781ae 0x1e408f81710216 0x1c6406480b700ce)) (q (w 0x214025808d0e16 0x94c1ab8192806f 0x134c3d2895d0276 0x332068c96d055a) (w 0x2d439080d102ae 0x7dc09a8037099a 0x19c03c811f02e2 0x12c01d855f0a32))) (q (q (w 0x151c3ed4037810a 0xab403880cd883a 0x5c4033803705de 0xec03c811f0096) (w 0x74201bc0850abe 0x7d406580f703c2 0x68c2668551001a 0x360fb8037033a)) (q (w 0x120c0fa81dd02a1 0xb0c129818302ce 0x133405783ed05b6 0x4ac08581d88077) (w 0x37401d83150196 0x157c1158a47099a 0x3401b81f70a32 0xee0c184bc801b)))) (q (q (q (w 0x24c057c0c91319 0x1c6418a823f02e6 0x49404683ed057a 0x47c04285190abe) (w 0x7d416180b100b6 0x3402d80b10076 0x21ca006c1f7006e 0x21c201bc87103ca)) (q (w 0x39ec3d8403b83ce 0x1f5a042c89d1126 0x892049c9690246 0x37603882a10796) (w 0x225c3fa82ed1149 0x33a073c89f1126 0x13c37540eb862a 0xef2027c0d701fe))) (q (q (w 0x42607b81bb0396 0x32085c4911239 0x1314508400d897e 0x218436e889e8233) (w 0x70208ec89d1146 0x149a095c261058a 0xaa42a481c50706 0x227c32081910686)) (q (w 0x4b644e8899114a 0x38a09dc2eb06d5 0x1b4432381bd03b6 0x5160c882f281c7) (w 0x53e11589a9029d 0x12bc154416f80da 0x58420b881882e7 0xaf40df81468307)))))) (q (q (q (q (q (w 0x283c27a822309fe 0x76c10b87831c3e 0x1af40c8812b02e6 0x741164147812e) (w 0xb344be819704d6 0x4bc1238c1b01c6 0x1af4355812b028e 0xe9c0b981e3012e)) (q (w 0xaa410b87831c3e 0x277c03e401d8322 0x163c3678543125a 0x92203ec24712b6) (w 0xddc54340e385ca 0x18402881390b26 0x14602881de8257 0x2f7c0b3856315dd))) (q (q (w 0x14ec0b3412f85ca 0x29dc03e84910586 0x14fc24741398836 0x3f607e8133031a) (w 0x51e0d5839914f1 0xb0c35584c102cd 0x91c09c807d0e5a 0x12602485ec80fb)) (q (w 0x147c29083d111e1 0x59c36581ae8273 0x63600684230586 0x131c0d7817b0f19) (w 0x69c074419d82ce 0xc5405e81d702d2 0x2f60e8800d16b6 0x132a010c0310041)))) (q (q (q (w 0x43c5a0817707ce 0xb9c0b3403186fe 0x43e0b481b281d3 0x208406c841b0311) (w 0x7a20bbc131026e 0x3124354848b0922 0x2f3a0d3c00d027e 0x2d6c0d5c8930a0e)) (q (w 0x2413c80cf062a 0x340468997034e 0x48a0d3c5a70092 0x1f94439827901d6) (w 0xd8a075c06f1142 0x3ac0d381af8202 0x5da0ddc5a70092 0x5340588aa50732))) (q (q (w 0x53602581bb00b6 0x5de07e84e918f1 0xb0c5108b9b1cc5 0x136c03e899900da) (w 0x225446587fb0836 0x1bac0bb88b911aa 0x169c00680e30346 0x5dc0ab814c82ef)) (q (w 0x1bc5ad84f2829b 0x31c03680cf062a 0x31e07d848502a2 0x6a406381af021d) (w 0x19443e54177801a 0x16c09e81410312 0x7a408d41bb8162 0x6ec08081ed0922))))) (q (q (q (q (w 0x25c36c808d132e 0xc7c0bb81570237 0x5540a6800d0096 0x18240948bc082ef) (w 0x5940cd81ed00c2 0x5d40818c0712f6 0xd6c248808682cb 0x235444a841b010f)) (q (w 0x5dc18f81651172 0x5360068155029a 0x169c02481a701d5 0x26402a810882cb) (w 0x3cc25a8151162a 0x12c0a6800d02ca 0x1413c813e8213 0x3408481658006))) (q (q (w 0x4da084c5a70092 0x13c406cc13101b2 0xfec31741378162 0x9e405c814b06e6) (w 0x4240db80df0756 0x3402580ab026e 0x1240b6814d12da 0x3d40ad40ab8b4e)) (q (w 0x169c00681a102fa 0x1f205cc0e30346 0x235444a87b700ea 0x398a03ac96d1172) (w 0x31e40a38bbf0ad2 0x38c0d1807501fa 0x53400685a70156 0x1f606381b280eb)))) (q (q (q (w 0x46c08084b503d9 0x75c0d2807d01b2 0x25b462a804b03fa 0x15c5ce816880fb) (w 0x1ad44bd815b034a 0x15e006831f04fa 0x22e446a80871129 0x15c03c815a810f)) (q (w 0x1d403e80870d6a 0x15e006814d12da 0x55c03f810702a1 0x1f6006817d00eb) (w 0x53c18a81d70325 0x1b40d5824716b6 0x1bc09f8c4902a2 0x265c006807d0012))) (q (q (w 0x340b28155011a 0x33140fd87c68157 0x7a43288993197e 0x162c0ab81630846) (w 0x554055811f026a 0x265c38c8477001a 0x2ae04b86d9011a 0xc540a783df1ba5)) (q (w 0x9e40d980cf03ae 0x26403d40fd98aa 0x4fc002807b801a 0x42600680fd0012) (w 0x53c1da840b02e1 0xf7c18a819303ae 0x42408f8079026a 0x60c0558c5512da))))))) (q (q (q (q (q (q (w 0x46e00680970d56 0x4fc0be803906c5 0x58a09bc00d0342 0x398c07a82c312b6) (w 0x47c05880c9026a 0x11dc0068155026e 0x3d607181a30b4e 0xe40eb816f02a1)) (q (w 0x3405c813f034a 0x2e607181a30b4e 0x2c409a84b91cc5 0x3d462a80b9023e) (w 0x1b6408d80e30346 0x23404b8719132e 0x3429685a70092 0x176205cc0570bea))) (q (q (w 0x1f4c0e1892f0936 0xd8a07ac477076e 0x234385810f016e 0x6c40eb816e816f) (w 0x4d618a811b8196 0x1bc0d582470862 0x25c4cb86d9016e 0x15c00681a9011a)) (q (w 0x2aa09bc1550172 0x1f1a055c0570092 0x353450880670806 0x25c3558541029e) (w 0x38ac0c94147848e 0xc54161814703ae 0x58c07a84310846 0x25c4cb86d902ae)))) (q (q (q (w 0x2ac09b811f011a 0x15c23b800d02aa 0x5240ad40ab8172 0x1ec04c810f036e) (w 0x75c0fe4137801a 0x4dc00281478366 0x42209bc00d0352 0x315405c81370092)) (q (w 0x141a084c00d0156 0x7f415681d701a2 0x31544b6810900f2 0x2ae05c800d0156) (w 0x1bc2068c1ab1141 0xe40a84109817a 0x42209bc19500fe 0x1aac06880bd00de))) (q (q (w 0x2f60468097132e 0x4dc05e80ff06c5 0x3405c80ab063e 0x4ac064410982aa) (w 0x32602d808d0e32 0x34205ec0d30179 0x6b418a80df07be 0xc7c0468997017a)) (q (w 0x14403040bd801a 0xc7c0648109017a 0x3402b80b90156 0x1bc425d870080a3) (w 0x106c3f24057934e 0x48415680930596 0x1b640f582ef0d02 0x1440068157012e))))) (q (q (q (q (w 0xa94452409382aa 0x5fc0fc40ab9126 0x62c0d982790173 0x170c2058e00817b) (w 0x1d6c1da8dd302be 0x315405a814f05e6 0x1ec0c540c992da 0x75c06440d3801a)) (q (w 0x17d406980090366 0x169c049852d00a2 0x2e407e40c9801a 0x32400180050366) (w 0x24e00680930b4e 0x2e6123813516b5 0x55c063804b01ea 0x2dc02540c780de))) (q (q (w 0x6a4063810f035e 0x3205bc093001a 0x2de04980b7063e 0x269c41081430de1) (w 0x2403d40c79052 0x7f40eb81b301ee 0x3405b8c550126 0x1462a814680f7)) (q (w 0x3404980b700f6 0x2d6c5e7896880f7 0x7ac0468111132e 0x24e08f807905de) (w 0x1ee028800d00f6 0x192c059824700dd 0x2282059c06d0206 0x25ec03680b309e6)))) (q (q (q (w 0x206a059c0970206 0x58a00dc00d0036 0x6640c381eb0a82 0x3dc067818503ae) (w 0x1fc0a881570072 0x49c0ae40b782aa 0x5e418a80cb019e 0x265c05b8c5503d6)) (q (w 0x25c35586d9011a 0x144071801b0166 0x1fd200dc00d00f6 0xaec16186810156) (w 0x43403780f901aa 0x2de11b88a08157 0x54462a806d0c96 0x2ac00d80ff06c6))) (q (q (w 0x14400680970db2 0x5ec264401b80f6 0xb0c01c816708de 0x55403f868102a2) (w 0x21c0c68e528193 0x31c064896d051a 0x265c37d80b303d6 0x25c36c80ab011a)) (q (w 0x34028807b0036 0x225404288a0810f 0xd8c0368c550c96 0x1bec04380ff02a2) (w 0x6c04680970166 0x144049807b001a 0x2b3444b401b801a 0x14604689970f62)))))) (q (q (q (q (q (w 0x28ea03dc5ad0035 0xdd444e8861151a 0x56c075808116b6 0x341b780f306da) (w 0x1e0c00d8e670092 0x1192040c07b042e 0xf7c3d888a10a0e 0x33c18a808100fa)) (q (w 0x23413c8997036e 0x5f40d9804900ba 0x17600d800d0b52 0x187c060810b051d) (w 0x206c0c88e670352 0x1f1a03ec89d10c2 0xb2c3f487e50976 0x46417940818d02))) (q (q (w 0xdc040815518aa 0x399c0d481d701e6 0x265c006810f0366 0x21604b86d9011a) (w 0x21e0b4816b0209 0x6c006808500f9 0x5a03ec05d00f6 0x206c0d4807518aa)) (q (w 0x15a00bc8a1114a 0x11202bc15500ea 0xbbc28984871526 0x4540a9845f13f2) (w 0x21c73381a9020e 0xf7c01583150586 0x25c4cb86d900ae 0x17403e8017011a)))) (q (q (q (w 0x5e03d801b001a 0x117400980410939 0x2594050809f075e 0x269426f842908ca) (w 0x1d6c0b083410ab2 0x53c33989970d56 0x31540468097016a 0x3ec0a8806d0116)) (q (w 0x162009c06f014a 0x22c62a811b0ede 0x312410b8151141e 0x342d4813f04be) (w 0x4b2020c06f0012 0x1440ab85a90386 0x1af403788a510c2 0x2e410b8783012e))) (q (q (w 0x34009804b0082 0x5c037807b0036 0x1f4c0ac81968027 0x1af4046870b0386) (w 0x9e200bc861012e 0x1062d4818b0092 0x22744308191002d 0xde2d48036802f)) (q (w 0x315401581450159 0x5c01b808102aa 0x25c36c81b303ae 0x205c077804b0082) (w 0x4c00180051016 0x4e00d800d00f6 0x2fc21f8aab05ed 0xca4123842500e2))))) (q (q (q (q (w 0x3643728b4706ca 0x4f409881410312 0x2c403c805b023e 0xde0808a56802f) (w 0x18bc019802304b9 0x64c2f582110812 0xc541618e290136 0x55c0b18b5b0846)) (q (w 0x25403c805b001a 0x16a40248279006e 0xa8c24340238162 0x177417984d300ca) (w 0x8444c181d70c5e 0xac18a809b0326 0x17c0118c5507be 0x16b413c808d132e))) (q (q (w 0x1e408f85a90092 0x5c01b804b0162 0x6c009800d0bea 0x239c19687fc8047) (w 0x44402f807116b6 0xdc025802305de 0x5c03c811f0036 0x4e00685f50026)) (q (w 0x399c63c85ad02e9 0x5e012800d0206 0x58c18a8b5b0a1d 0x4bc0db80cf0922) (w 0x265c06b80f10072 0x23473381a30e16 0x16a42d681a102fa 0x4c00b8025001a)))) (q (q (q (w 0x7c45240238036 0x41200fc8951142 0x61c15a854103ae 0xb0c04381671cce) (w 0x2d6c2118047062a 0x25c3558025001a 0x119c0788e5a8067 0x1bc448588e31cce)) (q (w 0x265c00f803300de 0x8c0128017011a 0x263200bc0130036 0x4c45a38c7900e2) (w 0x47c02d80790162 0x6c0098025002e 0xd6c0a988ce8027 0x224c45080d11146))) (q (q (w 0x14b40898454802f 0x55c493401b8002 0x3154120832b003f 0x1f4448484fd057a) (w 0x422a852d0036 0x1df40468997002e 0x25c3558183016a 0x522000c00d0026)) (q (w 0x5e00481570132 0x1e0c2d485ad0239 0x4009800d042e 0x108c23e40239142) (w 0x35c07983b90b5a 0x91c08d40259cce 0x94019c08700de 0x4c006846d062a)))))))) (q (q (q (q (q (q (w 0x1b7a012c0230002 0x1f441ed8b4f1d26 0x54c15e83450d86 0x399c03a810718aa) (w 0xcc04689970096 0x8c012846d062a 0x8e0008013001a 0x96046870b0a1d)) (q (w 0x11ac012842311c5 0x3bc0258cb50772 0x8c405881701ae 0x6009800d0002) (w 0x238c4ae80110465 0x115409c89090de2 0x2344cb80d10036 0x1aac0c180b50eb6))) (q (q (w 0x2d3c0a0401b812e 0x8e031813d0312 0x9602f80370095 0x1b0c285821d1d25) (w 0xce04689970846 0x265c019895d0a15 0x10a41ed4033811a 0x91c211828702ae)) (q (w 0xac00f80be806f 0xcc01b87d112ba 0x2c400d8023004a 0x408f805b00f2) (w 0x6d2000c013001a 0x18f445188950a5a 0x4c07688991142 0xb5c45c401b8002)))) (q (q (q (w 0x14b408988c71176 0x2d43ad8139001e 0x4009800d0166 0x1014018401b8036) (w 0x135420084d10152 0x112c2218bd31662 0x2cc46a8e9109d6 0x1bec3858719132e)) (q (w 0x1bc4471808d007e 0x231447888371212 0x4c006801b00de 0x16b4007401b8002) (w 0x3e000801b0026 0x3154036864b012d 0x3fc0a880b706c6 0x4006800f000a))) (q (q (w 0x6e4978042801f 0x235a00fc4b90335 0x55c4b6821d067e 0x91c00f81e9196e) (w 0x16c0588761001a 0x3c03c801b0002 0x2574119401b8026 0x23c441b890911c6)) (q (w 0x1e408f801b118a 0x16c05887610022 0x840098001001e 0x3c02d80b10ec2) (w 0x1e3a000c0130002 0x114440d86e90402 0x7c40e9400f8b42 0x28ec3e981c50702))))) (q (q (q (q (w 0x1e0c44e8a8d0322 0x225c04b82170d7a 0x206444c88611126 0x237c1af87e08023) (w 0x1f5a009c8e9105e 0x1f8a00dcd4d09ba 0x65c4c982cb014e 0xec00d80130322)) (q (w 0x45c3a380970d7a 0x6e0eb81b28027 0xfc0d480110026 0x16843c780d701e6) (w 0x3e000800d001e 0x1ed43de85030f7d 0x4601d81fd048a 0x1d42d0809d0036))) (q (q (w 0x45c3a3810f0352 0x4006800f0096 0x12142cf8132801f 0x132a009c0fb0b42) (w 0xa2c22184d9078a 0x1f6c3f480e50832 0x1f243e787d70fc2 0x1c2c03380890ea2)) (q (w 0x6e04689970e32 0x1f3c3f085030fc5 0x283c3b68067003f 0x6a010c04b042e) (w 0x1684010825f027e 0x85c50783bb0b3e 0x29400b80130096 0x4006800f0012)))) (q (q (q (w 0x3e2d080008013 0x2f4009c59f0001 0x240028003001a 0x5e01686fc8013) (w 0x208c469817311a1 0x35c0ee808f03ae 0x61c10b8a0f0776 0x1540d282048037)) (q (w 0x59c00d815100fe 0x186449582e50922 0x1b8404885a10346 0x168400681a102fa) (w 0x77c10581b88037 0x8603081670252 0x1ef43dc86b30f6d 0x283c3b680c5083a))) (q (q (w 0x199420a8021042e 0x85c37d8a0f0eda 0xa40138aa5011a 0x62c0a8825f00da) (w 0x6c00180ff06c6 0xe00681a10b42 0x6e08185a10f1d 0x3400d85a102e9)) (q (w 0x3da00dc0090002 0xe4027800b024e 0x2e046870b01f2 0x1db403b85870f6d) (w 0x97c0e8807f00b2 0x2c1e982e702a2 0xb9404b8217141e 0x16840ce82c305c2)))))) (q (q (q (q (q (w 0x240098003001a 0x242005c01b0002 0x4004800b0b42 0x1ed406d87b68017) (w 0x2ec16182bd048a 0x6e2d0816701d2 0x232c46882ef0821 0x5c06281531172)) (q (w 0x14ac04689970dfa 0x283c1dd80970d56 0x2a9400d85a1042e 0x5440368029004e) (w 0x2c00280ff06c6 0x3400480130006 0xe00085a30002 0x1c642cf8ba30e55))) (q (q (w 0x4c44108b47011a 0x2c403c805b023e 0x2610d87fc800b 0xee40c0805301c1) (w 0x2e0258217196e 0x134c03880c311c9 0x19f418a809b041a 0x1b6401e800b02ae)) (q (w 0x12c2c58125012e 0x227a005c08d0e32 0x5e4498897038e 0x1f843e485130039) (w 0x23e200dc7dd0fc6 0x26c61e820d06d2 0xf400d8123062a 0x7ec438401d8c32)))) (q (q (q (w 0x8643287f110d2 0x7409d84c3000d 0x356c0e04007807a 0xc5404d82d104be) (w 0x1af41dc801b07da 0xeca00dc619012e 0x63c28a817b0522 0xc54248809b0326)) (q (w 0x6c0ab867d040a 0x40404b86d900f2 0x1c01e805b03f2 0x8400b80050162) (w 0x47c03c808d0e32 0x17c41b28008800f 0x6e0f78217141e 0x124400d843915b5))) (q (q (w 0x1c17788ab017e 0x23438c8017000a 0x92a002c11f00f2 0xb1460d822307c6) (w 0x25c36c83ed02f2 0x33bc03888de800f 0x1854106854309a6 0x1c18a809b031e)) (q (w 0x81424884970926 0x13400f81570022 0x85c3c1817100ce 0x2c01e81170e8e) (w 0x85c50783bb0042 0x7c0ab801103ae 0x1d1c025817100ce 0x23438c8017022e))))) (q (q (q (q (w 0x22ac06e8008800f 0x5c4026800705de 0x5c002804b0776 0x85c38c8783141e) (w 0x34009800f011a 0x2c403c811f0002 0x67c0dc40058006 0xd9a003c0610b2e)) (q (w 0x345428a862d193a 0xb0400c80730336 0x16c2288aa5005e 0x2608180b1053e) (w 0x1a4003825902b5 0x4006800900c2 0x1cc1c8819b00f2 0x1144552802f0582))) (q (q (w 0x40c058829f00b6 0x2e8c0f987fc800f 0x1b644b489f91156 0x23404b83ed0e32) (w 0xb0c00382ef01ce 0x16c08f84510336 0xa7c00180b100f2 0x1e0078013000a)) (q (w 0x26058805b015d 0x1c40b8849b0199 0x1c642858509040e 0x28a005c08d132e) (w 0x814041803504b6 0x81c19f84150a0a 0x2bcc035808d0e32 0x72403081f9002a)))) (q (w 0x2400584d305de 0x4c003808d0e32 0x47c000800d000a 0x168c001807900b6) (w 0x2 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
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
  intro h48 h55 h57 h59 h61 h79 h80 h95 h96 h97 h109 h112 h119 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2511130 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3954,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1083 18),Z1959,(R Z3094 u59 59)⟩,⟨⟨Z330,(R Z4055 u109 109),Z330,Z330⟩,(R u18 Z1293 18),(R Z2195 u59 59),Z3445⟩,⟨⟨(R u79 Z556 79),Z4157,(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z1473 u61 61),(R u63 Z2396 63),Z3704⟩,⟨(R u82 Z912 82),Z1765,Z2757,Z3860⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3994,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1130,(R u48 Z2025 48),(R Z3199 u61 61)⟩,⟨⟨(R Z378 u16 16),(R Z4075 u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1342,(R u48 Z2235 48),Z3524⟩,⟨Z624,Z1508,(R u34 (R u18 Z2560 18) 34),Z3758⟩,⟨Z951,Z1799,(R u127 (R u119 Z2837 119) 127),Z3886⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4016,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1184,(R u57 Z2074 57),(R u63 Z3268 63)⟩,⟨⟨(R u65 Z447 65),Z4108,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1393 u95 95) u123 123),(R Z2275 u112 112),Z3587⟩,⟨Z681,(R Z1552 u96 96),(R Z2644 u123 123),Z3799⟩,⟨(R u18 Z986 18),(R u98 Z1841 98),(R Z2881 u55 55),Z3914⟩⟩,⟨⟨⟨Z255,(R Z4035 u96 96),Z255,Z255⟩,(R u57 Z1239 57),(R u34 Z2132 34),Z3333⟩,⟨⟨Z522,(R Z4128 u109 109),Z522,Z522⟩,Z1424,Z2337,Z3635⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1668 1) 34),Z2691,Z3829⟩,⟨Z1038,(R u34 Z1906 34),(R u57 Z2968 57),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3959,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1094 18),(R Z1979 u55 55),Z3113⟩,⟨⟨(R u79 Z334 79),Z4060,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u18 Z1303 18),(R Z2218 u111 111),Z3488⟩,⟨⟨Z565,Z4163,Z565,Z565⟩,Z1490,(R u48 (R Z2458 u16 16) 48),Z3721⟩,⟨Z922,Z1770,Z2768,Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3998 u109 109),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1151 u55 55),(R u48 Z2031 48),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4081,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1364 u59 59),(R u48 Z2242 48),Z3542⟩,⟨Z637,Z1514,(R u98 (R u82 Z2586 82) 98),Z3762⟩,⟨Z962,(R u34 Z1810 34),(R u127 (R u119 Z2846 119) 127),Z3899⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4020,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1192,(R u57 Z2083 57),(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z455,Z4113,Z455,Z455⟩,Z1399,Z2294,Z3596⟩,⟨(R u80 Z711 80),(R u63 Z1566 63),Z2654,Z3805⟩,⟨(R u82 Z1000 82),Z1860,(R u119 Z2889 119),Z3920⟩⟩,⟨⟨⟨Z288,(R Z4040 u109 109),Z288,Z288⟩,(R u57 Z1248 57),(R u98 Z2151 98),Z3341⟩,⟨⟨(R Z534 u15 15),Z4141,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1436,(R u48 Z2342 48),Z3642⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1736 98),Z2699,Z3833⟩,⟨Z1046,(R u34 Z1917 34),Z2991,Z3939⟩⟩⟩,⟨⟨⟨⟨Z88,Z3983,Z88,Z88⟩,(R u82 Z1109 82),(R u119 Z2003 119),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z342,(R Z4065 u96 96),Z342,Z342⟩,(R u82 Z1322 82),Z2223,Z3495⟩,⟨(R Z590 u16 16),(R (R Z1497 u95 95) u125 125),Z2488,Z3733⟩,⟨Z935,Z1781,Z2787,Z3878⟩⟩,⟨⟨⟨Z139,Z4006,Z139,Z139⟩,Z1158,Z2053,(R Z3228 u125 125)⟩,⟨⟨(R u1 Z424 1),Z4093,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1370,Z2257,Z3560⟩,⟨(R u79 Z646 79),Z1520,Z2604,Z3774⟩,⟨Z967,(R u34 Z1815 34),(R u127 (R u119 Z2852 119) 127),(R Z3903 u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4026,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1200,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3318⟩,⟨⟨(R Z483 u2 2),Z4118,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1404,(R Z2302 u61 61),Z3615⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1617,Z2665,Z3810⟩,⟨(R u82 Z1011 82),Z1872,(R u57 Z2922 57),Z3924⟩⟩,⟨⟨⟨Z306,Z4045,Z306,Z306⟩,Z1262,(R u98 Z2158 98),Z3388⟩,⟨⟨(R u79 Z544 79),Z4145,(R u79 Z544 79),(R u79 Z544 79)⟩,(R Z1446 u96 96),Z2354,Z3674⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1742 98),(R (R Z2721 u55 55) u61 61),Z3840⟩,⟨Z1058,(R u98 Z1936 98),(R Z3015 u121 121),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3987 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1119 82),(R u48 Z2016 48),Z3177⟩,⟨⟨Z349,(R Z4071 u96 96),Z349,Z349⟩,(R u82 Z1329 82),(R u48 Z2229 48),Z3505⟩,⟨(R u80 Z602 80),Z1502,(R (R Z2539 u97 97) u121 121),Z3739⟩,⟨Z940,Z1792,Z2799,Z3882⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4010,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u119 Z1171 119),Z2064,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z440 65),Z4103,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1389 u95 95) u123 123),Z2269,Z3575⟩,⟨(R u79 Z656 79),Z1535,(R (R Z2620 u55 55) u59 59),Z3789⟩,⟨(R u18 Z974 18),(R u98 Z1836 98),Z2872,(R Z3908 u109 109)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4030,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1224,(R u34 Z2122 34),Z3325⟩,⟨⟨Z515,Z4123,Z515,Z515⟩,Z1412,(R u48 Z2332 48),Z3619⟩,⟨(R u80 Z814 80),(R Z1631 u16 16),Z2678,Z3823⟩,⟨Z1025,(R (R Z1899 u97 97) u109 109),(R (R (R u57 Z2935 57) u59 59) u61 61),Z3929⟩⟩,⟨⟨⟨Z319,(R Z4050 u96 96),Z319,Z319⟩,(R Z1285 u121 121),Z2172,Z3417⟩,⟨⟨(R u79 Z550 79),Z4152,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1464,(R u63 (R u48 Z2385 48) 63),Z3684⟩,⟨(R u82 Z906 82),Z1752,(R Z2751 u125 125),Z3849⟩,⟨Z1072,(R u98 Z1948 98),Z3087,Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3955,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1087 18),Z1962,(R Z3096 u59 59)⟩,⟨⟨(R u79 Z331 79),Z4057,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u18 Z1297 18),(R Z2196 u59 59),Z3451⟩,⟨⟨(R u79 Z557 79),Z4158,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1478,(R u63 Z2399 63),Z3716⟩,⟨(R u82 Z914 82),Z1766,Z2761,Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3995,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1132,(R u48 Z2026 48),(R Z3200 u61 61)⟩,⟨⟨Z402,(R Z4077 u96 96),Z402,Z402⟩,Z1343,(R u48 Z2236 48),Z3536⟩,⟨Z625,Z1510,(R u34 (R u18 Z2561 18) 34),Z3759⟩,⟨Z952,(R u34 Z1800 34),(R u127 (R u119 Z2840 119) 127),Z3895⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4017,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1187,(R u57 Z2076 57),(R u63 Z3269 63)⟩,⟨⟨(R u65 Z449 65),Z4109,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1394,Z2281,Z3589⟩,⟨Z691,(R u63 Z1557 63),Z2647,Z3800⟩,⟨(R u82 Z997 82),Z1852,(R Z2883 u55 55),Z3916⟩⟩,⟨⟨⟨Z275,Z4036,Z275,Z275⟩,(R u57 Z1242 57),(R u34 Z2134 34),Z3335⟩,⟨⟨Z528,(R Z4129 u109 109),Z528,Z528⟩,Z1428,Z2338,Z3637⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1669 1) 34),Z2693,Z3830⟩,⟨Z1039,(R u34 Z1910 34),(R u57 Z2969 57),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3960,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1103 82),(R Z1982 u55 55),Z3117⟩,⟨⟨(R u79 Z335 79),Z4061,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u18 Z1306 18),(R (R Z2219 u111 111) u123 123),Z3489⟩,⟨⟨Z569,Z4164,Z569,Z569⟩,(R Z1494 u95 95),(R u48 (R Z2459 u16 16) 48),Z3722⟩,⟨Z924,Z1777,Z2778,Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4002,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1153 u55 55),Z2041,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u1 Z420 1),(R Z4083 u109 109),(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1366 u59 59),Z2247,Z3543⟩,⟨Z638,Z1515,(R u98 (R u82 Z2587 82) 98),Z3763⟩,⟨Z963,(R u34 Z1811 34),(R u127 (R u119 Z2847 119) 127),Z3900⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4022,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1196,Z2086,(R u63 Z3273 63)⟩,⟨⟨Z460,(R Z4114 u109 109),Z460,Z460⟩,Z1400,(R Z2297 u61 61),Z3602⟩,⟨Z722,(R u63 Z1568 63),Z2655,Z3806⟩,⟨(R u82 Z1007 82),Z1866,(R u119 Z2892 119),Z3921⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4042,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u57 Z1251 57),(R u98 Z2152 98),Z3382⟩,⟨⟨(R u79 Z539 79),Z4142,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1440,(R u48 Z2343 48),Z3644⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1737 98),Z2700,Z3835⟩,⟨Z1048,(R u34 Z1918 34),Z3003,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3984,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1113 82),(R Z2006 u111 111),(R Z3121 u123 123)⟩,⟨⟨(R u79 Z343 79),(R Z4067 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u82 Z1323 82),(R u48 Z2224 48),Z3496⟩,⟨(R u80 Z597 80),(R (R Z1499 u95 95) u125 125),(R u57 Z2499 57),Z3735⟩,⟨Z936,Z1789,Z2788,Z3879⟩⟩,⟨⟨⟨Z172,Z4007,Z172,Z172⟩,(R u119 Z1159 119),Z2056,(R u63 Z3235 63)⟩,⟨⟨(R u1 Z426 1),Z4095,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1375,Z2258,Z3561⟩,⟨(R u79 Z647 79),Z1525,(R (R Z2615 u55 55) u59 59),Z3784⟩,⟨Z970,(R u98 Z1827 98),(R u119 Z2855 119),Z3904⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4027,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1202,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3319⟩,⟨⟨(R Z510 u66 66),Z4119,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1406,Z2329,Z3616⟩,⟨(R u80 (R u79 Z804 79) 80),Z1628,Z2670,Z3813⟩,⟨(R u82 Z1012 82),Z1877,(R u57 Z2932 57),(R Z3925 u96 96)⟩⟩,⟨⟨⟨Z307,Z4046,Z307,Z307⟩,Z1264,(R u98 Z2160 98),Z3397⟩,⟨⟨(R u79 Z545 79),Z4146,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1447,Z2374,Z3680⟩,⟨(R u82 Z901 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2722 u55 55) u61 61),Z3841⟩,⟨Z1063,(R u98 Z1937 98),(R Z3016 u121 121),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z3988 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1120 82),(R u48 Z2019 48),Z3194⟩,⟨⟨Z353,(R Z4072 u96 96),Z353,Z353⟩,(R u82 Z1332 82),(R u48 Z2230 48),Z3506⟩,⟨(R u80 Z610 80),Z1503,Z2541,Z3741⟩,⟨Z941,(R Z1794 u97 97),Z2801,Z3883⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4013,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u119 Z1174 119),Z2065,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z441 65),(R Z4104 u109 109),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1390 u95 95) u123 123),(R Z2271 u112 112),Z3577⟩,⟨(R u79 Z658 79),Z1536,(R u119 Z2627 119),Z3791⟩,⟨(R u18 Z981 18),(R u98 Z1837 98),Z2875,Z3911⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4032,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1227,(R u34 Z2125 34),Z3327⟩,⟨⟨Z516,(R Z4125 u109 109),Z516,Z516⟩,Z1413,(R u48 Z2333 48),Z3620⟩,⟨(R (R (R u80 Z829 80) u96 96) u112 112),(R Z1632 u16 16),Z2681,Z3826⟩,⟨Z1027,(R (R Z1900 u97 97) u109 109),(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z3930 u109 109)⟩⟩,⟨⟨⟨(R Z321 u15 15),Z4051,(R Z321 u15 15),(R Z321 u15 15)⟩,(R Z1286 u121 121),Z2179,Z3422⟩,⟨⟨(R u79 Z551 79),Z4153,(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1469 u61 61),(R u63 (R u48 Z2388 48) 63),Z3686⟩,⟨(R u82 Z907 82),Z1754,Z2753,Z3854⟩,⟨Z1076,(R u98 Z1950 98),Z3091,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3956,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1088 18),Z1965,Z3111⟩,⟨⟨Z332,Z4058,Z332,Z332⟩,(R u18 Z1299 18),Z2205,Z3456⟩,⟨⟨Z558,Z4160,Z558,Z558⟩,Z1479,(R u48 Z2446 48),Z3718⟩,⟨(R u82 (R Z916 u66 66) 82),Z1768,Z2763,Z3866⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3996,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1137,(R u48 Z2028 48),(R Z3201 u61 61)⟩,⟨⟨Z406,(R Z4078 u96 96),Z406,Z406⟩,Z1344,(R u48 Z2240 48),Z3538⟩,⟨Z626,Z1512,(R u98 (R u82 Z2577 82) 98),Z3760⟩,⟨Z960,(R u34 Z1801 34),(R u127 (R u119 Z2841 119) 127),Z3896⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4018,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1190,Z2077,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u65 Z450 65),Z4110,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1395,Z2283,Z3591⟩,⟨(R Z694 u16 16),(R u63 Z1560 63),Z2652,Z3801⟩,⟨(R u82 Z998 82),Z1854,(R Z2884 u55 55),Z3917⟩⟩,⟨⟨⟨Z276,Z4038,Z276,Z276⟩,(R u57 Z1245 57),(R u98 Z2145 98),Z3337⟩,⟨⟨Z532,(R Z4131 u109 109),Z532,Z532⟩,Z1429,Z2339,Z3639⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R Z1729 u2 2) 34),Z2694,Z3831⟩,⟨Z1043,(R u34 Z1911 34),(R u57 Z2971 57),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3981,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1107 82),(R Z1983 u55 55),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u79 Z340 79),Z4063,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u82 Z1316 82),(R (R Z2221 u111 111) u123 123),Z3491⟩,⟨⟨Z581,Z4167,Z581,Z581⟩,(R (R Z1495 u95 95) u125 125),(R u48 (R Z2460 u16 16) 48),Z3724⟩,⟨Z926,Z1779,Z2779,Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4003,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1154 u55 55),Z2044,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4088,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1367 u59 59),Z2252,Z3553⟩,⟨(R Z639 u15 15),Z1516,Z2594,Z3764⟩,⟨Z964,(R u34 Z1813 34),(R u127 (R u119 Z2849 119) 127),Z3901⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4023,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1197,(R (R (R Z2111 u97 97) u109 109) u121 121),(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z471,Z4116,Z471,Z471⟩,Z1401,(R Z2299 u61 61),Z3613⟩,⟨(R u80 (R u79 Z751 79) 80),(R u63 Z1571 63),Z2656,Z3808⟩,⟨(R u82 Z1009 82),Z1867,(R Z2911 u128 128),Z3922⟩⟩,⟨⟨⟨Z300,Z4043,Z300,Z300⟩,(R u57 Z1254 57),(R u98 Z2154 98),Z3384⟩,⟨⟨Z541,Z4143,Z541,Z541⟩,(R Z1441 u96 96),(R u48 Z2344 48),Z3651⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1739 98),Z2706,Z3837⟩,⟨Z1051,(R u34 Z1922 34),Z3004,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3985,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1114 82),Z2011,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u79 Z344 79),(R Z4068 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u82 Z1325 82),Z2227,Z3498⟩,⟨(R u80 Z598 80),Z1500,Z2511,Z3737⟩,⟨Z937,Z1790,Z2793,Z3880⟩⟩,⟨⟨⟨Z173,Z4008,Z173,Z173⟩,Z1167,(R Z2059 u112 112),(R u63 Z3236 63)⟩,⟨⟨Z429,Z4099,Z429,Z429⟩,Z1381,Z2259,Z3572⟩,⟨Z650,Z1533,(R (R Z2616 u55 55) u59 59),Z3786⟩,⟨(R u18 Z971 18),(R u98 Z1828 98),Z2859,Z3906⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4028,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1211,Z2117,Z3321⟩,⟨⟨(R Z511 u66 66),Z4120,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1407,(R u48 Z2330 48),Z3617⟩,⟨(R u80 (R u79 Z805 79) 80),(R Z1629 u16 16),Z2671,Z3816⟩,⟨Z1021,Z1881,(R (R (R u57 Z2933 57) u59 59) u61 61),Z3926⟩⟩,⟨⟨⟨Z310,Z4048,Z310,Z310⟩,Z1267,(R u98 Z2163 98),Z3399⟩,⟨⟨Z546,Z4149,Z546,Z546⟩,Z1452,Z2375,Z3682⟩,⟨(R u82 Z902 82),Z1746,(R (R Z2724 u55 55) u61 61),Z3847⟩,⟨Z1064,(R u98 Z1942 98),Z3071,(R Z3946 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3991,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1126,(R u48 Z2020 48),Z3195⟩,⟨⟨Z369,(R Z4073 u96 96),Z369,Z369⟩,(R u82 Z1334 82),Z2232,Z3517⟩,⟨Z615,Z1504,(R u34 (R u18 Z2551 18) 34),Z3745⟩,⟨Z948,(R Z1795 u97 97),Z2802,Z3884⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4014,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1176 u95 95),(R u57 Z2067 57),(R u63 Z3266 63)⟩,⟨⟨(R u65 Z443 65),Z4106,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1391 u123 123),(R Z2272 u112 112),Z3579⟩,⟨(R Z669 u109 109),Z1545,Z2630,Z3793⟩,⟨(R u18 Z983 18),(R u98 Z1839 98),Z2878,Z3912⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4033,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1234 u96 96),(R u34 Z2128 34),Z3328⟩,⟨⟨Z520,(R Z4126 u109 109),Z520,Z520⟩,Z1418,Z2335,Z3632⟩,⟨Z830,(R u34 (R u1 Z1663 1) 34),Z2682,Z3827⟩,⟨Z1032,(R (R Z1903 u97 97) u109 109),Z2965,Z3932⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4053,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1288,(R Z2191 u59 59),Z3428⟩,⟨⟨Z554,Z4154,Z554,Z554⟩,(R Z1470 u61 61),(R u63 (R u48 Z2390 48) 63),Z3688⟩,⟨(R u82 Z909 82),Z1763,Z2755,Z3858⟩,⟨(R u18 Z1077 18),Z1955,(R Z3092 u59 59),(R Z3951 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3957,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1089 18),Z1971,Z3112⟩,⟨⟨Z333,Z4059,Z333,Z333⟩,(R u18 Z1302 18),(R (R Z2217 u111 111) u123 123),Z3458⟩,⟨⟨Z562,Z4161,Z562,Z562⟩,Z1481,(R u48 Z2456 48),Z3719⟩,⟨Z917,Z1769,Z2767,Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3997 u109 109),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1146,(R u48 Z2029 48),Z3221⟩,⟨⟨(R u1 Z415 1),Z4079,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1363 u59 59),(R u48 Z2241 48),Z3540⟩,⟨Z628,Z1513,(R u98 (R u82 Z2583 82) 98),Z3761⟩,⟨Z961,(R u34 Z1802 34),(R u127 (R u119 Z2843 119) 127),Z3898⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4019 u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1191,(R u57 Z2080 57),(R u63 Z3271 63)⟩,⟨⟨(R u65 Z452 65),Z4112,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1398,Z2285,Z3595⟩,⟨(R Z695 u16 16),(R u63 Z1562 63),Z2653,Z3803⟩,⟨(R u82 Z999 82),Z1855,(R u119 Z2888 119),Z3918⟩⟩,⟨⟨⟨Z281,Z4039,Z281,Z281⟩,Z1247,(R u98 Z2148 98),Z3339⟩,⟨⟨(R Z533 u15 15),(R Z4132 u109 109),(R Z533 u15 15),(R Z533 u15 15)⟩,Z1430,(R u48 Z2341 48),Z3641⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1735 98),Z2696,Z3832⟩,⟨Z1044,(R u34 Z1916 34),(R u57 Z2972 57),Z3938⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3982,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1108 82),(R Z1984 u55 55),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u79 Z341 79),Z4064,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u82 Z1319 82),(R (R Z2222 u111 111) u123 123),Z3493⟩,⟨(R Z588 u16 16),(R (R Z1496 u95 95) u125 125),(R u48 (R Z2461 u16 16) 48),Z3726⟩,⟨Z934,Z1780,Z2781,Z3876⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4005,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1155 u55 55),Z2047,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4091,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1369,Z2253,Z3559⟩,⟨(R u79 Z645 79),Z1519,Z2598,Z3765⟩,⟨Z966,(R u34 Z1814 34),(R u127 (R u119 Z2850 119) 127),Z3902⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4024 u109 109),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1199,(R (R Z2114 u97 97) u121 121),Z3317⟩,⟨⟨Z472,Z4117,Z472,Z472⟩,Z1403,(R Z2300 u61 61),Z3614⟩,⟨(R u80 (R u79 Z755 79) 80),Z1607,Z2664,Z3809⟩,⟨(R u82 Z1010 82),Z1868,(R u57 Z2920 57),Z3923⟩⟩,⟨⟨⟨Z303,Z4044,Z303,Z303⟩,Z1256,(R u98 Z2157 98),Z3385⟩,⟨⟨(R u79 Z543 79),Z4144,(R u79 Z543 79),(R u79 Z543 79)⟩,(R Z1442 u96 96),(R u48 Z2345 48),Z3661⟩,⟨(R u18 Z890 18),(R u98 Z1740 98),Z2710,Z3839⟩,⟨Z1057,Z1929,(R Z3013 u121 121),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3986,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1115 82),(R u48 Z2013 48),(R Z3123 u128 128)⟩,⟨⟨(R u79 Z346 79),(R (R Z4069 u96 96) u109 109),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u82 Z1328 82),(R u48 Z2228 48),Z3500⟩,⟨Z600,Z1501,(R (R Z2538 u97 97) u121 121),Z3738⟩,⟨Z938,Z1791,Z2794,Z3881⟩⟩,⟨⟨⟨Z175,Z4009,Z175,Z175⟩,(R u119 Z1168 119),(R Z2063 u112 112),(R u63 Z3246 63)⟩,⟨⟨(R u65 Z437 65),Z4101,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1388 u95 95),Z2265,Z3574⟩,⟨Z652,Z1534,(R (R Z2619 u55 55) u59 59),Z3787⟩,⟨(R u18 Z972 18),(R u98 Z1829 98),Z2871,Z3907⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4029,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1214,(R u34 Z2119 34),Z3323⟩,⟨⟨Z512,Z4122,Z512,Z512⟩,Z1411,(R u48 Z2331 48),Z3618⟩,⟨(R u80 (R u79 Z808 79) 80),(R Z1630 u16 16),Z2673,Z3817⟩,⟨Z1023,Z1882,(R (R (R u57 Z2934 57) u59 59) u61 61),Z3928⟩⟩,⟨⟨⟨Z316,Z4049,Z316,Z316⟩,Z1273,Z2170,Z3410⟩,⟨⟨Z548,Z4150,Z548,Z548⟩,Z1455,(R (R Z2377 u109 109) u112 112),Z3683⟩,⟨(R u82 Z903 82),Z1751,(R (R Z2726 u55 55) u61 61),Z3848⟩,⟨Z1069,(R u98 Z1943 98),Z3086,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3993,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1129,Z2021,(R Z3198 u61 61)⟩,⟨⟨(R Z377 u16 16),(R Z4074 u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1341,Z2233,Z3521⟩,⟨Z618,Z1506,(R u34 (R u18 Z2557 18) 34),Z3756⟩,⟨Z949,(R Z1796 u97 97),(R u127 (R u119 Z2834 119) 127),Z3885⟩⟩,⟨⟨⟨Z194,Z4015,Z194,Z194⟩,Z1182,(R u57 Z2070 57),(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u65 Z446 65),Z4107,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1392 u95 95) u123 123),(R Z2274 u112 112),Z3582⟩,⟨Z671,Z1546,(R u119 Z2639 119),Z3794⟩,⟨(R u18 Z985 18),(R u98 Z1840 98),(R Z2880 u55 55),Z3913⟩⟩,⟨⟨⟨Z244,Z4034,Z244,Z244⟩,Z1235,(R u34 Z2131 34),Z3331⟩,⟨⟨Z521,(R Z4127 u109 109),Z521,Z521⟩,Z1423,Z2336,Z3633⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1666 1) 34),Z2690,Z3828⟩,⟨Z1037,Z1905,(R u57 Z2966 57),Z3933⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4054,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u18 Z1290 18),(R Z2193 u59 59),Z3439⟩,⟨⟨(R u79 Z555 79),Z4156,(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z1471 u61 61),(R u63 Z2394 63),Z3697⟩,⟨(R u82 Z910 82),Z1764,Z2756,Z3859⟩,⟨(R u18 Z1081 18),Z1958,(R Z3093 u59 59),Z3953⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
