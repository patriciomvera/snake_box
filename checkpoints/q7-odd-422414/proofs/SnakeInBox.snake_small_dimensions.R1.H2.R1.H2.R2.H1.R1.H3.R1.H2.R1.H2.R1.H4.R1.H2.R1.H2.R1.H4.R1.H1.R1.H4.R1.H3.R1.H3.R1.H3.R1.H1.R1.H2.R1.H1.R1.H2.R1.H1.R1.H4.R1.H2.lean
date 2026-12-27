import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2520103 : Store4 := (node (node (node (node (node (lf 548875) (lf 101717107957927) (lf 68725987057741) (lf 3539313)) (node (lf 47830433718291) (lf 1441185969377509408) (lf 1908841) (lf 10469810204)) (node (lf 10805780625) (lf 15906513101) (lf 1711436585663037500) (lf 123159127523406)) (node (lf 11879686315) (lf 14832836821) (lf 3506491) (lf 11879686315))) (node (node (lf 1812062219) (lf 136901614297269) (lf 6510338135) (lf 3473789)) (node (lf 84628054144109948558278664) (lf 47834058006599) (lf 1630361895557480490) (lf 100067235512366)) (node (lf 1368103) (lf 114363102478534) (lf 3326211) (lf 15369715802)) (node (lf 96768768688294) (lf 118761685926086) (lf 3359055) (lf 96768768688294))) (node (node (lf 1187983) (lf 11584825526706189451290) (lf 15101272273) (lf 113259361976336)) (node (lf 120409073885339) (lf 7047159881) (lf 139104127639725) (lf 117659958689846)) (node (lf 7046897705) (lf 123709085573325) (lf 3244315) (lf 16913309820)) (node (lf 97318457409680) (lf 136904298930391) (lf 3473755) (lf 97318457409680))) (node (node (lf 114910844559497) (lf 8389107741) (lf 1941733) (lf 119856968712216)) (node (lf 10738647182) (lf 99740291233316286277107722) (lf 203417436438578) (lf 126456320278586)) (node (lf 58827831861259) (lf 6107586579) (lf 3408175) (lf 58827831861259)) (node (lf 7852171315) (lf 121510733439131) (lf 3424615) (lf 7852171315)))) (node (node (node (lf 1630345) (lf 101167352135830) (lf 123709890977997) (lf 3473779)) (node (lf 1253527) (lf 680003) (lf 136904835915977) (lf 16644276252)) (node (lf 319523) (lf 1695823) (lf 778303) (lf 16644685902)) (node (lf 12685025453) (lf 48934106488855) (lf 3408193) (lf 12685025453))) (node (node (lf 5033385995) (lf 136901614280857) (lf 6376054863) (lf 3383707)) (node (lf 7969822186296669536392) (lf 13893181639) (lf 129758144512170) (lf 117659421818926)) (node (lf 10847144907794660253730) (lf 113813011087502) (lf 3482023) (lf 138553095848026)) (node (lf 1450033) (lf 1777753) (lf 3539279) (lf 1450033))) (node (node (lf 13892722831) (lf 103366643826858) (lf 1859683) (lf 15369109520)) (node (lf 51131384602653) (lf 15638012103) (lf 7315726385) (lf 15369420854)) (node (lf 12416589993) (lf 123709085573265) (lf 3178789) (lf 16644915306)) (node (lf 32439284441139) (lf 136903762043033) (lf 3375457) (lf 32439284441139))) (node (node (lf 1812127763) (lf 1135011022027194524) (lf 57731273482279) (lf 128653061865496)) (node (lf 2214830105) (lf 129207314800843) (lf 8389566517) (lf 13825065027)) (node (lf 102816082665643) (lf 14363033811) (lf 3522863) (lf 102816082665643)) (node (lf 12416622771) (lf 120960977617050) (lf 3342697) (lf 12416622771)))) (node (node (node (lf 1368215) (lf 1515577) (lf 121510733455517) (lf 3342709)) (node (lf 14429659287) (lf 1679561) (lf 1049465172316979368) (lf 12482723875)) (node (lf 10773348927599370633250) (lf 52232104534031) (lf 2040033) (lf 14362124374)) (node (lf 26941189349415) (lf 12617996333166656897094) (lf 3547567) (lf 26941189349415))) (node (node (lf 24740957921293) (lf 1116994424628641944) (lf 53332555735073) (lf 3506559)) (node (lf 50029725442059) (lf 127008023109831) (lf 1941613) (lf 15369355310)) (node (lf 127005875314855) (lf 53331750412361) (lf 3162383) (lf 128657893703776)) (node (lf 401455) (lf 53332287332377) (lf 3424599) (lf 401455))) (node (node (lf 13892968591) (lf 1548349) (lf 15705342179) (lf 138548129792016)) (node (lf 8117414155484147122316) (lf 15638143177) (lf 202317388120112) (lf 138550679928886)) (node (lf 8560118009301034123400) (lf 1008921229187940496) (lf 3309861) (lf 8560118009301034123400)) (node (lf 3959873587) (lf 136903761928345) (lf 3490145) (lf 3959873587))) (node (node (lf 5570256915) (lf 4228309039) (lf 1612345298024710182) (lf 95667980976156)) (node (lf 6509830173) (lf 5436448843) (lf 16712016057) (lf 827459)) (node (lf 102266259734699) (lf 7852433491) (lf 3424567) (lf 102266259734699)) (node (lf 16443154581) (lf 1810525) (lf 3457387) (lf 16443154581)))) (node (node (node (lf 40133852274697) (lf 3825639449) (lf 123709890928797) (lf 3219847)) (node (lf 14429905047) (lf 1876173) (lf 58830516477995) (lf 15435874339)) (node (lf 1482925) (lf 12322848423588720590862) (lf 3195139) (lf 16644751446)) (node (lf 11142112670088899641358) (lf 119311441748167) (lf 3293509) (lf 11142112670088899641358))) (node (node (lf 43433863553039) (lf 32439015923739) (lf 12986944728738332016672) (lf 95667175669776)) (node (lf 10404224881745549475850) (lf 5973286983) (lf 8389501005) (lf 138550143057966)) (node (lf 15503646887) (lf 5436465169) (lf 3522833) (lf 15704342629)) (node (lf 401449) (lf 123709622509781) (lf 3211609) (lf 401449))) (node (node (lf 82209907429036952849072136) (lf 8389107771) (lf 893029) (lf 102264782405656)) (node (lf 10403111055) (lf 50033081278475) (lf 7852548147) (lf 119859250413626)) (node (lf 58827831877675) (lf 6107603027) (lf 3244331) (lf 58827831877675)) (node (lf 12215287987) (lf 12765570287955625001034) (lf 3309923) (lf 12215287987))) (node (node (lf 10182981059645553156114) (lf 3825606689) (lf 127558852821158) (lf 113260167282716)) (node (lf 6509830161) (lf 14027432139) (lf 68727329366109) (lf 2031683)) (node (lf 3288703019) (lf 14564368595) (lf 3359035) (lf 3288703019)) (node (lf 11437260579666835947558) (lf 53332555816989) (lf 3375473) (lf 11437260579666835947558))))) (node (node (node (node (lf 1161964990027153418) (lf 101717107957911) (lf 53332555702301) (lf 3359091)) (node (lf 47832447000599) (lf 1441184869865881632) (lf 7047274569) (lf 15369207836)) (node (lf 15100813465) (lf 15906611405) (lf 1711436585662906428) (lf 15369617486)) (node (lf 12684992683) (lf 14832803989) (lf 3522875) (lf 12684992683))) (node (node (lf 2885804043) (lf 101717107875993) (lf 6510338127) (lf 3506557)) (node (lf 84628054252200188107210760) (lf 56630151028807) (lf 130307900334251) (lf 102266258800686)) (node (lf 30239724216359) (lf 936862535504150670) (lf 3350935) (lf 126458467762266)) (node (lf 96768768688270) (lf 118761685926038) (lf 3440975) (lf 96768768688270))) (node (node (lf 11745239183) (lf 11584834533905444192282) (lf 15101272225) (lf 117657408552976)) (node (lf 14698373275) (lf 5973286921) (lf 130307900154029) (lf 119858981978166)) (node (lf 11879653543) (lf 114912858316945) (lf 3277083) (lf 128658296356966)) (node (lf 97318457376912) (lf 123709622509721) (lf 3490139) (lf 97318457376912))) (node (node (lf 114910844690577) (lf 103916399599773) (lf 2007269) (lf 123155503644696)) (node (lf 10335993998) (lf 120410416455883) (lf 203416228479026) (lf 128655343566906)) (node (lf 90067113590792198824411146) (lf 102157552558725185994768402) (lf 3440943) (lf 90067113590792198824411146)) (node (lf 4094107701) (lf 121510733373595) (lf 3457383) (lf 4094107701)))) (node (node (node (lf 1237135) (lf 828762948696850582) (lf 139103322218715) (lf 3506547)) (node (lf 12282175639) (lf 811075) (lf 136904835915945) (lf 138548935098396)) (node (lf 352291) (lf 44535523139655) (lf 25636356158) (lf 138552290541646)) (node (lf 15906250925) (lf 52232641470487) (lf 3473729) (lf 15906250925))) (node (node (lf 5033517067) (lf 136901614182553) (lf 1843297) (lf 3408255)) (node (lf 7969822190145161576584) (lf 127008023060679) (lf 129758144315562) (lf 119858445107246)) (node (lf 100617059377319) (lf 1712209) (lf 3514795) (lf 15033213024)) (node (lf 3288719405) (lf 53332287348821) (lf 3342675) (lf 3288719405))) (node (node (lf 113811198713999) (lf 103366643826842) (lf 7181492323) (lf 126453501706256)) (node (lf 85837127663781805736280084) (lf 14564335817) (lf 7315529777) (lf 126456051843126)) (node (lf 11879653513) (lf 123709085556881) (lf 3195173) (lf 138554169589866)) (node (lf 3691421747) (lf 123709622493337) (lf 3408225) (lf 3691421747))) (node (node (lf 3422740499) (lf 516155) (lf 1612345848116297798) (lf 16644243480)) (node (lf 53328528777241) (lf 119860593524939) (lf 13724936101521842143284) (lf 14362001475)) (node (lf 129204361732267) (lf 14631469267) (lf 3162419) (lf 129204361732267)) (node (lf 12685058227) (lf 120960977551514) (lf 3359083) (lf 12685058227)))) (node (node (node (lf 1630359) (lf 3825655861) (lf 139103053766861) (lf 3252619)) (node (lf 118209782161559) (lf 1745097) (lf 1117020815994978472) (lf 14362001443)) (node (lf 1417385) (lf 52232104501263) (lf 16913465568) (lf 15369683030)) (node (lf 25841409253391) (lf 12617996333166656897046) (lf 3178821) (lf 25841409253391))) (node (node (lf 42333143965709) (lf 1116994424494424216) (lf 12986944728738600517712) (lf 3539327)) (node (lf 50031738724379) (lf 14430101703) (lf 8389501035) (lf 126455514972206)) (node (lf 12282355879) (lf 5436465225) (lf 3211535) (lf 16644833376)) (node (lf 3288719377) (lf 53332287234073) (lf 3490135) (lf 3288719377))) (node (node (lf 13892968591) (lf 4094124085) (lf 1876069) (lf 85772107743256)) (node (lf 10805797015) (lf 1663051) (lf 202317387923504) (lf 12482797626)) (node (lf 1400875) (lf 1728595) (lf 3326245) (lf 1400875)) (node (lf 3691405331) (lf 8265118743802991411352) (lf 3514795) (lf 3691405331))) (node (node (lf 5570453523) (lf 4094107697) (lf 128108608643271) (lf 100066027552796)) (node (lf 2214797329) (lf 6241755211) (lf 16711884985) (lf 1876035)) (node (lf 128654538801323) (lf 6241853525) (lf 3522871) (lf 128654538801323)) (node (lf 1499191) (lf 53332555817045) (lf 3506539) (lf 1499191)))) (node (node (node (lf 10268844169) (lf 3825541145) (lf 123709890863261) (lf 3375485)) (node (lf 14429905047) (lf 1876181) (lf 1630362445917470794) (lf 15704342563)) (node (lf 1876141) (lf 12322848423038629232654) (lf 3227907) (lf 138552827412566)) (node (lf 11142112669538808283150) (lf 119311441748119) (lf 3342661) (lf 11142112669538808283150))) (node (node (lf 43433863536651) (lf 11584834534455804051498) (lf 12986944727638820388896) (lf 100065222246416)) (node (lf 10404368996933625331722) (lf 7047028807) (lf 8389500973) (lf 102266795671606)) (node (lf 3288670247) (lf 6510223437) (lf 3178773) (lf 15705350250)) (node (lf 401425) (lf 136903762043093) (lf 3359067) (lf 401425))) (node (node (lf 82209907429036952849055752) (lf 68723570860061) (lf 958565) (lf 10201096216)) (node (lf 87971266216078) (lf 58829174300683) (lf 7852417075) (lf 123157785346106)) (node (lf 32438747488267) (lf 6107619411) (lf 3309867) (lf 32438747488267)) (node (lf 12483723443) (lf 12765570287955625000986) (lf 3342691) (lf 12483723443))) (node (node (lf 116560313385109) (lf 1441185969646010416) (lf 1044962122311188646) (lf 117658213859356)) (node (lf 10805813401) (lf 14832738507) (lf 68727329366077) (lf 16912449603)) (node (lf 4094009387) (lf 14832804051) (lf 3391803) (lf 4094009387)) (node (lf 11437260579666835947542) (lf 68725718605853) (lf 3457393) (lf 11437260579666835947542))))) (node (node (node (node (lf 1237129) (lf 828762948696850582) (lf 68725987057693) (lf 3391859)) (node (lf 47832446984211) (lf 581699) (lf 7047274537) (lf 126454307012636)) (node (lf 15100813457) (lf 14832738445) (lf 1711436585126035516) (lf 126457662455886)) (node (lf 11611234445) (lf 1761367) (lf 3350935) (lf 11611234445))) (node (node (lf 5033287691) (lf 136901614297257) (lf 6376087639) (lf 3539325)) (node (lf 119307817394327) (lf 56630687948871) (lf 129207851638955) (lf 11677491246)) (node (lf 56628540153895) (lf 114363102478478) (lf 3416479) (lf 128657491050586)) (node (lf 96768768655502) (lf 118761685827734) (lf 3457359) (lf 96768768655502))) (node (node (lf 13892722831) (lf 103916399648923) (lf 15101206689) (lf 119856431841296)) (node (lf 119859250954395) (lf 14027399367) (lf 1135037413527748780) (lf 123157516910646)) (node (lf 12416524455) (lf 123709085573321) (lf 3326235) (lf 16644882534)) (node (lf 97318323159184) (lf 136903762043081) (lf 3539291) (lf 97318323159184))) (node (node (lf 7674638247921714299016) (lf 139100906021037) (lf 1892455) (lf 15369175064)) (node (lf 1318945) (lf 129206509478091) (lf 2007157) (lf 16644522042)) (node (lf 90068884478223274941366282) (lf 120410953392339) (lf 3457327) (lf 90068884478223274941366282)) (node (lf 7852204085) (lf 120410684874907) (lf 3211625) (lf 7852204085)))) (node (node (node (lf 1368207) (lf 101167352037526) (lf 123709890977949) (lf 3539315)) (node (lf 14429659287) (lf 630857) (lf 1117020816129425608) (lf 11677319203)) (node (lf 417827) (lf 52232104534087) (lf 2072825) (lf 119861129461846)) (node (lf 15906349229) (lf 47834326425623) (lf 3506497) (lf 15906349229))) (node (node (lf 1155085) (lf 833265998702641304) (lf 53332555800657) (lf 3441023)) (node (lf 1269787) (lf 14430052551) (lf 1062978719843958954) (lf 123156980039726)) (node (lf 127005338443943) (lf 53331750412365) (lf 3547567) (lf 15369764960)) (node (lf 3288719401) (lf 53332287348809) (lf 3359063) (lf 3288719401))) (node (node (lf 1433743) (lf 103366643761306) (lf 106993846205060452603936802) (lf 128652524994576)) (node (lf 85837127663781805736280076) (lf 15638077641) (lf 7047094321) (lf 128655075131446)) (node (lf 15637815465) (lf 123709085524113) (lf 3227941) (lf 16913465468)) (node (lf 3959857203) (lf 136903762026649) (lf 3440993) (lf 3959857203))) (node (node (lf 5570224147) (lf 516151) (lf 1612345848116297766) (lf 138548666662936)) (node (lf 2214830097) (lf 128656686547147) (lf 1135041811574325428) (lf 14630469699)) (node (lf 129205167038635) (lf 14631485651) (lf 3359031) (lf 129205167038635)) (node (lf 12148170901) (lf 990912328639266970) (lf 3391851) (lf 12148170901)))) (node (node (node (lf 1630375) (lf 3825655849) (lf 121510733389981) (lf 3449251)) (node (lf 1499287) (lf 1876169) (lf 1925227) (lf 15033172003)) (node (lf 1482921) (lf 12322848423588720623686) (lf 3162371) (lf 126458199326806)) (node (lf 11142112670088899674150) (lf 12617996333166656798742) (lf 3195205) (lf 11142112670088899674150))) (node (node (lf 94568470151309) (lf 1531963) (lf 12986944728738600517664) (lf 83572547584016)) (node (lf 50031738707987) (lf 15503843527) (lf 7315742765) (lf 128654538260526)) (node (lf 127005875364007) (lf 6510223439) (lf 3244303) (lf 138553498501216)) (node (lf 401453) (lf 12691760790363645214744) (lf 3539287) (lf 401453))) (node (node (lf 1187857) (lf 4094124077) (lf 827491) (lf 95667712540696)) (node (lf 10805797007) (lf 50033081294923) (lf 202317119488048) (lf 113262180548666)) (node (lf 32438747504683) (lf 50033618231379) (lf 3162407) (lf 32438747504683)) (node (lf 92484965266054652776169490) (lf 1794139) (lf 3539297) (lf 92484965266054652776169490))) (node (node (lf 15944596496403) (lf 4094107681) (lf 127008828350631) (lf 102265050841116)) (node (lf 53328528744465) (lf 6241787981) (lf 1121530463204868280) (lf 15435874371)) (node (lf 128655344107691) (lf 7852466261) (lf 3211577) (lf 128655344107691)) (node (lf 31339772796967) (lf 53332555817037) (lf 3244397) (lf 31339772796967)))) (node (node (node (lf 900812294652559497) (lf 11511025036863824265240) (lf 9298167940976408625308) (lf 3391869)) (node (lf 1253401) (lf 125358554317000) (lf 1630362445917470762) (lf 2031651)) (node (lf 1876149) (lf 114912858300615) (lf 3260675) (lf 123159932829786)) (node (lf 96218744414351) (lf 119311441649815) (lf 3162443) (lf 96218744414351))) (node (node (lf 1215997189231337482) (lf 11584834534455804051482) (lf 15101305041) (lf 102264245534736)) (node (lf 12550643867) (lf 5973352521) (lf 110016824868412175078228012) (lf 12214362166)) (node (lf 3825606697) (lf 6510223433) (lf 3277079) (lf 2031717)) (node (lf 97318524526737) (lf 119311441764505) (lf 3391835) (lf 97318524526737))) (node (node (lf 97317584773257) (lf 8389107765) (lf 1876195) (lf 113259898847256)) (node (lf 10738679958) (lf 99739700883462732043010058) (lf 203417436569682) (lf 12483076154)) (node (lf 58827831894059) (lf 50033618214931) (lf 3326251) (lf 58827831894059)) (node (lf 1482805) (lf 12765570287955624935450) (lf 3359079) (lf 1482805))) (node (node (lf 116560313417877) (lf 1441185969646010400) (lf 127558852591782) (lf 119857237147676)) (node (lf 10805813393) (lf 15906480331) (lf 68726792364093) (lf 117661569302606)) (node (lf 7315234859) (lf 16443416787) (lf 3440955) (lf 7315234859)) (node (lf 11437260579666835849238) (lf 68725987057749) (lf 3482023) (lf 11437260579666835849238))))) (node (node (node (node (lf 1368201) (lf 101167352135846) (lf 123709890978005) (lf 3424627)) (node (lf 1252030384833749010) (lf 614467) (lf 13282128667113555558440) (lf 128653330300956)) (node (lf 1008894837687255184) (lf 8707854109071898132620) (lf 1139544861982818492) (lf 128656685744206)) (node (lf 15906218155) (lf 48934106587207) (lf 3375425) (lf 15906218155))) (node (node (lf 2885902347) (lf 136901614297241) (lf 6376087631) (lf 3359103)) (node (lf 7969822190145161576596) (lf 118211393167559) (lf 129758144512202) (lf 113261375242286)) (node (lf 56628540203047) (lf 114363102445710) (lf 3449251) (lf 16644784218)) (node (lf 96218677297294) (lf 118211594469526) (lf 3490127) (lf 96218677297294))) (node (node (lf 11745239183) (lf 102816351084699) (lf 1013430876934635680) (lf 123154966773776)) (node (lf 1286173) (lf 14564270279) (lf 7315726417) (lf 12214640694)) (node (lf 15637749927) (lf 114912858284177) (lf 3522845) (lf 138553901154406)) (node (lf 1466419) (lf 119311441666201) (lf 3318163) (lf 1466419))) (node (node (lf 3422724115) (lf 139100906021021) (lf 57731273482311) (lf 126454038577176)) (node (lf 18143888220177) (lf 129207314784459) (lf 8389566549) (lf 138550948364346)) (node (lf 90068884532266470469812234) (lf 119861130461395) (lf 3506479) (lf 90068884532266470469812234)) (node (lf 7852236853) (lf 120960977617098) (lf 3309929) (lf 7852236853)))) (node (node (node (lf 1630351) (lf 100617260679318) (lf 139103053766869) (lf 3277173)) (node (lf 12282175639) (lf 11953940565911115726914) (lf 1117020816129425576) (lf 12214255651)) (node (lf 811043) (lf 43435743043599) (lf 2072801) (lf 123159664394326)) (node (lf 1433647) (lf 52232641372183) (lf 3522881) (lf 1433647))) (node (node (lf 15944059559947) (lf 1116994424628740248) (lf 53332555800609) (lf 3473791)) (node (lf 50029725442067) (lf 15503794375) (lf 129207784521898) (lf 11677769774)) (node (lf 12282306727) (lf 5436465229) (lf 3383707) (lf 126458870415456)) (node (lf 3288719377) (lf 53332287348761) (lf 3408215) (lf 3288719377))) (node (node (lf 1695887) (lf 102816283967642) (lf 15436906723) (lf 16644177936)) (node (lf 121508719763613) (lf 14027399305) (lf 202317388120144) (lf 16644489270)) (node (lf 15637881001) (lf 941365585509941392) (lf 3260709) (lf 15637881001)) (node (lf 32439284424723) (lf 123709622395033) (lf 3473761) (lf 32439284424723))) (node (node (lf 3422773267) (lf 516143) (lf 1612345848116068390) (lf 10469269532)) (node (lf 53328528777233) (lf 128657491853515) (lf 16712016089) (lf 15033172035)) (node (lf 129205167055019) (lf 5973385299) (lf 3408183) (lf 129205167055019)) (node (lf 12685090997) (lf 120410617757850) (lf 3441003) (lf 12685090997)))) (node (node (node (lf 891803995751956616) (lf 3825655833) (lf 139103053766813) (lf 3187075)) (node (lf 1761431) (lf 1745101) (lf 59930565173323) (lf 1876003)) (node (lf 1876137) (lf 12322848423588720623630) (lf 3187075) (lf 128657222615126)) (node (lf 11142112670088899674126) (lf 12617996332616565440534) (lf 3227973) (lf 11142112670088899674126))) (node (node (lf 1171471) (lf 33539064422427) (lf 12986944728738600452128) (lf 85771570872336)) (node (lf 50031738707979) (lf 15503909063) (lf 68726792478765) (lf 16644423726)) (node (lf 15503581351) (lf 53331750412305) (lf 3490065) (lf 15436914790)) (node (lf 3288670225) (lf 12691792317210304249880) (lf 3178841) (lf 3288670225))) (node (node (lf 82209907429036952849072140) (lf 4094124061) (lf 860261) (lf 100065759117336)) (node (lf 10805764239) (lf 58829979639883) (lf 7852548179) (lf 117660227125306)) (node (lf 58827026571307) (lf 5839167571) (lf 3162411) (lf 58827026571307)) (node (lf 102816619602099) (lf 51133398278219) (lf 3162467) (lf 102816619602099))) (node (node (lf 29139004497941) (lf 4094042145) (lf 127558852821190) (lf 10469531676)) (node (lf 6509830169) (lf 7315628109) (lf 2072701) (lf 15704342595)) (node (lf 1417261) (lf 7852499029) (lf 3326265) (lf 1417261)) (node (lf 30239992635415) (lf 68725987057755) (lf 3285391) (lf 30239992635415)))) (node (node (node (lf 5033271307) (lf 101717107974297) (lf 6510338139) (lf 3416479)) (node (lf 48929945346069) (lf 1630279) (lf 1630362445917274154) (lf 16912449571)) (node (lf 125356406571176) (lf 114912858300559) (lf 3293443) (lf 14630559834)) (node (lf 792729753094504590) (lf 118211661586583) (lf 3342667) (lf 792729753094504590))) (node (node (lf 1216014781417381898) (lf 11584834534455803985946) (lf 15101304993) (lf 9664225296)) (node (lf 14698127515) (lf 7047094345) (lf 139104127639757) (lf 113261912113206)) (node (lf 7046832169) (lf 6510223377) (lf 3522841) (lf 2031845)) (node (lf 97318524493969) (lf 123709622509769) (lf 3440987) (lf 97318524493969))) (node (node (lf 114909770817673) (lf 8389107757) (lf 1908965) (lf 117657945423896)) (node (lf 10738679950) (lf 99740291179273090748661770) (lf 203417436569650) (lf 15369453626)) (node (lf 58827026554891) (lf 5839151123) (lf 3359023) (lf 58827026554891)) (node (lf 3825639475) (lf 12765570287405265141786) (lf 3408231) (lf 3825639475))) (node (node (lf 1237015) (lf 1441185969645944864) (lf 127008761233574) (lf 123155772080156)) (node (lf 15100813469) (lf 14832771277) (lf 1711436585663037532) (lf 119860592590926)) (node (lf 7315365933) (lf 14295916693) (lf 3473723) (lf 7315365933)) (node (lf 11437260579116744491030) (lf 53332555767837) (lf 3506545) (lf 11437260579116744491030))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d3e0dd81b10c71 0x1d4619a84230629 0xc923a9c2cb0539 0x17723aac329058a) (w 0x18a42c345dd8c52 0x1d661a183248eaf 0x14b42c7475b8096 0xa023aec2810b1f)) (q (w 0xf1c14e475f8376 0x1d86314855e878f 0x1d8e137826d0d41 0x142a2e6c6150b99) (w 0x17223b2c52f0c4e 0x18a431347678c52 0x10e43b4c50b0b92 0x1db631485788ed7))) (q (q (w 0x11c42f1c5290bc5 0x157e3ab855e8edf 0xc9a3b8c1470925 0xbe43a947738016) (w 0x17e23bac3270ea7 0x1de631387778c52 0xd1e1a183470539 0xb3e18f82cf002d)) (q (w 0x12f42cb86130be9 0x174c29b44bd851e 0x69a2cbc5ff0a6f 0x49c0ca45f582de) (w 0x1df63b085f88ef7 0x142a3bfc1b10501 0x3d421c47818c62 0x9b435d40f5867e)))) (q (q (q (w 0x1084386478384d6 0x109438e4785883e 0xca23c2c7850e1e 0x5740cb47758eea) (w 0x1e2613586a28f0f 0x4dc23e478b84de 0x1e3e08280e08f1b 0x38a2b5c6170ad5)) (q (w 0x96413d47918132 0x1e563b685868f27 0x19f433c82e90d0d 0x14a42b281988f2f) (w 0x1d4e1bc87528f33 0x3723cdc13508f1 0x234070479d811a 0x1e8602980de8f3f))) (q (q (w 0x17423d1c26b04fd 0x1e9e2c687a58ba6 0x17f42d247a9886e 0x169e2e985a68b4b) (w 0x149c2b847ab8ace 0x16ee31485ba8ae3 0x14ac2c047ad8b92 0x160630f857a8a57)) (q (w 0x1cd2295c52b0b85 0x166a3d7c6db04ce 0x1ec62a9828f0a46 0xc823d9c3450539) (w 0x10243d947b58562 0x18b6316850a8f67 0x15921dec3bd078d 0x1e642c543c78a52))))) (q (q (q (q (w 0x108c214870e8f33 0x1aa421086ac8f6f 0x1eee1a0829c8f73 0x1ef636084250d85) (w 0x161c2b6c6290ad9 0x16c23e0c1fd0f7f 0x18a42d647c38c2a 0x15942fe862e8b5b)) (q (w 0x15a22b2c1990a16 0x1f0c2d145698a5a 0x1f1609a820e8b47 0x17223e3c4130539) (w 0x187c30e47c98b5a 0x14bc2bc823c8f97 0x1f3e3d187cd8b0e 0x4442ba86190a95))) (q (q (w 0x1f4e28786d08fa3 0x47a3eac0530345 0x164c14747d78e26 0x1f6e3a0811e8fb3) (w 0x148e08885230aa5 0x1386292860509c1 0x9fa2a9c769086d 0x30c07147a78f4e)) (q (w 0x1b6c21086d68fbb 0x1f8602980e28fbf 0x8f22b7c5810add 0x108421b47e383a2) (w 0x1f9e31485a08fcb 0x187c2de47e98b92 0xf6c2d7c5af0b7b 0x1fb609a81a68fd7)))) (q (q (q (w 0x1a2a3f7c35b0e45 0x189a3f8c25904ae 0x1d5e285827f0eae 0x95c34247f384c2) (w 0x98435c47f58dc2 0x1f4410e47f78ce2 0x1cc23fcc73d0fa3 0x174c31847fb8896)) (q (w 0xb2c17c83508c63 0x17ea165c3270652 0xfec38e47fd8a52 0x13123ffc67f0e6a) (w 0xd42400c4610602 0x17aa401c293052e 0xad419345eb8c52 0x8c408a822e900b))) (q (q (w 0x8c60d78280845f 0x14240d787990501 0x201e1a983ee8f33 0x1854303480985a6) (w 0x202e17c82ee8c0f 0xc9a301c6290c05 0x3ec06e46298566 0xbb2407c08d101b)) (q (w 0x20461f483ef05f6 0x1e62409c2b3002d 0xbfc20e4799824e 0x7a40f7824a883b) (w 0x1f363e6827c902b 0x205e38084270e39 0x152440cc6170a29 0x57c40dc1110006)))))) (q (q (q (q (q (w 0x12431e415782ae 0x187c302415f8daa 0x181430f85de903b 0xe3c302c4e308e2) (w 0x157c13f438b8716 0x6bc12c838f832e 0x1454001455f8a12 0x4c19345158a2e)) (q (w 0x15ec0e8823a8a2f 0x7fa40fc5610a4a 0xf1c0ca456f8ade 0x208e0c081749043) (w 0x161c29785790fc5 0x7440fd452f8f46 0x209610b866a8af3 0x9f4413c795047d))) (q (q (w 0x1b940ae86b69053 0x1b1421186be9057 0x1ccc2118708905b 0x1c2c2118734905f) (w 0x20ce06183e89063 0x205c20f84230dfd 0x14240e88242902f 0x20de093819a906b)) (q (w 0x197a296c52d0b05 0x49c2384583842e 0x113e22e844e9073 0xca241dc04f01c1) (w 0x108437e483d85d2 0x1e14174883f8e02 0x6cc26a48418f6e 0x1ddc2d04843867e)))) (q (q (q (w 0x14a6294858a8b43 0x1dde28482570f99 0x68a2bdc57b1069 0x52c40947cd82de) (w 0x14a42fd414b8286 0x17ee0e887768a53 0x138a3bbc037032d 0x103c3e3484583a2)) (q (w 0x1edc41f440f87ce 0x20de28488368f8f 0x20fe13e87bf03f5 0x15fc2f8c5fd0be1) (w 0x68a2fec8350942 0x17b20c4c1830312 0x14b411d48478c3e 0x1df63be81969093))) (q (q (w 0x20b2425c44b0e2d 0x108c36d484d809e 0x13c40b484f8daa 0x1584292857a90a3) (w 0x1cbc21187048af7 0x167630b859c90a7 0xb7614782dd0b26 0x1d7a3d9c4070f65)) (q (w 0x12cc282475f8a12 0x215e222832690ab 0x2166027801101c5 0x1784250830d08e1) (w 0x158c29285270bda 0x112c0ae819b0ac2 0x110c070430d8a12 0x149e25984d28a4b))))) (q (q (q (q (w 0x3722b1c6150bc1 0x10241f545e18886 0x1026204829c8bdb 0x4430ac015074d) (w 0x2176029832490b7 0xe9242fc44501c1 0xbec1f44861802a 0x219608c81c490c7)) (q (w 0x17f23a9c7530749 0xefc14e45fd8896 0xacc1d348678772 0x21ae089823290d3) (w 0x702436c4070811 0xe820e0c1c30226 0xdec1b541c3863a 0x21c62f8849e90df))) (q (q (w 0xca23ddc3450f75 0x20642c9487380a6 0x1c9a2c9c28f0006 0x44240cc709084e) (w 0x108c39848758f62 0x108c35648778e0e 0x1e9c21a48798d4e 0x21ee19f84388f4f)) (q (w 0xfaa2ffc5d30bfd 0x1f3a209c41305ce 0x1efc14047cf84ae 0xc1403247bf83f6) (w 0x218c1f7406585fe 0x218e23a844e860b 0x18aa43ec7690869 0x142c1ec887f8b7a)))) (q (q (q (w 0x220e20f83f71103 0x221616a82d90b25 0x221e16682c508f9 0x9f2444c2ed07cd) (w 0x30c125488b84c2 0x223e259849a911b 0x22461ca87c90871 0x224e28682590da1)) (q (w 0x164e1ae83550b25 0xf2e1e783cb0539 0x1cd41e7c50d0e65 0xa741b282ea912b) (w 0x22661fb83dc912f 0x142a44dc50f04d1 0x1eb421a489d8c56 0x12fc253489f87b6))) (q (q (w 0x382450c2e5097f 0x229602488a38202 0x13422e8c5ff0ba1 0x154408884850372) (w 0x97c14785990b8e 0x13fc282837503ce 0x38a0f3c5f90c36 0x30c02485ff812a)) (q (w 0x18a2453c7630f16 0x108435486298092 0x120c19e84ce9153 0x3f405e80de9157) (w 0x1fdc457c049115b 0xa0c35386390f16 0x50419a833f0502 0x161c0dc84d109a6))))))) (q (q (q (q (q (q (w 0x22b43fb48b18bf2 0x12435583f70a0a 0x229e27b878b114e 0xff40f388a90869) (w 0x17942cc8487051e 0x152c2a886190b8e 0x9fc0f1825f0222 0x1a9c31c88a70502)) (q (w 0xcd419d833f067a 0x1a9426884d30656 0x17242c386af0d1a 0x13dc458861b0bf2) (w 0x4441ba87b083cf 0x1a3435288b1086a 0xcf419d85c90d5e 0x22a430d86b909fe))) (q (q (w 0xcd4353833f0c72 0x143435b45e58656 0x37a2f2c5e50f63 0x22a607e88a7817e) (w 0x141435580490fee 0x1ae4215841f10f2 0x179412e8504915b 0x79c3a788ad086e)) (q (w 0x79e30d85c90d72 0x179621c87e90629 0x16c62d885cd0869 0x16ca2e6c335099d) (w 0x19c2318c50b0c62 0xfdc1fc86b904ce 0x4bc111820c84cf 0x22c61fb887c915b)))) (q (q (q (w 0x187630e861f0c55 0xa3a27fc4ff0a16 0x186c280459b8b36 0x20c07b88908c3f) (w 0x22ce07280dc8c57 0x189e31387670865 0x14122d9c5d30b65 0x18ca30ec50b0c3a)) (q (w 0x142c12187678a5a 0x15ce2c885728487 0x22d628581fb0c66 0x22de1d080130745) (w 0xc8245cc0f710f9 0x18e245dc325001e 0x96c11e48bd8082 0x23060248638917f))) (q (q (w 0x822461c33509a5 0x142a462c2070022 0x52410647798ef2 0x2326009820e918f) (w 0x232e23b801508f1 0xad423f48cd8902 0x11dc3b8847e919f 0x234600683268ee3)) (q (w 0x22ea469c0f90c71 0x235614e87bb05ca 0x23022ccc599051d 0x189c28548c181f2) (w 0x235e02080e08c4f 0x3e431c88d9812e 0x174c2e148db81ca 0x174e3b3850a8b87))))) (q (q (q (q (w 0x8f23b3c2eb094d 0x230419248dd8ba6 0x142c43f83da91bf 0x2386152831490ff) (w 0xe82471c2a50ea1 0x85c14048e58562 0x13b623184ec91cf 0x1232247c45f091d)) (q (w 0x117c248448d88be 0x124e22f84928923 0x592262c4610989 0xa1c17041658216) (w 0xb7e14382de85c3 0x121a0b3c10b02cd 0x116c275448788ae 0x43608681d489d7))) (q (q (w 0x58a0eac28906c5 0x42409441638216 0xd8e087844c8253 0x2262226c08f1159) (w 0xaa41674899883e 0xb3e13587928553 0x55a3c9c69d0ff1 0x108444841578216)) (q (w 0x221614388848ff3 0x22c22f2c4230bc9 0xa242c94891883e 0x227e20f889e8b27) (w 0xa315c3af0c55 0x1484001451f8a3e 0x146628c80028a43 0xa28dc51b0005)))) (q (q (q (w 0x152408840038a3a 0x15262a581108a3b 0x4422a5c54d0221 0x1544088454d8a9e) (w 0xa3e2ca828e8223 0x142a2a7c6330a15 0x164429c450b8c5e 0x14fe2c8853e8a73)) (q (w 0x175a2a3c5910a8d 0x185c29845518c2e 0x155630b85548a63 0x14622abc6170aad) (w 0x18642a445198c32 0xa3e30c828e8a93 0x152a28dc6130a35 0x17dc001454b8c26))) (q (q (w 0x15362fb854c8007 0x166228fc5c70a3d 0x16142a245918b8e 0x15762c2855c8a8b) (w 0x14822bbc5850aed 0xa2c1b145218b0a 0x1174228436388aa 0x161614f832088a3)) (q (w 0x5ca2cac2d711c1 0x93c12585998306 0x175e3b285868b8f 0x22ea2fbc77909a5) (w 0x168c18d461385c6 0x18662d783de8c2f 0x1ad444785f10a15 0x18ce12f85228c5f)))))) (q (q (q (q (q (w 0x36a456c5d70501 0x56443a48b180fe 0x1ad4259861c91c3 0x17de25985f68c3b) (w 0x2212474c2f907cd 0x163c13e48eb86c2 0x23be03f839691db 0x1894478c58f0505)) (q (w 0x136e26d850291e7 0x37a47ac09501b9 0x61c26248f7809e 0x23ee25384af11f3) (w 0x38247ec0830725 0x16442f348ff801a 0x240e17483ea9203 0x81a482c0c307d5))) (q (q (w 0x4c194490783b6 0x1e7e081879e9213 0x382485c09701c1 0x145c070490d812a) (w 0x12ec25c8874921f 0x24460e384de90eb 0x133a489c779099d 0x2b41f549158966)) (q (w 0xb4c1f3491785a6 0x169c1cb831506a6 0x246631687810f86 0x1d5a47dc2e911f5) (w 0x144435b491b84b2 0x247e00783a6923b 0x1e9a490c6b1023d 0xb5c440492381e2)))) (q (q (q (w 0xf6418584329103 0x1f0c2de87a50722 0xc2e316889d0f02 0xc2a313c3350c4d) (w 0x2341d1430b86b6 0x249e07b827c924b 0x18e2494c36b0741 0x39421b83370202)) (q (w 0x24b615584769257 0x1482497c08d0749 0x148618c8315004a 0x752498c04101bd) (w 0x1ce26f84dd00e6 0xc6418a802505c1 0x24ce15b83a483ab 0x24d617b82f30935))) (q (q (w 0x3722f4c5230bd1 0xabc23f49378186 0x248e12b8922855f 0x93449cc1eb03b1) (w 0xab414e493b849e 0x24fe2c38280927b 0xfaa4a0c2a50721 0x994490494385da)) (q (w 0x25163d287e484cb 0x101406d80bf0ce1 0x1fc18c8437006e 0x1e0448c85a50f4a) (w 0x121a48cc2a50a16 0x13e426784d3027e 0xfa41b1835309ba 0x2fc2a885e71232))))) (q (q (q (q (w 0x19c43ec859101f6 0xeb420284010caa 0x10e421b83af0756 0x1e0430387fd0f4a) (w 0x1abc19a862d0a16 0x1ae424a86ad0d4a 0x3741a988ee9233 0x22406d48ef87d2)) (q (w 0xfac1698317006e 0x3dc3388655017e 0x142c2d280e501e2 0x24663568919066a) (w 0x251619a89450f01 0x104620a84110539 0x105606f800b01b9 0x3c43388947817e))) (q (q (w 0xc0c47c494981ca 0x251247cc4a7095e 0x1ab448c83f11292 0x152c2ac81649233) (w 0x156604b89328a97 0xab44a2c0970749 0xfa41f582e7112e 0x10141d48671017e)) (q (w 0x1e043d284370872 0x1ae418486b1066a 0x253604b80dc9297 0x3bc45e494f81ca) (w 0x2fc04b867101c2 0x3be4a580e5129e 0xfc445ec3350aa5 0x1ab448c86a901de)))) (q (q (q (w 0x3944a686a89297 0x253c1f088b6929f 0xfc44a586270752 0x1ab448c86a901de) (w 0x7542ce87d881df 0x1adc28680ee9233 0x240424340ef8d56 0x4fc16083fd0802)) (q (w 0x133c26984370872 0x142c3c087fd0f4a 0x16862d084d29203 0x3f401b874f062e) (w 0xfac06e80e305a6 0x12cc480494b817e 0x1abc232833512a3 0x254e35c86b50d4a))) (q (q (w 0xb4c26e84f90935 0x2fc1f483eb06a6 0x10da4aac4050ce2 0x1e944aa8957866a) (w 0x22743c08607108e 0x254c359844b0c5a 0x1ab435c86b50d56 0x2c06f495381de)) (q (w 0x19c24a5c0bf1296 0x12cc072894b01e2 0x252e19a86b90d6a 0x133a4acc0370631) (w 0x23363fe84b3119a 0x1ab4355894b12a5 0x7a40ed494b81de 0x4e44a9c20f041a)))))))) (q (q (q (q (q (q (q (w 0xa94354495b812a 0x48400a8471074a 0x7443508095041e 0x14344a5495d838e) (w 0x2334285494b8d6e 0x233635c83350d6a 0x1a8c338895d117d 0x22fe05680c3017e)) (q (w 0x253c06f82a512b1 0x10cc1d488bf01ca 0x16943d288bd066a 0x142c3c085630b02) (w 0x1acc225862d113a 0xfc435a86b9119a 0x3bc228894b0a1a 0x3be35586ad0d6e))) (q (q (w 0x22f61e283bb0539 0x129c25784c302e1 0x22fe244892c8987 0x10ca466c09b1265) (w 0xa72496c3fd0756 0xf9a1e6c3d1079a 0x96413e43d186d2 0x253e12c87a29297)) (q (w 0x141225fc2e7097d 0x155c0b149598996 0x181c26e41638a3a 0x1444077495d8c5a) (w 0x2b420a40ef8d6e 0x17242e1892b07b6 0xebc32a87650f02 0x1ae41fb835b0616)))) (q (q (q (w 0x154a185c6ad01de 0xc2c354833511b6 0x1ab407786b907ee 0x3be48e86b70a1a) (w 0x223a185c2d30959 0xd64475492b8bd6 0x257e12c87a691d7 0x3724a0c35b1281)) (q (w 0x18c44a04961815a 0xc0c17e83e68c63 0x259617f829c92c7 0x37a48ac3351229) (w 0x39407886710182 0x9960f7826492cf 0x220c1c882d30b09 0x3f406f458586b6))) (q (q (w 0xa5c1e849698092 0x25824b5c8fb11f2 0x170c1c983db00fe 0x16124b6c0e50b66) (w 0x17242d984330656 0x11da2c2c7650f02 0xac16e496f8562 0x1e044b6887c92e3)) (q (w 0x236c448496d86b6 0x25b435448918752 0x21f2448c3a91122 0x1ae444886ab1292) (w 0x224635683a90a1a 0xe924a4c18702e1 0xb7a3b9c2b30ee6 0x37216fc7d90b3a))))) (q (q (q (q (w 0xc8414f839700fe 0x37a4b6c0e5015a 0xebc47e49739182 0x25d6022832491fb) (w 0x172421b832b0ee5 0x3bc35388db0eca 0x25de44886ad11b7 0xa421b833b05bd)) (q (w 0x172416983db12da 0x1f0c2de83ad0756 0x22742c287651106 0x1a9c35286af0c5a) (w 0x1ae424a835b01de 0x237c0f340298a1a 0x1d94441825f05a6 0xa435a861d0966))) (q (q (w 0x143435c80ef0d4e 0x3944b9402986b6 0x17241ed8437015a 0x1a9c44e87650b7a) (w 0xad419442df81de 0xb7a46fc8c10b0b 0x1aa41ad80290656 0xa635686ab12ee)) (q (w 0x18e216fc32b0aa5 0x172421b833f12ea 0x25b607786a70eca 0x25b24b5c2e912d5) (w 0x3bc35382e911be 0x79c460896692db 0x1d9412c825f0d46 0x1a9c35a861d0966)))) (q (q (q (w 0x25b20f3c6b901de 0x25ac22788df05be 0xa446d81e705d2 0x1ab407786a70a1a) (w 0x10441f540299122 0xa4c153892883cf 0xb7e17488ba854f 0x1ada30ec2b111a1)) (q (w 0x6e429140298052 0x13c0714891836a 0x1d6617287589183 0x8223aec75d0ba9) (w 0x174421c48db8116 0x120430e832b099e 0x1746158896f08fe 0x1ff424e88ab12e1))) (q (q (w 0x2274285862f108e 0x3bc35286af0896 0xca230ec6b50966 0x1aac17482b3009e) (w 0x1a9c356802907ee 0x1744359462f81de 0x1ad4228861d0966 0xff407786a70c5e)) (q (w 0x1ab401483f70802 0x113c26188fa8ba3 0xacc194800b1266 0x18be17483eb0182) (w 0xac41d2801108fd 0x18bc228861d0d66 0xff41f885d10752 0x1aac20286710802)))))) (q (q (q (q (q (w 0x1ab401486b907ee 0x24022e8c0ef0d4e 0x1abc30e84b3067e 0x128230ec6b50d4a) (w 0x22c41c9462f82c2 0x18e42d9804901fa 0x3bc353861d0f02 0x174435486ab017e)) (q (w 0xfac17483e906a6 0x1a9c35583f1017e 0x1004202867101de 0x1ae401483f707fa) (w 0x20744aa45d18d5a 0x1ad4225889d108e 0x19c405f83eb05d2 0xfdc35583f1080a))) (q (q (w 0x3bc35386ad0052 0x174421689508c3b 0xfac17486b50c3a 0xfc435286af017e) (w 0xfdc35584050ce2 0x1a9c35680290d72 0x4e4467402981de 0x4e415a847c885b)) (q (w 0x18761bc836a8ba3 0x1dc2014c7b10051 0xe9223bc47705a2 0xc0414e47718022) (w 0x22c61ad83928f63 0x22921dec3bd125d 0xa407b86550112 0x234c07786a70d5a)))) (q (q (q (w 0xe42014c6ad0052 0x247401440ef86b6 0xf642d783968053 0x169c2f945af86b6) (w 0x234e296823e8be7 0x38246fc2d311c5 0x2cc1ed49018116 0x24be1d786a89253)) (q (w 0x108407180970d81 0x39406f49518d8a 0x14444a8876492ab 0x259e13f85870d9e) (w 0x1b124b6c26104de 0x10144b8c6cf0a22 0x12742f5861b0a0a 0x12cc23f86cb0896))) (q (q (w 0x54c0b786cd08a2 0x38c0098011034e 0x25b435082610f06 0x9844aa896712aa) (w 0x259e28686ce92ab 0x25ce202896d8da2 0x20b419b8975886e 0x1b142c687a50d7e)) (q (w 0x25e615983a492ef 0x1f9421d86c10752 0x16343d2833f12e6 0x40431d89770d8a) (w 0x195a21dc27f0206 0x101421a83af114a 0x25b4210858d0f4a 0x1b1419382b30d82))))) (q (q (q (q (w 0x14742ab81668fcb 0x6c40d286a092e7 0x18c08349778352 0x25ee04480c301be) (w 0x25f6128824d0d75 0x1e9a4afc3f712bd 0x143444986d107ee 0x10404480e092ff)) (q (w 0x3e407b863b0cae 0x12ac366498181ca 0x25f24c1c4b10966 0x260a4bec27f129e) (w 0x1694269831705a6 0x54c0cb49858ffa 0x142c1e38985130f 0x26261e183a4930b))) (q (q (w 0x6c43b183391309 0x18ec350850f0da2 0x261c4be49858852 0x1b0a4bec58f0ad2) (w 0xb4c1f883f707d6 0x16a42ea8317086e 0x1b1406e80e512fa 0x262e214854e92fb)) (q (w 0x1aec13080bd0ce5 0x262c2c7894f04fe 0x1b14214897d1302 0xcdc0d7826f12da) (w 0x1a8431d89850d8a 0x13c02680410d7e 0x1e8a4bec0370016 0x1e9a4c2c2570bae)))) (q (q (q (w 0x1daa4c5c261080a 0x5bc36649819302 0x263e1ad889e931b 0x101413781b10f4d) (w 0x264607e867304c2 0xe924c9c5110d9d 0x1786005800f0bc2 0xea419b826f1301)) (q (w 0x3c1d286bf0c76 0x2134005804f0082 0x25f436089930d8a 0x25f60b7824e909b) (w 0x1a824c0c8f10b51 0x1aea426c84d009a 0xf6c36180c3129e 0x144a4cac0ad06a6))) (q (q (w 0x26541d181070792 0x17542e4858f0b76 0x3943628405086e 0x19cc02a884d01c2) (w 0x26564c989670da2 0x145423882a30fb1 0x19c26c8033005e 0x140c27380cd0196)) (q (w 0x30c35d825b0482 0x151c29685dd0f96 0x17542e485cb0d86 0x1b142028439113e) (w 0xe9436583a90886 0x216c00a813706a6 0x68c0d281530242 0x26540d481af0d42))))))) (q (q (q (q (q (q (w 0x1af433989670da2 0x39405686c70d1e 0x253a019c84d01c2 0x25b4033c3f70f52) (w 0x1b1436186bb0376 0xcc07f80bf017a 0xce42680e101ca 0x1a84120c0110349)) (q (w 0x19ca12dc1a9035e 0x1b0c3d38405114e 0x14344bf88930da2 0x108407b83af0d9e) (w 0x34c42689930d8a 0x22432b80970d82 0x1e9c13086d08bbb 0xebc36783f90a1a))) (q (q (w 0x1b423d3c0e90d82 0x1e9c362850f0fe6 0x19cc36187bd01d2 0x177435d80bd0186) (w 0x17760448657012e 0x1afa3c6c78d0d95 0x1e9e16982d70652 0xc9c194834305dd)) (q (w 0x1654240878c8687 0x1e363fe85a509aa 0xfec3d4c7d30d89 0x12cc3d447bd87f2) (w 0x17c43c6849f066a 0x1afc3de83dd0b82 0x1b0c36687a70686 0x30c0a9816f0ce6)))) (q (q (q (w 0x1d8c3c181a7017a 0x4c36085dd0a12 0x2b442680970022 0x444bb45dd8c76) (w 0x1d8c3c0478d909a 0x17763c685dc8f53 0x8fc3c6c1530345 0x2b429681b10d42)) (q (w 0x1aec12b87830352 0x177407080fd0ce6 0x14123e9c63b109a 0x143436884cb080a) (w 0x1aec12b878f0d8a 0x177407080fd0ce6 0x1f4c312863b109a 0xcd43f286be9127))) (q (q (w 0x25d444986ce8fcb 0x19cc072878f0d8a 0x21342ee80e101fa 0x30c3e985d50c76) (w 0xacc1f283288fa7 0x1084360889390d2 0x1e3c36287d3105a 0x1f4e31d884d0bba)) (q (w 0xacc1d283790ee9 0x1f34350497f90d2 0xd0e0d483430362 0x21341a1801512ed) (w 0x1f3642689768687 0x16ec36687a707b9 0x25d40d185c902de 0x540d883350d42))))) (q (q (q (q (w 0x2b406283430d7e 0x19cc3de81a901ca 0x1b0c20f87cd01fa 0x3843c786c50fa6) (w 0xd0e31d884d0bba 0xcd41ed87ad12e9 0x25fc1d186bf06a6 0x1b241d483af0d82)) (q (w 0x1b140808657015a 0x19cc3de80e50f1e 0x21342ee80e101fa 0x26344c147a78c76) (w 0x264428286a10966 0x1b3c28686d104c2 0x16ec3e583dd05a6 0x1e9c21a85c90b96))) (q (q (w 0x2b41ea87bd018a 0x1e3c36280fd0ce6 0x177407080e50c76 0xcac3f247a7909a) (w 0x1e8c2c687a512ea 0x1b0c06186bb04ae 0xd0c07e86730f4e 0x39431d878f0d8a)) (q (w 0xd0e42685dd01c2 0x20b4210897f0d81 0x1e3c36283430f4f 0x2134364863b0bba) (w 0x213436487a68687 0xcfc21b45dd8856 0x25fc01986be8f4f 0x1ef61a1884d0d92)))) (q (q (q (w 0x33400f84b90b25 0x98444c850507b6 0x172c2a385bb0f96 0x1a3c3d385d50b92) (w 0x2f435d401f8d8e 0x6ec00f80670ce6 0x1b044b383ad0da2 0xd0c056833f0f7a)) (q (w 0x263a00fc0d30bba 0x7e360801f015a 0x25fc35f83370065 0xd0c42686c9003e) (w 0x25b200fc0d30bba 0x7e00f803387ee 0x41c12b81bb0875 0x2fc35d87830ce6))) (q (q (w 0x34c00f86c30186 0x7e215834300aa 0x19cc35d87831245 0x38412d88a70186) (w 0x442033c84d0686 0x86410d80790062 0x14ec02d80a30142 0x221428f85150032)) (q (w 0xca435f833705b2 0xf741ae835505a6 0x16ec03386c3113e 0x17542e485390a7e) (w 0x1b1c34786bd086a 0xd0c12d807f015a 0x1b041d784210026 0x3840448657012e)))))) (q (q (q (q (q (w 0x66019884d003e 0x1e8c2c687a510f5 0x30c33986bb04ae 0xebc00c86c3114e) (w 0x22436086570842 0x7c070825b012e 0x664b88343109a 0x38407980890cad)) (q (w 0x21341a1801901ca 0x21ec3d287a88033 0xebc06f80e50842 0x25c36080890cae) (w 0x7e426801901c6 0x253c293898d0d75 0x69c367850d0da2 0x173c2c787fd003e))) (q (q (w 0x6ec19f887b0baa 0x108400880df01ca 0x1b040448657075e 0x213400c80e3012e) (w 0x443e68954803f 0x7c31d80fd0ce6 0x213400c80e301be 0x149a00cc97112da)) (q (w 0x794281401f8a52 0x1472019c25d04fa 0x253a02dc1ab035a 0xa72033c259104e) (w 0x9f203cc41b0832 0x1d6a050c2530432 0x7ac12740a385ca 0xfe444f41ab849a)))) (q (q (q (w 0x7ae0b7824c835b 0x1faa12dc37906cd 0x69a077c0ef06b6 0x208c0d34355802a) (w 0x3fc06f435d834a 0xc9a20dc0bd0833 0x1eb41ec443b80a6 0x185c4a04529886a)) (q (w 0x18644a04539854a 0xbf4175453b86b6 0x47a29fc4af0952 0x3c1d245938d92) (w 0x13cc1d245dd81c2 0xf243314617841a 0x69a30cc2170e66 0x114423f46578242))) (q (q (w 0xacc02283228d1f 0xa741c083e88d8f 0x1d6e27284f48703 0x65a3d3c4b109a5) (w 0x5743be47a98ad2 0x223c39a477d8a4e 0x1ef641387a28f5b 0x69c0d4815304ae)) (q (w 0x1f360728509034a 0x39428481a90f9d 0xf2410b86628f9f 0x15f42b881f9105e) (w 0x1f3c0d18153106a 0x4cc1d2882d03a2 0x3843e68121002a 0x2fc36d867f012e))))) (q (q (q (q (w 0x1f1c28480ad0186 0x20fa3e9c04d102e 0x20d23f2c509042e 0x1e360e887cf0f1a) (w 0x38a3f5c2570fc9 0x1f1c3e98823812e 0x12cc3d747d3809a 0xc9c169897b093e)) (q (w 0x4840d2801310e6 0x17ac0a9873103fa 0x93c125897d0ada 0x1f9413e81c70b0e) (w 0x1fc0728509042e 0x30c07180890cc6 0x1ebe02687d30db6 0x38c3d780950031))) (q (q (w 0x1ebe36d804d0186 0x1ebc3c2809712fd 0x1ebe3e9804d0e5a 0x13404b872d12fd) (w 0x85c3df47e58fa6 0x69400c81a90f7f 0x71c3318859012a 0x38c125807f0112)) (q (w 0x9443f287850186 0x1f4c02685090f5e 0xe923d7c0e50db6 0x25c3c247e58c3a) (w 0x1b6c07080df0186 0x25923d7c04d0f5e 0xb141f783eb06f6 0x21cc420835c904f)))) (q (q (q (w 0x20fe04b80130022 0x1ebc11a87d3009a 0x1e341c5856e909b 0x1c3c28481d10896) (w 0xba41f2873110b6 0x5439786c510e6 0x1f3409081370266 0x38405680bf0cfe)) (q (w 0x1f4c026884d01c6 0x89c104438b8f5e 0x202e40583268adf 0x1d4c193484d90e6) (w 0x1d4e159886910e6 0x1e143e9804d0e5a 0x1f0413e438b8716 0x1f062848257042e))) (q (q (w 0x1ebc11a883f0715 0x1f1a1c5c04d0fa6 0x1f4e02687af9216 0x1972491c17b1035) (w 0x7e441783c9042e 0x1e340e8857d0ae2 0x1f340908015074a 0x1b5405687d30a12)) (q (w 0x38c05f86790186 0x13421086fd012e 0x1e361c58423102e 0xe023dfc5090f7d) (w 0x7c4a74305860a 0x4cc3e643818376 0x2fc06a86d50cf2 0xe2c21180ad0186))))))))) (q (q (q (q (q (q (q (q (w 0x1e3441687d3102e 0x1f4c02687908fa7 0x108c37e878d105a 0x8323c6c38b0842) (w 0x14c2ff47d3826a 0x7443df49418f1a 0x128423484d492ab 0x15b42f587fd03fa)) (q (w 0x221c2c3858b0e2a 0x190c1a885830ebe 0x6a403181530e2e 0xb4c17482e30656) (w 0x21cc19381a5034e 0x4c008808912a2 0x39403f8941012e 0x108428480df01c6))) (q (q (w 0x221e3c680530716 0x1c5c36081530bf9 0x68c0e887ce8bfb 0x1c5416982e90bfa) (w 0x5409b86c110e6 0x1f7c33d87cd0266 0x2fc056838b0842 0x221c061883f01c2)) (q (w 0x21ca2fec78d00a6 0x17f4159886907ca 0x14c44380c3107e 0x25c3a945fd8f1a) (w 0x1e34390875380a6 0x108420f85fd0e1a 0x2144070438b8716 0x7e22fec785012e)))) (q (q (q (w 0x161c2b6878d83a2 0x1f3609385090502 0x1e8a3e0c0e90f81 0x1b123e7c25701da) (w 0xde41d246198c32 0x1d7a41fc2b310d2 0x3cc3e6475f81e6 0x16123e6c217035e)) (q (w 0x1a3a428c2e9009e 0x49c3978851056a 0xe2c35681210bfa 0x221e027890c8d1f) (w 0x1a3e443868f0d89 0x243a4a0c04f1009 0x1f04331490f809e 0x14ba3e0c07f0112))) (q (q (w 0x1f0407049518a12 0x2fc36d867f009e 0x221c36285fd0186 0x20b2347c8f70d1e) (w 0x1f060e381d1041e 0x1f3c2c3876d047a 0x3412b8647035e 0x36436d867f0082)) (q (w 0x142405680c3017e 0x1ebc4a6838b0d5a 0x1a3e2fe868f0f8e 0x15ee284857b032d) (w 0x1ebe2578949094d 0x182424087fd1085 0x112422784e308fa 0x54c0ae8877095e))))) (q (q (q (q (w 0x1826211838b0d4e 0x6430481af0af5 0xd4c1f287c112a6 0x340078641074e) (w 0x30c06c86d50082 0x1bf401b85fd015a 0x108c1c586a70842 0x15ee00580dd0d1e)) (q (w 0x19ea304c2b108fd 0xe3c38d8257082e 0xba438b815d0abe 0x6bc28483ef07d2) (w 0x15ee027857a9087 0x3824a4c5fb1059 0x95c414494d8af6 0x2b406187df02ba))) (q (q (w 0xe2c35480df0a12 0xca4174871701d6 0x1a3c21087c70bfa 0x10842c140eb8af6) (w 0x229c33d45838d1e 0x4c32f858301d6 0x10842bd85fd0112 0x209c19240eb8d1e)) (q (w 0x3ac360457b8652 0x25343478421012a 0xe9a075c94d012e 0x6c435645838fca) (w 0x20fc1b545fd8716 0x3ac069868f90d2 0x209e07580d31126 0x41a414c4b10955)))) (q (q (q (w 0x15a40ca4893818e 0x208e4138822929b 0x117422f896f0e6d 0x92c0e387be904f) (w 0x239a067c0e5019e 0x115440d48e78362 0x108c39649658516 0xb241d249678e06)) (q (w 0x95c29742c985a2 0x2b407580e50a12 0x2fc33f80c30db6 0xadc42942d1902e) (w 0x21e40908127002e 0xb42297c38b1046 0xb4641180e30bfa 0x11c425088470bbd))) (q (q (w 0xc3422583130622 0xc361c588790242 0x4e4227838b0f5d 0x574186431192a6) (w 0x214c1f2831110ee 0x20b44a9813910b6 0x21e436d870105a2 0x205c07180c30716)) (q (w 0x6c43de42d19046 0x142443b815d04ae 0xe2c43c80eb01ca 0x113c1c587af061b) (w 0x108c36a89530272 0x2b44a9885b07ca 0xb4421186790186 0x208c40b80e3017e)))))) (q (q (q (q (q (w 0x15fc0d988208623 0x60403288350c82 0x12b41f3815302e2 0x20bc45e896305ce) (w 0x21e440b8509089e 0x208c36a89670716 0xadc004830d0a5e 0x20b433c83a70746)) (q (w 0x30c05f83110daa 0x108c07180ad102e 0x72032c82305a2 0x113c3d7401d80be) (w 0x2b405f8679061a 0x108c36a806507ca 0x205c07180c305a2 0x17e232838b1046))) (q (q (w 0x2522032c823105d 0x20b407580e5042e 0x24cc03283c90cba 0x19e4188805f10a6) (w 0x2fc16884230daa 0x205c07180ad0186 0x13d202fc0971046 0x13cc41740658922)) (q (w 0x4841a9820d0746 0xf1c303819b09c6 0x142411d857f0afa 0x3ac02f80d7006e) (w 0x9641c5887902ba 0xb4400687c085a3 0x112c075805f01ae 0x207c41b42d190a6)))) (q (q (q (w 0x57412c82d1105a 0x21e402f80370a12 0x138a168c8530716 0x211c40e84a11012) (w 0xc3622588370ac2 0x20b418681531275 0x3ac02f80d5006e 0xc3640b838b10f2)) (q (w 0x34106821104f9 0x394284824d04a2 0xb44427830d01aa 0x138c306858f1062) (w 0x3ac06b891f06a6 0xc46429844b00be 0x4840078617105d 0x15a418881530336))) (q (q (w 0x142418684e30c1a 0xd4c1c58879006e 0x17c07580d7123e 0xb4442788530896) (w 0x71c2e3419b9062 0xe2c168884f0336 0x20c4075805f01aa 0x23e41f5419b892a)) (q (w 0xe9441788bd05ce 0x113c4b380d5001e 0x3ac06b819b10ee 0x13120cdc81700be) (w 0x344a942d1831a 0x20bc286819a861b 0x34007847e8337 0xc12189c4510623))))) (q (q (q (q (w 0xc161d383a30556 0x3423e84ef0a25 0x35c0cd8933001e 0xa72256c0eb00be) (w 0xc4c209847d0592 0xd94006800f095a 0x205c4b3819b060a 0x3ac02f80d701aa)) (q (w 0x9fa02fc05f009e 0x1ee206bc1af04b2 0x134a0cdc05f0716 0x1ff442082c99052) (w 0xe042c581530e2e 0x39428480d70abe 0x66c0d9805f01d6 0x1ea06bc33f0842))) (q (q (w 0x141c068837d03e2 0x105c258802d1086 0x127c02b80bf01f6 0x95c42385370cf6) (w 0xe3c2b0856704a2 0xba438b815d032e 0xb6072850905a6 0x15e05f841707d5)) (q (w 0x5743fe82c90e2d 0x1f3c1c7858b02a6 0xb402b867b04ae 0x14243ef80d70e36) (w 0x1e143e380eb01ca 0x66c0d9842100be 0x143438c402d867e 0x11fa164c05f01af)))) (q (q (q (w 0x112438a83058026 0x6644478121024e 0x18042fc85690bd6 0xb4c17487170a4e) (w 0xc8c067841c8627 0xdec04480130cbe 0x142418983ef07d6 0x1fc0cd87c701d6)) (q (w 0x1c6c3c280c301c6 0x33e02f86c100be 0xc4e1f5837b06d1 0x38c1648095019d) (w 0x17c3c2802d0186 0xcfc0cd81b30842 0xb602f87c7009e 0x33e258832b09a5))) (q (q (w 0x1c5c42084ab064a 0x162c0a9815d0ffa 0x142412b87a3071e 0x17c3e380eb01ca) (w 0x15ea164c19b0362 0x1c4c209c7c71082 0x105e02f87850186 0x71c3b08987049d)) (q (w 0x142447387bf0b0e 0x254360441d8362 0x38c03f841d095b 0x19ec16486d70186) (w 0x12408080fd0cbe 0x3ac072802d0c86 0x66c02f87850f8e 0x30c2ff402d8842))))))) (q (q (q (q (q (q (w 0x1efc044865e8593 0x166412581c709df 0x1fc07282c90d82 0x13ba164c0c301c6) (w 0x12b406180e300fe 0x394164824f038e 0x3ac1c580c301c6 0xb401b8421082e)) (q (w 0x149a164c05f0f0a 0x33c45d4417867e 0x1c5c067c8410956 0x1ff411f815302ba) (w 0x1e8c2c3858b0eda 0x2b405f867b04ae 0x1e143e380e50a12 0x10840d882c90fbe))) (q (q (w 0x12b602f80eb0336 0x104e02f84130f09 0x11a4240847b0e29 0x128426a81210892) (w 0x1d842f587fd032a 0x1c6a23dc5870b16 0x11ec4a784ef81ae 0x394284832b063a)) (q (w 0x12b4209871702ba 0x1f7c389802d006e 0x66c21081b10592 0x17c3e382d301d6) (w 0x1f34402871488f7 0x3ec07e865f0c86 0x17fc36082570cf6 0x72425a896489e7)))) (q (q (q (w 0x1284091802100de 0x65411f823b093e 0x161c3b0876d0bd6 0x17fc36084f30f46) (w 0x14242bd82d308f6 0x1a4c3c287c701ca 0x12b4209871702ba 0x1f7c389802d006e)) (q (w 0x66c21081b10592 0x224a016c05f01d6 0x150c01f80bb00aa 0x1464001808b0a66) (w 0x96401688948177 0xc4e18983ee8593 0x11ee02f85850f8d 0x11ec256c1530eed))) (q (q (w 0x12cc39888410956 0x66c02f85090962 0x1e3223dc02d0bfa 0x179c24382150246) (w 0xddc17a82bf0b22 0x141428084d309a2 0x66c284846508f6 0x15b43b0872b0dde)) (q (w 0x1ff42c487cb0b0e 0x3942fe87a30b16 0xb444a82c901d6 0x104c056895088f7) (w 0x6640ae80370e62 0x1cb40cd8509032a 0x17f43d185870ec2 0xb2407580e5005a))))) (q (q (q (q (w 0x49c23d872e89e7 0x1b14016819b09e6 0x2ec071447b805a 0xdc01080ad00de) (w 0x14240cb823b047e 0x17c3c283d50f6e 0x11ec34a86ef0336 0x1e8c2c3876d0ec2)) (q (w 0x3ac072802d0bfa 0x33c39840bb8592 0x1ff405d815302ba 0x3ac07287a30b16) (w 0x17f40cd805f0f8e 0x83205dc2c9005a 0x1f1c42c80cf812a 0x1e1405d87df0186))) (q (q (w 0x80c46042c980be 0x17c3c280c30f8e 0xdc209817288f7 0x9440a98183071e) (w 0xb2423d824b049e 0x3ac072838b0a12 0xb42fe872d0336 0x1e1405d87df0186)) (q (w 0x13c3e3419b80be 0x166412742c980be 0x66c1c589390186 0xb24016872d0826) (w 0x1e1405d87df0186 0x1efc331438b80be 0xe2c12581c70112 0x1b1416480e300fe)))) (q (q (q (w 0x2ec3ef80c30336 0x3ac072802d0bfa 0x20ea016c05f0f0a 0x1444393405f8112) (w 0xb205dc02d084a 0x215c01640eb8a1e 0xb260e887ea8337 0x83a1c5c5110059)) (q (w 0x104e0d3838f848e 0xbe01780311035 0xc605780750195 0x11ee25482fd095d) (w 0x1352279c2a50631 0x98433f45198672 0xb9c2f6452f8e6a 0x14de05e80dc8a67))) (q (q (w 0x9322a1c335062d 0xb4623d84a905a2 0x9642afc8490a9d 0x12c42d087508ac3) (w 0xcd425784a905a6 0x15f636f811e8acf 0x3822bfc0c3049d 0x16860448599809a)) (q (w 0x171e0d1800d0341 0xf8443745df82d2 0xfec479885487c3 0x9222f6c26101da) (w 0x40446b41ef83de 0x180614f847e8bfb 0x1dde0d3816b06b9 0x38a260c4c10951)))))) (q (q (q (q (q (w 0x6241264785809a 0x89c35b418982d2 0x1ee613680188f6f 0x67a0f7c1e903dd) (w 0x1a2a0cfc149028a 0x69a3dec3f707f2 0x1f063dc87bf8266 0x1f023e3c10301c1)) (q (w 0x1edc3dc47c1809a 0x1efa3dbc7c104de 0x1cfc08f47bf809a 0x1f3613786b68f83) (w 0x88c3db87c102d2 0x87e3dc821f044e 0x1e2c111c13312a5 0x1ee4045821f0f6f))) (q (q (w 0x6760ce820e843f 0x1f7e08383c10465 0x1eda3f5c50f0dcd 0xb5c18a48098132) (w 0x20264048782902f 0x216c40fc0150fc9 0x38c13683429043 0x104a1a1c04d012e)) (q (w 0x38c1a188238266 0xd0e404804d012e 0x83a414c0970f09 0x1444117482d8266) (w 0x15410f8107105a 0x20a412380d30686 0x2f4414422f9012 0x8be404822f0687)))) (q (q (q (w 0x8be117804d1215 0x1340cf81ef0459 0x1efc10f8809045e 0x9b4361419f845e) (w 0x8be1378920845b 0x1aac3568267113d 0x3941d483c104de 0x540708353074a)) (q (w 0x2b4061800d10b6 0x7bc12782490466 0x87c40481450402 0x7be0cf87630132) (w 0x144411981131135 0x87c10781e901fe 0x8943e642498ec6 0x98c416c22f04cf))) (q (q (w 0x3740f48249020e 0x83c12280e30082 0x1d8c404821f0132 0x1f9448f4245833e) (w 0x9bc48e4249801e 0xf418c4263833e 0x23ac28d83310a6a 0x1f9c2dd83dd05b2)) (q (w 0xfe41b084350b92 0x1a9c33886ad035a 0x1abc352868d0d56 0xea414f826f0a12) (w 0xd861d183a710d2 0x138c22584af0d69 0xfe41ed85bf0c0e 0x1acc35586710d5a))))) (q (q (q (q (w 0x225c466844f04de 0xa6c14b8379107e 0xd841a9836b0526 0x30c05e810700aa) (w 0x3843c880e5015a 0x83c0e388090a12 0x1d8c04c821f03de 0x932131c263033e)) (q (w 0x91413182490186 0x1d8c04c880903de 0x216c10741ef833e 0xe9c0078791048e) (w 0x104406842638132 0x1f7c1e2811b030a 0x99c10f8233045e 0x9141b581e900f6))) (q (q (w 0xe940068379041e 0x3740718041001e 0x1d8c0f782630132 0x1ee10f8809033e) (w 0x30c123881f041d 0x2640f7826300f6 0x1ee0cf88090ec6 0x1ef433e84050e51)) (q (w 0x1b0413886a881a3 0x7be2d888b0833f 0x14fa0d6c35b0359 0x9b42c9423382de) (w 0x98e1368672848b 0x1b42133c01101c1 0x3443ff436184da 0xe9e09b81a486d7)))) (q (q (q (w 0xd3414e44118622 0x2c120434b8696 0xe442d183148483 0xb413688b8869b) (w 0xb5c1ee453f8856 0x168e06083e88b27 0x257a2d8c4b31225 0x11e23dec42b005a)) (q (w 0x1eac0cc448b8916 0x1f7e278820c8f57 0xc922b5c56b0a39 0x85c45647e585d2) (w 0x1dbc28547ff81ee 0x87c053476f8896 0x19ac1d78732903f 0xebc37e482f8e32))) (q (q (w 0x51c0d248318cba 0xa943fc414d829a 0xe5415287ee8ff3 0x9b436043958726) (w 0x20d62d2850a8fdf 0xb841e3802b032d 0x1f641fb859d0a16 0x1da4143892d0866)) (q (w 0x135426984570972 0xc5c18c82a10ef2 0xa8619a8423106a 0xb86148829707a5) (w 0x17f21e9c4251161 0x109c2ca44b98112 0x1676210892c8b2b 0x18aa050c26b0141)))))))) (q (q (q (q (q (q (q (w 0x109c31845fd8842 0x19e13580668c57 0xb22318c26d11cd 0x3c44c542c981d2) (w 0x1de622c88748ed3 0x246a29dc4270a75 0x9ac2b0483584d6 0xd36214834c8ac3)) (q (w 0x23f23ffc26d0ffd 0xf1415348378842 0x150e2118542854f 0x189a420c42312ad) (w 0x109c44044238846 0x3be21280ee8c4f 0x213229cc4290a71 0x6ec2f6484380a6))) (q (q (w 0x16be21285ae8bdb 0xa9419b80390631 0xf8c17744218842 0x21261f883e887c7) (w 0x15ea426c44b08d9 0xa94237484f85d2 0x1c2c152874690a7 0x11e4157849290af)) (q (w 0x124e19a87f8855f 0x12a2437c08b01b9 0x17a4243487582e2 0x21de09980ce8bd3) (w 0x21e632383390e01 0x145a3c7c0470f1d 0x16b41e9488180a2 0x11ec26248938b92)))) (q (q (q (w 0x25410248958952 0x2544a942058266 0x1e9e3fe87a6912f 0x1fe244dc2d70941) (w 0x5bc2e347f9866e 0x24e0498208915b 0x162458c35b09b9 0x117408f40598b2e)) (q (w 0x22e60eb811e8b2f 0x2336015817b02c5 0xba2c2c0510b09 0x334065807500ee) (w 0x1d606083ea805f 0x231203bc043034d 0x4c10640cd9172 0x4bc45c820891cf))) (q (q (w 0x22442cd48eb8022 0x23f6007847c91e7 0x832485c051034d 0x13b2489c00d0016) (w 0x62c254491b83ae 0xb4c1f7491d912a 0x247e1a9884887df 0x82410681311171)) (q (w 0x24b604c87d29243 0x24ce11082250b2d 0x11fc0a780131241 0x19aa49cc13108f2) (w 0x10f401649498716 0x2546332811e887b 0x255e38281270d7d 0x1c723c4c7890051))))) (q (q (q (q (w 0xe8a4afc70105ae 0x9ac3c6496580fe 0x259e396811e8f1b 0x127a39bc737023d) (w 0x25342a7496d85a6 0x1b3c0938744929b 0x25d6135850a92e3 0x6640ca80231245)) (q (w 0x237613588dc9247 0x9fa260c16d0981 0x23ac10649778362 0x73e0e781fe92f7) (w 0x8ec11e802702c9 0xb5c3a1416584d6 0x25f618c8317054a 0x1e1c36681270e85))) (q (q (w 0x46443546cd8332 0x125c253871690d7 0x125e16984490962 0x54c24c84af0e2d) (w 0x23ea4c1c2d30892 0xcac19a86fd0c26 0xb40d8894c8c27 0x49c0c7819f0a22)) (q (w 0x22b436b419f8d82 0x261e10f8876915b 0x1c324c5c3fd0b21 0x974319498d85d2) (w 0x5bc48e85c68c67 0x13dc12c86d7123b 0x197c07285a0931f 0x12e4321499181ee)))) (q (q (q (w 0x8324cbc0f9132b 0x2f420a4999811e 0x23fe47f820c9337 0x1134066499d8116) (w 0x33638984a902da 0x25b2226c26f0d51 0x12c0d1832502a6 0x3c44cd867a92db)) (q (w 0x1b5c140899b81ca 0x8c0b3499f859e 0x268e01685d69343 0x197a4d2c7190a22) (w 0x265607b80f9132a 0x26a638d89a7929e 0x86c10c83590ef1 0x334386865f1106))) (q (q (w 0x12c424b8613067a 0x1a4c37584d109aa 0x17e422482110e1e 0xb4286871b0eca) (w 0x2632066c7190a22 0x159c05686fd1132 0x54c4c184af05a2 0x1c3c2338469032a)) (q (w 0x2474354871b0a22 0xb4622487190a1a 0x12c42548153033d 0x170c16884d1019a) (w 0x17e42a787810ad2 0x1aa4288802d0eca 0x112438c850d123a 0x26a436b871b133e)))))) (q (q (q (q (q (w 0x1434288870f134a 0x154a066c7170e32 0x67e3b2861b12b2 0xae42b081cd0ef1) (w 0x125c254875102a6 0x112434986eb0962 0xb44ba85a50e1e 0x1c64286871b0a22)) (q (w 0x22ac2338918839b 0x25ac37e81cd099e 0x16943fe87110dd6 0x1c34309802d12ea) (w 0x1434288870f0e2e 0x184c3b584490e32 0xfdc20083fd0e1a 0x1b5c0dc802d033e))) (q (q (w 0x14443878991123a 0x3340d886a9131e 0x1c5c38c850d0e36 0x10c442a40cd8892) (w 0x186c2c38259129e 0x166a0e6c5f90a4e 0x25b2168c40107fa 0x3321acc6fd0656)) (q (w 0x247442540cd8896 0x9ac13786d70d52 0x112438c850d019a 0x10c60a98894819b) (w 0x254107446782ee 0x6544d0819888d3 0x159e2888718892f 0x269a309c4011315)))) (q (q (q (w 0x212e2b3870f1346 0xb43b249598dae 0x26624b6c56712d7 0x86c360865f0272) (w 0x97412f8523042a 0x1c444cf821104fe 0x26944c1c99b0d26 0x1c542b3870f12b2)) (q (w 0x256606683630bb6 0x262e48e81b10d51 0x9f40ef85d302c9 0x6d444886a91322) (w 0x1444016870f0362 0x9642ae86930e22 0x25644d2871902cb 0x174e06683630bb6))) (q (q (w 0x11242e9898b0dad 0x174e4ac871709ee 0x233a4acc51112d5 0x73438748cf826e) (w 0x1c644b5c51112b2 0xb043b5498b8ba6 0x2244168833d0b62 0x2154280827d03ca)) (q (w 0xb4387861b1322 0x1c44375851112b2 0x6c435484b30d26 0x174c4c587190a03) (w 0x262e36b8259134a 0x1c3c4cd850104fd 0x44c49c498d8a22 0x1c6249cc135055e))))) (q (q (q (q (w 0x174c4d2898b131a 0x268e12087d29343 0x134419e81410bd1 0x1a4c388899f0a4e) (w 0xd6421b49a78966 0x1d438643599082 0xb4c1ac83f107ee 0x190c2e38153093e)) (q (w 0x6a40d881bb0d52 0x12cc28585f1134e 0x1c3c2e485f91336 0x1c642888959005a) (w 0x269412e82610cf6 0x268412f80cd0ba6 0xaba03ac4ef1316 0x11fa0a6c479029a))) (q (q (w 0x119c24b435991ce 0x13c40674467832a 0x171e3cd8135093f 0x11243f7826f0d52) (w 0x174e03a80cd0e2a 0x1fbc13789390d51 0x33438a84490e26 0x174c03a826b0dae)) (q (w 0xb44c7875680eb 0x1c3c4c8850d0e36 0xcd416e40cd8a22 0xac1fb840107fa) (w 0x127442a85271156 0x17ac3e587fd111e 0x253c0e685890b16 0x58a0e6c4b304b2)))) (q (q (q (w 0x97412f84850056 0x9fc268888f093a 0x142c2c385f90be2 0x1c540e684b30eca) (w 0x264406687170b8e 0x1434016870f0e36 0x1a4c38886eb0a22 0xae38c818f00ea)) (q (w 0xb448e88350dad 0x1c3c4c8850d0e36 0x25ac38d40cd8a22 0x84c46641cd8a1a) (w 0x9fc447849d042a 0x142c2c385f1133e 0x1d434987110eca 0x33438b81cd0966))) (q (q (w 0xb4387871b1322 0x1b040c785110a1a 0x81a015c02b0e32 0x48410884fb1222) (w 0x161c0ca899f04fe 0x22743b283c7103a 0x265401680750a16 0x12c425481530e1e)) (q (w 0x21f2066c5110d52 0x184c2c8821d0762 0x97c2a481110aea 0xafc19d814104ba) (w 0x1344269899f04fe 0x142c3b287fd0b0e 0xb434987110dd6 0x736288870f132a))))))) (q (q (q (q (q (w 0xac38c81f3019a 0x161c4cb827e819b 0x1b043ff87650cbe 0x81e288870f005a) (w 0x120426884fb09bd 0x49c0fa87151196 0x22742b4881d08ce 0x1b0427b80750a9e)) (q (w 0x25642fc8511005a 0x14742ab86a90e2e 0x25642c3899f042a 0x1c3c36086930e22) (w 0x96412f825d0a22 0x3044814207840e 0x334103871885bb 0x168a015c02b0e2e))) (q (q (w 0x73438c40cd86d2 0x7360f9802b0966 0x164427f837510f9 0xcec19e81110c26) (w 0x149c10a821304be 0x17e44cd899f131a 0xb438786d70b0e 0x1bac288896b12b2)) (q (w 0x1c6425986930e22 0x13bc0e686c10056 0x1c3416e867a8057 0x7361f883f7080a) (w 0x1bf4321804b0fc9 0x81e1958335067e 0x24ca086c56b0219 0xae40ea42dd82d6)))) (q (q (q (w 0x10040e682d10dfa 0x1bac21c843707ee 0x7362cf87170e22 0x11420eac0451009) (w 0x212c38d42b9892a 0x21f41b7895c86eb 0xcf42cd82d109ce 0x260c2d281cd0676)) (q (w 0xb4387850b1336 0x159c03a87110dd6 0x1c6c4b685c90b0e 0xac22783750dae) (w 0xae01582b901ae 0xb0426784f900e5 0x166c2d582070ed6 0x10041fe81650e1a))) (q (q (w 0x1ff42c7881d07ee 0x25d42a7889d033e 0x1d438886eb04b2 0x2644286871b005a) (w 0x6c435485110e1e 0x6a445687170056 0x1c5c01581b10d52 0x59602380de80e7)) (q (w 0x12f2039c0730e31 0x964466419f85ee 0x1404447849d04ba 0x256428585870be2) (w 0x1434016871b0966 0x1d434987110a22 0x1cc01581b90362 0x1ce1fc85528057))))) (q (q (q (q (w 0x1272015c02b0e31 0xfdc21b41cd8be2 0xae609981a4840f 0x17ac11f89170941) (w 0x1343f643758eda 0x9ac36b816f0fde 0x119e015826f0d52 0x1b5c233844f1239)) (q (w 0xac13786a904d6 0x12f610f88da88cf 0xb4c195885d0df9 0x1e9444784371082) (w 0x215430d86230bd6 0x9bc354850900ea 0x266c27b84670e2e 0x133e015826b0dae))) (q (q (w 0x93c04a819d0bfd 0x17bc30384e3038e 0xfac1a982d3111e 0x1c3433d80c10b46) (w 0x133c1f883f7080a 0x1fbc13586d700ea 0x1c5c015826f0d52 0x1c3a03ac4f708ce)) (q (w 0x17fa03ac0750ace 0x87c43540c1809a 0x119e3f7802a833b 0x98433d80bd0181) (w 0x1d4015826b0dae 0x113423380d70e36 0x4b4245402b8056 0x12cc0e6897480eb)))) (q (q (q (w 0x4b6469854e81af 0x38a226c32b10b9 0xcfc1034467815a 0x122e19d88f2840f) (w 0x13aa267c3f91251 0x155428e44eb86e2 0x13e613587e289df 0x237227dc5870eda)) (q (w 0x9ac03944ff83a2 0x14060d8883480e7 0x1526135815d0abd 0x138a2aac58704f5) (w 0xd8c275c4df09d6 0x147429185510c22 0x157e0aa81948aaf 0xa3e14785b90769))) (w 0x138a1dac15d0475 0x48410545678896 0x417 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134346),(12,1490998),(14,7711639835105849180297),(15,1445724207043969072),(20,95663820357678),(21,1753174),(22,1835103),(23,3166841946425577600608726120165309177573613585),(24,703177750965524787600633831443),(25,114859759342597480827494432),(43,139102919409821),(44,111526358554691710335696904),(45,14315123789751940145186),(47,13892845721),(50,75264635318065311360942248),(51,4611951757196500664346),(57,29319919523412165397839901),(58,1121523315976298665),(59,96218677297297),(60,1026944424931295389),(61,14429921343),(73,968375087236792473),(80,1441184319908610073),(81,1058459725644292241),(93,14630510679),(96,12282355866),(102,8117553798412569632925),(103,12349530278),(104,1135026963334570077),(107,4612167957469895024682),(117,2072671),(119,3394610785512998879258),(122,12986944728738331566097),(134,2028384577732141402395546015252498),(136,14905419600110310195234),(148,1324114368627277863),(150,3468267142023601274906),(165,7933032294136094572686),(166,9150625516330419536014),(171,264949393987766175309473579026),(175,837748151007264784),(177,2028384577127457100133599765872650),(178,96218006110353),(179,10994736881380184383498),(196,842269349196808334),(205,932353985322532959),(206,136351858401343),(207,2515288693821595332952751874785324),(213,102816485294234),(214,29319808829440770737152026),(224,11879694480),(225,7969961829225159319755),(230,1914089222441812010),(231,93694038682141518159069203),(234,127007553347729),(243,8412701696994047139994),(245,1058449279075868826),(247,240188780772735502629034262550),(258,101167352135855),(259,106390084249006641770659857),(261,828762948696719399),(271,12416393279),(273,102266863739030),(278,119858981978175),(279,810743601982406719),(280,11806195461140489961489),(281,8670987648019868377263),(288,11812593815),(289,3468267141473241481242),(290,819754099772031039),(292,119861197062287),(301,119861331804371),(305,100066027626524),(306,76471531802160004332847150),(307,11208491150),(327,247614909629780805311978291224),(336,20771337609744264790671506181896658958),(339,1121516168412782793),(340,7711671379547378729110),(343,1117019716348870822),(348,100617126535310),(356,3505147116621345792022),(357,8265118739953760731278),(359,1441220604195176496),(360,123315045737123898500644930),(366,75264303263144142135746731),(367,129207314809039),(368,1008925627905581208),(386,127008760971415),(389,1062978719843696715),(390,102266863534223),(392,15503999119),(393,120410886193306),(417,118210050777245),(419,1026937277300465809),(421,1026944424327389329),(422,26599578134329822517215302),(426,109413152407694),(428,1040455771086053542),(430,1053944579131490446),(432,138550679928895),(433,194620672491619),(437,1135030266030686301),(442,8377179926118062120930743924777002),(448,4612167947571941343249),(453,2039903),(455,6899906536318566621334),(458,846820508149031752095234646038),(467,127005405601934),(474,94904624722236330264117295),(478,1026938926232289433),(483,3481903),(485,1026944424662892697),(486,1121521666105114777),(487,16980377696),(488,990912328907784394),(489,1540281106246066198),(496,14832787611),(497,1053963822531436699),(503,120410617364555),(516,8412728729038447345864),(519,9335079442422691348680),(520,127008761053359),(521,56524034363536096271450254),(522,1310874),(523,13577366647034033340433),(524,123705595478158),(525,123707608768654),(526,3793191910128979835785132221054990),(528,100949106403997718168330257),(529,436899747296043070),(534,127008761307319),(536,1135036313881641003),(541,114363102445743),(542,14832771167),(550,113813010899025),(551,1884387),(552,1917155),(563,10067492891),(564,12282380454),(571,9150625517433354133702),(573,129207784546474),(579,1621353597059530792),(581,2028481146123219314910669719347234),(582,136355080093896),(583,136355080093864),(584,128108541313192),(585,31133418919791602167971862),(587,6126025544605040431963892701560870),(591,136904835522726),(598,11142603614676092059695),(604,1253521),(606,100617260572735),(607,1139539913509396685),(608,1139539913509134509),(609,8670987640872774353070),(610,138554371571884),(615,104575662488404121520398365),(621,14020088496555785945139),(624,229255959691314),(629,13726043990878331502642),(630,138554908508340),(631,10884029392041627942946),(633,100949106390486919353589774),(636,1414163272303042586),(637,1445688469694636058),(639,423371354281533466),(640,563001634427625504),(645,28454928446),(650,1751936541212688394),(651,114363102060686),(652,1657381842778980369),(653,1787965338231652362),(654,14315123789751604543522),(655,1823994135250616330),(656,8296332500252484433236495423520786),(657,15089887040847405711394),(658,123709621977230),(659,1657393389530382384),(660,240188780772735502628699062304),(661,2842939),(662,3547451),(663,1135030261869445181),(664,3186959),(665,1058469622188712090),(667,102815075901590),(668,31133197558862717653696526),(669,31133197558862717653696538),(671,436899747295846425),(673,1504255607157899278),(674,3350811),(675,3547421),(676,3948026603128125538351),(677,2150183021712667094620374800023562),(678,14794739135668052885538),(679,28991799358),(680,3187043),(681,3579091739247529934880),(682,1855517135364096048),(683,61479310086317331555417466732972146722),(684,15503917271),(686,3350827),(687,91276187042908412123127846),(688,563001634427650090),(689,3449191),(690,3468267135425726169102),(691,1666390692912054322),(692,3547439),(694,3383607),(695,1121496924475826326),(696,3449143),(697,3547447),(699,3350841),(700,11437260581316170539030),(701,8412701699742960402574),(702,837768498281513018),(703,120409074057386),(704,3416379),(705,119861197455510),(706,127007486197935),(711,3547457),(712,14942313105852063088706),(713,104576031423286146071388186),(714,100949254004974105169363023),(715,124806650757288),(716,11745362070),(717,15052993570294320398402),(718,12987070831177098764368),(720,11745362073),(722,3481935),(723,3514703),(726,3383639),(727,3394610784962370650134),(728,4612167960768430080062),(729,3514711),(733,3383643),(734,3416411),(737,3514715),(742,1657384043480358991),(744,127558852665527),(747,21542715454),(750,118761685516438),(751,102816149790893),(752,123709487792271),(753,3481959),(754,29319698112943136233275424),(756,259998239548003133278107533346),(758,4612167953619053944849),(760,3481963),(761,2974031),(762,1058448728514674830),(763,4612167955269932269616),(765,28714165183879958476595226),(766,3579060207452397428761),(767,12282183822),(768,127008760971335),(769,3383667),(770,3800470677032324710438),(771,3449203),(772,1040455773166624934),(777,122408351372412926619615298),(778,118211594215574),(779,9187446931491174793366),(780,8265118744350733107257),(782,14631510227),(783,1855551773738893372),(787,3948017612972844769342),(788,118211460325521),(789,3800439155134609088574),(790,28186492990),(791,13355924648406880313355),(792,1441182120482701337),(793,15089999657227509891106),(811,96218677100583),(839,119861197529238),(867,968388282987135121),(870,6125867125761139547940346212507662),(923,1035926881885814886),(935,11678122033),(936,1504255607157899334),(937,125358755668143),(938,113813011112078),(939,423372453860212768),(940,1058459725644046478),(941,1121523865061097589),(942,1589804757080735776),(943,1441204111319179281),(944,3383599),(945,12215238719),(946,27716730942),(947,8707921672962785788108),(948,37782510954694209008173085),(949,3579091737048506679328),(950,3383611),(951,3948067154217207840806),(952,118761685827751),(953,118761685909711),(954,8412692695292820635790),(955,837765749569536142),(956,309517956149306867213540851746),(957,91277699689437103546294314),(958,309517351538778067464444305422),(959,1441185969377501216),(960,28723363902),(961,12483739711),(962,11745312918),(963,91277847263391892245962766),(964,102266259095598),(965,12483674175),(966,1396148323836420134),(967,123706803404945),(968,118209782169742),(969,74955503988154381854113816),(970,2629947),(971,7490080713748104462364),(972,255044362147287244147764895758),(973,1044962122311065775),(974,118208238665881),(975,123709487784078),(976,113811198836890),(977,1441184870067208224),(978,3514721),(979,233662126358576),(980,15975159617400802197518),(981,12359597778953730048014),(982,109417084843002236905455690),(983,1058470170803519662),(984,1067478470241165512),(985,8412728729038447321295),(986,1040449725382910154),(987,102266863534143),(988,1491007),(989,1026944424327389391),(990,309514329630174495753434955808),(991,12282355882),(992,136351522848936),(993,3449175),(994,1040432131183337622),(995,123705327009934),(996,2892119),(997,3416445),(998,16644423743),(999,1441184319573041169),(1000,247605237042488134778759692312),(1001,1040432681274695830),(1002,113811266068650),(1003,963869287847886934),(1004,14315123807345938333762),(1005,1135006073687965820),(1006,120409073827982),(1007,1121524412602171542),(1008,113811198787734),(1010,1058466322915647630),(1011,3383631),(1012,2892111),(1013,123707541389370),(1016,138548934582331),(1017,4612109390880442679325),(1018,1035930179346415677),(1019,1135002774078464046),(1020,255044967790932804960025493521),(1021,1053965465020031072),(1022,3481969),(1023,436900844592824345),(1024,138554371612844),(1025,123159598211216),(1027,120410080493651),(1028,14429929535),(1029,8634058125027915120782),(1030,86321998798998),(1031,118208037339289),(1032,1053962723422486682),(1033,7933032288087505485960),(1034,102816753819802),(1035,100949253964441708053258310),(1036,136354073264223),(1037,247607957051759260403119570954),(1038,3416435),(1039,7969714099905612644415),(1040,119861197201558),(1041,6899906538516851638414),(1042,136349642858551),(1043,125908511481958),(1044,14429839514),(1045,1116994973847085099),(1046,6826119564972067749951),(1047,1117015867252736089),(1048,7896134288640320413774),(1049,120960977617083),(1050,563001634427633696),(1051,12618009843415447429145),(1052,13208332681418425950255),(1053,13892845718),(1054,1058466322848465038),(1055,118211795869846),(1056,1585320401323024416),(1057,1053962173465280687),(1058,1666385743700254775),(1059,3416427),(1060,120410617364573),(1062,1612347497450889254),(1063,8670996655768945770638),(1064,129208120205519),(1065,13208337187767973437478),(1066,1711436585058926652),(1067,9298194954321929101383),(1068,13892903066),(1069,14430126247),(1070,114363102478511),(1071,123709085106318),(1072,118761685573782),(1073,15235342503),(1074,99517681959056),(1075,1026944424662982860),(1076,118211594543254),(1077,136351858401432),(1078,1026944424931451080),(1079,100616052621465),(1080,1914089222441615402),(1081,113813011087535),(1082,8707921672960638042284),(1083,12349530287),(1084,1008919575893114961),(1085,12986944728738331623441),(1086,3579091739248066805792),(1087,3468402267056396288026),(1088,114363102257303),(1089,4612122917624525439038),(1090,247615514018881117783834509330),(1091,13893034144),(1092,8634067138824709456076),(1093,11806479191216153165853),(1094,120409141239986),(1095,1630371791766306890),(1096,1842027226665984034),(1097,1589820702147141654),(1098,1135036313881641130),(1099,12483748006),(1100,12765709902292852490266),(1101,13355924648408021327914),(1102,27918057534),(1103,29319845736440270149648410),(1104,1139539913509298381),(1105,84122707042446),(1106,113809722359953),(1107,120407261945998),(1108,120407060521102),(1109,1657384043413250121),(1111,113812004118673),(1112,1666395640378908759),(1113,10335993889),(1114,3468267139824309649430),(1115,14497276114),(1116,8412557571359201657000),(1117,13960339658),(1118,1121521666105204940),(1119,1121523315976626377),(1120,13892796566),(1121,1657384043010449456),(1122,12349530290),(1123,824256049930616982),(1124,109413689344166),(1125,15571149026),(1127,127008761307311),(1128,114363102445735),(1130,8670996659067816632520),(1131,10738647185),(1132,14429716625),(1134,423371354281492506),(1135,12323339328593695793231),(1136,145657470096019569166547312004427082432546),(1137,12322888965331752706122),(1138,1040450275608510671),(1139,109413756493990),(1140,990912328639324365),(1141,8412557571909225906343),(1142,1950092727538876448),(1143,846817485871673477529476980806),(1144,1950091627758747680),(1145,247613398103517356856889974818),(1146,12282232986),(1147,13892845722),(1148,1135036313882042570),(1149,9298217483321558556876),(1150,127558852329615),(1151,101167351988374),(1152,100616052613262),(1154,120960977551547),(1155,837770698043064486),(1156,113813010702478),(1157,113811198918822),(1158,12282232974),(1159,13960339616),(1161,12349530255),(1162,13577366647034503503951),(1164,3724368744495445259213762556098501381221564482),(1165,9298262511619103187123),(1166,1135036313881764015),(1167,120406858768467),(1168,69823878640316744065187990),(1169,3367548648892281095422663763606074239930875922),(1170,118761685926041),(1171,11806353090426855424025),(1173,1860055372762202186),(1174,1040449723772100783),(1175,7895990143215137570841),(1176,10738679953),(1177,1121521114201645228),(1178,1630361895557636173),(1179,120409073909910),(1181,102816552403098),(1182,1026938926769209543),(1183,1855517135095595040),(1184,15503851727),(1185,8634067138824441004186),(1186,14497276102),(1187,14698152093),(1188,10201325592),(1189,11806479191216354689056),(1190,3468267135425726201894),(1191,1441220604195110944),(1192,810742502202212376),(1193,102266863665302),(1194,28714165179372510558494742),(1195,8486430115490425069607),(1197,15503671479),(1198,522471439153643582),(1199,8265123242997524987979),(1200,10738647067),(1201,130306826453197),(1202,118761685925911),(1203,1008905284121591904),(1204,113809990828177),(1207,1044962122311327951),(1208,1117019163639275559),(1209,2150183023526277184971203076702218),(1210,28454928443),(1211,1441185969645936672),(1212,118761685901462),(1213,8412557571909225906326),(1214,6774904233074746505169469876854798),(1215,1026938926433222798),(1216,1508738864276439072),(1218,3468267141473107181597),(1219,100617059246143),(1220,1013428126947156118),(1225,15100985398),(1228,101167352037529),(1230,101167351988377),(1233,1040432681274704047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2520103,get4 s2520103 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2520103 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112c44e88470941 0x15d609589068ad7 0x9a22cfc26b0ec9 0x9a6125824f0306) (w 0x19e22d1c0510349 0x85431945ab84c2 0x1de0b780768b73 0x171e19f83350c81)) (q (w 0x5a42e9c1bd0345 0x17be41286ce8bd7 0x692308c26f0ca9 0x1d5a095c1bf0256) (w 0x49c2b241bf8362 0x9fc0d7864e8acb 0x1a4e0d888c28c87 0x1912360c26f0d59))) (q (q (w 0x166a387c65107ee 0x13ca1ffc40307fe 0x832201c1270f56 0x66414081210422) (w 0x16f417883dc8e2b 0xbc61fa889d0aa6 0xb423d5c16d0951 0x20ac3a447e38c66)) (q (w 0x146c2a080b88fdb 0x3c407c86368a83 0x201609388528fdf 0x138a415c2a508e1) (w 0x1124425c1d106b6 0x22b6078898490a7 0x181205bc0b70a3d 0x2da302c2a50896)))) (q (q (q (w 0xfc41f640b5816a 0x6060c0811e816f 0x1d221f6c1271099 0x21d2461c6e502ba) (w 0xcd43b548cd88c2 0x236e390811e91a7 0x1c2a481c649023d 0x1c6a483c679080a)) (q (w 0x1c22488c66d075e 0x199a48bc437066a 0x18541064929875e 0x11de23b83a48c2b) (w 0x11da49cc04512fd 0xaba23bc2b1104e 0x119423b42af8022 0x256615883a488ef))) (q (q (w 0x47a4b5c2e90f5d 0x23e41e8496d8d06 0x18da47cc29705ce 0xebc36b497f867e) (w 0xebc33d46d78cb2 0x4e406749838ca6 0x235e04a88d6930b 0x262e32780390e11)) (q (w 0x8f217dc2fb07c5 0x9ac11f423d84d6 0x8ee135823a847f 0x13ca1f1c26b0f0d) (w 0x109c40b44f38852 0x133e20f84ce8f0f 0x8c2103c41f040d 0x9ac3de423184de))))) (q (q (q (q (w 0x17a622b85e88f7b 0x1df20b1c10b02c5 0x11640cf477d84d6 0x15961388564833f) (w 0x1b32121c26b0485 0x10944be46cd84d6 0x4b6135812c884b 0xba0f7c41f03dd)) (q (w 0x9ac2bc402f81ce 0x107e137877e81cf 0xed2213c4270b25 0x9c420143b584d6) (w 0xdd613583748807 0xda41bd82971285 0x30c410437b9022 0x61c08f45798132))) (q (q (w 0x164e04c88fe830f 0x1a2a3bfc4b30e61 0xfec33a48178166 0xa9439148ff8db2) (w 0x13ce19c84f29287 0x193c3a2898b0e12 0x1df619c877c92fb 0x1c3a4c6c07b10ed)) (q (w 0x4542ba498f867e 0x11dc0a382ae8aeb 0x1df20a3c96f0c12 0x15a41f142af8366) (w 0x18261fc872688ef 0x47a2c9c07b0b25 0x6c40ca477d82d2 0x25be07b8658832b)))) (q (q (q (w 0x23ca451c0471145 0x237419e836f03be 0x133c13e887d05e2 0xfe445680b300e6) (w 0x170c3b2858704ae 0x21ba039c26b0f02 0x175c11840b381f6 0xd6c2b341df84de)) (q (w 0x3e407b86348463 0x82e108820a86df 0x3822b3c10511ad 0x10a438445d781fe) (w 0x23ce1c584298056 0x1e563e78795047d 0x20ec4a980150335 0x23cc02780e30186))) (q (q (w 0xdd42c3483b812a 0x1a2412b87cf0896 0xb43a6840b0c9e 0x19e372815d00ce) (w 0x1a143fa815d0f29 0x1adc03386e10c96 0x113a033c74f0e92 0xba441e87af056a)) (q (w 0x102e39f886686eb 0x22dc1d283651279 0x1df23cac02d10ce 0x1df60d281a70292) (w 0x26c016830d0a49 0x178407145259076 0x21822f0c02d0186 0x26c2f089530a4a)))))) (q (q (q (q (q (w 0x1eec45d45259076 0x2ec01547af805a 0xe2c40c47bb8a4a 0x1eec04d868f0f9f) (w 0x46c46645258a4a 0x1fc41da47bb88ba 0x70e0e183e6876b 0xbf614b82fd07a1)) (q (w 0x219a1e8c8e91111 0xe6419047f585c6 0xf04205439987ce 0x102e172886687cf) (w 0xf041df873f0539 0x1b9401c82ae9077 0x1d343a4864f0d6e 0x3b431a42af8e12))) (q (q (w 0x38402682ae90c3 0x206404b85e111b2 0xabe016850f0886 0x12ac18381850069) (w 0x1a2407485fa806b 0x2b406180bf0dca 0x6441d866b0a66 0xee41e185250bde)) (q (w 0x61640c82af005a 0xfa2157c339003d 0xe0c20440d381a6 0x23408180a7088e) (w 0x149401682110bde 0x6ec15740a78e7e 0x414344864f1116 0x142422380e501fe)))) (q (q (q (w 0x1d34053886d005a 0x1c2439f874901d6 0xd2157c185005a 0x34c1d1403585ce) (w 0x162c3d3803481a7 0x222c0dd8339053a 0x34c344864f06ca 0x111c07280ff020a)) (q (w 0x29c39f802d0a12 0x1cfc43680eb0e9a 0x61401682af0e12 0x29e04688a2806b) (w 0x23449283e101b9 0x10a401a8818811b 0x3a40798636806b 0x40c2f7888a81a7))) (q (q (w 0x1494016850901ca 0xabe159843a830b 0x1d2434485ed0c9d 0x1dca183c7270e9a) (w 0xe0e01680350886 0xbee06f82fb0649 0xbec4128049060d 0x143c2238079011a)) (q (w 0xd41c185250032 0x21843294079805a 0x3841ce8774811b 0x1e62183c02d0772) (w 0x193c3a286b701e6 0xc1c01b80490cd6 0x1e41e182af104a 0x6401a8451028e))))) (q (q (q (q (w 0x1cfc1c1802d0a4a 0xee420587ae80f3 0xb401a80790ee6 0x1dcc01a40798e7e) (w 0xabc3fa8398855f 0xb403c873f10da 0x3541924079806a 0xd7403340d587d6)) (q (w 0x38c05680c30176 0x13c1938013002a 0x41406a82e91282 0xb443680e501fe) (w 0xd403c802b0176 0xd639f8035121e 0xb401583bf0ee5 0x19e40c80bb006a))) (q (q (w 0xa5414880970f29 0x10a403cc03500ce 0x161a183c941055f 0x1d240c2844b1256) (w 0xc1c3a686890e8a 0x10fc06a82d305d2 0x3fc15780670a1e 0x107435b40d5805a)) (q (w 0x30c06f803700a6 0x20c16480e90dca 0x149438c86cf0d12 0x103406a8079055e) (w 0x1e64a48067005a 0x111c163804f0ee9 0xa54149802d00f2 0x1e606a82af006a)))) (q (q (q (w 0x113c47d804f05f5 0x1e41e584471282 0x19c15780d501d6 0xb401a8291052a) (w 0x19e1598944806b 0xd601685110069 0x7c3af4079887a 0x7e01a832b0376)) (q (w 0xd041f340d58e92 0x1f3c0338035005a 0x1772033c0bb0056 0xbe417640bb812e) (w 0x35432740eb87d6 0xb141de89490bde 0xbfc203886d0696 0x19c01a8525005a))) (q (q (w 0x19c075803481ab 0x1a24076838081d7 0x2fc3a4864f0dca 0xd941a580eb0186) (w 0xcac01680d507a2 0x3563a68067006a 0xd3c016810511b1 0xd406a82950532)) (q (w 0xb206ac02d0a1e 0x70a075c0350f66 0xd0414e886706ca 0x3ac01a802d068a) (w 0x144439f80d500ce 0x3ae21480d5805a 0x17a00fc825003d 0x7c33541858206))))))) (q (q (q (q (q (q (w 0x193c3a485250d9e 0xd401680eb0692 0x7e075802d030a 0x19440dd80f312a9) (w 0xd401686e70692 0x354015808301d6 0x19b4292801f0da2 0x3ac0168185003e)) (q (w 0xc740cd80de803f 0x7c06183eb063e 0xd4075807900ce 0xb4288802d0a1e) (w 0x110422280ba803f 0xe2c2148035005a 0x23ec428844e80f3 0x1e41a0801f00ce))) (q (q (w 0x37200fc035005a 0xc0425340358112 0xb4287801e80cf 0xb6069808c803f) (w 0x1e632c80e90ce9 0x1ca2046c01f0ec9 0x2c1d240bb902e 0x3e432240d3801e)) (q (w 0x3ae07c864c81ab 0x19f20c2c26b1295 0x19a20cdc66101d2 0x3ac39841c381ee) (w 0x198c079864681d7 0x89c049429386de 0xabe19a86fe8127 0x19f20e1c1c30e61)))) (q (q (q (w 0x6c413d42c581e2 0xb262f78280858f 0x25da176c5ab0e15 0x49c31d42fb84de) (w 0x2f440742ff8c96 0xadc09b847e860f 0xc763bf8734856f 0x21fa18fc79d0cc9)) (q (w 0x7c1c84341803e 0xd3e00f84388697 0x3d21b7c01f0869 0x7c1ee40f5803e) (w 0xe0e00f83da8703 0x10da1c5c01f07b1 0x7c2194391803e 0xe5e00f83968733))) (q (q (w 0xf7a1c9c01f0725 0x7c18b439d803e 0xc6600f8318862f 0xc6a18ac01f0629) (w 0x7c3f9431b803e 0xef600f887c8773 0x22d21dfc01f10f5 0x7c2a743c3803e)) (q (w 0xf4600f862c8797 0x1e021ecc01f1139 0x7c28543db803e 0xf7e00f852087bb) (w 0x23ba121c01f0485 0x7c48c43e1803e 0x101e00f859e87d7 0x20d2014c01f0051))))) (q (q (q (q (w 0x7c3b54409803e 0x107600f85608817 0x16c2214c01f0ed1 0x7c3b74433803e) (w 0x10de00f895c886b 0x154a21cc01f0ffd 0x7c3c4443d803e 0x110600f88dc887f)) (q (w 0x35a221c01f12e9 0x7c2a440d7803e 0x142600f85f6888f 0x1d5a280c01f0a01) (w 0x7c2b5450b803e 0x149600f894c8a43 0x100a299c01f0ac9 0x7c1784403803e))) (q (q (w 0x4b600f812c85e3 0x22b22a4c01f122d 0x7c0df454f803e 0x13fe00f84fe837f) (w 0x77a1cac01f0729 0x7c46941df803e 0x1ce00f80728aa7 0xf6a00fc01f0a51)) (q (w 0x68c01445298b86 0x159600a88e68ac3 0x1c5a2b5c1a50051 0x17a2212c2d7084a) (w 0x167e26a84d302fe 0x9222d5c2e30f69 0xecc2cd42498016 0x268c01443b18762)))) (q (q (q (w 0xbec13e82110352 0xbdc26943b384fe 0xcec2e485f90722 0x177604d89788b63) (w 0xfd619683f50721 0x3722bac1490ae9 0x17a22f0c0bd01fa 0x15a438a45ed8282)) (q (w 0x94c13d45f78b1e 0x56c28f81110426 0x6640cb812302aa 0x17ee136858f0ad2) (w 0xf62316c3010955 0x2342aa463b8f96 0x6fe13781be8aab 0x76a38ac15d0485))) (q (q (w 0x1fa418c41ed83da 0xbea38bc335069e 0x3fc29b471984c2 0x1d5e1fb838a8a6f) (w 0xca23afc1330be9 0x78408647659016 0x43613584e309ba 0x83226ec13508fd)) (q (w 0xd023b4c0970af2 0xd6c1ce476b86b6 0x8ac114811e8edf 0x14ec01b84668457) (w 0xd6c1cb44678a72 0x14ee01085148a73 0x1aea3b9c08d127d 0x1b3636686e10a66)))))) (q (q (q (q (q (w 0xa23bfc35b0705 0x3cc0ef47638ec6 0x1e2630383d08f03 0x1e5626a808d0bf1) (w 0x174a3ccc1bb09a5 0x6c43b945d382d6 0xc5e21283168f3b 0xf2a212c4e107b1)) (q (w 0x18ec42a44e191da 0x1ebe43883dc8f4f 0xf723d9c3f706dd 0x23430f47b58be2) (w 0xcfc1c8461f8966 0x1fa619a834e8f9f 0x105a3f9c1371215 0x169c1ed44178376))) (q (q (w 0x1ebe16b87ae8feb 0x14123ffc3f70879 0x394285463b8c76 0xeac1d6859a9017) (w 0x16563fa8594902f 0xcbe199832f0b35 0xcce1d78893069d 0xba40cc4050879)) (q (w 0xfec13082830436 0x3b412b850a8437 0x20ee0dd8408906b 0x119a31dc2590c75) (w 0x16cc1ed446785ae 0x1282430c34b10a3 0x8443b944a18f6a 0x90e0e882428f6b)))) (q (q (q (w 0xa1c145849b0ded 0x219e17487548937 0x5bc0d181430be9 0x21c607280e090db) (w 0x15ae0d481b10ad5 0x1bf243dc3350a11 0x1bfc38387050462 0x1c1e3fd872e8dfb)) (q (w 0x149a3fdc3af0c69 0xa9429c45278362 0x21f60b684aa8a73 0x24ba316c2f90c59) (w 0x21fe30886c104de 0x58a444c26f07b5 0xfe421e4163896a 0x224e48d84f4896b))) (q (q (w 0x18da2e3c5c710f1 0x5bc254487984c2 0x22b61bf8368913b 0xc6245ac3351061) (w 0xafc2f648b78672 0x51440a811e919b 0x1f3628687cc91a7 0x1ab246ec04f0bfd)) (q (w 0x4fc08648e78a1e 0x1eac35a844b08da 0x141401882830962 0x88411787f702ee) (w 0x51409086550d6e 0x8241078211043e 0x1a8413586a30d1a 0x19c435c83fb0d5e))))) (q (q (q (q (w 0x1fdc282410d86b6 0x112c35a84a90962 0x4340e3824709c6 0x151c2f186070c36) (w 0x17042df85bb0b1e 0x1aa41ad83830b8a 0x39435c83fb0d1e 0x19c422786b301c2)) (q (w 0x1aac04a804f017a 0x1a8c35080ad0186 0x53c00e410d84d6 0x5c194821f0552) (w 0xad44c2813908fa 0x13c08680e11282 0x1a8200ec6a1012a 0x1f3400e88c1012a))) (q (q (w 0x76137826d0d4e 0x1fc04c85af0055 0x10ec14f885d05a6 0x4cc1c7890a821b) (w 0x4cc1ae413f8fc2 0x254029813f0553 0x1b62236c495027f 0x9ac09f87e50ebe)) (q (w 0x1d7c062413f80a6 0x31c02980950fc2 0x6dc10d447d87aa 0x17142c78547005e) (w 0x1f1c05686690702 0x1a6c37b810d0fc2 0x14c076847d0e72 0x4fc42e82d304c2)))) (q (q (q (w 0x1d7c31e410d88da 0x9ac236810d0c9a 0x25442f410d80a6 0x524102438180a6) (w 0xd740b48247038a 0x1f84099890b034a 0x432236c053012a 0x43600e87b90702)) (q (w 0xfec04a885f027d 0x7402987b9021a 0x4fe04a87b8821b 0x19d41c0c75f08d9) (w 0x43409f80e101fe 0x743dc805304d6 0x1fac0298380821b 0x743dc810d04d6))) (q (q (w 0xe060998896821b 0x242c10f82470409 0xe0405e81070266 0x1ee409f87e101c2) (w 0x436086801d00a6 0xe3c0ba82e90189 0x14c3f08133034e 0x3f40de806310ba)) (q (w 0xae404a805301c2 0x1ee400e8053021a 0x9ac41186d4821b 0x38c086801d0f72) (w 0x1ee404a801d009a 0xca417c8326803b 0x4fe00a88d0821b 0x33a060c0c30181)))))))) (q (q (q (q (q (q (q (w 0x61a0bac12f044a 0x99421f418788c2 0x996138877a840b 0x65215cc30305f9) (w 0x9ac2a7419584de 0xbf625f88f885f3 0x152a181c4930039 0x9ac41a43818216)) (q (w 0x10fe135863a871f 0x17da236c26f0c85 0x3c4039447d84de 0x86e074821a80e7) (w 0x1e12002c00502a1 0x2fc40641518112 0x12fe03f83928927 0x152e3aa87b10649))) (q (q (w 0xc5c18c89430e19 0x244440c8982862f 0x1fd4279454f8816 0x24441fb866089e7) (w 0xe141a78391075e 0x17064b786da8b5f 0x231a2fbc4c50ecd 0xc743d741438286)) (q (w 0x18ee38e87010e62 0xc6a321c1bb0a15 0x1c2a2f9c89b0be6 0x984373464d87ee) (w 0x1bfa350c7f10cea 0xa941a5464d8c9a 0x1a9e07e88d68d47 0x61e2538187095d)))) (q (q (q (w 0x113c27181c70f89 0x542fa470d8892 0x1dee40183668eab 0x2963f080a50f41) (w 0x1fbc33f80ed0c8d 0xbcc14383ea8f5f 0x1f2435142f3862a 0x3ec45343eb8fd2)) (q (w 0x1f1e3a7850a8f63 0x8ec01381790701 0x14ac27c4179847a 0xe40d984028703) (w 0x100e0ae812c8367 0x134a3e6c3390f31 0x154c39947e18362 0x143c39947e58e12))) (q (q (w 0x3e432747eb81e2 0x157c28e47ef8e66 0x16e109821500b6 0x13520e7c085039d) (w 0x167c16082c300b2 0x19ac412892680b3 0x194c07886628587 0x3dc074867e8abf)) (q (w 0x112c370459f8abe 0x543b247f18dc6 0x208e02981a7101b 0x1eba41ac15d04c9) (w 0xba42fc0e5114e 0xfec130821b036e 0x78c10a8058805f 0x1f1c3b9840b0bf2))))) (q (q (q (q (w 0x266202cc0f9011a 0x39444341b7844e 0x226e3c484e28437 0x1443af48c7838e) (w 0x234606188dc8ebf 0x1f02474c4b10fc1 0x47408b811b0a1a 0x1cc438387ac91db)) (q (w 0xcac0d887948f5b 0x1d7c01489410902 0x742e8842d08a2 0x13c4247442d8612) (w 0x1242247c42d029e 0x1c42246c48d02ea 0x116c22a871f1162 0x1ca41dc867c8923))) (q (q (w 0xb3424647118ede 0x123c4898565064e 0x200c44942cd885a 0x143428888c50596) (w 0x12364898565064e 0x1eaa247c73f11a9 0x123c14d88b911d2 0xcac2278513068a)) (q (w 0x2342fc8029064e 0xb342468309003a 0x434177875f118a 0x244c2b2832911a2) (w 0xa5445c4345885a 0xd1428784c106a2 0xc9c216844f118a 0xca4468810d05de)))) (q (q (q (w 0x25ea14ac9130aca 0x44c08b812f000a 0x1d7c16681c1052a 0xca4468810d05de) (w 0x2322002c9130aca 0x1d7c3be876503ae 0x1dca089c0510266 0xc2400e81b10436)) (q (w 0x5a408b81c4825f 0x4cc4858113034a 0x4bc014411380a2 0x7400282110226) (w 0x22e2002c8d10612 0x117c106820f029e 0x1dca089c20d10d6 0x1a9c344412f8e9e))) (q (q (w 0xef4002872707f2 0x1ccc184801d11a2 0x221a0e0c82f0436 0x12e400281c1020a) (w 0x23c45241c1800a 0x17e447441d7800a 0xcac177808d0f56 0x23ac09f810d0652)) (q (w 0x23440678565089e 0x740148005008a 0x743ce413f8612 0x7401482958612) (w 0x4fc108821b0612 0x4e424f85d0827f 0x1f6a09fc1c1027e 0x259c28683af0f66)))))) (q (q (q (q (q (w 0x75c33287210436 0x46c38988890f4a 0xa408e81c102ea 0x234409f8309003a) (w 0x1ed209fc1c10a22 0x69406781a90436 0x14022813f0266 0x236a002c309003a)) (q (w 0x143447d87db0f7a 0x15f42cb8299075e 0xac08f896712a2 0x6a4002835d0eee) (w 0x86c0288133034a 0x4cc0d280050aea 0x88443b413f80a2 0x4cc0db813f0383))) (q (q (w 0x1cec12c8446827f 0x23142548741038e 0x118436f81710a1a 0x23120ebc45d0236) (w 0x75c1e680a903da 0x14184801d0052 0x4fc00a800d021a 0x89c04781b7000e)) (q (w 0x1b6c2808734800f 0x6de3ce8028811f 0x1140ebc565064d 0x102c07a832b0c7a) (w 0x1c32c86db0dae 0x4fc01488890f4a 0x3d60028309003a 0x2442166c50d011d)))) (q (q (q (w 0xcac12c840b0a1a 0x2b419381c7047a 0x25446e85650412 0xf2c2968007009e) (w 0x75a003c309003a 0xb320ebc40b0656 0x4fc01480f5000e 0x1e0028309003a)) (q (w 0x4fc0038211036d 0x145a003c309003a 0xb8c30e40f58016 0xa7419f8648859b) (w 0xcac45d868f05c6 0x17741e2809b107e 0x742058511000e 0x1c2ee83a90612))) (q (q (w 0x84414a43458a22 0x1c04d8938852b 0x13d41d481d6878b 0xc2400e846308be) (w 0xf141a28295008a 0xc9a0ebc511068a 0xacc165801700c2 0x69409f85dd0136)) (q (w 0x5e28880510266 0x21a41a382cd0d8d 0x177445e809b107e 0x5c01481d70e5a) (w 0x5e2888309003a 0x14442ee82b30595 0x3430b4017802e 0x1c04d82b3002e))))) (q (q (q (q (w 0x235a003c21b0a22 0x6a42ef401781ca 0x107c14086a10052 0x21dc338406184fa) (w 0x38a09fc26f04c6 0x1dac33d41d7801a 0x30c3b4867d06d6 0x4fc28881d7015a)) (q (w 0x75e2868095019e 0x102421e84cb087d 0x39446b87ae852b 0x4cc01442b38a22) (w 0x1db42c382b305f6 0x82410681c7047a 0x75c33a86a1027e 0x75e04a80ad0a1a))) (q (q (w 0x75e0eb89130bfd 0xace28684090d15 0x90407180ad0259 0x18dc02381a302a6) (w 0x6a40d881bb0052 0x14343458259027e 0x12e42af42b38566 0xb3607b87af0597)) (q (w 0xace288867f0566 0xff419e825d0915 0xef4205843909c2 0xf24329821701ee) (w 0x19dc33786810752 0x143434585110cfe 0x9760eb8673027e 0xcd44bf86290cf1)))) (q (q (q (w 0x90401443458656 0xf163b981a90362 0x1f408a81f100c9 0x3dc3b9406586fe) (w 0x1940548653042e 0x4c15680090ad6 0x19cc09f8945002a 0x19fc12e80d303ae)) (q (w 0x19612e85590a22 0x19d403ec04d0be9 0x75433c41f1826e 0x976195833512fe) (w 0x220c24084330f2d 0xab61be82d309ea 0x75402283470652 0xd4c286868b0d06))) (q (q (w 0x144433f825d027e 0x200c4a041d58cf2 0x19433c81d506d2 0xe402c41d58a22) (w 0x142434381f10052 0x19fc33786370376 0x12e4329405988ca 0x4fc3b9821706fb)) (q (w 0xdfe0d881d70ce6 0x1a1a165c0f70595 0x7c4021856b0a12 0xb2c1bf8029026e) (w 0x19fc12e81d500b2 0x4fc286868b0a22 0x10e0eb82b30ce6 0xdf202cc851072d))))))) (q (q (q (q (q (q (w 0x19cc19a82a50bfa 0x19ec288867f03ae 0x30c1b641d580ca 0xa434381eb03e3) (w 0x190c0d9850904a2 0x7543d786370376 0x1a2c288867f066a 0x19d4339813f0a1a)) (q (w 0x19433d81d70566 0xc9c41e877a83ab 0x1424343804f0a22 0x19fc31b897f0376) (w 0x4fc286868b0a22 0x1a140ea867900ca 0xab41a341eb8086 0x11419383290656))) (q (q (w 0x1a140ea867903d6 0x144433f86830086 0xd4c09f850d0d16 0xd2c31988168087) (w 0x142c19d85b3042a 0x75628483db0ee6 0x1a1c03b837f0051 0x19bc34082cb03aa)) (q (w 0x1a2c288867f0cee 0xacc33a86730a1a 0x19433d835303ae 0x3c00a856b053e) (w 0x2a203bc13f0086 0x25fc2fe8653115a 0xa7c009800900ee 0x19cc288867f0086)))) (q (q (q (w 0x26032867b03ae 0x1a1c19582df0cf1 0x17240ea834f0fd2 0x3c1a5856b0b5a) (w 0x19bc340829f002a 0x4fc286868b0cee 0x19fc16681d70ce6 0xea433d83530a22)) (q (w 0x10e032800904b6 0x25fc33c80450ee9 0x144433f8683066a 0xdc150867880ef) (w 0x23040dd84170052 0x30c31b815101c6 0xe4c329807f0972 0x173c2d687fd106e))) (q (q (w 0x10c03b834f0b92 0x241d4837904b6 0x1a2c1a980650cf6 0x19d4339813f0a1a) (w 0x19fc16681d70566 0x20cc06840098a22 0x143421e804387e2 0xb341598675027e)) (q (w 0x19600485110cfe 0xacc33a850d0085 0x2600485110cfe 0x142c3b985b9102d) (w 0x2400a856b077a 0x19e433d8045064e 0xcd44bf833b068a 0x1a0416680650656))))) (q (q (q (q (w 0x144433f86770cde 0x19cc09f850d0d16 0x6c42b0400983ae 0x5a43df40438352) (w 0x19c4110822512da 0x9ac13782630cea 0x113433c40458012 0x16343d288410722)) (q (w 0x25b407b806580c2 0x89c11082250ca6 0x844288867f0a1a 0x19203bc0450012) (w 0x844288867f0a1a 0x17aa032c0450012 0x144403287af009a 0x514026877c80cb))) (q (q (w 0x2a6004868312da 0x14fc17888910761 0x194c166867d0ee6 0x205411480ad0186) (w 0x19cc03280a903ba 0x19dc337868100ee 0x2410885110cfe 0xb343b94065808a)) (q (w 0x2410885110cfe 0x11403280290362 0x12c0cb802880cb 0x12ac1928153006e) (w 0x19e4195897f0996 0x21041c886870962 0x1f2c3d288550a0a 0x161c2c4858d0ec2)))) (q (q (q (w 0x1a2c288867f04fa 0x1a8402280090422 0x19fc166850d00ca 0xb3433f40658a22) (w 0x1a8427040778a22 0x1dc0048211120a 0x19fc28680d1008a 0x19603283f10a22)) (q (w 0x4fe33e85291131 0x1e5c02484170c6d 0xb4c01b85430cf2 0x2540fd86728093) (w 0x71c02480e300fe 0x226433e80c304d2 0x15b43f385bb0ffa 0x144433f85870b16))) (q (q (w 0x24108850d0d16 0xa2024c06505a6 0x12420f80610152 0x12600482110a1a) (w 0x12440a80c3027d 0x143434585110cfe 0x12603282d30012 0x2054054804d0311)) (q (w 0x11403b8049015a 0x2410881b70012 0x1382022c077008a 0x143435080090422) (w 0xb34022867504d6 0x2192004c5110cfe 0x9343504045822a 0x44182404984a2)))))) (q (q (q (q (q (w 0xc4409b814c80c3 0x26004868880cb 0x134099841301c5 0xf2a054c09500ef) (w 0x43414e411588fa 0x4fe0dd8650821b 0x43615888270219 0x256a0a6c9290e5d)) (q (w 0x6de26e801300ee 0x6020eac07b1259 0x13c4089418183d2 0x1e2c23f84790026) (w 0x44e09c821f036e 0x44e089813906b1 0x2640ebc1390419 0x218c2c141e980f6))) (q (q (w 0x7ae03d8099041a 0x1adc258887d1265 0x186c1c5850505a6 0x138c30586030b86) (w 0x75c09c820f038e 0x19c41fd87f70892 0x7ac354835b08a2 0xf5427b81130f16)) (q (w 0x6820ebc09504de 0xa0c0d486e505ba 0xd6c386860d0b1e 0x9ac350802b00f2) (w 0x114404a821f0422 0x754067807d09ee 0x44c22881d7026a 0x6da089c26d0032)))) (q (q (q (w 0x1f609a807d08a2 0xb642a041d592b6 0x7bc00f889f0102 0x3fc360887f06b6) (w 0x7413580dd01ca 0x195434686a5018e 0x1aa43c580bd0166 0x7a404a801f84de)) (q (w 0x2063dc811303aa 0x1ab405e80ff11e9 0x37a063c26f0f16 0x13448641d5809a) (w 0x1f436d80ff03af 0x1ee404083f7018e 0x60203ec26b0226 0x69443b820f0286))) (q (q (w 0x13409986df034e 0x2063c1826b012a 0x25404080bd0f09 0x4140b240818f72) (w 0x50e05487b88227 0xaa20c0c5110dc9 0x50c3c1804d092a 0x444058851e83d3)) (q (w 0x121425d802f0432 0x14643e680310506 0x40c31e86590376 0x1e9442086db020a) (w 0x188c2c785470ffa 0x1a4400e86250c42 0x39413586d30dba 0xc61358180805f))))) (q (q (q (q (w 0xa0c24281e50fa1 0x41c0dd8519013a 0x1a44136801d0c7a 0x2c6072826b0dba) (w 0x4ac2be81c10dc9 0x1ff405880470ba6 0x21042ea85cf0b1e 0x140c25d80310db6)) (q (w 0x1b8400e802f0a0a 0x23fc33a878300fa 0x20427b86a107aa 0x50c0f486e301ca) (w 0x27c1cb402f84d6 0x16fc2a387c30196 0xd6c07783830b8a 0x19640ea80ad013f))) (q (q (w 0xf5447f867500f2 0xac15280810d42 0x1e0c27b802f0b26 0x9ac03e81430dc2) (w 0x7b425e4079803a 0xac07783a9103e 0x22c4b0808b0b26 0x164c01582a500f2)) (q (w 0x1b843c188ff005e 0x9ac1ea80810286 0x1d8a017c07d003a 0xbc137821f133a) (w 0xd6c30a86a880f3 0xdc18c408186a6 0x2bc44280e30546 0x2041c1838b015a)))) (q (q (q (w 0x16ec3e5850309ce 0xe442e485cb0fce 0x4043608639066e 0x22c03c80e50206) (w 0x1acc3b1801d043e 0x1fdc34686af00fa 0x9bc33883fb09ee 0x244c0714079805e)) (q (w 0x1d8a040c26f0ec6 0x2be017826f012a 0x18e43a78981116d 0x1ec35482a50082) (w 0x38c04080370422 0x1f4359801d015e 0x195407484f70fee 0xbc137867100f2))) (q (q (w 0x74152809e8103 0x1aa403d8768813f 0x3a404080ad013e 0x1fdc1fd80790caa) (w 0x1acc3b184f70ce2 0xbc3c5807d04de 0x1aa4124879080f3 0x31a03ec26f0ec6)) (q (w 0x9bc017876307ee 0x2bc00f408180f2 0x2f403e83850102 0xbc3b1878b00f2) (w 0x107200fc3d504de 0x17c4259849d09b2 0x9ac12c861f0886 0xbc15f88e0805f))))))))) (q (q (q (q (q (q (q (q (w 0x1424268821505ea 0x163c22187fd059e 0x96430f83770796 0x1e6259843f04d6) (w 0xd2c38481470055 0x169c24c84d7062a 0x1c428f407d8b66 0x120c3a2807d09c6)) (q (w 0x1a742cd82bb0582 0x20741ed873d0df2 0x96430f837707b2 0x584259843f04d6) (w 0x112c2f440718dca 0x1334038828d126a 0x224421f84430be2 0x6d408886e50966))) (q (q (w 0x1c639e81b90d3a 0x10cc19787d50e11 0x74427c845100e2 0xbc448802902a6) (w 0x1a7403c81a90362 0xf2c296873d0df2 0x9ac12c861f06ee 0x1b943a484b3087e)) (q (w 0x1fc05688b2805f 0x6140fd844100e3 0x163c01782130392 0x96413583cb0ae6) (w 0x11c0d1402f8dca 0x6a409981a080fb 0x206a040c7ed02a6 0x1cf437c869d0426)))) (q (q (q (w 0x7fc09e80690d9e 0x6a40d0812103f2 0x9ac1e585730d9e 0x54c03e40698dca) (w 0x594135880a80fb 0x2b4327807d0352 0x1f63f686e5046e 0x1a2407c84190e65)) (q (w 0x134135838f0a16 0x27c0408068813f 0x1fb40b0815300fa 0x8e4056874902b2) (w 0x166a034c6e5046e 0xef420583f30662 0xf6c3d283f50762 0x4400585f480fb))) (q (q (w 0x20619a88188023 0xc6204fc3d70629 0x2be2a983350712 0x12d2058c08b0fa5) (w 0x79427040c781e2 0x32e44886330c3e 0x178c42684c90a49 0x1fd43c340ef87ba)) (q (w 0x50e04c80768257 0x13820b0c5110cd5 0x1bc27141c18bde 0x15142a880b906c6) (w 0xb5416c88170fb2 0xeac21786270716 0x1be1ad80f1075a 0x236204fc09f0731))))) (q (q (q (q (w 0xa4c1ad865f01ca 0x75607289308393 0x236407084bf0cbd 0xf6c1a085b3085e) (w 0x10407288d70f72 0x198c0e481d5015a 0x64411d41c98526 0x19820c8c1d10f1a)) (q (w 0x157c07281c9128e 0xe5c1ad872683ab 0x7a6303855683cb 0x136a0f5c73f0ea5) (w 0x23422083410c36 0x7be00f86e683db 0x1b9c371887b0da9 0x74410981788433))) (q (q (w 0xe44ab413d827a 0x5f4132403985fe 0x16442f38111090e 0x1f8426a82f70582) (w 0x1be434e87fd078e 0xd820bcc1b10e7a 0x216a0bec22d003e 0x8a600a87710c3a)) (q (w 0xabc1d183530681 0x18ec1de843d0752 0x71402e8813045b 0x1760a9817d01ca) (w 0x5a402e814b0459 0x69c0d285f502a6 0x25c07080e5015a 0x5f4288834306d6)))) (q (q (q (w 0x30c0a1804d0a1a 0x20a406182291052 0x20a4061822880bb 0x5f630487328297) (w 0x109c38442298012 0x170c39381eb0e92 0x9b411480ad07b6 0x7ac3cf82c883d7)) (q (w 0x17d40d4808d0b0e 0x174136814b034a 0x20a406183430032 0x13404b80e101ca) (w 0x257c3d6405d8286 0x52e10b84e08287 0x13fa0f5c3a909e9 0x17bc3b9422d815a))) (q (q (w 0x8e60e883c2846f 0x7361ee844b0399 0x1ae4014801f0d55 0x9ac0f786d884b7) (w 0x134c46684d083df 0x1b841f686ba84bb 0xcf424542638dc6 0x72607b81c884d3)) (q (w 0x183c275427d92ce 0xa3619a85e48507 0xa8636d85530da9 0x17ba154c1d10e29) (w 0x21441e942ad8206 0x4b40a980428563 0x1f8a096c2590812 0x1a411d42b38282)))))) (q (q (q (q (q (w 0xaee3f5868880d3 0x7e2114c2290879 0x3b434441298252 0x1ebc28880ed8c9e) (w 0x39406e80bd0972 0xd5c1bb8436857f 0x54c32b81f88597 0x15c427c824304ea)) (q (w 0x7441ec858107a2 0x10f445a83bc859b 0x181c2de806e85bb 0x1ffc1e883d90ed6) (w 0x1be1fb83350846 0x1142178c16f08a1 0x9542ab42f58bea 0xbfe3e4834e85ef))) (q (q (w 0x69a00dc01b0155 0x133a055c04d026e 0x1b5c15043058702 0x1fec32343118db6) (w 0x191c10b81de8633 0xc9614986630d8a 0x18ea188c5c10621 0x20da16ec36b05ba)) (q (w 0x89435b432f86b6 0x83a198c763044b 0xcc445c80950272 0x248209cc7630d62) (w 0x1d8c3588139012a 0xcc60b780aa8273 0x1434198845100c9 0xbc446740658272)))) (q (q (q (w 0x22415f41398fe6 0x6a42aa850b0bde 0x1ee412882bf874e 0xafe3dc82be85e3) (w 0x71c446860103c9 0x1f0c2f786cf0786 0x1ee4044802b07a2 0x1c9a0f2c33108a2)) (q (w 0x1d2438882ed05ae 0x2b406180bd01ca 0xf642de80e301c2 0xcec03f81e48677) (w 0x6a419887b90056 0xbc415f8137034a 0x796032804d0272 0x38c2cf80c305b9))) (q (q (w 0x4c45185e10f1e 0x69423f8153038a 0x1d43dc8139034e 0x794198813708a2) (w 0x6da09bc04d00ca 0x13409b813505ea 0x4c40a788fc826f 0x24840718815045e)) (q (w 0x1d8c3588029012a 0x19409b825b0186 0x1d9c2ca873a80cb 0x118414c845d0e06) (w 0x12cc0e641318e42 0x7241d783ea826f 0x1cdc00e89870cca 0xd6c396845f0f36))))) (q (q (q (q (w 0x46c4c687d708ba 0x3043908117023a 0x1b7a09cc26b0dbe 0x914117826b0182) (w 0x30608d811d022e 0x1c8400f850f0e81 0x91411781390182 0x7e08d811d022e)) (q (w 0xa2060c5110e7d 0x22ca09cc73b113a 0x2cc332414f80fe 0x74405680f70d92) (w 0x111c201850b0d06 0xa4060872d05f2 0x2fc0b240b3803e 0x3c407c86831206))) (q (q (w 0x46c08e811701ca 0x88a0f2c0c10e5a 0x26c34742458136 0x1a0c407827c8137) (w 0x7b40398295015a 0x1bcc34b845307ee 0x964060872d003e 0x46c36f88ed0fb6)) (q (w 0xc7a13ec11d022e 0x30439680e501ee 0x199410b86c8857f 0xe6c1e481db0412) (w 0xfc410883e909ea 0x118c15f8295030a 0x1f6c396801f08be 0x161c08e811b022e)))) (q (q (q (w 0x23b428986df080e 0x2c10441db8182 0x3dc493812d0422 0x1b240e380930cca) (w 0x76c05684ff0882 0x304396801f0a26 0x45c47687db04b2 0x101c2c3811b023a)) (q (w 0x24e13e87210dbe 0x12cc06588ab05a1 0x7c379869708a6 0x4b60dc80c10e5a) (w 0x23ec0c388df0e05 0xfdc390812d0e76 0xa6422e8295129e 0x169c36f80c10e5a))) (q (q (w 0x45c47687db07b6 0x4b600f811d0236 0xfdc0f680ad02c9 0x7c02387b10e42) (w 0x39447687db04b2 0x3c434180f70cca 0x1f5c09680f91206 0x101c2c385f90126)) (q (w 0x30439687370dbe 0x24e08e811b022e 0x6c405987bb0e75 0x96400f80930052) (w 0x47408b88ed0fb6 0x1072049c6df0236 0x23b43ed86df0862 0x117408e811b022e))))))) (q (q (q (q (q (q (w 0x1eec3cd86c903a2 0x24c36f845f08ba 0x8440f5834e825b 0x1e40fc81e504d2) (w 0x11e4364812103a2 0x114c231845d0f36 0x24c379869708be 0xff439f83db0f4a)) (q (w 0xf2c2b9861f09d2 0x1cec3d383f70e42 0x7c36f8259025a 0x23b43ed80c10e5a) (w 0x1e608e811b022e 0x1e401481b10165 0x96400f812d0e76 0x47408b88ed0fb6))) (q (q (w 0x1a0a03cc6df0236 0x3dc0788665060e 0x24e03c80c10e5a 0x1f02059c05d00f1) (w 0x118c1de83a909ea 0x844060872d08be 0x46c08e81170f3a 0x7c05980290126)) (q (w 0x134419e82b2825b 0x1a5c22984fd0fc2 0x6c4060872d0de6 0x17e4049879d037e) (w 0x7c0598029011a 0x141c3a04187825a 0x94409683f1030e 0x24c0598029037e)))) (q (q (q (w 0x24e00f846108c6 0x1a0a059c33f0f31 0xfdc2028721019a 0xa6c1f888ed0fb6) (w 0x24c03c80c10e5a 0x33608b811d0236 0xcc27a82690f69 0x186c1d487c10756)) (q (w 0x2341de843d0b0e 0x1a5c22f845308c6 0x304396801f0de6 0x47408d80930fae) (w 0x1d02019c0cd022e 0x1a0a019c03311da 0xcc07280f1128e 0x1ba019c0c10e5a))) (q (q (w 0xcd447687db0262 0x7c37984530e06 0x1e411a80c10e5a 0x47408d80930fae) (w 0xce0198721022e 0x9843d381bf0271 0x1a0c07888ed0fb6 0x47408b846108ba)) (q (w 0x304396801f0236 0x10f2037c0cd00f2 0x22bc32480f9067e 0x1e4066803300de) (w 0x7e00f80c10e5a 0x11143d083e51211 0xce029809706da 0x111420a809703e1))))) (q (q (q (q (w 0x18f43c0865880df 0x15cc02f882501ce 0x74014807f0796 0x111400c85110612) (w 0x3d41a4803300de 0x741e24033812a 0x25436282170612 0xbfa037c0330cc6)) (q (w 0x20bc07a83930656 0xcc1a9807f0056 0x24e174836c80f3 0x143440189690a9d) (w 0xcac184801d06d2 0x1bc019832700f2 0xbbc1f28013009e 0xb8c1b34033812e))) (q (q (w 0x24c019406f852e 0xce044809700de 0x2e005801f0af6 0x2c06c80330651) (w 0xe7c02c802a8017 0xc2400e800b053e 0xdb2005c35300fe 0xdb2005c00b012e)) (q (w 0x2c07280df07ca 0x13c0098329012e 0xf2c01c87a88017 0x7c14e40338a4a) (w 0x1be00f811e8073 0xf3203cc01f1179 0x7c3a94093803e 0x33600f857a8183)))) (q (q (q (w 0x23aa06cc01f081d 0x7c0f340f5803e 0x46e00f822a822f 0x152a08ec01f11a5) (w 0x7c427411f803e 0x88407a80ce803f 0x2c4ac412d8232 0x4e603c813191ca)) (q (w 0x61e144828b1089 0x76e14482870ead 0x223c37c850d0df5 0xa2c14383dd0be2) (w 0x12b400f41e584e2 0x1bb437480c30afe 0x1bec37781db0ea2 0x138c0e3850d0a22))) (q (q (w 0x181c2b485a50b86 0xf441e583dd07b6 0xa241458287050a 0x1bdc0d886f904e2) (w 0x25ca00fc6a503ca 0x1e240c341db82f6 0x1b4c3528271030f 0x219c06c401f803e)) (q (w 0x796286891c81b3 0x1bdc24d81630941 0x1be424281cb03ca 0x181c2f8846b09c6) (w 0x8d41e883dd0ac6 0x1bc41458287050a 0x7c0c782890002 0x1b4a000c309003a)))))) (q (q (q (q (q (w 0x742278001030e 0x61a000c6f50612 0x126a0b1c6d304d6 0x48401b84c70bea) (w 0x11ac238831b062a 0xf742b185a50be2 0xa2c143828507a2 0x437486f5003e)) (q (w 0xf6a000c26d02c6 0x5bc3f9418784da 0x12840a987f283cb 0xa2c14381e50dee) (w 0x58c00f800104da 0x7e28886f88003 0x437487510dde 0x61c2d38287050a))) (q (q (w 0x58e04584928003 0xcdc2f283a901a5 0x37407280fd0c7e 0x26414382850f22) (w 0x254a069c0010d7a 0x2fc05e81879042 0x79600086bd0132 0x6bc08a40d381a6)) (q (w 0x7437480530d4a 0x3943c8803701a6 0x79406e80fd0c7e 0x34e00086bd0132) (w 0x45600088870d79 0x196c2d983af0695 0x45400e80fb07b6 0x1bac14482850612)))) (q (q (q (w 0xa14430411581a6 0x34c37581af8512 0x22c463856e83cb 0x7941d786f90cb6) (w 0x435e82890516 0x196a0f2c0d30dd6 0x9bc35283af130e 0x5920f3c0010d7a)) (q (w 0xcdc31f81eb81fa 0x1a9405e81e7069a 0x794135826f0da6 0x34c37581150dd2) (w 0x1bbc1448287050a 0x1bac0f3828c81a7 0x7413786a5131a 0x435e8287050a))) (q (q (w 0x6be07881af022b 0x71c144828b1135 0x196c045856f03cb 0x4540d783af0df2) (w 0x6be00086bd01e2 0x19dc078811503c9 0xf720f2c6ef01a6 0xa2c14284710bc6)) (q (w 0x1f143ce86a483cf 0x84409081e70dea 0x2640f28209041e 0x3c408a81af0dd6) (w 0x435e80d30cee 0x1ba000c01f0dde 0x11e200fc12d02ea 0x19c16f40d38fbe))))) (q (q (q (q (w 0x11ea033c8fb05d2 0x104071411582a6 0x1ba0bac097025b 0x5bc43681890356) (w 0xd3c4c783bc8313 0xc620d5c08d0b92 0x17240d585af067e 0x1d743e741ab811a)) (q (w 0xfe415741af81f2 0x6620f2c3bd0816 0x6c41ee83c712e2 0x1b9420d868883cf) (w 0x143c3a685010e32 0x21041b9817883db 0x7b439987e5066a 0x79c01b8019042a))) (q (q (w 0x1e941ee879d03c6 0x6fc046858707b6 0xec28a41798e12 0x75c35d403b8002) (w 0x75e3c5826d04d6 0x1b941ea850d03dd 0x9ac37241e784d6 0x15404e810683db)) (q (w 0x14f405f803d010e 0x146c00180e30a6a 0xd7c01b807f004a 0xfac38b8303051a) (w 0x79c36c80310db6 0x9b4137801d054a 0x1b840eb80e50d22 0x1aea001c00104d6)))) (q (q (q (w 0x96136826b0f6e 0x22c36b85110db5 0xac00181ed004a 0x9b413586bb1012) (w 0x9b413586bb12b6 0x15e400687908007 0x960018099041a 0x1ad2018c7dd0005)) (q (w 0x1aac1ad86050982 0x3d40e3803104b6 0x48404a82091226 0x943548003003a) (w 0x2614227826f0d66 0xa012c877019e 0x239a018c09500ee 0x1844074826f035a))) (q (q (w 0x21fa01ec025043e 0x9410f807b0a1e 0x1aac338803d00ab 0x2b4137803104b6) (w 0xac00180bd0186 0xaa01ec02500f6 0x17ca03bc02500f6 0x17fa043c01d05ae)) (q (w 0x894117409d807a 0x9bc001802502da 0x21c1bd86aa819f 0x1ec18486b50896) (w 0x27401b8153004a 0xa9401e803104de 0x1acc067801d00ee 0x34a043c03104de)))))))) (q (q (q (q (q (q (q (w 0x1940ce816d08a2 0x9bc04a802500f6 0x2054043409d8006 0xf40128003013a) (w 0xf440a882c810f 0x23c204ec0250006 0xc6c09685a90e9e 0x374169803701ca)) (q (w 0x2740c684ab01c6 0x93c126820304a2 0xc04380250422 0x9bc35982a5007a) (w 0x119a04ec01d00ee 0xdec12d86ab00aa 0x9403d801d0612 0x9bc35a8077007a))) (q (q (w 0x76137809d0d66 0x23f202ac24f0005 0x1940ce80e3093e 0x9bc02a8203003a) (w 0x9401e808700f6 0x92a00ec0310006 0xf4001826f040a 0x9400e8201028a)) (q (w 0x60c08e40778062 0x15403b825b111a 0xf400e82010062 0x64001826f004a) (w 0x14ec2db400384da 0x22141db831b073a 0x20ac34c401d8002 0xf6a012c109021e)))) (q (q (q (w 0xc1e540318006 0x1561d7834e807b 0x51a03bc0030815 0xe5a03dc1310792) (w 0x21e001843503ee 0x52a04ec00307b1 0xc04640cf8006 0x34e001876a811b)) (q (w 0x65a074c0030331 0xc14040f58006 0x476001827e820f 0x7ea096c00304f5) (w 0xc0fe41458006 0x52e00181f8828f 0xee20b6c00303fd 0x40ab41838006))) (q (q (w 0x636001888282af 0xf0a0cbc0031115 0xc1e841998006 0x6b600183dc833b) (w 0x147a0ebc0030c4d 0x42c841e78002 0x7be000851483db 0x1de20f8c00107bd)) (q (w 0xc31541f78002 0xa6001802883f3 0x10da0fdc0030851 0xc21e41fd8006) (w 0x806001849683ff 0x248a101c0010c25 0xb42102c0030002 0xc28542098002))))) (q (q (q (q (w 0x87e0018520841f 0x14920cfc001033d 0x41ff42218006 0x2d600080b4844b) (w 0x1ca115c0030aa5 0xc16440738002 0x8d600183b2845f 0x17ea126c0030ee5)) (q (w 0x4147424f8002 0x9a6000881684b7 0x2062135c0030941 0xc2ca426d8006) (w 0x9c6001842484df 0x1f9213dc00309e5 0xc3e3427d8006 0xa0600184e084ff))) (q (q (w 0x16a0e7c003039d 0xc3ce405b8006 0x4be001812e850b 0x1f2143c0030529) (w 0xb0a000c0010006 0xc3ca407d8006 0x10e00180428513 0x31a040c0030101)) (q (w 0xc43d40c78006 0x3be00180ee8517 0x32a10cc0030431 0xc0e040cb8006) (w 0x4ae001812a8383 0xb1a057c003015d 0xc114428d8006 0x8de00182368453)))) (q (q (q (w 0xc42019c0030065 0xc09b428f8006 0x1660018058826f 0xac211cc0030471) (w 0xc16642958006 0xa6e00182a08533 0x73214ec0030ffd 0xc09441cd8006)) (q (w 0xa8600182ca8253 0x6ba0d5c0030355 0xc0f241af8006 0xe001817883cb) (w 0xa20bcc42b0391 0xcac0ff41c98446 0xabe2d380308447 0x20c38d89110ff1))) (q (q (w 0xa2158c71b0cda 0xabc21082b38b42 0x1ca215fc2b10e36 0xcdc07d868b018e) (w 0xb0e0618150818f 0x1b9c350822d02a1 0xa407d80c70586 0xcdc15882bf0366)) (q (w 0x89c43b40c78e36 0xa403b874d1222 0x31c36882af0842 0x1c2a063c3370e36) (w 0xb6c31741b385ae 0x8ec013823c845b 0x8f627d811c804f 0x1e941c9891f06dd)))))) (q (q (q (q (q (w 0xabe2c3858d0b5a 0x1902158c1ef0a39 0x8ea15fc04700a6 0x15c429680e704ea) (w 0xb0e0e8819d007a 0x8fe11f852b0efd 0x732163c07f02d9 0x84412640ef81de)) (q (w 0xb0616085ec839b 0x47408387e903c6 0x5fc164c5870b92 0x1472165c4d509a6) (w 0x56c26f81ef08b6 0xb3608581d102aa 0xe2168c12102d9 0x80c08840398556))) (q (q (w 0x1b6c23b803c8223 0x124c12442038e62 0x10404b89890f5e 0x25c07280e1001e) (w 0xf04079864e8557 0x21c4020829302c2 0x3ce04b85590556 0x54c12482e7095d)) (q (w 0xf42b481b101ea 0x58614983e7006e 0xdc04b89530d99 0x24dc0268029001a) (w 0xf42b480970362 0x134014844f02c2 0x104072800f128a 0x38412480f30556)))) (q (q (q (w 0xa2006c09701ca 0x1a8427f400f86ba 0xbe017874c8083 0x3ce27f82750471) (w 0x12c014416180fe 0x8e607e88d88097 0x16c0aa81f50475 0x9d4127803b0a3a)) (q (w 0x15a413c82150426 0x70c25c80ea8077 0x3820e1c42b01d7 0x5120fac0530016) (w 0x7ec38e41458ae6 0xa20fdc67d0e52 0x21b4014416982d2 0x1b0c0fc86ca8493))) (q (q (w 0x9543d142798d7e 0x6260c480288557 0x1bfa11ac2590469 0x20c3e18295072a) (w 0x1b6213cc279033a 0x4f214ac1d106b6 0x8ac382413d84e6 0x102409e818485af)) (q (w 0x2742c0808d0b0e 0x9ba16ec50105b7 0x1c9c3a28749066a 0xa9404f426f8e12) (w 0x1c9c3a283350d46 0x89c058409f8e12 0x4a627781288163 0x3a20d1c1a30051))))) (q (q (q (q (w 0x96427c40e98362 0x1c2a113c6cf0e9a 0xb2426a42df8a1e 0x116426842c9866a) (w 0x10041c842e388ae 0x79c2ad42ef865a 0xbc616d870a83cf 0x1d32164c5f90591)) (q (w 0xbd639e86cf05ba 0xaae2c382ab0591 0x1cca164c5850051 0xadc01442ff8a92) (w 0x115c22c85cc856f 0xc1e08481948607 0x6ba188c5010e15 0x91401441af8376))) (q (q (w 0x56425b849c848b 0xc560a9804282b3 0xc663a285390e4d 0x1b9a083c1b9020d) (w 0x1b5218dc6d9053a 0x854083431f866a 0x1ce416d874a820f 0xcb620e8746864f)) (q (w 0x2342fc82cb041d 0x1a6c06b869e8597 0xe206bc10b021e 0xe61d183a506ca) (w 0x119409883bb0219 0xf8c0e18202821b 0x2de1a980b6821f 0x87a0e1c3550651)))) (q (q (q (w 0x55c077420385a6 0x5b424281d30396 0x1b8436e812704c6 0x158c2b886e30d76) (w 0x14c06c40ef833a 0xd7206cc2e903ea 0x6320e5c05304ce 0x81c373418d86b6)) (q (w 0xbca0fac6d90c7a 0xcd442082a50606 0xc6a103c3ad0756 0x3444204267863e) (w 0xd42068c0310f4a 0x14e029885d10ce 0x129c47d830110b9 0x14a179c2e912d6))) (q (q (w 0xa9c086405385d2 0xc0642e8028854f 0x18f433a833f04d9 0xd8c271431b8dce) (w 0x19b419787288663 0xd4c1f7826a865f 0x9ae0ce860709c6 0x4aa19dc0c50f41)) (q (w 0x1c2c42b87290672 0x12c418543398ca2 0xcf600980e08617 0xa20b5c16b0051) (w 0x4cc014416f82de 0x14602880288267 0xa2026c04d0051 0x69401441a18342))))))) (q (q (q (q (q (w 0x5c60c78170834b 0xa20b9c18f02e5 0x4d401441a7834e 0x11e0238028826b) (w 0xa20dec1bd0051 0x63c261434190e6 0x28e05180288687 0xa2060c0c10051)) (q (w 0x8cc01443459086 0xd1e43b80288467 0xa2120c2410051 0x220401443498876) (w 0xd363c780288697 0x25aa1a7c18f10e9 0x63c1ba4355831e 0x1d603a802886af))) (q (q (w 0xa20b2c1650051 0x227401443598faa 0x29e053802886bb 0xa21b0c8a30051) (w 0x294014415182a2 0x9fe0c7827e814b 0x4ba1b2c7550051 0x1044014412f831e)) (q (w 0xd9e4118028831f 0xa20dbc1b70051 0x168c01440a98152 0x46008802886d3) (w 0xa2089c1130051 0xa64014436d9052 0x2ae05580288533 0xa202ec05d0051)))) (q (q (q (w 0x2c401441eb83d6 0xdbe2cc80288163 0xa215fc2bf0051 0x72c01440d981b2) (w 0x70e0e180288397 0xa2029c0530051 0x3401540298676 0xdd607284148677)) (q (w 0xda2166c2cd0475 0xd0406c8063002a 0xba41aa80530602 0x692029c44f1142) (w 0x1e3412681210352 0x17a06cc03d0ae6 0x364412805f81f6 0x12c40594377809e))) (q (q (w 0x54c29884a9007e 0x14cc132805b0046 0xddc0d8841f024e 0x101c2fc85870612) (w 0x5e201fc03d0ad2 0x1cc344803f00be 0x1a7439e87270e8a 0x113c02986e50e66)) (q (w 0x6ec023864e807f 0x67a029c24d01b2 0xa2426982550906 0x14c1bcc13d041e) (w 0xc13e81ff06e6 0x1d1439e849503e6 0x17e43998709066a 0xdf601e852d080e))))) (q (q (q (q (w 0xb54134808503e1 0x15c393809f0632 0xaec47182a505a6 0x169c2d9837d0676) (w 0x101c19a80310b92 0x1a7439e87090e8a 0x13dc01f86e50e66 0x15e12b8008807f)) (q (w 0x75204fc17f033d 0x125416e417f8566 0xea0cfc74d0e7a 0xacc093828d039e) (w 0x3c4344805f0e12 0x1f40cf80e50676 0x9642c385730a5a 0x1d343a2808d007a))) (q (q (w 0x1b94399869d0e7a 0xfe287803b807e 0xaca03ec2410699 0x7cc0c281c1055a) (w 0x67e12c808d0b0e 0x6a40dd807d0c9d 0xb3c159882480fb 0x161c0cf80e500fa)) (q (w 0x73c0f7419f811a 0x56c19d805b0383 0x25c40ca8501051a 0xfc3a68259033e) (w 0xf42c385690ae6 0x1b9401d81f3011a 0x143401dc73d0d3a 0x20c1b08658807f)))) (w 0x18f4090814700fe 0x9340d481bb034a 0xadc03d0ae6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123314123386406114666217497),(1,9150621001736144674848),(2,117661637238967),(3,16711803063),(4,1277980),(5,14161666199),(6,1761313),(7,1053944578527313966),(8,129205166858286),(11,12282109985),(12,1490998),(13,7969822190145161576593),(14,258938448018291339841239269359849318492178955393761298),(15,136901748514988),(18,1612415116274950179),(19,1414163272303001611),(20,8043712763525550276654),(21,1753174),(22,85772108693537),(23,1135043461244207159),(24,428),(25,69520835506133846121111594),(26,10738679961),(28,8523382169133892862102),(29,1117021915640709175),(30,432),(31,1139539913777561655),(32,9297996768446171766810),(33,11409670193),(34,12148154512),(35,9731956782),(36,1135000575055970365),(37,113809185431598),(38,1171502),(40,13892706350),(41,9149850803727969402912),(42,12986944724889504055321),(43,10469482555),(44,47834259308566),(45,7870322672225898957079418149060642),(46,14429937710),(47,13892821145),(48,15503999127),(50,1040449174217523246),(51,1135036313882026191),(52,777501306705948848661551530011),(55,12081004712),(56,2214813719),(57,3689785713937504026653),(58,1121523315976249390),(59,53332220182560),(60,136903762043084),(61,1040455773166624921),(62,136354541740078),(64,563003285037121565),(67,846783329437295936797848035379),(70,413),(71,9298167921727169224736),(73,136903761952921),(77,119861197529271),(78,416),(79,37480722275694266527842365),(80,1441184319908610073),(81,1058459725644046382),(82,977394928928890926),(83,118207768829998),(84,12550856750),(85,15503540270),(87,100948884998028436179181582),(88,1121523313090437166),(89,202317388062737),(90,1824007880823816219),(91,986399379404070995),(93,9298140883638609731611),(96,14430101550),(99,623986461906437495583209160721),(101,1012672735015357640706493792288),(102,986402131404865678),(103,32989040082969),(104,9298140883636797956128),(105,50583642497050),(106,981863890114265121),(107,138554169057315),(108,5239141060101544460320),(115,1396148323836420118),(116,166029410222094),(117,128657893703713),(118,136349912006689),(119,70730646787499303255793686),(121,265742616799428630),(122,1360113478899417102),(131,175925551767584),(134,9187518998432672448654),(135,6125867123947898378954145863573518),(136,2535548817784198423388617124937762),(137,123705394077742),(138,129207784546347),(139,986399382491603098),(141,136901614207129),(142,175925887369248),(143,1067469673812541582),(148,421967084667289578646179748031015021772834),(149,481935193277063238),(150,175925887434800),(151,79168595681312),(152,127008090284239),(153,12282290222),(154,127005875298350),(155,68726658228266),(156,1121523315238363340),(158,777458384895053158769477689390),(159,138548129792049),(161,7342856269032351483783344361922656),(162,1950089428668399638),(163,1396146674501730326),(165,1396146674501828646),(166,8486511163792654278743),(167,10335035415),(168,10336018478),(171,32342455257719094366240786),(172,13356005718149585920045),(173,460556614690752489992042692640),(175,837748151007264784),(176,680075983017222170),(177,120408805449881),(178,87971266175022),(179,10994736881380184383498),(180,102815948431406),(181,129204227498030),(182,1396146124410372118),(183,129205167022126),(184,102266125508655),(185,128654404575279),(186,14429667473),(188,83569394016289),(190,1117015867520688157),(191,1008894280548491288),(192,15101018170),(193,68722698223645),(194,1441220604195176480),(195,981902928750502038),(196,1058448727105191982),(198,563003285842878538),(199,127008761053230),(200,777520038636113978410867761199),(202,166029410254886),(203,1441220603993653277),(204,30790016974870),(205,981870490875019297),(206,420),(208,96768433111086),(209,96768432914478),(210,96768164479022),(211,93469629595694),(213,623989487689195120235014447136),(214,424),(215,53332488421393),(217,9298086822849754652747),(219,127008761110574),(222,97318390079534),(223,4026916896),(224,963211045525045199075155394570),(225,932356184949768238),(228,102266863534126),(229,1053956124741730350),(230,12415533088),(231,11437373171306787553299),(235,481935743771099215),(237,2150183024433192946639856491315210),(239,30789479956497),(242,8043708210992822616093),(243,164379270201354),(244,69953138559446170245179236742259343394),(245,86321998733358),(246,1824012830304206920),(247,213857293451274),(250,871585958027161600006392594464),(251,37782953631507184999530530),(252,463920795304517711),(253,76170591758937146599866416),(254,7785431122),(255,53332488618016),(256,747805852612901954708832616486),(257,111607611711530),(258,50180385232885341968731617219062284306),(259,500954136914023236557900540666777157885984),(260,15053106169082507141192),(261,824256598410469415),(263,4026925088),(268,76170960639791918406385712),(269,13893034017),(271,58830784905258),(272,26391433527334),(273,114905475416096),(274,15052993577442286829597),(275,11585690321747351920666),(276,74961665939322517894856736),(277,53332220174368),(278,13355924648407215857675),(279,11807033199947459985440),(280,13651072556336153288754),(281,8670987648019868377134),(282,11806956639301738651680),(283,1116992773346951200),(284,14429692049),(285,1414163272303001642),(286,2213875031462952304666),(287,27808651550404043046469658),(288,11812397102),(289,32439284351002),(290,118209983733806),(292,1058448728111824942),(294,3758489632),(295,8782530964222715566986650928168974),(301,30226429398166602210934808),(302,911156513674562002119505051682),(305,886435798775119776134115835951),(306,11142297321521979711530),(307,76170370343981559700733984),(308,15052993577442018517068),(309,8080367517457847828522),(310,563003285104230429),(311,74962034928281279789801559),(312,7785300018),(316,69521278336098899612852249),(317,463918595676708878),(318,1117015866715340832),(319,79168864116768),(320,4026990624),(321,14759061659006066393138),(322,3758481440),(323,563003285909757984),(324,6979977264),(325,563008783803605040),(326,175925887434799),(327,8265105228604317564986),(329,123155504037921),(330,8043618133502381711411),(332,5239141059551184560154),(333,8265069188805604884512),(334,563003285842821152),(336,53882311598165),(339,9187519000082476818574),(340,481917599413035034),(341,1020093423558577686669863174176),(342,1117016414861140025),(343,794823699591872109683300106262),(344,30225064149929771279728650),(345,10738671662),(347,127008761372718),(348,130306826485965),(349,139104865189921),(351,78620316254224),(352,31738066301526758991953954),(353,265742617403465750),(354,981870487184031777),(355,1396198901304148006),(356,127007486197806),(357,30831187428854747728461856),(358,503670077229648195670069055984511423414290),(359,1441220604195176496),(360,1396207697397170198),(363,8486430071511235362848),(365,37782843023093190155943968),(366,4612163454967430438944),(367,123708883566670),(368,1008925627905581208),(369,24696889392),(374,1135020366264647741),(375,12987070831176561827872),(376,5111677283456630443423591022575648),(377,9298217483321558556858),(378,9298276005919874048032),(379,503638508227111580102311969406629961859106),(380,53330273763357),(381,175925887361056),(382,1058470171944599757),(383,12987624843758239711264),(384,114363102478382),(385,202316918300751),(386,240187873709296282649447604250),(387,166029410254883),(389,1058470168655405131),(390,102266863534223),(392,9298086797557765627936),(393,120410886193306),(394,9529860139),(395,827014676889565655717609332750),(396,103372308198059121276739606),(397,76169189527157771176722464),(398,1135035763991093344),(399,927843784329928762),(402,8264961083726608728111),(403,76170960189362133862301728),(406,9298194897142962077738),(407,846827157241300861125963472951),(408,13652184947094119399474),(409,29319808824933322819051542),(412,623991301078167736560466616407),(413,704545),(414,13355974798),(416,113813011087406),(417,8670987640872774352943),(418,1053962173465280558),(419,12349530158),(420,114363102445614),(421,114363102060590),(422,123705125642286),(423,8707921672960638025775),(426,8670987648569691291695),(427,8670956116773820284975),(428,113811266027566),(430,1062978719843835950),(432,84122707042350),(433,194620672491619),(434,1058455326389551150),(435,1053962173465051182),(436,113811265994798),(437,1135030266030686301),(438,14429667374),(439,10738647086),(442,1261601),(443,74961038475251105367703584),(444,275398975851762522354347258413030973939846898245812256),(445,1053962723690922138),(453,1558296054712647754),(455,32438814482449),(456,1585320401323032608),(460,1585320401323098192),(474,94909974701381909530165295),(479,1585320401054203921),(483,3481903),(487,16980377696),(496,103371275130819516299927622),(497,11142315338119512449038),(515,3383355),(516,68723436552224),(522,1310874),(523,1657393389530521617),(526,68723436568618),(527,175925618925600),(540,53330005327897),(543,68726725247035),(544,32989308665882),(547,481918149437308975),(551,1884387),(552,1917155),(564,12282380454),(566,11807033179050565034016),(574,130872972157180921396854798),(579,1621353597059530792),(584,203424282624101),(604,1253521),(610,138554371571884),(630,138554908508340),(639,32989308706842),(640,68723436544032),(654,14315123789751604543522),(657,15089887040847405711394),(659,1657393389530382383),(662,3547451),(663,1135030261869445181),(665,463901001410535438),(667,123707608768662),(668,12618036867212570648598),(673,1504255607157899278),(674,3350811),(676,12987624833855320195104),(678,14794739135668052885538),(683,61479310086317331555417466732972146722),(684,15503917271),(686,3350827),(689,3449191),(691,15100993681),(692,3547439),(694,3383607),(697,3547447),(699,3350841),(705,119861197455510),(711,3547457),(718,12987070831177098764368),(719,123155772538913),(722,3481935),(723,3514703),(725,8523382168583667310797),(728,1855536377958367264),(729,3514711),(736,1008908581313396769),(737,3514715),(739,123159127916625),(747,123705595445390),(759,136351656902713),(763,76170997623369657875005612),(771,3449203),(780,8265118744350733107257),(790,129206643695786),(792,1441182120482701337),(806,9298140911124588765262),(839,119861197529238),(841,1657384043010449455),(848,138550948626493),(851,12282208401),(875,7896044216647773003834),(894,916146359718113035518801985586),(899,1053968771675086944),(903,9298140877039728304144),(906,481917599077490714),(908,1441220603389673501),(936,1504255607157899334),(940,1058459725644046478),(941,1121523865061097589),(946,1053962173465280654),(947,8707921672962785788108),(948,968376736571383963),(951,1558295504688332826),(959,1558296054712688666),(966,1396148323836420134),(968,118209782169742),(969,74955503988154381854113816),(978,3514721),(982,109417084888105861599985738),(983,123155772473377),(993,3449175),(1012,1585320401054588960),(1015,136354475409441),(1016,1053968769124950074),(1024,138554371612844),(1026,108202698242195238399959087),(1027,120410080493651),(1030,1053962173465026702),(1032,1053962723422486682),(1042,136349642858551),(1047,1117015867252736089),(1048,7896134288640320413774),(1050,91277847448039477437923375),(1051,12618009843415447429145),(1052,13208332681418425950255),(1053,68723436421137),(1056,1585320401323024416),(1059,3416427),(1060,120410617364573),(1061,13651032017342168522807),(1065,13651612981694099316791),(1068,13892903066),(1071,1008926722719072289),(1079,100616052621465),(1084,702640715096104976),(1092,3506223),(1095,1630371791766306890),(1096,1842027226665984034),(1098,1135036313881641130),(1099,12483748006),(1107,120407261945998),(1108,120407060521102),(1109,1657384043413250121),(1113,10335993889),(1119,1121523315976626377),(1120,13892796566),(1121,1117021362930966571),(1125,15571149026),(1131,12282232977),(1147,13892845722),(1152,100616052613262),(1155,9298086840441269624910),(1158,12282232974),(1160,9298122867041077305433),(1162,13577366647034503503951),(1176,10738679953),(1178,1630361895557636173),(1181,102816552403098),(1184,15503851727),(1187,14698152093),(1191,1441220604195110944),(1197,15503671479),(1201,130306826453197),(1202,118761685925911),(1214,100954456558823269682831407),(1218,15503655095),(1221,1117005966949605391),(1225,15100985398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2520103 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x8120cfc13d0555 0x49c13281cf0216 0x99401181da83ab 0x76e34886e10a66) (w 0x9540ea86990aad 0xa140f181db03a2 0x161c0d881bf020e 0xf42b98569011a)) (q (w 0x137a0eac19d0c0e 0x79a0f8c45b08aa 0x42c0bd816700d6 0x1e340a581470046) (w 0x8e093853304ca 0x1e3412981230aad 0x1b8434c81d104aa 0x1ae0d8828d0046))) (q (q (w 0x8e0d880230519 0x56c0dd80470c79 0x84c0ed4147849a 0xa140d881bf020e) (w 0x15a404685870dba 0x49c0e0414b807a 0x42c0aa85570a3a 0x85410980270476)) (q (w 0x7c419d806b04ea 0x12043ad415b83a2 0xa7c1a9846f04e2 0x5b403f83a50746) (w 0x6742b1803d0ae6 0x6ec11c863c82cf 0x51c12686750056 0x7060468587032e)))) (q (q (q (w 0xbcc18d81010051 0x3ec33a402980be 0xa436a80810566 0x1b9c0e082170cb2) (w 0xa6227803f0db6 0x83c080c05f0d41 0xb6c09e82170cda 0x12540edc04f01b2)) (q (w 0x7c401e852d007e 0xa40e8819d0c0e 0x6ec023865083cf 0xdcc1bc824d01b2) (w 0x1c2c19a822b1082 0x79c16d87350e8e 0x17e4296860703e2 0x23401e819d0b92))) (q (q (w 0xa40e8803f092a 0xac1e481668053 0x754336812702cf 0x140431882110e8e) (w 0x7c40468587050a 0x79e0e8819d0c0e 0xec24a80290296 0xacc2e04029807e)) (q (w 0x2b414c414b81ca 0x39402788f7040b 0x99607282b28473 0x3de07280f702fd) (w 0x2b40bfc04d01bd 0x3dc39a825909fe 0xa4072803f0296 0x24c044801a84e3))))) (q (q (q (q (w 0x120c0fb401b8eb2 0xc7c40286930b3a 0x14cc01b801b0daa 0x18f410882150426) (w 0x170407c80230362 0x1a4436d86e10dce 0xcec072803f092a 0x17e42e485870052)) (q (w 0xf42b98569011a 0xec138819d0ac6 0x2342c3815a8037 0xf429685730ad2) (w 0xcc2011c19d0c0e 0x14740f785db06be 0x84c093803f8a46 0x53c0cc816d042a))) (q (q (w 0x9c0858155015a 0x8c12c841d09fe 0x181c00d81d103e2 0xf40ce85730a5a) (w 0x1254014833b04e2 0x7ba00dc03b0a22 0xa602d81cf004e 0x229a01dc0fb0565)) (q (w 0xacc149859f008e 0x9940bc405b81ca 0x76a0a7c7350e52 0x7440f8803d0a5a) (w 0x5120adc19d0c0e 0x19b42da82170106 0x2ec1824145865e 0x51402f86a10d16)))) (q (q (q (w 0x74439a872906b6 0x7c417840bb8dce 0x5160e8819d0c0e 0x1e3412a81250a45) (w 0x410b80cf0142 0xf42b9808d0b0e 0x7440ce860703e2 0x102421c866c8003)) (q (w 0x33e17482c88143 0x1ccc09e82f90d11 0x181c248837701b2 0x125401e819d0a5a) (w 0x6c37280cf009e 0x67c02940c18182 0x119424a87090d3a 0x7c401e852d080e))) (q (q (w 0x1b940e8819d0c0e 0x14e399801b0182 0x143c37281f305e9 0x251a029c053092a) (w 0x42409440c181fe 0x1e3412a82530276 0xf42b98281049a 0x7440ce860703e2)) (q (w 0x11c102816481b3 0x14c0a580e50fde 0x39403f836e824b 0x4a405a80f28253) (w 0x1c9c42583630bb2 0x119424a80c10d3a 0x2d60ce86070676 0x3b411380ad0225)))))) (q (q (q (q (q (w 0xf429680b50576 0x494029801b03e6 0x9540f440538dca 0x6fc0ce82150426) (w 0x1a7439e82850a02 0x14c00d8465092a 0x93a05ac6e503a2 0x110412182770326)) (q (w 0x7c408488b3015a 0x181c03f80850f1a 0xf40ce81990ae6 0xb3a079c1d10676) (w 0x163c2b9852d0322 0x55401f412584b2 0x181c11d80270253 0x9d410a82130a5a))) (q (q (w 0x744079803d033a 0xcec372869d0e7a 0x6c2328495016a 0x2fc08b405380a6) (w 0x45e0278356816b 0x181c26f829503f9 0x1434029413b833a 0xbbc448826882ab)) (q (w 0xa6c36a831f0596 0x1a4436e86db0dce 0x63a0b2c08d0b92 0x2b435081eb038a) (w 0x5940e882430476 0x7740a9806708ca 0x6c44a807500de 0xf4296802b02aa)))) (q (q (q (w 0xd3c15b805b00a6 0x19e00d8155098a 0xb9c17e8343056d 0x201a033c01b00ce) (w 0x74412184e3015a 0x702037c19d0c0e 0x1bc3738659042e 0x5540a984a50122)) (q (w 0xe8203ac00d0892 0x13941a984f508e6 0x39c26f84e30422 0xf42b9844903a2) (w 0x10a048c19d0c0e 0xc7c1658179809a 0x24434886db0daa 0x34033846500ea))) (q (q (w 0x1e401c807f0272 0xb2a03ac01b00a6 0x1b5418f818f8362 0x1d404780910d22) (w 0x4e403c803900fe 0x5540298465001a 0x6a01cc0670036 0x12940374075819e)) (q (w 0x51a037c44902a6 0x6c23281650426 0x1bc05540cf82aa 0x6c03a805b019e) (w 0x51e0b884aa819f 0xdc42f416585d2 0x6c42a184b90596 0x1b6c14786d5063e))))) (q (q (q (q (w 0x64601885a70d22 0xc443a883870fd1 0x169c04685c9011e 0x181c0e884e30062) (w 0x8541664193833a 0x14b407982750426 0x7440ce8607007a 0x744271835f0326)) (q (w 0x5c425582d30322 0x67430380cf02ca 0x19c224815508ca 0xe4067c02b0036) (w 0xb2201cc155098a 0x59600d803905ce 0x1b5404080b50ce9 0x55403786db0dce))) (q (q (w 0x12ac0b280cf001a 0xe4173829100ce 0x128c055801a80df 0x51a037c06700de) (w 0x2d6037803905ce 0x138c0e886930da9 0x2340ce85f90c0e 0x342d58353011e)) (q (w 0x12c415c880112c6 0x55400d806f016a 0xe601c80670892 0x1b6c373818d0db1) (w 0x55424a815a80cf 0x12c1a8406f8472 0x122423983210652 0x46c09d84e509ea)))) (q (q (q (w 0x129c32c84490126 0x19c1ad82d3106e 0x16cc03786db0db2 0x55426280390062) (w 0x14c00d81390056 0x24e13386da80df 0xd4c03c89650121 0x181c0e8844909c6)) (q (w 0xb6c3944079833a 0x138c03c802b06b6 0x55400d84950892 0x7440ce860703e2) (w 0x24c0aa85f700a6 0x1e603781550072 0x1d9c42980f70e39 0xe40ce86070676))) (q (q (w 0x1e40a58155098a 0x40408e406f80de 0x175410b858f0cb2 0xfdc0fa81af0376) (w 0x1b6c37386d90c7a 0xdac11f81fa80f3 0x29402f80ad0d42 0x13b427a83a905c2)) (q (w 0x6a40e280450292 0x54c2398475034a 0xd04051862d094e 0x13c08f82a70602) (w 0xa9c01582e5052e 0x5540298079009e 0x6c03780a30072 0xa4c02f87ae808b))))))) (q (q (q (q (q (q (w 0x11603780a3008a 0x4f434f82ab0e69 0x14b430381f105b6 0xf40ce814501b2) (w 0x24c02fc1d1011a 0x55400d8465092a 0x7ac05684408123 0x1c74162825901aa)) (q (w 0x45420e40a38e52 0x181c0518853029e 0x2960e8833b033a 0x1bc02280910296) (w 0x2502022c03902aa 0x1b9c36c829d0656 0xbda037c1550036 0xa140df81070426))) (q (q (w 0x14040e881f10d3e 0x6742c38607016b 0x1bc2328495011a 0x1be0aa801b011e) (w 0xca403f829f00b1 0x19c05682d301b6 0xfdc1ad815f01a6 0x1b6c37386d901f2)) (q (w 0x33e19d80e50612 0x8ec013810b0251 0x3cc13a8213042a 0x674296860703e2) (w 0x3560e8833b007a 0x119424a806f019e 0x24a037c1550036 0x6c2328495016a)))) (q (q (q (w 0x181c046858702aa 0x121a049c06f033a 0x15742f382010246 0x12ec1d6826903da) (w 0x16741cc828905aa 0x19c0d883f70d26 0x1b9c36c86d5063e 0xcec24880d50db6)) (q (w 0x15a43038093001a 0xf40ce85c90bf2 0x1254022806f011a 0xe40aa801b08ca) (w 0x1e40de83588073 0x1d401c816b02aa 0x6c02782a6808b 0x230203cc07500a6))) (q (q (w 0x161c056856d058e 0x6a4090894f047a 0x2ec1ac81a704b2 0x74403c802b009e) (w 0x5540b58075008a 0x45c03740458072 0x7ac31e4045808a 0x19d40d881bb017e)) (q (w 0x1b5418f80810596 0x1d634886db0dce 0x1c2c19a818f00bd 0x125402f40798d3e) (w 0x125403c850108ca 0x554022846500ea 0xb7439a405f8036 0x125403a805f0e56))))) (q (q (q (q (w 0x1140aa801b08ca 0x17c049809080bf 0x12e431e4045808a 0x17e36d85c101f2) (w 0x7c411d810b007d 0x9d41098215004e 0x674079852d0c0e 0xcec24a805b007a)) (q (w 0x5dc232805f03a2 0x9e00d80450072 0x1bc02282390295 0x214c185403f804e) (w 0xfdc1ad85050716 0x186c2e1860704b2 0xc40ce814f0146 0x16e0e8833b011a))) (q (q (w 0x181c1758853095d 0x16c38e819d014a 0xe40aa816b0296 0xfc01380450676) (w 0x2e40e984e28073 0x9a446585450892 0xb5416c877f0902 0xfdc1ad839909aa)) (q (w 0xc7c03381b101e2 0x1b6c37386d90daa 0x170c30380d50922 0xc40ce85c90bf2) (w 0x119424a8039011a 0xcec00681550036 0x144401f8027008a 0x22ac088401b80a6)))) (q (q (q (w 0xe628686e4804f 0x11c0e180430431 0x223c31e815305a6 0xe43738417026e) (w 0x1b843f886e30db6 0x274423808d0bf2 0x15c27f403f8036 0x2304021c0ad017e)) (q (w 0x3c090816d00fe 0x74400d803d0ae6 0x4c4604045809e 0x54c3b28243015a) (w 0x13c022805386ce 0x10c1f440458036 0x67430384e306a6 0xfc417f404383a2))) (q (q (w 0x1d243a2844b0086 0xfc022808d0b92 0xac2021c50d0036 0x42403681b504a6) (w 0x1e34073824d0502 0x7440f8803d0ae6 0x161c083819d0c0e 0xa8c0954057811a)) (q (w 0x15c10b872704b6 0x1c243f48335045a 0xdc40f8808d0b92 0x67430384df09c6) (w 0x274423893503a2 0x152413787450896 0x1d24399808d0b92 0x6c02280430a1a)))))) (q (q (q (q (q (w 0x2fc0204043807e 0x1fc1684041815a 0x6c02788c1001e 0x138c16980b6808b) (w 0x16e00d802e80af 0x2342e488491081 0x181c22584e306a6 0x9a02fc1d1033a)) (q (w 0x564259828709d2 0x112c26f805f0e16 0x7c404e88470bf2 0x41c0ce860703a2) (w 0xb02013c08d0b0e 0xaac1098915036a 0x36416b87050e8e 0x2342fc80d7004e))) (q (q (w 0xf42b98045064e 0x6c02181d10082 0x15c21f4027807e 0xc7439a87070f5a) (w 0x6743038041004e 0x74400d809d108e 0x14a013c043007e 0x9c01f801b009e)) (q (w 0x401d866c80a7 0x1d1c385872901a2 0xdac05681ea8003 0x964143870f09fe) (w 0x17e406b8001082e 0x9c0298327011a 0x50c01f801b0086 0x10c0138053064e)))) (q (q (q (w 0x6c04e8847007e 0x9e05681608003 0x394026837b01c2 0x9c06f403f801a) (w 0xc5a013c0e501c2 0x9c01b80470b8e 0x181c01885a70dfa 0xfc0e8800d033a)) (q (w 0x4072814b0396 0x3628780018036 0x11201fc2170ccd 0x20ec32540418082) (w 0x144402d40438e8e 0x60068001008b 0xf4296806909fd 0xa0a006c1d10036))) (q (q (w 0x5ec0ab854d03a6 0x121417d8213032a 0x98c3718285024e 0x1a4436e86e10fe2) (w 0x15a4046858703e6 0x6743038563007a 0x59a029c0010036 0x19a40ea81270422)) (q (w 0x2342c3874300d6 0x181c0e881f10ae6 0x15a40ce800100a6 0x18c43a4801b007a) (w 0x6c000808d0b0e 0x20d4139878c80af 0x16e0e88447024e 0x15c02d850d0e89))))) (q (q (q (q (w 0xf42b9856900a6 0x7f2029c4f70002 0xe340ab84e303c2 0x20e42428085032a) (w 0x98c37180ef024e 0x7cc36e86e10fe2 0x181c2b1803d0ad2 0x15e000801b033a)) (q (w 0x15c27b80230001 0xb0a011c0530676 0x8c0ae82a900e2 0x4029833b00ae) (w 0xdc19186d48047 0xa7c169830f0656 0x20e4447852701d2 0x1fc437186e7024e))) (q (q (w 0x15a404685f90dc2 0x211c0ce8563007a 0x8c000801b013a 0x6c0f3874880a7) (w 0x15e02980230002 0x7440ae805b0659 0x49c014833a80b7 0x1d0c02b812504b2)) (q (w 0x7c402d869b0e96 0x4011805303a2 0x15a42b9852d0c0e 0x600d803d033a) (w 0x209412b803b0d11 0x3623280d9001a 0x186402583bf0c69 0x4c403d810d0752)))) (q (q (q (w 0x14340064023917e 0x52a014c0010072 0x134013404b8a1e 0xa6014804b004f) (w 0x85c31e84b90cb1 0x17e436d81c1082e 0x1b9c00d86e3011a 0x4fa025c1810052)) (q (w 0x1c2c33682ab014e 0x2b41b640538e6a 0x35c029825909fe 0x8c06c8217011a) (w 0x85c04685c903e6 0x8e228846501b2 0x74401e85730081 0x102418a841c8083))) (q (q (w 0x74402780410176 0x2244112868a8083 0x2104155803b075a 0x1cd4385866d0fd2) (w 0x2bc32340538b92 0xdc02382bf02da 0x54c0d081a30242 0x102420e81a90376)) (q (w 0x23406b804100a6 0xc42d3803d0ae6 0x67430381d103e2 0x36410b82130036) (w 0x119400680230056 0x12c00d80290002 0x8c288800c8047 0x52a006c0010096)))))))) (q (q (q (q (q (q (q (w 0x8e0068181004e 0x3601180270019 0x972011c10b060d 0xe437384b304be) (w 0x6c420f81bf0426 0x423286910dc6 0x3404685f90b0e 0x3ec06f40278036)) (q (w 0x8bc34480370053 0x2342c381b107c6 0x6fc12b803d0ad2 0x1d2415480ad03e6) (w 0x9c00d800d0a1a 0x7c416e874a8083 0x12e0ce860703a2 0xed404780290141))) (q (q (w 0xdc15480ad0a5a 0x12c0e881b107c6 0xf42b480270082 0xba013c00d0036) (w 0x6c02080270a22 0x21409182b0804f 0xb0c0ca825304aa 0x57415484470042)) (q (w 0x7c42b480eb021e 0xf40e8819d0c0e 0x860d8833b0036 0x15a401180390a1e) (w 0xa6013800d007a 0x436d89410431 0x1b9c0d885270656 0x2342fc86e30052)))) (q (q (q (w 0x60c0801b001a 0x15a40118021004d 0x6000800d007a 0x600080290089) (w 0x400c80950391 0x6e00086ce801b 0x2432010c0010031 0x44c94027809a)) (q (w 0x3ec41783be8053 0x26c35380e10c9e 0x1cc3448095009e 0x1b9439e87270e66) (w 0x1e9422783550046 0x3401e85690062 0x175c062402f8036 0xd5400d80951182))) (q (q (w 0x13c017800d089e 0x25418680e0805f 0xbc01cc01b01ca 0xa141058194805f) (w 0x230c3a48715038e 0x25446080ad0dca 0xbc006803d0ad2 0x256c00d821b0036)) (q (w 0x3601080070036 0xbe4c282110509 0x83a020c00d0e11 0x6ec0598409013e) (w 0xeb404583610c9e 0x8ac41786e50756 0x17242fc85490082 0x914015800d011a))))) (q (q (q (q (w 0x3a022c4950036 0x6c0228133009a 0x1161228020801f 0x20c43268163120d) (w 0x22c1b086508097 0x14e3a3866d018e 0x81c342803b0299 0x12c029829d04da)) (q (w 0x172403b81ff00aa 0xc42d3808d0bf2 0x193445489068077 0x171c3858287008e) (w 0x11e0068335063e 0x2c448882350dad 0x161c02380770076 0x114015800d011a))) (q (q (w 0x8400784950a1a 0x7fc286804a80af 0x11a025c00d00ee 0x114010804b0a1a) (w 0x6e40654047801e 0xec029828b0412 0xc0c02a83ad0a1a 0xcd4012822b1082)) (q (w 0x17242fc8563008e 0xac0db808d033a 0x3402b8451008a 0xd1a007c021001e) (w 0x1cca012c1850422 0x9439a403b801e 0x2342c3803b0a1a 0x400786c50db6)))) (q (q (q (w 0xe941d4827c801f 0xa14108820d002a 0x3c010800d0132 0x160c05f86a0804b) (w 0x1e4404c80150a1a 0x11f41088037041a 0xf40d88285037e 0x940108099001e)) (q (w 0xebc12a8792802b 0xa240a081e30dca 0xcd414281bf0456 0x5401580010082) (w 0xb2a012c00f0362 0xee19a81b10d3a 0x3436a850d0621 0x15dc10e4041801e))) (q (q (w 0x1541658269090a 0x16c419a822b0512 0xb8c14281bf03c6 0x1040d8808d0bf2) (w 0xf43d285690046 0x5401580251112 0x11f200ac00f0002 0x23a011c0370362)) (q (w 0x3e0078015079e 0x1f4327838f0d11 0x56372800f0182 0x3c00a80950699) (w 0x91400d40158036 0xdc2eb86888037 0x193c0dd827b071e 0x1d141a6800d0e12)))))) (q (q (q (q (q (w 0xc6438440258dca 0xac012804180fe 0x5401885b30036 0xb7a00ac00d001e) (w 0x3432081bb0812 0x3c28880148037 0x96014800e802b 0x92014c511001d)) (q (w 0x11f2022c00f0ace 0x9400680991316 0x3a023c0150362 0xf8200dc6e50036) (w 0x1a2407f840d017e 0x143c021404b854a 0x16cc007801b0096 0x95c023802b0062))) (q (q (w 0x1b9401e801504fe 0x3e0078511008a 0xaa00dc099030d 0x6b42d2801b12fa) (w 0x1140128015001a 0x225a006c029001e 0x3e010800d026a 0x3c012802f0019)) (q (w 0x3e0728026801b 0x240200ac0390019 0x5c149808b061a 0x1444000801901ca) (w 0xa4a000c00d002a 0x199a006c0e511ae 0x5632e86610a72 0x8da00bc21f0e91)))) (q (q (q (w 0x4dc3a6401b8352 0x24ec00040218e8a 0x9e0b78000804b 0x2014c0c30001) (w 0x2f4000402f848e 0x10e12580008073 0x2022c1690001 0x1da400040478466)) (q (w 0x14e1ae80008097 0x202ac2490001 0x2a4000405786ca 0x16002800080b7) (w 0x2008c0110001 0x194000405d80ba 0x19629b800080bf 0x200fc01f0001))) (q (q (w 0x11400f40018312 0x1444068368803f 0x86010874880a3 0x19e2023c44f008d) (w 0x92033c1e50456 0x1d12034c029004e 0xb4c0128153002e 0x1a4014804f019a)) (q (w 0x174034802906f6 0x71403180e0802f 0x15c02a83490022 0x11c1ac804f0316) (w 0x14e227802700a6 0x1c9c02ac3f901a5 0xe400480ad0056 0x14c1a280131182))))) (q (q (q (q (w 0x15e399805d002e 0x174029826f0055 0x8c41ad808680c7 0x1c743988701054a) (w 0x181c03186c50e5e 0xac02b819d0f86 0x15e02e801700a6 0x44027833d0689)) (q (w 0x38a008c04f01c2 0x19e2031c095009a 0x15a02ac6ff00aa 0x88c1a5405780b6) (w 0x230400583e907e2 0x143402b400b8052 0x2c034837a80b7 0x932005c02900ba))) (q (q (w 0x90433181a9042e 0x1ae01488c102a2 0x9ac4088353010d 0xa4012870702a6) (w 0x1c0415287310d8a 0xc42d9872f0056 0x1b14035806900ba 0x4c1a2400b8016)) (q (w 0x602788c10002 0x54009c3af04f1 0x544071807f002b 0x401885b3009a) (w 0x1a6005805d0056 0x1c8c39282030601 0xac0ff80d30656 0xdac1b3815300ba)))) (q (q (q (w 0x2b4005805300b6 0x52035c0690072 0x191200ac07f0112 0x34c19b86610972) (w 0x4c02d836b03fe 0x2b4005802b00aa 0x17403580690072 0x16c1b580d28027)) (q (w 0x4c38e805d0056 0x2c0008039015a 0xaf4150801c8003 0x169c2e18083010a) (w 0x1c1c02c812b03ae 0xd6c0fc87310062 0x1a5439586c5008e 0x1cbc38082a50e3a))) (q (q (w 0x2c0098001003b 0x5fa000c05d0056 0x2e00080e50052 0xc42d9801506dd) (w 0x4402e802b003a 0x6000800b01ca 0x7c10881790499 0x3c02b8001068e)) (q (w 0x143c01040018002 0x40128153004e 0x3e0a980248017 0x44081801b00a1) (w 0xfec0d9401380a6 0xe4069876f0012 0x65c3444015815a 0x105419c80ff055a))))))) (q (q (q (q (q (w 0x4c39380150226 0x23401885870b86 0x5c029850f0e92 0x4e02e802b0002) (w 0xc42d9804106dd 0xa400980e50022 0x144402e802b0016 0x2e03180018002)) (q (w 0x2c099802f08d1 0x1340d3400b8002 0x600081330016 0x17c00080450155) (w 0x882000c00100ba 0xf1c07a400b824e 0x4e0078011835a 0x764021825104fd))) (q (q (w 0x54c01b8010802b 0x6e0ba802a802f 0x18c415783330e51 0x19b448883350106) (w 0x6c40c1870b0e6a 0x12e407e8009070a 0x14340008019082a 0x4640b9401b8036)) (q (w 0xf2403b8324803b 0x7e00085590752 0x129418981ab0649 0x5c071808900c2) (w 0x143400f802b004a 0x6c2e380010362 0x9400e8014802f 0x56000801b002e)))) (q (q (q (w 0x6c400a800f0065 0x14ba007c0010036 0x1e940df82ed1082 0xa401c836b0062) (w 0x1434000800f002b 0x25401180e2801f 0x3c00bc001007a 0x3e000850d002a)) (q (w 0x11fc22884a50049 0xad442c804f0652 0x1c643294015801e 0x6e20f82170cda) (w 0x6c4097800b007d 0x54c00c801b01fa 0x143401e858f004a 0x2304027808901be))) (q (q (w 0x2e0078001002a 0x19f200ac0970d1d 0x34c0df872904c2 0x54015850d06d6) (w 0xa401c80ad001e 0x3c00380010016 0xdc0d88012800f 0x2e00080e501be)) (q (w 0x12e42cf400f800e 0x32009c0390f5e 0x4c06e800f0116 0x1cca003c00701ca) (w 0xc23287090076 0xa12001c001000e 0x2304044800f8bde 0xe00380010006))))) (q (q (q (q (w 0x1ccc344817d0721 0x193a00ac0310f4a 0x8dc39984b9067e 0xa401c80150362) (w 0xe00380010006 0x7340254015802e 0x12e42e38228802f 0x5c3998067105e)) (q (w 0xe400180010362 0x1e00380150052 0xa4003809b0009 0x2a001c003002a) (w 0x32002c0030026 0x4c00280e510de 0x1628780038006 0x1e14088790ca1))) (q (q (w 0x1a005c5110005 0x24c2003c5ef03be 0x14003400d820a 0x34000841501fe) (w 0x122003c00b0006 0x6c413f801102a6 0xdc032800d0a1e 0xc003809501c6)) (q (w 0x40c01a40078002 0x1e1ba80070006 0x41400088d7001d 0x4b2006c00b0006) (w 0x34c0d8858f0192 0x66c19d8009007a 0x2c00688d70bde 0x2b40018001020a)))) (q (q (w 0xe00380290072 0x6c400481830e99 0x2c0028039005a 0xe00380010006) (w 0x11b434482610e99 0x12e4076803d0b1e 0xe4000800b000a 0x3000e)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h56 h57 h59 h60 h61 h67 h69 h73 h79 h95 h96 h97 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2520103 := ⟨⟨⟨⟨⟨(R u1 Z14 1),Z1369,Z2343,Z3832⟩,⟨Z516,(R (R u32 Z1631 32) u64 64),Z2647,Z3953⟩,⟨(R u79 Z808 79),(R u98 Z1943 98),(R (R Z3199 u61 61) u64 64),Z4105⟩,⟨(R u82 Z1103 82),(R u98 Z2154 98),Z3595,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1424,(R u63 Z2388 63),Z3877⟩,⟨Z587,Z1751,(R (R Z2726 u55 55) u61 61),Z4017⟩,⟨Z917,(R (R Z2005 u111 111) u119 119),Z3327,Z4126⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3680,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u79 (R u67 Z331 67) 79),(R Z1472 u61 61),(R u128 Z2478 128),Z3906⟩,⟨Z654,(R u34 Z1813 34),Z2788,Z4039⟩,⟨(R u18 Z985 18),Z2039,Z3445,Z4152⟩,⟨(R (R Z1232 u96 96) u120 120),Z2255,Z3738,(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨Z398,(R u32 Z1516 32),(R u98 (R u82 Z2586 82) 98),Z3930⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z1877,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4059⟩,⟨Z1043,(R u57 Z2083 57),Z3538,Z1043⟩,⟨(R u18 Z1297 18),Z2309,Z3787,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R (R Z1390 u95 95) u123 123),Z2357,Z3839⟩,⟨(R u79 (R u67 Z543 67) 79),(R u34 (R u1 Z1668 1) 34),Z2681,(R Z3959 u60 60)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1958,(R u63 Z3246 63),(R Z4112 u60 60)⟩,⟨(R u82 Z1113 82),Z2179,Z3615,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1436,(R u63 Z2399 63),Z3881⟩,⟨Z615,(R u67 Z1779 67),(R (R Z2748 u119 119) u125 125),Z4023⟩,⟨(R Z940 u3 3),(R (R Z2010 u111 111) u119 119),Z3335,Z4132⟩,⟨Z1182,Z2223,Z3688,Z1182⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1495 u95 95) u125 125),Z2488,Z3911⟩,⟨Z687,(R u98 Z1828 98),(R u56 Z2872 56),Z4043⟩,⟨(R u82 Z1007 82),Z2046,Z3488,(R Z4160 u60 60)⟩,⟨Z1236,Z2259,Z3758,Z1236⟩⟩,⟨⟨(R u1 Z417 1),(R Z1552 u96 96),Z2598,Z3935⟩,⟨(R u32 Z789 32),Z1892,(R u57 Z2972 57),Z4079⟩,⟨Z1051,(R (R (R Z2114 u73 73) u97 97) u121 121),Z3543,Z1051⟩,⟨(R u82 Z1316 82),(R (R Z2325 u111 111) u125 125),Z3800,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1394,Z2362,Z3849⟩,⟨(R u67 Z547 67),(R u98 Z1735 98),(R Z2696 u120 120),Z3985⟩,⟨(R u18 (R Z900 u2 2) 18),Z1973,(R u128 (R u127 Z3296 127) 128),Z4116⟩,⟨Z1130,(R Z2191 u59 59),Z3620,Z1130⟩⟩,⟨⟨Z261,(R Z1445 u96 96),Z2450,Z3885⟩,⟨Z627,Z1789,Z2753,Z4027⟩,⟨Z952,Z2016,Z3382,Z4136⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2236,Z3719,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R u67 Z345 67),Z1500,(R (R (R Z2539 u81 81) u97 97) u121 121),Z3917⟩,⟨Z722,(R u98 Z1839 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4049⟩,⟨Z1021,(R Z2063 u120 120),Z3495,Z1021⟩,⟨(R u57 Z1248 57),Z2269,Z3762,(R u57 Z1248 57)⟩⟩,⟨⟨(R u1 Z424 1),(R u63 Z1571 63),(R (R Z2620 u55 55) u59 59),Z3943⟩,⟨(R u32 Z793 32),(R u34 Z1906 34),(R u128 Z3115 128),Z4087⟩,⟨(R (R Z1070 u69 69) u81 81),(R u34 Z2125 34),Z3575,(R (R Z1070 u69 69) u81 81)⟩,⟨(R u82 Z1334 82),Z2329,Z3806,(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨Z159,(R u32 Z1406 32),Z2368,Z3868⟩,⟨(R u79 Z557 79),(R u98 Z1740 98),Z2719,Z4005⟩,⟨(R u82 Z910 82),(R Z1983 u55 55),Z3319,(R Z4122 u60 60)⟩,⟨(R Z1154 u55 55),Z2198,Z3639,(R Z1154 u55 55)⟩⟩,⟨⟨Z310,Z1464,(R Z2460 u64 64),Z3900⟩,⟨(R Z639 u15 15),(R u34 Z1801 34),(R u56 Z2767 56),Z4033⟩,⟨(R u67 Z963 67),(R u56 Z2021 56),Z3399,Z4143⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2250,Z3726,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨Z378,(R u32 Z1504 32),(R u34 (R u18 Z2560 18) 34),Z3924⟩,⟨(R u79 Z761 79),Z1867,(R u57 Z2921 57),Z4055⟩,⟨Z1032,(R u57 Z2070 57),Z3521,Z1032⟩,⟨(R (R (R Z1285 u73 73) u81 81) u121 121),(R Z2297 u61 61),Z3773,(R (R (R Z1285 u73 73) u81 81) u121 121)⟩⟩,⟨⟨(R Z484 u2 2),(R u32 Z1623 32),(R (R Z2642 u119 119) u123 123),Z3949⟩,⟨(R u32 Z797 32),(R u98 Z1932 98),Z3194,(R Z4099 u60 60)⟩,⟨(R u18 Z1077 18),(R u98 Z2145 98),Z3589,(R u18 Z1077 18)⟩,⟨(R Z1363 u59 59),Z2333,Z3826,(R Z1363 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z1370,Z2344,Z3833⟩,⟨Z522,(R (R u32 Z1632 32) u64 64),(R u56 Z2653 56),Z3954⟩,⟨(R u79 Z810 79),(R u98 Z1948 98),(R (R Z3200 u61 61) u64 64),Z4107⟩,⟨(R u82 Z1107 82),(R u98 Z2161 98),Z3596,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1428,(R u63 Z2390 63),Z3878⟩,⟨Z590,Z1752,Z2733,Z4018⟩,⟨Z922,(R Z2006 u111 111),Z3328,Z4127⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3683,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u67 Z332 67),(R Z1473 u61 61),(R u128 Z2480 128),Z3907⟩,⟨(R u79 Z660 79),(R u34 Z1814 34),Z2789,Z4040⟩,⟨(R u82 Z997 82),Z2041,Z3446,Z4153⟩,⟨(R (R Z1233 u96 96) u120 120),Z2256,Z3739,(R (R Z1233 u96 96) u120 120)⟩⟩,⟨⟨Z399,Z1534,(R u98 (R u82 Z2587 82) 98),Z3931⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1880,(R (R (R u57 Z2938 57) u59 59) u61 61),Z4060⟩,⟨Z1044,Z2086,Z3539,Z1044⟩,⟨(R u18 Z1299 18),Z2311,Z3789,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R Z1391 u123 123),Z2358,Z3840⟩,⟨(R u79 Z544 79),(R u34 (R u1 Z1669 1) 34),Z2682,Z3960⟩,⟨(R u18 (R u1 Z836 1) 18),Z1959,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4113⟩,⟨(R u82 Z1115 82),Z2183,Z3617,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1440,Z2435,Z3882⟩,⟨Z616,Z1780,(R (R Z2750 u119 119) u125 125),Z4024⟩,⟨Z948,Z2011,Z3337,Z4133⟩,⟨(R u32 Z1184 32),Z2224,Z3706,(R u32 Z1184 32)⟩⟩,⟨⟨Z336,(R (R Z1496 u95 95) u125 125),(R u57 Z2499 57),Z3912⟩,⟨Z694,(R u98 Z1836 98),(R u56 Z2875 56),Z4044⟩,⟨(R u82 Z1008 82),Z2052,Z3489,Z4161⟩,⟨(R u57 Z1239 57),Z2262,Z3759,(R u57 Z1239 57)⟩⟩,⟨⟨(R u1 Z420 1),(R u63 (R u32 Z1557 32) 63),(R (R Z2615 u55 55) u59 59),(R Z3938 u60 60)⟩,⟨Z790,(R (R Z1900 u69 69) u97 97),(R Z2991 u60 60),Z4081⟩,⟨Z1053,(R (R (R Z2115 u73 73) u97 97) u121 121),Z3553,Z1053⟩,⟨(R u82 Z1319 82),(R (R Z2326 u111 111) u125 125),Z3801,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u32 Z1395 32),Z2363,Z3854⟩,⟨Z548,(R u98 Z1736 98),(R Z2699 u120 120),Z3995⟩,⟨(R u82 Z906 82),Z1976,(R u128 (R (R Z3316 u96 96) u120 120) 128),Z4117⟩,⟨Z1141,(R Z2193 u59 59),Z3632,Z1141⟩⟩,⟨⟨Z262,(R Z1446 u96 96),(R Z2456 u64 64),Z3886⟩,⟨Z628,(R u67 Z1790 67),(R u56 Z2755 56),Z4028⟩,⟨(R u67 Z960 67),(R u56 Z2017 56),Z3384,(R Z4139 u60 60)⟩,⟨(R u56 Z1192 56),Z2241,Z3722,(R u56 Z1192 56)⟩⟩,⟨⟨(R u79 Z346 79),(R u32 Z1501 32),Z2541,Z3918⟩,⟨(R u79 Z751 79),Z1852,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z4051⟩,⟨Z1023,Z2064,Z3496,Z1023⟩,⟨(R u57 Z1251 57),Z2271,Z3763,(R u57 Z1251 57)⟩⟩,⟨⟨(R u1 Z426 1),(R u32 Z1617 32),Z2623,Z3944⟩,⟨(R u32 Z794 32),(R u34 Z1910 34),(R u128 Z3116 128),Z4088⟩,⟨(R (R Z1072 u69 69) u81 81),(R u34 Z2128 34),Z3579,(R (R Z1072 u69 69) u81 81)⟩,⟨Z1341,Z2330,Z3808,Z1341⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R u32 Z1411 32),Z2370,Z3873⟩,⟨(R u67 Z558 67),(R u98 Z1742 98),(R (R Z2721 u55 55) u61 61),Z4007⟩,⟨(R u82 Z912 82),(R Z1984 u55 55),Z3321,Z4123⟩,⟨(R Z1155 u55 55),Z2200,Z3641,(R Z1155 u55 55)⟩⟩,⟨⟨Z316,(R Z1469 u61 61),(R Z2461 u64 64),Z3901⟩,⟨(R Z640 u15 15),(R u34 Z1802 34),(R u56 Z2768 56),Z4034⟩,⟨(R u18 Z971 18),(R u56 Z2025 56),Z3412,Z4144⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2252,Z3733,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨Z379,Z1510,(R u34 (R u18 Z2561 18) 34),Z3926⟩,⟨(R (R u79 Z772 79) u111 111),Z1868,(R u57 Z2922 57),Z4056⟩,⟨Z1037,(R u57 Z2076 57),Z3524,Z1037⟩,⟨(R (R (R Z1286 u73 73) u81 81) u121 121),(R Z2299 u61 61),Z3774,(R (R (R Z1286 u73 73) u81 81) u121 121)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R u32 Z1628 32) u64 64),(R Z2644 u123 123),Z3950⟩,⟨(R u79 Z804 79),(R u98 Z1936 98),Z3195,Z4101⟩,⟨(R u18 Z1081 18),(R u98 Z2148 98),Z3591,(R u18 Z1081 18)⟩,⟨(R Z1364 u59 59),Z2339,Z3829,(R Z1364 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R Z1388 u95 95),Z2345,Z3835⟩,⟨Z528,(R u34 (R u1 Z1663 1) 34),(R u56 Z2654 56),Z3955⟩,⟨(R u79 Z812 79),(R u98 Z1949 98),(R (R Z3201 u61 61) u64 64),Z4108⟩,⟨(R u82 Z1108 82),Z2170,Z3613,(R u82 Z1108 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1429,(R u63 Z2394 63),Z3879⟩,⟨Z598,Z1763,Z2745,Z4020⟩,⟨Z926,(R (R Z2008 u111 111) u119 119),Z3331,Z4128⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3684,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u67 Z333 67),Z1479,(R u128 Z2481 128),Z3908⟩,⟨(R (R Z669 u69 69) u73 73),(R u98 Z1826 98),(R Z2805 u120 120),Z4041⟩,⟨(R u82 Z998 82),Z2042,Z3449,(R Z4156 u60 60)⟩,⟨(R (R Z1234 u96 96) u120 120),Z2257,Z3741,(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨Z402,Z1535,Z2594,Z3933⟩,⟨Z777,Z1881,Z2965,(R Z4063 u60 60)⟩,⟨Z1046,Z2091,Z3540,Z1046⟩,⟨(R u18 Z1303 18),Z2320,Z3794,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R (R Z1392 u95 95) u123 123),Z2359,Z3841⟩,⟨(R u79 Z545 79),(R u34 Z1719 34),(R Z2694 u120 120),Z3981⟩,⟨(R u18 (R u1 Z838 1) 18),Z1969,(R u128 (R u127 Z3291 127) 128),Z4114⟩,⟨(R u82 Z1120 82),Z2185,Z3618,(R u82 Z1120 82)⟩⟩,⟨⟨Z247,(R Z1441 u96 96),Z2446,Z3883⟩,⟨Z618,(R u67 Z1781 67),(R Z2751 u125 125),Z4025⟩,⟨Z950,Z2013,Z3339,Z4134⟩,⟨(R u32 Z1187 32),Z2228,Z3716,(R u32 Z1187 32)⟩⟩,⟨⟨(R u79 (R u67 Z343 67) 79),(R (R Z1497 u95 95) u125 125),Z2511,Z3913⟩,⟨Z695,(R u98 Z1837 98),(R u56 Z2878 56),Z4045⟩,⟨(R u82 Z1009 82),Z2055,Z3491,(R Z4167 u60 60)⟩,⟨(R u57 Z1242 57),Z2265,Z3760,(R u57 Z1242 57)⟩⟩,⟨⟨(R u1 Z421 1),(R u63 (R u32 Z1560 32) 63),(R (R Z2616 u55 55) u59 59),Z3939⟩,⟨(R u32 Z791 32),(R (R Z1901 u69 69) u97 97),(R Z3016 u121 121),Z4083⟩,⟨Z1058,(R (R (R Z2116 u73 73) u97 97) u121 121),Z3572,Z1058⟩,⟨(R u82 Z1322 82),(R Z2327 u125 125),Z3803,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R u32 Z1399 32),Z2364,Z3861⟩,⟨(R u79 (R u67 Z555 67) 79),(R u98 Z1737 98),Z2700,Z3999⟩,⟨(R u82 Z907 82),(R Z1979 u55 55),Z3317,Z4118⟩,⟨(R Z1151 u55 55),(R Z2195 u59 59),Z3633,(R Z1151 u55 55)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z1447,(R Z2458 u64 64),Z3895⟩,⟨Z637,(R u67 Z1791 67),(R u56 Z2757 56),Z4029⟩,⟨Z961,(R u56 Z2019 56),Z3385,Z4140⟩,⟨(R u56 (R u32 Z1197 32) 56),(R Z2247 u60 60),Z3724,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨Z353,(R u32 Z1502 32),(R u34 (R u18 Z2551 18) 34),Z3922⟩,⟨(R u79 Z752 79),Z1854,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z4053⟩,⟨Z1025,Z2065,Z3498,Z1025⟩,⟨Z1256,Z2276,Z3764,Z1256⟩⟩,⟨⟨Z460,(R u32 Z1618 32),Z2636,Z3945⟩,⟨Z795,(R u34 Z1916 34),(R Z3121 u123 123),Z4091⟩,⟨(R (R Z1074 u69 69) u81 81),(R u34 Z2131 34),Z3582,(R (R Z1074 u69 69) u81 81)⟩,⟨Z1343,Z2331,Z3813,Z1343⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z1418 u60 60),Z2381,Z3874⟩,⟨Z565,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2722 u55 55) u61 61),(R Z4013 u60 60)⟩,⟨(R u82 Z914 82),Z1985,Z3323,Z4124⟩,⟨Z1167,Z2205,Z3661,Z1167⟩⟩,⟨⟨(R (R Z321 u3 3) u15 15),(R Z1470 u61 61),(R u128 Z2475 128),Z3902⟩,⟨(R u79 Z647 79),(R u34 Z1810 34),Z2778,Z4036⟩,⟨(R u18 Z981 18),(R u56 Z2028 56),Z3427,(R Z4149 u60 60)⟩,⟨Z1211,Z2253,Z3735,Z1211⟩⟩,⟨⟨Z396,(R u32 Z1513 32),(R u98 (R u82 Z2577 82) 98),Z3928⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1874,(R (R (R u57 Z2933 57) u59 59) u61 61),Z4057⟩,⟨Z1038,Z2077,Z3525,Z1038⟩,⟨Z1288,(R Z2300 u61 61),Z3784,Z1288⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R u32 Z1629 32) u64 64),(R (R Z2645 u119 119) u123 123),Z3951⟩,⟨(R u79 Z805 79),(R u98 Z1937 98),Z3197,Z4103⟩,⟨(R u18 Z1083 18),(R u98 Z2151 98),Z3593,(R u18 Z1083 18)⟩,⟨(R Z1366 u59 59),Z2341,Z3830,(R Z1366 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R (R Z1389 u95 95) u123 123),Z2356,Z3837⟩,⟨(R (R Z533 u3 3) u15 15),(R u34 (R u1 Z1666 1) 34),(R Z2671 u60 60),Z3956⟩,⟨(R Z829 u96 96),Z1955,(R Z3228 u125 125),Z4109⟩,⟨(R u82 Z1109 82),Z2172,Z3614,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1430,(R u63 Z2396 63),Z3880⟩,⟨Z614,Z1777,(R (R Z2747 u119 119) u125 125),Z4022⟩,⟨Z935,(R (R Z2009 u111 111) u119 119),Z3333,(R Z4131 u60 60)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3686,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z334 79),Z1490,(R Z2483 u111 111),Z3909⟩,⟨Z671,(R u98 Z1827 98),(R u56 Z2871 56),Z4042⟩,⟨(R u82 Z1000 82),Z2044,Z3458,Z4157⟩,⟨Z1235,Z2258,Z3756,Z1235⟩⟩,⟨⟨(R u1 Z414 1),Z1536,Z2597,Z3934⟩,⟨Z788,Z1886,(R u57 Z2971 57),Z4064⟩,⟨Z1048,(R (R Z2112 u73 73) u97 97),Z3542,Z1048⟩,⟨(R u18 Z1306 18),(R (R Z2323 u111 111) u125 125),Z3799,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R (R Z1393 u95 95) u123 123),Z2361,Z3847⟩,⟨(R u67 Z546 67),(R u34 (R Z1729 u2 2) 34),(R Z2695 u120 120),Z3983⟩,⟨(R u18 (R u1 Z840 1) 18),Z1971,(R u128 (R u127 Z3293 127) 128),Z4115⟩,⟨Z1129,Z2188,Z3619,Z1129⟩⟩,⟨⟨Z249,(R Z1443 u96 96),Z2448,Z3884⟩,⟨Z625,(R u67 Z1782 67),(R (R Z2752 u119 119) u125 125),Z4026⟩,⟨(R u67 Z951 67),(R u56 Z2014 56),Z3341,Z4135⟩,⟨(R u32 Z1190 32),Z2230,Z3718,(R u32 Z1190 32)⟩⟩,⟨⟨(R u79 (R u67 Z344 67) 79),(R (R Z1499 u95 95) u125 125),(R (R (R Z2538 u81 81) u97 97) u121 121),(R Z3916 u60 60)⟩,⟨Z713,(R u98 Z1838 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z4048 u60 60)⟩,⟨(R u82 Z1011 82),(R Z2060 u120 120),Z3493,(R u82 Z1011 82)⟩,⟨Z1247,Z2267,Z3761,Z1247⟩⟩,⟨⟨(R u1 Z423 1),(R u63 (R u32 Z1562 32) 63),(R (R Z2619 u55 55) u59 59),Z3941⟩,⟨Z792,(R (R Z1903 u69 69) u97 97),(R u128 Z3114 128),Z4085⟩,⟨Z1064,(R u34 Z2119 34),Z3574,Z1064⟩,⟨(R u82 Z1325 82),(R (R Z2328 u111 111) u125 125),Z3805,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R u32 Z1400 32),Z2365,Z3866⟩,⟨(R u79 (R u67 Z556 67) 79),(R u98 Z1739 98),Z2706,Z4002⟩,⟨(R u82 Z909 82),(R Z1982 u55 55),Z3318,Z4119⟩,⟨(R Z1153 u55 55),(R Z2196 u59 59),Z3635,(R Z1153 u55 55)⟩⟩,⟨⟨Z300,Z1455,(R Z2459 u64 64),Z3896⟩,⟨Z638,(R u67 Z1792 67),Z2762,(R Z4032 u60 60)⟩,⟨(R u67 Z962 67),Z2020,Z3397,Z4142⟩,⟨(R u32 Z1199 32),(R Z2249 u60 60),Z3725,(R u32 Z1199 32)⟩⟩,⟨⟨Z377,(R u32 Z1503 32),(R u34 (R u18 Z2557 18) 34),Z3923⟩,⟨(R u79 Z755 79),Z1866,(R u57 Z2920 57),Z4054⟩,⟨Z1027,(R u57 Z2067 57),Z3517,Z1027⟩,⟨Z1262,Z2281,Z3765,Z1262⟩⟩,⟨⟨Z471,(R u32 Z1620 32),(R (R Z2641 u119 119) u123 123),Z3947⟩,⟨(R u32 Z796 32),(R u34 Z1922 34),Z3177,Z4093⟩,⟨Z1076,(R u34 Z2134 34),Z3587,Z1076⟩,⟨Z1355,Z2332,Z3823,Z1355⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z1423,(R u63 Z2385 63),Z3875⟩,⟨Z569,Z1746,(R (R Z2724 u55 55) u61 61),Z4015⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1988,Z3325,Z4125⟩,⟨(R Z1176 u95 95),Z2211,Z3670,(R Z1176 u95 95)⟩⟩,⟨⟨(R (R Z322 u3 3) u15 15),(R Z1471 u61 61),(R u128 Z2477 128),Z3904⟩,⟨(R u79 Z648 79),(R u34 Z1811 34),Z2787,Z4038⟩,⟨(R u18 Z983 18),(R u56 Z2031 56),Z3439,(R Z4150 u60 60)⟩,⟨Z1214,Z2254,Z3737,Z1214⟩⟩,⟨⟨Z397,(R u32 Z1515 32),(R u98 (R u82 Z2583 82) 98),Z3929⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1875,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4058⟩,⟨Z1039,(R u57 Z2080 57),Z3536,Z1039⟩,⟨(R u18 Z1290 18),(R Z2302 u61 61),Z3786,(R u18 Z1290 18)⟩⟩,⟨⟨Z512,(R (R u32 Z1630 32) u64 64),(R (R Z2646 u119 119) u123 123),Z3952⟩,⟨(R u79 Z807 79),(R u98 Z1942 98),(R (R Z3198 u61 61) u64 64),Z4104⟩,⟨(R u18 Z1094 18),(R u98 Z2152 98),Z3594,(R u18 Z1094 18)⟩,⟨(R Z1367 u59 59),Z2342,Z3831,(R Z1367 u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
