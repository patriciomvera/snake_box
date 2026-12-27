import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2575820 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 13825065027) (lf 155655) (lf 155655)) (lf 26941189365777) (lf 1728595) (lf 3424537)) (node (node (lf 97317584773261) (lf 133056611369066) (lf 97317584773261) (lf 97317584773261)) (lf 1466535) (lf 139103053766861) (lf 3211609)) (node (lf 1288047087694594062) (lf 1581121) (lf 1630362445917470794) (lf 128652524994576)) (node (lf 3288670247) (lf 120410416439435) (lf 68727597867093) (lf 12885426211))) (node (node (node (lf 110512261177481) (lf 16643981379) (lf 110512261177481) (lf 110512261177481)) (lf 97318524526737) (lf 5973385237) (lf 3326245)) (node (lf 46730922074131) (lf 1531963) (lf 1843297) (lf 3359079)) (node (lf 18143888220177) (lf 581699) (lf 110016382146554406048989228) (lf 15033171992)) (node (lf 1400875) (lf 14832771277) (lf 991335) (lf 16241279011))) (node (node (node (lf 13624500363) (lf 15369715802) (lf 13624500363) (lf 13624500363)) (lf 8855301943827497320616) (lf 1558296054712647754) (lf 3326259)) (node (lf 32437673615379) (lf 35738222026797) (lf 827491) (lf 3482023)) (node (lf 319523) (lf 1876173) (lf 1974479) (lf 113260167282716)) (node (lf 8633913990596238000266) (lf 936862535504150670) (lf 2072701) (lf 128654538260526))) (node (node (node (lf 25840603750407) (lf 1876070) (lf 25840603750407) (lf 25840603750407)) (lf 4094074931) (lf 68725987057755) (lf 3178821)) (node (lf 33537050976269) (lf 103916399665309) (lf 66528037642343) (lf 3383707)) (node (lf 1482915) (lf 13490512009) (lf 7852679219) (lf 1597470)) (node (lf 15906349229) (lf 114912858284177) (lf 3219847) (lf 133053390143546)))) (node (node (node (node (lf 9518817198302440800262) (lf 15033172035) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 35737416622097) (lf 12470512450370236071954) (lf 3522845)) (node (node (lf 7674638247921714299016) (lf 136355548954736) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 66524816023605) (lf 123709890928797) (lf 3490139)) (node (lf 157232243359758) (lf 1441187618913452064) (lf 15906726115) (lf 138548129792016)) (node (lf 7046897705) (lf 8634004080183119200394) (lf 136905641320661) (lf 13825761358))) (node (node (node (lf 2885804043) (lf 119860592590926) (lf 2885804043) (lf 2885804043)) (lf 132503030849705) (lf 16443416787) (lf 3326247)) (node (lf 48932092846101) (lf 1414163272302936090) (lf 1585320401054597152) (lf 3359083)) (node (lf 35736342700049) (lf 1630403) (lf 132507057873101) (lf 15704342552)) (node (lf 90068884478223274941366282) (lf 15906480269) (lf 8121131113) (lf 16912449571))) (node (node (node (lf 86321394720907) (lf 133055537627226) (lf 86321394720907) (lf 86321394720907)) (lf 1466419) (lf 121510733439179) (lf 3522875)) (node (lf 50031738740763) (lf 68723570860085) (lf 1876195) (lf 3342709)) (node (lf 1368227) (lf 56630151028807) (lf 1695919) (lf 10469818396)) (node (lf 3020251149) (lf 44535523123217) (lf 1711436585662906428) (lf 138550143057966))) (node (node (node (lf 113809185431691) (lf 16241279077) (lf 113809185431691) (lf 113809185431691)) (lf 7852204085) (lf 68725718605853) (lf 3342661)) (node (lf 85837127663781805736230924) (lf 139100906021021) (lf 66528037642281) (lf 10939924496)) (node (lf 1482925) (lf 1044949476249747592) (lf 7718199347) (lf 827422)) (node (lf 26941189349391) (lf 132506252353741) (lf 3326211) (lf 13087801408)))) (node (node (node (node (lf 2617319431) (lf 835651) (lf 2617319431) (lf 2617319431)) (lf 62126769446957) (lf 16309248211) (lf 3473695)) (node (node (lf 3422724115) (lf 138555109113976) (lf 3422724115) (lf 3422724115)) (lf 12953526453) (lf 139103053717661) (lf 3375457)) (node (lf 35736342749213) (lf 106115557105825) (lf 1062978719843958954) (lf 1335320)) (node (lf 15637749927) (lf 6241755211) (lf 139104933028053) (lf 15033720928))) (node (node (node (lf 10403029131) (lf 13825261646) (lf 10403029131) (lf 10403029131)) (lf 106114751766673) (lf 1728711) (lf 3408175)) (node (lf 10330573028833030774792) (lf 103916399583387) (lf 123709823778976) (lf 3539307)) (node (lf 106113677893777) (lf 11953940565911115726914) (lf 139104396091597) (lf 16912449560)) (node (lf 102815948431499) (lf 1504246261309063182) (lf 8121032761) (lf 11677491246))) (node (node (node (lf 112710479093899) (lf 15369764960) (lf 112710479093899) (lf 112710479093899)) (lf 11289920812058490978322) (lf 990912328639266970) (lf 3350935)) (node (lf 120407060603019) (lf 68723839311917) (lf 7047274595) (lf 3187075)) (node (lf 368675) (lf 113263121064130) (lf 1657386792527921200) (lf 136349911810076)) (node (lf 7315365933) (lf 62128917192781) (lf 139104664395965) (lf 113262180548666))) (node (node (node (lf 113259362508938) (lf 16912449637) (lf 113259362508938) (lf 113259362508938)) (lf 16443154611) (lf 68725987057693) (lf 3359055)) (node (lf 103914654638221) (lf 139101174472877) (lf 132506789159081) (lf 9664225296)) (node (lf 1368103) (lf 58829979639883) (lf 133605898215603) (lf 16107044894)) (node (lf 1360112928808026126) (lf 123709085524113) (lf 3514795) (lf 12885729344)))) (node (node (node (node (lf 13745036271623) (lf 16107044931) (lf 13745036271623) (lf 13745036271623)) (lf 62125695639569) (lf 7852433491) (lf 3195173)) (node (lf 10109185075051814354963) (lf 16711622825) (lf 9298167940976811344028) (lf 3514795)) (node (lf 53328528793625) (lf 106115490054304) (lf 62129722712109) (lf 548888)) (node (lf 12416524425) (lf 7315628109) (lf 9150688575524852891828) (lf 15704342563))) (node (node (node (lf 11476787339) (lf 136353267253326) (lf 11476787339) (lf 11476787339)) (lf 132504104607913) (lf 66526963769369) (lf 3211569)) (node (lf 32437673631771) (lf 103366643761306) (lf 106994141352965631956762658) (lf 3285391)) (node (lf 105563922071696) (lf 1679561) (lf 9298240007368016167084) (lf 102265050841116)) (node (lf 129205167055019) (lf 14027448519) (lf 16712106216) (lf 123156980039726))) (node (node (node (lf 43432789811215) (lf 133055940280416) (lf 43432789811215) (lf 43432789811215)) (lf 16308986035) (lf 120410617757850) (lf 3473729)) (node (lf 119857237680266) (lf 106115557187765) (lf 6913024039) (lf 3416479)) (node (lf 434221) (lf 7047159881) (lf 132507057856721) (lf 11677319198)) (node (lf 12685025453) (lf 62128917192721) (lf 139104060407996) (lf 15369453626))) (node (node (node (lf 44533509398541) (lf 16241279078) (lf 44533509398541) (lf 44533509398541)) (lf 16443154581) (lf 139103322218715) (lf 3539279)) (node (lf 8117414157133615939724) (lf 7084401006900703232156) (lf 1117020815994978472) (lf 123154966773776)) (node (lf 10847144904496058220550) (lf 120410416455883) (lf 1099011914909499570) (lf 11677319203)) (node (lf 11745452199) (lf 8855378520966094717072) (lf 3293453) (lf 131954281152576))))) (node (node (node (node (node (lf 286727) (lf 13826023502) (lf 286727) (lf 286727)) (lf 35737416622121) (lf 63228026200147) (lf 3522841)) (node (node (lf 114910844690577) (lf 136355146301546) (lf 114910844690577) (lf 114910844690577)) (lf 12349489318) (lf 121510733389981) (lf 3359067)) (node (lf 157232310509594) (lf 35738222010417) (lf 1630362445917470762) (lf 131951059927056)) (node (lf 3825541159) (lf 129206509461643) (lf 68727597867061) (lf 12886237248))) (node (node (node (lf 13423149193) (lf 16644595832) (lf 13423149193) (lf 13423149193)) (lf 132503030849709) (lf 6241820693) (lf 3162407)) (node (lf 29139004497941) (lf 33539064422427) (lf 1585320401323098192) (lf 3178857)) (node (lf 35736342732825) (lf 614467) (lf 110016824868412175078228012) (lf 827416)) (node (lf 58827026571307) (lf 15906513101) (lf 942183) (lf 16241680498))) (node (node (node (lf 7453250302387237781643) (lf 14630568026) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8855234388183685070992) (lf 1558296054712647706) (lf 3359035)) (node (lf 50029859659795) (lf 35738222026781) (lf 860261) (lf 3506545)) (node (lf 352291) (lf 1876181) (lf 1974447) (lf 119857237147676)) (node (lf 1417261) (lf 1712209) (lf 68727329235005) (lf 131953073193006))) (node (node (node (lf 43432789794823) (lf 15705350250) (lf 43432789794823) (lf 43432789794823)) (lf 7852171315) (lf 53332555816989) (lf 3195205)) (node (lf 85835946946058649289785356) (lf 139100906021045) (lf 62129454243913) (lf 9663873040)) (node (lf 1417385) (lf 15638077641) (lf 64329148424243) (lf 13825064990)) (node (lf 15906218125) (lf 132506252353743) (lf 3227907) (lf 136351925076026)))) (node (node (node (node (lf 1335435) (lf 15033983072) (lf 1335435) (lf 1335435)) (lf 62126769446959) (lf 14698586323) (lf 3359007)) (node (node (lf 7674638256168252850316) (lf 138554572243056) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737953443865) (lf 139103322218701) (lf 3539291)) (node (lf 1318945) (lf 1441187618913386528) (lf 15906726059) (lf 10469212184)) (node (lf 11879653543) (lf 8634058123378647646346) (lf 136905641320629) (lf 14630469667))) (node (node (node (lf 5033287691) (lf 123159127523406) (lf 5033287691) (lf 5033287691)) (lf 106114751783057) (lf 16443482325) (lf 3162411)) (node (lf 48932092846089) (lf 1414162721943142426) (lf 123709890896033) (lf 3391851)) (node (lf 53328528744465) (lf 1663171) (lf 139104127639757) (lf 16107044888)) (node (lf 90068884532266470469812234) (lf 8707854109071898132620) (lf 8121131097) (lf 16912769148))) (node (node (node (lf 95117487743115) (lf 136354072559706) (lf 95117487743115) (lf 95117487743115)) (lf 32439150206995) (lf 121510733439131) (lf 3244349)) (node (lf 50031738707987) (lf 68723570860077) (lf 1908965) (lf 3252619)) (node (lf 1400995) (lf 56630151012359) (lf 131957100495022) (lf 128653330300956)) (node (lf 7315234859) (lf 62128917192783) (lf 1711436585126035516) (lf 105565599039546))) (node (node (node (lf 113811198713999) (lf 16242221170) (lf 113811198713999) (lf 113811198713999)) (lf 4094074901) (lf 68725987057749) (lf 3162439)) (node (lf 103914654638235) (lf 106115557138589) (lf 108807751456828358694338600) (lf 95667175669776)) (node (lf 1876141) (lf 1663051) (lf 134706483716307) (lf 1875998)) (node (lf 1360113478899417126) (lf 123709085556881) (lf 3350935) (lf 113262583201856)))) (node (node (node (node (lf 2617368583) (lf 1597542) (lf 2617368583) (lf 2617368583)) (lf 62125695672337) (lf 1089990970819895490) (lf 3490079)) (node (lf 3422773267) (lf 16711622837) (lf 139103053652125) (lf 3408225)) (node (lf 53328528793629) (lf 106115288670369) (lf 1941613) (lf 11677319192)) (node (lf 12416589993) (lf 6241787981) (lf 139104933028021) (lf 1335397))) (node (node (node (lf 11476770955) (lf 128656685744206) (lf 11476770955) (lf 11476770955)) (lf 132504104607917) (lf 1720518) (lf 3457327)) (node (lf 1269787) (lf 102816351084699) (lf 15101198496) (lf 3244397)) (node (lf 123705863938193) (lf 1646787) (lf 139104396091565) (lf 10469228572)) (node (lf 129205167038635) (lf 1504246261309030414) (lf 8120901689) (lf 13087653934))) (node (node (node (lf 95118293082253) (lf 15033221216) (lf 95118293082253) (lf 95118293082253)) (lf 12550840499) (lf 120960977617050) (lf 3375425)) (node (lf 120409073885339) (lf 68723839311901) (lf 7047274567) (lf 3219847)) (node (lf 434211) (lf 1646665) (lf 1657386792527724592) (lf 138548935098396)) (node (lf 11879686315) (lf 53331750395921) (lf 139104597410012) (lf 119859250413626))) (node (node (node (lf 113261375783055) (lf 16913309820) (lf 113261375783055) (lf 113261375783055)) (lf 12685090997) (lf 105181121517887267174711324) (lf 3408207)) (node (lf 121506840682637) (lf 139101174472861) (lf 136904835670185) (lf 13087408144)) (node (lf 56628003282983) (lf 50033081278475) (lf 134156727894226) (lf 16241279006)) (node (lf 97318524510375) (lf 132505178546321) (lf 3547567) (lf 15369502784)))) (node (node (node (node (lf 40133852274697) (lf 16107724912) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446929) (lf 5704933397) (lf 3227941)) (node (lf 1220629) (lf 136902151184565) (lf 9298167940976811278492) (lf 3539297)) (node (lf 35736342749201) (lf 106115489988768) (lf 68727060930637) (lf 1597464)) (node (lf 15637881001) (lf 14027432139) (lf 9298262528114529304756) (lf 15704809578))) (node (node (node (lf 13624270987) (lf 138552290541646) (lf 13624270987) (lf 13624270987)) (lf 132503030800529) (lf 12691900403601361141784) (lf 3162419)) (node (lf 50029859676187) (lf 102816283967642) (lf 1053967672365564066) (lf 3375473)) (node (lf 123156108116112) (lf 1745097) (lf 8855504637150434525356) (lf 105563585773596)) (node (lf 129205167022219) (lf 14027448463) (lf 136905574121656) (lf 11677769774))) (node (node (node (lf 43433863553039) (lf 136354475212896) (lf 43433863553039) (lf 43433863553039)) (lf 1089973376486105250) (lf 1810525) (lf 3506497)) (node (lf 119859250954395) (lf 106115557187757) (lf 6912794663) (lf 3473789)) (node (lf 10773348927599370633250) (lf 5973286921) (lf 1085497268139327664) (lf 12482723870)) (node (lf 11879686285) (lf 123709085573325) (lf 1139544861982818492) (lf 12483084346))) (node (node (node (lf 82209907429036952849072140) (lf 16643981414) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12416606375) (lf 123709890977949) (lf 3162451)) (node (lf 8117414155484147122316) (lf 9298023808194401697964) (lf 1925227) (lf 9664503824)) (node (lf 11745435815) (lf 113813212455051) (lf 133605831098546) (lf 11678277678)) (node (lf 792729753094504590) (lf 8855446076609906966672) (lf 3326221) (lf 133053792796736))))) (node (node (node (node (node (lf 548871) (lf 14630469699) (lf 548871) (lf 548871)) (lf 26941189333009) (lf 50033483997203) (lf 3375389)) (node (node (lf 6493974569610265067656) (lf 138554169589866) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1515577) (lf 139103053766813) (lf 3391835)) (node (lf 1288047087694594062) (lf 35738221944865) (lf 1630362445917274154) (lf 133050571571216)) (node (lf 7046766631) (lf 129207314768011) (lf 112434528969722038816768052) (lf 1335363))) (node (node (node (lf 1138699) (lf 16912449603) (lf 1138699) (lf 1138699)) (lf 106114751783081) (lf 7852433429) (lf 3211559)) (node (lf 46731190542357) (lf 1414163272303001642) (lf 1585320401323098144) (lf 3211625)) (node (lf 53328528777241) (lf 680003) (lf 110016824881924623227781164) (lf 1875992)) (node (lf 58827831877675) (lf 15906611405) (lf 205616728391782) (lf 16643981347))) (node (node (node (lf 1155085) (lf 128657491050586) (lf 1155085) (lf 1155085)) (lf 8855301943827497320592) (lf 1558296054712582170) (lf 3391803)) (node (lf 32437673615371) (lf 68723839311931) (lf 893029) (lf 3539313)) (node (lf 417827) (lf 1026937276964864194) (lf 1925327) (lf 123155772080156)) (node (lf 3288703019) (lf 53331750412365) (lf 1711436585663037532) (lf 133052584837166))) (node (node (node (lf 43433863667727) (lf 16107044965) (lf 43433863667727) (lf 43433863667727)) (lf 4094107701) (lf 68725718605909) (lf 3227973)) (node (lf 85837127663781805736280084) (lf 103916399599773) (lf 62129454243881) (lf 85771570872336)) (node (lf 1482921) (lf 14027399305) (lf 7718330451) (lf 14630469662)) (node (lf 8707709976289488486540) (lf 123709085573265) (lf 3260675) (lf 138550948364346)))) (node (node (node (node (lf 1597579) (lf 1597541) (lf 1597579) (lf 1597579)) (lf 62125695688721) (lf 16309199059) (lf 3408159)) (node (node (lf 7674638256168252850312) (lf 136355683172466) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 66524816023593) (lf 123709890863261) (lf 3244381)) (node (lf 18144022470681) (lf 1441187618644951072) (lf 15772442827) (lf 245784)) (node (lf 12416524455) (lf 1679437) (lf 139104664576213) (lf 14631067738))) (node (node (node (lf 5033517067) (lf 13825253454) (lf 5033517067) (lf 5033517067)) (lf 132504104607919) (lf 14832803989) (lf 3244331)) (node (lf 10330573015638421438472) (lf 103916399648939) (lf 15101296848) (lf 3457387)) (node (lf 53330676293657) (lf 1728707) (lf 139104127639725) (lf 16241279000)) (node (lf 102816082665643) (lf 1695823) (lf 8121131065) (lf 102266258800686))) (node (node (node (lf 112709673787531) (lf 138553095848026) (lf 112709673787531) (lf 112709673787531)) (lf 63225878454323) (lf 121510733373595) (lf 3277117)) (node (lf 50031738707979) (lf 68723570860061) (lf 1941733) (lf 3342711)) (node (lf 1466531) (lf 12027736542807803314182) (lf 1974385) (lf 131951865233436)) (node (lf 4094042157) (lf 53331750412305) (lf 139104664527069) (lf 12482797626))) (node (node (node (lf 113811198697611) (lf 16643981413) (lf 113811198697611) (lf 113811198697611)) (lf 7852236853) (lf 53332555767837) (lf 3162443)) (node (lf 121506840682651) (lf 139101174472885) (lf 136905372803273) (lf 102264245534736)) (node (lf 1876149) (lf 50033081294923) (lf 134706483716275) (lf 835614)) (node (lf 1360113478899417102) (lf 132505178579089) (lf 3416479) (lf 119859653066816)))) (node (node (node (node (lf 4764852231) (lf 15704342595) (lf 4764852231) (lf 4764852231)) (lf 35737416572945) (lf 1744981) (lf 3522847)) (node (lf 5570256915) (lf 12953526441) (lf 9298167940976811344076) (lf 3473761)) (node (lf 18144022437905) (lf 869298094524989600) (lf 68727060930667) (lf 12482723864)) (node (lf 11879653513) (lf 7315529805) (lf 136905641074869) (lf 835619))) (node (node (node (lf 13624254603) (lf 131955220676686) (lf 13624254603) (lf 13624254603)) (lf 132503030833297) (lf 53332287332377) (lf 3506479)) (node (lf 17044376608787) (lf 103366643826858) (lf 123709823778976) (lf 3309933)) (node (lf 123708011454621) (lf 1679555) (lf 139104127393965) (lf 10940022812)) (node (lf 129204227498123) (lf 1504245711217672206) (lf 66527500640313) (lf 113261375242286))) (node (node (node (lf 1171471) (lf 128657893703776) (lf 1171471) (lf 1171471)) (lf 16308936883) (lf 120960977551514) (lf 3408193)) (node (lf 120409073868939) (lf 95509714816837451367415836) (lf 7047274535) (lf 3375485)) (node (lf 368681) (lf 5973352521) (lf 1657386792259289136) (lf 286750)) (node (lf 12684992683) (lf 62127843418129) (lf 139104597409980) (lf 123157785346106))) (node (node (node (lf 1187857) (lf 15704342630) (lf 1187857) (lf 1187857)) (lf 16443187381) (lf 123709890978005) (lf 3457359)) (node (lf 121508719763613) (lf 139100905971869) (lf 1117024664621449384) (lf 113259361976336)) (node (lf 56628003266567) (lf 99739700883462732043010058) (lf 134156727894194) (lf 16643981342)) (node (lf 11879702699) (lf 132506252353681) (lf 3383707) (lf 12885737536)))) (node (node (node (node (lf 9740205152083120300038) (lf 16241279043) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 91882494582086001678942224) (lf 6241853525) (lf 3260709)) (node (lf 15944596496403) (lf 136902151184553) (lf 9298154428528259072156) (lf 3309923)) (node (lf 53328528793617) (lf 106115221553312) (lf 68727060930605) (lf 13825064984)) (node (lf 15637749897) (lf 14832738507) (lf 9298276040562678857908) (lf 16107044899))) (node (node (node (lf 11476885643) (lf 123159932829786) (lf 11476885643) (lf 11476885643)) (lf 132504104607889) (lf 1794139) (lf 3277107)) (node (lf 50029725442067) (lf 1548349) (lf 1089996469384528034) (lf 3408241)) (node (lf 123158188531868) (lf 1876169) (lf 9298226494919463764140) (lf 10469531676)) (node (lf 8633913991695816810658) (lf 13893198023) (lf 16712106168) (lf 15369355310))) (node (node (node (lf 25840603750411) (lf 138553498501216) (lf 25840603750411) (lf 25840603750411)) (lf 1482805) (lf 53332555817045) (lf 3522881)) (node (lf 119859250946186) (lf 106115557187741) (lf 13208337187768711561254) (lf 3506557)) (node (lf 1384611) (lf 14027399367) (lf 1990771) (lf 12885426206)) (node (lf 15906250925) (lf 114912858316945) (lf 3162371) (lf 128655343566906))) (node (node (node (lf 82209907429036952849072136) (lf 16912449638) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1515699) (lf 139103053766869) (lf 3277139)) (node (lf 8117414157133615890572) (lf 9298010295745849426076) (lf 59930564976683) (lf 15369109520)) (node (lf 95668787273890) (lf 120410282221707) (lf 2007157) (lf 12482723875)) (node (lf 1450033) (lf 8855446076609906933904) (lf 3457297) (lf 136352327729216))))) (node (node (node (node (node (lf 155659) (lf 14631329882) (lf 155659) (lf 155659)) (lf 62125695688745) (lf 63228026183699) (lf 3391773)) (node (node (lf 7674566190327676371080) (lf 133057014022256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737953542169) (lf 139103322218709) (lf 3473755)) (node (lf 157232310509582) (lf 1441187618913452080) (lf 1630361895557480490) (lf 136349106503696)) (node (lf 3825606697) (lf 8043708269824413548682) (lf 139104933028083) (lf 1597603))) (node (node (node (lf 1812062219) (lf 16913031292) (lf 1812062219) (lf 1812062219)) (lf 97318524493969) (lf 14832804051) (lf 3309863)) (node (lf 14228553877) (lf 1414163272303001626) (lf 1585320401323032608) (lf 3342697)) (node (lf 53330676293661) (lf 811075) (lf 139104396091627) (lf 835608)) (node (lf 58827831894059) (lf 14832738445) (lf 2039929) (lf 16644333688))) (node (node (node (lf 9887797121270329483274) (lf 131956025983066) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 8855301943827497287824) (lf 1558295504352788506) (lf 3506491)) (node (lf 50029859659787) (lf 33539064504349) (lf 958565) (lf 3309941)) (node (lf 811043) (lf 1630279) (lf 1925295) (lf 15369207836)) (node (lf 4094009387) (lf 53331750412361) (lf 1711436585663037500) (lf 136351119769646))) (node (node (node (lf 96216999387275) (lf 16108003440) (lf 96216999387275) (lf 96216999387275)) (lf 3825639445) (lf 68725718605901) (lf 3293509)) (node (lf 85837127663781805736280076) (lf 139100906021037) (lf 66528037642313) (lf 9663922192)) (node (lf 1876137) (lf 15638012041) (lf 7718330419) (lf 15033171998)) (node (lf 1433647) (lf 132505178595473) (lf 3293443) (lf 12885450816)))) (node (node (node (node (lf 13020446858) (lf 1876163) (lf 13020446858) (lf 13020446858)) (lf 35737416605713) (lf 133605361361107) (lf 3440927)) (node (node (lf 1812111379) (lf 138554706460786) (lf 1812111379) (lf 1812111379)) (lf 66524816023577) (lf 139103322218653) (lf 3318163)) (node (lf 18144022470673) (lf 106115557171361) (lf 15772442795) (lf 286744)) (node (lf 11342766217) (lf 5436448843) (lf 139104664576181) (lf 15033172003))) (node (node (node (lf 9597722763) (lf 15369617486) (lf 9597722763) (lf 9597722763)) (lf 132503030849681) (lf 16443416725) (lf 3359023)) (node (lf 10330573028833030774804) (lf 103916399648923) (lf 15101296800) (lf 3506539)) (node (lf 53330676293649) (lf 1859779) (lf 130307900154029) (lf 16643981336)) (node (lf 96218878664843) (lf 1504246261309063238) (lf 8121032793) (lf 105564793733166))) (node (node (node (lf 95118293049483) (lf 15033213024) (lf 95118293049483) (lf 95118293049483)) (lf 63225878437907) (lf 120960977617098) (lf 3326269)) (node (lf 102814874558603) (lf 68723839311925) (lf 2007269) (lf 3449251)) (node (lf 1859747) (lf 13893181639) (lf 1657386792527921232) (lf 133051376877596)) (node (lf 3288702989) (lf 62127843434513) (lf 139104664527037) (lf 13087752250))) (node (node (node (lf 95667176464522) (lf 16644874360) (lf 95667176464522) (lf 95667176464522)) (lf 12685058227) (lf 68725987057741) (lf 3293515)) (node (lf 121508719730843) (lf 106115557073053) (lf 136905372803241) (lf 105562780467216)) (node (lf 1026919682631073954) (lf 58829979623499) (lf 134706483585203) (lf 15704342558)) (node (lf 1360113478899384334) (lf 132506252353737) (lf 3482023) (lf 123158187999296)))) (node (node (node (node (lf 1122313) (lf 15705071722) (lf 1122313) (lf 1122313)) (lf 62126769446953) (lf 5973385299) (lf 3178789)) (node (lf 5570453523) (lf 16711688377) (lf 8265136760400524181660) (lf 3490145)) (node (lf 35736342749209) (lf 106115490054320) (lf 62129722712141) (lf 12885426200)) (node (lf 15637815465) (lf 5436448781) (lf 9298276040563618513076) (lf 1335398))) (node (node (node (lf 10403045515) (lf 133054732320846) (lf 10403045515) (lf 10403045515)) (lf 106114751733905) (lf 53332287234073) (lf 3522863)) (node (lf 17044376608779) (lf 103366643826842) (lf 1859683) (lf 3342701)) (node (lf 123708011454609) (lf 1745091) (lf 9298240007368016167116) (lf 95667980976156)) (node (lf 102816082649227) (lf 14027448523) (lf 136905641238713) (lf 119858445107246))) (node (node (node (lf 25840603766799) (lf 131956428636256) (lf 25840603766799) (lf 25840603766799)) (lf 133603213615283) (lf 990912328639266970) (lf 3440961)) (node (lf 102265051635850) (lf 95509714830349899516968988) (lf 6913024071) (lf 3391869)) (node (lf 434217) (lf 7047094345) (lf 16175145169) (lf 1335326)) (node (lf 15906218155) (lf 62128917192777) (lf 139104597278908) (lf 12483076154))) (node (node (node (lf 44531361898509) (lf 16107044966) (lf 44531361898509) (lf 44531361898509)) (lf 16443220149) (lf 123709890977997) (lf 3490127)) (node (lf 6936696433977169445004) (lf 139100905906333) (lf 1080992018976014504) (lf 119856431841296)) (node (lf 10846892702916925472774) (lf 99740291179273090748661770) (lf 134156727763122) (lf 16912449566)) (node (lf 11879702695) (lf 8855446076609906966728) (lf 3293449) (lf 128655746220096)))) (node (node (node (node (lf 9740205152083657170950) (lf 16241942642) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 106114751783085) (lf 7852466261) (lf 3309861)) (node (lf 29138736029715) (lf 1116998273120764072) (lf 9298167940976408625308) (lf 3342691)) (node (lf 53330676293663) (lf 1597507) (lf 68726792233005) (lf 14630469656)) (node (lf 8560118009301034123400) (lf 15906480331) (lf 991347) (lf 16107462768))) (node (node (node (lf 13624369291) (lf 14630559834) (lf 13624369291) (lf 13624369291)) (lf 7084346957107568115856) (lf 51133398212635) (lf 3309875)) (node (lf 50031738724379) (lf 35738222026805) (lf 1876069) (lf 3457393)) (node (lf 123158188531856) (lf 1745101) (lf 1974507) (lf 13087506460)) (node (lf 8633859947400709554314) (lf 13893165199) (lf 16712007864) (lf 11677777966))) (node (node (node (lf 43432789794827) (lf 835685) (lf 43432789794827) (lf 43432789794827)) (lf 3825639475) (lf 53332555817037) (lf 3547567)) (node (lf 51131384569883) (lf 139101174472891) (lf 1908841) (lf 3539325)) (node (lf 1417379) (lf 15638012103) (lf 7852679251) (lf 548894)) (node (lf 12684992653) (lf 123709085573321) (lf 3187075) (lf 131953878499386))) (node (node (node (lf 97317584773263) (lf 131957099724906) (lf 97317584773263) (lf 97317584773263)) (lf 1515687) (lf 121510733455517) (lf 3293523)) (node (lf 1288047087694594062) (lf 9298023808193998979228) (lf 58830516477995) (lf 9664512016)) (node (lf 1384489) (lf 129206375243915) (lf 68727329415221) (lf 12483584058)) (node (lf 35737416622125) (lf 8855446076609772716176) (lf 3424531) (lf 138551351017536))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ee2449c4110865 0x1eba44ac6f9041a 0x1bba44bc20d0436 0x225e44b86eb0416) (w 0x1a8244cc3cb075d 0x1b8430546a18dc2 0x216a44ec6531137 0x1c9a44fc85309c2)) (q (w 0x1b8432948a18872 0x229644e830a9147 0x222442b84390e55 0x22a60648102914f) (w 0x212c3ba87e3023e 0x19762f9865c9157 0x228643d88a110a5 0x184c18685f10cb5))) (q (q (w 0x22be06487d4915b 0x12a2458c6e10c5d 0x3243ed48b3823e 0x226c34848b59086) (w 0x190a45cc107116f 0xf6437f46438dc2 0xf6437348bb90ee 0x1a3c30f48bd8ee2)) (q (w 0xcc445fc15b0cce 0x18be451862e9183 0x1aea461c411089d 0xf841a248c58dc2) (w 0x17cc30a48c787ba 0x232636586b28c2b 0x1992465c5230c36 0x148e19885231192)))) (q (q (q (w 0xc32464c8b10d75 0x118c3a648cd8416 0x1b0430848cf908e 0xb0c3a648d18c66) (w 0x2356064810491a7 0x91c0f248d7823e 0xe40368069005e 0x115246cc00b02de)) (q (w 0x69c0f648db806e 0x47c08d86f891bb 0x12a42da855491bf 0x194c34886bb061a) (w 0x23860a6800e8b6b 0x18ea471c5a11085 0x56c12886170da2 0x239613a859c8c77))) (q (q (w 0x239e2c182c90b8d 0x23a610384e90aa1 0x194a475c8d10209 0xc2415288ed8c86) (w 0x1ffa477c11f058a 0x23c63f687ef08f2 0xc2c479c89d020d 0x1ffc16e87e491eb)) (q (w 0xbcc17487ca91ef 0x1b6434948f791ee 0xf8c25948f98dae 0x1784340843a91f7) (w 0x17862fa86d48877 0x196c340c6990d2d 0xc2c47fc4a711fb 0x19d636086749203))))) (q (q (q (q (w 0x12ca481c2390639 0x1a6433b490587de 0xecc483c6350cef 0x22dc253490983de) (w 0x1b5c36c86549217 0x243e068800e921b 0x1a44488c6e10d05 0x24562f886469227)) (q (w 0x183448bc6d90c89 0x245648a86889233 0x1e36403878d001d 0x3a403c9110da9) (w 0x3a48dc7ab104e 0x3a3c1c7e90f06 0x3a3c8c7911016 0xbf23bfc7cf0efe))) (q (q (w 0x247618c831d03b2 0x122c24383df0689 0xd1248fc4af0966 0xc2a490c48b090e) (w 0x17bc319492391fa 0x249632c81ef0c67 0x133426782f90ba9 0xd120b6c16b02da)) (q (w 0x3406b42f987b6 0xcac196844e924f 0x24ae12482a69253 0x24b626684cf0ba5) (w 0x18da305c8c50c15 0x87c18d46378be6 0xd12498c2f1125f 0x1b6436b44818902)))) (q (q (q (w 0x17c62f886128daf 0x5ba309c5870b79 0x198419849338322 0x133426785d4926b) (w 0x21cc3d5816e926f 0x56c2f586208f57 0xcc413388be8bd7 0xc5c0e982b484cf)) (q (w 0x162c499462185b6 0x5242de85bf099e 0x24ce4588690917f 0x56a49cc22d062d) (w 0x161c2ba48cb9196 0x17862f086709277 0x19c249ec9250615 0x2506348893f8dc2))) (q (q (w 0x18424a1c6d90d09 0x251e1d989458cea 0xbc44a4c2330635 0xcc421d86629297) (w 0x25361c0844e8877 0x253e16282c30ea5 0x25463ed82c30e91 0x254e39b82d30f91)) (q (w 0x3a4aac8ad020d 0x3a4abc77b0f66 0x20f23c4c8030f12 0x15ca4acc7450176) (w 0x41a4adc4c9099e 0x257e0f7895d91a2 0x1d220bec14902f9 0x25863ed876d0172)))))) (q (q (q (q (q (w 0x258e16c82530569 0x259626584cf0b75 0x20f24b3c5ef0d7d 0x25a63a2885d08d2) (w 0xffe19d833f07fd 0xaa2370c6e10d51 0x1aa24b5c2cd034e 0x1aa62818551118a)) (q (w 0xc2211fc193047d 0x17224b6c5c9121a 0x9cc17e496f921a 0x25ce266853c92e3) (w 0x185c4bac6d10bb9 0x7c24bbc15b0012 0x18bc1854979834e 0x1774004497b83da))) (q (q (w 0x1b5c35e45dd8bbe 0x25f62be85c68bbf 0x18c24bfc8ed0615 0xaa24c0c6450db2) (w 0xbf418b48ed91da 0x69c3e349838472 0x17cc32449858fc6 0x53c26484bc8be7)) (q (w 0x192632186d4897b 0x1962338c8c50ce1 0xc342f7c6bf0bde 0x231629385d28d7f) (w 0x113c23ec47d0901 0x261e02b86f88903 0x1b0435649898ece 0x26360d385049317)))) (q (q (q (w 0xc5a355c6d90d55 0x1914154498f852a 0x7b22f6c5ed057a 0x10ac2ec46459192) (w 0xcac19684589193 0x1984368867a9323 0x19b6368866c8cf7 0x264e19883750cc2)) (q (w 0x1c0a4cac3e30959 0x82c4cbc7c30412 0x225c4cb499983ce 0x266e28a85ca932f) (w 0x11624cec4df0b71 0x14542a9499f8822 0x268e23b83449343 0xd124d2c2cd0e75))) (q (q (w 0x58c14f437986f2 0x26a60d387ca934f 0x166a4d5c4270689 0x26b62dc85bf04ea) (w 0x9124d1c4751345 0x67a122c24702c6 0x15f42dc424789be 0x137c2df49af89be)) (q (w 0x16f40cd84f69363 0x65c2df49b38b72 0xbe61ef82f8936b 0x1c4638d8711001d) (w 0xc6a4dbc3b90865 0x5a4121831d04e6 0x1b542e549b982ca 0x25d433045f58bea))))) (q (q (q (q (w 0x64330c3310012 0x2c4052809d0036 0x12ea00cc121015e 0x9dc2ce401b8a8e) (w 0x57400749758ba2 0x26ee1f7834482bb 0x26f62dc84cf1359 0x26fe25983a1095d)) (q (w 0xaea4e0c2850505 0x76418c49c384b2 0x8243da49c5863a 0x265e4cb85410dea) (w 0x12ea4e3c4f30b71 0x841a244bb8992 0x248c252402182ce 0x126419f849a9247))) (q (q (w 0x126e1ec84a88933 0x1b0a4e4c41108a5 0x10ac2b949cb8d32 0x103e2078453139b) (w 0xd124e7c4790bad 0x16f24e8c427138e 0x2224e9c5b90336 0x12921d3c3a1074e)) (q (w 0x275e08189d5916e 0x276622c839d08a5 0x15ea4edc2af01ad 0x1b6430649dd84b2) (w 0x278648c810493bf 0xdce1b683730cc1 0xe224f1c1e10ba5 0x2796229844f007e)))) (q (q (q (w 0x16624f3c2d30611 0xfe24f4c2710ade 0xcec25684af0266 0xe9429e49eb867e) (w 0x11042fa86828a7b 0x27b628a85008beb 0x1a124f7c3610045 0x1114454868593be)) (q (w 0xfa44dd49df8192 0xdc405d84449377 0x1ab4360868693e3 0xdc428384410d5b) (w 0x9c413b82b493e7 0x27de45b84a893eb 0x2e408149f9820a 0x1b8c087870a93f7))) (q (q (w 0x27fe230844493fb 0x280622189130949 0x1a5a501c8970619 0x9642ba46979396) (w 0x138c1eb854e9397 0x281e4fb8102940b 0x270a504c3cb0a9d 0x16843df4a0b8376)) (q (w 0x1292507c7c7141b 0x62c0be4a118872 0x28562d087c69427 0x19a41984a178b12) (w 0x28661e184ac8cd3 0x129a50dc90d0b95 0x15642dc4a1d8786 0x287e1e183ae8ab3))))))) (q (q (q (q (q (q (w 0xb3415386490b95 0x92400780d50f5a 0x1ecc48787370166 0x19744f3490f8ef6) (w 0xb3439b4a218d36 0x289616682a69447 0xb34513c2b50f59 0x8e418b4a29857a)) (q (w 0x28b61a884329457 0x16fa517c7b30a8a 0xf2c2a94a318532 0x28d60be82829467) (w 0x28de141816502f9 0xa0a51cc56f1365 0x28ee0b78299117e 0x142451c85750b16))) (q (q (w 0x28e651787bd0ef6 0x110c51ec913094d 0x289a51fc0c9023e 0x28e2513c2bd058a) (w 0x10341a2452f8a5e 0x1ecc3de852f1473 0xae43d6452f945e 0x1efc2978a149483)) (q (w 0x14bc2948a388a5f 0x14a651787b30f7a 0x14be1d283a30959 0x15d251cc2950505) (w 0xcc2521c58b04aa 0x177c2e246658cca 0x10a42dc4a458a9e 0x292604b8442948f)))) (q (q (q (w 0xaaa525c5870ba5 0x64427b4a4d8192 0x294609986ea949f 0x294e2c582550aed) (w 0x12d252ac0c90889 0x29461e183cf14a2 0x1672333c6670661 0x295e2b9857b04e2)) (q (w 0x25061d88941094d 0x1a2233dc67b0661 0x35422c46898d32 0x1a0e45186828d33) (w 0x288425248a38612 0x296624385d29443 0x1f1a52dc6490b91 0x1ef42b58a0d1366))) (q (q (w 0x12b252ec53f145e 0x29861ce8a5f8736 0xd1452e85290a22 0x1ef43d98a2f081a) (w 0x15bc4d98a148a53 0x412531c7bd0f7e 0x6d451d4a6580b2 0x16843e3858b001e)) (q (w 0x1efc3d987bd0ef6 0x14a453185750ef7 0x14a652e853f145e 0x251e02c89470209) (w 0x12f251dc2970b79 0x53c25d44bd865e 0x5360a6825a8977 0x166a12dc4cf0b31))))) (q (q (q (q (w 0xcb42094599899e 0x6f60a581bc8827 0x6fa0e0c14b0381 0xcac1c341bf8296) (w 0xd461948350870f 0x23922cbc4cf0b2d 0x133c2ce459b899e 0xe2e195838a8b3b)) (q (w 0xe2229dc4cd0a75 0x132c27a43898656 0x13de26584f689eb 0x14e229bc4cd0a6d) (w 0x132c27c4539899a 0x6e0a7801a89f3 0x25d2472c4cf13d1 0x50c0d449758856))) (q (q (w 0xd36190834c8353 0xdd21bbc32306ed 0x50c0d543758646 0x13ae26184ea8357) (w 0x9422c2c4c70b09 0x5040bb4251828a 0x1496262852482ef 0x1022290c4c50a41)) (q (w 0x5040bc4409864a 0x12e60a384b882f3 0x18ea4cbc301132d 0x12244f5463b828a) (w 0xdce191837293d3 0x224e8c16713a1 0x17a400445e78bce 0x178e2f180088bd3)))) (q (q (q (w 0x262004c5e50011 0x185c0ad40998bfe 0x17fe30c815a8bcb 0x56a30bc61b02b5) (w 0x187c0ad46198c3a 0xcc6331833082b7 0x181a2d2c6cd0b49 0x1b3c30046078db2)) (q (w 0x26636780988c03 0x180a2fec6c10bf9 0x197c30446038cbe 0x186e368866a8c13) (w 0x18aa30ec6d10c45 0x1b4c2ff461f8da2 0xcc636983308bff 0x185a2f1c6cb0bc5))) (q (q (w 0x1b2c33246178d96 0x2635c80088c47 0x17da30cc6b90c31 0x1a3c2fc45f78d1e) (w 0x18ae347866e8bf3 0x179a32fc68f0cfd 0x1a3c33345e78d1e 0x17ee32885fa8cc7)) (q (w 0x1902314c6510c51 0x194432746418ca2 0x17a632885e88c9f 0x3a0a4c149001d) (w 0x53c007416182c2 0x52e0a5800e829f 0x3a0afc15f001d 0x1e4c00746518f0a)))))) (q (q (q (q (q (w 0x199e3ab800e8ccb 0x3a335c797001d 0x1e7c007466f8f46 0x1a3e39a800e8cff) (w 0x3a35cc7a7001d 0x1ba400746c18f36 0x2e005816e801f 0x12e20b7c78702dd)) (q (w 0x12ea25cc4c1064e 0x132400d46cb865e 0x1b3621488e48037 0x53a367c4cf12e9) (w 0xc7c328414f865e 0x199640686648ca3 0x199a0b7c80f02dd 0x204c33546678ec2))) (q (q (w 0x19be40f866e8cd7 0x1a3a33fc81b0cfd 0x208c35c468f8e7e 0x1b0640b86c08d73) (w 0x2742007c6f3001d 0x250c33946d1865a 0x1b6648b82a68da7 0x2892374c2970f5d)) (q (w 0x9f42de46f3817e 0x1ecc25d8579141e 0x1efc50b85798a52 0x10343d987bd068a) (w 0x1cd63d987bd068a 0x238239fc6490b8d 0xb0c18447578016 0x110c05f87368f0b)))) (q (q (q (w 0x1ba23c3c45b091a 0x1104345865d13ce 0x42c2a087b506e2 0x116c2de8285137e) (w 0xfa4256848d0e6e 0x12b449087c90802 0x1ecc3de89b307d2 0x15e429487c10e6a)) (q (w 0x28b22bcc7b7141e 0x152a374c4ad07b6 0x1eb21f4c3e907b6 0x17cc379879384b2) (w 0x161c3e487b70dbe 0x1ecc25d857b0492 0x1e5e2948579141e 0x1e5c2e482cd0f25))) (q (q (w 0x15f422d848d0e6e 0x15e450785870f92 0x14a43d984bb0af6 0x1cd43d986e90e6a) (w 0x123451185c88dd3 0xf40df479388b6 0x1cdc05d87588f2f 0xadc01e80d88f37)) (q (w 0x1b542e482bd1452 0x1e6e3cd84431222 0xaec15b81d5037d 0xfa61f484ac8f3f) (w 0x1f24200879b0f6d 0x1e6e246873708b6 0x1e4c36a89110f0d 0x10043db879b0f5a))))) (q (q (q (q (w 0x17bc2a947878f92 0x161c3c383e88f27 0x15f42948735141e 0xfa62bc86e90ade) (w 0x104423b8a5f089d 0xfa639a83e908ef 0x2732294c6d90c19 0x10a42bd4579884e)) (q (w 0x251408246d98aea 0x111a39ac3b50dd3 0x78429d47878d0a 0x1e8e52c879b8bae) (w 0x11123d3c2d10bd5 0x11a405f85cb100e 0xbbc18d480d859a 0xb142f7830a901f))) (q (q (w 0x25d623489f091cb 0x1cda4e6c9670aa5 0x12dc2bd49d194a2 0x12e42f4869e93d7) (w 0x1e4e3c9830a942f 0xaa22efc5df0b8d 0x2c4ab49e193c2 0x289620085769447)) (q (w 0x18540834a298492 0x1ba637483b094a3 0xf3c3744a5980b2 0x10044f54a5d80b2) (w 0x145440649eb8492 0x298e16f85d894bf 0x1722533c18b0505 0x101c1b94a698dae)))) (q (q (q (w 0x29ae32e830886e7 0xeba536c8070885 0x14541b885c50bc2 0x29be534860c8bc3) (w 0x17d628a83710be9 0x1ef414d829d1445 0x29ce342844294e3 0x2fc536ca6d0b91)) (q (w 0x158c2214a75859a 0xc2253bc5c90de6 0x29ee0818a79913a 0x29f62a78671075d) (w 0x29fe3e285a30f7d 0x4cc44b4a8187d2 0x148433186b49507 0x114c01f89568a43))) (q (q (w 0x2e453246b5889e 0x29d62348a74950b 0x147628e851b1181 0x90a543c1fd0aa9) (w 0x2a2618e831903b2 0x291a545c5150a9d 0x296c3794a478aae 0x157e23485690abe)) (q (w 0x174a2b4c0b30205 0x1e6e2c885d38f36 0x16f2546c0b308a5 0x2a3e2e482850afa) (w 0x29de23480bf14ed 0x2a4618685ef0aa9 0x110a549c2970b7d 0x176254ac0bb08d2)))))))) (q (q (q (q (q (q (q (w 0x10042194a9784ee 0x149254cc441068e 0x288a54dc5010396 0x19ec2044a238f7a) (w 0x2a761b884408cf7 0x124e24884930689 0x1c4a35bc5eb0d6d 0x4b41844a9f825a)) (q (w 0x2a8e28a85c49543 0x10ca552ca991131 0x10042214aa78826 0x2aae11e831a9553) (w 0x1ebc375873705e6 0x42c096812b024a 0x102432f869c955b 0x110428080950972))) (q (q (w 0x1b5448886e113fe 0x25450b465f8b8a 0x11042808027002a 0x15ca00ac3b1088a) (w 0x15d204ac58d081a 0x1a34239458f8b1e 0x8f418e44738c46 0x104435a468d8262)) (q (w 0x1a9e2f586a68d6b 0x285e4cf80d1093d 0x2abe2e488f90949 0x2ac618488fd0949) (w 0xe1419c833b142d 0x267a50bc411145e 0xe1422a4ab381a2 0xe1422b4ab581aa)))) (q (q (q (w 0xb9c0df4ab781aa 0xb7c15c4ab98576 0x16742cd8a369577 0x2af613b859c946f) (w 0xae255fc90b0205 0x2b0e0dd8ac1819e 0x14741468217060d 0x172c2e485830b02)) (q (w 0xb6c0d982b88b03 0x146e28d854e8b07 0x2b1625683ef1501 0x2b1e19d835d154d) (w 0x1834564c9431529 0x2b3612c82829597 0x40a567c9450761 0x18540814a7394e6))) (q (q (w 0x120c23f834495a3 0x185c31681a895a7 0x2b561af89ac8c2f 0x2b5e1d886710aa5) (w 0x172a56cc297062d 0x11c416684a711f2 0x2b76142830c95b7 0x26b256fc42b1359)) (q (w 0xaa2570c33b09da 0x16642de4ae38172 0x2b9e162830895cb 0x1762574c2c50615) (w 0x26b2575c52d05ce 0x2552576c33b06c6 0x2262577c89700b2 0x153a578c433068e))))) (q (q (q (q (w 0x1a544b385c5135e 0x16f24d7c6930dae 0x9dc2cc4af38526 0x2bde17b85d895eb) (w 0x2a7c3d74af98a5a 0x2a0619d8a8095f7 0x155257ec9150885 0x5942cc48e591ca)) (q (w 0x280c3d74aff89ee 0xbd417b8a229407 0x2a964888aa49603 0x274622d846913a1) (w 0x248a1b9c40306e5 0xd7c2194403858a 0x162c5794a2f945e 0x1ebc14b831c95e7))) (q (q (w 0x129c0fe810b153e 0x250c4b386930aaa 0x274c5114a9f8d0e 0x9644e181b30ef6) (w 0x3243ac4b0395e6 0x2c0c583c7ad160b 0x100454f84430166 0x14fc3e183cb145e)) (q (w 0x29fc26f87c908c2 0x6cc15a4a9f941e 0xb143d68b0384b2 0x1c4c096896d057a) (w 0xa5c14c87af1446 0x16fc2be858b050a 0x283c2308a9f0b72 0x28ba54fc7c914fe)))) (q (q (q (w 0x285c4ab4b098822 0x1ee454f87b70d6a 0xce424b4a1794fe 0xbdc51789b3081a) (w 0x14b452585d50a7e 0x10f43de8af31446 0x2a7e2c389d30b72 0x2a7c3db8b090b71)) (q (w 0x283c53f8a170b0e 0x4b416288a2942f 0x228e3d784410f5a 0x1cda54fc2350ab5) (w 0x116c23185d71602 0x96445187129613 0x15d414282970802 0x283c53f85bd0ae6))) (q (q (w 0x24fc55248a388c2 0xf2c28a854f0d76 0x28d2552c46106e2 0x228c2db8a2d0ade) (w 0x1f0c27784ed0976 0x29fc1d687b3154a 0x137c3e08371141e 0x2c2e34b84a69147)) (q (w 0x197c48884170881 0x171426984a30daa 0x145455285e1135e 0x197e23083710796) (w 0x156c33a84d7143d 0x75c0e9868713e6 0x100451384410342 0xb143d689dd04b2)))))) (q (q (q (q (q (w 0x1c4c3d7812d12da 0x12ec14c82971446 0xa1432f87c30f7e 0x16e42df857d0b16) (w 0x283c53f855d0f66 0x228c23087c106e2 0x144c2ea465f8f92 0x259c184854f057a)) (q (w 0x129c34d86950cba 0xa5c38987af025a 0x49c3d748a3850a 0x2c04511873705e2) (w 0xf2c4514a1f84e6 0x161c2dc84df0b7a 0x29aa451ca0f14fe 0x17543458aad057a))) (q (q (w 0x14c422087130f5e 0x15cc1a28401052e 0x1f0c27684bb012a 0xdc43de87b31146) (w 0x16f414285b90f82 0x283c53f865f0b0e 0x197c2c389d31612 0x285c3dc8a0f14fe)) (q (w 0xe941cf844e8cbf 0x2a9634086ae9147 0x1ecc556c35f1459 0xd12580c433075a) (w 0x9f42bd4b0d8742 0x2c042df84bb161f 0xada580c7b30822 0x2c0453f4b1184b2)))) (q (q (q (w 0x285c32f87b7141e 0x285e1e58a8a8cbf 0x1752538ca7115f5 0x2bbc3754a8b8a66) (w 0x1ebc08581330eb2 0x12b414b84b3093a 0x2a0a577c2851502 0x12b4259849d026a)) (q (w 0xce421e8aee9507 0x197c1f485bd06c6 0x1eda57dca0f14fe 0xd7c57d8b019126) (w 0x2bee53f865f07d2 0x12b425981330939 0x9143bd81e49627 0x15bc09a80f501e6))) (q (q (w 0x10cc58984b3093a 0xd7c2a68339095a 0x13cc57d858b1446 0x2a041f48363087a) (w 0x1f0453f865f141e 0x1f2452285130a2a 0x3ce57d857d09be 0x3cc1e78b130dd5)) (q (w 0xd8c19c8a81087a 0x2c0453f865f07d2 0x29fc32f83e906be 0x1dee16d831681e7) (w 0x23d257dc2591469 0x225c513811700b2 0xfc40da87590dd6 0x10cc577856f12ae))))) (q (q (q (q (w 0x1ebc38987c90672 0xfa414c8a23052e 0x19e41d94a238b16 0xc343ac865d00b2) (w 0x2c4c25986eb0216 0x288c1a3835d1506 0xce454082970f5e 0x283c32f8a7f07d2)) (q (w 0x283c2df85b9050a 0x244437080149447 0x171426986d5127e 0x14541b885e1148a) (w 0x1de43d88a230f82 0x16e42be87c90aba 0x1edc5078a7f01e6 0x1ebc4a9896c802b))) (q (q (w 0x12cc08582970bc3 0x1ad4449847b06ba 0xa142dc857d0f92 0x29fc07983e90b7e) (w 0x5632f8015141e 0x42c09981370bc1 0xf0c1e786eb0966 0x16e42be87c9002a)) (q (w 0x197c07985bf050a 0x4d45014015941e 0x2c443d640f38216 0x3d43d7896d058a) (w 0x197c53f80ed026a 0x104458745e18216 0x24142f0849d14fe 0xa1429f84bb158a)))) (q (q (q (w 0x13b42dc85bf0afa 0x2a043d980150f86 0x197c53f83e90672 0x12b200ac7c9141e) (w 0x197c53f83e906c6 0x12bc1f880f28bc3 0x274451140f3895a 0x116c3e487b70bc2)) (q (w 0x27323bcc65f002a 0xfc409a8659112e 0x145425684af01e6 0x16fc14287790f82) (w 0x116c50789d10bc2 0x197c1f484690e6e 0x543e487b714fe 0x116c56287c30d6a))) (q (q (w 0x5632f8a7f002a 0x29ca079cad10d15 0x1cdc08587590176 0x12b423c87b7091e) (w 0x161c2dc83630966 0x29fc32f83e9002a 0x16e45178401141e 0x545078a7f0b0e)) (q (w 0x16e427683ad0a96 0x197c1f480150b0e 0x12b422d8a0f14fe 0x542c385b906c6) (w 0x283c53f865f07d2 0x17861668a76802b 0x18e232fc1190eb1 0x26ca10ec21d0bfe))))))) (q (q (q (q (q (q (w 0xd1231cc33b0b22 0x1a44ab47378852 0x24d433683768ef3 0x19b6277817c86ef) (w 0x17aa4a9c52d0ba9 0x1e6c1a24215842a 0x274613b82b68f37 0x1152501c6970aa5)) (q (w 0xd3c5534a2395a6 0x4ec18e4a2f8676 0x2a0e19d849694ef 0x2b1610882170bd5) (w 0x1ed2568c25f0c75 0x2802577c0150a8a 0x9643db87ad160a 0x15cc2ba84010822))) (q (q (w 0x17142be87b30976 0x1f0428a86930dae 0x2c1609883189603 0xc62580cb010f91) (w 0x197c3894b13852e 0x1612580cb010cbf 0x1292363c6630d8e 0x1ee45778b010cbe)) (q (w 0x2c1a580c7c314fe 0x10443db844304b2 0x12ec2b985750802 0x161c3d986911222) (w 0x29fc3e38b0115de 0x1de40f18086960f 0x29c450f83670baa 0x16f42dc89d31366)))) (q (q (q (w 0x42c1e183d90dd6 0x1ef458384a50946 0x161c3e180150f6a 0x1ee453f87c71602) (w 0x185445441e3941a 0x107c36344a38dbe 0x17141e8826d84da 0x14544d78a050b96)) (q (w 0x1ec43dd85450f82 0x1b5c34a89670f8e 0x157400a87b50d26 0x78c3df87c90f86) (w 0x282a50fc7b914fe 0x16242b94a7181aa 0x128c2e24b01881a 0x27742be87ad0eb2))) (q (q (w 0x9b42e247ad8ae6 0x10c41e0426d8b96 0x1eb4200844106d6 0x243c4cf47ad8ef2) (w 0x224c20883bd0af6 0x1b5448887ad0f6e 0xf641e886eb04da 0x197c25383c306aa)) (q (w 0x15143e084bb0a2a 0x15743d887bb0f66 0x1ed43e48a1f0f86 0x78c53f87b9002a) (w 0x197e13e857483c7 0x161c2de87b30976 0x2bbc3e38a7f03c6 0x543da8541141a))))) (q (q (q (q (w 0x1bae342810883c7 0x15d23d6c39d1355 0x116c35a47bb8492 0x11843db8a7f0d6b) (w 0x1f063dc81e30f92 0x2852487c587141d 0x78c3e08b0913a6 0x1f023dcc7bf0f72)) (q (w 0x14ea3e0ca7f121e 0x1f043dc490f867e 0x1ad40f147b98f6e 0x15520f1c7b914fe) (w 0xbe425946b58d2e 0x1f0617c84ac8f73 0x289a48ac9150551 0xe447a86d10ade))) (q (q (w 0x1ebc3de805511b2 0x1044ef8a408da3 0x255c36883c106d6 0x1edc1a7843315e6) (w 0x116c259810b0672 0x2a0417c83e9095a 0x225c3ac87b30f7a 0x4cc09a80ed01ea)) (q (w 0x14dc25984ad093a 0xbe453f83e90672 0x1ecc3de81e31502 0x1ed42a285410f86) (w 0x1efc50a87c9002a 0x1d661a784328da3 0x29fc1f487af8822 0x543da81e30da2)))) (q (q (q (w 0x1ede12482828da3 0xbe42568a2f1241 0x1ed43d987bd1502 0x1f0e36881e3002a) (w 0x161c3e4c65f0b79 0x1ecc25d87c30da2 0x285400a87b50a8a 0x11e425644bb8f7e)) (q (w 0xbe436884bb0f87 0x543da81e31502 0x16f200ac7bd0f66 0x109c51641e38b26) (w 0x1b4633b86ae8977 0x126a3d9c1dd0ba9 0x12a23dac3d91406 0x2fc22147bd8d6a))) (q (q (w 0x100e230840292af 0x73c1cb842104cd 0x39e07380e5030e 0xeca0e7c4711441) (w 0xf40a54267927e 0x118447f8ae88843 0x26ae16685ca91ff 0x2682501ca1b15d1)) (q (w 0xa3c5584a0d8bde 0x18bc0f64a0f8872 0x30406285e8942b 0xc2413485c89437) (w 0x80c2f24a1f859e 0x23b45744a2183fe 0x31c2f34a27858a 0x12241a24a418186)))))) (q (q (q (q (q (w 0x2a062568a7f891a 0x2bbe15f82870611 0x2c1e0ff820302b5 0x83e334820f0429) (w 0x18ea10ac2e90bb1 0x244c2204b09812e 0x2c5e118880e962b 0x27ba58cc2eb0631)) (q (w 0x656043808b032a 0x2c6e12b858b0ae9 0x41258ec0bf12d5 0x19244cd4b1f8176) (w 0x16e2590c2cd12d6 0x2bfc4d94adf95be 0x69c32249ad935a 0x23b418546459342))) (q (q (w 0x2bfe14082ba91db 0x116422a84271619 0x2c8e208857a961b 0x10442b982710af5) (w 0x2c9e0e38976964b 0x283610d8a0d15d1 0x2152594c9810551 0x26041524b2b8a8a)) (q (w 0x5d40b989769303 0x25de10686ec82eb 0x137c2be85df0aa1 0x21ba2efc5bf0b7a) (w 0x18dc0f54b2d92ca 0x18be31781ea965f 0x1b2a598c2330ef5 0x174457a4b338a7e)))) (q (q (q (w 0x26064c081f0966b 0x1eda55ccab9056d 0x7ac15287b782e2 0x176259bc6370be6) (w 0x27407245358a6a 0x161c4e5409d817a 0x16c03286e6817b 0x1d8c02b86f49673)) (q (w 0xf3c2aa4b399672 0x2cf616987449677 0x1fbc3ae811d0ddd 0x2d062088572967f) (w 0x1f443b180b90e81 0x1dc405c874c9687 0x11c42524b458fbe 0x12cc076849c968f))) (q (q (w 0xf2c1d84b49895a 0x2d3610587ea9697 0x2d3e3f580650eb9 0x2d46435800b0cdd) (w 0x1d5a5a9c225043e 0x7025aac225043e 0x2c3bf41c183aa 0x1b4c1d84b578fb2)) (q (w 0x297e1b88a5e96b3 0x2d6e22584270825 0x2d763b5800b0ccd 0xdc44d086710761) (w 0x1fcc00587828ce3 0x15d436c859a8fe7 0x2326464825a96bf 0x6360c9818d03f5))))) (q (q (q (q (w 0x20d22cbc8c90b2d 0x1d4a464c3cd07b2 0x15525b0c46108c6 0x6c2ba4b0b9616) (w 0x1d4421c870a96c7 0x212c21c871e96cb 0x2da6288854a96cf 0x2dae2f5869f0971)) (q (w 0xec25b6c371075d 0x27641c44b6f86e2 0x11c4426438988b2 0x12725b0cb610e86) (w 0x17525b8c4af137e 0x18743514b738b0e 0x2dde1d2853a96eb 0x28925bcc22502dd))) (q (q (w 0xcec24e4a258afa 0x2d844b44b7b8672 0x2df65bd84ae92d3 0x1dba5bfc29d0639) (w 0x2ddc2eb4b818a2a 0x116c2574b778baa 0x10e409587b49707 0xfac1f88344970b)) (q (w 0x248423e849687d7 0x2e1e21584930742 0x166419d8a4f0b7d 0x34422a4b898b7a) (w 0x4400f4b8b870a 0x17dc0ad401186b6 0x1ec03e81c90022 0xfec19c83fc8023)))) (q (q (q (w 0x7260348666803f 0x15421adc3cb094d 0xff610583fb89c2 0xc5a2b6c56d0979) (w 0x2a5c4624b8d85be 0x13b42ad45278a4e 0x17545c385d8918b 0x2e1e2d1876c952f)) (q (w 0x35a57ec0bf15f9 0x13e42ad4b8f807e 0x2e462d1877289f3 0x2e325c9c9bb0959) (w 0x2e1c3b94b958472 0x2e661b88764972f 0xd125cdc3710889 0x55c1284b9d87e6))) (q (q (w 0x179c313863f02f2 0xa9415480130126 0x22c432181eb03da 0x55e0d383070ca6) (w 0x190c0f680270551 0x55c32980279162 0x9a0abc1a7060e 0x69c2814027834e)) (q (w 0x2e7e23087648c7f 0x3725d0c45b0bb1 0xa5c3bd40dd807e 0x124c17b85da9747) (w 0x2e9e14b8282974b 0x1c325d4c54109ed 0xa5418e4bab8872 0x5325d7c225175b))))))))) (q (q (q (q (q (q (q (q (w 0x13da5d8c2710ade 0xfe25d9c3630a86 0x15ea5dac33b067e 0xdc44424bb78802) (w 0x2eee13882829773 0xc5a556caad0865 0xa0a5dec21f05e2 0xbac5ae4bbf829a)) (q (w 0x8cc5ae4bc185de 0x16843b64bc38472 0x10cc1af85be978b 0xae40db88e0978f) (w 0x114c4b44bc9856e 0x140bc4bcb88b6 0x1a8c352861d0662 0x16261818509d6))) (q (q (w 0x237c373812f0ecd 0x1a8e23d84ae825f 0x240246fc3cb0951 0x6a480c2c3024e) (w 0xcb40a4401b865e 0x2cd62158b34979b 0x293a29ec4cd0a79 0x1ac3bc4a4f8996)) (q (w 0x4be0978b3e80d7 0x2b823bcc32d0f59 0x24a44f247ad867a 0x295e4ad8a5693cb) (w 0x18e233dc3250cf5 0x131c36346398686 0xdde19183768d8f 0x2e92570c9911619)))) (q (q (q (w 0x131428e4b0d82d6 0x5d60a081748a3b 0x157a3abc16f0ead 0x4b4507455f859a) (w 0x2cfe0eb853a941f 0xe2e01f844d0715 0x2e9636c859d0ae9 0x25b25e7c5f10209)) (q (w 0x15f43f28bd185a6 0x16e422d8479050a 0x16843f184ad0b7e 0x42c1af835d0fb6) (w 0x1f2c09980db0e72 0x7040fd4bd3826e 0x2f560e888c08383 0x11c45ebc6810949))) (q (q (w 0xa44176831697b3 0x20ec1e6870897b7 0x1b941e6874097bb 0x2f86148831697bf) (w 0x2f8e34986d71335 0x2f96005816f0291 0x2f9e3b381370dcd 0x625f4c3cb079e)) (q (w 0x1a9c2754019804a 0x1be41e7882a8d4f 0x2fb6036866697d7 0x87c5f7c00b0cd5) (w 0x2c35c4bf1844a 0xa5c5fac86f17e7 0x2fde0c9821f0522 0x111a5fcc5150f69))))) (q (q (q (q (w 0xdc42834bfb86e2 0x4041b88ace97fb 0x2ffe40385c8959f 0xd9c0114c01952a) (w 0x30161198ba29807 0x5a44b18797056d 0x8e44c74c0785b2 0x302612c8b5e931f)) (q (w 0x1762356c6ad0a0d 0x1b2c5d24c0b8a66 0x2a2a607c259181b 0x2b32608c5330b2e) (w 0xad2609cafb0316 0x53a13dc1fb04f6 0x1d5a264c4c90016 0x87c3bd4c1584a6))) (q (q (w 0x30662148598982f 0x212a60dc5bd155a 0xc5a60ec75108d2 0x7ce16c896303e6) (w 0x1dca326c6190c99 0x89418b4c1f8822 0xfc06c4c21853a 0x10ac4d64c238572)) (q (w 0x2dc05a85e8984b 0x309e5f1835a816f 0x3052614c0d308a9 0x30ae15d82b905ca) (w 0x305225ec4bd0a21 0xad2616c231046e 0x26bc1ad4c2f84b2 0x30ce56286689863)))) (q (q (q (w 0x96a2cbc5970ba9 0x243e5bb8597121e 0x308a451c8a30a75 0x16442de4c35889a) (w 0x30e61b185be986f 0x30ee12c82530b31 0x165a60dcc1b0b7d 0x1b9a61ec90f03ba)) (q (w 0x6445494c3f841a 0xb6c16c8b5d1883 0x310c2d087749887 0x28942e44c438eda) (w 0x310c1414a258886 0xb6c16c8b5d052a 0x31162778a929887 0x310c623c259172d))) (q (q (w 0x31262a2876e9887 0x1322625c3471125 0xada626c2930532 0x27444e54c4f85c6) (w 0xf4020899e93a3 0x2ca659481ec98a3 0x1c42629c925060d 0x175a62ac7250016)) (q (w 0x2c36049e393c6 0x134c59d4c5790c6 0x324308894712ce 0x316602c83cf11aa) (w 0xa5c14a84c91749 0x20bc005878898b7 0x317e2d1866a98bb 0x2124630c5a31085)))))) (q (q (q (q (q (w 0x319605c874298c7 0xa0a633c10511aa 0x8cc0b78c698292 0x133c2c987570016) (w 0xc5c1198a2b0b7a 0x2c3ab8c689457 0x31ae0b785a7165a 0x28ae51582ed05e2)) (q (w 0xa9c0d380b90e95 0x319c3068917054a 0x28ac27785be98db 0x20ac1b8883c9457) (w 0x31c626d83b298df 0x21d2639c5a30fb5 0x31de4408c758b46 0x10ca632c0c918c9))) (q (q (w 0x28aa63cc32d0652 0xdc44ef4a2b852e 0x31f616f82b498f7 0x2d4263fc5430029) (w 0x118c3c64c818b3e 0x320e005868f0f22 0x1cca642c00b0f21 0x1ce2643c0bf0192)) (q (w 0x46437c4c898176 0x234446a4c8b822a 0x21446424c8d83da 0x2fbe4308bee90a3) (w 0xec2642c2ed0631 0x3232483c1ed120e 0xd7c4494c8f80ae 0x324e1ae88929923)))) (q (q (q (w 0x15dc47083811559 0x267c64883450856 0x104422989d91322 0xd6c03288b8992b) (w 0x7ac0148b26992f 0x1afc1fe402983de 0x82c18543fd8416 0x13540c284ea8d7f)) (q (w 0x3266032882a964f 0x326e104805712a9 0x9442c286410d91 0x132c2dc464184c6) (w 0x225c3fc4c9d899e 0x64c1204c9f9332 0x328628a863e8483 0x328e39381170ed9))) (q (q (w 0xcbc196833714ad 0xb6c0d88c2e994b 0xb4c2348c00994f 0x32a612c85769803) (w 0x11124d3c169134d 0xa240ab4cab922a 0x55e2cf85a1057e 0x32b606480570209)) (q (w 0x198a657c1a7191d 0xa3c5504cb188d6 0x1e9e16787a69967 0x1b2228dc3d10a35) (w 0x11ac33446c9958a 0x1b242c24cb588de 0x15f43dd458584d2 0x1eee2378cb08d93))))) (q (q (q (q (w 0x7ac0f6801302f1 0x153c1ac84a89963 0x1eec2e24cb787ae 0x11ac1e589929973) (w 0x268465b846108de 0x1b5c4b386811336 0xc2c32a86590cb6 0x187465849938a2a)) (q (w 0xe64291461d8bca 0x32ee23084a68a47 0x25b436e85b317ad 0x16ac5584bd78b92) (w 0x17722d5cbd70b5a 0xf942594ab1818a 0x32f6085896c97af 0x12cc257848907d5))) (q (q (w 0x330610d8b3a997f 0x29b6200857d14d9 0x289636b89431449 0xaa4661c9190211) (w 0x162c14d85bc998b 0x32ee1ec8cba8537 0x191c663c5f10205 0xb3405c82a71993)) (q (w 0x3242308abe9997 0x129c2898ba0999b 0x196c4b386810aa6 0x106c33d4ccf8cb2) (w 0x334e34289f099a3 0x2aa266ac89b0209 0x118c4ab4aa99286 0x336602281e499af)))) (q (q (q (w 0x175a66dc3d90aa5 0x18545324cdd8b0e 0x2ac60608ab099bf 0x7b2670c4610b91) (w 0x1742f34ce383fa 0x16342eb4ce580c2 0x33a60328cc499cf 0x2892675c8d103d9)) (q (w 0x27ca676c4610192 0x24ac67649f38802 0xdc452a4ced8192 0x9c4c9850499df) (w 0x194c37081a70a2a 0x9e162820b0616 0xa921f6c3ed1739 0x98c2908993834e))) (q (q (w 0xe5420f86c702b2 0x190c36b85cb0b92 0x100c329865506aa 0x1184162830b11fe) (w 0x100e12a8a3482b3 0xaa4152809315a1 0x2e7644d88a895a3 0x33ce1858cf18ca6)) (q (w 0x9d613a82730ba9 0x149267ac2550b1d 0x16c42a845258d6e 0x9bc13982828d6f) (w 0x33e62d4855099ef 0x2c2267dc06511a9 0xdc44c64cfd84be 0x33fe0bd8bbe931b))))))) (q (q (q (q (q (q (w 0x7ba680c4d10aa1 0x69c5944d0389aa 0xa5c1168a349653 0x341e45c84a89a0b) (w 0x30aa560c1b71581 0x75417f4d09819e 0x7c2685c2b70576 0x1832468c10711a2)) (q (w 0x15c4af4d0d944a 0xf4e1e986689a1f 0x222a326c64d05a9 0x15c47a4d1187b2) (w 0x345616987409a27 0x344a68bc4f30b7d 0xf2c3814d198412 0x275a464c8c90dea))) (q (q (w 0x18452049d78176 0x34762158c3a9a37 0x20a268fcb350b79 0x12942548461079a) (w 0x348e145815a9a43 0x52a692c065020d 0x362693c16f0016 0x14c42ec4d298016)) (q (w 0x275a298c493068a 0x16c4bd49d788c6 0xb9c6054d2b8412 0x27364e686109817) (w 0xd6a519c20b1465 0x2822696ca330d2e 0x2d3a34bc35b0d2e 0x1ad41ad4d2f8416)))) (q (q (q (w 0x118437b46b58796 0x2e7c3bb4d318e12 0x34ce22d80fa973f 0x34d63a682d31115) (w 0x34de1ad88fd1199 0x34e63ab8d270575 0x2c7a69dc45b094d 0x2cc66a4d3d8c2a)) (q (w 0x22744f34cd58ca6 0x20a405f87409a7f 0x350e1628cec9a83 0x191c18581e90551) (w 0x259c2a84d458cb6 0x352660a8a349a8f 0x313e0058c15189d 0x115a6a5c0d50f11))) (q (q (w 0xcdc1958335093e 0xaf40f24335865a 0x353e1048cae9a9b 0x220a634c8e118d1) (w 0x168c43d4d51930a 0x35561738b029aa7 0x7c26abc4610b55 0x2dca6acc1430282)) (q (w 0x1cd26adc52d05ee 0x7ba6aec3210646 0x16f23dbc2a70f6e 0x16844294d5f9876) (w 0x110a6b1c85b1ac3 0x21f21b9c44506e6 0x343354d6588c2 0x20cc28a88349acf))))) (q (q (q (q (w 0x35ae005868e9ad3 0x17626b6cbc50ee9 0x2c33f4d6f890a 0x63e0c7817c9ae3) (w 0x35ce44284611089 0x32e06580cd0bcd 0x1fd2066c4f30689 0x35de3fe8d758b42)) (q (w 0x29326bcc1130e75 0x118c4f84a4d834e 0x69c3568a549af7 0x1b4636889ec8d5b) (w 0x349a6bec8070b89 0xbc46084d7f83a6 0x360e05c81049b03 0x35ec0898d3d0d15))) (q (q (w 0x29726c2c0651a7b 0x1c026c3c3710176 0x36263ee876f195a 0x1d0c032811318cd) (w 0x362e3e988290eca 0x363617882ed0991 0x363e231890b163d 0x364637681a70e01)) (q (w 0x364e17882ed17e9 0x41461fcc3f0ee1 0x365631b861503de 0x212a6cbc2770ae9) (w 0x220c4488751163a 0x2e44b54d998fc6 0x1f8c44887510eea 0x367658f8d8a9b37)))) (q (q (q (w 0x367e3e888dd1065 0x36863ef81a710fd 0x368e3f288d50eed 0x36960b281690485) (w 0x369e3e880650eb5 0x1f7a4c0c1a71301 0x11c464b497792ee 0x20d410686f49b53)) (q (w 0x363e1e58d8e9b57 0x1ce26d6c11313f5 0x36be6338d9d9b3a 0x91e00b8171048d) (w 0x83437680b90dc9 0xe140ae4db1968a 0x36244224db38656 0x36d636a899a9b13))) (q (q (w 0x19026dbc233062d 0x17842e480910836 0x1b5c07286f3152a 0x183430389171286) (w 0xb3402b810f163e 0x47c08c87168123 0x47c096870c8837 0x8dc1488bf4952b)) (q (w 0x36e618d83190462 0x1d426ddc00b0f19 0x1c2a6dec84b13ae 0x1cca6dfc1190226) (w 0x4966df870d024a 0xc6418b823d0275 0x219e4338d709b7f 0x35c638e84391071)))))) (q (q (q (q (q (w 0x20da6c7c0651b1d 0x36ea6e0c8310b46 0x10e43f14dbb9082 0x1c1c21c86e29b87) (w 0x12942538d71079a 0x371e2d187f49b8b 0x31f26e4c29303c5 0x372e49b8c151a4e)) (q (w 0x373639884391121 0x36763ad8da71b39 0x1d426e1cdc30e29 0x11c441d4dcf88e2) (w 0x11845ee4dd18e82 0x1d326e9c4a9094a 0x37326eac88b08e2 0x22426ebcdc508c2))) (q (q (w 0x375c6e94dcf9b9e 0xcd649383349ba7 0x375e11b813116fd 0x185436b8ce11b45) (w 0xc726d1c69b0d26 0x376e11b8dd98262 0x2c7a6eec1971525 0x377e3a9883b00ca)) (q (w 0x229a6f0c01d0159 0x12942538d710796 0x4ac3864de38942 0x464371412b823a) (w 0x240a6f2c12b0dce 0x16c37b4903852a 0x8340f74de79052 0x379e42386f71bce)))) (q (q (q (w 0x20c26f4ccf7177d 0x172a6f5c8390b42 0x2e6a6f6c83b1ad2 0x29a6f7c1050d0a) (w 0x10b607b80f9085a 0x37c623089d51151 0x37ce11882331191 0xc526facb2d0ead)) (q (w 0x203a18ac1310462 0xbac6dd480f8262 0x37c44144df785de 0x23246834df18fa2) (w 0x8345fc4d079672 0x11846988d73108e 0xbcc5824bf98b82 0x37e63ab893a960b))) (q (q (w 0x33744f182ed1b1a 0x35bc09d4dfb8b0e 0xc6418b823103ba 0x36060b48d809adf) (w 0x36fa581c2db1605 0x301c293831901da 0xad415b8d270522 0x24dc5158d81182a)) (q (w 0x228c2ec452785be 0x8dc5d8813b090a 0x58c18c831716ee 0x36065e38a2c9147) (w 0x1674367833f13c9 0xc5c17783351b02 0x104426787570466 0x128451a82551682))))) (q (q (q (q (w 0x2d7a19ac53f0d96 0xcd414b8d8184fa 0x378a6dfc53f0d96 0x2243488023178e) (w 0x2afc08183c31136 0x35c118804b006e 0x2cc22d80ed0276 0x35e2508459089e)) (q (w 0x35c195838502bd 0x10444ad8757138a 0x4646df8a3504aa 0x22dc6f140d783ce) (w 0x113c059845b0206 0x79c2a548b788b2 0x40c0328b429bfb 0xcec5164dff820e))) (q (q (w 0x36fc06b8dfc9c03 0x10ac22740d783ce 0x2d7c2bb850d0b36 0x166a6dfc41104fa) (w 0x10ac4f24e039c02 0x36fa2cdc59b067e 0x1b2c2b94dbf852e 0xa5c2088dbf0b36)) (q (w 0x3d44e440d781ae 0xc7418b82fd01d6 0xa540b181650472 0x2f1c1a888929b7f) (w 0x36ce2088db3116e 0x36fc6fe8e05852a 0x191206bc11901ae 0x381e02b83d9041a)))) (q (q (q (w 0x2a4a1bcc32b06f1 0x1044704cbc71752 0x224c1de844e9c17 0x382a706c4110af2) (w 0x1b2c7068a57052e 0x383e2a28e0b8822 0xc6418b82370275 0x38460b1816505fa)) (q (w 0x113c07680ef1625 0x38441bc8411133e 0x1b2c7068a57178e 0xa54208895b0a8a) (w 0x38364a688e086f3 0x128406b83791c1d 0x36744548d8a81af 0x2a4a6c5c69b0c2a))) (q (q (w 0x28ec5d88bc709ee 0x14fc0f38297146a 0x7840ee83169b3b 0x325a707c1b50a22) (w 0x31743d5886708c2 0x28d44708e0f1b76 0x76c07d4e1383ce 0x277a70ac2ef062e)) (q (w 0x36ec3d58b5708c2 0x25a46c58de29c2f 0x125470b8e151b17 0x384c1bf836b01ba) (w 0x9542b880a711c2 0x14fc25081e7146a 0x3762068d9d194a 0x13c0f2831301f9)))))))) (q (q (q (q (q (q (q (w 0x12846c540fd85de 0x3dc0598abe8ae3 0x79422d83131be6 0x15c4177804f01fa) (w 0x316c2878509029e 0xa44053853f16be 0x3f62d0886081ef 0x103406e827d01ed)) (q (w 0x37608c80d71b3a 0x370c6e68ccd16cd 0x15c409888c91a0e 0x28d412a8757138a) (w 0x9f42bb40f783ce 0x256c07b8e031b17 0x14fc6ce8ca501ba 0x28ea06ec11901ae))) (q (q (w 0xa5c51a80f79762 0x37ce1a884329b3b 0x367414b8e13978e 0x315c1b88e169b3b) (w 0x1f4a70acdbb18ba 0x18343f287391592 0x277a564cdaf18da 0x369c021882906d6)) (q (w 0x36c564805500ca 0xbbc0ef81d512d2 0x38541198317057a 0x28d4124825511c2) (w 0x77e20084a103ce 0x34c44268b671a41 0x3662564cdc51ba6 0x226c48b86911422)))) (q (q (q (w 0x366625089690c1a 0x152c3658d8103bd 0x46406e8d9d194a 0x316a0efc1e701ae) (w 0x295a6c0c2910eae 0x32940ef86cb1c02 0x3760f380dd1b3a 0x77e59c88b91591)) (q (w 0x2b2641d8d711be1 0x366218ac2ef0629 0x8c40328107101e 0x4640ef8ac91c2a) (w 0x38446ed81de901f 0x58c45f8a389b3b 0x3dc7094daf852a 0x38426e9c2951b5e))) (q (q (w 0x36726edc2371bb2 0x3746e982950942 0x19ea06ec0d70232 0x129404b8435086e) (w 0x250c3488a4d0886 0x183444d838f122e 0x46445489df199a 0x34426cec0c908c2)) (q (w 0x12a42528d3117f2 0x1bb4526870097f3 0x17cc08380570dee 0x34465fc869b0c2a) (w 0x34c63f280c91099 0x79c51a80f71c11 0x220c70387069ba7 0x370c6e68439114e))))) (q (q (q (q (w 0x4642508d111be3 0x2d5c25f8d9c9a23 0x1d5c6dd8c570f56 0x370c6d68b64897f) (w 0x36742d08dbc9b3b 0x36666cc810312c2 0x95468884bf062a 0x79c2a08a350492)) (q (w 0x151406b855d0232 0x79c51a44bf81ba 0x3746e984be9a23 0x22ec2d08888897f) (w 0x1c1a6cec4a90936 0x10e45b388a71976 0x2d7a6e9c4a11b9a 0x4646cc4e018d96))) (q (q (w 0xbbc02780fa9b33 0x2c5e0988b169c13 0x12fc14b827d1c01 0x2fe225fc0dd0a8a) (w 0x16843f14bf99ba6 0x12c0444e018fb6 0x3c407580429c27 0x2dfc0ae83bd077e)) (q (w 0x10cc0cb832915b2 0x6f46d780f71526 0x3de0f381630a8a 0x15c37b80c90dd9) (w 0x18541dec1070206 0x3dc2a08bf90d36 0x3742a280d70232 0x12fc14a8ddb1c22)))) (q (q (q (w 0x59460640d78942 0x3de1488c5a81bb 0x1a6c50586150ad1 0x2a4c6528de30292) (w 0xc5c0c882dd12d2 0x151457d8c131c0a 0x3dc566853f0942 0x28d21dfc2591606)) (q (w 0x53a25fc259052e 0x12fc5d284c9194e 0x12fe12c83bf180e 0x28e40c88a93181d) (w 0x9641df8c07097e 0x35e08c81e701ae 0x90c09d82eb17c1 0x1d2a1dfc1691512))) (q (q (w 0x2214419887f1b52 0x11c405c8b20897f 0x246c33f86c10d1e 0xa5c68845698efe) (w 0x275622d89d497f3 0x7b425483cd1b21 0x5341388a3a981b 0x2fe606b8bf904e3)) (q (w 0x2d9c5b285e11119 0x12946e18dcd0872 0x245c4a186d70d22 0x25a4083860d1136) (w 0x77c564868d00ca 0x22320efc1190942 0x1a3645085e18b46 0x12846838ac98872)))))) (q (q (q (q (q (w 0x32045fa4c0f8232 0xe1446d808898b7 0xf0c494815f0096 0x378c254801708b6) (w 0x226c30086910162 0x8c458b8dff0c1e 0x2b2246dc11918b6 0x2c5c2b84c818942)) (q (w 0x303c6408c5b11b6 0x316a2b8c1190a8a 0x168443c48db962e 0x2c5c6de8c0f8b3e) (w 0x14fc2b84d9198b6 0x35c68882850522 0x366c441457197f2 0x37441e588869b53))) (q (q (w 0x36a46f184a90b3e 0x183444d89170d22 0x245c6cd4daf9bfe 0x37fc6d7860d0872) (w 0x34470444bf897e 0x11c45ef892902be 0x316c254809b17ba 0x371422d8c81015e)) (q (w 0x183c44d86010d22 0x4644078b39020e 0xa1406b857117f2 0x1c1a407cd110522) (w 0x41c02b87050b3e 0x203e2a0880e97bb 0x183448b8c0f1b51 0x46462d8b171bfe)))) (q (q (q (w 0x15c45fc880f0a82 0x203e688829101ae 0x1c1a5efc4a11be1 0x12a46ce88bb0b42) (w 0x2f746cdc89b0d22 0x36ba5eec11917be 0x2c5c6e748db91b6 0x229c4378bf3192e)) (q (w 0x128446d84391ae2 0x16842f048db8232 0x2222f0ca0712c2 0x17841e183c113de) (w 0x15a41c080690096 0x316c6c88231162e 0x203c5ee88db1592 0x12842b88d110522))) (q (q (w 0x15c65fc80d70232 0x374425483cb1ba9 0x226c3488de31902 0x4c42a281191bfe) (w 0x12840f3853f077e 0xa0467b831917f2 0x15c413e80d7029a 0x367c6408c0c8bc3)) (q (w 0x184444d86330d22 0x35c08c8b39020e 0x11460688450901f 0x7f411e8541101d) (w 0x5341408cf717c2 0x46425f480f81ae 0x1a445088da8897f 0x116c306889b122e))))) (q (q (q (q (w 0x10c4059844f0206 0x36641c083c10086 0x1fc0988569097e 0x203c1df80810106) (w 0x2f8418c85e1037a 0xa040a68cf702d2 0x79c5fc857104fa 0x1fe06b81190942)) (q (w 0x20641b83cd0e09 0x129425483cb1ba1 0x1f940d388848107 0x373c5c5884a837b) (w 0xefe448845b08c2 0x12fe6078d531119 0x14fc4b9839f08a9 0x1a4425483c30ab6))) (q (q (w 0x46408381df1136 0x3ac6ed81631672 0x8e418b831d01ea 0x64454984a11c22) (w 0x1fc0b28295177e 0x12fa0efc54101ae 0x2efc0ef81671712 0x1fc14a80d702ca)) (q (w 0x644549868c83bf 0x10e414a8165177e 0x35c250807f03be 0x25946028d4880ff) (w 0x79c25f81df852e 0x301a1cfc07f01ae 0x30b43bd456984a6 0x18845f24571982a)))) (q (q (q (w 0x2b922b8c5710506 0x94c54984f70676 0x12fc2f0c297146a 0x1fc06b839f03ce) (w 0x1a3662284be873f 0x221c407c5a310ed 0x18546928dc091b7 0x20e46d80830d36)) (q (w 0x25ce2388be30949 0x27be44788810e9e 0x21f443a89730e91 0x151446d89ef0b46) (w 0x2b6415e82dd0106 0xe7c25f868d1bba 0x20e08c80d700fe 0x1a361cf80d70d19))) (q (q (w 0x2dc2f480c30e85 0x51c19384c10cd2 0x14542a881e90a06 0x40c083851b00c2) (w 0x1b6c30a86e112ce 0x51e2e486df0daa 0x223c0f4c5a310f9 0x9446d8c77028e)) (q (w 0x114c556854502ba 0xabc19b84291796 0x2e9c15e82dd166a 0xc5c26f857d0b32) (w 0x377454985bd1712 0xa540b381650942 0x10dc1cf868d097e 0x35c03f8083086a))))))) (q (q (q (q (q (q (w 0x27542ec407f8232 0x2fd40328533020e 0x20e5158d931072 0x1d5a06bc2f11b6d) (w 0x79c51a80d701fa 0x14cc5d08a0081fb 0x210c00580c905e2 0x133c2d087db0cd6)) (q (w 0x15ec2ba8b230802 0x33d404180fd04fa 0x1d42041c5411666 0x3f63f18d5115c6) (w 0x20c44b081a719d1 0x3f42d087db10ea 0x79c6ff860d122e 0x59e0328980828f))) (q (q (w 0xc5c15e82f3028d 0x28ac04182950472 0x1082041c5410a7e 0x31f415b8147865a) (w 0x20c12c82df13ba 0x28ac25f40839666 0x20e08c807f0106 0xe7e29382951729)) (q (w 0xbcc5b280b91989 0x2fd411c8317057a 0x79c6a88dc301ae 0x1945998cf50a7e) (w 0x35e51585411ae2 0x116c26c89f316cd 0x17644688b230af6 0x364c5fa853304fa)))) (q (q (q (w 0x33d403280d7052a 0x150459988a11ae2 0x79c6a888830942 0x28ac25f853f1456) (w 0x4141b8878681af 0x1940598b670802 0x35c415b8b230af6 0xe7c2a082591666)) (q (w 0x14fc44180d705be 0x79c51580830872 0x20e03f81190942 0x22dc229803f11c1) (w 0x20a44eb874081af 0x20a21cfc8cf0796 0x40c0328da70192 0xbc4641451b820e))) (q (q (w 0x35c51a452785e6 0x36cc6fd84111252 0xe7c06bc92d0a96 0x1a4425284a908b6) (w 0x341c5828dff1136 0xbc46b7439f83ce 0x1b3c4948e0c8d1b 0x161c34687571146)) (q (w 0x10445918b4112b6 0x1ecc5bb468d8a8a 0x228e6cd83bc8f67 0x233e3a489d71085) (w 0x2c144b9cdbd0b42 0x33d434686131146 0x12841cf85450d96 0x2c8c28688b6873f))))) (q (q (q (q (w 0x14242ec48b78822 0x149c2ec45099b1a 0x10c41b483450a56 0x14242bd86d9065a) (w 0x5c22d83c3125a 0x1a4405884a50952 0x146c307889b0c02 0x12840f3854b116e)) (q (w 0x19aa00bc4f50232 0x2c5fa80b18b42 0x13d458b897289eb 0x15d42678b231146) (w 0x9f400b85450d96 0xa141488297052a 0x1fc0418119073e 0xe7e1788952802f))) (q (q (w 0x22244258d8f0ea1 0x16843ed44f59072 0x134c54383168a13 0x19d427a83b305e6) (w 0x116c30880d712ce 0x1941e58c97020e 0x184c453887b1ae2 0x2e8206bc4a103ce)) (q (w 0x364c5fa8c970a5a 0xa5c14a88a71ae2 0x79c2a580d70522 0x62c18b40d78942) (w 0xaf4293c283146a 0x245c52682a90492 0x2d9c06488a90c1a 0x370c6a888830d1a)))) (q (q (q (w 0x33d425081e70c26 0x192a346c5450d96 0x98416b845f0c46 0x29341548cd70886) (w 0x22a430689171286 0x70c5b384010192 0x220c5fa8b230af6 0x370c410886d1aa2)) (q (w 0x1a3414b829504fa 0x35c2a286cb19ea 0x10e42e0830103ce 0x46400b8435086e) (w 0x28d200bc08300fe 0x31045df40d784e2 0x12fc0f380d702ca 0x35c14b84be81af))) (q (q (w 0xcb40a54017802e 0x152c28780d793ba 0x30bc12c82b7007a 0xb5e0f3827185be) (w 0xb5c2a286cb01ad 0x96461782b7007a 0x1fc00b82df0106 0xb5e13e82b481af)) (q (w 0x243c2cb8b8d03ae 0x3b4531464b987a 0x4ec0e981dd1856 0x3b42c1468d982a) (w 0x30b460a813b15d6 0x2c4c5498197146a 0xb7c49b829715b2 0x12840f3854b097e)))))) (q (q (q (q (q (w 0x35c03f80170106 0x28d42b8868c8277 0x2c4c56c8297126e 0x15a42508ddd05be) (w 0x192c16f8ad90a8a 0x79c16f85450ad2 0x4ec00b808301ae 0x2f64323401780fe)) (q (w 0xaf45e089930e66 0x92412a8bc315b2 0x1dbc14b81e7146a 0x368c690407f8a7e) (w 0x2ce43b282bd0afa 0x36fc56c85bb0dce 0x1fc11c84ef1bb6 0xa5c3bb875b0942))) (q (q (w 0x35b400b8b97002e 0x3764399407f802e 0x268456d81fd187e 0xeca041c7710a2a) (w 0x4ee2aa80d789a6 0x1dc43b18c3f1672 0xd141bf8e0e8ae3 0x15b45ae8bc711c2)) (q (w 0x28d42c585891762 0x1db42b88ddb1476 0xa5c3b0876b03ce 0xa5c041876f172e) (w 0xf2c3bb875b0942 0x20e00b87630ee2 0x1a5449f89671ada 0x1dc41e584a90d22)))) (q (q (q (w 0x1fe00b876300fe 0xdfe5898dd71781 0x128418c8ddb1781 0x2c5c5ae456d802e) (w 0x5c2b68291052a 0x42c092812b0dce 0x28b203fc01700fe 0x13bc2768a351762)) (q (w 0x24fc4b380828adb 0x1dc41ad86910d2a 0xa5c54985bd0ada 0x1d8403f84390eea) (w 0x20e00b876303ce 0x307a1bfc13106fd 0x2e7c3b68aad0b46 0x10e43ba8a930106))) (q (q (w 0x20e00b876100fe 0x494095837f0dcd 0x10e43ba80830257 0x382a03fc01700fe) (w 0x32ec2a2876506f2 0x1b0c2d186810ee6 0x30fc37383d90aaa 0x1dc454984df0eee)) (q (w 0x1fc095876d0a82 0x2f1a041c0170942 0x376c51a84f71762 0x2a4c2de85410106) (w 0x1fc25081e7052e 0x2d7203fc0171ada 0x184a041ca3504aa 0x1db45c8812b852e))))) (q (q (q (q (w 0x5c6b6807f002e 0xadc21082b480ff 0xde63b082591886 0x2e5a1bfcc4503bd) (w 0x5e00b807f06f2 0xb7c653814b185d 0xde602b8b2880ff 0x49221cc149174d)) (q (w 0x1b8c6ed8c5505d6 0xc6418e81d90942 0x77412141258216 0x15c658c8c548adb) (w 0x7f430685ed062d 0x69c08e8caf195a 0x2e4048411d8192 0x1f8c38387511096))) (q (q (w 0x245c4b540919122 0x9dc56c45838c1a 0x381c37145ed9b4a 0x1c54398872b0e52) (w 0x1a362d1872c8c97 0x18dc49f8c7103dd 0x2cec451c6c50d76 0x151438e48b7841a)) (q (w 0xf6454984df116e 0x1c9c02b853f0e56 0x2b62487c0170dc6 0x58c0cb892d85fa) (w 0x25945c48bbe92a7 0x31541758b1292e7 0x332c38583150262 0x4946ed8a350492)))) (q (q (q (w 0x1d425087150e62 0x49600b81e7121e 0x1cbc487c5a10e4d 0x2aca4eac0171303) (w 0x4944ea49d7870a 0x27566d6870a824b 0x4c418a8ddb0ae1 0x8dc20182fc862b)) (q (w 0x100e18c831d138a 0xcd20a6c14d1469 0x47438f854103ce 0x192c38a87290dc6) (w 0x1c7c6df8017024a 0x1c5432586e3023a 0xc5400b81250e52 0x160a08ec0170942))) (q (q (w 0xc5638589d50172 0x1c9c18a811d0d19 0x5c38a87310e52 0x5c386411d824a) (w 0xa5c4c0411d823a 0x184c00b811d024b 0x1c9a08ec0171302 0x47418ac72d0b46)) (q (w 0x47600b8125002e 0x184433a8c4b0765 0x13d403283cb020a 0x44c44485451072) (w 0x22a43a141138ea2 0x188445f412593f6 0xa5c12c8acd066b 0x5c39787270d1a)))))))))) (q (q (q (q (q (w 0x5c487411d823a 0x23ac0f64017823a 0x160e3a38d6a8ae3 0xb7c49b8b311a91) (w 0x1c1c66d88888c97 0x1d1e0b189828d1b 0xcae195838118d1 0x21d245fc99b108d)) (q (w 0x168443e48eb8b42 0x212a4c1c891121f 0x8a4eac8430b42 0x22e042808b06ca) (w 0xe2a1b2c2ef1291 0x674601438b873a 0x27be0f38c9e9293 0x2fc24f9c4cb1929))) (q (q (w 0x94c4e84a0190c2 0x28462778d0493a3 0x2bb23d1c4870f45 0x130c3534a87867a) (w 0x1a9e0b48c108987 0x148a290c4c50a41 0x46c68c4523898a 0x2b2608d8c9a9567)) (q (w 0x30fa571c10f1b0d 0x13142924ae59b62 0x288e4c88a228a4b 0xae20a9c15302ad) (w 0x25945c44157986a 0x460a1801095db 0x7ca3d1c58d0f45 0x49c0e741f38522)))) (q (q (q (w 0x2c161e683b0839f 0x349a594c5150e01 0xcac22a4b6583ae 0x2d9e11b8bac8657) (w 0x21525c4c2911909 0x2e3c2274b8b8a2a 0x14546244b8f88a6 0x30fc59d85510ec6)) (q (w 0x15ca5c8c7770dce 0x8343804b95865a 0xe1a5d0c1a71b42 0x1d4a5d6c4bd0a8a) (w 0x12242574bc1817e 0x2f6608a86e49787 0x1d4c02b810f163d 0x2f763bb8709109a))) (q (q (w 0x27ea4fec9fd0e19 0xbac5fa4bdf821a 0x27f40868bd897c7 0x37d4005843897b3) (w 0x169c16c8ddd02de 0x10e60ec829712ca 0x9bc13b8a110b75 0x14541fd45bb852e)) (q (w 0x239c2608b6a9423 0x2dae28a8ca111d2 0x2c82322c3cf0c89 0x2fc4214b21817e) (w 0x28445004bf18e92 0x89410f82eb18ae 0x284618e831903fa 0xc64112821f17c5))))) (q (q (q (w 0xbbc4974be3863a 0x150c06e8a34925f 0x14fc36582591812 0x1db42708b9081bb) (w 0x2e925c8c7710eea 0x2fce12c86cb0ad2 0x2fe643b820d0dfd 0x16844488c1d1449)) (q (w 0x18443198de717f2 0x2e444af80ff0c1a 0x4dc59c8d950d8a 0x5408580171ac6) (w 0x33c15e80b301aa 0x5c418e83171416 0x3dc5668c130292 0x32945f985451606))) (w 0x7bc4bf04b2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,36271648864107700828045351),(4,14794586003383372562438),(5,1026919682631073931),(7,9664806928),(8,24846642993039092099235815724867576661325478240270),(10,1425454),(11,12952805423),(12,381139348316336702776378328410316899295249),(13,1859759),(15,1080987069898670224),(16,7822338328240803946633),(19,20771479611373918284407259527203119136),(20,3367548648892260790728930442054176270729756678),(53,113809185431598),(63,9335146982672065585325),(64,8929151952371149709393),(65,8965946377823333974046),(69,6494010606653822582924),(72,41875712444604633545805676750385307679),(74,139104530219221),(76,15532527832722422530067),(78,703177750965524787600633831443),(88,1130617),(91,123615100178952994481725446),(94,1139547611231699131),(101,122407096840672632358789126),(102,75264229480686291741327529),(107,12322897975829072568334),(110,1135043461848637627),(115,212523165492200682788326650029407069528578917757329434),(121,190767415156762),(123,9298276037811550773422),(126,6369290704535133481699118665924639),(137,41210997089148328420740565748479680538),(142,106110925938735),(146,10552519480646496944159),(149,139104933011649),(151,123158188392481),(157,911224818389405779267588325390),(163,14161371291),(164,13020487818),(165,13020520586),(166,8929061902373264670888),(167,1859722),(169,299613830707999702000601530415),(171,8154375214670621786268),(172,11419319741546961422224856298497859665496098856992),(173,14905419600110310195234),(174,13020504202),(175,13020536970),(176,13020602506),(179,264943046905883796468719206431),(182,1139536612692541596),(183,107214464712872),(186,2089335797133173826439968242941962),(187,1324083581899038726),(188,1324114368224616454),(190,11678318759),(198,833262149740863630),(199,11678310537),(202,7674741838959682371724),(212,10994736874783114616842),(213,10994736881380184383498),(222,9298212957725321977899),(223,1053937981860438154),(224,579413066993516285054074077322),(228,113809185431582),(231,4612122915974116999197),(239,9187564022332975857832),(241,139104932528309),(244,16912449651),(249,869297544567840935),(263,16617053857906804223007045228454756369),(266,1139540462862295197),(270,2271877479334687806636249575604240),(287,7084382987553988771984),(288,8855301948225745174700),(290,1080969475564880016),(291,6789194545575311499273),(296,1378164161628233746),(301,1117027414004367540),(307,1860030631871299598),(310,517249969341432039186687935647780430217282),(312,76473524289222291362373806),(314,139104060121269),(317,56826413437433838415724686),(333,136905506693301),(363,103366643884202),(380,8412728724089973891266),(394,1982488),(405,990912328437792922),(408,14499591248083033849922),(410,75264598257928033736736935),(422,1468229558448218118),(424,13826064583),(429,12987016787981905813536),(434,1085473624679514269),(441,57491443542417847953778846112267059206),(442,12175256455500821782538),(443,262473514573395310948597170186),(444,264937304471297597586477891601),(447,1121528811319943342),(451,981897982156300426),(452,8634062630277010899082),(453,128657693171867),(463,1139544861915488429),(467,8154384215269987958920),(478,86446239720610822038487071),(479,76171477279204534488146013),(489,1010189298781407367250458460177),(500,1094498417932353582),(501,8412728724089973784721),(502,8892357580805304238225),(509,13577348635934797389872),(510,299615645646426766220542205984),(511,1080987070167130256),(513,5111768917316847455607585617707153),(516,1522279351851835410),(519,1094498968963555482),(521,133055538430163),(525,105559626096671),(528,13020520603),(534,6936786507619185672332),(540,1121502422772441265),(541,297135835857880420980431011864),(552,8117553796212875042955),(569,2515266406971510306941989988876316),(571,133605764063437),(574,9335079443522806939842),(576,76472970792326687528386754),(585,9335079443521531822237),(588,1135030266232520860),(589,12987016787981636993041),(593,1715921489766907935),(604,194621209362531),(605,995412629463302338),(606,1090000867967975594),(607,2031858),(609,297137347494716228791800496162),(612,124806650757288),(629,13282196222757367775272),(634,41210936187441391024980355749647745055),(635,131957033337000),(636,74962293209714411527602344),(644,12483239994),(653,86446239810705904330080287),(654,2535581007851665260734022372622370),(656,277331515939597768003812868140),(657,307042076882487431396084695084),(658,307042983687456028022492430370),(659,869298094525005998),(660,1292566082363998234),(663,15906644173),(664,626470506071704371203474423965),(666,1139531665762648237),(667,1135039063399416012),(668,1135039063399415980),(669,1080994218401956012),(670,1135037413930541228),(684,1121530463809020113),(687,4612203982417885093917),(692,1053948428227616942),(694,8855504605810728960144),(696,14508844018487257410519054),(700,133605831188693),(704,4237577169922119083631047376055497164277121058),(705,810742502202245148),(706,19940793260981850140194676532354359330),(711,1139544311555596466),(715,9335169527061367193780),(716,1135041812513849524),(717,623996742240606324399093170361),(718,1135043461982617780),(722,224308426063974),(725,37783396411922745173442592),(730,1020099166546597742856454406176),(733,9187564022333110132913),(745,9335151511563212128460),(750,14351864145614343323654),(751,75262421235841874316984368),(752,623997044361407770916698833064),(753,14647012050793696149510),(754,14315123789751604543522),(755,14942159955973048975366),(756,15089733908562725388294),(757,15089887040847405711394),(758,75264672256576809394880656),(759,3023169),(760,3514655),(761,3547451),(762,309519165923766794971811274812),(763,3318025),(764,3318029),(765,3350797),(766,3481873),(767,14499591230488700059682),(768,3449113),(769,3547417),(771,3416349),(772,3547421),(773,3023135),(777,139104933011640),(778,3547423),(779,2150183021712667094620374800023562),(780,14794739135668052885538),(781,3187015),(782,50180425894263872336332128754988285986),(783,3186987),(784,869297544769192109),(785,14647165200672710262850),(788,3350823),(789,3318091),(791,1445681871819456550),(793,3481903),(795,3547439),(796,139104932987093),(797,34458075442046894512341010),(799,13355929156955920621615),(800,4427745561524495081490),(801,3383611),(802,2535581007247017824929279593553934),(804,3121467),(805,76473450290566368073203880),(806,2515266397298923014271456770277404),(807,3350845),(808,1130563),(814,3547457),(815,134156727894201),(816,2028448957264014187361744988487686),(817,14942313105852063088706),(818,1130597),(819,1130526),(820,15052993570294320398402),(821,1130598),(822,1121528814004191399),(823,16241475698),(824,309519165923762285324668370958),(826,3481935),(827,3514703),(829,34458075586179676921987090),(831,16107257968),(832,3514721),(833,2842945),(834,2842911),(836,3514715),(838,911198831169941729039459557424),(839,10470113308),(843,34156139369260889183739936),(844,986403780672577675),(848,3383655),(849,123709756276893),(851,9335169527061702738093),(852,34156139382775536758947882),(853,3416427),(854,264948790484262715057731133471),(858,34155991763780352463994912),(859,13577348635934797013040),(860,16644128888),(863,11806425149670160719904),(864,15704604778),(867,297140974714950986839901093940),(868,133605830336563),(869,1917155),(870,136355885244595),(871,136355885326525),(872,12359881541468409315402),(873,2842959),(875,3416445),(876,133605831123122),(880,3383659),(884,24181431311140196295327758),(885,190767348006926),(889,11585118278274758623261),(904,1130520),(922,23879015370781403396653070),(923,9039931532844889342146),(927,1418702609883955260),(931,623994624701744423106663227548),(939,1026919683100868776),(940,14094557385),(956,1026942225236975816),(957,869297544769175725),(959,12483379258),(961,12886032448),(962,11806208973589243494429),(963,1292583126337929242),(964,13825556558),(966,14630862938),(968,15033516128),(969,34156139261156903793066016),(971,1053937981860438171),(973,5132066196407620016681475903127746),(975,8633918497494601515146),(977,76473524289237686672859340),(979,123617277192009961460531234),(981,1135006073687965820),(982,1135044011537342665),(983,133605361311945),(985,9335151511563211866289),(986,34156139337730741036646417),(987,6369424386943154460106032605773838),(988,8412728724089839567008),(989,122408351372412926619615298),(990,34155991763778153507848224),(992,8412728728488221728962),(993,139103322202320),(996,136905574211810),(1017,864790096045736000),(1027,3121499),(1030,4612172457219889520669),(1031,16107069552),(1064,1008905284121591904),(1075,1080962878159519856),(1097,16309248198),(1098,8264925050529462878257),(1099,864786795631353905),(1100,12322934001327489499206),(1101,3383583),(1102,2629919),(1103,1117015860474355808),(1104,136354475065433),(1105,111527207249060129654824974),(1106,1292568831210160160),(1107,1117024664016519257),(1108,1288079525166710815),(1109,86447346669393527331102785),(1110,1292568830941724704),(1111,8264979067335235330075),(1112,3383599),(1113,12986944725439260139551),(1114,981886980193509403),(1115,279805884750195533073965260814),(1116,194065950040078),(1117,1080943082252017745),(1118,1080943081916342302),(1119,940906973449409311594649436220),(1120,2028448957264014187371642338213922),(1121,133605428519114),(1122,9187564045973885362352),(1123,8412670175645416308881),(1124,1080977169931051089),(1125,2515288693821595256373964144181282),(1126,11806425149669892284448),(1127,65892213012568781613170719),(1128,1734183115005916078094),(1129,8855139778499468304443),(1130,10551947470165694996494),(1131,86441775180659589822799886),(1132,39881627086777164891029225775240962187),(1133,16242311280),(1134,11142315338119512449038),(1135,12987016787981637378080),(1136,13020586122),(1137,14630723674),(1138,309519165813032273038830600224),(1139,14020088512500382261301),(1140,13577348635934796931113),(1141,15704465514),(1142,19647258443765338347929626),(1143,309514328670813196232205615135),(1144,8154325639884241059904),(1145,176473763995662),(1146,2398346971950310744078),(1147,851266649557827642),(1148,3121505),(1149,132506252337312),(1150,2892097),(1151,309514329630138468605683433504),(1152,29319845686888028321480733),(1153,132504104542368),(1154,132506252288160),(1155,24181431311148993462222862),(1156,24181431293134594952708110),(1157,1292586425543950368),(1158,3121473),(1159,16912449657),(1160,3383643),(1161,2892123),(1162,1562782060006162458),(1163,3416379),(1164,2580767),(1165,16912564348),(1166,76169447916704787734986908),(1167,9335079445721024839840),(1168,9335079445721964413122),(1169,29319845722916825407553568),(1170,1445681871819423758),(1171,107214867234971),(1172,14765744323),(1173,1414228693312036890),(1174,623997042553383650165720973468),(1175,869290946961080477),(1176,1139516820342284448),(1177,2892079),(1178,14315123807345938333762),(1179,16980418748),(1180,1085473625686343855),(1181,1139547611231699122),(1182,19647258394225192422604814),(1183,3383631),(1184,29319845686895725909377038),(1185,3416411),(1186,2744607),(1187,24181431293125797785845777),(1188,1908873),(1189,1139543209829310624),(1190,990912328639307915),(1191,1134992872366907451),(1192,837755299443515453),(1193,623997044029154704558679990428),(1194,2398328957551801262094),(1195,12765561280206010277917),(1196,8265123215508995563547),(1197,16309330130),(1198,166578159345678),(1199,1771099121151472033806),(1200,102265051201563),(1201,106115422920874),(1202,16711983288),(1203,3481969),(1204,1135030266030686301),(1205,94905289007684416478355482),(1206,37783211921949166198521888),(1207,1445724207648047164),(1208,9298010295746184970396),(1209,76171514204273409065943220),(1210,104576695564619044209549341),(1211,8855274904080005603375),(1212,11142315338119445266446),(1213,19647258394225192691040270),(1214,1711502556964683836),(1215,1418669620776534048),(1216,2031640),(1217,16913465468),(1218,9150422825756194070571),(1219,8264789916147932979215),(1220,1008885487811026959),(1221,3481963),(1222,109411771653779054783848495),(1223,132504104698025),(1224,14698438810),(1225,11585037196439035723823),(1226,132506252443855),(1227,783705505234690097),(1228,1080943079768596527),(1229,14020088508102268911676),(1230,16712106089),(1231,133605361270938),(1232,13577366650333239574576),(1233,8412728729038447247554),(1234,7084252354570109820987),(1235,136352328261805),(1236,7084387452663326171179),(1237,14020088505352482938909),(1238,76171514204273411884744904),(1239,106696890622551815101317200),(1240,16711614569),(1241,1121530463741837512),(1242,136901547139241),(1243,14094573775),(1244,8855306449626147848336),(1245,8892357587952331268290),(1246,1135044011537268948),(1247,15101173920),(1248,11946737721),(1249,133603213525146),(1250,106115221528736),(1251,136905573867689),(1252,133605428519066),(1253,134156727894203),(1254,1292595222710714416),(1255,1139544861244612796),(1256,1094498966815809690),(1257,16712106153),(1258,16644784218),(1259,1094503916765421707),(1260,120410617782426),(1261,851278746333962378),(1262,133605831098555),(1263,3394610777814538125343),(1264,18136064199188913963876366),(1265,139104597278893),(1266,8634067138824709456076),(1267,11806479192865420607517),(1268,1080987619922919581),(1269,133597307232307),(1270,13356005721448725102666),(1271,1080969473349263407),(1272,104576031414278396255133725),(1273,133606300934298),(1274,134702725243050),(1275,1292586425275514912),(1276,29319698112917294823981070),(1277,1288061931168718877),(1278,85771570913304),(1279,12765709902292852490266),(1280,869293696008708198),(1281,309517654212968340240143351840),(1282,13577312604388663763017),(1283,3579064711049474465818),(1284,13577312604388730871887),(1285,1094503914617913483),(1286,309519165923712737481087778833),(1287,4464548965583463874585),(1288,61149234367853856853394475541569937521),(1289,11879694503),(1290,1445681871819456526),(1291,111225787599529900205940815),(1292,15101296721),(1293,123615100291544634567647238),(1294,1585381974309830688),(1295,114859759342597481028821024),(1296,117269494144196338226946082),(1297,8412701696994047139994),(1298,1032515441575152628765896966170),(1299,37781330205425513064038426),(1300,134156726722611),(1301,139104932995265),(1302,115462546981058),(1303,133055538389193),(1304,16712007849),(1305,111225344855148633803726895),(1306,101167016558760),(1307,9298276040561604837550),(1308,106114818842790),(1309,16712106177),(1310,1562802403186180128),(1311,240188176272891670370858786847),(1312,122407096840658888262115334),(1313,136905506963637),(1314,37783212016548400826384464),(1315,1121528812662317265),(1316,12765561280203929632787),(1317,1139547611231781084),(1318,94904624852840169098043423),(1319,131957033336999),(1320,238046415151118),(1321,136905506832565),(1322,12765561280205473407007),(1323,9298276039463033012434),(1324,24181431311140196295327761),(1325,1418702609883824188),(1326,34155069322960886986653713),(1327,37783101309053013278023709),(1328,15101173963),(1329,1139540462862344379),(1330,10551893412126692425745),(1331,101167016583337),(1332,1878069771875614780),(1333,1950094376806318112),(1334,74054491540395679445123098),(1335,1292601820317450300),(1336,1094503916765667467),(1337,3394610782210772688922),(1338,4612208486017445355549),(1339,8265010640916843823248),(1340,1292568831210225696),(1341,2398346976348357255194),(1342,34156139369251542462447686),(1343,8412728729037172129949),(1344,8412728721890346549405),(1345,8265136760399987286172),(1346,86441110953739604382162961),(1347,1135044011537080521),(1348,72542670448848202592682128),(1349,1139544862318100653),(1350,120960977616923),(1351,14020646961052125724729),(1352,34155991687204313848217632),(1353,16712007873),(1354,6510092321),(1355,76473265980763713637466300),(1356,1558296054712582215),(1357,7383693401798483610300883088785451),(1358,12765628834750780817487),(1359,8892393620597372199057),(1360,11806353092076122865689),(1361,14020088509751939129436),(1362,2974049),(1363,133055538430150),(1364,1878117049264988186),(1365,1085473625686147217),(1366,128107199185090),(1367,37783211944482009621430304),(1368,117570471193471488694116358),(1369,292766964282286097),(1370,1058466873409495179),(1371,8670960626972128403595),(1372,76473192009122789901680778),(1373,1139516821147566234),(1374,1135043461982617789),(1375,3579082725447983947802),(1376,846779546028187787),(1377,1058449279075721355),(1378,123616834470152191827386402),(1379,133055538405577),(1380,292764765259030545),(1381,10588994098295986184221),(1382,133603213639846),(1383,264946674421302465400494309390),(1384,6368958896100940945220405467365416),(1385,8412710713539151020189),(1386,76171514204266813741146311),(1387,34156139261164601313984526),(1388,136902151209136),(1389,37782916796570231252451357),(1390,1441253589946597408),(1391,9298280542513307353309),(1392,8412701700842472407194),(1393,34156102417216046910119953),(1394,72542412068313880431288347),(1395,11806479192865622130720),(1396,11806479192865622065184),(1397,1139539913106481325),(1398,76171514204273408931692711),(1399,11806208973589042167833),(1400,12323370859288645460042),(1401,16712097973),(1402,1135041812513849533),(1403,1139540462862180509),(1404,1139539913106366621),(1405,1094477526137684136),(1406,11621863147636018077725),(1407,102815747072154),(1408,136905506963669),(1410,12322861933837510909966),(1411,122105197422654854925770786),(1412,34458075581659033186435112),(1413,34155991763780352531103776),(1414,76473561164692741804105885),(1415,133605831098553),(1416,133603280773274),(1417,136902151209120),(1418,1589821252104241226),(1419,106114483200145),(1420,869295895300276381),(1421,1121529913046163637),(1422,94905289007702009469853725),(1423,10551947455322220896270),(1424,309519165923766794970267508765),(1425,133605831172274),(1426,133605831172277),(1427,1621361843598065703),(1428,8633724813569472438288),(1429,123159194714208),(1430,15369437304),(1431,1950085030084952102),(1432,1085473625619234989),(1433,1974499),(1434,134706416558269),(1435,130873008645351149733797930),(1436,113259361722383),(1437,13577312602188029493265),(1438,8264843975289668640829),(1439,1080994218401956011),(1440,134156727894235),(1441,927843788289327131),(1442,1080966175620202523),(1443,12987070831177165439005),(1444,76170628652456088264343707),(1445,12322934001327489499150),(1446,7600923311624432263215),(1447,927847080649941007),(1448,1089970077414260850),(1449,8929093425371431690354),(1450,68915929924028158407221423),(1451,837768498281513018),(1452,1562793056464879630),(1453,133055739748507),(1454,98967590600734),(1455,9298276039463032791218),(1456,1135026963334570077),(1457,1099011912761753775),(1458,1067478468093370536),(1459,106114214789265),(1460,72544257058007320431542442),(1461,34714767716475112885402438281566097306805923577890),(1462,12322906976431257542726),(1463,12322906976431257542670),(1464,9298172442926768193692),(1465,1139547611231781052),(1466,2957607),(1467,9335151511563211866284),(1468,7195099482442733838508),(1469,1135028616763613340),(1470,9298172442926029996188),(1471,1121502421899878560),(1472,1053911039865626654),(1473,15100805213),(1474,36574175493945280184918033),(1475,942110),(1476,139101174407328),(1477,8634085101539662078048),(1478,1139516821147680944),(1479,990912328639135900),(1481,8892357587952868163778),(1482,134156727894211),(1483,1982494),(1484,981843547941068830),(1485,12765628834750780792858),(1486,1860036677842763807),(1487,1135026959375114270),(1488,594281947880267333963476230187),(1489,1121502422638133421),(1490,9298276039463032750258),(1491,136902151127206),(1492,128106997809320),(1493,66526963769374),(1494,73148720008353628869181578),(1495,106114617516192),(1496,134704335896755),(1497,128107131822248),(1498,1080981022584717456),(1499,133605830836307),(1500,9298212923638247186507),(1501,134702523916454),(1502,1139516820946280621),(1503,1089973376754548902),(1504,9297861642867312123931),(1505,123709353623709),(1506,991262),(1507,136903292166328),(1508,873801694353678490),(1509,9298167934925336166493),(1510,14161338506),(1511,1932061834408574990),(1512,37783211921949165929889821),(1513,557133773543498658208816439354),(1514,18112759891526742782501747786997104674),(1515,123708950970513),(1516,85771570913311),(1517,139101174407344),(1518,86447494243329625943932975),(1519,1288061931101593625),(1520,106115490029744),(1521,74960522088078010161012856),(1522,1026919682631073959),(1523,869283245211238416),(1524,7121168354119737008158),(1525,8265069165717538734161),(1526,113811198697502),(1527,98967590600806),(1528,981870487519322139),(1529,76171477315285563209113774),(1530,1116991675178483832),(1531,869296444787777656),(1532,1080943082251624495),(1533,12765628834200420999194),(1534,13355924648408021327914),(1535,1562817797959680060),(1536,37783211917454912755327005),(1538,1121528811319943341),(1540,9298276039463032807609),(1541,1139543211641364653),(1543,1982585),(1545,1094477526137708718),(1546,1026923531391565992),(1547,869297544769167533),(1548,1135041812513841332),(1549,76171514204254717905141940),(1550,9150566931049000927325),(1552,1121502422705234089),(1553,8043694750228364476572),(1554,623997044472097268399485984968),(1555,309519165923789313519502458912),(1556,990912328102273181),(1557,8412557564211637756058),(1558,8412584595155989176465),(1559,133603280773290),(1560,5050629510475226618364532559044640),(1561,18777373889419200718953653516160606242),(1563,139104932765880),(1564,136903225057464),(1565,1135041810500378803),(1566,626472622208523650349258932401),(1567,1080943078694838302),(1569,106115557187614),(1570,136905372475561),(1571,12550823966),(1574,136904432885932),(1575,76472970648190606449524875),(1576,133605361016971),(1577,19647258430254539801411598),(1578,98967590600728),(1580,2292167328366708793777896890294289),(1582,927840490828922958),(1583,1130611),(1584,14630674522),(1585,16242131034),(1586,981870484633411611),(1587,86446239585456102966550542),(1588,13020627082),(1589,1121497474366013608),(1590,38884340828257813667862648739894386702),(1591,8265123242997524987979),(1592,12322888955985366671374),(1593,12483190842),(1594,15704416362),(1595,16242262122),(1596,195),(1597,32342160285471893740584991),(1598,1139516821147631786),(1599,1974318),(1603,85768014356507),(1604,6862891406993494630427),(1605,1008885483583037465),(1606,225322920576877649162462814222),(1607,225322920576877649162462814225),(1608,133606300934345),(1609,133605361328329),(1612,8265069139324829949967),(1614,2040037),(1616,109412398870107956040917039),(1617,6845636641),(1618,138555110088899),(1620,134156727763131),(1621,27808651491857247890653210),(1622,86441553675605619815735313),(1623,264946673646399610962649014289),(1624,91284746525813397331984424),(1625,11806461196059701379097),(1626,123315045737123898500644930),(1627,111234162421339913628229664),(1628,8215316761691995404733564278341698),(1629,106390084321065885076029457),(1630,48663876447975390342250552),(1631,8412728714191080497297),(1632,13577312602188029632529),(1633,173175161962510),(1635,235847391895578),(1636,173175229112346),(1637,4611951758295341195293),(1638,37782510941179011878092831),(1639,794833976715789493584905240608),(1640,34458075581672228735066130),(1641,86744375574962615928217629),(1642,1445740694684819470),(1644,8707709976289488486413),(1646,1139547611231649980),(1647,15975236169797300600849),(1648,14020088509750865256508),(1649,1360184397399408654),(1650,122406174417886809864421391),(1651,1139544311153205436),(1653,1292559484488859662),(1654,8458542304514273450104985848602655),(1655,104576031414278396255363103),(1656,1445705512124678175),(1657,27505460743210812423012383),(1658,139104530219189),(1659,12685058214),(1660,13577348638134156230704),(1661,86441553765684210439553055),(1662,34458075581661781965504552),(1663,8929061902373264679081),(1664,13577312604388663779376),(1665,11142306355109513519118),(1668,8412557564211637756043),(1669,76169411027718040785748122),(1670,710651031360953757292124667930),(1671,1771099121151472033809),(1673,19647258394225192019943441),(1674,7600761188634916823101),(1675,136902688047273),(1677,1002758937318736161087940681743),(1678,1135041811104358579),(1679,1121529362954821816),(1681,1000285777286411091199117246489),(1682,1288072927291637791),(1683,1026919682631098536),(1684,68916815309192502525001883),(1685,23878683284360327426474001),(1686,279807093454708262015361998880),(1687,7600923311622486089743),(1688,9298140900131283918875),(1689,6936682921528617173085),(1690,9298239962829606625341),(1691,279803768724178326555694850080),(1692,8412557569709464420506),(1693,1585388571379499040),(1694,32342344752912628957028366),(1695,10588994084000590200861),(1696,8043708243427744768027),(1697,8458542304514273450104986184146975),(1698,1059696320886729280101571313679),(1699,1914091971288039472),(1701,986401580642426958),(1702,8707655931444491026493),(1703,264946673867810079443064709137),(1704,9150639005139001606187),(1706,1139544312159625389),(1707,37783396411922195417628704),(1708,166029410197518),(1709,9335174031210683146397),(1710,2914887322415409610766),(1711,9298280526017612677299),(1712,15033376864),(1713,16644833376),(1714,1134963187700703323),(1715,1597542),(1716,8855491110951476633678),(1718,2031646),(1721,9298212975316300472413),(1722,12885893184),(1723,16644571200),(1724,7084252339176946802719),(1725,104576031436796394391986205),(1726,1562817797959811164),(1727,1026919682966642856),(1728,76171292780268291177676968),(1729,10551803340134145040398),(1730,32342344752912630030786589),(1732,708172432675303137889025908768),(1733,134156727763129),(1737,9335169500120178032760),(1739,1094498966950027442),(1741,86749578223353285139169312),(1742,871584749912809547596961153041),(1744,8855491099955487432747),(1746,1080963428250927248),(1747,927843781712404495),(1748,777502516148493539412450148399),(1749,8855364976073895190575),(1750,1288082823701585949),(1754,15200680128819680215100),(1756,9150454358652851724408),(1757,981883686357368922),(1760,16242032718),(1763,12885844032),(1764,16980582581),(1765,76471679380617293550944424),(1768,9298086840441269624910),(1769,58491143595847221706868827276099977241),(1771,1121502421430018193),(1774,136902151119017),(1775,5801393130689613225708247631265823),(1776,46528334626506628647488815721619783686),(1777,106394622792125094088638496),(1778,9664471073),(1780,1089975026156241062),(1781,16644685902),(1782,940910601039015841510602686524),(1783,264946977058585738679398121486),(1785,14094549192),(1786,6789212565475876470904),(1787,8043649714780571410522),(1788,626472924476817994559859818664),(1790,131957100494895),(1791,86445796998759650079014943),(1792,16644522042),(1793,76171477324279569196794041),(1801,62870636653077122505597064)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575820,get4 s2575820 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575820 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e9207fc0bb159d 0x96456681f912c6 0x151c36584bf1812 0x96425f40f781ee) (w 0x139427188c09607 0x23060b988c09723 0x1d243dd813510a5 0xb2c166831902b6)) (q (w 0x139c2e385c5057a 0x20443ca85a909d2 0x13a647385a110be 0x210c601c57d1681) (w 0xb344d584690b8e 0x1bfc5c28852980f 0x2e1609881350e4e 0x5459bc1a7166d))) (q (q (w 0xaf41758a01181b 0x301c3a48b850632 0x1f6c27485510d8a 0x13a60fe85150b42) (w 0x1c9c1ea80190cd5 0x2cdc00a822b0dfe 0x217c4088795059a 0x303200cc60303fa)) (q (w 0x2e1418c8a11057a 0x16bc2d880190e92 0x1b6c4b385511342 0x1b2c0fe84e90dbe) (w 0x168443a85150fb6 0x214c23088428033 0x1d242be81351682 0x1454603899b0b8e)))) (q (q (q (w 0x1c9c5ef876c87ab 0x214a274c7490fb6 0x4d445086ff0936 0x185434084e90262) (w 0xaf41ea86df0dba 0x6418e83170216 0x168443e87db10ea 0x6625f80f70d96)) (q (w 0x641eac5a110ed 0x210c1248b228033 0x1b7c2f98b1d1326 0xaaa274c2cd180e) (w 0x2d0442180cb1492 0x20443ca857d0b86 0x32c5c185c48197 0x12e4015869d0bce))) (q (q (w 0x2444370863f0a0a 0x4c30e88e90d76 0x18dc2f988dd03d6 0x217c40887950aba) (w 0xb2c28a88e7034e 0x1ac43628b6a8057 0x1e542ae82cb0056 0xaa421f85048057)) (q (w 0x1b1435d85f30dc2 0x16a45a085511086 0xac4cd85c70afa 0xae0d385150b42) (w 0x12e465886290d3d 0x1b844b3863f11d2 0x1b7c36a86db0c6e 0x5c0d388530056))))) (q (q (q (q (w 0x21d45008515002a 0xc4c2d0887d0fb6 0x157407b86cb03fa 0xae00c8291097e) (w 0x2d1a065c2ef10a1 0x56a25ccc0711f2 0x239c2d484e71972 0x1a4c4b386d70a9e)) (q (w 0x367410982190d2a 0x2e1409886ff1176 0x214c45084b90e92 0x168442f88110f2a) (w 0x152441844b98216 0x1efc30a8a6509cf 0x1bfc60384e90dbe 0x4dc3a4876d12c2))) (q (q (w 0x1f6c08584b9026a 0x166a25cc5150b42 0x14165a084110a92 0x2fc42348b9b09cd) (w 0x1efc48885051086 0x1d2460384e90daa 0x12e418d8bef05de 0x21f43ed88750a2a)) (q (w 0x3dc365802b0b42 0x6414a8291097e 0x300c60e401987aa 0x1d4416689ab0b8e) (w 0x1f1c282884a8057 0x4d442d811d1976 0x2c5c38388910216 0x12e6148829517ea)))) (q (q (q (w 0x1d443978bdf0ee9 0xac36f86150fc6 0x1f8c44488830a2a 0x1344650402b9122) (w 0x7f45fb8551002a 0x1a046e944e98a2a 0x1ed45fa86c3164a 0x7f410f82251342)) (q (w 0x1c1c1ec88910a2a 0x2d0442542259112 0x266c2e384610afa 0x27246e9459b8a2a) (w 0x166c36e86810936 0xc5c15e80f501d6 0x47439787c7044a 0x4d4098885b0e0e))) (q (q (w 0x47644488910216 0x1ac43628d011941 0xaf40fe8015166e 0x47418c831d17c6) (w 0x224444485150fc6 0x110c20c8662823b 0x1184064836f0b8a 0xb2442589ed02b6)) (q (w 0x166c282821909a2 0x1f1c3468a050a9e 0x244437089670dae 0x1a54349801707b2) (w 0x12e442d87750d22 0x21b441087a5026a 0x224444488830a2a 0x2fd458b87070386)))))) (q (q (q (q (q (w 0x1dd2112c291052a 0x1aec27444b980ae 0x237431888b10d56 0x7f45fb80150972) (w 0x2c5c38382250636 0xa4414a8bf505de 0x1f8c441802b023a 0x64448888910f6)) (q (w 0x6607b86cb097e 0x100c4e289b905f9 0x1eda015c5470632 0x183430889170c66) (w 0x19409b810517f2 0x25844188853059a 0x42c2d08bc50e92 0x5400b802b0a12))) (q (q (w 0x3dc25f85470a8a 0x22da015c90f0032 0x144c66c411d879e 0x259c2fe855300f6) (w 0x4141e781a10c22 0x2ce437f8bf90ae2 0x214c09b8bc512c2 0xc3c2d08bef1062)) (q (w 0x255a112c10b0626 0x190c48882a71452 0x13a61e184b28807 0xfac282c40d1459) (w 0x13a42aa8bf90966 0x324c25944e990c2 0x1004701459b96fa 0x1b54488840312ae)))) (q (q (q (w 0x2fc442184690b92 0x170e3a482cd194a 0x13a2314c4111459 0x15f42d484030d76) (w 0x2fc442185c308d2 0x1d24166859b0c52 0x8942848d610b42 0xac2a282950522)) (q (w 0x151c00a8017194a 0xae07b8019097e 0xf52112c2490de5 0x33fa015c90f0056) (w 0x87c18b440382ca 0x4d46b044e985de 0x1b122d4c0170a13 0x2cec2e1c11514a2))) (q (q (w 0x369c27082370dda 0x1c545ab87d10eb6 0x2faa346c1fd0fb6 0x10a34ec851046e) (w 0x684059804506d6 0xa94153807b0762 0x184448b85fd0cea 0xf3c08a81070c1a)) (q (w 0x1bfc039824911c2 0x1940c582370506 0x1c9c4188bef0eda 0xaf400a868d0b42) (w 0xc740fe831905d6 0x542d489c507aa 0x10cc554860c8b53 0x2cc1ae8843020a))))) (q (q (q (q (w 0x10b41a2845b08f6 0x21844df84b3095e 0x16c3b681151786 0x2c5c18d86ff03b6) (w 0x1c9c4188bef05de 0x5465285450b42 0x4d42a382950522 0x151401585a91ac2)) (q (w 0x151c00a8017194a 0xae07b8019097e 0x4dc3ba8a850e0d 0x136c0f745a98216) (w 0x8341e78633128e 0x2ce438386110172 0x42c09b85a90eea 0x89451245a99072))) (q (q (w 0x43467d860d122e 0x307442580bf0eea 0x16a42cd86290e5e 0x22244118751059a) (w 0x20e444887e310f6 0x5400b885b0a8a 0x3dc00c84bf0a8e 0x135445b42258056)) (q (w 0x1c1c1e7811512be 0x1945fa82370e5e 0x27143ba82eb03fa 0x4d443d8319063a) (w 0x212a314c01710b6 0x1dd408a8c590d46 0x2c5c18d870703fa 0xa546c0872f05de)))) (q (q (q (w 0x216c11281350c52 0x151400a8839002e 0x21ec3f184bf0a8e 0x64015886f1112) (w 0x834322401981ee 0x3de2348a248057 0xb34112c0b9054d 0x1d942348b2085df)) (q (w 0x1dc43ad876f0e66 0x19162008a2c8c53 0x358234fc2911631 0x1d1a351c015002e) (w 0x2c7a3a3c165052a 0x1f4c39c86ed00ae 0x25ac48c8cac8f6b 0x1d244b086ff1086))) (q (q (w 0x168443e88750fb6 0x4dc0858bc50f6f 0x2e3c2bc8a568f7f 0x1a8c3df88e78822) (w 0x37400a853f0d96 0x5c28484bf0032 0x12e45e74509802a 0x1dd438380b90c8e)) (q (w 0x4d409b87511b52 0x42c28487e310b6 0x37400a80170a7e 0x1eda284c4bf0032) (w 0x25c23dbcbc517b2 0xfd418e84f903c2 0x1edc11ecaab047a 0x239c00a86a30b36))))))) (q (q (q (q (q (q (w 0x14fc36585091206 0x13e625f801901ba 0x30742cd823d0121 0x13e4448885b0eea) (w 0x5c29f86cb11ce 0x240c25f80dd002a 0x2fba048c0190a12 0x8f65fa80dd8b42)) (q (w 0x240c04883650d3e 0x5e2048c0190a12 0x17fc31d86250002 0x131431f4001828a) (w 0x9840c080010982 0x293415481f1039a 0x18cc000c1a711ba 0x183430889170d56))) (q (q (w 0xa5420141458192 0x642a180908303 0x2774196807e8033 0xf42a286cb037e) (w 0x9646178271056e 0x1fe00c82df097e 0x1a9c6e582910c95 0x15ea048c2df131e)) (q (w 0x30bc36582b7028e 0x1fc048853f04b2 0x258a03fc01905be 0x24616f8c3d03ea) (w 0x165c5b2827d18f9 0x2445c68be1052a 0x1fc2a382df126e 0x28e46e540918032)))) (q (q (q (w 0x1b2c2c781f9035a 0x2442a38259185e 0x6416f807f0a86 0x24623c8b8e80ff) (w 0x15c20a3ca671469 0x1d4438380b90972 0x2420fac0151aa2 0x8340fa40918822)) (q (w 0x9c600a88890e0e 0x1bfc5fc8caf1085 0x380413885a110ea 0x4d409b80911ada) (w 0x1fc00a80171ac6 0xd960858019097e 0x1d4225cc0171ac5 0x4d42d088890b52))) (q (q (w 0x16c407080ae8983 0xf3c59d807b0b5e 0x1c9c41887490dfe 0xa9c260887b10ee) (w 0x245c30089670bfa 0x3194306860f0c22 0x2446b68e010a36 0x12e409a81371672)) (q (w 0xc5c0fe81470492 0xd942a2810b0032 0x38625f807f002a 0x132426687570ae9) (w 0x33621cfc39f0baa 0x14b42fe807b0342 0x2fbc30883cf191e 0x20c437f8bf91086))))) (q (q (q (q (w 0x38042608c6710ee 0x4dc59c80911ada 0xa541898d63026a 0xd942a280e10522) (w 0x12fc03f8015002e 0xde2070c10b0032 0x168443a86ff17f2 0x35b4700827118ca)) (q (w 0x5c6b181370122 0x7ba138c0150216 0x18cc03e8b3b048e 0x18441e789670bfa) (w 0x20c437f8bf917de 0x38042608c6710ee 0x4dc59c80911ada 0xc3c13885451ac6))) (q (q (w 0xbcc17682f10622 0x5c08580e1057a 0x6425f807f002a 0x4945eb8bd881c3) (w 0x319415386470be2 0x9240488d6d1c02 0xaf417981471ac6 0x5400b8319063a)) (q (w 0x247a123c01900fe 0x133c13e857b065a 0xbc406e8d9284e3 0x358c138865e85db) (w 0x5c365854b048e 0x6407084bf002a 0x1be43058a64848f 0x8dc05c8c8b0aaa)))) (q (q (q (w 0x1d14390869d113e 0x215c415876710a2 0x1f7a138c1fd0faa 0x1b9a187c7e30d1a) (w 0x2f644fe87330242 0x315408685828243 0x20e09082370106 0xa9c32385f10249)) (q (w 0xc3c0418d6d18ca 0x51c12482710122 0xc744e282bd05e6 0x3845c480170632) (w 0x5412385450032 0xfaa041c4bf00fe 0x12c457c856d02de 0x2d720b7c48f0bb2))) (q (q (w 0x8c462a8583021a 0x2cec41c42718242 0x168426a88890e0e 0x1444021814e85e7) (w 0x20c437f8a5d06d6 0x18cc0f782f310ee 0x76c0e9861112ce 0x2ce42b68243020a)) (q (w 0x35b463281fd00e6 0x36e411880dc8487 0x36c1388e010486 0x16346b1816f0122) (w 0x5c18d839f099e 0xa5412385451712 0x5425f80e10106 0xa54176801900fe)))))) (q (q (q (q (q (w 0x640708b890106 0x37602c81068107 0x27ec3a481310dfe 0x12a434d86151ada) (w 0x42c2a488310796 0x38603f8e010106 0x1c1a0b7c10b13f5 0x5bc3a8813101ba)) (q (w 0x12a434d86150eea 0x3842d088390796 0x3804041810b0a92 0x2222070cd6300fe) (w 0x386070816f87aa 0x2e244988baf0479 0x6404180e10487 0x2d540cf875681c3))) (q (q (w 0xca45de8c9106c2 0x256c13e828106a2 0x33d42088b231126 0xd6c4898b9a833f) (w 0x2972123c0bf08c6 0x4c438387750192 0x212c1b882470ea2 0x1684441885b1072)) (q (w 0x1524450819f1c02 0x151c365807f097e 0x42c07080190106 0x20c07088a70486) (w 0x2b8c41840e18032 0x1db43a486ff1086 0x2b8c41c419f90ea 0x1dd43a887071096)))) (q (q (q (w 0x15240cf85a11106 0x151c03f84bf0122 0x4dc09a80190106 0x64041824301c2) (w 0x12e400a408382de 0x1db44fd874881c3 0x90e3da875a833f 0x643a80011085)) (q (w 0x81416383990a49 0x3f44c68b9b0402 0x1c1c425883903ea 0x16843d288830ea2) (w 0x250c35586330002 0x31943068611122e 0x2ce47008d6d18ce 0x12fc2ae80910a82))) (q (q (w 0x17040858135026e 0x20c00c853f0a9a 0x6070807f002a 0x240c5c4894b0479) (w 0x150c04180190002 0x51467d40018106 0x2a543ae407f80ca 0x12409e40838836)) (q (w 0x7c2048c08d0112 0x27d2070c1eb1a5e 0x30245d28acd03f2 0x329412c801b16c6) (w 0x1b2c4e88ba4828b 0x35b20fac2591416 0x1a6c0fcc6150206 0x33c5b08201894a))))) (q (q (q (q (w 0x2c40fa80b301aa 0x8f62d088a0840b 0x128425f8083040a 0x1a0446f42058002) (w 0x32cc2a2865b1062 0x1c9c01382c510ea 0x217c43e87f510ee 0x470085a11022)) (q (w 0x40418205002a 0x1b5c4be8b40848f 0x32cc23086551086 0x21d428a82c5141e) (w 0x21f43fa88770e4e 0x151c3658e010b42 0x81425f8001048e 0x31a2102c4a1047a))) (q (q (w 0x91e652814f1812 0x9c615c82e7189d 0x34a40bd818d1599 0xb8c17380d5006e) (w 0x9640db8c2f0576 0xa561f083c0831b 0x116422a843108fa 0x313a176c0690702)) (q (w 0x35d2138c2710362 0xa3c56442f38002 0x168439386ff0eda 0xbb600682ec861f) (w 0x1942da889b020d 0x34ca194c20b0796 0xba4024809b8136 0x1a0446780af094a)))) (q (q (q (w 0x195c32d82ed0c02 0xa3c19488cd1062 0x168443087270eda 0xbcc1028015061e) (w 0x233c3b642f38162 0x2c406780d50b42 0x20c250823d05e6 0xaf44bd42f38002)) (q (w 0xd9615d82b70342 0xc2a1bcc0cf0e65 0xbcc1ea439f8c5e 0x22a444e88cc85e7) (w 0x35b43938843051e 0x20c2258ce010b42 0x21843b682ed0652 0x35d4258830f0b42))) (q (q (w 0xbcc00a82050002 0xca632e88cc861f 0xca2258c4b10029 0x12a43de869b0b62) (w 0x17bc46643298416 0x82c2d785b30aaa 0x12144a889228973 0x47c5e244c188b6)) (q (w 0x418784cd9aea 0x35e43ae430f8162 0x42588d7489f3 0x104460744b185e6) (w 0x82c25884c1089e 0xc3c6ba85a1007e 0x81400a800105e6 0x2c425085a11142)))))))) (q (q (q (q (q (q (q (w 0xdda179c0010106 0xc3e22284430832 0xaea179c2f307a9 0x12c60db83779606) (w 0x2bc25282bd0135 0x194c34880490612 0x226c6cd828f0c02 0x233c08187270c1e)) (q (w 0x26e2d088430192 0x12143938951141d 0x1306208845308b6 0x35b426088a10135) (w 0x35d46078e010b42 0x81425884a10002 0xf2c273409b85e6 0x22840598a06840b))) (q (q (w 0x12842d0876d040a 0x15da04dc09b05e6 0x26c0584205881a 0x5740b0829e8137) (w 0x1cca058cc7918d2 0x49e27c8127023e 0xbce3f5811f0ec5 0x1db2273c48508a5)) (q (w 0x1faa27cc7f5023e 0x14263fb87ed17f6 0xf5404d80010999 0xf560fa84be8137) (w 0x13d41e084631439 0x1a044cf87511096 0xba4218830b0cb6 0x277402a8041057a)))) (q (q (q (w 0xd9415d82b70eea 0x12fc50582590d96 0x22243e3820b07aa 0x151441c43658d72) (w 0x220c34083bf06b6 0x224457480270cb6 0xefe105886d1042 0x190c2a28d510551)) (q (w 0xc2c1e586531072 0xb0c23180bf1202 0xf563f187c70416 0x13d626984d51211) (w 0x2cbc3454525916e 0xdac356844509b2 0x124c1a783e10782 0x12405380fb08b6))) (q (q (w 0x32bc646870700aa 0x220c6a8809519ea 0x21ec411886f0d96 0x1ff444487c70416) (w 0x15143f180c9097e 0xefc1ea87510eea 0x1f1c00087fd0fc6 0x19d409d40959112)) (q (w 0x33ec032861112ce 0x226c455413b8796 0x25415e830b0ca6 0x82c3ba813b1072) (w 0x212c43d87c70fc6 0x222400087fd06ca 0x19448340958136 0x20e46a887750796))))) (q (q (q (q (w 0x267c1b58381070a 0x1f1c10584bf012a 0x43fe83651112 0x25604d86b90136) (w 0x4ee04d86b90962 0x129434d86151155 0xb0415f8b9086cb 0xefe4b3830b0aaa)) (q (w 0x2afa04ac5490129 0xefc30843d58796 0x30ca1dfc89b0ca6 0xefc397843715de) (w 0x20843d2889b0ca6 0x20e41e5887b10da 0x1ff4258ca071156 0x117422f83cb0002))) (q (q (w 0x25441c80c907aa 0x222409d87e30eea 0x1d4204ac09b1096 0x2afc2ce80b9090a) (w 0xf2c5928b41081e 0xe1422d88390d96 0x10444cf84530702 0x222425f8775012a)) (q (w 0x1ae404d813b0fc6 0x197435f40958136 0x110c0c6868b0f8e 0x27744fa8401174a) (w 0xaf412c886f1396 0xf5441c413b985e 0x1b2c2c1c54507ab 0x212c23184bf0276)))) (q (q (q (w 0x33c06a87750ea2 0x26c44480010ffa 0x4ee04a803d0166 0x245c4a18a491499) (w 0x19a42f488ab0c1a 0xf441eb872f086a 0x222443688210f4a 0x1dd442587e30ffa)) (q (w 0x32340308abf0f8e 0x1dd43e38d510416 0x1f8c425888306ca 0x9444480950166) (w 0x26c00087fd0276 0xd942a483d486cb 0x222404a80b30eea 0x160c3ba43658136))) (q (q (w 0x222404a80b306ca 0xafc46043658136 0x35141eb81eb0582 0x18442f883bf0c66) (w 0x82c64688ab0416 0x20843d287c71aa2 0x1f8c059887b10da 0xd943ba845f08ba)) (q (w 0x1ff404a813b1096 0xf5604d88890002 0x1f8a2c1c6d316d9 0x20e41e587750962) (w 0x4ec05983d50a92 0x117444480010ffa 0x212c1b2809508be 0xefc67d43d58136)))))) (q (q (q (q (q (w 0x82c2a288390796 0x1f8c43688210f4a 0x1f1a1dfc7751096 0xf541df84b18a8e) (w 0x212c1b2845d08be 0x43fe813b10f6 0x25fa1b2c09b1112 0xb0c3e380fd0416)) (q (w 0x378a07ec7e30ea2 0xa9c32385490d02 0x2c8c5c7824908b6 0x1b2c07e84bf0822) (w 0x1d4416187751112 0x3f600087fd0fc6 0x3f42588113097d 0x4ec1b280d10eea))) (q (q (w 0x1ae404a80b30136 0x47c3ba40958136 0x404d87fd012a 0x26e21780fa812b) (w 0xba42d088a1119d 0x12fc12c81f5056e 0x2c207ecd6d0942 0x20c207ec0fd0002)) (q (w 0x15746b6807f0a82 0x4ee16285aa8227 0x44c04a436588c2 0x5470085a110ea) (w 0x150c25f80fd0227 0x238c04a853f012a 0x7d60fa824681fb 0x91e07e89c9097d)))) (q (q (q (w 0x16843fa813b10f9 0x12fc0fa813b9c02 0x91e000824708b6 0x270c29f8c511571) (w 0x13043fa43bf84b2 0x91c04a83bf0b42 0x150c00080fd097e 0x841b440fd812a)) (q (w 0x8fc609402189e2 0xd1427880210ab6 0x281c6b640218756 0x10c401083c3047a) (w 0x63417385cf1a52 0x30bc4fa86cf174a 0xfc018803d019e 0x1b6419684cf0162))) (q (q (w 0x412c89dd1396 0x3f405980950942 0x238a010c6cb097e 0x8601084bf0226) (w 0x168409d8d651085 0x2542a180208227 0x116c11e82008043 0x2c8c470803f089e)) (q (w 0x2cc2508c790822 0x3f425f86cb0042 0x3f629f80948043 0x8600084cd0042) (w 0x12141c286cb14ad 0x7d209dc45308b2 0x9245db4201877e 0x20e46c28750847b))))) (q (q (q (q (w 0x220c15b854105d2 0x1ae40fa8a0b04b2 0x80c1308b08847f 0xaa45268447039a) (w 0x220c6a8837111ba 0x1943f180c910da 0x245c6a141cd8f8e 0x18cc29f81cc848f)) (q (w 0x183430889171286 0x1f8c2a0883919f6 0x47c04a884b047e 0x1f1c00087fd0eea) (w 0x73625f855d0042 0x1d4426d80b90e69 0x103c032813b11a2 0xe043658d511072))) (q (q (w 0x10444cf836b070a 0x8043f1887b0f8e 0x47c04a84bf039a 0x1ae400087fd0eea) (w 0x4ee04a85430042 0x293a0e6c1b70575 0x4d45498ba716f6 0x8fe2798a308403)) (q (w 0x26ca102c58d0409 0xa3c1fe42618b12 0xefe1be844e86d3 0x384a1eaca8707f1) (w 0x9fc2df43f9846a 0xdf406a845487fb 0x12c62f982a8885f 0x1306466820b1249)))) (q (q (q (w 0x15421dfc3bf13c9 0xbbc3e844cd8416 0xbe2278c7630e82 0xf6e1f183db0f46) (w 0x10444ad87af0689 0x112622483c08b1b 0x26ca2c7c34f1241 0x16c015459b984a)) (q (w 0x167608584b28057 0x16a638181290e55 0x25b22d7c2d31335 0x16fc2dc82850afa) (w 0x112622484328b63 0x1f743ef85af0fc9 0x10ac4d945b38e72 0xd7421945b5993a))) (q (q (w 0x17fe0dd814a8bab 0x189638a81230e71 0x21322c1c5831735 0x18be442883b1736) (w 0x211231fcbc11099 0x18bc221864b917e 0x1862317c6d71286 0x714263867d030e)) (q (w 0x10642048ae9143e 0x20ca204c3090b92 0x69c44d884519f6 0x10661858a270ca6) (w 0x1dbc3998a5f0ee1 0x102230cc7650ec6 0x3242214409812e 0x22a4346c6850cfb))))))) (q (q (q (q (q (q (w 0x1645ac8b9a8d3b 0x218c37e80c906e2 0xfd4420882f0ed6 0x1c3234fc3c31376) (w 0x2a645b646a38252 0x1ab61b8893f1222 0x37943908c8b0ecd 0xbce179882a8da7)) (q (w 0x1bf642a811f0fed 0x160a3d1c11f0fd9 0x45c39045838192 0x1ab63568db48f4b) (w 0xb1452a88071335 0x20f442a8c6f0ece 0x1ab23dac7ef10ae 0x1e8c3b246ad8796))) (q (q (w 0x1ede1e58ccc8f47 0x32aa08cc1190e61 0x1d723dfc371190e 0x43639d8717021a) (w 0x32aa3e3c1170e15 0x2fe1b880bf059a 0x192e3f682c50c95 0x218e4238cef0ee1)) (q (w 0x1ce42d9880712e9 0x220a403c7e50fba 0xfd437b489f91d6 0xb1469548a18966) (w 0x21143f686f7034e 0x32742d0886e914f 0x19144ab48ab90c2 0x544b586470d12)))) (q (q (q (w 0x1d046a088330a86 0x1efa322c83b1052 0x92468647bf834e 0x1940888c6d19f6) (w 0x321c3df876f0e96 0x2dec3228c7f058a 0x1efc63f48bf88b6 0x1fdc39d82cd1183)) (q (w 0x116c5bd8645117e 0x25ac48c8c66917f 0x31fc467cc6500ca 0x21143f687430222) (w 0x2dec32288bf0eca 0x25ac39948bf88b6 0x18542f98d8919f6 0x28b420084430d16))) (q (q (w 0x14145b8810b026e 0x2dec32282a1190e 0x22fc2a1801508b6 0x42c08788a0917f) (w 0x1d944228743119e 0x19142a18015117e 0x2302087c45b16f6 0x228622d8885129e)) (q (w 0xaf40fe81370635 0x1efc03288dd17ba 0x22843ff8543002a 0x2e6c34586370c2a) (w 0x221442687770c7e 0x2dec22d8645021e 0x265c513410f8a7e 0x20cc3f580c9034e))))) (q (q (q (q (w 0x5441d88290ec6 0x34ac06486e68c8b 0x69c1b882c51956 0x23543428a548f7f) (w 0x1a161b887bf0eba 0x32416282090831 0x1a143b787f70e02 0x323220cc8a71672)) (q (w 0x1ffc0de87090412 0x191420c884d0eee 0x42c09a81331672 0x1a7c2a184b3002a) (w 0x106624482a108b6 0x1062322c92b1449 0x562087c10f0a7e 0xcec24a415986ca))) (q (q (w 0x27ac22043658672 0xdc40d389930a0e 0x106637089110c86 0x1a2430a8d4511a9) (w 0x1a16064867d0d16 0x1a2657385f315a1 0x7fc22086530d16 0xdc40d384190406)) (q (w 0x1d7c3b1876f02b2 0x100434287670ed2 0x116c2a18a2d002a 0x43c1b2854d0aba) (w 0x98c4774159858a 0xf1c20f86c704d2 0x1b7c25384a50b92 0x1a2220cc2c50d36)))) (q (q (q (w 0x80c0ff84190cba 0x540d3806512f6 0x15e424a838d0a86 0x211441485ab0d96) (w 0x20f4402883f0eca 0x157422d82c502b2 0x33ec63f4159821e 0x10665cd868b0c2a)) (q (w 0x1fac3ae87f70192 0x56622d81590fda 0x32aa20fc0830ecd 0x1bf40648371034e) (w 0xb142a18015083e 0x43c0ac82f308b6 0x43c04187ee883f 0x20f220fc159083e))) (q (q (w 0x43c0ac841f0f46 0x1954321864482b3 0x14fc0ac441f8ca6 0x10044a1867c82b3) (w 0x5467d8a2d0c1a 0x8d46dd45ab8a86 0x245433e423b8476 0x5c00a46458192)) (q (w 0x43c3b386858a86 0x106442a468982b2 0x1066064845b1056 0x1062346c68d19f5) (w 0x2bcc06544198d0a 0x42c3428b131206 0x126434480010832 0x32e29f8159021e)))))) (q (q (q (q (q (w 0x5427484ef1b75 0x5c14b8af31526 0x32c41e84990002 0x28c2065c10f02b2) (w 0x47c2d5415989de 0x21741b2845b0ffe 0x21343bb883b021e 0x1a1442e44198196)) (q (w 0x32e20c80cb021e 0x37b2087c42b1475 0x172220cc7eb058a 0x35da2d5c2a70d92) (w 0x17cc36a85ab058a 0x32433e868b1222 0x15e452b84011ada 0x44ea845b0d96))) (q (q (w 0x1a261f884b28d0b 0x44460085ad15cd 0x255c3458bc50cba 0x28b43a487f50802) (w 0x16b62d0845b16f6 0x1b7c30a8ca31151 0x1e54408885f0b02 0x2f14064841f0fea)) (q (w 0x116c4308a7f06a6 0x32c2d085ad10ee 0x16b416287f48b5b 0x44409245ad8b42) (w 0x255c34587750c2a 0x2dec3a88a2d0802 0x1a7e2d687fd08b6 0x191c364c5f11151)))) (q (q (q (w 0x92439782a7022e 0x1cba37ec0c90aee 0x1a2c30a88a9022e 0x15f437e84010cfa) (w 0x28da37ec45b058a 0x92420085770a8e 0x17cc48882a70886 0x1bf42e486df0daa)) (q (w 0x32424482c508b6 0x16b43fe869f0eea 0x13e408945ad8d0a 0x44e15085a110a6) (w 0x47c342c69306b5 0x22243fe8775048e 0x16b4089885b1072 0x275400080cb08b6))) (q (q (w 0xd8c2ce8ae68227 0x102415345ad850a 0x1a4c2f9862f0552 0xd6c47c835b0d36) (w 0xf141e3867a8813 0x1834454469f882e 0x1dc4123811f0dfb 0x47c20f84088f7f)) (q (w 0x21fc3fb876f0192 0x19f2204c55d0f32 0x26cc200857d17fe 0x116c5bd8619145a) (w 0x8f433e4619993a 0x3242f98911054e 0x10643b186df0daa 0x17cc36a85aa847b))))) (q (q (q (q (w 0x32420cc68b1222 0x2f1a3ccc77110c6 0x17d43cc4863961e 0x32420c867c8f33) (w 0x218c20087990ede 0x1b2c30c8a7f047a 0x44c64e80cb08b6 0x10042be8c00847b)) (q (w 0x2dec3a08a2d1366 0x16b42dc4419993a 0x167445445ad8b7a 0x19f4200843306ba) (w 0x1b7c36a86151222 0x16b42cec57d0b92 0x32420f841914fe 0x32c22d87eb0ec6))) (q (q (w 0x26ca20cc113193a 0x2dec6438a2d14da 0x1b9a30ccc9d08b6 0x32409987711982) (w 0x196420f84b312ce 0x16e42d684df06c6 0xa1465e84b2883f 0x16b62198bc706ba)) (q (w 0x42c1428c390965 0x541058ae9060e 0x100433e87710a8e 0x1b5432e89110b5a) (w 0x107c2be85c90dbe 0x107e64e8a7f08b6 0x1004259810b0d39 0x16e22d6caad06c6)))) (q (q (q (w 0x107c3ae85ad0b3a 0x8f420c861914fe 0x44c64e80cb08b6 0x14546be8b9a847b) (w 0x545a781088833 0x110c34586150a8e 0x10a084c75d0192 0x13c286813300e6)) (q (w 0x151c2598b49036a 0x10cc431835d0f06 0x6d42008108836b 0x15f43f984190fee) (w 0x16b457985b91462 0x324244848d14fe 0x1fac3fc875d0e76 0x327411e82c5059a))) (q (q (w 0x42608980cb08b6 0x1d8c17982470df9 0x13e20dac82b0fd6 0xd6c5b6850109ae) (w 0x1b544d7893f0dc2 0x1efc4cd85150796 0x8f63da840906e2 0x38410584d50aa9)) (q (w 0x151c0d083cb002a 0x14443b687710ece 0x116c200856b0cfa 0x18dc4888967145a) (w 0x1b5436d83a5073a 0x10ac2e484950dbe 0x6d411e83650afa 0x116c06581130212))))))))) (q (q (q (q (q (q (q (q (w 0x8f664e89b281c3 0x4241b2811301c2 0x20c1ad40e18196 0x15f42e486dd0d02) (w 0x1fe43f7823d08b6 0x6d41b2811301c2 0xd6a070c0cb0212 0x19f448886910836)) (q (w 0xd94516845b0802 0x1d743f780cb0ff2 0x4240da80e1058a 0x4260878b7081c3) (w 0x33b20dac4b10dbd 0xbce3068247922e 0x30e2204cb810ee1 0x29fc20cc4b3052e))) (q (q (w 0x4d4259441b826a 0x26cc2dc8b7b06c6 0x2ec4100441f993a 0xa845bd8109145a) (w 0x32c08980e1083e 0x44c0708c9d0836 0x23244d78cba8963 0x20ac41a8d690dea)) (q (w 0x2fa42048c3089f3 0x143608587710ece 0x29942e28b290e05 0x1a2c48886150daa) (w 0x13e428680c90cfa 0x19f227cc10b0262 0x14363b18d691afa 0x1ab42cec2bd1625)))) (q (q (q (w 0x16b63b887670ede 0x17cc36a859d0b55 0x32433e868b1222 0x13e627c850d0b5a) (w 0x1d9a286c0171055 0x42c346859d802e 0x338c18d45ab8a1a 0x19434582bd0c6e)) (q (w 0x16ac2ce867d0c8a 0x6842a380150a1a 0x10042b584f90a22 0x13e611e857d145a) (w 0xa7614e89b516fd 0xd141d2839d09f1 0x12c424c8365021e 0x38464e80cb08b6))) (q (q (w 0x293c14140e18226 0x42c4b682850b7e 0x28b42be8b711762 0x116c5bd823d04c2) (w 0xb1406588410542 0x12c608980e10fda 0x99e32984d304cd 0x86c1e78ae911ca)) (q (w 0x4cc3b286f700b2 0x25bc18344f98216 0x16e4142821b0afa 0xfac1b18c390dee) (w 0x122453f84f90966 0x2104089845b0962 0xb1406588471052 0x12c607088430fda))))) (q (q (q (q (w 0x82c27cc5470029 0x197436b8ae90c96 0x211c253869b0d26 0xf2c22d87a30fda) (w 0x211c41484b1107a 0x337a258c0cb01c2 0x1d9437b86df18ca 0xb3408581370b92)) (q (w 0x20a422d87430212 0x210420f857d0836 0x44c25880cb01c2 0x106e02c8a508213) (w 0x129c3b286f70d36 0x2da220fc10b0262 0x36ec18d892f03a6 0x15ac20f829d1bee))) (q (q (w 0xf2c24c845b145a 0x3844238829107a 0xe94065823d0b16 0xd940878495073a) (w 0x38608481130962 0x1cc43bb81170d39 0x47c51e8a548213 0x28b42008108821f)) (q (w 0x1ffc426845b16f6 0x86c62c410981c2 0x44e08581330e12 0x1c2410d811b18b1) (w 0x1ddc08984b307d6 0x20ec43981090912 0x32c44587ff109a 0x1dda084c0e110fa)))) (q (q (q (w 0x28b41e58401147e 0x116c084836510ba 0x222c3ff883b109a 0x1c22084c0cb01c2) (w 0x4dc30a877714ca 0x255c5b8868b0216 0x18fc5168401084e 0x20ec22d8b7b0ea6)) (q (w 0x1bac33e4113909a 0x10043bb80c900b2 0xfac1ae87090866 0x122409a8a7f0966) (w 0x20ec439845b0226 0x42608480e1109a 0x2444348811906b5 0x28b420087770cfa))) (q (q (w 0x116c084836510ba 0x20ec065888b109a 0x4443e340cb81c2 0x4265c5885681c3) (w 0x44e41483cb108d 0x27b208cc01709f1 0x16843a8431b86e2 0x1d8a20fc9510586)) (q (w 0x1afa258c8290d3a 0x31ec4ea459d8586 0x16ae6f58d6d113e 0x16ac08586890241) (w 0x123c0b6892108b6 0xca22d5c0cb0542 0x4443b343298972 0x49e09387ef0e8a)))))) (q (q (q (q (q (w 0x227a25cc0831ac5 0x116c6f58d6d18f6 0x12e64ea85ab0972 0x16ae6b6811f1aed) (w 0x39404e836d19a1 0x24443038443088a 0xa3c18486530caa 0x217c3a489510e4e)) (q (w 0x3342222c2a10b42 0xdb430380e5013a 0x1a7409289df0c1a 0x21b439787510586) (w 0x107a04ec55d088a 0xd4c04e436d8542 0x37ac34e8401145a 0x116c6438d6d1aee))) (q (q (w 0x107e2478d62813b 0x2764ea809d0196 0x12e2222c3391505 0x248204ec09d01fa) (w 0x3f61508d6302da 0x111425983eb0241 0x32c07e833b067a 0x32c20f809d0216)) (q (w 0x24ea04ec09d0b56 0x1b2c32f40fd8d96 0x274090c5870c26 0xb0c535416d8196) (w 0x110c399875d0d16 0x27ea19ecc870d3a 0x1d0c3b282c314f2 0x12cc085833d0fda)))) (q (q (q (w 0x327422d892106c6 0x184c14285870b72 0x111429f823c867b 0x10042c3833d083f) (w 0x20f434e8766867b 0x16ae69b84f88973 0x1a74258875d0ee2 0x16ac42344b1850a)) (q (w 0x12e425888290fda 0x1e943b344b1850a 0x12c425cc0830fde 0xcf4247849309da) (w 0x116c0b68aad0802 0x161c2dc8c9d0c26 0xaaa04ec0cb013a 0x404e416d9232))) (q (q (w 0x276065809d0256 0x272065c8d30ff1 0x96451b409d98f2 0x1b2c2a1812b9396) (w 0x2dec25d809d1c02 0x295c25b831a867b 0x17d436a84010dc2 0x1f2c3ef82d30b66)) (q (w 0x1f443ee87e50e72 0x1ddc6698dde8963 0x12de41d8753110a 0x38438681230e65) (w 0x51409540e1821a 0x27419e84b10d96 0x345441d410d88b6 0x2dec25d810c8247))))) (q (q (q (q (w 0xcf604e8e00821b 0x2cc22181f90d15 0x116c095850f1386 0x28b4200810b0a8e) (w 0x2dec08684bb067a 0x2dec24c84bb16e2 0x279a00cc01913aa 0x17242be85bd050a)) (q (w 0x1a2c488865d0daa 0x1f2c1b882d30882 0x1f443ee87e50e72 0xb4c3ae410d8fa6) (w 0x12dc08185c906f2 0x1a2c48886150daa 0x156a0fcc0b30886 0x8ec1d383799292))) (q (q (w 0x4e406c803703f2 0x9644e58d0b0afa 0xfa458d849d074a 0x28b4200810d0a86) (w 0x42c64e89bb0d96 0x116c04e850516e2 0x4365bd84990032 0x1ce43ad8acb0485)) (q (w 0xfa41bf87d30fca 0x10040868543026e 0x14145b8810b145a 0x6424c8b7b013a) (w 0x1f2c403875a821b 0x243435f41f98fa2 0x7ec27b83fc8477 0xad417f81d902c6)))) (q (q (q (w 0x342c06c8037007a 0x15bc2c5854b03f2 0x1d920fcca2d047a 0x185468580b30206) (w 0x211442385af0dbe 0x21343e987430fda 0x28b42c5856f03f2 0x27422d810b047a)) (q (w 0x7e6086801916f6 0x802121cc9d04c1 0x7e411e8a2d0ade 0x2dec086824316e2) (w 0x14fc086c4990032 0x1dc44b786be83f3 0x342a121cc0105a6 0x1f921fec1bb01b2))) (q (q (w 0x1f4c39c87cb0486 0x42c04e845b07fa 0x8045bd849907d2 0x15bc2b585110a8e) (w 0x7e411e857d0b16 0x1de424e8b71074a 0x43451684bb0802 0x2dec24c8019193a)) (q (w 0x43650f8a208033 0x11041d8869f0949 0x226c4a186750d22 0x2c420fcc60d0c22) (w 0x3802100cc2f0842 0x15e404e85430256 0xa1456442438d96 0x1d6c2df86ed07d3))))))) (q (q (q (q (q (q (w 0x26ec25984ed0266 0x34921fec7d914fe 0x47c6f780c303f2 0xff43ea875b1b4e) (w 0x1f5c3e5801506e2 0x157422d87d10fba 0x1b2c2bc8019013a 0x2c420fcc5430486)) (q (w 0x26ec4828b4901ea 0xff62468c9d14fe 0x3bc172800b0f3d 0xd0412c81590402) (w 0x7e458d83fd092a 0x15e400c82430a86 0x74c2ad41f98d96 0x2bec17285b7056a))) (q (q (w 0x9644e581591b76 0x12541d083a50a86 0x1f4c4ea8b1b07fa 0x274365857903f2) (w 0x2fcc19e41f98032 0x12ca121c1f90a86 0xff609a83419376 0x541fe80170fa9)) (q (w 0x263c0ef43fd8fb2 0x1b2c2bc83fd05ba 0x6404e85430486 0xc144d041df83f2) (w 0x1b8434086bb06b6 0xad20fcc3cb0d5e 0x90e56088e10296 0x2172182c0cf029d)))) (q (q (q (w 0x1afc44543fd8212 0x8ec4cd44218ffe 0x641218e008477 0x1b3c4e5448d813a) (w 0x123409544998d96 0x1b2c2bc8e010932 0x15f43e4448d813a 0x110448886d50b8a)) (q (w 0x116c53f88630802 0x226426b831a8933 0xd6c348893f0dc2 0x116c3e5875b023e) (w 0x1f7c3e887dd06e2 0x2eba258c7d50fca 0x13a45ab8c2101ea 0xa5c5218017002a))) (q (q (w 0x145424c87d50962 0x1f943ef87db06e2 0x1b2c3ec87d10fba 0x12c60db814a8933) (w 0x96410080ef0576 0x123424c854b096f 0x123604e801903be 0x12343e984b70031)) (q (w 0x77e0ef854b013a 0x14fc0ef448d8a8e 0x4ac18281f48933 0x123419e80190912) (w 0xb842878ba483eb 0x30ba170c2b70576 0x4ac170850f01de 0x77c1b280190976))))) (q (q (q (q (w 0x10ac654412b84b2 0x7d409542e1884e 0x2552095c33d091a 0xf3c29241f58236) (w 0x10ae10581330dda 0x30e4376828503e9 0x12ca0facc9d07d6 0x1f7c10581f50856)) (q (w 0x1f4424487cb0a7e 0x369c3ad8a7f0fb6 0x32740ef8547002a 0x7d604e812b0032) (w 0x52a20cc1350831 0x80407789c31416 0x327453f841903ea 0x6609581df0032))) (q (q (w 0x3be516856b0479 0x7d61b285b50929 0x47c0f6893306b5 0x14443ad8da70342) (w 0x82c3e8845b01de 0x1f2c3ef8547002a 0x12640fa83a5073a 0xd94095809d0faa)) (q (w 0x14420fac01903be 0xe941b280ef0bfe 0xb8424a853f073a 0x3be0ef812b0032) (w 0x4643ea412b83ea 0x27400c812b01de 0x86c4aa401983be 0x180432b40ef80b2)))) (q (q (q (w 0x77e5cc876e8257 0x1d9a0fac1930c25 0x215442b86f915c6 0x37e2170c83d0e8a) (w 0x1b3c10043658992 0xf405843a59396 0x272c3678b11185e 0x2c4401e8c2e8163)) (q (w 0xcf436580b08833 0x80617482008163 0x10ae081889d0d7d 0x12363f58763106a) (w 0x1cac692828f14f1 0x35b224cc8890ee2 0x1afc329889b1a4a 0x3842468d770932))) (q (q (w 0x270c15e80b3002a 0xe942a3850f185e 0x2c619e80b10a7e 0xe9603282bd11e9) (w 0x6419e82010161 0x6409080b18002 0x1d6c6d389548243 0x13b431287df0416)) (q (w 0x248430985b9050a 0x107c3e587d90b0e 0x151c00a809d0b0e 0x80600c80b10242) (w 0x124c4e38af316ad 0x8043ec85871ab6 0x64058809d0242 0x35546268612813b)))))) (q (q (q (q (q (w 0x272090c0bd0d96 0x2c42c381211476 0x104a00ccc790032 0x27600c8a2d0976) (w 0x10042568ac71459 0x35ec223845b10b2 0xdc405d881f13e2 0x4440798849106e)) (q (w 0x272058c8490176 0x12b43d6809d9346 0x2d42079c81f10d6 0x156458685db05ea) (w 0x2e52090c81f13a6 0x9546fa4201865e 0xcbe4a1897484ab 0x1f6a19ec58913a5))) (q (q (w 0x264220fc749059a 0x347c2564499924e 0x40c4548c88896f 0x13266948d388977) (w 0x1f82282c057020d 0xb4c2e4450f9792 0x9e613c85bc8a4b 0x156602c821b11e9)) (q (w 0x12cc4908479158d 0x15ae40f886b095e 0x16ae21a84370cd1 0x14fc44080b10ee5) (w 0x123c23c874f0a82 0x16b651587fb095a 0x12ac2c881210271 0x16b41fa83ef1376)))) (q (q (q (w 0x207c4358a2b0ad6 0x26ec5238a2c8243 0x1eb440f886b07c6 0x150407943f58242) (w 0x19ba079c12107ea 0xeec25b412180d2 0xa5c27b819715b2 0x1f0c2cc43f59526)) (q (w 0xfd419d83df145e 0xfd609c8a3b0bda 0x4841fa806d0cdd 0x10a44db412181e6) (w 0x21ac1ef82f91366 0x166a1fac0f3103e 0x15ae40f886b1242 0x15ac1a78449145d))) (q (q (w 0x3cc09083f5095a 0x138c143851c8243 0x15542a9830d09ca 0x184444d89670ca6) (w 0x11262a4801487eb 0x223c1fa810700ae 0xf0c17c84150c72 0x1e8440e881f10d6)) (q (w 0x1fec10d872d0216 0x221c0998705026a 0x28ba1fac87901e6 0x21ac2568a8108f6) (w 0x1dcc09083f5103e 0xf7c2da82f88243 0x21ac09084af0966 0x16f2090c0f3103e))))) (q (q (q (q (w 0x2d421fac2931776 0x2d9c589831d03b2 0x1b1220ac297026e 0x13da28ecb3b0836) (w 0x2bd461c82df0302 0x28ec5498297096e 0x2d4c0fb83f48b33 0x10a4079859915b2)) (q (w 0x147438245999476 0x2b64085813703fa 0x1dcc07988871626 0x48454984df106e) (w 0xf0c45b87048a3b 0x147413b84b7082a 0x2ab42cc87c500ca 0xa5c5498a3b09be))) (q (q (w 0x1dcc0798887103e 0x105643c8121106e 0x10a445b83eb0e09 0x12dc26f8aad0786) (w 0x207c43585bd0b7e 0x19443c80f3110e 0x14763b98121106e 0x13f41b584bd1101)) (q (w 0x259c4bd83b50aa2 0x7540f08117127e 0x135426d86530cb2 0x314c1838b510e5a) (w 0x147414282930532 0x3cc44380650416 0x21e409088370ee6 0x13f615e84150ff6)))) (q (q (q (w 0x1cb408b88f30611 0xaf420a87fb0ee6 0x9fc0fd451d850a 0x75428e80550b33) (w 0xa4c14c8b5103b2 0x276a28ec4fd002a 0x298457082e9085e 0xd1420984030506)) (q (w 0x10a460c84f7149e 0x9dc59a8aad06c6 0x14742de85bf096e 0x207c43584fd002a) (w 0x2a5a217c12101e6 0x30e44d683450746 0x521d1c81f10d6 0x185435f8bdf0a1e))) (q (q (w 0xb4c2e486df0cba 0x11e423d888f0e9e 0x42c1af8aa70e5a 0x12cc22d856b16b6) (w 0x2ab421483a3095a 0x207c2de85bf0afa 0x4843b980f3110e 0xe8e21784150ff6)) (q (w 0x1f84329889b17bd 0x223c685874f13ce 0x9f455389cf08f6 0x2ab42db835f16b6) (w 0xa142178121103e 0xe8c39681170526 0xcec20a87fb0ee6 0x2c7a217c0f30ad6)))))))) (q (q (q (q (q (w 0x1f1403288cd113a 0x1d3c05888810a8e 0x2b7c23c848f1092 0x3cc443886b085e) (w 0x45c1428121106e 0x1fec3b983a30e5a 0x3bc38240b1882a 0x99c54843f187e2)) (q (w 0x1c1402c821b061a 0x28b44d9842907d6 0x2c425683c307e2 0xe8c142872d022e) (w 0x20dc43c84150ff6 0x207c43587730242 0x2c625f80f3110e 0x216400b820b0ff5))) (q (q (w 0x19c33740f38162 0x2d440d785988243 0x2cd422a42678526 0x24401a803115b2) (w 0x10a41b38aa70112 0x16f455684f706be 0x2c440f82670b7e 0x100c0db81fa86cf)) (q (w 0xd9e1b3829902f6 0x14e04480530279 0x152409083670cdd 0x105c33d41218a86) (w 0x129c1cc85528747 0xe661e886910d76 0x223a1f8c13d0109 0x1354472841585da)))) (q (q (q (w 0xf4402181a103d6 0x24d42d280490702 0x2ac450d874f1092 0x21a44358bdf1152) (w 0x18402a87a1103a 0x19441b80570e0a 0x1fec08f81030166 0x105e0588859002e)) (q (w 0x145c43c84d90a05 0x6840dd81eb1102 0x1afc15e82b8885f 0x5c3fd86c50cba) (w 0x220227ec0b110b2 0x13f42a985170a8a 0x2c442c83d1085e 0x288c2188294885f))) (q (q (w 0x1d3c42483810d32 0x19a42ee80b70186 0x105c3f0842f126a 0x1b84081866f0166) (w 0x21a4435889b1162 0x1fec08f87a1103a 0x169c0588859002e 0x17403080550e5a)) (q (w 0x19441b80570e0a 0x26c42a8405d8ee6 0xa1c145815b03a2 0x233435f8663050a) (w 0x21a432986bb0732 0x5c3fd87a1103a 0x41a05bc0b110b2 0x1cb405b889b00ba))))) (q (w 0x1dcc00b87fb023e 0x17625f80b110b2 0x16fc2de84ed0e6d 0xa5603283b2816f) (w 0x223c2c981c316a1 0xa2c3d385bd0bd6 0xc341858285050e 0x20bc7a110d2)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2031809),(2,36271648864107700828045351),(4,14794586003383372562438),(5,1026919682631073931),(7,9664806928),(8,24846642993039092099235815724867576661325478240270),(10,1425454),(11,12952805423),(12,133605495619790),(13,1859759),(15,1080987069898670224),(16,16643989601),(19,20771479611373918284407259527203119136),(20,3367548648892260790728930442054176270729756678),(21,37783101309046414865981457),(41,4543774792309250267785944424890504),(46,73144218453286813060956207),(53,113809185431598),(63,2312459644815663563120083462258719),(64,8929151952371149709393),(65,12885696545),(69,6494010606653822582924),(72,554660008826812761434901012616),(74,16644964449),(76,15532527832722422530067),(77,74054823978158554413744268),(78,8412728729037574832322),(88,16242188402),(91,75264524628590921338339512),(94,1139547611231699131),(95,309517351981630540618521722909),(101,8855301932278463569979),(102,75264229480686291741327529),(107,12322897975829072568334),(110,1288072926284996625),(112,12886179873),(115,212523165492200682788326650029407069528578917757329434),(119,34155069282441684547002385),(121,1089933789570146351),(123,1032515441575152628214060523546),(126,1139547611231764658),(127,264946674421302465400494333966),(132,8855491120847081283680),(134,528181378281776867204016186337521666637856),(135,240188176272882659873069162527),(137,8855419053355559501905),(140,15772164193),(142,34155991790794801254899726),(144,75264561431987832809988210),(145,9298086840439994327101),(146,10552519480646496944159),(147,123158188490785),(149,2629913),(151,123158188392481),(157,16644259937),(162,1135043461848195247),(163,101167016583342),(164,13020487818),(165,13020520586),(166,8929061902373264670888),(167,1859722),(169,299613830707999702000601530415),(171,8154375214670621786268),(172,16712081577),(173,14905419600110310195234),(174,13020504202),(175,13020536970),(176,13020602506),(179,264943046905883796468719206431),(182,1292565532004139034),(183,16644964464),(186,2089335797133173826439968242941962),(187,1324083581899038726),(188,1324114368224616454),(190,11678318759),(192,1089977225179422889),(198,76473524235168649265250443),(199,11678310537),(202,7674741838959682371724),(207,1288115262180515872),(212,10994736874783114616842),(213,10994736881380184383498),(218,1715904447336759322),(222,9298212957725321977899),(223,1053937981860438154),(224,579413066993516285054074077322),(228,113809185431582),(230,842270998598467723),(231,4612122915974116999197),(239,1053962164874338334),(241,139104932528309),(244,16912449651),(249,869297544567840935),(250,1139547611231297705),(252,7362824205291480153206371719323709),(256,16376553667),(258,139104530112690),(263,16617053857906804223007045228454756369),(266,1139540462862295197),(270,2271877479334687806636249575604240),(274,11584825526706189361181),(285,309519165923766780676683456544),(286,136905574187208),(287,16711753897),(288,8855301948225745174700),(289,873801694353678493),(290,1080969475564880016),(291,1032515439619671655611281924127),(296,1378164161628233746),(298,8965946380572113043576),(301,1117027414004367540),(304,9187573055373505634504),(307,5050919210207593258928765135839346),(310,517249969341432039186687935647780430217282),(312,9335079424827686338699),(314,139104060121269),(316,136901547171989),(317,56826413437433838415724686),(330,12322785372643577421855),(333,136905506693301),(334,136902151053472),(363,103366643884202),(368,594281949282553203270517260367),(374,76472970792325035039269003),(375,11585118260681968443421),(377,710651029405472784137509625887),(380,8412728724089973891266),(386,124807120396443),(391,470970237928200221631537325737655631298570),(394,1982488),(397,109412398870107956041179215),(404,36574175444396339576037408),(405,990912328437792922),(407,126035128862778712060583965),(408,14499591248083033849922),(410,75264598257928033736736935),(414,136905506857129),(416,8892357587952331145376),(422,1468229558448218118),(424,13826064583),(429,12987016787981905813536),(434,76473745663674068514472104),(435,338961451468420553513593821384320136339570),(436,299615645646426766219938103321),(438,1116978473857425467),(441,57491443542417847953778846112267059206),(442,12175256455500821782538),(443,136351992594586),(444,1085497266528452745),(447,1121528811319943342),(451,981897982156300426),(452,8634062630277010899082),(453,128657693171867),(460,15200626076826045120544),(463,19647258394225192691089440),(465,34458075608697675058839570),(466,57124659855115241826549791),(467,8154384215269987958920),(478,86446239720610822038487071),(479,8634067138824709456011),(489,1010189298781407367250458460177),(490,623997044361407779714067169424),(493,626471110756047178741516460226),(500,833201668345815057),(501,8412728724089973784721),(502,8892357580805304238225),(504,554655172533148420566949134472),(506,16711590054),(508,72845455256518530608226440),(509,13577348635934797389872),(510,9298240005718076661856),(511,1080987070167130256),(513,1089973376754507945),(516,1080992561818869790),(519,1094498968963555482),(521,133055538430163),(522,4908907690937944645582118418612338),(523,67963272272144278311568315903356698649),(524,133603280773259),(525,1950102071508459537),(527,837755300987322429),(528,792357796324581012256233742368),(533,34154552751084674740379674),(534,6936786507619185672332),(540,1121502422772441265),(541,297135835857880420980431011864),(546,1008927827197239452),(548,1695790),(552,8117553796212875042955),(569,2515266406971510306941989988876316),(571,133605764063437),(574,9335079443522806939842),(576,76472970792326687528386754),(582,594273485620593723417982926874),(585,9335079443521531822237),(588,120409610993820),(589,12987016787981636993041),(593,1715921489766907935),(600,106665178685611),(603,9187568543526198681784),(604,15033958433),(605,10552375365460568571935),(606,1090000867967975594),(607,2031858),(608,34154552733070276633559054),(609,297137347494716228791800496162),(612,68916815340722098231640220),(614,13577312604388730609711),(627,1139531116342124698),(628,869295894897729693),(629,13282196222757367775272),(632,94908277736062059536826418),(634,31738103154494604124217358),(635,131957033337000),(636,1925166),(642,1288055334098952209),(644,856725237389638869256136818714),(646,1008919579181301807),(653,86446239810705904330080287),(656,277331515939597768003812868140),(657,307042076882487431396084695084),(658,14020088509750529499165),(659,869298094525005998),(660,1292566082363998234),(663,15906644173),(664,626470506071704371203474423965),(666,1139531665762648237),(667,1135039063399416012),(668,1135039063399415980),(669,1080994218401956012),(670,1135037413930541228),(684,34155069282443883570257937),(687,4612203982417885093917),(692,1053948428227616942),(694,8855504605810728960144),(696,14508844018487257410519054),(700,133605831188693),(704,4237577169922119083631047376055497164277121058),(705,264946977058590268120166260767),(706,19940793260981850140194676532354359330),(710,8966104024703361974466),(711,76472970819354332942098626),(715,9335169527061367193780),(716,833262699832230030),(717,76171514204273411884818632),(718,96718234826097406861639709),(722,224308426063974),(724,1080943082922844193),(725,123314123386405014953541657),(728,75264192123261402676166688),(730,1121528263443390664),(733,9187564022333110132913),(737,1661845306607804430),(745,9335151511563212128460),(746,14094573769),(750,14351864145614343323654),(751,75262421235841874316984368),(752,623997044361407770916698833064),(753,14647012050793696149510),(754,14315123789751604543522),(755,14942159955973048975366),(756,15089733908562725388294),(757,15089887040847405711394),(759,3023169),(760,3514655),(761,3547451),(762,309519165923766794971811274812),(763,3318025),(764,3318029),(765,3350797),(766,3481873),(768,3449113),(769,3547417),(771,3416349),(772,3547421),(773,3023135),(777,139104933011640),(778,3547423),(779,2150183021712667094620374800023562),(781,3187015),(782,50180425894263872336332128754988285986),(783,3186987),(784,869297544769192109),(785,14647165200672710262850),(788,594281949061048159196651315230),(789,3318091),(791,69291121041790809157195973726378098714),(793,3481903),(795,3547439),(796,139104932987093),(797,34458075442046894512341010),(800,4427745561524495081490),(801,3383611),(804,3121467),(805,7707909931336695836263705259753531),(806,2515266397298923014271456770277404),(807,3350845),(808,1130563),(814,3547457),(816,2028448957264014187361744988487686),(817,14942313105852063088706),(818,1130597),(819,1130526),(820,15052993570294320398402),(821,1130598),(822,1121528814004191399),(823,16241475698),(824,309519165923762285324668370958),(826,3481935),(827,3514703),(830,12765561280206010277919),(831,16107257968),(832,3514721),(833,2842945),(834,15348200029416728420384),(839,10470113308),(843,34156139369260889183739936),(844,986403780672577675),(846,3394610782212584636447),(848,3383655),(849,35736342741009),(851,9335169527061702738093),(852,34156139382775536758947882),(853,3416427),(858,34155991763780352463994912),(859,13577348635934797013040),(860,16644128888),(863,11806425149670160719904),(864,15704604778),(867,297140974714950986839901093940),(868,1932094271880691743),(869,1917155),(870,136355885244595),(872,12359881541468409315402),(873,15033565217),(875,3416445),(876,133605831123122),(884,24181431311140196295327758),(889,11585118278274758623261),(894,1873547476724875295),(904,1130520),(922,23879015370781403396653070),(927,1418702609883955260),(931,9298244486775166017692),(939,1026919683100868776),(940,14094557385),(957,869297544769175725),(959,12483379258),(961,12886032448),(962,11806208973589243494429),(963,1292583126337929242),(964,13825556558),(966,14630862938),(968,15033516128),(969,34156139261156903793066016),(971,1053937981860438171),(973,5132066196407620016681475903127746),(979,123617277192009961460531234),(981,1135006073687965820),(982,1135044011537342665),(983,133605361311945),(985,9335151511563211866289),(987,309519165554827403299379216415),(988,8412728724089839567008),(989,122408351372412926619615298),(990,34155991763778153507848224),(992,8412728728488221728962),(1030,4612172457219889520669),(1031,16107069552),(1064,1008905284121591904),(1075,1080962878159519856),(1097,16309248198),(1098,8264925050529462878257),(1099,864786795631353905),(1100,12322934001327489499206),(1101,3383583),(1102,2629919),(1103,16644915306),(1105,111527207249060129654824974),(1106,1292568831210160160),(1108,1288079525166710815),(1109,229),(1110,1292568830941724704),(1111,8264979067335235330075),(1112,3383599),(1113,12986944725439260139551),(1114,981886980193509403),(1116,194065950040078),(1117,1080943082252017745),(1118,1080943081916342302),(1121,133605428519114),(1122,9187564045973885362352),(1123,8412670175645416308881),(1124,1080977169931051089),(1125,2515288693821595256373964144181282),(1126,11806425149669892284448),(1128,1734183115005916078094),(1130,10551947470165694996494),(1131,86441775180659589822799886),(1132,39881627086777164891029225775240962187),(1133,16242311280),(1134,11142315338119512449038),(1135,12987016787981637378080),(1136,13020586122),(1137,14630723674),(1142,19647258443765338347929626),(1144,8154325639884241059904),(1146,2398346971950310744078),(1147,851266649557827642),(1148,3121505),(1149,132506252337312),(1150,2892097),(1151,309514329630138468605683433504),(1153,132504104542368),(1154,132506252288160),(1157,1292586425543950368),(1158,3121473),(1159,16912449657),(1160,3383643),(1161,2892123),(1163,3416379),(1164,2580767),(1165,16912564348),(1166,76169447916704787734986908),(1167,9335079445721024839840),(1168,9335079445721964413122),(1169,29319845722916825407553568),(1171,107214867234971),(1172,14765744323),(1174,623997042553383650165720973468),(1178,14315123807345938333762),(1179,16980418748),(1180,1085473625686343855),(1181,1139547611231699122),(1182,19647258394225192422604814),(1183,3383631),(1184,29319845686895725909377038),(1185,3416411),(1186,2744607),(1187,24181431293125797785845777),(1188,1908873),(1190,990912328639307915),(1191,1134992872366907451),(1192,837755299443515453),(1193,623997044029154704558679990428),(1194,2398328957551801262094),(1196,8265123215508995563547),(1198,166578159345678),(1199,1771099121151472033806),(1200,102265051201563),(1202,16711983288),(1203,3481969),(1204,1135030266030686301),(1205,94905289007684416478355482),(1206,37783211921949166198521888),(1209,76171514204273409065943220),(1211,8855274904080005603375),(1212,11142315338119445266446),(1213,19647258394225192691040270),(1216,2031640),(1217,16913465468),(1218,9150422825756194070571),(1219,8264789916147932979215),(1220,1008885487811026959),(1221,3481963),(1224,14698438810),(1225,11585037196439035723823),(1226,132506252443855),(1228,1080943079768596527),(1229,14020088508102268911676),(1230,16712106089),(1231,133605361270938),(1232,13577366650333239574576),(1233,8412728729038447247554),(1234,7084252354570109820987),(1235,136352328261805),(1236,7084387452663326171179),(1238,76171514204273411884744904),(1242,136901547139241),(1243,14094573775),(1245,8892357587952331268290),(1246,1135044011537268948),(1248,11946737721),(1249,133603213525146),(1251,136905573867689),(1252,133605428519066),(1253,134156727894203),(1254,1292595222710714416),(1257,16712106153),(1258,16644784218),(1259,1094503916765421707),(1260,120410617782426),(1262,133605831098555),(1263,3394610777814538125343),(1264,18136064199188913963876366),(1265,139104597278893),(1267,11806479192865420607517),(1268,1080987619922919581),(1270,13356005721448725102666),(1271,1080969473349263407),(1272,104576031414278396255133725),(1273,133606300934298),(1275,1292586425275514912),(1276,29319698112917294823981070),(1277,1288061931168718877),(1279,12765709902292852490266),(1281,309517654212968340240143351840),(1282,13577312604388663763017),(1283,3579064711049474465818),(1284,13577312604388730871887),(1285,1094503914617913483),(1286,309519165923712737481087778833),(1289,11879694503),(1290,1445681871819456526),(1291,111225787599529900205940815),(1292,15101296721),(1293,123615100291544634567647238),(1297,8412701696994047139994),(1298,1032515441575152628765896966170),(1299,37781330205425513064038426),(1301,139104932995265),(1302,115462546981058),(1303,133055538389193),(1304,16712007849),(1305,111225344855148633803726895),(1306,101167016558760),(1309,16712106177),(1312,122407096840658888262115334),(1313,136905506963637),(1314,37783212016548400826384464),(1315,1121528812662317265),(1317,1139547611231781084),(1318,94904624852840169098043423),(1319,131957033336999),(1320,238046415151118),(1321,136905506832565),(1323,9298276039463033012434),(1324,24181431311140196295327761),(1325,1418702609883824188),(1326,34155069322960886986653713),(1329,1139540462862344379),(1330,10551893412126692425745),(1332,1878069771875614780),(1335,1292601820317450300),(1336,1094503916765667467),(1337,3394610782210772688922),(1338,4612208486017445355549),(1339,8265010640916843823248),(1340,1292568831210225696),(1341,2398346976348357255194),(1342,34156139369251542462447686),(1343,8412728729037172129949),(1348,72542670448848202592682128),(1349,1139544862318100653),(1350,120960977616923),(1351,14020646961052125724729),(1352,34155991687204313848217632),(1353,16712007873),(1354,6510092321),(1355,76473265980763713637466300),(1357,7383693401798483610300883088785451),(1358,12765628834750780817487),(1359,8892393620597372199057),(1360,11806353092076122865689),(1361,14020088509751939129436),(1362,2974049),(1363,133055538430150),(1366,128107199185090),(1367,37783211944482009621430304),(1368,117570471193471488694116358),(1369,292766964282286097),(1370,1058466873409495179),(1371,8670960626972128403595),(1373,1139516821147566234),(1374,1135043461982617789),(1375,3579082725447983947802),(1377,1058449279075721355),(1378,123616834470152191827386402),(1379,133055538405577),(1380,292764765259030545),(1382,133603213639846),(1383,264946674421302465400494309390),(1384,6368958896100940945220405467365416),(1385,8412710713539151020189),(1386,76171514204266813741146311),(1387,34156139261164601313984526),(1388,136902151209136),(1389,37782916796570231252451357),(1390,1441253589946597408),(1391,9298280542513307353309),(1392,8412701700842472407194),(1394,72542412068313880431288347),(1395,11806479192865622130720),(1396,11806479192865622065184),(1397,1139539913106481325),(1398,76171514204273408931692711),(1399,11806208973589042167833),(1400,12323370859288645460042),(1401,16712097973),(1403,1139540462862180509),(1405,1094477526137684136),(1406,11621863147636018077725),(1407,102815747072154),(1408,136905506963669),(1410,12322861933837510909966),(1411,122105197422654854925770786),(1413,34155991763780352531103776),(1416,133603280773274),(1417,136902151209120),(1418,1589821252104241226),(1425,133605831172274),(1427,1621361843598065703),(1429,123159194714208),(1430,15369437304),(1432,1085473625619234989),(1433,1974499),(1436,113259361722383),(1437,13577312602188029493265),(1438,8264843975289668640829),(1439,1080994218401956011),(1440,134156727894235),(1441,927843788289327131),(1442,1080966175620202523),(1445,12322934001327489499150),(1446,7600923311624432263215),(1447,927847080649941007),(1448,1089970077414260850),(1449,8929093425371431690354),(1450,68915929924028158407221423),(1451,837768498281513018),(1453,133055739748507),(1454,98967590600734),(1455,9298276039463032791218),(1457,1099011912761753775),(1459,106114214789265),(1462,12322906976431257542726),(1463,12322906976431257542670),(1464,9298172442926768193692),(1465,1139547611231781052),(1466,2957607),(1467,9335151511563211866284),(1468,7195099482442733838508),(1469,1135028616763613340),(1470,9298172442926029996188),(1475,942110),(1478,1139516821147680944),(1479,990912328639135900),(1481,8892357587952868163778),(1483,1982494),(1486,1860036677842763807),(1487,1135026959375114270),(1488,594281947880267333963476230187),(1489,1121502422638133421),(1490,9298276039463032750258),(1491,136902151127206),(1492,128106997809320),(1493,66526963769374),(1494,73148720008353628869181578),(1495,106114617516192),(1496,134704335896755),(1497,128107131822248),(1498,1080981022584717456),(1500,9298212923638247186507),(1502,1139516820946280621),(1503,1089973376754548902),(1507,136903292166328),(1508,873801694353678490),(1509,9298167934925336166493),(1510,14161338506),(1512,37783211921949165929889821),(1513,557133773543498658208816439354),(1514,18112759891526742782501747786997104674),(1515,123708950970513),(1517,139101174407344),(1520,106115490029744),(1522,1026919682631073959),(1523,869283245211238416),(1524,7121168354119737008158),(1525,8265069165717538734161),(1526,113811198697502),(1527,98967590600806),(1532,1080943082251624495),(1533,12765628834200420999194),(1534,13355924648408021327914),(1538,1121528811319943341),(1541,1139543211641364653),(1545,1094477526137708718),(1546,1026923531391565992),(1547,869297544769167533),(1548,1135041812513841332),(1549,76171514204254717905141940),(1552,1121502422705234089),(1553,8043694750228364476572),(1555,309519165923789313519502458912),(1556,990912328102273181),(1557,8412557564211637756058),(1558,8412584595155989176465),(1559,133603280773290),(1563,139104932765880),(1564,136903225057464),(1565,1135041810500378803),(1567,1080943078694838302),(1569,106115557187614),(1570,136905372475561),(1571,12550823966),(1580,2292167328366708793777896890294289),(1582,927840490828922958),(1583,1130611),(1584,14630674522),(1585,16242131034),(1586,981870484633411611),(1588,13020627082),(1589,1121497474366013608),(1591,8265123242997524987979),(1592,12322888955985366671374),(1593,12483190842),(1594,15704416362),(1595,16242262122),(1596,195),(1597,32342160285471893740584991),(1599,1974318),(1603,85768014356507),(1606,225322920576877649162462814222),(1608,133606300934345),(1609,133605361328329),(1612,8265069139324829949967),(1614,2040037),(1618,138555110088899),(1621,27808651491857247890653210),(1623,264946673646399610962649014289),(1626,123315045737123898500644930),(1627,111234162421339913628229664),(1631,8412728714191080497297),(1632,13577312602188029632529),(1633,173175161962510),(1635,235847391895578),(1636,173175229112346),(1637,4611951758295341195293),(1638,37782510941179011878092831),(1639,794833976715789493584905240608),(1642,1445740694684819470),(1646,1139547611231649980),(1648,14020088509750865256508),(1650,122406174417886809864421391),(1651,1139544311153205436),(1653,1292559484488859662),(1656,1445705512124678175),(1657,27505460743210812423012383),(1659,12685058214),(1660,13577348638134156230704),(1661,86441553765684210439553055),(1662,34458075581661781965504552),(1664,13577312604388663779376),(1665,11142306355109513519118),(1668,8412557564211637756043),(1669,76169411027718040785748122),(1671,1771099121151472033809),(1673,19647258394225192019943441),(1675,136902688047273),(1677,1002758937318736161087940681743),(1678,1135041811104358579),(1679,1121529362954821816),(1681,1000285777286411091199117246489),(1682,1288072927291637791),(1683,1026919682631098536),(1685,23878683284360327426474001),(1686,279807093454708262015361998880),(1688,9298140900131283918875),(1690,9298239962829606625341),(1691,279803768724178326555694850080),(1693,1585388571379499040),(1694,32342344752912628957028366),(1695,10588994084000590200861),(1698,1059696320886729280101571313679),(1699,1914091971288039472),(1701,986401580642426958),(1702,8707655931444491026493),(1703,264946673867810079443064709137),(1704,9150639005139001606187),(1707,37783396411922195417628704),(1708,166029410197518),(1710,2914887322415409610766),(1711,9298280526017612677299),(1712,15033376864),(1713,16644833376),(1715,1597542),(1716,8855491110951476633678),(1718,2031646),(1721,9298212975316300472413),(1723,16644571200),(1727,1026919682966642856),(1729,10551803340134145040398),(1733,134156727763129),(1739,1094498966950027442),(1744,8855491099955487432747),(1746,1080963428250927248),(1747,927843781712404495),(1749,8855364976073895190575),(1750,1288082823701585949),(1760,16242032718),(1763,12885844032),(1764,16980582581),(1768,9298086840441269624910),(1771,1121502421430018193),(1774,136902151119017),(1776,46528334626506628647488815721619783686),(1780,1089975026156241062),(1781,16644685902),(1782,940910601039015841510602686524),(1783,264946977058585738679398121486),(1785,14094549192),(1790,131957100494895),(1791,86445796998759650079014943),(1792,16644522042)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575820 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x194217c541106d 0x47c142895509fb 0x2c442c80170ff6 0x13f627e87728a1f) (w 0x1a45a882350121 0xd14556859507ce 0x105c334838d016e 0x13f4083889b0ca6)) (q (w 0x2074434881f10d6 0x1dcc00b87fb023e 0x1cb40ac80b110b2 0x14762df84ed0b7a) (w 0x194c03e841707a5 0x2ac308889b0bfa 0x1c1402b8ac9020e 0x143c2df89490a3a))) (q (q (w 0x5c3fd811f0cde 0x1cb40ac88590ee6 0x2c402e8887097e 0x129a02ec869103a) (w 0x31fa1e9c3c508be 0xa2c3d3441780ba 0xf2c2a488368a1f 0x14760588859110e)) (q (w 0x259c1cc8bd50aa5 0x184444d82870516 0x47c083895511ea 0x1e8440e88690ad7) (w 0x105c44380b110b2 0x5420b851d0ee6 0x2d4228ec72d00ba 0x545de8b8d0806)))) (q (q (q (w 0x16b60588859002e 0x16b460c85491559 0x5c00a881f16a6 0x28ec14b80b110b2) (w 0x7dc56c45ad9526 0x542d683f504ee 0x28ec0588859002e 0x43fd45ad8ff6)) (q (w 0x9dc51d45ad8b5a 0xe4410784168b5f 0x12a42538349086a 0x19d43488b050766) (w 0x41c39686111136 0x21643d0881d10d2 0x1dcc43c85ad0162 0x1f405584a8841f))) (q (q (w 0x86c07785fd0d22 0x20441b86111136 0x19c03681070e0a 0x16b4058885900aa) (w 0x86c02c851c80fb 0xfda055c7730b5a 0x48461c8ae10736 0x2cc43580c91092)) (q (w 0x185406e8705140e 0x221c1e588b30d36 0x1dcc2a488370a86 0x21642d683010106) (w 0x2bfc0fd41218162 0x4843f081b70737 0x19bc03e8a070166 0x1cb42d683010106))))) (q (q (q (q (w 0x152441b83cb0ee6 0x150c44380b110b2 0x6dc06a839a8243 0x1c1461c83668737) (w 0xe6c20180ab09ee 0x2ab42188429154e 0x10dc21a85bf0b7a 0x1f42a488370242)) (q (w 0x1dcc39680830cde 0x16b418080b110b2 0x1f62a18887103e 0x3782055c9451695) (w 0x179c2fb8121811e 0x18c0e884e302b6 0x154c2aa82650516 0xc2c186810701ba))) (q (q (w 0x197430a860312ce 0x281c459869b0d2a 0x3ea1b3c3cb023e 0x2cc3a7804904f2) (w 0xc2c08182bd01be 0x88432e861516a2 0x1ad438286c508b6 0x137c0cb80590aaa)) (q (w 0x10d421b85bf0ad6 0x207443483cb06ce 0x47c03e81fd0f42 0x2c442c85ad0ee6) (w 0x19bc3968025106e 0x83a06fc8790a92 0x2045a8805904ba 0x8bc11182290e0a)))) (q (q (q (w 0x152441b80df110e 0x16b43b9811f00fa 0xc3203ec0b110b2 0xb9c16b40df999e) (w 0xa641498b51035e 0x19c133420f80fa 0x37c0fe821b0e0a 0xa142a188870796)) (q (w 0x2c442c872d025a 0x1f414c866f0b5a 0x1dca06fc549106e 0x226c2cc80551b06) (w 0xbdc550874f0ca6 0x1f8406f82bd03b2 0xa1433781af041e 0x4b414c829316a2))) (q (q (w 0x2c442c807d0e5a 0x1dc28e40df8b5a 0x28c074804700f2 0xe542d586c70bf6) (w 0x1b5c34085cb094e 0x25b432a865b0c0e 0x11c44f38437086a 0x207443482d3039e)) (q (w 0x16b40588859025a 0x1d42a4808080ef 0x1c14110826680f3 0x2d44058885900f2) (w 0x1e603e82990526 0x7ec05381d901f5 0x6bc219827f0816 0x2b52051c0d1009e)))))) (q (q (q (q (q (w 0xe0405183510676 0x118442480d10086 0x4b443584a708b6 0x13c2d680b110b2) (w 0x940d780770e9e 0x1cb40e180df111e 0xa4c5a885a7050a 0x13e03c807d0532)) (q (w 0x7f43f082bd04f5 0x19741868ae70612 0x4b4142804f0d36 0x16b405888590e5a) (w 0x2d440d780df111e 0x13e03e82990526 0xc243a782bd0859 0x2164396812d13ce))) (q (q (w 0x37203bc5ad0162 0x28e32980799136 0x4fc41b877300ee 0x1b401b802f0e0a) (w 0xa14180804f00ce 0x1f4396812d0526 0x223c2d680b110b2 0x30aa027c66f01be)) (q (w 0x20c4aa407781a6 0xc0405888590ee6 0x13c25f407d8b5a 0x20e6758106809f) (w 0x47c3b940d380ae 0x37e2d680b110b2 0xf0c28983790111 0x136c26c82950a06)))) (q (q (q (w 0x221c29f88791102 0x7f410480f30e0a 0x1aac319867503da 0x3494468860d0c22) (w 0x13c3e285ad00ca 0x19bc01980390342 0x29041ba41cf81be 0x141c0e8815b0c56)) (q (w 0xbb4424420f8a06 0x14540ad888f1482 0x83c268855103a2 0xc3418582650516) (w 0x194c35d83990206 0x18d445886ab0be2 0x2074434886b0c62 0x16b405888590f42))) (q (q (w 0x1cb4337803d004a 0x1c142a2888110f2 0x3cc041806101a6 0x73c41b8541110e) (w 0x13c3e280df0342 0x1f842498214841f 0x28bc05d80c90e9e 0x145444782ed1092)) (q (w 0x220440f886b0a26 0x8562a088870a8a 0x17640ca84930279 0xc2c1e182bd0782) (w 0x28bc4b386530aaa 0x40c17686111136 0x144c28a8215111e 0x7ac26c84d50d52))))) (q (q (q (q (w 0x3cc0698705041e 0x150443c8881110e 0x1040e788370a8a 0x19bc01c8033007a) (w 0xc04058881f10d6 0x68402787c50b5a 0x27da01ec77301be 0x7aa0e7cd250796)) (q (w 0x10d402e420f8306 0x1f140588859086e 0x2d4326405d809e 0x99401481c70546) (w 0xc3418581eb1342 0x139432e863712ce 0x1ef434d869509aa 0x3392014c4a9140e))) (q (q (w 0x2d603085f70242 0x56c16082b90fc1 0xa2c15e80b3016a 0xc34185810304ca) (w 0x21a432e86150c06 0x1f142d687a1103a 0x1d401e80df009e 0x2d63b9872d00ba)) (q (w 0x68c28c8d010a05 0x1eec20a88488243 0x2074434886b1482 0x19820d1c0b30f42) (w 0x2ba047c423011e 0x348a095c8cd0256 0x68c047812b050e 0x16b43d0881d10d2)))) (q (q (q (w 0x20dc030866f004a 0x2d434d84a500ca 0x13c3e280f300ba 0x2c442c87730e5a) (w 0x284056408f81be 0x17dc6728663003a 0xc34143828b02b6 0x183c44d86010ca6)) (q (w 0x1b14090808f0206 0xf5c1e880b50d62 0x21a4079805d0052 0x2c442c87a1103a) (w 0x1cb403a80df0b5a 0x20dc2a2888100c2 0x1dcc02787c500ca 0x7427e8886803b))) (q (q (w 0x7602787c510f2 0xa6057826b160d 0xdf40e780b7110d 0xa141768455106e) (w 0x2bc44780d109ce 0x108c23588490e9e 0x207c435845d08da 0x1cb4337804f0f8a)) (q (w 0x116c25f860f0c02 0x41c44d8691094a 0x2c442c8773003a 0x71c041408f81be) (w 0xa2c583815b11ea 0xa418440a1850e 0x1e8443480a100fa 0x1cb402787c50b5a))))))) (q (q (q (q (q (q (w 0x226c329860f0c02 0x1dcc06f801d020e 0x20dc2a088868053 0xa433183c707ae) (w 0x12a42528393011e 0x2c442c881d10d2 0x74083889b0d22 0x1722014c77301be)) (q (w 0xd142c8888f196a 0x198c276857d071a 0xc0c2df85bd0bd6 0x21ac14282870142) (w 0x1e8440e8869103e 0x74083860d0dae 0x216421a843701be 0x16b40ff82030162))) (q (q (w 0xa402e80f3110e 0x13c3e287730e5a 0xf14217407d897e 0x10ba047c0b110b2) (w 0x23c25383910762 0x184433a80b110b2 0x74083889b0d22 0x174079888701be)) (q (w 0x1f143b9872d0052 0x12c0f2408f809e 0x9744478b510a66 0x23c2d585eb0f4e) (w 0x56403e8309057a 0x3cc10181ff110e 0x12fc014805d03fa 0x74083889b0ca6)))) (q (q (q (w 0x2074434866f0e5a 0x16b405888590f42 0xf406f804f0f8a 0x1504040401d8ee6) (w 0x2164396805d0952 0x1a442d682090162 0x1c1402b81071136 0x37c02787c5003a)) (q (w 0x17400840298ee6 0x2164434849b07b2 0x2acc13280d30162 0x2b24104895f0306) (w 0x1a4430885fd0b5a 0x1c1402b81071136 0x37c02787c5003a 0xa444340118ee6))) (q (q (w 0x226c69240118022 0xa6029808c803b 0x187201ec1890985 0x2a4c000404f841e) (w 0x1760e285ea80a7 0x12f203ec2d30d7d 0x1184220408182ae 0xf042a2838a811b)) (q (w 0xc6a050c4ab011f 0xd1c14a40ad954a 0x2c602c8702815f 0x12b205ac39d070d) (w 0x28b404e8b93148e 0x92415540b78a82 0x72c15440df834e 0x2ab42dc40f383a2))))) (q (q (q (q (w 0x4ae2998af68243 0x19d425683c30761 0x4146f7861108b6 0x168c5f7415786e2) (w 0x68e23e85d68313 0x21620e2c9190551 0x1f4a0e5c8530b46 0x28d20e7c1250976)) (q (w 0x8fc1a2420f8b6e 0x88e10d8552842b 0x2852114c4610949 0x8be10588cd00ca) (w 0x129a11fc46106b5 0x137c660425d87b2 0x175c2c882f884cf 0x164c5bb426b895a))) (q (q (w 0x1e5c15a427982d2 0x2ccc6cb827b856e 0x95e12b81690a7e 0x12b214ac3ef1345) (w 0xdc452c42a3813a 0x1c0c43f88351192 0xb5e0888784856f 0x236a176cc2f11b5)) (q (w 0xa6443343019386 0x29ea1b3c16f0526 0x1dc415e80b3022e 0x9f414282b50576) (w 0xa5c3fc8367035a 0x51446d43758e56 0x6b415a837505ce 0x27721b3c27d06ce)))) (q (q (q (w 0x6e45668bcd0d96 0x9dc2de41b9836e 0xd9c56688da86eb 0x6dc01b830086f3) (w 0xcbc30643018cfe 0x44417381031116 0x211c13b874d10ce 0x16f443f80b3019e)) (q (w 0x151c41a82bb0736 0x6dc0b783670a92 0x5ec14087710cfe 0xc0618087f906f2) (w 0xc040ec837510cd 0xde40bd816f06ce 0xbb633f81b705da 0x16f4433858b11b5))) (q (q (w 0xde40bd82ed182e 0x1f7a176c36702de 0x7aa180c8470192 0x10e418e432f8416) (w 0x330a1b3c2971626 0x2052177c2ef0172 0xde619183270a02 0x111a1c3c5a30021)) (q (w 0x17bc519438b8802 0xf644e681048727 0xe4c35f439d80ae 0xed603283b48727) (w 0x29921ecc11b0a09 0x2221fbc21b114a 0x85220ac9491766 0xcf400f803b0756)))))) (q (q (q (q (q (w 0x151c2a480710a72 0x3c409a80f503f6 0x2efc6eb8baf16aa 0x5ec2a182fd05f6) (w 0x7e41389650eae 0x1152078c11b0ab1 0x42c07f884d0b36 0x2a4c5d7875309e6)) (q (w 0xf3c07887ff11ee 0x1ddc033803b0e12 0x209c15e805511c2 0xabc12c82a11116) (w 0x152441d8547110a 0x7c2df819703f6 0x25943ab817b0a86 0x256446484a6803f))) (q (q (w 0x1b7430a86810202 0x310c5e585c90dbe 0x19c2a48bb5095a 0x115c16e82bd00aa) (w 0x5c0e540f18076 0x12b2080c01501ff 0x40409b80730776 0x1cc078801e80e7)) (q (w 0xab4157833711c2 0xc5c2cd89ad1832 0x65c279810b171a 0x9640b18c45053a) (w 0x2a4c13e896504a6 0x178200fca3b0afa 0x30b403780371576 0x1dec60b8b3103a6)))) (q (q (q (w 0x94c12c801f0eae 0x306a00fc27d12ca 0x1b4006827d04a6 0xcec6af407384b2) (w 0x359a078c5bf09ee 0x8564708259070e 0x176404380ed0279 0x35fc0ee81db0572)) (q (w 0x2e32014c2e70052 0xa61298029185a 0x1b4c25c8c2d0639 0x243467040878216) (w 0x285c3bb40ed8616 0x76e3b787630ee2 0xc5a16ec20b1341 0xbee5aa81fb055a))) (q (q (w 0x14d219ec63905f1 0x37021d5c48b05ce 0x44402b8def0a82 0x1d243fa86ff1086) (w 0x79411a838718ee 0xc4067845b002a 0x17642a180b301aa 0x14cc17381b104e2)) (q (w 0x8d6515896502c6 0x96411a81590ead 0x9f44b2821504a6 0x28b211ac53f188e) (w 0x17e402343bb932a 0x3a40ad84a7072e 0xa2c14386090d02 0x2acc36f86dd0152))))) (q (q (q (q (w 0xb4c2e48aaf17a2 0x1c9c429874908e2 0x1fd443e879510be 0x13b407083bb070e) (w 0x15f41bf80150386 0x306468e8d090b7a 0x311c012800d0b7a 0x16fc27787570362)) (q (w 0x150c12c8253046a 0x2a610a827d12ca 0x1d2437f82d31565 0x30ea074c7f510fa) (w 0x26e2de8d1d0136 0x9c423e85d1138d 0x2f2401d807308aa 0xee10a80d5001a))) (q (q (w 0xe6c0ec89b50ead 0x94c06a8bc90076 0x9f44b28215001a 0x70e21484128077) (w 0xec2de85bf155a 0x854006827d04b2 0x65c078403b802a 0x16fc03981fb046b)) (q (w 0x6dc054828104fa 0xea459f4073842a 0x33c2ec80f90572 0x8540708ac3091e) (w 0x9f408583190152 0x1241ea84b4872f 0x33c53f80f900a2 0x259427980e1001a)))) (q (q (q (w 0xe5c2df80f10216 0xc64054821504b2 0x2594043827d0216 0x345c249405184fa) (w 0x152a043c96501f2 0x34f43a443979586 0xe1c63b88430eda 0xb866e08b3905c2)) (q (w 0xe6e0548dfd0075 0x1d5a1ddc08905c1 0xe6c575852b019a 0x16442df800d0bb2) (w 0x8544b282530b7a 0x6ec04040cd84fa 0x65c0ce83ba8103 0x37bc423439b8b7e))) (q (q (w 0x20f21ddc77110fe 0x1ad43b388551bde 0x1ad43b343bb8776 0xeee1dd80650ee2) (w 0x94c3ab89490051 0x20ac00b827d048a 0x1d5c0f281fd0776 0xc424b83a10736)) (q (w 0xae4059803701aa 0x16fc26f859100a2 0x16f42e6808108b6 0x79c1cb80cd12ca) (w 0x94c13e80a90076 0xb82014c259042a 0x6741a2847d074e 0xacc138819709e6)))))))) (q (q (q (q (q (q (q (w 0x173404080290072 0x16f42df8591019a 0x8540068259072e 0xec0f3827d12ca) (w 0x306421940298152 0x16fc27983510b7a 0x964014825304fa 0xa413e80a901e2)) (q (w 0x1fe469a830a8053 0x259c329855103cb 0x177a122c6111136 0x20d441d87eb0246) (w 0x20a2091c2451a4a 0x20ec05d8d69156e 0x9160818d250e82 0x194c0f28a190aa9))) (q (q (w 0x914308889b12ce 0x82c3ff41238246 0xf0c05741e59116 0x184433a84ad0866) (w 0x2d3441a40af9a4a 0x16fc26f8123015e 0x12b2057c5bd1832 0x2a418b8c2d07aa)) (q (w 0x30ec19f8d1d12ca 0x9f412c80290b7a 0x2adc61184bc8247 0x177c28984090376) (w 0x1ccc3bb82d30416 0xec05787710eba 0x347460c80510152 0x94c10a80290b7a)))) (q (q (q (w 0x27a4091827d04b2 0x2a413e85bd1876 0x2be06680518052 0x16f42e680810a95) (w 0xa402880af091e 0x9f4054821504b2 0x152a014c03b03ce 0x70c2de4051956a)) (q (w 0x2bc0068aac815f 0x79c0148d1f00a2 0x96410a80a90076 0x1fd2014c27d0b7e) (w 0x226c1c386530d7e 0x2e7c3b3403b9a4a 0x34944a283b480a3 0x1d9410580ec819b))) (q (q (w 0x1dc43b3875d0eee 0x91659e87ee8247 0x1240ce81970109 0x49c09780cf1856) (w 0x215a170c4cb0216 0x4ba1cbc8c917d6 0x25a2042c10b010a 0x12ba1cdc0d5019e)) (q (w 0x2141d0c5bd1a3a 0x42c2df819d032e 0x6c43ab80330072 0x94c13e8965042a) (w 0x21404380e0810b 0xacc0d880330eae 0x259410a800d04a6 0xce13e810b0632))))) (q (q (q (q (w 0xae4067891f024d 0xe82042c10b001a 0x12404d408784fa 0x21c093812f019e) (w 0x85418c8033010a 0x42c13e89650052 0x4bc03482e08067 0x85413e85bf010e)) (q (w 0xcc156810b0052 0x21417480e0810b 0xce08583670066 0x16f425b8c19136d) (w 0x7c17d80290202 0xa0410a800d12ca 0x216129827d04b2 0x16fc0428235062d))) (q (q (w 0x16fa042c27d0152 0x3542ec84451752 0x9c46bf8d090ada 0x377416f8b8d12ca) (w 0x11e45174087971a 0x30b4043826b1242 0xbec04282df171a 0xa041298259003e)) (q (w 0xa40548215001a 0x28200fc27d12ca 0x13cc1af827111b2 0x12dc25685cd1242) (w 0x30dc48f85bf05f2 0x2164b2800d0b7a 0x13cc1af808f04e1 0x2afa043c9651872)))) (q (q (q (w 0x72c1c3876d1176 0x1db406986fe811f 0x2cc15c81a1070e 0x6741d389ef011e) (w 0x21c5d48345032e 0x25940068549002a 0x116c2de85910b7e 0x23e06a832a810f)) (q (w 0x2ec05980f90e91 0x2fe4429839d027e 0x2443b688430dfe 0xe1c46d81970752) (w 0x2a9c5d483450772 0x540068949145e 0x176404785130a92 0x16f42df8591010e))) (q (q (w 0x7c042803312ca 0x964129827d0152 0x1bfa042c2150052 0xe1c3fa876d1566) (w 0xdec021804d010f 0x16fc31c84f3068a 0x152400a82bd001a 0xab4157896504e2)) (q (w 0x2a4014801f010a 0x21612c827d042a 0x54043c2bd010d 0xe4034806d0572) (w 0x85412c8085006e 0x21a036c01f0052 0x3a2042c06904b2 0x2141c3876d0136)))))) (q (q (q (q (q (w 0x85401b802f00d2 0x96400f801504fa 0xbe03680730052 0x290402183811085) (w 0x18740ad80490342 0xb3c16880b30dfe 0x40c1ec80610e92 0x1854528807d0616)) (q (w 0x1544362865d0c6e 0x1e5442f820b0a2a 0x1fd443e876d1022 0x5fc1c388db18ee) (w 0x137c019821501e2 0x7c00a827d0b7e 0x1cc014854504b2 0x7e01780a900da))) (q (q (w 0x2efa014c04b0115 0x3fa017c18b03ea 0x2ce44af40338c26 0x1b61ab803c80c3) (w 0x1d8a039c13317ad 0xa040fd805505de 0x4943b140858492 0x171c36f86151646)) (q (w 0x1b2c04285bd0afa 0xaf40ea85471ad2 0x25cc41d87410216 0x2ef4274831d062e) (w 0x414b8169043e 0x162c1c340858fa2 0x5ec2de883118ba 0x21e0428001052e)))) (q (q (q (w 0xa5c4b283f516a9 0x22e0008ba71006 0x232466689c91051 0x4d407a87631056) (w 0x20ec17e813101d6 0x37a4309810b0fa2 0x22c18e831719ee 0x414b8085010e)) (q (w 0xa5c0a340858a92 0x64402940878002 0x414b8a350117 0x1d9a050c2810137) (w 0x2a642b889512be 0xc746f481d904a9 0xa5c2d38b671626 0x264c59540e9974e))) (q (q (w 0x72a075c7d5057a 0x8dc11880f584aa 0x183448b80eb15b2 0x2f9c3ea874513f6) (w 0x3a408581370262 0x5c14b85a700ea 0x3ae0008ba70492 0x1d9a07cc5870f65)) (q (w 0x3fe42a81a701a6 0x42c00b87d50df2 0x177a080cad903fa 0x1dc42048733059a) (w 0x1d2c0d380d2824b 0x42c0928ccb0dca 0x184426a8d46824b 0x145402b810712be))))) (q (q (q (q (w 0x1f6c3ee86ed0eb6 0x49608581250fbe 0x6f438480d30eed 0x414b8124824f) (w 0x49609381350492 0x2efc2a280f90202 0xa5c56c81fd1b4a 0x2840758001174e)) (q (w 0x40a07cc10b002a 0x25dc5728ba102da 0x42c1248125187e 0x414b8613026a) (w 0x225407f41018a8a 0x4043ea86f910ae 0x42c07c8de90a8a 0x45d38017052e))) (q (q (w 0x3e600a80a101d6 0x3e407fc29d1511 0x414b80a101d6 0x62c54440a1802a) (w 0x13c441d40eb863a 0x7bc0b88bbf0c26 0x183430889170c66 0x1d043b18b391b06)) (q (w 0x414b810b026a 0x36ac00b882b0fa2 0x3fc04280150142 0x9240008085052e) (w 0x2ce42948d8281f3 0xaf43a087631686 0xc7418b810b026a 0x3e207fc7d1052e)))) (q (q (q (w 0x412480ff1b4a 0x5405080171056 0x1843b140f9810a 0x5c4075810b00c3) (w 0xa5c6d580f9174e 0x21400a80a10002 0x7642d78c5c81d7 0x4dc589831d16ce)) (q (w 0x5c050882b01d6 0x414b8085002a 0x42c6d58060810b 0x2e9c1248cca80c3) (w 0x2ef40f18c5c8143 0x33dc18c40eb852e 0x150404240f98522 0x214515800081ff))) (q (q (w 0x16ec1198c5c8203 0xa5c4818b13063a 0x13c41248a34824b 0x2ce46c1860d122e) (w 0x4d43a087470ec6 0xa5c092810b026e 0x214080883b0002 0x143407f87d1002a)) (q (w 0x338207fc01501fe 0x1b5c153867d0ac6 0x32430689171286 0x3fa080c46111aa) (w 0x51a042c0850a86 0x3fe5ed82530522 0x15240008c2101d5 0x72a075c08505be))))))) (q (q (q (q (q (q (w 0x5c14b8ad91826 0x5404282df0002 0x377407840eb81d6 0x3c614b8ad90a4e) (w 0x214400f808b0505 0xa5c2b480f105b6 0x5400b85450002 0x3ac00a80171056)) (q (w 0x7cc5f2408b810a 0x305c00f828302f6 0xa5c4b2808b01d7 0x3aa045c0850002) (w 0x4075c29712ca 0x7c5d34125810a 0x5b600f8000827f 0xb7c576417f810a))) (q (q (w 0x1842a2856904f6 0x49400a817f0c42 0x22c1b38137052e 0x214000813f02e2) (w 0x18412c833480c3 0x2140008297027e 0x2f8449c814680c3 0x7c6228be505b2)) (q (w 0xa5c4b2813f180a 0x1860008061010a 0x35fc2ad85b7134d 0x28d42ba8c2f03ae) (w 0x2e92042c25902c6 0xb9c0ec855b0b6e 0x58c51a808503c2 0x156a042c2590aea)))) (q (q (q (w 0xa640cd8ba50b9e 0x2e4a045c5750326 0x6442ad85cf0a7a 0x31740458acd028e) (w 0x14fc030808504f6 0x26ec2ba854304ae 0x20bc12c8b330db2 0x62042c5411006)) (q (w 0x14cc2ec8b110896 0x57a045c9dd05ce 0x4962a088030832 0xaf41728dd112d9) (w 0x20ec38e812d024a 0x58c51a82850116 0x1fac042882b0a86 0x15d42be80610a82))) (q (q (w 0x37aa042c2591666 0x95c0428c5d02b2 0x1dda042c5410a86 0x4143b2873301ee) (w 0x22e32986551136 0x1ffc08280f70c19 0xc243ae873b0fda 0xcb44ee408b8116)) (q (w 0x30bc092c14b029e 0x48c54a8766828f 0x352c41441238eba 0x444081860d01ee) (w 0x1fac3a0883b0ec6 0xb9468580b3057a 0x1840b482e704b2 0x48c55f89868223))))) (q (q (q (q (w 0xf0c46382f90736 0xdc218808b0782 0x3840af80d5007e 0x1b64142832d0afa) (w 0x1b2c51a89dd0aea 0x4442a48545002a 0x2cc0b58163057a 0xb9c12c82e51a16)) (q (w 0x5f2045c06102d2 0x9dc67b820116c6 0x1514246411182ca 0x48e00d86cb002a) (w 0x1be43b38d130fdd 0xf0446382f913de 0x63428880150a96 0x10c426785cf012a))) (q (q (w 0x48c4ee8575017a 0xdc17f80e1040a 0x18400680cf007e 0x444042808b057a) (w 0x2f615880b304b2 0x152408b842b0029 0x19fc33387890e22 0x18405980bd0f06)) (q (w 0x262205ec2bd010a 0x5c45668299012a 0x1bba091c97b073e 0x1b4c091875d01a6) (w 0xf0446382f913de 0x1b642678d270862 0x542a589dd0aea 0x3450581b70d96)))) (q (q (q (w 0x68409280390082 0xaf403080bd1386 0x96408880850116 0x22e20c81468073) (w 0x13cc10740398072 0xcec2c881a2817b 0x48e00f82828223 0x1c1a047c08f18d1)) (q (w 0x161c2b9412580b2 0x5fe2a18256828f 0x1d72088c3430221 0x25341df419380c2) (w 0x2fe23480be832f 0x2520cdc33b0b69 0x58c014419d8a86 0x3a61b380e88053))) (q (q (w 0x2ab20d1cc9d15bd 0x24dc54b41b198f2 0x78e19d826083ab 0x26b20fac1430c2d) (w 0x31e404e420f993a 0x2065618080813b 0x44210ac4c7061d 0x169c0104111866e)) (q (w 0x78e1a181e28043 0x472077c11b01dd 0x2294082411d80b6 0x34a118c0570412) (w 0x3540e642358412 0x2ae0558106839b 0xba11bc115195d 0xbe0b28001052e)))))) (q (q (q (q (q (w 0x94e000829718d5 0x2f6c14b8613177d 0x64451842578002 0xbc4129825704c3) (w 0x94c309818084af 0x6060008297177a 0xc740ec85af04a5 0xa740008b13052e)) (q (w 0xa6c4a9426b8002 0x2ed41b1820f09ee 0xa5c2df8061075a 0x116c537427b8002) (w 0x1db4256841f14ca 0xa4643e86ff12c2 0x7d4316824b0bc5 0xa9c0a1802d0352))) (q (q (w 0x145456c82bd0552 0x7f410c8213098a 0x245c4b38b3b0a9e 0x251c30686110696) (w 0x45328a5d1aba 0x18408e8059079e 0x31944f98386805b 0x12b20a1c1350166)) (q (w 0xe1c1a388930032 0xeb41e78143128e 0xa5c2df810b00c2 0x32441c341438002) (w 0x12b452781a996f6 0x50c37287090142 0x9ec14882970b7e 0x4dc09a8a3b0afa)))) (q (q (q (w 0x184000826b0216 0x29142a384088143 0x474256801508b6 0x2845f38be90eee) (w 0xa5c2df84df0942 0x28ec2be827b0522 0x9ac0858137026a 0xa8a050c0610002)) (q (w 0x14c13d84ad0352 0x414b85a7165a 0xeb41358135026e 0x1f3c3ed814380c2) (w 0x50c43b40a18142 0x94a050c0a11036 0x45d18ad905b2 0x407580f08287))) (q (q (w 0x9840a140eb8142 0x28409180eb0622 0x286000829704d6 0x2b645ed8b8d04ad) (w 0x3ae00080a1052e 0x37241298bbd0299 0x414b8613005e 0x94c5de8a12805f)) (q (w 0x48c2de818b0b26 0x28414b80eb005e 0xcc00a40a18002 0x60400082970142) (w 0x414b8bdb171a 0x2d2017c02f0067 0x152c25e8081089a 0x2aec61781dd14c6))))) (q (q (q (q (w 0x7dc07f8d7f04a6 0xbc09182df0316 0x2cb403083ad0066 0xbe00082970b4e) (w 0x28400a80170f21 0xa5c1fa89728067 0x2d6000813f005e 0x409f81c115b1)) (q (w 0x3fe10f8b7881d7 0x2b6c03881310d1d 0x3fc18e80eb0216 0x19fc36083cb0a2a) (w 0x31a43c8891b0efe 0x4fc05a829b0a8e 0x414b8061075a 0x1c601980a1005e))) (q (q (w 0xf2c05ac51515b5 0x19fc360877f0d1e 0x247408587911236 0xa6c12984e9182e) (w 0xbc000829700c2 0xcc050807102f6 0x524199820e81d7 0xbc0758aed0b2a)) (q (w 0x1c400082970b7a 0x20f2019c0330a8e 0xb405980c913e6 0x215c017885d09be) (w 0x32452c402d8142 0x1c61d6883d18de 0x1d9c1c3802d1525 0x437c87d510a6)))) (q (q (q (w 0x120c53b402d8142 0x2f1c0cb8b55068a 0xa6c2088b231602 0x414b85a7165a) (w 0x1b2c019800d0142 0x7f42e189a081d7 0x1d241758727062e 0x25cc1c3887d016a)) (q (w 0x2324000829701d6 0xb400b8015075a 0x3fe0308059005e 0x21d409fc0eb070d) (w 0xb400b801501fe 0xb400b80150a8e 0x18420d867881ff 0x137c50b884c829b))) (q (q (w 0x9746b985bf06e2 0x184444d89670d22 0x4640a68b4b020e 0xb4000829701fe) (w 0x3fe0308059005e 0x211c1808119056d 0x3fc030802d075a 0xe1c08c80ea8303)) (q (w 0x3fc43b81810317 0x3fe0168017002a 0xb400b813f0029 0x5c00a85470dfe) (w 0x333437b413f805a 0x232407f8709027e 0xbc0168061075a 0x1dbc2698b6c81ff))))))))) (q (q (q (q (q (q (q (q (w 0x24fc4b3811903b6 0x1d9425386910d2a 0xbc03083ad173e 0x5c0c58014827f) (w 0x3fc3b6813f0eda 0x1841d6802d1192 0x1f741b887d281ff 0x53408c80eb1696)) (q (w 0xb400b8015070e 0x1bb402c87db0fbe 0xb607f875b00c2 0x5400b8b390151) (w 0x5c40508061075a 0x414b802d0246 0x5ec0f982528153 0xb409180a9182e))) (q (q (w 0x20f2016c001052e 0x2cc06a860d01ee 0x7c2a58a0b1a4a 0x21745f3874515da) (w 0x3c400b8165057a 0x1841d6801502fa 0x48c03a8033005e 0xd9c09880a1052e)) (q (w 0x50a054c02d0002 0x48c054817b0456 0x2a60168001052e 0x94c02584151525) (w 0x19c2de817b04ee 0xa5c1158ad90066 0xbf2025c02d0002 0x12c67b81fb035e)))) (q (q (q (w 0x19c56c831d0262 0xbc00082970456 0xce054802d0066 0x4c45f38ccb0e89) (w 0x45d380e90492 0x24b2025c7d500ea 0x284c0b281631bae 0x5c42e804b02fa)) (q (w 0xb40548033002a 0xb601780a10002 0x94a017c1f71425 0x76401780f9053a) (w 0xb40858b13063a 0xdfa016c001052e 0xbe000802d03ce 0x52019c5430059))) (q (q (w 0xb2017c033005e 0x59c3ea404b8a7e 0x26c12488550ece 0x2b6415e81e700c2) (w 0xbc0b880170002 0x3d4043404b8096 0x8e40f382970b4e 0x4025802d0466)) (q (w 0x8e412a404b802e 0x414b85a70466 0x34943b3409b805a 0x42c4c986470be2) (w 0x26c56c831d057a 0x1f5414b8ba70492 0x5c0258001005e 0xbe00b81cb00c2))))) (q (q (q (q (w 0xbc025c53f10a9 0xb463f802d002e 0xb41168086802f 0x414083f4805f) (w 0xb411c823304a6 0x274256402f805e 0xeb42ad84ed010f 0xa5c03085a7165a)) (q (w 0x4d40b682fd03c2 0xbc56c8a2b04de 0x4016801704d6 0x5c2ab85be802f) (w 0x5e0168001052e 0x14c277837504a5 0xa5c0178ad9005a 0xcc51a402d8002))) (q (q (w 0xa5c00b802d02c6 0xbcc46b40018002 0x3243e84017858a 0x2fea016c7631052) (w 0x2ee4426402f8192 0x18343558bfc8067 0x33740f08a4a80a7 0x1dc410d86e680c3)) (q (w 0x32643b3409b8eba 0x2a6230883a8143 0x3a63b880651069 0x253c39c82d30fc9) (w 0x2a6054882881d7 0x3c663c858f0865 0x1faa07ac2c51405 0x1f7a07bc7f90796)))) (q (q (q (w 0x53c2bd40f98796 0x230c208838511c2 0x12a41e38cb481ff 0x1c0fa4119894a) (w 0xa3c3ba40078c76 0xd5407341318e1a 0x10640df8c2e81cf 0x259c35b8306826b)) (q (w 0x4fe36f86db0cba 0x25ea0a1c1b50b95 0x1b9c0d382090d46 0x1545f681c9002a) (w 0x172407e8776829b 0x9440a982630eea 0x92404980090c7a 0x190c36b82a50552))) (q (q (w 0xe7c32986550026 0x69c104830b12f6 0x1dbc2ae87550ebe 0x1ddc2a086288013) (w 0x1dac4d1892114fe 0x123c3bb40fd8ec2 0x151400482c50272 0x7245f686e7002a)) (q (w 0xe43ad80010eba 0x199c012845b075a 0x184c3bb40098216 0x23346b68ae9050a) (w 0xe40c9875b0416 0xdac220868b0cba 0x224c1e084010eca 0x5422d83ad0866)))))) (q (q (q (q (q (w 0x42c2a087710a92 0xe407e41538966 0x151400a8153069e 0x1dac17c83ad0a92) (w 0x3ac0a640fd8ec2 0x401c875d0eb6 0x15140a6c76f075a 0x268c00c8a7f1242)) (q (w 0x3f20a9c76b0ec2 0x12ca0b3cd6d0336 0x59c0a983df0012 0x42c5e8875c8013) (w 0x12cc142857d0002 0x1ccc6b685bf0b72 0x11ec3bb8c931922 0x2400c84791346))) (q (q (w 0x2622d87610ed6 0x15e400c814d01f9 0x24844d1853f0d96 0x2e5c3b5876114fe) (w 0x176207ecb970012 0x2a9a0a6c1d903ba 0x5ac63c892106be 0x7640ee8b73090e)) (q (w 0x27c20a9c14d08f2 0x1fd43b6830d0d06 0x59e1c38dc10e92 0x1fd43b689510075) (w 0x541c38dc111b6 0x14fc5d685470102 0x5b623c848b091e 0x116c0b6816718ed)))) (q (q (q (w 0xc4c23c8c63091e 0xa141a784b30216 0x2a9c2df892106ba 0x7f45b9815318f2) (w 0x74c0ec81dd02d6 0x5360a68479090e 0x1f4c05d8c870e71 0x161c4e9415398ca)) (q (w 0x5b608d83f682cf 0xce419d825b0ba5 0x62e1e782228303 0x75c0c9c01f0569) (w 0xd420cdc2e70bb2 0x60425684330772 0x278c0b4819b0d9a 0x75c15a853315d6))) (q (q (w 0x3c20c0c2e70bb2 0x11e4243841302d6 0x2045d640f18302 0xb9c1d5852d0366) (w 0x64a040c18108f2 0x5a42cb854b035a 0x64e078808105ce 0x7ea06cc0d90571)) (q (w 0xdc15a854b0502 0x7740eb80d90572 0x11e404080f10326 0x2061738181091e) (w 0x121c49089bb1189 0x1a9c299814d18f2 0xb9c0b581810102 0x1292040c2e70116))))) (q (q (q (q (w 0xc2c18484a701ce 0x226c30386530d22 0x1eb206cc2c30c1a 0xe5428040e78aba) (w 0x9cc1b240f1871e 0x33743098167193a 0x59e08d8230829b 0xaa20b5c49119cd)) (q (w 0x362c2de418194b6 0x1840a641938b12 0x8ec2a2887480c3 0x12cc085854110ee) (w 0x204c23a845b05f2 0x11e443e82d310c2 0x1db20a6c47b0e92 0x1f4329889b1a4a))) (q (q (w 0x1d2443e84b30216 0xd8c64989bc80fb 0x11ec23c847500fa 0x204c4d1814d1062) (w 0x42c2d8407d90c2 0x1f443b890509da 0x268c43e874905a6 0x2184409847908f6)) (q (w 0x15c528407d88b6 0x66e1428122829b 0x35320d4ccf115cd 0x6be186830903fa) (w 0x237a0d9c00101c1 0x1d720dac8cd11fa 0x2b9a0dfc771141a 0x12b41cb41c191fa)))) (q (q (q (w 0x10340c941c98786 0x10346f94193868a 0x75e4dd83ef03a7 0x37ca0e9c33b03a5) (w 0x283437141d98baa 0x1b04013878283b7 0x246c33f86650ca2 0x7861748c2e83bb)) (q (w 0x212a0f9c133197d 0x2c8c04b8839005e 0x97c0c3863b0a92 0xc240d289850492) (w 0x194c15482a70616 0x183444d89171286 0x1b2c3fe888d10da 0x220c15080010eea))) (q (q (w 0x12fc3ba855d0206 0x20e40f9812483eb 0x1d440ce854910b6 0x1ff443788230586) (w 0x139c52b41258002 0x1d444258411081e 0x7de05980b90192 0x176438385130315)) (q (w 0x22244b3848f03e6 0x150c308885b1072 0x494082819d0a92 0xaf43ba886f1046) (w 0xb1444882c30ea2 0x7dc0fa80010ffa 0x12ca092c7750d96 0x2a2a0c5c4af052a))))))) (q (q (q (q (q (q (w 0x676299855b0b6e 0x114c1b5845b1281 0x34ec22741f588b2 0x1ba444d836b0d22) (w 0x7d60fa80b3020a 0x7ea0fbc3951195 0x45406e42138342 0x866000878281bb)) (q (w 0x1b8a10fc5a10e5d 0x10340ec422383e6 0x26542568b930457 0x1c6c3928387045b) (w 0x409c42338e4e 0x8e600c847b00ea 0x1c4c38b8d3f1a49 0x8e43718543026e))) (q (q (w 0x11ec385810b0e3a 0x16fc142870d0032 0x27427687ad120a 0x260439887250466) (w 0x150400c41378a82 0x1c9409b822d08f2 0x286209bc3150e36 0xc0c3858555091e)) (q (w 0x1c5c09b872b0586 0x38408d82228467 0x1c3438b871b0e4a 0x1c34454871e8447) (w 0x8e644d82230e2a 0x1ebc4d18a8d0205 0x1c9444d82390822 0x88c18a870d0e36)))) (q (q (q (w 0x8cc270872e8473 0xc3439882850c26 0x194c35d8ae90d7e 0x1c5438b820b0472) (w 0x4dc39583150446 0x2a3c57342338e4e 0x8cc2244239858a 0x92e13e85be8467)) (q (w 0x27400c8c911646 0xf0c1f581da84a3 0x76e03084ad0e62 0x151c39486cb04a2) (w 0x8cc38e8d25002a 0x226c2d0872f03c6 0x1c3438b871b0e4a 0x4dc39582230e2a))) (q (q (w 0x76a128c3150e4e 0x1cac38d872503c6 0xc5438a8717026e 0x76e393821f0446) (w 0xfac162816d0dc5 0x78c03084ad0e62 0x3fc38f80c91302 0x1c6c39281db0e52)) (q (w 0x1c3438b81370e56 0x8cc38e83150e2a 0x1604212858483b7 0x2b9c2e480b901ca) (w 0x1cc438580eb15d2 0x641a9847908f6 0x8cc0ed845b013a 0x94432986050daa))))) (q (q (q (q (w 0x1c5418a855d0446 0x1c9439187190e1e 0x1c3438b81370e56 0x1afc27c8728813b) (w 0x226c36b86531336 0x11ec07081030c1a 0x1c3438b81370e56 0xeb401c40e588b6)) (q (w 0x27407281db8032 0x76a072c3150e62 0x1c4210fc09d08f6 0x33400a8259039a) (w 0xd1c1a7836b0e3a 0x1c7c44989a3133e 0x1c9438580e10176 0x2cc04e870d0e36))) (q (q (w 0x2ee0728315043e 0x2ec169821f0e15 0x2ee18a87310e2e 0x2ec23c81db0629) (w 0x142c59f40bb813a 0xba40f085d90a5e 0x96410283eb0272 0x27409b871b0e4a)) (q (w 0x39605d84af095a 0x14bc29d8ac30e21 0xfac09c82e90bb2 0x12b409b871b0e4a) (w 0x27404080bb095e 0x76c31c84be83b7 0xfaa072c0e5026e 0x1c6c39283e50456)))) (q (q (q (w 0x35a0edc0bb095a 0x1c9c0a6811d0cf2 0x1b8c02c85470e26 0x4dc395870d03b6) (w 0xe4257810b0786 0x35e04e80bb095a 0xdac1b88c290e3d 0x4e410d805915ae)) (q (w 0x1ca428a81db0dc6 0x4dc395803901ae 0x1cc404e870d0e2e 0x39425683c3095e) (w 0x33e204ec3150176 0x4fc32c85c712ce 0x117c49a40bb8616 0x2a5439040d788ba))) (q (q (w 0x4de591801081cb 0xd0209fc2470021 0x7146c1414d8912 0x7862bd801083b7) (w 0x34e106811501a5 0x87e19683331be5 0x88e163824d054d 0x8ae00c8c911345)) (q (w 0xe1a119c5750021 0x6340a242478072 0x1ae443780cf097e 0x4a40df414586ee) (w 0x1d743bb86e70eb6 0x45c37141bf8e1a 0x46c386424d8dce 0xa9a094c24d0252)))))) (q (q (q (q (q (w 0x1142126c0c9058a 0x1dd2128c38115a6 0x104400842539756 0x95e2b9801084ab) (w 0x104a12dc5770021 0x161c008425d8aba 0x98e206801084c3 0x42135c56f0021)) (q (w 0x267c008425984b2 0x9de4ee801084df 0x4213dca570021 0x294c00842919496) (w 0xa5e23b8010852b 0x4214dc55d154d 0x224c008429d8db2 0xa8e2ae8ac68543))) (q (q (w 0x42156caf30021 0x157451742af95f6 0x83e2ae820e8563 0x2d6a0d1c55d0345) (w 0x157457642b38aba 0xb1e5af8010856f 0x42166c93b0021 0x272c00842d39682)) (q (w 0xb6e617801085b3 0x4216fcacd0021 0x329400842e196e6 0xbbe4f9801085d7) (w 0x42178ccdd0021 0x290c00842f38c26 0xbf6512801085f7 0x3702183c55d097d)))) (q (q (q (w 0x1574201430f8aba 0x78e0f180108623 0x42102c2050021 0x63400843138b1a) (w 0x6600c8010831b 0x4218ac4190021 0x51c00843179386 0x8061008010828f)) (q (w 0x420dcc1b90021 0x15740e5417f82fe 0xe601c80108397 0x2ba042c0850021) (w 0x22c00840af8aba 0xee2ae803a8117 0x420e1c55d0385 0xd9400840098012))) (q (q (w 0x3fe07f80108633 0x4209ac1350021 0x5c008431d93ae 0x5ae0b58010802f) (w 0x42092c1250021 0x18400841d783ae 0xcae538801080c3 0x42199c3db0021)) (q (w 0x8b400841d383a6 0x64e0c98010845b 0x1f7a008c22b0021 0x29343fb40cb8196) (w 0x8ae3f6875d0f96 0x2a19ac2550711 0x1bca110c2270442 0x2fc39d422795fa))))) (q (q (q (q (w 0x154205fc7f70fd6 0x392036c55300da 0x1b5c2e340e5825a 0x11ec00c412d8caa) (w 0x2a7a1a0c22d066f 0xd3e276834387e6 0x19620cac1950865 0xd5635f820b1a8e)) (q (w 0xd7607589a50ffd 0x19741b1c6d50471 0xd9e22d835a86cb 0xdd6493847b1251) (w 0xbe425685410011 0x1db42d188ab065a 0xa142de813086ef 0x2a444ce877486ff))) (q (q (w 0x4a404d837f0b3e 0x1dc425683c307ca 0x98c2148427132a 0x26e000875d06ee) (w 0x129a1bbcb8704c5 0x9f4166437f962a 0x9c3bb838785e6 0x2543658549002a)) (q (w 0x43ae875f0ed2 0xe263b785410ee2 0x2541c7c6cb070d 0xe243ad41bf837e) (w 0x10401f825d062e 0x12e43b383810706 0x199c1bb80010136 0x401c81be8713)))) (q (q (q (w 0x15142d1876f117a 0x150404d87670eda 0x231c1e0409b875a 0xddc1c4809b00d2) (w 0x22ac19684310cce 0x10a411e83068137 0xf0446383e104c6 0x6fe455832d0a82)) (q (w 0x19fc48d820b15d1 0x1ae43bf85410632 0x168c2d086530072 0x19ac08b81071136) (w 0x1e0c0af81610e22 0x154034806b02ba 0x419683ad037e 0x14540d5406b9156))) (q (q (w 0x179426a861f0aa2 0x50457487d70fb6 0x5862a281268283 0x380446e8545113d) (w 0x71c0a0816105e6 0xa1413280250306 0x1afc037895f0106 0x259c0f38999119a)) (q (w 0x226c32986110c66 0x1fda037c055020e 0x1f2c38b86ef046e 0x4a403741618fda) (w 0x444b854502c2 0x15041d68039002a 0xa14179888a80df 0x23d44aa816f058a)))))))) (q (q (q (q (q (w 0x1bc3fc85a90fbe 0x400a89ef00aa 0x9541d680390a82 0x1be04d806b0a92) (w 0x1f6c2a281a718e9 0x25540cd81ab8b46 0x5c42d183070fea 0x66e000895f0106)) (q (w 0x22ac08587b9025d 0x544f7806f0336 0x419685410a92 0x1be02a809b00d6) (w 0xcec18385410479 0x1be037842904c6 0x1e0c00783e918d1 0xe406d400f8002))) (q (q (w 0x23c0d540db84ba 0xffa047c32d04aa 0x409c80db095e 0x2ec42eb812681b7) (w 0x36c0678da10282 0x44f783ad011e 0x20f2047c129004a 0x112c253844305f2)) (q (w 0x2cc047845b084e 0xa0c03d80450086 0x259c2fe86530d22 0x6840b881831286) (w 0x226c15e8265038e 0x8d4687860d0c22 0x10041ec80571566 0x3c00089ef0786)))) (q (q (q (w 0x22ac1428129065a 0xa0c0918bb08087 0x16f461c85bf149e 0x10c371828f0e0e) (w 0x226c1de4043850a 0x168c329803904aa 0x10c564830d0dfe 0x27bc04d83ad0252)) (q (w 0x91c3e540438002 0x1fd43fb80d3034e 0x10c3fc87170dde 0xf042a48545002a) (w 0xeb4035806f0a82 0x582021c09b0002 0x11600087f5048e 0x16f470081a7113d))) (q (q (w 0x5c414182b91762 0x8d46878285057a 0x1e1a035cac91566 0x1bb41de806f8192) (w 0x1ac37f82470dee 0x10401f80450252 0x544f7800f0702 0xeb42a485450a82)) (q (w 0xdac0008401065a 0x11603788a8801f 0x3e021800f0135 0x226c3bf88a90f19) (w 0x168c329803904aa 0x150400a867f119a 0x1c4433581170a92 0x26c00083ad0f06))))) (q (q (q (q (w 0x14546b9406b850a 0xaf44b685c70212 0xc04039849501f6 0x1b5c08181cf1a62) (w 0x6bc32986551136 0x8cc05385370afa 0x8f2037c263059a 0x2c03782b10386)) (q (w 0x150414283f50532 0x1be45586cb0576 0x8c13a82b1058d 0x9040448199053e) (w 0x1f2a039c9a70a76 0x100403787ed008a 0x12e2037c2bb0002 0x1bc03dc10b0966))) (q (q (w 0x15041db86cb00e6 0x1a41b580010a92 0xd41c1838106f6 0x9f413f809b007e) (w 0x104021806b001e 0xda201ac04300d6 0x215c429872107fa 0x12b42e9885b0fde)) (q (w 0x70c05784270276 0x358a035c0010536 0x9ac05e406f8276 0x1d0a039c5bd0b7e) (w 0x194c0b78e010b3a 0x170444d8a7311e2 0x116c24e81cf02a6 0x4ec03784ad03e6)))) (q (w 0xe4131834500e6 0x4200832d00d6 0x1ec45583ad002a 0xfc2a48541076e) (w 0x41bd83810706 0xd400780430136 0x10c4196803518d2 0x1f))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,193),(2,36271648864107700828045351),(3,2312457168329683110406533138440232),(4,1080987620459036702),(5,1026919682631073931),(7,1728719),(8,70428341721281187001417842),(10,1425454),(11,309519467786282299260091490318),(12,121510666289266),(13,1859759),(14,1860030079967690783),(15,16711639219),(16,991329),(19,20771479611373918284407259527203119136),(20,6494033124651959435403),(21,37783101309046414865981457),(22,981897980947316763),(23,104576031409769848825667615),(25,9298212975317508284491),(28,12550291534),(29,475403735872219924167460651039),(30,297137347494716231541116469282),(34,3357676757270472687647),(37,132506184400992),(39,50180425894265383641185104880162127906),(40,1135030266030170142),(41,10588913037351588585514),(46,123616354638624696568184866),(48,139104932823154),(54,61146921975065661993044060364001869858),(56,37222805712219426084036016719066816529),(59,8412701688745696755869),(60,1860030078961049617),(62,75263934301259756441444399),(63,2312459644815663563120083462258719),(64,139103321940141),(65,1771099123350495289358),(66,132503701438542),(67,1026944424058929352),(69,12617998450),(70,12765709902292852555850),(72,554660008826812761434901012616),(74,16644964449),(76,15532527832722422530067),(78,15101067288),(80,1008919572671488015),(81,1445698913242963985),(84,9298140911124588765262),(85,34155733428288628478697486),(86,106692315775975040398090319),(88,8855085735304879136783),(90,309519165923789306921090285597),(91,9187564041576979693762),(93,309521583996838996413585424416),(95,4746593936584871744530098501935146),(101,8855301948774091194429),(102,2914918868504595922975),(107,117269494288334069109948482),(108,390660774542806199975480254115423709274138),(110,1288072926217838609),(111,11585361481450729627674),(112,12886179873),(114,123151812403233),(115,1135044011469906035),(116,1080977167783157775),(117,1135009371148263485),(118,309520072249192106574746091552),(119,4169319980766807187473),(120,1630361895557537869),(121,1414190210337841178),(122,37782916774043986778521632),(123,8855365002463449587776),(124,8855274878243026100282),(126,123709890822174),(127,1058466873409552498),(128,2535585955985303143781221217329166),(134,528181378281776867204016186337521666637856),(135,240188176272882659873069162527),(136,1139547609620979900),(137,8855419053355559501905),(140,8276094665860160089353458796740640),(142,4169432591649756012561),(144,1121530461728391362),(145,136901748523174),(146,74962034680529418040336416),(148,9664208929),(149,1139543211641249949),(150,1445724207648178236),(152,136343804387358),(154,8633923006042031358066),(155,124259512238194),(159,1032479775902164654429017956383),(161,37782916774041237999403034),(162,1116995523670524024),(163,1139547610090717298),(164,13020487818),(165,13020520586),(166,72846193360510444545245341),(167,1859722),(169,981886983817388059),(171,557105359801759038414996586510),(172,16712081577),(173,14905419600110310195234),(174,13020504202),(175,13020536970),(179,2398346971400487780369),(181,1139527816330846322),(182,34155069282443883503108113),(183,16644964464),(186,2089335797133173826439968242941962),(187,1324083581899038726),(188,1324114368224616454),(190,11678318759),(191,132503701987442),(192,37783211921946417352228890),(196,98967590600819),(197,8892357587952800907424),(198,76472970648192254911537266),(199,11678310537),(201,9187505481586006573170),(202,7748569347651166912652),(203,1053963273782313099),(206,626472924402940925382088851629),(207,1288115262180515872),(209,1135044010866090099),(212,37782289463144991978422303),(213,932347385164980267),(216,15638085838),(217,1277985),(218,279803768576604373966018437152),(220,842274297133490290),(222,9298212957725321977899),(224,13023964301730452537376),(226,1292566082363932698),(228,1080984870673580113),(229,15033327712),(230,986391134678147211),(233,14295875698),(234,9335115465721481019580),(235,72846193360503848281063538),(236,14094573774),(237,148570637919755583192276615182),(238,5111761502068322548096848942719008),(239,1053962164874338334),(240,124258908258418),(241,136905305530482),(242,9298239982621621100591),(244,16912449651),(249,1026944423119003793),(250,542281209391555010140188172302),(251,2515288693821595278891962281033762),(252,7362824205291480153206371719323709),(256,16376160370),(258,139102516559986),(263,9298280541412453318771),(265,792729752825872427),(266,57491484122092335728539755907505143818),(268,1130560),(270,2271877479334687806636249575604240),(271,1687747),(272,8412526042863006523531),(273,11585073224685896048666),(274,11584825526706189361181),(275,37782326473739374294351901),(276,12987070831177367224352),(277,777497074875311477968066723887),(278,8892357587952868016242),(279,279798327561762288056119066655),(280,19647258389713345988214801),(281,134155586650226),(284,940931153109499728499986358304),(285,309519165923766780676683456544),(286,136905574187208),(287,106390084321065885076414496),(289,873801694353678493),(290,8265006121920630620221),(293,16712007859),(294,94905288935630121780789279),(296,564566854351322172346376364171),(297,136345952133150),(298,14698569842),(299,134155586912370),(300,12550824050),(301,134154512908402),(302,119860996235379),(304,139104933027954),(307,13577853039091116417041),(310,517249969341432039186687935647780430217282),(311,120410080493682),(312,9335079424827686338699),(315,124258908332146),(316,9335174029561348718773),(317,9298276030116244635762),(328,1139547610761887858),(330,136903292002418),(331,123709756645490),(333,119860996128883),(334,124259109585010),(336,14698463346),(337,119860794826867),(342,16711590002),(343,842274297066356850),(344,119860660609139),(345,121510196109427),(347,76171514195235423082831987),(358,1139547610090455154),(361,134155586986098),(363,11806208973589243486237),(364,134155586723954),(365,103366643761266),(366,111225787599529898595065903),(367,102816686588018),(368,1139547610761625714),(373,138555109695602),(374,131953946124400),(375,128107802738802),(376,1139547609687883890),(377,139104932528242),(381,136904365744242),(382,1032495794575179479632694444058),(384,8855419042361449373723),(386,124807120396443),(387,2031731),(391,13825368142),(392,837770697506103411),(393,8080628781218931425394),(394,103366643507314),(395,102815746965618),(397,109412398870107956041179215),(398,1058466319492538482),(404,36574175444396339576037408),(405,1058466321505804402),(407,11142342363015744405542),(408,14499591248083033849922),(409,626468390451578597346249293938),(410,8634062628074497851506),(411,1013431426018943090),(414,626472924366137529569793138882),(416,72846193360502198208012402),(417,8892393620596902437009),(422,1468229558448218118),(423,9187564045973415370897),(424,13826064583),(426,34156139369243294849949728),(429,12987016787981905813536),(430,9298023806543120015419),(433,1020159315623764066093530308640),(434,1072180602567601174110311768096),(435,12987503185538090393632),(438,1116978473857425467),(441,57491443542417847953778846112267059206),(442,1013430325769355419),(444,199027308986435),(447,29319845736436971480891424),(451,139104932872306),(453,1558361475654434842),(455,139104932937842),(457,279807093454649707523289243680),(460,15200626076826045120544),(461,9298167922280885215325),(463,19647258394225192691089440),(465,34458075608697675058839570),(466,57124659855115241826549791),(474,12322780866295170981919),(489,12986944727088460570656),(501,8412728724089973784721),(502,8892357580805304238225),(504,554655172533148420566949134472),(508,72845455256518530608226440),(509,13577348635934797389872),(510,9298240005718076661856),(516,1080992561818869790),(528,792357796324581012256233742368),(541,297135835857880420980431011864),(548,1695790),(569,2515266406971510306941989988876316),(574,9335079443522806939842),(576,76472970792326687528386754),(585,9335079443521531822237),(588,120409610993820),(593,1715921489766907935),(600,106665178685611),(604,15033958433),(608,34154552733070276633559054),(612,68916815340722098231640220),(614,13577312604388730609711),(627,1139531116342124698),(629,13282196222757367775272),(634,31738103154494604124217358),(635,131957033337000),(636,1925166),(644,856725237389638869256136818714),(647,1012672734756945604285812719641),(653,86446239810705904330080287),(656,277331515939597768003812868140),(657,307042076882487431396084695084),(658,14020088509750529499165),(664,626470506071704371203474423965),(687,4612203982417885093917),(696,14508844018487257410519054),(705,264946977058590268120166260767),(722,224308426063974),(725,123314123386405014953541657),(750,14351864145614343323654),(755,14942159955973048975366),(756,15089733908562725388294),(757,15089887040847405711394),(761,3547451),(762,309519165923766794971811274812),(764,3318029),(771,3416349),(773,3023135),(778,3547423),(781,3187015),(785,14647165200672710262850),(791,69291121041790809157195973726378098714),(793,3481903),(796,139104932987093),(800,4427745561524495081490),(801,3383611),(804,3121467),(805,7707909931336695836263705259753531),(807,3350845),(808,1130563),(814,3547457),(819,1130526),(820,15052993570294320398402),(821,1130598),(822,1121528814004191399),(824,309519165923762285324668370958),(826,3481935),(827,3514703),(830,12765561280206010277919),(831,16107257968),(832,3514721),(834,15348200029416728420384),(843,34156139369260889183739936),(844,986403780672577675),(846,3394610782212584636447),(848,3383655),(852,34156139382775536758947882),(853,3416427),(860,16644128888),(863,11806425149670160719904),(864,15704604778),(867,297140974714950986839901093940),(868,1932094271880691743),(869,1917155),(872,12359881541468409315402),(875,3416445),(884,24181431311140196295327758),(894,1873547476724875295),(904,1130520),(922,23879015370781403396653070),(927,1418702609883955260),(940,14094557385),(959,12483379258),(961,12886032448),(964,13825556558),(968,15033516128),(969,34156139261156903793066016),(973,5132066196407620016681475903127746),(979,123617277192009961460531234),(981,1135006073687965820),(987,309519165554827403299379216415),(990,34155991763778153507848224),(992,8412728728488221728962),(1030,4612172457219889520669),(1031,16107069552),(1064,1008905284121591904),(1100,12322934001327489499206),(1101,3383583),(1102,2629919),(1103,16644915306),(1105,111527207249060129654824974),(1108,1288079525166710815),(1109,229),(1110,1292568830941724704),(1111,8264979067335235330075),(1112,3383599),(1114,981886980193509403),(1116,194065950040078),(1126,11806425149669892284448),(1128,1734183115005916078094),(1130,10551947470165694996494),(1135,12987016787981637378080),(1136,13020586122),(1137,14630723674),(1142,19647258443765338347929626),(1146,2398346971950310744078),(1148,3121505),(1149,132506252337312),(1151,309514329630138468605683433504),(1157,1292586425543950368),(1159,16912449657),(1160,3383643),(1161,2892123),(1163,3416379),(1164,2580767),(1165,16912564348),(1168,9335079445721964413122),(1169,29319845722916825407553568),(1172,14765744323),(1178,14315123807345938333762),(1182,19647258394225192422604814),(1185,3416411),(1192,837755299443515453),(1198,166578159345678),(1199,1771099121151472033806),(1200,102265051201563),(1203,3481969),(1204,1135030266030686301),(1205,94905289007684416478355482),(1206,37783211921949166198521888),(1212,11142315338119445266446),(1213,19647258394225192691040270),(1217,16913465468),(1218,9150422825756194070571),(1221,3481963),(1224,14698438810),(1225,11585037196439035723823),(1226,132506252443855),(1229,14020088508102268911676),(1236,7084387452663326171179),(1245,8892357587952331268290),(1248,11946737721),(1258,16644784218),(1260,120410617782426),(1263,3394610777814538125343),(1264,18136064199188913963876366),(1270,13356005721448725102666),(1271,1080969473349263407),(1276,29319698112917294823981070),(1279,12765709902292852490266),(1282,13577312604388663763017),(1284,13577312604388730871887),(1286,309519165923712737481087778833),(1293,123615100291544634567647238),(1297,8412701696994047139994),(1299,37781330205425513064038426),(1304,16712007849),(1318,94904624852840169098043423),(1319,131957033336999),(1320,238046415151118),(1324,24181431311140196295327761),(1326,34155069322960886986653713),(1332,1878069771875614780),(1338,4612208486017445355549),(1340,1292568831210225696),(1341,2398346976348357255194),(1342,34156139369251542462447686),(1343,8412728729037172129949),(1357,7383693401798483610300883088785451),(1358,12765628834750780817487),(1361,14020088509751939129436),(1368,117570471193471488694116358),(1374,1135043461982617789),(1375,3579082725447983947802),(1378,123616834470152191827386402),(1380,292764765259030545),(1383,264946674421302465400494309390),(1384,6368958896100940945220405467365416),(1385,8412710713539151020189),(1390,1441253589946597408),(1395,11806479192865622130720),(1396,11806479192865622065184),(1399,11806208973589042167833),(1400,12323370859288645460042),(1413,34155991763780352531103776),(1427,1621361843598065703),(1433,1974499),(1436,113259361722383),(1441,927843788289327131),(1442,1080966175620202523),(1447,927847080649941007),(1451,837768498281513018),(1454,98967590600734),(1462,12322906976431257542726),(1463,12322906976431257542670),(1464,9298172442926768193692),(1466,2957607),(1470,9298172442926029996188),(1475,942110),(1479,990912328639135900),(1481,8892357587952868163778),(1486,1860036677842763807),(1487,1135026959375114270),(1507,136903292166328),(1513,557133773543498658208816439354),(1527,98967590600806),(1534,13355924648408021327914),(1541,1139543211641364653),(1546,1026923531391565992),(1555,309519165923789313519502458912),(1580,2292167328366708793777896890294289),(1583,1130611),(1584,14630674522),(1591,8265123242997524987979),(1592,12322888955985366671374),(1593,12483190842),(1594,15704416362),(1596,195),(1597,32342160285471893740584991),(1599,1974318),(1606,225322920576877649162462814222),(1621,27808651491857247890653210),(1626,123315045737123898500644930),(1627,111234162421339913628229664),(1631,8412728714191080497297),(1635,235847391895578),(1636,173175229112346),(1642,1445740694684819470),(1650,122406174417886809864421391),(1656,1445705512124678175),(1657,27505460743210812423012383),(1659,12685058214),(1661,86441553765684210439553055),(1662,34458075581661781965504552),(1665,11142306355109513519118),(1669,76169411027718040785748122),(1677,1002758937318736161087940681743),(1682,1288072927291637791),(1685,23878683284360327426474001),(1686,279807093454708262015361998880),(1688,9298140900131283918875),(1691,279803768724178326555694850080),(1698,1059696320886729280101571313679),(1703,264946673867810079443064709137),(1704,9150639005139001606187),(1707,37783396411922195417628704),(1708,166029410197518),(1712,15033376864),(1713,16644833376),(1716,8855491110951476633678),(1718,2031646),(1721,9298212975316300472413),(1723,16644571200),(1729,10551803340134145040398),(1744,8855491099955487432747),(1747,927843781712404495),(1750,1288082823701585949),(1763,12885844032),(1764,16980582581),(1781,16644685902),(1782,940910601039015841510602686524),(1783,264946977058585738679398121486),(1785,14094549192),(1790,131957100494895),(1791,86445796998759650079014943),(1792,16644522042)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575820 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd61ae80eb0f95 0xfe42680450fc9 0x1fe43e580b50ffd 0x10e39d87ef0fee) (w 0x942035c4290479 0x1be455800d0eb2 0x62039c00f0eb1 0x22ac0f9407b84ba)) (q (w 0x23e45583448113 0x11f204dc8ab1241 0x22ac4dd40af9156 0x2e455800a816b) (w 0x2b4a05ec8ab0f35 0x22ac24940d39156 0x3ae455848081b7 0x2e4a084c8ab07d5))) (q (q (w 0x22ac60a41279156 0x4ee4558a22825f 0x29fa0a0c8ab04e1 0x22ac1f641619156) (w 0x66645584c88307 0x1da05bc8ab016d 0x22ac19e40779156 0x21e45580868337)) (q (w 0x32fa0d7c8ab0a61 0x22ac3e041bf9156 0x71e45581d68387 0xcca0c5c8ab0315) (w 0x22ac11641cf9156 0x46455801083af 0x6320c9c8ab0325 0x22ac0a6418d9156)))) (q (q (q (w 0x7ce4558220829b 0xc22110c8ab0681 0xc8c046422d8f4e 0x6fc404408d864a) (w 0x38408d811f0de2 0x42c3f3831f0ebe 0x69c16188ec846b 0x34407087cd0e7a)) (q (w 0x43f380b301aa 0x144c1bc4237902a 0x27b441284790522 0x90640a83270646) (w 0x21c123c27d178d 0xebc1e18255026e 0x200412086af0cee 0x1b2c2d088210a92))) (q (q (w 0x150c40c83230642 0x2042120c5471022 0x38406642518b42 0xc4c23d88010ebe) (w 0x20840f1829701fe 0xc8c190854d04a2 0x9043d88001063e 0x90429f88188483)) (q (w 0xa5c12381928483 0x95409b85a11042 0x9043658811063e 0x1f346d6873c8327) (w 0x1944195831d0ebe 0x2092120c1931012 0x205436589ed028e 0x185412a83270482))))) (q (q (q (q (w 0x226433986ab0cf2 0x206419181931012 0x94441042418642 0x2002120c24104c7) (w 0x8da135c2410a8a 0x9bc2a487b10416 0x200413586510702 0x43f388190482)) (q (w 0x1ec2120c541046f 0x1d7c08f80cd0a86 0x43f383230642 0x200411b81931012) (w 0x168441041938482 0xc94191837e846f 0x1842a080188483 0x20440c985a11042))) (q (q (w 0x21411c87cc84d7 0xc8c19083b5023e 0x197423080010fce 0x1b5434386750d16) (w 0x64c402808d1222 0x20842a187b10ebe 0x2024135882504a2 0x24440858364810b)) (q (w 0x6422088fb0d16 0xc7c19181d708b6 0x201400087e7064a 0x9ac41280850326) (w 0x23640887cd046e 0xeb414e8019024d 0x96429f80390d96 0x64c18f8085011a)))) (q (q (q (w 0x209436883ae810b 0xc8425680610786 0x21440c83270646 0x2360c983ad0032) (w 0x90423080611049 0x23440483cb01ca 0x201400087e70032 0xe41d680851032)) (q (w 0x332042c193102a 0x151c3d8875f046a 0xc8c1908039010a 0x112042c2630002) (w 0xc94191875f046a 0x201404287cd0002 0x168c40840858326 0x3961618224811b))) (q (q (w 0x2ff2042c08d0109 0x19d44c583b509ae 0x1fba046c3710d0e 0x1fa405f89ff0442) (w 0x35da05fc75d0192 0x69c05f87ff028e 0x13ec28484010d96 0x2fe3ae80c9087a)) (q (w 0x1bbc0c9c1090959 0x1ffc4ff802b0fde 0x1fe46bb814703a6 0x142400c80bf0802) (w 0x1fa43ae80c9011a 0x1b2c3fa843d075a 0xdc40d38dc709f6 0x23600c80608057)))))) (q (q (q (q (q (w 0x52408b89c114f5 0x1e0c0f0832d0e22 0x33c05983050cce 0xb6c15e82590002) (w 0x8864568104817f 0x40a112c40b011d 0x4543ae41c5838a 0x45609487170dde)) (q (w 0x202c42e82430489 0x3240e24129857a 0x41c68d8102846b 0xb9c15c4237810a) (w 0xc2c145805c8473 0x4da02ec2d715de 0x90e2d1824191c2 0xc2c184818715a1))) (q (q (w 0x3920c3c65d0be6 0x2ff2122cdad1232 0x179a128c3711536 0x2142f44263810a) (w 0x9c6042847284d7 0x24d213ac0850c45 0x214334427d810a 0xa5e042833084ff)) (q (w 0x9b215cc0850bb9 0x214363426d810a 0xb5e0428a1a858f 0x14820bac08502e9) (w 0x21465a42f9810a 0x9e0428026860b 0x2ac218cc08519c9 0x214291431f810a)))) (q (q (q (w 0xc8e04285aa8643 0x462192c0850875 0x21406c4119810a 0x21604280d681b3) (w 0xc5a06bc3ad0071 0xbfc0d080bf817e 0x5940b1808b11a2 0xabc444817105e6)) (q (w 0x54142828f05be 0x43fc811705da 0x349415e8a7885e7 0x3a408b82f30116) (w 0xbb400a872b0ee2 0x43fc80d7106a 0x45e0a684ae81af 0x71a0a6c3e30335))) (q (q (w 0xe04137419b87c6 0xce40068312838f 0x8ec3ee42f38676 0x8ee3e587df0fca) (w 0x194c36a85c90841 0x92411d82a70c86 0x5412b81e10afa 0x15142a486cb0a82)) (q (w 0x2e3c22d80e10166 0xe0417980eb006a 0xe4000800d04aa 0x3ae0e380d1075a) (w 0x129c34d8615033d 0x21f41058a26838f 0x168c40781ab0fb6 0x542a080eb0166))))) (q (q (q (q (w 0x40758dc70a92 0x11620d5c00101c2 0x6ac179c381001e 0x6ac007806e8357) (w 0xe04007869880df 0x1d64057406f80de 0x3c22740af8566 0x3ac1c0800d015e)) (q (w 0x114a037c2f300de 0x34c439a40af84aa 0xa643d540eb8066 0x228c27a85548357) (w 0x1c2441381be8567 0x47c070811b10ba 0x42e00087ff0216 0x1ffc157828514f5))) (q (q (w 0xb9468580b30002 0x412c816902c6 0x9cc0d5411b857a 0x150441d411f9306) (w 0xe7c46881e500ca 0x59417f80bf0342 0x47c16f817102fa 0x43ff82bd0236)) (q (w 0x78208dc08b002a 0x151c36580330716 0x734306884d1286 0xc5c059891b0206) (w 0x47e08d82590372 0xc5c15e80b314f5 0xa643d581ad056a 0x47c14289830526)))) (q (q (q (w 0x46c00087ff04b2 0x1dda08dc7770072 0x172a085c11b0216 0x1fda079c2cb01e6) (w 0xf2c0fa411b9352 0x5a628a8696823f 0x23520a5cc790295 0x26420d5c4611216)) (q (w 0x121424c41b986ea 0xd6401e41bf9252 0xc2c18688df04ca 0x233201ec6530d22) (w 0xc8450441e5850a 0x9ce10b821109d6 0x15542a981d10079 0xc32982730616))) (q (q (w 0x1a94082834d1136 0xa5c230843f0c36 0x2dbc1e984a704fa 0x1a6c36283b30762) (w 0x10dc21a8a510cf2 0xc842a940038796 0x9ce33c86c516da 0xc3414388a905a9)) (q (w 0x9cc32e86150616 0x1554305810284e7 0x55413584eb0186 0x1a941a6827302a2) (w 0xc8c14b861b0c9e 0x1184231845f010a 0x17c1e58437086a 0xdca0a8c00300c6))))))) (q (q (q (q (q (q (w 0x183a0aac4a71226 0x1f2a04cc09f0132 0x22204fc7ed0192 0xdf409d426b98f2) (w 0x9ce365827a8277 0x38607080890229 0x408a826b0365 0xbdc17a800a822b)) (q (w 0x408a84b88367 0x9ae2be823c822b 0x520b0c07302c1 0xb0418541ad835a) (w 0x7060e0822884f7 0x217214bc8af1079 0x1faa16ac297144e 0xbf2172c7ed19f6))) (q (q (w 0x5c44842f388b6 0xf42aa42f58ffa 0x11bc253403d8796 0xc8c08c42f7878a) (w 0xbdc14385eb0233 0x9ec35d803c85fb 0xb14118403d8ca6 0x9ee37a883b0463)) (q (w 0x20e4441806512f1 0x114c09d82248627 0xbf4573413b81a2 0x360c22d80d8844b) (w 0x21943a68b45171e 0x1940fa83cb0f3a 0x23840a781368643 0xc9e12a8485032e)))) (q (q (q (w 0x1f8a175c1bf05d5 0x7440fb43138626 0xa3418183fb0aaa 0x1c3c39384e10512) (w 0x746147872b0e46 0x153a0fbc0890dfd 0xc22078c0f10a2e 0xa26289812d825a)) (q (w 0x3804146c0c913a9 0x1d4424280ae8607 0xcc605c80b31122 0x95443e84e712c1) (w 0x380419880b30b42 0x1c1a181c3070606 0x13645fe41838306 0x14fc44f8d510626))) (q (q (w 0x183430886ab0c66 0x212c43d883919f6 0xc4e2a18541002a 0xcc610580650565) (w 0x194c044836d0d7d 0x33ec62c889b0e0e 0x222443d88230416 0x151c09243339072)) (q (w 0x25442d8333002a 0x5ac24781c28667 0x540b382bd06da 0x212c2a2833282cf) (w 0x4cc3a8416b8626 0x23b425987070586 0x220c6a881cf1a9e 0x152400a820b02d6))))) (q (q (q (q (w 0x208c199809510b6 0x224418988891096 0x4ce7008303060e 0x37ac44f807f1085) (w 0x150c00a853f0b42 0x233203fc3070a82 0x13e40b786bf03a2 0x184444d89670ca6)) (q (w 0x19427c416b89f6 0x5ae0b581051bd6 0x1d24044802110a5 0x10040f0824901ca) (w 0x183448b8943005e 0x297437f81031026 0x37ac44f884306e2 0x5ac36585a102de))) (q (q (w 0xc0c700813300fe 0xdb453d402f860e 0x1c9c37f828f0112 0x1684429881302ce) (w 0x4cc18380210a92 0x243c01783031c02 0x37c09b402f8266 0x245c29f86cb113e)) (q (w 0x37ac03281050c1a 0x90203fc543002a 0x150403f40df80de 0x4ce23c80fe80ff) (w 0x4cc0b5809510b5 0x82c0328570812b 0x4ce09280151aa2 0x92407283270e91)))) (q (q (q (w 0x168466486cb026e 0xbac6f580950266 0x37a03fc07f02de 0xbac03f806f029e) (w 0x7840cb88e080ff 0x380403f8982812b 0xbe0178303060e 0x1fe1ad845b01fd)) (q (w 0x31fa06fc82303ad 0x216c17a80e580ca 0x6442585c101be 0x85c00340df875a) (w 0x2ba435f825f0422 0x226c48b8653049a 0x6a445481c50c1a 0x2224003c0c9058a))) (q (q (w 0x21b427d80df0267 0xc1c3f1884b005e 0x924179899481bf 0x245c09f824d10b6) (w 0x32416288a90c1a 0x20e409987e31096 0x21b418384fb01be 0x37e01787e31096)) (q (w 0x4ce1628d571ac1 0x5bc2d0885f000d 0x380429f88e309f6 0x37e18380df005e) (w 0xb1409289850389 0x204c0eb4125913e 0x1bfc0448748829f 0x5bc28a816d101a)))))) (q (q (q (q (q (w 0xeb41b88019029e 0x16844218813058a 0x2ec1058448829f 0x37ac2a0816f0a2a) (w 0x16844218133029e 0xa34162889f024a 0xc1c06f802f1c02 0x9bc1c2877e8177)) (q (w 0x11fc1c2827281bf 0xcda092c7510d72 0x16844b0885302c2 0x9bc05781250042) (w 0x2e405982eb04aa 0x380405d83070b82 0x116c2e44125805e 0x96c365857d01fe))) (q (q (w 0x1b5c1538249026e 0x40a099c255122e 0xb1417581330c1a 0xbc1838e01024a) (w 0x364082402f8176 0x36609f86548177 0x2e4229847b0e75 0xbc6bb40b98166)) (q (w 0x194075402f822a 0x93c04c40eb9076 0xae40818ac5080e 0x54422f808504fe) (w 0x10d402f806302aa 0x1f42001c4370006 0x23e4325405f81f2 0x1acc1284085894e)))) (q (q (q (w 0x11742b286ab04ea 0x22a44ef80450c1a 0x168c63a885f06e2 0x2661e283c70a9a) (w 0x31d41b880e50dd1 0x31cc18780990192 0xc3a04cc5c10a7e 0x7a4162810101ca)) (q (w 0x2d5a04cc09918e6 0x432072c159055a 0x1b5c329895f0572 0x183444d84db0696) (w 0x31c061851b019a 0x150c00a8da71bde 0x1f5c29f87dd06e2 0x11843e887db0efa))) (q (q (w 0x14a061c08d0fca 0x6f40758cfb09ae 0x20ec4428543002a 0x14e046853f10fa) (w 0x31e162813f0df9 0x3ae00a81a70469 0x26406180c700a5 0x2666308053805e)) (q (w 0x294449e867918e1 0xbf438f40c380ca 0x3e641f878b018f 0x2b9c329889b0a35) (w 0x7fc0c3869b01f2 0x1940d3897b0406 0x20a441f8543002a 0x1f4c046884d058a))))) (q (q (q (q (w 0xbc04c853f108a 0x82c01e405380a6 0x226c2d1880f0f2a 0x31cc2d384f919f6) (w 0x18e414d4099861e 0xc192835306a2 0x117c5ce869111be 0xf2c1b8810f08ba)) (q (w 0x203c63a885f0f2a 0xe06485a70b46 0xf2c1b88461021d 0x203c63a800310fa) (w 0xc3c0178c730b46 0x3184029802f0132 0x369c10582b28007 0x13e404cc7df0fa2))) (q (q (w 0x222a07cc7db00be 0xacc01e410180c2 0x356408083cb0416 0x184444d80170c66) (w 0x5e2d38cfb00ca 0x20ec16280d915d1 0x5c41a820b00c2 0x3e400c8547002a)) (q (w 0x5e0018053005e 0x5a425384d10159 0x6403087e508c2 0x1f443ef805f0fba) (w 0x19d457840ad8fb6 0x22a401f86110802 0x21fa01fc0331116 0xfc23087b718f6)))) (q (q (q (w 0xfe00c80ad00c2 0x2a416284a31335 0x18441988351076 0x5c0568019007e) (w 0x5e0018053005e 0x20a4423833109f1 0xb1a01fc8430226 0x171c65b8ae704d2)) (q (w 0x226c36b89670ca6 0x41c45c860d0c22 0x13fc26e40a9858a 0x1b1435d81870d42) (w 0xd24502817714fa 0x98c13e862709c6 0x84410b8331063e 0x2b606080c50f26))) (q (q (w 0x31a054c0630151 0x40c53d889b0d22 0x2b4162883f0f16 0x1e4c10b82110152) (w 0x21428a846f08d6 0x64030884d058a 0x20a442387d30b4e 0x210c3c5883f0226)) (q (w 0x5c017803f108a 0x2172001c0530006 0x168c00c8061000e 0xbc27d853f10ae) (w 0x20f442788530faa 0xf2403840078006 0x33cc2f5821d04fe 0xa2c2338465034a)))))))) (q (q (q (q (q (q (q (w 0x6a463d81c5050e 0xb1441e884f0f1e 0xa5c3ea81e70e42 0xb14075854d10aa) (w 0x20ac3ea808d10ba 0x5e0178855107a 0x33cc126821719f9 0x11430681a5122e)) (q (w 0xb1445481a9038a 0x213c030885d007f 0x215c637883d0032 0x1c42a81cb002e) (w 0xbc00187d5052e 0x1d244b080ba8007 0x168c003c85f0f2a 0x6ba00bc45b090a))) (q (q (w 0x11615e89510222 0x76a029c13b0cd5 0x114029874912c2 0x31d40d385a300ca) (w 0x1162a180150a7e 0xd0c4a88d2b0dfd 0x37245f785330256 0x69c02284ed02b2)) (q (w 0x14fc00a85a318ea 0x19463980170a86 0x5e0178543002a 0x1d22022c40b1be5) (w 0x14a038c00708e2 0x168c43e807101a6 0x150c00a806501ce 0xc00b8c73005e)))) (q (q (q (w 0x116c2428006802f 0x14e45c835a800f 0x226c191865300b9 0x25846c189e113f2) (w 0x4ec1c689510e92 0x1c3ca885f017a 0x11541b580aa80bb 0x88c56240718166)) (q (w 0x245c01e827f04e2 0x1ba4306889b0722 0x237c20e8071020a 0x14c02e83531172) (w 0x169c2e08727000e 0xf2c3ca885f087a 0x168c3358547101e 0x116022820e800f))) (q (q (w 0x1c9c2bf82870259 0x1141a98305158a 0xb1428a8793184e 0x217c003804590fa) (w 0x31d440783cb0f2a 0x71a003c5a30a8e 0x14e1e5845b090a 0x1040d9817b03f5)) (q (w 0x344024845501f6 0x12614c83108083 0x102c05380410279 0x7cc00581970052) (w 0x151c4078dc900a6 0x11402485a30cd6 0x1c02a80590dfe 0x31cc017854718ea))))) (q (q (q (q (w 0x168c3ca885f0006 0x1e00b880f0796 0x54105801d0079 0x168c4078795000e) (w 0x5c639802f0b4e 0x168c4094007861e 0x6c0a34007800e 0x7cc1b08090802f)) (q (w 0xcd404782a103b2 0xa540e980df13b2 0x116c04a401d84aa 0xf612a8abf0053) (w 0x2cc020c5470d96 0x15402c86ed003a 0x1f7c02f8255023e 0x10200ec02f0a86))) (q (q (w 0xf2c08f806305ae 0x169c3ca88770b4a 0x4da020c2550a86 0x34c2a386cb048e) (w 0x74c22989d9093e 0x1d3200bc255002e 0x344122803d0796 0x4dc12480b30486)) (q (w 0x10400b85470d96 0x1c00e802f0a86 0x1cfc153401d8006 0x114c124857d0166) (w 0x205a01ec1e104ae 0x151c22d82c5184e 0x24a40df881b1236 0x150c00e800d0f9e)))) (q (q (q (w 0xbbc125401d8006 0x3941a78df28083 0x1b5c01485c50a26 0x10405981050c1a) (w 0x51c0f0857d0fca 0x1bb429f86cb05a6 0x47c0fa87df079a 0x482014c06504aa)) (q (w 0xa82022c25504c2 0x11641b580cd068e 0xb140de405384aa 0x78412482a70556) (w 0x954022853f0d96 0xc84068867e80bb 0x414306891700ba 0x95408f80530166))) (q (q (w 0x602014c02900ca 0x2cc22d81a7058a 0x14fc360891b0afa 0x24a40df811f0cfe) (w 0x343e782011322 0x540328029065a 0xc003802f003a 0x1045998136801b)) (q (w 0x69c29f8832803b 0x1f4430689170552 0xb1400e80b30206 0x150c02280151076) (w 0x16e200ec7d11006 0x1b5c6f640298362 0x41c3c4860d063a 0x2cc5a180af08b6)))))) (q (q (q (q (q (w 0x5400d813680bb 0x194c15386bf0492 0x414306889b122e 0x20ec162883500ba) (w 0xc74419405d8fa2 0x5c00a8789004e 0x1f4441680b31686 0x17e40180451076)) (q (w 0x116c2e48649054d 0x78401e857d0492 0x9543658d6905a6 0x18e40180451076) (w 0x151c00a8cc71a89 0xb1402e805f00c6 0x7441a80451076 0x343e88803005e))) (q (q (w 0x72c003c003000e 0x764058044801b 0x245c15481a70095 0x14c05981050c1a) (w 0x217416280a11056 0x342a18015003a 0x1c3ea802f0006 0xa040338212803b)) (q (w 0x84437c818711c2 0x3d436f81fd0436 0xf42be845b0b8e 0x1b2c1fe82d3026e) (w 0x95442b884f0a8e 0x202c022885d058a 0x335435f404b8faa 0x12c00a80a100a6)))) (q (q (q (w 0x1f54022885d058a 0x7442b882b1016 0xc0178007001a 0x11a42b082268007) (w 0x1a0403f400794ea 0x83402d8d02801b 0x2df407e401d823a 0x12e08b84af0316)) (q (w 0x5202dc17b0029 0x79c0be405d836e 0x6e00d801480bf 0x19b2031c1e7055d) (w 0x79c0c7406783ce 0x216176801480e3 0x4d2046c1cd0029 0x51400a409183ce))) (q (q (w 0x2860c68014812b 0x52054c4b10029 0x12400a40ab8252 0x5600b80148093) (w 0x62003c55f000d 0x23a00bc061008a 0xd8a047c2b10c72 0x9b2056c6430ca6)) (q (w 0x26c25640af85f2 0x1454168806c8137 0x1a041b3829080db 0x1afc1c9865b0a26) (w 0x116c2898d2c8177 0x2ec15e82f105c2 0x1d743b387710ec6 0x1c240198a588177))))) (q (q (q (q (w 0x1ddc69887771076 0x12e3b0804a8067 0x31e4158814d0135 0x40178d6c8137) (w 0x3060378c5e817b 0xaa2062c0010235 0x371a063c461015a 0x9c43e40cd8002)) (q (w 0x245c1278a4c81a7 0x13c0ad86310632 0xb0467888cd0516 0x323439388ed057e) (w 0x1e5442f8843116a 0x31d42d1820b034e 0x31cc2248545101e 0x2e1c027c0c1019a))) (q (q (w 0x7740df82428183 0x1bc3c8877f0cd6 0x151436584490002 0x3e007814681b3) (w 0x151406080df8d96 0x81c0ad40e5817a 0x5d44bc81eb0632 0x25c48b822a81d7)) (q (w 0x1f2c081869d0c1a 0x25e00087ed013e 0x1294502836f0745 0x1a0435d844313fe) (w 0x18c431a88b11286 0xb2c164809701d6 0x1ffc28a84610286 0x1fb43c1802501ca)))) (q (q (q (w 0x1fdc06287ef013e 0x1e043f887f90fea 0x36422480010f96 0x2f204bc5450182) (w 0x136435440f981be 0x3f6105832f09aa 0x1b5c080c26d0949 0x1af41eb83d10d02)) (q (w 0x4362a88b0b0d86 0x402087c89b046d 0x43c34886d50732 0x43427284e302b6) (w 0x118411d82d1059e 0x82c07c87e50a2a 0x1f7c3ed87d50fa6 0x43be87d70fba))) (q (q (w 0x3e622480bd0b4e 0xf5c1e889110429 0x94064865301da 0x211457482c511fe) (w 0x215444286c11ae6 0x1174202867c8203 0xf5c306827f1286 0x1cc419187bd0206)) (q (w 0x145c26a81730bd6 0x9407e832f01d6 0x82c0d388710f52 0x3ac364863481d7) (w 0x213447682bf0582 0x11240d3820b1a62 0x131c076883e81d7 0x7740758027058a))))))) (q (q (q (q (q (q (w 0x3ae224820b0002 0xb54075885f01a5 0x82c0728101034e 0x25c07c8449075a) (w 0x34e2a280c101b2 0x3c44582c5018d 0x215c6d088470602 0x36404b80f901a6)) (q (w 0x151436580bd0892 0x3c3bb40978182 0x1dc43b3876f004e 0x25c3ad87690eba) (w 0x2f400086cb0182 0x1b2007c4490a8a 0x90c335406d84ca 0x1b2c007806f0372))) (q (q (w 0xd40a140978a8a 0x78c0e1845b02c2 0x3143ff809f0a2a 0x1f2c3f487f90fee) (w 0x13c06f84490002 0x25c05e8545001e 0x195453481bc818b 0x54c11d86bf11da)) (q (w 0x116c0b0857d006a 0x31e403981c3047a 0x82c05e800103c6 0x3c02780df0892) (w 0x31404b80bd0a8a 0x1b542be8524818f 0x190c11e845b0e9a 0xaa403981c30112)))) (q (q (q (w 0x353c16281e30e06 0x21fc18088471116 0x31c40d87df1b42 0x37c2248097018a) (w 0x2f42a2800f009e 0x5e45ba8b26801f 0x6141ab801309aa 0xd543c9897b073e)) (q (w 0x37c3bb8409058a 0x1dbc10581a70182 0x3c3ad875d0ee2 0x151405e85a70002) (w 0x3e2a081150892 0x3c0008003170d 0x3c00b4013819a 0x47a027c0010fd2))) (q (q (w 0x6ac3f6807384aa 0x2d3c017804f0ffe 0x1d743f587ef01ee 0x13e400087cb0ff2) (w 0x1d9204bc013001e 0x2ba447f865b001a 0x82c05e80bb0eee 0x1d8c3b887670796)) (q (w 0x25c001875b0ec2 0x3c00084f90026 0x27c56787ec801b 0x25e000800f0fd6) (w 0xbc00a80d10431 0x3c00080030fd2 0x5a42698582802b 0x10c00a87ed08c2))))) (q (q (q (q (w 0x3dc3fa804f0ffe 0x1fe43f587ef0fee 0x401780030f96 0x56009800f001a) (w 0xb4c00c402f9ada 0x10e130801b00c2 0xb1412a86cb0079 0xb14613845b00a2)) (q (w 0xbc02187770812 0x1d8c3b887670ede 0x400a875b0eba 0x56009800f001a) (w 0x3dc5a78073012d 0x1fe43f587ef0fee 0x3c00680010006 0x1dd2017c0150026))) (q (q (w 0x9c19487770176 0x1dc43b3876f0796 0x1d6c3b4875d0ec6 0x340098015005e) (w 0x38a006c00f0002 0xd4c13f8047014a 0x137c27b856701e2 0x17ac2df82a70bf2)) (q (w 0x245c355896702b6 0xa14143828b0c0e 0x29ec3068611034a 0x25443a4819f038a) (w 0x87c03a808912c2 0x1f6c00087f50eda 0x34007885f0f2a 0x259c13385be8027)))) (q (q (q (w 0x3740778611050a 0x21d401280130dfe 0x1db43fa88310cd6 0x404e84f90b46) (w 0x3400783070092 0x1d240b681f68027 0x203a003c007058a 0x6c412540138026)) (q (w 0x2f400d8255026e 0x64a00ac00f0026 0x25a00dc1e30032 0x1fac37787f700b2) (w 0x9600780010eba 0x1f7410d80590ce1 0x1d6c3e887d30dda 0x28344194027801e))) (q (q (w 0xdc401f402f8dea 0x1bdc37d87010192 0x28c3b7403d8dce 0xf410d8a0d15d2) (w 0xcc0128027005e 0x87c00d80610392 0x3427c800f0032 0x9605e80150026)) (q (w 0x206c00d80b102ad 0x21fc1808847106a 0x2f427c80250ee2 0x54009800f001a) (w 0x194c0f285be8027 0x1bfc2aa807909be 0x102c52881090d8a 0x764032820b0786)))))) (q (q (q (q (q (w 0x1db43fa807d095a 0xc1c2d1880f061e 0x4c007800d0002 0x183401a8a68802b) (w 0x12b408280d108b6 0x2e43ff82190afa 0x114029802903b2 0x1d743f58b4f04aa)) (q (w 0x2f400780010f96 0x1bb41e78098804b 0x3c3ef87d10fb6 0x76425640278026) (w 0x11ec017c2550053 0xce006800f002a 0x12cc1508bd300a5 0x9c19883c3010e))) (q (q (w 0x1f7c3ad87d10fb6 0x3c0098015004a 0x22746ff403d801a 0x402280350d7e) (w 0x4cc445403f801e 0x2d146c180450c1a 0x407480cb0e9a 0x2f400a8013001e)) (q (w 0x2f401f803d0066 0x340098015004a 0x2401740338066 0x3400780150066) (w 0x1f2c172875c802b 0x1bba019c00f0002 0x1844319801b003a 0x1fac3fa80330b46)))) (q (q (q (w 0x3c00680010ff2 0xf605e80150026 0x18e42df825d0361 0x194110887d050a) (w 0x210c45a820b000e 0x168c407830f0fb6 0x1e0068013001e 0x34007801b004d)) (q (w 0x9e01e80bd002a 0x1c006800f0035 0xfe00a80bd007a 0xb6007802d04f5) (w 0x22d437f823110f9 0x724030802d0566 0xf400380270032 0x44f78015017a))) (q (q (w 0x3c009803f1672 0x222c16280c2805b 0xb4030883510ee 0x9c00780190392) (w 0x5405e803d000e 0x4009803f13de 0x72459c82b2800f 0x168c10580190036)) (q (w 0x1c3b687630ee2 0x3400a80bd007a 0x3c10f8013001e 0x40014007822a) (w 0x31fc0034003801e 0x4e27681a2801b 0x12b40438337091e 0x1e0a00ac007001e))))) (q (q (q (q (w 0x14fc3fb402781a2 0x245c013873b12d6 0x14c05981050c1a 0x1ffc5a787eb0f96) (w 0x1c3fa85a3002e 0x3c00680030002 0x10d40574027817a 0x129407983c5078e)) (q (w 0x6ac48b86d70d22 0x183444d802b08c2 0x9c019809f0fda 0x15342d180170ffe) (w 0x1fc43e585a7000e 0x1c5c5a787ef0fd6 0x3c00680030fea 0x4a001c001017a))) (q (q (w 0x2d4093808708f2 0x4e003800f0816 0x3c009807d0051 0x21d2009c0010fea) (w 0x210c45a81570a7e 0xc3c2d180650026 0x37fa009c007001e 0x16fc012828514f2)) (q (w 0x5400c8011006a 0x4c00b819b03ae 0x3400380bd0002 0x1a001c003001e) (w 0x80c11240138a7e 0x289c340865303fe 0xa9405986470c86 0x4dc0d382490082)))) (q (q (q (w 0x1d5400986cb0ede 0x3438687630ed2 0x168c00b8777058a 0x2f4007876d0ece) (w 0x4001875d0eb6 0x10d428f82c68027 0x248c07a80ed086e 0x190200cc2c503fe)) (q (w 0xb140e0896d086a 0xa1c00c8ad0804b 0x32ac04980250516 0x1dbc0ef81a71326) (w 0x1d945cf80ad0a7e 0x5c3bb82c50026 0x1d6c2d387670b46 0x1d8c000875d0ed2))) (q (q (w 0x34386876d001e 0x3600380bd0006 0xd3c142857d0511 0xb1409c85bf0b72) (w 0x21c00a801116ba 0x75c156804b0eee 0x5645c380170336 0x1d6c003800f001a)) (q (w 0x2f400180010eba 0x1e17b81188007 0x1e42001c1150005 0x87c001400d8042) (w 0x3e06b8003801e 0xa008c2e30005 0x35400140138376 0x660678002802b))))))))) (q (q (q (q (q (q (w 0xa012c2b50005 0xaec001402785d2 0xae12c80028053 0xa016c1ad0005) (w 0xb9c001403380ba 0xf613b8002806b 0xa01fc0630005 0xb640014041825e)) (q (w 0x11616d80028087 0xa023c2df0005 0xc5400140498282 0x13e18b80028097) (w 0xa029c1990005 0x214001405980ee 0x1860bf800280bb 0xa01cc0390005))) (q (q (w 0x48c0014063811a 0x7e00f800280e7 0xa03ac08b0005 0x20400140778736) (w 0x1f6048800280f3 0xa040c32b0005 0x25400140859816 0x22e05080028113)) (q (w 0xa046c0a90005 0x2ac0014091817e 0x25611c80028127 0x4da001c10b0005) (w 0x13e436583070056 0xa6402d8072812f 0x7c0318c5e80b7 0x57c17f4099812e)))) (q (q (q (w 0xe1c02282fb00c6 0x23402c80990056 0x13e4365809700b6 0x3435c40598002) (w 0x25e06d80fa801b 0x12c048808b1579 0x10c14e800d011a 0x13e436583070056)) (q (w 0xd400f8024801b 0x372404685a317de 0x1594220404b80b6 0x7e4348831b1222) (w 0xdc42308c2706b6 0x31d4421887d0fea 0x17402585a3061e 0x13e422480590002))) (q (q (w 0x4540e58c7f001a 0x25a431786848097 0x11404880b3057a 0xf4200808d009e) (w 0x16427c86cb059a 0x17401c83ad0056 0x266006804b18fe 0x24c02780770be9)) (q (w 0xc200802d02be 0xbec166803d10a2 0x20f427c86cb10aa 0x16c00080590132) (w 0x31fc02e80390056 0x3608a800d0096 0xb60128abd0465 0x764035825d03b1))))) (q (q (q (q (w 0xd7c14d404b8546 0x21c256833b0346 0xcc0a5404b8096 0x13c2cf80888067) (w 0x7c01440598066 0xa7a02cc059011a 0x574000828319ee 0x114048808b0292)) (q (w 0x17601983070056 0xc1c015829d0059 0xcc27c86cb00ba 0x1e46e48188805b) (w 0x54335403380b6 0x174224804a80bb 0x16400680330b46 0x4e45b84033805a))) (q (q (w 0xbfc0af80630036 0xb3414e80910892 0x4019804505f6 0xb400684f90d96) (w 0x544704033811a 0x1e4025803300b2 0xcc01580410892 0x31fc016805b001a)) (q (w 0xc3c15e803a801b 0x317c009801f004a 0xc1c407800d0002 0x1cc2798a4e8027) (w 0x2e1a00ac2991462 0x37f400640138026 0x1b426040138026 0x12b2016c20b127a)))) (q (q (q (w 0x13341e184df0346 0x4413c403385ba 0x7c40b880728023 0xa402481a10532) (w 0x752014c01f0cd6 0xd4299819d069e 0xd614c829317de 0x1944ae80290019)) (q (w 0xfc2014c00d0b46 0x19ac00c80370062 0x1cc03880290002 0x7f410486ff006a) (w 0x3400980cd0b46 0xaf40d080248053 0x7e00f88f50106 0x25445881a103d9))) (q (q (w 0xc345f780b30ca6 0xa1414c82930442 0x194014801e804b 0x7e187800d019a) (w 0x19ac0ac8dc90015 0x4c00f80790b46 0x80c17e822c8017 0xc2a00fc00703fe)) (q (w 0x1c00f830d0a1e 0x1c9c44d86530d22 0x217c3ca8065020e 0x194c348801e800f) (w 0x21f40038852803f 0x1e066830f0b46 0x2c00380e7016d 0x2e1c1838013001a)))))) (q (q (q (q (q (w 0x25a005c545000f 0x65409e80270032 0x17c0b282b68027 0x257a00cc28500e6) (w 0x82c012807302e2 0x10d4002402590ee 0xd5c11483d10e4e 0xb7401984cd10a6)) (q (w 0x9443e8515005a 0x169c528869b0d8a 0x19ac03788430f2a 0x974009400590ee) (w 0xcfc02683dd014e 0x404780110136 0x46003806f0562 0x214c230826b1545))) (q (q (w 0x196436b89670066 0x21dc43e85150caa 0x4c00c88cc8027 0x15c37f801110ee) (w 0x31d4066800500aa 0x1bc15888430016 0x1c2d1800d0cd6 0x2e1f383f8800b)) (q (w 0x2c008cac90dfd 0x1a4008400b8cd6 0xa4c5f780230016 0x3433582850532) (w 0x1cc03385be8017 0x1bc15880050016 0x342d180cd0cd6 0x4545c38307000e)))) (q (q (q (w 0x6d2003c017000b 0x13a005c76704a6 0x8bc11081a10166 0x1401c800b00ca) (w 0x1d2005c00d0416 0x2c008c131074a 0x1401c800d0416 0x1425c8d77001e)) (q (w 0xe4692800c8017 0x1c6bb4013800a 0x226c0098d6c802f 0x38400688cd0ca6) (w 0x3c00b820b0022 0x2c070800d0072 0x2e00380050a7e 0x3c03f823f0fd9))) (q (q (w 0x4c44d86910a7e 0xc01c875d0fde 0x4625c800b000a 0xbfc0f881a10121) (w 0x1d40b2816302e2 0x34002803f008e 0x8e15e80748033 0x194c00c82850612)) (q (w 0x4c308889b0c66 0x34002803900ca 0x116c07f8050804b 0x3429f800f1a6e) (w 0xa63b380050072 0x82c04881a1073d 0x5c415e877105fe 0x1d429f816502c6))))) (q (q (q (q (w 0xa4142803f008e 0x1425c8011004a 0x862008c00b001a 0x1bbc00d80050102) (w 0x18443198d77003a 0x1d743fa87f90026 0x4429f800d0072 0x23340074029800a)) (q (w 0x18cc3298019050a 0x19400986111136 0x660028039001a 0x24373802f0035) (w 0x194c4588d6d003a 0x1db40068039119a 0x26002853f0ee2 0xa140988015007d))) (q (q (w 0x3401480190012 0x14008853f0016 0x141c74009822a 0xa140b880468017) (w 0x3410588cd03de 0x60c2ad4011800a 0x82402381910042 0xc2c029828503fa)) (q (w 0xaf401385cf0612 0x4dc03d808500fa 0x1846b1803d0086 0x814005800f1666) (w 0x44002802b001a 0x226c3198653002e 0x2400980650c22 0x12e40028039001a)))) (q (q (q (w 0x2c0038d6c8017 0x1fb42308a9c800f 0xac01e81370802 0x1fbc3fb86cb0072) (w 0x1400380030012 0x12e4009860d1286 0x2e25c8007004a 0x102400780230725)) (q (w 0x3e0028039001a 0x197400f8add007d 0x1104345891102b2 0x10043b2805103be) (w 0x34599803d026e 0x1da43aa80390056 0x140018767001e 0x2c3ae870d1ada))) (q (q (w 0xe00484b9000e 0x4dc14e807b03ad 0x140158b33007a 0xc004800d1bfa) (w 0xc1d680388007 0x63c8001000a 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h55 h59 h61 h75 h91 h95 h107 h108 h111 h115 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u76 := (R u107 (R u91 (R u75 Z548 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z554 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z557 75) 91) 107)
  have u67 := (R u107 (R u91 (R u75 Z558 75) 91) 107)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2575820 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4079,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1185,Z2064,Z3434⟩,⟨⟨Z393,Z4159,Z393,Z393⟩,(R u91 (R u75 Z1381 75) 91),Z2363,Z3726⟩,⟨(R (R Z746 u11 11) u47 47),Z1606,(R (R Z2721 u55 55) u61 61),Z3913⟩,⟨(R u18 Z971 18),Z1893,Z2977,Z3987⟩⟩,⟨⟨⟨Z186,Z4099,Z186,Z186⟩,Z1211,(R u34 Z2132 34),Z3496⟩,⟨Z463,Z1447,Z2435,Z3784⟩,⟨Z788,(R u34 (R u1 Z1663 1) 34),Z2776,(R Z3931 u76 76)⟩,⟨Z1023,(R u98 Z1942 98),(R u63 (R u59 Z3023 59) 63),Z4011⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4126,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1230,(R (R Z2297 u47 47) u61 61),Z3561⟩,⟨Z630,Z1502,(R u34 (R u18 Z2551 18) 34),Z3830⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1740 98),(R u127 (R u119 Z2840 119) 127),Z3949⟩,⟨Z1074,(R Z2006 u111 111),Z3177,Z4029⟩⟩,⟨⟨⟨Z317,(R Z4142 u115 115),Z317,Z317⟩,(R u18 Z1293 18),Z2332,Z3632⟩,⟨Z688,Z1532,Z2652,Z3881⟩,⟨(R u82 Z903 82),(R u98 Z1829 98),(R u59 Z2916 59),(R Z3968 u79 79)⟩,⟨(R u82 Z1120 82),Z2044,Z3320,Z4062⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4085,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1190,(R Z2088 u43 43),Z3458⟩,⟨⟨Z402,Z4163,Z402,Z402⟩,Z1407,Z2368,Z3739⟩,⟨(R (R (R Z750 u11 11) u31 31) u47 47),(R (R Z1629 u31 31) u64 64),(R u119 Z2727 119),Z3917⟩,⟨(R u18 Z985 18),Z1901,Z2994,Z3994⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4104,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1215,(R u98 Z2151 98),Z3506⟩,⟨Z581,(R (R Z1471 u31 31) u61 61),(R (R Z2460 u47 47) u64 64),Z3801⟩,⟨Z794,(R u98 (R u65 Z1689 65) 98),Z2782,(R Z3935 u76 76)⟩,⟨Z1046,(R u98 Z1950 98),(R u59 Z3073 59),Z4015⟩⟩,⟨⟨⟨Z275,Z4130,Z275,Z275⟩,Z1235,Z2307,Z3596⟩,⟨Z634,Z1507,(R u98 (R u82 Z2577 82) 98),Z3849⟩,⟨(R u82 (R u65 Z859 65) 82),Z1752,(R u127 (R u119 Z2852 119) 127),(R Z3955 u115 115)⟩,⟨(R u18 Z1082 18),Z2018,(R (R Z3200 u61 61) u64 64),Z4033⟩⟩,⟨⟨⟨Z330,Z4147,Z330,Z330⟩,(R u18 Z1303 18),Z2339,Z3641⟩,⟨Z697,Z1536,Z2665,Z3899⟩,⟨(R u82 Z910 82),(R Z1850 u108 108),(R u59 Z2928 59),(R Z3973 u79 79)⟩,⟨Z1132,Z2051,Z3327,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4091 u115 115),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1197,(R u107 Z2102 107),Z3464⟩,⟨⟨(R u1 Z414 1),Z4167,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u91 Z1421 91),Z2374,Z3758⟩,⟨Z780,Z1646,(R Z2751 u125 125),(R Z3921 u76 76)⟩,⟨(R u82 Z1000 82),(R u34 Z1910 34),Z3003,Z4000⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4108 u115 115),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1222,(R u107 (R u75 Z2211 75) 107),Z3538⟩,⟨(R Z590 u11 11),Z1481,(R (R Z2485 u111 111) u128 128),Z3809⟩,⟨Z817,(R u34 (R Z1729 u2 2) 34),Z2793,(R Z3939 u76 76)⟩,⟨Z1057,(R (R Z1982 u47 47) u55 55),(R u59 Z3080 59),Z4020⟩⟩,⟨⟨⟨Z282,Z4134,Z282,Z282⟩,(R Z1259 u27 27),(R Z2324 u111 111),Z3613⟩,⟨Z653,Z1515,(R u59 Z2596 59),Z3866⟩,⟨(R u18 Z886 18),(R (R Z1795 u67 67) u115 115),(R (R Z2881 u55 55) u64 64),Z3959⟩,⟨(R u18 Z1094 18),Z2025,Z3222,Z4053⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u79 79),Z4151,(R (R Z348 u67 67) u79 79),(R (R Z348 u67 67) u79 79)⟩,(R u82 Z1323 82),Z2345,Z3680⟩,⟨Z711,Z1541,Z2692,Z3904⟩,⟨Z917,Z1866,Z2958,(R Z3977 u79 79)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2055,Z3337,Z4071⟩⟩⟩,⟨⟨⟨⟨Z146,Z4095,Z146,Z146⟩,Z1201,(R u34 Z2125 34),Z3489⟩,⟨(R Z429 u11 11),(R u91 Z1429 91),Z2378,Z3763⟩,⟨Z784,(R (R Z1655 u95 95) u128 128),Z2757,(R Z3926 u76 76)⟩,⟨(R u82 Z1010 82),(R u34 Z1922 34),Z3015,Z4007⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4112,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1226,Z2242,Z3546⟩,⟨Z621,(R (R Z1497 u95 95) u125 125),Z2512,Z3823⟩,⟨(R (R Z824 u76 76) u79 79),(R u98 Z1735 98),Z2801,Z3945⟩,⟨Z1064,(R u119 Z1990 119),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4025⟩⟩,⟨⟨⟨Z309,Z4138,Z309,Z309⟩,(R u91 Z1274 91),(R (R Z2328 u111 111) u125 125),Z3617⟩,⟨(R (R Z666 u73 73) u79 79),Z1527,(R u59 Z2609 59),Z3875⟩,⟨(R u18 Z894 18),(R u34 Z1813 34),Z2897,(R Z3963 u79 79)⟩,⟨(R u82 Z1113 82),Z2031,(R (R Z3227 u125 125) u128 128),Z4058⟩⟩,⟨⟨⟨Z369,(R Z4155 u115 115),Z369,Z369⟩,(R u82 Z1334 82),Z2358,Z3688⟩,⟨Z721,Z1547,(R Z2697 u115 115),Z3909⟩,⟨(R Z941 u27 27),Z1880,(R Z2962 u123 123),Z3981⟩,⟨(R u119 Z1168 119),Z2060,Z3378,Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4080,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1187,Z2070,Z3439⟩,⟨⟨Z399,Z4160,Z399,Z399⟩,(R (R (R u91 Z1389 91) u95 95) u123 123),Z2364,Z3733⟩,⟨(R (R (R Z747 u11 11) u31 31) u47 47),Z1617,(R (R Z2722 u55 55) u61 61),Z3914⟩,⟨(R u18 Z972 18),Z1894,Z2978,Z3988⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),Z4100,(R (R (R Z191 u66 66) u67 67) u76 76),(R (R (R Z191 u66 66) u67 67) u76 76)⟩,Z1212,(R u34 Z2135 34),Z3498⟩,⟨Z471,Z1455,(R (R Z2456 u47 47) u64 64),Z3793⟩,⟨Z789,(R u34 (R u1 Z1666 1) 34),Z2778,(R Z3932 u76 76)⟩,⟨Z1027,(R u98 Z1943 98),(R u63 (R u59 Z3029 59) 63),Z4012⟩⟩,⟨⟨⟨Z244,(R Z4127 u115 115),Z244,Z244⟩,Z1231,(R (R Z2299 u47 47) u61 61),Z3589⟩,⟨Z631,Z1503,(R u34 (R u18 Z2557 18) 34),Z3831⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1742 98),(R u127 (R u119 Z2841 119) 127),Z3951⟩,⟨Z1076,Z2011,Z3196,Z4030⟩⟩,⟨⟨⟨Z318,Z4144,Z318,Z318⟩,(R u18 Z1297 18),Z2333,Z3633⟩,⟨Z692,Z1533,Z2653,(R Z3895 u76 76)⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),Z2922,(R Z3969 u79 79)⟩,⟨(R u82 Z1121 82),Z2045,Z3321,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4086,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1191,(R u107 Z2091 107),Z3460⟩,⟨⟨Z403,Z4164,Z403,Z403⟩,Z1411,Z2369,Z3741⟩,⟨Z777,(R (R Z1630 u31 31) u64 64),(R u119 Z2730 119),(R Z3918 u76 76)⟩,⟨(R u82 Z997 82),Z1903,Z2995,Z3997⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4105,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1216,(R u98 Z2160 98),Z3517⟩,⟨Z585,(R (R Z1473 u31 31) u61 61),Z2476,Z3803⟩,⟨Z795,(R u98 (R u65 Z1692 65) 98),Z2787,(R Z3936 u76 76)⟩,⟨Z1048,Z1955,(R u59 Z3074 59),Z4016⟩⟩,⟨⟨⟨Z276,Z4131,Z276,Z276⟩,Z1241,Z2309,Z3601⟩,⟨Z637,Z1509,(R u98 (R u82 Z2583 82) 98),Z3854⟩,⟨(R u82 (R u65 Z862 65) 82),Z1765,(R u119 (R Z2855 u115 115) 119),Z3956⟩,⟨(R u18 Z1083 18),Z2019,(R (R Z3201 u61 61) u64 64),Z4050⟩⟩,⟨⟨⟨Z336,Z4148,Z336,Z336⟩,(R u18 Z1305 18),Z2341,Z3642⟩,⟨Z700,Z1538,Z2671,Z3900⟩,⟨(R u82 Z912 82),Z1852,Z2946,(R Z3974 u79 79)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2052,Z3328,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4092 u115 115),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1198,(R Z2115 u73 73),Z3465⟩,⟨(R u1 Z423 1),(R u91 Z1424 91),Z2375,Z3759⟩,⟨Z781,Z1649,Z2753,(R Z3922 u76 76)⟩,⟨(R u82 Z1007 82),(R u34 Z1916 34),Z3004,Z4003⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4109,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1223,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3540⟩,⟨Z618,Z1490,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3813⟩,⟨Z818,(R u98 Z1730 98),Z2794,(R Z3940 u79 79)⟩,⟨Z1058,(R (R Z1983 u47 47) u55 55),(R u59 Z3081 59),Z4021⟩⟩,⟨⟨⟨Z287,(R Z4135 u115 115),Z287,Z287⟩,(R u91 Z1262 91),(R (R Z2325 u111 111) u125 125),Z3614⟩,⟨Z654,Z1516,(R u59 Z2602 59),Z3868⟩,⟨(R u18 Z887 18),Z1799,(R (R Z2883 u55 55) u64 64),Z3960⟩,⟨(R u82 Z1103 82),Z2026,(R (R Z3224 u125 125) u128 128),Z4055⟩⟩,⟨⟨⟨(R (R Z351 u67 67) u79 79),Z4152,(R (R Z351 u67 67) u79 79),(R (R Z351 u67 67) u79 79)⟩,(R u82 Z1325 82),Z2354,Z3682⟩,⟨Z712,Z1542,Z2693,Z3905⟩,⟨Z924,Z1867,(R (R Z2959 u123 123) u125 125),(R Z3978 u79 79)⟩,⟨Z1156,Z2056,Z3339,Z4072⟩⟩⟩,⟨⟨⟨⟨Z159,Z4096,Z159,Z159⟩,Z1202,(R u34 Z2126 34),Z3491⟩,⟨Z459,Z1433,Z2379,Z3764⟩,⟨Z785,(R (R Z1656 u95 95) u128 128),Z2767,(R Z3927 u76 76)⟩,⟨(R u82 Z1011 82),(R u98 Z1932 98),Z3016,Z4008⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4113,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1227,(R Z2247 u43 43),Z3553⟩,⟨Z622,(R (R Z1499 u95 95) u125 125),(R Z2537 u115 115),Z3826⟩,⟨(R (R Z825 u76 76) u79 79),(R u98 Z1736 98),Z2802,Z3946⟩,⟨Z1069,(R u119 Z1994 119),(R (R Z3119 u123 123) u128 128),Z4026⟩⟩,⟨⟨⟨Z310,Z4139,Z310,Z310⟩,(R Z1286 u73 73),Z2329,Z3618⟩,⟨(R (R Z667 u73 73) u79 79),Z1528,(R u59 Z2614 59),Z3877⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1814 34),(R Z2911 u128 128),(R Z3965 u79 79)⟩,⟨(R u82 Z1114 82),Z2039,(R Z3229 u128 128),(R Z4059 u115 115)⟩⟩,⟨⟨⟨Z377,(R Z4156 u115 115),Z377,Z377⟩,(R u91 Z1369 91),Z2359,Z3697⟩,⟨Z722,Z1548,Z2700,Z3910⟩,⟨(R u91 Z948 91),Z1882,(R (R Z2964 u123 123) u125 125),Z3982⟩,⟨(R Z1176 u95 95),Z2061,Z3380,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4083,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1188,Z2071,Z3451⟩,⟨⟨Z400,Z4161,Z400,Z400⟩,Z1394,Z2365,Z3735⟩,⟨(R (R Z748 u31 31) u47 47),Z1620,(R (R Z2724 u55 55) u61 61),Z3915⟩,⟨(R u18 Z974 18),Z1898,Z2989,Z3991⟩⟩,⟨⟨⟨Z194,Z4101,Z194,Z194⟩,Z1213,(R u34 Z2137 34),Z3500⟩,⟨Z472,(R (R Z1469 u31 31) u61 61),(R (R Z2458 u47 47) u64 64),Z3794⟩,⟨Z790,(R u34 (R u1 Z1668 1) 34),Z2779,(R Z3933 u76 76)⟩,⟨Z1032,(R u98 Z1948 98),(R u59 (R (R Z3042 u27 27) u43 43) 59),Z4013⟩⟩,⟨⟨⟨Z247,Z4128,Z247,Z247⟩,Z1232,(R (R Z2300 u47 47) u61 61),Z3591⟩,⟨Z632,Z1504,(R u34 (R u18 Z2560 18) 34),Z3832⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R Z1745 u66 66) 98),(R u127 (R u119 Z2846 119) 127),Z3952⟩,⟨(R u18 Z1077 18),Z2013,(R (R Z3198 u61 61) u64 64),Z4031⟩⟩,⟨⟨⟨Z320,Z4145,Z320,Z320⟩,(R u18 Z1299 18),Z2335,Z3635⟩,⟨Z694,Z1534,Z2654,Z3896⟩,⟨(R u82 Z907 82),(R u98 Z1838 98),(R u59 Z2926 59),(R Z3971 u79 79)⟩,⟨Z1126,Z2046,Z3323,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4089,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1192,(R u107 Z2093 107),Z3462⟩,⟨⟨Z404,Z4165,Z404,Z404⟩,Z1412,Z2370,Z3745⟩,⟨Z778,(R (R Z1631 u31 31) u64 64),(R u119 Z2738 119),(R (R Z3919 u76 76) u79 79)⟩,⟨(R u82 Z998 82),Z1905,Z2997,Z3998⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4106,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1217,(R u98 Z2161 98),Z3521⟩,⟨(R Z587 u11 11),Z1478,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3806⟩,⟨Z796,(R u98 (R u65 Z1694 65) 98),Z2788,(R Z3937 u76 76)⟩,⟨Z1051,Z1958,(R u59 Z3075 59),Z4018⟩⟩,⟨⟨⟨Z277,Z4132,Z277,Z277⟩,Z1242,Z2311,Z3602⟩,⟨Z638,Z1510,(R u98 (R u82 Z2586 82) 98),Z3857⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1770 u43 43),Z2859,Z3957⟩,⟨(R u18 Z1087 18),Z2020,Z3220,Z4051⟩⟩,⟨⟨⟨Z342,Z4149,Z342,Z342⟩,(R u18 Z1306 18),Z2342,Z3661⟩,⟨Z701,Z1539,Z2690,Z3902⟩,⟨(R u82 Z914 82),Z1854,Z2947,(R (R Z3975 u79 79) u115 115)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2053,Z3331,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4093,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1199,Z2117,Z3467⟩,⟨(R u1 Z424 1),(R u91 Z1425 91),Z2376,Z3761⟩,⟨Z782,(R Z1653 u95 95),Z2755,(R Z3924 u76 76)⟩,⟨(R u82 Z1008 82),(R u34 Z1917 34),Z3007,(R Z4005 u115 115)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4110,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1224,Z2236,Z3542⟩,⟨Z619,(R (R Z1495 u95 95) u125 125),(R (R Z2487 u108 108) u128 128),Z3816⟩,⟨Z819,(R u98 Z1731 98),Z2799,Z3942⟩,⟨Z1059,(R (R Z1984 u47 47) u55 55),Z3091,Z4022⟩⟩,⟨⟨⟨Z300,Z4136,Z300,Z300⟩,(R u91 Z1265 91),(R (R Z2326 u111 111) u125 125),Z3615⟩,⟨Z664,Z1525,(R u59 Z2603 59),Z3873⟩,⟨(R u18 Z890 18),(R u34 Z1810 34),(R (R Z2884 u55 55) u64 64),(R Z3961 u79 79)⟩,⟨(R u82 Z1107 82),Z2027,(R (R Z3225 u125 125) u128 128),Z4056⟩⟩,⟨⟨⟨Z353,(R Z4153 u115 115),Z353,Z353⟩,(R u82 Z1329 82),Z2356,Z3684⟩,⟨Z713,Z1545,(R Z2695 u115 115),Z3906⟩,⟨Z936,Z1874,(R (R Z2960 u123 123) u125 125),(R Z3979 u79 79)⟩,⟨(R u119 Z1159 119),Z2057,Z3341,(R Z4073 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),Z4097,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1205,(R u34 Z2128 34),Z3493⟩,⟨Z460,Z1438,Z2380,Z3773⟩,⟨Z786,(R (R Z1657 u95 95) u128 128),Z2768,(R Z3928 u76 76)⟩,⟨(R u82 Z1012 82),(R u98 Z1936 98),Z3017,Z4009⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4124,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1228,Z2276,Z3559⟩,⟨Z625,Z1500,(R Z2538 u115 115),Z3827⟩,⟨(R (R Z826 u76 76) u79 79),(R u98 Z1737 98),Z2804,Z3947⟩,⟨Z1071,(R u119 Z1996 119),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4027⟩⟩,⟨⟨⟨Z314,Z4140,Z314,Z314⟩,Z1288,Z2330,Z3619⟩,⟨(R (R Z670 u73 73) u79 79),Z1529,(R Z2617 u55 55),Z3878⟩,⟨(R u82 Z901 82),(R u98 Z1826 98),Z2912,(R Z3966 u79 79)⟩,⟨(R u82 Z1115 82),Z2041,Z3317,Z4060⟩⟩,⟨⟨⟨Z378,(R Z4157 u115 115),Z378,Z378⟩,(R u91 (R u75 Z1370 75) 91),Z2361,Z3703⟩,⟨Z723,Z1551,Z2710,Z3911⟩,⟨(R (R Z966 u67 67) u115 115),Z1887,Z2965,Z3985⟩,⟨Z1182,Z2062,Z3395,Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4084,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1189,Z2083,Z3452⟩,⟨⟨Z401,Z4162,Z401,Z401⟩,Z1406,Z2367,Z3738⟩,⟨(R (R (R Z749 u11 11) u31 31) u47 47),(R (R Z1628 u31 31) u64 64),(R (R Z2726 u55 55) u61 61),Z3916⟩,⟨(R u18 Z981 18),Z1900,Z2992,Z3992⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4102,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1214,(R u98 Z2148 98),Z3505⟩,⟨(R (R (R Z509 u66 66) u73 73) u76 76),(R (R Z1470 u31 31) u61 61),(R (R Z2459 u47 47) u64 64),Z3800⟩,⟨Z793,(R u34 (R u1 Z1669 1) 34),Z2781,(R (R Z3934 u76 76) u115 115)⟩,⟨Z1038,(R u98 Z1949 98),Z3071,Z4014⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4129,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1233,(R (R Z2302 u47 47) u61 61),Z3595⟩,⟨Z633,Z1506,(R u34 (R u18 Z2561 18) 34),Z3848⟩,⟨(R u18 (R u1 Z840 1) 18),Z1746,(R u127 (R u119 Z2847 119) 127),Z3954⟩,⟨(R u18 Z1081 18),Z2016,(R (R Z3199 u61 61) u64 64),Z4032⟩⟩,⟨⟨⟨Z329,Z4146,Z329,Z329⟩,(R u18 Z1302 18),Z2337,Z3639⟩,⟨Z695,Z1535,Z2664,(R Z3897 u79 79)⟩,⟨(R u82 Z909 82),(R u98 Z1841 98),(R u59 Z2927 59),(R Z3972 u79 79)⟩,⟨Z1129,Z2047,Z3325,Z4065⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z4090,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,Z1196,Z2096,Z3463⟩,⟨⟨(R u1 Z411 1),Z4166,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1413,Z2371,Z3756⟩,⟨Z779,Z1644,(R u119 Z2739 119),(R Z3920 u76 76)⟩,⟨(R u82 Z999 82),(R u34 Z1906 34),Z2998,Z3999⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4107,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1218,(R u98 Z2163 98),Z3536⟩,⟨(R Z588 u11 11),Z1479,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3808⟩,⟨Z797,(R u98 (R u65 Z1695 65) 98),Z2789,(R Z3938 u76 76)⟩,⟨Z1052,(R (R Z1979 u47 47) u55 55),(R u59 Z3079 59),Z4019⟩⟩,⟨⟨⟨Z281,Z4133,Z281,Z281⟩,Z1254,(R (R Z2323 u111 111) u125 125),Z3604⟩,⟨Z652,Z1513,(R u98 (R u82 Z2587 82) 98),Z3861⟩,⟨(R u82 (R u65 Z866 65) 82),(R u107 Z1777 107),(R (R Z2880 u55 55) u64 64),Z3958⟩,⟨(R u18 Z1088 18),Z2021,Z3221,Z4052⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u79 79),Z4150,(R (R Z347 u67 67) u79 79),(R (R Z347 u67 67) u79 79)⟩,(R u82 Z1319 82),Z2343,Z3668⟩,⟨Z707,Z1540,Z2691,Z3903⟩,⟨(R u82 (R Z916 u66 66) 82),Z1860,Z2948,(R Z3976 u79 79)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2054,Z3335,Z4070⟩⟩⟩,⟨⟨⟨⟨Z141,Z4094,Z141,Z141⟩,Z1200,(R u34 Z2119 34),Z3488⟩,⟨(R u1 Z426 1),(R u91 Z1427 91),Z2377,Z3762⟩,⟨Z783,(R (R Z1654 u95 95) u128 128),Z2756,(R Z3925 u76 76)⟩,⟨(R u82 Z1009 82),(R u34 Z1918 34),Z3013,(R Z4006 u115 115)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4111,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1225,Z2241,Z3543⟩,⟨Z620,(R (R Z1496 u95 95) u125 125),Z2488,Z3817⟩,⟨Z823,(R u98 Z1732 98),Z2800,Z3943⟩,⟨Z1063,(R u119 Z1987 119),Z3112,Z4024⟩⟩,⟨⟨⟨Z308,Z4137,Z308,Z308⟩,Z1268,(R Z2327 u125 125),Z3616⟩,⟨(R (R Z665 u73 73) u79 79),Z1526,(R u59 Z2608 59),Z3874⟩,⟨(R u18 Z891 18),(R u34 Z1811 34),(R u119 Z2891 119),(R Z3962 u79 79)⟩,⟨(R u82 Z1109 82),Z2028,(R (R Z3226 u125 125) u128 128),Z4057⟩⟩,⟨⟨⟨Z357,(R Z4154 u115 115),Z357,Z357⟩,(R u82 Z1332 82),Z2357,Z3686⟩,⟨Z718,Z1546,(R Z2696 u115 115),Z3908⟩,⟨(R Z938 u27 27),Z1875,(R (R Z2961 u123 123) u125 125),(R Z3980 u79 79)⟩,⟨(R u119 Z1162 119),Z2058,Z3357,Z4074⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),Z4098,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1210,(R u34 Z2131 34),Z3495⟩,⟨Z462,(R Z1446 u76 76),Z2381,Z3774⟩,⟨Z787,Z1659,Z2773,(R Z3930 u76 76)⟩,⟨Z1021,(R u98 Z1937 98),(R u63 (R u59 Z3019 59) 63),Z4010⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4125,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1229,Z2285,Z3560⟩,⟨Z628,Z1501,Z2541,Z3829⟩,⟨(R (R Z828 u76 76) u79 79),(R u98 Z1739 98),(R u127 (R u119 Z2834 119) 127),Z3948⟩,⟨Z1072,(R u119 Z2003 119),(R (R (R Z3122 u108 108) u123 123) u128 128),(R Z4028 u115 115)⟩⟩,⟨⟨⟨Z315,(R Z4141 u115 115),Z315,Z315⟩,(R u18 Z1290 18),Z2331,Z3620⟩,⟨Z681,Z1530,Z2647,Z3879⟩,⟨(R u82 Z902 82),(R u98 Z1828 98),(R u59 Z2915 59),(R Z3967 u79 79)⟩,⟨(R u82 Z1119 82),Z2042,Z3318,Z4061⟩⟩,⟨⟨⟨Z387,Z4158,Z387,Z387⟩,(R u91 (R u75 Z1375 75) 91),Z2362,Z3704⟩,⟨(R (R Z745 u11 11) u31 31),Z1552,Z2719,(R Z3912 u115 115)⟩,⟨Z970,Z1888,Z2972,Z3986⟩,⟨Z1184,Z2063,Z3405,Z4078⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
