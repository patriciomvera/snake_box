import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2521993 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 11677769774) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879653513) (lf 114912858267791) (lf 7852466233)) (node (lf 43433863553039) (lf 26941189333009) (lf 1777875) (lf 3178789)) (node (lf 2080579607) (lf 32439015923739) (lf 1135030266232520916) (lf 3539297)) (node (lf 18144022454287) (lf 5973286983) (lf 129758144512202) (lf 102264782405656))) (node (node (node (lf 11208302727) (lf 13825065027) (lf 11208302727) (lf 11208302727)) (lf 90068884532266470469812234) (lf 53331750395921) (lf 139104597410012)) (node (lf 96217938927759) (lf 11879653521) (lf 15101272277) (lf 3178801)) (node (lf 48929945346057) (lf 33539064504349) (lf 53332287299617) (lf 3441009)) (node (lf 18144022437905) (lf 50033081294923) (lf 110016824881924623227781164) (lf 548892))) (node (node (node (lf 110511187435657) (lf 128657491050586) (lf 110511187435657) (lf 110511187435657)) (lf 3020251149) (lf 132506252353737) (lf 3219847)) (node (lf 82209907429028706310520840) (lf 102266662445218) (lf 12765570287405265141786) (lf 3350935)) (node (lf 50029859676187) (lf 1135011022429913260) (lf 860261) (lf 3391869)) (node (lf 10773348927599370633250) (lf 981897982156300426) (lf 62129454063665) (lf 119857371365406))) (node (node (node (lf 10403045515) (lf 16912449637) (lf 10403045515) (lf 10403045515)) (lf 26941189316623) (lf 5973385299) (lf 3244303)) (node (lf 10134659219) (lf 3825623079) (lf 68725718605901) (lf 3490127)) (node (lf 120409073868947) (lf 1876169) (lf 7584161833) (lf 95667175669776)) (node (lf 385063) (lf 15906513101) (lf 1666395641519816754) (lf 15033720928)))) (node (node (node (node (lf 1204363) (lf 11677876270) (lf 1204363) (lf 1204363)) (lf 15637749897) (lf 114363102478478) (lf 1693423836420833336)) (node (lf 25840603750407) (lf 11879702701) (lf 1728711) (lf 3326245)) (node (lf 10256524826167014998022) (lf 1414162721943142426) (lf 6510338139) (lf 3457383)) (node (lf 10551960966121102983190) (lf 14027399367) (lf 129207784521898) (lf 123155503644696))) (node (node (node (lf 13355835527) (lf 16107044931) (lf 13355835527) (lf 13355835527)) (lf 129205167038635) (lf 101553901283135817486237712) (lf 1139544861982818492)) (node (lf 113810124955787) (lf 8855234388183685070992) (lf 14564270233) (lf 3424567)) (node (lf 119309428007061) (lf 68723570860061) (lf 106390194929471083827036192) (lf 3391859)) (node (lf 53328528777241) (lf 50033081278475) (lf 139104127639757) (lf 827420))) (node (node (node (lf 900812294652502150) (lf 15033213024) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315365933) (lf 8855378520966094717072) (lf 3293443)) (node (lf 114910844559503) (lf 4094107701) (lf 120410684874907) (lf 3227973)) (node (lf 50031738724379) (lf 1540280) (lf 1908965) (lf 3359103)) (node (lf 1417385) (lf 5436448843) (lf 13577380161131920359472) (lf 128653464518686))) (node (node (node (lf 13624369291) (lf 138554169589866) (lf 13624369291) (lf 13624369291)) (lf 1360113478899384334) (lf 7852466261) (lf 3277079)) (node (lf 12013723795) (lf 170428060811302) (lf 68725987057741) (lf 3277139)) (node (lf 981886983952621714) (lf 125358554317000) (lf 7584161833) (lf 123154966773776)) (node (lf 92370185240710) (lf 1695823) (lf 8389566579) (lf 15704809578)))) (node (node (node (node (lf 1105927) (lf 119859250413626) (lf 1105927) (lf 1105927)) (lf 58827026571307) (lf 53331750412365) (lf 68727329366077)) (node (lf 81605370651179753903570950) (lf 97318524493969) (lf 118761350283414) (lf 3260715)) (node (lf 10671562903) (lf 102816351084699) (lf 6376087583) (lf 3457387)) (node (lf 87421577519247) (lf 14564335817) (lf 62129722712109) (lf 131951596797976))) (node (node (node (lf 7305658333200028598407) (lf 13825253454) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129205167022219) (lf 123709085573321) (lf 8658067569)) (node (lf 113811198697607) (lf 63225878454323) (lf 52233044189267) (lf 3359035)) (node (lf 972878684850667668) (lf 11658900734476825231388) (lf 15101296856) (lf 3408249)) (node (lf 352291) (lf 99740291233316286277107722) (lf 139104127393965) (lf 933916))) (node (node (node (lf 2885804043) (lf 15033319520) (lf 2885804043) (lf 2885804043)) (lf 12685025453) (lf 63227623530515) (lf 3449251)) (node (lf 936845489248256140) (lf 12685058227) (lf 120960977551514) (lf 3162439)) (node (lf 50029859659787) (lf 581699) (lf 7047012391) (lf 3473791)) (node (lf 1876141) (lf 6241787981) (lf 132506990739664) (lf 11677319203))) (node (node (lf 112161729912970) (lf 792729753094504590) (lf 16443416787) (lf 3375389)) (node (lf 14161436819) (lf 1515577) (lf 123709890978005) (lf 3473755)) (node (lf 51129237069837) (lf 12027628456416746422278) (lf 1925227) (lf 131951059927056)) (node (lf 3825606697) (lf 52232104534087) (lf 8389566549) (lf 1335410)))) (node (node (node (node (lf 4764917767) (lf 128655343566906) (lf 4764917767) (lf 4764917767)) (lf 58827026554891) (lf 62128917192783) (lf 14020102025498824769596)) (node (lf 113809185431691) (lf 132503030849681) (lf 5973385241) (lf 3440943)) (node (lf 711652314142883974) (lf 103366643761306) (lf 53332690051153) (lf 3342701)) (node (lf 87421510402190) (lf 14564270217) (lf 68727060930637) (lf 286748))) (node (node (node (lf 92918464454791) (lf 13825359950) (lf 92918464454791) (lf 92918464454791)) (lf 8633913991695749628042) (lf 123709085573265) (lf 8657969249)) (node (lf 7600842263877932630150) (lf 7717937171) (lf 50033349713947) (lf 3506491)) (node (lf 1269787) (lf 139100906021045) (lf 7718396003) (lf 3539321)) (node (lf 1400995) (lf 129207314800843) (lf 9298240007367613317292) (lf 95668115193886))) (node (node (node (lf 5033517067) (lf 16107044965) (lf 5033517067) (lf 5033517067)) (lf 15906218125) (lf 14698586323) (lf 3383707)) (node (lf 1812127763) (lf 16443187381) (lf 53332555817037) (lf 3162443)) (node (lf 120407194820755) (lf 630857) (lf 196819158614054) (lf 9663905808)) (node (lf 3154452519) (lf 14832738507) (lf 1085497268139327664) (lf 13825064995))) (node (node (lf 17043571204103) (lf 96218677297294) (lf 16443482325) (lf 3440927)) (node (lf 116560313360530) (lf 12416622745) (lf 139103053766861) (lf 3375457)) (node (lf 85835946946058649289785356) (lf 13893165191) (lf 1630362445917470762) (lf 86871619387416)) (node (lf 11879653543) (lf 12322848423588720590862) (lf 134705476960436) (lf 11677491246))))) (node (node (node (node (node (lf 1138823) (lf 15369355310) (lf 1138823) (lf 1138823)) (lf 15637815465) (lf 113813078204559) (lf 7047159865)) (node (lf 25840603750411) (lf 62125695688745) (lf 1777863) (lf 3195173)) (node (lf 1677910023) (lf 1414163272303001642) (lf 1135030266232520908) (lf 3359079)) (node (lf 18144022421519) (lf 7047028807) (lf 129758144512170) (lf 10201096216))) (node (node (node (lf 13355786375) (lf 15033172035) (lf 13355786375) (lf 13355786375)) (lf 102816082665643) (lf 62128917192777) (lf 139104597409980)) (node (lf 113810124972175) (lf 16174686377) (lf 14564368537) (lf 3309875)) (node (lf 84628054252200188107210772) (lf 68723570860085) (lf 106390194929471084095537232) (lf 3457393)) (node (lf 53328528793625) (lf 58829174317131) (lf 139104396091627) (lf 13825064988))) (node (node (node (lf 110512261177481) (lf 131956025983066) (lf 110512261177481) (lf 110512261177481)) (lf 7315234859) (lf 123709085524113) (lf 3227907)) (node (lf 82209907429036952849072140) (lf 98968060313746) (lf 121510733439179) (lf 3547567)) (node (lf 32437539397651) (lf 12685090993) (lf 893029) (lf 3416479)) (node (lf 1384611) (lf 1053955576194228362) (lf 13577380161132188991568) (lf 123155906297886))) (node (node (node (lf 11476787339) (lf 16913309820) (lf 11476787339) (lf 11476787339)) (lf 25841409253391) (lf 6241820755) (lf 3375377)) (node (lf 10403094675) (lf 3825623063) (lf 68725718605853) (lf 3211601)) (node (lf 120409073868939) (lf 1745101) (lf 860233) (lf 102264245534736)) (node (lf 3154436103) (lf 14027432077) (lf 1666395641519685682) (lf 1876003)))) (node (node (node (node (lf 1335435) (lf 138550143057966) (lf 1335435) (lf 1335435)) (lf 8560118009301034123400) (lf 114363102445710) (lf 1693423835615526968)) (node (lf 43432789794823) (lf 97318524526737) (lf 14161600663) (lf 3522857)) (node (lf 87421443301523) (lf 103916399648939) (lf 6510338127) (lf 3359083)) (node (lf 10551960966121102983182) (lf 14564270279) (lf 1941613) (lf 10201374744))) (node (node (node (lf 11208417415) (lf 933955) (lf 11208417415) (lf 11208417415)) (lf 102816082649227) (lf 123709085573325) (lf 1056863)) (node (lf 113811198697611) (lf 1466419) (lf 123709622493337) (lf 3473719)) (node (lf 119309428007049) (lf 68723570810909) (lf 106390194929469984315408416) (lf 3424627)) (node (lf 53328528777233) (lf 58829174300683) (lf 139104127639725) (lf 1875996))) (node (node (node (lf 900812294652559497) (lf 15369764960) (lf 900812294652559497) (lf 900812294652559497)) (lf 11879686315) (lf 8855446076609772716176) (lf 3326211)) (node (lf 792713258540826760) (lf 7852204085) (lf 120960977617098) (lf 3260741)) (node (lf 32437673615379) (lf 1540272) (lf 1941733) (lf 3383707)) (node (lf 1482921) (lf 6241755211) (lf 132507057856721) (lf 131951999451166))) (node (node (node (lf 13624500363) (lf 16107061360) (lf 13624500363) (lf 13624500363)) (lf 1360112928808026126) (lf 6241820693) (lf 3375385)) (node (lf 14161207443) (lf 170428060811286) (lf 53332555702301) (lf 3342675)) (node (lf 981886983952621706) (lf 1630279) (lf 132506789159081) (lf 9664503824)) (node (lf 1384489) (lf 44535523139655) (lf 7852679253) (lf 16107044899)))) (node (node (node (node (lf 1543626759) (lf 123157785346106) (lf 1543626759) (lf 1543626759)) (lf 58827831877675) (lf 62127843434573) (lf 68726792364093)) (node (lf 81605370723237347941498886) (lf 132503030849705) (lf 1777753) (lf 3309867)) (node (lf 10268893319) (lf 846779546229620890) (lf 6375989279) (lf 3178861)) (node (lf 10671571094) (lf 15638077641) (lf 68726792478797) (lf 10201481240))) (node (node (node (lf 1122313) (lf 15369617486) (lf 1122313) (lf 1122313)) (lf 6862972516324592599178) (lf 132505178595529) (lf 8658067553)) (node (lf 113811198828687) (lf 63225475784723) (lf 52233044189211) (lf 3391803)) (node (lf 7969822186296669536392) (lf 12685107381) (lf 15101296848) (lf 3424633)) (node (lf 417827) (lf 120410416455883) (lf 9298240007368016167116) (lf 16912449564))) (node (node (node (lf 5033287691) (lf 138553498501216) (lf 5033287691) (lf 5033287691)) (lf 15906250925) (lf 63228026183699) (lf 3482023)) (node (lf 936845489248256136) (lf 16443154611) (lf 120410617757850) (lf 3211591)) (node (lf 50031738740763) (lf 614467) (lf 196819561496646) (lf 3506559)) (node (lf 1876149) (lf 7315529805) (lf 132506990739632) (lf 11678277678))) (node (node (lf 1171471) (lf 96768768688294) (lf 14832836821) (lf 3490077)) (node (lf 7748434236364146507923) (lf 466997) (lf 123709890977997) (lf 3490139)) (node (lf 51131384569883) (lf 13893181639) (lf 59930565173291) (lf 9664610320)) (node (lf 7046832169) (lf 43435743043599) (lf 8389566517) (lf 16912449571)))) (node (node (node (node (lf 4765048839) (lf 131953878499386) (lf 4765048839) (lf 4765048839)) (lf 58827831861259) (lf 53331750412305) (lf 14020102025498287898684)) (node (lf 87420906365063) (lf 11879686289) (lf 6510288969) (lf 3457327)) (node (lf 1253401) (lf 846779546229620890) (lf 53332690051105) (lf 3285391)) (node (lf 18144022470681) (lf 15638012041) (lf 68727060930605) (lf 1335324))) (node (node (node (lf 110510650499207) (lf 138552290541646) (lf 110510650499207) (lf 110510650499207)) (lf 1417261) (lf 132505178595473) (lf 3162371)) (node (lf 7600842271574514024582) (lf 92487031319405306755432466) (lf 12765570287955625001034) (lf 3522875)) (node (lf 17044376608787) (lf 139100906021037) (lf 15302680738) (lf 3187075)) (node (lf 1466531) (lf 120410416439435) (lf 1974385) (lf 102265185058846))) (node (node (node (lf 9597722763) (lf 16108003440) (lf 9597722763) (lf 9597722763)) (lf 1433647) (lf 14698569875) (lf 3326217)) (node (lf 5570224147) (lf 12685058197) (lf 68725987057755) (lf 3244363)) (node (lf 102815008776331) (lf 11953940565911115726914) (lf 1908841) (lf 86871082516496)) (node (lf 3154452519) (lf 15906480331) (lf 64329148424243) (lf 13825761358))) (node (node (lf 25839664226311) (lf 1450033) (lf 14832803989) (lf 3473695)) (node (lf 116560313385109) (lf 12416524441) (lf 139103322218709) (lf 3440993)) (node (lf 85837127663781805736280076) (lf 113263121064070) (lf 1630362445917274154) (lf 10200834072)) (node (lf 12416524455) (lf 12322848423038629232654) (lf 1135041811574325428) (lf 113261375242286))))) (node (node (node (node (node (lf 1204359) (lf 128654538260526) (lf 1204359) (lf 1204359)) (lf 12416524425) (lf 114363102478534) (lf 1693423836420964440)) (node (lf 43432789794827) (lf 62125695688721) (lf 14564253847) (lf 3227941)) (node (lf 2080563219) (lf 1414163272303001626) (lf 1135028616763703500) (lf 3408231)) (node (lf 17044242358287) (lf 5973352521) (lf 1062978719843958954) (lf 113259898847256))) (node (node (node (lf 10134610055) (lf 1876035) (lf 10134610055) (lf 10134610055)) (lf 96218878664843) (lf 53331750363153) (lf 139104597278908)) (node (lf 113811198713999) (lf 132503030800529) (lf 15101272265) (lf 3359031)) (node (lf 84628054252200188107210760) (lf 33539064438813) (lf 106390194929471084095537184) (lf 3482023)) (node (lf 53328528793617) (lf 58829040082955) (lf 132507057873101) (lf 14630469660))) (node (node (node (lf 110512261243017) (lf 14630666330) (lf 110512261243017) (lf 110512261243017)) (lf 4094042157) (lf 132506252353681) (lf 3260675)) (node (lf 97316511015049) (lf 1482805) (lf 121510733439131) (lf 3178821)) (node (lf 50029725442067) (lf 12617973936) (lf 958565) (lf 3441021)) (node (lf 1417379) (lf 1053962173263995018) (lf 13577380161132188991536) (lf 10604027934))) (node (node (node (lf 13624270987) (lf 131957099724906) (lf 13624270987) (lf 13624270987)) (lf 1360113478899417126) (lf 7852433491) (lf 3490065)) (node (lf 12013707411) (lf 3825524759) (lf 68725987057749) (lf 3244369)) (node (lf 837756402512576650) (lf 1876173) (lf 860201) (lf 113259361976336)) (node (lf 96218610196615) (lf 15906611405) (lf 1666395090623021106) (lf 1876131)))) (node (node (node (node (lf 1335443) (lf 12482797626) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 113813011087502) (lf 2072701)) (node (lf 43433863536647) (lf 132503030849709) (lf 1728663) (lf 3162411)) (node (lf 10268893331) (lf 103916399648923) (lf 6510338079) (lf 3391851)) (node (lf 10551960966121102950414) (lf 15638012103) (lf 68727060930667) (lf 15369175064))) (node (node (node (lf 13355901063) (lf 119860592590926) (lf 13355901063) (lf 13355901063)) (lf 129205167055019) (lf 132505178595533) (lf 25636634718)) (node (lf 96217938911367) (lf 3959857203) (lf 123709622395033) (lf 3506487)) (node (lf 828746454143238280) (lf 68723570745373) (lf 123709890961617) (lf 3252619)) (node (lf 53328528744465) (lf 58829979607051) (lf 139104396091597) (lf 15704342556))) (node (node (node (lf 1138699) (lf 128657893703776) (lf 1138699) (lf 1138699)) (lf 12684992683) (lf 1728595) (lf 3350935)) (node (lf 936828446616682632) (lf 7852236853) (lf 990912328639266970) (lf 3293509)) (node (lf 50029859659795) (lf 1507504) (lf 2007269) (lf 3408255)) (node (lf 1876137) (lf 7315497035) (lf 132507057856689) (lf 10604134430))) (node (node (node (lf 7453250302387237781643) (lf 138554572243056) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318524510375) (lf 14564368595) (lf 3490073)) (node (lf 12013756563) (lf 170428060712982) (lf 68725987057693) (lf 3359067)) (node (lf 981886983751221386) (lf 5302198343) (lf 131957033566376) (lf 15369109520)) (node (lf 3825541159) (lf 44535523139599) (lf 7852679221) (lf 16107462768)))) (node (node (node (node (lf 2617368583) (lf 12483076154) (lf 2617368583) (lf 2617368583)) (lf 32438747488267) (lf 53331750412361) (lf 14020102025498824900700)) (node (lf 87420906365067) (lf 11879702673) (lf 6510288981) (lf 3359023)) (node (lf 10671546515) (lf 103366643826858) (lf 1843297) (lf 3244397)) (node (lf 10671571086) (lf 14027399305) (lf 68726792478765) (lf 138548666662936))) (node (node (node (lf 9740205152083657170950) (lf 128656685744206) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 8633859947400709554314) (lf 114912858284177) (lf 1056881)) (node (lf 6420178585566483398790) (lf 3959840787) (lf 51133398212635) (lf 3440955)) (node (lf 972878684850667656) (lf 12685107373) (lf 15101264080) (lf 3449251)) (node (lf 811043) (lf 129206509478091) (lf 8855504637150434525356) (lf 10603487262))) (node (node (node (lf 2885902347) (lf 15704342629) (lf 2885902347) (lf 2885902347)) (lf 12684992653) (lf 12470404363979179180050) (lf 3514795)) (node (lf 936845489248239752) (lf 12685090997) (lf 1810525) (lf 3260743)) (node (lf 85232590957988797898440714) (lf 680003) (lf 196819561496614) (lf 3539327)) (node (lf 1026919682631073954) (lf 7315628109) (lf 132506990543024) (lf 12482723875))) (node (node (lf 17043571204107) (lf 96768768688270) (lf 16443449557) (lf 3359007)) (node (lf 10182981059645284720658) (lf 466985) (lf 139103322218715) (lf 3244381)) (node (lf 51131384602653) (lf 113812943986823) (lf 59930564976683) (lf 138548129792016)) (node (lf 7046897705) (lf 12322848423588720623686) (lf 139104664330421) (lf 16912769148)))) (node (node (node (node (lf 9597689991) (lf 12483182650) (lf 9597689991) (lf 9597689991)) (lf 90067113590792198824411146) (lf 62127843434513) (lf 139104664395965)) (node (lf 96216999387271) (lf 16174686381) (lf 6510288921) (lf 3506479)) (node (lf 31338296188951) (lf 102816283967642) (lf 53332555800657) (lf 3375473)) (node (lf 18144022470673) (lf 8560262142083443769480) (lf 110016382146554406048989228) (lf 11677319196))) (node (node (node (lf 92919001325703) (lf 123159932829786) (lf 92919001325703) (lf 92919001325703)) (lf 3288703019) (lf 132506252353741) (lf 3187075)) (node (lf 1187857) (lf 102816485367955) (lf 12765570287955625000986) (lf 3178813)) (node (lf 17044376608779) (lf 16980091061) (lf 1876069) (lf 3219847)) (node (lf 1859747) (lf 129206509461643) (lf 62129722695761) (lf 10603749406))) (node (node (node (lf 10403029131) (lf 933989) (lf 10403029131) (lf 10403029131)) (lf 26941189349415) (lf 119860996235410) (lf 3178765)) (node (lf 3422773267) (lf 16443220149) (lf 53332555816989) (lf 3342667)) (node (lf 120407194820747) (lf 1679561) (lf 925801) (lf 9663963152)) (node (lf 335911) (lf 13758980237) (lf 63228563054643) (lf 14631067738))) (node (node (lf 25840603766799) (lf 26941189365777) (lf 9003002018649834406036) (lf 3490079)) (node (lf 1237015) (lf 101716906541208) (lf 139103322218701) (lf 3490145)) (node (lf 1302559) (lf 1646665) (lf 1630361895557480490) (lf 10939990040)) (node (lf 15637749927) (lf 114912858300615) (lf 7852597337) (lf 119858445107246))))) (node (node (node (node (node (lf 1335431) (lf 131953073193006) (lf 1335431) (lf 1335431)) (lf 15637881001) (lf 936862535504150670) (lf 1693423836420964408)) (node (lf 43433863536651) (lf 11216124826914660876304) (lf 1777815) (lf 3309861)) (node (lf 2080563207) (lf 1414163272302936090) (lf 1135030266232471756) (lf 3424615)) (node (lf 10551681742394114621454) (lf 7047094345) (lf 129758144315562) (lf 119856968712216))) (node (node (node (lf 11208351879) (lf 15704342595) (lf 11208351879) (lf 11208351879)) (lf 129204361732267) (lf 62128917192721) (lf 139104060407996)) (node (lf 96217938911371) (lf 16174686353) (lf 15101272217) (lf 3408183)) (node (lf 101715094462601) (lf 68723570860077) (lf 106390194929471084095471648) (lf 3359091)) (node (lf 18143888220177) (lf 58829979639883) (lf 132507057873069) (lf 15033171996))) (node (node (node (lf 900812294115631238) (lf 138553095848026) (lf 900812294115631238) (lf 900812294115631238)) (lf 7315267629) (lf 8265082710607389065360) (lf 3285391)) (node (lf 114908697059465) (lf 3825639475) (lf 121510733373595) (lf 3195205)) (node (lf 32437539397643) (lf 12617973936) (lf 1876195) (lf 3539325)) (node (lf 1482915) (lf 1679437) (lf 13577380161132188794928) (lf 15369224222))) (node (node (node (lf 11476885643) (lf 15704408170) (lf 11476885643) (lf 11476885643)) (lf 1360113478899417102) (lf 6241853525) (lf 3178773)) (node (lf 10403111059) (lf 3422871575) (lf 53332555767837) (lf 3162451)) (node (lf 981871590588432522) (lf 1876181) (lf 7584161865) (lf 119856431841296)) (node (lf 95668787273890) (lf 15906480269) (lf 2007157) (lf 15704342563)))) (node (node (node (node (lf 89070240874630) (lf 113262180548666) (lf 89070240874630) (lf 89070240874630)) (lf 32438747504683) (lf 1712209) (lf 68727329366109)) (node (lf 43433863667727) (lf 11879702697) (lf 1630359) (lf 3244331)) (node (lf 87421443301511) (lf 103916399583387) (lf 6376087631) (lf 3441003)) (node (lf 10551960965571011592206) (lf 13490512009) (lf 62129722712141) (lf 128653061865496))) (node (node (node (lf 13356032135) (lf 123159127523406) (lf 13356032135) (lf 13356032135)) (lf 129204361715851) (lf 114912858316945) (lf 1056893)) (node (lf 113810124955783) (lf 7717953587) (lf 1794139) (lf 3522871)) (node (lf 972861642219094152) (lf 11658617006051033448476) (lf 123709823844560) (lf 3375481)) (node (lf 319523) (lf 99740291179273090748661770) (lf 139104396091565) (lf 16107044892))) (node (node (node (lf 1812062219) (lf 131956428636256) (lf 1812062219) (lf 1812062219)) (lf 15906218155) (lf 63228026200147) (lf 3416479)) (node (lf 7674638247921714299016) (lf 12416622771) (lf 120960977617050) (lf 3342661)) (node (lf 32437673615371) (lf 12617973936) (lf 7047241799) (lf 3441023)) (node (lf 1482925) (lf 5167996941) (lf 132507057660081) (lf 138549069316126))) (node (node (node (lf 9887797121270329483274) (lf 16912449650) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 97318524510351) (lf 14832804051) (lf 3244315)) (node (lf 14161240211) (lf 170427658059798) (lf 105181121517887267174711324) (lf 3391835)) (node (lf 51129237069845) (lf 5302181895) (lf 128108407095464) (lf 128652524994576)) (node (lf 7046766631) (lf 44535523106831) (lf 68727329415221) (lf 933923)))) (node (node (node (node (lf 4764852231) (lf 15369453626) (lf 4764852231) (lf 4764852231)) (lf 58827831894059) (lf 62127843434569) (lf 14020102025498824900668)) (node (lf 96216999387275) (lf 16174686383) (lf 53332287332377) (lf 3408175)) (node (lf 10671546503) (lf 103366643826842) (lf 53332690051161) (lf 3309933)) (node (lf 10671538318) (lf 15638143177) (lf 59930564993069) (lf 10603446300))) (node (node (node (lf 84122371432583) (lf 131955220676686) (lf 84122371432583) (lf 84122371432583)) (lf 8633913990596238000266) (lf 132506252353743) (lf 1056865)) (node (lf 7600770206283894702214) (lf 7718002739) (lf 52232909905995) (lf 3473723)) (node (lf 972878684850651272) (lf 16980091067) (lf 1859683) (lf 3473785)) (node (lf 1368227) (lf 129207314784459) (lf 9298226494919463764140) (lf 10940039198))) (node (node (node (lf 5033385995) (lf 15705350250) (lf 5033385995) (lf 5033385995)) (lf 15906349229) (lf 12470512450370236071954) (lf 3547567)) (node (lf 1204243) (lf 12416622741) (lf 53332555817045) (lf 3342663)) (node (lf 102815008776339) (lf 811075) (lf 196819561267238) (lf 83572547584016)) (node (lf 1368103) (lf 14027432139) (lf 132506722107568) (lf 12483584058))) (node (node (lf 25839664226315) (lf 96768768655502) (lf 14564368533) (lf 3408159)) (node (lf 117108257235091) (lf 466969) (lf 139103053766869) (lf 3318163)) (node (lf 51131384569877) (lf 13490512007) (lf 1630362445917470794) (lf 10200776728)) (node (lf 89464347826477860678582280) (lf 12322848423588720623630) (lf 138554908639412) (lf 102266258800686)))) (node (node (node (node (lf 10134560903) (lf 138550948364346) (lf 10134560903) (lf 10134560903)) (lf 90068884478223274941366282) (lf 62128917192781) (lf 139104127525053)) (node (lf 113809185431687) (lf 132503030833297) (lf 5973286937) (lf 3522863)) (node (lf 48930482233367) (lf 1548349) (lf 53332555800609) (lf 3408241)) (node (lf 53328528793629) (lf 1663051) (lf 110016824868412175078228012) (lf 12482723868))) (node (node (node (lf 92919001391241) (lf 15369715802) (lf 92919001391241) (lf 92919001391241)) (lf 4094009387) (lf 123709085556881) (lf 3195139)) (node (lf 44533509398543) (lf 837768498751226002) (lf 12765570287955624935450) (lf 3326269)) (node (lf 32437673631771) (lf 16980091053) (lf 827491) (lf 3375485)) (node (lf 434221) (lf 129207314768011) (lf 62129722695729) (lf 113260301500446))) (node (node (node (lf 13624254603) (lf 1876082) (lf 13624254603) (lf 13624254603)) (lf 26941189349391) (lf 1744981) (lf 3211535)) (node (lf 5570453523) (lf 16443154581) (lf 68725718605909) (lf 3457359)) (node (lf 120409073901723) (lf 1745097) (lf 7584161865) (lf 10939924496)) (node (lf 3154436103) (lf 14832771277) (lf 1666395641519816786) (lf 15033172003))) (node (node (lf 43432789811215) (lf 62125695688749) (lf 14564352199) (lf 3522847)) (node (lf 1677910035) (lf 1531963) (lf 1008927827197329612) (lf 3514795)) (node (lf 18144022454295) (lf 5436416071) (lf 130307900137643) (lf 95667712540696)) (node (lf 12416589993) (lf 114912858300559) (lf 7852597305) (lf 123156980039726))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c63b482850ffd 0x21ce0d781b50aa9 0x102243ac39106d1 0x1c0a43bc40d0712) (w 0x1cd434c48798e96 0x213c24e879090f7 0x21fe217840890fb 0x1c82440c7350e65)) (q (w 0x1724441c7330e6a 0x12a41b448858c0e 0x22263a58694910f 0x222e39987350df5) (w 0x1574302488d8a52 0x19643a4862c911f 0x224e3a5872e9123 0x1d2244ac74b0df1))) (q (q (w 0x226637c88978e96 0x2276294889b8c5a 0x154c44fc8790e5d 0x1ac2450c55d111e) (w 0x109c3ad48a38e96 0x1bdc34348a58f96 0x229e1ad81c10d9a 0x1564454c6530e11)) (q (w 0x225e44b872e9157 0x224c35248ad8c5a 0x22be1dc84ca9127 0x22c60128065001d) (w 0x1c72459c3d710e9 0x22de3a488b58e96 0x10be217843506d1 0xc2445c88b0c11)))) (q (q (q (w 0x19fa45cc3ff072a 0x1cb438a48bb8cae 0x167e1ad859f0d92 0x9e2332c6ff0cc9) (w 0x78413248bd845a 0x23061068318917f 0x1eba461c8890e39 0x18b2462c84309ba)) (q (w 0x195c3aa47538ea6 0x19ea33fc67f0c5a 0x652463c69b0e4a 0x232e0cb88c981ce) (w 0x23363dc822d0f75 0x62a467c10f032d 0x14343e048d182a6 0x14443e148d38a12))) (q (q (w 0x99a469c8d3107a 0xe342b748d5842e 0x1c0e45a870291af 0x157430588830b89) (w 0xda246cc62f0b1a 0x231c0c548db885a 0x68c080818c91bb 0xafe16782be91bf)) (q (w 0x2386126824f0c45 0x22ca471c5a30ba1 0x133c298853308da 0x168c2c048e589a2) (w 0x23a617c81d491cf 0x14d2475c4ad0a69 0x4440c948ed886e 0x23c6088819691df))))) (q (q (q (q (w 0x652479c8ef0f71 0x44409748f58166 0x196439f48f7894e 0x23ee37f86fc91f3) (w 0x14d236fc7250dbd 0x1bfc37048fd8882 0x1aa247fc69d0dc3 0x1d2c37649018ca2)) (q (w 0x240e32a86b88ddb 0x19dc482c7430d65 0x240e48186f2920f 0x3a484c7dd001d) (w 0x1f84007490b8fea 0x243e3eb800e921b 0xd34488c2510681 0x10c41b449138692))) (q (q (w 0x14d427e84fb122b 0x116c00749178a62 0x245627989149233 0x18b248dc4a70a61) (w 0x10ac299474f8e9e 0x12ac48ec36909fa 0xda248fc917095a 0xd2a490c4fd09f6)) (q (w 0xcfc313892384a6 0x23a617d88e8924b 0x249e27c83b309a1 0x20b2251c4a3110d) (w 0x20b2443c7fd0166 0x1a6a494c9090152 0x2a4417492b8ca6 0x222439f492d921a)))) (q (q (q (w 0x20bc05987fe9113 0x246648c84d2925f 0x5a60b5800902d1 0x3a0b5c42b06d1) (w 0x24c61b487e58fca 0x24ce4258509107d 0x24d64298509108d 0x24de304889305d9)) (q (w 0x19f417686550d59 0x152c2a686209273 0x24f645a86749277 0x188249fc9010cf1) (w 0x25061b485f907c2 0x1a6c4a1c7250ea1 0x2516134869b8c5a 0x9d234fc6570d3d))) (q (q (w 0xa241a54225844a 0x13e41b44947867e 0x252e3a187409293 0x149a33ec6550cf9) (w 0x65232ac6550dfa 0x23a237ec15b0152 0xcd419b88630fea 0x253e14481d4929b)) (q (w 0xc524a8c6c506b5 0x188a4a9c1b90376 0x23a44aac54b0a9a 0x1fd40ea495392a6) (w 0xbec4a9895790c6 0xcfc1a5495985f2 0x704326868892b7 0x1a261dd84d08c9b)))))) (q (q (q (q (q (w 0x64a4aec0a70329 0x25860ab895f8216 0xc524a7c28f129d 0xcd41a389638496) (w 0x259e19b831692cb 0x25a605480a70ff5 0x57c0ad81571211 0x25b6116827292d7)) (q (w 0x25be0ad8157001d 0x6624b8c22d0b0d 0xa5c1a349738166 0x25de48286a692eb) (w 0x3a4bcc2ef060a 0x222c295497b8776 0x25f60ac81929117 0x1f3a4bfc7430ddd))) (q (q (w 0x24fc0c349818c5e 0x26161b9840a9307 0x10dc22088331241 0x7544a7895a930f) (w 0x1f8442588530ffe 0x21ee43d86a892b7 0x262619f829d0695 0xb6c4c5c47b01f1)) (q (w 0x10141ec8368931b 0x3844c6498f8a66 0x264607180f8931b 0x155a4c9c3bb0995) (w 0x1c0c2e449958aba 0x265e3e9800e8e07 0x3a4ccc0e31315 0x14e43e4499b8fb6)))) (q (q (q (w 0x21324cfc7cd133b 0x143442889a18a72 0x13b429549a3933e 0x26963e187970f9e) (w 0x269e3e3850d1095 0x26a63f0850d0f6d 0x15ba4d5c22b04e9 0x26b62ea85d30726)) (q (w 0x213a33fc67f0319 0x175a4d7c6350c6e 0x1c8a4d8c391072e 0x138c41e47238ca6) (w 0x161a4d9c7a710a6 0x16e24dac24d04ae 0x112a4dbc54b07c2 0xd2a4dcc35f06c6))) (q (q (w 0x26ee16c82fd03fe 0x1cbc4dec74b0e15 0x170c441860a937f 0xca410b83069383) (w 0x57c40987a71387 0x73c17e49c58272 0x113426949c78392 0x3b416149c9873e)) (q (w 0x1caa4e5c3150632 0x178435a89cd8e6a 0x273e19482b7060a 0x9cc1f0824f0b6d) (w 0x213c3ff85d70ba6 0x156c2ae81d703c2 0x1cbc353860705d2 0x1c9c39486590c9e))))) (q (q (q (q (w 0x14e4425862b0bc2 0x274642985e9109a 0x102c20683d70789 0x213c14b87fe93a7) (w 0xba42ae89d583c2 0x193c39786a70c0e 0x274439387290cb2 0x213429c862b0bc2)) (q (w 0x1c2a4ebc8530bd2 0x15e42e288b5916a 0xa5c427858d0aba 0xc541068067046a) (w 0x18ac13d8343062e 0x213a4ecc84d0fc2 0x162c2c689db8ba6 0x174c1ef85b693bb))) (q (q (w 0x20f442784cb0bae 0xe7c25b844d0aba 0x1cc42bb85df0c0e 0x1964327870b0e4e) (w 0x277430b873f0e82 0xc7c16a82fd040e 0x18ac4e389d90696 0x17a442685391096)) (q (w 0xadc40982ab10a6 0x12de42882f113ae 0x23a419a89630695 0xaac15b8813096e) (w 0x212c3f082f113ae 0x26fc30344b790a2 0x18ac2c6855d0af2 0x1d2e3a5872692c7)))) (q (q (q (w 0x18544ecc58b0ba5 0x182430385170ab6 0x277e39f872f0c56 0x175c2e983e10b6d) (w 0x102a4f0c1cd040e 0x22d42bc49e386f2 0x1f2c2c6855d0b86 0x22d631587c9133e)) (q (w 0x134c4f2c3d90785 0x27a605989e7899e 0x10324f5c25b110e 0x1efc4f6c4d30912) (w 0x27be286850b11a6 0x64a4f8c3790061 0x128c24849f3822a 0xecc4fbc40313eb))) (q (q (w 0x27e622d810d09a6 0x16344fdc55d0b85 0x19643e5871d13fb 0x177c1b487270866) (w 0x1244207844d08b2 0x18ac1bc81130816 0x27fe25187cd0bd2 0x1eea500c9bd0e7d)) (q (w 0x83415582b7063a 0x1c2c393857d0bc2 0x1274304872f0cb2 0xeec00789f90ef2) (w 0x142c3df862b073e 0x1f2a501c50d0f9a 0x103c1b4843313fa 0x1c724fec62b07be))))))) (q (q (q (q (q (q (w 0x11644fe85df0e96 0x134c2688405089a 0x1f2a4fec7cd0bd2 0x9ec142858b0baa) (w 0x1a5438582690aee 0xe7422c8368940b 0x181c249855b0922 0x281432c872f0c12)) (q (w 0x18ac1cf83b307fe 0x1d0c3534a0580e6 0x17841748a078e52 0xaac18a4a09856e) (w 0x9ac174831f041a 0x1cfc34b86a70c32 0x1c9c39486590c9e 0xf7c2834a0b8c56))) (q (q (w 0x113424884cb08e6 0x5942028a0b0bbe 0x2d40028379004a 0x78403988d300c2) (w 0x27f424484d29417 0x186447c872693fb 0xadc19485e111f3 0x282c3dc4a0d8c56)) (q (w 0x18400780b1013e 0x28343dd81611352 0x234c3e787cd0f2e 0x283e1bc840c9417) (w 0x5845058163001e 0x26a44d388d313fa 0x17a43cb8a0d0f76 0x222a505c7cf0f9a)))) (q (q (q (w 0x1de4207849d0352 0x18ac1bc89ff0816 0x1f342f4850b0f7e 0x752445c4ed0a1a) (w 0xb541a188b513c2 0x271c18e8317041a 0x1244207810d01d2 0x133c28384730816)) (q (w 0x222c007816108b6 0x282c1dd89a70766 0x1eec4d4850b0f7e 0x1f243cb84ed141a) (w 0x267c3e685e905e2 0x234c25b850d0f9e 0x162c2e887ca916b 0x18542ad855d13ff))) (q (q (w 0x1964397873f0c0e 0x3cc15585e10e4e 0x11ec45a848f07fa 0x116c0b084cf0a0e) (w 0x269c315888b001e 0x17a450687bb1352 0x282c1d983bb0f9a 0x267c3e7879709da)) (q (w 0x142c3df82f10f92 0x22d646984b70a1a 0x284600281611405 0x1ee43ad81e11409) (w 0x22c4058809f003a 0x22d42018a11001e 0x28343dd8a0b0776 0x1f342f4879709da))))) (q (q (q (q (w 0x1f3c3e487bf133e 0xbc446989a71352 0x22d625b850d0a16 0x1e6c502c4ed1419) (w 0x14e4477815f0fae 0x1fa43f882fd0bd2 0x24a400781c3038e 0x2a425b850b0a12)) (q (w 0x1242509c8b5015e 0x100c2838a1588e6 0x116c26984cf0766 0x64a50bc11502b2) (w 0x13b4506881102ae 0x21143d285e90a72 0x12dc2848a171082 0x284e45a8a13022a))) (q (q (w 0x182a50bc2d50681 0x18c4f24a198e5e 0x57c18e84d3099e 0xaac15b844d101e) (w 0x277a4f2c5e10bbe 0x1e1441b88e9053a 0x1824303849d0aba 0x279439386590e5e)) (q (w 0x20d441c85e90a72 0x284c3ed882d1066 0x142c28482f10c56 0x3a474c8b5096e) (w 0x284e08b89df822a 0x286e26981990776 0x235a50ec5d510d5 0x152c2db48d78a92)))) (q (q (q (w 0x16342ae89c0943f 0x45c00749c18c56 0x65c0ca80e702ba 0x70c0e382fc9443) (w 0xb3c16a83169447 0x289e4a58730944b 0x2882514c6070c2a 0x23c445a88e91446)) (q (w 0x25aa511c8e9116a 0x28ae0cb8195022e 0x1c9c2f082b71022 0x1274304872f0cb2) (w 0x17a44788787145b 0x288c42088450a72 0x1424178862b11d2 0x2882474c8b5096e))) (q (q (w 0x4544be47f58fea 0x2a4057890b12fb 0x24d441d87f51447 0x22d425b850b11d2) (w 0x1fd64be800e896f 0x286a45ac0a9015e 0x1ffa474c199091a 0x286e0eb81e104ee)) (q (w 0x28be135887b05d1 0x28ba518c87b04d5 0x8d2519c2b7042e 0xc5c18e8a35849a) (w 0x2a4057896f146f 0xc740318a349473 0x143c41e4a35862e 0x28e40af8a3b905e)))))) (q (q (q (q (q (w 0x18ea51ec7e1146a 0x43408a3f8e76 0x84410c8a418382 0x82c2ad86069487) (w 0x213c32c82a30e5e 0x290c13589630d2a 0xc5419981d503d6 0x740138965046a)) (q (w 0x234c0b0890d0022 0x17a451a8061147a 0x28cc15c82af1026 0x212c42988510a72) (w 0x18ac41188490fc2 0x6cc12d8073096e 0x17ac304420b8556 0x15f41d2835b092e))) (q (q (w 0x19a400081090432 0x190432386c50c7e 0x1b4436986d50c7a 0xd441c1801906e2) (w 0xbb42aa85590a82 0x1cbc38686a90e0e 0x1a6432c864f0ca2 0x142c31586950d2e)) (q (w 0x1d8a084c5390a1a 0xe9640787bb0146 0x20443dd87d71169 0x14342858509101e) (w 0x9a413d834c892f 0x12dc15c81090c83 0x2112084c1b300e6 0x1fc43e68839116a)))) (q (q (q (w 0x142c28681090c8f 0x2062084c20b0a12 0xadc41a87c91472 0x1fa4433850b0a1a) (w 0xaac12d8109109a 0x82e24e86088213 0x9a413d89d110a1 0xba435486510d32)) (q (w 0x175a334c0730212 0x3a40c946d587fe 0xc640dd82d10586 0x2bc4b589d1863a) (w 0x17a429c89e49473 0x28e441d8839105a 0x834353864f0e52 0x9ac334850b0a12))) (q (q (w 0xba435486510d32 0x21024f2c0730212 0x14243f48835116a 0x279424b4a398a16) (w 0x1a641358a39042e 0x42417486a90ca2 0x17824f2c66900e6 0x1f3c4cf87cd0bd2)) (q (w 0x1ca4334850d13ca 0x42417486a70c9e 0x282c50884968213 0x3c3cb84ed141a) (w 0x1f3405880ab0bd2 0x1efc3e787c90f72 0x269c469850b0a1a 0xc7c18b46699352))))) (q (q (q (q (w 0x124439f80e90c32 0x24dc35284930cb2 0x1354201810105da 0x27e426784d30f12) (w 0x21442f4862b02c2 0x279622d8513105e 0x204a505c7430e51 0x2ac48689e51412)) (q (w 0x144c2f4882f0162 0x214c3ff87c310a2 0x234c4d389a30cd2 0x116c4f349e58212) (w 0x20f448681591413 0xfa428780a7015a 0x27aa497c92f0ffe 0x2b44cd815908b6))) (q (q (w 0x27ae4b488870ff6 0x2cc05787d30fe9 0x221c4b489eb0fa7 0x1fd649785090a16) (w 0xbaa084c10913ca 0x213a4f2c5e1140e 0x9344b185b70baa 0xc5c18e820d04de)) (q (w 0x279415582b71026 0x1e241d983ff0202 0x21344d389f909a6 0x116c42888530bd2) (w 0x20bc05580b1121a 0x19a43ff87c30a26 0x7843fa88d31346 0x273c40949638212)))) (q (q (q (w 0x4e44e7c1610f4e 0x2c4055890d12c6 0x214428985e9105e 0x19a442987ff0f86) (w 0x7843fa88d31346 0x85c13541098212 0x1fd617b87888cd3 0x281c177496391de)) (q (w 0x12c441e4a078bc2 0x1ca430c89c50bbe 0x1964327873f0d66 0x9ec13486950d2e) (w 0xd241a68193063e 0x18ac497811103c2 0x214429c85e900e6 0x19f40c344b1909a))) (q (q (w 0x1da4135819d0d3a 0x1e9c008809f1486 0xb8c4098161001e 0x1f7c03982b70572) (w 0x20bc3f088491046 0xb8e03081390a26 0x290c34ec69704d5 0x1ca408281070c9e)) (q (w 0x1cc17185e1140e 0xb8e42488230fbe 0x271609c89cf1219 0x2c43ff81e105c5) (w 0x20bc29c8061138a 0xc7c30b42e38a26 0x9ec2ad834713ba 0x1a5c38282690aaa)))))))) (q (q (q (q (q (q (q (w 0x1ca432c864f0e7e 0x204a4e2c62b0e4e 0x178415582b7146a 0x1cc3ff81e1138a) (w 0x271642685390fc2 0x271405880ab1219 0x144c41782e313f2 0x1e2425888d30f86)) (q (w 0x17a417a82f305ee 0x212c429884d10a2 0x3a171c109096e 0x269c4d4877913f2) (w 0x1efa258c0b30156 0x28343dd49c593d6 0x3c3cb816109da 0x2ac46989a90962))) (q (q (w 0x96c4e280b30162 0x12c6286850b0a12 0x38c1a680c50259 0x1de405a800f021a) (w 0xd0205ac0611352 0x3c1a481c5038e 0x18405a896b02b2 0x125c50287a2816b)) (q (w 0x125e285815f015e 0xccc23bc47701f1 0x273e1a4812d026a 0x9424b877902ca) (w 0x12dc05a8005003a 0xbdc258850d0a12 0x2d603082e30212 0x80424bc399008d)))) (q (q (q (w 0xd34071812d0262 0x64405780a3001e 0x1f0441687dd0f0e 0x142425b8061016a) (w 0xbdc171850d0a16 0x23bc3be40b58212 0x1e12258c99b116a 0x24a425880a911de)) (q (w 0x27e44bd44b193e6 0x26a43df877913fa 0x25ee25888d3134e 0xecc4eec4a30269) (w 0x269c3df877913fa 0x14e4286850b11a6 0x25ec00e80250326 0x142c28484b7016a))) (q (q (w 0x42417b82e30a1a 0x288c41d40b58a72 0x2d449a87cf0213 0x2d6171850d0a16) (w 0x1f22084c1091269 0x1fa441a8841116a 0x4262f48108916b 0x4244bdc5e90f9d)) (q (w 0x27ae1cf85768213 0x143445a81090169 0x191c17185090a16 0xb8c286850b0a12) (w 0x18f431d8000816b 0x18ee482870485c7 0x1c7a31ec2f705d9 0xb420546479296))))) (q (q (q (q (w 0x27e62f485e2916b 0x8da4fec1591219 0x1d0c34b4a078496 0x1ffa511c6b31423) (w 0x281c13b4a3d84f2 0x6e413c4a0784f2 0x281e5038a45836e 0x28120f3c1b703cd)) (q (w 0x1e6c3eb85390bd2 0x243400787e90fe2 0xe540254a059216 0xd1a025c1e713e2) (w 0x7240e582a30682 0x6ec18e8a0493e3 0x45c08a800b0372 0x23a605a819911d2))) (q (q (w 0x2814523c0071441 0x23a40ae815f02b2 0x142c41c48e9816a 0x142c4294a0590a2) (w 0x57c2674a499076 0x29363f08a209497 0x78403582790ff5 0xbb44cd84d303ae)) (q (w 0x3f408b8115091a 0x57c32c81990d4a 0x2834304880f0e5e 0x14e427682f7093a) (w 0x142c41a87a30f0a 0x134a527c5e90c56 0x12344868a5180d6 0xc740cc8117022a)))) (q (q (q (w 0xaac15b881302be 0x293c3c482f713ae 0x23a45028a4911e2 0x142c41648e9816a) (w 0x28b24ebca3b0a12 0x18ac478878705ee 0x14e428488450bd2 0x28b62848841108a)) (q (w 0xc1251dc31f0691 0x1ad451d86190966 0x1cac32c86510e7e 0x18ac15b85e10e4e) (w 0x24d451689b28967 0x2792527c0b511d2 0x21440cc80fd12c6 0x102c21683c492c7))) (q (q (w 0x25bc0ad8379081a 0x18542c6884f12c6 0x1c9c32c873f149e 0x204c3f0862b0bc2) (w 0x213429c85e90966 0x28b425b8851107a 0x2d4474893513ae 0x27961bc89d292c7)) (q (w 0x2432527c96f02b6 0x45c08a840d00d6 0x293c0cc831d091e 0x12cc40989630556) (w 0x214441e85390bd2 0x275c51687e1109a 0x2d425b88e9126a 0x23a6500857c8967)))))) (q (q (q (q (q (w 0xc7418f820d0c32 0x23024b1c62b062e 0x1c3c30c857d063e 0x1cac32c86510e7e) (w 0x258c15585e10e4e 0x133c26984d5073e 0x163442748c18c56 0xda438784330aee)) (q (w 0x1cac1cf83b30ca2 0x11642ef840d0816 0x21442f4844d0912 0x128c3fa860892c7) (w 0x1f43ff47f58926 0x3f4015818704f2 0x1f40eb8a3c9403 0x40417b8187126e))) (q (q (w 0x124424984a30f12 0x20bc1bc862b1402 0x78417641878a26 0x9e417b87ff126f) (w 0x3f4089802b0f12 0x1cbc35487f50922 0x19d433c86590ca2 0x10ec3b4819d030e)) (q (w 0x15dc106858d109e 0x21442f4862b0afa 0xde4206839f0816 0x286a0c3c513105e) (w 0x181c176855d13aa 0x3f4089878905ee 0x1cbc35387f50922 0x1c2c38686590c9e)))) (q (q (q (w 0xde420683b3030e 0x5840b187a7121a 0x17a431588c10272 0x144c417896310a2) (w 0x19d619487a6830f 0x204c15b8139060a 0x25d43ff49d590a2 0xc7c2c68217109e)) (q (w 0xe7c30c86150afa 0x18ac26784d309aa 0x286e1d9840c9403 0x1ad438789d51401) (w 0x1cac32c86510e7e 0x204c15b85e10e4e 0x144c4178963030e 0x213442887c30bd2))) (q (q (w 0x234c05a84b710a6 0x61e25989a3134e 0x13b40d486fb0a55 0x182439987970ca2) (w 0x103c251877905ee 0x120c206840b0766 0x269c469862b0926 0x1f342f4850b0f7e)) (q (w 0x13b430c44b78a1a 0x1eec18a8797063e 0x143431582ab056e 0x78413c87b88df7) (w 0xdac248473383ae 0x1c14177855901fa 0x1ca432787330d4e 0x1f342f486fb0bc2))))) (q (q (q (q (w 0xca43dd46fb8a1a 0x3c30c879702c2 0x132c1bc806709aa 0x15f41cf840d13de) (w 0x1c3c3a286fb041a 0x1efc4d488d30c56 0x14343e685e90a16 0xbdc3bc46fb896e)) (q (w 0xecc089888b0e0b 0x1e5c1bc840d0922 0x23040b08163001e 0x1cac2f082b70f76) (w 0x269c46986fb0ca2 0x17a428587bf1352 0x12de25b850d0f9a 0x10cc2bb858d0f95))) (q (q (w 0xecc32883690e1e 0x1034205872b073e 0x113424484590bbe 0x1f243e685e9096e) (w 0x142c28687bf0f9e 0x234c4d389a3030e 0x269205ac0b50966 0x185428d85190a2e)) (q (w 0x17a431586f90e7e 0x16042c587cd0f9e 0x142c3df88d30772 0x269c4d4850d0a76) (w 0x10cc1b44187816a 0xf9420285b90967 0x134c268848908b2 0x94073800e896f)))) (q (q (q (w 0x146615b83088a2f 0x233428dc1e104d5 0x196434a86b10a32 0x8343e68073030e) (w 0x162412784b70272 0xee44d4853b0b02 0x143428587bf016a 0x1aea0c3c8d3134e)) (q (w 0x1d1c28c86578cae 0x58430a87bb0d77 0xde4265800f09aa 0x61c033840d0912) (w 0x93c10684b70272 0x16042c485e90b16 0x1f3c1dc853b0f9a 0x234c4d389a90f7e))) (q (q (w 0x143428580b50c56 0x1bee2f48618830f 0x29243d184ed0652 0x18ac0ac800f141e) (w 0x1e92399c1870a16 0x17a42c586170652 0x24cc49a853b0b02 0x142405a862b0e66)) (q (w 0x13b419486188e67 0x45c0cb47458c56 0x23063a287a49117 0x1cfc28489350bd2) (w 0x1d124b1c6b10cb2 0xee452487a30bd2 0x2d4033873312c6 0x196439f81b90a16))))))) (q (q (q (q (q (q (w 0x6540c347338d62 0x146c44347338e66 0x2b4258496380e6 0x134c1dc87fb05ee) (w 0x2d408485e3089a 0x61c286850b0a12 0xee405789188213 0xbac07e81928963)) (q (w 0x1cac35382b70212 0x1ccc4b186b50ca2 0x834359864f0d2e 0x4260c385090a16) (w 0x3c05680af0ff5 0x18c0dc810902b2 0x193c34b873312c6 0x1424285820d0d66))) (q (q (w 0x1a5c106851b030e 0x1ccc03986b30c9e 0x82e17b820a8213 0x266a399c8ef0f0a) (w 0x12c40c98025022a 0x6e428580b500c6 0x294400744b1830e 0x66408b8115091a)) (q (w 0x12c60dc81870962 0x64c03180af13bd 0x61c25889d7032a 0x42428c81390372) (w 0x2bc5074109841a 0x203c00789198772 0x12c40af806702b2 0x4240c3850b016a)))) (q (q (q (w 0x2bc51544b18372 0x6624d2c50912d6 0x258c17689d581fa 0x1cbc32c86950d4a) (w 0x23bc3c382f70416 0x8b43fe81e1134a 0x24d44eb88110bd2 0x2d431581090962)) (q (w 0x8340c3850b0a12 0x3c0598a0e8213 0x57c03381590466 0xee42c0824f096e) (w 0x2d441c885f0a76 0x4240dc81870a16 0x4262848109108a 0x1fc41dc853b0b11))) (q (q (w 0x1562258c83910be 0x12c4422469583c2 0x4242858509016a 0x6f42a3853a8963) (w 0x193c398873292c7 0x133c26a86150e82 0x160c2c5862b08b6 0xee4524850b0bd2)) (q (w 0x4240c389630b12 0x64a399c4b1016a 0x142c3ed87331162 0x61c4b185890772) (w 0x284c0cc80b50212 0xefc28583b90fb6 0x2d408489630b12 0x228c39f4733830e))))) (q (q (q (q (w 0x1d14458c3051147 0x203c3d182b70652 0x17a4399813902be 0x258c2c483b91492) (w 0x4240c3850b016a 0x27dc47847338962 0x178c105844d0f0e 0x196432787270e62)) (q (w 0x17a4315873f0e82 0x14244d28811056e 0x277e05781968e8b 0x269440887451181) (w 0x14243ee8a130bd2 0x230627686148e8b 0xef450987450325 0x14ec2c1858907b6))) (q (q (w 0x24cc49a89d70fba 0x61c08484b10e66 0x204a084c0b50a12 0x61e15582b7063a) (w 0x1032258c19311a5 0x454509892d077a 0xfa43f0848f022e 0x19c03485888e67)) (q (w 0xca445886188e8b 0x204c15b89b30f4e 0x214c3f0862b12de 0x160a458c13911a6) (w 0x1ccc0cb49358b16 0x275c08480b511a6 0x1ccc25888b1015e 0x234c4eb88510bd2)))) (q (q (q (w 0x12c60848853016a 0x1fd424880291441 0x135422684cb076e 0x1cfc39586190bc6) (w 0x1ad432c86510e5e 0x18ac15b83050d62 0x214c42587e1016a 0x185a358c4b10212)) (q (w 0x1ac442847f58b16 0xee420646b18212 0x269608b890c9163 0x424258815902ba) (w 0x27de2f4885093df 0x243419489ef0d62 0x5640ae88130f4e 0x12c4084885302be))) (q (q (w 0x1aec30a46b18272 0x132c0b084d51026 0x18ac1bc8489121a 0x214442989f70272) (w 0x162c2c4820d0e8a 0x144c41783b90b02 0x4244b184b10f86 0x132a35dc0b50d62)) (q (w 0x10cc1b48459142a 0x101428b83e1136e 0x160412786bb081a 0x20bc3a283b90b12) (w 0x1ac43e1851312c6 0x42442587e1016a 0x93c25b45178962 0x258c1dc85890b02)))))) (q (q (q (q (q (w 0x61e0c38850896f 0x174c2ea8393088d 0x1aee50981928d63 0x144c3e189ef8fc2) (w 0x12c428b84b7105e 0x280608480b51096 0x285603180650b11 0x280605a89631402)) (q (w 0x1f0c25b8513105d 0x12c4084884b016a 0x12342694a2d8a2e 0x28b40cc84b1147b) (w 0x284a524c5171402 0x28b40cc8a49077e 0x1f8425885171402 0x172205ac0b50212))) (q (q (w 0x1aea084c427050a 0xee41df850b0fb6 0x145e2d185828963 0x9ac438820d109e) (w 0x1aa4328869904d2 0x2d43ff81e105d2 0xefc25889ee9403 0x275c39981928963)) (q (w 0x175c42149ef8962 0x9a42ad855d04f6 0x194439786990c16 0x28b635286a90cb2) (w 0x27bc28487dd0d75 0x12c625889d7077a 0x1aee285850d0f7d 0x1aec41785130f85)))) (q (q (q (w 0x27be46983b90d77 0x124417b84a30f11 0x26c05680291402 0x284c425896300e6) (w 0x243426483b70fc2 0x204c15b806902b2 0x21444f784b102be 0x293e2f386209493)) (q (w 0x27bc3f08a491441 0x294611682749493 0x25bc529c2b71025 0x2cc05180af1402) (w 0x21444b1819700e6 0x12c403487e11426 0x280652489d713de 0x75425182010269))) (q (q (w 0xd2419e8789067e 0x280417882f7069a 0x284c52489d7076a 0x1a405a87e11096) (w 0x1e1a500c9ef0962 0x242417b80ef13ea 0xed405784031266 0x27bc25880690772)) (q (w 0x27724faca010a12 0xbdc0078785003a 0x275c41983b702b2 0x1a4509819713ea) (w 0x280428589ef0962 0xee43ee49dd85e2 0x124c51647db8fb6 0x3bc15b849105d2))))) (q (q (q (q (w 0x25ac48481e11022 0xffc2018845110e 0x277431583b9015e 0x1f6c509819700e6) (w 0x1a450085090a16 0x20da4fac9ef0962 0x160c30585a30aba 0x249432c82330e5e)) (q (w 0x78424982e90d4a 0x2b401487fb0922 0x564407800f056e 0x281426484c702be) (w 0x27740cb89f513ae 0x284c4b180b50c56 0x2804284850b0fb6 0x12c64f784b100d2))) (q (q (w 0xc142f3831f0c49 0x193c39786b30416 0x18ac35286a70cb2 0x277621385c88fb7) (w 0x18824f7c97705d1 0x14343c449f58b46 0x2b40074a018ef2 0x64c0af81590466)) (q (w 0x16ac51080631426 0x258c2c485810372 0x292615b85e4945b 0x19c52ac0630329) (w 0x14ee0de853a94af 0x2bc059896b0465 0x6e40338a13032e 0x64c0548a1294b3)))) (q (q (q (w 0x14240dc8a59032a 0x16ac2c489d711a6 0x12c4499853b0b02 0x25bc1194a59816a) (w 0x65c03380af0166 0x29643998a5b8326 0x16240dc89d711a6 0x24cc29d85810b56)) (q (w 0x296a399c0b50962 0xdcc2254a598372 0x252252dc40d0812 0x2976265894989ee) (w 0x297e0b0845b09a5 0x16a426584f706d1 0x10342c0848906e6 0x2d44d386bb0a76))) (q (q (w 0x2d451687330962 0x2d2530c7330962 0x28b639984b1145a 0xd22531c0eb0325) (w 0xc5c1618a65859e 0x187c00780b10466 0x1ccc26984d108b6 0x162403186bb1352)) (q (w 0x14ec2c085ab14c2 0x2d42588a2d134e 0x29a616c834894cf 0x124426286250bf2) (w 0x8cc4dc8391061e 0x2c401284050896 0x26a43998379013e 0x29842c480630d76))))))))) (q (q (q (q (q (q (q (q (w 0x16042d485a30b56 0x12c451689a70a76 0x3a225ca67016a 0xe4424849b99352) (w 0x29ae1b48373080a 0x116c07384cb09ee 0x16a4533844b1372 0x14ec2c4858100c6)) (q (w 0x298451689a70d76 0x112e05a84b10e66 0x12c60e785f911c1 0x132c0b084f7046e) (w 0x11d42fc473389a6 0x8dc24881cf11c2 0x28b622d816101ce 0x26c418585b50c45))) (q (q (w 0x2d2530c49101e6 0x17e45304a67866e 0xc5c07480e5057a 0x8dc11a826f14ce) (w 0x133c27b83690962 0x1ccc1d98403145a 0x26a44d3844b016a 0x1cce469845b0d76)) (q (w 0x584530c3370631 0x234c4dc8733016a 0x4044c182ea94db 0x434248498385ee) (w 0x4fc4c14a6f8946 0x1e9c0c3819b1307 0xe720c3c7c31026 0x49430580330ab6)))) (q (q (q (w 0x1a9432c866b0e5e 0x12740d582b705d6 0x1e5c3ad87bb05ee 0xda40c3850d0f9a) (w 0x3f407384cf09ee 0x280405a862b0922 0x269c469845b14de 0x15dc21389fe8067)) (q (w 0x193c37c870d0a56 0x18ac35286a70cb2 0xa5c3e541258a1a 0x18ac37c852b084e) (w 0x1cec34041878a1a 0x84c22a81c10dce 0x1c2c393857d0bca 0x77413981870cb2))) (q (q (w 0xe5c09282e903ae 0x13dc2f685eb06d2 0x12bc2678a0309aa 0x1ed43e28493073e) (w 0xadc3cb81ab0f7a 0x189a092c50d0f9a 0xa5c0c3c33d0b6a 0x75c4928273129e)) (q (w 0x4e426387db05d2 0x1eec17b82b7024a 0x14343e487cd0eb6 0x26a422589a3134e) (w 0xffc46983b3016a 0x260a092c6bb014a 0x204c3d3819b056e 0x4941cec8510f86))))) (q (q (q (q (w 0x28ca092c0731402 0x494019452b83c2 0xbdc29587b9014a 0x14343e487cd0f76) (w 0x29b45378a01073a 0x112c1d983ff0806 0x35c03986bb134e 0x234c4dc845b0e66)) (q (w 0x13dc27c8a6a8067 0xcc26984cb01ce 0x234c05a89b908b6 0x21d2019c6bb134e) (w 0x132c20284f709f2 0x1ee417b852a824b 0x14343e487cd0f76 0x8d418c439d873a))) (q (q (w 0x28dc16181cf05a2 0x234c22584c7073a 0xb4c312466b9352 0x8d2385c3151396) (w 0x1c9e313870b049e 0x19ac4d4844b066e 0x4941d984a31402 0x2c405a89a706f2)) (q (w 0x1cc01980050d76 0x133c0b288d30902 0xecc2518a010cd6 0x234c05a8481024a) (w 0xde40028073134e 0x49635d80330162 0x146c335ca110e51 0x1ca615b82170bca)))) (q (q (q (w 0x1f243e687bb0f72 0x204c39487fe8e67 0x1ccc286884d10a2 0x162c52747299346) (w 0x12c411a47338bbe 0x1c2c26283188f7b 0x116439483370f7a 0x940928491089a)) (q (w 0x2d401983790162 0x26a44d388d30896 0xb0a019c0730d76 0x28d418c81258672) (w 0x134c2268729129f 0x18403180ab00ca 0x2d403980330012 0x1aec4d488d30896))) (q (q (w 0x1ef4092870a8067 0xeec26484c3146e 0x122422d8459081a 0x188421985b4824b) (w 0x1ee2385c5f906d2 0x1da2394c7ff0a1a 0x179c312498380fa 0x58426749cb89aa)) (q (w 0xda44dc84f713ff 0x102c1d9837306f2 0x269c46980b50812 0x26e2501c0330d76) (w 0x128c53784910226 0x269c46983b307fa 0xde44dc4a338d76 0x234c269840d02c2)))))) (q (q (q (q (q (w 0x1ef251bc0330d76 0x293e267831909ee 0x28dc52784c70e4d 0x1aec019812514ce) (w 0x112c46989a71352 0xeec2694727816a 0x2d4092872702c6 0x26a44d388d30896)) (q (w 0x264a092c0330d76 0x103424483731292 0xdcc4a447278776 0x21924c9c40d0996) (w 0x271c1a44a378aba 0x213428687c8949f 0x188c4dd834894d7 0x112c05a8a4f0b6a))) (q (q (w 0xcc1b9840b0866 0x234c1d989a706d2 0x25dc18149bb8d76 0x1eec15b82170c7a) (w 0x14344c149778f9a 0x3f44dd831f12ee 0x10d45008491073a 0xdcc2058a331166)) (q (w 0x29ac39384f706d2 0x49439481e10896 0x269c01989930766 0xe7635d88d3016a) (w 0x1adc392c7250e21 0x85c28c857d12ef 0x26ee42888131307 0x14343e689830f75)))) (q (q (q (w 0xe7426781391376 0x234c05a8993073e 0xcc4d186bb134e 0x494394844b14d6) (w 0x7240e5870a824b 0x130c1b488b903ce 0x103420589b90766 0x1234244845b08b2)) (q (w 0xcc393844b024a 0x2d446989a70d76 0x189c16e8620824b 0x10cc0c3870a83cf) (w 0x94c310418786d2 0x73c25885f904ea 0x130c0c3c40b030e 0xe761d9848908b2))) (q (q (w 0x61e1b48373030d 0x1c2e127825304e9 0x1ca6126825104e9 0x9e2385c70b0c4e) (w 0x26e40158a07061e 0x188423a849101ce 0xcc393844b0c4e 0x49405a89a70d76)) (q (w 0x124245cc8d3099e 0xc3c015862508ea 0x9dc51682371372 0x22e42da85cf04ea) (w 0x133c39389a907fa 0x234c1d98187073a 0x1c2c22589a70d76 0x61e05a8033024a))))) (q (q (q (q (w 0x7a445cc1f904e9 0x280c1bc8a07046e 0x26a438581870816 0xcc092839d0e4e) (w 0x112c46989a70d76 0xac0f44187816a 0x1c2e13a827903f2 0x188c4d1c2d30bf1)) (q (w 0x16d411b8a67062e 0x10cc248870b0962 0xda41b9840b1166 0xe740c384f7098e) (w 0x1c9c4d4844b0766 0x234c4d386bb0066 0x264a092c125016a 0xcc092840d0912))) (q (q (w 0x2d446989a70d76 0x1f8428487dc8067 0x281c0338278824b 0xcc2478196830f) (w 0x188416e85f8873b 0xd8c35dc3db0c4e 0x275c1e18833098e 0x1f76034844b016a)) (q (w 0xf141b183d90d75 0x1aee22580b51266 0xc123f0ca4d0065 0x1fdc35b88d3856e) (w 0x173c38882750ca6 0x95c2da8577046e 0x1894310831f0b16 0x45c24888b308ea)))) (q (q (q (w 0x57c09c844b000e 0xecc05a893b0066 0x1f8428587dd0816 0x1a435d84c70992) (w 0x265a388c39d073e 0x564388800f148a 0x1c4601980690d76 0x1c444c187d71441)) (q (w 0x1aec019815f0272 0x2012388c39f00d2 0x8dc2e781e104ea 0x1f6c12b85b505d2) (w 0x1e3c312862105ee 0x124425188b308ea 0x1fa440c8a13056e 0x4e422587110fb7))) (q (q (w 0x2d449d803302be 0x142c3ee840b0766 0x1aec26384c90fc2 0x15ea388c39d00d2) (w 0x14e43884933842e 0x57c09c844b0fb6 0xecc05a893b0066 0x1f8428587dd0816)) (q (w 0x1a435d84c70992 0x25dc1834711873a 0x20243edc2170af6 0x16d411b85cf04ea) (w 0x188418f858b04ae 0x124445984750c4a 0x219c3f8881d1426 0xcc0af81390896))))))) (q (q (q (q (q (q (w 0x102c1d980b51276 0x13243f0850b0fba 0xe7c03486bb098e 0xcc0ca8711073a) (w 0x1c463a1870c8d77 0x28f40cc47dd8d4e 0x2434285899a8fc3 0x1f840ae8159148e)) (q (w 0xcc35d840d13ae 0x10cc205439d873a 0x1f862e785b48d77 0x1c3e39587350e1d) (w 0x99a395c6570605 0x284438648c39186 0x260e4f9803292ef 0x260c0ac896b1021))) (q (q (w 0x269e00280330a12 0x269c409896f0325 0xcc08a800d000a 0x203c285881292df) (w 0x3c03080a9129e 0xe74019844b016a 0x26a60af831c934f 0xcc0dd81250fae)) (q (w 0x24b42848928824b 0x1f5e4eb83e9015e 0x269c28580af101d 0x4941ce80331026) (w 0x24a40af894e9253 0xcc22580b50fae 0x27cc092c125073a 0x492494c03304b6)))) (q (q (q (w 0x204a4a7c25b12de 0x5640ab88110a12 0x83410b894e92df 0x253c51c884c929f) (w 0x253e1ce80330896 0x21124d3c58b0ba1 0x1acc28c88510a12 0x56428d86970c9e)) (q (w 0x1cc01989830272 0x24a24c1c94f073a 0x24a6019898312de 0x12c44b7c4790c4d) (w 0x74412688e1049e 0x240068929046a 0x2d612d844b016a 0x57c51a81cf0585))) (q (q (w 0x6e40318239046a 0x193c34b851a8473 0x281428c84b18d66 0x260e09c81929253) (w 0x3c08b80af1252 0x1f5c11c812500e6 0x96c2258033073a 0x26e624681929253)) (q (w 0xcc030806509a6 0x4e428c49bb873a 0x193c3be86b311de 0x146c295869705ee) (w 0x26ec49487e90fe2 0x2d43eb8239024a 0xcc225825b129e 0x1b9a05ac39d00e6))))) (q (q (q (q (w 0x8e636281258e76 0x271444389690fa5 0x2d449785090a16 0xe74019817d0896) (w 0x2d639d86d88067 0x24521cec5e91075 0x10dc297444b89e2 0x2bc05989968a57)) (q (w 0x1fec056899a8d67 0x18444381590d66 0x233a36cc1970326 0xe6406a46e7815e) (w 0x1f5e19b86248fa7 0xbb2443c27b0b8d 0x163430d48cf83ae 0x15f41f88558922b))) (q (q (w 0x193c328870d0e0e 0x85c13586970d32 0x16342e343f18a72 0x1c1e39a87068c9f) (w 0xda2386c0610811 0x11cc1b4473589e6 0x24be05984089253 0x10124a7c4f30995)) (q (w 0x5640cc496986e6 0x15542b985c49377 0x80c2b7457384ca 0xda24e2c5d10baa) (w 0x17524ebc4a1094a 0xe2c1b44a01886e 0x28164eb85349407 0x130c508c9d70921)))) (q (q (q (w 0x227c2aa4a1387b2 0x288623f84ca913f 0x15da516c4f10e69 0x1c242b947338e66) (w 0x1944329871d0d32 0x1a9435486ab0cb2 0x18ac17b855d05da 0x15ea2b9c28503c2)) (q (w 0x10c40b546518e4a 0x99c444861a82d7 0x194e31582170b1a 0x19664db82571245) (w 0x101234cc0b30819 0x1df400746a5886e 0x20cc287883e8d53 0x222616a834a8efb))) (q (q (w 0x1240664923869a 0x33604a80d10542 0xd6c0008a3f0d89 0xab415a8a408d8b) (w 0x7843818554936f 0xb742fd47038aba 0xcdc28245fb8c3a 0x1c0e31587028c3b)) (q (w 0x266a0e1c1c3001d 0xbf2519c9090a1e 0x28d61a5834903fe 0x65251cc44106d1) (w 0x143c3c34a3d812a 0xf7c2984a3f8f0a 0x39c0cb4a478a6a 0xd341288348949b)))))) (q (q (q (q (q (w 0x14cc1c88530949f 0x11d623a862094cf 0x18ac2c684e30c35 0x734021836894d7) (w 0x14041b185028087 0x140e21385288a03 0x1892536c3b90809 0xf642674a7189ea)) (q (w 0x1d0c33b4a7389a6 0x29de21f853294eb 0x225e31688970c11 0x226c2924a798bd2) (w 0x29ee4bf874c9137 0x136c25dc62d0976 0x1b1253ec5090c66 0xf0a1d4c3a10752))) (q (q (w 0x29fe26784cb00d2 0x24fe175893f0319 0xc5a2dbc3e50b6d 0x121423e4a8182be) (w 0xa8c2e9447d8916 0x2a0e2c685768917 0x814011838f0091 0x2a1e0a98188950b)) (q (w 0x12fc5438a750ddd 0x12ac1b446ef82a6 0x10f451c4a75895a 0xe9c0a084be9473) (w 0x174412985b69513 0xf842c24a8b8bae 0x16161c888b306d2 0x2a3616982dd0629)))) (q (q (q (w 0x182a547c13f0311 0x22362ae849d111a 0x2a463ab819d0eed 0x354068801d0091) (w 0x2a5615788a69527 0x9e254bc4db097d 0x1a438648b99172 0x2a6610280468e1b)) (q (w 0xebc32586c10db9 0x16a42c04a9b8002 0x102a54fc3b5153b 0x10642e14aa18146) (w 0x2a960d4879c9547 0xd32553c4150a51 0x1d343164aa98542 0x2ab6276889a9557))) (q (q (w 0x226a557c4dd0f39 0x1d0c3a64ab189b6 0x18543a0c62d0e82 0x1b3e367835a8e87) (w 0x185a3a6c2050699 0x250c3844ab38e7e 0x201c2ae85530c5a 0x1d2444a85228e13)) (q (w 0x225632b87548e93 0x170a4a1c62d0612 0x1574441c88f1106 0xcdc3fb4ab5900e) (w 0x1abe36186ae956f 0x2ae631682eb0eaa 0x1ee255dc0650329 0xa42024abd8282))))) (q (q (q (q (w 0xca41824abf8812 0x2b0e178834c9583 0x175c562c2070699 0x4443dc4ac78546) (w 0x2b2e35782ee9593 0x14ba456c8ad111d 0x18b2566c3e507c2 0x15742a948b7916e)) (q (w 0x1b26364835a959f 0x2b462e186470c29 0x12fa4a7c3b7129d 0x1b341ad4ad382a6) (w 0x2b56288862c8d9b 0x18b22cfc2470b3d 0x8e41ad47498e92 0x1bce37f86f28473))) (q (q (w 0x201a44ac8950c59 0x1ac1e04ad7915a 0xc1256cc5830b02 0x18844054895912a) (w 0x2b5444c852695b7 0xc7c1a3489989b6 0x18b453d84bc95ab 0x14cc239853494f7)) (q (w 0x2b7e2ad860495bb 0x2b860c98061032d 0x17e2571c07f0315 0x6ec16145f98a9a) (w 0x8ce0dc82328587 0x8d211bc1b9046d 0x6dc0f442358372 0x17de2a685f683d3)))) (q (q (q (w 0x16d2160c1bb0581 0x15242b645b58a96 0x16e62a585b88adb 0x15ba2d9c54b0b65) (w 0x6ec15f456f8a92 0x1ace05486b2857f 0x17ea4d1c54d1345 0x6c410f45fb88f2)) (q (w 0x223e31a888e843f 0xeba1d8c3530761 0x6c411043af86a6 0xaee0d982ba8443) (w 0x16722d0c5430b41 0xd5422a459d8a86 0x115e1aa845688ab 0xdc210ec1b10439))) (q (q (w 0x143446f437186a2 0x82e31b820a91bf 0x2a1a3f0c54b0fc1 0x142454b4a878a22) (w 0x228631a88a0952f 0x1c2a4a6c94d12b1 0x18e4281470b948a 0x25661a98a9a8a07)) (q (w 0xea2521c1b11485 0x142455843a986a6 0x1ef60dc87bc948b 0x223244cc50d1131) (w 0x24ec4a0488d8c6e 0x192632480009283 0x2325c64b0001 0x190c000463f8c7e)))))))) (q (q (q (q (q (q (q (w 0x632280008c87 0x702322c6810381 0x1a140e046818d06 0x70634381c08d07) (w 0xd6a0fbc68b03ed 0x1b2c1ad46858d8e 0x1a1e3aa862c86b7 0x19b2316c7510c59)) (q (w 0x1bfc339466d8dfe 0x7de36181f68ce7 0x1a32345c73b0da1 0x1cf431f468d8e76) (w 0x1a0639e86808c7f 0x190a342c73d0d09 0x1cb434146438e5a 0x1b0e39686c88d07))) (q (q (w 0x2348c71b0d21 0x1c6c1ad40018e36 0x192637b864886b7 0x196a363c6f70d99) (w 0x1b0435f465b8d82 0x192e360864a8d7f 0x3a0dbc1b7001d 0x6f400741c7838e)) (q (w 0x6e60dc800e837b 0x3a0ddc1bb001d 0x1edc00741c5838a 0x1b263f8800e8d83) (w 0x3a365c7ed001d 0x1fa400746cd8f36 0x3e3af800e8da3 0x752003c00703a9)))) (q (q (q (w 0x340ea400b8016 0x7560fe88d6801b 0x1f822fdc54d0bf5 0xcdc4a946f787c2) (w 0x1bbe28886ee8dff 0x226238dc6331489 0xdac202472d8c66 0x1cf62b785d68e77)) (q (w 0x1d4650f82530392 0x5245604755938a 0x2c00381ba8ebf 0x1ede1f285d48f37) (w 0x229a3f0c385114d 0x8d23f4c5630aca 0x93411a47ed80ce 0x3bc3f8c31d062e))) (q (q (w 0x22dc2e348998012 0x1a8e32486a291af 0x6524a9c5ad1389 0x1cc3dc8a458272) (w 0x1bcc1fb8a89097e 0xe9c31687530dbe 0x2ac60c587b89537 0x102c20280650789)) (q (w 0x175c1298a1e9583 0x95c2da4ae58ba2 0x18c11a4ae78c4a 0x265a575c33515d3) (w 0x2bb6005800d000e 0xd2c17d82f9053a 0x5b2577c8030692 0xcdc3134af1800a))))) (q (q (q (q (w 0x2b561788ad495e7 0x133a46bc58d11ad 0x132a57ac139089a 0x19f40c44af787ae) (w 0xc7c1a54af98ea6 0x186457ec27b15f7 0x1bb4391873f0b92 0x291425f46ed8de2)) (q (w 0x160456c839f07fe 0x291455e84be948b 0x29162c0839f0ffa 0x1ee408b81150371) (w 0xff452285111422 0x160456c8583077a 0x1e7423786590dda 0x2b442c6880512c6))) (q (q (w 0x135427887fd081e 0xda427d880b100e 0x17a4403855d1006 0xda427d880b1012) (w 0xdbc1fc46ed9006 0xea622983a8948b 0x2af628784bd097e 0x2b6457fc58b0e85)) (q (w 0x143c4b188090bd2 0x2c063fe84370ff6 0x13545808a9b1009 0x103c27d880b0f3a) (w 0x1bb421b87fb0a1e 0x200c1b484f10ffa 0x2c063a086188ddb 0x1bb44018add06d1)))) (q (q (q (w 0x2c0e17883488ddb 0x12f2582c27b1585 0x2c1e30c875f0bb6 0xd22584c5db0c31) (w 0x162c4434b0b929a 0x2c362c58580910f 0x1624587c24f0b71 0x1bb42984b118b02)) (q (w 0x2c4e17883468ddb 0x2ad258ac58b0b85 0x6da55ac5e90b1a 0x12843764b17804e) (w 0x1c5a376c80306d2 0x9242cec59d0d8e 0x2ad655a88068e2f 0x2a0a58cc09b032d))) (q (q (w 0x17a429c888f137e 0x2c6e2c08804937f 0x13243868abf132d 0x2c762f48ad68e1b) (w 0x265a58fc40f0a65 0x14c2590ca6f0226 0x16644534b238942 0x9ec2e44b258b36)) (q (w 0xbc42ff8b27869a 0xd2412882a89653 0x2ca43054b2b869a 0x1cbc302871d0e5e) (w 0x5740ac89969653 0xa7419a834a965b 0x2cc645b85c2965f 0x1882599c58d0b85)))))) (q (q (q (q (q (w 0xe7c2654ae795ce 0x2c461dc8b10966b 0x2c1a59bc30f0465 0x2b6a583c4e30292) (w 0x189a56dc5e70bd2 0x79c4a04b3985ba 0x2cee16e85f89283 0x1bb259ec3e51389)) (q (w 0xe9c4df4b3f948e 0x27142c08807100a 0xf941ec83df0a76 0x2d0637688091006) (w 0x10f429d8ab51635 0x14cc20783d707c2 0x1bb440488031682 0xf844a04ab58926))) (q (q (w 0x2ad440584fd0a66 0x1ff43fd86ed06c6 0x2cec3134941967e 0xf642c04ab58c42) (w 0x15dc12185a09637 0x200c5764b3b8afa 0x8e611c845695db 0x1d2259fc3a70975)) (q (w 0x14e459d47498832 0x113c36187151677 0x2aac38883a7167e 0xe9c29c85769683) (w 0x2d0e2c585a3100a 0x27125a2caaf0ffd 0x10445a088050b46 0x23ec291840f082a)))) (q (q (q (w 0x1fe440088030ea6 0x2d143a488071016 0x1ff43fd87ff1012 0x2d1e0cf879c968b) (w 0x106c2ea82a70ec1 0x2d2e2938b49881e 0xcf41a682fb15d9 0x9ec1a5833f169b)) (q (w 0x10642ae8b4f8b92 0x1cc5228abc96a3 0x1ee447988f10272 0x2d0c5a58b470a42) (w 0x23ec38e8b51100e 0x22444bf87110dc2 0x1f444008aab0ea6 0x1dfc24a849b0ff6))) (q (q (w 0x20243fe8aaf093a 0x291640587ff168a 0x148a38cc64d0e31 0x2af63a988fb1692) (w 0x2bb223ac47308e9 0x2ad214fc2a5053e 0x10445a042a588ea 0x181a5a0c523082a)) (q (w 0x2d162b485c903e2 0xb245a3c55d0c0d 0x16643638b450382 0x125430a86190b36) (w 0x22044a587230936 0x1d3c555862d0e92 0x18525a4c4190bd2 0x136c5a44b4b8b1a))))) (q (q (q (q (w 0x2d465a8880a96a7 0x20043fc87d116a6 0x1c8c3a4849d0efe 0x2b625a9caaf0c5a) (w 0x168c1ae8b5592c6 0x14544058a4516af 0x186418f8aee96b3 0x2d645aec5e916b7)) (q (w 0x12743bf8aab1296 0x2d66402880707d2 0x149c1fb818111e5 0x2cea479c139074e) (w 0x201c5ae8aab0e22 0x1c541d38aab1296 0x12fc47984110d86 0x12743bf8b59074e))) (q (q (w 0x1fe4400849b092a 0x1bcc3708b53095e 0x2af2479c75311f6 0x269a55ec80b0b46) (w 0x17a430286150ab6 0x252c3a78881157a 0x23ec291840f1556 0x16540e04abd8ea6)) (q (w 0x185430c82c903ea 0x17a453c86c70c0a 0x201459f8b41089e 0x148c20a8411157a) (w 0x23ec440894b11e6 0x20043a9874f1556 0x2d4c40387d10ff2 0x2af6153834a91e7)))) (q (q (q (w 0x2ad259dcb431015 0xfa45228b4186be 0x12bc59d880b0a2a 0x136c26a8aab0e22) (w 0x23ce5a9880711e6 0x291617d82f915d9 0x2cee1c683890ba1 0xe4e2ea83930ba5)) (q (w 0x20225a1c2a70bad 0xa7c22348f391e6 0xd7c1b185d10ba6 0xb74302855b156a) (w 0xa7e31386210bce 0x1d841538b4d15dd 0x111e552877f0356 0x2bb21e1c3db0785))) (q (q (w 0xd345a6c33d0542 0x6ac3b089250692 0x1b0c37a84ee96a7 0x177c06f845489df) (w 0xedc2c046f58bc2 0xa9c1a64b598b4a 0xbc420d876116bb 0xfd402983b096bf)) (q (w 0x1bd42a7853907f2 0x254436d812516be 0x17a430285630d86 0x27343fc880114f2) (w 0x1d4c370874f1102 0x23cc40484e509d2 0x153c44788068a9f 0x1d3c44088090bd2))))))) (q (q (w 0xddc01d80308a9f 0x1ee459681170136 0x1d842ac818b03ae 0x14a420d83eb07da) (w 0x13442778139088e 0x15dc2f5839f0746 0xda41be85390bbe 0x201453f844d08b2)) (q (w 0x162c2d185af0b5a 0x1fe44008803053e 0x22ec26a851507d2 0x22044e687070d0e) (w 0x23ec55587110e9e 0x1ff42a7880b0ea6 0x3b91e6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(25,1835103),(29,40046522829239036315343965273440509998),(33,954875282531164297),(37,4239536166933935209913535662506119),(90,3187019),(102,515043508500448168123758108806),(132,111225898279992692725637137),(146,3187027),(180,119859250970779),(181,1026944424327389391),(195,8633913992245169840270),(219,91819019944070),(220,94018043199622),(221,98416089710726),(222,124804368777350),(224,14905419600110310195234),(225,92918531571846),(226,95117554827398),(227,99515601338502),(234,15637995687),(243,139104060407989),(244,11275657350),(251,130870057148278909912268808),(261,206715971444761),(270,10994520702001000833034),(271,10994736874783114616842),(272,10994736881380184383498),(274,792729753295634571),(281,837765199746654346),(282,1053937981860438154),(283,1053944578930204810),(284,282280555201983913344918634514),(335,511826721573103236899954657785556029341742),(338,139104060408025),(349,11289920815357093109778),(351,102266997989522),(352,12483723443),(353,12081062034),(369,14351864145614343323654),(429,14794739153262386675778),(440,1468216364308684806),(457,132506990485680),(462,1135020363647705166),(466,6862832853051513225232),(468,19109680905699008494701080303833989126),(471,12175328513094859710474),(472,12175328519691929477130),(481,1067481768373346442),(504,284758551306549345371346485262),(535,1026937277300465809),(547,626470504079275810622965817373),(549,8412728729038447321295),(554,1522266157712302098),(555,1522279351851835410),(570,139104060383445),(571,119309092429970),(574,9003002016999626956948),(581,132506990739625),(587,977373487780929670),(593,125358889861273),(600,173176235835406),(601,8892357580805304344780),(603,9298217484421070184602),(605,4722789871818260496458),(631,2515266406971510306941989988876316),(640,138553499295962),(641,106389641527148872540094481),(651,1139543212648317098),(652,1414193508872699930),(653,166029410254862),(661,1085491220020134095),(669,1868003),(679,3529456221467958665814155431895086),(694,16108036264),(695,15638003880),(697,34156102435212852830846993),(706,71032804635589902595661994),(718,2271899778577775247328590166507564),(719,2515288693821595292415957181939761),(720,13429788193594314162220),(729,1135039063399416012),(730,1080994218401956012),(731,9298226494919463903404),(732,1135039063399170220),(763,16913440948),(764,16443408564),(765,16443482301),(782,8154442781860312883387),(790,28455207006),(797,2941243),(798,170426852646934),(799,14499438098204019736582),(800,1360188245690073102),(801,14647012050793696149510),(802,14315123789751604543522),(803,3121521),(804,14942159955973048975366),(805,15089733908562725388294),(806,15089887040847405711394),(807,111225898334040836727767088),(808,1914089222441615402),(809,20771479611372406942638275606601916430),(810,129662016957052695708565536),(811,3547451),(812,138554573168849),(813,3350793),(818,3514641),(820,11142315338119445266446),(821,3039535),(822,3514649),(825,3514653),(826,1008875042450677819),(830,3514655),(831,4722789838828884639758),(832,14499591230488700059682),(833,14647165183078376472610),(834,14499591248083033849922),(835,28992077918),(836,990912328437547147),(837,3187015),(838,3186987),(840,3285291),(842,196819158614063),(844,932356186829086879),(845,20335034462),(846,1873523286328262670),(847,3547439),(849,11326598117525976858630),(850,1085491219147604166),(852,684627416971264024),(855,3547447),(856,72846488503903778604712080),(857,932332543839166510),(861,1085481323140268174),(863,3350845),(864,711649014735487006),(865,14647165200672710262850),(866,2028448957264014187361744988487686),(867,14942313105852063088706),(868,80273610948722),(869,1080944184179867760),(870,80273610948636),(871,15052993570294320398402),(872,1053922586415644778),(874,8892375592454631850127),(876,716154810164428846),(879,3481935),(880,3514703),(883,113810125037703),(886,8301953677456122576942),(887,27808651491856696322809878),(889,3514715),(890,111838108835827811588194388),(891,1067481768574460076),(893,14020102025498757660732),(894,113812004135051),(895,1139513522478481561),(897,4169405565654012395567),(898,86871619608606),(899,3449191),(900,72541969220330036088324142),(901,96218677174414),(902,542281515718759107548736012334),(903,3039595),(904,3416427),(907,2271899778577775247328590166507581),(908,13466573562360965169186),(909,563003285842886688),(913,3481969),(914,3481963),(915,9335079442422489530507),(916,103915594293390),(917,1950091627960090666),(918,4612122917624390877215),(921,7505387898412235848170025041674314),(922,8412728729038447345864),(925,114363102478407),(926,1085481872828793000),(928,25569525854),(929,4722929496601989464156),(930,129207784136843),(932,38689795628729639025442895),(933,3383667),(934,11812544649),(935,28186771550),(936,76171219033846934517940424),(937,28723642462),(938,76171219020332837100945608),(943,11585118278274758623261),(958,125908712800351),(973,8412526043962317013138),(987,1085489020191482032),(990,76473192193789066321682570),(1001,8006823787225169404044),(1003,139104597278907),(1005,32644945066126123295170586),(1006,2974007),(1008,16617155289764583561958767352223170594),(1010,125903880405126),(1012,259997634494815537700442308642),(1014,1053937981860438171),(1016,8633918497494601515146),(1018,14020592919508079771708),(1080,8264925050529462878257),(1081,24025825315),(1082,1026940026280878284),(1083,113813011112078),(1084,3383655),(1085,2548015),(1086,1080987066072694873),(1087,932357836364718222),(1088,3449209),(1089,38689906381259372707381328),(1090,38689906381257172073250864),(1091,13577871088677286715472),(1092,12416622768),(1093,10671472775),(1094,34155733495845923034759193),(1095,206715971575896),(1096,27717009502),(1097,3088695),(1098,4722789854223926706202),(1099,576524530286788664),(1100,8634026588833729331347),(1101,4722803383716721393696),(1102,4722803383716452892704),(1103,207264921960486),(1104,522479685759336518),(1105,3121467),(1106,8855148803293056737310),(1107,2028448957264014187371642338213922),(1108,3481959),(1109,233652798144550),(1110,576524531561906264),(1111,1058466873409683663),(1112,1058466322848465038),(1113,1026940026280878283),(1114,936862532081139847),(1115,24764219486),(1116,96218677321870),(1117,3547423),(1118,1058448728514674830),(1119,166029477404714),(1120,114852675792886373586575389),(1121,1661854653933240334),(1122,1080983764853334109),(1123,2482463),(1124,87421309051022),(1125,10671513742),(1126,8670739917045080899614),(1127,170435509944342),(1128,86441664500191847218667534),(1129,1414193508939948058),(1130,11142315338119512449038),(1131,38690238422652149052342320),(1132,4612194984015058894896),(1133,8892357580805304344776),(1134,11179150264627227738126),(1135,1288082821822488590),(1136,139104596893867),(1137,1139543212648366288),(1138,1026944424864342170),(1139,1139543212648317130),(1140,1715930288477519914),(1141,123709018415257),(1142,132506252411087),(1143,10671571097),(1144,10671562894),(1145,52592995956620085753929774),(1146,113811198828698),(1147,1013397337601638536),(1148,13688060632172052840508),(1149,3514721),(1150,132506252411081),(1151,2744623),(1152,3449143),(1153,2842939),(1154,3416379),(1155,2580767),(1156,981864992377716826),(1157,1134987379708313724),(1158,1008886590141939808),(1159,837749804301860922),(1160,1135011022429913265),(1161,138550948855988),(1162,114852675792884724251983932),(1163,1139536065151566031),(1164,1058466322848145543),(1165,15101296793),(1166,9335079445721360490696),(1167,1139536065151492249),(1168,1139536065151606984),(1169,1482928),(1170,16980345005),(1171,1139531116141191322),(1172,1026942225639637192),(1173,3481903),(1174,67705712620638843091812430),(1175,936862535503962271),(1176,7822338331537795268742),(1177,13355929156954310008879),(1178,129207784259693),(1179,170428060786710),(1180,157783676993558),(1181,16980418780),(1182,3023135),(1183,28411823021477616710500366),(1184,68010121061590514520817710),(1185,4722789853673566847002),(1186,4722789847626051534862),(1187,16979976365),(1188,1139536064883155144),(1189,3416445),(1190,842274846687830140),(1191,1058469622188753101),(1192,14315123807345938333762),(1193,9335137994165515296968),(1194,16980418748),(1195,1135006073687965820),(1196,262466865186225991416331452422),(1197,8264952085322104832046),(1198,96217939001483),(1199,87421510426771),(1200,102815008759955),(1201,227),(1202,102816686686381),(1203,139100771729562),(1204,114363102478537),(1205,842260551895662682),(1206,1058448728581857446),(1207,1139545411738575036),(1208,1062978718233223343),(1209,932341340804694166),(1210,132503769120943),(1211,2973999),(1212,2213875028713502097430),(1213,1134993975368638494),(1214,14698143891),(1215,3416411),(1216,138549069357086),(1217,10671538203),(1218,114363102470286),(1219,9335137992517120303182),(1220,16980517037),(1221,121508115685522),(1222,121508719681685),(1223,68917073707744516361486534),(1224,116560313409685),(1225,76472970792326687863947406),(1226,196820165247014),(1227,783706608773414958),(1228,121508115734677),(1229,927821796849270862),(1230,1053929181941620766),(1231,128653464461342),(1232,1053965465825337440),(1233,16443408563),(1234,8264857500385557954656),(1235,132506722107501),(1236,986391134678106271),(1237,842269899086741643),(1238,1085497267870630056),(1239,16107962497),(1240,132505715417264),(1241,1135030266030194781),(1242,129206173802669),(1243,2028404386283890317982686632820742),(1244,14161272986),(1245,986375739636080782),(1246,3383659),(1247,4612203994514123849802),(1248,37783101309055212905431096),(1249,94905289007684416478355482),(1250,1085497267870892232),(1251,12416557208),(1252,120406858686539),(1253,139100838338653),(1254,3449203),(1255,6899911030021515526280),(1256,102815747006618),(1257,8634058125027579117706),(1258,87421510336535),(1259,125359426838732),(1260,132506721845357),(1261,8707908161061572706400),(1262,111225898279992692725645329),(1263,113810125013127),(1264,76171219020309195453202601),(1265,114363101986951),(1266,8634058125023820988551),(1267,8634062630277010899082),(1268,579422134822602597914417160330),(1269,1630414672786972770),(1270,986402131404865678),(1271,173176839880742),(1272,1135039609732268201),(1273,10671571091),(1274,1139544862318485724),(1275,123153691877472),(1276,1666400589322010674),(1277,1657395039200706640),(1278,67707926288481080732336224),(1279,990912328639144083),(1280,1085497267669557424),(1281,1026940026280837319),(1282,125359426765004),(1283,8633913992245169733770),(1284,8634062628074497925258),(1285,3416435),(1286,309520072913306434920503533597),(1287,113813010628743),(1288,8412728722990126645398),(1289,68917073748282960053321878),(1290,129207784038539),(1291,1135011022429954220),(1292,1855553422200864824),(1293,986402131606552718),(1294,1062963873080819824),(1295,1135037413930401964),(1296,990912329109029063),(1297,2580783),(1298,102816753819802),(1299,3121529),(1300,38690238436163498361454648),(1301,102815008669786),(1302,1026944424931451080),(1303,2066260542078180442126),(1304,1400645325454360590),(1305,8043708237934213775455),(1306,12617941144),(1307,131957099675753),(1308,1085492869623087313),(1309,1507389),(1310,87421510361227),(1311,981897978665754648),(1312,2028404384168011861222355525255174),(1313,2170465435547780508135207559380998),(1314,833261600119136302),(1315,15101264077),(1316,1666395090623021115),(1317,990912328639144095),(1318,87421577486478),(1319,1507501),(1320,1058448728581857422),(1321,1008908578830680115),(1322,94018915745931),(1323,11476918411),(1324,932339692342599830),(1325,72543814250580058970390670),(1326,9335079442422691348680),(1327,120410080764051),(1328,139100771664026),(1329,116009148301459),(1330,12617949363),(1331,15101296841),(1332,16443211957),(1333,940872212958198064136441004061),(1334,1058466322915647686),(1335,8412661165696778182803),(1336,1139544861244612796),(1337,120410617782426),(1338,1026944424662892697),(1339,123709823754385),(1340,4722929496051294076984),(1341,4722789871818260496410),(1342,563003285842837578),(1343,8634067138824709456076),(1344,986391685037965471),(1345,13356005721448725102666),(1346,109413823348873),(1347,10551947470165694996502),(1348,856686849419560108616812060701),(1349,76171219020335037466517712),(1350,134702725243050),(1351,86441664356061815668711446),(1352,684626310412361752),(1353,62871522110316104501043340),(1354,19109680888365429687179597584112353314),(1355,12765709902292852490266),(1356,900821639964467334),(1357,28913305321698769207915172537695584285),(1358,1139539913509281994),(1359,1139539913509298381),(1360,936862535235395729),(1361,111225898279994892219064399),(1362,783679664563691545),(1363,871548476862227118711013711904),(1364,12349415569),(1365,27918336094),(1366,38690238350587407785787421),(1367,783679667718283310),(1368,708154296573985244559505047566),(1369,15200693646216236204092),(1370,139104060408020),(1371,1139514621250977838),(1372,576512433108434966),(1373,111611101790347),(1374,16174776465),(1375,114363102478471),(1376,8634058125577939419334),(1377,1441849),(1378,15637807273),(1379,16174940329),(1380,783710457935806494),(1381,238047623168022),(1382,130307229155533),(1383,196820165476422),(1384,316950433269073898775002185808),(1385,104575551798932479471476767),(1386,11811659833),(1387,72541969220339931693121582),(1388,8707921672962785788108),(1389,8707854090374294167598),(1390,15101239504),(1391,1693481561586827352),(1392,10671538315),(1393,86441664446133808216096785),(1394,9298244509318241714380),(1395,9335151511563212128460),(1396,1053937981860438159),(1397,8633927509641658720399),(1398,810743601982406702),(1399,1085470875967496238),(1400,981886983751155847),(1401,139104060407995),(1402,120960976576539),(1403,990912328639324365),(1404,4722789838828884672534),(1405,1441853),(1406,499761),(1407,8744333220417893023836),(1408,4722929496601049923644),(1409,1540153),(1410,466993),(1411,517286693199637728055689100903967571271709),(1412,940873120095320660024565923891),(1413,846779545826828412),(1414,129207784521837),(1415,1135039063399170219),(1416,76171182131347190535807180),(1417,12617908281),(1418,13577871061738245128272),(1419,91819019985034),(1420,87421241925767),(1421,1062978719844114637),(1422,594263811853065264371973423150),(1423,15101296721),(1424,4624909386111603211085165754400814),(1425,15101296853),(1426,20771479616325677961960456857401491490),(1427,13577632370957994491984),(1428,15200693639618360967248),(1429,1080965077316993168),(1431,16174768301),(1432,4722875449008146071632),(1433,111225898334040836727963728),(1434,120960977616971),(1435,6973652980766849851530),(1436,1139545411738632373),(1437,132506990485703),(1438,8892357585753039544520),(1439,38689574254288856049926223),(1440,139104060408009),(1441,132506722107537),(1442,113652604423937924214161449),(1443,1693423836421038136),(1444,174245343383711541699307097791420135129122),(1445,114852675792886373922201692),(1446,76471531757117960610783278),(1447,7464553184397611551877493342994478),(1448,7464357583523621553599171657326638),(1449,626464157587666722493244383261),(1450,1062978719307120844),(1451,9335137998014477091017),(1452,1085496717980950733),(1453,7707912389080488747844860654616622),(1454,16174743697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521993,get4 s2521993 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521993 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x225c1788b530f39 0x23ec294880b09aa 0x29143bf46db8ea6 0x1e74522c1a916a6) (w 0x179c56d862504ae 0x14a440584d50db6 0x201c3a988fb0832 0xee404854f0076)) (q (w 0x167a2a7c4ed0f39 0x15742e185c907aa 0xefc59b84ce8b3f 0x16042c18471049a) (w 0x168c4fa8ab50c4e 0x20042b8859f100e 0x258c40584d50ff2 0x7041098ab68db7))) (q (q (w 0x15542c581dd0af2 0x17b42fe8adb0c4a 0x254409286f50bce 0x1f443fc88010d8e) (w 0xf2c2bb4ab78a72 0x1c1c55b4adb87aa 0x2aac388874f139a 0x201429c8adb100a)) (q (w 0x18b438887230db6 0x13542a7880b1556 0x125424d88f30ffa 0xee404803b0a3a) (w 0xbc418f82a7069d 0x2aac4a588970c32 0xd3c2f48808869f 0xa7c2d68a7e869f)))) (q (q (q (w 0x4d40cf8ac8853f 0x252402084a90f3a 0x14e42ef844d053e 0xbc42ad88e3100a) (w 0x145440188970c0a 0x1dfc3a78881139a 0xcfc311429f954a 0x179c3ce84470b5e)) (q (w 0xd3c4058809053e 0x148c207841b0ec2 0x201c3a9889b11f6 0x1ff401d83e90e92) (w 0x2bbc3bf429f91e6 0x17a430c831f093a 0xec4048aab1296 0x934119434f853e))) (q (q (w 0x111e2678627061e 0x252459d8b210921 0x2ad2223c803088e 0xefc22384590986) (w 0x258c2c08583076e 0x165c2bb44478b46 0x87255bc6450746 0x15dc2be859700a2)) (q (w 0xd6c20883a307ee 0x1bd415b86e90d22 0xd6e3fc88010bc2 0xb8a1d1cab712a1) (w 0x2ae44cb82b9009a 0x1fe407e810d0226 0x131455a46918fa2 0x1ef42bb831d0b16))))) (q (q (q (q (w 0xb8c3fb804d0756 0x179415582b9056e 0x1a44248844d08b2 0xdac1b781dd0746) (w 0x18042f685530aaa 0x1b8429c835b0bfa 0x1d4c38389cd0e22 0x111c402874f1556)) (q (w 0x1fe440088031012 0x125424d84930fa2 0x1ff414f849d0efe 0xd3e1a7880b11e6) (w 0x1fe44008b4916a1 0xa7c24e877f0fa2 0x201c01d862d0e46 0x2d2a01dc809069e))) (q (q (w 0xefc268429f8bd2 0xd6e16882c2869f 0x180618e83a38632 0x1a461c8839711c5) (w 0x265a3dec9630b01 0x14ca479c113021a 0x162c2ec4ab79472 0x226607888989593)) (q (w 0xd2409a898d026d 0xcd41148318931b 0x2cb65918ab69643 0x250459bc4a511f9) (w 0x1ffc4018b2c9693 0x13cc5a44b4b8076 0x1ffc1f486ed1696 0xec3ff8b370076)))) (q (q (q (w 0x14c42498b1c966f 0x202c404803b0ffe 0x13cc4a04b4b966e 0x1ffc1f486ed1696) (w 0x15742e449418076 0xd2c207827b16a3 0x129431687230a6a 0xc7c01d87ff1282)) (q (w 0x252c5a584d50c32 0x17a459b88071556 0x2ad24a0c80b1012 0x14cc37683e106c6) (w 0x2c5456c4b3794ce 0x2a6c3918805162b 0x258c207855d0c5a 0x12945a48535100e))) (q (q (w 0x13f427a879d0ffa 0x200c59b84d51242 0xec3ff894107d2 0x25062d68ab48077) (w 0x4d409b80e101f1 0x2a6e13d89d881c3 0x16042c483e5161d 0x1a0c347821e961f)) (q (w 0x195632a87528d07 0x1344226839f0e65 0x24945224733899e 0x2cde2d28580948b) (w 0x21d623983df10e9 0x189a5a4c5a50ba1 0x2a725a5c5ab136a 0x3b41614a9d876e)))))) (q (q (q (q (q (w 0x8725a9c3150632 0x177a346c6450d1a 0x2c325afc74f139a 0x155a586c5c3073e) (w 0xd8c3764b618ab6 0x113c1d44b6386be 0x2d9620785d68753 0x6225a4ca391691)) (q (w 0xf6c2654b678202 0xf7c1b44b6987ca 0x2cce20c8b3296d7 0x148c30a840f134d) (w 0x269e26d86f90e7e 0xd1a5b6c5af0c45 0xe7c39d4b6f866a 0x2c1e1948b0696e3))) (q (q (w 0x22ba5b9c0a30329 0x1acc5584b7588da 0xed41b44ab180e6 0x2de6127823296ef) (w 0x2dee04f8099132d 0x2d64a880b5075d 0x22ba1d7c5ab0c45 0x2ac25bec47908e2)) (q (w 0xabc2f04b7f8272 0x16a455a45ef8bde 0x2b7c4d34b8186d2 0x269e3a788911102) (w 0x162456fc0630811 0x11cc5ba4b83877a 0x2cde1da8b3696eb 0x22bc268845b16fd)))) (q (q (q (w 0x297c4cb4b7f8772 0x93c5c18abf0466 0x2e0e1dc85810b12 0x1344386c0ef0e19) (w 0x1a125c2c3b9115e 0x1b4a5c3c6d3083e 0x2e1c1b84b898d0a 0xcf45764b878a4e)) (q (w 0xd2414d8b4c9717 0xbc43b08b4d869a 0x202c291860b084e 0x22442f486f90e5e) (w 0x2b5e403855d15ae 0x2e2a4d3c5e9134d 0x269c4058b8b867e 0x2bbc5638b830ffa))) (q (q (w 0x2a94291877f081e 0x1fec448889b0df2 0x200c29d8ad70076 0x2c924d3c7ff1012) (w 0x185430382c905ea 0x2c9a5c1c5e90c32 0xbc45a68761084e 0xebc5764b278e3a)) (q (w 0x2d3417d82f91716 0x2bb629384270ec2 0x2bb2290c521169d 0x148459386070bce) (w 0x1cbc39f8b831016 0x200444886f90e3a 0x125424d87d10ff2 0x201c2ae849d0efe))))) (q (q (q (q (w 0x2c2e19b8b0a95db 0x2712593c73f16b5 0x2c9a5a6c37307fa 0x2c9e40585e91122) (w 0x2d34248844d0975 0x1ff41cf83bd11e6 0x2c9c2d184470b02 0x2bb424e877f0926)) (q (w 0x14ec3ff8809134e 0x111e01d87fb1006 0x2e2c18f86fb1015 0x103c3bf8ac715de) (w 0x2b5c44d8523154a 0x12ee448873f0df2 0x202c00d8521170d 0x1c242ae829f0aaa))) (q (q (w 0xec3fc8801100e 0x1cfc38e86f90a72 0x126c3a787071122 0x12ec24e877f092a) (w 0x15940ee85548a43 0x16542c98a948a77 0x15962f486150bc2 0x2bba384c3370629)) (q (w 0x178415b87f7066e 0x202c290849d0efe 0x1254383853b0aca 0x1d3c4e684bb0936) (w 0x1f4429c88910e7e 0x1d822b2c8010ff2 0x103421d80730182 0xf241e7823d080a)))) (q (q (q (w 0xd42bb8579073e 0x1a14340865b0b2e 0x6c1b886d30dae 0x17f42a9855506d6) (w 0x148429d85650bda 0x12ec24d8495093a 0x2aac33187070e22 0x201429c88910e9e)) (q (w 0x1f443fc8801088e 0x20243ff803b0ff6 0x3061cf8408806b 0x24a21e7c36b0aa5) (w 0x584558444787b2 0xa6c4a644bb8272 0x148619b83490696 0x15963a986f3097d))) (q (q (w 0x265c2cbc3bd0811 0x10d4205837516f6 0xed443f443596f6 0x10d45bd83690cb7) (w 0x6c1b844359006 0xf6c2e846638aaa 0x12ce21684b28d03 0xda23b0c43312d1)) (q (w 0x11d62d1869108ea 0x10343e8c0690329 0x21fe1b98ac08fef 0x2b923a8c3db0ea1) (w 0x1d444e246818d02 0x23ce1c385528ea3 0x202a062c0c5008d 0x153e3ff80350a9e))))))) (q (q (q (q (q (q (w 0xd43ff8aaf0ff9 0x269e3978604932f 0x1ee24a0c3631281 0x4e4558818b02b2) (w 0x17444034a9580e6 0xdac2a9855b0b7a 0x15dc207840b0b16 0x1c443838529152a)) (q (w 0x2aac3a786f90cfa 0x201429c88910ea6 0x132c26788af073e 0x1fec01a84d50ffe) (w 0x2a5640489970076 0x14a4399840f0e19 0x2aac37c87111416 0x1cce40285391122))) (q (q (w 0x8cc20688bb0975 0x14a43a284890e02 0x2d2c20784d10b12 0x13543ff8b850772) (w 0x265c01d87fb006a 0x1ccc54a89630a9e 0xd426a87ff152a 0xec3fd89970a9e)) (q (w 0x24f45bf44bb9012 0x10d41be8a5b0db6 0xc3c3128b7d06d2 0x1d1407785a30466) (w 0x2d2c26885890b02 0x200c45783b9153a 0xec3fd860d09aa 0x14744b1854f132e)))) (q (q (q (w 0xd425d84670ffe 0x1b6e09286f4886b 0x1bd42fe86630aa5 0x126c4a8868b024a) (w 0x1c1c56d87f91002 0x2aac3a787111416 0x1ffc21a88050a72 0x20244cb803b095e)) (q (w 0x10d601a84bb08ce 0x132a25dc3630b69 0x198e1d989270e1a 0x13543ff8a450f39) (w 0xd62a78435006a 0x2d8c0b589c51639 0x200c01d87fb006a 0x12942f48aff0926))) (q (q (w 0x202c3fe84e3006a 0xa7c40244358f3a 0x201c555894b0b02 0x1e7440587fd09c6) (w 0x14141ec8963159a 0x2d8c0b584350a5e 0xec3fd80351006 0x1414566835d138a)) (q (w 0x2d8c0b584350a5e 0xd401d87fb1006 0x153e4818306886b 0x5ac4eb84f30a65) (w 0xec3fd803516c6 0x5ac29a84351006 0xec3fd803516c6 0x129429744359006))))) (q (q (q (q (w 0x10d621a88088d17 0x129437ac9211701 0xd421a880316c6 0x1c3649085328e03) (w 0xec3fd8b631239 0x1cce01a84351006 0xd743cec38b1581 0x2d8c0b587010e66)) (q (w 0x200c01d87fb006a 0xe2c3488ac08e03 0x1c0429a469186ba 0x1fec4018b6302d6) (w 0x275a380c0350076 0x1c0427a852f0cc6 0x200c5b1816b086a 0xd601a803b0ff6))) (q (q (w 0x202a01dc6370ffd 0x24fa21ac0350c5e 0x18d440346638202 0x254c4eb4701806a) (w 0x275a399c803072e 0x200c39985d10b5a 0x10d401a803b0a6a 0x128451c45ad8e02)) (q (w 0x28e427d85311006 0x200c21a87010b5a 0x248201ac0350076 0x195c183403b894a) (w 0xda41f285d0886b 0x1c0612986228b5b 0x2c92399c0a3032d 0x4c2400c5f30be2)))) (q (q (q (w 0x52425e480585b6 0x240e552877e900f 0x186a48ec22d0639 0x15a459249278652) (w 0x8c418e493d8ace 0x265e08a8198927f 0x29160a5814f0c95 0xc6452dc2d10639)) (q (w 0x2a9627d8626952b 0xc6204ec09d04ed 0x258c2c44aaf845a 0x2b5e14682749563) (w 0x2bb645c81e904f1 0x1cd2577c2d10c49 0x3bc265473588e6 0x16944eb4aff89a2))) (q (q (w 0x11cc23684ce963b 0x2d2e059840a964f 0x16242c183db0781 0x2d3e21c8532969b) (w 0xa845adc2fb0699 0x2df617c834896f7 0x102420583d91405 0x2dfe05282769407)) (q (w 0x354104839b1525 0x94412986269703 0x2e160fe81e89707 0x2e1e18c80ed0629) (w 0x2e2e0a085110315 0x102a5c6c1ab0f2d 0x133a5c7c379013e 0xadc2f04b919292)))))) (q (q (q (q (q (w 0x2e5616982c29727 0x2e5e07480250375 0x2e660e4828d1359 0x236e202876111b5) (w 0x230e32782171185 0x14624ddc1151375 0x3a40dd4519841a 0x13442378b6a9737)) (q (w 0x72411b4b6b89a6 0x19c5038aed03d2 0x8ac3004b9d95da 0x6e40db8278973f) (w 0x2e8e0fd81e89743 0x1ac5764ba584ee 0x2a43fb4ba78812 0x288e51183068fef))) (q (q (w 0xc124fec15d13f9 0xf942dc49ef93de 0xaa40ff83489753 0x16245bc85809757) (w 0x2eb608a86a896f3 0x2daa5d7c36b0ab1 0x2dae20684090712 0x16225d8c15d0329)) (q (w 0x76c5204bb38772 0x14e42ef41db83c6 0x2ed6142876283c7 0x2e261a88b8906e1) (w 0x1c0a2f1ca0b0bc5 0x1a7c1324703850a 0x2ee615b82e8976f 0x2eee1ab853f1481)))) (q (q (q (w 0x9a25b7c29d16dd 0x289c3034bbd8102 0x15f44e485e4977f 0x16e24e4c7111416) (w 0x109c4354bc184ae 0x2f1626a84d09787 0x102a35dc3750d75 0x10ce2198ae5071a)) (q (w 0x2f1e15683230605 0x2f2642285e9108d 0x16225e5c5390bc1 0x1d6a5e6c58307b6) (w 0x1d925e7c081011e 0x2f465e787bf00fa 0x19fa5e9c41d0b91 0x4fc3d14bd5811e))) (q (q (w 0x1eba5ebc80f0f7e 0x2f6640d87cb027e 0x14925edc13f0f4d 0x169c2c14bdd89da) (w 0x2f8631885c297bf 0x2a8a5f1c41907ed 0x2f0418c4aa38c72 0x1a1a5e0cbcd0b06)) (q (w 0x1924349472b8e56 0xa543b94be5843a 0x2c00386c897cf 0x13545794be990be) (w 0xa240034beb8b16 0x6e41394bed851e 0x1c0db800b000e 0x1c4874bef8016))))) (q (q (q (q (w 0x65a5f8c8170016 0x2fd60878bf3815a 0x7a25fbc15912bd 0x2fe613a8273004e) (w 0x18458b4bfb8446 0x2fc258bc27504e6 0x56c18c4bf1801a 0x2ffe5c38b1697fb)) (q (w 0xc625f7c00d17dd 0x11bc22e4bff97fe 0x2c3604c01898a 0x1f1c00687c7000e) (w 0x175c1f08a1e9807 0x116c2484c058ba6 0x302616a8314980f 0x302e0ff81fb04e5))) (q (q (w 0x17e2606c33b16a5 0x2384127896f92de 0x30462d78b98981f 0x304e11385ab0b05) (w 0x305611187290631 0x302260bc9631699 0x25bc2fb4c09859e 0x106c21388368bef)) (q (w 0x136c26e87b292df 0x56c0ab890c9833 0x169c4d64c1b9026 0x205c0064c1d83a2) (w 0x12743bb4c1f82ae 0x308e24e87869843 0x1e7a612ca390bad 0x174a613c81309ba)))) (q (q (q (w 0x2b413a4c298b46 0x30ac5d182729857 0x222644482fc9857 0x1c2a616c3a707e9) (w 0xd041a54c2f80ce 0x30ce0d3879e9863 0x3a4f9c15713e5 0x30d605680a1014e)) (q (w 0x30de08b80ad0331 0x6e422d89e91375 0x8b4115815f186e 0x27a6161831c9377) (w 0x211a61bc06b0371 0x306660c87a509da 0x1dca61cc39d1071 0x211261dc7750bd2))) (q (q (w 0x18c18c4c3d8bd2 0x17da61fc15b032a 0x1412620c62305b2 0xc5a621c531148e) (w 0x1c25cbc195172e 0xf8e06580d307c6 0x2e5a622c0630c01 0x11dc0964b97987e)) (q (w 0xf6087803d026a 0x16d223bc0ad1115 0x188c1168c4787ca 0x312616c8c090c4a) (w 0x4b2625c3330691 0xaf41894c4d8402 0xa24147800d0666 0x8b45a64c4f84de)))))))) (q (q (q (q (q (q (q (w 0x314e604834898a3 0x2fba62ac22d0b11 0x315e19a83331816 0x298e0048a6313cd) (w 0x31661ae835f0a09 0x298462dc26f0695 0x30644d94c5d866e 0x316662c8a669367)) (q (w 0x189262fc58d0f91 0xb64623c623188e 0x318e249853098c3 0x3196139822d1809) (w 0x31261998c490691 0xda204ec1e50139 0x9da633c43f0886 0x13fa634c0250056))) (q (q (w 0x11e41ef89211292 0xb241e887e098d7 0x18542e1824503e2 0x1f8631885c50c2e) (w 0x31b604c809f0d81 0x8da637c4190a4d 0x302c638c27700c6 0x31ce0ff81fb0392)) (q (w 0x4ba63ac55d0b89 0xcdc1a340418082 0x168c59c89f498ef 0x188c63586269673) (w 0x1d4c37083f698d7 0x179263cc50f074e 0x28e42974c7b939a 0x31fe2d1862298fb)))) (q (q (q (w 0x12fa640c3a70f81 0x16345984c83874e 0x85c2bc4b318c62 0x321e26d87c0990b) (w 0x1022644c4d50c4d 0x18dc4294c8b8772 0x22ac3164c8d8c5e 0x5242b248ab8a72)) (q (w 0x323e24e87788acb 0x32461af83630891 0x324e144833f068d 0x11a64ac06304e5) (w 0x2ac5d34c97872a 0x325664a8276974f 0x32661ae8a7511f9 0x326e151829d1805))) (q (q (w 0x327621b844517a1 0x21da219c35d0865 0x2d9a64fc35d078a 0x29c4d54b678336) (w 0xc641158b9a9943 0x17c0384ca3862e 0x329e27989d6994b 0x32a651c8c670551)) (q (w 0x300237bc2530ded 0x152c2db4c0181de 0x32ae01781e88b6f 0x2b4a636c0a318d9) (w 0x18c43274ad38a22 0x1e6e006879a8c9f 0x245237dc62f0df5 0x43c58c49158c62))))) (q (q (q (q (w 0x30460e88c10995b 0x2a22657c22715ad 0x144c5714a898a1e 0x234628888d095c7) (w 0x2eea348c3910d21 0x18e46374bbb836a 0x8e61aa823898df 0x2d2599c6391665)) (q (w 0xc5d340b586a6 0x280e2398a02974f 0x31225f2c1b117c9 0x72460e4c49839e) (w 0xf60e5803c983b 0x22b2531c15914c5 0xc06648ad8c6a 0x29e63178a78819b))) (q (q (w 0x1d22568c63115a1 0x18d45a247498c72 0x2c962a18b24968b 0x200249ec5411279) (w 0x6bc0ed48018a86 0x1fa62a087e883b7 0x2f8a594c6351651 0x142c6374be38a16)) (q (w 0xa7e31a829e98df 0x2e7a5ccc1d11731 0x1401e4b9f8012 0x1d262858748807b) (w 0x230a59fc50f167d 0x18d42cf48c38c62 0x32c612785b48b3f 0x24e32186610125)))) (q (q (q (w 0xf12330c2d9068d 0x1eca1e2c069098e 0x2fc2659c853033e 0xac0cb4bf1902e) (w 0x32de03989d4996b 0x2bc265cc5390aa9 0xee45b54af18006 0x32f64e383469977)) (q (w 0x32fe41d841b0ee9 0x33063ac841b0f45 0x1ac661c24f046d 0x32546614cc58afe) (w 0xd7450f4cc384e6 0x1cc0eb8276998f 0x15242a585d29993 0x331e663856e9997))) (q (q (w 0x2c7a666c067162d 0x111c2994b1f89aa 0x11bc224852e999f 0x2452668c35f06c6) (w 0x1ac1194cd389c6 0x1aea66ac5830b02 0x107441746bb815e 0x2840cb4cd78ed2)) (q (w 0x336e05888b499b3 0x16e266ec3290df5 0x2e8266fc583179a 0x2fb40058ce1801a) (w 0x15f2671c289051e 0xd7c1bd4ce5874e 0x33a6241840499cf 0x26b2675c97b0f99)))))) (q (q (q (q (q (w 0xe6c02449ad9996 0xf9e1f3807099db 0x33be13b81d50815 0x33c619a833317dd) (w 0x2bca679c0e7062d 0x17dc5b64cf58b46 0x17a44314b6d8b5e 0x17a45f44cf790be)) (q (w 0x1c005800d1216 0x340de4cf999ee 0x33ee2a380070016 0x33f63b9841d1071) (w 0x33fe43685e910d5 0x34063d884e31089 0x59a1d9c3b313ad 0x340e5c3831900d2))) (q (q (w 0x192a682c22d17fd 0x300a09dc13d0276 0x191c3274d078542 0x31860e78c608c8f) (w 0x229a684c5f70c45 0x12ec2fc4d0b8be6 0x160a25dcc471a12 0x1d6a686ccdf04a6)) (q (w 0x331c6024d0f850a 0x18bc3a086fa998f 0x28061518a008e83 0x1f32688c161162d) (w 0x13b4019831f0e82 0x1f0c3cb83370f9e 0x14c4100898c9a27 0xadc1754d15869a)))) (q (q (q (w 0x83451182669a2f 0x524329878f0b0e 0x27cc14287810652 0x28c3c886a90eae) (w 0x10244e280730152 0x24bc3bf878d157e 0xf943bb85110ef2 0x28fc25289d7088e)) (q (w 0x14b426a878d0f0e 0x83447486fa8ca7 0x1e0418b831d063e 0x945cd85e9141a) (w 0xe7c50984c70776 0x1ddc26a84050816 0x1e4c29c84f50f2a 0xda41b98a6d0f1e))) (q (q (w 0xcc279878d09e2 0x24be29a803291d3 0x194e47480330ca6 0x1e5449084a5122d) (w 0x194e019878d0ca6 0x1e4a474c6fb0f25 0xd2417886070bd2 0x252c44088e9063e)) (q (w 0x18ac2e4871f0e42 0xac03381b68e43 0x9dc0cb81951196 0xa143bf80b304ea) (w 0x1de42ae872104f6 0x1d5c3c387950a22 0x10e422589210f22 0x194c2078431086e))))) (q (q (q (q (w 0x6de01984d50f1a 0x2eb40ae8abb09a5 0x194e3c68a11022e 0x1de432984c51371) (w 0x13c41b483890a26 0x28fc019878d09e6 0x275c49781b70f0a 0xcc0db8a3f09e6)) (q (w 0x45c5d641b78f1a 0x1c860598cee8ca7 0x1e34005800d0d51 0x1b42474c78d000e) (w 0x215c006800b000e 0x3400381b89373 0x2c003899a9423 0x1e92509c833001a))) (q (q (w 0x62c4688a23827e 0x321438785e09577 0x992387c2b70a72 0x20f2335c5e10cd6) (w 0x288a5d6c82f074e 0x1f741744a2382a6 0xadc29c81e1190a 0x346619b86228fbb)) (q (w 0x9ca68dcccb17dd 0x347e0eb8d1d841a 0x1952690c0811071 0x127444d4d238c6e) (w 0xcc42887930c6e 0x243426e89089a4b 0x1c4864d278d9a 0x3a694c00b001a)))) (q (q (q (w 0x1d5a695c6cd0356 0x2272696c1ab0352 0x8dc13a4d2f8c6e 0x1e5a698c003004e) (w 0x1efa699c14902a6 0x1e7a69ac50f0a22 0x2c0074d378282 0x34a64258d289a73)) (q (w 0x784132887b1771 0x2144409884d042e 0x2fa60068be890f7 0x23fe13388ff07ed) (w 0x175a5dbcbb70d0d 0x18c43164d3b8876 0x34fe09f8b669a7b 0x64a6a0c1ff1a51))) (q (q (w 0x87a6a1c195004a 0x3516181830500aa 0x15140f682cb0381 0x43408981b89a8f) (w 0xe5406380469a93 0x352e2c68c84818f 0xd2a6a6c2950695 0x107446b4d4f8536)) (q (w 0x153c25f4d518c62 0x7960f282768a9f 0x354e0a9807d0315 0x64a6aac4e50d8d) (w 0x95c5ff4b97972e 0x13a427286ce9aaf 0x356e1df85889ab3 0x3552553c49b154d))))))) (q (q (q (q (q (q (w 0xbcc3264d5589d2 0xe7c5694d5d85ea 0x17142ff86169abf 0x181c30885c48bff) (w 0x30603980c08c23 0x26aa6b0c0a10329 0x1c942bc49ab812e 0x359605582749ac7)) (q (w 0x2afa6b3c3b915fd 0xeec2044d698772 0x53c1714d6b8132 0x35be2bf84089adb) (w 0x358e2c68d631a79 0x1a1a6b8c4450ba9 0x156c4ec4435886a 0x35ce1da858693b3))) (q (q (w 0xede2d283b70b0d 0x12fa6bac4390a69 0xd2a2bac61b0aea 0x1cc13b4d77852e) (w 0x35ee0eb82729af3 0x29d26bec10705c5 0xb3c4ba4d7f8856 0x162c6444d8185a2)) (q (w 0x4b401084969913 0x8616a82db0262 0x2e1224bc3931291 0xf8453a4d83804e) (w 0x361e0b5852e9b0b 0x3d2403c4dd100d 0x12ac63340f588d6 0x1912235c5310a66)))) (q (q (q (w 0x30a46394d89864a 0x18d45a34d8b840e 0x363e26e86549b1b 0x17544d883e506d1) (w 0x364e1538d3a9b23 0x365617a81d905d1 0x365e135818505dd 0x764322814b1ad9)) (q (w 0x2f1c6cb832703be 0x1abc34f89430606 0x35f25e3c6870cae 0x7644db4d6d820a) (w 0x35f6107821503be 0x1caa6ccc49b0a45 0xa0c400472b842e 0x22404186489b37))) (q (q (w 0x367e2d185d49b3b 0x36426d0c4450a65 0x36141524d9188e6 0x361627a85330a62) (w 0x14c26d1c4370bad 0x231c1334da59242 0x28540338b6a9b4f 0x85c1814da98b12)) (q (w 0xdb420a83f49b57 0xec636e86cf0762 0x362a36ec2d50c45 0xb6436e4d8b8526) (w 0x36b604083f68dbb 0x234238cc7190b41 0x15ac1b44daf811e 0x24ce1d389329b63))))) (q (q (q (q (w 0x1eca060c0c10af5 0xaea6d9c7b10bd2 0x88c60242bb8d46 0x190c33781548d47) (w 0x634463826a82ab 0x19be05882768c87 0x75c13082770069 0xaea130c27b00e6)) (q (w 0x186215dc1b301ba 0x2c413c48c789b6 0x36de03e87589b6b 0x1dc26dcc39b008d) (w 0x25be4b787650832 0x2c026ddc07f0cfd 0xa2c13a4b0189b6 0x36f6047818c8517))) (q (q (w 0x35ca508c00b1421 0x2c0b345a98b52 0x2ddc2c04d73801a 0x36fe45b85c896ef) (w 0x370619d83391a51 0x2fa24a2c1e11289 0x156c5b24be990be 0x1ac2bf83c296cb)) (q (w 0x1dd426d87668787 0x321e64387ce9b87 0x37163d781411085 0x371e3cd8a110639) (w 0x139e27584e70d9d 0x2e2a275c15315f1 0xf4c38b4dc98cfa 0x2d4a38bc6150c32)))) (q (q (q (w 0xf2425f4dcb8452 0x1364555865512fe 0xc00281669b9b 0x1c0068d3882cf) (w 0x373e169879a9a73 0xbba6e8c93d0b91 0xadc44a4a319462 0x375601f812c9ba7)) (q (w 0x12f26ccc4151b31 0x4ba1d4c4bf0752 0x20da25ec47308f6 0x1b326ebc8350b1a) (w 0x37660058007001a 0x2c003800d0d95 0x216441488a69bb7 0x95c60248a78fd6))) (q (q (w 0x136c4204ddd8ba6 0x16345684ddf90d2 0x378e12b85d29bc3 0x80c6f2c24b1421) (w 0x37a60cf879e9bcf 0x1d926f5c1e11971 0x21926a9c7bf1aa6 0x2d1c40d4ded968e)) (q (w 0x67c0d287589bdf 0x73c19e8c469be3 0x343e68787ca9be7 0x1a7c45d82690316) (w 0x37de09f89c29beb 0x2df2659ccb30f9d 0x73c1544df9867a 0x2e343ad4dfb8396)))))) (q (q (q (q (q (w 0x23c3dd4b8d9be2 0x2ed440d4df1901e 0x37f60cf8a8e976b 0x1e9a092c12508ad) (w 0xcd46a74dff833a 0x2c00389089c03 0x67c3bb4e03801a 0x6a43cb41a38346)) (q (w 0x376a0d1c1a30ef2 0x12743c24ddb90b6 0x380e41f8e029c0b 0x381420d849d0ead) (w 0x1c22703c5250a4e 0x1db469c4e099422 0x1ddc0d687589a73 0x6a46ec41ad9a5a))) (q (q (w 0xcfc6a74d2d91d2 0x383603e87629c17 0x1e02707c49d0f29 0x106443e4e11893a) (w 0x145429285271c0a 0x20b404087669c27 0x385414282689c2b 0x20ea70ac8430ece)) (q (w 0x6a43d14e179bae 0x6a43d74e198f0a 0x6a43d54e1b8f22 0xd12696cd2d11d2) (w 0x2f5c57c4e1d8536 0x168c66a4bd797aa 0x388620c889c9c3f 0x388e41c841b0ee5)))) (q (q (q (w 0x354e4078d531059 0x38964368a7910d5 0x311a50cc8911431 0xcfc1d747018e02) (w 0x389e2ae8a18875f 0x17e42d8847114fd 0xeba2d8c6250c4e 0xebe19f85ab0bee)) (q (w 0x20422d5cc271021 0x171a714c79f0282 0x22dc5e94dd19ba2 0x157408448b7850a) (w 0x36fe2ae8dbe8213 0x1dbc3b8858d18e9 0x33fc5e54e2b8eea 0x1e92716c86b10ca))) (q (q (w 0x341a717ca8f150e 0xd241a6833f067a 0x38c62c687429a0f 0x99a719c1b90b11) (w 0x1eac6ec48dd91ba 0x387619a8e1c9bb3 0x330665f84ed1981 0x2ec2119ca570465)) (q (w 0x2543e84a57812a 0x386c3a48e188fa3 0x378c1a54bb19136 0x1840b64de3853a) (w 0x3441ca80489c33 0x34843b940498196 0xf161ec83c481a3 0xf9a676c20919d9))))) (q (q (q (q (w 0x74063425984b2 0xf9e0888652818f 0x3182329c1af1a8d 0x143c6164c6185aa) (w 0x201e2848806985b 0xeba286c50d1bf9 0xd945a443af839e 0x33ce0748cf29693)) (q (w 0x2a9a68ac2fb1a29 0x18cc4604aa78a16 0x31d631a8c749183 0x3662010c1cb0041) (w 0x18d40844d218c6e 0x2db60e78b6c8213 0x1a32668c46d19a1 0x150c2ce468d8362))) (q (q (w 0x351e0d98d7c8b3b 0x26da38cc5430e31 0x18cc58041b38366 0x2c062898bd4936f) (w 0x37425eac6331135 0xd8464c4d7d8c5e 0x2a9e31b8aa69933 0x231a690c50b1a41)) (q (w 0x143c64148c78c66 0x235e31888d69907 0x26da6c8cccb1b21 0x143c1d445098a12) (w 0xec628583b08753 0x3822285c24f1421 0x92c11a49b78f36 0x1d9c08488429b33)))) (q (q (q (w 0x37f62c6884c9ba3 0xa7a704c5910381 0x138c3cf46478c8e 0x3f44c14e1b9022) (w 0x38d603080b89307 0x1d0271bc1a10eb1 0x38e642888531366 0x1ecc03e819d1715)) (q (w 0x2e2e3e78775108e 0x1eca548ca910ef1 0x1eba71dc7cf0336 0x2fa271ec7cb0336) (w 0x2a3a71fc3350666 0x29d429a4a8f8336 0x2a440cd8e369c83 0x390e2558ab69c6f))) (q (q (w 0x38d40c94e458a62 0x1cc0cb4e35832e 0x245c0b5879c9c8f 0x1e7627d84f51242) (w 0x2a4a461c41d1185 0x337a3e9c5350fa6 0x13d42994a9384ae 0x331e66389ac9c93)) (q (w 0x186c30b84e31b65 0x1f0a61ec617187a 0x36ce5c687691bfe 0x325e29a8c97026d) (w 0x170a6ffce271c49 0x1c8c18f8915163e 0x1cc439b834b1296 0x163446c860b04f6))))))))) (q (q (q (q (q (q (q (q (w 0x38f43c848d98aba 0x3896438884e963f 0x38f62aa801b1711 0x2d1a725c19b0f4d) (w 0xdc2726cddb19f2 0x109c6e14e4f8dae 0x230e14288c29ca3 0x394e194813f0609)) (q (w 0x39563c9819b0f61 0x1ec440e8df710cd 0x33762718cdc9bef 0x1d6a72bc4a50e19) (w 0x38dc5488797034e 0x31c663882729523 0x281a71bc28f0699 0x288c3e04e5983ae))) (q (q (w 0x5246414e5b9a66 0x140e0d285029cbb 0x27762ae89dd1c55 0x2c92715c1b919bd) (w 0x2bfa72fc7e7104e 0x1b32730c3b9161e 0x2642cb4e6382ae 0x39961dc8b788b2f)) (q (w 0x2b7a6adc22f1ab5 0x254c1b44adf80d6 0x145c1268b6c92a7 0xf6c4e24b6d9c3e) (w 0x2b04202835d06ca 0xd8c21689529ccf 0x39a62d38b98885b 0x39ae28b824d1c3d)))) (q (q (q (w 0x2bba24bc61f092d 0xe3c0994aef85a6 0xffc1e0438b8716 0x1f2464187be9cdb) (w 0x39c629c8ce49cdf 0x76a6b5c43b1ad5 0x144c41641db8562 0x2de269acd350f82)) (q (w 0x144c4194e7392c6 0x144c41b4e758f8e 0x144c3c24e778f96 0x14443e74e798ef2) (w 0x144441f4e7b908e 0x143c41b4e7d8f8e 0x143c3b34e7f9086 0x30e42878bc89d03))) (q (q (w 0x30e60598ba09793 0x3a0e3e785131075 0x3a1642185110f95 0x1ee63fe85110f71) (w 0x89667182250015 0x3a1e01989210a5d 0x3a2642085110f91 0x16d40e782570b61)) (q (w 0x13d453f8459156a 0x144c41c45b18066 0x2a0c4cf85391d17 0x16342e1871d137a) (w 0x144c41a499f8c56 0x3a2c3e645138f92 0x1d2c22681e29d17 0x170c1cf871d0996))))) (q (q (q (q (w 0x18ac2ae85e9133e 0x267e74585130b1a 0x1f32746c1d71929 0x2282747c8450a22) (w 0x33dc29c89bf16e2 0x220a450c85f10ae 0x215c4318cf70b1a 0x254a441c55d0c56)) (q (w 0x1a924a9c4a1094a 0x1a02352c0331442 0x1d523a8c7510a92 0x254a3aacae50a92) (w 0xf943aa4a21886e 0x2dc67338373138a 0x3a462a4854b0ba1 0x10dc7488a211d0d))) (q (q (w 0x23e45e54a218066 0xc7418c82ab063e 0x143c40848f98c56 0x143c41d4e87901e) (w 0x116c4ff4e93908e 0x1fec28787fc9d2b 0x1ff674087648ff7 0x1e92740c24b0465)) (q (w 0xa9274bc7a30a1e 0x14c474cc9d707c2 0x11343a884ca9d37 0x1824397874b03c6) (w 0x18ac4a08e830bd2 0x39d44eb84a50926 0x14bc2538e7905ee 0x78e74585130066)))) (q (q (q (w 0x16c257bcaf714fd 0x16c60198ab5159a 0x39e607e82f11a2d 0x120473b8b35137d) (w 0xcc29781e30926 0x39da0f1c5131d16 0x2bdc4cf84591472 0x39d401981e3081e)) (q (w 0xa942408b6883c7 0x26fe019899f93ae 0x11642d8ca390b61 0x3a0c4df852f15ee) (w 0x78e73a803303c6 0x26fe4eb8481129d 0xcc73a81e30a62 0x220e441885a83c7))) (q (q (w 0xcc3528e910765 0x216c45088628d4b 0x228601984930766 0x132e265847f0809) (w 0x1a960f186a51142 0x1a9449d83b30995 0x22ba265c1e30066 0x78c2658a6d08fe)) (q (w 0x220a23fc0330a5e 0x124c4eb85471622 0x10dc21585310066 0xcc0f1847f081e) (w 0x132e49d8e9a83c7 0x78e019847f03c6 0x27121dac3b513ad 0x11fe29584a5163a)))))) (q (q (q (q (q (w 0x1eea352c3b519d1 0xca288c8110a22 0x10ac2988e7d13ae 0x2c762998032915f) (w 0x10ac59ac9d7122d 0xcc4578b1c96d3 0x28120f1c1e31a6a 0xcc0f184f31cea)) (q (w 0x33a67488ca6915f 0x2c4424188a10809 0x13cc27a8ce912c6 0x14d40f188af0066) (w 0x289c14f48a18066 0x218c42f88571c9a 0x74c0e681d110b6 0xbdc4c681b6915f))) (q (q (w 0xda41ca852d05e2 0x289e01984f109e6 0x1c8c37d8afd0b91 0x181c39887371296) (w 0x12446a481b705ee 0x2c3c2c184c3077e 0x2b442c5858d0a26 0xe244b185e90aba)) (q (w 0x3a0c51c83691cee 0x13543158e751d16 0x103c27884f309ea 0x78c01988a10a5a) (w 0x215c2ae8de0877f 0x130e42d886319ee 0x10dc4b18b110896 0x13cc27a84d5077e)))) (q (q (q (w 0x228420781e30066 0xb845d78404877f 0x1d2c54185e1073e 0x185439f8879137a) (w 0xb862c685390c56 0x2dc2289c29d1421 0x34d40f18033086e 0x345a398c3bf1cfa)) (q (w 0xdcc49047379126 0xcc21b87311cce 0xefc73e8d3503c6 0xa7c1708bbe8e63) (w 0x78c26a862b0bd2 0xb862ae83bf1a6a 0x39ec49084fd10fd 0x34d40f1803305c2))) (q (q (w 0xb861df8e891cfa 0x1e7473d85e91bc1 0x1574170840f0856 0xcc74487311d0a) (w 0x39f469a81e309aa 0x1622170c3bf1d1e 0x275c47647319a06 0x39f469a8033166e)) (q (w 0x14d23cec3bf12c6 0xcc4908b0f088e 0x218e1df8e7d03c6 0x218c43cc4a50a69) (w 0xb843ce89630066 0x78411687b890c7 0x1abc68b82ed0a22 0x6dc17b86070e72))))) (q (q (q (q (w 0x12442c180fd1a92 0x2b441de83fd0b16 0x11bc73d8b0f0bd2 0x103c296816b122e) (w 0x1e74742855d10c6 0x18ac747896305c2 0x34d40f184d50066 0x28a20f1c3bf1cfa)) (q (w 0x20446142e18c56 0xff62c68e5e877f 0x2c62288c15f172d 0x1ee60f1879d822e) (w 0x218e250893b0de9 0x18ac3aa88af0e69 0xcc27984f509aa 0x2b1c137873c8e6b))) (q (q (w 0x1cd45878b790b12 0x64c0af815d098e 0xbdc4b18487032e 0x129c0db81e309ea) (w 0x143c42047358066 0x39fc46c873d906a 0xf944b189c50b02 0xbdc49089d71d26)) (q (w 0x6dc39a877d088e 0x18ac24984a7163a 0x26ec18e47358066 0x224e4be87e490ff) (w 0x336239ac735125d 0x30040c948a18222 0x23662418e669187 0x14d456e8483131d)))) (q (q (q (w 0x22ba4c7c7350066 0x13540db82f71d22 0x263c29a8533094e 0x2e72457c0330c56) (w 0x12145d0897302ae 0x2cc5a58ba706f2 0x1c34019498f83c6 0x227c305470d915e)) (q (w 0x6dc40182f703c2 0x14cc24984a7131e 0x216c29c855d0a6a 0x1c3442b885f1442) (w 0x1cd4019862b115e 0x1c3608b84908c17 0x1cd244fc1e306f2 0x1cca457c0330d4a))) (q (q (w 0x78c051840b090a 0x2d2c2428196931f 0xbf44c78b2b0166 0x22bc0e981cd1d22) (w 0x78c019892f094e 0x38aa242c7350c16 0xddc386460b838a 0xd7c0f1845d1466)) (q (w 0x21121bbc033094a 0x182a287c8390a1e 0x5741a7460b837a 0x144628881e2869f) (w 0x121624288790065 0x78a386c1fb0699 0x814063473592ba 0x44447888f70262))))))) (q (q (q (q (q (q (w 0x1214019852d03c6 0x22be014849090f3 0x78c08b892f832e 0x65403188f8931f) (w 0x27cc4c78a3302b6 0x3a5c2378a0d1d0e 0x24841b48e931792 0x14b426a877d03c6)) (q (w 0x14e424283df0066 0x12424ddc73d0a1e 0xcc29681e31186 0x30bc39a48c3890a) (w 0x28fa4dec1e3014e 0x26f408887fb0ae6 0x230c07e811506ee 0x110c1c48e7f0ffa))) (q (q (w 0x1cf40f189bb0882 0x27021bbc4850066 0x2cb42988e7f0926 0x1214207803305ee) (w 0xca4ddce930efa 0x45c51949c19236 0x26ea510c1e3022a 0xcc4e08a3f1d36)) (q (w 0xddc3be873d090a 0x124c44189d686ef 0xcc21b842b081e 0x14c4019473d890a) (w 0x55c0ad86ca9107 0x65405486ca9377 0x283440d89bb13e6 0x11bc4368cff113e)))) (q (q (q (w 0x220c48b87af09aa 0x21940b589d70a72 0x10dc215885b10d6 0x28a601981e3090a) (w 0xc7c4f98c3f0d91 0x252c4938a6b103a 0x21bc2c685c30e3e 0x78c31587b1108a)) (q (w 0x65238fc485081e 0x29ae0f180b3173a 0x1c0e242840f0e05 0x232c576815b0371) (w 0x78c0598a6b032a 0x1dd461d8de0958f 0x14e43818485081e 0x221238fc55d0e3e))) (q (q (w 0x21a417b82850bd2 0x157438f88670ede 0x21e40db8a290872 0x227c5638b6308f6) (w 0x130c0b5862b08de 0x103c39e888309aa 0x12140198377086e 0x2cc4458a6a8987)) (q (w 0x1c0c376471f83c6 0x217c68c85390e3e 0x15342a588570eda 0x18ac51484c3166a) (w 0xddc21884390856 0x2bb21bbc4850066 0x28b459644c38456 0x1c7e24280330882))))) (q (q (q (q (w 0x2baa442c48115ed 0x28ac47c86cb173e 0x206c08b815f0a22 0x1ebc1c48a0d1186) (w 0x12bc24284d5145a 0x2194435853912fa 0xddc01981e30e3e 0x221644288829117)) (q (w 0x121438f8cff1116 0x1c7c436488b86ee 0xc7238fc3771116 0x205c0af8a2b15d2) (w 0x1bb404081e107e2 0xb0c22282970eda 0x215c42d8ccb10be 0xd840e883651066))) (q (q (w 0x18ac4be871f03a6 0x12bc24281e30066 0x1cd440443f186ee 0x219c364857302ba) (w 0xddc0f1897d0ee6 0xd2c4e38a168ae7 0x1cdc6f646ed869a 0x1bb413d86471032)) (q (w 0x16ec242840f0c56 0x1944f346478bd2 0x78c0af8a2b09a6 0x191a38fc377095e) (w 0xddc26a8485144e 0x12340db85730e3e 0x230c07e81170222 0x13c45168c670712)))) (q (q (q (w 0x78c01983f1090a 0xddc242888506ee 0x202c4de890a8ae7 0x1dd44618703022e) (w 0x13c45168c670712 0x78c4be84850066 0x21a44378539110a 0xfc41bb84850ae6)) (q (w 0x295c3dc88928ae7 0xd841b2844903c6 0x12141f885bb0ae6 0x3a642d843f186ee) (w 0x13d449d8af708b2 0xddc242803307e2 0x1214225803287e3 0x15cc39e88828ae7))) (q (q (w 0x10ac59a837707e2 0x15ce242803307e2 0x65c0af81171739 0x1c0c40180b3032a) (w 0x216c3b68be90a72 0x74c0e681d110ae 0xfc421b84390ae6 0xddc24281e30066)) (q (w 0x345c4c188d286ef 0x1bec3a386af0cae 0x78c74b83290a1e 0x3a1c17b8e9309aa) (w 0x2c3c08b8c3687e3 0x25f44b188c30b06 0xe2432c837703c6 0x13c42428a2d1472)))))) (q (q (q (q (q (w 0xbf448945738066 0x15cc2d8c1d3039a 0x14620dbc1b707e2 0x14dc0c985850272) (w 0x1d2c68b85e101fa 0x1ce439786af0cae 0x220c24984a10c12 0xbdc2878bc9056e)) (q (w 0x12140f180330c56 0x1df451f81b706ee 0x16c44df43f19d0e 0xfc41bb80331106) (w 0x56c51e41b7836e 0x143e50a819487e3 0x263c51985198e8a 0x157473f8a3908de))) (q (q (w 0x258c56c858b05c2 0x135429683df13e6 0xddc0f184850066 0x391a170c2f70efa) (w 0x1a7c14282671442 0x1ff43fd820d0462 0x25c42c387391cfe 0x182451c8c6707c2)) (q (w 0x124c25089d71166 0x78c24280330c56 0x220c5e4877d06ee 0x28fc17b8bc905c2) (w 0x6e2170c1b71d26 0xddc1ad831d0462 0x64c0ca8025022a 0xb840f1815f0a22)))) (q (q (q (w 0x2bc0cc41b7836e 0x45430542e1822e 0x227c1ff83bd032e 0x14c40b5846f161e) (w 0xcc21b837703c6 0x121421589d7090a 0x45c49845118066 0x160452c83bd022a)) (q (w 0x7441b3854b19be 0xddc0f189630a22 0x6dc21884370856 0x277a0dbc4850066) (w 0x11ec43c4511822e 0xcc2428a39165a 0x291c1e08b0e8ae7 0x64c03089631382))) (q (q (w 0xcc2538377032e 0x1df42b981e30222 0x27040db4573836e 0x266401481c68b0b) (w 0x18426288790922 0x4445fb81970326 0x161401984a703c6 0xb5c07c44c5836e)) (q (w 0x15ca16bc12f026a 0x30044e044c5898a 0x23c40c984010922 0x6dc24284a70222) (w 0x6de262803303c6 0x1602200c5a315b1 0x3a6c24244c587c2 0x28822b9c1b70066))))) (q (q (q (q (w 0x258c1c488c30a32 0x78c01985731242 0x1df41bb81b7090a 0x13d449d85728b0b) (w 0x15ce2c28033036e 0x65408a830f02d9 0x160c1ff83bd14b2 0x7442a586230b02)) (q (w 0x14b448b85470a9a 0x6dc019848503c6 0x12120f1c3770ae6 0x6dc0f1893b16d2) (w 0x14c20f1c0330ae6 0x13d449d816b16ea 0xddc0db857303c6 0x2244019c033090a))) (q (q (w 0x18d4317886c836f 0x20ec641884683c7 0xbdc3c7437790d2 0x15ce66185d4890b) (w 0x24522c2c07f0ee9 0x2e6a2d8c64f15fa 0x36b43ba4609822e 0x18ae019883b197e)) (q (w 0xcc0f0869b04d5 0x1a6e1ef87b68c8f 0x174a1efc3df1679 0x7741764703958a) (w 0x3a415f471f85ea 0x1cde12682328e6b 0x213a39ccc5f0f95 0x1064421473d9bfa)))) (q (q (q (w 0xbec71b4747905a 0x1df622185348e97 0xcc41e8c231135 0x1ee62d183928f6f) (w 0x1fee3df84190f95 0x21923fec635106d 0x18d442148038c6a 0x21e631b882e9017)) (q (w 0x1f2a441c6371a51 0x67400748858c6a 0x224631b884c9117 0x224e0198035042e) (w 0xc1244fc6371079 0x2a243e748c39a66 0x23e641d87b310d2 0x2192498c08f0c8d))) (q (q (w 0x375c2bc49838832 0x260a4c7c83b106a 0xcc1fd83f9074e 0x1cf639e88529307) (w 0x1f2a4dec22b0371 0x24e46de49319262 0x125445349398066 0x28360198a7a9383)) (q (w 0x144a50acc810f91 0x228c3af45138546 0xcc0c448a399ba 0x636019818c8313) (w 0x1492294c0330a51 0xcc0c545258066 0x63e019818e8317 0x149a25fc033097d)))))))) (q (q (q (q (q (q (q (w 0xcc29145278066 0x130601984c08a47 0xfe21fbc03307ed 0xcc1fa43f98066) (w 0xfee01983fa87eb 0x226a33fc0330cfd 0xcc53c489b8066 0x2236019888c9443)) (q (w 0x225a513c0331571 0xcc34348978066 0x1d3e019874e8d0f 0x1d4a514c0331555) (w 0xcc31647538066 0x250e01989428c5b 0x2c1a515c03315f1 0xcc01a4a338066))) (q (q (w 0x2276019889c806b 0x2cc22b2c0330ac9 0xcc4554a3f8066 0x29660198b5e9157) (w 0x22b232ac0330ca9 0xcc5b348ad8066 0x23fe01988fe94d7 0x2aea3a1c0330e85)) (q (w 0xcc3a04a798066 0x225601988948e83 0x34fa2a7c0330a9d 0xcc6a84a7b8066) (w 0x2aae0198d2e9513 0x34f255cc0331a45 0xcc6b14abb8066 0x15d60198574958b)))) (q (q (q (w 0x235a395c0330e55 0xcc5e348d78066 0x2b460198d8e958f 0x2eda575c03317a9) (w 0xcc4a24af78066 0x9860198260928b 0x10d257cc0331b99 0xcc6dd44358066)) (q (w 0x2c660198e06960f 0x37d258ec0331c25 0xcc3314b2b8066 0x2cc60198dd28cc7) (w 0x37fa46ec03311b9 0xcc7134b378066 0x2d7e0198e309697 0x22da5b1c0331aa5))) (q (q (w 0xcc71c48b78066 0x190e019864296cf 0x2a3a5b4c0331c5d 0xcc5ee4a8f8066) (w 0x28660198a1896e3 0x2ab25bac03317ad 0xcc5d84aad8066 0x2ebe0198e20974f)) (q (w 0x13aa5d8c0331b7d 0xcc28144eb8066 0x140e6e487528067 0x28c25dbc6f30ea5) (w 0x5242a74a3183c2 0x10f42e58ad8977f 0x9cc6c182748b97 0x6245438d36978f))))) (q (q (q (q (w 0x2f266b98dc6950f 0x1cc25eac07f0319 0xdac1fc4731845a 0x45c08a86c897af) (w 0xe9c10b88fe97bb 0x308e6c8853491ff 0x149a617c4610471 0x62a61bc41109b2)) (q (w 0x369c0c64c3f827e 0x2543644c5f80fa 0x4443c9409b8136 0x43c08586c89903) (w 0x1ec40d48c80997f 0xbec17c8be89903 0x33760cf87b09987 0x32066408ce98f9a))) (q (q (w 0x33a6640819319d1 0x33de097887501a9 0x1672691cdd517d1 0x348449382691b36) (w 0xe841d38d4708ca 0x142447d869f0e7e 0x28342b28435112a 0xca43a98687036e)) (q (w 0x8ec705886f191a 0x14543f7882b10ba 0x1d22284c4dd1012 0x2d74098886b0926) (w 0x211426e85091986 0x55c0718159103a 0x3364051809b1072 0x1cc3d881ab0ee6)))) (q (q (q (w 0x4e466e87cd032e 0x1ec2284cc8119d2 0x142628487930352 0x63c3a4c8bb0d0d) (w 0x33761518d909903 0x47c24f871f1001 0x157459b86070b86 0x18342dd87ef1056)) (q (w 0x1c7434386af05ee 0x1e4c20781b70e5e 0x1b1c20985c6893f 0xcb41a581c104f6) (w 0x17c4592861b063e 0x1cfc2b485670be6 0x6dc50c88970e3a 0x1fbc415885d05ee))) (q (q (w 0x14d4299849309aa 0x1ec42848851093e 0x14d2196c8390f26 0x1424428885f1cae) (w 0x319c27d8b22893f 0x1424428885f093e 0x1e4c3d881a70ee6 0x2d2a196c32d10de)) (q (w 0x35d4249879305ee 0x14244288635065a 0x1e4c3d881a70ee6 0x2fa412a87d2865b) (w 0x2af4491853519ba 0x21ac15384451b42 0x1ec40d38773065a 0xcb628488510f26)))))) (q (q (q (q (q (w 0x10d434f8d4704d1 0x21740688687112a 0x32fc096449f9056 0x1b9c20480470152) (w 0x38fc40e8149093e 0x1f341a4831f05b6 0x330c5f48809033a 0xa7415182970ee6)) (q (w 0x18bc2ea827b054e 0xf943d8884510de 0x29d451684471242 0x326442f85350a66) (w 0x1b1e196850910a2 0x1c7e098810f192d 0xbb23e9c0a715ad 0x1a1c21a86af04ba))) (q (q (w 0x32fc3e98809093e 0x31c09747d381fa 0x52412687d3032e 0x18bc40e834b0652) (w 0xbc46618b2f053a 0x6743e68d150e3e 0x11ec3d8884510de 0x12ac29884f109f6)) (q (w 0x111451c84370ee6 0x1424428885f0d8e 0x266409746c7865a 0x1f4e253871f8a62) (w 0x64c0e481cf018e 0x14244288197065a 0x15a42b38d0a95af 0x21bc50c889708ca)))) (q (q (q (w 0x24841e38845141a 0x124c53a8a2d09aa 0x2b5c29a88eb0a66 0x217442f81930272) (w 0x142442887ef1056 0xcb431a82f10476 0xcb408886c710d6 0x56c49f48eb949e)) (q (w 0x293e088832c927f 0x14d468a80c71319 0x74062498d8a62 0x2b5e5f482db025a) (w 0x72c10089910259 0x263425684ab15ae 0xd2452781970326 0x21444758cc3069a))) (q (q (w 0x3452475c32d0a12 0x2144196898d894e 0x129c09849918a12 0x26445f482db149f) (w 0x21441a6834904a2 0x1ec24c8c32d0a12 0x2b5e14d8773033a 0x11aa591c32d1986)) (q (w 0x1ec40ce877319ee 0x4ac591834b04aa 0x1424428885f0252 0x264466188eb0f9a) (w 0x357c0364129865a 0x31c01b86c90de6 0x5a409780f30ea6 0x28b423d846f108a))))) (q (q (q (q (w 0x6743b9844318ce 0x93440e82c10f62 0x1f3442f833504aa 0x2b5c1a5406d89aa) (w 0x4a4298853500da 0xbec17c8cc30c6a 0xcb428488511322 0x23ac3e686c710d6)) (q (w 0x23ac56b87cc80db 0x3202063c32d1986 0x6743b980cb00e6 0x95440e87b1027e) (w 0x18d4063834b066a 0x21ac1968cc3024e 0x3f447587cd0d8e 0x196c53a40c780da))) (q (q (w 0x1cc04788391aea 0x19f432b818f1bee 0x1d4c343886f027e 0x2fa471f833d103a) (w 0x2f9c31a82a11012 0x217c3d8819d0ee6 0x1f34363886b065a 0x94403680fd11d6)) (q (w 0x2144063834d0692 0x24666406d8a12 0x49e11688b8818f 0x1242094c2171285) (w 0xdec248412b97ae 0x63e1eb8e6c82d3 0x279a196c2450c99 0x1b1e0b0850981d6)))) (q (q (q (w 0x8ac60a88b90015 0x2646600849091d7 0x169e2c185a71781 0x2b5e128825501a9) (w 0x3382591c3d90781 0x32bc5ebc00b000e 0x33c02f8258995f 0x30245a9405f8812)) (q (w 0x33363798c8284b3 0x19ae0f082b70cd5 0x9261248243060d 0x369266ec4fd1281) (w 0x3e40974ce18efa 0x33a626a8c82825f 0x27a267bc8fd1b49 0x76a4f4c00900d6))) (q (q (w 0x62a685c0dd00ae 0x241c1834d2180fa 0x2da45438810920f 0x2da62d18c6a950f) (w 0xf5e2c083d715b1 0x18b207bc0f7026d 0x9c05b4d2f8e46 0xa2e113828a9a6b)) (q (w 0x29aa2f1c5e31451 0x10ec2ea4d378282 0x2ffc62b834c9a7b 0x134a62bc22d052e) (w 0x2d6c6784d3f8772 0x1946328862c99e3 0x4be1af8391025d 0x88c19a828917fd))))))) (q (q (q (q (q (q (w 0x3526392862c8723 0x163431881b71565 0x354607882c29567 0x1df26a9c4270a4d) (w 0x11ac49084ad895a 0x303e60782589abf 0x171a6b1c4dd097d 0x2fae2138d5317d6)) (q (w 0x12ea6c1c2fb068d 0x363e1118c4705a6 0xce619c8a8d0c45 0x3012546c22d0a2d) (w 0x1d4a6abc5d31aae 0xe9c3284d9b8dc2 0x634083813a8ca3 0x1fb418a4da18316))) (q (q (w 0xe7c1fb4da5862e 0x1a8e3518d569b4f 0x14d236ec6dd0691 0x362c1a64d578d22) (w 0x36ee4eb852a9b5b 0x37926dec20d0b0d 0x36fe1a5834903fe 0x19526e3c7490315)) (q (w 0x25ca6e4c63309da 0x5246b14dcd822a 0x33dc66e89d69ac7 0x37566c885329ba7) (w 0x1d0a6dec39f1b79 0x11045164dd78bd2 0x25c62d189709bc3 0x12ea431c4a510c5)))) (q (q (q (w 0x35242be4de598c2 0x352634f86868afb 0x37b65e4833316f9 0x37d642181531035) (w 0xe8e49f82310745 0x37f612b861f0b6d 0xd26ffcacb0d0d 0x1c1c10b85551af6)) (q (w 0x26bc2ae874f0afa 0x35ee29c89ad109e 0x381e6468989135d 0x73c5a94e138afa) (w 0x178406f81da9c43 0x23542f4805314b2 0x188c505892b10a6 0x17dc514862d15ee))) (q (q (w 0x208c11d81cf1c0e 0x204c10b8e131092 0x944129824b1c42 0x76e428884d04f6) (w 0x1ffc0ed853910a1 0x1ffa0edc289109a 0x188c139858b190a 0x179c2f4885311c2)) (q (w 0x14e450587110bc2 0xbc45dc82b703ae 0x28a434386af068e 0x92e42681db1c0e) (w 0x85c3958d0b060d 0x15540eb82730ffe 0x18b42ae89051152 0x35ec29c884f1452))))) (q (q (q (q (w 0x8ec0e48e07135a 0x76c42688491046 0x92c1268257063e 0x157412b89da8477) (w 0x73c6f58b530ab6 0x381c3ff862d1152 0x21340ed823b1026 0x8ee0ed81c917f2)) (q (w 0x26b429c873d0af1 0x93c6848a290e22 0x381c11d820d049a 0x76c42681c9039e) (w 0xadc4a141db90a2 0x92e17b87568477 0x17de4918c491bf5 0x310412c81ff0a15))) (q (q (w 0xcdc1a583490bee 0x219c10b8af68bef 0x258c5b648e1903a 0x35402d807093b7) (w 0xee46d4405b81a6 0x3564b1874480e3 0x279a606c1cf1819 0x310600481611132)) (q (w 0x342e14e82a317d1 0xd240ff82d917d1 0x80c4714d7b8696 0x9e401a42039b3e) (w 0x36a61dc887691c7 0xd22703ca251b7d 0x1f446e4e1384b2 0x319c5d5834a91bb)))) (q (q (q (w 0x1ee45b44bab89f6 0xcdc7094b699b3e 0xd241678dbe9c43 0x4c41cc89289c4f) (w 0x1940c74929825a 0x2ff61188bfc831f 0x11e459186bb16ed 0x168c3138c7f0b02)) (q (w 0x106444646bb97fa 0x2dde43a8d90911b 0x1d6a5fec28d0f35 0x1f3a6c8c7cb17a6) (w 0x1f243df87cb1666 0x1f3c39c85c49c57 0xf7465247398f96 0x3296238845c87bb))) (q (q (w 0x213a643cc870f85 0x1ffa4b7c96f19ae 0x8b42c149039206 0x38c6440874e9c5f) (w 0x234271bc4610169 0x277471648d18e92 0x18b43a78723139a 0x391e31b88129c73)) (q (w 0xa541a648939126 0x2cc52688f49c9b 0x102437b8c6a949b 0xf6c6584e5790ee) (w 0xc5c72b83c515e6 0x311c13b8ce305a6 0xf6e19b8391045a 0x189272bc6351bb5)))))) (q (q (q (q (q (w 0x18bc4ab4e5f8076 0x39d6317886e9cdb 0x237273bc6370ed1 0x1a4449048dd827e) (w 0x3a4448b8e490a66 0xccc7364691886e 0x39f621b8e909cf7 0xb0a43fc15f10fd)) (q (w 0x36c46124aef95de 0x13e627c8940984b 0x1b224a0c9d718f9 0x13d44a04db182c6) (w 0x39fe217840a9283 0x16d66588c0d0b69 0x286e05883791435 0x2e42658c1611b61))) (q (q (w 0x14c26d8c35f08b2 0x27c73f499f933e 0x152c285437586ea 0x39fe1508d828a17) (w 0x2fdc6568a570da1 0x2d261b18b489d07 0x2f7a731c15b1cc5 0x18cc5b84bdf8452)) (q (w 0x354e31c8d5296e3 0x2dda363c0090d8d 0xcdc73d4b779996 0x36c61b38db09cf7) (w 0x2712545ce911515 0x255463549c59d22 0x11fe21b847e98d7 0x1a0a1efc35d07bd)))) (q (q (q (w 0x1a44f446838362 0x4be1ca812e80d3 0x2d7a2d9c5b50b65 0x18cc55645b58c62) (w 0x2ab631a8bb093d3 0x23aa0b4c11102d1 0x241d148eb82b6 0xdd61af83748747)) (q (w 0x303a5afc62f1879 0x18d43084bb18676 0x277631b89dc8c23 0x363a59bc1e3166d) (w 0x18dc71c4c0f845a 0x10e40518408987b 0x2d2e31a8b4a9b1f 0x375a1efc36507bd))) (q (q (w 0x18e45d74dd78c5e 0x172e21b85ca975f 0xdd2475c0a711d5 0x14b474c437586c2) (w 0x169e11685a68a5b 0x1a5d8c1cf1761 0x259271cc2fb05f2 0x11644a04965938e)) (q (w 0x271e0a487a69283 0x2392742c24f1359 0x18d45ec4e8782be 0x18d43b84e8982fa) (w 0x11b423a8a7e9d17 0x392449d8ab7087a 0x13042ee8ce488db 0x2ade31788468bbb))))) (q (q (q (q (w 0x300a724c62f0ee9 0xd2a747cd3900fe 0x1752749c2890e52 0x3a5e14e834b04ae) (w 0x26da74cc62f103d 0x33a24dbc33712aa 0x103c34b853312fe 0x1c0247fc8ff11aa)) (q (w 0xcfc27d834b0bf2 0x18d43d74ce9924a 0x3a7631a881a9d37 0x2ef22c2c5850f9d) (w 0x226a438c76910e2 0x1e225dec89d1982 0x2b62660c1a31c96 0x343413a45b98b72))) (q (q (w 0x17546f385d09c97 0x16965e685a507ae 0x289a6f3c1010f0d 0x3a7e3c482f70202) (w 0x1f0a47cc8f9108d 0xbdc44b4e9f9d3e 0x288c4838a789d43 0x89e1138bf8920f)) (q (w 0x29e653c8e290315 0x1952714cc870ca9 0xd1a751c1a50836 0x2d1a443c627110e) (w 0x16942004e319c62 0x2c7447d87528b4b 0xfdc5f18cd6963b 0x38a671487c299af)))) (q (q (q (w 0x20da49cc1011271 0x2232752c7cb011e 0x12a4023488d85ee 0x2ff61498bfc9d4f) (w 0x17242e284191c2d 0x160428585888b8b 0x363c6678d748a17 0x155a667cc590872)) (q (w 0x1704203855786d6 0x191c45f81e100e6 0x10dc56f4d8f881e 0x1a2e34589c49d53) (w 0x382680cd0110dd 0x21d42d64045808a 0x106440d45ad88e6 0x43c00e81969d57))) (q (q (w 0x14a420a8d589d5b 0x8f43414eaf8a4a 0x1a0e182830300aa 0x3ac627a88630a61) (w 0x2812759c4d50e81 0x68c3e14eb598ce 0x1f246758ab29d6f 0x302a675c7cb0f9e)) (q (w 0x81c6328ceb119a 0xa547268c0303f6 0xbfc12d8333066a 0x33ae6a68337063e) (w 0x2712451c2b71145 0x1d0275ccdd70b16 0x3af61a58ebb863e 0x3ae401a8c9d1289)))))))))) (q (q (q (q (w 0x135475e827b052e 0x1f3449089810f9e 0x38c43e54eb98f8e 0x26043bc82f71d72) (w 0x1f343e3892112f6 0xc7c58186069d73 0x15740db87410e5e 0x326c1a54ebd8f9a)) (q (w 0x2d6c6014ebf96fa 0x2cbc75f83331936 0x1eec75c8ebd0f96 0x28b43e084d51146) (w 0x25ec4c087970f9e 0x3ae63e687c71242 0x217a445c88b0d99 0x18d418f88171662))) (q (q (w 0x216c0a08d4d136e 0x7443e387ab107e 0x3af627a81d3039a 0x3afe27e84fb1d69) (w 0x6746ec4ebd9d7a 0x37e46018d391d83 0x3af454889470e96 0x3b067608c029d7b)) (q (w 0x3b0e19e82f90689 0x3b0654882a91d82 0xbec53a80451241 0x13f427d81cb039a) (w 0x3b047618d38808b 0x33a2760ca910552 0x3b04761c1cf075e 0x3af675e8a91008a)))) (q (q (q (w 0x188a760c00313a5 0x94412981cf0bf2 0x320a5c1cb8309f6 0xe9c1fb4bb7976e) (w 0x2f862c68be09d8b 0x284a032c0651645 0x34cc3cf4ec79d1e 0x1eac4904d338282)) (q (w 0x382c4c48e8a9d93 0x288c69988109d97 0x73c19f8a349447 0xa84021805a9a67) (w 0x16e10b84348087 0x241468b8ad511a5 0x19e633c89010cee 0xd741af85f915cd))) (q (w 0x3b365a489d695cf 0x1dda71ece3d0aa5 0xf4c2bb4ecf85ee 0x7b42aa4ed18792) (w 0x5c406141ed83ea 0x109c33288fb1aa6 0x187 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(16,6973684503214254375056),(25,12987016787981636984849),(26,1425454),(29,1139536065151607001),(30,828755250840281223),(32,7969898747490334834833),(33,7822356348137073090705),(34,1139534415615303833),(36,53198934853679317580349574),(37,4239536166933935209913535662506119),(45,4722848401019082498074),(47,71636529590043331395698824),(50,995415378242396303),(52,111612981051531),(54,933921),(56,8670996659618042208395),(73,1582191371073917348503010435743750),(77,716152614832693362),(78,792729753027223687),(90,262473514573395310948597170186),(96,109415461452963107158966287),(97,8701433523733667265032464413892622),(98,7379494858986439647366),(99,96768768565387),(102,62871522033746114272919691),(104,927820695726317583),(106,15771852939),(112,7969948304130679447688),(122,10183021592041931055122),(123,7969952807728494829704),(132,1657386791789256721),(146,1751962932847730706),(147,1058448728514699406),(148,4722848400468722704410),(149,100953275877099769103507470),(151,7711644345302009430162),(157,123615100178952994481725446),(170,1825580289944514897476308764278790),(179,119857371897991),(180,65289742819552418518474886),(181,1026944424327389391),(195,8633913992245169840270),(196,1288047087694594070),(197,1288047087694594062),(198,1288047087694561294),(199,119860794843279),(209,86871619936289),(214,83572548182049),(217,247607957310045204831870730246),(219,3383424),(220,94018043199622),(221,98416089710726),(222,124804368777350),(224,14905419600110310195234),(225,92918531571846),(226,95117554827398),(227,99515601338502),(234,15637995687),(237,128657894252640),(241,16913399937),(242,792729753027199111),(243,139104060407989),(244,11275657350),(246,196819158507561),(251,130870057148278909912268808),(257,1139543212648169641),(261,206715971444761),(270,10994520702001000833034),(271,10994736874783114616842),(272,10994736881380184383498),(274,8412526041763025109131),(275,1058442681200779432),(281,837765199746654367),(282,1053937981860438154),(283,1053944578930204810),(284,34458075586179676921987090),(285,576523978181787674),(292,1414190210337841178),(293,83572547854352),(300,103366643884202),(304,3288653839),(325,1058442131310518414),(335,14020088509202183315548),(338,139104060408025),(349,282270278373146871828672757766),(351,102266997989522),(352,12483723443),(353,12081062034),(363,7969948287086235893896),(368,113810125045895),(369,14351864145614343323654),(406,123616354679158742884614178),(412,1139540460647653546),(423,1058466873409265803),(429,12685041810),(440,1468216364308684806),(442,113812943544455),(443,856730678146176996341057290266),(453,7416487435122425118868),(456,12550791341),(457,132506990485680),(462,1135020363647705166),(465,1058448727440834699),(466,6862832853051513225232),(468,57491443542417847953778846112267059206),(471,16980467885),(472,555396320233978627924627152200630601793546),(473,8412728727938801459403),(474,8670996659068152176843),(475,1085496717511073962),(479,37783101309046414865981457),(481,130305953980587),(482,128657693171867),(487,196825936887906),(491,8707921672962785812686),(493,5132043909859139112140333930299534),(494,13624508557),(495,16175046861),(497,6494028612805793497224),(499,87421308977176),(504,102815008694411),(506,1504246261309063238),(507,1504246261309063182),(508,1504246261309030414),(509,1504245711217672206),(510,579393721486876025016562384936),(512,76473450479738995181469900),(534,9335137994165448188104),(535,1026937277300465809),(537,9298244509316563935374),(538,576493741612023834),(547,1026942225639629000),(549,8412728729038447321295),(554,1522266157712302098),(555,1522279351851835410),(565,1026944424863801489),(566,76473450434699700440080590),(570,9335137998015148269772),(571,11745353863),(574,9003002016999626956948),(575,8892389114799862808783),(578,128653061865529),(581,132506990739625),(587,76473450448211049077776560),(591,4178532943773390652417660537921562),(593,125358889861273),(598,123708548259985),(600,173176235835406),(601,1085492868750647503),(603,9298217484421070184602),(605,9335133493863080427692),(606,995412625906122888),(607,1558296054712582170),(608,1558295504352788506),(609,842269347116310662),(610,1058470171273437386),(613,139103322210513),(627,123314123386407213708361757),(629,4722776342873476685846),(631,2515266406971510306941989988876316),(636,139104395944141),(640,138553499295962),(641,4722776328030002585614),(644,70730241049186287272222858),(645,1058470170803470504),(646,10551974491763392094230),(647,1058470167917576331),(648,13892837511),(649,1085492866602901675),(651,1139543212648317098),(652,129207784169611),(653,166029410254862),(656,1139513520330776700),(657,12987084341976316444752),(658,12987084341976316444704),(659,12987084341976316379168),(660,12987084341976047943712),(661,1085491220020134095),(662,1139536065151574225),(669,24025776169),(679,27808651491857247890653210),(683,196825936887846),(690,4722780864068108902429),(694,16108036264),(695,15638003880),(697,72846414644858892733243558),(698,63145347830456800377835441619514777626),(702,576519582752784426),(706,9297870661063897899023),(715,1058460275534078091),(718,277331515939597768003812868140),(719,61147003104703472063191119724500549698),(720,13429788193594314162220),(722,626470506330030860124707995828),(723,76170997623352613364146330),(724,1139539912234213546),(725,1008926175781429306),(726,8892375604000712237256),(728,114861530230040104836759632),(729,1080994218401956027),(730,563013732679901276),(731,1135037413930541228),(732,623994324019996184319509495980),(738,61149599567608198992587028488545640496),(741,72846451650959024357851345),(750,60154584807748857885839356254906302490),(753,576524531696025650),(759,1666400589322141749),(763,1139542662422421648),(764,16443408564),(765,16443482301),(767,7708226811946787223634977770381360),(768,102815746965650),(772,98416962232458),(773,9298240006262598221958),(776,931042135330205494972193898544),(782,8154442781860312883387),(789,827020116169976890161529176111),(790,3473536),(797,2941243),(798,170426852646934),(799,14499438098204019736582),(800,1360188245690073102),(801,14206428078128464511811598),(802,14315123789751604543522),(803,70371898638350),(804,14942159955973048975366),(805,15089733908562725388294),(806,15089887040847405711394),(807,13577366650333239574576),(808,4722852930459380867114),(809,1819518574713471015),(810,576514084792041504),(811,3547451),(812,138554573168849),(813,1058459725644046478),(816,134702792351920),(817,2066260533831104929806),(820,11142315338119445266446),(821,35063091961346401560289322),(822,3514649),(823,932341891634348167),(825,3514653),(826,1008875042450677819),(828,10589223795069578067990),(830,3514655),(831,576478346570022926),(832,9298244509318241714379),(833,52174349017582079009859655311515041832),(834,14499591248083033849922),(835,3539072),(836,990912328437547147),(837,1085497267669663952),(838,247605539200129040543652315146),(840,139104395993295),(842,196819158614063),(844,932356186829086879),(845,132505983885488),(846,1873523286328262670),(847,3547439),(849,76171219020335034714685615),(850,8670996659068152185039),(852,684627416971264024),(855,3547447),(856,72846488503903778604712080),(857,932332543839166510),(861,42041724009313180107912042036600234119),(863,3350845),(864,711649014735487006),(865,14647165200672710262850),(866,2028448957264014187361744988487686),(867,8634062628076712550547),(868,80273610948722),(869,1080944184179867760),(870,80273610948636),(871,15052993570294320398402),(872,1053922586415644778),(874,8892375592454631850127),(876,716154810164428846),(877,117581687070618017579352148),(878,139104060145845),(879,3481935),(880,3514703),(883,113810125037703),(886,138550948790424),(887,27808651491856696322809878),(889,3514715),(890,9335110972568891982024),(891,130307833077937),(893,1711436585595797564),(894,113812004135051),(895,1139513522478481561),(896,9335151511563211866289),(897,132506990280873),(898,86871619608606),(899,3449191),(900,139100771729578),(901,96218677174414),(902,11812544679),(903,4280162598438572613679),(904,3416427),(907,4237315833064222388369022851401518292576829506),(908,307042983687456028022492430370),(909,563003285842886688),(911,68010047157495888950247560),(912,8597119600882410184863),(913,3481969),(914,3481963),(915,9335079442422489530507),(916,103915594293390),(917,4722848401019082522671),(918,4612122917624390877215),(920,71032730812568866141888670),(921,113810125013137),(922,102266997989527),(923,851282595832750239),(924,7464550728467797512414501032820766),(925,114363102478407),(926,9298240005718076661856),(928,68727195009084),(929,576529479565672540),(930,129207784136843),(931,8855419053355559501905),(932,2351232),(933,11745435801),(934,11812544649),(935,3440768),(936,9298244509316631060680),(937,3506304),(938,9298244509316631068872),(943,11585118278274758623261),(944,132505044336841),(958,123709555286161),(973,1026919683100868776),(974,10671497351),(987,67707889363452889427296288),(988,1139543212648112304),(990,15839617226),(1000,111611101716619),(1001,8301845566324644954248),(1003,139104597278907),(1005,32644945066126123295170586),(1006,4243237584540784853039),(1008,34714767393885933500583382057903757640672481845282),(1010,125903880405126),(1012,31737402160198258094604322),(1014,1053937981860438171),(1016,8633918497494601515146),(1018,14020592919508079771708),(1019,113812742332555),(1021,8855364983771751915550),(1022,131955220815950),(1024,309520375071023889232731373602),(1025,131957099864170),(1026,7969844721339317035158),(1027,12765583798204147130397),(1029,131956026122330),(1073,1139539913442296025),(1080,6125842350033990642884361899597862),(1081,24025825315),(1082,125359158403281),(1083,113813011112078),(1084,123159127793742),(1085,70730425426523139606970415),(1086,1080987066072694873),(1087,986391134678147231),(1088,3449209),(1089,1008905284121591937),(1090,131951999590430),(1091,911200341589544677946864574544),(1092,101716638105752),(1093,5387097863744825597983),(1094,508960089508675609),(1095,206715971575896),(1096,128657893892202),(1097,8634085135078860529707),(1098,576493741612089370),(1099,70376529526840),(1100,1053958323832209555),(1101,576514084792107040),(1102,576514084523606048),(1103,123159933100122),(1104,96217938993297),(1105,563013181447299101),(1106,8855148803293056737310),(1107,594245071879327059109264850984),(1108,3481959),(1109,576523981403242534),(1110,7785554008),(1111,972892978300444807),(1112,1058466322848465038),(1113,1026940026280878283),(1114,936862532081139847),(1115,4722875446807444709393),(1116,96218677321870),(1117,3547423),(1118,1058448728514674830),(1119,166029477404714),(1120,14020088509751603503133),(1121,11585266897062529032242),(1122,1080983764853334109),(1123,14020088509750865256508),(1124,87421309051022),(1125,10671513742),(1126,8670739917045080899614),(1127,170435509944342),(1128,4722776342873476685838),(1129,1414193508939948058),(1130,11142315338119512449038),(1131,563012083009585200),(1132,8892384605702140330191),(1133,8892357580805170086086),(1134,146091433479693359695507202065),(1135,1288082821822488590),(1136,70729023212774654361329702),(1137,93469629595694),(1138,1026944424864342170),(1139,1139543212648317130),(1140,810742502202212376),(1141,8412557569709665673355),(1142,132506252411087),(1143,10671571097),(1144,10671562894),(1145,1612342548104814662),(1146,113811198828698),(1147,1013397337601638536),(1148,856730678146176996343339253852),(1149,3514721),(1150,132506252411081),(1151,4563807107496010164302189233913870),(1152,3449143),(1153,1008901984243531809),(1154,3416379),(1155,65888671044021605074460686),(1156,981864992377716826),(1157,1134987379708313724),(1158,1008886590141939808),(1159,837749804301860922),(1160,1135011022429913265),(1161,138550948855988),(1162,14020088508102268911676),(1163,1139536065151566031),(1164,1058466322848145543),(1165,15101296793),(1166,1058448728716075162),(1167,1139536065151492249),(1168,1139536065151606984),(1169,1482928),(1170,16980345005),(1171,114852675792881974466011165),(1172,68916926097749931902288020),(1173,3481903),(1174,67705712620638843091812430),(1175,972892978904481927),(1176,72541378924527372957245482),(1177,109411771653779054783848495),(1178,129207784259693),(1179,170428060786710),(1180,23878351184415257025306649),(1181,16980418780),(1182,309519165997612314212440637474),(1183,1058448728715944075),(1184,76473450448213248101212364),(1185,576493191252230170),(1186,70371965788174),(1187,16979976365),(1188,1139536064883155144),(1189,3416445),(1190,842274846687830140),(1191,1058469622188753101),(1192,14315123807345938333762),(1193,9335137994166656245968),(1194,16980418748),(1195,1135006073687965820),(1196,262466865186225991416331452422),(1197,8264952085322104832046),(1198,96217939001483),(1199,87421510426771),(1200,102815008759955),(1201,227),(1202,102816283992216),(1203,139100771729562),(1204,114363102478537),(1205,842260551895662682),(1206,1058448728581857446),(1207,1080987069696835665),(1208,9335137998013403193519),(1209,932341340804694166),(1210,132503769120943),(1211,2973999),(1212,2213875028713502097430),(1213,1134993975368638494),(1214,14698143891),(1215,3416411),(1216,138549069357086),(1217,827016490425324027076103684110),(1218,114363102470286),(1219,9335137992517120303182),(1220,16980517037),(1221,121508115685522),(1222,15100879001),(1223,896344759624742151614636867626),(1224,995414278193504406),(1225,76472970792326687863947406),(1226,196820165247014),(1227,87421510377614),(1228,121508115734677),(1229,927821796849270862),(1230,1053929181941620766),(1231,1139536065151598811),(1232,1053965465825337440),(1233,16443408563),(1234,8264857500385557954656),(1235,1855553423006302296),(1236,986391134678106271),(1237,842269899086766219),(1238,132506990280872),(1239,16107962497),(1240,132505715417264),(1241,138553499271261),(1242,129206173802669),(1243,1139513522142937256),(1244,1053941280395296874),(1245,8855279415932480438384),(1246,842269349062525062),(1247,1058471271858921689),(1248,4868055632764935815341953088061480),(1249,94905289007684416478355482),(1250,132506990543048),(1251,1008859099196514331),(1252,1032508187134746197703323435050),(1253,139100838338653),(1254,3449203),(1255,6899911030021515526280),(1256,102815747006618),(1257,8634058125027579117706),(1258,87421510336535),(1259,125359426838732),(1260,132502963200105),(1261,1139543212647989422),(1262,911200040096166680829572685872),(1263,113810125013127),(1264,76171219020309195453202601),(1265,114363101986951),(1266,8634058125023820988551),(1267,8634062630277010899082),(1268,563003285641101341),(1269,1630414672786972770),(1270,986402131404865678),(1271,2213875032012842385434),(1272,1135039609732268201),(1273,12550660243),(1274,1139544862318485724),(1275,123153691877472),(1276,1666400589322010674),(1277,1657395039200706640),(1278,8265127720761850642528),(1279,990912328639144083),(1280,1085497267669557417),(1281,8412710712440176369806),(1282,125359426765004),(1283,8633913992245169733770),(1284,8634062628074497925258),(1285,3416435),(1286,576511335945879578),(1287,113813010628743),(1288,1026919682631098536),(1289,927840490828922958),(1290,8634058098081557733406),(1291,1135011022429954220),(1292,70375724220472),(1293,986402131606364295),(1294,1062963873080819824),(1295,1135037413930401964),(1296,68727194976312),(1297,981886983951605787),(1298,102816753819802),(1299,70372502683670),(1300,3408000),(1301,576478346570055702),(1302,1026944424931451080),(1303,2066260542078180442126),(1304,225205822710530062),(1305,7708172398800220013494626989596701),(1306,12617941144),(1307,131957099675753),(1308,1085492869623087313),(1309,1507389),(1310,87421510361227),(1311,563012083009781840),(1312,2028404384168011861222355525255174),(1313,2170465435547780508135207559380998),(1314,123615100291544634567647238),(1315,15101264077),(1316,1666395090623021115),(1317,990912328639144095),(1318,113811198828691),(1319,1013411081497002132),(1320,1058448728581857422),(1321,1008908578830680115),(1322,94018915745931),(1323,120407194738827),(1324,576524531696156754),(1325,851283146058317978),(1326,9335079442422691348680),(1327,120410080764051),(1328,139100771664026),(1329,1053962723153666195),(1330,12617949363),(1331,15101296841),(1332,16443211957),(1333,1288046537804562457),(1334,1058466322915647686),(1335,8412661165696778182803),(1336,1139544861244612796),(1337,120410617782426),(1338,1026944424662892697),(1339,123709823754385),(1340,10552519497137359413262),(1341,1288061931101593625),(1342,563003285842837578),(1343,8634067138824709456076),(1344,986391685037965471),(1345,13356005721448725102666),(1346,109413823348873),(1347,10552519497137359413270),(1348,4612194984014454849553),(1349,9298244509318241820880),(1350,9335137998015013806255),(1351,10551803339584254976022),(1352,86871620321313),(1353,76171182140359338062487722),(1354,102816485294234),(1355,12765709902292852490266),(1356,900821639964467334),(1357,132506721296433),(1358,1139539913509396685),(1359,1139539913509298381),(1360,936862535235395729),(1361,13577312604388730871887),(1362,1139540463198052540),(1363,1585320400450560032),(1364,12349415569),(1365,53332220182560),(1366,7583957040),(1367,1058449279075868826),(1368,15772237994),(1369,563013732679901244),(1370,139104060408020),(1371,138553095888986),(1372,53332488618016),(1373,28455182449),(1374,16174776465),(1375,114363102478471),(1376,8634058125577939419334),(1377,1441849),(1378,563012083009732650),(1379,21270183481367067735304609252541480991),(1380,1085495067505197165),(1381,238047623168022),(1382,130307229155533),(1383,196820165476422),(1384,4722803382066648186909),(1385,12765561280205473407007),(1386,11811659833),(1387,936852637952909448),(1388,8707921672962785788108),(1389,1630361895557636173),(1390,15101239504),(1391,114363102224523),(1392,10671538315),(1393,10551893412126692425745),(1394,9298244509318241714380),(1395,9335133493865228083380),(1396,1053937981860438159),(1397,563003285909995552),(1398,96218677100678),(1399,139102986330258),(1400,119859250946183),(1401,139104060407995),(1402,120960976576539),(1403,576487143736950822),(1404,4722803382066446860314),(1405,1441853),(1406,499761),(1407,120960977551507),(1408,4722722293080878473238),(1409,1540153),(1410,466993),(1411,4722722284834474082321),(1412,940873120095320660024565923891),(1413,1139513521605910652),(1414,911194901644447085988177117259),(1415,9298240006267967611082),(1416,76171182131347190535807180),(1417,12617908281),(1418,61149254731977780111262996990020878416),(1419,792729753094414482),(1420,871572052945076654060780355616),(1421,1062978719844114637),(1422,72543149920053637432442912),(1423,1080950782188978209),(1424,129205167038618),(1425,995415378242396298),(1426,2535581007851665260734022372622370),(1427,120411087610010),(1428,1855545175863656528),(1429,8782877617357913024862267493269518),(1430,132506453811420),(1431,16174768301),(1432,576523978249035802),(1433,111225787599529900205940815),(1434,1139536065151492300),(1435,138554571948088),(1436,1139543212648267957),(1437,132506990485703),(1438,8892357585753039544520),(1439,4722848418613416312911),(1440,139104060408009),(1441,132506722107537),(1442,13873608931871713525801),(1443,1693423836421038136),(1444,1085496718383653069),(1445,7584022584),(1446,8670987648019868237962),(1447,123709823770769),(1448,1657395039200477232),(1449,103366643843242),(1450,1062978719307120844),(1451,9335137998014477091017),(1452,1085496717980950733),(1453,11812544665),(1454,16174743697),(1455,14020660522980513513532),(1456,196828218310694),(1457,5801308950768048777645503533146144),(1458,132502963167313),(1459,1135030266030194748),(1460,9335137998015148032176),(1461,8412701699742960402574),(1462,9335137998015013798062),(1463,132503702012077),(1464,12987070831177165439005),(1465,113810125045905),(1466,510087517065936367400255741974),(1467,132505983983792),(1468,8670987639222433071242),(1469,11342651537),(1470,12617949337),(1471,932341891634348177),(1472,8597119583838369095820),(1473,139103321858221),(1474,15637733510),(1475,103366643761299),(1476,30226244894692669781499910),(1477,86447494243330725455560751),(1478,86871083065377),(1479,114363102011527),(1480,9335079442422691332250),(1481,1666395641519816763),(1482,16443138194),(1483,103366643671194),(1484,132506990272685),(1485,98416425255046),(1486,8633913992244431536262),(1487,102816082509963),(1488,788210208669253766),(1489,12416508038),(1490,833262699832000646),(1491,72543149920053637432442968),(1492,1135039063399309484),(1493,5132043909859803348068067643343020),(1494,8265123242997524987979),(1495,508960090113040416),(1496,139100771786925),(1497,1058470171944542378),(1498,8855274904080005603375),(1499,4722848418613416288282),(1500,1396179110363332646),(1501,29922832695026112912244742),(1502,76169927342868727937564704),(1503,27808651491857247890653213),(1504,76171182131347188388020378),(1505,1080926589241925649),(1506,120410080493661),(1507,128104917229738),(1508,68916815340722098231640222),(1509,1666395641519890482),(1510,129207784546474),(1511,711647911263723535),(1512,927828394320977935),(1513,111225898279992691517685777),(1514,10551893412126692392977),(1515,8412526041763293757582),(1516,1080966175754420251),(1517,1008859097048801307),(1518,87421308977266),(1519,1085496717980688557),(1520,13577366650333239771216),(1521,12322934001327489499150),(1522,163425616307353245215308726278),(1523,97318524043280),(1524,98967590600818),(1525,61151627840740797424909200175296413713),(1526,1026919682966675591),(1527,8412526042313250930856),(1528,837768498281513018),(1529,96217938968711),(1530,96217938993287),(1531,120407194804371),(1532,96768768688296),(1533,842269899086995624),(1534,8892357563211104788655),(1535,846779546095444138),(1536,14832787611),(1537,810742502202261534),(1538,9298244509318241452204),(1539,986407078938722451),(1540,102816753819818),(1541,101716571013289),(1542,139100771688618),(1543,76473413374560222181712043),(1544,139104395583661),(1545,1139539913509036205),(1546,842269349196808334),(1547,1058465773025312906),(1548,138553095626845),(1549,8264857502583775559738),(1550,132506923172013),(1551,54408008319311827923263546),(1552,83569393999900),(1553,1085491220087177392),(1554,72846193360505497414140073),(1555,1008908577354244154),(1556,1139543212648366256),(1557,833262699832230047),(1558,12322906976431257542726),(1559,34458075608697675058839570),(1560,1135009372759785644),(1561,837701418742915089),(1562,788217355763310608),(1563,106390194929469433955590176),(1564,7637740263871517638790),(1565,138548129734672),(1566,76171182126798502743130160),(1567,10551803340134145040398),(1568,8634062628076712738963),(1569,1135030815786991828),(1570,842257802512687243),(1571,9335151511563211866284),(1572,1139542659670909103),(1573,12550865077),(1574,6789199049178161004692),(1575,68915671597550781978534031),(1576,71032730812578761746538634),(1577,103366643851434),(1578,1058470170803527855),(1579,1085496718114906287),(1580,138553566380233),(1581,103365838463119),(1582,1139513521807245455),(1583,14508844018487257410486289),(1584,1139542662825058485),(1585,15101296729),(1586,623994626140594960057253593254),(1587,1026944424327389329),(1588,96768768532615),(1589,1139540462124204220),(1590,932325396946477086),(1591,12987016787981905813536),(1592,8633913992795529773222),(1593,1053944579802652841),(1594,202317723697200),(1595,139100771778736),(1596,4722848418062922276878),(1597,1896078671618916402),(1598,8892357587952868196564),(1599,1139544862318485692),(1600,576477796478664718),(1601,12765628834750780792858),(1602,13355929156955920621615),(1603,9298167939323516395550),(1604,139100838273117),(1605,1058466322915647630),(1606,16913268865),(1607,711652310518538270),(1608,1080981022584717456),(1609,139100570378413),(1610,96768768655499),(1611,557138306461838821665126088838),(1612,132506252288153),(1613,1085466478122352670),(1614,8892344068353730928655),(1615,8634058125027780444298),(1616,842269899086880907),(1617,6936818041062713122950),(1618,134704805863570),(1619,1026944424931451097),(1620,564568667813847565138505597096),(1621,13356040359),(1622,87421443252359),(1623,72846451628415734097707150),(1624,986391133134307442),(1625,1135030262003892257),(1626,91819892392071),(1627,87421509361679),(1628,1612351895698735142),(1629,8670996655768945770638),(1630,103365905588376),(1631,716156463526002802),(1632,1008893188150403103),(1633,101716369547378),(1634,130305752514731),(1635,9298244509314483323048),(1636,96768767614991),(1637,16175112368),(1638,15827788350986566361114),(1639,76170739364449026380652689),(1640,8855450582408893153424),(1641,114852565058373786857340957),(1642,8707921672960638042284),(1643,827011653689239581708784320526),(1644,96217938968721),(1645,936862533691826311),(1646,139104395993293),(1647,9298240006267967209642),(1648,1139536065151565969),(1649,1026919682966675598),(1650,13355924648408021327914),(1651,117111814414470),(1652,9335133493865563455661),(1653,842269348190101534),(1654,128103306305670),(1655,8597119600882410184846),(1656,8412566580757278351513),(1657,103366643605651),(1658,1139543212648267963),(1659,1139543212178546904),(1660,1135006073687965813),(1661,124806650757288),(1662,927820695726858321),(1663,138554572185712),(1664,138553095766109),(1665,8043694750228364476574),(1666,1058449279075877039),(1667,1139511871398879262),(1668,139104060145844),(1669,132503232192626),(1670,9298240006267967250602),(1671,8855148803289835233310),(1672,8080516174183870578843),(1673,1008910232930467870),(1674,123709555024025),(1675,1396179110363332630),(1676,139104597409979),(1677,8892141388229699272872),(1678,96768768655403),(1679,96768767647783),(1680,10551749296938616569873),(1681,455616342465271694048118317170),(1682,1008889887065866272),(1683,8265123210014256840797),(1684,1008905284121591904),(1685,5387097863744826122273),(1686,6641602578040524382241),(1687,3022976),(1688,70729023428980979902242951),(1689,16979959960),(1690,7600810746377189580938),(1691,1288079523287638041),(1692,810742502202146832),(1693,1085495067438088337),(1694,1085497266461343889),(1695,1058466323049865370),(1696,8264974609920868843616),(1697,10671571079),(1698,777516413555760094553181634604),(1699,30225580726323877744304167),(1700,2482304),(1701,109412398870107956040917039),(1702,12617900177),(1703,12617883793),(1704,14161445043),(1705,12987016787981905428497),(1706,122408351372412926619615298),(1707,76473450434698600190173385),(1708,123315045737123898500644930),(1709,1058470171944280203),(1710,1842027227001487394),(1711,1139536065151049873),(1712,96217939001489),(1713,12765583798203610259485),(1714,932341891634380939),(1715,1058466873409659027),(1716,1058466322915647623),(1717,1085487920612253835),(1718,14351864145615215845386),(1719,8744815151213861757070),(1720,1085497267669303441),(1721,68916815309192502525018267),(1722,123709555335313),(1723,16174776495),(1724,96768768655375),(1725,134702792278130),(1726,7464236253308889878523228207841314),(1727,8412728726838752960665),(1728,132503299317935),(1729,103365905555609),(1730,1139536065151590553),(1731,8412728728488490205391),(1732,960671695881713977011655163933),(1733,9335137971074227364009),(1734,206715971575864),(1735,7261850416460390607644873627918378),(1736,7464520993120554812133553014702110),(1737,132506722099345),(1738,170427658133545),(1739,767614100101202774585883484187),(1740,1053939631262097546),(1741,2744448),(1742,122406174417886809864421391),(1743,1139543212648169648),(1744,1012721392766666868564733173774),(1745,1085495068646301872),(1746,8633923006042299809964),(1747,1504313881341321230),(1748,1058466322848489614),(1749,11585037196439035723823),(1750,9335137971073623384233),(1751,86441553765684210439553055),(1752,139102919499930),(1753,123155906691105),(1754,932341341542989959),(1755,648544186945208335),(1756,1049431081818857606),(1757,8892357587952868122828),(1758,129758143275051),(1759,125356943507627),(1760,9335061411529963667552),(1761,9298140877039728304144),(1762,1080983764852793371),(1763,576478346570055694),(1764,563003285104230429),(1765,1058449279075909805),(1766,932341340804694163),(1767,1103507265045233832),(1768,111230030823565154772009007),(1769,139104396017889),(1770,1085491219818741936),(1771,68727195140188),(1772,98967590600732),(1773,1080962878159519856),(1774,9298244509318241558704),(1775,9298212975316300472413),(1776,8892357587952935330001),(1777,16175136941),(1778,9335133493863080468652),(1779,981868287690530839),(1780,837722860897443871),(1781,1612351895698735151),(1782,68916815340717699916611737),(1783,113647882318670430227349560),(1784,7600896314764337471503),(1785,1139544862251368629),(1786,8855419042361449373723),(1787,94909310753713144103034911),(1788,16980025497),(1789,1080963428250927248),(1790,130307833176253),(1791,70372099932182),(1792,12550774929),(1793,981883686357368922),(1794,927825092632322126),(1795,8412562077158254928026),(1796,1000289707918863523600560095266),(1797,16979959953),(1798,6862837345655286128655),(1799,1134990677303369817),(1800,837753100084912186),(1801,12617998506),(1802,747788327321254800621033611302),(1803,9298240005716868702286),(1804,981886983751221391),(1805,981886981737521210),(1806,102816686645393),(1807,76473450479738993033724076),(1808,16980074666),(1809,927820695726727249),(1810,8855446057364291846193),(1811,125356943499435),(1812,623989487689222133035544346654),(1813,7464550728467797728603775821422622),(1814,13651725653608265285682),(1815,1062978719843836079),(1816,70376529731640),(1817,8670987639219748421766),(1818,7600842272124739649670),(1819,2150183032896596138257680794451978),(1820,1026922431410020487),(1821,1134993975837728793),(1822,886396503889432470876431417416),(1823,103916399558770),(1824,1026944424058912921),(1825,8892357587952868204697),(1826,1085492869623152793),(1827,123157785616442),(1828,138548129832976),(1829,76171182131347187582713998),(1830,12349464721),(1831,1837511533753065478),(1832,76170370064718250629636177),(1833,11585118260681968443421),(1834,83570534391839),(1835,1080962878159519873),(1836,8633913992243559088167),(1837,119857371111451),(1838,104576031414278396255363101),(1839,9335151504965538357436),(1840,76171182131347190535807123),(1841,842260551895662620),(1842,71032730817082911062605962),(1843,8892384605701536342214),(1844,132506923163821),(1845,76473450479738993235148974),(1846,1135006073687965825),(1847,856725236946700783730016108570),(1848,13355960682152842616874),(1849,1058456975590146186),(1850,16912490610),(1851,123154967044112),(1852,1396217599444803643),(1853,851283145454321793),(1854,132506520920271),(1855,103365435662481),(1856,837766849148313759),(1857,8634062602235907547242),(1858,1085464278830768296),(1859,8412728728488691327135),(1860,1080966173807599643),(1861,131951060066320),(1862,96768768434215),(1863,54408008319311277428695055),(1864,16175112400),(1865,11745468558),(1866,120960977428627),(1867,16174940333),(1868,138550948405306),(1869,16107184156),(1870,131953878638650),(1871,8264852997334478094386),(1872,70376529526809),(1873,4722803382616336883729),(1874,8855364983772758269967),(1875,8006643616849647968390),(1876,1085491219147350155),(1877,8855274878243026100282),(1878,87421443186823),(1879,67797767510161627584789409332214644768),(1880,139103993340123),(1881,121504424419388),(1882,1026944424327348369),(1883,1008893188150403102),(1884,1013431425616298014),(1885,103912238375004),(1886,76473413541212098682552353),(1887,1139536065151606929),(1888,8634058125027579117703),(1889,139104328884397),(1890,12322906976431257542670),(1891,62266321312731443424788495),(1892,1139534415615557660),(1893,139099831803920),(1894,8892389116999087431897),(1895,10201014300),(1896,1630361895557537869)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521993 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20620b8c6330e85 0xbc76041f58a72 0x18ce059827915da 0x198a332c217117d) (w 0x1a4c1104ec180e6 0x3b4e2568a2c8443 0x10062d18b1b0801 0x339402a836f0d89)) (q (w 0x3b441bf8453089e 0x2cfc29c8c8307f6 0x1c9436f83a71d8a 0xfee3a986f30c5a) (w 0x1b165968c991459 0xbbc58dc0fd032d 0x3b5e2ae8dea9dab 0xfda76cc07311e1))) (q (q (w 0x351c21a4b0d961a 0x1b847624edb912a 0x36e61048db89dbb 0x17221e7c55b079d) (w 0xe5c4764edf9a5e 0x2d1a1cbc56d0ade 0x1f43e5456d92f6 0x9445a4ee18ee2)) (q (w 0x3b8e2598e66916b 0x3b9607580e71a7d 0x130425f846308ad 0x2be43a989590de6) (w 0x2ac26144578c72 0x1bcc25f44c38006 0x3ba66ae8b469dcf 0x1be429185bd1bad)))) (q (q (q (w 0xb241964523836e 0x22b2196c6170b8e 0x166c6ae4eeb8bd2 0x14746ac8b45065a) (w 0x1cbc39f8eeb0936 0x1e643d481b70e3a 0xcb62f486350f42 0x1ea43cf83271ab9)) (q (w 0xcb47184eed8f32 0xcb63d385e90c6a 0xcba718c5e91b19 0x38c41648eed05fe) (w 0x166c2cc86cf0d7e 0x1e843d487411bae 0x125424d81b70e5e 0xcbe19687a70c6a))) (q (q (w 0xcbc0db8523134d 0x17a431a87a7065a 0xbc413d8344865b 0x103c2ae86070b92) (w 0x1cbc18f86350a6a 0x124c0db87410e3a 0xcb42f486351dd6 0xcbc26a891a865f)) (q (w 0x3b3c5a3432f865a 0x18d40db872f065e 0x2a4c2c1432f8bd2 0x14cc6bf85308a47) (w 0x1f3c51f87ca8d7f 0x23ac1158a5a934f 0x2b448748eb9946 0x392a52dc19512ba))))) (q (q (q (q (w 0x8b4528829712c6 0x2d1e0e48bfa9527 0x2fba5fdccf10695 0xd344918b2f040e) (w 0x1a8e3518cf19996 0x35fe4268bb7105d 0x372a725ce85178d 0x372e66182f9066a)) (q (w 0x3a165968de11409 0x1b22767cd8b1359 0x65c0ca811702b6 0x1c2435d8ae89dd7) (w 0x39d443583371312 0x1aee056885f0c6a 0x21ac71f82071bb9 0x1c245a68315069a))) (q (q (w 0x2514106827b050a 0x202403986bb0c8e 0xc4462946bb815a 0x258c35d82c306b6) (w 0x57c0ad86c913be 0x3bac04d87730326 0x3114364409b93e6 0x3bac04d8191004a)) (q (w 0x34045db409b93e6 0x35f2188c8451cea 0x352413346bb9a5e 0x1cc4a249df81a2) (w 0x10dc47685331406 0x2ba613d8e7510be 0x8e25dbc2730069 0x2cfc2da814508ca)))) (q (q (q (w 0x21743d88d010622 0x105c43784af1cea 0x343468242398826 0x258c188c22d0a46) (w 0x2b405386c88827 0x314e4f982c2882f 0x314e629833314c9 0xd6c697ca650585)) (q (w 0x8340808c5e9a93 0x21bc48f8a610f26 0x251431c863110a2 0x18c6142807d10be) (w 0x1e4a31cc2f70cc5 0xd341788cc30cc6 0x18c44358d0b165e 0xd32318c06d00fa))) (q (q (w 0x4c41cc80470402 0x3b744224399825a 0x310431a8cfd0ea6 0x2cbc590886b10ce) (w 0x18e43c983991986 0x1f4318883900da 0x1f3415588090ee6 0x3a4076800518a6)) (q (w 0x330a1ccc0e5057a 0x387469146319c02 0x2aa45f446318c62 0x3b041f146399c3a) (w 0xa8410287931caa 0x18e470082f117d2 0xaf407283990c62 0x1f34155800901d2)))))) (q (q (q (q (q (w 0x1a1a072cd4918a6 0x22fa102c8bb0c6a 0x8341ccc34704f6 0x1c2419b89890dfe) (w 0x19ec49580e51012 0x21bc31786868c63 0x22ec102886b0c62 0xd245548e3e840b)) (q (w 0x3482318ce011986 0x1b46904639833a 0x202410286310ee6 0x1f43178646840b) (w 0x18c418e820d0ee6 0x4e44b3886f1012 0x273a102c0e5040a 0x32fc0cb801d1b96))) (q (q (w 0x2584477815b0d92 0xd2a318c2050f9a 0x198e07283151b32 0xcd471f8cc30079) (w 0x56c36486310cc6 0x8143e6896111de 0x1e4c080867e840b 0x18c404d87cc8c63)) (q (w 0xa1462f4631840a 0x21ac31a86308cc7 0x34dc3d8463180da 0x26c3e686871176) (w 0x19ee42282050f26 0x32c43eb83751291 0xcdc4b38e0b1af6 0x4e4515437590be)))) (q (q (q (w 0x252c5e2861a9883 0x1fc4514858d00d2 0x32ec18f833310ce 0xdd44378c41062e) (w 0x39442f86350cf6 0x1dcc080807310d6 0x23c036883900fa 0x2024318809b0f9a)) (q (w 0x34a04dc2050f26 0x2a84051834d150a 0xdd624e879281a7 0x33d43f6463190a2) (w 0x21bc38489671312 0x18c444d84d509da 0x814036809b10a2 0x13cc021463181ca))) (q (q (w 0x2af42998add1c7e 0x1ec43188445165e 0x30923f6c67b0136 0x7843214a858546) (w 0xc543e6820d0202 0x20245428e3f1502 0x26c102879301ca 0x190e278885f09e6)) (q (w 0x3a1c3e68101160d 0x19ec3c9885f0c86 0x3443b9820500da 0x190e40488390fda) (w 0x1fc2318c6310f61 0x18c43218ea9096e 0x39442f8967063a 0x28aa318c67b0136))))) (q (q (q (q (w 0x57c3e681010336 0x19ec3d886310272 0x33da102c2050f26 0x262466e8da508ea) (w 0x18dc4288e75066e 0x217c072809b040a 0x21443488e748137 0x135415240e58c6e)) (q (w 0xc7c3ed8bbf0b16 0x34447f42058696 0x81441c827b054e 0x217c1d3821719ee) (w 0x1ec40a480e51072 0x207431b88511cea 0x276c43340e5908a 0x26c73a880901ca))) (q (q (w 0x81631a886a81cb 0x1a7c33240e581ca 0x5243d842a58d0e 0x11d61a5831f00b6) (w 0x211423a827b0cc9 0x11d6343869f103a 0x1f3403e806d11a1 0x2c0a318c773108a)) (q (w 0x3b6c5138643863e 0x1a7c13382691a8e 0x3b6c176467b8d0e 0xd2c1a6831f05e2) (w 0x1abc33d827b0fb7 0x1a44574467b8d0e 0x9a400989588fdb 0xad402c83cd05da)))) (q (q (q (w 0x249c17884351db6 0x244c194875f0aca 0x20ac3f7886f1a02 0x1ec40a4847510ba) (w 0x1abc34f8845103a 0x28a44a586870cae 0xad42d48b34856b 0x217c13d87ed1bf6)) (q (w 0x26c404847510ce 0xd0215ac3e901ca 0x21ac34884371d2e 0x65c0398269050a) (w 0xbc476d82ed01fa 0xd2c491834d063e 0x1ec40a4885d1056 0x1abc34f8845103a))) (q (q (w 0x3a0415a44758d0e 0x394318877308ea 0xad6404809b103a 0x3f40c98af11c69) (w 0x52415a80d10cf6 0x217441586310f62 0x26c0728845103a 0xb1452042b59012)) (q (w 0x85410781df03b2 0xa6c133826917d2 0x20ac3f7827b0542 0x40c0d9447590ba) (w 0x2fa466181eb0f26 0x19720f5c85d1056 0x11941d0806f024a 0x28342b2817b0c32))))))) (q (q (q (q (q (q (w 0x7ac19f886f1a02 0x10d444a8215041e 0xd2c491834d063e 0x5b403980d708ea) (w 0x3f40c9819700c2 0x1a7c3a98673017a 0x524514894b0d0e 0x1b4422881d0f62)) (q (w 0x1a1c35787da80df 0x6cc17a82ec824b 0x10d444a8edb041e 0x20ac42e86870d5e) (w 0x21bc72f8ce083d7 0x7ac18f83291af6 0x23404381250536 0x2174415806f0cf6))) (q (q (w 0x20743d8814910be 0x1b46d7406f908a 0x211440e806f0f9a 0x1f32037c7530cfa) (w 0x280c03980a311a2 0x10e46ba8b4f00da 0x217c15a806f1072 0x211404d881d1012)) (q (w 0x358c3d8406f81ca 0xd2c18f805b12b2 0x21e3a986f30fde 0xa9c332845710d5) (w 0x1fbc00086e904f6 0x20c08280871056 0x28ac57c869f0026 0x54c036868711a2)))) (q (q (q (w 0x1bc42880e51012 0x211404d881d0f9a 0x69403e88d0810f 0x20243e680870ee6) (w 0x394422809b103a 0x38da043c06f10a2 0x159410a8217070a 0x195444d8af9141a)) (q (w 0x4e43d884dd0c8e 0x23c408880730326 0x1ec2046c06d10ba 0x1b424e889b09ba) (w 0x21c422808d0f26 0x39404d881d1012 0x30ba043c06f10a2 0x2b44403889b082a))) (q (q (w 0x30dc379885d09ba 0x19ea046c75311f6 0x201c04683ed01b6 0x52426e856515a2) (w 0x2174415806d0f62 0x214404387530de6 0x202442280e500de 0x127a037c09b103a)) (q (w 0x21ac3b980d10186 0x9ec5f48d0b0542 0xd343d8831f067a 0x18dc4928cc30692) (w 0x13b43d8408780da 0x2074404808710de 0x22741ba84d50136 0x1d4c03683e90caa))))) (q (q (q (q (w 0x2e042ec40878c6e 0x2d0a046c25704aa 0x30e153834d040e 0x23401b8bf70d91) (w 0x248c0618be915ae 0x21ac52b82a7157a 0x21c20784191c46 0x1ec201bc3e900de)) (q (w 0x1b43a9867d187e 0x18dc01b87cd011e 0xde404809b103a 0x219c4ef8dbd07ed) (w 0xefc32c82850dbe 0x1dcc0688cfd1576 0x12b44378e750a6a 0x13cc51684f514ea))) (q (q (w 0x1b1443583e91236 0x267a043c81d10be 0x1bb2046c85f09ea 0x17cc2f886bb04f6) (w 0x14c420784931d42 0x21bc41587ef0a66 0x21c3c9808d1cea 0x26c037803710a2)) (q (w 0xbb2061c86b1012 0x76450c81f70242 0x17cc2f88801127a 0xca4493827b0c32) (w 0x28b41be87b10dda 0x1fbc43580c309aa 0x1a1c357886f1056 0x23473a8a291296)))) (q (q (q (w 0x1e4c17b885f103a 0x1bc01b8851010e 0x3a12043c8090136 0x2cb442f808d89e6) (w 0x1bc01b8851010e 0x1c4732403790be 0x217c061c963010f 0x1bc01b88390136)) (q (w 0xa1431a82a481a3 0x2072072c867103a 0x219c4288637054a 0xc240b983028243) (w 0x1ec03b81b30f62 0x484140827d0c8e 0x349431b8a29120a 0x46c42e882b10a2))) (q (q (w 0x48640e8867042e 0x2ddc73a827b0549 0x10dc29a86910a66 0x2074072886b0242) (w 0x2024068886700da 0x39601b88390136 0x21bc6bd8df317d1 0x270c18f829b0542)) (q (w 0x1ec44828307024a 0x65451480fd0272 0x20ac0518635032e 0x21ac433821710ba) (w 0x19fc39280c08243 0x13d45a740c18c5a 0x49631b88511cea 0x34a0d2ca7b0f61)))))) (q (q (q (q (q (w 0x344090843b054e 0x20e404d881d1012 0x3943b9811b006e 0x1f343a481a481a3) (w 0x3943b9812501a2 0x20e4037809b103a 0x65c3e640d1806e 0x382c07e886f1bee)) (q (w 0xd341788cc305da 0x191c45f807304f6 0x1a7c357865703c2 0x30c4338687042e) (w 0x2074404885f024a 0x1bc01b88390136 0x3b52061c0d10f26 0x1ec03b87cd0366))) (q (q (w 0x85c323807300fa 0x219c480828104fa 0x784043874f11c2 0x217c42e882b12c6) (w 0x20e404d881d1012 0x30c3b9806f006e 0x1de661834c80df 0x18dc428891f1ce9)) (q (w 0x217c068879300de 0x189a01bc0371072 0x14ca037c33b0b5e 0x36c260407b9846) (w 0x1d4c379814d1456 0x30e0a087b08137 0x2bb2068cdc90f61 0x34e053822f0006)))) (q (q (q (w 0xdc42f800311d5 0x23aa06dcbdd02b6 0xda072c03710be 0x1b4620811b973e) (w 0x36c3e6863701fa 0x49671f83128243 0x9e40fc802b1736 0x19fc09c807304ea)) (q (w 0x69607e80371456 0x692086c10d0f25 0x30bc53e41a58c6e 0x1024060839f0b26) (w 0x19fc039886710ba 0x1c6c3968385081e 0x3060368637108a 0x20e461b8c2f167d))) (q (q (w 0x1c6c26d83850182 0x219c42e88450e5a 0x1b431b81b70df2 0x1b8c03c84288183) (w 0x11a436786850c96 0x186448a83850b26 0xc7c44d86550af6 0x2dac65184d5073e)) (q (w 0x30436389ff07d2 0x217c42e882b0fde 0x6941068867006e 0x1b2407580e701ae) (w 0x1c940db873f0242 0x19fc02780730c5a 0x36c3e680fd1456 0x21ba060c06d0c6e))))) (q (q (q (q (w 0x2e6c07380c112ce 0x21aa060c1210d92 0x20e47118c6f0532 0xdc32a840f19b6) (w 0x18dc0db86f900da 0x15ec2c58af28367 0x6cc26a84d1073e 0x18b451587250272)) (q (w 0x834433863701fa 0x36c3e68121034a 0xdc0608c6900da 0x10541b68c2c83d7) (w 0x135c41c82e312a2 0x21144e9814d09b2 0x219c42e882b0fde 0x7de31b87530dc2))) (q (q (w 0x15ec2c6829710d5 0x7ac268886f073e 0x4e402784d503ee 0x28ac33f81b30e4a) (w 0xb40128c690c5a 0x3f401b80c10022 0x69410688670c6e 0x1b406d87cd0242)) (q (w 0xac01288bc8183 0x2e6c073891c81b7 0x30406dc0db0d92 0xda060c0370242) (w 0x35408d80db81b6 0x37b408c40d581b6 0x32c4004885f0722 0x18413c81f902b6)))) (q (q (q (w 0x36e01b80c70456 0x1dcc41c8bd50f99 0x8ac4d58d651942 0xaac1774119806e) (w 0x7e409281d701fa 0x1f3433f807304f2 0x19f4357811901ca 0x8ac07e87530d0e)) (q (w 0x298473a40e5806e 0xdc11580db01ca 0x2e6c18e40db80da 0x39606d86c901ce) (w 0x3b142078cfd1439 0x1d4c32886e10b16 0x39d208cc83910ce 0x39c6b0811918ba))) (q (q (w 0x3543638845041a 0x9bc03980db0d92 0x39d2072c0e5006e 0x3943e6411992ce) (w 0x3f403680730cfe 0x2e6c36480e70232 0x30c0c440e581b6 0x232208dc7530cfa)) (q (w 0x211408d87cd01ca 0x35407e806d0d8e 0x2e6c36480e70232 0x2cc46440e581b6) (w 0x2b94435411b806e 0x21bc2058915071a 0x135427a844b145a 0x30c42284cf14e6)))))))) (q (q (q (q (q (q (q (w 0x1f3433f818900e6 0x6dc33e873f0236 0x3f4036885f0ea6 0xc7c07580d510ce) (w 0x1b2407381191946 0x30442880db1736 0xf8a061c03701ca 0xdc3b98be71c02)) (q (w 0x21ac327886e81b7 0x103c21b83db04f6 0x20e445a8db518d2 0x1d4c38e867d17aa) (w 0x3f401b885f036e 0x45c3e6802b10ce 0x9406d806d01aa 0x21440618003003e))) (q (q (w 0xa5c10240c18182 0x30c060803718d2 0xac0128a068183 0x1b22012c0370006) (w 0x1f346b0815900ce 0x8342bd83ed0cfe 0x1422061c06d006e 0x9d206ac6c901ce)) (q (w 0x107404b80c317ce 0x1c9407e803719fa 0x20e4437858d1576 0x1c8c2ae8be0812f) (w 0x36e43380c39576 0x36c04b82391089 0x21bc012883910ce 0x1cc76240978182)))) (q (q (q (w 0x13ac3e68239032a 0x21bc55d86df108a 0x25c36480e701aa 0x3f40368839004a) (w 0x9643380c1103a 0x9d404bc27b18e9 0x10241cf857b041a 0x163455d87250e46)) (q (w 0x1f3206ac03710de 0xdc03980b30cfe 0x35420780da81cb 0x1b4433802501ca) (w 0x1e4a012c86f01fa 0x13ac3e68cbf0c7a 0x75c3648ee5108a 0x31a413a8277045e))) (q (q (w 0x195206ac03701fa 0x117c0b5885109ca 0x103c4fd85c9127a 0x36e42f882b0fde) (w 0x13ac36488c90f99 0x336c2048845077a 0x338c16280db1916 0x217c07280d504f6)) (q (w 0x2aec39180fd00da 0x207434386af10de 0x30601b80250182 0x1e4a06ac4991d41) (w 0x24f440080d511e2 0x1f342e385690ace 0x2f5420e8bd3058a 0x20ac3f78be719c6))))) (q (q (q (q (w 0x21bc036803710be 0x43206ac7530cfa 0x1b2406dc2ed05ee 0x9d413b822f03ae) (w 0x1c8c07e80d518d2 0x1a1c357886f1576 0x3f406d40d5806e 0x9dc11781d70d92)) (q (w 0x35413d8c6904ea 0x35601b86870d5e 0x19fc3e68115082d 0x30441c80d500e6) (w 0x3f40368037004a 0x30624b89f4804b 0x2fe206aca030a69 0xd040e480db849a))) (q (q (w 0x3ae01b834b1246 0x2ce44c48dad17d1 0x217c3dc80371292 0x4661118c0c821b) (w 0xdc5f382971785 0x103403589d28237 0x1b3c2f38ee88243 0x162c2c8858f0c42)) (q (w 0x1fbc2ae849b0b86 0x1d3c440885d1056 0x119c26a81b70e3a 0x1b431b889d0caa) (w 0x30c437412590ce 0x2072092c867024a 0x91468281c10646 0x7cc2df8617063e)))) (q (q (q (w 0x69601b885d0fde 0x20746a282ad1279 0x171c309859b0826 0xdc12d882b0fde) (w 0x28a448281b70e3a 0x6ce43785710b76 0x1cfc0d985fd0349 0x49444e8467036e)) (q (w 0x19544158d550d26 0x21bc42e863700da 0x20741568d44834b 0x15c401b825b0826) (w 0x19320d9ca29120a 0x91c30781b3168a 0x6942e185c90c26 0x1fbc6aa8d590d26))) (q (q (w 0x1d3c440885d1056 0x1b432a81b70e3a 0x21bc09285bb0c6e 0x18dc036889d0936) (w 0x2174415859e834b 0x18342b881b70e3a 0x119c09281a50936 0x1b431b889d0caa)) (q (w 0x127403b8792824b 0x30440368637113a 0x496092886b006e 0x1b409280d110dd) (w 0xa5c5a8886a81a3 0x18dc0db871d006e 0x2fa2068c0d104f6 0x388c4918abd04ae)))))) (q (q (q (q (q (w 0x20e420c886b0baa 0x496068840f0236 0x2d720d2c8df0f25 0x21ac2eb8125040e) (w 0x103c41c8e230832 0x21aa092c0d10236 0xdac0ea85d7132a 0x29413b840b03ae)) (q (w 0x18dc3a78707006e 0x494068811b081e 0x9cc12780768367 0x33bc05885d5170a) (w 0x1cc0d280370bae 0x175c39087cd19de 0x6cc3b9842710d6 0x344207811b024a))) (q (q (w 0x18dc01b87530cfa 0x46e1068ab081a3 0x1b52092ccef0bad 0x294462a8027170a) (w 0xcf4635402792da 0x21ac5f488d710de 0x1bdc14b828f0512 0x103c433803704f6)) (q (w 0x124c5a5886a834b 0xcdc5f485311b16 0xd2c42f89471242 0x21441a682f11246) (w 0x37720d9c03701a2 0x124c50c8b370ab6 0x39d41a682f10696 0x174c67880ea83ab)))) (q (q (q (w 0x13546fe891510d6 0x6dc39f81d50a62 0xc7c0d9886f1cea 0x34442880370696) (w 0x1e4a0d2c1a510ce 0x3943e68101094e 0x214403680370166 0x3754428406d81a2)) (q (w 0x69401b829701a2 0x14bc49085b681cb 0x17545e3824f01ca 0xdc42f82970bae) (w 0x3960d280d110a2 0x694068853510a1 0x33f403684088367 0x245418f8d4d0b62))) (q (q (w 0x39d40db871d0e7e 0x1354490844710de 0x344428803710be 0x39443581a510ce) (w 0x34442885330366 0x392c663406d834a 0x28e414b8ae5184a 0x14d2072c35f06ba)) (q (w 0xbdc5a581a58926 0x21ac06888510367 0x39043c9803701ca 0x344428806d06ba) (w 0x103c06141d590be 0x21bc072886b03aa 0x344428803710be 0x30ba061c06d10ce))))) (q (q (q (q (w 0x2ca46418b3f028a 0x2d0426a84f5108a 0x170c2c5858f0f62 0x10c443588390aba) (w 0x214442e840f0882 0x1b41be886701a2 0x1d4c37981b70e3a 0xd7450240c38186)) (q (w 0x39642f80d110a2 0x26c2061c06d0186 0x14d431a886b052e 0x5160688851006e) (w 0x5140eac4410409 0x34442880c300da 0x3440ea885080db 0x9426381928187))) (q (q (w 0x34442884f5161e 0x2b620a2c86b12c6 0x1c7458a41d58b16 0x258c2ae8145036e) (w 0x1104435840f06ba 0x214453380c30862 0x1b84586414581a2 0x258c0db87530e3a)) (q (w 0x20e4220886b081e 0x30c06888510862 0x2144220886b0aba 0x5143e6807f01a2) (w 0x110c3b984311072 0x39403680d110a2 0xc4413d80ea8187 0x14c420789210b92)))) (q (q (q (w 0xdc4b1885f0a6a 0x1b406888510b76 0x6dc249871d0186 0x30e31a855d1696) (w 0x217c03b8c570dd9 0xdc14b806d1cd2 0x30a408685ca80ef 0x3444288a8d1b3e)) (q (w 0x1dc01b829712c6 0x1b603680c310d6 0xb6c31a8025149d 0xa245f4886b067a) (w 0xd343a58349052e 0xdc17882f70f26 0x9603680d110a2 0x2f5201bc5cd178d))) (q (q (w 0x11442f2406d8342 0x1c5417186c30566 0x16fc2d087190e26 0x14c00b824703e6) (w 0x32e41358af70706 0x18b445486870d3e 0x15f41e68a291416 0x1e3435240778a72)) (q (w 0x1cec56740c38f0a 0x5ac31a862d1152 0x346250878d0f0a 0x15e4164823f0fd1) (w 0x1cfc39286050c2e 0x6dc31684630e5e 0x18bc5108dd714b2 0x27143ca858b0bd2))))))) (q (q (q (q (q (q (w 0x1e343c1877b085a 0x2eda072c539078e 0xdfc5a8827b04ba 0x1554567820d03ae) (w 0x1c744548e3d0afa 0x6dc31685eb073e 0x18d42ae88ad01a2 0x9429c80e50f22)) (q (w 0xf1c25284930f16 0x1e343c2816b13ae 0x5ac061878f0942 0x30e250878d0f0a) (w 0x2aca068c3290e81 0x14b429940e58bd2 0x22b42f487951242 0x1e443c684a50926))) (q (q (w 0x28e44a940eb804a 0x4363c684a101d6 0xa5c3bf80811289 0xc7c3fa414584f6) (w 0x1d5c0a283470bb2 0xbc43028b5d0ab6 0x6dc44b872f0e7e 0x3ac51c80c30926)) (q (w 0x1e54317878d0942 0x17a401240c3821a 0x4343ca80c301d7 0x1d5c0a2834c8187) (w 0x23b43c2410d96ba 0x1e5431780c3021a 0x32f4602410d85e2 0x122a0a2c2971bba)))) (q (q (q (w 0xccc30b88e90b16 0xaac4b28da5063e 0x5143bf81e105d2 0x1cfc08686070ab6) (w 0x1a1c0db86af0e5e 0x4363ca80eb0c5e 0xc7c29785cf17fd 0x1cfc3a1861709aa)) (q (w 0x38bc2f481b70b16 0x30c1168963004a 0x2ac20a2c7950c5e 0xfdc10681eb873e) (w 0x11143ab80810c8e 0x11fc2978785081e 0x18b436f80c30f1a 0x378421b83d683ef))) (q (q (w 0x83445f827b0baa 0x135430a858b0b06 0x6dc34f873f03ee 0x18bc3c689630d0e) (w 0x3ac0a2877f0f2a 0x1dda086c10d0f2a 0x14c426a86190652 0x18bc06181b70e7e)) (q (w 0x3ac08687810f2a 0x366c61640eb8f2a 0x1e3467b80ea821b 0x2cc401240eb8186) (w 0x7de15b8024828b 0x2bf40fcc63516a1 0x6dc012871d0e82 0x1354490840f0f2a))))) (q (q (q (q (w 0x1e343be85310a6a 0x3ac3c886350186 0x1dfc1428aac840b 0x16d43c789630622) (w 0x1e543c880250bd2 0x103c29884d501d6 0x30c10287570a6a 0x28d46248baa840b)) (q (w 0x14d410283371a66 0x3ac061878d0a62 0x1e1c4518794840b 0x1ddc2988a2d1242) (w 0x1e04061878d06be 0x347401a4239840a 0xbf4142830303f6 0xd344918757063e))) (q (q (w 0x1e3411c8c670696 0x9ec3438657056e 0x940db871d0b92 0x103c2ae82050f02) (w 0x14d407587910c6a 0x162c49940c38186 0x2ee468f830281d7 0xadc35786570473)) (q (w 0x1c940758622848b 0x320c2a786f1063e 0x2542075c217074e 0x2b1a12ac4d709b2) (w 0x2bd42f1425d842e 0x1aa213ec2b70476 0x6b452b879d12fa 0x4a2140c7890346)))) (q (q (q (w 0x1c2c3c7877f0c6e 0x9415b89630e8a 0x19c09c81970f12 0x2540ca815b0f02) (w 0x51214cc79d0d52 0x5160a48abd063e 0x2e9c37084930255 0x5143c884190ea6)) (q (w 0x1cc05180ef0f0a 0x4543c081970326 0x68c26e829913e6 0x1e1c3c486370eee) (w 0x1be45f5412b8502 0x30c3c441458e3a 0xa6655587c28503 0x1d9a152c6370f11))) (q (q (w 0xab63e088430cc6 0xace1a58dfb1469 0x383215ac6370a51 0x36dc515867f027e) (w 0x215c6e943238cfe 0x11b219dc637109a 0xdb63488cf709ea 0x326467b89211c85)) (q (w 0xcee19d886486eb 0xcec1bfc62f10d1 0xcec2dd88028677 0xe4612d88928677) (w 0x85c40b8dd31d39 0xe861068e210676 0xef60e981cd1cd9 0x275c51c8b3d1659)))))) (q (q (q (q (q (w 0x12840f18b2f077a 0x20ea1dfc3a1094a 0x39ec70943c78c5e 0xa8c38143cd965e) (w 0x2cbc5238a1f079a 0x78c1df83a1041a 0x85c1d08e990742 0x7fc4db433b8676)) (q (w 0xcdc1a4834b1812 0xe444d78b2f191a 0x81219dc20d0676 0x18bc3ca42058202) (w 0xe2c01180468723 0x2f42099c4910266 0x373a1c5c0730816 0x26dc16043a18a9a))) (q (q (w 0xa8c14e8349059e 0xa8c1678e6c877f 0xefe1df8349053a 0x64a1e6c1010185) (w 0xafe39a82bf01da 0x2372209c3bf03c5 0x395c7658e9b033a 0x22141a482cf03fe)) (q (w 0xefc13d833b1d3a 0x2e0c37f44178826 0xb4c216c349146a 0x104c1df84170e02) (w 0xb3c21682be882f 0x26bc20984170692 0x10a15fc34b077e 0x10e633853309fa)))) (q (q (q (w 0x3a6c74e819d120d 0xb021dfc8851d16 0x105e1688413866e 0xb02216c2bf03c6) (w 0xafc1688e6d066a 0x23c1028a30886b 0xd341038da3078e 0x64c4c0420596b6)) (q (w 0xb0c18680e9040a 0xaac19d84350582 0x3a621682bf05a2 0x3a412882a31cd9) (w 0x3a621682bf05a2 0x3a2102c4f5099d 0x3a615f82d10826 0x3a46468417057d))) (q (q (w 0x22fc5828bb881d3 0x1adc35a892b1202 0x940f082b70606 0x3a6418f833b04a3) (w 0xd344f08e7a857f 0xafe1a582bf066a 0x14ca209c4370811 0x105e21b83971516)) (q (w 0x10b667285390049 0x10b455b808d1659 0x1a5c3888417078e 0x323413d82a3117e) (w 0xafc14e83bd0676 0xec67b408d86fe 0x2344c38e91011a 0xdfe49d8dd2857f))))) (q (q (q (q (w 0x62215fc08d057e 0x18ec18141898cf2 0x9420bc2b71972 0xd1c0f08e47063e) (w 0xa8c2ad820718ee 0x391c3ee8024885b 0x2344488337086b 0x10d2221c58b057e)) (q (w 0x3a412d84431b4a 0x2d6c15282f70392 0x224421685d30b16 0xa8c15f833b011a) (w 0x10d619b8da4885b 0x1c3a037c06f1b49 0x18942c580250bce 0x76c441833d03ce))) (q (q (w 0x10b415f808d1122 0xe3477141e78c6e 0x220a1afc56f06be 0xe361a4898905f2) (w 0x2624221c33d1105 0xcfc221438d871a 0x1bc0f38e468887 0x3a412d842d0886)) (q (w 0x2a6a037c08d057e 0x212c43d87dd06be 0x21e4448863705ee 0xafc17f838d054a) (w 0x1cc34e41e7811a 0x14e41e2840b1392 0xda43b0837303c2 0x13dc27c89550966)))) (q (q (q (w 0x1bc448833b03ce 0xafc15b88790886 0x25946d241e7811a 0xe3401281e71c8e) (w 0xafc22180e904b6 0x26246d241e7811a 0xc7c20b8e46854b 0x81c6358c7703c2)) (q (w 0x122c2ea83930ab6 0x1f74723435f8546 0x37f41a38da505e2 0x724448835f0b16) (w 0x1bc0f380250546 0xcec074808d057e 0x81c245406f84b6 0x9420f3c2a3068e))) (q (q (w 0x79c19b8e47063e 0x15e20f3c08d0676 0x1adc128c7250a72 0xcdc72382b70606) (w 0x25dc2bc42bf863e 0xd7e0f0853904d6 0x162c01282bf0695 0x224419d82a303ce)) (q (w 0xcec1af41e7811a 0x39da15fc0251122 0xd7e040834b054e 0x179c6d2866b1c8d) (w 0x3a412d85390c46 0x9419d827b1122 0xd7c15f858b053a 0x2340f3844300de))))))))) (q (q (q (q (q (q (q (q (w 0x188c3308882871b 0x162c1c684431312 0x79c221835f057e 0x3aa0f3c06f011a) (w 0x152c6e940eb8292 0x17e215fc08d03ce 0x79c55286230dba 0x380a15fc2bf011a)) (q (w 0x135427a85fb01d6 0x26e45f88dd906fe 0xafc19b833f067a 0x1be0f3806f011a) (w 0x248451c856b0bb1 0x7340f384fb1bfa 0x236046806f0546 0x1bc0f381cd1659))) (q (q (w 0xa8c1a5408d811a 0x2392037c06f011a 0x4e40a4880b09ea 0x29a472b408d935e) (w 0x7340e88e5681d7 0xcec28d41e783a6 0x10e406a8b4e857f 0xafc039808f0ffa)) (q (w 0x24ac33e86391d16 0x3a2418486b70d72 0xadc0f389af0676 0x1bc74d80251d3a) (w 0xd7e0f082ee857f 0x3f418486b51202 0x1cc0ca81970272 0x10d474e82b70676)))) (q (q (q (w 0x9412d80e90392 0xcec258437f80de 0x234184437f86fe 0x3a6c15f888506fe) (w 0x3a7415b81e70676 0x96c07481c9086a 0x33a2074c06f004a 0x26bc1a480eb05b2)) (q (w 0x395a15fc34b0e02 0xafc16cc33f067a 0x1bc0f1806f01d2 0x232c0b6819480df) (w 0xc84158830481d3 0x10dc2e78b548563 0x2cb41ef8e85140a 0x248c0e9806f03c6))) (q (q (w 0xc1631a8790857f 0x2d5a19dc33d0695 0x13d44908a391aae 0x74c2d18b39154a) (w 0xdfe15f833d00de 0x13f427d8ca91409 0xcec12d81d3039e 0x29dc4eb438d857e)) (q (w 0x37ec0e9838d0a62 0xafc19d825b06fe 0xcee1538d70857f 0xa9c1bfc44500f5) (w 0x395c5c18346871b 0xf1615f82fd05b2 0x96c67d89b71c3d 0xcfc5b4441780de))))) (q (q (q (q (w 0xf1420b81d1053a 0x30721e2c2bf00de 0xf140f18e6d053a 0x24e215fc06f057e) (w 0xafc15181e11586 0xf161c8898103c6 0xf141e3843700f5 0x39241c889810342)) (q (w 0x78c15f82a306fe 0x2c8c03483408343 0x10f45968e851562 0x350a034c07b086e) (w 0x27cc03481c3061e 0x72c1558341127e 0xa8c03781cd0392 0x1a60d082bf03c6))) (q (q (w 0x83436f81eb07ed 0x1a41748a2f0d56 0x204207834d05e2 0x392403d8437078e) (w 0x78c15f82a306fe 0xa8c1a581e100de 0x25e2034c2bf03c6 0x23418f81e103ee)) (q (w 0x3a6c51a83371d3a 0x1a415f81cd0396 0xbc449586408343 0xadc46989ef0d6e) (w 0x22140cb8073004a 0x2340d080fd0202 0x28d418f83371d3a 0x1a474d81e1039a)))) (q (q (q (w 0x276a0d0c2bf0396 0x7341518b69066e 0xdfc0d0830486ff 0x1bc12d82bf00d2) (w 0x78c022891a80d3 0x3b0c72b41a180d2 0x78c16c834505f2 0x96c76182a8857f)) (q (w 0x78c6af81a1057e 0xef20d0c06903ce 0x248c73642bf83a2 0x29d47208d150b9e) (w 0xa8c5ad4345857e 0x4dc00f8c9686ff 0x11ec73682f90262 0x391453a83690676))) (q (q (w 0x32641bf82bf068a 0x7c6fc8416803f 0x32642b78b491bc6 0x1a40d0837f00de) (w 0x131c25f889e803f 0x1a5c4b3897f0272 0xa8c45f83a119aa 0x31fc26a827b053a)) (q (w 0x96c4aa862716d2 0xe7c28b820d0b46 0x7c64689af11ce 0xcdc735406980de) (w 0x26bc037825b00d2 0x7e4b1801f191a 0x7c01a8d77135d 0xa3c6248e5680d3)))))) (q (q (q (q (q (w 0xd41a582970512 0x31841a4406f803e 0xa5c144828f1cae 0x68600f80350696) (w 0xa5c144828f01d5 0x3ae00f80350696 0x9415b811b0611 0x1bbc33b839f120a)) (q (w 0x68426a8101151e 0x3a2c6fc8305034e 0x189474d8149052a 0x29c4405806f1d3a) (w 0xa3c72b806901d6 0xd41a58289052e 0xf04558433b803e 0x34c074826f0166))) (q (q (w 0x189427e833b110a 0x1a40d080eb14e2 0xd41a5829700de 0x13d44d74069803e) (w 0xefa037c069092e 0x63c0328d9f0166 0xcdc18f801f006a 0x220a032c07300d2)) (q (w 0xcfc27a806f039a 0x1ef2037c069067a 0x10c13b820d00ca 0x79c16c81fb1816) (w 0x187c037834d067e 0x7c01a84fb00d2 0x7c76780348087 0x10c034861f066e)))) (q (q (q (w 0x362c4d74043869a 0xd41a680431106 0xcdc19e833f003e 0x36b44d7404380d2) (w 0x10c49d8bef066e 0xcf400f8035067e 0xcdc6d6406580d2 0xcfc021893b17de)) (q (w 0x7c01a8069067a 0x28464886f480df 0x19f453d88850166 0x9dc10683070d72) (w 0x14cc04681fb1816 0x3a74182834d14ce 0x1945ad806f1d36 0x24ec5f78337063e))) (q (q (w 0x7c01a833f0086 0xb62021c069067a 0x10c032c297051e 0x10e034801f006a) (w 0x1a400f80650069 0xd468d82d880cb 0x1a419e833f003e 0xcdc639834c80df)) (q (w 0xd4037804300d2 0x1bb2021c065003e 0x10c0f1829716b6 0x1a8a032c01f006a) (w 0x78c14b82bf18ae 0x19400f80350086 0x1a646c8acc80cb 0xa5c73682570695))))) (q (q (q (q (w 0x7c01a804303c6 0x248c7368b9900ca 0xd402181e3052e 0x257200fc065003e) (w 0xd9c282404382ba 0x1966678b4f06ca 0x3a52037c07315d9 0x23cc086408d8c3e)) (q (w 0x2f94347836f0d86 0x1c1c1d3857d043a 0x2c22075c01f0e9e 0x6dc44a8a0d0e7e) (w 0xbd459241a1803e 0x7c0478dc683c7 0x87600f8ede83cf 0x7c27085990e85))) (q (q (w 0xb660408762857f 0x8ec15b82631bfd 0x4e407e8305803e 0xcee0398195032e) (w 0x127475089cb1135 0x7c2924345803e 0xe8600f86048723 0x171a1dec01f0c0d)) (q (w 0x7c2e143bf803e 0xf1600f861a8783 0x149a1e3c01f0c2d 0x7c2e44417803e) (w 0x110e00f867e885b 0x289a223c01f1135 0x7c0db4451803e 0x115e00f8896836f)))) (q (q (q (w 0x1d3a236c01f0d0d 0x7c5144475803e 0x122e00f875288ff 0x250a24bc01f0c59) (w 0x7c5154499803e 0x12c600f8a32893f 0x31e2270c01f0ac9 0x7c45544e5803e)) (q (w 0x13de00f8a5889d7 0x15d2284c01f1129 0x7c3954525803e 0x14a600f8ad08a4f) (w 0x25122a7c01f15ed 0x7c38b4565803e 0x15a600f8b008acf 0x2c622b5c01f15f1))) (q (q (w 0x7c6f74575803e 0x15ee00f8b308af3 0x28622ccc01f116d 0x7c49345a1803e) (w 0x16d600f8b748b5f 0x191a2dfc01f174d 0x7c3db45c3803e 0x172600f8a0c8b8f)) (q (w 0x8ea2e5c01f1261 0x7c281423b803e 0x15f600f857c8a07 0x36422e6c01f1901) (w 0x7c39c45f1803e 0x181600f8bbc8be7 0x2c722f1c01f0bc5 0x7c6c74607803e))))))) (q (q (q (q (q (q (w 0x4a600f81288c27 0x3a7a30ac01f1d41 0x7c7574617803e 0x186e00f8e288c33) (w 0x221a2e2c01f0b89 0x7c02d4621803e 0x189600f8d7e80b7 0x3a8a1fdc01f07f5)) (q (w 0x7c2b6462d803e 0x18be00f867a8adb 0x1da04dc01f0135 0x7c0864077803e) (w 0x17fe00f85fe821b 0x9f212ec01f04b9 0x7c0a2427d803e 0x7e00f8322828b))) (q (q (w 0x1172191ced308d5 0xe9c2ee445d99a2 0xa5c38483108bbb 0x56c58b81bb037a) (w 0x315a318c22d02ae 0x258c71783110a96 0x11dc116863114c2 0x18d614b86a28c63)) (q (w 0x214a31bc1c913c1 0x18c431a46399c1e 0xcdc7038c768c77 0xa5c665863b14c2) (w 0x3b1443f89088c77 0x114420e86e10556 0x1b444cd86cb0916 0x3f41f382f7001e)))) (q (q (q (w 0x1cc05380b313e6 0x11dc0ca8d610326 0x122a31dc63b0c62 0x2d4a320c4e3199a) (w 0x191e19b87e51b7e 0x193e19b8d771891 0x4e4320890b0c8e 0x18c4368896b1cc6)) (q (w 0x11dc0ad8c391336 0xc1a318c63b02ae 0x52427183290a4a 0x18ee2bd80248a4b) (w 0x20d4128c251092d 0x194627588188c8f 0x19563e4899d1909 0x206232ec55d1971))) (q (q (w 0x16f471e46619bd6 0x204c5d7880e8b7b 0x67c3e446639036 0xadc094466b8f5a) (w 0xc7c2c583c68ce7 0xd8c1ae86f48cef 0x19e6106857c86bb 0x9433dc4ed01a1)) (q (w 0x1a16252877c8cff 0x1a1e1b1847b1251 0x2c3a347c31f1d65 0x136c55c469192c6) (w 0x183e3078ab88d2f 0x1a7640985ab1571 0x15ea351c0810ac9 0x1cc2b246a58272))))) (q (q (q (q (w 0x1ad603e85648d57 0x12f235bc9c71079 0x1aee23d81311532 0x14ec275836f1485) (w 0x1b1e29c81e119ca 0x2ae439184d50c41 0xa5c5b44621892e 0x1f1c0cf87aa8d93)) (q (w 0xbec00546d59096 0xc142e6400b85f2 0x1e340cd87aa8dbb 0x330427d84fd1d6a) (w 0x3182371c17d1522 0x4544d246ef969a 0x1bde4eb8ce08de3 0xadc284831f0c45))) (q (q (w 0x1eac4db8bf10292 0x74c0e6854d0a96 0x1bda381cebf1c16 0x13f427a8703107e) (w 0x1e940d387868def 0x47c22847038ece 0x1d8c387c2b71696 0x374c3b8824b0bee)) (q (w 0x1e7a389c1a70eda 0x1ebc2fb82f70e1e 0x1bdc38987ab1ba6 0xbc422845f78186) (w 0x16fa37bc33d0692 0x18bc18f811f157a 0x1cc05089030a12 0x64c0cb82b70272)))) (q (q (q (w 0x27cc08a879f0e66 0x47e0d487a10f52 0xa84065c74d0195 0x1e7c15b86f71a5a) (w 0x65c0ad805d01fa 0x47c3668095032a 0x13540d48e0b0f3a 0x47e37185f71d6e)) (q (w 0x1e7452b897d1219 0x8cc60b86248b7f 0x65c4f981390142 0x1bc448687330326) (w 0x16fc41e879d1c16 0x240c182862e8d9b 0x9d2182c8231092 0x306c07e8305052a))) (q (q (w 0x6540cb813900ce 0x47c3ce86cd012a 0x1b8c2fb8eb709aa 0x1e9a08fc5f70256) (w 0x6b43b48789034e 0x253208fc5f7023e 0x204c19b83491762 0x19cc42645f78c1a)) (q (w 0xbe4694895b075e 0x3132317c60d05f6 0xcfc19e8d291332 0x17dc3178349069a) (w 0x47c08881930272 0x3ab41008ea68bef 0x64c4cc812d0262 0x3762100cdb30222)))))) (q (q (q (q (q (w 0x802317cd390356 0x47c1a4834d067a 0x1e7c0d587628403 0x1eb40d5876e8d9b) (w 0x4e436682b70252 0xebc5d8803511de 0xbec17c862f128e 0x47c6d985f70402)) (q (w 0xebc380834a8253 0x47a100c989067e 0x235442b45f7931a 0xaa41ba833b16da) (w 0x1a7c2fb8cfb17e2 0x37e42fc820108da 0x9ec08f812909f6 0xe240b4433b84b6))) (q (q (w 0x2cc0c985351322 0x11344788111094e 0x37645f881490b92 0xd43a58bf51c06) (w 0x17e410084d50676 0x4a427a84fb1bf2 0x524284433b823e 0x380c6ec8bf1056e)) (q (w 0xcec1a58b5b063e 0x13ec6fc85f90402 0x2c2c08f812909ea 0x18346fc85f90402) (w 0x80609484fb023e 0x80408f8c991d79 0x6743b6433b8252 0xcec76489211d72)))) (q (q (q (w 0x2552094c1290402 0x2fc40a0857b063e 0x74c0e8883f136e 0x3b2427a80451abe) (w 0x12b475c811f095a 0x1482022c129023e 0xcf469442018c1a 0x35344a3874b0677)) (q (w 0x764141826886eb 0xa0e0c18d6d0c8a 0xc9419082150dba 0x11b42bd823b0d3e) (w 0x204c09f83750ffe 0x1f7c4248823109e 0xd7a1bac201033e 0x13ee23686af056e))) (q (q (w 0xa0c16481e11771 0x15ec11d820f042a 0x1a7c35784fb02fe 0xcf46ec44fb88da) (w 0xd46a689470e96 0x1e843cf87af09f6 0x8041ba87990f52 0xb4616882c086eb)) (q (w 0x11d227dc4d50ae9 0xadc11c4521939a 0x5640ae890e8473 0x17e627a893a8bef) (w 0xd2366cb031b19 0x1db441982970d46 0x332c2228e7d04f6 0x2204366885b138a))))) (q (q (q (q (w 0x33e43a08475063e 0x255c2a58361004a 0x13540e981d1039a 0x33e463188ac8d47) (w 0x1a8c0e881cd03a6 0x1b8e31880348d9b 0x9f445f8e8f102e 0x2b641cf820d07ee)) (q (w 0xd942a3850b0b06 0x74401288330a96 0x11b434f81d3039a 0x3a3a13ec4970dbe) (w 0x20fc76286c70dc6 0xabc15b8a7f102e 0x13dc2f0844d01be 0x1b7c13e88570a72))) (q (q (w 0x125c38389cd0e22 0x9467c847508fe 0x39f4207827b1066 0x216c2e88ccb088a) (w 0x7340e986a30d9a 0x152429e836503a2 0x205a13ec8250a96 0x320c0a4853d936e)) (q (w 0x7340e9847f12fe 0x13541b08ec903a2 0x9f42fc883f1276 0xc3c62e454990ae) (w 0x2fe413b8c95046e 0x2b04207842d04f6 0x37ac0eb836b006a 0x14e42ae865d159e)))) (q (q (q (w 0x188c1b281d1039a 0x11d4383854b0a9a 0x39f442d84970e46 0x17e442b85491066) (w 0x2efc29e454984fa 0x142c2c1839f041a 0x7342a381d30a92 0xc7c1b08ec903a2)) (q (w 0x13542a5854d0c46 0x9f42fc883f1276 0x32b43f2427d804a 0x1b543178bf714ae) (w 0x7440e681d31a5a 0x24ec13e84ff1096 0xd21b0c36506ce 0x215c419852711ea))) (q (q (w 0x83442d858318de 0x103c18187c71d22 0x1be432b8139027e 0x6dc236857b1572) (w 0xc7c13e884b0a8e 0x188c3d5893b09aa 0xadc1b0854b0a9a 0x7344db8817004a)) (q (w 0x9421b0c1d103a6 0xb240f143658b1a 0x12546c686fb02e2 0x22b4440894b0a3a) (w 0x1f8c67c847508fe 0x7341b08957104a 0x216c21181d303a2 0x9f4425840f1d22)))))))) (q (q (q (q (q (q (w 0x37243d541e3804a 0xd844ab827d1096 0x74c0e681d103c6 0x25460f87e483c7) (w 0x23c40888193195a 0x1b5431784ed01a2 0x2204105878d0f56 0x212c0128cf908ea)) (q (w 0x7341b0895704fa 0x7360f181d303a2 0x15920e8c6df092d 0xa1435a41d384f6) (w 0xbc418f823883c7 0x9f625383cc8473 0x105a1b0c1cd1abd 0x31ea1b3c7691b86))) (q (q (w 0x243c29c8475056e 0x5ac20544ff8da2 0x5aa285c1cd08b2 0x73435f853508de) (w 0x213c14286648a7b 0x1a7c42687691026 0x13aa2a3c46d1572 0x152e368854983c2)) (q (w 0x153a2a6c5650069 0x7341b445f983c2 0x18be0e688b286d3 0x245a351c1cd123d) (w 0x73449046b5839a 0x128e0e684a28d8f 0x264a25bc1cd096d 0x73439346cd839a)))) (q (q (q (w 0x1b7e0e68a6e8dab 0x275a0b5c1cd02d5 0x73451c46f7839a 0x360e6800c8e03) (w 0x2cb2003c1cd000d 0x73443a470f839a 0x1bd60e686f48e27 0x297238ac1cd0f35)) (q (w 0x7345c84717839a 0x1c860e68bec8e33 0x31f2393c1cd18cd 0x734225472b839a) (w 0x12ce0e684b28897 0x2fba396c1cd189d 0x7346714735839a 0x11ae0e6846a8e73))) (q (q (w 0x284239dc1cd1ae5 0x7344df4743839a 0x1d3e0e688da8e93 0xeca296c1cd0a59) (w 0x7341da43b3839a 0x8960e68224876b 0x28b201dc1cd0075 0x7342894753839a)) (q (w 0x1d7e0e68b348a27 0x2f5a3b6c1cd195d 0x7345e44773839a 0x1dfe0e68ce08eef) (w 0x37b23c1c1cd19ed 0x7345024787839a 0x1e4e0e68c568f1b 0x10ba3cdc1cd1b7d))))) (q (q (q (q (w 0x734038442f839a 0x1e860e68c2480e3 0x267a1edc1cd07b5 0x7344a047a5839a) (w 0x1ec60e68e388f57 0x16b23dbc1cd1b09 0x73476645ad839a 0x1f1e0e68bfc8f7b)) (q (w 0x16923e6c1cd1975 0x73406a45a5839a 0x1f6e0e68bfa81ab 0x1afa3eec1cd1b0d) (w 0x73436246bf839a 0x21e0e680868d8b 0x389a060c1cd0181 0x73474247e3839a))) (q (q (w 0x1fa60e68e448fcb 0xc8a3f6c1cd1ba5 0x7341b64323839a 0x1fbe0e68b6886db) (w 0xd723fac1cd1c81 0x734343435d839a 0x1b260e686c88d0f 0x2a3fec1cd1b75)) (q (w 0x734653400b839a 0x1ffe0ed8d28839b 0xa5c01a82170bf1 0x2006409884d04f6) (w 0x149c17183211b11 0x19cc15b81470286 0xd20a1c1d903be 0x2b54293480383c2)))) (q (q (q (w 0x200c01282b71772 0x11d44808035109a 0xd3463987349013 0x2754467480b9246) (w 0x8dc0638c9500c6 0x75c5dc8024818f 0x11d448080c704e6 0x204c40482f103b6)) (q (w 0x31e400834d1002 0x335c486897d1759 0x1cc05380ad0142 0x20bc426848b0dc2) (w 0x9d47498236814f 0x75c58d82ec815b 0x76e23a8901030e 0x76c42780b3014d))) (q (q (w 0x213a0edc631018e 0x76c47a80c7014e 0x29e0ed81950c62 0xcea0edc631018d) (w 0x324c1a68349051e 0xcee05382f1046f 0xd2413d831f0bfd 0x214c05382f1069a)) (q (w 0x6dc39f871d0e7a 0x29e19d81db109e 0x294a0edc13f0af5 0x213a19dc0250c9e) (w 0xcec39e8923012e 0xbe40db86170e3a 0x110a19dc7ff014e 0x1e240808d791982)))))) (q (q (q (w 0xbec0ff80a70f86 0xd32053c33b03f6 0x6dc38e873d012e 0x25e42780a7046e) (w 0xa5c1a583370c69 0x29c63987fe814f 0x25c14b8923069a 0xaac29085e0812f)) (q (w 0x9418a853712f6 0x235c3e488cd0622 0xccc3e5825b0f9e 0x6dc0a241ff8f76) (w 0x300c3ad81ff1b66 0xa5414487cb114a 0x1eec13d8297051e 0xd5c52441458f86))) (q (w 0x940ffc52106aa 0xdc14b85d68677 0xcec406822d1c5e 0x7441fa433b92c6) (w 0x38bc2e780271042 0x103c4b1835306a2 0x4f 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,101716369547403),(6,98967590600851),(7,657604719695413264),(15,6862837339606965542934),(16,6973684503214254375056),(18,114),(19,8892389104351951839299),(25,12987016787981636984849),(26,1425454),(27,1085497817961980074),(29,139103322218713),(30,828755250840281223),(32,7969898747490334834833),(33,120408268595339),(34,9335065932719830491169),(36,53198934853679317580349574),(37,4239536166933935209913535662506119),(45,481918149437284378),(47,71636529590043331395698824),(50,9298172442926432641169),(52,596758736424455115552935502029),(54,10551893411576533925905),(55,96218677035023),(56,1058470171944542347),(59,168799163856272482235711170389340238168098),(61,132506252345520),(67,8670987648569691291822),(70,9335119974817928274067),(73,1582191371073917348503010435743750),(75,128657894269024),(77,409868250168680467),(78,792729753027223687),(83,132506856153263),(86,8633913992795529527434),(90,262473514573395310948597170186),(96,76473561187229983072297136),(97,15100739608),(98,7379494858986439647366),(99,8892384608998594437216),(101,792726452881703052),(102,62871522033746114272919691),(104,563013181514407965),(105,129204361617547),(106,1013431426153570446),(109,851277098341736616),(112,7969948304130679447688),(114,563013182924087356),(116,981886984019624074),(117,9774907370316149302022174405374111855345433460746),(122,10183021592041931055122),(123,7969952807728494829704),(132,1657386791789256721),(134,481935193277063238),(140,139100771705005),(141,15772237867),(143,1139532211961094177),(144,8634058125027579355278),(146,8892267506061763010702),(147,1058448728514699406),(148,1139532211424223265),(149,1008889889145757720),(151,7711644345302009430162),(153,534853572365972554773314044048),(157,123615100178952994481725446),(161,2332742053813929896454440494579741),(162,8264938578373794807838),(170,1825580289944514897476308764278790),(179,119857371897991),(180,65289742819552418518474886),(181,123709286916303),(184,563013732344275036),(195,8633913992245169840270),(196,53196979079910609165434902),(197,1288047087694594062),(198,1288047087694561294),(199,119860794843279),(208,37783175028475312430604314),(209,86871619936289),(210,15101198425),(214,83572548182049),(217,123709017694233),(219,413),(220,94018043199622),(221,98416089710726),(222,124804368777350),(224,14905419600110310195234),(225,92918531571846),(226,95117554827398),(227,99515601338502),(230,123709890978009),(233,11878653966),(234,8670987648019868516461),(237,517946946456117277),(241,62125561339921),(242,792729753027199111),(243,355810211233259546),(244,11275657350),(245,15771975755),(246,196819158507561),(250,1053944575104409658),(251,483379),(252,202317723467824),(255,7718068283),(256,139100771524753),(257,1139543212648169641),(258,1139534415481421978),(261,206715971444761),(270,62129386946608),(271,10994736874783114616842),(272,14905446625006609326090),(274,810744151469572235),(275,1058442681200779432),(281,837765199746654367),(282,1053937981860438154),(283,1139533863376511072),(284,777520043395941468959732031547),(285,63225878364186),(290,130872714015390714659561528),(292,1414190210337841178),(293,83572547854352),(296,63229167231018),(298,117269494288334069109948482),(300,103366643884202),(302,2535566149850446600695562811752479),(304,3288653839),(318,123709621002263),(320,10201333784),(321,3367566349224661073662638913564670018829082634),(325,1058442131310518414),(332,8264852962146884255774),(335,14020088509202183315548),(338,76473450475214502752567470),(342,4868318094491412269968084883996694),(344,11585073224685896048666),(345,1080967276340117648),(346,1585320401054597152),(349,282270278373146871828672757766),(351,563013732679770189),(352,12483723443),(353,12081062034),(360,12685099187),(363,7969948287086235893896),(364,6862837357200896548879),(368,113810125045895),(369,14351864145614343323654),(386,4543690600295069816170713054396438),(392,9298240006267967332527),(401,123709756219537),(406,1008875043726172188),(407,68727195181084),(412,1139540460647653546),(413,1085496716772630595),(418,1139514066327568409),(423,1058466873409265803),(429,12685041810),(430,139103993340109),(431,170427658133526),(432,139103321661585),(434,563013182924087338),(435,871585958248666644077842006032),(436,14228750536),(438,139104395993307),(440,1468216364308684806),(442,626470203692409772336616841247),(443,856730678146176996341057290266),(447,16174620825),(453,7674737334260475486223),(454,16175079569),(456,1585320401323098144),(457,132506990485680),(459,128108205826216),(460,1360190453907316778),(462,1135020363647705166),(464,206715971502168),(465,1058448727440834699),(466,6862832853051513225232),(468,57491443542417847953778846112267059206),(471,16980467885),(472,555396320233978627924627152200630601793546),(473,1013430327245922507),(474,1058469622054510795),(475,1085496717511073962),(478,206715971502136),(479,1657386792527724592),(480,1657386792527921232),(481,130305953980587),(482,1711436585126035516),(483,1711436585663037500),(486,123705258926103),(487,196828219367522),(491,8707921672962785812686),(493,626470203065373612714256285838),(494,13624508557),(495,16175046861),(497,6494028612805793497224),(499,87421308977176),(504,102815008694411),(506,1504246261309063238),(507,1504246261309063182),(508,1504246261309030414),(509,2332742053814889271279055465103374),(510,579393721486876025016562384936),(512,76473450479738995382894798),(521,1085491219147604110),(523,1585320401323032608),(534,1657386792259289136),(535,116562259992721),(537,9298244509316563935374),(538,9335106446426121814188),(545,17594266599438),(547,53332488683552),(549,1013431426891784399),(552,3758506006),(554,1522266157712302098),(555,7785349176),(558,72543851193611650849718416),(565,123709823328401),(566,432),(570,420),(571,11745353863),(574,9003002016999626956948),(575,416),(578,128653061865529),(581,428),(587,424),(588,32438948806682),(591,17594266632214),(593,14564294809),(598,123708548259985),(600,940939013525403965817992208413),(601,132505379938511),(603,1135036313412165786),(605,9335133493863080427692),(606,995412625906122888),(607,1558296054712582170),(608,1558295504352788506),(609,113812004266123),(610,1058470171273437386),(613,139103322210513),(624,414381198463688733),(626,481935193277063182),(627,123314123386407213708361757),(629,63229099819046),(631,2515266406971510306941989988876316),(635,63779392733266),(636,139104395944141),(637,106393626514793042782461984),(639,70729023293852647565451346),(640,138553499295962),(641,409845160357371918),(644,32989308665882),(645,8302021237500062253198),(646,10551974491763392094230),(647,1058470167917576331),(648,13892837511),(649,132503232192683),(651,1139543212648317098),(652,129207784169611),(653,166029410254862),(657,9298240006267967348906),(658,940939013525403961419945697309),(659,481918149437308975),(660,436899197002973213),(661,1085491220020134095),(662,139103322185937),(669,24025776169),(670,1013428677575827609),(675,4868357728521495195499576080850976),(676,63229099819055),(677,70727547518295753483665455),(678,11677335566),(679,26391433527334),(683,196825936887846),(690,3221610510),(691,517249969260297448407461202620828797698114),(692,355810211233259542),(693,436899196801646618),(694,113648324914420262663290910),(695,15638003880),(697,72846414644858892733243558),(698,106393072869272050417238048),(700,13873032509602518220856),(701,63225945612314),(702,58830449360938),(706,9297870661063897899023),(715,1058460275534078091),(716,508963937799495697),(718,277331515939597768003812868140),(719,61147003104703472063191119724500549698),(720,6980042808),(722,76473450479738995181469876),(723,76170997623352613364146330),(724,1139539912234213546),(725,1008926175781429306),(726,1085495068377948360),(727,14020088505352482938909),(728,114861530230040104836759632),(729,1080994218401956027),(730,62266542610543404246097942),(731,1135037413930541228),(732,623994324019996184319509495980),(734,59485244993561353276846722995544752200),(735,1008926723725729888),(737,3154460686),(738,7464550728467797728579036809797680),(739,8265123213309704355872),(740,50583642456090),(741,8855148785699662454826),(742,17044175241230),(750,7343088965789655503642497999257626),(753,63779392602162),(759,1666400589322141749),(760,911196410293036462894704099358),(761,911200040096166688525549699102),(763,8080511661237051899962),(764,3221610538),(765,16443482301),(768,102815746965650),(770,9298086833844199817248),(771,8855364980473217122336),(772,98416962232458),(773,9298240006262598221958),(775,4612212999513684181024),(776,931042135330205494972193898544),(777,886456349665575017098789642282),(778,7785349145),(780,8276094665860160089353458796740640),(781,76170591758938245439946782),(782,8154442781860312883387),(784,76471494895121470444929056),(786,70730425516595134570651674),(789,827020116169976890161529176111),(790,436899746691670033),(791,119311240405195),(792,12550791327),(793,8634058125026035843231),(795,9298244509315087335593),(796,1135030261601239129),(797,4027015194),(798,170426852646934),(799,14499438098204019736582),(800,4612167953620597448730),(801,499769),(802,14315123789751604543522),(803,8634004031248475471914),(804,14942159955973048975366),(805,15089733908562725388294),(806,15089887040847405711394),(808,8633913959253377761318),(809,1819518574713471015),(810,896339316432751875460639875102),(811,3547451),(812,138554573168849),(813,1058459725644046478),(814,1612351896101412902),(816,108207494769468566795665455),(817,72543814246066556087255072),(818,1360145915297792047),(820,11142315338119445266446),(821,1053929181337624609),(822,3514649),(823,932341891634348167),(825,517972784979501082),(826,1008875042450677819),(827,1711498163213279348),(828,94015425626186),(829,563013181849952285),(830,3514655),(831,68725986779165),(832,9298244509318241714379),(833,52174349017582079009859655311515041832),(834,15101141137),(835,995412627986522262),(836,990912328437547147),(837,1085497267669663952),(838,247605539200129040543652315146),(839,121508719468659),(840,1135039063265091786),(842,196819158614063),(843,563003285842821152),(844,932356186829086879),(845,132505983885488),(846,8265123232000596459552),(847,3547439),(849,139103322103961),(850,85219869163579),(852,684627416971264024),(853,9596960815),(855,3547447),(856,72846488503903778604712080),(857,932332543839166510),(858,139103322177743),(859,1008926169741352987),(861,547234787217611050929297162374),(863,123709823770777),(864,711649014735487006),(865,14647165200672710262850),(866,132506252435609),(867,139103322218696),(868,1139543212648005807),(869,1080944184179867760),(870,9335038905078041362574),(871,15052993570294320398402),(872,1053922586415644778),(874,1139531116140675211),(876,716154810164428846),(877,117581687070618017579352148),(878,4243016875171815571478),(879,945868085222645907),(880,3514703),(881,12550660142),(883,113810125037703),(886,138550948790424),(887,5132043909255082116276532102381706),(888,1008893737839968352),(889,3514715),(890,1139539913442230472),(891,15101272268),(893,1711436585595797564),(894,113812004135051),(895,1139513522478481561),(896,132506252378321),(897,981868291314892833),(898,86871619608606),(899,3449191),(900,139100771729578),(901,96218677174414),(902,11812544679),(903,16175079644),(904,3416427),(905,14832836817),(906,98968060395688),(907,1139531116342493384),(908,1139531116342476954),(909,563003285842886688),(911,68010047157495888950247560),(912,98967926202503),(913,3481969),(914,3481963),(915,123709286916241),(916,103915594293390),(917,1085491220020134100),(918,6899879516919020281999),(920,71032730812568866141888670),(921,113810125013137),(922,810744701695393960),(923,851282595832750239),(924,98967926202510),(925,8043591158639566766235),(926,9298240005718076661856),(928,68727195009084),(929,98967590625448),(930,129207784136843),(931,8855419053355559501905),(932,129207717552345),(933,11745435801),(934,11812544649),(935,1085484072322023622),(936,9298244509316631060680),(937,123709890977992),(938,9298244509316631068872),(943,139103322104012),(944,132505044336841),(950,8892389088408227872910),(953,810744151738220686),(955,8043622688235273388190),(958,123709555286161),(959,139103322177681),(961,139104395993304),(963,8043622683836958359705),(966,15101198540),(969,132506923262127),(973,12617941163),(974,10671497351),(976,8892344070006086434985),(978,139103322210523),(981,9335137992516986101964),(984,101716369547399),(987,139103322202265),(988,1139543212648112304),(990,1085496718383653081),(995,1085466478256726191),(998,1058466322848104590),(1000,111611101716619),(1001,8301845566324644954248),(1003,139104597278907),(1005,102816149790873),(1006,1013430876934668495),(1008,34714767393885933500583382057903757640672481845282),(1009,12617932971),(1010,132506252435660),(1012,132506252443801),(1014,16980517089),(1015,1139543212648005808),(1016,8633918497494601515146),(1018,123709018439833),(1019,113812742332555),(1021,8855364983771751915550),(1022,1085491220020060364),(1025,1425447),(1026,7969844721339317035158),(1027,12765583798204147130397),(1029,1053944579198673068),(1073,1139539913442296025),(1080,6125842350033990642884361899597862),(1081,24025825315),(1083,113813011112078),(1086,1080987066072694873),(1092,101716638105752),(1093,5387097863744825597983),(1094,508960089508675609),(1095,206715971575896),(1100,1053958323832209555),(1104,96217938993297),(1105,563013181447299101),(1106,8855148803293056737310),(1107,594245071879327059109264850984),(1108,3481959),(1111,972892978300444807),(1112,1058466322848465038),(1116,96218677321870),(1117,3547423),(1118,1058448728514674830),(1119,166029477404714),(1120,14020088509751603503133),(1121,11585266897062529032242),(1122,1080983764853334109),(1123,14020088509750865256508),(1129,1414193508939948058),(1131,563012083009585200),(1132,8892384605702140330191),(1137,93469629595694),(1139,1139543212648317130),(1142,132506252411087),(1143,10671571097),(1144,10671562894),(1146,113811198828698),(1147,1013397337601638536),(1148,856730678146176996343339253852),(1149,3514721),(1150,132506252411081),(1152,3449143),(1154,3416379),(1156,981864992377716826),(1157,1134987379708313724),(1158,1008886590141939808),(1159,837749804301860922),(1160,1135011022429913265),(1161,138550948855988),(1162,14020088508102268911676),(1164,1058466322848145543),(1165,15101296793),(1166,1058448728716075162),(1169,1482928),(1170,16980345005),(1173,3481903),(1174,67705712620638843091812430),(1175,972892978904481927),(1178,129207784259693),(1179,170428060786710),(1182,309519165997612314212440637474),(1187,16979976365),(1189,3416445),(1191,1058469622188753101),(1192,14315123807345938333762),(1195,1135006073687965820),(1196,262466865186225991416331452422),(1198,96217939001483),(1199,87421510426771),(1200,102815008759955),(1201,227),(1203,139100771729562),(1204,114363102478537),(1205,842260551895662682),(1207,1080987069696835665),(1208,9335137998013403193519),(1209,932341340804694166),(1210,132503769120943),(1213,1134993975368638494),(1214,14698143891),(1215,3416411),(1217,827016490425324027076103684110),(1218,114363102470286),(1220,16980517037),(1221,121508115685522),(1222,15100879001),(1223,896344759624742151614636867626),(1224,995414278193504406),(1226,196820165247014),(1227,87421510377614),(1229,927821796849270862),(1230,1053929181941620766),(1232,1053965465825337440),(1233,16443408563),(1235,76171181784504590567866398),(1236,986391134678106271),(1238,132506990280872),(1241,138553499271261),(1242,129206173802669),(1244,1053941280395296874),(1245,8855279415932480438384),(1246,842269349062525062),(1248,4868055632764935815341953088061480),(1250,132506990543048),(1254,3449203),(1255,6899911030021515526280),(1256,102815747006618),(1257,8634058125027579117706),(1258,87421510336535),(1260,132502963200105),(1261,1139543212647989422),(1262,911200040096166680829572685872),(1265,114363101986951),(1266,8634058125023820988551),(1267,8634062630277010899082),(1268,563003285641101341),(1269,1630414672786972770),(1270,986402131404865678),(1272,1135039609732268201),(1273,12550660243),(1275,123153691877472),(1276,1666400589322010674),(1278,8265127720761850642528),(1279,990912328639144083),(1280,1085497267669557417),(1283,8633913992245169733770),(1284,8634062628074497925258),(1285,3416435),(1287,113813010628743),(1289,927840490828922958),(1290,8634058098081557733406),(1291,1135011022429954220),(1293,986402131606364295),(1295,1135037413930401964),(1296,68727194976312),(1297,981886983951605787),(1298,102816753819802),(1306,12617941144),(1307,131957099675753),(1309,1507389),(1310,87421510361227),(1311,563012083009781840),(1313,2170465435547780508135207559380998),(1314,123615100291544634567647238),(1315,15101264077),(1317,990912328639144095),(1318,113811198828691),(1322,94018915745931),(1323,120407194738827),(1325,6862977012776253407290),(1327,120410080764051),(1328,139100771664026),(1329,1053962723153666195),(1330,12617949363),(1333,1288046537804562457),(1334,1058466322915647686),(1337,120410617782426),(1339,123709823754385),(1340,10552519497137359413262),(1343,8634067138824709456076),(1345,13356005721448725102666),(1347,10552519497137359413270),(1348,4612194984014454849553),(1349,9298244509318241820880),(1352,86871620321313),(1353,1135036311264419982),(1354,102816485294234),(1355,12765709902292852490266),(1358,1139539913509396685),(1359,1139539913509298381),(1361,13577312604388730871887),(1363,1585320400450560032),(1364,12349415569),(1365,53332220182560),(1366,7583957040),(1367,1058449279075868826),(1368,15772237994),(1370,139104060408020),(1372,53332488618016),(1373,28455182449),(1375,114363102478471),(1376,8634058125577939419334),(1377,1441849),(1378,563012083009732650),(1380,1085495067505197165),(1381,238047623168022),(1382,130307229155533),(1383,196820165476422),(1385,12765561280205473407007),(1388,8707921672962785788108),(1389,1630361895557636173),(1390,15101239504),(1391,114363102224523),(1392,10671538315),(1393,10551893412126692425745),(1395,9335133493865228083380),(1397,563003285909995552),(1398,96218677100678),(1399,139102986330258),(1400,119859250946183),(1405,1441853),(1406,499761),(1407,120960977551507),(1409,1540153),(1415,9298240006267967611082),(1416,76171182131347190535807180),(1417,12617908281),(1423,1080950782188978209),(1424,129205167038618),(1425,995415378242396298),(1426,2535581007851665260734022372622370),(1427,120411087610010),(1428,1855545175863656528),(1429,8782877617357913024862267493269518),(1431,16174768301),(1433,111225787599529900205940815),(1435,138554571948088),(1436,1139543212648267957),(1437,132506990485703),(1443,102816149790893),(1445,7584022584),(1446,8670987648019868237962),(1447,123709823770769),(1449,103366643843242),(1452,1085496717980950733),(1453,11812544665),(1454,16174743697),(1455,14020660522980513513532),(1456,196828218310694),(1457,5801308950768048777645503533146144),(1458,132502963167313),(1459,1135030266030194748),(1462,9335137998015013798062),(1463,132503702012077),(1464,12987070831177165439005),(1465,113810125045905),(1468,8670987639222433071242),(1469,11342651537),(1470,12617949337),(1471,932341891634348177),(1475,103366643761299),(1476,30226244894692669781499910),(1477,86447494243330725455560751),(1478,86871083065377),(1479,114363102011527),(1481,1666395641519816763),(1482,16443138194),(1483,103366643671194),(1485,98416425255046),(1486,8633913992244431536262),(1487,102816082509963),(1488,788210208669253766),(1489,12416508038),(1490,833262699832000646),(1492,1135039063399309484),(1495,508960090113040416),(1497,1058470171944542378),(1498,8855274904080005603375),(1499,96768433111086),(1500,1396179110363332646),(1501,29922832695026112912244742),(1504,76171182131347188388020378),(1507,128104917229738),(1509,1666395641519890482),(1510,129207784546474),(1511,711647911263723535),(1512,927828394320977935),(1514,10551893412126692392977),(1516,1080966175754420251),(1517,1008859097048801307),(1519,1085496717980688557),(1521,12322934001327489499150),(1522,163425616307353245215308726278),(1528,837768498281513018),(1529,96217938968711),(1530,96217938993287),(1531,120407194804371),(1532,96768768688296),(1536,14832787611),(1537,810742502202261534),(1538,9298244509318241452204),(1539,986407078938722451),(1540,102816753819818),(1541,101716571013289),(1542,139100771688618),(1543,76473413374560222181712043),(1545,1139539913509036205),(1546,842269349196808334),(1547,1058465773025312906),(1548,138553095626845),(1549,8264857502583775559738),(1550,132506923172013),(1552,83569393999900),(1555,1008908577354244154),(1557,833262699832230047),(1560,1135009372759785644),(1561,837701418742915089),(1562,788217355763310608),(1564,7637740263871517638790),(1565,138548129734672),(1566,76171182126798502743130160),(1567,10551803340134145040398),(1569,1135030815786991828),(1570,842257802512687243),(1571,9335151511563211866284),(1572,1139542659670909103),(1573,12550865077),(1574,6789199049178161004692),(1576,71032730812578761746538634),(1580,138553566380233),(1581,103365838463119),(1586,623994626140594960057253593254),(1590,932325396946477086),(1591,12987016787981905813536),(1592,8633913992795529773222),(1593,1053944579802652841),(1595,139100771778736),(1601,12765628834750780792858),(1602,13355929156955920621615),(1603,9298167939323516395550),(1604,139100838273117),(1605,1058466322915647630),(1607,711652310518538270),(1608,1080981022584717456),(1611,557138306461838821665126088838),(1612,132506252288153),(1613,1085466478122352670),(1614,8892344068353730928655),(1615,8634058125027780444298),(1618,134704805863570),(1621,13356040359),(1622,87421443252359),(1625,1135030262003892257),(1626,91819892392071),(1627,87421509361679),(1628,1612351895698735142),(1632,1008893188150403103),(1634,130305752514731),(1635,9298244509314483323048),(1636,96768767614991),(1641,114852565058373786857340957),(1644,96217938968721),(1646,139104395993293),(1647,9298240006267967209642),(1651,117111814414470),(1653,842269348190101534),(1654,128103306305670),(1657,103366643605651),(1660,1135006073687965813),(1661,124806650757288),(1663,138554572185712),(1665,8043694750228364476574),(1667,1139511871398879262),(1668,139104060145844),(1670,9298240006267967250602),(1671,8855148803289835233310),(1672,8080516174183870578843),(1673,1008910232930467870),(1674,123709555024025),(1675,1396179110363332630),(1676,139104597409979),(1680,10551749296938616569873),(1683,8265123210014256840797),(1684,1008905284121591904),(1685,5387097863744826122273),(1687,12617932946),(1688,70729023428980979902242951),(1690,7600810746377189580938),(1693,1085495067438088337),(1694,1085497266461343889),(1695,1058466323049865370),(1696,8264974609920868843616),(1697,10671571079),(1701,109412398870107956040917039),(1702,12617900177),(1703,12617883793),(1704,14161445043),(1705,12987016787981905428497),(1706,122408351372412926619615298),(1708,123315045737123898500644930),(1709,1058470171944280203),(1710,1842027227001487394),(1713,12765583798203610259485),(1715,1058466873409659027),(1716,1058466322915647623),(1717,1085487920612253835),(1718,14351864145615215845386),(1719,8744815151213861757070),(1722,123709555335313),(1728,132503299317935),(1729,103365905555609),(1733,9335137971074227364009),(1734,206715971575864),(1737,132506722099345),(1738,170427658133545),(1739,767614100101202774585883484187),(1742,122406174417886809864421391),(1744,1012721392766666868564733173774),(1745,1085495068646301872),(1747,1504313881341321230),(1748,1058466322848489614),(1749,11585037196439035723823),(1752,139102919499930),(1753,123155906691105),(1754,932341341542989959),(1756,128102769434758),(1760,9335061411529963667552),(1762,1080983764852793371),(1764,563003285104230429),(1766,932341340804694163),(1768,111230030823565154772009007),(1771,68727195140188),(1772,98967590600732),(1773,1080962878159519856),(1775,9298212975316300472413),(1777,16175136941),(1778,9335133493863080468652),(1779,981868287690530839),(1780,837722860897443871),(1781,1612351895698735151),(1784,7600896314764337471503),(1785,1139544862251368629),(1786,8855419042361449373723),(1788,16980025497),(1789,1080963428250927248),(1792,12550774929),(1793,981883686357368922),(1794,927825092632322126),(1796,1000289707918863523600560095266),(1797,16979959953),(1799,1134990677303369817),(1800,837753100084912186),(1801,12617998506),(1802,747788327321254800621033611302),(1803,9298240005716868702286),(1804,981886983751221391),(1805,981886981737521210),(1810,8855446057364291846193),(1813,7464550728467797728603775821422622),(1814,13651725653608265285682),(1815,1062978719843836079),(1816,1693422187086487608),(1817,8670987639219748421766),(1818,7600842272124739649670),(1819,2150183032896596138257680794451978),(1821,1134993975837728793),(1822,886396503889432470876431417416),(1830,12349464721),(1831,1837511533753065478),(1832,76170370064718250629636177),(1833,11585118260681968443421),(1836,8633913992243559088167),(1837,119857371111451),(1838,104576031414278396255363101),(1840,76171182131347190535807123),(1841,842260551895662620),(1843,8892384605701536342214),(1847,856725236946700783730016108570),(1848,13355960682152842616874),(1849,1058456975590146186),(1852,1396217599444803643),(1855,103365435662481),(1857,8634062602235907547242),(1862,96768768434215),(1865,11745468558),(1866,120960977428627),(1874,8855364983772758269967),(1877,8855274878243026100282),(1878,87421443186823),(1880,139103993340123),(1883,1008893188150403102),(1884,1013431425616298014),(1885,103912238375004),(1890,12322906976431257542670),(1891,62266321312731443424788495),(1896,1630361895557537869),(1899,1612351896101412911),(1900,10671562767),(1904,8855148803294063091727),(1906,1058466322848080019),(1907,1932094823784333338)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521993 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcec01381ff1019 0x22a424b4027804a 0x1fe40f0855903a3 0xd5c1a8802703ff) (w 0x162c14b85d2804f 0x1c942a985770ab6 0xd4423a84970e0e 0x9c413835706a6)) (q (w 0x9e1ab835103fe 0xd5c1a881d1159d 0x62a013c0271052 0x127a0ffc08502a2) (w 0xcee3c487c30202 0x2c441dc84c51ad1 0xd4e4b1852286a3 0x1b321aac3890921))) (q (q (w 0xd5e1dc840d0912 0x5962688aff02c9 0x131645e812703d1 0x14861b484590e2d) (w 0x49c60a8a950ee5 0x10ec5c745ff845a 0x18d624e84468c2f 0x1bcc10681eb097d)) (q (w 0x20f424586250476 0x89a0f5c0250d6e 0x394443641c98392 0x1be415a871b088e) (w 0x29dc37b4227836e 0x79c02a8d6c856b 0x7b4175464f804e 0x90c5f2868d020e)))) (q (q (q (w 0x176c25c857d0aee 0x240423f87110a72 0x5340a884750e0e 0xe041d042eb804e) (w 0x1bb21d0c5630aa6 0x13d43d24553852e 0x10062008b388ac7 0x2ad22edc2310a2d)) (q (w 0x35b412a468d8786 0x111c33e841503fe 0x1b36013848b1556 0x147412a83810219) (w 0x10042d247a5804e 0x169614985d68803 0x945c385390cf1 0x1fe621785968cf3))) (q (q (w 0x1cc75289bb132d 0x213c1b087708fff 0x1f2c58f819f033a 0xbd45dc48018f5e) (w 0x144171864503ba 0x200424f8c3f020e 0xc94194832110da 0x142411d867d1202)) (q (w 0x35c15b848b08ea 0x1f2c09c88590fd6 0x1ebc0b0881b02b2 0x1dc2190c025004e) (w 0x67c0ce884f0646 0x20063d787cb163e 0xb061688a650581 0xb46432839f0cf1))))) (q (q (q (q (w 0x16cc68c886d1d76 0x134c4ff84d514e6 0x3c41908d3f0582 0xf0c68c4679804a) (w 0x1ffc2e143c394c2 0xc4466f8035041a 0x144b18b210786 0x2433c89e709a6)) (q (w 0xb06160832101e2 0x50c3348cb705dd 0xadc3398bd90f5e 0x125c23a892b1202) (w 0x9442c87eb006a 0xc8422d8d3f10ca 0x37321e1c0271036 0x30fa3ffc3c30642))) (q (q (w 0x126433e820d00de 0x1ebc40d82b70916 0x1ffc3e5880117b2 0x1be1e18025000a) (w 0x34fc33c85fb05a1 0xc8422d84d313fe 0x1a3c4ff42d180de 0x259c436802508b6)) (q (w 0x1bc19082d1062e 0x3a5423c89a280df 0xc8418b82c18582 0xc7410685ca85a3) (w 0xf0e03788370642 0xb6c23d896101f5 0xf0c08a8a4b01e6 0x279a079c32105a2)))) (q (q (q (w 0x240798035123a 0xb0422d832100de 0x3ee29c886481e7 0xb0617d82f91bb5) (w 0x1dc401a831f1a99 0x2f6457181e70a12 0x122c33e82b71002 0x3cc40d806f106e)) (q (w 0x1be4be87cb004a 0x1354462891b109d 0xe3c24842d180de 0x42c25388f702d2) (w 0x257c00280ef01c6 0xca40d080248643 0x210c19086a310da 0x26ec40d813900de))) (q (q (w 0xb444af87af000a 0x6ac39987708343 0x38da190c84f0f5e 0x111c02c8217084a) (w 0x170c2e48ab90ad6 0x1cc059803509c2 0x216439988f10ee2 0x206c09c884307d2)) (q (w 0x1ebc03780051376 0x684190884f05a2 0xb02190c95f0216 0xd241a5858704a6) (w 0x358c641839f10ca 0x8ec379831f041a 0x210c012848b0af6 0x144dd881b0272)))))) (q (q (q (q (q (w 0xb444af87af00de 0xc8441b81a1109e 0x78417b8bb88343 0x1abc0d08791006a) (w 0x83411d425388da 0x25cc059813915da 0x454012800504a6 0xd243778a3484a7)) (q (w 0x12c418f820d10da 0x944b1857b0476 0x122c39f86570de6 0x68400481b708da) (w 0x210c3d7814904a6 0x27cc40d425380de 0x371424f425384a6 0xb4603782530f96))) (q (q (w 0xc863e58ea50b99 0xa543ed88a31035 0x129c6ba8321006a 0x6743b8836110da) (w 0x1ebc42182d1163e 0x1bc12987cb1b8a 0x11ac591869085a3 0x190443283610012)) (q (w 0x1ebc421836110da 0xb441e6806f1b8a 0xc8641b82530f96 0x1dc40ce807f0a05) (w 0x1ebc42188370642 0xc8612987cb00de 0x1f2c16883cd0d46 0x3b84281438f84a6)))) (q (q (q (w 0x1f2c3b8819d006a 0x13ac1738e2c8787 0x1cc50589d306d6 0xc44432850308fe) (w 0x210c43688a31036 0x6741e1838f12c6 0x1bc3d788430ee2 0x1f2c16880090642)) (q (w 0x129c1908d7504a6 0x94c3e582d1079a 0x1e3427e853280df 0xc86037886a85a3) (w 0x1b940ff80750851 0x135c12a86c31ada 0x9c521438f804e 0x601380008787))) (q (q (w 0x192a212c0270c91 0x9c2cf4429804e 0x13be01384ee89c3 0x1b3a27ec02712a1) (w 0x9c171459f804e 0x172e013863e85c7 0x24f22fdc0271649 0x9c522463f804e)) (q (w 0x192e0138be48c93 0x4ea33cc0270fc1 0x9c2ce413b804e 0x1a3e0138d548b3b) (w 0xec2348c0271ab1 0x9c6ce43b1804e 0x1b3e0138d6c8d87 0x552273c02709cd))))) (q (q (q (q (w 0x9c2b34155804e 0xaee01382ba8acf 0x24a372c0271b41 0x9c30c4093804e) (w 0xfee01383fa8c33 0x3aa03bc02700ed 0x9c12a40eb804e 0x976013825c84ab)) (q (w 0x50a141c0270505 0x1abc1764027804e 0x33020a1c1e108da 0x5f451146ef82fa) (w 0x1bbe3778eb68fc3 0x31c23ffc1cd10c5 0x18345af48099a62 0x169e60985a6901b))) (q (q (w 0x303a152c3370549 0x16ec4ee4817866e 0x16d60be85b4903b 0x2e72410c40f11ad) (w 0x130c4b189ed00e2 0x2ae05583bb0006 0x36ca411c3bb13d9 0x209641180a90132)) (q (w 0x112c27987f51521 0x14cc22c816a89e7 0xeec41284f3099a 0x133641180a90132) (w 0x1a243a9844b12d1 0x18042a344f38776 0x243a78405081e 0x1c422c80630132)))) (q (q (q (w 0xeec26884d512c6 0xd441184cd09e6 0xeec26984890156 0x26631b89f080e3) (w 0x1c403383bb1561 0x1e5c6e487ce899b 0x15243b744f38f86 0x122c33e84f31a42)) (q (w 0x12cc01284590e2e 0x21dc204836b081e 0x35ac20684131b66 0x57403081390776) (w 0x2ac01a84cd00e2 0x1dbc33987628777 0xd4245867d1a42 0x157c72784ea8a8f))) (q (q (w 0x1f5433081e10852 0x21a22a4c6731036 0x1eb415b8e530daa 0x4c08285491032) (w 0x19f432b87070316 0x122c2368475093e 0x4e402683e9004a 0xeec055803500c2)) (q (w 0x18de0388163099a 0x1eec344c6730049 0xbba3a7c7c90dab 0x2240f085490572) (w 0x1abc36e85cd1032 0x208e23a870708da 0x1eb413f82b10505 0x15943f388551032))))))) (q (q (q (q (q (q (w 0x41408381830a92 0x1a7c32b87071046 0x2004012846d08ea 0x13341dd874f0c6e) (w 0x2ac01a804d07d2 0x1c40ae81630272 0x1c46b38e3280e3 0x2ae57f8071037a)) (q (w 0x192a0b1c2e309f9 0x74465c41838486 0x14c4225853483a3 0xa0e06a853284ff) (w 0xf5a1ddcd0d04e5 0xf121ebc4370b9e 0x1e12124c3270492 0x81c17e432785ee))) (q (q (w 0xbf61a689230bae 0x2aa1e2c2e30c89 0xbf2266cd690772 0x32d461c42fd852e) (w 0x18de03b82508a93 0x39323a7cb7d0f35 0x62a400c295174a 0xc7c62d48238272)) (q (w 0xadc09c8303032a 0xfea412c20d0476 0x58a0e8c1d104c2 0xf24029844f0936) (w 0x2b4c4038391082e 0x19f437988fb0316 0x75c174416389ba 0x8341a3827305e2)))) (q (q (q (w 0x1ae44698309063e 0x10a2130c2b70d5a 0x4c229859f075a 0x127c2e4856b097e) (w 0x122c37981410a06 0xfdc1e58ab88613 0xeb624586e10822 0xea60c5808b0751)) (q (w 0xf264c1874707f1 0x127c0c5838f0751 0xe041718254871f 0x12d41fa83f7002e) (w 0xe3a1d4c1ff029a 0x19f420884150832 0x2d4a1c7c48b0de6 0x37a43dd43cb8f36))) (q (q (w 0xfde15386ec87eb 0xf1220ac5e90c29 0x15ec11d823f042a 0x64c0508139006a) (w 0x40c07f81ef032e 0x1e7c68b8bb901fa 0x179c2f6811f0fae 0x115c2d087b30d5e)) (q (w 0x1ea417b8a2108da 0x940d68c210f32 0xbba0d1c1a90346 0x47615b8bb9023a) (w 0x11420d4ce4d0069 0x7be15b857b0c86 0x47635781e10239 0x68c28a812b0359))))) (q (q (q (q (w 0x306c51e890c8257 0x68e3ce82ff13e6 0x1e9c0d6c3290c75 0x92194c8130d6e) (w 0x4ac40986b7060a 0x1da40e58049052a 0x4ac14087a7034e 0xd2c6a08348860b)) (q (w 0xc1419488531c16 0x1740d185bf0f3a 0x2540cb80fd032a 0xa043d381a70ed2) (w 0xcf442943058256 0xa8414d8d290652 0xca406580488653 0x2540ca805d060a))) (q (q (w 0x1da40d185bf0f3a 0x4ac14087a7034e 0x15ec0ba81ea8093 0x1243788733004a) (w 0x16fc0d188130d6e 0xa043d381a70ed2 0xec15a40498256 0x1514322403b8efe)) (q (w 0x83c10a85e105c6 0x207a065c1b1056e 0x2eec0654175882a 0x5d410782150197) (w 0x99c13481df03b2 0x94249869f139a 0x14d42368475058a 0xa8414d80c9001a)))) (q (q (q (w 0x35c01d86ed04f6 0x326074816d00e6 0x17dc012811d08d9 0x12409582810192) (w 0xbdc22840c98f3a 0x243c01280d7856e 0x3240c980fd022a 0x3263ce812b0502)) (q (w 0x57c4d486090325 0x27cc0dc89d0823b 0x138c3a041758f3a 0xc5418f80250347) (w 0x47448487091216 0x5d473189f30372 0xb3c38a41d98f3a 0xc341a583490542))) (q (q (w 0x324700817503b2 0x16c455888188193 0x206c40f871d0e7e 0x135401281ef036e) (w 0x111421f86f70a62 0x316407e80cd081e 0x4e40ad806700ba 0x295c51e803b032e)) (q (w 0x12406487d1012a 0x256619876280bb 0x254064c1ef0049 0x4e4030819701fa) (w 0x33602e812b0502 0x2520bac24b08a1 0x4ac140802501ae 0x3340c980fd00ba)))))) (q (q (q (q (q (w 0x16b41518396819b 0x23b4387807b094a 0x69c3d740d7886e 0x92c5a541d98ee2) (w 0x74a0efc5350926 0x9fc07486ed00e6 0x5ac21584a10ebe 0x1aac07441df83be)) (q (w 0x7ae0b584a104fe 0x6ca125c2f71695 0x7640ef828503d6 0x124095828101ae) (w 0x920d9c0cd00ba 0xa142b241df865e 0x1743d187590102 0x3443ba40818366))) (q (q (w 0x14c426a80250252 0x1bb46fd891083d7 0x149c3b742858566 0xa1401282b706ba) (w 0x7ac37b82b3063e 0x96c2dd8081034e 0xa0402e80950092 0xf944e240818256)) (q (w 0x7ae25286f70e26 0x3a405c8af11a85 0x1c3c0f58a470fca 0xa040d9808103b2) (w 0x17412d80490256 0x69c3d94081819a 0x138c19740cd8eea 0x1c0c01280e98e82)))) (q (q (q (w 0xcdc06681d9063e 0x174040825b0566 0x4720d9c12b0502 0x31140af8d430372) (w 0x4764f9815f032a 0xc4c18f87410199 0x135403184510556 0x1c3c012819501fa)) (q (w 0x1bf40ad8e350fda 0x18e17b825b0006 0x7ae6a180b90329 0xa424884931441) (w 0x64612d80b90322 0x45c00781a71cc5 0x30040668191032e 0xbdc4f9825b03d6))) (q (q (w 0x35c3f6870f004a 0x4ac14081b300c6 0x124040811d00ba 0x764068832e80bb) (w 0x47c06686ed052e 0xd43188095004a 0x1354095828100ba 0xcba031c0490a62)) (q (w 0x9438180819146 0xbf406681cd03b2 0x18c404a82d10a66 0xd4031812b0502) (w 0x65a08ec04900ba 0x15ea08fc063090e 0x179c0128629063e 0x3f468b41918c2a))))) (q (q (q (q (w 0x4e43578193004a 0xbdc249819108da 0x1dbc0d387ac8323 0x9ec13788d70b0e) (w 0x47c0c880cd0dda 0x1c4c31783e103b2 0x1bdc08e840f087a 0xa0404a80630942)) (q (w 0xd431880490256 0x93413a406380ba 0xa54050803b142e 0x18c40318e4d1a9a) (w 0x126024805d006a 0x2c7a02ec2950dd9 0x81c0fd8c6503be 0x33ac700819b1bb2))) (q (q (w 0x4ac1408e3b00ba 0x353416a82950092 0x124548803b1c9a 0x702031c0490dde) (w 0x2b2c23640958d86 0x4040a140cd83c2 0x18c01a812b0502 0x1bdc75c8a7680c7)) (q (w 0x1df475c411d894a 0x18c08ec11d0a62 0x14c2031c0490dde 0xbdc031411f856a) (w 0x1b4a031c12b0502 0x18c548412b8b96 0xcbc3d740498092 0x2df41e540638f66)))) (q (q (q (w 0x1d043b18143863e 0x6460ce877501a2 0x3443a081430f75 0x135403181910f9e) (w 0x1242538531008a 0xc0058c968287 0xdec36f888a8323 0x1ec408981328337)) (q (w 0x15bc6f181910336 0x326475c8a471a2a 0x1c0423d846f01ae 0x129c29885350286) (w 0x1732089c0250092 0x15e20a1c6dd1be2 0x17a4068813105e2 0x1cbc031814301fa))) (q (q (w 0x122c37988f9036e 0x36c50b40d18fc2 0xd47268d4d052a 0x1e1a068cd7501a2) (w 0x196456c80d11c02 0x1c9c23d896316f6 0x14c426a8a470646 0x14d42228d75023a)) (q (w 0x114068c4a7004a 0x129c08980250a62 0x67c69440458092 0x1d0206dcdd91806) (w 0x353c06d41138656 0x50e02280491cfe 0x3804659867f07e9 0x12417d80db1c16)))))))) (q (q (q (q (q (q (q (w 0x6463cb80450f86 0x66e0c8829b0699 0x1146898d070681 0x6460c8819b0286) (w 0x11406d8b7b0091 0x66e335884c81b7 0x1abc13981d705dd 0x1424236803502fe)) (q (w 0x1e643d482b704ba 0x204a0bfc19f07ea 0x5fc0cec7a703b6 0x369c4da417f8336) (w 0x15ec24581810dc2 0x6740cf83f50f46 0x34f40bf85d5081e 0xcd414d8191063e))) (q (q (w 0x1146598257049a 0x5fe0a180db067e 0xcfc0c8819f00c5 0x6740bf814301b6) (w 0xc7c02280db066a 0x36e01281910286 0x12406d82f916b9 0x1f2c0cf87ae8287)) (q (w 0xcb4012417f909e 0x5fc06d833d1966 0xd240cf80450286 0x5fe02480db05f2) (w 0x60602483750049 0x4fc0c081ad1965 0x50c0bf87a71026 0x19fc3e14143808a)))) (q (q (q (w 0x341c659417f808a 0x50c3cb87bb02fe 0x11402480db05f2 0x12406d82f91896) (w 0x15ea022c0451b66 0x243c06dc56515fa 0xd40dc82c30e12 0x2d6c17d8c4c8287)) (q (w 0x50a0bfc0e3001a 0x23c403080730dce 0x1a0a1c8ef0272 0x50c05c87b1007a) (w 0x23c4030811102fe 0x4a4492803d91de 0x9402480451bf2 0x34ac2b189fc8173))) (q (q (w 0x251c5fa817f02da 0x18408880b90c62 0x1146fc88ef11e2 0x36c01240b98092) (w 0x382c01a817f121e 0x2e466c879d0402 0x18403981111bf2 0x114477813911e2)) (q (w 0x78470a40b98092 0x12a475680c481b7 0xd2416d8131025a 0x11408888f11246) (w 0x31602482f90396 0x159401a86311225 0x23c4039834d04f6 0x124c298890c8253))))) (q (q (q (q (w 0x1d0451084d50a3e 0x26e20a1c2f1063e 0xeec4cd82c11512 0x1acc1448297186a) (w 0xd2c13d8565006a 0x1cc0dc890b0286 0x15320a1c2fb03d2 0x6061a5827b0512)) (q (w 0x207c70d829f1031 0x6840db857b0e7e 0x95c12689ad0b06 0x340c0831f0686) (w 0x258c0a189f312fa 0x4e4478806100e6 0x31409482fb11de 0x12402280b9004a))) (q (q (w 0x26b42bd857880c3 0xbc418f834304ae 0x17a40db872f0302 0x4a6489813900e6) (w 0x1dd442981ab0f65 0x743e9879d0172 0x44406288f100c2 0x50e024804511de)) (q (w 0xf2a0c0c7370f35 0x2bc44e787b1066a 0x74002811111de 0x4a43d8419191e2) (w 0x23bc0af891305f6 0x1840a1819111e2 0x11405c8025018a 0xc5a640458092)))) (q (q (q (w 0x1862b687ca8093 0x2e60de81b91699 0x1b2a062ce5b0af5 0x9c401a412980de) (w 0x64605280348287 0x167a0cdc1390475 0xdec4c8419d8c9a 0x2c55489b88343)) (q (w 0x2ae2005cdf91c16 0x69e42084dd008a 0x32b44b083f10da1 0x9242ce85ae8357) (w 0x2c05a88690832 0x52426e8855009a 0x3a0c42081ab1032 0x38c02081688017))) (q (q (w 0x1b4408587330326 0x15ac22684610016 0x1bcc4828d63100e 0x6dc245847f0e7e) (w 0x32b402281a7070a 0x6ac40c81490926 0x111c3d68e831082 0x3a0c42087ad09ba)) (q (w 0x26244dc400b808a 0x1b42020c37f1bf2 0x1046ef8bf700e2 0x109c41a88650dce) (w 0x11455584470836 0x372205ac00b0ede 0x95c3d685d5081e 0x114491834b1372)))))) (q (q (q (q (q (w 0x38e020886906fe 0x162c0878db90ba1 0x16bc0988137081e 0x1eb416d8dc909da) (w 0xa744dc82f90692 0xdfc005804501c6 0x6dc39f804110d2 0x166c6ae83bc8083)) (q (w 0x13841e0860f0d22 0x21543f38a370936 0x354c2338865008a 0x124c0208865084e) (w 0x2d437c871d0e5e 0x2c3b78045036e 0x57c0d387ac8083 0x43c02088190326))) (q (q (w 0x1dbc37388350836 0x56c477400b8016 0x206400589610da2 0x365410f400b8082) (w 0x1b3c21286450d26 0x15ec1588051064a 0x4fc08381050476 0x10615b850d187e)) (q (w 0xff431f82f50779 0x13b424d84950ace 0x17a44f48dc91182 0x1cbc02288550fce) (w 0x13b408981b70e7e 0xd1a05ac8690f5a 0x93c37f84bb0a26 0x37e419b8d0916a6)))) (q (q (q (w 0x1f9c3d680411032 0x2c3e4804510aa 0x11b432b86af1176 0xbba005c025016a) (w 0x110c35780731cb2 0x12743c7404188da 0x109c55540b58016 0xa5c14a88650ede)) (q (w 0x2d942d040e3808a 0x38c5a588651556 0x2c3c782f7008a 0x85418340b5816a) (w 0xd1440c831f028e 0x21a448284290fae 0xe1c2f384d509ce 0x168422389e908fe))) (q (q (w 0x21543f38aab0c2a 0xbdc05a8035008a 0x3fc08187ad093a 0x1e3a05ac00b0f1e) (w 0x38e022800b0c6a 0x48c0b7817711a5 0x1ab4353866d120a 0xcdc1a240ff9a2e)) (q (w 0x13b443480ff1032 0x1eb405a802501c6 0x2c3c782f7093a 0x53424f400b808a) (w 0x5400b84ea816b 0x15402b857c81c7 0x40e111803481ff 0xd2085c1270069))))) (q (q (q (q (w 0xa240e441138bfe 0x49e18f86a48247 0x2aaa098c28d168d 0x6bc13541378846) (w 0x9d401a41478362 0x53636786448293 0x5be20884e9082d 0xda406084710e31)) (q (w 0x30627c87ef0f72 0x5de10f84250d25 0x204c40d84191571 0x150c55141a7901e) (w 0x125430c41ab8a82 0x6b60b78aa70b3e 0xbba0d7c1070319 0x189441e41b38602))) (q (q (w 0x1f842d584be8393 0x1d8429041cd9022 0x125424d84e083b3 0x69c5d781db8e3a) (w 0x203c20c8815036e 0x125427041a79036 0x10645d78c6f154e 0x12542b341ab8356)) (q (w 0x136c34b871b154e 0x207c408880f0bd2 0x6dc39f86f9102a 0x125424d856683bf) (w 0x1cfc26d86970e36 0x1eac53f41eb836e 0xf0210fc4f909ea 0xd2111ced10b1e)))) (q (q (q (w 0xea4637424984ee 0x12cc20542578832 0x10bc4c2836884bb 0xa1636387dc84e3) (w 0x104a146c40f0999 0xa7621b84330ea2 0x6dc5d781db1571 0xd641e884e083b7)) (q (w 0x1fac42c838e8563 0xad63a38df5106e 0xb064088697103d 0x6ba17eceab101d) (w 0x7fc171408b8116 0x19f43d2836f0136 0x2aac0868ab9074e 0x203c17e88190916))) (q (q (w 0x1fca04dc8150faa 0x6c40da87e7158a 0x14c43be8752821b 0x20d429287a2835f) (w 0x7fe04b8034836b 0x6d2180c24d18e1 0x6d64a5897f120a 0x3565a7843901a9)) (q (w 0x245440f4305814a 0xc36005884c860f 0xadc33981e11b2d 0x1a7c23a8901042e) (w 0xc96186831388da 0x78413d8b1305d9 0xc9401243298cca 0x15745994325806a))))))) (q (q (q (q (q (q (w 0x178423284548657 0xcbe29c832d8bca 0x41c19fc6490dd6 0x52c0a98475139a) (w 0x9421a0c10d056e 0x178432985910426 0xbbc00a84250a72 0x4341a084431a2e)) (q (w 0x53c23a89cd1202 0xadc71682b70296 0xc340128475139a 0x4374832e802b) (w 0xadc11d81b10436 0x11d44e684af004a 0xb3429d86448427 0x86c2f086cf0a8a))) (q (q (w 0xadc11d8539047e 0x11d44e687070af6 0xc340868025093e 0x103c20482b4821b) (w 0x2a5c34b839f004a 0x84c086886d1086 0x62c082810700e6 0x25c1868015093e)) (q (w 0x122c379867d064a 0x31bc1e985bc802b 0xe7c26a85771572 0x1c6426984cf06fa) (w 0x1784226854508ca 0x1be415b85390bca 0x11d44e68707036e 0x4e4012847f0e22)))) (q (q (q (w 0x4363f0817d17b2 0x1ba419881630659 0x42a282cd0d7a 0x6c410d85e10d9e) (w 0xadc11d8539047e 0x122c23a89cd0af6 0x9424f8107020a 0xc3400a860d021a)) (q (w 0x560228325012e 0x436012813f00c5 0x58e20f82b11571 0x36345a5846909fa) (w 0xcb44ca853f05ca 0x192436b86eb06e2 0x15740d588730d9e 0x52c0a78153020e))) (q (q (w 0x1cbc38e86f90c1a 0x11d44e68707036e 0xcf43104213856e 0x9dc14a873912de) (w 0x1cc17881d70f9a 0x84c2218d1705de 0x4e423a89010ae2 0xda41be8bd9056e)) (q (w 0x2a7409c817d1b62 0x1f8400a8963021a 0x5da086cbdb004a 0x4140d88051047e) (w 0x62c009857b0476 0x122c24f81778cfa 0x43400a825b0ae2 0xbcc5dd410d804a))))) (q (q (q (q (w 0x15945dc820f03e2 0x1bac19681e10b86 0x52c0c281470c92 0x11b434f89cd029e) (w 0xadc1af8107095e 0x43401a84751202 0x86e6ca86448427 0x83c3678bb90592)) (q (w 0x1f6441881e10106 0x79c0c5857b0476 0x54043835f0426 0x2404245867d006a) (w 0xadc4b1810d08ea 0xb246ca80ca802b 0x20c10782631772 0x15ec11d8105020e))) (q (q (w 0x543f0849f0316 0x122c33e8035056e 0x43423a89cd1202 0x126c09b4015804a) (w 0x7840d985c28197 0x560228014821b 0xadc0838799067d 0x4de0a58153027e)) (q (w 0x4dc0208e8d05dd 0xa5c23a8901139a 0x4de00a830d056e 0x1cc13a820d0931) (w 0x4dc130867d0316 0x9400a8297056e 0x4fe4ec8250826f 0x4dc01a83130049)))) (q (q (q (w 0x13ec2684137861a 0x9cc05b8cc50f62 0xbc45dc81d704ee 0x9d469a82728367) (w 0x25d418f8303041a 0x30425b86b10366 0xadc14b8b591ab6 0x48c00a817d0fc2)) (q (w 0x6dc37c8139026e 0x11b432b84751202 0x332417741b392c6 0x84e23a89010886) (w 0xc7c12282f116b9 0x540d982971a9a 0x12da0d9c02508da 0x7665ac83b903b2))) (q (q (w 0x15c40c4817704c1 0x5414b825b026e 0x5de01281b3026f 0x11542308463088d) (w 0x7c40e082cb0bc6 0x170c2b28bb9041e 0x1bac196853f03c2 0x6140a38649084a)) (q (w 0x53c0a982b7020e 0x11d44e689010296 0xd20a5c46d0d3e 0x11d4480814b06be) (w 0x86a0a5c2b7006a 0xb241a382a70ed6 0x1b3c1318bb905e2 0x83c18f8d210316)))))) (q (q (q (q (q (w 0x19f448081b1042a 0x122c23a823b0af6 0x52c00a8035056e 0x5dc0a5849f02ee) (w 0xc4c01a414b804a 0x2f6a0a7c30d012e 0x4de09b81538296 0x2db442986750a11)) (q (w 0xadc0a78153026e 0x940a5801512c6 0xe042734015808a 0x198c637815507f2) (w 0x2054407809b05fa 0x1b840db86f91026 0x10a40c2881b0916 0x7d407f8105020e))) (q (q (w 0xdc209bc7d51032 0x20643288cb90706 0x6fc325857c8297 0x179419682eb0972) (w 0xfa40a582e70bc2 0x172c37486d3026e 0x205408381050002 0x11d44e687070faa)) (q (w 0x640c81f501fe 0x15f42bb82b90305 0x1344226839f0bca 0x31bc40884d5099e) (w 0x1be4409880f0136 0x1c4423a89cd036e 0x38c0fa881b08fe 0x26e00a88190886)))) (q (q (q (w 0x32e46a9838309cd 0x24c21481550ca2 0x10450382b903ae 0x1f5440a84af00e2) (w 0x11d438381b70df2 0x1cc0fa80ff04b6 0xfa440c844301c6 0x354c24d8254826f)) (q (w 0x2d404982e30066 0x26c1f481371022 0x3fc000844301c6 0x204c3ea881503ea) (w 0x206c0db86f91032 0x9409c825b002a 0xce32e88188003 0xb1412884251c11))) (q (q (w 0x281c39c820d009a 0x75c0ee827704f2 0x20643ea88150066 0x41c40d84750e0e) (w 0x62c039849f020a 0x54245867d0002 0x4ac1b84001804a 0xf0a026c107020a)) (q (w 0xbbc04482b9055e 0x24e23a89010886 0x78423a87070065 0x206c0008035004a) (w 0x151a000c045002a 0xfa46c9804d02a2 0x147476240338faa 0x203c6f886cd07f6))))) (q (q (q (q (w 0x1f5440a817d0066 0x122c37088191026 0xe0c2ad825b0002 0x1c1c33081e10ca2) (w 0xce00a802508ea 0x364c02680ff0a8d 0x7d440c87d507d2 0x19441c1855b04b6)) (q (w 0x11d4383866103c2 0xa1c273862c8137 0x7cc0aa84290d42 0x159407f82110c9e) (w 0x203c6f881e70b86 0x19441c180330136 0x20540be81e10cc2 0x1c1c40c88130faa))) (q (q (w 0x7d400085bb08ea 0x540828107004a 0x26246e4881e8067 0x26e2b98c71081e) (w 0x15dc27380590851 0x103c2c58ab904a2 0xe0c2ad85d70ba6 0x26c0eb86511972)) (q (w 0xcc01a82970f3e 0x1f5440a8107020a 0x11d438388191026 0x7d4000847f0e22) (w 0x1d8a019c015004a 0x37c403e855b1b26 0x32e202cc17d0cc2 0x9d40eb820d027e)))) (q (q (q (w 0x16401a829704ee 0x94019844300e6 0x5423a87071032 0x882000c0450002) (w 0x159402a823d084a 0x41408381850b86 0x15ac06584fc8067 0x21c138881108be)) (q (w 0x20c6f8865b0d9e 0x1d8c019818b00e6 0x20540be825b03c6 0x42b888130faa) (w 0x122c33e881b12c6 0x1344ca4055802a 0x16623a87070196 0xfa402c813d0f3d))) (q (q (w 0x5440d88130faa 0x15c21483b08137 0x2f8c1d6825708ce 0x26c407866318de) (w 0x204c3ea8815030a 0x1be440d80010ae2 0x122c370867d036e 0x15e00a8105020e)) (q (w 0xdac02988b10399 0x1f541f4899500b2 0x1c1c379881b1026 0x62c039800108ea) (w 0x54245867d00ae 0x10a40d681a680b3 0x16440780850137 0x1f5440a80570316))))))))) (q (q (q (q (q (q (q (q (w 0x1be400085711026 0x41c245867d036e 0x58a02bc015020a 0x1e7a02cc1b70e3a) (w 0x1d8a042c7d50276 0x1cc03a8277052a 0x167c36780850316 0x11a42f4805909fa)) (q (w 0x20542bc80cb1696 0x942b888130faa 0x19f40db872f1036 0x15401a81070916) (w 0x15c17281d70002 0x1f345434055802a 0x122c33e800100af 0x127c22180730272))) (q (q (w 0xae404d405980aa 0xd43b182950426 0x203c6f88bd50116 0x127c221804f00b2) (w 0x1f5440a817d00aa 0x9400085711026 0x122c33e81b70df2 0x76202ac045002a)) (q (w 0x1660c58a790272 0x13542d583b902c9 0x494117840f1572 0xa5c02c807304ea) (w 0x1544b1881302fa 0x54245867d0002 0x2a5c041895880b3 0x204440f818b0ad6)))) (q (q (q (w 0xd40438b6d0066 0x204c3ea83e900b2 0x1544b180010ae2 0x41c24586f30cfa) (w 0x207a02cc015020a 0x1b9409c80c1035a 0x1f5440a818b14f2 0x248c3b640758f3e)) (q (w 0x1cc03f876316f6 0x4409829700ea 0x19f40db86f900aa 0x203c08087810916) (w 0x79a03ac01500b2 0x1d403fc0350066 0x543ea8059101e 0xbb2000c0010ae2))) (q (q (w 0xa5c13b81d71586 0x1cc23a890100aa 0x102a02cc0010886 0x364c21d855b0aae) (w 0x7846f8807d0ec6 0x110c0398059006a 0x5f423a87070002 0x60228055002a)) (q (w 0x316400ac3790d75 0x9fc621853d0922 0x1a8c35f80d1094e 0x40be80fd079a) (w 0x4e4039805680ab 0x19f402a849f0886 0xbe440240578916 0x1d2c0918bf116fa))))) (q (q (q (q (w 0x41e684a701fa 0x1663ea857100fe 0x48c04e82d50e69 0x200472682951a9a) (w 0x2f5403980350ec6 0x203c02c84430ad2 0x166245867d00ae 0x160435a8acd1621)) (q (w 0x43a480758772 0x54248407f92c6 0x14c429e843102d6 0xf3418284a70a6a) (w 0x127a00ac0fd0002 0x1fc00a80858fc2 0x103c556877080ff 0x35d4690818b04be))) (q (q (w 0x1f8424c84a70a6a 0x16400082b7079a 0x19f44b18087006a 0x1f8424f807f0916) (w 0x944b1807f010e 0xe2460382d680ff 0x291c6488449072a 0xf3419184a70a6a)) (q (w 0x4ba045c0fd0002 0x26e6fc86c7001a 0x3f43a581230b72 0xf342538a470a6a) (w 0x2d61b080d0813b 0xd43f081e716c6 0xf342538531013a 0x22c4b1800102fa)))) (q (q (q (w 0x27603f848b0cfa 0x9e41068a3b0605 0x345c17782f103ae 0x195c23a8901056e) (w 0x306221807308da 0x27401285b5006a 0x1f9202cc05900fe 0x402c896316b2)) (q (w 0x2764ba803480ff 0x1a1c35d8c1d0f61 0x34429a8c4307ae 0xf3464c87e9094e) (w 0x4042817d01fa 0x15c03f89630802 0x6bc3b1405780b2 0x11402b40598926))) (q (q (w 0x10342c889ea80af 0x19440f6836b0382 0x1e421282bb03ea 0xbc41638e4d0ec6) (w 0x1cc50381d705da 0x127c22180dd027a 0x1abc03880150082 0x1c4423a870708da)) (q (w 0x20643ea881508fe 0x3a4c404407980ae 0x1d8c03982951002 0x203c0458bd50886) (w 0x19f440d879f00f2 0x10203cc0570916 0x1c402b801503ee 0x304012401580f2)))))) (q (q (q (q (q (w 0x11400a80790116 0x7c03980d4802b 0xd402a80010886 0x16d200fc045002a) (w 0x7c00a80350116 0x406b8015808a 0xd41e685b4803f 0x54362836d0aa6)) (q (w 0xfda00fc001003e 0x1b1400f8a9106da 0x56000817d002a 0x7e40d824b0f01) (w 0x543f08055093d 0x2d41e64041808a 0x1f84000817d093e 0x251c04d4055802a))) (q (q (w 0x291c3a58c910a0a 0x9f42a385310a6a 0x127c07e8025079a 0x1f8402080570002) (w 0x20ea020c055002a 0x10202ac82d036a 0xe340004041808a 0x8c24840578082)) (q (w 0x310c23784bd0d76 0xf3429888fd0f06 0x1f8424f80fd04fa 0x15c00080150082) (w 0x2947394001808a 0x5603883b90f9a 0x4c04885cb0cbd 0x1eec1d281948047)))) (q (q (q (w 0x5472d40418002 0x2dcc1f480bd0082 0xa5405640158272 0x3640114057814a) (w 0x7dc1774023809e 0x85c0f085c30046 0x1040388057006a 0x1f243da83e9017a)) (q (w 0x396c09c8b730002 0x2f4020846d0d5e 0x4e45b9801507d2 0x22c40fd8caa802b) (w 0x29414a8b7f0352 0x135455c402384b6 0x29b4636840f1ace 0x14dc34a40419162))) (q (q (w 0x11d43838035010e 0x1f0c020802306d6 0xb430540238002 0x36a445887170876) (w 0x28c2468ee51916 0x1c41dc80230e66 0x248c0fd87728047 0xa5413b828b0352)) (q (w 0x39ca016c25b014a 0x14a41cf840f0b2e 0x122c37987971ac6 0x1f0c000802d0f76) (w 0x10600080230f82 0x14043fb847d0ff1 0xcf416d82dd02da 0xd24150829b17e2))))) (q (q (q (q (w 0x78417682f1069a 0x2dcc39980e701fa 0x11b4357802d006a 0x5406480410046) (w 0x8e020873301fa 0x54016c0010da9 0x1c402b8035061a 0x1e742fb40418046)) (q (w 0x15c01a830d0d12 0x540208b7300e2 0xb5411240418046 0x29402b8d4d18e6) (w 0xc32027c0350352 0xc1a016c04f005a 0x206c5f8833d184e 0xa9c150829b063e))) (q (q (w 0x24da02bc34d0692 0x1abc408805705e2 0xc340db873f08da 0x15e39980fd009e) (w 0x15c02d831f0651 0x13c016873301fa 0x11b4357869f0082 0x56011830d002a)) (q (w 0x103c6b4845b0d81 0x34fc26884d51572 0x8e1dc800100e2 0xee43dd811b0475) (w 0x40118139004a 0x229414b85d48047 0x15dc55c858b081e 0x134c267839f09aa)))) (q (q (q (w 0x11d44e685e5089a 0xd44ce847f0e22 0xb600087bb056e 0x19a413280bf1571) (w 0x36ac3cb802702e6 0x195c34f802d042e 0x1d6c3da87c508da 0x43dd82b70272)) (q (w 0x1f3c33d8796804f 0x401387c2805b 0x1f0c0118025061a 0x323a013c0150002) (w 0x300c555802d1bf2 0xa5c144828f114a 0x15ec01a831f0696 0x9c01280418ce6))) (q (q (w 0x1eec3e18023061a 0x1a62011c0150002 0xfa401a86d9091e 0x5647728192804f) (w 0x13c48c81bc809f 0xee4013825b010e 0x61a013c071095e 0x23d40598a4d0a92)) (q (w 0x15e28885f6809f 0x654057897d121d 0xd2202bc07100ae 0x4e418f81931cf2) (w 0x16e15b86731b56 0x11b432b86af00ae 0x9c0278035061a 0x8e011802500e2))))))) (q (q (q (q (q (q (w 0x14a418f86c91149 0x1eec3e08797018a 0x1eec0168001006a 0x14a43cb40578002) (w 0x1f043e189db114a 0x1e5a03cc25b0002 0x15c03c87cf0962 0x11b432b848b0de6)) (q (w 0x1f0c3dd81b70e7e 0x5400080230f82 0x1dc34a4057804a 0x195429c81e100ef) (w 0x11fc38884750e0e 0x1e610b87b50f8a 0x1f0c3dd8e5b0081 0x15c012830d0002))) (q (q (w 0x6e2020c023002a 0x2cc38580d30a22 0x13c0018b9c80af 0x2cc526819700ae) (w 0x24d41df400391ea 0x206c45f8427041a 0xd44b18b6d176a 0x1c74236869f0ec6)) (q (w 0x4243ac4057836e 0xe7c6e88d630f5e 0xd41d782331562 0x122c379896316da) (w 0xc02b81b70e3a 0x3894355819680af 0x258c0668b6d01fa 0x15c40982b7006a)))) (q (q (q (w 0x17a40f540578006 0xb0440f842700ff 0x15c440a88110ec6 0xd240938192810b) (w 0x2ee417782f101fa 0x22e0f08087856e 0x214048c46d0d5e 0x10402b8003006a)) (q (w 0x1e9a042c0150046 0x20f4429809b8962 0x1bcc02b80851026 0x1cfc23686570916) (w 0x8c0208015036e 0x38446fc803c80af 0x2624733840f1556 0x15441b5865d1036))) (q (q (w 0x1c1c0fa86610d2a 0x195c01a805b08ea 0x16c409846d0d5e 0x195c0018035061a) (w 0x101201ec46d0d5e 0x1a542ad836b0d02 0x109c40d81f50cc2 0x1d8c01e82c1081e)) (q (w 0x15c186805b1026 0x195c3578003006a 0x5423a870708da 0xe01280410046) (w 0x23d43198067009d 0x29340698c38802b 0x248c6c587348047 0xf65b68297069a))))) (q (q (q (q (w 0x1063e2860d03b5 0x1efc3e587fb09e6 0x15e2b880010f86 0x203c40d82fd03b5) (w 0x25ba033c60d102a 0x2163038ab91142 0x266c36c810f1c09 0x2fcc0d586ca8147)) (q (w 0x23ec051849d07ce 0x96c0db871d0916 0x2843ce8ba08147 0x25f40518aab12de) (w 0x258c2b88d5b095e 0x21c40180030c1a 0x15c423686af00ce 0x27f2033c00300ae))) (q (q (w 0x114407e819317e6 0x78401a823705e2 0xadc23686af010e 0xc02b80671026) (w 0x25f423b860a80cf 0x15c4b180a19ab6 0x18aa051c00300ce 0x1e74031896f1b92)) (q (w 0x1b845bc860b073e 0x2964be80350916 0x292056c08b121d 0x15c051806712c6) (w 0x135430340a38006 0x28c0ae834f11de 0xd2051c00300ae 0x258c04381e10142)))) (q (q (q (w 0x204c23686af0143 0xc02b80670146 0xf64c4803c80af 0x43dd802d0f85) (w 0x30c2033c963007a 0x28e09182971246 0x65c24984c9115d 0x45c3ce86050326)) (q (w 0x28c01a8b79015a 0xf423686af12fa 0x57428740a592c6 0x2960338963014a) (w 0x21c0f080a30069 0x294409846d0d5e 0xc02b803d00ce 0x10430d403d92c6))) (q (q (w 0x1f0c3df87cb0ff6 0x64a020c5710002 0x21408a85ab0336 0x11dc5a6820d0372) (w 0x8ca02bc96301a6 0x198a033c181039e 0x146460b40a39c22 0x258c02b80a580ce)) (q (w 0x19c60b40578082 0xc01e8056815b 0x2ce17e82c080af 0x11b4357808b1021) (w 0x64c106819a8117 0xd406986f1169a 0x1abc4b1808703c2 0x10402b881308da)))))) (q (q (q (q (q (w 0x1eea020c03d0006 0x77a02bc001005a 0xa5c1a6834b0472 0x258c20085bb0ae2) (w 0x29423686570d5e 0x258c200805712c6 0x1bcc32b809a80af 0x6dc245846d0e7e)) (q (w 0x15c409883d10a6 0xf402089630802 0x2fcc2fb403d8006 0x321c55c40418326) (w 0x164432640578ff6 0x119c551859f0bda 0x32c29d8adb0bc2 0x26745d78c6f0aba))) (q (q (w 0x1eec3df87cb056e 0x122c47d87c50f6a 0x273438381b70e3a 0x26e23f871108ea) (w 0x4440f080410069 0x10640d80a30cba 0x2b9c354849302d1 0x266c226888d175e)) (q (w 0x11dc27f86cb038e 0xd4021808509aa 0x195c357804100b6 0x26c23a870708da) (w 0x4001803d061a 0xf4186809b14c6 0x3b12052c0010006 0x203c17e80a31db2)))) (q (q (q (w 0x32c71e40a39022 0x14e42ae84d909ae 0x1c1c418882d106e 0x154421640b588ea) (w 0x31c4039827b0792 0x1b8420c81d7140e 0x2f60db871d0916 0x11dc05e82530d95)) (q (w 0x7ba05ec0010136 0x2b844ae80fd0272 0x251c04280b5017a 0x28c02d8087006a) (w 0x195c357848b0dc2 0x4186809b08da 0x21601e8003014a 0x242a051c39d1795))) (q (q (w 0xd2052c4770656 0x195c35780a500b6 0x28c0db871d08da 0x29623a89cd056e) (w 0xd4039810d0ce5 0x2b84021819501fa 0xadc71680a502ba 0x11b4357897d0082)) (q (w 0x26c23a89cd0e0e 0x31ba020c001061a 0xadc71680a31832 0xc3404280410166) (w 0x11d44e6848b11f6 0x3212020c03d0006 0x78410b8d4b00ee 0x213c04b89a1006a))))) (q (q (q (q (w 0xc3442488130fbe 0x11fc38884750e0e 0x202a020c03d0082 0x262403c8035052e) (w 0x1eec3e1802d0c1a 0x17da016c30d0002 0x1de4be8a5b08ee 0x17f456d86db09f9)) (q (w 0x27345558ab908ce 0x1e623f871108ea 0x1d8c2bb82a71591 0x1e4207841b07d6) (w 0xd433086950ab6 0x11d438384af00ee 0x7d440a847f0e22 0x1e624588fb154e))) (q (q (w 0x21614b8c2b0699 0x103c1f781d30bb1 0x198434a855b0d3a 0x8342c58085006a) (w 0x20441d38e710aee 0x11d4383830d00f2 0xb4063847f0e22 0xd2a03cc1f5101e)) (q (w 0x75c14b80850602 0x1e402d8087006a 0x195c357830d005a 0x10401e800308da) (w 0x1544074003804a 0x23bc70c88f0805b 0x1de46478414807b 0x135414689b28083)))) (q (q (q (w 0x122c47d83911556 0xa5c04c8bf880ab 0x16e1068217006a 0x1de424982f70b41) (w 0x1e600086a30d6a 0x1f0413d8afb1185 0x15741b087b70be2 0x2bec34140858f96)) (q (w 0x17b40f081dd04f6 0x4746c68bb90be2 0x195c042877905ee 0x11b438e872f0d5e) (w 0x1eec3e282b7036e 0x157403c87bf0ae2 0x1e601280010f96 0x2ca42c883810339))) (q (q (w 0x17b4168840f0782 0x2b3c11185e10bd6 0x19744ce82b703ba 0x15743dd87b50f8a) (w 0x1c1c0db871d0f92 0x11fc3888475139a 0x1f2c03c80250002 0x4440bf40798002)) (q (w 0x37e4042c03d11de 0x25e1d780790f6e 0xf0204cca9f0ebd 0x14d4523840f03aa) (w 0x258c2ae8b4b0926 0x3f41aa86f48137 0x117468b8c910a5a 0x1bc40d803b05a2)))))))) (q (q (q (q (q (w 0x25c14082f70136 0x1abc4b180990a2a 0x3ac40db871d08da 0x1ad2037c003004a) (w 0x1a8c048801f0926 0x1e42b18015006a 0x74410e401f804a 0x204440788190aba)) (q (w 0x7e204bc8150faa 0x20940eb827304f6 0x195c3578097010e 0x25e0db871d08da) (w 0x1ebc41b8e5d10c9 0x135404b881b1086 0x103c2b1848b0de6 0x132c168409785a2))) (q (q (w 0x7e03c801f012e 0x24440d855d0cc1 0xd204bc4750e0e 0x9403c8097003e) (w 0x112200fc00300de 0x1d43fa85fb06fa 0x1de44a78679035e 0xbcc22684610926)) (q (w 0x27e444782f505ee 0x258c4bd82b700c2 0x1c8c2ae87b50f8a 0x1cbc3dd87cf1576) (w 0x11d44e681b70e7e 0x18601280010f96 0x1f2c3e780810f75 0x1843e080250002)))) (q (q (q (w 0x16444740618002 0xd42ae85e90b32 0x206c03b881f101e 0x11b435780a100b3) (w 0x18401381b70e5e 0x9e001801f004a 0x157418f8b030c21 0x206c40f8bb501d2)) (q (w 0x1c7439781e1010e 0x22c23681b70d5e 0x14440118065006a 0x9c001802500c2) (w 0x228402e4023803e 0x26441c4844880bb 0x23bc2988a470a6a 0x692037c111094e))) (q (q (w 0xbdc21685a1081e 0x9ec0db871d0aba 0x17403782810dda 0x145406984770252) (w 0x78431e407580c2 0x2b8407e81110502 0x145403a8035015a 0x9423686af00c2)) (q (w 0x7c01380030046 0x26744bd8b928047 0x25c01a40278f76 0x27340008027009e) (w 0x13e038802508ea 0x1f243e085250f2d 0x1bcc00087bb0f9e 0x1cfc23686570916))))) (w 0x30c04f036e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523743),(1,15033909280),(3,98967590600839),(5,15704342625),(6,98967590600851),(7,657604719695413264),(10,8634058125026774081695),(15,139104328564768),(16,6973684503214254375056),(17,131957167439904),(18,114),(19,111834936527310926264557598),(22,126039814907800414475206734),(25,32038674253788099702382615),(26,1425454),(27,1085497817961980074),(29,16980385937),(30,981886984019714194),(32,5829855743162773676062),(33,120408268595339),(34,33),(36,8670987648019868237959),(37,4239536166933935209913535662506119),(38,23576710133406150403743754),(39,9298240005717741920442),(42,76170997614356403990495264),(43,5111761499046967536030421218492446),(44,62478827563390395262363369456431685690),(45,76171219020309740577579051),(46,1135009372424102033),(47,71636529590043331395698824),(48,9298240005716936442014),(49,138554572169244),(50,9298172442926432641169),(51,102266259726495),(52,596758736424455115552935502029),(54,10551893411576533925905),(55,8855450578557112361104),(56,14698537099),(61,132506252345520),(63,309519770571207098367086387232),(66,8043618184635645943961),(70,9335119974817928274067),(72,87418892410927),(73,19109822904837970723784270937030123542),(74,2028369720335754596056372753874959),(75,8855491099958642106415),(78,132503769120814),(81,111834936401171100612542514),(83,132506856153263),(85,8670960626971927199878),(92,8670951612621752713350),(97,15100739608),(101,62128917127200),(104,1135030811759943825),(107,16175079631),(109,91282754799957861403934767),(112,7969948304130679447688),(113,63229099368455),(114,563013182924087356),(116,563013182923956284),(117,1193225997353045569094503711557484119368810506),(121,1080984319642722416),(122,10183021592041931055122),(123,7969952807728494829704),(125,1080992561147805795),(127,58830448975883),(129,102815948431406),(133,1058448728111824942),(137,1058448727105191982),(140,139100771705005),(142,123705662513182),(143,15101296785),(144,8634058125027579355278),(152,132503701938349),(153,534853572365972554773314044048),(161,792727004046802990),(162,8264938578373794807838),(163,166029410197518),(164,96768432914478),(166,247603725516224686324409622538),(179,119857371897991),(180,65289742819552418518474886),(183,12987070831176561827872),(184,563013732344275036),(186,684626311553138704),(197,1288047087694594062),(198,1288047087694561294),(199,119860794843279),(200,113809185431598),(208,66801121454999589233016966),(209,563013181447307293),(214,123323420671525002857275424),(215,123709756735633),(219,413),(220,94018043199622),(221,98416089710726),(222,124804368777350),(224,14905419600110310195234),(225,92918531571846),(226,95117554827398),(227,99515601338502),(228,70730425570698803507068954),(242,792729753027199111),(243,355810211233259546),(244,11275657350),(245,309520072802662002024380063776),(255,128657893621806),(256,139100771524753),(257,1139543212648169641),(258,1139534415481421978),(261,206715971444761),(271,9335137997465191145678),(275,623994323392437524115768410144),(282,1053937981860438154),(292,96768164479022),(296,63229167231018),(297,131952066846832),(300,103366643884202),(302,1085484072321990798),(320,10201333784),(321,123709018464398),(322,9335065929974676054216),(332,8264852962146884255774),(334,9298244509317771944078),(335,14020088509202183315548),(338,9335137997462640672942),(342,4868318094491412269968084883996694),(345,1080967276340117648),(351,563013732679770189),(353,12081062034),(364,6862837357200896548879),(368,113810125045895),(369,1751918947952836614),(388,1282438506385870561152142138621458365651607581),(390,15705309290),(392,9298240006267967332527),(400,131956496031856),(401,123709756219537),(403,113259898847289),(412,1139540460647653546),(413,8264852997332330086426),(418,1139514066327568409),(424,76171182131347190535807111),(425,1135039063264829610),(427,1139539913039536270),(429,12685041810),(432,139103321661585),(434,563013182924087338),(435,871585958248666644077842006032),(436,14228750536),(443,856730678146176996341057290266),(453,7674737334260475486223),(454,16175079569),(457,132506990485680),(460,1360190453907316778),(464,1693550280258109513),(465,1058448727440834699),(473,1013430327245922507),(474,1058469622054510795),(475,1085496717511073962),(480,1657386792527921232),(481,264949393471234821048244518918),(482,247603725516224686323537100806),(483,1711436585663037500),(486,123705258926103),(487,196828219367522),(491,72846451619433276740608177),(493,626470203065373612714256285838),(494,13624508557),(495,16175046861),(497,6494028612805793497224),(507,1135039609732006033),(521,1085491219147604110),(523,1585320401323032608),(530,1823976541990764550),(537,9298244509316563935374),(538,9335106446426121814188),(545,17594266599438),(547,53332488683552),(549,1013431426891784399),(555,7785349176),(565,123709823328401),(566,432),(570,420),(571,11745353863),(575,416),(578,128653061865529),(581,428),(587,424),(591,17594266632214),(593,14564294809),(598,123708548259985),(601,132505379938511),(603,1135036313412165786),(605,9335133493863080427692),(607,1558296054712582170),(608,1558295504352788506),(609,113812004266123),(610,1058448728514478214),(626,481935193277063182),(627,15052993577442286829597),(629,63229099819046),(631,307039356319764441765379637276),(633,9298167906332932571166),(635,63779392733266),(641,409845160357371918),(645,8302021237500062253198),(648,13892837511),(649,132503232192683),(651,1139543212648317098),(653,166029410254862),(657,9298240006267967348906),(661,1085491220020134095),(669,24025776169),(677,70727547518295753483665455),(679,26391433527334),(681,1135039609732194456),(690,3221610510),(693,436899196801646618),(694,113648324914420262663290910),(698,106393072869272050417238048),(702,58830449360938),(706,9297870661063897899023),(722,1085495067505189033),(723,8670987630975357657242),(724,1139539912234213546),(729,1080994218401956027),(731,1135037413930541228),(737,3154460686),(738,7464550728467797728579036809797680),(739,8265123213309704355872),(749,9335137998015013806219),(750,7343088965789655503642497999257626),(759,1666400589322141749),(761,911200040096166688525549699102),(764,3221610538),(768,102815746965650),(773,9298240006262598221958),(777,886456349665575017098789642282),(778,7785349145),(779,132505043869831),(782,8154442781860312883387),(784,76471494895121470444929056),(795,2515303549404298113320173177192482),(796,1135030261601239129),(798,170426852646934),(800,4612167953620597448730),(803,8634004031248475471914),(805,17531121683048928624328710),(814,1612351896101412902),(823,932341891634348167),(827,1711498163213279348),(830,3514655),(832,9298244509318241714379),(834,15101141137),(837,1085497267669663952),(838,9335043409777113260203),(839,14942425704640249831496),(842,196819158614063),(843,563003285842821152),(845,132505983885488),(847,3547439),(849,139103322103961),(855,3547447),(863,123709823770777),(864,711649014735487006),(866,132506252435609),(867,139103322218696),(869,1080944184179867760),(872,1053922586415644778),(881,12550660142),(882,123623216746345976574484494),(883,113810125037703),(886,138550948790424),(889,3514715),(891,15101272268),(893,1711436585595797564),(896,132506252378321),(898,86871619608606),(899,3449191),(900,139100771729578),(902,11812544679),(903,16175079644),(905,14832836817),(909,563003285842886688),(911,68010047157495888950247560),(912,98967926202503),(914,3481963),(916,103915594293390),(917,1085491220020134100),(918,6899879516919020281999),(920,71032730812568866141888670),(924,98967926202510),(925,8043591158639566766235),(926,9298240005718076661856),(928,68727195009084),(929,98967590625448),(930,129207784136843),(934,11812544649),(935,12617867417),(937,123709890977992),(938,9298244509316631068872),(953,810744151738220686),(955,8043622688235273388190),(966,15101198540),(969,132506923262127),(973,12617941163),(974,10671497351),(976,8892344070006086434985),(984,101716369547399),(990,1085496718383653081),(995,1085466478256726191),(998,1058466322848104590),(1005,102816149790873),(1009,12617932971),(1010,132506252435660),(1014,16980517089),(1015,1139543212648005808),(1016,8633918497494601515146),(1018,123709018439833),(1022,1085491220020060364),(1023,1139539913442287833),(1030,1711487713557708860),(1035,9335133468023953154219),(1038,111230473617480518912974896),(1040,941321049181347888),(1041,1288114707726852110),(1080,6125842350033990642884361899597862),(1086,1080987066072694873),(1092,101716638105752),(1100,1053958323832209555),(1107,594245071879327059109264850984),(1108,3481959),(1116,96218677321870),(1117,3547423),(1119,166029477404714),(1120,14020088509751603503133),(1123,14020088509750865256508),(1132,8892384605702140330191),(1137,93469629595694),(1139,1139543212648317130),(1143,10671571097),(1144,10671562894),(1147,1013397337601638536),(1149,3514721),(1152,3449143),(1157,1134987379708313724),(1166,1058448728716075162),(1169,1482928),(1173,3481903),(1174,67705712620638843091812430),(1175,972892978904481927),(1178,129207784259693),(1195,1135006073687965820),(1201,227),(1203,139100771729562),(1205,842260551895662682),(1207,1080987069696835665),(1208,9335137998013403193519),(1213,1134993975368638494),(1214,14698143891),(1220,16980517037),(1221,121508115685522),(1222,15100879001),(1223,896344759624742151614636867626),(1224,995414278193504406),(1226,196820165247014),(1229,927821796849270862),(1230,1053929181941620766),(1232,1053965465825337440),(1235,76171181784504590567866398),(1238,132506990280872),(1241,138553499271261),(1244,1053941280395296874),(1245,8855279415932480438384),(1246,842269349062525062),(1248,4868055632764935815341953088061480),(1250,132506990543048),(1254,3449203),(1257,8634058125027579117706),(1258,87421510336535),(1265,114363101986951),(1266,8634058125023820988551),(1267,8634062630277010899082),(1273,12550660243),(1275,123153691877472),(1279,990912328639144083),(1280,1085497267669557417),(1284,8634062628074497925258),(1287,113813010628743),(1289,927840490828922958),(1290,8634058098081557733406),(1293,986402131606364295),(1295,1135037413930401964),(1298,102816753819802),(1311,563012083009781840),(1315,15101264077),(1322,94018915745931),(1327,120410080764051),(1328,139100771664026),(1333,1288046537804562457),(1337,120410617782426),(1345,13356005721448725102666),(1349,9298244509318241820880),(1353,1135036311264419982),(1354,102816485294234),(1355,12765709902292852490266),(1363,1585320400450560032),(1367,1058449279075868826),(1370,139104060408020),(1372,53332488618016),(1375,114363102478471),(1376,8634058125577939419334),(1382,130307229155533),(1383,196820165476422),(1390,15101239504),(1391,114363102224523),(1393,10551893412126692425745),(1397,563003285909995552),(1398,96218677100678),(1399,139102986330258),(1405,1441853),(1415,9298240006267967611082),(1425,995415378242396298),(1427,120411087610010),(1429,8782877617357913024862267493269518),(1431,16174768301),(1435,138554571948088),(1437,132506990485703),(1446,8670987648019868237962),(1447,123709823770769),(1449,103366643843242),(1453,11812544665),(1456,196828218310694),(1459,1135030266030194748),(1463,132503702012077),(1464,12987070831177165439005),(1465,113810125045905),(1469,11342651537),(1470,12617949337),(1475,103366643761299),(1476,30226244894692669781499910),(1477,86447494243330725455560751),(1478,86871083065377),(1479,114363102011527),(1482,16443138194),(1483,103366643671194),(1485,98416425255046),(1487,102816082509963),(1489,12416508038),(1492,1135039063399309484),(1495,508960090113040416),(1497,1058470171944542378),(1499,96768433111086),(1504,76171182131347188388020378),(1507,128104917229738),(1510,129207784546474),(1511,711647911263723535),(1512,927828394320977935),(1519,1085496717980688557),(1532,96768768688296),(1536,14832787611),(1537,810742502202261534),(1538,9298244509318241452204),(1540,102816753819818),(1541,101716571013289),(1542,139100771688618),(1548,138553095626845),(1549,8264857502583775559738),(1550,132506923172013),(1565,138548129734672),(1566,76171182126798502743130160),(1571,9335151511563211866284),(1572,1139542659670909103),(1576,71032730812578761746538634),(1580,138553566380233),(1591,12987016787981905813536),(1595,139100771778736),(1604,139100838273117),(1612,132506252288153),(1613,1085466478122352670),(1614,8892344068353730928655),(1615,8634058125027780444298),(1618,134704805863570),(1635,9298244509314483323048),(1641,114852565058373786857340957),(1646,139104395993293),(1647,9298240006267967209642),(1651,117111814414470),(1653,842269348190101534),(1654,128103306305670),(1657,103366643605651),(1660,1135006073687965813),(1661,124806650757288),(1663,138554572185712),(1665,8043694750228364476574),(1668,139104060145844),(1671,8855148803289835233310),(1672,8080516174183870578843),(1673,1008910232930467870),(1674,123709555024025),(1680,10551749296938616569873),(1683,8265123210014256840797),(1687,12617932946),(1693,1085495067438088337),(1694,1085497266461343889),(1697,10671571079),(1704,14161445043),(1705,12987016787981905428497),(1709,1058470171944280203),(1719,8744815151213861757070),(1728,132503299317935),(1729,103365905555609),(1737,132506722099345),(1745,1085495068646301872),(1754,932341341542989959),(1760,9335061411529963667552),(1764,563003285104230429),(1768,111230030823565154772009007),(1771,68727195140188),(1772,98967590600732),(1773,1080962878159519856),(1778,9335133493863080468652),(1779,981868287690530839),(1781,1612351895698735151),(1785,1139544862251368629),(1792,12550774929),(1793,981883686357368922),(1799,1134990677303369817),(1801,12617998506),(1803,9298240005716868702286),(1810,8855446057364291846193),(1813,7464550728467797728603775821422622),(1814,13651725653608265285682),(1815,1062978719843836079),(1816,1693422187086487608),(1822,886396503889432470876431417416),(1840,76171182131347190535807123),(1841,842260551895662620),(1843,8892384605701536342214),(1847,856725236946700783730016108570),(1848,13355960682152842616874),(1855,103365435662481),(1866,120960977428627),(1884,1013431425616298014),(1891,62266321312731443424788495),(1899,1612351896101412911),(1907,1932094823784333338)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2521993 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x5401a80970049 0x1d6a00ac04f00c2 0x15744d3841d023a 0x13e3e587c90f7e) (w 0x266c368841d147d 0x11dc2ae800f1216 0xd4716804300ba 0x25f402c8097056e)) (q (w 0x27340db872f004a 0x400a804f08ea 0x10e14a8034801f 0x1a143ce8c0102d1) (w 0x1bc25388ef023e 0x54000804f00b3 0x291c224853480c3 0x316417b8b370926))) (q (q (w 0xd428a828100ba 0x400a804f012e 0x8c0128061001e 0xa007c01f0006) (w 0xa00ac00f0fda 0x1c3a00fc00f01ae 0x8e03d84411d72 0x9ec011405d852e)) (q (w 0x17401a8bd10aca 0xc00f8001071a 0xedc3f2401f801e 0x8e362855300ce) (w 0x307437689230109 0xf7c3c6896307ae 0xc00f80230e1e 0x9200fc015001e)))) (q (q (q (w 0x423a89cd004e 0xbdc02d87808003 0x65c07e82ed090a 0x17e42b2807304c6) (w 0x154c01a86ed04f6 0x423686af0d8a 0x1407781688047 0x326401e88ef094e)) (q (w 0x9e011800101ae 0x9ec04882d90ac9 0x154c37683f7006a 0x35c23f8025005a) (w 0x7c01380230002 0x600a800f0006 0xd2001c22d0069 0xa4c01a400f8162))) (q (q (w 0x7e14b8034802b 0xd2011c25b0469 0xa3c01a40278456 0xf612d80ba805b) (w 0xd202dc26f0069 0x9b401a405d8522 0x19e12d82a880c3 0xd2025c25b0095)) (q (w 0x22e401a406f8e52 0x1de12d889880eb 0xd203ccaed0069 0x1c8401a4081973e) (w 0x21e6248034810b 0xd2045cc0b0069 0x1cb401a409198a2 0x26639c8034812f))))) (q (q (q (q (w 0xd204dc1e50069 0x360401a40a19a22 0x2b66da8034814b 0x1fc2058cd5b0069) (w 0x2f1c01a40b384b6 0x2ee3b98034816b 0xd205ec7310069 0x247401a40c1955e)) (q (w 0x31e2d38034818b 0xd2064c7930069 0x2fe401a40cd9c5e 0x3564b8803481a7) (w 0x21c206ec8170069 0xf6c01a40e784b6 0x43650d80348213 0xd2088cceb0069))) (q (q (w 0x1f6c01a411b8f8e 0x48e2618034823f 0xd2092c3110069 0x19bc01a41279526) (w 0x4ae12d82b28253 0xa9208cc1190069 0xdc01a412f84b6 0x4de12d8434806f)) (q (w 0xd209dc9bd0069 0x29c01a41318262 0x4f60a28034814f 0xd209fc4c50069) (w 0x96c71240358b4a 0x60228000828b 0x52e2a2853f0bc1 0xee41a88b0f0155)))) (q (q (q (w 0xdac5b086808157 0x53e259825d0812 0x5464d98ab916cd 0x10220a9c4370505) (w 0x165445341558d02 0x57617f800082b3 0x430088230d81 0x58c0468b8682c7)) (q (w 0x33409f8073008a 0x400189630162 0x131c5778708811b 0x49404680050c02) (w 0x44b180030b12 0x1dc2046c46d1176 0x25bc310883715c6 0x10c0308109027a))) (q (q (w 0x259c63b813900b6 0x7fc08180dd1bca 0x40ae8045066e 0x4265ca8c468163) (w 0x2c46068709170e 0x2ad209ec001066e 0x43420685b3098e 0x6e42fa8379001e)) (q (w 0xc3c0b08c470976 0x43600080270206 0x31bc1f986e509cd 0x11b445d813c82cb) (w 0x6e20b5c08d02d3 0xdac2068a5f001e 0x14e42be8acf073e 0x9c10684971152)))))) (q (q (q (q (q (w 0xe844e0416d8002 0x14ec15785930b2a 0x38b41288cff16e2 0x18c0b6886d01f6) (w 0x1cbc37c830d03fe 0x273424b88a9036e 0x4420b6c20d08ea 0x1140b64111833e)) (q (w 0x1f3c3f9816482db 0x263c2be8acf0a86 0x1be429c825106ca 0x22a423688bb036e) (w 0x59606584970e4a 0x37242be83ed0dc9 0x1f2c43680fb035a 0x5943f58859106e))) (q (q (w 0x11b445d81b70df2 0x4460888b8c82cb 0xc340ff806302ca 0x5b6000816d041a) (w 0x9420b9c16500c5 0x9ec40e41778e7a 0x75c4718bb70322 0x84042417d8cba)) (q (w 0xc5401587910086 0xaac056820b0142 0x38b43658cff0c02 0x1c74038817d01e6) (w 0x125c45481b70e5e 0x860008475139a 0x110c06c80ff0c95 0x8f40a180730316)))) (q (q (q (w 0x17140eb801b04f6 0x157432e8acf1c56 0x22ec0db871d0a72 0x57424b88a908da) (w 0x444000401b82ca 0x2b624a81588057 0x2dc429d82af1182 0x38b467f816f154e)) (q (w 0x6c41b886d01f6 0x22a40db873f0df2 0x6e23a89cd092e 0x7fc01080630056) (w 0x2340b5816d061a 0x2046a889e68043 0xae0008a95063a 0x2132046c3650f9d))) (q (q (w 0xaf400040d982ee 0x3fe199800081e7 0x2088c2290001 0xc00041438462) (w 0x5660b080008007 0x20afc15f0001 0x55c000415b82b6 0x58618a800082af)) (q (w 0x20b5c3190001 0xc5c000416d8636 0x5fe18e800082df 0x2081c1030001) (w 0xcdc0004027804e 0x60e19a80008303 0x20c2c30b0001 0x25ac0004187861e))))) (q (q (q (q (w 0x64651280008313 0x20c9c61d0001 0x1dc0004195965e 0x66e4ff800080ef) (w 0x20cecb870001 0x180400041a59782 0x2060408000834f 0x192a0d4ca610001)) (q (w 0x31dc00041ab82ba 0x21e0438000835b 0x306a0d9cb970001 0x24400041b582ba) (w 0x6fe4f980008123 0x20e6cc090001 0x33cc0004097812e 0x74e681800083a3))) (q (q (w 0x20eacd130001 0x28400041d78e12 0x7666e080008143 0x20edcb6f0001) (w 0x398c00041df9c02 0x7964dd800083c7 0x2059c0b30001 0x96400041ed8eee)) (q (w 0x7c65a9800083df 0x205ec0bd0001 0x31400040c18182 0x31e0638000818b) (w 0x20f9c3390001 0x33400040c98192 0x35606a8000819b 0x2085c10b0001)))) (q (q (q (w 0xe8c00040dd81ba 0x7de2d9800083eb 0x20fcce950001 0x303400041fb97be) (w 0x47e08f80008417 0x2107c9670001 0x49400041238246 0x49e0938000824b)) (q (w 0x208cc1190001 0x2a54000412f825e 0x3ae0ae80ea8427 0x209bc1370001) (w 0x4c4000413b8276 0x80610080008263 0x210ac6e30001 0x29c00042179c26))) (q (q (w 0x86e52f8000814f 0x209fc13f0001 0x176c00041138226 0xce0ae80328003) (w 0x9203ac0750175 0x57605380218042 0x82052c0a50585 0x7c05040218192)) (q (w 0x86010815c8193 0x12ea0aec0030351 0x274a10ec18501e6 0xbe0078129005e) (w 0xc22094c15d02d1 0x211c430849b092a 0x18c37d84470fe6 0x1cfc18f81d51832))))))) (q (q (q (q (q (q (w 0xd9431c415d836e 0x8845bd87748443 0x3064223829f1aa6 0xbc09d80f30e86) (w 0x40c0db873f0df2 0x83418680d9004e 0x27340b782ab1c5a 0xbe4b1812508ea)) (q (w 0xbc13d80431879 0xc340ae816f0556 0x49410680d90042 0x1d0a017c12912c6) (w 0x21f20aec2f905f6 0xbc459b815d0442 0x10840564221841a 0x89c34b81dd0742))) (q (q (w 0x3ec436825109d6 0x20744218cff0ee2 0x1d0c4e982c506d6 0x9ec021802d00b6) (w 0x1c741868221068e 0x125c45481b70e5e 0x83406c80270206 0xba056c963024a)) (q (w 0x39c4277402f808a 0x94424a83d50b1a 0x28c5d78c6f0196 0x6dc37c8e2d0296) (w 0x11d44e684970e4a 0x258c09281728197 0x49406c830d008a 0x4a4106802f12c6)))) (q (q (q (w 0xaac18f816c805f 0x33fc716886d118e 0xc340ff817d1086 0x1cfc38e8963024a) (w 0x273424b88a9036e 0x6c03140d988ea 0x1144b181250037 0x258c092830d03fe)) (q (w 0x84094802f01b2 0xc0b4402f804a 0xbc0c38021015a 0x7c2056c045004a) (w 0x258c0928181010e 0x41c2308b88810f 0x177c17385590e36 0x21b424f856b0742))) (q (q (w 0x210c67f8e2d01f6 0x4f40be88590f96 0x22ec1f48139061a 0x6dc397871d08da) (w 0x11d44e684971152 0x8401780ad010e 0x210a043c045004a 0x32c17385dd0cba)) (q (w 0x94424f81651c2e 0x4e4058830d00ae 0x1bcc23688bb005e 0x125c39288a90916) (w 0xc10680870042 0x2b63a2809080af 0x22ec186813d0035 0x258c056805708da))))) (q (q (q (q (w 0x6e010802f010e 0x15e0ce810902c1 0x6e022801b0049 0x7644c88aef02c1) (w 0x42c251800506f2 0x7fc00185a9027e 0x22ec07e818b00e6 0x4e4236833b093e)) (q (w 0x258c09240878f86 0x6c017808703fe 0x258c0564087808a 0xbc00d808703fe) (w 0x204048401b8042 0x385c323402f815a 0x1d40c78202810f 0x168c06a81f319f6))) (q (q (w 0x175a03ac0030a2e 0xdc00f8127031e 0x1d44b185830b12 0x8400d80030262) (w 0xbe4b1802e8043 0x6e00d8021014d 0x8609880b51809 0x1d62a2854302e1)) (q (w 0x14e40aa83cf0815 0x624320899a8123 0x55c0ad813903c6 0x6e10a801a815b) (w 0xc7c3a084430f9d 0x124403980fd03a2 0x112c3a983730816 0x7e410283b309aa)))) (q (q (q (w 0x4ec00d845b0436 0x32e1e684428163 0x135437d87f50f9e 0x29cc102873f07fe) (w 0x35440db84d3099e 0x1e40bf831f00e6 0x6c058821303e2 0x142c22584ce8163)) (q (w 0x2c400783790816 0x282409d40b18036 0x1743d040d58006 0x2dc10284f11752) (w 0x31c22d81f9001a 0x84c0898bcd019a 0x20406a802b034e 0xae05889630036))) (q (q (w 0x17627a868d09a1 0x21605d80850135 0xf34155806d02e9 0x3fc5be816f0186) (w 0x32a036c48b0cfa 0x1c0428d1500e6 0x6c02781af00da 0x174081820d010e)) (q (w 0x279c240801b08b2 0x2c404081a70006 0xc2003c02b000a 0xe4c1cd805b00c2) (w 0x1cac3a985b71516 0x120424480070e02 0x116402e8103091a 0x69c040800313ce)))))) (q (q (q (q (q (w 0x6c058802b000a 0xed42974007804a 0x2d46d1402b8c3e 0x63c01581250236) (w 0x3042c480cd0426 0xc0178113018a 0x81c01a403192c6 0x3743a18437013a)) (q (w 0x40c0c0820f01e6 0xdcc36340358036 0x10dc66e87fd1582 0x3c1bc812080bb) (w 0xc401a813b00c3 0x83a01ac01b000e 0x339c3d04081843a 0x2e6c3a1811b0922))) (q (q (w 0x1bdc10780f301e2 0xc409d808119ba 0x20601381030036 0x26e107835b0211) (w 0x1404d80a5041d 0x1c01880350102 0x92201ac1030036 0x379a040c02d0e1a)) (q (w 0x122c33e818d0a06 0x23604687c88137 0x2d6c04d80730101 0x3fc3a18063005a) (w 0x5bc106808d0206 0x2e8c12440818062 0xd94420409b868e 0x1cc281409d908e)))) (q (q (q (w 0x1d0c01680630136 0x27404080f3030a 0x83409d8321011a 0x6c01880350206) (w 0x3fc5be402d800e 0xc4030802c8103 0x287a030c01b000e 0xa7402d85d500d2)) (q (w 0x1c0188061086e 0x18601a81030036 0x10e04c804300d9 0x301466381fd0491) (w 0xc4053802c80d3 0xd1a016c0070036 0x1b604280ff0322 0xd6c16182cf068d))) (q (q (w 0x10c081806c810b 0xc4027820d010e 0x63408f83cc8087 0x13c021807300b6) (w 0x10e018848b0cfa 0x1f243df8e710f81 0xb4053804280db 0x1c018803500c2)) (q (w 0x22c1a640078036 0x25c0d3402d81a6 0x69a016c079005a 0x1e003802d000a) (w 0x92010c01f0041 0xc0864007800e 0xde42858490805b 0x127c07e83cd094e))))) (q (q (q (q (w 0xd604687ca8063 0x4ec007802d0062 0x1c09c801b02b2 0xa12016c003041a) (w 0xc4e98c9f0906 0x16c0d64027804e 0x379425d85f5004e 0x61c081801b188e)) (q (w 0x9e0168003000e 0x6c24f874f0799 0x9c01a81870272 0x9e001820d000e) (w 0x1d52016c00f13c5 0xdcc295805b0d36 0x17473388d9053a 0x10dc016813b02b2))) (q (q (w 0x1c001801b004e 0x129c30a80c2804f 0x179c0fb8acd0926 0xb627a8c470c4e) (w 0x16143b883650edd 0x2b8c1e683230087 0x122c33e818b093e 0xb60168087006a)) (q (w 0x62c039801f00d1 0xf1202dc48b0cfa 0x165406f82af0756 0x13dc2f0857d0a76) (w 0x25ec3df899d04a2 0x1ed43e287c90f9e 0x44016821f00b6 0x4e400d81590276)))) (q (q (q (w 0x1c0c38103041a 0x11d44e684971152 0x3292008c003004e 0x72c099406181de) (w 0x12ec1b082df00c2 0x1862538c471bca 0x11ac25681670341 0x2b8c0218069894e)) (q (w 0x19f40c58061010e 0x127c1e680fd0916 0x125c392806d0272 0x10c3f6805a8087) (w 0x125c392801100da 0xc0818187004e 0x1c09c801b041a 0x6c3ff85308007))) (q (q (w 0x173c3de852e8023 0x131c0088125006e 0x6c2c480cd0142 0x2bbc0eb401192c6) (w 0xc0ac801b09ea 0xc403c4027800e 0x122c33e818b00e6 0x1f2c2ae85f28063)) (q (w 0x7c0db871d0062 0x4e400d80a104f6 0x9c00380030022 0x345407f8ec6803f) (w 0xf3425383230063 0x62c039806f0316 0x5e453580f4806f 0x199c11f824102f6)))))))) (q (q (q (q (q (q (q (w 0x6c402882e30356 0x7c40e782c5005a 0x127c0828013006e 0x19c409c801b0316) (w 0x7c245867d036e 0x9c03180030022 0x9c00d804f000e 0x1c0018011003e)) (q (w 0x4600180070192 0x2f2009c167027d 0x494009818f0056 0x4e4b180cd0b12) (w 0x2f3400984370f19 0x1e2009c9630036 0x67200fc12313ca 0x1cc00781630302))) (q (q (w 0x122c33e8123003e 0xe8426f8e3c801f 0x26742ae829f057e 0x1f3c4bd87cb0f82) (w 0x3c0c587c50f92 0x1cbc39f867d1152 0xfa40db848b092e 0x6a007c01f00e6)) (q (w 0x4c007802100ba 0x4400180070272 0x4640c08056801f 0x44007802f0006) (w 0x7e0c180308027 0x7c1e68b7d03e1 0x3f41e684a700d2 0x4e400d849f0316)))) (q (q (q (w 0x122c33e8003000e 0x4c0278011001e 0x44007802f0036 0x540b381e88027) (w 0x62c03988e30292 0x56245867d0272 0x144345840f09c9 0x114c2c5824301d6)) (q (w 0x15dc26a83d5089e 0x1b4737899d0982 0x1f243df87c1142a 0x1c9400980150f8a) (w 0xbc24584970de6 0x6c0018011001e 0x11401280070272 0x2f4428d4003842a))) (q (q (w 0x1f8a003c4971256 0x33a007c20f0302 0x4601c809f0542 0x2e2c6e88141152d) (w 0x2afc1cf83dd0022 0x26cc0cf8ab9081e 0xc7c03181d516ce 0x1c7424586f30cfa)) (q (w 0x10e45c74011836e 0x1f046f382ac8027 0x564c686fb09c6 0x4402280131716) (w 0x122c0db867d0e7e 0x5bc3a18063063e 0x50c08880ab0c16 0x3c106800312c6))))) (q (q (q (q (w 0x10e40a840118586 0x2b7c0388045081e 0x4e0b7831f0166 0x103c5c5801502a1) (w 0x1d0c56f8071008a 0xc7c0c180b300c6 0x1cfc245867d041a 0x440b78013036e)) (q (w 0x4600780030586 0x4e4d986fb0c71 0x57401f80f701c1 0x67c02a84930026) (w 0x44400681d516ce 0x4e18f81b70e7e 0x2b7458783d90325 0x18c0098439169e))) (q (q (w 0x4e3cd89631cc2 0x19f45c589b30df5 0xc7c0db873f0916 0x6c02280148037) (w 0x19f418f80631716 0x560db873f0916 0x4c00a87e302dd 0x258c0888e61001a)) (q (w 0x9343cd4013841a 0x4400480130046 0x146a008c00f0006 0x125c49583e300e6) (w 0x83400182a10072 0x182c08887430286 0x3c00880070286 0x170a009c003041a)))) (q (q (q (w 0x5601a8087011e 0x3c10680030026 0x1d341f140138022 0xa840028009007a) (w 0x8340038111001a 0x5400180110026 0x3c10680030022 0x6a44b181a4800b)) (q (w 0x3a44204007800a 0x3b5c434400d81ca 0x1d0426a819a801f 0xaac716800f001a) (w 0x69c0bf831f00ee 0x22a400281a903e2 0x1c23a89cd092e 0x334c6ec40058006))) (q (q (w 0x1e4dc89571c06 0x36684824f0975 0x4622180330315 0xb0c3f780090045) (w 0x83c0c089890a26 0x2600180050352 0x364c30b8ced00bd 0x1dd45bd843b1a7a)) (q (w 0x17a009c9571076 0x10ec69e81ed0412 0x54c3b440159a76 0x1f3400a876703d6) (w 0xbb200dc5710b76 0x2dec3c283270202 0x7e0478bd11426 0x543b58c3b0035)))))) (q (q (q (q (q (w 0x9ec009801f0f9a 0x22fc039808f00fa 0x240424b892b0b86 0x5600181e108ea) (w 0x4e151880d0025 0xee42c581ed063e 0x1cc047807d003e 0x442c4858302d6)) (q (w 0x78400a81b1041a 0x19f40fd85710006 0x24040db873f0916 0x19dc0b5401588ea) (w 0x86106801b8b06 0x1400489630029 0x28042bf8412802b 0x12dc3e081eb0f86))) (q (q (w 0x1f3c3e285710b76 0x1f0c64e807a8047 0x8c5e88b7b0082 0x6c10685c300e6) (w 0x326c60181b70e7e 0xc00a897b0f9e 0x144b181fb0012 0x19f40a38010802b)) (q (w 0x4624b892b0916 0x6e15782f305d1 0x864108814d0125 0x14e4275853b0c6e) (w 0x22a43f9886110d2 0x24040f0801b092e 0x15040e0402388ea 0x14e46f584250a76)))) (q (q (q (w 0x41408382190422 0x110c0a385c30022 0x6c24b88a91256 0x4623a890103c2) (w 0x178403882ab0165 0x103c21d853906ce 0xa741b18755061a 0x122c47d814f0866)) (q (w 0x11d44e684971152 0x1f6404a40278006 0xf0c128854f048e 0x20c429c82b90a76) (w 0x1f401388350146 0x440398089011e 0x22a400d80230bd2 0x11d44e68901092e))) (q (q (w 0xf12008c00303c2 0x15f4071859500a6 0xa62011c5c304a2 0x368c30185d7081e) (w 0x15943df82ed04f6 0xf0c00b836f0032 0x6c2ad82b90046 0x37ac29d86950bc2)) (q (w 0x1f243e7899d03c2 0x443da87c512f6 0x273448084971152 0x1400a800308ea) (w 0xd22002c0450012 0x24ac1cc400981fe 0x6440044011892e 0xb4c6f94005800a))))) (q (q (q (q (w 0x132004c1cf026e 0x24ac13340158706 0x10ec6b74017892e 0x103c202401b9a7a) (w 0x8340e683488047 0x9e00180ff0bf2 0x4043c2801b0ead 0x6e03981e700fa)) (q (w 0x13542498c9d0a5d 0x1046eb84570f86 0x170c00d87cf12f6 0xbe42c582ed041a) (w 0xd1c4d682f103de 0x11d4480802704f6 0x1409c800303c2 0x6a013c0ff0396))) (q (q (w 0x7c428987431b06 0x162c009873a8037 0xc7c0c385831766 0x7ec0f0801f0036) (w 0x6dc39f8963004e 0x127c0f384751202 0x19f40c580731a42 0x1409c80030916)) (q (w 0x61c49a83c68027 0x1f3c4bd834b063e 0x6dc39f80131936 0x4e4b18027000a) (w 0xbe43c88e310f29 0x834008401b85e2 0x6c07f81cf19be 0x6dc39789630202)))) (q (q (q (w 0x1409c8013093e 0x2df43bc40118006 0x443e5856d05ee 0x3fc00981b70e5e) (w 0xbec71887908023 0xd1c17d879505e2 0x4443a185f904f6 0x6dc39781f1041a)) (q (w 0x6c0c385228037 0x127c008810112c6 0xc00281390026 0x7e29181f08037) (w 0x343c73f87050ad9 0x61c08885f90e86 0x6dc39787cb041a 0x4c008801b003e))) (q (q (w 0x4600289630006 0x2cec2058073002d 0x11e413d83690966 0x1fbc26383d91646) (w 0x8340c386270c46 0x145c2d1800111ce 0x1622000c9630006 0xd2a009c18103a6)) (q (w 0x83400bc5f904f6 0x1cc1ab81810026 0x122c33e89630316 0xc00880050272) (w 0x2ecc50781b88027 0x6e3a281590772 0x4c3b282010f09 0x127c33e81011a42))))))) (q (q (q (q (q (q (w 0x4e400181e70916 0x75a009c011000a 0x9ac13d820d010a 0x8340ce401f84d2) (w 0x6040f085c3003e 0xf0464484be803f 0x10343e0840f073e 0x26541b5801b0816)) (q (w 0x258c00087cb0aba 0x1bcc0c080050272 0x22a40db871d0916 0x4743e14001892e) (w 0x8043bc83450037 0x7c039800117a2 0x4c0f084971256 0x600881810006))) (q (q (w 0x37ac275875d0029 0xa743aa830d0876 0x53c1b1843303c2 0xc0f084971152) (w 0x13ac2af804c8023 0x7843b7875d1bd6 0x1a5400a85548027 0x125c45487eb01f6)) (q (w 0x19743c7402783c2 0x34432e830c8057 0x4401380130056 0x34840f384971152) (w 0x20c039849f0202 0x4e4245867d0316 0xc002800103c2 0x37ac00a84ea8023)))) (q (q (q (w 0x78400888350fb2 0x127c0f384971152 0x122c33e818b0106 0xc00281390002) (w 0x178415c83c28023 0x17bc2e185e90a76 0x125c4548475139a 0xbb417881da802b)) (q (w 0x5413d8019180a 0x13ac23a89010aca 0x22a46f5855b03c2 0x10dc2794019892e) (w 0x364c00c838b081e 0x156c3e7899d0f8a 0xdac24b88a91bd6 0xae0f087c909d6))) (q (q (w 0x170400d868f082d 0x1409c85651656 0xe0c24588fb08da 0x8440e081e109d6) (w 0x26742f787c5006a 0x1ed423a89cd0f9e 0x1f246f587cb0ac2 0x4400084971152)) (q (w 0x2084203402d8006 0xe7c016807304be 0xac3e580351506 0x1f3c4ce84970e4a) (w 0x43e484eb06d6 0xae001801103c2 0xfbc00d8dc90f2d 0xdbc3e28015179e))))) (q (q (q (q (w 0x1efc00181e109d6 0x1f243e7899d0056 0x34ba008c0110002 0x560c0812f01da) (w 0x1dec00dc63709d5 0x804106878f0f16 0x9c004801303e2 0x125c4548181002a)) (q (w 0x78404181010c1a 0x127c69081e70316 0xc23688bb0272 0x60410580568027) (w 0x78400d820d002a 0x4c3da87c50f92 0xc00280110c1a 0x340f840018002))) (q (q (w 0x1600a81810012 0x69a000c0450001 0x40fa80098372 0x466a18000801b) (w 0xc0388b9b0165 0xa9c444834c8027 0x213c073882e802b 0x1a7c4d98ab903c2)) (q (w 0x6ca00dc96f08da 0x22013c0010302 0x6fc00081a714aa 0x2a008c0110002) (w 0x75c4ab80ad169a 0x70c0e381c5037a 0x56c0da81bb0372 0x4008815f02ae)))) (q (q (q (w 0x8340c380168017 0xc4b1815b169a 0x5e000801102be 0x65400e87b10269) (w 0x2bac249857511e2 0x26cc00d83770392 0x23ec3ce8017000a 0xc08b848b0de6)) (q (w 0x4008815f0272 0x1a7c00f40058016 0x2e0cc807308da 0x170a00dc3b90435) (w 0x1fa00fc1a5041a 0x15c402a8e0f00ea 0x170a015c9b30b8e 0xac42989f70042))) (q (q (w 0x16ec4b181b70e7e 0x2c4b1801b003e 0x3408a819900e6 0x1417088ef0006) (w 0x2c9c248400b8002 0x86c53985070806 0x6ec0cc807703f2 0xc03880130166)) (q (w 0x184c3b8400d85c2 0x9ac2a78ab9017e 0x1ac10681e102ee 0x1a7c00481a71366) (w 0xc3423a870708da 0x140008b730006 0xb840058027001a 0x152a004c001000a)))))) (q (q (q (q (q (w 0x399c048836b0152 0x11d43838ab9081e 0x1e244ea863c8027 0x24009892d03c2) (w 0x11b435783e91366 0xc013800d061a 0x1400588ef05c2 0x17046f540098002)) (q (w 0x78413481451572 0x1c1c236869f04a6 0x1a52009c9b308ea 0x103c733853906d6) (w 0xc3423a87071572 0x214c4d080188037 0x1cc009801b1092 0x2408a89b30332))) (q (q (w 0xc34013800d16e6 0x1400080030016 0x255c2c581708013 0x6f40eb858319f2) (w 0x70c0e381c51a4e 0x56c0da81bb0372 0x2e000815f02ae 0x6040eb857f1a11)) (q (w 0x122c77385c6801b 0x72c161800d1366 0x283c205839f0096 0x45c1bc879d11e2) (w 0x14001800b015e 0x240af81570272 0xe7c011400b8002 0x152c25f8ab906d6)))) (q (q (q (w 0x4e40c481b51a4e 0x122c379815702b6 0x2bc4f2400d82be 0x56c0af800b001a) (w 0x1400080030012 0x56c05c4005808a 0x4008815f02ae 0x1b44056890a8013)) (q (w 0x4aa005c15702b6 0xc0c0803b0fda 0xc7c074400d800a 0x242c0f880151bb6) (w 0x6240dc81c3038e 0x34008815702b6 0x43ce800103be 0x61c4b180488027))) (q (q (w 0x24ba00ac15f0256 0x30041ef850508e6 0x440af870f022e 0x2400a80050002) (w 0x4400680030026 0x3c43640098002 0x18c18f80db0346 0x1c1c236869f0256)) (q (w 0x1c4c4e2400f88ea 0x65438785b71322 0x45c0cb8029001e 0x3164004800b0f3a) (w 0x140af8003001a 0x162004c0010022 0x2400080050fda 0x60c3cd8216801f))))) (q (q (q (w 0x12ac07c812d0f62 0x43c0cb801d0e3e 0x20400780170016 0x440ab80050012) (w 0x19c57d40098002 0x7140e181e5000e 0x6dc39f815702b6 0x4008815f0006)) (q (w 0x4ac0c38352800f 0x57c00680650006 0x1400480010022 0x1406b80088017) (w 0x3fc2888006801f 0x194007812b0016 0x57c0028003001a 0xe00480010022))) (q (q (w 0x3164023898b11ed 0x70c0e380650d7e 0x2400186a30dce 0x440ad815f02ae) (w 0x128001000a 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h27 h31 h51 h55 h60 h61 h78 h80 h95 h96 h97 h107 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u115 := (R u51 Z2594 51)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have good : Claims4 f s2521993 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4026,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1008 82),Z1991,(R u60 Z3087 60)⟩,⟨Z310,Z1188,(R u123 (R u107 Z2199 107) 123),Z3488⟩,⟨(R u27 Z518 27),Z1464,(R Z2378 u78 78),Z3764⟩,⟨Z726,(R u34 Z1801 34),(R (R Z2747 u119 119) u125 125),Z3924⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4079,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1048,Z2026,(R (R Z3224 u125 125) u128 128)⟩,⟨Z334,(R u96 Z1225 96),(R u107 Z2250 107),Z3545⟩,⟨Z574,Z1506,Z2453,Z3828⟩,⟨Z782,Z1854,Z2779,(R Z3947 u78 78)⟩⟩,⟨⟨⟨Z185,Z4128,Z185,Z185⟩,(R u18 Z1082 18),Z2054,Z3320⟩,⟨Z376,(R (R Z1283 u91 91) u121 121),(R Z2302 u61 61),Z3613⟩,⟨Z622,(R Z1551 u78 78),(R u34 (R u18 Z2557 18) 34),Z3874⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1900 u97 97),Z2878,Z3971⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4151,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1135,(R u34 Z2119 34),Z3385⟩,⟨(R u65 Z434 65),(R u27 Z1343 27),Z2337,Z3686⟩,⟨Z663,(R u98 Z1737 98),(R u51 Z2654 51),Z3900⟩,⟨(R u51 (R u27 Z935 27) 51),(R u98 Z1943 98),(R (R Z2934 u59 59) u61 61),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4031 u121 121),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1012 82),(R (R Z2008 u111 111) u119 119),(R u60 (R Z3094 u59 59) 60)⟩,⟨Z317,(R u96 Z1210 96),(R u123 (R u107 Z2210 107) 123),Z3496⟩,⟨(R Z534 u43 43),(R (R Z1473 u31 31) u61 61),(R u63 Z2385 63),Z3789⟩,⟨(R Z747 u31 31),(R u98 Z1826 98),(R (R Z2752 u119 119) u125 125),Z3931⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4095,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1058,Z2034,(R Z3229 u128 128)⟩,⟨Z341,Z1231,(R u107 Z2258 107),Z3575⟩,⟨Z607,Z1510,Z2460,Z3835⟩,⟨Z790,Z1867,Z2787,(R Z3953 u78 78)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4133,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1094 18),Z2060,Z3325⟩,⟨Z389,(R u18 Z1299 18),Z2320,Z3635⟩,⟨Z628,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R u98 (R u82 Z2583 82) 98),Z3880⟩,⟨(R u82 Z906 82),(R u34 Z1906 34),(R Z2884 u55 55),Z3976⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4161,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2131 34),Z3427⟩,⟨(R u65 Z446 65),(R (R (R u27 Z1363 27) u31 31) u59 59),Z2343,Z3703⟩,⟨(R Z667 u78 78),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u60 Z2665 60),Z3909⟩,⟨(R (R Z967 u91 91) u115 115),Z1958,(R u60 Z2966 60),Z4008⟩⟩⟩,⟨⟨⟨⟨Z88,Z4055,Z88,Z88⟩,Z1027,Z2013,Z3195⟩,⟨Z322,Z1214,(R (R u107 Z2218 107) u111 111),Z3522⟩,⟨(R u107 Z545 107),Z1490,(R u63 Z2398 63),Z3806⟩,⟨Z761,(R u98 Z1836 98),Z2757,Z3936⟩⟩,⟨⟨⟨Z139,Z4106,Z139,Z139⟩,Z1069,Z2042,(R u63 Z3266 63)⟩,⟨Z345,Z1242,Z2277,Z3589⟩,⟨(R Z614 u80 80),(R Z1526 u32 32),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3859⟩,⟨(R u18 (R u1 Z836 1) 18),Z1877,Z2799,(R (R Z3958 u78 78) u121 121)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4138 u121 121),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1113 82),Z2074,Z3333⟩,⟨(R Z403 u80 80),(R u82 Z1319 82),(R (R Z2326 u111 111) u125 125),Z3642⟩,⟨Z633,(R u34 (R u1 Z1663 1) 34),(R u51 Z2604 51),Z3884⟩,⟨(R u82 Z912 82),(R u34 Z1916 34),(R (R Z2906 u119 119) u128 128),Z3981⟩⟩,⟨⟨(R (R Z298 u66 66) u78 78),(R Z1176 u95 95),(R u98 Z2151 98),Z3451⟩,⟨(R u65 Z452 65),Z1394,Z2356,Z3738⟩,⟨Z680,(R Z1768 u43 43),Z2700,Z3914⟩,⟨(R u18 Z981 18),Z1969,(R u60 Z2977 60),(R Z4012 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4060,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1039,Z2019,(R Z3200 u61 61)⟩,⟨Z330,Z1218,(R u60 Z2239 60),Z3539⟩,⟨(R Z559 u91 91),(R (R Z1497 u95 95) u125 125),Z2437,Z3817⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1840 98),Z2767,(R Z3941 u78 78)⟩⟩,⟨⟨⟨Z173,(R Z4111 u121 121),Z173,Z173⟩,Z1075,Z2046,(R u63 Z3272 63)⟩,⟨Z349,(R u27 Z1251 27),Z2294,Z3595⟩,⟨Z618,Z1533,(R u51 Z2499 51),Z3864⟩,⟨(R u82 (R u65 Z862 65) 82),Z1892,Z2805,Z3963⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4145,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1121 82),(R u107 Z2091 107),Z3341⟩,⟨(R u1 Z417 1),(R u82 Z1329 82),Z2331,Z3661⟩,⟨Z657,(R u34 Z1719 34),(R (R (R u51 Z2620 51) u55 55) u59 59),(R Z3896 u78 78)⟩,⟨(R u27 Z922 27),(R u98 Z1936 98),(R Z2911 u128 128),Z3993⟩⟩,⟨⟨Z305,(R (R Z1181 u95 95) u119 119),(R u98 Z2160 98),Z3463⟩,⟨(R (R Z510 u66 66) u78 78),(R u96 Z1432 96),Z2363,Z3758⟩,⟨Z692,(R u107 Z1790 107),(R (R Z2722 u55 55) u61 61),Z3919⟩,⟨(R u82 Z997 82),(R Z1983 u55 55),(R (R Z3015 u121 121) u124 124),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4027,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1009 82),Z1997,(R u60 Z3091 60)⟩,⟨Z314,Z1189,(R u123 (R u107 Z2204 107) 123),Z3489⟩,⟨(R u27 Z520 27),(R (R Z1469 u31 31) u61 61),(R Z2379 u78 78),Z3784⟩,⟨Z729,(R u34 Z1802 34),(R (R Z2748 u119 119) u125 125),Z3926⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4085,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1051,Z2028,(R (R Z3225 u125 125) u128 128)⟩,⟨Z335,(R u96 Z1226 96),(R u107 Z2253 107),Z3560⟩,⟨Z588,Z1507,Z2456,Z3829⟩,⟨Z784,Z1855,Z2781,(R Z3949 u78 78)⟩⟩,⟨⟨⟨Z186,Z4129,Z186,Z186⟩,(R u18 Z1083 18),Z2055,Z3321⟩,⟨Z377,(R (R Z1285 u91 91) u121 121),Z2307,Z3620⟩,⟨Z624,(R u96 Z1643 96),(R u34 (R u18 Z2560 18) 34),Z3875⟩,⟨(R u82 Z901 82),(R Z1901 u97 97),(R Z2880 u55 55),Z3972⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4152,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1141,(R u34 Z2122 34),Z3392⟩,⟨(R u65 Z437 65),(R u27 Z1344 27),Z2339,Z3690⟩,⟨Z664,(R u98 Z1739 98),(R u60 (R u51 Z2655 51) 60),Z3902⟩,⟨(R u51 Z936 51),(R u98 Z1944 98),(R (R Z2935 u59 59) u61 61),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4033,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1021,(R (R Z2009 u111 111) u119 119),(R u60 (R Z3096 u59 59) 60)⟩,⟨Z318,Z1211,(R u107 Z2211 107),Z3515⟩,⟨Z539,Z1478,(R u63 Z2390 63),Z3801⟩,⟨(R Z748 u31 31),(R u98 Z1827 98),Z2753,Z3932⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4097 u121 121),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1063,Z2039,(R u63 Z3235 63)⟩,⟨Z342,Z1235,Z2262,Z3577⟩,⟨Z611,Z1519,Z2461,Z3837⟩,⟨Z792,Z1868,Z2788,(R Z3954 u78 78)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4134,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1103 82),Z2063,Z3327⟩,⟨(R Z400 u80 80),(R u18 Z1303 18),(R (R Z2323 u111 111) u125 125),Z3637⟩,⟨Z630,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R u98 (R u82 Z2586 82) 98),Z3881⟩,⟨(R u82 Z907 82),(R u34 Z1910 34),Z2897,Z3977⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4162 u121 121),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2135 34),Z3432⟩,⟨(R u65 Z447 65),(R (R (R u27 Z1364 27) u31 31) u59 59),Z2344,Z3706⟩,⟨(R Z668 u78 78),Z1746,Z2692,Z3910⟩,⟨Z970,Z1959,(R u60 Z2968 60),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4056,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1032,Z2014,Z3197⟩,⟨Z323,Z1215,Z2223,Z3524⟩,⟨(R u107 Z547 107),(R Z1494 u95 95),(R u63 Z2402 63),Z3810⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1837 98),Z2761,(R Z3937 u121 121)⟩⟩,⟨⟨⟨Z141,Z4107,Z141,Z141⟩,Z1070,Z2043,(R u63 Z3267 63)⟩,⟨Z346,Z1245,Z2280,Z3591⟩,⟨Z615,(R u96 Z1527 96),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3860⟩,⟨(R u18 (R u1 Z838 1) 18),Z1880,Z2800,(R Z3960 u78 78)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4140,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1115 82),Z2083,Z3335⟩,⟨(R Z404 u80 80),(R u82 Z1323 82),(R (R Z2328 u111 111) u125 125),Z3644⟩,⟨Z634,(R u34 (R u1 Z1666 1) 34),(R (R (R u51 Z2615 51) u55 55) u59 59),Z3885⟩,⟨(R u82 Z914 82),(R u34 Z1917 34),(R (R Z2907 u119 119) u128 128),Z3982⟩⟩,⟨⟨Z300,(R (R Z1177 u95 95) u119 119),(R u98 Z2154 98),Z3456⟩,⟨Z455,(R u60 (R u27 Z1398 27) 60),Z2357,Z3739⟩,⟨Z681,(R u107 Z1777 107),Z2707,(R Z3915 u121 121)⟩,⟨(R u18 Z983 18),Z1971,(R u60 Z2978 60),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4061,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1043,Z2020,(R Z3201 u61 61)⟩,⟨Z331,(R u96 Z1222 96),(R u60 Z2240 60),Z3540⟩,⟨Z565,(R Z1498 u125 125),Z2439,Z3823⟩,⟨Z778,(R u98 Z1841 98),Z2768,(R Z3942 u78 78)⟩⟩,⟨⟨⟨Z174,Z4113,Z174,Z174⟩,Z1076,Z2047,Z3317⟩,⟨Z352,Z1260,(R Z2297 u61 61),Z3596⟩,⟨Z619,Z1535,(R (R (R Z2538 u97 97) u115 115) u121 121),Z3866⟩,⟨(R u82 (R u65 Z864 65) 82),Z1893,Z2859,Z3965⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4146,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1129,(R u107 Z2103 107),Z3359⟩,⟨(R u1 Z421 1),(R u82 Z1331 82),Z2332,Z3665⟩,⟨Z658,(R u34 (R Z1729 u2 2) 34),Z2647,Z3897⟩,⟨(R u51 Z924 51),(R u98 Z1937 98),Z2922,Z3994⟩⟩,⟨⟨Z306,Z1182,(R u98 Z2161 98),Z3464⟩,⟨(R (R Z511 u66 66) u78 78),(R u96 Z1437 96),Z2367,Z3760⟩,⟨Z695,(R (R Z1795 u97 97) u115 115),(R (R Z2724 u55 55) u61 61),Z3920⟩,⟨(R u82 Z998 82),(R Z1984 u55 55),(R Z3017 u124 124),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4029,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1010 82),(R (R Z2005 u111 111) u119 119),(R u60 (R Z3092 u59 59) 60)⟩,⟨Z315,Z1192,(R u107 Z2205 107),Z3491⟩,⟨(R u27 Z524 27),(R (R Z1470 u31 31) u61 61),(R Z2380 u78 78),Z3786⟩,⟨Z735,(R u34 Z1810 34),(R Z2749 u119 119),Z3928⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4088,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1052,Z2029,(R (R Z3226 u125 125) u128 128)⟩,⟨Z336,Z1227,(R u107 Z2254 107),Z3572⟩,⟨Z590,Z1508,Z2458,Z3830⟩,⟨Z786,Z1862,Z2782,(R Z3951 u78 78)⟩⟩,⟨⟨⟨Z187,(R Z4130 u121 121),Z187,Z187⟩,(R u18 Z1087 18),Z2057,Z3323⟩,⟨Z385,Z1288,Z2309,Z3632⟩,⟨Z625,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u34 (R u18 Z2561 18) 34),Z3876⟩,⟨(R u82 Z902 82),(R Z1903 u97 97),(R Z2881 u55 55),Z3973⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4158,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2125 34),Z3397⟩,⟨(R u65 Z440 65),(R u27 Z1349 27),Z2341,Z3691⟩,⟨(R Z665 u78 78),(R u98 Z1740 98),(R u60 (R u51 Z2656 51) 60),Z3906⟩,⟨Z949,(R u98 Z1948 98),(R (R Z2938 u59 59) u61 61),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4051,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1023,(R (R Z2010 u111 111) u119 119),Z3177⟩,⟨Z319,Z1212,(R u123 (R u107 Z2212 107) 123),Z3517⟩,⟨(R u107 Z542 107),Z1479,(R u63 Z2392 63),Z3803⟩,⟨(R Z749 u31 31),(R u98 Z1828 98),Z2755,Z3933⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4104,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1064,Z2040,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z343,(R u27 Z1236 27),Z2267,Z3578⟩,⟨(R Z612 u80 80),Z1520,Z2472,Z3854⟩,⟨Z795,Z1872,Z2793,(R Z3956 u78 78)⟩⟩,⟨⟨⟨Z194,Z4136,Z194,Z194⟩,(R u82 Z1107 82),Z2064,Z3328⟩,⟨(R Z401 u80 80),(R u18 Z1306 18),(R Z2324 u111 111),Z3639⟩,⟨Z631,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R u98 (R u82 Z2587 82) 98),Z3882⟩,⟨(R u82 Z909 82),(R u34 Z1911 34),Z2898,(R Z3978 u121 121)⟩⟩,⟨⟨⟨Z244,Z4164,Z244,Z244⟩,Z1156,(R u98 Z2145 98),Z3437⟩,⟨(R u65 Z449 65),(R (R (R u27 Z1366 27) u31 31) u59 59),Z2345,Z3733⟩,⟨(R Z669 u78 78),(R u51 Z1752 51),(R (R Z2695 u115 115) u124 124),Z3911⟩,⟨(R u18 Z972 18),Z1962,(R u60 Z2969 60),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4057,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1037,Z2016,(R Z3198 u61 61)⟩,⟨Z328,(R u96 Z1216 96),(R u60 Z2235 60),Z3536⟩,⟨(R u107 Z551 107),(R (R Z1495 u95 95) u125 125),Z2435,Z3813⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1838 98),Z2762,Z3939⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4109,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1072,Z2044,(R u63 (R u60 Z3269 60) 63)⟩,⟨Z347,(R u27 Z1247 27),Z2285,Z3593⟩,⟨(R Z616 u80 80),(R u96 Z1528 96),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3861⟩,⟨(R u18 (R u1 Z840 1) 18),Z1881,Z2802,Z3961⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4143,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1119 82),(R Z2086 u43 43),Z3337⟩,⟨(R Z405 u80 80),(R u82 Z1325 82),Z2329,Z3647⟩,⟨Z643,(R u34 (R u1 Z1668 1) 34),(R (R (R u51 Z2616 51) u55 55) u59 59),Z3886⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1922 34),(R (R Z2909 u119 119) u128 128),Z3985⟩⟩,⟨⟨Z302,(R (R Z1179 u95 95) u119 119),(R u98 Z2157 98),Z3460⟩,⟨(R Z483 u2 2),(R u60 (R u27 Z1403 27) 60),Z2358,Z3745⟩,⟨Z687,Z1779,Z2710,Z3917⟩,⟨(R u18 Z985 18),(R Z1979 u55 55),Z3010,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4062 u121 121),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1044,Z2021,Z3222⟩,⟨Z332,(R u96 Z1223 96),(R u60 Z2242 60),Z3542⟩,⟨Z571,(R (R Z1499 u95 95) u125 125),Z2446,Z3826⟩,⟨Z779,Z1850,Z2776,(R Z3943 u78 78)⟩⟩,⟨⟨⟨Z175,Z4124,Z175,Z175⟩,(R u18 Z1077 18),Z2051,Z3318⟩,⟨Z353,Z1267,(R Z2299 u61 61),Z3598⟩,⟨Z620,(R u96 Z1539 96),Z2541,Z3868⟩,⟨(R u82 (R u65 Z866 65) 82),Z1894,Z2871,Z3967⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4147 u121 121),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1130,(R (R Z2115 u97 97) u121 121),Z3372⟩,⟨(R u1 Z423 1),(R u82 Z1332 82),Z2333,Z3670⟩,⟨Z659,(R u98 Z1735 98),(R u60 (R u51 Z2652 51) 60),Z3898⟩,⟨(R u51 (R u27 Z926 27) 51),(R u98 Z1938 98),Z2932,Z3998⟩⟩,⟨⟨Z308,Z1185,Z2166,Z3465⟩,⟨Z512,(R (R Z1444 u91 91) u124 124),Z2369,Z3762⟩,⟨Z724,Z1799,(R (R Z2726 u55 55) u61 61),Z3921⟩,⟨(R u82 Z1000 82),Z1985,(R u60 Z3085 60),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4030,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1011 82),(R Z2006 u111 111),(R u60 (R Z3093 u59 59) 60)⟩,⟨Z316,(R Z1208 u32 32),(R u123 (R u107 Z2206 107) 123),Z3495⟩,⟨(R u27 Z529 27),(R (R Z1471 u31 31) u61 61),(R Z2381 u78 78),Z3787⟩,⟨(R Z745 u31 31),(R u34 Z1811 34),(R (R Z2750 u119 119) u125 125),Z3930⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4093,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1053,Z2031,(R (R Z3227 u125 125) u128 128)⟩,⟨Z340,(R u96 Z1228 96),(R u107 Z2256 107),Z3574⟩,⟨Z599,Z1509,Z2459,Z3833⟩,⟨Z788,Z1866,Z2783,(R Z3952 u78 78)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4132,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1089 18),Z2059,Z3324⟩,⟨Z386,(R u18 Z1290 18),Z2311,Z3633⟩,⟨Z626,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u98 (R u82 Z2577 82) 98),Z3879⟩,⟨(R u82 Z903 82),Z1905,(R Z2883 u55 55),Z3974⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4159 u121 121),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2128 34),Z3412⟩,⟨(R u65 Z443 65),(R u27 Z1355 27),Z2342,Z3697⟩,⟨(R Z666 u78 78),(R u98 Z1742 98),(R u60 Z2664 60),Z3908⟩,⟨(R (R Z965 u91 91) u115 115),(R u98 Z1950 98),Z2965,Z4007⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4053,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1025,Z2011,Z3194⟩,⟨Z320,(R u96 Z1213 96),(R u123 (R u107 Z2216 107) 123),Z3521⟩,⟨Z543,Z1481,(R u63 Z2396 63),Z3805⟩,⟨(R Z750 u31 31),(R u98 Z1829 98),Z2756,Z3935⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4105,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1065,Z2041,(R u63 (R u60 Z3265 60) 63)⟩,⟨Z344,(R u27 Z1239 27),Z2276,Z3579⟩,⟨(R Z613 u80 80),(R Z1521 u32 32),(R (R Z2482 u111 111) u128 128),Z3858⟩,⟨(R u18 (R u1 Z833 1) 18),Z1875,Z2794,(R Z3957 u78 78)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4137,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1109 82),Z2070,Z3331⟩,⟨Z402,(R u82 Z1316 82),(R (R Z2325 u111 111) u125 125),Z3641⟩,⟨Z632,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u51 Z2597 51),Z3883⟩,⟨(R u82 Z910 82),(R u34 Z1912 34),Z2901,Z3980⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4166 u121 121),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1158,(R u98 Z2148 98),Z3445⟩,⟨(R u65 Z450 65),(R (R (R u27 Z1367 27) u31 31) u59 59),Z2354,Z3735⟩,⟨Z678,(R u51 Z1765 51),(R (R Z2697 u115 115) u124 124),Z3913⟩,⟨(R u18 Z974 18),Z1965,Z2972,(R Z4011 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4058,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1038,Z2017,(R Z3199 u61 61)⟩,⟨Z329,(R u96 Z1217 96),Z2236,Z3538⟩,⟨(R u107 Z556 107),(R (R Z1496 u95 95) u125 125),Z2436,Z3816⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1839 98),Z2763,(R Z3940 u78 78)⟩⟩,⟨⟨⟨Z172,Z4110,Z172,Z172⟩,Z1074,Z2045,(R u63 (R u60 Z3270 60) 63)⟩,⟨Z348,(R u27 Z1248 27),Z2287,Z3594⟩,⟨(R Z617 u80 80),(R u96 Z1530 96),Z2488,Z3862⟩,⟨(R u82 (R u65 Z859 65) 82),Z1886,Z2804,Z3962⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4144,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1120 82),(R Z2088 u43 43),Z3339⟩,⟨Z406,(R u82 Z1328 82),Z2330,Z3651⟩,⟨Z656,(R u34 (R u1 Z1669 1) 34),(R (R (R u51 Z2619 51) u55 55) u59 59),Z3895⟩,⟨Z917,(R u98 Z1932 98),(R (R Z2910 u119 119) u128 128),Z3986⟩⟩,⟨⟨Z303,(R (R Z1180 u95 95) u119 119),(R u98 Z2158 98),Z3462⟩,⟨Z489,(R u60 (R u27 Z1404 27) 60),Z2361,Z3756⟩,⟨Z690,(R u107 Z1781 107),(R (R Z2721 u55 55) u61 61),(R Z3918 u78 78)⟩,⟨Z995,(R Z1982 u55 55),(R (R Z3013 u121 121) u124 124),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4064,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1046,Z2025,Z3223⟩,⟨Z333,Z1224,(R u60 Z2243 60),Z3543⟩,⟨Z572,Z1500,Z2448,Z3827⟩,⟨Z781,Z1852,Z2778,(R Z3945 u78 78)⟩⟩,⟨⟨⟨Z184,Z4126,Z184,Z184⟩,(R u18 Z1081 18),Z2052,Z3319⟩,⟨Z363,(R Z1282 u91 91),(R Z2300 u61 61),Z3604⟩,⟨Z621,(R u96 Z1541 96),(R u34 (R u18 Z2551 18) 34),Z3873⟩,⟨(R u18 Z894 18),Z1898,Z2872,Z3969⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4148 u121 121),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1132,Z2117,Z3384⟩,⟨(R u1 Z426 1),(R u82 Z1334 82),Z2335,Z3684⟩,⟨Z660,(R u98 Z1736 98),(R u51 Z2653 51),Z3899⟩,⟨(R u27 Z934 27),(R u98 Z1942 98),(R (R Z2933 u59 59) u61 61),Z3999⟩⟩,⟨⟨Z309,Z1186,(R u107 Z2198 107),Z3467⟩,⟨(R u27 Z515 27),Z1447,(R Z2377 u78 78),Z3763⟩,⟨Z725,(R u34 Z1800 34),Z2736,Z3922⟩,⟨(R u82 Z1007 82),Z1988,(R u60 Z3086 60),Z4025⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
