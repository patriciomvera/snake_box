import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2577738 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 136901614297241) (lf 576512435524599840) (lf 128653061865496)) (node (lf 10403094675) (lf 1859779) (lf 7584211023) (lf 136351925076026)) (node (lf 6936696433977169445004) (lf 8781650092566125265038) (lf 66528440393785) (lf 6936696433977169445004)) (node (lf 35737416622125) (lf 999917878962176150) (lf 1056881) (lf 35737416622125))) (node (node (lf 11208417415) (lf 1548349) (lf 16040878279) (lf 133051376877596)) (node (lf 118207768879251) (lf 14430101703) (lf 4722875450107657584688) (lf 737347)) (node (lf 1318945) (lf 132505178579089) (lf 136904768684216) (lf 1318945)) (node (lf 16308953267) (lf 136903762043093) (lf 3195205) (lf 16308953267))) (node (node (lf 13624500363) (lf 16980123837) (lf 136905372803273) (lf 1597486)) (node (lf 48932092911641) (lf 15638143177) (lf 4501537041969656250418) (lf 133054732320846)) (node (lf 88521223381137) (lf 963886882651390098) (lf 4722929499901061333052) (lf 88521223381137)) (node (lf 2007229) (lf 4501428942933745877066) (lf 3252619) (lf 2007229))) (node (node (lf 1187857) (lf 106115557171361) (lf 1062978719843958954) (lf 12214550582)) (node (lf 50031738707979) (lf 15906513101) (lf 139104664576213) (lf 15704342629)) (node (lf 7046897705) (lf 14832803989) (lf 1007711) (lf 7046897705)) (node (lf 101167352037526) (lf 138553297830044) (lf 131951059927056) (lf 101167352037526)))) (node (node (node (lf 1204363) (lf 136902151184537) (lf 13060808269526108487714) (lf 138548666662936)) (node (lf 14161207443) (lf 1745091) (lf 7449731119) (lf 113262583201856)) (node (lf 8117414157133615890572) (lf 5436465225) (lf 66527500640313) (lf 8117414157133615890572)) (node (lf 62125695688721) (lf 1777753) (lf 3293443) (lf 62125695688721))) (node (node (lf 110511187370119) (lf 68723570860077) (lf 130857454813382) (lf 12214255651)) (node (lf 100615582834823) (lf 7896134315035445444742) (lf 132507057856721) (lf 16107044931)) (node (lf 2214830097) (lf 1080978823360118928) (lf 8389615707) (lf 2214830097)) (node (lf 102816619585683) (lf 136903762043033) (lf 3211591) (lf 102816619585683))) (node (node (lf 112160656171146) (lf 4362592315) (lf 4501501009324950700106) (lf 827438)) (node (lf 119309428007063) (lf 58829979639883) (lf 134156727894226) (lf 14362124374)) (node (lf 864779649611399312) (lf 5973385299) (lf 139104664527037) (lf 864779649611399312)) (node (lf 65424767508531) (lf 1810525) (lf 83572547584016) (lf 65424767508531))) (node (node (lf 97317584773263) (lf 106115490054320) (lf 68726792478765) (lf 133053121708086)) (node (lf 102814874558611) (lf 8707854109071898132620) (lf 16712114389) (lf 133056611369066)) (node (lf 129205167022219) (lf 48934106587207) (lf 909375) (lf 129205167022219)) (node (lf 35737953558553) (lf 778319) (lf 85772107743256) (lf 35737953558553)))) (node (node (node (lf 2617368583) (lf 4501284810151336165402) (lf 860261) (lf 105563585773596)) (node (lf 7748434236364146507923) (lf 116561924391106) (lf 1958123) (lf 131954281152576)) (node (lf 14966546583) (lf 7583965261) (lf 4722911483302723125304) (lf 14966546583)) (node (lf 12886352016) (lf 5973401625) (lf 3195173) (lf 12886352016))) (node (node (lf 2885902347) (lf 68723839311901) (lf 130857051930790) (lf 16107044899)) (node (lf 14429642899) (lf 7047159881) (lf 1085498367919587504) (lf 16643981379)) (node (lf 4362346521) (lf 63228026200147) (lf 8255332411) (lf 4362346521)) (node (lf 1515699) (lf 977398781112287384) (lf 3318163) (lf 1515699))) (node (node (lf 9731956875) (lf 4228341807) (lf 131407546245347) (lf 16643981358)) (node (lf 7969822190145161576596) (lf 927853687049044106) (lf 133605831098546) (lf 136353804124246)) (node (lf 1315106069726691362) (lf 7852499029) (lf 139104060407996) (lf 1315106069726691362)) (node (lf 4353710855362368028694) (lf 6241869853) (lf 102264245534736) (lf 4353710855362368028694))) (node (node (lf 6493974569610265067656) (lf 1597507) (lf 139104127639757) (lf 12482797626)) (node (lf 837755303000948874) (lf 4058707078566841499662) (lf 8121147479) (lf 136355548954736)) (node (lf 7315365933) (lf 4353854988144777674774) (lf 1949918) (lf 7315365933)) (node (lf 66524816023593) (lf 14967038159) (lf 102264782405656) (lf 66524816023593)))) (node (node (node (lf 13355786375) (lf 103366643826858) (lf 15638225095) (lf 117658213859356)) (node (lf 954848893111279762) (lf 12027664485213765386246) (lf 62129856716849) (lf 13825065027)) (node (lf 122056529363094) (lf 132505178595533) (lf 136904835801273) (lf 122056529363094)) (node (lf 63225878470707) (lf 8120901705) (lf 3162419) (lf 63225878470707))) (node (node (lf 11476787339) (lf 12685107357) (lf 13282196222757233557544) (lf 12214255662)) (node (lf 14429905047) (lf 13490512009) (lf 1990771) (lf 117661569302606)) (node (lf 12953329821) (lf 133605092925651) (lf 2072701) (lf 12953329821)) (node (lf 1548473) (lf 67626206978131) (lf 3342697) (lf 1548473))) (node (node (lf 13892722831) (lf 4722659250934311747632) (lf 131407411962027) (lf 12214362166)) (node (lf 1269787) (lf 14027432139) (lf 13724918087124272316500) (lf 16107044954)) (node (lf 12215181446) (lf 14295916693) (lf 1056879) (lf 12215181446)) (node (lf 828762948696850582) (lf 139103053652125) (lf 113259361976336) (lf 828762948696850582))) (node (node (lf 1812127763) (lf 811075) (lf 138554371817676) (lf 12482986042)) (node (lf 121506572230805) (lf 8781650092566125297862) (lf 7986667575) (lf 138555109113976)) (node (lf 4058562945784431853582) (lf 122610110881991) (lf 8658067521) (lf 4058562945784431853582)) (node (lf 12416639129) (lf 5973352481) (lf 113259898847256) (lf 12416639129))))) (node (node (node (node (lf 1138823) (lf 12953526425) (lf 576512435256164384) (lf 131951596797976)) (node (lf 12013707411) (lf 11953940565911115726914) (lf 7584210991) (lf 138550948364346)) (node (lf 8117288054694580748428) (lf 8781650092016033906830) (lf 66528440295513) (lf 8117288054694580748428)) (node (lf 35737416622121) (lf 972895731106496662) (lf 8657969217) (lf 35737416622121))) (node (node (lf 13355901063) (lf 35738222026797) (lf 16040878247) (lf 136349911810076)) (node (lf 10268893319) (lf 118211393151111) (lf 132507192107241) (lf 1597530)) (node (lf 35736342732825) (lf 132505178546321) (lf 1121530463204868280) (lf 35736342732825)) (node (lf 12550824083) (lf 119311441764505) (lf 3227973) (lf 12550824083))) (node (node (lf 86321394720907) (lf 139101174472861) (lf 136355549880520) (lf 13825065006)) (node (lf 3246879176145877778440) (lf 14564270217) (lf 134706483716307) (lf 136353267253326)) (node (lf 106113677893785) (lf 1089987672217763986) (lf 4722929499901061201980) (lf 106113677893785)) (node (lf 2007189) (lf 4501428942933745877018) (lf 3342711) (lf 2007189))) (node (node (lf 97316511015053) (lf 106115557105825) (lf 1071985919098699946) (lf 12214640694)) (node (lf 10537361555) (lf 15906611405) (lf 16980549875) (lf 16107044965)) (node (lf 7046766601) (lf 16443416725) (lf 1007679) (lf 7046766601)) (node (lf 100617260679318) (lf 1826911) (lf 133050571571216) (lf 100617260679318)))) (node (node (node (lf 1597579) (lf 1531963) (lf 16309379299) (lf 10469359644)) (node (lf 12013756563) (lf 1679561) (lf 16175194347) (lf 117660629778496)) (node (lf 10805797007) (lf 7583965263) (lf 4722911483303528562776) (lf 10805797007)) (node (lf 35737416572945) (lf 5973401685) (lf 3326211) (lf 35737416572945))) (node (node (lf 110511187435657) (lf 68723570860061) (lf 130857454813350) (lf 12885426211)) (node (lf 118207768879239) (lf 1646665) (lf 132507057856689) (lf 16107724912)) (node (lf 4362346525) (lf 1080978823360086160) (lf 8389615675) (lf 4362346525)) (node (lf 133603213631667) (lf 136903762026649) (lf 3293511) (lf 133603213631667))) (node (node (lf 1171471) (lf 4362592311) (lf 4501501009324950700074) (lf 15704342574)) (node (lf 119309428007061) (lf 129206509478091) (lf 134156727894194) (lf 128657222615126)) (node (lf 319523) (lf 6241820755) (lf 139104597410012) (lf 319523)) (node (lf 65424767508519) (lf 6241869909) (lf 85771570872336) (lf 65424767508519))) (node (node (lf 114909770817679) (lf 106115490054304) (lf 110016382146554406048989228) (lf 136351656640566)) (node (lf 102814874558603) (lf 1695823) (lf 16980549845) (lf 136355146301546)) (node (lf 12483649674) (lf 65426915254343) (lf 778303) (lf 12483649674)) (node (lf 66524816023607) (lf 6376087639) (lf 10200834072) (lf 66524816023607)))) (node (node (node (lf 4764852231) (lf 103916399648923) (lf 893029) (lf 10469531676)) (node (lf 86321931657363) (lf 1630279) (lf 16040943823) (lf 133053792796736)) (node (lf 14966546575) (lf 5436448785) (lf 136905641238745) (lf 14966546575)) (node (lf 16107700401) (lf 66526426882073) (lf 3309861) (lf 16107700401))) (node (node (lf 9597722763) (lf 12953559227) (lf 1908841) (lf 16241279011)) (node (lf 118209782145171) (lf 14027399367) (lf 1085498367919390896) (lf 16644595832)) (node (lf 4362346513) (lf 63228026216531) (lf 8255266907) (lf 4362346513)) (node (lf 1548467) (lf 1117012018962530456) (lf 3309923) (lf 1548467))) (node (node (lf 113809185431691) (lf 4228309039) (lf 131407546245291) (lf 16912449582)) (node (lf 7969822186296669536392) (lf 1053955576127045770) (lf 2007157) (lf 138552827412566)) (node (lf 1368103) (lf 14564368595) (lf 1139544861982818492) (lf 1368103)) (node (lf 4353710854812276670486) (lf 68725718605853) (lf 105562780467216) (lf 4353710854812276670486))) (node (node (lf 7674566190327676371080) (lf 581699) (lf 139104396091597) (lf 13087752250)) (node (lf 121506840682651) (lf 4058707078566841466894) (lf 8121147447) (lf 138554572243056)) (node (lf 61026184060971) (lf 122610110882003) (lf 8658067577) (lf 61026184060971)) (node (lf 66524816023577) (lf 1827031) (lf 105563317338136) (lf 66524816023577)))) (node (node (node (lf 10134610055) (lf 103366643826842) (lf 15638225063) (lf 10469720092)) (node (lf 1237015) (lf 13893181639) (lf 4722875450107926216784) (lf 13826023502)) (node (lf 122056529363086) (lf 114912858316945) (lf 136905574121688) (lf 122056529363086)) (node (lf 11289920813158002606098) (lf 5973286937) (lf 3211577) (lf 11289920813158002606098))) (node (node (lf 13624270987) (lf 16980091067) (lf 16712081641) (lf 12482723886)) (node (lf 118209782145159) (lf 14564335817) (lf 4501537042520553046098) (lf 13825163342)) (node (lf 10805780625) (lf 118211795902611) (lf 68727732084829) (lf 10805780625)) (node (lf 1515669) (lf 51133398278171) (lf 3244397) (lf 1515669))) (node (node (lf 13892706443) (lf 4722659250934311747616) (lf 1071986469458690250) (lf 13087719478)) (node (lf 32437539397651) (lf 14832738507) (lf 139104933028083) (lf 16241279066)) (node (lf 3825541159) (lf 14832836821) (lf 1056831) (lf 3825541159)) (node (lf 101167352135846) (lf 138553297895628) (lf 117657408552976) (lf 101167352135846))) (node (node (lf 3422773267) (lf 1630403) (lf 138554573168844) (lf 128655343566906)) (node (lf 103914386186381) (lf 8191291231262545068174) (lf 13798705064518622036022) (lf 103914386186381)) (node (lf 4058562945784431820814) (lf 119311441649815) (lf 8658034801) (lf 4058562945784431820814)) (node (lf 16711622839) (lf 576512435524665424) (lf 117657945423896) (lf 16711622839))))) (node (node (node (node (lf 1204359) (lf 16711688377) (lf 1859683) (lf 133051108442136)) (node (lf 10403111059) (lf 1646787) (lf 7449960527) (lf 12885450816)) (node (lf 8117414157133615939732) (lf 1712209) (lf 66528306077785) (lf 8117414157133615939732)) (node (lf 35737416622097) (lf 999917878962077846) (lf 1056833) (lf 35737416622097))) (node (node (lf 13356032135) (lf 35738222026781) (lf 15235342503) (lf 138548935098396)) (node (lf 12282175639) (lf 13893165191) (lf 132507192107185) (lf 15704342595)) (node (lf 2214830105) (lf 1080978823360118984) (lf 8389615731) (lf 2214830105)) (node (lf 16308986035) (lf 136903762043081) (lf 3293509) (lf 16308986035))) (node (node (lf 112710479126669) (lf 16980091037) (lf 1925227) (lf 14362001454)) (node (lf 119307817394327) (lf 15638012041) (lf 134706483716275) (lf 138552290541646)) (node (lf 106113677893777) (lf 1089988771729391762) (lf 4722929499900524331068) (lf 106113677893777)) (node (lf 1098981675520901268) (lf 4501428942933745811482) (lf 3187075) (lf 1098981675520901268))) (node (node (lf 114908697059469) (lf 106115288670369) (lf 1941613) (lf 128655075131446)) (node (lf 10537361547) (lf 14832738445) (lf 139104933028053) (lf 16241279077)) (node (lf 1400875) (lf 9003002018649834406036) (lf 974959) (lf 1400875)) (node (lf 1515577) (lf 778331) (lf 136349106503696) (lf 1515577)))) (node (node (node (lf 1597587) (lf 4501284810151336230954) (lf 133056612294850) (lf 100066027552796)) (node (lf 14161240211) (lf 1745097) (lf 1974511) (lf 12885639232)) (node (lf 14966595739) (lf 5436465169) (lf 4722911483303528562744) (lf 14966595739)) (node (lf 62126769446929) (lf 5973401673) (lf 3350935) (lf 62126769446929))) (node (node (lf 109960827576454) (lf 35738221912093) (lf 127558517047462) (lf 14362001443)) (node (lf 118209782161559) (lf 5973352521) (lf 132507057660081) (lf 16241279043)) (node (lf 35736342700049) (lf 1728595) (lf 8255332459) (lf 35736342700049)) (node (lf 133602945163411) (lf 136903761928345) (lf 3162451) (lf 133602945163411))) (node (node (lf 43433863553039) (lf 4362592303) (lf 4501501009324950503466) (lf 16107044910)) (node (lf 6789122479188201341064) (lf 129206375243915) (lf 134156727763122) (lf 131955757547606)) (node (lf 417827) (lf 7852433491) (lf 139104597409980) (lf 417827)) (node (lf 4353710855362368127014) (lf 6241869901) (lf 9664053264) (lf 4353710855362368127014))) (node (node (lf 114910844559501) (lf 106115489988768) (lf 139104396091627) (lf 138550679928886)) (node (lf 12550627475) (lf 61028331806795) (lf 1135043461982863572) (lf 138554169589866)) (node (lf 15704875146) (lf 4353854988144777773126) (lf 4722915986902753198142) (lf 15704875146)) (node (lf 66524279136281) (lf 6376087631) (lf 10200924184) (lf 66524279136281)))) (node (node (node (lf 9597689991) (lf 103916399583387) (lf 958565) (lf 13087506460)) (node (lf 10537345173) (lf 47834058006599) (lf 1958095) (lf 136352327729216)) (node (lf 87971266216078) (lf 7583965257) (lf 136905641238713) (lf 87971266216078)) (node (lf 16107577488) (lf 8120901717) (lf 3326245) (lf 16107577488))) (node (node (lf 10403029131) (lf 106115557187741) (lf 66528037642313) (lf 16643981347)) (node (lf 12282159239) (lf 14564270279) (lf 1085498367650955440) (lf 16912449603)) (node (lf 10805813401) (lf 50033618214931) (lf 8255266875) (lf 10805813401)) (node (lf 1466517) (lf 1117012018962432152) (lf 3342691) (lf 1466517))) (node (node (lf 9731956871) (lf 1581121) (lf 130307900334251) (lf 102266795671606)) (node (lf 7969822190145161576584) (lf 6241787981) (lf 68727597867123) (lf 827482)) (node (lf 10846928731713944436742) (lf 14832804051) (lf 1056891) (lf 10846928731713944436742)) (node (lf 101717107957927) (lf 8389369885) (lf 9664225296) (lf 101717107957927))) (node (node (lf 7674638256168252850316) (lf 614467) (lf 138554573168874) (lf 113262180548666)) (node (lf 86322065875085) (lf 4058707078016750108686) (lf 7986896983) (lf 136355683172466)) (node (lf 61026184060967) (lf 119311441748167) (lf 8658067569) (lf 61026184060967)) (node (lf 11511308765289750265880) (lf 1827023) (lf 10201096216) (lf 11511308765289750265880)))) (node (node (node (lf 11208351879) (lf 103366643761306) (lf 16040927399) (lf 128653330300956)) (node (lf 47832447000599) (lf 14430052551) (lf 4722875450107926216752) (lf 14362001475)) (node (lf 122056529330318) (lf 132505178595529) (lf 136905574121656) (lf 122056529330318)) (node (lf 12550856883) (lf 8120901657) (lf 3350935) (lf 12550856883))) (node (node (lf 11476885643) (lf 139100906021021) (lf 16175145161) (lf 12885426222)) (node (lf 7896026202252887867526) (lf 15638077641) (lf 4501537042520553046066) (lf 128656685744206)) (node (lf 12953329817) (lf 133604958691475) (lf 68727732084797) (lf 12953329817)) (node (lf 2007225) (lf 67626206978123) (lf 3309941) (lf 2007225))) (node (node (lf 13892706439) (lf 4722659250934311682080) (lf 1071986469458690218) (lf 113261912113206)) (node (lf 50031738724379) (lf 15906480331) (lf 136905641320661) (lf 16643981402)) (node (lf 3825606697) (lf 16443449557) (lf 1007735) (lf 3825606697)) (node (lf 101167352135830) (lf 121510263619740) (lf 9664413712) (lf 101167352135830))) (node (node (lf 5570256915) (lf 1663171) (lf 1957999) (lf 131953878499386)) (node (lf 121508719730843) (lf 8781587041621250719886) (lf 2039929) (lf 121508719730843)) (node (lf 4058562945234340462606) (lf 122609976631495) (lf 1056889) (lf 4058562945234340462606)) (node (lf 106115288719513) (lf 423388948413939744) (lf 10201284632) (lf 106115288719513))))) (node (node (node (node (lf 1597575) (lf 16711622809) (lf 13060772240729089523746) (lf 136349643374616)) (node (lf 12013723795) (lf 1679555) (lf 7449960495) (lf 13087801408)) (node (lf 8117414157133615939724) (lf 5436465229) (lf 66528305946681) (lf 8117414157133615939724)) (node (lf 62126769446959) (lf 999917328870719638) (lf 3162371) (lf 62126769446959))) (node (node (lf 84122371432583) (lf 68723839311931) (lf 16040648871) (lf 376867)) (node (lf 14429659287) (lf 14430036103) (lf 132507192074417) (lf 15705071722)) (node (lf 35736342732817) (lf 941365585509941392) (lf 8389615723) (lf 35736342732817)) (node (lf 16308920467) (lf 119311441666201) (lf 3342661) (lf 16308920467))) (node (node (lf 85771571798154) (lf 1135012671898730652) (lf 59930564976683) (lf 737326)) (node (lf 101715094462601) (lf 1663051) (lf 133605898215603) (lf 14362034262)) (node (lf 106113677861009) (lf 1744981) (lf 139104664527069) (lf 106113677861009)) (node (lf 1499191) (lf 4501428942383386017818) (lf 3219847) (lf 1499191))) (node (node (lf 97316511015049) (lf 869298094524989600) (lf 68727060930667) (lf 131953610063926)) (node (lf 12550643867) (lf 15906480269) (lf 16980582645) (lf 131957099724906)) (node (lf 58827831894059) (lf 1761367) (lf 974911) (lf 58827831894059)) (node (lf 35737953558569) (lf 778327) (lf 138548129792016) (lf 35737953558569)))) (node (node (node (lf 106662426919046) (lf 4501284810151336230938) (lf 827491) (lf 102265050841116)) (node (lf 14161436819) (lf 1745101) (lf 16175194319) (lf 128655746220096)) (node (lf 14966595735) (lf 62127843434513) (lf 4722911483303528431672) (lf 14966595735)) (node (lf 132504104607889) (lf 8120901719) (lf 3178789) (lf 132504104607889))) (node (node (lf 109961364447366) (lf 68723839311917) (lf 130857454583974) (lf 737315)) (node (lf 12282159251) (lf 5436416009) (lf 1085498367919587536) (lf 16241942642)) (node (lf 2214797329) (lf 50033618231379) (lf 8255332443) (lf 2214797329)) (node (lf 133603213598867) (lf 1117012018962530504) (lf 3211609) (lf 133603213598867))) (node (node (lf 43433863536647) (lf 4228341815) (lf 4501501008774590709802) (lf 16241279022)) (node (lf 7969714099905612644488) (lf 129206509461643) (lf 1099011914909499570) (lf 133055269191766)) (node (lf 811043) (lf 7852466261) (lf 139104597278908) (lf 811043)) (node (lf 4353710855362368126998) (lf 8389369947) (lf 100065222246416) (lf 4353710855362368126998))) (node (node (lf 114910844690577) (lf 106115221553312) (lf 132507057873101) (lf 105565599039546)) (node (lf 12550627467) (lf 4058707078566841499718) (lf 8121147507) (lf 133057014022256)) (node (lf 128655344099466) (lf 4353854988144777773078) (lf 1958111) (lf 128655344099466)) (node (lf 35737953443865) (lf 6376054863) (lf 100065759117336) (lf 35737953443865)))) (node (node (node (lf 11208302727) (lf 102816351084699) (lf 16040927459) (lf 113260167282716)) (node (lf 117108525703317) (lf 47834057990151) (lf 1974385) (lf 138551351017536)) (node (lf 999887088542466190) (lf 7583965201) (lf 136905641107641) (lf 999887088542466190)) (node (lf 1466419) (lf 5973385241) (lf 3162407) (lf 1466419))) (node (node (lf 10403045515) (lf 139101174472891) (lf 13282160193960214593576) (lf 16912449571)) (node (lf 14429642887) (lf 15638012103) (lf 1085497268139327664) (lf 16913031292)) (node (lf 10805813393) (lf 102158438002440724053245970) (lf 8255135803) (lf 10805813393)) (node (lf 2007219) (lf 1117012018828214424) (lf 3309929) (lf 2007219))) (node (node (lf 113809185431687) (lf 35738221944865) (lf 130307900137643) (lf 105565330604086)) (node (lf 7969822190145161560200) (lf 7315628109) (lf 66528306159701) (lf 15704342618)) (node (lf 12282290311) (lf 16443416787) (lf 1056887) (lf 12282290311)) (node (lf 100617327796375) (lf 139103053717661) (lf 13087408144) (lf 100617327796375))) (node (node (lf 7674638256168252833928) (lf 680003) (lf 131957302051020) (lf 117660227125306)) (node (lf 103914386186389) (lf 122609573945547) (lf 7986896951) (lf 138554706460786)) (node (lf 4058562945784431853606) (lf 119311441748119) (lf 1056893) (lf 4058562945784431853606)) (node (lf 12953526455) (lf 6241853473) (lf 13087473688) (lf 12953526455)))) (node (node (node (lf 13355835527) (lf 102816283967642) (lf 15637995687) (lf 131951865233436)) (node (lf 10268893331) (lf 118210990497927) (lf 4722875450107926020144) (lf 14362894422)) (node (lf 122056126677134) (lf 132505178595473) (lf 136905573990584) (lf 122056126677134)) (node (lf 12282388627) (lf 103972048106303450790821912) (lf 3178821) (lf 12282388627))) (node (node (lf 13624369291) (lf 12953559197) (lf 16712016073) (lf 548910)) (node (lf 1253401) (lf 14027399305) (lf 4501537042520552914994) (lf 131955220676686)) (node (lf 12953329809) (lf 133605092909203) (lf 4722929499901061333084) (lf 12953329809)) (node (lf 1548437) (lf 50033349713947) (lf 3342709) (lf 1548437))) (node (node (lf 927820697673220230) (lf 4722659250934043246624) (lf 1071986469458493610) (lf 117659958689846)) (node (lf 50031738707987) (lf 14832771277) (lf 16712114419) (lf 16912449626)) (node (lf 7046832169) (lf 16443482325) (lf 1007727) (lf 7046832169)) (node (lf 828762948696850582) (lf 138553297895580) (lf 128652524994576) (lf 828762948696850582))) (node (node (lf 10134659219) (lf 1728707) (lf 7584211051) (lf 133053390143546)) (node (lf 121508719763613) (lf 8781650092566125297806) (lf 66528440393817) (lf 121508719763613)) (node (lf 1450033) (lf 999917878962176198) (lf 8658034753) (lf 1450033)) (node (lf 136902151184567) (lf 576512435524665376) (lf 10201374744) (lf 136902151184567))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bee0c4818d0c79 0x1bec2e681870ba5 0x1bf61f482ee8df7 0xa4237fc30b0902) (w 0x61412f47018576 0x1bc41ce86028e07 0xc6e18d82fe8e0b 0xa42383c40b0851)) (q (w 0x92c31c4709874e 0x14dc2b6470b849a 0x9f4140845a8e1b 0x1c460f281dc8e1f) (w 0xc04389c2d90e01 0x1c5e0d582188e2b 0x187a38cc18704bd 0x46a38dc6d907a2))) (q (q (w 0x89430f471d81c6 0xc5c09784028e3f 0x1c8e128863c8e43 0x19e2392c0ab0709) (w 0x1952393c5330a6a 0x1b1a394c2490496 0x1912395c3e507ce 0x19aa396c65109e2)) (q (w 0x197a397c4f109f2 0x1cc639786d109e6 0x5e238ac7150605 0x92431d473382ce) (w 0xe3c2014735849a 0xf4409a86188e6f 0xe3c1ce86c70bf6 0x1ce609084030802)))) (q (q (q (w 0x100c39dc5090941 0x6bc007473d84be 0x163c2e285988e7f 0x47a0cdc1510336) (w 0x89c12c45998172 0xacc15d83848e83 0x15c421383848567 0x1d16113825a8e87)) (q (w 0x14823a3c46d095d 0x136c26647498752 0x1d36053811c8e97 0x19143a7c0a70231) (w 0x294053865e8ea3 0x1a7c00747538232 0x1d5e124825c8eab 0x1d6633c85290d05))) (q (q (w 0x1a323adc5850cdd 0x1a8c007475d8b0a 0x1d8635b800e8ebf 0x3a3b1c687001d) (w 0x38c07287658ce6 0xbe615082f88ecf 0x83a384c3a30e11 0x13c437c4769832e)) (q (w 0x13cc32e476b8da6 0x13e432b476d8d86 0x196c007476f8d16 0x7f405280cc8ee3) (w 0x197c0f586d08ee7 0x13e433647758d16 0x197c1c7866a8eef 0x1dee1d4851e8ef3))))) (q (q (q (q (w 0x5442cd85c70b21 0x166e10081dc8b23 0x3bc3bec05b0235 0x1954129863a8eff) (w 0x19743bf800e8f03 0x14942a1477f8cb6 0x19dc27886808f07 0x10de24184368f0b)) (q (w 0x16360a8858d0b29 0x3b42cac09f0231 0x1e2626d851e8f0f 0x1dca3c5c74303c5) (w 0xf410c4773827a 0xe410f478d8436 0x1e4611b826a8f1f 0x190a3c9c05b0ec5))) (q (q (w 0x3b43af479580b6 0x1e4c344479781de 0x9ec13f83868f27 0x195c129863c8f33) (w 0x13bc349470b8e16 0x13cc34a479b8d2a 0x13d4349479d8cae 0x11f42b8479f8d16)) (q (w 0x1e8e26d84ca8f43 0x10023d2c40b08b9 0x15cc34a47a787ce 0x10ec37947a98af2) (w 0x1eb619983c28f57 0x1a523d7c4db0a35 0x1b323d8c57b0b06 0x11cc25947b38876)))) (q (q (q (w 0x16142be86948f6b 0x1ee62be866a8f6f 0x1b5a3ddc43b0c99 0x1ef6393867b0a6e) (w 0x1efe11382250c49 0x1a4a3e0c5250ad9 0x1a223e1c68d0666 0x1f1e31e87c58912)) (q (w 0x3a0fac59103e9 0x1e6400745918c82 0x1f2e34d800e8f93 0x1f362c0857d0de1) (w 0x1f3e119819d0431 0x1f4615d82c10969 0x1f4e37384870c99 0x1f4c241847f0c95))) (q (q (w 0x19141c786508fa7 0x1f5e26a850e8fab 0x96a3ecc2a50601 0x59c10847db8462) (w 0x66410747dd8456 0x29c09a81188fbf 0x1f8e095825a8fc3 0x4623f2c39d0a1d)) (q (w 0x2c400747e781c6 0x6e410d47e9816e 0x59c0be47eb8362 0x1fbe0b6821e8fdb) (w 0x9aa2c3c5c50b0d 0xb0c01647f18466 0x1f960f687e48587 0xc023f9c4670a89)))))) (q (q (q (q (q (w 0x134c2a047f58046 0x1fde182849e8a83 0x7423fcc17f04b9 0x5fc12f47fb82a6) (w 0x7a40f586068ffb 0x1a040b386508fff 0x18e40f5863c9003 0xf941f486ba9007)) (q (w 0x201e0f6850e900b 0x472404c31d0521 0xfc231480b80ba 0xec231480d807a) (w 0x7ac12f480f8072 0x204e0cc81cc9023 0x205626982210a9d 0x128240bc46d0a95))) (q (q (w 0x12c0bc4819830e 0x1a1c0f586b29037 0x207e232849e903b 0x208601e80390235) (w 0x153a411c1b70a9d 0x152a412c3c909a6 0x12ba413c5510382 0x88412e4829887a)) (q (w 0x167c2e285ac9057 0x20b6269850e8b5b 0x153a417c4d50d89 0x13942a74831846e) (w 0x19340c285e09067 0x20d241bc187106b 0x7b434a48358df6 0x20ee1f185709073)))) (q (q (q (w 0x127a41ec1bb0121 0xa84181483f88ce 0x125417c4841892a 0x210e115861085f3) (w 0x21160108025070d 0x1e4a423c35b0521 0xe1a3c9c68900ba 0xad414848498546)) (q (w 0x21360b3866e9097 0x1482427c3550521 0x12fa428c51b037a 0x10cc29048538332) (w 0x1014224485583ca 0x2166233849a90af 0x9b242dc5f7001d 0x65442ec26f0372))) (q (q (w 0x2186017807290bf 0x161c2cf486380a2 0x9aa2c3c2830002 0x46a2cfc1b10366) (w 0x6ac0f1486580a2 0x21a60d5821e90cf 0x152a435c4d30a85 0x136c2a5486d86ba)) (q (w 0x1b1c06e861890df 0x15dc2c2869690e3 0x21d615a82a890e7 0xf7e1ef828f07c1) (w 0x4721f0c3170805 0x1c24392487780b6 0x21ee1af84c890f3 0xffa43ec2250ead))))) (q (q (q (q (w 0x21fe2b085550722 0x1f923d2c4910f49 0x6ac268488189e6 0x67e0cf81dc9107) (w 0x15b2442c4ef0ad9 0x22261f288878aee 0x147a3d6c5370f59 0x15e43ed488b8372)) (q (w 0x22362bf825a8fb7 0x15b2447c2e308f1 0xc2c17848918b06 0x119c22448938902) (w 0xba44ac52708fe 0x12d200cc0190572 0x225e2b782b98876 0x161a44cc14304d5))) (q (q (w 0x12d2197c335065e 0x97c288817f0866 0x223c257433583e6 0x223e164844e8b0f) (w 0x226e0db81c10431 0xba44ec30d0805 0x227e03b8075002a 0x22861f882a1070d)) (q (w 0x228e29483cf0789 0x229601f803705fd 0x472453c4890ad9 0x6ac26548a98276) (w 0x13240db84d09157 0x22be0d084ca915b 0xdc2458c30b0935 0x4ec08a48b3813a)))) (q (q (q (w 0x86c31d48b580a2 0x22e618682f0916f 0x15cc326846d0ca5 0xf441ff48bb8af6) (w 0x22fe0b48868917b 0xffa460c39d07fd 0x90c13548c3879e 0x231e1e7853e918b)) (q (w 0x182a464c3d507fd 0xf3c1e88653047a 0x233611a88989197 0x10aa2d3c5a70505) (w 0x124c2b848cf804a 0x31e063807091a3 0x14a42698465118d 0x16c08f48c78ca6))) (q (q (w 0x2356098825a91a7 0xc1420048d7844e 0x236e294856c91b3 0x46a46ec1690e7d) (w 0x37410748df8242 0x8c1c048e18456 0x4c41ff48e386fe 0x239e18283fa91cb)) (q (w 0x201a474c12b07fd 0x200c28848eb8726 0x23b62bb86529007 0x23be012802303c1) (w 0xfea478c30b093d 0xe241ff48f38712 0xe446e816a91eb 0x23e620588ac91ef))))))) (q (q (q (q (q (q (w 0x239a47dc5811161 0x23f61e7857707ca 0xdb247fc3e50781 0xb1c1e0490187ce) (w 0x241624585709207 0x772483c30b07f5 0xa3c23d49098112 0x12442b8490b8682)) (q (w 0x243e0b58462921b 0x10a432184331161 0x22ba458c37d07e2 0x222c2a748af89be) (w 0xa441a983551117 0xa0a488c47109b6 0x244446345a38b46 0x190a463c64111f2))) (q (q (w 0x242c1f888b10902 0x119446384cb011e 0x243432684910816 0x191c32088f91222) (w 0x140e281849a9163 0x10a421580250551 0x242e2218428918f 0x191439687d506d9)) (q (w 0xcb41f2890d06fa 0x22c4485829311f2 0xdf6323840b0922 0xbfa458c43b0a35) (w 0x3c167846311ee 0xc0247bc4910816 0x23dc1528431003a 0x243a47bc4910816)))) (q (q (q (w 0x564218491385a2 0x244c00182a9122b 0x124420581a1034a 0x23dc3ea88fc9227) (w 0xfd423686530c82 0x191c26588b11226 0xcf419c835306ae 0x19041be846f0522)) (q (w 0x23b219ec40b11f2 0xcf445d86511222 0x23fa19ec8f90c82 0x3641e1437d879e) (w 0x23b618588f29177 0x1002479c3c907f5 0x4cc2e648f7879e 0x24460d084cc91fb))) (q (q (w 0x2b41db491389be 0xa0a48bc37f070e 0xf3c32345a58b4a 0x23ce47985509233) (w 0x3a48dc3210965 0x1fa408e80e300aa 0x1d4430585cd01ca 0x1904090812b0266)) (q (w 0x15e42b6475186ce 0x15b41de82f08fd3 0x16b414143bd8802 0x14dc06e83c48b5b) (w 0x247e127863a923b 0xb4204bc09706c9 0x248622e845b0082 0xf241e7854b0ca5))))) (q (q (q (q (w 0x249611a821a9247 0xa4c37f492781ce 0x24ae21d84ae9253 0x464496c0370239) (w 0x17c08f492f8ade 0x24ce0f9888c9263 0x97a49ac29305e5 0x840ed493783d2)) (q (w 0xfd42b8493983ba 0x24f60ff851e9277 0xaa21a0c27f0681 0x9fc1a142a984f6) (w 0xb4613e82d08687 0xb4a1a2c27f0689 0x9f438942d384fa 0xbe61f882f88e27))) (q (q (w 0x21d241ac2551069 0x9cc14c487584f6 0x10e620884388533 0x11aa26cc41509b1) (w 0x9dc19b44138826 0x52e0a58154866f 0x101a0aac14f0811 0x104421b414f829e)) (q (w 0x10261f88848880f 0x21da21bc57d1101 0xf94451446b87ea 0x1c862c087209093) (w 0xf823a0c2490e81 0x5340cd43e18b02 0x66e29587dc829b 0x1ce23eec5291111)))) (q (q (q (w 0xf9c1b8472b8e56 0x1ce629483c086e3 0x100a43bc58507fd 0xf94461488187d2) (w 0xcbe13b832e9113 0xf0a451c5810935 0xe4445948c387ca 0x24fe27c856c9167)) (q (w 0x1cf246bc24911ad 0x15f4479473d8afe 0x16262c4800091e7 0x542000c58b0001) (w 0x164c0a8458b8b1e 0xa0e2d0828282a3 0x165a27dc5c309f5 0x171c141458f8b8a))) (q (q (w 0x164e2e085a28507 0x16222cbc5b10b55 0x16c42d245898b62 0x62ce80008b43) (w 0x53a0aac27902a9 0x103c0aa414f84f2 0x53e207814e82ab 0x3a207c281001d)) (q (w 0x1abc007427184e2 0x168e355800e8b3b 0x3a2d2c615001d 0x1a9c00745ab8d66) (w 0x17062eb800e8b63 0x66a2e1c5790e81 0xfa4449419b84a2 0x171e2be872a8b8b)))))) (q (q (q (q (q (w 0x1eb22ebc5771111 0x13e4459461587d6 0x3c15383408e57 0x7fc31c4741811e) (w 0x132a3d6c24f0c7a 0x224e2648341011e 0xf02459c5330ad9 0x6c05e49418592)) (q (w 0x145628a82689287 0x1fba4a2c03d02d9 0x1d5a4a3c009011a 0xb241e34949844e) (w 0x253604e836e9297 0x134243dc35510f5 0x22524a7c4cb06ae 0x121445948958592))) (q (q (w 0x254e20b857092a3 0x15b24aac48d0ae1 0x25543264957890a 0x256e23c84ae92b3) (w 0x190c4aec4950ae1 0x2586073821a92bf 0x192a117c22f0b19 0x1cb42b6496392ae)) (q (w 0x259e26e88b092cb 0x25a605a80af081d 0x7824b5c0890681 0xe40b6496d82ae) (w 0x9724b7c11b043e 0x1ff425949718462 0x25ce101826a8ffb 0x215a4bac32d0999)))) (q (q (q (w 0x14078497788ca 0x6b405781dc92f3 0x147420d81da92f7 0x161e21d858692fb) (w 0x12d2388c1970e21 0x15423fcc43b0ff2 0xa9c2c8497f846e 0x260e19f83869303)) (q (w 0x1ce24c2c90d0c95 0x123c2b847398592 0x151423284b2930f 0x18ec39a87ac9313) (w 0x262e06e83c28f5b 0x16424c6c4650935 0x18ea4c7c0b5015e 0x8f42a7499181ce))) (q (q (w 0x26564b186429327 0x22124cbc4ef0fad 0x12042b649998a5e 0x143a4cec6431337) (w 0x47240ac25b102a 0x14b42b6499f80aa 0x268e4cd864c9343 0x26724d2c2931215)) (q (w 0xbba4cec64d09de 0x9ba4d3c4850592 0x221432849a9832a 0x26b6297856c9357) (w 0x266a4d7c4f50ad9 0x22624d8c4ef0a5e 0x7c1c3489983fa 0x248c19e84769367))))) (q (q (q (q (w 0x26d6320829109c2 0x1934185864f07f6 0x190c2408964936f 0x26e605c838092cb) (w 0x1d0c1c2874103c5 0x26e42b880b9125e 0x266c279863907e6 0x1944147864d0c82)) (q (w 0x19344b28647136e 0xb6c22d47418c86 0xc8447e875692cb 0x23f625884af02fe) (w 0x130c465816b08b9 0x26de1e489230aa2 0x248422d82cd1206 0x23e4245832d0816))) (q (q (w 0x191c3208995067a 0x2656329872d0c9e 0x11cc4dcc4e31245 0x248c4bb84c89377) (w 0x26ec14884e10672 0x4ac43b49778c82 0x182c120863d137b 0x11cc2a5854d07b2)) (q (w 0x16b419b49bf89c6 0x138419c8910866f 0x25dc4df85ad8522 0xb244ab84f30c72) (w 0x24463278641090a 0x26dc26182cd08b5 0x240c22d49b79246 0xa444db840b1207)))) (q (q (q (w 0x23e4245832d0672 0x1904488864b067a 0x1d044ca864f0ca2 0x1d0632986470c86) (w 0x24461e488cb0aa1 0x12440b489811215 0xcfc19e87a50816 0x241c326498191f2)) (q (w 0xb6c2718816932b 0x19044e0c92108b6 0x270e205848b067a 0x192c19e8911132a) (w 0x1d0429b85330c76 0x193c32986470c86 0xc403c80008e83 0x6164844d078e))) (q (q (w 0x169a018c52f1339 0xa5414b83cd0002 0xb241b6836f0782 0xa443258347090a) (w 0x1904232847308da 0x6313863f0c92 0x403cc3c9104d 0x1944277852f0666)) (q (w 0xbb41fd40018c86 0xf1e2b682958782 0x191419980310002 0x14bc32884ef0c86) (w 0x4e00982988003 0xc2c24082f10dfe 0xa664d886508063 0x209a313c52f1355)))))))) (q (q (q (q (q (q (q (w 0x1214325899d88da 0xa6432689ab8c4e 0xa524d8c6430792 0x29c2f642958a5e) (w 0x18f41f981310702 0xc3425985cd031e 0xcb41fd83ff060a 0x1214325846d052a)) (q (w 0x266c326862708fa 0x194c32180011362 0x6297865109de 0x1d0214ac333078d) (w 0xe02000c6470002 0xa423a0c3f3014e 0x15444d8c3d707b2 0x271e1f98570938b))) (q (q (w 0x1d024e4c4050981 0x271a4e5c3c1065a 0x1f54323899908fa 0x140c2b649cd8ca2) (w 0x240a281c30b08ca 0x23e42058491065a 0x192c16489ca9207 0x191c28189cb9206)) (q (w 0x13224e7c39d0bda 0x138419c89d190ae 0x11cc32582910592 0x272c3208465067a) (w 0x191c32189cf0c9a 0x192a4e7c39d0bda 0x18ec32589c31302 0x191c4e785370a66)))) (q (q (q (w 0x273432786510faa 0x270c32549818ca6 0x190c24084850c9a 0x192c1648030939f) (w 0xe3c1cc833d13a7 0x23e424889b693ab 0x27544e9864f136a 0x16a4327838f0c9a)) (q (w 0x18fc32483cd0506 0x25a4dbc399072a 0xa4204bc4e10672 0x26dc04b89bb9376) (w 0x26041e483d10c16 0x17b44e6864f139e 0x190400087d5073a 0x194c32386430ca2))) (q (q (w 0x25e476864c8003 0x23b632182990c99 0x260614185a90061 0xb244c084350935) (w 0x119421ac33d0c96 0x1204328863f0c92 0x193c1b3864d0616 0x26d414783af1372)) (q (w 0xf341e588ed0c9e 0x25e3298643012e 0x194c476c46d12c5 0x2606297865109de) (w 0x77a436c35b10d9 0x6cc1208803015a 0x37445b41df8372 0x6dc17683c501b2))))) (q (q (q (q (w 0xeba401c54d11e6 0x106c219880303be 0xb7c305845b095e 0x209c1db83d905b6) (w 0x1214325886d0522 0x14bc4c0899908fa 0x194c328864109de 0xd4c4e841df8712)) (q (w 0xa4429982c909c2 0x119419e84730c96 0xe244df43af8c82 0x19041d7886d0522) (w 0x190c0ef864f139e 0x191c00080970ca6 0x191c1d7864283bf 0xebe329864f139e))) (q (q (w 0x193c1d7886d1375 0x25c0ef83c91356 0x191c32186410002 0x1d442f640018ca6) (w 0xdfc0448342812f 0xa3414e83f3070a 0x77e3ea83890002 0xebe3a889730c79)) (q (w 0x14fc3c181710825 0x123421e84288827 0x6dc10d4751853a 0x77e17581de9007) (w 0x77c45bc1210801 0x4ec00041df8972 0xc3425785cd087a 0x194c23681df060a)))) (q (q (q (w 0x11f414c864d05d6 0x17b431384850c96 0xeba0efc651073a 0x13543c1822107e6) (w 0x23ce19683c2875f 0x104a1d7c3af0801 0x192418385930b76 0xeba4c0c4850c7e)) (q (w 0x77c26a8981116e 0x1f541ca83990532 0x19441ce85ed0c4e 0xe660c7826c83bf) (w 0x484257843d0001 0x11b41fd83ff060a 0xa6432682eb0ca6 0x189c242864b08fa))) (q (q (w 0xcc41e0400183be 0xc1c20985bb0b26 0x135424282ed0612 0x18fc324800107f6) (w 0x77c31382990ca2 0x25e09880968003 0xf241e789ab0ca5 0x614c864d0002)) (q (w 0x272a0efc4810a05 0xe742f687d50712 0xa66000864f0ca2 0xa62176c3f30709) (w 0x77e326865103be 0xcc619e840b0ea1 0xebe4ab864b0c9e 0x104e25982bd0961)))))) (q (q (q (q (q (w 0x34a281c0a70709 0x69426581bd0386 0x2ac218816b002e 0xb3419f8591054e) (w 0x102c22d892111f2 0x192c24583af0f4a 0xe24175864112ae 0x17b4000864f0faa)) (q (w 0x2ae0ef8651073a 0x34e32084730b59 0x131c1d7c1f903b9 0x34c3a8829d0706) (w 0x193c232853f0ca6 0x55c21840d3815a 0xb3419f8591054e 0x102c22d892111f2))) (q (q (w 0xa62166c48d0c82 0x13fc279863901a6 0xe742f681df0156 0x41c487d50ca2) (w 0xbc400982ee8157 0x34e15387248027 0x241a0efc4910e0d 0x63c25a42998156)) (q (w 0x14fc239865285df 0x19041a3834d0522 0x23e4327434788ca 0x2ac1e3832d0002) (w 0xcc4166434d92c6 0x1f41a38336859b 0x18fc32483c50782 0x1f442b875080fb)))) (q (q (q (w 0x11941fd8309060e 0xb2427885650156 0x13cc31c82cd0c96 0x19341a6872d0ca2) (w 0xbac000864f0532 0x18f41f9809680fb 0x17341ff84b3031e 0x1f41fd8305061a)) (q (w 0x19341a6872d091a 0x193203ec0ab0532 0xf3c329899b11da 0x2ae205845a812f) (w 0x5fc3ab42998922 0xcde1228550859b 0xf4430583c9012e 0x25e03e83cf0ca6))) (q (q (w 0x25da1a3c3390991 0xb2422484050ea2 0x194c23283310c96 0x13841a34331879e) (w 0xd360568384868f 0x1cb403e85650661 0xcdc000864f012e 0x194c1e8860b0792)) (q (w 0x4a198c07d079e 0x192414185a90616 0x138c26540138c7e 0x102c1e3c1a10707) (w 0x4c164864b0893 0x119421a864f0556 0x4327863f0c92 0xf3c32983cb079a))))) (q (q (q (q (w 0x18e4278856500fa 0xc2c328809709e6 0x100a000c3310c9a 0x419b40138242) (w 0xf3c1e886530c16 0x1d1a000c07d0792 0x16342dc407d8916 0xcc614e837e812f)) (q (w 0x10aa000c0010c8d 0x100a15bc431056e 0x79412d43378616 0x191c29989848797) (w 0x13fe2ae836c886b 0x270221ac4350001 0x190423688170986 0xd0404783828b27))) (q (q (w 0x13fc20589a5051a 0x15bc47c832d0b26 0x1f5432282eb086a 0x14a4329852f0c9e) (w 0x432385330c96 0x1f5448289948707 0x432385330c96 0x248227fc3830792)) (q (w 0x2ae20580ab05b6 0x39c10d84c50a99 0xa341ee8921047a 0x190423689c30516) (w 0x13fc2b7899505d6 0x194c32583830792 0x14a4299863b0c9e 0x1f5432385370a5e)))) (q (q (q (w 0xa9c1c240018002 0x87c0d9821c8707 0xaec160807c89ff 0x138c0d284ca8b27) (w 0x5a4075821c8b53 0x10d41f980008b5b 0x10d604581dc8003 0x150a2dcc0d90ed1)) (q (w 0x23c4a345078a0e 0x189e4a2821a8b77 0xa2c246843d12b5 0x1c1e21e807c8c93) (w 0xbc2392c1ab03b5 0x16342df472d8592 0x1d1e1ea84008b7f 0x9ba3a8c0d9041d))) (q (q (w 0x23643fc4769831e 0x215e05b83828ff3 0x56245bc30b0801 0x23b62158429004a) (w 0x24860f181b103c1 0x161a4a3c0b502ae 0xe941c24587891a 0xe2428f495b853a)) (q (w 0xe14025893492ef 0xd4c3894935823e 0x2606237845a8e27 0x26161d283a10521) (w 0x231a4d2c0bb0705 0xa424d5c429056a 0x9ba4dac3ad0756 0xb7c38049b78412))))))) (q (q (q (q (q (q (w 0x1104428470186b6 0x139c0fd851c9373 0x139c11d854e9377 0x270615e8850937f) (w 0x1204326843b10a1 0x14bc27a80010ada 0xdfa4e1c64f0c8e 0x24a619683bf1252)) (q (w 0x86a4e5c1fb0a3d 0x19124e6c239033a 0x270e48689c307e6 0x1eea4e7c3f31219) (w 0x14bc4ab49d18902 0x274e323864b0c9e 0x10ec326830b10b1 0x1214000843310b3))) (q (q (w 0x270c4e949d58c96 0x2754428800093a7 0x26324eac9c30ca6 0x1934185864b090a) (w 0xf4430582450aa2 0x275e21d84330792 0xf141e083f31251 0x191421d864d13ae)) (q (w 0x193c29789d309ea 0x191c4e1864b0592 0x146a494c00113aa 0x24a400089d509ce) (w 0x173419082ee9253 0x175c098812f0c7a 0x12344c283a90bda 0xa5432686450876)))) (q (q (q (w 0x14bc00086411336 0xf3c49483890c9e 0x106c0f049c38c8e 0x265621d899493a7) (w 0x191c4eac3cf0712 0x21da4ebc9290002 0x18f409889d98712 0xea42f6848d05de)) (q (w 0xc2c186864d0b9a 0x6a42c849db860a 0x276e4ed83fa93bb 0x270c27a864513ae) (w 0xe243278647079e 0x154a4e1c0011252 0xf443058245131a 0x193418589070792))) (q (q (w 0x191c21985130876 0x15944e186530712 0x18e24ebc9290002 0x194c4eb84f71376) (w 0x275e000864f1386 0x268a4e9c51913a5 0x191c29789df8876 0x258a4f0c0010c9e)) (q (w 0x193c323852f121a 0x18ec47e863c93c7 0x244411082430522 0x164c236855110da) (w 0xf4430583c90c82 0xfcc32282951346 0xe2432786470a5e 0x27844e186531252))))) (q (q (q (q (w 0x10a214ac9e30ade 0xa5420689ab06f2 0x275c4f089e30ade 0xa5649482eb0c82) (w 0xf3c1bcc33d1205 0x23f632382c10aba 0x12444d5837511f1 0x23e632081df0816)) (q (w 0x23f6175829511fa 0xf3c2ae843f06f1 0x137c4e549038ca6 0xa5448180009223) (w 0x24a626f851a9207 0x23f414a80011206 0xde247ec6470ca6 0x1574160833d1246))) (q (q (w 0xde626d82eb11f2 0x10fc19e80ab10dd 0x146c19ec6410922 0x191c26d82eb06f2) (w 0xde6000829511fa 0x228e18584671145 0x18f247ec9d50001 0x173424682ef11ca)) (q (w 0xc14185830d0c9a 0x4c443b42ef87f6 0xe244ed80009207 0x241a491c8fd079e) (w 0x89c3fc49a3879e 0x18f447285ec9387 0x428e81ff0402 0xaec32449cb879e)))) (q (q (q (w 0x13140ee80a50762 0x18e44e584dd0a2e 0x193424689ab09f2 0xa5447e83891346) (w 0x194c49186450002 0x192632082eb06f2 0xf442a782450c15 0x18f247ec9950792)) (q (w 0x182c110824311aa 0x7941e483d10a9e 0x17b447e851d05de 0x426d83890752) (w 0x23f44dd42ef852a 0xbbc32284f90c72 0xa541c4864909b6 0x216400042ef8002))) (q (q (w 0x24a4219864b0aca 0x192600082950ca6 0xc2c0dc898d0a99 0x10cc28f856510b3) (w 0x414a84db0a36 0x192426d851b0f76 0xde41778001052a 0xde6054896c85df)) (q (w 0x191a324c1ab0435 0x277c00042ef85de 0x23e23ddc2ef0a52 0x1eec4b1829505d6) (w 0x1eee32382ef0a52 0x23f626f81a50999 0xcf23ddc7bb0ca5 0xbbc2b6433d85d6)))))) (q (q (q (q (q (w 0xbac19e88f89247 0xcf614a87bb0002 0x192c24282ef1165 0x248a19ec647067a) (w 0x137c45847bb8a52 0x1eec240864d1247 0x194c19e8001052a 0x216428f47bb8c8e)) (q (w 0x136c28d89d10866 0x43dd8295067a 0xbbe177896290b3 0x11b4494c1b90a99) (w 0x191c29982ee92c7 0x216432689630c96 0xcf43dd84db0a3e 0x182a000c001052a))) (q (q (w 0x4dc08d42958272 0x11bc14842ef80b2 0x1eee1658290867b 0xa4242cc4e90a3d) (w 0x44af496389ca 0x25361c8894c92bf 0x25b6290820111d9 0x263618b81290801)) (q (w 0xb3c231803905fd 0xb2c4c049958926 0x13543c149818926 0x272e14683dc9347) (w 0x5624eac2370431 0x5141354159803a 0x276e0ff826a93af 0x16f62d085bd09b1)))) (q (q (q (w 0x16f226cc5bf09b1 0x2cc1c045bd869e 0x16f429f45bf867e 0x14fc282849a8b7b) (w 0xc6e165831a93bf 0x20224f0c9870c85 0xcfc1c043198632 0x164c43682909013)) (q (w 0xfc08d459388da 0x9b2181c30310db 0x10ec4b649e38272 0x10fc28d49e58ade) (w 0x27a60cb84c093cf 0x432183f512bd 0xb6033802c8003 0x257e0ab82a5085d))) (q (q (w 0x25724f5c3530685 0x21445049ed87e2 0xb0448549ef811a 0x134c25f49f18852) (w 0x27ce1f88570897f 0xdba4fac3e10b99 0x80c2f649f78666 0x140e384850293f3)) (q (w 0x4624fdc0e3022d 0x139c28f49fd815e 0x2806273854e93ff 0xb8c2a64a038482) (w 0xb0428982910482 0x1472502c35b0c82 0x12bc2a38a07840a 0x161431e8a03140a))))) (q (q (q (q (w 0x1604326857d0ca2 0x258a501c5770ca6 0x9042a8854f08e6 0x148a4b1c6410882) (w 0x1532502c20509ce 0x282e1208a0989ce 0x12ac506c20504d1 0x280c50282411416)) (q (w 0x15f432885850c7a 0x15dc32985810c9a 0x281612085509407 0xa44102835d0a39) (w 0x1c044b18a0508e6 0x161431e86410576 0x1604326857d0ca2 0x281650185770ca6))) (q (q (w 0xb7c2a6835f0521 0xaf425489630482 0x152413444a98c82 0x282c25682050a46) (w 0x18f45018a050952 0x19342be86510b0a 0x12a62bb86530b02 0x129c12085150a99)) (q (w 0x139c28e44a38946 0x1c0428d44a7840a 0xf441e245158a96 0x12a425184a68a47) (w 0x18f4328864d0ca6 0x16142be85810aee 0x129e06e86148947 0x153a1e0c3330781)))) (q (q (q (w 0x138c2a644a989c6 0x625180008a93 0x12ba251c09b039d 0x12be239854b0a26) (w 0x76c320c41d0ae1 0x6cc31d824f0c72 0x258e28c826b0466 0x182a501c033008d)) (q (w 0x156c09c8a059192 0x44b181210002 0x12824b1c3890ca6 0x5fc1fa86430616) (w 0x42b4855b04de 0xcdc3214a0b8866 0x282c09080010ab6 0x258c1fa83890a32))) (q (q (w 0xb0422149638c9a 0x6524b1c9631417 0x28141358269028a 0x4841c486530ab6) (w 0x1472507c00104d6 0x156c0094a118382 0x284e1ea85428027 0x283e4b18a11141d)) (q (w 0x283a50ac7210b99 0x5144fa4a0f840a 0x42ad8a050242 0xe244fac26b0242) (w 0x285e052811c940b 0xf543c14a198c72 0x193c26a823f0c16 0x286e11080010ab6))))))))) (q (q (q (q (q (q (q (q (w 0x23e650d88d111f1 0x8fc30583d50a89 0x156c47c864b08ce 0x281411080010ac6) (w 0x27d432648f98ca2 0x156c2a149f58712 0xf5411080010ac6 0xd044bd8638940b)) (q (w 0x133412783f306a6 0x134c11981b30c76 0x194450d8001140a 0x23e44fa823f0c16) (w 0x249c31d48f98c9a 0x7dc0d88639049e 0x4944fc49f58002 0x27d430583d507fe))) (q (q (w 0x27d61c480010ab6 0x23e2502c0590239 0x194c4b18a0f13ea 0x49450c85ec91f3) (w 0x182c12783f500b2 0x1734119823f0c76 0xfec18583170c86 0x4135855b07fe)) (q (w 0x173418b840092c7 0x9ac0e0851e93eb 0x47403389a8941f 0xfcc2f680a701aa) (w 0x283c32887d5073a 0x1934137891912c6 0x258e1c886448fab 0x42ad813f13e9)))) (q (q (q (w 0x1f5432689f58242 0x194c48c865311f2 0x93c4c8860a8fab 0x7dc2f68639024a) (w 0xfd402c811b0406 0xc2c18b86430b9a 0x42ad83ff07f6 0x27e247cc64d1232)) (q (w 0x23e41028651073a 0x27d41ea829491f3 0x194c32687d511f2 0x1f56205890a852b) (w 0x23e60108089001d 0x197248cc2a30709 0x21da4c8c665090a 0x38c3b849f5879e))) (q (q (w 0x28660b2817893f3 0xf8250dc3d510ed 0x7cc3354a1d8242 0x2886185873c943f) (w 0x17ba511c1870e79 0x17ba512c66b073a 0xf442004a27814e 0x1de41ce8a269453)) (q (w 0x102c2314a278cd6 0xe141a987149457 0x20fa516c4090546 0x3944fc483f88fe) (w 0xe441f3840293f3 0x28c60b4821e945f 0x1fca519c52b0ca9 0x61c12e47f38a4e))))) (q (q (q (q (w 0x28de1e889bc946b 0x19723dac3210f69 0x7c42c64a39913a 0x28f61fa83009477) (w 0x230a51fc33f1141 0xfd43d04a4187a2 0xd741a984c89487 0x4cc0c28948948b)) (q (w 0x29261a98340948f 0x2342525c1b30a9d 0x69c2674a4d87ea 0x293e122854e834f) (w 0x294632e84890c71 0xd4c4b54a439486 0x2956186888094a7 0x295e07780ed0ee1))) (q (q (w 0x118c22e82dd05a1 0xecc14683b494b3 0xed611f89728767 0x160424182510ad9) (w 0x29760d7821a94b7 0x15b252fc23f04d5 0x640394a618b0a 0x1dc162889e8033)) (q (w 0x227e2c083fa80ef 0x298e0d284df0995 0x227e18583e9113d 0x227a282c5050a7d) (w 0x11f4335858113be 0x199244fc4670616 0x227e44f89df8922 0x195c09f8a1d0b9d)))) (q (q (q (w 0x123c51c4a1d849a 0x4fc2e78a1d0cce 0x287612686570242 0x28e610c80ef02d9) (w 0x123433387f313bd 0x874045821893bf 0x173c02c865c94cb 0x27da533c3170616)) (q (w 0x3740cd49f789ea 0x29ae16483c494d3 0x113a536c1670895 0x6342504a6f880a) (w 0x20ee24a883a94e3 0x23e61bf88f90709 0x3a3fdc7fb0861 0x113a539c0870036))) (q (q (w 0x27a40f14a7582ce 0xc9e16c832694ef 0x3a53cc9eb0709 0x1c4c1c24a7b810e) (w 0x6344a447138602 0x29fe0a981d294fb 0x17f2181c05b0605 0x49c43e4a818262)) (q (w 0x10241a98384824f 0x12543ec42a38546 0x2a0e05881188fb3 0x2a162fd80b110b5) (w 0xa42543c2a10861 0xa8448a4a89853a 0x2a3653c83869517 0x1534547c2e307b9)))))) (q (q (q (q (q (w 0x61c3ab4a918a9e 0x1484219849c9527 0x2a5e0c38936952b 0x228254cc1b70a99) (w 0x1c4e15088410e26 0x243a54dc04d02f5 0x20ec4024a9d8916 0x20ee0b3820c900b)) (q (w 0x87410d84531531 0x7400f8430953f 0x2d405787549543 0xc00480bc9547) (w 0x21f643e8618817b 0x29ea552caa3023d 0x29ee0f081db016a 0x1d7a553c1970419))) (q (q (w 0x5ea554c09f0146 0x1743ec4aab8096 0xcf63e8833c955b 0x22aa557c0e50235) (w 0x6cc2a64ab189b6 0x26144494ab388e2 0x132c2648ab304fe 0x147a559ca4509b6)) (q (w 0x132c5598ab58362 0xb742314ab389b6 0xc3c538446388ba 0x224a538c4810b06) (w 0x175c35d4ab786e6 0x2aee40280009573 0xcda55ec5d70d19 0x13e44a643378b02)))) (q (q (q (w 0x23ee24088fa929b 0x29142648ab71219 0x198427c86c6948b 0x291455a84ca956f) (w 0x118c23d845c948b 0x15ac2b1852288c7 0x19e4127866088f7 0x247e129891e956b)) (q (w 0x100255fc2510c71 0x1982560c56b0ab6 0xccc4614ac387a2 0x2afe1278abe958b) (w 0x202a23dc2c908f5 0x3bc10e480b87ea 0x8c41e987f2958f 0x2b2e0de84ca9593))) (q (q (w 0x11e2391c7230cdd 0x11e625884b505c2 0x2b3604f80ed023d 0x78a567c2c90d19) (w 0xccc25d4ad18116 0x2b56186840095a7 0x2b5e07680ef0ec5 0x19ba424c0d91091)) (q (w 0x55c31e8ad704a2 0xc343964ad98e16 0xaa2396c56b0ad2 0x7e43854adb856e) (w 0x102c2184add8406 0x10ae205842a95bf 0x267a570c1b90431 0x158c5624ae38276))))) (q (q (q (q (w 0x2b9e1aa834095cb 0x2ba61f9854f099a 0x191a575ca390435 0x1cb42e74aed87a2) (w 0x2b860d88ae095df 0x2bc618683170d7d 0x2bce1e783d10c49 0x19d4307847b0cf1)) (q (w 0x3640778af58cf6 0x3640768af495ef 0x1d9423d879695eb 0x2bd42d887cb0b4a) (w 0x2b9223dc0d915ee 0x109c2b84ae587a2 0xe1c04581e3084f 0x2e41f987c9011a))) (q (q (w 0x182c09285ec95eb 0x2be639a8ad895ef 0xeda57dc5631481 0xace159874306a6) (w 0x2bf63238afb0c15 0xbec486847b04a2 0xcb407280d906ea 0x2e401b803f0566)) (q (w 0x1d0a159cadd07e6 0x17f21bac3f30172 0xdd223dc6dd073a 0x2bd457c81ff0566) (w 0xacc21383868567 0x1c8a159c3f30172 0x6c40f143758e6a 0xace05c82b3084f)))) (q (q (q (w 0x1c8e2b5855b1139 0x191c30580dd15f5 0xe74391474384a2 0x19d42e88681113b) (w 0x22743ca4af58be2 0x94432885ed0b9a 0xe14150805f15ea 0x1d0a3cac0b907e6)) (q (w 0x190a3a1c8a1065a 0x1d0c12885cd0e46 0x228457a47438172 0x2be624687d095eb) (w 0xedc57c87210cf9 0x17c42e88af506a6 0x4fc3ca83890e86 0xdd409c81ff04ca))) (q (q (w 0xacc2cc81190242 0x2e41f98add0ad6 0x93c32b4265928e 0x1972159c7290cde) (w 0x183a394c66515de 0x11b4258474387a2 0x2bbe1328abe8f2b 0x1e0257ac0e31505)) (q (w 0x2a0a132c26515de 0x29e23c0c3f301da 0x2b02541c845004a 0x227436e4ac1861a) (w 0x1ca63948660913b 0x87a577c0b90f91 0x232c4614af9811e 0x1842465c5630c8e))))))) (q (q (q (q (q (q (w 0x232c126868d1482 0x39c3e48845065a 0x86406c80ef01da 0xfcc2b181d5043e) (w 0x232e38580b904ca 0x109e38580b9084d 0xfcc02880550f91 0x22f43084afb8172)) (q (w 0x109e465842695ff 0x232e01c801f0f91 0x85c3e4884503c5 0xe1c465859901de) (w 0x20f2580c3f30172 0x2e458080ed0352 0x2c0607687ea907b 0x12442174b0384ca))) (q (q (w 0xd4c4338342885f 0x232c3e48385003a 0x2e41f9811f0072 0x9943858427107a) (w 0x55c0f1483d9606 0x20f407782170f92 0x1c2c05c84271606 0x1ca2213c26507e6)) (q (w 0x7c08f4729809a 0x173c394865c907b 0x2dc41e472984a6 0x814213483d87e6) (w 0x2c0e263842c9197 0x1aec2fe889d0bb9 0x191c1298660913b 0xa5439689e0960b)))) (q (q (q (w 0x27862b585cd0c96 0x289e1298a271439 0x2c1e2c882530ee1 0x289e2b5855b144d) (w 0x182c3288aed1181 0x15c408f8a270bda 0x2c1c077821d0072 0x2b742b5855b03ee)) (q (w 0x484465826507e6 0x289e21382610272 0x2bb610d808f1141 0x19b4460c3d51181) (w 0x94c2f7860d0cd6 0x48456e856b0ab6 0x47c576805e9613 0x289c00480ed0162))) (q (q (w 0x98409f826507e6 0x23043284a27884e 0x156c2f6860b0ca6 0x4844658add0ad6) (w 0x219a460c4270272 0xf5436f4aed82ae 0x2272585caf30c36 0x20f406c8b0b1186)) (q (w 0x158c1a18353070a 0x1409f812115ba 0x230458480b715da 0x289c1f988cb0272) (w 0x20f61968265084e 0xffa417c82f0d81 0x238c1c4889d9616 0x4842b5855b107a))))) (q (q (q (q (w 0xfcc2138a270272 0x159c2ad850e907b 0x10241518342961b 0x23045848aed107a) (w 0x4e4465826507e6 0x289c05b8005084e 0x94c5128a1c8547 0x5b2204c56b0ab6)) (q (w 0x2bf406c821d153e 0xd6c1ee483d865a 0x15342a788e305c6 0xe7458684d3107a) (w 0x7dc20485ed0ca2 0xfcc56e81e50ae2 0x109c13081391196 0x9941518a270006))) (q (q (w 0x6f4252854c84c3 0x2dc08e8055032a 0x2bbc58342a387e6 0xe410e440987e6) (w 0x65241ec0ef0236 0x15c2460c16d120a 0x9b441e84090546 0x1e0421383f3046e)) (q (w 0x992151c26504c2 0x230413648e395c2 0x154001842711c6 0x9841f980b7023a) (w 0x19b41e989de9183 0x123414a82530c1a 0x156c2b881e3160a 0x230410982210ad6)))) (q (q (q (w 0x47408c801d01ce 0x98421383f3016e 0x2782109c2a304ca 0x15c42b582950916) (w 0x122c33348c1960a 0xf4c2b18729113e 0x94c3368b050c1a 0x12c46082530efe)) (q (w 0x20f411a805100b6 0x46405c85710236 0xfcc3c0840901de 0x84c15188cb084e) (w 0xffa109c26504c2 0x94c326426195ee 0x94c32242658cce 0x86a204c65f0547))) (q (q (w 0x1532213c11b14e6 0x49445e472989b6 0xe443f580e70c1a 0x15ac2ad85ef0cc2) (w 0x1dfe109840915ba 0x15ac2ad839104c1 0x84c2048add0bda 0xf443bf825301ce)) (q (w 0x94c0738b050c16 0x109a130c7eb0efe 0x8cc3854427907a 0x173412985ce8eff) (w 0x9843bf826a907b 0xb8c23b42618e16 0x3b404f811488ef 0x227e18b88f68eff)))))) (q (q (q (q (q (w 0x174a45ec4d312e9 0x1a4a460c5cf0496 0x23426648cb899a 0x11dc2a748e394ba) (w 0xb7c1ee48f78a9a 0x12824bac35f1362 0xa2c19549df8906 0xac06743298652)) (q (w 0x278611b82688657 0x15862b085550805 0xa4250ec58504bd 0x12344144a25929e) (w 0x15344ba85509053 0x10ec24684b092eb 0x262e29b898a944f 0x29ce273823b0a99))) (q (q (w 0x240a54fc9450fd5 0x161446a4afd900a 0x2c16236854c91ab 0xa42583c585126d) (w 0x20144fa4b098646 0x2c364c28a4893eb 0x77a28cc5191415 0x23b2505c2c1056a)) (q (w 0x2b2c0ee44438886 0xbec2b782fc961f 0xbf624784b485f7 0x2c462bb857d0df1) (w 0x342583c131160d 0xe4c2f74b1395ba 0x7fc2904b158cd6 0xe3c1c88606962f)))) (q (q (q (w 0x2c6e1ce85fa9633 0x2b460578ad113f9 0x2c7658c8b1b0da1 0x15c258fc3d11315) (w 0xb243764b21821a 0x17e41c886b89647 0x2c9e0db81dc964b 0x1802594c7c90ea9)) (q (w 0xe443024b2b8722 0x24f405c8b26965b 0xe4432886450f5a 0x2afc1ba85ed073a) (w 0x1eb6128820b0712 0x29458981bf04d5 0xe241ba8639027a 0x93c128820b15ba))) (q (q (w 0x15dc523424f8f5a 0x14741ae833c8f5b 0x2ca219ec52108f2 0x2e42cc80ef01da) (w 0x291e0c6849e927b 0x2c4e1c485211639 0x2cbe32f824b0d15 0x2cc6333830b0cb9)) (q (w 0x277a291c5370a45 0x13a41484b338b02 0x35e04a80d6966b 0xa4259bc4870ad9) (w 0x121c3994b3989d6 0x2cee095825c8e67 0x81c06b4b3d844a 0x28c3b840d7936a))))) (q (q (q (q (w 0xa3c1d84b3f813e 0xa042064b418516 0x294e1bb8a52881b 0x24aa4e8c48913a1) (w 0x2e4551492b891a 0x16661f985989547 0xed2420c3f11081 0xfd455643b58286)) (q (w 0x2c6e1c78b1a955b 0x252259fc0a5167d 0xfd417749498af2 0x20fe2ba883e85df) (w 0x1fca4d1c5731345 0xfac4fb47f38aea 0x27de0518ae287d7 0x2a1a3cac48b0f29))) (q (q (w 0x14a44704a87892a 0xa56402829491c3 0x2a92181c3f50605 0x9fc5864aa58b32) (w 0x22de2c088b695c7 0x21e2536c53514d9 0xf9c3954879800e 0x235e2bb88d68e57)) (q (w 0x140a4cbc573132d 0x160c53e450387e6 0x1c4e1f8871294fb 0x2a2a54bc24b152d) (w 0x4ac50d4a8b892a 0x23ae27c88ea9437 0x2212431c00310c5 0x16044cd4b0d8ae6)))) (q (q (q (w 0xc61f480309337 0x10025a1c5790a85 0x14cc2274b4587ca 0x2d261268178968f) (w 0x2b22516c0071459 0xfbc1b64ac98b06 0xfbe2be840286db 0x1c62583c24b160d)) (q (w 0x15fc3fe4b4b849a 0xcd62bf8334969b 0x1fea49ac3f31269 0x9244e147fb89e6) (w 0x1fe624687f89387 0xb425a7c3e507fd 0x2d4622d845d0082 0x22da1f3c3e71299))) (q (q (w 0x6bc47148b787d2 0x25362438a6c91c7 0x28da536c4851145 0xfa419b4a3787ca) (w 0x1c4e24a8712866f 0x24f254bc583152d 0x4fc431493d87e6 0x2c362928b0c90c7)) (q (w 0x266a5a9c485111d 0xfb44a843e987d2 0x2ae24880aa92a3 0x24ca3a3c5770e8d) (w 0x12443ea49338262 0x266e1f88a2c8fab 0x270a516c5831695 0x16143fc49c38b0a)))))))) (q (q (q (q (q (q (q (w 0x2d2e0de82688ff3 0x2d0a4d9c01b1365 0xf4c4d14b438462 0x102c46782a896ab) (w 0xc4bc48cf83be 0x15ac2ad88c896af 0x2d6e1fa898696b3 0x4fc2e6830d0c86)) (q (w 0x9a25aec25110ba 0x179a5afc1f70482 0x185a5b0c6c5061a 0x9a25b1c5cb061a) (w 0x2bc0cf4b6583ee 0x82c5ae8374833f 0x2d9e105837496bb 0x4a5b4c1b303b9))) (q (q (w 0x4e5ae824f0ad6 0x9bc56e8af70805 0x2d74127856b0ab6 0x4e009825116ce) (w 0x4c5aec13910b9 0x6c0f0401396ce 0x158c2ad8a1296d7 0x2db607189fc9427)) (q (w 0x17b25b7c08d09a1 0xc2c4404a15942a 0x2dce092861096e3 0x27f25bac0af001d) (w 0x224a5bbc0af086a 0x29408c4b7990f6 0x4f409f8a1496f7 0x2d9c127856b10ba)))) (q (q (q (w 0x4e12880130c9a 0x116c020c04102d5 0x10414c424f88ba 0x4e446240418f4a) (w 0x25e04b843888bb 0x90421cc1f704d5 0x285614a813f118b 0x285400984970329)) (q (w 0x944124863d157e 0x5fc41f4a15892e 0x2df6416854c96cf 0x25625bfc4230995) (w 0x297a4acc251142a 0xf443d34b818272 0x2e0430581291707 0x19143218647061a))) (q (q (w 0x7dc4ac83f307ea 0x2854326818f0b9a 0x18f40098abf0ab6 0x1472009c2510492) (w 0x2c9c28e42498876 0x193656d843084a3 0x1e6221ac0af0869 0x1c3aa8aa307e6)) (q (w 0xdc6149837092b3 0x285636784d50da5 0x153a55fc21303b9 0xb140174adb905a) (w 0x2e16042821a858b 0x189e11986270f9d 0x7723e7c46d12fd 0x6ac56540ad815a))))) (q (q (q (q (w 0x27764ee81dc970f 0x7125c4c30f107d 0x22da1abc35906ae 0x156c4c6435987aa) (w 0x8c43f9498d8ad6 0x2e3609584009717 0x117a5c7c19d043d 0x8843f94b918922)) (q (w 0x1c9401081dc9727 0x6740ee47258356 0xffa5cbc021172b 0xad44234b99963a) (w 0x211e1c083870f32 0x2e6e272835b0a3d 0x2d625b5c01d16d5 0x21410f4b59824a))) (q (q (w 0xe4e1c98996973b 0x150a4cbc0b303b9 0xffa45ec3c3117a 0x14a42a14b9f871e) (w 0x2e8e11d821a9743 0x2e9600982610be1 0x2a161b380b71509 0x8422ddc5bb0999)) (q (w 0x12ac28e4ba78026 0x4c31d4ba98a9a 0x4c3994bab8002 0x2ea65d482688e67) (w 0x2ea25d6c43b11d9 0x14725d4c24109ce 0x121c2264baf89b6 0x8425d8c53502ce)))) (q (q (q (w 0x94c32a4bb38a6a 0x14c43ef4bb58026 0x2ede24688ec8fbf 0x8145d44bb98876) (w 0x2eee11b854c9753 0x1b025dec39107d5 0x14b433d4bbf809a 0x13dc0e74bc18a62)) (q (w 0x15f42b64bc38332 0x169409485c0978b 0x4a409285c8978f 0x204e00988129793) (w 0x15f45e5c80507f5 0x1341784bcd873a 0x2f46120826a979f 0x9b25e9c8050ad9))) (q (q (w 0x4c1074bd5827e 0x21cc27387b697af 0x40402283da97b3 0xccc4294bdb820a) (w 0x13b418c807c90a7 0x13dc27c86ce89db 0x25de269897697bb 0x1a425efc54307fe)) (q (w 0x1af25f0c8370df6 0x1bc25f1c489090e 0x22b25f2c5830afe 0x13325f3c28104fe) (w 0x11640b64be98356 0x2fb629b83c497d7 0x1d525f7ca150a19 0x2fce08d8bf181ca)))))) (q (q (q (q (q (w 0x39c213c4270231 0x2fde1e786c697eb 0x5dc0bc80110295 0x1c641118a3a8023) (w 0xfea0a5c18704ba 0x39c17745058a0a 0x2fe607185949477 0x462c5858f0021)) (q (w 0x2f722c5c19d03b5 0x102c367458f8816 0x1f625fdc6d109de 0x2a843264bfd80ae) (w 0x300621989de97ff 0x2892601c9f70ea9 0x141c1ff4a25832e 0x219607288648a0f))) (q (q (w 0x96a283c50704b5 0x15742a145018a02 0x4e421345018a02 0x12f2602c23501ce) (w 0x4c12d44bd942a 0x3026009856c980f 0x302e23782cb08bd 0x102c23285411489)) (q (w 0x4c5e945418f4a 0x303e2bc825a981b 0x30463d989ab0a41 0x304e04f80e30229) (w 0x3056268894f0681 0x150a60bc0d917ad 0x2c744034c1992ee 0x306e102851e900f)))) (q (q (q (w 0x15d444f4c1d89be 0x307e4388bd6913f 0x22f2610c22b17ad 0x15dc29586c710e2) (w 0x308e30c822b07aa 0xa42612c4c50851 0xc8419189b512ce 0x14ac3f44897912e)) (q (w 0xb362c282cc8fd3 0x1b1a4b3c0131055 0x5c1614c278a6e 0x6e40df80d1019a) (w 0x30ae2c2825c9853 0x15c2616c8b70d71 0x30be34f8731112e 0x1b2a618c0130e19))) (q (q (w 0x2cf2619c47f0816 0x4c3ef4c358b0a 0x14c40cc8c1e8fbf 0x30de26d854e983f) (w 0x1b1a61cc19917ad 0x6f42a74c3b9452 0x30fe1e48b98987b 0x252261dcc3b0c31)) (q (w 0x2fdc4e14c41830e 0x310e23e84830d9a 0xcf21e5c0130795 0x1b343d98a27091a) (w 0xb245d84c458d3e 0x27dc0718bf09763 0x18642fd85db05de 0xbbe09581310266))))) (q (q (q (q (w 0x4c3698227181d 0x27c4fd4bf18cee 0x16417f82cf0eaa 0x17ec2ed831f17fa) (w 0x4ac09881330c32 0x1ae41fa8bf10242 0x121c24486cd0d96 0x15b4322847d0906)) (q (w 0x14ac00987310eea 0x1b4c33b868b0af2 0xbbc62149fb900a 0x191424486b907ea) (w 0xbbe1fa82ee97e3 0x303e00987e90da5 0x310e23783211255 0x1b343d98521136a))) (q (q (w 0x11944a64c478d3e 0x15e429585429893 0x29142698bf7044e 0x2fc46078bdd0b1e) (w 0x5da625c65f0da6 0x5de00985c30396 0x1b343d9848d08f1 0x59c0bb817f030e)) (q (w 0x2fc46078c4b0d96 0x197c33b880513f6 0x72e34586d30c8a 0x1b3a0e6c0130399) (w 0x12ac5db44799026 0x2e9a409c40b0082 0x2d6c35c49fb8a56 0x2fc624184890d9a)))) (q (q (q (w 0x14ac32280130ada 0x1b4c2bb88050cee 0x8141354c0f8e62 0x21c4626c23f1897) (w 0x313c09c8870989f 0x312e1108c4a90e3 0x303c0e588710ced 0x83c0cb8c22989f)) (q (w 0x4c09c86190456 0x15043654c238a56 0x19144fd816502ce 0x308c62585770a56) (w 0x72c3698677189e 0x2cda2a0cc0f100a 0x21c43ef49fb8026 0x4e462648718d9e))) (q (q (w 0x21c41158619166f 0x197c33b8c0f0a82 0x1020e5c1cb0da6 0x121c36686cb08da) (w 0x8ae0e586450906 0x19dc2a0c0130ada 0x19dc23c8585100a 0x5d412c44798cbe)) (q (w 0x4c23c856d0026 0x161440286450cee 0x1a2c3ba8731184e 0x4c12c44798cee) (w 0xd4c239829090e3 0x12344588a270fa2 0x21c40bf81870d9a 0x1a7c0cb81c9099a))))))) (q (q (q (q (q (q (w 0x163c55941c989b6 0x20ec36548718cbe 0x4c60481c910e2 0x20142c2822b0cbe) (w 0x72633b86450396 0x24ac28a84e50631 0x1b343d986b908da 0x20ee34f84830912)) (q (w 0x2f744fd86cb0ada 0x197c33b80130392 0x161440281cb0c8a 0x21c62058ab28393) (w 0x14d429886cb0d9e 0x19dc23c81c9181f 0x15020e4c68b0396 0x201434587310b0a))) (q (q (w 0x10f427644798cee 0x15442a683d71362 0x1b3436586b908da 0x1a7c24184870912) (w 0x4c23c856d0a83 0x161440281cb0c8a 0x72411286190442 0x309c398868b0cee)) (q (w 0x253436544798cee 0xf5c44984050816 0x136c3948c3708ca 0x121c41d86ca929b) (w 0x25345ee856d1077 0x8842c288050026 0x11e461382250c32 0x197c33b868b0392)))) (q (q (q (w 0x15020e4c1cb0c8a 0x8ac3678c1f0486 0x72c322865f0cee 0x19dc009856d0392) (w 0x1b442be8731100a 0x1ca223cc677184e 0x1e8c20282411892 0x4c553494d8d96)) (q (w 0x72c43886cb02ce 0x21c44a686450cee 0x19dc32281cb0392 0x2f7452d494d88f2) (w 0x201432f8677129a 0x11e45d486cd0c8a 0x11e460781c90396 0xbea23cc1cb0cee))) (q (q (w 0xb2c0b580390832 0xc641ee8c0b1302 0x15442a6835f09da 0x1b3436586b908da) (w 0x121c244822b0a82 0x191434f847d0906 0x8ae23c82210396 0x15b217dcc090ced)) (q (w 0x1b44398857d0456 0x8ae40286770026 0x21c43948477186d 0x72c5d484790442) (w 0xbea18cc22b0392 0x1604322883b100a 0x72c1158ba90d9a 0xc645ee41c98392))))) (q (q (q (q (w 0x19dc613865f0392 0x11b424584b28393 0x8ae1108bd68397 0xbee217840d0859) (w 0x186407280e31651 0x4ac4fb80a50ea6 0x96c2ed85fb0242 0x4c2e181851266)) (q (w 0x19dc1138585038e 0xc6632286d10392 0x10b600988050fd1 0x45445a80550ea9) (w 0x65c0d68751085f 0x14ac0098bfb161e 0x72405286770da6 0x2c3c2028b5288ef))) (q (q (w 0x3642178479835a 0x1b2c0b382c917da 0x48409985db08ee 0x17ec052842d0a02) (w 0x1ae436383cf1266 0x19145f8831907ea 0x161440281c90026 0x19dc36982270a56)) (q (w 0xf3c4d143198da2 0xc64216c6cf0d8e 0x1b4433b86d3044e 0x11de205864c8633) (w 0x4cc2ed8c17085d 0x1b1c1e785070242 0x25ec05281dd032e 0x161440281c90026)))) (q (q (q (w 0x19dc36982270a56 0xc640f985fb03ca 0x89c368842d0da2 0xe7a18cc6770da6) (w 0x2c22141c2830b5e 0x2a4c366439f8642 0x89c2c283ca885b 0x1d5a1e5c6770da6)) (q (w 0x161446c44ed8b0a 0xf3c4a4817f1312 0x14ac2c288050d8e 0x141e33b86d3044e) (w 0x844106807b0299 0x25240c181810026 0x122c32286cb02ce 0x14ac0e386c90a0e))) (q (q (w 0x12e433b86d3044e 0x6840ee407b8392 0x15061008507814a 0xc6403d81310bf6) (w 0x3104322407b8392 0x1ec36686770da6 0x7742dc842e80f7 0x176c10080a512f6)) (q (w 0x48409881330bf6 0x89c295801300f6 0x72418c86770da6 0x1b4c11382cc80f7) (w 0x3112166c68b0cee 0x1a2c18c82cd0796 0x1b4c11385851526 0xb3634586450cee)))))) (q (q (q (q (q (w 0xf2e0e48201188d 0x1a7c1e5840d1821 0x1e0a1e5c1c90402 0x161418583fb12ee) (w 0x2ddc601442f844e 0x10bc1e5856f125e 0x8040528bf70d72 0x4cc2fd85db05de)) (q (w 0x1b3c16681210262 0x19dc369831900f6 0x1ee402868b0392 0x25aa166c1bd1251) (w 0x138c26681dd06aa 0x30fc2a743198342 0x10be27786ce8797 0x2ebc61b82c11361))) (q (q (w 0x26c41ee45af8f12 0x139c0d988f68b73 0x16144b386768b87 0x1a7c4d8887c8ea3) (w 0x20a619188288fd3 0x1a2c0bf81910fd2 0x23640e547e988da 0x19dc4ce83c90fd2)) (q (w 0x1ec3458585100a 0x20ee0c387508fd3 0xffa43ec4490391 0x135c1ca84bb0696) (w 0xc542da85a7029e 0x14c439e814b0622 0x61c43e86cf09de 0x11143f486cd0906)))) (q (q (q (w 0x4c31686c90d3a 0x1a2c2c288050cee 0x52e368864500f6 0x10143a88c490a99) (w 0x72433b84e3078e 0xc5644286ce829f 0x16144028013029e 0x19dc24385350da2)) (q (w 0x84406d814c829f 0x91430c8013041a 0x14d40e481c70d92 0x36e25c867702ce) (w 0x53621e83230969 0x15342a78473109d 0x68427180db099a 0x36e0a681c90d3e))) (q (q (w 0x153c23984e10521 0x89430c89b10aa2 0x19dc06d869f0442 0x6042ed8315029a) (w 0x53c0bf81850306 0x1b442c288050026 0x19dc36584870a6a 0x121c009801081b7)) (q (w 0x7c412f401182ce 0x88c0c380130022 0x1b4436685851526 0x18b433b81c9038e) (w 0x52c36580db0d92 0x46322807b0d16 0x36e0e4843b1375 0x4406d883b0d99))))) (q (q (q (q (w 0x52e03d86450d16 0x10fc14889b11065 0x186450484711376 0x4c34f825d044a) (w 0x52c2c281c90cee 0x4406d86cd030e 0x52e322868b00f6 0x20ec0a7c4e711ed)) (q (w 0x440a580db0d9a 0x4603d868b0c8a 0x15444d883230e0d 0xfa206dc69f08da) (w 0x1ae4009824f17f6 0x1b1c29b80db0d9a 0x1914244881f0cee 0x1ae406d86cd0616))) (q (q (w 0x161406d86cd030e 0x1d5206dc645048a 0x1d4c08e89f7006e 0x52e05281c716da) (w 0xc20c0c8291389 0x165c4d886cd0556 0x11942d985510302 0x113c22684ef02aa)) (q (w 0x59c164869f0ada 0x1b4406d86cb0a6a 0x161440286770026 0x1ae43228489048a) (w 0x4cc2ed86c705de 0x1482018c12b0c32 0x36e100843f075a 0x1a7c06d89b11401)))) (q (q (q (w 0x17ec12280310392 0x4409581310c32 0x10b2008c07b0d16 0x61c5104031891a) (w 0x123424a86cd0d72 0x19dc00986d10c8a 0x22da0c0c80508fa 0x88401841838792)) (q (w 0x4433b86450b0a 0x60c50040318d16 0x123424a86cd0d72 0x1ec34581810062) (w 0x52c2ed40318022 0x4c409986190bf6 0x15bc01881210256 0x4634581c90022))) (q (q (w 0xc60d981b903b5 0x2d220a5c4651761 0x30a40ec4181809a 0xcf425841838366) (w 0x7240fb801083b3 0x7c60088a5f03b7 0x76e00881db17a1 0x84631084d50c49)) (q (w 0xaae29385290dad 0x1e9a177cabd0d2d 0xe3c3618315861a 0xfd4439833d87fe) (w 0x149436d434b9616 0x13c427a86f4872b 0x113e24488da885b 0x1b721a5c1210695)))))))))) (q (q (q (q (q (w 0x1982258c6f9079e 0x61440844bb8bae 0x165e04d83ea89af 0x17721a5c1350695) (w 0x17941c781210bae 0xd2e09d834b0bce 0x169a25dc3890975 0xc4e1c6838b0626)) (q (w 0x62e0f3818b04bd 0x19a20f3c3cf1741 0xe521c5c4f909ea 0x22dc373438d8a52) (w 0x169e2448652872b 0x15b42dac4890001 0x92c27c83f50c2e 0x120c3fc86be8c5b))) (q (q (w 0x13e42b680010d93 0xfd42da82310496 0x21cc27c824b0ada 0x16d6439862d0242) (w 0x147a316c4890d91 0x2b5435d46c993b2 0x4ec09083f50bba 0xd2c43985b50a52)) (q (w 0xf5430d45b5826a 0x2b542e7475195e6 0x16d41fa813b0cba 0x4d443981210ea2) (w 0x1d4658584008b6b 0x16d41fa813b16c2 0x16d609a88730242 0x175c1c484bf0a3d)))) (q (q (q (w 0x6ac31084f50666 0x8c410d861b032e 0x244225fc2010442 0x8040d581dd018a) (w 0x2c2c25f8bde818b 0x43410088730242 0x149406286da897f 0x1b7a25fc4bf0a52)) (q (w 0x1fa637b87538a5e 0x169c2b6824d0ca5 0x13d443983f50d8a 0x16d425f80c50dee) (w 0x1bdc3a9834b026a 0x4d42da84bf018a 0x14a434640c58696 0xfd456a86888697))) (q (q (w 0xf5443981210ba6 0x12fe34b81350c22 0x12fa2d3c7c70ad9 0x1b12062c0c50276) (w 0x2e7c37c44bf914e 0xffc1c785e48b6b 0x11fc35f433d867a 0x2d8c39b4753890a)) (q (w 0x10ec33347378c46 0x176418585e0903f 0xe343f4482995e2 0x31609e80c4871b) (w 0x286a3f4c1eb039d 0x50c1ef48338712 0x213e0db82489077 0x1aea43ec3910be5))))) (q (q (q (w 0x100c1e78885861a 0xb041d848d987fe 0x24a628f851d06b6 0x25363ff8a1f0bdd) (w 0x1ffe3ff88390be5 0x20e60008be30ad9 0x14824b3c5d70bf9 0x9342f6496b8876)) (q (w 0xcd437949778be6 0x139c103851e9303 0x30dc54787289313 0x14bc29986e8938b) (w 0x1eea500c56d13b3 0x15423ddc45b04fa 0x287e4d8829108e6 0x1baa50cca190439))) (q (q (w 0x1bd2510c6f108da 0x7ac38c4a5b935a 0x23c60c388f0951f 0x1afa549c4711369) (w 0x12245f1848308da 0x2bc64da8988954f 0x53c0b684730016 0x127c36c4af3843a)) (w 0x127c4d686ee9613 0x11b44148be11612 0x2a9c232823b15e6 0xb098002)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6308741166),(8,117660630597718),(9,516155),(12,62871485144761566481203340),(22,900817241850847366),(24,12685074598),(32,133606502391994),(59,70427603630808318149271692),(60,16980475997),(61,1135024766727962710),(62,1139543212648366288),(75,36271648855093902355791906),(85,8966180598542350532802),(86,968375087236792473),(94,963870386017198219),(98,76170554725840163739254871),(99,458091013175300982749267083404),(105,999917878961709191),(107,75263159416379038799962248),(109,136902688039065),(147,4722659249284238778385),(165,8744238626131537256495),(166,1085498365570318481),(167,1139547611030438076),(168,1819509227992186914),(170,23757471843),(172,12215181455),(187,2535595863433667105373334754680874),(192,33248374917726315626184721),(193,57128534202857056627769488),(197,38688024583651132050767889),(205,4612167936026263920666),(207,12349530259),(211,1099011914909499539),(228,117660227911766),(229,1139543212648169648),(230,4353697344563486015526),(236,623997044324505297010971574448),(237,1139528365952467030),(239,133606435258566),(243,576529479565533244),(248,963872585577373782),(250,297135834677153674679864803352),(264,9298248970029465772060),(265,14429921343),(277,851247403742150682),(279,123617277192009961460531234),(292,136905574195384),(295,1071986469458690234),(296,1121523862913605782),(304,102816552321087),(306,131953610063935),(312,80273610948675),(321,2434136767347830231678982132613144),(330,138554572808238),(332,133606502392010),(337,117653516050487),(340,963883583378350214),(341,15704498299),(345,105565600006207),(347,130857051955366),(348,1121528814340014256),(353,119306676412550),(354,128103306305670),(358,16980476089),(360,113263389532298),(361,128656686538890),(374,118761685827734),(375,1135012665119735840),(380,118211460325578),(381,133056477839526),(382,1085495067505451184),(385,1071970524056518795),(393,123314123350375118758494225),(394,4722780861869420970001),(396,9335146997516881821879),(397,71939757236698009872507022),(403,941365585442832528),(404,131955422773392),(405,65289410570967669760229521),(407,2028466291749516060052333485178886),(408,999917878962176201),(410,40047821101525890471377577928273690649),(411,62128313196576),(414,614080524478497575416338505760),(416,117661972979858),(417,133055135768722),(418,133055269986450),(419,1139544311555875029),(421,105561505882176),(422,8191327264457341984921),(427,959382731724619954),(428,563012081130143773),(438,4353827965996922167366),(440,896281202939060246),(442,12886425663),(444,101167351931015),(446,563017029738184778),(449,999917878961684615),(453,133053121749079),(454,16913416315),(457,4612231017210057261081),(458,8855491055973680406560),(460,1085473625686147217),(463,1085484072456175761),(471,100617260572822),(473,136354006220952),(474,12953297049),(478,21270041529267106620783295823748530190),(480,36876480672772091640733770),(483,139104530219191),(485,5132063721735729215591233306214432),(495,16913244316),(496,508958440845213713),(499,47834259185689),(500,549504033309188158),(501,517963990832963606),(503,544987237864570912),(515,13282155690358707970088),(516,117659958689855),(518,16242262243),(519,124804368777350),(521,1085498367919333552),(531,8191228170421394473114),(533,1094505567107219622),(534,136355683164247),(535,1089988765688979542),(538,101167351947411),(539,66528238559257),(540,106115490046112),(545,9150666055327558467766),(548,139104530292919),(551,316950433342775297329393549359),(558,139101174431901),(561,9298240007917839073450),(565,113810192121995),(571,73451025250231382111993990),(572,4929078665081876490004044320464938),(573,136349643128921),(593,5571448169104933314610),(595,4243165518152532975645),(596,139104530170044),(599,626472924403076050965243756749),(600,138555109081181),(605,977381183086575648),(606,41875590740224147216997075302532956210),(607,5111677290106608093210411356635183),(619,316949222461456675905573486609),(620,297140974715023048830106271778),(630,292766965087731744),(637,15053083661530871545910),(639,12550750362),(640,2596457950851631942132952361041952),(641,968386083359834265),(642,2596457951153937256092490911154256),(643,133603012305049),(650,76473745668182069678317762),(652,131957033476281),(657,3468397754109376307226),(672,136905506611353),(676,139104530301116),(688,67625871343648),(707,9298280541963685699792),(708,14942159955973048975366),(709,102816686727334),(710,1842027226129039394),(711,1058470721364090935),(712,80273610948654),(713,9335137998014409965762),(714,999887088542490771),(715,680106771759169623),(716,118209782169742),(717,1121496924475826326),(718,1089951383434608754),(719,12953477280),(720,14942313105852063088706),(721,1080944184179867760),(722,702641815480746012),(723,510089329347834162360504287294),(724,139104530219195),(725,1116972981198831736),(726,1058449279075721355),(727,76473745663655377353769117),(728,1053922586415644778),(730,623996737923572746464650780704),(732,9335047913376606388418),(733,9003105611335123484819),(734,1427417854162581457445396562946634865632149570),(735,8966117537701804040339),(736,657604719695413264),(737,1139547611030438067),(738,62127709175822),(739,117658549690448),(747,68725584363552),(778,4243165518152532975642),(787,1053948428227633330),(790,41376399820034960660847370325425774624),(800,15638184103),(804,1094478076094898330),(806,8781668110263102259334),(868,75264635110832651043872800),(893,105562780868657),(894,495439944778072134),(895,62127709175878),(896,121510599205058),(897,38688024583651682209234961),(898,1117024659184681049),(899,1139543212648169673),(900,977399330331181209),(901,12886392895),(902,38689980154717171209453627),(903,130857723322563),(904,100615380738099),(905,118211392749710),(906,589326562089671427694869889166),(907,1094478076094898346),(908,38689795484596856347287584),(909,131951865233501),(910,999887088743768206),(911,8855139778499468304443),(912,508958440845156369),(913,396360202146021393),(914,1094477526137757831),(915,12483256427),(916,1139547611231781052),(917,47833453879321),(918,3948013102774872055822),(919,136351656632407),(920,136353804632183),(921,481917598943272974),(922,12482781247),(923,5030547660155220045588378111180828),(924,37782879889577884168896591),(925,316949224232560298457716695088),(926,2454451369739659004851612786491424),(927,8965991420966902775942),(928,118761685926041),(929,837755298839748666),(930,38690238206454625577926688),(931,563001635836788765),(932,1121523864993988761),(933,1139547611231568050),(934,999917325514907790),(935,999917325514915993),(936,9297861645066536878112),(937,131955220668523),(938,963850593868234838),(939,4722659249834732945440),(940,138550948356154),(941,105565599572026),(942,12885958746),(943,80273610948698),(944,1134987379708313724),(945,864771402066083904),(946,837749804301860922),(947,837755852756664378),(948,1085473625417711761),(949,1135043459901522039),(950,1117005969500332110),(951,963875885588340800),(952,819735405792378934),(953,869295343665315976),(954,9150548936445525671993),(955,1135007169977966679),(956,1117010367546597430),(957,1121530462063755417),(958,999912927468404875),(959,842261101517365390),(960,118210050654355),(961,4722929496602459209788),(962,1117010367815278650),(963,999901932352118931),(964,1139547611231617208),(965,8191327264456335310998),(966,103366643826827),(967,842270997189091467),(968,1139516821147680928),(969,864771402401169472),(970,1139543212648366256),(971,102814740168794),(972,122060220686486),(973,1117025761380720704),(974,1116998272918937664),(975,1089988770453708864),(976,1818735),(977,1139547611231699122),(978,133606502391978),(979,576511335677427744),(980,136352327803005),(981,1135044010932404336),(982,562985691509022737),(983,1139547611231748312),(984,136352327802993),(985,1121524414682103894),(986,9335137999662871871633),(987,16644571265),(988,136351656714294),(989,71939794188743398278160584),(990,15704998011),(991,1134992872366907451),(992,38690238445174546309562430),(993,1089976668779077696),(994,927847083804196911),(995,113262583472192),(996,8191322725120096682118),(997,927821796849270862),(998,16644964481),(999,9335137998014611202235),(1000,1085498366644265136),(1001,16108044399),(1002,9150679567226556186822),(1003,38690238458686994794610744),(1004,999913480378237063),(1005,4611978786491785805853),(1006,563014831990071358),(1007,517946946456313882),(1008,999917325313589401),(1009,4722659250934311747613),(1010,4722911483303528161305),(1011,999887088743792787),(1012,36574359767711992319983638),(1013,12550873242),(1014,33249407921889691792883726),(1015,1053945129088532618),(1016,106115422945440),(1017,563012083009683516),(1018,71939277558301695017074823),(1019,7711315545692685828144),(1020,616566980813153411068942843936),(1021,589327770314104860232867307542),(1022,4888650045273050192476414616731680),(1023,1116998270905163831),(1024,1116994970223206443),(1025,134702792401050),(1026,95),(1027,5030567465986332464735787311095833),(1028,8966117537701803770003),(1029,113810192121991),(1030,1071985919098314891),(1031,1071985919098216587),(1032,38690090632502035633012768),(1033,8966203116538138378417),(1034,42041297813759992265004813484311380000),(1035,1139544862318485724),(1036,38689795687281930933903407),(1037,5276264235128024588330),(1038,1116999922856960055),(1039,1121524412534620214),(1040,122057267609739),(1041,139102986404019),(1042,139100838338653),(1043,16980476124),(1044,131955220938833),(1045,6973445756352802979872),(1046,9039481123398356762680),(1047,9298248997517256466510),(1048,1139544860908855483),(1049,977349844924899357),(1050,131951059542065),(1051,1080943079768596527),(1052,70729761082542005487910974),(1053,1135028615085564057),(1054,100065222320144),(1055,563012083009585200),(1056,118211393175694),(1057,7084252354570109820987),(1058,999917328870465671),(1059,8191349782456284315798),(1060,85220540506186),(1061,977397681063780546),(1062,7084387452663326171179),(1063,136905372401843),(1064,16712007896),(1065,302093037177474007727421743159),(1066,136903694032953),(1067,122060287959175),(1068,136903694917816),(1069,684627416971264024),(1070,12953452704),(1071,131954348654736),(1072,515043508537341656271311437958),(1073,62871522186868501603516555),(1074,999887088743751819),(1075,1094477526070509718),(1076,1094477526070542490),(1077,9039481125597648486460),(1078,999910728445051019),(1079,1139547611231781084),(1080,139104933011691),(1081,16913006721),(1082,977398780709625990),(1083,423388948413816864),(1084,8191322754810400415879),(1085,133605831188693),(1086,864774697312247872),(1087,553993337540182041),(1088,576509136184401952),(1089,1094498968359362743),(1090,113255738122257),(1091,4612235522460495888446),(1092,576529477887787040),(1093,1139547611298758872),(1094,4464404833902378024992),(1095,36876296263881448235851818),(1096,36876591438814822623879230),(1097,1099011914909532372),(1098,4612194984015730270287),(1099,616567590699996018531475071121),(1100,869298094457725081),(1101,16443203754),(1102,9297861645066536943648),(1103,4612194976868434444305),(1104,118211594543254),(1105,4612194985665601798223),(1106,8781650092566124912779),(1107,38690127764698557099524143),(1108,999883239983292558),(1109,1099011914909311159),(1110,16309305554),(1111,136905506963639),(1112,136905574195416),(1113,38689980154724318236598334),(1114,693638465322098827),(1115,62128581632032),(1116,4058707078016749674510),(1117,5719040153687721467986),(1118,40378910957826703127137852536375443482),(1119,8966176068551893532811),(1120,864791193677455376),(1121,549489738181656602),(1122,139101174423712),(1123,71939646574251814482936002),(1124,4722929484506018873373),(1125,9002956969457071571008),(1126,869297544769020057),(1127,73451025250241278253842632),(1128,15772401871),(1129,999912927065718923),(1130,292768064666533913),(1131,562985691509096473),(1132,62264402639637908516241425),(1133,38690238445171796456726590),(1134,73450914385104509913620614),(1135,122056126611489),(1136,4612095880082298912797),(1137,1099011912359174291),(1138,4722789871818059030553),(1139,941322697173598296),(1140,4722789871818059030557),(1141,4722911482202070376473),(1142,130857454813366),(1143,109413756493959),(1144,38689795687284129890050095),(1145,7785075489943191248922),(1146,977351494192562208),(1147,1139544862251368636),(1148,67103352950434546278785162),(1149,62129655578703),(1150,136905506832571),(1151,549489738181656650),(1152,531473140380483654),(1153,423388948413816857),(1154,16175161566),(1155,4722875441310759321679),(1156,950360688727310483),(1157,9150666055327558467782),(1158,1925342),(1159,8781708649256550088842),(1160,136905506881719),(1161,136905506832567),(1162,1071980969417162886),(1163,614085362801592058547415859383),(1164,8191327264457945694343),(1165,8892402629995448893585),(1166,3468402267055859392541),(1167,12482764855),(1168,12282282134),(1169,136905507086552),(1170,869297544366366874),(1171,106115422896285),(1172,9187577548526832779416),(1173,136905372827856),(1174,999887088609575051),(1175,131402378166411),(1176,67102983740807103183405190),(1177,544971293200973849),(1178,534855082416361340200658010191),(1179,38688024583651132520529945),(1180,101167352135815),(1181,1949903),(1182,7932942225440269975638),(1183,38690127728669760617431095),(1184,36876185524866912287866959),(1185,7896026202252887867535),(1186,15704875163),(1187,1499271),(1188,562985691509030944),(1189,36876185524866361928048666),(1190,1116992773347090489),(1191,133605831123122),(1192,4722897966455654572094),(1193,15638225118),(1194,1974494),(1195,38690127764705704931876926),(1196,878302542450212950),(1197,1121518367435989142),(1198,1818831),(1199,1071984268556034183),(1200,103366643826845),(1201,117653717237785),(1202,8781713157805590683853),(1203,684615868742893592),(1204,124806851911818),(1205,136905372663992),(1206,9187550532977188077721),(1207,8634076128429630292122),(1208,38690238206454624839532573),(1209,106115489857689),(1210,9335115465721481019580),(1211,105563317329944),(1212,837755303000883335),(1213,133603012305043),(1214,9187577551823354388658),(1215,1139540462862344379),(1216,2810217878390610458066540088819204722218237977),(1217,8966117537150907105427),(1218,1121515618656944322),(1219,16175055055),(1220,139104932790425),(1221,3468402267056396263453),(1222,508957339655839761),(1223,100615448510510),(1224,1053955574717079606),(1225,1139544860908806301),(1226,8670987650219026014347),(1227,968375087236792467),(1228,38690090857708407898202174),(1229,8781618566815152193671),(1230,139104396075228),(1231,999887088273989767),(1232,38689980177243966513332286),(1233,563016481593065532),(1234,999917878961954951),(1235,3948026620171965292614),(1236,1080970025790341264),(1237,71939646574253464287297730),(1238,38689980177243965640892478),(1239,38690127751196555317272638),(1240,1139532215182966941),(1241,999917328870269063),(1242,1121515617918664857),(1243,1121502421899804825),(1244,136905372664009),(1245,139104932921527),(1246,423388948413816861),(1247,139104932823227),(1248,136903694885065),(1249,5050916750343899865333177101279264),(1250,9335174031209139765404),(1251,1949911),(1252,8375371313497579864114),(1253,121509726724252),(1254,102816619405466),(1255,1925335),(1256,136904834932815),(1257,9187528012229667905686),(1258,1139516821147631786),(1259,869298094524833937),(1260,133056611442779),(1261,1121502422705299616),(1262,56524071293044243475513390),(1263,4722875446807511826479),(1264,1139516821147680944),(1265,106115489988765),(1266,9187564040477333979289),(1267,136905573990601),(1268,6604483882421463040082),(1269,133055471313042),(1270,1761487),(1271,118211392790675),(1272,9150666055327558607046),(1273,15973671119),(1274,562999987106488352),(1275,122056059527303),(1276,819741454247182390),(1277,38690127764705704931713071),(1278,999899733328871571),(1279,139104932790456),(1280,599233705897469476963019874366),(1281,85771571814541),(1282,999912927468372113),(1283,136905574121665),(1284,139104932954300),(1285,133606435135689),(1286,136902151209136),(1287,1121515067424571552),(1288,136904768463032),(1289,563013729324072989),(1290,9298249001915302977622),(1291,999899733328863374),(1292,465521977735462572025622945806),(1293,563001636373930013),(1294,292768064398032928),(1295,76473450376141908490027165),(1296,9335169524304802873450),(1297,2454451369739659004851612786483232),(1298,8966135545502237212723),(1299,136905372827824),(1300,4722789871267766075421),(1301,1094505567106973866),(1302,508942495779250208),(1303,576508586428203033),(1304,1058448728715903115),(1305,837769594638655542),(1306,38689795484596856615723040),(1307,50033685176349),(1308,1053945679448522907),(1309,113812004118673),(1310,1071971074416623758),(1311,1094492920843780243),(1312,549489187821428762),(1313,12214722614),(1314,1121530463943221474),(1315,38689795687284129957158929),(1316,119311374639250),(1317,139104597278899),(1318,1925327),(1319,139104597278877),(1320,113261912383542),(1321,14564352151),(1322,576509136116908049),(1323,842273196279382070),(1324,8781708649256818393226),(1325,5030636783374682366923028856266814),(1326,1094478076094660755),(1327,106115221422237),(1328,4501537039220608606270),(1329,136905506963643),(1330,103366643761299),(1331,819733754846781494),(1332,4612167953619255418909),(1333,36876185524866912287842330),(1334,563012083009781839),(1335,8375371309098996416554),(1336,508963937799643153),(1337,139104932954299),(1338,36876296263881447094837295),(1339,453136230334535913870138818642),(1340,73148203409443723760812178),(1341,873799495061913738),(1342,4612194960923368357905),(1343,6161743979463571816470),(1344,83568924041249),(1345,73148203409419531283742855),(1346,968357492902936600),(1347,124259244040358),(1348,968390481809039554),(1349,1017931727178743942),(1350,8929224049003488002194),(1351,316949224232357621629400244256),(1352,1139544860371943580),(1353,76473745636656321524154521),(1354,616559428347356908882406244400),(1355,4169256924873861890073),(1356,139104060145843),(1357,33248374904215516744040465),(1358,8892389113698807398538),(1359,128655411323051),(1360,130857051480199),(1361,100615448510550),(1362,8191178612130775646294),(1363,1139541011677962287),(1364,84122774093914),(1365,5276264235128024588326),(1366,13960339591),(1367,999887088743727243),(1368,9335174031210079281335),(1369,1139547611231772898),(1370,102266795933759),(1371,117659958960218),(1372,927810248621277216),(1373,507950),(1374,864759853837975584),(1375,968374537145204799),(1376,414374600655503377),(1377,100061799694365),(1378,4501523518525920698394),(1379,103366643761291),(1380,4612194984015260295197),(1381,133605830893746),(1382,999901931882307726),(1383,864749957629435968),(1384,999899733731573907),(1385,36876591452328370553708631),(1386,4722789871817454780433),(1387,864793943195304000),(1388,864782948078452799),(1389,626464157735033522699033575480),(1390,12416393279),(1391,1094505567106941094),(1392,12550873258),(1393,1121515618388508818),(1394,4243161012352271491098),(1395,121510397894802),(1396,76473561196230583176806546),(1397,128655478448306),(1398,1094477526070378631),(1399,8191322743262038540422),(1400,1139547608614191257),(1401,626472924255484066382858109081),(1402,999917325514940563),(1403,85772107890721),(1404,950362337122140307),(1405,968374534997680271),(1406,50583440990233),(1407,475416127915340867367380451360),(1408,12550873235),(1409,8966162570948157792422),(1410,1139544862318485692),(1411,35737819283481),(1412,189339823411239593526659090266739604641032319917604926),(1413,16912711773),(1414,4612231017211601076286),(1415,1094498966547349654),(1416,16913465473),(1417,1044952773643403353),(1418,9150404799260976144438),(1419,1121523865061171383),(1420,136349643120727),(1421,117657945710681),(1422,136353804386393),(1423,423388398255300637),(1424,15973228699),(1425,9298212923638247186507),(1426,963883580156223566),(1427,134702523932822),(1428,8191029988944757440598),(1429,1053925882802675799),(1430,1089954680358510679),(1431,963875885588070463),(1432,1080977172481056822),(1433,508963937866612783),(1434,1121531011081502914),(1435,16711688349),(1436,1139545409590984898),(1437,4722659250934311682077),(1438,4722659250934244573213),(1439,84122774093878),(1440,119311374590104),(1441,4612235521359776063517),(1442,576511335945863200),(1443,4058765635258407272490),(1445,134703127953584),(1446,4888650045273050160951217225138208),(1447,576511335945928736),(1448,8781713157805590560972),(1449,4501487493027436552234),(1450,4612231017210325729309),(1451,102265051635847),(1452,562998336161030169),(1453,1974479),(1454,12953452701),(1455,139101174423728),(1456,1135020365459718225),(1457,927827294809628700),(1458,106115490046128),(1459,797205861105492048),(1460,103916198355094),(1461,101167351849095),(1462,999899733328896147),(1463,1094498966211616915),(1464,576522880616620064),(1465,864776894657339417),(1466,873798943158386822),(1467,999900284628238483),(1468,1099011914909589718),(1469,999899733328871577),(1470,626468993438311981215732400184),(1471,1099011915781652647),(1472,12953518237),(1473,4722776358269860708381),(1474,846779546229465235),(1475,1094498966815842487),(1476,4612194984014454849553),(1477,4612194984015327404061),(1478,4722789871817522159645),(1479,102816619511962),(1480,129758144315562),(1481,851249056633938012),(1482,102816686727318),(1483,842274297670328455),(1484,74961296707188074933354528),(1485,1139547609755197624),(1486,842270998262898835),(1489,139100771729562),(1490,819743103312715800),(1491,549472143847800858),(1492,139104932995265),(1493,12483018798),(1494,1121528814340161718),(1495,1139547611231748280),(1496,3984978655114472939567),(1497,3947882487940049616922),(1498,102266795712559),(1499,132506722255030),(1500,136905372745910),(1501,1139544861982597307),(1502,517963990765346838),(1503,8929151935873978343439),(1504,128655343706227),(1505,4243030392569445408790),(1506,4501550554418611208254),(1507,5756041755717075517473),(1508,83572547657757),(1509,70374918914128),(1510,66526628151321),(1511,33248928387619565565501457),(1512,139101174431904),(1513,576527830432464958),(1514,106115489988753),(1515,549472143847866394),(1516,16443244673),(1517,623985859804967667872587481233),(1518,133055269232695),(1520,1080969473349263407),(1521,128656685785135),(1522,136355549028417),(1523,1990851),(1524,1099011913835569335),(1525,131406874632330),(1526,3468402267055859392538),(1527,5111766447781489331753722070089784),(1528,117655193960495),(1529,549710060877723473718491005014),(1530,8191228170421394473117),(1532,999887088743817363),(1534,999913480378261639),(1535,8781668110263102259343),(1536,8596759261228730548271),(1538,999905782857687197),(1539,4722659249834733010976),(1540,4722915986902753198139),(1542,576527830432464955),(1545,720662262310920334),(1546,1094498968627724434),(1548,616549754874751149741250912316),(1549,136905573990593),(1550,136905506881729),(1552,4612235490020875804698),(1554,9039999101684585906355),(1557,292768064666468384),(1558,7896134267199508103200),(1559,40380189022005442638623264743470587990),(1560,4722897968105123438651),(1561,8966140054593583571030),(1562,292768064599359517),(1563,1139547611231649980),(1564,4501523500931586908186),(1565,64683287310046093348831264),(1566,139102986404025),(1568,4612194960923368480800),(1569,1121528814138663057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577738,get4 s2577738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c225a4c9ad0d19 0x2f8a584c1a50716 0x14cc35e4b9f90e2 0x2c245394ba18d76) (w 0x2f7e1e488f49613 0x2e8a0c0c1850301 0x43406283f51612 0x14bc49f4b098276)) (q (w 0x11b411d8af297ef 0xff61c483fc95e7 0x16043488af314e5 0x2c24062810d0b0a) (w 0xcf41e88736818b 0x198426b85dc867b 0x1cde000833d0dba 0x2bce24484830d7d))) (q (q (w 0x6142f281eb0b9d 0x1cda584c25d04b6 0xcf434647378f6e 0x4d409d87b70e6e) (w 0x31606283f50242 0x26b22b0c30b0ac1 0x1342e9473789ea 0x7e45ca4bfb8d12)) (q (w 0x316062810f1807 0x302e2c8824d0ec5 0x1c2c607c10f1729 0x2d12062c0c515ba) (w 0xf3c2ee4b45879e 0x8c43794c118bce 0x8e44014c178c3e 0x307e29286ce9007)))) (q (q (q (w 0x176c18681351875 0x3141fa81210d72 0xfcc3454c2387e6 0x4ec0628c230b0a) (w 0xfd41f986b8818b 0x1914126868a9847 0x26643494c2787e6 0x19f411887f89853)) (q (w 0x19e261dc6830c1e 0x1a0c27c848911b6 0x24fa61fc6550cea 0x2e0c33c4c458912) (w 0xc345c1c1350c1e 0x311e09086750ba2 0x4d40c28b3d0c2d 0x186a624c4890bb2))) (q (q (w 0x6142b68537024e 0x1c342ee412789f2 0x49e5d584f9024e 0x173c30681851679) (w 0x31245d58135024e 0xdd400883f5188e 0x49e2c280c51756 0x1b1430b83d50c59)) (q (w 0x534467462d8912 0x49e09d8126919f 0xfd43e38c310d19 0x214c3494c318cde) (w 0x22c2623c4d309b6 0x1d741e88c4707fa 0x1a2418681350c22 0x1edc2c0869107ea))))) (q (q (q (q (w 0x174c618855510e6 0x195c3b780110242 0x4ec06281270cde 0xc340908b82824f) (w 0x442e883f50cea 0x56c0fa43fd818a 0x97412f817b045a 0x8c451a8c3a82b7)) (q (w 0x7d6307868307aa 0x224a1fec13b07f9 0x136c2d783ab0502 0x4ec624475d8f12) (w 0x30c627a86209707 0x8942e58a9b0c2d 0x1aec06e86169537 0x1d5e54d87569877))) (q (q (w 0x177411280dd17ad 0x65c3ab81850b96 0x43c0f081dd02a6 0xfd45c18121026a) (w 0xdd409383fd0402 0x56a54dc0c51756 0x1aec2ee8185009a 0x4d430d86d50c5e)) (q (w 0x48405f8a9b0a6e 0xfd45c184fd038e 0x2eac1ba812707fa 0x1b7a1fec13b018a) (w 0xe3c51b462f8a56 0x2a6e3de856c8dab 0x1aea5c1c4f10e19 0x4d4623c617146e)))) (q (q (q (w 0x19e2624c6c3071e 0x48409a813b067a 0x172c36a85dc9897 0x2cf431146d58bca) (w 0x4d436a830d0b8e 0xff41fa8c4b1892 0x4ec06283750022 0x4d419e85dc8b8f)) (q (w 0x171c0c2813b0242 0x3140088bab07ea 0xc5219ec58507fa 0x184434685d307a2) (w 0xfd409a813b0d12 0x31419e80110242 0x72c2098326862b 0xc9e2b7846d08be))) (q (q (w 0x5fc19381670d1d 0x1340be817b02ca 0x1a240f085d302a6 0x1a441fa810f0276) (w 0x21cc3db85810402 0xcf433783150ab2 0x3141ba8bab024e 0x49e0f281e0818b)) (q (w 0xc5630684f30c45 0x2982062c3f30189 0x1634189432789f2 0xa0413d84288627) (w 0xff60d28aea867b 0x40428f82e51369 0x81c11c8803020a 0x271222fc69f012a)))))) (q (q (q (q (q (w 0x1b122c6c7890756 0x171e30b862d0462 0x1b5636d83d10c41 0x276436b852d0db5) (w 0x96c38c8c169007 0x305e0ce8ba293b3 0x312610d85ad0e7d 0x147a625c5d70cd9)) (q (w 0x35c4da802b166a 0x2f6c022828901af 0x2cd604a82070202 0x26d414884410a41) (w 0x313613d89148883 0x15bc627c281000e 0x314e04a80cc98a3 0x147c27280db0521))) (q (q (w 0x412272c201136a 0x314a082c095048a 0x5e05481e1002e 0x1baa054c5370c5d) (w 0x13bc360462f9002 0x314e1408b509003 0x147a1d7c1ab075d 0xea410080ad036e)) (q (w 0x1ed62b787b4815b 0x762547c57f151d 0x3156100856f0876 0x2e5262bc0ab0aa1) (w 0x2b743858c59814a 0x1aea62dc0011756 0x9345304c5d87ea 0x25c2630c48918bf)))) (q (q (q (w 0x31962c28c638256 0x39c2d68aa90229 0x31a6631861a98cf 0x3112635c9ab13c9) (w 0x15b2622c24d0b0a 0x12241268585156e 0x3122636cc5b18ba 0x15bc0738c671542)) (q (w 0x186a637c40b0d46 0x16140998c6f12e2 0x31224b8c6df049a 0x1a8c0738c6700aa) (w 0x25c42ee8c6918cf 0x1b7c1c685270dae 0x31b412685850cf2 0x31724b8c0c518b6))) (q (q (w 0x24fa634c73118c2 0x28c3e54c6d849a 0x1dfc07385ad022a 0x185c09585c698df) (w 0x12245f1867518de 0x93419345c7849a 0xc9e02583f50b8e 0x186222fc0e708bd)) (q (w 0x161422f8c7198c6 0x1b4a193c24d064e 0x9342c28327127e 0xc9e02583f50b8e) (w 0x183222fc0e71669 0x19b42c2845f18c6 0xc9c32e804d0b9e 0x1952193c3f5049a))))) (q (q (q (q (w 0x171c1938011127e 0x31462d824d0b0a 0x185a193c3f50096 0x1b0c637838f1436) (w 0x12245f186b90d8a 0x2cd6126856c88bf 0x117c631c73118bd 0x19d2639c04b07ea)) (q (w 0x1cc463988a7914e 0x9342c283f5064e 0x1d82193c0c518b6 0x16b408a8c738146) (w 0x3522d6c77f01ce 0x9c1ff8389040e 0x161408880ef0ec2 0x31d6312812b1616))) (q (q (w 0x87408a816918e5 0x31d42da4c738efe 0x2c2c312812b18e6 0x1b1402685e70b5a) (w 0x1a0c37683f50efe 0xc9c29485330da6 0x31462d85850096 0x14a462f432792e2)) (q (w 0x31de0738a188b6b 0x16142da84f918e2 0x28c6244c71849a 0x31c263cc0e7022a) (w 0x213a638c3f50b8e 0x5940bc8af3040e 0x31c4089821b043a 0x16d2427c3f5049a)))) (q (q (q (w 0x122463b4c718912 0x56a63dc3f50cba 0x2fc63d860d0256 0x198c27e824d0b0a) (w 0xfd432e84890c52 0x28660898a1882b7 0x16d20adc84f02b5 0x117e39883f508be)) (q (w 0x15bc2058aa111b9 0x213c3eb86c0909f 0x1974361838f03d6 0x12245f186b90d36) (w 0x8742b687310b0a 0x1cc422f81130436 0x161429483f502b6 0x25c40628c5b049a))) (q (q (w 0x14cc636415b864e 0xef222fc4890b0a 0x18940958c7516c2 0x16143bf85ad18e6) (w 0x1bb424484f9049a 0x19b41fa86c508be 0x12241268a190da6 0x1b121dec3f50d8a)) (q (w 0x189222fc3f518c2 0x1f5e2c28b0b11d2 0x16b410d884f0439 0x1bb45f387d701ce) (w 0xe3c22f8533071a 0x19b427c83bd0df2 0x31462d815b0da6 0x229a0adc32712e2))))))) (q (q (q (q (q (q (w 0x1a0c27c83f50a52 0x25c40ad80110caa 0x56e62d824d0b0a 0x2ba2193c12b1439) (w 0x117e26d83bd834a 0x117a2d6cc450d8d 0x200c2d6445f8efe 0x213e2b78a588b5b)) (q (w 0x15444ba82e500e5 0x26241d689b508e2 0x17743518797004e 0x2aa2453c04b009a) (w 0x229c10e811502d2 0x117e025845f0b5a 0x86c08a81970945 0x2874095861b01ce))) (q (q (w 0x2adc22f86dd03d6 0x31740628c5b049a 0xb8c578445f8096 0x31844018729186e) (w 0x69410c44a38d46 0x1ca455984550b5b 0x25c65498988914f 0x2adc2518a1994e6)) (q (w 0x31dc30d44a38d46 0x1b740f58a1d0256 0x1224330845f0946 0x117e62d824d18ba) (w 0x128e09581330b95 0x136c062877f0779 0x29660d2821a877b 0xf721dec3bd0226)))) (q (q (q (w 0x26244df82e30756 0x2a4e10e80e714e6 0x9342c28be31401 0x2a9c5394a0187ea) (w 0x2862554c56d07ea 0x14bc5544a19800e 0x5a43bf8a190b3a 0x154438089889433)) (q (w 0x2bcc553869b1256 0x342ce4aa98912 0x2aa40bc4ab3800e 0x16145008a190096) (w 0x2f740b283f5049a 0x316c22f83bd1526 0x7ac1934a19818a 0x39c45986eb0c3a))) (q (q (w 0xfd45f1824d0b0a 0x31165f18b349527 0x311429987e90dd5 0x161402581150136) (w 0x5940bc83f5049a 0x2a4c10d821d032e 0x1fa61fa824d17c6 0x1224553869b18ad)) (q (w 0x7ac19386169527 0x31161fa86c318de 0x313e2b78c4f18f1 0x16b410b84e315d1) (w 0x169440e8326842f 0x86c08a80a311ba 0x9343bf8c4f042e 0x1cc43f485ad02d2))))) (q (q (q (q (w 0x31462d845f1432 0x16b40b28a931036 0x117c1fa824d0fd2 0x286439880c518b6) (w 0xd6c01482908fd3 0x334140840f05c6 0x213c2a6854f01a2 0x3bc0da889b15c2)) (q (w 0x86410e8a650222 0xc9c310402987ea 0x296c0f58c5f0a5e 0xc9e126858501ce) (w 0x45405189ad0b39 0x1dfc6228489064e 0xa40b4824d0b0a 0x5e2193c7311402))) (q (q (w 0x44c10d8a99154e 0xa40b283270096 0x286439887e91402 0x31462d824d07ea) (w 0xe2c4d6402988be 0x9342c283bd0cd2 0x1974244865f08be 0xc9e62d802907ea)) (q (w 0xfd432e84891165 0x85e07682168eff 0x2cfc10b881b0229 0x12242d6816502d2) (w 0x19a23f4c3f50cba 0x1dfc33287e91332 0x122419387310cd6 0x117c01483f50cba)))) (q (q (q (w 0x31462d824d0b0a 0xc9e4b887288053 0x119423688f10cf9 0x19fa22fc4890b0a) (w 0x161454d8327135a 0x19e432a84f9049a 0x122454d477f8912 0x2df23f4c3f50cea)) (q (w 0xe3c22fc58508be 0xfd433a868103d6 0x1dfc3f4865509f2 0x13e41fa867518a2) (w 0x56c01480110caa 0xa662d824d0b0a 0x56e05282011729 0x317a3bfc1ab15d5))) (q (q (w 0x206e1fa87e997c6 0x10be216842f0da1 0x305440ec157081d 0x219c10d878d01da) (w 0x294601478d8356 0x183c09581f4909f 0x19fa0fac24d0b0a 0x316c630854109ea)) (q (w 0x1ef41fa86750022 0x15b246ec029109e 0x161446e89718f0a 0x1ef462d8489049a) (w 0xa442783f50cea 0x16363ae858c91bb 0x2a6c27a89ad8cfe 0x452500c9710402)))))) (q (q (q (q (q (w 0x25ec3b280e5101e 0x7d433f840b06f2 0x15bc100844f09ea 0x19d4052824d0b0a) (w 0x25c433c868307ea 0x9342c286830a52 0xfd433a84890cf2 0x318429789ac83eb)) (q (w 0x19d2227c6790402 0x1d92407c3f518c2 0x23a200bc0e5002e 0x161400b860f0e86) (w 0x2aac08a40178cf2 0x7844bd8153002e 0x19d424480a5049a 0x79422f401787ea))) (q (q (w 0x203c297867f002e 0x19e42278681071e 0x5e0fa83f50cea 0x1e1427a82011359) (w 0x4446e81f5002e 0x31462d8029109e 0x11bc48d401787e6 0x14ec28740298ade)) (q (w 0x10cc25a830507f6 0x13e44a841f58a22 0x1b9c36686bf0db2 0x61c12685850cce) (w 0x225c1408bac889f 0x2f7461785da88bf 0xe2a29dc56f09f2 0x14ec32f85cf08be)))) (q (q (q (w 0x5fc2b7844f1036 0x1b9a227c3f5030a 0x1bb222fc6f30a4e 0xaae15586df0a66) (w 0x2f744a8444f889e 0x199c37386bf0db2 0x203c2b78bac901f 0x161422783bd081a)) (q (w 0x316c1fa8187049a 0x1ef429d856c877b 0x16141de86550cfa 0x6140c3817f049a) (w 0x316c1fa8be3002e 0x113e3988a60877b 0x1fa2407c38f0a21 0x1b623f4c3f50e62))) (q (q (w 0x200a40dc6e70a66 0x1fa662d87e907fa 0x1cc43f487bd14c1 0x316c1268be3077a) (w 0x24fc36643bd87ea 0x9342c28af30cce 0x115446347e9830e 0x10ec513814d043a)) (q (w 0x171c34d85d90226 0x44e1fa856f0912 0x86c04683570681 0xd5e10381a511fa) (w 0xe2c2e7843b119d 0x5fc2b78c5f0a76 0x171e1fa87e9030a 0x171c32f853b14c1))))) (q (q (q (q (w 0x5fc12687e90226 0x1b62089c3f5030a 0xe322e3c6f30a52 0x15b2089c11306ae) (w 0x161457983578b8e 0x1fa63988187049a 0x233e20581a5129d 0x135412bc2570f05)) (q (w 0xa4446786c11572 0xf3c1c78029029a 0x1a6c36286c30bb2 0x6142c284890d72) (w 0x1e0e2b7817f0fd2 0x113a467c8cf0521 0x113e1268c690f06 0xe3c30d812b1191))) (q (q (w 0x1b1c36e85dd18ce 0x233a46ec5850dbe 0x233e014856f029a 0x2f9c46e85290bce) (w 0x44c3f4844f071a 0x316c00b818502fe 0x44e1de83f5018a 0x1b3436c8bf70ddd)) (q (w 0x113e4538aa90cce 0xfd4227846d14e5 0xfd45798c5e889f 0x28c02a8114914f) (w 0x85c52e81690b46 0x229c29786ef0b5a 0x113c39888350db2 0x85e2c2824d030e)))) (q (q (q (w 0x15444ba82df18a5 0x1e540e5846d057a 0x15bc0898217089f 0x5c0bf80c518b6) (w 0x25d2089c3bd07ea 0x1e540e5846d057a 0x19e429d8c710d06 0x1954339867d0cea)) (q (w 0x5fc1fa83bd0226 0x316c00b8185030e 0xebc4d786ee8227 0x2bcc33e86cd0b8e) (w 0xfd40c3824d0b0a 0x200c5304217814a 0x13bc46d42bd885a 0x1b1c36986d10d9e))) (q (q (w 0x16143c6815b057a 0x1e1453042bd814a 0x19cc3de8c55077b 0x5fc1268be3057a) (w 0x5c089821707ea 0x95c5a742bd98b6 0x1b0c1e784d5071e 0x1ae435d86c50d82)) (q (w 0x298412bc5850912 0xebc1c683f5049a 0xebc0ad842f014a 0xd8c068415b814a) (w 0x8044da84410a3e 0x122429483bd06c7 0x19d433c86830052 0xaf40ad86730ba2)))))))) (q (q (q (q (q (q (q (w 0x9341fa80a5042e 0x316c00b818502fe 0x1bba0adc113018a 0x1b3436c83af0e6e) (w 0x61c1268af30cfa 0x280210bc0a507ea 0x2f8c42780110f7a 0x44c0ad83f5049a)) (q (w 0x85c227858518b6 0x15bc089815b07ea 0x5c0bf8c5b0b0a 0x7ac12c401787e6) (w 0x1af423386be8227 0x319411c861a82b7 0x85e62d824d0a52 0x85c11c8b3b0c49))) (q (q (w 0x8841268585114e 0x14a41f4421798b6 0x85c0c38356857b 0x316c126858515e6) (w 0x8e430b421787ea 0x1aec1e787f90256 0x15b4110824d0912 0x12fc1fa824d0b0a)) (q (w 0xd5e1fa824d0b0a 0x70430d88330a3d 0xebe2948239040e 0x4ac10381c10d91) (w 0xebc11c8b0b0c4a 0x85e10b8c5b06ae 0xd5e33081eb0db9 0xebe32e81eb0d85)))) (q (q (q (w 0xef62948c650c35 0x1b4c37c838f0fad 0xd5c12c43bd877a 0xef2216c5850a52) (w 0x9343f488a70472 0xebc12c43bd87ea 0xfd412685850912 0x88412685850ada)) (q (w 0x10b6110842c8883 0x10b433681130df1 0x88412685850882 0x11063c18be2885b) (w 0x9342c28c690ada 0xd5c1c781f4889f 0x113c29486c70dba 0x7d62b7817f0b0a))) (q (q (w 0xfd436f844118bd 0x14cc46786ec8883 0x1adc2f38441071a 0x5fc0c281f50dbe) (w 0x316c10b83bd085a 0x18620fac3f5002e 0xe2450d860d09f2 0x8e410381c10a3e)) (q (w 0x1ddc36942178e62 0x5c0fa8217077b 0x7d461f801083eb 0x316c126858507ea) (w 0x85e1e888b683eb 0x19fa216c24d1855 0x19e43de852f10e2 0x122412685850ada))))) (q (q (q (q (w 0x110408986808883 0x1954110824d0b0a 0x1d0c4de41138cea 0xfd408944418c1e) (w 0x113e3398af08227 0x9142c287e30c1d 0x1ed4227868103d6 0x61c0c2867d0ba2)) (q (w 0x8ec32a811302fe 0x5c1108c5b049a 0x13e432a411383ea 0x7d4089823b0022) (w 0x213c089c3f3002e 0x12242da867883eb 0x2da2227c3f50cea 0x135605284bf8402))) (q (q (w 0x110229dc0170226 0x1a041c78679048a 0x4422786830a76 0xfcc00b8c5b03ea) (w 0x113e61886188883 0x22d229dc0ef001d 0x12fc3c245ad81ca 0x11040fa83f3014a)) (q (w 0x35a00bc0170226 0x4cc2ec82071886 0x1a6c36283cf1386 0x12245f18af30d76) (w 0x15b406bc3f50ade 0x2a40628c5b049a 0x317a089c585002e 0x2a42b641f58152)))) (q (q (q (w 0x16d609586168883 0x15b412684890c5a 0x9342c281130f7e 0x5c05483f518b6) (w 0x89c2c282588227 0xa40a68a2484b3 0x5d42ec840b039a 0x9640bf818504ae)) (q (w 0x1a6c32e86c5075e 0x15bc2448be315e6 0x2a46314029849a 0x5c1fa81130052) (w 0x134c429411398b6 0x1974360854d02eb 0x12245cf8aa70d76 0x2cd462d41cd8abe))) (q (q (w 0xc9c36d462d8b0a 0x14dc29887bd0d46 0x4462d81cd0c5a 0x44c1fa80170416) (w 0x15341c7882c839b 0x122455386c3075e 0x2b6a193cc5f0b0a 0xe3c2c289070792)) (q (w 0x1b642368548875f 0xebe36d8c5d075e 0x14c43de86dd06ae 0x44c0e683270a6e) (w 0x82c0088c5b07ea 0x10ec1284113802e 0xfd457981cd814a 0x9342c284410402)))))) (q (q (q (q (q (w 0xc9e089801718b6 0x36445a819f001d 0x7741bc8197041e 0x96409981e50bb2) (w 0xfd434d80a513ea 0x65c587420f844e 0x95c0b9840b041a 0x1b141c78227041e)) (q (w 0x12245f18c5d0d86 0x2a405283f5049a 0x316c19381f502e7 0x44c00b820b0022) (w 0x15340fc8b2683eb 0x29462f820d954e 0x163436d420f87ea 0x80410785370a62))) (q (q (w 0x7740d086da841f 0x1ef436e83af03ca 0x83c62f85370a62 0x7d41fa80a5041a) (w 0x82c0088c5b0226 0x5cc0144113802e 0x1b5a014c3f501ae 0x2cd206bc6ed079e)) (q (w 0x161412380a90052 0x82c00880c518b6 0x2b4a014c113002e 0x1b040b9c40509a6) (w 0x24ac020824f0a2a 0x157c105856f0876 0x1a6c5798be3154e 0x28dc30b41f58912)))) (q (q (q (w 0x7d4361838f048a 0x82c008848918ba 0x1ef443886da83eb 0x82c31685370a62) (w 0x83e2b7824e841b 0x316c1fa81f50419 0x91e0d884ca841b 0x93e236840b041d)) (q (w 0x158409582450c35 0x1b6c1c7824f0db2 0x14c43de8c5d0dba 0x7d41068c5f0a6e) (w 0x44089802907ea 0xa600b820b18b6 0x1544209835f0b71 0xa2089c56f0a9a))) (q (q (w 0x314444b402987e6 0x7d627c838b0b9e 0x2924264420d89aa 0x2ebc3c4897b13a6) (w 0x1bbc052820109b6 0x1d744e2424f8cce 0x1394144800b1566 0x7d41008a2708e6)) (q (w 0x13d427c824f041a 0x2fb406e8622841b 0x152a12bc3c907ae 0xb2427082570296) (w 0x205a12bc3f50d86 0x95c3758a210156 0x1ed414884e10dba 0x1acc37885e5029a))))) (q (q (q (q (w 0x15bc1fa820d085e 0x6140c3817f09e2 0x279443a8428829b 0x15bc20689470876) (w 0x21d4612420d87ea 0x10ec1bc82490a42 0x7741fa856f041a 0x2a7212bc0a50402)) (q (w 0x966140800b04fa 0x9641b1846f144d 0x7d60fa80a504ae 0x7d433385410ddd) (w 0x61c0bf84f509f2 0xa41058011030a 0x7d60628c5b002e 0x22d402a84790b55))) (q (q (w 0xb245f680d9022a 0xfd436186dd02ce 0x6845874257814a 0xf3c12b86eb0816) (w 0x10bc36e85e5014a 0x15740fa87310ed6 0x440a6818509e2 0x316c00b80290416)) (q (w 0x81c5d7414d818a 0x13e41c5881f03eb 0x136c1244257892e 0x178a106c201041a) (w 0x13d4020892b0642 0x83412c836308da 0x26c44ce4041814a 0x10403081330eae)))) (q (q (q (w 0x83412c83630516 0x29410081e102a6 0x82c126858504ae 0x2eba020c3f50aca) (w 0x29bc123420d9802 0x19940b382c9041a 0x197426d88710616 0x15942c2838b0cc2)) (q (w 0x8361fa84f90aba 0x15bc2068c010851 0x26c459e844e848f 0x139423884bf0aa2) (w 0x1abc06d824d0b0a 0x36c18582a9048e 0xfd42c286c1128e 0x106c2644247814a))) (q (q (w 0x25ec5d787891492 0x8040f0824709b6 0x104127820d014a 0x922020c4f509f2) (w 0xe2c103820d89be 0x102c4358a44840f 0x81c33387f30cca 0xe2c3308227079e)) (q (w 0x13e42ae8585077a 0x73610081cc840f 0xf3c1858c1907f5 0x1bdc36d86ef044e) (w 0x91e1fa85850d82 0x14741d5841b1125 0x6d4068424f8a3e 0x93c26284290a26))))))) (q (q (q (q (q (q (w 0x36c1bc82a9048e 0x8040f081dd039a 0x15bc0208207014a 0x1061fa84f50aba) (w 0x1cc421781f90a0d 0x82c008814d0082 0xa40628c5b002e 0x3842c4401787e6)) (q (w 0x10ec2b78c6a8053 0x31620585a88083 0xa206dc8b30d19 0x7d4206402981be) (w 0x160434880410876 0xfcc34388730f6e 0x1a3c299856d07ea 0x1f1c1f9876f0e16))) (q (q (w 0x37e00b868d07ea 0x1dbc385870d0cdd 0x1a341fa87c707e6 0x11b428a807c829b) (w 0x1c2c2b6407d8876 0xfd43e383f30ede 0x31434941cd802e 0x734294852f0d2e)) (q (w 0x37c00b868d029a 0x1040b9807c818b 0x160443886910d26 0x3142aa88730f6e) (w 0x1a2c3b7868d01be 0x5c34383f307ea 0x316299868c80fb 0x134460a808d0435)))) (q (q (q (w 0x5361a5869681bf 0x14720b9c79d0ad9 0x26ac4b641cd89be 0x14bc34642078ade) (w 0x95e1f5868c848f 0x10602083a913c9 0xdd20fac43b03e9 0x9660528951172a)) (q (w 0x1a2403e82010f3e 0x2b434780170d1a 0x93a154c01700fa 0x2940f082a909b6) (w 0xaa603e8201015a 0x1a4c1f983c10d15 0x1a3c34482c90a66 0x228a190c017079e))) (q (q (w 0x10410386910866 0x7740f0824f098a 0x1a241008687014a 0x1a5c19080ad0f8e) (w 0x1a3c03e868d0552 0x1034020424f802e 0x21cc2c0869103ea 0x7d600b8687049e)) (q (w 0x1842107c19d041d 0x2724107424f87a2 0x14bc34384e508e2 0x2940ee81970d1a) (w 0x6741ba420f8402 0x2940ee87c70fba 0xccc10786970402 0x7d403e868b0f3e))))) (q (q (q (q (w 0x83e00b86930d1a 0x83c154c40b115d 0xfd40fa807d015a 0x1f412c868c815b) (w 0x1a2c27886890f6e 0x1a3c00b80ad0d2a 0x121c06d41f5802e 0x7d456e868b09e2)) (q (w 0x1a3c05686950f6e 0x36e1f980170c7a 0x36a0facc290d29 0x1edc5a440db87ea) (w 0x2b43cd86930f8e 0x1edc2d3420f802e 0xc86298866e84b3 0x1a5434584f104b1))) (q (q (w 0x532056c017015a 0x1f400b80ad0892 0x5e1f980db041e 0x2b61ba8add18b1) (w 0x1f405683f5002d 0x1f609e826a802f 0x2f0433f85350dd1 0x1b3c29686ca815b)) (q (w 0x2b6056883881b7 0x2b41c583f30391 0x10cc451881e815b 0x25ca0a6c2090e92) (w 0x5c107c13d046e 0x13dc3e040ad815a 0x9665f186650dda 0x45f180ad1342)))) (q (q (q (w 0x19b40a6865e864f 0x13bc27b866b0cba 0x9645f183270716 0x2b600b8001015a) (w 0x1ba20a6c3f317b9 0x1b040a686db12a2 0x1baa056c0ad0cd2 0x53637686e71752)) (q (w 0x187c38d891d0cf9 0x188c06e852284b3 0xed412c8ba90d02 0x96600b857d0b02) (w 0x1adc58887ab040d 0x1b0a103c5770b02 0x96416486bf1752 0x160400b83f3040e))) (q (q (w 0x15dc0a6840d0afa 0x5c05685810afa 0x1b745d486d884b3 0x15f42c083f3040e) (w 0x5c20680ad04b2 0x2c4402086f2840f 0x83c2bb85810d6e 0x5c2068207015a)) (q (w 0x45f18a9a8083 0x19d429a86bc815b 0x83e1018bd0840f 0x96636e84f30cc1) (w 0x83a193c24111ed 0xd5e00b834b827a 0xd8e37585330db9 0x8321bcc1b30995)))))) (q (q (q (q (q (w 0x70426543af8412 0x29a436e43c18366 0x1a0437586f90c46 0xfcc3988a9a8853) (w 0x1041d7800117c6 0x14ac33d446f802e 0x11bc1d78b1088f3 0xebe1ab8041002e)) (q (w 0x23406680670229 0x1a0a033c34114a6 0x19a237c5350a4e 0x1dec28f84cd0756) (w 0x137c0d981bf1352 0x82413589b70082 0x1bca033c3af002e 0x2b21d5c5810aee))) (q (q (w 0xebc1d580670e62 0x14d4332406786ae 0x59c37340ad8caa 0xfcc03344bf8cfa) (w 0x20a41d5875080cf 0x19c0908143028e 0x19e1ab8017075e 0xd5e00b823307f9)) (q (w 0xebe33684f30df1 0x10603383570081 0x15b2033c23312e5 0xc642a74357885e) (w 0x51c3b4431989c6 0x7f409e826e87fb 0x60a26ac0170082 0x13541fe8263014a)))) (q (q (q (w 0x1f400b804103fa 0x1f600b804103fa 0x2da2131c30b107d 0x51c26ac26b014a) (w 0x139600b804103fa 0x13940fe813d1351 0x10600b804100fa 0x19e00b813d00cd)) (q (w 0x4f41308bb51755 0x135609e84d480fb 0x5c020807d15ba 0x30e445e85e28083) (w 0x1774054857701ba 0x17442e785e70b96 0x204c108862289cb 0x186c2bb81e70492))) (q (q (w 0x92439741e78c4a 0x1e9c1248b108423 0x2c2c18681e70252 0x15dc46d41e78392) (w 0x13940f38c5d0d8a 0x79e0e482111616 0x92455c838f0d85 0x1b1430b85d90252)) (q (w 0x72400081e70912 0x2f441da81c10366 0x88403e804107e6 0x5c13783fd04d6) (w 0x8465e8801683cf 0xe2e1c5840b0781 0x19e2220c3ab0881 0x1104341867d057a))))) (q (q (q (q (w 0x1b1446d8c5c857b 0xeac579838b057a 0x1d6215ec3f30392 0xaf402040a98152) (w 0x5c03e800104d6 0x1d42000c21103ce 0x4f400040419052 0x14ac37b4001802e)) (q (w 0x149433f41e78a62 0x2f120f3c1e70d06 0x80c000421189e6 0x8443614001802e) (w 0x9642b642118cba 0xe2e29485dc857b 0x179a000c0670001 0x7f426a40678716))) (q (q (w 0x110627886c28717 0x600b838b0001 0x200bc4e311ed 0x24a42a7400187ea) (w 0x91426ac4e70717 0x180c098869089cb 0x14bc29b867e8a0f 0x1c1c19181908a2b)) (q (w 0x26741ec89b10226 0x14c436d411388da 0x17c2191c5150cf2 0x1bc2291c5fd0a6e) (w 0x1faa292c66709e6 0x14bc302452b81ce 0x14dc32a452d8bfa 0xe7436145418cc2)))) (q (q (q (w 0x14cc535454b8bf2 0x17941ce85c88ac3 0xffc200854b061a 0x16360fd89fe8b13) (w 0x6540db8ba90795 0x9ac087813f03ba 0x40fb824116ca 0x4bc2ed43cb87e6)) (q (w 0x4bc2e545b98bf6 0x2312316cbc90bd2 0x1a521e5c3cb0242 0x14ac0fd866f1706) (w 0x1a2c34683f50f8e 0x1a3457f83cb07e6 0x1a2c00085f30722 0x1a3a364c3f30796))) (q (q (w 0xfa43488bb10226 0x119434a853709e2 0x14ac16681fb0cde 0x1a341fa86870d12) (w 0x49430883f30d16 0xf2c00085f30d92 0x1b240928611048a 0x44e00083cb0be6)) (q (w 0xfac2a7809b164d 0xc6434983ff0792 0x1a2c2f983910d1a 0x13940fa46c987e6) (w 0x1b2409286110632 0x7d61f985f30d1a 0x184218cc24515fd 0x7d418c8125048a))))))))) (q (q (q (q (q (q (q (q (w 0x1a341fa87c70226 0x1a2c00085f30722 0x1a4a089c3f30796 0x39c4e641f595ca) (w 0x1a3457f83750633 0x1a2c00085f30722 0xc6430844e587e6 0x42f984e5024a)) (q (w 0x44e1e5811306ea 0xf2e304839d0df1 0x100c1ff83cf16c1 0x1b2621d8b1689cb) (w 0x1ba637983d50c3d 0x1cde2c483cf0795 0x1d0e30483910da5 0x180a272c73709c9))) (q (q (w 0x22da39bc5e906b2 0xe4436687499616 0x2e6239bc7430e6e 0x7fc5c047519616) (w 0x1d660fb8b808eaf 0x2272220c4410d71 0xe24364475d8eb2 0xfcc0008b990eba)) (q (w 0x1b1a364c7591616 0x1b2a3b4c6dd09e2 0x244a3bbc61914d2 0x1e0e1f989111492) (w 0x2c923c6c15b0d89 0xfcc000875d0e6e 0x1b261fa86c90eb2 0x1e1421484f10eed)))) (q (q (q (w 0x1812214c7690ed6 0x113c09285fb09ea 0x67c57987830ada 0x1d5c137862d031e) (w 0xfd41f9800103fe 0x113e05486c90242 0xf0420583f30851 0x15b4364812104d6)) (q (w 0x18b40c78af30152 0x48413783f50002 0x49430b47378d92 0x1cdc1ab47578bf2) (w 0x2e04316818f15e6 0x1b2409083f504de 0xfcc000844f0152 0x17f41e7860886af))) (q (q (w 0x1bc2227cc11025e 0x10a239bc6cd09e2 0x49430f44298f4a 0x7dc1ab47598c06) (w 0x1d76073821c86af 0xd5c11981210871 0x303c13543578d92 0x183c11f84388ed7)) (q (w 0x10e609085f1024a 0x1dae11981f70ed5 0x4c00086c90872 0x56c2a2435786ae) (w 0x67c3c1415b8d8a 0x1e7c278869503f6 0xfd43e387dd07e6 0xdd434683f300f6))))) (q (q (q (q (w 0x1ee08983570d2e 0xc6430881251579 0xfcc34583910d2e 0xd5c03d80010be6) (w 0x11bc23c407b8226 0x67e12189d68227 0xd5e37385350cf9 0x44e23781130dd9)) (q (w 0x20fa21cc317107d 0x7c2237c3170312 0xf3c45b41f1828a 0x1b7c23d88d888f3) (w 0x13962c484e51822 0x106e28e841b099d 0xe12364c14514bd 0x2ec207477793e2))) (q (q (w 0x1ec4aa47838166 0xc342f1479584aa 0xa843bb47a78d82 0x1a0c0b386ec8eef) (w 0x24340ce86268f57 0x1ed627786f08c4f 0xe123e0c8010d85 0x14dc35d47d78542)) (q (w 0xad41db47e38cea 0x1c5215ac381070e 0xa8424a884104fa 0x1fa62418b0c8e2b) (w 0x1882320c6410a39 0x181a3fcc6231346 0x182430186050fd2 0x20061e886da8fd3)))) (q (q (q (w 0x1c8a409c4f507d1 0x1e544d447238722 0xe4436648178272 0x2574020481f8c06) (w 0x95403d88170c5a 0x1fcc36c40418f2a 0x205e59586ca8f2b 0x18623bec0e50ef9)) (q (w 0x5aa416c5e90722 0x10fc1d8416b9042 0x244428e841b06a6 0x10a41f4441b8342) (w 0x3c447388a48853 0x1d5c02c84950236 0x44c3a887590852 0x183a214cb0b163a))) (q (q (w 0x4c2f8868316b2 0x11d420d8b1d0852 0x7040ee890d0172 0x63c0b581a10062) (w 0x25ec09f826b04de 0x95403d80411702 0x3c0ab8a7a82d7 0x10a6028886c8837)) (q (w 0x10228ec0b5133d 0x70432046c98d92 0x190609f89db0062 0xffc09287f90c49) (w 0x1d465858b1d0fd2 0x1a043078b550cf1 0x1d4400986830cfe 0x8840c78b690172)))))) (q (q (q (q (q (w 0x190409f826b04de 0x1ec020816b0d92 0x2e408e404184aa 0xfa43ab416b95f6) (w 0x9aa320c3ff0eb2 0x60e052813d0306 0x1b264bd8b8101e1 0x1d842d281971841)) (q (w 0x3645bb81dd0eca 0x79c08c811d006e 0x60c4fb86c9076a 0x29408c811d006e) (w 0x95403d8041027a 0x60e02d87128083 0xdc02f89ef0f91 0x1d415f802e83cf))) (q (q (w 0x39408c402f80e2 0x4640f3811c857f 0x7dc02041e78172 0x179402686c28083) (w 0x1d465df85e28d93 0x2afa000c3e30001 0x29c54243e38172 0x1fe62488a2a8fd3)) (q (w 0x4203ec07d0e15 0x4c47041f183e2 0x20ce00589589043 0x2eca41cc3671279) (w 0xfb44d3484f8026 0xc6e249831a90a7 0x304a435c3e5163d 0x4dc432486d826a)))) (q (q (q (w 0x21d62998b5290cb 0x2e12128c1fb04a1 0x160c38c4087810e 0x225e1f2889e9127) (w 0x62a381c24d0e05 0xfc438a418b8496 0x5ae1f9816a8e2b 0x25a44ec1b916d1)) (q (w 0x6bc2dd40978822 0x16ee29a89fa8823 0x23c20bbc56502ed 0x93426b489f8912) (w 0x228e244818089af 0x143a452c253151d 0x12240bc48a78afa 0x204612588109167))) (q (q (w 0x28a245ac4870fd9 0xfc43bb48bd87ca 0x14062ab85008eef 0x2662282c57d0a09) (w 0xfcc3a643e587ca 0x1f2467c13d0e9b 0x34419407d8ad6 0x20ce0098bc28ad7)) (q (w 0x27021f6c3ed0ac1 0x160c44f42bb8576 0x135e2bf84d68ac3 0x204244fc0131869) (w 0x159c28048118afe 0x1ec31380408a03 0x2d45ba404184aa 0x42c541883891b3))))) (q (q (q (q (w 0x7c53c410b8172 0xf442e548db9366 0x4bc2f848dd8bba 0x6545b248e18ba2) (w 0x23a609f88e78482 0x9b2478c82907f5 0x23a402044a5894a 0x23a612a807b12aa)) (q (w 0xdc5bb8b6b0f91 0x246e05c8119023a 0x23a602088e91189 0x17c20c4c1891711) (w 0x177249ec6010a6a 0x13224a7c5d10a6e 0x2ddc20d495984fe 0x25c605a880a92db))) (q (q (w 0x9224ccc0dd0c49 0x3a4d0c1ff0382 0xa2448b49a38352 0x23a45d5491784f6) (w 0x225e44b85d0934f 0x24be08c892f01e1 0x25e24d4c421070d 0x6f42674979806e)) (q (w 0x2b440d68387084a 0xdc4bc8b29067e 0xd9c05c8119023a 0x26ae1108ba692f3) (w 0xa9c28c8b0303c5 0x2ca44d9838302ae 0x2db408c80e5023a 0x26b61b380b91236)))) (q (q (q (w 0x25e2198c3310521 0x19f24bcc91b135a 0xe3c36649ad8a62 0x14c434049af8de2) (w 0x270e31389a69383 0x246a4cbc1a9132d 0x9fc48b49c58426 0xd7415a4917850a)) (q (w 0x16fc0d680b3099a 0x7cc51640b3867e 0x272609785d2856b 0x17c24e6c1f3114d) (w 0x27f24e9c66f0262 0x21942f049d7826e 0x4ec3c349e58c3e 0x27d6572861093e3))) (q (q (w 0x2fd24fdc3eb0bf9 0x268c10d4a01847a 0x1b0429786ba9433 0x49e0938a2c9443) (w 0x289607680e70b49 0x124c17f4a2981de 0x17ca029c053059e 0x14dc3af4a2b9392)) (q (w 0x14dc3464a538eca 0xe3c1c0801094b7 0x14dc36c4a658712 0x29ae0f9870294d3) (w 0x1ae436382170c31 0x29e619c84cc94df 0x87a541c1410201 0x126412f4a858352))))))) (q (q (q (q (q (q (w 0x245c00744998806 0x296e52d866e922f 0x1a32547c5310ce9 0x12642b6424f849e) (w 0x2a4e11e8a188933 0x1a3c346894b0d11 0x34416180cc9297 0x29a6534867c8587)) (q (w 0x2a6634085370db9 0xcd254dc13516f5 0x1e4c2cc4335860a 0xf3c1138500953b) (w 0x242604789088a03 0x1b4a525c1b71495 0x245c3aa4aa9983e 0x221644285dc922f))) (q (q (w 0x1722555c08b16dd 0x2892559c1330262 0x289656b80ef0256 0x1692029c31f00a5) (w 0x21ec1ed4ab98256 0xd4e1a98290957b 0x128c30881290ba5 0x2afe2eb86f88947)) (q (w 0x2f5a569c0a91811 0x2b6e12d87118e22 0x29e246dc00511b5 0xcfc26844e189c2) (w 0x9ec1bf4a79835a 0x9ec4854ae984fe 0x242e207800f050a 0x103420787831305)))) (q (q (q (w 0x6ac077878e8f07 0x5ac0f3478f9072 0x173c53e865483cf 0x62437849838cda) (w 0x1be437585e50ca2 0xd40234a7d8d86 0x267e05b899e808f 0x180a404c0b11011)) (q (w 0x202a578c5e1025a 0x66c32a4aff8146 0x3bc2d14b038c1a 0x1aac1484b0f81da) (w 0x2c7e11387f2962f 0x1992593c46d16a1 0x1ffc32b4b2b89e6 0x19940cd860c8fff))) (q (q (w 0xfb436f419b8cda 0x1b7a59ac6ed0d8a 0x120437349999332 0x20443404b3b8ea6) (w 0x1e563ca86d69023 0xe1259ec1671165 0x2cd25a4c01f0036 0x15d437849999332)) (q (w 0x13cc4a84b518ae6 0x1a24113815a96a7 0x1a325aac87302b7 0x177a2eec5dd0266) (w 0x20142004b598266 0x1d16009874496cb 0x177a48ec8051239 0x1a3c2d8813313ee))))) (q (q (q (q (w 0x3940718bab0e66 0x29c08e81190096 0x1a325b4c8050242 0x4c43004a819502) (w 0x20141ff4b6b8d1e 0x1a34113879496df 0x2dd648386f28f2b 0x1872595cb2b0dd5)) (q (w 0xa341ed498b9316 0x12344e3428d8516 0x2e0e5a4805e96fb 0x219430089f70b61) (w 0x2b525c2cb590262 0x1e743ee4ad5900a 0x4740728b829713 0x2dea5c1c0a70232))) (q (q (w 0x17cc3e4813501ca 0x2e41ff839d134a 0x21cc1f980131712 0x201434684850d2a) (w 0x26963ce89508f93 0x2e0a5c4c48b138d 0x179a5c1c3f3026a 0x20143628b61179e)) (q (w 0x1a24242868e96c3 0x1b5c24286ba9733 0x102c1718abc973f 0x10144564abd8156) (w 0x2eb61058ad2974f 0x51425b89b700ed 0xb9417182df031e 0x516402888680ef)))) (q (q (q (w 0x1af2172c8050e71 0x15b425bc7531676 0x2eb239cc8050026 0x1d4e40284b716a2) (w 0x221e29287f31655 0x48409b850114f9 0x221c1f9820b12f2 0x1d4c1ef82270792)) (q (w 0x25e409087c88a03 0x1e7410583f31012 0x1d4c28086890d1e 0xf243ca83df0792) (w 0x1045d5450196fa 0x1f264028b510eda 0x57c2828635012d 0xfec24d883f0562))) (q (q (w 0x2cac114830b08ce 0x2d444e188870a4a 0x1d4c3e483f3100a 0x12dc10580a90792) (w 0x126e55e850116fa 0x56a280c3f31385 0x1a3a0adc20b0152 0x25a282c6910fe6)) (q (w 0x2e1445b47538562 0x13623e4c3ed0dce 0xd3c3a2894902ba 0x15142a1846916de) (w 0x4843a7850682bb 0xfcc31886e302ba 0x2eaa0aec4b90fe6 0x11a6402834f830e)))))) (q (q (q (q (q (w 0x25240988b690c01 0x3640ae86e708d2 0x202410580a90f92 0x56e0ad850507e6) (w 0xfec536815f0ea5 0x1a44347830b107e 0x89c114862b0d12 0x13f40ad815d900a)) (q (w 0x2df41e483df157a 0x15e4348415b8936 0x56e5be815b0aea 0xf7a0afc3f310ad) (w 0x126c0ad8229966e 0xf2455e879482b7 0x126c59b815b16fa 0x4bc304415b87be))) (q (q (w 0x1d8443285e71706 0xf7c45b880902be 0x1b145be86f30792 0x2b4a0adc3f302b6) (w 0x201410584b710e6 0x1e7458f8b2a88d3 0x4d44bc84690a4a 0xf7c1e489550416)) (q (w 0xa341ad83b7157a 0x1fcc283446982b6 0x241c373449b96de 0x161c5aa815d0936) (w 0x2af423484fd0752 0xe2410580a90792 0x56c1ad83db05be 0x4720aec80510e6)))) (q (q (q (w 0x3ce05c859901e6 0x20143e588f31365 0x16c419689b288d3 0x11a440283ed0786) (w 0x39407187a1057a 0x233c053811901b2 0xedc40281431386 0xf7c05480130792)) (q (w 0x56c2bb835b051a 0x161a0a1c20b02ba 0x241c36c42bd85be 0x57411481428787) (w 0x1aec18586d88287 0xfcc55e814282bb 0x46406c8b348287 0x2af41f98135014e))) (q (q (w 0xa341ef83c9076e 0x8a60a1815b06b6 0x8a41d488e50c11 0xe241e4869710e6) (w 0x11a6402815b0286 0x1b141e482bd16e9 0x2d845d542bd900a 0x82c15e83ab00ee)) (q (w 0x1b7c37682c9090a 0x2af41c488050d8a 0xf7c1ed84690452 0x1de0ad835b0286) (w 0x1af41128167109d 0x50e3448c3b0c2e 0x201400989511315 0x1ec45f2869082b7))))) (q (q (q (q (w 0xaf614f88788453 0x11a63ce812b0629 0x2caa0b9c80502e5 0x11ec1ff449b9282) (w 0x240c2fc447b900a 0x82c0a18baa89b3 0x85c18a4143900a 0x22ec2cc45058a4a)) (q (w 0x245c196814900a2 0x141405c838103ce 0x20243db83670e72 0x187a2a1c80502be) (w 0x20a444f86231446 0x151640284b70026 0x151430882170d21 0x2eac0f3813b17c2))) (q (q (w 0x1d04196815b0a0a 0x1edc10587bd0a86 0x2014404814302be 0x1b641a7889e8287) (w 0x82c0a1868d0c36 0x20240f34143900a 0x4ac30d415b82be 0x11a4606434f8d1a)) (q (w 0x1ef40a1812102b6 0xf2425b87b70416 0x152c26c414392aa 0x1a244d8829d0a06) (w 0x150e40283d90792 0x2c5a2a2c8b70a49 0x2e41c2829d116e 0xf641eb83c90a8a)))) (q (q (q (w 0x4840ad849a8af3 0x1edc1e48bd30af2 0xf641eb8331065a 0x201400984b70a86) (w 0xcc6540847a82b7 0x56c4d8829d0a06 0x1edc10587bd0792 0x1dc0a183d912aa)) (q (w 0x24c05080ce8287 0x50e1f981428143 0x56e236848b0825 0x102c171834707b9) (w 0x89460340ab8156 0x11ee14589ca8827 0x50e1f9890d0285 0x2a4224dcab31455))) (q (q (w 0x1e240d884e10372 0x1dc0a1854389b6 0x15e421f89b08af3 0x1dc0a184db0a36) (w 0x16042c286908287 0xdfc21088ac8af3 0xd541208a908b0f 0x1dc0a185710b0e)) (q (w 0x1ce60b388748c57 0x90c09c84a50ae1 0x50c121854d094b 0x23da3a2c62b00ee) (w 0x50c3a2862b0486 0x15f4361462b80ee 0x1dc271862a8e8b 0x18be2be862e8c57)))))))) (q (q (q (q (q (q (q (w 0x1f323a7c57d0db9 0x24523a9c9c312aa 0xa7415b83850042 0x18aa3cac4910816) (w 0xa423d8c0770156 0x1ec41ec83d70f2a 0x1f323cac62b00ee 0x18ac3ca89c3120a)) (q (w 0x18ae1f988050286 0x50c31584db1835 0x16d4344414380ee 0x1edc23483fe8b6b) (w 0x2bf42fc462b900a 0x1c2419847958d12 0x1ec6095861e8663 0xffc2da83e90d22))) (q (q (w 0x16d41ff47c9900a 0x28dc30e47f3900a 0x1c7c348484f8d1e 0x2dec06c8bec8e3f) (w 0x20141648b6f0242 0x1f2431587f3109e 0x8a41c480130792 0xd6c23d83b712aa)) (q (w 0x1dc05585370286 0x1a344de861a8c57 0x50c1c483c90c56 0x1364344462b900a) (w 0xffc384850707d2 0x149226cc8050712 0x1f26402876d120e 0xf240798afb11e1)))) (q (q (q (w 0x1f240598229100a 0x1c2411483890792 0x50c00983c909b2 0x18ac1ec89550452) (w 0xf64198853700ee 0xf244aa82290c56 0x2ce1f9814300ee 0x3ce22e84a50599)) (q (w 0x8a62c983d90155 0x11ec1db800112a9 0x2aaa198c14306b6 0x24bc08c833f1352) (w 0xffc09080a70ae2 0xfcc3e688050416 0xf2423d83b70662 0x3cc0a1835b0712))) (q (q (w 0x3ce1f980b300ee 0x14dc00987c90ad9 0x140440287cd096e 0xe241e480f30f9a) (w 0x3ce40280b30286 0xcc607980ab00ed 0xb340d884510995 0xfcc22e857109c6)) (q (w 0x2cc03b80f30662 0xfa44aa86d881e7 0x2cc00989c304b2 0x82c3de86dd0afa) (w 0xfcc40280f30d76 0x2cc11483c28167 0x3cc35d86dd0afa 0x50c1c480770792))))) (q (q (q (q (w 0xb7c49540b3900a 0xd6c1ee82e301e7 0x141a114c1430166 0xfec2da83318616) (w 0xf0e402857907fe 0x2cc1d483890452 0xc9a114c3c90286 0x2cc26d82291752)) (q (w 0xe9403b89b100ee 0x2412114c1430166 0x136c0d984cd06e6 0x9041d483890786) (w 0x8a426d835b1522 0x50c05983c900ee 0x50c05983a51362 0xa241ed407780ee))) (q (q (w 0x2f9c03b40b3850e 0x1be42bf869680ef 0x225433e41438f52 0x6ce33a867b0d06) (w 0x2ca2114c24d1469 0xdce1b380b90f1e 0xe9623385750a7d 0x13921e1c54b0f29)) (q (w 0x2b542e943fb900a 0x2d4c32a43ff8d12 0x129634086750cf6 0x219a26cc73f0fdd) (w 0x3a272c1570176 0x192401e850181d2 0x2694347453f8e2e 0x39c1f987e08a97)))) (q (q (q (w 0x164e2bb86c48adb 0xb941968ba71129 0x19d433d86830cfa 0x70429f462b8792) (w 0x25ba29fc4e51156 0x131c4b080fd01fe 0x2df431585710b0e 0x152a07ec07707be)) (q (w 0x15b41db40ff8286 0xa3407e835b0a97 0x1dc1ef8b7d0c56 0x15145e940fd87e6) (w 0x161e432885a86b7 0x3fc1ad8ab30262 0x12dc2b6815f0786 0xfcc2a5870b0286))) (q (q (w 0x21ec456833f0a7e 0xf24315828d01fa 0x2df415583df00ee 0x3fe0f28a2c81fb) (w 0x3f420288fd0365 0x22ea0a1c07716fa 0x131c10d88050792 0x6cc1558143065a)) (q (w 0x8e403b8b7d080a 0x2df403b84050366 0x61c131414387be 0x19bc33e8bab0367) (w 0x201433a867b0d06 0xd6e0908a9684c7 0x98a1e1c0eb0a01 0x1dc07e814314c6)))))) (q (q (q (q (q (w 0x158432340fd96fa 0x1a3436b86d908ce 0x2df407e86bb0dbe 0x50e1f98c0481fb) (w 0x19d41858b6713c5 0x19ec341867d1726 0x1dc07e83c90286 0x3f655e8b7d07be)) (q (w 0x19f20a1c35511f9 0xacc2524263916e 0x4ac5ef44c78eb6 0x98a280c8050c1e) (w 0x183c09585011162 0x136c3ad866f0792 0x14fe4c289e68a03 0x14042a5c3d91362))) (q (q (w 0x19e407e84c709b6 0x1292263c0770cea 0x15f432a8679123e 0xc9a252c0770d02) (w 0x129407e8ba909b6 0x2ac07e44a5898e 0xfcc48684a48157 0x1a344a8868e894b)) (q (w 0x14064028bc4898f 0x201425b8ba10421 0xf244a883948423 0x4ac30e43958f6e) (w 0xe563db839512a2 0x186c36c830b1719 0x20143db83c9072a 0x15121cac7b7098e)))) (q (q (q (w 0xf24108839508d2 0x4ac347421196fa 0x1c2c10843958c3a 0x11a605388a88423) (w 0x1622055c0ab0421 0x39c2b68427026e 0x3f43db823d0792 0x84625280ab100a)) (q (w 0x8f4108812117e9 0xfcc07e80ab094a 0x84611b88f68157 0x109e30085330bf9) (w 0x8464aa84e30421 0x2aa263c13d12e5 0x84607e84a50422 0x11444ea84c51775))) (q (q (w 0x15c410885a908b2 0xfcc07e80ab094a 0x136c11d8a908157 0x3f405584a50286) (w 0xf6426d853e8287 0x3f405581431362 0xf244aa82628157 0xfcc337812b0cea)) (q (w 0x274a0a1c0770c1e 0x15fc200829d069a 0x201418586810cde 0xe9c4e988b68423) (w 0xfcc4aa867d0422 0xf2433a81431362 0x50e05580fd00ee 0x846324803d0e2d))))) (q (q (q (q (w 0x2ac0a184e506e5 0x29e421087828287 0x15c40a180050012 0xfcc48683f30156) (w 0x50c3a980aa8287 0x150a0a1c3f3100a 0x3f40a183c911ea 0x19bc307812b0eb6)) (q (w 0x136c2a5880500ee 0x842131c0fd0286 0x2ac4272840f0476 0xd3626d8be9067e) (w 0x2ea433e8581134d 0x2ac0a1834d04c6 0x2ae402807701fa 0x15fc5a982990d4d))) (q (q (w 0x1dc413e86870496 0x1c005800d1106 0x3f6359828104fe 0xf741db80c91199) (w 0xa241428ae90f32 0x136c07e83f3050e 0x19cc05984c90a8e 0xa0413f86a30d36)) (q (w 0x1b0a03bc0770156 0x13dc37a40ab905e 0x13bc33540b389e6 0x1bb207ec0b30cd2) (w 0x100a0a1c6c5090a 0x20143904263900a 0xd3640283c4850b 0x1cf21b7c80506dd)))) (q (q (q (w 0x20141784373900a 0xbce40282f285e3 0x21da17ac80505e9 0x20141f043b7900a) (w 0xf864028b0c878b 0x24d2200c805127d 0x20143a34403900a 0x11664028a1a88a3)) (q (w 0x26f21f7c80507dd 0x20145d544a5900a 0x13264028bec898b 0x169a29fc8050b75) (w 0x20144ab4543900a 0x151e4028a608a8b 0x224203dc80500f5 0x2014474454b900a))) (q (q (w 0x10640280408b13 0x23222d3c8051171 0x201432045bb900a 0x190640289c28c57) (w 0x1262339c8051295 0x20145114499900a 0x1c36402870c8e43 0x15dc3778ba90ded)) (q (w 0x81442c473d8b02 0x1d4e14089588e8f 0x24723adc55706dd 0x1a0a3c1c2c907a6) (w 0x2743ad47959332 0x1ea600d88da8eb7 0x2d923e4c9ed17b9 0x4ec2f1830d1002))))))) (q (q (q (q (w 0x1b042ab81350c42 0x1b6a3f0c1210f92 0xdc2ce47ef879e 0x1fce08e8119011a) (w 0xfcc0af80a70e82 0x1f840598bdd0752 0x1f2445b86c08fc3 0xf3c56a47c99002)) (q (w 0x20be59b8620900b 0x2aea3e4c0b30f92 0x1f243498567152e 0x20ba3e4c7e10c0a) (w 0x1f240988693024a 0x2ce3f086050166 0x1bbc24689c717b9 0x4b430240b38166))) (q (q (w 0x155c0f2820104be 0x63405986690ace 0x193c3a8817a8f93 0x6343e481e102a6) (w 0x2cc33485650ace 0x103421847518bc6 0x55c152890d0f93 0x61c34947e1892a)) (q (w 0x2cc33485570b12 0x2d9416b849e905f 0x2ec48c42d78622 0x5c454a40bb87e2) (w 0x16840f281ef02a2 0x1b9416b8a2d0452 0x1a4c2b286330d5a 0x2cc33485570b12)))) (q (q (q (w 0xc1c1e68b6482a3 0xb5e2c48aba82e3 0x19a42b385570d26 0xdec29043cd8166) (w 0x18ce182826286f7 0x19a409880a50c09 0x1b52356c3cd0166 0xc2c36083f510ca)) (q (w 0xf141318b6f0bc6 0x70c49446d58aae 0x167435686d48dcb 0x1b3c59680af016a) (w 0x2cc33480a50172 0x4040fd86e48dab 0x6fc08146e5820e 0x10c37283b70792))) (q (q (w 0x19a41e680e5026e 0x10bc3678b2d0166 0x188440083b68dcb 0x1b3c59686ad079a) (w 0x2cc33480b9014a 0x1e9c0c882fc9003 0x10ec1e68255060a 0x155c40086e504c6)) (w 0x2bc05a859d0d5a 0x1bbc05286cf165a 0x19a405c842f0daa 0x2fd8166)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1826969),(8,117660630597718),(9,516155),(11,1139544312495554748),(12,62871485144761566481203340),(20,122407096840672632358789126),(22,900817241850847366),(23,53198639705774138227523718),(24,12685074598),(32,1135013221251416111),(35,85772310020237),(41,8892389111500119351435),(51,138548129783824),(59,133605495595214),(60,16980475997),(61,1004403330808021039),(62,12215066687),(67,103366643605651),(75,4427691495236538007586),(80,65289927079803932852248712),(84,16912957563),(85,9298276038911934242894),(86,1053944579600900150),(89,133048893849655),(93,972895730905047175),(94,963870386017198219),(98,105561371533376),(99,458091013175300982749267083404),(105,999917878961709191),(107,138554169442397),(109,1089999767046414422),(111,8966135550998989988018),(121,1121528814205903053),(126,136355683680375),(127,833228057832972320),(130,9335043381186522202265),(133,4908892834447809662257727370649746),(137,138554170097787),(147,55314481242003827188949024),(161,1135035762783256687),(162,563017031550353470),(165,8744238626131537256495),(166,8633945489401927565418),(167,1139547611030438076),(168,2776772206439811824773876799596061208590155801),(170,23757471843),(172,12215181455),(173,1139543212648112304),(174,131955220496465),(175,14497276039),(181,968374535937212561),(184,576510785384718368),(185,614076294640081489210523516990),(186,606627495841284146276619214903),(187,309520977762821076142776508458),(192,4058639516323945988113),(193,118211392749707),(196,4612194984014454841361),(197,4722659247084745785361),(205,623992508675596551167242788890),(207,1139516820946133137),(211,1099011914909499539),(217,4612194984014454988847),(228,117660227911766),(229,1139543212648169648),(230,136905507012792),(236,623997044324505297010971574448),(237,1139528365952467030),(239,133606435258566),(243,8191322743262978130054),(248,963872585375948886),(250,599221010811164825022881832986),(259,1053955574985613390),(262,136905507086520),(263,139101174235289),(264,1094478076094898315),(265,14429921343),(267,508956790973792285),(276,4722875425365692899360),(277,851247403742150682),(279,123617277192009961460531234),(291,105561371598912),(292,136905574195384),(295,105563586011200),(296,136904768413846),(299,7084067686645966045206),(300,136351656632410),(304,102816552321087),(305,70374650413088),(306,131953610063935),(312,80273610948675),(321,2434136767347830231678982132613144),(322,62128312754193),(326,16913244361),(330,138554572808238),(332,133606502392010),(337,117653516050487),(340,136905507037367),(341,16913350779),(345,105565600006207),(346,4464621008332886638617),(347,130857051955366),(348,1121528814340014256),(349,16711819465),(350,8191322754810601742471),(351,999887088743792779),(353,55616491349509745386061958),(354,128103306305670),(358,16980476089),(360,113263389532298),(361,128656686538890),(363,106115154051134),(370,4612167954171159003215),(374,118761685827734),(375,1135012665119735840),(376,495439944778072078),(377,495439944778039310),(378,495439394686681102),(380,118211460325578),(381,133056477839526),(382,133051041374322),(385,1071970524056518795),(393,2028461339989285086503550016831505),(394,1116992773615968284),(396,12550856861),(397,8670969627573977489550),(400,864793391291850816),(401,16241868923),(403,1139544862251368641),(404,131955422773392),(405,65289410570967669760229521),(407,2028466291749516060052333485178886),(408,8855301930077360087073),(410,40047820886123415834520529503980355609),(411,62128313196576),(414,15973810371),(416,117661972979858),(417,133055135768722),(418,133055269986450),(419,1139544311555875029),(421,16980123801),(422,549489738181591066),(423,105563585986593),(425,977397131307974850),(427,1080992565912625264),(428,563012081130143773),(429,5940360534230187761689),(433,136355146326136),(438,4353827965996922167366),(439,531473140380483606),(440,896281202939060246),(441,299615645720110159724353552416),(442,12886425663),(444,134156727894205),(445,9187523502031762817175),(446,563017029738184778),(449,999917878961684615),(453,76473745668169972097417368),(454,16913416315),(457,4612231017210057261081),(458,1053947876390813729),(460,1085473625686147217),(463,1085484072456175761),(466,4612235521361185693788),(469,16913399937),(471,1135043457754038391),(473,136354006220952),(474,12953297049),(475,50583440990240),(478,1135024766056366199),(480,16309305533),(481,873801142584434822),(482,62128312811537),(483,139104530219191),(485,1135043455740772441),(486,133048893849664),(495,16913244316),(496,563016481593212990),(497,118209782366271),(498,4722911481653858361406),(499,47834259185689),(500,549504033309188158),(501,517963990832963606),(502,481935743771074586),(503,66526359715872),(509,76171477148607293730848800),(510,1085473625417654417),(511,62266763908466428225257504),(512,4722915982503162921015),(513,65289927052778483911098447),(515,13282155690358707970088),(516,117659958689855),(518,16242262243),(519,124804368777350),(520,1099011915446182035),(521,4722659249284775673885),(525,873799495061749898),(531,128653062004760),(532,999910728445075595),(533,1094505567107219622),(534,292766964349526048),(535,136355683942519),(538,101167351947411),(539,66528238559257),(540,563012083009323025),(544,1117010369157455950),(545,9150666055327558467766),(548,139104530292919),(551,1134990678645514273),(552,68724845707293),(556,68725382848541),(558,139101174431901),(559,1135039063197180016),(561,9298240007917839073450),(564,999917325045080206),(565,113810192121995),(567,563012083009314833),(571,73451025250231382111993990),(572,563012081935835168),(573,14832705692),(588,2596450522304480486197048061132832),(589,105563317993505),(593,105563586428961),(594,50583440990237),(595,4243165518152532975645),(596,139104530170044),(599,626472924403076050965243756749),(600,138555109081181),(603,131957100494959),(605,977381183086575648),(606,41875590740224147216997075302532956210),(607,8855491099955487432747),(610,1523758),(611,12953551001),(612,414381198463688730),(618,9335174015264610517144),(619,4464404830053214715921),(620,73450877491616360816525446),(624,1139544310817661106),(626,1094492919501873287),(630,292766965087731744),(637,15053083661530871545910),(639,12550750362),(640,549505682912428094),(641,968386083359834265),(642,614090801750042963899643977760),(643,1080969473886650401),(650,133053390217307),(652,131957033476281),(654,999899733328797831),(657,102264782938136),(658,1117024661198004336),(661,12550873245),(662,133051108515864),(669,873801142450143366),(671,576525630670594095),(672,102266796204086),(673,62266763836405537397276734),(674,4722915986902551748670),(675,549504033107746878),(676,139104530301116),(677,4501537040870949789758),(688,508966136822898735),(693,13087727702),(694,118210050629785),(700,16107700353),(707,67101175950878481436426264),(708,106115154051119),(709,102816686727334),(710,139104932790455),(711,1058470721364090935),(712,80273610948654),(713,138552290582606),(714,999887088542490771),(715,680106771759169623),(716,118209782169742),(717,1121496924475826326),(718,1089951383434608754),(719,12953477280),(720,14942313105852063088706),(721,1080944184179867760),(722,702641815480746012),(723,495439394686246926),(724,139104530219195),(725,1116972981198831736),(726,707149264204210315),(727,76473745663655377353769117),(728,1053922586415644778),(730,927847086824210465),(732,963853892805378081),(733,576529477686001693),(734,1427417854162581457445396562946634865632149570),(735,8966117537701804040339),(736,657604719695413264),(737,1139547611030438067),(738,62127709175822),(739,138554572234864),(747,68725584363552),(750,105562780680225),(778,4243165518152532975642),(787,122058744225975),(789,39881018436209064592321533520886038590),(790,85772108693537),(791,1117021362931638315),(793,114907555758112),(800,122058744193152),(804,1094478076094898330),(806,8781668110263102259334),(825,70729761370772379223457818),(868,9150512881256066572303),(884,1135039057962598493),(893,105562780868657),(894,495439944778072134),(895,62127709175878),(896,121510599205058),(897,4722659247634904252433),(898,1117024659184681049),(899,1139543212648169673),(900,977399330331181209),(901,12886392895),(902,4722897968104921874491),(903,130857723322563),(904,55313890820063541456216090),(905,118211392749710),(906,977399330868158606),(907,1094478076094898346),(908,38689795484596856347287584),(909,131951865233501),(910,999887088743768206),(911,8855301932278463569979),(912,299615645720110159724353544224),(913,3210089287832788213777),(914,1094477526137757831),(915,12483256427),(916,1139547611231781052),(917,47833453879321),(918,3948013102774872055822),(919,136351656632407),(920,136353804632183),(921,481917598943272974),(922,12482781247),(923,1117024663345487984),(924,3948044634570407501871),(925,316949224232560298457716695088),(926,1121529361075282034),(927,8965991420966902775942),(928,118761685926041),(929,1135024764043100249),(930,136353267327054),(931,136903694917825),(932,1134992875588280352),(933,1139547611231568050),(934,118208238657678),(935,16644055130),(936,5050919216553494441575207043735617),(937,16376553667),(938,963850593868234838),(939,927827295346475041),(940,1080949682677350433),(941,4759656335618532106265),(942,103366643761309),(943,80273610948698),(944,1134987379708313724),(945,864771402066083904),(946,837749804301860922),(947,837755852756664378),(948,136353804116058),(949,122608500039863),(950,1117005969500332110),(951,963875885588340800),(952,819735405792378934),(953,869295343665315976),(954,9150548936445525671993),(955,74962256325243359974776982),(956,1117010367546597430),(957,1121530462063755417),(958,999912927468429451),(959,1094503364929478839),(960,118210050654355),(961,4612167953620597694493),(962,1117010367815278650),(963,999901932352118931),(964,1139547611231617208),(965,8191327264456335310998),(966,9298240005716868702286),(967,8966085996559346000006),(968,1139516821147680928),(969,864771402401169472),(970,76170960639791922366349404),(971,102814740168794),(972,122060220686486),(973,1117025761380720704),(974,1116998272918937664),(975,1089988770453708864),(976,1818735),(977,1139547611231699122),(978,133606502391978),(980,1089993170043920519),(981,9298212957725321977899),(982,562985691509022737),(983,1139547611231748312),(984,1080949679992610849),(985,1121524414682103894),(986,1117024656970113136),(987,16644571265),(988,136351656714294),(989,71939794188743398278160584),(990,15704998011),(991,1134992872366907451),(992,1117025762320244814),(993,1089976668779077696),(994,927847083804196911),(995,113262583472192),(996,1090001967412461734),(997,927821796849270862),(998,16644964481),(999,9335137998014611202235),(1000,1085498366644265136),(1001,16108044399),(1002,9150679567226556186822),(1003,999917878962151574),(1004,999913480378237063),(1005,4611978786491785805853),(1006,563014831990071358),(1007,517946946456313882),(1008,1089993169507377287),(1009,113262180917326),(1010,4722911483303528161305),(1011,999887088743792787),(1012,118207634554904),(1013,12550873242),(1014,33249407921889691792883726),(1015,133049296502877),(1016,106115422945440),(1017,73148203391401284483465330),(1018,71939277558301695017074823),(1019,7711315545692685828144),(1020,133606435012778),(1021,589327770314104860232867307542),(1022,4888650045273050192476414616731680),(1023,9150449851754151936057),(1025,16242262139),(1026,4722929482856147451921),(1027,5030567465986332464735787311095833),(1028,1094496769738989715),(1029,113810192121991),(1030,1071985919098314891),(1031,4722911483302723117112),(1032,74960263297668294092652576),(1033,4501523530070524289086),(1034,42041297813759992265004813484311380000),(1035,1053959970750283865),(1036,38689795687281930933903407),(1037,131957099815024),(1038,1022417731935420554),(1039,1080981568514555993),(1040,562999985160208413),(1041,139102986404019),(1042,139100838338653),(1043,16980476124),(1044,131955220938833),(1045,6973445756352802979872),(1046,963856092365529116),(1047,8928760122710826557487),(1048,1139544860908855483),(1049,517946396499173398),(1050,131951059542065),(1051,1080943079768596527),(1052,968376736503939206),(1053,1135028615085564057),(1054,100065222320144),(1055,563012083009585200),(1056,118211393175694),(1057,7084252354570109820987),(1058,999917328870465671),(1059,8191349782456284315798),(1060,85220540506186),(1061,977397681063780546),(1062,7084387452663326171179),(1064,16712007896),(1065,481935193277063238),(1066,136903694032953),(1069,684627416971264024),(1070,12953452704),(1071,131954348654736),(1072,515043508537341656271311437958),(1073,62871522186868501603516555),(1074,122056327962763),(1075,1094477526070509718),(1076,1094477526070542490),(1077,50033282474013),(1078,86321931640974),(1079,1139547611231781084),(1080,139104933011691),(1081,16913006721),(1082,481939042305957930),(1086,864774697312247872),(1087,553993337540182041),(1088,576509136184401952),(1089,1094498968359362743),(1090,113259362074705),(1092,576529477887787040),(1093,1139547611298758872),(1094,4464404833902378024992),(1095,36876296263881448235851818),(1097,4169256928722756689952),(1098,4612194984015730270287),(1099,56220363837385566910365728),(1100,869298094457725081),(1101,16443203754),(1102,12685074582),(1104,118211594543254),(1105,355820107844632593),(1106,4464621008333423632416),(1107,545000433883217976),(1110,16309305554),(1111,136905506963639),(1112,136905574195416),(1113,2914864813214439653390),(1114,3947882487389488463886),(1115,62128581632032),(1118,576510785451458589),(1119,8966176068551893532811),(1120,864791193677455376),(1121,549489738181656602),(1122,139101174423712),(1123,71939646574251814482936002),(1125,9002956969457071571008),(1127,118210453250190),(1128,15772401871),(1129,999912927065718923),(1130,292768064666533913),(1131,562985691509096473),(1132,106664910053514),(1134,85771571404816),(1135,122056126611489),(1136,837753103238774817),(1137,1099011912359174291),(1139,1139542660073578640),(1141,4722911482202070376473),(1142,130857454813366),(1143,109413756493959),(1147,1139544862251368636),(1148,67103352950434546278785162),(1149,62129655578703),(1150,136905506832571),(1151,549489738181656650),(1152,531473140380483654),(1154,16175161566),(1156,116010826260627),(1157,9150666055322189250694),(1158,1925342),(1159,8781708649256550088842),(1160,136905506881719),(1161,136905506832567),(1162,1071980969417162886),(1165,999917327125766304),(1166,414381198463688733),(1167,12482764855),(1168,12282282134),(1169,136905507086552),(1170,869297544366366874),(1171,106115422896285),(1172,9187577548526832779416),(1173,136905372827856),(1174,999887088609575051),(1176,67102983740807103183405190),(1177,544971293200973849),(1179,38688024583651132520529945),(1180,101167352135815),(1181,1949903),(1182,1053944577587634200),(1185,7896026202252887867535),(1186,15704875163),(1187,1499271),(1188,562985691509030944),(1190,1116992773347090489),(1191,102264246067216),(1192,4722897966455654572094),(1193,15638225118),(1194,1974494),(1197,1121518367435989142),(1198,1818831),(1199,1071984268556034183),(1200,103366643826845),(1201,117653717237785),(1202,8781713157805590683853),(1203,684615868742893592),(1204,124806851911818),(1205,136905372663992),(1206,8191228168222102782090),(1208,113811735707783),(1209,106115489857689),(1210,9335115465721481019580),(1211,105563317329944),(1213,133603012305043),(1214,9187577551823354388658),(1215,1139540462862344379),(1216,2810217878390610458066540088819204722218237977),(1217,623978001565707162109170073632),(1218,1121515618656944322),(1219,16175055055),(1220,139104932790425),(1222,508957339655839761),(1223,100615448510510),(1224,1053955574717079606),(1225,1139544860908806301),(1226,8670987650219026014347),(1227,968376736571383955),(1229,8781618566815152193671),(1230,139104396075228),(1231,999917325514842247),(1232,1121528811319959735),(1233,7158178974346951868550),(1237,851247403742085146),(1238,1080966173405634672),(1239,1117024663345430617),(1240,1139532215182966941),(1241,999917328870269063),(1242,1121515617918664857),(1244,136905372664009),(1245,139104932921527),(1247,139104932823227),(1248,1116994970424639603),(1250,999917327058468927),(1251,1949911),(1252,864770297587572761),(1254,4464643554371321733145),(1255,1925335),(1256,136904834932815),(1257,864793393237540897),(1258,1139516821147631786),(1259,8191178613780848468113),(1260,5111761478491907553588130760482848),(1261,1121502422705299616),(1262,56524071293044243475513390),(1263,4722875446807511826479),(1264,1139516821147680944),(1266,8855437030921435578384),(1268,6604483882421463040082),(1269,133055471313042),(1270,1761487),(1271,118211392790675),(1272,999901931882307729),(1273,15973671119),(1274,475416127435712008451416121370),(1275,122056059527303),(1276,819741454247182390),(1277,5608328160749201588246),(1278,999899733328871571),(1279,139104932790456),(1280,9335052407079487930525),(1281,85771571814541),(1282,999912927468372113),(1283,136905574121665),(1284,139104932954300),(1285,133606435135689),(1286,136902151209136),(1287,1121515067424571552),(1288,136904768463032),(1289,563013729324072989),(1290,9298249001915302977622),(1291,999899733328863374),(1292,58639839069354975732777094),(1294,292768064398032928),(1295,76473450376141908490027165),(1296,133054732394574),(1298,864793943195303969),(1299,136905372827824),(1300,102814740168732),(1302,508942495779250208),(1303,576508586428203033),(1304,1058448728715903115),(1305,837769594638655542),(1308,1053945679448522907),(1309,113812004118673),(1310,1071971074416623758),(1311,1094492920843780243),(1312,549489187821428762),(1313,12214722614),(1314,1121530463943221474),(1315,38689795687284129957158929),(1316,119311374639250),(1317,16980345011),(1318,1925327),(1319,139104597278877),(1320,113261912383542),(1321,837749804301860987),(1322,576509136116908049),(1323,842273196279382070),(1324,133603280773274),(1325,105565599522880),(1326,1094478076094660755),(1327,106115221422237),(1329,136905506963643),(1330,67103131485916270311710809),(1331,819733754846781494),(1332,131953878589552),(1333,38690090632493787752112145),(1335,7896134290840417386528),(1336,508963937799643153),(1337,139104932954299),(1338,36876296263881447094837295),(1339,453136230334535913870138818642),(1341,873799495061913738),(1343,6161743979463571816470),(1344,105563317551137),(1345,56825306493165181198278796),(1346,842273747041992851),(1347,124259244040358),(1348,968390481809039554),(1349,1017931727178743942),(1350,8929224049003488002194),(1351,927843786075037774),(1352,1139544860371943580),(1353,626456299680560257235109888134),(1355,4169256924873861890073),(1356,136351925100664),(1357,999899733127544985),(1358,64986847178254026610950208),(1359,128655411323051),(1360,130857051480199),(1361,100615448510550),(1362,8191178612130775646294),(1363,1139541011677962287),(1364,1135040161366630486),(1365,133605830647955),(1366,13960339591),(1367,999887088743727243),(1369,83572547919905),(1370,102266795933759),(1371,117659958960218),(1372,5756041752418271633441),(1373,507950),(1375,9298275971834007191584),(1376,414374600655503377),(1377,100061799694365),(1378,4501523518525920698394),(1379,103366643761291),(1380,4612194984015260295197),(1381,133605830893746),(1382,999901931882307726),(1383,864749957629435968),(1384,999899733731573907),(1386,576511335140163601),(1387,864793943195304000),(1388,864782948078452799),(1389,30409133081970023036149760904057323546),(1390,12416393279),(1391,1094505567106941094),(1392,12550873258),(1393,1121515618388508818),(1394,4243161012352271491098),(1395,121510397894802),(1396,122060287959235),(1397,128655478448306),(1398,1094477526070378631),(1399,8191322743262038540422),(1400,8855121781696299016225),(1401,131955220668463),(1402,999917325514940563),(1403,85772107890721),(1404,950362337122140307),(1405,968374534997680271),(1406,50583440990233),(1407,113810192146567),(1408,12550873235),(1409,460568706494901087668221108250),(1410,1139544862318485692),(1411,35737819283481),(1412,5030488235405966308936566201245728),(1413,16912711773),(1415,1080966725309087856),(1416,16913465473),(1417,1044952773643403353),(1418,9150404799260976144438),(1420,136349643120727),(1421,117657945710681),(1422,136353804386393),(1424,15973228699),(1425,9298212923638247186507),(1426,963883580156223566),(1427,76473450493254742402777292),(1428,8191029988944757440598),(1429,1117021362663121002),(1430,1089954680358510679),(1431,963875885588070463),(1432,1080977172481056822),(1433,508963937866612783),(1435,16711688349),(1436,1139545409590984898),(1437,1080992567254704207),(1438,32341680539510592244146190),(1439,84122774093878),(1440,119311374590104),(1441,4612235521359776063517),(1442,576529477887721504),(1443,4058765635258407272490),(1444,999917878961627271),(1445,134703127953584),(1446,4888650045273050160951217225138208),(1447,576511335945928736),(1451,102265051635847),(1452,1053921484755968033),(1453,1974479),(1454,12953452701),(1455,139101174423728),(1457,927827294809628700),(1458,70374918848544),(1461,1053947876122378273),(1462,999899733328896147),(1463,70374918914080),(1464,576522880616620064),(1465,864776894657339417),(1467,999900284628238483),(1468,1099011914909589718),(1469,999899733328871577),(1470,1974487),(1471,1099011915781652647),(1472,12953518237),(1475,1094498966815842487),(1476,16175161559),(1477,4612194984015327404061),(1479,102816619511962),(1480,129758144315562),(1482,102816686727318),(1483,842274297670328455),(1484,1053955575388168256),(1485,1139547609755197624),(1486,842270998262898835),(1487,128656685785178),(1489,139100771729562),(1490,819743103312715800),(1492,139104932995265),(1495,1139547611231748280),(1498,102266795712559),(1499,132506722255030),(1500,136905372745910),(1501,1139544861982597307),(1502,517963990765346838),(1504,128655343706227),(1507,5756041755717075517473),(1509,70374918914128),(1510,66526628151321),(1513,576527830432464958),(1514,106115489988753),(1516,16443244673),(1517,623985859804967667872587481233),(1518,133055269232695),(1520,1080969473349263407),(1521,128656685785135),(1523,1990851),(1525,131406874632330),(1527,5111766447781489331753722070089784),(1528,117655193960495),(1529,549710060877723473718491005014),(1530,8191228170421394473117),(1532,999887088743817363),(1533,7600923328665922953231),(1534,999913480378261639),(1535,8781668110263102259343),(1538,999905782857687197),(1541,864771402066083903),(1542,576527830432464955),(1544,138548129538064),(1546,1094498968627724434),(1547,139100771770522),(1550,136905506881729),(1553,14965981262),(1555,122608432103487),(1557,292768064666468384),(1558,7896134267199508103200),(1561,8966140054593583571030),(1563,1139547611231649980),(1566,139102986404025),(1568,4612194960923368480800),(1571,927827291051507777),(1572,601709890642780653209114591366),(1573,9297978718315480530976),(1574,1071980969215836294),(1582,14966014030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577738 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d0a15cc48d0571 0x10ec12846ad87aa 0x39c09b81188dab 0x1e9e1fa895c8dcb) (w 0x19a45be86d5085d 0x1bba36ac2fd0166 0x1bda400c6d5078a 0x2e5433f89890f5a)) (q (w 0x2cc3348b2d0402 0xe2417e864f079a 0x1f5e1f887d68f5b 0x20041c487ad0d9e) (w 0x1c823d6c5e305fa 0x1d42400c5650ace 0x200437a87ad05fa 0x1b5437785e3062e))) (q (q (w 0x25a3a8c3cd0c9e 0x7945ca409782c2 0x28b4059866905fa 0x1b54377864f079a) (w 0x19a441181dc82c3 0x193c07f82fd0166 0x1bdc11086d50dde 0xf340b0867f044e)) (q (w 0x8a42ab8b6f0792 0x1b5437783cd0aae 0x1f5c36041618c9e 0x13f4390842f0616) (w 0x193c1e685650ace 0xe2436a86ef05fa 0xe5c0a8472182c2 0x1fcc09d86050736)))) (q (q (q (w 0xbf41f9815f0702 0x1c8437a83890ea2 0x1bbc0b0864f105e 0x24b45bd41518daa) (w 0x4100813b12da 0x1abc0a886cf165a 0x1d4417e80b30cd2 0x54639086f502c2)) (q (w 0x16720b0c38904c5 0x16b454d80e313ee 0x181431085e30002 0x544098812b0266) (w 0x2cc33483cd05fa 0x464071859c8167 0x16720a8c5ad13ee 0x2f4a17ec05500a2))) (q (q (w 0x5442f143978906 0x181409586210266 0x2f4a0a8c1210262 0x21942ce439b8166) (w 0x178c0a8809f0146 0x4ac09986050c42 0x2cdc37a41518262 0x2cc2d6c501079b)) (q (w 0x1b5460283228dab 0x181424480a500fa 0x16c097864f0d82 0x1abc4328aaf0bc6) (w 0x1b560a886930242 0x1c86051809f0b39 0x1d4622e82431879 0x1bde1e487ef0dee))))) (q (q (q (q (w 0x1b045fe83051799 0x1bbc1e680b307d2 0x4c19186050732 0x8fc08d80e70cfe) (w 0x48417e859d0dee 0x4bc2f181510d26 0xf3636a87210c0a 0x8fc080806317a9)) (q (w 0xf3403f80850236 0x1c84302812f0bc6 0x54434981210daa 0x63c06383fc80c7) (w 0x31e2c0839680ff 0x4c03f86ef0c9e 0x3bc01a85150cfe 0x1c84028811b0db6))) (q (q (w 0x49409486050bc6 0x48405980630c42 0x462031c1510d26 0x16b21cbc0630242) (w 0x4c32786c10912 0x167433f832300ba 0xdc05980e301ce 0xfa437743cd823a)) (q (w 0xc8c009820307fa 0xbf436080ed0cfe 0x188409485e300b2 0x2cc1cb811d079a) (w 0x18c0a886930242 0x38c17e811c82a3 0x4942f186210232 0x18c0a88605025e)))) (q (q (q (w 0x12245e940638242 0x28c217ec6c102a3 0xb845c8439781de 0x10c0728102879b) (w 0x16765b886c08a2b 0x16b62b185551029 0x285a2a5c24d0a95 0x1b0430280590276)) (q (w 0x12645b8866903e6 0x15fc03180b3114a 0xad43024499849a 0x164031811d0276) (w 0x46c07783228cff 0xad4302813b0e42 0x193c02c80630cfe 0x15fc03184990b3a))) (q (q (w 0xe0215ac64f0dea 0x2294334851d0fe6 0x1b3c302813b014e 0xad41c4838f073a) (w 0xad632786f500c6 0x126609880010c09 0x25d22cec13d0231 0x11b40e5815b0476)) (q (w 0x1abc0bf81870dde 0x19fe1918803071a 0x1bd236ac4830a95 0x27d236dc57d0e7a) (w 0x21f237bc0d901ce 0xfac05c868b014a 0x1d8c45f86930d1a 0x2bc05a868b15ae)))))) (q (q (q (q (q (w 0x18f2390c09b0172 0xe445b7473d80f6 0x2b743f7c5f30f5b 0x1fce1e8855b03ba) (w 0x1c843f981ab03e9 0x1a34073861101b2 0x4a428e85d283eb 0x1c9408547f38242)) (q (w 0x27141098a7b102b 0x3b434381f50d16 0x39c30887f301de 0x7d62ad873d15ae) (w 0x2e723f9c3c50d21 0x2b3c17848238352 0x213e057870a905f 0x21d242bc33311fd))) (q (q (w 0x1cf242cc165080a 0x1cf638585710ab6 0x17cc04d8bbd0d19 0x2b5c4348693014a) (w 0x4c337870b016a 0x21e61c8833690ef 0xb9239ec4950e79 0xccc60b8697079e)) (q (w 0x2b5c390868f0d1a 0x4c337870b016a 0x223a43dc73d0d12 0x15a42b18c15080a) (w 0x1cf434481650d1e 0x21dc43d86930356 0xd9c427870b0e42 0x1c8634680130cde)))) (q (q (q (w 0x1a5a324c89d0c91 0x5241c88a931112 0x6a40ee8add0be6 0x1e4c02e805b00b2) (w 0x1a1c08c811f0242 0x1a3439080130cde 0x1c2c2ad863d00f6 0xa943e4414985d6)) (q (w 0x52456b81f515b2 0x12e4009866f092a 0x1bdc33741498e16 0x17ca0fac68d0026) (w 0x1b9454d85d30e46 0x48434480130cde 0x1c2c31e807b0232 0x1fba152c7210ab6))) (q (q (w 0x1ec39081190242 0xf442ad870b0c7a 0xffa37bc68d0c22 0x18441e886f70276) (w 0x7d408c8121054a 0x1ec34687210292 0x526385855b0c7a 0x1c2c4338ad90c91)) (q (w 0x1a4c39080130cde 0x1fcc2e941498292 0xfcc40a81e083eb 0x982152c0b701da) (w 0x1d8a37bc3f3138a 0x1c2a390c0b70162 0x1c8e0a4868b0172 0xbac34683cf07fd))))) (q (q (q (q (w 0x42c08f8a9d15f6 0x1c2c4cb81ab03c2 0x84c1f9855b0d2e 0x52434586f70242) (w 0xffe39180130cde 0x6ac0f0810b182d 0x1bdc10983f3132e 0x4c33781490d16)) (q (w 0x42e38583ff0e46 0x1a2c08583e30e15 0x14bc5e9410b8292 0xf0e1e18c488293) (w 0xffe2bc82490f6d 0x1c8e4398a090f6d 0x1cf63db892b0af1 0x6e441387010a3d))) (q (q (w 0x1a1c43987b70382 0x1c8e2c2873d0e46 0x23fc19683331195 0x1a2c34686890592) (w 0x153c1e483f307ea 0x1a3c2aa81b90362 0x21cc391857908da 0x2f641ff8bd90b0a)) (q (w 0x1c8e0dc854e87ff 0x4239ec4e71115 0xb6c16847b7937e 0xb6e199875a85a3) (w 0xfaa1ffc3ff12a9 0xffc2bc475b813a 0x10ec246833c87ff 0x17cc04e8656867b)))) (q (q (q (w 0x1f264a687fe8af3 0x305a3f7cae90d3d 0xffc5e947f381de 0x11b438789748fff) (w 0x20563858aba8e1f 0x2e4239dc73b04bd 0x1194322817902ca 0xc3c24083ff093e)) (q (w 0x209e16486cb058e 0x9bc0fe81250bf5 0x7240f8818f0c32 0x21720f8c1210022) (w 0x213e09081fd831e 0x27dc43289f10ea9 0x4ac34548738002 0x17ea43dc84f10ef))) (q (q (w 0x7c443ec13110e6 0x18620f8c84f0d16 0x7220f8c1f110f6 0x15d433b801305ae) (w 0x1b3409081db0da6 0x14ac30c41db83e2 0x9ac10185fb024a 0x76e0ed81210466)) (q (w 0x21f430c41f190ee 0x76c008868b03e2 0x4844368bf283b7 0x176c09486190002) (w 0x8720f8c1db0b72 0xe454d81c9046a 0x2fe40f88755006e 0x1a2c09486190002))))))) (q (q (q (q (q (q (w 0x76c2dc85db0266 0x3dc44c41f18242 0x39c00a81c90ee6 0x7c4051859d023a) (w 0x16e434586190002 0x176c09081330252 0x54435c40f783b6 0x7c61e48b6e83b7)) (q (w 0x72210ec0930205 0x30b4366452b90e6 0x16e607b8b648aeb 0x1992282c50504b1) (w 0x284233bc6cb09f2 0x106428d47558372 0x1dce29585fa8833 0x213e00089370bf5))) (q (q (w 0x72432f8a5917b9 0x155c07b882a90db 0x125461648738ace 0x3dc4aa85710d9a) (w 0x186455b83d1109e 0x724439886d01ce 0x197c2b3855701ee 0x119c53986d2909f)) (q (w 0x1ecc24e886d88ca 0x8140e648738866 0x197c5ee8731039b 0x155c439884f0d16) (w 0x213e0e487310aca 0x1b2c2058a630391 0x1cc432f8bdd109e 0x21ce00083b0909f)))) (q (q (q (w 0x6943d9875515d5 0x1a2c1198a0c90ef 0x298c2c78877030e 0x2f74427817f1576) (w 0x197c0e485670e62 0x1b4c293844a8b1f 0x125c10c88f702ca 0x30cc20281a509be)) (q (w 0x298c20586cb10da 0x149c5e9444b8392 0xffc59786d3109f 0x1b2c22582330476) (w 0x7245318c330816 0x120c55d444b8b1e 0x21de2c78bd290db 0x163c5e985330d8d))) (q (q (w 0x1b442bd84090d96 0x21ee365847f0896 0x1ae40008b1d16e1 0x1b442bd80f707ea) (w 0xd06046834090fb 0x37e0d283c101bd 0x21ec486844b10f9 0x163c0a486c68783)) (q (w 0x21ee07b88bc8897 0x1a2a43ec0db17a5 0x152e24182370a96 0x15c45fa849514dd) (w 0x2c1c2a585fb0002 0x19140c380f70d3e 0x221e29786c68a97 0x1b3c2c7865f0a96))))) (q (q (q (q (w 0x1a2a2a5c1c90782 0x152e0e4854b0f22 0x1e4609f819513c1 0x152e2a581c9092e) (w 0x21f2444c0f7152d 0x22242fd8001121a 0x1a2c32285810906 0x10242c7865f0a96)) (q (w 0x2aa45e9454b8782 0x163c1e085810a96 0x152e32284830812 0x1dce30c81e90ee5) (w 0x112a444c0f71459 0x1b42225c6cf0812 0x2224322488b89ae 0x1b1a444c54b03ca))) (q (q (w 0xf04367888f87ca 0x120c20486d10af6 0x222434582050c8a 0x102443b43c18a96) (w 0x8ec44d854c8a97 0x22260f8883090ef 0x13f42c787750a19 0x1a2c3ba87da9123)) (q (w 0x56a44cc4fd01ee 0x1ff44ba839f0322 0x3dc34f84e70eea 0xd7c34583ff0812) (w 0x1b34236854d0aa2 0x22760e4823b0782 0x10341e086cd091a 0x2e8c086890c913f)))) (q (q (q (w 0x2eec166826b036e 0x724236889f046e 0x227e1e086cd081a 0x1b4400088070bf5) (w 0x1b4450a85730ae2 0x12342c7865f1256 0x227c36983c10d9a 0x65c25e86d0900f)) (q (w 0x2b8410c889b0492 0xf04366858f08aa 0x2aa420684050d9e 0x229a25ec1c9113e) (w 0xed42fd8b1d03da 0x2d9427e83d50c32 0x1b4c07b8a150ae6 0x13a44394573860a))) (q (q (w 0xaec1028a0712d6 0x15cc368843b121a 0x163c32f84bd100e 0x227c20683c10d9a) (w 0x223215dc1c90466 0x135c2ed44bd83d6 0x3dc4538b1b0a56 0x197c0f586450b1e)) (q (w 0x227c50a82bb0d16 0x2aa436986ad0c32 0x227c50a82bb0d16 0x76422a8ae089af) (w 0x123434f843b144e 0x72420683c10d9a 0x222c15d8191113e 0x191432f80f70bb6)))))) (q (q (q (q (q (w 0x1b42274c2bb0d16 0x8c43b944d789ae 0x197c07b825d04be 0xffc44f86d30812) (w 0x97627482bb0d16 0xc140de81611161 0x9740bf84b503b2 0xaec1ff84d70876)) (q (w 0x3dc34f848d113e 0x76a0b0c3c10d9a 0x76632284090b1e 0x1b1a0edc3050b71) (w 0x1b4c18280f7168a 0x1b2c0ec831d0e1e 0x1b34322854b090e 0xf3c0ed41d98782))) (q (q (w 0x21ec30c823d0da6 0x76418281c90d8e 0x22420ecc6cf110e 0x122422541db942a) (w 0x2b8212ec6450d72 0x23b212fc9e1153e 0x3dc3fe42bb82c2 0x1b2c243888e863b)) (q (w 0x1b4432286cf08da 0x1a2c3ba831d03b6 0x1b4421981d90812 0xf0436682bb0876) (w 0x10cc2c78bee8897 0x9a40f2843b0da2 0xf0436682bb0466 0x11b412f44d78392)))) (q (q (q (w 0x1b340e484b309ae 0x2eea12fc1d90782 0x212436344b389d6 0x1b2c22d821b058e) (w 0x19140db8bd3090e 0x135e25986d30466 0xe242fd883b06c9 0xd14286850b03da)) (q (w 0x86c13581a3036a 0x7242c7865f0fd6 0xb1c3638849142a 0x1b4c119843308b6) (w 0x2aa421d86d109ae 0x112c12f84ab0966 0x1b3420481610576 0x68e0e4858f0782))) (q (q (w 0x1b2c0dac48717a5 0x12ac2598aa90346 0x163c0e4844b04be 0x1b3415d86450812) (w 0x36c0da41a38782 0x97c25587bb0d96 0x58432284090b1e 0x1b3415d843d04ba)) (q (w 0x76a06dc1a30782 0x1a2c3ba831d08e6 0x1b440d1829101b6 0x1b3434f843d0876) (w 0x10cc0ec84090782 0x16451e40db8576 0x11f4245887c82c3 0xf04366858f01b6))))) (q (q (q (q (w 0x11b44a240db8812 0x68e1668ae10fd6 0x1b4c5d4857d0da1 0xffc1e086cd0aee) (w 0x238c57340db81b6 0x6942718831099a 0x72406d81d9846e 0x227451c8ba283b7)) (q (w 0x72406d81a50476 0xf04366848d03b6 0x9761aa834083b7 0x1a2c36980f70fb5) (w 0x16ea12fc2390c32 0x7943ba851f0712 0x3dc11c861904be 0x7240ed86d30aee))) (q (q (w 0x197c15181c90466 0x8e444c861884bf 0x7243d986d10466 0x8e60ed86d30782) (w 0x2cbc11a8a130c31 0x88412f84d30472 0x8e60ed86d30392 0x694575840b01bd)) (q (w 0x37e11c81c901b6 0x10243228487109d 0x163c0ed86d30aee 0x102c5db41c98d96) (w 0x37c06d83c10d9a 0x1f0c33940db8392 0x98432a40df9006 0x91c34941c98026)))) (q (q (q (w 0x8e61ff826283b7 0x462123c3d11239 0x3ac2d1425f93f2 0xfac36c40e981d2) (w 0xa8e229816c81d7 0x2dba15dca2f0be1 0x6f4135431d871e 0xcae0a0832a8683)) (q (w 0x117215ec28b0579 0x2eea1a2c0e70fd6 0xc5c1b94355836e 0x157c2b185e30266) (w 0x14b426989cc86cb 0xfcc000854f163a 0x1bbc37a8365056a 0x157411d899d137e))) (q (q (w 0x19fc401838d0646 0x288215ac5631576 0x1d721b2c30b149a 0x4fc2f14373847a) (w 0x155424f83c1862e 0x1bbc4bf84650abe 0x8dc41883410f9e 0xe3440182b503b6)) (q (w 0x5fc5a5444b8646 0x76c11b88310896 0xad61c68323056a 0x178c191823717a9) (w 0xc140e586ef062e 0x193a225c803071a 0x5fc22581db0cfe 0xad41e4855516ca)))))))) (q (q (q (q (q (q (q (w 0xf242aa8b648897 0x1554415449f856a 0xd9437744b38ac6 0xe3440183050396) (w 0xad41e4855516ca 0x72c0ad870e86cb 0xf04377415b8916 0x21dc135846d093e)) (q (w 0xe3411b880315c2 0x14b20e5c32303b6 0x1bd40a383c18fca 0x2eec53984d30682) (w 0x19a41c682370aba 0x158c1918abb0b12 0xbfa0a3c1db0aaa 0xc2c51083f500b2))) (q (q (w 0x115c229849f060a 0xd9424b8195028e 0xf020a3c8030396 0x1bd413584d3027a) (w 0x11b45d481a31776 0x162433481470dde 0x15540ed82371576 0xe34191855d0ac6)) (q (w 0x24e433441479006 0x1ff407681eb001e 0x139c1cf821b0dea 0x6441af81bd036e) (w 0x1abc2b185550a9a 0x51c12a8365056a 0x5a41c6846d0916 0x112c25983231006)))) (q (q (q (w 0x11b41918877028e 0xd940c9838d1006 0x18820a3c14704aa 0x76c2968125068a) (w 0xe3419184990002 0xc8a031c14700c6 0x6520a3c38d0476 0x9aa0e5c35508da)) (q (w 0x2b8419142b58362 0xd0651686d885ff 0x2b1a1aac23d12c1 0x4486436582d2) (w 0x23645ca43c19006 0x200c351814706ca 0xd96031852f0646 0x9ac225c13f0329))) (q (q (w 0x2434401445393c2 0x158c2aa871888af 0xf7407986dc892f 0x6dc1af850f06aa) (w 0x11b42a88b0509a6 0x2a040f484970db2 0xc8c2ae855504aa 0x158c55d8803071a)) (q (w 0x14b41c88661028e 0x14bc1f986c70782 0x72c10d40f380c6 0x2784135813f021a) (w 0x200c1c680f303b6 0x115c1b281470646 0x18c2978a8081e7 0x11b416641478782))))) (q (q (q (q (w 0xe340ed81470682 0x158c55d80630a5e 0x51e07981e51006 0x200c5108c5d11a1) (w 0x3ca0e5c0630a5e 0x10cc47641db85fe 0x1b64232845511f6 0x15bc0d182cd03ee)) (q (w 0x51c0e581db08ae 0x200c1c6832301e6 0xcda031c0630a5e 0x171436240f38712) (w 0x72e58583b6828f 0x2ca0edc3910b91 0x18c5e942ff89ea 0xd0617f8bd28647))) (q (q (w 0xf3212bc2570d15 0x2c2c5b742d985b2 0xc0e247830286bf 0x258c1b2c24d0215) (w 0xd945e9438d92ee 0x2f844ef43b787fe 0x1b4c5c586188783 0xf363d986cb0d16)) (q (w 0x162222bc3eb0d75 0x61c34b44978b02 0xb6419244998de6 0xc96572860a85b3) (w 0x10224fc38d16dd 0x27cc03b40419622 0x43c0ee44b38ade 0x13a61b582f289af)))) (q (q (q (w 0x19e226bc1b709ad 0x13ae33e8683112e 0x1063b580410989 0x2c2c2c485770f29) (w 0x13141fa81f71702 0xa24463450b8ed6 0x2a44206847b0956 0x6dc0d08a4b0a9a)) (q (w 0x43c09c83f303ba 0x142c462824116be 0x12ae0fb856f07ea 0x231412084d71609) (w 0x7dc12444d783ee 0x77408789da8a17 0x10428581b70382 0x1060fb84ab09ae))) (q (q (w 0x12ae3a28ba90b25 0x67c2388b9b07b9 0x53c473854d0a9e 0x1f341d5824109ce) (w 0xf76020819f83ee 0xec2106c1fb0419 0x9244b5835d0fa2 0x2d6c14a44d7891a)) (q (w 0x190c125810b04a6 0x84c4ff429584a6 0xe441ce84090ca2 0x102603e85ed0712) (w 0x7c657581f11495 0x102413081210ab6 0xa54009863b046e 0x94c0858643149a)))))) (q (q (q (q (q (w 0xc92125c1c70496 0x4c31d80d901ce 0xc963d38642852b 0xd942ad858900f9) (w 0xd942ad85888813 0x261c4c686668a17 0x2b0c1fa813f0b9e 0xd940e481390c1a)) (q (w 0x92c192850b0cba 0xc9609f8a048497 0x1afa285c24b05ad 0x142c2c0850f92ba) (w 0xc9e27383268a17 0x7de0fb803104d5 0x1902295c9870a15 0x12ac2c4452d9622))) (q (q (w 0x142c1258abb0a56 0x142c1ee82d68a17 0x1dac31342d78496 0x103c13f88828a17) (w 0x21e043852b801e 0x208c0448beb1105 0x108c555454b8012 0x6ac2a581e30c92)) (q (w 0x78c21185708a97 0x2bb429d44238356 0x9fc32485710a96 0xc2211c4231106) (w 0x6ac2b881c116fe 0x84405a80868a77 0xaaa211c4230a76 0x21a29dcaeb0476)))) (q (q (q (w 0xe3c45340878422 0x5e12080168a97 0x16b22b9c187097d 0x14ec3de458f8792) (w 0xd3c29983948a77 0xe561758b3a869f 0xffa2c9c6db07fd 0xfcc40443dd87ba)) (q (w 0x10ae248842a8b5b 0xffa259c4b316f1 0xfcc48d44ab8956 0x16ee07189d68b73) (w 0x8a2234c3f308d1 0xfd446942298b06 0x145609b85148b07 0x1ea2f1c13517f1))) (q (q (w 0x23141ff407b87ba 0x188657488f887bb 0x22d2313c72d0495 0x12543bb463b8026) (w 0x197e001878e8c87 0x79a339cac10495 0x4c59e41e787e6 0x52627a81488cff)) (q (w 0x2c22280c4f10a01 0x9344ec46ad849a 0x5ce1ff8172849b 0x2f4a357c01315b5) (w 0x122c593457f8afe 0xa9615285b88d9f 0x1a3a0b9c10b02e5 0x14d433840c5818a))))) (q (q (q (q (w 0x14cc35345358d4a 0x1c5431045b98d46 0x2a1c55082a10006 0x162426242a19516) (w 0x15f4320876b0db7 0x169c09f85e48deb 0x169e164857d0ab2 0xbac2d3813f0d91)) (q (w 0x241437586dd0afa 0xb5c328864107ba 0x19421eec0410a5a 0x1bd41ee86f1092e) (w 0x5fc399865287bb 0x14ec0d587bc892f 0x12a612084a88a5b 0x14822d3c04d0bc1))) (q (q (w 0x67c36d441d883a 0x5143a1419f8a16 0x4fc2f3464184c6 0x24140cf46db809a) (w 0x1bd431d86ec8deb 0x1045d486830db6 0x9bc16b850b033e 0x1622137c3dd03fe)) (q (w 0x54c137863b8aee 0x156c36d817a84df 0x26844ed85890c76 0x2ea40a9826f02fe) (w 0xb5c244819f07ba 0x67c020890484df 0x9a436d84968083 0x7fc16b803103ee)))) (q (q (q (w 0x2ea431d86ed0d06 0x142c02083dd033e 0x10628584c504de 0x6c4266419f8472) (w 0x7fe51785f283ef 0x2f4a11cc1f311ad 0x25242f3426f89e6 0xb4a16bc5d10ba6)) (q (w 0x2c8c36f43dd8076 0x51e36286f3028e 0x199c34881eb0de1 0x142e31982e8892f) (w 0x2822c4c4790cf1 0x11942b040a18282 0x197454b85f88283 0x18ee1ce85f28c67))) (q (q (w 0x1efc30782310d05 0x1b6e2718a4e8463 0x14ea37ac9810c11 0x1ef40d2c063034a) (w 0x4845fa834e8e1f 0xd3c11e85b90f7a 0x14721a7c2ab0f7a 0xc2c3c64719826e)) (q (w 0x1ffa24ec4a1093a 0x4bc131472d8216 0x1d16519866c8e67 0x46008804101b5) (w 0x2f2a3aec3890949 0x1ef2198cb6f0662 0xc2c344476b921a 0xc2c33e47738d22))))))) (q (q (q (q (q (q (w 0x12cc20587bc8eeb 0x2a4031876b09b6 0x28c00a811c8967 0x137c522476b8242) (w 0x292c438853a8eef 0x12ce03180a90966 0x1e36046808b0e95 0x1e3e52d81310a45)) (q (w 0x292c3a983530999 0x20a4131435389c6 0x1e562598a988ea7 0x2082302c1a10c09) (w 0x11fc33d47b38332 0x6ec06747bb8cfa 0x1cc45e940d581aa 0x5ce06281728f7f))) (q (q (w 0x1a223e1c2ff0645 0x2aea3e8c617044a 0x7a434647db97c6 0x20c08147e58bfa) (w 0x40e1878a468107 0x1ff617f858b0021 0x2a6a391c1bd0e45 0xf4444247ff8002)) (q (w 0x201e5b7826316c6 0x1e223f8c2050fe1 0x2aaa404cc370372 0xe8c1c048218816) (w 0xada411c3f30672 0xfcc14e8a0b0c42 0x2dba15bc4910816 0x5dc29f46218262)))) (q (q (q (w 0x4ac2f9417782ce 0x160c2a1482b8bd2 0x1a522a1c10b07fe 0x2dbc348839d0572) (w 0x1a42f9824f116e 0x17c09d86e500d6 0x48408f83ff0d12 0x2be445040698232)) (q (w 0x14bc2a1876300d2 0x12e43d4865709ee 0x1a2035c3f3023e 0x1ea4035803912ba) (w 0x1a61f9811f0972 0xe400787eb132d 0x12e403487a90d0e 0x1a32034c3f3023e))) (q (q (w 0x1ae09083ff100a 0x174c0358c170d2d 0x464542879315f6 0x1ae2cc83f30172) (w 0x1a32297c48907c1 0x1924349806b00d2 0x124456f40698172 0x150e00e801f00d7)) (q (w 0x122c23689650d9d 0xffc1f2868c8b07 0x2962349c6950216 0x14a428046cf8466) (w 0x15405181169077 0x10c0df81069093 0x1cce1868732820f 0x25c2427c49512bd))))) (q (q (q (q (w 0x4840ff48778242 0x1041ff897113ee 0x1043b1830507ea 0x15c34583f50fb2) (w 0xfba0ffc0410ec6 0xbac3c9487b871e 0xf04348487d8082 0x1f644aa8433060a)) (q (w 0x1ec02083ff109e 0xbac1258abb10fa 0x7fe02081ff0ec6 0x2e2a1e0c3f50845) (w 0x108c3f043d587aa 0x1f861c789008fb3 0x78a296c52d00c5 0xfd43ec487d833a))) (q (q (w 0x1bc03681008fb3 0x1be00d87f480db 0x148a3fac3f111a1 0x22163ca81f30002) (w 0x1f64054846d0531 0x21dc5a6488780c6 0x7fc24782eb0496 0x221c17b8003000a)) (q (w 0x2a43ca888508da 0x24141f987d903fe 0x7fe29680050006 0x67a17bc433109d) (w 0x123e182838910ee 0x443ca838f033d 0x123c05d830510ee 0x92c40c8aba8177)))) (q (q (q (w 0x29a42af83ff05d6 0xbdc0208a5b03fe 0x92c0938aba833f 0x15c180802505d6) (w 0x67c43b8317129e 0x7fc534849300de 0x14b405d804114b6 0x2214407801080af)) (q (w 0x296c17b805707e6 0x157402083ff0f2a 0x22432440578fb2 0x6ac4418c15011a) (w 0x17f429486088113 0x49e1e080628177 0x294c0d6840b0a75 0x2a41e3812700ae))) (q (q (w 0x265202bc063024e 0x29a40c383f50fee 0x116c55d846508da 0x157c1ff82eb0496) (w 0x49c054804114b6 0x15c29682cf0926 0x15e29680630816 0xffc2be85770299)) (q (w 0x53657983b6824f 0xfba0cfc489076d 0x61c12a83650e76 0x2dc05885aa83ff) (w 0x3940288116859f 0xc0602c871285ef 0x71c27c89cf01b5 0x39407185aa862f)))))) (q (q (q (q (q (w 0xf1e16482468783 0x1b0c18a81250a09 0x13e45be80da88b7 0xd6c55d448f838e) (w 0x123c37886070ace 0x1b0a1adc4f30d2a 0x4d43898315042e 0x96427c80db014e)) (q (w 0x484279848f0de2 0x2b543614505838e 0xc542b883d1092a 0xd6c09f81390bca) (w 0x13e406d83f30aae 0x71c09084f304b2 0x210422d43158a0a 0xb3c1e08607007e))) (q (q (w 0x46c08e80b7014e 0x36c1f9848f062a 0xc5627981c709f2 0x16c1678a3f0b55) (w 0x12c2e242cf80ba 0xb3c36182c906b7 0x1bac27c80db062a 0x71c12c84f3062e)) (q (w 0x149212cc4f70166 0x13e406d825916fa 0x29c2ce4259838e 0x1fa409785c0859f) (w 0x266a18ac0b1016e 0x2a1c54581590042 0x13740fb851e82b3 0xcfc0d341f78672)))) (q (q (q (w 0xc5e26d8378834f 0xd7a1bcc0b11141 0x105c0e6435f8aae 0xfcc1bb8571115a) (w 0x36c27b80b304b2 0x1d4a1bbc1c709f2 0x22c26743c18aae 0x47401b80f1067e)) (q (w 0xba222dc3f30232 0xba21eec3dd1406 0x47c02380f1007e 0x12a423a403f87ba) (w 0x116c09f8329007e 0x1dc26f8b37034e 0x2434247820b130a 0xddc3cc825913da))) (q (q (w 0x36c27b80b307e6 0x254a01fc1c709f2 0x130c503404787e6 0x11c2b88421070e) (w 0x2cc1f98377007e 0x13e406d825909ee 0x23ec623403f838e 0x10cc5b7871b049e)) (q (w 0x21bc61b84650eaa 0x123c2ab807706be 0x13e406d82590712 0x13dc059803f038e) (w 0x103c19f8378808f 0x69e38a805d00b6 0x2c420788650ea5 0x123c1f98557016e))))) (q (q (q (q (w 0xe840d380470712 0x71c27c80db04b2 0xf021bbc4f70166 0x4dc17b4379891e) (w 0xe241f983790783 0x9641d081a7008e 0x2cc0e384f901b6 0x11a1bbc37709ee)) (q (w 0xe840d380770db6 0x71c27c80db04b2 0x142a1eec4f70166 0xf741bc804508ea) (w 0x11c1c4848f0aae 0x69c1bb82d300ee 0xa044c2840b0742 0x36c27b80b304b2))) (q (q (w 0x30da023c1c709f2 0x31043b142d3862e 0x134218bc7610b46 0x11419f80e30106) (w 0x21944cf8985062e 0x1dc1af813717ce 0x123c27b80b307e6 0x13e406d82590712)) (q (w 0x2aec023803f038e 0x1254150403f8ace 0x1dc169803e8107 0x11c1f983a10106) (w 0x36c27b80b304b2 0x20c3a981c709f2 0x123c1f98557008e 0x36c12c83a10712)))) (q (q (q (w 0x1a3201fc1c709f2 0x4e4557404788f2 0xb4e20c837e8543 0x219c05a8031010d) (w 0x5945a3403186ea 0xb242b480ef10d2 0x3b426c43178496 0xc40ab83170b22)) (q (w 0xdd4327840b0c96 0x1c2c1b28281080a 0x6ac1f180888063 0xc5e1b283750c9e) (w 0x21f2018c70b0062 0xbac218864d0046 0x192a1afc3750496 0xdde24882e585ca))) (q (q (w 0xf4c322833305c9 0x2c042c842e58c16 0x7541728379872e 0xddc1ba835f02ae) (w 0x182c1e986450666 0xd7e12583650062 0xe5a1bfc98f13b9 0x55c1bf83dd833a)) (q (w 0x10c4477864c86ff 0xb921f1c24b05d6 0xddc1af83e306fe 0xdd412586450666) (w 0xd94018860b07a6 0x189c1bf864a85cb 0x20e40258afb0b9a 0x2e44cb81e102ae))))))))) (q (q (q (q (q (q (q (q (w 0xd941ba82e50426 0x7842128a8c85cb 0x84c05c83f3132e 0xdde4f481dc86bf) (w 0xd940ab81d506f1 0x14a41bb8a7706ea 0xccc20684050ace 0xb941ba835f0c8a)) (q (w 0x75601883650972 0xdd40ea83dd131d 0x12e4172840d06ca 0x2302018c70b0062) (w 0x9840908137100a 0xc4125855b0566 0xfcc1c6862083ab 0x17b4085855b121a))) (q (q (w 0x216418b42e586ca 0x39c12584b910d2 0xc5e1b2864b06ea 0xb241b288570c89) (w 0x19cc2e6435f8496 0xd7c37b8121026e 0xb9432583170c9e 0xdd407387ff06ca)) (q (w 0xc5e2ad849e85cb 0x754018852905c9 0x247c0e44031879e 0x2ed426241d584c2) (w 0x2c2c56a883c85cb 0x7540908139027e 0x10412585390ab6 0x203407840318062)))) (q (q (q (w 0x2bd21afc40b1042 0x4e45ab437787e6 0xfcc05b811d023e 0xdfe09c837686f3) (w 0x14a429c85770c81 0x10433443d38062 0xf76327825306ca 0x4fc08d439b8736)) (q (w 0x1bbc4c386c087c7 0x40220cc4830912 0x10641cd41018376 0xbf4327806307ea) (w 0x193c1ee80b300c6 0x1741bc40b38b26 0xde60988a6a85fb 0x1a20a2c4810289))) (q (q (w 0x18f2034c04115ae 0x124423b439b8082 0x106606e861087bb 0x108630480310bf9) (w 0x1c3a218c8530c01 0x2e4201445b91a2 0x127e2448aba88ef 0x15a43d083f50bf2)) (q (w 0xe244288b188987 0x137603580b2899f 0x18a282c5010c0d 0x16145e9842700d6) (w 0x17bc27c80230042 0x130c1f985fb016a 0x78a035c25512ee 0x13d427c85ef0c0a))))) (q (q (q (q (w 0xfcc2fd858517a6 0x39c3c789770986 0x154090806b022a 0x2d612a882b1566) (w 0x55c285c4010bdd 0x454073878f016a 0x130c2c2805500d6 0x17ec0908ab31056)) (q (w 0x1ae12a897707e6 0x9544bb84c30a8d 0x18c11e83c2816b 0x17dc3c780bb084e) (w 0xf3c26443c39056 0x181c15482fe884f 0x2d427c85ef09e2 0x17ec12a806b0786))) (q (q (w 0xf2436d42a987e6 0x274c213860907da 0xf0c05a82ff1056 0xb241f985fb00d6) (w 0xfd42fc82a90c02 0x17bc18c82551502 0x17ec41580b509f2 0x95403583c307e6)) (q (w 0x17ec18c850a816b 0x16141f9825512ee 0x1ac1e1882b0986 0x16141a042a984aa) (w 0x1ddc28244278bf6 0x17ec39c86010816 0x5544bb85ed0bf2 0x17ac14b80290b66)))) (q (q (q (w 0x12e42fc85fb0bea 0xcbc02782f48053 0xeec5e58309060e 0x16142ff85eb077e) (w 0xfcc2fd82551502 0x2f2027c3f50bf2 0x14460a811503ae 0xf74205890f0012)) (q (w 0x17e416382c90c02 0xf3c36d8608822b 0xa402788ff0792 0x25dc213811501c2) (w 0x95454080d90bda 0x4842b783f307ea 0x1bf41b488fe8053 0x45401483f907ee))) (q (q (w 0x36415489d3084e 0x2acc41584c3016a 0x17ec540856f0242 0x25dc1fa85f907e6) (w 0xa612a806b0786 0x21944cf837710b5 0x1ae12a83b6809f 0x161a05ac1070a29)) (q (w 0x2ea070c51d16da 0x4842fb878f1402 0x41e01482551056 0x17bc02784010bf5) (w 0x161409080e1174a 0x20ac01481070986 0x180a014cab304aa 0x15f42c086071752)))))) (q (q (q (q (q (w 0x17b4599860281c3 0x1c4182817f031e 0x41e21982c500e6 0xc14218890505b1) (w 0xbec149829d0032 0x2e944208a7f0bf2 0x17bc059819909ee 0x38430440198082)) (q (w 0x5561f68600822b 0x26c01e84290031 0x41c07785f1023a 0x267c028811b006a) (w 0x41e2bb81148033 0x21043fc81550bf1 0x10a42fe83d10032 0x14408d803d01b2))) (q (q (w 0x180200cc99f10b6 0x17e41a682c9121a 0x148c08e80dd00b2 0x643c080b10be2) (w 0x17cc09085e907a2 0x199a00cc5fd0052 0x2b5432e41158b02 0x20404c41558b9e)) (q (w 0x8140e2408186c2 0x8dc1a2821b0102 0x2040d884528103 0x2062738ba9046e) (w 0x26fa04cc5810db1 0x27433340818102 0x1e9c32e41b18c06 0xfd419241c58082)))) (q (q (q (w 0x9ac0d1885e852f 0x2c543dc8a54853b 0x714020808101b6 0x1042e7829d0242) (w 0x524330429d846e 0x76433380b30af6 0x36c11b82610732 0x71424480810cd6)) (q (w 0xaa614e80410c72 0x199c0c781a304d1 0xa741548121066e 0x10406d8b15038a) (w 0x22220e2c081046e 0x1b740f688a709a6 0xfac36e429d87d6 0x36c4fd829d0afa))) (q (q (w 0x4840e280410e62 0x7640598081163a 0x18c56285fc853b 0xf240db821b01b2) (w 0x2cc0f887cf160a 0xa7404e80e103b2 0x20411b80db163a 0x38609081c50082)) (q (w 0x7161e288dd16dd 0x712075c1b101d5 0x1f3405980eb027e 0x4840708081163a) (w 0x7641a2804101b6 0xd1423d8442838b 0x5b422a88310346 0x6f43f5803d0546))))) (q (q (q (q (w 0x9ac02082cd15c2 0x131c0e28081046e 0x160425f403d846e 0x206262862f1752) (w 0x1eaa093c581024d 0x2061ff80810aee 0xffa0d1c44705e1 0x2b8413541c58fe2)) (q (w 0xffc0e28b11046e 0x1f3411b814e838b 0x71404041d98756 0x7641ff41c582ca) (w 0x4344aa41d98102 0x714040816509fe 0x41c1ff408183b2 0x1042bb866c820f))) (q (q (w 0x24ec364410d87fe 0x156c2ac848d02f2 0x15f404083ff1752 0x1a0a0bcc18f02fe) (w 0x73420641c58aee 0x766020843b1772 0x2ca0f8c3ff1622 0x1344059429d9596)) (q (w 0xaa65ad84aa8547 0xb6a162c4c707fd 0x36c3dc8107163a 0xb1216cc3ff0082) (w 0xffa162c3ff0482 0x155422642db8482 0xb243a742f18ab2 0x49c154808105e2)))) (q (q (q (w 0x2060f883ff1752 0x49e1ff817903e1 0xffc16d8b4b0a99 0x7c40408465024e) (w 0x49e2c0867c8103 0x1f320bcc5810c3d 0xc9c1d541f18102 0x20604083ff03e2)) (q (w 0x7c63a389b90521 0xbea154c74b0165 0x54c19e896b1096 0x714590821a85e3) (w 0x156c2ab81d30332 0x2ea408680810916 0x70413584df0166 0x1ada0e2c3ff040a))) (q (q (w 0x26140f841d38aee 0x7c61ff8ba903a6 0x148417ac20507fd 0xbc40e243078876) (w 0x41c04e81b709be 0x145c1ae8513136a 0x1040f880db060e 0xffc5d481d3021a)) (q (w 0xa2c4398904820f 0xc1c0408107051e 0x41c5c48080820f 0x41c17a8248820f) (w 0xfcc4868080820f 0x41c22583fe821b 0x9ac06e822a836f 0x155422e81b702f2))))))) (q (q (q (q (q (q (w 0xbd443880b30332 0x43401e81270102 0x10408381150756 0x1f7c08a419987fe) (w 0x5e406e82210082 0xbd40cc82690486 0xeac086803d024e 0x266083809907fe)) (q (w 0x264086c8710165 0x26608383ab0102 0xb1448283f305b1 0x11b42a480b30e9e) (w 0x2c4404087cd05b6 0x2ea40a740818132 0x156c0408aba8133 0x41e26580b28103))) (q (q (w 0x2f4a08ac0810f7d 0x2042a241278102 0x66603d839a82f3 0x18220a8c08102a1) (w 0x1af20dbc6010a4e 0x12ca0e2c6c50a4e 0xa42bc41a5834a 0xa42f941d3813a)) (q (w 0x8ae097885a83e3 0x2ad4134c0310d05 0x20420042c58026 0x4404480da85b3) (w 0xbc6205842e85b7 0x1afa17ac08115a9 0x1e9405943078b4e 0x308c04e85f8864b)))) (q (q (q (w 0x102c3bb43278002 0xcbc00b849c865f 0x73412484330d7e 0x1043b6820509be) (w 0xcf6040856502fe 0xcbc21985650939 0xfa1a6c081039a 0x8cc3bd867d0eb2)) (q (w 0x4fc27c826b01b6 0x6541a68667166e 0x137c102817f0082 0xcbc00b434d983a) (w 0xd360e6843b069a 0x27e452b8b03075d 0x267c06c80171656 0x4fc08d890d031e))) (q (q (w 0x1cc412c83f30b9e 0x1340258041069a 0xc14599433d867a 0x147c21982c110c6) (w 0x1dc40e08755006a 0x267c08e826b010a 0x233c1f986670236 0x8142e7818f027e)) (q (w 0x13dc06d865d009a 0xcf405980fd05fe 0x216025817f0082 0x2ca137c08104dd) (w 0x137c05941a18342 0xbfe27180b28583 0x2ca19ec4cd0165 0x1cfc059434d8816))))) (q (q (q (q (w 0xda625c840c86c3 0x98a1a1c4b90685 0x2045b742638102 0xeae26d80b28737) (w 0x14321d7c0810a21 0xce405943bb8102 0xcfe19f80b28673 0x2f2a1dfc08116c9)) (q (w 0x6ac05943c38102 0x6be0d780b28357 0x96a0d6c1ad0165 0x204250425b8102) (w 0xf7625c879e878b 0x2ca1f6c4b90f35 0x20444043f79106 0xffe43780b287f3))) (q (q (w 0x2ca200c8670165 0xd1c059440b9226 0x77e0ef80b2868f 0x2ca206c08112a1) (w 0x204475442792f6 0x10c60408c0c8853 0x2ca1f2c08107c9 0x2042de42998532)) (q (w 0x111e2df80b28887 0x2ca225c9110165 0x2045a7444d8faa 0x11ee52280b288a7) (w 0x2ca245ca5d0165 0x2e1c059449d8f46 0x12ae39280b28943 0x2ca261c7170165)))) (q (q (q (w 0x2ebc05944c78e52 0x132e47e80b28993 0x2ca266c5a90165 0x20429f44118822) (w 0x136e61b80b289a3 0x2ca26fc7890165 0x112405944e38b5e 0x141645780b28893)) (q (w 0x62a285c0810e05 0x12e4217418b8102 0x143625c87c0885f 0x18aa1fdc08107f5) (w 0x138405945118102 0x145604086ae89c3 0x2ca28bc4b90f51 0x12e407e45218cbe))) (q (q (w 0x1de03b80b281fb 0x2ca272c4e50165 0x16b405942118422 0x136626c80b28a73) (w 0x5c2055c4b90155 0x2040a441718102 0xbee25c82fa8293 0x2ca29fc7af0165)) (q (w 0x20415d4545983a 0x104e04084128577 0x2ca2a3c0810d59 0x204517442b8856) (w 0x7360e680b28a93 0xd0218ec0810639 0x2ca1a0c4b90102 0x83405944238846)))))) (q (q (q (q (q (w 0x18e25c8062841b 0x2ca295c52b0165 0x21c059454d8c92 0x155625c89ea810f) (w 0x9322abc4b91005 0x12e43fe424d8102 0x156e3c680b28ab3 0x37a2aec081100d)) (q (w 0x20419840df8972 0x12a625480b28663 0x2ca2afc6db0165 0x296405945678eee) (w 0x15e63bf80b28aef 0x1c32081c0810205 0x12e43e1457b8102 0xd4c059457d8102))) (q (q (w 0x16060408b4486a7 0x2ca15bc2b70165 0x208405945858d9e 0xd7e1af80b28b0f) (w 0xde20d3c1a70165 0x150c05943798102 0x7fe04081fe8a87 0x2ca2c8c0810f59)) (q (w 0x7dc05945939012 0x169e41180b283ef 0x1cca0bbc08102ed 0x22405945a98102) (w 0x20425c83228113 0x6d604081b48647 0x2ca040c08102a9 0x248c0594017802e)))) (q (q (q (w 0xb6e16d80b282ab 0x19f2059c32f0165 0x4c44e4432f8e3e 0x16407184a28973) (w 0xfd4090811d0232 0x1984018866c8b57 0x16be27b81268b5b 0x2422d9c3f315dd)) (q (w 0x175c3044091837e 0x122c19f80908b7b 0x1dc2048c0b1035e 0x11cc59c448b8b66) (w 0x49a2dfc5510a9e 0x121c55d45cd81fa 0xc432345eb8ad2 0x19e2018c6531576))) (q (q (w 0x1842134c01304d2 0x17fe34786890f06 0xa2302c3c90735 0x2cfc12f460b8262) (w 0x18860a4866084bf 0x1984313c3d10735 0x724090862b8712 0x494315462f8c1a)) (q (w 0xe6c561860c8c57 0x190630683890256 0x199a315c62b0c19 0x233c1018a6707fa) (w 0xe6c1e181290b9e 0x195c31585ef1586 0xf0e30683890c82 0x36c3178a430c41))))) (q (q (q (q (w 0xf433643c38786 0x19ac1f2866087fb 0x49430643e59486 0x18ae32d89b10c43) (w 0x14044fc815f01b5 0x1b632d870100da 0x267c1bf88650ee1 0x12540b0462f87e6)) (q (w 0x1cc41f4865d0536 0x120c335806d0c5e 0x199c31c8b370376 0xd1413683990a82) (w 0x173c306845d0486 0x4c409781250cae 0x17bc31581210392 0x1b4090820e80db))) (q (q (w 0x11720b0c12b0cae 0x1b409986570406 0x1dc20ddc1610c1a 0xe9c05082f7057a) (w 0xae01583f3014e 0xbdc19580930ee1 0xa6e4328b3e8143 0x28632d89b10142)) (q (w 0x212405180f90655 0x28632d89b10142 0x45c0398043167d 0xeb4280866a81f3) (w 0x28042a080a11486 0x26c401580db0392 0x6ec2e780010cb6 0x48403681610c1a)))) (q (q (q (w 0x27e410e87708057 0x46c032805100aa 0x1b64fb89f880cb 0x30f4066406580ca) (w 0x10c07a80fb167e 0x196032807301f2 0x194028805504bd 0x9c4fc810480cb)) (q (w 0x28400080648143 0x195a032c02b0242 0x194306812b041e 0x18842f740658242) (w 0x4c432b40a180ca 0x1942f7802b0ea2 0x80c2f7402b8142 0x117401585cf025e))) (q (q (w 0x286099865680cb 0x19601585cf00ca 0x173c03281290c19 0x24340cd402b8056) (w 0x9ac119865501ba 0x183401582030c72 0x19600081210cc2 0x183403281250bdd)) (q (w 0x194095865680cb 0x2cfc06640658c1a 0x1b446f40f58242 0x1543b8406d80ca) (w 0x24e04980f980a2 0x14407a40fb80da 0x194036809300da 0x1cc1cf81928127)))))))) (q (q (q (q (q (q (q (w 0xddc07c407180e2 0x1c24022820300e2 0x194090865b0746 0x6e454140738126) (w 0x24c03280cb01c6 0x32c07c80708197 0x1c6090865b051e 0x1cc43728745024d)) (q (w 0x196c03880cb936a 0x19401581210392 0x1cc04980c91486 0x1c402280ca80e3) (w 0xac09081c90cb6 0x24c0648a4300ca 0x1c6049820300e6 0x33a039c29b00c9))) (q (q (w 0x1c4090807301f6 0x27e42ca407180ca 0x9c032812101f2 0x297a013c06d00e2) (w 0x28410180650242 0x9e00080270b9e 0x1940988b5d0cad 0x20ea036c0270bde)) (q (w 0x36c015866d0392 0x2cdc33581210c5e 0x199c31c848300ca 0x195c09785cf031e) (w 0x1b401385ef0262 0x92c09340278cc2 0x199c516863880cb 0x1c611a857680db)))) (q (q (q (w 0x188a039c4d30775 0x4cc4a740938256 0x294c21840a194b6 0x19bc095860e8193) (w 0x33e20c868c8197 0x245207ac2410731 0x3ee001800b1512 0x21b40208ba50af9)) (q (w 0x4160208ba50c06 0x2c1430085eb024d 0x11745d28105037a 0x4840f880410486) (w 0x177a082c4f500c6 0x2c142be85eb025e 0x11741cc81bd123e 0xac01e82430242))) (q (q (w 0x58607b81050082 0x21b436c881f07d5 0x104015809d0ad2 0x4840ea419b81ee) (w 0x5840cd81270082 0x3dc08284f500c6 0x1f9406083ea82c3 0x4c412b40c19066)) (q (w 0x71c0e980c08337 0xe4408240c181ee 0x3dc082819b01ee 0xe7c383419b82c2) (w 0xfa420685070d1e 0x1a1c54080630d12 0x16ac17b87628377 0xa440dd887707ea))))) (q (q (q (q (w 0x48409884b90d0e 0x9c0cd809b09ea 0x4144e980130182 0x5841eb83d901ee) (w 0x12e41fa81ba8183 0x42c34382911402 0x4140b080c10c16 0xf5c09080f709ea)) (q (w 0x267c3b140c187b2 0x4161f9837710ca 0x30409081f10972 0x2aec06385a282c3) (w 0x18c432899f0732 0xdfc1f984f70486 0x211a0cdc45d0426 0xd0c1f983d9062a))) (q (q (w 0xac0cd83d706fe 0x66e09080c10082 0x39455780330201 0x4841f9845d0336) (w 0x582060c2430182 0x30606081f10262 0x4060f8813116e5 0x31c57b41618182)) (q (w 0x31e09080f50eb2 0x4c3ab815115ed 0x1e04058860f052e 0x3d609284f70242) (w 0x3bc3078013018d 0x3d42d280510236 0x13dc09083f3133e 0x31e09280410056)))) (q (q (q (w 0x31c07b882d0eb5 0xac09280630c36 0xae0b080c10082 0x17f200cc3f30031) (w 0x3dc01e85f1094e 0xf2401585e90032 0x49a015c1610182 0x31e03180c195e6)) (q (w 0x1d8a07ac00103e1 0x5860c386fb13ee 0x31603185430189 0x66e31e84890e59) (w 0x74200851707b9 0x18c0cd41bb8036 0x6c200807b0376 0x6e3c9863d003a))) (q (q (w 0x12c2a1882f0d1d 0x174c187863d0912 0x3142d7879300aa 0x18f4244810b0cae) (w 0x13fa00dc01b0f26 0x6c3b18ad70072 0x7618282628037 0x13d407e898501b5)) (q (w 0x1ee52181270cb6 0x4c32a83450e15 0x18c03d85ad0786 0xec4204834080f7) (w 0xa3c1458a4301b6 0x31603d863900c6 0xc1418584af0ccd 0x15bc1f8865d04c6)))))) (q (q (q (q (q (w 0x24aa085c0270712 0x1ec185866708e6 0xda4041419b860a 0xbe403d828f0596) (w 0x42c182819b0cba 0xf6406282e507ca 0x98c03d866d0786 0xcda041c0270712)) (q (w 0xbe432e410b804e 0xa3c50f86670216 0x3141c4828b0cb6 0x8f42a882e105ba) (w 0x19b41e183d90106 0x9c25d407b80f6 0x4cc34b407b80f6 0x20e2ee8c11079e))) (q (q (w 0x4f445b881f01d5 0x92c16282610242 0x13d41b38063024e 0x114c35d40c59616) (w 0x2c92075c0eb0902 0x49c075881f0902 0x3ae06d84f500c6 0x4f409083f30082)) (q (w 0x42e1fa81391616 0x36c08585690189 0x3161f981390082 0x31421d8b130735) (w 0x4e409083f31616 0xe2a062c205027a 0x81406284e70482 0x1572062c13d07e6)))) (q (q (q (w 0x4e409f812107ea 0x4f41f980c5163a 0x42e12985ac818b 0x17f4244830d07a5) (w 0xe443a18b250b92 0xc406d84f50aba 0x18b41f9804107ea 0xfa40fe87588337)) (q (w 0x17f20ddc3f50eae 0x18c0dd41c98292 0xfcc02080db09ea 0x21720ddc19b018a) (w 0x2c741cd41d3818a 0x3ac0c781d2841f 0x2c2c1f9804107ea 0x9a2075c1bb0336))) (q (q (w 0x4075419b84c2 0x3ae02080c50336 0xfac36f83e10db9 0x14bc30341bb813a) (w 0x10a20e9c5f90c12 0x6ec24486c30156 0x9c62586608157 0x36c58e81d30156)) (q (w 0x3ac0188001166e 0x3140cd83f307ea 0x2a9c55d40ab8082 0x2bcc55d40eb859a) (w 0x904075826a8337 0x15f405580c507ea 0x7541f9804101b6 0x17c2055c041018a))))) (q (q (q (q (w 0x4c0a440c58002 0x18c24f812681d7 0xfcc009801109ea 0x42fc4013818a) (w 0x2c2a009c3f50026 0x39c46183c90e46 0xccc03187eb01b2 0x4c00085fd0bf6)) (q (w 0x25ac58e401387e6 0x204c30185d70712 0x17f403184210c12 0xe244ff40c58bf6) (w 0x36452085e88293 0x292a0ddc21b06aa 0x2c740dd839b0792 0x17f4199806309aa))) (q (q (w 0xfd42fc80c50bf6 0xfcc00980ab03e2 0xf440f8820e8377 0x74c0a4839a83a7) (w 0x6ec11e85e907a2 0x7c42fc85fd018a 0x4c05583f507e6 0x52655c8762818b)) (q (w 0x1d8a0ddc0010189 0x187a0e9c5c10266 0x2352107c67d10d6 0x17f43f2861b044a) (w 0x152210dc6610d1a 0xccc43585e916c6 0x86e06d849b0436 0x36c58e843b099d)))) (q (q (q (w 0x174418682ba844b 0x126c159821b0cea 0x126c2ae421b81b6 0x86c06283910497) (w 0x2ac1fa83f301b6 0x7ec4b540c58002 0x10cc0f28b128437 0x6360c68a71143a)) (q (w 0x207c59281db071a 0x66424d8b1d0436 0x2ac000824b04af 0x31606283f307ea) (w 0x176c35c83d105e9 0xfcc06286190d8e 0x2ac000849b07ea 0x1b3441385c4818b))) (q (q (w 0x6141bc86d10436 0x1ae43228c27009a 0xfcc36385fb0bb6 0x2ac0cc800107ea) (w 0x26c1f586a2830b 0x1c8c21e81dd0b7e 0xfec25a8a4b048a 0x98c1cd83050792)) (q (w 0x15bc1b280c70436 0x31e12b84f50936 0x8f40f98825114d 0x25dc0188651062e) (w 0x66400083f30e6a 0x424d8abb0156 0xc210dc4f50156 0x95c063821b0b1a))))))) (q (q (q (q (w 0x41fa83f3030a 0x17ca062c0c50156 0x76c1c8881f031a 0x36c24d8225164a) (w 0x17942bf85d2818f 0xc14414830d0572 0x61624d848904c6 0x1aec32e832707d5)) (q (w 0x205438580c7030a 0xfcc06280db09ea 0x2ac000806307ea 0xc1415c8828818b) (w 0xe2424d8262818f 0x31400083b3018e 0x31605583f307ea 0x31e27a8063076d))) (q (q (w 0x31606280ab0321 0x13d403183f50299 0x2ac40a83f301b6 0x31742448322830b) (w 0xeda0c6c0db09ea 0xfaa0c8c0db09ea 0x6340c88489164a 0x205406d8063013a)) (q (w 0x5d4124418d8e16 0x4c0dd85fd0be2 0x403183f5031a 0x2ac1f980db09ea) (w 0x1ec4284013830a 0x4e0c2843b0026 0x195c33584890afd 0x122422b41758cba)))) (w 0x18c0ba809d018e 0x1c2c40a80db09ea 0xc7963a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1826969),(8,14362820694),(9,136904164425843),(11,1139542662825123954),(12,7932802596809591758872),(13,7084391977708732424256),(14,14026473504),(19,12214255649),(20,83567246057496),(21,9335047880387297435681),(22,900817241850847366),(23,53198639705774138227523718),(24,2064430),(30,139102583791803),(31,977346544041123872),(32,1581239),(35,7084112736385598226464),(39,67103315809225876547182616),(41,8892389111500119351435),(43,13893034107),(49,1007731),(50,67078129041486),(51,138548129783824),(52,968376736503873600),(53,549504033107746863),(54,8855256846250652647456),(55,8781650092566124880007),(56,869297542957056114),(57,1103448437078949944),(59,121510464962674),(60,16980475997),(61,119309226369078),(62,12215066687),(63,596745435509996935711961497740),(64,7600878292671528353824),(65,1135012668878069793),(66,7600927850411183169551),(67,6936818045460558168178),(68,1017931176080760946),(72,968376734557823090),(73,1116978477548445729),(75,4427691495237410455586),(76,1139547610627449020),(80,864793392701202465),(84,16912957563),(85,14966857843),(86,1053944579600900150),(89,16712032370),(90,8117288054694580723851),(93,138548666654744),(94,963870386017198219),(96,8855364963981951746095),(98,14966456435),(99,614082944617821348573362413593),(100,56220437682920203588845627),(101,864793393505976353),(103,864776894657552411),(105,999917878961709191),(106,972865490711134344),(107,138554169442397),(109,14362787926),(111,70729761370768531268304922),(112,76473450385145258984087704),(116,8855279414832968810608),(117,517974436394754107),(121,119304595562528),(122,122608431669272),(123,14362001441),(124,819735406262214710),(125,71939425163782234421248139),(126,136351656632435),(127,833228057832972320),(128,105563586494497),(129,4169459615996299452433),(130,7932964730795029831744),(131,134155586650226),(133,138550679429167),(134,139104932946034),(137,138554170097787),(138,9150548930943941197886),(147,67078129041470),(160,1067415239395909679),(161,1135035762783256687),(162,4612235522460697092158),(163,9298240005716868825102),(164,7084252366119948566561),(165,8744238626131537256495),(166,8855365002465127612463),(167,1139547611030438076),(168,549504031027347503),(170,136905372663922),(172,1071980970558218422),(173,1139543212648005808),(174,131955220496465),(175,14497276039),(176,549703411527411632230201958447),(181,968374535937212561),(184,50033081294880),(185,9150639008438073278528),(187,37782879758955350617096239),(188,549504032906534974),(192,4058639516323945988113),(193,118211392749707),(196,4612194984014454841361),(197,292764215100571665),(204,14966775872),(205,131955220668478),(207,864758206583922735),(208,12282388594),(209,33249481911539516882378766),(210,16712024187),(211,8375799208795004592242),(213,102816619585650),(214,100617327632498),(215,102816350888050),(216,8855256894083166822423),(217,4612194984014454988847),(218,549504032906395695),(219,1135035759159369752),(221,122608096796696),(226,1135035762783248462),(228,5608328172843829805080),(229,1134992873910444064),(230,136904768495730),(233,7084207329024163233825),(234,12215124031),(236,136905372811457),(239,129208187142258),(243,968374535937212550),(248,105563317084184),(250,8855301925679783215136),(251,1121515068901204082),(254,132504104468625),(255,36574175502943134731853856),(259,1053955574985613390),(262,136905372393586),(263,8855274910680699592786),(264,846779546564911218),(265,14429921343),(267,508956790973792285),(270,66496823744058005826723980),(276,508942496047685664),(277,5608467799828594958353),(279,123617277192009961460531234),(280,1135009371148263485),(284,563016478237351961),(291,50032745603101),(292,136905574195384),(294,76171181775474298347446304),(295,105563586011200),(296,136904768413846),(300,16643973175),(301,292768064666533920),(302,121510397894811),(304,102816552321087),(305,5906235424),(306,131953610063935),(311,549505682375163959),(312,80273610948675),(321,2434136767347830231678982132613144),(322,62128312754193),(326,16913244361),(330,5719008626840726659118),(331,113812406714513),(332,129758144315506),(334,124257230536818),(336,999905230685585547),(337,124258908258418),(338,7932942225992777425031),(340,1139547609016713330),(341,16913350779),(346,106115490013344),(347,1058464123422064754),(348,136905372598448),(351,999887088743792779),(352,16712114290),(353,55616491349509745386061958),(358,16980476089),(359,999917327729508505),(360,121509860958346),(361,75264635304557812087709906),(363,76169411023194641223909392),(364,549499633517707319),(365,124259176169558),(370,12483739711),(374,118761685827734),(375,1135012665119735840),(376,1117021915439612023),(377,495439944778039310),(378,50582836740113),(381,127556637737075),(382,968387732291666055),(383,16980549746),(384,118211392749713),(385,1085481322938630283),(387,8855364976076176875535),(393,2028461339989285086503550016831505),(394,968356942677360673),(396,12550856861),(397,8670969627573977489550),(398,66526628208672),(400,864793391291850816),(402,129758144053362),(404,131955422773392),(407,8855301948774091194429),(408,8855301930078098358351),(410,40047820886123415834520529503980355609),(411,62128313196576),(412,118211795902578),(414,134154512908402),(415,118211661160562),(416,549502383840485438),(417,116562393710707),(419,1139534964968824946),(421,16980123801),(422,15772442738),(423,1053964371481288737),(425,9335043412525758087282),(426,139100771729565),(427,1080992565912625264),(428,563012081130143773),(429,78622665334858),(431,8781708627263230271602),(432,7158178972145177116786),(433,136355146326136),(434,12885418031),(436,15705333875),(438,4353827965996922167366),(439,531473140380483606),(440,896281202939060246),(441,139100771664029),(442,12886425663),(443,118208238690451),(445,9187523502031762817175),(446,563017029738184778),(447,118210453282963),(449,999917878961684615),(454,963875883574829119),(457,4612231017210057261081),(458,131957099716687),(459,129205167079563),(461,6174736416),(466,4612235521361185693788),(469,139104933027954),(471,545000433077911608),(474,12953297049),(475,864758206584176687),(478,1135024766056366199),(479,6174670880),(480,999885439006548107),(482,508967238012370992),(483,481935193209790493),(485,1135043455740772441),(486,5111783784990542660281646302593110),(490,563012083009462301),(494,963875881360449600),(495,16913244316),(497,999905230484283534),(499,47834259185689),(500,549504033309188158),(501,517963990832963606),(502,1116998268691046464),(503,66526359715872),(507,1017928977057505394),(508,48383880978464),(510,7896075761092322623542),(511,1139547610761887858),(512,842273746773524594),(513,65289927052778483911098447),(515,13282155690358707970088),(517,136903292018802),(519,124804368777350),(520,1099006964489412722),(521,292766415130460189),(525,873799495061749898),(526,1121527713351794855),(529,122058341539954),(531,101167351881842),(533,129208186880114),(534,292766964349526048),(535,136353804116083),(536,67078129041467),(538,101167351947411),(539,66528238559257),(540,563012083009323025),(544,1117010369157455950),(545,170161456621576387110593497139729249402946),(547,8191327264456335057010),(548,139103992995954),(549,136903694671986),(550,9150666053676546179186),(551,1134990678645514273),(552,68724845707293),(553,50583642505248),(556,68725382848541),(557,14899863675),(558,139101174431901),(559,1135039063197180016),(561,9298240007917839073450),(564,118207768830094),(565,113810192121995),(567,563012083009314833),(571,65289927183385072128098383),(572,563012081935835168),(573,1121530463406276722),(581,968354193495605302),(583,16174211127),(587,9150666030035837517881),(588,9298239982621621100591),(589,105563317993505),(590,1139547610090455154),(591,7449731134),(592,1017916332539568242),(593,105563586428961),(594,50583440990237),(596,139102986444914),(597,842274297670066290),(600,138555109081181),(601,16711630971),(603,131957100494959),(606,4464404833902378016800),(607,8855491099955487432747),(609,846779546565165170),(610,1523758),(611,1139547610761625714),(612,1139547610493157490),(613,136903292051570),(614,139103389048946),(616,64878367170607),(619,9187564033877646639256),(620,70729318626414208002080882),(621,1139547609687883890),(622,129205905178738),(623,1139547609419415666),(624,1139528917520367730),(625,76473745442975696809074802),(626,968376736503881842),(628,35969601818099635010002958),(629,9298239979324428468256),(630,292766965087731744),(637,15053083661530871545910),(639,12550750362),(640,549505682375368766),(641,968386083359834265),(642,136904365760626),(643,1080969473886650401),(645,292764765259038737),(646,1117005965272440910),(647,131956294418510),(648,4868288383326301803093576165031998),(650,453131393597983050157349142554),(652,131957033476281),(654,999899733328797831),(656,968376736503914610),(657,102264782938136),(658,1117024661198004336),(661,6899906522572792053874),(662,15704973435),(666,128655343706179),(668,118761685409906),(669,15704932475),(671,1139547610493419634),(672,102266796204086),(674,136903694753906),(675,74960116079503923604742176),(676,47834124779545),(677,545000433883209784),(678,842273745968218226),(682,119311172780147),(683,15704481907),(684,7896035226495579250803),(685,1139547605325471858),(687,139102986150002),(688,508966136822898735),(691,136904970092658),(693,13087727702),(694,118210050629785),(697,72544183090809514660061227),(698,8855401038956714442784),(700,1053945679448563826),(701,531485235276660795),(702,63229301284926),(703,4501550554418610970686),(704,68725584298016),(705,9335137998015014084814),(706,106115422699634),(707,129203019341938),(708,6862751807501083557920),(709,102816686727334),(711,5131754199547896714633355968577568),(712,50583373611033),(713,1139547609688113266),(714,999887088542490771),(715,680106771759169623),(716,118209782169742),(717,1121496924475826326),(718,999905230484349078),(719,12953477280),(720,14942313105852063088706),(721,1080944184179867760),(722,702641815480746012),(723,968391028141899890),(724,48383813427217),(725,932350686049493025),(727,549502383840280631),(728,1053922586415644778),(729,968374534997622918),(730,927847086824210465),(732,15705071739),(733,999899733127487633),(734,9297843610326659235864),(736,657604719695413264),(737,1139547611030438067),(739,138554572234864),(742,9150404782770046746686),(747,68725584363552),(750,105562780680225),(753,122056328028307),(757,909419),(767,579418205149520476627209289787),(770,14831779872),(773,10201079841),(778,4243165518152532975642),(787,50033684906013),(790,85772108693537),(793,510086307918688286936800813088),(797,864774699459747904),(801,9150666048729750560918),(827,1053959972763656298),(831,3947959048583220944910),(841,1116998268422570048),(874,549504033309073455),(882,999901932150767761),(884,1135039057962598493),(890,2810217878391178372963989487137095786686824480),(895,62127709175878),(898,1117024659184681049),(900,977399330331181209),(901,12886392895),(903,1917051),(904,55313890820063541456216090),(908,999899733127471239),(909,131951865233501),(910,999887088743768206),(911,8855301932278463569979),(912,968379483135492160),(913,16980345017),(915,12483256427),(917,47833453879321),(919,136351656632407),(920,136353804632183),(922,12482781247),(923,1117024663345487984),(926,139104932823256),(928,118761685926041),(929,1135024764043100249),(932,1134992875588280352),(934,118208238657678),(936,139102986444957),(938,16712007869),(939,927827295346475041),(940,1080949682677350433),(942,119303186161693),(943,80273610948698),(944,1134987379708313724),(945,864771402066083904),(946,837749804301860922),(947,837755852756664378),(948,136353804116058),(949,999883239110795297),(951,963875885588340800),(952,819735405792378934),(953,1080977173152145472),(954,1080966170586767418),(956,1117010367546597430),(958,999912927468429451),(960,118210050654355),(961,4612167953620597694493),(962,1117010367815278650),(963,999901932352118931),(965,8191327264456335310998),(968,9335133471323024982177),(970,12483256440),(971,102814740168794),(972,122060220686486),(974,1116998272918937664),(979,207),(984,1080949679992610849),(985,4612203982416274448413),(986,1117024656970113136),(987,9335174018564890296406),(989,1080992565912526906),(990,15704998011),(994,927847083804196911),(995,113262583472192),(996,1116998272919207993),(997,927821796849270862),(1000,7600923335263932358715),(1001,16108044399),(1003,118761685901462),(1005,128656685785150),(1006,563014831990071358),(1008,545000431937011782),(1009,113262180917326),(1011,999887088743792787),(1013,12550873242),(1014,33249407921889691792883726),(1015,122060287795286),(1016,136902151200928),(1017,139100771770507),(1018,15772344527),(1021,589327770314104860232867307542),(1023,100615851294873),(1024,36574396877382818128584736),(1029,113810192121991),(1032,74960263297668294092652576),(1034,12886392878),(1035,1053959970750283865),(1037,131957099815024),(1038,1022417731935420554),(1039,1080981568514555993),(1044,131955220938833),(1048,1139544860908855483),(1050,131951059542065),(1051,1080943079768596527),(1054,100065222320144),(1055,563012083009585200),(1057,7084252354570109820987),(1058,999917328870465671),(1062,7084387452663326171179),(1066,136903694032953),(1070,12953452704),(1072,515043508537341656271311437958),(1074,122056327962763),(1082,481939042305957930),(1084,508954591950536729),(1085,66526292607008),(1087,553993337540182041),(1097,4169256928722756689952),(1098,4612194984015730270287),(1104,118211594543254),(1105,355820107844632593),(1112,136905574195416),(1113,2914864813214439653390),(1115,62128581632032),(1121,549489738181656602),(1127,118210453250190),(1136,837753103238774817),(1151,549489738181656650),(1152,531473140380483654),(1154,16175161566),(1156,116010826260627),(1157,9150666055322189250694),(1158,1925342),(1159,8781708649256550088842),(1162,1071980969417162886),(1166,414381198463688733),(1168,12282282134),(1170,869297544366366874),(1171,106115422896285),(1172,9187577548526832779416),(1176,67102983740807103183405190),(1177,544971293200973849),(1182,1053944577587634200),(1185,7896026202252887867535),(1187,1499271),(1188,562985691509030944),(1190,1116992773347090489),(1194,1974494),(1197,1121518367435989142),(1203,684615868742893592),(1204,124806851911818),(1205,136905372663992),(1206,8191228168222102782090),(1208,113811735707783),(1209,106115489857689),(1214,9187577551823354388658),(1215,1139540462862344379),(1217,623978001565707162109170073632),(1223,100615448510510),(1224,1053955574717079606),(1225,1139544860908806301),(1227,968376736571383955),(1230,139104396075228),(1231,999917325514842247),(1233,7158178974346951868550),(1237,851247403742085146),(1238,1080966173405634672),(1239,1117024663345430617),(1240,1139532215182966941),(1241,999917328870269063),(1245,139104932921527),(1248,1116994970424639603),(1251,1949911),(1255,1925335),(1256,136904834932815),(1257,864793393237540897),(1258,1139516821147631786),(1266,8855437030921435578384),(1268,6604483882421463040082),(1270,1761487),(1271,118211392790675),(1272,999901931882307729),(1275,122056059527303),(1278,999899733328871571),(1280,9335052407079487930525),(1283,136905574121665),(1286,136902151209136),(1287,1121515067424571552),(1291,999899733328863374),(1292,58639839069354975732777094),(1294,292768064398032928),(1298,864793943195303969),(1300,102814740168732),(1302,508942495779250208),(1309,113812004118673),(1313,12214722614),(1316,119311374639250),(1318,1925327),(1320,113261912383542),(1321,837749804301860987),(1323,842273196279382070),(1330,67103131485916270311710809),(1332,131953878589552),(1338,36876296263881447094837295),(1348,968390481809039554),(1349,1017931727178743942),(1351,927843786075037774),(1357,999899733127544985),(1361,100615448510550),(1362,8191178612130775646294),(1363,1139541011677962287),(1366,13960339591),(1367,999887088743727243),(1373,507950),(1375,9298275971834007191584),(1378,4501523518525920698394),(1380,4612194984015260295197),(1382,999901931882307726),(1384,999899733731573907),(1387,864793943195304000),(1393,1121515618388508818),(1395,121510397894802),(1396,122060287959235),(1397,128655478448306),(1400,8855121781696299016225),(1401,131955220668463),(1405,968374534997680271),(1406,50583440990233),(1407,113810192146567),(1411,35737819283481),(1413,16912711773),(1415,1080966725309087856),(1421,117657945710681),(1422,136353804386393),(1426,963883580156223566),(1428,8191029988944757440598),(1429,1117021362663121002),(1432,1080977172481056822),(1433,508963937866612783),(1435,16711688349),(1440,119311374590104),(1444,999917878961627271),(1446,4888650045273050160951217225138208),(1452,1053921484755968033),(1461,1053947876122378273),(1462,999899733328896147),(1467,999900284628238483),(1469,999899733328871577),(1470,1974487),(1479,102816619511962),(1482,102816686727318),(1483,842274297670328455),(1484,1053955575388168256),(1487,128656685785178),(1489,139100771729562),(1492,139104932995265),(1500,136905372745910),(1504,128655343706227),(1507,5756041755717075517473),(1517,623985859804967667872587481233),(1520,1080969473349263407),(1521,128656685785135),(1528,117655193960495),(1533,7600923328665922953231),(1535,8781668110263102259343),(1538,999905782857687197),(1541,864771402066083903),(1544,138548129538064),(1555,122608432103487),(1557,292768064666468384),(1568,4612194960923368480800),(1574,1071980969215836294),(1582,14966014030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577738 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17f42f8848901d5 0x205406d81bb0bf2 0xfcc1fa80010156 0xfd41f98013018e) (w 0x114a009c0010156 0x2a9c35d813100f2 0x10bc03183b70912 0x7437a4079963a)) (q (w 0x7cc1c981311126 0x742588afc803b 0x7658e842f00f2 0xcdc366833504c5) (w 0x7407b86b90da2 0x1ae200ec42f163a 0x1edc3694079833e 0x2a8a063c3c9079e))) (q (q (w 0x15645ca81d7072e 0x3ae1f980110026 0xc645d183cd0ea9 0x75c08880c715d6) (w 0x7ec2ac8b9501d6 0x4436380130156 0x74031807907e6 0x2ac00080130332)) (q (w 0x1e62b783f307ea 0xd740e18bdb0395 0x25ac124810f0222 0x7ec4dd82510eaa) (w 0x64c21d83910262 0x3140098199003a 0xfcc1fa80ab0002 0x135a062c0790ade)))) (q (q (q (w 0x13d4062814d03f6 0xfcc2b7801d00f2 0x664000806307ea 0x72200ec0ab0026) (w 0x742fc85fb0912 0x41f983f51576 0x1e62cb8646803b 0xa5403c87eb1729)) (q (w 0x309c39a83650c8e 0x4c0cc801d071a 0x4e1f980ab0002 0x3b40f181571815) (w 0x6743f987eb131e 0x7601e88151576 0x745ca87f3131d 0x76018803d102a))) (q (q (w 0x1a5a03cc0131219 0xdc2055c2311086 0xf441df40c5871e 0x3ae41a8c2a818f) (w 0x19ba087c527024d 0x49a055c0ab0462 0x16c15041118152 0x5d61a18076829b)) (q (w 0x162a0c2c2210979 0x1a820c6c1fb172e 0x94c08741918a66 0x1ad431f85eb09e6) (w 0x43e4aa83f3007a 0x94c1f982d90d39 0x149c4aa863f0bd6 0x43c3588ba90d6a))))) (q (q (q (q (w 0x13142f58a74821f 0x111429a827904ea 0x1a72087c10f0ce2 0x12141db84f907e6) (w 0x12342b881c7102a 0x1e9c0c8810f0d32 0x5fc110815a821f 0x56e0f58a1d097a)) (q (w 0x64608789cf0d49 0x9cc2b387e10d61 0x123c0c8869d04ee 0x1e408786a5069a) (w 0xdf2087c10f0d4a 0x1f820c8c27704ea 0x1ca0c9c27704e6 0x9cc37f40738866))) (q (q (w 0x67e354819d84ea 0x125434c410f821e 0x6ee1fa8571021e 0x43e0dd810f0d31) (w 0x24020ddca750d49 0x1aa20e1c27704e6 0x14a40c841c9920a 0x1a8421d853f0d6a)) (q (w 0x64e27881928323 0x255435883f30d3a 0x13c40e141918322 0x6441c48b7d0d3a) (w 0x43c32c820d0d62 0x108a0cfc19f0323 0x43c32c869907ea 0x120c31f419f833e)))) (q (q (q (w 0x29d20e5c1910d52 0x19c429b827904ea 0x14120ebc6a1033e 0x18fc0eb86a5069a) (w 0x1a740c986b10396 0x124c4e3810f0cb2 0x9d424181bb0d32 0x14dc0c886a904f2)) (q (w 0x18fc350819f0ce2 0x6460c886a9033a 0xc341fc838908ed 0x46409081370baa) (w 0x43c32c80b907e6 0x942aa83848327 0x38c4908271108a 0x2e41f9819101ca))) (q (q (w 0x960c9810f0cb2 0x9601287a70d31 0x17ac24181c90d49 0x9601283f30c7e) (w 0x1df20c9c4890c7d 0x25c4138419d87ea 0x43c32c8b6d033a 0xe44480419f87ea)) (q (w 0x1a640cf81350bea 0x13d413b82730326 0x64e0c880250d3a 0x1964175805700c9) (w 0x9434e84f5021e 0x9cc1b640658322 0x9434e84f504ee 0x19603286990322)))))) (q (q (q (q (q (w 0x2942cd806313d1 0xe3c1c886b10bea 0x196413b827900ca 0x9434e84f5021e) (w 0x70a012c1930322 0x1aa2032c19109ea 0x9cc4b581938dfe 0x9e4260419f84ea)) (q (w 0x1a620ddc19104ee 0x65c0dd8057033e 0x17d405282010b36 0xe241c783910d62) (w 0x19640c884f500ca 0x2df40c94057821e 0x1a7413a82730d32 0x23c138406580ae))) (q (q (w 0x1944a388a10306 0x196402b869d0172 0x142c2ea408f821e 0x10434283010c7e) (w 0x196405c81dd03ca 0x1a740478065021e 0x94309812b00ae 0x43c32c80410d0a)) (q (w 0x1c644328762804b 0x154434b40578b76 0x26ac17584450bfe 0x1960b380cf0a6e) (w 0xb2403283c91239 0x1d82032c14b0c22 0xa42047c0b70162 0x33e2388455068e)))) (q (q (q (w 0x43e0b48063056d 0x47c02a88a30bc1 0x854048800f016e 0x1aac55d816902ca) (w 0x25fc2a886910d7e 0x33c03b856307e6 0x1aac08780630b8e 0x18c2e640cf8fea)) (q (w 0x4dc1bb816a821f 0x5961ce839a8297 0x24c20b3c5d70779 0x38c00480050b76) (w 0x494312416b815e 0x23c02880668307 0x1a5c08c811b025a 0x48435b8c0501ce))) (q (q (w 0x104a033c1830152 0x1cc083408f8246 0x54c29d834d0856 0x13cc0e781d1032e) (w 0x41e4aa844c80e7 0x77c083851308f5 0xc1c182a7056e 0x572083c34d07e6)) (q (w 0x4b61cd826307a2 0x1cdc26d83c90661 0x14dc379806b09ea 0x122412a86cd044e) (w 0xd340b6415d8442 0x199c10880890986 0x88436684f509f2 0xd3426641838cfa))))) (q (q (q (q (w 0x1ac37980631036 0x57433e81830bae 0x122412a8507103e 0xc6085803080d7) (w 0x1f42f682530bdd 0x57602080308217 0x75403e89c701c1 0x574246804105ca)) (q (w 0x38602082e480fb 0x98403e82130f21 0xc602080e10062 0x42c41e83910509) (w 0x4fc06d807d04ca 0xc402080e104c2 0xcf412e87228063 0x1f617f81a103ba))) (q (q (w 0xdd2070c5831339 0xd9400e410b8062 0x5760858031003b 0x42c0ae80b91729) (w 0x84c00e810a82bb 0xc4385803102ba 0xf242c980d6803b 0x42e00e81268063)) (q (w 0x42a0aec01d05b1 0x105422141838966 0x207c2338311074a 0x2c6c58e82ad02aa) (w 0xe6c1df8389102e 0x14a41f981990c16 0x1f720aac025079e 0x13a41314191803a)))) (q (q (q (w 0x127a0c9c01d024e 0x740e7419f803a 0x14ec0d583568377 0x168a0e1c9cf0aae) (w 0xa8a0e4c33f072e 0x72603181c9069a 0x13720e5c0cf043d 0x48c12d41cf854e)) (q (w 0x7430f860303d2 0xea43d8854683a3 0x2aec11081d113ee 0x39c05b82ed0432) (w 0x7240e1866707e6 0x171c4ea86910396 0x4840c241cb803a 0x199c1f9811d0432))) (q (q (w 0xffc378801d0386 0x8c00f829108e2 0x275434881cb053e 0x1aac2e3807709c2) (w 0x206a0c2c0cf0392 0xd1c07d41c98fea 0x1244192834d08e2 0x171c355800f01f7)) (q (w 0x6140d780cf0386 0x33e031881b0392 0x41e0838021039d 0x33e40d8063019e) (w 0x1d620c2c525024d 0xe6c1d48507180a 0x1aac3ee83cf0a4a 0x6be00e838907e6))))))) (q (q (q (q (q (q (w 0x264c283871b0735 0xe241d583a91062 0x6bc37981850387 0x2dc1c184e5019e) (w 0x41c1ca86d907e6 0x143c00e82eb00ee 0xbd44f2410787e6 0x1bca0c2c3cf08b2)) (q (w 0x2c3c26c81850386 0xfcc35586910a0e 0x1b6403b83a90712 0x1441f141858d7e) (w 0x1d6438d82f50bc2 0x1aac5878c0509b2 0xfcc2488185035f 0x61635f83a9020e))) (q (q (w 0x199c244826f0de1 0x6142b841c3803a 0x33c0e182eb07e6 0x118a0c2c01d1576) (w 0x70e0b48491069a 0x13e401f85390d99 0x72e4d7839a8393 0x3020e7c01d0681)) (q (w 0x18c08540c1803a 0x75600e819a83a3 0x45e09d8059022d 0xe6c1df822d0625) (w 0x1b8c31880eb0316 0x1c6c00e80250bc2 0x165409081350c3e 0x27c2ce8691022e)))) (q (q (q (w 0xcba0c5c6cd0cce 0x4d4075805f159a 0x2400281210276 0x49a075c01d0d22) (w 0x3ae075878714d2 0x167455d818b15e6 0x199c36684f9013e 0x1674075418b803a)) (q (w 0x7455d8af3013e 0x13dc1d4853881d7 0x27c3eb41d784b2 0x125c099850a83b7) (w 0x45c2f081db0752 0x62c55d81d701d6 0x27c2ce86910cce 0x1d7434840eb803a))) (q (q (w 0x62e3eb871b0c3e 0x83a0edc71b0395 0x6b44d181df8666 0x62c36681db0b36) (w 0x1b64004800d000a 0x27f4090809f0b3a 0xefa0c5c0eb1536 0x4ec38d818b1052)) (q (w 0x3ac4fe8a9b0242 0x4ac532839a81d7 0x104348861f0e36 0x38c045859b0de2) (w 0x14075808d161e 0x38c38d418b813e 0x29a421841ad81d6 0x78e27c81db8cfa))))) (q (q (q (q (w 0x78c3e987b30b0d 0x17820f1c67d0db2 0x1ec40948691052e 0x27bc07541eb8c3e) (w 0x156c0e5420d8d9a 0xd9c0f186f303be 0x27c36c81eb041a 0x38c30f8005161e)) (q (w 0x6b40c5866701d6 0x11f41af84b68397 0x36436c8ac505b2 0x42a0efc01d14d2) (w 0x77c36681d70336 0x38c0028b0f14d2 0x6b40c5866701d6 0x3ae000801d0396))) (q (q (w 0x7455d87a715e5 0x1c6c3ac839a8317 0x6b609083768337 0xcbc06e8711011d) (w 0x1a4429b820b0c3e 0x62c093408f8082 0x7436c853701bb 0x66e40f819a8397)) (q (w 0x1b620efc4f70391 0x7220f1c01d0af6 0x13e427b86cd035a 0xfcc0b541c98396) (w 0x72e3d381c90cce 0x20a40e585490d99 0x3ac3018121026e 0x1ac12d41cb8f4e)))) (q (q (q (w 0x141c21381e51576 0x72c1bb86cd09ea 0x1e9c35f80eb0db2 0x72433380410d22) (w 0x14dc0c58127003a 0x23a035c01d0db2 0x1ac0758603015e 0x77c0f1408f8db2)) (q (w 0x1ac04786670eb2 0x242035c18b01d6 0x372047c0ed09ee 0x1ac33e808f019e) (w 0x88450c408f803a 0x3b4004800d000a 0x79412d806b0cfa 0x23c333899700d2))) (q (q (w 0x19f400287810242 0x1c6a047c01d00d6 0x175c1cd86f306aa 0x1b6402081a90a0e) (w 0x23c40f806b0cfa 0x141c2eb409181d6 0x66c1aa89250de6 0x2440d883eb06c2)) (q (w 0x1404786cd103e 0x3ac36c8009001a 0x1ae035867d01da 0x15f2047c15d0ccd) (w 0x33c5344091803a 0x37600e817a819f 0x2872075c01d02f9 0x746154127803a)))))) (q (q (q (q (q (w 0x5f600e83e882f7 0x16820cdc01d1699 0x9422141b1804a 0x72e00e89328393) (w 0x1fea0efc01d1575 0x7445941e3803a 0x5e600e817883d7 0x15fa106c01d0a21)) (q (w 0x74280420f803a 0x9601282828423 0x512109c01d0fb5 0x740da4145803a) (w 0x54600e8150836b 0x1fb208ac01d0229 0x740ad4215803a 0x86600e85ae82b7))) (q (q (w 0x442087c01d021d 0x740394111803a 0x1c6c2528690803b 0x1ce11e82370c3e) (w 0x1bcc039860509b5 0xb2414c86e680e7 0x175c039421b858e 0x87e40d810a80e7)) (q (w 0x4843d887f10d21 0x6be0d786be844b 0x1c611280e700e1 0x1c403983890a89) (w 0x89625b810a80e3 0x1040e1816901f5 0x15c424a81ae81f7 0x168c05383f301f6)))) (q (q (q (w 0x1c1410640fb80d6 0x16c038871b0a4a 0x3014167811f0b46 0x1041f986ab00d6) (w 0x2c3c07d80cf0db2 0x74085405b820e 0x1ec42b68506803b 0xdf437940718d22)) (q (w 0xb2403b80cf0b26 0x1e9c35f89cf0dce 0x1b641f98381065a 0x14940d5878a81f7) (w 0x12dc07d810b07e6 0x3ee3d380cf139e 0x187c074854d0309 0xe2402d8071025a))) (q (q (w 0x3a608386bf01f6 0x190c4508339034d 0x3ec1c4807301d2 0x3a602d80710db2) (w 0x3ee4f681850d7d 0x1afc24480cf076d 0x77c02d852513da 0x119410d88fe825b)) (q (w 0xc2401281c90692 0x1b8c05f8171077e 0x932012c3cf06ce 0x168c17a85e110ca) (w 0x9430181e900d6 0x41c03883cf00e6 0x4b427e85930de6 0xfcc33381df01f6))))) (q (q (q (q (w 0x33c36c805b0d22 0x2e44f680770d7e 0xfcc223402581d2 0x1c6240810280b7) (w 0x262039c3f3133d 0x5d457340998482 0x15e0208056819f 0xd7a074c4f10a95)) (q (w 0x7ec1bd40fb8922 0x1f4c085410384a2 0x199c4c18656820f 0x5a60e780da825b) (w 0xfe20b8c5570215 0x69408541758712 0x18241e58afc830b 0x1a5c0738b0b03f2))) (q (q (w 0x69e341854d0082 0x6be34181b90af1 0x6bc1cb8969034d 0x69e34181ab0942) (w 0x6ac255808703b9 0x6be0e586f8810f 0x69e10581fb034d 0x12640e08249035d)) (q (w 0x88430481df085a 0x69c0ee8087014a 0x21e02086970356 0x153405281310c11) (w 0x69e04380410d2e 0x69c073812b0c49 0x21e0208697010e 0x49a0d3cbe30215)))) (q (q (q (w 0xc8408541af83ca 0x249c11a82b48373 0x726426868e8387 0x9b416684ad0329) (w 0x18b4090824308ba 0x8ac2e041f98936 0x13cc0cf810a841b 0x86e05d80270c0e)) (q (w 0x36c40f83eb09b9 0x2dc01180210db2 0x67414b85a30136 0x7f435f806b0fa6) (w 0x77c2418489017e 0x12403a41fd8082 0xc7c0c780530636 0x1d6430e83f500b2))) (q (q (w 0x2fc09081fd0eae 0x120c24485eb024a 0x1c743b1404983be 0x16418f8053155a) (w 0x4043488b6b07ea 0x2fc09080490f8e 0x77c24185eb0262 0x177c52685d88093)) (q (w 0x77c2f584890092 0x178c2d84049825e 0xfd40248a4d0c02 0x14e2f58121033a) (w 0x39c227861511c1 0x7e406d84dd01b2 0x180408d85fd0042 0x202c03780b70046)))))))) (q (q (q (q (q (q (q (w 0x17ac0298aff00ba 0x104024847d0242 0x67c2fc402187ea 0x1f2c24085a28047) (w 0x841da802280a7 0x80c31640218092 0x314181406f8042 0x27c0538bc701b6)) (q (w 0x92416186230136 0x18b4090861715fe 0x4a448685de80eb 0x12240e081bf00ea) (w 0x9ac0ef85eb0002 0x1042b2812100de 0x77a037c0210c5a 0x1bc2f080758906))) (q (q (w 0x4a403a861e817f 0x86010806f017e 0x2bfc2e0809f0b55 0x17642518121033a) (w 0x1240f881df0912 0x16ac3b1406f8042 0x4843e3846b15fe 0x1d8c0ce87c680eb)) (q (w 0x4cc03a80a3013e 0x840f884a300de 0x185a037c0490242 0x77c00084890fce) (w 0x67c3e54075813e 0x122443286168147 0x1d405180f503be 0x27da03ac1f10242)))) (q (q (q (w 0x1f1c095807501ea 0x2934037804903e2 0x5bc248890e80eb 0x2fe007827d081e) (w 0x5b405f80790a55 0x3c2078c4c80f3 0x12440b6407980f2 0x3243b2407980f2)) (q (w 0xcdc1588096817f 0x3f40854097824e 0x3260a980dc818b 0x96407ac0490215) (w 0x1d7a093c041004e 0x21940398761079e 0x4be1bb83f31822 0x2a429481c30c35))) (q (q (w 0x4841f9812700ce 0x1dc2544067824a 0x96402481d100ce 0x116a033c041004e) (w 0x964024810b07e6 0x19e020802700ce 0x183a093c3a103ed 0x49459b81210fe2)) (q (w 0x2cdc033413380ce 0x82c25980f482df 0x4720cec0670266 0x7061f980b106b6) (w 0x5fc0ef80850cfd 0x14408d8035005e 0x187416481c10b4a 0x674247890d0c3e))))) (q (q (q (q (w 0x4cc0b787570c36 0x9c09083f300e6 0xbe3d381250082 0xfcc08e8aaf0629) (w 0x2cdc31640858242 0x18b2017c067005e 0x8408540198032 0x18c020802709ee)) (q (w 0x6409083f3009e 0x1741064067805e 0x2cdc00c405d829a 0x2ec0854133805e) (w 0x1dc09982590ea2 0x84042806700ba 0xbc00c8377009e 0x104013812107e6))) (q (q (w 0x8612c810a8033 0x2a2a017c3f315d1 0x1dac016404f881e 0x6fc06880cd074e) (w 0x1d341f9885d04d6 0x6410180a70242 0x177404188c28033 0x46406c89b3065a)) (q (w 0x2dc05083f30242 0x6402a84a30ada 0xfcc1d48b48805b 0x424173855280bb) (w 0x9144d880cd037a 0x1c24251802d012a 0x6409080d5074e 0x5402a80b7000e)))) (q (q (q (w 0xbb42aa8386802b 0x273c387402d87e6 0xfcc00a811c80ab 0x1ca00ac0b70242) (w 0x6400a849b0242 0x19e3de810a802b 0x544277809307d9 0x1d041d485b503be)) (q (w 0x128c078808d00b2 0xa8a041c0190202 0x42a042cad1084a 0x214013809383ae) (w 0x16d42448083070e 0x128c0ef812100b2 0x22c08080a707e6 0x47400c80f1011a))) (q (q (w 0x40405383f30242 0x24c0a440598032 0x45c01385b50912 0x54090805916f6) (w 0x29c1f984a303be 0x47202cc0190202 0x29c251805900a2 0x4841f980190202)) (q (w 0x20e0d381de80b3 0x64053860b0e41 0x1d0419d800e810b 0x22e14480150746) (w 0x22c049c60b0209 0x219402c80190242 0x212045c05907e6 0x2561f9830110ca)))))) (q (q (q (q (q (w 0x2182050c0e50169 0xac1ed828d05be 0x14402180a100ee 0x5409080a7010a) (w 0x6409080928057 0x38c10e404380b2 0x214143800e810b 0x541e08121008a)) (q (w 0x13442d8404587e6 0x103c03c876508c2 0x1dc171837709ee 0x10c0ef804505a2) (w 0x52c01380150242 0x22c04a802b0782 0x140a021c05907e6 0x1d8c30587991512))) (q (q (w 0xf0400a8019035a 0x22c04a802b07e6 0x74a015c04300b2 0xafc00c8015035a) (w 0x126c053812107e6 0x15402c802b0032 0x29c51281188057 0x6409083f30202)) (q (w 0x41200ac02b002a 0x15b40f8849b0262 0x48400c802b002a 0x22dc4aa85a2802b) (w 0xdcc00a83f3025e 0x28ec3e5878100f2 0x2dc09b878100c2 0x661f988650dca)))) (q (q (q (w 0x3a015c073009d 0xfcc1b3803f0fde 0x42c3b28771002a 0x2194529802b0146) (w 0x4dc039837707e6 0x197200cc0190296 0xaaa015c675007e 0x10e3de8015007a)) (q (w 0x10c5b58001069d 0x11600088648087 0x462027c0010f0d 0x1142d840598002) (w 0x16c2022c059013e 0x11602280e501c6 0x11402cc00113ed 0x2dac5ac812b0c3a))) (q (q (w 0x8fc022c1210d1e 0x99c0c7810680c3 0x19dc02181210406 0x11403080150082) (w 0x18407a860080c3 0x11402086770086 0x1bc0854061802a 0x10433b804300c2)) (q (w 0x41a030c015008a 0x5402086770086 0x47401a807f008a 0x11409080510236) (w 0x49430081290bbe 0x20a01ac0610c3a 0xd42d8809f052e 0x10433b804313ee))))) (q (q (q (q (w 0x177c0928601002a 0x18430e80450252 0x187409286010002 0xd2c06b403580c2) (w 0x16c2021c0350736 0x283a022c037011a 0x112030c13d0412 0x1d343a082cf1692)) (q (w 0x1bac1c786cb07e6 0x10c1c4813d00c2 0x1af40a286ec8087 0xcdc0ec86e6808b) (w 0x1af40218035102e 0x31c30e40618f4e 0xd436b86a7180a 0xfcc4aa86e70616))) (q (q (w 0x1be3d386bd00c2 0x19ec01f8031077d 0x2554373830b00de 0x104332803509ee) (w 0x1841f987a70d7a 0x1e9c5f1870f0216 0x101c085403183be 0xd440b181b10b6e)) (q (w 0x10dc1d782af05aa 0x7b406183ef0736 0x77c01a86e1073a 0x180401886eb1656) (w 0x18602086650086 0x16c417e85a90d79 0x4642ef80e501ce 0xfcc1bf80190272)))) (q (q (q (w 0x18404d809d0d96 0x104332861d0e1e 0x180401886eb073a 0x59437540618086) (w 0xd402186010062 0xc41e886d68063 0x155c10c403180c2 0x1d0c2738b1c8087)) (q (w 0x28b40ef406187e6 0x794458881f00df 0xfcc58e80610a3e 0x1042f981f10712) (w 0x13e40c18b1c80f3 0xfcc2fd80790bde 0x1fac12e84ca80f3 0x27442fc407f87e6))) (q (q (w 0x1fc03c851b07ea 0x184009851f0e7a 0xe241f98b1d0e86 0x17bc27c819080c3) (w 0x4c1c4844a80f3 0x17ec03c83f3163a 0x1861f985fd00c2 0x8e03083f50045)) (q (w 0x8c1c8844b01b5 0x4c1f98389163a 0x1860ae80268047 0x1a2a03cc42f03a1) (w 0x1fe1f986d1041e 0x1862042c42f0215 0xc140cd408b8c4e 0x22a046c54908da))))))) (q (q (q (q (q (q (w 0xbc40aa86d306aa 0xfcc00881ab0046 0x2a8c03e854c8117 0x175c29686d3072e) (w 0x1b1c0d5808b00fe 0x8c1f9801105b6 0x13b203ec0410026 0xf242af407f8446)) (q (w 0xb2412386230b22 0x1da427884490dd6 0xfcc3c283f50882 0x1da455f801300fa) (w 0x1f401183f309e2 0xf442af86228117 0x175c1cd86f90792 0x7cc0cc40938dba))) (q (q (w 0x1bc53440958126 0xfd4296834d01c2 0x24c04a8199041e 0x44401180130116) (w 0x189c311406f8116 0x554045c08706aa 0x8c278876905e2 0x24e1f980890356)) (q (w 0x8c36e85d70115 0xd34044408b8356 0x83c0cc409587e6 0x22c0d580950a76) (w 0x4c03e806f0126 0x1f60cf86c280df 0x15bc046408b87ea 0x84c1fa81d503e6)))) (q (q (q (w 0x8e4362408d87ea 0x44046819f0cea 0x77a049c3f507e6 0x2e7a04ac3f317e2) (w 0x234043834d02aa 0x6640498089012a 0xfcc037808b07ea 0x14f4074406f8026)) (q (w 0x13c408581f30396 0x24e0988198811b 0x1e54085406f80de 0x1bc1f98114812b) (w 0x56c19b8a688137 0x83c3f180a90a82 0x1cbc011809507ea 0x27e1f9806f01b6))) (q (q (w 0xe6c37c83c90951 0x8c36e86950bae 0xd340f140a18026 0x28e2b7872b0526) (w 0x2d60f680a9813a 0x27c050809b0a82 0xfcc03780db0026 0x1bc06d872f00ce)) (q (w 0xfd4109409b87e6 0x1bc0f68a50813f 0xfcc05480da8143 0x22c1fa80a114a2) (w 0x27c04d806f0026 0x28b4378408b8136 0x1be41a680e103be 0x1b204dc6dd0bae))))) (q (q (q (q (w 0x234336834d01c2 0x21fa036c3f301b6 0x83c03683e70772 0x1982036c3f301b6) (w 0xfd404d806d0152 0x36c39780130046 0x1b6037894d07e6 0x27403e894d0145)) (q (w 0x4c03683f514a2 0x1b61f9806f01b6 0x1f639783630215 0x83c155858f0735) (w 0x36c397802300fa 0x1b4037894d07e6 0x1be2036c06d013e 0x1f634a85d7007a))) (q (q (w 0xff432b408d8dba 0x36c2eb80b50137 0x2d4330409f87e6 0x1b40468013013e) (w 0x8c03780db0116 0xf40b9408d87e6 0x28609c81c2813f 0xe6c04f82ef1616)) (q (w 0x8c037808b00da 0x1f2046c08d07e6 0x175c04d407d87e6 0x22c1f9806f0046) (w 0x8c03e80b500da 0xfcc03780db0026 0x2e6203ec06d0116 0xfd40a1409b87ea)))) (q (q (q (w 0xe6c1e7809b007a 0x22c1f9802300fa 0x2d2036c08d00da 0x198436e80db0026) (w 0x1b5a03ec3f300de 0x234036807d0bd6 0x1f6056810a80db 0x188c34a81c30129)) (q (w 0x1bc06d81210e5e 0x4c4092804907e6 0x7b400e408b80da 0x124013808b013a) (w 0x4c03780db0e5e 0x38200ec3f300da 0xcdc036c603069a 0x17e42f980290046))) (q (q (w 0x16f400e801307ea 0x17f42f980290046 0xfd42fc406f803a 0x4c0be806c8117) (w 0x17ec30384f10a46 0x741f9806f007a 0x1b600e808b05d6 0x8c2fe821b0bad)) (q (w 0x1b4304806f0082 0x1b600e808b003a 0x17a2037c02312cd 0xe6c1e483d10abe) (w 0xa400980230bfa 0x1822014c01d0be6 0xa600e802900de 0xa2037c1790bf1)))))) (q (q (q (q (q (w 0x24f2014c01d03e2 0x1ba01ec1b7007a 0x1804014803d07ea 0x17ec30384f100da) (w 0x2b8a00ec3f3003a 0x102c0fd8b411212 0xa600e83f30896 0xb0428281a112f9)) (q (w 0x7a40dd403d83f6 0xcb419e81971486 0xb042b2802306de 0xf406d406d803a) (w 0x1c8a01ec01d07e6 0x2d041a9406f8c0a 0x132426f8929087e 0xb0401183f300de))) (q (q (w 0xfcc0b3806f803a 0x2cc0d2810b0046 0x22e009801d0052 0x1b64182817f0571) (w 0x198419b8263160e 0xa40458c5d0d1a 0x22e009801d0046 0x2e644c8809d00d9)) (q (w 0xa400e803d0166 0xa61fa80130116 0x2cc0c2403d8126 0xf401384f9003a) (w 0xfcc01480f70026 0x262014c0290092 0xf600e8013021a 0x8c1cd8b371615)))) (q (q (q (w 0xf6014803d003a 0x12600980b30349 0x36a036c43b0399 0x10402483f300c2) (w 0x75400e8029007a 0x4c014801d00da 0x1bc2de402987ea 0x4c2fe81f10046)) (q (w 0x5f430140238052 0x17bc27c806d0092 0xfcc2fd80230082 0x741fa85f90026) (w 0x10e42e740138052 0x8e3dd810a803b 0x199a000c0010025 0x4e32e860d06b2))) (q (q (w 0xa62a7822102f5 0xf645b831d0d85 0x372024c15d01b5 0x3da030c0eb0ae6) (w 0x44aa406d82ba 0x22e000890480df 0x7fa046c1b50d1d 0x25c1e2409395e6)) (q (w 0x448640958616 0x2562408094812f 0x25204dc0010ae1 0xf4378407f80fe) (w 0x61c03f403d863a 0x1e600a8078812b 0x1b1204ec2070215 0x44c112409f9882))))) (q (q (q (q (w 0x2a63ba86748147 0x1b2059c00105a5 0x17ac01a406d802a 0x2ee2cf849c816b) (w 0x19b2061c5eb0061 0x1d5413540c78322 0x34a066c43b040a 0x17ac02140d18002)) (q (w 0x82069c0970062 0x35e3de80d5896e 0x2ec1d58417140d 0x35a05dc0010ae2) (w 0x34c04b80bb0f4e 0x35608980d48177 0xae020802b0a89 0x35e36c87830c3d))) (q (q (w 0x2cdc3a4867d0de6 0x1e9c06a80a30056 0x2ec04b803101a6 0x1982015c00112aa) (w 0x1982051c66d08f2 0x264403e40bb8322 0x26407e407d8082 0xac04b804100fa)) (q (w 0x10405d407d8f4e 0x26459b80fc8133 0x1e9c04b89910026 0x104015807d0cda) (w 0x42c06680fc80fb 0x25c4c880ad00fa 0x1f602087a70056 0x197433380170145)))) (q (q (q (w 0x1f400089550082 0x1f63d3802b012e 0x10a04cc0c30215 0x5a021c0970fa6) (w 0x185a00bc043012e 0x172c3d381df0312 0x85c36f40438c4a 0x1e9c41484510d8a)) (q (w 0xac09f81390086 0x10e04b8031002e 0x1ba43d382f50d7d 0x4fc09c80430bc2) (w 0x47200bc02b002e 0x408f402b8002 0x28e00081188087 0x2a92056c0010235))) (q (q (w 0x459440bb8002 0x3360008ad08187 0x2db2069c00116ed 0x44b640d58002) (w 0x38e000886481c3 0x2dea074c0010a39 0x42dd40eb8002 0x3d600089f081e3)) (q (w 0x1c6207ec0010845 0x450b41058002 0x4360008a008213 0x256a088c00102c1) (w 0x402b41158002 0x45e000816a80af 0x5a000c001059d 0x5407b401780de))))))))) (q (q (q (q (q (q (q (w 0x3dc27c806681ef 0x5e00b8097016a 0x48405189430159 0x25c3324067802a) (w 0x198208cc0170082 0x4643d3865d078e 0x9c03e81390c1a 0x5e02080170caa)) (q (w 0x5c1db407d8372 0x46e09d80bc8233 0x19d204fc09f0d7d 0x11fc347411d8ac2) (w 0x2f04083411f8d22 0x1272092c09709ee 0x4a609280970b86 0x19ea011c0970045))) (q (q (w 0x8e01180970e4e 0x19f40ef81871021 0x131a095c0170cde 0x4be11482210282) (w 0x49409587a70cea 0x77c33e80170cde 0x119c3d3811c8257 0x25c33d812b0d06)) (q (w 0x77c33e80170cde 0x13418781a2823b 0x8a038c18100e2 0x8e08e80f709f2) (w 0x47612c8097020d 0x47608e80970f79 0x164c29c80cf0165 0x42c3b7803f024e)))) (q (q (q (w 0x71c1d584b30046 0x1e9c04b87d30252 0x2ce00b8125023a 0xfc06d80770b25) (w 0x1b6201fc1c709f2 0x1b9c25f86bf10ea 0x1e9c059803f0daa 0x101409284b30046)) (q (w 0x25c0ef811d0252 0x47425987d300da 0x44c083403f812e 0x42a036c097007e) (w 0x1a32059c0150ede 0x1a5c3d387730b02 0x47c0598017007e 0xfc08981c7002e))) (q (q (w 0x1fc36240b3812e 0xfc01186370f4e 0x2cc0c3811d09fa 0x8c0c3894903be) (w 0x35a067c1df0166 0x36c3d386bf0032 0x5dc41b83b709f2 0x5c06786f30dce)) (q (w 0xfc0898023038e 0x25c0ef87d30166 0x3dc27c806c8047 0x1c42f340238046) (w 0x1bc011403f8dda 0x8c00b812c8047 0x1c600b81c880db 0x274c06587670ffd))))) (q (q (q (q (w 0x2ce0118027002e 0x32e5248ae70b25 0x138a055c0ab0451 0x1a5a067c201048a) (w 0x640094047808e 0x1e9c011866d00da 0x28b442a8b328027 0x24c335807b030e)) (q (w 0x195c3d381df1662 0x1b60118667002e 0x1e9c0ef8af300f9 0x1f60ef86d500f7) (w 0x28b419b85091665 0x27042988a8f0152 0x77c03d818700fa 0x18d404a407b8f4e))) (q (q (w 0x143427783ed0d02 0x1e9c0ef801700f6 0x2f845fd81ea80f7 0x1a3410b861100ae) (w 0x1e9c344809700e2 0x1c603681df002e 0x2484016841f0205 0x1f44276407d8172)) (q (w 0x24e3d380170cea 0x100a04ac0ff0869 0xc2c04a80a981e6 0x2bcc03e81170126) (w 0x1f60c380b90f4e 0x1c204ac0170155 0x1b40ef807b00fa 0x1ec25983b680e3)))) (q (q (q (w 0x5c038801109ea 0x1c63d381df15e6 0x145203dc7b50215 0x52c2cc871f01b2) (w 0x1ac348883715f6 0xc1c179407d8172 0x2ae35f8af31052 0x2ac0a5871f0859)) (q (w 0x2e4016829300fa 0x19f400b869103be 0x1c44d687a700d6 0x13d408c406d80da) (w 0x26b43d38af30022 0x1b603881df00da 0x1a0a038c24f116d 0x4bc336407d8b12))) (q (q (w 0x1e9c06040ab9292 0x79c09a806481af 0x16c0af85f30d1a 0x273c3478389073a) (w 0x1a2432b8695066e 0x1e9c01180170cde 0x2cc40ff866a80b7 0x3fe3d38af30046)) (q (w 0x7fc414814b0125 0x61c3d38af30d86 0x1b40ef805b01fe 0x1fe31a807e81ff) (w 0x3fc18581ff0d02 0x2bcc036805b030e 0x19fa02dc7a703be 0x19402b8be117f6)))))) (q (q (q (q (q (w 0x273c347868d00cb 0x5c33786890cae 0x4a07fc7a70046 0x1e9c011865d025e) (w 0x1b40ef80ff00b6 0x31042af86c48027 0x61c3d386750126 0x51c4a484ea8207)) (q (w 0x2540a582d7009a 0x273c03b8103025e 0x16c07f81870026 0x1b43d381df002e) (w 0x1a24032866e8027 0x8c00b86570f4e 0x16c04b868e80b7 0x5c346801703be))) (q (q (w 0x19743bc833680b7 0x19600987a70046 0x27c22487a70139 0x2bcc03686750882) (w 0x21ec34040958f4e 0x19404a830b0022 0x2760ef801300b6 0xc2c0c3887b00fd)) (q (w 0x16c03280950022 0x19604e81df0026 0x8c32a80ab0cb9 0x16c0c3806d0f4e) (w 0xe6a03fc06503be 0x40c06783c9164a 0x1a6c62086c50126 0x4c03687a70cea)))) (q (q (q (w 0x1940ef805b030e 0x4bc03e409380fe 0x256620874280fb 0x1f409780a5066e) (w 0x16c032807f0126 0x1fe03681df0026 0x134015813b05ad 0xdac04a82f30096)) (q (w 0x4bc1858187002e 0x24c25980d700fa 0x4c008805b00ca 0x1b40ef87a715e6) (w 0x4e049833700fe 0x52c5f083070cfd 0x1b9c16482470c3e 0x8c33389cf0db2))) (q (q (w 0x1e9c35f867d002e 0x1e9c57981da8057 0x4c0ef802b0e6e 0x20a41838192809b) (w 0x12cc3d38af30d7e 0x77c0158011009a 0x38c2d140118026 0xb24123861f020a)) (q (w 0x4436c80970dce 0x1e9c35f806b0cfa 0x4601180130cce 0x61c346824f1589) (w 0x45c066815301ba 0x36402580371216 0x48400b80eb0212 0x2cc2988023004e))))) (q (q (q (q (w 0x4407b87a715e6 0x3c4071800e8027 0x124403080de8057 0x2bcc07b80170026) (w 0x12c07580d90f4e 0x48401180270212 0x85401a40138022 0x3340a9801301f6)) (q (w 0x4240258037001e 0x77c579810101d6 0xac3d380170166 0x44013812101d2) (w 0x251c0e940138046 0x126c06a87ff01ca 0x9c09080170946 0x4e00980230022))) (q (q (w 0x187c08481230c05 0x3a42d1802b00a2 0x168a015c06b0242 0x3ac0848037128e) (w 0x1a44035802b15e2 0x9c09080170026 0x3a009c0230022 0x424069802b806e)) (q (w 0x15a01ac20101d6 0xd40f881010262 0x38201ac12101d2 0x126c3ff80e50402) (w 0x48400b80350946 0x440098023004e 0x2c02980be8027 0x4c003800d0f4e)))) (q (q (q (w 0x1acc00880f709e2 0x12c06440358026 0x77c084811103c2 0x340058201014a) (w 0xdc09885f6806f 0x1e9c0058053006a 0x9c3558007001a 0x5c34381210046)) (q (w 0x1982008c0130022 0x1bc0084013818e 0x4200bc2330023 0x3bc00840238476) (w 0xde0738010806b 0x42025c0ed0021 0x6a4008404d846e 0x13e027801080af))) (q (q (w 0x4202dc7970021 0x1004008406187ee 0x1b652b801080cb 0x4203ecad70021) (w 0x2e3c008407f8f02 0x25620880108127 0x4204ec0f50021 0x2c3c008409f9452)) (q (w 0x2ce2b680108157 0x42050c0a10021 0xa9400840bf89b2 0x32607e8010818f) (w 0x42066c58b0021 0x13fc00840cf8a9a 0x3562c2801081a7 0x42044c0890021))))))) (q (q (q (q (q (q (w 0x1a400840d78a42 0x3663f8801080d3 0x4206ec10d0021 0x6c00840df944a) (w 0x3860c680108037 0x42043c0870021 0xaac0854011804a 0x199400e866c804b)) (q (w 0x5c50640e38cce 0x39636a81de802f 0xc2073c49502b1 0x107406640e9836a) (w 0xcdc516838903ca 0x8e011814e819b 0x3da075cbe302e1 0x14400740ed8122))) (q (q (w 0x1c434440ef815a 0xb6153802c80e3 0x1ae436680cd0d15 0x3c609b80dc819b) (w 0x10a07ac0970045 0x3c09d8051017a 0x1c434840bd81de 0x199c1ea866480e3)) (q (w 0x13dc32b860d0cda 0x36c00c809703a2 0x46c056401981ea 0x62028c0510086) (w 0x5b406940198122 0x42c27b80e28123 0x77c07a855717c2 0x168a00cc0970032)))) (q (q (q (w 0x1d7c3b087cb08f2 0x6e00d869081a7 0x16642d980390125 0x25c0d986ca8073) (w 0xf7436986b90d9a 0xf7201cc4f50072 0x7740f28a2d00d2 0xe402b806b015e)) (q (w 0xda40668bfe8073 0xbec28c809702be 0x55c20d80bb003e 0x77c01c8003000a) (w 0x74427a801901ea 0x30c0168574803f 0x42c58584f51546 0xd401b804b00c6))) (q (q (w 0x1e9c07a8019003e 0x7e07680198316 0x7c01cc0750169 0x2cc31d40198032) (w 0x1a440388695066e 0x64087401f8d12 0x143418580a880af 0x6404280b90216)) (q (w 0x18c03d806300ae 0x742035c7a70032 0x6bc06340718f6a 0x18c0ef8187010a) (w 0x15c01a804b001e 0x1c400c806b0d26 0x1e202bc18b0032 0x15c01c80570032))))) (q (q (q (q (w 0xe624689148033 0xb200cc06f0031 0x312016c0b70096 0x86407c40579772) (w 0x18e020813f015a 0x18c0628195002d 0x77c5f185570082 0x10402b8019012e)) (q (w 0x77c5f1855706d2 0x17a00bc019012e 0x2c403f8043027e 0x5a400c80170012) (w 0x77c04b855717c6 0x242004c0190082 0xe0048003012e 0xc0258035001d))) (q (q (w 0x5e09f80728013 0xe004802d0005 0x36c27a809701d5 0x6402081df0006) (w 0x39a004c7f50007 0x64020800906d2 0x293400140098006 0xc2ab80988007)) (q (w 0x2402080db09ea 0xfc37940038032 0x2aa004cbe30d8a 0x1f42d887611592) (w 0x12c01a805b013e 0xb651680108033 0xfe3358b311001 0x15e20288950d19)))) (q (q (q (w 0x1a2403b81750b25 0x11c3b98003002a 0x5434480030022 0x1c3c046404780de) (w 0x77c023879d012e 0x16e2a485f2808f 0x1440338005017d 0xc080849b006e)) (q (w 0x16c0378772806f 0x11c06d8097006e 0x6c03e80ac808f 0x11c07080688037) (w 0xaa404a80ca80a3 0x16e00181a10756 0x16c04380570111 0xc34880970d1e))) (q (q (w 0x1bc02880470d12 0x1440e829c80a3 0x2e4034806503ba 0x1a2a002c1a101ae) (w 0x25c29680050422 0x77c3e280510d2a 0xb2002c003008e 0x77c0028003002a)) (q (w 0x1dc014402d8f92 0x440c380150756 0x28b2014c1df0006 0x8bc1144047802a) (w 0x198c336801309f6 0x2bcc0f481ef0c52 0x4400a836703be 0x6cc30040138006)))))) (q (q (q (q (q (w 0x77c02380130c12 0xa4001801109fa 0x543198005012e 0x77c00280030022) (w 0x17bc0db815c8027 0x13e436a402990f2 0xa6014865d038a 0xa4579845f011d)) (q (w 0x2bcc04b803701ea 0x4c06d81df000a 0x87a014c02d0027 0xa43988037145a) (w 0x2bcc04b80130f92 0x324037800503be 0x136a002c7a70006 0x1c3a009c00300ee))) (q (q (w 0x1340094029812e 0x352009c09b092a 0x5c414402d8006 0xd402583bf01a6) (w 0x1bc04d8495005a 0x12400980a11616 0x25c01884870082 0x4e01481df000a)) (q (w 0x9640ef80e90009 0x4e04b80290026 0x1bc24a8b31077d 0x183433083d10136) (w 0x1400bc0410142 0x1c3c0ae40138026 0x9c07b8097016a 0x1600280410026)))) (q (q (q (w 0x61c022883f0011 0xef41ea860c8013 0x2600484f90cee 0x4ec02c809d0035) (w 0x1a4434b846f0ba6 0x4e00281df0d1e 0xea406880190145 0x6e0028023014e)) (q (w 0x13e403680f90159 0x14027805901ca 0x19dc00e83bc805b 0x36c01680e509f2) (w 0x4c0c380290036 0x6e0ef80970046 0xec019847505d1 0x6414880bf0086))) (q (q (w 0xea406881150b4e 0x8c0028003014e 0x6400480da8033 0x77c01488290652) (w 0x4d41ef813b0026 0x25c01180050036 0x4402440098f4e 0x25c3e980090cce)) (q (w 0xeda004c0290006 0x1e9c00f40198e62 0x3c4127401b8012 0x36c1c7831d03ea) (w 0x6e00486950036 0x1e9c0608259007d 0xa400181df0022 0x1cc404140118012))))) (q (q (q (q (w 0x6c0088018803b 0x2404b87d30052 0x4400e401983be 0x6404d84950026) (w 0x1bc0148009012e 0x16406f80bc8013 0x13c00a80dd0946 0x9400280090242)) (q (w 0x9c27c8097016a 0x3a004c00901ee 0x33c01a804b02ae 0xc00480a500ca) (w 0x25cc0024003800a 0x1409e8003009a 0xac00040098006 0x16409e804f08d2))) (q (q (w 0xa007c003000a 0x3c06d803d01b2 0x2c2c002813d0082 0x3e00180a10012) (w 0x2bcc00b80550041 0x401a805f00ba 0xc467800f03be 0x13e40404001800a)) (q (w 0x77c57982ab0216 0x3c05080091616 0xc020800101b6 0x25c0124001812e) (w 0x9c27c81df15e6 0x400180f70082 0x63d3806f0012 0x1c00040038502)))) (q (q (q (w 0x1e13f8000800b 0x2004c27b0001 0x34000400b8016 0x1a7c079802e801b) (w 0x73c030400f81ee 0x46245865b0d3e 0x2c000800f0b45 0x14c0ae800d000a)) (q (w 0x14005869b0052 0x14c0088001001a 0x400380030052 0x3e005800d000a) (w 0x16e2008c0610cb5 0x4e000800f0116 0x427c84f50021 0xe2003c003000e))) (q (q (w 0x1400780070ad6 0x42c00080090006 0x1a9c34d84850026 0x26000800f0116) (w 0x2434f85b301cd 0x3400180050002 0x25c35340038016 0x1c0858001090e)) (w 0xef80290006 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h48 h79 h86 h87 h90 h95 h109 h112 h115 h123 h125 h128 h143
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u63 := Z3230
  have u127 := Z3231
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3432 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2577738 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1430,(R (R u48 Z2459 48) u176 176),Z3935⟩,⟨(R u65 Z437 65),(R u98 (R u65 Z1695 65) 98),(R u63 Z2814 63),Z4063⟩,⟨Z718,Z2009,Z3075,Z718⟩,⟨Z1184,(R Z2219 u123 123),(R u63 (R u48 Z3272 48) 63),Z1184⟩⟩,⟨⟨(R u65 Z128 65),Z1500,(R u115 Z2632 115),Z3958⟩,⟨Z542,(R u115 Z1789 115),(R Z2884 u184 184),(R Z4083 u109 109)⟩,⟨Z777,Z2053,(R (R Z3122 u123 123) u128 128),Z777⟩,⟨(R u90 Z1265 90),Z2252,Z3633,(R u90 Z1265 90)⟩⟩,⟨⟨(R u65 Z239 65),(R u90 Z1539 90),Z2690,(R Z4021 u87 87)⟩,⟨Z584,(R u98 Z1839 98),(R Z2938 u185 185),Z4111⟩,⟨Z814,(R Z2112 u109 109),(R Z3199 u190 190),Z814⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z2297 u173 173),Z3854,(R u90 (R u82 Z1332 82) 90)⟩⟩,⟨⟨Z353,Z1644,(R Z2751 u125 125),(R Z4040 u109 109)⟩,⟨Z638,(R u98 Z1943 98),Z2997,Z4143⟩,⟨(R u18 Z985 18),(R u98 Z2161 98),(R u63 Z3239 63),(R u18 Z985 18)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2379 u109 109) u112 112),Z3914,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1439,(R Z2512 u51 51),Z3939⟩,⟨(R u65 Z447 65),(R u98 Z1732 98),(R u63 Z2826 63),Z4067⟩,⟨Z723,(R u48 Z2016 48),Z3091,Z723⟩,⟨Z1192,Z2223,Z3325,Z1192⟩⟩,⟨⟨Z176,Z1509,(R (R u115 Z2641 115) u123 123),Z3983⟩,⟨Z546,Z1794,Z2897,Z4095⟩,⟨(R u48 Z792 48),(R Z2061 u112 112),(R u63 Z3127 63),(R u48 Z792 48)⟩,⟨Z1273,Z2259,Z3644,Z1273⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u63 Z1557 63),(R Z2721 u181 181),(R Z4026 u87 87)⟩,⟨Z601,Z1866,(R (R Z2959 u123 123) u125 125),Z4116⟩,⟨(R Z829 u112 112),(R u34 Z2119 34),Z3221,(R Z829 u112 112)⟩,⟨Z1345,Z2329,Z3895,Z1345⟩⟩,⟨⟨Z387,(R (R Z1654 u95 95) u128 128),Z2762,Z4047⟩,⟨Z650,Z1955,(R u90 Z3007 90),Z4159⟩,⟨Z1069,Z2172,(R u63 Z3245 63),Z1069⟩,⟨Z1400,(R u63 (R u48 Z2390 48) 63),Z3918,Z1400⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1471 u157 157),(R u34 (R u18 Z2557 18) 34),Z3946⟩,⟨Z455,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u127 (R u115 Z2843 115) 127),Z4075⟩,⟨(R u79 Z763 79),(R u48 Z2025 48),(R Z3096 u188 188),(R u79 Z763 79)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u87 87),(R u48 Z2230 48),Z3489,(R (R (R Z1229 u84 84) u86 86) u87 87)⟩⟩,⟨⟨(R u1 Z211 1),Z1516,(R (R u115 Z2646 115) u123 123),Z4009⟩,⟨(R u79 Z551 79),(R u34 Z1813 34),(R Z2907 u128 128),Z4099⟩,⟨(R u48 Z796 48),Z2070,(R u63 Z3137 63),(R u48 Z796 48)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z2271 u112 112),Z3756,(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨(R u79 Z328 79),(R u63 Z1568 63),Z2727,(R Z4032 u87 87)⟩,⟨Z614,(R Z1900 u109 109),(R (R Z2964 u123 123) u125 125),Z4122⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u34 Z2134 34),(R (R Z3227 u125 125) u128 128),(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨(R Z1366 u155 155),(R u48 Z2333 48),Z3902,(R Z1366 u155 155)⟩⟩,⟨⟨Z400,Z1659,Z2787,Z4051⟩,⟨(R Z669 u109 109),(R Z1982 u167 167),(R u63 Z3024 63),Z4163⟩,⟨(R u18 Z1094 18),(R Z2195 u171 171),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u18 Z1094 18)⟩,⟨Z1412,(R u127 Z2425 127),Z3924,Z1412⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1495 u95 95) u125 125),(R u115 Z2623 115),Z3950⟩,⟨(R Z507 u66 66),(R Z1770 u51 51),Z2869,Z4079⟩,⟨(R (R u79 Z773 79) u95 95),Z2040,Z3117,(R (R u79 Z773 79) u95 95)⟩,⟨Z1248,(R u48 Z2240 48),Z3553,Z1248⟩⟩,⟨⟨(R u65 Z232 65),(R u90 Z1532 90),(R Z2671 u51 51),(R Z4017 u87 87)⟩,⟨(R u79 Z557 79),(R u98 Z1829 98),Z2912,Z4103⟩,⟨(R u79 Z806 79),Z2093,Z3177,(R u79 Z806 79)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z2282,Z3800,(R u90 (R u82 Z1325 82) 90)⟩⟩,⟨⟨(R u79 Z335 79),(R Z1628 u160 160),Z2739,Z4036⟩,⟨Z618,(R u98 Z1932 98),(R Z2989 u26 26),(R Z4129 u109 109)⟩,⟨(R (R (R Z964 u81 81) u84 84) u87 87),(R u98 Z2152 98),(R u63 Z3234 63),(R (R (R Z964 u81 81) u84 84) u87 87)⟩,⟨(R Z1388 u95 95),Z2375,Z3906,(R Z1388 u95 95)⟩⟩,⟨⟨(R u1 Z417 1),(R u34 (R u1 Z1669 1) 34),(R (R Z2804 u86 86) u114 114),(R Z4055 u109 109)⟩,⟨Z704,Z2005,(R u63 Z3037 63),Z4167⟩,⟨(R Z1153 u151 151),Z2201,(R u63 Z3268 63),(R Z1153 u151 151)⟩,⟨(R u90 Z1423 90),(R u48 Z2453 48),Z3928,(R u90 Z1423 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u90 Z1432 90),(R (R u48 Z2460 48) u176 176),Z3936⟩,⟨(R u65 Z440 65),(R u34 (R Z1729 u2 2) 34),(R u63 Z2815 63),Z4064⟩,⟨Z719,Z2010,Z3079,Z719⟩,⟨Z1187,(R Z2220 u123 123),(R u63 Z3273 63),Z1187⟩⟩,⟨⟨(R u65 Z129 65),Z1502,(R u115 Z2633 115),Z3959⟩,⟨(R u79 Z543 79),Z1790,Z2886,(R Z4084 u109 109)⟩,⟨Z789,Z2056,(R Z3123 u128 128),Z789⟩,⟨(R u90 Z1267 90),Z2253,Z3635,(R u90 Z1267 90)⟩⟩,⟨⟨Z275,Z1542,(R (R Z2699 u84 84) u114 114),(R Z4022 u87 87)⟩,⟨(R Z590 u140 140),(R u98 Z1840 98),Z2946,Z4112⟩,⟨Z815,(R Z2115 u109 109),(R Z3200 u190 190),Z815⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z2299 u173 173),Z3857,(R u90 (R u82 Z1334 82) 90)⟩⟩,⟨⟨Z382,Z1646,(R Z2752 u125 125),Z4042⟩,⟨(R u79 Z645 79),(R u98 Z1948 98),(R u90 Z2998 90),Z4145⟩,⟨(R u18 Z986 18),(R u98 Z2163 98),(R u63 Z3240 63),(R u18 Z986 18)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2382,Z3915,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1447,(R u115 Z2525 115),(R Z3943 u87 87)⟩,⟨(R u65 Z449 65),(R u98 Z1735 98),(R u127 Z2834 127),Z4068⟩,⟨(R u79 Z752 79),(R u48 Z2019 48),(R Z3092 u188 188),(R u79 Z752 79)⟩,⟨Z1199,(R u48 Z2224 48),Z3327,Z1199⟩⟩,⟨⟨Z185,Z1510,(R (R u115 Z2642 115) u123 123),Z3987⟩,⟨Z547,Z1799,Z2898,Z4096⟩,⟨(R u48 Z793 48),(R Z2062 u112 112),(R u63 Z3128 63),(R u48 Z793 48)⟩,⟨Z1274,Z2265,Z3649,Z1274⟩⟩,⟨⟨Z300,(R u63 Z1560 63),(R Z2722 u181 181),(R Z4029 u87 87)⟩,⟨Z607,Z1881,(R (R Z2960 u123 123) u125 125),Z4119⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2122 34),(R (R Z3224 u125 125) u128 128),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1350,(R u48 Z2330 48),Z3896,Z1350⟩⟩,⟨⟨Z388,(R (R Z1655 u95 95) u128 128),Z2776,Z4048⟩,⟨Z652,Z1958,(R u90 Z3010 90),Z4160⟩,⟨(R (R (R Z1070 u81 81) u86 86) u87 87),Z2178,(R u63 Z3246 63),(R (R (R Z1070 u81 81) u86 86) u87 87)⟩,⟨Z1401,(R u63 Z2394 63),Z3920,Z1401⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1479,(R u34 (R u18 Z2560 18) 34),Z3947⟩,⟨Z486,Z1746,(R u127 Z2846 127),Z4076⟩,⟨(R u79 Z765 79),(R u48 Z2026 48),Z3111,(R u79 Z765 79)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u87 87),Z2233,Z3495,(R (R (R Z1230 u84 84) u86 86) u87 87)⟩⟩,⟨⟨(R u65 Z221 65),(R u90 Z1527 90),Z2647,Z4011⟩,⟨Z554,(R u98 Z1826 98),(R Z2909 u128 128),Z4100⟩,⟨(R u48 Z797 48),Z2076,(R u63 Z3138 63),(R u48 Z797 48)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z2272 u112 112),Z3773,(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨Z330,(R u63 Z1571 63),Z2730,(R Z4033 u87 87)⟩,⟨Z615,(R Z1904 u109 109),Z2965,Z4123⟩,⟨Z917,(R u98 Z2145 98),(R Z3229 u128 128),Z917⟩,⟨(R Z1367 u155 155),Z2339,Z3903,(R Z1367 u155 155)⟩⟩,⟨⟨Z401,(R u34 (R u1 Z1663 1) 34),Z2793,Z4052⟩,⟨Z701,(R Z1983 u167 167),(R u63 Z3025 63),Z4164⟩,⟨Z1133,Z2197,(R u63 Z3265 63),Z1133⟩,⟨Z1413,(R u127 (R u79 Z2427 79) 127),Z3925,Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1496 u95 95) u125 125),(R u115 Z2624 115),(R Z3951 u109 109)⟩,⟨Z512,(R u115 Z1778 115),(R Z2880 u184 184),Z4080⟩,⟨(R (R u79 Z774 79) u95 95),Z2041,(R (R Z3118 u123 123) u128 128),(R (R u79 Z774 79) u95 95)⟩,⟨(R Z1259 u26 26),(R u48 Z2241 48),Z3582,(R Z1259 u26 26)⟩⟩,⟨⟨(R u65 Z233 65),(R u90 Z1533 90),(R u115 Z2678 115),(R Z4018 u87 87)⟩,⟨Z558,(R u98 Z1836 98),(R Z2933 u185 185),(R Z4104 u109 109)⟩,⟨(R u79 Z808 79),Z2094,Z3183,(R u79 Z808 79)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z2283,Z3813,(R u90 (R u82 Z1328 82) 90)⟩⟩,⟨⟨(R u79 Z341 79),(R Z1629 u160 160),(R Z2747 u125 125),Z4037⟩,⟨Z624,(R u98 Z1936 98),Z2992,(R Z4130 u109 109)⟩,⟨(R u18 Z972 18),(R u98 Z2154 98),(R u63 Z3236 63),(R u18 Z972 18)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2376 u109 109) u112 112),Z3907,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 (R u65 Z1689 65) 98),(R (R Z2805 u86 86) u114 114),Z4060⟩,⟨Z705,Z2006,(R Z3042 u51 51),Z705⟩,⟨(R Z1154 u151 151),Z2205,(R u63 Z3269 63),(R Z1154 u151 151)⟩,⟨(R u90 Z1424 90),(R (R u48 Z2456 48) u176 176),Z3929,(R u90 Z1424 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u90 Z1433 90),Z2488,Z3937⟩,⟨(R u65 Z443 65),(R u98 Z1730 98),(R u63 Z2820 63),Z4065⟩,⟨Z720,Z2011,Z3085,Z720⟩,⟨Z1190,(R Z2221 u123 123),(R u63 (R u48 Z3274 48) 63),Z1190⟩⟩,⟨⟨(R u65 Z130 65),Z1503,(R u115 Z2636 115),Z3960⟩,⟨(R u79 Z544 79),(R u115 Z1791 115),Z2889,Z4093⟩,⟨(R u48 Z790 48),(R Z2058 u112 112),(R u63 Z3125 63),(R u48 Z790 48)⟩,⟨(R u90 Z1268 90),Z2257,Z3639,(R u90 Z1268 90)⟩⟩,⟨⟨Z288,(R u90 Z1545 90),Z2700,(R Z4023 u87 87)⟩,⟨Z598,(R u98 Z1841 98),Z2947,Z4113⟩,⟨Z817,(R Z2116 u109 109),(R Z3201 u190 190),Z817⟩,⟨(R u90 Z1337 90),(R Z2300 u173 173),Z3866,(R u90 Z1337 90)⟩⟩,⟨⟨Z383,Z1649,Z2753,Z4045⟩,⟨(R u79 Z646 79),(R u98 Z1949 98),Z3003,Z4147⟩,⟨Z1023,Z2166,(R u63 Z3241 63),Z1023⟩,⟨Z1394,(R u63 (R u48 Z2385 48) 63),Z3916,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1469 u157 157),(R (R Z2539 u81 81) u114 114),Z3944⟩,⟨(R u65 Z450 65),(R u98 Z1736 98),(R u127 (R u115 Z2837 115) 127),(R Z4069 u109 109)⟩,⟨(R u79 Z754 79),(R u48 Z2020 48),(R Z3093 u188 188),(R u79 Z754 79)⟩,⟨Z1202,(R u48 Z2228 48),Z3328,Z1202⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1514,(R (R u115 Z2644 115) u123 123),Z3995⟩,⟨Z548,(R u34 Z1810 34),Z2901,Z4097⟩,⟨Z794,Z2064,(R u63 Z3135 63),Z794⟩,⟨Z1277,Z2269,Z3697,Z1277⟩⟩,⟨⟨Z310,(R u63 Z1562 63),(R Z2724 u181 181),(R Z4030 u87 87)⟩,⟨Z612,Z1888,(R (R Z2961 u123 123) u125 125),Z4120⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2125 34),(R (R Z3225 u125 125) u128 128),(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1363 u155 155),(R u48 Z2331 48),(R Z3900 u87 87),(R Z1363 u155 155)⟩⟩,⟨⟨Z395,(R (R Z1656 u95 95) u128 128),Z2781,Z4049⟩,⟨(R u79 Z656 79),Z1961,(R Z3012 u114 114),Z4161⟩,⟨(R (R (R Z1072 u81 81) u86 86) u87 87),(R Z2191 u171 171),(R (R u63 Z3247 63) u191 191),(R (R (R Z1072 u81 81) u86 86) u87 87)⟩,⟨Z1404,(R u63 Z2396 63),(R Z3922 u87 87),Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1481,(R u34 (R u18 Z2561 18) 34),Z3948⟩,⟨(R u90 Z497 90),Z1751,(R u127 (R u115 Z2849 115) 127),Z4077⟩,⟨(R (R u79 Z771 79) u95 95),(R u48 Z2028 48),Z3112,(R (R u79 Z771 79) u95 95)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u87 87),(R u48 Z2235 48),Z3496,(R (R (R Z1231 u84 84) u86 86) u87 87)⟩⟩,⟨⟨(R u65 Z225 65),Z1529,Z2664,Z4013⟩,⟨(R u79 Z555 79),(R u98 Z1827 98),(R Z2910 u128 128),Z4101⟩,⟨(R u79 Z804 79),Z2077,(R u63 Z3139 63),(R u79 Z804 79)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z2274 u112 112),Z3774,(R u90 (R u82 Z1322 82) 90)⟩⟩,⟨⟨(R u79 Z331 79),Z1606,Z2733,Z4034⟩,⟨Z616,(R u34 Z1916 34),Z2966,(R Z4125 u109 109)⟩,⟨(R Z941 u51 51),(R u98 Z2148 98),(R u63 Z3232 63),(R Z941 u51 51)⟩,⟨Z1369,(R u48 Z2345 48),Z3904,Z1369⟩⟩,⟨⟨Z403,(R u34 (R u1 Z1666 1) 34),(R (R Z2801 u86 86) u114 114),Z4053⟩,⟨Z702,(R Z1984 u167 167),(R u63 Z3030 63),Z4165⟩,⟨Z1136,Z2198,(R u63 Z3266 63),Z1136⟩,⟨(R Z1418 u26 26),(R u127 (R u79 Z2428 79) 127),Z3926,(R Z1418 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1497 u95 95) u125 125),(R u115 Z2627 115),Z3956⟩,⟨Z522,(R u115 Z1780 115),(R Z2881 u184 184),Z4081⟩,⟨(R (R u79 Z775 79) u95 95),Z2043,(R (R Z3119 u123 123) u128 128),(R (R u79 Z775 79) u95 95)⟩,⟨(R u90 Z1262 90),(R u48 Z2242 48),Z3613,(R u90 Z1262 90)⟩⟩,⟨⟨(R u65 Z237 65),Z1536,(R u115 Z2679 115),(R Z4019 u87 87)⟩,⟨Z562,(R u98 Z1837 98),(R Z2934 u185 185),Z4109⟩,⟨(R u79 Z809 79),Z2100,Z3184,(R u79 Z809 79)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z2284,Z3848,(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨(R u79 Z344 79),(R Z1630 u160 160),(R Z2748 u125 125),Z4038⟩,⟨Z628,(R u98 Z1937 98),Z2994,(R Z4131 u109 109)⟩,⟨(R u18 Z981 18),(R u98 Z2157 98),(R u63 Z3237 63),(R u18 Z981 18)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2377 u109 109) u112 112),(R Z3908 u109 109),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z424 1),(R u98 (R u65 Z1692 65) 98),Z2806,Z4061⟩,⟨Z707,Z2007,Z3071,Z707⟩,⟨(R Z1155 u151 151),Z2207,(R u63 (R u48 Z3270 48) 63),(R Z1155 u151 151)⟩,⟨Z1426,(R (R u48 Z2457 48) u176 176),(R Z3930 u109 109),Z1426⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u90 Z1436 90),(R Z2511 u51 51),Z3938⟩,⟨(R u65 Z446 65),(R u98 Z1731 98),(R u63 Z2821 63),Z4066⟩,⟨Z721,(R u48 Z2013 48),Z3087,Z721⟩,⟨Z1191,(R Z2222 u123 123),Z3317,Z1191⟩⟩,⟨⟨Z172,Z1504,(R u115 Z2639 115),(R Z3981 u87 87)⟩,⟨(R u79 Z545 79),(R u115 Z1792 115),Z2892,Z4094⟩,⟨Z791,(R Z2059 u112 112),(R u63 Z3126 63),Z791⟩,⟨(R u90 Z1271 90),Z2258,Z3641,(R u90 Z1271 90)⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),(R Z1550 u86 86),Z2710,(R (R Z4024 u87 87) u109 109)⟩,⟨Z599,Z1852,Z2958,(R Z4114 u109 109)⟩,⟨Z820,Z2117,Z3220,Z820⟩,⟨Z1341,(R Z2302 u173 173),Z3868,Z1341⟩⟩,⟨⟨Z385,(R Z1653 u95 95),Z2755,Z4046⟩,⟨(R u79 Z647 79),(R u98 Z1950 98),(R u90 Z3004 90),Z4158⟩,⟨Z1038,Z2170,(R u63 Z3243 63),Z1038⟩,⟨Z1399,(R u63 (R u48 Z2388 48) 63),Z3917,Z1399⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z1470 u157 157),(R u34 (R u18 Z2551 18) 34),Z3945⟩,⟨(R u65 Z452 65),(R u98 Z1739 98),(R u127 Z2840 127),Z4074⟩,⟨(R u79 Z757 79),Z2021,(R Z3094 u188 188),(R u79 Z757 79)⟩,⟨Z1228,(R u48 Z2229 48),Z3488,Z1228⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1515,(R (R u115 Z2645 115) u123 123),(R Z3997 u109 109)⟩,⟨(R u79 Z550 79),(R u34 Z1812 34),(R Z2906 u128 128),Z4098⟩,⟨(R u48 Z795 48),Z2065,(R u63 Z3136 63),(R u48 Z795 48)⟩,⟨Z1280,(R Z2270 u112 112),Z3726,Z1280⟩⟩,⟨⟨Z319,(R u63 Z1566 63),(R Z2726 u181 181),(R Z4031 u87 87)⟩,⟨Z613,Z1894,(R Z2962 u123 123),Z4121⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2131 34),(R (R Z3226 u125 125) u128 128),(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1364 u155 155),(R u48 Z2332 48),Z3901,(R Z1364 u155 155)⟩⟩,⟨⟨Z399,(R (R Z1657 u95 95) u128 128),Z2782,Z4050⟩,⟨(R u79 Z658 79),(R Z1979 u167 167),(R u63 Z3019 63),Z4162⟩,⟨(R (R Z1075 u81 81) u87 87),(R Z2193 u171 171),(R u127 Z3260 127),(R (R Z1075 u81 81) u87 87)⟩,⟨Z1411,(R u63 Z2399 63),Z3923,Z1411⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1490,(R u115 Z2621 115),Z3949⟩,⟨Z498,Z1764,Z2859,Z4078⟩,⟨(R u79 Z772 79),(R u48 Z2031 48),Z3113,(R u79 Z772 79)⟩,⟨Z1235,(R u48 Z2236 48),Z3498,Z1235⟩⟩,⟨⟨(R u65 Z231 65),Z1530,(R Z2670 u51 51),Z4015⟩,⟨(R u79 Z556 79),(R u98 Z1828 98),(R Z2911 u128 128),Z4102⟩,⟨(R u79 Z805 79),Z2088,(R u63 Z3140 63),(R u79 Z805 79)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z2275 u112 112),Z3799,(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨Z333,Z1620,Z2736,Z4035⟩,⟨Z617,(R u34 Z1922 34),Z2968,(R Z4128 u109 109)⟩,⟨(R u115 Z963 115),(R u98 Z2151 98),(R u63 Z3233 63),(R u115 Z963 115)⟩,⟨Z1381,Z2374,Z3905,Z1381⟩⟩,⟨⟨Z405,(R u34 (R u1 Z1668 1) 34),(R (R Z2802 u86 86) u114 114),Z4054⟩,⟨Z703,Z1986,(R u63 Z3031 63),Z4166⟩,⟨(R Z1151 u151 151),Z2200,(R u63 (R u48 Z3267 48) 63),(R Z1151 u151 151)⟩,⟨(R u90 Z1421 90),(R u48 Z2448 48),Z3927,(R u90 Z1421 90)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1499 u95 95) u125 125),(R u115 Z2630 115),Z3957⟩,⟨(R u79 Z539 79),Z1781,(R Z2883 u184 184),Z4082⟩,⟨(R (R u79 Z776 79) u95 95),Z2047,(R (R Z3120 u123 123) u128 128),(R (R u79 Z776 79) u95 95)⟩,⟨(R u90 Z1264 90),Z2247,Z3632,(R u90 Z1264 90)⟩⟩,⟨⟨(R u65 Z238 65),(R u90 Z1538 90),(R u115 Z2681 115),(R Z4020 u87 87)⟩,⟨Z565,(R u98 Z1838 98),(R Z2935 u185 185),Z4110⟩,⟨(R u79 Z811 79),Z2106,(R Z3198 u190 190),(R u79 Z811 79)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z2294,Z3849,(R u90 (R u82 Z1331 82) 90)⟩⟩,⟨⟨(R Z349 u87 87),(R Z1631 u160 160),(R Z2750 u125 125),Z4039⟩,⟨Z637,(R u98 Z1942 98),(R u90 Z2995 90),(R Z4132 u109 109)⟩,⟨(R u18 Z983 18),(R u98 Z2160 98),(R u63 Z3238 63),(R u18 Z983 18)⟩,⟨(R Z1391 u123 123),(R (R Z2378 u109 109) u112 112),Z3913,(R Z1391 u123 123)⟩⟩,⟨⟨(R u65 Z434 65),(R u98 (R u65 Z1694 65) 98),(R u63 Z2808 63),Z4062⟩,⟨Z713,Z2008,Z3074,Z713⟩,⟨Z1182,(R Z2217 u123 123),(R u63 Z3271 63),Z1182⟩,⟨Z1427,(R (R u48 Z2458 48) u176 176),Z3932,Z1427⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
