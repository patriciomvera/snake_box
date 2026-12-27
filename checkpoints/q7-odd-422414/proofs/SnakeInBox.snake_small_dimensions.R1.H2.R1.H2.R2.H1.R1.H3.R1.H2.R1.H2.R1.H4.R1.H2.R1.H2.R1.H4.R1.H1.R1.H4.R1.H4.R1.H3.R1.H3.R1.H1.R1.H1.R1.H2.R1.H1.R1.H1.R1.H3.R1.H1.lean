import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2568379 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 8855301943827363070096) (lf 53332287348761) (lf 3178789)) (node (lf 13892706443) (lf 1126002723126591642) (lf 106993846205060452603936802) (lf 133051376877596)) (node (lf 972861642219094152) (lf 127007486173319) (lf 7449731119) (lf 12885639232)) (node (lf 30239724199943) (lf 123709085573325) (lf 4722911483303528562744) (lf 30239724199943))) (node (node (lf 13355786375) (lf 16443154611) (lf 136903762026649) (lf 3342701)) (node (lf 936845489248256136) (lf 106115557073053) (lf 131407143526599) (lf 15033720928)) (node (lf 33537319477275) (lf 14564270217) (lf 1085498367919587504) (lf 117661569302606)) (node (lf 15637749897) (lf 8265082710607389065360) (lf 8255266907) (lf 15637749897))) (node (node (lf 900812294652502150) (lf 35737953558569) (lf 53332555817045) (lf 126453501706256)) (node (lf 46731190542357) (lf 4722659250934311682080) (lf 136904835915945) (lf 827438)) (node (lf 1261718) (lf 13758980237) (lf 1126034063570518194) (lf 136353804124246)) (node (lf 12684992683) (lf 1744981) (lf 137455329837244) (lf 12684992683))) (node (node (lf 95118293049483) (lf 1116994424494424216) (lf 6376054863) (lf 10201415704)) (node (lf 14429659287) (lf 14228750536) (lf 13429734148748914294828) (lf 16107044918)) (node (lf 417827) (lf 131405666967695) (lf 16443416757) (lf 15435907174)) (node (lf 35737416622121) (lf 4353854988144777674774) (lf 778303) (lf 35737416622121)))) (node (node (node (lf 1204363) (lf 32439284424723) (lf 66526963769369) (lf 3277117)) (node (lf 44532435656719) (lf 35738222026781) (lf 16242204834) (lf 442403)) (node (lf 1269787) (lf 1035945575462789254) (lf 131957436235982) (lf 12885770304)) (node (lf 92370185240710) (lf 132505178595529) (lf 136905641238713) (lf 92370185240710))) (node (node (lf 11208417415) (lf 12685058197) (lf 136903761928345) (lf 3187075)) (node (lf 5570453523) (lf 12684992669) (lf 1044962122311188646) (lf 16107462768)) (node (lf 121506572230797) (lf 50033081294923) (lf 1990771) (lf 126457662455886)) (node (lf 58827026571307) (lf 50033618231379) (lf 2056379) (lf 58827026571307))) (node (node (lf 9597722763) (lf 66524279136281) (lf 123709890928797) (lf 136349106503696)) (node (lf 117108525703317) (lf 106115490054320) (lf 136904835670185) (lf 16241279022)) (node (lf 18143888220177) (lf 15906611405) (lf 1126033512673722546) (lf 868442)) (node (lf 15906250925) (lf 16443416787) (lf 1056887) (lf 15906250925))) (node (node (lf 112711552966797) (lf 32439015923739) (lf 3579091739248066953248) (lf 10940022812)) (node (lf 963853893275631750) (lf 56630687948871) (lf 15906480301) (lf 12482797626)) (node (lf 1466531) (lf 1071971074416656582) (lf 8121147479) (lf 16107044970)) (node (lf 35737416572945) (lf 119311441649815) (lf 8658034801) (lf 35737416572945)))) (node (node (node (lf 1105927) (lf 133603213598867) (lf 123709622509769) (lf 3342661)) (node (lf 97316511015049) (lf 106115557187741) (lf 958565) (lf 12886237248)) (node (lf 10537361547) (lf 14027399367) (lf 132507192107217) (lf 13825065027)) (node (lf 11879653543) (lf 132505178595473) (lf 136905574121656) (lf 11879653543))) (node (node (lf 13745036271623) (lf 65424767508519) (lf 9150593986187708924056) (lf 9664053264)) (node (lf 14161191059) (lf 4362592303) (lf 66528037642343) (lf 442414)) (node (lf 990878240020267148) (lf 58829979607051) (lf 4501537042520552914994) (lf 136353267253326)) (node (lf 58827026554891) (lf 133605092925651) (lf 16846266589) (lf 58827026554891))) (node (node (lf 11476787339) (lf 136901614280857) (lf 14832803997) (lf 10200989720)) (node (lf 30238247673875) (lf 581699) (lf 1117024664621220008) (lf 548918)) (node (lf 53328528777233) (lf 1695823) (lf 16712114419) (lf 15033213024)) (node (lf 8707709976289488486540) (lf 14564368533) (lf 1007735) (lf 8707709976289488486540))) (node (node (lf 43431850270731) (lf 4501284809600976371738) (lf 123709890961617) (lf 105563585773596)) (node (lf 3246879176145877778440) (lf 98531217785703672605851654) (lf 7584211047) (lf 123157785346106)) (node (lf 1417379) (lf 1071970524325265550) (lf 7986896951) (lf 136355548954736)) (node (lf 132503030833297) (lf 118761685926038) (lf 8657969217) (lf 132503030833297)))) (node (node (node (lf 4765048839) (lf 7852171315) (lf 119311441666201) (lf 3309923)) (node (lf 792713258540826760) (lf 12685107373) (lf 4353927054535982366758) (lf 14362632278)) (node (lf 12550627475) (lf 14564335817) (lf 132507057856689) (lf 15435874371)) (node (lf 11879653513) (lf 132506252353737) (lf 2056315) (lf 11879653513))) (node (node (lf 110511187435657) (lf 4353710854812276670486) (lf 4501428942933745877018) (lf 113259361976336)) (node (lf 12013756563) (lf 1581121) (lf 136905372803303) (lf 13825065006)) (node (lf 990895282651824268) (lf 7315529805) (lf 134706483585203) (lf 126458199326806)) (node (lf 102266058326154) (lf 117661972979858) (lf 16443482301) (lf 102266058326154))) (node (node (lf 13624500363) (lf 136901614182553) (lf 6510338135) (lf 117657945423896)) (node (lf 10256777027746147745798) (lf 11953940565911115726914) (lf 4501501009324950503466) (lf 15033172022)) (node (lf 53330676293657) (lf 4058707078016750108686) (lf 16443662517) (lf 133055940280416)) (node (lf 4058562945784431820814) (lf 9003002018649834406036) (lf 974943) (lf 4058562945784431820814))) (node (node (lf 9731956875) (lf 846779546229620890) (lf 15101264080) (lf 123155772080156)) (node (lf 101715094446217) (lf 127008023060679) (lf 7449960527) (lf 133053390143546)) (node (lf 1482925) (lf 62128917192783) (lf 2039929) (lf 1482925)) (node (lf 132504104607889) (lf 1777753) (lf 3293443) (lf 132504104607889))))) (node (node (node (node (lf 1138823) (lf 1466419) (lf 66526426882073) (lf 3260709)) (node (lf 13892706439) (lf 1548349) (lf 106994141352965631956762658) (lf 136349911810076)) (node (lf 972878684850667668) (lf 127008023044231) (lf 16175194343) (lf 123158187999296)) (node (lf 56628540203047) (lf 132505178595533) (lf 4722911483303528431672) (lf 56628540203047))) (node (node (lf 10134610055) (lf 12685090997) (lf 136904298930377) (lf 3285391)) (node (lf 936845489248239752) (lf 12953559213) (lf 1071984270166999238) (lf 15436374118)) (node (lf 86322065875085) (lf 15638012041) (lf 1085498367919390896) (lf 13825163342)) (node (lf 8560118009301034123400) (lf 8855378520966094717072) (lf 8255266875) (lf 8560118009301034123400))) (node (node (lf 1138699) (lf 35737953558553) (lf 53332555817037) (lf 9664544784)) (node (lf 86321931657363) (lf 4722659250934043246624) (lf 136905372803273) (lf 15435874350)) (node (lf 1261710) (lf 14832771277) (lf 1126034063570387122) (lf 15033172058)) (node (lf 15906218155) (lf 7852433491) (lf 137454792966332) (lf 15906218155))) (node (node (lf 112710479093899) (lf 1116998273120665752) (lf 1843297) (lf 131951596797976)) (node (lf 118207768879239) (lf 1630279) (lf 16175177933) (lf 16241279030)) (node (lf 811043) (lf 113813078204559) (lf 1117027414004367540) (lf 131956831289446)) (node (lf 35737416622097) (lf 4353854987594686316566) (lf 4722915986902753198142) (lf 35737416622097)))) (node (node (node (lf 1335435) (lf 63225878470707) (lf 123709622509781) (lf 3350935)) (node (lf 44533509529617) (lf 11658617006051033448476) (lf 827491) (lf 1335350)) (node (lf 50031738724379) (lf 5436416071) (lf 1974385) (lf 131954281152576)) (node (lf 126455045701766) (lf 114912858284177) (lf 136905641107641) (lf 126455045701766))) (node (node (lf 13355901063) (lf 16443220149) (lf 9150593986187843240136) (lf 83572547584016)) (node (lf 10134659219) (lf 7084401006900703232156) (lf 1071984270166769830) (lf 16241680498)) (node (lf 121506572181645) (lf 58829979623499) (lf 63228563054643) (lf 13825294414)) (node (lf 58827831877675) (lf 63228026216531) (lf 16846315707) (lf 58827831877675))) (node (node (lf 10403029131) (lf 66524816023577) (lf 15101305037) (lf 85772107743256)) (node (lf 954862087250813074) (lf 12953551032) (lf 1117024664621465768) (lf 16643981358)) (node (lf 35736342732825) (lf 14832738445) (lf 2007157) (lf 16107044954)) (node (lf 12684992653) (lf 14295916693) (lf 1056879) (lf 12684992653))) (node (node (lf 918828891648401546) (lf 4501284810151336230954) (lf 4722803383716721393696) (lf 10469359644)) (node (lf 1253401) (lf 47834057990151) (lf 131957301805228) (lf 113262180548666)) (node (lf 1859747) (lf 936862535504150670) (lf 8121147447) (lf 16241279082)) (node (lf 62126769446929) (lf 118211661586583) (lf 8658034785) (lf 62126769446929)))) (node (node (node (lf 1543626759) (lf 837768498751226002) (lf 136904298930391) (lf 3162439)) (node (lf 114908697059465) (lf 12953559227) (lf 1892455) (lf 13825064995)) (node (lf 12550643867) (lf 14564270279) (lf 132507192107185) (lf 14362001475)) (node (lf 12416524455) (lf 132506252353741) (lf 136905573990584) (lf 12416524455))) (node (node (lf 40133852274697) (lf 4353710855362368127014) (lf 51133398278219) (lf 9664118800)) (node (lf 10403111059) (lf 4228341815) (lf 66527500755017) (lf 12482723886)) (node (lf 990895282651873428) (lf 113813212455051) (lf 4501537041969656250418) (lf 14362034262)) (node (lf 58827831861259) (lf 118211795902611) (lf 16846266557) (lf 58827831861259))) (node (node (lf 13624270987) (lf 106115288604825) (lf 14832738461) (lf 102264782405656)) (node (lf 47830433718291) (lf 614467) (lf 58830516477995) (lf 13825065014)) (node (lf 53330676293661) (lf 4058707078566841499718) (lf 136905641320661) (lf 126458870415456)) (node (lf 26941189349415) (lf 16443482325) (lf 1007711) (lf 26941189349415))) (node (node (lf 43433863553039) (lf 103916399648923) (lf 123709823844560) (lf 113260167282716)) (node (lf 101715094462613) (lf 118211393167559) (lf 7584211023) (lf 126456320278586)) (node (lf 1482915) (lf 1712209) (lf 7986798679) (lf 136355683172466)) (node (lf 106114751733905) (lf 972895731106496662) (lf 8657838145) (lf 106114751733905)))) (node (node (node (lf 9597689991) (lf 12416622771) (lf 136903762043033) (lf 3309929)) (node (lf 936828446616682632) (lf 12685107357) (lf 4353927053985891008550) (lf 737315)) (node (lf 12550627467) (lf 15638077641) (lf 132507057660081) (lf 868419)) (node (lf 15637815465) (lf 123709085524113) (lf 8255332459) (lf 15637815465))) (node (node (lf 110512261243017) (lf 1515577) (lf 4501428942933745811482) (lf 117657408552976)) (node (lf 14161240211) (lf 2398355985748246003744) (lf 132506789404873) (lf 14362001454)) (node (lf 10403111055) (lf 14027432139) (lf 138005018599635) (lf 14362165334)) (node (lf 1417261) (lf 1089988771796639890) (lf 15906611389) (lf 1417261))) (node (node (lf 7453250302387237781643) (lf 864792845361676440) (lf 6510338127) (lf 10201284632)) (node (lf 10268893331) (lf 1679561) (lf 4501501008774590709802) (lf 827446)) (node (lf 53330676293649) (lf 131405666967755) (lf 16712114389) (lf 136354475212896)) (node (lf 4058562945234340462606) (lf 1761367) (lf 974911) (lf 4058562945234340462606))) (node (node (lf 113809185431691) (lf 1126003273486450858) (lf 123709823844560) (lf 126454307012636)) (node (lf 119309428007061) (lf 118210990497927) (lf 7449960495) (lf 136351925076026)) (node (lf 98967590600866) (lf 53331750412305) (lf 66528440164409) (lf 98967590600866)) (node (lf 864788446778294416) (lf 48934106603545) (lf 3326211) (lf 864788446778294416))))) (node (node (node (node (lf 1204359) (lf 32439284441139) (lf 66526963769429) (lf 3309861)) (node (lf 927820697673220230) (lf 35738222026805) (lf 106994141370980030466244642) (lf 376867)) (node (lf 972878684850667656) (lf 963883583378350214) (lf 16175194319) (lf 12885729344)) (node (lf 56628540137479) (lf 114912858316945) (lf 4722911483302723125304) (lf 56628540137479))) (node (node (lf 11208351879) (lf 12416622741) (lf 123709622395033) (lf 3309941)) (node (lf 1204243) (lf 12953559197) (lf 1071984270166999206) (lf 1335402)) (node (lf 121506572230805) (lf 8560262142083443769480) (lf 1085498367650955440) (lf 123159127523406)) (node (lf 1400875) (lf 8855446076609772716176) (lf 8255135803) (lf 1400875))) (node (node (lf 1812062219) (lf 66524816023607) (lf 53332555816989) (lf 131951059927056)) (node (lf 99516339626131) (lf 106115557171377) (lf 136905372803241) (lf 868398)) (node (lf 1228942) (lf 15906513101) (lf 1099011914909499570) (lf 827482)) (node (lf 12685025453) (lf 14564368595) (lf 134156258083004) (lf 12685025453))) (node (node (lf 95118293082253) (lf 1531963) (lf 53332555800609) (lf 133051108442136)) (node (lf 14429642899) (lf 47834058006599) (lf 16175177901) (lf 16643981366)) (node (lf 1368227) (lf 131405532717199) (lf 8121147507) (lf 133056342933606)) (node (lf 62126769446959) (lf 119311441748167) (lf 2056431) (lf 62126769446959)))) (node (node (node (lf 1335443) (lf 63225878437907) (lf 136903762043093) (lf 3178821)) (node (lf 97316511015053) (lf 106115557187765) (lf 860261) (lf 12483584058)) (node (lf 50031738707979) (lf 5973286983) (lf 62129856716849) (lf 133053792796736)) (node (lf 1384489) (lf 132506252353743) (lf 136904835801273) (lf 1384489))) (node (node (lf 13356032135) (lf 16443154581) (lf 8265118743802991411352) (lf 85771570872336)) (node (lf 10403094675) (lf 4362592315) (lf 1071983720075411622) (lf 16643981347)) (node (lf 121508719730837) (lf 58829979639883) (lf 4501537042520553046098) (lf 131955220676686)) (node (lf 32438747488267) (lf 50033618214931) (lf 16846332141) (lf 32438747488267))) (node (node (lf 13624254603) (lf 106115288703129) (lf 123709890863261) (lf 10939990040)) (node (lf 954862087519248530) (lf 12953551024) (lf 1080992019110232232) (lf 12482723894)) (node (lf 53328528777241) (lf 15906480269) (lf 66528306159669) (lf 16241279066)) (node (lf 15906349229) (lf 14832836821) (lf 1056863) (lf 15906349229))) (node (node (lf 918828892453707914) (lf 4501284810151336230938) (lf 4722803383716721328160) (lf 10469425180)) (node (lf 48932092911641) (lf 56630151012359) (lf 1957999) (lf 117660227125306)) (node (lf 10773348927599370633250) (lf 1071971074416656526) (lf 7986896999) (lf 16643981418)) (node (lf 106114751766673) (lf 118761685926086) (lf 8658034753) (lf 106114751766673)))) (node (node (node (lf 4764852231) (lf 1089973376486105250) (lf 123709622509721) (lf 3318163)) (node (lf 114910844559503) (lf 103916399665309) (lf 4353927054535982596166) (lf 13825761358)) (node (lf 102814874558611) (lf 15638012103) (lf 132507192074417) (lf 737347)) (node (lf 15637749927) (lf 123709085556881) (lf 136904768684216) (lf 15637749927))) (node (node (lf 84122371432583) (lf 4353710855362368126998) (lf 50033349713947) (lf 102264245534736)) (node (lf 12013723795) (lf 4228341807) (lf 66527500754985) (lf 12885426222)) (node (lf 990895282651873420) (lf 13691871370) (lf 134706483716307) (lf 123159664394326)) (node (lf 102815948431499) (lf 133605092909203) (lf 16443613405) (lf 102815948431499))) (node (node (lf 11476885643) (lf 136902151184553) (lf 1008927826794610844) (lf 105563317338136)) (node (lf 47830433718279) (lf 680003) (lf 4501501009324950700106) (lf 14362001462)) (node (lf 35736342700049) (lf 4058707078566841499662) (lf 136905641320629) (lf 15033253984)) (node (lf 4058562945784431853606) (lf 14832803989) (lf 1007679) (lf 4058562945784431853606))) (node (node (lf 43433863536651) (lf 103916399583387) (lf 15101296856) (lf 117658213859356)) (node (lf 101715094462601) (lf 127007486189767) (lf 7584210991) (lf 12483117114)) (node (lf 1417385) (lf 53331750412365) (lf 7986798647) (lf 1417385)) (node (lf 132504104607913) (lf 118761685827734) (lf 3162371) (lf 132504104607913)))) (node (node (node (lf 10134560903) (lf 12685058227) (lf 136904298930389) (lf 3178861)) (node (lf 7674638247921714299016) (lf 106115557138589) (lf 131407277777123) (lf 1335386)) (node (lf 837755303000948874) (lf 14027399305) (lf 132506789224625) (lf 16107044931)) (node (lf 12416524425) (lf 132505178546321) (lf 8255332443) (lf 12416524425))) (node (node (lf 756688309946753158) (lf 35737953558581) (lf 4501428942383386017818) (lf 9664413712)) (node (lf 14161436819) (lf 4722659250934311747632) (lf 132506789404841) (lf 737326)) (node (lf 10335993998) (lf 14832738507) (lf 133605898215603) (lf 131955757547606)) (node (lf 7315234859) (lf 133055135768722) (lf 137455329968348) (lf 7315234859))) (node (node (lf 86321394720907) (lf 1116998273120764072) (lf 6376087639) (lf 123155503644696)) (node (lf 118207768879251) (lf 1745097) (lf 1941613) (lf 15435874358)) (node (lf 319523) (lf 131405666967751) (lf 16712114357) (lf 16107044965)) (node (lf 1450033) (lf 4353854988144777773126) (lf 909407) (lf 1450033))) (node (node (lf 9731956871) (lf 1126003273486450842) (lf 1859683) (lf 10469851164)) (node (lf 119309428007049) (lf 127008023109831) (lf 7449927759) (lf 113262583201856)) (node (lf 1368103) (lf 62127843434513) (lf 66528306077785) (lf 1368103)) (node (lf 1080969475564863656) (lf 53332287348809) (lf 3350935) (lf 1080969475564863656))))) (node (node (node (node (lf 1335431) (lf 63225610018867) (lf 66526963769417) (lf 3326245)) (node (lf 1187857) (lf 35738222026797) (lf 15436898466) (lf 1335342)) (node (lf 972878684850651272) (lf 1035941177416278150) (lf 16040911055) (lf 126456722931776)) (node (lf 127004935774343) (lf 123709085573321) (lf 136905641238745) (lf 127004935774343))) (node (node (lf 13355835527) (lf 16443187381) (lf 136904298930329) (lf 3342709)) (node (lf 1812127763) (lf 12685058205) (lf 8781695141208057757862) (lf 16107044899)) (node (lf 103914386186381) (lf 1663051) (lf 1085497268139327664) (lf 13825253454)) (node (lf 32438747504683) (lf 1728595) (lf 2056435) (lf 32438747504683))) (node (node (lf 5033287691) (lf 31339772715033) (lf 15101305045) (lf 133050571571216)) (node (lf 99516339658901) (lf 106115490054320) (lf 132506789159081) (lf 16107044910)) (node (lf 10335993998) (lf 14027432077) (lf 9224471048769685307570) (lf 15435874394)) (node (lf 11879686285) (lf 14832804051) (lf 1056891) (lf 11879686285))) (node (node (lf 112710479126669) (lf 33539064487979) (lf 4722803383716721393744) (lf 136349643374616)) (node (lf 14429642887) (lf 56630687899719) (lf 132507057627309) (lf 105565599039546)) (node (lf 1400995) (lf 131405532684431) (lf 8121147495) (lf 136354877866086)) (node (lf 62125695688721) (lf 119311441748119) (lf 2048238) (lf 62125695688721)))) (node (node (node (lf 89070240874630) (lf 133603213615283) (lf 119311441764505) (lf 3293509)) (node (lf 114908697059469) (lf 106115557187757) (lf 893029) (lf 12885426211)) (node (lf 10537361555) (lf 7047159881) (lf 132507192107241) (lf 136352327729216)) (node (lf 7046766631) (lf 123709085573265) (lf 136905574121688) (lf 7046766631))) (node (node (lf 7305658333200028598407) (lf 31339772796967) (lf 9150562459341049888920) (lf 10939924496)) (node (lf 12013707411) (lf 4362592311) (lf 1908841) (lf 16644333688)) (node (lf 846763051944411276) (lf 50033081278475) (lf 4501537042520553046066) (lf 133054732320846)) (node (lf 58827831894059) (lf 63228026183699) (lf 16846332125) (lf 58827831894059))) (node (node (lf 10403045515) (lf 136902151184565) (lf 15101304989) (lf 10200924184)) (node (lf 1237015) (lf 12953518256) (lf 1117020816129196200) (lf 12885426230)) (node (lf 35736342732817) (lf 8707854109071898132620) (lf 13724918087123332661300) (lf 16643981402)) (node (lf 15906218125) (lf 16443449557) (lf 1056831) (lf 15906218125))) (node (node (lf 1171471) (lf 4501284810151336165402) (lf 4722803383716452892704) (lf 102265050841116)) (node (lf 3246879176145877778452) (lf 98530627489893313900199942) (lf 7584211051) (lf 12482986042)) (node (lf 1384611) (lf 1071971074416623758) (lf 7986896983) (lf 133057014022256)) (node (lf 132504104607917) (lf 972895731106496662) (lf 8657969249) (lf 132504104607917)))) (node (node (node (lf 4764917767) (lf 1089970077883973778) (lf 136903762043081) (lf 3162467)) (node (lf 114910844559501) (lf 12685107381) (lf 4353927054535982596134) (lf 14362001443)) (node (lf 102814874558603) (lf 13490512009) (lf 132507057856721) (lf 15033172035)) (node (lf 12416589993) (lf 132505178579089) (lf 1121530463204868280) (lf 12416589993))) (node (node (lf 92919001325703) (lf 4353710855362368028694) (lf 4501428942933745877066) (lf 105562780467216)) (node (lf 14161207443) (lf 4228309039) (lf 108807751488355205353373736) (lf 548910)) (node (lf 8117414155484147122316) (lf 1679437) (lf 134706483716275) (lf 14362124374)) (node (lf 94569476931722) (lf 133055269994707) (lf 16443613373) (lf 94569476931722))) (node (node (lf 13624369291) (lf 136902151184537) (lf 6510338139) (lf 113259898847256)) (node (lf 47832447000599) (lf 811075) (lf 4501501009324950700074) (lf 737334)) (node (lf 53328528744465) (lf 4058707078566841466894) (lf 16443662549) (lf 131956428636256)) (node (lf 4058562945784431853582) (lf 16443416725) (lf 974959) (lf 4058562945784431853582))) (node (node (lf 43433863536647) (lf 138001260109979) (lf 15101296848) (lf 10469720092)) (node (lf 119307280507017) (lf 113812943986823) (lf 7449960551) (lf 131953878499386)) (node (lf 1482921) (lf 44535523123217) (lf 7986667575) (lf 1482921)) (node (lf 132503030800529) (lf 118211594469526) (lf 3187075) (lf 132503030800529)))) (node (node (node (lf 11208302727) (lf 12148170901) (lf 123709622493337) (lf 3309933)) (node (lf 936845489248256140) (lf 12953559221) (lf 128108608643271) (lf 15033172003)) (node (lf 1286173) (lf 15638143177) (lf 1085498367919587536) (lf 16643981379)) (node (lf 15637881001) (lf 132506252353681) (lf 8255332411) (lf 15637881001))) (node (node (lf 900812294115631238) (lf 31339772813337) (lf 1810525) (lf 123154966773776)) (node (lf 15944596496403) (lf 4722659250934311747616) (lf 136904835915977) (lf 15033172014)) (node (lf 10335993998) (lf 15906480331) (lf 1126034063570518226) (lf 133055269191766)) (node (lf 11879686315) (lf 133055269986450) (lf 137455329968316) (lf 11879686315))) (node (node (lf 95117487743115) (lf 1116998273120764056) (lf 6376087631) (lf 126454038577176)) (node (lf 10268893319) (lf 1745101) (lf 62129722712109) (lf 868406)) (node (lf 352291) (lf 114912858267791) (lf 136905641074869) (lf 16643981413)) (node (lf 35737416622125) (lf 4353854988144777773078) (lf 909375) (lf 35737416622125))) (node (node (lf 13892722831) (lf 1126003273486385306) (lf 63229100089443) (lf 131951865233436)) (node (lf 828746454143238280) (lf 118211393151111) (lf 7449927727) (lf 117660629778496)) (node (lf 30239724216359) (lf 62128917192721) (lf 4722911483303528562776) (lf 30239724216359)) (node (lf 1080961228892078224) (lf 66526963769431) (lf 3293463) (lf 1080961228892078224))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dd631f81e70d7d 0x1dde0f381eb0d69 0x1ddc31881e50c6d 0x13cc22d83528eef) (w 0x58c24b477986f2 0xc64170415d82ba 0x1df62b384948ef7 0x1dfe3b184f50d85)) (q (w 0x1dfc27884ff0d8d 0x1e060f182c28eff 0x197a3c1c1830935 0x102433147858812) (w 0x1d4a3c3c7710eae 0xb0a3c2c7670f0a 0x1064170478983d6 0x12c42b3857e8f17))) (q (q (w 0xac415786b08aff 0x1e3e27885e28f1b 0x1e4615782450465 0xdba3c9c19509a1) (w 0xcec3bd47958046 0xb823ccc36f0f2f 0xf723cdc3850716 0x60c0ea479d85c6)) (q (w 0x1e861b9846e8f3f 0x19fa3d1c1e50585 0x5123d2c74b088a 0x55c23747a781be) (w 0x38c1fa47a986fe 0x16842d186ee8f57 0xab415786cc8f5b 0x115c22c87328f5f)))) (q (q (q (w 0x1cd422e87428f63 0x15a435d47b18f62 0x15dc37247b38d96 0x15ac36a47b58ad2) (w 0xdc23dbc7b50e82 0x15ac36e47998f32 0x15d43b347b98ace 0x75a3dcc7b90dca)) (q (w 0xbf432047bb835e 0x84400747bd8c76 0xc641fa47bf82d2 0x12c424c47c18622) (w 0x1f1625885848f87 0x16fa3e3c21b0425 0x1e5a3e4c1c10386 0x15442a147cb878a))) (q (q (w 0x1f3e126817a8f9b 0x11e23e8c42508f1 0x3840a247d3871a 0x1f5e07081408fab) (w 0x38436a47d98d76 0x1a6400747db8282 0x38420c81008fbb 0xab615682c08fbf)) (q (w 0x4e23f0c39908f1 0x17cc37847e3854a 0x17cc38047e58dce 0x1a7400747e78e86) (w 0x1fa63eb87b08d3b 0x3a3f5c691001d 0x1a3400746a18d42 0x1fb608781110d1b))))) (q (q (q (q (w 0x181c16c85fd0c21 0x111c1c382e08fdf 0x11d423c87f18896 0x1fd617e83688fe7) (w 0x112c3fbc38108ed 0x109420f87f985c2 0x111c17047fb8fe6 0xb323ffc44b0ffb)) (q (w 0x200615185c30392 0x1e2a3e7c2530f9d 0x1184399478b881e 0x204391480388be) (w 0x20439248058d3a 0x8ec11b48078d42 0x202e1c082e09013 0x117436b480d8dfa))) (q (q (w 0x15ac369480f8daa 0x15dc36748118e62 0x1a2c00748138dfe 0x1b541228740902b) (w 0xffc37248178dfe 0x164240cc6d90daa 0x9143ad481b8336 0x50a40ec6d90e06)) (q (w 0x208608d881f8102 0x1aca411c7fb0da5 0x3a412c6cd056e 0x1a2e34586d31042) (w 0xb62413c69902f5 0x5a413d48298c1a 0x1f3e2d487cf02ce 0x1eda415c2a30599)))) (q (q (q (w 0x181a416c415084e 0x5022fec16d0bfa 0x20be08c860781b6 0x109c418c5510b25) (w 0x20d62d485e69067 0xa3c16481bf04f5 0x20e6149827c906f 0x20ee0a180510501)) (q (w 0x1ae241ec0810fd5 0x46434e483f8102 0x20f437e48418236 0x210e15b86b4907b) (w 0x211608d8119001d 0x211e367856b0e1d 0x212636c856b0eb5 0x11ca425c5510a81))) (q (q (w 0x130c3ff82e10726 0x21362c985950ab6 0x1d02427c3ab0871 0xe643ff48518bda) (w 0x21562a8858e90a7 0x215e2f485f10e1d 0xb843ff839308ed 0x12e439c48598e16)) (q (w 0x17bc3ad485b8e7a 0x17ac387485d8bd2 0x17b43ad485f8e06 0x1b9242fc85f0be6) (w 0x11da430c6d90bd6 0x7bc1664863867a 0x332433c2a310cb 0x4b611483d5025a)))))) (q (q (q (q (q (w 0x1eb437a85a50e91 0x4b6055812c90d3 0x21ae3b283ab0e8d 0x1ad4436c5010df9) (w 0x21c6343800e90df 0x21ce37f845d0e01 0x2b41ea81250199 0x1a5634a800e90eb)) (q (w 0x21de3a985eb0ecd 0x21e622982a9026d 0x148c290831b099d 0x1d5c2f5877090f7) (w 0xc7c292485d90ba 0x13ec363487d8632 0x13bc362487f8ed2 0x1b2a43fc87f09ea))) (q (q (w 0x1d52440c6bb07fe 0x221635f888389f6 0xe9616e82df0749 0x9ba443c30106dd) (w 0x5dc12f4889835e 0x5e4130425f84c6 0x17343c0426382ea 0x82c136488b8bc2)) (q (w 0x5d40bc825c911b 0x2246002811c911f 0x18f2449c19703f5 0x1c0435e807f1116) (w 0x222e22d84570e46 0x225636b81830e8d 0x14ba44bc4090b05 0x115c40248998416)))) (q (q (q (w 0x39c072800e9137 0x1f162e687c4913b 0x227e10d822304f9 0x76a450c20b0471) (w 0x17842ee88a3835e 0x1c9422f8742914b 0x22a631485f4914f 0x22ae0b680010c02)) (q (w 0x18f20d8c1a90362 0x762456c84100fa 0x22be0c182cf03ba 0x1c22458c3d10199) (w 0x1352459c76d048a 0x17d400048b5864e 0xc4418445f58bee 0x22de23f84d68bef))) (q (q (w 0x222244bc249112d 0x8da444c5e10ba6 0x90c11b48b98492 0xdc42fb836c9177) (w 0x22f610182348bef 0xb0a45fc283057d 0x91433348c183ba 0x6bc36548c38486)) (q (w 0x116c39148c58df6 0x8da453c8a708ae 0x9242c148c78306 0x232e1c482e09193) (w 0x17842e9820b04e1 0x233e0c181da919b 0x512468c0cf028d 0x60c0ec48d38106))))) (q (q (q (q (w 0x235e12282c291ab 0xafa46cc1830465 0x17842e688db8512 0x237e105823291bb) (w 0x8d2470c3cf0ac5 0x60c45248e38416 0x239e2a585c091cb 0x16f2474c1af1199)) (q (w 0x158a475c5c30456 0x23b62e185bd0456 0xdba477c47f0f05 0x146c27548f18712) (w 0x23d625d851e91e7 0xb0247bc2030465 0x115c3a348f98506 0x226c40348fb8ea6))) (q (q (w 0x226e45383510106 0x46437784570de1 0x23fe1e985c291fb 0x21c2480c38d08e5) (w 0x22fc13e49038106 0x17842e68788920b 0x242614985c0920f 0x242e36381e30c89)) (q (w 0x1ddc485490d83ca 0x1f162ec87c49217 0x1c2a487c1af03a9 0x92438749118a3e) (w 0x2456283818a9227 0xfc4179840b05c1 0x117c380491787ee 0x1c0248dc6fd1233)))) (q (q (q (w 0xbcc1fa491d88ae 0x2474381491f8822 0x141c17e83709243 0x1fd628387f49247) (w 0x203637e83871019 0x11d2492c4b10b01 0x1540a149278816 0x24ae17e818a9253)) (q (w 0x2034205869107da 0xfba496c87306a2 0x102c4968029005a 0x24b61a88873101a) (w 0x24be014802d07ed 0xfc4498c3cd05c1 0x2482499c3430f82 0x1a440c5492d925a))) (q (q (w 0x24d6439892d0fea 0x24de012802d06d5 0x24b648d892d126a 0x62a49ac2f306d1) (w 0x20341b687f50106 0x1a44380845f0dfa 0x20f249cc5e510e6 0x24aa41ec6fd0106)) (q (w 0x1bf441e8371005a 0x24e41d9870108be 0x24b443986910bca 0x24e648a85e6925b) (w 0x24e4014802d07e9 0x102c380845f0dfa 0x24b649688730d22 0x20343fa89370315))))))) (q (q (q (q (q (q (w 0x24b443986910dfa 0x24aa496c9211232 0x246c01688730d22 0x245424484a29257) (w 0x6241fb8195076a 0x1c0422f86fd113a 0x24b4029800f1256 0x1a440c588730d22)) (q (w 0x128c0ca8188926f 0x62c1f683b10912 0xd441b7880d0816 0x24dc49588730d22) (w 0x1bf448a891d0e06 0xfd20c5c6911232 0x24b4439892f0f96 0x1f2e0c580291256))) (q (q (w 0x1c3c48ac2490f89 0x1054209892d8caa 0x1c2c1fc891d0e06 0x141c28283f50e0e) (w 0x1b3c43987cb06de 0x62c01480251256 0x1f1425789108317 0x62c48d47cb8b0a)) (q (w 0x148c0cd84ce8317 0xf3c17049118a3e 0x24be1e784749257 0x24de205841105c1) (w 0xfda49cc2490d9d 0x11dc381493b85fe 0xcd422b833d0676 0x22e249ec0570e02)))) (q (q (q (w 0xb8249fc5e10bb2 0x24f40a349418846 0x23942d486e6927b 0x122436784ad0e0e) (w 0x1c242f383f7076a 0xd8c037818b0d22 0x20f422e86ff06ca 0x1c0449e86b506a2)) (q (w 0x1cc472491b9236 0xe0449b83f491cb 0x24b4367493d86d6 0x1c2c1fc84150826) (w 0xda4383850508e6 0x20f41d9880d0fea 0x1bfc22b8703127a 0x117c37e891b08ba))) (q (q (w 0x117437f83f70e02 0xf1c170492d8e02 0x250e2258936927b 0x24b41fa891d0e06) (w 0x17343e5491d90e6 0x195438789390bb2 0x24dc20a84130692 0x1fd4383847907f2)) (q (w 0x247437e83671236 0x117437f847708be 0x2e40a047cb8e02 0x1f2e3e581449237) (w 0x1f2c48e835f0289 0x1f2e49089190dfa 0x14c248cc183092d 0x65c12d491d8416))))) (q (q (q (q (w 0x8ec25785949243 0x17742ec82370932 0x60c49f492d8bc2 0x24fe10d825a9273) (w 0x1c0422b84790e05 0x24dc199836a928b 0x1c0c37e894507d2 0x20f4348889d08ae)) (q (w 0x1f2c38080e508be 0x164c0cf84cc928b 0x24e438789478b1e 0x1ad425689498e0e) (w 0x62c348835b0912 0xe341c387cb019e 0x1ad428389488317 0xec41e4818b06e2))) (q (q (w 0x39441e80cf07da 0x1f2c07086550d9e 0xe34406840b070e 0x1c0c22f86fd128a) (w 0x24b20c5c70108ae 0x1652348c7cb019e 0x60c348492d8336 0x24e435a46918d6a)) (q (w 0x1f2c06786910e1e 0xb8c17e87070caa 0x2514406840b0316 0x1bf438180e10d9e) (w 0x1f2c380845f08ae 0x1a4623e84d48317 0x202a0c5c18b10e5 0x17743dd47cb870e)))) (q (q (q (w 0xe341b4480d8bc2 0x11743ee48738a0a 0x193400749458d3a 0x252649c86a28c9b) (w 0x1f2c4a5c3c707d9 0x104c23c847506ba 0x205400789490d5e 0x1a5428388710c9a)) (q (w 0x384067869d08be 0xe0449e494981ca 0xdac23a894d870e 0xfb24a7c3eb07ce) (w 0xdaa4a8c47906ba 0x25441f4840b0f96 0x2040a18057129e 0x79c3dd8748929f))) (q (q (w 0x117c2f085dd00e6 0x1bbc31e89538d7a 0x160a4aac45f0e96 0x84c4abc5430a96) (w 0x25662f285d90b9a 0x256e16782230599 0x25760bb817903fe 0x1cba4acc9590e61)) (q (w 0x9244ae895911c6 0x1bac36986570e62 0x17842ec884512aa 0x2334397495f8016) (w 0x1bac08581af12b2 0x22f414048cd8da6 0x92439588cd117b 0x1b4c32b87310ce6)))))) (q (q (q (q (q (w 0x17842ec8723107e 0x20fe028800b0bca 0x17942f085d91179 0x196c3a7824912aa) (w 0x4c441f845f0dae 0x50c028895d0196 0xe541c9895f068e 0x39407080cf08e2)) (q (w 0x253c170841307f2 0x20fe20889490816 0x26a466c45f12a5 0x27c0f989538082) (w 0x23943a3495980f2 0x1d2c28186bd0e92 0x1832466c45f119a 0x183616c80011152))) (q (q (w 0x30405f80330062 0x22f2018c0ef01e2 0x1bbc420814300a2 0x1d3c124863d119a) (w 0x176422f86d70cb6 0xc2019c5e50bc2 0x1cc433982490292 0x1c9c36986570c72)) (q (w 0x256401986930e22 0x20fc23b844d0696 0x102c20882e1066e 0x38406783f90826) (w 0xc64a4894f0086 0x1ae439788e90dd5 0x1bba019c6d30e56 0x1d2435e874d11d2)))) (q (q (q (w 0x2114019845f0dae 0x14fc03c81430212 0x140c25083d30746 0xc441a1830705c2) (w 0xc423c847507da 0x25244a7800b0bca 0x84c10e82ca8063 0x82445540338f8e)) (q (w 0x117c3a740bf840a 0x98c0ff40c18e62 0x3be16682cb032e 0x1bc0a1810904dd) (w 0x1bac39581af101a 0x18e439686b903ce 0xa4c4aa85e10ba6 0xe6442a80ef0506))) (q (q (w 0xef4170839b0636 0x11e423a83c70686 0x25244a7803107ce 0x11d2018c0e101ca) (w 0x1a4e1f880f1878e 0x3a393c93705c2 0xe54042416f82de 0x13c1b087c10e4e)) (q (w 0x20363ff84768e4f 0x1c9c41fc4790822 0xc601881450282 0xb34165819704c1) (w 0x21161cc82e08e4f 0x4e2454c0790285 0x117c36948ab8542 0x22243a448bd8dae))))) (q (q (q (q (w 0x1caa466c6bd0dde 0x117c35c86eb1112 0x117c32d4889919a 0x11f42a048cd8cae) (w 0x424089888891cb 0xa4c08e48898506 0x2574393888911d3 0x50400184770726)) (q (w 0x1403e89370826 0x20c01383f5082a 0x1ffc01880e7028a 0x51401383f50822) (w 0x11d2018c03101ce 0x10bc444c4790686 0x1c824a4c2db05be 0x253e401872308ba))) (q (q (w 0x253c04080831289 0x11e4189836a92ab 0x13ac2de495d870e 0x257e2f282e1079e) (w 0x1ffc3f988010702 0x15c4ae830906d6 0x25540a185e5001e 0x253c28285070d32)) (q (w 0x10743a046998062 0x253c1b587cb1272 0xcd41ad886292c3 0x67c4ae84cc90c7) (w 0xf4c3a0858f0b26 0x25843e584751272 0x203c32c886306d6 0x1a64001802b01be)))) (q (q (q (w 0x141428386bb0e72 0x25540a280cf129e 0x1fcc4a746998062 0x24e440749618062) (w 0x107c20e865b0e9e 0x25540a280cf0f96 0x1a6422e87470d7a 0x2584018894f0a0e)) (q (w 0x2574184836a92c3 0xdaa4aec69d00ae 0x2574001802b10c6 0x51434c845d12c2) (w 0x253c28389550286 0x1bc45246998062 0x2cc08c81450dde 0x1af43a381830e92))) (q (q (w 0x253c34c8507101e 0x79c0ec48a58062 0x1bc03f863d12ab 0x1d1c0c188a50286) (w 0x17842ee86bd0e96 0x253c283880f0a0a 0x255431d48a58062 0x17740a1806f00fe)) (q (w 0x60c282873d0bc2 0x229422e86bb0e72 0xc44a78507101e 0x1bb403788a292ab) (w 0x25540598119028a 0x1cec35d87390306 0x17842ee88a508ba 0x253c34c8507101e)))))))) (q (q (q (q (q (q (q (w 0x2cc0a240318062 0x1fbc0b646998286 0xb3c0e282ca8fdf 0x11dc18c8474914b) (w 0x25761e785bc92ab 0x17941c9851105c2 0x1bb422e86ee92c3 0x1ccc085867492c7)) (q (w 0x1ce422e874692cb 0x1aec22e86bc92cf 0x196422e865a92d3 0x1cf422e874a92d7) (w 0x25be189830492db 0x5124b8c37f08dd 0x1e2c3d549738102 0x25d61e9853e8f57))) (q (q (w 0xafa4bbc2890559 0x164a4bcc5d50b8e 0xfc24bdc58f033e 0x1d2a4bec3f70626) (w 0xd2c04e497f8b42 0x15ac44b49818686 0x1d5c2098770912f 0x11da4c1c5f30bda)) (q (w 0x15942f14985872a 0x213e2d2884e930f 0x2626194832f0c19 0x262e18d83110955) (w 0xafa4c6c41307e1 0x17c42f1498f8bda 0x136c13485329323 0x264e0fa852084d3)))) (q (q (q (w 0x2656279837906a9 0x265e01083170081 0x23b24ccc4b90a49 0xea4306499b8bca) (w 0x107c17043a9875a 0x10744a043ad884a 0x21161c988448c1b 0xb824a0c32d09b5)) (q (w 0x267643e852109ce 0x16f24cfc5ab0bcd 0x6c02049a18b4e 0xfda4d1c0a3013e) (w 0x13c1b649a585fa 0x159c2f149a780ae 0x26ae03f836e9353 0x4f24d6c07f0289))) (q (q (w 0x44433549af80f2 0x102423549b1829a 0x26d615282ca9367 0x26de222829b0cd5) (w 0xb624dcc43f0b82 0x73c09c46118c22 0x15fe2bf86c69377 0x1dfc4dec4b10ef9)) (q (w 0x3d404c49bf8d8e 0x26fe4df86c29383 0xafa4e1c081028d 0x145c2c749c582b2) (w 0xf3c1e98474938f 0x15fe2bf86c29393 0x1aca4e5c2e906a5 0x273635a82b30526))))) (q (q (q (q (w 0x273e1f6802b07e1 0xda24e8c15908d5 0x119a4e9c36d004e 0x54c23549d586e6) (w 0x232620188c893af 0x4024ecc19f059d 0x276e06f81450036 0x27764e7830707d9)) (q (w 0xc224efc07f0c61 0x251a4f0c36913a6 0x104c23949e38826 0x279e1bc846693cb) (w 0x11ca4f4c2e907b9 0x3c24f5c349068a 0x64c2ca40f1878a 0x1ac24f6c4c1094a))) (q (q (w 0xb418249ef8aee 0x12b24f8c4a3094a 0x163a3c9c4a30f26 0x15444d049f38972) (w 0x1a1e343889c93eb 0x17bc35f87ff13e9 0x27de3bf85e2913b 0x12da16cc60f05b1)) (q (w 0x63e24a849b031e 0x119a25bc15b13bd 0xfe4235460f8bd6 0x27e6174849493bf) (w 0x27ee2d2810b0875 0x26824fec2b30d65 0x28062ab89ff888e 0x11e2501c43f0b79)))) (q (q (q (w 0x2732502c477079a 0xb224e6c6b10f1a 0x12bc2904a07833e 0x282e3ff89a09413) (w 0x147a506c2fd07d9 0x13c0a24a0f8972 0x15fc3654a118282 0x284e12182c28aff)) (q (w 0x227644e85e90d95 0x622243c16b090d 0x5ac244418982ca 0x85e0b482168913) (w 0x8520dbc167036d 0x5a4109421582d2 0x6e60b381b88427 0x242a3e3c1690f8d))) (q (q (w 0x204481490b8572 0x260e2f889829207 0x1382248c4910a9d 0xb4417844e1891e) (w 0xbbe16882ee85e3 0x1202241c1630905 0x58c242448182c6 0x1216034887882c7)) (q (w 0x1ea22a7c5eb112d 0xa4c3e747a98bde 0xce0b480328f9f 0x6c243cc5ef12e1) (w 0xb4c4c441b182be 0x25862388960912f 0x11ba4b8c5f308d5 0xb541d4498988b6)))))) (q (q (q (q (q (w 0x285622b84388753 0x250bc5770bc5 0x17ec00045f98bf2 0x17ee300816c8003) (w 0x5b2300c60302d9 0x18a430b416d8c0a 0x181631486128c07 0x17fa300c6230c01)) (q (w 0x18542fc45ff8c2a 0xb6630a82d88bf3 0x3a000c60b0001 0x5cc007416582ca) (w 0x5ae0b5800e82e7 0x3a0b3c167001d 0x5c4007416982d2 0x182e351800e82e3))) (q (q (w 0x3a309c6ab001d 0x19a400746158d52 0x188e357800e8c2f 0x3a314c6a5001d) (w 0x1c0bd400f8c5e 0x2e005817a800f 0x120a006c00d02f5 0xb5c240417b85ae)) (q (w 0x58e16b81628903 0x12020bdc48b02f5 0x122c0b144818916 0x120e1a288f282c7) (w 0x2652245c56b0f21 0xe644b0462f88b6 0x1a8e22e884e8cd3 0x272a352c2e306d1)))) (q (q (q (w 0x178a354c4f7065a 0xf1423a46ab89ee 0xe3435486b88d5f 0x1acc15986b08f23) (w 0x1e461b98790909f 0x121c479c5a70a7d 0x179a4b0c2e11392 0x3c44b049958b4e)) (q (w 0x1c0b4496185c2 0x16842f149c98016 0x286619684369397 0x11dc1c983810a11) (w 0x25864b0844b0bce 0x12ce25984b50fdd 0x3a225ac5a712c1 0x1fbe0a181410046))) (q (q (w 0x6da4b0c5890591 0x7040db4a1b80aa 0x2ec0e0c28104fa 0x15d42f14a1d8012) (w 0x22743634a1f8d62 0x244244ec3450726 0xf1c4ba4a2189c6 0x15041e4854892eb)) (q (w 0x289627c89ca9447 0x1ecc2c7849d0bcd 0x21fc2f14a2787b6 0x28ae28185e69453) (w 0xcd2516c4f90bc5 0xdbc1b48a2f80a6 0x28ce28385e69463 0x12842f34a358d72))))) (q (q (q (q (w 0x20044af4a3787da 0x111c3c686b508ea 0x12d42f3850305c2 0x1aec51385e29473) (w 0x289e2d084f9146e 0x102c30687b30bc5 0x289e2d084f9144e 0x1b1427c85690bc5)) (q (w 0xfb41718352946f 0x1b2c1b98a370d76 0x289c1e7855308e6 0x1af42d0832d1472) (w 0xb8422386c509f2 0x92c15f4a27896a 0x12d45138a34946f 0x289c497853e944f))) (q (q (w 0x111c35782e1088e 0x73427546af85c2 0x27fe4ff892f8b82 0x28cc35c845f0d79) (w 0x9f2357c4b50d5e 0xac0a24a278226 0x4c251cc96f004e 0x28ee08881430092)) (q (w 0x11da51ec2a10599 0x169c3574a3f871a 0x290605b83b88d5f 0x32a521c0bd0771) (w 0x4c409a80ab0452 0x11344c24a458282 0x292602881b6948f 0x21c2460c8c10a45)))) (q (q (q (w 0x292e005800d000e 0xb34129824d03de 0xe9c2a14a4d8596 0x13743484a4f8406) (w 0xd144e685c294a3 0x1abc4e6c44b08ee 0x27d41a2847694a7 0xe0451286b894ab)) (q (w 0x295e22586c508e6 0xf7c468c10911a1 0x1c417283a9087a 0xd541a9806f002a) (w 0x18c443f86b9065a 0xdcc1ca83930702 0x168419b86850d82 0x295c23b83f90d8a))) (q (q (w 0x1aec357844b0f66 0x1abc2258a5514a6 0x1ac42b585e2802b 0x1b142d0839310fe) (w 0x1c635789cd0d96 0x11da3d9c1090879 0x1c6357844b00e2 0x1c44fa834513c9)) (q (w 0x56357844b002a 0x52038c20311c9 0xa4c2e140158b4e 0x12f40e281fa91cb) (w 0x138c28f85230b86 0xa0c4c749cd8a06 0x5600a86bc94a7 0x240c07283b507ed))))))) (q (q (q (q (q (q (w 0x141c1c082fd06de 0x1af44b4845f0d72 0x5625a86af002a 0xb84223855713fd) (w 0x12d62d384b51456 0x5425a889d1019 0x77414182cc802b 0x1abe28285e6896b)) (q (w 0x292a44ec23b0595 0x10e252ac24f04aa 0x13dc4fc4a578216 0xc184836e93f3) (w 0x296e19a8a5980a6 0x16742f14a5d93c2 0x29863fe847494bf 0x1702531c7cf0595))) (q (q (w 0x13cc2f14a658536 0x16f40e6895e94cf 0xf3c3fe85e70b82 0x225a4afca6105c2) (w 0x29ae1758a6985ca 0x140c36287910d85 0x1e4635d84770bce 0x1acc196810b0879)) (q (w 0xa9414986c50cd6 0x2984205879094db 0x1e464af87fd05c2 0x21c24afc3ab13d1) (w 0x1f40a249e980a6 0x29c623f84d494df 0xb0a539c59b0bc5 0x167c2f14a758476)))) (q (q (q (w 0x1e463c886bc94ef 0x29e623a840b12d1 0x1e463fe82e10f22 0x29ee27c832d06a5) (w 0x50253ec0cf0289 0x33c06988970f66 0xf741ef82eb05ca 0x16642b286850d82)) (q (w 0xf0435c86bb0756 0x107c32783f90d96 0xb84530840b0f22 0x7fa172c0150d92) (w 0xbae16782cb038a 0x436182e70c21 0x354198832b0f26 0xf7c21e82e301a6))) (q (q (w 0x1a1435b86c107ba 0x424067814081ab 0x1b1424480d507be 0x166436585650782) (w 0x107c32783f90bca 0x298420586bb0756 0xe3400a86c905c2 0x1ff43c8847705ca)) (q (w 0xb964c386ca81ab 0xb8206ac0d50d79 0x35606a87fd14f2 0xb9e0f7828f0599) (w 0x2982195ca250d89 0x35617080d5083a 0x164a198c3ab0d75 0x24bc2de479194ea))))) (q (q (q (q (w 0x11d244bc55b0ffb 0x167421b492f883a 0x4d405680ca930f 0x9c1fb4a618272) (w 0x29e650c86c494eb 0x138253fc56b0d61 0x2a0626d84d5037a 0x28b2541c15312e1)) (q (w 0x29fe36586c514fe 0x1ae2542c3a71431 0x26dc2e14a7f94fe 0x279c36349b7887e) (w 0x29fc2d086c4950f 0x16745164a7f8d7a 0x2a261968a70945b 0xb82545c0e107e1))) (q (q (w 0x10da546c45108a6 0x17f43104a8f874e 0x25761e6895c9523 0x9a421e4a9391da) (w 0x2a561d383ec84d3 0xef254bc2a50599 0x2a661fa83ed016e 0x12ec2514a9b85f2)) (q (w 0x2a7e17c8503153b 0x10e2550c47d0a5d 0x622551c109074e 0x7e41664aa58052) (w 0x19ac554c2a5154f 0x55c0a686b50c62 0x3841fa4aab82b2 0x94c1268a4a955b)))) (q (q (q (w 0xc54188851e955f 0x148c18d85209563 0x2ad60fc85249567 0x169c2ab83b10a7d) (w 0x2ae62ac8540956f 0x292a53fc35114fd 0xb3c14f8abb83e6 0x1ad431888010596)) (q (w 0x193a55ec15302a2 0x53455e86b5155e 0xbe41f64aaf82a6 0x2afe2cc85e6957b) (w 0x2b0625683150949 0x9fa561c37908dd 0xc0c1fa4ac58526 0x9fc10e8216958f))) (q (q (w 0x3843274ac98502 0x21c2565c40907ea 0x11da566c0e301ba 0x2f450e4acf908a) (w 0x9f40df8a1a943b 0x414096810695a3 0x249c567412d8596 0xb741888a98924f)) (q (w 0x2a6e16e8a9a95a7 0x41408380ab0199 0x2b5e2d086bc95ab 0xafa56cc32d06a9) (w 0x7e41674adb8476 0x2b7e0738ac695bb 0x18c2570c37908d9 0x1a1c327807902ae)))))) (q (q (q (q (q (w 0x1aec0a087d90286 0xb601681888fb3 0x128a571c4e30b79 0x1ad2016c4a5005a) (w 0x2abe55781531002 0xb82572c4c305c1 0x128a573c417081a 0xc4c4f84ae9897e)) (q (w 0x10841704aeb8946 0x95c16744298852 0xf341a1877a95db 0x2bbe12b85948ef7) (w 0x12a401481930311 0x2bc617c859507ea 0x2bce2ae82970b81 0x9ec13f80b9042d))) (q (q (w 0x297e52f86c895eb 0x292a57bc1970b29 0xb7c06a4af98aba 0x28b435e40d585ba) (w 0x1ac2516c6c50d92 0x1b245168afb8ae2 0x26de2d489b6945b 0x2bf615382a91495)) (q (w 0x9a40d983af0001 0x11044db86110d66 0x1a1435b86c10886 0x167426a84dd09b6) (w 0x2bee57d86c88c23 0x1712543c4b9150d 0x15b44af4aff95fa 0x2c062e8843692bf)))) (q (q (q (w 0x1b0a581c9ed0059 0x2a3c29f4a87950e 0x2c1e2ba86b0960b 0x140c55a89d10d69) (w 0xde41bd86c70c62 0x2746361846706e6 0x149a55ac15912e1 0x27bc35d4b0983e2)) (q (w 0x170457e866a93df 0x1304585c43f088a 0x2c02543c6c3150e 0x14242f34b01874e) (w 0x2c0450184e3161b 0xd4424984870a7e 0x280e2d386c5065a 0xa0c15289c50d69))) (q (q (w 0x10fc22285c10cd6 0x2a1c2c889d10476 0x2b9c20d864f1406 0x169c53f855107f2) (w 0x7342e049c5945a 0x1afc4e289ee93a3 0xa8c0a986b4938b 0x88c57e8a4b0cd6)) (q (w 0xb84348897493df 0x17042df84dd0692 0x1b0c25f846d13de 0x175c1bc86b10aea) (w 0x164c2d3832d0ba2 0x28b42a8858f12f6 0x121c582469194fe 0x174434886c70972))))) (q (q (q (q (w 0x163c2d386c5065a 0x2c2c53f8a2d0aa2 0x27142a885a712f6 0x1af435f8a7f145a) (w 0x155410785428d23 0x1af4348832a92eb 0x16fc14d84548657 0x1a462d3855113ea)) (q (w 0x16fa4e2c15308d9 0x290c2a049ef89ca 0xa3c1644a038a7e 0x2a1e18884789487) (w 0x130c2d383511619 0x108c2a8858f097e 0x29fc516832b002a 0x1a9619386a48657))) (q (q (w 0x424516c07f0285 0xf74352843694ff 0x1b0a580c3f90d4b 0x1b1427b887f0972) (w 0x141c17e84a2960b 0x1fc34381449617 0x55c3ec86311362 0x1f661d583dc8d0f)) (q (w 0x26c61b4831313c1 0x11ac343c3db0d0d 0xcac35c841b0c9e 0x2c02586c3f90d7e) (w 0xeac2f189d509da 0x167458686bb0ade 0x1b2435f832b0d72 0x1252580c6bd07f2)))) (q (q (q (w 0x1fd417186c308fe 0x157c2c94b0d86d2 0xbfc3ca83f48abf 0xb742ad89468f2b) (w 0x6160c286b0961f 0x1242588c3c905c1 0x86629685330432 0x4ba589c55b05c1)) (q (w 0x2c0c3614b1580ca 0x1b142448b0509ee 0x2c0457d8a5f09da 0x225e44b82e094bf) (w 0x11b2580c31b0b1d 0x1aaa582c37f02a2 0x297c35e4b178b36 0x1e544f4836e94bf))) (q (q (w 0xbc24f4c2fd0fea 0xbc61ef83dd002e 0xbf44f480b707e9 0xbcc54c49e9941a) (w 0x1441b64b1985ba 0xfd4566864e9637 0x622566c3f90812 0x6541b78b1d804a)) (q (w 0x2c2c28382fd095a 0xcac35c8b1f8912 0xdcc23386be9643 0xc0c44b219642) (w 0x12b40ca8b21159a 0x1b2c35f82fd1616 0x1ae4283848914be 0x166c3524acd8656))))))))) (q (q (q (q (q (q (q (q (w 0xcac35c85070d8a 0x27542b286bd0756 0x27561958a348d4b 0x220436486a50d75) (w 0x297c36586bf159a 0x28d61d383f68d4b 0x1a94355c6ab0d85 0x1b2c2b286c50b36)) (q (w 0x292a352c6c914be 0x115252fc2a3053e 0xa4c5314acd85ba 0x2c8e52f85c09643) (w 0x1a1c4f4841b0c9d 0x95c16546878a0e 0x2c9e19e8930964b 0x1f3a4eac5a713a9))) (q (q (w 0xa4c16582cd03da 0x2cae11d82329653 0x2cb61d885530a7d 0x1a92583cb070d85) (w 0x28a24eacb0713aa 0x275636289d515ae 0x2b5e24b801905dd 0x12e43fa833f0a3d)) (q (w 0x1b12583c3830a0a 0x232a597c5e309ee 0x2041b648cb8706 0x24d61c489349663) (w 0xfc2599c1f51495 0x2d43e34b35876a 0x2ce64ae82e0966f 0xdba59dc5051329)))) (q (q (q (w 0x28be17e87f5145e 0x2cf616d82df0855 0xdc459fc0570285 0x2d0e18f842a9683) (w 0x84a5a2c2f31461 0x8ac1654b47843a 0x2d2e25e89929693 0x27525a6c2110501)) (q (w 0x1a9419586b91676 0x275619e893c8d4b 0x1ad433582a51499 0x2aac327815b02a2) (w 0x2d3e25f858e9557 0xef25a8c30106e1 0x8c4d28b53878a 0x27a41b7805310e2))) (q (q (w 0x27a617e85070fea 0xbf41fa80b71419 0xdcc4d5863096ab 0xbf4363846f10f2) (w 0xcac35c86bb0a0e 0xf3c5064b578d7e 0x145c17085c50792 0x65457e8b1f0706)) (q (w 0x122425684a3153e 0x1114335843f16ae 0x141c35f86a50d7a 0x1aec19586b905fa) (w 0x2ec05989a4953f 0xebc00c8000963f 0x6cc24b84950c42 0x1acc25784e104d2))))) (q (q (q (q (w 0x136c4db851f037a 0x28c419384e309aa 0x110c34286b706d2 0x141428586bd0b3a) (w 0x6362847f09ee 0x167454f8b2f0d85 0x6f635e8afb0d92 0x128c1fa81951549)) (q (w 0xfe428382fd095a 0x10cc0c2861084d3 0xc3c2c7854b0a5a 0x125424d86cb095e) (w 0xfe435286bf137e 0x167436184f708fe 0x12c454a8218830b 0x18941778019092e))) (q (q (w 0xc3441482d90c0a 0x1b04363818505c6 0x1a9422084430d6e 0xfe419586bb0d7e) (w 0x167436184f708fe 0x25ec4e38afe8033 0x2b2c36541858ab6 0xe0c1c482e1030a)) (q (w 0x1114335843f0002 0x2a02000c3f90d7a 0x63c2be852d0866 0xc3c16c861b0c3e) (w 0x142c00082e3092a 0x1b0c27b847f0032 0x6f4362848904d2 0x1adc36086bb15f6)))) (q (q (q (w 0x1104221832b0d72 0x1a9435e86c90b3a 0xc7c3c940018d7e 0x1e7425140198946) (w 0x4da0c2c5070972 0x17142b1822d0f66 0x138c193834115fa 0x28c41b484bd05be)) (q (w 0x1b2435e859d0946 0x10fc3ce85070912 0x28a40c284450cd6 0xeac24486a50b3a) (w 0x4364856f0d7a 0x61619586b90d7e 0x63e16f84e311d9 0x1aac35f87a10309))) (q (q (w 0x42b7859d0d8a 0x16520c2c6bd0d92 0x28a20dec4c104b2 0x2c0c25c82698b3a) (w 0xcac35c85070912 0x11fc10c42ef8d92 0x189417786c30d8a 0xffc44083fd05b2)) (q (w 0x15bc1d5818507f2 0x11042ce800107b6 0x1adc36086bd0886 0x636486a50d7e) (w 0x61628382f515d1 0x216cc1910311 0x15442bf42ef932a 0x2b5c3be430d8a96)))))) (q (q (q (q (q (w 0x12c420383ff02c6 0xcac363877f1396 0x180c36180010a52 0x1adc20388290c0a) (w 0x1afc22184410d82 0xed410941638d4a 0x14fc2a082a7061f 0x169c21f85c11372)) (q (w 0x1a94222866b0002 0x58a1fec4870d7e 0x154418686cb0ace 0x13aa0b1c6c30002) (w 0xaa4501830d85be 0x58c4d085c107fa 0xbbc2838505090e 0x169c21f832b0d72))) (q (q (w 0x1af4222866b0002 0x1aea000c6bf0d4a 0x15942b786cb0d0e 0xbbe1d583de82c7) (w 0x27a448186bb14fa 0x58e36481630d7a 0xc9c17e83310879 0x1fc2ce836d06de)) (q (w 0x43c099433194fe 0x193c35a80c3054a 0xcc4318815702b6 0x19ac232843f02c6) (w 0x1b2435e86a5088a 0xcac35c86bf0002 0xb3412981fe82c7 0x1ad440082a50596)))) (q (q (q (w 0x18c40ab815b0c9e 0x21c419a8b508663 0xff64818a2d0222 0xbf435d8a7d07c1) (w 0x1ad2203c37105c6 0x101c25b8095152e 0xe141fe8009066a 0x292c0e485c4812b)) (q (w 0x95c12682530ac6 0x1ad415282cb059a 0xe940ab815b0c9e 0x2bec23280950c62) (w 0x11143358163087e 0x1afc00086a50d7a 0x2ab204ac32b0d72 0x43c09f41638f16))) (q (q (w 0x26c0cc8afc874b 0x269c02e8135013e 0x2bec04a89f687fb 0x265435e86c90b3a) (w 0x17141168138812b 0x7c40fb8afd1496 0xcd427183410a46 0xe4403f836d07fa)) (q (w 0x1af4222866b012a 0xcac35c86a5087e 0x25455586310d7e 0x2aea04ac6bf0002) (w 0xb2c16685c1044e 0x1e9a1fec2a51002 0x43c0888871096e 0x1ad40ac864f145a))))) (q (q (q (q (w 0xcc4557866b07fa 0x17942828aaf0cd6 0x1a9421f8001012a 0x619586b90d7e) (w 0x9a204ac3131461 0x420986bb0ade 0x1af443f859d05ca 0x3543fc42698d92)) (q (w 0xb9619586b90002 0xb94198c2db0129 0x3543e582690a0a 0x9a619586b90002) (w 0x147c172c5b50b1d 0xff623987ff0986 0x3543e5826908f1 0x2654000832b0d72))) (q (q (w 0x1b0c2768a1e8003 0x436285a10a0e 0x635e832b0d72 0xb2a134c5050661) (w 0x66c2c6832b94be 0xb2a198c5230a3e 0x101e27285b314aa 0x17ac36583318662)) (q (w 0x17bc36385f30d6a 0x12c62ae859288cb 0x7bc525846514aa 0x101c291851f0336) (w 0x17ac36585f30d6a 0x2c8a232c5ef0d8e 0x170225bc4c50b0e 0x7d45258a5f0aba)))) (q (q (q (w 0x12dc28f852509ca 0x297c1a485be896f 0xc7c262858705c2 0x29542c8457d879a) (w 0x15f428f85b509ca 0x1b2c2f986b5096e 0x11942f786c70bd6 0x17042718b128aff)) (q (w 0x130c2628a5f0b86 0x292c2ae85968c23 0x149427281f514aa 0x7bc57c461b8a3e) (w 0x187e52f85230b7e 0x139428c8a550591 0x186c2628a5f0c3e 0x1ad4232857f0c3f))) (q (q (w 0x1b1c2f586cb0be6 0x297c16444658bde 0x15fe28e858d098a 0x297c525855d0b89) (w 0x15fc290899303de 0xb322bfc4070ef6 0x188628e84c514be 0x14842ca81ef14a9)) (q (w 0x1886203857f0c42 0x1a162e1899314bd 0xb8452a83cf0b21 0x184434284e309ca) (w 0x17cc35a83190ef6 0x17bc36385eb0d96 0xf4c170468588ca 0x184452f83430b7e))))))) (q (q (q (q (q (q (w 0x184618d8517098a 0x297c525855d0b7d 0x1a1e290899303de 0x165c352c5b70591) (w 0x1a1c28d84e514aa 0x119431086850c22 0x17ac36585f30d6a 0x119635f85ef0d8e)) (q (w 0x145452f89610b7d 0x143e2f284c50a1e 0x2954525855d0b21 0x164228dc1ef03ea) (w 0x146c2728a550d4a 0x16f43bd858e8c43 0x42c222843a8d0b 0xa94149866b0d66))) (q (q (w 0x1ad42e3877b0b86 0x2b4c35d46a58be6 0xd0c4c382e10756 0x95452f85c3087e) (w 0x156c36486a50b2a 0x188429386850aa2 0x1b14196850f0a36 0x1b2c36384650bca)) (q (w 0x17cc2f585ef0d6a 0x119635c86bd0d7e 0x1ffa287c10b0d45 0x11e423b851b8846) (w 0x17a436584650c43 0x66c16746858002 0x161c2e28a5f0d4b 0x257c36146ab8b1a)))) (q (q (q (w 0x1ae424489f10d83 0x1aac361c6c90d76 0x104c3bd8015068a 0x1aae1fc83190c1a) (w 0x1aac3bec7ff08e9 0x17a436585f10d6a 0x11d23cec0010d8e 0x17a4365858f0b5e)) (q (w 0x1e7418d85e70002 0x1b2c35a86850d56 0x1af436385e90be2 0x1b02342c00108ca) (w 0x1aec364851f0972 0x1834209801509c6 0x1af41fe83f90846 0x20321fec4650d72))) (q (q (w 0x15642e046ab863e 0x1e762e384368d83 0x1b2451584870a8d 0x86c3ce83a70756) (w 0x10fc2d885b50596 0x297c52586bb08ee 0x13940fa832d126e 0x147c29286c509c6)) (q (w 0x1b2c2f686b50d56 0x15642df46ab8002 0xff435584788f3b 0x423286b90d7a) (w 0x276452f43fd8d0a 0x1b0c28e85170b8a 0x102c36585ed0d6a 0x41fc860d079e))))) (q (q (q (q (w 0x5442284470726 0x111c23a46ab8732 0x11d23d0c8450d87 0xff442284470d56) (w 0x423286bd0d0a 0x1a161d5898687fb 0x7bc59946ab865a 0x280c2ac85b50a4e)) (q (w 0xc7c35d86ab0d92 0x10fc22387ff0822 0x140c362848708ee 0x17b42f486b50d8e) (w 0xff42f286210d96 0x1af435c800108ca 0x1aae000846508f2 0x1aec2e183ab14d9))) (q (q (w 0x1ad43068413068a 0x1b242f485f10d96 0x1dec33480150d8e 0x179400085c70632) (w 0x1fe62a88b008f67 0x1ecc23a4881802a 0xff435586bd0d72 0x29e2481c00108ca)) (q (w 0x1ffc56986bb0756 0x22043648903087e 0xff435587b30b8e 0x1af435c800108ca) (w 0x17a43d086c69103 0x1aac3d988810d96 0x435c846507fa 0xcc425b43fd8d7a)))) (q (q (q (w 0xb841a4851e8663 0xf34134857d08cb 0x26c225bc5050662 0x130c170833d161a) (w 0x1b2428f84af0972 0x1b1425b85a7080e 0x172c2e48331079a 0x17ac36585f30d6a)) (q (w 0xcc62f786c70a0a 0x19ac234c44508d1 0x2aac2ad85c1054a 0x1dec2bf863105c2) (w 0xdcc1c883830712 0x1ad435e83f90662 0x14142f586cb0be6 0x292a198c5ef0d8e))) (q (q (w 0x148c0f78a550962 0x187c30d8407098a 0x25ec52f85c4896f 0x95452f4407880e) (w 0x101c30885c10b2e 0x15f60678234880f 0x1a8c35d457f9266 0x42c358820b0afe)) (q (w 0x164c36486b30476 0x15fe21f85a70b52 0x1a1c2cb84e514a9 0xf1c335857f0c22) (w 0xb842ad840708a2 0xcc425b83830712 0x1ad436586c70a0a 0x17242f985eb0bde)))))) (q (q (q (q (q (w 0xcc61fe86bd0002 0x101e1a48a0f1361 0x108c30687ff0fed 0xcc435f83fd096f) (w 0x17a451f86c68aff 0x42bf86cb07fa 0x9a43ff83310d7e 0x1b2c2f486c7071a)) (q (w 0x1afc1fe80010afe 0x1afc1fe87f30662 0x12e425140018662 0xff61c0860c8663) (w 0x18922bfc2550b29 0x161c28f46118bf2 0x187e11382ca8c37 0x16fa312c1c90b7d))) (q (q (w 0x8ac2c84687844e 0xc7c0cd84d08d47 0xa405b81648d57 0x1b162d086de8d67) (w 0x1b2e36f84f90da5 0x1ece3db82fd0f71 0x1b923fbc10f1029 0x1114236424b8496)) (q (w 0xfd41e287989103 0x1fda481c93b05fe 0x116423747f78222 0x79416049338802) (w 0x77c0f085fa92c3 0x113422482e09373 0x27a62d58a2a937f 0x29da4f8c4451505)))) (q (q (q (w 0x87414049f78ada 0x2c40a4a1f84fe 0x111c2e14a29801a 0x29b62d38a2a94bf) (w 0x269216cc02505b1 0x13ec3584a77876a 0x1c5144a798dbe 0xf3c1e2853e9453)) (q (w 0x29fe1e283b894fb 0x2a0637084ef0dbd 0x170a54ac21d0b81 0x44c0a14a9f8b52) (w 0xc4c0158308954b 0x29061e28a409557 0x170219dc33b0669 0x46440a4aad887e))) (q (q (w 0xe3c23b4aaf8236 0x2b2e12982ce9577 0x9341654ad783e6 0x28f257cc29d15d3) (w 0x84413e4a3d83da 0x2bf614e82ca95f7 0x26c04f8199132d 0xa8414e8a2895ff)) (q (w 0x4d405681389603 0x68419189a29607 0x15542a043238146 0x46c0db49a3841e) (w 0x7142914b0d84f6 0xbbe2b782ee9647 0x4c409981cb00d5 0x2cce196843a965f))))) (q (q (q (q (w 0x2d4612682531451 0x7625abc1af09ad 0x88410b4b5982fa 0xfb435983f496b7) (w 0x2d401181688d67 0x2d7e0c188ba96bb 0xafa5b0c1af09b5 0x17842e68b638486)) (q (w 0x2d4c1fa4b658512 0x2da617f893b16cf 0x1ec45b5c0e70d41 0x5140a188fd0236) (w 0x2d40b44b6d8de2 0x14fc110821296df 0xcec1b74b718a92 0x2dce18983068677))) (q (q (w 0x8e25bac3f707e2 0x14742c74b7782fa 0x17842e68a1296f3 0x17642f088ba96f7) (w 0x2d060408b409177 0x2df607380e50d39 0x5140a08b1f1135 0xbf42838b4116fa)) (q (w 0x6225bfc7b1114e 0x2e0625184ad032a 0x78c3a583910c79 0x44434e4b8383ca) (w 0x384545813f0176 0x18f432d867700fe 0x2e160ad815902a6 0xfc45c3c0bb1135)))) (q (q (q (w 0x3843f4841b028a 0x90c122865b0e9e 0x2d9433b47e98f62 0x210432d81110dde) (w 0x5140a180e116fa 0x26b2445c2b91116 0x56c5c2863d07d2 0x196a5c2c2ff1116)) (q (w 0x3844458b8982b2 0x2e1c1fb488b81ce 0x2e1444581450282 0x1d0c3d888a70fd2) (w 0x17742f088ae8fd3 0x169c3a6488b8d7a 0x179c11d82330416 0x2ec1fb83671116))) (q (q (w 0x226c5be814111fa 0x17642f0806f0102 0x1af40c187b1114e 0x1fa40c58b7f11f6) (w 0x1784404488b8dae 0x33c35e81830bb2 0x243c3a448af828a 0x1bbc45782cf03ba)) (q (w 0x5140a180e71082 0x60c3f4818b1116 0x1af45bf88fb0dae 0x1fa63d885dd0bc2) (w 0xb3c0ee890f0ea9 0x2db435f85dd0bc2 0x201c40487e908ae 0x17642f080e701ca)))))))) (q (q (q (q (q (q (q (w 0x60c45383510f62 0x20263f484570d7e 0x9bc445c1af0ea9 0x8ec1658283115f) (w 0x226c08488fd046e 0x178440481450282 0x1afc0c185d30bb2 0x22ba404c7e908ae)) (q (w 0x22be35f85d30bc2 0x169c119820b0eb1 0x22bc14182cb0476 0x2ec1fb83670bce) (w 0x50444d810911fa 0x60c40480cf028a 0x1ec445385d90bc2 0x20263f484570d7e))) (q (q (w 0x22be0728b1f0281 0x1a84487c0e70289 0xbf45a088af1136 0x115c3d888a70a0e) (w 0x202436c48af8fd2 0x1fa422b88af11f6 0x19e40a58b649013 0x1a8432e86d90222)) (q (w 0x50c5b680e701c2 0x115c3d8889b028a 0x226e404818b0fd2 0x78c457c14f12ed) (w 0x23f4087863f0cf2 0x3940a2814100fe 0x1ec445385cd1136 0x62c3f484570d7e)))) (q (q (q (w 0xf141fa45cd9012 0x241a3d8c2ff1276 0xe4431f47e982aa 0x20260f281e30eae) (w 0x221a44dc88b0de1 0x65c16548878a0e 0x23ee0728140914f 0x193247ec31f0955)) (q (w 0x12b2483c65901ca 0x6bc3cf493b85fa 0x2d9617e8b8092ef 0x115224dc47d0935) (w 0x2db62e085bf0692 0x284a5bfc54104e6 0x7740ea4a1383ca 0x2e1e0c18498970b))) (q (q (w 0x2e2e18f831507e9 0x2dca5c6c1af04d5 0x2dce1fb83f1004e 0x2e3e01280270959) (w 0x2e4616d87c11689 0x2e4e001800901d1 0x23c25cac1830ea5 0x1292478c50505ee)) (q (w 0x5545bd4b978972 0x11e422487ca96f7 0x36c06f869c9733 0x2dec3fd865a9737) (w 0x2e7622e894f0b9a 0x2e7e03f8b9b0289 0x2e7c4b580d71175 0x11744a78b9d0c7a))))) (q (q (q (q (w 0xdbc0d089969177 0x2e7c28285250142 0x2e0c31e896d00fe 0x22ec0ee81e303ca) (w 0x251245dc45d129e 0xdbc01589978166 0xc44a781450286 0x1bc0ec4b838b9a)) (q (w 0x7742ee85e11706 0x35c45c4b9d859e 0xff41d6874f12d6 0xe0422e85d90bc2) (w 0x245245cc94f0b9a 0x4b43a7896b0806 0x117445c84750b2a 0x253c2e6838d12da))) (q (q (w 0x5144cb81429173 0x12ac48ac35f0602 0x66c0cc88b912ce 0xe341c782eb0322) (w 0x1c0401882cf173a 0x11744a785cd1176 0x22ee48a894e9173 0x12240d785ab12c5)) (q (w 0x1bc48ac1d70e92 0x17842f3833506e2 0x22ec256894f0bba 0x18f40f383810a0e) (w 0xe344b6845d071e 0x60c4b3894f0b9a 0x221a45dc8b902fa 0x20342e649978106)))) (q (q (q (w 0x23f25cec8bb101b 0x5f45ce850705ea 0x253c45c818312ce 0x22e62e688bb08f2) (w 0x170a45dc5a90b79 0x22e436b48fd89d2 0x20c0a148b988ba 0x12de25b87f2973b)) (q (w 0x53c46e4ba18b9a 0x2e8e17a87fe91bb 0x43c4b188dd0ced 0x50404188051082) (w 0x20164a78803028a 0x20145cd8b7b12d5 0x22e411d845d03c6 0xdaa402c18b101e))) (q (q (w 0x183419e834b15fe 0x2e7c23c847704be 0x201431e807f071e 0x22e422e894f0b9a) (w 0x1fc1c78b8284bf 0xdc2402c94f0b9a 0x1a7401588dd866a 0x50c5c180b30702)) (q (w 0xc422e894f028a 0x1e4a4b1c5cd04be 0x1d3c3e28967122a 0x17742f083f907fa) (w 0xe1c22e85e70476 0x253c2e6838d12da 0xd7c4b681e70fe6 0x1bc2e68031071a)))))) (q (q (q (q (q (w 0x2543ff435f929e 0xd7c23c84770896 0xc4402863d12c6 0x11744a785cd04be) (w 0xcf419a425f9172 0xff60e8800a86bf 0x2040758b930289 0xc2212fc94f04be)) (q (w 0x1fec2e645dd8626 0x117412f865b129e 0x1f16088814284bf 0x14ba12fc25f12d1) (w 0x130c28f480588fe 0x1b3a48ac5051173 0x1e363c688439086 0x1b624b1c5ef1585))) (q (q (w 0x29f4501496d972a 0x2bfe08981409587 0x1cca5bdc1970b21 0x96a5c1c6d70aee) (w 0x16a44724b9581c2 0x2c003861291cb 0x2c003868c9737 0xacc00687cf173f)) (q (w 0x2e9612682531452 0x2e9e00580070d39 0x10ea4fec2b713f9 0x1b7a5d4c5e10baa) (w 0x2eb65d48bab865a 0x1b5a415c82b1749 0x345cf4ba5888a 0xacc15a86b0975f)))) (q (q (q (w 0x9e42d582169763 0x10940804bb384fe 0x51400a80cd0036 0x2c1200ac0df01aa) (w 0x85c00a86bf136e 0x21c433585a904f6 0x2ecc08d81130d7a 0x293436385e10b9e)) (q (w 0x7240f68631105e 0x170a00aca4b037e 0xadc5d640d5887e 0x16a406a88d30da6) (w 0x42455786d701be 0x6fc0e4882f1766 0x209400a82b716a2 0x93441582c51762))) (q (q (w 0xf1c1de401584a6 0x20961be8ad88c63 0x1c005800d0fd5 0x17842ef88249057) (w 0x5600a878c904b 0x25024dbc32d0e01 0x46c3f54a4d88fe 0xdec2364b058232)) (q (w 0x1c041d586fe975b 0x2ede5608304976b 0x1bfa5dcc2b30d9d 0x9ea5ddc70705d2) (w 0xb8c2564bbd8446 0x2f060a88880977f 0x2f0e2f085df06b1 0xee25e2c29915e9))))) (q (q (q (q (w 0x23fc2b14bc7878e 0x17943e481b691ff 0x2ee65dc86e68f93 0x1cb25dec21b1779) (w 0x1a825e4c37b06fe 0x2f2e378811b0232 0x2f36335814d0c9d 0x2f3e2f085d50871)) (q (w 0x2f4634184090c95 0x2f4e3a784090cb5 0xd5a5eac8450a49 0x1ebc5dc4bd786fa) (w 0x2e7c1598a288f5f 0x1bc4222866e8567 0x213c15a86cc973f 0x43c47d42b593fa))) (q (q (w 0x11dc1a381389773 0x43c0974bd9889a 0x2f761da8b7497b7 0x1a47dc11911f5) (w 0xb325efc24f04aa 0xadc52a4be18526 0x2f8e12a824f1452 0x14225f2c21704f9)) (q (w 0x179c13d853d0952 0xf142c683bd0b56 0xb6401383f707ea 0x23ec07388d3028a) (w 0x2abc15b887097cf 0x6fc5d9811b17ce 0x93c17388fb059a 0x1e3415a8be3051e)))) (q (q (q (w 0x2f9644f8be497c7 0x1af635e82b70dad 0x21c643882b71029 0x2f9e35f82b70db1) (w 0x16fa57dc5ab15f5 0x9840ff82270a26 0x39c0a2807d04c6 0x9fa5f4c1970b52)) (q (w 0x2fae08d814300a2 0x2fac4388be90bcd 0x5414985a9059a 0xad447d8be30f1a) (w 0x2f8e0df81b690e3 0x9e25f4c503090d 0x6dc13c4bed8436 0x1b8415b86c697df))) (q (q (w 0x1b5415b86ba8d8f 0x2fce5c981b697e3 0x9ea5fac3ab179d 0x86c5f98bf78b52) (w 0x2fce438801502f2 0x2fe60a18b5d04f1 0x2d760a18b5d04f9 0x98452585510c49)) (q (w 0x1e3400a82cd032e 0x65c0df8a4a97f7 0x2fec10b827b059a 0x1e342d48b5d0166) (w 0x545f988711726 0x2ffe2a885be97fb 0x21e62f0840110f1 0xdf4600c07306ad))))))) (q (q (q (q (q (q (w 0x300e2f085df05d2 0xdac29f85530f95 0x300c3698863090e 0x300e2f382b70dba) (w 0x1b7c36980731049 0x300a412c2b70a0e 0x2f9c4128bcf074e 0x85c06a85e710f2)) (q (w 0x42435e86c704ee 0x2abc015813b0166 0xadc089866d0292 0x7b43198bf917ee) (w 0x28a417381bf0392 0x1944166819704c2 0x1e345f98bfd056e 0x21c400a8b9317e2))) (q (q (w 0x9e405a8bb281ab 0x9de23f86dc84c3 0x177c0f78bd70dc1 0xddc1ab46c78bc2) (w 0xf721bbc5e10bbe 0x2ea419783290752 0x1b94556840306ee 0x1b1c0038bdf044e)) (q (w 0x19442f085db05d2 0x4436d8689002a 0x20943704011832e 0x18cc3588a2b0bce) (w 0x2fc43c680110dba 0x1b5c557810910e2 0xba45e140118c66 0x1b7c256832d0dba)))) (q (q (q (w 0x442f285ab0912 0x94013807d0da6 0xb340a288d300de 0x21c45f8878d01aa) (w 0x1e3414986d7155e 0x50414980d48023 0x463c68011004b 0x2fec0bc81b71779)) (q (w 0xadc3c6811b0526 0x2fd436440d58022 0x4244388bf101aa 0x16a400886bd056e) (w 0x295411388e08653 0x20042e0847501aa 0x11145f385a90526 0x1af43358329087e))) (q (q (w 0x4415b878d0226 0x44012878c8023 0x965f58b5c8023 0x1e3206ac0730c65) (w 0x22c407f43298526 0xcbe06f8037020a 0x1e3400883290595 0xca614682ca8023)) (q (w 0x16fc1bbc34909d5 0x1af611383a98b82 0xb2a363c19901fd 0xd2c03548258526) (w 0x50243cc12f0266 0x95416748b181d2 0x16ac05d854294ab 0xddc2e04aad95f6))))) (q (q (q (q (w 0x16a435e82ca86ef 0xe6c17046bd851a 0x1ffc22a4afb872a 0x2d761e98a8d0686) (w 0x4021d0c2df0741 0xa4c1644ba98072 0x23d628188f49787 0x2d762df8b5d0b85)) (q (w 0x2f3e25c85030a41 0x295a5ebc45f15b1 0x140c2674a578b4a 0x16fa5f3c5230a4e) (w 0x2fce2d4855d052e 0x2ad244fca1b113d 0x11ca50dc4630b9a 0x35c4714bf5908a))) (q (q (w 0x2fe61d5853291c7 0x16425fdc2230b21 0x2fec2e24bfd84aa 0xe741704bfb8aba) (w 0x30162b684949807 0xef454c8005060d 0x301e15385c0860f 0x1492604c31f09a1)) (q (w 0xcf45184c0b8a0a 0x30362f289e10612 0x303e54682a90b89 0x1342425c5a71095) (w 0xcb439d4c118636 0xffc201865c9827 0x199c200875a982b 0x102432c4c15982a)))) (q (q (q (w 0xb7c1d14c178e6a 0x305c3a04c1985ba 0x111452b4c15982a 0x306e05d83f0982f) (w 0x30761f6831513b9 0x1f8260fc31d007d 0x18a2610c2db075a 0x93c5ef800b001a)) (q (w 0x169c5ff4c2384aa 0x1b5415786fe97ff 0x101e5938406984b 0x309e0fa81ef1451) (w 0x30a637083790da5 0x28a2615c04d00d9 0x12aa616c1ed03e6 0x102c3e54b5996b2))) (q (q (w 0x24dc23c4c2f88ee 0x211457d81fe9863 0x30d627d87ba9867 0x30de14481530581) (w 0x30e606d80df1029 0x120a12fc3db04bd 0xc42e644838392 0x29061f38a408063)) (q (w 0x2bca318c0bb0c61 0x140c5074af38b52 0x2d2e2818b4a941f 0x27225a6c5ab1699) (w 0x16ac4d149c9801a 0x24561c489149347 0x29ba177c45d05dd 0x141c49d4c3b81be)))))) (q (q (q (q (q (w 0xace00682b29277 0x2b4a354c45f0d51 0x117c4af4ad38632 0x30f620b8a9a92bf) (w 0x9a23ecc56f0fb1 0x116c4b142698632 0x2b862f78ae092c7 0x284a5abc5a316ad)) (q (w 0x141c5b24a13855e 0x1af60bc86bc96cb 0xcba464c5771191 0xc4ac432f82ee) (w 0x299e2f78a6692b3 0x10f251bc5eb146d 0xac40eb4c3f88ba 0x123624684b29883))) (q (q (w 0xf72259c4f917ad 0x17ac2374c4388c2 0x27fe2d389fe988b 0x2302623c2b10f45) (w 0x16a45bf4c498bda 0x312e22b846a96ff 0x2b1249ac5051269 0x11743ec4ac58b52)) (q (w 0x2b8622d8ae08fb3 0x2d5a556c2111559 0x141c5174b5789f6 0x27c622b89f0945f) (w 0xcba509c5f11425 0x13e44a0432f800a 0x116e22d8a66989b 0x28da512c45f1449)))) (q (q (q (w 0x15b458b4a3782b2 0x117622e868494cf 0x29ca342c5f1188d 0xdec6004a738ade) (w 0xb2222cc45905d2 0x98c5214b17844e 0x300602b83349487 0x26f253ac02314e9)) (q (w 0xa7c16549bd89e2 0x3140878878988f 0xb2a062c009053a 0xc44846878d0e) (w 0x11e2448c14710f3 0xc7c23c4c4f8c1a 0x314e1748c4298a3 0x19c262ac0bb0a91))) (q (q (w 0x2b042684c57829a 0x12c04d4ac1894a 0x12e42c84c599152 0x23c604188f098b7) (w 0x1c9262ec4871405 0x30fa62fc63f06fa 0x343114c3f8756 0x12b2630c0070016)) (q (w 0x2d242c84bb7976e 0x1d0c17787349693 0x169c55c4c638eb2 0x31961e483f09573) (w 0x2fba633c34d00d9 0x170a5f7c0090166 0x23fc4f74c6989ca 0x113449b4c6b89ca))))) (q (q (q (q (w 0x2c006816a98db 0x340b24c6f800e 0x31ce23f853298e3 0xbba300c6010c11) (w 0x16a42df460981ae 0x24c247fc8ff18eb 0x31de1f883f70626 0x31d263cc40305dd)) (q (w 0x158a1bbc5a906ee 0xddc2d488ff061a 0xc340e488fe861b 0x11d40cc812c861b) (w 0x17941984c7b859e 0x2ff41278c6e8663 0xa5c13e4bfd8b22 0x443294c7d8b52))) (q (q (w 0x96c2c94c7f9762 0x320e20984789903 0x241e1ed80e7120d 0x1c005800d0c99) (w 0x16ac50e8542990b 0x2c0038628990f 0x1c0b34c89801a 0x1c34a4c8b801a)) (q (w 0x1b4a646c00d0016 0x9ba647c7290306 0x15d448c4c919762 0x1d8248cc4fb08fe) (w 0x2649c4ff09f6 0x2ec461a484f909e 0x325e23f8b56992b 0x2ec45258b8d1911)))) (q (q (q (w 0x2e3264cc20b0b3e 0xa0c64c4b8d9762 0x212c5cd8293175e 0xa8c0068c6f1392) (w 0xa8c51482cb053e 0x164264cc2cb053e 0x13ec26c4c9b8aa2 0x1bba64ec5a3035e)) (q (w 0x173433786f108d2 0x1c94196874288d3 0x32862d1826e993f 0x328e5d882b70d99) (w 0x2952446c59f1119 0x326664c8ca583ea 0xb2653c7ff08f5 0xa4c5fb4ca98a06))) (q (q (w 0x15d40c188de97ef 0x2fdc5d78cab856e 0x59c305884b1736 0x31bc514823b02d2) (w 0x32b664c824f04aa 0x32b2657c29318e9 0x326412a824f000e 0x326412782550016)) (q (w 0x326412a824f001a 0x32c625c8ca8995b 0x93c12a8c6f195a 0x9541278a4b1932) (w 0xc999932 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6308741166),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,1531967),(10,12416393279),(12,74962256325246109492125894),(18,1126003273486254231),(22,1071984270166999208),(24,16040599647),(25,106115355795602),(56,1126034063569477683),(74,8781627574567988461769),(95,16616688732438838669006218255830958086),(96,136353267253343),(98,7121258458552978268304),(106,648561780674912271),(119,9150666030585996312720),(120,15101239507),(150,8154433764214355206280),(174,531485236149411875),(177,118211191816345),(178,91819019944070),(179,94018043199622),(180,98416089710726),(181,124804368777350),(182,14905419600110310195234),(183,92918531571846),(184,95117554827398),(185,99515601338502),(189,194621209362531),(194,1121523315976560841),(196,11275657350),(197,12885680192),(199,9224489062619445690573),(216,2170465435547780508135207559380998),(219,11544125578),(220,12483649674),(222,1121523315305160857),(224,1126002723126460554),(265,102266662445202),(266,133053390684339),(267,133052988022930),(268,921064265893571236389595021394),(293,1116928445541433369),(303,778327),(304,6936818043812565958807),(305,136351858401432),(308,132505715466441),(315,1035891143395270710),(342,4722659249834732945440),(345,837768498281513023),(346,1523775),(364,11879637135),(370,1121526614914212056),(371,132504104689837),(373,1080970025790406800),(375,517963990832963606),(376,6612357715470792692375182931247176),(387,599232500218713724553526886600),(390,619044981972811343411029639345),(391,8966086009753687195827),(401,8597119583838369095820),(404,106115422945461),(405,106115221487662),(407,828755250638954631),(408,9261387053816065310918),(413,8781582535822331199626),(431,14832722058),(443,1099010263091732652),(464,8265100726655300206736),(466,86321730314382),(468,1126034063368880300),(470,123709622419609),(510,584364524697841970863217410187),(515,41377110018846246454928697825976492232),(532,136903761952921),(556,33249260505578484384784401),(557,4501537040870077489214),(558,517964540790104138),(562,72846562326917117336223944),(564,67706708789824579487350816),(576,194620672491619),(577,15906513073),(578,923333041904107668),(579,1884387),(580,1982691),(581,544971292731129894),(582,2454431560583041301546289728946210),(584,1675405039931916340),(589,8375353294700218466342),(600,136903694680245),(601,481935193277063182),(602,12952510513),(603,16711950543),(624,1639371844329504812),(647,4243165518152532975645),(653,136904298963161),(679,544999333096251417),(687,1121515068766748853),(702,5571448169104933314610),(703,1121523865061171369),(742,1835103),(750,1035947225669755014),(762,14351864145614343323654),(763,71939572733228475556675718),(764,14942159955973048975366),(765,14315123789751604543522),(766,15089887040847405711394),(767,3318039),(768,11695686131284848214050),(769,3187043),(770,3187015),(771,10336018579),(772,4243161012903638130713),(773,1035908187906162790),(774,136904298930380),(775,4464548966684787671120),(776,13761568335255637671942),(777,1089951383434608754),(778,1080944184179867760),(779,702641815480746012),(781,75264672261105151725215952),(783,134703127953589),(784,16711950544),(785,1116972981198831736),(786,1126034059879129261),(788,80273610948714),(791,508960089509019662),(792,133055739748507),(806,684627416971264024),(820,1085498916937081041),(834,508942495779250208),(835,1126029662168252597),(837,842253403660337206),(838,837749804301860922),(840,75264598451603160558043323),(841,1013428677844312214),(842,927821796849270862),(844,1204366),(846,80273610948698),(848,1008886590141939808),(849,1121523863249158325),(850,128106058154153),(852,3948067152569081397327),(853,1117024664621359281),(855,16779190479),(857,972895730300936330),(862,131954348875957),(864,1126033512270889141),(865,15101264085),(866,8255135798),(867,6789199049178161004692),(869,13825335350),(915,1116998823077904536),(954,1008885488952279089),(955,105562780868657),(956,508960089509019718),(957,14832836817),(958,15101264072),(959,16108011631),(960,38688024583651682209234961),(961,35667370426252419142180911),(962,9150621011629736509529),(963,9150666047626010296409),(964,38689795484596856347164689),(965,119311441690777),(966,1572927),(967,38690127764709004070862910),(968,616567892008685805612539707424),(969,74962256325246109491986630),(970,8781623074816718921863),(971,119311240405195),(972,8781627576767011668110),(973,116562259992721),(974,1126033513344630965),(975,33249260347934903160397866),(976,132506252411089),(977,38689795484596856347287584),(978,1080949679992873053),(979,10268819591),(980,4169401061505165893649),(981,968386083359498375),(982,12483256427),(983,12886425663),(984,968391031765778567),(985,136353335009399),(986,16643973207),(987,16644751479),(988,16644882551),(989,33249407921889691860066318),(990,7637848342013284106256),(991,1094477525801844870),(992,118211527385238),(993,36574359983911165934223398),(994,10537255051),(995,102266997989522),(996,134156459008138),(997,123709286916303),(998,1126036812349456562),(999,869297544836251801),(1000,123709018415257),(1001,132506252411087),(1002,14429659278),(1003,14429667481),(1004,517963990832963654),(1005,84672663699510),(1006,963850593868234838),(1007,968384431072116872),(1008,132506252411081),(1009,990898031430893708),(1010,1008911882130563130),(1011,123158188269658),(1012,4169392038360845066257),(1013,864771402066083904),(1014,837755852756664378),(1015,117658080182418),(1016,123709890896079),(1017,15101264079),(1018,1040449725382910154),(1019,86322065752118),(1020,1121529912375255241),(1021,15101190297),(1022,1126034063369142476),(1023,15101305032),(1024,137453719003309),(1025,14362075215),(1026,36876591452328371157786674),(1027,8264798949191549976654),(1028,67707557569739948162424879),(1029,1013426478418354376),(1030,13960282207),(1031,14362075190),(1032,136353267245134),(1033,117660630048832),(1034,80273610948662),(1035,1117010368217661497),(1036,1117015867252219958),(1037,1121530459983323305),(1038,1117015865775882297),(1039,13892796555),(1040,13893066891),(1041,123705326420022),(1042,12953542840),(1043,963869287847886934),(1044,14315123807345938333762),(1045,864790096045736000),(1046,123709622001783),(1047,12550611091),(1048,136905506881720),(1049,1121529912979030169),(1050,1949883),(1051,9224241334399545000109),(1052,1126006022265520282),(1053,1126002723126460555),(1054,864771402401169472),(1055,15101255888),(1056,102814740168794),(1057,12885426239),(1058,132506252378321),(1059,136352327721024),(1060,136354475204704),(1061,136905506963634),(1062,1121528813467664568),(1063,12483018798),(1064,1117010363989803073),(1065,132506252452049),(1066,136905507012824),(1067,136352327802993),(1068,8301989706254349369408),(1069,9187528005075795230806),(1070,136355549806721),(1071,136354475802753),(1072,136354475286582),(1073,1076484019892871306),(1074,132504104698029),(1075,16174817453),(1076,1523835),(1077,1089997560506671187),(1078,927847083804196911),(1079,113262583472192),(1080,14429921343),(1081,1085491219147604166),(1082,121508115734677),(1083,1117019166458519654),(1084,102265051635847),(1085,74962293218737005958398120),(1086,1085498366644265136),(1087,1966191),(1088,38689205319406831364472861),(1089,123152752181295),(1090,15033294944),(1091,1040445877024571527),(1092,15101264077),(1093,1008859097048932395),(1094,4243030393119402549274),(1095,136352328261805),(1096,837755302665371783),(1097,864792845160382608),(1098,126449877377063),(1099,9224493565118152016072),(1100,36876591452328370553446455),(1101,1008908577555210283),(1102,12953550905),(1103,9224214311702067773611),(1104,35667554709024130031992854),(1105,33249407921889691792883726),(1106,12953518253),(1107,106115489996969),(1108,10335953035),(1109,8117436682278578323596),(1110,842258352066740240),(1111,4722659249284238778385),(1112,963854992854368390),(1113,1116998267818156087),(1114,7489927593561005318242),(1115,36876480744838482845556778),(1116,9187564047075276095689),(1117,134156258083003),(1118,13825204278),(1119,6973445756352803045408),(1120,4888650045273050192476414616731680),(1121,1116976274834137143),(1122,1116994970223206443),(1123,35667111987164711735386134),(1124,4722911482202070376473),(1125,132505379938511),(1126,113259898986520),(1127,33249260347934903093248014),(1128,9529679895),(1129,13892763783),(1130,33249260347934903160397838),(1131,38690090632502035633012768),(1132,35667111987164711735410735),(1133,38688024583653332080656413),(1134,8781582536372087013514),(1135,35667554709024130099240998),(1136,1117027414004408500),(1137,292188609098676389906676637721),(1138,129757137608891),(1139,137453718962293),(1140,7121294478553769984138),(1141,137454792966325),(1142,9224489062619110146260),(1143,292188609947429303470743019567),(1144,132505044328583),(1145,134156727894226),(1146,1085497268072218825),(1147,6604465837232668205094),(1148,6973445756352802979872),(1149,14429937811),(1150,1126020866880536749),(1151,75567014400975748170473652),(1152,1085491220020134095),(1153,8781618566815152193671),(1154,5071065444290491484731816502820896),(1155,968357492902936600),(1156,1126034062026743995),(1157,131951059542065),(1158,1080943079768596527),(1159,14429569159),(1160,74962293218737005958660296),(1161,9150449786876590481433),(1162,1121528814205788361),(1163,8302003222551797006486),(1164,4243233079294842822703),(1165,12013715603),(1166,36876591452328369479704631),(1167,1013428127551529110),(1168,864792845361750168),(1169,1040449725315760270),(1170,38690090871222506590363704),(1171,132506252443863),(1172,11476779147),(1173,134704738697416),(1174,1121515066820534441),(1175,136904298954965),(1176,121510599164104),(1177,4722803379867624931353),(1178,1085485721589465289),(1179,123709622509772),(1180,36573806500493921026777110),(1181,1040455773166624934),(1182,121510196510920),(1183,864792845294567576),(1184,36876296263881448235851818),(1185,123709890961623),(1186,963850593868234847),(1187,9187577558973267247304),(1188,1117016417008984216),(1189,995414279334830278),(1190,1013431426354913487),(1191,14362984543),(1192,8818557095911009960143),(1193,515043508832489561450664263814),(1194,15101296841),(1195,5071204103247183447985966744797240),(1196,62871522186868501603516555),(1197,12953493680),(1198,137454792941781),(1199,4243215057748501389391),(1200,38689795484596856615723040),(1201,508960090113040416),(1202,963856087936098331),(1203,126458199326815),(1204,14362075182),(1205,117657945497624),(1206,1035951066040360999),(1207,977398780709625990),(1208,3579091739248066830368),(1209,13892763787),(1210,9224493566766748229813),(1211,272379151208766886608579723311),(1212,553978492321464352),(1213,136905573990569),(1214,118211594494102),(1215,131949650641003),(1216,8154384215269987958920),(1217,1080983222009995329),(1218,123709823754385),(1219,4243174525901812154442),(1220,4722803380417381130272),(1221,1071983718934585510),(1222,1121520016703504534),(1223,4464404833902378024992),(1224,36876591438814822623879230),(1225,8892402629997260972201),(1226,1990894),(1227,127007553347719),(1228,9187564047074940551344),(1229,9150675063077240275156),(1230,72846562326914918312706221),(1231,16309403835),(1232,134156727976156),(1233,1121529913046163637),(1234,1040449725517127830),(1235,1071971074416271499),(1236,38690127778218153685532734),(1237,1071971074416623761),(1238,13892763793),(1239,84672462856331),(1240,71939572746743123132670154),(1241,38690090776634818377809945),(1242,12953518237),(1243,864749957629435968),(1244,117269494144196338226946082),(1245,8744747586222053105812),(1246,544997684231815238),(1247,123709890822301),(1248,55919313100224310939861132),(1249,113809789468811),(1250,38689205319407381120557085),(1251,9187577559523492823249),(1252,98968060395688),(1253,38689980154724318236598334),(1254,619042865946708587192140693648),(1255,118761685926023),(1256,1126034063167815853),(1257,1071971074416656519),(1258,121510196502728),(1259,38689205319407381657427997),(1260,128106058088617),(1261,118757524668551),(1262,8486475169637500305608),(1263,8006463442074871758880),(1264,71939572733229025648525512),(1265,75264635363109005894017224),(1266,1121520017039089872),(1267,38689795628729639025442895),(1268,133606837903547),(1269,130307229155533),(1270,9187550532427432263849),(1271,1126034063435989165),(1272,436899197540114461),(1273,1121530463808970968),(1274,136905507045596),(1275,38689869474257676955795515),(1276,35667259750294327170621519),(1277,3468402267055859392541),(1278,12482764855),(1279,73753441195099822891901132),(1280,133606502310101),(1281,9224471048769685340372),(1282,15101239504),(1283,1049444828667314345),(1284,1085498367919128681),(1285,1099011915580711112),(1286,1040450275608510671),(1287,1121528814205984976),(1288,1228939),(1289,4169256924873861890073),(1290,4501442453732627988506),(1291,38690127728669760617431095),(1292,36876185524866912287866959),(1293,436899747295928345),(1294,137453114974355),(1295,1126002723327918234),(1296,74962293218733705947357384),(1297,1126033512673747122),(1298,4722897966455654572094),(1299,1126003273486450845),(1300,98967590600758),(1301,16779190503),(1302,13892796561),(1303,1040449725382910156),(1304,1071971074416672966),(1305,16779108559),(1306,118210788769875),(1307,4464548950739855573017),(1308,119311374598343),(1309,120956816359563),(1310,106114483200145),(1311,132506252443855),(1312,14564352151),(1313,9150454358104169881752),(1314,8117522241875204046988),(1315,123708816728209),(1316,11544125583),(1317,98967590600750),(1318,302092130261712345671345496106),(1319,1126034063569346611),(1320,8744779075131332714570),(1321,6973414231155411451936),(1322,136902151110825),(1323,3468402267056396263453),(1324,589328979830612178112788103307),(1325,589328979830612178112855236808),(1326,71939572733229025648541896),(1327,1126029664315941052),(1328,66498742345067553988214924),(1329,869298094726283417),(1330,1126034062026694813),(1331,4722884455657577889854),(1332,16617195862012337906097615151594356742),(1333,2028466291749552967052931537059858),(1334,16309428455),(1335,10067517575),(1336,36876480744838482845556810),(1337,38689869474259875979255870),(1338,118211594018951),(1339,8966158069548157419667),(1340,909366),(1341,3948026620171965292614),(1342,1126033512673779925),(1343,119311374639250),(1344,16107036726),(1345,3579091739248066830365),(1346,63775338472162517446254671),(1347,123709555286215),(1348,302092130261716851470801526863),(1349,118761685926041),(1350,14832697501),(1351,7785075489943191248970),(1352,13466573562360965169186),(1353,9224489062619110146265),(1354,1126034062026645683),(1355,12953452701),(1356,1089989871509602502),(1357,1089998117913944265),(1358,8892402627248079315142),(1359,129757137567931),(1360,8375371313497647243314),(1361,7785224124124191490139),(1362,12550643854),(1363,132504104698001),(1364,132504104444049),(1365,1035947225669755031),(1366,1099011912359174291),(1367,102814740168758),(1368,1085498367919333575),(1369,1085498367919333552),(1370,3579091739248066830361),(1371,133605831139541),(1372,133605830860978),(1373,123709823770769),(1374,1040450275608510665),(1375,1949819),(1376,74962256325246109491724454),(1377,9224471048769685364950),(1378,106115422830746),(1379,1040450275608019079),(1380,9224462010780346433682),(1381,106114684625049),(1382,1008927826257715356),(1383,132506252443860),(1384,9224218816401005486251),(1385,133055337078985),(1386,65289816507438526236926088),(1387,106114214731921),(1388,33249408066022474269712398),(1389,6825871803763126665248),(1390,132504104665233),(1391,127008090284167),(1392,508960090381475872),(1393,1126034063436251341),(1394,1121528814004502732),(1395,136903762043084),(1396,106115490029721),(1397,71939646596776410427867342),(1398,136902151110809),(1399,1121523865061171353),(1400,75264192600716640591208649),(1401,136903963140277),(1402,9224462011331243311274),(1403,1121523865061040297),(1404,106115020071065),(1405,123709286916241),(1406,106115221594269),(1407,12550643862),(1408,869298643206905910),(1409,990895282651816076),(1410,864793943195304000),(1411,9187564043225576104141),(1412,8892393620597372199057),(1413,1044962122311327951),(1414,9224218816401005445275),(1415,1121528264047395029),(1416,134704336044232),(1417,136905641001160),(1418,6936754980772325261457),(1419,1103488024195801264),(1420,1089989871509561545),(1421,8781587041621250498699),(1422,11275657359),(1423,1040449725315375251),(1424,106115422847129),(1425,8892402629995650326701),(1426,136902151209113),(1427,121510599155912),(1428,106115422691473),(1429,6825826766117115674662),(1430,9224493566767822201045),(1431,66498447057536491931697290),(1432,1071971074416656523),(1433,36876185524866912287842330),(1434,1094493471136465043),(1435,102266997989527),(1436,1126029663778996424),(1437,16309428431),(1438,1117015867454570701),(1439,13624262795),(1440,130855776862347),(1441,9150634522432981614804),(1442,8781618567368733720777),(1443,103916332540050),(1444,1121523863517593781),(1445,1085497268072095913),(1446,1094477525197996179),(1447,1121530463137759433),(1448,869296444452053046),(1449,133055471313042),(1450,1040450275608486035),(1451,486447590205251631),(1452,4827787959670097466175069914259470),(1453,134706416214162),(1454,1126029663242092732),(1455,292184981509560804576304766998),(1456,36876296263881447094837295),(1457,38688024583653881769361433),(1458,1040455773166624902),(1459,8929192521607073153170),(1460,8929192519404828639367),(1461,8265109701964690702432),(1462,9224471038323385139356),(1463,98416425255046),(1464,9224466535823135162514),(1465,8486470663288824971407),(1466,8486470663288824971398),(1467,6161743979463571816470),(1468,9187577559522083479729),(1469,1121530463204548777),(1470,118207634554970),(1471,604188189753744407067167522971),(1472,1071983720075411590),(1473,14362271834),(1474,6530642832140206948390),(1475,35667370430758767548620847),(1476,684600475714592801),(1477,128107534688406),(1478,4501487472134567903279),(1479,1071983720074961031),(1480,1071974922707345558),(1481,117657945956491),(1482,7932964744540468871319),(1483,9187564047074940698790),(1484,1013431426690441373),(1485,8929034874177625145458),(1486,13892796551),(1487,8264979100320718872634),(1488,16711802975),(1489,1040455223813464263),(1490,53332555513885),(1491,810742502202163290),(1492,7969898747490334834833),(1493,50033081278518),(1494,38689205319407381053177873),(1495,837768498281513018),(1496,516155),(1497,6936818043812565958802),(1498,963875881091752000),(1499,71939609680763667063554182),(1500,14429692051),(1501,8486466149785069477952),(1502,1126002723596443818),(1503,1071983720075149383),(1504,38689205319406831364448273),(1505,106115422945456),(1506,9224462010781017677994),(1507,121510397894802),(1508,1080977166776803345),(1509,1008891537675518010),(1510,702645111263445025),(1511,1121528814205984944),(1512,9150287705671201398812),(1513,1116976276981891161),(1514,8892402627797768110256),(1515,4058765631409378418702),(1516,1013422628717961364),(1517,846763051541749900),(1518,73450730012249808406995078),(1519,1121502422503882887),(1520,12953542832),(1521,11879669898),(1522,75566792796825545541370002),(1523,74962293209714411527602344),(1524,16175194339),(1525,137451571470475),(1526,6936818046562083356826),(1527,6936818042713188524179),(1528,14362001471),(1529,136905036882101),(1530,1085491220020134100),(1531,106115422896298),(1532,36876591447815424607707186),(1533,1121526065158389941),(1534,9187577554575019221164),(1535,136905507045564),(1536,13691871387),(1537,1085484072456257681),(1538,4243246590093725286470),(1539,1126034062026645661),(1540,1117024664621359272),(1541,1085495067505451184),(1542,621515421110313504439887528070),(1543,1099008064873668765),(1544,1117024664621293736),(1545,963820353808359499),(1546,1117015867252736089),(1547,3579091738697908314141),(1548,1080981022584717456),(1549,972895727415115923),(1550,8597218685024632193230),(1551,941344690761965702),(1552,132506252288153),(1553,1121502422503882858),(1554,117660629778495),(1555,1085473625149415478),(1556,1080977166776803382),(1557,918845935957803149),(1558,869293696008462390),(1559,1013430877001801935),(1560,123709488234700),(1561,8301989711201145553064),(1562,3947882487389555646478),(1563,38689205188786497842970653),(1564,84122774093878),(1565,10268844167),(1566,1121529363626123465),(1567,4501523517975896342554),(1568,4058576456583313965070),(1569,4353827965996922167366),(1570,4464548966684519170080),(1571,12953518261),(1572,4888650045273050160951217225138208),(1573,4722803382617142657056),(1574,4501487493027436552234),(1575,136904298856652),(1576,128108205834441),(1577,4353895520541424107599),(1578,9224466535820987424915),(1579,7084252339176946802713),(1580,936828446616674440),(1581,1121530463808970936),(1582,9224471048769953775828),(1583,8265069165717538734161),(1584,1116991675178483832),(1585,8929233055646141317142),(1586,1103500670391722134),(1587,1067447680156934282),(1588,1126032412759261357),(1589,75567014400978496949485741),(1590,1013431426757615773),(1591,124806650757288),(1592,6641602578041531351174),(1593,36876591447820373215297586),(1594,134156257820859),(1595,995413729243398294),(1596,4464630029828476837910),(1597,8302007716804031750297),(1598,102816485359770),(1599,10201063448),(1600,75264635255001721095913624),(1601,136904298914000),(1602,810742502202212376),(1603,1099011912291991699),(1604,98967590600810),(1605,810742502403670154),(1606,927840490828922958),(1607,1035941169227751463),(1608,549472143847800858),(1609,15435948079),(1610,481917598943272974),(1611,4243237584543737667631),(1612,136905372475564),(1613,136905507012792),(1614,486447588594638895),(1615,1008919573410086987),(1616,3947882487940049616922),(1617,12482764847),(1618,136905372475561),(1619,123709555343560),(1620,1085495069049110696),(1621,4243215040154167599151),(1623,134156257861819),(1624,1121528813870399656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568379,get4 s2568379 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568379 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32624e7c93d139d 0x1cc3974c9990ce 0x167c2cd86f4995b 0x32d62ba87649967) (w 0x32de10585710469 0x32e636681af0dbd 0x4e42f58bc10c2d 0x1ac007869d0c46)) (q (w 0xb7c1eb85cd0d42 0x11d4005800d000e 0xdcc11388e10ac6 0x147c2e281f903de) (w 0x179464c89930a42 0x17ac2364bc18b4e 0x1b9465587669977 0x12243b986fb1952))) (q (q (w 0x17ac4d94cbd8476 0x17343788653197f 0x1e1443b846a9983 0x19923c2c5cd0ea6) (w 0x330e2e68759197e 0x325c3aa8cbf0cc1 0x173466087851986 0x32fe64b860a8f0b)) (q (w 0x1c6448baf1736 0x1e14126800b001a 0x213c65e84891952 0x111434e47858b9a) (w 0x19ea660c6170d42 0x1114340867d192e 0x325c3a34cc3973e 0x33163a4874d0dde)))) (q (q (q (w 0x1d543ac8c970ea5 0x32a46628b9f1986 0x330e2e6884f0912 0x2c00680070d41) (w 0x52432e824d198b 0x3a663c63f0cf2 0x1c664c61702a2 0x18aa665c00b001a)) (q (w 0x19ba666c151029a 0x1a0433e867b192e 0x332c1268ca9199a 0x12246618785198e) (w 0x1aa3c2c5cd109e 0x330e09c81330096 0x2e6c0b284a5197d 0x340038c89175e))) (q (q (w 0x1e1466182250016 0x120c23b85cd109e 0x1374244819703f2 0x2ec42b888de8f0b) (w 0x237e5d888de997f 0x2b6636f8ad90da5 0x139427187850599 0x16a42f28c991782)) (q (w 0x16cc29047858b4e 0x330e2f282c51783 0x183a663c00b001d 0x1c305460f8812) (w 0x178a667c00b001a 0x17346628cd18bd6 0x318415984fb10a6 0x16a42cc8c891496))))) (q (q (q (q (w 0x60c46f42b38f72 0x194c33286510cbe 0x17344278cbd0c1e 0x183e3dc823b08c6) (w 0x1bc43aa89770ea5 0x25de6498ca30db2 0x93430788530d7e 0x7bc1b9802d0566)) (q (w 0x264c290851f03ba 0x330c3c2843f0b62 0x12242d485e51932 0x2f0416442b38b4e) (w 0x2e6a307c2b30bca 0x2c08e4785801a 0x75c03786990286 0xa9414f8baf035e))) (q (q (w 0x7bc1958c930596 0xacc30781dd03ea 0x311c6444a4b8b52 0x32a41958ca31496) (w 0xacc2d384890b52 0xace30781ef03ea 0xcae37281830ecd 0x11a2307c9b30cc1)) (q (w 0x54423186eb06f6 0x9b2234c66f0c6a 0x152c03849b39762 0x1c62c0848b092e) (w 0x2ae2525c2030915 0x65c6624ab9841e 0x2f0601181409737 0x2ec405382090471)))) (q (q (q (w 0x15fe260857e814f 0x2472623c55d10bd 0x2ec42f1491d8756 0x15c42bb873e997b) (w 0xc74049803e9987 0x14402483fc8127 0x24343bb870a87fb 0x1b7c0c187608eef)) (q (w 0x1caa486c1d9186a 0x7f2669c50109f6 0x17b43b841fd832e 0x9646464cd58be2) (w 0xc42f34cd784a2 0x336e0f682cc99b3 0x337617484fd06ad 0xbdc1b5886306dd))) (q (q (w 0x10ea431c7cb0106 0x4443ee4cdf8b4a 0x940a04ce18286 0x1cca671c113004b) (w 0x44c5164ce58b3a 0x45608a87dc99cf 0x22a2674c10f0c0d 0xa446714ceb8222)) (q (w 0x33be5d882be99db 0x2bea678c38f08f1 0x11e4679c4750892 0x33de52383ad19eb) (w 0xee267cc32d09a9 0xe9267dc5491446 0x33c5bb43a581b6 0x33f64b289b296ef)))))) (q (q (q (q (q (w 0xeb267fc24f15f9 0x2d448d4d018702 0x1cca681c21d0426 0xde465d4d058b4a) (w 0x30de2f98c369977 0x2f521e1c3c30921 0x20cc40b44918986 0x24bc56748338476)) (q (w 0x22365d8888c9a0f 0x11d423b841f15f5 0x167c1058cfc9a13 0x169c2a885c09a17) (w 0x1ffc21187e09a1b 0x11dc24185c49a1f 0x344e12782ca9a23 0x178a68ac2a3104d))) (q (q (w 0x345e5d8857509fe 0x1cea68cc373141d 0x29c4d94d1b89f6 0x13745ab40a78412) (w 0x21f41a482e09a3b 0x5ec5ab4d1f8a46 0xc8e19185269a43 0x183421383490696)) (q (w 0x18ec1cf847908ee 0x7740f281e30e7a 0x34965d882329a47 0x9aa693c8df0e7d) (w 0x34ae1058d299762 0x6b40c0817f017d 0x346c2f14d2d834e 0x34c60d7873a9a5f)))) (q (q (q (w 0x112422687cb189d 0x11e4226860c989f 0x80c5c64d3388ee 0x34de4258d358e76) (w 0x1644257849708fa 0x15d427f81830aa2 0x173468b44978daa 0x341436a87350be6)) (q (w 0x345e37f86bb0dda 0x13d469cca2b0e79 0x76a69dc5a70d76 0x17fc06c80131a62) (w 0x7840ef820502da 0x28dc15e848b046e 0x1a5c39b8d3b014e 0x1aec36a86ed1762))) (q (q (w 0x1bb469387350be6 0x43439940a78daa 0x9ac13780bf01b3 0x1c4c15e81df03a6) (w 0x1bb45d886970e6e 0x5fc0c087350be6 0xaf2086c6bb0daa 0x43405341d383a6)) (q (w 0x1d043db8d050e72 0x1bb437f88171a2e 0x7945e7873c814f 0x135c0ea84dd03ba) (w 0x2ec423e873b035e 0x138c17044d79a6e 0x135e26b87388bff 0x8bc51bcb8d0e75))))) (q (q (q (q (w 0x34ec26b86d5021a 0x43637686bb0e72 0x120429783c30a65 0x17ec2fe86030c4e) (w 0x8ca1e1c241047a 0x9ac0d383c303a6 0x1cfc661820b171a 0x2ec434b8737021a)) (q (w 0x17cc35d86d50dda 0x29c68285790e6a 0x29e37f86ed1a2e 0x43635d8bb11a5d) (w 0x1bb439a85f30b9a 0x1bb468287b70dfe 0x11f45ab873a83a7 0x343426e84511406))) (q (q (w 0x9ae2d3855117fe 0x2ec41358cc31a5d 0xa0c39a85f30b9a 0x74c68282890cea) (w 0x1b5437686ff014e 0x1bc46840a78d76 0x9ae14f8d1483a7 0xf0e281898b11e9)) (q (w 0x137c2e1873d151a 0x18640bd8b5709ba 0xa9406c85f9017e 0x34b4137873b12ca) (w 0x1a5c39b87130412 0x1ce42d385291762 0x3660bf818102fa 0x5b4240854d0a5d)))) (q (q (q (w 0x434376416d8c32 0x1d042f587b70b9a 0x4c05f410d8e6a 0x1bb4682810c8027) (w 0x80c243884a8413 0x124c24b823b0466 0x2ec436a85750306 0x77454b89648903)) (q (w 0x8e40e981d983b2 0x120439f820b111a 0x1b545d885750306 0x120664c873d09ea) (w 0x9ac24bc4c117f9 0x34745ff44d78546 0x212c26bc47d09ae 0x137e39d85510e72))) (q (q (w 0x1bb226bc55109ad 0x120426f86bb1a6a 0x82437686bb014e 0x120466185e28903) (w 0x173436a86ed1762 0x1cf42f786bb09ea 0x1cd405382091932 0x1d02104c6ed1a0a)) (q (w 0x84a240cbb119a2 0x14fc0bc84df817a 0x178a2a6c4eb1096 0x120464c873d0bde) (w 0x1bb45d8857509fe 0x1cd42e686bb0daa 0x155c2e04481814e 0xd2426b854c8bfb))))))) (q (q (q (q (q (q (w 0x15445ff8d0d0e76 0xa0c35d86ed0b4e 0x4340538c990412 0x32f2104c4810e72) (w 0x346c2e686ed0bde 0x43464c873d0d76 0x330a053c735014e 0x341436a80a70412)) (q (w 0x11400940a78dda 0x1cec0d78ca103b6 0x122c11b81e103be 0x1a5c39b8713057a) (w 0x60c27f85ed1762 0x11c0f08012808b 0x13640ea81db046e 0x137439d80139762))) (q (q (w 0x99c39f85a70b86 0x1a5c39b87130416 0xa1c141818309fe 0x1141448675089e) (w 0x11e1cf8476808b 0x1160c180450915 0x148a086cbb10579 0x140c1cf817b1a3a)) (q (w 0x26e439e863b0c06 0x4340ee81e503c6 0x1cdc10582050e76 0x11439c85ed0d2e) (w 0x1d043db86ff102e 0x1bb436a86bb014e 0x81637686bb146e 0x1a5c39b87130025)))) (q (q (q (w 0x17ec3018d208027 0x137439d801302fe 0x1cfc2d38d3b0b86 0x1a5c39b820b04ce) (w 0x1edc40b80450e72 0xa0c36a86bb0e82 0x19d42278285050e 0x1bfc37682050512)) (q (w 0x34742e14013814e 0x5ee29485a702f6 0x113c39e8a3f129d 0x5dc47084748413) (w 0x170c2e285e51582 0x26ec2754481889e 0xd141d6842f07a2 0x120423b895508ea))) (q (q (w 0x5ec24482090a16 0x122c0be80450e72 0x1b543a087b7089e 0x5fc2fd8603197a) (w 0x4c39d84fb0916 0xa1c14482850cea 0x205c2f682050506 0x1bb434b87370dfe)) (q (w 0x1d0405386bb0daa 0x34ec39c40138f6e 0x8da022c6bb09fe 0x76c5d8826f03a6) (w 0x1cfa0bdc1af1762 0x5ec0c1820b01b2 0x347a06cc6d50e76 0x336465e417b879a))))) (q (q (q (q (w 0x82c39f81d38b4e 0x2e1416642058daa 0x1492104c2831762 0xb8441384bb03ea) (w 0x138c2ab8559108a 0x169c2e185c109ca 0xc4c3f0426f8a06 0x9bc3ff84bb0956)) (q (w 0x5f40c187390a06 0x8142f4873d0412 0x1d0406c828304ce 0x1b54105873f0f6e) (w 0x2ec45c282ce81b3 0x3641178d310476 0x1bb4105873f008a 0x4c05386bb0daa))) (q (q (w 0x28ac46c873881b3 0x2ec40e985e90e7a 0xa0c44e85a70daa 0x1aec3768045146e) (w 0x36400987b70e82 0x2ec46988270808b 0x50c03781d883a7 0x76668d8bb10212)) (q (w 0x8163db8d250da9 0x1fec39088030bc5 0x17e2104cd1b1762 0x69c11a816d01a2) (w 0x1c4c69481af035a 0x1b545d886970e6e 0x196439f87b70e82 0x32f401884aa81a3)))) (q (q (q (w 0x30cc23c831f0626 0x89c68887ff088e 0xb341318197104e 0x82406882830596) (w 0x60c0c0817f0e72 0x1edc36a820502fa 0x26ca068c6bb1a36 0x15f40a0416d83b2)) (q (w 0x2ec41368bb10212 0x74a0bfc7b70daa 0x89c688844f12ca 0xb340cb81ef104e) (w 0x1cf40bf82830596 0x1d0435d80d10bd2 0x259414189b281a3 0x34411d89b5113a))) (q (q (w 0x1bb400980d9008a 0x113c33a4013814e 0x11614182891a1a 0x1b5412188330cb1) (w 0xc6c3ff40d18dfe 0x163c23a80d98c42 0x18ea0bfc551084e 0xaec0aa8621073e)) (q (w 0x4342f8873d0303 0x114068817f0cb2 0x29c69186ed1762 0x11635d86ff0026) (w 0x2c0c2e2855d0195 0x10745ec8347068a 0x34cc23a860d084e 0xa0c1448675089e)))))) (q (q (q (q (q (w 0x109c610877c81a3 0x5fc0c0865882ff 0x2ec408685f10e7a 0x43606886bb1a46) (w 0x109c23a844f19f9 0x34408682430cb2 0x1bfc022873f0416 0x4c05386d50dda)) (q (w 0x18345a78486808b 0x13a43ff84471406 0x9ac4138bff1a1a 0x15442d3824f04aa) (w 0x9ac2608c5c81a3 0x183420e844b1a1a 0x154406888311936 0x11400980a70b4e))) (q (q (w 0x4362c5847481a3 0xa94685417f9a22 0x12a20c0c73f0daa 0xc6c18881a78912) (w 0xb34165817f0ffe 0x5f40c187390302 0x1b54310820b02da 0x69c39c416d8e7e)) (q (w 0xc4446f817d0306 0xb2c0bf87ff0636 0x18840b68283059a 0x5b639f86d51986) (w 0x25940bfc2831119 0x5b411d89b50596 0x4c02280d10e7e 0x29c35d86d50dda)))) (q (q (q (w 0x11614f82128027 0x4e3768d050025 0x2b92053c32d19bd 0x346291852509ce) (w 0x3440b6c3971805 0x6065d889f681a3 0x6b611382230b7d 0x1cfa0e9cbb114cd)) (q (w 0x168c65e41d98aca 0x343418f8a8c840b 0x1382104c8311936 0xfe44b1422f9522) (w 0x9ae21f8ae084cf 0x26c2136c32d0e65 0x1834679426f916a 0x11d2143ca471a66))) (q (q (w 0x11dc1ca82bb8c1a 0x12041cd87fe8903 0x1cc62044d78c42 0x3de07b809a89cf) (w 0x19d22a6c39b0fa1 0x91415f457d829e 0x15a42b787728bf3 0x180e0f188d68bf7)) (q (w 0xb0a30cc4fb14e5 0xa2a0f4c24103d2 0x2b84370428b8c02 0x189e57087688c03) (w 0x2f3a34bc2e90f05 0x1d2a389c1cd038a 0x13bc396473789de 0xde4322480389f2))))) (q (q (q (q (w 0x1ca2419cbc90c72 0x1b7244ec50109fe 0x25e245ac5770ae6 0xc7c21648d18486) (w 0x237e2c98591079a 0xe4426281f70a49 0x230c125865083ef 0x230c48986548497)) (q (w 0x195c27c86609187 0x1954158864e9227 0x25e60058c8a92cb 0x262e2ae82510b25) (w 0x1daa4dcc5511405 0x170a4ddc59d0b42 0x27de54682e109c6 0xb246ac4ff11a9))) (q (q (w 0x11146254a378322 0x9143d14a3f8cfa 0x2a462d087548f47 0x2b06395859b0e5d) (w 0x2b9639185a10e55 0x139a4efc43f13bd 0xa6463444e783c6 0x140427a872c96af)) (q (w 0x19241228632971b 0xb0415f81e31793 0x1bf403986369807 0x17d62fa861c9867) (w 0x1c6a30ec8930b29 0x1bfa620c715144a 0x2e1a625c7350be6 0xaa46344b8785d2)))) (q (q (q (w 0x1c8c085867298bb 0x322e08589b298d3 0x27c43914cd18512 0x64429049f18ce6) (w 0x19b42b5868299e7 0x341625c859499fb 0x26ec3a4859b0e99 0x45608b81148b37)) (q (w 0x26ee003800d198d 0x1db2663c55b0b25 0x17b43d14d0b918a 0x34562d287428f47) (w 0x345e0a9815b0c59 0x1d0268eca250dbd 0x4020ecc5fb03b2 0x1da22fdc3cd07aa))) (q (q (w 0x1b1436b497f92fe 0x1a5e2bb86968d8b 0x4f606f807d0279 0x347e36982450e61) (w 0x22d439c85750da9 0x348e2228ae09a43 0x2c003800d0c2d 0x96426085909a4b)) (q (w 0x26be08889ae9a4f 0x2c003800d0c29 0x34c60a986729a5f 0x18a25fcc20b17f1) (w 0x2f43e34d358222 0x34ee29f85411a6f 0x31ca69ec4c51935 0x16841d5820b0ade)))))))) (q (q (q (q (q (q (q (w 0x34fe2d0870098e7 0x178a6a0c2991391 0x15542c84d43908e 0x2efe0be8bbe9a8b) (w 0x283a6a3c4450ce1 0x7342904d4989c6 0x35360df89789a97 0x2c00685710c25)) (q (w 0x1b726a7ca29000e 0x1b8a6a8c5710ada 0x31aa65acd51196a 0x10d42994d538546) (w 0x7cc5d7443589b6 0x1da464c876c9aab 0x1bac2d1872a9aaf 0xa8c14f8c6e9ab3))) (q (q (w 0x1d3c2b586d69ab7 0xa8c14f8c609abb 0x5e414f83a89abf 0x1db42d0874e9ac3) (w 0x1d842d087469ac7 0x359e4e48cfa9acb 0x1b7a6b4c22b0a81 0x1da26b5c6cd0b46)) (q (w 0x2ba26b6c6f7035e 0x328c4274d6f853e 0xa3c66d4ca38022 0x35ce0f782c89ae3) (w 0x35d633181590e15 0x35de32d85a50ca5 0x35e6370856b0ee1 0x35ee32885750cbd)))) (q (q (q (w 0x359e0068c6f1acd 0x1cc25d3c00d174d 0x2cca6bec6570812 0x102437d4b338b42) (w 0x1924204862a9aff 0x11ac2368d7d06f6 0x360e4bc8bf69b03 0x361632c81570c75)) (q (w 0x333432581570c59 0x32140a68d24999b 0x36261518cda9b0f 0x29526bfcd7f0ca5) (w 0x2b843a54d8b83e6 0x35f41bc87869b1b 0x363e231846b08da 0x364639180730c79))) (q (q (w 0x364e32b814d0ce5 0x3656331814d0cfd 0x32a6cbc11304fd 0x3666097813507aa) (w 0x212a6cdc1ed058d 0x13242164d9d9392 0x132664d883114fa 0x367e3b485a30ded)) (q (w 0x13226a9c1791aa5 0x79c61a44c98b4e 0x366e1508d9a986b 0x1d926d0c01907e9) (w 0x1dca6d1c5650ace 0xbf46d04da58ada 0x6454d87929b43 0xb8c51a479385fa))))) (q (q (q (q (w 0x36943b34a35819e 0xf2454c4da39b46 0xfd26d2c2fd141a 0xa8c6b94da785fa) (w 0x36a60d78c909ae7 0x31c6005800718e1 0xc4c2508ab70861 0xea26d5c3f107ee)) (q (w 0x141c3cc46258c4a 0x2e7c3774dad85fa 0x23846328562973f 0xac1f4896e98cb) (w 0x36be0e481fe92df 0x1cf26d8c9a702e1 0x207a6d9c6630802 0x100433a481f8222))) (q (q (w 0x1e459f4db58c96 0x36e62b3876c9b6f 0xb32254c53d0951 0x4726a5c1ef1a96) (w 0x36ee0a08145009e 0x26404f831d0081 0x219615088649b7b 0x1cc26dfc1110281)) (q (w 0x191a6e0c64900e6 0xcf46004cad995a 0x319e0e78c669803 0x241a049c01b0125) (w 0x2ec4138490781c2 0x32865d88ca084e3 0x33724bac5ab12e9 0x117c53d446188c2)))) (q (q (q (w 0x115e22b8c1694f7 0x354a0fbc50503ed 0x16846264c179932 0x2fbe05a8bee989b) (w 0x31222cc50108b1 0x94c63d40c582f2 0x1e06158878098f7 0x1a5a0f4c2af03d1)) (q (w 0x111c4ff469789fa 0x33762d481c093ff 0x23fa635c17918d5 0x167448e48ff8b52) (w 0x321e1088c86923b 0x34b2248c2dd0921 0xac43014d2d82c2 0x235615b88d48c07))) (q (q (w 0x2e1a6a9c50109cd 0xadc3d14b8789fa 0x2fe62ce8bf88f47 0x27e2117c48f045d) (w 0x17ac2c1448f8ae6 0x370e28081d693f3 0xaf2486cbb11219 0xabc46b4dc58562)) (q (w 0x2fe0b080be9b8f 0xc320b0c4fb1145 0xb74431430d8b52 0x328e2f08ca290c7) (w 0x2cca65bcbb1196d 0x155c4ff4b3388be 0x24762bb891c93ff 0x2e1a301c5ed0c05)))))) (q (q (q (q (q (w 0x15dc5fc4b878ae6 0x30de5d88c3697f3 0x371a486cc931219 0x7c40684dc78bda) (w 0x218e001886281a3 0xb321d0c2dd0741 0x2d9a6e4cd99011a 0x360a5b3ca75004e)) (q (w 0x17942914d839392 0x32526e5c4e518d6 0x144c1664dcd83ce 0x2dcc4488b749b9f) (w 0x2dd625785269123 0x18f26e8c59f0c69 0x1a826e9c6350b4a 0x28142174dd599d6))) (q (q (w 0x4740a1442f88f2 0x376602780849baf 0x2b3a6edc3ad08f1 0x377e23a8ddd883e) (w 0x37660a28dd90281 0x378623a88e11a21 0x25623c8095085d 0x252217c37d08c1)) (q (w 0x1cc21740959292 0x19ec0858746885f 0x1bb41ff86f09293 0x11e460f81068ddb) (w 0x378e3ba8756983f 0x32f26f2cbd10cf1 0x293c52b4de78ace 0x141c3c94a4f9366)))) (q (q (q (w 0x37a625083f68f27 0xe5457d89370d25 0x1a4e55e82e0872b 0x1bea55ec4f90e51) (w 0x11143a74deb8dda 0x37be68a86f09bdb 0x32526f8c10b1665 0x37841664df380e6)) (q (w 0x170a6f0c44f054a 0xa9423b82cd0906 0x1ffc4934df5889e 0x37e60ab86369bef) (w 0x37ee37381590ca5 0x1c226fec1190281 0xa6c6714d3f9a7e 0x46408986169bff))) (q (q (w 0x1852701c11b1c03 0x1c22702c11b0232 0x15ec3424e078b46 0x37e432a457b8bc6) (w 0x1a342d2869c9c13 0x381e70386e69c17 0xb0a706c3b10a85 0x1c02286c46f0a1a)) (q (w 0x14342f14d479a8e 0x383e01c809a8a1b 0x384608c811b0c45 0x2c6a709c2e90e5d) (w 0x14141b8405980b2 0xf8470987649637 0x116431b476585de 0x288417044598dfa))))) (q (q (q (q (w 0x24425c8cb911443 0x28c41b482db067e 0xb7c1c18a209c27 0x385e0b48cdc9c2b) (w 0x1bf254ac2211529 0x2af43b04bbb9776 0x38664658368957b 0x2af427b84fd0e55)) (q (w 0x15c02785f6957b 0x315605c8c549c37 0x38760ad81590c55 0x2c1408d81531c01) (w 0x1c2452686fc9c03 0x18da526c70d0e02 0x345e68b867102a2 0x387e3a3845f0e51))) (q (q (w 0x2d9a5b4c00516d1 0x117c3964b67800a 0x14147094e218e96 0x389622f863c9c47) (w 0x383270dce1b0285 0x14c1b74e0d8aae 0x1f2c1d889169c4f 0xaac1d449178702)) (q (w 0x2c662088b189c53 0x2882650c1af1941 0xe34209840b0822 0x117c3774e2b8a0a) (w 0x5ac49d4e2d8dd6 0x38be17e8b550d66 0x2a4a712ce250c71 0x38c62098937068a)))) (q (q (q (w 0x28ba719c3b11419 0x1ffa517c7f5067a 0x1cc6e64e3585e6 0x38de0a7862a9b9b) (w 0x1d22537c0e714dd 0x1ffc2e64e3988be 0x38e671c872a9c77 0x18b60a581550c59)) (q (w 0x192a59ac0e51669 0xc19a4e379c6e 0x38fe06f88d29c7b 0x117e397845f0e99) (w 0x1734406841108f1 0x252721c94f1c83 0x20342e687d11c82 0x4644a240959c86))) (q (q (w 0x33c43181411422 0x25ac4b389691272 0x390440780130e82 0x390c04a85070fa2) (w 0x25640685cd04be 0x26c05081c700d9 0x20360aa800e80db 0x164c4bd893f0a81)) (q (w 0x218e1418b62901f 0x253a49cc4b915d5 0x173423c84131742 0x26545694095812a) (w 0x24fe04a894f1c76 0x38940b187e91199 0xe641cd83111c42 0xc40c582451c76))))))) (q (q (q (q (q (q (w 0x173445e894f127e 0xc606080950686 0xc471d87f915a5 0x253c04a85cd08e2) (w 0x253c49385cc8063 0x233420a84748733 0x1fe623a85cc8fd3 0x38945ae815514a5)) (q (w 0x102c49b8afb068a 0x169c66c818b08ea 0x17344a780950bc2 0x62e06088bd0492) (w 0x641f483031bb1 0x26f451a85328bc3 0x178470f847f196e 0x17942d48e2d0416))) (q (q (w 0x11d42058e3115f6 0x9240c5848908be 0x253c04a85d30bb2 0xe6471080c1117a) (w 0x1fa42e68e390062 0x306018894f0b9a 0x3040c5c41308e9 0x306018894f0b9a)) (q (w 0x30401889550b99 0xf1c1e985448063 0x2543f885cc8183 0x24dc3fc43998062) (w 0xe642e680950702 0xf3c3f943998062 0xe0422385a90ffa 0xc43e5838d0026)))) (q (q (q (w 0xe6404a825f0b9a 0x7ac0a782c28063 0x7ae49b87f2812b 0xf1c1e98a0d13c5) (w 0xe1c3e584750826 0x92406b8cb684bf 0x117e08d88a88733 0x51a2e6c0811245)) (q (w 0x176607385d38106 0x3322f0c0e711a5 0x1fa60808105044a 0x38da3f8cad30ffd) (w 0x15ac36f47f98c5a 0x233601885e2917b 0x1da249fc8c30d9d 0x1bea4a2c80309e6))) (q (q (w 0x6bc6e1494f9b8e 0x1b3446a86f292cf 0x9c01183f492d3 0x25ae2b58a24804f) (w 0x1c0432d8bd31435 0x15d438349bd8e86 0xc450c4a358d9e 0x2e860188d4294a7)) (q (w 0x18e266cc5751449 0x350e39286fd02b6 0x387e31e815b0e01 0x19da710c15b0c85) (w 0x27ea712c65b0296 0x56451a4e2d8062 0x2e243804a359af6 0x1c240ac86609713))))) (q (q (q (q (w 0x38de018846a9c63 0x19f245ec8bd0ed9 0x6bc6a94e3994ae 0x1d5271dc7010c7a) (w 0xc45d64e219c42 0x19740aa863e975b 0x13e43914e1d9c3a 0x13f43834e418e92)) (q (w 0x2ccc3aa44fd8dfa 0x2a9c3194e438e4a 0x27642904e459602 0x39260fc895a9c8f) (w 0x1caa725c5750dad 0x1a4a401c803128a 0xe6c23c4a8f951e 0x39360188cbc8737))) (q (q (w 0x18a2727c1e711a9 0x37c433f4e5180f2 0x33ac3144e538ed2 0x1ca42ba86d29cab) (w 0x1d842ba86de9caf 0x163c24f853e9cb3 0x1504127830e9cb7 0x1b8272ec5930a7e)) (q (w 0x295272fc7630aea 0x18ca496c255125a 0x396c1f64e618aea 0x398e018846c9cb7) (w 0x3845b98aa30281 0x1d2a551c0310faa 0x23525b9c72306f2 0x86c1654e6580e6)))) (q (q (q (w 0x392e72587469ccf 0x19cc39582891941 0x38e2650c6fd18d2 0x38e60188bb1144a) (w 0x11e2734cb3516e1 0x213a735c447108a 0x39b601882651942 0x294e6ae8a531179)) (q (w 0x1c0433b88af0c79 0x21a43bb8a531c72 0xe9c736884f04ca 0x11e457d831107da) (w 0x58a457c03104ca 0x22ba529c7d10622 0x1ffc223843f1cd6 0x36e43b048af889e))) (q (q (w 0x1bf42f687309b73 0x1db408580a69cdb 0x29e01885ed0d06 0xc40538a570ce1) (w 0x1d3c2f68700814f 0x29c1d38e689cdf 0x113c21f8a2b090e 0x335438540a784ca)) (q (w 0xbec3d5485790ae 0x39bc05388568f57 0x29e2d388af1cda 0x357467e8df11179) (w 0x9944348bb10bc6 0x54c67e45e38062 0x3282457c849108e 0x334c42f843f0bc6)))))) (q (q (q (q (q (w 0x178e0188265109e 0x28943aa860f0ed9 0x286445e460f8062 0x1d0c5e9846a9943) (w 0x2ad432b4cd58062 0x1f5c738cd7d156b 0x1c8c37e84390212 0x994434843f0e4a)) (q (w 0x28646dc4e738062 0x183e018843f0c1e 0x28926dcce310ea9 0x26f43078db90f72) (w 0x190a307c85f087e 0xdec17d813f1ca2 0x10e42368a8d0212 0xc421f8a250eaa))) (q (q (w 0x77c142848c9c63 0x10141ba82bf0932 0x11b412281831b8e 0x1d0c3a386d708d6) (w 0x38c434d874f0e02 0x1ee421f8c4105c6 0x2ec4132886910be 0xbec72842858062)) (q (w 0x4245468e21027e 0x10fc51284390e12 0x77c05f43758062 0x8cc03b807503c2) (w 0x9140c188cf03aa 0x1d243a386d7035e 0xdd43a2874f0e02 0xfd43dc8c41050a)))) (q (q (q (w 0xe9c739860f01c2 0x178c53684871cd2 0x2ec42d3884f19a6 0x29c42f826510d2) (w 0x32f203ac031166a 0x217c13288691022 0x19e205fc0311006 0xc46c787551be2)) (q (w 0x33f4691884883bf 0x217c0ef41e19af2 0x19e464f89fa83bf 0x38e2142c0310eaa) (w 0x77c54583a703c2 0x1d2a0efc0bf10be 0x77c3a787431976 0x19e20efc031017e))) (q (q (w 0x42c171867f0ef2 0x38e41d38b3307da 0x2a2c6dc4405865a 0x123671c8405074e) (w 0x1c0433b81530e85 0x77c457848d0933 0x29c21f885f017e 0x58c73840bf80ea)) (q (w 0x1c9437e8a8d05f2 0x77e0188453087e 0x2b8417c81631b71 0x28943aa8769151a) (w 0x2122246c453087e 0x12322f1cd7915c2 0xe9c42f843f1942 0x77c22984510d26))))) (q (q (q (q (w 0x33520efc0311762 0xbe40b1848d9712 0x10fc0ef8743151a 0x29c42f826510d2) (w 0x77e05f845300ea 0x1ca40188de70e61 0xdd4718469b90be 0x183c07083f50f72)) (q (w 0x217c4348bb10d36 0x1d44018b35014e 0x121c73483a7017e 0x77e2d3826503be) (w 0x387c09580790135 0xbec23687df0d3a 0xde407087c1062e 0x1d2c4de8a8d02c6))) (q (q (w 0x114c0ef87230e86 0x10fc59a8075017e 0x1d601880a710be 0x33ba053cd8d0e85) (w 0xb6c56640bf8512 0x1c040a986768257 0x154406c858e83bf 0xfd41118b9481b3)) (q (w 0x212c706849f16da 0x25ec2c788310f8e 0x150217dcb350aa2 0x2cd417d84870f8e) (w 0x36413288310aa2 0x1f1a17dc5a700ea 0x121c60e8541076a 0x169c17d8a8d097e)))) (q (q (q (w 0x15442c7883104ca 0x17cc385407580ea 0x382438142fb8bde 0x15d436c43759c3a) (w 0x1160228b6c8c1f 0xed42a08ab70ffe 0x99453684870a7e 0x4aa34dc5a700ea)) (q (w 0x101234dc69b0fc2 0x21743aa87251092 0xfb42508e68880b 0x20cc666846c8e8b) (w 0x1016018885d080a 0x10143a18ccd19a9 0x5ac1fa80e112b2 0xa7c10985410942))) (q (q (w 0x11545b683430696 0x10fc56f8745078e 0x2cd442e85a704ca 0x1142a04405932a) (w 0x2cd42028487156e 0x1a6c3ff82650b4e 0x36a4395404580ea 0x1016132886918d2)) (q (w 0x22f4236c1af1899 0x364461a47459c72 0x1d143a4874b0c7a 0x1cb2202cbb1080a) (w 0x1da23a2c7310bd2 0x1d2a4dec76d0bd2 0x11b44fdc74f0bd2 0x213c2028745137a))))))))) (q (q (q (q (q (q (q (q (w 0xe9c2a0828308fa 0xc441f682130e4e 0x2cd4529847915f6 0xb7416d8d6104ca) (w 0x1a4c24344058062 0x114202812a88db 0x169c03a843f0d36 0xa946e78994808b)) (q (w 0x1d415285bf080b 0xb3234dc5a7008a 0x1141528acd8c4a 0x1162d380750d36) (w 0x1a6e39285eb0e61 0x281e5f38a070a4d 0x2e2666285eb18c1 0x2cd46dd80e10e4d))) (q (q (w 0x15642dc807504ca 0x11b47344b95808a 0xc5c092810088db 0x1c9c07081630282) (w 0x1d5218bca8d08a6 0x213c0d78d0b0bd6 0x1d0a61ac03104ca 0x1d2620c74f0bd6)) (q (w 0x2e542ac85b9062e 0x17a43b14045808a 0x25645be43178ece 0xb825becdbb01c2) (w 0xd2425f849f1296 0x39746ad8bff090e 0x1142a8858f12f6 0x11613285a700ea)))) (q (q (q (w 0x1bf203ac2451891 0x217c65e494b9a62 0x250c4278cd30b4a 0x2e56018804504ca) (w 0xc442f88af08d5 0xfe421f8285172a 0x19da5cac0451286 0x2e54380874313ae)) (q (w 0xfe421f894310be 0x28924ebc031008a 0x2e563aa87251762 0x2e542b38a2b0ea5) (w 0x113c42f85a70eb6 0x286c32b4c6993ae 0x1e2c6dc8a250dfa 0x2ec421f83f908d6))) (q (q (w 0x113c229885f0062 0x1e2c51a846a9943 0x114c1fc843f1456 0x3284018844f10be) (w 0x275c02285a718d2 0x1d0c3c5848c946b 0x114c42f8a35091b 0x11421f89d7089e)) (q (w 0x250c21f8284946b 0x21245ca4c69808a 0x113c51a8857172b 0x2ad437e4ca193ae) (w 0x11ac3c58d7508b6 0x35e255ac03107f2 0x10fc018881113ce 0x10fc55a885707f2))))) (q (q (q (q (w 0x28d442b80451762 0x32842d289d708a6 0x275c2278453091a 0x11421f8a3510ae) (w 0x10140d68726891b 0x169c0d6c2a5136a 0x11463484530f16 0x21745ca4405891a)) (q (w 0x101602284051286 0x5041da8de918a9 0x99407089951b76 0x4ac21885a51546) (w 0x1141e685a7087e 0x6b4202c40508c6 0x114c3c585a7091a 0x18924ebc045080a))) (q (q (w 0xa9416687270ab2 0x1014229878b13ae 0x101624680450b4e 0x2df407083b51121) (w 0x5443a5863d14da 0x10fc6ae846b08b6 0x1dec24683f91762 0x21a43a787430bd6)) (q (w 0x10c433b872304ca 0xf3422a834b0256 0xc402284051286 0x116c0d6874a8863) (w 0x114c3c587431aba 0x2ec42d388690862 0x250c391848d04ca 0xa120d6c405008a)))) (q (q (q (w 0x87418744058826 0x121c187c84b0a7e 0x15445b68265141e 0x11541a483430b4e) (w 0x1140d68413079a 0x252c1bc8d748863 0xc417d846b08ce 0x101420d83f90862)) (q (w 0x10c621f8045035a 0x12360188d9308d5 0x3652448c10b149d 0x1234235846706f2) (w 0x394c396446b8062 0x121a235c46b0bde 0x3264235448d892e 0xfe421f84050862))) (q (q (w 0x101602281ad0836 0xfe421f89710e01 0x106c32d8677029a 0x6b420984050e86) (w 0x392a218c031008a 0x116c12a8c9b0982 0x3584151874b174e 0x1c8c3a184311932)) (q (w 0x2ec42d38b6d080a 0x15440228413079a 0x2a341328869035a 0x11602281ad082e) (w 0x6b601885a51121 0x1c22202c5750cd9 0x117c3154431944a 0x11ae0a5814f0c9a)))))) (q (q (q (q (q (w 0x185c08d88a90c59 0x1fe224bc46b0c96 0x125c073814500fa 0xac44b0449791f6) (w 0x2f9c4ec85269123 0x25c63c7872892c3 0x275e32081830c65 0x1bac37a896b0d99)) (q (w 0x1efc0e0496b8df6 0x17403281b693b3 0x1d4c66c86d893cf 0xc421b4a358eaa) (w 0x293e08987d6886f 0x3712307c60f0ea5 0x29240a14aa38496 0xcb41bc8768956b))) (q (q (w 0x2df6018835906ae 0x27725cac8331cc5 0x1c2634c3c7079a 0x60c3704071848a) (w 0x25ec6404ca18ec6 0x25d61e383d312ea 0x2a12640cae10ded 0x10fc23686f510d2)) (q (w 0x250c223844b0dde 0x11437585a70062 0x1f943d7896a88db 0x1bd466c86f2950b) (w 0x19bc0a989de9977 0x32024efc0310de2 0x19bc0a989df13e6 0x1f9437386f1087e)))) (q (q (q (w 0x2b9c5a749df8aa2 0x32ec4ef8453151a 0x1ebc3f28a850aa2 0x11b436686eb0dde) (w 0x27f44b549df808a 0x1bec2f586cd0dde 0x25ae23680450de2 0x3972542c8711369)) (q (w 0x27a640c58f093a 0xd2c0378d891aaa 0x2b9c3bd862f08d2 0x32ec4ca8c8107f2) (w 0x1bbc37a832d13fa 0x169c2a88d610dd6 0x11464c86f70bde 0x2b9c5a78cba9903))) (q (q (w 0x32042298a8d150a 0x154464c86f70bde 0x1bac37789df12d6 0x11423686f10d9a) (w 0x10e409082bc88db 0x41d387a303ca 0x25c401882af0d26 0x250c15787e10e5a)) (q (w 0x347c40886d30ffe 0x1bf439886731cda 0x112c21f8ae50e46 0x18f2090c031088e) (w 0x250c73544398c06 0x11ae2358a1292d7 0x19f438486610ed2 0x1d2c235865a92e3))))) (q (q (q (q (w 0x25c451286770e02 0xc40008a5315be 0x11ae3c688570ad6 0x1d3c3b68d631431) (w 0x1a4c1d383b508d6 0x112c21f87ff1286 0x11b44b58121088e 0x250c547446b8062)) (q (w 0x1b5c36f85a1065a 0x111c225843f08d6 0x1e22235c0310242 0x1da433086430296) (w 0x25431e46938cfa 0x1a4c51286770e96 0x10c62188700812b 0x294c461839b012a))) (q (q (w 0x250c3ff88570896 0x11ac3dc812112d6 0x1b5c4e586de812b 0x25ac42b8803012a) (w 0x44018846b0f72 0x27a4236409588da 0x252c3d186b88243 0x1c9437e87310e5a)) (q (w 0x1da4570875488d7 0x1a4e42f843f144a 0x289433e81530ea9 0x2712349c85f0d26) (w 0x19dc3a5874306f2 0xc442f843f0d26 0x178a218c85f0862 0x10fc2358431115e)))) (q (q (q (w 0x1802090c121012a 0x1b64367815313d2 0x10fc09086d30cda 0x1c2090c09508da) (w 0x252c6e381dd16ea 0x1cc43698729191e 0x2af442f87250dfa 0x68405144318f72)) (q (w 0x78c2938be70c86 0xd241a188d703ba 0x1db401880010696 0x1c222f1ca250e12) (w 0x2894300c67d02a6 0x1ee442f8a350bc6 0x1e45a68e168bc7 0x26044568a4900fa))) (q (q (w 0x2f9c31e81a102ea 0x235c0ee81e30a4e 0x1d3c380874302a6 0x10c423685e30cee) (w 0xd0c1a4812b0002 0x169c2438ab708aa 0xc4090809510be 0x68468e86d68343)) (q (w 0x1ee442f80010862 0x11541a483430b4e 0x2540908487156e 0x11ac36941a18062) (w 0x11ae42f8a348863 0x217c2358a250c4d 0x11aa053c0a70f72 0x1ee442f8a250c02))))))) (q (q (q (q (q (q (w 0x68421880a70932 0x4421f80950242 0x252c392409588da 0x19fc0a98756814f) (w 0xa6c2d38ce28243 0x290a04ac46d012a 0x68614983a90c4a 0x10c633085a10cb5)) (q (w 0xa4c0d085590e4d 0x2fda0d0c5a71456 0x13441818a750952 0x1f3c1298171037e) (w 0xb341658beb05b2 0x28ac0d087d5105e 0x169c23680950526 0x7d40f78d828343))) (q (q (w 0x11541a18349140e 0x121c63485091572 0x68414987ff132a 0x3ba0d0c46d012a) (w 0xe6c51582db14a6 0x11ae14982db126e 0x2ae416d8a530e4d 0x684095846b090e)) (q (w 0x25423685a70526 0x169c236809519da 0x68620980d8812b 0x2dfc4078a410281) (w 0x2fa4634846b8a7e 0x4ac2a885a70a06 0x126604a846d132a 0x5ba254c3cd12e9)))) (q (q (q (w 0x67404e807900fa 0x12746378c9b03fa 0xbec6668b9483fb 0x260c70e87808bc7) (w 0x8ec2f187030c7e 0x12740fe8c9b0b1e 0xc428480010aa2 0x2654643849908d6)) (q (w 0x2db414c8297087e 0x11541a583430aa2 0x2540d0846d0952 0x35045b641fd8b4e) (w 0x169c2438c691096 0x4ac04a855108da 0x11ae6378d9c8697 0x396c1e38b6d0532))) (q (q (w 0x20c44bd82510696 0x169c0d081fd0836 0x1e3404a855108da 0x32641498acc8343) (w 0x154423685a70342 0x45c09741a1812a 0x2e2c3d580f302d2 0x73c425880f0422)) (q (w 0x130c1048377090e 0xa6c573858f097e 0x2b3454684530aa2 0x2a34573858f0986) (w 0x1144227829b0d22 0x2542a881a108a6 0x286204ac5a708da 0x1dca079c0310b42))))) (q (q (q (q (w 0x1b9208bc56b0ae2 0x68608b86e30aca 0x73e39884f90ed9 0x7f64df8c6d1535) (w 0x11ba104c03107b9 0xc43d4434b8062 0x10ee018843a87bb 0xf82233c03108cd)) (q (w 0xc41f143e18062 0xf7e01883de87c7 0xd5221ec0310879 0xc41ab43558062) (w 0xd4e018835286af 0x285a1acc03106b1 0xc44c3446d8062 0x606018818088df))) (q (q (w 0xbc2000c0310001 0xc452b42f18062 0x12a60188a668933 0x29ca2f1c0311889) (w 0xc410246278062 0x1a460188a82840b 0x213a349c03115b1 0xc466f47898062)) (q (w 0x74e01881d28f53 0x18623d5c0311101 0xc46c046198062 0x22060188990909f) (w 0x1e3a456c0311351 0xc43b2478f8062 0x1436018850c8ecb 0x1dba018c0310af5)))) (q (q (q (w 0x18322bdc5ef1932 0x14143e98413080e 0x101e1c68477071a 0x22e426182e51201) (w 0x14141c684070846 0x15740cb8784880f 0x130c0e4858f0b2a 0x22be21184911172)) (q (w 0x1d343b280d70dc5 0x109c2718665141e 0x1cfc65383f90c1a 0x172445787ff13ca) (w 0x1cc0004765880e 0x1dac3a6832d06aa 0x101c39785cf0b96 0x1d941cf864706e6))) (q (q (w 0x157e127855e880f 0x19a631086690f41 0xcb41ac4407880e 0x1e862ff89f48ecb) (w 0x22be29f8be90bcd 0xf824a5c5c907bd 0x108c3d0496b81ae 0x65c6b3497188ea)) (q (w 0x7242c785950aaa 0x124624888b90986 0x24be203892f12e1 0xd7a490c9210a4d) (w 0x179460689e10006 0x25c60858c9086bf 0x21143ff860d0921 0x111c2258a0317d2)))))) (q (q (q (q (q (w 0x1ffa248c5a70aa2 0x1244209858f0986 0x222417044918aa2 0x101c248892e92eb) (w 0x260606b894a925f 0x1b5a4c1c2e907c1 0x261e3a38733170e 0x26462e785cb03ad)) (q (w 0x2d9a4d4cc99022d 0x8c19d49c58046 0x330c17e850716d2 0x2e024e5c003196a) (w 0x330c17e85070912 0x17344e5c9cb196a 0x38ba2e6ccc3196a 0xf7432349df804e))) (q (q (w 0x386433283850ede 0x103420d8ae70eb2 0x141c08b83f90826 0x32d44e587f505fa) (w 0x17344ef4a079986 0x330c4e58923140e 0x11e43ac45cd996a 0x2bb24e5c37306f2)) (q (w 0x1f5408282eb0122 0x24612b841b01c2 0x11e24efc5a91789 0x122465847f18fe2) (w 0x184a503ccb5022e 0x5140a080bb009e 0x32d456f80e11516 0x285e08b8cc30836)))) (q (q (q (w 0x51407380e50c25 0x1d3469186810f8a 0x1bc66185cd0e5e 0x11cc60c8a989433) (w 0x30f453d87ff05c6 0x104c397876b0e9a 0x1cbc65a808706fa 0x28643ac850b0b9a)) (q (w 0x1daa51accc3022e 0x1d341f682e314f6 0x11e423a8afb078e 0x104c51a86471396) (w 0x1cbc08b8a190eb2 0x1d624e5ccc30b9a 0x10fc3a684450316 0x2620c5c1171986))) (q (q (w 0x184c02f81ed00f2 0x1042af80e51a9e 0x2a6c17083a3072a 0x222423c8adf125a) (w 0x285c2e68cb50826 0x1d62020c1171986 0x1734397804115c2 0x1be20c5c18b0a16)) (q (w 0x6fc36489df12ce 0xb3412a81dd1a9e 0x33fc15289b50ed6 0x1cbc2ed818b0d02) (w 0x62e08b89cb0b9a 0x1c342ed8a130001 0x62e50b86650316 0x1a0420981fd08e9))))) (q (q (q (q (w 0x7f60ac814b0eb2 0x7f4386850b0081 0x32d450b86650316 0x353a020c1171986) (w 0x1a0467f8d8b147a 0x1d640ab814d0c8e 0x62c0fe870d0082 0x285c3328cb5022e)) (q (w 0x26a43b740419986 0x138c68c418b8082 0x17241fc8ae71312 0x104503876e83fb) (w 0x12240fe89ec8abf 0x1c340ac85cd0e5e 0x1dbc65a85030316 0x199466181170082))) (q (q (w 0x2f520c5c55f142e 0x32642ad825b032e 0x104c4f98d05044e 0x140c25c818b0eb2) (w 0x32d450b80410ede 0x3522020c1171986 0xf241de41178726 0x7f60aa87808317)) (q (w 0x11e22afc6850001 0x130c58845cd82f6 0x1332309c5950b26 0x140c4cc46479716) (w 0x26262728b228ccb 0x19924ccc55b13e5 0xd2a4d4ca0f0392 0x175c2ed85c90062)))) (q (q (q (w 0x10437140318ba2 0x272e27a88cc8083 0x281e2f583ff08cd 0x27060fc89c115b9) (w 0x4ba50bc373140d 0x233250cc08d058a 0x4a404d4a358bd2 0x290e22784768253)) (q (w 0x1be2524c4f50001 0x2334529cbb10022 0x16ec2934a578082 0x29ce167819f14cf) (w 0x2a0e08180df183d 0x2a1623a88750201 0x11a547c4f31199 0x4440984ad9889e))) (q (q (w 0xac44404b1180ba 0x25c64b886809103 0x1dca440c4f51101 0xd4a2bdc5eb0af6) (w 0x26dc1aa4b2386e6 0x2d3617183e2936f 0xd525a7c47d1899 0x3cc3844b6786fa)) (q (w 0x2e2e600836a96ff 0x2e5607380e50fd5 0x8ba2cec59d1199 0x10da11fc23f048e) (w 0xeac22b4247887e 0x2f1611185c0886f 0x2f560e281cb0145 0x30362e485c70a59)))))))) (q (q (q (q (q (q (q (w 0x1b3a270c5f509c1 0x126433845f581ae 0x31161b98a7a987b 0xdb404e804d18cd) (w 0x20ac2f98cc4809b 0x4d45818db0813b 0xccc02d4b0388a6 0x5c441e805b934e)) (q (w 0x8fc64b433386a2 0x23ec36787e51956 0x1c2438686550666 0x1414285868f0e0e) (w 0x25da11fc1bb066e 0x201c02d433391f6 0x8fc2f9833302e2 0x26240e38b0315aa))) (q (q (w 0xfc04e81bf0002 0x1314623879505c2 0x34142c988cb0986 0x173c42688310b2a) (w 0x16e0ee850506a2 0x24042258b450ffd 0x8fe282885f071a 0x24042488b190ffd)) (q (w 0x163c623809c8667 0x2454261868f89ca 0x8fc449805a934f 0xdb4037890c9607) (w 0x419e87e51633 0x2c0c4c485c518ea 0x162458381dd0b9e 0x269c17084e30a3e)))) (q (q (q (w 0x232c2828333032e 0x17fa02dc23f00b6 0x16c60585230986 0x16e282823f1196) (w 0xbec3ab85f10e05 0x11cc06c8a9885f7 0x38d417d88570f96 0x16c17d87cb08e6)) (q (w 0x3663f982fa80b7 0x17fe2f9880912ed 0x1c1c3868cab0d9d 0x173c00085ff1013) (w 0x262414c87e50476 0xccc2828223013a 0x2adc2ad859312f6 0x36411f8999090e))) (q (q (w 0x32ac36c45ff80b6 0x20224bbc7530eb2 0x4404c9770be6 0x17042d489778fca) (w 0xccc2e783c71607 0x2adc2ad85930476 0x36411f8999090e 0x1c3465b86ce968b)) (q (w 0x1d6465b86d898d3 0x1f92634cc690be6 0x8ec2828c69106a 0x2d141f880cf0b26) (w 0x26642438ab70bfe 0x36411f83330ab6 0x26240fd405b80b6 0x171419e8b18847f))))) (q (q (q (q (w 0x131400081fb1312 0x148c28f81dd0b0e 0x2b9c46584e3160e 0xbec282840d0b9e) (w 0x272199c05b0826 0x17fe5f98c750532 0x13142ff83330fc9 0x232c271851f0b0e)) (q (w 0x103417d850515ce 0x1712199c05b0826 0x169c0bc898911c2 0x147c25e89cd03f6) (w 0x1ffc17084e30a46 0x102c20885051442 0xccc42f8857071a 0x17b4373405b80b6))) (q (q (w 0x23d470941fb8df6 0x14141c687ff1562 0xcce42f88571202 0x273638685ed0ee5) (w 0x151e1d383ab0a8e 0x30f42f684990d05 0x2404737844f087e 0x1c3258cc85710be)) (q (w 0x99400983ab1406 0x1a0a5f9ce6f090e 0x80c5f985ed19a2 0x9940098b190a8e) (w 0x39bc223844f0b8e 0x112c51882f5090e 0x217c1c689010ffe 0x9fa2a3c8570a0a)))) (q (q (q (w 0x2c1413f4b199c22 0x151c0fd8b190bda 0x16c42dd85b500b6 0x112c1998a3105ee) (w 0x217c1c689010ffe 0x6da17bc8570a0a 0xccc27282f700b2 0x217c42b838d0a0a)) (q (w 0x1d64287867880b3 0x143c38642f78be6 0x13142ff43338ce2 0x1c1a58cc5210a8f) (w 0x1c325f9c7530be6 0x1d2a61ec76f0be2 0x2ed42f8873d0756 0x2e8e5d18a30976b))) (q (q (w 0x31a617b8e2d0ce1 0x32063aa85f30e11 0x1c0c38684370ce1 0x42c6d48000886f) (w 0x303c21b85f30cf2 0x169c2c98223013a 0x2c6426287e50d5e 0x14142e785c70a42)) (q (w 0x2de43f3805b1896 0xe241c182e10ab6 0xa0c1c68c8100b2 0xe0c170855b138e) (w 0x2bd2653c0590712 0x2a3417b4cbb977a 0x2ffc2e287e5087e 0x2de428289c71632)))))) (q (q (q (q (q (w 0xe241c182e10ab6 0x10fc5468333071a 0x2c645ff85c50fca 0x14145bc8ca7138e) (w 0x156c3f3805b1896 0xe341c4838305c2 0x65c60542f780b2 0x130c52e4333898a)) (q (w 0x148c3328c0b09c6 0x88c04e49c78a0a 0xd7c2e24a5d9312 0x12e428c85890b7e) (w 0x147a1afc9c70986 0x141452e835f0d1e 0x16417b833300b6 0x245426182e48d1f))) (q (q (w 0x16434789010ffe 0x1b642f986ce85cb 0x240628c85948d1f 0x170c47589890139) (w 0x8f41178c969633 0x1a7c3ac86d90482 0x31cc36742418be6 0x440482410e1a)) (q (w 0x1f942ae809d0376 0x2fcc58c85a90b26 0x11cc62587e71902 0x296419a8337067a) (w 0x283c28f89e1098a 0xb944188901122a 0x142c28282f7138e 0x36402c805b0b9e)))) (q (q (q (w 0x8ec2e7897680b3 0x906128859681b3 0x9463ac85f30e19 0xb9642b842305f5) (w 0xbde3b685ed0e11 0x217c282833314b9 0x16413482e48667 0x24561d589809203)) (q (w 0x141402d8a2b13c1 0x25de42f838d1202 0x1dca386c7d90e19 0xfe438685ed0fb2) (w 0x21cc1718e6f00b2 0x16a402d801310be 0xb82386c9770b4e 0xe3420e89e1022e))) (q (q (w 0x224c62d41178a0a 0x26a427182e1079e 0x14144f089c7141e 0x16c02c89010e1a) (w 0x1c4c10e8d6690e7 0x64c68685a70a86 0x12e425184ab0912 0x1f6412844ab98b6)) (q (w 0xfe425582e314da 0x1f9c02d8c4b0a0a 0x232c1e283cf0ef6 0x90c36c44ab80b2) (w 0x17cc32e80011012 0x17fc21bc7e5086e 0x173c0ba84e5181e 0x1f9c02d8c4b1202))))) (q (q (q (q (w 0x18424bbc059079e 0xa9c21b4611802e 0x145c04e85c50bfe 0x312c2e78591098a) (w 0x14842d985e6886f 0x2c0c111809d032e 0x25dc21b823b0b1a 0x1dec3f385050b9e)) (q (w 0x232c1e783830852 0x240408b88730956 0x23cc386805b00b2 0xf3c1e284ab090e) (w 0x1c3408b88731196 0x45e480805900b6 0x1074310880b05f5 0x16408b885705f6))) (q (q (w 0x11fc60641179202 0x1d8c3b484378756 0x1c362f8873d0e96 0x1c0438384370e11) (w 0x16f42a5870d0dfe 0xb8461e833f067a 0xbec243841d1372 0x16c2f2850510ae)) (q (w 0x10de08b890100b2 0x16f42d48b610dcd 0xeac23f852d0a96 0x183419f89f5187a) (w 0x172c2e485c705f6 0x1c0402d86ff064e 0x240402c8117164e 0x131411f85c48e1b)))) (q (q (q (w 0x138c4e3851f0b0e 0x8fe02c805b0706 0xcd400180531c35 0x16c21b870d047e) (w 0x16408b8b270e0e 0xe3452d470d9202 0x21ce42f88571c2a 0x45c480805b0e1a)) (q (w 0x173c3848001086e 0x240402d88728e1b 0x8fa439c437022e 0x18344808b27086e) (w 0x25de08b887300b2 0x136c2a588bb1ad9 0xeac3b480010a5a 0x1d8c3b48c3d08fe))) (q (q (w 0x27d44bb873d0e96 0x171c593860d067e 0x16c2e785cb0b92 0x17c408b83271202) (w 0x22ee43980590e1a 0x1f6410c80d30c21 0x94423f83ab05de 0xcd432e804311e6)) (q (w 0xf041e783c50842 0x17242e387970706 0xbec43985ed07f2 0x2fcc3f3805b1896) (w 0x16408b869f0e2e 0x1c342f98755090e 0x8fc19a40439176 0xbec593804314b2))))))) (q (q (q (q (q (w 0x16c21b88731176 0x10e08b890100b2 0x138c19a8053167d 0x217c17d84ab141e) (w 0x2812021c043022e 0x16420e8857071a 0x17c43a5405b8086 0x11dc02142198e02)) (q (w 0x10c480880a847f 0x2c9c11f404380b6 0x16448081170086 0x198c2f886548087) (w 0x1bfc2f8873c80b3 0x45e47a8b3880b7 0x172c2e38ae704dd 0x94423f84e309ba))) (q (q (w 0x320454a84871096 0x17041998c5b17e6 0x2c64272809d188e 0x10c17d81f70a0a) (w 0xccc2c9847710be 0x139404e8c470b82 0xbec28281f71632 0x8fe021847710be)) (q (w 0x10c1c8838f05f5 0x108635782fa84df 0xe6a21bc8510dfd 0x112c35782e105ca) (w 0x10c11f8421088e 0x9bc310423f84de 0x2022210c2fb10ae 0x283c2c984ab8476)))) (q (q (q (w 0x4678885f0fca 0x10c2e785b10b5e 0x9bc11f85a70b52 0xccc2e246118842) (w 0x7c404e8c470b26 0x7dc11f85e50a46 0x9bc308847310be 0xf62199c4210086)) (q (w 0x164c1af8225168a 0x16b404e82e10b1e 0xccc27284e30b66 0x11cc42f81f7134e) (w 0x9bc11f80430c22 0x1f6462541f78842 0x138c5188ae705c6 0x7dc1fc826f0bca))) (q (q (w 0x8fc2d382510fce 0x26c2199c42110be 0x28c457385dd1c7a 0xd3c046836c86bf) (w 0x6bc1af84db064e 0x283c5f9800108fe 0x320412883330a46 0x172c2e3885f0fca)) (q (w 0x169c2d480430b9e 0x1084137823f0bca 0x1084021804703ee 0x403787ba8087) (w 0x7741b687e51902 0x10c0bd8b270ffe 0x16a421081f704d2 0x172c137823f0bca))))) (q (q (w 0x17cc52640438b9e 0x2b9c0228453050a 0x217c02185cb0b8e 0x32040d7843f0fce) (w 0x1bf42f98724811b 0x172424a41f78086 0x14ca11fc47f0b96 0x17242e383af041a)) (w 0x41b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,507950),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,1531967),(9,14362820694),(10,12416393279),(12,74962256325246109492125894),(18,137451571470490),(19,118761685377159),(22,1071984270166999208),(24,299617459219596615550576746528),(25,106115355795602),(32,16241320050),(33,13893107841),(34,1094496219915993147),(35,132506252443793),(38,4827800332119499195876286886166664),(44,1080969473886789656),(45,1080981571199049814),(54,62871669594184056575180936),(56,340322744817758476707305367621765192671270),(58,4888650045273050160951217225130016),(70,4543806986307496991853071403802671),(72,9187559530828378996889),(73,114910240563337),(74,133605495595214),(78,8265006135117924860033),(83,8265069192108703334433),(95,4722659249284775673885),(96,1094498969097773234),(98,869294244422115472),(104,9187564047073665196177),(106,648561780674912271),(108,73148498597870853594488961),(119,9150666030585996312720),(120,15101239507),(121,481935743771099215),(123,65591900248762061748813964),(134,1121531012490952889),(138,7896048723000072126550),(139,75566756119534371639787724),(144,8855446047466539458593),(148,66800826086393288456257672),(149,123160135016604),(150,8154433764214355206280),(158,84672664182919),(174,531485236149411875),(176,3947882487389488463886),(177,118211191816345),(178,91819019944070),(179,94018043199622),(180,98416089710726),(181,124804368777350),(182,132505379938449),(183,92918531571846),(184,95117554827398),(185,99515601338502),(189,8892402621749917253808),(191,851243555451494426),(192,576523981604839483),(194,1121523315976560841),(196,11275657350),(197,134706416476306),(199,9224489062619445690573),(208,16644980855),(211,1089998668676251814),(214,619043773083218630849585438749),(216,2170465435547780508135207559380998),(219,11544125578),(220,12483649674),(222,1121523315305160857),(224,1126002723126460554),(231,136353267253359),(233,576523981403512891),(236,136355683942519),(239,864776896872398881),(240,614090803299569466091246313504),(244,4722659247084745785361),(245,123709488226508),(251,123158188269646),(253,1116998273187455034),(254,4722659247634904195089),(258,576525630872313915),(260,531473140380483654),(262,4759777938856389074963),(265,102266662445202),(266,133053390684339),(267,133052988022930),(268,131954281291866),(279,33853944681719847509622818),(287,4759777943805064175686),(288,9187577554574280925337),(291,995362593965752394),(293,136349642924089),(296,1089994268011929714),(303,75264487721594724554514639),(304,6936818043812565958807),(305,136351858401432),(307,977343248056573984),(308,132505715466441),(309,995357646566055968),(310,963829149901381707),(312,549471593488007194),(315,1035891143395270710),(323,136904298438801),(325,247606446115881701997610811420),(342,4722659249834732945440),(345,138004884422849),(346,1523775),(349,136904298954956),(364,11879637135),(370,1080983221070987393),(371,132504104689837),(373,1080970025790406800),(375,517963990832963606),(376,807172572689278726433099333704),(379,136352327802986),(381,131956429291649),(387,599232500218713724553526886600),(390,74962330121205961467527345),(391,619045284278066755054643683514),(395,1117024664419311718),(401,72846488431829688402452620),(404,106115422945461),(405,1117019159478525991),(407,828755250638954631),(408,9261387053816065310918),(413,8781582535822331199626),(421,576514084523606048),(425,495439944778072134),(426,495439944778072078),(427,495439944778039310),(428,495439394686681102),(442,1008911879848984609),(443,1099010263091732652),(458,1013428127685329041),(460,4464630027627574779929),(461,123709555286161),(464,1008923428546789520),(466,86321931640974),(468,1126034063368880300),(470,123709622419609),(481,1085497268072161446),(494,508960090112598033),(495,531473140380483606),(496,531473140380385302),(497,531472590289027094),(510,71333560143779537324466315),(514,85769893765148),(515,9187568552323432063090),(532,136903761952921),(535,4169428079254035619857),(536,10201554968),(538,20273120544812656402614583542491201563),(539,1117010368218013782),(540,43525794023552192283533344),(541,549489738181591066),(542,549489187821797402),(555,436899197137412125),(556,510089329938044392780948045871),(557,4501537040870077489214),(558,517964540790104138),(559,12550545547),(560,463918595744325646),(562,72846562326917117336223944),(563,576514084792107088),(564,62266542601589535667847226),(565,1121529909959033000),(566,4722915982503162921015),(567,517964540790063178),(576,136904298954897),(577,15906513073),(578,923333041904107668),(579,1884387),(580,1982691),(581,544971292731129894),(582,9187577551823958278313),(583,3948071662766516789327),(584,1121529914053107933),(587,7932942210597533524001),(588,414381199000559645),(589,8375353294700218466342),(596,576523981403512894),(597,599232500513758032092539084847),(600,136903694680245),(601,481935193277063182),(602,12952510513),(603,16711950543),(612,616567590146598210915469172888),(619,16711950481),(623,116010960453811),(624,2271899769509577041454780643360774),(627,4058639516323945988113),(638,1035941176878686272),(646,21270122678718304475071195484671901728),(647,4243165518152532975645),(653,136904298963161),(675,5050924178894925745583086393319553),(678,123708548259985),(679,544999333096251417),(687,508942496181977120),(701,1089977221353717857),(702,7895909072372920229905),(703,1121523315305357481),(717,1982587),(718,4722897970854976249918),(742,8892402623949208944816),(745,113809789468807),(748,118211392782471),(750,1035947225669755014),(752,14430101639),(753,544988887132012576),(762,864738961506115607),(763,71939572733228475556675718),(764,38690090632502035968614432),(765,995412625906122888),(766,1126033512271093948),(767,616567892746987983952527294593),(768,864776897476436001),(769,4464404830053214715921),(770,3187015),(771,10336018579),(772,4243161012903638130713),(773,1035908187906162790),(774,136904298930380),(775,126458870554720),(777,9187564034978970435768),(778,1080944184179867760),(779,702641815480746012),(780,4722884455656503885871),(781,75264672261105151725215952),(782,75264192533143951865381008),(783,134703127953589),(784,16711950544),(785,1116972981198831736),(786,1126034063368880305),(787,4722884457307113709630),(788,80273610948714),(790,702640711069343769),(791,508960089509019662),(792,133055739748507),(803,8855486620552029077654),(806,684627416971264024),(818,1121528813870252208),(820,136905372852449),(834,508942495779250208),(835,1126029662168252597),(837,842253403660337206),(838,837749804301860922),(839,123158188269622),(840,436899747295928349),(841,7600554004360494235662),(842,927821796849270862),(843,3800470679781707800623),(844,1204366),(845,1117015866715676750),(846,80273610948698),(848,1008886590141939808),(849,1121523863249158325),(850,128106058154153),(852,3948067152569081397327),(853,1117024664621359281),(855,16779190479),(857,972895730300936330),(862,131954348875957),(864,1126033512270889141),(865,15101264085),(866,1007670),(867,6789199049178161004692),(869,13825335350),(886,8265105217604838694970),(905,1121528813870096557),(915,1116998823077904536),(923,131948845293658),(930,1117024662808698958),(946,4058765631409311236110),(954,1008885488952279089),(955,1080969473349263407),(956,508960089509019718),(957,14832836817),(958,15101264072),(959,16108011631),(960,4722659247634904252433),(961,35667370426252419142180911),(962,1089970077414260850),(963,9150666047626010296409),(964,1523758),(965,119311441690777),(966,1572927),(967,4722915986902954598462),(968,616567892008685805612539707424),(969,74962330121229603585056975),(970,8781623074816718921863),(972,8781627576767011668110),(973,116562259992721),(974,1126033513344630965),(975,33249260347934903160397866),(976,9187573055922724569288),(977,4464621008333423632416),(978,1080949679992873053),(979,10268819591),(980,414381198463688730),(981,4722803382066648186909),(982,12483256427),(983,12886425663),(984,968391031765778567),(985,136353335009399),(986,16643973207),(987,16644751479),(988,16644882551),(990,7637848342013284106256),(991,1094477525801844870),(992,118211527385238),(993,36574359983911165934223398),(994,10537255051),(995,102266997989522),(996,134156459008138),(997,123709286916303),(998,1126036812349456562),(999,869297544836251801),(1000,123709018415257),(1001,132506252411087),(1002,14429659278),(1003,14429667481),(1004,517963990832963654),(1005,84672663699510),(1006,963850593868234838),(1007,968384431072116872),(1008,132506252411081),(1009,990898031430893708),(1010,1008911882130563130),(1011,123158188269658),(1012,65289816381322892860866696),(1013,864771402066083904),(1014,837755852756664378),(1015,117658080182418),(1016,1089994819714613463),(1017,15101264079),(1018,1040449725382910154),(1019,86322065752118),(1020,702645114417717281),(1021,15101190297),(1022,1126034063369142476),(1023,15101305032),(1024,137453719003309),(1025,16107815023),(1026,36876591452328371157786674),(1027,8264798949191549976654),(1028,599232500513758001301515862063),(1030,44131105699797613446176793),(1031,619045284278066755054710816920),(1032,136353267245134),(1033,117660630048832),(1034,80273610948662),(1035,1117010368217661497),(1036,1117015867252219958),(1037,1121530459983323305),(1038,1117015865775882297),(1039,13892821131),(1040,13893066891),(1041,123705326420022),(1042,12953542840),(1043,963869287847886934),(1044,14315123807345938333762),(1045,864790096045736000),(1046,123709622001783),(1047,12550611091),(1048,136905506881720),(1049,1080977169931051089),(1050,1949883),(1051,9224241334399545000109),(1052,1126006022265520282),(1053,1126002723126460555),(1054,864771402401169472),(1055,15101255888),(1056,102814740168794),(1057,12885426239),(1058,132506252378321),(1059,136352327721024),(1060,136354475204704),(1061,136905506963634),(1062,1121528813467664568),(1063,614080524773717556881762517024),(1065,132506252452049),(1066,136905507012824),(1067,136355549544577),(1068,8301989706254349369408),(1069,9187528005075795230806),(1070,136355549806721),(1071,136354475802753),(1072,136354475286582),(1073,57126467636042162480873497),(1074,132504104575133),(1075,16174817453),(1076,1523835),(1077,1089997560506671187),(1078,927847083804196911),(1079,113262583472192),(1080,14429921343),(1082,121508115734677),(1083,1117019166458519654),(1084,102265051635847),(1085,74962293218737005958398120),(1086,1085498366644265136),(1087,1966191),(1088,549504033309073455),(1089,123152752181295),(1090,15033294944),(1091,1040445877024571527),(1092,15101264077),(1093,1008859097048932395),(1094,517946946456313882),(1095,136352328261805),(1096,4722875425365692899360),(1097,864792845160382608),(1098,126449877377063),(1099,9224493565118152016072),(1100,36876591452328370553446455),(1101,1008908577555210283),(1102,126457662529583),(1103,9224214311702067773611),(1104,35667554709024130031992854),(1105,33249407921889691792883726),(1106,12953518253),(1107,106115489996969),(1108,10335953035),(1109,8117436682278578323596),(1110,4722915988552020713534),(1111,1126034063570641106),(1112,963854992854368390),(1113,1116998267818156087),(1114,15436013655),(1115,36876480744838482845556778),(1116,9187564047075276095689),(1118,16643973226),(1119,6973445756352803045408),(1120,4888650045273050192476414616731680),(1121,1116998270905163831),(1122,1116994970223206443),(1123,35667111987164711735386134),(1124,4722911482202070376473),(1125,132505379938511),(1126,576527830432464958),(1127,33249260347934903093248014),(1128,4538191809097368862745),(1129,13892763783),(1130,463901001410535438),(1131,38690090632502035633012768),(1132,35667111987164711735410735),(1133,38688024583653332080656413),(1134,8781582536372087013514),(1135,75264635291046463315312792),(1136,1117027414004408500),(1137,292188609098676389906676637721),(1138,129757137608891),(1139,137453718962293),(1140,7121294478553769984138),(1141,137454792966325),(1142,9224489062619110146260),(1143,292188609947429303470743019567),(1144,132505044328583),(1145,134156727894226),(1146,1085497268072218825),(1147,6604465837232668205094),(1148,6973445756352802979872),(1149,14429937811),(1150,1126020866880536749),(1151,9150675061424751337652),(1153,8781618566815152193671),(1154,5071065444290491484731816502820896),(1155,118207634554904),(1156,1126034062026743995),(1157,131951059542065),(1158,1035860353109843982),(1159,14429569159),(1160,74962293218737005958660296),(1161,113259899117592),(1162,38992100843584694522404889),(1163,8966131047950527881366),(1164,4243233079294842822703),(1165,12013715603),(1166,4280162589091381600311),(1167,1013428127551529110),(1168,596758434119136660111943434392),(1169,1040449725315760270),(1170,38690090871222506590363704),(1171,132506252443863),(1172,11476779147),(1173,134704738697416),(1174,136903694753961),(1175,1121528813466951794),(1176,121510599164104),(1177,4722803379867624931353),(1178,1085485721589465289),(1179,123709622509772),(1180,616566986126441793166587379918),(1181,1040455773166624934),(1182,121510196510920),(1183,1116998270905221177),(1184,36876296263881448235851818),(1185,123709890961623),(1186,131955220668495),(1187,9187577558973267247304),(1188,1035913683047768091),(1189,581012736281559062),(1190,1013431426354913487),(1191,74960263297668294092652576),(1192,8818557095911009960143),(1193,515043508832489561450664263814),(1194,15101296841),(1195,5071204103247183447985966744797240),(1196,62871522186868501603516555),(1197,12953493680),(1198,137454792941781),(1199,4243215057748501389391),(1200,74962293209714411527741616),(1201,508960090113040416),(1202,105563317329944),(1203,32341680539510592244146190),(1204,8486339975326143471630),(1205,4353827965996116664345),(1206,1035951066040360999),(1207,119310837670039),(1208,599210131622608037963446575146),(1209,13892763787),(1210,123709555376328),(1212,98967590625448),(1213,136905573990569),(1214,118211594494102),(1215,16107135088),(1217,4353895520541424082966),(1218,123709823754385),(1219,8486466101407296118831),(1220,1085498366040187053),(1221,136903694655641),(1222,1121520016703504534),(1223,4464404833902378024992),(1224,580990743364321294),(1225,8892402629997260972201),(1226,1990894),(1227,127007553347719),(1228,1121528813870317781),(1229,9150675063077240275156),(1230,72846562326914918312706221),(1231,16309403835),(1232,134156727976156),(1233,1121529913046163637),(1234,1040449725517127830),(1236,1121528813870252205),(1237,1071971074416623761),(1238,13892763793),(1239,86321730297995),(1240,71939572746743123132670154),(1241,549472143847866394),(1242,12953518237),(1243,58032498107127562383130638),(1244,9224493566767822192852),(1245,810742502202146832),(1246,136355549028458),(1247,123709890822301),(1248,72844901764127625510502540),(1249,113809789468811),(1250,133055336538247),(1252,98968060395688),(1253,4722915986902954262575),(1254,1117025761380802674),(1255,8154433776310325674119),(1256,1126034063167815853),(1257,1071971074416656519),(1258,121510196502728),(1259,1035907082286850064),(1260,9224466514378899931270),(1261,118757524668551),(1262,8486475169637500305608),(1263,1089973926241869994),(1265,75264635363109005894017224),(1266,1121520017039089872),(1267,94018781454477),(1268,133606837903547),(1269,130307229155533),(1270,9187550532427432263849),(1271,1126034063435989165),(1272,7600761173242425229377),(1273,1121530463808970968),(1274,136905507045596),(1275,9224457520926627954845),(1276,4464643554371925901368),(1277,136355549028442),(1278,12482764855),(1279,1094506665947603148),(1280,133606502310101),(1281,9224471048769685340372),(1282,15101239504),(1283,544988887400505424),(1284,1085498367919128681),(1285,1099011915580711112),(1286,1040450275608510671),(1287,1121528814205984976),(1288,1228939),(1289,4169256924873861890073),(1290,4501442453732627988506),(1291,941318849084227671),(1292,477900774514168514617399189647),(1293,436899747295928345),(1294,137453114974355),(1295,1126002723327918234),(1296,74962293218733706215817416),(1297,1126033512673747122),(1298,4722897966455654572094),(1299,1126003273486450845),(1300,98967590600758),(1301,16779190503),(1302,13892796561),(1303,1040453024387563727),(1304,1071971074416672966),(1305,16779108559),(1306,4501550554418812665918),(1307,8781695141208057585831),(1308,119311374598343),(1309,120956816359563),(1310,106114483200145),(1311,47152829808888300381601824),(1312,14564352151),(1313,15101198493),(1314,8117522241875204046988),(1315,123708816728209),(1316,7584211006),(1317,806210858115325990),(1319,118210050629785),(1320,8744779075131332714570),(1321,16241279039),(1322,136902151110825),(1323,1089941486756053102),(1326,4888650041646273021931081220554881),(1327,1126029664315941052),(1328,66498742345067553988214924),(1329,869298094726283417),(1330,1126034062026694813),(1331,8892375600151548895408),(1332,16617195862012337906097615151594356742),(1333,2028466291749552967052931537059858),(1334,16309428455),(1335,14429593735),(1336,36876480744838482845556810),(1337,72845935029516825448022185),(1338,118211594018951),(1339,8966158069548157419667),(1340,909366),(1341,481935193277063238),(1342,1126033512673779925),(1343,119311374639250),(1344,16107036726),(1345,68010047175517434285293712),(1346,68010047157495888950247560),(1347,123709555286215),(1348,302092130261716851470801526863),(1349,118761685926041),(1350,14832697501),(1351,4722915986902954401854),(1352,123153557487707),(1353,9224489062619110146265),(1355,12953452701),(1356,1089989871509602502),(1357,1089998117913944265),(1358,8892402627248079315142),(1359,129757137567931),(1360,8375371313497647243314),(1361,74959009202801906993725487),(1362,12550643854),(1363,132504104698001),(1364,132504104444049),(1365,1035947225669755031),(1366,1099011912359174291),(1367,102814740168758),(1368,1085498367919333575),(1369,1085498367919333552),(1370,11544125594),(1371,133605831139541),(1372,133605830910133),(1373,123709823770769),(1374,15436726383),(1375,1949819),(1376,133054732394574),(1377,9224471048769685364950),(1378,106115422830746),(1379,1040450275608019079),(1380,9224462010780346433682),(1381,106114684625049),(1382,1126034063368921276),(1383,132506252443860),(1384,9224218816401005486251),(1385,133055337078985),(1386,65289816507438526236926088),(1387,106114214731921),(1388,132506251927697),(1389,6825871803763126665248),(1390,132504104665233),(1391,127008090284167),(1392,508960090381475872),(1393,1126034063436251341),(1394,13825433678),(1395,136903762043084),(1396,106115490029721),(1397,71939646596776410427867342),(1398,136902151110809),(1399,1121523865061171353),(1400,75264192600716640591208649),(1401,136903963140277),(1402,9224462011331243311274),(1403,1121523865061040297),(1404,106115020071065),(1405,123709286916241),(1406,106115221594269),(1407,12550643862),(1408,869298643206905910),(1410,864793943195304000),(1411,9187564043225576104141),(1412,8892393620597372199057),(1413,1044962122311327951),(1414,9224218816401005445275),(1415,1121528264047395029),(1416,990878239617589387),(1417,136905641001160),(1418,6936754980772325261457),(1419,1103488024195801264),(1421,1085481323207377038),(1422,11275657359),(1423,1040449725315375251),(1424,106115422847129),(1425,941312800562167878),(1426,136902151209113),(1427,121510599155912),(1428,106115422691473),(1429,6825826766117115674662),(1430,9224493566767822201045),(1431,66498447057536491931697290),(1432,1071971074416656523),(1433,481935743771074586),(1434,133605160050835),(1435,102266997989527),(1437,16309428431),(1438,1117015867454570701),(1439,13624262795),(1440,130855776862347),(1441,9150634522432981614804),(1443,103916332540050),(1444,1121523863517593781),(1445,1085497268072095913),(1446,896281202871910422),(1447,1022375945392742442),(1448,869296444452053046),(1449,133055471313042),(1450,1040450275608486035),(1451,1126032412759253165),(1452,4827787959670097466175069914259470),(1453,134706416214162),(1454,1126029663242092732),(1455,292184981509560804576304766998),(1456,36876296263881447094837295),(1457,38688024583653881769361433),(1458,1040455773166624902),(1459,4169459600053044912142),(1460,1089989321216409735),(1461,8265109701964690702432),(1462,9224471038323385139356),(1463,98416425255046),(1464,9224466535823135162514),(1465,1080977166776877137),(1466,1085497266528452713),(1467,6161892629038070423602),(1469,1121530463204548777),(1470,72539607897473163519901710),(1471,7083964105503468544064),(1472,1071983720075411590),(1473,14362271834),(1474,6530642832140206948390),(1475,3837386685927263756335),(1476,9150593965844059193473),(1477,8154397743114857177230),(1478,131955220668463),(1479,1071983720074961031),(1480,5030634340744122556166244063109270),(1481,117657945956491),(1482,968379483135492160),(1483,9187564047074940698790),(1484,1013431426690441373),(1485,8264974609920868843616),(1486,13892796551),(1487,1008908581582118970),(1488,74960484942359143194820670),(1489,71939609676263915861434572),(1490,53332555513885),(1491,98967590600794),(1492,7969898747490334834833),(1493,50033081278518),(1494,4722803382616336891921),(1495,837768498281513018),(1496,516155),(1497,6936818043812565958802),(1498,8855401031262616313939),(1499,71939609680763667063554182),(1500,14429692051),(1501,8486466157489234174016),(1502,1126002723596443818),(1503,1071983720074371111),(1504,10335936647),(1505,106115422945456),(1506,1126034062026678453),(1507,121510397894802),(1508,1116971876787626000),(1509,1008891537675518010),(1510,702645111263445025),(1511,1121528814205984944),(1512,9150287705671201398812),(1513,1116976276981891161),(1514,936852637952909448),(1515,4058765631409378418702),(1516,1013422628717961364),(1517,846763051541749900),(1518,73450730012249808406995078),(1519,1121502422503882887),(1520,12953542832),(1521,11879669898),(1522,75566792796825545541370002),(1523,74962293209714411527602344),(1524,16175194339),(1525,137451571470475),(1526,6936818046562083356826),(1527,846779545826812051),(1528,14362001471),(1529,1035951072483483750),(1530,1085491220020134100),(1531,106115422896298),(1532,4243192539750297198647),(1533,1121526065158389941),(1534,9187577554575019221164),(1535,136905507045564),(1536,14832722075),(1537,614061785537713993934566711328),(1538,4243246590093725286470),(1539,1126034062026645661),(1540,1117024664621359272),(1541,1085495067505451184),(1543,1099008064873668765),(1544,1117024664621293736),(1545,963820353808359499),(1546,1117015867252736089),(1547,1126032963924402349),(1548,1080981022584717456),(1549,972895727415115923),(1550,8597218685024632193230),(1551,557138306461838821665126088838),(1552,132506252288153),(1553,1121502422503882858),(1554,117660629778495),(1555,1085473625149415478),(1556,1080977166776803382),(1557,918845935957803149),(1558,869293696008462390),(1559,1013430877001801935),(1560,123709488234700),(1561,7600923328665922953231),(1562,1117015861547720747),(1563,436884901942657053),(1564,84122774093878),(1565,10268844167),(1566,1090003064104951922),(1567,4501523517975896342554),(1568,136354475286618),(1569,4353827965996922167366),(1570,941311152100073542),(1572,4888650045273050160951217225138208),(1573,1008923977161121878),(1574,481939042305957930),(1575,1121520017106133149),(1576,128108205834441),(1577,4353895520541424107599),(1578,1126033512673271955),(1579,7084252339176946802713),(1580,936828446616674440),(1581,1121530463808970936),(1582,1126032412759138461),(1583,8265069165717538734161),(1584,1116991675178483832),(1585,8929233055646141317142),(1586,9150688575523980214422),(1587,130302598029450),(1588,40213690607661051081740476073246277691),(1589,9224489062619445428397),(1590,1013431426757615773),(1591,124806650757288),(1592,98967590600871),(1594,134156257820859),(1595,995413729243398294),(1596,4464630029828476837910),(1597,1013428676367556761),(1598,102816485359770),(1599,10201063448),(1600,123158188269674),(1601,136904298914000),(1602,810742502202212376),(1603,134156727574675),(1604,98967590600810),(1605,4501415414540529975325),(1606,927840490828922958),(1607,1035941169227751463),(1608,549472143847800858),(1609,15435948079),(1610,481917598943272974),(1611,4243237584543737667631),(1612,16712081601),(1613,136905507012792),(1614,486447588594638895),(1615,1008919573410086987),(1616,1080990361922691111),(1617,63),(1618,136905372475561),(1620,1085495069049110696),(1621,4243215040154167599151),(1622,8929151952371149299727),(1623,134156257861819),(1624,1121528813870399656),(1625,12483256435),(1626,16242229367),(1627,517946396499173398),(1628,102258205646891),(1629,9224462011331243352234),(1631,517946396499173414),(1632,8264843986837359870045),(1633,133055269232695),(1634,1008905284121591904),(1635,136903694917816),(1636,47153494062834282639663137),(1637,54408008319310177917214753),(1638,702645114417979425),(1639,1035926881885814886),(1641,13825335343),(1643,9187406391946964574286),(1645,106115489964177),(1646,102816283836554),(1648,7895913608963064643670),(1649,137451571470493),(1650,117655999504470),(1651,113812004118673),(1652,10537345171),(1653,10537279627),(1654,137451907014813),(1657,8892402629997260775591),(1658,123709554925713),(1659,123705595469969),(1660,36876296268389996135407695),(1661,9224466535823403532434),(1662,136349911801884),(1663,136902151151773),(1664,1013429227197423769),(1665,12685099187),(1666,1121528813870317752),(1667,136905372737756),(1668,123709823328401),(1669,136351925076011),(1670,136905506914492),(1671,136905372737757),(1672,1099002018902016177),(1673,136902151209141),(1674,123153557487675),(1675,864776900026572833),(1677,117655193960495),(1679,1117005962520567865),(1680,15436791927),(1681,4169401059855294529565),(1682,810742502202245148),(1683,1121530463137374361),(1684,549472143847866410),(1685,4501523500931586908202),(1686,247607957310063223079140941863),(1687,1080962878159519856),(1689,136904298856605),(1690,707150363447312490),(1691,116010960494771),(1692,1126026914797846614),(1693,9224471048769685110969),(1694,1121529914052772009),(1695,12885909568),(1697,8265069192107898028065),(1698,1121529913448792245),(1699,864776896872423488),(1701,1085498367650832557),(1702,98967926169768),(1704,15436013683),(1705,355820107844632593),(1706,58337533795946528882434106),(1707,106110926061674),(1708,113262180917326),(1709,124807523311784),(1710,16643973210),(1711,1116998823144915064),(1712,1126034063368921269),(1713,16644006008),(1714,15436046438),(1715,9224466529224052015272),(1716,9224466535821725835442),(1717,12483256374),(1718,1080966172666880043),(1719,12953493657),(1720,106115422855313),(1721,132504104665261),(1722,8855301930079440609313),(1723,102264782938136),(1724,136355548946544),(1725,126454038716440),(1726,9150512885652569923662),(1727,9150422813660022513722),(1729,869297544500707496),(1730,7895891089862395871265),(1731,54408008319310178454085665),(1732,12953428113),(1733,136902151053457),(1737,7600761203479598972961),(1738,8855139800492855271457),(1739,1126003273486385309),(1740,56826155056903920744022156),(1741,869295894763380881),(1743,131953878589552),(1744,614090803816416128959361179798),(1745,136355684073591),(1746,9039994594235594236111),(1747,1040450275608486038),(1748,4501487472134567878682),(1749,5030639292806548086613194419929238),(1750,8523373161384681005198),(1751,1080994214576455824),(1753,8855401009271242760281),(1754,7895909108658951888924),(1755,13624287371),(1756,1008911879848673313),(1757,102265051594898),(1758,53198934853679317580349574),(1759,10537320587),(1760,9150512881256066572303),(1761,2914864813214439653390),(1763,544971292731113504),(1764,3914970573366998548740554527744143),(1765,74962330125720556278251693),(1766,4169446089253156413457),(1768,837748703783444496),(1769,102264246067216),(1770,8264848490437457002592),(1771,837755302396936330),(1772,113259765170310),(1773,123709018439833),(1774,1085491220020142233),(1775,132506252443801),(1776,9150675055377772871837),(1777,1080987065535692849),(1778,9150593952648576835612),(1781,9150593984536695742522),(1782,1116958684795871261),(1783,123157785567328),(1784,3948017612972643278877),(1785,3947959048583220944913),(1786,137454054547613),(1787,132506252402888),(1788,7084198295981418356761),(1789,7084387477404552478753),(1790,12550586515),(1791,16778748061),(1792,7084391982655930638369),(1793,102814740168732),(1794,1080966725309087856),(1795,105565599522880),(1797,837749804301860987),(1798,1126033511935549618),(1799,7674750842310646415500),(1800,1116995522328051832),(1802,74962293218733705880248520),(1803,842257802512646278),(1804,8892402616801443791046),(1806,1008889889078911009),(1807,864770299802632225),(1808,1008885488482263073),(1809,9150670554527931424966),(1810,702645110793838625),(1811,8781587041621317828747),(1812,619043772972988578604921487516),(1813,8892366595151921602767),(1814,414381198463688733),(1815,8523368657784717525126),(1817,8966158070098450620623),(1819,576514084792107040),(1821,58033752485730072190738479),(1823,13892788359),(1824,13825335386),(1825,8265069139327850340378),(1826,8892199930625599651856),(1827,8892402629994643587241),(1828,132504104640657),(1829,15436013658),(1830,576527830432464955),(1831,4169428061659701846030),(1832,657605269786771562),(1834,707145415577878634),(1835,126457662595150),(1836,15436013674),(1839,131956831346800),(1840,79172823998480),(1841,576514084792041504),(1842,3800385093794521276433),(1843,106115490029747),(1846,1117005970171502670),(1847,136352327802970)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568379 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25040d981ab09c1 0x5742e585c7041a 0x172411f82d105da 0x7dc17d850b0b96) (w 0x17cc382415d88fe 0x57426a41ab8ea2 0xcdc271851f095e 0x11fc4af8c4b15ce)) (q (w 0xbec1fc85cb0b8e 0x5760fb832d10be 0x280c573804515c5 0x9442a885a714fa) (w 0x217c02187e702ba 0x2fcc640848705f6 0x147c2c38546808b 0x2b0a0aec2fb10be))) (q (q (w 0x1f9c4af82510aa2 0x312c0fb885f07f2 0x8362718ae70367 0x1f942d4848702ba) (w 0xbec42f8bf3008a 0x2bac5368488808b 0x12e450784e315ce 0xbec42f8043008a)) (q (w 0x212c69b88f2808b 0x8ec404815d90be 0x2fa4281885f0b22 0x1f942e782fb0002) (w 0x217c5bd85fe847f 0x2b9c0468ae284df 0x2fa42f2885f0366 0xbec000850317e6)))) (q (q (q (w 0x9420d9c7e50b9e 0x1f940d98551192e 0x32042818bf310be 0x173c17d80450002) (w 0x172c2e38cf88367 0x7dc3f3828588fe 0xbec2818bf31902 0x11442f855104a2)) (q (w 0x1454289826e85db 0x151c293426f85f6 0x834199c2fb10be 0x217c0d982ed04de) (w 0x140c5f98be90bca 0x31a20d9c2fb008a 0x2341968c4b1372 0x10fc22987e50fce))) (q (q (w 0xc7c2de833305c2 0x7dc42f85270b0e 0x32042818bf317d2 0x25742e782fb0002) (w 0x1142f281b309ba 0x1454137823e811b 0x171c44c420d85f6 0x11fc3f2868f0b92)) (q (w 0x18fa11fcbf304a2 0x9be0398c330be6 0x42e5879f0d1d 0x2fcc04681dd0b9e) (w 0xbb617d80450a06 0x1dc57384611895 0x8bc0d883370672 0x14bc16a80a9040e))))) (q (q (q (q (w 0x142c2e485c70a5a 0x94423f81ab03ee 0x40d4815f17e6 0x2740c6868f0b9e) (w 0x8fc17681a513be 0x140c640854b0aa2 0x234106855d05f6 0x11642f80450366)) (q (w 0x1de0fb804304dd 0x7dc2e789671901 0x2a649c8bf2811b 0x7dc2e58bd70fcd) (w 0x57e0228c8106e6 0xfe4288895f0151 0x1f9c2068c4b03ee 0xf3c47982510086))) (q (q (w 0xbec022816d078a 0xcc45f940a990be 0xb8c05482e912ba 0x23cc12883ab1886) (w 0x312c1e783f90b92 0xf143f3885f081a 0x7dc17d804502da 0x12245368486808b)) (q (w 0xbec0af8077008a 0xbda022c5cf0002 0x39b2054c0450c1a 0x57e02280430c1a) (w 0x1d9a0c6c4071399 0x11438385ed0c1a 0x6ae1058c8a8353 0xd520d8c95f086d)))) (q (q (q (w 0x6ce2e585ed1b82 0xcb40d98c3306a9 0x10740af80a91cde 0xe4c1b980430b96) (w 0x1142e78001073e 0x57c422804482bf 0x6ce2fa865482bf 0x17b433380d70dc9)) (q (w 0x281402242078366 0x92c49f420d82be 0x8fe1718358845f 0xb8449b831f15d5) (w 0x92c22584768497 0x179410680450086 0x6c40d4426f82be 0x9bc51082db0822))) (q (q (w 0xfe42f284891cde 0x1140c6820d02be 0x39ba0d8c0431cda 0x24dc0d4843712be) (w 0x10c736804507f2 0x63e225818e8353 0x9be37285ed0d9d 0x6a424485030495)) (q (w 0x83402181b1031e 0x18820c6c045031a 0x636022818d02be 0x63e022815f08ed) (w 0x6a63b385ed0e0d 0x140c08b8a510495 0x8340af85cb0b8e 0x2a4737832d0b4e)))))) (q (q (q (q (q (w 0x24bc736818f0896 0x10c022818d0a52 0xba410383e08153 0x109421b80a90352) (w 0x39b40c787ff1286 0x17240c68529125e 0x2a602283f90086 0x169c4fa8a511371)) (q (w 0x112c20985cb0b8e 0xb9442b841d05c2 0x1d8a08bc0450152 0xfe44a5415f8be2) (w 0xcb408b8c3d0756 0x11442b841300b6 0x57c38341178152 0x1b842f881b282bf))) (q (q (w 0x104c02d811701ae 0x11442b842700b2 0x2bec23b40458152 0x45e24e848680b3) (w 0x11605480450431 0x10c37e85f10e59 0x1142f88768831b 0x1c220c7c0a9031a)) (q (w 0x63c054818d008a 0x2a62278474808b 0xdf40c7ca7b0e11 0xe6c54c863705c6) (w 0x10c3ff8447012a 0x1c0438582fb008a 0x6a617d804508ea 0x1c041d5843f16fd)))) (q (q (q (w 0x81e2a5891c8363 0xbec02281b108e9 0x6c661e81a900b6 0x836022847505f5) (w 0x1c040218bbb031d 0x63e385863706fa 0x1ffc44b89eb1415 0x21542a8818f097e)) (q (w 0x215c02281b10b4e 0x1df20c7c1a905f6 0x82c13841a98736 0xbec0d4818e8363) (w 0x1cc1aa418f808a 0x29ec3b4424b865a 0xb560c785f10432 0x402172c0f30ed1))) (q (q (w 0x2ed417242ed819a 0x57c25f8855187a 0x10fc42b82d505d2 0x16c10682190ffe) (w 0x63c2f8804505f6 0x11f424a815e85ab 0x21544dc84af097e 0x215c2e585c90b4e)) (q (w 0x83402284470ffe 0xcb423742e585f6 0x17c410c843f0ed2 0xb9461e8bb5031e) (w 0xcb422e418f841a 0x67400f803c8433 0x21542ca8325034e 0xb8c174815f097e))))) (q (q (q (q (w 0xb541b987d1031e 0x1ffc42b80450352 0x7e02d82fb041a 0x7c04a8ad30c41) (w 0x215c17d820d0ffe 0x16d4490401f8086 0x1a3c5af8bf2807b 0x17cc2e785c90cba)) (q (w 0x277406787e100b7 0x1140218a8b07e2 0x179c28185cf0002 0x19a421b415f803e) (w 0xe9c2f3815f1896 0x1c1a0afc01f0756 0x17243848a2b11de 0xb8c2e780010b96))) (q (q (w 0x1b3c0c7c04507da 0xe9c00f815f0dfe 0x30742c7415f8756 0x27b4654420d93e6) (w 0x16b455889dd0972 0xfb42f28043041a 0x8bc65b42d5808a 0x33c16a826f03f6)) (q (w 0x4c2448a8b07e2 0x7c022815f0b52 0x57e1d58529074e 0xf20fdc7e10ef9) (w 0x21344228bf50b12 0xf62ad855d008a 0x16e44ee8b5d141d 0x63a137c20d0b5e)))) (q (q (q (w 0x9bc02dca9b00b6 0x14a42e785af0002 0x83401e868f019e 0x1141f88a8b0086) (w 0x33c294805a831f 0x83401e868f07e2 0x173c00080450086 0x1c4c0b68892807b)) (q (w 0x27745078d05179e 0x156c54585c3007a 0x63c0228043041a 0x169c2a888ae807b) (w 0x7ea02dc92f04a2 0x217c0c7c01f008a 0x7c1d3815f00b6 0x57c0c787e682bf))) (q (q (w 0x63e255800082bf 0x21542e785030b2a 0x2d72137c85f008a 0x1f9216ac51f1562) (w 0x16e416a826f0382 0x2f42c78a990b5e 0x18c41db83bd0012 0x217c0228855078e)) (q (w 0x287413787e485ab 0x17942de855b077a 0xb5442f804510aa 0x7140b6861c84df) (w 0x1142de85c30ab6 0x259c0b6807685cb 0x163c3f28c810ab6 0x77400082e50b52))))))) (q (q (q (q (q (q (w 0xb54137851f0a42 0x217c00f80450b9e 0xb5618383b684df 0xb5416f818f0c25) (w 0x10c2e785a90fca 0x9bc25c84c3008a 0x63e42f89f5003e 0x16f2172c55b05a9)) (q (w 0x10c4fa82e5031e 0x9bc25c84c3008a 0xb520c7c85f003e 0x2fa452e42e58b4e) (w 0x20c404a8bff1372 0xb841a182e505aa 0x131425c818f078e 0x114021826f0986))) (q (q (w 0x20c20c7c85f003e 0x57642f804502ba 0x2bcc0ae8a7104a1 0x2fcc243855b078e) (w 0x131425c82e1013a 0x7c2e585c70986 0x576640832d10be 0x11442a828504a1)) (q (w 0xbe41db425190be 0x266428184a305c2 0x2154244825117e6 0x13942718c8102ba) (w 0x7c022818f09ba 0x28aa0aec7e710be 0xb20c7c9f30b5a 0x65c28182518912)))) (q (q (q (w 0x63c5e784b90b2a 0x57402d818f8a52 0x9be00f804510be 0xba40e28b751809) (w 0x170c4758c4b013a 0x320423f85cb007a 0x57402d826f17e6 0x312a142c01f10be)) (q (w 0x147c2578c1d091e 0x11402182850bca 0x9bc5f98c8108fe 0x7c42f815d00b6) (w 0xb963548c4a850b 0x2fcc0228043183a 0x34403b808c8087 0x77404e855b0002))) (q (q (w 0x10c2908bfb0b1e 0x173c2f285a90fca 0xdcc42f801f008a 0xf601e82e48087) (w 0x1f9c14283730086 0x16c1378c8117e6 0x10e00f885f02ba 0x32045f9803d0fcd)) (q (w 0x217c0ae805b04de 0x3642ca403d803e 0x1de42f80450b52 0xf41b98af70a4d) (w 0x11402184c500ee 0x57402d852904de 0xcb4123801f10be 0x1f9c0af85c71902))))) (q (q (q (q (w 0x13745448c80807b 0x16c1378bf3007a 0x171c42f87e702ba 0x283a01ec01f0b96) (w 0x7ec01e4043908a 0x27b200fc045003e 0x131442a85030912 0x17942ad80d0807b)) (q (w 0x16e2728c5d181e 0x10a03bc37306a9 0x32ac00040439332 0x7ec0c6408d8476) (w 0x7e022801f03ee 0x18e46a187810d71 0x323427280d10086 0x140c4cc801f0dfa))) (q (q (w 0x8ec4f9855d007a 0x61417040439a0a 0x26a45078c6f09c6 0xf42ae80431196) (w 0x25a2021c9f31332 0x324c4664045921a 0x34600f88cc813b 0x19e204ec09d0001)) (q (w 0x7c38186f111b6 0x5763c6800081b3 0x1ebc2cc8c9301a1 0x1abc2d38cb50b52) (w 0x23320afc04302ba 0x1c820c2cbb10b3e 0x2fe42a583a7041a 0x82c23f852f0a66)))) (q (q (q (w 0x1bac39587230e5e 0x1ca42cc85a90b4e 0x27bc14c8212831b 0x15044c58cd7017a) (w 0x20c42a8880f0a7e 0x57c3698e57031a 0xabc466418d8086 0x57c3698e570dfa)) (q (w 0x57c55e801f0086 0x63456041f78086 0x10c0af81f7090e 0x15745de85928087) (w 0x63615888cc82bf 0x1bf20fbc5731199 0xa6447e420d9a3e 0x9be2798b66848f))) (q (q (w 0xa161c885050a45 0x398a172c7b71199 0x15f437f42f782a6 0x196214ac28d052a) (w 0x53c0a486ff15d2 0xe7c539804685f7 0x94c32c814d0e6a 0xb3c14888270cea)) (q (w 0x7e46b88aa712b6 0x2b6433a43078026 0x1bfc0ac814b0e6a 0x20bc3ee4307860e) (w 0x1f72192cc3b19d6 0x4c4178c3b08be 0xc1e18383318cb2 0x1cd40ac83250cb1)))))) (q (q (q (q (q (w 0xcc60a58330864b 0xc843ee807d0135 0x1dec3ff811918ce 0x6a42e08c7d17d6) (w 0x89c10d85a90b7e 0xcce009828d0596 0xccc55281131431 0xa34165822512b6)) (q (w 0x279c13c43338026 0x44c112821b025e 0xccc39a814d0cea 0xa34165824d0cb2) (w 0x7cc5f043338026 0x4c6b88333104e 0xccc19886fe8667 0x1aec1418aa28663))) (q (q (w 0xcdc58a8bee866f 0x18340f287dd0156 0x291c67a86bb00fa 0x33dc55288a915fe) (w 0x4c00f83070e7a 0xcc433a83330dfe 0xcc433a80130226 0x1bfc1988675064a)) (q (w 0x3382055c3330026 0x18ec0a88675074a 0xc1e05587351b0a 0x4c192c2911765) (w 0xc1c3ee804f00a2 0x54433a8ce915f2 0x361431d815b0dfe 0x4a183c0ab0e6a)))) (q (q (q (w 0xcc606f81410226 0x5446c28675060e 0xc1e055863b0e6a 0xeb40e4844b11c9) (w 0x2ba41298a85104e 0x4c18382cd0596 0x209c129832e8667 0x4c1998295051e)) (q (w 0x37c0a281410036 0xcc433a814f0dfe 0x2a9214ac0ab0c76 0x4c198c1131782) (w 0xa5432c81490cea 0x291214ac0ab0c76 0x9840a043339832 0x35340a486750226))) (q (q (w 0x18ec12b824f0cb2 0xb2c0cb80130156 0x46c5d94261859a 0x4c14a882f0fba) (w 0xb2c0cb87271a9a 0x3a2130c261059a 0x19d408a8141018a 0xb2c130824d05f6)) (q (w 0x4c14a80ab0c76 0x377a062c0130526 0x9ba08acc21137e 0x45439e87331826) (w 0x1f7403780810e42 0x196433a882f154a 0x4c37f8155029e 0x18ec1838295018a))))) (q (q (q (q (w 0x89c12e40ab8156 0x8c08040c58b16 0xd405180a10246 0x12f428185248143) (w 0x98606181308247 0xbb2137cae10e41 0x357214ac2dd0632 0x15dc36f41e183c2)) (q (w 0x88c35142ed8e76 0xb0c11881d485f7 0x8c62eb85db0b92 0x8c2183c0ab0f21) (w 0x16ac055827f034a 0x8c600986d51986 0x176c2e480ab11f1 0x112c3068306866f))) (q (q (w 0x172419ccd0d0aa2 0x1b5466187b70bb6 0x141c137434f866e 0x2ac4f485e70e7a) (w 0x1b5466185ab1a42 0xd3c39a84450026 0x8c408986751706 0x176c0008013066e)) (q (w 0x9be1278d448463 0x1bfc3db82551935 0xcde36a8cc30462 0xdf4136c26d06a9) (w 0x209c6b8863b00e6 0x1cf42838721066e 0x9bc00089e90bce 0x1edc69085d70bb6)))) (q (q (q (w 0x4c36a8cc30b56 0x9b219bc2310dfe 0x209a136c5d700e6 0x9b2147c28d051e) (w 0x46b8863b06fa 0xa3c68988270bb6 0x9b4519872084db 0x348419b84c110b6)) (q (w 0x330c2d585750f6e 0x8c437f80130daa 0x295437f42318e76 0x4515873d03ca) (w 0x1b5466185ab0bb6 0x1edc11881dd0026 0x35c437f426d9a42 0x8c40f3863b03ca))) (q (q (w 0x34e42ed80130002 0x330c2d58d21104e 0xcde13680130daa 0xb221a7c5ab1a71) (w 0x79437f828f049e 0x9b40008337069e 0x1edc661823103ba 0x1b5400985db1a42)) (q (w 0x142c2d583a88463 0xa5c009855502f2 0x224437f426d8026 0xa0c35d8293003e) (w 0xdda147c0130156 0x5d428583378aa2 0x2b321a7c28f0026 0x142c00985ab0aa2)))))))) (q (q (q (q (q (q (q (w 0x10a446f435f851e 0x96a1d2c5511062 0xd241d283070852 0x15446868bff0672) (w 0xd7c00f86ff03ca 0xd3c1478bf10d76 0x8c4466426d84da 0x1cec2778a34851f)) (q (w 0xc1c2d08732860f 0x2fc4118873b0e82 0x1a12136c26d060f 0x209400f43398156) (w 0xd3c2ce8732869f 0x1aec27a8bf10462 0x9b6009826d0e7e 0xd3e684854d0ffd))) (q (q (w 0x9b411d83390d75 0x7245ff8cba8673 0xb341afc5a9037e 0xc1c12a824f104e) (w 0x4c19c86ff0526 0x2fc4147426d84da 0x5e42ae83a8851f 0xce6122898e860f)) (q (w 0xa3a1d2c6030c75 0x1cfc67286bb1a36 0x129c16c836e851f 0xebe27d88cc85b3) (w 0xede2d4889f1779 0xa4c2d48c170596 0x7c136873d0026 0x1545f243d9851e)))) (q (q (q (w 0x7d40db82c90012 0xa4c1ec882715ea 0xa3c00f85a9182e 0xa3e136873d0026) (w 0x1cf40fa8be10025 0x4a1ecc82704da 0xf86136873d05ce 0x24242a18aad178d)) (q (w 0xf841ec820f0ab2 0x4c14785ab0526 0x23040b683a487b3 0x267c14743a58156) (w 0x34f440b43e18026 0x2c3413e44078476 0x9b4203873c8843 0x1082203c3d9051e))) (q (q (w 0x16ac11886d511ee 0x22fc6128013051e 0x2ae40c18827080e 0xf842818be90e72) (w 0x1cf436a80ab0d76 0x7c009828f04da 0xf861ec86ff184a 0x9f42a48c550771)) (q (w 0x1ce40c188f70b56 0x205c1d2850317d2 0x2ffc2ab86bb0e82 0xf8414c84e513de) (w 0x9b439e82310daa 0x7c009828f0b56 0x8c61ec86ff184a 0x1082136c4ff0f3d))))) (q (q (q (q (w 0x5e42d58be91ad2 0x44366428f841e 0xcf41b443a59762 0xf8611782be87b3) (w 0xb3416581971a99 0x10de2228e2c880f 0x50222ec2b901a1 0x30e40a0445f8fee)) (q (w 0x11ce5c5814288df 0x11e4555848f88ee 0x123a24ac507028a 0x11e40a2849507d2) (w 0xdbc1898b26891f 0x35c370436d86da 0x128e452801e892b 0x129e37d82450dcd))) (q (q (w 0x21ea255c06f11a9 0x3932262c17509ca 0x100c4b544db8ae2 0x144603f87d489c3) (w 0x393228ac3ff1c6d 0x13cc1aa452f89f6 0x65c11387848a67 0x2b5229fc2cd0596)) (q (w 0x111417b45478076 0x153614d8d9685ef 0x1576165821b080d 0x3fc08183211261) (w 0x16b614d8a268afb 0x23320bdc77b02f5 0x1dfc46645b389da 0x17fe2b780408beb)))) (q (q (q (w 0xaea19dc33b06e1 0x30aa15dc9bf148e 0x16a412346038682 0x140c5cb42478896) (w 0x1d3440287488c23 0x187615888428c27 0x1d5a31dc01f119a 0xeac30946699b66)) (q (w 0xbba309c59b0a62 0x107466346758cd2 0x20cc62f87568d1f 0xc02f8dbc8d3f) (w 0x1ae65e686be8d47 0x1cd428085ff0b39 0x1aee39287590e86 0x1e3a03bc32d00ed))) (q (q (w 0x368c46646d58ace 0x30d42f586f08e0b 0x326434d470d9a16 0x21f4422842c8d37) (w 0x316c6828665079e 0xfa42ee442d8a06 0x17764458c9087d3 0x19962d385510c49)) (q (w 0x1c8669785e918c1 0x1cce31f85eb0c91 0x1fcc23b82690ffd 0x1ce66468735871a) (w 0x277a39fcca31199 0x235c3b6474182f2 0x17542e385f88efb 0x1e362828e188bf3)))))) (q (q (q (q (q (w 0xb1a3c7c3ff13f1 0x18023c8c1f304a6 0x1d0a3cbc1df0b42 0x16b43cb479f9522) (w 0x16b23d7c8690b32 0x190a3ddc8690b32 0x52c0a78661069e 0x1e7c38487bb0cfa)) (q (w 0xd3c31e47bb8f5e 0x19dc0a5814f0862 0x1eec2d085ad0e02 0x21a42cc87af0f3e) (w 0x2fdc56882cc8f5f 0x21a42cc87af0526 0x1eee1a889448f5f 0x24222bdc57b003d))) (q (q (w 0x154447947dd8b52 0x10e64c80428fc3 0x16b22a6c5a90a99 0x1a6c00f45ad8b52) (w 0x1f9616f89fe8d37 0x22423f3c5a71c19 0x16a467645f18be2 0x9b615b826c900b)) (q (w 0x1f0a0b0cbb102c1 0x141c6d047c389e2 0x1a8e0ba86a29013 0x233a405c5ef0695) (w 0x1eec5be480f89fe 0x20965d88966902f 0x57a2cec56f0b39 0x2ec422e415f8b52)))) (q (q (q (w 0x209e2b9898288bb 0xa521dbc179076d 0x7141af4295863a 0x20ce2f488ac86bf) (w 0x2762426c5051c29 0xac460148518b56 0xb6628382d88563 0x143242bc1dd059d)) (q (w 0x7c5d0450d8be6 0x1c62f6807090b7 0x2322f6c5ed1199 0x7c160408d9762) (w 0xac1f442c18572 0x1f0e2b387c287d3 0x203a36ac5e90da9 0x13d4419480f856e))) (q (q (w 0x216e421885a9067 0x1a038c57500e1 0x34fa42fc253049a 0x2d8c69f4873857e) (w 0x21f62d0862890f7 0x2fdc13d88631a7d 0xf7c1d3895690c7 0x2ffc6b184030492)) (q (w 0x166413a81b70386 0x35c2cd85d10b8e 0x218c08d84310d8a 0x17543d785c70b32) (w 0x21ea201c4310d8a 0x100c13e82830526 0x171c2cc84310d8a 0x2102201c7af0baa))))) (q (q (q (q (w 0x28fa431c11910fa 0x21ee3d785c70b42 0x2ad243ec4c1090d 0x10e213ac29904ea) (w 0x16b43d783ff10f6 0x30ec2ea80010d8a 0x166413e811b10c6 0x2a0a21ccd630806)) (q (w 0x91c2e183ad10ea 0xae444784390f3e 0x218c61d842102ea 0x100c2cc827d0236) (w 0x34fa21cc59b17fe 0x10840e18439059a 0x1d820e1c59904ea 0x9d421044398b42))) (q (q (w 0x108213ac599037e 0x21ee2cc8179052e 0x70e43d82750385 0x17542e38adb065d) (w 0x2fdc69f85ad0f5e 0x21ec00384030506 0x46c431827b0532 0x70e2cc81c30502)) (q (w 0x9d638d85a30dd1 0x31ba0e1c1c310d1 0x2ffa201c299052e 0x100c17085c10692) (w 0x168e2a884c1097e 0x2e42201c4030b81 0x1b1243dc5051196 0x17542af488b848a)))) (q (q (q (w 0x21a424389e912fe 0x223e44587af0b36 0x22462e885c71249 0x224e54f84e50841) (w 0x21ec04a88bf0b32 0x171c073889112fe 0x166c3f387af0baa 0x70c118888b0af2)) (q (w 0xa0243dcd6510d2 0x218e2cc816710c6 0x21ec431811b1209 0x1ebc2ea85c70b32) (w 0x25fa431c8691116 0xed443189e90abe 0x223c2a085490a96 0x1ebc2ea859910d2))) (q (q (w 0x222c2cd81c30462 0x19f42d086768abf 0x1f242ac840690c7 0x21a4149859b106a) (w 0x166413e8bf700aa 0x21a42af8d3f0526 0x157e131883680ab 0x171c141829310e5)) (q (w 0x1f2611d88690baa 0x1f24686845316d9 0x215464d8ae70826 0x212c2a884870b46) (w 0x1ebc02a88691ac6 0x16640e182310fce 0x36b435940558b36 0x24ec5c782fd0006))))))) (q (q (q (q (q (q (w 0x1cc0ed41c396ca 0x1ace1418d288b47 0x149a3d7c10b0cf1 0x17a432247c9898e) (w 0xa7c36048378c92 0x72c0e683228d83 0x21ce0ee88248647 0x189243dc0491b31)) (q (w 0xa8c22382cd0ac6 0x17a433f488b9002 0x17a437d488f8d06 0x1cc32248918dee) (w 0x227e35486f29133 0x21aa456c0730a65 0x1c8a298c5310c26 0x150a309c7491c76))) (q (q (w 0x37ec378486b966e 0x12b401483f2915f 0x33cc25243f38606 0x15ac46648bb897a) (w 0x23064e885bc917f 0x2722467ce610c81 0x212c68689f5039a 0x129e25386cc91af)) (q (w 0x1b8438582450ee1 0x1b342ba86f291b7 0x1016202867a91df 0x23ce68681cd13e9) (w 0x301a47bcd5f0b81 0x24ec6b248f98ab2 0x25247ec17d0306 0x2416225890183d6)))) (q (q (q (w 0xa0c14d862d131d 0xd1447285c31a7e 0x250c49b847715f6 0x92420585d50b32) (w 0x21a436284150862 0x166a484c4131ac6 0x24164848475120a 0x10e60c184391129)) (q (w 0xa6c69f87970bf1 0x21a436282830526 0x2f0c28985088bf3 0x8ec1228d3f106a) (w 0x358a44ac8690d8a 0x166c4fa85f98bf2 0x2484c9050f3e 0x175428488fd91fa))) (q (q (w 0x25ec2fc49218d8a 0xa644e489090b6e 0x21a42cd8055041e 0x10c22dbc9050f3e) (w 0x33c11a82491516 0x17046b1853907e2 0x17542cc85b71a1a 0x15436282030ba2)) (q (w 0x338c3cb42358b36 0x28322dbc8690b32 0x16da29ec4870a7a 0x16de43487970536) (w 0x9141a48caf1a7d 0x14e41798d6305c2 0x8ec1f883f51062 0x175411c8233019e))))) (q (q (q (q (w 0x21a436282030ba2 0x8d404a853d156e 0x14f447e859b00aa 0x1b142ea8235012a) (w 0x358a11ac59b00aa 0x8d229ec97f0f46 0x24143cf8ae504ce 0xb2c129872684cf)) (q (w 0x1f7414989c90aa2 0x83c2cc85b71002 0x17e6434859b00aa 0x25fa21cc4390d89) (w 0x17e421c8a2b04ce 0x17542cc80950002 0x99e482879f0b36 0x141c28284871241))) (q (q (w 0x2caa133cabf04ce 0x1b1410185d10baa 0x10c22fcc2cb00aa 0x9141218d630836) (w 0x1b1469f85b70d0a 0x1e5e11a89050f3e 0x17e643482930bf1 0x17e42ea87970001)) (q (w 0x8ca2fcc26712fe 0x32644728d63112a 0x1b1410185d10baa 0x141404a850304ce) (w 0x166c43480550bf2 0x358c20b87a08467 0x2541198d3f0916 0x17e45f48505156e)))) (q (q (q (w 0x166c02a86c50406 0x166c4ca8267046a 0x34642180d08467 0x1b8a133c1570695) (w 0x2bba245c6cd0b3e 0x1dec23245d58852 0x35c32f4465879a 0x17e662983df0dba)) (q (w 0x19e4381814f0c7d 0xde437e46e39a2e 0x2e43e647978e16 0x345445748958176) (w 0x23967038d7702b2 0x24d247ec69f0695 0x141417988cb1c4e 0x9e410f812e920b))) (q (q (w 0x17942d8851e843f 0x1f2c71387f484f3 0x141c17e8a0d078e 0x177c64980009213) (w 0xeb42a387fe9243 0x111c227817704a6 0x4342e245478896 0xc6c28e84cc821b)) (q (w 0x24964f584ea899b 0x16a410082bb0555 0x17142de82c50446 0x25d2100c19b0b12) (w 0x12e43ff82010d1e 0x13bc37a4201897e 0x1df436f42ab8dee 0x12fc17042bb8e12)))))) (q (q (q (q (q (w 0x11d4162c44b088e 0x162426684788b13 0x247436944cd82ea 0x1daa2c4c7230dd6) (w 0x1cba2dec43b065a 0x7140e48bff096e 0x166c21f810b0b7a 0x11d422786810e9a)) (q (w 0x16f60e281c917fe 0x6fc2de87410df1 0x16f60e281c917fe 0x7245ff81bf0e81) (w 0x238c32d468f838a 0x1df62878bb10dae 0x1df433b891d0cd9 0x8ec12b858f0a96))) (q (q (w 0x133423a844f087e 0x7140e48bff0bfe 0x1df62de84cd0b2a 0x16bc2cd85b30bcd) (w 0x2ffc2ff84750b1e 0x7c5d881c50392 0x1bd22d7c77d099a 0x152c25b858901e6)) (q (w 0x1a3c2c7843f0756 0x1bba079c475099a 0x16f42d780f30e82 0x7140e48bff037e) (w 0x2a1c3ff40f38462 0x7245ff80f31532 0x3ce23a8447038a 0x98c3f887fb0129)))) (q (q (q (w 0x71416580f308ea 0x2a6c4908704837f 0x6fc00f87ff0b36 0x112c480847501e6) (w 0x34fc46641bf88ea 0x4141128100899b 0x41619687a88203 0xa8c16680f30e4d)) (q (w 0x139447a458982f2 0x16be2a8897a8b1f 0x22d9c8d10861 0x7d409145bd99a6) (w 0x1a3e15287268247 0x1c1632d82430e01 0x11aa3bec0af0261 0x7c26647a98b5e))) (q (q (w 0x1fc60c982c8899b 0x11e2468c32d0a65 0x38ba471cc091822 0x1e543fa836f00a6) (w 0x24061138bc480a7 0x199c324834f0eb5 0x24c60a5814f02a6 0x24d63ad815b0c91)) (q (w 0x101a49cc00517b9 0x16ac13e827f041e 0xca6127832884ff 0x20c42d7822308d5) (w 0x103c1f8493f9a1a 0x11442fe49418762 0x34ec2c945fd8b4e 0x252e50d8c56928b))))) (q (q (q (q (w 0x192c32e81530ca9 0x252c0ac8d4692af 0x25760a586789297 0x252e4ab894b0e06) (w 0x96a13bc2770dbd 0x7240ba8179059a 0x6bc13641cd839a 0x259e4df847692bf)) (q (w 0xd6440784d30d2d 0x1c1a269c2e909f6 0x1bfc421801f03ee 0x1bfe479893e83ef) (w 0x7de27e8d3f03ed 0x18445e781911961 0x203e592865089fb 0x24fe4d98d2d1921))) (q (q (w 0x17406582290269 0xdec13349698012 0x25ae1ff85e284cf 0x132c267831f0fa5) (w 0x14c62cd85308997 0x274a04bc097025d 0x388a4bac343067a 0x17ac6ab49779196)) (q (w 0xe5423c497b803e 0x1f0e17487c2872b 0x19ba018c0310319 0x11d2008cbb10022) (w 0x257a0c6c4771a02 0x394311498183ba 0x16e42a1498381ce 0x25423a498b968e)))) (q (q (q (w 0x1bec082876c931f 0x26660738b64820b 0x25bc5b885e50031 0x5340f0401987ce) (w 0x6423a8cfd1092 0x15dc11880950f72 0x15ac39885710082 0x249c21b88488033)) (q (w 0x33f470886fb0032 0x25419687c50286 0x260c33389990e62 0x51407380e101ca) (w 0x15c402085770462 0x15ac3b68d5d0f72 0x15ac4628c4c8033 0x384402b89230e62))) (q (q (w 0x50c0a280e71306 0x15dc118801908fa 0x15ac3b68d5d0f72 0x19241be8bd68033) (w 0x28cc398809500b2 0x15dc11885d70fca 0x15ac3b68d5d0f72 0x1042d3801900de)) (q (w 0x188a0f0c50b0ae2 0x20c040898314ee 0x7843178848918b 0x2314398832d00de) (w 0x15dc11887b90032 0x1046ae856b0eda 0x29b46bc41e18ae2 0x1ee42b8804103c2))))))))) (q (q (q (q (q (q (q (q (w 0xed411f83f683c3 0x1f403c89830c46 0x1cc4196806f0bae 0x1043dc8019118a) (w 0x1db42bb82310ae2 0x1a7a11fc56b1aba 0x3a311c37313ca 0x394073890702ae)) (q (w 0x142c3118354918b 0xd4404a81e10bae 0x15c402085770462 0x140c23287a08c47) (w 0x8c425c840d082e 0x7842b880410aee 0x25bc25c885492df 0x25be2b8804103c2))) (q (q (w 0x18466388c6f0c21 0x2d9458e80291205 0x28bc04a40299276 0x232c3bd8e329207) (w 0x164a481c0951206 0x121c3f0486b90d6 0x25bc3dc85710082 0x25d457387949333)) (q (w 0x24144ea8b308f2b 0xec446587950c16 0x2542828999076a 0x15c402085770462) (w 0x1e564b787b90aea 0xec42a9886b07e1 0x15c437f80408aa7 0x21ae4b787b90f2a)))) (q (q (q (w 0x15c4020840d0f41 0x15dc118886b082e 0x1e564b787b90f2a 0xc3e2a885a7061d) (w 0x15c40208265090e 0x1e863dc85770462 0x1e846868a8d16d9 0x15dc1188417081a)) (q (w 0x15c402085510b4e 0x25123d0c4630f72 0x9943d0886b890e 0x15c402085510b4e) (w 0x104c43547a18f72 0x169c2a887a10ea6 0x15c402085770462 0x1e862ba87b904ca))) (q (q (w 0x5ac482c0e51349 0x20c04081c30a76 0xbf428387990bce 0x9bc10987cc92df) (w 0xf9c2f38b71093a 0x9940f087a101ca 0x15dc11885710082 0x26662e488fc92eb)) (q (w 0x15c402085a712e9 0x12b45c7816492eb 0x15142a083e50bca 0x514088810f0426) (w 0x2e42a243e58282 0x514027811d076a 0x9941f280b98282 0x15c402087a112ea))))) (q (q (q (q (w 0x7842a885770462 0x2e21f2c5710082 0x9941f2855519fe 0x15c4020897503c2) (w 0x179a05cc5770462 0x127c24e83f70a76 0x15c42d3804087cb 0x1a603488aa895b)) (q (w 0xfdc29a88f317f9 0xf9425685e70942 0x25bc4ba80b9012a 0x10343d085710082) (w 0x2e62bb823103c2 0x1e946a3896313e1 0xfe43ca85c91c6e 0xed448240b98172))) (q (q (w 0x36b4041808102d6 0x5ac67588fc87cb 0x172407380e50943 0x2e420983f90f2a) (w 0x1e840f0840d07ca 0x15c402085770462 0xfdc18184a0895b 0xfe43ca85c90a76)) (q (w 0x10341f280b90826 0x15dc11887a103c2 0x128625685710082 0xfe44d787951331) (w 0x10341f280b90826 0x15dc11887a103c2 0x14ee25685710082 0x674017807d11f9)))) (q (q (q (w 0x31bc26081870b22 0x1e542e488f311f2 0x25405c841307f2 0x12840f0840d07ca) (w 0x5ac18183f70a6a 0x8c425687a10a76 0xbe2b880410aee 0x27d43e6834d0ef9)) (q (w 0x2e408780950b4e 0x78420683e515ce 0x15dc118802f076a 0xbe3d085710082) (w 0x2e604a830f1a19 0x2e40c3c5070385 0xbc187c7a1081a 0x15c4020826503c2))) (q (q (w 0xc3a017c5770462 0x7842b8804104ca 0x2187c5770462 0x11f41f28c9f16c2) (w 0x175c2ed8755061e 0x1e842b880410ba2 0x8c4209802f081a 0x188a017c1e10aee)) (q (w 0x16a441c430f865a 0x85c05a8dfc8943 0x12b41468e66895b 0x1042cd89ca851b) (w 0x12b6364876f14a6 0xa4c29acd13080d 0x17a43b9853b97ee 0x12b63b7828d095a)))))) (q (q (q (q (q (w 0x1d622a2c225025d 0x17a42bd8773096e 0xa4c60b84208ba3 0xa3614684ad0b52) (w 0x12b62bd87350eb1 0xacc26e843f1525 0x1e140cf8c9d1c5a 0x34422ebc95b059e)) (q (w 0x2a5c432844f0a7e 0x32b4412453f854a 0x175c39781dd03f2 0x24bc19681fb10ce) (w 0x14fc34084ad0e5e 0x1d3437c857b0eb2 0x12b614686c90ed6 0x25c229fc42718f5))) (q (q (w 0x6bc2cd8283054a 0x1b2437c874d0ed6 0x32b4439457b851a 0x17441668d890e5e) (w 0xb2c12a824f0f0a 0x17a43b9876b0af6 0x1be436484ad0ede 0x294c1d7428d851a)) (q (w 0x8da020c0410b36 0xb3c141823b127e 0x1043b544ad859a 0x295a020c6c9051a) (w 0x173423b428d803e 0x13ec2cd828c8af7 0x10602086c90ed6 0x38ba146c36d08f1)))) (q (q (q (w 0x11d41d18909139e 0x13422e6c9371862 0x6fc54d89250402 0x80420986aa8403) (w 0x13462098c088403 0x19c22e8c87b0285 0x1ddc64a45d78216 0x198427b873e8bb7)) (q (w 0x38ac33185e90ace 0x197c20986670cae 0x249c3c946238466 0xcf420985290912) (w 0x102c3e586230fea 0x2652340c9370cae 0x249c33146ab8a0e 0x1aae35580408d93))) (q (q (w 0x188e32b86230d02 0x18aa340c37d1159 0x196c196868100b2 0x193c330840b0ffe) (w 0x188c2f385030cc6 0x28d2340c5a90822 0x19442b586c909f2 0x188c33084130cce)) (q (w 0x1ffc3408d7718fe 0x8cc46646818822 0x159c311866109f2 0x104c33386630bd2) (w 0x159e63f86810cbe 0x37da0b0c18302c1 0x159e2b386238822 0x11d2340cc7f1199))))) (q (q (q (q (w 0x121c06046c98ace 0x1be62b384788183 0x195a397c56703f5 0x19540f282ff1cca) (w 0x1cbc331865107ea 0x193c2b38adf0cbe 0xbfe48381190c9a 0x2145aa88d50cbd)) (q (w 0x195432781e5000a 0x1944037872f0cc6 0x241c04382ff028e 0x9c32640878ace) (w 0x159c17f8147010e 0x23ec3264087920e 0x21e043862b14de 0x15c417fc98f0081))) (q (q (w 0x1cfc11989ca8e7f 0x159c0a180810ca2 0x198c327801f18fe 0x21e043811b0e5e) (w 0xb1637f82c510a9 0x1952277c4ef0cc1 0x248c4c7445d88ba 0x2234020845d1af6)) (q (w 0x4446bb864b0512 0x19440a1810900ae 0x13bc04386530caa 0x11762b3872f0cc6) (w 0x193c48588250cc1 0x1bc03c80810cae 0x194c32a872f08ba 0x241c0a04087810e)))) (q (q (q (w 0x306c326445d810e 0x21c48381448e7f 0x1d34013873e8e9b 0x159c043890708ba) (w 0xf8600f83e0810f 0x1cbc14986bd0e4d 0x57c6c1445d810e 0xa4c29a892d0b12)) (q (w 0x1174043856702bf 0x14d62b3898e88bb 0x1af61a18ad30745 0x1b2435e839b0ffd) (w 0x11e439785670a6a 0x154443545358ace 0x1be2364c5a7058a 0x1cbc2b3853504be))) (q (q (w 0xe041c785cc84bf 0x1b0a29ac72f070e 0x2ddc0d345cd8ace 0x1b0e188831b0f82) (w 0x2bec36188890745 0x159c020820b0b9a 0x15ac22e865318fe 0x14d4328825f0cce)) (q (w 0x159c29a898f0e5e 0x11d43f980948a6b 0x60402045cd8ace 0x14d432f84f10b9a) (w 0x198c2f4845d0ca6 0x11e412f86670e5e 0x1cd448941818ace 0x193c27d866084bf))))))) (q (q (q (q (q (q (w 0x14d62f9846c88bb 0x110622084431051 0x33ac5378bb90c99 0x17364b48b108887) (w 0x255c2cc8dff11c9 0x16a401245f38572 0x1962012c1130536 0x31fc32884430a6a)) (q (w 0xae44ab85f308ba 0x198a22ece1d0cba 0x17ac2f786671932 0x17ce59986608a6b) (w 0x193a32ccd7b0d01 0x196632f865909fe 0x196449185f30cad 0x197432d84450a6a))) (q (q (w 0x46c6bb81091b6e 0x29bc32680790286 0x10ec19686608be7 0x514085807f0cae) (w 0x23ec07286531aee 0x195432584450be6 0x17ce32d865d08ba 0x196637085ef0db1)) (q (w 0x1d0229ac5350cb9 0x197e0bc8293080e 0xb2c166835f0e4d 0xa52340c1790526) (w 0x1efc3ff86c381be 0x1a0413d8ddb0232 0x20045f5827f080e 0xa4c2d48247100a)))) (q (q (q (w 0x1efa123c65f02f2 0x4ac2ab842b13b6 0x72443a827b18ea 0x2fac13f840704ae) (w 0x201440082cb059a 0x197c0bc82930b52 0xcda0e4c681048e 0x91e64c81c90526)) (q (w 0x16a4149840715e9 0x91c149853b1cce 0xb2c1db8726848f 0x198a123c2470526) (w 0x35c631427f892a 0x298c12343378cba 0x226a0e4c2930392 0x1c3464c8d6d0bde))) (q (q (w 0x17bc4bd43b78f12 0x1da464c801e8857 0x14ee31181fa892b 0xfe429d89150461) (w 0x1b7c215875503f6 0x231c3b046238e92 0x14ec11880d71456 0x92431180410b4e)) (q (w 0x1d5436f85cf0b92 0x1ffc6ee46238856 0x198432fcc2103f6 0x1d5424a8d0b0c46) (w 0x72224ac7690856 0x1da421587550a76 0x57a24ac495003e 0x724592815f8826))))) (q (q (q (q (w 0x28e237cc2930c47 0x24342bf81a70826 0x66c3218c9b00e6 0xa7c64481f30322) (w 0x215c16784a30596 0x142c4de84b70e56 0x64600f842b0eaa 0xb346d784710219)) (q (w 0x308c1518d890b12 0x1be437a819104aa 0x142c4de8621003e 0x6462158755092a) (w 0xd3c23a854705d5 0x26f40c88257084e 0x10ac3aa84950a16 0xedc00f4191803e))) (q (q (w 0xe7c1258634876f 0x1bac2e5847706e6 0x212125c6ef0e6a 0x50c5c984958046) (w 0x2cc07444a38282 0x3a625188791bb2 0x3a455381f914cd 0x1ffc23883ad063e)) (q (w 0x7ec125844b089e 0x7c44887350a76 0x8c2125c191035e 0x215454c80410432) (w 0x11c4377831b0622 0x86621f84470ffe 0x18d40398bd70ddd 0x1bac1b982190902)))) (q (q (q (w 0x172c12584b70c42 0x6fa0c8c191035e 0x360c34081bf882a 0xb3465d820f032e) (w 0xa4c0e48bf70596 0x7c2e781910b52 0x11843b34191834a 0x360a107c7311b82)) (q (w 0xb2c1668bbd032e 0x7c17385a90526 0xb343328af48433 0x21742d48293060e) (w 0x7c0c883b70432 0x16ac0204191834a 0x1b842f486e48433 0xede46c88768497))) (q (q (w 0x2462230c535003d 0x10ac3aa4481895e 0x173c2e581d48857 0x7744c844a383ba) (w 0xb2c10d89c88a6b 0x16ae00f81f503de 0x17a659b891b0f8d 0x1f3a247c7cb091d)) (q (w 0x173c1658727037e 0x17a4311801f0392 0x6fe00f82cb0436 0x2bd45ad800917c5) (w 0x19942d48625060e 0x86c68982148437 0x7c0df885d0cca 0x120443b41bf8b56)))))) (q (q (q (q (q (w 0x172428183b6842b 0x7a10dc8610b9e 0x6fe0df83b7859a 0x860d180210609) (w 0x6fc00f82931a05 0x1bc42f586fa8347 0xc166958040837f 0x102240c5c71a55)) (q (w 0x16c42f345498a92 0x1ffc2828a311562 0x16d42a045ab8896 0x16c60bd852717d2) (w 0x1042d881f901d1 0x72415980d705de 0xfe44a1831f0462 0x1b4c391865703f6))) (q (q (w 0x7c3ff8ddb0b56 0x214c227844b0346 0x7241d680e88b57 0xe7c6fa853b03f6) (w 0xacc39a84770726 0x17121c9c5ab003e 0xf3c28b80e9054a 0x11dc56781c9083e)) (q (w 0x7c023853b03f6 0xe4e39a83930b56 0xb8414f85610b81 0x326427284e31712) (w 0x7145c443cf803e 0x32642e1852311d6 0x122416c4517803e 0x12ec17a86c11816)))) (q (q (q (w 0x145c27283cf1712 0x141400f8c990246 0xb6615986ae8247 0xb6228bc6b30591) (w 0x145a16cc01f097a 0x7d42e3820b011a 0x2654020408d803e 0x3264430808d0a2f)) (q (w 0xa4c210408d803e 0x2340df85618b52 0x6440ba82d910ee 0xe4c34d85050346) (w 0x224a046c01f1932 0x156402042d98b52 0x139464b8b890b57 0x357c47b85c309ba))) (q (q (w 0x388a2d8c01f1932 0xc5626783150712 0x10ac43b85b10566 0x357c16c81bf0d36) (w 0x32641c981a3011a 0x81c43044cf803e 0x93460a87d8840f 0x81c2e285190592)) (q (w 0x7c1188c990e9e 0x2e240f78dca840f 0x265c5c082e3040e 0x26540208c991abe) (w 0x7c28280290566 0x147628e82cc840f 0x32646af82b3040e 0xe241e74207803e))))) (q (q (q (q (w 0x122410381230b86 0xb640df84cf132a 0x326428281a31abe 0x2341c9869b003e) (w 0xe4c357869a8247 0x219c1268b88840f 0xb6600f8c990596 0x21842308c151229)) (q (w 0xa7c5c443898462 0x326416c8867079f 0xa8c1e742d9803e 0xa41c443cf803e) (w 0x1d0c0208489062a 0xb6410385a70566 0x141404681230bd6 0x7c64c83930d36))) (q (q (w 0x8ec25182c8811b 0x2d9443b81831956 0xf3c34d81910bc2 0x7c64c839310c2) (w 0x3102091c5290912 0x7c64c81230712 0x1a6a091c39305b2 0x1082103c3931676)) (q (w 0x48c0df85a90abe 0x68c16c82070082 0x7c64c8393079e 0x264c5a582148247) (w 0x81e00f8c9910c2 0x141425e87f10949 0x21da10ac01f03ea 0x13742dd8215116e)))) (q (q (q (w 0x326421585cb0b8e 0x2cec2448041003e 0xe4c34d808d0246 0x2cec02082070322) (w 0x10ac34d85050246 0x86c4c9408d8726 0x7d4164823b033e 0x23fc0df820b003e)) (q (w 0x7c64c88610a52 0x2acc5ae412382ee 0x168c39942078a46 0x67c293821582da) (w 0x170c2df83d30592 0x172c09180410b4e 0x21dc0c181f50b9e 0x7c64c88611696))) (q (q (w 0x173c2e582148247 0x25820cfc8610306 0x288c0cf8527098e 0x21dc24381f50346) (w 0x32640c8808d1696 0x21820cfc5e5003e 0x67c72342158902 0xa0c0fa82150082)) (q (w 0x2340918293037e 0x48e00f8c990322 0x67e2e585c709b1 0x6440cf832d1881) (w 0x13740cfc42b011a 0x48e00f8c990246 0x67e00f8c99033d 0x1cc1db81f90e65)))))))) (q (q (q (q (q (q (w 0x169c3ce41bf803e 0x86e0c88534842b 0x23409183cf037e 0x2e22164c01f1932) (w 0xf3c60b85bf162e 0x310218ac01f1932 0xc542f2852300ee 0xf3c0df85cb0a52)) (q (w 0x98a03bc01f1932 0x8545c48d7305b2 0x137416480770082 0x10ac09183cf033e) (w 0x1de046801f1932 0x1c00580851bad 0xedc0fc81ef001a 0x85422780950392))) (q (q (w 0x2e2d3801f0b86 0x32244dd8df3175d 0x2c28989948247 0xedc046835100ee) (w 0x2ba429d80e88017 0x48c24183511486 0x146415981a30842 0xedc0fc84e503ba)) (q (w 0x48e00f808d00ee 0x297c2df86870ac5 0xaca0dfc01f033f 0x7c64c81bf0a3a) (w 0x6fe03b81230016 0x7c03b8c99033d 0x11e418f87fe833f 0x1dc00f819f0566)))) (q (q (q (w 0x11dc09181bf0016 0x3a2005c077037e 0x11d45678927083e 0x2e9a091c351008e) (w 0x3494091843f1be2 0xa8c14f8c89175e 0x7c0058293054a 0x1f22005c077011a)) (q (w 0x111c2dd87ff108a 0x7c00581f500ee 0x2b2c49380e88247 0xd4400f81f5008e) (w 0xa4c0058077011a 0xedc091801f054a 0x2e00f800b03ea 0x2fda03bc1911321))) (q (q (w 0x48e2f2808d95a2 0x67e37b85ef0de1 0x1020dfc21b076d 0x14ac2a442158cca) (w 0x326a10dc3a708fa 0x10408bc84b022e 0x3312131cd290416 0x98a159cd2f0bde)) (q (w 0x19640cf82b304aa 0x2c0d181910b8e 0xa7c15182930506 0x69a131c01f037e) (w 0x75c0be81dd0042 0x108c2e785cb03b6 0x9542bf81170826 0x28cc00f81a30322))))) (q (q (q (q (w 0xc12010c5e504c6 0x2ebc6ad8a291096 0x68c0c885c70042 0xa7c15182930506) (w 0x333a010c01f037e 0x2ebc5148c8902c2 0x275c0f38ca0822f 0x173c2e581db03ae)) (q (w 0x16e455d800b0322 0x142408b82550b22 0xa8c149800b0042 0x98c00f81bf053e) (w 0x45c12a86a48043 0x6fc14f82a30526 0xbaa08bc021003e 0x225c44489850b1a))) (q (q (w 0x45c26084bf0ffe 0x179400582630042 0x42c4fd4021803e 0x223c0becc91022f) (w 0xa4c15280211122 0x7c2e381bf0506 0x2242010c00b0322 0x223c0c885c702fa)) (q (w 0x7c2f2885d1bea 0x48c1db417d8016 0x1d12091c01f0526 0x20dc52f8073091e) (w 0x5d41db81ed1b5e 0xa0c010806f003e 0x68c42e812302fa 0x1c820d3c00b0bca)))) (q (q (q (w 0x7a0dfc01f0c3e 0xea40df83b7114e 0x48c0be8283034e 0x48e2f2800b0346) (w 0x48c00f82550595 0x7c6fa88e882fb 0x50c0a28b930bca 0x24b421384130d32)) (q (w 0x48c00f802100de 0xa7c183417d82fa 0x212c0d88040834f 0x360c5d78a2918de) (w 0x5f40a18109034e 0x68c0c8801f0b8e 0x8403785e50016 0x162c312417d8246))) (q (q (w 0x95c1518589059a 0x2c00f88a5003e 0x5f60be81230bca 0x7c0f681f30565) (w 0x6c452a82b28363 0xaca0d8c01f1b12 0x7c52a82cd0546 0x141c136875283b7)) (q (w 0x1dd431f80730e4a 0x196401081910bde 0x7c2f281a70362 0x98e005812302fa) (w 0x7c2f281a703b5 0x76e005812302fa 0x76a159cd2b033d 0x1cb42838ca1170a)))))) (q (q (q (q (q (w 0x6c4131864500e6 0x84091817d034e 0x7c2e785cb0bca 0x232010c00b0322) (w 0x28dc252408d8b52 0x171c21a82708247 0x1da0bec5cb0b92 0x774084814300de)) (q (w 0x171c0cf820b04e2 0x2c33280410322 0x1de00f81a3011a 0x11c4209828d01d1) (w 0x7fc2e280f3089e 0x1bc010800b1b5e 0x69c12a881a834f 0x3cc0ff41a7803e))) (q (q (w 0x69c16581970b16 0x7c59281a3011a 0x3ca0d3c00b00ee 0x36bc0ff810d0a36) (w 0x69c0eb40f3832e 0x7740c885cf0b96 0x12dc1008bb6821b 0x333c0918bdf18e2)) (q (w 0x7cc165824f04da 0x122403b810d03da 0x7c2e781dd0cca 0xb34010800b0322) (w 0x3cc1654077803e 0x1dc32c84d7076e 0x1b4a03bc00b003e 0x18cc0f384b71be6)))) (q (q (q (w 0x1b7c37086cd09ae 0x1dc149800b0cb2 0x104c07440f3803e 0x165a086c475084e) (w 0x11c418d80e904ae 0x4342dc87ff0d7a 0x7c1528293132a 0x8400584b70c42)) (q (w 0x123423540e980ee 0xaca086c84b0aa2 0x171c086804101d2 0xa0c00581a30322) (w 0x1dc149829f0546 0xc12074c0f3003e 0x6442e3819f021a 0xa8c141800b0346))) (q (q (w 0x7c03b8293053e 0x135c074407781e6 0x8428b407780ee 0x169c2ac8d6081d3) (w 0x223c08b827081e7 0x224410581910b8e 0x7c0d181750ac2 0x2c03b824b01d2)) (q (w 0x217400f81771bc2 0x3a4294800b00ee 0x82c23f817c821b 0xb444889fb062e) (w 0x92c01081910b52 0x3a42948489137a 0x2c03b885d11c6 0x89c4454021821a))))) (q (q (w 0x217400f82cb037e 0xb600f82cd0c4a 0x7c151829f0e41 0x14a4010802c803f) (w 0x1dc086801f01d2 0x1a646eb400b8016 0x860fa8aca803f 0x8c2016c7cd0081)) (q (w 0x93c258407785de 0x43648e823081d3 0x2e2e7800b0001 0x2eac21d411785ca) (w 0x1b4c61680d482fb 0x1ab 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,507950),(3,98967590600839),(5,129),(6,98967590600851),(7,657604719695413264),(8,10469498908),(9,14362820694),(10,12416393279),(12,136348972277815),(15,102265051529354),(16,132504104542361),(18,1532061),(19,118761685377159),(20,8781690634858913194152),(22,1126036810134601842),(23,977346544041123872),(24,21270122686145945190439363693699784736),(25,106115355795602),(30,1121528813870317737),(32,1982578),(33,136905372663886),(34,1035930172098207758),(35,132506252443793),(38,4827800332119499195876286886166664),(41,71939609635728220680216774),(42,1458299),(44,123709823811729),(45,75264524592556074924744849),(52,8117490736470296862868),(54,62871669594184056575180936),(56,5071204076346075096270152889983014),(58,4888650045273050160951217225130016),(59,963833548283510806),(67,1013428126544494616),(70,869298094726332593),(72,9187559530828378996889),(73,114910240563337),(74,133605495595214),(75,63173310847859545213141137),(78,1035898291227639870),(80,534852967607865303783185719431),(83,8265069192108703334433),(84,15101264029),(85,14362001441),(92,9187573047676051767482),(95,4722659249284775673885),(96,1094501168121028786),(98,1103501218603802792),(104,864758206584176704),(106,62266800964111097714302991),(108,554655172902083275097735888928),(116,136903694753973),(119,9150666030585996312720),(120,15101239507),(121,133606770483381),(123,65591900248762061748813964),(128,972877035583225992),(130,74960263545384967711875098),(134,7895728944332489056311),(138,132506251927705),(139,1117010363520237630),(144,8855446047466539458593),(145,1071984270166999217),(148,66800826086393288456257672),(149,123160135016604),(150,8154433764214355206280),(158,84672664182919),(174,1572910),(175,9187491976833968595096),(176,3948067134974747598862),(177,118211191816345),(178,91819019944070),(179,94018043199622),(180,98416089710726),(181,124804368777350),(182,132505379938449),(183,92918531571846),(184,95117554827398),(185,99515601338502),(189,1085498366912831664),(190,4501419935183929786394),(191,851243555451494426),(192,123709487775768),(194,576525631207882811),(195,1040455773166665935),(196,11275657350),(197,134706416476306),(198,123709823770777),(199,1121528813870317683),(208,16644980855),(212,15101264017),(213,36876480659243698424832029),(214,619043773083218630849585438749),(217,864774697177841687),(219,11544125578),(220,12483649674),(222,1121523315305160857),(224,1126002723126460554),(225,8781690634858913235151),(228,14362878139),(230,130304544448664),(231,136353267253359),(233,576523981403512891),(236,136355683942519),(239,864776896872398881),(240,16643973175),(244,4722659247084745785361),(245,123709488226508),(251,1035945575865385024),(253,16175079640),(254,4722659247634904195089),(258,576525630872313915),(259,9224457535222695035056),(260,531473140380483654),(262,1117005970171084857),(263,614087780320883600218724630575),(265,102266662445202),(266,1121528261228503154),(267,133052988022930),(268,16845856882),(269,1125997770021953587),(271,56826413419416140163268748),(279,136352327991353),(280,1753174),(281,1761403),(282,14497276027),(287,136349173604407),(288,9187577554574280925337),(291,117660697714840),(296,1090001967278514344),(303,1085491215455871000),(304,8117274542246364078220),(307,4722803380417313579025),(308,132505715466441),(309,995357646566055968),(311,1121529913448865973),(314,12483256387),(315,126451555524662),(316,1130536013192208592),(319,1080947480969535511),(322,1085497266461343889),(323,136904298438801),(325,247606446115881701997610811420),(326,8781663610511900139662),(327,1094507216642728117),(330,63173790476715710720688274),(341,131953878491194),(342,4722659249834732945440),(344,74958714054896727640891424),(346,1523775),(349,74960484942350343880441888),(352,292768064666468384),(354,1121529913382019288),(362,73148498561853053369696456),(371,132504104689837),(374,14362271850),(375,517963990832963606),(376,807172572689278726433099333704),(379,4722803382066648457245),(381,136904768463029),(383,1013428677844254834),(387,1126036812147949749),(390,74962330121205961467527345),(391,356562701026769150240463708174),(401,72845455328593169156866193),(402,58337570689430827004280978),(404,136902151200949),(405,1117019159478525991),(407,828755250638954631),(408,12550643847),(409,4868323061667661309640852731199628),(411,599230686755913535758472503351),(412,4464404833902378016800),(413,1071970524056371338),(421,576514084523606048),(423,15100747921),(425,495439944778072134),(426,495439944778072078),(427,495439944778039310),(428,495439394686681102),(431,1121499123969040557),(438,8781645593914367402126),(442,1008911879848984609),(443,1099010263091732652),(458,1013428677843796113),(460,4464630027627574779929),(461,123709555286161),(464,1008923428546789520),(466,516150),(468,1126034063368880300),(470,123709622419609),(471,4722915986902551609391),(481,1085497268072161446),(492,8781645588966497951942),(494,508960090112598033),(495,531473140380483606),(496,74960485050414194949062688),(497,531472590289027094),(498,73450766959787203031105743),(500,126458401448087),(505,71939609680764767179522183),(510,71333560143779537324466315),(513,9224471039973189443752),(514,126454307151900),(515,106115490021547),(528,1126003273486450860),(532,136903761952921),(534,75264524642103368145567896),(535,4169428079254035619857),(536,10201554968),(539,436899196600541213),(540,126452091969575),(542,549489187821797402),(544,117269494288334069109948482),(545,968360241749172248),(555,436899197137412125),(556,510089329938044392780948045871),(557,4501537040870077489214),(558,1008889883777048600),(559,86321730207798),(562,8892402627797499715784),(563,576514084792107088),(564,62266542601589535667847226),(565,1121529909959033000),(566,4722915982503162921015),(567,84672664125494),(569,995409880751325326),(578,923333041904107668),(579,1884387),(580,1982691),(581,133053390217270),(584,1121529914053107933),(586,927824546031067274),(587,7932942210597533524001),(588,414381199000559645),(589,8375353294700218466342),(592,106115422896282),(595,1116998273186873401),(596,576523981403512894),(597,644071375254192175),(598,2152261490717637981497630408688986414005829654),(601,481935193277063182),(602,12952510513),(603,16711950543),(610,9150670558927454077101),(612,616567590146598210915469172888),(613,9150634525732053311656),(614,864756007023673406),(616,8855486617803384610984),(617,32342566095827116572925966),(619,16711950481),(621,4722915985253485469751),(623,116010960453811),(624,4464643538427195088921),(627,4058639516323945988113),(631,83570467921944),(638,1121528814205984994),(646,2474746159650508610282520186388512),(647,4243165518152532975645),(648,118211392774289),(650,4722911471757045719072),(651,1949810),(663,4722915986902551584815),(664,73148498120447506885828658),(665,508950743660183566),(669,16175079639),(670,74962255807240881402404896),(671,1121520015226773657),(674,6936809037162194616460),(675,1013431425146626201),(676,1126024165750882418),(678,12550750365),(679,544999333096251417),(681,75567051298956501912821946),(686,106115490013355),(688,106115422896300),(691,1013429227599626264),(701,1085498367181193392),(702,8154379716068944035988),(703,1121523315305357481),(708,1013428676367589528),(711,1085494517749588141),(717,1982587),(718,4722884457306039967806),(725,16443154546),(726,12550815901),(727,136905506881705),(729,5608364176900025147424),(731,105561371451425),(734,13825335358),(742,66498742205441671552966795),(744,56826155056903920744022155),(745,113809789468807),(746,1121523864255864985),(747,7084252335878412132379),(748,118211392782471),(749,72542633375179229123436558),(750,67704347336351772450349082),(752,14430101639),(753,544988887132012576),(758,4501550554418610970686),(760,508942496047685664),(761,67707778701016043375304728),(762,8855473053671812415550),(763,71939572733228475556675718),(764,69518842969512725629780047),(765,995412625906122888),(766,133604958503069),(767,16241320023),(768,864776897476436001),(769,111611974221965),(770,3187015),(771,10336018579),(772,4243161012903638130713),(773,1035908187906162790),(774,136904298930380),(775,126458870554720),(776,9187564043223227007144),(777,7600923328667667882031),(778,1080944184179867760),(779,702641815480746012),(780,4722884455656503885871),(781,75264672261105151725215952),(782,12885418031),(784,16711950544),(786,1126034063368880305),(787,4722884457307113709630),(788,80273610948714),(790,702640711069343769),(791,508960089509019662),(792,133055739748507),(797,864758206584176687),(803,8855486620552029077654),(806,684627416971264024),(815,16175079577),(820,8855446079355061403737),(826,4868332966697140429667099573149718),(834,508942495779250208),(837,842253403660337206),(838,837749804301860922),(839,1116998822540845208),(840,436899747295928349),(841,7600554004360494235662),(842,927821796849270862),(843,3800470679781707800623),(846,80273610948698),(847,1080987069696835665),(848,1008886590141939808),(849,6494033120253912924299),(852,3948067152569081397327),(853,15503843442),(855,16779190479),(860,1008892088638881825),(861,599230686756156747731073220655),(862,73148867519254174830805136),(864,1126033512270930101),(865,63173790476715710720655495),(866,1007670),(867,6789199049178161004692),(868,1121529912979292346),(869,13825335350),(874,549505682576826430),(881,1008911880117420065),(886,8265105217604838694970),(895,136905506914520),(898,864774697379110967),(905,1121528813870096557),(915,1116998823077904536),(922,16175079631),(923,131948845293658),(924,8892344052411752841294),(928,133053457735850),(946,4058765631409311236110),(955,1080969473349263407),(956,508960089509019718),(957,14832836817),(959,16108011631),(960,4722659247634904252433),(961,35667370426252419142180911),(963,9150666047626010296409),(964,1523758),(965,119311441690777),(966,1085484072322023622),(967,4464643554371925893176),(968,869298093518168209),(969,74962330121229603585056975),(970,16174211127),(971,8855365002463449587776),(972,8781627576767011668110),(973,116562259992721),(975,15033393248),(976,126451823632439),(977,4464621008333423632416),(978,1080949679992873053),(979,10268819591),(980,1121529912375017644),(981,4722803382066648186909),(982,12483256427),(983,8264843959346414444571),(984,968391031765778567),(985,136353335009399),(986,16643973207),(987,16644751479),(988,16644882551),(989,16107036751),(990,7637848342013284106256),(991,1094477525801844870),(992,118211527385238),(993,4464621029226292305958),(994,10537255051),(995,102266997989522),(997,123709286916303),(999,869297544836251801),(1000,123709018415257),(1001,132506252411087),(1002,14429659278),(1003,14429667481),(1004,517963990832963654),(1005,84672663699510),(1006,134155184119995),(1007,968384431072116872),(1008,136905506963666),(1009,990898031430893708),(1010,133606770745557),(1011,133605092925618),(1012,65289816381322892860866696),(1013,864771402066083904),(1014,837755852756664378),(1015,117658080182418),(1017,15101264079),(1018,1040449725382910154),(1019,86322065752118),(1020,702645114417717281),(1021,15101190297),(1022,1126034063369142476),(1023,15101305032),(1024,137453719003309),(1025,16107815023),(1026,12953542813),(1027,8264798949191549976654),(1028,74962256293718162583183510),(1029,508960090113048608),(1030,44131105699797613446176793),(1031,1121502422704242712),(1032,136353267245134),(1033,117660630048832),(1034,80273610948662),(1035,8854874054577520951310),(1036,1117015867252219958),(1038,1117015865775882297),(1039,13892821131),(1040,13893066891),(1041,123705326420022),(1042,3947959048583220944910),(1043,463919145969901590),(1045,864790096045736000),(1046,123709622001783),(1047,12550611091),(1048,136905506881720),(1049,4501550551669362114607),(1050,1949883),(1053,1126002723126460555),(1054,864771402401169472),(1055,15101255888),(1056,102814740168794),(1057,12885426239),(1058,132506252378321),(1059,136352327721024),(1060,136354475204704),(1061,136905506963634),(1062,9150670554527864299720),(1063,614080524773717556881762517024),(1064,1094477524124123270),(1066,136905507012824),(1068,8301989706254349369408),(1069,1116998268892332096),(1071,869296444452053127),(1073,10469990428),(1074,132504104575133),(1075,16174817453),(1076,1523835),(1078,927847083804196911),(1079,113262583472192),(1080,14429921343),(1082,121508115734677),(1084,102265051635847),(1086,136904835883177),(1087,1966191),(1088,549504033309073455),(1089,123152752181295),(1090,15033294944),(1091,1040445877024571527),(1092,15101264077),(1094,517946946456313882),(1098,1126036812349005971),(1099,9224493565118152016072),(1100,8855085735304879267855),(1102,126457662529583),(1103,569508637069900113884280905786),(1104,35667554709024130031992854),(1105,33249407921889691792883726),(1108,10335953035),(1111,8265006138415116664865),(1112,963854992854368390),(1113,1116998267818156087),(1114,15436013655),(1116,9187564047075276095689),(1117,8892402629997194133673),(1118,16643973226),(1119,4722915988552020377655),(1120,137455329837229),(1121,1116998270905163831),(1122,7932780074412939157537),(1124,4722911482202070376473),(1125,132505379938511),(1126,576527830432464958),(1127,126453501845520),(1128,4169446095851635728398),(1129,13892763783),(1130,463901001410535438),(1131,9187573047676387098792),(1133,1117024661869035577),(1134,8781582536372087013514),(1135,75264635291046463315312792),(1136,1117027414004408500),(1137,1117024664621424808),(1139,137453718962293),(1142,9224489062619110146260),(1143,126456320417850),(1144,132505044328583),(1145,136905506914477),(1146,1085497268072218825),(1149,14429937811),(1151,9150675061424751337652),(1152,137453718937781),(1153,1094507216106135767),(1155,118207634554904),(1159,14429569159),(1160,74962293218737005958660296),(1161,113259899117592),(1163,8966131047950527881366),(1164,4243233079294842822703),(1166,4280162589091381600311),(1167,1013428127551529110),(1168,1884271),(1169,1040449725315760270),(1171,132506252443863),(1172,11476779147),(1173,134704738697416),(1174,136903694753961),(1176,1116958682647896093),(1177,4722803379867624931353),(1178,9150593946049359388705),(1179,123709622509772),(1180,8966153565948462940307),(1181,1040455773166624934),(1182,121510196510920),(1184,1094492921246458006),(1185,123709890961623),(1186,75567051303474945685389498),(1187,9187577558973267247304),(1188,1035913683047768091),(1189,8265006121922442493985),(1190,1013431426354913487),(1191,74960263297668294092652576),(1192,8818557095911009960143),(1193,515043508832489561450664263814),(1194,15101296841),(1196,62871522186868501603516555),(1198,8264843959344669401113),(1199,3948067134974747607087),(1201,508960090113040416),(1202,105563317329944),(1203,123709018407069),(1205,544988887064903712),(1206,1035951066040360999),(1209,13892763787),(1211,9150670554528199860422),(1212,98967590625448),(1214,118211594494102),(1215,16107135088),(1216,6530629343882118619183),(1217,1117010915222438008),(1218,123709823754385),(1219,8486466101407296118831),(1220,1085498366040187053),(1221,75566829838945125316116626),(1222,1121520016703504534),(1229,9150675063077240275156),(1230,72846562326914918312706221),(1232,134156727976156),(1233,1121529913046163637),(1234,1040449725517127830),(1237,1071971074416623761),(1238,13892763793),(1239,86321730297995),(1240,71939572746743123132670154),(1242,12953518237),(1243,58032498107127562383130638),(1245,810742502202146832),(1247,123709890822301),(1248,72844901764127625510502540),(1249,113809789468811),(1250,133055336538247),(1252,98968060395688),(1253,4722915986902954262575),(1259,1035907082286850064),(1262,8486475169637500305608),(1265,75264635363109005894017224),(1266,1121520017039089872),(1270,9187550532427432263849),(1271,1126034063435989165),(1274,136905507045596),(1275,9224457520926627954845),(1276,4464643554371925901368),(1278,12482764855),(1280,133606502310101),(1281,9224471048769685340372),(1283,544988887400505424),(1284,1085498367919128681),(1286,1040450275608510671),(1287,1121528814205984976),(1288,1228939),(1289,4169256924873861890073),(1290,4501442453732627988506),(1291,941318849084227671),(1293,436899747295928345),(1295,1126002723327918234),(1297,1126033512673747122),(1298,4722897966455654572094),(1300,98967590600758),(1301,16779190503),(1302,13892796561),(1304,1071971074416672966),(1305,16779108559),(1309,120956816359563),(1310,106114483200145),(1312,14564352151),(1313,15101198493),(1314,8117522241875204046988),(1316,7584211006),(1317,806210858115325990),(1319,118210050629785),(1322,136902151110825),(1328,66498742345067553988214924),(1330,1126034062026694813),(1332,16617195862012337906097615151594356742),(1333,2028466291749552967052931537059858),(1334,16309428455),(1335,14429593735),(1338,118211594018951),(1340,909366),(1343,119311374639250),(1344,16107036726),(1346,68010047157495888950247560),(1349,118761685926041),(1350,14832697501),(1351,4722915986902954401854),(1356,1089989871509602502),(1358,8892402627248079315142),(1359,129757137567931),(1360,8375371313497647243314),(1362,12550643854),(1363,132504104698001),(1364,132504104444049),(1367,102814740168758),(1368,1085498367919333575),(1369,1085498367919333552),(1370,11544125594),(1371,133605831139541),(1373,123709823770769),(1374,15436726383),(1375,1949819),(1378,106115422830746),(1379,1040450275608019079),(1380,9224462010780346433682),(1381,106114684625049),(1383,132506252443860),(1385,133055337078985),(1386,65289816507438526236926088),(1387,106114214731921),(1390,132504104665233),(1391,127008090284167),(1392,508960090381475872),(1393,1126034063436251341),(1394,13825433678),(1395,136903762043084),(1398,136902151110809),(1400,75264192600716640591208649),(1404,106115020071065),(1405,123709286916241),(1406,106115221594269),(1407,12550643862),(1408,869298643206905910),(1410,864793943195304000),(1411,9187564043225576104141),(1412,8892393620597372199057),(1413,1044962122311327951),(1415,1121528264047395029),(1417,136905641001160),(1421,1085481323207377038),(1422,11275657359),(1423,1040449725315375251),(1424,106115422847129),(1425,941312800562167878),(1427,121510599155912),(1428,106115422691473),(1430,9224493566767822201045),(1431,66498447057536491931697290),(1433,481935743771074586),(1434,133605160050835),(1438,1117015867454570701),(1439,13624262795),(1440,130855776862347),(1441,9150634522432981614804),(1443,103916332540050),(1444,1121523863517593781),(1446,896281202871910422),(1447,1022375945392742442),(1448,869296444452053046),(1449,133055471313042),(1451,1126032412759253165),(1452,4827787959670097466175069914259470),(1456,36876296263881447094837295),(1458,1040455773166624902),(1460,1089989321216409735),(1461,8265109701964690702432),(1462,9224471038323385139356),(1463,98416425255046),(1464,9224466535823135162514),(1465,1080977166776877137),(1472,1071983720075411590),(1475,3837386685927263756335),(1477,8154397743114857177230),(1478,131955220668463),(1481,117657945956491),(1482,968379483135492160),(1484,1013431426690441373),(1485,8264974609920868843616),(1486,13892796551),(1487,1008908581582118970),(1489,71939609676263915861434572),(1490,53332555513885),(1491,98967590600794),(1492,7969898747490334834833),(1494,4722803382616336891921),(1495,837768498281513018),(1496,516155),(1497,6936818043812565958802),(1500,14429692051),(1501,8486466157489234174016),(1503,1071983720074371111),(1507,121510397894802),(1508,1116971876787626000),(1509,1008891537675518010),(1511,1121528814205984944),(1512,9150287705671201398812),(1513,1116976276981891161),(1514,936852637952909448),(1516,1013422628717961364),(1517,846763051541749900),(1519,1121502422503882887),(1523,74962293209714411527602344),(1524,16175194339),(1525,137451571470475),(1526,6936818046562083356826),(1530,1085491220020134100),(1531,106115422896298),(1534,9187577554575019221164),(1535,136905507045564),(1536,14832722075),(1543,1099008064873668765),(1546,1117015867252736089),(1551,557138306461838821665126088838),(1552,132506252288153),(1555,1085473625149415478),(1556,1080977166776803382),(1558,869293696008462390),(1559,1013430877001801935),(1560,123709488234700),(1561,7600923328665922953231),(1563,436884901942657053),(1564,84122774093878),(1565,10268844167),(1567,4501523517975896342554),(1570,941311152100073542),(1572,4888650045273050160951217225138208),(1574,481939042305957930),(1575,1121520017106133149),(1576,128108205834441),(1578,1126033512673271955),(1579,7084252339176946802713),(1580,936828446616674440),(1581,1121530463808970936),(1582,1126032412759138461),(1586,9150688575523980214422),(1589,9224489062619445428397),(1590,1013431426757615773),(1591,124806650757288),(1594,134156257820859),(1595,995413729243398294),(1596,4464630029828476837910),(1599,10201063448),(1601,136904298914000),(1602,810742502202212376),(1603,134156727574675),(1604,98967590600810),(1606,927840490828922958),(1607,1035941169227751463),(1609,15435948079),(1610,481917598943272974),(1612,16712081601),(1613,136905507012792),(1616,1080990361922691111),(1617,63),(1618,136905372475561),(1620,1085495069049110696),(1623,134156257861819),(1624,1121528813870399656),(1625,12483256435),(1627,517946396499173398),(1628,102258205646891),(1629,9224462011331243352234),(1631,517946396499173414),(1632,8264843986837359870045),(1634,1008905284121591904),(1636,47153494062834282639663137),(1637,54408008319310177917214753),(1638,702645114417979425),(1639,1035926881885814886),(1641,13825335343),(1645,106115489964177),(1646,102816283836554),(1649,137451571470493),(1651,113812004118673),(1652,10537345171),(1653,10537279627),(1654,137451907014813),(1658,123709554925713),(1659,123705595469969),(1661,9224466535823403532434),(1663,136902151151773),(1667,136905372737756),(1669,136351925076011),(1670,136905506914492),(1671,136905372737757),(1672,1099002018902016177),(1680,15436791927),(1681,4169401059855294529565),(1682,810742502202245148),(1683,1121530463137374361),(1684,549472143847866410),(1687,1080962878159519856),(1689,136904298856605),(1690,707150363447312490),(1695,12885909568),(1697,8265069192107898028065),(1699,864776896872423488),(1701,1085498367650832557),(1702,98967926169768),(1704,15436013683),(1705,355820107844632593),(1706,58337533795946528882434106),(1708,113262180917326),(1712,1126034063368921269),(1713,16644006008),(1714,15436046438),(1715,9224466529224052015272),(1717,12483256374),(1718,1080966172666880043),(1719,12953493657),(1720,106115422855313),(1722,8855301930079440609313),(1724,136355548946544),(1726,9150512885652569923662),(1727,9150422813660022513722),(1729,869297544500707496),(1731,54408008319310178454085665),(1732,12953428113),(1733,136902151053457),(1737,7600761203479598972961),(1738,8855139800492855271457),(1740,56826155056903920744022156),(1741,869295894763380881),(1743,131953878589552),(1746,9039994594235594236111),(1747,1040450275608486038),(1748,4501487472134567878682),(1749,5030639292806548086613194419929238),(1751,1080994214576455824),(1754,7895909108658951888924),(1755,13624287371),(1756,1008911879848673313),(1757,102265051594898),(1758,53198934853679317580349574),(1759,10537320587),(1761,2914864813214439653390),(1763,544971292731113504),(1764,3914970573366998548740554527744143),(1765,74962330125720556278251693),(1766,4169446089253156413457),(1768,837748703783444496),(1769,102264246067216),(1770,8264848490437457002592),(1777,1080987065535692849),(1778,9150593952648576835612),(1781,9150593984536695742522),(1782,1116958684795871261),(1783,123157785567328),(1784,3948017612972643278877),(1788,7084198295981418356761),(1792,7084391982655930638369),(1793,102814740168732),(1794,1080966725309087856),(1795,105565599522880),(1797,837749804301860987),(1799,7674750842310646415500),(1803,842257802512646278),(1806,1008889889078911009),(1807,864770299802632225),(1808,1008885488482263073),(1810,702645110793838625),(1812,619043772972988578604921487516),(1815,8523368657784717525126),(1819,576514084792107040),(1823,13892788359),(1824,13825335386),(1825,8265069139327850340378),(1826,8892199930625599651856),(1828,132504104640657),(1829,15436013658),(1830,576527830432464955),(1831,4169428061659701846030),(1832,657605269786771562),(1834,707145415577878634),(1835,126457662595150),(1836,15436013674),(1839,131956831346800),(1841,576514084792041504),(1842,3800385093794521276433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568379 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x166a0c8c00b1199 0x2400280550f7e 0x68e0058a24833f 0x2e8a0d3c9390081) (w 0x11740d941b18896 0x117432a41bf81ae 0x8060ab864c83b7 0x2982125c00b151d)) (q (w 0xd5212ac1c7038a 0x2c26d426394d6 0x9c606f817084db 0x1bac0f680730c69) (w 0xb2c0468197175e 0x1cc0f98634811b 0xa4c15186eb175e 0x72462a8b708567))) (q (q (w 0x1f5429b85390286 0xacc0378727011a 0x336c6aa408d8b4e 0xacc37580730c6a) (w 0xd7c04686248593 0x65c65d8d8305ce 0xb242d482cb080e 0x323a046c2650566)) (q (w 0x1cb2159c9d700e6 0x5e404642c99132 0xb646e988cc85b3 0x7b40f78b8d00e6) (w 0x2c0bc80d5056e 0x2e346ac88cc85b3 0xb64046800b056e 0xb660bc80d503de)))) (q (q (q (w 0xb6400c85710429 0x5e406a81c500de 0x2c0c2401983de 0x1c941ee8656830b) (w 0x104c20d82c90c72 0x15fc0fa81f307f2 0x155462d80f28593 0x8c41648c8d049e)) (q (w 0x1b4c72b88110aee 0x12e446742c98032 0x1cc13780f303f2 0x7e4079426f8592) (w 0x1cc13781e10c66 0x65c64d426f8592 0x1cc00c89bb0336 0x9bc06a82c903c2))) (q (q (w 0x31bc04680b88337 0x784118819b03e6 0x6413780d50aee 0x1b640a6880a8033) (w 0x25641fc84d106e6 0xbec0258593063e 0x194405988150456 0x50c53781450596)) (q (w 0x7e43ea866d0dc2 0x5dc127863315fa 0x8c436980d500e6 0x1040d085ff0ae2) (w 0x18d200cc06f0032 0x1baa046c63304da 0x23403986d304da 0x2ce00588be811b))))) (q (q (q (q (w 0x10205cc5e504a1 0x150c020419b8a82 0x9be294856284a3 0x1222164c7bf0081) (w 0x2c16142d98a52 0xaf600582bc8587 0xef210bc529042d 0x2c1a542e58a52)) (q (w 0xbae0058e3685cf 0x10217dc5a70081 0x155c02043058aa2 0xc5e0058582862b) (w 0x16021a5c00b0b09 0xec402043558016 0xe2629483ba86bf 0x1021c9c529077d))) (q (q (w 0x14e402043b1876a 0xede0058e62876b 0x1021ddc00b08cd 0x2c15f42118422) (w 0xab600582ac857f 0x1021dec52911c1 0x268402043bf93ea 0xf76005846c879f)) (q (w 0x102203c5291335 0x1f94020442b9402 0x10ee29488ec886b 0x102230c5291531) (w 0x2c4644467956e 0x11c60058e4c88db 0x10223fca230081 0x14a45694481965a)))) (q (q (q (w 0x122650180408907 0x18c2246c9a30081 0x2c254448f8a52 0x12a642580408947) (w 0x812258c00b0c4d 0x14a463542058016 0x13065ff8040897b 0xc32263c52911fd)) (q (w 0x326c020430d8a52 0x13466438040899f 0x1020e9c00b03a5 0x20c402044d99a1a) (w 0x144e67d804089b7 0x186228cc00b0f55 0x2c3c0451b8016 0x7a600581e88a3b))) (q (q (w 0x762295c00b109d 0x14a43c941d98a52 0x14de2948c648a6b 0x369229cc5291b95) (w 0x132402045418a52 0x150e6d580408993 0x27122a8c7e70081 0x14a45b445558a52)) (q (w 0x156648b80408aaf 0x6822afcc550081 0x2c5d641a18a52 0x25604a80408ac7) (w 0x1020d6c1ad0081 0x2cd4020407180e2 0x160e42880408b03 0x1022c2c00b0b39)))))) (q (q (q (q (q (w 0x14a416a458d9ace 0x165e3f0804085ab 0x1022cec8550081 0x2c0fe44918922) (w 0x2fe00580be83fb 0x24ca158c00b0561 0xa3c02045a38016 0x14560058514851f)) (q (w 0x2b222cdc5290b35 0x14a45a945a78a52 0x14a400586ba8b63 0x62e294818a8b6b) (w 0x1022ddc5290e81 0x225402045c791e6 0x11ae23580408b93 0x1022e5c7a90081))) (q (q (w 0x235c02045cf8d82 0x122e294848a8bd3 0x102297c00b0a5d 0x2c15d45af8b5e) (w 0x17ae48180408577 0x2722f7ca6d0081 0x17f4020409d8016 0xf961f280408bfb)) (q (w 0x272a2ffc98b0081 0x2c2fa46198016 0xc600580308beb 0x102298c5290a61) (w 0x154c020461f8dfe 0x188e4a080408aa7 0x1021d7c00b075d 0x2c1334627928a)))) (q (q (q (w 0x2e00582f684cf 0x102060c0c10081 0x14a435e42c5858a 0x18c6364804085ef) (w 0x10219bc529066d 0x14a405c404181e6 0x3ce5e486368173 0x37e2294cb8d0321)) (q (w 0x67c434465982b2 0x15b62b68190833f 0x50403f810f0dc5 0x13b40c84665828a) (w 0xabe15788428d03 0x642343cded0eb5 0xabc0c84699957a 0x1a9620482668d37))) (q (q (w 0x642359c8030321 0x90c15f46bb8ae2 0x158e2b186fc8d7b 0x1bd2360c373076d) (w 0x642364c6eb09f2 0x166c0c846f98342 0x1c360d186d28dff 0x2772390cca30321)) (q (w 0x334c0c842d585aa 0x177c27d80008e5f 0x1c3638686de8e67 0x1d2239fc1a30e11) (w 0x166435d47378e6e 0x1bbc5d8873705f6 0x1b3239bc6d70b52 0x1bce37a86f31232))))) (q (q (q (q (w 0x303a3a0c43f05d5 0x56422e44e989d2 0x28a4274866c88bb 0x20ac22e8cc489d3) (w 0x1d365378dd48e8b 0x1d663788b9f05d5 0x16643adc52f0001 0x19b433e85711762)) (q (w 0x33342f9814d0cde 0x1dae23182fb0b52 0x1664008875b0cdd 0x2ec43ad40118b52) (w 0x1d6e2d485990c6a 0x14bc37787650dd5 0x1d6c03f87890e66 0x1bc2cc801102a2))) (q (q (w 0xb8c17d81a10b52 0x2ec1f883f70836 0x3840a0804f023a 0x463b585a90faa) (w 0x2d442c28add10fd 0x18cc0088d890026 0x19b40a681510ca2 0x1b345d886d705f6)) (q (w 0x21fc0c840118b52 0x2be43b2cc270eb7 0x16a43668bb10b32 0x391454081908ed7) (w 0x16643b5865102ae 0x65c2d486cd1762 0x1dae15282cb059a 0x2ee46758a6f1029)))) (q (q (q (w 0x1dce0ab86330edf 0x203c57c81a10ec9 0x2ec417d85990ca2 0x1d9615285a90d9a) (w 0x1dcc009856f0ed5 0x4415282cd0eca 0x117a008c2fb0b52 0x117e6758c3b1872)) (q (w 0x11740a986330cda 0x118c00886cf02b6 0x1d962c286d68023 0xdb45c5850707d1) (w 0x29e437c436d8276 0x1dae2258b3c87d3 0x250c36c83f90e81 0x1b3c59486328ee7))) (q (q (w 0x5340a981510ca2 0x19b44a186d90ee6 0x1dd622282ea8ee7 0xbaa3bec37b05cd) (w 0x19b43c0c3f9174a 0x1b640a687808f0b 0x29bc55787d68f03 0x5340a886510c66)) (q (w 0x1b7a3c2c66d0f0a 0x1b5c1b9868b0966 0x50c23b88fb00de 0x15540a244b3955e) (w 0x1b64259879381ce 0x612259c7730f0a 0x29e420987738342 0x19b43c084b30d9a))))))) (q (q (q (q (q (q (w 0x194420d87728f03 0x29e425986cd0f02 0xe9453c87648967 0x12ce25987658462) (w 0x6423b9c34f0c65 0x15bc37f478194f2 0x29e41d281908f0b 0x29123d4c82d0f3b)) (q (w 0x1aa1a3c2e1068e 0x4fc0e58049011e 0x1b4a035c1310266 0x1fdc61f8a6911a6) (w 0x33c069806b0212 0xeac10483df002e 0x102c1e881a10462 0x1b6c16f83c1083a))) (q (q (w 0x1b5c32883f90d12 0x5e25984770f52 0x1ae06780e700ed 0x1554118856f0c31) (w 0x2b3c37081450002 0x1b5c3fb806b002e 0xd1c1fc84b3074a 0x12cc4aa8477002e)) (q (w 0x166c259844f0f52 0x17142f2861a802f 0x30dc336406b8b86 0x23e1eb826e80ef) (w 0x1f7c1f780b10fd1 0x1ffc2238311063a 0x2c6070877b0152 0x3843bd831107e9)))) (q (q (q (w 0x67404987d481a7 0xb841ea85fb0206 0xd0c3bd80e101a6 0x19b40a686d881a7) (w 0x8c2098ca8d0ffe 0x25c50387f715be 0x25e21f83730ef6 0x1b4c17a85071355)) (q (w 0x25c3b787b708b6 0x89437286d50dba 0x35ac61686e119fe 0xa9440282cd154e) (w 0x1b3c319866d136a 0xe940ac8157029a 0x35ac0c840978262 0x29e44a187b70392))) (q (q (w 0x1b3c31984d70736 0x113c336814b0292 0x194409880970db2 0xa7c6164097874a) (w 0x36245a882cf0596 0x35ac085817c8263 0x54436c88230dae 0x72436681310c66)) (q (w 0x1b620bec097087e 0x72e0a9814f0ee6 0x54436c844b1861 0x5f4098863301a6) (w 0x34e04b81cb0d9e 0x38420c8ac70fed 0x20cc11887db0dba 0x1ac4370837f140e))))) (q (q (q (q (w 0x2d446b586e510ce 0x1b3c4da880504ae 0x25c21f83a502b6 0x19b422786d9151a) (w 0x30c40a417d81a6 0x30e2104c9af1752 0x826546820919d6 0x4f406f81251751)) (q (w 0x4a2104ca8d0412 0x30e2094c13d00fa 0x17609f809b00ba 0x1fdc02e807908dd) (w 0xe4104877b0252 0x19b40be8633151a 0x1b3a02ec09701a6 0x117c33681cb0262))) (q (q (w 0x1642598434812f 0x53436c80470352 0x25c328805d0cda 0x4e41a684ea81a7) (w 0x30b411382250b8a 0x36244da82cd154e 0x5c21a4129854a 0x1b640548059008e)) (q (w 0x17409486cf02b2 0x25e06980970ca2 0x162c11380fb0d1d 0xa9423a8d1117b2) (w 0x200413782fa81a7 0x203c57c8b5109d2 0x65c152811f0ca2 0x1b6207dc2df05b6)))) (q (q (q (w 0x17407d815701a6 0xb344da80970c66 0x24ac68840d3854a 0x3ee152895508ea) (w 0x2d4440080110dbd 0x3ec36c81570ca2 0xa944da82cd01a6 0x4604b863300ba)) (q (w 0x20b43708d6b0495 0x2a44118115004a 0x56c0aa86d90ca2 0x18cc1d280110d9e) (w 0x209436f4011812e 0xb3c0ee86b101aa 0x72440086cd16a2 0x12cc20a8d6f05f6))) (q (q (w 0x1b3c0c6882308ea 0x5440a786510db2 0x18cc008866d0292 0x28a008c05d012e) (w 0x24c3d3405d81fa 0x11e4096831d007e 0x25e29f842704ae 0x15f2069c5010321)) (q (w 0x97206ac2df07aa 0x22464a40fb8446 0xa941f086ce81fb 0x4457d85fd0506) (w 0x5c1438cf7074a 0x1c82094ca4319ea 0x11d2098c0251ad6 0xe1c618413d985e)))))) (q (q (q (q (q (w 0x4f609e89bf089a 0xfb4029835f0f95 0xe044b340538a0e 0x1ecc02989370822) (w 0x4c43db87b90342 0xdcc521405394f2 0x29e402986d70d26 0x4c403986b08263)) (q (w 0x14c36981290c66 0x1dec1a283be80a7 0x2a40298d330c1a 0x14c00b80a880a7) (w 0x4a65cc847480a7 0xa6c5218345153d 0x5f628188ba8263 0x12ec3ff879f0321))) (q (q (w 0xabc0ae8ca919a6 0xbec281820703de 0x6420bec5b902fa 0x6c43cf8197910a) (w 0x5f40f788cb055e 0xc5417d8503040e 0x1d46b1417d8b72 0x1d438441b19a7e)) (q (w 0x6c40c884fb0eda 0x23d40ae8a8d0dc6 0x81c46581f103de 0x16e418a82fb0a06) (w 0x328c0be8463060a 0x5f60d8819080eb 0x178c106837b01e5 0x31220e5c3ff0f1e)))) (q (q (q (w 0x72e0e58703103a 0x12bc31f839d0a4d 0x1d4c269807100e6 0x1c0c3aa872512da) (w 0x774732815c80e3 0x88e1ce8b088413 0x644720891d0d91 0x7401f81f1050a)) (q (w 0x166c1188103020e 0x5d40bc825d055e 0x22bc0df8cb6803b 0x2d5a00ec231003a) (w 0x161470f403f8b52 0x30043c68cd30b6a 0x1b8c0ae85c5025e 0x2ac40f881c5038e))) (q (q (w 0x219c11884e51566 0xaa4095422585ba 0x179420384bd0497 0x7416e826f044a) (w 0xabc3ca84e502f2 0x10ea00ec1fb10ce 0xb7427284bd0496 0xf0c64981908497)) (q (w 0x17140928143163a 0x7c40e286e302ba 0x9bc12585e51566 0x13940ba817905ba) (w 0x219c157859b0f2a 0xe5c0f88be6850f 0x9bc1708c0f0dc6 0x219c272817502f2))))) (q (q (q (q (w 0x1c3c498868285eb 0x574142872e870f 0x171460781c50dc6 0xa1c17a83d507ae) (w 0x166c3ca84e5003a 0x760fd8867055e 0x166c3ca872f02b9 0x13940f88285055e)) (q (w 0x139460782878dc6 0x742a581fb10ce 0x25dc0d18728873b 0x23541e187610e8e) (w 0x4940a1806f163a 0x714371815d0b8a 0x2ac411281dd03e2 0xb7412585e51566))) (q (q (w 0x7ec00e854b073a 0xabc3ca84e502ea 0x9e42e2401d90ce 0xaa418f8319097a) (w 0x5e41de84e5181e 0x149c0e284bc824b 0x1dac170831f04f2 0x896272877b079a)) (q (w 0xa1a125c8451685 0x18b412f427990ce 0xe341cf83ad10de 0x64412582df04f2) (w 0x17940e285211312 0x49411288c10b8a 0x13940bc801d077a 0x219c157859b0f2a)))) (q (q (q (w 0x5e414c84c6803b 0x92e06980a6844b 0x7627282250039 0x1c3a12fcc151295) (w 0x2d643a94279926a 0xb8410480730622 0xffc257863f0a3e 0xabc0ee831706aa)) (q (w 0x8260f7815d0a02 0x381c6f7815b1ba5 0x23d427f8706850f 0x56c17088cb0322) (w 0xc4617d85bf062a 0x2ac41b784ab0ea5 0xc6617088cb11ea 0x64447a84ff0c81))) (q (q (w 0xc6418882e11196 0x8c43ca82091a86 0xbec2df83150a96 0xabc0ee801d09ca) (w 0x7bc143827902ba 0xabc2a682870d02 0x5d40bc81ef1a9a 0x13942e184530f2a)) (q (w 0x1c20f7c01d05f6 0xb8410385050a06 0xbec2df8315110a 0x81a038c15d09ca) (w 0x16dc0c8420789da 0xabc13c8071040e 0x8c43ca81ef059a 0xbec27285c308a6)))))))) (q (q (q (q (q (q (q (w 0x1c643386e3003a 0x7446758ce30371 0xe5c5f341ef80ca 0x7ba103c4550256) (w 0x81c0f882fb09ca 0x170c0ba807103e2 0x139417d85bf062a 0x31442934071803a)) (q (w 0x112c17041ef97ce 0x8260a58430840f 0x2af40c888631a7e 0x81c2c78c2104d2) (w 0x1c4227884508f2 0x16fc18a8867055e 0xbec3ca84e50b86 0x21140f74071803a))) (q (q (w 0x7be27281750856 0xc8c5ea803917cd 0x97a01cc1c502ea 0x17fc12880b501aa) (w 0x5b418a83cf078e 0x9740f786e30072 0xa6415482a3038a 0x5e400e82fb00e2)) (q (w 0x1c0a00ec4e502ea 0x252c6f284090296 0xf2c545407183b6 0x5b4070878b0206) (w 0xe41cb838700e2 0x97415484e50dc6 0x1c60ba81790546 0x1c206ac14f001d)))) (q (q (q (w 0x219c34d40718a76 0x7be29d801c8207 0x145c2e185050129 0x2ac4230425d85f6) (w 0x4e212fc451151a 0x49412f85c5011e 0x5e40f881c70dc6 0x139412e84bd0bca)) (q (w 0x5c41fe86a2811f 0x5d40bc8a8b01ca 0x15041f983a104bf 0x17141de83c90a6e) (w 0x97c1f8426982f2 0x5ec1e386e307e6 0xb6417a826908a2 0x23c29c8ab3098a))) (q (q (w 0x139412e84bd0bca 0x1c40f78867011f 0x14ec047401d803a 0x5ee5088170811f) (w 0x1c243388d471be1 0x1941c381df048a 0xa1410681b903a2 0x129c00484e503e2)) (q (w 0x219c00e88c3105e 0x12142be81328373 0x6e437180c3021e 0x7440e88c30476) (w 0x247417d413390ce 0x13942e28c5d0a96 0x350c1bd8a068373 0x6e421f8a8d11e2))))) (q (q (q (q (w 0x9e470f8025094e 0x23c11880f30dc6 0x30ec00e8867103a 0x219c461813302f6) (w 0x24a40e84133803a 0x13940f8807900be 0x224045804480bf 0x10fc54683c3140e)) (q (w 0x940888061026a 0x17c07986e304f2 0x36c0b8815d0312 0x13940ba813301be) (w 0x207404782311186 0x230c32f8867003a 0x285a02fc01d10ce 0x1b8c12280391a8e))) (q (q (w 0x139432f8387103a 0x7415188c30552 0x7602f80710462 0x1b9c33781530de1) (w 0x574157824a8073 0x1e5427286e3050a 0x21a40e282a91932 0x341a02fc01d0532)) (q (w 0x7402f80619a1e 0x13042cd869a80bf 0x7c41428bcf157a 0x7464c805f0dc6) (w 0x88a038c4e50f2a 0x2a3402d40898986 0x57202dc4e50112 0x16c71080898a5e)))) (q (q (q (w 0x56c31a808b9932 0x9427284c10b36 0x1c43ca805f00b6 0x224384405b803a) (w 0x13042cd805b0dce 0x17c038802509ca 0x16e3ca801d1932 0x16c381808b0de1)) (q (w 0x32643ca8071004a 0x139402f84c10b36 0x7600e8061003a 0x156c422806b17e9) (w 0xaa4272844f0b8a 0x1d544af875280b7 0x57405c82e70de2 0x1ac4ce837303ba))) (q (q (w 0x740ba83f90b0e 0x17142f2855b1932 0x17e27284c1007e 0x1bba035c48305a9) (w 0x14c410586f5113e 0xdcc1a8806b0462 0x1c60ba8cb080d7 0x5744c3891d0de5)) (q (w 0x147c16a84af0462 0xd44038806b1172 0x179416c805f0086 0x171462e854b0ab6) (w 0x130464c8795007e 0x17e02d82a909ca 0x1394260859b0d31 0x1ae02183510552)))))) (q (q (q (q (q (w 0x1ac044c2d900e1 0xaa427284c10f2a 0xcda035cc99055e 0x2b9c214823105d6) (w 0x10fc229806b07f2 0x1394260805b00be 0x49402dc2a9003a 0x2a345588a9c80bf)) (q (w 0xaa425e85e505b2 0x32da035c4e500b6 0x283434d886f048a 0x3114624408b819e) (w 0x1b9c25386f50dd6 0x22e50682af0116 0x28340458e410321 0x22e157859b07e2))) (q (q (w 0x4543788deb13f1 0x11b448e84a70ca6 0x152c43382250f2a 0xaa403585c500b6) (w 0x1d0a047c3db09ca 0x1c0412280a90f1e 0x17c4338795011e 0xaa403585c50a96)) (q (w 0xb8c045408f89ca 0x1e54047823107da 0x219c2f28225003a 0x9bc1e4805f097a) (w 0x1ac2e2805b02f2 0x642045c4e50552 0x4341578a0d039e 0xf24045874f0df6)))) (q (q (q (w 0x1ac2e2854b04de 0x8942cd879502f2 0x16c154886709ca 0x257c3b3405f80be) (w 0x257c383406b8df6 0xaec0358dc70dce 0x17c262815d03ba 0x12f42f28867055e)) (q (w 0xaa400e84e5044a 0x9143c7405f80b6 0x8cc3cf8d3f0462 0x113c3ca819100d7) (w 0xbec2df854b0b86 0xabc27282a900be 0x8c2045c15d1926 0x1cc404a84af170e))) (q (q (w 0x23e0f882850446 0x7a411e895f0515 0xac4324851d03c6 0x1db43b389f7011e) (w 0x22c3af86ad0e1e 0x47c00e81bb02ba 0xbec2e185fd00b6 0x16e15484e500be)) (q (w 0x16e02d805f0bdd 0x17e38185630c6d 0x1d6202dc86700b5 0x1a0a045c6fb0dda) (w 0x23e1db896b0d0e 0x19f438480bf0de9 0x2fe39981908153 0x2fa086c4af0695))))) (q (q (q (q (w 0x166443382af0f2a 0x47c45980a8823f 0x16a4433805b003a 0x2a4038809c8153) (w 0x1e542cc82fb05b2 0x40a054c867055e 0x1b9a081c59b0f2a 0x324c0ae411f857e)) (q (w 0x1c2081c8670206 0x16fc25e854b1542 0x1ffc06c407189ca 0x3643ff881c81b3) (w 0x366157843f076e 0x914092c5d70e01 0x364460854b06aa 0x2acc1b984af1a16))) (q (q (w 0x26244468d290a42 0x1c41418713038a 0x7427282650416 0x40c28180a900b6) (w 0x1c6433859b0f2a 0x1d0a08fc4a7023d 0x42c3a741338f5e 0xa0c038811e8217)) (q (w 0x40c0448225097a 0x7443382af0152 0xd54398407189ca 0x9141aa4089841a) (w 0x42e08586828207 0xfe431341358206 0x148a0bdcbe905d6 0x10fc182817b0d82)))) (q (q (q (w 0x42a0c4c4e50b8e 0x49409981890672 0x219c157805b003a 0x42e13280710152) (w 0x36a438488b3057d 0x219c157801d02ba 0x36a40ae41b98216 0x9944c4817b0eaa)) (q (w 0x10fc18284e50982 0x121c313417b8b8e 0x171c182817b0ef6 0x42c43481b9179e) (w 0x2a4433801d09ca 0x412085c26500e2 0x99404486130396 0x22628f84af02ba))) (q (q (w 0x22403a849f0f19 0x7c4157801d0f2a 0x147c19e843f10ce 0xd0c48885eb0462) (w 0x1154038812b0982 0x7142e185bf07a6 0x16c05484e50216 0x1d409a812480eb)) (q (w 0x219c3ca851f095e 0x11541a180710982 0x170c02d85bf07a6 0x2a4272810b038a) (w 0x1e5413288690d02 0x358a03ac867055e 0x226157819100d6 0x222082c4a7057d))))))) (q (q (q (q (q (q (w 0x42e433879509da 0x1bec0e28a090205 0x1e54272803f0b86 0x21a405f41258152) (w 0x1db209ac2af0dea 0x64425787330206 0x11541a181b10a3e 0x4d414c8c7507a6)) (q (w 0x16c00e879509ca 0x42c0928867055e 0x34fc05f410380ea 0xabc3ca81030e12) (w 0x62437840bf90ce 0x2fc2608299038a 0x2a400e84e500ea 0xa640c4407580e2))) (q (q (w 0x1b9c3788105038a 0xdcc06c40bf8532 0x71414c817517ce 0x13941e7805b0256) (w 0x1c403a854b13de 0x36600e88670152 0x2fc3a181ad0cf1 0x27bc27283cf087e)) (q (w 0xa640e280d90312 0x7403a854b13de 0x2a443382af00b6 0x12442e3407580e2) (w 0xabc3ca809c817f 0x1ffa06cc867013b 0x21a406c41038b1e 0x211413280750206)))) (q (q (q (w 0x1c403a84e50856 0x2f9c18f852681b3 0x170c0e2884517ea 0x10ac054817501b2) (w 0x1c403a80bf09ca 0x2fc01f811e81b3 0x248419c84cc8207 0x36408187ff11ea)) (q (w 0x21143ca801d055e 0x1c403a84e50856 0x1f44461410590ce 0x2114082870f057e) (w 0x2fc272842b0ffe 0x1c403a80d90206 0x1d600e8867055e 0x21143ff88f50139))) (q (q (w 0x2a42e185bf07a6 0x219c27280750506 0x2744338d3e813b 0x358c5258054817f) (w 0x57404e80bf0872 0xf4c42287ff11ea 0x130405485c30b7e 0x1c427280750506)) (q (w 0x1ac107409d90ce 0x834118837b0322 0xabc3ca884d012a 0x3cc40e815d0a96) (w 0x219c459873303e2 0xf4c22a834317ce 0x27409581750b7e 0x130402d80a90b86))))) (q (q (q (q (w 0x1c427280750506 0x1ac281817c80d7 0x743ca88b30e66 0x11541a18867055e) (w 0x170c04e85bf07a6 0xa0c260805b0152 0x1ae03884e500ea 0x2214399878f0ed9)) (q (w 0x17ac0d882310d36 0x22205fc2af0a06 0x57403580bf1926 0xf4c04e84550686) (w 0x170c2df84c10a96 0x2a403880750506 0x1e5400e805b10ce 0xd4083401d89ca))) (q (q (w 0x161432d403590be 0x16e33184ef18fe 0x433080fd140d 0x32640fc86670c56) (w 0x194c63f81dd00b6 0x197440282a5059a 0x55c321405b83b6 0x27f43c28733110a)) (q (w 0x440e482a5154e 0x10fc22780ab00b6 0x292433a874a80d7 0x2ac00880d70bbe) (w 0x1d6651878480e3 0x2ac02d806b00e2 0xbba035c43f089e 0x6fc65b870501da)))) (q (q (q (w 0x16c45780110156 0x113c035843f0156 0x1ae069815c80b7 0xcd202dc02500b5) (w 0x1fc3cd836b1b6e 0x1faa038c2e105e6 0x2265dc8ceb14de 0x113c0ed87030cb2)) (q (w 0x186430a409d80b6 0x33ac5378aa70002 0x2ee42b882a50b36 0x1a82054c9b510e2) (w 0x243c0a280bf918a 0x31dc53a80be81b3 0xb94229844f01b2 0x4405484511772))) (q (q (w 0x15142e840a980b6 0x2a408887c50092 0xa9402d8bb9136a 0x2fe0728b6a8153) (w 0x2ec42cd857100d5 0x1c445787250022 0x27470e8159004a 0x114c02d80a903b6)) (q (w 0x257202dc44f08a2 0x315c381406b82b2 0x1cfa035c1db00d6 0x1fc23940719086) (w 0x24dc0ec80710dfa 0xe6c57d860d0626 0x1ffc38081490c6e 0x112c22386710caa)))))) (q (q (q (q (q (w 0x4fa038c05b00d6 0x1b404d8b930096 0x140430e85848137 0x27603f86730cd6) (w 0x1612036cc5900d9 0x195c4b2864f0a02 0x1b403f809d0296 0x6a41908afb0156)) (q (w 0x6a449b87f900d6 0x1c43fc87ff1c4a 0x16c03584470896 0x1fc669878480db) (w 0x2ac0e48ca30f12 0x2bec19089370136 0x1b402d87ff0352 0x196a038c44b088e))) (q (q (w 0x26e31e86770292 0x2ac0e4850f0c69 0x120c618409d8292 0x10fc3ff809d0153) (w 0x16c04d844b00da 0x1ffc22580a8813b 0x16e425f85908153 0x8ec12482cb0d06)) (q (w 0x2ec435d8921196e 0x2ac0e480d70cde 0x4404e87ff0152 0x16c038806d0b36) (w 0xeac24c8652813b 0x60432580ab0392 0x10fc038809b013a 0x1ae2038c06d00b6)))) (q (q (q (w 0x2767248d950c32 0x2ec46c980d30d71 0x23ec072866f135a 0xb3a054c14d0ae2) (w 0x7cc04cc099033a 0x19bc5d8809d1b0e 0x1e40a1811b0096 0x15c453780a90c2e)) (q (w 0x2760a68d890022 0x2740558db50c11 0x440a6859b0cee 0x276036805b00e2) (w 0x724378850f0e85 0x1b4054c43f0156 0x16c038809d0cf2 0x5040848e4281a7))) (q (q (w 0x3663a180bf135a 0x1ae4076c52f0ea9 0x2f2c079c0110ae2 0x166c06c80790286) (w 0x10fc04e80d314de 0x196a04ec05b00e2 0x2ac0e486530a1e 0x10fc04e864b0be6)) (q (w 0x1b6036805b00e2 0x18fc32e81490cf1 0x16c038806d199a 0x1c6054867880b7) (w 0x5043ea8a751795 0x3b435f409d81c2 0x123c04e859f0ae2 0x16c03880e10282))))) (q (q (q (q (w 0x223423440718022 0x21d407f877b06da 0xeea04ec3f90212 0x36c66480810d3e) (w 0xfe404e81410286 0xcbc0cc81f5025a 0xa8c149829f1996 0x10fc16582cf0506)) (q (w 0x1b8c038801100b6 0x21fc2cd86ba813b 0x93400a8ccb10ce 0x44038809d04a6) (w 0x232038c05b0dc6 0x77405c80450ff6 0x443f830d0c4a 0xa8c47182cd1946))) (q (q (w 0x1166b7817510ce 0x2eba046c54700b5 0x9bc022808d04da 0x166c04b84471ade) (w 0x236008805b00e2 0x7fa04ec1f50e71 0x234280809d0a8e 0x111c6b7826f008a)) (q (w 0x16c038859b012e 0x6ac5d7408d8f12 0x2b2c1418ba71a4a 0x9bc022808d059a) (w 0x25c00884471ade 0x2c8402d80710b36 0x25c6b7826f008a 0x1c42cd844700b6)))) (q (q (q (w 0x46c55a85a6808b 0x1f44361816e811b 0x349204bc447040e 0x27641589bb029e) (w 0x16a4417808d012d 0x11404e807100b6 0x1cdc2de8584811b 0x2ac1378e29012f)) (q (w 0x1fcc0588259002a 0x308401d8ad5011a 0x27410384250fa2 0x114038844700b6) (w 0x5dc07d83a88077 0x307c11483a8811b 0x307a046c177011a 0x2760bb8227045a))) (q (q (w 0x37c04e8c210119 0x10943e8831d0202 0xec2238045040e 0x308404b805b00e2) (w 0xabc05880ab0ff6 0x37c04e82410022 0x1f4418d831d0202 0x111c0228207084a)) (q (w 0xee02d80710076 0x16ec14a81b504e1 0x1163e88179105e 0x1143c4859b0a51) (w 0x2ac56a856f002a 0x30843fd80b1063a 0x5e410384250fa2 0x1c4223805b0076))))))))) (q (q (q (q (q (q (q (q (w 0xee14f8cc4802b 0x140403789b70e11 0x1f431b837d0d6a 0x14040684045907a) (w 0xc3c380405b8d6a 0x1b3c69f805b0e12 0x20f402287eb00f2 0x2b9c118404580de)) (q (w 0xbc202dc56f0342 0x16c3ce40718756 0x166c1f4405b8b36 0x283c6a88780811b) (w 0x1b641bc86e109c6 0xdcc02d859b002e 0x2760c38d50812f 0x16c16f82d90f02))) (q (q (w 0x25c36982b50b36 0xb9c3b282b5011a 0x5c36c801107f2 0x25e0088962811b) (w 0xbac296843309a9 0x152c2cd80110dae 0xb6404e86df09ba 0x25c36987f504ee)) (q (w 0xb7c4fb86e114ca 0x29e400b86d905b6 0xd1419f876507f2 0x23414d85a90b86) (w 0x5e02d84b308a6 0x1b8202dc43f0a55 0x56c3f5408d89e6 0x3fa04bc00f0d42)))) (q (q (q (w 0x10545454037806e 0x1ec3cd836a813b 0xb7c1e38b2e80f7 0xcac1ff896c8153) (w 0x80c1ef88190472 0x42438d2108fe 0x328c2f28507128e 0x1bc2058c2dd0462)) (q (w 0x23ba05cc755192a 0x253423c40d18f42 0xfac5a040d3831a 0x3b607887ca81b3) (w 0x3c605b8a7f08f1 0x3c407683e708f1 0xf244a340ed81da 0x3ee65185f481e3))) (q (q (w 0xcd407ec2df0771 0x3ea081c0b71726 0x40c11986af1466 0xf9c1f5846105f6) (w 0x15d430541058206 0x2cfa083ce2f102a 0x414083810b8102 0x40c1f380e7016e)) (q (w 0x41608583348207 0x412081c10305be 0x2dc08180e101fa 0xdc40118b808207) (w 0xfac1f18230820b 0x41e1d380cf05c6 0xe4c083861f0f69 0x2dc1f58231178e))))) (q (q (q (q (w 0x2040b5410b9482 0x141c08283710046 0x416081810b016e 0xa0431481610d19) (w 0xdc4037813b05f6 0x182c40a816716de 0x42c00080b7020a 0x136a08fcca30206)) (q (w 0x153c11b89830476 0x144c0cd89070a96 0x15d40c1811f0bca 0x20540b586a10c16) (w 0x3b405b80cf16de 0x41465180011482 0x4966518680823f 0x40c085808106e2))) (q (q (w 0xed405883b88257 0x4b61d38055046a 0x172c12d81cd195d 0xc1426d85af091a) (w 0x38426d84a90f8e 0x4b409587b91a42 0x2041b88b1b090e 0x290407680b7019e)) (q (w 0x41608281030216 0x2c61dc83c90161 0x20c07383711636 0xe9c0678105023e) (w 0x290408180ed016e 0x14143fe41058216 0xf1c16f818b0bca 0x47e05b810505ca)))) (q (q (q (w 0xdcc5978cc1076d 0x1fc09d8081100e 0xf1c08f837106d2 0xb9407382df0796) (w 0x40c08581050726 0x40e07680b706a2 0x332c1c483cb0151 0x40c03f813b118a)) (q (w 0x5bc0b880ed0d42 0x1a32054c0b702e6 0x361a082cca31142 0x50c1c9811301c2) (w 0x1a8406780a9020a 0x5cc0b7817101da 0x408180110306 0x3802082cca3016e))) (q (q (w 0x1a8410c828117ee 0xc9c21e869c8217 0xe9c084813b06e2 0x228c314411f816e) (w 0x41c08f814300de 0x3b40858e0b0d1a 0x60c27f816716de 0x2dc00081030022)) (q (w 0x2e02082c1051946 0x8c40b583a7169a 0x4143058b65019e 0x70a082c0b702d6) (w 0x15d4055860b06be 0x5ac08285710aee 0x4160818011016e 0x414041802b0675)))))) (q (q (q (q (q (w 0x41406c8b92820b 0x4140838b4081b3 0x36407082310aee 0x254a06cc1030022) (w 0x39c05f88c502de 0xb6c1a080fd01c2 0xd940a18057066a 0x36408180ed016e)) (q (w 0xc2416e83b881fb 0x41605b83eb0056 0x2a45b788c50a25 0x141c24385e50206) (w 0x8c403807f01b2 0x2040768351016e 0x141c07e810506d6 0x3c43cd40a981b2))) (q (q (w 0x260425640f18716 0x1d443aa87531796 0x1ff207ec1090e2e 0x47403d83c9078e) (w 0xe142f9814d1c06 0x8cc65180fd199a 0x3c4666407b80d6 0x39c03d81e10c1e)) (q (w 0x3b405b80cf01c2 0x141428385e50022 0xd741ad8ca30002 0x40c05483610286) (w 0x2c203dca4101b2 0x2c628283a70726 0x5cc078868f0e89 0x2fc462817102de)))) (q (q (q (w 0x384073807b0222 0xd840a18a410162 0x36428385050152 0x33c05b80ed0206) (w 0x182c251862880f7 0x2c617280948153 0x22740ea82b303ad 0xb6c4df8ace816f)) (q (w 0x4cc6d440d985be 0x2ec46f7819681db 0x3c637886d90f2a 0x3f614181091b51) (w 0x187a081c26306ad 0x41e1fc8105887e 0x20d2085c5a10e29 0x1ccc5b0411f8a06))) (q (q (w 0x9d416b82d30f12 0x1ec6d3412b8dd2 0x47c095412d941a 0x4ae573812c823f) (w 0x47c38d4133960e 0x13dc3c186b6823f 0x47c38c85750e36 0x145a08fc2d705a2)) (q (w 0x13d415b810b0d76 0x1adc38d811f0e3a 0x644085871a826b 0x47c38e84f5056e) (w 0xdcc310410b8d6e 0xb443bc83530e2e 0x141c38884f505a6 0x15d42b587190e3e))))) (q (q (q (q (w 0x1c7435b81350216 0x16940c8410b823e 0x4d6209812c823f 0xab20aecb2313c9) (w 0x2b8c57341618512 0x5ee18282fb0c3e 0x1fd2085c10b0da1 0x1e620bec12d0ef6)) (q (w 0x141c17e812d0816 0x11dc08a83a2830f 0x25541a787fb0262 0x2540bd4115889e) (w 0x5ee2cd86f88263 0x1320c4c40905d5 0x21f4267404d80fe 0x261449b418b8992))) (q (q (w 0x2dca0cbc475031b 0x66617582e7088a 0x1dfc15c87b90c75 0x67655e87208337) (w 0xbaa0d5cd790321 0x1f745328d750f4a 0xfe410c83050836 0x6b46bc81a2835b)) (q (w 0x1da43a580e7158e 0x6b66518351012a 0x6b43ab84130355 0x1eec0738ac712fe) (w 0x28cc39641ab9946 0x28ca0d5c2190356 0xa0c67141ad8432 0x90c50d82bf0f4a)))) (q (q (q (w 0x1b841fc82191946 0x1c2c3ab86631aea 0x19fc09081988363 0x1d5c38581b1149e) (w 0xeea0d8c35107f2 0x160439e41b586e6 0x1cf20dcc577005e 0x328c3ad41bb87ba)) (q (w 0x72e65186bc837f 0x34ba0e6cca307b9 0x16020e7c253049a 0x7460f085710836) (w 0x2ec401809d0375 0x181c0028e051b3e 0x6420ebcca30dc2 0x21fc65185771b3e))) (q (q (w 0x75e3fd81d683b3 0x147028d9f01f5 0x1cf40e88607163e 0xbec2e441d18dc2) (w 0x38140ec81d083c7 0x7463708607000a 0x328c6cf85770d65 0xfdc171881683b3)) (q (w 0x1cf439680bb0e96 0x36c0a2806f03b2 0x1b8430380051c0a 0x7460e881d70eae) (w 0xbaa0ebc24303f9 0x47a0ecc7a51b2a 0x7a63a5887f1946 0x7be3ab866903b1))))))) (q (q (q (q (q (q (w 0x1d2a0dcc5710371 0x1cf208fcca3023e 0x1b840f485771772 0x35e41d8898c83d3) (w 0x3940c886e10ae2 0x328c3a585a510fe 0x1d2c2d2887f0376 0x47a0c8cca30dc2)) (q (w 0x6443ab8d950372 0x21fc0e881e90dc2 0x47c47d86f6823f 0xb242d681ee8323) (w 0x1cf4334827f05de 0x1d2c00480050322 0x64608f86f703a2 0x9f414181cb0dc1))) (q (q (w 0x4640e886630b52 0x1c2a0dcc11f0dee 0x1bdc08c81b90942 0x1bfc16441b9823e) (w 0x21fc00480050372 0x6e6651811f0dee 0x52c47d82470e15 0x1bdc0e886630372)) (q (w 0x1b820a5c67f023e 0x1bdc47d873d0aee 0x40c39641b9823e 0x11e423a8373189e) (w 0x31e41fc83fb0ee2 0x1d7435380a505de 0x33c0e886630e96 0x39439e8aa500de)))) (q (q (q (w 0x1bdc0c8814b15fe 0x160c0dc887f023e 0x1408f86f70232 0xbec01640a58012) (w 0x40e22987e2805b 0xb0a08fcca303a9 0x328c160414b9946 0x6e665182bc8323)) (q (w 0xafa0ddcca3046d 0x328c11c41d19946 0x7a6651845a83ab 0x20d1cca30345) (w 0x328c25840019946 0x7c66518dc283df 0x1b520fecca30a35 0x328c28641ff9946))) (q (q (w 0x8366518832840f 0x2ca107cca30bd9 0x328c30c40b39946 0x89665183ae8447) (w 0x2a2085c10b0881 0x328c37c40a99946 0x2de65180b6844f 0x1bfa114cca30ad9)) (q (w 0x328c08b422d9946 0x8d665188a2822f 0x1aea11bcca30e19 0x328c0bd42399946) (w 0x1e94348870a82f7 0x8f614d82930cfe 0x8f611e874109b1 0x6ea120c97f0e41))))) (q (q (q (q (w 0x397c37080011942 0x2b14149855c848f 0x86441d80031c0a 0x92e05286151c0a) (w 0x3ea12cc78703b1 0x6ac12ece5f12fe 0x39c0a041ab8496 0x21fc6bc87208497)) (q (w 0x3ea12fc41312fe 0x5746bc42639cbe 0x254401832d0e42 0x97409687690e5a) (w 0xfd4171897f0e96 0x293c6ba415d84be 0x4863ab870b0242 0x9764bf812d04c5))) (q (q (w 0x97412fc0950c3d 0x98c6bc81a284c7 0x974396874b0ed2 0x66457f867e84bb) (w 0x4843ab825d07f2 0xf92131c1ab02ba 0x3ec40489a506be 0x8f41318d7912fe)) (q (w 0x4843ab825d07f2 0x126a090c1ab02ba 0x80c1f6854905c6 0x236c33181d50836) (w 0x1dfc1238ca10486 0x8643b18e5f0002 0x1ec06781ab0e16 0x4860d686e10242)))) (q (q (q (w 0x35e40aec8030e41 0x25fc0d581b10826 0x9020d5c1210e5a 0x35e4090872d0a02) (w 0x2540d5861f0002 0x118c22e41218242 0x6b617d85ce8357 0x2f1a0d8c5a914c9)) (q (w 0x13dc11440b18162 0x8f62b484e08453 0x95212ec5a90805 0x15c4297425582f2) (w 0x9a645a85f884c7 0x1c82136c0090ba1 0x15bc390426f89f2 0x9d6649872084e3))) (q (q (w 0x149213bc8690e41 0x1404390410d821a 0x74614181d084f3 0x1c82145c89d0e41) (w 0x16bc323429599a6 0x326410a429f8b3a 0x80400742a9854a 0xab6554887e8403)) (q (w 0x36e4399814d0cfa 0x190c231873301d6 0x18a2075c1570e66 0x207c075866119d2) (w 0x38fc33042af8e66 0xabe0758733055e 0x3232159c5010001 0x2e344328af90042)))))) (q (q (q (q (q (w 0xabc48980010a02 0xa744dd42af81d6 0x1ccc32142b58542 0x544399867c856f) (w 0x1992157c2af056e 0x207c71f800f01b6 0x428086390dc6 0x118c15780eb03b6)) (q (w 0x38fc33287ea856f 0x21ba15dc86f12e6 0x37c06d87eb103e 0x1b8c15b815b0576) (w 0x3ac23182af03b6 0x9e613c8694856f 0xaee3468e0b08e1 0x19ba15ec0eb0e41))) (q (q (w 0x6b42d287270526 0x1a0c05980950cee 0xafe008814d01d6 0x16ac48080b104a1) (w 0xa9434780330bfa 0xafc5dc89b5100a 0x784075822d05f6 0x60c0dd40b18022)) (q (w 0x36dc00089230cf6 0x92406780e50c2e 0x1a0c03f8a6f135a 0x440f0814d199a) (w 0x29bc15d42518162 0xaee40f8bb919ce 0xafe00788c511a5 0x3ac5dc881f0576)))) (q (q (q (w 0x94400881e102ae 0x10342a940b18162 0xcc11c802c84a3 0x21a44d6807b01ca) (w 0x207c15f42c184ca 0x19ba15fcccd1772 0xb040a18e030fda 0x4415f807f14de)) (q (w 0x2c40a6815701d6 0x35c41948d86857f 0xc92160cd8b0cde 0x28f44bc8baf0226) (w 0x5341608cff1772 0x8b2160c0b11b16 0xa946e442c38ae2 0xb3e5dc8cff0286))) (q (q (w 0xb4667f857108d5 0x362c0088a3d057a 0x2c4160826510d2 0x99443482bc85a7) (w 0x1bc31742bd8582 0x209216ac0e5028a 0x36f40ee80010032 0x185c03c81430096)) (q (w 0x19fc33e832d05aa 0x364c33b82bd0f2a 0x29bc6c582c105a6 0xafc058814d0022) (w 0x5143e288c4857b 0x103409d83f08583 0x71c12a8d9906be 0x33fc15a89bb059a))))) (q (q (q (q (w 0xaa452a413b9772 0x9b209dc0950276 0x1554100804f054a 0xb045dc8cff0276) (w 0x2c415e8ccd057e 0x6464a40b182ae 0x118c2f98ccc8033 0x55e16180108277)) (q (w 0x2c409d8443055e 0xa84027826c838f 0x24b40138c850402 0x33fc22182c11772) (w 0x80212ac0b10276 0x40a154c81f0106 0x2f7c0a082cb024e 0x28ec0348201118a))) (q (q (w 0x9542068ae70196 0xaa40e3809519fe 0x4ec2218bb90582 0x240434740698162) (w 0x1a4065c9b505f6 0xb040e382a9012a 0x2c409d8bb90886 0x2c60c0865c80d3)) (q (w 0x1a82081cbb90e99 0x2ee440f80bf11a6 0x3c46e68756824f 0x409dc6f10eaa) (w 0x1c94081863f0226 0x18fa0e3c069024e 0x1c9400081030276 0x2eca093c069024e)))) (q (q (q (w 0x1240938291043e 0x5040a180bf00a2 0x49e0348bb9038e 0x23ec5e588a90d41) (w 0x2db209dca6f04ca 0x3cc2a882fb0b56 0xcc03486f11bde 0xb345cd82ca81e7)) (q (w 0x2409d80f31b12 0x49c33c81490c7e 0xea079c0690162 0x36f201dc1f303da) (w 0x12c079803b0132 0x18fc53780790286 0x2c409386790292 0x78c2a1403b80d2))) (q (q (w 0x26605d81a70a2e 0x404c82630ea9 0x2fc3508141135a 0x4ec3788def0076) (w 0x19e40a4863f14de 0x1a40588011024e 0x6a44a1818c8077 0x19ba05fc03b0133)) (q (w 0x2d02079c6350292 0x19ca093c6390f7a 0x49c0a4867b1246 0xf6c276850109fe) (w 0x49e02b804f0222 0x11d4390841303c1 0x69e0f08720831b 0x3043e5836d08f1)))))))) (q (q (q (q (q (q (w 0x8e40c6809502fa 0x51407981270b4a 0x44402780570136 0x2fc03480b10022) (w 0x2601d80090066 0x4404a8dd30319 0x240a180810076 0x1a405880bf0292)) (q (w 0x15c6e8823880af 0x1a405880110292 0x16940ae4057817e 0xd1c0f080f30cee) (w 0x11dc493840b0826 0x2c404a847512aa 0x50c040805700d2 0x4401d80bf0012))) (q (q (w 0x15c40c280f280af 0x31b4522409b8022 0x120c4df40f38816 0x26c079847508f2) (w 0x2fc03480b100ae 0x240a180490076 0x240a1808119a6 0x7d43fa84ca8013)) (q (w 0x10442098465164e 0x1f4c28289270af6 0x52433f4057871a 0xe040f540818c8a) (w 0x92a04dc03b107e 0x26c00f808510f2 0x3ba004c009017e 0x104c49b80d9054a)))) (q (q (q (w 0x25442282f6803f 0x7c23a84790892 0x2fc01d8009027a 0x15e414980ee8013) (w 0xa5200fc0bf0012 0x249c04a809b8b36 0x3be008856b1042 0x49e12580850285)) (q (w 0x380a0aec5550109 0x514073800f0292 0x25447d812702ba 0x7c0778057124e) (w 0x2405f80690162 0x524324401f8076 0x1a4058815f0d06 0x7c01d8009017e))) (q (q (w 0x1445f6826c803f 0xcc409e82cb010a 0x7c55281130522 0x400480bf0076) (w 0x7e11987208013 0x120c04a403b89ea 0x8640194069937e 0x254406e80c10bce)) (q (w 0x15643e5812d01a6 0x105423c8475012a 0x217c01b80068163 0xec41fb403781c6) (w 0x1f5471f8367001e 0x114c30b40bf81c2 0x58c1d886a102a2 0x38fc1b380bf07ee))))) (q (q (q (q (w 0x145c3eb87d5009e 0x25400480e10162 0x217c4da80cc8163 0x185201bc005006e) (w 0x121c2af860b1c9e 0x2143578507017e 0x20040d68001006e 0xbec31185170162)) (q (w 0x13c03780e10022 0x2c600487d70faa 0x1a3446a84b51119 0x85c5b28bf70c16) (w 0x2fe000816b02ce 0x3456582530d8d 0x38fc05f400d815a 0x4243ea804f00de))) (q (q (w 0x26d419740ad8fae 0x2b4042885f000e 0x1f5402780e1001a 0x36bc2e240078fae) (w 0x219c04882cd0a6e 0x38400381750546 0x542298c76800f 0x1f5c0088007091e)) (q (w 0x2c40048d6f01c2 0x167c2978628800f 0x382c0d340158ae2 0x1a3410980150952) (w 0x4669800d02d6 0x29bc03f8b291b12 0x3840088d6f000e 0x243eb87d5009e)))) (q (q (q (w 0x784168811c800f 0x3620a8a848013 0x46a18501034d 0x560088007050e) (w 0x52056c41b004d 0x1c00686e3149e 0x2b4041801b00fa 0x1712006c0e70282)) (q (w 0x3fc0628139069a 0x1b8c06382a7151a 0x40420c878b082a 0x39c003800d02ee) (w 0xfda006c01b00fa 0x1d4a00ac3f50b62 0x2b6383864102b6 0x512058c0d10e41))) (q (q (w 0x202006c0e7001a 0x6044938497008a 0x5041ba80950226 0x1c53788d3028a) (w 0x20600680e7000a 0x20f437388250e11 0x190a05fc77700de 0x55431a8639104a)) (q (w 0x249c0008777017e 0xdd404a806f0302 0x1c53788d3028a 0x20400680e7000a) (w 0x2066a8822c801b 0x1fe431b81490ce1 0x363c9800c817f 0xb8c1ac832d0c01)))))) (q (q (q (q (q (w 0x1fc053850107ee 0x384371800100de 0x77c08e80bb00d6 0x1ac0708145000e) (w 0x4242ee40a7800e 0x29c38186790512 0x50400380010072 0xe6003806b01c2)) (q (w 0x1b8c01c80790289 0xe6003806b01c2 0x6ac5ca40a78206 0x9e2060c00701c2) (w 0x42b88a8b0766 0x440068623081e 0x6ac04440c58182 0xe400380c5019b))) (q (q (w 0x31601c8ceb014e 0xe4069cceb0181 0x31403f8145014e 0x31606989ac814f) (w 0x252069c1110b99 0x38406080d300da 0xe400380cc80db 0x33608782608183)) (q (w 0x12a4008823f0e41 0x3434a850102d6 0x19c06681690002 0x18a2069c00d135e) (w 0x1a3400880d304c6 0x344d78067019a 0x3042298001018a 0xe405380c500da)))) (q (q (q (w 0x3064be82e080cf 0x58c17082f90161 0x1a540d580010a02 0x340038bb90fd6) (w 0x1b44d780c50022 0x19c01c80a7018a 0x25a033c0390206 0x36fc003800d1772)) (q (w 0x19c003837501c2 0x1a423a40398072 0x24f2033c9370252 0x1a6070809d0f82) (w 0x1a4036c0bf0301 0x24dc23a800700ce 0x44403180f280d3 0x20343f54063882a))) (q (q (w 0x11ec20a856700c6 0x34003844d1772 0x105405f856680c7 0x1c03640a7800e) (w 0x29e053847880db 0x18e05380631861 0x1f5c3ea80931509 0x5540438907082a)) (q (w 0x1fac007817302de 0x21e5dc800d000e 0x24e3eb89270665 0x124049844d00d1) (w 0x21c088881f0f8a 0x2ec04e406380c6 0x1f540a0804f023a 0xe4031806d01c2))))) (q (q (w 0x38420a839480c7 0x21e159869480d3 0xe603180990071 0x187a031c0bb05c9) (w 0x4240bf409d8836 0xe61198038814f 0x15c464180950125 0x1b40a1804903c2)) (w 0x50400888a901c2 0x2e3400f80390236 0x498002 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(3,14429986849),(4,3914965619189395600860118747373623),(5,436899197003243549),(6,14429511713),(7,657604719695413264),(8,442401),(9,14362820694),(10,968382781603332211),(11,14563565622),(12,510089633387056468392789016623),(14,16174653495),(15,14429372526),(16,132504104542361),(18,1532061),(19,118761685377159),(20,8781690634858913194152),(22,136903291977842),(23,977346544041123872),(24,2474753587291223978450729214271520),(25,106115355795602),(26,65289115477105685801607303),(27,64987585093067266663325831),(28,14429929505),(29,118205419757615),(30,1121528813870317737),(31,132505916629165),(32,131954348826738),(33,136905372663886),(34,864771402401456192),(35,132506252443793),(36,8855450583508068687905),(38,589331095229431054184117051528),(41,15100780598),(42,1458299),(43,1085491219684516033),(44,123709823811729),(45,74961555204812684240101408),(46,65591900392890994256912524),(47,67707446821747901585686560),(48,16712081633),(49,116562393784435),(51,1013428127685771421),(52,123709487784081),(53,1008911880117485601),(54,8302003192861291577377),(56,6612357719400096767539256075337800),(58,7718420567),(59,5755821035899322810416),(61,14161666199),(64,15435980910),(67,927821796849270895),(68,968379483538202688),(69,74961665921324616019034144),(70,131948845064246),(71,74961665660066904733777952),(72,9187559530828378996889),(74,121510464962674),(75,67706930105748257946779681),(76,15101255825),(77,113257617449007),(78,1121517267923968114),(80,534852967607865303783185719431),(82,16107331696),(83,851265549442179127),(84,1035908187906162803),(85,14362001441),(86,8486511185785705512993),(88,1035930177064779831),(89,67078330368055),(91,8486430094597690875946),(92,8264979067332349779982),(95,7084252369418885275673),(96,968390482211733654),(101,9150575958591368527986),(104,126456320417847),(106,44131105699797613446176797),(108,132506252320925),(116,136903694753973),(117,61029405171737),(118,554644290208302825618465579055),(120,132506185056352),(123,65591900248762061748813964),(125,131956831371382),(126,6973567384881843363887),(129,1008924524568256608),(130,136903694106717),(131,136896848830553),(133,14315123814493904920648),(134,596759037696458597663236620344),(138,123707608768665),(139,136353804140654),(143,495422350444281894),(144,1080982120619196528),(145,1071984270166999217),(146,16040018038),(149,1121523315238363340),(150,127008090284239),(152,1121528812796493938),(153,1121528813870309583),(154,1121523315909517519),(157,1008924526581522528),(165,35737886392352),(171,7718420513),(176,292766414593589277),(178,91819019944070),(179,94018043199622),(180,98416089710726),(181,124804368777350),(182,132505379938449),(183,92918531571846),(184,95117554827398),(185,99515601338502),(189,16643940462),(195,1040455223410811022),(196,544988887400054809),(197,75263897376227174674268274),(199,1121528813870317683),(200,35738154827808),(203,123709823836305),(204,8855364950236042887197),(205,9150666050922531528751),(206,126457662619766),(207,1204347),(208,16643973235),(209,64878367432783),(211,136347630026807),(214,120959232548978),(216,134155184070813),(217,864774697177841687),(218,114905475416152),(219,11544125578),(220,35738154893360),(221,531455546046595094),(222,1121523315305160857),(223,16107126902),(224,1126002723126460554),(225,8781690634858913235151),(228,14362878139),(229,292766964819165209),(230,67077591982135),(231,8855306451825036828784),(232,103908211359776),(233,63229100089403),(234,531454995955236886),(235,292764215503167505),(236,8855139800492855271512),(237,1008911879848075288),(240,16643973175),(241,136899600736370),(244,549504033309335631),(247,63229301448791),(248,355810761995796494),(251,1035945575865385024),(253,16175079640),(254,63229099958319),(255,67078330392679),(258,64878568890427),(259,302093037066712476841127903264),(260,684614767687770141),(262,549505682576826415),(263,549505682912428097),(264,102816350888050),(265,102266662445202),(266,1121528261228503154),(267,98968060182643),(268,16845856882),(269,1125997770021953587),(273,67078129066031),(274,67078129016879),(275,136347630067822),(276,67077927690343),(278,7919788142),(279,136352327991353),(280,1753174),(281,1761403),(282,4058765613814977445902),(283,113257617252406),(284,67077927714871),(286,544983388365709337),(287,136349173604407),(288,131949315096686),(291,1080990361922764822),(296,9224493551373786759282),(300,74962256262154478055981153),(302,1099003118413635752),(303,1121515068901146738),(305,4501523526770110160943),(307,436897547668365329),(308,8486186869434104823887),(309,995357646566055968),(311,67078129016911),(312,67077927714903),(314,126452025442351),(315,12483215470),(319,1080947480969535511),(322,1085497266461343889),(325,1035941172181123119),(326,8781663610511900139662),(327,1085498914386649202),(330,113257885909039),(335,75264487744112722690883698),(341,131953878491194),(342,106113409359983),(344,9150233614644433772576),(347,79172287078433),(349,7933032283139367420014),(354,1121523315909525618),(356,842271545871089778),(359,75263565240243411313950865),(364,1859699),(371,53332220182560),(373,53332488683552),(374,14362271850),(379,72543703606147162779549811),(381,2056306),(383,1013428677844254834),(386,16712114290),(387,1126036812147949749),(395,545000433883217976),(413,1071970524056371338),(423,15100747921),(427,495439944778039310),(438,8154438276061863305367),(442,1008911879848984609),(443,1099010263091732652),(451,1116998271174115361),(460,4464630027627574779929),(470,123709622419609),(474,134704335839346),(475,53332488618016),(492,8781645588966497951942),(497,531472590289027094),(498,69823841881953629843873906),(514,126454307151900),(528,1126003273486450860),(532,136903761952921),(534,75264524642103368145567896),(535,4169428079254035619857),(536,10201554968),(538,131956496572530),(539,436899196600541213),(540,126452091969575),(555,436899197137412125),(556,510089329938044392780948045871),(563,124259244089458),(565,1121495274805854322),(576,9224493557421235150962),(579,1884387),(580,9224471039423031181426),(581,102262836715574),(586,927824546031067274),(587,7932942210597533524001),(592,106115422896282),(596,136904365719666),(601,119307481538614),(603,16711950543),(608,136905036890226),(616,134152969150578),(619,16711950481),(620,136903963148402),(623,116010960453811),(627,4058639516323945988113),(638,1121528814205984994),(648,118211392774289),(650,544988887400505376),(651,1949810),(652,436899197002973213),(665,508950743660183566),(666,74962256293718162583183475),(670,74962255807240881402404896),(678,12550750365),(680,118211795632242),(683,968387729405567091),(688,106115422896300),(703,1121523315305357481),(704,118761685409906),(705,842257801975742578),(708,1013428676367589528),(710,9224335906142623694962),(715,136904365981810),(717,1007731),(718,136904768684146),(721,436896997979717657),(723,9224214303453918412915),(726,12550815901),(727,136903694557298),(729,5608364176900025147424),(731,105561371451425),(733,102815948423283),(739,136903963025522),(745,113809789468807),(746,1121523864255864985),(748,118211392782471),(749,72542633375179229123436558),(752,14430101639),(756,9187496483181502464114),(759,16175128690),(760,508942496047685664),(763,71939572733228475556675718),(769,111611974221965),(770,3187015),(773,1035908187906162790),(775,126458870554720),(776,9187564043223227007144),(779,702641815480746012),(783,136903963377778),(784,16711950544),(785,968391028141899890),(788,80273610948714),(792,1121520016770416754),(806,684627416971264024),(815,16175079577),(834,508942495779250208),(837,842253403660337206),(838,837749804301860922),(839,1116998822540845208),(842,927821796849270862),(843,3800470679781707800623),(847,1080987069696835665),(850,544988886527582225),(852,3948067152569081397327),(853,15503843442),(855,16779190479),(866,1007670),(869,13825335350),(881,1008911880117420065),(912,8188248174),(915,1116998823077904536),(921,909419),(922,16175079631),(940,8264979100320383057952),(954,436899197539844125),(955,1080969473349263407),(957,14832836817),(958,436897547668422673),(968,869298093518168209),(970,16174211127),(971,8855365002463449587776),(973,116562259992721),(975,15033393248),(976,126451823632439),(977,4464621008333423632416),(978,1080949679992873053),(979,10268819591),(982,12483256427),(984,968391031765778567),(987,16644751479),(988,16644882551),(993,4464621029226292305958),(997,123709286916303),(999,869297544836251801),(1001,132506252411087),(1002,14429659278),(1003,14429667481),(1004,517963990832963654),(1012,65289816381322892860866696),(1013,864771402066083904),(1015,117658080182418),(1017,15101264079),(1020,702645114417717281),(1021,15101190297),(1023,15101305032),(1024,137453719003309),(1026,12953542813),(1030,44131105699797613446176793),(1033,117660630048832),(1034,80273610948662),(1036,1117015867252219958),(1040,13893066891),(1043,463919145969901590),(1047,12550611091),(1050,1949883),(1054,864771402401169472),(1056,102814740168794),(1059,136352327721024),(1060,136354475204704),(1068,8301989706254349369408),(1069,1116998268892332096),(1073,10469990428),(1075,16174817453),(1076,1523835),(1078,927847083804196911),(1087,1966191),(1088,549504033309073455),(1089,123152752181295),(1090,15033294944),(1091,1040445877024571527),(1092,15101264077),(1099,9224493565118152016072),(1108,10335953035),(1112,963854992854368390),(1113,1116998267818156087),(1118,16643973226),(1128,4169446095851635728398),(1130,463901001410535438),(1134,8781582536372087013514),(1135,75264635291046463315312792),(1139,137453718962293),(1149,14429937811),(1155,118207634554904),(1167,1013428127551529110),(1168,1884271),(1171,132506252443863),(1174,136903694753961),(1181,1040455773166624934),(1188,1035913683047768091),(1191,74960263297668294092652576),(1201,508960090113040416),(1205,544988887064903712),(1215,16107135088),(1237,1071971074416623761),(1238,13892763793),(1240,71939572746743123132670154),(1242,12953518237),(1248,72844901764127625510502540),(1249,113809789468811),(1252,98968060395688),(1259,1035907082286850064),(1265,75264635363109005894017224),(1266,1121520017039089872),(1270,9187550532427432263849),(1288,1228939),(1289,4169256924873861890073),(1290,4501442453732627988506),(1295,1126002723327918234),(1300,98967590600758),(1301,16779190503),(1302,13892796561),(1304,1071971074416672966),(1305,16779108559),(1310,106114483200145),(1317,806210858115325990),(1319,118210050629785),(1335,14429593735),(1343,119311374639250),(1349,118761685926041),(1350,14832697501),(1363,132504104698001),(1367,102814740168758),(1373,123709823770769),(1374,15436726383),(1375,1949819),(1379,1040450275608019079),(1387,106114214731921),(1390,132504104665233),(1391,127008090284167),(1392,508960090381475872),(1394,13825433678),(1395,136903762043084),(1398,136902151110809),(1400,75264192600716640591208649),(1404,106115020071065),(1407,12550643862),(1408,869298643206905910),(1410,864793943195304000),(1413,1044962122311327951),(1415,1121528264047395029),(1417,136905641001160),(1428,106115422691473),(1433,481935743771074586),(1440,130855776862347),(1443,103916332540050),(1444,1121523863517593781),(1447,1022375945392742442),(1448,869296444452053046),(1458,1040455773166624902),(1462,9224471038323385139356),(1478,131955220668463),(1486,13892796551),(1495,837768498281513018),(1500,14429692051),(1501,8486466157489234174016),(1503,1071983720074371111),(1507,121510397894802),(1509,1008891537675518010),(1512,9150287705671201398812),(1513,1116976276981891161),(1517,846763051541749900),(1524,16175194339),(1525,137451571470475),(1531,106115422896298),(1534,9187577554575019221164),(1546,1117015867252736089),(1552,132506252288153),(1556,1080977166776803382),(1560,123709488234700),(1561,7600923328665922953231),(1565,10268844167),(1574,481939042305957930),(1601,136904298914000),(1602,810742502202212376),(1604,98967590600810),(1606,927840490828922958),(1607,1035941169227751463),(1609,15435948079),(1612,16712081601),(1618,136905372475561),(1624,1121528813870399656),(1625,12483256435),(1627,517946396499173398),(1628,102258205646891),(1631,517946396499173414),(1632,8264843986837359870045),(1634,1008905284121591904),(1639,1035926881885814886),(1641,13825335343),(1646,102816283836554),(1651,113812004118673),(1652,10537345171),(1653,10537279627),(1654,137451907014813),(1680,15436791927),(1681,4169401059855294529565),(1683,1121530463137374361),(1690,707150363447312490),(1695,12885909568),(1699,864776896872423488),(1701,1085498367650832557),(1704,15436013683),(1705,355820107844632593),(1712,1126034063368921269),(1713,16644006008),(1714,15436046438),(1717,12483256374),(1718,1080966172666880043),(1719,12953493657),(1726,9150512885652569923662),(1727,9150422813660022513722),(1732,12953428113),(1733,136902151053457),(1741,869295894763380881),(1748,4501487472134567878682),(1756,1008911879848673313),(1757,102265051594898),(1763,544971292731113504),(1777,1080987065535692849),(1783,123157785567328),(1784,3948017612972643278877),(1792,7084391982655930638369),(1793,102814740168732),(1794,1080966725309087856),(1797,837749804301860987),(1799,7674750842310646415500),(1803,842257802512646278),(1808,1008885488482263073),(1823,13892788359),(1829,15436013658),(1832,657605269786771562),(1834,707145415577878634),(1836,15436013674)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568379 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x5c40aa87d51909 0x3c042817302de 0x1c01c88fb0fd6 0x153424b400f801a) (w 0x1fac0b3800f00d2 0x23ec00680070092 0x113c24b40498072 0x1fac0078069008e)) (q (w 0xe447d800d000e 0x19c618400f8092 0x504070806d01b2 0x124007811b1152) (w 0x2034483400f8072 0x20843f58aff19ce 0x1c01c88fb001e 0x1a406a4047801a))) (q (q (w 0x1fac02384970c2e 0x34003800f1042 0x502007c03911f6 0x1b8c070813b1c02) (w 0xe4006800700d6 0x564044400d801e 0x293c0ed83750206 0x1c01c800f001a)) (q (w 0x23ec0b3854c800f 0x366758aff01ce 0x1c8411f8d8b0011 0x2ee451e8815001f) (w 0xaea01cca6f19d6 0xab40b58b650f42 0x2540654047902a 0xe41674049845a)))) (q (q (q (w 0xab4070804910d2 0x29bc5dc868d008e 0x24167403999d6 0x2054070823f1b16) (w 0xe46758a6f1772 0x382c0074009947a 0x240a089ad010e 0x2ee46758815147a)) (q (w 0x90c0dd400994de 0x33c4838183001f 0x40a287a10c16 0x1a3440a807f16ca) (w 0x17a201cca6f02d6 0x15c404a817302de 0x1c840b58815047e 0x240448039010e))) (q (q (w 0x29bc5dc8ceb1c16 0xb8c1fa400d801a 0x1e5c4b1835707f2 0x220400387030dfa) (w 0x1c0e44039814a 0x3952023c5b710d2 0x18a2024c14101b6 0x30ec0248111021e)) (q (w 0x38840a9867d0093 0x19e23187091b72 0x1da2034c0231ca1 0x1e6c0b6872b03d2) (w 0xa8456b8c8880db 0x3222043c067053a 0x21c3c8806515f2 0x1a407b406580ce))))) (q (q (q (q (w 0xd469a4069935a 0x7a439540359b36 0x4e401a877b00d2 0x7e40638769025e) (w 0x11c6cd82c71912 0x21c3c8800705da 0x17201ac06500ce 0x13c314405d8ef6)) (q (w 0x1740da809f0142 0x1940978139087e 0x2ac12b876d07fe 0x93464481ed000e) (w 0x19c0438791006a 0x3e403680a280bb 0x32240f6805d0192 0xbb40238035049a))) (q (q (w 0x19c0438791000e 0x30c5ed403580ca 0xd60438065006a 0x3ac02ec2ed0e41) (w 0xd43308007008e 0xd415b8720806b 0xd600382ed008e 0x1c1768047037d)) (q (w 0x50c0a2804b1382 0x544321806700f2 0xd433e814d0cc2 0x466981cc8097) (w 0x12c31480db135a 0x1b7c02380ab1876 0x190c0a68661000e 0xd601a867d02a2)))) (q (q (q (w 0xa144d680f50099 0x334c0fc8add0722 0x11e276800110fe 0x1d242228035076d) (w 0x1c8459488688097 0x242023c049008e 0x1e5417688bd125a 0xbac36f83f9008e)) (q (w 0x1d24024867d088a 0x746444047806a 0x1da401086df1ade 0x190c01a82e706fe) (w 0x1df43954049808e 0x24b41158c88809b 0x18a2032c2cb0b26 0x2b1c027c04f0176))) (q (q (w 0x1f540708a8b0fae 0xb2c0e2806480cf 0x1db4032c25715da 0xfe4033873b07fe) (w 0x13a024c0491242 0x1f5454587d7004e 0x1943b683ff0e76 0x124390402787f2)) (q (w 0x19f2024c26510d2 0x1bd40a081130096 0x1cac1bd80df0092 0x12e02386431c7e) (w 0x20bc31488210099 0x12437a80270096 0x9e0238643006a 0xbb445e841b00cd)))))) (q (q (q (q (q (w 0x21a2013c0271cb2 0x1c84023c2330392 0x70c16c83e48093 0x122025c12d081a) (w 0x12c72c80011926 0x326443f404980ba 0x492024cabf0092 0x11c02485071cb2)) (q (w 0x12e3ca86de8093 0x86467685190cf9 0xd43a486df0ae2 0x1cac025876906f2) (w 0x4141db404d8092 0xde402686f5005e 0xd42b8804b0ed2 0x1c84024872b0dbe))) (q (q (w 0x11c000804919a6 0x32dc27685168093 0x1db412488bd0e42 0x1b7c01386610092) (w 0x1bd4402867c8097 0x99c395404b8096 0x190c08886290bc2 0x1cec5dc800d0282)) (q (w 0x11c02580cf01ae 0x1db420486df0cfa 0x12e01386610092 0x102401a87750e91) (w 0x198402580490eda 0x7740864027804e 0x83c1b9814b09da 0xd4103876905ce)))) (q (q (q (w 0x166c2b880270e12 0x12e03a82308093 0x1a5c0ea82030435 0x11c69f404d8306) (w 0x1c1a02ec721009f 0x18140854065904e 0xb9c3ec830b00e2 0x854166406785d6)) (q (w 0x9c411840698546 0x1c627b86de80db 0x21e37084f10db9 0x1704044c2830321) (w 0x2b8428a87308123 0x27e69087208127 0x24ea050c1cd0155 0xf6451840a382ca))) (q (q (w 0x30e5c680308177 0xffc062c12d0025 0xaac39040c787f2 0x23604686d28193) (w 0x24e28a80930ee1 0x1c82038c0710db9 0x9c400940cd8f72 0x27604a809c81a7)) (q (w 0x1bea06ac41715e1 0x122c11340b38166 0x28e0b580a281b3 0x36e12b8b010595) (w 0x2212050c0070141 0x1d5201ac733006a 0x8a436e4027804e 0x38e13786ea81bb))))) (q (q (q (q (w 0x3ea043c0870e41 0xd8c4d840eb90d2 0x1f4c23b80bb051a 0x15e1c6850500ae) (w 0x33c16580a70281 0x82c65f81d50476 0x165c05e8032814f 0x39405140bb8952)) (q (w 0xf941e28b4107ee 0x4b417e85e116ca 0x3f416640a38a0e 0x47c03781dd0286) (w 0x4a05ec1af046a 0x3442bb85710146 0x1c8439980268147 0x312051c8690146))) (q (q (w 0x21a062c0170ade 0x36c32840879ad6 0x2064200866d13da 0x4c1d5806708ae) (w 0xd4400b82d9025a 0x124c36c86cd0db6 0x141c28b80db8a0e 0x2ea043c6d7010e)) (q (w 0x35443dc80ef890e 0x141c062851681e7 0x1c82043c08701e6 0x145a038cd6b00e2) (w 0x14146b5802701ba 0x36a06ec0a3010e 0x28c06e86d7018a 0x28c04385050a2e)))) (q (q (q (w 0x28e0c18948810f 0x352c308824f1691 0x38a06dcca50972 0x413185710b36) (w 0x376043859b004e 0x73c07089b51b75 0x32c12c40e3814a 0x94c06540e381c6)) (q (w 0x1341f140f3936a 0x1a7c56b8d7c809b 0x3cc33985190332 0xbec4008723191a) (w 0x2f4c6918bd081eb 0x2404240f78d1e 0x1f5401b8a111b76 0xcc2a880f701c2))) (q (q (w 0x3d44b183f90b02 0xbec04a880101c6 0xde404740098082 0x3d42c680f30f4a) (w 0x4c049843f1002 0xce02082fb0012 0x3bc24e806917f9 0xbec2f380bb060a)) (q (w 0xdc0438032806f 0x1cc05c403381ba 0x1a60008de30c7e 0x1c9c347828301d9) (w 0x1a46c48cc515ae 0x1bc46f787250002 0x37402080370066 0x2f2019c087004e))))))) (q (q (q (q (q (q (w 0x2ebc66780010306 0x7600e80211ade 0x36a2010cd7f0eb1 0x84020c0bd0146) (w 0x32c00087270506 0x7464c8095035a 0x102010c2fb1456 0x4393808b0506)) (q (w 0xbac21f81ad0196 0x21a400e8021182a 0x28ac55e8c99004e 0x140c06d401d85f6) (w 0xcc00e80f08043 0xeda00ec0dd010e 0x1c82019c963020e 0x62020cd6b011a))) (q (q (w 0x18cc166800103ce 0x15fc5148d890546 0x1046a881a101d2 0x5c01386cd0dc2) (w 0x194435286328033 0x26d41528b51154e 0x1b5c19684370cda 0x6464c88670dca)) (q (w 0x9c36986d90d9a 0x4a00cc087003a 0xdc372896b0012 0x32a004c6d91852) (w 0xa945a88aa700b6 0xcb421b866d136a 0x1b3464c88670dae 0x2401386d30db2)))) (q (q (q (w 0x26043801d0032 0x663a783990cb5 0x165a00ec2e90479 0x2c2020c4a909be) (w 0xbdc318405b90d2 0x320c209809908ea 0x21e06880ea80d3 0x672045c41305fd)) (q (w 0x344004886900ae 0x1c0554057810e 0x427d8276810f 0x240438577004e) (w 0x12fc5898592811b 0x95c2ea8429011f 0x21c2bb82768127 0x2ae00387ee8147))) (q (q (w 0x2604680110011 0x640538bbf0fb1 0x14d41fc82310166 0x1fec25b87350fe6) (w 0x11c355857105b2 0x6600480570a0e 0x6202bc1cd0461 0x25449340198146)) (q (w 0x28e43481a6811b 0x24e04984271111 0x15a053c8690471 0x21a400c80a70116) (w 0x21fc00cc0090146 0x2053c0090e6a 0x6600c80a719a6 0x1fcc36b8df10da5))))) (q (q (q (q (w 0x19b42598475087e 0x1c2053c6df00a6 0x1b5a038c0190f72 0x1a41b982310d52) (w 0x2425b86210da6 0x6436f80710dba 0x7c2034c0711932 0x26431981e700e6)) (q (w 0x1b4c36b82370f6e 0x1a400086ab1972 0x6436680a70dc2 0x29c28b40718012) (w 0x6436680710a06 0x28a2038c0690012 0x15fc04980e90b12 0x8401b80530966))) (q (q (w 0x2400c806900e2 0x661c889aa8013 0x86214808f0b29 0xde2b88cb3037d) (w 0x12a4020821d060d 0x1a601b804185f6 0x1c606487ad0de9 0x121c162841300ad)) (q (w 0x4d4045408f80d2 0x40f2894e8117 0x24e00486e70dee 0x4b2053c8690445) (w 0x9ac26c40b187ca 0x1bac059c5f10506 0x15dc11882510162 0x24c0348487014e)))) (q (q (q (w 0x24373803705f6 0x24e37880010dee 0x4b416f83e50385 0x1bea053c5070256) (w 0xdc43487a3011e 0x1bdc00486e70556 0x1c2047c0930002 0x1c604780870aee)) (q (w 0x23e43481e1037d 0xce37e87970065 0x1a424380370d55 0x97c1184093811e) (w 0x1d2a017c577005e 0x1da46b6872d189a 0x1c4049802f0446 0x1a423e803710d2))) (q (q (w 0x21fc0508001011e 0x894384402f90d2 0x308420f8858806f 0x145a034c50b03f6) (w 0x31c3b688b30092 0x13ec66988830eda 0x2405184ed1926 0x141400c40718002)) (q (w 0x28c39a8cd28033 0x1c601780710002 0x64c0108ae70859 0x32c409184e3007a) (w 0x12e428184a509fa 0x8c409981308043 0x8416c87210aee 0x1c4434802f00b6)))))) (q (q (q (q (q (w 0xb64010403d9242 0x145c01e802f00e2 0xbe017803d0a06 0xa7a01ec0670dad) (w 0x74c366405b80f6 0x19e01786dd0dbe 0x1c6037807f0bb5 0xbc36e84ff0199)) (q (w 0x4a047c8690002 0x5c062812d007a 0x31c36d849306a2 0x145c01786e5011e) (w 0x23c283802f0db2 0x1b7c27d8204807b 0x24e000802f0d9a 0x102c04180b116c9))) (q (q (w 0x15a4009812d030e 0x24c01e808f0aca 0xbc008802f0dca 0xf65a383068027) (w 0x34a044c08909b1 0x2f1c30f409389ea 0x247c4f140a194fe 0x121c2cb848900f6)) (q (w 0x28e18282fb086a 0x121c03380410025 0xf601e82128083 0xbec01e80a10059) (w 0xb201ec013014e 0x4fa016c07b016a 0xf40f1802d00e2 0x1b8436f8881018a)))) (q (q (q (w 0xbc00486cf0d9a 0x4020801310d2 0x10c00b8516805b 0xbc009850506a2) (w 0x7940b04013805a 0x352016c0530cda 0xbc36c403d897e 0x18cc00680768083)) (q (w 0x1b345c68cb909ce 0x4c00081e50da6 0xbc37080090d9e 0xbc370848b0126) (w 0x1b3a006c0410002 0x2b82020c02f0012 0x35ac01840439a8e 0x2e340178c290dca))) (q (q (w 0xc600080410026 0x4c01780b30da5 0xc40008041001a 0xbc36c802f0dc2) (w 0x1b3c01686cc801b 0x4006802f0012 0x1952004c02f0dc2 0x22006c7f9017e)) (q (w 0x362004c02f0022 0xbc365402d805e 0x63a016c02d0026 0x19c004802f002e) (w 0x140c28b802d805a 0x22018c009011e 0x4c018802d0262 0xbc0098236805b))))) (q (q (q (q (w 0x34845a780208083 0xb436f8cb90082 0xc400486d70002 0x2601780130da6) (w 0x22009c0a10b2d 0x20d4004402d84ca 0xc614b8008805f 0x22020c2c90011)) (q (w 0x9cc00440538236 0x1c6089800880cf 0x2203bc1190011 0x9f4004408f84f6) (w 0x2862d480088127 0x22053c29b0011 0xa4c00440b58502 0x2ee10880088173))) (q (q (w 0x2205ec2990011 0x1a2c00440bf905e 0x31e3e78008818b 0x22064c8410011) (w 0x337400440cb955e 0x34e5f5800881a3 0x22016c02d1795 0x23ec00440d5960a)) (q (w 0x36e1bb800881b3 0x2206ecbf70011 0x385c00440e389a2 0x3ae701800881d3) (w 0x22076ce050011 0x70400440ef99da 0x3ce2c1800881e3 0x2207ac54d0011)))) (q (q (q (w 0xa3c00440f78842 0x3f62d3800881f3 0x2207fc5ad0011 0x97400441018b76) (w 0x4160d880088207 0x22083c4a10011 0x724004403f807e 0x43650f80088217)) (q (w 0x22012c0250011 0x1584004410f9c02 0x44e67380088223 0x2208cc8210011) (w 0x4840044115822a 0x2609d80088237 0x4760cc89630ce5 0x166c119819f0025))) (q (q (w 0xfc45878062823f 0x43e087802c80c7 0x218a00ec01d0861 0xa0c04941218412) (w 0x48e0d187008127 0x284080810d1391 0x3582080c0a1016a 0x5e405081110442)) (q (w 0x4460f78230821b 0x24ec58581950051 0x88c37040298a0e 0xc60188306824f) (w 0x4a60a184950281 0x1e60a1807901d1 0x1a54005837901d9 0x14c06480d501d6)))))))) (q (q (q (q (q (q (q (w 0x3640048a6f00f2 0x1bf402187028013 0x1b5a021c0011102 0x1b4c36c866d1a46) (w 0x72a021c0430ae2 0x198c37082170126 0xc402180a50e16 0x2411840438142)) (q (w 0x24e18180148013 0x3940a3806f0071 0x3b4509864c8073 0x1dc02980cb01aa) (w 0x1974509870280df 0x7643ab40a5823a 0x18c1fc84b3014a 0x402037c06f01ce))) (q (q (w 0x51c0de808500a2 0x166c02180e10836 0x342021c2310012 0x10c0018005042e) (w 0x3aa021c0a10062 0xb406480d50016 0xc0c07380148017 0x170a00ac0770016)) (q (w 0x2bc09b8897069a 0x3fc0538a8d042e 0x8c401e80150086 0xc416c80090d3e) (w 0xe407e40158142 0x106c031402d9aa2 0xb4005806f01ce 0x8c405b81a501ea)))) (q (q (q (w 0x5434f87770142 0x1d4000859b0012 0x85c0bc81b68013 0x1c2a005c0f101fa) (w 0x5c0964015808a 0x8b42b785710462 0xcea004c0810012 0x39c2ab40178bca)) (q (w 0x2643f8008805b 0x5ec004803502ae 0x3c32b400990fe 0x84040400f991e) (w 0xd60bd800905b2 0xe616c8b650101 0x24a00bc02b002d 0x2372015c0e700ee))) (q (q (w 0x141444383010706 0x46698034807b 0xb645b28c928087 0x11602180350002) (w 0x22cc3b683ff0091 0x324c44186df0042 0x24022823105b2 0x2e74000803509f6)) (q (w 0x14c31440218086 0xf4649404580ee 0x8402980450106 0x401a84fb0086) (w 0x14407e40098012 0xdd467480968043 0x50c011807f0dc6 0x41a011c1190282))))) (q (q (q (q (w 0xd6004810d042e 0xd401ec503005d 0x354404d8000806b 0x44406c80350087) (w 0x24013800119a6 0x11603e8142806b 0x240b4816701b9 0x12601a807700a6)) (q (w 0x12401a802b0085 0x9a01ac0090216 0x35442cd8043844a 0x176400082d916ca) (w 0x2a2024c009006a 0xb64014807700a6 0xb601a8049005a 0x8c400081fd004d))) (q (q (w 0x2a004c009005a 0x354c31940218042 0x8b42b886cf0da6 0x3f40d2800119a6) (w 0x22c400480990142 0x2406c806c8013 0x260008cd30b36 0xb640148c930071)) (q (w 0x18a2016c0090002 0xb40254035844a 0x190c0eb86de805b 0xb427d87090cc2) (w 0x260048a2d0002 0x4a404180170ba5 0x11400280030016 0x15bc14a40038012)))) (q (q (q (w 0x5042cd80e10462 0xd2004c0030002 0x15bc2cd80090232 0x50407080df0462) (w 0xe0008003017e 0x50c07280a10041 0xe001810b0282 0x15c4118802b0195)) (q (w 0x1c84004c56f1aa2 0x466980030b36 0x9d40508a328017 0x242cd80010016) (w 0x1a1408d40038006 0x237c08185e88013 0x2005c3050316 0xca00bc0030012))) (q (q (w 0x86001811b000e 0x17bc38385750245 0x1bf400187090042 0x211c11980368043) (w 0x1c0c36780010042 0x19542d187028043 0x2ac00280f28057 0x1ac1ba80711152)) (q (w 0x17bc03240058006 0xc002802b0f2e 0x8c420081b30dfa 0x8632a87030042) (w 0xae3bb8c3311a9 0x22a41b98c330a65 0x3543f589e5065a 0x142456f80950e02)))))) (q (q (q (q (q (w 0x179c37e80010e16 0x104c2c0870905f6 0xb600181310006 0x30cc1be88d10e01) (w 0x108c3ff80590c6e 0x1c2437e8435058a 0xbec2f385090e16 0x132019c0010006)) (q (w 0xcc2f787071776 0xb411888130366 0x437e800305f6 0x50a010c0210d9e) (w 0x172016c01501aa 0x84423800110da 0xc00380088043 0x2611780010042))) (q (q (w 0xbec18280950121 0xc08d81e5000e 0xd601080338002 0x96c0ba81d101b5) (w 0xc14018800b0476 0x14001802105f6 0x260048035806a 0x1edc00286850481)) (q (w 0x2e3401a822f0012 0x4c2002c0210002 0xfe413440098006 0x165c12d83a70b5e) (w 0x3e45f482310016 0x17bc00482fb0bce 0x3a005c0050006 0x2c32b86d301ae)))) (q (q (q (w 0x2469082310002 0x1400185ef0042 0x2e01e80048013 0x466987b9003d) (w 0x2e004800b001f 0x35946b1801d15c9 0xc2f78721003b 0x67200fc00119a6)) (q (w 0x1edc00f86c50bde 0x14004800b0462 0x9fc12340058006 0x16cc39040098446) (w 0x15dc3ff84d90506 0xcc16282310846 0x179c000850919a6 0x14010800305f6))) (q (q (w 0x135c012800c8017 0x222005c00b000a 0xc16284230ffe 0x437081e50022) (w 0x179c01085090016 0x18400182fb000a 0x284c2184005800a 0x334c390800b92fe)) (q (w 0x343628126801b 0x8400080170f6e 0x1c82006c005045e 0x334c01080250242) (w 0x3400387b70002 0x14007400d800a 0x3e00680030bde 0x8c4390801d0d89))))) (q (q (q (q (w 0x1ee40008cd3001e 0x1400680030bde 0x11140828404800b 0x1aac002400d887e) (w 0x1ec45b6400f8006 0x35403380a30026 0x1ec41e814700e2 0x12a42cb850501c6)) (q (w 0xd4417d802f060a 0x1400784870006 0x270c2e980e8802f 0x183c0068a150212) (w 0x28c08d88811c96 0xe9c03d8013023e 0x4182859701c6 0xc17d86af090e))) (q (q (w 0x360078005002e 0x1c3c385804f03fd 0x5e0078707001a 0x1400b85050a2d) (w 0xec08d40178006 0x2200ec0030002 0x400e82310016 0x3c00687b9045e)) (q (w 0x14140174009802e 0x2600480050017 0x324c00486c50e41 0x3c00687b90002) (w 0x8c038806a8013 0xe3c1b68144801b 0x1fe403f8a2d1576 0x3400b80250fe6)))) (q (q (q (w 0x1362002c0050012 0x752004c003012a 0x11c002400d8406 0x141c05c8008801f) (w 0x2600182fb0bce 0x15a00bc07311a1 0x1401384fb0012 0x2db2004c00f0002)) (q (w 0xbec24080b9060a 0x7600182fb01de 0x27c0048487000a 0x9c27d800f0012) (w 0x12004c001000a 0x240f080010086 0xc0454009801e 0xbec2f384ed00ae))) (q (q (w 0x1f2c04a401f8006 0x104c641848108ea 0x121c04f800305f6 0xbec2f384ed003e) (w 0x4942f3401f8006 0x7c0f0800305f6 0x179c0468508803f 0x12010c00305f6)) (q (w 0x7c00440278216 0x30a41db4009801e 0x11142f385ef0a0e 0x3bc33686d90dae) (w 0x1b92007c00305f6 0x3c243801d0312 0x19b432886d7088a 0x1b6400182fb01de))))))) (q (q (q (q (q (w 0x140858009000a 0x18cc1b98016801f 0x1b5c04a819708ee 0x1b7c2f786e10002) (w 0x3c17d8a330da6 0x1408580090006 0x5c010800e802f 0xd442f080c4801f)) (q (w 0x42c00480d9001e 0x1c0134005800a 0x16c04e4005800a 0x165c05d80130836) (w 0x1e00280030952 0x109c1624009890e 0x12007c0050006 0x2cc5724017822a))) (q (q (w 0x145c283879f12fe 0x17bc02780030002 0x14f4362401d8006 0x17bc00e804f0002) (w 0x10a42ce401d8006 0x4c260849d0692 0x11ac04e85c7017a 0xc469380e30a0e)) (q (w 0x1417d83050bce 0x2c4014401f8006 0x21fc00e885a8043 0x30a40614027803e) (w 0x88c0f088490dca 0x38408d86230042 0x7400280030002 0x740138117003e)))) (q (q (q (w 0xc2f7801f10fe 0x8c71f810e803b 0x30ec0878078803f 0x7405f80250dc6) (w 0x26004801d800a 0x86367802b0e0d 0x1c1c387820d0e15 0x292c3624023809e)) (q (w 0x9e02a8d630872 0x243dc802301f6 0x4a004c01d0002 0x330459940138006) (w 0x14c06486290d2a 0x30ec01280790212 0x383a011c005017e 0x17dc18481710c06))) (q (q (w 0x141400c83910232 0x8c03f85110226 0x740028c3b017e 0x38c00940198012) (w 0x240018131060a 0x17a009c01d090e 0x8e00c87031a8e 0x3dc27183b50181)) (q (w 0x2db404a803f0b86 0x119c01182b10506 0x1400182fb01c2 0x4c24380010032) (w 0x8e0128009003a 0x9c38184590e0d 0x6400980230462 0xa2a011c001003a))))) (q (q (q (q (w 0x4c01180010f72 0x26004800b003a 0x33c028800d0169 0x60c0a081290286) (w 0x4400f857300e2 0x2405686e3010e 0xbec000801d0032 0x1422004c0050006)) (q (w 0xbec00785e700c2 0x1a4010400b8006 0x143fd834f0002 0x543d3400d8012) (w 0xbfa007c0bf005a 0x4e0028003082a 0xa546b18dc70d89 0x42f78777001e))) (q (q (w 0xd3c00987b70006 0x2400287fb0016 0x9c32f819a802b 0x2c009801503ee) (w 0x1400480010ff6 0x59c020808e8027 0x239a00ac00305f6 0xfe41d683170896)) (q (w 0x37c0a2801b0fd2 0x6e414180d3002a 0x10d40078777048a 0xc17d80010bde) (w 0x440438577017e 0x1400b834f0026 0x1f0c320400f8012 0x4632289d70c72)))) (q (q (w 0x19fc33d842f0ce5 0x21c0088087029e 0x3c0068005069e 0x2c00b83870002) (w 0x2432f80130012 0x1400487fb000a 0xb2c40080c68003 0x2e4002800305f6)) (q (w 0x42c00180950002 0x1c06640058002 0x13c27682fb0d5e 0xbc00286ab090e) (w 0x82b90006 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h79 h80 h87 h91 h95 h97 h109 h111 h114 h117 h123 h126 h128 h184
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3434 u209 209)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2568379 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1234,Z2230,Z3488⟩,⟨(R u79 Z341 79),(R Z1499 u95 95),Z2511,Z3958⟩,⟨(R Z613 u80 80),Z1791,(R u63 Z2826 63),(R Z4069 u109 109)⟩,⟨Z934,Z2039,(R Z3093 u188 188),Z934⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1323 82),Z2265,Z3817⟩,⟨(R Z404 u80 80),Z1540,Z2632,Z4000⟩,⟨Z674,(R u98 Z1840 98),(R Z2907 u128 128),Z4103⟩,⟨(R u82 Z1012 82),Z2059,(R u63 Z3138 63),(R u82 Z1012 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1399,Z2330,Z3912⟩,⟨Z472,(R Z1630 u160 160),Z2682,(R Z4026 u87 87)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u98 Z1938 98),(R Z2960 u123 123),Z4122⟩,⟨(R u82 Z1107 82),Z2117,(R (R u126 Z3226 126) u128 128),(R u82 Z1107 82)⟩⟩,⟨⟨Z281,(R Z1444 u91 91),(R u63 Z2399 63),(R Z3935 u117 117)⟩,⟨(R u79 Z545 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2779 u62 62),(R Z4046 u91 91)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1994,(R u126 Z3010 126),(R Z4153 u117 117)⟩,⟨Z1187,(R Z2195 u171 171),(R u63 Z3246 63),Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1247,Z2242,Z3602⟩,⟨Z362,Z1503,(R (R (R Z2539 u97 97) u114 114) u117 117),(R Z3983 u91 91)⟩,⟨Z618,(R Z1796 u97 97),(R (R Z2855 u87 87) u117 117),(R Z4074 u117 117)⟩,⟨(R (R Z964 u87 87) u91 91),Z2043,Z3112,(R (R Z964 u87 87) u91 91)⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1331 82),Z2269,Z3866⟩,⟨(R u1 Z426 1),(R u126 Z1546 126),(R Z2644 u123 123),Z4010⟩,⟨Z706,Z1854,Z2912,Z4108⟩,⟨Z1027,Z2065,(R u127 (R u126 Z3154 126) 127),Z1027⟩⟩,⟨⟨(R u65 Z221 65),Z1404,Z2368,Z3916⟩,⟨Z498,(R (R Z1654 u95 95) u128 128),Z2693,(R Z4031 u87 87)⟩,⟨Z788,(R u98 Z1948 98),(R Z2964 u123 123),(R (R Z4128 u109 109) u117 117)⟩,⟨(R u82 Z1115 82),(R u98 Z2151 98),(R u63 Z3233 63),(R u82 Z1115 82)⟩⟩,⟨⟨Z293,Z1464,(R Z2457 u176 176),Z3942⟩,⟨(R Z562 u91 91),Z1763,(R u126 Z2799 126),Z4051⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2005 u111 111),(R u63 Z3024 63),(R Z4158 u117 117)⟩,⟨Z1199,Z2205,(R u63 Z3269 63),Z1199⟩⟩⟩,⟨⟨⟨Z88,Z1280,Z2254,Z3641⟩,⟨Z385,Z1529,(R u34 (R u18 Z2561 18) 34),Z3988⟩,⟨(R u79 Z646 79),(R u98 Z1826 98),Z2888,Z4079⟩,⟨(R u82 Z997 82),Z2047,(R (R Z3119 u123 123) u128 128),(R u82 Z997 82)⟩⟩,⟨⟨Z146,Z1350,Z2275,(R Z3900 u87 87)⟩,⟨(R u65 Z441 65),(R u63 Z1562 63),Z2652,(R (R Z4017 u87 87) u91 91)⟩,⟨(R Z719 u80 80),Z1872,(R Z2935 u185 185),Z4112⟩,⟨Z1039,Z2093,(R u126 Z3211 126),Z1039⟩⟩,⟨⟨(R u65 Z232 65),Z1436,(R u126 Z2374 126),(R Z3923 u91 91)⟩,⟨Z515,(R u34 (R u1 Z1663 1) 34),(R Z2699 u114 114),(R Z4036 u91 91)⟩,⟨Z792,Z1958,(R u126 Z2992 126),Z4133⟩,⟨Z1126,(R u98 Z2158 98),(R u63 Z3237 63),Z1126⟩⟩,⟨⟨Z304,(R Z1473 u157 157),Z2472,Z3946⟩,⟨(R Z590 u140 140),Z1769,(R u63 Z2811 63),Z4056⟩,⟨(R u82 Z902 82),(R Z2010 u111 111),(R u63 Z3031 63),Z4163⟩,⟨Z1224,(R (R Z2219 u111 111) u123 123),(R u63 Z3273 63),Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1297 18),Z2258,Z3773⟩,⟨(R Z400 u80 80),(R u126 Z1535 126),(R Z2619 u179 179),Z3996⟩,⟨(R u79 Z656 79),(R u98 Z1836 98),Z2898,Z4091⟩,⟨(R u82 Z1008 82),Z2054,Z3124,(R u82 Z1008 82)⟩⟩,⟨⟨Z185,(R Z1367 u155 155),(R Z2299 u173 173),Z3906⟩,⟨(R u65 Z449 65),Z1606,Z2678,(R Z4022 u87 87)⟩,⟨(R Z723 u80 80),(R u34 Z1917 34),Z2948,Z4118⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R Z2112 u97 97) u109 109),(R u126 Z3222 126),(R (R Z1075 u87 87) u117 117)⟩⟩,⟨⟨(R u65 Z239 65),Z1440,(R u63 Z2388 63),Z3929⟩,⟨(R Z534 u15 15),(R u34 (R Z1729 u2 2) 34),(R Z2724 u181 181),(R Z4041 u91 91)⟩,⟨Z796,(R Z1984 u167 167),(R u126 Z2998 126),Z4138⟩,⟨(R Z1154 u151 151),Z2166,(R u63 Z3242 63),(R Z1154 u151 151)⟩⟩,⟨⟨(R u79 Z328 79),(R Z1494 u95 95),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3952⟩,⟨Z605,Z1780,(R u63 Z2820 63),Z4062⟩,⟨(R u82 Z910 82),Z2019,Z3071,(R u82 Z910 82)⟩,⟨Z1228,Z2223,Z3325,Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1235,Z2233,Z3493⟩,⟨(R u79 Z344 79),Z1500,Z2512,Z3959⟩,⟨(R Z614 u80 80),Z1792,(R u127 Z2837 127),Z4070⟩,⟨Z935,Z2040,(R Z3094 u188 188),Z935⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1325 82),Z2266,Z3823⟩,⟨(R Z405 u80 80),(R u126 Z1541 126),(R Z2641 u123 123),Z4006⟩,⟨Z702,(R u98 Z1841 98),(R Z2909 u128 128),(R Z4104 u109 109)⟩,⟨Z1021,Z2060,(R u63 Z3139 63),Z1021⟩⟩,⟨⟨Z194,Z1400,Z2331,(R Z3913 u117 117)⟩,⟨Z486,(R Z1631 u160 160),Z2690,(R Z4028 u87 87)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u98 Z1942 98),(R Z2961 u123 123),(R Z4124 u109 109)⟩,⟨(R u82 Z1109 82),(R u34 Z2125 34),(R (R u126 Z3227 126) u128 128),(R u82 Z1109 82)⟩⟩,⟨⟨Z282,(R Z1445 u91 91),Z2435,Z3936⟩,⟨Z547,Z1746,(R u126 Z2793 126),(R Z4047 u91 91)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1997,(R Z3015 u114 114),Z4154⟩,⟨Z1190,(R Z2196 u171 171),(R (R u63 Z3247 63) u191 191),Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1248,Z2250,Z3613⟩,⟨Z373,(R Z1525 u62 62),(R u34 (R u18 Z2551 18) 34),(R Z3984 u91 91)⟩,⟨Z628,(R u34 Z1800 34),Z2859,Z4075⟩,⟨(R (R Z969 u87 87) u91 91),Z2044,Z3113,(R (R Z969 u87 87) u91 91)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1332 82),Z2270,Z3895⟩,⟨(R u65 Z434 65),Z1547,(R Z2645 u123 123),Z4012⟩,⟨Z715,Z1860,Z2932,(R Z4109 u117 117)⟩,⟨Z1032,Z2076,(R u127 Z3163 127),Z1032⟩⟩,⟨⟨(R u65 Z225 65),Z1413,(R u126 Z2369 126),Z3918⟩,⟨(R Z509 u66 66),(R (R (R Z1655 u80 80) u95 95) u128 128),(R Z2695 u114 114),(R Z4032 u87 87)⟩,⟨Z789,(R u98 Z1949 98),Z2965,(R Z4129 u109 109)⟩,⟨(R u82 Z1119 82),(R u98 Z2152 98),(R u63 Z3234 63),(R u82 Z1119 82)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1469 u157 157),(R Z2458 u176 176),(R Z3943 u87 87)⟩,⟨Z565,Z1764,(R (R Z2802 u114 114) u117 117),Z4053⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2006 u111 111),(R u63 Z3025 63),(R Z4159 u117 117)⟩,⟨Z1202,Z2211,(R u63 Z3270 63),Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1282 u91 91),Z2255,Z3642⟩,⟨Z386,(R u126 Z1530 126),Z2594,Z3993⟩,⟨(R u79 Z647 79),(R u98 Z1827 98),Z2889,Z4081⟩,⟨(R u82 Z998 82),Z2051,(R (R Z3120 u123 123) u128 128),(R u82 Z998 82)⟩⟩,⟨⟨Z159,(R Z1363 u155 155),Z2281,(R Z3901 u91 91)⟩,⟨(R u65 Z443 65),(R u63 Z1566 63),Z2655,(R Z4018 u87 87)⟩,⟨(R Z720 u80 80),Z1882,(R Z2938 u185 185),(R Z4114 u109 109)⟩,⟨Z1043,Z2094,(R u126 Z3212 126),Z1043⟩⟩,⟨⟨(R u65 Z233 65),Z1437,(R u126 Z2375 126),Z3924⟩,⟨Z516,(R u34 (R u1 Z1666 1) 34),Z2719,(R Z4038 u91 91)⟩,⟨Z793,(R Z1979 u167 167),Z2994,Z4135⟩,⟨Z1130,(R u98 Z2160 98),(R u63 Z3239 63),Z1130⟩⟩,⟨⟨Z310,Z1479,(R (R Z2482 u111 111) u128 128),Z3949⟩,⟨Z594,Z1777,(R u63 Z2814 63),Z4059⟩,⟨(R u82 Z903 82),Z2011,(R u63 Z3035 63),Z4165⟩,⟨Z1225,(R Z2220 u123 123),(R u63 Z3274 63),Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1316 82),Z2259,Z3799⟩,⟨(R Z401 u80 80),(R u126 Z1536 126),(R Z2620 u179 179),(R Z3997 u109 109)⟩,⟨(R u79 Z658 79),(R u98 Z1837 98),Z2901,(R Z4093 u117 117)⟩,⟨(R u82 Z1009 82),Z2055,(R u63 Z3135 63),(R u82 Z1009 82)⟩⟩,⟨⟨Z187,Z1394,(R Z2300 u173 173),Z3907⟩,⟨(R u65 Z450 65),(R Z1627 u160 160),Z2679,(R Z4023 u87 87)⟩,⟨(R u79 Z761 79),(R u98 Z1932 98),Z2955,(R Z4119 u117 117)⟩,⟨Z1076,(R Z2114 u97 97),(R u126 Z3223 126),Z1076⟩⟩,⟨⟨Z244,(R Z1441 u91 91),(R u63 Z2390 63),(R Z3930 u109 109)⟩,⟨(R u79 Z539 79),(R u98 Z1735 98),(R Z2726 u181 181),(R Z4042 u91 91)⟩,⟨Z797,Z1987,(R u126 Z3003 126),Z4139⟩,⟨(R Z1155 u151 151),Z2170,(R u63 Z3243 63),(R Z1155 u151 151)⟩⟩,⟨⟨Z330,(R Z1495 u95 95),(R (R Z2487 u80 80) u128 128),Z3955⟩,⟨Z607,Z1781,(R u63 Z2821 63),Z4063⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2020,Z3081,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R Z1229 u87 87),Z2227,Z3327,(R Z1229 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1236,Z2235,Z3495⟩,⟨(R Z349 u87 87),Z1501,Z2513,(R Z3981 u87 87)⟩,⟨(R Z616 u80 80),(R Z1794 u97 97),(R u127 Z2840 127),Z4071⟩,⟨Z937,Z2041,(R Z3096 u188 188),Z937⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1328 82),Z2267,Z3848⟩,⟨Z406,(R u126 Z1542 126),(R Z2642 u123 123),(R Z4008 u117 117)⟩,⟨Z704,Z1850,(R Z2910 u128 128),Z4105⟩,⟨Z1023,Z2063,(R u63 Z3140 63),Z1023⟩⟩,⟨⟨(R u1 Z205 1),Z1401,Z2333,Z3914⟩,⟨Z491,Z1643,Z2691,(R (R Z4029 u87 87) u117 117)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u98 Z1943 98),(R Z2962 u123 123),(R Z4125 u109 109)⟩,⟨(R u82 Z1113 82),(R u98 Z2145 98),(R (R u126 Z3229 126) u128 128),(R u82 Z1113 82)⟩⟩,⟨⟨Z287,Z1447,Z2448,Z3937⟩,⟨(R u79 Z551 79),Z1751,(R u126 Z2794 126),(R Z4048 u91 91)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2000,(R u63 Z3019 63),Z4155⟩,⟨Z1191,Z2198,(R u127 Z3254 127),Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1254,Z2252,Z3632⟩,⟨Z382,Z1527,(R u34 (R u18 Z2557 18) 34),Z3986⟩,⟨Z638,(R u34 Z1801 34),Z2869,Z4076⟩,⟨Z970,Z2045,Z3117,Z970⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1334 82),Z2271,Z3896⟩,⟨(R u65 Z437 65),(R u63 Z1557 63),(R Z2646 u123 123),Z4013⟩,⟨Z716,Z1866,(R Z2933 u185 185),Z4110⟩,⟨Z1037,Z2077,(R u126 Z3208 126),Z1037⟩⟩,⟨⟨(R u65 Z227 65),Z1432,Z2370,Z3921⟩,⟨(R Z510 u66 66),(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z2696 u114 114),(R Z4034 u91 91)⟩,⟨Z790,(R u98 Z1950 98),Z2969,(R Z4130 u109 109)⟩,⟨(R u82 Z1120 82),(R u98 Z2154 98),(R u63 Z3235 63),(R u82 Z1120 82)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1470 u157 157),(R Z2459 u176 176),(R Z3944 u91 91)⟩,⟨Z584,Z1765,Z2806,Z4054⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2008 u111 111),(R u63 Z3029 63),(R Z4160 u117 117)⟩,⟨Z1222,(R (R Z2217 u111 111) u123 123),(R u63 Z3271 63),Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1283 u91 91),Z2256,Z3756⟩,⟨Z389,Z1532,(R Z2615 u179 179),Z3994⟩,⟨Z650,(R u98 Z1828 98),Z2892,(R Z4083 u109 109)⟩,⟨(R u82 Z1000 82),Z2052,(R (R Z3122 u123 123) u128 128),(R u82 Z1000 82)⟩⟩,⟨⟨Z172,(R Z1364 u155 155),Z2294,Z3902⟩,⟨(R u65 Z446 65),(R u63 Z1568 63),Z2656,(R Z4019 u87 87)⟩,⟨(R Z721 u80 80),(R (R (R Z1903 u97 97) u109 109) u117 117),Z2946,Z4115⟩,⟨Z1057,Z2106,(R u126 Z3220 126),Z1057⟩⟩,⟨⟨(R u65 Z237 65),Z1438,(R Z2377 u109 109),Z3925⟩,⟨Z521,(R u34 (R u1 Z1668 1) 34),(R Z2721 u181 181),(R Z4039 u91 91)⟩,⟨Z794,(R Z1982 u167 167),Z2995,(R Z4136 u117 117)⟩,⟨(R Z1151 u151 151),(R u98 Z2161 98),(R u63 Z3240 63),(R Z1151 u151 151)⟩⟩,⟨⟨Z316,Z1481,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3950⟩,⟨Z599,Z1778,(R u63 Z2815 63),(R Z4060 u117 117)⟩,⟨(R u82 Z906 82),Z2013,(R u63 Z3036 63),(R u82 Z906 82)⟩,⟨Z1226,(R (R Z2221 u111 111) u123 123),Z3317,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1319 82),Z2261,Z3810⟩,⟨Z402,Z1538,Z2621,(R Z3998 u109 109)⟩,⟨(R Z669 u109 109),(R u98 Z1838 98),Z2904,Z4095⟩,⟨(R u82 Z1010 82),Z2056,(R u63 Z3136 63),(R u82 Z1010 82)⟩⟩,⟨⟨(R Z188 u66 66),Z1395,(R Z2302 u173 173),(R Z3908 u109 109)⟩,⟨(R u65 Z452 65),(R Z1628 u160 160),Z2680,(R (R Z4024 u87 87) u109 109)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u98 Z1936 98),Z2958,Z4120⟩,⟨(R u18 Z1083 18),(R (R Z2115 u97 97) u109 109),(R (R u126 Z3224 126) u128 128),(R u18 Z1083 18)⟩⟩,⟨⟨Z275,(R Z1442 u91 91),(R u63 Z2394 63),Z3931⟩,⟨Z542,(R u98 Z1736 98),Z2753,(R Z4044 u91 91)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1990,(R u126 Z3004 126),Z4145⟩,⟨Z1182,(R Z2191 u171 171),(R u63 Z3244 63),Z1182⟩⟩,⟨⟨(R u79 Z331 79),(R Z1496 u95 95),Z2488,(R Z3956 u117 117)⟩,⟨Z611,Z1789,(R u63 Z2823 63),Z4067⟩,⟨Z917,Z2021,Z3085,Z917⟩,⟨(R Z1230 u87 87),Z2228,Z3328,(R Z1230 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1239,Z2240,Z3496⟩,⟨Z353,Z1502,(R (R (R Z2537 u97 97) u114 114) u117 117),(R Z3982 u87 87)⟩,⟨(R Z617 u80 80),(R Z1795 u97 97),(R u127 Z2849 127),Z4073⟩,⟨Z953,Z2042,Z3111,Z953⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1329 82),Z2268,Z3849⟩,⟨(R u1 Z417 1),(R u126 Z1545 126),Z2643,Z4009⟩,⟨Z705,Z1852,(R Z2911 u128 128),Z4106⟩,⟨Z1025,Z2064,(R u127 (R u126 Z3151 126) 127),Z1025⟩⟩,⟨⟨(R u1 Z207 1),Z1402,(R u126 Z2367 126),Z3915⟩,⟨Z497,(R (R Z1653 u80 80) u95 95),Z2692,(R Z4030 u87 87)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1944 98),Z2963,(R Z4127 u109 109)⟩,⟨(R u82 Z1114 82),(R u98 Z2148 98),(R u63 Z3232 63),(R u82 Z1114 82)⟩⟩,⟨⟨Z288,Z1452,(R Z2456 u176 176),Z3938⟩,⟨(R u79 Z556 79),Z1754,Z2795,Z4050⟩,⟨(R u82 (R u65 Z862 65) 82),Z2003,(R u63 Z3023 63),Z4156⟩,⟨Z1192,Z2200,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),Z1192⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1268,Z2253,Z3639⟩,⟨Z383,Z1528,(R u34 (R u18 Z2560 18) 34),Z3987⟩,⟨(R u79 Z645 79),(R u34 Z1813 34),Z2886,Z4077⟩,⟨(R u18 Z974 18),Z2046,(R (R Z3118 u123 123) u128 128),(R u18 Z974 18)⟩⟩,⟨⟨Z139,Z1343,Z2273,Z3899⟩,⟨(R u65 Z440 65),(R u63 Z1560 63),Z2647,Z4014⟩,⟨(R Z718 u80 80),Z1867,(R Z2934 u185 185),Z4111⟩,⟨Z1038,Z2083,(R u126 Z3209 126),Z1038⟩⟩,⟨⟨(R u65 Z231 65),Z1433,(R u126 Z2371 126),(R Z3922 u87 87)⟩,⟨Z512,(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z2697 u114 114),(R Z4035 u91 91)⟩,⟨Z791,Z1955,(R Z2991 u62 62),(R Z4131 u109 109)⟩,⟨(R u82 Z1121 82),(R u98 Z2157 98),(R u63 Z3236 63),(R u82 Z1121 82)⟩⟩,⟨⟨Z300,(R Z1471 u157 157),(R Z2460 u176 176),Z3945⟩,⟨(R Z588 u140 140),Z1768,(R u63 Z2808 63),(R Z4055 u109 109)⟩,⟨(R u82 Z901 82),(R Z2009 u111 111),(R u63 Z3030 63),Z4162⟩,⟨Z1223,(R Z2218 u111 111),(R u63 Z3272 63),Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1285 u91 91),Z2257,Z3765⟩,⟨Z395,(R u126 Z1533 126),(R Z2616 u179 179),Z3995⟩,⟨Z652,(R u98 Z1829 98),Z2897,Z4085⟩,⟨(R u82 Z1007 82),Z2053,(R Z3123 u128 128),(R u82 Z1007 82)⟩⟩,⟨⟨Z175,(R Z1366 u155 155),(R Z2297 u173 173),Z3903⟩,⟨(R u65 Z447 65),(R u63 Z1571 63),Z2673,(R Z4020 u87 87)⟩,⟨Z722,Z1905,Z2947,Z4116⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z2111 u97 97) u109 109),(R u126 Z3221 126),(R (R Z1072 u87 87) u117 117)⟩⟩,⟨⟨(R u65 Z238 65),Z1439,(R u63 Z2385 63),Z3928⟩,⟨Z522,(R u34 (R u1 Z1669 1) 34),(R Z2722 u181 181),(R (R Z4040 u91 91) u109 109)⟩,⟨Z795,(R Z1983 u167 167),(R u126 Z2997 126),Z4137⟩,⟨(R Z1153 u151 151),(R u98 Z2163 98),(R u63 Z3241 63),(R Z1153 u151 151)⟩⟩,⟨⟨Z319,Z1492,(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z3951 u109 109)⟩,⟨Z600,Z1779,(R u63 Z2817 63),Z4061⟩,⟨(R u82 Z907 82),Z2018,(R u63 Z3037 63),(R u82 Z907 82)⟩,⟨Z1227,(R (R Z2222 u111 111) u123 123),Z3318,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1322 82),Z2262,Z3816⟩,⟨(R Z403 u80 80),(R u126 Z1539 126),Z2623,Z3999⟩,⟨Z671,(R u98 Z1839 98),(R Z2906 u128 128),Z4099⟩,⟨(R u82 Z1011 82),Z2057,(R u63 Z3137 63),(R u82 Z1011 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1397,Z2329,Z3909⟩,⟨Z460,(R Z1629 u160 160),Z2681,(R Z4025 u87 87)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u98 Z1937 98),(R Z2959 u123 123),Z4121⟩,⟨(R u82 Z1103 82),(R (R Z2116 u97 97) u109 109),(R (R u126 Z3225 126) u128 128),(R u82 Z1103 82)⟩⟩,⟨⟨Z276,(R Z1443 u91 91),(R u63 Z2396 63),Z3934⟩,⟨(R u79 Z543 79),(R u98 Z1739 98),Z2757,(R (R Z4045 u91 91) u117 117)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1991,Z3007,Z4149⟩,⟨Z1184,(R Z2193 u171 171),(R u63 Z3245 63),Z1184⟩⟩,⟨⟨(R u79 Z335 79),(R Z1497 u95 95),Z2499,Z3957⟩,⟨(R Z612 u80 80),Z1790,(R u63 Z2824 63),Z4068⟩,⟨Z922,Z2031,(R Z3092 u188 188),Z922⟩,⟨(R Z1231 u87 87),Z2229,Z3428,(R Z1231 u87 87)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
