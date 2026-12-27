import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s2396633 : Store4 := (node (node (node (node (node (lf 155659) (lf 175925887434800) (lf 1056881) (lf 155659)) (node (lf 7748434236364146507923) (lf 12322848423588720623686) (lf 3539291) (lf 7748434236364146507923)) (node (lf 56628003282983) (lf 16711885013) (lf 13825064984) (lf 56628003282983)) (node (lf 7583703057) (lf 1941707) (lf 136351656640566) (lf 7583703057))) (node (node (lf 13355901063) (lf 1876173) (lf 3522845) (lf 13355901063)) (node (lf 12282159239) (lf 132505178595529) (lf 3359091) (lf 12282159239)) (node (lf 7046897705) (lf 6376054863) (lf 14362001436) (lf 7046897705)) (node (lf 3825639475) (lf 13577380161132188991536) (lf 1876035) (lf 3825639475))) (node (node (lf 13624270987) (lf 7047028745) (lf 3359035) (lf 13624270987)) (node (lf 50031738724379) (lf 14564368595) (lf 3441021) (lf 50031738724379)) (node (lf 783720904639398026) (lf 1941733) (lf 737315) (lf 783720904639398026)) (node (lf 100617260679318) (lf 68727597867123) (lf 15369683030) (lf 100617260679318))) (node (node (lf 11745222791) (lf 1679437) (lf 3342667) (lf 11745222791)) (node (lf 1466531) (lf 118761685926038) (lf 13825064976) (lf 1466531)) (node (lf 1360113478899384334) (lf 62129454243881) (lf 15369355310) (lf 1360113478899384334)) (node (lf 101717040857256) (lf 136904835801273) (lf 1876082) (lf 101717040857256)))) (node (node (node (lf 1335431) (lf 175930450837552) (lf 3326211) (lf 1335431)) (node (lf 10182981059645284720658) (lf 114912858300615) (lf 3309923) (lf 10182981059645284720658)) (node (lf 88859811084653856798556166) (lf 12765570287955625000986) (lf 1875992) (lf 88859811084653856798556166)) (node (lf 131953275027628) (lf 129757540335786) (lf 14362001466) (lf 131953275027628))) (node (node (lf 22541666230281) (lf 56630687948871) (lf 3309861) (lf 22541666230281)) (node (lf 963870385950048390) (lf 1080978823360118984) (lf 3539315) (lf 963870385950048390)) (node (lf 15637749927) (lf 14765719760) (lf 16107044892) (lf 15637749927)) (node (lf 12416622771) (lf 132506789224625) (lf 1015875) (lf 12416622771))) (node (node (lf 7453250302387237781643) (lf 14564335817) (lf 3375425) (lf 7453250302387237781643)) (node (lf 10478164998020038606860) (lf 16443449557) (lf 3408255) (lf 10478164998020038606860)) (node (lf 7315267629) (lf 1612345848116297798) (lf 16107462768) (lf 7315267629)) (node (lf 3825655833) (lf 68727597867061) (lf 136353804124246) (lf 3825655833))) (node (node (lf 10035389090457605750796) (lf 7315628109) (lf 3539279) (lf 10035389090457605750796)) (node (lf 1417379) (lf 66526426882133) (lf 15435874320) (lf 1417379)) (node (lf 96768768688270) (lf 62129453998121) (lf 136351119769646) (lf 96768768688270)) (node (lf 1414163272302936090) (lf 136904768684216) (lf 131956831289446) (lf 1414163272302936090)))) (node (node (node (lf 89070240874630) (lf 811075) (lf 3547567) (lf 89070240874630)) (node (lf 30238247673863) (lf 113813011087502) (lf 3457383) (lf 30238247673863)) (node (lf 6715398561535624495238) (lf 68725718605909) (lf 16643981336) (lf 6715398561535624495238)) (node (lf 32439284441139) (lf 62129722466349) (lf 15435874362) (lf 32439284441139))) (node (node (lf 1138699) (lf 127008023060679) (lf 3244331) (lf 1138699)) (node (lf 48929945329673) (lf 102157552558725185994768402) (lf 3424633) (lf 48929945329673)) (node (lf 1400875) (lf 126459139874978) (lf 11678277678) (lf 1400875)) (node (lf 1396146674501828646) (lf 132506722107568) (lf 15369617486) (lf 1396146674501828646))) (node (node (lf 13691363466) (lf 8560262142083443769480) (lf 3522881) (lf 13691363466)) (node (lf 1237135) (lf 1761367) (lf 3539327) (lf 1237135)) (node (lf 11879686285) (lf 128108608413863) (lf 1015843) (lf 11879686285)) (node (lf 8120639541) (lf 2039929) (lf 15435874394) (lf 8120639541))) (node (node (lf 1812127763) (lf 15906480331) (lf 3424599) (lf 1812127763)) (node (lf 1876137) (lf 66526426882073) (lf 1015824) (lf 1876137)) (node (lf 3288719405) (lf 136904835915977) (lf 113261912113206) (lf 3288719405)) (node (lf 8389107771) (lf 14020102025498287898684) (lf 16107061360) (lf 8389107771)))) (node (node (node (lf 10134610055) (lf 1679561) (lf 3522833) (lf 10134610055)) (node (lf 47832446984199) (lf 12396716465226540220488) (lf 3375473) (lf 47832446984199)) (node (lf 3288670247) (lf 68725718491165) (lf 12214255644) (lf 3288670247)) (node (lf 63225878437907) (lf 16175177901) (lf 1015866) (lf 63225878437907))) (node (node (lf 2885902347) (lf 1035945575865450695) (lf 3162419) (lf 2885902347)) (node (lf 10330573028832560971784) (lf 1744981) (lf 3219847) (lf 10330573028832560971784)) (node (lf 10994520700901422022666) (lf 893029) (lf 1335354) (lf 10994520700901422022666)) (node (lf 101717107859607) (lf 1666395641519816754) (lf 136353267253326) (lf 101717107859607))) (node (node (lf 43433863553039) (lf 12175202411205714526218) (lf 3293509) (lf 43433863553039)) (node (lf 417827) (lf 12617996333166656897046) (lf 11677319184) (lf 417827)) (node (lf 1433647) (lf 127008761233574) (lf 11677491246) (lf 1433647)) (node (lf 8120639513) (lf 13872528070710125199416) (lf 1015898) (lf 8120639513))) (node (node (lf 14161207443) (lf 14832738445) (lf 3359067) (lf 14161207443)) (node (lf 1026919682631073954) (lf 136903762043093) (lf 11677319192) (lf 1026919682631073954)) (node (lf 62125695688721) (lf 8855486620552901755048) (lf 15369420854) (lf 62125695688721)) (node (lf 8389107757) (lf 8658067569) (lf 16644014200) (lf 8389107757))))) (node (node (node (node (lf 9518817198302440800262) (lf 1441222253529727024) (lf 3162371) (lf 9518817198302440800262)) (node (lf 15944596496403) (lf 12322848423588720623630) (lf 3318163) (lf 15944596496403)) (node (lf 30239724199943) (lf 16711885001) (lf 14362001432) (lf 30239724199943)) (node (lf 132503030849709) (lf 15906463915) (lf 12214829110) (lf 132503030849709))) (node (node (lf 13356032135) (lf 1876181) (lf 3178789) (lf 13356032135)) (node (lf 14429642887) (lf 16174948559) (lf 3391859) (lf 14429642887)) (node (lf 7046766601) (lf 1810649) (lf 737308) (lf 7046766601)) (node (lf 7852171315) (lf 13577380161132188794928) (lf 15435874371) (lf 7852171315))) (node (node (lf 11476885643) (lf 14027399367) (lf 3391803) (lf 11476885643)) (node (lf 10403070090) (lf 14832804051) (lf 3539325) (lf 10403070090)) (node (lf 1417261) (lf 2007269) (lf 1335386) (lf 1417261)) (node (lf 1515577) (lf 66528306159669) (lf 126458199326806) (lf 1515577))) (node (node (lf 13892706439) (lf 6241755211) (lf 3408207) (lf 13892706439)) (node (lf 1859747) (lf 118761685827734) (lf 14362001424) (lf 1859747)) (node (lf 1360112928808026126) (lf 57731273269289) (lf 126455514972206) (lf 1360112928808026126)) (node (lf 136351858458792) (lf 136905574121688) (lf 16643981413) (lf 136351858458792)))) (node (node (node (lf 1204363) (lf 581699) (lf 3350935) (lf 1204363)) (node (lf 1237015) (lf 114363102478534) (lf 3342691) (lf 1237015)) (node (lf 100617059377319) (lf 12765561280206010400794) (lf 15435874328) (lf 100617059377319)) (node (lf 131953275027624) (lf 1941613) (lf 737338) (lf 131953275027624))) (node (node (lf 40133852274697) (lf 98530627489893313900199942) (lf 3326245) (lf 40133852274697)) (node (lf 48929945346069) (lf 1728595) (lf 3342709) (lf 48929945346069)) (node (lf 12416589993) (lf 1859683) (lf 933916) (lf 12416589993)) (node (lf 16443154611) (lf 132506990739664) (lf 117661569302606) (lf 16443154611))) (node (node (lf 42333143965709) (lf 15638077641) (lf 3408193) (lf 42333143965709)) (node (lf 10478164998020038557708) (lf 16443482325) (lf 3441023) (lf 10478164998020038557708)) (node (lf 7315365933) (lf 1612345848116297766) (lf 933923) (lf 7315365933)) (node (lf 8120639543) (lf 112434676557187076642734132) (lf 14362312790) (lf 8120639543))) (node (node (lf 10035389090457605750792) (lf 7315496973) (lf 3211601) (lf 10035389090457605750792)) (node (lf 1482915) (lf 48934106603545) (lf 16107044880) (lf 1482915)) (node (lf 96768768655502) (lf 108807456308923179341512744) (lf 11677958190) (lf 96768768655502)) (node (lf 4094124085) (lf 14020102025498824900700) (lf 15435972710) (lf 4094124085)))) (node (node (node (lf 1543626759) (lf 598083) (lf 3383707) (lf 1543626759)) (node (lf 47830433718279) (lf 1712209) (lf 3211625) (lf 47830433718279)) (node (lf 8486285992611741450374) (lf 68725718605901) (lf 1015832) (lf 8486285992611741450374)) (node (lf 63225878454323) (lf 13429734148748914294828) (lf 16107044922) (lf 63225878454323))) (node (node (lf 2885787659) (lf 127008023109831) (lf 3359023) (lf 2885787659)) (node (lf 10330428896601853558792) (lf 118211795902611) (lf 3449251) (lf 10330428896601853558792)) (node (lf 32438747504683) (lf 1876069) (lf 12214255651) (lf 32438747504683)) (node (lf 1396146674501828630) (lf 64329148555315) (lf 126457662455886) (lf 1396146674501828630))) (node (node (lf 1171471) (lf 1663051) (lf 3547567) (lf 1171471)) (node (lf 10335993998) (lf 52232775720983) (lf 196624) (lf 10335993998)) (node (lf 15906250925) (lf 127558852821190) (lf 1335420) (lf 15906250925)) (node (lf 66524279119897) (lf 66528306077785) (lf 16107044954) (lf 66524279119897))) (node (node (lf 3422773267) (lf 14832771277) (lf 3473751) (lf 3422773267)) (node (lf 1482925) (lf 66526426865689) (lf 229400) (lf 1482925)) (node (lf 3288719401) (lf 136904835915945) (lf 117659958689846) (lf 3288719401)) (node (lf 68723570860061) (lf 1056863) (lf 136355548954736) (lf 68723570860061)))) (node (node (node (lf 11208351879) (lf 1745097) (lf 3227925) (lf 11208351879)) (node (lf 12282159251) (lf 14027448525) (lf 3457393) (lf 12282159251)) (node (lf 7046766631) (lf 14832795852) (lf 475164) (lf 7046766631)) (node (lf 92487031301390908245950482) (lf 132507057627309) (lf 13825065027) (lf 92487031301390908245950482))) (node (node (lf 11476770955) (lf 963883583378350214) (lf 3359031) (lf 11476770955)) (node (lf 1269787) (lf 6241820755) (lf 3375485) (lf 1269787)) (node (lf 96218878664843) (lf 958565) (lf 548899) (lf 96218878664843)) (node (lf 101167352135846) (lf 1666395641519685682) (lf 13825441870) (lf 101167352135846))) (node (node (lf 11745222795) (lf 13893214411) (lf 3342661) (lf 11745222795)) (node (lf 811043) (lf 12617996332616565440534) (lf 12214255632) (lf 811043)) (node (lf 26941189349415) (lf 1908841) (lf 113261375242286) (lf 26941189349415)) (node (lf 66524279021593) (lf 13872528070710125068344) (lf 15436914790) (lf 66524279021593))) (node (node (lf 12013756563) (lf 15906480269) (lf 3391835) (lf 12013756563)) (node (lf 1368103) (lf 14564384969) (lf 12214255640) (lf 1368103)) (node (lf 3288702993) (lf 9150634525732254580904) (lf 126456051843126) (lf 3288702993)) (node (lf 8389107741) (lf 1056893) (lf 8389107741) (lf 8389107741))))) (node (node (node (node (lf 1138823) (lf 175930450870328) (lf 3187075) (lf 1138823)) (node (lf 29139004497941) (lf 12322848423588720590862) (lf 3514795) (lf 29139004497941)) (node (lf 56628540203047) (lf 52233044189267) (lf 737304) (lf 56628540203047)) (node (lf 132503030849705) (lf 1859787) (lf 548922) (lf 132503030849705))) (node (node (lf 7305658333200028598407) (lf 125358554317000) (lf 3195173) (lf 7305658333200028598407)) (node (lf 14429905047) (lf 16174948557) (lf 3424627) (lf 14429905047)) (node (lf 11879653543) (lf 1810641) (lf 1875996) (lf 11879653543)) (node (lf 4094107701) (lf 13577380161131920359472) (lf 16107044931) (lf 4094107701))) (node (node (lf 13624369291) (lf 14564270279) (lf 3522875) (lf 13624369291)) (node (lf 51129237020685) (lf 16443416787) (lf 3359103) (lf 51129237020685)) (node (lf 3288703019) (lf 1892455) (lf 1876003) (lf 3288703019)) (node (lf 3825655861) (lf 68727329415221) (lf 131955757547606) (lf 3825655861))) (node (node (lf 13892968591) (lf 6241787981) (lf 3440975) (lf 13892968591)) (node (lf 10773348927599370633250) (lf 118211594469526) (lf 737296) (lf 10773348927599370633250)) (node (lf 97318524510351) (lf 66528037642313) (lf 131953073193006) (lf 97318524510351)) (node (lf 1414163272303001642) (lf 136905574121656) (lf 16644874360) (lf 1414163272303001642)))) (node (node (node (lf 1335435) (lf 614467) (lf 3449251) (lf 1335435)) (node (lf 30238247673875) (lf 114363102478478) (lf 3359079) (lf 30238247673875)) (node (lf 100617059360903) (lf 12765570287405265141786) (lf 16107044888) (lf 100617059360903)) (node (lf 131953275011240) (lf 68727060930637) (lf 827450) (lf 131953275011240))) (node (node (lf 11275411590) (lf 118211393167559) (lf 3162407) (lf 11275411590)) (node (lf 48929945346057) (lf 63228026200147) (lf 3252619) (lf 48929945346057)) (node (lf 15637815465) (lf 13060754226330580041762) (lf 16643981340) (lf 15637815465)) (node (lf 16443187381) (lf 132506990739632) (lf 13825163342) (lf 16443187381))) (node (node (lf 9887797121270329483274) (lf 14027399305) (lf 3440961) (lf 9887797121270329483274)) (node (lf 1269911) (lf 16443416725) (lf 3473791) (lf 1269911)) (node (lf 7315234829) (lf 1612345848116068390) (lf 1335410) (lf 7315234829)) (node (lf 66524279136281) (lf 136905641074869) (lf 827482) (lf 66524279136281))) (node (node (lf 10035389090457605734408) (lf 14027432139) (lf 3162451) (lf 10035389090457605734408)) (node (lf 1417385) (lf 66526426882121) (lf 933904) (lf 1417385)) (node (lf 96218677297294) (lf 108807751456828358694338600) (lf 12214288438) (lf 96218677297294)) (node (lf 4094124077) (lf 14020102025498824900668) (lf 136354877866086) (lf 4094124077)))) (node (node (node (lf 2617434119) (lf 630857) (lf 3326221) (lf 2617434119)) (node (lf 47832447000599) (lf 62127843434513) (lf 3342697) (lf 47832447000599)) (node (lf 8486322021408760414342) (lf 68725718605853) (lf 1335324) (lf 8486322021408760414342)) (node (lf 32439284424723) (lf 13429788191944442740780) (lf 933946) (lf 32439284424723))) (node (node (lf 1812062219) (lf 118211393151111) (lf 3457327) (lf 1812062219)) (node (lf 10330573028832560988180) (lf 14228807826) (lf 3539321) (lf 10330573028832560988180)) (node (lf 32438747488267) (lf 827491) (lf 12215148598) (lf 32438747488267)) (node (lf 1396146674501730326) (lf 64329148424243) (lf 131955220676686) (lf 1396146674501730326))) (node (node (lf 25839664226315) (lf 50033081294923) (lf 3178821) (lf 25839664226315)) (node (lf 319523) (lf 52232641470487) (lf 229392) (lf 319523)) (node (lf 15906218125) (lf 127558852821158) (lf 100067235512366) (lf 15906218125)) (node (lf 3825541145) (lf 66527500640313) (lf 933978) (lf 3825541145))) (node (node (lf 12013707411) (lf 15906513101) (lf 3490135) (lf 12013707411)) (node (lf 1876141) (lf 66526426767385) (lf 286744) (lf 1876141)) (node (lf 3288719377) (lf 136905372803273) (lf 12214550582) (lf 3288719377)) (node (lf 4094074909) (lf 25636634718) (lf 16107143280) (lf 4094074909)))) (node (node (node (lf 13355835527) (lf 1876169) (lf 3424537) (lf 13355835527)) (node (lf 14429642899) (lf 132505178595533) (lf 3482023) (lf 14429642899)) (node (lf 3825606697) (lf 6376087639) (lf 548892) (lf 3825606697)) (node (lf 100617462112403) (lf 1080994217999302828) (lf 14362001475) (lf 100617462112403))) (node (node (lf 10403045515) (lf 1035941177416278150) (lf 3473719) (lf 10403045515)) (node (lf 32437539397643) (lf 7852433491) (lf 3391869) (lf 32437539397643)) (node (lf 11745468587) (lf 1876195) (lf 14362001443) (lf 11745468587)) (node (lf 101167352135830) (lf 1666395090623021106) (lf 14362034262) (lf 101167352135830))) (node (node (lf 13892706443) (lf 113813212455051) (lf 3342663) (lf 13892706443)) (node (lf 1368227) (lf 118211661586583) (lf 475152) (lf 1368227)) (node (lf 1360113478899417126) (lf 66528037642343) (lf 117659421818926) (lf 1360113478899417126)) (node (lf 136901614297269) (lf 13872528070709319761976) (lf 16108003440) (lf 136901614297269))) (node (node (lf 14161240211) (lf 8707854109071898132620) (lf 3440987) (lf 14161240211)) (node (lf 30239724216359) (lf 16711885015) (lf 475160) (lf 30239724216359)) (node (lf 3288670225) (lf 9150666052578913616040) (lf 131953610063926) (lf 3288670225)) (node (lf 1548468) (lf 8658034801) (lf 1548468) (lf 1548468))))) (node (node (node (node (lf 1204359) (lf 175930450870320) (lf 3293443) (lf 1204359)) (node (lf 46731190542357) (lf 12322848423038629232654) (lf 3162467) (lf 46731190542357)) (node (lf 56628003266567) (lf 12765570287955625001034) (lf 827416) (lf 56628003266567)) (node (lf 97318457409704) (lf 1663147) (lf 13825065018) (lf 97318457409704))) (node (node (lf 13745036271623) (lf 1630279) (lf 3227941) (lf 13745036271623)) (node (lf 118209782145159) (lf 16174948553) (lf 3473779) (lf 118209782145159)) (node (lf 12416524455) (lf 1777873) (lf 15435874332) (lf 12416524455)) (node (lf 7852204085) (lf 132507057856721) (lf 16643981379) (lf 7852204085))) (node (node (lf 13624500363) (lf 15638012103) (lf 3350935) (lf 13624500363)) (node (lf 10478164998020038606868) (lf 14832836821) (lf 3383707) (lf 10478164998020038606868)) (node (lf 4094009387) (lf 57731273252903) (lf 16107044899) (lf 4094009387)) (node (lf 3825655849) (lf 68727597867093) (lf 14362230870) (lf 3825655849))) (node (node (lf 927837190347636870) (lf 7315529805) (lf 3457359) (lf 927837190347636870)) (node (lf 1384611) (lf 1777753) (lf 1875984) (lf 1384611)) (node (lf 96768768688294) (lf 66528037642281) (lf 11677876270) (lf 96768768688294)) (node (lf 1414163272303001626) (lf 136905573990584) (lf 1876092) (lf 1414163272303001626)))) (node (node (node (lf 1335443) (lf 680003) (lf 3482023) (lf 1335443)) (node (lf 47830433718291) (lf 114363102445710) (lf 3424615) (lf 47830433718291)) (node (lf 127005875364007) (lf 1810525) (lf 933912) (lf 127005875364007)) (node (lf 1466419) (lf 68727060930605) (lf 1876026) (lf 1466419))) (node (node (lf 109962438189190) (lf 127007486189767) (lf 3162411) (lf 109962438189190)) (node (lf 48932092846103) (lf 63228026216531) (lf 3375481) (lf 48932092846103)) (node (lf 15637881001) (lf 13060808269526108487714) (lf 1015836) (lf 15637881001)) (node (lf 1499191) (lf 132506990543024) (lf 13825253454) (lf 1499191))) (node (node (lf 11543879818) (lf 15638143177) (lf 3473729) (lf 11543879818)) (node (lf 1269903) (lf 9003002018649834406036) (lf 3506559) (lf 1269903)) (node (lf 11879686315) (lf 1612345298024710182) (lf 16644333688) (lf 11879686315)) (node (lf 3825639449) (lf 134705476960436) (lf 1876058) (lf 3825639449))) (node (node (lf 1204243) (lf 14832738507) (lf 3408215) (lf 1204243)) (node (lf 1482921) (lf 48934106505241) (lf 16643981328) (lf 1482921)) (node (lf 1450033) (lf 136905372803303) (lf 12214362166) (lf 1450033)) (node (lf 4094124061) (lf 14020102025498824769596) (lf 15436054630) (lf 4094124061)))) (node (node (node (lf 9597689991) (lf 11953940565911115726914) (lf 3457297) (lf 9597689991)) (node (lf 47832446984211) (lf 62127843418129) (lf 3244397) (lf 47832446984211)) (node (lf 1384489) (lf 68725718556701) (lf 11677319196) (lf 1384489)) (node (lf 63225878470707) (lf 16175177933) (lf 16643981370) (lf 63225878470707))) (node (node (lf 2885804043) (lf 127007486173319) (lf 3522863) (lf 2885804043)) (node (lf 10330573028832560988168) (lf 14363025554) (lf 3187075) (lf 10330573028832560988168)) (node (lf 10994466657705893576714) (lf 860261) (lf 475171) (lf 10994466657705893576714)) (node (lf 1396146124410372118) (lf 1666395641519816786) (lf 13825359950) (lf 1396146124410372118))) (node (node (lf 25839664226311) (lf 50033081278475) (lf 3195205) (lf 25839664226311)) (node (lf 352291) (lf 12617996333166656897094) (lf 1335312) (lf 352291)) (node (lf 8707709976289488486540) (lf 127558852591782) (lf 11677417518) (lf 8707709976289488486540)) (node (lf 8120639529) (lf 13872528070710125199448) (lf 16643981402) (lf 8120639529))) (node (node (lf 12013723795) (lf 15906611405) (lf 3539287) (lf 12013723795)) (node (lf 1876149) (lf 14564384981) (lf 1335320) (lf 1876149)) (node (lf 7583703087) (lf 136905372803241) (lf 12214640694) (lf 7583703087)) (node (lf 8389107765) (lf 8658067577) (lf 1015922) (lf 8389107765)))) (node (node (node (lf 11208417415) (lf 1745101) (lf 3391773) (lf 11208417415)) (node (lf 118209782145171) (lf 14027448521) (lf 3539313) (lf 118209782145171)) (node (lf 7046832169) (lf 6376087631) (lf 13825064988) (lf 7046832169)) (node (lf 98968060313746) (lf 1974385) (lf 737347) (lf 98968060313746))) (node (node (lf 11476787339) (lf 1035945575462789254) (lf 3522871) (lf 11476787339)) (node (lf 50029725442059) (lf 7852433429) (lf 3416479) (lf 50029725442059)) (node (lf 11745452171) (lf 1908965) (lf 14362632278) (lf 11745452171)) (node (lf 101167352037526) (lf 2007157) (lf 14362124374) (lf 101167352037526))) (node (node (lf 113811198697611) (lf 13893197963) (lf 3244363) (lf 113811198697611)) (node (lf 1400995) (lf 118761685926086) (lf 548880) (lf 1400995)) (node (lf 1360113478899417102) (lf 62129454243913) (lf 11677679662) (lf 1360113478899417102)) (node (lf 136901614297257) (lf 136905641238713) (lf 933989) (lf 136901614297257))) (node (node (lf 14161436819) (lf 52232104501263) (lf 3490139) (lf 14161436819)) (node (lf 25841275035655) (lf 136903762043081) (lf 548888) (lf 25841275035655)) (node (lf 7583703081) (lf 1941731) (lf 12214747190) (lf 7583703081)) (node (lf 4094107697) (lf 1056889) (lf 4094107697) (lf 4094107697))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13660c0817709b1 0xd2610582110691 0x17ee06a80db0695 0x12322fec2490449) (w 0x131c224448d898e 0x114620884508bff 0x1134300c4b30961 0x18160c082088c07)) (q (w 0xf5a303c4c70865 0x133c1fa460986ba 0x104c26283f48c17 0xf6a307c4af0c1b) (w 0x1102206c40d0962 0x120c21444b1898e 0x184610b80e508b2 0x1242309c60f07b5))) (q (q (w 0x49c0de4615881e 0x186630786088c2f 0x6f2219c5ff0865 0x4a41be461b8386) (w 0x187600c828e86fb 0x126230fc26d0bf9 0x125a310c4c5098e 0x3941ca8427095a)) (q (w 0x188e082815c872b 0x18961fa841109a1 0xe92313c0fb0381 0x12dc21c43d587aa) (w 0x66e072819b0846 0x80a21cc0a501a5 0x574219862983e2 0x9d41d6462b82ee)))) (q (q (q (w 0x12c4224462d8762 0x106e256841a8c5f 0xd5230fc2c10c3d 0x14fc0084631821e) (w 0x18d624e84668c67 0x18de25e84bf0895 0x131c23c4639840e 0x18ee25f844288f3)) (q (w 0x172a2a1c5430021 0x4231ec5d9063a 0x14e400845538aa6 0x18fe119828a8a73) (w 0x10fa265c4cb07e9 0x1942d646258c4a 0xc842de46418abe 0x103c21a4643863e))) (q (q (w 0x191e22781610c8b 0x15d2324c29b0449 0x173a325c573063a 0x10ea326c5c1063a) (w 0x180c1ed443b898e 0x194621d84488c9f 0x12cc2384653836a 0x14d629a801088e3)) (q (w 0xfd421a849d0999 0x104421b443582c2 0x70232ac161086f 0x12fc25e4657821e) (w 0x170429f80f88cb3 0x394205842a8a7f 0x37407081c08817 0x196e03280d28857))))) (q (q (q (q (w 0x11ea32ec647040d 0x197e237847b897e 0x185423946618612 0x43c1ab4473869a) (w 0x1996087816c8cc7 0xa3c146823f008e 0x7bc297466780be 0x17fc262466983e2)) (q (w 0x7ec262c3f5040e 0x16440f785268bff 0x14ac0f785948cd7 0x145c0fd856a8cdb) (w 0x19c61ae834c8cdf 0x42298c5310021 0xacc170442b8856 0x44e06e81128ce7))) (q (q (w 0xebc1d6824b06f5 0x133e24284ce8497 0x19d619f834307c9 0xe7233bc40f0935) (w 0xa3a33cc34104ea 0x5d41044237846e 0x5d432382088cf7 0x12cc252467d87e6)) (q (w 0x128626384a0894b 0x4ac0c344c78892 0x1a0631b82048cff 0x41433e468387de) (w 0x18de31b83ee8cfb 0x814342c62f03cd 0x1a2625b84028d0f 0x1a2e07280030846)))) (q (q (q (w 0x81a251c4bf0945 0x10cc103468d83f6 0x100c001468f82be 0x90c11f4403880a) (w 0x1a46010828e880b 0xa32349c3c10775 0x1442202c291080a 0x7a234ac1c90396)) (q (w 0x7c4102862f8c5e 0xa84112469787e6 0x104620884448d33 0xfba222c38b07e1) (w 0x22c069469b8782 0x38c19e83308d3b 0x1a7e207843c8663 0x5b4220813103d1))) (q (q (w 0x72c10444138826 0x1a861ae83dc8883 0x1a1a207c40f089d 0x126a343c3f303de) (w 0x65c343440f881e 0x1a8e0cb83bc8937 0x1a9610286510365 0x1242092c12502d1)) (q (w 0x65c0f344918d3e 0x1a9e20881e48d3f 0xac422a84b708d9 0xf042dd42b1842e) (w 0x1aa6151832888db 0x1aae03180650a61 0x1812356c16f02d5 0x5d4275460587e6)))))) (q (q (q (q (q (w 0xbc41ee44eb8aca 0x5640bb84ea8d5f 0x13ae26c84ea8d63 0x34a350c3f30d41) (w 0x892359c063003e 0xb94170822d05ee 0xb84122823c8d6b 0x8b417146b785ca)) (q (w 0xa2417146b985f6 0x89416082c30652 0x123a144c6b90d6a 0x185c089448f8966) (w 0x1aee11982908c2f 0x89235ec03d0519 0x19414646bf858e 0x187e30f82e28d83))) (q (q (w 0xeac1d7812d06f5 0xbdc17d822486f7 0x1b1611a82e48d87 0x702363c3030449) (w 0x3b40f146c9831e 0x1b2e36182e283c7 0xf3a366c2c30449 0x1b3e1f183e9035a)) (q (w 0x3b60c580ed0311 0x6261a684910369 0x62e1ad83bf07c5 0x12460e1835b07d1) (w 0xf8c1f3812f06f1 0x1b4e09f816c8da3 0xa42324c29f0c91 0xa8c14546d580ca)))) (q (q (q (w 0x150c18e86328daf 0x185e30b81c08db3 0x173a27bc4f70021 0x11522d8c5b1063e) (w 0x115610b80030d12 0x21c041802b004e 0x175a2e7c0b5016e 0x422dcc5b9063e)) (q (w 0xa9c11240e781ce 0xf8c1a186ce8d13 0x15d418f85708db7 0x140418f85048ae3) (w 0x16b418e85aa8dbb 0xc842ae45ab8c86 0xc742c546df8ab6 0x30429046e18b12))) (q (q (w 0xc742e846e38b7a 0xc742af46e58b86 0xc7428246e78aba 0xc742e946e98a06) (w 0x1a1410346eb8b8a 0xf8c09783e68d0b 0x6cc3288208825f 0x184e1e086128ca3)) (q (w 0x2da376c47b0991 0x1152014c02903b6 0xb8212ac25504ae 0x7ec102425785fa) (w 0x193c10246ef87f6 0xdbc1d8464f87fe 0x5bc1ad83b08de3 0x1b1e18086c68de7))))) (q (q (q (q (w 0x5b2344c2a50d11 0x11435e4125824a 0x132626483f48d7b 0x964204844708c1) (w 0x18940d946f58006 0x133626683f48c4b 0x119e1438467093a 0x133e1fa84cf08e9)) (q (w 0x12f437bc4bf0991 0x85a37cc3eb097b 0xe9c1f1445b88b6 0x11d62428474874f) (w 0x10fa37dc4510ddd 0x84170443f88a6 0x74145402185be 0x7cc0f346fd851a))) (q (q (w 0x8411e82de8dff 0xa2c37e823e8e03 0x1c0e17e86d08dfb 0x44a382c2fd0651) (w 0x1c1e0dd81bd003e 0x9d613b82750651 0x6f2310c62107e9 0x49c1f4470980f2)) (q (w 0x8ea1b9c37306aa 0x1c2e1a983550046 0xdf61a9837d06b1 0x7a4221c6f70885) (w 0x1c361b783e28def 0x85a387c25b0df9 0xbf4380445988b2 0x11fe242847e8e23)))) (q (q (q (w 0x79a154c21f0551 0xbdc38044438886 0x1bb418444858dbe 0x8cc16f46df87ea) (w 0x1c4e1b783aa8ddb 0x67a38ac1c90411 0x374088419f81c2 0xf3e1a183ce8223)) (q (w 0x4520a0c0df0281 0xcfc1bc411581ba 0xe761a0839c86f3 0x4da355c05d0d55) (w 0xff4304413781ae 0xdae19b836a8c13 0x4e212cc20d04b1 0xcdc1b6413981ae))) (q (q (w 0xf2e19d83ca86db 0x4221c9c3390725 0x82c115410981aa 0xcb606d832c8457) (w 0x1b4a06dc0db065d 0x3640cd432f80b6 0x66e10686f481b3 0x952315c4010c55)) (q (w 0xfec2ff4255841a 0x101e20380028bff 0x392001c4090005 0x109407244098846) (w 0x109621380e48847 0x85a072c42901c9 0x13441fa421788ae 0x107e25f841e87eb))))))) (q (q (q (q (q (q (w 0x105a20ec4b30839 0x114c20c4417893a 0x108622984208833 0x10b2213c4b7090d) (w 0x12dc2174429896e 0x108e25c8422885b 0x109210bc4b9042d 0x120c2034425895a)) (q (w 0x10be2418458880f 0xa20ac4470829 0x3740084003888e 0x3ae075801081bb) (w 0x42071c0e30021 0x38400840df81be 0x3a6074801081c3 0x42223c54d0021))) (q (q (w 0x145400844538a92 0x11662a7801088af 0x3e2008c4d70021 0x3407c40098012) (w 0x3e00780f8801b 0x36a07cc2110659 0xcd407c40db8422 0x36e19a80da81f3)) (q (w 0x199a196c3fb0c51 0xfec2b54483800a 0x127606086fe890f 0x1a1a256c01b0381) (w 0x7bc10244b38182 0x12e613b83ae896f 0x12fe00380790c2d 0xc32268c60d0891)))) (q (q (q (w 0x1bb42ad44d78cbe 0xe8a28ac31f0dce 0x102a2a4c29309b2 0x103c10341f983f2) (w 0x54c33f454d83e2 0x82430183dc8a9f 0xeac0b7835b0c53 0x1c061465f875e)) (q (w 0x1b4e18a85168ccf 0x157a30dc18f0c35 0x134410245158a2a 0x7cc25e83ee8deb) (w 0x7cc2ab46ff8aae 0xf0437f471787de 0xc3c2b385690dff 0x15540e683d88e33))) (q (q (w 0x158c052835d09f2 0x1b9c28a84850d6a 0x1c5c26086010e32 0xb0c163830f0aca) (w 0x159c2b483c10a2e 0x15562b082250ad6 0x15a428b830f0dfd 0xa322b1c56b0ace)) (q (w 0x2741bd86ab0702 0x145424286b50546 0xb1c2aa85630dce 0x15562b082250586) (w 0xfbc24e83b50611 0x12ec31d847b0ac7 0x3040f9860d0992 0x145c2b3855708f7))))) (q (q (q (q (w 0x1c5e1da83ee8dff 0x157c2b5830f0dfd 0x1c6612f828c8dff 0xa8c04e86ab0a62) (w 0x121417080210da2 0x155437f86e70a2a 0x89416382c30596 0x18e41f740218ac2)) (q (w 0x12161e0831503f6 0x125228ac01b01b9 0xdaa298c36b0006 0x18da1b5c4230926) (w 0x145c33786ef062a 0x13e42b581d90782 0x15562af85670ad2 0xe361c7838d0c21))) (q (q (w 0x18460ec81f10c9d 0x18de1f381c30ddd 0x1c2a2a7c54f0755 0xefc1f3463986de) (w 0x1bbc1f786ab8386 0x12ec28b831503f6 0x894180860d0892 0x1bfe2b585550ac2)) (q (w 0x158a38dc1f10989 0xe922b1c3150182 0x1c76104840f881e 0x157a37fc6ff0abd) (w 0xe922adc55b063e 0x196433b83ef0316 0xc54103844b089e 0x62e28b856b0cde)))) (q (q (q (w 0x62a207c40f040d 0xca4149855f09b2 0x156c18086a90aca 0x89401085550dfe) (w 0x1fc25f40218ac2 0xb9225fc2b50317 0x1e415a44d9803a 0xe4a2aac2e305be)) (q (w 0x90c1d54393892e 0x98c1404497848e 0x89c171426384ca 0xa06224820884cb) (w 0xb5a2adc07b0379 0x90c2aa45618452 0x8c42aa45658436 0x86c18d42318436))) (q (q (w 0xaac1dd46ff8432 0x1c8607c83b68e3f 0x4da391c1c30409 0xb8a392c4250862) (w 0x6a40cf47278146 0x892394c1c1037e 0xbe4112472b86ea 0x91438542f985fe)) (q (w 0xb2c367472d86a6 0x1cc61b7870d0e5f 0x17f616382730bf9 0x1cce10d83750d9d) (w 0x81239ac3970755 0x7c4103473783e2 0x132c25283b68e73 0x1cf60ef83e88e77)))))) (q (q (q (q (q (w 0x145a39fc14f030d 0x15ac369855708f6 0x1c1223dc5670abe 0xe92136c26d04de) (w 0x3bc1e745178a9a 0xabc2b0454d86f2 0x158634487348abf 0x6f2267c4cf0abd)) (q (w 0xd841c646d38e46 0x1c8e18d832886c3 0xd4a2b1c1f30ac5 0x27433947358466) (w 0x8d430e82e28e83 0x1d0e16282248c3b 0x1d1610d822d0aa9 0x3623a3c03f0519))) (q (q (w 0x14c14647498342 0x18fc13883aa8e97 0xa2a3a6c29d06de 0xa7434c428b84b6) (w 0x1c3e10c870e8d33 0xf72366c26f0d99 0x65c35243dd8c1e 0x1d3e16082b48c1f)) (q (w 0x8cc17180790dd9 0xd4c127837c8ea3 0xb6615782d88ea7 0x193a3aac2af05ad) (w 0xb2c11247578782 0x11ee243847a8eb3 0xf94164c2c9079d 0xf241e3838c890f)))) (q (q (q (w 0xc260608308878f 0xf2600f807901b9 0x4e6204842d0271 0xcb2216c1d90b01) (w 0xd9c1c644d189a2 0x69c1f7475b86ca 0x10220d3c1f7040a 0x1ce20b9c17102e6)) (q (w 0x812317c1f10c5e 0x5a23aec1eb039e 0x17c148475f8306 0x49408a816c8ec3) (w 0x1d5415786608ec7 0x1d96011816c8cc3 0x1d9e18085610d8d 0x157a3b4c065051d))) (q (q (w 0x18a226bc2af09ae 0x4522afc17706ba 0x9dc1bd46298252 0x1cbe39783e28ed7) (w 0x1536367854d0da1 0xf2616f83c905c5 0x70c1de86fb0951 0x1db60e081bf031e)) (q (w 0x7bc1f981c90d49 0x19460e486508d4b 0xb8a3b7c6530411 0x1dc070474f8e9e) (w 0x1b5430f828e8ee3 0x81230fc2350d8a 0xfcc0f781c90ca6 0x19461f986508ca7))))) (q (q (q (q (w 0x5b2362c10f037d 0x187a36ac0df01ba 0x1d8a30fc0650146 0xa3c1468233008e) (w 0x1dd60e4876e8ee7 0xd4c1ac81290221 0x4a603182368223 0x13da11bc0950ca5)) (q (w 0xd621a9c503013a 0x8cc08843598466 0x49c0cf81bc8223 0x194e394811301de) (w 0x40608381010d15 0x6c2083c3f30edd 0x1cd42ed468b832e 0x1c523b7c33d067e))) (q (q (w 0x10cc0ae471582ee 0x1dde12e828c8867 0x93e127824705c5 0x1de6224843b0361) (w 0x1ce2132c2e704c9 0x26c319477b82ea 0x2c05446338142 0x18cc069477d800a)) (q (w 0x6ec05087708c67 0x21405c477f837e 0x1e0e1b783548f03 0x1dd61f980950ee9) (w 0xc7427286e902ea 0xbc43ab85d48f0b 0xac1c64787863a 0x2d405b86eb057e)))) (q (q (q (w 0xf9c1f282e706de 0x15042e683bf0346 0x11ac14c47898b3e 0x154034838d042e) (w 0x2dc2e780c50056 0xae18c8317016a 0xbbc354838d0dd5 0x16ac321802b05ce)) (q (w 0xc742cf85410b9a 0x1b82015c317061e 0xac1f740558322 0xae18e83f30f12) (w 0xd6c1b783a10dd5 0xac1f683bf07ca 0x7ec3c385d700aa 0x196404a8651063a))) (q (q (w 0x19dc226841d0896 0x724104844f082e 0x1ba42ec817507e6 0x3f4372852309ca) (w 0xae18e8785020a 0x148c0f781750cb9 0x1b84069805309ca 0xfcc04d81bd00f6)) (q (w 0x150c06186b280ab 0x15d43bf80fb00aa 0xae18e85ab0056 0x1934004800f0db1) (w 0x28404d86d880ab 0x17541e085d880d3 0x17540cb86e0818b 0xc5e0cb86a48533)))))))) (q (q (q (q (q (q (q (w 0x148c04a82990d49 0xa6637086e9063a 0x18ac0f280fb0d91 0x77c02a81570262) (w 0x7f414c857500d2 0x6b42ec81fb0dc2 0x1124258852307c6 0xe2c14d805101da)) (q (w 0xe941ad81590a92 0x113c33b82a30dd6 0xa4c01581c30412 0xc741f984e502ea) (w 0xd44089446b8b56 0xca414780230e5e 0x193407d816100a6 0x142315c1590b56))) (q (q (w 0x1cc4076815704f2 0xe2c0b081010dca 0xfc41e2813100a6 0x79401c80d307de) (w 0x1bc03d85d903fa 0x1b8439481ef0d0e 0x18ac0e0818f0baa 0x7740ef80550286)) (q (w 0xc3c14c857500d2 0x1734326846b0652 0x148c0ac859f0a82 0x196422484b10c0e) (w 0x13940ba82090896 0xac0e183f3063a 0x4d416a85ce80a3 0xa642ba86e10eda)))) (q (q (q (w 0x96c14685d901a2 0x148c2cf85410b9a 0xb9c226841d0dd2 0x19343638261064e) (w 0x3ec1aa832b02be 0x824224860702c2 0x13940ba81c307e6 0x1441f085ab063a)) (q (w 0x1c3c18e85d50056 0x14436383270b56 0x96c14640558c9a 0xc9c2d5805500a6) (w 0x14632680510d8e 0x156151854f0761 0x175c2ea83c10c79 0x1442eb82f107b6))) (q (q (w 0x5d4104844d0c02 0xac0e184e50dd2 0x1022015c31d07e6 0x20c1d184030722) (w 0x2d414b8027010a 0x1461f985cf016e 0x175c17880c507b5 0x82422686010dd2)) (q (w 0x13940ba83f30386 0x1e040724085863a 0x341b681430482 0x101c0ee81df092a) (w 0x23c04985750006 0x15042e68051012a 0x70c018831d0b3e 0xa5c03640ed87a2))))) (q (q (q (q (w 0x406001845b0096 0x2dc04380830126 0x3b409183690172 0xc742cf85410b9a) (w 0x402043c1c30062 0x2cc0b0808300ae 0x32a059c1230236 0xe44058842303ea)) (q (w 0xa5c1d1806d04d2 0xdb424982170096 0xbac17782d30166 0xd1404283d1010e) (w 0x167c2a085cd0c9a 0x1ba4291802b0062 0x112c20f84490c0e 0x105c33b844d083a))) (q (q (w 0xfcc0e18209089e 0x12e18e84e502ea 0x1b6002825f0809 0x1bac015805d0096) (w 0x12e2d5815900aa 0x16ac042c05d0e31 0x12c043c3a50526 0xac0ac80550dd6)) (q (w 0x82422786770b56 0x13940ba83f30386 0x174036404b863a 0xd142d5802b00ab) (w 0x2ce1f986ae8163 0x21e1b780870dd5 0x2c437280b30bae 0x180433b804b06b6)))) (q (q (q (w 0x70c104844d089e 0x5d4374802b07e6 0x21a025c31d09ca 0x175c036835b07e6) (w 0x113c30086770166 0x1741f98209089a 0x5d437485ab0056 0x21e1ad831d09ca)) (q (w 0x176202ac0550b55 0xe9424f84510d1a 0xca2058c3f30526 0x89436383e70596) (w 0x1bac058828d04ba 0x175c02a836f06e2 0x19341ad808703b2 0x148c2d5802b00ba))) (q (q (w 0xc7427281750dd2 0x1ddc36340558096 0x17432683e9064e 0x15402585ab0056) (w 0x20c01385308097 0x2d405b8051042a 0x1af434e80290b9e 0x167c2a085cd068a)) (q (w 0xbc402e8031063a 0x16ac015805d00da 0x113c33b841d0a46 0x82422686010166) (w 0x764272817507e6 0x1ba418e804b0bae 0xa61e3863c804f 0x1bac1b383650a92)))))) (q (q (q (q (q (w 0x2cc1ed80270546 0x113422786010cee 0x175c17881d90412 0x139437481750096) (w 0x167c2a085cd07e6 0x9e2d58159063a 0x5b2015c245047d 0x10ec0da80fb070e)) (q (w 0x22c14686ef0892 0x1b9c034864b0392 0x190c01386410b56 0x18f418e85230dd2) (w 0x3ec20984488063 0xfcc0f78237040a 0x1ba429186e10392 0x190401880d30176))) (q (q (w 0x9c3738643063a 0x7bc1f986d28097 0x30c03d85230dc2 0xc4069804b0aea) (w 0x9c321831d0c82 0x86c122872280a3 0x43c11f821900ab 0x12c40f4813102da)) (q (w 0x7bc00380510892 0x12c2ba86e10186 0x148c01880d30176 0x19042d586e7051e) (w 0xc6321831d004e 0x34c3be80550905 0xa3c018804504ba 0x1b9c3218641051a)))) (q (q (q (w 0xc618e85ab004e 0xbc410486030d41 0xd82025c3f303b2 0xfb41d2819306be) (w 0x196433b86e103ce 0x112c22780bb0962 0x34c2ea81fb0892 0x6e41df85d90412)) (q (w 0x175c1f483e30386 0x43c1bc86e50096 0x3ec3ba85750216 0x167c2a085cd07e6) (w 0x9c37386430c82 0xa7c14986e90a46 0x193432482b9064e 0xc415186eb0302))) (q (q (w 0x12e18e84e50b56 0x4b4095832707d1 0xa8c0b6814f031a 0x1b9c025816b0062) (w 0xc7401386410b56 0xd9401440518c86 0x19dc05983db0746 0x824226844f0c02)) (q (w 0x1442eb81d905e2 0x5ac0a7818d022e 0x1bac0c0804b02da 0x1ba401882930546) (w 0x9c373864109ca 0xc742e685410b3e 0x9e2d5864307e6 0xa12014c3750755))))) (q (q (q (q (w 0xa541d240318452 0x14607981408097 0xfd202ac4010be9 0x14e2034c1f10d4e) (w 0x20e2c7800d0012 0x2406f80dd02cd 0xf428a4087801a 0x20a01ec16902ce)) (q (w 0x3c0434083801e 0x2c616182b4810f 0x2ce02d806101d5 0x5ac09d806101bd) (w 0x5b205ac18302ce 0x43c03340b7827a 0x184093811480cf 0x10aa05cc16902ce))) (q (q (w 0xacc11240cb814a 0x28c00e80d281db 0x45623685b68203 0x46e27883c109d9) (w 0x80a091c3c10ba9 0x7c0b5412d8ef2 0xcc41c4401f8032 0x74c17a838c8277)) (q (w 0xd741d0414383b6 0x6e61b783ac82af 0x8f20e9c6890651 0x76e15a8555000e) (w 0x7d62c082f109f5 0x184050810d0049 0x7f610d82a8804b 0x85639786cf0652)))) (q (q (q (w 0x1c0210bc1ab0375 0x59a11bc2df048e 0x1dc0cf403f807e 0x37203bc1bf0376) (w 0x17c3b9424180b6 0xfe01f816a84bb 0x2c2013c2d1004d 0xfec39c40b180fa)) (q (w 0xa6150802884f3 0xb6214bc3f70d35 0x4f43af4299863a 0x92612485648543) (w 0x18ca10ec21d0e65 0xc7c26742a98872 0x976002825c8573 0x184a169c3fd0c31))) (q (q (w 0xfdc24242d587ee 0xbae1fd868285b3 0x135a177c3f90a2d 0xcdc3ad4355863e) (w 0x69e1fd81a686bf 0x1d521b0c3ff0cbd 0xbfc3a24367863a 0xdb61fd862e86d3)) (q (w 0x1c521c6c3fb0ef5 0xc7433043918802 0xe861fd871a863b 0x157a034c3fb00d1) (w 0x163c04143c78802 0xf8600c84d88107 0xbaa1fcc10d0e51 0x105e2cc841383f6))))))) (q (q (q (q (q (q (w 0x18a220ec0050ccd 0xd32011c02306a2 0xe1c0b443518452 0x11ae03d819e8847) (w 0x67e0cf80070225 0x11b619f83410759 0x120e2dd82290bdd 0x11aa242c23d05c5)) (q (w 0x11ae06981bd0356 0x124e3bf810d01b9 0x125604d80a10da9 0x1b5224fc1f3052d) (w 0x26c2ad44cf801e 0x124c24a865b09af 0xf042e544d980ca 0x4f40b345158b8e))) (q (q (w 0x145e15783b6827b 0x179a0a1c2f30285 0x14c62f285e10782 0x24006800f01c5) (w 0x3c06e4541867a 0x152616283ce81bb 0x153e2fa83c10be1 0x15562bf83c10b01)) (q (w 0x15320fac1f50ae5 0x91435f455b8596 0x6f2172c2e105ca 0x12f414b455f813e) (w 0x65c0d944bd87ee 0x7740ef85408acb 0xb0c37686e88b9f 0x17f628486490bfa)))) (q (q (q (w 0x174361875109ed 0x8cc31f828f04de 0x1ba42fe81290a12 0x97c1a982e48253) (w 0xb96284826f0d9a 0x4c432c84450711 0x5d41c6868f0896 0x1b0414684f900a6)) (q (w 0x187419884fd05ca 0x13cc37f84d303f6 0x4a41f9830f05fa 0xb62222c6e9004e) (w 0x134c28784f302ea 0x144428286c109f2 0xd4c35c4445888a 0x1874222825f05ca))) (q (q (w 0xb9619186e9004e 0xbec14780d105c5 0xb94289422d845a 0x7ec0c0840e85cb) (w 0x13cc288835d07e6 0x134c37485130e06 0xa8c324850d0596 0x142c1728293053e)) (q (w 0x4a636e85090252 0x37a101c6470405 0x62206fc00f0012 0x4142f64189820a) (w 0x5dc10342e58b02 0x103e0ca81b686a7 0x140a13dc27b0739 0x934017439d8392))))) (q (q (q (q (w 0xd0c19f83e2805f 0xd0e1fd84d0849b 0x78a222c03f0efd 0xfec1f841e381e6) (w 0x130c228827889a3 0xe2c29081f309a2 0x74c187816f092e 0x89412383b1048a)) (q (w 0x9162e086890dae 0x4220fbc1f703f1 0xaec1584109802a 0xdbc1f241f9860a) (w 0xac62128392848f 0xa8c37e821b0489 0x22c05d865a848b 0x10ec258856503ce))) (q (q (w 0x60402542bb832e 0xe4e2d5860c860b 0x59c0b785ab0685 0x1a2c0f280fb0262) (w 0x112421d84b10576 0x65c0f883fb040a 0x16242b9839d0b8e 0x6e00d86288577)) (q (w 0x102215ec2bd0795 0xefc38f43cb8852 0xaee15d85ca8853 0x138a24bc1770741) (w 0x10cc19644d182ea 0xd8c13f822a8867 0x117406d834b069e 0x101c00184090912)))) (q (q (q (w 0x12340da80130806 0x65c0c881950876 0x80c22481350266 0xd0c1968433025a) (w 0xe7408281f107f6 0x172c29e85bf0b3a 0x65c2e3401389a2 0x12c40f8857303ca)) (q (w 0xee206dc32d0892 0x122c07280f9078a 0x3f40388003080e 0x65c34585650206) (w 0x4d409985c70d3e 0x10ec25884a101b6 0x16fc2ce832d0892 0xe740f885730a7a))) (q (q (w 0x172c2b984d10026 0x4e2c482bb0aba 0x3e41dc82bd0779 0x102420584270956) (w 0x3e41e183b880e3 0x57206dc48901ca 0x4c41b640e58266 0x7740ef853e81fb)) (q (w 0xec41cd872a8207 0x1cc3a4412d875e 0x1dc2039c1e903ca 0x1b140dd803f003e) (w 0x1b8c2c4401f821e 0x4ce0c084e2807f 0x140a09ac5c50742 0x7a0c8c20503b2)))))) (q (q (q (q (q (w 0x9e4102816f0386 0x19920cac1f107f6 0x4c2c486e301fa 0x6d616c852081fb) (w 0x6ee2e385c90b7a 0xd6c15881d107b1 0x52412583ad022e 0xe2c13481bb02de)) (q (w 0x1964300829707da 0x17042df844b089a 0x16240f883fb0a7a 0x6441cf85c70b92) (w 0x17242c481f107f6 0xf640a18502822f 0x196430083ed0c12 0x16fc2ce844b089a))) (q (q (w 0x9e20a1c35d0a7a 0x45c2e281430266 0x172c0f883fb0a2a 0x45e2e185c90b12) (w 0x16f414b83150a41 0x65422586590b8e 0x7c4009855d022e 0x45e2e485890b96)) (q (w 0x16242e584d10741 0x16f426881b48267 0x45c2e585c70b92 0x50e1d085ca822f) (w 0x1c3c1d783810489 0x158c29041918546 0x182c25d841108fe 0x16f40c8839307ea)))) (q (q (q (w 0x5bc2e385cb07f6 0x2d20a1c5890286 0x1aa4081823b000e 0x198c397821d07d2) (w 0x50c087836f0ece 0x4d400981170b82 0xc2a05ac5890b96 0x127412983ef076a)) (q (w 0x11e432c8405062a 0x112c08685210962 0x40c10280b70892 0xfec03684d90386) (w 0x16f42e385cb03e2 0x2d42d580650dc6 0x2de2c48013022e 0x2dc08786ad01f9))) (q (q (w 0x172c05a85ab00ca 0x4cc2ae40b58026 0x15c10140b7816a 0x2240ea80ff009a) (w 0x118420d8425082a 0xc2c0cd825908be 0x9ac019814d076a 0xfc40c98199057e)) (q (w 0x31c064836d07de 0x148401f8315093a 0x12c423c841f0cb2 0x134413c84490896) (w 0x16fc2e385bd0c86 0x172c0f883fb0a7a 0xce05a855d0b12 0x42c03b403f816e))))) (q (q (q (q (w 0x14ac1e0852e809b 0x2260ba844080af 0x2d6105820f05b5 0x19ea05bc48707d1) (w 0x13ea064c60d0892 0x131207ec695085a 0x3406f40ff82ee 0x40e082843481bf)) (q (w 0x43627781cb09b5 0x45e103820502ea 0x4ce29481fb0be9 0x136a09ac36f07d1) (w 0x1411e414382ea 0x6460f784d4829b 0x114a07fc40101fd 0x64e0068009001e))) (q (q (w 0x37a0cac4c307dd 0x17740c940df829e 0x1d4c118837c829f 0x64e1a282330ede) (w 0x3720ccc23305c5 0x12a06ec00d0012 0x1da025c1790c42 0xba03bc707033e)) (q (w 0x55413d402f802e 0xc6190803082ab 0x15820bcc4010609 0xff40ab419b8442) (w 0x67e19c82b082af 0x4b20dac20f03f1 0xc7c233412d81ea 0x2261ff80888377)))) (q (q (q (w 0x1d3a070c05d01c1 0x14ba0f4c3e1003a 0xa5401841f98182 0x2d605a859c8407) (w 0x8ae29380c10ba1 0x144a118c2f10a19 0xc5402b423b8782 0xfb409183f107da)) (q (w 0x1b602f806c8247 0x59609d81650519 0x132122c2530711 0xc5424f404d81de) (w 0x9660ec83c68497 0x4ec14681530cf1 0x4fc12f805f02d2 0x7de0fb845a84d7))) (q (q (w 0x9ee0e0807f0e51 0x121213fc09b0cb5 0xa5e15a821b0582 0x1ada023c0470e8d) (w 0x1fc3844297852e 0xaee1f986848563 0x159c2b5866f0ead 0xaee33482ba857b)) (q (w 0x18c013841d0551 0x10e215fc0050b56 0x16ca160c2bf083a 0x7a2178c5d1063e) (w 0xc7c2da41e9800e 0xc7c27243058ba6 0x45418f80c48617 0x4562638692818b))))))))) (q (q (q (q (q (q (q (q (w 0xafc05381e90581 0xafe20b851a83d3 0xbaa160c0650da9 0x1c7215fc2bf0cd2) (w 0xc861f9835d03b2 0x814302819109b9 0x1ae407686b48323 0xafe0ec82be81db)) (q (w 0xfa1a1c2fb0e89 0xb642874363804e 0xb6628984f30a0a 0xb640ec82590579) (w 0x14b406082ba84b3 0x1d5a15dc5d70b2e 0xaf62f785eb0cd6 0x964226854f0819))) (q (q (w 0xb640ec82bd0412 0x63c17082e70576 0x9fc30b818b09d6 0xd8c05281e907e6) (w 0x5a41c3828c84b3 0x42c0f1818d064e 0xb8430b81c100ca 0x96403e807b09ae)) (q (w 0xd8c05281e90856 0x1b44162854c80f7 0x1ec17e824d05c2 0x1ee1b18343014a) (w 0xf40c681530275 0x1140218653024a 0x1ec005805d0872 0xf60f48363014a)))) (q (q (q (w 0x1a82022c3f30321 0x12341ae834d04ca 0x1ee22686010892 0xbf410a824f0a99) (w 0x16e403d80448217 0x7040e180fb0216 0xa5c159807f0562 0xbc418280a50d6e)) (q (w 0x7a401e85b10b56 0x1ee1e082be807b 0x42e19f83410755 0x496361839706f5) (w 0x1ae4151810b05fa 0x63601e8363014a 0xa3430b818b01c1 0x1aa417086cd0d82))) (q (q (w 0x29435c810b031a 0xf40f482a306c6 0x62e0fd864e81c3 0x162a0c6c0e10b55) (w 0x16ea0c8c587063e 0x49210ac5d9063e 0xca417d87050b62 0x496070818d007a)) (q (w 0x16b428f84b30b0d 0xb8c37f823c84b3 0xbec3b586c284cb 0x16c4092826505fa) (w 0x38401e81e9014a 0xc9c1714125831a 0x494153823d014a 0x7a401e80e1031a))))) (q (q (q (q (w 0xf240718358807b 0x1b0a070c2330ea2 0xa3c02080e10516 0x7a43b7863f0466) (w 0x1061b1803d068a 0xf6a071c30b09c1 0xfcc2268601018a 0x1b740ec80e30c0a)) (q (w 0x16e4182832905ce 0x49602083630e0a 0x10e4033c0670381 0x2c03f8066831b) (w 0x2c416182b50872 0xf40f4832305c2 0x4941b18041014a 0x147c18f852280cf))) (q (q (w 0x7641cb83608163 0x1c1402085b90dba 0xd8c19486c305ce 0xbaa092c0670216) (w 0x7ec2dc80c503b2 0xc8c05881290e62 0x4940208215061e 0x10601e80670216)) (q (w 0xeb431881e30cfd 0xcac1c5835b037a 0xedc1f683d9031e 0x128432c86010d26) (w 0x1124225844d0baa 0x76417586ef062a 0x7ec38685b9018a 0x2c436e82ab058a)))) (q (q (q (w 0xa9434486c305c2 0xf4052804107e6 0x102033c2150b62 0x1fc0c64125864e) (w 0x7f415a800b00fa 0xb8402081e900ce 0x2e01e80a5024a 0xa6c3b782330d95)) (q (w 0xf41a280a50016 0x183a005c3630082 0x1a041f6403d87e6 0x454196404187e6) (w 0x41a033c1cb032e 0x15ea03ec1cb020a 0x2c2be84fb0642 0x45612d86c280ff))) (q (q (w 0x382092c3970d85 0x63630e863f04be 0x15a40fd82e50cb9 0x2c1f985f90a5a) (w 0x9dc31f837a83c7 0x156c36841e984de 0xe24023814083fb 0x894079826f04ee)) (q (w 0x193a023c2cb079e 0x1120a0c54f0266 0x1160a086a10c06 0x17c4294849b0b25) (w 0x149c24d85908283 0x3140c542338bd6 0x4941b0418b842a 0xaf2092c2e70216)))))) (q (q (q (q (q (w 0xb9c0c54045808a 0x2c2b886dd039a 0x112132c0b10b72 0xca2022c2e7024a) (w 0x314175412584ca 0x49418780b103f6 0x15c42dc81cb042a 0x3f437741258016)) (q (w 0x19f42b442658016 0x20a13fc4ef0bda 0x3ac0738457062e 0x22c04e84470a6a) (w 0x214005861d05c2 0x1d8a041c3290252 0x1da436082350706 0x48a073c00b00ca))) (q (q (w 0x1662091c3f303f6 0x17dc2f781050d16 0xfac09180568517 0x112c21d86590516) (w 0x15e1f980890892 0x46c278841309a9 0x160c2aa83ea8113 0x19ec225865900ae)) (q (w 0xdec1c580e70042 0x2240c683f303d2 0xc3c00580fd024a 0xe1c3b140578652) (w 0x22600580650d82 0x159c2b580670aad 0x4c4170815f0556 0xa341c4805301a2)))) (q (q (q (w 0xcc4194826f04ea 0x19e0c6861d0112 0x20c170809d01d1 0x1462041c61d010a) (w 0x160c2ba857f0496 0xb0c18d80670ada 0x112c30386590106 0x22427582090892)) (q (w 0xca400583f30c3a 0x19a42cc4067831a 0x3f402b806681cf 0x78a02bc1250016) (w 0x20c04486cd0e96 0xdec2f981810c3a 0x112c32c83f10716 0xca418783f304ca))) (q (q (w 0x6342fc852d03f6 0x15e02b84ef024a 0x15c11082230635 0x18fc02240578652) (w 0x2c07e8125022a 0x11413f8580808b 0x1b0431f800b01fa 0x49408a828d00a6)) (q (w 0x114430284e6808b 0x7342ed86a1096a 0x42c284814f0e6a 0x3d419f85e50af2) (w 0x11407b833d01e2 0x494005805705ce 0x15e04e80ec808b 0x1752022c04506c5))))) (q (q (q (q (w 0x492033c5b7063e 0x9c0198045045a 0x15a417281068067 0x102022c00b0b02) (w 0x8d439340e983f6 0x3c40f0867481eb 0x1cc409d40f181ee 0x5e417083050d9a)) (q (w 0x79412c808b0262 0x19c0c88197062e 0x16c42d5872f06b6 0xe2c22786770962) (w 0xfcc225865907e2 0x1bbc224830f03f6 0x15c40e480b1042a 0x38c19186ff0016))) (q (q (w 0x1cb2071c0330252 0x1c142d540f786de 0xe22071c03301c6 0xf9c13a81e100a2) (w 0x1b3416180470636 0xcc404280830112 0x1cbc07a873106ee 0x2c07880e306d2)) (q (w 0x7f2023c3230066 0x38c1b48047031a 0x2c01980f10646 0x11e00580270026) (w 0xcc023870506c5 0xf340f083e88067 0x11e386837306de 0x149c2c880c10465)))) (q (q (q (w 0x30424d40518ba2 0x22612182de8107 0xc6425081b50d25 0x112404682f50672) (w 0xc5c0c580e9057e 0x85401380b10dde 0x19c0cb80c5039a 0x16e40c8800b0ae2)) (q (w 0x40411e40c58dba 0x122c1de80f9068a 0xb8417180030556 0x2ec05e80d50b3e) (w 0x1274045808d0122 0x65c01e849b0d16 0x12c425080670492 0x81405884490876))) (q (q (w 0x31417e81c903e2 0x1b742d585710322 0xcc00583f3042a 0x116c05e800280cf) (w 0x9a404680910d0e 0xf429282f305ea 0xccc30882eb0082 0x65c0f885a10a8a)) (q (w 0x15f2001c00b0af2 0x113c33b83a30282 0x4ec275838b0412 0x10c12f86bb0ec6) (w 0xfcc05d80c3019e 0x4c01982a30526 0x1aea01ec00b004e 0x64c070838500ba))))))) (q (q (q (q (q (q (w 0x10607a80330546 0x154c22b831500f5 0x10e2a1844708b2 0x11403f807d00a1) (w 0x34c01084eb0116 0xa4c1f9805d04d6 0x19c14f82a30536 0x11600580fd0066)) (q (w 0xf4022804309ed 0xf600580fd00ce 0x163c28480030bc1 0x15c2f285e70a62) (w 0x3d407e8041007a 0xcc033829b064e 0xe00580270026 0x20a01ec06301a5))) (q (q (w 0x14d422b84f70392 0x2c2a18539088e 0x10e08280508083 0x15b428c80c10d2d) (w 0x57402185830aea 0x82422486070016 0x55409d404387e6 0xbbc2b640458092)) (q (w 0xa4c00585830afa 0xbbc28640498066 0x1240e4851309fa 0x10c0e183e906b6) (w 0x1ad406680450262 0x1c0c01084eb058a 0x17412f86bb04d6 0x93402b86490082)))) (q (q (q (w 0x4c00182fd01ea 0xa4c00583f3004e 0x19c14f82a30536 0xfec2cc40038066) (w 0x86001860c8017 0xf22013c1f90bb1 0xc1d040238046 0x7400c82e28067)) (q (w 0x29421c82e3047a 0x10613984b8803b 0x1cf2021c2730ed5 0xd740bc404586ee) (w 0x30c0a682e28093 0x131200ec01d014a 0xffc2fc40518006 0xc37a405787f6))) (q (q (w 0xc07e86f480bb 0x19e1fd85d880c7 0x1c0202ac3fb00a9 0x15f203dc2c3058e) (w 0x132a03ec5e9020a 0xc36f407f8006 0x2361bb83aa8107 0x1ee380807b03b5)) (q (w 0xc1a048c00305ad 0xc16d40b18006 0x316001830c817b 0xa12066c0030505) (w 0xc14340d38006 0x38e00185fe81c3 0x1892074c00305a9 0xc1fa40f18006))))) (q (q (q (q (w 0x3f600184c881f3 0x1332080c0030c15 0xc2b141078006 0x46e0018262822b) (w 0x1a2091c00308f5 0xc18440698006 0x4a6001873a824b 0x1be20a0c00305a5)) (q (w 0xc25e414d8006 0x5560018442829f 0x40a0aec003092d 0xc37b41038006) (w 0x3fe00180fe82bf 0xf72025c0030095 0xc05a418b8006 0xe00180c8816b))) (q (q (w 0x48a064c3fb0bed 0x14c02c818d82d2 0x64e1fd85ca8323 0x144a0dac3fb0b05) (w 0xfec2f741cd87f6 0x78e239809083b7 0x13c20f4c3fb0bcd 0x7e61fd85bb00b2)) (q (w 0x8020fec3fb0b75 0xb7a073c3fb01ce 0x13c2100c6d70d9a 0x6c0b4421587f6) (w 0x10418d401b82ce 0x6b42a4404183a6 0x6e20b3c70d026a 0x784023812b06fe)))) (q (q (q (w 0xb0c36084be808f 0x5a605282e10d9a 0x70c0b7801f0245 0x7e1038353040a) (w 0x19ca0cec19d0abd 0xdd43a1409f813e 0xde20e9c3e907ce 0x85c1234223849e)) (q (w 0x54c378421783ba 0x12b430b41538e26 0x54e1518152845b 0x312119c2af0105) (w 0x1d9c3864235855e 0xdbc3b3423d86de 0x15c12d86c68487 0x3bc164424783d2))) (q (q (w 0x1bc433f818707ca 0x1bf4360836f02a6 0xa9418182fd048e 0x1540f480570d8e) (w 0x54e013859881df 0x19c3898483063a 0xb9c064830f04ee 0x1b1c15282fd0326)) (q (w 0x3bc02a81e900ae 0x19c15781e2848f 0x16c01d816d01f6 0xddc0a8804f030e) (w 0xeac1d7827d06b6 0xbf40c982e70192 0x7a402b86c7054a 0x124c091403b80aa)))))) (q (q (q (q (q (w 0x120c1cb803a809f 0x3bc17e81930bde 0x7a402b86c7048e 0x1540f4824300aa) (w 0x54c1aa403b80ae 0x9c438985ef00ce 0x3bc0fe803b04a6 0xbf40c982e70192)) (q (w 0x7a402b86c7054a 0x1aa201dc3fb00aa 0x15401d81e90e5e 0x70c07340ef80ae) (w 0x5bc02b803b07ce 0x114413782250596 0x1bf412980b10902 0xabc18787310546))) (q (q (w 0x3bc1ba80670192 0x1aa40f480570326 0xeba073c03b00aa 0xdd437e80e70702) (w 0xa8c354873101de 0xec02b805503d2 0x25604a81cc81cf 0x31c05e80ab0399)) (q (w 0x120423e842108e2 0x14bc0138125063a 0x19c15783fb0cd2 0x8a4187800b0192) (w 0x7f40f4873103b6 0x64c01d832901ce 0x902013c05700aa 0x8b40e08081004a)))) (q (q (q (w 0xb341dd80cf031e 0xbc0ee83bf0a92 0x6d402283e907c6 0x11c405e808b012a) (w 0xc423184650946 0x3240ed82390452 0x39c0fe819300ae 0x15434482a70526)) (q (w 0x9601d805303d2 0x5bc0c181610245 0x49c2a08399075a 0x34c113835701f6) (w 0x12a425384370c6a 0xfa4385832b076e 0x9438683bf079a 0x7f401d80570192))) (q (q (w 0x1a24153829301ce 0x14c0f48055004e 0x941578066804b 0xb3a012c1930192) (w 0x1ca40e083df00ea 0x2540da81bf04f6 0x1a2401d8057064a 0x2f404581e900aa)) (q (w 0xd3407d8067055e 0xc42328471091e 0xd6c1b781db0452 0x15c0648053004a) (w 0xa4c07381fd0326 0xeea012c055004e 0x10fc25185650d56 0x65c05e847708de))))) (q (q (q (q (w 0xec02b80c9012a 0x1dc1508086805f 0x4d41f383a9079a 0x133a018c04507d2) (w 0x26150800d0012 0xd9c056817500d5 0x119420c8471017a 0x48c0fc80d308d2)) (q (w 0xc40ee81cd0012 0x7f401781b5008a 0x7a4344829301ce 0xec0128027042a) (w 0x64c03382af0016 0x3602b80550192 0x12a40b781f90ca9 0x241db83ad0246))) (q (q (w 0xcac1bf80fb024e 0x4d41ab83bf079a 0x76c1b7870d0e16 0xabc00682270452) (w 0x15c064802500ce 0x39c0fe81930076 0x1540138689054e 0xaa4011400983d2)) (q (w 0x48c09f816b0186 0xb4402981f90322 0xea415981fd042a 0x1a2438882c507c6) (w 0xec004821d0546 0x3602a805703d2 0x2cc09f802302d5 0x4c412240238172)))) (q (q (q (w 0x191431a8163019a 0x48c082868b087a 0x740da81e10046 0xacc0ed81fd0526) (w 0xea409781d30386 0xb141d3800b07c6 0xcc415286890e22 0x24064821d0546)) (q (w 0x15402b81e90076 0x294023400b801a 0x59c09a83cd05c2 0xec004800b0e1a) (w 0x1540f4868900ae 0x3ac12e81228017 0x2740da81e10312 0xddc1ad81db02d2))) (q (q (w 0x804113861d0e5e 0x8740f4873100f6 0xb0c170808b00aa 0xca416583e70386) (w 0xec02b80090016 0x3cc032867e801b 0x1940c3401d83c2 0x8e1f383cf01e6)) (q (w 0xa3401181690039 0x34020822504da 0x1cbc1bb873100f6 0x8740f4800b0652) (w 0x15402b803b0012 0x894389870e8013 0xa02005c0290d32 0x76004800d8042)))))))) (q (q (q (q (q (q (q (w 0x82011c2af0179 0x2402e40258012 0xa60048204804f 0x41c006867707a9) (w 0xc600480fc805f 0x11e1de803b8946 0x3c202ac0090201 0x2f202bc1970012)) (q (w 0x24094406788ea 0x360bb800c80d7 0x41a03ac00900a1 0x2408140818c6a) (w 0x36200800c810f 0x3e204ac11f06d5 0x7bc0af40ab8012 0x60402840ad8182))) (q (q (w 0x7bc03a40b38012 0x2f6004807e8173 0xb2063c3c10299 0xd5c1478127002e) (w 0xdc411783e904a2 0xe5c00540178606 0x8e11480228017 0x1c8a016c29501a5)) (q (w 0xae015823f0436 0x1254036813f0cc9 0xfa2036c065014a 0x87c0cd40c98d8e) (w 0x5e14f8016819b 0xdea067c3fb0e6d 0x86402140d38216 0x39e06b87248087)))) (q (q (q (w 0x7a04ac3370129 0x9342a6401f8802 0x3be004820681d7 0x31a021c2210085) (w 0x1d140b440c787ee 0x2560b8809481e3 0x165a079c0810405 0xba07ec4fd03b2)) (q (w 0x7ec2cc402f8302 0xca2080c6690a36 0xca2069c0d305f6 0x8f43b380170eb2) (w 0x5e1b782a3019a 0x142046c3970119 0x524204410b89d6 0x81408e83f1034e))) (q (q (w 0x514073411f840e 0x39e0f381e50072 0x49607c84510c6d 0x41a093c0090465) (w 0x7bc28f41078012 0x4be0ec84f28253 0x71c0b980e50811 0x25c20740e5838a)) (q (w 0x2e10f800a812f 0x1d82040c0090101 0x28401e414584be 0x177c28b85be8293) (w 0x53619d83350b9a 0x5220a8c00707f1 0x1600380050186 0x1a42003c1810171))))) (q (q (q (q (w 0x68406d40198032 0x14b4080814e8187 0xff401784d481b7 0x36c18783290526) (w 0x14b409780e905ce 0x3742a08782805f 0x226044870081b7 0x4da06ec0b90a59)) (q (w 0x1cc06c84310002 0x73c0e480e7084a 0x3e402e80510822 0x5642ef854b0b2a) (w 0x143c2fb81fb0012 0xe00480028003 0x13b40ba866d00a1 0xe52039c5670012))) (q (q (w 0x5f400040d984ce 0x13b4028807302f6 0x17dc2ca81f30012 0xa8c14640018a56) (w 0x4be0d4865680e7 0x50209bc0090315 0xb9c00085110476 0x34a0a0c2fd0a16)) (q (w 0x14343448043072e 0x142436182fd0282 0x9e427e404385ee 0xfdc1eb84b508a2) (w 0xb9c00085130782 0x3341ad82fd0a22 0x1b0c1cb83af02de 0x33628482f70d12)))) (q (q (q (w 0x1c82069c1fb029d 0xd7c20482ad084e 0x7da0a0c3c10296 0x6940a080c70622) (w 0x129428384ff09ea 0xd9409083fd00fe 0xd7c21780c2818f 0xfbc1f68311071e)) (q (w 0x141c27f84f5018e 0x129401084bb0782 0xd9409083fd00fe 0x8425783d70a0a) (w 0xb9c00083c101d2 0xd1428486c304c2 0xbf428883fd0086 0x10e28980cd0a1a))) (q (q (w 0x12ec0e8819f07d9 0x1740bd817d0626 0xf04010814f00a2 0x7c400084d30a0a) (w 0x13d428883f709fa 0x13f2028c513073e 0x70c07c8451019e 0xa94044800903a6)) (q (w 0x144c02185090e0a 0x87403d405d80a2 0x176028804300ba 0x2435482cb0249) (w 0x3c427d407b8086 0x14c36084f90206 0x104136816f051a 0x874279807b044a)))))) (q (q (q (q (q (w 0x17435482a30012 0x10c284850b00a2 0xc5406940418a26 0x13cc00085110a26) (w 0x1bec0fd819480a3 0x2428984f3062a 0x4d438681c3077e 0x1414021804100a2)) (q (w 0x134c00384f28083 0x10627e80410a1a 0x1c5a021c00900c5 0x840aa80830976) (w 0x71407340218012 0x4f2028c11d032e 0x24104405d8306 0x1ee00483d680c7))) (q (q (w 0xfba03fc00907d9 0x241d240838012 0x30e00481148113 0x1d72063c0090571) (w 0x240aa40cd8012 0x3a600481ba81a7 0x12da025c0090095 0x2408b40f18012)) (q (w 0x3ce00480f281f3 0x2b2081c0090215 0x2408f40ad8012 0x42e0f780268013) (w 0x14d208ac1c9004d 0x5bc03a40cb8196 0x4760128448822f 0x14640f782fd0085)))) (q (q (q (w 0xa642ba40438ada 0x4c173805508ea 0x7ec004411f8086 0xc5409380bf0806) (w 0x13ec04780930aea 0x15bc2998577023e 0x9425d84490a32 0x2602180130b06)) (q (w 0x10e225865900fd 0x23e28f810b0b0d 0x6c2049c16f0371 0x1c205fc1b30212) (w 0x6b406d407183da 0x6140c181350e1a 0x19e033805481b7 0x3de31c80f70439))) (q (q (w 0x139a084c1f10bcd 0x11b2085c1090166 0x42408585dd022e 0x29c0a841098b1e) (w 0x42e0068592814f 0x1b52077c4eb01dd 0x1e405182dd028a 0x47e03c82b700ca)) (q (w 0x14e4381869500ad 0xe1412f81110196 0xadc05182dd0522 0xa8c14f80790116) (w 0x4324811f058a 0x2a202bc10901a2 0x34414740a380f2 0x28a054c05705ba))))) (q (q (q (q (w 0x15e02b80a90032 0x1e402b80a5056d 0x1e6084822480af 0x1a22051c1090511) (w 0x42436340a98212 0x3e084800e8197 0x1d9a068c10905f1 0x42430f41118212)) (q (w 0x3b608480ec823f 0x32206fc10901bd 0x42400b40c98212 0x2e084800a802f) (w 0x66206dc10901b5 0x34402bc6ed00ae 0x14413c41098e9a 0x1a8a090c1f1019e))) (q (q (w 0x401d820f0422 0xf04035403b8b0a 0x19a092c20f0422 0x4e2033c20f0416) (w 0x30428e4127828e 0x4e6107820d018a 0x11a040c08101c1 0x11e000820f0422)) (q (w 0x38601381fb0b51 0x206106820b0101 0x206040805909bd 0x13fa070c0e10a39) (w 0x11d404880e1015e 0x83c105806700aa 0x4dc0d1809480cf 0x11c035801d001a)))) (q (q (q (w 0xbf42d384ff03b2 0x19c2ce805705ce 0x14ec10880810b36 0xd140008213041e) (w 0x29431340678ab2 0x2f40c7848f069e 0x168c108820b008e 0x20601d856f00ce)) (q (w 0xf4c1ad83e30b4d 0x123c048834905ce 0x1ac05e8475077e 0x83c108820b00aa) (w 0x167403385a30002 0x49400040678102 0x4e2040c5a70b52 0x15bc00f844908f2))) (q (q (w 0x173c05b40918076 0x1e0c02e836f042e 0x7c42cf80910b4a 0x43c2c280810b52) (w 0x19e033803b0ade 0xf8c04582fd0169 0xd2407d835b0382 0x63c1df848f069e)) (q (w 0x11c03580bd08ea 0x82c03385a300aa 0x204000820f0422 0x115201dc03b0ade) (w 0x2c406280350236 0xbb4174825501d2 0x14a201ac03b055e 0x34a023c1c901e2))))))) (q (q (q (q (q (q (w 0x19e06080f10c36 0x9422485290266 0x1124023850c80d7 0x26c0354047804a) (w 0x11c2be406b8ba6 0x100a023c59300d6 0x604086403b8076 0x2ac22880750052)) (q (w 0x206087821680d7 0x13c2048c1c3004d 0x2840a84095819e 0x79401c81e6815f) (w 0x2c609786c48073 0xbe297802f0a51 0x5ac0b6812b01bd 0x2de0c18122816b))) (q (q (w 0x142062c1f10229 0x1124090405183fe 0xc6018863b004a 0x2fa05ac0b50d89) (w 0x2c405a40bf8796 0x76407840b1821e 0x37e0808026816b 0x180c03d40e18386)) (q (w 0xeac0b7835b04f2 0x1ea074c3c1075e 0x114430082790de6 0xe2c03f84c30982) (w 0x1ee1e081f101d2 0x1aa03fc0b10245 0x1ae28c857d03de 0x55c044814b01b1)))) (q (q (q (w 0xd740e881d703fe 0xe2c02180288113 0x10e0bf80628053 0x10a00fc11d003d) (w 0x7740ce4043838e 0x2c617f821c80c7 0x6e2026c1df0099 0x7c40e183bf0052)) (q (w 0x160c09a870d01b6 0x1d943b140298012 0xc5401040d98522 0x13cc06185048043) (w 0x17e406185d681b7 0x4fc09140c38b2e 0x186030812281d3 0x48a086c10f0245))) (q (q (w 0x17c091405b80b6 0x196032812280bf 0x48a087c1590225 0x1d8c0914113865e) (w 0x4760ac86528237 0x48a08fc11f0245 0x1da409141218cb6 0x4ae3188122824b)) (q (w 0x1c1a097c4450245 0x56403b413382b2 0x4de0b2812280ef 0x48a09cc26b0245) (w 0x56439f413d8846 0x6e00d8122827f 0x40a036c06d0245 0x174091410382b2))))) (q (q (q (q (w 0x3be0ac80ee80bb 0x48a0a0c2c10245 0x2bc09140818102 0x1360268122815f) (w 0x48a06cc0d90245 0xa409140a7814e 0x48e06d85128053 0x5162f180310001)) (q (w 0x17e206fc1cb01bd 0x51606f8597028a 0x11242fc81f101f1 0x165c0d78145004a) (w 0x10a411b40df81be 0x137207cc3e907ce 0x49a0a2c01d0302 0x16440438623006e))) (q (q (w 0xcd41dc40378a6e 0x26401d40878676 0x71401b4127812e 0x42c0bb80ff0086) (w 0x94224858d0b26 0x3e201bc0ab086e 0x60427840f985fa 0xe44289410b803a)) (q (w 0x51e012844902ba 0x3ac04e821f01d9 0xbf407a83690282 0x40408a8040813b) (w 0x5140e484fc81d7 0x72428940ed8b26 0xc42fa810b01eb 0x65c05e84a5010e)))) (q (q (q (w 0xe401d40ed81da 0x3940db80970132 0x1f400981f1019e 0x51c07585f50a8e) (w 0x10dc0128449035e 0x21c0558411087e 0x2f42528037032e 0x1a2a01bc00101da)) (q (w 0x10fc2f7810501ea 0x3a406c403b8156 0xeba02fc25f00be 0xe5c14e825b026e) (w 0x5043a0807880fb 0x25e08f80b101a2 0x6600c841d0079 0x1bfc00c8097047d))) (q (q (w 0xa8c0d7805f024a 0x37c03e80cb0d52 0x5d426e4037806e 0xf62cc851b01c6) (w 0x104423f80c501b5 0x9405580550976 0x401b803d0076 0x39409381b6806f)) (q (w 0x17e0808114807b 0x17c289407d89fa 0x1f40cb80870062 0x252018c0bd094a) (w 0x112407c81c30006 0x17e05e84a5004a 0xe406b815b0079 0x7c40198069019e)))))) (q (q (q (q (w 0x21c02f80130076 0x1044252807d032e 0x2f42248437087e 0x6bc01880250156) (w 0x4e000803701be 0x2fa018c1810039 0x7b40f5811901aa 0x10fc013801d0d16)) (q (w 0x2f425280870156 0x7140384037832e 0x17d400680ff0086 0x360cb80870aa2) (w 0x1044252808700a1 0x2ac05e803700ea 0x7c42894039832e 0xde01b80390392))) (q (q (w 0x129400681f10205 0xdc01280bd0892 0x4c1e8834500fa 0x38409a400d81be) (w 0x4c006836f0222 0x4b2006c00101be 0x1b403f4013816e 0x160c0608020806f)) (q (w 0x14640f780010aea 0xc2010c00d0ada 0xc62c984dd01fa 0x10401780b50185) (w 0x141405a8522805f 0x101412982350bae 0x11fc25d802f007e 0x15401284510822)))) (q (q (w 0x48405d80af0156 0x84032806d0062 0x101408b813c805f 0xbc09c8101013a) (w 0x40108065015e 0x2e40c084da8043 0x15b42be802f8a32 0x1ac2b64039801a)) (w 0x3b801a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,114),(1,3758481425),(2,13893034119),(3,62126366629905),(4,119309226369078),(5,1121528812729393357),(6,55),(7,98967590600851),(8,80273610948624),(9,9187564032779745599534),(11,136905372786895),(12,13960339591),(13,8597218666330316947502),(14,458800),(15,127005874855996),(16,131956832067630),(17,103367400792108542871592982),(18,413),(19,491576),(20,616566985867966638719412650030),(21,8486466158589552156806),(22,12322933991431280402446),(23,100063141912630),(24,16644964410),(25,8389091376),(26,31608697296444705490859237808514012121835503763462),(27,1040445325658144814),(28,1966262),(29,16644964534),(31,1753174),(34,1121528812863414441),(35,16107331696),(36,13577348635934461648913),(37,508963937799495697),(38,136901479964718),(39,828762946549137454),(42,428),(43,127008090284239),(45,9597706286),(46,132502762340398),(48,9597673518),(49,1121514516997644435),(50,13892706350),(51,96720817753091287584038941),(54,113811735633966),(57,132505044336782),(58,491568),(59,8486331036855224827951),(60,14228750536),(61,72845455040332552542552123),(63,1040432129304018990),(64,9187564043223428407342),(65,1711436585662906428),(66,13960339595),(68,7464233779847732961749695644246050),(70,1121528812326723753),(71,13825065016),(72,1515580),(73,1121528814205984817),(79,972895731307700371),(81,968387733030002838),(83,118209782013998),(84,16174973137),(85,432),(86,50031738830877),(87,12282028078),(88,136905372655817),(89,7583793169),(94,420),(97,114860719424555409096990749),(99,4243215057748501389391),(100,136904768585912),(101,16711885004),(102,175925820301337),(103,175930249535544),(104,136903762043084),(105,32989308665882),(110,136347495391280),(115,6368924221690545833409223779008552),(116,11476754478),(119,175937967063087),(120,175925820325917),(121,4169428079254035374094),(123,9187564043226314358990),(126,16643473465),(128,61),(129,16106618927),(131,424),(132,1121528813870309583),(134,127005875298350),(135,1035920284480225327),(137,11141210158),(141,8486322022506594091054),(142,8486326515111373619247),(145,14021083914121372983320),(146,114363102445614),(148,113254932652091),(149,1044962122311065646),(151,828762948562632750),(153,8486331036855090610223),(154,1121528813870317752),(157,129757808771242),(159,97318256050223),(161,100059182407727),(166,24832032869),(179,1121528813870317779),(188,1657386792259280913),(198,96768432914478),(250,1117010367546597430),(273,8855486620552029077654),(277,126450682781723),(280,1080930438539321431),(299,136903627784342),(331,8486470661086043586694),(344,116010826260627),(424,13208337187767973437478),(454,1441220604195102737),(520,3547451),(533,824241204979908742),(552,3547457),(553,1080944184179867760),(565,1103483076057677966),(570,3514711),(575,3514715),(584,136903694032953),(594,3449203),(672,124806650757288),(765,196819561537571),(778,3481959),(790,132506722082992),(794,3481935),(802,3481903),(821,15435874365),(824,13208413754460270542886),(827,3481969),(856,16106528815),(859,8486470663288824971398),(877,136904768684244),(916,100616455241874),(959,101167352037514)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2396633,get4 s2396633 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2396633 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x8401bc065006d 0xe1c08d40218072 0x19415180730032 0xa400040198042) (w 0x64006856d0042 0xa8c0fa807a807b 0x42c1800900ae 0x8400c803d0b02)) (q (w 0x1e200cc00d0ada 0xf605880d1013e 0x49412d80a30055 0x1b415180af00e6) (w 0x8603280190042 0x6601080370031 0x6426e80fd0005 0x9c0ec81228007))) (q (q (w 0x12ec02a847f0202 0x9400180010822 0xe342fc40218156 0x1124001802109de) (w 0x4ea001c019004a 0xa7404683af027e 0x47401e825b072e 0x1400c8109014a)) (q (w 0x40407740218006 0x64015c0250892 0x7bc0a18074806f 0xf6006856d0a32) (w 0x2443bf40418032 0x2c0658045021e 0x6404280210202 0xc02080050546)))) (q (q (q (w 0xdc0018017006e 0x1ca408682968007 0x1600180a7014a 0x13c02d80e90319) (w 0x33c005c16f0386 0x5e02385f50066 0x1fc030805b0855 0x1d4044801c8033)) (q (w 0x60426a40218066 0x70c018801d01e2 0x29435b82970562 0x2ac228803b014e) (w 0x12426e40318006 0xc2cb85870b22 0x17ec33b8020806f 0x86083861506ba))) (q (q (w 0xd4089806f0021 0x31c338801501f6 0x138427282290046 0x18d405780210302) (w 0x17ec02a847f08ea 0xc083861506ba 0x13bc0c080dc8023 0x19ac03a40118022)) (q (w 0x4400ac4e90302 0x5340838677006e 0x2f42528031007e 0x8c406340118076) (w 0x17cc2e98005007e 0x4402385b50bd2 0x15b2008c0030076 0x1b6a010c00d005e))))) (q (q (q (q (w 0x14052809f0446 0x72017c04d05fa 0x6040bc82e70922 0x161c2c584dd018e) (w 0xc601284990006 0xc27081290165 0x13540f78066806b 0x11ac1f2403789ca)) (q (w 0x74029835b0386 0xdc0c080f302f2 0xd401284990892 0x1c272401d8062) (w 0x7404580230a46 0xbc01f8031006a 0x4402a84750042 0x112400b4007802a))) (q (q (w 0x1c2be8593004a 0x17d2003c001001a 0x12a008c5930066 0xd1c0b04015868e) (w 0x13740bc8059005a 0x5e00185870b22 0xb40b080150cd5 0x7bc26a803500b2)) (q (w 0x40c3588677002e 0x1c08386450c6a 0x1e00386b10022 0x1c01c8101003d) (w 0x28408984528023 0x43400880470032 0x1e01580070072 0xc2c383510b21)))) (q (q (q (w 0x5631680c88023 0x434026805d0a81 0x15b200bc12b0102 0x5c003800d0052) (w 0x3f200bc00706de 0x40401381d90246 0x15423f80ab0822 0x30a00cc0250976)) (q (w 0x14b425d841108fe 0x6401280ab00aa 0x4c405685748033 0x5bc0e183e90036) (w 0x5c0f78075004e 0x342b680090a32 0x3c05480128037 0x1417e8063013e))) (q (q (w 0x6400d804d000e 0x16b418a8082800b 0xd2c07383b30b76 0x4bc00a80fb06b6) (w 0x1d40e181d502de 0x4a4280808f019a 0x161c2d785b30a3e 0x1124003801b0006)) (q (w 0x2ac20880250976 0x3e00c81070c2a 0x4406983510455 0x6f407d835b031e) (w 0x5bc0e1812f002a 0x6c0808075004e 0x41c30a803f000e 0x1600780050032)))))) (q (q (q (w 0x40403a800b004d 0x6400d80050136 0xf4002c019002e 0x4cc0d580768017) (w 0x3e003804507ce 0x32c0548397075d 0x5bc0e1800f0602 0x1c0808075004e)) (q (w 0x160058019000a 0x14640f780910269 0x1c006856d0012 0x1d41bf80928013) (w 0x1c001810101ee 0x95c17e81668007 0x240038003014a 0x8019000a))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h59 h61 h79 h80 h95 h96 h97 h112 h117 h123 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have good : Claims4 f s2396633 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u32 (R (R Z1627 u16 16) u31 31) 32),(R u63 (R u32 Z3273 32) 63),(R u1 Z12 1)⟩,⟨Z455,(R Z1979 u55 55),Z3741,Z455⟩,⟨Z924,(R u112 Z2261 112),(R Z3928 u76 76),Z924⟩,⟨(R u32 Z1202 32),(R u125 (R u117 Z2734 117) 125),Z4048,(R u32 Z1202 32)⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1740 98),Z3458,(R u65 Z129 65)⟩,⟨(R u79 Z555 79),Z2043,Z3833,(R u79 Z555 79)⟩,⟨(R u18 Z985 18),(R u63 Z2399 63),(R Z3950 u78 78),(R u18 Z985 18)⟩,⟨(R u18 Z1290 18),(R Z2881 u55 55),Z4088,(R u18 Z1290 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u34 Z1815 34),Z3589,(R u65 Z233 65)⟩,⟨Z628,(R u98 Z2145 98),Z3876,Z628⟩,⟨(R Z1070 u93 93),(R u98 (R u82 Z2586 82) 98),(R Z3997 u109 109),(R Z1070 u93 93)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2966,Z4117,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z343 79),Z1905,Z3670,(R u79 Z343 79)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2219 u111 111) u123 123),(R Z3906 u72 72),(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2654,Z4027,(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R Z1441 u76 76) u96 96),Z3117,(R Z4148 u121 121),(R (R Z1441 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 (R (R Z1631 u16 16) u31 31) 32),Z3327,(R u65 Z26 65)⟩,⟨(R Z483 u2 2),Z1985,Z3773,(R Z483 u2 2)⟩,⟨Z940,(R Z2299 u61 61),(R Z3933 u76 76),Z940⟩,⟨(R (R Z1232 u72 72) u96 96),(R (R u117 Z2749 117) u119 119),(R Z4054 u93 93),(R (R Z1232 u72 72) u96 96)⟩⟩,⟨⟨Z158,Z1763,Z3495,Z158⟩,⟨(R Z562 u76 76),(R Z2060 u72 72),Z3841,(R Z562 u76 76)⟩,⟨(R u82 Z1000 82),(R (R u112 (R Z2482 u111 111) 112) u128 128),(R Z3957 u78 78),(R u82 Z1000 82)⟩,⟨(R u82 Z1316 82),Z2904,(R Z4101 u126 126),(R u82 Z1316 82)⟩⟩,⟨⟨Z244,(R u98 Z1836 98),Z3614,Z244⟩,⟨(R Z695 u16 16),(R u98 Z2157 98),Z3882,(R Z695 u16 16)⟩,⟨(R u18 Z1089 18),(R (R Z2615 u55 55) u59 59),Z4010,(R u18 Z1089 18)⟩,⟨(R u32 Z1400 32),Z2978,Z4122,(R u32 Z1400 32)⟩⟩,⟨⟨(R Z377 u16 16),(R u34 Z1922 34),Z3688,(R Z377 u16 16)⟩,⟨(R u82 Z902 82),Z2226,(R Z3912 u72 72),(R u82 Z902 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2666,Z4032,(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z3122 u123 123) u128 128),Z4154,(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u34 (R u1 Z1669 1) 34),Z3339,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z520,(R (R Z2010 u111 111) u119 119),Z3789,Z520⟩,⟨Z964,Z2335,(R Z3938 u76 76),Z964⟩,⟨Z1236,Z2769,(R Z4059 u93 93),Z1236⟩⟩,⟨⟨Z194,Z1780,Z3521,Z194⟩,⟨Z580,Z2086,Z3860,Z580⟩,⟨Z1023,(R (R Z2538 u97 97) u121 121),Z3982,Z1023⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2910 u119 119) u128 128),Z4107,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z1850,Z3619,(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨(R u80 (R u79 Z755 79) 80),Z2170,Z3886,(R u80 (R u79 Z755 79) 80)⟩,⟨(R u82 Z1114 82),Z2630,(R Z4015 u126 126),(R u82 Z1114 82)⟩,⟨(R u32 Z1407 32),Z3071,(R Z4127 u109 109),(R u32 Z1407 32)⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1937 98),Z3719,(R u1 Z417 1)⟩,⟨(R u82 Z909 82),Z2233,(R (R Z3917 u72 72) u126 126),(R u82 Z909 82)⟩,⟨(R u32 Z1184 32),Z2681,Z4038,(R u32 Z1184 32)⟩,⟨(R u32 Z1504 32),(R Z3201 u61 61),(R Z4162 u121 121),(R u32 Z1504 32)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1735 98),Z3399,(R u65 Z125 65)⟩,⟨Z532,(R Z2032 u48 48),Z3826,Z532⟩,⟨(R u18 Z971 18),Z2349,(R Z3944 u78 78),(R u18 Z971 18)⟩,⟨Z1254,(R u117 Z2783 117),(R (R Z4064 u93 93) u126 126),Z1254⟩⟩,⟨⟨(R u1 Z211 1),(R Z1793 u97 97),Z3553,(R u1 Z211 1)⟩,⟨(R Z591 u16 16),Z2117,Z3868,(R Z591 u16 16)⟩,⟨(R Z1048 u53 53),(R u34 (R u18 Z2560 18) 34),(R Z3986 u93 93),(R Z1048 u53 53)⟩,⟨Z1375,(R (R Z2934 u59 59) u61 61),Z4112,Z1375⟩⟩,⟨⟨Z310,(R Z1875 u53 53),Z3639,Z310⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2193 u59 59),(R Z3900 u72 72),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1129,(R (R Z2646 u119 119) u123 123),Z4020,Z1129⟩,⟨(R u32 Z1413 32),(R Z3093 u59 59),(R (R Z4132 u109 109) u126 126),(R u32 Z1413 32)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1949 98),Z3733,(R u65 Z447 65)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2252,(R Z3922 u76 76),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1192,Z2696,Z4043,Z1192⟩,⟨(R u32 Z1515 32),(R u63 Z3266 63),(R Z4167 u126 126),(R u32 Z1515 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u32 (R Z1628 u31 31) 32),Z3317,(R (R u1 Z18 1) u2 2)⟩,⟨Z460,(R Z1982 u55 55),Z3756,Z460⟩,⟨Z934,(R u112 Z2266 112),(R Z3929 u76 76),Z934⟩,⟨Z1212,(R u117 Z2736 117),(R Z4049 u126 126),Z1212⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1742 98),Z3488,(R u65 Z130 65)⟩,⟨(R u79 Z556 79),(R u112 Z2045 112),Z3835,(R u79 Z556 79)⟩,⟨(R u18 Z986 18),(R u112 (R u80 Z2474 80) 112),(R (R Z3951 u78 78) u109 109),(R u18 Z986 18)⟩,⟨(R u18 Z1297 18),(R Z2883 u55 55),Z4091,(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1826 98),Z3591,(R u65 Z237 65)⟩,⟨(R (R (R Z669 u78 78) u93 93) u109 109),(R u98 Z2148 98),Z3879,(R (R (R Z669 u78 78) u93 93) u109 109)⟩,⟨Z1076,(R u98 (R u82 Z2587 82) 98),(R Z3998 u109 109),Z1076⟩,⟨Z1394,Z2969,Z4118,Z1394⟩⟩,⟨⟨(R u79 Z344 79),(R u34 Z1910 34),Z3682,(R u79 Z344 79)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2221 u111 111) u123 123),(R Z3907 u72 72),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2657,Z4028,(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R Z1446 u76 76) u96 96),(R (R Z3118 u123 123) u128 128),Z4149,(R (R Z1446 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 (R u1 Z1663 1) 34),Z3328,(R u65 Z28 65)⟩,⟨Z512,(R (R Z2005 u111 111) u119 119),Z3774,Z512⟩,⟨Z948,(R Z2301 u61 61),(R Z3934 u76 76),Z948⟩,⟨(R (R Z1233 u72 72) u96 96),Z2753,(R (R Z4055 u93 93) u109 109),(R (R Z1233 u72 72) u96 96)⟩⟩,⟨⟨Z159,Z1768,Z3496,Z159⟩,⟨Z569,Z2064,Z3849,Z569⟩,⟨(R u82 Z1007 82),Z2488,(R (R Z3958 u78 78) u121 121),(R u82 Z1007 82)⟩,⟨(R u82 Z1323 82),(R (R Z2906 u119 119) u128 128),Z4103,(R u82 Z1323 82)⟩⟩,⟨⟨Z262,(R u98 Z1837 98),Z3615,Z262⟩,⟨(R Z697 u16 16),(R u98 Z2160 98),Z3883,(R Z697 u16 16)⟩,⟨(R u18 Z1094 18),(R (R Z2616 u55 55) u59 59),(R Z4011 u121 121),(R u18 Z1094 18)⟩,⟨(R u32 Z1401 32),Z2991,(R Z4123 u126 126),(R u32 Z1401 32)⟩⟩,⟨⟨(R Z378 u16 16),(R u34 Z1924 34),Z3690,(R Z378 u16 16)⟩,⟨(R u82 Z903 82),Z2227,(R Z3914 u72 72),(R u82 Z903 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2670,(R Z4033 u126 126),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u32 Z1501 32),(R Z3198 u61 61),(R Z4155 u121 121),(R u32 Z1501 32)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u34 Z1714 34),Z3341,(R u1 Z99 1)⟩,⟨Z521,Z2011,Z3794,Z521⟩,⟨Z966,Z2337,(R (R Z3939 u76 76) u126 126),Z966⟩,⟨Z1242,(R Z2776 u53 53),(R Z4061 u93 93),Z1242⟩⟩,⟨⟨(R u1 Z200 1),Z1789,Z3536,(R u1 Z200 1)⟩,⟨(R Z586 u16 16),Z2094,Z3861,(R Z586 u16 16)⟩,⟨Z1025,Z2541,Z3983,Z1025⟩,⟨(R (R Z1364 u31 31) u59 59),Z2921,Z4108,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z300,Z1852,Z3620,Z300⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2177,(R (R Z3895 u72 72) u76 76),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1115 82),(R (R Z2641 u119 119) u123 123),(R Z4016 u126 126),(R u82 Z1115 82)⟩,⟨Z1410,Z3085,(R Z4129 u109 109),Z1410⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1942 98),Z3721,(R u1 Z423 1)⟩,⟨(R u82 Z910 82),Z2239,(R (R Z3918 u76 76) u78 78),(R u82 Z910 82)⟩,⟨(R u32 Z1187 32),Z2682,Z4039,(R u32 Z1187 32)⟩,⟨Z1510,(R u63 Z3235 63),Z4163,Z1510⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1736 98),Z3415,(R u65 Z126 65)⟩,⟨(R u79 Z550 79),(R u112 Z2039 112),Z3829,(R u79 Z550 79)⟩,⟨(R u18 Z974 18),(R (R (R Z2380 u78 78) u109 109) u126 126),(R (R Z3945 u78 78) u93 93),(R u18 Z974 18)⟩,⟨Z1259,Z2795,Z4079,Z1259⟩⟩,⟨⟨(R u65 Z226 65),(R Z1794 u97 97),Z3572,(R u65 Z226 65)⟩,⟨Z618,(R u34 Z2122 34),Z3873,Z618⟩,⟨Z1052,(R u34 (R u18 Z2561 18) 34),Z3989,Z1052⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2935 u59 59) u61 61),(R Z4113 u126 126),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z340 79),(R u117 Z1881 117),Z3641,(R u79 Z340 79)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2196 u59 59),(R Z3901 u72 72),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1130,Z2647,Z4022,Z1130⟩,⟨Z1414,(R Z3094 u59 59),Z4142,Z1414⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1950 98),Z3735,(R u65 Z449 65)⟩,⟨Z917,(R u112 Z2254 112),(R Z3923 u76 76),Z917⟩,⟨(R u32 Z1196 32),Z2697,Z4044,(R u32 Z1196 32)⟩,⟨(R u32 Z1516 32),(R u63 (R u32 Z3268 32) 63),(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 (R (R Z1629 u16 16) u31 31) 32),Z3318,(R u65 Z24 65)⟩,⟨Z471,(R Z1983 u55 55),Z3763,Z471⟩,⟨Z935,Z2277,(R (R Z3930 u76 76) u109 109),Z935⟩,⟨Z1215,(R u125 (R u117 Z2743 117) 125),(R Z4051 u93 93),Z1215⟩⟩,⟨⟨Z139,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3489,Z139⟩,⟨(R u79 Z557 79),(R u112 Z2051 112),Z3837,(R u79 Z557 79)⟩,⟨(R u82 Z997 82),(R u112 (R u80 Z2476 80) 112),(R Z3954 u78 78),(R u82 Z997 82)⟩,⟨(R u18 Z1299 18),(R Z2884 u55 55),Z4095,(R u18 Z1299 18)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1827 98),Z3596,(R u65 Z238 65)⟩,⟨Z689,(R u98 Z2151 98),Z3880,Z689⟩,⟨(R u18 Z1077 18),Z2594,Z4002,(R u18 Z1077 18)⟩,⟨(R u32 Z1395 32),Z2972,Z4120,(R u32 Z1395 32)⟩⟩,⟨⟨(R u79 Z346 79),(R u34 Z1916 34),Z3683,(R u79 Z346 79)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2222 u111 111) u123 123),(R (R Z3908 u72 72) u109 109),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1158,Z2664,Z4030,Z1158⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z3119 u123 123) u128 128),Z4150,(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u34 (R u1 Z1666 1) 34),Z3333,(R u65 Z29 65)⟩,⟨Z515,(R (R Z2008 u111 111) u119 119),Z3784,Z515⟩,⟨Z960,(R Z2302 u61 61),(R Z3936 u76 76),Z960⟩,⟨(R (R Z1234 u72 72) u96 96),Z2767,(R Z4057 u93 93),(R (R Z1234 u72 72) u96 96)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z1777,Z3498,(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨Z574,Z2070,Z3854,Z574⟩,⟨(R u82 Z1009 82),(R Z2511 u53 53),(R Z3959 u78 78),(R u82 Z1009 82)⟩,⟨(R u82 Z1329 82),(R (R Z2907 u119 119) u128 128),(R Z4104 u109 109),(R u82 Z1329 82)⟩⟩,⟨⟨(R Z270 u2 2),(R u98 Z1838 98),Z3616,(R Z270 u2 2)⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z2163 98),Z3884,(R u80 (R u79 Z751 79) 80)⟩,⟨(R u18 Z1095 18),(R (R Z2619 u55 55) u59 59),(R Z4012 u121 121),(R u18 Z1095 18)⟩,⟨Z1404,Z3007,(R Z4125 u109 109),Z1404⟩⟩,⟨⟨(R Z379 u16 16),(R u98 Z1932 98),Z3697,(R Z379 u16 16)⟩,⟨(R u82 Z906 82),Z2231,(R (R Z3915 u72 72) u121 121),(R u82 Z906 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2671,(R Z4034 u93 93),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u32 Z1502 32),(R Z3199 u61 61),Z4156,(R u32 Z1502 32)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u34 Z1719 34),Z3380,(R u1 Z102 1)⟩,⟨Z522,Z2021,Z3800,Z522⟩,⟨Z967,Z2339,(R Z3942 u78 78),Z967⟩,⟨Z1247,(R Z2778 u53 53),(R (R Z4062 u93 93) u121 121),Z1247⟩⟩,⟨⟨(R u1 Z205 1),Z1790,Z3540,(R u1 Z205 1)⟩,⟨(R Z588 u16 16),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3864,(R Z588 u16 16)⟩,⟨Z1037,(R u34 (R u18 Z2551 18) 34),Z3984,Z1037⟩,⟨(R (R Z1366 u31 31) u59 59),Z2922,Z4110,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z303,Z1854,Z3632,Z303⟩,⟨(R u18 (R u1 Z833 1) 18),Z2183,(R (R Z3896 u72 72) u78 78),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1121 82),(R (R Z2642 u119 119) u123 123),Z4017,(R u82 Z1121 82)⟩,⟨(R u32 Z1411 32),Z3091,(R (R Z4130 u109 109) u121 121),(R u32 Z1411 32)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1943 98),Z3722,(R u65 Z440 65)⟩,⟨(R u82 Z912 82),Z2243,(R Z3920 u76 76),(R u82 Z912 82)⟩,⟨(R u32 Z1190 32),Z2690,(R Z4040 u109 109),(R u32 Z1190 32)⟩,⟨(R u32 Z1512 32),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4164 u126 126),(R u32 Z1512 32)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1737 98),Z3434,(R u65 Z127 65)⟩,⟨(R u79 Z551 79),Z2040,Z3830,(R u79 Z551 79)⟩,⟨(R u18 Z981 18),(R u63 Z2394 63),(R Z3947 u78 78),(R u18 Z981 18)⟩,⟨Z1264,(R Z2805 u126 126),Z4081,Z1264⟩⟩,⟨⟨(R u65 Z231 65),(R Z1795 u97 97),Z3577,(R u65 Z231 65)⟩,⟨Z626,(R u34 Z2125 34),Z3874,Z626⟩,⟨(R u117 Z1053 117),(R u98 (R u82 Z2577 82) 98),Z3995,(R u117 Z1053 117)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2938 u59 59) u61 61),(R Z4114 u109 109),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z341 79),Z1882,Z3651,(R u79 Z341 79)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2211,(R (R Z3902 u72 72) u93 93),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2652,Z4023,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1424,(R Z3096 u59 59),Z4146,Z1424⟩⟩,⟨⟨(R u65 Z450 65),Z1955,Z3737,(R u65 Z450 65)⟩,⟨Z922,(R u112 Z2255 112),(R (R Z3924 u76 76) u93 93),Z922⟩,⟨(R u32 Z1199 32),Z2699,Z4046,(R u32 Z1199 32)⟩,⟨(R (R (R (R Z1549 u78 78) u93 93) u96 96) u126 126),(R u63 Z3269 63),(R (R (R (R Z1549 u78 78) u93 93) u96 96) u126 126),(R (R (R (R Z1549 u78 78) u93 93) u96 96) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 (R (R Z1630 u16 16) u31 31) 32),Z3325,(R u65 Z25 65)⟩,⟨Z472,(R Z1984 u55 55),Z3765,Z472⟩,⟨Z936,(R Z2297 u61 61),(R Z3932 u76 76),Z936⟩,⟨(R (R Z1229 u72 72) u96 96),(R u125 (R u117 Z2746 117) 125),(R Z4053 u93 93),(R (R Z1229 u72 72) u96 96)⟩⟩,⟨⟨Z146,Z1746,Z3491,Z146⟩,⟨Z558,(R u112 Z2054 112),Z3839,Z558⟩,⟨(R u82 Z998 82),(R u112 (R u80 Z2479 80) 112),(R Z3955 u78 78),(R u82 Z998 82)⟩,⟨(R u18 Z1303 18),Z2897,Z4099,(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1828 98),Z3613,(R u65 Z239 65)⟩,⟨(R Z694 u16 16),(R u98 Z2154 98),Z3881,(R Z694 u16 16)⟩,⟨(R u18 Z1081 18),Z2604,Z4009,(R u18 Z1081 18)⟩,⟨(R u32 Z1399 32),Z2977,(R Z4121 u121 121),(R u32 Z1399 32)⟩⟩,⟨⟨(R Z349 u72 72),(R u34 Z1917 34),Z3684,(R Z349 u72 72)⟩,⟨(R u82 Z901 82),Z2223,(R Z3911 u72 72),(R u82 Z901 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2665,(R Z4031 u121 121),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z3120 u123 123) u128 128),(R Z4152 u126 126),(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u34 (R u1 Z1668 1) 34),Z3335,(R u65 Z31 65)⟩,⟨Z516,(R (R Z2009 u111 111) u119 119),Z3787,Z516⟩,⟨Z961,Z2329,(R (R Z3937 u76 76) u121 121),Z961⟩,⟨Z1235,Z2768,(R Z4058 u93 93),Z1235⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),Z1778,Z3517,(R (R Z190 u66 66) u72 72)⟩,⟨Z575,Z2076,Z3858,Z575⟩,⟨(R u82 Z1011 82),(R Z2513 u53 53),(R (R Z3960 u78 78) u126 126),(R u82 Z1011 82)⟩,⟨Z1341,(R (R Z2909 u119 119) u128 128),Z4106,Z1341⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),(R u98 Z1839 98),Z3617,(R (R (R Z294 u66 66) u72 72) u78 78)⟩,⟨(R u80 (R u79 Z752 79) 80),Z2166,Z3885,(R u80 (R u79 Z752 79) 80)⟩,⟨(R u82 Z1103 82),(R (R Z2620 u55 55) u59 59),Z4014,(R u82 Z1103 82)⟩,⟨(R u32 Z1406 32),(R (R Z3016 u121 121) u126 126),(R Z4126 u109 109),(R u32 Z1406 32)⟩⟩,⟨⟨Z406,(R u98 Z1936 98),Z3718,Z406⟩,⟨(R u82 Z907 82),Z2232,(R Z3916 u72 72),(R u82 Z907 82)⟩,⟨Z1182,Z2678,Z4036,Z1182⟩,⟨(R u32 Z1503 32),(R Z3200 u61 61),(R Z4157 u126 126),(R u32 Z1503 32)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u34 (R Z1729 u2 2) 34),Z3395,(R u65 Z115 65)⟩,⟨Z528,Z2027,Z3813,Z528⟩,⟨Z970,Z2348,(R Z3943 u78 78),Z970⟩,⟨Z1248,(R u117 Z2782 117),(R Z4063 u93 93),Z1248⟩⟩,⟨⟨(R u1 Z206 1),Z1791,Z3543,(R u1 Z206 1)⟩,⟨(R Z590 u16 16),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3866,(R Z590 u16 16)⟩,⟨(R Z1046 u53 53),(R u34 (R u18 Z2557 18) 34),(R Z3985 u93 93),(R Z1046 u53 53)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2933 u59 59) u61 61),(R Z4111 u121 121),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z306,Z1867,Z3633,Z306⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2191 u59 59),(R Z3899 u72 72),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1126,(R (R Z2645 u119 119) u123 123),(R Z4018 u93 93),Z1126⟩,⟨(R u32 Z1412 32),(R Z3092 u59 59),(R Z4131 u109 109),(R u32 Z1412 32)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1948 98),Z3724,(R u65 Z446 65)⟩,⟨(R u82 Z914 82),(R u112 Z2250 112),(R Z3921 u76 76),(R u82 Z914 82)⟩,⟨(R u32 Z1191 32),Z2691,Z4042,(R u32 Z1191 32)⟩,⟨(R u32 Z1513 32),(R u63 Z3265 63),(R (R Z4166 u121 121) u126 126),(R u32 Z1513 32)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1739 98),Z3452,(R u65 Z128 65)⟩,⟨Z554,(R u112 Z2042 112),Z3832,Z554⟩,⟨(R u18 Z983 18),(R u63 Z2396 63),(R Z3949 u78 78),(R u18 Z983 18)⟩,⟨(R (R Z1286 u93 93) u121 121),Z2859,(R Z4083 u109 109),(R (R Z1286 u93 93) u121 121)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1796 u97 97),Z3579,(R u65 Z232 65)⟩,⟨Z627,(R u34 Z2137 34),Z3875,Z627⟩,⟨(R u117 Z1065 117),(R u98 (R u82 Z2583 82) 98),Z3996,(R u117 Z1065 117)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2965,Z4116,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z342,(R u117 Z1894 117),Z3665,Z342⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2217 u111 111) u123 123),(R Z3904 u72 72),(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2653,(R Z4024 u109 109),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1429,Z3112,(R Z4147 u121 121),Z1429⟩⟩,⟨⟨(R u65 Z452 65),Z1976,Z3739,(R u65 Z452 65)⟩,⟨Z923,Z2257,(R Z3926 u76 76),Z923⟩,⟨(R u32 Z1200 32),(R u125 (R u117 Z2731 117) 125),(R Z4047 u121 121),(R u32 Z1200 32)⟩,⟨(R u32 Z1617 32),(R u63 (R u32 Z3271 32) 63),(R u32 Z1617 32),(R u32 Z1617 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
