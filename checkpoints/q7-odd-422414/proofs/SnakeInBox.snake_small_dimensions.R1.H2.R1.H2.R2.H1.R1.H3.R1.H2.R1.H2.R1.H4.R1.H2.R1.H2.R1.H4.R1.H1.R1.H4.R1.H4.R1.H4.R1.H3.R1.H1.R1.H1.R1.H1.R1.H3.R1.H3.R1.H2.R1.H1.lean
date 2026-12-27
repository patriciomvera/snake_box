import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s1137001 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 434227) (lf 196819561496614) (lf 1785946)) (node (lf 113811198697607) (lf 139100906021021) (lf 2007273) (lf 113811198697607)) (node (lf 120409073868947) (lf 14027432139) (lf 3244331) (lf 120409073868947)) (node (lf 58827831894059) (lf 53332287234073) (lf 3342701) (lf 58827831894059))) (node (node (lf 11208351879) (lf 12416622741) (lf 15839617194) (lf 11208351879)) (node (lf 5570453523) (lf 1745097) (lf 139104597409980) (lf 5570453523)) (node (lf 1288081172555055126) (lf 113813011087502) (lf 3473723) (lf 1288081172555055126)) (node (lf 4094042157) (lf 120410684874907) (lf 3219847) (lf 4094042157))) (node (node (lf 5033517067) (lf 466969) (lf 139104396091565) (lf 5033517067)) (node (lf 10256524826167014998022) (lf 7047028745) (lf 3293443) (lf 10256524826167014998022)) (node (lf 123155906789520) (lf 123709085573265) (lf 3211591) (lf 123155906789520)) (node (lf 1360113478899417126) (lf 123709890978005) (lf 102264245534736) (lf 1360113478899417126))) (node (node (lf 25840603750411) (lf 102816283967642) (lf 132506990739632) (lf 25840603750411)) (node (lf 50031738724379) (lf 12175256455500821782538) (lf 3293467) (lf 50031738724379)) (node (lf 3288670247) (lf 1744981) (lf 3514795) (lf 3288670247)) (node (lf 7583703085) (lf 6510338139) (lf 113260301500446) (lf 7583703085)))) (node (node (node (lf 9799024774) (lf 102816485367955) (lf 7584161865) (lf 2064508)) (node (lf 1187857) (lf 1135011022027194524) (lf 134155989614776) (lf 1187857)) (node (lf 8043618171440365453450) (lf 14832771277) (lf 3440943) (lf 8043618171440365453450)) (node (lf 10994736881380184383498) (lf 15101272265) (lf 3457393) (lf 10994736881380184383498))) (node (node (lf 13356032135) (lf 3825623079) (lf 68727060930667) (lf 13356032135)) (node (lf 12013756563) (lf 5302198343) (lf 25636634718) (lf 12013756563)) (node (lf 87421510402190) (lf 62127843434513) (lf 3350935) (lf 87421510402190)) (node (lf 7315365933) (lf 120410617757850) (lf 3539325) (lf 7315365933))) (node (node (lf 13624270987) (lf 1531963) (lf 1135039063399170220) (lf 13624270987)) (node (lf 83573018345606) (lf 14564335817) (lf 3449251) (lf 83573018345606)) (node (lf 1417385) (lf 132506252353737) (lf 3490127) (lf 1417385)) (node (lf 97318524510351) (lf 139103053766869) (lf 128652524994576) (lf 97318524510351))) (node (node (lf 43433863667727) (lf 4094124061) (lf 203417436569682) (lf 43433863667727)) (node (lf 50029859659787) (lf 129207314800843) (lf 3359007) (lf 50029859659787)) (node (lf 7046766601) (lf 6241853525) (lf 3424615) (lf 7046766601)) (node (lf 97318524526737) (lf 6376087583) (lf 128653464518686) (lf 97318524526737)))) (node (node (node (lf 1543626759) (lf 4094074931) (lf 16175145129) (lf 138553498501216)) (node (lf 10035389090457605734408) (lf 175925887434800) (lf 14020102025498824900700) (lf 10035389090457605734408)) (node (lf 10478164998020038606860) (lf 12322848423588720623686) (lf 3359031) (lf 10478164998020038606860)) (node (lf 129205167022219) (lf 51133398278171) (lf 3391859) (lf 129205167022219))) (node (node (lf 900812294652502150) (lf 1396146674166186006) (lf 13429788191944845393964) (lf 900812294652502150)) (node (lf 1220629) (lf 13826064583) (lf 1056881) (lf 1220629)) (node (lf 10671562897) (lf 101553901283135817486237712) (lf 3506497) (lf 10671562897)) (node (lf 11611234445) (lf 53332555816989) (lf 3441023) (lf 11611234445))) (node (node (lf 918828891648401546) (lf 1414163272303001626) (lf 13577380161132188991536) (lf 918828891648401546)) (node (lf 10330573028832560971784) (lf 8560262142083443769480) (lf 3383707) (lf 10330573028832560971784)) (node (lf 1368103) (lf 8855446076609772716176) (lf 3211609) (lf 1368103)) (node (lf 96218677297294) (lf 139103322218701) (lf 128653061865496) (lf 96218677297294))) (node (node (lf 113809185431687) (lf 8389107765) (lf 2007157) (lf 113809185431687)) (node (lf 120407194837147) (lf 981897982156300426) (lf 3490079) (lf 120407194837147)) (node (lf 12416589993) (lf 14832804051) (lf 3342697) (lf 12416589993)) (node (lf 132503030849681) (lf 12987084341976450695248) (lf 113262180548666) (lf 132503030849681)))) (node (node (node (lf 4765048839) (lf 12416622771) (lf 1630362445917274154) (lf 4765048839)) (node (lf 1204243) (lf 175930450837552) (lf 139104664527037) (lf 1204243)) (node (lf 8117414155484147122316) (lf 113813078204559) (lf 3506487) (lf 8117414155484147122316)) (node (lf 1053944578930204810) (lf 12765570287955624935450) (lf 3342709) (lf 1053944578930204810))) (node (node (lf 2885804043) (lf 170427658059798) (lf 132507057873069) (lf 2885804043)) (node (lf 2080579607) (lf 7047028807) (lf 3195139) (lf 2080579607)) (node (lf 15100780697) (lf 123709085573321) (lf 3195205) (lf 15100780697)) (node (lf 15906349229) (lf 53332555767837) (lf 83572547584016) (lf 15906349229))) (node (node (lf 43431850270727) (lf 846779546229620890) (lf 132507057856689) (lf 43431850270727)) (node (lf 17044376608787) (lf 58829979639883) (lf 3375377) (lf 17044376608787)) (node (lf 96218610196615) (lf 1522266157712302098) (lf 3490139) (lf 96218610196615)) (node (lf 3288719377) (lf 8265136760400524181660) (lf 119857237147676) (lf 3288719377))) (node (node (lf 96217938911371) (lf 95509714816837451367415836) (lf 16980549845) (lf 96217938911371)) (node (lf 120407194820755) (lf 6241755211) (lf 3260709) (lf 120407194820755)) (node (lf 32438747504683) (lf 16443482325) (lf 3457387) (lf 32438747504683)) (node (lf 1080961229026328720) (lf 15101272273) (lf 128655343566906) (lf 1080961229026328720))))) (node (node (node (node (lf 1138823) (lf 3959840787) (lf 196819561267238) (lf 1835104)) (node (lf 113811198828687) (lf 139100905971869) (lf 2007257) (lf 113811198828687)) (node (lf 120409073868939) (lf 14832738507) (lf 3309867) (lf 120409073868939)) (node (lf 58827026554891) (lf 1549287205720621080) (lf 3285391) (lf 58827026554891))) (node (node (lf 13355835527) (lf 16443187381) (lf 129758144315562) (lf 13355835527)) (node (lf 14161191059) (lf 1745101) (lf 139104597278908) (lf 14161191059)) (node (lf 1288081172555055118) (lf 1712209) (lf 3506491) (lf 1288081172555055118)) (node (lf 3288702989) (lf 120960977617098) (lf 3375485) (lf 3288702989))) (node (node (lf 13624254603) (lf 3825639449) (lf 132507057627309) (lf 13624254603)) (node (lf 87421443301523) (lf 14027399367) (lf 3326211) (lf 87421443301523)) (node (lf 123155772539024) (lf 132505178595473) (lf 3260743) (lf 123155772539024)) (node (lf 1360113478899417102) (lf 123709890977997) (lf 1179664) (lf 1360113478899417102))) (node (node (lf 43433863536651) (lf 1548349) (lf 132506990543024) (lf 43433863536651)) (node (lf 32437673615379) (lf 120410416455883) (lf 3375389) (lf 32437673615379)) (node (lf 3825541159) (lf 5973385299) (lf 3539297) (lf 3825541159)) (node (lf 3288670225) (lf 6510338127) (lf 1294366) (lf 3288670225)))) (node (node (node (lf 1105927) (lf 12081062034) (lf 7584161833) (lf 123159932829786)) (node (lf 26939175854093) (lf 4094107697) (lf 2072701) (lf 26939175854093)) (node (lf 1286173) (lf 15906513101) (lf 3457327) (lf 1286173)) (node (lf 102816082665643) (lf 15101272217) (lf 3482023) (lf 102816082665643))) (node (node (lf 7305658333200028598407) (lf 3825623063) (lf 62129722712109) (lf 7305658333200028598407)) (node (lf 14161240211) (lf 5302181895) (lf 8658067569) (lf 14161240211)) (node (lf 10671595673) (lf 62128917192781) (lf 3375425) (lf 10671595673)) (node (lf 7315234829) (lf 1810525) (lf 3359103) (lf 7315234829))) (node (node (lf 11476885643) (lf 33539064487963) (lf 1974385) (lf 11476885643)) (node (lf 86871620378758) (lf 15638077641) (lf 3482023) (lf 86871620378758)) (node (lf 1482921) (lf 132505178546321) (lf 3211601) (lf 1482921)) (node (lf 96768768688294) (lf 139103053766861) (lf 131951059927056) (lf 96768768688294))) (node (node (lf 81605370651179753903570950) (lf 8389107771) (lf 203417436569650) (lf 81605370651179753903570950)) (node (lf 50031738740763) (lf 120410416439435) (lf 3408159) (lf 50031738740763)) (node (lf 11879653543) (lf 7852466261) (lf 3457383) (lf 11879653543)) (node (lf 132503030849709) (lf 6375989279) (lf 1425454) (lf 132503030849709)))) (node (node (node (lf 2617368583) (lf 7852171315) (lf 1925227) (lf 131957099724906)) (node (lf 11879456911) (lf 1441222253529727024) (lf 14020102025498824900668) (lf 11879456911)) (node (lf 10478164998020038557708) (lf 12322848423588720623630) (lf 3408183) (lf 10478164998020038557708)) (node (lf 837765199746654346) (lf 50033349713947) (lf 3424627) (lf 837765199746654346))) (node (node (lf 1006739467) (lf 170428060811302) (lf 13429788193594314162220) (lf 1006739467)) (node (lf 117110136316053) (lf 13423403142) (lf 1056865) (lf 117110136316053)) (node (lf 15100797081) (lf 123709085573325) (lf 3522881) (lf 15100797081)) (node (lf 15906218155) (lf 51133398229021) (lf 3473791) (lf 15906218155))) (node (node (lf 1171471) (lf 1414163272302936090) (lf 13577380161132188794928) (lf 1171471)) (node (lf 12416393367) (lf 1663051) (lf 3293449) (lf 12416393367)) (node (lf 335911) (lf 1728595) (lf 3293529) (lf 335911)) (node (lf 1450033) (lf 139103322218653) (lf 131951596797976) (lf 1450033))) (node (node (lf 96217938927759) (lf 4094009373) (lf 8389566549) (lf 96217938927759)) (node (lf 120407060603027) (lf 1053955576194228362) (lf 3522847) (lf 120407060603027)) (node (lf 15637815465) (lf 16443416787) (lf 3359083) (lf 15637815465)) (node (lf 132503030833297) (lf 12987084341976450662480) (lf 1523770) (lf 132503030833297)))) (node (node (node (lf 9597689991) (lf 12685058227) (lf 1630361895557480490) (lf 9597689991)) (node (lf 1812127763) (lf 1441222253529727024) (lf 139104664395965) (lf 1812127763)) (node (lf 1302559) (lf 114363102478534) (lf 3522871) (lf 1302559)) (node (lf 1417261) (lf 12765570287405265141786) (lf 3252619) (lf 1417261))) (node (node (lf 5033287691) (lf 1515577) (lf 139104127639757) (lf 5033287691)) (node (lf 1677910023) (lf 7047094345) (lf 3219847) (lf 1677910023)) (node (lf 15100780689) (lf 132505178595529) (lf 3293509) (lf 15100780689)) (node (lf 1433647) (lf 68725987057741) (lf 85771570872336) (lf 1433647))) (node (node (lf 25840603766799) (lf 103366643826858) (lf 132507057660081) (lf 25840603766799)) (node (lf 17044376608779) (lf 50033081278475) (lf 3490065) (lf 17044376608779)) (node (lf 11678318759) (lf 120410819158163) (lf 3318163) (lf 11678318759)) (node (lf 7583703087) (lf 9298167940976811344028) (lf 123155772080156) (lf 7583703087))) (node (node (lf 113810124955787) (lf 103916399665309) (lf 16980549813) (lf 113810124955787)) (node (lf 102815008776331) (lf 7315497035) (lf 3309861) (lf 102815008776331)) (node (lf 58827026571307) (lf 9003002018649834406036) (lf 3506539) (lf 58827026571307)) (node (lf 1080961229026295952) (lf 123709823844560) (lf 1687630) (lf 1080961229026295952))))) (node (node (node (node (lf 1204359) (lf 483379) (lf 196819158614054) (lf 1917034)) (node (lf 6420178585566483398790) (lf 139100905906333) (lf 1908953) (lf 6420178585566483398790)) (node (lf 6862900449933387776138) (lf 15906480331) (lf 3359023) (lf 6862900449933387776138)) (node (lf 10994520702001000833034) (lf 15101272277) (lf 3375473) (lf 10994520702001000833034))) (node (node (lf 11208417415) (lf 12685058197) (lf 15772237994) (lf 11208417415)) (node (lf 12013723795) (lf 14228750536) (lf 139104060407996) (lf 12013723795)) (node (lf 1288081172555022350) (lf 62128917192783) (lf 3522875) (lf 1288081172555022350)) (node (lf 7315267629) (lf 120960977617050) (lf 3391869) (lf 7315267629))) (node (node (lf 10403045515) (lf 12416622745) (lf 1080994218401956012) (lf 10403045515)) (node (lf 87421443301511) (lf 14564270279) (lf 3350935) (lf 87421443301511)) (node (lf 368681) (lf 132506252353741) (lf 3342667) (lf 368681)) (node (lf 1360113478899384334) (lf 139103322218715) (lf 119856431841296) (lf 1360113478899384334))) (node (node (lf 25840603750407) (lf 4094124085) (lf 132506722107568) (lf 25840603750407)) (node (lf 50029859659795) (lf 129206509478091) (lf 3490077) (lf 50029859659795)) (node (lf 7046832169) (lf 7852433491) (lf 3359079) (lf 7046832169)) (node (lf 7583703081) (lf 6510338079) (lf 119857371365406) (lf 7583703081)))) (node (node (node (lf 1543577607) (lf 1482805) (lf 1621357445551554600) (lf 128657893703776)) (node (lf 10035389090457605750796) (lf 8657543225) (lf 68727329366109) (lf 10035389090457605750796)) (node (lf 33537051025421) (lf 15906611405) (lf 3506479) (lf 33537051025421)) (node (lf 129205167038635) (lf 14564270233) (lf 3539313) (lf 129205167038635))) (node (node (lf 9740205152083657170950) (lf 3825524759) (lf 68726792478797) (lf 9740205152083657170950)) (node (lf 14161436819) (lf 1468216364308684806) (lf 1056893) (lf 14161436819)) (node (lf 10671595665) (lf 62128917192777) (lf 3408193) (lf 10671595665)) (node (lf 11879686315) (lf 53332555817037) (lf 3383707) (lf 11879686315))) (node (node (lf 13624369291) (lf 33539064422427) (lf 62129722499121) (lf 13624369291)) (node (lf 1253401) (lf 15638143177) (lf 3514795) (lf 1253401)) (node (lf 1482925) (lf 132506252353681) (lf 3162451) (lf 1482925)) (node (lf 96768768688270) (lf 139103053766813) (lf 85772107743256) (lf 96768768688270))) (node (node (lf 113809185431691) (lf 68723570860061) (lf 203417436438578) (lf 113809185431691)) (node (lf 85232590957988797898440714) (lf 129206509461643) (lf 3440927) (lf 85232590957988797898440714)) (node (lf 12416524455) (lf 7852499029) (lf 3178857) (lf 12416524455)) (node (lf 97318524493969) (lf 1843297) (lf 123156980039726) (lf 97318524493969)))) (node (node (node (lf 2617434119) (lf 4094107701) (lf 1630362445917470794) (lf 138554572243056)) (node (lf 14027202705) (lf 175930450870328) (lf 14020102025498287898684) (lf 14027202705)) (node (lf 12684861595) (lf 12322848423588720590862) (lf 3424567) (lf 12684861595)) (node (lf 1053944579064430763) (lf 12765570287955625001034) (lf 3178869) (lf 1053944579064430763))) (node (node (lf 1812045835) (lf 170428060811286) (lf 139104396091627) (lf 1812045835)) (node (lf 1237015) (lf 1646665) (lf 3162371) (lf 1237015)) (node (lf 15100797073) (lf 132505178595533) (lf 3547567) (lf 15100797073)) (node (lf 12685025453) (lf 68725718605853) (lf 3506559) (lf 12685025453))) (node (node (lf 17043571204107) (lf 1414162721943142426) (lf 13577380161131920359472) (lf 17043571204107)) (node (lf 7969822186296669536392) (lf 50033081294923) (lf 3326217) (lf 7969822186296669536392)) (node (lf 385063) (lf 6107603027) (lf 3359067) (lf 385063)) (node (lf 3288719405) (lf 139103053717661) (lf 102265050841116) (lf 3288719405))) (node (node (lf 113810124972175) (lf 8389107757) (lf 8389566517) (lf 113810124972175)) (node (lf 120409073885339) (lf 1053962173263995018) (lf 3178789) (lf 120409073885339)) (node (lf 15637749897) (lf 14295916693) (lf 3391851) (lf 15637749897)) (node (lf 132503030800529) (lf 15101305049) (lf 119859250413626) (lf 132503030800529)))) (node (node (node (lf 11208302727) (lf 16443154611) (lf 130307900137643) (lf 11208302727)) (node (lf 5570224147) (lf 178126521466952) (lf 139104127525053) (lf 5570224147)) (node (lf 52228882915351) (lf 114363102478478) (lf 3359035) (lf 52228882915351)) (node (lf 3288703019) (lf 121510733439179) (lf 3449251) (lf 3288703019))) (node (node (lf 2885902347) (lf 466997) (lf 139104127639725) (lf 2885902347)) (node (lf 2080563219) (lf 7047159881) (lf 3227907) (lf 2080563219)) (node (lf 15100747921) (lf 114912858284177) (lf 3342661) (lf 15100747921)) (node (lf 26941189349391) (lf 53332555702301) (lf 86871082516496) (lf 26941189349391))) (node (node (lf 43432789811215) (lf 103366643826842) (lf 132506789224625) (lf 43432789811215)) (node (lf 32437673631771) (lf 58829174300683) (lf 3277079) (lf 32437673631771)) (node (lf 11275657350) (lf 14228807826) (lf 3375457) (lf 11275657350)) (node (lf 62125695688721) (lf 9298167940976811278492) (lf 131951865233436) (lf 62125695688721))) (node (node (lf 113811198697611) (lf 139100906021045) (lf 16443416757) (lf 113811198697611)) (node (lf 120407194820747) (lf 6241787981) (lf 3326245) (lf 120407194820747)) (node (lf 58827831877675) (lf 1777753) (lf 3539307) (lf 58827831877675)) (node (lf 1080961228892078224) (lf 876643) (lf 123159127523406) (lf 1080961228892078224))))) (node (node (node (node (lf 1204363) (lf 417811) (lf 1908841) (lf 1966192)) (node (lf 7600842263877932630150) (lf 851282596235411612) (lf 16443580633) (lf 7600842263877932630150)) (node (lf 8043492070650799079562) (lf 13758980237) (lf 3408175) (lf 8043492070650799079562)) (node (lf 10994736874783114616842) (lf 14564368537) (lf 3408241) (lf 10994736874783114616842))) (node (node (lf 13355901063) (lf 16443220149) (lf 1941613) (lf 13355901063)) (node (lf 14161207443) (lf 1630279) (lf 1056863) (lf 14161207443)) (node (lf 10671579279) (lf 53331750412305) (lf 3277117) (lf 10671579279)) (node (lf 4094009357) (lf 120960977551514) (lf 3416479) (lf 4094009357))) (node (node (lf 11476787339) (lf 12416524441) (lf 1135037413930401964) (lf 11476787339)) (node (lf 86871620378770) (lf 15638012103) (lf 3416479) (lf 86871620378770)) (node (lf 160532187676712) (lf 132505178579089) (lf 3457359) (lf 160532187676712)) (node (lf 1360112928808026126) (lf 123709890977949) (lf 123154966773776) (lf 1360112928808026126))) (node (node (lf 43433863536647) (lf 4094124077) (lf 7852548147) (lf 43433863536647)) (node (lf 32437673615371) (lf 129207314784459) (lf 3522845) (lf 32437673615371)) (node (lf 3825541129) (lf 5704933397) (lf 3408231) (lf 3825541129)) (node (lf 7583703057) (lf 6376087631) (lf 123155906297886) (lf 7583703057)))) (node (node (node (lf 4764803079) (lf 3825639475) (lf 16175145161) (lf 131956428636256)) (node (lf 10035389090457605750792) (lf 8657510449) (lf 68727329366077) (lf 10035389090457605750792)) (node (lf 10478164998020038606868) (lf 1695823) (lf 3522863) (lf 10478164998020038606868)) (node (lf 129205167055019) (lf 1794139) (lf 3359091) (lf 129205167055019))) (node (node (lf 84122371432583) (lf 3422871575) (lf 68726792478765) (lf 84122371432583)) (node (lf 7748434236364146507923) (lf 113812943986823) (lf 8657969249) (lf 7748434236364146507923)) (node (lf 15100797085) (lf 62128917192721) (lf 3473729) (lf 15100797085)) (node (lf 12684992683) (lf 68725987057755) (lf 3408255) (lf 12684992683))) (node (node (lf 13624500363) (lf 1414163272303001642) (lf 13577380161132188991568) (lf 13624500363)) (node (lf 48929945346057) (lf 15638012041) (lf 3547567) (lf 48929945346057)) (node (lf 12081004712) (lf 8855378520966094717072) (lf 3277139) (lf 12081004712)) (node (lf 96768768655502) (lf 139103322218709) (lf 1245208) (lf 96768768655502))) (node (node (lf 87420906365063) (lf 4094074909) (lf 203416228479026) (lf 87420906365063)) (node (lf 102815008792731) (lf 129207314768011) (lf 3473695) (lf 102815008792731)) (node (lf 15637749927) (lf 14564368595) (lf 3309929) (lf 15637749927)) (node (lf 132503030849705) (lf 12987084341976450695256) (lf 131953073193006) (lf 132503030849705)))) (node (node (node (lf 4764917767) (lf 7852204085) (lf 1630362445917470762) (lf 4764917767)) (node (lf 7674638247921714299016) (lf 175930450870320) (lf 139104664527069) (lf 7674638247921714299016)) (node (lf 14832607389) (lf 114912858300559) (lf 3473719) (lf 14832607389)) (node (lf 1053937981860438154) (lf 12765570287955625000986) (lf 3277173) (lf 1053937981860438154))) (node (node (lf 1812062219) (lf 170428060712982) (lf 132507057873101) (lf 1812062219)) (node (lf 1677910035) (lf 5973286983) (lf 3187075) (lf 1677910035)) (node (lf 10537345169) (lf 114912858316945) (lf 3178821) (lf 10537345169)) (node (lf 15906250925) (lf 68725987057749) (lf 3539327) (lf 15906250925))) (node (node (lf 43431850270731) (lf 103916399583387) (lf 132507057856721) (lf 43431850270731)) (node (lf 1269787) (lf 58829040082955) (lf 3244303) (lf 1269787)) (node (lf 319495) (lf 6107586579) (lf 3391835) (lf 319495)) (node (lf 3288719401) (lf 139103053652125) (lf 1277980) (lf 3288719401))) (node (node (lf 113811198713999) (lf 8389107741) (lf 1675407238955171892) (lf 113811198713999)) (node (lf 102815008776339) (lf 5436448843) (lf 3227941) (lf 102815008776339)) (node (lf 1400875) (lf 14832836821) (lf 3441003) (lf 1400875)) (node (lf 797232803100295312) (lf 15101305041) (lf 123157785346106) (lf 797232803100295312)))) (node (node (node (lf 13355786375) (lf 12685090997) (lf 15839617226) (lf 13355786375)) (node (lf 3422773267) (lf 1679561) (lf 139104597410012) (lf 3422773267)) (node (lf 52228882915343) (lf 114363102445710) (lf 3391803) (lf 52228882915343)) (node (lf 4094009387) (lf 121510733373595) (lf 3187075) (lf 4094009387))) (node (node (lf 5033385995) (lf 466985) (lf 139104396091597) (lf 5033385995)) (node (lf 2080563207) (lf 5973286921) (lf 3285391) (lf 2080563207)) (node (lf 86871888822416) (lf 132506252353743) (lf 3162439) (lf 86871888822416)) (node (lf 26941189316623) (lf 68725987057693) (lf 95667175669776) (lf 26941189316623))) (node (node (lf 43433863553039) (lf 103366643761306) (lf 132506990739664) (lf 43433863553039)) (node (lf 50029859676187) (lf 58829979607051) (lf 3375385) (lf 50029859676187)) (node (lf 1384489) (lf 14631461010) (lf 3490145) (lf 1384489)) (node (lf 3288702993) (lf 9298167940976408625308) (lf 102265185058846) (lf 3288702993))) (node (node (lf 113810124955783) (lf 139100906021037) (lf 138554908508340) (lf 113810124955783)) (node (lf 120409073901723) (lf 7315628109) (lf 3162411) (lf 120409073901723)) (node (lf 32438747488267) (lf 53332287332377) (lf 3178861) (lf 32438747488267)) (node (lf 1466419) (lf 196819561496646) (lf 128656685744206) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16fe0f381db0b7d 0xc7230bc2c90549 0x159230cc3210586 0x16b427445658b5a) (w 0x186e2ce850889d3 0x48230ec5ad0a55 0xcdc18e461f81d6 0x14ce26785328c43)) (q (w 0x1412311c1e70531 0x79c22a46258b5a 0x18a6274855c8c4f 0x13342dac5b50951) (w 0x18b6092862b89e2 0x18be26885ab0951 0x12a42ae85ad0b55 0x1472318c3f30b57))) (q (q (w 0x156c27d46338b5a 0x18d614e81470a76 0x101431bc4cb0ad5 0x187630e85048c73) (w 0x185a31dc12b0bc5 0xa9230bc31f0602 0x13ca19bc337067a 0x158426d433d899e)) (q (w 0x13ce0c781d089b7 0xa6231ec1550381 0xcbc1f9463f83b6 0x180c1f086008c83) (w 0x191607581228c87 0x179230bc6170641 0x179a2f2c3e107ca 0x17962f2860b07d2)))) (q (q (q (w 0x117a323c1810385 0x142c0e24649886a 0x494277864b8996 0x193e04185fa8c9b) (w 0x14c42afc5610abd 0x151a329c3f10ca3 0x15842a445478b16 0x195626485148a93)) (q (w 0x14b2314c62907e1 0xa5c32bc5a50b4e 0x15562d685548cb3 0x1334291465b8aba) (w 0x197e2d3851e8cbb 0x17da32ec65d0ab1 0x12b430846618966 0x12cc30546118966))) (q (q (w 0x194e32982968cc7 0xf0c332c3390549 0x16c62d884a88ccf 0x19a61e883cf0549) (w 0x142a335c3e70c01 0x192c297466d8996 0x17ec03d80088c97 0x19c61f186028cdf)) (q (w 0x20c2f6466f8cde 0x20c2f545ed8bfa 0xccc15246738bf6 0x17ec1f585e28ceb) (w 0x19e62d685108cef 0x19f611b867b8a56 0x163233fc65509d9 0x14aa340c455099e))))) (q (q (q (q (w 0x1a1614b86838c5e 0x12a4285858b0b65 0x143a343c1c50a17 0xf2c1524689899e) (w 0x1a2e2d385a48797 0x942266c4cd09e1 0x13c629584d10a3a 0x732346c0830251)) (q (w 0x131427e468f8106 0x29c1d244c5828e 0x1a462d583f089fb 0x22349c0ff0251) (w 0x144a07dc0fb01ee 0x7fc12e46958cbe 0x1a6632582968d2f 0x145234dc5a70aad))) (q (q (w 0xfa4300461b8c36 0x9dc342469d8bc6 0x180c1f285e28d3f 0x176c06f860a8d43) (w 0xb2416684648d47 0x1a9e26585888d4b 0x15ca354c30b0891 0x76414c46ab8b5a)) (q (w 0x76432582988d5b 0x1ac60aa86af894e 0x163a359c59d0b25 0x5c40fb458f8b5a) (w 0x1ad60b6815a8b5b 0x1ade20a86ab0b45 0x1ae610c821f04b9 0xa5235dc52b0529)))) (q (q (q (w 0x17cc135820509e2 0x129c09480d701fe 0x82a35ec6a10c86 0x1ae412e86bf814a) (w 0x98c13585f301fe 0x1b0e0b8814e8d83 0x1ae40e781d10316 0x5542f985eb01fe)) (q (w 0x8d411b820502a2 0xa5429584d10a22 0x182435e80b50d82 0x1a84321823b094e) (w 0x71c30d82328d7b 0x170a30dc2050302 0x17ec0aa80750d5e 0x19c433980530476))) (q (q (w 0x6bc0cb46c18d42 0x1b1e12e82610d8b 0x1b1a35ec6c10d79 0x1b0603d807f01f6) (w 0x97413080470d89 0x17f41f3860a8d8b 0x1b2636286c101fe 0x13d4365c59f0969)) (q (w 0x60c366c1470002 0x1ac42e3417b82f6 0x4042fe800900e2 0x1b242f385e507d6) (w 0x186c2fb86c5008a 0x1b160ff81bb00a6 0x10ae0a3842b0819 0x11cc234836701a1)))))) (q (q (q (q (q (w 0x5140b4840b0866 0xb5c14e837f0856 0x3040c184170836 0x15fc25c84dd0002) (w 0x12fc27a85370ada 0x15042a184b70976 0xae400b82ad0a7e 0x15a411b8401080a)) (q (w 0x137c2ba85910a2a 0x142426884c70992 0xf941f185050a0e 0x1d42e040c187fa) (w 0x1712068c5f10bbe 0x1be07f80fb00de 0x16f408080710011 0x11403785e50bc2))) (q (q (w 0xf8c1f080d104c2 0x71c0bb86af07ca 0x186c10382010182 0x1be36281ff00a6) (w 0x17fc2f486c10bf1 0x18341f183e5040a 0x1be0ff81bb00de 0xea4303831708c9)) (q (w 0x10041a981dd080e 0x1d41fe846f0b86 0x74c32185fb01fe 0x3ee13182948183) (w 0x144c26385910181 0x71428b84cb0ad6 0x1324284860307c6 0x14c03782330a2a)))) (q (q (q (w 0x1d435785c88183 0x5161f180530bfe 0x60406086af01a1 0x132428481c7028a) (w 0x14c03782330a2a 0x1a8430183e507c6 0x3062d3859080df 0x19ca068c6710bd9)) (q (w 0x34635080d107c6 0x554068406f80de 0x20c360406f80de 0xf8c35085fb0be6) (w 0x51629586ac81a3 0x134413b852b052d 0x71409585050bae 0x1d40aa85c303b2))) (q (q (w 0x18242fd86730b9e 0x14c25382410d42 0x1be30183e300de 0x60e0e1861d052d) (w 0x80625b84b50001 0x322156c2c30565 0x159a16bc003000e 0x814200824f0cbe)) (q (w 0x181c230840707fa 0x168c24a84270852 0x81411c4367894e 0x141c0e981c08817) (w 0x147c26884c706ce 0x6040aa82530a3a 0x10ae345858686cf 0x4a2219c2d70251))))) (q (q (q (q (w 0x10ca25ac0f909fa 0x1a5411c44b781fa 0xab418e44b9849e 0x6b40cc42ad8642) (w 0x12fe10282508977 0x14ac26884dd8a3a 0x141a27ec29709bf 0x740e7453f8b4e)) (q (w 0x12140ec80d50bd6 0x181c09884610b86 0x74c21384290b9e 0xa5c24a80b10482) (w 0x14ac2d1810f052a 0x129c26e84d109c6 0x12ec0e7401d84d6 0xd9c2f5810f83a2))) (q (q (w 0x9ac1df801d004a 0x3c400485f30bae 0x35c07e80ff01f2 0x180c30486050d7a) (w 0x7632186a100de 0x12dc0a884bb03a1 0xd9e12480cd0816 0xe9c184837107bd)) (q (w 0x24175831d0752 0x4a409580c50186 0x13760aa85ea8977 0x1344288840b06ce) (w 0x129c0e982970a56 0x5440e784dc86cf 0x14ac26885110816 0x129c1358367052a)))) (q (q (q (w 0x4b42e143678482 0xa6413b81d90bae 0x1444268852b052a 0x17ac36381ff046a) (w 0x14ac07d44e3894e 0x144405284d104ba 0x54401282370192 0x181a064c0b5094e)) (q (w 0x12540a1842903e2 0x98c25383ab022e 0x7bc13d814e81f7 0x10a404a86070286) (w 0xb4c0138419063e 0x3ec25a83a70012 0x169411a81ff04ba 0x134426385110ae6))) (q (q (w 0x74c14c852b0a5a 0x7440e78177035a 0xd9c2f984e30192 0x12ec2e784b70482) (w 0x17ec00e8129016a 0x190c35086050c12 0x7603784a70ce2 0x1492037c33b0549)) (q (w 0x109c24a40fb899e 0x175c1df826d083e 0x7407884a70c12 0x17ea13dc6430d42) (w 0x9ec1b3c64305d2 0x13442d183e3003a 0xba420f427b8a3a 0x9b424a84270bf6))))))) (q (q (q (q (q (q (w 0x12ee1f184a7077e 0x4ac267c2410b9d 0x175c25d860889c7 0x190c350801d09c6) (w 0x9ec09480b5046a 0x13442d182050d42 0x147c26385130a3a 0x19cc0aa81c684f7)) (q (w 0x141c0bb86a107c6 0x9ec029851f098e 0x93c135860884f7 0x9ee0bb820504f6) (w 0x45c1ef830d083d 0xdc41ae80ad04ba 0xba407f83a9074e 0x7432185fb0be6))) (q (q (w 0x9ee13d86a107c6 0x17ec25dc2e90849 0x190c13d83e3003a 0x1aa422d81ce84f7) (w 0xc82271c1b30326 0x138c20f450785d2 0xc8418e8029084a 0x7433885fd05d2)) (q (w 0x17f403f827b0c86 0x3e407e80090ce2 0x1a84321827b01fe 0x11c024842489c7) (w 0x17f425d801c8a3b 0x12ee13d86430ce2 0x64c1ef811704b9 0x12ec20f81b3061a)))) (q (q (q (w 0xea41d380ad06b6 0x1fc174807b0cde 0x19c435085fd0106 0x138c321827b003a) (w 0xdc4053835c822f 0x4a432183a9074e 0x45e27181170d42 0x45c17486710bf9)) (q (w 0x7600e827b0c86 0x108208bc67106cd 0x132c297427b886a 0xf7e238849e86cf) (w 0x162225dc029039d 0x14ac14c436786ce 0x149634a823289c7 0x10922a0c435093d))) (q (q (w 0x9740c94543822e 0x150c20f843d093a 0xea41d3866f015a 0x49c03d807f0106) (w 0x49e3218117003a 0x3fc00484bb0325 0x2541d384b5096e 0xa941a883c90262)) (q (w 0x107c21e84350876 0xc8418e82c3084a 0xd461e483ca812b 0x49c04a43cb8746) (w 0x2563218117003a 0x25408bc6710bf5 0x9c00440958d42 0x150e33d8234824f))))) (q (q (q (q (w 0x109c1ef456b852a 0xbac1d443df88d2 0x15ce2c585788adb 0x15fe2528227093d) (w 0x161e0d981b70399 0x6be0d781b50399 0x7322c3c587094a 0x940ae459182d6)) (q (w 0x16f60e681d102d6 0x1706087804b03a1 0x144c2e2c5a70ae9 0x159c1fe84048b93) (w 0x60412a851f098e 0x8142e085eb02aa 0x3fc00485f30052 0x12d41d380d701fa))) (q (q (w 0x25430282a70d42 0xd4432181170642 0xc741618643003a 0x94a07ec1170642) (w 0x15e4265852104d2 0xdce1b9835c8acf 0xc7a2b3c5670831 0x116c22245df8676)) (q (w 0x65c25081cf0bc3 0xc7c105814d043a 0x2940048127004a 0x25400e825d04be) (w 0x3fc09482eb05c6 0x45c32186a101fa 0x3fc35f8128824f 0x49c13e86430d42)))) (q (q (q (w 0x30c00445e5803a 0x7b40e745e9818a 0x17a426781430192 0xa040a785e50d8e) (w 0x4a4093827f04fa 0x1a8404a801d01fe 0x190c08b80fd05d6 0x54408784dc8193)) (q (w 0xdcc25141278816 0x175c1e684b5074a 0x14ac14a826304d2 0x133c093851109a2) (w 0x17cc04a801d094e 0xbac2f480b50192 0x1a8407e8643022e 0x133e1fe841a824f))) (q (q (w 0x131e28984c70aea 0x5dc0c085bd0bd5 0x25430282d3098e 0x131e07e80c90be6) (w 0x17ac26381550815 0x3e40048025021e 0xbac35080b5024e 0x254321811701fa)) (q (w 0x1292012c0c90be6 0x17842bf4127884e 0xa40ac831f029e 0x17ac2e08587039a) (w 0x56630281770302 0x14842658579099d 0x240ac826304a6 0x45c17182eb01f2)))))) (q (q (q (q (q (w 0x4a406b8643073e 0x3242f986a1004a 0x3f416980950c0a 0x109c2b3440b803a) (w 0x175c0ac840b094a 0x3e4078839f0012 0x17cc012812901ae 0xb8c17586050192)) (q (w 0x190c08b80fd05a6 0x963508095003a 0x10542c9859d0aed 0xf340a140c988d2) (w 0x3f607d824e81e3 0x1d400e80f1074d 0x2432180f9019a 0x9408b807b00fe))) (q (q (w 0x14fc2ba40f18d42 0x102e20d81c302b3 0x17cc12f82810285 0x19cc00e81770302) (w 0x1d404a86050ce2 0x1ec03f800901f2 0x1a843218025022e 0x132428a8232803b)) (q (w 0x13261fe8604898f 0x76420544cb812a 0x3c4169801d0996 0x2543028053019a) (w 0x1d42e186710ce6 0x763508025022e 0xea416983fd0815 0xa5c13480d1015a)))) (q (q (q (w 0x70c28284d10a56 0x2543028053094e 0x19c433981d90c06 0x4ac2eb80750b86) (w 0x1ec03f800901f2 0x1a843218025022e 0x71200ec01d0b9e 0x14ac268850502aa)) (q (w 0x17cc12f8263052e 0x76400e81770302 0x1d400485c301f2 0x45c302807b00fe) (w 0x129c33886430ce6 0x9402986a1012a 0x14dc2cf854c803b 0x2561e08666804b))) (q (q (w 0xf14068c33f07f5 0x45e253862281e3 0x172a205c4790945 0x132e2df85ef03b2) (w 0x4a2267c4290929 0x10a422943a18742 0x13762ce856889a3 0xa92282c0450639)) (q (w 0xf0c1d145118786 0x14fe1bb82a48a2b 0xe922a6c0830639 0xe2415245678606) (w 0x14461e085108ad3 0x7e60fd814903f1 0x12520fdc3df0829 0x19d21efc4a70d6e))))) (q (q (q (q (w 0xcfc18d45758672 0x143e340850e8af3 0xa7400086cb0a6d 0x161e1a482a48a6f) (w 0x175a2c9c66b0bf5 0x8d22cec60101c2 0xed424a45bf840a 0xf722e0c4a70852)) (q (w 0xc6a1edc3db0546 0xf1425143dd85d2 0x8d433d82988b97 0x6ae0d586348bc3) (w 0x13aa2b3c5670751 0x16ac1f745e58b4e 0xb5416d85368b57 0xe8c02682f285ab))) (q (q (w 0x19fc09242db874a 0x9dc14a45e9846a 0xc3422345ed895a 0x17c621484148bdf) (w 0x187c2abc5e50aad 0x15a22f2c0eb0732 0xd142c34569870a 0x117c0db85ee8b0f)) (q (w 0x89c12d45ef88ca 0x374090421d843a 0x16462c881d08bf3 0xfba282c04d0a09) (w 0x4822fec3970cb6 0x19fc11a45ff8c56 0xc94227461b8242 0x188e2d784a8889f)))) (q (q (q (w 0x12a42d285a70b5d 0x14f414e45a58922 0x16be03d81288a7b 0x12a2315c6570929) (w 0x162e2c585b38b66 0x12a412a80fb0b6d 0x146e29a851a8c87 0x196e25482350b6e)) (q (w 0x199e18e80230635 0x19ae09480270641 0x199a2c4c58b0b11 0x169c311458b867e) (w 0x19be19283f08b4f 0x19c618d86670565 0x19c228fc5a70a3d 0xa942ba85a785ca))) (q (q (w 0x145617385148ce7 0xa7233dc0eb0731 0x9414e453b8a76 0x15662b08558804b) (w 0x94233fc1030751 0x13c178451f8a3e 0x127a340c421083e 0x1740914695879e)) (q (w 0x1aa612082988d43 0x190230fc3e90c3d 0x1ec25b4641895e 0xf861f085fc896f) (w 0x22fec4ad0d3d 0x130c00044c18982 0x625e80008987 0x51a25ec4f5028d)))))))) (q (q (q (q (q (q (q (w 0x13e40a344f589ee 0x51e27d814689ef 0x12a214ec5390539 0x158427244a98b6e) (w 0x139e29a84e689cb 0xa7227cc59f09fd 0x166c000429d8b42 0x13d62cd84f48003)) (q (w 0x134a27bc58309ed 0x156c27044d38ab6 0x13ee2ad855289c3 0x14ea260c55b0981) (w 0x14a426a44ff8ab6 0x130e29484c289ab 0x942294c3e90bc9 0x9a414a45358cbe))) (q (q (w 0x1c05586c68a73 0x154e2c484528a77 0x13aa2adc2e30ce1 0x12417a45358a6a) (w 0x111a2b0c31f0636 0x160e22f8465036e 0x162625181b90889 0xa622cdc2750989)) (q (w 0x11c0cb459f8d06 0x16415583148b43 0xb561ab82d480b3 0xa522dbc6570bd9) (w 0x14cc14d45e58d06 0xacc18f429b8b52 0xbd434fc0490006 0x81430d46ad8ce2)))) (q (q (q (w 0x1abe0d984488c37 0x2235bc41f084a 0x13fc2b746bd8042 0x1afe07f83a68adf) (w 0x11e42c4c589093d 0x1b1606b83a48d83 0x1ada363c479093d 0x9ac34246b785d2)) (q (w 0x9dc32c85c08d93 0x196611384a48b83 0xa9234bc0d70d2d 0x117a1eac3d507ae) (w 0x1182161c2c70586 0xd62165c4630596 0x28623584690142 0xf5e17f82f90829))) (q (q (w 0xe9a012c0250141 0xfba050c10305de 0x18a409046cb877e 0xb2416686488c53) (w 0xe9c055835c8d9f 0xf0c17385150da3 0x2b429d42e78546 0x14ee1a9846c8a2b)) (q (w 0xbcc1d346d3874a 0x1a0621a86808dab 0xa52313c3290c4d 0xc3435746d78476) (w 0x127a357c41f084a 0xb4c0fd46d9887e 0x7ee1d283a706a6 0xa9236dc40f0549))))) (q (q (q (q (w 0x117a1c3c38d070e 0x1b441d14437886e 0x1b7613582968da3 0x1b7e23d827d0945) (w 0x96c12f80a90415 0x12f427c81848dc3 0x16c43598468830b 0x1b96113847e8dc7)) (q (w 0xb52373c6ab0be1 0x161c21b42d586aa 0x1ba60dc84a2886f 0xa92375c0b90241) (w 0x3fc12f46ed8612 0x1bc622084a08ddf 0x1adc35782a30da1 0xc6c16286708d5f))) (q (q (w 0x1bd617186d08de7 0x18d237bc1b30325 0xc8c348463582c2 0x11bc10984768df3) (w 0x1b04152421388d2 0x1b0615186f488d3 0x1bee1a886c70549 0x352357c2e90d5d)) (q (w 0x7e1598027003e 0xbb421280470639 0x7840f284c481ab 0x14fe181853e8dfb) (w 0x188237fc3cd0945 0xc1422f462185ca 0x1be19a806e8e03 0xa9419d840f0b05)))) (q (q (q (w 0x169e14f85a68e07 0x106a380c7010b05 0xd6c1d2470582ee 0x94e32e82528e0f) (w 0x1c26181829f0ce1 0x1582385c3c30de9 0x1b3e14f82c50d9e 0x122237ac6f50ad1)) (q (w 0x115c24f470d88f6 0x117c243849e8e1f 0xc1c0284487887e 0x1c460c78260860f) (w 0x1342389c269052d 0x75c25e436786ce 0x3a4260471583aa 0x90c14a40e581ca))) (q (q (w 0x75c0a340e984ca 0x3d412f424383aa 0x1c660c7825e8e2f 0x1c6e2c8815d03a1) (w 0x2ae1d380ab0745 0x10de1c284370ad1 0xbd238ec083063d 0xc14178471f8602)) (q (w 0x16d2178c4250842 0x5bc0ae47218966 0x97c054825a8e47 0x1c960da84628153) (w 0x1c9e06f83e90245 0x15aa287c50f0389 0xa222b5c4a70482 0x9042f0421b8436)))))) (q (q (q (q (q (w 0x19f633e82988bc3 0xea41d383710dd9 0x1c7e38f831e8ddb 0x1782394c19f0d99) (w 0xd9c36e45e1894e 0x90433e436783ce 0x183c1a185c68cfb 0x9422e3c1db03b2)) (q (w 0x1bdc20f45258a4a 0x56420c46f7884a 0x1cae153840482b3 0x1002396c35308dd) (w 0x1a240e0472f880e 0x1cce10282328e63 0x70239ac1db0d51 0x814127461d8c3a))) (q (q (w 0x14ac33c82328e6f 0x1b9624d86e48e73 0x1b7239dc1b90891 0x29c094473d83b2) (w 0xdc41d340a781f2 0x177a33fc67f06ba 0xff420b45df855e 0xff4235473f8302)) (q (w 0x1d0e207845e8e83 0x1d1621083050849 0x1a1a0e3c50b038d 0x10e4210450b82aa) (w 0x113e257844e8d0f 0x1d14210873b04bd 0x3f607e84a88e77 0x11435e474784d6)))) (q (q (q (w 0x2a435ec1cd0396 0xa6c267474984be 0x111a14dc277076a 0xc2e23084650616) (w 0x30e06180f70251 0x96a07bc0ad0751 0x5b40e54447843e 0x9fc370474b82e2)) (q (w 0x1ba6374849e8e9b 0x6be0c581af04bd 0x1192223c219088d 0x10d4230474f8b0e) (w 0x1d4e16c83108ea3 0xea61d4856705e5 0x11122b3c20b04c1 0x82412c4445861a))) (q (q (w 0x9660c782f08413 0xbc625084450945 0x53a149c7390525 0xf62222c1ef03d6) (w 0xf54184866906a2 0x5c4230430986f2 0x7cc0fa814e8e73 0x1c5e14087168eab)) (q (w 0xc5415f800f0059 0x3e193808f07e6 0xafe21a86590a81 0xc2625083090949) (w 0x128232cc0530399 0x16aa3abc47b04fa 0x16ae1f6801d0966 0x128c1238281027d))))) (q (q (q (q (w 0x1d661a684790912 0xa523adc58707f5 0xb641cc475d8482 0xd2e1a582a48ebf) (w 0x105a3b0c66908d1 0xba418e47638302 0x12cc120859e8ecb 0xff431c85b28ecf)) (q (w 0x73c02381ca8c73 0x5cc0b781ce8ed3 0x1db6208830a8ed7 0x154e25881e70aa5) (w 0x1b92329c2690ca5 0x10c183437986f2 0xa6014815c860f 0x19ea36ec4ad0db9))) (q (q (w 0x12ac268467b87d2 0x1b9619d874289a3 0x1a82267c4ab099d 0xfa432243eb87d6) (w 0x1a8616486ce87d3 0x19ba367c3e50e41 0x12cc14a466f895e 0xd9e25883668e43)) (q (w 0x156a3b6c1490ed9 0x12ac2e0429f853e 0xa6e258829a8957 0x32a007c3e3001d) (w 0x19ba063c0c7000a 0x12b439e40cb87c6 0x156e258873487c7 0x1d1a2e0c4ad0d91)))) (q (q (q (w 0x79c14d466f895a 0x1341cf82f48537 0x1cd60f8874e8d93 0x66239ec3fd0801) (w 0x1d1e0e587690366 0xfea3b4c04f0559 0xa841518371069e 0x1dbe03f85de869f)) (q (w 0x112621087450891 0xbb600182ed0559 0x612018c2cf0061 0x149a0c2c041033e) (w 0x12ec190419f89ee 0x13408342cf8102 0x1bca083c0a904be 0x3dc12e44bb87f2))) (q (q (w 0x3d41d340f78202 0x133c21584d081eb 0x41e1cf81068203 0x1082215c51d09e5) (w 0xc72293c449036e 0x19c2023c047009e 0xfd4244477185d2 0x79c255437986f2)) (q (w 0x12ae1fb801c87eb 0x191a3b9c0dd0bb1 0x1dca0acc18102b2 0x1724119464781d6) (w 0x8141fe81550ec6 0xbec1b2856e8b93 0x11ac15c8165081a 0x1004202841b08de))))))) (q (q (q (q (q (q (w 0xff40c085c90382 0x145c2b986370cda 0x81411985130182 0x5dc0e5416582aa) (w 0x2e42e742fb82a2 0x840cc81cc8a2f 0x37c2ea456f8006 0x1ad42b7815c8b93)) (q (w 0x1cc425446b582da 0x1d8e1a184648e63 0x8e23b9c0dd0dd5 0x61a3bac09b0406) (w 0x1dde1278251007a 0x175a308c47b0c21 0x1bfe30486010dfe 0x178c33b80dd0a3d))) (q (q (w 0x7409986768ef3 0x94e12983988ef7 0x1b7230dc5170c35 0x15e4163846503a6) (w 0x1a7427486448efb 0x4bc300852b0bc6 0xc7402983c70efa 0x1df625684948c8b)) (q (w 0x1df42d485330db9 0x109c32285d704da 0x1d6c1d581d30586 0xa941638465058a) (w 0x178a136c5870af2 0x74317457980b6 0x19161db84fe8b53 0x1c5a2cdc2710b35)))) (q (q (q (w 0x4e42e74717831e 0x1a7435786768efb 0x1e0609d85d68eff 0x6223c1c13d0b9d) (w 0xedc29e47858072 0x1e140e243b78776 0xeec32247858382 0x1e1e09b85c28c8b)) (q (w 0xc7a09dc13b0b85 0xbac18e478980a6 0x1e3609c86028f17 0x19ba167c1fd059d) (w 0x4e42eb478f803a 0x9b23c9c0dd0f23 0xb9c17480d10782 0x12a433b869d0efe))) (q (q (w 0x1d742e7848b0716 0x14ac3c7826b095a 0x814127863301f6 0x9b60bb826b0c0a) (w 0x4123bfc3e50bc9 0xe9c05581390096 0xeac00e869d05a6 0x10a4267866f0832)) (q (w 0x18cc2d185210ae6 0x17cc0bb826b049e 0xcfc37286708097 0x7433b82d3084e) (w 0xff4337841b082e 0x1d742e7804b0c0e 0x148431985730a56 0x5dc1368205049e))))) (q (q (q (q (w 0x12e2f9826b095a 0x942082c2e50845 0x18bc08ec5bf023a 0x9ac25686790c66) (w 0x9ac25686bb040a 0x19dc174869c84db 0x13d4280877685cb 0x19bc07d85c1033a)) (q (w 0x9ac256801d0952 0x13d613685e28847 0x173c17287930a3d 0x8fc11e82410846) (w 0x12b40dd842509ea 0x81430285e304d6 0x13d60f385c28847 0xc8c1a083670b85))) (q (q (w 0x1e3e09e85c28a03 0x13dc239854f06b1 0x38c075846b08de 0x19bc28f80c102fa) (w 0x5f613584ad0c46 0x34414f83c10e05 0x195c3894359867e 0x170c2eb84cf03ce)) (q (w 0xfec09e81390756 0xe2c1ac86070a02 0x5f400e86770d3a 0x8fc11e82410b9e) (w 0x12b424583fd04da 0x81420985e304d6 0x19e4319811c82fb 0x4762f286bb040a)))) (q (q (q (w 0x17cc025817d0845 0x147c11585fe8097 0x1a74075851e82fb 0x1a32115c5e30c02) (w 0x16fc12880b501ae 0x9b610286790c66 0xfea211c1350b85 0x109c22d84950756)) (q (w 0xb9c21085270ad2 0xff439645018916 0x72a2a7c6050752 0x4a403c854f0a02) (w 0x2d40a880d702ee 0x944127801d0b26 0x9b434585bf0e66 0x19e4319858f0c5e))) (q (q (w 0x12b414a852b0a5a 0x72280c20504d6 0xc9c348454f8266 0x4ac30185d7077e) (w 0x1cc2e1877b0266 0x74c0e646578bf6 0x19be33785c102ee 0x19ba32bc6570ef6)) (q (w 0x12b432b80830a9e 0x140412085cf040a 0x175a025c04b0be6 0xa8c3854501825e) (w 0x5dc0a884b88caf 0x180a25cc1cd039e 0x2fc100466f827a 0xa0c142814e8d77)))))) (q (q (q (q (q (w 0x129416583d48e17 0x1be4232472d8882 0x1dee01087228df3 0x1d3c0a7816f0e8d) (w 0xf4c252872d086a 0x17fc125865a82df 0x92c341875c8497 0x92e2e782410a2e)) (q (w 0x7430184b30d09 0x11da396c13903a6 0xe4100436586ca 0xfa432180bd017e) (w 0x154a3cac0eb0c3e 0x7b430385c3065e 0x109c0db814f03de 0x1e5437f847b094a))) (q (q (w 0x14cc14c823f097a 0x12cc36784a9099a 0x814304801d0c06 0x99c13181d30216) (w 0x7b62f1813904ca 0x1cb22a9c1390039 0x104423041ed83da 0x8e2396c70b0932)) (q (w 0x12f41008157017e 0x38c073824f033a 0x147c32f851b047a 0x188c25486850bca) (w 0x12220abc15f040a 0x181c1c582470822 0x55c25984b10c06 0x55c38584a282af)))) (q (q (q (w 0x30406b86d282af 0x81411586230a3e 0x1cb40b7415f88e2 0x180c303847b08f2) (w 0x55c0af84b30962 0x18240f685530bc6 0xfa20abc5f30096 0x190c26681770cb2)) (q (w 0x1af20afc0eb0b6a 0xe8c1d2841d01e6 0xff4302815f0c02 0x304235846d06a6) (w 0x128c23884a50c46 0x5ba0afc263040a 0x180c303847b08f2 0x128c0af84b30962))) (q (q (w 0x98c2f9804b0c12 0x17cc2a981ed02ae 0x181a0abc5e30096 0xe2c068813d09ea) (w 0x188c3bc8297003a 0x944319852b0cbe 0x9a410285e301ba 0x17ec1f5878e82bf)) (q (w 0x180c303838b01a2 0x13340af84b30962 0x9a406e82510a46 0x8142f181570bae) (w 0x8142f941578be6 0x74c2a1829082df 0x173c12085e30a2e 0x17a402984b8833b))))) (q (q (q (q (w 0x145c2b58241033a 0x1dca0cec5cf0bc6 0x14ea0f6c0dd0a6a 0x8ae2e583a508e2) (w 0x19dc1d182e90991 0xfae2f1861f0c02 0xd4c1f586c50c35 0x128c238846b08da)) (q (w 0x1334060861f0c02 0x98c2df85190a26 0x173c28b8241033a 0x12c30485f302ae) (w 0x14da0abc16f0bc6 0xec0cec36305ee 0xfbc1f880bd017e 0x187c1f4867b072e))) (q (q (w 0x148c26685590abe 0x180c07584b304a2 0xf541e98601056a 0xeac2f18553079a) (w 0xfae06e84f087d3 0x7bc207870d029d 0x181c334838b03d6 0x12cc258823b0c06)) (q (w 0x10760e982970522 0x2f405f80330401 0xce06e85f90246 0x12e600e83c50d39) (w 0x4440d180330979 0x94429184e5099a 0xa5c14a823f047a 0x1d3a019c0dd0756)))) (q (q (q (w 0x19a41e78111881e 0x12cc25886030c0e 0x175c1f5841d0066 0xce25c85e307d2) (w 0x2f405f80390339 0x19ec1cb83ef07e2 0x157c090812304aa 0x14c427486330aaa)) (q (w 0x19ea0cec0eb0a56 0xe401d82550cba 0x48c05e80bf0402 0xe0a0d1c0eb0242) (w 0x15741cb83ef06aa 0x68c27584e90d36 0x8fc25e814709f6 0x12cc07582b5019a))) (q (q (w 0x12f40f18786819b 0xb6419841a38346 0x1bf42a5818703c6 0x14f414e8503028e) (w 0x1041b182f709fe 0x19ec1cb83ef07e2 0x197c34d855d04aa 0xa640d184eb09d2)) (q (w 0x3ac259819d019a 0xf4c30082b50c06 0x9942eb83cd07aa 0x6ec019826704d2) (w 0xce25c83ab0bc6 0xfbc13383630c69 0xa6417b83970462 0x19542ae875d01d2))))))))) (q (q (q (q (q (q (q (q (w 0x13a40ce86290d36 0x14a425984eb09da 0xad430180eb0c3e 0xf341ea83d30c02) (w 0x7b2066c2410756 0x145c06685d704d2 0x55c25c80330b9e 0x12c30485f302de)) (q (w 0x33609580338bc6 0x3a6295812f0b51 0x3342e78241052a 0x4bc30141578066) (w 0xcc0ab816f8966 0x74c074829882af 0x3a62e7824102de 0x190c193803f0625))) (q (q (w 0x14c04181770bf6 0x54410081cf0396 0x2ec0f18733097a 0x1d9c28d8549016e) (w 0x170c25485b50cb6 0x4bc096801d0c06 0x3a401fc2050482 0xcc0b780cd0b9e)) (q (w 0x17cc0ab826504ce 0x3a61978452819b 0x74c38985a90a55 0xcc09986030966) (w 0x55e06685d70be6 0x1e4182843505e5 0x4a424f83a703fa 0x167405a801d026a)))) (q (q (q (w 0x9b42df84a901ae 0xa1c0a58227097e 0xcc0258609036a 0x14ac31986790a66) (w 0x55c2e782410522 0x17cc06685d704d2 0x8ac00e407983a6 0x12fc25480d70b3a)) (q (w 0x12c3048079040a 0x14ac2c786330a66 0x55c2e782410522 0x17cc06685d704d2) (w 0x7ec2ce407983a6 0x18cc25f83fd01ae 0xafc302858f0d56 0x181c0f581ef029e))) (q (q (w 0x1e42eb82690962 0xa44295804b0c12 0x9a40ab85cf0482 0x74c2f980cd0bae) (w 0x13e41fe877680f3 0x8f41a984bd08de 0x35c2ce8295074a 0x77c29980fb0182)) (q (w 0x12a4311851f03c6 0x742e182050d0a 0xcc0dd81330262 0x17cc06685d704d2) (w 0xa1c0a5815c82af 0x5be0dc87470ade 0x81439982fb049d 0xa5429586790c66))))) (q (q (q (q (w 0x9a40ab85cf0482 0x1e42f980cd0bae 0x1264240846082af 0x127c2a0816e830f) (w 0x120c3ad416f830e 0x181c0b784a308f2 0x182425984b10c06 0x55c03c80cd0096)) (q (w 0x336102851e80f3 0x12fa0abc1350065 0x16741f8856301f6 0x19a41a8801d0c06) (w 0xeac23182cb0646 0x5dc03981cc82df 0x3ec0f3824f0b86 0x1ce10284a90d0a))) (q (q (w 0xf4c00e81d30b3d 0x103c35a848881f7 0x125c21a84410e8e 0x3ec1ea86a50596) (w 0x1e409585cf0482 0x61e02586090066 0x1cc1328267007d 0x181c09585cf003a)) (q (w 0x173c12080fb030e 0x18242f983d30256 0xfe03c80330096 0xa40e881770e6d) (w 0xc9c2fd80830e3a 0xcc0f881ef0b86 0xeac00e86530646 0xa5c295863300f2)))) (q (q (q (w 0xfc2eb82690c06 0x9b207dc1d30be6 0x17ec09885cf0482 0x181c19783250b86) (w 0x194c14b852b01f6 0xeac019801d0c06 0xfc2eb826900f2 0x1c4a07dc1d30be6)) (q (w 0x3ec1e2859d09be 0x1e4025860903a6 0x17cc01f85d704d2 0x15bc39186f881f7) (w 0x5bc21a84410e8e 0x12c30480730c0e 0x9a403c83ab0066 0x180c00e80fb0be6))) (q (q (w 0x13f2039c03f0bae 0x9a4088860703ce 0x55c2ce85c30bae 0x1cc33483c5079e) (w 0x18242f9803f01f6 0xa4201fc0790096 0x74c2e7824109be 0x1674088813304d2)) (q (w 0x19a41e283cf0bae 0x12c4301860707a6 0x18242f9803f0966 0xce03c80330096) (w 0x49201fc3b10d21 0x39c1008065017e 0x5f438a84cd01c6 0x12e3bf86850d9e)))))) (q (q (q (q (q (w 0x180c025823d0efd 0x9ac25685eb003a 0x1e3a025c5e30c12 0x12b42e0824b03b2) (w 0x12c2f586090bc6 0x12fa039c0330be6 0x18cc0aa81c5023e 0x9ac36e852b0c4a)) (q (w 0xa7c2b4835880f3 0xd343b1840f0ee2 0x76c0ec86070b86 0x19dc34e807903a6) (w 0x17cc2f1804b00e6 0x12e30480330bd6 0x170c12081310b9d 0x14cc13583e3052a))) (q (q (w 0x1032039c4ad0952 0x1e620084050572 0x146c10187750a3d 0x7403940e38952) (w 0x182401985eb0be6 0x76421140738096 0x1a9418682a481cf 0x81414940fb88c6)) (q (w 0x47e0aa826b095a 0x55e12081330b9d 0x1cc0738609023e 0x17cc01985eb0096) (w 0x1ce05e86ba8097 0x181a07ec18101f9 0x74c0ed84070ea2 0x4400b81c50806)))) (q (q (q (w 0x5fc0bc81470982 0x3f412782390c0a 0x1c8411f823d040a 0x14cc344851b09ba) (w 0x12a42d880e30cbe 0x180c259801d0c46 0xcc2f585f302aa 0x11e403740178096)) (q (w 0x11ac1b2846e81c7 0xdac1b683e081fb 0x11b423884770dfe 0x93400884c1013a) (w 0x7040e2859902fe 0x8fc1458147098a 0x146c10287330472 0x188c25480c10d12))) (q (q (w 0x12cc00e848b02aa 0x99413382630c06 0x17ac2f9801704d2 0x1302008c04b0066) (w 0x118a00bc06500c2 0x76409d409d886a 0x47e28b85e28183 0x119207dc37701f5)) (q (w 0x3042f0413b867e 0x4e42e785170cb6 0x178c08e82690bae 0x55429240c1840a) (w 0x170a08ec2050f26 0x186c02d80dd0f02 0x37610285170bd2 0x37408e82690f21))))) (q (q (q (q (w 0x3062f180c1094e 0x9a40af84b90a3d 0x1e4c10281390bae 0x5e40a340dd8bc6) (w 0x8b405e81c1002e 0x19b426681210246 0xa3c25f85210a46 0x1e4c06e84a7051a)) (q (w 0x8fc11e82410b9e 0x17ac2f985e30182 0x12e008804b0066 0x1cca060c2690a01) (w 0xa44295867902aa 0x55c06085eb01ce 0x4401985f30096 0xce208814e8023))) (q (q (w 0xe0a025c1370b9d 0x1b6a060c29d0aa2 0x37623184650886 0x374073c3470695) (w 0x88c10f84a081bb 0x55e341863e823b 0xbc20afc3d50815 0x171420d416f88f6)) (q (w 0x175a0bcc3fd0c46 0x154366417d8efa 0x5fe34b823480ab 0x5440df81cf0bd5) (w 0xa620c3c1d300a6 0x9e20cec23f03c6 0x18bc0a2419f833e 0x10440fa8464828b)))) (q (q (q (w 0x7a40e641a38686 0x76c34241b98316 0x41621d8104837f 0x74613f827d029d) (w 0x60e0ec805f0305 0x77e2ee82770c29 0x78e06586510c7d 0x180a0c4c03d0311)) (q (w 0x59c25e41e98966 0xbdc1cc41678402 0xeb431186910d36 0x7b610b849283d7) (w 0xe5a0dfc4b1037d 0x1cf20fac39905aa 0x17c2e141fb82aa 0x48c2ab875e8407))) (q (q (w 0x85e28e82ec840b 0xcac196837f0a79 0x89e19784d08447 0x8ae2fc861f0bb1) (w 0x1b22118c4290b49 0x5d4018424b8606 0x5d61f387528063 0x18fa126c4b10c4d)) (q (w 0xdbc1a7424f8962 0x446150811084a3 0x78a12ac3e50c51 0x41c12f41e38966) (w 0x97e1f3875e820f 0x7d206ec1f301b9 0xa8c36a41f587ce 0x9961d4835d06e2))))))) (q (q (q (q (q (q (w 0xa5a133c1c90639 0x98c36b42698c3a 0x7b60f6829484d7 0xc6a10dc6870435) (w 0x114156426d80de 0x9441ae4045809a 0x1adc12b85ca809b 0x199a128c2e9084a)) (q (w 0x19fa12bc01d0aea 0x1c1a081c0070206 0xc1436840f981f2 0x13400e42798546) (w 0xa360c781f6809b 0xa3e1758505074d 0x93e12781db0c95 0x7433b86570ad1))) (q (q (w 0x40a149c01d07f6 0xd9c2f9410385d6 0x16140f384d0853b 0xb4c1fe85f10d56) (w 0xcfc30383230746 0xa4c30483410b86 0xae6302801d0cee 0x151408083d705c1)) (q (w 0x81c12d84c304c6 0x11bc0bb804103fe 0x1aac2c785f1082e 0x79c21484d10b0a) (w 0xa7408180090016 0xae41a9835b07fa 0xc8c187838f0c0a 0x170c2ba833f0c0e)))) (q (q (q (w 0x19dc14986090682 0xa4c19f86af003a 0x42005c677003a 0x11e417283a704a2) (w 0xccc2ba800b08d2 0x19dc149833f0672 0x175a005c69d003a 0x106005801d078e)) (q (w 0x109404981c90109 0xba43b2825701aa 0x2541e287030222 0x2c1e183c1054a) (w 0xc6a042c01d0cee 0x11ac16982290e56 0x1594355858f0be2 0xff425384910b46))) (q (q (w 0x9dc1ef40d58852 0x1224163831b05a6 0xff411d80d508e2 0x1abc30285b70852) (w 0x25402080850c0e 0xeac33b83c50c12 0xf0c2b483c1054a 0x133a04ac01d0016)) (q (w 0x181404a80d584ee 0x10404286070d5e 0x19dc00e83c50c12 0x2e34e800b0756) (w 0xbd418c85050865 0x1ac2020c00b0ac2 0x153430c85eb00a6 0x7400581350b86))))) (q (q (q (q (w 0x2b43888086810b 0xff4373852a812b 0x181c20785ee8203 0x18241d58605099e) (w 0x440c785ea84af 0x10840bb85fb0306 0x1a2c24a842704ae 0x9dc12082950a5a)) (q (w 0x175c2e186090a22 0xeac2e78593078a 0x4d4099812f094e 0x10620c1c01d0016) (w 0x127c35586090852 0xa5424186070a56 0x724131817708c6 0x29c28a825d04c2))) (q (q (w 0x9e4169835d015a 0x4407f83a7074a 0x15a412082e70c0a 0xfec2c985cf070a) (w 0x2c09984a70306 0xc0c02040a7803a 0x29c00e800b0266 0x29c04286708083)) (q (w 0x5cc0d6828c810b 0x2b6231842108be 0x182413b862b0bd9 0x129c0568427086a) (w 0x4bc2eb8011026a 0x9a20c1c01d0016 0x5dc0c785eb02aa 0x9dc24a84270842)))) (q (q (q (w 0x4bc2eb8011094e 0x1c6a12bc01d0016 0x20c38e818f055e 0x127412d42698016) (w 0x8cc0bb81ff0842 0x9a42f581550382 0x1a2c12b86090cd2 0x14ac29686250cf2)) (q (w 0x60c30381e7022e 0x170c12080850082 0xeac05381350022 0x7400581330b9e) (w 0x6640a480288083 0x87c1bc4085821e 0x21412e81af0512 0x1c6c004868d014a))) (q (q (w 0x153415782c7073e 0xf1409780830e3a 0x740998041096e 0x1822042c0a70016) (w 0x175c302860701aa 0xa64296868b014b 0x132c1d5812f094e 0xf141e183c10e06)) (q (w 0x2c09a80a70082 0x4cc2e78241003a 0x1a3206ac01d0016 0x214159839f004e) (w 0x2c06a871d0a9a 0x3da042c041014e 0x6cc00485ad06f2 0x107c37b82c70222)))))) (q (q (q (q (q (w 0x1dc42a6858b084a 0x21417483dd0d6e 0x1041e283c3096e 0x7400581350266) (w 0x1c742f54041814e 0x10041ff8155054e 0x109c22f840707fa 0x181c2b2868b092a)) (q (w 0x17b414d852b0a5a 0x29c25383b504ee 0x170c09785d70c02 0x4cc2e78241026a) (w 0x12ea042c01d0016 0x1824241849f060a 0x29c3028569010a 0x1bd400e804107f6))) (q (q (w 0x1041fd8385014e 0x19cc00e4085803a 0xfec1c28389010a 0x10600e80a70082) (w 0x9dc2e640858956 0x14cc08b82970482 0xc8c25384d10b1a 0x2a053c1e70082)) (q (w 0x180206ac01d025e 0xcfc303860507ea 0x10400e83410b86 0x3562c980d50bae) (w 0xce406a87610c11 0x742c98333067e 0x12409440d58082 0x174405385b88093)))) (q (q (q (w 0xbcc16b804881ef 0x741fb83a70602 0x35400580ff0082 0x98435587048093) (w 0xff414a81ff0a56 0x174c0ef82410ad6 0xb4c19f84a70c26 0x4a405a801d025e)) (q (w 0x10404283a7062e 0x12400580d501fe 0x4042f6410f8022 0x90430280a70b76) (w 0x4bc169834101ee 0x21402083a7003a 0x35400880ff0092 0x29e304810f0016))) (q (q (w 0xccc19f833908d1 0x35400e83c50082 0x354024801081ab 0x2c00e8133014e) (w 0x21e0c780868093 0x124130821b0ddd 0x18f2053c00b01fe 0x5dc0c785eb03b2)) (q (w 0x12d2053c049014e 0x13439d8005010e 0x17b42958625014e 0x18242eb85c30482) (w 0xe9409781350b9e 0x164c07f80850142 0x124005801d0022 0x14b43458256810b))))) (q (q (q (q (w 0x9040f38117076a 0x182430385c30bae 0xcfc09785cf0c02 0x10400e80850682) (w 0xcfc35b80490016 0x10400e80850666 0x2c00e81330092 0xdcc2a0804c810b)) (q (w 0x742c983c50092 0x25425a404d810a 0x2841d2804d000a 0x2c09a801101fe) (w 0x742c983c50092 0x109c3634049810a 0x45c29786a708a6 0x153c2e782410aea))) (q (q (w 0x170c0f383230016 0x19a419f86070682 0x1040248339010a 0x71a005c4a7003a) (w 0x1a4200ec00b02aa 0x2c31740418016 0x13600583ee8093 0x1792042c00b0d09)) (q (w 0x2c0df40878016 0x2860058204812b 0xa540e982630e91 0x3560058156814f) (w 0x16c205cc0b90cf9 0x29c14c40f78016 0x4060058120814f 0xfca087c00b0249)))) (q (q (q (w 0x2c09141178016 0x48e00586408243 0xe5a092c00b0731 0x2c1ca41578016) (w 0x6be00583f08307 0xc4a0d9c00b0735 0x2c18a41bf8016 0x77e0058310838f)) (q (w 0x1932102c00b0c59 0x2c2fe421b8016 0x9a600584a884af 0x16d213cc00b0c45) (w 0x2c2d942898016 0xa4e00585fe851b 0x18c202cc00b00b1 0x2c31c429b8016))) (q (q (w 0xace00586e2853b 0x1baa15cc00b0ecd 0x2c2d242bf8016 0x94e00582528597) (w 0x5e201fc00b007d 0x2c39841798016 0xb86005850a85ab 0x3320f5c00b03d5)) (q (w 0x2c11840cd8016 0x8ae005822a8463 0x512172c00b0d95 0x55410d400b8016) (w 0x86e2568608828b 0xb42173c0e104a5 0x57200dc0230036 0x1222010c1cd0042)))))))) (q (q (q (q (q (q (q (w 0x1dec0e64023886e 0xb64302415d8396 0x40430f85c885a3 0x5160a285e285db) (w 0x14f2179c5790b85 0xc7a17bc37f0702 0xbfc229406d80da 0xcac2ae8585035e)) (q (w 0xbfe197808e85f7 0x59a051c0a30231 0x26c01a81a7001a 0x43c046808f0242) (w 0x1ca201ac21500b6 0x26c01e801502c6 0x43c09081c50386 0x5610a833d0d12))) (q (q (w 0xedc262859b03d9 0x16e2208724807b 0x14cc14c8015052d 0x23e2998268802b) (w 0xa6414a81610b35 0x58e38f832082c3 0x17aa0b3c21f0945 0x1b7c0a741a783de)) (q (w 0x20c09f41ed8022 0x24c0a682450b5a 0x12cc258860e842b 0x12cc0b2860c860b) (w 0x128413f814e82cb 0x65a187c21b0eae 0x6b402382f504ce 0xf3c1e8866504cf)))) (q (q (q (w 0x4740a743118436 0x1bc23c848902e2 0xc4e0d6845d08b6 0xc14189870904cd) (w 0x1b6218ac21b0622 0xc1421f845f0902 0xc6610d83fb04ce 0xa9218dc3130435)) (q (w 0x1dac0b8848908f2 0x7f419c83330392 0xc6418d830503f2 0x6b610d81ad062a) (w 0xc1419c83330ec1 0x1f43b441c98436 0x1f60ca81990006 0x6562308411061d))) (q (q (w 0x65c2d080030ed1 0x66619f81e8832f 0xbd433841c98392 0x1194023843f081e) (w 0x12c4303404788c6 0x6b40e4804703f3 0x52c16740478436 0x1bc2d382a4835b)) (q (w 0xc6c0ca41c98dca 0xb4c1738661015a 0x98c2ed8663083e 0x12841d583d50cd2) (w 0x5dc0e484790a82 0x7e421a84b30dca 0x1832023c0470436 0x111c37041958966))))) (q (q (q (q (w 0x8ec0b286610393 0x122422b830882cb 0x8601081ca83fb 0xb3e208817108c9) (w 0x119421f840f0d59 0x1112173c09d08c6 0x1584157871b042a 0x1b94220843503ee)) (q (w 0x3441e983d10cd2 0xb9c02382cf03d2 0x652068c21b0332 0x18f210ac6610e7e) (w 0x60410a857d0d12 0x53c0ca81ef0bd6 0x126437083fb0cc2 0x1164244847b092e))) (q (q (w 0x74c2138441086a 0x16c0a741818436 0xc0c10d84a50afe 0x104434f827b05ea) (w 0x604372845f0ce2 0x86c0cc82e701a2 0xa1a023c1f9008e 0x4540048193035a)) (q (w 0xe9c055842504a2 0x85c174843d0946 0xa9423486fb08f2 0xf141fd86570672) (w 0x346023821b060a 0x45620882cf0911 0x7a200dc01b0bbd 0x86c02380d101e2)))) (q (q (q (w 0x3461c48304808f 0x28e07980a30749 0x69a079c389008d 0xa04330814f02b2) (w 0x6060e9821b0506 0xf340c084830945 0xb4c02984270d4a 0xb24166845f0882)) (q (w 0x6540a180d10436 0xb14150861707ba 0x11c16480f3071a 0xb14068826d0d42) (w 0x346023821b0542 0x3440f4833f0ce1 0x1bcc33a830481e7 0x11c18280d1070a))) (q (q (w 0x14fc24340f381e6 0x11c2b4821b01a2 0x19d4258860701e6 0x7a40688047070a) (w 0x7e42438568808f 0x3460f4821b07f6 0x11c1a183410609 0x17ac0cb816481e7)) (q (w 0x127424b81f10912 0x1b9406e84650c92 0x86c1a883c9081e 0xc1422580f3008e) (w 0xc540b284888303 0x112c21a849d08b2 0x53c30881f10bd6 0x3cc0c082e703e6)))))) (q (q (q (q (q (w 0xc1402381a30436 0xbd40c9827a82cb 0x1d5c338869f0606 0x7c40a781650dca) (w 0x86c0c082e703e6 0xc140d180f301a2 0x8243304165808e 0x1c42d0800902b2)) (q (w 0x1b4169839f00a6 0xb14350826d0c2e 0x10d424e82a5032a 0x74c10d8427087e) (w 0x68c1bb80dd029e 0x59407d81f10bd6 0xc1402380f301a2 0x1b4242845e80db))) (q (q (w 0x1b6079830502ca 0x118c1618093063d 0xc74083801080e3 0xb1c09d83110126) (w 0x1c421a849d0ac2 0xf140238669026a 0x34403683d307a2 0x11e0fc821b01e6)) (q (w 0xe44109836d0191 0x1b620a85770d66 0x7a2038c56903d1 0xf44243409387f2) (w 0x7a4049821b00e2 0x14040f4407183f2 0xaa402b85368127 0xc8c02c81df037e)))) (q (q (q (w 0x97c1d583b307f6 0x15e16c85490ab2 0x107c34083010159 0x2b6023821b086a) (w 0x5c42c384790911 0x53c208846108be 0x5dc21387570e9a 0x15c2bd841b082a)) (q (w 0x2b430282d907fa 0x4404981350b86 0x7e4038821b03d2 0x15e1ab8355071e) (w 0x161c3ad849708bd 0x53a049c4790902 0x97424481710432 0x19a424e840f0222))) (q (q (w 0x22c08940c98882 0xc8c0588291037e 0x128c1fd837b04c6 0x139c2a480c90eb6) (w 0x10542be857b0a66 0xfdc3a1408b884e 0x22c24f80b18cd2 0x90430283fd0126)) (q (w 0x170c09985cf015a 0x4409781350bae 0x7e4038821b03d2 0x15c06b83930722) (w 0x180202bc38f06a6 0xd141fb854105b6 0xd4c02b8093008e 0x22e10d807103f2))))) (q (q (q (q (w 0x22c1fd83c50c01 0x7a402b821b00e2 0x1c027856680af 0x22e0da8460809f) (w 0x103c22b866907f5 0xaac01b8200815b 0xfec1918175037e 0x27c03683ab0b2a)) (q (w 0x156423781b30306 0x15dc2bd86b30a92 0x122c16c83fd082a 0x1c402b81e9084e) (w 0x10d430286010436 0x99202bc21b03f2 0xa1c07f86bf009e 0x3e42e58489043e))) (q (q (w 0x15c1e2875b08f2 0x11c2208435015a 0x7a410d8071025e 0x11e434a404f83f2) (w 0x24c0fc40578eb6 0x1b610d81e900e2 0x1284230808b0d85 0x86c0368489023a)) (q (w 0x1b602781f900e2 0x12042078669093d 0x7e40f4804f00da 0x1742e1404f8436) (w 0x1cd42f5405d8bc6 0x19a4034840f00ba 0x172036c3cf0bc6 0x7a403683fb069a)))) (q (q (q (w 0x13c0fc80710436 0x86c1e281e880bb 0x11e437481ec80db 0x1b40fc80710eb6) (w 0x42045c21b03d2 0x22c123813f0502 0x1bec25184570912 0xd141a4834d08f2)) (q (w 0x1b40f483fb0eb6 0x13c0fc80710436 0x1d6c3ac83fa80db 0x1c410d81e90022) (w 0x22e0fc8411009e 0xb4433183cf0e9d 0x43c2778547037e 0x11943a8811f0646))) (q (q (w 0x104402e8171048e 0x1b4045804f0bc6 0x7a2045c21b03f2 0x104404584890126) (w 0x22e10d807103f2 0x7e40f484410161 0x86c22080570436 0x24e0fc81e900e2)) (q (w 0x53c23d81670911 0x2c41fd805708ae 0x15c21a860480af 0x3ac06485d480af) (w 0x125c05080d701be 0x2b63ad83ab07a6 0x7a404983cf03d9 0x15c056821b0116))))))) (q (q (q (q (q (w 0x7a4049804f0bc6 0x1c40fc805d0116 0x92400840ad8436 0xfec19181be8163) (w 0x28427783ab0a8e 0x7b2050c2d90242 0x32610d808b0126 0x3460a787570ba9)) (q (w 0x37c06883d30191 0x15c05680b10142 0x1c410d80930bc6 0x7a4045805d009e) (w 0x1c3c244404f83f2 0x1b4027860080af 0x13c02385fa809f 0x13e02484e2808f))) (q (q (w 0x128a02ec0530409 0x1d5c008406d86a2 0x1164250805b029e 0x16e17384110902) (w 0x1c60e98047009d 0x1c2045c0470409 0x16c24482e70476 0xb842f5407188f6)) (q (w 0x11c02980830127 0x7bc04940a183a6 0x11040e98053029e 0x984008409385ce) (w 0xbd400385050416 0x99c0238093063a 0x117c03882e7087e 0x45202dc05b0c92)))) (q (q (q (w 0x1c60a784b5092e 0x53c15284790229 0xbac03880090bbe 0x1192038c29f063a) (w 0x1c40a784110142 0xd4407c407180b6 0x8ec0274093854a 0x119424481d30143)) (q (w 0x11c0048093081e 0x1c423d805b053e 0x1ee03d878a8127 0x89401383a106f5) (w 0xa941a8806d063e 0x24c3b7866700fe 0x1ec14f807108f6 0x1b9437d402780b6))) (q (q (w 0x11e408a81ec80e3 0x1c422082a506a2 0x4540a7407b853e 0x50203fc4410932) (w 0x53c0d180510146 0x3c4147807f0012 0x1222028c441053e 0x11c02884970142)) (q (w 0x2ba028c46503a6 0x22a03fc39d0496 0x1fe03f831d00a6 0x241ae85050ad9) (w 0x128c08f80c700fe 0x864110821f048a 0x6c028847b0912 0x178c03d82a1081e))))) (w 0x1c42208435004e 0xdc05b053e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(5,70372502659089),(7,3925385817382702776461946627167766142982955022),(8,186),(10,15975456854976208560142),(11,1823983689688825871),(13,1139543211373101263),(14,70371898638350),(15,7969894269181756645524),(16,96768768688296),(17,9003096604688644841656),(18,111829918400380546419621960),(20,13356040359),(24,128103306305670),(25,132506788987052),(26,5801442610206516139919605244354577),(30,63144820487807105471320426236854239272),(31,576514084724932637),(32,70375254491216),(34,113809856487558),(35,129),(36,3383424),(37,10537279512),(38,1585337444088905816),(39,8590393392),(42,128759063745574456892388925446),(43,76473561187221736533926072),(44,1504246261308596231),(46,78623671574550),(54,1139544860841803964),(55,132505379938511),(57,213857092165642),(60,13283268083316703952934),(62,1053956124741828779),(66,8590426160),(67,8590426168),(71,2629760),(74,7583793199),(78,1139543212648169648),(82,14020660535082456678492),(83,11806758476523108302904),(84,103366643761299),(85,120960977551507),(92,576487143132880921),(96,400866551425204248),(97,842260551761551502),(101,1585329197751697487),(102,70372771192858),(106,70376327938095),(113,1139545412074086607),(114,1824007878944710662),(115,132505379938449),(116,111225898279994891748900881),(122,990912328102273181),(123,3440768),(126,13726043990878331502642),(128,157232243359766),(129,120410416308363),(130,1139539912234213546),(131,66800641758581733673123996),(135,157232243326990),(138,1099010814726766761),(139,1585337444088873040),(143,10604445719),(144,157232243359758),(145,1585329197751664657),(146,1558296054712582170),(147,139102986403949),(162,711595132557901838),(163,222104838832168),(171,1558296054712647706),(174,128104917229738),(175,1139527817136406685),(176,15090877874552305025063),(177,8634058125027579117706),(183,9335133493863080435884),(188,70375925432362),(189,32340684347767820887670790),(190,15099723800),(191,11437828105237963169814),(194,22669609881788658368208936),(195,3288653839),(196,10994736881380184383515),(203,1053956123936522411),(206,175930450714641),(207,37478951172067865624117276),(213,32946327979816185804161037),(215,1585337444088905808),(220,842269349196734606),(223,1504246261309063182),(227,1504246261309030414),(228,103366643884202),(232,139100906021032),(241,4169401060405050540079),(245,576514084724908058),(246,139102986272936),(250,104575478007445987801645062),(253,196819762872367),(254,626471413245702447438518255800),(257,79170139185167),(270,134702725243050),(273,15053052124237174284313),(275,111225787599529899735777297),(277,10552519480646496935958),(280,4722929496602325114972),(289,222104838873135),(294,1657386792259280913),(295,508937547372871694),(297,27808651491857247890653210),(298,38689205310393581507395606),(299,8389001245),(300,8670951612624504479882),(308,3539072),(309,175934545535104),(316,3408000),(317,139104396075178),(324,3506304),(326,3473536),(329,70370824765462),(333,70375254458448),(334,70375925399590),(335,120410483581133),(342,113813010628742),(345,70376529608786),(348,6509953049),(351,157232243359769),(357,576529479565672540),(362,576487143736950822),(363,10201784459),(368,70371965788174),(370,12987084357369814777885),(374,10552375365460568563734),(376,9335151511563211866284),(377,86871082655759),(379,1837521980254421017),(381,15200693639617891115056),(383,82211125134830995513655304),(387,111611974123661),(388,1139540462124204220),(389,9298244509318241452204),(393,76473450394161255674159275),(411,116562259992721),(414,3547423),(424,139103053766856),(451,14564294809),(485,1139531116342493384),(490,139103053611165),(493,1135030266232520860),(494,1058466322915647686),(533,1058448728514674827),(546,132503232192687),(547,102816753819818),(548,1135039063264690346),(551,13577312604388730871887),(564,9335133493865228107976),(606,213308745809960),(608,222652312666118),(610,224853617901608),(611,231450956152870),(614,3514655),(617,3318025),(618,3350793),(621,3514641),(622,3449191),(624,3318043),(633,1058448728514674830),(635,220455571390504),(636,3186987),(639,222656742391880),(643,1058466322848465038),(647,316946806048744545341571121166),(653,3547447),(654,15771754635),(659,1135039063264731306),(668,1441222253462618141),(670,224306009833544),(675,3481935),(676,3514703),(685,175929444130841),(687,3514721),(697,3481963),(698,123709286916303),(705,9298244509318241714380),(708,9335151511563212128460),(712,96218677321870),(717,224858516987944),(725,6510313560),(727,932332544376094859),(734,96218677174414),(739,8265082711149895884847),(758,175930249510941),(780,113813011112078),(784,1058459725644046478),(786,3383599),(795,3481959),(797,10537345054),(802,1824026575072108616),(803,981870484633411611),(804,1139543212648366288),(807,96217938911310),(810,3449143),(821,7637861861061993545863),(823,10268844128),(830,576487143132831766),(835,132506923147434),(836,3547439),(839,932341891634380959),(841,986391133402873998),(844,4722636725238720937998),(845,3416411),(849,8265123215508995563547),(852,175930450771993),(857,3449203),(860,102816753819802),(863,990912328102273183),(864,120960977592525),(870,1918659564040838266886),(872,120960977633482),(879,139102986395829),(880,103366643843242),(884,139104597278893),(886,986403230916870298),(888,1139544862318100653),(889,119310971953354),(893,1139540462795325640),(894,224857711607857),(896,9298244509318241714379),(906,213308745850927),(907,9335110967618539217053),(908,1058449279075868826),(912,175928370495544),(915,1288079523287638030),(919,196828218540070),(924,1085497268139139241),(928,203417436643378),(930,15772262570),(932,846779546095444138),(933,101716571013289),(936,1139543212648366256),(938,132503232192657),(939,139104060137653),(946,1058466322915647630),(950,1135039612953428137),(961,15100682264),(962,747805852612901954708832616486),(964,114363102445583),(966,10537345120)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1137001,get4 s1137001 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1137001 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x102013c441029d 0x332028c0470646 0x17dc14286fb0c8e 0x1440a781d10bce) (w 0xcec0238263004e 0x9e00d833f066a 0x11c2fb85390bb5 0xcec220830880b7)) (q (w 0x57c0374071829e 0x9c038407b8676 0x10402d40278036 0x16e11d8047011e) (w 0x1b840cb805d039d 0xc8c023807b00b6 0x5b40a485e3067e 0x91c08f81710ea2))) (q (q (w 0x1bc23c84110912 0x98c023808680b7 0x122411d805b00bb 0x9c208806f08f2) (w 0x1042e340278036 0xa5c0ae85eb00b7 0xcfc191808f00fa 0x1a8c149407188ba)) (q (w 0x1fe17685f480fb 0xd0c19f82830281 0x1ae4115807e810f 0x158c19e825501ae) (w 0x47c03e8323035e 0x1ec03681fd048a 0x9c23d85e3010e 0x6c19f833b008e)))) (q (q (q (w 0x15c11d805c804f 0xeac02ec0e30946 0x9e00d802700db 0x1f620887390911) (w 0x3840bb82d304a5 0x1c4305827b083e 0x1442ed85f706a2 0x87c141827d0912)) (q (w 0xcfc19d8047029e 0x127424d807d04c6 0x182c07080cc80a3 0x11c2ed85f706a2) (w 0x144142827f0082 0xcfc19d804704c6 0x16c17040518646 0x16e023832300a6))) (q (q (w 0xbd400481090cd5 0x16bc06982d680e3 0xab2022c003008a 0x11417a8071000a) (w 0xf540fe805b0392 0xcec2f580e306a2 0x14413d833f066a 0x1a3c22d8308800b)) (q (w 0x1602880050676 0x58a02dc4350611 0x73c022816d0052 0x38c1a8831303fa) (w 0xa619d805b0106 0xa407186f1032d 0xcec028800500b6 0x6c013806d00ba))))) (q (q (q (q (w 0x9e0c780a6800b 0xa32014c0470109 0x482022c1bf0a8e 0x132028c5e305e6) (w 0x8fc25e405b875e 0x18dc146405d80e6 0x1c60ed80b880db 0xec426b81e300d5)) (q (w 0x175c30080890002 0x3bc07f81430072 0x2dc31281290382 0x19f429580b50176) (w 0x14c2e7855b0482 0x76c08d84af07da 0xe6257803e8003 0x4a406281030011))) (q (q (w 0x17ec01c860101fe 0x4c42e1832f00be 0x409580c30bae 0x4402985eb02aa) (w 0x9cc137805c8003 0x76c04a8293009e 0x4dc2eb80df0073 0x12bc0aa80710b9e)) (q (w 0x42f1806105e6 0x12bc027403f8bd6 0xdd400f405d83b6 0xe1c30c83370796) (w 0x188417487650a0e 0xe406c817a803f 0x182400f860505aa 0x1c42e781db04ae)))) (q (q (q (w 0x17411f823d02aa 0x1c42e781370bae 0xbcc257805302aa 0x1a42fd806500c2) (w 0x18042f580010bc6 0x88c0d74001807e 0x173c120800a803f 0x11c2e182f30266)) (q (w 0x178c03887828017 0x180c023800b026a 0x62f581550002 0x51409080db00e5) (w 0x9cc25e81310bc6 0x173c26681370bae 0x90411f823d0a1a 0x76c12781c50d32))) (q (q (w 0x42f58155008e 0x5a4160802c8017 0x136c19782ff0a1e 0x12bc0ee81c50a1a) (w 0x51c11e824e8073 0x11c34c819d04e6 0x7740e286250a56 0x14404d80db0982)) (q (w 0x5540e2850d099a 0x7740008145017e 0x178c2f5800b0b86 0xd4197878c807f) (w 0x175c023824f0d32 0x178c0a2811f007e 0x71428684cd09b6 0x55400585c303ba)))))) (q (q (q (q (q (w 0x173a01ac0010bd6 0x17ac01fc1330ab6 0xe426a853c80bb 0x3416080cf06d2) (w 0xbfc091850f035e 0x180c257832f05f6 0x14342af84db00ba 0x7740e286250a56)) (q (w 0x362f581550b86 0x5a416083690355 0x143c22981af011a 0xcbc17d82ff0246) (w 0x14342af84db095e 0x7740e286250b0a 0xe401f86028073 0x3411b8239041e))) (q (q (w 0x189432a852b006a 0x170c0ee81c50a12 0x17ac0aa80010016 0x175c120804a8003) (w 0x180a005c257009e 0x361d583c50196 0x6ba01ac2b90b9d 0x12c406a4039865e)) (q (w 0x6000823b0bd6 0xe2c3018325022d 0x9f4083403f86fa 0x5ac349814f03da) (w 0x1c5c27981cd0b7a 0x12e008818f084a 0x8202ec0470091 0x5340a486e1036a)))) (q (q (q (w 0x4225818f0892 0xff439740618022 0x19143c640698912 0x11442eb81470576) (w 0xa2c13b827508a6 0x1a423882310926 0x181421480f709ba 0x8fc11d804700c2)) (q (w 0x161412085cf047a 0x186304805d0b46 0x175c1d582e301e9 0x16c172804d0c02) (w 0xe1c01f86030bf6 0x1824030837d0716 0x9042e780470022 0x180202dc05d0aba))) (q (q (w 0x4dc2eb83b1053e 0x48c08b85c30646 0xfc30185fb009a 0xfe1be838b070e) (w 0x11a437480810095 0x2ac15084790012 0x40c000844b0da2 0x92025c0110d82)) (q (w 0x3dc15a84710d66 0x1814234858907fa 0x112c360804b05d2 0x10c2012c601008e) (w 0x69437e8581053a 0xaf415b844f08aa 0x17ec19281170182 0xee41d883bd004a))))) (q (q (q (q (w 0x122c2c2823d0756 0x90402e855d00b6 0xa9c14e4025808e 0x12e3b2831f0c0a) (w 0x7b2030c3fd0565 0x63c082859107b2 0x6e402580610c0a 0x1dc1b0836b06c6)) (q (w 0xcb419585c30182 0xe402685fb0646 0x180c01280cb035e 0x157412080470002) (w 0x175c008805b00ba 0x9cc02a8726804b 0x21405f80bd067a 0x37c0f3829304d2))) (q (q (w 0x4cc09e85e30b86 0xb408680908073 0x134c02c840903ea 0x98c25281470756) (w 0x114c04284270352 0x151c194824d03ce 0xb613c869b051a 0x1804229800d024d)) (q (w 0x360f3802d0652 0xfec25184790ae9 0xf1401c8600805b 0x98c00685fb005a) (w 0x4f42e181e7052e 0x8f411f85d7004a 0xfc2c284d90a56 0x173c02e855d00b6)))) (q (q (q (w 0x180a006c0470482 0x67c0d4813901d2 0x4dc2e181e7052e 0x16c245800d0216) (w 0x173c02e852b0b0a 0x924120823f047a 0x131a006c0470022 0x7940cf80f70422)) (q (w 0x14ac14a82990342 0x122c124810b0092 0xb7c1d88124804b 0x3fc26086030c02) (w 0x173c08f80bb026a 0x13fa016c0d70022 0x6bc0ab832d06aa 0x9e434d83b103d6))) (q (q (w 0x1cc01d81788073 0x35c07f85e30242 0x180401c866e8077 0x35c0bb802d0076) (w 0x7fc103825d04b6 0x1a6c2668233046e 0x3dc13c82890caa 0x18140a384bd0b86)) (q (w 0x68413781e503ce 0xa5414c802704c6 0x942eb852b0aba 0x440008047001a) (w 0x47a012c0470092 0x170c11b8137025a 0x17b40f3851b0bae 0x124295804f04d2))))))) (q (q (q (q (q (q (w 0x11c00680250c12 0x18241df80a4801b 0xff407e40258bae 0x4f430180250916) (w 0x173c2e18599026e 0x8f411481e70dfa 0x98c14a82970482 0x14ac209800d0896)) (q (w 0x11c07b86b30b46 0xbc42388740804f 0x13da016c4130292 0x11c42cb82f10336) (w 0xe6245846b01fa 0xeac027844d035d 0x109c01684a50452 0x5dc0c58417029e))) (q (q (w 0x34000844b0dc2 0x3dc359828d0ae6 0x5ba016c0470022 0xff4016403b829a) (w 0xb622584130076 0x45a00fc01f0b55 0xb201dc32d0702 0x89a016c0270aba)) (q (w 0xec01e403f83ce 0x5840f281e1003e 0x4dc2e782410572 0x94214803f0b86) (w 0x34225802d0c12 0x15742958413008e 0x3b200fc5a30b0a 0x4c04f80e5006e)))) (q (q (q (w 0x47c08782350526 0x51c09784e10bc6 0xa542f682710bae 0x4412485cf0482) (w 0x146c14484cd001a 0x7840f2804704d2 0x11c09e85cf0d52 0x182400f86030a56)) (q (w 0x90413b817c8027 0x170c0f38299052e 0x14ac02386090026 0xe2009c01f0c06) (w 0xa6411e822907fa 0x3422581e7033a 0x3dc359852b0826 0x4e0098027008e))) (q (q (w 0xafa012c2410f05 0x4d42f1811f02fe 0x9409e85cf0022 0x7c30180130b86) (w 0x9a4266851b004e 0x11c02480470512 0x1b8413180288027 0x63c0e581d30dbe)) (q (w 0x181400681510022 0x149a00fc0010026 0x5440c781cb0896 0x400680130c0a) (w 0x20412c40258022 0x1c64054839f0012 0x1084212842b093a 0x9400f84f3031e))))) (q (q (q (q (w 0x340a880110002 0x9ea000c0130c0a 0xcc230400d831e 0x62c20b84270eae) (w 0xe1c244401382ee 0x1264012c5cf003f 0x1d2c2308241087e 0x1d24010815d014e)) (q (w 0x12429580110026 0x181c023828d0ae6 0x116401240138002 0x1d5c11d8241087e) (w 0x74c222829908f6 0xff4024852b0026 0x181c02386050022 0x181c008800d0002))) (q (q (w 0xe1c01a400d8002 0x116401184890c06 0x1d142108447043a 0x1e2009c44503a6) (w 0x166c23585710452 0x21431b86b3047e 0xff414680f7009e 0x63c00940238c0a)) (q (w 0x9630381d30046 0xc5c16980450bf5 0x119402984250646 0x840ae81cd0eda) (w 0x193a010c0010c0e 0x43c26085e305ba 0x8bc10381cf028e 0x5440a98187085e)))) (q (q (q (w 0x100420b846b0032 0x15cc35983ff041a 0x101c0a7833d0c6e 0x5e4134828d01ee) (w 0xc2c011876d07fa 0x5dc0c7818b0c0a 0x4402380250042 0x3430480010c0e)) (q (w 0x17ec19f86028033 0x14f419182a90082 0x12342168463098a 0x105c0a98427085e) (w 0x18dc2b983ff0802 0xc2c1fe828d080e 0x5dc0c7818b0c0a 0x430380110042))) (q (q (w 0x1824023847308ea 0x15cc24784168043 0x18141fe828d010a 0x105a011c177031e) (w 0x8fc2478415030a 0xa3402780850ae6 0x8c009860507fa 0x11d4023802103a6)) (q (w 0x92400686090032 0x6ec00086070022 0x128423d814e801b 0x9f40008607086a) (w 0x142009c011029e 0x1b84008401981ae 0xbdc2cd87208043 0x175c09b85cf0482)))))) (q (q (q (q (q (w 0x15a011c3bb077e 0x182423c84a304d6 0x17ac0eb8023004b 0x181c1a6860301ce) (w 0x8e1be83ab0002 0x14ac011800b0049 0x1041d580e70092 0xd34301829b06fa)) (q (w 0x3419180010c0e 0xe9c35f80188047 0x10940bb801c804b 0x9430082d90c0a) (w 0x17ec2e1805f07ee 0xae4007402585a6 0x14f426a81d9033a 0xa6c1b482f9056e))) (q (q (w 0x71c01286030082 0x8c2e1805f037e 0x13642ae833d0a92 0x12413482890a56) (w 0x342f580110bf6 0x64376400f8646 0xa0403d40198d7e 0xebc1d886090bae)) (q (w 0x142011c33f0c06 0x181a012c0d701fe 0x212002c001000a 0x82013c26303b2) (w 0x464183814d0362 0xdd41df85d7004e 0x9400283a50c12 0xdf401186010032)))) (q (q (q (w 0x10414d833d0756 0x342f5801104d2 0x170c19d806f0646 0x3c19f86030686) (w 0x4a002c0010c0e 0x274324818d02e6 0x4303801104f6 0x4e10181c2801f)) (q (w 0x2d42e7802f0055 0x2411982390482 0x170c3668099040e 0x19c02f81d703aa) (w 0x8340e0805300c6 0x55400e82b102b6 0x181c208840f029e 0x9a428d86890002))) (q (q (w 0x2600685eb0bf6 0x74c009c00b0025 0x6440c6800908ca 0x4303801102ee) (w 0x9a4344800f0c12 0x142fd800d0bd6 0x3400985ea8033 0x11f41ed837a8027)) (q (w 0x4dc1c3813d0166 0x103c018814f054a 0x10c1af80970822 0xc003851d05de) (w 0x76423285c30012 0x3c304801303a6 0x342f582690d12 0x181c34380050bf6))))) (q (q (q (q (w 0x643a284250002 0x119c14582328007 0x13fc17e82cb092a 0x168c0de8243037e) (w 0x1524134851b0092 0x80c17040078512 0xaa4003800b0013 0x834201840106c2)) (q (w 0x103c0a78155054a 0x430384070822 0x342f5828d0c6e 0x5431d40078c12) (w 0x175c120805f0b9e 0x2c12b804f0b86 0x1c009c46503a6 0x9a400786090006))) (q (q (w 0x142fd800d0bd6 0x1d1400086070d0e 0x1084213842505a6 0x116400f40038032) (w 0x1b7c23d8757061a 0x1c3aa8008800f 0x13c11d82410b9e 0x7ea003c60703a6)) (q (w 0x1c2328009880e 0x1400086070022 0xc14686370c0a 0x1e00685eb0bf6) (w 0xa3431b80090bd5 0x1c3048013001a 0x17ec001860504d2 0x342f580010c0e)))) (q (q (q (w 0x1bcc08a4003800a 0x2c0fb814b08fe 0x117c0db8003001a 0x4303846503a6) (w 0x1c041518609000a 0x1400086070b06 0xe1c2e740078826 0x10fc02782410036)) (q (w 0x74c22f8003000e 0x14000860708ca 0xbcc1168144800f 0x173c27c812b0f0a) (w 0x90411f85d7097a 0x2c12b827504e2 0x17ac1248085009e 0x1824008846503a6))) (q (q (w 0x1a2400086070c92 0x14003860504d2 0x1b40fd4007801a 0x1e2417040098c0a) (w 0x1d418f400b8bd6 0x740c48120801f 0x39405e81008027 0x178c0098065002e)) (q (w 0x90c38a84f9001e 0x170c21c814f041a 0x74c0ec81d508c6 0x4412484110016) (w 0xf74300833d0826 0xa3431b8403054e 0x101c00482690006 0x17ac0028155000e)))))))) (w 0x11c0008607001a 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h31 h32 h43 h55 h59 h60 h61 h80 h95 h96 h123 h124 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3051 123) 124) 127)
  have u17 := (R (R Z3995 u43 43) u107 107)
  have u81 := (R (R Z3996 u43 43) u107 107)
  have u27 := (R (R (R Z4039 u43 43) u91 91) u107 107)
  have u33 := (R (R Z4081 u43 43) u107 107)
  have u97 := (R (R Z4082 u43 43) u107 107)
  have u50 := (R (R Z4116 u43 43) u107 107)
  have u114 := (R (R Z4117 u43 43) u107 107)
  have u51 := (R (R (R Z4118 u43 43) u107 107) u115 115)
  have u57 := (R (R (R Z4121 u43 43) u107 107) u121 121)
  have u113 := (R (R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115) u121 121)
  have good : Claims4 f s1137001 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u57 (R u27 Z1239 27) 57),(R (R (R u51 Z2616 51) u55 55) u59 59),(R (R Z4114 u43 43) u107 107)⟩,⟨Z345,Z1536,(R u124 (R u123 Z3099 123) 124),Z345⟩,⟨Z663,(R u98 Z1932 98),Z3521,Z663⟩,⟨Z1038,Z2241,Z3817,Z1038⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1328 82),(R (R (R Z2748 u113 113) u119 119) u125 125),(R u65 Z126 65)⟩,⟨(R u1 Z426 1),(R u98 Z1736 98),(R (R Z3225 u125 125) u128 128),(R u1 Z426 1)⟩,⟨(R (R Z747 u16 16) u31 31),(R (R Z2010 u111 111) u119 119),Z3594,(R (R Z747 u16 16) u31 31)⟩,⟨(R u18 Z1087 18),Z2320,Z3868,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z213 1),(R u32 (R u27 Z1400 27) 32),Z2794,(R u1 Z213 1)⟩,⟨(R Z534 u43 43),(R u34 Z1815 34),Z3325,(R Z534 u43 43)⟩,⟨(R (R u80 Z827 80) u96 96),Z2046,Z3644,(R (R u80 Z827 80) u96 96)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2356,Z3902,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z314,(R (R Z1499 u95 95) u125 125),(R (R Z2907 u119 119) u128 128),Z314⟩,⟨Z628,(R Z1874 u33 33),Z3447,Z628⟩,⟨(R u18 Z971 18),Z2117,Z3763,(R u18 Z971 18)⟩,⟨(R u32 Z1197 32),(R u63 Z2385 63),Z3969,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1267,(R u51 Z2653 51),(R (R Z4123 u43 43) u107 107)⟩,⟨Z353,(R Z1552 u96 96),(R (R u124 Z3123 124) u128 128),Z353⟩,⟨Z669,(R u98 Z1942 98),Z3539,Z669⟩,⟨(R Z1048 u17 17),(R u124 Z2266 124),Z3829,(R Z1048 u17 17)⟩⟩,⟨⟨(R u65 Z130 65),(R u27 Z1343 27),Z2755,(R u65 Z130 65)⟩,⟨(R u65 Z449 65),(R u51 Z1752 51),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u65 Z449 65)⟩,⟨(R (R Z776 u95 95) u111 111),Z2021,Z3613,(R (R Z776 u95 95) u111 111)⟩,⟨(R u18 Z1094 18),(R (R Z2328 u111 111) u125 125),Z3879,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1447,(R Z2805 u114 114),(R u65 Z233 65)⟩,⟨(R (R Z562 u91 91) u107 107),(R u98 Z1836 98),Z3333,(R (R Z562 u91 91) u107 107)⟩,⟨(R u82 Z906 82),Z2054,Z3686,(R u82 Z906 82)⟩,⟨Z1158,Z2361,Z3913,Z1158⟩⟩,⟨⟨Z320,(R u32 Z1503 32),(R (R (R u57 Z2933 57) u59 59) u61 61),Z320⟩,⟨Z633,Z1892,Z3460,Z633⟩,⟨(R u18 Z986 18),(R u34 Z2128 34),Z3787,(R u18 Z986 18)⟩,⟨Z1211,(R u63 Z2398 63),Z3976,Z1211⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1293 18),(R u124 Z2691 124),Z4140⟩,⟨(R Z379 u16 16),(R u32 (R (R Z1627 u16 16) u31 31) 32),(R Z3198 u61 61),(R Z379 u16 16)⟩,⟨(R Z695 u16 16),(R Z1979 u55 55),Z3572,(R Z695 u16 16)⟩,⟨Z1069,Z2283,Z3835,Z1069⟩⟩,⟨⟨(R Z191 u66 66),(R (R u27 Z1362 27) u31 31),(R Z2778 u50 50),(R Z191 u66 66)⟩,⟨Z459,(R (R (R Z1793 u97 97) u107 107) u115 115),(R u63 (R u32 Z3273 32) 63),Z459⟩,⟨(R u80 Z808 80),Z2034,Z3618,(R u80 Z808 80)⟩,⟨(R u82 Z1108 82),Z2333,Z3883,(R u82 Z1108 82)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1470 u31 31) u61 61),(R Z2881 u55 55),(R Z296 u66 66)⟩,⟨(R Z591 u16 16),Z1850,Z3341,(R Z591 u16 16)⟩,⟨Z917,Z2063,Z3726,Z917⟩,⟨(R (R Z1181 u95 95) u119 119),Z2369,Z3935,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z333,(R u32 Z1513 32),Z2965,Z333⟩,⟨Z648,(R Z1900 u97 97),Z3465,Z648⟩,⟨(R u82 Z1007 82),(R u98 Z2148 98),Z3800,(R u82 Z1007 82)⟩,⟨Z1218,(R Z2459 u16 16),Z4053,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1316 82),(R (R Z2724 u55 55) u61 61),(R u1 Z104 1)⟩,⟨Z406,(R u32 (R (R Z1631 u16 16) u31 31) 32),Z3221,Z406⟩,⟨Z722,Z1997,Z3578,Z722⟩,⟨(R Z1074 u81 81),(R Z2300 u61 61),Z3849,(R Z1074 u81 81)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R u27 Z1367 27) u31 31) u59 59),Z2783,(R u1 Z206 1)⟩,⟨(R u27 Z518 27),(R u34 Z1802 34),Z3319,(R u27 Z518 27)⟩,⟨(R u80 Z816 80),Z2042,Z3633,(R u80 Z816 80)⟩,⟨(R u82 Z1120 82),Z2342,Z3895,(R u82 Z1120 82)⟩⟩,⟨⟨Z307,(R Z1494 u95 95),Z2898,Z307⟩,⟨Z619,Z1866,Z3392,Z619⟩,⟨Z949,(R (R Z2086 u33 33) u43 43),Z3739,Z949⟩,⟨(R u32 Z1190 32),Z2377,Z3951,(R u32 Z1190 32)⟩⟩,⟨⟨Z340,Z1525,(R u124 Z3003 124),Z340⟩,⟨Z657,(R u34 Z1910 34),Z3493,Z657⟩,⟨Z1025,(R u98 Z2160 98),Z3806,Z1025⟩,⟨(R Z1232 u96 96),(R u80 Z2479 80),Z4060,(R Z1232 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u27 Z1247 27),(R (R (R u51 Z2619 51) u55 55) u59 59),(R (R Z4115 u43 43) u107 107)⟩,⟨Z346,Z1545,(R u124 (R u123 Z3100 123) 124),Z346⟩,⟨Z664,(R u98 Z1936 98),Z3524,Z664⟩,⟨Z1039,(R (R Z2247 u43 43) u60 60),Z3823,Z1039⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1329 82),(R (R Z2750 u119 119) u125 125),(R u65 Z127 65)⟩,⟨(R u65 Z441 65),(R u98 Z1739 98),(R (R Z3226 u125 125) u128 128),(R u65 Z441 65)⟩,⟨(R (R Z748 u16 16) u31 31),Z2011,Z3595,(R (R Z748 u16 16) u31 31)⟩,⟨(R u18 Z1088 18),(R (R Z2323 u111 111) u125 125),Z3873,(R u18 Z1088 18)⟩⟩,⟨⟨(R u65 Z227 65),(R u32 Z1406 32),Z2795,(R u65 Z227 65)⟩,⟨Z539,(R u98 Z1826 98),Z3327,Z539⟩,⟨(R (R u80 Z829 80) u96 96),Z2047,Z3647,(R (R u80 Z829 80) u96 96)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2357,(R (R Z3907 u43 43) u107 107),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z316,Z1500,(R (R Z2909 u119 119) u128 128),Z316⟩,⟨Z630,Z1880,Z3451,Z630⟩,⟨(R u18 Z972 18),(R u34 Z2119 34),Z3764,(R u18 Z972 18)⟩,⟨(R u32 Z1199 32),(R u63 Z2390 63),(R (R Z3970 u43 43) u107 107),(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z1285 u81 81) u91 91) u121 121),(R u51 Z2654 51),Z4124⟩,⟨Z356,(R u32 Z1617 32),Z3177,Z356⟩,⟨Z671,(R u98 Z1943 98),Z3540,Z671⟩,⟨Z1051,(R u124 Z2268 124),Z3830,Z1051⟩⟩,⟨⟨Z139,(R u27 Z1344 27),Z2757,Z139⟩,⟨(R u65 Z450 65),(R u51 Z1765 51),(R u63 Z3266 63),(R u65 Z450 65)⟩,⟨(R u80 Z804 80),Z2025,Z3614,(R u80 Z804 80)⟩,⟨(R u18 Z1095 18),Z2329,Z3880,(R u18 Z1095 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1453,Z2859,(R u65 Z237 65)⟩,⟨(R (R Z563 u91 91) u107 107),(R u98 Z1837 98),Z3335,(R (R Z563 u91 91) u107 107)⟩,⟨(R u82 Z907 82),Z2056,Z3690,(R u82 Z907 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2363,Z3914,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z322,(R u32 Z1504 32),(R (R (R u57 Z2934 57) u59 59) u61 61),Z322⟩,⟨Z634,Z1893,Z3462,Z634⟩,⟨(R u82 Z997 82),(R u34 Z2131 34),Z3789,(R u82 Z997 82)⟩,⟨Z1212,(R u63 Z2402 63),(R (R Z4023 u43 43) u107 107),Z1212⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1297 18),Z2700,Z4158⟩,⟨(R u80 Z387 80),(R u32 (R Z1628 u31 31) 32),(R Z3199 u61 61),(R u80 Z387 80)⟩,⟨(R Z697 u16 16),(R Z1982 u55 55),Z3574,(R Z697 u16 16)⟩,⟨(R Z1070 u81 81),Z2294,Z3837,(R Z1070 u81 81)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R u27 Z1363 27) u31 31) u59 59),(R Z2779 u50 50),(R u1 Z195 1)⟩,⟨Z501,(R (R (R Z1796 u97 97) u107 107) u115 115),(R u63 (R u32 Z3274 32) 63),Z501⟩,⟨(R u80 Z810 80),Z2039,Z3619,(R u80 Z810 80)⟩,⟨(R u82 Z1109 82),Z2338,Z3884,(R u82 Z1109 82)⟩⟩,⟨⟨Z300,(R (R Z1471 u31 31) u61 61),(R Z2883 u55 55),Z300⟩,⟨(R u80 Z597 80),Z1852,Z3357,(R u80 Z597 80)⟩,⟨(R u51 (R u27 Z926 27) 51),Z2064,Z3730,(R u51 (R u27 Z926 27) 51)⟩,⟨Z1182,Z2371,Z3936,Z1182⟩⟩,⟨⟨Z334,(R u32 Z1514 32),(R u57 Z2971 57),Z334⟩,⟨Z651,(R Z1901 u97 97),Z3467,Z651⟩,⟨(R u82 Z1009 82),(R u98 Z2151 98),Z3801,(R u82 Z1009 82)⟩,⟨Z1224,(R Z2460 u16 16),(R (R Z4054 u43 43) u107 107),Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1319 82),(R (R Z2726 u55 55) u61 61),(R u65 Z115 65)⟩,⟨(R u1 Z417 1),(R u32 (R Z1632 u16 16) 32),Z3222,(R u1 Z417 1)⟩,⟨Z724,(R (R Z2005 u111 111) u119 119),Z3579,Z724⟩,⟨Z1076,(R Z2302 u61 61),Z3854,Z1076⟩⟩,⟨⟨(R u1 Z207 1),Z1394,Z2787,(R u1 Z207 1)⟩,⟨(R u27 Z520 27),(R u34 Z1811 34),Z3320,(R u27 Z520 27)⟩,⟨(R u80 Z818 80),Z2043,Z3639,(R u80 Z818 80)⟩,⟨Z1129,Z2343,Z3896,Z1129⟩⟩,⟨⟨Z308,(R (R Z1495 u95 95) u125 125),Z2901,Z308⟩,⟨Z620,Z1867,Z3397,Z620⟩,⟨(R (R (R Z965 u81 81) u91 91) u115 115),Z2097,Z3756,(R (R (R Z965 u81 81) u91 91) u115 115)⟩,⟨(R u32 Z1191 32),Z2378,Z3952,(R u32 Z1191 32)⟩⟩,⟨⟨Z341,Z1532,(R u124 Z3004 124),Z341⟩,⟨Z658,(R u34 Z1911 34),Z3495,Z658⟩,⟨Z1027,Z2166,Z3808,Z1027⟩,⟨(R Z1233 u96 96),(R (R Z2482 u111 111) u128 128),(R (R Z4103 u43 43) u107 107),(R Z1233 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 (R u27 Z1248 27) 57),(R (R (R u51 Z2620 51) u55 55) u59 59),(R (R Z4119 u43 43) u107 107)⟩,⟨Z347,Z1546,(R u124 (R u123 Z3105 123) 124),Z347⟩,⟨Z665,(R u98 Z1937 98),Z3536,Z665⟩,⟨(R Z1044 u17 17),(R u124 Z2261 124),Z3826,(R Z1044 u17 17)⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1331 82),(R (R (R Z2752 u113 113) u119 119) u125 125),(R u65 Z128 65)⟩,⟨(R u65 Z446 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3227 u125 125) u128 128),(R u65 Z446 65)⟩,⟨(R (R Z749 u16 16) u31 31),Z2019,Z3596,(R (R Z749 u16 16) u31 31)⟩,⟨(R u18 Z1089 18),(R (R Z2325 u111 111) u125 125),Z3874,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u124 Z1436 124),(R Z2802 u114 114),(R u65 Z231 65)⟩,⟨Z543,(R u98 Z1827 98),Z3328,Z543⟩,⟨(R u18 Z890 18),Z2051,Z3670,(R u18 Z890 18)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2358,Z3908,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z317,(R u32 Z1501 32),(R (R Z2910 u119 119) u128 128),Z317⟩,⟨Z631,Z1881,Z3456,Z631⟩,⟨(R u18 Z983 18),(R u34 Z2125 34),Z3784,(R u18 Z983 18)⟩,⟨(R u32 Z1200 32),(R u63 Z2392 63),Z3971,(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1288,(R (R Z2673 u50 50) u60 60),Z4136⟩,⟨(R Z377 u16 16),(R u32 Z1619 32),Z3194,(R Z377 u16 16)⟩,⟨Z679,(R u98 Z1948 98),Z3542,Z679⟩,⟨Z1058,(R u124 Z2269 124),Z3832,Z1058⟩⟩,⟨⟨(R Z165 u2 2),(R u27 Z1349 27),Z2761,(R Z165 u2 2)⟩,⟨(R u65 Z452 65),(R (R Z1768 u33 33) u43 43),(R u63 (R u32 Z3268 32) 63),(R u65 Z452 65)⟩,⟨(R u80 Z805 80),Z2028,Z3615,(R u80 Z805 80)⟩,⟨(R u82 Z1103 82),Z2331,Z3881,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1455,Z2875,(R u65 Z238 65)⟩,⟨Z565,(R u98 Z1839 98),Z3337,Z565⟩,⟨(R u82 Z910 82),Z2057,Z3697,(R u82 Z910 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2365,Z3918,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z330,Z1510,(R (R (R u57 Z2935 57) u59 59) u61 61),Z330⟩,⟨Z643,Z1894,Z3463,Z643⟩,⟨(R u82 Z998 82),(R u34 Z2134 34),Z3793,(R u82 Z998 82)⟩,⟨Z1214,Z2435,Z4025,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1299 18),(R (R Z2721 u55 55) u61 61),Z4164⟩,⟨(R u80 Z399 80),(R u32 (R (R Z1629 u16 16) u31 31) 32),(R Z3201 u61 61),(R u80 Z399 80)⟩,⟨(R u80 Z700 80),(R Z1983 u55 55),Z3575,(R u80 Z700 80)⟩,⟨(R Z1071 u81 81),(R Z2297 u61 61),Z3842,(R Z1071 u81 81)⟩⟩,⟨⟨(R u1 Z199 1),(R (R (R u27 Z1364 27) u31 31) u59 59),Z2781,(R u1 Z199 1)⟩,⟨Z512,Z1799,Z3317,Z512⟩,⟨(R u80 Z812 80),Z2040,Z3620,(R u80 Z812 80)⟩,⟨(R u82 Z1113 82),Z2339,Z3885,(R u82 Z1113 82)⟩⟩,⟨⟨Z302,(R (R Z1473 u31 31) u61 61),(R Z2884 u55 55),Z302⟩,⟨Z615,Z1854,Z3359,Z615⟩,⟨(R u51 (R u27 Z935 27) 51),(R u57 Z2070 57),Z3733,(R u51 (R u27 Z935 27) 51)⟩,⟨(R u32 Z1184 32),Z2374,Z3945,(R u32 Z1184 32)⟩⟩,⟨⟨Z335,(R u32 Z1515 32),(R u57 Z2972 57),Z335⟩,⟨Z654,(R Z1903 u97 97),Z3488,Z654⟩,⟨(R u82 Z1012 82),(R u98 Z2152 98),Z3803,(R u82 Z1012 82)⟩,⟨Z1227,(R u80 Z2474 80),Z4055,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1323 82),Z2736,(R u65 Z117 65)⟩,⟨(R u1 Z421 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3223,(R u1 Z421 1)⟩,⟨Z737,(R (R Z2008 u111 111) u119 119),Z3589,Z737⟩,⟨(R u18 Z1077 18),Z2307,Z3861,(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z211 1),(R u32 (R u27 Z1395 27) 32),Z2788,(R u1 Z211 1)⟩,⟨(R u27 Z524 27),(R u34 Z1813 34),Z3321,(R u27 Z524 27)⟩,⟨(R u80 Z821 80),Z2044,Z3641,(R u80 Z821 80)⟩,⟨Z1132,Z2344,Z3897,Z1132⟩⟩,⟨⟨Z309,(R (R Z1496 u95 95) u125 125),Z2904,Z309⟩,⟨Z621,Z1868,Z3427,Z621⟩,⟨(R (R (R Z967 u81 81) u91 91) u115 115),(R (R (R Z2114 u97 97) u107 107) u121 121),Z3758,(R (R (R Z967 u81 81) u91 91) u115 115)⟩,⟨Z1192,Z2379,Z3957,Z1192⟩⟩,⟨⟨Z342,Z1533,(R u124 Z3007 124),Z342⟩,⟨Z659,(R u34 Z1916 34),Z3496,Z659⟩,⟨Z1032,Z2223,Z3809,Z1032⟩,⟨(R Z1234 u96 96),(R u57 (R u51 Z2499 51) 57),Z4105,(R Z1234 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u57 (R u27 Z1251 27) 57),Z2647,(R (R Z4120 u43 43) u107 107)⟩,⟨Z349,(R Z1547 u96 96),(R u124 Z3111 124),Z349⟩,⟨Z666,(R u98 Z1938 98),Z3538,Z666⟩,⟨(R Z1046 u17 17),(R u124 Z2265 124),Z3827,(R Z1046 u17 17)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1332 82),Z2753,(R u65 Z129 65)⟩,⟨(R u65 Z447 65),Z1746,(R u63 Z3235 63),(R u65 Z447 65)⟩,⟨(R u80 Z752 80),Z2020,Z3602,(R u80 Z752 80)⟩,⟨(R u18 Z1093 18),(R (R Z2326 u111 111) u125 125),Z3875,(R u18 Z1093 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u124 Z1440 124),(R Z2804 u114 114),(R u65 Z232 65)⟩,⟨(R (R Z561 u91 91) u107 107),(R u98 Z1828 98),Z3331,(R (R Z561 u91 91) u107 107)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2053,Z3684,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2359,Z3909,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z319,(R u32 Z1502 32),(R u57 Z2921 57),Z319⟩,⟨Z632,Z1886,Z3458,Z632⟩,⟨(R u18 Z984 18),(R u34 Z2126 34),Z3786,(R u18 Z984 18)⟩,⟨(R u32 Z1202 32),(R u63 Z2396 63),Z3972,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u18 Z1290 18),(R u124 Z2690 124),Z4137⟩,⟨(R Z378 u16 16),(R u32 Z1624 32),Z3195,(R Z378 u16 16)⟩,⟨(R Z694 u16 16),Z1958,Z3543,(R Z694 u16 16)⟩,⟨Z1064,Z2276,Z3833,Z1064⟩⟩,⟨⟨Z172,(R u27 Z1355 27),Z2762,Z172⟩,⟨Z455,Z1779,(R u63 Z3272 63),Z455⟩,⟨(R u80 Z807 80),Z2031,Z3617,(R u80 Z807 80)⟩,⟨(R u82 Z1107 82),Z2332,Z3882,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1469 u31 31) u61 61),(R Z2880 u55 55),(R u65 Z239 65)⟩,⟨Z574,(R u98 Z1841 98),Z3339,Z574⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2060,Z3703,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2367,(R (R Z3929 u43 43) u107 107),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z331,(R u32 Z1512 32),(R (R (R u57 Z2938 57) u59 59) u61 61),Z331⟩,⟨Z647,Z1898,Z3464,Z647⟩,⟨(R u82 Z1000 82),(R u98 Z2145 98),Z3799,(R u82 Z1000 82)⟩,⟨Z1215,(R Z2458 u16 16),Z4030,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1303 18),(R (R Z2722 u55 55) u61 61),(R u1 Z103 1)⟩,⟨Z402,(R u32 (R (R Z1630 u16 16) u31 31) 32),Z3220,Z402⟩,⟨(R u80 Z713 80),Z1988,Z3577,(R u80 Z713 80)⟩,⟨(R Z1072 u81 81),(R Z2299 u61 61),Z3847,(R Z1072 u81 81)⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R u27 Z1366 27) u31 31) u59 59),Z2782,(R u1 Z205 1)⟩,⟨(R u27 Z515 27),(R u34 Z1801 34),Z3318,(R u27 Z515 27)⟩,⟨(R u80 Z814 80),Z2041,Z3632,(R u80 Z814 80)⟩,⟨(R u82 Z1115 82),Z2341,Z3886,(R u82 Z1115 82)⟩⟩,⟨⟨Z304,Z1481,Z2897,Z304⟩,⟨Z618,Z1862,Z3385,Z618⟩,⟨(R u51 (R u27 Z937 27) 51),(R u57 Z2083 57),Z3735,(R u51 (R u27 Z937 27) 51)⟩,⟨(R u32 Z1187 32),Z2375,(R (R Z3950 u43 43) u107 107),(R u32 Z1187 32)⟩⟩,⟨⟨Z336,(R u32 Z1516 32),(R (R Z2991 u50 50) u60 60),Z336⟩,⟨Z656,(R u34 Z1906 34),Z3491,Z656⟩,⟨Z1023,(R u98 Z2154 98),Z3805,Z1023⟩,⟨(R Z1229 u96 96),(R u80 Z2476 80),Z4056,(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1325 82),(R (R (R Z2747 u113 113) u119 119) u125 125),(R u65 Z118 65)⟩,⟨(R u1 Z423 1),(R u98 Z1735 98),(R (R Z3224 u125 125) u128 128),(R u1 Z423 1)⟩,⟨Z739,(R (R Z2009 u111 111) u119 119),Z3591,Z739⟩,⟨(R u18 Z1081 18),Z2311,Z3866,(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z212 1),(R u32 (R u27 Z1399 27) 32),Z2793,(R u1 Z212 1)⟩,⟨(R u27 Z529 27),(R u34 Z1814 34),Z3324,(R u27 Z529 27)⟩,⟨(R (R u80 Z824 80) u96 96),Z2045,Z3642,(R (R u80 Z824 80) u96 96)⟩,⟨Z1135,Z2345,Z3900,Z1135⟩⟩,⟨⟨Z310,(R (R Z1497 u95 95) u125 125),(R (R Z2906 u119 119) u128 128),Z310⟩,⟨Z622,Z1872,Z3432,Z622⟩,⟨Z970,(R (R (R Z2116 u97 97) u107 107) u121 121),Z3762,Z970⟩,⟨(R u32 Z1196 32),Z2381,Z3965,(R u32 Z1196 32)⟩⟩,⟨⟨Z344,Z1535,(R (R Z3016 u114 114) u121 121),Z344⟩,⟨Z660,(R u34 Z1922 34),Z3517,Z660⟩,⟨Z1037,Z2236,Z3810,Z1037⟩,⟨Z1235,(R (R (R u51 Z2615 51) u55 55) u59 59),Z4109,Z1235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
