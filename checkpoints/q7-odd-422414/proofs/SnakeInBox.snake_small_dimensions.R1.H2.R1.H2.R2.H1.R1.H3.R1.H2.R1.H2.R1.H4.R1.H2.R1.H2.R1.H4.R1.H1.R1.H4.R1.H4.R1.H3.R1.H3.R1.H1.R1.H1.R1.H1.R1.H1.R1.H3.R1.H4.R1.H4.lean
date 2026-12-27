import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2577935 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 16174686353) (lf 4722803382616941264928) (lf 133051376877596)) (node (lf 6493974569610265067656) (lf 1126002723126591642) (lf 130307900334283) (lf 1597530)) (node (lf 6936696433977169445004) (lf 12175328511995280900106) (lf 991351) (lf 6936696433977169445004)) (node (lf 11879653543) (lf 6241820693) (lf 3350935) (lf 11879653543))) (node (node (lf 10134610055) (lf 8929061901273753084066) (lf 106994141352965631956762658) (lf 15436374118)) (node (lf 7748434236364146507923) (lf 516151) (lf 130307900154029) (lf 15033172058)) (node (lf 6509830169) (lf 15906480269) (lf 16712016089) (lf 6509830169)) (node (lf 102816082649227) (lf 64876689539094) (lf 3252619) (lf 102816082649227))) (node (node (lf 5033385995) (lf 12282388647) (lf 4353927054535982596134) (lf 15369355310)) (node (lf 450583) (lf 1646787) (lf 132507057856689) (lf 15033401440)) (node (lf 417827) (lf 62128917192781) (lf 138004951548090) (lf 417827)) (node (lf 15906218125) (lf 1117015867454554312) (lf 126453501706256) (lf 15906218125))) (node (node (lf 3154239499) (lf 2039977) (lf 136905372803303) (lf 131953610063926)) (node (lf 6107144219) (lf 5436416071) (lf 1126033512673722546) (lf 136355146301546)) (node (lf 1368103) (lf 132506252353737) (lf 2056415) (lf 1368103)) (node (lf 1450033) (lf 68725987057749) (lf 128653061865496) (lf 1450033)))) (node (node (node (lf 1597575) (lf 63225610002451) (lf 123710025113761) (lf 11678277678)) (node (lf 7674638256168252833928) (lf 12685107381) (lf 138004481728715) (lf 1597541)) (node (lf 8117414155484147122316) (lf 1053954476615417994) (lf 7986896951) (lf 8117414155484147122316)) (node (lf 15637815465) (lf 14295916693) (lf 3293509) (lf 15637815465))) (node (node (lf 13355901063) (lf 12685058227) (lf 8929260084949279064226) (lf 16241279011)) (node (lf 99516339626131) (lf 12685025441) (lf 1067481769849749676) (lf 15704342618)) (node (lf 88521223381137) (lf 14027382927) (lf 8389615723) (lf 88521223381137)) (node (lf 6862972516324592599178) (lf 8120967257) (lf 85771570872336) (lf 6862972516324592599178))) (node (node (lf 13624270987) (lf 12282405017) (lf 127008828350631) (lf 133052584837166)) (node (lf 100065692762246) (lf 1745097) (lf 132506990543024) (lf 16108003440)) (node (lf 1466531) (lf 12396716465226405969936) (lf 4722929499900524331068) (lf 1466531)) (node (lf 4058562945784431853606) (lf 67626072694811) (lf 136349106503696) (lf 4058562945784431853606))) (node (node (lf 96216999387271) (lf 1531963) (lf 136904835915945) (lf 12482797626)) (node (lf 3959644171) (lf 14564270279) (lf 68727329415221) (lf 16107143280)) (node (lf 100617059377319) (lf 1728595) (lf 8658067553) (lf 100617059377319)) (node (lf 97318524526737) (lf 123709890863261) (lf 10201563160) (lf 97318524526737)))) (node (node (node (lf 1335443) (lf 102816485367955) (lf 1013431976714764496) (lf 12483584058)) (node (lf 5570453523) (lf 103916399599773) (lf 1126029664987136170) (lf 16107044931)) (node (lf 34087008157710) (lf 14027432139) (lf 2039929) (lf 34087008157710)) (node (lf 58827026571307) (lf 16443482325) (lf 3244363) (lf 58827026571307))) (node (node (lf 22541666230281) (lf 1482901) (lf 958565) (lf 1335420)) (node (lf 1237015) (lf 614467) (lf 7584210991) (lf 1015898)) (node (lf 123705863938193) (lf 14966939791) (lf 8255332443) (lf 123705863938193)) (node (lf 11879686315) (lf 66526963769369) (lf 100065222246416) (lf 11879686315))) (node (node (lf 7453250302387237781643) (lf 2039991) (lf 127558852591782) (lf 12214362166)) (node (lf 10268893321) (lf 1876181) (lf 64329148424243) (lf 1876092)) (node (lf 1417379) (lf 15101206729) (lf 1056879) (lf 1417379)) (node (lf 97318524510375) (lf 549489187821797402) (lf 95667712540696) (lf 97318524510375))) (node (node (lf 11745222791) (lf 138001394393267) (lf 9150634525732254580904) (lf 12483076154)) (node (lf 102814874558603) (lf 14027399305) (lf 136905641320661) (lf 102814874558603)) (node (lf 127004935774343) (lf 133604958691475) (lf 3162371) (lf 127004935774343)) (node (lf 11879702673) (lf 121510263619740) (lf 102265050841116) (lf 11879702673)))) (node (node (node (lf 1006706695) (lf 133603213631667) (lf 1013430876934635680) (lf 1335386)) (node (lf 14161207443) (lf 4228341815) (lf 1941613) (lf 16643981379)) (node (lf 2214830105) (lf 15906513101) (lf 576527280676601944) (lf 2214830105)) (node (lf 96218878664843) (lf 5570617367) (lf 3228003) (lf 96218878664843))) (node (node (lf 900812294652502150) (lf 531458844581576742) (lf 2007269) (lf 13087653934)) (node (lf 3691175955) (lf 1663171) (lf 13503521126143666995246) (lf 128657893703776)) (node (lf 15100813465) (lf 122059750981774) (lf 8255135803) (lf 15100813465)) (node (lf 11879686285) (lf 136903762026649) (lf 9664413712) (lf 11879686285))) (node (node (lf 918828891648401546) (lf 1482905) (lf 62129454243913) (lf 12214640694)) (node (lf 14563877001) (lf 6912794631) (lf 1126034063570518226) (lf 136354877866086)) (node (lf 1482925) (lf 16174948497) (lf 974959) (lf 1482925)) (node (lf 96768768688294) (lf 68725987057755) (lf 10201284632) (lf 96768768688294))) (node (node (lf 114908697059465) (lf 846779546229620890) (lf 59930564976683) (lf 131953878499386)) (node (lf 102264984453258) (lf 8560262142083443769480) (lf 1103514964915290292) (lf 102264984453258)) (node (lf 127005875298439) (lf 1744981) (lf 3178789) (lf 127005875298439)) (node (lf 16174686381) (lf 576514084792107088) (lf 15369207836) (lf 16174686381))))) (node (node (node (node (lf 1138823) (lf 1466419) (lf 123710025212121) (lf 136349911810076)) (node (lf 7674566190327676371080) (lf 1548349) (lf 130307900334251) (lf 15033172035)) (node (lf 8117288054694580748428) (lf 15772262603) (lf 8121147447) (lf 8117288054694580748428)) (node (lf 1384615) (lf 14564368595) (lf 3178821) (lf 1384615))) (node (node (lf 11208351879) (lf 8929043885775664726162) (lf 106994141370980030466244642) (lf 15704809578)) (node (lf 15944596496403) (lf 516143) (lf 132507057627309) (lf 827482)) (node (lf 6509830161) (lf 14027415751) (lf 136905574121688) (lf 6509830161)) (node (lf 129205167055019) (lf 1777753) (lf 3187075) (lf 129205167055019))) (node (node (lf 13624254603) (lf 12282290327) (lf 128108608643271) (lf 126455514972206)) (node (lf 100615582834835) (lf 1679555) (lf 132506789224625) (lf 15436914790)) (node (lf 811043) (lf 53331750395921) (lf 4722929499901061333084) (lf 811043)) (node (lf 8707709976289488486540) (lf 1008925627771322520) (lf 128652524994576) (lf 8707709976289488486540))) (node (node (lf 3154239495) (lf 2039961) (lf 132506789404873) (lf 133053121708086)) (node (lf 50031738724379) (lf 5973352521) (lf 2007157) (lf 15704490090)) (node (lf 30239724216359) (lf 123709085524113) (lf 2048222) (lf 30239724216359)) (node (lf 62125695688721) (lf 68725987057741) (lf 131951596797976) (lf 62125695688721)))) (node (node (node (lf 1204363) (lf 92487031301390908245950482) (lf 123709890961617) (lf 12214255651)) (node (lf 1812111379) (lf 12685107373) (lf 138004481728683) (lf 1876163)) (node (lf 8117414157133615890572) (lf 1679437) (lf 974951) (lf 8117414157133615890572)) (node (lf 1908905) (lf 14832836821) (lf 3342661) (lf 1908905))) (node (node (lf 13356032135) (lf 12148170901) (lf 8929278099347788546210) (lf 16241680498)) (node (lf 117108525703317) (lf 1450145) (lf 1080994217999302828) (lf 16107044954)) (node (lf 10805813401) (lf 14966988943) (lf 8389615707) (lf 10805813401)) (node (lf 8633859947400709554314) (lf 6510288921) (lf 9663963152) (lf 8633859947400709554314))) (node (node (lf 11476885643) (lf 16711606453) (lf 127558852821190) (lf 136351119769646)) (node (lf 396334361072549908) (lf 1876169) (lf 132506722107568) (lf 16242221170)) (node (lf 1859747) (lf 15101206733) (lf 4612235521360850026556) (lf 1859747)) (node (lf 4058562945784431853582) (lf 549489738181656650) (lf 9664692240) (lf 4058562945784431853582))) (node (node (lf 9731956871) (lf 4501284810151336230954) (lf 136905372803273) (lf 13087752250)) (node (lf 6107127819) (lf 15638012103) (lf 68727597867093) (lf 136355683172466)) (node (lf 96218610196615) (lf 6107603027) (lf 8658034801) (lf 96218610196615)) (node (lf 132503030849709) (lf 123160135106764) (lf 10940022812) (lf 132503030849709)))) (node (node (node (lf 1597587) (lf 133603213615283) (lf 1013431976714764448) (lf 1597475)) (node (lf 12013707411) (lf 12685058205) (lf 1062978719843958954) (lf 16107724912)) (node (lf 34087008124942) (lf 14832738507) (lf 4722911483303528562776) (lf 34087008124942)) (node (lf 58827831894059) (lf 14832803989) (lf 3342667) (lf 58827831894059))) (node (node (lf 40133852274697) (lf 2007221) (lf 1876195) (lf 100067235512366)) (node (lf 3691192343) (lf 680003) (lf 7449960551) (lf 15033213024)) (node (lf 15100813469) (lf 14966907023) (lf 8255332411) (lf 15100813469)) (node (lf 12684992683) (lf 66526426767385) (lf 102264245534736) (lf 12684992683))) (node (node (lf 86321394720907) (lf 12282306713) (lf 127008761233574) (lf 13087719478)) (node (lf 14563877013) (lf 1026937276964864194) (lf 4501537042520553046098) (lf 128658296356966)) (node (lf 1417385) (lf 16174948553) (lf 1056831) (lf 1417385)) (node (lf 97318524510351) (lf 1810525) (lf 100065759117336) (lf 97318524510351))) (node (node (lf 783705509597364358) (lf 138001394393259) (lf 9150666052578913616040) (lf 15369453626)) (node (lf 85772310036618) (lf 15638143177) (lf 136905641320629) (lf 85772310036618)) (node (lf 100617059360903) (lf 133055135768770) (lf 3187075) (lf 100617059360903)) (node (lf 16174686383) (lf 1843423) (lf 13087506460) (lf 16174686383)))) (node (node (node (lf 1543626759) (lf 133602945163411) (lf 1859683) (lf 15033172003)) (node (lf 12013756563) (lf 4228341807) (lf 68727060930667) (lf 16644595832)) (node (lf 2214830097) (lf 14027432077) (lf 136905641238745) (lf 2214830097)) (node (lf 129204361732267) (lf 64877092290630) (lf 3342691) (lf 129204361732267))) (node (node (lf 1138699) (lf 531458844581576726) (lf 1892455) (lf 11677679662)) (node (lf 188435) (lf 1728707) (lf 1974385) (lf 131956428636256)) (node (lf 15100813457) (lf 122059750949006) (lf 16846315755) (lf 15100813457)) (node (lf 15906250925) (lf 136904298930377) (lf 123154966773776) (lf 15906250925))) (node (node (lf 1171471) (lf 2039989) (lf 62129454243881) (lf 15369420854)) (node (lf 7969714099905612644488) (lf 15503794375) (lf 1126034063570518194) (lf 15436054630)) (node (lf 1876141) (lf 132506252353741) (lf 974911) (lf 1876141)) (node (lf 96768768688270) (lf 53332555816989) (lf 123155503644696) (lf 96768768688270))) (node (node (lf 114909770817679) (lf 1126003273486450858) (lf 4501501009324950700106) (lf 133053390143546)) (node (lf 1286173) (lf 1663051) (lf 1117027413064843444) (lf 1286173)) (node (lf 6715398561535624495238) (lf 5973385299) (lf 3309861) (lf 6715398561535624495238)) (node (lf 11879653521) (lf 576514084792107040) (lf 126454307012636) (lf 11879653521))))) (node (node (node (node (lf 1204359) (lf 63225610018867) (lf 123710025212113) (lf 10469998620)) (node (lf 7674638256168252850316) (lf 68723570860061) (lf 138004616011947) (lf 15033983072)) (node (lf 8117414157133615939732) (lf 13758980235) (lf 7986896999) (lf 8117414157133615939732)) (node (lf 15637749927) (lf 14832804051) (lf 3195205) (lf 15637749927))) (node (node (lf 13355835527) (lf 7852171315) (lf 133606435250403) (lf 16107044899)) (node (lf 46731190542357) (lf 1548465) (lf 1080994218402152652) (lf 1876058)) (node (lf 18143888220177) (lf 14966989003) (lf 2056315) (lf 18143888220177)) (node (lf 129204361715851) (lf 6510288981) (lf 3219847) (lf 129204361715851))) (node (node (lf 10403045515) (lf 100617260679318) (lf 128108608643239) (lf 128654538260526)) (node (lf 100065759912082) (lf 1745091) (lf 132506990739664) (lf 15705350250)) (node (lf 1368227) (lf 62128917192777) (lf 4722929499901061333052) (lf 1368227)) (node (lf 1433647) (lf 1117012018828214424) (lf 131951059927056) (lf 1433647))) (node (node (lf 96216999387275) (lf 16711491737) (lf 132506789404841) (lf 136351656640566)) (node (lf 3959644179) (lf 5436416009) (lf 68727597867123) (lf 133057014022256)) (node (lf 30239724199943) (lf 132506252353681) (lf 8658067577) (lf 30239724199943)) (node (lf 62125695639569) (lf 68725987057693) (lf 133051108442136) (lf 62125695639569)))) (node (node (node (lf 1335435) (lf 102816619602099) (lf 123709890896033) (lf 12215148598)) (node (lf 5570224147) (lf 12685107357) (lf 129207851638955) (lf 15436636262)) (node (lf 2214813719) (lf 5436448843) (lf 7986798647) (lf 2214813719)) (node (lf 15637749897) (lf 16443449557) (lf 3162443) (lf 15637749897))) (node (node (lf 7305658333200028598407) (lf 16443154611) (lf 1876069) (lf 16643981347)) (node (lf 117110136348821) (lf 12617908384) (lf 7584211051) (lf 16241279066)) (node (lf 123705863938201) (lf 14966939847) (lf 8389615675) (lf 123705863938201)) (node (lf 8633913990596238000266) (lf 8120901705) (lf 10939924496) (lf 8633913990596238000266))) (node (node (lf 13624369291) (lf 1499305) (lf 127558852821158) (lf 11677958190)) (node (lf 396334361072549896) (lf 1745101) (lf 1085497268139327664) (lf 16644874360)) (node (lf 10773348927599370633250) (lf 16174948557) (lf 1056891) (lf 10773348927599370633250)) (node (lf 4058562945784431820814) (lf 549489738181656602) (lf 85772107743256) (lf 4058562945784431820814))) (node (node (lf 11745239183) (lf 4501284810151336230938) (lf 136905372803241) (lf 12482986042)) (node (lf 6107389979) (lf 14564335817) (lf 68727597867061) (lf 16241361010)) (node (lf 127005338443943) (lf 7718264915) (lf 8658034785) (lf 127005338443943)) (node (lf 11879702697) (lf 123160135106716) (lf 95667980976156) (lf 11879702697)))) (node (node (node (lf 873787397950750854) (lf 133602810945683) (lf 1013431976714698912) (lf 1597603)) (node (lf 10403111059) (lf 12684992669) (lf 1126029664986939562) (lf 16241279043)) (node (lf 34086605471758) (lf 15906480331) (lf 576527280676700264) (lf 34086605471758)) (node (lf 58827026554891) (lf 9003002018649834406036) (lf 3211601) (lf 58827026554891))) (node (node (lf 84122371432583) (lf 16443220149) (lf 1908965) (lf 102266258800686)) (node (lf 204823) (lf 811075) (lf 7449960495) (lf 15369764960)) (node (lf 10805780625) (lf 122059750981830) (lf 8255266907) (lf 10805780625)) (node (lf 15906218155) (lf 136904298930389) (lf 9664225296) (lf 15906218155))) (node (node (lf 112711552966797) (lf 16711606441) (lf 1908841) (lf 12214550582)) (node (lf 10805780617) (lf 1630279) (lf 4501537042520552914994) (lf 131956831289446)) (node (lf 1482921) (lf 16175079633) (lf 1007727) (lf 1482921)) (node (lf 97318524477583) (lf 53332555817045) (lf 102264782405656) (lf 97318524477583))) (node (node (lf 97316511015053) (lf 138001260109995) (lf 1925227) (lf 126456320278586)) (node (lf 102265051635858) (lf 14564270217) (lf 134706483601589) (lf 102265051635858)) (node (lf 127005875364007) (lf 116562394103954) (lf 3326211) (lf 127005875364007)) (node (lf 132503030849681) (lf 1843297) (lf 10469720092) (lf 132503030849681)))) (node (node (node (lf 4764852231) (lf 133603213598867) (lf 63229100089443) (lf 15033720928)) (node (lf 14161240211) (lf 516155) (lf 132507057873101) (lf 1015875)) (node (lf 6509830173) (lf 15906611405) (lf 16712114409) (lf 6509830173)) (node (lf 129205167038635) (lf 64877092290582) (lf 3211631) (lf 129205167038635))) (node (node (lf 1812062219) (lf 531458844581478422) (lf 61029808136231) (lf 123156980039726)) (node (lf 3691175943) (lf 1859779) (lf 62129856946257) (lf 133055940280416)) (node (lf 1008894837687255184) (lf 122059348295822) (lf 16846315707) (lf 1008894837687255184)) (node (lf 12684992653) (lf 123709622395033) (lf 9664503824) (lf 12684992653))) (node (node (lf 1140973575) (lf 16711590041) (lf 66528037642313) (lf 126456051843126)) (node (lf 1269787) (lf 15503777927) (lf 1126034063570387122) (lf 131957099724906)) (node (lf 1876149) (lf 123709085556881) (lf 909375) (lf 1876149)) (node (lf 96768768655502) (lf 68725718605901) (lf 15369175064) (lf 96768768655502))) (node (node (lf 114908697043081) (lf 1126003273486450842) (lf 4501501009324950700074) (lf 136351925076026)) (node (lf 121506572230797) (lf 58829979623499) (lf 8121147507) (lf 121506572230797)) (node (lf 8486322021408760414342) (lf 6241820755) (lf 3326245) (lf 8486322021408760414342)) (node (lf 16174686377) (lf 576514084792041504) (lf 128653330300956) (lf 16174686377))))) (node (node (node (node (lf 1335431) (lf 63225878470707) (lf 123710025212065) (lf 11677319203)) (node (lf 7674638256168252850312) (lf 68723570810909) (lf 130307900137643) (lf 1876035)) (node (lf 8117414157133615939724) (lf 15772246155) (lf 974963) (lf 8117414157133615939724)) (node (lf 1450153) (lf 16443416787) (lf 3227973) (lf 1450153))) (node (node (lf 11208417415) (lf 1482931) (lf 8634112179769926238370) (lf 16107462768)) (node (lf 99516071190675) (lf 1548449) (lf 1080994218402152620) (lf 15435874394)) (node (lf 53328528744465) (lf 14966988999) (lf 8389615731) (lf 53328528744465)) (node (lf 129205167022219) (lf 6510288969) (lf 83572547584016) (lf 129205167022219))) (node (node (lf 11476787339) (lf 1499317) (lf 128108608413863) (lf 131953073193006)) (node (lf 100065759912070) (lf 1679561) (lf 132506990739632) (lf 16107044965)) (node (lf 1400995) (lf 62128917192721) (lf 4722929499901061201980) (lf 1400995)) (node (lf 61026049777679) (lf 51133398278171) (lf 133050571571216) (lf 61026049777679))) (node (node (lf 9731956875) (lf 1116992775226982552) (lf 136904835915977) (lf 12214829110)) (node (lf 6107127827) (lf 14027399367) (lf 68727329415253) (lf 136355548954736)) (node (lf 56628540203047) (lf 8855446076609772716176) (lf 8658067569) (lf 56628540203047)) (node (lf 11879702701) (lf 123709890928797) (lf 136349643374616) (lf 11879702701)))) (node (node (node (lf 1597579) (lf 133602945179827) (lf 123709622460577) (lf 12482723875)) (node (lf 5570256915) (lf 103916399665309) (lf 1126029664987136202) (lf 15705071722)) (node (lf 34087008157718) (lf 6241787981) (lf 974903) (lf 34087008157718)) (node (lf 1400875) (lf 14564368533) (lf 3195211) (lf 1400875))) (node (node (lf 13745036271623) (lf 1548469) (lf 827491) (lf 16644333688)) (node (lf 810733705035423890) (lf 581699) (lf 7584211047) (lf 16643981402)) (node (lf 10805813393) (lf 13624729743) (lf 8255332459) (lf 10805813393)) (node (lf 1417261) (lf 8120901657) (lf 95667175669776) (lf 1417261))) (node (node (lf 13624500363) (lf 1499289) (lf 1044962122311188646) (lf 102266795671606)) (node (lf 10268893333) (lf 1876173) (lf 1990771) (lf 1015909)) (node (lf 1384611) (lf 14027432081) (lf 1056887) (lf 1384611)) (node (lf 4058562945234340462606) (lf 549489738181591066) (lf 10939990040) (lf 4058562945234340462606))) (node (node (lf 11745222795) (lf 4501284810151336165402) (lf 8855486620552901755048) (lf 123157785346106)) (node (lf 102814874558611) (lf 15638077641) (lf 112434528969722038816768052) (lf 16644014200)) (node (lf 127005875314855) (lf 6107586579) (lf 8657969249) (lf 127005875314855)) (node (lf 132503030849705) (lf 123160135041180) (lf 100066027552796) (lf 132503030849705)))) (node (node (node (lf 1105927) (lf 102816619585683) (lf 1013431976446263456) (lf 737315)) (node (lf 12013723795) (lf 851282596235411612) (lf 1126029114627145898) (lf 16241942642)) (node (lf 1318945) (lf 14832771277) (lf 576527280676700248) (lf 1318945)) (node (lf 102816082665643) (lf 5973368855) (lf 3318163) (lf 102816082665643))) (node (node (lf 900812294115631238) (lf 1499191) (lf 1941733) (lf 11677491246)) (node (lf 3691192343) (lf 1630403) (lf 7449927727) (lf 126458870415456)) (node (lf 123705863905425) (lf 114362766901390) (lf 8255266875) (lf 123705863905425)) (node (lf 12685025453) (lf 123709622493337) (lf 13087408144) (lf 12685025453))) (node (node (lf 918820095555379338) (lf 16711606425) (lf 66528037642343) (lf 123157516910646)) (node (lf 14563942553) (lf 6912811079) (lf 138005018599603) (lf 133056342933606)) (node (lf 1876137) (lf 15101206673) (lf 1007679) (lf 1876137)) (node (lf 96218744414351) (lf 53332555817037) (lf 13087473688) (lf 96218744414351))) (node (node (lf 114908697059469) (lf 138001260044443) (lf 61030211084363) (lf 128655343566906)) (node (lf 102265051635850) (lf 15638012041) (lf 1117027414004498612) (lf 102265051635850)) (node (lf 127005338427527) (lf 133055068520594) (lf 3350935) (lf 127005338427527)) (node (lf 11879686289) (lf 53332555800609) (lf 123155772080156) (lf 11879686289)))) (node (node (node (lf 9597689991) (lf 6863008549520194945170) (lf 106993846205060452603936802) (lf 1876003)) (node (lf 14161436819) (lf 4228309039) (lf 132507057873069) (lf 1597564)) (node (lf 2214797329) (lf 14832738445) (lf 16712114393) (lf 2214797329)) (node (lf 129204227498123) (lf 64877092192278) (lf 3342709) (lf 129204227498123))) (node (node (lf 5033287691) (lf 4353710854812276670486) (lf 4353927054535982596166) (lf 11677769774)) (node (lf 188423) (lf 11953940565911115726914) (lf 132507057856721) (lf 136354475212896)) (node (lf 352291) (lf 1712209) (lf 16846250171) (lf 352291)) (node (lf 15906349229) (lf 136904298930329) (lf 15369109520) (lf 15906349229))) (node (node (lf 3154255887) (lf 1384601) (lf 66528037642281) (lf 128655075131446)) (node (lf 3959660571) (lf 1035937878814244998) (lf 1099011914909499570) (lf 133056611369066)) (node (lf 1026919682631073954) (lf 132505178579089) (lf 576527830432464958) (lf 1026919682631073954)) (node (lf 96218677297294) (lf 68725718605853) (lf 126454038577176) (lf 96218677297294))) (node (node (lf 114910844559501) (lf 1126003273486385306) (lf 138004616012003) (lf 12483264570)) (node (lf 121508719730829) (lf 58829979607051) (lf 8121147495) (lf 121508719730829)) (node (lf 468400752277372936) (lf 7852433491) (lf 3326259) (lf 468400752277372936)) (node (lf 132503030800529) (lf 576514084523606048) (lf 131951865233436) (lf 132503030800529))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xce2378c2ed05a5 0x190a173c33d05ce 0x191a379c6d50962 0x1bce37984af096e) (w 0x43a37ac05f0395 0xd3c19c46f781da 0x3b4337434f80da 0x1bee212844a8df3)) (q (w 0x1bf622b84ff0a25 0x1bfe35380ed0ce9 0x11ca380c4af0abd 0x140c28a4703830a) (w 0xcec18886f08e0b 0x1c260d181de8e0f 0xffa385c1670391 0xb5419d470d867e))) (q (q (w 0x1c4622a85128e1f 0x1c4e29a85370cd9 0x1c5625684b30da9 0x1c5e280850b0db1) (w 0x192a38cc0ed0221 0x143c332471b8a02 0x1c1c19e471d8a02 0x13fc281865c8e0f)) (q (w 0x199428686d88e3f 0x64c0e5471f8e3e 0x52410e80148e43 0xbac22384708e47) (w 0x1c9e11984fa8e4b 0x1ca62658319098d 0x1594395c4570a31 0x12424a472d89fe)))) (q (q (q (w 0x7ac24f872f83b6 0x2cc08947318336 0x1cd615081210e67 0x131239bc227043d) (w 0x5d4226473986aa 0x1cf6146867e8e77 0x105a39fc25902bd 0xd5420b4741877a)) (q (w 0x1d161b084168e87 0x1d1e336852b0cfd 0x186634086190029 0x1d2633680ef01e2) (w 0x1d2e318869f0029 0x187630e86850029 0x184633586110029 0x1cfa3a6c1bb0559))) (q (q (w 0x5d40ec473f84be 0x3dc00580f48e9f 0x3de1a582d281eb 0x1bba3a8c20304d9) (w 0x183400a47538a02 0x79c15647558ca6 0x1d6628786668eaf 0x19923adc1750489)) (q (w 0x1afa3aec6570752 0x18c439f475f8a02 0x79c0af47618da2 0x1d8e36886310c9a) (w 0x196c306828b0e7d 0x149c2a3460d8c9e 0x1d8c0f6864c8ecb 0x1d9e2c182be8ec7))))) (q (q (q (q (w 0x18c6368863102bd 0x1da63b184b10dd1 0x1c723b5c5010cf9 0x15dc2be476d877e) (w 0x1140ef4577829a 0x9ec04d8241002a 0x136a2bec19704fe 0x1dc6219876f8872)) (q (w 0x1dce13e804b04f5 0x1dd632b85030d7d 0x158a3bbc4250921 0xdb41e6477987e6) (w 0x15a42b286be8ef7 0x15ac2b786be8efb 0x1e060fc82ac8eff 0x1e0e2f485670bc5))) (q (q (w 0xcec19a804900e5 0x1e1e15b82de8f0b 0xcd415c831305a5 0x14e43544789882a) (w 0x1a4a389c7130cee 0x18d23c5c68d095e 0x1e3e151878d853a 0x77a3c8c5010d99)) (q (w 0xaf4229479382ea 0x6d40ec4795856e 0x1e5e1aa81eb0992 0x1e6630486390029) (w 0x1e6e2fb80e10d41 0x1e76219843909b1 0x1e7e03781a103b5 0x13123d0c2a30399)))) (q (q (q (w 0x61426547a38946 0x131c17784708f4b 0x12bc36e42ef8992 0x7b40ee47a78966) (w 0x37c2fd47a982d2 0x15b437347ab8cea 0x9ea3bfc77f0d76 0x132a3d6c289041a)) (q (w 0x191a3d7c2ed05e6 0x19123d8c6dd096a 0x1ec63d884b1095a 0x1ae23d9c3a90c95) (w 0x1a823dac63d096a 0x1ede2fb86c107be 0xbe61a9846305f1 0x1ee60d981bf0929))) (q (q (w 0x1eee21b83190955 0x1ef616482cd06cd 0x8f23dfc4e50a2d 0x64c13747c1816e) (w 0x56413347c3850a 0xebc28b47c582a6 0x1f2624d847c8f8f 0x132c26383190951)) (q (w 0x1a9a3e5c1570316 0x145a3e6c65502ce 0x126c2a147cf8762 0x1f4e11782968fa3) (w 0x12a23eac33f0675 0xa1413747d7886e 0x89c117827c8fb3 0x1f760c981ce8fb7)))))) (q (q (q (q (q (w 0x15e43efc5a30ae1 0x6440ca814d0002 0x15e614287648323 0x15ce2b985710001) (w 0x15223f0c41d08f9 0xa419d47e38936 0x1f9e0d881ac8fcb 0x192a3f4c1610479)) (q (w 0x8f23f5c67d0326 0xd4c16947ed82ce 0x52c21984288fdf 0x1fc60b381cc8853) (w 0x8ea11cc2070471 0x6ec0ed47f38166 0x6cc0db81da8feb 0x1fe60c081da8fef))) (q (q (w 0x1632200c3470801 0xd5420847fb8b46 0x1ffe22a85188ffb 0xb4a400c4570a29) (w 0x62423848038716 0x1322402c4c50992 0xeec169480786aa 0x148c11984f89013)) (q (w 0x202e272851489f3 0x11be291818b08dd 0x3da406c17b0899 0x6fc3a640f786a2) (w 0xd5419a480f8f76 0x204e29f848e9023 0x173e2eb85cf0029 0x160a40ac22f0559)))) (q (q (q (w 0x1f7e15f80010fbe 0x2940518033005e 0xbe09280cb019a 0xb4a019c14f0029) (w 0x86412240a386c2 0x105c18b8412814b 0xb1c16683c5029f 0x206610c8280902f)) (q (w 0x104a40dc28b04fd 0x152240ec41505da 0x10cc213481f87be 0xfb416683ee884f) (w 0xfbe1a383fe87db 0x8bc0ce818302bd 0x86413e8281048a 0x208e1c884d89043))) (q (q (w 0x1f3a412c18b0a45 0x2d408748278a06 0x14f410c84e09053 0x4ec1ae84149057) (w 0x20be27e855e905b 0x1dea418c5690abd 0x37c41448338a72 0x12a618e84a8906b)) (q (w 0x131a41bc4e30a25 0x126c23d483983fa 0x204223dc529095a 0x1184265481187e6) (w 0x20f614e810e9077 0x3b41e7483f81da 0x17425683489083 0x16342ca80010602))))) (q (q (q (q (w 0x16142d185a50ae2 0xc3401f82bf0b06 0xdbc1b587de80bb 0xef41db82d28693) (w 0xdbe1da880886d7 0x12a2051c35b0145 0x15c626584c50376 0x160e116823504f5)) (q (w 0x161614e80df021d 0x115c2c6c3b10a31 0x168e29e85628b2b 0x20262d3811b0b99) (w 0x224042801f0071 0x14ac1ec83ce8073 0x1fe63fc81de810b 0xc042ba85810b25))) (q (q (w 0x13fc2af45938002 0x136a421c6f30c86 0x127c23948458432 0x211e27a84f102be) (w 0x1364270822d09f5 0xf6429585429093 0x14ec18384969097 0x13d410f484d884a)) (q (w 0x213426c84e1034e 0x2c29d8609084a 0x214605b839e909f 0x1d3639f87b90e99) (w 0x57a429c0e1021d 0x11bc1138855893e 0x15943264857904a 0x216e060839e90b3)))) (q (q (q (w 0x2176033870d066d 0xfec42fc3d90c99 0x1744431c12110c3 0x137442b83a30772) (w 0x14ec320860909e2 0x21961f9863d0c76 0xcdc1ac85950c8d 0x16561f9863d00ce)) (q (w 0xd0e1a183490739 0x16542d783ff0182 0x4841cf82d705b2 0xec31f86070c6e) (w 0xfcc31e863b0a1a 0x217431e43498182 0xd0c1ff459587e6 0xb5c16c85950b5e))) (q (q (w 0x18fc3038637073e 0x18ec321850d0076 0xee06083f30c7a 0x174401d81170e99) (w 0x219432587b30692 0x190c29d86410c12 0x193201dc3f30c7a 0x18f401d82d78ad2)) (q (w 0x18cc31c83f305be 0x484414403b909e 0x215c1dc82d98ba2 0x190430484f109ba) (w 0xd6440743438a76 0xd2608b81230b5e 0x45c090874d0ba1 0xa84060810e8b2b))))))) (q (q (q (q (q (q (w 0x14ec0d388188e9b 0x213e232844c901f 0x13d40af84ab02de 0x109442684d9033e) (w 0xb3429d86410c12 0x21361d883fa833f 0xd0e1f983430c79 0x18f242ec3d907f5)) (q (w 0x218631d83f310c2 0x484432c24f0ba1 0x3b41a187b310c2 0xfcc31d878f0c7a) (w 0x157a1a1c80f0c6a 0x67c1a1480f8f1e 0x1e3c16c43438076 0x137442b82190772))) (q (q (w 0x14ec320860909e2 0xffc31e42d981ba 0x1ecc1a4833f07e6 0xfcc19b863d05b2) (w 0x18e416f8343008a 0x18f216cc03b033e 0x215c1b7834385ae 0x216432584f109ba)) (q (w 0xec0cf82d90693 0x14ec31c86410c12 0x4842e8403b859a 0xee183803a833f) (w 0x1c8c27084830501 0x165441f42d98a76 0xfcc31d863d0182 0xb6431a86410c12)))) (q (q (q (w 0x150a16cc6390a76 0x212c31e486187b2 0x1264425c3f30c76 0x21a6150855e90cf) (w 0x219c326486b8a56 0xb6404d84dd09c6 0x18e401d80150a76 0x6d40d442d98c12)) (q (w 0x14ec27084970e46 0x1904304834890cf 0xd26166853b0c72 0x1932436c3f30c79) (w 0x1374425c4e31096 0xd2416c86330436 0x126429d8867084a 0x182431c803b002a))) (q (q (w 0x18ec430863c85b3 0x18d442c852d07e6 0x13c4391864b0c9a 0x120426c84e109c6) (w 0x14ec31c803b05b2 0x218c31d403b8932 0xdbc1dc863d0ba2 0x13c426e88570746)) (q (w 0x14ec31c86410c12 0x16541fd42d9859a 0x18ec31e87b310be 0x14ec320860907e6) (w 0x162e2c582be8b2b 0x165242bc52d0abd 0xa8431942d985b2 0x120442584d88b2b))))) (q (q (q (q (w 0xb6624c853b05b2 0x57c2558171109d 0x112c015844c82e3 0x13d40b88153108e) (w 0xb3429d842509b2 0x5c41a482d882e3 0xee32086090076 0x158a0b8c6fd0c8d)) (q (w 0xee01d82d98a76 0xd26412885508dd 0x14ac271849910c1 0xa843f944f58c9a) (w 0x211e19f83fc8dfb 0x8ea425c3d907f1 0x2156060884f8542 0x16bc42fc12307fd))) (q (q (w 0x219e295855e90c7 0x6a2437c1a70e45 0x157a438c21f0016 0x5c432148738a16) (w 0xa14071826c82e3 0x9419a48758bda 0xcfc1fc48778672 0x15bc1b7863c90f3)) (q (w 0x18e4320864708de 0xcd443b82de90f7 0x21a6379886890fb 0x21ca16fc2df066d) (w 0x1ecc1fc48738f1e 0x11c43781a890ff 0x18cc10c880e9103 0xe7a441c52b10d6)))) (q (q (q (w 0xe8c1df85d1016a 0xa8410c8632910b 0x159c44148878f1e 0x190c28586f30c8e) (w 0x13cc12a815e9107 0x137443586330e4e 0x14ec304850b1106 0x193432385670942)) (q (w 0xb4c24e86f30c86 0x18ec32086390076 0x5bc437887090d7 0x11a4225844d0056) (w 0x125c116815f09f6 0x21ac21284d909c2 0xec16983150942 0x14ec31c86410c12))) (q (q (w 0x5be07683cc8077 0x21e2435c38708dd 0x1042437c3d90ad2 0x21aa438c31d0632) (w 0xf2a435c2d306de 0x142c321488385f6 0xa8441086329113 0x14ec32086090f1e)) (q (w 0x14ac04c809d0abe 0xec31c863b06ea 0x191c2b788890de6 0xab2410c64d059a) (w 0x222e1fd8889822e 0xf6425581bb037e 0x1934323856f0c82 0xe1c31d846f0f66)))))) (q (q (q (q (q (w 0x190441082d30706 0xb64436803b0c72 0x22362b3864c9043 0x18241a4c25b0691) (w 0x127416983870706 0xec32086391042 0x48439f85d0911f 0xfec39fc6410c12)) (q (w 0xf6444788918f66 0x2084326863b093e 0xfea447c2d910da 0xd2432548938f66) (w 0xe0c1c3888f10b2 0x1824410849d05a6 0xd2601d86390c82 0xf2c0da82fb092d))) (q (q (w 0x20861ba82cd0956 0x223e22980290489 0x225623481830899 0x20822c3c587057d) (w 0x14ec27a84db013e 0x14ac1a4842506d2 0x18e401d864d07b2 0x18ec16c886d0c82)) (q (w 0x112c381845289eb 0x2086076826e8e07 0x148a44bc3f305b1 0x220419c489988c2) (w 0x14ec00a8307092e 0x8c19d4881884a 0x109444082dd08a6 0x18f43d9886e9103)))) (q (q (q (w 0x18e430487fd1102 0x2242437c64d093e 0x21bc1f9863d07b2 0xe1431d84db1132) (w 0xb4c1b88383070e 0x13d424f849d0c9a 0xec29d86390c82 0x148a27ac349084a)) (q (w 0x11841b782d3070e 0x15a4323863d093a 0x2164325864d0ace 0x18e4320834909ea) (w 0x2cc087403b8076 0x13d6181887c8693 0x21be279820f09b9 0x14ac321850b10d1))) (q (q (w 0x2206128863290d3 0x18ec323888d10d2 0x162415f48698c9a 0x16261ec863a857f) (w 0x115c27f856b0a25 0x13fc2b588668a27 0x86439384dc9123 0x22443c782a10c66)) (q (w 0x192c321853b0c82 0x21a437986470c9a 0x4841fd48698c76 0x84c10a87369123) (w 0x57c279886f09ba 0x1314264846d0362 0x14ec181834d092a 0xec31c82d310d2))))) (q (q (q (q (w 0x57a10ac6090c82 0xff2437c1f904b6 0x192c2b6889b87b2 0x18f42d781230c9a) (w 0x201419f80a306be 0x18e4169803b042a 0x85631d88690c82 0xd7e09182010b5d)) (q (w 0x2102434c0c10475 0x142c43348418a72 0x85427884dd110e 0x174244ec6430a76) (w 0x22461d183b91122 0x6c444488470991 0x1322423c4950f72 0x57c423832503f2))) (q (q (w 0x1bcc4488825044e 0x190430483d9113a 0x85427884dd0076 0xb6443682d90a76) (w 0xa5405748478c9a 0x10241ca82ad0126 0x98c264815f080a 0xdbc412886f044e)) (q (w 0x190430485690c7a 0x13c426e82cd0c72 0x13c4166887b0c9a 0x2bc423863a815f) (w 0x85401d853b05b2 0x5c443c8804815f 0x856295884282e3 0x1bcc32684ff10cd)))) (q (q (q (w 0x218a421c8590c86 0x210c402833f06b2 0x18ec443863d0f66 0x14ec32084dd07e6) (w 0x2bc325885905b2 0xf640b848438076 0xfcc31e87b30c76 0x190442184e30c9a)) (q (w 0x2bc325885905b2 0xe2c20b40af8076 0xa3413e4171882a 0x54c239880c9087) (w 0x1c8c00a81a90436 0x1364278870305ba 0x1ff2406c04f09c2 0xe4440687fd87e6))) (q (q (w 0x18e43208609071a 0xc0c169460989b2 0x18e43208609101b 0x2bc3bb8425091e) (w 0x145a423c03b0a76 0x1364271871b0f66 0x109426c84f10c96 0x211c31e80af0a76)) (q (w 0x123c3208639101a 0x2bc29d803b084a 0x211e23084c4901b 0x193442485670c8e) (w 0x190430482d30622 0x123c40683430c72 0x14ec05784250eee 0x159c2af40af8076)))))))) (q (q (q (q (q (q (q (w 0x1826443855e8687 0x10a2406c0e10799 0x52c2134429857a 0x5ee0a2817a884f) (w 0x10aa1bac2bb06e9 0x524111442b8296 0x6a60a381a88447 0x6aa0d6c1470359)) (q (w 0xaec1b941ab828e 0xdde15d837686e7 0x1c920bec14502f9 0x10e427b4725886a) (w 0x8860a4822089ef 0x1c9a10fc149043d 0x10e427d47278872 0xc2615c830889f7))) (q (q (w 0x12aa239c43508e5 0x10dc25244ab886e 0x129e21b84a6894b 0x1cda238c43508e1) (w 0x51c3f347378292 0x1dde29d87768fcf 0x13ba180c2b10601 0x50410544ef8862)) (q (w 0x82e0a184208283 0x108a20fc143083d 0x93c30644218286 0xbe616d82f88847) (w 0xfba306c56d104d 0x14b43e148278ade 0x218e29588308f87 0x8fa158c2b10b25)))) (q (q (q (w 0x4fc0c845938532 0x20d614e88348323 0x216a437c52b0795 0x5442be485b8a1e) (w 0x1e261f987888afb 0x157a43dc3ab10a1 0x15bc20048918a1e 0x62ba80008803)) (q (w 0x12e20a6c57b0299 0x16942c744b98b3a 0x15ee2d085988aeb 0xafa2c3c5a10b0d) (w 0x16042bf42bf8b2e 0x62c080008aff 0x520a2c1450029 0x51c00a414b8296))) (q (q (w 0x5260a48014828f 0x520a8c1510029 0x18ac00a45818c42 0x165e31380148b1f) (w 0x522ccc5eb0029 0x188c00a459d8c5e 0x562d680148b43 0x57a003c00702bd)) (q (w 0x440af400d801a 0x57e30a815e8023 0x107a105c2b50415 0xad4210441f856a) (w 0x82e217820a856b 0xad220fc42f083d 0xaf421342b5885e 0x10ae219842a8843))))) (q (q (q (q (w 0x52a217c1850e49 0x1a2c0af414b857a 0x1606346858082bf 0x165a2c7c6970b1d) (w 0x17cc2cc45978d26 0x167634d859c8b33 0x522d0c68f0b41 0xa6c3e140158b6e)) (q (w 0x16962b4885c8537 0xcd22d6c50f10f5 0x27c1ba45eb85aa 0x1856259855e8be7) (w 0x225c32286218a6a 0x132a311c6430a16 0x1f5c0dd815308e2 0x14d425986088c4f))) (q (q (w 0x142c44b86450c76 0xa6444046098c86 0x109c30484de8c57 0x1742304c8970c72) (w 0x94413186330fe6 0x153c2a985650c96 0x137c101864d0c12 0x182644b8639084e)) (q (w 0x157c317c5a30f1d 0x193432584ff0aca 0x190c259860909e2 0x14d431c864105a6) (w 0x182644b86450c76 0x2164325835510d5 0x18ec208862f0c46 0xb4c3048383070a)))) (q (q (q (w 0x1e3a304c6390c82 0x221c26d86238a7a 0x1c9644b8639084e 0x1f0e00680070291) (w 0x174442cc0ed1051 0x21ee29a855e90d7 0xfa41e680e30bd9 0x142c310489d87a6)) (q (w 0x225c322863b0c86 0xc7426446218e4a 0x53c20882ab113f 0x14842b848a186b6) (w 0x21d2452c35b1147 0x228445284150266 0x1594323864b06b6 0x80c32686350ace))) (q (q (w 0x190426c84df0a7a 0x1e1243ac6450a6a 0x191c1ad889d105a 0x14f432686350ace) (w 0x1404f878709b6 0x188443a836906ea 0xb3431c84270e4a 0x191431d85350c12)) (q (w 0x14f44394427912e 0x14d432184b30ac6 0x188644b86450c76 0x152a025c04b0355) (w 0x14d413783cf08f2 0xfa42f680e3050a 0x154c271864507a6 0x21aa23cc6350c9a)))))) (q (q (q (q (q (w 0x10542a5c1170272 0xd6c2d1863508f2 0x225c32685670c8e 0x109c31085530c12) (w 0x223432344278c76 0x3843a6435b86b6 0x1826294855e88f3 0x1382310c3851045)) (q (w 0x109a392c4db070e 0x1ec42af442787e6 0xcd402483089047 0x1c6c2af482d8676) (w 0x132c0dd87d690d7 0x21ec3224873898a 0xa1440f48758f62 0x17b41ef8840903f))) (q (q (w 0x13c444c487b8266 0x228614a82ac913b 0x191a452c6230abd 0x229e32282850fc6) (w 0x18bc221875109bd 0x229c1aa881110e6 0xe141c883d305f6 0x17b4071864d050a)) (q (w 0x17b407183cf07ce 0x152a453c3d307ce 0x152e45384130c5e 0x149444b87b11149) (w 0xd543ff88728c5f 0xdbc325871b0c5e 0x109c44b854b0746 0x149431c864105a6)))) (q (q (q (w 0x158c31d853d0c6a 0x4c420a454b87e6 0x22961f4835d0c5f 0x1e62453c0470355) (w 0x1e660068011000e 0x152a454c36909b9 0x16c08848ab8696 0x22be0708828915b)) (q (w 0x4e409985d10bda 0x188c3bc48b1822e 0x21ac23b85488c47 0x17b414283d30a6a) (w 0xf4c29a83cf07d2 0x152c1f485ed01c6 0x18d432688970c8a 0x188e31187790a7a))) (q (q (w 0x152c16681390789 0x158445584150822 0x15c2311c6230ef2 0x126c40f486b88c2) (w 0xfa42f6886b0c8e 0x191429a8641082a 0x45c38c481f8c9a 0x207c17d833900b6)) (q (w 0x1e3c455881f10f6 0x14f432686350c46 0x109c44b87790ac2 0x304089454b8a96) (w 0x152e2a5863a8c47 0x192c40fc3b51139 0x19342b385650c8e 0x152c31c864105a6))))) (q (q (q (q (w 0x21ac325487b884e 0x223432686470aca 0xd6c21388970c82 0x18ea446c54b10f6) (w 0x1de42b084151162 0x154c43d835b111a 0x10142b1435b8a96 0x152e298877a880b)) (q (w 0xf4c406c36d1019 0x14c41f385ed10f7 0x190416986490c76 0x1e62446c35b0c72) (w 0x225e320825b04c2 0x45c09c88af0ba1 0x18ae31586349157 0xcea459c0e30799))) (q (q (w 0xc2402480030f0e 0x22d6298855e8093 0x225c155849f0991 0x41c03f82ac916f) (w 0x2d41ce407f851a 0x22e61f98412820f 0x512083c4fd020d 0x13f43df48bb8046)) (q (w 0x4e42e883af117b 0x139428948bf8c9a 0xe7c02d870e9183 0x230e297855e8e1f) (w 0x20a2462c5330abd 0x126c2a248c7823e 0x158445f84128a8b 0x1924446864b0ef2)))) (q (q (q (w 0xf7c2bc48bf86b6 0x192c1b681068af3 0x22fc1db85d10746 0x192431c864105a6) (w 0x2202083c63b06b6 0xa2c15648bf8542 0x2d408948c983f2 0x233606e874c9197)) (q (w 0xd22467c49f098d 0x17442f6888101c2 0x22fc08b81390266 0x22343bc85610826) (w 0x18e432082d3076a 0xf32083c63b020e 0x158a446c0e107be 0x14c41e54407880e))) (q (q (w 0x1c4638884c491a3 0x13223ccc6410f31 0xda41e548d386be 0x235e272854291ab) (w 0x17b246cc22d04f9 0x80415648db852a 0x237e12c879891bb 0x2122470c2010995)) (q (w 0xfea471c53b084a 0x234e1fc833f11a6 0x2ba472c425091d 0x238e32088e30592) (w 0x158a3e8c4e50fa1 0xb1c25548e78a4a 0x239424b803b036a 0xbac22648e9884a))))))) (q (q (q (q (q (q (w 0x8a411148eb88a6 0x1052476c28104fe 0xbec46a48ef8146 0x235629d88e911c6) (w 0x12aa471c53f0ac5 0x204e24b8813033a 0x23c6145819d04fd 0x23ce163846310e5)) (q (w 0x1134225802b02f5 0x23de24e848e91eb 0x13e247cc4670895 0x23ee23088990722) (w 0x1bc61c583170de1 0x13e6164846b09f1 0x9ba47ec49d0989 0x61c3cc48ff81be))) (q (q (w 0x9fc04d82229203 0x22d4324490384f6 0xa3c106827c920b 0xb241668106920f) (w 0x23f605188fc9213 0x109444ac89511e9 0x944319850d0c86 0x243617688f29217)) (q (w 0x9f2487c4a30f31 0x4842d249118432 0x132c24f89009227 0x17cc26d4901898a) (w 0xbec2f545f389b2 0xe8c2f5c39b0796 0x1ec42308642922b 0x18f248bc6450966)))) (q (q (q (w 0xdb41cd419f833e 0xcd4174887c9233 0xdb443c89149237 0x192431e85310a0e) (w 0x192248ac63b0746 0x6d40d4491d8a0e 0xb5420e843e923f 0x1d9c3fd8300887f)) (q (w 0xb5408683a08ff7 0xf2c1e682fb066a 0x4361b6853107fa 0xd142c384e709a5) (w 0x15d42bd84b9083e 0xc3402083010b22 0x18dc31f83cb079a 0x11d41b6810d0a62))) (q (q (w 0x1742086c64d0876 0xfe41d5830184c6 0x1924086833f0c7a 0x43631e891d120a) (w 0x18e427c888310f9 0x19241b685310c82 0xc021a2c9050de6 0xd642d783fd024e)) (q (w 0x1bcc1a2841f867e 0x245448e8905021a 0xeac1cd410d8c7a 0x225416a82570ba2) (w 0x245c25986430896 0x241408686450856 0x18f431c891d06da 0x95c44a410d8c92))))) (q (q (q (q (w 0x12e62978614868b 0x17aa086c10d0c75 0x18f43d984d386da 0x14c4086864b09fa) (w 0xcfc43f45758c92 0x18ec086863d0aea 0x15d60238338821b 0x235a2bdc307092e)) (q (w 0xc0c47b45878a4e 0x1d9627287648b23 0x150a43fc6150c85 0x12f627283f9097a) (w 0x4321b8c37105a5 0x143c440488385b2 0x1914294864b1046 0x200a411c64d1106))) (q (q (w 0x14ac46a48038626 0x18ec38d88750c9a 0x21d608688230a22 0x193443a82150c75) (w 0x95c31942159046 0xeac2e8855f0a1e 0x21d618a84c49047 0x67a440c3fb0c79)) (q (w 0x143c319888104ae 0x157c2598644833f 0x21ca12bc5250a76 0x49c16685af06b2) (w 0x220e31e85d10786 0xee4169835f0e51 0x14ec48688811106 0x18f408686410c72)))) (q (q (q (w 0xee62b1821508c2 0x95e2b182570c85 0x95a394c34d0fdd 0x67e086819f0772) (w 0xb4c1a9846b10e5 0x1e641a687a284af 0x954125890b04ae 0x190c3198461113a)) (q (w 0x190431c850b0a1e 0x95616384f48497 0xee629184f31201 0x13d631d852b0bd5) (w 0xee423580af06d2 0x61c48747a390f2 0x1314265887309e6 0x21fc3f7c4611132))) (q (q (w 0x1e8c43fc6450a52 0x67c43c864d0496 0x67e10a810d0c7a 0x92c32682d910fd) (w 0x67c20f864b0746 0x854325810d0c7a 0xb1c16683c0833f 0x1e8e060883e883f)) (q (w 0x13d2313c3150c4d 0x2bc1b487b30e36 0x13d628887b310f2 0x234a43fc229043d) (w 0x14443d9873f0946 0x13240df82ac9107 0x89c3cc889983f2 0x1194221883709be)))))) (q (q (q (q (q (w 0x220c439882d08aa 0x1ecc38d83fb022e 0x20de32684f50a22 0x18ec41b83690bd5) (w 0x14a428887b30e36 0x20de32684f50c8a 0x201243ac87510e5 0x20dc43e86278c4e)) (q (w 0x13d428886410c72 0x119441c44f58c9a 0x1ecc43c84f4906f 0x1c3c08944f58a22) (w 0x1c3e10e82808a23 0x14ec41682eb10e5 0x158c41cc353058e 0x854086863d09ea))) (q (q (w 0x1041e6410d833e 0x18fc1fe83410ff6 0x21bc1d283a70a56 0xdb431b847507f6) (w 0x1924326863d0c76 0x12f445a40418c8e 0x141c295864b0f66 0x1043d88862833f)) (q (w 0x18ec32686490a0e 0x48418040418c7a 0x18f4323819f0082 0x106324864d0c76) (w 0x2ec075830d0561 0x44c08883cb017e 0xf34073805c833f 0xff402ec19f0796)))) (q (q (q (w 0xe94433852b0c7e 0x18dc30383fb074e 0x1924283836d08ea 0x67e31e863b0c9a) (w 0x218a10ac4610689 0x174410a86430966 0x191421583fb0756 0x193431e8639033e)) (q (w 0x10431d86490a0e 0x67c3d985a4833f 0x67e31d864d0c7a 0x1cfc08e88db1111) (w 0x18f4020819f06be 0x21bc1b480ae8083 0x23a41a282fb08ce 0x218a0cfc64d084a))) (q (q (w 0x67c32186f30a16 0x15841fd83ab0ba2 0xfea0cfc63b0c9a 0x14ac0cf87b11046) (w 0x67e449863b0c9a 0x2bc1b4805d0abd 0xff419f83b908d6 0xe8c1d383a50496)) (q (w 0x18dc31f847507f6 0x176326852b0c0e 0x13c43f7834d04ad 0x245c25985230c86) (w 0x157c32286410c72 0x17444083a30496 0x67c31d864d0a56 0x224c31e810d0082))))) (q (q (q (q (w 0x235437940418c7a 0x176326852b0abe 0x22240fd81f711bd 0x48c2d781210ba2) (w 0x2bc14a873e815f 0x18f4020811d0bda 0x2be10188688083 0x10431e85890c99)) (q (w 0x43616d88f88083 0x16ba0cfc18102f5 0xdb41ce4215904e 0x3dc1f984d28497) (w 0x18e432080411212 0x17432442578a56 0x18ec41688e104ae 0xf4c17982e90e36))) (q (q (w 0x10541d1810706de 0x3dc1f98417114a 0x193431c86411212 0xf1202ec0410262) (w 0x3dc1f9833b05d2 0x18e432080411212 0x95c283888484af 0xb54174835b0c92)) (q (w 0x242407b83f30676 0x95e31c86410082 0xac628380b50495 0x95c180c05b1195) (w 0x105408b812d0ba2 0x242407b83f30822 0x95e31c86410082 0x16c1b588cb0ba1)))) (q (q (q (w 0x41c20b82e90676 0x3dc1f9825707d2 0x18e432080411212 0x105c1b585d1023e) (w 0x190448480f707e6 0xfa402e85af0c72 0x192202ec04104ae 0x18d41e5836d0b46)) (q (w 0xfcc19c82fb1082 0x18e4320890901ee 0xc04326852b0082 0x17408b812d0ba2) (w 0x10412b83d30c76 0xdb428385ea80bb 0x3dc1f984170746 0x18e432080411212))) (q (q (w 0x193431d83df0a4e 0x18ec455805d0bda 0x95e02e85ed0082 0x45c2e883010675) (w 0x104420a83bd05d2 0x242407b83f307e2 0xb1c02e86390c82 0x10412b864906b6)) (q (w 0x176174882c8083 0x131212bc0e31065 0x102180c2d3063a 0x211c48d42d785ae) (w 0x22c420a8313063a 0x18ec320863906de 0x191c1aa85650c96 0xb5c31e80410ace))))))))) (q (q (q (q (q (q (q (q (w 0xd1615584c88683 0x22dc322843f1059 0x109c324834510e2 0x1154230846b0c86) (w 0x159432585510a9e 0x191c1aa8341082e 0x18f4020864d0ace 0xaac265434585ae)) (q (w 0xd0420b834506b7 0x19342b3864706aa 0xb5e16b863d0082 0xdba1a0c4610895) (w 0x15a443643458696 0x10632682d70082 0x10216bc8870c91 0x4bc10a435f917e))) (q (q (w 0xd1c1fc4215822e 0x109e20d84408773 0x10fe2ad85530f7d 0x119e179818908e5) (w 0xa8409088650c65 0x17ae2a983fa89eb 0xfea303c1170082 0x13d6020855309ea)) (q (w 0x18ae315828b112d 0xff227ac58909e9 0x17442d78347024e 0x154c44b826303ee) (w 0x93c2ca41278082 0x192c1d885d10b5f 0xab42c481268c6b 0x10427a86350c56)))) (q (q (q (w 0x18f430381278c8e 0x8542f644f58c9a 0x49c32384f507ca 0x192a093c64d0c7a) (w 0x174409383b106be 0x49e31e80410b5e 0x199a10ac52b0ca9 0x2174333435f87b2)) (q (w 0x16260d1828089eb 0x125a303c3b10b49 0xec4413462b884a 0x18de1ec86548c6b) (w 0xb4a31fc5290fc5 0xa02320c3e907ce 0x1d5238dc27f0452 0x1cfe32d8011001a))) (q (q (w 0x1ece2d88123104d 0x16c23f1c6370ccd 0x12c4319806d0772 0x7540cf43b98aa2) (w 0xee4330419f8046 0x1974228819f0996 0x18cc0f8808683ab 0x45c09184b10b62)) (q (w 0x120426283fb0cc2 0x15441d181d5066e 0x112c3f182f505da 0x75632e82e905e6) (w 0xbcc1dcc1f30995 0x198425a863305da 0x7560ea865f095a 0x12dc33083b90c65))))) (q (q (q (q (w 0xbb417981d5095e 0x12dc0f9863283ab 0x67c240844f0cba 0xfcc19a84cb098a) (w 0x1fbe15886628903 0x1984257865d0df6 0x1c1c41686550902 0x195c1de83f30ba6)) (q (w 0xbcc17482ed03aa 0x196c32982c70592 0x67c22841d58746 0x197425686610996) (w 0x20b2176c65f0966 0xb344164481862a 0x1fee0f984c88df7 0xcd437d82d3062a))) (q (q (w 0x18cc0ea865b0ca6 0x197c2568661096a 0x131418a83368df7 0x198420f846105da) (w 0xfcc259865d095a 0x2172176c65f0df6 0xf6c1e648238aa2 0x48c411866690cb)) (q (w 0x76a411c06d0b62 0xcdc184804f03e6 0x195c32a82ed1046 0x18cc33086fb07e6) (w 0xe8c32f84b5095a 0x1bee003873e85db 0xa4c26481bf04be 0x16c42f78201055a)))) (q (q (q (w 0x484091811d0ba6 0xfec39fc1170cb6 0xe8c1f9865707b2 0x208e33386550aa2) (w 0x2182269c3d909a5 0x218627285550aa2 0x195c1b582b10ba5 0x126424e866710c2)) (q (w 0xbb41d1865b0ca6 0x139438848618cc6 0x1554269471190c2 0x952269c6670ab2) (w 0xed41b788fd08c2 0x196c32984d30cae 0x208c33182ed0746 0x134c388866489a7))) (q (q (w 0x15642a883a30cce 0x1362269c6550cc6 0x134a1c6c38d0706 0x13d2269c2ed05b2) (w 0x1c4639f85510746 0x195426983f30cae 0x18cc03687b289a7 0x1ece1f986570962)) (q (w 0x174c0f880d9010d 0x45c09181210b62 0x195c3d987e307f6 0x12c4319855107e6) (w 0x158c26986610746 0x195c091885c8f67 0xb4c38185b1076a 0x1954181848900da)))))) (q (q (q (q (q (w 0x158419a833b0cce 0x12c432e86330f66 0x194c2698661095e 0x7542a883a30cb6) (w 0x1a40ee42ed85da 0x12262a8884a80d3 0xfe2269c1a304fd 0x1ece2a883a30fc6)) (q (w 0xedc2e982d90fdd 0xbb41d183f301ee 0x1eca3f1c6530cb6 0x1f8c32b82ed067e) (w 0x1f8e212838c8f67 0x19523f7c83f0c9d 0x7ac0ed47b38f66 0x15441d1885e9047))) (q (q (w 0x16c41aa8657067e 0x12b4330884b86b2 0x1ecc32f82ed10bf 0x1ece1c1837485db) (w 0x1094430c9190cc5 0xbb416a85590746 0x124c3fa87ba90db 0x197432f81a510da)) (q (w 0x1bc33084af095a 0x5f40ef47f58caa 0x212c3fa486d8ff2 0x19523fac06f0672) (w 0x195c17683270e22 0x77a388c7f507e6 0x694224c4970892 0x1c4433084ad0cbe)))) (q (q (q (w 0x1fd42b0832705be 0xc17681d50ca6 0x111c43942df80de 0x12cc330865d03be) (w 0xc1c027865f095a 0x1bc16f8323060a 0x1cfc27a42df85da 0xce41f986550cae)) (q (w 0xc1632f83070aa2 0xc8e33189190ca9 0x15642bd84f5884a 0xc14199865f05aa) (w 0x12c433082ed0cba 0xb7c31984b5096e 0x14ec19143058746 0xb542ac83a3060a))) (q (q (w 0xb7c31984b50cbe 0x1f8c430430585da 0xbb416a85590746 0x14ec430457b8cba) (w 0xd3416986550af6 0x12c432f8661060a 0xb7c31984b5096e 0x15641d1865b0ca6)) (q (w 0xb7e17682d503aa 0xb542ac83a31231 0x14ec331830585da 0x12743fd457b8caa) (w 0x12dc3308633069a 0x1312388c65d095e 0x16441a6849d0886 0xb5447283228b23))))) (q (q (q (q (w 0x13d616a84f48647 0x13cc226816d0021 0x246433185f30a36 0x196c1f98655083e) (w 0xb3416a85590746 0xb7c17682dd0eaa 0xc8c25084f50ac6 0x12c431983030ab2)) (q (w 0xe8c38885910cc2 0x77a16fc2ed0af6 0xc1432a4323890e 0xcfc39f43058cc6) (w 0xf642a8848907f6 0x12bc33086670746 0x195418287e30cba 0x194c32d81d505a6))) (q (q (w 0xc8a244c57b05be 0x20143c3832f0056 0xfcc1b7835510fa 0x18cc257866105da) (w 0xc143f1865d096e 0x75416f82d30af6 0x195a16fc6530cb6 0x77a16fc2df0912)) (q (w 0x442182c1dd0fce 0x16c2d880e10236 0xfa419c834f0bde 0xc4c42383c107e6) (w 0xe2c37882d3063a 0x7542ae865b0ca6 0x12b433084b50c66 0xb7c32f84b30cba)))) (q (q (q (w 0x4e447743238caa 0xb3420f83c507e6 0x19840ea865b0ca6 0xc8c16f865f095a) (w 0xc8e0d681d883ab 0x111c0ec81b50fad 0x7540f984cb0992 0x198425a863305da)) (q (w 0x197c259865d095a 0x217c32f41d585be 0x11841dc42ed85be 0x198432e82ed03aa) (w 0x12d425684b30c66 0xdba0eac2df0cbe 0x77216fc3b511fa 0x5b422642ed83ea))) (q (q (w 0xc461888308869f 0x10521dcc65b0df5 0x7dc45043c186ae 0x122610e827c883f) (w 0x412250c8a506d5 0xa4c1dc44f581de 0x2a427a451b852a 0x63417b803889eb)) (q (w 0x6140be40398112 0xbde0b681d8831b 0x15ee14582890771 0x164613f809b04f5) (w 0x162125c5070495 0x18ce0818105037a 0x1bee32f82d90cc5 0xee2388c0e30535))))))) (q (q (q (q (q (q (w 0x1f8e12c873f84be 0x114a3f3c0e10221 0x7ac17747e98fd2 0x8b410f47f582a6) (w 0xcea116c4e109b2 0x68447643118622 0x212e230818c8ff7 0x77a306c4e50c19)) (q (w 0x131a42fc147028a 0x6140bd4861836a 0x123a437c44b08a6 0x1142438c497123e) (w 0xc5c1b3487985e6 0x220e20e84409103 0x96011802508a5 0xd4c43982eb0675))) (q (q (w 0x21ce230844c86a7 0x105c442c3e701ed 0xb6e16d8878910f 0x1e1a43cc3130611) (w 0x11ac262489385d6 0x124418a8496912f 0x215e2b388569143 0xe721c6c38d0be5)) (q (w 0x8fa455c0c10a1e 0x37c2ff48b1816e 0x127c24848b78cf2 0x234e3a68660917f) (w 0x235643188290bb1 0x21446bc50f0ca9 0x20a42f448d591aa 0xd242ed48d591aa)))) (q (q (q (w 0xa8c25888d50cae 0x42c08b826311a6 0x1de40ed80f30076 0x3740268149004a) (w 0x6fc24b82fb04fe 0x11bc24881bb0382 0xb4c1c48621117e 0x89c3e1819d1142)) (q (w 0x136c04f8737104a 0xe3429184350576 0xb242f9403b89b2 0xa8c16b403b8076) (w 0x34003858e8293 0x79c00342d78d96 0x6cc0d6438d83da 0x4e43ab48d583b2))) (q (q (w 0xa7421186570fc6 0x1842211c24f0542 0x236e339800d000e 0x186600680070c31) (w 0x76246fc4e50af1 0x340038147028a 0xa841dc48e182be 0x76402288ba91d3)) (q (w 0x194c0cb88bb83b6 0xf643bd48f78542 0x14f432a86670cc6 0x155c06e88f70b22) (w 0x203247bc2a1032e 0x199c331865507ca 0x17bc47b827f0a7a 0xab409582a10846))))) (q (q (q (q (w 0x155c474828b032e 0x108e12f8259049e 0x108e21182a30b5d 0x16be150829d0c9d) (w 0x16ba406c01111b5 0x23a2211c24f0846 0x97c12c824f03ce 0xa8c2ca44238846)) (q (w 0x9e429e82228b2b 0x108c2ca48f784fe 0x164445d4423849e 0x238600888e091f3) (w 0x65c47cc8f904fd 0x13561b684d491fb 0x24062ad85531001 0x9e2482c1eb1175))) (q (q (w 0x1c9a485c1d90482 0x1f5a393c4db0e4a 0x243626384cb0632 0x9ea487c42508a5) (w 0x60c0ec4915845e 0x155c3bd4917830e 0x247e1c28374923b 0x24860cb87f704fd)) (q (w 0x1812491c2271229 0x912492c3d907b6 0xec42ec4927828a 0x28c26549298d5e) (w 0x236c14c83b89257 0x19bc1ed85f091b7 0xee414c8672925b 0x166c10542998022)))) (q (q (q (w 0xc6c085420b8aee 0x1a18dc3e9082a 0x12222bbc25b04c2 0xf9435844898a7a) (w 0xfec492c9250bea 0x172c27285c6925f 0x156c2a985169263 0x10fe1d8843e9267)) (q (w 0x53e209814f07e1 0x24d615084230ba5 0x226a49bc2a10ea9 0xc7c02c4939868e) (w 0x17ae1d585ea863f 0x125a49dc5611245 0x138c454493d8346 0xa2448b88e09153))) (q (q (w 0xb241f8493f8516 0x24943db4941858e 0x25064a0881c8f6f 0x19824a1c2a10cad) (w 0x154c42649458542 0x25261ef8654928f 0x13724a5c41b08f9 0x2536244853d013a)) (q (w 0x146420d84550899 0x154c396865d08fa 0x126c2ae855b0aae 0x68c0e8865f075e) (w 0x199449a8923031e 0x16540f9894504b6 0xf4c1d1841288fb 0x18d432b87d10a2e)))))) (q (q (q (q (q (w 0x14f432f866309ca 0x154c23e85610a7e 0x199449a855b0aae 0x25140f885b104b6) (w 0x47c333859503e6 0x24d42ca81f10b62 0x11f614482ad0542 0x18d60ec81a31219)) (q (w 0x68c32f89490c7d 0x17bc1418553122e 0x62c31a8945051a 0xab4145857b0306) (w 0xa8433382a10b2a 0x79c0f688e8926b 0x11f62ca847d126a 0x9449ac17703b9))) (q (q (w 0x14f4215844c9293 0xd8c169494f8a7e 0x9c0ee435d86ba 0x14ec21449518042) (w 0x22fa4a9c4950926 0x6ec0ec49558336 0x11c0d64957836a 0x60c0a9891703ba)) (q (w 0x28c4794959830e 0x131a4adc2c90582 0x14e4459495d88c2 0x11a6234844c9167) (w 0x83e26d820f0075 0x118e24e846305a5 0xfcc1ab806d0671 0x1e1c189882c92bf)))) (q (q (q (w 0x1bba4b0c56110fa 0x1df63be86c10ada 0x258e33e83af0ba9 0x259633283af0ba5) (w 0x259e0ad81bf05dd 0x25a61d483af0bb5 0x25a42f383ab0d7d 0x25b61ed88b292d7)) (q (w 0x25be35c83ab0bc1 0x25c62f283ab0d79 0xbba023c04703b1 0x6cc0df81d902ea) (w 0x694397497382a6 0x11e02381dc834b 0x1cbe163836b0e89 0x77201dc53b0075))) (q (q (w 0xd4a3a2c189030a 0x11b44864353858e 0xd2608c834892eb 0x15dc00680110b41) (w 0x25de130825b0d8a 0x91c47081971215 0xf0c291490b849a 0xb2c21c82d1086a)) (q (w 0x7f40fc83b885a3 0xa1406f826c8787 0x1c8625a872092f3 0x16ba215c2bd0855) (w 0x10dc254497b88fa 0x239629d88e48953 0x1f8a478c53f11e1 0xae440147e3849e))))) (q (q (q (q (w 0x1c3e29e870e9007 0x1f0a27ac28f09e9 0x15943b247c38022 0x18fe2b3863e8ecb) (w 0x13e214cc29911b5 0x141c48c44f98596 0x22be08c88ae91b7 0x118a41cc5611071)) (q (w 0x1e744244463886e 0x22f62b288bc9093 0x204a3e8c52f0fa1 0x143c3e348138a7e) (w 0x25d60a989749233 0x150a4bec565105d 0x12b41a1497f8ace 0x260e2b683fe9303))) (q (q (w 0x31a3f4c5030fd1 0x1f0a062c0c5000a 0x14ac44640c782be 0x1c6614e87188f87) (w 0x2532446c2a10c45 0x15ac3e8421d843a 0x1fd60ad87f48fa3 0x25f23fdc00b0ff5)) (q (w 0x4bc03f494d8a4e 0x25f6294898080ff 0x12f225cc5050971 0x141c46144bd8aa2) (w 0x2036339880c9187 0x13ee39284fb09b5 0x260601584470319 0x10d40df88e10f31)))) (q (q (q (w 0x6b24c2c4cb0992 0x261e0ec8047036a 0x238241cc83909b5 0x262e1268989848e) (w 0x1d924c6c2c70fad 0xf6448e498f850a 0x6d412882ee923b 0x5d43d481db02b6)) (q (w 0x91c3cc47a983ba 0x10dc2634991849a 0xca42294993886a 0x86c264842b132b) (w 0x764122819b036a 0x1ffc263499782ea 0x6cc3a787f49333 0x5a4177499b837e))) (q (q (w 0xb643eb499d82ea 0x11c218cc3190812 0x274270498d931a 0x2686245842a933f) (w 0x11ce22688eb08e5 0x1bba475c8030829 0x6a24d1c6db08ae 0x123e248848f009e)) (q (w 0x12aa4d2c36d07a1 0x1baa255c4911142 0x217a22bc6d708ae 0xe34006885f8022) (w 0x22860f381ed02be 0xe3400680110b01 0x1b0c12381ed03ce 0x34008859c871b)))))))) (q (q (q (q (q (q (q (w 0x9444d3c6cd000e 0x26a60c381e7048e 0x26ae35e824b0d41 0x762204c4090ac5) (w 0x212e0cb87c51096 0x23da4d6c3b11265 0x140ac8197120a 0x11542c649058012)) (q (w 0x264c153890a8b1b 0x261c4cc49af83e6 0x154c128867d0486 0x17541d581f30ab6) (w 0x762061c29d0186 0x264c4c582430336 0x26bc061899983e6 0x2544d7866f012a))) (q (q (w 0x26644c340c3853a 0x1f5a4ccc1f30992 0x90c4cc49b1862a 0x2544d780c306aa) (w 0x199c40586648187 0x1224474866304b6 0x1154153818b1096 0x7cc2ad85530996)) (q (w 0xd5409c85af0542 0x30c04a81f312a2 0x108c1ac813c9333 0x10fc33249af9332) (w 0x198c12d86671367 0x62c425848911d2 0x132c21185d3054e 0xa844cc8657135e)))) (q (q (q (w 0x16bc04a81f312a2 0x96c4d9484b8186 0x2434333818b11d2 0x195c331853f032e) (w 0x122413e82790ba6 0x212c146812b0266 0xa840f980c30b5e 0x266a04bc097012a)) (q (w 0xab44bd898b04a2 0x1842061c1f31326 0x90c0ec8047032e 0x25444c9829d1316) (w 0x90e061809703e6 0x90c2d7879f0ea9 0xa840f98951012e 0x62c31a40978186))) (q (q (w 0x16bc0f9815302d6 0x11544b2851882d7 0x156c2a986350487 0x264c48285770cca) (w 0x5ac2bd842303e6 0xbba244c2a10b5e 0x24340f98993131a 0x8c0ed81a303e6)) (q (w 0x24142bb848902ee 0x5ac2bd81f31326 0x4f20b5c2a10b5e 0x132a244c35906aa) (w 0x156c2a984890486 0x96c33284230186 0x24dc0f989930022 0x16bc0cb816b0342))))) (q (q (q (q (w 0x163432b42438542 0x19941218133121a 0x156c2a9801104b6 0x174c06181f31326) (w 0x24dc0cb82a10846 0x90e0b585af0342 0x16bc0cb81f30f95 0x89c13c42438486)) (q (w 0x16bc005804511ee 0x19541ec85ea8b1b 0x45c09986570cce 0xa8421185d30186) (w 0x20443e289b08bd7 0x13244c0818d08c2 0x1b4244813d0996 0x7640ed85eb03e6))) (q (q (w 0x108c06181f30486 0x6142bd424382d6 0x1ec49b84cb0b22 0x5ac06182a100ca) (w 0x68c0ed81d90a7e 0x1960f985af0486 0x15ec0c283190995 0x16343fd81a50e62)) (q (w 0x76429f82a1008a 0x19409e81f303b6 0x16bc12181a30bd6 0x15ea032c4230186) (w 0x24dc2c884890f4a 0x68c0ec85eb00ca 0x108c0b582430a7e 0x30c15081f30b5e)))) (q (q (q (w 0x714144898480cb 0x1584416416b83e6 0xb04163849f0afa 0x944238842f1316) (w 0x7cc4c984c902d6 0x12fc0ba817302d2 0x163c48e874a82d7 0x12243a480ef0c3a)) (q (w 0x11413d853d06aa 0x242c211824101ba 0x132c0b980c3053a 0x264c128899d02d6) (w 0x7cc03281d903b6 0xa2c14488e082d7 0x7640b4816b034b 0x5a603281f31326))) (q (q (w 0x264c0b481971315 0x20b20b4c06503e6 0x4f426583f3085e 0x5ae211806d0912) (w 0x19ec26f883906e1 0x4c33f84e309ca 0xec403786110a2e 0x10840b581330cde)) (q (w 0x1fd433e849f0946 0x94412085d50f52 0x5cc0ba84231316 0x264c14e855b0aa6) (w 0x5a403280c303e6 0x265c0da87f48187 0x18440f989931316 0x7740ec829d00e2)))))) (q (q (q (q (q (w 0x19404b81f3008e 0x19412880c302d2 0x25e151879880cb 0x30e03282510b29) (w 0x5a603282470b29 0x1940fc81fd012d 0x120c263409782d2 0x5ae1ef876482d3)) (q (w 0x2324121c2a31321 0xc6603285950f1e 0x90e03282430b29 0x158413d854b0291) (w 0x41c1ef87af0822 0x6d4251864d07e2 0x17b405180e10992 0x56c2a981331212))) (q (q (w 0xdc6151863b0c72 0x154c271c7ff0995 0x14f413d457d8ab6 0x15f22f5c1490b1b) (w 0xdc431e83b10e1a 0x192c15381170aa6 0x1e3c21182a30ba2 0xc6404b80c300ca)) (q (w 0x86439340658486 0x30e151864c812f 0x67420d87c90c89 0x14f413d8727031e) (w 0x1f1a0a4c6490292 0x108c2e8855b0aa6 0xc661ef854a8487 0x192a1b8c63b01c2)))) (q (q (q (w 0x90e2ca82510486 0x15f6156828b1321 0x6c427285eb0c91 0x9444c882a50c96) (w 0x13940a4457d8afa 0x9444c882a70c96 0x191c06182430afa 0x15742ab878f0b2a)) (q (w 0x23f44c540c380ca 0x22820a4c2ab054e 0x90e156827b03a6 0x52412182a50349) (w 0x14f404b82bd0866 0x93412882470432 0x90e219898a8293 0x1b3436584e50da1))) (q (q (w 0x1d2c27282d68afb 0x1c00680110b3a 0x15c0e145eb8afa 0xafc1858057894a) (w 0x110422d8459029a 0x5840ba86d9083a 0x164429f81d90dc2 0x6bc2ae855b0b3a)) (q (w 0x1a6431686e7032e 0xa2c0f3890a8387 0x3c00588ba883b 0x794018817e88b3) (w 0xafc1d985188063 0x13b42758031029a 0x1bac22b85c70bca 0x154c37286950c52))))) (q (q (q (q (w 0x70a018c4310ab6 0xc427284e709d2 0xfcc47180570616 0x7640b0817302ea) (w 0x6bc218842300ca 0x1164156813b0266 0xa2c0cb857d083a 0x9340a485eb03ce)) (q (w 0xc6061824704a2 0x1b6c47188830dc5 0x7640b081751346 0x1bb42ae855b07e6) (w 0x79c0cb80310dd2 0x94412380650bd6 0xc60618149049a 0xf141f989610821))) (q (q (w 0xb1c16682c30696 0x5d4471856300ae 0x4ec03883f303b2 0xab40ed84590266) (w 0x79c1458197083a 0x944211806502b6 0x200436140578186 0x5262ad85530d92)) (q (w 0x16742c089010b2d 0x5fe003800d0022 0x1940bf81490d99 0xc41268251048e) (w 0x440a5403180ae 0x5262198007001a 0xc40bfc17508e5 0x52412880c300ca)))) (q (q (q (w 0xc6123824d00ae 0x51202bc20d018d 0x139437240c38022 0xf7c35741c38dd2) (w 0xa842f741e58c06 0x154c31b83fc8767 0x16c41a3847d022e 0x250c0978065128a)) (q (w 0x16bc23e83b30266 0xa8432a43b38542 0x10761d983df0823 0x164413f804d01e5) (w 0x3843bd866288af 0x10741d985570542 0xece2d784110a7a 0x104648d82b70669))) (q (q (w 0x23e21d9c3b30ef1 0x174a22cc53f0346 0xd1c2d881350756 0x154c15083fb07fa) (w 0x25142d7847d022e 0xecc4a1841d00ca 0xae416188128767 0xf7c31f441d857a)) (q (w 0x129610c858c88b7 0x9e2273c12f0559 0xfea274c28d01de 0x14fc24844eb92d6) (w 0x18461d7824a8ab7 0x22f2314c98d1219 0xebc289462d875e 0xf3445485468a27))))))) (q (q (q (q (q (q (w 0x18e60fe88068c6f 0xfea31dc1ed05ed 0x68c31d463d8752 0x98412d81488d2b) (w 0x1c3623088948d33 0x177400680110b9d 0x16822e7c5dd000e 0x1b14008800d000e)) (q (w 0x16460cb85908b43 0x1cc60088007028d 0x9343a5c14909f5 0xa74137475584a2) (w 0x12dc25a86d284df 0x1e363c680408f33 0x1c643d2c0df0be9 0xa7439047a98222))) (q (q (w 0x204e23088f49003 0x8e23d2c0ed0f49 0x20e614f850d02ce 0x8ea425c99311c1) (w 0x197a441c2070a12 0x213244ac64f0326 0x213635e85e50ada 0x3400880070c39)) (q (w 0xa7428482389153 0x22f607085f08473 0x174a474c0b50ba9 0x16ea480c0c1016a) (w 0x72a482c11f0242 0x3400a4909853a 0x22a635a88a89217 0x3400880070b01)))) (q (q (q (w 0x4416b491b8d86 0x17c0b387a085af 0x17c402f87e68f43 0x24de1d782b0923b) (w 0x157a484c05f1211 0x48c38c494380ca 0x64c484494580be 0x1b7c2e38909896a)) (q (w 0x262e1ac84ca930b 0x8f242bc29d10ad 0xa74136498d8182 0x265e0ce84a484db) (w 0xb24ccc1670f81 0x45c089402d85aa 0x268e29586c09337 0x1a824d7c79b021d))) (q (q (w 0xa742af49a39346 0x13bc2bf859e9363 0xda0a0c2250282 0x148a01bc2f100f2) (w 0x1b4a03cc439086a 0x734390865f02ce 0xbc62b086fa844b 0x762277c1f10559)) (q (w 0x21222bfc27b0482 0x167e15e82bb058a 0x255a37dc1f70559 0x17c088472182ea) (w 0x26d602d87189367 0xf861f183e10b15 0x82e27284ed0415 0x11ca276c4b50abd))))) (q (q (q (q (w 0x21024dbc44d0e8a 0x12b442b49b985f6 0x26f603781da9377 0x2082182c0710609) (w 0x5b423449bf853a 0x24324e0c42508d3 0x13224e1c95d036a 0x14b44d849c586ca)) (q (w 0x12741818494938f 0xfcc1ab84169393 0x12861f984a11397 0x105c20983e706b9) (w 0x13843928374939b 0x273e3e2890c89c3 0x20ea4e8c81f0145 0x159c49c49d386aa))) (q (q (w 0x2f605e85729273 0x25e24eac34b06d5 0x157a4bcc52d053a 0xccc22949d78e3a) (w 0xdac20949d983ba 0x636011818c93b7 0x104a495c46b1255 0x42a4eec8ef076a)) (q (w 0xedc1ae49df871e 0xce24f0c413082a 0xd22173c2e71102 0x1c32440c0df053a) (w 0xc74169470d884a 0x13324f1c4c90f5e 0xa7447f40398072 0x18ae29d862a91ff)))) (q (q (q (w 0x9aa427c901109d 0x2796103826b853a 0x2f24f3c2011315 0x22941b740b98172) (w 0x98c48040bd9396 0x1d0e1f9874293d3 0xfa407b836f082d 0xfa41b749eb87ce)) (q (w 0x87a4f6c415082e 0xd9431749ef813e 0x27c609d83c08c5f 0x132a4f1c38b13c5) (w 0x3b431b49f386aa 0x3b43a8852d07b2 0x125231bc52d053a 0xc8a3a8c1b10376))) (q (q (w 0xa743804323808e 0x278609b89e093eb 0x27de1f380a313d9 0x1c5638a87a70da5) (w 0x1e9e294852b0d51 0x1baa4fcc5270d59 0x1aba4fdc5010a0e 0x19524fec6ef0b4a)) (q (w 0x17c44649ff8b4a 0x280e3db83fa9403 0x249a502c74d0cc5 0x57c0088007001a) (w 0x1c40ef405780ae 0x6fc0da827e924f 0x282625a88c2940f 0xe82505c4b90dc1)))))) (q (q (q (q (q (w 0x16e2157c2af0566 0x1c449a4a0d80be 0x283e3a68654926b 0xdb4508c3a31155) (w 0x27e629589f89427 0x257242ac50f10a9 0x181250ac1bf036e 0x1ac250bc6b108f2)) (q (w 0x44a50cc6ed0a62 0x11e43504a1b80be 0x3842d44a1d8bee 0x288625686aa943f) (w 0x199a511c05b1119 0x28344464a17942e 0x289e23c85fe944b 0x11e4446805f0b51))) (q (q (w 0xfea515ca251453 0x1045158a2d8eba 0x1aba515c7b70efa 0x180a517c1170c7a) (w 0x28bc08b84790c7a 0x28b409587b70efa 0x1df409581170f6e 0xa843334a2d84c6)) (q (w 0x93c51643b38766 0x27e64fc8a18945f 0x4ac5178a1d0cad 0x15843b94a19822e) (w 0x28661278a188ee7 0x1ae250ec3a90d5d 0x159c35d4a2f9412 0x143c285865c9463)))) (q (q (q (w 0x11b40ff84ca8a17 0x7a40ed41ff86b2 0x1aaa236c19703d3 0x21743564a338962) (w 0x57c0068730946b 0x28de1cb83cc8e63 0x28e6008800d01e5 0x14c629885350dbd)) (q (w 0x1d9a3f8c4b70fe1 0xdec18680610172 0xb8c1e683cf0fce 0xf6c08783fd07f6) (w 0x289c330406181c2 0x94c12480568173 0xfec51b810e80af 0x43c1e3839c944f))) (q (q (w 0x1e743654a3787f6 0x28ee29a86b88f3b 0x158413d87730355 0xb5e36582d6947b) (w 0x282e3758a0b0db1 0x28fe37483d90d55 0x29062e583d90b71 0x3ca503c561140d)) (q (w 0x3843554a43808a 0xa3c46c4a458bfe 0x1cc414048d98ac2 0x14ac0304a47818e) (w 0x1cc451c82809493 0x14e45134a4b8ac2 0x143c4334a2781da 0x19fc52485f0949b))))) (q (q (q (w 0x183c33486710cda 0x1e8c3374a498c9e 0x1e8c3504a4f8d42 0x15642aa84d494a3) (w 0x28345208a2694a7 0xea442e4a5580be 0xc9619284c894af 0x157a52cc52d0d61)) (q (w 0xcb42294a5b8e26 0x297e060865494bb 0x29862dc852b0b95 0x112a073c0e70fbd) (w 0x199a531c2bd056e 0xc341e74a658b4a 0x180a186c3d707fa 0x14bc3564a6788f2))) (q (w 0x241a298c5310d52 0xea42d249078ac2 0x29ae4fc855e94d3 0x27ec2af4a6d93f6) (w 0x292e0638a4a94df 0x242e00380111215 0x29c6001800501f1 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(18,127008760782983),(22,6124994650490130194503),(23,16617134987543404260205553924482146314),(24,1013412732776996910),(25,873791246241448070),(27,941344690694856838),(28,596758433233548811791408177292),(29,9187577560622870315190),(32,11677450286),(35,96768768655499),(36,70730646949643193291464904),(37,1053937981860438171),(43,8412557571358731739286),(46,8634076144924318335177),(48,1427413767118334865396495433193473349467242525),(50,1974335),(52,792729752825897095),(60,16711983320),(63,8117508747569197695121),(66,563003285842771994),(75,9224489063168194601143),(81,8892357587952331268290),(82,1094477526070509718),(87,98414210039863),(92,8855256896282190110752),(94,616563056637872149712663191697),(97,564559297457987292910505246854),(98,12215058583),(99,1026919683100868776),(115,16617195854582279560451134473835200518),(122,12483526811),(123,1026944424327389378),(131,8301953677456122576942),(134,136904701657289),(147,131956429144110),(160,36272091640008663909163026),(162,873790146729820294),(163,873792345753075846),(164,124806650757288),(165,124804368777350),(166,14905419600110310195234),(167,8302034751048058667164),(168,873793445264703622),(175,107214464712872),(180,8892389116999019921579),(181,4612231017210325729309),(183,549489738181656635),(184,1013431976244936864),(189,819750800968704134),(190,1035927981128999046),(191,74962256293718160435437736),(198,1049465169229701263),(200,2170465435547780508135207559380998),(207,100067437764751),(210,8412566580757278351528),(212,837765199746654346),(213,1053937981860438154),(214,1053944578930204810),(225,1090003059340124272),(234,119309226336310),(242,1116978477884440669),(244,788225053955334286),(255,136905372278929),(261,2535600817310809674953263623241762),(263,75567051303474946289451189),(266,100063947743286),(270,1099011912359174291),(271,837769598330101906),(272,1089973376620331187),(273,1089971177462849682),(274,4746653354682745509547569660157966),(278,75566829861463123251609746),(284,63225878470694),(289,1022417732539637932),(293,63228026224662),(298,8671005664617535480002),(299,517964540789874717),(309,549472143847866410),(310,549472143847866394),(311,549472143847800858),(332,6863008549519725232191),(333,4612167936026263920666),(343,7919394838),(344,63228026224665),(346,194621209395299),(351,14942313105852063088706),(360,136904567423128),(363,1089970077414260850),(364,16309379294),(365,127008157278374),(367,616566986015765833424005963970),(371,72543814318143399229784206),(374,1085463728604979342),(375,74962293209726508034556072),(376,1130503569679401014),(379,1040428282691272873),(380,1085494518286459016),(384,596757225045801650684908077250),(386,8633913992245169700999),(388,128656552321162),(390,38690127670121315522838554),(392,8634076137227065344138),(396,563013181447053338),(397,68010268631032906560807060),(399,995390085313699978),(401,8633913992795529773222),(402,1085497267535306928),(416,1121528813870399686),(417,4612235522460697346110),(418,9187505493132019638466),(420,279253415413104665),(423,1044962122311000233),(425,1085496167956553870),(429,132506722107553),(430,8412728724089973784721),(431,819708464737247286),(437,8412728726838417309849),(439,9187505493132019597506),(440,783695062357098525),(441,16242082003),(442,14228807826),(443,16242073746),(454,1035928531488858214),(473,1491007),(476,819754099772031030),(480,1013431976714305681),(481,1085467577835462710),(496,123315045737123898500644930),(502,15034196124),(503,4722875442959757869073),(512,4169401060405654323217),(514,137454054777041),(515,137454054776993),(516,137454054678689),(520,1035949974650224842),(526,131957167513787),(527,95118494507153),(528,15705358563),(529,1253439),(531,8375353294700285845542),(532,16242229475),(533,16242262243),(535,136355079839911),(543,4612231017210728407065),(548,619041052557898095505270194318),(555,9224286370945775779996),(556,8670843516337842946223),(557,4612194984015260254237),(561,72846525446946367144100034),(563,1117024664621359281),(564,1121523315976298665),(566,842269349196734606),(567,75264635363109006095352008),(568,1117020816129196200),(569,9150666051479267508390),(572,50031470313501),(573,563012083009732682),(574,102816552321087),(576,8744810655310883152070),(580,1085482419967197336),(583,75566571647587284057178284),(592,68917073626653331433922705),(594,1094478076094898346),(595,131957302050988),(596,130307833176236),(597,9224453029973129003178),(604,576523981403512894),(606,2535603294400293739227754827317336),(617,9224430486133851676826),(618,4501537042520552988722),(624,1126033512673460370),(625,72845455270019982232043608),(627,103365905457297),(628,842270998262947987),(629,74961665642069549325713440),(630,4722915986902551609391),(631,103365838373009),(634,8117409665079062012051),(635,136355885498548),(636,1121529364297220297),(637,9224489063168194543794),(645,15436529783),(648,67103057365619721072017430),(649,544999334170386457),(653,851280396406726710),(664,16242262139),(674,38690238463189494776291388),(677,63228093358106),(685,1062978719843836074),(696,8892384613399460028624),(697,14351864145614343323654),(698,999913480042930315),(699,136904499888263),(700,38690238436167345779466269),(701,851283146125410358),(702,136355684065397),(703,75564800543959785655361706),(704,1035908187906162790),(705,1126034609567867050),(706,32437740740630),(707,4722929499351238410332),(708,9224430485583491883162),(709,15052993570294320398402),(710,1094478076094857386),(711,1089951383434608754),(712,9224218816400804126867),(713,4353697344013394558998),(714,12215238719),(715,1080944184179867760),(716,702641815480746012),(718,1116972981198831736),(719,137455598461123),(720,1053941280395296874),(721,16309272763),(722,563003285842886688),(726,53331012018201),(727,12483739711),(743,810742502202212376),(757,9150675030637351862389),(761,1126034063570518228),(771,4612231007314720849945),(772,4722929497701635416126),(774,4612231017210728341529),(776,544998782937538582),(778,4722915986902551945278),(780,8412526040113757700186),(782,1008886590141939808),(784,1126033512673812693),(785,34088551710734),(787,614091105900292577526392905928),(788,614091106010991057464523587752),(789,1094503917571096746),(790,68727597850649),(791,8892344075504718160017),(792,98967590600828),(793,544755278406032920444406988938),(794,72846340763301508094984358),(795,619043466609161212327413383227),(796,132506990682281),(797,127005338452137),(798,576527279267217440),(799,563012083009683516),(800,8412728729037172129949),(842,1058472918575866025),(844,16711966892),(888,1026942225639678146),(889,131956831797359),(890,4058562945784431853585),(891,409861654910861334),(892,1008908577555570715),(893,103365704155281),(894,64874877435929),(895,126456320278555),(896,4722915986902954598462),(897,74962256293719262832951494),(898,576527280542384183),(899,68916963049800270660255886),(900,1058448728514674830),(901,33249260347934903160397866),(902,75264598474127207283736750),(903,1094477525197996179),(904,4612167953619255418909),(905,15704998011),(906,131957100691567),(907,16644882551),(908,50031738748942),(909,1126002723327918234),(910,16644489335),(911,136354878374007),(912,1067480117562171565),(913,8965991420966902775942),(914,1126033512673747122),(915,1126036262593773746),(916,1085492868750647490),(917,4722911483303327227992),(918,563016481458937944),(919,596756016009306069164849627289),(920,1026919682631098536),(921,279253415614423054),(922,53330005139470),(923,102266796662930),(924,132506990739681),(925,1044962122311065775),(926,103914385932346),(927,819754099771908150),(928,8302034746649273958553),(929,132506252411040),(930,128104850071694),(931,12483256378),(932,707150362641645626),(933,75567014405448560801054888),(934,3691249690),(935,1040432131049119914),(936,1126029113016328365),(937,16644014199),(938,9224466512181621833900),(939,103365838479520),(940,12214829175),(941,1040432131183337622),(942,1117015865104736310),(943,136354475204704),(944,11543978108),(945,98967925784622),(946,563016481593065532),(947,14315123807345938333762),(948,1080962878494703727),(949,136351925067834),(950,1013429225385042039),(951,1126033512875180210),(952,137455262802098),(953,1004406083547447435),(954,1117015865104982112),(955,1094504467595583658),(956,2048225),(957,549502382632558618),(958,16644833409),(959,136355549806721),(960,132503769030816),(961,131951596937240),(962,8191291226312863252614),(963,126457260597382),(964,68917073707744515891708064),(965,131956831969391),(966,12483674158),(967,12483674175),(968,16644874359),(969,1040432130981970062),(970,15503745190),(971,1085491216999882918),(972,128658296397871),(973,123155772080155),(974,137454323122290),(975,102816149790859),(976,4058747597217511890961),(977,50031738937376),(978,10469466139),(979,15704498299),(980,702595630689943566),(981,1035930179346415643),(982,1126002723462226090),(983,132505715417264),(984,131957100232815),(985,14564352146),(986,1053965469784858720),(987,15033663581),(988,1126029113016426669),(989,131957301846188),(990,1080987070167130256),(991,4722929499351439794264),(992,531458844581478425),(993,68725584314397),(994,136351657074840),(995,576527280676700185),(996,37783433377478385054007338),(997,1085496164869308585),(998,1035927975893524519),(999,4722911483303528505369),(1000,4612231017211802509404),(1001,103916332482716),(1002,122059079401553),(1003,130307833036972),(1004,37783433147766762148962330),(1005,137451504312474),(1006,33249407921889691792883726),(1007,2028448957264014187361744988487686),(1008,36876480744838482845556778),(1009,11543978038),(1010,999913476620140679),(1011,409861653098897422),(1012,69823804902845402390650902),(1013,9150422825756194070571),(1014,4353895506245625176086),(1015,6863008500583537836054),(1016,3800308532600855977998),(1017,531458844581576729),(1018,9150670557827942441133),(1019,103915594293390),(1020,96218677321870),(1021,75566792792319196463841419),(1022,132506252443864),(1023,1049409090042642520),(1024,481917598943272974),(1025,1026942225639629000),(1026,74962293209726508034818248),(1027,132506990682288),(1028,702645114417455128),(1029,4722929499351439794280),(1030,837768498281513018),(1031,6862972492132048093294),(1032,132506252296390),(1033,75264524642109965081100456),(1034,12148146336),(1035,9150598492535645274264),(1036,9224466514380846350490),(1037,1126002722791047322),(1038,1013431976714641568),(1039,9187573055923462873301),(1040,4501415415640108785706),(1041,1085463729074946190),(1042,136905573990569),(1043,508960090112655377),(1044,34087008157721),(1045,1094498968359362743),(1046,1053964372555694278),(1047,4722915988552356315198),(1048,4612235522460495913022),(1049,517964540789874714),(1050,32437740740633),(1051,132506990731433),(1052,517970585956311087),(1053,1121528813870252208),(1054,32437740716054),(1055,50031738748950),(1056,50583642390587),(1057,1126002723126485146),(1058,9224471048769685119159),(1059,1121528814205984976),(1060,9224489063168194805970),(1061,8892141388229699272872),(1062,73148276912643758413807648),(1063,819738702984437810),(1064,531473139239411737),(1065,409861653098897430),(1066,450610),(1067,563014832191553595),(1068,409861654910861337),(1069,5906153527),(1070,4722929486155488100384),(1071,4624869764775942602002249773301894),(1072,1085495065357689003),(1073,4612217503663067455550),(1074,4501442453182267760666),(1075,4722929497701635285054),(1076,64875347238962),(1077,75264524655623515829674192),(1078,8486322025257252274310),(1079,8523413684433464967302),(1080,75566534713553545852207242),(1081,1121528813870399654),(1082,1085496168627699915),(1083,122059750981767),(1084,128657693171850),(1085,995362595576438813),(1086,8486502187386436911298),(1087,851282596369686674),(1088,32439284244505),(1089,517948045967941654),(1090,8412728729037776109725),(1091,564568668182836511250043895965),(1092,12617908257),(1093,6936768475624463106136),(1094,3691249678),(1095,8523413676186859257991),(1096,576527829895200823),(1097,128108541304966),(1098,8633913996085943459883),(1099,1121528814205796553),(1100,132505111208096),(1101,4722929486155488034848),(1102,9187573055923462799573),(1103,1085489020191482032),(1104,1026919682966675598),(1105,75264524655621866092437712),(1106,1013431975707648145),(1107,1053937981860438159),(1108,1008905284121591904),(1109,5906251831),(1110,78619242397722),(1111,50031940050969),(1112,4353710854812276670489),(1113,414381199000559645),(1114,4722897970854976249918),(1115,1080966175620202523),(1116,123709823844512),(1117,7158129430352400441490),(1118,837755298705260571),(1119,9224457533572756381866),(1120,4612231017211802476632),(1121,576523981604872254),(1122,4722897970854976012347),(1123,34086605496337),(1124,132503701921952),(1125,34087008149518),(1126,10402324512),(1127,1085496718383251629),(1128,517964540790063178),(1129,1080963973643501594),(1130,70729134154481968390389898),(1131,12214788186),(1132,9039909001651069100186),(1133,63228026224710),(1134,132503768924305),(1135,38690238458685343916318749),(1136,8412526042313250930856),(1137,15772401851),(1138,1094504467595583690),(1139,1818747),(1140,102264782405655),(1141,564568668182818492454092210336),(1142,75566792792319196128297106),(1143,596756016009306079611418329248),(1144,129205167038618),(1145,1085496168560591049),(1146,8560329705972183711912),(1147,56826413423925238221193362),(1148,75565021909394468820607146),(1149,75264561580636860640370904),(1150,75565021909394468820607149),(1151,549472143847800861),(1152,12215058455),(1153,75566792796825545340256426),(1154,123154966257689),(1155,8228090130622240235674),(1156,481917598943272977),(1157,8412526040113757683728),(1158,1085496168627437740),(1159,1094503917571063974),(1160,9224466514930870706330),(1161,563003285842886681),(1162,1126002723327983786),(1163,11745444009),(1164,576527280541982745),(1165,1035926881885814886),(1166,460560846078713109281314701329),(1167,14832787602),(1168,9224214306203972616334),(1169,137451504312490),(1170,10469777501),(1171,96218677297287),(1172,1116976276981891161),(1173,616566985757479882396976824496),(1174,8264979100320718872634),(1175,702631917124255776),(1176,1089950282781990928),(1177,66528238829631),(1178,127005405601927),(1179,66528171745305),(1180,4612194978517701885969),(1181,122608097337514),(1182,9224430507025579335855),(1183,8412566580757278351530),(1184,1013431975439237276),(1185,1085437887128715374),(1186,436899195593809937),(1187,4464548965583329427481),(1188,1040455770549117063),(1189,8375371309099063795754),(1190,563016481593212990),(1191,9261310487122358526118),(1192,96768768532615),(1193,1062978720112394410),(1194,9224457533572756398253),(1195,130303873360038),(1196,128655344132265),(1197,8892384612849704247497),(1198,1121528814205984944),(1199,123708615549073),(1200,621516630368206037592755945606),(1201,1116994972370542650),(1202,1116992773347287094),(1203,74962293182682366792278184),(1204,123155503849561),(1205,136354475475033),(1206,436899197137412125),(1207,1053965468308422745),(1208,1089994265327452249),(1209,614091105678746976315996758189),(1210,1121528814071316649),(1211,136904902541418),(1212,68723436568605),(1213,12215124031),(1214,563014832191529022),(1215,4612235521361185701980),(1216,128106460790951),(1217,544988887132012576),(1218,73148645811492583603830831),(1219,8744810635517526139046),(1220,8412539553112133042344),(1221,132506721845393),(1222,64875347238950),(1223,4612231017210392829981),(1224,100616992292910),(1225,16175112368),(1226,1040455772763635855),(1227,8966176069101918019757),(1228,4353895506245625176089),(1229,88514846965774),(1230,614091105974070521880817033383),(1231,9224466535820987424915),(1232,138004951490731),(1233,15033393248),(1234,549502382565310490),(1235,1116991675178483832),(1236,100617193644152),(1237,1089994261569142806),(1238,544999333096316953),(1239,8264843959344468066326),(1240,576527830432464955),(1241,279249017567920145),(1242,78621188775968),(1243,74962256293718159898493070),(1244,111606604980283),(1245,563014832191529019),(1246,96768768688267),(1247,549489186345279530),(1248,9187573052624927580329),(1249,75264524655624065786445995),(1250,1085497267669303441),(1251,576529479699906619),(1252,1126032413766033578),(1253,123709554950289),(1254,564568668182813981154997411985),(1255,74962293200720405204435096),(1256,616567590700032066023480500418),(1257,1121528813870391472),(1258,8412728726838752854169),(1259,9150404786069051392062),(1260,8523413698176957669542),(1261,564568668182832001053346758809),(1262,616566985757479887895810031776),(1263,66498926925102680015872140),(1264,68917073752787108832157841),(1265,72846193342493847952310448),(1266,4501523500931586908202),(1267,16175136913),(1268,16711598103),(1269,616563056637872164558351892637),(1270,616563056637872157411526312093),(1271,950361788171845811),(1272,123709958094993),(1273,132506722246832),(1274,4722915986902954598459),(1275,5050916747325275241643025536123037),(1276,1982587),(1277,16644980855),(1278,1116958684795830304),(1279,6715177846115918069792),(1280,30239724142609),(1281,8264843976939003379744),(1282,1089971173032460314),(1283,1067475719784079514),(1284,576523981403177007),(1285,74962330094207449487573054),(1286,79170877382671),(1287,100061598187546),(1288,14563295287),(1289,119304729878583),(1290,1121528813870096557),(1291,100066028126240),(1292,15033704601),(1293,279249017567887377),(1294,136345952141401),(1295,702640712814125072),(1296,131948845293658),(1297,9597018144),(1298,648567828055973920),(1299,38689205310399630901993504),(1300,5756032719375191892000),(1301,5030592233855759077546064716742688),(1302,1008906382894899297),(1303,70730425165324809264414767),(1304,1080987064529297504),(1305,131948845154351),(1306,73144735016180566809313312),(1307,316948316947814208183245996054),(1308,8412526040113757782171),(1309,1053965466362183771),(1310,70730388542092227409985708),(1311,131948912320605),(1312,79171347521552),(1313,85772310036623),(1314,131951865233435),(1315,75566276283484032883556506),(1316,3772978843606340345610912087269408),(1317,68916999808162835327156380),(1318,4722929493302313467959),(1319,1008908577555275808),(1320,1008859097048997920),(1321,522480786143404082),(1322,356565420519364793219835756559),(1323,4722929499350030311456),(1324,8255127611),(1325,8633913966403424993342),(1326,1040455773703463078),(1327,12214550551),(1328,9664684048),(1329,15571148995),(1330,6715051742027816812576),(1331,9150287688078612422688),(1332,563016480385097760),(1333,1089941486487584830),(1334,1117025757085679678),(1335,9150675002046693621822),(1336,12483518599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577935,get4 s2577935 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577935 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29ce37984250f61 0x1b0a53ac0ed0c9d 0x19b253bc4331026 0x296248ec5b3123a) (w 0x29a433e4a598a72 0x289a53cc67f0cda 0x1abc3778a7b87b2 0x1fae3f586e094fb)) (q (w 0x92a3a3ca590e8d 0x3bc30e4a7f8746 0x15844814a8181e2 0x25fe24d897e9507) (w 0x1e9c35885350dc5 0x1ba429586aa8f4f 0x2a1e1d48602950b 0x3400380110b31))) (q (q (w 0x1c00885968b33 0x6fc4864a89801a 0xf643544a8b898e 0x6cc2474a8d8dc6) (w 0x1cda547c5610922 0x158426c84db013e 0x13644f784da9523 0x47423c4a938ac2)) (q (w 0x2a5e0df84c6952b 0x14d407582ff07a1 0x21617d808485ff 0x1cc2192c3250f71) (w 0x141432e45358362 0x4742f84a998a12 0x2a76060823e9537 0x14be293852f0dc5)))) (q (q (q (w 0x9f4140828b0e61 0x10d429a4a9f8ac2 0x97c12c88f51506 0x2a86146812b055a) (w 0x522030c11d00c1 0x1c0bd4aa383f2 0x48c2d44aa588e6 0x4d41564aa7823a)) (q (w 0x2aae06384e09553 0x1584114823509b5 0x180c38886ae846b 0x136e33e86e10dde) (w 0x1c9c5488439018d 0x1ba2388c5610292 0x1c42548c56f0ad2 0x964156829504be))) (q (q (w 0x1d2e063874a955b 0x2abe2b0899304be 0x16823a5c5610e95 0x182612f87610c12) (w 0x16023b0c065024d 0x1c008800d11ea 0x17c43f3866c9563 0x12ac21b87309567)) (q (w 0x2ad62b08149151e 0x18c255bc11d0b09 0x1bb255cc80d0a5a 0x19ea299c5330a5a) (w 0x14ce299867f0a4e 0x2ac621b84c11561 0xab44c9828d1495 0x80412f82591192))))) (q (q (q (q (w 0x4ac1564abb826a 0x159c5264abd851a 0x2afe08d85f6949b 0x2abc4d385eb0a29) (w 0x132438e877d037e 0xd64131881508aa 0x253228ac1351316 0x444d3858f096a)) (q (w 0x18c400680070b42 0x28aa4c5c295155a 0x964153898b154e 0x10428a899304c6) (w 0x64c4df498b8b2a 0x262c35c866f0d42 0x165402082830e26 0x184355498b854a))) (q (q (w 0x189436386910bfe 0x98c4eb46258cc2 0x2ab638989bf9522 0x19bc35081931041) (w 0x262c3d88aad0d72 0x1c4c2ca80410506 0x12d44a689849043 0x18c440685a10e22)) (q (w 0x78410081f9134e 0x96409582ad04c6 0xfec1d48a7c8e23 0x98c08b877d14f2) (w 0x297c0894985855a 0x2a9c5248a55144e 0x19fc48485ca9317 0x8044c585690dc6)))) (q (q (q (w 0x1c443db898503c2 0x24260608ab68e23 0x96409587811151 0x289c3ec85f6944f) (w 0x1a84360819301da 0x10438886b90cde 0x1c4641087130b2a 0x16f42d580610b71)) (q (w 0xd1c2d485b10b6a 0x143c4dd45ab87fa 0x195c33786bb0d82 0x1c443d88aad0d72) (w 0x20c431845b58b2a 0x96428d82950a1e 0x145228dc7470b2a 0x28a435845158402))) (q (q (w 0x2a9c4c585690cce 0x10428d87b70b7b 0x160228ac5150b2a 0x4424b817b14ba) (w 0x10dc398800d000e 0x96414a8149151e 0x127c192451b8ac2 0x1f4a192c56103f2)) (q (w 0x10428a84b70a36 0x14562da83250b2a 0xc9428a82591151 0x2ac424743258b6a) (w 0x1df42af8149096e 0xab413181f90e3a 0x1042b082590256 0xc942da87470b2a)))))) (q (q (q (q (q (w 0x261410085bc8a2b 0x10419285150f6e 0x7e444445158b2a 0x30412c88a9107e) (w 0x145432b866f0d42 0x48c5124325864a 0x2a9228ac6550b72 0x47405c451b8292)) (q (w 0x16f614a8ab48b03 0x1c463bf874713ad 0x6ec41987770dc9 0x146c1ec80ed0362) (w 0x28cc35d86790d92 0x1c4425886f30ed2 0x4ac2de82ad04c6 0x16d42ca804104b2))) (q (q (w 0x16544df45b5864a 0x1b022dec747064a 0x195c35d86a1149a 0x16f619285950b7a) (w 0x19e433089090bfd 0x1042de84b10d76 0xc962da83250b2a 0x1a1c35280610bf1)) (q (w 0x292c2b4842d0c3e 0xa34145857b0c62 0x28f2030c7a70512 0x232415683c3015e) (w 0xc940308a2d04b2 0x98c38e85950082 0x16c409189fe885b 0x1c7443486670eba)))) (q (q (q (w 0x6c40fb827b0406 0x98c55e871d0c12 0xc94030856104b2 0x1ec454885950082) (w 0x2bc3f145b5885a 0x2a9c2d540af947a 0x189415680af03ee 0x98c38e87b7145a)) (q (w 0x10419280610b6a 0x10b42ca87a71522 0x27e4352874a80c3 0x1df4318855f0a56) (w 0x4ac13188c90e3a 0x232452540af84b2 0x28aa216ca1904b2 0x14522d5caa70b2a))) (q (q (w 0x14565538a170a56 0x165405782630b55 0x2a82057c3251576 0x98c2df85c10e96) (w 0x28022dac2590292 0xf0c46485b50246 0x10412c812b157a 0x29dc21645b58b2a)) (q (w 0x165402084b70b6a 0x16ac1928abb015e 0x2aec05784b70b6a 0x2be19285950082) (w 0x1a92216c595137e 0x27e4318874b0a56 0x1d3410a86668b57 0x7dc06e8a610246))))) (q (q (q (q (w 0x18421685ab11e2 0xc941318abd04b2 0x16d614586fa842b 0x96421685150b56) (w 0x16540208a1904c6 0x2a0a10ac325042a 0x146c0dd819d0eee 0x10b61468263157a)) (q (w 0x96421685810bfd 0x12c43798a330d92 0x10403080af042a 0xd0a030c3250b2a) (w 0x22a446486bb0962 0x143c50c852b04b2 0x18432b86a10d82 0x97c2ca8041064a))) (q (q (w 0x9f43b980f280c3 0x1861278060815f 0x193a10ac7610081 0x28da192c6550a72) (w 0x44a216c3ab016a 0x5245554515941a 0x4430c451b8022 0x169c0fb85ce8b03)) (q (w 0x17322d5c1230242 0x2a222dec121023a 0x4bc37d46098d92 0x1abc076867c8c33) (w 0x160635285808c3f 0x2392312c5bf1215 0x1daa315c62b036a 0x16ca343c50114fa)))) (q (q (q (w 0x16e237dc11300be 0x286a30cc5810c32 0x176430c8711816a 0x1d2e1f286028c33) (w 0x1d865208827147d 0x18223b4c3ab0bd1 0x1bba3b9c1f70402 0x18643db474b8e96)) (q (w 0x714030896b07f6 0x1d4c216461987ea 0xfec30c83d90bd2 0x184123825112d6) (w 0x169a30cc3f5038a 0x1d4e088882900be 0x18623ecc94d0d59 0x9342d54619849a))) (q (q (w 0x186408b82ad048e 0x16ae1fa81c500c2 0x280a30cc4890991 0x20861fa8581052a) (w 0x2034413c0b5107d 0x208449782950b9e 0xfd40e2806112d6 0xb5c3db87649043)) (q (w 0x18c40a489a7012e 0x944410828d0516 0xa0c1fa8561048e 0x4842e748218b56) (w 0x20842de8293052a 0x16ac1fa81c500c2 0x208646585d88b57 0x20c62f488af0c09))))))) (q (q (q (q (q (q (w 0x169a275c7b709d5 0x16aa434c1230242 0xeac2ef45ab849a 0x242628086ae9113) (w 0xb5a497c50109b5 0xa8c2d54985929a 0xa8c38885c28b57 0xffc19f85109317)) (q (w 0x48412886868a23 0x4bc46e46878546 0x168c51a86ec937f 0x141c1d581210b56) (w 0xac435846878d0e 0xa8c2d5851093ff 0x1a1c05a83ab0242 0x1a9c42e86da8a23))) (q (q (w 0x1aac12586e48d0f 0x19fc07686b090bb 0x107e097841e9403 0x17c2dc80ed0b65) (w 0x1d52506c113021e 0xa8c5064755848e 0x18c44c289a6941b 0x13f427f86d6930b)) (q (w 0x141628286ea942f 0x19f437789790c05 0x19fc0c986e29433 0x285c28286d8944b) (w 0x1eee3dd84948a0b 0x30a0d3c1a7092d 0x30e006815f000e 0x19b2383c2b90e0d)))) (q (q (q (w 0x4bc082492d925a 0x289e232890c820b 0x25a514c15303fa 0x176204bc9970842) (w 0x9644854997928a 0xcf2485c1230b7e 0x1d2c1fd47078e0e 0x28ae151855e8e97)) (q (w 0x28b636d89790bf5 0x175420f89970b4d 0x93c12682470b9e 0x1d942f249978a22) (w 0x37c14d85e105b2 0x265c2e683e5050a 0x9442ea85e90bce 0xf9628885ab049e))) (q (q (w 0x1d962c2883f0be9 0x93c28882510bcd 0x168c4a685e4932f 0x178425a89970546) (w 0x17a42d583e511c6 0x202c2f243e58a22 0x16ae0c4844c8a23 0x202e16b85270c61)) (q (w 0xf922ccc5f90b31 0xeac2f143e5849e 0x265e1d585d48bf3 0xfbe2e583ef0dd1) (w 0x28d62b184d70049 0x28de0fc8a970559 0x19fc33d843f0cf9 0x1e0221fc29d0baa))))) (q (q (q (q (w 0x17ac4d64781852a 0xda51fc5cf134e 0x7ec3b9401f803e 0x1dce165895a806f) (w 0x27c2422c53d1089 0xb0c12a495b87e6 0xd26150834884ab 0x2632397c2c10e5d)) (q (w 0x14043e3498d8a1e 0xbbe4c982ee8f8f 0x1f02018c2a30061 0x50c10549f18a06) (w 0x1ea614e87a88417 0x24aa094c1290941 0xa7c3f844a18592 0x145e2b685168fe3))) (q (q (w 0x27aa112c29d0449 0xa7c11f492b87e6 0x1f7625a87dc93d7 0x1cba1a1c5270685) (w 0xa844c6472f8596 0x220e14e8882931b 0x1282105c4310415 0x155425e42c18582)) (q (w 0x8963cc82248863 0x214a250c99313c5 0x15a431b44bd823a 0x9ec21b80c68c6f) (w 0x1cc2248c7ad0922 0x38c43247ad836a 0x1754496894690a7 0x21961fa829d0cfa)))) (q (q (q (w 0x13b24a3c9b11019 0x20342d089e3853a 0x292628089a69483 0x1af2526c49b0d71) (w 0x176a517c3e5145e 0x15e42fb812b0562 0x28bc471866f0d42 0xf9436086bd09ca)) (q (w 0x28bc127896a945f 0x28be1f282a30d7e 0x29562d487110b99 0x29762e487110bcd) (w 0x29862e387110bc9 0x29de27289ff0bd1 0x262e25a898b0bc1 0x1a9c36d83190bf5))) (q (q (w 0x15e42f443198f56 0x2d447485cd0bb2 0x29dc4c588e3141a 0x172c38885e88af3) (w 0xa8c2bc8a2b0a4e 0x15e61518a6113f6 0x44c1cb87c30bb1 0x17a41d785a700be)) (q (w 0xa8c2bc83af0b9a 0x4cc09d813914ba 0x15e61518117145e 0x17ee0e282d90f69) (w 0x26bc02f812f0b75 0x45c2ed80b50226 0x1c4612783e50546 0x86429e82a704f9)))))) (q (q (q (q (q (w 0x38406f851511d2 0xa8c52a875301ba 0x1c44099813b0272 0x26aa28ac1170af2) (w 0x15e64b585db016a 0x1c46350883f0cdd 0x136228ac2510a29 0x5c41e244d98576)) (q (w 0x1ac23d5c4170ea7 0x5aa308c5e90c22 0x1844377416b850a 0x17ac3e389a68c23) (w 0x38c30247c38b9e 0x19b41ef85f08f8f 0x79412b867c91d3 0x27ec4a341e58d5e))) (q (q (w 0x7e43e142578a66 0x1f0e12682ad048e 0x79630181e50ddd 0x25064a083550f55) (w 0x13a23a9c7af0ea5 0x20c435844e9842e 0xf9c4ef84128f5f 0x20c61518a6c87cf)) (q (w 0x251e2dc811f0bb1 0x95a2d4c11f0b51 0x24dc355498b849a 0x12c437386e50bc6) (w 0x17fa418c24f1062 0xa244d349378232 0xdac20b49af8516 0x28ae123898493bf)))) (q (q (q (w 0x16a640481190b51 0x202620983b711dd 0x1f0e41885150f85 0xd941008753082d) (w 0xba400387848ea7 0x1d0c1aa87ab0596 0x25043a987810526 0xf940e287c30af2)) (q (w 0x93c4188515049a 0x6c43aa475384a2 0x1e1610c853d094a 0x1d7c36089c70cdd) (w 0x1f0e42b880c8ebf 0x20c612386310c12 0x53423d82fd057d 0x18fc2a182870416))) (q (q (w 0xde41f388e90be2 0x19ac334867101ee 0x536336849b0c1e 0x17620b805d0f55) (w 0x19f42ab8817029a 0x117c22e829d0cee 0x19e433e872d0a32 0x19d20a6c29d12c6)) (q (w 0xb640a6420b8e56 0x82a0a6c29d0cfe 0x82e33e867912c6 0x6e40a682d914b5) (w 0x1d7c418815b035e 0x1454156824f0f0a 0x5361f28753049a 0x136a02ec81700b9))))) (q (q (q (q (w 0x1a6c02e80f707ce 0x6e43c8850105b2 0xf943af814d1492 0x1e141278247049a) (w 0x5363a98515055a 0x5340d7c2d90f61 0x29020a6c753038a 0x1c4c12381f91492)) (q (w 0x53416c85a3055a 0x5363a98515049a 0x1d4c2d18713101d 0x23a431f4287838a) (w 0xa4c49742bf8cfe 0x6dc143824d1492 0xa1e3a9814d0b46 0xa1e14382d90ea5))) (q (q (w 0x86429e828b0ea9 0x19e414182be85fb 0x93440682950cee 0x145414382fd102a) (w 0x1c4c4d88753029a 0xafe3a9814d05fa 0xafc5248295125d 0xa1c17e824d102a)) (q (w 0xb643a9814d0a2a 0x1d4c0e281af0ea6 0x258c3ff8a36835f 0x19f4123824f101a) (w 0x145412685a30ed6 0x1782143c753035e 0x168c52d42bf875e 0xa1c14e875305b2)))) (q (q (q (w 0x29243c0892e850f 0x168c16c8247050e 0x1d4c0d78515049a 0x6dc11785a0850f) (w 0x1d0c1aa84150942 0xa1c25a85fb0d1e 0x5340d782d9049a 0x5363a9851507ca)) (q (w 0x28aa0d7c8650cdd 0x6ba143c8a9147e 0x230435b41af853a 0xbf636086bd0d76) (w 0xf9e0cb806d03b5 0x27ec1f381af0abd 0xa1c38a8531022e 0x6be1278715027a))) (q (q (w 0x24cc49884010385 0x17ac4d685ce8387 0x70e3b081c2850f 0x70c1f785a50fb1) (w 0x1afa0e1c71505fa 0x4bc0e183e793fa 0x91c127896b035e 0x49c12681170556)) (q (w 0x934215817f029a 0x12420d7c14d024e 0x1a1a0e1c53f0346 0x2d442e43ef895e) (w 0x29bc1f784018bc6 0xfbe4b58533022e 0x280a22ec3a90cdd 0x237c2fb445f8752)))))))) (q (q (q (q (q (q (q (w 0x1b0435e86a10cde 0x107447c445f88be 0x238c337447b8346 0x1244471843e8923) (w 0x11ea21fc24f053a 0x12bc4a6447b8a7e 0x1b0435e86bb0d6e 0x11ec127843f07de)) (q (w 0x53409381af0556 0x45c127896b07ce 0x122c15581d887cf 0xfbe0ba856308e6) (w 0x53409381af07ce 0x139428941af849a 0x193432185d107cf 0x10fe32486470c96))) (q (q (w 0x157a245c3af0bbd 0x1c5429889fb0062 0xf9c33a4491835e 0x175433f867b0cf2) (w 0x1c5429889b107cf 0x19d44b188c08937 0xa7433f867b0cf2 0x126e4fd849a89b7)) (q (w 0x179c33e88350c05 0x4cc08b84910936 0x11ea248c1af0272 0x10224dc1c303ce) (w 0x19f2018c49b0062 0xc6436b43e787ce 0x126e29983198e02 0x17142f188b7118d)))) (q (q (q (w 0x17a224dc29d0936 0x144e2e685e5131e 0x126e1f389fb0935 0xa7429989fb0631) (w 0xc424d431987ce 0x9340a684290922 0x6bc09d81390266 0x19341b885ec8063)) (q (w 0xdc6215817f0c92 0xdc447183ef0f19 0x5340d781330062 0x68c2554031849a) (w 0x29ba0d7c53f0516 0x12bc299867d053a 0x18221b8c6e70db2 0x16842f586310a8a))) (q (q (w 0x14c414182890516 0xc6153803087cf 0x2384236807b09c5 0x4f40f982471326) (w 0x9344fd814d042a 0x1afa03dc96b0062 0x45c4b5807b0e96 0x1a5c15885d680f7)) (q (w 0x13a413c88bb0e92 0x76403d81730482 0xbbc4c988e1036a 0x9a410a81f3048e) (w 0xc4127896b049a 0x12e436d407b829a 0x12cc36b41738dc6 0x12cc36d43ef8dbe))))) (q (q (q (q (w 0xfbc3df84918dc6 0x179a24dc5330abe 0x16c032849b1196 0x23840da849f03b6) (w 0x7cc12382ef1326 0x45c4fd807b0f1a 0xc4127896b049a 0x65c470407b829a)) (q (w 0x7cc12381d91326 0x534126821502ea 0x132224dc03100f6 0x23840da89a1132a) (w 0x91c0ec81dd1326 0x126c3c6817503e6 0x534126807b0ac6 0x18a4177407b8062))) (q (q (w 0x1ee153807a8937 0x1224408842f0995 0x128c13c80450612 0x76c471899d0482) (w 0x91c470819703b2 0x264c09c8133049a 0xfba022c2a703e6 0x14cc4fd8a6f0f7e)) (q (w 0x5ce0b986ec8973 0x12e415f86150915 0x5d424f81731416 0x91c4708797133a) (w 0x264c09c89fb049a 0x104022853303e6 0xc403d814d00ca 0x261414388a88063)))) (q (q (q (w 0x70c12389a90e2a 0x1160f381ed0852 0x11403dc1af07cd 0x2612022c42903da) (w 0x22a44d38715050e 0xab414581af049a 0x93c2148045102a 0x62c2394045824e)) (q (w 0x158c215894f02e7 0x6be47181750f2a 0x5340938031008a 0x70e2578608808b) (w 0x7b4123838d04ae 0x91c0a4425783ce 0xa1e0f381ed02fe 0xafe5538abf0b75))) (q (q (w 0x7c4143837108be 0xbf42de84ea86e3 0x79437542fd92d6 0x93c0d9874f05fa) (w 0xdc440a82ad052e 0x95e143825683cb 0xbf625786c311c1 0x90c4c5860902fe)) (q (w 0x20541568295049a 0x49c02281e504ae 0x10fa022c031029a 0xebc3964127829a) (w 0xe343b185cf0c12 0x79c0f682471352 0x1f42093c14d024e 0x1934083881d07a6)))))) (q (q (q (q (q (w 0x191432486470c96 0x205c09388e3035e 0x93c0228031029a 0x2644121807a820f) (w 0x41c156828b049a 0x1e3203dc031029a 0x41e0a6807b04ae 0x27ec2af84af0801)) (q (w 0x258c1d78512824f 0x49c1d1841307a6 0x1b52093c4db0a66 0x1822093c1270632) (w 0x6be126898b05fa 0x1b9c36c89f50cf9 0x27ec0d78295024e 0x1ec3c68533008a))) (q (q (w 0x93c1568815029a 0x762022c031020e 0x5fc0ba85631342 0x1e34083824d008a) (w 0x212a022c14d00f6 0x9344c881f3102a 0xab44b9878c80f7 0x1ec0ad81f91192)) (q (w 0xc60a68031008a 0x82a022c2d90e29 0x93c2af8717053a 0x11438b85a311ce) (w 0x1b02083c031008b 0x1f2433b41278752 0xa742ae867f0cf2 0x6bc02d899a835f)))) (q (q (q (w 0x106c26b82450162 0x7640c7824d02fe 0x41c2b1817503ba 0x1e3416c88e70556) (w 0x41e018814d0b46 0x23520d7c2950ead 0xa1c0ba82ad008e 0x1e3416c8107008a)) (q (w 0x116018814d0b46 0x41e38987171285 0x243424d81850645 0x19dc2598674830b) (w 0x1a9c25986a883cb 0x45c0f287190417 0x16c08381bf055a 0x6143fa81b503b6))) (q (q (w 0x5342d1878d03e6 0x41e018804505b2 0x7744a88a350489 0x24220c2c1f302ea) (w 0x19f20f2c76b0dee 0x20fc35742438a32 0x794121851904af 0x1e5c122896b0162)) (q (w 0x1940c281470436 0x11540d982ad022e 0x1e5402384c7035a 0x7cc0ba898703b2) (w 0x53408385a30f1a 0x93c018804505b2 0x11649b85e28063 0x22a2023c1190bed))))) (q (q (q (q (w 0x74c19c4065852a 0xf64218410792a6 0x179408c8600829b 0x79608b8718830b) (w 0xcf210dc7190d41 0xadc00782b900e6 0x12bc33a42438012 0x12bc35b42878cf2)) (q (w 0x117433e42fd8d76 0x19bc29b86b88633 0xe3607686a086e3 0x246a136c7a504d9) (w 0x14f440c41c38386 0x8ae115810887cf 0x2012200c04f0ae9 0xcd416382cf062a))) (q (q (w 0x127c3fa42cf905a 0x10fe39483348837 0xcd222ec09b133d 0x21d222fc2b70572) (w 0x1312245c627086a 0x200224dc435086e 0xcc23944b980b6 0x6044ba4033828a)) (q (w 0x204c230844d028b 0xe141c884de89b7 0x138e0d0886c8723 0x13a6364869305a5) (w 0x8b2275c0b71105 0x8b615e82bb0026 0x144e2b585650dd1 0x132228ac7c70d61)))) (q (q (q (w 0x1fc433a4519930e 0x159c37345438c9e 0x13fc35345458aca 0x21a448285da8aaf) (w 0x96448588a88aeb 0x20fa2f6c1fd0aea 0xb241f545fb8166 0xc5c44f43eb858e)) (q (w 0x189e12d88a88c2b 0x11ba314c363082d 0x4cc4f6446f80f2 0x190e28986ee8c7f) (w 0x522322ca4d0d75 0x4ac12c81af04be 0x55c21a88f48c8f 0x2c4087464b8866))) (q (q (w 0x5be29c816e8c9b 0x18a2334c50d0cad 0x13bc2ba46298276 0x4bc2774687822e) (w 0x15162a286428e57 0x19941a4c0e10691 0x16c2321c5e70c06 0x31a396c5c102ce)) (q (w 0x289a3a4c213032e 0x1d2413e474b82a6 0x5dc034474984fe 0x3bc0a388ba80d3) (w 0x19a435b474f81e2 0x191632286c08cd3 0x1b023a9c1a1028d 0x17623aaca911462))))))) (q (q (q (q (q (q (w 0x2cc25e47578dfa 0x140c28486ea897b 0x198c27e86648a07 0x15a437645038a06) (w 0x21f418a80488ebf 0x43a024c3550992 0x94413187619202 0x1d8e35680e10aa6)) (q (w 0x3ec3b182630309 0x1e0412d82d681f7 0x3ec300813304c2 0x1d8e06f811081f7) (w 0x1a6226cc2bd09b1 0x148426246998946 0x1a66051836f0d32 0x944480854f0739))) (q (q (w 0x1a623b5c3bf0746 0x196a26cc4d90866 0x153c05185dd0fe6 0x13642f946998aa6) (w 0xd6e207835a89b3 0xd6c00986990829 0x80c1df85210e6e 0x9443b5836909be)) (q (w 0x14f429d85610842 0xd5420a440f89b2 0x1584207846106b6 0x59c4f5435b89b2) (w 0x1ff428f835a881f 0x13cc0c3851a86b7 0x225c23581bb0a46 0x132226cc0790582)))) (q (q (q (w 0x1ff226fc49f0ea2 0xd6e07d835b076a 0x258443e800310f1 0x136429d85708a3f) (w 0x12a4266446b88d6 0x44a26cc153030e 0xd8423545238aa6 0xd8607d807906b6)) (q (w 0x18541f882c50a3d 0x14ec435856103f2 0xd8403c8133081a 0x10363a1835b01f6) (w 0xb4c0a782ab0c29 0x31c0af83910c82 0x1e42b0840d0292 0xd6c12d836104c2))) (q (q (w 0x1014264414f81f6 0x207c3108421093e 0x98412d851b03f2 0xd6c07d814f00f2) (w 0xaac3c083f08557 0x146c0fc8615080e 0x96c1308079029e 0x2aca0a7c0fb06b6)) (q (w 0x100c2b142ab8f52 0x228a1b0c35b029e 0x3ec1b0853b0936 0x3ee1ad814f0816) (w 0x10220a7c02302f9 0x65c15684c90a82 0x15dc1adc1b3036a 0x264c0be802303b6))))) (q (q (q (q (w 0x2382011c97513a6 0x7641ad817d84b6 0x8e4c989750046 0x264c0bec26102f9) (w 0x7640c681da86b7 0x127c0cd84c7031b 0x133c4e9802306b6 0x20fc45e402381f6)) (q (w 0x287c2dc435b821e 0x148c2a9805f021e 0x240409d8133022e 0x10409c836184a2) (w 0x28e452343918aa6 0xe440f9802287e3 0x159c318402384a2 0x98412d83918c12))) (q (q (w 0x159c05c86aa880b 0x2e42a987ae8173 0x4e40118133022e 0x101e2b386ec8173) (w 0x44a204c0e10d59 0x5144a7440d823e 0x198a0a2c4610a7e 0x44a235c50f04a2)) (q (w 0x11ac4fd451f80b6 0x148e1ec86ec88d7 0xdf61be808f0fbd 0x22e1c0808b0fbd) (w 0xe0642381bb1075 0x157a2bbc49f12b9 0x11ac2af45f38962 0x15b41d483f88c2b)))) (q (q (q (w 0x97c12c82d687f3 0x171c300841f0c43 0x22234cc123023a 0x4523a8c0db0de2) (w 0x4842f2476b80b6 0xa9408046998d32 0x3f4041407580ea 0x20e32082f50816)) (q (w 0x20c34c895b0d79 0x45c34c86bd139a 0x163a041c6cb0d2e 0x60c050885b005a) (w 0x1f414982d70442 0xe0c081810500a6 0x10541ae807f071e 0x15ac01886630746))) (q (q (w 0x45c4e6836f0dd6 0x1af43658697114a 0x17cc324402d8d32 0xbd44fc808703e2) (w 0x20c016840b0c82 0xc4062897b0f8a 0xdbc375846b0ad6 0x1af44528117139a)) (q (w 0xb636586970d32 0xd9404382f50f55 0xdbc01686e50402 0x1af44528117139a) (w 0xb636586970d32 0xd94029c4a10829 0x3fc156407d8402 0x37408a407f8112)))))) (q (q (q (q (q (w 0xb5c11880750107 0x105417a807f03f6 0x25ec2f280b50f56 0xc43e2802d00b6) (w 0x1bac03e86e50ad6 0x229408b89cd06de 0x1b2c34b86990d7a 0xe3c041810280eb)) (q (w 0x1d41ae80770de2 0x179405a802d00b6 0x1b942b5803112f6 0x27341b786eb00fa) (w 0x1af43658697114a 0x171a016c1170d32 0x6142f2802d023e 0x80408d85c6805b))) (q (q (w 0x190418e86010992 0x1b2c20b841506d6 0x1af408b872f0d2e 0x180203ac02d0d32) (w 0x104c32080778236 0xd9405185c7076e 0x1a5c365872f00ea 0xb434c86bd022e)) (q (w 0x1f607686ac80eb 0x7dc18d80770b8d 0xdac3108117054a 0x1a6435e86970d96) (w 0x278203bc02d01a6 0x180408d85c70ea2 0x1dc15681bd052a 0x1a5c36580d301b2)))) (q (q (q (w 0x188434c86bd022e 0x26e40284077805a 0x28400f80350b1e 0xe1435680f501b6) (w 0x46c2e3835d0726 0xa5433d82210c02 0x1b2c14581bd0366 0x7e1e981170d2e)) (q (w 0x1924028c4b114d5 0x105c00f82ad03ce 0x1bac2b580770826 0x97c13182590c42) (w 0x45c2358423049e 0x1b9401686990d7a 0x20c080401f80ea 0x171c08d805f0c02))) (q (q (w 0x79c0fb81b90c92 0x188421180b1054a 0xb408b801f019e 0x171c3b5808080eb) (w 0x19ec30080df0236 0xab414581bd052a 0x108c31080d100ea 0x7c058802d022e)) (q (w 0xb61de8628803f 0x1ab203ac24905ad 0xa8c21640778b4a 0xc4419e407f8ade) (w 0x20e29f85888103 0x223a015c02b0101 0xdb44b6408982f2 0x33e08b810e8147))))) (q (q (q (q (w 0x217a068c53f034d 0x208a069c00d000e 0x240a06cc1eb10c2 0x81c42a40db9246) (w 0x3fe103867881fb 0x150a082c46114c5 0xd6c3364179844a 0x12cc35c41858eca)) (q (w 0x89614e88c4834f 0x11e217ac1eb11f9 0x38408a43118236 0x7a60cd81e88637) (w 0x13821adc8a103b9 0xa34395435d88ba 0xe4e1ac84c88707 0x23e21dbc53d1221))) (q (q (w 0x108e0d181f3127e 0x202222ec25f0349 0x197a2a1c72f0c82 0x79c47c456f8a1e) (w 0xbd22c4c1970516 0xd7413e42f5942a 0x8d629e8213046a 0xd760df81bb08f5)) (q (w 0x11ee0b685ab05ed 0x53e0ed814f03b1 0x23d22d5c0dd0fb5 0x14fc4a7842b0306) (w 0x1cae0bb89268c53 0x7742658329089d 0x150e0968542889f 0x9ea397c19702f9)))) (q (q (q (w 0xf3a025c27d0096 0x1c2a1e7c54908ee 0xa3c4704477896e 0x11f432745498522) (w 0xc4c19a447d853a 0xdec01f87de8e17 0xc344598841011a 0x37c08781110036)) (q (w 0x6e1fe83fb05c6 0x2361d283a70b15 0xb8e15681870a69 0xcec174c2e91005) (w 0xba420b430d8672 0xba619c833b082a 0x15121bdc53d0c51 0x94401843a584a2))) (q (q (w 0x18a638a855e8b17 0xd5c036830d1395 0xfcc1ab841507e6 0x236c52f839e8ea3) (w 0xfcc1de88ea8ecb 0xfc23b5c9cb06ae 0x9544b0817904b2 0xc42ca804106d6)) (q (w 0x5e61df83f30a8a 0x52426b80a70141 0x23d407a85410296 0x7dc0fd8779129e) (w 0x125442d82f0814f 0xda405880a708ea 0x1d941cd839f031e 0x165402081e10396))))))))) (q (q (q (q (q (q (q (q (w 0xfcc1ab833505aa 0x3d600f874c814f 0x291435588e511b6 0x29c25887b103aa) (w 0x67c0bc833505aa 0xce402d806b00ce 0xc42ca876d0082 0xdac2a28467063a)) (q (w 0x8044e583a3077e 0xb44ad81fb03ee 0x7843a8876b0252 0x2232033c35707e6) (w 0x19e2035c663003e 0x12a2053c6ab01da 0x14244d84129837e 0x72e0f782f682f3))) (q (q (w 0x79c0cb828b0afd 0xebc42841fb8ac2 0x1b9407d86ea85e3 0xb5a18ec5670aca) (w 0x1c221b5c1f903fa 0xe6e0d181db0302 0x1821f8c09b1485 0x1bc4250446787e6)) (q (w 0x15fe151811289af 0x177a2cac1eb018d 0x177a3a8c6b70242 0x1d9635386b7085a) (w 0x1aea3b5c53f117d 0xf942bc45f98bf2 0x94410a877d00c2 0x156a2bcc1fb0432)))) (q (q (q (w 0x1e16362855b8346 0x17ac2e784fd0f9d 0x93416b88a9134e 0x83410c877d049e) (w 0xf92106c2510af2 0x7cc4c945798ada 0x1b244d687008f23 0x13f439d86c30f22)) (q (w 0xb5c2f5880b1322 0x1774422856d07ca 0x56c21a86cd0d6a 0x93c12884330872) (w 0x9ea21cc24d048e 0x7ec4c48731054a 0x7ee12682470ac2 0x22a44d385791321))) (q (q (w 0x1af22b6c24d048e 0x158404b86b70fc2 0x1eda04bc6c10a52 0x161c21580891502) (w 0x1ae404b86c1099e 0x2a7c1f2819d0f6a 0x9ec0c7824d048e 0x7ec2b6828b0ac2)) (q (w 0x226128820d0872 0x22435e894b09f5 0x63c36086450a52 0x91c1f286b90f6a) (w 0x1584145827b033a 0x83421c81fb0ada 0x1934052408984a2 0x25e2b084fb088a))))) (q (q (q (q (w 0xbbc04b882f0d79 0x1b040448529098e 0x3741f287b50d72 0x45c0ce81b1036a) (w 0x158413d82e30546 0x9440fd856d0516 0x8341238439153e 0x226128877d049a)) (q (w 0x1afc04bc77d07c9 0x7ec10a82510112 0x1aba044c20d0872 0x6bc4d340a5904e) (w 0x179a0fdc247049a 0x7ec08b812b014a 0x502052c0890cfa 0x151c048837f09a2))) (q (q (w 0xa141ec852d10a6 0x29430182371432 0x19f43be86ef0d5e 0x93c2de40918112) (w 0x12bc3e18630814b 0x18240bf891b09fe 0x91c0d7807b0292 0x1e3408b824d014a)) (q (w 0x93452b863080f7 0x1df44b483fa8283 0x1ec0a082590122 0x2243c6877d0122) (w 0x96442c85e882ff 0x50414e817f07b2 0x1e343be809100f6 0x1ec1fd41418112)))) (q (q (q (w 0x19fc1ec877d0122 0xc64044878d0282 0xc620a0c0890282 0x1084393417f8112) (w 0x76c0ba82410336 0x56c0ac856106b6 0x5fc1fd41fb83ce 0x1ec3be867f07b2)) (q (w 0x5fe044878d0122 0x285c106c99d0c51 0x5d40da819b03f6 0x2443be835b03b6) (w 0x56c0ac80890e8e 0x5fc14e89b503ce 0x1e34048807b0282 0x6cc445407b8112))) (q (q (w 0x5d412781d91252 0x8560f3855702ff 0x1aaa0bfc1e702fd 0x79c4ab82ef0e02) (w 0x1c9c35642ef8d4e 0x106c24c84210b0e 0x90438086ab133a 0x1ac40f3815b0ac2)) (q (w 0x5fc177817f0d4e 0x9343a3866d053a 0x6bc052417f842a 0x5fc04840a5822e) (w 0x1aaa0bfc0890efa 0x19b454684c91376 0xd6c390832b0d62 0x7640cd815902b6)))))) (q (q (q (q (q (w 0x856484817503ce 0x90633f87630c09 0xd6c0ed81b51339 0x93c052882085df) (w 0x29612881c500f6 0x6d40cd85330419 0x16c1ad81db03f6 0x5fc10a8557014a)) (q (w 0x944048807b0efa 0x56c0ac81c50112 0x1ec336409183ce 0x24414e81c50112) (w 0x13fc380407b84a2 0x14b40ba86b70123 0x79c0d986c103b2 0x1afc044866f053a))) (q (q (w 0x1ec35d82510efe 0x1a8429c8700814b 0x19bc14e86b709fe 0x16c10d417f8d7e) (w 0x45c0bf817506b6 0x1dfc35d80a5055a 0x19bc0f3815b02b2 0x296128808900f6)) (q (w 0x79c0ad815905dd 0x79c19584c882ff 0x7ee12880a502fe 0x7ec0df81e50559) (w 0x5fc02d80890cde 0x1ec12880a50d42 0x91c454407b83ce 0x1aaa052c07b049a)))) (q (q (q (w 0x147c0ed417f895e 0x1604128814083cb 0x29403d81c5049a 0x107c2fb407b848e) (w 0x2d437b85750232 0x176c337878f0d42 0x209c35040a580c2 0x29412688a88283)) (q (w 0x1e34128877f07ca 0x17da052c08900f6 0x46412688dd00ca 0x176c05281170aea) (w 0x19ba032c07b00c2 0x176c04480a58282 0x25c032807b00c2 0x1ec044878d04a2))) (q (q (w 0xe0203dc24700cb 0x1cc204bc15b13a2 0x1a4a0a0c1830fb6 0xa8408a41fb820a) (w 0xc41f98064841b 0xecc2a98251048e 0xadc15c833c80cb 0x86e1d2858a842b)) (q (w 0x1d8a120c05f0481 0x19f42e4860300be 0x4cc09d81170aca 0x9042e5424f8efa) (w 0x45c09d8133049e 0x159431842418efa 0x91c177c9a7049f 0x105425081f906b7))))) (q (q (q (q (w 0xd5422f82410e86 0x86c03282510efa 0x90603280410b16 0xc218ec31d0dd9) (w 0x934120437f8efa 0x5d424f82ce8483 0x27cc3cb84c9085e 0x934470825106aa)) (q (w 0x1df40f98993048e 0x904123c2510062 0xfcc03d42418436 0xdfa120c24100f7) (w 0x904044837f84a2 0xe941f9821a874b 0xa2412789ae8437 0x17a41d789fe849f))) (q (q (w 0x91c10d43a58dde 0x2d402f831a848f 0x17242f386030d5e 0x4e409d83a50aca) (w 0x10418e80310266 0xc4032837f048e 0x23241ad424784a2 0x9040188247049a)) (q (w 0x222018c2510436 0xc6120803107e6 0x904018807b0b45 0x1ee032855e8063) (w 0x6cc0a081490edd 0x60c10c853d07ce 0x86412283b7045e 0x50621b87ac8113)))) (q (q (q (w 0x1a820c1c3a90a2d 0x14fc269421b9476 0x91629f893c8483 0xb02123c19d0ed5) (w 0xa7c23b424d8596 0xb0614e8762853f 0x1f7204bc105012d 0x14f43a442cb853a)) (q (w 0x19e09b80668637 0xbd21adc35d0ab5 0x264c26b42f5820a 0xdfe24d857086bb) (w 0x43a1d2c45f10f9 0x62c26c43b78542 0x106e28388b487cb 0x34a217c2a31435))) (q (q (w 0x141c1cf40d382be 0x103e286840e8873 0x2472216c1210859 0x8042f642a38546) (w 0xace159837c88ef 0x1d921bec53f0845 0x144c2af44238ea2 0x6e14e801a8943)) (q (w 0x51214ec4050a89 0x91c1ad4105820a 0x2462b58090828b 0x1fa1adc1f908ed) (w 0xfcc024407f8242 0x10163a686648093 0x11de12c812b05c5 0x1ac2251c4a30991))))))) (q (q (q (q (q (q (w 0x1722268c6af0aca 0xab2269c5cb0aca 0xe226bc1e70fee 0x19fa01cc1bd037e) (w 0x180a0dec67d0aca 0x134407185150aca 0x136608d85f481c7 0x144e2a985510399)) (q (w 0x145630285670bfd 0x176228bc3ff1355 0xff41d5876907b2 0x11c2ed452987fe) (w 0x2cc32a40478b7a 0x4ac0d7452d8bb2 0x176c2fd866e8a67 0x66c0a745478cae))) (q (q (w 0x156e05983b68aaf 0x6a2b6c0610ae9 0x95c33e401b87b6 0x2be2b080ae87b7) (w 0x16ba2b8c6fd0bc5 0x143433a45798062 0x6bc2b6450d8c9e 0xaaa2b6c117083e)) (q (w 0x87405742ab8af2 0x1652057c2130512 0x9642ba421d83de 0x162e1aa84008b0f) (w 0xc061c586f10601 0x15d2107c4f3041d 0xb4401459584be 0xfcc4af89cb13c2)))) (q (q (q (w 0x19e42568676805b 0x9fc1f8827a8b5f 0x38407685f087e3 0x17f22f6c7a50cda) (w 0x6122e1c5c30236 0x29d432a45798af2 0x1f9c44685ee8c53 0x28606280a08c8b)) (q (w 0x2a8a27cc4cf09f1 0x6fc454464d9452 0x1d3432b46f7845e 0x1c860a780608e03) (w 0xe72045c2e50115 0xdb40b742e58752 0x13941038a5282df 0xfe61ec83f88e4f))) (q (q (w 0x1cee49583450825 0x179a3a4c05f0b89 0x21da3b1c6af0562 0x1f92189c3170626) (w 0x1ca416747658042 0x27404c80888ed7 0x22610c882b09c2 0x8662ec852b0bd1)) (q (w 0xc1e18384010929 0x138a3b7c5690dc5 0x16b2271c00300de 0x13f41a1477f85aa) (w 0x125624f84948687 0x960128177136d 0x1d920b9c1730899 0x2a1c2fb417786b2))))) (q (q (q (q (w 0x1e34218855e8f1b 0x13f42b585f70f6e 0x180a218c6030a4e 0x1c9c2fa43438686) (w 0x13f401885ee89fb 0xfcc2fe88e30be2 0x180c2188343095a 0x68c0a284aa8687)) (q (w 0x10544ea84128863 0x17dc07d86028957 0x21ca27ec5690aca 0x27222b5c0c30292) (w 0x41c0d447278a76 0xc0c24e84df0992 0x41e1a6853b0e4e 0x87e10f887f0455))) (q (q (w 0x8ae14982950021 0x69226fc8890d6d 0x28540c642a98552 0xca41a047278366) (w 0xbd429e842b0683 0x54c0cb814f1046 0x10ac194844a8f1b 0x1f1409583f10a7a)) (q (w 0xa2c411814f0f1a 0x24340a981971192 0x2382194c0310996 0xab23c6c99304b2) (w 0x16c322445d88ba 0x1940cb88230f1f 0x117409581170062 0x1e3c3a247959326)))) (q (q (q (w 0x45c09587950f1a 0x264c018806508ba 0x3743b0478f8652 0x99c11380651086) (w 0xca40c580310f1e 0x1af427287048ec3 0x1c163be86570d7e 0x181c2f284e50305)) (q (w 0x2cc4b5824a8307 0x60c2f386650dd6 0x1d8429e85030e0a 0xca422a8031027a) (w 0x53a09ec1170f1e 0x4f44ba84610e5e 0x4f619489930062 0x2054464818b11c1))) (q (q (w 0x181c28841839326 0x2bc2d145118c86 0x176c3cd855a8c0f 0x181c28185110cae) (w 0x5f4470877d0466 0x45c22a89930062 0x60c09e81350706 0x632119c3290316)) (q (w 0x8cc0cb87c508c2 0x60c09e81350062 0x15a444d413d8652 0x4f419f85470467) (w 0x96c171811704c6 0x6340da84c90e4e 0x264c0be803108c2 0x36c29f805c8653)))))) (q (q (q (q (q (w 0xe0e1f9828904b2 0xc0422184630925 0x150416d87891006 0xd540b884150e86) (w 0x21ac1c142db87e6 0x1b5c3bc82db11c6 0xc3402d819f0fe2 0xfcc1aa8743082a)) (q (w 0x198c0f086970d96 0x14fc218419f86d6 0xc4150866285b7 0xe0e42686ea8603) (w 0x188a218c3010c29 0x17c01886630602 0x7c1f986bc8887 0x19242e384430246))) (q (q (w 0x14c43d884a08887 0x98c46488f10dd6 0x4d4180846b0c42 0xc04235823a88c7) (w 0xc433185e50166 0x80c04d844308c6 0x124e16e858e88c7 0xc423182270445)) (q (w 0x4d42da862088c7 0x128608d89b2826b 0xc0425081350b8d 0x7c4d944a18c92) (w 0x11dc09a8a830b8e 0x1284300828d04b2 0xc432483010d96 0xa3423b8278826b)))) (q (q (q (w 0x11dc204860088ef 0x118c09a80dd0d96 0xc042358050826b 0xb8a028c6490dca) (w 0x101c02842e384b6 0xa3427340518dca 0xc433183490c02 0xa344df43498d5a)) (q (w 0x17941008348880f 0x102602f87328693 0xc43318301022e 0x1441a485c70bca) (w 0xe0a231c649026a 0xa34156836b04b6 0xdae231813500a2 0xc433183010979))) (q (q (w 0x180435e86ad0bca 0x1af4291813506d6 0x238c453436b8d5a 0x105c1ae830d033e) (w 0x1b2c1f98355082a 0x232401886490d2e 0xdaa0cfc05108c6 0xd240cf86bd10d2)) (q (w 0x1af2028c051026a 0xc3209ac75f063a 0x272c4ad801f136a 0x110c09d835707e6) (w 0x1ab4028867b0d96 0xc407a8662833f 0x10b42f240f581da 0xc0423580f500c2))))) (q (q (q (q (w 0x19ec0cf86bd026a 0x1d0a028c6ad00a2 0x19c1ae405380a6 0xfcc09b89e11396) (w 0x3d6471867a80cf 0x67e4fc875f0861 0x11940b681ef089d 0x4f60f9813c863b)) (q (w 0xd2601380210e11 0x1b921b5c1350abd 0x1b7c16b84ad063a 0x1440d181970856) (w 0xc740f582d68707 0x10ac36f84ad0dca 0x14fc481443180a2 0x68c29f85828887))) (q (q (w 0xfcc09c84aa889f 0xfcc186841688c7 0x12860188a0488ef 0x29aa174c35505d1) (w 0x4d62358301026a 0x19ea03ac25300e9 0x38407686010a92 0x19ea25ec0510d96)) (q (w 0x6c40db827f00fa 0x19ea273c0dd0ac2 0x1ab407684bd11fa 0x14434b815309ce) (w 0x8442c744e78ac2 0x9f41f78383126a 0x1e7c34b845904fe 0xe0c1f7451180a2)))) (q (q (q (w 0xfba1c1c0510346 0xbdc1988429048a 0x12f4147838303b6 0x4d42b080510a22) (w 0x19ec070860101ba 0x198a1c1c6ad01da 0x2d406085e500ea 0x10ac249845280eb)) (q (w 0x1fec12081d10422 0xa3c483827f04fa 0x38407686010cf6 0xe0c06e856100a2) (w 0x7bc16b86ad08a7 0x124e1c184e700a2 0x6040c4833308a1 0x114c33d82d70736))) (q (q (w 0x12b436f86ad01da 0x4d402884930dca 0x9020c0c38309ce 0x3b4300867b051e) (w 0x7bc16b86ad01c2 0x1b5c1f784af0dca 0x37427383830302 0x125a0c0c13500a2)) (q (w 0x6262b081db0662 0xfcc35e86990941 0x97437541818302 0x9061fa89710752) (w 0x1e4a16bc1f300a1 0x1d402d86630336 0xc0408781110182 0x13c040407580a2)))))))) (q (q (q (q (q (q (q (w 0x16c035404f867a 0xcce23089c280d7 0xe0e0ee89810675 0x132a229c18100d5) (w 0x1f425044938706 0x1ab452b86ea8943 0x60400f86ed0666 0x1b7c25686e50ebe)) (q (w 0x20ea25ec19f07de 0x114c0ed43418682 0xfbc02881d902ea 0x238a229c4bd033e) (w 0x7c25044bd8302 0x604471867b0302 0xb5e16b845388a6 0x1bb40c0801f00ed))) (q (q (w 0x60400f807480ef 0x1b9425786d7003f 0x3d203ac19f05ae 0x1d603a818100fa) (w 0x114c1f782410861 0x1d603b819f00ea 0x12f433d807d003d 0x198c0b0898c803f)) (q (w 0x1ac0ee40778062 0x1440c0803100ee 0xc04235836a80d7 0x7cc37284ad0a62) (w 0x7c36f806b00a2 0x1ae09c89de803f 0x63424388930669 0x124c4f984c900e2)))) (q (q (q (w 0x604028807783e6 0x1af41aa83ef046e 0x4d425786e500ea 0x198a00fc01f0dae) (w 0x286a00fc01f0062 0x15942f44051823e 0x7cc4e740758bce 0x243c00f407d8062)) (q (w 0xf541eb876681eb 0x6062b485e8826b 0x13bc2f184b10ba1 0xb6400f419f91ba) (w 0x107c12d85ce846f 0x18dc00f424184c2 0xaf415c824485af 0x6060c085da85b3))) (q (q (w 0xc062f180b70cc1 0xdb42ec83af0d5d 0x164a1b5c39f0742 0x17843698167016e) (w 0x81c215826309b6 0x7142a780fb099e 0x1dbc35c80310cbe 0x159451243af8dba)) (q (w 0x71433b83af0fd6 0x8c4648976875f 0xebc37185650dc2 0xebe3b786b90dba) (w 0xebe1d785670dc5 0x64c33785691449 0x159434d43d5875e 0x55c17743d78d3e))))) (q (q (q (q (w 0xbcc1bf43ef82ba 0x102c1c58259078a 0xbcc1f282ee85e7 0xbce20585451192) (w 0x173c05b824b0b01 0xc407d82610786 0x17c0b38512878b 0xc433385cb0db6)) (q (w 0xc2c01785ca87cb 0xdbc2da80b70c0a 0x199c31885e913da 0x1b3c34e86d10d3e) (w 0x102c20183a30062 0x36a218c261077e 0x159c0fd837b0b46 0x65409f81c50862))) (q (q (w 0x14842018031075e 0x7ee152818f05e6 0x1714180802f0a29 0xc436386910bc6) (w 0xf1646483c4805f 0x4fc18583e9005e 0xefc1d183af032a 0x13a2017c03705e6)) (q (w 0xe2c1d1802f078a 0xbe17983bb077e 0x159c1c885b507c9 0x9840fd802f0976) (w 0xa72017c1e105e6 0xab41458129099a 0xbcc2058521005e 0xa72017c2f304b6)))) (q (q (q (w 0x56449d841506aa 0xbbc0fe87ca806f 0x246a094c5451192 0xee426d80b70fda) (w 0x153c46481490b9e 0xefc0e280310aa6 0x13a42b3869e827f 0xfcc20a834b068a)) (q (w 0xe440ad83b50776 0xdc0948261027e 0xbe3a1818f005e 0xde2e585670b89) (w 0x59410482050321 0x153c11e823b02c6 0x1a44180813f8aa6 0x58e01885670d8e))) (q (q (w 0x1a742f480b7027d 0x19820b1c1630d9e 0x59601886670ace 0x151400f826302c5) (w 0x1fcc2f4416382ca 0x98c0b285530a9e 0xc0411d41918a8a 0x9ec10181910ace)) (q (w 0x9841c8828b04c6 0x5940b1853d04b6 0x154c2a7802f0a8a 0xbe1d7818f0062) (w 0x59c2a9854f0f81 0x58c13185d482c7 0x136c0c98675037a 0x19e407d84cf0856)))))) (q (q (q (q (q (w 0x225451281bd0ace 0x64c0e28031005e 0x15a4318402f875e 0x98412d81639152) (w 0x1df40cac8c90323 0xbe01783d50eaa 0x7ee34f85670d25 0x4fc101858d003d)) (q (w 0x178c3a48732827f 0x7a102c5530ace 0x10242f442098a7a 0xdc0b28553040a) (w 0xbce2a98a1a840b 0x4ec09c81170409 0xc2e01782058eaa 0x154c1ea813b0df5))) (q (q (w 0xbc08b83af0326 0x1adc2b486da8327 0x1a742b48682868b 0x15a4359434b8046) (w 0x168c00f43b58d9e 0x1df409c80748777 0xbc08b82f2877f 0xf162b485ba85e7)) (q (w 0x153c153813f0475 0xd2c1da83af0aa6 0xc2c0c781930efa 0xf142e5413f805e) (w 0x64e1448162831f 0x4fc09d802309a5 0x4fe185802f05e6 0xa9e33285650ccd)))) (q (q (q (w 0x199a179c0310046 0xbcc1a5c6570ad2 0x30409f42f38062 0xbe017830b05e6) (w 0x1ae209fc28b0325 0xc41a541938ede 0x136c14f891a85e7 0x89c1e1814905de)) (q (w 0x78401781c50062 0xa9a185c1f903fa 0xefc269842f0166 0xd2e01881170046) (w 0x1141d7c5670bd1 0x1bd2022c5150232 0xdc1dac5530aa2 0xbc0f0829d03ee))) (q (q (w 0x12644a5430b8616 0xed40f185708787 0xefc37e82a683c7 0xda1dfc0310a9e) (w 0xefc011816503c6 0x78e2a781390276 0x604179854f0df9 0xab40f1877d04c6)) (q (w 0x78e1858203005e 0xc2e01b811b0afd 0x103c36d85670da9 0x17b43a643bf82ca) (w 0x4ec05e8045078b 0x1160fd81650a8a 0xc2c130822b0a29 0x192c022803700be))))) (q (q (q (q (w 0x21fc1318901077e 0xc42a2856304e2 0xfcc0f18203038a 0x46407083b6808b) (w 0x173c2cc85811202 0xa2c13082630af6 0x3ec2678221051a 0x1140f182290062)) (q (w 0xa2c13581bc808b 0x80c017854d05de 0x1140f182290506 0x9ae01882a68443) (w 0x9ac018854f109d 0x114110820304be 0xe4c0df8162808b 0x17c0c7820103fe))) (q (q (w 0x78c11481ff8efa 0x28541a24221808a 0x9a4165829702ce 0x19fa134c2f30efa) (w 0x103a153c66f0ad2 0x4fc51483450182 0x11417981e30406 0xd145148162827f)) (q (w 0xb2c1348167052a 0x884179813f054e 0x1140c981e30452 0x2792022c0450eaa) (w 0x5041c9413f8a9a 0x17c06e818f04f2 0xa9c059857f076e 0x96c13188390302)))) (q (q (q (w 0xbcc02282ad022e 0x58e3be8261003e 0x63c09784fd0c09 0x15fc1db805f01be) (w 0x45c13181810166 0xa9c179877d055a 0x156a097c163099e 0x9f408b818101ba)) (q (w 0x4bc29e819504c6 0xbcc3be804502c6 0x18142b485f6825f 0x4bc0f0829e82c7) (w 0x131a097c2f3005e 0x136c12d864d0786 0xc42a8854d08c2 0xa9c47f8162831f))) (q (q (w 0xa0c2a682890526 0x1df40c78345025e 0x58e01781c50326 0x4bc0b181ff039d) (w 0xbcc0c7834502ce 0x154c2a881930efa 0xbba097c02f038a 0x97c131881512ce)) (q (w 0x58e21d812f0272 0xc413387c50f95 0xee40df8806831f 0x63c07d8261027e) (w 0xa0c097802f0062 0x934024413f845e 0x4fc0de866b0876 0x2772024c163025e))))))) (q (q (q (q (q (w 0x10ba0b1c99306ba 0x173c09280311202 0x98c13085990c4a 0x124144828b051a) (w 0x93c0c589f2824b 0x4bc024828b024a 0x1b6c2b286d88093 0xa2c1278a29024b)) (q (w 0x246c0a484da831f 0xa2c144818f04c2 0x58c3a1418f8062 0x279432e416387e6) (w 0x133c21584db0cea 0xbc018854d01f6 0x4bc024818f0506 0xd540294193838a))) (q (q (w 0x46c160419587e6 0x38c13741cf80be 0xbba071c1bd0a9a 0x28a40718293052a) (w 0x1240c78193024a 0x126141802f038a 0x1cf4318825f027d 0x12409d8815052a)) (q (w 0x4a414b40e3825e 0x2264177412982a6 0xe4318418f8252 0x38c0c7826304c2) (w 0x1241b2813b102a 0x58c1774039825e 0x38e097813b02be 0x27120b1c13b1029)))) (q (q (q (w 0x1240b180e3037e 0x98409440e3825e 0x4bc02481630276 0x4fc33e404981c6) (w 0xe42b2826104be 0xe6024828d01c6 0xab4024c13b0695 0xce201cc039025e)) (q (w 0x7841da40e386aa 0x136c396802f0072 0x4bc07d84cf0856 0xe410081c50062) (w 0x7842a985510392 0x1b8207dc02f0072 0x1eaa094c6e30aca 0xc43b9837b0986))) (q (q (w 0x964100834b07ae 0x12c51e82ef025e 0xe40fc81fd049e 0x11607d8045038a) (w 0xbc022829f0249 0x3ec135803903c2 0x105425c830c805f 0x6f41f983550e86)) (q (w 0x3ec1f78129005e 0x78410081f90696 0x2042017c12f0072 0x1daa01cc2b70572) (w 0x11623882c905d6 0x17ba025c45513cd 0x1b7207dc5b1039e 0xeba094c6e30ace))))) (q (w 0x5940188301016e 0x4fe0178204825f 0x1ba445b829b0cf1 0x17a4440867e82c7) (w 0xa2c28a81630ace 0x98c1568391052a 0x5942a2881504c2 0x4a609f802f0252))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,21270122634147627136059035694873706525),(15,1982578),(17,1121528813467213953),(18,9150666051479267565703),(21,8634076117432097915015),(22,68917073626661577972457617),(23,132506855677999),(24,183),(25,614090803558139176332473483398),(27,131951060066320),(28,16175079619),(29,9187577560622870315190),(32,11677450286),(34,5030634339535307484578848588710056),(35,123155772538913),(36,1085491216059998255),(37,16174424169),(39,1053964371884335246),(40,279249017098125329),(41,72846082666528056580374688),(43,8412557571358731739286),(46,74962034905765480810938520),(48,123160269013145),(50,63),(51,8892357587951122849937),(52,1040428282691068039),(53,68917073752780512433815705),(58,136349643448344),(59,596758131813971357847694786735),(60,16711983320),(61,70376932425838),(62,9150670556728565031064),(63,4353940561485768286233),(64,1053964371884097674),(65,1058448728716075162),(66,914299450343251994),(68,1126033512673534135),(69,136128400686889749762659555718424179056646),(70,15052993577442018426946),(72,549505682576826430),(75,9187573055923462873261),(80,63475320946336268217909395),(81,517967289568944157),(82,1008908577555087385),(83,131953878499355),(87,9003105605287809556636),(92,1121520014488510593),(94,616563056637872149712663191697),(97,1026919682631073959),(98,12215058583),(99,1026919683100868776),(103,88514846998550),(104,1058470170803527819),(105,8412526041763293757582),(108,1085495065290580110),(109,9224462011331243327658),(113,1085491220154237070),(115,16617195854582279560451134473835200518),(122,1058472919313989746),(123,1026944424327389378),(125,6715317483540943650863),(126,7718002743),(127,8855274888140710928435),(130,9261387053816064991401),(131,601711705544332259626084417674),(134,136904701657289),(146,136354877939814),(147,123153624801369),(148,128654672666671),(151,131951596937239),(154,117269494288334069109948482),(158,72846414716917036459466843),(160,130304208887976),(162,1058470169796796589),(163,873792345753075846),(164,124806650757288),(165,124804368777350),(166,309521584070648515997811302488),(167,8486322025807343861928),(168,873793445264703622),(175,107214464712872),(178,16107184182),(180,8892389116999019921579),(181,4612231017210325721117),(183,63228093358139),(184,1013431976244936864),(185,1117024664487215270),(187,1085489566121599111),(188,4722915985253485469751),(189,819750800968704134),(190,1121521663353413804),(191,131948845260890),(192,123155503915032),(193,8892380085057330995360),(194,837755296758890518),(196,8670987650766634082474),(198,8597218666330316988586),(200,136904231452801),(202,1085491218274975904),(207,6936696431227786092568),(210,8412566580757278351528),(211,1053965465556934752),(212,837765199746654346),(213,1053937981860438154),(214,1053944578930204810),(215,96218878574749),(222,136351925149754),(225,8855473082262470590575),(229,1085494515534741673),(234,119309226336310),(242,6494042137343201378326),(244,1058442131310518414),(253,16107724929),(260,16845856882),(261,128658296397914),(262,30238314774542),(263,9224493566768426270901),(266,14899765390),(268,10201554968),(269,128657893843040),(270,8892357563211104788655),(271,544749839051600474697813344396),(273,1089971177462849682),(274,576525631207882811),(277,1026924630164873363),(278,1126033510593151158),(281,563003285842821152),(282,1094498969231777973),(283,15772401778),(284,63225878470694),(288,1121482629079769112),(289,122058878337168),(290,1058470170803527855),(291,1085496717980688557),(293,63228026224662),(298,1058472371169132749),(299,1116958682245234710),(309,16644055094),(310,702628616106106930),(323,1080990366889271354),(332,6863008549519725232191),(334,16107536513),(337,6862891436130552897568),(339,123157785616442),(340,8412566580757211185313),(341,102265050628110),(343,7919394838),(344,63228026224665),(345,2028471242300489109506482273075206),(346,194621209395299),(351,123155772473377),(359,74962293200719308377424070),(360,136904567423128),(363,75562475925396440748621883),(364,129205704024239),(365,1080993118353318063),(367,616566986015765833424005963970),(369,1121521664158687392),(370,545000432608100374),(371,72543814318143399229784206),(372,8892357587953001955470),(374,1085463728604979342),(375,1116991675178483841),(376,545000430795939865),(377,15033442358),(378,75567051289957547115929773),(379,1040428282691272873),(380,1085494518286459016),(382,1080990369439408224),(383,58829979664395),(386,8633913992245169700999),(387,9224435015574351380619),(388,128656552321162),(390,8412715218239430983822),(392,50031470288913),(393,122060623421575),(396,1117015865373171770),(397,73450656103665879947215002),(398,1085494518957334697),(399,995390085313699978),(401,8633913992795529773222),(402,102266796204086),(404,5050916749138959127952607618768987),(409,9187564044875917033643),(416,9187564043226314047631),(417,74959156763271189135605788),(418,126458870636646),(420,1058448728514551943),(423,1044962122311000233),(425,1085496167956553870),(429,132506184982561),(431,819708464737247286),(432,9187491947144402706479),(437,9150269672582202048534),(439,9187505493132019597506),(440,1053965470590263392),(441,16242082003),(442,14228807826),(443,16242073746),(446,8892389114797782163631),(447,1085496168627806416),(448,1121528813870252205),(449,70428120283769666331336846),(454,123151745245211),(456,1080962878159519873),(461,1058448728514699406),(466,1035949974046195912),(473,1491007),(475,30238717460502),(477,14899699826),(480,1013431976714305681),(482,102265050816544),(487,2596457951153568316700270065582106),(491,16644595841),(493,1116994970222592022),(496,123315045737123898500644930),(499,1094477526070542490),(501,15034196169),(502,15034196124),(504,9224218816400468443279),(508,563016480385097808),(512,122059750727819),(514,1116992771199336474),(515,132503701790865),(516,2287643988960160718865),(518,279236922268852238),(520,1035949974650224842),(525,576523981604741182),(526,131957167513787),(527,11611119761),(528,15705358563),(529,69521499453803719448903742),(531,8375353294700285845542),(532,16242229475),(533,16242262243),(534,4722897960958096293913),(535,25840670916625),(540,63227824750614),(543,72846193346994698397991106),(545,73148682903179255057121450),(548,619041052557898095505270194318),(551,1103511113872875695),(555,9224286370945775779996),(556,8670843516337842946223),(557,4612194984015260254237),(558,8412557567510642426009),(559,14899871939),(561,1026944424864137369),(563,14966702233),(564,1121523315976298665),(566,842269349196734606),(567,9187577558973267247304),(569,9150666051479267508390),(571,8412728729037708722318),(572,50031470313501),(573,1040455770481967273),(574,100066296062006),(576,8744810655310883152070),(580,1085482419967197336),(581,74962293200719307437859016),(583,75566571647587284057178284),(584,128658296504431),(585,72845971922998924680749198),(586,9224457533571145769130),(589,16175112400),(593,1085481873164337325),(594,1094478076094898346),(595,131957302050988),(596,130307833176236),(597,68917073752787108832215193),(616,16644055130),(617,136349106577424),(618,4501537042520552988722),(619,96218878574734),(620,85767947034641),(621,75264524655623515695136942),(623,1035951069798907993),(624,1126033512673460370),(625,1035930730847658123),(629,63225878470681),(630,4722915986902551609391),(631,103365838373009),(634,8117409665079062012051),(635,136355885498548),(636,1121528812863561843),(637,9224489063168194543794),(641,136355683680375),(642,136355684073591),(645,15436529783),(646,1035930181091385402),(650,131951865372700),(651,73148276804539223132864534),(652,72846414644858892733243558),(653,9224466536920633409704),(655,78619242397718),(660,684617518614708256),(662,100065759412247),(663,15704481907),(665,96218878550169),(666,1026919682966642856),(673,72846193360510994301034649),(674,16644964481),(677,63228093358106),(683,71032878224385271357874344),(693,75264524642111064458494120),(694,1008928923688607777),(695,128655075237994),(697,14351864145614343323654),(698,123155504037921),(699,9187564045425672847533),(700,102265050628118),(702,136355684065397),(704,98967590600794),(706,32437740740630),(707,123157450194977),(708,1126006572021309613),(709,1085491220153983115),(712,9224218816400804126867),(714,123156644888609),(715,1080944184179867760),(716,810742502202245148),(718,1116972981198831736),(719,137455598461123),(720,1053941280395296874),(721,16309272763),(722,563003285842886688),(724,85772108693537),(725,137451504312347),(726,53331012018201),(727,1080992565912526906),(730,102815948341393),(734,85772108308513),(737,1053928084376207393),(743,810742502202212376),(757,9150675030637351862389),(758,12483526683),(761,4722915986902954262575),(764,1080987066072694873),(765,409860005374984217),(772,1080962878159519856),(774,4612231017210728341529),(776,1116976278794035222),(780,8892393589807892365464),(782,1008886590141939808),(783,136351925075995),(785,34088551710734),(786,810742502202146832),(787,1121519464061665376),(788,102266795638811),(789,1094503917571096749),(790,68727597850649),(791,8892344075504718160017),(792,98967590600828),(793,544755278406032920444406988938),(794,72846340763301508094984358),(796,132506990682281),(797,127005338452137),(798,576527279267217440),(799,75264044999740253590274205),(800,8412728729037172129949),(802,6715317454404086661134),(803,124806315090073),(805,127008962429102),(820,1035951071812313184),(835,1008909682369298465),(842,1058472918575866025),(888,1026942225639678146),(889,131956831797359),(891,1067476269674070112),(892,1008908577555570715),(894,64874877435929),(895,126456320278555),(896,1008906378531831834),(897,74962256293719262832951494),(899,8412715216040072102030),(901,999920627271442630),(902,75264598474127207283736750),(903,1094477525197996179),(904,1008908577555087382),(905,15704998011),(906,131957100691567),(907,16644882551),(908,50031738748942),(909,1126002723327918234),(910,16644489335),(911,136354878374007),(912,569520126145240954462455267481),(913,8965991420966902775942),(914,1126033512673747122),(916,1085492868750647490),(917,127005338452103),(920,1026919682631098536),(921,279253415614423054),(922,53330005139470),(923,102266796662930),(924,132506990739681),(925,616563056637872157961282125981),(927,819754099771908150),(928,8302034746649273958553),(929,132506252411040),(930,128104850071694),(931,1523835),(933,1085496168560328873),(934,3691249690),(935,58639802126322834567553158),(936,1035951069798907937),(937,7158178969948368552070),(938,16107962497),(939,684612020586602546),(940,12214829175),(941,1040432131183337622),(942,1117015865104736310),(945,1116976278525599832),(946,122059750563975),(948,83571206004825),(950,1013429225385042039),(952,137455262802098),(954,1117015865104982112),(955,1094504467595583658),(956,2048225),(957,549502382632558618),(958,16644833409),(959,109407916974105),(960,132502762291357),(961,131951596937240),(962,8707894651362940936298),(963,126457260597382),(964,68917073707744515891708064),(965,131956831969391),(966,8892123373281232617625),(968,16175112367),(969,1040432130981970062),(972,128658296397871),(974,137454323122290),(976,4058747597217511890961),(977,50031738937376),(978,10469466139),(979,1917051),(984,131957100232815),(985,14564352146),(986,1053965469784858720),(987,15033663581),(988,1126029113016426669),(989,75566719221530528958480554),(990,1080987070167130256),(994,136351657074840),(997,1085496164869308585),(998,1035927975893524519),(1001,103916332482716),(1002,122059079401553),(1003,130307833036972),(1005,137451504312474),(1009,11543978038),(1012,69823804902845402390650902),(1015,6863008500583537836054),(1016,463901001410535438),(1019,103915594293390),(1020,96218677321870),(1022,132506252443864),(1025,1026942225639629000),(1027,132506990682288),(1030,837768498281513018),(1032,132506252296390),(1034,12148146336),(1037,1126002722791047322),(1041,1085463729074946190),(1042,136905573990569),(1044,34087008157721),(1045,1094498968359362743),(1046,1053964372555694278),(1049,517964540789874714),(1051,132506990731433),(1054,32437740716054),(1055,50031738748950),(1060,9224489063168194805970),(1066,450610),(1069,5906153527),(1073,4612217503663067455550),(1075,4722929497701635285054),(1078,8486322025257252274310),(1079,8523413684433464967302),(1080,75566534713553545852207242),(1081,1121528813870399654),(1082,1085496168627699915),(1083,122059750981767),(1084,128657693171850),(1085,995362595576438813),(1088,32439284244505),(1089,63225878470678),(1090,8412728729037776109725),(1091,564568668182836511250043895965),(1094,3691249678),(1096,576527829895200823),(1097,128108541304966),(1100,132505111208096),(1102,9187573055923462799573),(1104,1026919682966675598),(1108,1008905284121591904),(1109,5906251831),(1110,78619242397722),(1111,50031940050969),(1112,4353710854812276670489),(1116,123709823844512),(1117,7158129430352400441490),(1121,576523981604872254),(1124,132503701921952),(1126,10402324512),(1127,1085496718383251629),(1128,517964540790063178),(1129,1080963973643501594),(1131,12214788186),(1132,9039909001651069100186),(1133,63228026224710),(1136,8412526042313250930856),(1137,15772401851),(1139,1818747),(1142,75566792792319196128297106),(1144,129205167038618),(1145,1085496168560591049),(1146,8560329705972183711912),(1147,56826413423925238221193362),(1149,75264561580636860640370904),(1152,12215058455),(1153,75566792796825545340256426),(1157,6346436650215787995169),(1158,1085496168627437740),(1161,563003285842886681),(1162,1126002723327983786),(1163,11745444009),(1164,576527280541982745),(1165,1035926881885814886),(1167,14832787602),(1168,9224214306203972616334),(1170,10469777501),(1171,96218677297287),(1174,1008908581582118970),(1176,1089950282781990928),(1178,127005405601927),(1180,4612194978517701885969),(1186,436899195593809937),(1187,83572548124705),(1188,1040455770549117063),(1190,563016481593212990),(1192,96768768532615),(1193,1062978720112394410),(1194,9224457533572756398253),(1196,128655344132265),(1197,15101296785),(1198,1121528814205984944),(1200,621516630368206037592755945606),(1202,1116992773347287094),(1205,136354475475033),(1207,1053965468308422745),(1212,68723436568605),(1214,563014832191529022),(1215,4612235521361185693788),(1217,544988887132012576),(1225,16175112368),(1227,837753100084912186),(1228,4353895506245625176089),(1233,15033393248),(1234,549502382565310490),(1235,1116991675178483832),(1239,1116996623987441784),(1243,74962256293718159898493070),(1246,96768768688267),(1248,9187573052624927580329),(1253,123709554950289),(1254,564568668182813981154997411985),(1259,9150404786069051392062),(1260,8523413698176957669542),(1261,564568668182832001053346758809),(1262,616566985757479887895810031776),(1264,68917073752787108832157841),(1265,4722915986902551584815),(1267,16175136913),(1268,16711598103),(1271,950361788171845811),(1272,544969643463589913),(1273,132506722246832),(1275,5050916747325275241643025536123037),(1276,1982587),(1277,16644980855),(1280,12483264539),(1283,1067475719784079514),(1284,576523981403177007),(1286,837748698682490902),(1287,100061598187546),(1288,14563295287),(1289,119304729878583),(1290,1121528813870096557),(1294,136345952141401),(1296,131948845293658),(1297,9597018144),(1300,132506856513705),(1302,1035913683047768114),(1305,131948845154351),(1307,132506721820832),(1314,131951865233435),(1317,68916999808162835327156380),(1319,1008908577555275808),(1320,1008859097048997920),(1324,1007675),(1327,12214550551),(1330,6715051742027816812576),(1331,9150287688078612422688),(1332,563016480385097760),(1336,12483518599),(1337,1094506666081501295),(1341,38690238350585756773736480),(1343,119304729878550),(1345,73148240181321486027882666),(1346,16107135088),(1349,1085496168627544240),(1350,128649974784093),(1353,73753441132048326315131060),(1354,53332421304349),(1356,126456051982451),(1357,837755299107913761),(1358,531458844581576742),(1363,85771571437601),(1364,103365905424529),(1372,837768498281513083)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577935 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e0a09fc1f70539 0x240401b842f023e 0x15140188263027e 0xe42017c02f0252) (w 0xde0ae815702b6 0x4a633c85670cfd 0x4fe2a9854f1161 0xaf401781c510e1)) (q (w 0xb8a0b1c2b9001e 0x232424b815f0512 0xae434582bd04c2 0x58e017816303f6) (w 0x1a341038167027d 0x14ec437866b003e 0x194c2eb81630a7e 0xc415e8009056e))) (q (q (w 0x277209fc02f038a 0x118432582df11f6 0x14ec2b081c50062 0x126c1b74163805e) (w 0xbc1aa874304aa 0x4fe09f81630ac2 0x81c2a9854f0475 0x4a4097801f02ca)) (q (w 0xbc29f853b027e 0xd5424d412f8ef2 0x4be1b0812e827f 0x58e2a9854f0479) (w 0xba20c7c03104cd 0x20540f081cd00b6 0x5741f985530aa2 0x134a0c9c12f0a8a)))) (q (q (q (w 0x64c08b813b0812 0x4bc2a9826b00ea 0x168c212848e8327 0x13ac13541bf8a76) (w 0x12fc26080528393 0x73e01888f4839b 0x80c10389150379 0x153c05b823b04d6)) (q (w 0x4bc03a826b0aa6 0x1240e681ce83c7 0xfcc0e281e30906 0x59c092802f07ae) (w 0x126097819304d6 0x13440e681170bf5 0x14fc23f88f5037a 0xfcc0e280310092))) (q (q (w 0x49403a802f07ae 0x4bc0c9826b02ce 0x12601783f3046e 0x6f409781c900e9) (w 0x4940df801f11c6 0xfcc0ac826b02ce 0x64c097802f038a 0x99c09785450092)) (q (w 0x14a024c12f0062 0x1420c9c3650276 0x1d413585530166 0x1240fe819309a6) (w 0x4bc1f983d70a8a 0x14612c82ee8093 0x20dc17782590091 0x7e440340758a8a))))) (q (q (q (q (w 0x14203ac54500ea 0xbc03a849f04be 0x58a028c5450092 0x9ac09280c102ce) (w 0x126024826300a2 0x14635885690d41 0x64403ac1f9119d 0x49601780490a3a)) (q (w 0x109a097c0490321 0x7a0b1c5510a9e 0x91c01d82a70472 0x11541a2816702c6) (w 0x7e424f807512ba 0xc41798125025e 0x1d52017c049005e 0x1243be802f0092))) (q (q (w 0x126480824a805f 0x9b203ac7ef0ca9 0x60c5454125840e 0x45c311412f855a) (w 0xfcc1c181cd00b6 0xc41aa89f30c72 0x7cc3be826b07ae 0x154c01780410a8a)) (q (w 0x7cc40a818e82c7 0x154c01780410a8a 0xfcc249418382c6 0x1df4018805b06aa) (w 0xbc020854503e6 0x60c08b81130aa6 0x60e2a9826b0182 0x205417783551131)))) (q (q (q (w 0x7cc3be81830272 0x154c01780410a8a 0x28540a7416382c6 0xab4130817d0307) (w 0x98c3998180831f 0x76c02d8163022e 0x154c017804103e6 0x60c0c8419385e6)) (q (w 0xc40c982ad04c2 0xbc02081f302c6 0x8c0c741838aa6 0xc40f989930306) (w 0x58c2a9802f0082 0x145444081288307 0xa743c181af0516 0xbc02082ad04c6))) (q (q (w 0x60c0b281630aa6 0x45c06081e48253 0x154c01780410252 0x2e2094c18302ca) (w 0x79c14e40b98062 0xbc02081830252 0x6cc14e41298aa6 0x2e417141658252)) (q (w 0x1d540b28129006e 0x6cc0be403782c6 0x264c0948163055a 0x154c017804103e6) (w 0x60405980ce8173 0x8c179855304c6 0x33e0b180370172 0xa9c06780ed00a1)))))) (q (q (q (q (q (w 0x154c0178041032e 0xdc05c80230252 0x2e4011819102c6 0x275c011c163006e) (w 0xde011855e805f 0x21b2028c0651159 0x10ec00280510062 0xb42e4400581ba)) (q (w 0x47408d85e70d7e 0x1a6c36681170232 0x3bc002802d8c06 0x1b643ad8404800b) (w 0x26c077802d000a 0x1012002c0dd012a 0x249a04ac0dd0062 0x43a015c0710056))) (q (q (w 0x2154332409b80ca 0x9e205cc203042e 0x1448b80b9135e 0x26f403881508173) (w 0x9fc4d381b70fee 0x2e448b869b0e36 0xa3c0168094819f 0x22ec48b81b7134e)) (q (w 0x269a04ac69b0172 0x25413d8917044e 0x25634d8589019e 0x1b9a015c02b0b39) (w 0x26f4032897d03e6 0x14fc37080b90056 0xae04a85610dde 0x1c741f387930a09)))) (q (q (q (w 0x167204ac02b00de 0x1c7c281872b0e1e 0x27ea04ac0950056 0x256015809507ce) (w 0x1c7205cc72b0e2d 0x1bc0ef871702ea 0x25400280b90b3a 0x8c03d40058056)) (q (w 0x1ee3d3807a8057 0x25615080310cc9 0x1cc205cc25f0bcd 0x19942f382530492) (w 0x65c36680c1016a 0x47c05c40cf800a 0xab205cc1130b92 0x44c08b802d051e))) (q (q (w 0x74c06780b90e62 0x254002806d032e 0x13d2016c05b0d9a 0xa3c0548101063e) (w 0x16a204ac15901de 0x57408b809508ba 0x2e60118866812b 0x11a067c023079d)) (q (w 0x902080c117035e 0xfd42de85750242 0x1ee011807a821f 0x5e2094c06d00c1) (w 0x116c2cc41638046 0x5d63bb801e82cb 0x83a0bcc0230449 0x7a0c0c53b084a))))) (q (q (q (q (w 0x13cc00f41838426 0x64626e801e831f 0x7a0c9c53b003d 0x1c8c00f41bd884a) (w 0x726267842a837f 0xffa0e6c4cf0445 0x8c1fd41cf8046 0x796267837283c7)) (q (w 0xff20fdc4cf06ed 0x133c27b41ff8046 0x83e278801e840b 0x7a109c4cf0851) (w 0x212400f42179056 0x88e01188908443 0x2462112c89d003d 0x1c9400f42298046))) (q (q (w 0xee01d801e845f 0x7a11cc4cf1261 0x8c461423b89f6 0x91e267857c8483) (w 0x7a124c4cf0bd5 0x167c00f424d894a 0x94e270801e849f 0x7a12ac70d003d)) (q (w 0x8c50442699382 0x9b6539801e84d7 0x2a0a137c0230859 0x2a4c00f427b899e) (w 0xa6e315801e852f 0x7a14ec4cf0a05 0x8b400f429f8636 0xa9e011841a845b)))) (q (q (q (w 0x7a15ec3e7003d 0x133c06d42c18a36 0xb2e267890281b7 0x6a11ac235003d) (w 0x8c31e401b8046 0xb8e0118a7a85bf 0x27e2174c0230a51 0x25c00f42ef899e)) (q (w 0xbce26788ec812f 0x7a180c0230845 0x8c4f1430b8ee2 0x2be057801e8637) (w 0x110a18fc0230be5 0x8c2764345899e 0x41e083801e8697 0x145a044c089003d))) (q (q (w 0x7a011c023099e 0x7cc097401f8302 0x6060a987ca825f 0x17a21aec509006d) (w 0xa7401b43618b4a 0xdbe177803686cb 0x4221b9ca1d0d41 0x74419940a98152)) (q (w 0x2b408441d190e6 0xdde2928036815b 0xdee2ae84b50081 0x1e1a1c1c0650081) (w 0x10dc166843f058e 0xd3418a82c310ee 0x6d424285610fae 0x2c43ad8644858f))))))) (q (q (q (q (q (q (w 0x1d6c52f43918226 0x2541c881130162 0xb1c3a581410152 0x51c13b827304ea) (w 0x6ac02d806d03a6 0x100419c8877035a 0xb0c1a683150642 0x12142b084a90fae)) (q (w 0x6d42538065036a 0x28843544095890a 0x197c25686608153 0x51e02d87d48283) (w 0xda0d5c11d0bf9 0xa9c32a41ad8f62 0xdba139c3b303aa 0xfc4d242c38a0e))) (q (q (w 0x4d42b980eb0222 0x2fc4c181e305c2 0x1f8a01fc24b0176 0x48c32b42c7883e) (w 0x11f405c8654862b 0x2e638e81d50cce 0x195c2d883f313c1 0x46408e811b0ba6)) (q (w 0xfb42f786530cb6 0xe463b680368643 0xc8408d89cb0b61 0xe421c9c5ef022e) (w 0x1954295839303aa 0xc842f781190ba6 0xc8608b847d0cce 0x7dc55442c7858e)))) (q (q (q (w 0x48c4ed865683ef 0x1f8c14a810b00aa 0xc8408b86530cb6 0xc5202ac2c70b62) (w 0xd9a085c1170e86 0x1bc4085831707d6 0x22142d8865b0ca6 0xb1c19086530cb6)) (q (w 0xfa4035410b80aa 0x196c02a810b062a 0xb1c2d883210ca6 0x3dc08b841480ab) (w 0x154055865b0ca6 0x1d04320410b8642 0x194c32d80f70216 0xc8402a80ab022e))) (q (q (w 0x15616385b1062a 0x2ae12c81af0e7d 0x154190811708ce 0xc8408b80aa80ab) (w 0x45c05e80b88157 0xc8432d865307e6 0x2f608f85b08173 0x2e602a85d30172)) (q (w 0x105c32083630179 0x45c329865b0826 0xfcc02a85d30642 0x48432b40b98172) (w 0x15602a85d30172 0x273205cc50b006d 0x240441f40bd8262 0x92c1dd40f780aa))))) (q (q (q (q (w 0x259448080f70c9e 0x22e207bc3f30caa 0x1cec31f410b910e 0x196c098c3f30266) (w 0xef432042c78ca6 0x3dc09684ab0216 0x3de1f986530cb6 0x24b40ff42c7858e)) (q (w 0x19b454a866e862b 0x65c0a743178be2 0x92c353432182a6 0x18409482ec86c7) (w 0x96412f800c85db 0x187409180148723 0xd76150835c802b 0x321c9c2a1006d))) (q (q (w 0x61e15681870462 0xebe2fa811d0d41 0x34a1d9ca650ca9 0x139411443b58e8a) (w 0x7961c281e48453 0x112a1c2c5a50dd1 0xb6422c43b98392 0xf0e3c886c8877f)) (q (w 0xda1e7c2a10cb5 0x1ce436443d58966 0xf5e21b8435095e 0xf96352852b0da1) (w 0x10cc1eb844d0d85 0x27bc3ce43d7886a 0x2a72185c15d0616 0xfa622683e782c2)))) (q (q (q (w 0x196a1f5c1790ce5 0xddc1f7c0310a1e 0x56c0ab80310532 0xf0c1bd437782ba) (w 0x64c3628377095a 0x23d425b891a86ef 0x55c219815d0082 0xf0e018843502b6)) (q (w 0x1b2425783e90d85 0x10d421983c30f22 0x5740ad829907de 0x196c1bb820702ae) (w 0xdda14cc6730062 0xa661f7829907d6 0x264c19f835b0465 0xfd421b8435098a))) (q (q (w 0x56c0ab86310d4a 0x244c2ee435b82ba 0x92403c82630746 0xf641ad86c912fe) (w 0x82429f86a50d8a 0x55c31885250532 0x1e1203cc15d02b6 0x10dc21983c3095a)) (q (w 0x9241f280368493 0x9261f780650d92 0xa661fa826305a1 0x2ae41f784d50d49) (w 0x81c0ab815d02b6 0xa6412386730cb6 0x1e401882490616 0xf0c3d0891a80f3)))))) (q (q (q (q (q (w 0x7840f9804111ea 0x1944f389930b7e 0x55c219815d00f2 0xc432d843502b6) (w 0xc41e7803680f3 0x4fc36484ad07ca 0x4fe1f780790d6a 0xc41e783ef006d)) (q (w 0xf9c1eb415787ca 0x19cc11b820702ae 0x196c09f86c511c6 0x1ad41f98031079e) (w 0xab203cc3ef00f2 0x1ac2d4413f851a 0x69c35b415780f2 0x10c026810282b7))) (q (q (w 0xd5c09b84188087 0x40e09386ee809b 0x1ef2093c633057d 0x4de19b833d07e6) (w 0xaec0aec07908c5 0xc40628099123e 0x1aac25786a6834f 0x161c10f8184848f)) (q (w 0xa5c07c8059045e 0x249c1a481b1091a 0xd9c3b2806112a2 0x4dc1848193034e) (w 0xc06280b100ca 0x3240108029004e 0xb240fd891f0062 0x2641ba8387059a)))) (q (q (q (w 0x69e0f98950830b 0x3e45068117024d 0x1041ba8389059a 0x1ecc48f87fd00ca) (w 0x1ff40d3806111c6 0xc0c287b3123e 0x26401880c50192 0x108411a40418162)) (q (w 0x7bc261853508a2 0x1844a88927060a 0xc184833d066e 0x1e40108029004e) (w 0x3140c287fd0082 0x247c3d980310192 0x2641ba82cd03f6 0x9c17681768083))) (q (q (w 0x49e17286d881f3 0x5de35782e50d41 0xeb41ee80eb01cd 0x14ac1ce83cb07a2) (w 0x186c34186b30d82 0x49a073c6a10d7e 0x40c1ce4127895e 0x2c40bb812710c6)) (q (w 0xfe437441038a16 0x39c08186ab0dce 0x3d4237850b0162 0xcf419f82fb0612) (w 0xc1b480650eca 0x840148027002e 0xde416682c903f6 0x13407c8375070e))))) (q (q (q (q (w 0x31402087b3123e 0xe01880990192 0xc03081f112a1 0x1ecc48f8041009a) (w 0xc404c80c9018a 0x5e09085d48007 0x8603c81990721 0x2382013c05500e9)) (q (w 0x128a014c0790a66 0x2a340f1404183f2 0x26603c82d2809b 0x1c0a058c0790f11) (w 0x1e438340c580f2 0x4603c80108193 0x1a006c0790019 0x1e4378400780f2))) (q (q (w 0x31e03c80c681cf 0x200a07ac0790e51 0x1e447040f980f2 0x49e03c88a08207) (w 0x27820bbc0790349 0x1e402b418580f2 0x66603c8a4a80af 0xa7a0d2c0790e61)) (q (w 0x1e432041a780f2 0x34e03c80d283f7 0x5f210fc0790581 0x1e42a1417d80f2) (w 0x92603c830c845f 0x30a14bc07906f9 0x1e410e40c380f2 0xa6603c8476843b)))) (q (q (q (w 0x15aa14fc07908b9 0x1e415442c180f2 0x8ae03c822a8553 0x12aa033c07900cd) (w 0x1e44ee42c980f2 0x11603c8044859b 0x1aa168c07913ed 0x1e405e406b80f2)) (q (w 0x42e03c810a817b 0x61a098c0790261 0x1e41da418780f2 0x20544ac810280f3) (w 0x4f609e86a085a7 0x195c111c2a10445 0x12b410d803105cb 0xda176c6b90d76))) (q (q (w 0x37c35087b7019e 0x99c01485f7019f 0x195c15086b90eea 0x1b0433782830062) (w 0x2054097895906e2 0x37e17681f3055a 0x6cc06f895d0319 0x256437b88a9098e)) (q (w 0x7cc1568815025e 0xf5206fc03105da 0x208a176c6b70cd2 0x2cc17683330a3e) (w 0x1ae40be82630bb6 0x45c01886570542 0xbb610d81f301be 0x176c059838d076d)))))))) (q (q (q (q (q (q (q (w 0x1b02182c8a904b2 0xc1432b413d827a 0x60406f8031022e 0x37e09e866f03e6) (w 0x14cc2fb8285019d 0x4f433780df0f8a 0xa8435c86c10436 0xc417687750cae)) (q (w 0xc41c98656819f 0x86c35c86bb095a 0xc432b850f019e 0x32c04580cc819f) (w 0x304157408b861e 0x37e0d782d28197 0xa2065c50f0195 0x4f60f9825f04b2))) (q (q (w 0x119417b8169069d 0x7cc2bb817c82d3 0xa160bb83be8303 0x1942107c20f0131) (w 0x1de2065c0cb0062 0x14fc0e442a18326 0x1c6c06942af8412 0xb4e0d1839b1242)) (q (w 0x1d5a176c1e30e21 0x3b43d2817d0a66 0xbde2ac8207107a 0x7c0c4819b0205) (w 0x155a00fc269037a 0xacc1ce415382a6 0x2e603280b88313 0x14ac10c826f0d81)))) (q (q (q (w 0x194143803684d3 0x1d642d286568567 0xb5442d43058a1e 0x8ee0de823a8617) (w 0x51410f83310735 0x1b6a0a2c235048a 0xdec25b86e304aa 0xa843d3430d838a)) (q (w 0x54c0f586aa8693 0xd3e353820b095e 0x7c0cd81bb02e9 0x16c06e82d2803f) (w 0x17120bac88d0e9a 0x6741a241bb8246 0x19408842918522 0xb4e25b802a8223))) (q (q (w 0xaa0d6c0650359 0x96430443458e2a 0xa843d8435b84be 0xda61de81fa86cf) (w 0xda1bac0651331 0xde032850f150a 0x2f41ab824912b5 0x178c2fd811f0b8a)) (q (w 0xeec33c80130d56 0x42c0738298817b 0x2f600980bd0592 0x1032124c3690591) (w 0x42c12485e30182 0x2f402d806d0b8a 0x194009803706ce 0xdc0188660806f))))) (q (q (q (q (w 0x2f6124810a806f 0x178c124c0651051 0xdc0968117014e 0x2f201bc3f30776) (w 0x284433040bd825a 0x1aac01b836d0062 0x4b61f9810a806f 0xf0201bc0370026)) (q (w 0x14fc0ba42c987e6 0xde099803682eb 0x234a1b3ca7f1395 0x6142e2811b0062) (w 0x29142ff801307e6 0xc442e24185806e 0xc433085ff0d56 0x4e420b8357006e))) (q (q (w 0x16c16a83368623 0x39c07c820d10b6 0x30418883a3077a 0x291400980310cc2) (w 0x39e1f98185006e 0x178c2ff88af0d55 0xde0738065006e 0x1d3409181f70b89)) (q (w 0x17fc12f835b0456 0x1aac01b86bb152a 0x1d32073c0310cc2 0x1aec07385e30242) (w 0xde0188661006e 0x452073c0650225 0x19411e40f980ca 0x456032823e8227)))) (q (q (q (w 0x25320c2c06510c5 0x32c000422b80ca 0x8f606585728003 0x90211fc0650fd1) (w 0x1944f8424180ca 0xda606583e08623 0x9ba135c06504d5 0x194048426f80ca)) (q (w 0xa9e03282a68123 0x6a046c0cb0119 0x194171401b8196 0xc06032830085c7) (w 0xd0a18fc065063d 0x1941a5434380ca 0x4d606581348697 0xdba1b2c06506c9))) (q (q (w 0x194161436f80ca 0xbe032802e8587 0xfe0658065007d 0x9a2045c0cb0115) (w 0x14e400d406580ca 0x32e1f9858a8037 0xbc2044c2090111 0x143c08a42698a02)) (q (w 0xb3616882cc85e3 0x512014c25f0051 0x56414841458ac2 0xb4627f83748523) (w 0x6a1b5c50706d5 0x141c015401b823a 0xdde3cc802a86eb 0x17f21bcc0c10281)))))) (q (q (q (q (q (w 0x14bc015437d895a 0xe263a3802a870f 0xd3424e8307020d 0x1984053874c820f) (w 0x64075808a860f 0x26c39a81e3039e 0xec40598121019a 0x132c0c582668033)) (q (w 0x242a045c1f3102a 0x15d408b878104be 0x97c31240cd87ea 0x45c0918259035e) (w 0x12c41c183f50aea 0x3ae55380cd0376 0x62e25680390d25 0x9fa07fc0ff0cc1))) (q (q (w 0x6c62b081b1036e 0x242a0ddc2070df9 0xab413fc1f103ce 0x2a6a1c6c11704be) (w 0x20540818295024a 0x45c12f8283053e 0x97c13f80310156 0x14241b740ab80c2)) (q (w 0x16da13fc055024b 0xd0c2ff429f823e 0x47445443438c0a 0x1b40f443918b32) (w 0xeb60b081148727 0xec635d811d0bfd 0x2400780130029 0x7e406688a8876b)))) (q (q (q (w 0x52066c1fd057e 0x8ea003c007001a 0x2a641c340158326 0xe1e03683828477) (w 0xede02d87f10705 0x16820fac1f50705 0xa56149829504be 0x97c12c81f70b41)) (q (w 0x4842f041f7852a 0x3ac01541f783ee 0xc42b787a703ee 0x13602681ab8356) (w 0x1b820fbc2d30705 0xa5602683a904c6 0x2341cf82e1039d 0x76a046c3e306d2))) (q (q (w 0xb4e0f981d10682 0xa541fa896f0099 0x9a616a8268809b 0x12b41c1839312dd) (w 0x169c2ec82a70962 0x176a14ac5db068e 0x1da42ed436983fe 0xe4c0c285da8727)) (q (w 0x25aa0c2c5d90a0e 0xdec4b7425184a2 0x1f6c2e782910b12 0x25ac1d18561104a) (w 0x13242fc43bd8bae 0xcfc14a81b1140e 0xef446c83690b9e 0x173441f899701ba))))) (q (q (q (q (w 0x176c1ec809b01c2 0x176412889010726 0x43c4b58261030a 0x174a0c2c5db12d6) (w 0x94610c80310446 0x12c414ac01f0705 0xc43d185d286d3 0x16ac04d43938bb2)) (q (w 0x7ac1c143bd8ac2 0x17e412a84de877f 0xdec25884b712de 0xef410f85890706) (w 0x9842eb85611202 0xe4c4cb803112d6 0x6162ed818504a2 0x612128c5890705))) (q (q (w 0x6162ed896b021e 0x176a1c9c1970705 0xeac0c243c1821e 0x15b413086268787) (w 0x2940c243cb808e 0x14ac11140a58786 0x1a8401886570d82 0x88c02a43cf8786)) (q (w 0x25ac1e5883e8447 0xf0c0c280b50d42 0xef605a83bc87ab 0xf0c1ea866f030a) (w 0x65c0ce87b487af 0xf7414582ca87bb 0x98445442cb8ac2 0xf3c4b583d70596)))) (q (q (q (w 0xc41e183d50cde 0xb2e4b583c30796 0x33c0f3801f02a5 0x2942b68046803f) (w 0x9842b0825b043e 0x25aa052c2cb12d6 0x37412443d584b6 0x206a15ec2bd0493)) (q (w 0xf7415e8657119a 0x6142b083d5043e 0x98405283c3079e 0x87a052c96b0596) (w 0x294023825b0ada 0x15844b582cb04c2 0x5be1e9816e814b 0x292017c031005d))) (q (q (w 0x6163b180a587e6 0x1ac215ec0a50495 0x2d40c282bd0c5a 0x1954441866c830b) (w 0x941c142bd8496 0x86e10d802a804b 0xb2e018871d0711 0x8fa1e1c26f0d5d)) (q (w 0x19c400c43cf837a 0x20fc00cc64f0c1e 0xf5e3bf823e87ab 0x199433e80b704ad) (w 0x1a9c21e831084af 0xf542d682d5079e 0x61412b890100ea 0x146212bc2cb0062))))))) (q (q (q (q (q (q (w 0x1f422281dd0656 0xdec16a81f3047e 0x2a4354820b0b5a 0x24041ed807507aa) (w 0x8fe12b82cb0062 0x51212bc26f0ca9 0x3440df4145837a 0x8d416e832d002a)) (q (w 0xe0a00ac1bd079e 0x54180817505a2 0xf0c12b826f0d02 0xc438e81851202) (w 0x1dfc1e740d1847e 0x1c741374175816e 0x34403d41bf8062 0x1aaa068c0310e3a))) (q (q (w 0x12dc2578383052e 0x1a040c281750d4e 0x5d601886550d5e 0xaa40d389350e9d) (w 0x28a43db812f03e6 0x1aa410581e306f6 0x6fc34081750152 0x614052823f01a2)) (q (w 0xe741e4874c81a3 0xf3a0bac0b70d42 0x2dc38841a784d2 0xa5c35d41bf8cae) (w 0x1adc25b84af0706 0x195c0158685002a 0x1ed200ac71d0d7e 0x6fc00a823f819e)))) (q (q (q (w 0x195c05b81750056 0x1c740c280a501a2 0x34609080158062 0xe0c35d83590115) (w 0x1ada0bac4b7095e 0x45c2ba8175034e 0x1afc05b89a30056 0x1c7400a805501a2)) (q (w 0x86a00ac1850062 0x1c740688015047e 0xd8200ac3f30062 0x29402440b7814a) (w 0x12600a80310bb2 0xa0c14682d70ba9 0x45c2ba802b033e 0x2a542e680490b4a))) (q (q (w 0xfcc2ed85d90432 0x158401885d30bd2 0x542f38501014a 0xfe01f88da802b) (w 0x7401e830f0311 0x26c07381e305c2 0x1a8c01186a10872 0x232011c24b0c2e)) (q (w 0x185c35186a10002 0xf41768a01078e 0x7404d839d011e 0x2941de80e7073e) (w 0x92c336401d816a 0x1a9c4aa817e807b 0x58408940498416 0x16bc1b48678811b))))) (q (q (q (q (w 0x434181820e811f 0xcc41cd80d2816b 0x29415840d1848a 0x8e283802282eb) (w 0xc120bfc25b0029 0xea0c2c26f0062 0x6f401dc29b016a 0x1a0446b802b0f4e)) (q (w 0x15840bf821f030a 0xc4480802304c2 0xb92011c0a5002a 0x195c287806580ca) (w 0x8e01880230d42 0x1e9c3a3824911e1 0x9bc00e802b0b02 0x5413080310a16))) (q (q (w 0x194350401d8046 0x8c018850b003a 0x15dc1dc401d87e6 0x11841c081f9064e) (w 0x162417b803c8047 0x8c519838303ce 0x1a0432a817f0b02 0x2942b0826102ea)) (q (w 0xc4480801d002a 0x424538817a8047 0x364112838b071e 0x3d424481c108a2) (w 0x28dc26383270656 0x11841c08a1503f2 0x1584116801504c2 0x20fc04740658062)))) (q (q (q (w 0xc4480801500ca 0x2d602686b8811f 0xc417a837b04aa 0x6f420e803a81b3) (w 0x13425683848077 0x36401d87b1003e 0xc400a80a50ac2 0x15840bf821f011e)) (q (w 0x540118261003a 0x2a45198294803f 0xec06c80648077 0x98400f825b043e) (w 0x7400a85610046 0x8e4118382803f 0x7cc081824b0091 0x9841b184b70706))) (q (q (w 0x84c00a80a50ac2 0x195201dc0311202 0x70c0f6824b05ee 0x5405280d1050e) (w 0x1c5401889010426 0x54a024c03b0de6 0x1bcc024806583ce 0x5fc018803b0e2a)) (q (w 0x131a01dc01f003a 0x54c0da84910652 0x7e4018834f029e 0x1adc2d286a68093) (w 0x1241c184b7061a 0x5fc10f8031014a 0x9842b0801d003e 0x53a024c03b002a)))))) (q (q (q (q (q (w 0x1c54379819b03ce 0x5fc10f80490062 0x7400a856104c2 0x761f9803b003e) (w 0x7400a810f0795 0xc4032401d87e6 0x4d417f823c803f 0x176405b85da8077)) (q (w 0x7400a83c1003a 0x1be4350401587e6 0x126060803c803b 0x1fda032c1ef02d1) (w 0x2a2047c7b90662 0x2de0a080a58f46 0x1b8206cc35f0799 0xc82087c6d90966))) (q (q (w 0xb1c2f7413583d6 0x195c49283cc82a7 0x1d34018836d05de 0x20f433641698bda) (w 0xa142f6816914be 0x5409e81f300ca 0x28c32b40658062 0x14cc39f40a38062)) (q (w 0x193c05185ef04b2 0x2032051c031002a 0x964299816984be 0x28c06087a30af2) (w 0x1eec19b40a3802a 0xa241f884570892 0x162434a86470332 0x158416c82db0346)))) (q (q (q (w 0x297c2bc4175802a 0x97c2c0417b8062 0x28c0bd82590a66 0x19400a81750147) (w 0x20540f480d280cb 0x5412f81f10252 0x1e008800682eb 0x97c2c382bf0a66)) (q (w 0x45c0ba817b802a 0x96400a406580ca 0x1961f9806482eb 0xc43db877b141d) (w 0x4f42f680650a5e 0x65c13d417f802a 0x5fc0bb878d04b2 0xc400a81f3063a))) (q (q (w 0x16ba0bbc0650392 0xdd405bc031016e 0x5de0bb80650a5e 0x36a0bfc9390b61) (w 0xc42b0828b032e 0x6260ba8198830b 0x96414681a501b5 0xc400a85610312)) (q (w 0x5b40f689d881b7 0x7240bb818501b6 0x2ac1c640db80ca 0x14bc00a80cf01b6) (w 0x5423383f300ca 0x1984257865c80cb 0x18206dc74d0157 0x40a051c0150146))))) (q (q (q (q (w 0x205439081778366 0x5ec12f81f109de 0x540308031022e 0x1e416f802c8313) (w 0x98406880cf121a 0x7cc3db878d02aa 0x1840c28213027a 0xb6c1a2402d802a)) (q (w 0xb400a80610426 0xbbc03281890146 0x17ba016c3f30a0e 0x182c32b864f0036) (w 0x26c0608a5f0cb2 0xc5c327401b8bda 0x1e61be85fe80cb 0x87a051c0310035))) (q (q (w 0x5d4051853304be 0x54030802d0ac2 0x205426b81028147 0x5ec12f81f10252) (w 0x34600a8061022e 0x14cc10f40a38146 0xb400a856104b2 0x1d741d48a668253)) (q (w 0x1edc0aac1e306e6 0x15c27141758062 0x64404e800301e6 0x60c210844f0106) (w 0x542b08159046a 0x23c2104003805a 0xb42b08089049a 0x16440794057832e)))) (q (q (q (w 0x138c0a781b1036e 0x158410f819700ae 0x540308003005a 0x56c01540038146) (w 0x2bc0c7817480af 0x22606880a3005a 0x15842c48263049d 0x552047c02d002a)) (q (w 0x1584044821f04c2 0x54030808f0062 0x28c3db80d1005a 0xb601681448113) (w 0x23e00a825f0251 0x23c0168089019d 0xb600a80610146 0x23c016825f0005))) (q (q (w 0xe1f9801500c2 0x615a80010b35 0x143c00ac3490055 0x1860018236805b) (w 0x226001870b1059 0xc22f83590485 0x2761718656811f 0x3e2051c3d30a95)) (q (w 0x3f402a40af80b6 0x3ce25882a681a3 0x158a094c31b0705 0x50412041458006) (w 0xc31741558cbe 0x5d600188e682b7 0xd4c001848b01c5 0xcea071c00306aa))))))))) (q (q (q (q (q (q (q (q (w 0xc16a8399015e 0x97413282c0815f 0x19b4119867e82f7 0x616286802a8307) (w 0xdc20c4c0cf0705 0x51c0e7418f809a 0x51e185800301ce 0xc428381790c9d)) (q (w 0xc41924125824a 0xc44f4402f805e 0xc403a402f805e 0xea40a3402f805e) (w 0x1a820c8c02f0182 0x20fc3578191002a 0x304018871d024a 0x64433e4015805e))) (q (q (w 0xb43374191802a 0xbc09280150322 0xb613185d8802b 0xb40768263132d) (w 0x4c400e81470756 0x26c02d85ed042a 0x5401780c101ce 0x1d741d940158006)) (q (w 0x3f4016c3f50062 0x4960a6867e805f 0x19f433683190cf2 0xbe1fa8015005e) (w 0x187c07683d70bb1 0x8dc05241478182 0xc0178015005a 0xb411b85ae805b)))) (q (q (q (w 0xb60018015005e 0x1954314836d01b1 0xaf206cc031005f 0xc441e861f0752) (w 0x542aa80d90182 0x53418c803c829b 0x542aa80d90182 0x183435840d987ea)) (q (w 0x1320a6c6af0bb2 0x36400a837b046e 0x274333404d8006 0x2761fa80310caa) (w 0x51c22287c50645 0x15e409e807d0e9a 0x8dc0f980c10062 0xc01680d9009a))) (q (q (w 0x642ea404d813a 0x18433b837b027a 0x13433e866d00ca 0xb41fa80150062) (w 0x4f42f6401981b2 0x178c0b7815c805b 0x1aac33c86930376 0x156401886bb0cc2)) (q (w 0x541c184b10032 0x18a405187fc809b 0xc40ea86570caa 0x16e414c82c880c3) (w 0x17d402d805f0266 0x1a842c2835501ce 0x1841c180c10f46 0x19600a8019009a))))) (q (q (q (q (w 0x175411780670545 0x19bc001867f0452 0x23c03080650cfa 0xe0c00c8015009a) (w 0x195c150865e809b 0x8bc099805c80c3 0x19da02ec00306aa 0x13403086a90f46)) (q (w 0xc400c801506f6 0x1941508a4e80cb 0xc41bd804d00c2 0x199a026c019002a) (w 0x195407b85ef02d6 0xc432786650cae 0x19600c80fd00c3 0x19e00180bd0af1))) (q (q (w 0x19c2ea82290cfd 0x19ac33e866f0182 0x18600c806100ca 0x19632b82a10281) (w 0x5400c806114a2 0xa8405240678062 0xc400c806500ce 0x19ba032c01500c2)) (q (w 0x5403285af0542 0x2042032c0610032 0x146426484470902 0x8dc067835513e6) (w 0x134030806503e6 0x37a00cc0030032 0x12c4183404d8266 0xbc32b40618706)))) (q (q (q (w 0xbe01880150aaa 0x16041a3825905d1 0x30441f86ab0b72 0xbdc0f881e70e22) (w 0x184130802f0182 0xbe00c8031002a 0x15e429982591019 0x193c060803d132e)) (q (w 0x984017866f0062 0x6400a803100c2 0x19544f4883e805f 0x16142fa403d8062) (w 0x3043d186810262 0xf600c802f007a 0x19ac32781310789 0x64018802f007a))) (q (q (w 0x72416984da805f 0x2404506403d8062 0xe0c4f3803104c6 0xbc230803d0302) (w 0x8dc05b402f8032 0xf60018015005e 0x2d451480970b41 0x96c018837b04aa)) (q (w 0x208c511802680c3 0x98c0be83331202 0xc403081f30302 0x6401e802f002a) (w 0xc400cc223002b 0xc413f8014804f 0x9e3a38026805f 0x30407c81c705e1)))))) (q (q (q (q (q (w 0x9c25880ff014e 0xe0c018801500aa 0x1c0f88102807b 0x45c0d7825904be) (w 0x18601880d0800f 0xc6433c81250cdd 0xbc030867d0cda 0xa94081402f802a)) (q (w 0x98412d86870202 0xf400a802f04c6 0x256c1ab8298805f 0x46c1a1406580da) (w 0x1a044a385b9017a 0x97c0af40678006 0xc0d780bd04b2 0x25e509805480fb))) (q (q (w 0x1f4085829f0bad 0x22e204ec003022e 0xc408b809702de 0x175405e85f08147) (w 0x19ac2d9811f0236 0x28c03340a58006 0x45c01e8065014a 0x1362033c015005e)) (q (w 0x2de34085b90262 0x274068c2630b51 0x19403380b7012e 0xc408b803d005e) (w 0xfdc125402f802a 0x6ac3da403d9066 0x18400a406786f6 0x25e131831880c3)))) (q (q (q (w 0x25c018804900a9 0x54030866f002e 0x25e405e85f48093 0x80412586b1128e) (w 0x45c3a181950746 0xc402a82070182 0xe8c3a140978006 0x15406081170496)) (q (w 0xbc024866d0062 0x652017c01500c2 0x45c05280498402 0x6ac35c40618cd6) (w 0x3de29b818e81b3 0x29c01b873704a5 0x9b43d884b10326 0x29e01780310706))) (q (q (w 0x178c0ed80210b2d 0xdc03681f100d2 0x3b409080eb095a 0x8dc05480cf01b2) (w 0xbc00a8027014e 0xd2c06c40218006 0x15407b83830a1e 0x772013c031002a)) (q (w 0x83401bc05b011a 0xc402a850f0182 0x9c017823680d3 0x1b43fb40278006) (w 0xab406f87d3057e 0x8401381f3046e 0xc0178015022e 0x107c12c81688043))))) (q (q (q (q (w 0x48c2d980171536 0x8601080150cde 0x15428787130359 0x49a013c031002a) (w 0x834034805b04b2 0x154060807d0bda 0x5408b80210062 0x102c0c3804280d3)) (q (w 0x20406481370526 0x22ac1858127015e 0x8341d1805b10b6 0x3b402681af013a) (w 0x30403489470b52 0x84032803100aa 0xc00a8117004e 0xc43898018804f))) (q (q (w 0xbc15080268033 0xc2c05840278042 0x1d0c0b888f30746 0xc402a811706aa) (w 0x8401380150006 0x9e001802f046e 0xa8401385af0031 0x9c0308021005e)) (q (w 0x5e200ac0150042 0x59c08940199532 0x9e01880b88043 0xbe07b80150e2a) (w 0x98412d81010b9d 0xc400c404384c6 0xc0178237002a 0x540768247009b)))) (q (q (q (w 0x1a401880da80d3 0x2026c015009a 0x5401340018286 0x9e17e802680d3) (w 0x91c076803d046d 0x30400a802f00d2 0xc018804d00aa 0x9e52c8015004e)) (q (w 0xb6018802d0a59 0x143c0f9803701cd 0x1d3401380ed005a 0xbe0188628805b) (w 0xc4480813d0035 0x9c016802f0136 0xd6403684928037 0x143c18d402d8006))) (q (q (w 0xf601780378706 0x1361c189450b61 0x16c1ac80850671 0x199c02687190006) (w 0x6c01b803d0caa 0x6e0138031016a 0x4f40a681f302f9 0x3b400a801f0bda)) (q (w 0x6c11b801b004e 0xbc01bc74d0006 0xc43f18900805f 0xdc00d801f0136) (w 0x1bfa017c02f002a 0x1f3408a4037896e 0x3b4060850f0706 0x1e0448d403d840e))))))) (q (q (q (q (q (q (w 0x28b4095825904be 0x81c0b184b70bbe 0xbc01383830166 0xc401e809b002a) (w 0x110201ec015005e 0x1bfc3e685b90096 0x39c031805f0002 0xdc23a80150062)) (q (w 0xe0c07680e901ca 0xf406080150a1e 0x26c013801b005e 0x12dc00c40018182) (w 0x411b83830cba 0x6c0188015005e 0x6600e80018006 0x6400080310e01))) (q (q (w 0x25640bb814e8003 0xc40f982ad102a 0x2d40948117002a 0xc400a850b004e) (w 0xb42ca40198002 0x7cc00f88150206 0x1a200dc031022e 0x6400d8383006e)) (q (w 0x7600a80270002 0x21c17580350f0d 0x8041ac89e70676 0xc08b87510b82) (w 0x142c106805b0042 0x7e01880550182 0x6400d8383003a 0x401380150246)))) (q (q (q (w 0x33c01083828033 0xc402a80c10a16 0x17c00f40218d6e 0x7400d8383041a) (w 0x15406080190042 0x9c00a80310002 0x19f2000c00311ce 0x143415940198122)) (q (w 0x6e0008031002a 0x401880150309 0x175409e82aa803b 0x6c018864f0166) (w 0x19d400e84b70706 0xc5200fc001002a 0x7c02d8493067e 0x193c05985d5027a))) (q (q (w 0x12dc1c181f30cde 0x6c00a8675003a 0x7e00180010062 0x16c249833f0305) (w 0xe0c0f9801f01ce 0x5433a801d096e 0x6c000866f0062 0x1c0fb401b8006)) (q (w 0x19d400d8a9b002e 0x19bc01880150a1a 0x600188e70002 0x1e01880c10c9d) (w 0x1c2bc81310031 0x5433a866b0002 0x5e001867911ce 0x2a6406080ab0055))))) (q (q (q (q (w 0x5a00cc0150062 0xc400c807501fa 0x5e3a38003046e 0xc1aa803100ed) (w 0x4cc14c815a8033 0x39c2f6805b141a 0x1c00c83830136 0x5400b800106aa)) (q (w 0x1ac0188900800f 0x400b803906aa 0x3f4314401b8006 0x6c04d401d8062) (w 0x6a2003c007003a 0x13244a981f90196 0x1c24e83030032 0x5c0008355002a))) (q (q (w 0x7841db8298800f 0x4c402984150116 0xe41aa80310266 0x17b431486ff0006) (w 0x26c00080150062 0x41c1aa806b1202 0xe400380150326 0xc0188001002e)) (q (w 0x19b41b380a4800f 0x28c1234017822e 0x400a801706ba 0xc400380550182) (w 0x404b8060802f 0xc11b8017000e 0x661ae8192802f 0x15400c835d0459)))) (q (q (q (w 0x1e00b8031000e 0x5c00380390f15 0x1e0ba8001002a 0x27cc24981d70319) (w 0x5401881f30a32 0xc0008355000e 0x661ef897e802f 0x1c54018850b0711)) (q (w 0x17200dc007002a 0x1c0018133059a 0x104200ec01b0002 0x10540448299065e) (w 0x5400183550e86 0x1e00d8001000e 0xe0c3a680fb0c9d 0x17b400d8031002e))) (q (q (w 0x1c09d8117003a 0x3b434040018002 0x83402d8214800f 0x1c01886530182) (w 0x600180010cd6 0xcea003c0030669 0xc20a40158006 0x6e001833c802f)) (q (w 0xeea00ec0030671 0xc1d2401f8006 0x9e00184108043 0xb9a017c00311c5) (w 0xc16740358006 0xe60018080806f 0x117a01ec003045d 0xc189404b8006)))))) (q (q (q (q (q (w 0x1160018044809b 0x90a027c003009d 0xc0ab40538006 0xe00180bc80bb) (w 0xe0a019c14b0065 0x1c41c1405f8346 0x18e0e2807280c3 0xe0a034c1d90705)) (q (w 0x7cc1c1406b83de 0x1c60ef838280db 0xe0a039c1a10705 0x1bc1c1407583ae) (w 0x1de0e9838280df 0xe0a03ec16d0705 0x7143d8408183ce 0x21e3fb8382810b))) (q (q (w 0xe0a044c7f90705 0x11b41c1408b8c6a 0x2460e284da811b 0xe0a04bc4690705) (w 0x34c1c1409b831a 0x20e0418382813b 0xe0a051c17d0705 0x72c1c140a5852e)) (q (w 0x2ae3958382814f 0xe0a057c21d0705 0xaa41c140b188f6 0x2d64a483828167) (w 0xe0a05cc4e30705 0x141c140bd85b6 0x14e0e28052800b 0xe0a064c7530705)))) (q (q (q (w 0x26dc1c140298052 0x33e09a83828197 0xe0a069c1d10705 0x18ec1c140d9825e) (w 0x19e0e2806681b7 0xe0a047c1c5011d 0x10c1c1402d805a 0x19603283828087)) (q (w 0xb206fc299002d 0x214015402d83ea 0x3a60c5868e81cb 0x5206fc35501bd) (w 0x12a062c0c506a2 0x72025c05306ae 0x141c18f401d90ea 0x3ae38a823a80a7))) (q (q (w 0x2021c1210085 0xa2400040ed8422 0x3e6147800081ef 0x207dc53f0001) (w 0x17c00040fd833a 0x3c6078800080bf 0x207fc2770001 0x3bc0004101851a)) (q (w 0x40e13e800081df 0x2083c2810001 0x824000410b84f2 0x48e1c98000823f) (w 0x2039c0730001 0x9d400041258516 0x4a61388000824f 0x2095c2170001))))) (q (q (q (q (w 0x2324000401f803e 0x4ce4788000825f 0x2017c02f0001 0x23dc000408b8116) (w 0x2360468000826b 0x209bc5b50001 0x41400040838106 0x2960528000820b)) (q (w 0x209dc2510001 0x101c000413d85e6 0x2ce05980008287 0x205cc0b90001) (w 0x1c6c00040bd817a 0x160028000828f 0x2064c0c90001 0x4fc00040cf819e))) (q (q (w 0x36606c8000827f 0x20a5c2af0001 0x22404e40018522 0x10e02181888113) (w 0x27638a871f06dd 0xbbc10980bd0689 0x24320a6c01f1532 0x1ea0a7c0cf0136)) (q (w 0x43a03dc71f005e 0x1694105410f8752 0xbc03d8491021e 0x28e03680a280f7) (w 0xe616a805b0071 0x53403d80cf0145 0x1ec334805680f7 0x36202bc02f0f4e)))) (q (q (q (w 0xbc0a68057022e 0xea401f40578062 0x1ee1c3808c807f 0x2f4057809b13e5) (w 0x3ec02f8083028e 0x15c075808d8426 0x2be480836a8137 0x1d403b88930115)) (q (w 0xd54071803700c2 0x48c02b808d0136 0x18611381cc806f 0xdfc43a80270ff9) (w 0x53c0358355008a 0x23401b809b004f 0x3840a9403780ae 0x39c088888d14be))) (q (q (w 0xde01b801e808b 0xdc035c0ff0289 0xbc013809c806f 0x15a013c03700ae) (w 0x9e013811f0ef2 0xc2201bc02f01d5 0x1ff44b08021009a 0x216a010c35509f2)) (q (w 0xe8c05c80450072 0x2e43bc802104e6 0xbc01b8057004e 0x1940684021803e) (w 0x9c01081170262 0x2ba010c03100ae 0xb5403e80c304b2 0x724091804f0196)))))))) (q (q (q (q (q (q (w 0x9c03a8172804f 0x7c01080830392 0x3dc09280c2804f 0x42c0a580b108e6) (w 0x9e0108027020e 0xde01381270289 0x2f409981470291 0x4ec008403981f6)) (q (w 0x8406d8147027a 0xde412580a8808b 0x13e29783a90056 0x96406282d5015d) (w 0x734037804f0312 0x94013829d0066 0x36c01c81c9000a 0x622012c0370042))) (q (q (w 0x1f1402782ad0272 0x9407680110102 0x36c01c829d000a 0xdc02281290042) (w 0x282012c01f004e 0x3d402c80ad03ca 0x48c0168619069a 0x324081809500e6)) (q (w 0x8c404a84c9016a 0x2cc12c82270206 0x28a406c806d034a 0x72409180250042) (w 0x3ec022402780be 0x2cc06c402d804e 0x8401280a70216 0x26201bc02d004e)))) (q (q (q (w 0xe5417c80f50082 0x4e401480d707da 0x31c102826701aa 0x184113809f0126) (w 0x9405380d900da 0x9601680270042 0x196432a803f0cad 0x9401b40278c16)) (q (w 0x1d340aa4025803e 0xb601280dd0053 0x9e3a680270cc9 0xb201bc06b0049) (w 0x3c4019402d805e 0x9a019c02101de 0x111c00e40278a5e 0xd540288071002a))) (q (q (w 0xb401280dd004e 0x560178021006e 0x170c2e280190b95 0x46c03285b90472) (w 0xcc1a1811d0312 0x14017852f022e 0x5401b80210156 0x29406c4005804a)) (q (w 0x7c00a8117000a 0x560a58144800b 0x692002c0310009 0x14091809704b6) (w 0x6602f81c90042 0x1e200ec52f06e9 0x740a080a908f2 0x21c0378150803b))))) (q (q (q (q (w 0x18c40b28580804b 0x40401286090b42 0x2c407d81350506 0x8400c813d0296) (w 0x452012c00504b6 0x584015814106f2 0x5fc32b402780d2 0x30452f86610cce)) (q (w 0x21e401a805b01ce 0xbbc01381b90212 0x42c101807b0a0e 0x1a2013c02f0202) (w 0x240408481b9075a 0x9c00182c703f6 0x40408582030126 0x724058810d0022))) (q (q (w 0x840028507005e 0x2e012800b0032 0x2e005802f0039 0x3ec08580f90039) (w 0x94005814701da 0xbc014400b8032 0x222005c00b01ba 0x342008c07b070e)) (q (w 0x1400880430262 0x64055800b005e 0x96c002400b8042 0x8a005c01f0016) (w 0x41416083bf0682 0x51400f81c901a6 0x28a008c021005e 0x14005801102b2)))) (q (q (q (w 0xbc1bb40058062 0x2e1778a99000a 0x14241b281c70225 0x6602986608023) (w 0x1424177802f01c9 0x44073401d800a 0x30400e80910a5e 0x14005802f0392)) (q (w 0x234417d84948023 0x6200ec17b01fa 0x4400286670a4e 0xeac00e85d28033) (w 0x29a41b681e30cca 0x199c32b865507b2 0x21ec32a401d81f6 0x7416387fd0bde))) (q (q (w 0x7613986670a4e 0x6400e826b0cbd 0xc4002800b0022 0x4601780848017) (w 0x45c15f81370721 0x11c100825f102a 0x33200cc117057e 0x640a1813f0b0e)) (q (w 0xbec00d4019822e 0x7610683d100b6 0x861d780f30761 0x4090835b0bc5) (w 0xb0c25880670d76 0x2c00280310042 0x8609b85808003 0x8e08b825b016e)))))) (q (q (q (q (w 0x8c53f89cb01a1 0x30408b82610262 0x8e005803100aa 0x16e412c825f0041) (w 0xb5400e40218bb2 0x841b680e10742 0x141c08b81190236 0xc402a80c105de)) (q (w 0x18441158762803b 0xd0c09680030746 0x408b8023003a 0x2c01880550182) (w 0x18a000c0050022 0x16a40268259001a 0x45c00b800500ba 0xf412589468007))) (q (q (w 0x3040fe83a30006 0xd5406f87430092 0x4bc00c8055032a 0x2c08b80010062) (w 0xe0048001803e 0x2002c2bb0001 0xb140004009856e 0x3600780008017)) (q (w 0x2007c0130001 0x184c00040118572 0x5e34480008027 0x143c283812b0ca5) (w 0x6600a80050002 0x88200ec08f0001 0xea4060824b023e 0x98c018869b0ca6)))) (q (q (q (w 0x1a14340807f0bae 0xc00c801d0b2e 0x4002800b002a 0x4025800d001e) (w 0x44004801a8007 0x440048006800b 0xbc3478000800f 0x2e02d80048013)) (q (w 0xe0028003070d 0xea002c33f000d 0x1a0405f80bb072e 0x73c0ff80e7074e) (w 0x2400983b50d0a 0x140058001002e 0x3a400040038006 0x5d40158003005e))) (w 0x32 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h15 h43 h79 h92 h95 h96 h103 h107 h109 h119 h123 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3510 u209 209)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2577935 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u96 Z1228 96),(R Z2461 u176 176),Z3958⟩,⟨Z400,(R Z1499 u95 95),Z2732,(R Z4084 u109 109)⟩,⟨Z718,(R Z1875 u39 39),(R u63 (R u43 Z3024 43) 63),Z718⟩,⟨(R u82 Z997 82),(R u34 Z2135 34),Z3613,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1283,Z2512,Z4006⟩,⟨Z455,(R u63 (R u15 Z1572 15) 63),Z2789,(R Z4124 u109 109)⟩,⟨(R u15 Z784 15),(R u98 Z1950 98),(R u92 Z3117 92),(R u15 Z784 15)⟩,⟨Z1063,(R (R (R u43 Z2196 43) u47 47) u171 171),Z3854,Z1063⟩⟩,⟨⟨(R u1 Z212 1),(R u92 Z1369 92),(R Z2616 u179 179),Z4027⟩,⟨(R u43 (R u15 Z531 15) 43),(R u98 Z1730 98),Z2898,(R Z4140 u126 126)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2025,(R (R Z3175 u109 109) u126 126),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1121 82),(R Z2270 u107 107),Z3912,(R u82 Z1121 82)⟩⟩,⟨⟨(R u15 Z314 15),(R u96 (R u92 Z1438 92) 96),Z2678,Z4046⟩,⟨(R u15 Z622 15),(R u34 Z1800 34),(R Z2964 u123 123),Z4160⟩,⟨Z917,Z2054,(R u127 Z3255 127),Z917⟩,⟨Z1182,Z2341,Z3935,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1251,Z2470,Z3982⟩,⟨Z405,(R u96 Z1527 96),Z2743,Z4089⟩,⟨Z722,(R Z1903 u109 109),(R u63 Z3031 63),Z722⟩,⟨(R u82 Z1009 82),(R u98 Z2152 98),Z3639,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1319 82),Z2538,Z4011⟩,⟨Z491,(R u96 Z1646 96),(R Z2804 u126 126),(R Z4128 u109 109)⟩,⟨Z814,(R u103 Z1991 103),(R u63 Z3126 63),Z814⟩,⟨Z1070,(R u43 Z2229 43),Z3896,Z1070⟩⟩,⟨⟨(R u65 Z233 65),(R u92 Z1423 92),Z2636,Z4031⟩,⟨(R (R Z564 u79 79) u107 107),(R u98 Z1736 98),(R (R Z2909 u119 119) u128 128),Z4146⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2034 u39 39),(R Z3201 u190 190),(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1151 u151 151),Z2295,Z3916,(R Z1151 u151 151)⟩⟩,⟨⟨Z332,Z1447,Z2682,Z4051⟩,⟨(R u15 Z632 15),(R u98 Z1827 98),Z2972,(R Z4164 u126 126)⟩,⟨Z948,Z2064,(R u63 Z3267 63),Z948⟩,⟨Z1211,Z2370,(R Z3939 u126 126),Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1267,(R Z2482 u128 128),Z3986⟩,⟨(R u1 Z426 1),Z1534,(R Z2748 u119 119),Z4095⟩,⟨(R (R (R u15 Z748 15) u47 47) u143 143),(R u98 Z1932 98),Z3071,(R (R (R u15 Z748 15) u47 47) u143 143)⟩,⟨Z1027,(R u98 Z2160 98),Z3665,Z1027⟩⟩,⟨⟨Z158,(R u92 (R u82 Z1328 82) 92),(R u34 (R u18 Z2561 18) 34),(R Z4016 u126 126)⟩,⟨Z512,(R u34 (R u1 Z1666 1) 34),(R u63 Z2815 63),(R (R Z4132 u109 109) u126 126)⟩,⟨Z818,(R u103 Z1999 103),(R u63 Z3136 63),Z818⟩,⟨(R u82 Z1103 82),Z2242,Z3901,(R u82 Z1103 82)⟩⟩,⟨⟨Z244,(R u96 (R u92 Z1427 92) 96),(R (R Z2645 u119 119) u123 123),Z4036⟩,⟨(R u92 Z599 92),(R u98 Z1742 98),Z2922,(R Z4152 u126 126)⟩,⟨(R u82 Z902 82),(R u103 Z2042 103),(R u63 Z3234 63),(R u82 Z902 82)⟩,⟨Z1156,(R (R Z2302 u47 47) u173 173),Z3922,Z1156⟩⟩,⟨⟨(R u103 Z345 103),Z1480,Z2697,Z4057⟩,⟨Z652,(R u98 Z1838 98),Z2994,Z652⟩,⟨Z953,Z2100,Z3317,Z953⟩,⟨(R u96 Z1216 96),(R (R Z2380 u109 109) u126 126),Z3945,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1274,(R Z2487 u128 128),(R Z3998 u109 109)⟩,⟨(R u65 Z447 65),(R u63 Z1566 63),Z2753,Z4099⟩,⟨(R u15 Z778 15),(R u98 Z1943 98),(R (R Z3096 u28 28) u188 188),(R u15 Z778 15)⟩,⟨Z1052,(R u43 Z2185 43),Z3769,Z1052⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1363 u28 28) u155 155),(R u98 (R u82 Z2587 82) 98),Z4021⟩,⟨(R u15 Z524 15),(R u98 (R u65 Z1692 65) 98),(R Z2829 u39 39),Z4136⟩,⟨(R u96 Z822 96),(R (R u103 Z2008 103) u119 119),(R u63 Z3140 63),(R u96 Z822 96)⟩,⟨(R u82 Z1114 82),Z2265,(R Z3908 u109 109),(R u82 Z1114 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u96 (R u92 Z1432 92) 96),Z2653,Z4042⟩,⟨(R u92 Z611 92),(R u43 Z1766 43),(R Z2959 u123 123),Z4156⟩,⟨(R u82 Z910 82),(R u103 Z2047 103),(R u63 Z3241 63),(R u82 Z910 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2332,(R Z3930 u109 109),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z386,(R Z1494 u95 95),Z2710,Z4061⟩,⟨(R (R Z670 u79 79) u109 109),Z1850,(R Z3016 u126 126),(R (R Z670 u79 79) u109 109)⟩,⟨Z963,Z2117,Z3488,Z963⟩,⟨(R u96 Z1223 96),(R (R Z2456 u47 47) u176 176),Z3954,(R u96 Z1223 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1235,Z2462,Z3959⟩,⟨Z401,Z1500,Z2733,Z4085⟩,⟨Z719,(R u103 Z1881 103),(R u63 Z3025 63),Z719⟩,⟨(R u92 (R u82 Z998 82) 92),(R u98 Z2145 98),Z3632,(R u92 (R u82 Z998 82) 92)⟩⟩,⟨⟨(R u65 Z126 65),Z1285,Z2513,Z4008⟩,⟨Z460,(R u63 (R u15 Z1573 15) 63),Z2795,(R Z4125 u109 109)⟩,⟨(R u15 Z786 15),(R u103 Z1985 103),(R (R Z3118 u123 123) u128 128),(R u15 Z786 15)⟩,⟨Z1064,Z2223,Z3866,Z1064⟩⟩,⟨⟨(R u65 Z227 65),(R u92 Z1375 92),Z2623,Z4028⟩,⟨Z541,(R u98 Z1731 98),Z2904,Z4142⟩,⟨(R u18 (R u1 Z840 1) 18),Z2026,(R Z3198 u190 190),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1126,(R Z2271 u107 107),Z3913,Z1126⟩⟩,⟨⟨(R u15 Z317 15),(R u96 (R u92 Z1439 92) 96),Z2679,Z4047⟩,⟨Z628,(R u34 Z1810 34),Z2965,(R Z4161 u126 126)⟩,⟨Z922,Z2055,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z922⟩,⟨Z1192,Z2343,Z3936,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1259,Z2472,Z3983⟩,⟨(R u1 Z411 1),(R u96 Z1528 96),Z2744,Z4090⟩,⟨Z723,Z1905,(R u63 (R u43 Z3035 43) 63),Z723⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u98 Z2154 98),Z3641,(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1322 82),Z2539,Z4012⟩,⟨Z498,(R u96 (R u92 Z1649 92) 96),(R Z2805 u126 126),(R Z4129 u109 109)⟩,⟨(R u96 Z815 96),(R u103 Z1993 103),(R u63 Z3127 63),(R u96 Z815 96)⟩,⟨Z1072,(R u43 Z2230 43),Z3898,Z1072⟩⟩,⟨⟨(R u65 Z237 65),(R u92 Z1424 92),(R (R Z2641 u119 119) u123 123),Z4032⟩,⟨(R (R Z588 u28 28) u140 140),(R u98 Z1737 98),(R (R Z2910 u119 119) u128 128),Z4148⟩,⟨(R u82 (R u65 Z866 65) 82),(R u103 Z2039 103),(R Z3202 u190 190),(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1153 u151 151),(R (R Z2297 u47 47) u173 173),(R Z3917 u126 126),(R Z1153 u151 151)⟩⟩,⟨⟨(R u103 Z333 103),(R Z1469 u157 157),Z2690,Z4052⟩,⟨(R u15 Z633 15),(R u98 Z1828 98),Z2977,Z4165⟩,⟨Z949,(R u43 Z2065 43),(R u63 Z3269 63),Z949⟩,⟨Z1212,(R (R Z2376 u109 109) u126 126),Z3942,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1268,(R Z2484 u128 128),Z3990⟩,⟨(R u65 Z440 65),(R u96 Z1538 96),(R Z2749 u119 119),Z4096⟩,⟨(R (R (R u15 Z749 15) u47 47) u143 143),(R u98 Z1936 98),(R Z3092 u188 188),(R (R (R u15 Z749 15) u47 47) u143 143)⟩,⟨Z1038,(R u98 Z2161 98),Z3670,Z1038⟩⟩,⟨⟨Z159,(R u92 (R u82 Z1329 82) 92),(R u98 (R u82 Z2577 82) 98),Z4017⟩,⟨(R u15 Z518 15),(R u34 (R u1 Z1668 1) 34),(R u63 Z2817 63),Z4133⟩,⟨(R u96 Z819 96),(R u103 Z2002 103),(R u63 Z3137 63),(R u96 Z819 96)⟩,⟨(R u82 Z1107 82),Z2243,Z3902,(R u82 Z1107 82)⟩⟩,⟨⟨Z275,(R u92 Z1428 92),(R (R Z2646 u119 119) u123 123),Z4037⟩,⟨(R u92 Z607 92),(R u98 (R Z1745 u66 66) 98),(R Z2933 u185 185),Z4153⟩,⟨(R u82 Z906 82),(R u103 Z2043 103),(R u63 Z3236 63),(R u82 Z906 82)⟩,⟨Z1158,Z2329,Z3923,Z1158⟩⟩,⟨⟨(R Z347 u79 79),Z1482,Z2699,Z4058⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1839 98),Z2995,(R (R Z666 u79 79) u109 109)⟩,⟨Z960,(R (R Z2111 u107 107) u109 109),Z3318,Z960⟩,⟨(R u96 Z1217 96),(R u127 (R u103 Z2416 103) 127),Z3948,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1277,Z2488,Z3999⟩,⟨(R u65 Z449 65),(R u63 Z1568 63),Z2755,Z4100⟩,⟨(R u15 Z779 15),(R u98 Z1944 98),Z3111,(R u15 Z779 15)⟩,⟨Z1053,(R (R (R u43 Z2191 43) u47 47) u171 171),Z3774,Z1053⟩⟩,⟨⟨Z194,(R (R Z1364 u28 28) u155 155),Z2594,(R Z4024 u109 109)⟩,⟨(R u43 (R u15 Z525 15) 43),(R u98 (R u65 Z1694 65) 98),Z2859,Z4137⟩,⟨(R u96 Z823 96),(R (R u103 Z2009 103) u119 119),(R u127 Z3161 127),(R u96 Z823 96)⟩,⟨(R u82 Z1115 82),Z2266,Z3909,(R u82 Z1115 82)⟩⟩,⟨⟨Z300,(R u96 (R u92 Z1433 92) 96),Z2654,Z4043⟩,⟨Z613,(R u103 Z1778 103),(R Z2960 u123 123),(R Z4157 u126 126)⟩,⟨(R u82 Z912 82),Z2051,(R u63 Z3243 63),(R u82 Z912 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2333,Z3931,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z388,(R Z1495 u95 95),(R Z2721 u181 181),Z4062⟩,⟨Z671,Z1852,(R Z3017 u126 126),Z671⟩,⟨Z964,(R u34 Z2119 34),Z3495,Z964⟩,⟨(R u96 Z1225 96),(R (R Z2458 u47 47) u176 176),Z3955,(R u96 Z1225 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1239,Z2463,(R Z3960 u126 126)⟩,⟨Z403,Z1510,Z2735,Z4086⟩,⟨Z720,(R u103 Z1882 103),(R u63 Z3029 63),Z720⟩,⟨(R u82 Z1000 82),(R u98 Z2148 98),Z3633,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1297 18),Z2525,Z4009⟩,⟨Z472,(R u96 (R u92 Z1643 92) 96),(R Z2800 u126 126),(R Z4126 u109 109)⟩,⟨Z788,(R u103 Z1986 103),Z3124,Z788⟩,⟨Z1065,(R u43 Z2224 43),Z3868,Z1065⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1393 u95 95) u123 123),Z2624,Z4029⟩,⟨(R (R Z561 u79 79) u107 107),(R u98 Z1732 98),(R (R Z2906 u119 119) u128 128),Z4144⟩,⟨(R u82 (R u65 Z859 65) 82),Z2028,(R Z3199 u190 190),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1129,(R Z2273 u107 107),Z3914,Z1129⟩⟩,⟨⟨Z329,(R u92 Z1440 92),Z2680,Z4048⟩,⟨(R u15 Z630 15),(R u34 Z1812 34),Z2966,Z4162⟩,⟨Z934,Z2057,(R u63 Z3265 63),Z934⟩,⟨Z1201,Z2345,Z3937,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1262,Z2476,Z3984⟩,⟨(R u1 Z421 1),(R u96 Z1529 96),Z2745,Z4092⟩,⟨(R u15 Z725 15),(R u34 Z1906 34),(R u63 Z3036 63),(R u15 Z725 15)⟩,⟨(R u82 Z1012 82),(R u98 Z2157 98),Z3661,(R u82 Z1012 82)⟩⟩,⟨⟨Z139,(R u82 Z1323 82),Z2541,Z4013⟩,⟨Z504,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R u63 Z2808 63),(R Z4130 u109 109)⟩,⟨Z816,(R u103 Z1995 103),(R u63 Z3128 63),Z816⟩,⟨Z1074,(R u43 Z2231 43),Z3899,Z1074⟩⟩,⟨⟨(R u65 Z238 65),(R u96 (R u92 Z1425 92) 96),(R (R Z2642 u119 119) u123 123),(R Z4033 u126 126)⟩,⟨(R (R Z590 u28 28) u140 140),(R u98 Z1739 98),(R Z2911 u128 128),Z4150⟩,⟨(R u18 (R Z900 u2 2) 18),(R u103 Z2040 103),(R u63 Z3232 63),(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1154 u151 151),(R (R Z2299 u47 47) u173 173),Z3918,(R Z1154 u151 151)⟩⟩,⟨⟨(R u103 Z336 103),(R Z1470 u157 157),Z2691,(R Z4055 u109 109)⟩,⟨(R u15 Z634 15),(R u98 Z1836 98),Z2978,(R Z4166 u126 126)⟩,⟨Z950,(R u43 Z2076 43),(R u63 Z3270 63),Z950⟩,⟨(R u96 Z1213 96),(R (R Z2378 u109 109) u126 126),Z3943,(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1271,(R Z2485 u128 128),Z3992⟩,⟨(R u65 Z443 65),(R u96 Z1540 96),(R Z2750 u119 119),Z4097⟩,⟨(R (R (R u15 Z750 15) u47 47) u143 143),(R u98 Z1937 98),(R (R Z3093 u28 28) u188 188),(R (R (R u15 Z750 15) u47 47) u143 143)⟩,⟨Z1039,Z2166,Z3690,Z1039⟩⟩,⟨⟨Z172,(R u82 Z1332 82),(R u98 (R u82 Z2583 82) 98),Z4018⟩,⟨(R u43 (R u15 Z519 15) 43),(R u34 (R u1 Z1669 1) 34),(R u63 Z2821 63),Z4134⟩,⟨(R u96 Z820 96),(R (R u103 Z2005 103) u119 119),(R u63 Z3138 63),(R u96 Z820 96)⟩,⟨(R u82 Z1109 82),Z2261,Z3904,(R u82 Z1109 82)⟩⟩,⟨⟨Z293,(R u92 Z1429 92),Z2647,(R Z4040 u109 109)⟩,⟨(R u92 Z608 92),Z1746,(R Z2935 u185 185),Z4154⟩,⟨(R u82 Z907 82),(R u103 Z2045 103),(R u63 Z3238 63),(R u82 Z907 82)⟩,⟨Z1161,Z2330,Z3924,Z1161⟩⟩,⟨⟨Z382,Z1491,Z2700,Z4059⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1840 98),Z3001,(R (R Z667 u79 79) u109 109)⟩,⟨Z961,(R (R Z2112 u107 107) u109 109),Z3327,Z961⟩,⟨Z1218,Z2435,(R Z3951 u109 109),Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1280,Z2499,Z4000⟩,⟨(R u65 Z450 65),(R u63 (R u15 Z1569 15) 63),Z2782,(R Z4101 u126 126)⟩,⟨(R u15 Z781 15),(R u98 Z1948 98),(R u92 Z3112 92),(R u15 Z781 15)⟩,⟨Z1058,(R (R (R u43 Z2193 43) u47 47) u171 171),Z3820,Z1058⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1366 u28 28) u155 155),Z2613,Z4025⟩,⟨(R u15 Z529 15),(R u98 (R u65 Z1695 65) 98),Z2862,Z4138⟩,⟨(R Z825 u79 79),(R (R u103 Z2010 103) u119 119),(R u127 Z3163 127),(R Z825 u79 79)⟩,⟨(R u82 Z1119 82),Z2267,Z3910,(R u82 Z1119 82)⟩⟩,⟨⟨(R u15 Z305 15),(R u92 Z1436 92),Z2664,Z4044⟩,⟨Z618,(R u103 Z1791 103),(R Z2961 u123 123),Z4158⟩,⟨(R u82 Z914 82),Z2052,(R u63 Z3245 63),(R u82 Z914 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2337,Z3933,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z392,(R Z1496 u95 95),(R Z2722 u181 181),Z4063⟩,⟨Z706,Z1860,(R u63 Z3019 63),Z706⟩,⟨Z967,(R u34 Z2122 34),Z3496,Z967⟩,⟨(R u96 Z1226 96),(R (R Z2459 u47 47) u176 176),Z3956,(R u96 Z1226 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1248,Z2465,Z3981⟩,⟨Z404,Z1519,Z2736,Z4088⟩,⟨Z721,(R u103 Z1894 103),(R u63 (R u43 Z3030 43) 63),Z721⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u98 Z2151 98),Z3635,(R u92 (R u82 Z1007 82) 92)⟩⟩,⟨⟨(R u65 Z128 65),(R u92 (R u82 Z1316 82) 92),Z2537,Z4010⟩,⟨Z488,(R u96 (R u92 Z1644 92) 96),(R Z2801 u126 126),(R Z4127 u109 109)⟩,⟨Z795,(R u103 Z1989 103),(R u63 Z3125 63),Z795⟩,⟨Z1069,(R u43 Z2228 43),Z3895,Z1069⟩⟩,⟨⟨(R u65 Z232 65),(R u96 (R u92 Z1421 92) 96),Z2630,Z4030⟩,⟨(R (R Z563 u79 79) u107 107),(R u98 Z1735 98),(R (R Z2907 u119 119) u128 128),Z4145⟩,⟨(R u82 (R u65 Z862 65) 82),Z2031,(R Z3200 u190 190),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1148,Z2283,Z3915,Z1148⟩⟩,⟨⟨(R u103 Z330 103),(R u92 Z1444 92),Z2681,(R Z4049 u126 126)⟩,⟨(R u15 Z631 15),(R u98 Z1826 98),Z2971,Z4163⟩,⟨Z935,Z2063,(R u63 Z3266 63),Z935⟩,⟨(R u96 Z1210 96),Z2368,Z3938,(R u96 Z1210 96)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1265,Z2479,Z3985⟩,⟨(R u1 Z424 1),Z1532,(R Z2747 u119 119),Z4094⟩,⟨(R (R (R u15 Z747 15) u47 47) u143 143),(R u34 Z1916 34),(R u63 (R u43 Z3037 43) 63),(R (R (R u15 Z747 15) u47 47) u143 143)⟩,⟨Z1023,(R u98 Z2158 98),Z3663,Z1023⟩⟩,⟨⟨Z146,(R u92 (R u82 Z1325 82) 92),(R u34 (R u18 Z2551 18) 34),Z4014⟩,⟨(R Z506 u66 66),(R u34 (R u1 Z1663 1) 34),(R u63 Z2811 63),(R Z4131 u109 109)⟩,⟨(R u96 Z817 96),(R u103 Z1997 103),(R u63 Z3135 63),(R u96 Z817 96)⟩,⟨Z1076,(R u43 Z2233 43),Z3900,Z1076⟩⟩,⟨⟨(R u65 Z239 65),(R u96 (R u92 Z1426 92) 96),(R Z2643 u119 119),Z4034⟩,⟨(R u92 Z594 92),(R u98 Z1740 98),Z2912,(R Z4151 u126 126)⟩,⟨(R u82 Z901 82),(R u103 Z2041 103),(R u63 Z3233 63),(R u82 Z901 82)⟩,⟨(R Z1155 u151 151),(R (R Z2300 u47 47) u173 173),Z3921,(R Z1155 u151 151)⟩⟩,⟨⟨(R u103 Z342 103),(R Z1471 u157 157),Z2696,Z4056⟩,⟨Z650,(R u98 Z1837 98),Z2989,(R Z4167 u126 126)⟩,⟨Z952,(R u43 Z2077 43),(R u63 Z3272 63),Z952⟩,⟨Z1215,(R (R Z2379 u109 109) u126 126),Z3944,Z1215⟩⟩⟩,⟨⟨⟨Z88,Z1273,(R Z2486 u128 128),(R Z3997 u109 109)⟩,⟨(R u65 Z446 65),(R Z1551 u126 126),(R Z2752 u119 119),Z4098⟩,⟨Z777,(R u98 Z1942 98),(R (R Z3094 u28 28) u188 188),Z777⟩,⟨Z1051,(R u43 Z2174 43),Z3756,Z1051⟩⟩,⟨⟨(R Z190 u66 66),Z1341,(R u98 (R u82 Z2586 82) 98),Z4020⟩,⟨(R u43 Z522 43),(R u98 (R u65 Z1689 65) 98),(R u63 Z2824 63),Z4135⟩,⟨Z821,(R (R u103 Z2007 103) u119 119),(R u63 Z3139 63),Z821⟩,⟨(R u82 Z1113 82),Z2262,Z3905,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z295 u66 66),(R u92 Z1430 92),Z2652,Z4041⟩,⟨(R u92 Z610 92),(R u43 Z1754 43),Z2956,Z4155⟩,⟨(R u82 Z909 82),(R u103 Z2046 103),(R u63 Z3240 63),(R u82 Z909 82)⟩,⟨Z1167,Z2331,Z3927,Z1167⟩⟩,⟨⟨Z383,Z1493,Z2703,Z4060⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1841 98),(R Z3013 u126 126),(R (R Z668 u79 79) u109 109)⟩,⟨Z962,(R (R Z2116 u107 107) u109 109),Z3328,Z962⟩,⟨(R u96 Z1222 96),Z2448,Z3952,(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1282,Z2511,Z4002⟩,⟨(R u65 Z452 65),(R u63 Z1571 63),Z2783,(R Z4102 u126 126)⟩,⟨(R u15 Z782 15),(R u98 Z1949 98),(R u92 Z3113 92),(R u15 Z782 15)⟩,⟨Z1059,(R (R (R u43 Z2195 43) u47 47) u171 171),Z3849,Z1059⟩⟩,⟨⟨(R u1 Z207 1),(R Z1367 u155 155),(R Z2615 u179 179),Z4026⟩,⟨(R u43 (R u15 Z530 15) 43),(R u34 (R Z1729 u2 2) 34),Z2897,Z4139⟩,⟨(R u18 (R u1 Z836 1) 18),Z2011,(R u127 Z3165 127),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1120 82),Z2268,Z3911,(R u82 Z1120 82)⟩⟩,⟨⟨(R u15 Z308 15),(R u96 (R u92 Z1437 92) 96),Z2665,Z4045⟩,⟨(R u15 Z621 15),(R Z1796 u107 107),(R Z2962 u123 123),Z4159⟩,⟨(R u82 (R Z916 u66 66) 82),Z2053,(R (R u63 (R Z3247 u47 47) 63) u191 191),(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2339,Z3934,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z395,(R Z1497 u95 95),Z2731,(R Z4064 u126 126)⟩,⟨Z717,Z1872,(R u63 Z3023 63),Z717⟩,⟨(R (R Z995 u28 28) u148 148),(R u34 Z2125 34),Z3561,(R (R Z995 u28 28) u148 148)⟩,⟨Z1227,(R (R Z2460 u47 47) u176 176),Z3957,Z1227⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
