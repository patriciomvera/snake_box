import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 102264782405656) (lf 141838208024582) (lf 141838208024582)) (lf 7315234859) (lf 12322848423588720590862) (lf 1135037413930401964)) (node (node (lf 3422740499) (lf 138550948364346) (lf 3422740499) (lf 3422740499)) (lf 102816619602099) (lf 6241820755) (lf 139104597410012)) (node (lf 50031738724379) (lf 103916399648923) (lf 120410684874907) (lf 3522871)) (node (lf 1482921) (lf 963883583378350214) (lf 15705358563) (lf 3539303))) (node (node (node (lf 891803995751907463) (lf 119857237147676) (lf 891803995751907463) (lf 891803995751907463)) (lf 26941189349391) (lf 62128917192781) (lf 132506722107568)) (node (node (lf 117108257235091) (lf 1753174) (lf 117108257235091) (lf 117108257235091)) (lf 7852236853) (lf 1761367) (lf 3227907)) (node (lf 120409073885339) (lf 68723570860061) (lf 68725718605853) (lf 3178821)) (node (lf 100617059360903) (lf 14027399305) (lf 15503777959) (lf 3375473))) (node (node (node (lf 11476770955) (lf 131951999451166) (lf 11476770955) (lf 11476770955)) (lf 62125695688745) (lf 132505178579089) (lf 16309182643)) (node (node (lf 47832447049751) (lf 131956831289446) (lf 47832447049751) (lf 47832447049751)) (lf 1396146674501828630) (lf 972895731106496662) (lf 3490065)) (node (lf 10478164998020038606868) (lf 4094107697) (lf 139103322218709) (lf 3539279)) (node (lf 12416589993) (lf 129207314784459) (lf 1630362445917470794) (lf 3187075))) (node (node (node (lf 43432789811215) (lf 123157516910646) (lf 43432789811215) (lf 43432789811215)) (lf 132503030800529) (lf 12470404365078758055954) (lf 1990871)) (node (lf 118209782145159) (lf 101717107974297) (lf 1008925627905638600) (lf 3162407)) (node (lf 10671595665) (lf 56630687899719) (lf 6376054815) (lf 3539291)) (node (lf 96218878664843) (lf 5436448781) (lf 68726792478765) (lf 95667175669776)))) (node (node (node (node (lf 9799024774) (lf 123155503644696) (lf 9799024774) (lf 9799024774)) (lf 7315365933) (lf 114363102478534) (lf 62129722695729)) (node (node (lf 5570453523) (lf 126457662455886) (lf 5570453523) (lf 5570453523)) (lf 133603213631667) (lf 5973385237) (lf 1139544861982818492)) (node (lf 50029859659787) (lf 103366643826858) (lf 120960977551514) (lf 3440955)) (node (lf 30239724216359) (lf 5436416071) (lf 56631493189671) (lf 3342697))) (node (node (node (lf 110511187370119) (lf 131951865233436) (lf 110511187370119) (lf 110511187370119)) (lf 1360113478899417102) (lf 62128917192721) (lf 64329148424243)) (node (node (lf 1237015) (lf 128657491050586) (lf 1237015) (lf 1237015)) (lf 16443154611) (lf 47834326425623) (lf 3326211)) (node (lf 120407194820747) (lf 8389107757) (lf 53332555702301) (lf 3342661)) (node (lf 1035923583082487942) (lf 1663051) (lf 62129454243881) (lf 3539313))) (node (node (node (lf 13624500363) (lf 100067235512366) (lf 13624500363) (lf 13624500363)) (lf 3288702993) (lf 8265082710607389065360) (lf 68727329415253)) (node (node (lf 118207768879251) (lf 131957099724906) (lf 118207768879251) (lf 118207768879251)) (lf 100617327796375) (lf 53332287348761) (lf 3359007)) (node (lf 14832607389) (lf 175930450870320) (lf 139103053652125) (lf 3359063)) (node (lf 1400875) (lf 129207314768011) (lf 130307900137643) (lf 3416479))) (node (node (node (lf 25840603750407) (lf 133053121708086) (lf 25840603750407) (lf 25840603750407)) (lf 1466419) (lf 118211795902611) (lf 1761463)) (node (lf 7896026202252887867526) (lf 1531963) (lf 51133398278171) (lf 3359023)) (node (lf 15100797073) (lf 56630687883271) (lf 12987084341976450695256) (lf 3375457)) (node (lf 102816082649227) (lf 15906480331) (lf 13429788191944845393964) (lf 117657408552976)))) (node (node (node (node (lf 4764852231) (lf 133051108442136) (lf 4764852231) (lf 4764852231)) (lf 15906218155) (lf 1712209) (lf 13577380161132188794928)) (node (node (lf 12013723795) (lf 1687630) (lf 12013723795) (lf 12013723795)) (lf 1089973376486105234) (lf 16443416787) (lf 8658067553)) (node (lf 87421711769747) (lf 1548349) (lf 53332555817045) (lf 3277117)) (node (lf 56628003266567) (lf 7047094345) (lf 1612345298024710182) (lf 3457387))) (node (node (node (lf 900812294652559497) (lf 100066161770526) (lf 900812294652559497) (lf 900812294652559497)) (lf 96768768688294) (lf 114912858316945) (lf 1666395090623021106)) (node (node (lf 30238650343447) (lf 138553095848026) (lf 30238650343447) (lf 30238650343447)) (lf 16443220149) (lf 12617996332616565440534) (lf 3482023)) (node (lf 6862900449933387776138) (lf 139100906021045) (lf 123709890977997) (lf 3162443)) (node (lf 3825541159) (lf 50033081278475) (lf 132506789404841) (lf 3473779))) (node (node (node (lf 774704907479523466) (lf 126455514972206) (lf 774704907479523466) (lf 774704907479523466)) (lf 7583703057) (lf 50033618231379) (lf 139104664576213)) (node (node (lf 100615582834823) (lf 133057014022256) (lf 100615582834823) (lf 100615582834823)) (lf 828762948696850582) (lf 12691792317210304249880) (lf 3490079)) (node (lf 1288046537603203086) (lf 178126521466952) (lf 6510338139) (lf 3490135)) (node (lf 32438747488267) (lf 1053962173398212746) (lf 129758144315562) (lf 3408255))) (node (node (node (lf 81605370723237347941498886) (lf 117660227125306) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 63225475784723) (lf 120410953375891) (lf 68727329366077)) (node (lf 31337759301653) (lf 32439015923739) (lf 12765570287955625001034) (lf 3162419)) (node (lf 15100747921) (lf 127007486189767) (lf 15101305041) (lf 3539297)) (node (lf 837765199746654346) (lf 15906611405) (lf 132507057873069) (lf 128652524994576)))) (node (node (node (node (lf 13355786375) (lf 100066027552796) (lf 13355786375) (lf 13355786375)) (lf 15906349229) (lf 44535523123217) (lf 132506789224625)) (node (node (lf 14161436819) (lf 126458199326806) (lf 14161436819) (lf 14161436819)) (lf 7852171315) (lf 16443482325) (lf 1056865)) (node (lf 102814874558611) (lf 8389107771) (lf 68725718605909) (lf 3473729)) (node (lf 96218610196615) (lf 15638012103) (lf 128108608413863) (lf 3244397))) (node (node (node (lf 5033287691) (lf 119857371365406) (lf 5033287691) (lf 5033287691)) (lf 11745444006) (lf 132506252353743) (lf 134706483716275)) (node (node (lf 30238650327059) (lf 133055940280416) (lf 30238650327059) (lf 30238650327059)) (lf 31339772796967) (lf 14430134471) (lf 3178765)) (node (lf 8043618171440365453450) (lf 139100905971869) (lf 121510733455517) (lf 3408207)) (node (lf 3825541129) (lf 12175328513094859710474) (lf 128108541313192) (lf 3309941))) (node (node (node (lf 43431850270731) (lf 102266795671606) (lf 43431850270731) (lf 43431850270731)) (lf 97318524493969) (lf 63228026216531) (lf 138554908754100)) (node (node (lf 118209782145171) (lf 138554706460786) (lf 118209782145171) (lf 118209782145171)) (lf 3825655833) (lf 123709622509721) (lf 3227941)) (node (lf 10551960965571011592206) (lf 14228750536) (lf 6376087639) (lf 3391835)) (node (lf 10994520702001000833034) (lf 7315497035) (lf 68727060930667) (lf 3539327))) (node (node (node (lf 14027202705) (lf 128655343566906) (lf 14027202705) (lf 14027202705)) (lf 63225878437907) (lf 1089990970819895442) (lf 14020102025498287898684)) (node (lf 17044376608787) (lf 1414163272302936090) (lf 12765570287405265141786) (lf 3408183)) (node (lf 123155772539024) (lf 127008023109831) (lf 63229100089443) (lf 3408231)) (node (lf 1417261) (lf 44535523106831) (lf 139104396091565) (lf 138548129792016))))) (node (node (node (node (node (lf 1138823) (lf 113259898847256) (lf 1138823) (lf 1138823)) (lf 4094042157) (lf 12322848423038629232654) (lf 1135039063399170220)) (node (node (lf 5570224147) (lf 117661569302606) (lf 5570224147) (lf 5570224147)) (lf 102816485367955) (lf 7852433491) (lf 139104597409980)) (node (lf 32437673615379) (lf 103916399583387) (lf 120960977617098) (lf 3211577)) (node (lf 1482925) (lf 1035941177416278150) (lf 16242229475) (lf 3178857))) (node (node (node (lf 84122371432583) (lf 123155772080156) (lf 84122371432583) (lf 84122371432583)) (lf 26941189316623) (lf 53331750395921) (lf 1085497268139327664)) (node (node (lf 99516339626131) (lf 138552827412566) (lf 99516339626131) (lf 99516339626131)) (lf 12416622771) (lf 48934106587207) (lf 3260675)) (node (lf 102815008776339) (lf 4094074909) (lf 68725987057749) (lf 3195205)) (node (lf 127005875364007) (lf 15638143177) (lf 1044962122311188646) (lf 3457393))) (node (node (node (lf 13624254603) (lf 133051511095326) (lf 13624254603) (lf 13624254603)) (lf 3288719377) (lf 132506252353737) (lf 133605898215603)) (node (node (lf 47832446984199) (lf 133056342933606) (lf 47832446984199) (lf 47832446984199)) (lf 1396146674501730326) (lf 1777753) (lf 3244315)) (node (lf 10478164998020038606860) (lf 175925887434800) (lf 139103322218701) (lf 3244369)) (node (lf 15637815465) (lf 129207314800843) (lf 1630362445917470762) (lf 3219847))) (node (node (node (lf 43433863553039) (lf 126456051843126) (lf 43433863553039) (lf 43433863553039)) (lf 797232803100295312) (lf 12470512453668838203410) (lf 1990839)) (node (lf 6715326495144419672198) (lf 101717040857240) (lf 977398781112287384) (lf 3162411)) (node (lf 15100797085) (lf 56630687948871) (lf 6375989279) (lf 3244381)) (node (lf 129204361732267) (lf 7315628109) (lf 68727060930637) (lf 100065222246416)))) (node (node (node (node (lf 1105927) (lf 126454038577176) (lf 1105927) (lf 1105927)) (lf 11879686315) (lf 13960339658) (lf 62129722499121)) (node (node (lf 10403094675) (lf 128656685744206) (lf 10403094675) (lf 10403094675)) (lf 133602945163411) (lf 7852499029) (lf 1056863)) (node (lf 50031738740763) (lf 103366643826842) (lf 990912328639266970) (lf 3473723)) (node (lf 56628003282983) (lf 5973286983) (lf 1612345848116297798) (lf 3359083))) (node (node (node (lf 92919001391241) (lf 133051376877596) (lf 92919001391241) (lf 92919001391241)) (lf 1360113478899384334) (lf 101553901283135817486237712) (lf 1666395641519816786)) (node (node (lf 17044108140563) (lf 131956025983066) (lf 17044108140563) (lf 17044108140563)) (lf 12685090997) (lf 12617996333166656897094) (lf 3350935)) (node (lf 120409073901723) (lf 8389107741) (lf 68725987057693) (lf 3211591)) (node (lf 1035927981128999046) (lf 50033081294923) (lf 1621353597059530792) (lf 3359091))) (node (node (node (lf 909820593553113227) (lf 102266258800686) (lf 909820593553113227) (lf 909820593553113227)) (lf 7583703085) (lf 8855378520966094717072) (lf 68727329415221)) (node (node (lf 87421443301511) (lf 133056611369066) (lf 87421443301511) (lf 87421443301511)) (lf 12282388647) (lf 53332287332377) (lf 3408159)) (node (lf 121508719730837) (lf 175930450837552) (lf 8265136760400524181660) (lf 3408215)) (node (lf 32438747504683) (lf 981897982156300426) (lf 129207851638955) (lf 3539325))) (node (node (node (lf 43432789794823) (lf 1490998) (lf 43432789794823) (lf 43432789794823)) (lf 32439284441139) (lf 133605361361107) (lf 133056343752886)) (node (lf 7896026205551489900678) (lf 33539064487979) (lf 51133398212635) (lf 3457327)) (node (lf 10537345169) (lf 12027664488512367419398) (lf 12987084341976450695248) (lf 3408225)) (node (lf 129205167055019) (lf 13758980237) (lf 13429788193594314162220) (lf 119856431841296)))) (node (node (node (node (lf 2617434119) (lf 1245208) (lf 2617434119) (lf 2617434119)) (lf 12685025453) (lf 53331750412365) (lf 13577380161131920359472)) (node (node (lf 14161207443) (lf 138552290541646) (lf 14161207443) (lf 14161207443)) (lf 1482805) (lf 14295916693) (lf 1056893)) (node (lf 87421711769739) (lf 4094124085) (lf 53332555817037) (lf 3350935)) (node (lf 10847144907794660253702) (lf 7047159881) (lf 15638257891) (lf 3506539))) (node (node (node (lf 1138699) (lf 102265185058846) (lf 1138699) (lf 1138699)) (lf 96768768688294) (lf 123709085573321) (lf 16443662563)) (node (node (lf 47830836387863) (lf 126458870415456) (lf 47830836387863) (lf 47830836387863)) (lf 16443154581) (lf 119311441748167) (lf 3514795)) (node (lf 8043492070650799079562) (lf 103916399599773) (lf 139103322218715) (lf 3244363)) (node (lf 7046766631) (lf 58829174300683) (lf 132506789159081) (lf 3506547))) (node (node (node (lf 918828892453707914) (lf 131953073193006) (lf 918828892453707914) (lf 918828892453707914)) (lf 91882494582086001678942224) (lf 63227757764691) (lf 139104664576181)) (node (node (lf 118207768879239) (lf 1966192) (lf 118207768879239) (lf 118207768879239)) (lf 1515577) (lf 123709622509781) (lf 3522847)) (node (lf 1288081172555055126) (lf 1679561) (lf 6510338135) (lf 3539287)) (node (lf 58827831894059) (lf 1679437) (lf 1062978719843958954) (lf 3441023))) (node (node (node (lf 1187857) (lf 119859250413626) (lf 1187857) (lf 1187857)) (lf 32439284424723) (lf 133605361344659) (lf 14020102025498824900700)) (node (lf 48932092846103) (lf 11584825526706189451290) (lf 104575551798932480008470554) (lf 3277107)) (node (lf 86871888822416) (lf 113812943986823) (lf 15101272273) (lf 3162467)) (node (lf 1053944579064430763) (lf 15906480269) (lf 139104127639757) (lf 131951059927056)))) (node (node (node (node (lf 11208417415) (lf 102265050841116) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 62128917192783) (lf 132506990739664)) (node (node (lf 7748434236364146507923) (lf 128657222615126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094107701) (lf 14832803989) (lf 3162371)) (node (lf 120407060603027) (lf 33539064504349) (lf 51133398294557) (lf 3506497)) (node (lf 127005338443943) (lf 13490512009) (lf 15504007367) (lf 3309933))) (node (node (node (lf 2885902347) (lf 123155906297886) (lf 2885902347) (lf 2885902347)) (lf 1450033) (lf 123709085573265) (lf 134706483585203)) (node (node (lf 47830836371475) (lf 1835104) (lf 47830836371475) (lf 47830836371475)) (lf 31339772796951) (lf 118211661586583) (lf 3162383)) (node (lf 8043618172539877081226) (lf 139100905906333) (lf 139103053766861) (lf 3440975)) (node (lf 7046897705) (lf 12175328519691929477130) (lf 131957033337000) (lf 3342709))) (node (node (node (lf 17043571204103) (lf 113261912113206) (lf 17043571204103) (lf 17043571204103)) (lf 132503030849705) (lf 50033618214931) (lf 134706416484532)) (node (node (lf 100615985488007) (lf 2064508) (lf 100615985488007) (lf 100615985488007)) (lf 3825639449) (lf 119311441666201) (lf 3260709)) (node (lf 10671579287) (lf 1630279) (lf 6376087631) (lf 3440987)) (node (lf 10994736874783114616842) (lf 5167996941) (lf 62129722712141) (lf 83572547584016))) (node (node (node (lf 936845489248239752) (lf 131953878499386) (lf 936845489248239752) (lf 936845489248239752)) (lf 11289668611578937106450) (lf 1089990970954113170) (lf 139104664527069)) (node (lf 32437673631771) (lf 11584825526706189451290) (lf 121510733439179) (lf 3424567)) (node (lf 368681) (lf 118211393151111) (lf 194620672491619) (lf 3424615)) (node (lf 3288703019) (lf 43435743043599) (lf 139104127393965) (lf 85772107743256))))) (node (node (node (node (node (lf 1204359) (lf 117657945423896) (lf 1204359) (lf 1204359)) (lf 3288702989) (lf 114912858300615) (lf 1974385)) (node (node (lf 3422773267) (lf 119860592590926) (lf 3422773267) (lf 3422773267)) (lf 133603213615283) (lf 6241853525) (lf 139104597278908)) (node (lf 50029859659795) (lf 102816351084699) (lf 990912328639266970) (lf 3359035)) (node (lf 12081004712) (lf 1035945575462789254) (lf 16242262243) (lf 3211625))) (node (node (node (lf 92918464454791) (lf 126454307012636) (lf 92918464454791) (lf 92918464454791)) (lf 25841409253391) (lf 62128917192777) (lf 1990771)) (node (node (lf 810733705035423890) (lf 123159932829786) (lf 810733705035423890) (lf 810733705035423890)) (lf 12685058227) (lf 48934106587159) (lf 3285391)) (node (lf 120407194820755) (lf 8389107765) (lf 53332555767837) (lf 3227973)) (node (lf 127005338427527) (lf 14564270217) (lf 1908841) (lf 3482023))) (node (node (node (lf 11476885643) (lf 1294366) (lf 11476885643) (lf 11476885643)) (lf 7583703087) (lf 132505178546321) (lf 1099011914909499570)) (node (node (lf 87421443301523) (lf 1884262) (lf 87421443301523) (lf 87421443301523)) (lf 1396146124410372118) (lf 53332287348821) (lf 3490077)) (node (lf 12684861595) (lf 1441222253529727024) (lf 139103322218653) (lf 3162451)) (node (lf 15637881001) (lf 120410416439435) (lf 1630362445917274154) (lf 3375485))) (node (node (node (lf 25840603750411) (lf 128655075131446) (lf 25840603750411) (lf 25840603750411)) (lf 1080961229026328744) (lf 120410953392339) (lf 1892567)) (node (lf 7895918115861830975622) (lf 101717040758936) (lf 1794139) (lf 3244331)) (node (lf 10671562897) (lf 47834057990151) (lf 1843297) (lf 3342685)) (node (lf 102815948431499) (lf 14027432139) (lf 68727060930605) (lf 102264245534736)))) (node (node (node (node (lf 1543626759) (lf 128653061865496) (lf 1543626759) (lf 1543626759)) (lf 12684992683) (lf 13960339654) (lf 13577380161132188991568)) (node (node (lf 12013707411) (lf 131955220676686) (lf 12013707411) (lf 12013707411)) (lf 133603213598867) (lf 14564368595) (lf 25636634718)) (node (lf 85231410240267290920763402) (lf 103366643761306) (lf 120410617757850) (lf 3506491)) (node (lf 56628540153895) (lf 7047028807) (lf 1612345848116297766) (lf 3391851))) (node (node (node (lf 900812294115631238) (lf 1277980) (lf 900812294115631238) (lf 900812294115631238)) (lf 1360112928808026126) (lf 123709085573325) (lf 1666395641519816754)) (node (node (lf 30238247673875) (lf 133055537627226) (lf 30238247673875) (lf 30238247673875)) (lf 16443187381) (lf 12617996333166656897046) (lf 3416479)) (node (lf 120409073868947) (lf 95509714816837451367415836) (lf 105181121517887267174711324) (lf 3293511)) (node (lf 1384489) (lf 58829174317131) (lf 1621357445551554600) (lf 3391859))) (node (node (node (lf 9887797121271134789642) (lf 117659421818926) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 3288670225) (lf 8855446076609772716176) (lf 1675403390463148084)) (node (node (lf 100615985504407) (lf 1917034) (lf 100615985504407) (lf 100615985504407)) (lf 12282388631) (lf 53332287234073) (lf 3440927)) (node (lf 1302559) (lf 1441222253529727024) (lf 9298154428528259072156) (lf 3424599)) (node (lf 58827026571307) (lf 1053955576194228362) (lf 129758144512202) (lf 3359103))) (node (node (node (lf 43433863667727) (lf 138550679928886) (lf 43433863667727) (lf 43433863667727)) (lf 63225610018867) (lf 120410819158163) (lf 2072701)) (node (lf 7896026205551422750854) (lf 33539064487963) (lf 52232909905995) (lf 3522863)) (node (lf 15100780697) (lf 12027736546106405347334) (lf 12987084341976450662480) (lf 3490145)) (node (lf 129204361715851) (lf 14832771277) (lf 139104396091627) (lf 123154966773776)))) (node (node (node (node (lf 4764917767) (lf 138548666662936) (lf 4764917767) (lf 4764917767)) (lf 15906250925) (lf 44535523155985) (lf 132507057856721)) (node (node (lf 12013756563) (lf 119861129461846) (lf 12013756563) (lf 12013756563)) (lf 3825639475) (lf 14832836821) (lf 8657969249)) (node (lf 102815008792731) (lf 4094124077) (lf 68725987057755) (lf 3375425)) (node (lf 10847144912192706764806) (lf 14027399367) (lf 15638257863) (lf 3539307))) (node (node (node (lf 1812062219) (lf 113260301500446) (lf 1812062219) (lf 1812062219)) (lf 11812593834) (lf 132505178595529) (lf 16443662547)) (node (node (lf 30238247673863) (lf 128657893703776) (lf 30238247673863) (lf 30238247673863)) (lf 9002857885867424759956) (lf 14564384979) (lf 3547567)) (node (lf 8043618172539944263826) (lf 139100906021037) (lf 123709890977949) (lf 3342667)) (node (lf 3825606697) (lf 58829979607051) (lf 131957033582792) (lf 3539315))) (node (node (node (lf 17043571204107) (lf 133052584837166) (lf 17043571204107) (lf 17043571204107)) (lf 97318524526737) (lf 63228026200147) (lf 134706483601589)) (node (node (lf 100615985488019) (lf 138554572243056) (lf 100615985488019) (lf 100615985488019)) (lf 3825655861) (lf 119311441764505) (lf 3178789)) (node (lf 1288081172555055118) (lf 1745097) (lf 6510338127) (lf 3211609)) (node (lf 58827026554891) (lf 5436448843) (lf 129207784521898) (lf 3473791))) (node (node (node (lf 10035389090457605750796) (lf 123157785346106) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 63225878470707) (lf 981902380739747986) (lf 14020102025498824900668)) (node (lf 7969822186296669536392) (lf 1414163272303001642) (lf 12765570287955625000986) (lf 3309875)) (node (lf 123155906789528) (lf 118210990497927) (lf 123709823844560) (lf 3342691)) (node (lf 1053937981860438154) (lf 1695823) (lf 139104127639725) (lf 133050571571216)))) (node (node (node (node (lf 13355901063) (lf 113260167282716) (lf 13355901063) (lf 13355901063)) (lf 1433647) (lf 53331750412305) (lf 132506990739632)) (node (node (lf 1220629) (lf 131955757547606) (lf 1220629) (lf 1220629)) (lf 3825639445) (lf 16443416725) (lf 3187075)) (node (lf 102814874558603) (lf 68723570860085) (lf 68725718605901) (lf 3522881)) (node (lf 100616656707719) (lf 14564335817) (lf 15504007335) (lf 3342701))) (node (node (node (lf 5033385995) (lf 126454441230366) (lf 5033385995) (lf 5033385995)) (lf 3288719405) (lf 132505178595473) (lf 16309313747)) (node (node (lf 30238650327047) (lf 138553498501216) (lf 30238650327047) (lf 30238650327047)) (lf 31339772698647) (lf 14430134423) (lf 3244303)) (node (lf 1286173) (lf 851282596235411612) (lf 121510733389981) (lf 3457359)) (node (lf 11879653543) (lf 120410416455883) (lf 1925227) (lf 3252619))) (node (node (node (lf 43431850270727) (lf 117659958689846) (lf 43431850270727) (lf 43431850270727)) (lf 132503030849681) (lf 63227757748243) (lf 138554908508340)) (node (lf 118208171532423) (lf 3825541145) (lf 123709622493337) (lf 3309861)) (node (lf 10671571094) (lf 47834058006599) (lf 6376087583) (lf 3473755)) (node (lf 10994736881380184383498) (lf 6241787981) (lf 62129722712109) (lf 85771570872336))) (node (node (node (lf 1204243) (lf 133053390143546) (lf 1204243) (lf 1204243)) (lf 11289920813158069854226) (lf 1744981) (lf 139104664395965)) (node (lf 50029859676187) (lf 1414162721943142426) (lf 121510733439131) (lf 3473719)) (node (lf 160532187676712) (lf 127007486173319) (lf 194621209395299) (lf 3457383)) (node (lf 4094009387) (lf 12322848423588720623686) (lf 1135039063399416012) (lf 86871619387416))))) (node (node (node (node (node (lf 1204363) (lf 119856968712216) (lf 1204363) (lf 1204363)) (lf 7315267629) (lf 114363102478534) (lf 62129722695761)) (node (node (lf 5570256915) (lf 123159127523406) (lf 5570256915) (lf 5570256915)) (lf 102816619585683) (lf 7852466261) (lf 139104060407996)) (node (lf 32437673615371) (lf 846779546229620890) (lf 120960977617050) (lf 3391803)) (node (lf 1368103) (lf 1646665) (lf 1892455) (lf 3309929))) (node (node (node (lf 110510650499207) (lf 128653330300956) (lf 110510650499207) (lf 110510650499207)) (lf 1360113478899417126) (lf 53331750363153) (lf 64329148555315)) (node (node (lf 954862087519248530) (lf 126458467762266) (lf 954862087519248530) (lf 954862087519248530)) (lf 12148170901) (lf 48934106488855) (lf 3293443)) (node (lf 102815008776331) (lf 4094009373) (lf 68725987057741) (lf 3293509)) (node (lf 1035927981531660455) (lf 15638012041) (lf 62129454243913) (lf 3506545))) (node (node (node (lf 13624369291) (lf 138549069316126) (lf 13624369291) (lf 13624369291)) (lf 62125695688721) (lf 132506252353681) (lf 2007157)) (node (node (lf 100615582834835) (lf 138553901154406) (lf 100615582834835) (lf 100615582834835)) (lf 12416639143) (lf 53332287348809) (lf 3522845)) (node (lf 14832345243) (lf 175930450870328) (lf 139103053717661) (lf 3342675)) (node (lf 15637749897) (lf 129206509461643) (lf 1630361895557480490) (lf 3391869))) (node (node (node (lf 43432789794827) (lf 131953610063926) (lf 43432789794827) (lf 43432789794827)) (lf 1080961228892078224) (lf 133605092925651) (lf 1892535)) (node (lf 7896026205551489900690) (lf 101716906541208) (lf 51133398278219) (lf 3309867)) (node (lf 15100797081) (lf 56630151012359) (lf 53332555800657) (lf 3318163)) (node (lf 129205167038635) (lf 14832738507) (lf 13429734148749316948012) (lf 113259361976336)))) (node (node (node (node (lf 2617368583) (lf 131951596797976) (lf 2617368583) (lf 2617368583)) (lf 11611234445) (lf 13893189830) (lf 13577380161132188991536)) (node (node (lf 10403111059) (lf 133054732320846) (lf 10403111059) (lf 10403111059)) (lf 1089971177462849682) (lf 14832804051) (lf 8658067569)) (node (lf 85232590957988797898440714) (lf 102816283967642) (lf 1810525) (lf 3522875)) (node (lf 56628540203047) (lf 5973352521) (lf 1612345848116068390) (lf 3441003))) (node (node (node (lf 900812294652502150) (lf 138548935098396) (lf 900812294652502150) (lf 900812294652502150)) (lf 97318524510375) (lf 132505178595533) (lf 1666395641519685682)) (node (node (lf 17044108140551) (lf 1785946) (lf 17044108140551) (lf 17044108140551)) (lf 12685058197) (lf 12617996333166656798742) (lf 3449251)) (node (lf 120409073868939) (lf 103916399665309) (lf 123709890978005) (lf 3342663)) (node (lf 3288670247) (lf 58829979639883) (lf 132506789404873) (lf 3424627))) (node (node (node (lf 86321394720907) (lf 123156980039726) (lf 86321394720907) (lf 86321394720907)) (lf 7583703081) (lf 1728595) (lf 1675407238955171892)) (node (node (lf 118208171548823) (lf 138554169589866) (lf 118208171548823) (lf 118208171548823)) (lf 12282290327) (lf 12691760790363645214744) (lf 3473695)) (node (lf 17044242358287) (lf 630857) (lf 9298167940976408625308) (lf 3473751)) (node (lf 58827831877675) (lf 1053962173263995018) (lf 129758144512170) (lf 3383707))) (node (node (node (lf 81605370651179753903570950) (lf 113262180548666) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 63225878454323) (lf 133605361377491) (lf 68727329366109)) (node (lf 1253401) (lf 33539064422427) (lf 50033349713947) (lf 3211569)) (node (lf 15100780689) (lf 118211393167559) (lf 15101305049) (lf 3514795)) (node (lf 129205167022219) (lf 15906513101) (lf 132507057873101) (lf 126453501706256)))) (node (node (node (node (lf 11208302727) (lf 86871887822876) (lf 11208302727) (lf 11208302727)) (lf 12684992653) (lf 53331750412361) (lf 132507057660081)) (node (node (lf 14161240211) (lf 123159664394326) (lf 14161240211) (lf 14161240211)) (lf 4094074931) (lf 16443449557) (lf 1056881)) (node (lf 120407194837147) (lf 4094124061) (lf 53332555816989) (lf 3408193)) (node (lf 100617059377319) (lf 14564270279) (lf 15638257831) (lf 3178861))) (node (node (node (lf 2885804043) (lf 117658348077086) (lf 2885804043) (lf 2885804043)) (lf 11812593830) (lf 114912858284177) (lf 16443662515)) (node (node (lf 47832447000599) (lf 131956428636256) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 14564384967) (lf 3383707)) (node (lf 8043618172539944263818) (lf 139100906021021) (lf 139103053766869) (lf 3359055)) (node (lf 7046832169) (lf 12175256455500821782538) (lf 131957033582760) (lf 3277173))) (node (node (node (lf 25839664226315) (lf 1425454) (lf 25839664226315) (lf 25839664226315)) (lf 132503030849709) (lf 63227623530515) (lf 139104664330421)) (node (node (lf 118208171532435) (lf 1982578) (lf 118208171532435) (lf 118208171532435)) (lf 3825655849) (lf 123709622509769) (lf 3195173)) (node (lf 1288081172555022350) (lf 1745101) (lf 6510338079) (lf 3359067)) (node (lf 58827831861259) (lf 6241755211) (lf 1941613) (lf 3506559))) (node (node (node (lf 10035389090457605734408) (lf 126456320278586) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 63225610002451) (lf 1089988771796639890) (lf 14020102025498824769596)) (node (lf 1269787) (lf 1414163272303001626) (lf 12765570287955624935450) (lf 3359031)) (node (lf 123155906789520) (lf 127007083520135) (lf 1859683) (lf 3359079)) (node (lf 1053944578930204810) (lf 44535523139599) (lf 139104396091597) (lf 1179664)))) (node (node (node (node (lf 13356032135) (lf 117658213859356) (lf 13356032135) (lf 13356032135)) (lf 26941189349415) (lf 62127843434513) (lf 132506990543024)) (node (node (lf 86321931657363) (lf 133055269191766) (lf 86321931657363) (lf 86321931657363)) (lf 7852204085) (lf 9003002018649834406036) (lf 3195139)) (node (lf 120407060603019) (lf 68723570860077) (lf 51133398229021) (lf 3547567)) (node (lf 127004935774343) (lf 15638077641) (lf 127008828350631) (lf 3285391))) (node (node (node (lf 10403029131) (lf 128653464518686) (lf 10403029131) (lf 10403029131)) (lf 3288719401) (lf 132506252353741) (lf 16309313715)) (node (node (lf 47830836371463) (lf 128658296356966) (lf 47830836371463) (lf 47830836371463)) (lf 1396146674501828646) (lf 14430036119) (lf 3457297)) (node (lf 51131384569883) (lf 1135011022027194524) (lf 139103053766813) (lf 3490127)) (node (lf 15637749927) (lf 129206509478091) (lf 58830516477995) (lf 3449251))) (node (node (node (lf 25840603766799) (lf 119858981978166) (lf 25840603766799) (lf 25840603766799)) (lf 132503030833297) (lf 63228026183699) (lf 1990887)) (node (lf 118209782210711) (lf 11511025036863824265240) (lf 123709622395033) (lf 3326245)) (node (lf 10671595673) (lf 56630151028807) (lf 6376054863) (lf 3490139)) (node (lf 102816082665643) (lf 7315529805) (lf 68726792478797) (lf 86871082516496))) (node (node (node (lf 1812127763) (lf 1523770) (lf 1812127763) (lf 1812127763)) (lf 11289920815357093109778) (lf 5973385299) (lf 139104127525053)) (node (lf 32437539397643) (lf 103916399648939) (lf 121510733373595) (lf 3506487)) (node (lf 1417385) (lf 1035945575865450695) (lf 133606435250403) (lf 3506535)) (node (lf 3020251149) (lf 12322848423588720623630) (lf 1080994218401956012) (lf 100065759117336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f8612882450fc1 0x237620d855507f9 0x102a46fc39d06b1 0x162a470c40f072a) (w 0x1f3c3bb48e386b6 0x1b263e786c891cb 0x1f3c38a48e78e2a 0x23ae085815291d3)) (q (w 0x22bc422887f0aa2 0x23be047830a91db 0xd2a38ec6b50e39 0x42c43a48f184a2) (w 0x136e26d835891e7 0x15b247ac7cf0dd1 0x1f5c34648f78aae 0x23ee36886b311f3))) (q (q (w 0x1f3434648fd82ae 0x1f3c3e648ff8d6e 0x15b43e6c68d0ed2 0x240e3e787049203) (w 0x1d9c36e49058ed2 0xd44483c17d0e4e 0x242e358877c9213 0x23a4374490d8b22)) (q (w 0x243e1e185028dd3 0x103446fc3e511bd 0x10c421b83589223 0x1b4e35a86d29227) (w 0x17a439287bd0f31 0x1dbc360491586a2 0x245e0f582388d83 0xc2248cc18f044d)))) (q (q (q (w 0x9141a5491b8512 0x1bac3d286ce923b 0x24861ad840c923f 0x2252491c4290ad9) (w 0x2292492c5510aa6 0x249649288970ab2 0x103a493c10b02a9 0xa3400449119222)) (q (w 0x1b543e086f09253 0x572378c17d04fa 0xc641a2492b81be 0x24b64818714868b) (w 0x1a4418c834705ea 0x24c62f6861a925f 0x24ce35886eb0455 0x17b42e649358d9e))) (q (q (w 0x1f1c3e4876a926f 0x1dbc3b6476b8ad6 0x15ac49dc71b1273 0x24fe3d2873c927b) (w 0x1bea39fc76f0e7d 0x1f2438b46af8d5e 0x1f3c3ab46fb8f8e 0x1acc38649418ed2)) (q (w 0x25163e487069287 0x250c3af49478d96 0x24f649e83489287 0x14c44a4c43306b1) (w 0x1f4e3e9868c9297 0x25362a1854106b1 0x253e29d83bd0a11 0xd2226ac4d509b5))))) (q (q (q (q (w 0x1ac437544db9276 0x24ce499871892a3 0x254e2aa855f112d 0x4d24aac4bf081d) (w 0xd6209ac137000e 0x4a40044137885a 0x15444584957824a 0x1f3c37b4959917a)) (q (w 0xb0c4aec71512b7 0x1d543e1872292bf 0x1acc37f496186a2 0x1d324b1c6d10586) (w 0x2596366874d8f7e 0x1f3c3a44967895e 0x25ae47f871492d3 0x1e943ea496d8692))) (q (q (w 0x8ac375c68d0dd6 0x1bb635a86ec92df 0x1cea4b8c7530456 0x14ec1ac49738e9a) (w 0x1f1e3e487c692eb 0xbda359c6b30da1 0x1b4638a86b70e0a 0x1b5a3a4c8e90e91)) (q (w 0x1c0e0be87030f86 0x1b6c13f86a50de5 0x23a639083508d4b 0x1aae0be86ab0dbd) (w 0xa761a8829d120d 0x15aa36fc0930a0d 0x23d43b449078f9a 0x4ac0ae49778456)))) (q (q (q (w 0x21d42a9887092f3 0x49c091800892f7 0x25fe093815c92fb 0x173a4c0c1eb0ba1) (w 0x24cc1a449838afe 0x261609280089267 0x1cda4c3c5330a0d 0x1f243ac47378f9e)) (q (w 0x10324c5c74b1313 0x24fc367498d86de 0x22ea4c8c401131f 0x1a6445d49938d2a) (w 0x24d649a8150932b 0xabc24d814b014d 0x126e1e285028297 0x229a4cbc1a30471))) (q (q (w 0x20ba4ccc8c308b2 0x25b24cdc319062e 0xc5c412499d8656 0xcac467499f90ee) (w 0x157445749a1904e 0x158c44849a3908a 0x158445049a5908a 0x1c0c16f49a7908a)) (q (w 0x1c0e2bc883e85bf 0x15e445a49a99086 0x26b60f482349357 0x187c30e839f0b71) (w 0x20f407d8824935f 0x1dbc3eb49b190ee 0x264e4c988d28faf 0x26ce1ce83a30c41)))))) (q (q (q (q (q (w 0x22924dac6b10f45 0x26de41188bd0a42 0x26e610682190ba1 0x1e2a4ddc3ef0c05) (w 0xdf4206478b8f9e 0x26fe0e982f8937b 0x60417149c18642 0x90c1a542e385ca)) (q (w 0x270e2a988ba85cb 0x1eba4e2c4050c35 0x272638489c78f7e 0x18023d5c7cf0f55) (w 0x1f3e310861d07de 0x16e431049cb838a 0x18041a983ef139b 0x272e4e589cf935e))) (q (q (w 0x141c28683e70799 0x274e4e188a093a3 0x824eac1c104c5 0x49445749d786f6) (w 0x1bec1a349d98012 0x155444846fb8cee 0x277626a84c093b7 0x224efc37b081d)) (q (w 0xf144f0c0dd01ae 0x23424f1c50d02ba 0x230a4f2c89d0cc2 0x227a4f3c6650cc2) (w 0x279e4f388990cbe 0x27a615182ab0615 0x278e0ae84bd13c5 0x7d2368c6d1068d)))) (q (q (q (w 0x27ae185830f041a 0x27b6443855b1149 0x1b544f7c7c10d35 0x7544f8c17d0002) (w 0xc441a349f3839a 0x27de2ab884493eb 0x22ea4fcc7c90f59 0x11c44e849fb93ee)) (q (w 0x27fe33288c493fb 0x74c1164a019142 0x281638a82e49407 0x1de63d687c90ef1) (w 0x22823d6c6651141 0x282646b8a078cc2 0x282e42e8663113d 0x282c334866110d1))) (q (q (w 0x8a4374834890d3 0x282e13482d08dd3 0x1a6e34e869b0001 0x199c34ec3950709) (w 0xf14074840f0816 0x22506c003000e 0x2822507c0db01aa 0x572508c2c504ea)) (q (w 0x742064a0d941a 0x49436f815c9427 0x28360948a0c8dbf 0x1a76207869d0815) (w 0x168a50ac20b03ed 0x283450749c5938a 0x154c4504a0d819a 0x8e450a8236942f))))) (q (q (q (q (w 0x279c0c7884c942b 0xc2c38a89f49433 0x3a437b80910d6e 0x1a2c0c3801b0586) (w 0xcbc0c249f58152 0x287616c88129437 0xc6417d892d068d 0x282446d887f04ea)) (q (w 0xbe217dc4a10d16 0xc641a38a1f925a 0x287417d4a218d16 0x274c334886b13a6) (w 0x5e2511c1c905f7 0x1034511823500f2 0x49408b800906f6 0x278c07b81290256))) (q (q (w 0xe840184a2393a6 0x215a0d3c1a713ae 0x23341d0c87f03a6 0x3dc09582fb13af) (w 0xbee4e989e31446 0x103c1de850113b9 0x4a4092800906f6 0x274c17d80cf02ba)) (q (w 0x274e4ed88ba85f7 0x14324edc12b0a0d 0xbec4e949dd8092 0x15442aa888485f7) (w 0x154445749ed93da 0xbec512c8bb1447 0x289e1de840e85f7 0xd6217dc2fb13f5)))) (q (q (q (w 0x101c3018a29886a 0x142425c846507e2 0x9d417e4a2b8a1a 0x1ad635a870e945b) (w 0x1c3e2e685d70cf1 0x207c2c1852b0642 0x103c1bd837d1146 0x244e985530d16)) (q (w 0x27dc17d8125022e 0x28be2a888af0c4a 0x288c518c3c313a5 0x1f1417d8045145e) (w 0x1732517c7050d6e 0x161c44883c30b06 0xc8433c85d71402 0x154c2aa868b0a56))) (q (q (w 0x278c40f4a338c4a 0xb644024a35903a 0x28e60af8a1c946f 0x28cc44989e31145) (w 0x155417d8a39146a 0xb0445789f70aa6 0x1544517815d0152 0x1adc3e2827513ee)) (q (w 0x1c1c35686f90e0a 0x27764ee80088e0b 0x37406b8a2f897a 0x2562519c9f702ba) (w 0x228a4acca330632 0xbd407b89590632 0x154c13a8705145a 0x166c2c147058392))))))) (q (q (q (q (q (q (w 0xfc41f685cd080e 0x26418581490a9e 0x1434284848f08ee 0x220c43883c30256) (w 0x154c2aa82fb124a 0x35c0ae414993ee 0x189438281490a9f 0x5744fb495993ee)) (q (w 0x28cc06e8a2e9467 0x1894382814912b2 0xf0c4ef495993ee 0x4944378009145f) (w 0xbec4ac812b008a 0x1c140a489f70aaa 0x5262a888af0c4a 0x1c16492866910bd))) (q (q (w 0x4944acc9df0011 0x17341088a2b008a 0x199442d85830786 0x27dc3128a170cd2) (w 0x15440a487050aaa 0x5262a98a0905f6 0x1c1649286611159 0x223c1e185830ba9)) (q (w 0x28ce0c7859093bf 0x1adc11c8777109a 0x103c3e2835b003e 0x207c00483210cf2) (w 0x45c094850f12f6 0x1434281812b024a 0x17442bb863d0bae 0x228c44183c30baa)))) (q (q (q (w 0x161c38289df0cc2 0xbec34589e710d2 0x27dc2a985550aa2 0xf0c448463d8292) (w 0x285c33285830baa 0x18940a4855505f6 0x5262a888af0c7a 0x175217dc6b10df9)) (q (w 0x173a31ec045008e 0x22ea382c1c90bae 0xf0c20741498292 0x17341088a2a8eef) (w 0x19842c183c30baa 0xe7c22448698cca 0x220a4efc61d0c3e 0x173a4f3c8870aa6))) (q (q (w 0x1ac438c49f78bda 0x28ae5188a24942f 0x8da518c6470d01 0xc5c3684a35803e) (w 0x7ac11a46d18d16 0x285e50b87a29477 0x1b4251ec3110d09 0x1c541a546d184ea)) (q (w 0x29062f68680947f 0x494521c37b0011 0x22444f1840f0252 0x28ac2aa85531142) (w 0x160a515c8bb13f6 0x2892522c6630cce 0x14dc4ba4a2b9456 0x1432523c50312eb))))) (q (q (q (q (w 0x292625c837512ae 0x292e27e84bd02b9 0x224a9c95313cd 0x125c32d49e7803a) (w 0xd1c4ae82c0949b 0x135406484c0949f 0x294e154868494a3 0x28c631585d71461)) (q (w 0x141a52ac6470d09 0x25d424d4a57825a 0xf1420784b906de 0x140c1b7897494b3) (w 0x1e943c84a5b881e 0x171c52fc70b14bb 0x1a02530c1d3145a 0x8d2531c6870562))) (q (q (w 0x8d2532c211042a 0x29a61068a678426 0x8d2535ca650d0e 0x6c0d54a6d837a) (w 0x29be11a8239037a 0x8e252dc4b914b5 0x29ce50a8a71808a 0x289217dc2fb0ef9)) (q (w 0xd623bec14914b6 0x140c29b853b1492 0x27ec0a4877d13da 0xac432d477d8972) (w 0xfa4512c6870d02 0xf3427f83571493 0x1984515814913da 0xf9c52449ed808e)))) (q (q (q (w 0x28ac0a483cf06ae 0x290c4f64a498cc2 0x1df40238a49024a 0x1df64fd84bf02ba) (w 0x1c2c521c27505ed 0x1e4411a86b11096 0x17fc2e081f70c2e 0x1a0418885d70432)) (q (w 0x130446f84970d0a 0x4ac07b8a2b01ba 0x10341de814913f6 0x292427f850113da) (w 0x243be83a9008e 0x27ec0238a49024a 0x212c530887e9097 0x29244fd812b01ee))) (q (q (w 0x28ac46683a9008e 0x1e440e985c49097 0x1c2c11a86b110a2 0x17fc17b81f70c2e) (w 0x1a0418885d70432 0x130446f84970d0a 0x15e443b89e104ea 0x4ac07b86651456)) (q (w 0x10341de814913f6 0x292427f850113da 0x212c3be83a9008e 0xbe2425ca2b119a) (w 0x21460e985c514be 0x7dc30b823510aa 0xc442eb82190bfe 0x237c24b86850d02)))))) (q (q (q (q (q (w 0x232c43e89e10982 0x4ac07b86611456 0x10341de814913f6 0x292427f850113da) (w 0x21563be83a9008e 0x1ac4424870b137d 0x7dc30b8791046a 0x175c10c85ff0b82)) (q (w 0x125c34286810622 0x27842bc84c111be 0x212c432886310b2 0x27b41de840d10aa) (w 0x292409584ff0a02 0x28ac0a480f7008e 0x1df4332866913f6 0x278c4e948498752))) (q (q (w 0x22ec4fd88491446 0x212e3e4878c9093 0x21560ae84bd0a19 0x1df4424840f13a5) (w 0x14dc23585028efb 0x140c31a86809093 0x21241ac853b07de 0x21f63be88a09093)) (q (w 0x74c17c8a5f0b85 0x29cc459884f0af2 0x7c1be83110bae 0x244bd86850d02) (w 0x3dc094812b0922 0x140c36f850908ee 0x22d442489751172 0x102c1ca887d0aa6)))) (q (q (q (w 0x27ec5158149081e 0x21263be8953124a 0x1ac4385831705f1 0x124423b484f8f22) (w 0x213e42785c490fb 0xa3a46fc4350819 0x185c2ff49bf8552 0x7d4341823713a7)) (q (w 0xa3a4f1c1830552 0x6c20689e3140e 0xc34048800913ce 0xef451581490616) (w 0x4ac0ae8a0d078a 0x254c49289fb1092 0x25d24f1c77d1386 0x10342838179086e))) (q (q (w 0x244f386410196 0x28341e28091051e 0x27ec424812b02ba 0xcc43be8953124a) (w 0x279e0a489e3066e 0x27b606580c50011 0x5e44fa8259046d 0x279c4f589ed146e)) (q (w 0xcd41988337030a 0x574506885d13c6 0x27ec51581490256 0x24944a98849078a) (w 0x28624f1c77d1386 0xb040c38275142a 0x18d443e49e79422 0x14fc36f85070d0a))))) (q (q (q (q (w 0xd1c1888317103e 0x279c37b86b70e2a 0x28ac0a4868b146e 0x217405489e312f6) (w 0x254c1e289ed141a 0x1df44e18849124a 0x15e42e346f793f6 0x28224f3ca011412)) (q (w 0x279a4f6ca010af2 0x1ab637c86ad0f1a 0x74c42687ad14dd 0x226c1d486ad0392) (w 0x28344f1897b1456 0x27ec424892512a6 0x2802356c77d1386 0x21343568a11031e))) (q (q (w 0x494004801b142a 0x2a4506885d0dee 0x254c42483c513f6 0x25ec4e18a2b124a) (w 0x298a356c77d13c6 0x664206818513a6 0x29cc5358235003e 0x226c0e481d3109a)) (q (w 0x1ac43c889e68def 0x1bdc18882f90e16 0xef41e281250012 0x3dc49284ff12a6) (w 0x25ec4fd86ad02ba 0x1df44e1889b13c6 0x52442483a91456 0x1a1c2eb884e8d63)))) (q (q (q (w 0x2440f86f70d62 0x3dc092811709fe 0x278c4bd86ad02ba 0xef41e289c31136) (w 0x24944a988490752 0x27ec51581490efa 0x1ebc3df878e8293 0xbd2356c62b0b82)) (q (w 0x16bc30d46b18d6a 0x1be60c385a28def 0x1d12385c4990d0d 0x16942c547458f82) (w 0x1e3612182288efb 0x252a398c7c10e61 0x10e42ba47918a5e 0x23c2424c5330f5f))) (q (q (w 0x90c3f9484d8d16 0x874122884f90a6 0x1f863f0884e90a7 0xc3a427c5d90cf1) (w 0x6c0ae48f18392 0x252e2ec8610924b 0x103a3bdc7bf0ef5 0x14c41ac47bf86f2)) (q (w 0x25ee298850292a7 0x101a4e1c49506b1 0x4940ae49e386de 0x27d60c1826693cf) (w 0x186c30f81c30b71 0x283626b835893f7 0x123c1ac4a1189a6 0x288e29789529433)))))))) (q (q (q (q (q (q (q (w 0xb0a515ca310b81 0x8e217dc58f05f6 0xf242864a3783da 0x297e52e85c49493) (w 0x19e209bc433026d 0x184235bc6b70f8a 0x27bc3904a618f42 0x27c2390c3510002)) (q (w 0x19724f7c26b04e6 0x22ba32ec67d0562 0xd6233ec8910ab6 0xa241874a6b8886) (w 0x29de188868694eb 0x140a53cc4970d01 0x63c4054a7b891a 0x1a6426d856894fb))) (q (q (w 0x1e9e3b787a689b7 0x29fe29d83c10a11 0x1f8a540c5330d09 0x1a940be4a8380be) (w 0x158405981528d4b 0x167e2cf8582950b 0x552543c7c90d95 0x2a2618c82f7128e)) (q (w 0x1f42545c7cd0ad1 0x1a342788a8d9312 0x15443488515151f 0x198433285829523) (w 0xeac1d887209527 0x140c02383cc8757 0xcac1a343b18a0e 0x18ec32d4a958d26)))) (q (q (q (w 0xfc43004a978552 0x2a6e095830a9533 0xbc62e382f10c61 0x1ade27886b70ead) (w 0x1d623abc5d90b81 0x11443904759950e 0x13741ac445188b6 0x10fc53544df89be)) (q (w 0xebc07e84f694d7 0x186c10a8a98950f 0xac41844a9d8c42 0x3ec0a94a9f8552) (w 0x2a8e28a84f69543 0x102a536ca6d0471 0x1dbc3d94aa5808e 0x1cd2553c75f0c56))) (q (q (w 0x41dc86a90e26 0x2aae2f985cc9553 0x1e9c3b64aad877e 0x169c212860c8edb) (w 0x2abe47d81528f4f 0x23f2558c3110619 0x106c3064ab380c2 0x259e4b38152956b)) (q (w 0x2aba55bc50f1515 0x1f5c3a84ab98216 0x1f4434647d78d1a 0x2aee2958a8a8fa3) (w 0xd4255ec5151515 0x1f5434647298e52 0x55a55fc7a50fab 0x1dbc3a84ac18182))))) (q (q (q (q (w 0x2b0e0b380e88ea3 0x1a3417e86b50fb1 0x1c0638f8700958b 0x2b1e34682c10fb2) (w 0x1e8a564c32105ed 0x2b2e30687a3957e 0x1f42566c4390815 0x106c2b547c98f92)) (q (w 0x1dae3b58678959f 0x15d2568c0c102a5 0xd42569c3f107de 0x1f2438347258e4a) (w 0x2af23e4c2f90e0f 0xefc2054abd8aa2 0x25ea56ac359026e 0x42c27b497b8782))) (q (q (w 0x1c9e393835095af 0x162c2c881b30b59 0x1d7e3b7875e8367 0x1cf256cc12f0a19) (w 0x304160473d957e 0x1c1e38382f6957f 0xf2a56dc5370d01 0x2b762e785cd0092)) (q (w 0x194456fc5410d01 0x2b8e287890695c3 0x2a363468a8d09e9 0x1872572c52f121d) (w 0xd8c1fe4ae78b4a 0x2bae1b188dc95d3 0x552576c06102a9 0x19724c8c0611322)))) (q (q (q (w 0x1a6447b465d8932 0x23ae2ae88ea91ef 0x248a551c5511545 0x158c4c849238d2a) (w 0x2bbe349899c9323 0x2353c6a70001 0x1a7c00046a98d52 0x1a8635080008d3f)) (q (w 0x5f2000c6a30001 0x1b5c0be46a38daa 0x1b5e36c817c8dab 0x5f236cc6db02f9) (w 0x1c8c1a8417d8dba 0x1a363ec868c86a3 0x1b1235fc7a50d7d 0x1c7c36346c58ede))) (q (q (w 0x1b6e3e087728d8f 0x1b8235dc7c10d75 0x1f0437146dd8f82 0x1a7e3e1869e8dc3) (w 0xd4236ac7c30da9 0x1ef435043518f86 0x1b5e3de86d68d43 0x2371c7bd0e49)) (q (w 0x1e7c36c40018f3e 0x1c7e3b3872c8db3 0x1c9a353c7670d4d 0x1c4c35447238ece) (w 0x1c4e2488a968d53 0xd12392c3ef13a5 0x158456843458d26 0x1cb63488abc8e4f)))))) (q (q (q (q (q (w 0x13e4258814f0805 0x1f544c4874d127e 0x2ba23b3c7d10fa6 0x5fc4e6476f875e) (w 0x27ec3b9c601042a 0x1e960808ac88f3f 0x2a3a3dec317068d 0x1140fa47c1875e)) (q (w 0x1e8e3d186108f87 0x102a3ecc6a70de9 0x3f439349cd877a 0x2a3e2fb89fa93a7) (w 0x186c31082150c01 0x1a1410c85fe952f 0x1aa2564cadf157b 0x55c05f8ad18176))) (q (q (w 0x2ba619486aa95bf 0x1dd2578c96b0695 0x1cf41ff47758d52 0xc3455289288e7b) (w 0x2bd6354874695e7 0x242257bc0050271 0x17643d14af9839e 0x16c410982628f47)) (q (w 0x17dc30d861f0d0e 0x2bf6227850695f7 0x2c062568aff81ee 0x1002581c3e50a05) (w 0xeaa582c05d06ce 0x1d7c3bf4b0788be 0xebc1b1858b09e2 0x2c2e4b583469613)))) (q (q (q (w 0xd363e5871d0699 0x1f2e00183850819 0x18a427a4b0d879e 0x19da3d2c6770f4a) (w 0x12443424b0f8c52 0x2c4e10886029623 0x12b258ac5cd0baa 0x1c8c3c34b17816e)) (q (w 0x2c6e4fc862a9633 0x1d3a58ec0bb0755 0x15e425585c114ba 0x2c7e22c83af06c6) (w 0x2422590c12b0a11 0x24222f1c5e50bc6 0xdb22efc5df0bc2 0x1a022f2c6a90e5e))) (q (q (w 0x3dc2844abd957a 0xf0c58a4b238752 0x2c9618c896c962b 0x1e9629081010f49) (w 0x13d2593c3630b15 0x1a1a594c0fd0a42 0x2a9c2784b2b8562 0x2cb61f385cc954f)) (q (w 0xd62597c5790b81 0x1a1c2a4c5470a92 0x2cce355879c9663 0x289453cc49514f1) (w 0x179e3cc85e6966b 0x186a59bc66513f5 0x187259cc399072a 0x5f259dc61f073e))))) (q (q (q (q (w 0x15fc2e64b3d8652 0xf741eb83fc967f 0xe400686a89683 0xf325a1c40107fa) (w 0xaec13d4b4587d2 0x1b8c3b1852c968f 0x2d2620d89008ec7 0x2d2e2f783c10b99)) (q (w 0x10041fe80390775 0x2d3e20d856c969b 0x2d461f183d70b81 0x14225a9c6ab0f11) (w 0xcd40fa4b558792 0x18ec1854b57861e 0x4841854b598d0a 0x2d76208861a96b7))) (q (q (w 0x15fc59f83e715b9 0x2cfe152828e8aff 0x2d861878b5f861a 0x2d8e1ce83a31261) (w 0x2d9638082690581 0x7bc5b3c11d0619 0x142404b847696d3 0x2db605f84b096d7)) (q (w 0x12aa5b7c0bf0755 0x79c3014b7186c6 0x2a5a5b9c5d50b9a 0x28925bac3530b5e) (w 0xf342844b778bee 0x11dc003809716f3 0x16bc2c14b7b8762 0x2df62f6893115ba)))) (q (q (q (w 0xd625bfc6ab0f75 0x2c4a29cc53d0a72 0x14f62e685d507e2 0x1b9636b86e503b5) (w 0x2c4e5a6873111d1 0x1daa5c0cb190b55 0x28aa3b5c52b0642 0x141c284844f0752)) (q (w 0x117405d84b09457 0x2e162f785cc9707 0x140a5c3c5ef0c35 0x26e43434b6b96d6) (w 0xc641a349b98bea 0x2e2e08d85069713 0x2aaa5c6c3190691 0xcd43434aab8782))) (q (q (w 0x2541474b8f8bea 0x1cd25c8c309061a 0x2d34033806b0d52 0x2d361b18b830802) (w 0x2e4e35186e103b1 0x2e563e989c70c55 0x98a5cbc33b0d0d 0xea427c4b998416)) (q (w 0x2e7653589309737 0x2dc2583c455160d 0x29ac5c34b7188b2 0x1f5e3eb8b70970f) (w 0x1a12311c25f0c45 0x2c40a94b9f8432 0xfc41f485029743 0x2e961f683589747))))))) (q (q (q (q (q (q (w 0x1a0a5d3c12b0619 0xc843d24ba98bf2 0x14f41ab8b6a8f4b 0x12344874bab962a) (w 0x2ebe1de8b6a975b 0x162a5d8c21103e1 0x1b543774bb38af2 0x1cc41dc425384a6)) (q (w 0xa6432743b991d2 0x1aaa36ac62b0c62 0x124448746ef849a 0x132458b47318932) (w 0x2ebe1ab8bae962f 0x3d25d5c3c31755 0x2ed61c2801d0032 0x13825dbc5390a11))) (q (q (w 0x13862f68b6314f2 0x101a5d6c4951759 0xefc5c24bb986e2 0x2eee1aa854a970b) (w 0x2ef6125824f0d55 0x102a378c2950de1 0x1ee43264bbf8752 0xf9c4e14bc18e46)) (q (w 0x2f0e2438bc09387 0xf1c2054bc58542 0x19e45e28672978f 0x2f161f4861a8ce7) (w 0x278a514c42f1451 0x29e41ac49e3886a 0x2f2e2f68b631793 0x1dca5e6c0c111d5)))) (q (q (q (w 0x2f1454b477387d2 0x1dce3b989fa978b 0x28625e7c28d061d 0x1bcc13d4a1987ce) (w 0x2f4e0e485c697a3 0x103a5eac2690c61 0x11b42834bd786fa 0x2f6e0eb85c697b3)) (q (w 0x2dda5c5c4731715 0xfbc1ac4b7786ae 0x2f7e1ab85fe97bb 0x10323b6c76d0c25) (w 0x11642564be186e6 0x2f9622c84aa97c7 0x12c25f3c9290615 0xbe25f4c4f11316))) (q (q (w 0xe5c2064beb9286 0x2c6e58d874a97db 0x13d25f7c09908ed 0x7a41864bf18202) (w 0xf84244829c97e7 0x50c0a081b5040a 0x81608880088287 0xc3a14ec31712d9)) (q (w 0xc5c1a443e183d6 0x81608982048913 0x20625fac1ef061d 0x285c4a54bf782c2) (w 0x40c08386a8942f 0xd1c14f867697f3 0x8fc3514bfb864a 0x287c5c64bfd847a))))) (q (q (q (q (w 0x4243534bff8632 0x25042794c01820a 0xb6c1a344f38ad6 0x8fc0be49418626) (w 0x1a642b64c03847a 0xc3a602c5650292 0x1a1a603c30d054a 0x4841864c098a82)) (q (w 0x1bbe12486ee9817 0xc32606c5970465 0x186411b4c0f83d6 0x304e12b82349823) (w 0x305609280c502b9 0x11d2608c5971821 0x6ac11c4c17891a 0xe45544c1994da))) (q (q (w 0x306e00f82389553 0x140a4a9c49512a5 0x19aa60ec509012e 0xf3a60fc5810c8a) (w 0x3086206840f07ca 0x262e27c898b0955 0x17542e783e90795 0x30963b48c049847)) (q (w 0x48419b8b590a0d 0xa341854b598a7e 0x30a634c88f8984f 0x1a1a615c5a10355) (w 0x6aa616c213042a 0x66c1194c2f837e 0xc3404a83089863 0x30ce109861e812b)))) (q (q (q (w 0x30d607e855d02a9 0x141a61bc37106b1 0x10d42034c3992ea 0x30f62eb85c29877) (w 0x1cca3bcc7790c55 0x95c4d74c3f8dae 0x1bb41144c4182fe 0x31163ab88bc9887)) (q (w 0xd22623c0d713cd 0xb645274c49943e 0xd2a527c3170d16 0x244004495f92be) (w 0x14242478ba49897 0x31361ca8ba58a1a 0x27c2627c5e10ce9 0x7a45b04c5183fa))) (q (q (w 0x94450b8b8c98a7 0x31560d08a14942f 0x15f262bc2d912bd 0x3404082750eea) (w 0xafc2c881d303a2 0x2394113822b0586 0xd2c38a88f512b6 0xb64121818f0d16)) (q (w 0x22dc21e87ec8eeb 0x17324adc2450486 0x102a5d8c5d51762 0x27c2626c40f189a) (w 0x18aa62cc1910316 0x27243174c5b8af2 0x317e13a862e98bb 0x18ba630c6e10d45)))))) (q (q (q (q (q (w 0x1bb41134c6393f2 0x319e13a82be98cb 0x2e32634c2190c05 0x7240254c6b8486) (w 0x2d5e5ab830a8097 0x2b6423b848f0a11 0xc00380e898db 0x31c62088bbe98df)) (q (w 0x237a639c48f08ed 0x11ac61c48df86e6 0xe642064c7586b2 0x30e263bc435152e) (w 0x2c461aa85371622 0xbd263cc4350709 0x1a1a135c26b063a 0x9d4527431d8bf6))) (q (q (w 0x31ee1f383ce949f 0xe1263ec3990709 0x15644574c7f872e 0x320e2bc862c9903) (w 0x32162e783e90ba9 0x321e031806d0fbd 0x321c41a805f0fcd 0x32261b18400990f)) (q (w 0x8b2645c37f0041 0x1b447e46eb8dd6 0x25be0c7896e991b 0x2d3a647c0c10959) (w 0x3ec4144b4f8d2a 0x173a648c87b1082 0x51c2a64c938be2 0x106c1ff4c958aea)))) (q (q (q (w 0x2ad634a8ab4992f 0x32142e78c690619 0x1ac6358868c98d3 0x1a9c3734c998632) (w 0xc320ecc1d91937 0x77c11a4c9d824e 0x13f42478478993f 0x14841a6884e89fb)) (q (w 0x126432d434d8656 0x328e3438ca18d06 0x3296062812302b9 0x11da653c0990a19) (w 0xaac1844ca98cc6 0x17d46508b8e9957 0xcd45c84ca1866a 0x32be2478474995b))) (q (q (w 0x1a02385c70b0cb5 0x78c50a4b9f973e 0x17e46204cb18472 0x78c2fa85ce9883) (w 0x77c534830c9967 0xa8e1518caa996b 0x2232385c70b0cb1 0x20ba655c41d0852)) (q (w 0x21d2417c5150a2e 0x29ac3104cb792fa 0x1cde39b83fe9973 0xff265dc5ed0c39) (w 0x3740ae4cbd875e 0x208429588b0997f 0xd8c42d482f905e 0x330e2bc88629983))))) (q (q (q (q (w 0xc22662c3f10bfd 0x7ac6114cc78662 0x33260f585d49847 0x1532665c65f183d) (w 0x26da2a6c35306aa 0x176441f49b7905e 0x1a0c6628684999b 0x8da667c2ad198b)) (q (w 0x66411b4cd1834a 0x9640cc823099a7 0x335e00d823699ab 0xfb44a689750a95) (w 0x324a66cc4990a92 0x47c2844cdb83c6 0xcdc6054cdd8792 0xa540408b469817))) (q (q (w 0xd545358b74968f 0x17b45958a4096eb 0x1a0c66c86869657 0x156c1d7873c99b3) (w 0x52434c8a8a8e7b 0xcdc0b94cdf8aca 0x338e535857499c3 0x13da672c5ed0d05)) (q (w 0x11141ac4ce7875e 0x33ae090850699d3 0x2b2a3bcc7790b15 0x170a565c68f0bb2) (w 0x145441c4ced83a6 0x33c61e1840a99df 0x2bc634c82d915e1 0x24362bc890d0fa9)))) (q (q (q (w 0x26ba679c39f0b75 0x6840104cf58432 0x132445d4cf781b6 0xd5c2254cf99026) (w 0x33e44504cfb86aa 0x200c264888299fb 0x10e42238c8699ff 0x70c0df82369a03)) (q (w 0x31de1a98c769a07 0x34161a983cf11c1 0xc2a683c0d502b9 0x7a46254d098506) (w 0x2e02685c30b061a 0x10c0294b8186ba 0x343e036885a9a1b 0x344639480650d51))) (q (q (w 0x24f2689c65706b1 0x32c004493d862e 0x1c9610a87249a2b 0x30aa27ec09709f9) (w 0x194456d4c2b803e 0x2e363498b8c95b7 0x252a56bc55d15ad 0x1a3c427494b8d1e)) (q (w 0x323e2b08c8e909f 0x2a1a5f1c55917c5 0x156c3b74a878ab6 0x2ca62ae8b288edf) (w 0x249a576c56315d9 0x156c5b849278aba 0x2e0e2b08b8296e3 0x2b021cec39d17d9))))))))) (q (q (q (q (q (q (q (q (w 0x155c6144ac18ac2 0x2b3e34a8ace97db 0xd1a614c1831941 0x156c3eb4ca18d32) (w 0x285e34b8a168faf 0x1bea5c0c3631701 0x15644c546fb8d26 0x2fa62ac8be89317)) (q (w 0x2fea279c55109e5 0x1a5c1a64bfb8d26 0x15862b08ade869b 0x1d9a56fc55f1611) (w 0x15545a747678ac6 0x2d362b18b4c9613 0x39e073800501d5 0x2c5a075c6950f4d))) (q (q (w 0x15645f247a78aa6 0x2d3e2aa8c96962f 0x2ffa2aac555159d 0x1a4c6354acf8d26) (w 0x2ffe0038c5297cb 0x1daa3e0c55b0f81 0xd4c5be476b8d22 0x2c963498b2496fb)) (q (w 0xd32629c6931931 0x157c58f434d84a2 0x31ae10885fe963f 0x325e35086bd00e1) (w 0x18fe2ce863f0b05 0x326602384ff079d 0x4c600180050261 0x163268bc50f0a0d)))) (q (q (q (w 0xc57b4d198af2 0x346e1e18c4c95ef 0x30ba68ec5db1211 0x1fe22ccc01f0b32) (w 0x2072617c893083a 0x7da68fc7dd083a 0x34862e480490422 0x8da691c3630b1d)) (q (w 0x31e42074d25830e 0xd8c4634c798816 0x65c4d74d279126 0x34141c24d298346) (w 0x12434e4d2b9842 0xd6c1d4898a9a5b 0x112c2ba4d2f8816 0x34c61aa8357091e))) (q (q (w 0x173c2e6804903e1 0x34ce5a985aa83e3 0x34d63f6841f110d 0x113469bc3c311c1) (w 0x173c64286029a73 0x68406d82d08c07 0xc1e3869c9a77 0x34fe1e28c4c9a7b)) (q (w 0x35064528be3112d 0xebc2e34d439172 0x351e1aa83829a8b 0x101a6a4c6170b99) (w 0x123407a4d4b896e 0x1dca050c0a10136 0xfcc0294d4d87ca 0x1f0e3e1830a87e7))))) (q (q (q (q (w 0x18aa6a7c5f90d0d 0x1c2c5d44d5188b2 0x14cc3434ba98bf2 0x355604a80089aa7) (w 0x6126abc1eb0b9d 0x14844574d598502 0x14844564d5b905a 0x7f45c94d5d9056)) (q (w 0x1c4636c87109727 0x357e24984910569 0x4ca51aca35081d 0x358604a830d008e) (w 0xc2a6b1c5730815 0x2192653c12d194e 0x35962eb85d91302 0x2b626b3c1210a11))) (q (q (w 0xccc1864ad98792 0x97411a4d699ab2 0x35a66b4830e9ad7 0x333a6b6cbbd0e51) (w 0x13f43424ccf8306 0x2f7c32d4d6f8e26 0x35825efccc51946 0xa1c1844d7189fe)) (q (w 0x2f7c10a8ca29ae7 0x180c10a85ce9aeb 0x345e2278d169aef 0x20d26bcc0490815) (w 0x9d41604d7b86c6 0x35fe198830a9afb 0x360647c873f0805 0x5224afc68b12bd)))) (q (q (q (w 0x317417e4d838ae2 0x142428180f7089e 0x36160ef809498bb 0x361e444818f10b5) (w 0x16b26c4c0fb1041 0x15e44534b199632 0x221c1d788a49b17 0x36260858d889b1b)) (q (w 0x363e06080b11009 0x219217dc18f05f5 0x205a6c8c85903a6 0x206a6c9c1010216) (w 0x2cc4384d9581fa 0x2172400c8011066 0x21c66c787ff0166 0x363e0c780b11015))) (q (q (w 0x365e2eb83a90b89 0x2312632cc650d19 0x18826ccc86b031e 0x1a3c3ea4d9b887a) (w 0xd8c03684029b3b 0x368606082c29b3f 0x8ac113803718a1 0x17a62f4860e9b47)) (q (w 0x5f26d2c2450691 0x226d3c1b1053e 0x36ae0648da981a6 0x350a6d6c06d02ad) (w 0x116462f4d438ea2 0xd8c1d788be98bf 0x234a6d7c40107fe 0x125c2714db18d2e)))))) (q (q (q (q (q (w 0x2fae5f584f69b67 0x20da6dac6930cf1 0xc945744db780be 0x36e601b81dc95d3) (w 0x148e29385230e51 0x8aa6ddc3c90ba9 0x6526dcc2271b72 0x6561138229001e)) (q (w 0x64a684c1191a11 0x1b740ca41938026 0xf8c48a41958d46 0x36f60f68234922b) (w 0x15aa6dfca5d0b85 0xf0c60e4dc18a2a 0x37160d082369b87 0x1e2c17c8b230b8d))) (q (q (w 0xf142054b239206 0x19142e5850c9b8f 0x41c34d4dc988e6 0x37361e18acc9b97) (w 0x2c2a2f3c6d70bcd 0x11843184dcf8aae 0x37460b3814888c3 0x37026e9c42d1399)) (q (w 0x1a6a6e0c68f0852 0x16c465d4dd5817a 0x37663ac8a869baf 0x15d26edcb3b12e9) (w 0x145c5f84ddd826e 0x120e241864e9bbf 0x294a36ec6dd0d45 0x10a43084a53854a)))) (q (q (q (w 0x378e13a87069bc3 0x241a6f2c1c90469 0x9145924de78a2e 0x16441c685ac9bd3) (w 0x40c6e54deb8b1a 0x37526f6c6a31b97 0x145433b4dd58172 0x1ac60e986b09bdf)) (q (w 0x18c22bec57d0b21 0x15ec241c62d0906 0x1a8c35586db0f76 0x1a403286a68af7) (w 0x37ce0e582269be3 0x16aa6fac6510d09 0x824308860f0722 0x17b430f4df78406))) (q (q (w 0x37ee43888369bf3 0x373a6fec4390c41 0x1146264dcf8d32 0x1d542674dff8baa) (w 0x8542e844cf86a2 0x11046744e018416 0x380e0e982f499d3 0x8da702c5790c61)) (q (w 0x25ac48e4e07832e 0x382603183fe92d7 0x17aa705c4450ded 0xf642f54b339666) (w 0x16bc22286209c1b 0x2cc67058b309c1f 0x15e43e8884b0b8d 0x23f40098dca9c23))))) (q (q (q (q (w 0x1acc036822d02aa 0x384e3ea895111f2 0x300a70ac7891bd5 0x16cc1ac4e179be2) (w 0x2efe5df85c49c33 0x217a70dc0630451 0x1f6413f4e1d8e5a 0x236c28a88ae84ff)) (q (w 0x387e0ef87ce8fb3 0x22425b3c1e916cd 0x366a710c56b083a 0x83419f4d9b8b62) (w 0x43a711c30b061e 0x2332087c6a10d86 0x2fb2712c363121a 0x8dc42b4e278d66))) (q (q (w 0x8ec0c382231c53 0x9fe042827e9c57 0x1a32204c35b0811 0x9341a54c439886) (w 0x1c441964e2d85ae 0x1c46195881c865b 0x1a8a717c3631465 0x1b6c2be4e3185aa)) (q (w 0x1b6e02f87dc8afb 0x236a710ce210fed 0x3884719c82d0a56 0x1f9c20d87f29c6b) (w 0x129c2004cab9956 0x23e448088fd0e7e 0x38e621488d29c6f 0x25842684e3b8ad6)))) (q (q (q (w 0x281647f8a0492c3 0x8d271ec41d1109 0x20c212ac1df04aa 0x28744354d0f9a1e) (w 0x387670e886c9c7f 0x128443880b70ff9 0x324e0f38c929c83 0x25b2721c2591c0d)) (q (w 0x129427a4e45848a 0x17c3f94e478ebe 0x392e19881849c93 0x1a46884e4d866a) (w 0x30d422f847f07aa 0xe3c36984f509ee 0x241c3468a8b1312 0x344607e85170fa2))) (q (q (w 0x393e12f82610309 0x29562878a550c5d 0x34464168d1111ad 0x2a2c47c8e47155d) (w 0x1d4427484ac9c8f 0x394647c8a8b155e 0xc22729c4210e41 0x90c3fb47c38f86)) (q (w 0x2d1272bc3491cab 0x17425a2c0490b92 0x38944624e598792 0x14543f54e2591ae) (w 0xfb42244e5b8ff2 0x33be67788469cbb 0x2356414832b11a9 0x1ca272fc69b0f2d))))))) (q (q (q (q (q (q (w 0x1aaa730c5290a4a 0x42c7234e638646 0x290c4e48c5e9ccb 0x317e2b087289393) (w 0x389c0aa82ef1885 0x2254060885e9887 0x399e08287209c4f 0x394a734c6b31869)) (q (w 0x131c7238907020a 0xe2c1b64e53898a 0x26241ea84f686db 0x39ae28987d1120e) (w 0x39b600180050265 0x39be1a3891d11a9 0x39c60c28d591afd 0x612739cae90a45))) (q (q (w 0x42c42c4e758552 0x39e62878b2a9cef 0x10aa73dc5131211 0x310a215c6e30e86) (w 0xc5c3ee47438d32 0x39f614a82de9887 0x2ff40aa82ef1c25 0x1a645f687430d66)) (q (w 0x2f023a1c31300da 0x9846cd4e138722 0x39fe08c80089b37 0xa7c33a4e81823a) (w 0x391634b8e449d07 0x4324cec6991339 0x348a086c6a10d86 0xd8c2c846c3831e)))) (q (q (q (w 0x222c2ec888c9a47 0x3a1e16a86aa9d0b 0x2402744c53f0d0d 0xa72745c4c7082e) (w 0x8643e7429d8d32 0x143c2854e8d8c3a 0x394c545450b8752 0x3a3e22987209ca7)) (q (w 0x13e2748c517150d 0x612749c109076a 0x3a5e0e18e958416 0x206a712ce251121) (w 0x346274cc8791d22 0x74c4664e9b831e 0x2cc7284e9d90fe 0x2cc4094e518992))) (q (q (w 0x224420e87f69d3f 0x3a8e02f87e49d43 0x236a752c0b31541 0x228a753ce210a2a) (w 0x234a754c8150992 0x1f342b588910836 0x3a1674288928f9b 0x3aae0aa875919cd)) (q (w 0x1f4c557874d1601 0xf0c5d84b018166 0x132455b8b009d5b 0x7c62f681f0956f) (w 0x33ac1858b1117dd 0x22ba580c1210a7e 0x42c4584bef9d4e 0x33744574ea79102))))) (q (q (q (q (w 0x236c28785151c66 0x3abe33488a099bb 0x1cde3b4841d0e6d 0x2442758c1ef0ba9) (w 0x12441d8437986f2 0x1a14343865b0bf6 0xaa615482908bf7 0x6a2759c5b10f9d)) (q (w 0x1ac446641a9803e 0x34f45d84eb590fe 0x3ade33383c30cd2 0x3ae655088eb1041) (w 0xd5c1e0853d16d5 0x1fdc6f088d29d77 0x30bc2958d1e9bc3 0x1fec264881e9d7b))) (q (q (w 0x1fdc03188909d7f 0x32661f38c989d83 0x342210dc21b07e5 0xadc72043f3865e) (w 0x32262af8c889a13 0x32f2667c2ab199d 0x15446ef4cbd8ab6 0x155e2ab8aa09bbf)) (q (w 0x23ba2aec55d1d25 0x157c6cf48ef8122 0x247634b891c9b3f 0x2b222a8c5511b81) (w 0x60c5d44ac98a82 0x34c62468d309753 0x24f26e0c1231a0d 0x15646d746998d32)))) (q (q (q (w 0x5ee0bd8df68ab3 0x38ea2b1c5631919 0xcdc580493d8aa6 0x32366b8830c9603) (w 0x38d26b8c55b1b01 0x1a446f745538aa6 0x156e2ad8ce69b03 0x1e8a564c6511591)) (q (w 0x2d2c75d47a38d1e 0x339e20e83fe9697 0x11dc247835716f1 0x2ddc6894b7993a2) (w 0xb426d7c9750d0a 0x82c0fa4def830e 0x38d62ec88b49bef 0x15d26bdcd7b1079))) (q (q (w 0x1cc467d4e3b8a66 0x2a04526865b0aea 0xd8c453465b8a66 0x224420f8c889c83) (w 0x3a4e3fb88c51d82 0x2f4275dc2870011 0x38944504bd18002 0x20b475288449c4b)) (q (w 0x3b0e450881310fe 0xdaa67accf5139d 0x169c484472f8e5e 0x3ec17b49098b52) (w 0x3622763c3211d8b 0x3b0a764c0f71872 0x145c45748fb91f6 0x23342ec8de09d87)))))) (q (q (q (q (q (w 0x89a6f0c8d311b6 0x4a42844ecb848a 0xb341874ecd878a 0x10262088408859b) (w 0x174420582151375 0x3b3e0f683c7046a 0x39c2768c311060d 0x39c2769c30d066a)) (q (w 0xd620f2ced303ca 0xc2a738c36f129e 0x7b46dd4ed39d76 0x7ac143830e9b77) (w 0x3b5e29f85069dab 0x1c276cc3371da5 0x1ca435e8e8b084e 0x3405d86a90d42))) (q (q (w 0x170c1d4804a884f 0x13c2ec85790eae 0x20b45b48de1119a 0x26743d0884b0622) (w 0x235c47f87d11c8a 0x91446288db0cc6 0x17745bf404b91a6 0x23342bc85c30906)) (q (w 0xa240e481ef11ae 0xc2c186829b04d2 0x212c4fc8311123a 0x23fc3e88e450e2a) (w 0x12c33681e5035a 0x12e4698857118a 0x12c72283111da5 0x236a025c8d310ae)))) (q (q (q (w 0x169c73d404f9bd2 0x184c48384850b52 0x1e843b484291246 0x31646d14b6991fe) (w 0x5ac40980ab05ba 0x2114476892700d2 0xcc4698857048a 0x22bc43f8313062a)) (q (w 0x22bc5b487f702c2 0x1a3437688f90d66 0x20b47228313062a 0x2474122887f053a) (w 0x215c46988ff0e2a 0x171c2c48c6496ff 0x224446689d711ba 0x14241d483c50792))) (q (q (w 0x212c4168b7f0a7e 0x23e43e8829d0e7e 0x21fc4698857048a 0x234c42b88c5009e) (w 0x17a2027c04b10fe 0x5f411385a90742 0x1946f88c590f36 0x211408589271cd6)) (q (w 0x1f45b487f702c2 0x1acc47f87a11bd2 0xc5434686ed11f2 0xa744168e450626) (w 0xe8642b824510fe 0xf0c46689d71c21 0x235c4508aeb1122 0x141c5c583a908e2))))) (q (q (q (q (w 0xe84457853f183a 0x37a439f882d11b6 0x215c12288f9053a 0x12c027800910fe) (w 0x235a025c8c511a6 0x8ec4d6404f8cc6 0x7a4186831112da 0x93c2f143a18096)) (q (w 0x11fc4ce832b0cf2 0xa4c6bf84f111b6 0x390c20581850752 0x109444887f704aa) (w 0x241c2aa84110852 0x1f143b485171516 0x178e47c875f11fe 0x113c45080d90135))) (q (q (w 0x235c05184f108b2 0x102c33181850752 0x104444882551c86 0x154448385550fee) (w 0x20b476c88db0a2a 0x2414388d30bc6 0x23e43af88ff0ed2 0xb440cb81848147)) (q (w 0x204c16f80c70526 0x19a442288a1156e 0x92c12782d31b82 0xc440ef896d068e) (w 0x28c4578ed3061e 0x234c15b88ff0e2a 0x12c1d08009050e 0x11fc14a8d6c8147)))) (q (q (q (w 0x2a2c7358707084a 0x4046f38ddf068e 0x1c5418b8517053a 0x36647c875f11fe) (w 0x57c3fb8cfd1245 0x24021d0c56502c2 0x13e428884a5084e 0x42c4938e651cd6)) (q (w 0xea41d0884511da 0xcc10e88a10d3a 0x1d7c35988ff0ed2 0x22bc06c882d11f2) (w 0x16a416f43a190fe 0x12c33483a0884f 0x24221d0c0a311a6 0x155430985130a22))) (q (q (w 0xc4c1d088910836 0x1e843b4896d062a 0x21fc46988c511fe 0x6121d0c8af0146) (w 0x1af40f086d70526 0xfd40388e43046a 0x1c63fb8033043a 0x1cfc7458b1d15d5)) (q (w 0x1da42aa851111f2 0x1c44488eaf11fe 0x21144768927001a 0x92c12787f702c2) (w 0x20b41d0823b04a2 0x1acc02588af01b2 0x2314051887f11f2 0xe8669f807191a6)))))))) (q (q (q (q (q (q (q (w 0x14241d48aeb1d5d 0x3a0c1a345518a1e 0x2c9418c85d9177a 0x2d043b187291626) (w 0x1f1438a8e8b06c6 0x121420d88f90e7e 0x2d2447f87690aaa 0xf8c2d387628bc7)) (q (w 0x17a659286110c26 0xe8444885510aa9 0x23e43b4873f00e2 0x1c646988c511fe) (w 0x20b21d0c16b1025 0xa2c46b45518a7e 0x13e422784590136 0x204c04f869d0752))) (q (q (w 0x23b4728810b0152 0x1c40048d07108a 0x23e43af86b31142 0x21fc45780d9105a) (w 0x12c204fc8d30146 0x131427383ab001a 0xd8c6448aeb0aaa 0x224420d8b491d16)) (q (w 0x2403e88af013e 0x23fc3b488a100e2 0x231447c87510e7e 0x2434027409f91a6) (w 0x233450a835b030e 0x241c2088cf1081a 0x2bf4255428b918a 0x10442b3840d06b6)))) (q (q (q (w 0xa545de44e78a1e 0x3ec7308dcf0e0e 0x1fda35ec317053a 0x17a412886d782d6) (w 0x131426386bd105a 0xa2c273890119fa 0x12c2b28d07108a 0x1e8445080710012)) (q (w 0x21fc47c875111fe 0x139446988c50146 0x3054422404b813e 0x178c2aa8cfd0d7a) (w 0x12c4488b491d16 0x23fc3b4809f09ca 0x234c46285651142 0x1c400480a310fe))) (q (q (w 0xf0c34e404b8cd2 0x2abc05f8e5280e3 0x22bc28b86691142 0x4740978845105a) (w 0xcc07b88d3024e 0x131c480409f8096 0x144439040a3884a 0x23b473280bf0176)) (q (w 0x39ac4168113108a 0xcc07b88af01b2 0x21fc05188f90d66 0x92c1278e7c8227) (w 0xa743838dcf0517 0x21144168a85062e 0x1acc0898129023e 0x21fc07b88a111f2))))) (q (q (q (q (w 0x234c025809f0cd2 0x391c450409f856e 0x22bc28b86690227 0x4640968845105a) (w 0x27c00480f70246 0xc4c13e44e78096 0x13e43e48ac508b2 0x1bd43548039006e)) (q (w 0x2fc28887230e52 0x21144768113124e 0x1acc3af882d0222 0x23e406c8e6b0146) (w 0x21fc03e80f71142 0x234c15b8669115e 0x139c025809f0012 0x1c1c077828a8147))) (q (q (w 0x211447d829d1b9e 0x19a443f882d062e 0x139c05181250236 0x234c15b809f0012) (w 0x2242025c04b01ee 0x381204fc06d00e2 0x3b5400440a388b2 0x9f654783588227)) (q (w 0x2ea2145c25b1c0d 0x139e0f889f7041a 0x178e1ab842f04f9 0x17a612d81970465) (w 0x1af64fb820d03e1 0x376a3cdcbf31da5 0xd543b948fb8cfe 0x102c2328a289213)))) (q (q (q (w 0xe6c07a499d8d3a 0x38f43f54afd872e 0x2da6023869c963b 0x10325bfc5791a89) (w 0xb4c6f74bf3887a 0x7241a3822d182b 0xa1c769830f0622 0x139c4eb4d6d800e)) (q (w 0x90c5f2822911b6 0x3a3a6edc87f10ae 0xda41b08ddf88ba 0x1d441ee84af095a) (w 0x235c47c89011516 0x2a44508033118a 0x15940ae80cd19fa 0x341c00486631256))) (q (q (w 0x62c0fe82de9bc3 0x8a475780b30536 0x281447e896d0456 0x1bb415b805f0486) (w 0x39441d0418b8d1a 0x1fdc3348d111142 0x231442288af0316 0x22420c5c8571bc2)) (q (w 0x31b41d483c51b3e 0x10f46e343a19142 0x2433483a09a23 0x231442b88f90e7e) (w 0x215c02f8dda8743 0x9bc229862e9b8f 0xb7c1ea8729053e 0x367c71b8e8b0ac2)))))) (q (q (q (q (q (w 0x1f4c4e3873f0166 0x23e43598dad00da 0x8b41378c5888a7 0x1a3437689d71d6a) (w 0x1c3a6cfc87f10ae 0x139c1e488db19ba 0x25b4081823d1b3e 0x2244036874302aa)) (q (w 0x21fc6e387f71a22 0x1c543e286ed0742 0x23e447f868d0d66 0xcc6f088450096) (w 0x160c46288570012 0xe86331818b11ae 0x95c4b68d591da1 0x7a414589ad0476))) (q (q (w 0x1a7422c8b9a8e1f 0x1d7c3348b9b9142 0x21fc08588d711f2 0x7245bf88cc99bb) (w 0x1fdc12e8d6b1b7a 0x1f44359884b15da 0x42c66e889111f2 0x2314457870f10fe)) (q (w 0xe840048de1108a 0x1412387c8d70096 0x102c4ce841115c6 0x3c2b04505878a) (w 0x2e0c3c187890d36 0x389474583630366 0x1d4435985791142 0x23143e9877b11f2)))) (q (q (q (w 0x19a444888d7119a 0x160c3878dbb0a0a 0xcc6f088450c0a 0x198c02583a10012) (w 0x31c04f8d6c8743 0x83455b81f51026 0x19a4769830f1142 0xe840038845050e)) (q (w 0x1bb447f87150316 0x27e6f088570d1a 0x275c70883a90d39 0x19a446b88c5119a) (w 0x31e2c180071d5a 0x6d411e84531d5d 0x5546e7896d020e 0x31c448806d0e86))) (q (q (w 0x23e4359809f10fe 0xe846f08845056e 0x62c46b88c510ae 0xda45b6409f8cc6) (w 0xa6413d86f30002 0x1d7c4e3855d0c62 0x23e43e98b950ea2 0xba408988cd0af2)) (q (w 0x2e6a000c459056e 0x21fc5f6810b0ebe 0x211446288a10002 0xe8403e80071bc2) (w 0x19a445788d7013e 0x1d9c5b784b08003 0x1f5c7458363098a 0x3abc47c875108b2))))) (q (q (q (q (w 0x231446b80011122 0xe8403e8de1108a 0x4e2000c663115e 0x5a40a4409f82c6) (w 0x62e6988476818f 0x224213dca1f0911 0x99a1d0c8a10abe 0x2c8c38a44538382)) (q (w 0x235c18b84890af2 0x236c299868b105a 0x21fc0e98acf0292 0x267c0e9827a8a0b) (w 0x1a2c2828877104a 0x9ee3f088cd10ae 0xcf415282ab05a1 0x242453c8a810432))) (q (q (w 0x15d400f84e3092e 0x2b3421c8c99081a 0x31c75b827b11be 0x4ac07b816302ce) (w 0x199c52280db02ba 0x9ee1d081490cc6 0x99c0c0833d0cb5 0x28541e18acd1756)) (q (w 0x9ec0d082371962 0x58c0958a450cc6 0x36c06383a102ba 0x160a063c0030292) (w 0xf0c3bb8bb106fa 0x31c4d3427b8006 0x2c541818a80818f 0x31a282c3c30baa)))) (q (q (q (w 0x320445040c78cd2 0x31e33480c70ac3 0x2f94496899b1c05 0x196e3fb88db10fe) (w 0x1bce0a4894d0ae9 0xd1c4268c430fc9 0x1d0e1438b568e1f 0x31b2484c87d1579)) (q (w 0x11da496c007025e 0x52428685090a5e 0x60c10c85fa88ef 0xec42328a250bfe) (w 0x269a2fdc1490a66 0x4945ec499d8cd2 0x2daa50fc009133f 0x279a55bc35707d2))) (q (q (w 0x11da591c99d01aa 0x2c8c0048129078a 0x19a4331899d018e 0x62e0c58148818f) (w 0x158433480c70741 0x1a2c38740c78cd2 0x134c26b827c88ef 0x7ac131470f8872)) (q (w 0x2c8e1cc8382933b 0x2cd25b6c47114ad 0xec25b7ca1107de 0x2b4c2fd4b039606) (w 0x2e8a2fdc149144a 0x5245088b35096a 0x17ee53585fa95a7 0x2e6e2e783030d0d))))))) (q (q (q (q (q (q (w 0x2ec63d4871d1099 0x5245ecc3bd1421 0x140c259840698db 0x15d44d28c6d080f) (w 0x522259c9a70292 0x8ec7144c6d9422 0x5444a5805f19bb 0x1e543c586d30f42)) (q (w 0x23344f687f70eae 0x6c469884511b6 0x2a40478da901c6 0x3dc1d484050982) (w 0x31c24d85070a06 0x10b463684a10876 0x52425984390822 0x119409b40e3934a))) (q (q (w 0x52425980e302a3 0x54448740e3934a 0x5244d284b301c6 0x91c02f893481c7) (w 0x5ca0a8c0c71b32 0x54442b8a1519d6 0x1fdc00480d30036 0x2a404788d3108a)) (q (w 0x140c07b84050982 0x2b94332849b0a0e 0x38c5b7813708ca 0x2694259843b0872) (w 0xf14496408f8292 0x268c04789a681a7 0x352c1df8a10811f 0x5461f48b3481c7)))) (q (q (q (w 0x23e4d38661011d 0x126e1288bb11295 0x4da259cd091bf5 0x1e5621c842d1592) (w 0x215c1958d991265 0x31c34588db105a 0x24ce4c68358921f 0x23c298c52f0a62)) (q (w 0x5242b889a50292 0x213a047c9a7011e 0x23c4d149358656 0x216420f8a16811f) (w 0x21b442d88650fc6 0x1b4443f49a390ce 0x28744d2c8d7105a 0x31c07b812b1346))) (q (q (w 0x524047816902c6 0x2ec6063886a934f 0x234441486d110f5 0x31b60a4808f02c6) (w 0x230c41286d110ed 0x34260a4808f02c6 0x269a01fc03f00a1 0xec45d18ad3166e)) (q (w 0x141c0a4866109b2 0x25ec5064051896a 0x52425a84d300a2 0x1460a4856f0cfa) (w 0x5224bdc1671c7d 0x52451180510aea 0x269e71d814880a3 0xec2028c0510cf9))))) (q (q (q (q (w 0xe82506c35708d6 0x38fc54a405180a2 0x23c063814902ce 0x19e42eb8b3695a7) (w 0xd3438b88d30f8e 0x1fdc50e832b15a6 0x59c0b4882d1ab6 0x23c0a4868b02c6)) (q (w 0x236c063886b115e 0x5442054b37919a 0x5244a686f31422 0x54659b866100a2) (w 0x23c1bd80dd0981 0x48c567887e966f 0x2406b815d01ee 0x173c50c81c9166e))) (q (q (w 0x27ec46982510a7a 0x1c5c3e386790bae 0x1fdc4168ad30656 0x2f1c34586f311b6) (w 0x5a40b185750a1e 0x19942c18149011e 0x14f60a8866100a2 0x14f40a480e300a1)) (q (w 0x288c2ba40e382a2 0x101a0a8c0e30292 0x1440a48bd912a6 0x1584071c15101c6) (w 0x5242ba8a2302a3 0x14f6637815c880f 0x29cc42b865b1199 0x307c1c2801f04d2)))) (q (q (q (w 0x141c095840d0cbe 0x2eb40b48163018e 0x125c246805102a2 0x524047816709c6) (w 0x21fa2b0c40701c6 0x20b405b8a4f13b6 0x228443588d71026 0x59c271848d0ac2)) (q (w 0x31c0a48a2302c6 0x54420380e3011e 0x241be8c1e8ac3 0x4ac19e840d054a) (w 0x2af461c86850bf2 0x29e42468497133e 0x59c2718357175a 0x15842998ecd02c6))) (q (q (w 0x14404780c70292 0x1460a8840701c6 0x19f2071c3350309 0x32044508051131a) (w 0x215c6cc895e82a3 0x177a203c0c710d6 0x1f1c2c68679031a 0x1c5c324864b11ca)) (q (w 0xcac56986fb0e2a 0x233446b882d13da 0x19844ff886b11b6 0x12841c3868b0b4a) (w 0x23c0b38e3f02c6 0x63628780c70292 0x12f40ad89dd14dd 0x23c06380d701ba)))))) (q (q (q (q (q (w 0x4a41ba80088ac3 0x311c525815d0982 0x15840a484d7011e 0x215c760890e8ac3) (w 0x63454e85610fc2 0x23c0b48163134e 0x52426b85750cca 0x220c6c05102a2)) (q (w 0x37425e815b1492 0x5722b0c08f01ae 0x19e42eb85cd09fe 0xcac56987170f8e) (w 0x2a4c2b088db105a 0x1a2c2ba850f031a 0x14426b8151134e 0x6360a4808f02c6))) (q (q (w 0xe8226bc12916a9 0x157c40e418d831a 0x157c4474561903e 0x26340c645df913e) (w 0x2440ae465b80a2 0x13ec27f8009183e 0x10342058373078a 0x544028808f018e)) (q (w 0x572048c65b031a 0x33c404846f39896 0x20b419586fb0c8e 0x634287853311b6) (w 0x23c0b38e3f02c6 0x197c0a880c70292 0x5461cb89108123 0x1441aa80910aea)))) (q (q (q (w 0x2332048c149031a 0xdc420646fb926a 0x244335818d00a2 0x216a028c65b018e) (w 0x246063885d0abe 0x636401855f1009 0x219440c89c110b1 0x2dc527886e8cb7)) (q (w 0x24604888a10abe 0x26722afc5d90b89 0x173c30d81c30416 0x24d445147178c3e) (w 0x217640f889b113a 0x126a487cd8300a1 0x23a24dc0510822 0x1eac23049119ba2))) (q (q (w 0xd1c35487150e8e 0x2b405a810101fe 0x9d452786d1062e 0x130205acc810d16) (w 0x10e446940ff88d2 0x1440a4867d08c3 0x236c24d88cc8da3 0x38fc36887f712a7)) (q (w 0x52433e843b018e 0x254a368c0ef00a2 0x254e06380ef1c7e 0x1f6c4078a1d0699) (w 0x2054403880d0ffe 0x31c0b181670ff6 0x19f421d8439011e 0x1421a6c0510292))))) (q (q (q (q (w 0x2d24afc1490f2a 0x40468440b58af2 0x58c453882510ee 0x21fa4cec149011e) (w 0x235c466882d016a 0x26740a4808f02c6 0xd3205ac0c710d6 0x23c42e3434d8da2)) (q (w 0x316c64184ed04d2 0x13b62bc878b0f56 0x215c1888d0b02b9 0x13b438a82e5068e) (w 0x124405a8b3712fa 0x15cc345813708fa 0x2af432380c71c7e 0x23442168571069a))) (q (q (w 0x10ec3f988c90cc2 0x203c33288c11156 0x19f421c808f02ce 0x1c52368c0510292) (w 0x235c4be884d09da 0x233445787f7118a 0x1994330843b016a 0x31c04781671c7e)) (q (w 0x2cdc23e86d10c8e 0xd3455e81370922 0x15cc21684390ae2 0x204c33e814900a2) (w 0x22840a4808f02ce 0xcac3fd40b59902 0x1c74426834905b2 0x1044345894b0f52)))) (q (q (q (w 0x30621a6c25100a2 0x58c04744ed83d2 0x29ac46946d18292 0x5242b88b0308ca) (w 0x1fda3c5c0b500a2 0x31c4d188cd069a 0x23c0b4816702c6 0xc3a1a6c6050292)) (q (w 0x1eae5d387a9967e 0xf9423883cd0092 0xd3409585090a0e 0x23c06381490ae2) (w 0xd363c580b500a2 0xd323c5c3e50799 0x17ea1a6c8db0cc2 0x2c0c237846516de))) (q (q (w 0x1440a4834d0a66 0x1e440a4434d816a 0x3b3450f45fb80a2 0xd645088465166e) (w 0x524219842d011e 0x2d41a685fb00a2 0x524230834d8742 0x287424d446180a2)) (q (w 0x2334063886b08c2 0x5241a6843b0fee 0x23c0a4816700a2 0x1fe44a984608937) (w 0xd3402881490876 0x59c24d88150936 0x21aa230c08f0292 0x3dc0958e3f134a)))))))))) (q (q (q (q (w 0x124461c816302ce 0x118455e813712be 0xd3421684390866 0x23c0638149121e) (w 0xe8205ac0b500a2 0x1c1417a434d8cc2 0x234c12882750c22 0x10445d887f711ae)) (q (w 0x23c0b480b500a2 0x26d438a89030292 0x1a2c18c83470e32 0xe8454980c71c7e) (w 0x1dd43fa4461869a 0x215c4358a431a12 0xd6c1c1801f0472 0x56c51084c10392))) (q (q (w 0x29ac232850701ee 0x240c33284610886 0x1a2c18c83470e2a 0xd341d0890f0cfa) (w 0x23c0b480c71c7e 0x21fc0a480510ae6 0x22230c81311b6 0x31c59f830f03de)) (q (w 0x12f44bc449b816a 0x23c0958507011e 0x118433e890f0742 0x2b542358ae48743) (w 0x2d433088a11902 0x1440a483a10866 0x1844636886688c3 0x175c1a58719136a)))) (q (q (q (w 0x1efc60c85d10fc2 0x3dc09c8045078e 0x10e405a84110d16 0x320445080510876) (w 0x5240478163018e 0x1f8405484068bf7 0x10e405a8ecf02ba 0x38fc02883a10876)) (q (w 0x240638149011e 0x38fc23083a10bf6 0x60c4dd4407818e 0x127c20286590b9a) (w 0x56c04580970982 0x228421c80b50272 0x23c0b185711902 0x17ee0a480510ae6))) (q (q (w 0x23c65f854f080d 0x17ea203cc811142 0x2d41d084070c7a 0x1994549835908c2) (w 0x5241d08433085a 0x101e64088a100a2 0x3074004837d0eed 0x2c542c18a231d9a)) (q (w 0x23c23084070786 0x10cc21c842d016a 0x101e02881490742 0x3fa230cc81140d) (w 0x28ea07fc08f01ae 0x2fdc1eb1aee 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,569518311280645882739799367774),(31,774704908217745549),(37,72544035503384064554704990),(39,1499250),(40,1704031),(56,8671005662968670707846),(71,1294431),(72,64685132245673788167135257),(74,103366643761299),(79,68010120971495980710117514),(80,527418073891008798754985894024),(81,111829881547431942942285874),(90,1917023),(99,1499231),(105,8929210537655454359691),(108,38689795628729638958096413),(113,1139514622124392616),(115,963870386419859607),(117,13577312604388663763017),(127,7969961830873688072287),(134,17530531315172179787726854),(135,27202970889757340920266758),(137,71031291808897980798419078),(152,837756402579759239),(154,981886983952629915),(155,123709286916303),(161,47189460052425859839010432891090083866),(164,1835103),(165,121508719665298),(168,119311240388809),(189,111234457636801836506128429),(190,222104838832168),(197,599235522459457767130218496095),(198,963883580156272664),(201,10847144907794660253719),(202,6125540256393235927987932551790632),(211,313095504809186275352397210782344267563143),(212,1035937327380496551),(217,108816532138533191454097478),(236,17531121683048928624328710),(242,9334894775043940892811),(248,76473450479738993033724076),(258,87421711769734),(269,130302598029450),(297,33851841631294956146851856),(298,102816082665617),(309,11585118260682304167978),(317,73148683042801838890270855),(318,9335137995265295384776),(319,34456525915544701768908806),(325,132503433502889),(334,436900844861259805),(337,102816753819818),(340,1103514962096447634),(358,842273747041992855),(367,2103172047373022330904),(369,12416630936),(370,1441222253261217809),(376,7505387856700126030729720984199195),(381,31435871654542306642878486),(398,1139531665762648237),(406,37478951172067865624117276),(418,1441220604195176496),(422,16309141599),(424,216059672625224),(438,12027736552154121953286),(444,1040450825364340943),(462,14564319433),(464,138552290771039),(469,27506161805062804009533446),(472,8634067138824709456076),(476,32039633624114613744893962),(496,1058448728716075162),(505,102816485187731),(515,138550948593759),(516,113813010128967),(531,279806186981546840196269834264),(533,33853022367048455967801360),(552,27506272503542194532073478),(553,1080965627274166416),(560,16309239903),(571,96720928460606468220772408),(577,112443752373284640605503538),(580,1441222253462552605),(589,73146985798202729792847967),(601,7896026205551489114135),(615,3283907800872843280408),(618,119311441690777),(619,1058466873409265803),(621,3579091739248066789424),(623,123709622419609),(624,9335137998014879834326),(627,76473487400253688703828142),(630,8486344547104015343750),(633,316941969902793787345656692762),(638,133055739748507),(642,40546322231644941599426053730656018587),(645,986403777450582091),(657,1837537373954220104),(664,8302030249097900458191),(668,121510733349021),(670,7896026206101379940491),(676,139103053611165),(678,1135028616763613340),(679,118208171557011),(680,139103053766684),(681,871585957584304634250622935127),(682,1585329197751697487),(683,10551974491763392094230),(684,827014676888993628745944915982),(685,12765628834750780792858),(686,12765628834200420605963),(687,13356005721448724906026),(688,963883580424708124),(689,576504186167091222),(701,7504798597241389314228625806295080),(702,117581244339748101828427814),(703,73450951463264434129682638),(716,128106460790951),(719,133056142303399),(751,1089988771393192031),(753,9335137995264959815880),(754,30830486416546749686562822),(755,33853944816841031007174696),(756,1085468127255675049),(765,9298240006267967332527),(769,9298240006267967209642),(785,8892393620597372199057),(798,129207784136843),(799,15235178663),(813,6369256027706776000641441565368346),(814,16443482301),(825,7707632599820830025495640416026696),(830,14631419999),(838,28992077918),(844,29319919527915765025341469),(845,213856219643910),(846,1035945575932575878),(847,216055242899462),(848,218254266155014),(849,213308745809960),(850,34456525915544702910005266),(851,222652312666118),(852,224851335921670),(853,224853617901608),(854,35063092006408789468790858),(855,3449143),(856,38689574254271261716135983),(857,3514655),(858,3547451),(859,2596457946921700691196017059119164),(861,3186959),(862,76473450479738993235148974),(863,3481873),(864,3514641),(865,108202698242195238399959087),(866,3514653),(867,3547421),(868,3383583),(872,1286239),(873,3547423),(874,112443752373284640605765714),(875,10537345040),(876,220455571390504),(877,5756032695184325312527),(878,162181455118376),(879,120960977199251),(880,3186987),(881,218258695880776),(882,32038452888361113923944458),(884,4722636725238720970766),(885,4722789847075960176654),(886,3547439),(887,224853617942545),(888,34456489031063754745643026),(889,806231754809622662),(891,1085497268072218825),(892,1044962122311188519),(893,14020579407059124715549),(896,3547447),(897,8633787858466026315806),(899,4722789854223926706202),(901,1103514965451964596),(903,76473450457220447221768399),(904,927827293534535741),(905,16443400371),(907,72846488553454369890590864),(910,3547457),(911,3318087),(912,3099395317538511470598),(913,222656742391880),(914,130307833077937),(915,1288077325875011610),(916,224306009833544),(918,68725987041368),(919,15052930516600733884422),(920,1103511116020621519),(923,106691282672723124969152526),(926,4722848418062922276878),(927,3514703),(929,626468388938756412872705859722),(930,3187027),(932,2810177),(934,3449175),(936,3514711),(939,13356005721448725102666),(940,2842911),(943,3514715),(945,37480131907821365445066780),(947,316940156329556390618482655263),(949,37782916796577929243353117),(950,13023977838920633810992),(951,100949254004974105169363023),(953,76171219020333936612565192),(955,129207314800838),(956,35063091988392191936053318),(957,3449191),(958,1612416766616289350),(965,1053957225595887754),(966,1360112928807854094),(968,1013431426891784399),(970,9335147004664445804751),(973,6936818045462168944774),(975,76171219020333936612573384),(977,4612194984015461744688),(978,63145348290971402350547985950191345693),(979,12618009843415447429145),(980,73146985798218124566413458),(981,599229174602649986167204954258),(982,1892438),(983,1085491220020134095),(990,1441222253462618141),(991,127008023109834),(992,4722848418613416312911),(993,8633923006042299809964),(995,3416445),(996,4722789854223926640666),(997,8486466158589753491595),(998,8855364967279077605468),(999,9298244509318241452204),(1000,27918336094),(1001,28186771550),(1002,28455207006),(1003,38689869442725882091987023),(1004,138553095626845),(1008,131953073455153),(1024,7896044219949998620695),(1047,1135026963334570077),(1060,9335137992516986142927),(1061,3416427),(1063,14020088508102268911676),(1064,32644945066126123295170586),(1065,131951059410991),(1066,986406529451417754),(1070,940910601039015845912944279638),(1076,9298217479472999424154),(1080,963870386016215063),(1086,1103514963975757970),(1130,1135039057962598461),(1134,12322934001327489499206),(1135,132505044328583),(1136,13893189833),(1137,1612398074985767010),(1138,3383655),(1139,2629919),(1140,213310893555784),(1141,1288079525166702614),(1142,10552519497145815670806),(1143,103366643605651),(1145,8264979067335235330075),(1146,3383599),(1147,1585320401054597151),(1148,28723642462),(1149,9335137990317962666160),(1150,576512431430483982),(1151,27717009502),(1152,576514084926324816),(1153,3383611),(1154,2892091),(1155,576514084926357584),(1156,5132048865247069985325532231336082),(1157,3481959),(1158,38689869460746878073749542),(1159,1810527),(1160,1253471),(1161,116562259992721),(1162,37480722275694266527842348),(1163,129205167055014),(1164,11142297321521979711530),(1165,1094478076094898346),(1166,175929444204591),(1167,2482463),(1168,13960339527),(1169,12987016787982040104977),(1170,91819892490375),(1171,1288079525166702606),(1172,1094477525801844870),(1173,118209782210714),(1174,8929210537655118815371),(1175,4612122900030594367530),(1176,1139543212648366288),(1177,968390482077540556),(1178,14020088508102268911645),(1179,1139543212648317130),(1180,3514721),(1181,2892097),(1182,106394327139756832751018001),(1183,3481935),(1184,1441222253462593561),(1185,2842939),(1186,3416379),(1187,2580767),(1188,1013426478418354380),(1190,139103322218696),(1191,1139531116141191322),(1192,3481903),(1194,118211393175703),(1195,120407194820742),(1196,968387732895318154),(1197,8265082711149895884847),(1198,2629943),(1200,3542175728703659114520),(1201,1292563883072208918),(1202,2810143),(1203,28413003779752411055472662),(1204,3383639),(1205,576522881019084847),(1206,70375052902448),(1207,38689426680315922522431502),(1208,1544761063621574670),(1209,2810191),(1210,139103053766856),(1211,1589797059895279630),(1212,120409073901718),(1213,123707273240633),(1214,102815008776326),(1215,102815008735371),(1216,1062978718233223343),(1217,1094504467595583658),(1218,986375739971551366),(1219,1139534415481421978),(1220,3416411),(1221,27506309415048039130251290),(1222,118211460325577),(1223,2744607),(1224,2951834874649078087697),(1225,16107962497),(1226,1835137),(1227,127005875364010),(1228,8929260079443331440723),(1229,138548934582331),(1231,990912328840241299),(1232,1135035759427665981),(1236,8929278060856559296542),(1237,8634085096041432768608),(1238,102816149790859),(1239,1085497268004847784),(1240,8486340030308973068315),(1241,132505715417264),(1242,3481969),(1243,1135030266030686301),(1244,1139539913106604205),(1246,127007553347719),(1247,1103514961828012178),(1249,121510599155912),(1250,596758434119240261596547211430),(1251,3449203),(1252,287236849089221411937397956634),(1253,76171219020333935068840108),(1254,120410483581133),(1255,76171219020333934464827560),(1256,8634062630277010899082),(1257,10551947485560401289245),(1258,833263249520951440),(1259,128655344123947),(1260,716157562165182554),(1261,990912328639144095),(1263,72846488503903778604712080),(1264,118208171532426),(1265,1085485721589465289),(1266,131949046661206),(1267,120407194779795),(1268,102816753819802),(1269,8633918497494601515146),(1270,7181459542),(1271,17833685210871661313736710),(1272,1918659564040838266886),(1273,32340684347767820887670790),(1274,1080963428250878096),(1275,1139543212648317098),(1276,3416435),(1277,1085497268005109960),(1278,70730241089747271422206090),(1280,835670),(1281,11142315338119445266446),(1282,576512433108410385),(1283,1990742),(1284,933974),(1285,828762947891413043),(1286,8966171583096624423118),(1287,100615985488010),(1288,123709622509772),(1289,114363102060679),(1290,1053944579131490442),(1291,4612194984014522048529),(1293,851283145454321821),(1294,10201014327),(1297,123709890977992),(1298,1139543762471190740),(1299,120410416455878),(1300,132505379938511),(1301,7505387898412236316570225952514146),(1302,11585073224686030372890),(1303,1058466323385409671),(1304,111834973357709642949214290),(1305,13208332681418425950255),(1306,932356185352691847),(1307,129204361674891),(1308,87421710966839),(1309,129205167063215),(1310,139104597278781),(1311,226507985715248),(1312,1139544862318485724),(1313,11585073225236054728730),(1314,1859767),(1315,1139531116342493384),(1318,134706416525492),(1320,7933045819780329840787),(1321,139102986346675),(1322,111834973213594453799485490),(1323,990912328639144083),(1324,1139531116678078603),(1325,9335038907826820432071),(1326,3481963),(1327,1914089222441615402),(1328,15200693639618629337136),(1329,139104060407989),(1330,15906234541),(1331,103915594293418),(1332,12685009069),(1333,132506252378321),(1334,11745444009),(1335,1035927981598785687),(1336,96218408771723),(1338,1094477526070542490),(1339,139104060407869),(1340,139104060383445),(1341,990912329109119178),(1342,8486186851289478258712),(1343,1139539913039519898),(1344,1139544861244612796),(1345,6715263390866586460175),(1346,1288077324264357913),(1347,104576031414278396255133725),(1348,37782400116582886991413262),(1349,576514084926357592),(1350,4722789871818260496410),(1351,9335137995265026924744),(1352,563003285842837578),(1353,1859799),(1354,175930249510941),(1355,9298244509318241714380),(1356,1135037413930541228),(1357,986391685037965471),(1358,9298244509318241820880),(1359,134702725243050),(1360,10551960980964509982742),(1361,12765709902292852490266),(1362,114363102093451),(1363,287236849347507371761057022026),(1364,32039412254177976394047494),(1365,1139539913509396685),(1366,1139539913509298381),(1367,576512431430516758),(1368,102815746965565),(1369,4722789864667407892497),(1370,13577312604388730871887),(1371,8929291605748087439565),(1372,4722789871266356781078),(1373,4722929486155689426973),(1374,9335151511563212128460),(1375,11437373169657520209951),(1376,1288077325875011598),(1377,68009973379528992255787142),(1378,4722789853673566847002),(1379,4722789852024635015190),(1380,76473524289237686672859340),(1381,4612194984016132948048),(1382,132506252337354),(1383,562982392235900954),(1384,15089828482505968271366),(1387,12765561280205473407007),(1388,1058466323049701515),(1389,1139544312226996437),(1390,8707921672962785788108),(1391,2170475350252355925755882562535503),(1392,1139544312227045589),(1393,995365892903387216),(1394,8670983144970466771151),(1395,132506990280809),(1396,224858516987944),(1397,100949475365906288218857546),(1398,1288072926217846801),(1399,68725785362461),(1400,436900844592824345),(1401,601701730873113600380110192774),(1402,186368428949510),(1403,981886983818403975),(1404,264944558653512676857186967592),(1405,626470506182420868841535291536),(1406,7416487435122425118868),(1407,120960976576539),(1408,9335142492817742848157),(1410,100949106390483070995275783),(1411,34759974995184208725999622),(1412,1585329197751664719),(1413,70375052902456),(1414,4746653365566915466453483746058440),(1415,940873120095320660024565923891),(1416,1139531116543705242),(1417,55497418992198156086805039802011418694),(1418,76171182131347190535807180),(1419,12618090910408166268998),(1420,4132543596656402694184),(1421,1544798451580813394),(1422,8043708236831950323793),(1423,284758853980834210783664201807),(1424,990912328102273183),(1425,1049465170840576134),(1426,68725785452592),(1427,13208337187768711700559),(1428,12765709898993713274909),(1429,1139543212648267957),(1430,1062978719844114637),(1431,13355960682703672369226),(1432,76473450484245341574242449),(1433,37480832969660159670714408),(1434,1139543762471190745),(1436,132506990485703),(1437,132506990485680),(1438,1819522973028483112),(1439,1089975025887764626),(1440,12322848430735546228806),(1441,1012735900909727103666564030482),(1442,130305953980587),(1443,1378133375638200343),(1444,4722875442960160981071),(1445,76171255918323485374070989),(1446,465561775549407417097021457150760446427167),(1447,12322934001327489499150),(1448,1630361895557636173),(1449,198465338834984),(1451,76473192009122789901680778),(1452,1139544311085883549),(1453,986391685037965469),(1454,132506990739537),(1455,73146911988722182323912850),(1456,8929066404872709161106),(1457,1139543212648243401),(1458,1950157048700657686),(1459,846779546028187787),(1460,8486466158036507517062),(1461,8929215044004330766538),(1462,990912328974688403),(1463,76473487328187847724949713),(1464,103367400792108542938767439),(1465,76171182131347189529133243),(1466,9298244509318174744777),(1467,1139543762806735053),(1468,599233709255209296722970951818),(1469,599233709292125307270466224332),(1470,626470808782878213465190285513),(1471,109412029908202684592807978),(1472,31737512876698645807292456),(1473,12618090908207934595091),(1474,1085496717980852429),(1475,8892389116998885998797),(1476,1441222257891827768),(1477,1094495670428213395),(1478,175930249535536),(1479,1139539913106481325),(1480,8929070911221921120426),(1481,18438258805648117498970122),(1482,4722888963654916227154),(1483,1139540462862180509),(1484,797232803033186448),(1485,76473266012298258220015771),(1486,9335137998015416770772),(1487,139104597278893),(1488,10551960978765486702617),(1489,130306826453197),(1490,986403230916870298),(1491,986391685037899935),(1492,1139543762806472877),(1493,623994928667413969166757707983),(1495,8929215044004330725581),(1496,778294),(1497,13208386729564038815814),(1498,569517707961641409315949715604),(1499,986399382491603098),(1500,1040445877025063113),(1501,8265136760399987286172),(1502,224857711607857),(1503,13356379571894910541866),(1504,4317051569790144544820),(1505,4317051572538923614260),(1506,9298244509318241714379),(1508,1139540462661107912),(1509,1139543212648243404),(1510,10551947485560669921311),(1511,1094477525197996179),(1512,17531416866987303042629638),(1513,1630397080533745738),(1514,1666430276136091730),(1515,127007486197895),(1517,13355924648406880313355),(1518,130306356682952),(1519,76473487395749536770457772),(1520,114363102470279),(1521,12618090910408166268950),(1522,1441220604195102737),(1523,8965964399367460831366),(1524,27808651550416138681237526),(1525,232760536037143348928926007322),(1526,28723388447),(1527,871585958027251672001020698718),(1528,104575551798932480008347677),(1529,132505044304017),(1530,1058448728715903115),(1531,819742553087066140),(1532,1842004685268148230),(1533,1711543788650594357),(1534,213308745850927),(1535,8929066404873044705419),(1536,1824007878944710662),(1537,222104838873135),(1538,193520556769360),(1539,102816485294234),(1540,1139540463198052540),(1541,1139531114798727325),(1542,1049465718582927530),(1543,1058449279075868826),(1544,1085495618804785327),(1545,132502896615594),(1546,824256598410469415),(1547,981904030141407378),(1548,1035927981598785670),(1549,109413152407687),(1550,120960977551507),(1552,1053962173465280650),(1553,71032730812578761746538634),(1554,226505905602640),(1555,1094478076094660755),(1556,1139543762403811501),(1557,109413622153383),(1558,139102986313901),(1559,9298086833846011830353),(1560,1040428282691272873),(1561,1085497266528559277),(1562,1288079523287638030),(1563,1040448076048335047),(1564,1139531116342476954),(1565,1085481323207401670),(1566,1630433364417462314),(1567,181972664418344),(1568,1139543212312354989),(1569,702640710801121296),(1570,896344759033901351275193958474),(1572,4722636731286102032410),(1573,98416425255046),(1574,120410416431258),(1575,114852675792886373519163437),(1576,18438037404183536125165574),(1577,563001634427650090),(1578,8633913996643820191879),(1579,4722614207239979999254),(1580,31131758528153741401669642),(1582,544759813427198308464242081834),(1583,708127999707209452966232834058),(1584,164380478373928),(1585,1878064824006098994),(1586,4722789847626051567654),(1587,11437499272096421175334),(1588,76171182131347188388020378),(1589,1080994218401956011),(1590,599235521425994181610438058010),(1591,963870386017198219),(1592,13892198475),(1593,1089992620221554834),(1594,9335146996416699236506),(1595,1135039612953682121),(1596,8892366589103936454790),(1597,1053963823470960778),(1598,1049465171377447046),(1599,1035947225669755014),(1600,14630510679),(1601,13651113095330943262770),(1602,129207784546474),(1603,927828394320977935),(1604,12322888959833724805134),(1605,569517103203583678677785837703),(1606,66800641758581733673123996),(1607,12617969311018801094687),(1608,8855274911783164182555),(1609,1085496717980688557),(1610,623989789920938291659305222299),(1611,23575750664013640577925126),(1612,128657693171867),(1613,164378196393990),(1614,846779545692659851),(1615,102816149790893),(1616,175928370495544),(1617,1139543762470928564),(1618,102815008759955),(1619,986399381686542483),(1620,963886882651299986),(1621,1080977169931051089),(1622,76473487157030168680571050),(1623,995415378779332754),(1624,837765749569536138),(1625,1139539913509036205),(1626,102816082665626),(1627,8264857502583775559738),(1628,1085495068646342832),(1629,1139543212648366256),(1630,12322906976431257542726),(1631,118208171556999),(1632,7600878270131204579382),(1633,8486321992267675230262),(1634,9335151511563211866284),(1635,1139513522210095274),(1636,1058470170803527855),(1637,73753441168072177142382770),(1638,8633787863964255625246),(1639,1139542662825058485),(1640,127005405601927),(1641,96768768680071),(1642,788223404620783751),(1643,96768768532615),(1644,1139540462124204220),(1645,1085496717980590253),(1646,11140472878),(1647,6510313560),(1648,9334903784441547784336),(1649,1085491220020134100),(1650,1139544862318485692),(1651,100948885029553636389298190),(1652,132505379938449),(1653,990912328639144093),(1654,13355929156955920621615),(1655,9298140884736309698590),(1656,129207314809039),(1657,131957033410728),(1658,76171219020333935337275560),(1659,7305734908138730094727),(1660,123155503587415),(1661,1080981022584717456),(1662,123159664853081),(1663,7896134288640320413774),(1664,8892344068353730928655),(1665,15637799081),(1666,1053962173465305226),(1667,100615985512595),(1669,6936818041062713122950),(1670,918845935957803149),(1671,7600878300365559554063),(1672,1085487920612253835),(1673,1139545409590984885),(1674,716156463526068362),(1675,120406858768467),(1676,13208386729564038815782),(1677,129207314800794),(1678,279807396055062014500664606760),(1679,7600761199081552486428),(1680,130305752514731),(1681,13208332681419566997542),(1682,11812593703),(1683,9298194954321929101383),(1684,8892393593657189851303),(1685,70730646931632093517660294),(1686,8486466158037581258886),(1687,515045625596097268704669745178),(1689,3874275662226906251304),(1690,8265069165717538734161),(1691,129207314800841),(1692,594282251514012639668725186704),(1693,6789226075725204021383),(1694,1058472370632253579),(1695,120410416038027),(1696,846818694760842776950768074774),(1697,1062225701984066208323351543830),(1698,13355924648408021327914),(1699,1035945026109628550),(1700,8892389113699277291697),(1702,76171219020333936411238600),(1703,1139543211641372845),(1704,13651113095330339184727),(1705,1139540463198101692),(1706,846779545692487814),(1707,1062978719843836079),(1708,842273747646120104),(1710,8929206002164486258781),(1711,7859263338288086687922),(1712,65893947393870761792094364),(1713,123709622444234),(1714,500184299868763656465291255862),(1715,990912328102273181),(1716,6899906535768945041562),(1717,132502896590993),(1719,9335142488417951441051),(1720,4722776353871411855374),(1721,846779546565165203),(1722,76473487395749536770457777),(1724,114363102224523),(1725,8486430102296889712670),(1726,11437499272096421175318),(1727,1139513522210095258),(1728,14020088509750865256508),(1730,846779546028318867),(1731,8486430115490425069607),(1732,981870484633411611),(1733,8486484121854260568154),(1734,8265123242997524987979),(1735,69518842685763405895426071),(1736,8633913996085943459883),(1737,711654509138894875),(1738,6862891406993494630427),(1739,1630433370859986986),(1740,126456051392551),(1741,1085494517682217105),(1742,233104854622302),(1744,11437373169657520111647),(1745,6125438744705404038538038238920710),(1746,1441222257086529583),(1747,1819518574713471015),(1749,118207768879242),(1751,76473487400244890865991861),(1752,1966209),(1753,1103501220080320664),(1754,1711436585126035516),(1755,7895918079570966880271),(1756,747805852612901954708832616486),(1757,1058470171944280203),(1759,1914089222441812010),(1760,102816619421843),(1761,1058466873409659027),(1762,100617126535303),(1764,604188190085763263703031169171),(1765,1751932692720738310),(1766,1085496717913841871),(1767,53330340937759),(1769,123709756661965),(1770,1751930493697449994),(1771,9335137998015349260457),(1772,86744375574962615928217629),(1774,1013430876934668495),(1775,34759827421229969580310534),(1777,38689869402176441069002778),(1778,11812593707),(1779,4722803383716654219293),(1780,563012082136997935),(1781,108816532138533191453835302),(1782,17833574498879822037737478),(1784,1823983689688825871),(1785,11142099159290017587238),(1786,1139544311153205436),(1787,1053939631262097546),(1788,1139543212648169648),(1790,1085495068646301872),(1791,8670987648569691422859),(1792,129206173704365),(1793,11585037196439035723823),(1795,100617126535337),(1796,100948774286038799349047313),(1797,1085497268072161425),(1798,13429788193594314154028),(1799,1085494517279621265),(1800,38689869460746878073782314),(1801,35365286554300854936633396),(1802,123323641973908741550309414),(1803,1918682085888138297359),(1804,1085495617529675945),(1805,11142189231282564972561),(1806,9298140897930449190966),(1807,623994626214584604382704558251),(1808,106393072833234457305268316),(1809,9298001285247925452954),(1811,8043744286519219970071),(1812,11812519982),(1813,3288653839),(1814,1441222253194059793),(1815,108202661326189092844003375),(1816,1747427995192492072),(1817,138548934877277),(1818,8634085101539662078048),(1820,131947905556497),(1823,12215058489),(1824,8486484108109022879815),(1825,100617059377297),(1826,62128715694127),(1828,8855085735302731653135),(1829,1139514622124327080),(1830,139100906021032),(1831,132503232192657),(1832,38689205319406831834226713),(1834,9664077871),(1835,1441231054186184751),(1836,1062978719373934731),(1837,9298140877039728304144),(1838,8265136755452319170704),(1839,200662080110598),(1840,1837521980522823709),(1841,1842005785652297757),(1842,316941969976585272188394233887),(1843,225330477396380492665574211590),(1844,1932094270001618958),(1845,4722803383716654194714),(1846,981871590655615111),(1847,96723363809133164656787503),(1848,76472638732920062094139546),(1849,4612122918723365871656),(1850,134702188298408),(1851,6863008500583537827867),(1852,1139543212647948381),(1855,842259452384067718),(1856,102814874558598),(1858,9298240005716868702286),(1859,1842003587367272488),(1860,1139540462795194525),(1862,9298244509318241558704),(1864,104576031436796394391986205),(1865,100953792367916138141245487),(1866,98967926169768),(1867,128105185681579),(1868,7018293135022669957784852675117087),(1869,108203104088588605979025455),(1870,128655343083563),(1871,83568722436119),(1872,113259362132049),(1873,6862837345655286128655),(1874,86441664482177448642060313),(1875,9298140900131283918875),(1876,9298122867041077305433),(1877,264947581558443103175456276494),(1878,71032730817082911062605962),(1879,1499222),(1880,1058470170803527819),(1881,76171219020334484220641449),(1884,86446239585475346231975958),(1885,842273747645841542),(1886,76169927396920719559073873),(1887,7895909108658951888924),(1888,113259361722383),(1889,119853277749277),(1890,11584825526706189361181),(1891,11585118260681968443421),(1892,76472306623941944652587035),(1893,1360149213027319846),(1894,990912328437588107),(1895,9298240006266692165771),(1897,6936818045460759527558),(1899,1139531116342124698),(1900,76471457997153916479946886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x215c33280c71b31 0x2d42038a930bf6 0x52402883a10872 0x5fc0d380088cb3) (w 0x31a4301812302b6 0x23d432c82270392 0x215c3f0834b0e2a 0x2dcc71f83c70bf6)) (q (w 0x31c3458a930cca 0x52421c843b085a 0x101c05a83a100a2 0x69e64088a1011e) (w 0x69c09583c31749 0x5241d08433080e 0x59c05a8051011e 0x2b720d3c08f0292))) (q (q (w 0xfbc2e643a18bda 0x56c25e8506880f 0x69c0a48533011e 0x1c2c620833c885b) (w 0x290459585ed09ce 0x1f92301c0b5034e 0x72412888d7145a 0x240c4da85d50c22)) (q (w 0x11dc38a87190a02 0x104434580f718da 0x180c0b480b500a2 0x524299808f02c6) (w 0x175c260815d034e 0x2ec42258a25072a 0x1445b7860319f6 0x2aac332816902c6)))) (q (q (q (w 0x31c0478e3f1526 0x69c05a8533085a 0xe5633e834d0292 0x11c451285c90f55) (w 0x4ac284850708ca 0x2d404780c7072a 0x69c0a4867d0a66 0x29040c54395869a)) (q (w 0x19f429980b510fa 0x141c36f81a70292 0x5a42b080910256 0x19f4299808f02c6) (w 0x6342ef81a70292 0x23c0b3834d072a 0x28b446b40918292 0x11dc38a890310fe))) (q (q (w 0x24421d843918da 0x524047816300a2 0x3fc20285d50392 0x2a4c07b863d0272) (w 0x38fc0478163026e 0x11845b78bb1018e 0x244404880b500a2 0x4e60a481a7121e)) (q (w 0x10141e380ff0011 0x11845b78091026e 0x5240d38051016a 0x2554048418b921e) (w 0x4e465f818b02ba 0x2e6c0d34139811e 0x1844469418b816a 0x26d40c28a6d0fc2))))) (q (q (q (q (w 0xc4419883470e32 0x101426084910d0a 0x10e4208868b0baa 0x31c71f81370876) (w 0x56c5c7891116de 0x62c2eb808f00a2 0x52404881a71526 0x17244ac40c7816a)) (q (w 0x18f4091818b018e 0x24405a8a93011e 0x126c20280fe818f 0x2a4c028830d0baa) (w 0x23c0488cbf016a 0x7bc2a7800881ff 0x4e40638cbf01fe 0x1440478b6f026e))) (q (q (w 0x2d448784610122 0x32044508149034e 0x99c11b827a818f 0x1ddc0c08009003e) (w 0x1cc42358a81067a 0x26e4766812b026e 0x1b4460e85090a06 0x10ec06383c30a66)) (q (w 0x2d40d380910872 0x1460a4808f00a2 0x233c449855b1161 0x24634788d2811f) (w 0x20e441a87c1107d 0x14408584f4816b 0x3fe03087f8818f 0x15aa09cc0511649)))) (q (q (q (w 0x14420e80630e6e 0x30bc70487f88293 0x1baa0c5c0511126 0x21020c6c051031e) (w 0x14457141a7999a 0xd36028890684f7 0x22aa1cace35116d 0x2a2a216c8850836)) (q (w 0xebc3ab444b80a2 0x11de02888fe88c3 0x54a24dc25d046d 0x383a2b0c05112c6) (w 0x17b459d45df84ba 0x19661a98bba8c07 0x15a233ece3f0695 0x1444b6456980a2))) (q (q (w 0x1b4634988da8d17 0x224a375c0511615 0x14472247058e22 0x21ac07e8ba08e23) (w 0x144409882d108a 0x1fbc0c787e28e6f 0xa140ef81848eeb 0x1f960bf8eb28f57)) (q (w 0xc2a426cb6717cd 0x3aaa3d5c30d0f56 0x24a44f548f180a2 0x23fe12d8cd291eb) (w 0x21365b38e7f1099 0x32fa1cac3951179 0x7a40044907822a 0x244611d8234921f)))))) (q (q (q (q (q (w 0x252e0c78d8f1079 0x219a4a9c05112d5 0x1f4a4aac8c1031e 0x24441a547d380a2) (w 0x1f3602887cc92b3 0x27ea4afc0511519 0x54a4b1c5ed19b2 0x1440ab415380a2)) (q (w 0x12ae02884aa82af 0x5522b6c0510ad9 0x1440ac415580a2 0x248e028892282b3) (w 0x13d227bc05109ed 0x14427844f580a2 0x15ae028856a89e3 0x12c2257c051095d))) (q (q (w 0x14425644b180a2 0x13e602884f8895b 0x10021ffc05107fd 0x1441fe440180a2) (w 0x100e028840287fb 0x2bba47ec05111f9 0x14435b496b80a2 0x136e02884da8d6f)) (q (w 0x2a824b6c0511511 0x144563499d80a2 0x1a36028868c9347 0x23e23e8c0510fa1) (w 0x1443ea48f980a2 0x26960288aa68fab 0x2b124d3c0511685 0x14455749b980a2)))) (q (q (q (w 0x1e9602887a49377 0x2d024e0c0511609 0x1443b549dd80a2 0x27fe0288b128ed7) (w 0x314a480c0511201 0x1445f84a1980a2 0x28860288aca943f 0x2e52486c0511219)) (q (w 0x1445784a2d80a2 0x1a6602886989493 0x2faa383c0510e0d 0x1446ce4a4b80a2) (w 0x1ac602886b0949f 0x37a23d1c0510f45 0x1446f34a7380a2 0x2a2e0288e109513))) (q (q (w 0x3992546c05118c9 0x1444b74aa180a2 0x2a9e0288e6a92df 0x2aca3e4c0510f91) (w 0x1447104aaf80a2 0xa76028829c9567 0x378a562c0511ca1 0x1446734ac780a2)) (q (w 0x2b4e0288eb89597 0x2fba56ac0511d49 0x14455d4ae380a2 0x28160288a049577) (w 0x2d22025c0510095 0x1444b34aef80a2 0x2ae60288ab892cf 0x206cc05101b1))))) (q (q (q (q (w 0x39a447c400180a2 0x2bc63af88f880a3 0x105402c805d08a1 0xd8c1d7876f0806) (w 0x102c1f48b0c80bb 0x259a20ac4390c3e 0x8d442b44518166 0x12ba581c06312cf)) (q (w 0x12cc4184b058ea2 0x25c425744b390e2 0x3222438c0b7031e 0x259425849719c56) (w 0x2c2e1b184b092cb 0x15661d785591135 0x2c4e0a988eb1b29 0x55a592cdb70fd1))) (q (q (w 0x17c0ab4b3780c2 0x132c26687289683 0x122447381548997 0xf14004448981f6) (w 0x15ac1f18610899b 0x108621087690f42 0x239e20985130ad5 0x5525a1c98f0801)) (q (w 0x2ac3544b4981f6 0x2d9e0908d6896ab 0x120624080870e41 0x31425b7c1b1044d) (w 0x1fc01d80130362 0x55c0aa822b0452 0x4e14d86d30dda 0x34ca5b9c5f91865)))) (q (q (q (w 0x2dbc0ca4b958376 0xd2c0098348832b 0x1b4c34640138e3a 0x2e6e0938bf496df) (w 0x1f421f7c3ef0ba1 0x1c743464ba18f8e 0x298623b8a60974b 0x1a2a017c3a5005d)) (q (w 0x74c4dc4bad8476 0x2eee188868a9763 0x3625e3c32b1b49 0x68448b40d98d2a) (w 0xb9e4f482e697b3 0x37f25f3c1a10471 0x274220ac4150b66 0x6125f5c12d0126))) (q (q (w 0x2fbe0f48a6d196a 0x31a25f8cd59061d 0x257a2f8c5cf0be2 0x16c413e4bf588b2) (w 0xd4c1ab843f170e 0x307670c8b9c970f 0x1a1260fc45909f1 0x15e446642ab8556)) (q (w 0x311e12d88569867 0x2b7a3acc75909f1 0x397c2f54adf8af2 0x314e16c82c298a3) (w 0x55262dc3e70795 0x304a632c7410da6 0x762609c18503c6 0x2d0c59b4c6998b2))))))) (q (q (q (q (q (q (w 0x10c10d4b4380c2 0x1ea021c40b00f6 0x26344a64c6d84ba 0x10e438787af131b) (w 0x1b4433289951b62 0x2ce659c840c9903 0x265421c87af129a 0x2312666c6d11b62)) (q (w 0x2cbe46688d7165e 0x1164673c64511ad 0x3d44094cfb889e 0xb4c04e80f10152) (w 0x1d341a181410962 0x1d843ad871d0d8e 0x20b418b8101143e 0xd6c45785450a1e))) (q (q (w 0xe646fe823b0736 0x1ebc4a68533081a 0x36c44ca84390da2 0x25ec422409d9142) (w 0x1acc38a89d30686 0xbdc435870d1206 0x235c18b81010cc6 0x116467d8269105a)) (q (w 0x22bc2a288a1013a 0x37f411d83710b02 0x2534299840d0732 0x265421c86d10f5e) (w 0x2a94099409d9b62 0x10e4186809512fa 0x27443f8db1132a 0x19fc33d85451902)))) (q (q (q (w 0x33342f6840d06e6 0x1b443d7894d0a66 0x3c66d889950872 0x17b40788d791a09) (w 0x1ebc299894d199a 0x1b444ca8db10872 0x35e41e7840a81e3 0x1b442a085431292)) (q (w 0xdc60018d2c8283 0xdc40fa439b83ee 0x1b1e1518b9086e3 0x252611d82350fc1) (w 0x1032666c39d01e1 0x34b64ca8d098872 0x2442b801f1429 0x267c4ed887f10a2))) (q (q (w 0x233426f814502e6 0x29e42eb848d132a 0x1b4424b86850622 0x8e442b499f81ee) (w 0x30e44cf8d2c9a63 0x3c44ba8359091a 0xef41d486d1199a 0x267e6d883c3078a)) (q (w 0x34b66d88acd1329 0x1d241a1499f933e 0xefc5e58db08e93 0x34ce69680f10da2) (w 0x10e469985e31619 0x320436889951b62 0x178e696899f199a 0x21146a5c1631059))))) (q (q (q (q (w 0x1ea26adc1010216 0x1ea636886850cce 0x21fc22c8d5b1315 0x262e31287a91142) (w 0x262c6b4c65f11ad 0x11c21c840d06b6 0x36c445780070092 0x125c24a8d33079e)) (q (w 0x3c42618c8106ae 0x178c69683a9133e 0x2bec368498b932a 0x298c0c2499f9b62) (w 0x186c2d8899f04ae 0x137c4e183e90c3e 0x1b446d884e30872 0x34b466680f11902))) (q (q (w 0x3c64c589950bc6 0xd4c1ab837909c5 0x178e37b8bc886f3 0x215a4c5c15106b1) (w 0x86c1d4885118da 0x21462eb8d110a06 0x10341ad84511025 0xcc4450887f1d92)) (q (w 0xd5424b848d0d0a 0x178c2fc81851316 0x21146cd83791422 0x15d426186d11b62) (w 0x3c40b8816f02d2 0x21440c0802e86f3 0x5a443f833d0262 0x17e4078817102de)))) (q (q (q (w 0x1a1418888cd14f2 0xf3c61c80f7092e 0xde43878d630f96 0x12341aa83571796) (w 0xbe6d886d10aea 0x61401282610085 0xbc52b83310012 0x2f2c34285f9079e)) (q (w 0x125c2468a790f96 0x3c40b7835506ae 0x36c4368870f1ac6 0x138a017c3790aea) (w 0x36c4387802f02a2 0x3c40b885750da2 0x64206402f86f2 0xbe017899482a3))) (q (q (w 0x3c421e843b1325 0x19ec04e887e86f3 0x2ce42f6840d06de 0xbc4ca894d073a) (w 0x102c64686d106f2 0x2ce42f6867f0282 0x14cc078894d02d2 0xde401789950a8a)) (q (w 0x3142017cdb10da2 0x24b204ec1d7039e 0x2242078c1f50092 0x29146654141805e) (w 0x15cc4ca436f8c8a 0x204c05b886a86f3 0x21ac71f82c0873b 0x12bc3a9870108a3)))))) (q (q (q (q (q (w 0x198c4628363073a 0x130c1b782690cbe 0x50426e848d092e 0x228436883571796) (w 0xe022b9c99509a6 0x6f43d485a3000a 0x23140e485b10c42 0xcc458f85c5030a)) (q (w 0x2cd434285d70bf2 0x13e407b8d5b10fe 0x1d3c3a58a5d1312 0xde424b83550986) (w 0x16144668141075e 0x22842b988d708b2 0x2f2c1d888af09a6 0xbc24a8357091a))) (q (q (w 0xe721c0c9950da2 0x231426e8be30cce 0x22840a0838116e2 0x15cc46b84c309a6) (w 0x12345e583b1115e 0x2654368802f092a 0x14cc5bd414186ae 0x2cd428784f08703)) (q (w 0x11643a585d71312 0x22bc1d78b71163e 0x284446288a10702 0x22444ca84c30da2) (w 0x2dda24ac8cd005e 0xb0c43544d38a86 0xe745f187530e02 0x22bc33381871c7e)))) (q (q (q (w 0xe5c45083810b46 0x284426f85850746 0x134c5e5849506b2 0x504261802f0da2) (w 0x39521c0c99511ae 0x161c13e449582d2 0xe8c1bc81410da2 0x16c45b9818489bb)) (q (w 0x298c1bc84dd118a 0xde430d86d10d0e 0x15ce1b1887089bb 0x15cc2f1c65f1189) (w 0x21ac01788910986 0x26541c08a111142 0x1b40b488448ae7 0x1c3e01788911d82))) (q (q (w 0xd642b9823b1365 0x1c3c26f88130282 0x13742fb8663132a 0x15ce42b83810da2) (w 0x12aa387c71d0685 0x198c1b18e3f0e92 0xc44227865f118a 0x194c529868506de)) (q (w 0x26cc11d825b030a 0x137c1ac88a10ae6 0x13742fc85f71422 0x224436881410986) (w 0xe064ca8381005e 0x16c434382130309 0x17b44988df91656 0xde41c08b6304fa))))) (q (q (q (q (w 0x33ea0a0c6d10282 0x12bc5f4875316ca 0x198c4358e3f073a 0x50213ec8a1115e) (w 0x5066d889950ade 0x12c21bccb1b0955 0x245c42b438192e6 0x137e28f872089bb)) (q (w 0xffc1af80590e41 0x15d420889c107fa 0x1d7c2ad850f0a3e 0xb0a02cc3af0e7e) (w 0x9d4136803318d2 0x33c22880091c7e 0x130405480d701ba 0x113c0a0835b06ce))) (q (q (w 0x2534531445190d6 0x310412d8443030a 0x169442b861d0c36 0x11442c8858b1b32) (w 0x171c2e085d70402 0x1643c986ff0efe 0xebc4f6882d0fee 0x58c0b483a1119a)) (q (w 0x2a4c4ca84d3118a 0xbc36886690cca 0x18942728db10282 0x16622f845508b2) (w 0x17341d083e50e2d 0x114601786d10bda 0x16622c80591141 0x29742e381c916c1)))) (q (q (q (w 0x215c0c782c30dfa 0x35c06e800917fe 0x15e40ae886b0152 0x38fc4628451119a) (w 0x59c33486651526 0x22840b48d5b10fe 0x18942728db1132a 0x164277845181ee)) (q (w 0x1c3c3c0405988b2 0xa9467d85770b16 0x61432986830622 0x8ec17d88571882) (w 0x38fc1ce85a50b66 0x198c30d861f10d6 0x1bdc45088c506c6 0x29ac671894d0cc2))) (q (q (w 0x5040b388d715c2 0x36c402c89950da2 0x23452980a485f7 0x1504328849f06de) (w 0x1fdc49f805c811b 0x129471f82c10dfa 0x160413e866310d6 0x23341d784e50b0e)) (q (w 0x36c40a08ce30a1e 0x12841b78269132a 0x19ec0b485e3089e 0x2341ac838719c6) (w 0x58c0b385ed0942 0x17dc0a0899511ae 0x113c02c86d105f6 0xd8c2f1405d9b62)))))))) (q (q (q (q (q (q (q (w 0x281c02c88d700ba 0x26ba02cc05911ae 0x30b44fb8cbb0b26 0x302419e820d02fe) (w 0xf941d885ed1656 0x140c4ed8ce30aea 0x265445781630a66 0x1760a0802f0da2)) (q (w 0x2362fb85ed0761 0x36c4227805900b9 0x2961d789a480b3 0x19a443f827510d5) (w 0x2b7c0c288a10662 0x186c5b985a50b66 0x170431885d70d06 0x29743688db10af2))) (q (q (w 0x13c43ad89c70eba 0x1be213ec059075e 0xe7425882c306b6 0x199c17dc86b1c7e) (w 0x23142d786651142 0x1d6c380874d04fa 0x16141d784f10ec2 0x25342b88b7d119a)) (q (w 0x59c02c802f0a1e 0x18944ca86d11b62 0x1d3417d427d915e 0x2c0c3fb42fb8d5e) (w 0x1cec2e283ff0392 0x16433382fb0f1e 0xdbe4ca816702d2 0x4322b7c3af0f5a)))) (q (q (q (w 0xd7c01a8d5b09be 0x13e4278808506ce 0x1d7c31883fd07fe 0x1e3c3c989c70e7e) (w 0x15bc46285790b82 0x23342c285d7075e 0x104430a861708fa 0x15d46718a410d02)) (q (w 0x265402c814d04fa 0x189436881411b62 0x114427c410d915e 0x24fc3af84110ede) (w 0x143c3d887b30aea 0xebc2bc80a50c56 0x161c2c183a1119a 0x134c02c8141005e))) (q (q (w 0x1b446d889950c4a 0x2960868647115e 0x1fdc42b806307fd 0x187417d825b0e76) (w 0x199c19a81850b62 0x1642288d5b10fe 0x1b446d8816702d2 0xebc3128585132a)) (q (w 0xbec450427d919a 0xcd40c286650b62 0x1d6c43f86d10cce 0xc4413e84f91392) (w 0x191c0b3805919b2 0x294462866710d6 0x23341d786250b0a 0x195c2218411115e))))) (q (q (q (q (w 0x4344ca8db114d6 0x185c1b7427d8da2 0x231413e85d70c2a 0xebc3128585014a) (w 0x36c420888af119a 0x9f605288c50f5a 0x15d433d86f71299 0x215c70d87f686bf)) (q (w 0x17444c0823b0392 0x2e6c0c283cb1bae 0xb0443f8269171e 0x1994450839d1afa) (w 0x18ac3da86ed0e02 0x195c2f683a10aee 0xd7c2b88a6b04fa 0x2314333886b1c7e))) (q (q (w 0x5a402c802f014a 0x1894269814102ce 0x191c3688db1132a 0x1e140d940a5821a) (w 0xeb43d883511216 0xde4356862b0726 0x4362bc83630ef2 0x61c0e482251a61)) (q (w 0x297464485910b86 0x9f61b1893f1216 0x3cc3dd86ef0685 0xa6440987f70daa) (w 0x1ec425884ab0c62 0x43413e87190e9e 0x181433683630af2 0x36c40b3816900b2)))) (q (q (q (w 0x21fa086c9950da2 0x142459080f71486 0x21ac17d83a90e12 0x434462866706de) (w 0x16142eb86150c2e 0x1a044508311119a 0x12442328a811482 0x15d4671841108fa)) (q (w 0x294272853300ba 0x36c40b380590c4a 0x1764ca86d10282 0xd8c1c040a59ad2) (w 0x198c450876f073a 0x10445068661115e 0x164017857519c6 0x26540a08db102ce))) (q (q (w 0x2334462805d11ae 0x198c1ce410d814a 0x22841b18be904fb 0x14cc4578661075e) (w 0x164466810d0a1e 0x235c4ca86d102ce 0x43605288c500ba 0x1dfc3a8827d0961)) (q (w 0x15dc45083630b16 0x150c2d283a10cc2 0x2b846718b9d0a66 0x294462810d0bda) (w 0x164017805d11ae 0x1b440a08db102ce 0xebc4574059932a 0x212c1d88b2f00bb)))))) (q (q (q (q (q (w 0x12442eb86150b46 0x1a14343835b0d96 0x1fdc19b8b43166e 0x338c208844702e6) (w 0x164422802f0aea 0x36c44ca84d30282 0x2962c288cd0da2 0x22bc4168dd90e6d)) (q (w 0x29428785330a8a 0xb0c0c386d1119a 0x265446b8d7d10fe 0x21ac40980b11c7e) (w 0x2df2052c059108a 0x436299894d0ae2 0x15d4343844719c1 0x21fc05285ed021a))) (q (q (w 0x265401788d71afa 0x204c05886d10282 0x21ac71f8059108a 0x22ba052c6611b62) (w 0x5bc2ba87370a66 0x265459b87f7088e 0x2c436881411b62 0x164422886b1026)) (q (w 0x29605286ff0d66 0xebc4668a930741 0x30d4367893f07fe 0x184368802f115e) (w 0x10fc2088059108a 0x26546d881410aea 0xffc4c78aec84fb 0x140c61c83a901ee)))) (q (q (q (w 0x1044221827d08ca 0x5b4416857519c6 0x36c40b887f700c2 0x21144ca86d10282) (w 0x23c4466427d80b2 0x22bc3308b7d01fa 0x143c299894d0ae2 0x1fdc416806104fa)) (q (w 0x2114017816d02e2 0x1b446d8899500b2 0xa6607e882c84fb 0x29613e86690149) (w 0xea407b8c6507fd 0x1d5213ec5031872 0xb1426882770d3e 0x61c43580c1191e))) (q (q (w 0xffc2d183b30cce 0x1abc3a6893f118a 0xd8c1b2835d01de 0x5cc36686cf06b6) (w 0x3dc0a281551322 0x1fdc05288a10aca 0x1a14227847d088e 0x2334235858511ae)) (q (w 0x124434086151482 0x2114208844304fa 0x26542b88a6b00b2 0x23120b9cdb10da2) (w 0x28ac43585790cce 0x1b4c42589f91582 0xea41ff87410e72 0x235c46681730a12))))) (q (q (q (q (w 0x9f4248846b1482 0x2944508059108a 0x1b442b884430822 0x5ce4ca8db114d6) (w 0x9f6409816d1059 0x26540ab8c350166 0x15dc6a888d685f7 0x29041d08ae10c8e)) (q (w 0xffc1d788cd0bda 0x1b2c36789f9127e 0x29ac0b988af05f6 0xbc208843f0ae2) (w 0x36c44ca8059108a 0x5ce05288a10da2 0x16942bb8b271189 0x4345ce83a10afe))) (q (q (w 0x150c2a0802f0bda 0x22bc17d86cd0ef6 0x22840b985750a66 0x5046d88995014a) (w 0xd0e02c88450da2 0xd0c4668a871059 0x22bc17d86cb1312 0x15d428785330a8a)) (q (w 0x265402c884502e6 0x29445086d10282 0x86c0208234814b 0x187c4a683a700f6) (w 0x5bc12e85750c42 0x18442b87f7088e 0x265442280a500da 0x1646d881410da2)))) (q (q (q (w 0x16607881f28083 0xffa052c5f9172d 0x10444840f18822 0x11dc51f402f805e) (w 0x50609381e48083 0x13d20b9c05f02a9 0xbc02041f388b2 0x23f21a1c23b05f7)) (q (w 0xb4c1a14351805e 0xdbe22c84b086bf 0xabc004846d093d 0x13ec64c809a86f3) (w 0xbc208834c8703 0x111e01786ea887f 0x2c4c43944518622 0xbc1a6449f95a6))) (q (q (w 0x137e2f68cd889a3 0x2b7227ac2d3088d 0x25622b7c5cd07ca 0x26d43ea457183d6) (w 0x15fe12886108ae7 0x26ea2d7c7510961 0x2e8433a45b18182 0x1ab601788f88bc7)) (q (w 0x11644fc8a550169 0xbc41b88430fa2 0x15662ac83fe816b 0x1b447c86b302a9) (w 0x1b4663187d08d9f 0x146427c855d1ccd 0xd941ae89890a3a 0xebc3b387d10f82))))))) (q (q (q (q (q (q (w 0xfec258435d88b2 0x1a2a0acc4f902b2 0x24fc3ea4365805e 0x146621e861e87f7) (w 0x147641b8b2502a9 0x15a236aca5f0fa9 0x29743ea46ef8a2a 0x176434785e28df3)) (q (w 0x10341de8c368bc7 0xa3a347c9130816 0x10a42b546fd8132 0x1c2634b89528dff) (w 0x1a92387c0810d49 0xbc23b4737852e 0x1cee0d282388e73 0x207c451852b10b9))) (q (q (w 0x1d2618883648e83 0x1d2e1988a9f0d05 0x8da3a7c1eb13ed 0xae46f547558336) (w 0x1b561d786d48573 0x1a323adc3110dd5 0x387c11a475d805e 0xcce1998a1a8edf)) (q (w 0x1de622c83af09f1 0x1dfe42f885b10ca 0xc2233ccba10cf1 0xf9c586478195e6) (w 0xe439047858816 0x287c56b808308fe 0x554006875f154e 0x3ec4dd88f90d66)))) (q (q (q (w 0x1e3e1a6844b071e 0x27c23c9c3d5076d 0xbe401b800d039e 0x23e435989bb02aa) (w 0x1ca23d4c7d1128a 0x1eba3d8c4c5098e 0x197c53747b39422 0x168a3dac1e917fe)) (q (w 0x33ca32fc65f0b0a 0x21462d186191a06 0x2176348852b0699 0x21c660c85a10471) (w 0x1f22478c02f1201 0xd92496c101062e 0x2c1447c4953862e 0x1894335497386c6))) (q (q (w 0x18fe31f82328cd7 0x4e24c0c47313a1 0x2bc42ad498b84a2 0x19e618c8678931f) (w 0x2f7a4c8c2cb061d 0xbc3e84995999e 0x269618c8a4a933f 0x14864678521104d)) (q (w 0x20e237cc6f90b8d 0x270658b84af1c4e 0x270e5cd81ef16bd 0x20ea4e4cb591601) (w 0x19742834a078e4e 0x197631b86350616 0x283610c867f1531 0x215a50dc02f0df1))))) (q (q (q (q (w 0x27e44cf4a1f84ae 0x1ac251fc62d1457 0x17e44d746b1805e 0x9d44dc4a4b82fe) (w 0xdde1bb85a294ab 0x30c252bc9471d8d 0x25745c44a5f84b6 0x11fc231495d9afa)) (q (w 0x2e22537c4af0962 0x122c3264a79974a 0x1f1418c86790cea 0x2dbc4934a9f88ee) (w 0xc546f68154924f 0x1b4c05e82d505ae 0x1a3447e80410d16 0xc4c3514ad3805e))) (q (q (w 0x2b7e0a78dd505ee 0x26ec4d18dcb1c61 0x1a3435a89ef15be 0x7b42ea4adf805e) (w 0x1ac56f4af1878e 0xc5416b8af380ce 0x1c541a4834b15a6 0x2902569c02f08ee)) (q (w 0x10d451489750e62 0x2c061e18dfe95f7 0x24c2014c02901e9 0x3a22586cdf90386) (w 0x6f448b4b13866e 0x375a58dc1eb046a 0x7bc64e4b1f8476 0x2c9e03684029643)))) (q (q (q (w 0x37e4220851915b9 0x95c0c244418bda 0xa042f4823315bb 0x26ae4d588b2965f) (w 0x12b23edc4c90fb5 0x1f4c3a6844b1a2e 0x2d0e35487b0966f 0x34325acc36306dd)) (q (w 0x83c0fa4b5f87d6 0x150c1e74b6380f6 0xcd418e4b658a66 0xf941f7431d8a86) (w 0x150e2b9861287df 0x22a22b9c1e9165d 0x25aa5b7c8ad1906 0x2c143564b718486))) (q (q (w 0x18bc22c8b6e960b 0x2dbe3f0868a8c5f 0x124423c4b7d805e 0x235646a8348972f) (w 0x20f25ceccef1075 0x34d445b4ba180da 0x26a451f4ba59956 0x1024d4c843107a)) (q (w 0xcac3ee4a3f90a6 0x2fa611d80409793 0x1b4c48e81531081 0xe445ca4c098e3a) (w 0xe241c6860c985b 0x132405b84ae8c1b 0x318e00f8c20986f 0x3252632c3970ae9)))))) (q (q (q (q (q (w 0x31a663f838506aa 0x283c69e81ed132d 0x1dcc5664c6d81be 0x320e33483849903) (w 0x99a64ec00316d1 0x265c5b44cab8c2e 0x381c0c24b69808a 0x103c1f2840c9997)) (q (w 0x295e52b899c999b 0x1fda0d4c1a90819 0x36cc3424ccf80be 0x14ec5d74ce18cd2) (w 0x33be1818234975f 0x32e2656c1831959 0x26cc6714cfb9c32 0x14ec5bb4d0d86b2))) (q (q (w 0x14cc5088ce28a77 0x31ac65685fe9a5b 0x289e1bd8a269a67 0x34d61aa84651871) (w 0x4ac6a8c0db02b9 0x358e07a81749ab7 0x5d603d802302e9 0x215a6b6c8ef02b9)) (q (w 0xcdc5ad4d77923a 0x2b261ab8ac896b7 0x36925c4c6931711 0x1a5437f4d7d8d2e) (w 0x1bbe34886ee8dff 0x2f1a55bc3f1156d 0x1a5421046978d2e 0x2f1e0038bea8843)))) (q (q (q (w 0x26023a1c0070e85 0x2aac5a54981800e 0x2576349895c9697 0x2aea2fecd330bf9) (w 0xac41bc46918d22 0xde60938bee8563 0x1d524e0c4a11381 0x1c4e1475584b6)) (q (w 0x235601788d49387 0x1c5455dc02f0691 0x19e25f5c1570d92 0xc5b446798d26) (w 0x1a5634a8aee8d27 0x18022f8c1eb0be1 0x197432246018432 0x2bbe065815c8c8b))) (q (q (w 0x259a5b4c3e9079d 0x3045854bef8476 0xd4007827e9617 0x1c9c6d08abf0646) (w 0x1b4c38083471582 0x2f742054d338e3a 0xc7c6274bdd91c2 0x313e2328d2c863f)) (q (w 0x17fc3318669156d 0x147c28d87229a5b 0x100472088948a37 0x3fc42344018ab2) (w 0x3aa442e8ebe81ff 0xfec200451f9202 0x240475e844a8803 0x27e431789988ab3))))) (q (q (q (q (w 0x1454403462f8da2 0x15b42b584c91d52 0x1acc3564d838942 0x365652981849b1f) (w 0x15bc30f8e970c35 0x21322f7cc850bde 0x10741a6484d866e 0x9fe14a827e990b)) (q (w 0xe823c7c5170f1d 0x1a5446945ef8bde 0x210412887de9b37 0x326064809a9b3b) (w 0x266c40d832b1101 0x266e12d8adc9103 0x4b41468dc9061d 0x2b761b184aa851b))) (q (q (w 0x14362848c730a19 0x35e21dcc3d50771 0x250c17e4c738872 0x367e22c827509f2) (w 0x18726d2c02f14a9 0x36a651d82351a42 0x21462e5822f10a1 0x214411c859d0b9d)) (q (w 0x30442078da90c2e 0x10146a44851881a 0x35766ae88d89a93 0x36a643180c11079) (w 0x12b443180b71015 0xf5c4ff4dad95ba 0x36a24ffc3fd07af 0x12b42558c8f1982)))) (q (q (q (w 0x148a255c4ab1af6 0x33062b4856d082e 0xbd401d81fb0dc9 0xe3c0a146e585ee) (w 0xd642fb86868287 0x3cc2584da98a92 0x310a079c459162e 0xc6104c4380c2)) (q (w 0x169c68e88cc9b63 0x347630986110b52 0x206a6d9c3af07fd 0x362443980fd1b26) (w 0x362618b881c9037 0x30726c9c1d30f91 0x201a570c5ed15c2 0x39dc42f4c1d85b2))) (q (q (w 0x210c6bd836e9b6f 0x96c6eb436f9072 0x371e6be88d29b7b 0x39222bfc41f0afd) (w 0x1acc4da81550c22 0x1f844d488f90faa 0x199c21d823510ae 0xc74017812b0762)) (q (w 0x8542eb8b8f0c8e 0xc3407b82690bf2 0x1a1c10883090e26 0x29342ba8411066a) (w 0x230218ec183173e 0x234445588c90146 0x9143084713913a 0x271c4da87131353))))))))) (q (q (q (q (q (q (q (q (w 0x199c42b87d30faa 0x8542eb802f193e 0x2e3c108830904d2 0x104419a86870bf2) (w 0x60c5cf8a4d0aea 0x102a18ec669063a 0x25243088a4d8822 0x26d4099871302d2)) (q (w 0x1f4c3ea8c9d138e 0x9a464c802f0cd2 0x8441848095061a 0x14cc2a283350bae) (w 0x60c651831d0cce 0x328a5c7cc29066a 0x1fda5cfc3350306 0xbc3ea89b50afe))) (q (q (w 0x22aa2bfc1691122 0x15fc44e88d117ea 0x143c01781330cd2 0x15fe18680f7012a) (w 0x156c0368c35104d 0x1acc4cf8989016a 0x215c457802f11f2 0x9a4287866914ca)) (q (w 0x50418680f70612 0x2e7c2eb82110afe 0x15142998c29171e 0x2d60bf8335063a) (w 0x223c5fa86691105 0xc3407b80b5110a 0xcd40178b9f0422 0x2e3c18e85330a1e)))) (q (q (q (w 0x2d633183351752 0x22ea0a0c2ad0555 0x3982108c8911b36 0xaae2b588f7098e) (w 0x240468f85171639 0x5843fb42ad8896 0x1a8a2bfc82d063b 0xb5416b8bfd1be6)) (q (w 0xf541ef85c0911f 0x6ec0d8858c91ef 0x2e3e50e8ca0963b 0x21922a3c5471be9) (w 0x7c6d84b9f9986 0x2462614c2391832 0x14ec5e54c3583a6 0x330e54985d49943))) (q (q (w 0x16b2552caa502b9 0x1cfc2014d9b8f12 0x37e458682629b63 0x374637381dc9b93) (w 0xe862f68b2d0741 0x351401d83670e41 0x23dc1c4845f08aa 0x1f042bc855b0806)) (q (w 0x297449f83af1b66 0x115647c875f0faa 0x1c8621d843910a5 0x317a596cd29046d) (w 0x131c0848513029e 0x2c5c27c84f10962 0x16944714c5f88b2 0x116408584f891c7))))) (q (q (q (q (w 0xd7e1af82369a53 0x36ce4628a8b1199 0x103c182801d05a1 0x68411c86630a1a) (w 0x376e2ec88c69bb3 0x36ca6f0c5c51516 0x8e46d9c1c9005e 0x235c0d08bd90cce)) (q (w 0x6841af8dd90752 0x30fc1db435f8cc6 0x209261fc3d90412 0x170c2bc8195064e) (w 0x2a3401c81b1187e 0x297434686ed0452 0x1da0d8c29b0faa 0x1e4c1db87ef07b6))) (q (q (w 0x27cc39a8b1d0372 0x9a4318845d0d52 0x7242df81d50612 0x27e43ea890b0362) (w 0xc44020829b0fa2 0x17c00940778d16 0x6e642187f50363 0x2f5203bc68d00ee)) (q (w 0x7244f9830908ba 0x242c2bc8a8b163a 0xf6e3e889f90faa 0x1a341ed81b11079) (w 0x1a2c18880410536 0x16fc1ed87ee8b7f 0xa6c28e868d0372 0x1dc34583110082)))) (q (q (q (w 0x3dc090812b0a3a 0xf6c0dc407789ca 0x8a40fc8b25032a 0xc4418681c903ea) (w 0xadc020868b0536 0xbc34686ed10ae 0x1dc2868d510752 0x1b04005802f056e)) (q (w 0x215c33386ad0d66 0x1de1fa866306be 0x26ec0aa806515a1 0x10443ee87df0556) (w 0x3dc090812b0fda 0x2c2868acd0816 0x2b9c2c641958fd2 0x2a2c2e0821f0bae))) (q (q (w 0x1fbc2bc81950752 0x8ec42982430fea 0x1ab449c86b300ee 0x199c3ea8a5d1216) (w 0x198c017835f10ae 0x16fe12181b080ef 0x1a3403b87f1107e 0xd7c42b8d5b005e)) (q (w 0xc8c62c8db880ef 0x214c19386e70fde 0x1f74353837d16de 0x17c0328777032a) (w 0x1bb428e81550176 0x1a344dd86b31272 0x2c174802f0d5a 0x48407b85bd10ae)))))) (q (q (q (q (q (w 0x14120cac3c30a1a 0x34dc5ee844d0e62 0x90c4b5884715f6 0x17340ca87df102e) (w 0x48433385831696 0x1dc1e1850d0816 0x356c331835f10ae 0x25d4398868480ef)) (q (w 0x17545d58bdd0606 0x14342c1843d0b9a 0xf0c3338cf11a6e 0x242452341958cc6) (w 0x2af21afc9750cc6 0x22ea282c43d0862 0x6846bb46c19202 0x8c07a802105a6))) (q (q (w 0x234c3608cfd01a2 0x10442828497093a 0xbc346871d0876 0x65421e89751226) (w 0x10141af4497886e 0x10dc21e8195092e 0x359c719435f8862 0x3472218c02f069a)) (q (w 0x1c444d4829b0402 0x215c48e8ecb048a 0x8c01081870342 0x1c744698cfd01a2) (w 0x11dc3d0868d0dda 0x23e449c856d08fa 0x10c420288c5005e 0x104421e843b1226)))) (q (q (q (w 0x7245f344318cce 0x26ac4d485c310ae 0xe5445c88b7116a 0x10c41cac667005e) (w 0x11dc3d087d514ba 0x104421e843b005e 0xd7c1ca827b0cc6 0x11dc3ea87a114ba)) (q (w 0xbc208843d0876 0x311213dc663032a 0xd7e45b88b51356 0x34742e086070b15) (w 0x2a1440543958af2 0xe52218c83d1132 0x11dc3d08de1039a 0xe563ea8a5d1216))) (q (q (w 0x226c41f8a851019 0x227c5428810886f 0x10c421b83951086 0x3dc2ba84e308fa) (w 0x23e4359830d191a 0xe5612283a9005e 0xe52218cdf716c5 0x198c333840b1242)) (q (w 0xe5638883110536 0x2a2c059822102ad 0x230444e88c9101e 0xe5446a88d11082) (w 0x23e4359840b0752 0x199c346871d1cde 0x10c45f0802f0cc6 0x5460a8817110ae))))) (q (q (q (q (w 0x1041698d5905a1 0x284c12c823b072b 0x5440d0823704aa 0x237c6404151805e) (w 0x10dc0b78150886f 0x9ec0ca86671ab6 0x2ac4388415180ee 0x612218c8570862)) (q (w 0x10c411b825504b2 0xb9a21bc28111a6 0x27ac168823704b2 0x7c00c801d086e) (w 0x1dca173c16b081a 0x48428682e711be 0x9ec33181950cce 0x1dcc20542e780ee))) (q (q (w 0x209224bc66711be 0x2332282c8c70656 0x1f141af874107b6 0xd7e3ea8a5d08ee) (w 0x22e446c852b1269 0x14121edc8cb1056 0x1c441ed829b06be 0x8e43e2885711a6)) (q (w 0x10dc182830108ee 0xbc0a882e70f3e 0x26f433181950016 0x102c00c8373077a) (w 0xc002807704f6 0x74169801f05a2 0x328c6ba804282a3 0xc0630284310602)))) (q (q (q (w 0xd7e4fd8e4f0085 0xc0610e830111a5 0x8e411b82ff1ae9 0x27241af830110ae) (w 0x74168828102a2 0x198c1b9801f0032 0x9ec16989bd032a 0x1034001800500ee)) (q (w 0x1dc13d840b0752 0x215a0a8c003000a 0x8ec73783019b8a 0x125c34680410e3a) (w 0x9ec0a8802f05ce 0xb9e0028003032a 0x2ec0aa83231c2d 0x3024420889d1052))) (q (q (w 0xc3442b80f7123a 0x5d4029820f0472 0x104375823b0622 0xc13d81511ab6) (w 0x23e435982e7175e 0x14017868d0e3a 0x31ac589435f8cc6 0x140ca835f1816)) (q (w 0xd7e33182e7175e 0x272410d8be902e9 0xbc1af88df13f6 0x199c13d81511ab6) (w 0x5d617380050006 0x17fc46f875b19c1 0x2d40b88575166a 0x54401781750a66))))))) (q (q (q (q (q (q (w 0x2ebc002819504f6 0x6a20a8c66305ce 0x9ec0a881a1033a 0xc03b80050cce) (w 0x17241514077800a 0xf3c6498717030a 0xd4c1b984351876 0x160c03b85b90006)) (q (w 0x16dc33381c50cc6 0x10320a8c667038a 0x5d62da8373073e 0x211401785bf0fed) (w 0x6a601781958d1a 0x162c46189990c61 0x86e61988c4838b 0x226a0e2c1c511ae))) (q (q (w 0x71444c889f1766 0x84168835b04d2 0x242c4fc81a901b6 0x340c42b87d50fa2) (w 0x34142dc81bf038e 0x199c2d28663005e 0x71603b81510006 0x7145ec81a910ad)) (q (w 0x6fc0e380208353 0x6a406d88df0b72 0x228a0d4c66702ea 0x71e3f4881f16e2) (w 0x307c458896b1041 0x22b46ae84f684f7 0x1d7c3fb824304f6 0x17541d481c711f2)))) (q (q (q (w 0x3dc08a830513ee 0x160c03b802f1aa2 0x2f6442b86630cce 0x74168819505cf) (w 0x2f6442b81a9003e 0x199c0178175038a 0xbc51f415182a2 0x77c229417585a6)) (q (w 0x215c0d08239046e 0x18bc3e8417582ea 0x22bc07982de832b 0x1a2c46d829b0652) (w 0xbc47c8751056e 0x35d402088d71142 0x6040d682d105fe 0x8ec133835b003a))) (q (q (w 0x2f6411b81df1842 0xc01781a10472 0x6a60ba80770cc6 0x71c4f98c3d0d05) (w 0x354408a864708be 0xa6c41b862d0c62 0x16fc2bc8b1d0622 0x225444d8a050e22)) (q (w 0x215c00587e91132 0x1f5452e890b0d1a 0x6a43e889f90e26 0x198c03b8667005e) (w 0xf3c52689a8838b 0x1a1434183f10bae 0x35f20e3c003005e 0x1a3438e81c70622))))) (q (q (q (q (w 0x71e01784770f42 0x99e3f780a30fe1 0x20f441c80a3107d 0x6c60d8826686bf) (w 0xd7c0d885bf0fd5 0x19c446d41b1805e 0xea420584110c22 0x45407b871104f6)) (q (w 0x191c0e381b11aa2 0x1f8442b81c5032a 0x1e8447c875f0d1a 0x1f444fc871308ee) (w 0x1dc333802f0352 0x6c633188d70cc6 0x61c18481c91519 0x30820e2c02f05a2))) (q (q (w 0xb420e3c003003a 0x6c413481c718c6 0x6c60ba80770006 0x1f8442b8bbb0389) (w 0x1f843a441c5805e 0xea407b8c1e838f 0x2112133c5d5061a 0x72411487f700be)) (q (w 0xdce34686ed06bf 0x147445782670371 0x215c1b9830d01ee 0x1d7c359868d0fc2) (w 0x6c40e3802f11f2 0x198c33385830352 0x99c45041b980ee 0x354418288af11ae)))) (q (q (q (w 0x1d7c2c181c70372 0xbc33381a911f2 0x6e60d880770cc6 0x71e2e481c70611) (w 0x99e3f9805f1081 0x103c0e3835f0b9d 0x6e40e280db003a 0x1f8434686ed0362)) (q (w 0xbc0ba81a910ae 0x5d633186670b06 0x6a647c89011a85 0x1034208843919fa) (w 0xbc05480d1003a 0x6c60ba866300ee 0x211441681151aa1 0x1fdc45785bf0a2e))) (q (q (w 0x1a3420888bb069a 0x1dc01781750872 0x1fdc0b988448373 0x1acc188830d01ee) (w 0xb9c01788f90d16 0xf3c0de85c905a2 0x8541f489d504c6 0x102c310861b0476)) (q (w 0xc42b81b10372 0x5460ba815100ee 0x77c0d8c02f0729 0x8dc12d823b0472) (w 0xc610801d0342 0x5d40a88bd900ee 0x5d63f0804082a3 0x104421d8cfd0d81)))))) (q (q (q (q (q (w 0x20b20dcc151005e 0x2b1428b884502c2 0x54445088af038b 0x204c03b802f0896) (w 0x18c20e3ccfd1176 0x4146d18bd10b12 0xa6c16e80f3006a 0x1c4448e8a850026)) (q (w 0x234c4228459048a 0x228446b88af1026 0xba400582b7118a 0x1c7435687510d66) (w 0x1f444fc868d0dda 0x71c0b48077005e 0x3ce331885702a2 0x307c0b780fd0ff5))) (q (q (w 0x2b340b483a90ffa 0x201403b880702a2 0xf74288842a838f 0x2c5c480844b06c2) (w 0x1d7c0e38cfd1012 0x202c40886ad0ea2 0xbc1fa8807100a 0x181403b815100e6)) (q (w 0x17241308bf080e7 0xf3c73680431926 0x27ec00c83e902de 0x2b340b488df081a) (w 0x10e0a880770006 0x22bc45d81c50895 0x1cc0218cfd1142 0x54401781b901e6)))) (q (q (q (w 0x10e331858300ee 0x1d7c58b84c518bd 0x21145f686b30ea2 0x228446b88af1176) (w 0x5941ad83a900e7 0x198c03b840d0816 0x5c40a8843d0086 0x1ca079c1510086)) (q (w 0x9940de802106b6 0x102c1d4816501a2 0x3cc0b880770cc6 0x1ce02181510046) (w 0x102c039820b1ac1 0x1dc11d868b0622 0x5440b58165005e 0x2d7c20540738086))) (q (q (w 0x85c107830c8373 0x39b4039807b0372 0x8c0b2807702d6 0x109a011c04302a2) (w 0x1c4448e85430536 0xadc46288d3048a 0x1ce017868d0e3a 0x1cc38882091351)) (q (w 0x1e84011841111a6 0x10c07780f308ee 0x8e3338857005e 0x8dc11d82550361) (w 0xc610801d1c86 0x8c0d0891700ee 0xb84168402382a2 0x1a32021ce951ab2))))) (q (q (q (q (w 0x3a9c54240738b7e 0x354203bc815108e 0x198c148409f813e 0x546514840c81e7) (w 0x3152079c0f305a1 0xc27641b18006 0x77c12b82328373 0x182c33c41c58342)) (q (w 0x4c20e3c139069a 0x6044fa420f81b6 0x9565d68236842f 0x9964238a211081) (w 0x1fc2148c1690fed 0x263c44342e184a2 0x1db42b542e7916a 0x189c3dd8a9e869b))) (q (q (w 0x9ac2e18a19177a 0x1ad45278a5d0bb2 0xd7e18c85e30d1a 0x183a1b0c2d51711) (w 0x28641af86271c26 0x29744da826b0b86 0x122c34686b5149e 0x19e41ee83190bc6)) (q (w 0xe4457c426b8bb2 0x183c16b83dd04d6 0x293c4da83450f46 0x178c245868d0e3a) (w 0x9ae2ec86790632 0xd7c1a2cde510ad 0x244135823b048a 0xd8443f88cd0c0a)))) (q (q (q (w 0x1814048868d0e3a 0x2eb46f2409190fe 0xbc4eb887f05de 0xd7e488868a84d7) (w 0x55c0a9805b1b95 0xd864a08dec80b7 0xdce12389770dfd 0x2efa1cacb011d59)) (q (w 0x353a1edc7d514ba 0x105c39443f1866a 0x132c22589010a22 0x109e47c893911ce) (w 0x10ae11f82dd0081 0x13e2218c02f1409 0x1d7c08289bb0106 0xbc039443791f2))) (q (q (w 0x3724109868680e7 0x2ea2225c5ed1bf2 0x2a8a229cdc916e6 0x1b140a144978752) (w 0x1a4442e86eb09db 0x2c6228ec52b11f2 0x245a2b6c1bb0726 0xbc4dd45898036)) (q (w 0x16de2ce8cda8b6b 0x16fe76389471691 0x28ea2ffc41b10b9 0x2902303c68b0476) (w 0x180c26f460b91f6 0x1b0666c861e8c5f 0xbc3e447139676 0x1cc601789b88e2f)))))))) (q (q (q (q (q (q (w 0x56622d80bb02b1 0x116e20780491841 0x1baa3a0cb550995 0x2ef457485e3053e) (w 0x8dc2cc840c8eb7 0x18be3178df88b33 0x167e207859f0ba9 0x30c22ccc5990c41)) (q (w 0x16dc119476d975a 0x268a0f1c1e304ae 0xbc4dd86eb05da 0x1dce1a98a8e8b6f) (w 0x18c23c9c5330a11 0x1a6c371827108ae 0x17ac59987970f32 0x4410381b70c12))) (q (q (w 0x8b4546838d0072 0x242c34686ed1a32 0xf643e889f90faa 0x235a138c5790df2) (w 0xfec65e44578cc2 0x17ae01787c087f7 0x102304c989133d 0x1baa346c02f1c7e)) (q (w 0x1182371c02f1c7e 0x14544d244618af2 0x144428988e88f2f 0x295457f86d08a23) (w 0x184448479984ea 0x24f445d479f8fee 0x219a3e4c9930fee 0x22ba3e8c80f016e)))) (q (q (q (w 0x3a8a3eec4b108b2 0x1b6c4dd88fd01f6 0x2c440946db91fa 0x2bf400c802c8fbf) (w 0x1b0200cc4c101ea 0x235a016c3530bee 0xe640a846c18af2 0x328a2dcc5b906aa)) (q (w 0x247c0b947e18c4a 0x1fd64e3857a8fd3 0xc6e18d826f05ed 0x1302319c63311ad) (w 0x3ec41647fb8152 0x198436086f8900b 0x23140e481eb119a 0xbc1bd840f0752))) (q (q (w 0x1c5426a867c8d83 0x308428084770982 0xdec2078ccd0006 0x298446944d5805e) (w 0x13546ab85d70c2e 0x8d400d823b1526 0x103420886c10472 0x32aa26ac02f06f6)) (q (w 0x2a4c03c85cf042a 0xdec206823514da 0x191c34488da8d83 0x170431685d70ce2) (w 0x1f4c3ea89c714ba 0x15e4563802f0622 0x198443588d704ea 0x23144668c990362))))) (q (q (q (q (w 0xdec20783a901ee 0x236a330c02f10fe 0x51c34388bb0f2e 0x724690814502c6) (w 0x1b044578af70276 0x3dc43f86610eee 0x103c1d480050006 0x19a426a413b86f6)) (q (w 0xc44303413b8276 0x320a26ac02f012a 0x3064303cc211a0a 0x4b4003800509aa) (w 0x16c443544d58b0e 0x199433388a10b63 0x48c42284d5118a 0x1a9226ac02f01ee))) (q (q (w 0xb5422c8089064e 0xb14258834905ae 0x1b24357874d0e2a 0x30439385610d9a) (w 0x103c435818706b6 0x2284457882d0472 0x4bc08e80470d26 0x25f40048665108a)) (q (w 0x8ec17480f70e76 0x16c2044c02f046a 0x128464e80090046 0x476017808901ee) (w 0x160c4868cc91199 0x198c0c3835b11ae 0x11c0dc8239081e 0x22821a4c02f118a)))) (q (q (q (w 0xd24004813b023a 0xc441af40898112 0x18f4607411d805e 0x171c1d4840e8693) (w 0x15e41ad8b1d1726 0xcc1a488cd121a 0x242c52e8d730012 0x10434587d50536)) (q (w 0x61c0d088c50b06 0x8d411c89970476 0x246c46b821d05d2 0xc32020c02f023a) (w 0x1c043ae4349823a 0xc2413482c506bf 0x61c020886b023a 0x299c0c240418472))) (q (q (w 0x29b426a8095180e 0x1a8a044c3490112 0xc8c1938e2d0afa 0x1da426d871d11ca) (w 0x116425484a50ee2 0x22ec28b84f30ad6 0x10405b881302ce 0xea420880790fee)) (q (w 0x2314450886b0b7a 0x103c20688af030e 0x7c0d0882d1842 0x4ac11c873b0276) (w 0x21144be8127022a 0x3dc11a823b0112 0x8ca020c02f0692 0x4761888089975a)))))) (q (q (q (q (q (w 0x2822119c02f061a 0x6f44d643238182 0xc53a82330356 0x233439e88ae8357) (w 0x5bc41641bd805e 0xbc0cc80888467 0x6ac4948a69030a 0xc3c603830d0622)) (q (w 0xbc0d0811c8113 0xc340028089167e 0x8d20d5cd55023b 0x297423088d31336) (w 0x38fa193c02f0faa 0x2a1c3758845194a 0xcdc340882d0a1e 0x17042eb832711b6))) (q (q (w 0xa0c1438891075e 0x6ac188811d0012 0x1f5452e88f90ebe 0x23142bc862d0c8e) (w 0x1f4c4e3808911ae 0xd2601782690082 0x23341a489d1115d 0x10408e80090132)) (q (w 0x86458d81848693 0x2242c183491aae 0x6ac08e80090506 0x2c6c60985fa823b) (w 0x224446d8327119a 0x1420d5c8af0082 0x24ac0ec884500d6 0x1704450820108be)))) (q (q (q (w 0xebc0518d450c62 0x65c48b88cd0af2 0x6ac19b81e5105a 0x1f4c3ea89c714ba) (w 0x224410e82e9115e 0xc3460380330b06 0x10446b826917fe 0xbc08e8089118a)) (q (w 0x7940cb82548357 0x796017830d0622 0x866427850b0ead 0x5404181b713e1) (w 0x243468c81f90d16 0x61c0c28845155e 0x15cc14583790fee 0x192c10c88d31ad6))) (q (q (w 0x18b422781e511b6 0x271c3e28a5d0c62 0x1f4c23b87d50ef6 0x6ac6dd88cd0af2) (w 0x301c1868bff0622 0x2244134811d0066 0x160c46b8041118a 0x28b2044c02f0112)) (q (w 0x29742e087c10cde 0x47601783af0faa 0xc32044c089061d 0x222071cc0701c6) (w 0x6ae18683110eda 0x18fa0f2c02f03d6 0xc3c18681850426 0x17c40f281eb180e))))) (q (q (q (w 0x7ac60380e3030a 0x38e01781eb0356 0x235a0d5c15f1059 0x3041a841e5979e) (w 0x257c3e28b0e8433 0x95601784770e0e 0x150a145c02f0d9d 0x81c2f34327805e)) (q (w 0x56608281588693 0x6d413a82d50dc9 0xbc05489a286f3 0x11864c188d688bf) (w 0x235a237c46f11ad 0x195446b4285850a 0x12a632988d688ef 0x161226ac92911ad))) (q (q (w 0x18e446b44f38c4a 0x150e32188d68a17 0xa3a1a5c02f0695 0x189423c428f8c4a) (w 0x1586017856888f3 0x235a2b4c65111ad 0x11ac46b446788ce 0x11ee312847a88d7)) (q (w 0x235a239c47311ad 0x18ec46b45738c82 0x161601786108afb 0x19d22d8c02f0c1d) (w 0xbc2b545e7805e 0x17c601786768ad7 0x307c63511ad 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,69521278232500718107885665),(9,15975456854976208560142),(12,4381532852081048213366829793575056),(17,963884132261617799),(20,65289410679054060817121415),(22,1139543210634739888),(23,129),(31,774704908217745549),(32,113812004266154),(33,3793263735438554786575352534868118),(37,8855473083909187567713),(39,1499250),(40,576510782163099662),(44,73148646149317538956542123),(45,14352854951277132693521),(46,119853948723275),(56,8671005662968670707846),(57,3154370577),(59,708177872841491411419981119575),(68,1035930730377855130),(70,76473450488742895968469198),(71,856730678146176996341057290266),(72,1053944575775612983),(74,103366643761299),(78,2515296122368783587787465577086982),(79,557138910998603162567362822279),(80,527418073891008798754985894024),(81,111829881547431942942285874),(82,1139543211641249949),(90,1139534413333717165),(99,12765561280206010277919),(100,64987511238522682488291475),(105,8929210537655454359691),(108,508960090314203165),(113,129205167055002),(115,963870386419859607),(117,13577312604388663763017),(120,1504317179809054734),(121,56221839838157080735432850),(127,9297870661063897899023),(134,76473487400253688637006030),(135,27202970889757340920266758),(137,71031291808897980798419078),(142,37783175096033157212422223),(152,837756402579759239),(154,981886983952629915),(155,123709286916303),(156,8389091376),(157,8486470661637477195911),(160,139102986379445),(161,5760432135305891039584357900853274),(164,38689205310393034637434897),(165,121508719665298),(168,132505379922118),(169,157232243359766),(170,157232243359758),(171,157232243326990),(172,856757880895007686586643243027),(185,1288055334031802385),(186,1080959577745260600),(189,111234457636801836506128429),(190,222104838832168),(197,827020116169976890161529176111),(198,4722830383870988599310),(201,10847144907794660253719),(202,4908922549543367785345734207529010),(211,8855491084563197567006),(212,599230686903766729117231874070),(213,10671562780),(216,1053944579668435079),(217,108816532138533191454097478),(220,1035930730847658123),(222,1053962164941479950),(226,8892172917275381571719),(227,4722929494951983808571),(236,17531121683048928624328710),(241,1085496718316134573),(242,842266599142613106),(248,76473450479738993033724076),(249,12765664863547799822362),(258,87421711769734),(263,6863013039924072079495),(264,131956429406296),(267,131953543487632),(268,47832447049742),(269,128658296430691),(281,15100682268),(297,33851841631294956146851856),(298,37783175028475312430604314),(306,76171181784504590567866398),(307,8855148803294063091727),(309,128655343050779),(312,21270163236108662985882585866734747686),(317,7018337710535490869454376375025690),(318,15099723800),(319,34456525938062699905761286),(322,102816485367922),(325,43433863667738),(326,9003105611887026856083),(327,819754100241612915),(328,15100796944),(332,85768014127131),(334,53330273763357),(337,102816753819818),(340,1103514962096447634),(341,1010265462251799771552684433437),(342,65894057930196373654478936),(344,544759813944144032382082695302),(348,7302553856236453104770742550421544),(358,842273747041992855),(367,2103172047373022330904),(368,1053921485226065969),(369,12416630936),(370,1441222253261217809),(371,579423645832091459789945266202),(376,7505387856700126030729720984199195),(381,458800),(384,100617126207534),(397,11585073224685896048666),(398,10671595536),(399,114852675792886373519155245),(401,62675854024727),(403,62129386946608),(406,37478951172067865624117276),(409,103916399558813),(417,1450040),(418,11811536939),(420,33853944816841031007215656),(421,21475295280),(422,38689795660256485684412464),(424,2080555022),(430,316950433232153379682829066271),(431,311),(432,6490688003651870925968790691979270),(434,491568),(438,12027736552154121953286),(439,6937183316949163745128716521685014),(440,70730646913613844503167147),(441,34155733486820580630077454),(443,8560329705973458714759),(444,6368961373794408245402899765927982),(448,579422739617679909790434885779),(458,8670987648569691291822),(461,70730646913613845308473515),(462,100065759387671),(464,76473450479738995382894798),(469,27506161805062804009533446),(472,8634067138824709456076),(476,32039633637626512138633226),(491,55497418989722276008234279252146061382),(493,7674777850162031976490),(496,1058448728716075162),(503,129206643695786),(504,1139543211641364653),(505,102816485187731),(509,4722848418062922276934),(510,1504246261309063238),(511,1504246261309063182),(512,579425459663930066662071066638),(513,1504245711217672206),(515,1058470171273437386),(516,113813010128967),(522,4888640139939974774716667597815977),(528,1855545175393804336),(531,15053119678231719043097),(533,70371898630169),(534,8855419053355559501905),(536,3758481425),(539,576510785048797203),(543,14026547292),(544,76473450479738995181224081),(547,491576),(549,76473450479735695975235728),(552,1548344),(553,76473487400253687495770256),(554,316947410622438424082054242318),(555,1761394),(557,1053962173465280683),(559,83016886444082),(560,1062978720179241074),(563,118211795902578),(565,120410819158130),(567,120410953375858),(569,120410684416114),(571,134704470073458),(572,981901281160478835),(573,981902380672106611),(576,28110587807869520008265734),(577,112443752373284640605503538),(580,4722632221638019751950),(586,123705728835631),(587,12766061198457352970266),(589,132502896558225),(591,10552519497145680912406),(596,139104664068210),(597,846820507706706249576388157522),(598,1540279456911474710),(599,1540279456911376406),(600,1540278906820018198),(601,963870386419859479),(613,1837521980254421017),(614,986402131471908998),(615,3283907800872843280408),(616,6510313552),(617,1139543762806776013),(618,842271545871089778),(619,1058466873409265803),(621,436899747295887408),(622,129205166981166),(623,9335137998013873062076),(624,9335137998014879834326),(627,76473487400253688703828142),(630,8701381527835383251056709337325594),(632,1558296054712647754),(633,15705333875),(634,1515580),(635,1558296054712582170),(636,1558295504352788506),(638,133055739748507),(642,1135033560404377661),(645,134705409581170),(646,8929210537655118545042),(648,1747449987975569480),(652,1085497266461343889),(653,1824008982483238941),(654,38690238350568713470844954),(655,76170222544830299038818384),(656,9298212941231439978587),(657,1837537373954220104),(664,8302030249097900458191),(668,121510733349021),(669,1139543762806726861),(670,7896026206101379940491),(673,124808731189362),(675,1139544310683238557),(676,139103053611165),(678,1135028616763613340),(679,118208171557011),(680,139103053766684),(681,871585957584304634250622935127),(682,1585329197751697487),(683,10551974491763392094230),(684,76169927396920721639481432),(685,12765628834750780792858),(686,12765628834200420605963),(687,13356005721448724906026),(688,193520556802136),(689,576504186167091222),(692,139104664330354),(693,193520556802128),(694,4132543599405718667321),(695,8707921672962785812686),(696,11806974655902627397688),(697,14161436786),(701,7504798597241389314228625806295080),(702,134704335839346),(703,10670538768),(706,1657386792527724592),(708,1058448728514551943),(716,8892267506062165672111),(719,8929282591400865906855),(727,1932092074401251350),(728,1657386792527921200),(730,2080587798),(731,265743168031678486),(732,1085495618737660072),(735,4611951758295274070030),(751,1085494517279613073),(753,563013732679901244),(754,30830486416546749686562822),(755,1711436585663037500),(756,1085468127255675049),(757,481935743771099215),(759,76473450479738995181469876),(760,1711436585662906428),(765,9298240006267967332527),(766,73148867591322213893497014),(767,563012082338488349),(768,1135037413930401981),(769,1139543212648112304),(771,70730646931628243616350342),(772,347),(773,76473561187229983072297136),(774,13577380161132188737607),(775,16443400306),(785,8892393620597372199057),(791,1139543212648005808),(793,16443531378),(798,129207784136843),(802,73450582456313818746601626),(812,1008927827197239452),(813,6369256027706776000641441565368346),(814,1103515514066919578),(815,1053969871657287846),(821,126458199982195),(825,7707632599820830025495640416026696),(828,68726725247035),(830,1441251946518282288),(838,12215058480),(839,1040451924674601105),(840,68725987016733),(842,62128917250127),(843,1441220607818981405),(844,3579082725449796026397),(845,213856219643910),(846,1035945575932575878),(847,216055242899462),(848,218254266155014),(849,213308745809960),(851,222652312666118),(852,224851335921670),(853,224853617901608),(854,428),(855,3449143),(856,481918149437308975),(857,3514655),(858,3547451),(859,316950432973831408656149200956),(861,3186959),(862,76473450479738993235148974),(863,3481873),(865,108202698242195238399959087),(866,3514653),(867,8929070911222122463402),(868,3383583),(872,576524531696025650),(873,3547423),(874,4722852930459380867114),(875,10537345040),(876,220455571390504),(877,56220806644819972243841046),(878,162181455118376),(879,120960977199251),(880,3186987),(881,12215058492),(882,6368939076971017257972522568499240),(884,4722636725238720970766),(886,3547439),(887,1585335794821455960),(888,34456489031063754745643026),(889,806231754809622662),(891,1085497268072218825),(893,14020579407059124715549),(894,1089987120515678387),(895,1585329197751697425),(896,3547447),(897,8633787858466026315806),(898,1135020366264647741),(899,576493741612089370),(900,7583760431),(901,1103514965451964596),(903,34456525915544702910005271),(904,7583793199),(905,1139543212715114672),(907,32989308600346),(910,3547457),(911,3318087),(912,1013424829015400495),(913,222656742391880),(914,130307833077937),(915,1288077325875011610),(916,224306009833544),(918,68725987041368),(919,15052930516600733884422),(920,32438948806682),(923,34456636623030742931537938),(924,413),(925,127005338452103),(927,3514703),(928,240187269024894923367306575878),(929,76473192009125538680750227),(930,3187027),(932,1548336),(933,1139540460647653546),(934,3449175),(935,9335137998015013806255),(936,3514711),(938,132506654728361),(939,13356005721448725102666),(940,1292583126337929242),(941,123617387985090785768251432),(942,432),(943,3514715),(945,37480131907821365445066780),(947,316940156329556390618482655263),(949,4612172460518827057181),(951,76171219020335034714685615),(953,1139543212312625357),(954,8486322008206566809616),(955,129207314800838),(956,104576326629737570555781146),(957,3449191),(958,1612416766616289350),(959,7018293144695921571928420030791706),(960,73449918319471875046326406),(962,579425459774628592790428836040),(965,1053957225595887754),(966,1360112928807854094),(967,4722803382065238892573),(968,1013431426891784399),(969,1139534415481356442),(970,9335147004664445804751),(972,544759810697080185555228483626),(973,6936818045462168944774),(975,113259361591311),(977,563012083009585200),(978,7708172398800220013494626989596701),(979,12618009843415447429145),(980,2596413366571885129873384861286418),(981,8965964399368870363290),(982,1892438),(983,1085491220020134095),(984,1837521980254511180),(985,8892344074404871397580),(986,6899902034917157167243),(990,1441222253462618141),(991,127008023109834),(993,8633923006042299809964),(995,3416445),(996,12987588814957059997783),(997,8486466158589753491595),(998,1080977168857309276),(999,9298244509318241452204),(1000,8855256894083166822423),(1001,3440768),(1002,3473536),(1003,38689869442725882091987023),(1004,138553095626845),(1005,5608458770086332391440),(1006,12618554794363857715222),(1007,83566574952471),(1008,1139540460714754163),(1010,9298244509318174343337),(1012,1364616527697100817),(1018,8539201487027624505849935621881896),(1021,972895731106496535),(1024,7896044219949998620695),(1026,85765866643483),(1037,8043618172539943247899),(1047,1135026963334570077),(1060,9335137992516986142927),(1061,3416427),(1062,9335146978822566682758),(1063,14020088508102268911676),(1064,8892389116447922110639),(1065,131951059410991),(1066,986406529451417754),(1070,68725986951197),(1076,9298217479472999424154),(1080,896316393150300294),(1086,1103514963975757970),(1088,138550948626493),(1095,117276946601783268303298598),(1134,12322934001327489499206),(1135,132505044328583),(1136,13893189833),(1137,1612416773058781282),(1138,3383655),(1139,12987084341976249262157),(1141,1288079525166702614),(1142,10552519497145815670806),(1143,103366643605651),(1144,6510280784),(1145,8264979067335235330075),(1146,73450877460084016599351430),(1147,1630361895557537869),(1149,9335137990317962666160),(1151,132502896582791),(1153,3383611),(1154,2892091),(1155,968376734893449351),(1157,3481959),(1158,4722884455657577693222),(1159,842269349062525062),(1161,116562259992721),(1162,37480722275694266527842348),(1163,129205167055014),(1164,11142297321521979711530),(1166,175929444204591),(1169,1585329197751664657),(1170,91819892490375),(1171,576510784042164238),(1173,118209782210714),(1174,576510784042254365),(1175,4612122900030594367530),(1176,1139543212648366288),(1177,968390482077540556),(1179,1139543212648317130),(1180,3514721),(1181,2892097),(1182,106394327139756832751018001),(1183,3481935),(1184,1441222253462593561),(1185,2842939),(1186,3416379),(1188,131952805019697),(1189,69519064483545852848431127),(1190,139103322218696),(1191,1139531116141191322),(1192,3481903),(1193,3959816221),(1194,8855473083357954695207),(1195,120407194820742),(1196,1441248099435544632),(1197,8265082711149895884847),(1198,4612203964823887077398),(1199,576511335945879578),(1200,3542175728703659114520),(1201,9335137998015282348220),(1202,1292580927314640918),(1203,11812552750),(1204,3383639),(1205,8389001245),(1206,4611951758295274045454),(1207,4722830383871055749134),(1208,100949106358957873603944487),(1209,4722830402015615115286),(1210,139103053766856),(1212,120409073901718),(1213,123707273240633),(1214,102815008776326),(1215,102815008735371),(1216,8966171582545995710611),(1218,986375739971551366),(1219,1139534415481421978),(1220,3416411),(1221,68727060520977),(1222,9335065932723656458447),(1224,842273747042099354),(1226,76473487395749536770498732),(1229,132503232192687),(1230,1288061931101593622),(1231,416),(1232,1135035759427665981),(1233,576491542320398358),(1235,123624987840968476690931730),(1236,13577380161132188794927),(1237,8634112177563386011744),(1238,102816149790859),(1239,1085497268004847784),(1240,8486340030308973068315),(1241,132505715417264),(1242,3481969),(1243,1135030266030686301),(1246,127007553347719),(1247,1103514961828012178),(1248,846816880043695580120248672326),(1249,73148682898672905106964619),(1250,596758434119240261596547211430),(1251,3449203),(1253,76171219020333935068840108),(1254,120410483581133),(1255,76171219020333934464827560),(1256,8634062630277010899082),(1257,10551947485560401289245),(1258,833263249520951440),(1259,128655344123947),(1260,716157562165182554),(1261,990912328639144095),(1262,1504253408134668358),(1263,72846488503903778604712080),(1264,118208171532426),(1265,1085485721589465289),(1266,131949046661206),(1267,120407194779795),(1268,102816753819802),(1269,8633918497494601515146),(1270,7181459542),(1271,17833685210871661313736710),(1272,1918659564040838266886),(1273,32340684347767820887670790),(1275,1139543212648317098),(1276,3416435),(1277,1085497268005109960),(1278,70730241089747271422206090),(1279,6774587279018832520536411041497158),(1280,835670),(1281,11142315338119445266446),(1283,86446460955412531392208922),(1284,933974),(1285,828762947891413043),(1286,130307833176253),(1287,100615985488010),(1288,123709622509772),(1289,114363102060679),(1290,1053944579131490442),(1291,4612194984014522048529),(1292,68723436568618),(1293,58830449360938),(1294,10201014327),(1295,132503030833198),(1297,123709890977992),(1298,1139543762471190740),(1299,986406529787338887),(1300,132505379938511),(1301,371),(1302,576524531696156754),(1303,1058466323385409671),(1304,111834973357709642949214290),(1305,13208332681418425950255),(1306,932356185352691847),(1307,129204361674891),(1308,87421710966839),(1309,129205167063215),(1310,139104597278781),(1312,1139544862318485724),(1313,11585073225236054728730),(1314,1859767),(1315,1139531116342493384),(1316,53330005327897),(1317,1139543212312363181),(1319,28455182449),(1320,7933045819780329840787),(1321,139102986346675),(1323,4611951758295274070038),(1324,1139531116678078603),(1325,9335038907826820432071),(1326,3481963),(1327,1085494515534741673),(1329,139104060407989),(1330,15906234541),(1333,132506252378321),(1334,11745444009),(1335,846853145309220564801958363154),(1336,96218408771723),(1337,68727060521007),(1338,1094477526070542490),(1339,139104060407869),(1340,70377133269048),(1341,990912329109119178),(1342,8486186851289478258712),(1343,1139539913039519898),(1344,1139544861244612796),(1345,6715263390866586460175),(1348,576514084724932637),(1349,4722884455657577725994),(1350,576487143736950822),(1352,563003285842837578),(1353,1859799),(1354,175930249510941),(1355,9298244509318241714380),(1356,1135037413930541228),(1357,986391685037965471),(1358,9298244509318241820880),(1360,38689205310399632579715103),(1361,12765709902292852490266),(1362,936862532618076299),(1363,576514084724908058),(1364,32039412254177976394047494),(1365,1139539913509396685),(1366,1139539913509298381),(1369,12987435648588190589020),(1370,13577312604388730871887),(1371,1090001416650145997),(1372,576510784042164246),(1373,21475328048),(1374,9335151511563212128460),(1375,11437373169657520209951),(1376,1288077325875011598),(1377,68009973379528992255787142),(1379,4722884429816101527578),(1380,9335147007963584798933),(1381,12322861933837510909966),(1382,132506252337354),(1383,562982392235900954),(1385,355816809846669343),(1386,10551929455767118389273),(1387,12765561280205473407007),(1388,1058466323049701515),(1389,1139544312226996437),(1390,12618036865563303231567),(1391,146093548989188213104221175814),(1392,76473524293741836055969961),(1393,106394770266998495117312097),(1394,8670983144970466771151),(1396,224858516987944),(1397,100949475365906288218857546),(1398,1288072926217846801),(1399,87421510426759),(1400,1058470171138973835),(1401,23878461900911795373334543),(1402,186368428949510),(1403,981886983818403975),(1405,9335137998014544224463),(1408,1058470171944542347),(1409,792726998207307791),(1410,48384350666774),(1411,34759974995184208725999622),(1412,1585329197751664719),(1413,103366957998188231465033759),(1414,1139543212648169641),(1416,1139531116543705242),(1418,76171182131347190535807180),(1419,12618090910408166268998),(1421,129205167055017),(1422,1612345298024603689),(1423,9335137998015349202993),(1424,1058449279075737739),(1425,1049465170840576134),(1427,12322780866295170981919),(1428,12765709898993713274909),(1429,1139543212648267957),(1430,1085497264850731183),(1431,72844680538322124993282214),(1432,76473450484245341574242449),(1433,37480832969660159670714408),(1434,1139543762471190745),(1435,66194370797589734380724246),(1436,1085497266528706761),(1437,132506990485680),(1438,1819522973028483112),(1439,1089975025887764626),(1440,1288055334031769617),(1441,29319735037954828017942534),(1442,130305953980587),(1443,1378133375638200343),(1444,1288061931101593614),(1446,465561775549407417097021457150760446427167),(1447,12322934001327489499150),(1448,1630361895557636173),(1449,198465338834984),(1451,76473192009122789901680778),(1452,103367400792108542871592982),(1453,1139531114798792861),(1454,132506990739537),(1456,8929066404872709161106),(1458,9335106467319728660618),(1459,8080516178031825715357),(1460,1067481769178652810),(1461,8929215044004330766538),(1462,990912328974688403),(1465,1139543210836074669),(1466,9298244509318174744777),(1467,1139543762806735053),(1468,599233709255209296722970951818),(1469,599233709292125307270466224332),(1470,131953073455164),(1471,109412029908202684592807978),(1472,31737512876698645807292456),(1473,12618090908207934595091),(1474,1085496717980852429),(1475,9335137998014946844841),(1476,175930249535544),(1477,1094495670428213395),(1478,175930249535536),(1479,1441235450152321079),(1480,8929070911221921120426),(1482,3874275662227241861164),(1483,1103514964244193426),(1484,797232803033186448),(1485,1058448728715944075),(1486,9298167939323516395550),(1487,8634112154473641828406),(1488,8486213898727913283599),(1489,130306826453197),(1490,1080987069696835665),(1491,986391685037899935),(1492,1139543762806472877),(1496,4722848400468722704410),(1498,569517707961641409315949715604),(1499,986399382491603098),(1500,1040445877025063113),(1502,224857711607857),(1504,4317051569790144544820),(1505,4317051572538923614260),(1506,9298244509318241714379),(1507,8634062628076712550547),(1508,702640715096104976),(1509,1139543212648243404),(1510,10551947485560669921311),(1513,1630397080533745738),(1515,127007486197895),(1517,13355924648406880313355),(1518,130306356666570),(1519,76473487395749536770457772),(1520,114363102470279),(1521,12618090910408166268950),(1522,1441220604195102737),(1525,270242368001851406),(1526,28723388447),(1527,11408908334),(1529,132505044304017),(1530,4722884447410435317786),(1531,819742553087066140),(1532,1842004685268148230),(1533,1711543788650594357),(1534,213308745850927),(1535,8929066404873044705419),(1536,1824007878944710662),(1537,222104838873135),(1538,193520556769360),(1539,102816485294234),(1541,1139531114798727325),(1542,1049465718582927530),(1544,1085495618804785327),(1546,824256598410469415),(1547,981904030141407378),(1548,1035927981598785670),(1549,109413152407687),(1550,981868287690743863),(1551,12765664862997775466522),(1552,1053962173465280650),(1553,71032730812578761746538634),(1554,226505905602640),(1555,1094478076094660755),(1556,70730646931628243549544618),(1557,109413622153383),(1558,3874275667175044186156),(1559,9298086833846011830353),(1562,91277847448039477437923375),(1563,12618009843414642122777),(1564,1139531116342476954),(1567,269898132273184108093777444874),(1568,1139543212312354989),(1569,47153419983081675790999567),(1571,132503030800430),(1572,4722636731286102032410),(1573,98416425255046),(1574,120410416431258),(1575,76473450434699150415782092),(1576,307042983687456023622700843014),(1577,1396146123604959254),(1579,4722614207239979999254),(1580,31131758528153741401669642),(1581,995415378242396298),(1582,544759813427198308464242081834),(1584,164380478373928),(1585,8634058125025498710151),(1586,1013430876397707463),(1587,11437499272096421175334),(1588,41875347378572601912400875694977147014),(1589,1080994218401956011),(1590,8670902060383414247575),(1591,963870386017198219),(1592,13892198475),(1593,1085491219147350155),(1594,9335146996416699236506),(1595,1135039612953682121),(1596,8892366589103936454790),(1597,1053963823470960778),(1598,1049465171377447046),(1599,1035947225669755014),(1600,623994626214575618076318490824),(1602,576514084792033297),(1603,927828394320977935),(1604,12322888959833724805134),(1605,569517103203583678677785837703),(1607,12617969311018801094687),(1608,8855274911783164182555),(1609,1085496717980688557),(1610,623989789920938291659305222299),(1611,23575750664013640577925126),(1613,164378196393990),(1614,1035945575932190859),(1615,102816149790893),(1616,9335142504913780302041),(1618,102815008759955),(1619,986399381686542483),(1620,963886882651299986),(1621,8744698040578771058832),(1622,9335142475223409205418),(1623,995415378779332754),(1624,837765749569536138),(1625,1139539913509036205),(1626,102816082665626),(1627,8264857502583775559738),(1628,1085495068646342832),(1629,1139543212648366256),(1631,118208171556999),(1632,123323420685049545634807887),(1633,129207046324394),(1634,9335151511563211866284),(1635,1139513522210095274),(1636,1058470170803527855),(1637,824257699667894444),(1638,13893214406),(1639,79167991570447),(1640,127005405601927),(1641,96768768680071),(1642,788223404620783751),(1643,96768768532615),(1644,1139540462124204220),(1645,1085496717980590253),(1646,11140472878),(1647,6510313560),(1649,1085491220020134100),(1650,1139544862318485692),(1651,1099002567986659442),(1652,132505379938449),(1653,990912328639144093),(1654,13355929156955920621615),(1655,851283145722814619),(1656,129207314809039),(1657,131957033410728),(1658,76171219020333935337275560),(1659,7305734908138730094727),(1660,123155503587415),(1661,8892344070006086434985),(1662,123159664853081),(1663,7896134288640320413774),(1664,8892344068353730928655),(1665,15637799081),(1666,1053962173465305226),(1667,100615985512595),(1668,132506252337350),(1669,6936818041062713122950),(1670,8892344074404670046384),(1671,7600878300365559554063),(1672,1085487920612253835),(1673,1139545409590984885),(1674,716156463526068362),(1675,120406858768467),(1676,13208386729564038815782),(1677,129207314800794),(1679,7600761199081552486428),(1680,130305752514731),(1681,13208332681419566997542),(1682,11812593703),(1683,9298194954321929101383),(1684,104576326557677776622018591),(1685,70730646931632093517660294),(1686,8855504637149830373548),(1687,515045625596097268704669745178),(1688,11409866798),(1689,8782600305488826204644859328061469),(1690,1139531116678127770),(1691,129207314800841),(1692,594282251514012639668725186704),(1693,6789226075725204021383),(1694,1058472370632253579),(1695,120410416038027),(1696,846818694760842776950768074774),(1698,13355924648408021327914),(1699,1035945026109628550),(1700,72846451619424479909306545),(1701,15100796956),(1702,76171219020333936411238600),(1704,100615985512583),(1705,1139540463198101692),(1707,1062978719843836079),(1708,842273747646120104),(1709,986391135013560455),(1711,7859263338288086687922),(1713,554662426383223026768455827592),(1714,500184299868763656465291255862),(1716,1892466),(1717,132502896590993),(1718,846779544954421395),(1719,9335142488417951441051),(1720,4722776353871411855374),(1724,114363102224523),(1725,8486430102296889712670),(1726,175929444237359),(1727,1139513522210095258),(1728,14020088509750865256508),(1729,871585958027008468822969213008),(1730,846779546028318867),(1731,8486430115490425069607),(1732,927827290380279867),(1733,8486484121854260568154),(1734,8265123242997524987979),(1735,287),(1736,8633913996085943459883),(1737,4722848401019082498074),(1738,1139531664017686696),(1739,1630433370859986986),(1740,126456051392551),(1741,1837530227665338408),(1742,1080950781651591198),(1743,284753715308100463677694885914),(1744,11437373169657520111647),(1745,6125438744705404038538038238920710),(1746,517946396431958042),(1747,1819518574713471015),(1748,9335137985368885264541),(1749,118207768879242),(1750,846820506821127387566534443087),(1751,76473487400244890865991861),(1752,1932087675817869326),(1753,1053968768118448202),(1754,1711436585126035516),(1755,8043618185727237677083),(1756,747805852612901954708832616486),(1757,1058470171944280203),(1758,9335137998015349252265),(1759,1914089222441812010),(1760,102816619421843),(1761,1058466873409659027),(1762,100617126535303),(1763,175937967063087),(1765,1751932692720738310),(1766,1085496717913841871),(1767,53330340937759),(1768,14905446625006609326090),(1769,123709756661965),(1770,1751930493697449994),(1771,9335137998015349260457),(1773,9298194903193631940710),(1774,1013430876934668495),(1775,34759827421229969580310534),(1781,108816532138533191453835302),(1784,1823983689688825871),(1788,1139543212648169648),(1790,1085495068646301872),(1792,129206173704365),(1793,11585037196439035723823),(1797,1085497268072161425),(1798,13429788193594314154028),(1799,1085494517279621265),(1802,123323641973908741550309414),(1803,1918682085888138297359),(1805,11142189231282564972561),(1806,9298140897930449190966),(1809,9298001285247925452954),(1811,8043744286519219970071),(1812,11812519982),(1813,3288653839),(1814,1441222253194059793),(1815,108202661326189092844003375),(1817,138548934877277),(1820,131947905556497),(1823,12215058489),(1829,1139514622124327080),(1830,139100906021032),(1834,9664077871),(1835,1441231054186184751),(1836,1062978719373934731),(1837,9298140877039728304144),(1838,8265136755452319170704),(1841,1842005785652297757),(1843,225330477396380492665574211590),(1846,981871590655615111),(1848,76472638732920062094139546),(1849,4612122918723365871656),(1850,134702188298408),(1852,1139543212647948381),(1856,102814874558598),(1858,9298240005716868702286),(1859,1842003587367272488),(1862,9298244509318241558704),(1864,104576031436796394391986205),(1865,100953792367916138141245487),(1866,98967926169768),(1868,7018293135022669957784852675117087),(1869,108203104088588605979025455),(1870,128655343083563),(1871,83568722436119),(1872,113259362132049),(1879,1499222),(1880,1058470170803527819),(1885,842273747645841542),(1888,113259361722383),(1889,119853277749277),(1890,11584825526706189361181),(1893,1360149213027319846),(1895,9298240006266692165771),(1897,6936818045460759527558),(1899,1139531116342124698),(1900,76471457997153916479946886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x235a308c63711ad 0xbc1a342898512 0x184e0178612868f 0x160a31ac62510f9) (w 0xbc35b45838c4a 0x18e601789a28c6f 0x289231dcac911ad 0xbc3b3463f8c4a)) (q (w 0x190e01787d28c83 0x235a328c02f0fa9 0xbc3d2465395b6 0x198601786728cab) (w 0x2daa331c62516f5 0xbc3eb466f8c4a 0x19d63128b348ce7 0x250233bc62516ed))) (q (q (w 0x2e2c46b468b805e 0x1a9601786e88d27 0x235a35bc02f18ad 0x18945ff46c198ea) (w 0x1b3e312870a8d9b 0x243227ec62509f9 0x309c46b46e9805e 0x1be60178a2c8dd7)) (q (w 0x2f7a385c6251751 0x18946b7473d8c4a 0x1c1e01787068ecf 0x2a223b6c02f1ae1) (w 0xbc0bd4797805e 0x1e960178a8a82f7 0x2a823e0c02f1519 0xbc17247d3805e)))) (q (q (q (w 0x1f56017896e85cb 0x2a9a2b1c02f0ac5 0xbc71647d7805e 0x2096017893c9023) (w 0x2aca2a9c02f0aa5 0x18945c84829805e 0x210e0178ac69057 0x2b8a43ec6251b5d)) (q (w 0xbc0254899805e 0x139e31284e68097 0x2ada44ec02f1571 0x189429d489f8c4a) (w 0x601780008a77 0x522069c62501a5 0xbc0c64149805e 0x19f6017867c831b))) (q (q (w 0x235a451c02f12b1 0x189459f47ab8f56 0x22e6017895e915b 0x134a461c8f511ad) (w 0xbc47344d38c4a 0x4e01780129197 0x235a468c02f17e9 0x189402c48d594ea)) (q (w 0x23663128b7880b3 0x432363c6250d8d 0x18944df410d8c4a 0x1ef601787bc91cf) (w 0x1ea2244c02f0911 0xbc72b47a9805e 0x197632e88d691d3 0x25ca47ac98111ad))))) (q (q (q (q (w 0xbc1ae48f9805e 0x146017805086bb 0x1b523c0c78111ad 0xbc2b846d5805e) (w 0x1e3e017878e8ae3 0x2cda47ec6251385 0x18942fe4901805e 0x24260178d828bfb)) (q (w 0x1832486c02f1a65 0xbc28f460d805e 0x24463128b608a3f 0x1b422acc02f0ab1) (w 0x191446b46d1805e 0x246e3128b968c8b 0x32b218fc02f063d 0x1894286491f8c4a))) (q (q (w 0x100601784008a1b 0x1f32156c02f0559 0x213446b47cd805e 0x248657088d6909b) (w 0x2ec2494c02f1259 0xbc493492d805e 0x24d60178cc0924f 0x235a155c02f0555)) (q (w 0x18941b7428d851a 0x151e2a388d686df 0x364a215c02f0855 0xbc173493d805e) (w 0x5d6017817485cf 0xd3222ac02f08a9 0xbc0e3434d805e 0x25060178c84838f)))) (q (q (q (w 0x652229c62508a5 0x109a0cac625005e 0xbc4d44427805e 0xd860178360928f) (w 0x1bf2154c6250551 0x1e5446b46fd8c4a 0x1476017851c8f2b 0x6a601786250351)) (q (w 0xf6a46bc6251941 0xbc21b43db805e 0x25660178c48886f 0x167a3adc02f0eb5) (w 0xbc138459f8c4a 0x257e0178a7884e3 0x1e621fdc02f07f5 0x18944ca4799805e))) (q (q (w 0xbe01786da8c4b 0x57c36dc9531059 0x16ac100891892df 0xe4c391878702fa) (w 0x25444a3861307c6 0x2aea2d5c245136a 0x1a8c18a82f303f6 0x1c7416b82d50576)) (q (w 0x94417d42f38d6a 0x25ce76188ba928f 0x4ec466855b1121 0x3dc356875f115e) (w 0xc1bd8c208277 0x20b40b3897292ef 0x1ce438a813b0cfa 0x241c11b89170476)))))) (q (q (q (q (q (w 0x32fc09586690cca 0x22444f68d448277 0x194452e8981915e 0x13046af84789307) (w 0x614464802d1422 0xc0c4c182e11342 0x111c0e481df045e 0x1c5425088a305f6)) (q (w 0xafc13484570e72 0x59c0b482e31c7e 0x61c06e8907000a 0x1abc09d8199003e) (w 0x25dc334886b0c86 0x11e2016ccbf0256 0x130c26080f50926 0x38fc45d8165055a))) (q (q (w 0x7244c040f585a6 0x1ce438a84a11146 0xb407a865114ba 0x241c00f801712ee) (w 0x32fc095800501ba 0x233422b86690276 0x299403c8caa805b 0x28ec6118d57081a)) (q (w 0x4ec00f8199005a 0x32fc09580031526 0x1bac487830c805b 0x4ee39c87c481eb) (w 0x25f2170c2d9088d 0xb400442e3805a 0x25fa016c2e30a9e 0xb8c016892b0f6a)))) (q (q (q (w 0xc0f68c18805b 0xd7e1af82c285c7 0x1a1c34285f71a25 0x124e36a885a88f3) (w 0x17de32885791b7d 0x170a375c8891116 0x194452e86d51b16 0x228e482856a8f6b)) (q (w 0xbe2249c49310c9 0x40418b85171146 0x24164da85849147 0x9bc70182a10da1) (w 0x16c2483c75d0d6a 0x2162495c585185a 0x25de43c88771d36 0x24b24c0c7b70905))) (q (q (w 0x13f422b498384ea 0x29ec33744fd8982 0x263e3a686428cdf 0x1454268499397c6) (w 0x337c2128660932b 0x109639c87c509a2 0x16141c881bb1ce5 0xbec21085b1084a)) (q (w 0xe4639c87a106ca 0x398a212c26b05e9 0x1fdc3d88abb1022 0x1ce466f8715105a) (w 0x2e9c0398844932f 0x20b43fb895310fe 0x95c74a821310ae 0x5fc0c1823b04be))))) (q (q (q (q (w 0x242c32849998a7e 0x17e44cc8b3a9343 0x35a4525499992ea 0x266434382131347) (w 0x111431149998bf2 0x9d44eb82f4888b 0x139c3ae86b510fe 0xcd418885831882)) (q (w 0x1092311c9990e16 0x10963ae88430d6a 0x9d438583350622 0x1c2c19a887f1332) (w 0x164c2e749a59332 0x834311861d134a 0x17e44cc870b0426 0x188e19d870a8c3b))) (q (q (w 0x26660c183350fc1 0x269643f8c351189 0x22824d4c05f0fa9 0x224422b85a50d86) (w 0x111612f8519088a 0x204416a8c350659 0x23a43fb82e50486 0x1c74376877b088a)) (q (w 0x23146d4875d0c86 0x19b46208857119a 0x188c2a3813d03f2 0x35a2196c33b0bf2) (w 0x1632196c32d0c46 0x28a430d85a51342 0x1fdc6cc81491122 0x11842bb88c51176)))) (q (q (q (w 0x3a541d4885713ee 0x18bc700825f04ae 0x5fc0c182b7065a 0x1a1c2a2850f0a8e) (w 0x5262fc833b0c46 0x13440bfc9731059 0x7860f08234865b 0x1edc3c482b90905)) (q (w 0xb5416b86d90d56 0xae618b8842846b 0x150428784d11175 0xfbc32383590d02) (w 0x271c2bb84f30c5a 0x9aa1f7c4110c86 0xbd459d83ef13ee 0x84c1068b731486))) (q (q (w 0xba413a870b0622 0x8363ae86b50bf2 0x21fa135c101115d 0x8362fc8999041a) (w 0x268a135c26b1059 0x8ec1b243ef841a 0x115c4cb88a088c3 0xfbe23083ee8a33)) (q (w 0x11142a0c4310fed 0x215c321877b118a 0x29ac4a686f71882 0xc4434386830932) (w 0x111610685f907de 0x366411580fd0fd1 0xadc1a0882d115e 0x59c3fb884500be))))))) (q (q (q (q (q (q (w 0x215c2228a1d02e2 0x253453586f71882 0x1a0c24c81490c3a 0x17e41f783110d0e) (w 0x143c0fc8518888b 0x97c45d823b07a6 0x12642a583ed0c3e 0x1a1c30e84450d06)) (q (w 0x17e41f783110292 0x3f41454149841a 0x3dc228830a83f3 0xb040c982be841b) (w 0x2dc4c988ae8327 0xb0609386cc84bf 0x221a1e9c3150af5 0x1f6c3f643ed99fe))) (q (q (w 0x18e438487d087df 0x14663ec88ba888b 0x392c2a5c1231ad9 0x66c0d282c10012) (w 0x188e48b85f98cce 0x3dc0958779115d 0x2624652800915de 0x2244466899f0d1a)) (q (w 0x188c11b823b0582 0x1b0e33388a10bf2 0x4ac4be837d1841 0x1d4c38e867c8def) (w 0x116448784b1194a 0x3084457835b06fa 0x1d4e37b815d0152 0x261c29b868f02f1)))) (q (q (q (w 0x57465280930dbe 0x18640e18cf28a6f 0x70e4de837d0b46 0x342c3a983370a6d) (w 0x243c16086f702ba 0x8dc11d86c30386 0x17e431184f30472 0x14de42b86671142)) (q (w 0x70e66881a50385 0x21c42ce88510bf5 0x199c0f589170e76 0x17e618886e28b3b) (w 0x5740048d0b194a 0x70c33382c10dee 0x1ab20e1c59d09e6 0x329400442c18b5e))) (q (q (w 0x26b40d284471c7e 0x1184188859d846e 0x8ec2ce45af8622 0x1cec004459d86ca) (w 0x188e0f58b210a96 0x152e0d2854b0011 0x1da4162855310c1 0x9a432187390d5e)) (q (w 0x2a40af816702ca 0x25fc0938c6f060e 0x22840c3854b03d2 0x152e6528d14860f) (w 0x18e445782691535 0x38fc67e899310d6 0x8e40f488a10a96 0x9a40ad830a8a97))))) (q (q (q (q (w 0x59c71f886b0c72 0x174382454b8a96 0x4ac08a88cd04f6 0x267c4c4815d01ee) (w 0x9ec054854a84f7 0x8dc11d86231142 0x70c2d7859d060e 0x4ec42741c38a6e)) (q (w 0x9ee01688568277 0x772183c5d90bed 0x14d467545378402 0x167649d834a8a97) (w 0x16122d7c2691431 0x2a42311c42904a2 0x91c4d4468f8752 0x13c069847a848f))) (q (q (w 0x1b0e208858481a7 0x1b7e475810b0eb1 0x33f237bc0011175 0x1d342568ccf0876) (w 0x6c442b83510c86 0x8c50988a10eee 0x24c22780a901ca 0x22072c4bd108a)) (q (w 0x39604980e501a2 0x3943a9c47b009d 0x1d4a072c4bd0126 0x103a3acc093097a) (w 0x3960728759078a 0x22841ad844f0581 0x39425dc4bb0152 0x1d660b6849e81cb)))) (q (q (q (w 0x284c09b866b08d5 0x1f6e072809301da 0xa3c42b8e23005d 0x6046818abd108a) (w 0x14042dd863502da 0x10cc3c8843b0872 0x103c666865f1ad2 0x39c05487db137a)) (q (w 0x3b400e87770036 0xa3a017c0e50126 0x24444f581f50306 0x99c3d187f88b77) (w 0xe42133c15700be 0x2104423883b034e 0x99e6c782668723 0x1fc445f82471191))) (q (q (w 0x214c1c8826710ca 0x4fc3b1424790ae 0x325c50b88da827f 0xd4401a810311a6) (w 0x99e43f88450b6a 0x8ec2b987490615 0x91c10e826719ae 0x24c076800b0152)) (q (w 0x108409f8364848f 0x22ec3e48251098a 0x16d425688d30fee 0x1ce442287511272) (w 0x91c33688a10d5a 0x11ac1ac8a29070e 0x139422780a907ea 0x14045098411199a)))))) (q (q (q (q (q (w 0x3b400e8777081e 0x19ac01780e50126 0x743bb88cd01ca 0x4fe072809301da) (w 0x18c413a891110fd 0x23143d285790392 0x190c4e3886b119a 0x113c09f891308d6)) (q (w 0x14041d48a130eee 0x24c076801d081e 0x1c44648413f81ca 0x215c2dd85b51102) (w 0x2af4681826502d6 0x1694208843d19e6 0x1e6433882f4848f 0x21fc0e982750b8a))) (q (q (w 0x1ad4425886b11b6 0x16ec340875d133e 0x1134608861510ae 0x35a41cf88cd048e) (w 0x4fc32f8d690c6a 0x33341d4850109f6 0x39c0548a13081e 0x743bb801b0006)) (q (w 0xbc072809301da 0xf8c2d38960805f 0x161430984ad09e2 0x1ab43d087510ebe) (w 0x210441c8d9d0e72 0x4fe2b2844f107a 0x91e05485890eb1 0x91c42b8b410fed)))) (q (q (q (w 0x104409f86ad0d66 0xd5c1e78d691426 0x74001840f0752 0x11ec23a847d01da) (w 0x39c077802f0126 0x4fe05480e51142 0x3b409f844d1425 0x11d41ab835501ca)) (q (w 0x15aa09fc093005e 0x23b436487690fb2 0x21d40858ace848f 0x104412388a5117a) (w 0x8e411d81c91426 0x162400d80a919ae 0x1fb472d856a848f 0x1ce402f876904cb))) (q (q (w 0x215c509841106a2 0x305c3d780a9048e 0x11d4248813f1482 0x24c076802f195e) (w 0xf3c207424781ca 0xe4600e800304cf 0x20e4423868f081d 0xe4452082471076)) (q (w 0x74227813f0f5e 0x32bc60b80e501da 0xbc23a849106ae 0x4145a1413f8126) (w 0x13c427c85130212 0x1ab43a8875f095a 0xea4422800b0152 0x3b4450801d081e))))) (q (q (q (q (w 0x22ec049844f01ca 0x39c09f8171115e 0xbe25e80e5005e 0x39623281370819) (w 0x85c340828f1c45 0x6c11b8a150e4a 0x56c0748c6f1a36 0x10e421d816702c6)) (q (w 0xbc09b848f0922 0x39e04984bd08f6 0x8dc11d897b05f5 0x119c0b380e90036) (w 0x4dc017809301ce 0xbc4bd81748037 0x6e21c843b0036 0x12f450980931585))) (q (q (w 0x32a200dc01b005e 0x37c0498575091e 0x32a2073c02f0036 0x37c04980e7091a) (w 0x2202073c02f0036 0xc44588800901a6 0x3b60b1875316fa 0x4fe01780df1141)) (q (w 0x5d60278d1b08f5 0x4dc21c843b01d9 0x7840d1839a81db 0x68e11d8949046e) (w 0x18ec0f0c88106c9 0x58c34e83c508f6 0x199c00480d302ea 0x3b400480d30346)))) (q (q (q (w 0x4dc21c815b02ea 0x36c06f80e70876 0x6e01780930036 0x1d4a069c9691849) (w 0x2a416040e7878a 0x3b61ad813f089e 0x2407680e7081d 0xbc04980db01be)) (q (w 0x3b600d88ba81cf 0x284c256841101a5 0x2a445080e919fa 0x39c00d8093089e) (w 0x11d2069c4bd01da 0x22073c357077a 0x34c0658093078e 0xcb445d40ed805e))) (q (q (w 0x1f2c0adc411027f 0xd5423d801b1ad2 0x33c07383cf08ea 0x34c0af80ed0126) (w 0x24c06584cd005e 0x103a00dc02f01a6 0x218200dc01b0976 0xbe409825f1c3a)) (q (w 0x11fc0438af508c5 0x1ac1b188f90582 0x24e1a885b5006a 0xb02069c2bd05f5) (w 0xde45c640e78182 0xd2a076c3191712 0xc5c76241758476 0x44c09680088347)))))))) (q (q (q (q (q (q (q (w 0x552123c1a11b76 0x187a12fc0670212 0x101c678439199d2 0x298a1cfcb150786) (w 0x296c20743e389fe 0x2e846c344078786 0xd642328a468877 0x118e529828e889b)) (q (w 0x12b2233c4ff0d0d 0xd413f44758902 0x1c9c56082c51b42 0x219a23dc6d30e02) (w 0x1bfa222c709088a 0x8fc599448d8b3a 0x1aaa247c207048a 0x111c215823d052e))) (q (q (w 0xb6452484270c72 0x23c428b842c884f 0x1c546e3442d99be 0x366411544bb8e72) (w 0x1336122865112a2 0x16aa278c1711c7d 0x84420d8555090a 0x21ac16b84f11176)) (q (w 0xa6c26680630fee 0x1ab449c86510e12 0x3752031c8910976 0x234a266c28b0076) (w 0x88c23d406380c6 0xd443ae82fb00d2 0xe8459544fb8182 0x1406024850c8743)))) (q (q (q (w 0x18fa289c1ef13ed 0x57c2a94565968a 0x156420e83ee8b3b 0x132460243ef8a3e) (w 0x97c6ea85108a3f 0x23c466f86b3082e 0xe2c1fd45ab8d5a 0x2b2a1fdc5670a22)) (q (w 0x1ab439f894109d6 0x17be1d085ee8b77 0x38a30ac25b0c41 0x331a338c72701ee) (w 0x16d2347c1851ab2 0xfe447846c98182 0x385c3e043f9960a 0x1d4e32889511406))) (q (q (w 0x1d6616c80b112b9 0x68a3b1c5791191 0x155e2ab86cb128a 0x1b2e45b86670095) (w 0x3b62172c2d905c9 0x46600380050232 0xd7a3bbc1710fbd 0xd7e433885712aa)) (q (w 0x70a3d1c14d1035 0xb4c1a5402d805a 0x2aec17782288387 0x1c74376815505df) (w 0x1f26356875d0d66 0x1c2508c9d0a19 0x199c757804f078a 0x1f6e07d87168f97))))) (q (q (q (q (w 0x1efc3e580451831 0x1fda3f4c003078a 0x313240dc36504a2 0x31323f4c3c50fd2) (w 0x1a7420785a114e2 0x16861e280030fd2 0x1fa606089650e4d 0x1141e28cc31a79)) (q (w 0x217442348519a7e 0x1fba42ec83b102e 0x5cc3f887750dd2 0x291c35686b310ba) (w 0x1044514845708ca 0x2384205869d06b6 0xc688840f159a 0x47c07b87cb078a))) (q (q (w 0x215c4288d3f0252 0x115c64e48718b42 0x176c1db48bf9a7e 0x1aa46768a1b0e6a) (w 0x21944338d9110b2 0x212c06080bb173e 0x29644364735933e 0x1ad408f80f70cb6)) (q (w 0x1f2c69f812f0eba 0x196e2d0885710a2 0x1aa42d3872f0dd1 0x21ec43b8977031e) (w 0xae4413472f9306 0x196c05c872f10f2 0x55400687351142 0x190c2da86b30ef6)))) (q (q (q (w 0x13941fa88bf0d5a 0x215c08f80f70066 0x4bc42888710b42 0x29ba15cc7cb1a7e) (w 0x27bc3a28369001a 0x1d4412088a10d46 0x115c14b82730406 0x24f4356818d0f82)) (q (w 0x74c0c789830e62 0x20fc41e88331082 0xb12101c4e51062 0xae4101424184ee) (w 0x1f2c019885110e2 0x4bc07b85a110ae 0x20ea019cd3f0252 0x291c57288470ed6))) (q (q (w 0x2f745158631089e 0x2c042e885770bae 0x215c4c18275107e 0x238402280f70b42) (w 0x1f2c418840b0822 0x20cc08f8817078a 0x35a469f812f0252 0x35a401940458066)) (q (w 0x216451e87168407 0x113c31a87e91b22 0x215c0038a4712ea 0xd6c47080f70b42) (w 0x1efc4508045081e 0x80c3e583c50066 0x1c5a101cd3f025e 0x206442c886d0642)))))) (q (q (q (q (q (w 0x80c36488571b22 0x4bc08f80f70b42 0xcc3df88a1008a 0x1163e58d3f078a) (w 0x103c022859b1601 0x22019c3c50066 0x141a022c0331b86 0x8040ec411f88de)) (q (w 0x7661d78d450b82 0x2bb2101c2431c35 0x268468c42738b76 0xae6009875c852f) (w 0x1202190c9dd0f61 0x1bc21b4c38907ba 0x8ec6e243c583f6 0x11be38482fb10ae))) (q (q (w 0x2d621b7c36f106d 0x21cc43788771002 0x1b4c3a880771712 0x1ce43ae86ad0e2a) (w 0x16bc16844819142 0x120624082d310fe 0x35ec1b189b102a9 0x2d2440e459b8806)) (q (w 0x166e2cd886f106a 0xd1c17b82d31415 0x3cc0e0818485ef 0x11bc46940f3846e) (w 0x4e443f41c185a6 0xaa41528a8111b6 0x8ec0e082d1009e 0x245c0018cb101e6)))) (q (q (q (w 0x7060d08237000a 0x85c11d816f03c1 0x140018cb101e6 0xa960d08917046e) (w 0x116440080c71089 0x1d7c1ad88af0fba 0x9c35680210ea2 0x5c46ca850f129a)) (q (w 0x19a402788a1054a 0x85c0b4818105a2 0x140018cb101e6 0x68448b81c1046e) (w 0x9c16982fa804f 0x9e0d082370476 0x70621c86170add 0xa961d283970041))) (q (q (w 0x1d7424086d300ed 0xa944508c9502ba 0x8e40e4835306aa 0x8dc33385830382) (w 0x9c48b804f0cd2 0xc464540778342 0x32c4079818100ee 0x19a4333849b0006)) (q (w 0x68448b8005004e 0x237c2e489fa80ef 0x5b40f042a5959a 0xa9411d8077072f) (w 0x199c11b85830382 0x8e40138917009e 0x70415283a10342 0x32c407982370472))))) (q (q (q (q (w 0x13c33385830006 0x68448b8005004e 0x7062998b2a80ef 0x17244fd83a30c35) (w 0xc2152c5750cde 0x110c1bf8021072e 0x8dc11d8239054a 0x19a4333849b0302)) (q (w 0x3cc03b81c11b9a 0x245c00280031962 0xa96013804f0342 0x704152853503c1) (w 0x14079802700ee 0x8ec00189171962 0xd82013c1a1046e 0x211c40a815305ba))) (q (q (w 0xbec43f8139062a 0x1d7438a86d306ca 0x8dc11d800b0e72 0x9c06880db0152) (w 0x317203bc1a1122e 0x191c69088af05da 0x1a14343889d0b6a 0xd94188887f108a)) (q (w 0xdba068c1c90a8a 0x1ab43698751093e 0x18d428381c18eba 0x199c00287490d0a) (w 0x38403b80d1041e 0x8dc11d80a901b6 0x68448b80270472 0x78429981c083c3)))) (q (q (q (w 0x38403b80d10cce 0x8ec01380a901b6 0x68448b8239046e 0x17241888cd881a3) (w 0x103420783650866 0x8dc11d823901a2 0x6840138077003a 0xecc5ed4027809e)) (q (w 0x1c1c15d85b480ef 0xbe44a181f281a3 0x706287843e81c3 0xeaa0f0c2710bed) (w 0x56432084c7098a 0x1acc1b1867308b2 0x566356875f0ea2 0x83e195851d06c9))) (q (q (w 0x8de1b18db10d59 0x2e5211cc1ed1cb1 0xd2c584829b0726 0x9c638a87691576) (w 0xd92152c31112b1 0x337c2688dcf09da 0x11e215dc0fd17da 0x55216ec3390a92)) (q (w 0x34c71582bd041a 0x9c2106c6ad0d66 0x9c630985850412 0x193c16d82a1068d) (w 0xbe634d85108543 0xff41ff80110716 0xdbe12f810509d6 0x72e0e581d113e1))))))) (q (q (q (q (q (q (w 0x102a0e8c69f0e55 0x187c429437f9226 0x35ac42b43978476 0x24604888da8743) (w 0x215a118c23110ad 0x105c5e143a384ba 0x1cb46c0825517f6 0x1f5c18c8515132a)) (q (w 0x1ce438a899f0f8e 0xbbc01a8c58874b 0x1bb439c87150f82 0x91415c42ef8eba) (w 0x1a8439983ba8573 0x12bc1c48c048757 0xece29385230f62 0x2fe21ddc0f71201))) (q (q (w 0x4142da43ff80d6 0x3c00886e8820b 0xd3e1a783b68867 0xede01d803d1435) (w 0x269a221c2750589 0x215a237c0bb094e 0x71442b41df83be 0x11e665a8856838b)) (q (w 0x215a240c5770ef9 0x24c453449f9636 0x13b65f188ae89d7 0x215a1fcc3f906a1) (w 0x38c42b451d8ce2 0x236c1ae889081c7 0x15be45788cd108a 0x4401a83dd08e9)))) (q (q (q (w 0xd4466f87510712 0x22943568b050b6a 0x23c20d4c9930352 0xd40088cdf06d2) (w 0x1d4425685b506a2 0x1d4444384af0d5a 0x22ca008c6ad11f2 0x46008888907f2)) (q (w 0x460088d7b1609 0x8da1b4c55d0d35 0x377c0338155007a 0x24fc4ee841715ba) (w 0x23c405f86d30e9a 0x1d74321865119be 0x215a1eec36311f2 0x23cc45244759992))) (q (q (w 0x307c5548154895f 0x1ab43af86b30fae 0xde61a083788abb 0x2aea276c74d09d9) (w 0x30422143d387a6 0xd8c4ee8b4c8887 0xf5a2d0c5550836 0x211a1ebc4c5098e)) (q (w 0x2222d7cb9d038e 0x16ee00481e9025e 0x184e06083dd10b5 0x377a320c257193d) (w 0xd8c03582c113ba 0x1da446988910aaa 0x131c356873f0e72 0x193e1a885b5006a))))) (q (q (q (q (w 0x196e44486951181 0x129c23783210aa9 0x234c32788910836 0x1ab439f87390ed2) (w 0x11be3918da68643 0x144405d80bf06d1 0x211446684590fa6 0x131c43f88af11da)) (q (w 0x184c32d43699142 0x1a9c60140118022 0x20fc22c811c894f 0x20dc3818839108e) (w 0x1ce438a80ec823b 0x29cc076c99f128a 0x184e393877e8a23 0x85a327c5691451))) (q (q (w 0xce4672416b82d6 0x9741c8465b8952 0x21fc4b688448723 0x19c62aa88908cdf) (w 0x19ce46280931121 0x217a0c9c6dd0325 0x1a7e42c88190f1e 0xfde26883f709ed)) (q (w 0x1e7a34fc69f10c1 0x60413146dd8936 0x18bc6728b310d9e 0x612367c5ed0e16) (w 0xce419d8abb163e 0xfea19cc6cf0622 0x23342d5833b9baa 0x1ab4359825f10d6)))) (q (q (q (w 0x1acc0aa85b507ee 0x151c6d443f78d5a 0x21ac3bb879e87f7 0x236c18c8a428a8f) (w 0x2f3443f45ab90d6 0x1acc33288a110d6 0x1032378c6670d5a 0x2a8c45d47239a5e)) (q (w 0x1bc637888ae8e57 0xdc1278dd50d45 0x249c44e83150626 0x9d4383873115a6) (w 0x1cbe085886b11a6 0x15aa398c2330fed 0x24d2209c4130a4e 0xb6c35584cb8996))) (q (q (w 0x9bc16f87358826 0x182c2488c388e8b 0x14ec317860306b2 0x1d364ba8b2a8c17) (w 0x1fdc0c28e791281 0x95c3b5c8911176 0x14ec2f689df1b7a 0x321c3e442578de2)) (q (w 0x277c11d825710ae 0x1bc40a6853b0bda 0x7fc026425790fe 0xbd403a84130d72) (w 0x240c35f89391baa 0x1c5438c871b020e 0xc645c6866f17d6 0x236c13a841d0912)))))) (q (q (q (q (q (w 0x53443587f70f3e 0x375402d404d9122 0x1c3435186b300eb 0x934124837905aa) (w 0x122664d81da83ff 0x7fc4ae892f017a 0x92433781070206 0x1fdc3cf88db04ea)) (q (w 0x95c026814d10d6 0x1362de866710fe 0x1340ffc0730fed 0x36f40c2404d9176) (w 0xa2c30e885704af 0x141c07b889110d6 0xd645208b2b0922 0x14ec2f68e0b12ea))) (q (q (w 0x236c2de80ec8cdf 0x133444746b990d6 0x111c50c82bd0dda 0xc6435c85630eba) (w 0x224443588db04ea 0x199c026887f0cde 0xc4c223404d8de2 0x1ad44fc83790af6)) (q (w 0x267c122824b049e 0x234c13a8ad30eba 0x161c333866f90d6 0x19b443f804d0b7a) (w 0x144446d46b99122 0x199c35fc86b11a6 0x1ae443f804d0b7a 0x2fe420987b0809b)))) (q (q (q (w 0x1ce42da806b0ed2 0x35a21fcc35107f2 0x93c579404d809a 0x1ae656983510496) (w 0x14e23bbc06d0571 0x3042ab882d1a6e 0x2f5c02286651142 0x21fc43588bb04ea)) (q (w 0x1bc402686670786 0x17b431f404d9ad2 0x158c0b88e9e8aaf 0x7fe450889103fe) (w 0x20b446d879f0b7d 0x288c29a85330bbe 0x187459582568b7f 0x1d6452b827c84af))) (q (q (w 0x215c2df825711b6 0x21ac0ff80c104ea 0x13433288a110fe 0x1afa0ffc6670de2) (w 0x224443f866f0cda 0x206c278844684af 0x7fc2c3825684fb 0x7fe6b485bd0cce)) (q (w 0x95e51187911771 0xf0c12b8bd70089 0x136378804d03fe 0x68a0ffc67111a5) (w 0x21fc435882d04ea 0xc540e782f484af 0x41c00782d715be 0x110c3938ac1157e))))) (q (q (q (q (w 0x1abc35a86651142 0x190c3ae82750d66 0x2334333886b0d5a 0x3e6b4804d10fe) (w 0x3ec18b80d10f79 0x2f0217ac7390e2a 0x134433c85f107be 0xf7e39c87c50632)) (q (w 0x110e5e0831f0d55 0x13141ef85270766 0xb5c16a8901098e 0x1da43e2875101ee) (w 0x1ce435685b50b6e 0x2f40ab45b78182 0xeee1dd85b48b7f 0xffe1a883ff0b69))) (q (q (w 0xffc05e80b90d51 0x177e596885687ff 0x1876448877711a5 0x267414a80810f51) (w 0x20b40da80fb0346 0x1acc440844706ca 0x19be3ae86b50d5a 0x21d2048c09111a5)) (q (w 0x1afe439886f1d32 0x24f2173c2e71149 0x307a378c28b1b12 0x23acc8a51b1a) (w 0x1bc442b87590362 0x53409a88a1119a 0x1ab43af86bf0f46 0x4d634f8669001e)))) (q (q (q (w 0x22ba34fc7b50dd5 0x1afe35686b311d6 0x3dc45787791121 0xe2417c46f18002) (w 0x1d444938b1700ca 0xbe64788cdf0d5a 0xbe445383dd1109 0x504168438990ae)) (q (w 0x6842f481851b2a 0x1bc400181f70712 0x337c28780a5119a 0x1d7c359814d06d2) (w 0x2ec05f80a90d5a 0x160c2f788a10d7e 0x1d6445a41f7801e 0x22840fb84af0713))) (q (q (w 0x17bc356875f0cd2 0xfda0fbc00f0b06 0x217c430885b1b6e 0x1d7c09a887f03ee) (w 0x3c2c185ef0d5a 0xd946218d88826b 0x166c596823b04ba 0x53435686b30e7e)) (q (w 0x17b42e683a9001e 0x160c27386691142 0x334c00441f7801e 0x61476b825b0236) (w 0x155c5208b2b0922 0x8e466d81f70a7e 0x3c2c184e70bda 0x7de18b87da8237))))))))) (q (q (q (q (q (q (q (q (w 0xc4476b80f70e2d 0x155c52086870922 0x46c0fb88190a7e 0x17b44fb81c910fe) (w 0x46e09a800f0b06 0xaac2bc88f70f61 0x1da4462882d07ba 0x19c35488cd0e72)) (q (w 0x16d40aa80bf0176 0x228435686b3100a 0x267c42588910cd2 0x38ac2c842ab801e) (w 0x208c1b189531692 0xaac4d588b3110e 0x1ab435986691142 0x46c43f86430ef6))) (q (q (w 0x241c5fe42ab801e 0x2c9c00a869b119a 0x40c3e485090752 0xa2c03680f7020e) (w 0xf76356873f0ac6 0x74c2bc8a310bed 0x271c1ee888b1112 0xf761d8844f0c86)) (q (w 0x332c257c31108c1 0xd5424882dd0d0a 0xec405286690cc6 0xf7442b40a58a7e) (w 0x21fc155853f014a 0x3c09a853b0236 0xac419e40a590d6 0x277c67484ff0262)))) (q (q (q (w 0x17b46fc860b0c5e 0x9743b5411b91ae 0x2aac0a6811b04b6 0x139c11c80a50292) (w 0x160c2f685cd0bde 0x191c3cc411b801e 0x21fc08d853f1482 0x160c4fb85ef0392)) (q (w 0x95a08dc0a5001e 0x4c63ae86b5056e 0x1ab43af810b07ed 0x224445d82b7115e) (w 0x86c318413590fe 0x271c1d8844f04bb 0x14fc09842ab8c86 0x14ec43f82750556))) (q (q (w 0x3c052811b026a 0x8bc0e182d0814b 0xbf459682690476 0x1b7c38e86b50152) (w 0x42c69484590ec2 0x19a445088af0392 0xea42f684e713ee 0x21ac2c189370786)) (q (w 0xd5420289fa8237 0x143c22785570982 0x54c56b84f90152 0x228438686b30ebe) (w 0x7240858d9f05fa 0x17b45e583a913ee 0x9d42c18937170a 0xf0c43f811b115e))))) (q (q (q (q (w 0x2940078583126e 0x4c64f1844c8237 0x286c2e084370139 0x27644e8927001a) (w 0x1d041c984a1099d 0x23c423e858b06d2 0x103c2088a2906b6 0x2741d483b50816)) (q (w 0x1acc3af877b1096 0x190c4cf87d7001a 0x249c44e86ad0af2 0x22bc46288cd0216) (w 0x22ec302800f029a 0x21fc08d80a50cda 0x8ec29f86da813b 0x31040c289af14c6))) (q (q (w 0x7244eb85d70bd2 0x4d64668a1b0b82 0x3dc07d85510a11 0xd6c1a781b28387) (w 0x1a8420787830e66 0x2fc05d80390d36 0x22840e185b502aa 0xfd430283a90262)) (q (w 0x1dec35686b309ca 0x29dc22341318c86 0x21ac12b82350a7e 0x170409a81cf0bae) (w 0x1ad442581311436 0x1d744cf877b138e 0x231446685790c86 0x14ec302866d001e)))) (q (q (q (w 0x29408d887f013a 0x340ac8eae813b 0x2244476886b124e 0x1acc0a688af118a) (w 0x46e00780a58d5a 0x4c6457872f1121 0x22ec04e811b056e 0x4d605d855c8237)) (q (w 0x1b9c179891d03b5 0xdc18a86a70d36 0x21ac6d288430172 0x249c00681351d5e) (w 0x22bc46988ed0216 0x1ce438a875d029a 0x22ec1fa86ad0d66 0x21fc2de809d0236))) (q (q (w 0x372c03381548237 0x111c18986a31baa 0xde4125824f017a 0x19a44358ad30d72) (w 0x224430e85a11142 0x1da4469887f118a 0x1d4439f86b30e72 0x4d63ae86b50d5a)) (q (w 0x33c402580791b89 0x188c6d287f710d6 0x17540e185d70392 0x4d41ca83c30b9a) (w 0x22ec46987390f42 0x13942de858310fe 0x566128848c826b 0x46c04e800f0269)))))) (q (q (q (q (q (w 0xadc052887e8237 0x4c443f40a5801e 0x22ba052c09d014a 0x6a405d887f05f2) (w 0x19a442b88a106d2 0x1acc025800b0362 0x46c0a686ad0ebe 0x2b7a098c00f013a)) (q (w 0x73c0eb8c971022 0x2f405c89831b4a 0x23b4435810b124e 0x1c540a688af119a) (w 0x21fc35686b30e72 0x46c05283f50262 0xc8445040a59176 0x3c46282110cd2))) (q (q (w 0xffc3b24131813a 0xbd403b8b510a5a 0x21ac2bc8555090a 0x233446988910422) (w 0x21fc39c8769118a 0x267c425866d0262 0x1394007809d0236 0x2c7461f4077814a)) (q (w 0x286c2e180650626 0xae42bc87110e12 0x231446688d313ae 0x21fc42b86430ef6) (w 0x267c425804b0362 0x4c61fa84e5001e 0x113c28183bd1579 0x14fc31686310c8e)))) (q (q (q (w 0x21ac12b857904ea 0x190c4e388c5119a 0x4c443f875d0d6a 0x3c04e811b00ee) (w 0xe9203bc8bb014a 0x22bc46d88910216 0x27603b88bb10fe 0x19a40c38d231141)) (q (w 0xfe475740a585a2 0x1b9208dc8910152 0x294134862d0c96 0x1ad432189c70ef6) (w 0xd242f340a58eba 0x17a2098c6e50c4e 0x9bc0c28a190392 0x46c05281310526))) (q (q (w 0x16f42c1821d19b6 0x1d7435a87c50c0a 0x1da44488413118a 0x2e240da82d30632) (w 0x29609c87390e2a 0x9bc5fd8d170da1 0x3dc39a82df0c96 0x29442b828b047a)) (q (w 0x22445c48139036a 0x1f143b4871511b6 0x2ff2052c2b70e72 0xb5450c8563099a) (w 0x2e2409c827501da 0x1ce438a88db10d6 0x1dc43f80a51122 0x22ec00785bd013a))))) (q (q (q (q (w 0x1f640858254813b 0x112052c8db115e 0x21ac33c8dc50a1e 0x8742e680ed0bae) (w 0x8ec05283950786 0x21fc46d83190272 0x22ec00785830b7a 0x12a022c09d00ee)) (q (w 0x215c435823b1b8a 0x234c53985110272 0x1dc007887f11b6 0x11645d80450b7a) (w 0x18b204ec07711b5 0x170a08dc31f0e8a 0xb7a098c1cf0bc2 0x46e08d87350c96))) (q (q (w 0x1aac45080b30765 0x17c4137866905be 0x16a09ac2b70c5a 0x94c3d48dcb015e) (w 0x4d432582df0d46 0x8746e2800900fa 0x6d411d8643138e 0x31643a94135856e)) (q (w 0x1ac4083810304de 0x233442b89d7127a 0x22440198134829b 0x190c4e382b70236) (w 0x4e418c8447036a 0x1a8c03a82528237 0x21ac2d582d5020e 0x4c40a6821d0236)))) (q (q (q (w 0x1f1435a884b036a 0x111c35987511272 0x1d744cf8139014a 0x233435687390af2) (w 0x27418c8605118a 0x3c03b804510fe 0x1764075852280eb 0x2334469884f0eb6)) (q (w 0x1ce43e287a1118a 0xc6409c8b89036a 0x1d439c871511b6 0x11403b800f10fe) (w 0x3c444840459176 0x5bc3d785750f3e 0x7dc39f882d0a8a 0x7245e583a90d5a))) (q (q (w 0x17b44fb84d30b9a 0x383450d40758b06 0x1eec24182eb0b86 0xc4c18a86ab0f3a) (w 0x22ba03bc643138e 0x1ea407b810b130e 0x18b4227827904de 0x27632189c70df2)) (q (w 0x2960e782070b85 0x5343c48d251bd5 0x27414f80a50d56 0x2c7403b83650476) (w 0x231446685790c0a 0x236c03a86430ef6 0x6bc14b40eb90fe 0x111c17d8077036e))))))) (q (q (q (q (q (q (w 0x212c07580f18af2 0x181403a88cd133e 0x21fc00788c5008a 0x2cc02d407591b6) (w 0x284440987f71142 0x15d40b686a302de 0x16142d884110b52 0x151434385d70be6)) (q (w 0xc4c18a8341105a 0x2ce43f8311062e 0x3abc4098ad50465 0xde43fb886b02e2) (w 0x2cc1b2871104a2 0x1acc39c87a110fe 0x16f43ae86b50d5a 0x251c3de87308167))) (q (q (w 0x1ce438a887f0166 0x3401c86a68167 0xbac2da81551436 0x1eec241827905da) (w 0xc4c18a86ab02fa 0x190c4e386ad0d66 0xea40e188ae8073 0x122c3d482f1018e)) (q (w 0x120c15082790c52 0x2ef40b887bb1026 0x274128829f0fee 0x236c58e803906ca) (w 0x1ab43af87390e2a 0x15e432189c70ef6 0xbec1278038813b 0x23342bc809d088e)))) (q (q (q (w 0x234c4cf884b0166 0x231443f88db00ea 0x55201cc045001e 0x2ac1b086a700aa) (w 0x1a8c129805b015e 0x313c1d8405582fa 0x122202dc53b0a66 0x7ec01b800d04f2)) (q (w 0x26745a481a30442 0x1ad435686b303ee 0x92402a40758eba 0x1a2c0b787f700e6) (w 0x1d4416816d1026 0x21fc09c8b89036a 0x1acc39c87150c0a 0x16f402280390d5a))) (q (q (w 0x6d416d8054813b 0x204c0b6866e80ab 0x2940a6821d00aa 0x111c35987151096) (w 0x1ab439c8579133e 0x21fc46683190272 0x19b4022800f118a 0x15604e86050072)) (q (w 0x1fdc2de80750465 0x234c43f81391316 0x169c306858a80eb 0x1d6c5a886490e52) (w 0x17642bc813b0bc6 0x29740da8075119a 0x4e422389b51216 0x21fc4698319149e))))) (q (q (q (q (w 0x3c02a8045118a 0x2e1c49040398072 0x106c1b78554808b 0x21fc08588ae80ab) (w 0xd6c0a8889080eb 0x21ac06080930582 0x27646284e5009e 0x914189831505dd)) (q (w 0x29642b89d70e22 0x1ec464b82510841 0x6c44358c8f1582 0x2c5fc80a5043a) (w 0x22441e180330012 0xea4081810715d6 0x1d4439f86b30e72 0x13c71f40a58d5a))) (q (q (w 0x5bc0b687f7128e 0x27446980a51176 0x1a4c227846b1142 0x20b429f8ed7023e) (w 0x3dc46288db0386 0xe4027409d81f6 0x1d404e887e814b 0x1b0203ac039001e)) (q (w 0x24ca04eca7f0c06 0x2da434340ab9226 0x24c41cc89fa815f 0x1c9c43540b38bda) (w 0x3ae01c8456818f 0x3ee2f784811261 0x215a081c94d1bb9 0xc8c43541078362)))) (q (q (q (w 0x2942da80390237 0xe4442b407580ea 0x4c65948232823f 0x34643580d1088d) (w 0x111c0da80bb0789 0x4e42da87170e0e 0x34415b80eb1142 0x21fc45783190216)) (q (w 0xd9205dc0750072 0x31dc64040eb8652 0xf41d5410b8872 0x2fc644840307aa) (w 0x16dc08588ba817f 0x224468d88cd0122 0x231443580c10126 0x115c45084e50cda))) (q (q (w 0x3c03a80a510fe 0x34407b80390176 0x1d4052887f0632 0x15242b48a408073) (w 0x96c58686031452 0x102a03ac65b030a 0x22ba048c3c315f6 0x12c2049c8c516b2)) (q (w 0x93c1a540a589de 0x1ac2df40bb85ae 0x7c4105862e81a3 0x277a09ac6bd13ee) (w 0xd9209dc5ed1556 0x53639c87a104e2 0x68e2078c1b1831 0x16620d8c3a90f49)))))) (q (q (q (q (q (w 0x349416241c3887a 0xdaa0e7c6430d5e 0x30405e80b903a2 0x9dc13689f283a3) (w 0x1abc1a882c500d2 0x9fc16141d78c86 0xd40c78069058a 0x7ec3538dd083b7)) (q (w 0x53c0c687d50076 0x2d3a01dc0b9017a 0xf60338155007a 0x1c040a981db02ad) (w 0x143c26840678da6 0x15541b189fe82a7 0x55e26384c50836 0x1c09483c90a19))) (q (q (w 0x76e28c81fe8253 0x102a0f8c4070cd5 0x26120fbc3c31a72 0x7fe0198869145e) (w 0x81e2ac83ef07d9 0x82e3d38dad1005 0x20b446d852b1051 0x93e07b88d08467)) (q (w 0x21fc46d8655115d 0x65e0cb885684a7 0x215a0f6c1ed10ad 0x68442b41eb83d6) (w 0x6960d288568343 0x7d20ccc19910ad 0x87413141f5843a 0x7a60f4885684ab)))) (q (q (q (w 0x215a0cdc19b10ad 0x8bc42b425784b2 0x9664d68856845f 0x215a12dc21d13a9) (w 0x29b442b4263946e 0x9c6606885684df 0x215a13ccc1110ad 0x1b3442b427f9832)) (q (w 0xa8610e8b56853f 0x215a155cc4110ad 0x335442b42b19962 0xbae611885685bb) (w 0x215a176ccf710ad 0x34ec42b42ef9aca 0xbd666b885685e7 0x215a17cca3510ad))) (q (q (w 0x361442b42fd99a6 0xc8e10e84e6863f 0x215a19ec21d0729 0x3b3c42b43418bd2) (w 0xd3e3cd88568693 0x215a09ac21d0269 0x1eac42b41138226 0xda610e89ea86c3)) (q (w 0x2e621b5c21d1185 0x8741b8436f843a 0x16610e805886e3 0x1d0a1c8c3e110ad) (w 0x8743e14393843a 0xe666ab8856872b 0x215a1d2ccb310ad 0x1d5442b43ab8e9e))))) (q (q (q (q (w 0xed657888568767 0x215a1e2c76f10ad 0x23fc42b43d58ae2 0xf8652f885687bb) (w 0x215a1f6ccef10ad 0x31b442b43ef965e 0xfe64cd885687ef 0x215a1ffc21d0895)) (q (w 0x87422941e383c6 0x101661488568807 0x215a0dcc1b910ad 0x162442b44078bf6) (w 0x22604488568843 0x215a020c04110ad 0x243c42b444b909a 0x114e3208856889b))) (q (q (w 0x215a07ac0f510ad 0x1cec42b42e385c6 0xb6016885688fb 0x215a123c24710ad) (w 0x8741af44818c2a 0x3ce079885686bf 0x215a11cc23910ad 0x9c42b44898936)) (q (w 0x122e2dd8856804f 0x215a19cc21d0671 0x73c42b41c38386 0x87610e86ce839f) (w 0x215a246c6dd10ad 0x1d442b41a38346 0x124601c884480eb 0x319c17d818719b9)))) (q (q (q (w 0x28e424dc75d0e02 0x1bc2eb86228943 0xdc0e486bb0b9e 0x2464162888f001a) (w 0x91448e818f0faa 0x1c5413a83f50942 0x1c0437687390f42 0x231406c882d0eba)) (q (w 0x21fc45d88af11a6 0x124401c82b703e2 0x169c48a40378b06 0xd941938585062a) (w 0x1344242849b06f2 0x16f415b80630422 0x22ec448841b118a 0x1ad439c87a111a6))) (q (q (w 0x19b401b887f0eba 0x369407b815c806f 0x724335887f13c2 0xdc19189f705c6) (w 0xde24882b70b06 0xbec3de82510afd 0x206a037c7390e2a 0x57c416831702ca)) (q (w 0x21fc248806f143a 0x82448a406f91a6 0x1216059840c83e3 0x25cc34c81c917dd) (w 0x22bc41684111146 0x21fc0488075090a 0xf5c1fe40759176 0x1fdc20e88f109a2)))))))) (q (q (q (q (q (q (w 0xd8c2728653023e 0x290208fc6ad0e7e 0x3ec319841102a6 0x190c3bd811f0bde) (w 0x22441b185ed0b7a 0x228445d88c500ea 0x1bc0a4803708ae 0x3ee717888680eb)) (q (w 0x10d41b2831112c5 0x169465d89310476 0x2314321877b0b1a 0x1dec7178a08823f) (w 0x366408f88910c86 0x15dc01b82b7118a 0xde0378075026a 0x236a03ac43d0909))) (q (q (w 0x3b4504411f92be 0xdc43f88db0b7a 0xf7c0af8e3282a7 0x236c45d85bd01da) (w 0xf5e45d84c5098e 0xf5c1efc6910355 0x54c08f8a1d05aa 0x236c43f88bb0922)) (q (w 0x594474411f806e 0x2e3c39c87150632 0xc6408f87390e2a 0xdc43f88bb11b6) (w 0x1ef46a540378922 0xadc4bd87390e2a 0xe4422887f006e 0x47e4bd8b88806f)))) (q (q (q (w 0x54e39c8715056e 0xee2148c2510521 0x18da084ca910212 0x17542e783a90bae) (w 0xbe21ebc1c90773 0x33c463c85cd0c2e 0x70a0ffc3c303fe 0x30c45041c38746)) (q (w 0x4960928d1a8187 0xc5418981af0325 0x1c0422382fb18ce 0xf4a0c9c2750eba) (w 0x64c16b82d506f2 0x1c5435a89c701da 0x9d439c875d0c86 0x6be05b881281db))) (q (q (w 0x21fa17cc1671439 0xdc2c385bd01da 0x7b42cf826281db 0xc543fa4047808e) (w 0x1c4432182d705aa 0x16f4469870914e6 0x9d407680370b0e 0x8f42bd41ed90fe)) (q (w 0x1ef414e82d705aa 0x16f43368339105a 0x271c39c87150b0e 0x72a131c2750c86) (w 0xb1403f86650186 0x286411f82d5043e 0x236c2d58b8d1712 0x1c0435a88bb04c6))))) (q (q (q (q (w 0x9d439c875d0e2a 0x3b401b82b710fe 0x5a447440c383da 0x236c19c882d062e) (w 0x1ce438a8845023e 0x13415b80c310fe 0x1360f680ed006e 0x30e21c81690805)) (q (w 0xde0268d69006d 0x1092026c7631181 0x2602076c275006e 0x47e4f986d904ee) (w 0x287442283170355 0x161c0c9800f01da 0x64e243864c801f 0xb5419487a11255))) (q (q (w 0x91438487110e72 0x72e0b28b8e8357 0x1ec426384c50885 0x15e411a80f083db) (w 0x3b418a88cd118a 0x212c3bd866d0c0a 0x21fc32189c7133e 0x21fc007806f006e)) (q (w 0x5443928652801f 0x34c42028c2b081a 0xadc1cd896704de 0x115c6b48149006e) (w 0x57c40940f180de 0x23144488363186e 0x35a435687511176 0x124407884571142)))) (q (q (q (w 0x14a42b64151801e 0x163c26888f10a4a 0x5943fb8187083a 0x8ec5c784471c52) (w 0xa7418b87150ef6 0x20b439c864306c6 0x54445d88c51122 0x22846b4860510fe)) (q (w 0x1244078806f08ae 0xbe43de400f801e 0x1c5443f8163105a 0x3e00784910e72) (w 0x72a078c2430639 0x1fdc078882d062e 0x21fc24889a50486 0x1c5400788bb119a))) (q (q (w 0xdc3ae86ed0e72 0x28e4218857e81e3 0x54609e800f0922 0xc4411d8e0f07f5) (w 0x10c422382fb0fee 0xc5c0768d688397 0x21fc0788151105a 0x124424a89a481e3)) (q (w 0x3c466875d0dda 0x352a0a8c03701e2 0x3c424880ed062e 0x5b450e426390fe) (w 0x5c450e41cb8396 0x20b418b87bd11d2 0x1c540a882630396 0x3c4007887f0e72)))))) (q (q (q (q (q (w 0x2d4c2d6400f80de 0x3c618c88da80df 0x3b6007887f01da 0xb0c192823f0e1d) (w 0x1c541a382fb057e 0x5463ae87010e72 0x2282007c00f11b5 0x17c4293845703da)) (q (w 0x92436c87b70326 0xb5c0b283df0fee 0x2e2445d8b8f05aa 0x233400783190272) (w 0x1ce43e2871501da 0xde248887f006e 0x124401b8153001d 0x504079400f90fe))) (q (q (w 0x2415481a105e6 0x5140a381110d0a 0x1e4180403782ba 0xf0c0fb8cf10d3a) (w 0xea43048c1e80f3 0x2bdc025869d114a 0x19a4450803700f2 0x160c1da8aad074a)) (q (w 0x21ac1fb815d01ee 0x20ea01bc491001e 0x1e642088330b5e 0x21b442f8515038d) (w 0x3c42c886710c2 0xac410b80f281db 0x44400481a10602 0x22ea079c15d02c2)))) (q (q (q (w 0x3cc57b81458096 0xd2407683f702ba 0xe401b839f00f2 0x3c43540378b06) (w 0xe408381448073 0x13c4354037806e 0xe201bc037001e 0xde01b80798cce)) (q (w 0x1ab43af82f1183d 0x267c4258643138e 0x279c00440ed88b2 0x22ba079c033141e) (w 0x228434e83a9183e 0x3cc356875f0cd2 0xfdc0ae80f7004e 0x13c01c8491006e))) (q (q (w 0x19a401c40378072 0x54e1678d30828f 0x34ac64e804902ba 0x41c07981470d3a) (w 0x1e401b80390922 0x1e61eb80e0806f 0x3dc11d82a512c5 0x177c43f84350392)) (q (w 0x17b424289f702ba 0x12442c1803907ee 0x3b445a40e1806e 0x443a89ab114a) (w 0x1a7469583a9193a 0x3cc33481071142 0x2a920c9c10701db 0x1dcc1e78c7302a6))))) (q (q (q (w 0x3cc0c98439159a 0xe401b80e1020e 0x7fc01b40e18922 0x22bc22c807882a7) (w 0x44444089b711b6 0x57402380f70012 0x54c43f88a107ee 0xe407085830922)) (q (w 0x352422c8722808f 0xc456782ed1162 0x8ec0af81c919fa 0x12241ee8af71a62) (w 0x11c0d0830111be 0x3dc01b88a110fe 0x5742c180e102a6 0x19a401c849107ee))) (q (q (w 0x19a463440318072 0x9c566840d077e 0x5740a980310872 0x160c01c803707ee) (w 0x3b2018c0e10922 0x38401881070216 0x13c2488039006e 0xc601c86670072)) (q (w 0x36c0ae816115ed 0x57c67e8922806f 0x20b433481610fee 0x234c45788bb01b2) (w 0x160c19e849110fe 0xe401886ad1272 0x8f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8486484159240810315873),(7,1523767),(8,326709292092749578782299840785132305440799),(9,1950085030084861966),(12,4381532852081048213366829793575056),(13,14161666199),(17,963884132261617799),(19,1058469619772219438),(20,65289410679054060817121415),(22,69822365984778103064256558),(23,623989487689330232623090040919),(24,13893058606),(25,14698537099),(27,8043618186284040855687),(28,1523894),(29,262474420308425731350280232983),(30,100955857984391787460157451),(31,774704908217745549),(32,113812004225070),(33,3793263735438554786575352534868118),(34,9335137998014946549874),(35,72544220182543467462213747),(37,1080990366688133217),(38,8855491124144945102947),(39,1499250),(40,50029859676174),(42,58492806847479776270408966350062215195),(44,70730241085224981237751855),(45,626470506293123857329914757235),(46,119853948723275),(49,1080990368232030255),(51,1072090532207288853196399960086),(55,4132543590057722085416),(56,8671005662968670707846),(57,3154370577),(58,9335137998015282405521),(59,7342539320412397334309219953238056),(68,1035930730042179630),(70,76473450488742895968469198),(71,856730678146176996341057290266),(72,1139543212648259791),(73,103371644061172647355605014),(74,103366643761299),(78,76473450479735144071774322),(79,557138910998603162567362822279),(80,527418073891008798754985894024),(81,111829881547431942942285874),(82,103366515276326613540888598),(85,968390482010407057),(87,76473192157763569783898250),(89,9335137998015282413767),(90,1139534413333717165),(93,175929444196393),(95,3724368744993824620565539639617852106329964558),(97,626470506330017338876505251887),(99,1288129554824814618),(100,64987511238522682488291475),(104,1288072927828500487),(105,30239791308823),(113,129205166882862),(114,8302021239699354017990),(115,391858252256043039),(117,8389001261),(120,16911933499),(121,986402130129838214),(122,6936818029516498550830),(125,7261657297508378042974403312410671),(127,9297870661063897899023),(129,9335065929974676054216),(130,50029859618835),(131,1053944579668107310),(132,170158797699032443898833092262104473526299),(133,9298244509318107635919),(134,76473450479738445626982515),(135,27202970889757340920266758),(137,71031291808886434852552750),(140,1139513522344140947),(141,100063208792087),(142,5111746641952959591896167779786782),(143,4125806660891980966550614464600133954858975238),(146,1058466322848145555),(148,8670956120620299018355),(152,104580385084589264463347743),(154,9335137998015013797935),(155,123709286916303),(156,8389091376),(157,5132046387855539010158663564656784),(159,123159933321296),(160,139102986379445),(161,5760432135305891039584357900853274),(162,1080990369439998086),(163,1761466),(164,139104395567159),(165,121508719665298),(166,4169423581152033759280),(168,309519466347278630025425158182),(170,157232243359758),(171,58492806419150407278871016666615701583),(172,508960090381287441),(173,123159933755548),(181,1080963428250787993),(185,1288055334031802385),(186,21476286520),(189,13578424996245335941165),(190,222104838832168),(191,123159933321309),(197,827020116169976890161529176111),(198,463901001343385614),(202,70730646931578211273465906),(203,100616656707630),(204,92919940833326),(205,127004935774254),(208,100616522227758),(209,8486434630092149047342),(210,127004801294382),(211,8855491084563197567006),(212,554663031952743786334015184918),(213,4612194984565754224687),(215,83568722632727),(216,914293953456300074),(217,108816532138533191454097478),(220,1035930730847363118),(222,1053962164941479950),(224,14832771169),(225,1085481321864765486),(226,8892172917275247042606),(231,792663774342791190),(232,23576710133417695275835402),(235,2332742040212813377453618920415254),(236,60149737269758787654810196241998233606),(237,106394770366087587490807905),(239,102815948431406),(240,307043890308155370335036063782),(241,1085496718316118062),(242,842266599142613106),(244,102815813951534),(245,129205167022126),(248,37480722275694266527842365),(249,12765664863547799822362),(250,1053936882281431087),(252,409870999954382877),(257,1360130521329647633),(258,87421711769734),(259,5111721881942952907784005731754071),(261,56829162284100301369451494536578220087),(262,6899883954540231516183),(263,68725986533402),(264,131956429406296),(268,47832447049742),(269,128658296430691),(270,626470506330044350028774793263),(279,97318256042030),(280,96768433111086),(281,12987642848257789526113),(282,61484056214734356912435675570136080428),(283,463918595677175822),(284,1062978719373680686),(288,11437499269896189689875),(291,71032730817071915744944174),(295,698121170335785047),(297,940939013525975979601892892701),(298,797231703320035375),(299,97318121644078),(300,102816149495854),(301,833263249386504239),(302,13651644583309428277298),(303,1288079526508879883),(306,106394770294026689950908432),(307,8634058125027982229642),(309,119857236893723),(311,11409891374),(312,1049465718582886446),(313,86441775180667284525031438),(316,1085495618804785198),(317,118210050646062),(318,123707272863804),(319,1035927981262946350),(322,102816485367922),(324,102816619585650),(325,43433863667738),(326,9003069574291767058546),(327,819754100241612915),(328,123705729359921),(331,517972787999858726),(332,85768014127131),(334,53330273763357),(335,6899902023371278147630),(336,76473192009122788559372335),(337,102816753819818),(341,1139543212312338478),(342,8043708243432174264408),(348,62125561339918),(349,3579082731497176948765),(352,47834259308566),(358,842273747041992855),(366,765704855117422638),(367,2103172047373022330904),(368,4026982425),(369,1058472368484212782),(370,1441182120482643985),(371,70730425570698803507068954),(373,71032730812578761746235438),(375,500184299868538469886584078382),(377,6789226075724130082862),(378,96767157788718),(379,792376532571739135308892430362),(381,458800),(382,96768365748270),(384,100617126207534),(387,4612203994514123972650),(397,11585073224685896048666),(399,846779545893888046),(400,594273482779907746401180377119),(401,76473450479738993033240623),(403,62129386946608),(406,1008926173768196176),(409,103916399558813),(412,792358098593123117675305656367),(413,17780392067639157665472765989098807306),(414,8670987648569691291695),(416,1085468126920122414),(417,1450040),(418,11811536939),(419,21475328056),(421,21475295280),(422,4169432588352093814832),(423,6936818045460759494702),(424,2080555022),(430,37783175096029308653264927),(431,72544035498868365467181078),(432,6936818037214422122542),(434,491568),(436,8633918497493259206703),(437,70729060223369592003510319),(438,12027736552154121953286),(439,797231153564221487),(440,70730646913613844368941103),(441,34155733486820580630077454),(443,8560329705973458714759),(447,116562125734033),(448,579422739617679909790434885779),(452,7018293146509753131294524483231770),(456,1058448728715903022),(457,76473192009125537338515503),(458,8633923006042299793455),(459,1062963870932803631),(460,1062978719843835950),(462,100065759387671),(463,9298240006267967594703),(464,132502560841774),(465,132503030603822),(466,1139539913509019694),(469,9335137998015013806126),(472,8634067138824709456076),(473,132506654679086),(474,1058470171138678830),(475,58830448975883),(476,581900129045392941349270601788),(477,8080110801832988893206),(482,76171219020335034714685486),(490,1441281085924638766),(493,936862529195171882),(494,132502493650990),(496,1085494515199189038),(497,9335115471219240378523),(502,851283145722650670),(503,72844680538322124657705006),(504,1139543211641364653),(505,102816485187731),(508,132503232192558),(511,76473450479735695974989871),(512,70730646931632084994351118),(513,76473450479729094610018351),(514,70730646931628243549503534),(515,9298240006267967332398),(516,113813010128967),(521,1585335794821357645),(522,4888640139939974774716667597815977),(528,1058448726903808046),(531,29319808788890782911373334),(533,3154452505),(534,8855419053355559485469),(536,3758481425),(537,517972787932028935),(539,50032745373715),(541,569514684466311547505743290383),(543,14026547292),(544,76473450479738995181224081),(546,72542264476315556633788463),(547,491576),(549,9334894760748007702574),(550,842267148361449518),(552,1548344),(553,132503701921838),(554,34760565381073707878440974),(555,1761394),(557,1053962173465280683),(559,83016886444082),(560,1450044),(561,9335043393282626437235),(563,9335115471219240435867),(565,120410819158130),(567,35364179619045444489150503),(569,120410684416114),(570,1058470170803527726),(571,134704470073458),(572,102815948292142),(573,8782565635006407006921443971874822),(574,127005002620974),(576,1085495067505139758),(577,112443752373284640605503538),(580,132502292406318),(581,8486488665038924070958),(582,8892258476313794568207),(583,4575283464424284102703),(584,1523870),(585,70729761325728686972256298),(587,12766061198457352970266),(591,129205167005742),(595,1918682085887265816582),(596,139104664068210),(597,846820507706706249576388157522),(598,1540279456911474710),(599,1548465),(600,1540278906820018198),(601,963870386419859479),(605,16106618927),(613,123323420671523352381849625),(615,3283907800872843280408),(616,6510313552),(617,1139543211977056371),(618,842271545871089778),(619,1058466873409265803),(621,436899747295887408),(622,129205166981166),(623,9335137998013873062076),(624,9335137998014879834326),(629,569518308734706944349917405206),(630,15533140358010034118678),(632,123707273125945),(633,15705333875),(634,1515580),(635,1558296054712582170),(637,34457595853725325345546271),(638,8154433776309922652310),(640,66196584600564703477981299),(642,1135033560404377661),(645,134705409581170),(646,8080637785666051260531),(649,9335137998015013806219),(652,138553499271261),(653,1824008982483238941),(654,86446866914381592246206495),(655,1585320400987488281),(656,9298212941231439978587),(664,8302030249097900458191),(667,10994750418568285085706),(668,121510733349021),(669,1139543211574403187),(670,7896026206101379940491),(672,9664135215),(673,124808731189362),(675,8301962674750175240207),(677,1013430326775996573),(678,1135028616763613340),(679,118208171557011),(681,106394770212927811797917783),(682,1585329197751697487),(685,12765628834750780792858),(687,13356005721448724906026),(688,193520556802136),(689,43433863667734),(690,76472675612894111827583091),(693,193520556802128),(695,76170960693846113145217111),(697,14161436786),(702,134704335839346),(703,10670538768),(705,15436898419),(706,1657386792527724592),(718,871585957584318149998381113431),(730,2080587798),(732,1085495618737660072),(754,30830486416546749686562822),(757,481935743771099215),(759,9335137998015014060238),(763,517973337956999210),(764,12685066392),(766,72544293987523164351414387),(767,563012082338488349),(768,1135037413930401981),(771,70730646931628243616350342),(773,76473450479735144071774323),(775,16443400306),(776,16443138162),(777,57494912166266088324436146942078345242),(782,131955220144159),(785,1657386792527863825),(786,76473413581726355199197299),(791,1139543212648005808),(793,16443531378),(794,1103499570611110003),(796,30790016974870),(797,9335133493865563725938),(798,129207784136843),(799,1139540462862499955),(801,420),(802,68312389427989571186147442),(807,9335156015710917484658),(808,424),(809,1139540462795399282),(812,1008927827197239452),(814,1103502317779632242),(815,1053969871657287846),(816,940872212995096054234085949512),(817,579422437386274564424498511987),(821,126458199982195),(824,1585380326116171868),(825,69520835199859387263082518),(826,1139540462862540915),(827,1139543211641512051),(830,175934075502640),(837,175925820301337),(838,12215058480),(839,9334894775044209459368),(842,62128917250127),(843,1441220607818981405),(845,213856219643910),(846,1035945575932575878),(847,579425459663894030720105799722),(849,213308745809960),(850,270242369075757070),(851,222652312666118),(852,224851335921670),(853,224853617901608),(854,428),(855,3449143),(857,3514655),(858,3547451),(859,247724370334785558),(864,9335038901779036323954),(865,1657439569421631536),(866,3514653),(867,6936818046562150465651),(868,47832447049754),(869,1080987068153249904),(872,63779392602162),(873,3547423),(874,486447589735653418),(875,10537345040),(877,10469466160),(880,3186987),(881,12215058492),(884,517972787932479526),(885,70730646877534465519370282),(886,3547439),(887,1585335794821455960),(888,57493776311710574947534993040299794519),(889,806231754809622662),(891,8486511200081974345862),(893,14020579407059124715549),(894,950359589014364275),(895,1585329197751697425),(896,3547447),(897,8633787858466026315806),(898,1135020366264647741),(900,7583760431),(901,1139543209493766259),(904,7583793199),(905,1139543212715114672),(910,3547457),(911,3318087),(912,1013424829015400495),(914,130307833077937),(915,1288077325875011610),(916,224306009833544),(917,12766155774049124958234),(918,68725987041368),(922,871547570167794836699942813721),(923,34456636623030742931537938),(924,413),(926,76473413581726354863652979),(927,3514703),(932,1548336),(933,1139540460647653546),(934,9335137998014544150709),(936,3514711),(939,13356005721448725102666),(940,7018268385895135562577349572223002),(942,432),(943,3514715),(947,9335002864184515059827),(950,409871001766641678),(954,8486322008206566809616),(955,62127708954655),(957,3449191),(959,7018293144695921571928420030791706),(960,62871780418786778531545202),(962,579425459774628592790428836040),(965,1053957225595887754),(966,1360112928807854094),(968,1013431426891784399),(969,1139534415481356442),(970,9335106467318923386994),(971,53332421509149),(975,113259361591311),(978,517972787932512298),(982,1892438),(983,1085491220020134095),(984,1837521980254511180),(985,8892344074404871397580),(990,175925820325917),(992,26391433527334),(998,131955220553820),(999,9298244509318241452204),(1000,8855256894083166822423),(1002,463901001410535438),(1004,138553095626845),(1006,12618554794363857715222),(1007,83566574952471),(1008,1139540460714754163),(1010,9298244509318174343337),(1012,3210102802481504575514),(1021,972895731106496535),(1032,175925551767569),(1037,9664602172),(1042,12987588745134581932049),(1044,1585380328196546652),(1045,6936818044912748806259),(1047,1135026963334570077),(1060,9335137992516986142927),(1061,3416427),(1065,131951059410991),(1066,986406529451417754),(1070,9298167906338033238046),(1086,76473450407667105478910067),(1100,12987642854858214735969),(1103,1067473522573025395),(1110,851280397144834163),(1116,50583642456090),(1125,1585320401255915597),(1128,517964540790104090),(1130,842273747041992818),(1132,579422134970316159343226077299),(1134,12322934001327489499206),(1135,132505044328583),(1136,13893189833),(1137,1612416773058781282),(1138,3383655),(1139,1103481976277581939),(1140,175931524612143),(1143,103366643605651),(1144,6510280784),(1146,8634062628074497925234),(1149,9335137990317962666160),(1150,71031291804385585078034547),(1152,8080367511959618904086),(1154,1914091971287842864),(1156,106394770266968805148909648),(1157,3481959),(1158,1072090531616993043387986993181),(1160,6899902032168378056819),(1161,116562259992721),(1164,11142297321521979711530),(1165,1103501769634365555),(1166,175929444204591),(1167,9334894774494520754291),(1170,91819892490375),(1172,50031738830877),(1174,481917599077490714),(1179,1139543212648317130),(1180,3514721),(1183,3481935),(1189,69519064483545852848431127),(1190,139103322218696),(1191,1139531116141191322),(1192,3481903),(1193,3959816221),(1195,120407194820742),(1197,8265082711149895884847),(1201,9335137998015282348220),(1203,11812552750),(1205,8389001245),(1207,87421442547760),(1208,100949106358957873603944487),(1209,123159932805149),(1212,120409073901718),(1214,102815008776326),(1215,102815008735371),(1219,1139534415481421978),(1220,3416411),(1222,9335065932723656458447),(1223,343),(1224,842273747042099354),(1225,517963990832963606),(1226,68725987041360),(1231,416),(1237,8634112177563386011744),(1239,1085497268004847784),(1241,132505715417264),(1243,1135030266030686301),(1246,127007553347719),(1248,846816880043695580120248672326),(1250,596758434119240261596547211430),(1251,3449203),(1253,76171219020333935068840108),(1254,120410483581133),(1255,76171219020333934464827560),(1256,8634062630277010899082),(1257,10551947485560401289245),(1260,716157562165182554),(1261,990912328639144095),(1266,131949046661206),(1268,102816753819802),(1272,1918659564040838266886),(1273,32340684347767820887670790),(1275,1139543212648317098),(1277,1085497268005109960),(1278,70730241089747271422206090),(1280,835670),(1283,86446460955412531392208922),(1284,933974),(1286,130307833176253),(1287,100615985488010),(1288,123709622509772),(1289,114363102060679),(1293,58830449360938),(1294,10201014327),(1295,132503030833198),(1297,123709890977992),(1299,986406529787338887),(1300,132505379938511),(1305,13208332681418425950255),(1312,1139544862318485724),(1314,1859767),(1320,7933045819780329840787),(1326,3481963),(1329,139104060407989),(1333,132506252378321),(1335,846853145309220564801958363154),(1342,8486186851289478258712),(1343,1139539913039519898),(1344,1139544861244612796),(1345,6715263390866586460175),(1352,563003285842837578),(1354,175930249510941),(1355,9298244509318241714380),(1356,1135037413930541228),(1357,986391685037965471),(1358,9298244509318241820880),(1361,12765709902292852490266),(1362,936862532618076299),(1370,13577312604388730871887),(1373,21475328048),(1374,9335151511563212128460),(1375,11437373169657520209951),(1376,1288077325875011598),(1382,132506252337354),(1388,1058466323049701515),(1396,224858516987944),(1398,1288072926217846801),(1399,87421510426759),(1403,981886983818403975),(1409,792726998207307791),(1411,34759974995184208725999622),(1413,103366957998188231465033759),(1424,1058449279075737739),(1425,1049465170840576134),(1436,1085497266528706761),(1437,132506990485680),(1438,1819522973028483112),(1442,130305953980587),(1443,1378133375638200343),(1453,1139531114798792861),(1454,132506990739537),(1458,9335106467319728660618),(1459,8080516178031825715357),(1462,990912328974688403),(1466,9298244509318174744777),(1471,109412029908202684592807978),(1472,31737512876698645807292456),(1473,12618090908207934595091),(1474,1085496717980852429),(1476,175930249535544),(1479,1441235450152321079),(1485,1058448728715944075),(1487,8634112154473641828406),(1489,130306826453197),(1490,1080987069696835665),(1491,986391685037899935),(1498,569517707961641409315949715604),(1499,986399382491603098),(1506,9298244509318241714379),(1507,8634062628076712550547),(1508,702640715096104976),(1513,1630397080533745738),(1520,114363102470279),(1522,1441220604195102737),(1529,132505044304017),(1531,819742553087066140),(1533,1711543788650594357),(1534,213308745850927),(1536,1824007878944710662),(1537,222104838873135),(1538,193520556769360),(1539,102816485294234),(1541,1139531114798727325),(1546,824256598410469415),(1550,981868287690743863),(1551,12765664862997775466522),(1552,1053962173465280650),(1559,9298086833846011830353),(1571,132503030800430),(1573,98416425255046),(1574,120410416431258),(1576,307042983687456023622700843014),(1577,1396146123604959254),(1580,31131758528153741401669642),(1581,995415378242396298),(1584,164380478373928),(1585,8634058125025498710151),(1586,1013430876397707463),(1589,1080994218401956011),(1591,963870386017198219),(1592,13892198475),(1597,1053963823470960778),(1598,1049465171377447046),(1599,1035947225669755014),(1603,927828394320977935),(1604,12322888959833724805134),(1607,12617969311018801094687),(1609,1085496717980688557),(1614,1035945575932190859),(1618,102815008759955),(1619,986399381686542483),(1627,8264857502583775559738),(1628,1085495068646342832),(1631,118208171556999),(1634,9335151511563211866284),(1635,1139513522210095274),(1638,13893214406),(1639,79167991570447),(1644,1139540462124204220),(1646,11140472878),(1647,6510313560),(1649,1085491220020134100),(1650,1139544862318485692),(1651,1099002567986659442),(1656,129207314809039),(1657,131957033410728),(1658,76171219020333935337275560),(1660,123155503587415),(1661,8892344070006086434985),(1662,123159664853081),(1664,8892344068353730928655),(1666,1053962173465305226),(1667,100615985512595),(1668,132506252337350),(1670,8892344074404670046384),(1671,7600878300365559554063),(1677,129207314800794),(1679,7600761199081552486428),(1683,9298194954321929101383),(1685,70730646931632093517660294),(1686,8855504637149830373548),(1688,11409866798),(1690,1139531116678127770),(1694,1058472370632253579),(1696,846818694760842776950768074774),(1699,1035945026109628550),(1701,15100796956),(1702,76171219020333936411238600),(1704,100615985512583),(1705,1139540463198101692),(1708,842273747646120104),(1709,986391135013560455),(1713,554662426383223026768455827592),(1716,1892466),(1718,846779544954421395),(1724,114363102224523),(1726,175929444237359),(1727,1139513522210095258),(1731,8486430115490425069607),(1734,8265123242997524987979),(1735,287),(1739,1630433370859986986),(1740,126456051392551),(1741,1837530227665338408),(1745,6125438744705404038538038238920710),(1749,118207768879242),(1753,1053968768118448202),(1754,1711436585126035516),(1756,747805852612901954708832616486),(1760,102816619421843),(1766,1085496717913841871),(1769,123709756661965),(1771,9335137998015349260457),(1773,9298194903193631940710),(1774,1013430876934668495),(1784,1823983689688825871),(1790,1085495068646301872),(1792,129206173704365),(1797,1085497268072161425),(1802,123323641973908741550309414),(1809,9298001285247925452954),(1811,8043744286519219970071),(1812,11812519982),(1813,3288653839),(1820,131947905556497),(1823,12215058489),(1830,139100906021032),(1834,9664077871),(1838,8265136755452319170704),(1843,225330477396380492665574211590),(1846,981871590655615111),(1848,76472638732920062094139546),(1850,134702188298408),(1856,102814874558598),(1858,9298240005716868702286),(1859,1842003587367272488),(1862,9298244509318241558704),(1864,104576031436796394391986205),(1865,100953792367916138141245487),(1869,108203104088588605979025455),(1870,128655343083563),(1872,113259362132049),(1879,1499222),(1880,1058470170803527819),(1885,842273747645841542),(1888,113259361722383),(1893,1360149213027319846),(1897,6936818045460759527558),(1899,1139531116342124698)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2460f80f71a0d 0x34f434e83a9115e 0x160c19e86691142 0xe424886ad0ebe) (w 0x1404f40798062 0xe424880790006 0x11c0188583067a 0xcc0928008808f)) (q (w 0xe4023804e80f3 0x9144a98d4a808f 0xc445d887f11a6 0x27e01c804b0922) (w 0x3663848c151d95 0x3a74466892d04d2 0x57407b887f11a6 0x1d74376809f01b6))) (q (q (w 0xe424880470062 0xea43d2804e808f 0x1e5c0a18560813f 0xa743de85170202) (w 0x1ab449c86c5062e 0x27ea070c7390e2a 0x20b2076c40b1b2e 0x4457820501c2)) (q (w 0x21fc03c88bb01c3 0x338a080c4910072 0xe1463f83550a9a 0x10340b180c30cd2) (w 0x1e40808439009e 0x124401c80470062 0x2764683800880f3 0x40607980e08187)))) (q (q (q (w 0x74c334809f0d39 0x2a9204fc8b51166 0x21245b287dd0152 0x19a44508c7f0f5e) (w 0x2b34206804f06b6 0x11c04f84390216 0x21fc08086ad0ea2 0xc4248803900f2)) (q (w 0x3a743c687f680f3 0x58c6e68af6813f 0x204c121896e8203 0x104421e851f0fee) (w 0xbda088c6ad1272 0x1034059801f01e2 0x36c0ae887f01ee 0x1c54023849100f2))) (q (q (w 0xe43ae86b50e72 0xc444b188bc803f 0x4444ad83650272 0x228446f8031003e) (w 0x574080887f0cd2 0x124403c803901b6 0x3b4466401f808e 0x228446f81111d3a)) (q (w 0x1e402384910cd2 0xc400f899f1096 0x3b2059c87f0072 0x3a7446688bb0872) (w 0x237c4cf884b0166 0x1e40238031003e 0x1a9200fc0390cce 0x2f1420540318622))))) (q (q (q (q (w 0x1e600f8890808f 0x188c09c81f106c9 0x131c0b287f704a2 0x1a5467e887f098a) (w 0x1da43d0867100f2 0x19a4450801f0e72 0x2ce2de84910072 0x3b633381070095)) (q (w 0xe407680b311a5 0xc5416f40b39176 0x6ec14d887f0992 0x1c243888695064e) (w 0x228400780790836 0x3e0598245028e 0x1e620d82450299 0x3e45d800f11a5))) (q (q (w 0x3c0b182910db5 0x2242007c49110fe 0x3c46940938126 0x2ce0b48490801f) (w 0x3b60b082531059 0x4e45c4823d0e69 0x40620984ca81e3 0x57406a8501141d)) (q (w 0x38a40d089570cd2 0x124400783a10746 0x22ec070887e81ab 0x38a401c81a101aa) (w 0x35600784910746 0x311c0c283e302b9 0x24dc11c813b141e 0x7c15585ed0bde)))) (q (q (q (w 0x22ea070c00f0922 0x7c39c87690aa6 0xe4334815f1142 0x224420e857e820f) (w 0x1ce43b4813d180a 0x33f445d82070223 0xe400f86691142 0x226445d4107820e)) (q (w 0x41a092c01f0ed2 0x35401c858301c2 0x25c437440e18922 0x1fdc1b1829d083a) (w 0x21fc44888c5105a 0x7c328893f119a 0x57c33488a11176 0x4440bc41078072))) (q (q (w 0x19a467e88bb003e 0x35407081070072 0x10ac07840d58922 0x21fc448881311b6) (w 0x1ab449c816501c3 0x3c09a87390e2a 0x1fda078c01f0b06 0x14241d4818b17ca)) (q (w 0x8cc41481170a1e 0x1c5445d80f110fe 0x1ab439c873f1272 0x7c2c1800f026a) (w 0x2aea078c49101aa 0x171c03b83ad091e 0x15e42fb842b0d16 0x231440988cd1d3a)))))) (q (q (q (q (q (w 0x1814336887f1122 0x297439c8715001e 0x3840b2801f0ca2 0x1c54356893902ca) (w 0x27a03bc01f0e72 0x236204fc01f1d82 0x1dc04f40e18cd2 0x3c43ae86ed1176)) (q (w 0x3b203bc49101aa 0x1d7435a87390f8a 0xc8c37888cc81db 0x22842c1800f01da) (w 0x7c356875f0cd2 0x49201bc039006e 0x1ce42c1800f026a 0xdc04f88bb006e))) (q (q (w 0x1dc3ae86ed1176 0xe4333849101aa 0x124203bc0b3006f 0x4a4061409f82c6) (w 0x3222059c4e5004e 0x1ba40d98e2b0832 0x1e2405988cd0af2 0x231435588a106c6)) (q (w 0x93412482db0cd2 0x111c333893f1216 0x2244302865112a6 0x204c03b87f7003e) (w 0xe40b1882d062e 0x124401b800f02ce 0x90c36d40b390fe 0x21fc3fb80b3013e)))) (q (q (q (w 0xda059c03700ee 0x106428d4037813e 0x5f446681bd08aa 0x8ec0da85ef1606) (w 0x1ef412981c903f6 0x1d7c18d892912a6 0x20b438a87c50d6a 0x1ce43ae86ad04d6)) (q (w 0x3c2c188c5006e 0x22bc00f889110fe 0x199c03b87f70166 0x349c374400f8072) (w 0x13a00fc8c7119e 0x2402007c039001e 0xba4007403799fa 0x6dc5c084ce8073))) (q (q (w 0x14a42928585071a 0x237434a855501de 0x22ec416841b156a 0xf5446988911c7e) (w 0x1c543b487a1127e 0xf0c00787390ca2 0x17542eb8c0b0752 0x7ac2c18399080e)) (q (w 0x7ac0204077801e 0x55c450409f801e 0x27c448869508ae 0x16f427288d31176) (w 0x194449f87390ed2 0xc4423083ec8167 0x3c0f58309061e 0x1dc05988c48187))))) (q (q (q (q (w 0x7ac1e181a280ef 0x95c5d240b3801e 0x30c3d08d590b0a 0x3c11d88d30e72) (w 0xe942eb82310786 0xe6412384070baa 0x3c03b81eb0b06 0x2ca03bc077009e)) (q (w 0xf0c23a8583009e 0x239c66240b3801e 0x1344208840c8187 0x17f4738863f0a1e) (w 0x3c335894f1a6a 0x17f427f863e81ab 0x195c1bd8a27081e 0x4b4662873d0012))) (q (q (w 0x3c0f481df0606 0x3b406a88ba81db 0x19c206ac0770cd6 0x17dc2eb863f0a1e) (w 0x34d446287390ed2 0x18fc28787cc81e3 0x23140e485f70bae 0xc0c662873d0cae)) (q (w 0x3c0e488d301e2 0x4419088c481e3 0x22ec07888a1108a 0x77c03b80d5119a) (w 0x1040074011801e 0x118c663818481ab 0x122c3fb850f05ba 0x3dc0968aed0aaa)))) (q (q (q (w 0x247c0448891108a 0x1b4c39c8769001e 0x35445d88d30eba 0xc1c46d40118022) (w 0x234c0e480f1918a 0x1dc0208107919a 0x20b2020c00f0022 0x22ec46d81210bfe)) (q (w 0x3c08380891122 0x1dc008804111a6 0xa7c37e89d08023 0x1060078c07061e) (w 0x3a088c307108d 0xa0c00741178502 0x4a6142800e824b 0x3a09ac331001d))) (q (q (w 0x79c0074139865e 0x4f60f7800e8277 0x3a0a1c1eb001d 0x4bc007414789aa) (w 0x4b6096800e825f 0x3a090c121001d 0x49c007412b8256 0x536182800e824f)) (q (w 0x3a08ac115001d 0xc2400741238246 0x55e186800e82a7 0x3a0c5c30b001d) (w 0xc3c0074193866e 0x6ce01c81dc8347 0x3a0dec289001d 0x7a400741c783be))))))) (q (q (q (q (q (q (w 0x74e143800e8397 0x3a0eec2ff001d 0xc0c00741df866a 0x7a64be800e83cf) (w 0x3a0f5c259001d 0x25e400741ed93d2 0x7960f2800e83df 0x3a04ac095001d)) (q (w 0xa8400741f1853e 0x7ee5d3800e83ef 0x3a0ffc039196d 0xbac0074205994a) (w 0x85e01c8b46840f 0x3a11cc4dd001d 0xa8c007424988f2 0x9466ac800e849b))) (q (q (w 0x3a129cad9001d 0x23bc007425985de 0x9ae653800e84c7 0x3a13ac0391b71) (w 0xc7c00742819afe 0xa161f9800e8507 0x3a087c039021d 0x3a0400742879c9a)) (q (w 0xa461a7800e8513 0x3a089c113001d 0x3b4c007429d92fe 0xa866e0800e853f) (w 0x3a151c361001d 0xda400742a59c46 0xac61b5800e8553 0x3a16dceb1001d)))) (q (q (q (w 0x1b1c00742dd91aa 0xbae415800e85d3 0x3a176cb9b001d 0x276c00742ef8722) (w 0xbde5e3800e85e3 0x3a166c2cd001d 0xe4c00742f996ce 0xc0e3a5800e85ff)) (q (w 0x3a182c333001d 0x19740074309872a 0xc361d5800e8617 0x3a187c3c5001d) (w 0x127c00743138f02 0xc5e4c8800e862b 0x3a18cc8fd001d 0x2c84007431b8bfa))) (q (q (w 0xc7e5b6800e863b 0x3a190cb5b001d 0xfb400743239ab6 0xcc601c890c865f) (w 0x3a199c3ef001d 0x244400743359ada 0xcf6649800e866f 0x3a1a4ca9b001d)) (q (w 0x247c007434f8c8a 0x2d605a800e86c3 0x3a146c28d001d 0x101c00741b98372) (w 0x10e021800e86d3 0x3a1b5c3f1001d 0x71400740238046 0xde6210800e838b))))) (q (q (q (q (w 0x3a071c0e3001d 0x301c00740898112 0xe4e225800e8723 0x14da1cac44d001d) (w 0x114c00743998072 0x3d607a800e8737 0x3a1d0c54b001d 0xb4007427b84f6)) (q (w 0x91e123800e805b 0x11ea1d2cebb001d 0xe427d43ab8072 0xefe289800e875b) (w 0x3a1e1c51d001d 0x46400743c58d1e 0x76601c81d88233 0x3a1e9c48b001d))) (q (q (w 0xe401d400f841a 0x83601c87368077 0x542033c03900cd 0x9bc0c240398072) (w 0x20c5cf863082a3 0x542040c0b90102 0x222a124c3910492 0x9be46788270bfe)) (q (w 0x3b5c635857d0d11 0x64c190853f129e 0x3a1c19843218242 0xeec41687b10176) (w 0x1ce438a875d0182 0x17142ed85dd10d6 0x115c45088e10752 0x194452e894f0d82)))) (q (q (q (w 0x115c06388a08663 0x724466833101ee 0x234c3ae86d30642 0x1dc00888451176) (w 0x51c239834e8643 0x157c46d4331872a 0x194452e83bb919a 0x313407b80c687ab)) (q (w 0x211446983d50752 0x1d7436984571142 0xc840e4801100ee 0x21140608672818f) (w 0xc8645084e510d6 0xc821ebc25705f9 0x44063832188ae 0x4419040c781aa))) (q (q (w 0x19a40114011818e 0x382190c145018f 0x38602580050396 0x21121efc62505a1) (w 0xf7c1f1c0a90b6a 0x38407b814d03ce 0xf7e02581a1038e 0x38409080f104dd)) (q (w 0x13c0e488d307be 0x4403b83211176 0x12c0d08d3080ef 0x4600880771176) (w 0x61418f8c4711f5 0x1de1cd81350cd6 0x14e421a85b30901 0x6c434e40e1863e)))))) (q (q (q (q (q (w 0x61407088c5119a 0x50c0e4839b0272 0x32437140e1872a 0xa94157866b08e2) (w 0xe5403b831101c2 0x141a03bc0110316 0xdec232840d0382 0x31341de83590cd6)) (q (w 0x1de008807711be 0x21144628b0b1121 0x1422064c8a110d6 0x6141e68c4711f6) (w 0x72c0a181350a76 0x2edc6a6835881c3 0x614623830f0b66 0x50c4e884650272))) (q (q (w 0xe6c0c580e10396 0xc4423089ce81e3 0x60419f41b18286 0x32407080f10362) (w 0x274422786ad0ea2 0xe6c0c588bb00ee 0x1de0a181cb0022 0x217426187fb0b69)) (q (w 0x1034232841111e2 0x19ac513837b06b2 0x21f445d801111be 0xe6c1ee88df030a) (w 0xacc6b140f18022 0x13f400b86850282 0xdd417a89b31c52 0x240f3887d0cd6)))) (q (q (q (w 0x4409081cb025a 0x5061d18176802f 0x5e0088121002e 0x5c0bbc3dd0309) (w 0x4b400480110736 0x1e7c0aa40178396 0x273c0d8c3a3108a 0x441cd801707ba)) (q (w 0x24078875d0da6 0x79c09081cb025a 0x5e03b814301ee 0x28a446f89cd06b1) (w 0x1dc4c780c880ef 0x113c239846b0012 0x115c0e58011069e 0x7060a18581002e))) (q (q (w 0x614235847719cd 0x23203bc3dd00ee 0x61462387130cf6 0xf5c4e7408d8952) (w 0x339c04685530746 0x115c45080c9089e 0x1ce43b4812103ce 0x2403b86ad0ea2)) (q (w 0x5c0e581c1025a 0x50c008839b0b02 0x1dc503886080ef 0x70407b875d0da6) (w 0x5e00b84571142 0x31341d481431b65 0x97203bc017029a 0x27442278643138e))))) (q (q (q (q (w 0x9a40e5814300ee 0xa8a03bc017029a 0x77403b814707ba 0x440e58017029a) (w 0xc44230832e802f 0x8ca03bc1530346 0x2aea046c7390ed2 0xfe44b340c98e3a)) (q (w 0xe440a841c18252 0x12bc4b341518736 0x1acc0d84233802e 0x8cc00480f10d5a) (w 0x484097812d12ce 0x5c008815101ee 0x3c40e0807681e3 0x91a00bc011002e))) (q (q (w 0xbbc16e83330b06 0x68416840f18286 0xcfc126800906f2 0x287c1288153050e) (w 0x3c4097812d12ce 0x3c60a1834105f2 0x6140cb8c471c51 0x3540e383a50502)) (q (w 0x273a0a8c033018e 0x71c0a88e29032e 0x5c00880f101aa 0x31c148831108c2) (w 0x9ac46c4151802e 0x14ec0e580e1079a 0x70418b82308383 0x8ce07882ab0cd2)))) (q (q (q (w 0x273c4e5819705a1 0x19a446c81d305ee 0x8cc07881c70396 0x1d240c540f18112) (w 0x8ec50f8c4704a2 0x544078c04f01e2 0x220a8c0170022 0xc041ca41d3818e)) (q (w 0x5c0a8812d12ce 0xb4c1f182d08467 0x54407b822f05f6 0x311c50f82510476) (w 0xf1400b80110466 0x5c1198c47143e 0x25ac41142478022 0xe8c12388db011a))) (q (q (w 0x74c09082330476 0x440a8812f025a 0xfac03d4011802e 0x2841bf80ab1226) (w 0xb4c71f8dab0056 0x234c0c283471036 0x7c40c582810622 0x5e0e3875d0e3a)) (q (w 0x774015c1250e79 0x38c0e38017011b 0x38a200bc66b072a 0x7c400b80a198c6) (w 0xe5200bc01101c6 0x2ed2055c1c70056 0x228415389c10986 0x2ac002837b051e)))))))) (q (q (q (q (q (q (q (w 0xd9416983110316 0x1d4438e868d0696 0x341411d875d0d5a 0x38c00b8c2106b6) (w 0x5e06a81f10022 0x20b44488e91115d 0x1d7c0c988bb108a 0x62a090c8cd0d5a)) (q (w 0x160c10381210156 0x2ae008801703e2 0x71c05580050185 0x160c10381210316) (w 0x224008801703e2 0x5c1b48106802f 0xc1c43640178b06 0xc440ab40ab90c6))) (q (q (w 0x5e00b80888243 0x64c41685170575 0x13a425841518622 0x228437f80c10e4e) (w 0xa8c1eb837b0fee 0x1d441ad815101ea 0x1ab461086d30ed2 0x21ac457875d0e72)) (q (w 0x50c0dc88d3108a 0x74e00b80111176 0x34c40ef81990309 0x7941c881570012) (w 0x66600b81b903a6 0x1542aa833b0b69 0x84444888af007a 0x1cfc469884510d6)))) (q (q (q (w 0x1ab446686d30ed2 0x664008875d0e72 0x15604488bb0286 0x1c9c060835b0149) (w 0x21ac1dd88af1842 0x115c450884511a6 0x1b4c0e481b9002e 0x297435687510eba)) (q (w 0x50c00880550ca2 0x17446640178492 0x76a02ec3bb1122 0x4402a87390ed2) (w 0x1ba200bc8bb002e 0x16d4610800f06b6 0x2114462886b119a 0x5340dc80f70022))) (q (q (w 0x2282007c143002e 0x15643384570e4e 0x3dc422811b0b69 0x3e0078017014b) (w 0x35202ac0551081 0x2dfc42d400f801e 0x223208dc86310be 0x66646088ab16fe)) (q (w 0x7620e9c63d040d 0x16d405e803d0102 0x21ac448821b115e 0x3dc46688d3108a) (w 0x1ab439f875d0da6 0x190c4e3865114ba 0x5c007858303a6 0xf0c50441db8022))))) (q (q (q (q (w 0x1d74369884510d6 0xf419d41e583b6 0x224445785b50aaa 0x154422886b0422) (w 0x233436987690e7e 0x3c3ae87390d5a 0x5c07b81e503b6 0x389a007c8bb0022)) (q (w 0x1ab42da875f183e 0x7c410340179142 0x1a5440e405583a6 0x10dc0ec41db885a) (w 0x84674286ea83cb 0x8ce4508d8f0785 0x152123c4eb1109 0x115c11940558b06))) (q (q (w 0x27c422886b00aa 0x336420540558022 0x286c2fb83a90bae 0x86c4668d0502a2) (w 0x22bc0dc81c9118a 0x154008884501aa 0x61409a82a28467 0x16d407b8d2b07ba)) (q (w 0x21ac42280c108ae 0x4411984571142 0x3c02a839b0372 0x31c450d42339176) (w 0x86c46681c9132a 0x8cc45780d511b6 0x1ca2126c01100aa 0xea43558a9108fe)))) (q (q (q (w 0x1044330840b0bc2 0x2fec2118811071e 0x1fdc466872d132a 0x1f1445788db0fb2) (w 0x70c3ae87390e3a 0x4402a8233001e 0x70e45d886b049a 0x8ce2eb869f1199)) (q (w 0x97c068821b03c9 0x1b4c44888cd075e 0x22bc3288a5d0eba 0x21941a2811a83cb) (w 0x443288a5d03ca 0x9ca0f2c0550386 0x22bc44887f700c2 0x1b4c00781e50746))) (q (q (w 0x21140e180110eba 0x9a40a8818a83cb 0x30439381cf01ee 0x1e7a126c75d0da6) (w 0x21ac560824d0746 0x22843ae86d3115e 0x440f2884508ae 0x399a007c1c3001e)) (q (w 0x156c2f5847f082e 0x2654068825f1196 0x1f6444888cd0e5a 0x1d7436988af11b6) (w 0x1ab43af87390ed2 0x44007884510d6 0x3e45d80550386 0x81c0e980030001)))))) (q (q (q (q (q (w 0xa1a02ac14301aa 0x70e2c18369062a 0x19a41dc8459112d 0x70c18688bd136e) (w 0xe9414481530622 0x3c06383b50226 0x4445285830286 0x44c0e980e28227)) (q (w 0x3c008858300aa 0x181a089c00f009e 0x70e06380d50396 0x79600780110226) (w 0x34c404481a10511 0x2dfc74881c9105a 0x23144578891119a 0x2974356875f108a))) (q (q (w 0x44c00780110ca2 0xd9c3b6420783ca 0x10dc12f81d900d6 0x22d44d58d8d110e) (w 0x81c41d88b3114a 0x1d7432886d314ba 0x13c008811303ca 0x238c206400f801e)) (q (w 0x77c1414011808e 0x145c4684047830a 0x3c13d866a8227 0x77e11d868c83b3) (w 0xd3c0a382f515de 0x1604019815d0036 0x3c0ec812b01c6 0x33f457783d283cb)))) (q (q (q (w 0x7ba103c12b04f6 0x23d410389010152 0x9ec45081e50256 0x764007812b01c6) (w 0x316c34441e59176 0x142c0c285f51c02 0x7be14381530252 0x128c48585911189)) (q (w 0x236c39688b90ca2 0x7bc4db88bb115e 0x15dc11c8315030e 0x4544b3809f03a6) (w 0x50c17180e301ee 0x764007827b1142 0x1e1405741ef83ca 0x2be682827b0816))) (q (q (w 0x3414057872519b1 0x2be13d8d2b0142 0x22bc46d84970815 0xcb435684110ebe) (w 0x79c057811501ee 0x9ec695801d02ba 0x7bc0dc84051842 0x2be45d800f03ca)) (q (w 0x117c13484510315 0x6e6577815d1c7e 0x175c4698c470c3d 0x224420886d50836) (w 0x11c19688cd115e 0x51c1ca83930502 0x2bc0f281d90372 0x72c0e4800f03de))))) (q (q (q (q (w 0x156a103c86b0112 0x2244416824d8a2e 0x3dc08a88af119a 0x794356875f040e) (w 0x22ec00781ef015e 0x574062839483df 0x3d41888089171e 0x1ce438a81d90372)) (q (w 0x33f466f41b9801e 0x4542a989b702ca 0x1da4450886b0372 0x2bc0f281ef0e72) (w 0x2be45d800f04f6 0x4ac07980f10289 0x3c6057800f0646 0x13c2c180550385))) (q (q (w 0x33467e899280ab 0x225c0ff815d0152 0x31c0278055114a 0x3544000405584f6) (w 0x220c126881e81e7 0x20720a2c89b112a 0x10a089c8850226 0x34c47148179188e)) (q (w 0x106c46981c50912 0x1d7c0a2832d0226 0x68402782390d5a 0x49c091800901b6) (w 0x9ec07980f7022a 0x3c07888bb00aa 0x5943f5400f815e 0x14c2021c41d100e)))) (q (q (q (w 0x19ac007831f0f22 0x141a02ac27f072a 0xdec20680e50f22 0x15600780550cd6) (w 0x2be0a189fd0729 0x7c405780e30081 0x1422020c0550cd6 0x41c057c5330aca)) (q (w 0x23644e8800f08ca 0x1540f883370286 0x82078c041000a 0x2a7459d83a7045e) (w 0x29ac6718a231532 0x12f425a84b901e2 0x274423280af038e 0xcdc0f8814311b2))) (q (q (w 0x3c02a8041000a 0x4dc5f083588043 0x14bc23585068083 0xcc46e9804080ab) (w 0xcc05982490b02 0xcc202ac00f00aa 0x160412480af8396 0x12aa059c02101c6)) (q (w 0x15d435684c30ea2 0x14cc28483cd07ca 0x15d2078c9d1089e 0x1b8a079c5090f16) (w 0x12ac26182f50052 0x118445086ad0ea2 0x288c0a582a503da 0x12ac26180f30a6a))))))) (q (q (q (q (q (q (w 0x62c18886ad0ea2 0x3c44e8844f000a 0x115c45080e30006 0x84059800f00aa) (w 0x2cc00189d10ae6 0x86010805501c6 0x1a1c24e81dd0135 0x37741ab831b157a)) (q (w 0x253425c84bf096e 0x19ac0e58d0508b6 0x156010800f01c6 0x1eca059c1dd0e79) (w 0x3c621c84d3131a 0x1541ca837b08b5 0x84071866b01e2 0x13c41a34055801e))) (q (q (w 0x1c540c583111036 0x234c046814b8e72 0x38fc1c18a50811b 0x33ec1a3835508d2) (w 0xa041888185188e 0x134c39c87150316 0x71c1ca808d0cd6 0x33ea0dcc00f01c6)) (q (w 0x6141fc84c11a8e 0x6e409280991896 0x234269866b1422 0x71c00780e3072a) (w 0x52c469408d8396 0x52c45680c28297 0x71c14081768297 0x239c119868282ef)))) (q (q (q (w 0x140a58177115a 0x840718055011a 0x1560e381c9001e 0x23641e8111107d) (w 0x22a2088c0e3020d 0x52e45388b1060e 0x38c08580550221 0x376a088c055001e)) (q (w 0x6fc714417796fe 0x22aa0dcc7cf139e 0x5dc0cc414b8296 0x8440a588cd0d3e) (w 0x38c3288a5d0392 0x20d45bf883882ef 0x22c20ccc83d107e 0x20b4282896b16fe))) (q (q (w 0xd94466816d1122 0x297439c87150cfa 0x8ec0dc41bf8ca2 0x1540888177037e) (w 0x8407181c9038e 0xc4413e4055801e 0x154044411191a6 0x115c0508d2a80ab)) (q (w 0x124a050c1cb0286 0x84050417784b2 0xc4406440a180aa 0x1044a683e90d0e) (w 0x8ec6828d2b0816 0x72c010875d0142 0x115c0a187950c76 0x3d2020c055001e))))) (q (q (q (q (w 0x4a414040a18222 0x1acc560886a8193 0x2820dfc8a10d5a 0x3240c2800f05fa) (w 0x6fa050c1c700aa 0x28412b84570f3e 0x3240c28041108a 0x34aa020c1c700aa)) (q (w 0x50c0e5805508ae 0x13bc1dd40a18042 0x21c354874714de 0x1c9c56082c1006a) (w 0x1ab43a886b30182 0xd6469865114ba 0xdec450886b108a 0x284005845b06b6))) (q (q (w 0x8402081c900aa 0x34444840a18286 0x38a20dfc0c10756 0x21b20dfc1bf030e) (w 0x115a0bbc85f02ee 0x1acc0df41c380aa 0x5dc450875d0d5a 0x72402a81c311a6)) (q (w 0x8405083d10082 0x1b520bbc1cb0286 0x211c41a8839034e 0x1d2407a41a7907e) (w 0xbec16a8b3c81eb 0x349c60080bb1576 0x3043938035048e 0x2c22b88a111a6)))) (q (q (q (w 0x5dc11d886b01ea 0x1c5435980a1034e 0x8402087390d5a 0xd60a181c900aa) (w 0x1d7435981bf10d5 0x311c22b88a10d5a 0x6146238415108a 0x71c0a180210192)) (q (w 0x154007803508ae 0x311c3a482a28043 0xd401081b90476 0x22402a8143038e) (w 0x3b444f831a8043 0x79c0a185330d0e 0x21940558866806b 0xdec07284c08083))) (q (q (w 0x1c9c3ef88a109b2 0x1ab435985b50152 0x236046884080ab 0xe5401a804100aa) (w 0x8407b800f025a 0x40a01ac1430392 0x50c6108d05096e 0x1cf432b866b0396)) (q (w 0x79c0e3800f198a 0xd601a81430042 0xd402ac143020d 0x19ac078810a806b) (w 0xd60a1800f006a 0x2e8c227821b0c55 0x331434386470636 0x28632189c70a66)))))) (q (q (q (q (q (w 0x1fcc3f883070fdd 0x1f7c055c17101fe 0x1acc0aa85b515da 0x104108808d0d5a) (w 0x6c40dc408d8142 0x16c050c6ad0d66 0x3dc007808d0cd6 0x840f381c70392)) (q (w 0x246a02dc143006a 0x46c432408d812e 0x2340c0801881cb 0x189439e81710566) (w 0x2aa046c4d9198a 0x554046821115da 0x1d7c35986131142 0x3943ef80a90d5a))) (q (q (w 0x29740cc80f70b6a 0x6c465c408d8ca2 0x2944591838306aa 0x39b409984d3012e) (w 0x1f7c046816d0142 0x184c2da88a101ca 0x1d7c52e805b0332 0xd435686510d66)) (q (w 0x50c0e381cb03ce 0x8407b800f0392 0x5542a385b4806b 0xd601a80d480b7) (w 0x1acc07b805b001d 0x211401080350d5a 0x20d2010c021014a 0x3a01ac83d023a)))) (q (q (q (w 0x19f202dc02102ce 0xb0c0c38e290476 0x1c0438e88a1035e 0x16c71f886b0eba) (w 0x200a010c02104f6 0x148202dc70505c2 0x2364688c1f075e 0x22c44108c1d1529)) (q (w 0x1ab43af805b011a 0x2202dc75d0e3a 0x3c013812d025e 0x74a013c0e30042) (w 0x27c0108027148a 0x13d4168402781c6 0xc141d081970036 0xe941488311001e))) (q (q (w 0x6e01080c70066 0x14cc4c3846d0c7d 0x10341c08c64812f 0x11b409b8359189a) (w 0x68c1ca8dd30136 0xabc0078033074a 0x26e01080c70522 0x8404d82cf1c51)) (q (w 0x25c15283650476 0x374c63582910622 0xe940d18395001e 0x8402780c70066) (w 0x38a200dc0270036 0xd9411d8185032e 0x8ec0f58606812f 0x31c148831106ca))))) (q (q (q (q (w 0x6e010801b004e 0x11c2368c4719f5 0xe540858987026a 0xa441d281a31ba6) (w 0x3c01080c70066 0x26e3348020808f 0x8406381cb1a56 0x28612881a2813f)) (q (w 0xd042dc8621143e 0x10e40108047013e 0x6e013801b001e 0x2d1434086750c1d) (w 0x3c299850901e6 0xb7a023c1cb13a2 0x138c07940a581de 0x1bec00f40ab9446))) (q (q (w 0xd4c331850f1142 0x20b414980a50156 0x61c0cb8305030a 0xb4c0da824b05a2) (w 0xadc007844706ca 0x26c39c87c511a6 0x11b417b83a5038e 0xc440e589d1072a)) (q (w 0x2bc02380210522 0x7e013801b0b02 0x7c00288d9009d 0x6c04d80210396) (w 0x6f200fc249004e 0xd92023c1170166 0xc4404b40a599ba 0x11c04bc18b0502)))) (q (q (q (w 0x11e0e380270042 0x5f4028806b0d4d 0x6141828293105a 0xd940cb81b50496) (w 0x234c12f80a5088e 0x84435686b3038e 0x13c18881c90296 0xe540d080a480a3)) (q (w 0x62c188805100fa 0x107c20040518042 0x684004406180c2 0x13c028803480d7) (w 0x6c00f80470136 0x1fda028c0270042 0x14412883a507ae 0x13c01a821100c2))) (q (q (w 0x71c0e580470136 0x234c013801b0392 0x6e044801f0042 0x25a00fc0b50141) (w 0xf741d24035838e 0x8400d803504a2 0x273a01ac1cb038e 0x11e0e38197045e)) (q (w 0x14605283110315 0x14408b83f90371 0x6c0e38035008e 0x33d201ac0270042) (w 0x55c18883650476 0x9c01a8341003e 0x6e010800f0036 0x9c0108d2d1aa5))))))))) (q (q (q (q (q (q (q (q (w 0x3c00d81e7038e 0x840638606803f 0xd600f81cb004e 0x22e41c38b071105) (w 0x143c4a681f309ee 0x16d2028c6ad0ebe 0x1ab43598155001a 0x8cc3438051001b)) (q (w 0xd40cc8669115e 0x72407b865114ba 0x6c0f380270042 0x84027801f001e) (w 0xb4c0ba8e28803f 0x16d4054803585a2 0x13c00f805480c3 0x31c1d8401f8042))) (q (q (w 0x14cc54083950c6a 0x9c010800f025a 0x343202ac01b03ce 0x22c15a86570cf6) (w 0xb1c0c283950e26 0xd40cb81a1045e 0x29740cc85b50152 0x27c3ae86510e3a)) (q (w 0x3dc01384d300aa 0x79c0a681c70392 0x3c00f8669009e 0x182007c0210036) (w 0x3dc422875d0e3a 0x3c023801b029a 0x3e0108027003e 0xb2c698401b80ee)))) (q (q (q (w 0x3e010801b001e 0x846a882a10729 0x7e0d1801b801e 0x8c411d812106c9) (w 0x7c1d2829d0592 0x3c0108d510036 0xb4c1a18e288037 0x1ac0a6839505e6)) (q (w 0x3c00d81270246 0x48c0358d310042 0x3c010801b024e 0x38a411d8aba801f) (w 0xa041dd401b8336 0x31341d4801b030a 0x1d74328871d14ba 0xbbc00781c70392))) (q (q (w 0x7e469818b0622 0x8645789d310d5 0xc4400d8305105a 0x1c7435686b3108a) (w 0x6e33288a10eba 0x22bc435845901cd 0x6c0c540279142 0x211200dc00f003e)) (q (w 0x29200fc82d0042 0xe540c58311034a 0x3444f84021801e 0x6d416a824b007a) (w 0xd9445d889111a6 0xc44422886b088e 0x6c356873f0d66 0x4440c5802100fa))))) (q (q (q (q (w 0x197a00dc1a30316 0xdf44de818119e6 0x3c1ca828f034a 0x50c05940218286) (w 0x71c00d8021024a 0x234c1d483d4806b 0xd6c22d403d84d6 0x21140e4803d004e)) (q (w 0x8401a81430cca 0x86007801b03ba 0x50c0ee81c70185 0x50c0ee81c70056) (w 0x73c0b58e3e8057 0x7c43580c1157e 0x199445088d9034e 0x1c0435686b3051e))) (q (q (w 0x72c010802b0eba 0x6c13481c90286 0x274402e401f801e 0xac00f809911a6) (w 0x724010865114ba 0x35a40a1801b0396 0xe440c2401b801e 0x6c124401f86c2)) (q (w 0x168c13c840c8037 0x38a2010c1a506fa 0x50c015ce8d0b2e 0x18642ca840c806b) (w 0x31341de8601138a 0xd40a1800f045e 0x3c00d814309e6 0x116407e87e8806b)))) (q (q (q (w 0x116c1ad88af105a 0x614142886b108a 0x199445081c70766 0xe540c580350286) (w 0xecc0c282810042 0x6c0a184f3001e 0x841ca8125038e 0x6c00783b3030a)) (q (w 0x860a184f3038e 0x236201acc470fc9 0x50c0e5800f0cca 0x4e40a0802a807b) (w 0x71c0a18035030a 0x21ac4c78c8e8057 0x2dd45118ce30986 0x11b423888a10056))) (q (q (w 0x2744070844f007a 0x72c0e3801b001e 0xae0a18021108a 0x71c14083b30309) (w 0x22441ae88ae808f 0x199445088db119a 0x11c0c588450056 0x3c00d81430042)) (q (w 0x11e249885e8057 0x11c422848d0431 0x1a0c1ca85d7034a 0x7040c28e75024a) (w 0x3c33288a10766 0x50c0e381c90036 0x11e01581dd0042 0xf4332856f1141)))))) (q (q (q (q (q (w 0x11c01a8185024a 0x6c00780210056 0x612010c143038e 0x6c1f0839103c6) (w 0x3a32015c021001e 0x55c1c883f904e2 0x3c00d83e1003e 0x3c6b4802b0042)) (q (w 0x2114364886a8037 0x3dc00786651142 0x4b4004401b8036 0x17b41818184803f) (w 0x22bc4db81f28043 0x3c333801a8057 0xb60168d688037 0x92400d800f038e))) (q (q (w 0x71c23e8008806b 0x6c0918127001e 0x6c0078035005a 0xb60b285528037) (w 0x3e00786670035 0x1abc15f894b0c71 0x3664765401b8c86 0x10ea01ac65112a2)) (q (w 0x91476582291232 0xd601a88d2807b 0x552023c1c9001e 0x12ea01dc3510076) (w 0x11e023800f0242 0x7f402acc6104e9 0x804630839880bb 0x229c600817c80c3)))) (q (q (q (w 0x231c1cf85b50652 0x1f0448c803d01a6 0xb5438a80bb0e22 0x91415c80690e12) (w 0xf632889510e72 0xafa035c6e10365 0x110203bc26d05aa 0x1c5411d88e90c16)) (q (w 0x160c007873906ca 0x11c2f687e10622 0x22e6cc800e8113 0x233404bc1e10dd1) (w 0x2f411f89f28137 0xd443ea803b0102 0x1dc4e386ad0d66 0x8d204fc6430d5e))) (q (q (w 0xbec1b281fd0436 0x181404d809f0442 0x190c4e386511216 0x3c336808b118a) (w 0x224422808b90d6 0xf646284089808e 0x8b42fb8a1b0322 0xea04dc65112a2)) (q (w 0x3aa01dc6ad0d66 0x10dc6f889f11806 0x10f4457840b0752 0x1fdc03b81ad1a36) (w 0x19402f81851122 0x236c01d806900da 0x16f4044800f031e 0x1abc0238583067a))))) (q (q (q (q (w 0x21ac42288c50c86 0x7543548e148113 0x63404080bd036e 0x190c4e383510faa) (w 0x1944485818f0b1a 0x1b45f988908143 0x28cc05087f706b6 0x181410d88cd00e6)) (q (w 0x2314050c6511216 0x21ac052c845001e 0x992023c0470112 0x10342088d01087a) (w 0x1ba044c00f1a36 0x1f540c681b7039a 0x6dc3548d9a80df 0xa5c1158015071a))) (q (q (w 0x88401a40158dd2 0x7241c84035801e 0x63c02380350f82 0x231400785bd0076) (w 0x1ae03586a2806b 0x247416b805d1d95 0x63c02ec2450e22 0xa4c01a883d1082)) (q (w 0x254439c8715008e 0x21ac2de800f0ca2 0x2ae1c681d0806b 0x75c74d86e903aa) (w 0xb5c4668ecb07ea 0x1c5403188d3123a 0x194448589510e72 0x7440eb40af831e)))) (q (q (q (w 0xe340ea85a90eee 0x1ba4328890b1d36 0x19403540b3831e 0x3b2c04f81fd0166) (w 0x1c54388891d05ae 0x63c32889510e72 0x27e05788c480d7 0x9dc16280830c61)) (q (w 0x3b2c3ea843313e6 0x63c74d85a9048a 0x20f4420883f0e06 0x242c4a88293013e) (w 0x190c4e386af0ca2 0x11c007803510d6 0x20e0c787c0806b 0x27e32889510451))) (q (q (w 0xb5c02ac32900a9 0x25440c782fb06ca 0x3c2de88db0ca2 0x2ce05c8240815f) (w 0x2bc11f823d13e2 0xa4c01d806900ca 0x1abc0c785bd008e 0x211400788c50c86)) (q (w 0x72411d8082815f 0x2bc09a89f70c5e 0x11c2c1800f118a 0x1b9c13a4083806a) (w 0x20e041886a815f 0x3162052c035014a 0xd440ea81cd0102 0x19444a8809f0456))))))) (q (q (q (q (q (q (w 0xe4204fc643138e 0x10f420583a917a6 0x194452e8d0f1506 0x316205ec8651062) (w 0x18141498015047a 0x55404f8081076e 0x1acc14980bd06a2 0x271c32889510d5a)) (q (w 0x2e7c41888630c86 0xd404180a510ca 0x1caa01ac047001e 0xea440988af02e2) (w 0x333c21e8cf10816 0x1d7c2de803b11b6 0x3c2da80b10d5a 0x3c14588c51122))) (q (q (w 0xee422803501ee 0x2a8c28787b310c1 0x217c1d484f7002e 0x2e1421e8cf10816) (w 0x1ab442d87e30ebe 0x20c4436828b00e6 0x3dc2c1800f0076 0xc940304017806a)) (q (w 0x1c440d5803d0176 0x1c542de88c71182 0x914057403b8e72 0x12ec4698df10652) (w 0x19444a885bd11b6 0x1acc0aa85b50172 0x3c0c780f70d5a 0x160c0aa80650076)))) (q (q (q (w 0x1ab4359803501ee 0x15201dc00f002e 0x1dc6be82450176 0x20f44238841031e) (w 0x1ce438a85bd0076 0x190c357865112a2 0x5e435800f002e 0x12641ac8a291671)) (q (w 0x1a0c27f83e718b6 0xefc49b81e70d0e 0xee2c189f70bda 0x2ec16a82bd1b45) (w 0x230448e8d7d048a 0x91405d8da2807b 0x234c25d8077008f 0x1c54006803d031e))) (q (q (w 0x1abc32889510e72 0xec2da80b90c86 0xd407b800f002e 0x24dc0f38466801b) (w 0x5e2f789f70bda 0x17403089050e31 0x211201ec2451d96 0x1632006c86b001a)) (q (w 0x242c0268a330156 0x2802026c18f0ca2 0x3dc35686b30e4e 0x3c00680a100ab) (w 0x1dc035405d806a 0x1540c7805d009a 0xa2c2da815500ca 0x1ab4359803501ee))))) (q (q (q (q (w 0x3c00686430d5e 0x6ec08f404d908a 0x271c219822105f6 0x734321877b1d36) (w 0x1c040c78077012e 0x91403740558eba 0x1bb403b80550456 0x3a6c1c6875d0e02)) (q (w 0x63c37486430ef6 0x85c14d848280ab 0x1ce438a891d0e22 0x219a02ec643138e) (w 0x1bd45cf805d0116 0x16d40408df10f72 0x3dc0aa8643138e 0x3c3ae86d3006a))) (q (q (w 0x19b40268831001a 0xea4204859080bb 0x1d5c11282210b0a 0x1e8443380410bb2) (w 0x212c321877b0e72 0x21944318b9f133e 0x10f4008404190da 0x1f8c42d805d0082)) (q (w 0x218c0b9828b02aa 0x1dec0268b9f1062 0x3dc3ae86430da6 0x360078035001a) (w 0x1d7436987270f59 0x1c5402387108023 0xa543ae86ed0e72 0x1a405982c50586)))) (q (q (q (w 0xf6a01ac75d0e02 0x10639c87a10d86 0x27c413682d50c71 0x6240a7806900ca) (w 0xe2c2374047801e 0x18e425686d1090e 0x11c04280871706 0x89402085dd0bb6)) (q (w 0x1ab43a880350446 0x2284469814f001e 0xd600680110cca 0x1063c3817b02f9) (w 0x2332026c06d1121 0xd6007804d006a 0xb5c4f98c03044d 0xf6a02ec2c300ee))) (q (q (w 0x1fdc023843d0412 0x174111822506ca 0x1bb402f80691be2 0x53c007875d0e02) (w 0x20b436b8a1c808f 0x11c04280f90c72 0x44007805f029e 0x18611182c2808f)) (q (w 0xd402680471199 0x1eb201ac00d001e 0xd4023c3510182 0xd64358845001a) (w 0x2114035c0470019 0x1de332800c80df 0x3c422804d00dd 0x2e0c1b68c8e809b)))))) (q (q (q (q (q (w 0x10438f8df108ba 0xb5c16a87510f42 0x1c2438886ad0e72 0x1bc469804180d2) (w 0x21140068587001e 0x1dc450804d07ea 0x1a34380806080df 0xa62030ca1d0eba)) (q (w 0x16d438e88af0672 0x30403780910eba 0x211402680771142 0xd60068035001e) (w 0x21aa037c563001d 0xb5454a4035806a 0xfd4020408197fa 0x199445088d3001e))) (q (q (w 0x340268587008e 0xe2c08285e48083 0x22840d48027115e 0x1a6c040896a804f) (w 0x12c422c88b1021e 0x1dc1ad88a11706 0x3dc0a780891a36 0x443a889390e3a)) (q (w 0x13402086ad0eba 0x1a4032800d006a 0x11e007806b00be 0x1fdc004843d1379) (w 0x174111896a80d7 0x1ac03e86a7021e 0x1c04466803309ca 0x1943ae80110dda)))) (q (q (q (w 0x3041a8805f00d2 0x236c00786651142 0x3041fa80268023 0x9e03480651142) (w 0x9c0308171199d 0x1042c383510022 0x199445080c1006a 0x3c006804d008e)) (q (w 0x199c006c86b108a 0x9e334800c8023 0xd6422861d001d 0xedc04d821f0029) (w 0x1d74376807f0af2 0x1cd457483468083 0x11e080823d047e 0x24dc75783a9046d))) (q (q (w 0x1b42c188db118a 0x944140404d801e 0x321c018405d830a 0x1740c082610fc2) (w 0x17bc30581c90476 0x224c4fb80170bda 0xd4006833d009a 0x5e00780110b06)) (q (w 0x2314009823d0081 0x1b41458563119a 0x224400786050eba 0x5e0088035002e) (w 0x3abc03f8363017d 0x3c03685bd09ca 0x2fec00584a68063 0x19b445d85190002))))) (q (q (q (q (w 0x7e412f882d02de 0x4c3fb8031115e 0x1ab439f86b300e6 0x3dc39c87c50e3a) (w 0x158c14588c500fe 0x2244007875d00da 0x18b410b84468063 0x1a9c32583250dea)) (q (w 0x8f400a819118b2 0x231410d8013076e 0x1b432189c7119a 0xa2c03f875d0dda) (w 0x5c01888910ac6 0x1814006800f0022 0xaa2009c845006a 0x560078033074a))) (q (q (w 0x36200bc3c705b5 0x54c0e4800904c6 0xe9400787110622 0x5c3ae86ed11a6) (w 0x1cf2018c0c70b06 0xd605a8309022e 0xd601a83110975 0x1a5c416816f199d)) (q (w 0xd438e82b911b6 0xc43ae804b1176 0x4c00888d3001e 0x3400980c7001a) (w 0x22bc37788da8063 0xe3c08440359176 0x134422c88d1098a 0x22ec45787d9006a)))) (q (q (q (w 0x1c2020c6ad1272 0x3f460f404d8046 0x46445088af105a 0x5c49b83a90012) (w 0x5e2c186690046 0x10646d80411141 0x1cc22c81310fed 0x10445088db115e)) (q (w 0x1ab4026875f002e 0xfd400885bd0cd2 0xc4007800d0026 0xcc00f8014802f) (w 0x9a43858308803f 0x22ec45780a302a2 0x271c46688a1118a 0x93c00040418c86))) (q (q (w 0x228445d8519115e 0x4ca000c0230082 0xdc404a8157193a 0x85454b8a0d0a8a) (w 0x37f430d83530f5e 0x103463e838518fe 0x8c00f80010872 0xc40088017004e)) (q (w 0x2114009800d001e 0x360c9821c8003 0xcd2008c1650a79 0x60c0fa40138622) (w 0x5e1548337051e 0x1bcc154401f800a 0x1e445d4027801e 0x234c03185871122)))))))) (q (q (q (q (q (w 0x1c241af4031801e 0x2a40678e3f0cca 0xcd4004404182ba 0x4020800e809b) (w 0x2400984ba8083 0x4e000800f0066 0x22ec3fb89731049 0x44637815f105a)) (q (w 0x1ab449c88a102ba 0x4c25d8311009a 0xc4000800f0082 0x22ac13483488027) (w 0x12ec38484450622 0x228467c8e3f1326 0x57465f80a90196 0x4e000800f0026))) (q (q (w 0x594018c4290fed 0x234c122868d1176 0x4c0958115027e 0x2242009c001001e) (w 0x22ec025858700f2 0x4c3658013001e 0x12e68d80148083 0x3c3888311053d)) (q (w 0x10446bc8156809b 0x33467e8d4111e2 0x19a4026815d0152 0x1ab438887510622) (w 0x4c020804b001e 0x46a888d30002 0x2e9419640418026 0x22ec0ed8cfd02ca)))) (q (q (q (w 0x4ac08a80130cd2 0x31c46980010082 0x10409381230012 0x1432009c0010026) (w 0xcdc004804910aa 0x109c40540418002 0x314c401404b914e 0x2dfc406404d9b0e)) (q (w 0x63c1618c1d05b2 0x1c04072804d0096 0x12e4cf884b0eba 0xe5a026c32b1a3d) (w 0xcac4b58db50bae 0x26dc26884111a3e 0x2202ec7390f8a 0x20b202fc0010632))) (q (q (w 0x22640b088db152a 0x1c7435689391c7e 0x33c02540618eba 0xcdc0e4815d0152) (w 0x10402f8001001e 0xcb2025c8bb0cca 0x574074815f1d42 0x10400080090022)) (q (w 0x80c3f640418096 0x1040e48011110e 0x400783370012 0x106025875d0dda) (w 0xbc418880990691 0x337c38e850f068e 0x153c67e8e3f0eba 0x12e0008041040a))))) (q (q (q (q (w 0xbc66f800d02fd 0x153c67e88a10096 0x402082050026 0x1040038027001e) (w 0x113c178404b8002 0x19aa032c50f0416 0x4020854f0096 0x32fc00040419176)) (q (w 0x382c3a681848097 0x67c1bb406984c2 0x100c12a86190892 0x3c305866b00d2) (w 0x172c1e0813b0026 0x1419b850d0b92 0x594054803680d3 0x240201bc8a102ba))) (q (q (w 0x21ac0af8cfd035e 0xdc35689390aa6 0x402580691142 0x2d7419640378082) (w 0x17bc2f6800d0b26 0xba006c013001e 0x1672017c8a119fa 0xbe450802f02ca)) (q (w 0xbc2f7800d0b05 0xdc3568939197e 0x5c02080130002 0x1040028003001e) (w 0x29142f7402f9176 0x22ec48088a0806f 0x57405480cd19fa 0x10601780010cd2)))) (q (q (w 0x46a886670ded 0x1ae72a836480d3 0xbe017804100d1 0x57406285f904c5) (w 0x137a020c00100be 0xb94404405f8326 0x17c484826510c2 0x1ab43ae89390e3a)) (q (w 0x22845f9841102f2 0x346c065801d1426 0x10446f815d197e 0x4c0178001001e) (w 0xbf 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1294451),(6,626468692793709466793907478625),(7,46),(8,7896026206101379883147),(9,16107962483),(10,8634062628626199953542),(11,70728875755933253222948911),(12,4381532852081048213366829793575056),(13,69519064483546403141206063),(15,70728875755928854975111215),(16,9335137998011389788328),(17,117661637206151),(19,1053929734314999942),(20,65289410679054060817121415),(21,856730677777242087378471542810),(22,871585957584318151648252534871),(23,123159127998579),(24,79172421296209),(25,14698537099),(26,1585405622333685848),(27,9335137998014477090999),(28,37783137972837786344325158),(29,9335137998015281979507),(30,50180649015633255715145594556968648714),(31,774704908217745549),(32,1058445978326057075),(33,65892323670511376973553688),(34,9335137998014946549874),(35,871606506334599794888200806425),(37,118207835857011),(38,62265435742891472205783101),(39,1499250),(40,5132006769542598706358920035909638),(42,37480943641132249167355951),(44,70730241085224981237751855),(45,41875428490876227051553840682645250074),(46,5111721883151878727394235584880687),(47,1058469069949452403),(48,76170370343979364838998113),(49,1080990368232030255),(50,3813740525118098832237653103565958730947944503),(51,130870426294833415283007510),(53,9664167983),(55,5301854230),(58,9335137998015282405521),(70,7018337715371194147915092969775130),(71,856730678146176996341057290266),(72,1139543212648259791),(73,103371644061222677013782550),(78,76473450479735144071774322),(90,139103321907373),(99,13893034119),(100,139100368879730),(114,7342811701981568587536459180195882),(125,7261657297508378042974403312410671),(134,76473450479738445626982515),(137,539804122564038071545196298266),(138,10671595675),(145,10671579283),(147,10671579275),(148,12148170866),(149,14698143899),(157,15772000427),(158,15771984011),(159,123159933321296),(162,7018293144696216827942531100229658),(163,98415552807026),(164,139104395567159),(169,12617924778),(171,12617859226),(172,508960090381287441),(173,123159933755548),(202,70730646931578211273465906),(215,83568722632727),(239,12215263384),(243,12684976283),(244,10671579270),(250,1053936882281431087),(251,9335106441476708581423),(253,120409141100703),(257,1360130521329647633),(262,4206132396423546994706),(263,68725986533402),(294,104576031436796394391969818),(297,129207314825355),(301,833263249386504239),(307,8634058125027982229642),(326,1099007516392710258),(340,1053940179675463727),(342,8043708243432174264408),(344,8633769856713981050927),(358,100616723710103),(368,4026982425),(370,1441182120482643985),(371,70730425570698803507068954),(372,846778446986428531),(373,846776797584769139),(374,129204562944139),(381,458800),(383,9335106444225487724591),(388,1053945678844493871),(389,134704872505458),(393,7674777883151541780594),(398,129205234032779),(403,62129386946608),(406,1008926173768196176),(411,819748601005752435),(419,21475328056),(422,4169432588352093814832),(431,72544035498868365467181078),(437,139104395952301),(439,797231153564221487),(440,70730646913613844368941103),(441,34155733486820580630077454),(452,7018293146509753131294524483231770),(462,100065759387671),(470,4206249492763375951903),(482,1139511322582794408),(511,76473450479735695974989871),(531,29319808788890782911373334),(533,3154452505),(536,3758481425),(543,14026547292),(547,491576),(555,1761394),(561,9335043393282626437235),(600,1540278906820018198),(601,963870386419859479),(617,1139543211977056371),(619,1058466873409265803),(621,436899747295887408),(624,9335137998014879834326),(630,15533140358010034118678),(642,1135033560404377661),(672,9664135215),(673,124808731189362),(681,106394770212927811797917783),(685,12765628834750780792858),(688,193520556802136),(693,193520556802128),(757,481935743771099215),(759,9335137998015014060238),(776,16443138162),(793,16443531378),(796,30790016974870),(801,420),(807,9335156015710917484658),(808,424),(809,1139540462795399282),(812,1008927827197239452),(821,126458199982195),(827,1139543211641512051),(838,12215058480),(846,1035945575932575878),(854,428),(855,3449143),(859,247724370334785558),(864,9335038901779036323954),(881,12215058492),(886,3547439),(896,3547447),(900,7583760431),(910,3547457),(912,1013424829015400495),(924,413),(927,3514703),(936,3514711),(940,7018268385895135562577349572223002),(942,432),(943,3514715),(947,9335002864184515059827),(954,8486322008206566809616),(959,7018293144695921571928420030791706),(969,1139534415481356442),(1000,8855256894083166822423),(1006,12618554794363857715222),(1008,1139540460714754163),(1047,1135026963334570077),(1061,3416427),(1065,131951059410991),(1128,517964540790104090),(1135,132505044328583),(1138,3383655),(1140,175931524612143),(1152,8080367511959618904086),(1170,91819892490375),(1180,3514721),(1192,3481903),(1201,9335137998015282348220),(1205,8389001245),(1209,123159932805149),(1220,3416411),(1231,416),(1239,1085497268004847784),(1243,1135030266030686301),(1246,127007553347719),(1266,131949046661206),(1277,1085497268005109960),(1287,100615985488010),(1289,114363102060679),(1312,1139544862318485724),(1329,139104060407989),(1342,8486186851289478258712),(1343,1139539913039519898),(1373,21475328048),(1399,87421510426759),(1508,702640715096104976),(1531,819742553087066140),(1559,9298086833846011830353),(1573,98416425255046),(1591,963870386017198219),(1597,1053963823470960778),(1638,13893214406),(1644,1139540462124204220),(1647,6510313560),(1650,1139544862318485692),(1662,123159664853081),(1667,100615985512595),(1668,132506252337350),(1677,129207314800794),(1704,100615985512583),(1716,1892466),(1724,114363102224523),(1740,126456051392551),(1771,9335137998015349260457),(1820,131947905556497),(1823,12215058489),(1834,9664077871),(1838,8265136755452319170704),(1865,100953792367916138141245487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568064 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x35c0048d79066d 0x1a6000843d02ba 0x33c036ce3f0a81 0x4c007800100d2) (w 0x1a6000815d005e 0x1c60078c4b03ed 0xcdc0af815b1af1 0x1c4003803318de)) (q (w 0x1a402f802f0002 0xaa2038c00102ba 0x3c00880739896 0xcc03940118002) (w 0x10fc4114073801e 0xd6c0af840d136e 0x22bc19584590962 0x1d7438e800f11d2))) (q (q (w 0x1ab43a888db0022 0x4017805f00e6 0x3a405488a100e2 0x33f401a401180d2) (w 0x40398011018a 0x1a43568939005e 0x40ae807100be 0x44001801e8023)) (q (w 0x2008c00f00be 0x124166401f941e 0x7c02fc6670d3a 0x44017800101be) (w 0x446a8800102ba 0x13461740118002 0x15ac030816500d6 0x199401d89b71176)))) (q (q (q (w 0x45400786ad1272 0x400980110256 0x4ac00688ba803f 0x22ba006c0010022) (w 0x34015402f91a2 0x1ab43af811501ee 0x44095801f1142 0x83c410400d8002)) (q (w 0x234445288b10057 0x3401d804d936e 0x3dc009801f1142 0x4008812b022a) (w 0x33f40d784ec801b 0xba00fc8a10c86 0xc4418484630a1e 0x52400f816511d2))) (q (q (w 0x22843bf875d0e3a 0x22ea00fc6ad0ebe 0x1dfc00f805b005a 0x1d7c49c86651142) (w 0x45407b800f0d5a 0x4c008812b0246 0x152016c00d0002 0x934432402f8af2)) (q (w 0x218442d881910be 0x9a46cc82be80ab 0x38fc22383110612 0x6202dc75d0e02) (w 0xba43b38181054e 0xc44261830905d6 0x16c0b288e9055a 0x4ac3ae871d022a))))) (q (q (q (q (w 0x6609381f501ba 0x6445a802f1165 0x1540f4866d0292 0x4ac08a86ad0ebe) (w 0x594030401981ee 0x26dc04782e700ba 0x454356875f0032 0xaa00cc0f70256)) (q (w 0x7c4db808f011a 0x6445083890226 0x3401686ad0ebe 0x45407b8013001e) (w 0x4008812b0246 0x236c0b2805c801b 0x22ec66f866919fa 0x4c0078037136e))) (q (q (w 0x4008812b022a 0x19a40064019801a 0x44c2648042803f 0x15ac2b0814511a2) (w 0x1ab449c875f05ce 0x94130807a8057 0xcb42088567055a 0x22d43ac8896804b)) (q (w 0x19dc0298024805b 0x20bc1b581f5078a 0x7a4015850f005a 0x6400f86ad0ebe) (w 0x3dc009800f001a 0x440958115024e 0x7a4008400d8002 0x15ac45d40198002)))) (q (q (q (w 0x104449c803b136e 0x103c20686ad079e 0x64332837b199a 0x440958115024e) (w 0x66009800d0002 0x336421e831111d1 0x3c01d85ed137a 0x10bc133401f91be)) (q (w 0x7c33589bd06fa 0x4ac3ae871d024e 0x22840f4804d0002 0x4ac08a80f70026) (w 0x6400680010022 0x4c01181e88027 0x4008800d0032 0x460008169001b))) (q (q (w 0x4f4009c2cd02b9 0x10468380010012 0x1b400740198002 0x7e000800d02d2) (w 0x39417287750585 0x1c74380884b0cca 0x1e4c71f875d133e 0x5740e480490152)) (q (w 0x40048169066e 0x34409800f0032 0x111c5e487f88057 0xbe71f802d8862) (w 0x58c015800f0022 0x572015c00d0002 0xae000802b01d2 0x40158007004d)))))) (q (q (q (q (q (w 0x16400940078032 0x2a40ae4013816a 0x199c00988a10126 0x3400786ad0ea2) (w 0x39544b540138002 0xae46d8027905a 0x19a40b4801302c6 0x40068019000e)) (q (w 0x214c3464007801e 0xb60b1802c8027 0xbfc004805f02b9 0x7c3348001001e) (w 0x236a01dc019000e 0x106429882d12d6 0x1f74020835b1a11 0x540ae80a902c6))) (q (q (w 0x228401d86ad0ea2 0x1c0b4801f0cd2 0x3c00c8001001a 0x375a00ac04b000f) (w 0x19ac531818503be 0x5400985ed021a 0x5a400283370276 0x3c000800d000e)) (q (w 0x5a40078163005e 0x234a00cc001001a 0x19ac2d185a5064e 0x104421c87210b96) (w 0x57400e8a13081e 0x3c19b8019124a 0x1c002800d0002 0x5a40164015802a)))) (q (q (q (w 0x3c00a80168033 0x354400380050006 0x40b38001000e 0x40f48005801a) (w 0x1f840f385d0800f 0x17b408683cb14c6 0x49c007801309a6 0x4400080050256)) (q (w 0x3a4c4694015801a 0x1ab439f86691142 0x3c00a8667006e 0x4400080050256) (w 0x45400780110056 0x118a00ac001000a 0x156c0a483090a1e 0x1f9c3f587e30622))) (q (q (w 0x4c21884470fe2 0x3dc71f86ad0ebe 0x3c00a812b0246 0x5e00080050022) (w 0x191c3428051115d 0xc441688269032a 0x90c2188abb05a6 0x1c7433488a10fee)) (q (w 0xf140ce86670eba 0x7d4003800b01b6 0x3dc0068017016a 0x3c00a812b024e) (w 0x2e00080050022 0x4400581150055 0x59c0008005001e 0x4a002c001001a))))) (q (q (q (q (w 0x1a005c00f0022 0x2e002800b018e 0x10341bd80230cd5 0x2c21c8007137a) (w 0x340b38005001a 0x1602780018002 0x35a2003c00108ad 0xb6442d400b8002)) (q (w 0x11c436400d9006 0x1d72008c8610ffe 0x8f401c401380ce 0x341d6401585f6) (w 0x2284259806f10b6 0x360078001000e 0x63c10680ad0585 0x8f4005883d0036))) (q (q (w 0x10ac17d82e10e02 0xb6400780010eba 0x13c00688310ffa 0x109c455400d8002) (w 0x46b48062802f 0x4ac480401b801e 0x22dc40787d1002e 0x33f4384888d10ce)) (q (w 0x3c71f80071142 0x63c01c4017801a 0x22ea00ec80b0652 0x2904188850f09b6) (w 0x274185823b19ca 0x5c0038cfd0002 0x231200fc00d0256 0x239449c856101f6)))) (q (q (q (w 0x143c1a387150e36 0x18cc6728a410622 0x400785ef0aee 0x1942b0402399fa) (w 0x1da467e88a11176 0x2c35687510e72 0xbea015c00d000e 0x7c015885b0022)) (q (w 0x1ce43b487151c7e 0x1da401a4011801e 0x38fc011801f8e72 0x1c0058cfd1142) (w 0x464358011002e 0x18e2011c02b10d5 0xc441848269073a 0x7c0078149088e))) (q (q (w 0x33f4008802310d6 0x5c71f80071142 0x1c243e8835e8023 0xdba00fc00f002f) (w 0x52401089af02d2 0x400785ed008a 0x58c0c785048043 0x1d7422387010586)) (q (w 0x1b8a011c00f016e 0x840118815003a 0x35a400388a1003e 0x38fc0088001001e) (w 0x29f200ec86b001a 0x9a431c82bf016e 0x1c0400781490612 0xc44435801f8eba))))))) (q (q (q (q (q (w 0x7400388a1088e 0x6c0008d691c7e 0x4471f800f0032 0x5a006c005001a) (w 0x3c00388a11c7e 0x460058001009e 0x211400083ad001d 0x1c4508e3f10d6)) (q (w 0x1ada00cc001009e 0x2dc6cc87f70486 0x115c03a88131142 0x4027800b001e) (w 0x5c4f2400d801a 0x38fc007800d0e12 0x21ac000804f0016 0x7a006c001009e))) (q (q (w 0x115c45084470622 0x40278e3f0022 0x13c435800b001a 0x4ac68d400d8002) (w 0x366400a88da8023 0x13c71f8001001e 0x56005800d0002 0x111c3f1832b17ed)) (q (w 0x3400a886d0862 0x4027800f1c7e 0x4c007400d8032 0x21ac06088c50002) (w 0x211400580071142 0x36641624005800a 0xac2009c6430d5e 0x3200ac03315de)))) (q (q (q (w 0x5200bc00502ca 0x34000800f0256 0x150c33f85d2802b 0x94c1e484d7027a) (w 0x3200cc2ed063a 0x1bb401e401d82be 0x15c3b881bb05aa 0xdcc2b58159069a)) (q (w 0x366441687f712e6 0x22ec429803110d6 0x5c00e80110b7a 0x1400d800b001e) (w 0x38e43fb401191a6 0x6c00a813f1176 0x1400e8011002e 0x2406580288023))) (q (q (w 0xa34053821304b6 0x27406486c10d06 0x29fc00c830b0ca6 0x34000800f0256) (w 0x262f68005003a 0x290432c8e5d13f5 0x138400485ef0c66 0x400e80070bda)) (q (w 0x57c0134009800a 0x14006800911b6 0x2c00780170022 0x254410187f68013) (w 0x17aa00cc00f0ca2 0xab44578025094a 0x61401f88bb119a 0x1540a381490026))))) (q (q (q (w 0x3dc09382690252 0x7240fd815702a6 0x1c7447483110032 0x22444cf875d1312) (w 0x400e80071142 0x3c00b8011000a 0x208a004c00b0012 0x23a4195801d0aa6)) (q (w 0x1da400388a111b6 0x243ae87390e3a 0x1e00b8005001e 0x3c520864f07fd) (w 0xc4403540098002 0x244004865912c6 0x2c00e8017001e 0x260028011000e))) (q (q (w 0xc2058c7b0d09 0xdc418483130c22 0x21ac19681490822 0x22ec007800108ae) (w 0x1d7438e88e90622 0x3c00e8009002a 0x1c00b800b000a 0xcac46d40038022)) (q (w 0x1c74474801d105a 0x1400780030eba 0x140068167002e 0x1009e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h31 h32 h55 h59 h60 h61 h71 h80 h95 h96 h123 h124 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u97 := (R (R Z4100 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3924,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u18 Z1083 18),(R Z1983 u55 55),(R Z2804 u114 114)⟩,⟨⟨(R u1 Z420 1),Z4064,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1262,(R u34 Z2122 34),(R (R Z3224 u125 125) u128 128)⟩,⟨Z628,Z1479,Z2320,Z3579⟩,⟨(R u82 Z907 82),(R Z1794 u97 97),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3792⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3951,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1132,Z2025,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z489,(R (R Z4122 u60 60) u124 124),Z489,Z489⟩,(R u18 Z1306 18),Z2170,Z3321⟩,⟨Z654,Z1510,Z2339,Z3632⟩,⟨Z960,(R u98 Z1838 98),(R u123 Z2640 123),Z3826⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3977,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1189,Z2053,(R u123 Z2954 123)⟩,⟨⟨Z531,Z4154,Z531,Z531⟩,(R (R Z1364 u31 31) u59 59),(R Z2218 u111 111),Z3397⟩,⟨(R Z694 u16 16),(R u32 Z1617 32),Z2367,Z3688⟩,⟨(R u82 Z1007 82),Z1886,(R (R Z2721 u55 55) u61 61),Z3866⟩⟩,⟨⟨⟨Z309,Z4041,Z309,Z309⟩,Z1227,(R Z2086 u33 33),(R u127 (R u123 Z3056 123) 127)⟩,⟨Z558,Z1423,(R Z2270 u124 124),Z3498⟩,⟨(R u80 Z805 80),Z1754,(R u63 Z2401 63),Z3741⟩,⟨Z1052,(R u34 Z1918 34),Z2762,Z3900⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3931,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z1094 18),(R (R Z2006 u71 71) u111 111),Z2872⟩,⟨⟨(R u1 Z426 1),Z4108,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1274,(R u34 Z2132 34),(R Z3228 u125 125)⟩,⟨Z633,(R (R Z1495 u95 95) u125 125),(R (R Z2326 u111 111) u125 125),Z3593⟩,⟨Z922,(R u34 Z1800 34),Z2610,Z3800⟩⟩,⟨⟨⟨Z176,Z3957,Z176,Z176⟩,(R (R Z1153 u31 31) u55 55),Z2031,Z2922⟩,⟨⟨Z512,Z4128,Z512,Z512⟩,(R u82 Z1323 82),Z2185,Z3327⟩,⟨Z659,(R u32 Z1515 32),Z2344,Z3641⟩,⟨(R Z966 u81 81),Z1852,Z2654,Z3832⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4017,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u32 Z1196 32),Z2059,Z2971⟩,⟨⟨Z542,Z4158,Z542,Z542⟩,Z1381,Z2230,Z3460⟩,⟨(R u80 Z713 80),(R u32 (R (R Z1630 u16 16) u31 31) 32),Z2375,Z3716⟩,⟨Z1023,Z1898,Z2736,Z3875⟩⟩,⟨⟨⟨Z317,Z4047,Z317,Z317⟩,Z1235,Z2094,(R u127 (R u123 Z3063 123) 127)⟩,⟨Z562,Z1447,Z2283,Z3536⟩,⟨(R u80 Z812 80),Z1766,(R Z2458 u16 16),Z3758⟩,⟨Z1063,(R u98 Z1937 98),(R Z2778 u50 50),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3937,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1109 82),Z2011,(R Z2883 u55 55)⟩,⟨⟨(R u65 Z446 65),(R (R Z4112 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1286 u81 81),(R u98 Z2151 98),(R u63 Z3267 63)⟩,⟨Z645,Z1500,Z2330,Z3602⟩,⟨Z936,(R u34 Z1811 34),(R (R Z2620 u55 55) u59 59),Z3806⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3964,(R Z193 u66 66),(R Z193 u66 66)⟩,(R (R Z1176 u71 71) u95 95),Z2041,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z518,Z4132,Z518,Z518⟩,(R u82 Z1332 82),(R Z2196 u59 59),Z3335⟩,⟨Z665,Z1533,Z2357,Z3661⟩,⟨(R u18 Z972 18),Z1867,Z2680,Z3839⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4028,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u32 Z1202 32),Z2065,Z2997⟩,⟨⟨Z546,Z4162,Z546,Z546⟩,(R Z1388 u95 95),(R Z2249 u60 60),Z3465⟩,⟨(R (R Z745 u16 16) u31 31),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z2385 63),Z3722⟩,⟨Z1037,(R Z1904 u97 97),(R (R Z2750 u119 119) u125 125),Z3882⟩⟩,⟨⟨⟨Z323,Z4054,Z323,Z323⟩,Z1245,Z2103,Z3195⟩,⟨Z568,Z1464,(R Z2297 u61 61),Z3553⟩,⟨(R u80 Z821 80),Z1778,(R u80 Z2476 80),Z3764⟩,⟨(R Z1070 u81 81),(R u98 Z1948 98),Z2783,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3944,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1120 82),Z2018,Z2904⟩,⟨⟨(R u65 Z452 65),Z4118,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1297 18),(R u98 Z2160 98),(R u63 (R u32 Z3274 32) 63)⟩,⟨Z650,(R u32 Z1504 32),Z2335,Z3617⟩,⟨Z949,(R u98 Z1828 98),Z2630,Z3813⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3971,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2045,Z2947⟩,⟨⟨Z524,Z4138,Z524,Z524⟩,Z1343,(R u123 Z2210 123),Z3372⟩,⟨Z669,Z1545,Z2362,Z3682⟩,⟨(R u18 Z984 18),(R Z1875 u33 33),(R (R Z2697 u114 114) u124 124),Z3848⟩⟩,⟨⟨⟨Z304,Z4034,Z304,Z304⟩,Z1214,Z2076,(R (R Z3013 u114 114) u124 124)⟩,⟨⟨Z554,Z4166,Z554,Z554⟩,(R u32 Z1400 32),Z2256,Z3491⟩,⟨(R Z750 u31 31),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z2394 63),Z3735⟩,⟨(R Z1044 u17 17),(R u34 Z1911 34),Z2755,Z3886⟩⟩,⟨⟨⟨(R u80 Z399 80),Z4060,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1254,(R Z2115 u97 97),(R Z3201 u61 61)⟩,⟨Z619,(R (R Z1471 u31 31) u61 61),(R Z2302 u61 61),Z3574⟩,⟨(R (R u80 Z829 80) u96 96),Z1789,Z2499,Z3786⟩,⟨Z1076,Z1965,Z2794,Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3928,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1087 18),(R Z1984 u55 55),(R Z2805 u114 114)⟩,⟨⟨(R u1 Z421 1),Z4103,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1267,(R u34 Z2125 34),(R (R Z3225 u125 125) u128 128)⟩,⟨Z630,Z1481,(R (R Z2323 u111 111) u125 125),Z3582⟩,⟨(R u82 Z910 82),(R Z1795 u97 97),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3793⟩⟩,⟨⟨⟨Z172,Z3952,Z172,Z172⟩,Z1135,Z2026,(R Z2911 u128 128)⟩,⟨⟨Z491,Z4123,Z491,Z491⟩,(R u82 Z1316 82),Z2172,Z3323⟩,⟨Z656,(R u32 Z1512 32),Z2341,Z3633⟩,⟨Z961,(R u98 Z1839 98),(R Z2643 u119 119),Z3829⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3978,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1190 32),Z2054,Z2958⟩,⟨⟨Z532,Z4155,Z532,Z532⟩,(R (R Z1366 u31 31) u59 59),Z2223,Z3445⟩,⟨(R Z695 u16 16),(R u32 (R (R Z1627 u16 16) u31 31) 32),Z2369,Z3691⟩,⟨(R u82 Z1009 82),Z1892,(R (R Z2722 u55 55) u61 61),Z3868⟩⟩,⟨⟨⟨Z310,Z4044,Z310,Z310⟩,(R Z1229 u96 96),(R Z2089 u33 33),(R u127 (R u123 Z3057 123) 127)⟩,⟨Z559,(R (R Z1443 u96 96) u124 124),(R Z2273 u124 124),Z3517⟩,⟨(R u80 Z807 80),Z1763,(R u63 Z2402 63),Z3745⟩,⟨Z1053,(R u34 Z1922 34),Z2767,Z3901⟩⟩⟩,⟨⟨⟨⟨Z88,Z3934,Z88,Z88⟩,(R u82 Z1103 82),(R (R (R Z2008 u71 71) u111 111) u119 119),Z2875⟩,⟨⟨(R u65 Z437 65),Z4109,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1277,(R u34 Z2134 34),(R u63 Z3235 63)⟩,⟨Z634,(R (R Z1496 u95 95) u125 125),(R Z2327 u125 125),Z3594⟩,⟨Z924,(R u34 Z1801 34),(R (R Z2615 u55 55) u59 59),Z3801⟩⟩,⟨⟨⟨Z184,Z3958,Z184,Z184⟩,(R (R Z1154 u31 31) u55 55),Z2034,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z513,Z4129,Z513,Z513⟩,(R u82 Z1325 82),(R Z2191 u59 59),Z3328⟩,⟨Z660,(R u32 Z1516 32),Z2345,Z3644⟩,⟨(R Z967 u81 81),Z1854,(R (R Z2671 u50 50) u60 60),Z3833⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4018,(R Z244 u71 71),(R Z244 u71 71)⟩,(R u32 Z1197 32),Z2060,Z2972⟩,⟨⟨Z543,Z4159,Z543,Z543⟩,(R u123 Z1382 123),Z2236,Z3462⟩,⟨Z716,(R u32 (R (R Z1631 u16 16) u31 31) 32),Z2377,Z3718⟩,⟨Z1025,(R Z1900 u97 97),Z2745,Z3879⟩⟩,⟨⟨⟨Z318,(R (R Z4048 u60 60) u124 124),Z318,Z318⟩,Z1236,Z2096,(R (R u123 Z3068 123) u124 124)⟩,⟨Z563,Z1452,Z2285,Z3540⟩,⟨(R u80 Z814 80),(R Z1768 u33 33),(R Z2459 u16 16),Z3759⟩,⟨Z1064,(R u98 Z1938 98),(R Z2779 u50 50),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z3938 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1113 82),Z2013,(R Z2884 u55 55)⟩,⟨⟨(R u65 Z447 65),Z4113,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1288,(R u98 Z2152 98),(R u63 (R u32 Z3268 32) 63)⟩,⟨Z646,(R u32 Z1501 32),Z2331,Z3613⟩,⟨(R Z940 u17 17),(R u34 Z1813 34),(R u123 Z2622 123),Z3808⟩⟩,⟨⟨⟨Z194,Z3965,Z194,Z194⟩,(R (R Z1177 u95 95) u119 119),Z2042,(R u123 Z2940 123)⟩,⟨⟨Z519,Z4135,Z519,Z519⟩,(R u82 Z1334 82),Z2198,Z3337⟩,⟨Z666,Z1534,Z2358,Z3665⟩,⟨(R u18 Z974 18),Z1868,Z2692,Z3840⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4030,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1205,Z2067,Z2998⟩,⟨⟨Z547,(R (R Z4163 u60 60) u124 124),Z547,Z547⟩,Z1394,Z2250,Z3467⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1735 98),(R u63 Z2388 63),Z3724⟩,⟨Z1038,Z1905,(R Z2751 u125 125),Z3883⟩⟩,⟨⟨⟨Z353,Z4055,Z353,Z353⟩,Z1247,Z2109,(R Z3198 u61 61)⟩,⟨Z575,(R Z1468 u31 31),Z2298,Z3559⟩,⟨(R (R u80 Z824 80) u96 96),Z1779,(R u80 Z2479 80),Z3765⟩,⟨(R Z1071 u81 81),(R u98 Z1950 98),Z2787,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3945,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1121 82),Z2019,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z455,Z4119,Z455,Z455⟩,(R u18 Z1299 18),(R u98 Z2161 98),Z3317⟩,⟨Z651,Z1506,Z2336,Z3618⟩,⟨Z950,(R u98 Z1829 98),(R u123 Z2634 123),Z3816⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3972,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1182,Z2046,Z2948⟩,⟨⟨Z525,(R (R Z4139 u60 60) u124 124),Z525,Z525⟩,Z1344,Z2211,Z3382⟩,⟨Z670,Z1546,Z2363,Z3683⟩,⟨(R u18 Z985 18),(R Z1877 u33 33),(R (R Z2699 u114 114) u124 124),Z3849⟩⟩,⟨⟨⟨Z305,Z4038,Z305,Z305⟩,Z1215,Z2077,(R (R Z3015 u114 114) u124 124)⟩,⟨⟨Z555,(R (R Z4167 u60 60) u124 124),Z555,Z555⟩,(R u32 Z1406 32),Z2258,Z3493⟩,⟨(R u80 Z751 80),Z1746,(R u63 Z2396 63),Z3737⟩,⟨(R Z1046 u17 17),(R u34 Z1912 34),Z2756,Z3895⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4061,(R Z402 u71 71),(R Z402 u71 71)⟩,(R Z1256 u17 17),(R Z2116 u97 97),Z3220⟩,⟨Z621,(R Z1472 u61 61),Z2307,Z3575⟩,⟨(R u18 Z890 18),Z1790,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3787⟩,⟨(R u18 Z1077 18),Z1971,Z2799,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3929,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1088 18),Z1985,Z2859⟩,⟨⟨(R u1 Z423 1),Z4104,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1268,(R u34 Z2128 34),(R (R Z3226 u125 125) u128 128)⟩,⟨Z631,Z1490,(R Z2324 u111 111),Z3589⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1796 u97 97),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3794⟩⟩,⟨⟨⟨Z173,Z3955,Z173,Z173⟩,Z1141,Z2028,Z2912⟩,⟨⟨(R Z506 u66 66),Z4124,(R Z506 u66 66),(R Z506 u66 66)⟩,(R u82 Z1319 82),Z2174,Z3324⟩,⟨Z657,(R u32 Z1513 32),Z2342,Z3635⟩,⟨Z962,(R u98 Z1840 98),Z2647,Z3830⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z3979 u60 60) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u32 Z1191 32),Z2056,(R Z2963 u125 125)⟩,⟨⟨Z539,(R (R Z4156 u60 60) u124 124),Z539,Z539⟩,(R (R Z1367 u31 31) u59 59),Z2224,Z3456⟩,⟨(R u80 Z700 80),(R u32 (R Z1628 u31 31) 32),Z2371,Z3697⟩,⟨(R u82 Z1011 82),Z1893,(R (R Z2724 u55 55) u61 61),Z3873⟩⟩,⟨⟨⟨Z314,Z4045,Z314,Z314⟩,(R Z1230 u96 96),Z2091,(R u127 (R u123 Z3061 123) 127)⟩,⟨Z560,(R (R Z1445 u96 96) u124 124),Z2276,Z3521⟩,⟨(R u80 Z808 80),Z1764,Z2435,Z3749⟩,⟨Z1057,(R u98 Z1932 98),Z2768,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3935,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1107 82),(R (R (R Z2009 u71 71) u111 111) u119 119),(R Z2880 u55 55)⟩,⟨⟨(R u65 Z440 65),Z4110,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1280,(R u98 Z2145 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z639,(R (R Z1497 u95 95) u125 125),(R (R Z2328 u111 111) u125 125),Z3595⟩,⟨Z926,(R u34 Z1802 34),(R (R Z2616 u55 55) u59 59),Z3803⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z3959 u60 60) u124 124),(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1155 u31 31) u55 55),Z2039,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z515,Z4130,Z515,Z515⟩,(R u82 Z1329 82),(R Z2193 u59 59),Z3331⟩,⟨Z663,Z1525,Z2354,Z3649⟩,⟨Z970,Z1855,(R (R Z2673 u50 50) u60 60),Z3835⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4023,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u32 Z1199 32),Z2063,(R (R Z2989 u50 50) u60 60)⟩,⟨⟨Z544,(R (R Z4160 u60 60) u124 124),Z544,Z544⟩,(R u123 Z1383 123),Z2241,Z3463⟩,⟨Z724,(R u32 (R Z1632 u16 16) 32),Z2380,Z3719⟩,⟨Z1027,(R Z1901 u97 97),(R (R Z2747 u119 119) u125 125),Z3880⟩⟩,⟨⟨⟨Z320,Z4049,Z320,Z320⟩,Z1239,Z2097,Z3177⟩,⟨Z564,Z1453,Z2287,Z3543⟩,⟨(R u80 Z816 80),(R Z1769 u33 33),(R Z2460 u16 16),Z3762⟩,⟨Z1065,(R u98 Z1942 98),Z2781,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3939,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1115 82),Z2015,Z2897⟩,⟨⟨(R u65 Z449 65),Z4114,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1290 18),(R u98 Z2154 98),(R u63 Z3272 63)⟩,⟨Z647,(R u32 Z1502 32),Z2332,Z3614⟩,⟨(R Z941 u17 17),(R u98 Z1826 98),(R u123 Z2628 123),Z3809⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3969,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2043,(R u123 Z2941 123)⟩,⟨⟨Z520,Z4136,Z520,Z520⟩,Z1337,(R u123 Z2199 123),Z3339⟩,⟨Z667,Z1535,Z2359,Z3670⟩,⟨(R u18 Z981 18),Z1872,(R (R Z2694 u114 114) u124 124),Z3841⟩⟩,⟨⟨⟨Z302,Z4031,Z302,Z302⟩,Z1211,Z2070,Z3001⟩,⟨⟨Z550,Z4164,Z550,Z550⟩,(R u32 Z1395 32),Z2253,Z3488⟩,⟨(R (R Z748 u16 16) u31 31),(R u98 Z1736 98),(R u63 Z2390 63),Z3726⟩,⟨Z1039,(R u34 Z1906 34),(R (R Z2752 u119 119) u125 125),Z3884⟩⟩,⟨⟨⟨(R Z377 u16 16),Z4056,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1248,(R Z2112 u97 97),(R Z3199 u61 61)⟩,⟨Z615,(R (R Z1469 u31 31) u61 61),(R Z2299 u61 61),Z3560⟩,⟨(R (R u80 Z826 80) u96 96),Z1781,(R (R Z2482 u111 111) u128 128),Z3774⟩,⟨(R Z1072 u81 81),Z1958,Z2788,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z3949,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1129,Z2020,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z459,Z4120,Z459,Z459⟩,(R u18 Z1302 18),(R u98 Z2163 98),Z3318⟩,⟨Z652,Z1507,Z2337,Z3619⟩,⟨Z951,(R u98 Z1836 98),(R u123 Z2635 123),Z3817⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3975,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 Z1184 32),Z2047,(R u123 Z2952 123)⟩,⟨⟨Z529,Z4140,Z529,Z529⟩,Z1349,(R u123 Z2212 123),Z3385⟩,⟨Z671,(R Z1547 u96 96),Z2364,Z3684⟩,⟨(R u82 Z997 82),Z1880,Z2700,Z3854⟩⟩,⟨⟨⟨Z307,Z4039,Z307,Z307⟩,Z1218,Z2080,(R (R Z3017 u114 114) u124 124)⟩,⟨Z556,(R u32 Z1411 32),Z2262,Z3495⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1751,(R u63 Z2398 63),Z3738⟩,⟨(R Z1048 u17 17),(R u34 Z1916 34),Z2757,Z3896⟩⟩,⟨⟨⟨Z406,Z4062,Z406,Z406⟩,(R Z1259 u17 17),Z2117,Z3222⟩,⟨Z622,(R (R Z1473 u31 31) u61 61),Z2309,Z3577⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1791,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3789⟩,⟨(R u18 Z1081 18),(R Z1979 u55 55),(R Z2800 u114 114),Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3930,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1089 18),(R (R Z2005 u111 111) u119 119),Z2871⟩,⟨⟨(R u1 Z424 1),Z4105,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1273,(R u34 Z2131 34),(R (R Z3227 u125 125) u128 128)⟩,⟨Z632,(R Z1494 u95 95),(R (R Z2325 u111 111) u125 125),Z3591⟩,⟨Z917,Z1799,Z2594,Z3799⟩⟩,⟨⟨⟨Z174,Z3956,Z174,Z174⟩,(R (R Z1151 u31 31) u55 55),Z2029,Z2921⟩,⟨⟨(R Z510 u66 66),Z4127,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1322 82),Z2179,Z3325⟩,⟨Z658,(R u32 Z1514 32),Z2343,Z3639⟩,⟨(R Z965 u81 81),(R u98 Z1841 98),Z2653,Z3831⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3980,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1192,Z2057,Z2965⟩,⟨⟨Z541,Z4157,Z541,Z541⟩,(R u123 Z1376 123),Z2228,Z3458⟩,⟨(R u80 Z701 80),(R u32 (R (R Z1629 u16 16) u31 31) 32),Z2374,Z3706⟩,⟨(R u82 Z1012 82),Z1894,(R (R Z2726 u55 55) u61 61),Z3874⟩⟩,⟨⟨⟨Z315,Z4046,Z315,Z315⟩,(R Z1234 u96 96),Z2093,(R u127 (R u123 Z3062 123) 127)⟩,⟨Z561,(R (R Z1446 u96 96) u124 124),Z2281,Z3524⟩,⟨(R u80 Z810 80),Z1765,Z2446,Z3756⟩,⟨Z1058,(R u98 Z1936 98),(R Z2776 u50 50),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3936,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1108 82),(R (R (R Z2010 u71 71) u111 111) u119 119),(R Z2881 u55 55)⟩,⟨⟨(R u65 Z443 65),Z4111,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1285 u81 81),(R u98 Z2148 98),(R u63 Z3266 63)⟩,⟨Z643,(R (R Z1499 u95 95) u125 125),Z2329,Z3596⟩,⟨Z935,(R u34 Z1810 34),(R (R Z2619 u55 55) u59 59),Z3805⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3960,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1156,Z2040,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z517,(R (R Z4131 u60 60) u124 124),Z517,Z517⟩,(R u82 Z1331 82),(R Z2195 u59 59),Z3333⟩,⟨Z664,Z1532,Z2356,Z3651⟩,⟨(R u18 Z971 18),Z1866,Z2679,Z3837⟩⟩,⟨⟨⟨Z275,Z4025,Z275,Z275⟩,(R u32 Z1200 32),Z2064,(R (R Z2991 u50 50) u60 60)⟩,⟨⟨Z545,Z4161,Z545,Z545⟩,(R u123 Z1387 123),(R Z2247 u60 60),Z3464⟩,⟨Z735,(R u34 Z1719 34),Z2381,Z3721⟩,⟨Z1032,(R Z1903 u97 97),(R (R Z2748 u119 119) u125 125),Z3881⟩⟩,⟨⟨⟨Z322,Z4053,Z322,Z322⟩,Z1242,Z2102,Z3194⟩,⟨Z565,Z1455,Z2294,Z3546⟩,⟨(R u80 Z818 80),Z1777,(R u80 Z2474 80),Z3763⟩,⟨Z1069,(R u98 Z1943 98),Z2782,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3940,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1119 82),Z2016,Z2901⟩,⟨⟨(R u65 Z450 65),Z4115,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1293 18),(R u98 Z2157 98),(R u63 (R u32 Z3273 32) 63)⟩,⟨Z648,(R u32 Z1503 32),Z2333,Z3615⟩,⟨Z948,(R u98 Z1827 98),(R u123 Z2629 123),Z3810⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3970,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2044,(R u123 Z2942 123)⟩,⟨⟨Z522,Z4137,Z522,Z522⟩,Z1341,(R u123 Z2204 123),Z3341⟩,⟨Z668,Z1536,Z2361,Z3680⟩,⟨(R u18 Z983 18),(R Z1874 u33 33),(R (R Z2695 u114 114) u124 124),Z3847⟩⟩,⟨⟨⟨Z303,(R (R Z4032 u60 60) u124 124),Z303,Z303⟩,Z1212,Z2074,Z3010⟩,⟨⟨Z551,(R (R Z4165 u60 60) u124 124),Z551,Z551⟩,(R u32 Z1399 32),Z2254,Z3489⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 Z1739 98),(R u63 Z2392 63),Z3733⟩,⟨Z1043,(R u34 Z1910 34),Z2753,Z3885⟩⟩,⟨⟨⟨(R Z379 u16 16),Z4059,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1251,(R Z2114 u97 97),(R Z3200 u61 61)⟩,⟨Z618,(R (R Z1470 u31 31) u61 61),(R Z2300 u61 61),Z3572⟩,⟨(R (R u80 Z827 80) u96 96),Z1782,Z2488,Z3784⟩,⟨(R Z1074 u81 81),Z1962,Z2793,(R (R Z3916 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3950,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1130,Z2021,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z486,Z4121,Z486,Z486⟩,(R u18 Z1303 18),Z2166,Z3319⟩,⟨Z653,Z1509,Z2338,Z3620⟩,⟨Z953,(R u98 Z1837 98),Z2636,Z3823⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3976,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u32 Z1187 32),Z2051,(R u123 Z2953 123)⟩,⟨⟨Z530,Z4153,Z530,Z530⟩,(R (R Z1363 u31 31) u59 59),(R u123 Z2216 123),Z3395⟩,⟨Z681,(R Z1552 u96 96),Z2365,Z3686⟩,⟨(R u82 Z1000 82),Z1881,Z2719,Z3861⟩⟩,⟨⟨⟨Z308,Z4040,Z308,Z308⟩,Z1224,Z2083,(R u127 (R u123 Z3055 123) 127)⟩,⟨Z557,(R Z1418 u60 60),Z2267,Z3496⟩,⟨(R u80 Z804 80),Z1752,(R u63 Z2399 63),Z3739⟩,⟨Z1051,(R u34 Z1917 34),Z2761,Z3897⟩⟩,⟨⟨⟨(R u1 Z417 1),(R (R Z4063 u60 60) u124 124),(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1260 u17 17),(R u34 Z2119 34),Z3223⟩,⟨Z626,Z1478,Z2311,Z3578⟩,⟨(R u82 Z906 82),(R Z1793 u97 97),Z2525,Z3791⟩,⟨(R u18 Z1082 18),(R Z1982 u55 55),(R Z2802 u114 114),Z3923⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
