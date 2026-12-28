import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2569703 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 32439284441139) (lf 131407277777095) (lf 105562780467216)) (node (lf 10035389090457605750796) (lf 103916399583387) (lf 1657386792527921232) (lf 1966192)) (node (lf 119307817394313) (lf 129206375243915) (lf 139104664527037) (lf 119307817394313)) (node (lf 127005338427527) (lf 122610110881943) (lf 3350935) (lf 127005338427527))) (node (node (lf 11208417415) (lf 7852171315) (lf 16175145191) (lf 131951596797976)) (node (lf 5570453523) (lf 106115557187741) (lf 134706483716307) (lf 138554169589866)) (node (lf 10537361547) (lf 15906480269) (lf 3293443) (lf 10537361547)) (node (lf 102816082649227) (lf 119311441666201) (lf 3424599) (lf 102816082649227))) (node (node (lf 9597722763) (lf 101167352135830) (lf 131407411962027) (lf 117659421818926)) (node (lf 116558434312338) (lf 106115489988768) (lf 139104933028053) (lf 116558434312338)) (node (lf 121508719730837) (lf 63227757764691) (lf 3326235) (lf 121508719730837)) (node (lf 25841409253391) (lf 122060556353690) (lf 3424615) (lf 25841409253391))) (node (node (lf 112160656171146) (lf 16711622839) (lf 139104127639757) (lf 128655343566906)) (node (lf 118209782161559) (lf 1646665) (lf 1024115) (lf 118209782161559)) (node (lf 105563922071696) (lf 6241820693) (lf 3359023) (lf 105563922071696)) (node (lf 35737416622097) (lf 139103053652125) (lf 3252619) (lf 35737416622097)))) (node (node (node (lf 9799024774) (lf 11289920813158069854226) (lf 1071984270166999238) (lf 131951059927056)) (node (lf 97317584773261) (lf 103366643761306) (lf 132507057856721) (lf 128657222615126)) (node (lf 7969822186296669536392) (lf 6241787981) (lf 139104597409980) (lf 7969822186296669536392)) (node (lf 1368201) (lf 999917878962077846) (lf 3473729) (lf 1368201))) (node (node (lf 40133852274697) (lf 7852236853) (lf 16712081641) (lf 100066027552796)) (node (lf 10403111059) (lf 105565801365660) (lf 134156727894226) (lf 136355683172466)) (node (lf 837755303000948874) (lf 5436448785) (lf 3482023) (lf 837755303000948874)) (node (lf 102266259726474) (lf 1117012018962530504) (lf 3318163) (lf 102266259726474))) (node (node (lf 10403045515) (lf 1515577) (lf 1071986469458690218) (lf 105565330604086)) (node (lf 3691192343) (lf 1745097) (lf 2039929) (lf 3691192343)) (node (lf 8117414155484147122316) (lf 14430150867) (lf 3440927) (lf 8117414155484147122316)) (node (lf 1360113478899384334) (lf 1810525) (lf 3342697) (lf 1360113478899384334))) (node (node (lf 3154255887) (lf 136902151184537) (lf 138554573168844) (lf 138550948364346)) (node (lf 963853893275631750) (lf 5973286921) (lf 942139) (lf 963853893275631750)) (node (lf 56628540203047) (lf 16443416787) (lf 3522863) (lf 56628540203047)) (node (lf 62126769446957) (lf 23623041104) (lf 3473785) (lf 62126769446957)))) (node (node (node (lf 2617368583) (lf 133602945163411) (lf 1071984270166769830) (lf 85772107743256)) (node (lf 7674638256168252850316) (lf 35738222026797) (lf 1085498367650955440) (lf 138552827412566)) (node (lf 1946378259) (lf 14027432139) (lf 1958111) (lf 1946378259)) (node (lf 1908913) (lf 5973401673) (lf 3178821) (lf 1908913))) (node (node (lf 10268844169) (lf 1396146674501730326) (lf 7315742819) (lf 126454307012636)) (node (lf 14161240211) (lf 35738222010417) (lf 2007157) (lf 14161240211)) (node (lf 33537051025421) (lf 12396716465226405969936) (lf 3457297) (lf 33537051025421)) (node (lf 7315234859) (lf 14967087259) (lf 3473761) (lf 7315234859))) (node (node (lf 13624369291) (lf 66524279136281) (lf 1941613) (lf 131953610063926)) (node (lf 5838659603) (lf 1468229558448218118) (lf 1693419987324829752) (lf 5838659603)) (node (lf 19193315342) (lf 14430134419) (lf 3178789) (lf 19193315342)) (node (lf 792729753094504590) (lf 6241755165) (lf 3375473) (lf 792729753094504590))) (node (node (lf 96216999387271) (lf 4094124075) (lf 16040943847) (lf 128655746220096)) (node (lf 1253401) (lf 15638012103) (lf 8389566557) (lf 1253401)) (node (lf 12282355879) (lf 16443482325) (lf 3359031) (lf 12282355879)) (node (lf 16174686383) (lf 15705358563) (lf 3277179) (lf 16174686383)))) (node (node (node (lf 10134560903) (lf 133053390676114) (lf 66527500755017) (lf 1245208)) (node (lf 1812127763) (lf 68723839311925) (lf 7852679251) (lf 136354877866086)) (node (lf 3959644171) (lf 14832771277) (lf 3195139) (lf 3959644171)) (node (lf 1044936280432230536) (lf 8120901657) (lf 3162439) (lf 1044936280432230536))) (node (node (lf 1138699) (lf 101717107859607) (lf 130307900334283) (lf 138548935098396)) (node (lf 46731190542357) (lf 175926222979120) (lf 13724936101522781667380) (lf 46731190542357)) (node (lf 121506840682651) (lf 114912656949392) (lf 3424537) (lf 121506840682651)) (node (lf 7315365933) (lf 14967005387) (lf 3162467) (lf 7315365933))) (node (node (lf 112709673787531) (lf 12953526455) (lf 13429734148749316948012) (lf 105565599039546)) (node (lf 100615582834835) (lf 126458200129735) (lf 136905574121656) (lf 100615582834835)) (node (lf 106113677893777) (lf 6241820755) (lf 3309861) (lf 106113677893777)) (node (lf 1071952929991475342) (lf 14832803997) (lf 3506545) (lf 1071952929991475342))) (node (node (lf 95667109314694) (lf 3959775259) (lf 1974385) (lf 138551351017536)) (node (lf 88520954929289) (lf 14564270217) (lf 8389369917) (lf 88520954929289)) (node (lf 15503646887) (lf 1540279456911474710) (lf 3522871) (lf 15503646887)) (node (lf 16174817457) (lf 1612345848116297766) (lf 3383707) (lf 16174817457))))) (node (node (node (node (lf 1138823) (lf 63225610018867) (lf 131407143526599) (lf 1179664)) (node (lf 10035389090457605750792) (lf 102816351084699) (lf 1657386792527921200) (lf 1982578)) (node (lf 119309428072601) (lf 15772246155) (lf 139104664395965) (lf 119309428072601)) (node (lf 127005875298439) (lf 119311441649815) (lf 3375425) (lf 127005875298439))) (node (node (lf 13355901063) (lf 4094107701) (lf 136904835915977) (lf 133051108442136)) (node (lf 10134659219) (lf 139101174472891) (lf 134706483716275) (lf 133057014022256)) (node (lf 12550643867) (lf 8707854109071898132620) (lf 3326211) (lf 12550643867)) (node (lf 129205167055019) (lf 136903762043033) (lf 3490135) (lf 129205167055019))) (node (node (lf 10403029131) (lf 828762948696850582) (lf 131407411765419) (lf 131953073193006)) (node (lf 116558702747794) (lf 106115221553312) (lf 136355885498580) (lf 116558702747794)) (node (lf 8117288054694580748428) (lf 47834460741651) (lf 3391773) (lf 8117288054694580748428)) (node (lf 11142049619144025096206) (lf 122060556288154) (lf 3457383) (lf 11142049619144025096206))) (node (node (lf 1171471) (lf 136901614297241) (lf 139104396091597) (lf 131953878499386)) (node (lf 118209782145171) (lf 5436416071) (lf 1024107) (lf 118209782145171)) (node (lf 19596214316) (lf 7852433429) (lf 3440943) (lf 19596214316)) (node (lf 62126769446959) (lf 1827031) (lf 3375481) (lf 62126769446959)))) (node (node (node (lf 1105927) (lf 11289920815357093109778) (lf 1071984270166999206) (lf 133050571571216)) (node (lf 6493974569610265067656) (lf 102816283967642) (lf 1085498367919587536) (lf 131955757547606)) (node (lf 7969822190145161576584) (lf 7315529805) (lf 139104597278908) (lf 7969822190145161576584)) (node (lf 1908903) (lf 999917328870719638) (lf 3506497) (lf 1908903))) (node (node (lf 1188989885655097350) (lf 1499191) (lf 16175145161) (lf 102265050841116)) (node (lf 12013723795) (lf 138551150198940) (lf 134156727894194) (lf 138554706460786)) (node (lf 1286173) (lf 7583965257) (lf 3514795) (lf 1286173)) (node (lf 128654538793098) (lf 977398781112287384) (lf 3375457) (lf 128654538793098))) (node (node (lf 11476787339) (lf 35737953558581) (lf 1071986469458493610) (lf 1490998)) (node (lf 5838675991) (lf 1745101) (lf 1693419988130267224) (lf 5838675991)) (node (lf 1812127759) (lf 133605092925651) (lf 3473695) (lf 1812127759)) (node (lf 1360112928808026126) (lf 8389369941) (lf 3244397) (lf 1360112928808026126))) (node (node (lf 3154239499) (lf 16711622809) (lf 16175194347) (lf 1572928)) (node (lf 963870386017198226) (lf 7047028745) (lf 876603) (lf 963870386017198226)) (node (lf 56628003266567) (lf 14832836821) (lf 3277107) (lf 56628003266567)) (node (lf 62126769446929) (lf 1859683) (lf 3539321) (lf 62126769446929)))) (node (node (node (lf 4764852231) (lf 133603213598867) (lf 1071983720075411622) (lf 100065759117336)) (node (lf 7674638256168252850312) (lf 35738222026781) (lf 1085497268139327664) (lf 128658296356966)) (node (lf 1946378251) (lf 14832738507) (lf 1949918) (lf 1946378251)) (node (lf 1515657) (lf 8120901719) (lf 3227973) (lf 1515657))) (node (node (lf 110511187435657) (lf 1396146124410372118) (lf 131407546245347) (lf 128653330300956)) (node (lf 14161436819) (lf 1441187618913452080) (lf 68727597867123) (lf 14161436819)) (node (lf 51131384569883) (lf 132505178579089) (lf 3490065) (lf 51131384569883)) (node (lf 4094042157) (lf 14832787659) (lf 3490145) (lf 4094042157))) (node (node (lf 13624500363) (lf 66524816023605) (lf 68727060930667) (lf 133053121708086)) (node (lf 3691175943) (lf 127008023060679) (lf 136905641238745) (lf 3691175943)) (node (lf 157231907782670) (lf 133605092909203) (lf 3195173) (lf 157231907782670)) (node (lf 1071953480082866342) (lf 8389369885) (lf 3441009) (lf 1071953480082866342))) (node (node (lf 79174434898054) (lf 4094124059) (lf 16040943791) (lf 131954281152576)) (node (lf 10330573028832560988180) (lf 14564335817) (lf 8389566525) (lf 10330573028832560988180)) (node (lf 11745419399) (lf 14832803989) (lf 3424567) (lf 11745419399)) (node (lf 132504104607919) (lf 16242229475) (lf 3375485) (lf 132504104607919)))) (node (node (node (lf 10134610055) (lf 3825639475) (lf 1621361844068098120) (lf 117657945423896)) (node (lf 5570224147) (lf 35738221912093) (lf 7852679219) (lf 131957099724906)) (node (lf 10404224881745549475850) (lf 15906513101) (lf 3227907) (lf 10404224881745549475850)) (node (lf 1400875) (lf 136903762043093) (lf 3244369) (lf 1400875))) (node (node (lf 1812062219) (lf 100617327796375) (lf 130307900334251) (lf 100067235512366)) (node (lf 10182981059645553156114) (lf 106115557105825) (lf 139104933028083) (lf 10182981059645553156114)) (node (lf 103914386186389) (lf 131955422757008) (lf 3490073) (lf 103914386186389)) (node (lf 1433647) (lf 14967005339) (lf 3260771) (lf 1433647))) (node (node (lf 112710479093899) (lf 106115288719513) (lf 13429788191944845393964) (lf 1523770)) (node (lf 118207768879251) (lf 117661167575174) (lf 136905573990584) (lf 118207768879251)) (node (lf 106113677861009) (lf 5704933397) (lf 3326245) (lf 106113677861009)) (node (lf 1450033) (lf 16980353229) (lf 3539313) (lf 1450033))) (node (node (lf 1187857) (lf 11584825526706189451290) (lf 62129722695729) (lf 1753174)) (node (lf 119307817394327) (lf 8560262142083443769480) (lf 68727329235005) (lf 119307817394327)) (node (lf 15503515783) (lf 1540279456911376406) (lf 3211577) (lf 15503515783)) (node (lf 16174686353) (lf 1612345848116068390) (lf 83572547584016) (lf 16174686353))))) (node (node (node (node (lf 1204359) (lf 32439284424723) (lf 131407143526567) (lf 126453501706256)) (node (lf 88520417992841) (lf 103366643826858) (lf 1657386792527724592) (lf 2031736)) (node (lf 6789122479188201341064) (lf 128656552321162) (lf 139104127525053) (lf 6789122479188201341064)) (node (lf 1450151) (lf 999917878962176198) (lf 3408193) (lf 1450151))) (node (node (lf 13356032135) (lf 7852204085) (lf 16712016103) (lf 136349643374616)) (node (lf 10403094675) (lf 139100906021021) (lf 134706483585203) (lf 136355548954736)) (node (lf 12550627475) (lf 1712209) (lf 3350935) (lf 12550627475)) (node (lf 129204361715851) (lf 136903762026649) (lf 3539287) (lf 129204361715851))) (node (node (lf 11476770955) (lf 101167352037526) (lf 129207851638955) (lf 136351119769646)) (node (lf 1237015) (lf 178126521466952) (lf 138554908754132) (lf 1237015)) (node (lf 8117414157133615939732) (lf 63227757748243) (lf 3359007) (lf 8117414157133615939732)) (node (lf 1360113478899417126) (lf 120960373571738) (lf 3506535) (lf 1360113478899417126))) (node (node (lf 1140973579) (lf 12953526425) (lf 131957302051020) (lf 133053390143546)) (node (lf 118209782145159) (lf 7047028807) (lf 1024059) (lf 118209782145159)) (node (lf 1368103) (lf 14564368595) (lf 3457327) (lf 1368103)) (node (lf 62125695688721) (lf 23623073880) (lf 3424633) (lf 62125695688721)))) (node (node (node (lf 1006706695) (lf 102816619585683) (lf 8781695141208057757862) (lf 136349106503696)) (node (lf 7674566190327676371080) (lf 1548349) (lf 1085498367919587504) (lf 133055269191766)) (node (lf 7969822190145161560200) (lf 5436448781) (lf 139104060407996) (lf 7969822190145161560200)) (node (lf 1515697) (lf 1777753) (lf 3522881) (lf 1515697))) (node (node (lf 84122371432583) (lf 1396146674501828646) (lf 16712016073) (lf 105563585773596)) (node (lf 14161207443) (lf 138551351550108) (lf 134156727763122) (lf 138555109113976)) (node (lf 33537051025429) (lf 5436416017) (lf 3547567) (lf 33537051025429)) (node (lf 128655344099466) (lf 1117012018828214424) (lf 3408225) (lf 128655344099466))) (node (node (lf 13624270987) (lf 35737953558553) (lf 1062978719843958954) (lf 117659958689846)) (node (lf 47832447000599) (lf 14228750536) (lf 1693419988130267192) (lf 47832447000599)) (node (lf 19193348118) (lf 16309199059) (lf 3490079) (lf 19193348118)) (node (lf 131403384971431) (lf 6241820701) (lf 3309933) (lf 131403384971431))) (node (node (lf 3154239495) (lf 1531963) (lf 16175194343) (lf 117660629778496)) (node (lf 963870386017198214) (lf 14027399367) (lf 1702428836518248506) (lf 963870386017198214)) (node (lf 1324087980348203014) (lf 16443449557) (lf 3309875) (lf 1324087980348203014)) (node (lf 12953460911) (lf 194621209395299) (lf 3187075) (lf 12953460911)))) (node (node (node (lf 2617434119) (lf 102266796662930) (lf 1908841) (lf 102264782405656)) (node (lf 1812111379) (lf 68723839311931) (lf 1990771) (lf 131956831289446)) (node (lf 3959660571) (lf 15906480331) (lf 3162371) (lf 3959660571)) (node (lf 1908921) (lf 5973401625) (lf 3293509) (lf 1908921))) (node (node (lf 13490135177) (lf 101717107957927) (lf 131407546245323) (lf 131951865233436)) (node (lf 7748434236364146507923) (lf 175926223011896) (lf 68727597867061) (lf 7748434236364146507923)) (node (lf 10478164998020038606860) (lf 132505178546321) (lf 3178773) (lf 10478164998020038606860)) (node (lf 7315267629) (lf 14832787611) (lf 3514795) (lf 7315267629))) (node (node (lf 7453250302387237781643) (lf 66524816023577) (lf 68727060930637) (lf 136351656640566)) (node (lf 5838659591) (lf 118210990497927) (lf 136904835801273) (lf 5838659591)) (node (lf 88521223381137) (lf 16309182611) (lf 3227941) (lf 88521223381137)) (node (lf 1071953480082866318) (lf 12839492372788570325020) (lf 3457393) (lf 1071953480082866318))) (node (node (lf 95667176464522) (lf 3959840811) (lf 16040911023) (lf 133053792796736)) (node (lf 10330573028832560988168) (lf 15638077641) (lf 8389501021) (lf 10330573028832560988168)) (node (lf 15503581351) (lf 1761367) (lf 3473719) (lf 15503581351)) (node (lf 132503030849681) (lf 16242262243) (lf 3391869) (lf 132503030849681)))) (node (node (node (lf 11208351879) (lf 4094074931) (lf 136905372803303) (lf 126454038577176)) (node (lf 3422773267) (lf 68723839311917) (lf 64329148424243) (lf 133056611369066)) (node (lf 10537361555) (lf 14027432077) (lf 3260675) (lf 10537361555)) (node (lf 32438747504683) (lf 119311441764505) (lf 3342675) (lf 32438747504683))) (node (node (lf 2885804043) (lf 828762948696850582) (lf 130307900137643) (lf 105564793733166)) (node (lf 86321931657363) (lf 106115490054320) (lf 136905641320661) (lf 86321931657363)) (node (lf 103914386186381) (lf 131955422724240) (lf 3522841) (lf 103914386186381)) (node (lf 26941189349415) (lf 14966939803) (lf 3342691) (lf 26941189349415))) (node (node (lf 112710479126669) (lf 136902151184567) (lf 139104396091627) (lf 117660227125306)) (node (lf 100615582834823) (lf 126457260597382) (lf 1121530463204868280) (lf 100615582834823)) (node (lf 88521156264080) (lf 7852466261) (lf 3211559) (lf 88521156264080)) (node (lf 35737416622125) (lf 14832738461) (lf 3309941) (lf 35737416622125))) (node (node (lf 44533509398543) (lf 103916399648939) (lf 62129722499121) (lf 1884262)) (node (lf 119307280507017) (lf 15772262603) (lf 14020088509751603462204) (lf 119307280507017)) (node (lf 100617059360903) (lf 1540278906820018198) (lf 3359035) (lf 100617059360903)) (node (lf 1080969475564880016) (lf 1612345298024710182) (lf 95667175669776) (lf 1080969475564880016))))) (node (node (node (node (lf 1204363) (lf 63225610002451) (lf 131407143297191) (lf 128652524994576)) (node (lf 114909770817679) (lf 103366643826842) (lf 1657386792259289136) (lf 2064508)) (node (lf 7969822190145161576596) (lf 1679437) (lf 139104597410012) (lf 7969822190145161576596)) (node (lf 1515687) (lf 999917878962176150) (lf 3440961) (lf 1515687))) (node (node (lf 7305658333200028598407) (lf 4094074901) (lf 136905372803273) (lf 138548666662936)) (node (lf 12013707411) (lf 139101174472861) (lf 133605898215603) (lf 138554572243056)) (node (lf 12550627467) (lf 7583965261) (lf 3449251) (lf 12550627467)) (node (lf 129205167022219) (lf 136903761928345) (lf 3244381) (lf 129205167022219))) (node (node (lf 13624254603) (lf 100617260679318) (lf 1071986469458690250) (lf 102266795671606)) (node (lf 1677910035) (lf 1679561) (lf 138555110105300) (lf 1677910035)) (node (lf 8117414157133615939724) (lf 1522279351851835410) (lf 3408159) (lf 8117414157133615939724)) (node (lf 1360113478899417102) (lf 122059885199514) (lf 3539303) (lf 1360113478899417102))) (node (node (lf 1140973575) (lf 16711688377) (lf 138554371817676) (lf 136351925076026)) (node (lf 819738705199775878) (lf 5436416009) (lf 942187) (lf 819738705199775878)) (node (lf 30239724199943) (lf 14832804051) (lf 3506479) (lf 30239724199943)) (node (lf 35737416605713) (lf 23623073872) (lf 3449251) (lf 35737416605713)))) (node (node (node (lf 4764803079) (lf 133603213631667) (lf 1044962122311188646) (lf 138548129792016)) (node (lf 7674638247921714299016) (lf 35738222026805) (lf 1085498367919390896) (lf 136353804124246)) (node (lf 1269787) (lf 6241755149) (lf 1139544861982818492) (lf 1269787)) (node (lf 1450121) (lf 5973401685) (lf 3547567) (lf 1450121))) (node (node (lf 110510650499207) (lf 1396146674501828630) (lf 1925227) (lf 1277980)) (node (lf 12013756563) (lf 1581121) (lf 133605831098546) (lf 12013756563)) (node (lf 51129237069845) (lf 7583965201) (lf 3211529) (lf 51129237069845)) (node (lf 4094009387) (lf 14967087315) (lf 3440993) (lf 4094009387))) (node (node (lf 11476885643) (lf 66524816023607) (lf 1071985919098699946) (lf 128655075131446)) (node (lf 3691175955) (lf 1630279) (lf 1693419988130136120) (lf 3691175955)) (node (lf 19193348110) (lf 16309215443) (lf 3522847) (lf 19193348110)) (node (lf 131403384971407) (lf 8389369933) (lf 3285391) (lf 131403384971407))) (node (node (lf 96216999387275) (lf 4094124083) (lf 16175194287) (lf 126456722931776)) (node (lf 963870385950048390) (lf 14564270279) (lf 2072701) (lf 963870385950048390)) (node (lf 1324114368627269638) (lf 14564368533) (lf 3326259) (lf 1324114368627269638)) (node (lf 11879702673) (lf 133606435250403) (lf 3219847) (lf 11879702673)))) (node (node (node (lf 4765048839) (lf 133053122240658) (lf 66528037642343) (lf 105563317338136)) (node (lf 3422724115) (lf 35738221977629) (lf 7852679267) (lf 133056342933606)) (node (lf 3959644179) (lf 13758980237) (lf 3187075) (lf 3959644179)) (node (lf 1908873) (lf 66526426882073) (lf 3342661) (lf 1908873))) (node (node (lf 900803498022609030) (lf 101717107957911) (lf 131407546245291) (lf 136349911810076)) (node (lf 29139004497941) (lf 175926223011888) (lf 13724918087124272185396) (lf 29139004497941)) (node (lf 103914654638235) (lf 131955422757064) (lf 3375385) (lf 103914654638235)) (node (lf 4094009357) (lf 14832722075) (lf 3539297) (lf 4094009357))) (node (node (lf 86321394720907) (lf 11511308765289750364184) (lf 68727060930605) (lf 138550679928886)) (node (lf 5838921751) (lf 127008023044231) (lf 136905574121688) (lf 5838921751)) (node (lf 106113677893785) (lf 1089988771796639890) (lf 3260709) (lf 106113677893785)) (node (lf 1071953480082833550) (lf 16980353237) (lf 3482023) (lf 1071953480082833550))) (node (node (lf 95667176464518) (lf 3959840795) (lf 1080995317913796782) (lf 136352327729216)) (node (lf 119307280507029) (lf 15638143177) (lf 8389500989) (lf 119307280507029)) (node (lf 12282290311) (lf 1540279456911474758) (lf 3506487) (lf 12282290311)) (node (lf 12953460881) (lf 1892455) (lf 3416479) (lf 12953460881)))) (node (node (node (lf 13355835527) (lf 3557187605) (lf 132506789404873) (lf 128653061865496)) (node (lf 5570256915) (lf 68723839311901) (lf 7718199347) (lf 136355146301546)) (node (lf 102814874558603) (lf 15906611405) (lf 3285391) (lf 102814874558603)) (node (lf 10994736881380184383498) (lf 136903762043081) (lf 3359063) (lf 10994736881380184383498))) (node (node (lf 2885902347) (lf 101167352135846) (lf 131407411962059) (lf 1425454)) (node (lf 117108525703317) (lf 106115490054304) (lf 139104664576213) (lf 117108525703317)) (node (lf 121508719763613) (lf 1728595) (lf 3244315) (lf 121508719763613)) (node (lf 26941189316623) (lf 122060556353738) (lf 3359079) (lf 26941189316623))) (node (node (lf 112159850864778) (lf 12416639129) (lf 132507057873101) (lf 126456320278586)) (node (lf 118207768879239) (lf 126458200121478) (lf 136904768684216) (lf 118207768879239)) (node (lf 105563922071704) (lf 7852499029) (lf 3162411) (lf 105563922071704)) (node (lf 62125695688749) (lf 16980353181) (lf 3342709) (lf 62125695688749))) (node (node (lf 10035244958226898321416) (lf 103916399648923) (lf 62129454063665) (lf 1917034)) (node (lf 119307817394325) (lf 13758980235) (lf 139104664527069) (lf 119307817394325)) (node (lf 127005875364007) (lf 119311441748119) (lf 3391803) (lf 127005875364007)) (node (lf 1466419) (lf 131407277777123) (lf 100065222246416) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18f2357c34f0709 0x180231ec1e503d6 0x18f631e85fd03c6 0x71a358c2f30599) (w 0x17e42df46b380d2 0x15162fc85448b7f 0x1ade0a686b58b06 0x187235cc5e70ac5)) (q (w 0x17e42c146bb8732 0x1a941cc86208d7b 0x133429485e88d7f 0x14b42c645e98b86) (w 0x1aee35d86988b1b 0x153415c852b0b15 0x1b0e08782868d83 0x161c362c5e70bc9))) (q (q (w 0x17942f385d28d8f 0x1b261f784088ba7 0x1582365c3a10599 0x179c2d746cd8bf2) (w 0x1b461f486cf8bca 0x105c26546d3899e 0x1b5e2a285aa8dab 0x17e42f146d982a2)) (q (w 0x149c2f284ce8db7 0x1b762fc85aa8bcb 0x15822bec5f90af9 0x1b6c2b845618d7a) (w 0x17a62f483f88d7b 0x153a36dc3110d61 0x17842e5454f8a5a 0x14ca22dc45b0aaa)))) (q (q (q (w 0x68c0ec45338b6a 0x172e0b481c48aab 0x91236fc19b0511 0x111a370c0dd02fa) (w 0x83c14246e38942 0x1b9e0f182b88dcb 0x1ba62b285d70a95 0x22375c0df0711)) (q (w 0x93c11646ed8426 0xbb417983888ddf 0x1bce374814e8de3 0x542361c28d0d85) (w 0x15f42c146f58192 0x1bde22e848a8afb 0x111a37cc4bb0959 0x1ad40a846fb88ba))) (q (q (w 0xa8433446fd856e 0xa9432c46ff8cf2 0x16ca37fc6ff054e 0x1c0e2c587018b6a) (w 0x15ca382c1f90585 0x1b5c1f345278a4e 0x47409080088e0f 0x15fe2fb857e8e13)) (q (w 0x156c16285250b2d 0x1b2e1ce86ca8e17 0xada386c17f03a5 0x14a42b2470f8e06) (w 0x1c462c481c90acb 0x8c2389c5f90ae1 0x1b1c26747158d7a 0x1c6638985828e2f))))) (q (q (q (q (w 0x14ac2bb471b8462 0x1c7e2a682310e3b 0x15242d0c5e70b41 0x167a391c37b0e43) (w 0x149c2a4459f8bf2 0x153438e82328bf3 0x1c9e05480ee8e4b 0xb32296c52d0ad1)) (q (w 0xe4c32a456987b6 0x167c2d547298c9a 0x17d62fb85f48e57 0x154a295c52b0a99) (w 0x15360b1857b0bde 0x155c105851f0ad5 0x58c292855a8a3f 0x155e25d84da8a4b))) (q (q (w 0x137a2adc1270511 0xa8c143457b8316 0xa1c02782848e5b 0x1cc636685aa8e5f) (w 0x74a399c351070d 0x68c22547358346 0x116e22d81628e6f 0xada39cc4bb0955)) (q (w 0x12ec26b473b8e22 0x1cfe231848e8e7b 0x5422b9c6b90ae5 0x11d420846b98e46) (w 0x5fc0ec474182fe 0x197c14986308e87 0xfee20b83fa8c63 0x95a3a2c6c102a1)))) (q (q (q (w 0x1ba40a842578a9a 0x7b40eb454d8392 0x36410682408e8f 0xbcc17b84908e93) (w 0x1d3629485d48e97 0x190632083930c89 0x572322c1e10571 0x12c045474f8246)) (q (w 0x7fc1424751808a 0x72a3a9c28d0336 0x17b428a45738ae6 0x58c00085510eab) (w 0x1d6620a84cc8eaf 0x1d6e34f824f0ce1 0x1d760e38561056d 0x145628b85150001))) (q (q (w 0x145e11886bd09a1 0x189235ec28d0569 0x1b7a3afc24d049e 0x94426746df851a) (w 0x1d8e0b483fc8ec3 0x113a2bac5290ae9 0xae23b2c04b009a 0x105c2684767849e)) (q (w 0x1dae22e84488ed3 0x141a294c5290b11 0x14a42ea476d8962 0x12c4146850a8a53) (w 0x1dbe22e85068bab 0xefc2b4c3d70ad1 0x4941a883c68ee3 0x1dd61b684c28ee7)))))) (q (q (q (q (q (w 0xad43bbc719045d 0x1db6228876c8ef3 0xf023bdc3b50511 0x6140ea477d824a) (w 0x15d62ba85c28eff 0x1db22e1c4c30a0d 0xda41ab47818792 0x1e1612c82bc8f07)) (q (w 0x13423c3c4b1099d 0x1af41434789882a 0x1e2e151850a8d7b 0x1e3632181e10c11) (w 0x1e323c7c1bb03c6 0x94433b478d8c7a 0x1e4e1a783c68f23 0x1702229c4530909))) (q (q (w 0x1c5426645c18bce 0x84012838a8e2b 0x1e5e1b582cc8f2b 0x1e662458191091d) (w 0x1e6e1b682f90599 0xc123cec3150609 0xe5c267479f80a2 0x1e8e0ff828a8f43)) (q (w 0x1e9626b819509b5 0x91c3d3c1870481 0x1eae293822e8f53 0xb1400087550b21) (w 0x1d5625686828b23 0x1eb623a847307e1 0x80610082050ead 0xafa102c503098d)))) (q (q (q (w 0x91a3d7c2c1031a 0x83c14547b1841e 0x1c2e38581628f67 0xefa3dac36d0a0d) (w 0x10b426b47b786ca 0x1eee17782da8f73 0xfa2387c70f07c9 0x16d42ec47bd865e)) (q (w 0x1efe1a783868bb3 0x1f061ed82fd0785 0x12a2375c6cb0dd5 0xd341e087c386e2) (w 0x1f1e1ca83e48f8b 0x1f261c582ef070d 0x1f2e11787190571 0x18ee31d80690bfd))) (q (q (w 0xde228fc51f02c5 0xf923e6c14d0e42 0x43c1e4814d0dae 0xc4c1e047cf877e) (w 0x32c0a647d1878e 0x1f5610784ae8fa7 0xefa3ebc3ef0951 0x5423cfc3c10f3e)) (q (w 0xad23ecc22f0bf2 0x129426147db853e 0x1c5e38b82b48fbb 0x12423efc1f90919) (w 0xfa23f0c511083a 0x55c15f472b8e56 0x1f9602983048fc7 0x53c3f3c6d707d1))))) (q (q (q (q (w 0x1fae08a814c8fd3 0x105c1cc86d109a1 0x32c1ca87228da3 0x1dfc0ec47238fa6) (w 0x1fb623084468eff 0x12aa2d9c5d90b65 0xc0c22745d9841e 0x8bc38e85a28fdf)) (q (w 0x1fc614682888e3b 0x5342fcc5f9045d 0x16dc2a787d28fe7 0xde439081508feb) (w 0x1fe63f3814c8fef 0xb0a3fdc1a70f65 0x92438b47fd83ee 0x5dc12f82448fff))) (q (q (w 0x200e15087e29003 0x5322cbc5970589 0xf241f24805821e 0x202615387e2900f) (w 0xf942b8c6dd0ae1 0x16d42d146dd845e 0x202e16e83848b47 0x1f6e2db858d0fb5)) (q (w 0xe1a2bcc58f0af1 0x144a406c3850046 0x7e415e480f8866 0x204e2bc82329023) (w 0x532405c80d1015 0x16a42ee481581ae 0x205e16284b90b2a 0xde240cc34d0599)))) (q (q (q (w 0x8fa40dc5af0b42 0x61c26f481d84b2 0xb1240fc4250816 0x9416d45938b26) (w 0x208e20488218816 0x141a412c41d09ad 0x20a62b488278976 0xefa162c5950589)) (q (w 0x131c254459585fa 0x20b636784ca9057 0xefa417c46b0a25 0x49c1e3483186d6) (w 0x20d606b822e9067 0xf921ebc3d70a0d 0x1b1c15a47db8fb6 0xb3241cc4d1106f))) (q (q (w 0x43c145483b85fa 0x20fe12a8716907b 0x8fa420c24d0571 0x30a421c2410042) (w 0xf8c3c94845814e 0x1e36157878c8f27 0x2002102c3710409 0x1484000480181ba)) (q (w 0x148e29180008a43 0x228cc5190001 0x1474000451b8a36 0x14762a881628003) (w 0x58a2a8c55302c5 0x17c427641638ab2 0x150e2fb854289db 0x14c229cc5e70a71))))))) (q (q (q (q (q (q (w 0x16d429d45318bae 0x14f62c7853c8a77 0x16622a9c5ed0b71 0x17b42af45598bda) (w 0x14662f785188abf 0x146a2a8c5ef0aa1 0x17842c9451b8bc2 0x164e2e785ba8b1f)) (q (w 0x1482000c5cf0001 0x16a416245218b52 0x15062c08540858b 0x148a2b7c5810add) (w 0xda43ee45238b02 0x166614982b48b03 0x1ea22d4c04f0355 0x6ac14545b5815a))) (q (q (w 0x16ee00380b10b73 0x12122e7c58d056d 0x15b22ebc2b70a52 0x1b1426845e18a42) (w 0xd9c3e145e78a92 0x12ac1b484ae8bdb 0x17c623685128bdf 0x54406a80d10a45)) (q (w 0xa7614e85248bef 0x16f23e1c4bd1049 0x12c0d547dd8a46 0xae436384d0908f) (w 0x122c0ed84150d8f 0xa8c2864849891e 0x21360c2823e9097 0x1f32427c1ab0f65)))) (q (q (q (w 0xb5c1c548518196 0x21562c682b490a7 0x2242bc0cd06f1 0x32c3fb4859803a) (w 0x1754267485b872e 0x217e2f1885d856a 0x21862d2859f0b1a 0x116622c82c50b99)) (q (w 0x115622b84550e15 0x130422bc4650a0d 0x218e26085068b9b 0xa1a2dac0b30b69) (w 0x96c3f1486583fe 0x219e00f838a8fc7 0x1ed2434c09f0a45 0x107c20447b586d6))) (q (q (w 0xbc4176848a883f 0x123c17a848c90d7 0x1b2623886c890db 0x89626882250971) (w 0x21be25f834b0951 0x912112c2250995 0x26c1a3487182f2 0xfa204dc37706f6)) (q (w 0x169c1ea48738e02 0xbf422343d58b1e 0x37c1c545a788be 0x11ac37b487585ae) (w 0x214e07288528def 0xad443bc70307c9 0x21ee1f1851290f3 0x144a43ec0e10f7d))))) (q (q (q (q (w 0xc0c1e1487f88e2 0xc0c1e24881824e 0x21140844883824e 0x126624c8378910b) (w 0x221e20982f10815 0xa1a444c2a30511 0xf92445c4ad0a06 0x48c143488d9036)) (q (w 0x2246149870e911f 0x1dba449c3d307c9 0x1b8e235845d0dc6 0xe2244ac2170515) (w 0x1c1c0a6489785aa 0xbcc17b86f68e0f 0x47e08f82889133 0x226e1e180b106ad))) (q (q (w 0xf0a2ddc0b30b75 0x83c11f489d860a 0x43405180c2913f 0x175415a40a38216) (w 0x22861e983e68bab 0xf661ee83d90599 0xaf2451c31f08d1 0x118c28348a584ba)) (q (w 0x22a610c8246914f 0xb32455c5050511 0x208a1cdc39f0736 0xb32411c40905de) (w 0xb0a456c3a7074a 0xc6435848af84d2 0x504086431986d6 0x1ac644d83be8283)))) (q (q (q (w 0xad244dc26909bd 0x4741e048b1852a 0x22d6153850c9167 0x11323f6c2fd0fd9) (w 0x1f04230850d0502 0x2bc10b48b785fa 0x140445cc2850512 0x144445b48bb886e)) (q (w 0x11c41f948b78fda 0x22fe45b8513117b 0x137a460c20d048d 0x231621288c384c2) (w 0x1234463c18d09bd 0x232622e846b0852 0x2152465c355095d 0x3240a648cd851a))) (q (q (w 0xc7c18a83be919f 0x234e1ed882691a3 0x60e06e81830489 0xe6a46ac3050789) (w 0x23461a783e311a2 0x234a46bc20f050d 0x209a468c39b11a2 0xd342b482cd08c6)) (q (w 0x236600180e691a7 0x1e9246dc45f0599 0xe5442b48dd8982 0x17362e682cc90af) (w 0x218e2b488630599 0x17de0a781130bed 0xea246fc5b30909 0xea622e88990f6a)))))) (q (q (q (q (q (w 0xf92287c5810a1d 0x7a429246cf8d9e 0x127624e822e91c3 0xafa471c0d702a1) (w 0x177425b48e582b2 0x99415f44b7858a 0x23a609387fa91cf 0x23ae1a980e3070d)) (q (w 0x117444c87b50599 0x1e6418a84668f6b 0x23b6109828a9133 0x1772477c2cf06f5) (w 0xe4c1f445dd858a 0x22ce1aa88b291e3 0x170a416c82d07d1 0x137a2e1c2cb08c6))) (q (q (w 0x1192479c42504d6 0x16cc24348f58596 0x23e619787bd11ef 0x1f62259c4b30e2d) (w 0xdb426248fb8192 0x1ef247fc4d911fb 0xfa246fc32f11be 0xc5c02f48f791ee)) (q (w 0x840568008862f 0x125c21883ec9203 0x125e0d382888863 0x71a481c1a10511) (w 0xf4c3ed49058336 0xa7c1e9870e8fb7 0x242612a8654920f 0x1942485c1a30515)))) (q (q (q (w 0x1394323490d83d6 0xe6412a8878921f 0x2446271864e90f3 0x1cfa489c1dd0a39) (w 0x7740b1473f8666 0x245e0918288922b 0x24661b683650951 0x246248dc07103ad)) (q (w 0x173c2d2491d87de 0x247e0d681d88b9f 0x24861e180b1077d 0x102a35cc0cb0d71) (w 0x1774112492382ea 0x177613282c2844b 0x84c143492583ee 0x78c20b86c6924f))) (q (q (w 0x24a60ba81d28d8f 0x24ae14480af0509 0xf02496c5ab07c9 0x5940e4492f8ad2) (w 0x24ce22884849263 0x104c20a81650a2d 0xc4419c49358812 0xb341b583c0926f)) (q (w 0x24ee11d828a9273 0x2238dc71b0571 0x854257493d8156 0xe1c17782dc927f) (w 0x250e1a889418716 0x1d5a4a2c34f095d 0xd3c49f41af835e 0x24e63e88938928f))))) (q (q (q (q (w 0x1c6a4a4c17f0489 0x62c209471b849a 0xf7c31744098812 0x253616982cc9297) (w 0x22a40c382190481 0x8cc0cd87a2929f 0x1e8e3668713038a 0x21022afc55f0a39)) (q (w 0x15840e2484183c6 0x160c389822c8ac3 0x20c621f883092a3 0x13124a9c08f0c05) (w 0xc7c22649558a06 0x104a4abc2fd0786 0xe224acc01d003e 0xd9c1e1495b85a6))) (q (q (w 0x1b524aec83306ae 0xd9c1ab495f872e 0xb341a6892e92c3 0x25960b281c492c7) (w 0x176246dc74b11b5 0x109c24549678976 0xecc13e844c8917 0x1dea4b4c5070a12)) (q (w 0x14441e1477b8a0a 0xee4289496b889e 0x9fc4b5496d886a 0x142a3bdc77b0a16) (w 0x10dc13e8513075e 0x8544b4896d0ef6 0x12ec25584a90166 0x112418a844e8ef7)))) (q (q (q (w 0x25ae034860292d3 0xde24b6c0d70a99 0x454317496f81ae 0x35c3ec49718cb6) (w 0x25d61a784a892e7 0x120c4bbc1e30cd5 0x25a4234844892f3 0x11441e4884a92f7)) (q (w 0x25fe288879e92fb 0x7540e9804910b1 0x2606144892b10b3 0x130a42cc12510b1) (w 0x260e286850906e2 0x26160be80dd048d 0x261e25585ef098d 0x119a4c4c46f03a5))) (q (q (w 0x119e24684910636 0xb6a367c6cf099d 0xfbc209498b910e 0x263e1f7840a931b) (w 0x26460c6818703a5 0x12aa4c9c32f0d01 0xcbc36849958f5a 0x265e22e848c8da3)) (q (w 0xc124ccc3531281 0x1042182c3c70fa2 0x85c143499b88e2 0x11ac23683f0933b) (w 0x268625d8508933f 0x15524d1c31f08c9 0x68c227455588e6 0xf1c0598286934b)))))))) (q (q (q (q (q (q (q (w 0x68c4c849a7824a 0x26ae13382c29353 0x268e28489a30a15 0x262423781a308cd) (w 0xe1c40680e69313 0x246e0b9891a935b 0x7424d7c2ad0511 0x26c60f7817300e2)) (q (w 0xc6c17a8489066d 0x6c01081d68913 0x24f44dac5111367 0x14324dbc245047e) (w 0x62c26c49b98ad2 0x13141b6857a9377 0x4841e149bd9376 0xb1c19e49bf8606))) (q (q (w 0x12c0d6433b8676 0x61c4c881ad83ae 0x105c241433d831a 0x245a4e1c1e31383) (w 0xa8c15e4917854a 0x271e1ef815c938b 0x27124e4c4270ad1 0x7e44e249cb84ce)) (q (w 0x273e2b4850a939b 0xf024e8c3350599 0xbbc36449d38246 0x109420549d585ee) (w 0x276612e84de93af 0x276e1c983950c49 0x8624eec3990c35 0x1a3a4efc4a50166)))) (q (q (q (w 0x19ea347c9db13ba 0x202a4edc619072a 0x74a405c38505e2 0x2ac10c49e18096) (w 0x144a4f1c245047e 0xf8c1c449e588e6 0x27864f081d693cf 0x119c26c836d11b5)) (q (w 0x62c0eb48db89be 0xbc426f49e98322 0x5d41f84385870a 0xa240d0893c93d7) (w 0x11d428949ed850e 0x27c61e483c093df 0x27ce13482a1057d 0x29c42282a10429))) (q (q (w 0x27d608a8628814f 0x27de16382cb0755 0xc5a4aac37112a9 0xf8c3574047808e) (w 0x169e23585a6862f 0x2492357c4730e6d 0xe4c4ee473782b6 0x27ce0ab89f293bb)) (q (w 0x24a21ebc4bf07ad 0x11ac4cb492988ea 0xe161cf8384932f 0x1d603a800300ed) (w 0x1de075800501d9 0x22fa075c3db116d 0xa8c26340ed87b6 0x219e00d8866916f))))) (q (q (q (q (w 0x22fe00180050251 0xb123a1c4750e85 0xfbc41043438686 0x6b40e948218d92) (w 0x18c0b281d693f3 0x27f6272869093f7 0x18224ffc01b0489 0x14c0d44a019326)) (q (w 0x104a223c449088e 0xda41c3498b9316 0x281605480e69407 0xeaa503c32100c1) (w 0x2a41434a098702 0x16a62d482869417 0x1e12506c45d1095 0x384120478583f2))) (q (q (w 0x261c0bc83f0941f 0x284e1da850c9423 0x131250ac185113d 0x7b415e436986d2) (w 0x133250cc267142f 0x11cc4c04a1b882e 0xd3c4064a1d8346 0x44c0888522943f)) (q (w 0x288e09183c29443 0x20ca512c1270515 0x1c40ec4a278606 0x112c45e844c9453) (w 0x22f6054828a889b 0x841204a2b8482 0xe2a516c20f113e 0xed42854a2f87c6)))) (q (q (q (w 0xbbc3cb4a318b02 0xeb23cbc3870716 0x23d42614a3385de 0x136a47ac9a31306) (w 0x27fa51ac4c106d6 0xbcc26f401d803a 0x83c26249ff85ea 0x28de0be81d8898b)) (q (w 0x1d92515c20d1455 0x8fa51cc55508e6 0xcfc4f84a3b82fe 0x28f60bc898a93e3) (w 0x91407d838101d1 0xafc0c8818513b2 0xdfc3ea4381914a 0x290620b83f8947f))) (q (q (w 0x137a47fc8ff13b1 0x145a521c4d911fa 0x145e1288397019a 0x291623a84370355) (w 0x1e4a523c3e305b5 0x1c2a524c04f00a6 0xc3c0db82e9071e 0x20c15b83e907ce)) (q (w 0x14c42c185ab0102 0x912041c54b0a8a 0xce20dbc25f02e2 0xba6246849108c6) (w 0xc3e33e81690c95 0x124c36d85111241 0x140c28084c10fbe 0x204421484d909be)))))) (q (q (q (q (q (w 0x12ec26c453183f2 0x1e0c28887708db7 0x27fc49b84df0746 0x136428087df0926) (w 0x26ac0ae86db0a62 0x204415381f90852 0x1c2e19982cc8a63 0x1404260849313fe)) (q (w 0x248621481f91022 0x14c4490842909b1 0x248615182848a63 0x14223b5c46b0ed5) (w 0x99c2984a4b8546 0x13a42738660949b 0x35c064861a949f 0x1854065865c8c37))) (q (q (w 0x184c065864c94a3 0x1cc40e3461b8c36 0x19540b486988c9b 0x1f443cb83c08cab) (w 0xc5a398c3e3069e 0x8c2529c2ed05e6 0xf40d74a5581ae 0xfe201ec1c9038a)) (q (w 0x78c15b45758aea 0x2966190846894af 0x2252dc25d047d 0x1d1252ec0db01be) (w 0x177a52fc1e100d2 0x18f4339456f8ade 0x63c046463d8f1e 0x83c25640918122)))) (q (q (q (w 0x9343bb88408ce7 0x1eb422081aa8eef 0x29860b981d68f1f 0xa72531c3cb0589) (w 0x23842ef42998532 0xf3c1e58596853b 0x23861e78a628bbf 0xfe2531c49513c5)) (q (w 0x13d41f34a6582d2 0x1c042c4874d090a 0x69c2ad4a678b16 0x29a60d281d48ab7) (w 0x221c209895905b5 0x256620e84d88827 0x17724ebc17513ad 0x18c0eb4a6b82ae))) (q (q (w 0x29be237851294db 0x29aa0d6c1ad1251 0x1f0c1664a6b83da 0x1f841998335115a) (w 0x1f8621089968f87 0x1a223acc4b10eb1 0xebc2564a7189d6 0x29d62a2814e94e7)) (q (w 0x29de2a282770299 0x5342a4826f0f55 0x1974274868c84df 0x10a445684de8f57) (w 0x142a53cc26b08c6 0x2f40a24a7b8552 0x29fe25d850a94fb 0x65423789970679))))) (q (q (q (q (w 0x2a0621286da867b 0x106a4fec9fd0cb9 0xb961fc83fd05ca 0x123c3a5831f0599) (w 0x72c0a5823287fb 0x2a0e234844c8837 0x1dea542c1690465 0xf5c3854a8787de)) (q (w 0x265a544c86d0e17 0x1ac2904a8b83f2 0x2cc10a4a8d80da 0x1174235848e951f) (w 0xff61b583fc9523 0x266e4cd83f5081d 0x262a549c6e9038d 0xccc4e8498b87de))) (q (q (w 0x1b34498824493a3 0xadc37e8583018a 0x2a5627186889263 0x8fc4f089b31279) (w 0xcf24a4c17f1292 0x27844db433d83e2 0x26de2d388629367 0x224f0ca710cb9)) (q (w 0x64436d4a7181b2 0x2a660b881d6952f 0x1334268835d0971 0xf24228882686bb) (w 0xe3420a870f0906 0x104254dc5570db6 0x232a54ec3ab05de 0x5c44f148cb8422)))) (q (q (q (w 0x5940628244953f 0x10d43584aa182a2 0x236c2464aa38982 0x1a7c27186ac91b7) (w 0x2a9e12782b4954b 0xad40f5824f0ca1 0xf942db858d0e1e 0x2aae0f0870e9553)) (q (w 0x119a556c24f0c51 0x68c1468aa913d2 0x17841054aa983aa 0x2aa443286ee8bc3) (w 0x16dc2bc81d702ca 0x195a432c66b07ca 0x13c438b4aa99222 0x2ac6143828d155f))) (q (q (w 0x178c15a84fb099d 0x1bbc38985831567 0x5941278ab103fe 0x138c3384ab183ae) (w 0x1a1c0ea81a31562 0x7540d18aa910ca 0x48c0ea81a3154a 0x68c271869e90cb)) (q (w 0x21941c98aa49563 0x21960b081d50346 0x16dc2a788e30c95 0x238c20a85e6956b) (w 0x19ac3258491049e 0x2ad41f483251326 0x58a2f3c68500c6 0xad415b824b03ce))))))) (q (q (q (q (q (q (w 0x177c4708299156b 0x15142d5858307ce 0xe4c342429991c6 0x179e43285e7156f) (w 0x71a3b3c1e10ecd 0x238a36fc2b70dbe 0x19aa432c5830a8a 0x192c4b588650ece)) (q (w 0x2ae631f87678d0a 0x21a44b745e78bce 0x165c0328067102a 0xfa41af83cf065a) (w 0x1b1438084cf07ca 0x162c43285450b3e 0x93c15c85830b0e 0x19e36c83e880cb))) (q (q (w 0x76c32580650cd5 0x179c55b86850d0e 0x66c0b281c280cb 0x43c0628289048a) (w 0xadc0a78151051a 0x70e2c6852d0a9e 0x179e20a84f10995 0x1242432c1711365)) (q (w 0xfa419289930bce 0x70c2db85eb07ca 0x179e432863f03c2 0x5f4432c1a10011) (w 0x25ac31f81d703aa 0x179e3a485e700c6 0x19aa434c0c510e1 0x179e34386850bce)))) (q (q (q (w 0x47e00481a1023d 0x227c55dc4e10d05 0x179e34385e7030a 0x104255ec4e10ce9) (w 0x2adc2f34abf859e 0x13ec1f24ac180ca 0x16ac27dc4cf056a 0x15242a286c50b06)) (q (w 0x160c2f184fa9587 0x13ee2bb87130e02 0x27ee47189fb14a9 0x12cc38b84b50415) (w 0xa1c000828d0ad6 0xec00881ff013a 0x205452a822f021e 0x2b0c27d80d711c6))) (q (q (w 0x183c13685ff049e 0x180a000c3930c02 0x430644b39582 0xf92032c0650003) (w 0x97c03244b5956e 0x13ec4fd40658966 0x68c488824f1586 0x12ce0f783930512)) (q (w 0x24ac4d8806f0011 0x7bc48881a303aa 0x93c56188148ad7 0xe4c259810f0ad6) (w 0xf9409982b48967 0x14ac3808583102a 0x6622b5c5770e26 0x15240b286c50f12))))) (q (q (q (q (w 0x93c2b589fb14aa 0xab425986570c72 0x12ce1c981ef0062 0x1a9a3c4c2ad050d) (w 0x105423f81db0922 0x1b142c184d10572 0x1fe42a48545064a 0x2ac44c04911829a)) (q (w 0x12cc35681ef055a 0x46a4fdc06502aa 0x27428dc51b0a7e 0x5340b3806b0a7f) (w 0x59e52a822f02a2 0x35c56184fb0fb6 0x2ac61c9864b049e 0x8bc08781ff0f11))) (q (q (w 0x244606b856b1222 0x2b061368ab10d0d 0x238c40a81111519 0x92c2db89150a9e) (w 0xf4c48387db07ca 0x18fc5608684958b 0x7624fdc66b13f6 0x6840378ac182e2)) (q (w 0x2b1e37087490012 0x72a402c0c51009 0x2b260a886e98dd2 0xa2c0b280c50336) (w 0x22565c23f0482 0x125e40082ad092e 0x1d241078acd8d3a 0x148448a4acf8f12)))) (q (q (q (w 0x534035806d01a2 0x138c567810f029e 0x94c2db854f09c2 0xf4c48387db07ca) (w 0xe4c563863f0c5e 0x2b3e19f8672958f 0x22568c1a7135d 0x125c3504ad39002)) (q (w 0x1a1a24bc6ab09ce 0x13843544ac7958e 0x554563868495ab 0x2b66093800895af) (w 0x1e2255ec20f1579 0x153c55e8241100a 0xf4c1c983e50b6e 0x2b5c33b86790c5a))) (q (q (w 0x1940aa862d93f6 0x9243ed862e900b 0x24424fdc66b0726 0x18e433c83930492) (w 0x2af627386a09223 0x27ec488825f0cad 0x20144fdc6851223 0x1672032c06502aa)) (q (w 0x27c1a3811b0a82 0xd1e0d1863e8237 0x15062ff864f1556 0xec04f80130a35) (w 0x238c40a896f06f6 0x16ac2cf854101ae 0x18fa2a0c26d07ca 0x18c0b281bf03ae)))))) (q (q (q (q (q (w 0x2742f0480583b6 0x2aae4f4863e8bc3 0x163c2cd833100d2 0x13f41f384550616) (w 0x16142c585f50e02 0x17841198805056e 0xec031826d0496 0x14fc11743318026)) (q (w 0x167c1be80130662 0xec08d80d70e26 0x123c304433184da 0xc9403e847d08a2) (w 0xadc1f384fd03b6 0xcc42c185ab0be6 0x12c432588e3102a 0xe441c784db09be))) (q (q (w 0x13842718541071a 0x18ec0f0875c8663 0x17fc32781a30c7e 0x1f4301453f8336) (w 0x16342d582b707d2 0x1f64b785a50b3e 0xe3426f896b1555 0x18c01d811b00fa)) (q (w 0xcc41e588e3102a 0x138c29f84e104da 0xcc61a3860680fb 0xb8c4708ab5122a) (w 0x35c1f2837b07d2 0xd1e15b82b50496 0x6d423e830b08b1 0xcc20dac4fd07ce)))) (q (q (q (w 0x177c29281dd03ce 0xe3c26d84b1036a 0x92c1a3838d0722 0x160c2d582b7056a) (w 0x15242a285f50b42 0x138c29f807d0a8e 0x4ac1458287051a 0xcc6214849083cf)) (q (w 0xd1c19281d30f1a 0xadc0ed84e307d2 0x1a6c1978298868f 0x1e340e981a30c0e) (w 0xe341c884df0852 0x59440281db068e 0x160c2d58233056e 0x15242a285270b42))) (q (q (w 0x18fa14cc0d709c6 0x238c031896b0efe 0x4ac0ff829900fa 0x280203ec1e70c96) (w 0x137c20a84290906 0xf9c1f282b1071a 0x149c3a685ab045e 0xa662a4854b0a8a)) (q (w 0x25ac31f81a30cfd 0x35c14c88e2868f 0x2a4c47142998c96 0xa241a3829888b3) (w 0x1f414684f909ee 0x79e0f381ff09c6 0x79a23ec38d1259 0x79e091806502aa))))) (q (q (q (q (w 0x14fe06b85f91029 0x79e032826b03cd 0x137c251842912f5 0x79c343454189b6) (w 0x3ec0c5824483cf 0x98c26d84d90b0b 0xa2402281488b1f 0x1e344b586fc8b37)) (q (w 0x91406281d30c7e 0x9f40c581910852 0x2004004859b051a 0x131447e80bf09be) (w 0x1d240aa820f0b1e 0x3ec2bd40bf84c6 0x2fc2cdc241047e 0x79c03282630246))) (q (q (w 0x79e03486fc817f 0x136c08484bd1089 0x193c54286928bbf 0x5342a4852709c6) (w 0x15042ef88f3018a 0x92c48a454183fe 0x18a41628779056e 0xb8c1e983cb09f2)) (q (w 0x160c2d5837b07ca 0x1fe42a485450b42 0x117c32843cb829a 0x193c483844b03c6) (w 0x138c1e580d70c52 0x15041c688ad060e 0x7fc08789b10c7e 0x2bc10b83bd0506)))) (q (q (q (w 0x2bc10b86ed005a 0x19405f8161024e 0x138c270869c8797 0x1506156828488bf) (w 0x18d22efc29f0c5d 0x17ce14f84f712f2 0x18fc2f981b5056d 0x10540c88429136a)) (q (w 0xe441c784df0212 0x160c2d583e5071a 0x152c2a285f50e9a 0x192c27188150a8e) (w 0xf4c317402d805a 0x12f4061802d0be7 0xb625680090962 0x7ec31ac42911b5))) (q (q (w 0x4940168aba8c77 0x43c2a0804f0776 0x2fc0b080650796 0xf2e0188108805b) (w 0x194135802d0d0d 0xc1e18382cc805b 0x1c3c2db88051025 0x26ba2a0c38d07ca)) (q (w 0x12dc0da477f8346 0xf941868391071e 0x160c2d58135056e 0x151c2a285430bea) (w 0xa7c06b88150e0e 0x136c25881b4826b 0xf941c68391071e 0x17d42c185ab056e))))))))) (q (q (q (q (q (q (q (q (w 0x6aa0dac5470a8a 0x27a421680531076 0x12941e282ad0512 0x1e2426d84df097a) (w 0x6d4471854100c6 0x7fc271862f053e 0xc3655d80d70f12 0xc3225bc1a31451)) (q (w 0x19405f802d0be6 0x15060da8150805b 0x194135802d0c95 0x150e45684da805b) (w 0xb34409c42d09bd 0xb601686869077 0x2b4a470c20f0f11 0x245609382630e92))) (q (q (w 0x138448a88e11599 0x24b6131874909c6 0x26be3a4812715a5 0x24b448a88e1092d) (w 0x2fc01682630e92 0x79a016c66b00ca 0xaec0ea406583c2 0x5943a340bf8512)) (q (w 0x35c471823300c6 0xe4c1f241e783fe 0x23861c9860c892f 0x245631783d30d0d) (w 0x7e431a492d896a 0x264e4c986028c6b 0x226c4c9841d0cf9 0x17cc1f383e5071a)))) (q (q (q (w 0x149c2d5823302d2 0x35c47185490a8a 0x26c60ff896b0c96 0x264c1c684291135) (w 0x192a500c3e707ca 0x16dc2a7857903ce 0x79c2f98a0083cf 0x79e34389b10c7e)) (q (w 0x238c40a83471079 0x28042db854f0c96 0x79c48a868709c6 0x17ce0ad815703cf) (w 0xd1c08780bf0c7d 0x238c40a806312d6 0x1a1c271864b017f 0x17cc49685b70a9e))) (q (q (w 0x2aea2f9c15b02ae 0x26c6343883d841e 0x166c0168a018be6 0x166e01685f304b6) (w 0x43c31f88650515 0x153c0a8814d12d6 0x904062892d0b6e 0x26c412080dd1453)) (q (w 0x1d240ad81570b36 0xb601685f304b6 0x10422cdc3930d49 0x13dc14c4a85884a) (w 0x138c1a381ff00fa 0xa2433586870792 0xb40b0813f0272 0xa6640288e280fb))))) (q (q (q (q (w 0x1b722b8c571045d 0x1ab406b8393049e 0x2ae236ec6790cae 0x153c471864f0346) (w 0x138c1a384b50b6e 0x58409f81390512 0xf240ff807d0dba 0x603e8001005a)) (q (w 0x7bc0d08a610011 0x150403182ad0512 0x138c109862f053e 0x1dfc34e407d81ae) (w 0x1f627084e300fa 0x165c2168371060d 0xe441c784df09b6 0x1b45108ac5071a))) (q (q (w 0xa7c0da8541102a 0x35c27183c90c5e 0xec41e4807d0c7e 0x554325807d8cd6) (w 0x6d6343802d0002 0x9b455884b30c7d 0x6d436e86850cd6 0xb41e4800102aa)) (q (w 0x4e4143400183fe 0xec43c44139827e 0xb400081398272 0x23820dac26b0003) (w 0x1c0431f83e500d2 0x8bc031857703ae 0xae2183c0d712e6 0x18fc2c68989121a)))) (q (q (q (w 0x1ca41f287670b6e 0x55418386490bfe 0x92401683c906ea 0x6540c6818703fe) (w 0x44fd8001036a 0x60168139036a 0x1aaa0dac3710989 0x6d42c74307957a)) (q (w 0x47a1a3c02d0002 0x16dc25a411f8dc2 0x183403481e10386 0x179c30144b38726) (w 0x19da2a0c1550002 0xf242a083930966 0x4fc0aa811f0c7e 0xd1c12f802d0002))) (q (q (w 0x58208fc001041a 0x12ce1a3811f0c5a 0x24442a0cad50d59 0x47c000820f0966) (w 0x60168139068e 0x15ec514402d9402 0x90411f80fb01ba 0x17cc12d8749005a)) (q (w 0x6000815702b6 0xb612680cd0ef1 0x13641b582f70755 0x10b4166411f89b6) (w 0x1d7c48486128273 0x1d7c3c88616868f 0x163e04f851a8967 0x2a622f9c4e10c45)))))) (q (q (q (q (q (w 0x118402f461383de 0x1c05e81ab0292 0x17e53f850d042e 0x85c42280ab0211) (w 0x9ac3d285570982 0x9ac084462d8062 0x12ec3d246dd8062 0x14a629484828dc3)) (q (w 0xadc129829b02c5 0x1912394c1e30dce 0x7842c681c30492 0x1a9422e869e8387) (w 0x153c14c82b88c8b 0xa1a14cc5110b1a 0xf7c152812300be 0x29fa02fc161122e))) (q (q (w 0x16342b482b7051a 0x10541d384830bb6 0x12ec22884d90aae 0x1c8447146a583c6) (w 0x18c352865112de 0x12a4190833f011e 0x10a40c883f108ca 0x40c26c8489084a)) (q (w 0x12ec316838d0202 0x6ac495410182aa 0xf12390c217000e 0x119410b83150166) (w 0x1c86390827f0a0a 0x118c3afc8ad0c59 0x18fc0aa81010e42 0x1d7a080c5110002)))) (q (q (q (w 0x40aa810108c2 0xf6c3af41018a22 0x139c341475f904e 0xf1417e87678cfe) (w 0x18b41d388ad0ad2 0x1d7c10b81250166 0x402f81550202 0x2a041f841018a22)) (q (w 0xa2c370843b0206 0x12ec39c84ad0776 0x18b62d482848207 0x25e420a826b09b1) (w 0x78c15b85890e9a 0x1e4627386a28ebf 0x9ac2a148058d36 0x14043af880508c6))) (q (q (w 0x114431f862d051a 0x12240c8808e8a87 0x1b7426f87270036 0x30c456826b0062) (w 0x494503850b0982 0xdd4143872f0762 0x1d7c34046dd88c2 0x117436e828d0a02)) (q (w 0x55422881030a86 0x1444000863f00be 0xec414341038202 0x29cc41345438a1a) (w 0x7ec24647278976 0x23ba246c5110852 0x23cc2128411071a 0x7140b281690cfa))))) (q (q (q (q (w 0x2054087828b0336 0x167c288864b01ae 0xadc2c185450d9a 0x1234340480583c6) (w 0x150c146880511c3 0x18fc02f81010206 0x17e33585110002 0xf240cd864d07cd)) (q (w 0x1232080c50d0512 0x93c2ff410394f2 0x10f40d5448d8c1a 0x14342c083c500a6) (w 0xa94091850b050e 0x1d522a1c91707be 0x133c19f849f0962 0x7fc2d285eb12de))) (q (q (w 0x15ac118822f0532 0x18bc06b824f0726 0x12a214cc64b0d0a 0x10ac21083f11032) (w 0x19ac2a182988857 0x17e288800100be 0x15ae029843d0f39 0x29fc2868783078a)) (q (w 0xf7c15281230a16 0x118409c4581922e 0x136c26087670c9b 0x49c1e2479d89be) (w 0xd5c18a81770012 0xe9445682450ad2 0x1a943ce80fb074e 0xe96131874906ea)))) (q (q (q (w 0xe943cec1030d01 0x1e0c1e243a58c7e 0x98c456883a900b 0x143428483db06e2) (w 0x1426181844a86e3 0x1a0c273867f034e 0xadc2c4874d1536 0x238440081e30012)) (q (w 0x206613187490a22 0x1422470c4e70d35 0xa3440c48ef8a22 0xdc631f83a506e2) (w 0x19aa1d2c4e70ce9 0x1d242c0816106e2 0x41ba805f04c6 0x37400443718a22))) (q (q (w 0x240d387668ceb 0xa1c10788011033 0x24263a489af0512 0x9fc486c8430011) (w 0xcfc40d4911824e 0xfc419287d507d2 0x69c022804b011e 0x241c9818502f2)) (q (w 0xa2c06280f90d0a 0x83c44f8a2d0482 0x1fbc3b3481b8e92 0x25e6288887107e6) (w 0xcfc0f185cf06f1 0x141422e88830d02 0x25e4062876711de 0x1a141c988010012))))))) (q (q (q (q (q (q (w 0x9f42e7c28d0e92 0xa2a4bcc5110002 0x206c4bc88431032 0x1d2431f89091222) (w 0xdc42a181610cd6 0x97c02f85110002 0x128c227405f80be 0x206e54a869086e3)) (q (w 0xf8c33d484387c6 0x1a3202fc05f1223 0xf342cb497989c2 0xf241f3498987a2) (w 0x1a262738688935f 0x27ee14a80d700c9 0x28061f5841514c9 0x196c30189fb0d0d))) (q (q (w 0x71a4fdc67b0c96 0x7840328a2984e2 0x238c2a585650c06 0x1942530c96b01ae) (w 0x1dbc14684510ebe 0x194c25d8a7f104e 0x298427584e90c9e 0x58432d875f87be)) (q (w 0x17c31f89fb0cf6 0x2996272868693f7 0x280433e4a738cb6 0x2a1c3bd824909b2) (w 0x19fc34182b50976 0x13ac27485c10b06 0xa4c3f585490a8a 0x196c32580d70c5e)))) (q (q (q (w 0x554500c63f14e6 0x27ee02f867b13f6 0x19ec32d8a610c95 0x2a42530c05f0c7e) (w 0xa6433d4a799512 0x19ac4fd8a6102aa 0x298602f865a93f7 0xae414b829b04ad)) (q (w 0x137a12bc58b056e 0x1a0a544c2630852 0x13a41468a9594fe 0xba254cc96b1262) (w 0x1e3454483a70852 0x5841ef8a9903b6 0x299431f82630a22 0x20a2174c9fb14c2))) (q (q (w 0xe9c456868108c6 0x13a434185571536 0xa4c15b85890e9a 0x20a2544c2630c5e) (w 0x19fc2ab845d074e 0x13a42758a9b8d06 0x1b6a555c1e30d02 0x98c35185570b0a)) (q (w 0x78c27484eb1536 0x299417481551512 0x29844fd82630c7e 0xe3420a88f885d3) (w 0x29d22c2c5570db6 0xadc3ae858304f2 0x2624171809a93f7 0xf9204dc5230b3a))))) (q (q (q (q (w 0x9144c480c50db2 0xa6c12481650a4a 0xadc15c81c9052e 0x152c2b28a288b3b) (w 0x1b64139814e8db3 0x25ac4fd896b1453 0x1054192882c94c3 0x1dbc4cb8a910962)) (q (w 0x183c1ef84eb0c0e 0x1e34306839309ca 0x58453081db03c2 0x18fc174865b0cf6) (w 0xa4c317460d80be 0x344274809a8f1b 0x22443f583e9079a 0x1ac342862f0726))) (q (q (w 0x167c38089fb00da 0xadc2c1858b0a8a 0x117453c409b8f1a 0x13ac34386830cfe) (w 0x144434084e509d2 0x2a4433f478d83b6 0x78c3c6482d8d02 0x196c30681550136)) (q (w 0xba402f867b0c7e 0x117419a870a80bf 0x17e02f866a85d3 0x112c548886d126d) (w 0x17a306c51108ba 0x107426f405f87c6 0x1a40f089308e17 0x24c60bc889e8f1b)))) (q (q (q (w 0xa342b289050511 0x35c47180650a96 0x180c0f0896b0c96 0x1a1c41e8aca920b) (w 0x48c13187490b02 0x97c2f3483d8c7e 0x20f434285430726 0x25ac3018123120a)) (q (w 0x179e31f85110cf6 0x2624162838f07c9 0x14940b18329065a 0x16ac14b829b0106) (w 0x78406b854500ca 0x180c317864b11c6 0x179c31f867b12d6 0x14bc196802a8107))) (q (q (w 0x35428c808100fe 0x54408881310226 0x1e34299852b029e 0x3c4264826304ae) (w 0x18fc0f0867b0456 0x15942c1859c8057 0x26242fb854b0a8a 0x12d41c983e9065a)) (q (w 0x70c2db802b0d0a 0x25ac301862f03c2 0x18fc2f380830cf6 0x1fe38c8a548057) (w 0x163c4b740818dce 0x16ac2a7859f102a 0xada041c3e50b6e 0x160c11981c50ea6)))))) (q (q (q (q (q (w 0x152c2a285270aca 0x1e8c2c141138a92 0x2a340b1829b056e 0x44c40a810f0222) (w 0x78c06b80810496 0x44603f82b88103 0x23f2089c4f9155d 0x256426f83a71042)) (q (w 0x4e2098c41d0a22 0x12f4049808b063a 0x70e26f84db0322 0xcfc192872b12dd) (w 0xbf402e83c5011a 0xe341d388ad07b2 0x1a0c33f80310386 0x48c12484e109c6))) (q (q (w 0x1a0218ec0630d0e 0xc9419981db14ce 0x13e4046808b056a 0xe34456808300ba) (w 0x1a0c13580310386 0x1b4035831d09c2 0x1a1c095826d00c6 0x19f40b482e48107)) (q (w 0x154c09885c907da 0x92412589130a4a 0x1a040ee867f0992 0x5a433e413183c6) (w 0x1a0409887c314aa 0x1a0c36f81db03c6 0x149c2e085650b06 0x152c2a284e109c6)))) (q (q (q (w 0x1a1c04188e30a92 0x1602041c1230cf6 0x20c15283df14fa 0x1f43c440838246) (w 0x92c09a810f061a 0xf4c26485110492 0x1e2203ec4e309c2 0x7fc2a28815021e)) (q (w 0x1f415a87790b06 0x192c06b8687053e 0x1b743b3407d8c5e 0xa3453f850d042e) (w 0x20542a28583056e 0x192c08783b1024a 0xf1400287828263 0x10442b482fd0f76))) (q (q (w 0x10941d388ad09b2 0x5a433e8a8711e6 0x40c340808102ca 0x20633d864b0a22) (w 0x20a4190831b0121 0x2462ab83a7115a 0x20409881e30f39 0x18c03e80910ece)) (q (w 0x17c01580830c5e 0x9ac31f867b0c96 0x78c09886de8103 0x15942c181030d02) (w 0x204471854b0a8a 0x192c33d808300fa 0x1f602f863f0056 0x1a1c56184fb02cd))))) (q (q (q (q (w 0xe4c127812b0a86 0x35c03e86850532 0x9b431f867b0c96 0xc40c2808a80fb) (w 0x83c44f828b0096 0x20040048abb00ae 0x12e34381230e92 0x12a040c4e30cfd)) (q (w 0x8342c0404b84be 0x12c1528543050e 0x494004404b8246 0x202098c1270107) (w 0x1c9a09ac68715a2 0x20120b3c20f0d4a 0x15a419b84d905fe 0x23404589ff0322))) (q (q (w 0x54443483f28387 0x95c3b3852b0eca 0x95e115851100c6 0x16445688dd0145) (w 0xc40b382570386 0x4d4081868103c6 0x4c431780f10992 0x12c40087490012)) (q (w 0x17c31f802b00fa 0xa2c0c2875080b3 0x173a09ac20f113e 0x242401881351032) (w 0x2402c8685158e 0x200409885110e92 0xac03e867b0096 0x1f412f805f0c7e)))) (q (q (q (w 0x12e27086a28057 0x198a02cc45f060d 0x29ca03ec6a709ca 0x130409c41358056) (w 0x4e645684df09b6 0x85437c84e90d05 0x59e32d811d0776 0x13a403180910d05)) (q (w 0x17409c40918dfa 0x78c048828d028e 0x59c13581030d02 0x192c1ef875f01ae) (w 0x18fc02f81350cb6 0x432048c02b0cf6 0x50c018805d115a 0x14443cc405d817a))) (q (q (w 0x4e613181388207 0x155c0a3c18b13c5 0x62c36d416789be 0x90412282190387) (w 0x2402d814301ee 0xf8413181671002 0x78454c405b80ba 0x474004405d8c06)) (q (w 0x2004384805a81ef 0x196c1ef813900ba 0xac31f805f026a 0x91202dc09104c6) (w 0x280433d405d8312 0x199202fc05b0056 0x2aac544409189c2 0x17c1318a730cb6)))))))) (q (q (q (q (q (q (q (w 0x16e015863f00b6 0xc9c19583431519 0x1f340a687f90db2 0x252c286405f84e6) (w 0x19fa09ac28d0526 0x17c275868108ba 0x58c5148a8d01a2 0xe4c148828f026a)) (q (w 0x4d6364867c80bf 0x132c36a82cf082a 0xf541ac835f06ee 0x4e618483930656) (w 0x4e4340845d0205 0x1b1438083e9064a 0x162c341867f0b3e 0x13a427585830b0e))) (q (q (w 0x299402f82b70e1e 0x26c09584e50726 0xba4416405f8c7e 0x13a427586830cfe) (w 0x1a0430184e50d0e 0x17c0f081e303b6 0x19ec02d865b0d0a 0x201a015c63f0056)) (q (w 0x144439f405b8e02 0xae1f1802a80bf 0x243204dc25f10e1 0x15cc11941038e5e) (w 0x113c25383c48273 0x91411f893d0606 0x144420941438a22 0x1a9c271869a83c3)))) (q (q (q (w 0xa3e556863684af 0xa66325824f0d09 0xa7e135842509b1 0x111a172c5110c75) (w 0x2a3c25542e98a22 0x17408543078952 0xae015866a80bb 0x8ca186c4e30cf1)) (q (w 0xf1218dc28503fe 0xd042c8431d867e 0xca625184d88643 0x19c2196c8e90011) (w 0x139432c4341874a 0x1994275869c8687 0x2bc0804377949e 0x18fc3168721042e))) (q (q (w 0x76c0ad896b1326 0xddc15189c5057e 0xe9631f802b149a 0xf4e15181f911e9) (w 0x27121eac6890d19 0xac1d2837707a6 0x2af21d2c02b04ca 0x138c35543d389c2)) (q (w 0xe941e943e18d3a 0x191a1d2c3a507c2 0xf4e33f84eb11c6 0x196c1f0c4eb0cfd) (w 0x6440c2840a8827 0x199c275869e883b 0x264c3f383d288bf 0xa8c47344f992d6))))) (q (q (q (q (w 0x149613289c489f7 0x25b433d452f83f2 0x25ac1f1864b061e 0x56c4e281db0c7e) (w 0x14ce015841309f6 0x18b44d184a30839 0xa8c4e285330a22 0xac1d284130a5e)) (q (w 0x10762a7814e874b 0x9941d2452f8b6e 0x1b5c1e943a58056 0x1c140154533925a) (w 0x15ce01582650aa7 0x20422c0c4e50cc1 0xe9413481570556 0x19ea2c7c02b0ae6))) (q (q (w 0x14ce4b583e30a66 0x15cc0ab815b0b1e 0x163e1d2863f0056 0x19fc27584e30dfd) (w 0xac13482bf055e 0x13ac27186688b3b 0xafc2ce82aa8b93 0x9a61d2802b04d2)) (q (w 0x167632384eb0c9d 0x18fc22f839309f1 0x9a4015867b124a 0x183a134c3e30b1e) (w 0x12041f381e509ea 0x15143a685ab090e 0x264c12b83d30a96 0xe3444d841512d6)))) (q (q (q (w 0x14cc1f1867b09f2 0x163c134815702b6 0x9a61d2863f0056 0x14441e9c0011085) (w 0x120613483a50ae6 0x27cc28881e71035 0x79e1f185dd03ee 0x193a27cc2651005)) (q (w 0x1d34471868708a6 0x16dc2d882570a9e 0x264c4b5881b125a 0x17740ed84f903ee) (w 0xe94134848103ce 0xf4c1f1802b0c7e 0x79e28883a504d2 0x283a12bc4eb0cb5))) (q (q (w 0x1432134c0e1110a 0x1a821d2c701135e 0x114e2e4866109ca 0x62c12280e11035) (w 0x1444161800108ce 0x96c4e681f904b6 0x119e209802b03ce 0x1d2415180dd0701)) (q (w 0x21cc2b3438184b6 0xe0410788f48903 0x96c15187490206 0xe060c282448207) (w 0x79c12d89c50206 0x40e23384130056 0x180a233c0e10cf5 0xb0a299c68103ca)))))) (q (q (q (q (q (w 0xf4e12d851107a6 0x96c0c289b1047d 0x79c209810307a6 0x249401541038056) (w 0xf4e55b83e883cf 0x1a0c33d85ab0db6 0x53c27483e30a8a 0x25ac0c8865b12e2)) (q (w 0x154c16181e71326 0x29cc01588090c7e 0x13c25083c483cf 0xce40d4876f0b86) (w 0x2a4443684450ad2 0xba452685110c1a 0xce60fc81a988ba 0xaa2a9c1570555))) (q (q (w 0xce42a982bd03f2 0xac08181e702b6 0xe4c2c286848673 0x35c3fc81e50d06) (w 0x20b44b8860309d2 0x10bc33d865b0c96 0xcec31f81570206 0x79c0ad83391326)) (q (w 0x1a022a9c3e30056 0x14342b9c451090a 0x1d342d583e70792 0x56c4c9854b0a8a) (w 0x191a15dc2bb03b6 0xaec471814f13ea 0x18fc0ad896b02ae 0xce42a9802b1222)))) (q (q (q (w 0x1aaa0f3ca7303ce 0x19a219cc4e909ca 0x79a048c3390122 0x24420f3c02b04ca) (w 0x149428882c30002 0x79c01581f904ca 0x25ec251828a8673 0x14b408781c70336)) (q (w 0x23f41f485b70a5e 0x64444d84d9071a 0x264c4b5851103b6 0x19ea292c73704ca) (w 0x149416185538002 0x29a292c2650a22 0xa2c082810b06de 0x53c0a8810f018a))) (q (q (w 0x71c1c68480814f 0x29c062819b0216 0x29e16181db02a2 0x15142d5892d0cf5) (w 0x200c161818f014e 0x1cdc4c982a304ca 0x25ac28885250aa6 0x40c1f182a30e6e)) (q (w 0xac0f383390c7e 0x1a2c15d80be814f 0x2fe21785110ca2 0xec41de83710a15) (w 0x144444488b9050a 0x43c22881008217 0xafc05f814f090a 0x159c295899307c6))))) (q (q (q (q (w 0x66c0e386cd0ba2 0x76c31f896b0216 0xafc2888553057a 0x99439b80a707c6) (w 0xac08181e70672 0x43409d8142814f 0xfa40cd83c9071a 0x15942d581c707ce)) (q (w 0x264c0a8854b0a8a 0x61412289e3018a 0xb0c0ed81f9031e 0x25ac400825b02ae) (w 0xc0c00440bf8e6e 0x14cc24386808203 0x10540a8854b0e9a 0x91406280f90332))) (q (q (w 0x53a07cc99312d6 0x7242b3852b12e2 0x25ac07c81650a66 0x1cdc12d82c30352) (w 0x29c31f80bf0556 0x112a05fc02b0206 0x15940e3819b0ae6 0x264c0a8854b0e9a)) (q (w 0x364080896b0a22 0x7e40c28245018a 0x40c05f80f983b6 0x18fc39b880104b6) (w 0xaf205fc02b014e 0x40c31f80bf01f2 0x29c39b880104b6 0xb2413440bf8056)))) (q (q (q (w 0x25a424886cb126e 0xaf413e897b089e 0x62c0c483f3138a 0x91404d820f030a) (w 0x1cdc28880e1141e 0x25e204dc25b1006 0x1a4400481270ff6 0x14440fc82c30002)) (q (w 0x26c12d87491002 0x296402a40f98546 0x2409381a711de 0x1d2408082a301f2) (w 0x1a2a02ac80104b6 0x16ac24283e90b36 0x5442a585450e9a 0x237a07cc99312d6))) (q (q (w 0x3e42fe86430c82 0x119a07cc98308a2 0x3ec44d80f90002 0x61444f8245018a) (w 0xaf40ed81f90322 0x2fc04d8055057e 0x29c12d873700ea 0x601585110206)) (q (w 0x278a015c0fb0489 0x1560bc84250db6 0xafc03ac1f702b9 0x6f4241409b914a) (w 0x2fe2d58806814f 0x4d207cc4eb0c29 0xf341128415082e 0x1b142d586830f8e))))))) (q (q (q (q (q (q (w 0xcac19384e9059e 0x1fe439185490a8a 0x1a144b8867f0fd6 0x1a04065865b0c5e) (w 0x1a3c30c810384ae 0x42e33d81bb0002 0x14040c5842b13c5 0x144424784911522)) (q (w 0x1dba086c1f90546 0x15a416683f3097e 0x104c3f0845d05d2 0x57402f810d066a) (w 0x13bc08581f90586 0x17e15181bb0002 0x17c15f80750579 0x29a02fc1bb0002))) (q (q (w 0x9ec41383f908a2 0x7fc1e4841507d6 0xf9436d84bb0952 0x1d342d586830df2) (w 0x13a419f857f0b82 0x151c2a4854b0a8a 0x25c433e87eb10a2 0x32c32d86810c5e)) (q (w 0x19ec0dd80010c32 0xa8c0b38055071a 0x26c02f8531051a 0x9640dd800100be) (w 0x18641cc868480bf 0x17e1f1805e80eb 0x72204dc3990ccd 0x29e296854f1542)))) (q (q (q (w 0x137c28689330d7d 0xfa41f3838d0792 0x176c0fc81911326 0x76c4b580a70b6e) (w 0x96415f82bd02b2 0x17c15381bb0002 0x1964275867080bf 0x17e02f866a8217)) (q (w 0x1852086c99307d1 0xf8c347409b8136 0x18644b887d2826b 0x185427486228287) (w 0xe344ec813482cf 0x29a0c7c1bb0002 0x63c08685b712d6 0x76c0fb81f90322))) (q (q (w 0x187a053c259057a 0x32c488418f89c6 0xf920d4c14d0c32 0x79e4ed81bd922a) (w 0x26aa12bc1f90661 0x95a15dc1f702b2 0x14441f4810d064a 0xf14080845284af)) (q (w 0x26ac4ef8211027e 0x5dc0c284d911fe 0x31412282410316 0x40d48151021e) (w 0x25ac15082590376 0x95c2db854f0576 0x276a12bc2bb014e 0x6ec00082e987c6))))) (q (q (q (q (w 0x1394333425784ae 0x10e425484b10996 0xde419f83c51132 0x5442a486c50b42) (w 0x25ac4888687018a 0x4dc0ac824513c6 0x124416184150316 0x96428881f9091e)) (q (w 0xfa419280a70542 0x95c09a83e50792 0xb0a198c1bb0002 0x43219ac1f702b2) (w 0x4d412c83350662 0x4360dd800104ae 0x9140b282790395 0x5440a780c514a2))) (q (q (w 0x4342db852d0a9e 0x29c15081bb0002 0xf8c12c833512d6 0x64444f88fe821b) (w 0xfe209ac259030a 0xfac27e81c508f6 0x12bc33e84b10336 0x5940bc89bb0516)) (q (w 0xde444f820f067e 0x19ec34086830196 0x245434384e10c32 0x17d40d4810f0c6a) (w 0x14b42a7859f0b7e 0x79c2db85ab0b5a 0xa340dd80010a22 0x29c08682ab04b2)))) (q (q (q (w 0x41f189db07c6 0x4340f342578376 0x79e0dd800107c6 0xa2c4c3843b0fbd) (w 0x19fc44f820f0316 0x138c27082590d06 0x43c34382570a22 0x79c2db854f0352)) (q (w 0x4053810d0556 0xfac52041a98376 0x5940bc89870cfa 0x1a04341889f041e) (w 0x1a1c0d484e10d0a 0x9640f385ab0b7e 0x95c053810d0556 0x43603a83e4814f))) (q (q (w 0x180c34086d10cf9 0x19e20d4c6190d0a 0x29c33541e78686 0x17242c0405f80be) (w 0x25ac4c98066814f 0x95e15388e480cf 0x155c48c842d0755 0x110442743318db6)) (q (w 0x16d405488ed0faa 0x90419cc0e9000e 0xdbe1078a2d0a26 0x1a0c1b8c4e90cb5) (w 0x19c12b81028857 0x13bc06583950be2 0x111a220c2af00be 0x1a1a225c46b08ba)))))) (q (q (q (q (q (w 0x1e3c3ea444f9576 0x1206272865a88f7 0x132e32f84eb0d25 0xefa27ec82f0825) (w 0x47c28384a90872 0x40c42884bb067e 0xe541ba80f112e2 0x2a04220410389de)) (q (w 0x19c12b810308ee 0x32c1ca81bb09fa 0x17c539851304b2 0xdba081c42b055e) (w 0x3c4157805f0376 0x113c081825906ea 0x7dc0fc80668883 0x9640818441138a))) (q (q (w 0x2502081c3950196 0x96122838b004a 0xf240a686d70219 0x12ba220c3bf021e) (w 0x149652d8405880a 0xc5a194c3ff0651 0xe2a200c9d90802 0x103a203c245080e)) (q (w 0x1004269823b0706 0xd3c292832912ea 0x1006202823e8653 0x532202c441078d) (w 0x2464415444192e2 0xd3c05386908a4b 0xaac09b813f0782 0x7e441782c3057a)))) (q (q (q (w 0x14bc1f340a784b2 0xf1c1df810f0792 0x14be08189fc8557 0xb742a2847d062d) (w 0x43c1e48385029a 0x4043c983bf080a 0x9406280e501c6 0x9641c2c34f10fe)) (q (w 0x25ac19a897088fb 0x16dc2a78151029a 0x1441e083c9021a 0x3141948405127a) (w 0x11dc42984070802 0xd3c12c81bb0a26 0x14bc157805f08fa 0x3c4157805f014e))) (q (q (w 0xb2c1d640a78206 0xca6508881c821b 0xcd612c847d06dd 0xfc43ea834f06dd) (w 0xcd412c881d02f2 0x17c0dd80a7041e 0x1f3a053c0f1055e 0x20ba203c7d105fe)) (q (w 0x11f61bb82af00be 0x1a1a025c04b0d4d 0x16d44a7452f89c2 0x14ce05380908a63) (w 0x17c2a3c82f00b1 0x21fc02c4553855e 0x2a0a2b9c2af00be 0x3942bfc9570202))))) (q (q (w 0x6ec1f984770cf6 0x144c00481a7024e 0x19ec07280e300b2 0x154c2b982af00be) (w 0x144c2bf84768b03 0x83415e827d04fe 0x9141208177030a 0x964157805f0b02)) (w 0x154c2b981bb07e6 0x29e05381030a66 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14966702233),(14,101167351849095),(18,69521425950599285541626006),(21,8006715690937836904601),(22,3210026235790281293849),(30,747734221765796391422965989382),(35,13624279181),(37,138554707411056),(42,9335174024610325135543),(44,16913416426),(45,28791513176),(46,7969822202790015082646),(47,122607827943471),(50,292766964282212369),(51,1080943081312083990),(58,16644243545),(59,117659959230615),(62,138554572750960),(63,1445703312900284454),(64,1917053),(65,102814740201606),(72,16913416378),(77,1116994972370542650),(81,65289816507427531120648328),(83,1135013221250752537),(95,27650662488),(117,1139539913509281979),(118,9335142501614372888763),(123,86322065784966),(124,102264782807064),(128,129206240559238),(129,869295339235303449),(133,128655746875456),(134,1117012018358452376),(136,3210026233591258021926),(137,4612231005115496538168),(141,34457485285851971472023562),(143,9187577548526832779416),(152,12550627462),(154,9298280515572252205233),(156,16624574905800796888285198),(160,547234786332095281645961289864),(161,1288131758479573079),(163,1089999215412052151),(177,27112407084),(179,133053390454808),(193,1040432681274515591),(199,128653062021144),(212,9150666050924545441848),(214,71939720383730712281735334),(215,2250736987813896601606),(218,9298262516566905512115),(219,100617059246230),(222,193530959200344),(225,1139547611231355047),(240,8523413698179507732623),(243,138551351525440),(256,2176963526717731848198),(258,136355885326525),(274,7626493056676983223126425174900808),(299,1139516820946133137),(308,534855084556336815274632355976),(311,2250768520160596934678),(327,9150404801458388541468),(332,136351656190009),(334,1679904787778666545),(335,136905574113433),(341,999914579553812494),(349,136902150955153),(354,222656742391880),(370,9298280541962947199121),(372,14966521945),(386,1053964372689502346),(387,1099011914909302966),(390,138551350878272),(391,126456051392551),(395,133605160050886),(396,14832836817),(397,93698687838172068329078806),(398,120959836307539),(400,284752506234715910802440798214),(404,76171477315285563209081010),(406,8966176068551893467270),(408,76473745663672971284643992),(410,601709891675820839336731328664),(412,4929217333710565580711211585167494),(413,16107839632),(414,1139543209359646895),(416,133056612008000),(417,105565599539264),(419,1116992773347090489),(430,931043344219167655751412285492),(436,138554908754131),(439,601705962371732163365529043096),(440,1523827),(443,16242262202),(448,101167352127638),(450,73450914511220692978426008),(461,136903762043084),(466,1932183344202088528),(468,9335169526511544508630),(485,7969822186296669536401),(489,193530690199632),(490,133056612188246),(491,139104530301141),(492,14832697501),(496,1916987),(509,13208413754460270542886),(510,8892402621749917253808),(512,73451062125702930522103986),(514,9150584975139492003862),(515,8191300237358059421718),(516,130857387704518),(521,1917114),(525,767614100285683728870908674075),(526,29058351118),(527,8892402627248079315142),(533,1982650),(536,194621410746467),(544,157242646298646),(547,8781713157805590397102),(549,9335137998015013798062),(550,1090000867967975594),(551,2064626),(553,16913350842),(554,4612194985114302218292),(555,9335151511563212128460),(556,3209981193196400885774),(557,4575283480918569156652),(559,136355146842232),(563,100615582834774),(573,73451062031114693896396938),(574,8929309605300975099951),(576,1523837),(580,15906709713),(581,9187564047075276095689),(582,9150404794861318774800),(587,193522167414871),(588,12618099930801560543254),(590,93696068076206599713513494),(601,1116998270905163831),(602,193530690240599),(603,71939757079054428111249543),(610,9298262511619103187123),(613,128658297012326),(630,1801508028320399418),(636,106115422724249),(637,1139516821147484313),(638,16175055034),(644,1071986469458231435),(647,76473708738656327737770163),(650,213856219643910),(651,4464580488031405129753),(652,216055242899462),(653,2139948428184489377798),(654,26038665260),(655,4206118886174890491922),(656,222652312666118),(657,224851335921670),(658,9298276039463033053394),(659,3449143),(660,1445717610041507888),(661,3514655),(662,3547439),(663,2064499),(664,1089987120784138390),(668,3449113),(669,3514649),(670,3547417),(671,391843957598208026),(672,138555110080632),(673,1139547057717362845),(674,3383583),(675,138554707419358),(678,216198623187353614),(679,3547423),(680,26374209580),(682,1058448728514674830),(683,1139547611231617208),(684,3187015),(685,129205234262155),(687,20065976364),(688,1445681871819456550),(690,3481903),(692,16980353224),(693,15906463915),(695,3055923),(696,1589801458478759958),(698,1400676665629884454),(700,3547447),(701,136903694680231),(702,2629947),(710,3547457),(712,3099395317538511470598),(713,3285347),(714,1058467972988420301),(715,224306009833544),(716,1441187618846343197),(718,128655344189494),(719,3383639),(720,3449175),(721,3514711),(723,132506923581645),(724,8633923006042299809963),(729,3023201),(730,14161469587),(732,8633918497494601515146),(733,1053958323832209555),(735,3383655),(741,11142297321521979711530),(742,76473745650166570851860680),(745,3088753),(746,11807055738833969094712),(747,4169450593402942357552),(748,1099011914909311159),(751,85770296107069),(752,34456525915544701768908806),(754,1896081971361808440),(756,36574286156398625823326246),(758,133605831188693),(759,133605831123122),(760,16175128798),(761,133051108532248),(764,1292563883072307222),(777,1071957328373358734),(781,117659959230487),(790,1053945679448522926),(792,8486340029205837258813),(794,9298280541963953905848),(798,8855301942176215605295),(802,9335169524304802873450),(806,9335174027912148754644),(810,9150620988537844391975),(825,1099011913835569335),(826,824242854582960266),(839,136353804386393),(855,1062978718233223343),(856,8929224051753341321418),(857,1360113478899417105),(858,2629919),(859,21542158358),(860,396364600662237198),(861,1117019161626460249),(862,11806758478171301486648),(864,157784281120816),(865,102816283074587),(866,3449209),(867,36574175471422335386845231),(869,119311441690777),(870,3383599),(871,544999332760977464),(873,544999332492476472),(874,13872496542763753201752),(877,1139547611231748280),(880,139104933011672),(881,76473524293741835720483018),(882,1094478076094898346),(883,1441214007528063023),(884,1292558934397468686),(885,8191322754810400415879),(886,1094477525801844870),(887,11437526296992653131814),(888,999917328803635350),(889,20334198798),(890,157233853964302),(891,1139543212648366288),(892,1139547611231568050),(893,9335137999664885547210),(894,292766964349321230),(896,3514721),(897,2892097),(899,50582903799830),(901,1121528813870317752),(902,8781690611216795689130),(903,414379548592275504),(904,1445681871819423758),(905,3383607),(906,36574286156372784414244886),(907,4464634531777360658488),(909,2398324453952576495638),(910,1544765462205054998),(911,1292563883072208918),(914,1292563332980850710),(916,122113314242282402439618589),(917,23019061328),(918,1139516821147631770),(920,133605092442262),(921,999917878961684627),(922,8781708627814328426662),(923,12953264273),(924,1139547611231699122),(925,2398346971951317434382),(926,1139547611231748312),(928,1044962120432017583),(929,1040432130981970062),(930,292764765326065678),(931,1071962825931669646),(932,842274297670213779),(933,1085498366644265136),(934,3481969),(935,842261651407437968),(938,134154512908402),(939,234211371087118342),(940,1693488165703065656),(941,9150639008432972570679),(942,2398346971951317467150),(944,13872496542762075086873),(945,13208332681418425950255),(947,1982698),(948,13872496541113814548536),(949,1139543212648317098),(950,139102985822317),(951,1139544862318485724),(952,1139532765609935048),(953,999917328333758611),(954,136355885498585),(955,34154552728568326877552662),(956,2398346976349900914710),(957,9335174031210683580598),(958,999920077649698963),(959,76170997470230226033410202),(960,139096073543773),(961,1103514963975757970),(962,132504104698039),(963,1693488158186602552),(965,1139544860908855483),(968,133057014005867),(969,133605092835482),(970,999917328870465671),(971,8191349782456284315798),(973,134704738697353),(975,1053964373361049804),(976,13872496542762007986201),(978,16712106200),(979,100617260687510),(980,12282380438),(981,133055269781590),(982,16040878255),(983,12953551008),(984,1094477526070509718),(985,1094477526070542490),(986,1139543212648243404),(987,999920078119674058),(988,136905573990601),(989,119311374540934),(990,193521630511121),(991,1094496769738989718),(992,1139539913240846490),(994,1094498969164882074),(995,193520221216793),(996,999917328870744214),(997,2398328961401300058134),(998,396364601467551766),(1000,122059885224090),(1001,157236001456153),(1002,1094498968359362743),(1003,1099011915513651410),(1004,252231819058135054),(1005,562998336295469085),(1006,195164521971718),(1008,1139543212648358064),(1009,869298094457725081),(1010,128656552321195),(1012,48383880544270),(1014,1139541563380875469),(1015,1071985919098437771),(1016,102815746965565),(1017,252231819058167830),(1018,194069640986649),(1019,396364601467518990),(1020,48383880544278),(1021,8966176068551893532811),(1022,106115221422225),(1023,6825840306605026451516),(1024,12282175623),(1029,8597218688323234226386),(1030,999917878962176135),(1031,130307900334302),(1033,136903694819512),(1034,157236001693722),(1035,37481017459623294560436276),(1038,106115154460838),(1039,1121527164602958040),(1041,8781695141208057913558),(1042,1121530463808970968),(1043,1139547611231781084),(1044,1139547611231781064),(1045,9298276039463033012434),(1047,16175161566),(1048,72241988714127912446107858),(1049,999914579554689163),(1050,1396163716999209010),(1051,207262304403512),(1052,4464580488581832212536),(1053,1121515068699803832),(1055,4464634531777360658457),(1056,11806425149669825175577),(1058,116560246309013),(1059,128654538793103),(1060,596759038729620380977033912376),(1061,1139540462862344379),(1062,101167352135857),(1064,396364601467551769),(1066,238048629981240),(1067,1540278906819895321),(1068,8781492448984833540251),(1069,544983389170769934),(1070,931027632943218496799532130360),(1071,1020159315771765876592269074488),(1072,103674724075314193145274424),(1073,1139547610761756872),(1074,842269349062525062),(1075,999917328870269063),(1077,1085498367919333575),(1078,1085498367919333552),(1079,1139544311555875029),(1080,127005942538390),(1082,8523395679382683197575),(1083,21542699096),(1084,544986136809275417),(1085,1949911),(1086,8966117537701804040345),(1087,15772475614),(1088,1058467972988231819),(1089,1058466872805515403),(1091,1071983720075436198),(1092,1139516821147566234),(1093,76473524203656097062863002),(1094,414379550068850710),(1095,103366643826845),(1096,3394597262067853819933),(1097,193522435817501),(1098,8929066404872709161106),(1099,8191327264457543041159),(1102,8634076146573316931722),(1103,1094477526137757862),(1104,193522435751965),(1105,138554573168861),(1106,1121502422705299632),(1107,1139544862318362829),(1108,8929061901822569136274),(1109,9335119975917305544858),(1110,136903761952921),(1111,1121502421899804825),(1112,1441220604597854264),(1113,1094496770006950035),(1114,1139540462862344349),(1115,9150688559029829476539),(1116,1089974476467519658),(1117,626471715514154437430172147894),(1118,842270998262898835),(1119,102265051635847),(1120,842273746773524627),(1121,136904768684215),(1122,136904701575351),(1123,136904768684209),(1124,1139547611097555160),(1125,133605830877331),(1126,238056951521336),(1127,157233853972505),(1128,1139547611231625431),(1129,9335174031211086110920),(1130,8634067133876504051850),(1131,1094478076094898330),(1132,819738705199775883),(1133,76171514199768713013952688),(1134,139104932790485),(1136,131957099749488),(1137,157236001693710),(1140,1094503914618151051),(1141,8966117537701804040339),(1144,193522167373904),(1145,136904701575321),(1146,9335169527061636006076),(1147,508963938403745840),(1148,508963938403483665),(1149,252231819058159630),(1152,116009685147786),(1153,846779546028163211),(1155,562998336295403549),(1157,1058448728716075162),(1159,102266796220470),(1160,1826902),(1162,16912711773),(1163,139100771664029),(1164,133605831155925),(1165,1071953480082661511),(1166,1094503917571219669),(1167,71939720181062681064751242),(1168,1139516821147631786),(1169,1071984270166999215),(1171,1094478076094660755),(1172,127005405601962),(1173,103366643761299),(1174,1585405623943790679),(1175,1139532765609918618),(1176,1094501715594903735),(1178,4827785482278861670450123736801302),(1179,114912589840528),(1180,999918428382363802),(1181,6899906535768877908119),(1182,98416425255046),(1183,8966135548799832473746),(1184,8486502191235264069766),(1185,8486502191231237513350),(1186,133605831139506),(1187,8966135551548611543186),(1188,8781690611767021273263),(1190,1040449725651321031),(1192,1445686270402904102),(1193,7674638246272312606736),(1194,134706416558269),(1195,8670987650218824384666),(1197,8523395679932774949014),(1198,599230082293228958457462407307),(1199,113643491678320666228744217),(1200,1089992620221554834),(1201,9335146998065966678170),(1202,1360178899908419626),(1203,9335174031210079281335),(1204,1071985919098724522),(1205,9664061455),(1207,1540279456911474743),(1208,12483526683),(1209,391843957598208014),(1210,134156727894231),(1211,105560699969583),(1213,9298240007917839073450),(1214,1139516821147066461),(1215,1076488968567668940),(1216,8781496958631842013354),(1217,1139547061408858300),(1218,824256600088977543),(1219,1135043461848514738),(1220,224306613780509),(1221,73451025250240728497700998),(1222,8966189605742276296870),(1223,8966189605742343676070),(1224,130854300278954),(1225,16107307089),(1226,1099011915781652655),(1227,1139543212648366256),(1228,73450730043779953600913542),(1229,1089998668676251814),(1230,8929070911221920907410),(1231,16175194339),(1232,1139547611231781052),(1233,1139544862251368636),(1234,8781708649256550097071),(1235,999910180568653971),(1236,1071985916481314991),(1238,67103352950441142543122578),(1241,71939314343690258917744806),(1242,1004399485672153223),(1243,76473745654671270997672136),(1244,139104060244156),(1245,136905573728423),(1246,1135044011536875687),(1247,1058467972987986059),(1248,13577348635934797389872),(1249,111225640025577860217970735),(1250,1139516821147680944),(1251,1139532212565377168),(1252,1139547611097538781),(1253,1139547607875936432),(1254,1139543209829425336),(1255,139104597115068),(1256,132505379938449),(1257,999920077649698973),(1258,1094503917571219657),(1259,1121527164602957999),(1260,1121523865061171383),(1261,14362542169),(1262,117657945710681),(1263,134704335896755),(1264,128657223270486),(1266,15772401839),(1267,118761685827734),(1268,130857521504398),(1269,128658095595687),(1270,6936818041062713122950),(1271,15503966383),(1272,122056126210131),(1273,1121502422637977753),(1275,119311374590104),(1276,8781704123664945242278),(1279,136903225057464),(1281,9039904513996642492566),(1282,819740354534367366),(1283,130302598029450),(1284,8228225254555254980759),(1285,846779546229465235),(1286,9335137998014611202235),(1289,1139540462258323611),(1290,1094477526137757873),(1291,106115490054319),(1292,136902151209135),(1293,13872496542763753201720),(1294,1058449279075877039),(1295,1094496769738989703),(1296,224852074258438),(1297,999920077112828061),(1298,102816283967627),(1299,1058467972317143179),(1301,842274297670353043),(1302,1094477526137757831),(1303,118211594469526),(1304,9335169510015715664027),(1305,1117012018828206232),(1306,1139547609755197624),(1307,8781474434036232470663),(1308,8670987630975357599883),(1309,1040432681274720431),(1310,8781690634858845888646),(1311,73450582447309368270971031),(1313,1135044011537268920),(1314,1076490618572988554),(1315,122608969900166),(1316,133605092581515),(1317,1139544861982597307),(1318,139104932995265),(1320,963872585039691799),(1321,133605092892873),(1322,1396163716999208998),(1323,1441214007528095791),(1325,1121502422369714342),(1326,118207768879242),(1327,292764765258956817),(1329,837770698042949747),(1330,2064443),(1332,8781708621766947094667),(1333,106114617417881),(1334,1071953480082833423),(1335,16175055023),(1336,824242854582894726),(1337,2064570),(1339,227053110976534),(1341,9335151500565276999836),(1343,1139547611231649980),(1344,1139547611231740088),(1346,1121527164602728614),(1349,1139543212648366273),(1350,222654258888719),(1352,1139543212648169648),(1353,1292559484488859662),(1354,1139547609687883890),(1355,1139547611231355057),(1358,589329584920751820179040944280),(1359,1089973376754573487),(1361,42041886293353041827052630464945422550),(1362,138555110015096),(1363,1441218405574606903),(1364,138554170064950),(1369,1020159311048953521966351392824),(1371,16643727447),(1375,1071984270166507591),(1376,1071957328373563534),(1380,211692274780913678),(1383,1099011912292032595),(1385,100615582793866),(1388,102814740267142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569703,get4 s2569703 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569703 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd3c00484070f3d 0xf244f080e501c6 0x11042a285ab07ca 0xd3c0124407818a) (w 0xa9c20389e10a67 0x20bc12c81f9057a 0xabc02f851308da 0xa8c2d48920880f)) (q (w 0x20bc0dd8407041e 0x29c23e82af00be 0x9644e644078206 0x101e053840708fb) (w 0xabc02f882f08bd 0x101c1cc847d149a 0x14449e4407814e 0xd3c20084050782))) (q (q (w 0xf941e480e5018a 0x95c22085450b56 0x2a04062867b00ce 0x21c4157805f0a26) (w 0x101c08180f104b2 0xe1423b4401814e 0x17c0dd867b0a26 0x10fc2024385855e)) (q (w 0x11dc33d834f128a 0x8dc06280f10376 0x40c078838504ba 0xabc02f8513080e) (w 0x14cc33d43858802 0x100408182af00be 0x28cc1c54385870a 0x9641c24401870e)))) (q (q (q (w 0xe342ab8074870b 0x29c078838504b2 0x144c2388376870b 0x11f61c282af00be) (w 0x23a2a9c4770a25 0x4041e180490086 0x8fc0c481850012 0xfa41e483250432)) (q (w 0x11042a285ab07ca 0x394071806704ae 0x15ce157805f018a 0x90401285b50431) (w 0x154c157805f0ae6 0x964157805f0376 0x51c4ec42198f56 0x26c27486a8828f))) (q (q (w 0x26c12e81468137 0x3c410c838d0732 0xe1420380a70206 0x280c261409b88fa) (w 0x7dc03341038eea 0x51e4e28381018a 0x6444ec421984b2 0x27121c2c2a3114a)) (q (w 0xe1403a43818702 0x101c0788219071a 0x189a04dc0a70136 0xe0c3dd40a789ca) (w 0x79424342198046 0x1ff21c2c417065e 0x1acc2fd440782b6 0xa9c15e825703b6))))) (q (q (q (q (w 0x10d44ef83be84af 0x142c2868185103a 0x144c27583df0c3e 0xaf430a82af00be) (w 0x26c53982a70fc6 0x26c30c447d84b2 0x70c01588ae8987 0xae12d8557152e)) (q (w 0x1a120e1c0e10a65 0xae53984c30056 0x13f2299c4eb0c65 0x104a27ec2af00be) (w 0x154e157805f10fe 0x101c4c9896b0fd1 0x130c12d847d12e2 0xe4c33d440789fa))) (q (q (w 0x70a015c02b080e 0xabc02f802b04b6 0x23e2015c5530986 0xac21541c383ca) (w 0x17c43f818e8057 0x63e04d8627055e 0xdbc1f88a3f0af5 0x83c44f83350482)) (q (w 0x18940c785f304ba 0xabc02f81bb0c4e 0xca20c7c02b0136 0xb0c07d89d9065a) (w 0x28543a482410316 0x96c107889f145a 0xf02196c02b031e 0x38426d8783036a)))) (q (q (q (w 0x296c122827f01f6 0x4d44de82bd0586 0x96c157805f0e92 0x63c19685410056) (w 0xcd41078328826b 0xabc02f81bb0be6 0x26c31384c90056 0xe4c033418f826a)) (q (w 0x314235815b08ce 0x144c12083290586 0xabc02f820f142a 0x63c12d81350992) (w 0x255c23440678056 0x19e033844e826b 0x187a0c7c6f3038d 0xabc02f887f09ce))) (q (q (w 0x51a12dc09b0c46 0xac03389d9071a 0xfc04c851a828f 0x95c0a7815102d6) (w 0x176c296854f0392 0x18740a38625070a 0x7e444f862104b6 0x4ac03481850322)) (q (w 0x9b404d815d0bf6 0xa8c15f89c503b6 0xaaa0a3c02b00ce 0x22244c9896b1462) (w 0x260c47a8437086a 0xe0411f80fb13b2 0x64415182bf0a26 0x17c0a38185113e)))))) (q (q (q (q (q (w 0xac4e281f9055e 0x56c30c40fb80ce 0xa8c04d82bf01f6 0x188a015c0670056) (w 0x964015406789ce 0x100441889188057 0x287a04dc34f143e 0x6ec31e40fb87c6)) (q (w 0x5ae0558a0a828f 0x252212bc7ad1321 0x14444d9425b88ea 0x15613080548557) (w 0x12da161ca4d0c69 0x1344ae432988e6 0xd9c165889c865b 0x250219ac30506ae))) (q (q (w 0x185204dc34f0136 0x3e430f436789d2 0x19f44af861881f3 0x1b521b7c6810d0a) (w 0xc121c0c9c10ba6 0x11cc39a4385815a 0x834004440782e2 0x12de4f2805888fb)) (q (w 0x1122261c02b0c7e 0x1eb44c3444988e6 0x144c107863f09fb 0x154e4f284528a83) (w 0x130c01585410c7e 0x197452883788987 0x15ce015863e8a83 0x18122bfc3f1130d)))) (q (q (q (w 0x18fa2c0c69503ca 0xd3c1df458593ca 0x166e15188f48b1f 0x15cc2cd81ed080d) (w 0x73440e459b8986 0x166c289820f0dca 0x130c15185730f0a 0x130e274865e839b)) (q (w 0x104a2cdc4e90ccd 0x15cc0e685a993ca 0x16b63628224839b 0x16d61a783030809) (w 0x1002037c06f14d1 0x84407184ad06da 0x1cca1b6c35311d6 0x38c4a145c181c6))) (q (q (w 0x172612a86c68b87 0x24c047805702bd 0x173e4bb81c480af 0x15fa27ec20f09f9) (w 0x1ec22bfc20f0ff6 0xce42e9c20f0f4e 0xce6227851309fa 0x18622eec30308ed)) (q (w 0x1a3c09081bd0fea 0x29a2f3c10f0cf6 0x167c1bc85410196 0xcfc1e483e50b56) (w 0x114c18183c70786 0x179c34783390cf6 0x16bc362836e814f 0x12c41e083c907ca))))) (q (q (q (q (w 0xdbe1088355095a 0x50e2db854f0285 0x241b7811d037a 0x113c19c867b014e) (w 0x4d422640a78d1e 0xfcc09385dd034e 0x83407187a8826b 0x16409a8512837b)) (q (w 0x29c0de81358012 0x15fa0dec05913ca 0xdb419cc009024e 0x10120dec0a7037a) (w 0x2404d8303018a 0x114c43d834f06da 0x26e0de80a70122 0x3643a481871181))) (q (q (w 0x12dc04d8135014f 0x13cc278870e826b 0x4d40538338837b 0x24604880a78136) (w 0x1c3a09ac9e50d35 0x197c1c084f709ea 0x19a20dec4e5037a 0x79c0f181bd14ca)) (q (w 0x154c05381cd0c7e 0x1f6053807d014e 0xe341c9887d0cf5 0x1f604d809100fa) (w 0x14c2ec85030785 0x1fec143828b07e2 0x26e0d08a248123 0xf2a048c20f0121)))) (q (q (q (w 0x73433540a784be 0x1b1c12a8618837b 0x1d40de863f0cfa 0x66c146875c83cf) (w 0x1d9a19cc28b050e 0xdb6003895d0606 0x1f40f380e10122 0xf0c02d856686df)) (q (w 0x16e0cd8053038a 0xf0c13482ff0d95 0x1c3c01283c90692 0x16c1448917051a) (w 0xdb412281650312 0x18fc0f186c70492 0x6f40f3836f0ba6 0x594122402580fa))) (q (q (w 0x2204349405b80b6 0xa3438784e70792 0x1a5c12f805b0512 0x78c1b785d3004a) (w 0x960f3863f037a 0x270a02dc47d050d 0x1d3433e86d50eda 0x161c2c483c90d8a)) (q (w 0x16c14682b70e1e 0x6f40f1807d004a 0xdb609380258c7e 0x1ca41f2835f0589) (w 0x1b142c185ab0daa 0x15242a283270656 0x20a162c14d0ff2 0x9a2012c02506da))))))) (q (q (q (q (q (q (w 0xf7c2b4825f006a 0x257441983c30692 0xf5201ac00700a6 0x9a6003895d0606) (w 0x97c02e80a702c1 0x9a41c38349108a 0x174c01a828b122e 0x79c03e81cd08ce)) (q (w 0x960128393071a 0x160c11e86cd12c9 0xa340cd82b704be 0x24106805b0516) (w 0x6f40f1802514e2 0x1a0409881e70c7e 0xd62b082b6804b 0xf0c19f83c91119))) (q (q (w 0xc0c209405d878e 0xe4c02ec05d014f 0x3140f380e10cf6 0x22443174161804a) (w 0xc0c1e183c907be 0x78c32d84eb0cfe 0xe1c1a7842a83cf 0x79c1c683930cf6)) (q (w 0x18c438741e78c7e 0x19aa134c3c907be 0x1f40e6816103ce 0x5540824161804a) (w 0x3fc0494105817a 0xcc0c5818505f6 0x258c12182df016a 0x1f04398821106aa)))) (q (q (q (w 0x13ac274867f0d06 0x2403c865b0c06 0x954192861914e2 0x1b1c0e188f70492) (w 0x1e631f841703c6 0xe4c33d85c10011 0x19ea03cc079071a 0x9a41c6839311d6)) (q (w 0x13a434b83550782 0x1f403c865f0012 0x6f40f18161004a 0xe1c33d40798c7e) (w 0x184205ac38d0726 0x3fe3638255058a 0xcfc2a280bf077d 0x38433d87cd029a))) (q (q (w 0x23a05fc0c501fe 0x180c12281850312 0x23dc1248325017e 0x43c20b86c70386) (w 0x484021805103c6 0x73431f866b0092 0x3e2021c67d00f2 0x31407081670b6a)) (q (w 0xe1c1a78530817f 0xe4c1cc867b017e 0x10e0128043071a 0x161a05fc0a90011) (w 0x224415b83cd0b5a 0x196c31784e90526 0xc9c19580f7082e 0x78c277841711ee))))) (q (q (q (q (w 0x2207bc63f0cfa 0x3dc05f80b50162 0x9403c866b0086 0x9634081cd00fa) (w 0x1d9c021c1711471 0x684145820f07e6 0x8a414e835c80f3 0x92426682b50572)) (q (w 0x5944548245092a 0x19c207bc41707f6 0x3fe32c84eb13ca 0x7a41fc84311381) (w 0x14742ae85bd02da 0x145428c852304a6 0x1d3436286d509a2 0x16ac2d885af0b7e))) (q (q (w 0x29c1e14161882e 0x582053c3e50792 0xe402e80d501a2 0x279407c4039814e) (w 0xddc3e086ca80bb 0xb3c1c4838b069e 0x19ec02e80e101ee 0x105c26882550072)) (q (w 0x1c0dd84ef0456 0x16ac2df85b70b1a 0xe605385af0d8a 0xe4053c9e50995) (w 0x6943f7403981fe 0xfcc1bb80d588e6 0x17407080b5069e 0xe41c983990cf6)))) (q (q (q (w 0x9403e81cd00f2 0x1761a584ac8073 0x12456084730825 0x9401c8127009e) (w 0x68c106828a8073 0x2b40b888c080f3 0x19c30f407d8faa 0x2b43be83c910f2)) (q (w 0x92441c406781b2 0xe4c1068067047a 0x1f41ea81710682 0x1e402d83f1051a) (w 0xfc4465837680cf 0x19e20b806713ca 0x1a4c273807d0d2d 0x19c053807907e2))) (q (q (w 0x940e680090b86 0xfac2f440678072 0x12bc25881650492 0x10ac25682470482) (w 0x12c43ff40a7882e 0x1a5c31884ad0482 0x19bc32f84e9023a 0x2c409280b5014e)) (q (w 0x19c00480af0152 0xf0201cc1cd0072 0xa9402d406787be 0xc60188104814f) (w 0xfcc351804311c1 0x10e0d0828b041e 0x2d633184eb0269 0x1f43c840438086)))))) (q (q (q (q (q (w 0x2403c83f10d36 0xe40128043016a 0x10c09880b48087 0x1ba012c039004a) (w 0x94342403988e6 0x10e03c8008804b 0x7c4037c17103a5 0x240c02d407988de)) (q (w 0x2d62bf800880b7 0x83c41780910b71 0x182c273860681ef 0x416417876681ff) (w 0xd5405a4135804a 0x2d61f884531056 0x2d401280f70825 0x29bc1f881350f8a))) (q (q (w 0x2d6012882f004a 0x12ba07bc41315b2 0x3dc058c0af0162 0x2d605a813507e2) (w 0x2d605a882f0049 0x75a07bc3450641 0x48c0a44135831a 0x59e21688c282c3)) (q (w 0x257202ec4bf00b9 0xefa0b6c007024e 0xc5435841bd85fe 0x49c1e141c38596) (w 0xbc416e41e785fe 0x1b9c0f187108453 0x90e1a8877c847b 0x2320dec1bd0f3d)))) (q (q (q (w 0x253418b424780c2 0xa76259864884d3 0x230a162c2511269 0xb5437542dd8852) (w 0xb7e38f814c85ab 0xbc622e846b10d9 0x217dc0e5112d 0x177c343432183a6)) (q (w 0x11d40ba8a84868b 0xd7e23a89d686bb 0x192c30c88771081 0x74a1b6c66b0d02) (w 0xa344c0436f8322 0x1aba1bbc2b503b6 0xae218fc31f0626 0xa8c4d1437786ee))) (q (q (w 0xe2622e89b88703 0x1b921e5c18d152d 0x295a1eac8d7009e 0x264412243fb8d6a) (w 0x10c6288840582e2 0x8ec004801b03b1 0x6c51b444f841a 0x12ce2d1837a88cf)) (q (w 0x192a09cc1690271 0x74225bc67b12e6 0x132e0d081271276 0x542278c3e30b85) (w 0x1c07444f59526 0x27c2c845158006 0x2542c8409f86b2 0x540d7436186c2))))) (q (q (q (q (w 0x7240e38099007e 0x153c2968151029e 0x163415c82b70446 0x3cc04a814c802b) (w 0x17543d0403f818e 0x15242a286c50b06 0x160c42e409584aa 0x2662a485450d8a)) (q (w 0x82a063c58310bd 0x29520d7c4b90ade 0x1aca0e3c5490a4e 0x1eb409a41e583ca) (w 0x83445e420b8faa 0xe1609283848447 0xf0a25cc20f1449 0x235c04882ad027e))) (q (q (w 0x14662588ace8123 0xa7228ec0011411 0x202c26b429d868e 0x1e7a2a0c8250a63) (w 0x26da2a9c46308ba 0x23241fa456188ba 0x10a439e846d103e 0x135c4e485068adf)) (q (w 0x15fe2b0876689af 0x135e1f984bb09ad 0xd42b3828d0749 0x68c31f830f038a) (w 0x13a40ed83250cb6 0x1a0c0cd82f10916 0x19ac3bd876b0afe 0x117426b846b08ba)))) (q (q (q (w 0x1d9a1d2c56f05ba 0x135e1d2848b8dc2 0x158c29380c90461 0x18fc18781e3038a) (w 0x13a432d819b0346 0x1c6a2b1c6190c96 0x15be0f185678192 0x112431f857f861e)) (q (w 0x92413586190ac6 0x230c26f864b0d06 0x135c340866b085a 0x13a432d80eb10c6) (w 0x112624586e10d06 0x158e27f87b90ad1 0x130410b81670599 0xa1449585630a16))) (q (q (w 0x1a0c274865b01d6 0x14043d241678dc2 0x122c22481670b13 0x42b3861882cf) (w 0x230c325830f0a26 0x142c26082cd085a 0x78c2c485630c7e 0x59c21b81a30c7e)) (q (w 0x13a432d80eb0892 0x1a0433586e10d06 0x12da0b3c48b09ae 0x1b841f9444983fe) (w 0x1094463416782ce 0x13a432d81a31252 0x1cf22b1c6e10d06 0x158c2c4c767084a)))))))) (q (q (q (q (q (q (q (w 0xf241ca836c8ac7 0x10ec45c45918c32 0x127c1be45ad8a1a 0xacc2c1859f0eee) (w 0x3342c885ad051a 0x19ac34081e30cf6 0x192c34184e90cb6 0x3b4166437d8c32)) (q (w 0xb3c1be83e305a6 0x130412481870822 0x207c47987a509be 0x13a432d8425118a) (w 0x162423886e10d06 0x135c0b385630c7e 0xdf60b882aa82cf 0xa6433544d784c2))) (q (q (w 0xe5c06583788ac7 0x7844f4840a8b13 0x14443a341e18a22 0xad436187d28817) (w 0x285a2c8c58d0a9e 0x11b424845ad84b2 0x11fc1f445af8842 0x160c2d584d10572)) (q (w 0x16c62a485450d8a 0xb6a061c3730185 0x208c40f4373803e 0x16f628884250b6b) (w 0x4d617783730269 0x20a2e0c1bf0461 0x2cc10b401f803e 0x170e19783e68167)))) (q (q (q (w 0xdde0d1847306ed 0x175623082fd0d5d 0xcbc2e1897d0909 0x12160d1876a865f) (w 0x75c20682ed06e5 0x11bc21081750b5e 0xdce09183c485db 0x108654881910ded)) (q (w 0x16be14383b5095d 0x1d5a2e1c2fd1445 0x3cc00681b3044e 0x54407a82b9007e) (w 0xc093805a8367 0xaae12c82aa844f 0xad20d9c1b30569 0x12422745d98d6e))) (q (q (w 0x712024c23b03b2 0x5c415541c583c6 0x1ed41d242ab83da 0x63c139875c874b) (w 0x53c13883fa889f 0xc122eec1e3089e 0x16ee00381250b76 0x288a2efc72b06f1)) (q (w 0xb1c16a45e787be 0x934064874485ab 0x7540c285548bd3 0x41a2f9c1a308e6) (w 0x63a042c109010a 0xce4142810f0336 0xa341fd814e8beb 0x78c19c85f5021e))))) (q (q (q (q (w 0xfee2cf88568673 0x11322fac24d0461 0x17de503806105fa 0x1621fec31907f9) (w 0x8ec10783f31472 0x131416584688bf7 0xfd410c84dd089a 0x17ec1af835d084a)) (q (w 0x68411b820f00f2 0x11cc4d24079809a 0x83c2aa876686bf 0x11f400e823b08d3) (w 0x48c0a244c5846e 0x23403082a507be 0xa941ef8160811b 0x7dc046815f0112))) (q (q (w 0xac1d281fc8113 0x66431f80890ece 0xbdc4ff82c7003a 0x8ec10782f71486) (w 0x30411b84c50032 0x83423e80dd0592 0x1d9a044c2371026 0x17dc4a9408d841e)) (q (w 0x9f4152819100ca 0x273c26c805f051a 0x158416683370982 0x1a0c27086870fda) (w 0x144400c801d018a 0x83c1f982370112 0x131431f808d08fa 0x2360da811e8113)))) (q (q (q (w 0x83c04484251335 0x22623e80230476 0xda41ab836509b5 0x51c4c984868183) (w 0x152c2fb874d0116 0x57c0a680590096 0x74062802b0322 0x274c52184150032)) (q (w 0x3041e08283021e 0x394046820f041a 0x22411b847d01ba 0x12e044820f0a8e) (w 0x141a02cc1bb08ed 0xf041e18783086a 0xa2422183c6811b 0x28d408f850306ae))) (q (q (w 0xedc226408d811a 0x142a060c11f09fe 0xa0c060850d1546 0x1432046c08d04fe) (w 0x15a413f85cd0386 0xfd42078423066a 0x12c082808d00b2 0x8ec106820f0a26)) (q (w 0x8c07280dd046e 0x18fa011c47d0112 0x7411d802308d2 0xada00ec23708fa) (w 0x66c2c181270fe2 0x54427a85450682 0x8c03480fe8047 0x8e52681db03f6)))))) (q (q (q (q (q (w 0xdc23183330925 0x66417c80fd0f36 0x7c4011863e806f 0x10a416e84d9006e) (w 0xc11d80c5041e 0x1c2a011c237003a 0x11341f983010f6a 0x8c0d3876b08ba)) (q (w 0x8e11b801d041e 0xde1cd88ad01d1 0x83c01184291485 0xdfc3dc4023846e) (w 0xf0c41985690a06 0x16c1f1804d00f2 0x12e00e81270006 0x136401b895503cd))) (q (q (w 0x12c265819109be 0x83c09383e300b6 0x8dc00e8003041a 0x83400e800301d2) (w 0x89c00e404b8c7e 0x6440e8405b8c7e 0x8dc1078a4300f2 0x1e600e81a10476)) (q (w 0x6840ec85110fa1 0x22611d801d04fe 0x22402680410645 0xdc3c189550a02) (w 0x7bc26f84d90676 0xc106820f0322 0x8dc02580e10046 0x18fc03c805b003a)))) (q (q (q (w 0x135c19681d08083 0x83c02d827f0082 0x12c070823b041a 0x10631f801d0342) (w 0x134c230899b08ed 0x144c1ed850b0a1a 0x86416382cb0a3a 0x3a2025c003006e)) (q (w 0x144c026c00107c6 0x834462805b88ee 0x1040dd801d0006 0x1040dd804b0046) (w 0x83411d801d0046 0x137c286864d041e 0x6ec02584db0982 0x8ec00e80230082))) (q (q (w 0x1e611b820f041a 0x137c03c842d0ad1 0x8ec106820f0096 0x1040dd8237003a) (w 0xdfc419404b8046 0x834212805a80f3 0x1040dd801d0006 0x12c11b8a430046)) (q (w 0x12e00e855b041e 0x5b202dc9770d01 0xbdc189851d00f2 0x136c26c803706d6) (w 0x231203cc00312aa 0x79c4408477006e 0x1e4001804d0a26 0x8c02081bb0096))))) (q (q (q (q (w 0x83c1068237003a 0x741308244803b 0x8c11a89bc8047 0x150c0ae4023841e) (w 0xac2d6863e806f 0x14440f6806e8057 0xae015827d0ae6 0x15ca020c16b0011)) (q (w 0x964015823f02e2 0x12e1d784a88057 0xdea037c2ab0ae5 0x2203cc395019a) (w 0x16a42b94089815e 0x28640e6406f80de 0x15cc03782a30056 0x8c0b8823e811b))) (q (q (w 0x2340e6825d0ae6 0x912011c06f0056 0x204343402b803a 0x259c41f868480df) (w 0x138c4a2868713b6 0x8c335867f01e2 0x18b414684ab0962 0x144c4cf8a6f105e)) (q (w 0x244045408d841e 0x211c02280530c06 0x31409387b300ca 0x90442680090312) (w 0x186412f8801113e 0x19ac316828d011a 0x17c44cf863f1196 0x8c289882f14de)))) (q (q (q (w 0xe5c38b4045841e 0x236524851480cb 0xad433b87a10c2d 0x15242a286c50b06) (w 0x88c056847a8123 0x24060c5d3000e 0x11da070c513024e 0x1ecc00487fb0342)) (q (w 0x144c02280c101c2 0x43c04687b281c3 0xacc2c18545029a 0x5e444f824904be) (w 0x1a04335800903c6 0x8c07084750c7e 0x174c14680c50182 0x1622070c0450a26))) (q (q (w 0x167c38b80f18a32 0xacc3428583072e 0x186433d81e304c2 0x92401186810cd6) (w 0x185c428866c81fb 0x28b407e863e81ff 0x984032868481fb 0x19ac30c867b0962)) (q (w 0x39412480fd132a 0xa340708a2d01ba 0x144c022820f0046 0x25434240658ba6) (w 0x16bc3e9826109fa 0x1eb433586190cf6 0x43c289820f0046 0x39406e8a2d11ae))))))) (q (q (q (q (q (q (w 0x174c03283d50082 0x78c36087d2812b 0x1a0433586190cf6 0x39412480950c7e) (w 0x43c0208a2d01ba 0x174c03288d707aa 0x1432022c023008a 0x26440a4065862a)) (q (w 0x125a04ac393049e 0xe4c36a40e18792 0x4164a886e681fb 0x8fa0b0c46f0921) (w 0x167c24c402b8056 0x666273867e82db 0x5820dac1db0df9 0xe6c17d41618852))) (q (q (w 0x98401541c3859a 0xd3c074417782ee 0xf0a0fec767039b 0xf54020420d809a) (w 0x5fc0d582228083 0x24043ea83f10012 0x24c43b342198ece 0xf641d38140844f)) (q (w 0x131c0fe820d027e 0x1f540c48007055a 0xfc425585ef0ae6 0x8640d08053044e) (w 0x28b40208281113e 0x83209fc7670482 0xfc4255813f0a06 0xa040d08053044e)))) (q (q (q (w 0x90410c80070082 0x12e43b38a2d113e 0x28b444f82410432 0x3c433b413f8ece) (w 0x185c33682610122 0x15142d08583056a 0xa8c124814d0a92 0x96433c4091851a)) (q (w 0x1f4c2a28583056a 0x1d9c04886910c4e 0x4fc124867f09c6 0x2b6407280dd051a) (w 0x1b943d98223021e 0x112048c0c50ece 0x4fc0d5818d136a 0x3c604887670006))) (q (q (w 0x1d0416d82c711a9 0x38c1f8888b032a 0x684004807d015a 0x3c40208281027e) (w 0x16e203ec0910ece 0x244140807d011a 0x97c3b380f10082 0xd540e6407d827e)) (q (w 0x16e402983c4811b 0x234339820b040a 0x160c2a2815100c6 0x1f412c8679056a) (w 0xa34140826104be 0x8e404880f10082 0x19fc2718767018a 0x1d9c2e9813f0492))))) (q (q (q (q (w 0x34096851a80fb 0x3d407982730076 0x14f415a8151007e 0xde42d2858d0a9e) (w 0x1002046c0cb0f9a 0x28ec000409187c6 0x1f603e841281e3 0x223a09fc5330c55)) (q (w 0xf8c2c74141854a 0x7f625d84a8839b 0x90a105c471131d 0x14278420d87c6) (w 0x88e23a89228433 0xb0a113c0070709 0xa0c024423584ce 0x8de52683a48093))) (q (q (w 0x75211cc1f105d9 0x2d211dc1a308e6 0xb5c1f840b58992 0xf8c1a789450716) (w 0x20540a6867b018a 0xe8c07d42438ece 0x12b41c6878684b3 0x1f9212ec34f01f6)) (q (w 0x81445b83c50596 0x238a102c2870516 0x6ba155c51b0076 0x8bc1108363012e) (w 0x334128876101e6 0x16942bc853d072e 0xde204bc59f0bc6 0xa8c3d741af90c2)))) (q (q (q (w 0xab61c986ce8443 0xec4159c9ef0c59 0x1bc15183f1050e 0xb260f681aa8587) (w 0x144c205801f0821 0x29143168187032a 0xb244e282c31096 0xa8c143804f07e2)) (q (w 0x9a00fc06f1242 0x9940c982d900ee 0x5cc23289c5058e 0x18b423781ed039e) (w 0x212c0048513148a 0x12bc2d780b10776 0xa1c027807d003e 0x1bc1ba89210546))) (q (q (w 0x23200fc4130ece 0x122c037404f872e 0xb0e1c68685011b 0x1f342c6810f0d79) (w 0x192c4b780d70b4a 0xffc36d82490cd6 0x9ac54e42c98e72 0xb2421286db030e)) (q (w 0x1ce404683f106ca 0x1d9c19f82c30d0a 0x7c1ba806f00fa 0x1be4342408d8826) (w 0x1d9c037808d04d7 0xb0e3818496811b 0x23200fc01f0cd5 0x87438b42c98726)))))) (q (q (q (q (q (w 0x12b401d84b10bc2 0xcfc47188350026 0x6bc04c871306f6 0x125404a80c710c2) (w 0x104c136806f0ece 0x192c14c80d7011a 0x7c04684c900fa 0x1f432540958592)) (q (w 0xec00885e08133 0x205452a8835052e 0x153c2bc82b511c6 0x18bc24b85b70b1a) (w 0xf241ef8099049e 0x1d9c24a801f012a 0x234209826d00de 0x12c41a784ac8023))) (q (q (w 0x178c046c4cf003f 0x2563b380110cf6 0x5bc1fb83f11289 0x147c2ae822d037e) (w 0x4433d84950aa2 0x53c06780d30ece 0x2542a28713029a 0xad415c82970536)) (q (w 0x161c362808c812b 0x1d9c008867b012a 0x3140988730811b 0x1c5a04ac243029a) (w 0x4433d8293003e 0xb5c004401f8ece 0x1cc41c58127024a 0x17ac2a7814d018a)))) (q (q (q (w 0x12b41f884b1099e 0x191c1f1834f128a 0x4433d801f011a 0x2fa00fc76700fa) (w 0x9a4497877105fe 0xc5c1c383f105a6 0xf8c1a7894501f6 0x4433d806f00ba)) (q (w 0x76c536408d8ece 0x7c1c6808c8133 0x83443a8008803f 0xe84365856903ce) (w 0xd3c4a2808d07e2 0xa74127859d07c6 0x1f4008867b00de 0x34e15784c90ece))) (q (q (w 0x6f4004401f803e 0x4fc12183df1166 0xd3c1f1806f0b3a 0x1d9c03e80110cf6) (w 0x50404a862882df 0x133c2f5854f02de 0x234256838d0962 0x4433d806f069e)) (q (w 0x7c069876700fa 0x17445b82b2803f 0x12b44a283f107c6 0x1d9c008867b069e) (w 0xa7412e405d80de 0x15241c586c514ba 0x494004824305ae 0xd3c1f18287024e))))) (q (q (q (q (w 0x4433d894507e2 0x132402e86490ece 0x179204ac01f00fa 0x90c06f8549053a) (w 0x83420180090716 0x254281887b037a 0x25141f883e300de 0x12b4258808d071a)) (q (w 0x1d9c008867b069e 0x1f4264805d0c92 0x2a4094405d803e 0xa9c28181bd0782) (w 0x1944bf409587c6 0x1b3a069c34f039a 0xf6c36580f904a2 0xe2c04a80d30792))) (q (q (w 0x167408585130806 0xfc41c684b100ba 0xd3c4a2808d095a 0x19ec037801f07c6) (w 0x7e3b3807d0022 0x19ec037834f04d5 0x7c02ec7670022 0xe34367805c803f)) (q (w 0x43c1f183c10792 0x12b4258808d003e 0x1d9c008867b069e 0x167412880f8812b) (w 0x1b2c04a829d040a 0x1743e886f9095a 0x43c1f1834f011a 0x1bc008867b003e)))) (q (q (q (w 0x24a2008c76700fa 0x12ba00fc2230322 0x1ca02ec3530426 0x178203ec005000e) (w 0x93c458408d8436 0x7bc288891a812b 0x101c0c6889e81a7 0x1d42e4412982e2)) (q (w 0x19f434086190d0a 0xfc44f581ac80eb 0x93c3bc416f8a22 0x93c38980c6835b) (w 0x25841e341af8dde 0xb3c25941bf8786 0x13a432941e78aee 0x166432d42058c8e))) (q (q (w 0x1f1c09f85b70b1a 0x42c07c89e107be 0x9243da83a7073e 0x10ac36d8a4d0e7a) (w 0x3e621382c70792 0x10aa085c90f0cad 0x203c3bd413f8dc2 0xe9c1cf811f04c2)) (q (w 0x15a421584bb027e 0x4fe21589a10826 0x83613383df0551 0xbdc2ab413f827e) (w 0x10ac2b4813f0db6 0xdb431f413f94e6 0x8344d0843b1322 0x22b408f826704c2))))))))) (q (q (q (q (q (q (q (q (w 0x14441e486e1071a 0xf6c25d804b07c6 0x10ac09f856901f2 0x58207cca730826) (w 0x2fc1e0411f83e2 0xd3c4068303070e 0x18e205fc3e3039a 0xf1209fc62b09ca)) (q (w 0x1a020b0c215015e 0x23c4c981470bae 0x134244813d0036 0x17c12282a9078a) (w 0x18fc0b080230422 0x10e421d86f903a6 0x65c1d5833106ca 0xbdc26a81910316))) (q (q (w 0x144453f828d08a2 0x1184456845d07c6 0x12ec07c87a5104e 0x1be2026c42b14e6) (w 0x9843bd843902c2 0x3e402686db104e 0x19aa02fc42b14e6 0xde42d2858d056a)) (q (w 0x98402f833f0c36 0x13436d824904ce 0xa344138461115a 0xe341f1867b14fe) (w 0x29cc25d80f90f4a 0x1692026c4130856 0xcfc1bc80ff10aa 0xf0c1df861b021e)))) (q (q (q (w 0x99c130877b0872 0x13453f828d0492 0xe6c33d88ad071a 0x209c20984610f4a) (w 0x29cc07c842b0976 0x10e43db82cc80bf 0x17c36d833105ee 0x12ec3d288ad0736)) (q (w 0x209c2098461009a 0x13607c842b14e6 0x1a1202fc96f0c95 0xdf207cc67d1382) (w 0x3ec33d40ff83e2 0x4209ec38d0726 0x5d40f0414783fe 0x5e60bc802a82c3))) (q (q (w 0x2ec16885590a69 0x3d41ad821f0052 0x1524050853901e6 0xa61cb815110b6) (w 0x1524007853901e9 0x32447d81510052 0x2662014c251072e 0x2c2050c00507c6)) (q (w 0xe741c340bb87de 0xd820cbc3e30696 0x229c44e420d85ce 0x84e238898c8423) (w 0x86e1f1834f10cd 0x272a10ec6ed1215 0x275416642238796 0x1a43044243923a))))) (q (q (q (q (w 0x99e4ee883e84bb 0x2032134c2cf00f1 0x1634559426b8a4a 0x8ea149c5a50b3e) (w 0xf8c417429783da 0x68c239897a8533 0xa9e1c988928537 0x32446782510bf1)) (q (w 0xace185845a855f 0x1552164c93d1215 0x8c2165c0210036 0xedc28642d184a2) (w 0xb76178838885b7 0x46a131c2630481 0x5fc05a42e78076 0x8c33542ed82fa))) (q (q (w 0xbee238898a85f3 0x1a0a155c2ab0299 0x251434142138426 0x17442d5832e85ff) (w 0x260414180108603 0x1cb2185c2a3143a 0x924031830b0892 0x21ec01182a3057a)) (q (w 0xa8c15e818703ae 0x73c22482848617 0xb1c16c41cf80c6 0x24425802708ca) (w 0xa8c14180b10b5e 0x168c347837a850b 0x19ec32588350aee 0x9c16780230c36)))) (q (q (q (w 0xa1439681ff0dda 0x994011824900ee 0x64c0c389a30976 0x7440d082a3057a) (w 0xaf41248187039e 0x1eb423782a3143a 0x7b4185802308ea 0x1f4091899c804f)) (q (w 0x12440eb808702ba 0x23d42378195030e 0x272c45c82650346 0x8c0f682bd0582) (w 0x271a013c0270546 0xa8c3d789cb03ee 0x1ebc3a7828680ef 0x21e4e581f70546))) (q (q (w 0x1c0d5843d0789 0x21c10b80b30506 0x88c03b884b1172 0x1e01382a30046) (w 0x8c3c588bb1095 0x66c293831a80ef 0x5a40a88ac90a92 0x64e011861a810f)) (q (w 0x2884380898907c9 0x106411882df0aee 0x145c128806d0c5e 0x19f4342808702b2) (w 0x18fc151830f0c06 0x19ec003868f0442 0x73e0c980270046 0x1ae20ebc069010d)))))) (q (q (q (q (q (w 0x75c34c80690052 0x73c03d815d0256 0x1a3c110863f0546 0x64c013867b000e) (w 0xa6011864b0c32 0xdea034c0230c95 0x8bc2bb85a3157e 0x11b43f0862d03fe)) (q (w 0x8bc0f3840e80f7 0x268c47a81ff0946 0x2052095c2490c5a 0x8bc0ff8287021e) (w 0xdec2d2854f0af2 0x260c21d840d059e 0x4ac238820b1172 0x9240c3819500f6))) (q (q (w 0x8c15181f7057a 0x9c33d868f0c36 0x1a40148023000e 0x1ebc0038027006e) (w 0xc0430140078546 0x25ac0a785450d02 0x56c08781db0c7e 0x271401382a3057e)) (q (w 0x27140fc800704ca 0xc02014c00704ca 0x13d201bc1e50d9a 0xdc2ff80d712d6) (w 0x22240cd863f0046 0x194412e8458806f 0x66c31f8023006e 0xa40fc81db1112)))) (q (q (q (w 0x9944e282bf02b6 0x19ec1518027000e 0x9e3898536800f 0x1a014c4af0d05) (w 0x1be4341403790f6 0x1ee050868280d3 0x1042050c3e30b79 0x168c1bd82cf030e)) (q (w 0x2aa406b88350aee 0x19ec00881ff0a22 0x23342d2412b8492 0xb3c177837b139e) (w 0x186c0c3866b0822 0xe3433d85110002 0xd720c9c4d90492 0x88c0c98175026a))) (q (q (w 0xf8c28884d90256 0x284251804d041e 0x4ae212838d0022 0x1e9208dc12f0235) (w 0x4405084a30256 0xcc40c583208143 0xadc12481db0db6 0x17c2d2858d056a)) (q (w 0xa3413e838d0cd6 0x12c19f850b0dc2 0x144411184bb03fa 0x1bc1f1820f0cf6) (w 0x4402680a107e2 0x286288870c8097 0x1a0a07fc25f01fd 0x12ac341412b869e))))) (q (q (q (q (w 0x4d62548682825f 0x1a0a0c9c3ef0d05 0x128c34141958dda 0x75e2538682839f) (w 0x85a0f2c4a10d05 0x12ec34141e7892a 0x88625f8682842f 0x1a0a111c34b0d05)) (q (w 0xd54341425d869a 0xa16252868284cb 0x1a0a107c20f0d05 0x1e4c34142bf897a) (w 0xb6624a83f28583 0x1a0a177c7c50d05 0x21bc3414301904e 0xc4e2f686828617))) (q (q (w 0x1a0a18bc3d70d05 0x1b8c341431b91a2 0x3b624a80ec8643 0x1a0a191c8d30d05) (w 0x251c341432d9166 0xcc64b18682865f 0x2552199c4951129 0x249c3414335892a)) (q (w 0xd064c386828677 0x1a0a07dc0fb0d05 0x2854341434b92ea 0xd3e5168682869b) (w 0x1a0a1a9c4951305 0x1b6c34143558ce6 0xd6e49f868286af 0x1a0a1aeca490d05)))) (q (q (q (w 0x294c34143619052 0xda6398868286cb 0x22e21b5c4950899 0xc1c341436d892a) (w 0x40e24a8102860f 0x2a7a1bac7d70d05 0x174c341437d892a 0x2c6058868286ff)) (q (w 0x1a0a0e6c1cd0d05 0x82c34141fd83fa 0x11602286828417 0x1a0a020c0410d05) (w 0x304341425984b2 0x6fe24a81be8183 0x81205fc0bf0d05 0x1b843414205892a))) (q (q (w 0x4f609e8682870b 0x1a0a02ec05d0d05 0x2ec34141298252 0x90e12186828177) (w 0x1a0a10ec21d0d05 0x1efc341438991d2 0x65e0cb8682872f 0x1a0a059c4950165)) (q (w 0x86c341426b84d6 0xbee17d86828437 0x1a0a03bc49500ed 0x1234300404b8096) (w 0xcec4328288873b 0xe7e09583048677 0x8760d183330439 0x54a013c02701e5))))))) (q (q (q (q (q (q (w 0x3b40cc43a58e4a 0xb1c08643af87c6 0x2fc3da8336821b 0xd9409583110f3e) (w 0xcfc09a40bf839a 0x56415087ae826b 0xc46087831c82b3 0x133218ec86b083d)) (q (w 0x158c342866b106e 0x295c0f1852886cb 0x2c405583688763 0xcbe19783bb85fe) (w 0xf2e04781f702bd 0x117418b831d0599 0x2a9a18ec1930b4e 0x6c40cf42c38586))) (q (q (w 0x85610a8010833f 0x1cb2168c0cd05a1 0x83407a43d583fe 0xae2106c30901e6) (w 0x83429d858b0b82 0x19ac035806d049a 0x151406486f5029a 0x8361f283e90e26)) (q (w 0x2a9c0ed828d05b9 0x7a1ebc24f0572 0xe1200fc1930346 0x2640a843ef8636) (w 0x2662c6854f0572 0x10e06a80830085 0xb2c202408382fa 0xdc423981a30086)))) (q (q (q (w 0x123a021c3f705b2 0x1f4c33d417d93a2 0x1b040a742b98c32 0xadc02487f087e7) (w 0x9242c1823f048a 0x76c0a783f30a8a 0x68c2aa81d300c6 0x126239817f05f2)) (q (w 0x8fe26180430331 0x1b3c1f2849b0ae1 0x1e5a1f9c2510192 0xe6c0b343b38766) (w 0x10d403b85070206 0x14bc1f185130766 0x40e0cc82fd06e2 0x18c4b583cb048d))) (q (q (w 0x60416c424780c2 0x6062aa800906be 0xd2616683490ee1 0x1bc416a802f048d) (w 0x18fc076834912d6 0x66403187730302 0x14bc1b881030bce 0x40c3b9800907c6)) (q (w 0xfca017c3e306e2 0x8141b383c90732 0x2a407180db0782 0x1342cd800906a2) (w 0x110c14540e387c6 0x24098893d0ee6 0xf8c0cc80e310f6 0xf542e740e3805e))))) (q (q (q (q (w 0x1c1c340830f0836 0xf9c2db852d0af2 0xf0c1e48247064a 0xccc0cd84430bce) (w 0x37c00c8005018a 0x394165863f0c96 0x11c4235802f01c6 0x14bc0cc83e301da)) (q (w 0x91c18c89ac8207 0x1d20c0c123076a 0xbd4179818d09be 0x91c0af83370116) (w 0x19ac030896b00c6 0x40c091818100ee 0xf8c235847101da 0x6407280050a5e))) (q (q (w 0x38c165863f01be 0xdc443d8199005e 0x2204455836a8033 0xc0c1b881a7024e) (w 0x14bc1f181990032 0x295401d808c8033 0x15e440a88e30466 0x14444d4402f8a9e)) (q (w 0x22e288873480ef 0x8d2071c1930b69 0x7fc03440ed8a22 0x1c4c1bc822f067e) (w 0xdbc26f40698b3e 0x144403b81a30af6 0x6060c983408207 0x64c1058759025d)))) (q (q (q (w 0x8c40ff81650022 0x4be29386c5045e 0x49c028877108a5 0xe2c05782d70012) (w 0x4409583690f92 0x90c4ad405187c6 0xe2a057c3e3059a 0x6361f182d70256)) (q (w 0x90c0578223070d 0x22417f40af87c6 0x2bc4b4835d06d2 0x2260c98471031a) (w 0x402581030099 0xbe432540af871a 0x1fe447c80d703d6 0x1a143408393082e))) (q (q (w 0x19ec33e89710c06 0x582102c99307c6 0x41f182050326 0x412f837c82c3) (w 0xdc40b08412840b 0x35c0db864a82c3 0xf8c33d820b818a 0x108420942238002)) (q (w 0x15142d58235925a 0x5841928223029a 0x5861f1867b12e2 0xe4c0b0820b0ff1) (w 0xf8c33d89710d0a 0xfa20b0c04d0002 0xf8c33d820b872a 0xc9411a89928447)))))) (q (q (q (q (q (w 0xf8c026867b0446 0x5840a1867a8447 0x88c30c414387c6 0x1cca0a1c1610286) (w 0x88e06d83a307c6 0x8d647180630be5 0x63401082d70425 0x6361f1839e8043)) (q (w 0x144a109c16905a1 0x7fc11740c18182 0x12c42db87550af2 0xa2e1f18396848f) (w 0x8ca165c3e30ee5 0x6640254207840e 0xc6609583c085eb 0x90202ec05d065d))) (q (q (w 0x106107834f0082 0x906127849d099d 0xf9209ac4b10269 0x167c380837913e2) (w 0xaaa19bc5830b16 0x3d401f837b001e 0x15dc29d852b0b46 0x146a007c0c9106a)) (q (w 0xec07a803f001a 0x1a141288618801b 0xaae0c9835a807f 0x1bf20d2c1a50a11) (w 0x9840bc4349851a 0x224028405580aa 0xf8c3e482cc80a3 0x5e60e8863e8113)))) (q (q (q (w 0x104203dc0db00f5 0x82a06dc1850322 0xab20c8c3250e02 0x205a0e8c3e5048e) (w 0x2e405b82eb0612 0xf94449876109a2 0x178c07980f507d2 0x15dc389853b0e02)) (q (w 0x440cc81ff045e 0x20ea05bc39904a2 0x16aa05cc5d500ee 0x3d63e382ad02da) (w 0x1b142d084990f41 0x3d4099862e82db 0xad41bb82b90a86 0x5b42c3854901eb))) (q (q (w 0xbe4342825506e2 0x1a1c0cc83e305d2 0x82e48880cb09c2 0x161c2a480f50cd5) (w 0xdc4003829d02da 0x66427086870d0a 0xba4105867b0c36 0x6442c540f587c6)) (q (w 0x144422e83d71092 0x6460ff800e82db 0x1e84258833f06a9 0x16442d285eb0b12) (w 0xb9a105c255041e 0x1f4c0a882730266 0x1b3c2f583590a9e 0xdd425884cf04ce))))) (q (q (q (q (w 0x32c12a804f067e 0xba41f182f9009f 0x12c41ef876e8267 0xc944e886d30286) (w 0x144422e83171092 0x18c309863e848f 0x16c40a881a900ea 0x4cc28880cb0d02)) (q (w 0x1a144888255048e 0x8c33582e901ea 0x21e427982ac8267 0xd0c0d4c2550226) (w 0x8c17481330d0e 0x19aa099c9110d0a 0x8c07a81330416 0x104a099c9110d0a))) (q (q (w 0x4cc105c011041e 0x9dc38e413381ea 0x1524167881500f2 0x14440c9812f058a) (w 0x8ba097c251019a 0x17ac2f1857914ee 0x99e0c98934848f 0x7442d5833f07f5)) (q (w 0x144413341d187ca 0x36153800c84cf 0xb3c0ff871d00f1 0x3340c982670682) (w 0x1ad411a407984a2 0x4cc32540cd86ee 0x19f41238768854f 0xf8c02786810cb6)))) (q (q (q (w 0xba40d4868702da 0x19ec07a83470d0a 0xa9c09983e30c36 0x99c04b8268809f) (w 0x19f204bc251025e 0x10545458681082e 0x19ac32d824709a2 0x29cc2778251012e)) (q (w 0x19ec174804f0d0a 0x4cc07a83e30c36 0x13ac007404f854e 0x4405b867f03fe) (w 0xa9c027845f04a2 0xf8c30d867b05d2 0x25c342404f8266 0x1f6c0c8409789de))) (q (q (w 0x9b404b86870302 0x8d403a863e825f 0x1a1c0b686810b62 0xd1c09786850352) (w 0x186c33d80f505d2 0xa9c027813307c6 0x3d41748096825f 0x4cc1f1861b0cf6)) (q (w 0x1e43424097854e 0x19ec07a82e9012e 0x19aa03cc2a707c6 0x149c1684097800e) (w 0x8d40e9854902ca 0x5b628881a303e6 0x14ac380800d11c5 0x84c16f85770a76)))))))) (q (q (q (q (q (q (w 0x3633e8251061e 0x152434086c50ed1 0x3431f823502da 0x25c343866b0cfa) (w 0x4bc03c868504a2 0xf8c30d867b05d2 0xa9c027826d0266 0x3c0968026801b)) (q (w 0x19dc016853f045e 0x4400381ff053a 0x9e136867b154a 0x215c3b083630235) (w 0x14ec2d185e301e6 0x8bc01d85770e26 0x440ff82af0fb2 0xba4013825103a2))) (q (q (w 0xf8c30d867b01ea 0xa9c027826d0266 0x95c0f0400d801a 0x9e1f1817f0346) (w 0x149c2d0824106f1 0x1862016c5490d8a 0x13e026800d801a 0x24c02b80a702bd)) (q (w 0x18c4b582cd05e6 0x6140c4854d0982 0xac0f181651376 0x19f402182610c7e) (w 0x5dc02a86810262 0xbd40b389f70f6a 0x2444065800d0cd6 0x10e297804f07c6)))) (q (q (q (w 0x15625b849f0fed 0x160c2c587010419 0x18c2f9863f1082 0x27dc11b868100aa) (w 0x19ac3258167049a 0xbd406582e907c6 0x2444021804f001a 0x1b9c31f40438a5e)) (q (w 0x1a040f18034809f 0xd5c51588db0336 0x594335818b01d2 0x18fc1bf834d051a) (w 0x4a40bb80410056 0x1444130804b009a 0xae021800d07c6 0x1a42c18377009d))) (q (q (w 0x192c11b824d0d02 0xf8c1c289f70cd6 0xac174804d0096 0x10c00689110196) (w 0x144421280e28083 0x25ac2f4404f87c6 0xb9408f81db0c7e 0xafc1d589ff0e96)) (q (w 0x144421484d909be 0x15ba02ac00d07c6 0x7fc485863f02d2 0x18bc340800f0246) (w 0x9343ed80550cfa 0x34027826d05d2 0x87c07940558d0e 0x15dc04e851f0a76))))) (q (q (q (q (w 0x159c52a82df03ba 0x1dc31f830f001e 0x192c12680550fb6 0x13c33580410d0e) (w 0x134065826d0096 0x10c488800d0056 0x160c0d9400f85d2 0x8c2015c53b0a56)) (q (w 0x132020c09902ca 0x10e1f1800d000e 0x15e00780558a5e 0x3402b804f0095) (w 0x13840038686809f 0x18fc187802e80af 0x1bd411a837b0026 0x16dc2d5854f0b3e))) (q (q (w 0x245415d89928027 0x192c00987c707d2 0xf8c33d82e901da 0x134025800f0046) (w 0x186c02a84e5001a 0x10c34383e30046 0x3630c800f009e 0x3144f681db0691)) (q (w 0x284087818300c6 0x12401387430862 0x3400081a305f2 0x2adc488400f8332) (w 0x3400782048027 0xdc40168234801f 0x664342866b0c96 0xb606b864a804f)))) (q (q (q (w 0x34000800f004e 0x23ca007c9110026 0x138434385d5115a 0x400782f5009a) (w 0xcfc1b9400f801a 0x16ac44983790c5e 0x15242a286870b42 0x8d42ea831f05fa)) (q (w 0x1fe418885de8027 0x3412f8a62804f 0x1cc2aa402f82e2 0x68c04181b708ce) (w 0x3540068511005e 0x17cc03e8332805f 0x196c0d1835f077a 0x416c802f05b2))) (q (q (w 0xbe00784e9001a 0x87405581870061 0x1c4041890b0efe 0x121411d808b10b2) (w 0x35400685110346 0x3c16c837103ea 0xc6017800d0002 0x6dc1de83290591)) (q (w 0x354006835f0106 0xb640068001047e 0x7fc2b184b68087 0x17cc48580630093) (w 0x432d835f077a 0xbc02182d9001a 0xbe27483e3001e 0x237405c4043809a)))))) (q (q (q (q (q (w 0x68c14d8969115a 0x144401780310086 0x3c16c800d0002 0x1cdc0b0400f8332) (w 0x29ac007802f801a 0x15c0068001001e 0x32007c3e3001e 0x15e4020403181fe)) (q (w 0xb8c00b809e8083 0xdec4b7823107d2 0xf3c08c87130e02 0x17642c1858b0526) (w 0x93c14a80950586 0x1062888040802f 0xf8c0f8816f0471 0x14440fa817c8087))) (q (q (w 0xbec4fc404f862e 0x14440ba81ef01a6 0x34000800f07c6 0x15e006816100ab) (w 0x141a034c07d0429 0x1194229807187be 0x73c06d8a47058e 0x28f4078825b05f6)) (q (w 0x144412f88010062 0x40ba83e3001e 0x64c0f04077801a 0x40ba800f07c6) (w 0x79422b4079801a 0x14c52383c5058e 0x247c0ec80030242 0x1dc00783df00d2)))) (q (q (q (w 0x10c0f0805700aa 0x1e44fc80db07c6 0x1444006800102ea 0x22021c07908a6) (w 0x3400081ef0072 0x264c55b802680a7 0x14c0a183df00ab 0xc406280d90202)) (q (w 0x3400081b71002 0x15202bc3e30cf6 0x40402981a51146 0xc406280d90012) (w 0x144402b81b71002 0xf8c33d800d0002 0x4dc09d81068063 0xc8403983c50036))) (q (q (w 0xb740d2893713d2 0x117421082f1132e 0x14441d481f1067a 0xf7c006800107c6) (w 0xe7200dc00f0286 0x14e15b82b503d6 0x15e2c5870107a5 0xa3402b80530cd5)) (q (w 0x11c34080bd0292 0xb402a83bd0202 0xc41f1867b001a 0x19aa023c9930286) (w 0x74c1468063036a 0x10e4222850d03b2 0x140b983b906b6 0x1444016804700aa))))) (q (q (q (w 0xf8c33d800d0002 0x3c0a183df0062 0x1174027401b8036 0x11e0068001001e) (w 0xf8c33d802d0881 0xf12027c5b70a9e 0x9942b5843b0162 0x8943424053801e)) (q (w 0x17c193847f06b2 0x2a4042838d004e 0x99400683c5014a 0x1b1425a83c9001e) (w 0x18c0a885490b42 0x10e40248028804f 0x152c3a680f9004e 0xf8c33d802d02a2))) (q (q (w 0x1144007804f04ca 0x14c4c881d500c6 0x88423082cd05c2 0x12d41e48a7b0a1a) (w 0xf8c33d8511009e 0x24023868109de 0x6c06981ef0072 0xaa4007800d0002)) (w 0x13c0430062 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14966702233),(3,139102583791803),(6,1826968),(7,1826931),(8,1917106),(9,581893782812254440834304761878),(10,1950094376000937998),(11,309521583074407217135866011670),(12,14429347855),(13,76473708734154376102756496),(14,1121499123834839191),(15,1058472918575865970),(16,1058472920454586482),(17,1581239),(18,9150666050929243381894),(19,76473708734154376102756508),(21,1062277076313196304405106966538),(22,12214525975),(23,122608500031644),(24,1117021915170947255),(26,2398346971951317467174),(27,139104194404539),(28,1058442681200550027),(30,747734221765796391422965989382),(31,136349642858551),(32,130874448009306155298250774),(33,15503974586),(34,122058341539954),(35,1139543212648292497),(37,136904902959218),(38,2039994),(40,127008022642802),(44,1080995317913796655),(45,131954280636463),(46,1017931725500735602),(47,1540331134025130066),(50,1139531665762771132),(51,1139532765609566362),(55,2064618),(56,139104597409949),(58,9150666050924544794671),(60,15772475615),(61,1035946122064060530),(62,9866182799),(63,1445703312900284454),(64,1917053),(67,56826413068072139926716430),(68,968390482211733654),(69,8670974120176542671014),(70,34456525938062699905761286),(72,9150553451042148909206),(77,102816284008587),(81,65289816507427531120648328),(87,1121518913030340697),(89,116010692010099),(90,1035949972367917177),(91,8633621192289498112022),(93,1058472916428152946),(95,9335052421375018541170),(96,999901933895573618),(97,121506505072786),(99,124528694463666546408955960),(102,71031291772820799294472247),(105,122607291736199),(106,129207784300683),(112,193528878538839),(117,1139539913509281979),(123,34759827421229969580310534),(124,13577920657409239253040),(125,118761685311602),(126,13872496542763753201751),(129,9187537017229832315055),(130,34154552733074675485499430),(133,138550948839478),(134,136354006147224),(136,3210026233591258021926),(137,4612231005115496538168),(149,14430134386),(152,12550627462),(154,124252666609747),(156,31131869222130632009891854),(158,74225155981401),(159,138550948626460),(160,139100771729565),(163,1916979),(172,106115422724241),(177,27112407084),(179,139104932790464),(181,103366643605651),(187,136901748514951),(188,792727004046802990),(190,8892402629995918655633),(198,1053960520640577650),(199,216198623455821838),(201,129208120270962),(202,842271545871089778),(203,968391028141899890),(204,1917043),(207,10994750418568285085706),(210,1071986469458272395),(214,4464404832802530803734),(215,626464155262989642046305091622),(222,1053964373361049739),(223,8191318250108308570227),(225,75263823593769874975285383),(226,11142342363015744405542),(227,1292580925569687590),(230,120960709116018),(231,134705409581170),(235,124808731189362),(242,134705409843314),(243,100067571810419),(254,1139547610090717298),(256,2176963526717731848198),(259,11437499269896189689875),(261,15704973426),(263,102816619585650),(264,626471413245783519379978403978),(267,139104933027954),(268,126458267099283),(269,118207097659506),(272,139104664330354),(273,136903627317395),(275,1053964371145973907),(276,128108541304966),(286,4169256925423617753102),(289,1058472920589369458),(300,1121514514984001650),(302,14295916658),(305,1121496924475826326),(306,14161174642),(309,623996741539576004203577925746),(311,2250768520160596934678),(322,134704335839346),(325,118761685434482),(327,9150404801458388541468),(331,1058452027854938254),(332,16175161559),(334,1116998272919207993),(335,136905574113433),(341,71032915243979706371031154),(342,544999332760969272),(343,544965794837250073),(345,4575283480918904700972),(352,118211057238130),(357,118211057508499),(362,999917328266371207),(364,15436898419),(365,1139540461721452699),(366,1139543212648005808),(367,252231818252861462),(374,999899734335611001),(375,1017935575871864946),(376,1139543212648112304),(380,1499200),(383,124259243802738),(384,1139547610761887858),(386,1053964372689502346),(387,1099002566376079474),(389,1139534964968824946),(390,138551350878272),(391,126456051392551),(393,124259646742642),(395,139104060350578),(396,999920077984972914),(397,1139547609486778482),(398,9335137999664885588082),(401,9335174030109561127026),(406,999920074092601458),(407,1017931725769457778),(408,9335052412577918435442),(410,134705007009907),(411,11843809579107110019094),(412,6899883986427813683214),(413,6936818041062712983666),(417,105565599539264),(418,138548934615101),(421,134155586953330),(425,1139547061005811827),(430,118208976740466),(432,1139547610761724018),(434,9150449851751736344636),(436,118207835979890),(437,1062978718233084019),(438,846779546498056307),(440,1523827),(447,102816619348082),(448,9335151511563211907259),(450,139104932790386),(452,1058448729051324530),(461,136903762043084),(466,2029367048981885141006),(471,1139528916983570547),(472,4169450606597081890863),(477,124259243548786),(492,14832697501),(496,1916987),(503,139104932782194),(510,1085498366912831664),(516,130857387704518),(521,1917114),(526,29058351118),(547,8781713157805590397102),(549,9335137998015013798062),(551,2398342468351690096654),(554,4612194985114302218292),(555,9335151511563212128460),(559,136355146842232),(574,842273747645841542),(576,1523837),(602,193530690240599),(630,1801508028320399418),(636,106115422724249),(637,1139516821147484313),(647,76473708738656327737770163),(656,222652312666118),(657,224851335921670),(659,3449143),(663,2064499),(664,75264635318068610969821394),(671,391843957598208026),(672,75264635367608206870896850),(674,3383583),(678,216198623187353614),(679,3547423),(681,9335137999114257268946),(687,20065976364),(689,136352328237113),(690,3481903),(692,16980353224),(693,15906463915),(695,4169256924873861939225),(698,1400676665629884454),(700,3547447),(702,2629947),(703,69519949751626503534534681),(704,8855473062466562695215),(706,15772401710),(710,3547457),(713,3285347),(714,1058467972988420301),(715,224306009833544),(716,1441187618846343197),(718,128655344189494),(719,3383639),(729,3023201),(733,1053964371146162323),(735,3383655),(737,8670969634720803414173),(741,11142297321521979711530),(748,292766964886224918),(750,4169256927072885096462),(755,1139532765072941213),(760,16175128798),(762,11437274089914821189654),(781,117659959230487),(802,9335169524304802873450),(810,9150620988537844391975),(826,824242854582960266),(861,1117019161626460249),(866,3449209),(867,36574175471422335386845231),(869,119311441690777),(870,3383599),(883,1441214007528063023),(884,1292558934397468686),(893,9335137999664885547210),(896,3514721),(905,3383607),(906,36574286156372784414244886),(918,1139516821147631770),(923,12953264273),(925,2398346971951317434382),(934,3481969),(941,9150639008432972570679),(942,2398346971951317467150),(944,13872496542762075086873),(945,13208332681418425950255),(949,1139543212648317098),(951,1139544862318485724),(952,1139532765609935048),(955,34154552728568326877552662),(956,2398346976349900914710),(958,999920077649698963),(960,139096073543773),(970,999917328870465671),(973,134704738697353),(978,16712106200),(980,12282380438),(983,12953551008),(990,193521630511121),(992,1139539913240846490),(995,193520221216793),(996,999917328870744214),(997,2398328961401300058134),(998,396364601467551766),(1000,122059885224090),(1004,252231819058135054),(1006,195164521971718),(1014,1139541563380875469),(1017,252231819058167830),(1020,48383880544278),(1024,12282175623),(1030,999917878962176135),(1034,157236001693722),(1047,16175161566),(1052,4464580488581832212536),(1066,238048629981240),(1068,8781492448984833540251),(1088,1058467972988231819),(1089,1058466872805515403),(1091,1071983720075436198),(1092,1139516821147566234),(1104,193522435751965),(1105,138554573168861),(1110,136903761952921),(1114,1139540462862344349),(1119,102265051635847),(1121,136904768684215),(1132,819738705199775883),(1134,139104932790485),(1137,157236001693710),(1144,193522167373904),(1155,562998336295403549),(1157,1058448728716075162),(1162,16912711773),(1163,139100771664029),(1168,1139516821147631786),(1174,1585405623943790679),(1179,114912589840528),(1180,999918428382363802),(1184,8486502191235264069766),(1204,1071985919098724522),(1205,9664061455),(1208,12483526683),(1218,824256600088977543),(1224,130854300278954),(1225,16107307089),(1233,1139544862251368636),(1235,999910180568653971),(1238,67103352950441142543122578),(1247,1058467972987986059),(1248,13577348635934797389872),(1250,1139516821147680944),(1256,132505379938449),(1261,14362542169),(1266,15772401839),(1267,118761685827734),(1271,15503966383),(1273,1121502422637977753),(1282,819740354534367366),(1286,9335137998014611202235),(1289,1139540462258323611),(1293,13872496542763753201720),(1296,224852074258438),(1299,1058467972317143179),(1303,118211594469526),(1317,1139544861982597307),(1318,139104932995265),(1323,1441214007528095791),(1327,292764765258956817),(1333,106114617417881),(1335,16175055023),(1337,2064570),(1350,222654258888719),(1352,1139543212648169648),(1354,1139547609687883890),(1362,138555110015096),(1363,1441218405574606903),(1364,138554170064950),(1385,100615582793866)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569703 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x19f4342841706c9 0x140421c83068053 0xa43404049801e 0x12c414680470086) (w 0x9941e2804900e2 0x47405e8155028a 0x3c0f780390012 0x34000801b01a6)) (q (w 0x6e013803107be 0x196c3428393002d 0xd0c34383e30cf6 0xf8c33d802d0216) (w 0x5e00d86870062 0xe9c456846106c1 0x104c02680168037 0x2406c837e802f))) (q (q (w 0x3c107809b130a 0x31a013c00d0002 0x16dc38983e50792 0x1bc1c98041045e) (w 0x19ac342864b0ac6 0xf8c33d800d0002 0x1e400881ff004e 0x9c33d802d002e)) (q (w 0x7a014c01707c6 0x12c0068001001e 0x7e00b800f0052 0x17ac1bc8135099d) (w 0x33402083f10b4a 0x192c2b1839301ae 0x4007866b0d0a 0xf8c00f867b001a)))) (q (q (q (w 0x3200fc017004e 0xa600f800f015e 0xa400988ad0205 0x35c00f800d0002) (w 0x5c013867b0c96 0x7c007804b07c6 0x5e0e388e28027 0x3200fc02f0025)) (q (w 0x2013c0130e6e 0x7c009800d14d6 0x228c1fe8108803f 0x6940eb88830186) (w 0x242c03980ef01aa 0x22c42c81730312 0x264427c81ed00fa 0x3c28881a3052e))) (q (q (w 0x4c1f180070046 0x7c013800d0002 0x7c00386870102 0xfb2000c3e30026) (w 0x44f2400d8fba 0x4e000882e801f 0x18fa00fc00114dd 0x42894027801e)) (q (w 0xc72017c4710053 0x2ec155403188e2 0x40c982ef04ba 0x10601781988073) (w 0x123a021c0010be1 0x4ac1ef8553017e 0x44f740478002 0x12e01784128093))))) (q (q (q (q (w 0x19ea024c0490c7d 0x6e4159404f86d2 0x94c15889c1090e 0x7c31f4053882e) (w 0x4176824480ab 0x407280b480af 0x1a618a845680c7 0x19c28381e5088d)) (q (w 0x18dc322846b07be 0x1c6000847908be 0xcda039c06306d1 0x43c15b875d0296) (w 0xbc419840778002 0x84203cc0010f82 0x4418283df050a 0x1dc0ed80790c66))) (q (q (w 0xc09e80730cf6 0x454275810f016a 0x7c31f827904e6 0x79422540798002) (w 0x1e4038407d8ede 0x454275810f003e 0x37430c407194e6 0x15e124825500ae)) (q (w 0x58c31f81e900ed 0x148441c825300ae 0x19ec340867d082e 0x2d4039813d0016) (w 0x408b8119021e 0x1c413c82730d0a 0x15e32d83710096 0x13e06280d7009d)))) (q (q (q (w 0xa3c31480718ef2 0x42c127807080e7 0x2a9c32540718d5a 0xe4c02f85a50b1a) (w 0xcfc33d80778d0a 0x1c41ef80670632 0x9dc139805700e6 0xdc4087865b022a)) (q (w 0x9bc2ec40578002 0x24dc03e83be80e3 0xbc4548817d0ad2 0x422e831708d6) (w 0x113c13882b680e7 0x76c039841280f3 0x53c2a2858300f2 0x1e61b8801f0c7e))) (q (q (w 0x25ac20981fb00e5 0x196c00f863f00f2 0x1dc200fc37100ae 0xb54044807985fa) (w 0x1d40128063032e 0x4ac007863f0d0a 0x17742c240638002 0xada03ec0010d02)) (q (w 0x15143a6858300a6 0x15f413d40818a96 0x824148819d14ae 0x344546856d02c6) (w 0x1b1c1298081029a 0x18fc0f18025027a 0x1a14340867d001e 0x8ac031867b00fa)))))) (q (q (q (q (q (w 0x104c000865b09d6 0xdc402b804b003e 0x1e4365401f94e6 0x32414587c90c32) (w 0x93c32d8071018a 0x18e000812b0c96 0x196c2b1802d00e1 0x1a14031867b0c96)) (q (w 0xb61b8801f00ae 0x7fc127853f0cf5 0x117c008859d065e 0x16342cc406387e2) (w 0xf741f2813f0b6e 0x1b2c17e81cd0792 0x19ec313828b071a 0x1c406280d70192))) (q (q (w 0x19a43568657049e 0x15c00f8063005a 0x7e24083710096 0x19aa016c0fb0011) (w 0x22b430c401f803e 0x85c18d85408097 0x14c202bc0010256 0x409582170636)) (q (w 0x7e026801e80c7 0x19ea038c0010b29 0xdc406280d700a2 0x26fc0bd800880f3) (w 0x1f600083df065a 0xfc0ad80330145 0x1fe416f89930492 0x221c0b2807d12e2)))) (q (q (q (w 0x19ec12182cd0726 0xe4018832f0fda 0x29cc20984710326 0x8c1b880790d0a) (w 0xc6011864b009a 0xe940a982750dd1 0xe61ef88b48067 0xf8201fc1df0401)) (q (w 0xfc2e5400f801e 0x1e6087804e807f 0x15d203ec1390cf9 0x1a140068233082e) (w 0x1b4340867d061e 0x1e413b804d00fa 0x13a408c811704f2 0xe4313400d885e))) (q (q (w 0x73403884390d96 0x250201cc12b07b2 0xa2c3e48039117e 0x8c027832f0256) (w 0x19ec06280c90062 0x1394274800101ae 0xfc33e403987c2 0x1b4035868104ea)) (q (w 0x149c18780330466 0x5342a585650a92 0x8c00680390c7e 0xc4007863f07c2) (w 0x29bc006c0230c96 0x7e4039400f8002 0xf8400784e914e6 0x234118400d801a))))) (q (q (q (q (w 0xec0b4806d0466 0x36006865a801f 0x15e40a6800f02a1 0x41e1400f8a9e) (w 0xce00083c68063 0x1f4201cc0010f29 0x43e0403b8002 0x136000880c807f)) (q (w 0x1df2039c0011101 0x449c40798002 0x206000877080fb 0x2502041c0011359) (w 0x418240858002 0x2360008a268117 0x92049c001134d 0x403340258002))) (q (q (w 0x25600081bc80cf 0x89a04bc00105a9 0x42dd40998002 0x11600080448137) (w 0x6fa04ec0010385 0x4135409f8002 0x28e00085c28143 0x1f22052c0010bcd)) (q (w 0x406040a78002 0x600083188153 0x18fa057c1bb0355 0x7b431f40b18342) (w 0x26e0dd809a816b 0x28ba05cc33b0c7d 0x8c43b182cf018a 0x2ee0b487130b7e)))) (q (q (q (w 0x9b4006c00d003d 0xde01b800c803f 0xf7c033856b0a1d 0x48c15280a50282) (w 0x69c0064067801a 0x2f60ca800c814b 0x3205fc1270019 0xa0c00640c1824a)) (q (w 0x31e13f800c8187 0x32065c2a10019 0xa1c00640cd8512 0x356107800c81a7) (w 0x32058c0b10019 0x9f400640d98546 0x376140800c81b7 0x13b2039c0730019))) (q (q (w 0x3ac00640e3803e 0x1e603c800c81cb 0x32074c8890019 0x245c00640eb938a) (w 0x236046800c81db 0x32077ca0d0019 0x27cc00640f182d6 0x24e049800c81e7)) (q (w 0x3207aca4b0019 0x4c400640ff9242 0x40e1c0800c8203 0x32083c36d0019) (w 0x26c00640998132 0x116022800c8137 0x3200ec01d0019 0x1cb400641098672))))))) (q (q (q (q (q (q (w 0x4561c4800c8217 0x32003c0070019 0x7c0cf4087810e 0x4661d7800c822f) (w 0x3205cc0b90019 0x28c006411b89f6 0x47623e800c8147 0x3208fc1770019)) (q (w 0x2a400641218596 0x360ac800c8153 0x662007c01f001d 0x93c33c401f804e) (w 0xa144d1412389c6 0x4406180db0116 0x1bc013801f0162 0x284004408b804e))) (q (q (w 0x3aa02ec12b00ba 0x286c1248563016a 0x5e2050c67d0d0a 0x2fc05e821b0072) (w 0x2c609580e9016a 0x202050c5e30141 0x29c044856900ca 0x37c14e822e80cb)) (q (w 0x2843898065018a 0x7fc0c680bd018e 0x18c185812b0c96 0x2c41f8834b0962) (w 0x25428180b88113 0xd2c0448003017e 0x7c1f886810256 0xe01380110116)))) (q (q (q (w 0x19aa044c5630a7d 0x1a14066828d035a 0x192c04480d7021e 0x22633d801103fe) (w 0xf2418080690061 0x17c2cf85ab07ca 0xcfc10b8385071a 0x2a5202fc3f103fa)) (q (w 0x7f402f80c7076a 0xc33d80070112 0x7c01383f10022 0xc4c04a40038116) (w 0xd2c095805d098e 0xc013806e803f 0x17e0cc820a8007 0xe02a80270006))) (q (q (w 0xa013c1230eb5 0x1fc15a40038092 0x2ac00280848093 0x42c00381e70166) (w 0x10b403e40058a5e 0x1e419a84d90f4a 0x27c04b800880ab 0x19ec03b866a80d3)) (q (w 0x1a403a866a80ef 0xcfc2b480770242 0xa422180330062 0xc6001828d014a) (w 0x79c049856b06a5 0x664002803101a6 0xce18781c48063 0x1b9a018c0310a5d))))) (q (q (q (q (w 0xcc36685830ac6 0x1a0400180050cd6 0x1a6002866a8067 0xc127830f0479) (w 0x1cec146810680ef 0xc0f180770caa 0x19ec2b1811080ef 0x1403b80190382)) (q (w 0x1a40f180330062 0xc6340864b0006 0xfc2b7804b02cd 0x1418780030332) (w 0x192c00180690062 0x6c42af8116800b 0x1600286808063 0xce101824b0459))) (q (q (w 0x662002c0050a5d 0x16002803f8026 0xb6a025c0cf040d 0x1dac22e86fb01ba) (w 0x56c08d406988d6 0x1bec1db80ee80ef 0x1aec3b0407988d6 0x1dc30e82af0936)) (q (w 0x66c0f380fe80ef 0x10dc509407d8396 0x1c1cd8107009a 0x66c083404d81b2) (w 0x195403b8581031e 0x5a40808029009a 0x1b142b2807900fa 0x3940a785490a96)))) (q (q (q (w 0xc00380d90032 0x136060810f05b2 0x78c019804b0079 0x1a04335830f14ae) (w 0x16c0e4403380da 0xc01ec67d02d2 0xb642978069009a 0x43c40a854b0aca)) (q (w 0x15942c18033000a 0x15242a585450a4e 0x1340878003102a 0xb64002852f00d2) (w 0x152c2b2803c8067 0xcc33d8019029e 0xb64001804d00d2 0x192c2978005021e))) (q (q (w 0xdaa002c0410332 0x3b2019c303014a 0x3443e6403d80ce 0x165c07b8a210a46) (w 0x23c41e883cd0656 0x12020c393096a 0x8a4461404b85f2 0x7446e89e7013a)) (q (w 0x1a0408c81090736 0xbc02580030032 0x33200cc52f000a 0x1cc05f80330a0a) (w 0x200403a401d814a 0x86400e800905f2 0xbc00280190006 0x98402a40198a5e)))))) (q (q (q (q (q (w 0x2408080f1015a 0x4743d48005023e 0x1a1c002801d023e 0x1e0407e401d89c2) (w 0x176c2f583e501f2 0x102019c3930b6e 0x295c03580530b66 0x1b1c019858d002a)) (q (w 0x18bc01283930016 0x78c33e86850cf6 0xf4277842f0006 0x1434080230cd6) (w 0x14bc00e8019005e 0x16401440058332 0x1601f80048017 0xd200ac0cb0f5d))) (q (q (w 0x186200cc1e3061e 0x102200ec30f0bea 0x14238819305a6 0xce0028044804b) (w 0xd630c824d0c95 0x19ac30c857f0c95 0x4c3408003005e 0x51c3bb40338066)) (q (w 0x7ec023862e807f 0x15c2368685016e 0x297c301803f0d02 0x186432580350192) (w 0x1a02020c003000a 0x1864325803f0086 0xc01980410c36 0x141f7403f8cd6)))) (q (q (q (w 0x63404c88d88083 0x11e087804586d2 0xfe01f803300dd 0xd4064804705bd) (w 0x1430c864b061e 0xfc33580030066 0x1c4c035802a808f 0x276c00e80170aee)) (q (w 0x1864325830f006a 0xfc023867b0c36 0xcc02f866b0006 0x6bc2db80e0802f) (w 0xae06c87ae803b 0xdc07a84330695 0x286c3424033800e 0xaf201ac0bb0bc6))) (q (q (w 0x12c401a824903ee 0xac0ae867d0066 0x4ac071859307da 0x3642778003007a) (w 0x18c0098681085e 0x1401b8471000e 0x5c011864b002e 0x103c0e780fe8057)) (q (w 0xbdc0738039015e 0x20c04883ad0706 0x11404d812b017e 0x40c11080030046) (w 0xdc23680070082 0xce0158005002e 0x1e6c030821b011d 0x7ec05e89d1021a))))) (q (q (q (q (w 0xbfc05f815d0106 0x11401e812b0696 0x1c18583bb0046 0x5c06c8a4d0f5e) (w 0xcc02c83f1000a 0xac00b80370006 0xb0421f83ba8057 0xa2c07d8083140a)) (q (w 0x1409580170046 0x3c2db83e48067 0x186400180050192 0xe341cd80710792) (w 0xbc095867d0066 0x8c32580050052 0x105c3424029802e 0x32400785c707f2))) (q (q (w 0x18640018169000a 0x23433e805d07d6 0xbc01580230256 0x1400b80130d02) (w 0x5c011864b0052 0x180c00689148053 0x3c2db87bd0f8e 0xc340867d13b6)) (q (w 0x186400b867b000a 0x186c01580130c96 0xbc00b80230052 0x34015806e801b) (w 0x6c0028384801b 0x2200bc00d000a 0x9640958223011a 0x44200dc005001a)))) (q (q (q (w 0x241c3434029861e 0xae33581e30c5e 0x1a1c1a284550761 0x92412584df082a) (w 0x78c1c8838f0052 0xc340866b0056 0xe3401586808067 0x6c33d80030066)) (q (w 0xae325802f002e 0x120c27b80310031 0x1534007806b0bb6 0x1054187867d0d0e) (w 0xa4124824b09be 0x10bc001866b03c6 0xbc33d8017000a 0x6c33d80d70036))) (q (q (w 0x661ee80a2802f 0x6445680170d01 0x5e325800d0056 0x98c08a80a90ce9) (w 0x66002800d01aa 0x5e00c8013002d 0x14095808d0059 0x171438083e48033)) (q (w 0x37c51782cf0ec6 0xf2402e800907d6 0xe8417e80710102 0x19f400c838d0d96) (w 0x14095807b011a 0xbc0018017001a 0x78c2b180288057 0x1a0433d80030cd6)))))))) (q (q (q (q (q (w 0x192c00b802f0056 0xb7427986868057 0x76c14685eb099e 0xa4024800f0726) (w 0x158c187867d0d0a 0x35c00280030cd6 0x5c01582990cf6 0x13cc42a4017805e)) (q (w 0x44c1f282ad0b6e 0x5e00b864a8053 0x5c08a80a915a5 0x1c200bc00d000a) (w 0x1ec00c86cb07b6 0xae00680050256 0x25a2014c3930051 0x9400482cd014a))) (q (q (w 0x64c01083bb0616 0xa7a010c471000a 0x960068005042e 0x7f41c283a70645) (w 0x1ba016c005001a 0x2c0014025804a 0xb4037400b804a 0x5c01283f10016)) (q (w 0x962b187ca8017 0x1a0402881e3018a 0xb60ff80050006 0x440ff81e30049) (w 0x19ec001868101ae 0x2c3358011005a 0x96021864b002e 0x192013c0271549)))) (q (q (q (w 0xb6062804f018e 0xc2b1830f0209 0x427f84928063 0x43c0ed841513a2) (w 0x1fcc3e5871512d6 0x158c18786850fb2 0xd2c258830b0006 0xfc400282ff03fe)) (q (w 0xc2c095802d002e 0x5c1f8800505fe 0x401886808003 0x1417f866b03fe) (w 0x9400b800b07e2 0x3c1c9801c8003 0x7fc33e830f0d0a 0x35c00280030022))) (q (q (w 0x5c000867b0cd6 0x6325800b004a 0x1a1a007c30d0ce1 0x3c55280270052) (w 0x400f867b1552 0x9400b83f1000a 0x600b805f0016 0x1405f835d01d1)) (q (w 0x28ba005c001000e 0x2c00480df05ae 0x34001809b0256 0x400380050042) (w 0x40158006801f 0x37c05e4011801e 0x4ac00582ff00ca 0x1418580d9001a))))) (q (q (q (w 0x441f88001000e 0x1cdc0004007801e 0x1c037400b801a 0x18ba008c02f001f) (w 0x238c2a285ab1142 0x19ec325801792d6 0x4c00d86871326 0x4011800d01e6)) (q (w 0x4e001800b000e 0xb3c20e85c70ec5 0x37c01d8a2f021e 0x17400486cb07d6) (w 0x1ec046867d0032 0x34002864b0256 0xc005896b000e 0x401180110026))) (q (q (w 0x32c043867c800b 0x264c4b5801701ae 0x4400080030016 0x19ec00386870c96) (w 0x160008023000a 0x262db854f11c5 0x400681570029 0x1c004892c801b)) (q (w 0x19ec001800b12d6 0x1400680130532 0x3c00080230c96 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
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
  intro h16 h31 h39 h55 h59 h61 h79 h86 h90 h95 h97 h103 h109 h112 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3969 u39 39) u79 79) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u48 := (R (R (R Z4105 u39 39) u103 103) u112 112)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have u84 := (R (R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u86 86) u90 90) u114 114)
  have u20 := (R u84 Z970 84)
  have good : Claims4 f s2569703 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1236,Z2626,Z3903⟩,⟨(R Z377 u16 16),Z1481,(R (R Z2880 u55 55) u64 64),(R (R Z4110 u39 39) u103 103)⟩,⟨Z609,Z1888,Z3221,Z609⟩,⟨Z962,Z2203,Z3613,Z962⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1297 18),(R u84 Z2680 84),Z3936⟩,⟨(R u1 Z426 1),Z1529,Z2946,Z4161⟩,⟨(R u109 Z653 109),(R u98 Z1950 98),Z3325,(R u109 Z653 109)⟩,⟨Z1063,Z2258,Z3719,Z1063⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1390 u95 95) u123 123),Z2739,Z4023⟩,⟨(R (R Z509 u66 66) u90 90),(R (R Z1656 u95 95) u128 128),Z3003,(R (R Z509 u66 66) u90 90)⟩,⟨Z716,Z2067,Z3449,Z716⟩,⟨Z1141,(R (R u109 Z2325 109) u125 125),Z3787,Z1141⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u84 Z1429 84),Z2787,Z4060⟩,⟨Z548,Z1799,(R u63 (R u61 Z3125 61) 63),Z548⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 Z2135 34),Z3536,(R (R Z827 u79 79) u112 112)⟩,⟨Z1190,Z2375,Z3854,Z1190⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1259 u17 17),(R Z2641 u123 123),Z3914⟩,⟨Z393,(R (R Z1497 u95 95) u125 125),Z2897,Z4119⟩,⟨Z615,(R u34 Z1916 34),(R (R Z3225 u125 125) u128 128),Z615⟩,⟨(R u84 (R u82 Z999 82) 84),(R Z2221 u123 123),Z3617,(R u84 (R u82 Z999 82) 84)⟩⟩,⟨⟨Z159,(R u18 Z1306 18),(R u84 Z2691 84),Z3944⟩,⟨(R u65 Z443 65),(R (R Z1547 u86 86) u90 90),(R (R Z2959 u123 123) u125 125),Z4165⟩,⟨(R Z665 u79 79),(R u48 Z2026 48),Z3335,(R Z665 u79 79)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z2270 u112 112),Z3756,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z231 65),Z1394,(R Z2748 u125 125),Z4035⟩,⟨(R u15 Z518 15),(R u98 Z1736 98),Z3071,(R u15 Z518 15)⟩,⟨Z722,(R u109 Z2091 109),Z3463,Z722⟩,⟨(R (R Z1154 u31 31) u55 55),Z2329,Z3800,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z308 15),Z1439,(R (R Z2805 u86 86) u114 114),Z4064⟩,⟨(R Z560 u79 79),(R u34 Z1814 34),(R u63 (R u61 Z3137 61) 63),(R Z560 u79 79)⟩,⟨Z935,(R u98 Z2151 98),Z3543,Z935⟩,⟨Z1197,(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),Z3862,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1277,(R Z2645 u123 123),Z3918⟩,⟨Z403,Z1502,(R Z2910 u128 128),Z4123⟩,⟨(R u15 Z619 15),(R u98 Z1932 98),(R u127 Z3260 127),(R u15 Z619 15)⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u48 Z2228 48),Z3632,(R u84 (R u82 Z1009 82) 84)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1366 u31 31) u59 59),(R u61 Z2705 61),Z3955⟩,⟨(R u65 Z450 65),Z1617,Z2965,(R u65 Z450 65)⟩,⟨Z679,(R Z2034 u39 39),Z3395,Z679⟩,⟨(R u18 Z1083 18),(R u109 Z2306 109),Z3761,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1404,Z2753,Z4046⟩,⟨(R u15 Z525 15),(R (R Z1769 u33 33) u39 39),(R (R Z3096 u59 59) u64 64),(R u15 Z525 15)⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u109 Z2103 109),Z3488,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨(R Z1176 u95 95),(R u48 Z2344 48),Z3826,(R Z1176 u95 95)⟩⟩,⟨⟨Z332,(R u61 Z1456 61),(R u127 Z2843 127),Z4074⟩,⟨Z565,(R u98 Z1828 98),(R u61 Z3183 61),Z565⟩,⟨(R u84 Z948 84),(R u98 Z2160 98),Z3572,(R u84 Z948 84)⟩,⟨(R u84 Z1215 84),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3870,(R u84 Z1215 84)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1286 u81 81) u90 90),Z2655,(R (R Z3928 u39 39) u103 103)⟩,⟨(R u1 Z417 1),Z1513,(R u61 Z2918 61),Z4156⟩,⟨(R u15 Z632 15),(R u98 Z1942 98),Z3319,(R u15 Z632 15)⟩,⟨(R u84 Z1021 84),(R u48 Z2242 48),Z3642,(R u84 Z1021 84)⟩⟩,⟨⟨Z194,Z1375,Z2732,Z3960⟩,⟨Z472,(R (R (R Z1631 u16 16) u31 31) u64 64),(R Z2990 u50 50),Z472⟩,⟨Z701,(R (R Z2059 u103 103) u112 112),Z3434,Z701⟩,⟨(R u18 Z1094 18),(R u109 Z2313 109),Z3765,(R u18 Z1094 18)⟩⟩,⟨⟨Z277,(R u84 Z1425 84),(R Z2776 u50 50),Z4050⟩,⟨Z541,(R (R Z1793 u97 97) u103 103),(R (R Z3119 u123 123) u128 128),Z541⟩,⟨Z817,(R u34 Z2122 34),Z3495,Z817⟩,⟨(R Z1181 u95 95),(R u109 Z2362 109),Z3831,(R Z1181 u95 95)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u61 Z1467 61),Z2859,Z4078⟩,⟨Z596,(R u98 Z1840 98),(R u61 Z3187 61),Z596⟩,⟨(R u84 Z952 84),(R (R Z2193 u47 47) u59 59),Z3579,(R u84 Z952 84)⟩,⟨(R u84 Z1226 84),(R (R Z2616 u55 55) u59 59),Z3881,(R u84 Z1226 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1239,Z2632,(R (R Z3906 u39 39) u103 103)⟩,⟨(R Z378 u16 16),Z1490,(R (R Z2881 u55 55) u64 64),(R (R Z4111 u39 39) u103 103)⟩,⟨Z610,(R u109 Z1898 109),Z3222,Z610⟩,⟨Z963,Z2205,Z3614,Z963⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1299 18),Z2681,Z3937⟩,⟨(R u65 Z434 65),Z1530,Z2947,Z4162⟩,⟨(R u109 Z654 109),Z1955,Z3327,(R u109 Z654 109)⟩,⟨Z1064,Z2259,Z3722,Z1064⟩⟩,⟨⟨(R u65 Z225 65),(R Z1391 u123 123),Z2742,Z4030⟩,⟨(R (R Z510 u66 66) u90 90),(R (R Z1657 u95 95) u128 128),(R (R Z3015 u90 90) u114 114),(R (R Z510 u66 66) u90 90)⟩,⟨Z719,Z2068,Z3452,Z719⟩,⟨(R Z1150 u31 31),(R (R u109 Z2326 109) u125 125),Z3789,(R Z1150 u31 31)⟩⟩,⟨⟨Z300,Z1430,Z2793,Z4061⟩,⟨Z554,(R u34 Z1800 34),(R u63 (R u61 Z3126 61) 63),Z554⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),(R u34 Z2137 34),Z3539,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50)⟩,⟨Z1191,(R u127 (R u109 Z2420 109) 127),Z3858,Z1191⟩⟩⟩,⟨⟨⟨Z88,(R Z1260 u17 17),(R Z2642 u123 123),Z3915⟩,⟨Z400,(R (R Z1499 u95 95) u125 125),(R Z2906 u128 128),Z4120⟩,⟨Z616,(R u34 Z1917 34),(R (R Z3226 u125 125) u128 128),Z616⟩,⟨(R u84 (R u82 Z1000 82) 84),(R Z2222 u123 123),Z3618,(R u84 (R u82 Z1000 82) 84)⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),Z1341,(R u84 Z2692 84),Z3945⟩,⟨(R u65 Z446 65),(R (R Z1551 u86 86) u90 90),(R (R Z2960 u123 123) u125 125),Z4166⟩,⟨Z671,(R u48 Z2028 48),Z3337,Z671⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z2271 u112 112),Z3758,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z232 65),Z1395,(R Z2750 u125 125),(R (R Z4038 u39 39) u103 103)⟩,⟨(R u15 Z519 15),(R u98 Z1739 98),(R (R Z3092 u59 59) u64 64),(R u15 Z519 15)⟩,⟨(R u15 Z735 15),Z2093,Z3464,(R u15 Z735 15)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u48 Z2341 48),Z3813,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z314 15),(R u84 Z1440 84),(R u127 Z2834 127),(R (R Z4067 u39 39) u103 103)⟩,⟨(R Z561 u79 79),(R u34 Z1815 34),(R u63 (R u61 Z3139 61) 63),(R Z561 u79 79)⟩,⟨Z936,(R u98 Z2154 98),Z3559,Z936⟩,⟨Z1202,Z2488,Z3864,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1280,(R Z2646 u123 123),Z3923⟩,⟨Z404,Z1503,(R Z2911 u128 128),Z4153⟩,⟨(R u15 Z620 15),(R u98 Z1936 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u15 Z620 15)⟩,⟨(R u84 (R u82 Z1010 82) 84),(R u48 Z2229 48),Z3635,(R u84 (R u82 Z1010 82) 84)⟩⟩,⟨⟨Z185,(R (R Z1367 u31 31) u59 59),Z2727,Z3956⟩,⟨(R u65 Z452 65),(R (R Z1628 u31 31) u64 64),Z2966,(R u65 Z452 65)⟩,⟨Z681,Z2053,Z3397,Z681⟩,⟨(R u18 Z1087 18),(R u109 Z2307 109),Z3762,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1407,Z2755,Z4047⟩,⟨(R u15 Z529 15),Z1780,Z3111,(R u15 Z529 15)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2106,Z3489,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R Z1177 u95 95),(R u48 Z2345 48),Z3828,(R Z1177 u95 95)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u61 Z1457 61),(R u127 Z2847 127),Z4075⟩,⟨(R Z588 u16 16),(R u98 Z1836 98),(R u61 Z3184 61),(R Z588 u16 16)⟩,⟨(R u84 Z949 84),(R u98 Z2161 98),Z3575,(R u84 Z949 84)⟩,⟨Z1217,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3873,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1290 18),(R (R Z2673 u20 20) u50 50),Z3929⟩,⟨(R u1 Z421 1),Z1514,(R u61 Z2919 61),Z4158⟩,⟨(R Z643 u45 45),(R u98 Z1943 98),Z3321,(R Z643 u45 45)⟩,⟨Z1023,Z2252,Z3691,Z1023⟩⟩,⟨⟨(R u1 Z205 1),Z1381,Z2733,Z4017⟩,⟨(R Z484 u2 2),Z1646,Z2992,(R Z484 u2 2)⟩,⟨Z703,(R (R Z2061 u103 103) u112 112),Z3437,Z703⟩,⟨Z1129,(R u109 Z2315 109),Z3771,Z1129⟩⟩,⟨⟨Z282,Z1426,(R Z2778 u50 50),(R (R Z4053 u39 39) u103 103)⟩,⟨Z542,(R (R Z1794 u97 97) u103 103),(R (R Z3120 u123 123) u128 128),Z542⟩,⟨Z820,(R u34 Z2126 34),Z3496,Z820⟩,⟨Z1182,(R u109 Z2363 109),Z3832,Z1182⟩⟩,⟨⟨Z353,(R Z1468 u31 31),Z2872,(R (R Z4103 u39 39) u103 103)⟩,⟨Z598,Z1850,Z3196,Z598⟩,⟨(R u84 Z953 84),(R (R Z2195 u47 47) u59 59),Z3582,(R u84 Z953 84)⟩,⟨(R u84 Z1227 84),(R (R Z2619 u55 55) u59 59),Z3895,(R u84 Z1227 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1247,Z2633,Z3912⟩,⟨Z384,(R (R Z1495 u95 95) u125 125),(R (R Z2883 u55 55) u64 64),(R (R Z4112 u39 39) u103 103)⟩,⟨Z612,(R (R Z1901 u97 97) u103 103),Z3223,Z612⟩,⟨(R u84 (R u82 Z997 82) 84),(R Z2217 u123 123),Z3615,(R u84 (R u82 Z997 82) 84)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1303 18),(R u84 Z2682 84),Z3938⟩,⟨(R u65 Z437 65),Z1536,Z2948,Z4163⟩,⟨(R u109 Z663 109),Z2011,Z3328,(R u109 Z663 109)⟩,⟨Z1065,Z2265,Z3724,Z1065⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1392 u95 95) u123 123),Z2745,Z4032⟩,⟨Z512,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3016 u90 90) u114 114),Z512⟩,⟨Z720,Z2080,Z3460,Z720⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R u109 Z2327 109) u125 125),Z3791,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z302 15),(R u84 Z1437 84),(R (R Z2802 u86 86) u114 114),Z4062⟩,⟨Z558,(R u34 Z1802 34),(R u63 (R u61 Z3128 61) 63),Z558⟩,⟨Z917,(R u98 Z2145 98),Z3540,Z917⟩,⟨Z1192,(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z3860,Z1192⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1273,Z2643,Z3916⟩,⟨Z401,Z1500,(R Z2907 u128 128),Z4121⟩,⟨Z617,(R u34 Z1918 34),(R (R Z3227 u125 125) u128 128),Z617⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2223,Z3619,(R u84 (R u82 Z1007 82) 84)⟩⟩,⟨⟨Z172,(R (R Z1363 u31 31) u59 59),(R u84 Z2693 84),Z3946⟩,⟨(R u65 Z447 65),(R (R Z1552 u86 86) u90 90),(R (R Z2961 u123 123) u125 125),Z4167⟩,⟨Z677,(R u48 Z2029 48),Z3339,Z677⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z2275 u112 112),Z3759,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z233 65),Z1400,(R Z2751 u125 125),Z4039⟩,⟨Z522,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3093 u59 59) u64 64),Z522⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u109 Z2096 109),Z3465,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨Z1168,(R u48 Z2342 48),Z3816,Z1168⟩⟩,⟨⟨(R u15 Z317 15),Z1447,(R u127 Z2837 127),Z4068⟩,⟨(R Z563 u79 79),(R u98 Z1826 98),(R u61 (R Z3149 u45 45) 61),(R Z563 u79 79)⟩,⟨(R (R Z938 u17 17) u20 20),(R u98 Z2157 98),Z3560,(R (R Z938 u17 17) u20 20)⟩,⟨(R u84 Z1213 84),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3866,(R u84 Z1213 84)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1282 u81 81) u90 90),Z2647,Z3924⟩,⟨(R u1 Z411 1),Z1504,Z2912,Z4154⟩,⟨(R u15 Z621 15),(R u98 Z1937 98),Z3317,(R u15 Z621 15)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R u48 Z2230 48),Z3639,(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨(R u84 Z187 84),Z1369,Z2729,Z3957⟩,⟨Z455,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2978,Z455⟩,⟨(R Z695 u16 16),Z2056,Z3412,(R Z695 u16 16)⟩,⟨(R u18 Z1089 18),(R u109 Z2309 109),Z3763,(R u18 Z1089 18)⟩⟩,⟨⟨Z244,Z1413,Z2767,Z4048⟩,⟨(R u15 Z530 15),Z1781,Z3117,(R u15 Z530 15)⟩,⟨Z814,(R u109 Z2109 109),Z3491,Z814⟩,⟨(R Z1179 u95 95),(R Z2354 u45 45),Z3829,(R Z1179 u95 95)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u61 Z1465 61),(R u127 Z2850 127),Z4076⟩,⟨(R Z590 u16 16),(R u98 Z1837 98),(R u61 Z3185 61),(R Z590 u16 16)⟩,⟨(R u84 Z950 84),Z2170,Z3577,(R u84 Z950 84)⟩,⟨Z1218,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3874,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u18 Z1293 18),Z2678,Z3934⟩,⟨(R u1 Z423 1),Z1515,Z2922,Z4159⟩,⟨(R u109 Z651 109),(R u98 Z1944 98),Z3323,(R u109 Z651 109)⟩,⟨Z1025,Z2253,Z3706,Z1025⟩⟩,⟨⟨(R u1 Z206 1),(R Z1388 u95 95),Z2736,Z4019⟩,⟨Z486,(R (R Z1654 u95 95) u128 128),Z2994,Z486⟩,⟨Z705,(R (R Z2062 u103 103) u112 112),Z3439,Z705⟩,⟨Z1130,(R u109 Z2317 109),Z3774,Z1130⟩⟩,⟨⟨Z288,Z1427,Z2781,Z4054⟩,⟨Z546,(R (R Z1795 u97 97) u103 103),(R Z3121 u123 123),Z546⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z2131 34),Z3500,(R (R Z825 u79 79) u112 112)⟩,⟨Z1184,(R u109 Z2364 109),Z3848,Z1184⟩⟩,⟨⟨Z363,Z1478,Z2875,(R (R Z4108 u39 39) u103 103)⟩,⟨Z600,(R u109 Z1886 109),(R Z3203 u64 64),Z600⟩,⟨Z960,(R (R Z2196 u47 47) u59 59),Z3589,Z960⟩,⟨(R Z1232 u86 86),(R (R Z2620 u55 55) u59 59),Z3900,(R Z1232 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1251,Z2639,Z3913⟩,⟨Z388,(R (R Z1496 u95 95) u125 125),(R (R Z2884 u55 55) u64 64),(R (R Z4113 u39 39) u103 103)⟩,⟨Z614,Z1905,(R (R Z3224 u125 125) u128 128),Z614⟩,⟨(R u84 (R u82 Z998 82) 84),(R Z2219 u123 123),Z3616,(R u84 (R u82 Z998 82) 84)⟩⟩,⟨⟨Z139,(R u18 Z1305 18),Z2690,Z3939⟩,⟨(R u65 Z440 65),Z1542,Z2958,Z4164⟩,⟨(R u109 Z664 109),(R u48 Z2025 48),Z3333,(R u109 Z664 109)⟩,⟨Z1069,Z2269,Z3745,Z1069⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1393 u95 95) u123 123),(R Z2747 u125 125),Z4034⟩,⟨(R u15 Z513 15),(R u98 Z1735 98),(R (R Z3017 u90 90) u114 114),(R u15 Z513 15)⟩,⟨Z721,(R (R Z2089 u33 33) u45 45),Z3462,Z721⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R u109 Z2328 109) u125 125),Z3792,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z305 15),(R u84 Z1438 84),(R (R Z2804 u86 86) u114 114),Z4063⟩,⟨(R Z559 u79 79),(R u34 Z1812 34),(R u63 (R u61 Z3135 61) 63),(R Z559 u79 79)⟩,⟨Z934,(R u98 Z2148 98),Z3542,Z934⟩,⟨Z1196,(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z3861,Z1196⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1274,(R Z2644 u123 123),Z3917⟩,⟨Z402,Z1501,(R Z2909 u128 128),Z4122⟩,⟨Z618,(R u34 Z1923 34),(R Z3228 u125 125),Z618⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u48 Z2224 48),Z3620,(R u84 (R u82 Z1008 82) 84)⟩⟩,⟨⟨Z174,(R (R Z1364 u31 31) u59 59),Z2700,(R (R Z3949 u39 39) u103 103)⟩,⟨(R u65 Z449 65),Z1606,(R (R Z2964 u123 123) u125 125),(R u65 Z449 65)⟩,⟨Z678,(R u48 Z2031 48),Z3352,Z678⟩,⟨(R u18 Z1081 18),(R u109 Z2303 109),Z3760,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1401,(R Z2752 u125 125),Z4045⟩,⟨(R u15 Z524 15),Z1746,(R (R Z3094 u59 59) u64 64),(R u15 Z524 15)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u109 Z2102 109),Z3467,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨Z1171,(R u48 Z2343 48),Z3823,Z1171⟩⟩,⟨⟨Z329,(R u61 Z1454 61),(R u127 Z2841 127),Z4073⟩,⟨(R Z564 u79 79),(R u98 Z1827 98),Z3177,(R Z564 u79 79)⟩,⟨(R (R Z940 u17 17) u20 20),(R u98 Z2158 98),Z3561,(R (R Z940 u17 17) u20 20)⟩,⟨(R u84 Z1214 84),Z2525,Z3868,(R u84 Z1214 84)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1285 u81 81) u90 90),Z2652,Z3925⟩,⟨(R u1 Z414 1),Z1512,(R u61 Z2917 61),Z4155⟩,⟨(R u15 Z630 15),(R u98 Z1938 98),Z3318,(R u15 Z630 15)⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2233,Z3641,(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨(R Z189 u66 66),Z1370,Z2730,Z3959⟩,⟨Z471,(R (R (R Z1630 u16 16) u31 31) u64 64),(R Z2989 u50 50),Z471⟩,⟨Z700,(R (R Z2058 u103 103) u112 112),Z3432,Z700⟩,⟨(R u18 Z1093 18),(R u109 Z2311 109),Z3764,(R u18 Z1093 18)⟩⟩,⟨⟨Z275,(R Z1418 u20 20),Z2768,Z4049⟩,⟨(R u15 Z531 15),Z1792,(R (R Z3118 u123 123) u128 128),(R u15 Z531 15)⟩,⟨Z815,(R Z2114 u97 97),Z3493,Z815⟩,⟨(R Z1180 u95 95),(R u109 Z2361 109),Z3830,(R Z1180 u95 95)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R u61 Z1466 61),(R Z2855 u103 103),Z4077⟩,⟨Z595,(R u98 Z1839 98),(R u61 Z3186 61),Z595⟩,⟨(R u84 Z951 84),(R (R Z2191 u47 47) u59 59),Z3578,(R u84 Z951 84)⟩,⟨(R u84 Z1225 84),Z2594,Z3875,(R u84 Z1225 84)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u18 Z1296 18),Z2679,Z3935⟩,⟨(R u1 Z424 1),Z1516,(R u61 Z2931 61),Z4160⟩,⟨Z652,(R u98 Z1948 98),Z3324,Z652⟩,⟨(R Z1048 u17 17),Z2257,Z3716,(R Z1048 u17 17)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1389 u95 95) u123 123),Z2738,(R (R Z4022 u39 39) u103 103)⟩,⟨Z498,(R (R Z1655 u95 95) u128 128),Z2997,Z498⟩,⟨Z713,Z2064,Z3445,Z713⟩,⟨Z1135,(R (R u109 Z2323 109) u125 125),Z3784,Z1135⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u84 Z1428 84),Z2782,Z4059⟩,⟨Z547,(R (R Z1798 u97 97) u103 103),(R (R Z3122 u123 123) u128 128),Z547⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z2134 34),Z3517,(R (R Z826 u79 79) u112 112)⟩,⟨Z1186,(R u109 Z2365 109),Z3849,Z1186⟩⟩,⟨⟨(R Z374 u16 16),Z1479,Z2878,(R (R Z4109 u39 39) u103 103)⟩,⟨Z604,(R u109 Z1887 109),Z3220,Z604⟩,⟨Z961,Z2200,Z3591,Z961⟩,⟨Z1235,Z2621,Z3901,Z1235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
