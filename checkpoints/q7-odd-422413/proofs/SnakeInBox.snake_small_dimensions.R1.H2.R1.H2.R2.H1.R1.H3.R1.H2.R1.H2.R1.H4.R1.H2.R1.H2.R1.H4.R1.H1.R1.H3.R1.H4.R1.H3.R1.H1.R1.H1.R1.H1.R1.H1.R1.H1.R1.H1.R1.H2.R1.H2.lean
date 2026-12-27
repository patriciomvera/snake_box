import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1950159 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 172627352576050) (lf 1630362445917470794) (lf 3473791)) (node (lf 972861642219094152) (lf 7047094345) (lf 68727597867123) (lf 117659958689846)) (node (lf 3825606697) (lf 14497276054) (lf 3285391) (lf 128657893703776)) (node (lf 132503030833297) (lf 6510338139) (lf 3342663) (lf 132503030833297))) (node (node (lf 647185) (lf 68723570860061) (lf 139104396091627) (lf 131951059927056)) (node (lf 12483526811) (lf 12322848423588720623686) (lf 66528305946681) (lf 128655343566906)) (node (lf 1417261) (lf 66526426767385) (lf 3408159) (lf 138554572243056)) (node (lf 11289920815357093109778) (lf 1843297) (lf 3318163) (lf 11289920815357093109778))) (node (node (lf 5570224147) (lf 106115557138589) (lf 16040714415) (lf 133051108442136)) (node (lf 106113677893785) (lf 53331750363153) (lf 16846315755) (lf 1835104)) (node (lf 166029477404710) (lf 137453853442267) (lf 3244337) (lf 166029477404710)) (node (lf 12685058227) (lf 1013430876934635680) (lf 3539307) (lf 12685058227))) (node (node (lf 5838659591) (lf 106115557105825) (lf 1085498367919390896) (lf 138548935098396)) (node (lf 1368103) (lf 5973385299) (lf 139104664395965) (lf 119861129461846)) (node (lf 35737416572945) (lf 53332555767837) (lf 3473723) (lf 35737416572945)) (node (lf 35737953558581) (lf 66528037642343) (lf 3375481) (lf 35737953558581)))) (node (node (node (lf 92919001391241) (lf 12685107379) (lf 16040960235) (lf 85771570872336)) (node (lf 1946378259) (lf 58829979607051) (lf 13724918087124272185396) (lf 128655075131446)) (node (lf 15637749927) (lf 53332287348821) (lf 3449251) (lf 138553498501216)) (node (lf 132504104607889) (lf 6376087639) (lf 3342675) (lf 132504104607889))) (node (node (lf 385031) (lf 68723570810909) (lf 131957302050988) (lf 85772107743256)) (node (lf 51131384569883) (lf 130856783577295) (lf 1693419988130136120) (lf 138550948364346)) (node (lf 7315365933) (lf 136903762043033) (lf 3178789) (lf 7315365933)) (node (lf 133603213631667) (lf 1585320401457348688) (lf 3490145) (lf 133603213631667))) (node (node (lf 1220629) (lf 139101174472861) (lf 62129722695729) (lf 102265050841116)) (node (lf 106113677861009) (lf 123709085573265) (lf 16846250171) (lf 1982578)) (node (lf 130853696299174) (lf 137453719216282) (lf 3359031) (lf 130853696299174)) (node (lf 16443220149) (lf 1612345848116297798) (lf 3285391) (lf 16443220149))) (node (node (lf 12215058583) (lf 106115489988768) (lf 63228563054643) (lf 117659421818926)) (node (lf 56628540203047) (lf 7852499029) (lf 1139548160517701820) (lf 131955757547606)) (node (lf 91880723694654925561987088) (lf 68725718556701) (lf 3350935) (lf 91880723694654925561987088)) (node (lf 66524816023607) (lf 66528037642313) (lf 3539321) (lf 66524816023607)))) (node (node (node (lf 221195) (lf 16845856947) (lf 68727060930667) (lf 105562780467216)) (node (lf 50031738724379) (lf 6241787981) (lf 139104664576181) (lf 138550679928886)) (node (lf 15772016813) (lf 48934106505241) (lf 3383707) (lf 136354877866086)) (node (lf 32439284441139) (lf 778319) (lf 3490135) (lf 32439284441139))) (node (node (lf 114910844690577) (lf 106115557187757) (lf 16175194343) (lf 1245208)) (node (lf 121506572230805) (lf 53331750412365) (lf 16712106216) (lf 123158187999296)) (node (lf 1941677) (lf 136354476007576) (lf 3309861) (lf 1941677)) (node (lf 1482805) (lf 123710025212113) (lf 3359079) (lf 1482805))) (node (node (lf 12080873621) (lf 9298023808194401697964) (lf 1657386792527921200) (lf 117658213859356)) (node (lf 1008911880453062808) (lf 50033618231379) (lf 1711436585663037532) (lf 119860592590926)) (node (lf 35737416622121) (lf 53332555817037) (lf 3522871) (lf 35737416622121)) (node (lf 1396146674501828630) (lf 131407277777063) (lf 3457393) (lf 1396146674501828630))) (node (node (lf 48929945346069) (lf 56630151028807) (lf 1666395090623021106) (lf 131953073193006)) (node (lf 127005338443943) (lf 48934106488855) (lf 2056415) (lf 123159932829786)) (node (lf 106114751783081) (lf 139103053766813) (lf 3522881) (lf 106114751783081)) (node (lf 66524816023593) (lf 136905372803303) (lf 3391869) (lf 66524816023593)))) (node (node (node (lf 11544002701) (lf 35738222026797) (lf 68726792478765) (lf 119856431841296)) (node (lf 6107127819) (lf 5436465227) (lf 138554908754100) (lf 117660227125306)) (node (lf 128655344124076) (lf 66526426865689) (lf 3391773) (lf 136355146301546)) (node (lf 63225878470707) (lf 14967070935) (lf 3440987) (lf 63225878470707))) (node (node (lf 936845490254913676) (lf 139100906021045) (lf 16040943823) (lf 123155503644696)) (node (lf 8117414155484147122316) (lf 62127843434513) (lf 16980599027) (lf 138551351017536)) (node (lf 15906349229) (lf 12765570287955625000986) (lf 3408175) (lf 15906349229)) (node (lf 4094107701) (lf 1013431976714764496) (lf 3211625) (lf 4094107701))) (node (node (lf 47832447000599) (lf 35738222010417) (lf 132507057856721) (lf 128653330300956)) (node (lf 1417385) (lf 63227757748243) (lf 139105067245757) (lf 131955220676686)) (node (lf 62125695688721) (lf 68725718605901) (lf 3309881) (lf 62125695688721)) (node (lf 100617260679318) (lf 15571148966) (lf 3391859) (lf 100617260679318))) (node (node (lf 119307817394327) (lf 12027664488512367419398) (lf 137455330025650) (lf 102266795671606)) (node (lf 126455515512999) (lf 12617996332616565440534) (lf 3187075) (lf 133055537627226)) (node (lf 132504104607919) (lf 1135030266232520860) (lf 3227973) (lf 132504104607919)) (node (lf 94300641405253634983526424) (lf 131957033582760) (lf 3359103) (lf 94300641405253634983526424))))) (node (node (node (node (lf 188423) (lf 1414163272303001626) (lf 199018853261410) (lf 3506559)) (node (lf 972865490711134344) (lf 50033081294923) (lf 66528306159701) (lf 119858981978166)) (node (lf 7046832169) (lf 122060287959190) (lf 3293443) (lf 131956428636256)) (node (lf 106114751733905) (lf 6510338135) (lf 3244363) (lf 106114751733905))) (node (node (lf 5301985297) (lf 68723839311925) (lf 132507057873069) (lf 133050571571216)) (node (lf 14631010459) (lf 130856783577295) (lf 66527500640313) (lf 131953878499386)) (node (lf 4094042157) (lf 103972048106303450790821912) (lf 3440927) (lf 136355683172466)) (node (lf 102816619602099) (lf 53332555800657) (lf 3375457) (lf 102816619602099))) (node (node (lf 3422773267) (lf 139101174472885) (lf 8855513644349823500462) (lf 136349643374616)) (node (lf 123705863938201) (lf 62127843385361) (lf 16846315739) (lf 1884262)) (node (lf 11879702695) (lf 122060556427418) (lf 3162419) (lf 11879702695)) (node (lf 12148170901) (lf 63229100089443) (lf 3178861) (lf 12148170901))) (node (node (lf 5838921751) (lf 106115489988768) (lf 1085498367650955440) (lf 100067235512366)) (node (lf 30239724216359) (lf 6241820755) (lf 1139548161054703836) (lf 123159664394326)) (node (lf 62126769446953) (lf 68725987057741) (lf 3506491) (lf 62126769446953)) (node (lf 66524279136309) (lf 62129454243913) (lf 3408249) (lf 66524279136309)))) (node (node (node (lf 11275468937) (lf 138001394393267) (lf 16846266603) (lf 95667175669776)) (node (lf 1946378251) (lf 12175256455500821782538) (lf 13724936101522781667380) (lf 131953610063926)) (node (lf 11879653513) (lf 53332287348809) (lf 3482023) (lf 128658296356966)) (node (lf 8855301943827497320616) (lf 6376087631) (lf 3359063) (lf 8855301943827497320616))) (node (node (lf 647175) (lf 68723570745373) (lf 138554371817644) (lf 100065759117336)) (node (lf 10478164998020038606868) (lf 130856783577295) (lf 1693419987324829752) (lf 1572928)) (node (lf 1450157) (lf 136904298930329) (lf 3195173) (lf 1450157)) (node (lf 102266796671155) (lf 1585320401457315920) (lf 3514795) (lf 102266796671155))) (node (node (lf 99516339658901) (lf 139100905971869) (lf 62129722499121) (lf 105563585773596)) (node (lf 123708011454617) (lf 132505178595473) (lf 16846119099) (lf 2031736)) (node (lf 1450033) (lf 137453853434010) (lf 3408183) (lf 1450033)) (node (lf 1098981675319574676) (lf 1612345848116297766) (lf 3375473) (lf 1098981675319574676))) (node (node (lf 14362542231) (lf 12953452704) (lf 1666395641519816786) (lf 123156980039726)) (node (lf 56628003266567) (lf 7852433429) (lf 1139544861982818492) (lf 133055269191766)) (node (lf 106114751783085) (lf 105181121517887267174711324) (lf 3375425) (lf 106114751783085)) (node (lf 66524279136281) (lf 66528037642281) (lf 3187075) (lf 66524279136281)))) (node (node (node (lf 614411) (lf 1126003273486450842) (lf 62129722712141) (lf 1179664)) (node (lf 3959644179) (lf 7315529805) (lf 139104933028021) (lf 105565599039546)) (node (lf 15772115117) (lf 66526426882073) (lf 3211543) (lf 138553901154406)) (node (lf 63225878454323) (lf 15101321435) (lf 3211609) (lf 63225878454323))) (node (node (lf 792721505079361672) (lf 106115557187741) (lf 16175194319) (lf 113259898847256)) (node (lf 121508719763613) (lf 53331750412361) (lf 16712106200) (lf 131954281152576)) (node (lf 12685025453) (lf 1794139) (lf 3326245) (lf 12685025453)) (node (lf 3825639475) (lf 123710025212065) (lf 3424615) (lf 3825639475))) (node (node (lf 1237015) (lf 9298010295745849426076) (lf 1657386792527724592) (lf 119857237147676)) (node (lf 1008911880453062800) (lf 63227623530515) (lf 1711436585663037500) (lf 123159127523406)) (node (lf 62125695688745) (lf 68725987057755) (lf 3178809) (lf 62125695688745)) (node (lf 1396146674501730326) (lf 15973810407) (lf 3482023) (lf 1396146674501730326))) (node (node (lf 48932092846103) (lf 56630687899719) (lf 138005152948403) (lf 133052584837166)) (node (lf 127005875314855) (lf 12617996333166656897094) (lf 1958111) (lf 126458467762266)) (node (lf 97318524493969) (lf 139103322218653) (lf 3547567) (lf 97318524493969)) (node (lf 66524816023577) (lf 132506789404841) (lf 3416479) (lf 66524816023577)))) (node (node (node (lf 139275) (lf 35738222026781) (lf 68727060930637) (lf 123154966773776)) (node (lf 6107389979) (lf 5436465223) (lf 138555110105268) (lf 119859250413626)) (node (lf 15704899756) (lf 66526963769417) (lf 3490077) (lf 138554169589866)) (node (lf 63225878437907) (lf 14967070927) (lf 3490139) (lf 63225878437907))) (node (node (lf 936845490254913672) (lf 103916399599773) (lf 16040943791) (lf 126454038577176)) (node (lf 221207) (lf 62128917192781) (lf 16980599019) (lf 1687630)) (node (lf 15906218125) (lf 12765570287955624935450) (lf 3457327) (lf 15906218125)) (node (lf 3825639445) (lf 1013431976714764448) (lf 3359083) (lf 3825639445))) (node (node (lf 3691175955) (lf 175926223011896) (lf 132507057856689) (lf 131951865233436)) (node (lf 1482921) (lf 63228026183699) (lf 139105067180221) (lf 133054732320846)) (node (lf 35737416605713) (lf 51133398229021) (lf 3359035) (lf 35737416605713)) (node (lf 12282380454) (lf 130857454854310) (lf 3424627) (lf 12282380454))) (node (node (lf 119307817394325) (lf 5436416071) (lf 16376553650) (lf 105565330604086)) (node (lf 126456052383911) (lf 122610110881943) (lf 3195139) (lf 136354072559706)) (node (lf 132503030849681) (lf 138553297944732) (lf 3293509) (lf 132503030849681)) (node (lf 94300641436780481642561560) (lf 136355080093864) (lf 3383707) (lf 94300641436780481642561560))))) (node (node (node (node (lf 319495) (lf 172627352576026) (lf 199018853261386) (lf 3539327)) (node (lf 972865490711117960) (lf 58829979639883) (lf 68727597867093) (lf 123157516910646)) (node (lf 11879653543) (lf 14899929238) (lf 3326211) (lf 133055940280416)) (node (lf 132504104607913) (lf 6510338127) (lf 3490127) (lf 132504104607913))) (node (node (lf 385035) (lf 68723839311917) (lf 139104127639725) (lf 136349106503696)) (node (lf 14631256219) (lf 14899871951) (lf 1693419988130267224) (lf 133053390143546)) (node (lf 3288702989) (lf 136904298930391) (lf 3490079) (lf 138554706460786)) (node (lf 133602945179827) (lf 12986944728738600517712) (lf 3408225) (lf 133602945179827))) (node (node (lf 5570256915) (lf 106115557073053) (lf 1974385) (lf 138548666662936)) (node (lf 106113677893777) (lf 62128917192721) (lf 16846315707) (lf 1917034)) (node (lf 16040468655) (lf 1126021967399051418) (lf 3277107) (lf 16040468655)) (node (lf 16443154611) (lf 194621209362531) (lf 3244397) (lf 16443154611))) (node (node (lf 84023517546404981246148614) (lf 12953551024) (lf 1990771) (lf 105564793733166)) (node (lf 56628003282983) (lf 7852466261) (lf 1139548161054703804) (lf 126458199326806)) (node (lf 62125695639569) (lf 53332555702301) (lf 3522875) (lf 62125695639569)) (node (lf 35737953558569) (lf 66527500755017) (lf 3424633) (lf 35737953558569)))) (node (node (node (lf 11275534473) (lf 12685107355) (lf 137454927315179) (lf 100065222246416)) (node (lf 3959660571) (lf 5436448843) (lf 139104933028083) (lf 133053121708086)) (node (lf 15637815465) (lf 66526963769431) (lf 3514795) (lf 131956831289446)) (node (lf 8855234388183685070992) (lf 778331) (lf 3408215) (lf 8855234388183685070992))) (node (node (lf 647215) (lf 95509714816837451367415836) (lf 138554573168812) (lf 102264782405656)) (node (lf 10478164998020038606860) (lf 15973728463) (lf 136905641238745) (lf 113262583201856)) (node (lf 1548461) (lf 123159866687640) (lf 3227941) (lf 1548461)) (node (lf 133053122248883) (lf 1585320401323098192) (lf 3539297) (lf 133053122248883))) (node (node (lf 10470228117) (lf 139100905906333) (lf 62129454063665) (lf 1277980)) (node (lf 123708011454609) (lf 132506252353681) (lf 2072701) (lf 2064508)) (node (lf 35737416622125) (lf 1810525) (lf 3424567) (lf 35737416622125)) (node (lf 1499191) (lf 1612345848116068390) (lf 3408241) (lf 1499191))) (node (node (lf 14362787991) (lf 178126521466952) (lf 1666395641519816754) (lf 126455514972206)) (node (lf 10847144912192706764806) (lf 1761367) (lf 3129438) (lf 136353804124246)) (node (lf 97318524526737) (lf 139103322218715) (lf 3440961) (lf 97318524526737)) (node (lf 66524816023605) (lf 13282160193960348811304) (lf 3219847) (lf 66524816023605)))) (node (node (node (lf 95118293082253) (lf 1548349) (lf 62129722712109) (lf 113259361976336)) (node (lf 6107127827) (lf 5436448781) (lf 138555110105330) (lf 1523770)) (node (lf 15772115119) (lf 66526963769429) (lf 3244315) (lf 131957099724906)) (node (lf 63225475784723) (lf 15101321431) (lf 3359067) (lf 63225475784723))) (node (node (lf 936836693155217544) (lf 139101174472891) (lf 16175194287) (lf 117657945423896)) (node (lf 8117288054694580748428) (lf 62128917192783) (lf 16712007896) (lf 133053792796736)) (node (lf 15906250925) (lf 51133398278171) (lf 3162407) (lf 15906250925)) (node (lf 4094074931) (lf 123709890961569) (lf 3457383) (lf 4094074931))) (node (node (lf 3691192343) (lf 9298023808193998979228) (lf 1657386792259289136) (lf 123155772080156)) (node (lf 1008911880453030032) (lf 63228026216531) (lf 1711436585662906428) (lf 126457662455886)) (node (lf 35737416622097) (lf 53332555816989) (lf 3211577) (lf 35737416622097)) (node (lf 1396146124410372118) (lf 130857454854310) (lf 3506545) (lf 1396146124410372118))) (node (node (lf 88520954929301) (lf 56630687948871) (lf 16779215091) (lf 136351119769646)) (node (lf 127005875364007) (lf 12617996333166656897046) (lf 16779165918) (lf 128657491050586)) (node (lf 132503030849705) (lf 138553499295962) (lf 3178821) (lf 132503030849705)) (node (lf 66524279021593) (lf 136904835915945) (lf 3441021) (lf 66524279021593)))) (node (node (node (lf 139271) (lf 68723839311931) (lf 68727060930605) (lf 126453501706256)) (node (lf 85232590957988797898440714) (lf 52232104534087) (lf 2039929) (lf 123157785346106)) (node (lf 15704998060) (lf 53332287234073) (lf 3522845) (lf 133057014022256)) (node (lf 11289668611578937106450) (lf 14967038159) (lf 3539291) (lf 11289668611578937106450))) (node (node (lf 1543675923) (lf 139100906021037) (lf 16040911055) (lf 128653061865496)) (node (lf 157236471218198) (lf 53331750395921) (lf 16980599003) (lf 1753174)) (node (lf 1433647) (lf 12765570287405265141786) (lf 3506479) (lf 1433647)) (node (lf 7852204085) (lf 1013431976714698912) (lf 3391851) (lf 7852204085))) (node (node (lf 5838659603) (lf 175926223011888) (lf 132506789224625) (lf 133051376877596)) (node (lf 1482925) (lf 12470512451469814947858) (lf 139104664527069) (lf 136353267253326)) (node (lf 62126769446957) (lf 68725718605853) (lf 3391803) (lf 62126769446957)) (node (lf 12282380438) (lf 15973802150) (lf 3309941) (lf 12282380438))) (node (node (lf 720660063086346376) (lf 7047028807) (lf 16779206834) (lf 1490998)) (node (lf 1384489) (lf 14899937495) (lf 3227907) (lf 138553095848026)) (node (lf 106114751766673) (lf 138553499295900) (lf 3342661) (lf 106114751766673)) (node (lf 1531963) (lf 136355549880488) (lf 3408255) (lf 1531963))))) (node (node (node (node (lf 581639) (lf 172627285393434) (lf 199018786078794) (lf 83572547584016)) (node (lf 1269787) (lf 50033081278475) (lf 68727597867061) (lf 126456051843126)) (node (lf 11342766217) (lf 1777753) (lf 3350935) (lf 136354475212896)) (node (lf 132503030800529) (lf 794719) (lf 3162451) (lf 132503030800529))) (node (node (lf 647179) (lf 68723839311901) (lf 139104396091565) (lf 138548129792016)) (node (lf 1286173) (lf 15973613775) (lf 1693419988130267192) (lf 136351925076026)) (node (lf 7315267629) (lf 123709622509721) (lf 3522847) (lf 138555109113976)) (node (lf 133603213615283) (lf 1585320401457348696) (lf 3440993) (lf 133603213615283))) (node (node (lf 5570453523) (lf 139101174472877) (lf 62129722695761) (lf 100066027552796)) (node (lf 123708011454621) (lf 132506252353743) (lf 16846250203) (lf 1966192)) (node (lf 131403519221927) (lf 1126021967399051418) (lf 3309875) (lf 131403519221927)) (node (lf 12685058197) (lf 1892455) (lf 3342701) (lf 12685058197))) (node (node (lf 118209782161559) (lf 12953551008) (lf 64329148424243) (lf 1425454)) (node (lf 30239724199943) (lf 5973385237) (lf 1139548161054572732) (lf 128657222615126)) (node (lf 62126769446929) (lf 68725987057693) (lf 3277117) (lf 62126769446929)) (node (lf 35737953558553) (lf 66527500754985) (lf 3449251) (lf 35737953558553)))) (node (node (node (lf 106507) (lf 12550824091) (lf 1941613) (lf 102264245534736)) (node (lf 6107144219) (lf 7315497035) (lf 136905641320629) (lf 136351656640566)) (node (lf 12550791341) (lf 53332287348761) (lf 3547567) (lf 133056342933606)) (node (lf 1466419) (lf 778327) (lf 3424599) (lf 1466419))) (node (node (lf 5436219409) (lf 106115557187765) (lf 16175194347) (lf 105563317338136)) (node (lf 121506840682651) (lf 1712209) (lf 136905574121688) (lf 119859653066816)) (node (lf 1417357) (lf 136354006220952) (lf 3260709) (lf 1417357)) (node (lf 133053390684339) (lf 123710025212121) (lf 3309923) (lf 133053390684339))) (node (node (lf 12080840853) (lf 7084401006900703232156) (lf 1657386792527921232) (lf 113260167282716)) (node (lf 1008894837687255184) (lf 131956429430928) (lf 68727329235005) (lf 117661569302606)) (node (lf 62125695688749) (lf 53332555817045) (lf 3506487) (lf 62125695688749)) (node (lf 1396146674501828646) (lf 1612345298024710182) (lf 3441009) (lf 1396146674501828646))) (node (node (lf 1253401) (lf 47834058006599) (lf 1666395641519685682) (lf 128654538260526)) (node (lf 100617059377319) (lf 48934106587159) (lf 2056431) (lf 138552827412566)) (node (lf 132503030849709) (lf 123709890977949) (lf 3506497) (lf 132503030849709)) (node (lf 66524279119897) (lf 13282196222757367775272) (lf 3375485) (lf 66524279119897)))) (node (node (node (lf 11543904397) (lf 35738222026805) (lf 68726792478797) (lf 117657408552976)) (node (lf 3959644171) (lf 1695823) (lf 136355885498548) (lf 113262180548666)) (node (lf 12483674284) (lf 53332287332377) (lf 3326235) (lf 133056611369066)) (node (lf 32439284424723) (lf 15101321423) (lf 3391835) (lf 32439284424723))) (node (node (lf 936845489248239752) (lf 103916399665309) (lf 16040943847) (lf 119856968712216)) (node (lf 8117414157133615939732) (lf 53331750412305) (lf 136905574121688) (lf 136352327729216)) (node (lf 12684992653) (lf 12765570287955625001034) (lf 3359023) (lf 12684992653)) (node (lf 7852171315) (lf 123709622460577) (lf 3178857) (lf 7852171315))) (node (node (lf 5838675991) (lf 1581121) (lf 132507192074417) (lf 126454307012636)) (node (lf 160532187676712) (lf 50033618214931) (lf 1711436585126035516) (lf 128656685744206)) (node (lf 62126769446959) (lf 68725718605909) (lf 3277113) (lf 62126769446959)) (node (lf 100617327796375) (lf 130857454854310) (lf 3359091) (lf 100617327796375))) (node (node (lf 119307280507029) (lf 47834057990151) (lf 137455330025650) (lf 138550143057966)) (node (lf 100067236446375) (lf 12617996333166656798742) (lf 3162371) (lf 131956025983066)) (node (lf 106114751783057) (lf 123160135155868) (lf 3195205) (lf 106114751783057)) (node (lf 94298575369917379513745432) (lf 136905372803241) (lf 3539325) (lf 94298575369917379513745432)))) (node (node (node (lf 385041) (lf 68723570860085) (lf 13429788193594314162220) (lf 128652524994576)) (node (lf 120409073885339) (lf 5302214727) (lf 66528306077753) (lf 126456320278586)) (node (lf 15704998062) (lf 66526963769369) (lf 3359007) (lf 136355548954736)) (node (lf 11289920813158069854226) (lf 1008928926708973774) (lf 3293533) (lf 11289920813158069854226))) (node (node (lf 3422740499) (lf 139100906021021) (lf 16040911023) (lf 131951596797976)) (node (lf 88521223381137) (lf 62128917192777) (lf 16980598971) (lf 1785946)) (node (lf 3288719399) (lf 122610379350171) (lf 3522863) (lf 3288719399)) (node (lf 7852236853) (lf 1013431976446263456) (lf 3457387) (lf 7852236853))) (node (node (lf 3691175943) (lf 175926222979120) (lf 1085498367919587504) (lf 136349911810076)) (node (lf 12081004712) (lf 12470512453668838203410) (lf 139104664527037) (lf 138552290541646)) (node (lf 62125695672337) (lf 68725987057749) (lf 3440955) (lf 62125695672337)) (node (lf 12282282134) (lf 1908841) (lf 3252619) (lf 12282282134))) (node (node (lf 972865490711134356) (lf 5973352521) (lf 2007157) (lf 113261912113206)) (node (lf 3825541159) (lf 122060287959190) (lf 3260675) (lf 126458870415456)) (node (lf 132504104607917) (lf 1826911) (lf 3211591) (lf 132504104607917)) (node (lf 1414163272303001626) (lf 1925227) (lf 3441023) (lf 1414163272303001626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19ae30d81590cd5 0x19960ac81670cc9 0x199430581570c21 0x16c62fd85b08c17) (w 0x15ac28fc5fb0a3d 0x1bfc1f087068ccb 0x1cae18f863a8e53 0x18fa396c5fb0ad5)) (q (w 0x1cbe38f8703063e 0x1bfa2b8c50f0ae1 0x1792395c7110e56 0x1cce2b687318bce) (w 0x173e2f285e70b9d 0x169a29bc5fb0a6d 0x17962f285a78bce 0x129239ac3870755))) (q (q (w 0x147c2d1473787c2 0x14442fc84ec8e73 0x1cee2fd85e08a23 0x17e239ec5fb0b45) (w 0x1d062d1873f8bf6 0x1d161d5874389da 0x1cdc1e485b10bc1 0x17ec2ad45b187c2)) (q (w 0x1d1e10285a30ab7 0x1d2638682c50c39 0xf3c2dac50b0b69 0x1cfe39f85e0879f) (w 0x1cec2a4474b89da 0x1d3608483fc8e77 0x1d3e2fc85fb0b95 0x97a293c50f0a4d)))) (q (q (q (w 0xd5432d475182ae 0x180c27647538dee 0x1d5e292850d0eab 0xeaa3acc05303b9) (w 0x128c22a475b858a 0x168c2e5825f0756 0x17ac2a144a38ad6 0x150e06b819f0a52)) (q (w 0x134a3aec1e9039d 0x114210fc487043e 0x12d20a9c15307d6 0x123423c475f8652) (w 0x1d8e210840c8ec3 0x1d962f885f30b49 0x15bc3b3c5ab0b51 0x1dae0c2826a8ed3))) (q (q (w 0x37a2c2c5ab0b09 0x14242a6476d8486 0x153639c83a88a13 0x168c2cac5fb0b29) (w 0x1dc604f86be8edf 0x15723b9c50d0ac5 0x1dde29087758be6 0x1a523b9c7730b35)) (q (w 0x16542f747798ee2 0x9b4283857c8ef7 0x17fc276477d8a66 0x13a409a82688bff) (w 0x142c29d477f848e 0x1e0e2fd85488f03 0x12a23c2c73b03a5 0x63c10147338e66))))) (q (q (q (q (w 0x1e26286854e8f0f 0x163a3c5c52503a6 0xbdc291878d8bce 0x162e2fd858a8f1f) (w 0x7523c8c5090a45 0x1e260cc85250f12 0x13b429d85d30c01 0x14fe287853e8a77)) (q (w 0x1a3a3c9c16b04d1 0x1e563428681061a 0x17c23cbc58b0b45 0x143429247998be6) (w 0x1e6e08480de8a4b 0x143628685a90751 0x19dc3cec16b01bd 0x68428085448f3f))) (q (q (w 0x5c433b45018a5e 0x15d4136479f8f3e 0x35c28385328f43 0x9b40dd857d0a0f) (w 0x14ce24684b28377 0x9923cec1710f39 0x1e9611887a38256 0x12cc25a848f0f35)) (q (w 0x1da63b4825c8f4f 0x13d23d4c17904c9 0xe5c27a47ab897a 0x1ebe2f985968f5b) (w 0x5e4390458d8b1a 0x123425747b18cee 0x1ece08680de895f 0x4cc25984b50392)))) (q (q (q (w 0x1ede0bf82688f6b 0x99c135832b0f69 0x7040ed47b58196 0x1eee3ce81470f73) (w 0x1ef607a87b90f39 0x1bca3dfc38f0d79 0x19823e0c70f05aa 0x17e23e1c21d0436)) (q (w 0x1cb6276825d0e5a 0x1423e2c3910db9 0x23c37841c38386 0xfec22f47c78caa) (w 0x71423981ae8f93 0x3bc0b881488f97 0x1a7c04686568f9b 0x180e2d586028f9f))) (q (q (w 0x1bc2285c50b0ba1 0x174632a870906ba 0x17842ddc5fb0b75 0x1f4e11082048fa3) (w 0x157c2edc5e70bb5 0x1f56215845e8abf 0x175a3ebc12b04d1 0x10ac3e445d78bf6)) (q (w 0x1f661c386c08bf7 0x178a3edc5e10955 0x15ac12d45e38f32 0x1f7e2f584f68fbb) (w 0x1f8606b80010a52 0x1b322ecc5f30bb1 0x13dc00047e38902 0x1e9408d44f789f2)))))) (q (q (q (q (q (w 0x17363cc85cc89f3 0x12aa3f2c7810281 0x47239dc1d30e76 0x17cc29c47e78256) (w 0x1f9c0a4455d8aba 0x79c0f486428fd3 0x1fb612982648fd7 0x1fbe06c80db030a)) (q (w 0x1032287c50f0ac9 0x17ba2b2c1170262 0x179425547f18ab6 0x1fd623f846c8fe7) (w 0x1fde23f821509cd 0x1b2a3fcc42109c5 0x186a3fdc6ab03d2 0x11fc27347fd803e))) (q (q (w 0x174c2df47ff869a 0x13a40e484e28b7f 0x138c0e484968ba7 0x66410144e389d2) (w 0x16f62f985bc9003 0x161a401c50f0401 0x20162ba85878bd6 0x139a403c4810dbd)) (q (w 0x5543104809846a 0x202e09e81570ce2 0x1ada406c41109ad 0x130c1a5480f83d6) (w 0x204e20884529023 0xab22d9c5e70b65 0x10f415145e7887a 0x1e163c284a6902b)))) (q (q (q (w 0x12d240bc3df0969 0x16fc2024819821a 0x1034098842c9037 0x207e16382a2903b) (w 0x132420648218866 0xf4c08480f69047 0x634135482587ba 0x15d2413c0db01ba)) (q (w 0x15d613680010fbe 0x6460c881970fc1 0x65e27081c90935 0x1f7e11a823306f5) (w 0xbf2414c3250605 0x3e40ed482b864a 0x1df63be80d6905b 0x20be135813304cd))) (q (q (w 0x20c61bf836d0681 0xe9a419c37f0681 0x16ac2ea47698ed2 0x20d621c82a28bab) (w 0x183241bc30f074d 0x35a331c663003e 0x1ce41d345018a02 0x2f241dc0bd1073)) (q (w 0x11f241ec38f00ae 0x2106262883f8352 0xf72421c5f30a41 0x1cfc254484581ea) (w 0x211e240873f89da 0x17f2424c743074d 0x13b419b884b8f5e 0x21361c08353066f))))) (q (q (q (q (w 0x213e14182870ae9 0x23441e87770409 0x214e113825a90a3 0x1292399c73304b5) (w 0x61422f485588fe 0x1006208840090af 0x118a410c3971041 0xeaa42cc4f307e2)) (q (w 0x2f242dc2f70f2e 0x304133485d8136 0x165e421859690bf 0x210e04d833b10ba) (w 0x218616b82d10ae9 0x218e142808f0675 0x2f239cc7390755 0xc3c3c74865811a))) (q (q (w 0x13d2433c83d00ae 0x1dbc1d34869898a 0x17542d4476f8672 0x17560d484768b53) (w 0xe9a3c8c79103a1 0x2f22c7c58f0b4e 0xd5442445a78e72 0x1e3e3c780bc8e73)) (q (w 0xacc1d5486b80c6 0x21be18f83a690db 0x3e2438c18304d5 0x9241334873820a) (w 0x13b4301859090eb 0x13b243bc2f70c07 0xd9c42448798bfa 0x21f61a9884890f7)))) (q (q (q (w 0x17f243fc23310bd 0x17c627685f10be6 0x15f413645fd89a2 0x2206124885e8afb) (w 0xe9c2a4c73d0a91 0x1cf41d2488383a2 0x16ac2c845f98bf2 0x1cf603188768b23)) (q (w 0x81c43bc50f0c09 0x15c4429488589da 0x15cc2a848878b5a 0x13b40e886050aa3) (w 0x222e02c81eb1113 0x99a446c2210405 0xc1c17e488f8196 0x76c06d80f89123))) (q (q (w 0x225603180bc9127 0xf223a7c74f09d9 0xfd425a43c987c2 0x123c0d28476912f) (w 0x15e62bc826c9133 0x173622785cd09a1 0x1d361e9874d07b9 0x81a44dc3df089d)) (q (w 0x4241fc489d8136 0x228623f84d4913f 0xbf418280670661 0x15ee2bd826c9147) (w 0x126a452c38d09d9 0x229e23a847d038a 0x9b22fcc5f909d9 0x16ac2cd4805900a))))))) (q (q (q (q (q (q (w 0x21de43b84ec8b37 0x80a443c887074d 0x14c18048a990ee 0x22943a083a89157) (w 0x212c19c474186a6 0x9d4150484b89da 0x22b621b840c914b 0x32457c0e10795)) (q (w 0xe64408400d820e 0x20561ce88149023 0x216a42ec38d10b9 0xe0443e485b8706) (w 0x219e1c3886690fb 0x1dba2d3c3870b4d 0xe5c151476f8702 0x1d061c387409163))) (q (q (w 0x2281c5030001 0x13ec00045058a0a 0x13f627e800089f7 0x35a000c4ff0001) (w 0x14ac06b44ff8a52 0x14ae29680d68a53 0x35a296c52f01ad 0x15dc13640d78a62)) (q (w 0x14be30284ec84db 0x1462276c60109d9 0x16ac28d45198be6 0x14762b9851c8a37) (w 0x13ea298c5eb0a69 0x17b429444fb8bda 0x9b62f6826c8a53 0x14aa27ec5df09f9)))) (q (q (q (w 0x177c2bc452b8bbe 0x62e480008a6b 0x167a296c5c90a59 0x168428145738b42) (w 0x15de2d0857a8a07 0x141228bc5690a2d 0xe3c44a45058ad2 0x15e61c688428ad3)) (q (w 0x1cf22bdc3950609 0x2ec17c459f871e 0x17fc3d7878d067a 0xa1445245a190f2) (w 0x17261fd84628b57 0x1df22efc0911119 0xf9c3be45eb84fe 0x28c10943e787ca))) (q (q (w 0x17ce288856a8bdb 0x99a300c74f08a5 0x140c2a3460584a6 0x210e04785688e7b) (w 0x13b2446c43109e9 0x17428248958b7e 0x22ce1128506914b 0x97a23cc49b08f1)) (q (w 0x14142c448b58be6 0x22e6047883c916f 0x180245dc23509d1 0x19c17f48bd8822) (w 0x230608281da917f 0x11d21a2c0870689 0x149405e48c388fe 0x15c412d48c58eaa))))) (q (q (q (q (w 0x23263bd8338918f 0x15c19c858d05e9 0x13522c6c2d50626 0x17cc12d48cb8bde) (w 0x233620784608be7 0x232426a48cf89ae 0xce2464c2210122 0x119e26a85df08ce)) (q (w 0x1032468c0571189 0x63c3ac48d3881e 0x14a42dc83ec91ab 0x1cdc3e8840087db) (w 0xab2200c4810786 0xd7446445b98872 0x107420d877c8fa3 0x9ac0a584548837))) (q (q (w 0x4cc0c6441d893e 0x12aa24fc26b04ce 0x12942e585e1083a 0x854133441d8bc2) (w 0x5fc11882689193 0x23663a7844e91af 0x13d246dc411089d 0x15a246ec3970872)) (q (w 0x11fc25948df810e 0xd74048846691c3 0x23c1ae833888cf 0x23960e484e891c7) (w 0x21c473c18f0425 0x23ae2ed859891d3 0xcda16ec80505b9 0xad42fc4337850a)))) (q (q (q (w 0x23b602285048bf3 0x13422e3c5070b8d 0x10dc1e948ef8822 0x12ac0de848a91e3) (w 0x172c44d448b894a 0x23ce24884769137 0xb7a47ac1f101ad 0x23de17982f70082)) (q (w 0x1d941d34805900a 0x120447748f989aa 0x23f623f847691f7 0x2f247fc23d0235) (w 0x15ac12f454d8a9a 0x240e10e872c9203 0x1352179c27505e5 0x44c21644a18942))) (q (q (w 0x6a40ed49059046 0x24260288084920f 0x1d52485c18904d5 0x1d9426b450d8a1a) (w 0x243618384b28ecb 0x10dc27a490f9092 0xb6402e82f89223 0x24560e284989227)) (q (w 0x13a248bc42f09e9 0x246e2128919825a 0x139a48ec4930961 0x135a48fc4930472) (w 0x176c235444b8896 0x68c109446b8bfe 0x72424c4921846e 0x249612684e89247)))))) (q (q (q (q (q (w 0x1262493c3f70969 0x13d2494c3f901b6 0xb54179492b8992 0x123c25942f38c06) (w 0x24b602a80bc8c07 0x139246dc2b511b5 0x8c4132492f884e 0x24ce0d4882c9263)) (q (w 0x119a49ac0bb0671 0x4341fc44678442 0x24e621e83d2926f 0x24ee1fb83f101f1) (w 0x1f8249ec5a908a5 0x13523f0c125001e 0x17941d3493f8902 0x15fe136857e8bcb))) (q (q (w 0x25060ae81630a0d 0x12224a1c0c504cd 0xf6a244c5770bba 0x18c42e43db87be) (w 0x251e1f883d2928b 0xeaa2eec5770bb9 0xeaa4a4c44f0b52 0x11fc237494b861a)) (q (w 0x1d6c2d48454929b 0xb5417a494f858a 0x254e240873292a3 0x20723b9c7730409) (w 0x63c0ed481d898e 0x255e24984b292ab 0x74a4acc50f0409 0x52c132495b8aa2)))) (q (q (q (w 0x1d963b283a692bb 0x12c24afc12b0319 0x130427a49618932 0x1d6a4b2c43912c7) (w 0x76a49ec2c5127a 0xd9c47c4967835e 0x25ae17d806a92d3 0x7044b6c1c908ed)) (q (w 0x25c6260891092df 0x11524b9c39d05f9 0x6ea4bac50b07be 0x404092829505ce) (w 0x221a092c0ad0156 0xd9c3b441bb86ce 0x7cc34742e7844e 0xfa41f5841a910f))) (q (q (w 0x150e021854287d7 0x25de04980970a09 0x25e60f6822304b5 0x88c12d81bd09a9) (w 0x25404c850292f7 0x5340a880d692fb 0x26060f8850692ff 0x13d24c1c1c109cd)) (q (w 0x177424549858816 0x177616483bc8917 0x3ea4c3c24104cd 0x168c1d349898212) (w 0x2dc09b80169317 0x2443e940b5816a 0x1f4c3f8880c826f 0x3841ee47f18442))))) (q (q (q (q (w 0x12d449484b2931b 0x263e0e281ac9253 0x5be06c816f0f91 0x3ec4c8c0d90239) (w 0x131c27a49938fd2 0x11d40e281aa932b 0x71423e499788fa 0x18624cdc4751333)) (q (w 0x55c0aa86f70596 0x15762ae8200933b 0x12c24cfc9970d91 0x6bc0ee49a187f2) (w 0x268e0ef80f901b6 0x13d24d2c4b909e9 0x16a41d649a78976 0xd9c3f843ad9026))) (q (q (w 0x26ae0ac860e9353 0x24aa4d6c19908dd 0x15fc13c49af8872 0x26c621c89948aff) (w 0x269a4d9c5d908dd 0x5fc49849b58872 0x26e62178564936f 0x11d2491c4e11245)) (q (w 0x23fc10949bb891a 0x139409a842891ff 0x8040708954937b 0x255629f850f0282) (w 0x13d22f1c5e309a5 0x3a437f49bf8866 0x270e07081409383 0x134a4e2c3c30805)))) (q (q (q (w 0x12ec46e49c78822 0x27261e1846c91bb 0x18524e5c3dd07f1 0x273e01689cd803e) (w 0x25224e8c2b908a9 0x27043424949856a 0x274e03182f49383 0x275634b808d0c9d)) (q (w 0x275e351808d0cb5 0x196a4ecc367074d 0x200c29749db811e 0x22ea4eec21d1007) (w 0x4b408e48bb897e 0x278616a876e93bf 0x278e16a84810fa1 0x1f422f2c5e50951))) (q (q (w 0x10d40b747d185aa 0xd1a4f2c42702df 0xb1436c43478996 0xd5433049e7856e) (w 0x43c33349e986a6 0x197c18f862893d7 0x1bec18f863693db 0x1a741aa864893df)) (q (w 0x27ce210845e93e3 0x1bf2150c2850541 0x27d64f4865306ce 0x1c5a403c8070db5) (w 0x120431149f78902 0x4ac06f49f98c4e 0x163e2c7895093f7 0x99a019c0190065)))))))) (q (q (q (q (q (q (q (w 0xa0c43049fd845e 0x8bc06f4283850e 0x17464fa85d0850f 0xeea4ffc42909c9) (w 0x9a2500c34d060e 0x227c2584a03846a 0x17aa503c499140b 0x48c08081b90522)) (q (w 0x114426984d1089e 0x17ae190841a889f 0x1142504c2b50751 0x28360ab8a0b87c2) (w 0x1fe2507c23504c9 0x13923fcc42111ca 0x239625f84930472 0x77a508c2af0a19))) (q (q (w 0x16f42014a1385f6 0x285e142833a942b 0x23621a3c09f068d 0x10f427a48d98822) (w 0xa9427982a69433 0xa9e2198462854b 0xfe23b0c4b90ec1 0x13b250dc433087a)) (q (w 0x18b21e7c3c3079e 0x18aa50ec6a70626 0x37a50fc68f0626 0xc4c31c4a218266) (w 0xc3c3834a23861a 0x18d2512ca230c86 0x9aa513c6e3063e 0x289c3764a2982e2)))) (q (q (q (w 0xc3c3674a2b944a 0x7140ed4a2d8c66 0x28c618286bc945f 0x992519c06b03bd) (w 0x4b406f4a35825a 0x5ac1238264946f 0x28ee15783b89473 0x21251ec43b134d)) (q (w 0xb344e74a3f8016 0x82c0ed4a41858e 0x4240a44a4392ce 0xfdc3ea4a45821a) (w 0x18060b38600948f 0x28aa524c14304c9 0x37a525c307096a 0x1d2c39b4a4d8346))) (q (q (w 0x29461f08686949f 0x1240c7847f0395 0x1e64055820309aa 0x12611085190eea) (w 0x14662be80250a09 0xbf2456c4c11159 0x12fc48f4a538732 0x29561ce85e6923f)) (q (w 0x21c252bc0c1130d 0x288c5134a598192 0x289e261847c9447 0x269a52dc4bf09e9) (w 0x12e44dd4a5d885e 0x26c61cd89b094bf 0x25424e9c38f13a5 0x10bc4f949518712))))) (q (q (q (q (w 0x1fe625d87f893e7 0x218a530c43d07b9 0xe2c2d548638716 0x238e1c688e28b57) (w 0x244a48dc4bb1235 0xe1c3aa4913871e 0x25261c2894894c7 0xbca1c4c3890b19)) (q (w 0x10c44a342f38716 0x291e06c8a468b1b 0x168240ec4391039 0xe6c41a45a18722) (w 0x266e261899a94cb 0x17e2504c3851411 0xe2c19b4385870a 0x17e60988428866f))) (q (q (w 0x299e11a822f0935 0x37a534c1290ef9 0xf0c1e54a6b948a 0x29be121826494db) (w 0x29c636f82b70c4d 0x29ce30482b70c9d 0x37a53ac1310239 0x3840a44a7781de)) (q (w 0x29ee0e081ae94f3 0x29f636f82750e25 0x203253fca750f91 0x2812540c5a50f32) (w 0x91c06f4a8381ea 0x2a1e1be8340950b 0xf52544c9df04c9 0x10fc1ee4a8b87fa)))) (q (q (q (w 0x1c4c1f08726951b 0x2a4612280de951f 0xcbc1df4a938482 0x2a5e2408968952b) (w 0x11ea54cc4c309e9 0x21cc4b34a9b834a 0x2a760e484b090e7 0x2a7e30d82b90da5)) (q (w 0x2a8625881c503b9 0x24fa551c43f1089 0xfe425a4aa58442 0x2aa60a181da954f) (w 0x2aae38783e10e45 0x1b8a556c4111279 0x2abe38286f112a2 0x2ac637584810ddd))) (q (q (w 0x101a3f1c7e30d91 0x12e44794ab3850a 0x2ade09687a8956b 0x1dee471877b09a9) (w 0x2ae616582c7019d 0xcb255dc231050d 0x37408d4abd85f6 0x2b0621088ba957f)) (q (w 0x772561c18504c9 0x109c2744ac580ce 0x2b261c98340958f 0x24ba565c3991255) (w 0x2afc23c492f892e 0x4344838960959b 0x99a567c0db020a 0xd741c44ad1819a)))))) (q (q (q (q (q (w 0x2b4e161841a8713 0x2b564998105120d 0x1b2a56bc4810d91 0x3d454547e38fc6) (w 0x2b6e0b5893095b3 0x2b7639084810e39 0x99256fc22f1491 0x14b42b34ae18412)) (q (w 0x2b8e26583408acf 0x1eb2572c17104c9 0xe6c1a54ae78882 0x22c044850495d3) (w 0x2bb6285845495d7 0x2bbe0be81831499 0x13922d4c5a91025 0x2bc624b8813897e))) (q (q (w 0x204a579c31312a1 0x2bde24b8af58852 0x2bd245dc4291175 0xcac0354af5822a) (w 0x126257dc32515f3 0x11b257ec1a90346 0x4d45784aff8bb2 0x3cc5264b0195ee)) (q (w 0xf72581c1dd03be 0x1e44b54b0581e6 0x43408284b503be 0x84c1328267149a) (w 0x2c1e2f8893e92d7 0x17bc584c8fd09a9 0xfdc4b04b0b8a22 0x2c3e1cc84f4961b)))) (q (q (q (w 0x13d2465c5111195 0xfd44b04b11873a 0x2c56065826a9627 0x7ac18980590e75) (w 0x1cee21e87ac80b3 0x7423d6c4ef128d 0x8e41094b178332 0x3bc0ef4b19897e)) (q (w 0xe641ce86d09637 0x1b54074867e963b 0x2c862b2811e963f 0x1aea591c45b0961) (w 0x12c422e82a30046 0x184c59184e509e2 0x23432940238cce 0x6243d480229647))) (q (q (w 0x124c06f402384ca 0x5fc5618023164b 0x2c94258402384ca 0x9940bf802308ae) (w 0x90c54240239586 0x12c2594c023164f 0xa143784b2b891a 0x10d408c4b2d8da6)) (q (w 0x8d425884df10ae 0x61401189f3048e 0x2c8a011cb2907ee 0xa142bc49f38136) (w 0x2ca621883d29647 0x18d2597c2351025 0x100a598c06300aa 0xd5435f4895912a))))) (q (q (q (q (w 0x1922599c64d0d82 0x15c34c4b35811e 0x15c3404b378c5a 0x117a598cb310c56) (w 0x136e277826509b6 0x99a29dc53b0281 0xaa44e74b398486 0x13c459eca411677)) (q (w 0x5e4333818909de 0x7c30c4b3f89b6 0x2cfe59f86c09683 0x63c0cc81db0c19) (w 0x26c0a0820701c2 0x14bc3ba853f003e 0x1f640c4814b10f2 0x7c3114b438742))) (q (q (w 0x1a540c48b43168b 0x5e459f86671682 0x12f425c84db0312 0xb2c15344db897e) (w 0x2d0e03181d2967f 0x2aba5a3c0530609 0xb544d64aaf8b22 0xe9c23f890c935b)) (q (w 0x182c359490d89aa 0x42c0c5460b9016 0x22d201ac039006a 0xd743bd410b83d2) (w 0x5f4134418b844e 0xae615c88bc8ef7 0xe23b9c7730675 0x11e2405c13b026a)))) (q (q (q (w 0x1d2c25348939126 0x22d61af85768e97 0x29a2459c2231165 0x22f622a84510576) (w 0x14442f7844b0a19 0xd8c1af857c8897 0x21b618d886c94d3 0x37a45ac3631169)) (q (w 0x11944b34b498222 0xf162d783c49697 0x3b60a0800501d9 0x26021e2c8b50789) (w 0x9743a88219042e 0xba439b45af82ae 0xc54298884901da 0x14bc2be84ff0a7e))) (q (q (w 0x7b412e85af0432 0x2f2076c75103e2 0x29340ed453180a6 0x26061a983a88b5f) (w 0x21225a6c3670ca1 0x128628885ef0942 0x96c436850714d2 0x21b628885a312f2)) (q (w 0x128628884a10fb9 0x1f76288856b10d9 0x12c204bc09709ed 0xcac259486d87e2) (w 0x29a6046865092f3 0x118244ac4111129 0x256429742cd859a 0x2d3e1c385f292b3))))))) (q (q (q (q (q (q (w 0x14321f3c3e70795 0x2d463288367056e 0x35a584c7991611 0x7241294b53916a) (w 0x2606162898096ab 0x1b8c16283670a19 0x17c27b4b578fb2 0xc13f857480bf)) (q (w 0xa5400782eb007a 0x2f41d383a909aa 0x1d9c2f780ad0156 0x158c2ad851b0a4a) (w 0x88404683670406 0xd4c2a6400f870e 0x1ea214ac3870136 0x3c41ee42eb8382))) (q (q (w 0x71c005807c81e3 0x1f616286008017 0x93a1c3c13109d1 0x1234273424f825a) (w 0x13c41c346018972 0x2d660c48b3e870f 0x134a5adc0bb03a9 0x24c04b48fd91fa)) (q (w 0x25e20884508127 0x140a02dc05b00bd 0xfba02fc029004a 0x4a422984510502) (w 0x3342ee43ef8246 0x140e25e834088a7 0x1f722eec3531611 0x1f7610e8903029a)))) (q (q (q (w 0x177604d87870bb9 0x9b613685930645 0x243a191c1a51059 0x5401c45939142) (w 0x1e1e1e188948073 0x228650281c5140d 0x2174584c8d50405 0x9742b5851f0ab6)) (q (w 0x6944794b5d8136 0x2d7e47a825e91e7 0x23125b0c3c308e1 0x24dc5954b6391aa) (w 0x2d961fc891c926f 0x107a55ac1a51569 0x85c0f885c78b8e 0x15ac396825f0432))) (q (q (w 0xafc0764b678a22 0x15ac2f084a30576 0x101a076c1570a22 0x128e1e188790b7a) (w 0x293a40bc81708a9 0x240a500cb071402 0xa142024b6982ae 0x2db6077896696d7)) (q (w 0x2a5b7c05303bd 0x8843a3400b81b6 0x5e44164b71811a 0x1d7433e4b7387e2) (w 0x1974240866096eb 0x1a440f4825a96ef 0x7a43454b798d72 0x15c43b4825b02ce))))) (q (q (q (q (w 0x1aba0b3c3a70b5a 0x29ac3ea4b7b90fa 0x45410a823702ce 0x63c5ba4167821e) (w 0x38427881670426 0xe9c2d685510292 0x1cf639e81a094d7 0x25440088095003a)) (q (w 0x15a40f18b7583aa 0x1abc33d8b4300c6 0x162c2d685510a4e 0x3840fe8a6b0b46) (w 0x2dd20f1c3a70292 0x1a3c031856912f6 0x78c35b87270df6 0x149c2a8858b0f32))) (q (q (w 0x16b42d185a50ae2 0x52407081fd074e 0xeac017825e83c7 0x153c3c187670ad6) (w 0x1abc34181e91686 0x2dd619a89d294d7 0x153c29285910ad2 0x1ae434881e91686)) (q (w 0x1bea535ca6b06a6 0x78c535872706a6 0x1d120f1c14901c2 0x2dfe33f8b7d856e) (w 0x13c40b388e70eb9 0x16b42a8814901c2 0x843564167874e 0x17ca0b3c16711cf)))) (q (q (q (w 0x17ce2788213042a 0x178412d84cf0951 0x63c3ae87830ad6 0x52407081e90be6) (w 0x17cc5be86ac8be7 0xeac2a48b428be7 0x17cc35c8a7103d2 0x2dfc0a480e102ce)) (q (w 0x1b720b3c1e30736 0x78c1cd816716fa 0x149c2b4867c82cf 0x38453583a70b5a) (w 0x59c043809f0d96 0xc3436541678292 0x59e069816703c7 0x152637d839b0db9))) (q (q (w 0x7840f2815b01ad 0x273a0adc25b04ba 0x7c33345f38736 0x29ae16a846e8ebb) (w 0x274c28b80450139 0xb042be801b0ad2 0xeac174836306a6 0x1cc43b384a9074e)) (q (w 0x15b42b7851f0b16 0x2dec0f4825f0ad6 0x15a447689d296f7 0xb042be801b003a) (w 0xe9c1d582e906c6 0x162c39887670952 0x15ac2b6856f0a3e 0xe6c47381e904be)))))) (q (q (q (q (q (w 0x29c0fe867d16f6 0xcd437e456d8296 0x15a44e983a70736 0x147c2c587670dbe) (w 0x97c2b5856f0042 0x15b435c869103d2 0x25f406b456d8296 0x23b62b481e511cf)) (q (w 0x88c2b8852704be 0xe9c3b485ad044a 0x1b741cd86fb06a6 0x1c9c3478021003a) (w 0x15b60a5856d0d6e 0x25ec0f2822511cd 0x1e6412f825d0ad2 0x16b42d285710a4e))) (q (q (w 0x2df61a986be96f7 0x1aea5bfc87d0d7d 0x1b345bf839b0042 0x2e065268aa896ff) (w 0x2dfa5c1c1a90d91 0x133c1d34b8583c6 0x168c254c4a904b6 0x148c28f87310ad6)) (q (w 0x15ac2f084a8899f 0x12a62a787830ece 0x68253cca791685 0x15144a98733090e) (w 0x10c1098001042a 0x21c0088005031e 0x18c2b48b4303a2 0x18340f484cf0952)))) (q (q (q (w 0x184431384f103fa 0x2e1430941a1861a 0x6860d086248e67 0x4be11d812f0171) (w 0xea418682b70db9 0x2a412d4b85874e 0x1d9c2b58569074e 0x2e1e2a787830a4a)) (q (w 0x12a42b488e903a1 0x19f403181e9099e 0x23a618684f104aa 0x84a5c4c39b0cfd) (w 0x25b60d384f112da 0x2b4030805d0fc1 0x1a344b68087017a 0x149c28e8799127e))) (q (q (w 0xb9c1d385ad0b4a 0x7c43238367044e 0x2b60d8830d03d2 0x89c4b689530d19) (w 0x85439647e18c8e 0x52c0e8818f0426 0x13c43f08a7900c6 0x191c46f830d0952)) (q (w 0x23a405684cf0376 0x952056c30d021e 0x9562788213025a 0x11340a584630e41) (w 0x15ac255825f07be 0x148c28f82af0e62 0xeaa226c0bd0b4e 0x162c3b382f70536))))) (q (q (q (q (w 0x2de436f856b0ade 0x84c37e82150736 0x63c2268087011e 0x7a40318b8703a2) (w 0xc3405686910cc2 0x2fc36580ad89e2 0xc3443d456f8e66 0x1f8635c86b70c96)) (q (w 0x19fa467c2cb119d 0x1e6446788df805a 0x52c0ab85a50d16 0xd9c11382e7074e) (w 0x272467c30d0c8e 0x21f427ec4fd0a2a 0x2f407380250086 0x12a40dd8b4303a2))) (q (q (w 0x233c0f48063099e 0xb436f40e7861a 0x23c37e839b0953 0x19840f48063089a) (w 0x7f418680e70d22 0x15a4044805e889b 0x7842d6897f0a4e 0xd9c17381bb074e)) (q (w 0x210c01685488377 0x15dc14984d685cf 0xea442981e112fe 0x1e642b585a304ba) (w 0xc2417385210a3e 0xd9c11381bb0616 0x1134393865f0d1e 0x2fc3f0856f0cce)))) (q (q (q (w 0x2e0c12a41bb8e66 0x7242ea86c8899f 0x13c426781a30426 0x14c10781dc899f) (w 0x133c2a4c087017a 0x16942938799127e 0xd9c11383a70b5a 0x1b2c18686cd0c9a)) (q (w 0x15be27888a6899f 0x133e35580bf099d 0x6ee36087330376 0xb7c04e85170b11) (w 0xadc5c44517808a 0x298a399c60d0d06 0x4428b89d30b22 0x145e1d587330ad2))) (q (q (w 0x49c33e81e116a5 0x12cc23f84d310a7 0xd4c28b83070616 0x974080859306be) (w 0x14442b585a30bde 0x14843cc890c8a2f 0x2d4a467c51f0b46 0x1224474c4d3024e)) (q (w 0xd8c1d582f704f6 0x23a2244c06306be 0xc1c18584b308fe 0x233c33e81e10912) (w 0x15ac2d1825d0202 0x148c28f87990f1a 0x122624e85170a42 0x13f228bc5f10b25))))))))) (q (q (q (q (q (q (q (q (w 0xbdc008800705b2 0x19f4031856913a6 0xa6c2cf48e98b16 0xbc30c839b0c2a) (w 0x168c12e83ab0e66 0x11ba2cfc8e90ad6 0x145404e82d90086 0x19f42b480110a6a)) (q (w 0x404429409d8bae 0x15ac2f7825d09a6 0xc2c259847f013a 0xd7c1a9859f060e) (w 0x276244851706c6 0x27604e852514c5 0x44002804309f9 0x18c2b48b4303a2))) (q (q (w 0x1e0c28b83530cfa 0x27412d856b0a3e 0x122608a8666813b 0x38409f81490ccd) (w 0x10c39e45158296 0x167e1cd86188087 0x2722ebc01f139e 0x13c40fe8213042a)) (q (w 0xfdc2314733814e 0x29c0fe809c8e7b 0x5c05c409d817e 0x6ea3c1c04b002f) (w 0x964444409d813a 0x1ec00b485380c6 0x175c3338a45096a 0x262a00bc0df017e)))) (q (q (q (w 0x3a433348e9860e 0x225c1fb8a450e92 0x154418381d5096a 0x5c297887d0e82) (w 0x63c0dd80bf01be 0x85405f878300c6 0x175c01488e6802f 0x199c44488c503ca)) (q (w 0x63c0318017021e 0x8940dd80bf0e66 0x5e33e809d0446 0x1b2204ec4f108f9) (w 0xce416a873388fa 0x21c278877106a6 0x21c2b485210f5e 0x58412f4771841e))) (q (q (w 0x69c04e416183ca 0x5c3b8867c83cb 0x15dc459815a802f 0xc2415e81610afa) (w 0x21f4286856b0616 0x15a20adc3530a22 0x8b20b0c0630f22 0xb14390422d8ace)) (q (w 0x5e00b86cc8acf 0x83c0ee80531189 0x4bc5264771810e 0x1e403d81df0212) (w 0x1ee57e84b30962 0x8ec03c879b0969 0x84c0ee81db046e 0x6ec278877100f6))))) (q (q (q (q (w 0x89c3264017802e 0xd9c326407b8a2e 0x18c462412f80f6 0x5c09781ba8477) (w 0xb44f540178d9a 0x11fc1838968825f 0x1bf20ddc4b1096a 0x216a3b8c6df0736)) (q (w 0x1e0e137830b0566 0x166425985db1299 0xb543b78339060e 0x1e4657e84b28b33) (w 0x72442dc0790965 0x13c412a821303ba 0x1666047859891cf 0x12d41fb812f1499))) (q (q (w 0x212415a83070e42 0x1bf41cd86df0a1a 0x4be0c786610b32 0x1df2486c9150965) (w 0xb4414680ff0616 0x7541d3822b0452 0x168c46788e30676 0x148c28f87af0a12)) (q (w 0x210c2a681610a42 0x5860318367011e 0xac15883090ae9 0x1434424808b0112) (w 0xe6c3568783118a 0xd9c0c781610d5e 0x22e03186b90c96 0x243a0b0c3071091)))) (q (q (q (w 0x95410982298392 0x13c404588c5010e 0x18c35c864b06ce 0x1b0400b86aa8117) (w 0x99408689fa802f 0x11fc0e284d5042a 0x17bc18384b50966 0x1c82115c5111092)) (q (w 0x8ea12ac713128e 0x198434886fd011e 0x199c2f985d10456 0x37c10a8ae48457) (w 0x12cc23f81c509aa 0x144442485ef060e 0x13dc02282f48477 0x7ec2598553060e))) (q (q (w 0x5243ce81b1038a 0x4407080ff000a 0x18c2b481d503a2 0x6c624e818f04ae) (w 0x191c34883670475 0x14942c885510362 0x8ac56d87550a5e 0x6c606480c100de)) (q (w 0x7ee18688391085 0x147c2d181e3074d 0x8ee00f86088457 0xc3442442d19086) (w 0x197a3bec6fb0aa7 0x1df411588430aa6 0x6c433e80c10ba2 0xe9c18686248457)))))) (q (q (q (q (q (w 0x29cc4a54783970a 0x29c44a549158cbe 0x1e0c48a83670e4e 0x24561cd87430f07) (w 0x6c406480c10456 0x233c10a85ec8363 0x1d5c168422b89e2 0x252e33186670bae)) (q (w 0xea43d482c50ded 0x147c46785a3042a 0x2aec52281ba92a7 0x15a40438213042a) (w 0x13c4329861912a6 0xb1422583ac8377 0x291c25a865b060e 0x98455d8659148a))) (q (q (w 0x18241098115042a 0x8ac2b48843010e 0x32406084f10376 0xa9c1fb8aba8377) (w 0xb1439087b10f52 0x1bf4047854d055e 0x18c0dd86610c4e 0x19f409e80c90182)) (q (w 0x252c17685d1073e 0x6ee06080c90362 0x2914115c1610969 0x15a404382131576) (w 0xeb63ab867d09e2 0x112e30480210c9d 0x153631380210dbd 0xe6c1d6844b06ce)))) (q (q (q (w 0x324060894b0376 0x11f439141bb8362 0x1c9c32f88e305aa 0x1ebc2d183a7061a) (w 0x175c16885210a3e 0x199c27885d10cc6 0xb7a1d6c6670be6 0x85449f84d5090a)) (q (w 0x22457582130b12 0x15a417a801d010e 0x1694293858b0f32 0xc341d385ad0b46) (w 0x13c437d86530c32 0x11e432e408980c6 0xc34109858f045e 0x210c2b4865f010e))) (q (q (w 0x13c403180890eae 0x16263ca88488113 0x2262e882ed0112 0x198434881fb0df9) (w 0x24542e880890e4e 0x32406081b10376 0x185415a86208113 0xadc30e41b193ce)) (q (w 0x12d40d883f10daa 0x6ee1d483a7060e 0x29320fdc1850e79 0x12d42f9c9b707ee) (w 0x196c2cc871c8e7b 0x254e3d28a4c9297 0x12640ef84b10212 0x6a40d1879100f2))))) (q (q (q (q (w 0x28c143821292d3 0x1e9403c84b50212 0x30427881dd03b6 0x1cf24b4c08912d2) (w 0xea41d381b1060e 0x25b608481de8e7b 0x11fc25984b100f2 0x29344b5821509aa)) (q (w 0x1e642a484f10f4a 0x1cf42d685a50a4e 0x112a2a4c39b0192 0x324060854906ce) (w 0xe6c064854d0736 0x37c56f86668897 0x12d408486bb005a 0x7740ed87a500f2))) (q (q (w 0x2244b4839b0896 0x6c452444b802e 0x167429380bd0006 0x15f404782d511c6) (w 0xc2432f87230df6 0xe9c15e82c1061a 0x1f3406f40038752 0x7c3338adb057b)) (q (w 0x6a43a180028583 0xc3404789e08007 0x189430486190c46 0x1cf616a88e28a93) (w 0x6a42e880030a91 0xb043134003922a 0x2312001c1a30006 0xc3432f86fb011e)))) (q (q (q (w 0x15bc1608548914b 0x2f40438213045e 0x22941d385ad0a4e 0x17440ee805309e2) (w 0x2b7c06f42c18006 0x273c33387cd114b 0x20ea48ac7a503b6 0xe6c160483b811e)) (q (w 0x3042258003122a 0x5e00b80890192 0x1c7a160c2c50a19 0xea41d382c5061a) (w 0x229607788a48897 0x5c360496983b6 0x25ae087875c802f 0x214c0228b7b09f9))) (q (q (w 0x149c33e856913a6 0xe9c2d1858b0b5a 0x16943cc84d5060e 0x12c4183847f074e) (w 0x7400d8a45096a 0x69c06f801f0cce 0x6e4b5818f03fa 0xd3400d81611219)) (q (w 0x1aac3668613014e 0x15bc00dc01701a6 0xe6c0ad86fa82c3 0x59c2b6830d0dba) (w 0x1aba0adc02101a6 0x1ad4186839b0b1e 0x1d720b3c6b70d5a 0x18c010816702b6))))))) (q (q (q (q (q (q (w 0x5842c48017069a 0x6c00b834d05da 0xc340f4888282b7 0x1ae4348872700c6) (w 0x63c00d815b02c3 0x6c0d08017069a 0x2fc03d808a8037 0xb435d408b8cfa)) (q (w 0x6c1a6808a82b7 0x199a045c6cd002e 0x1f840fe80e7015a 0x2fc04581610d96) (w 0x63c00b834d0036 0x2cc05782128037 0x6c1be808b89e2 0xd34487401b802e))) (q (q (w 0x2b600b801b15fa 0x78c05f8b7f0c25 0x2b600b837d015a 0x34c19f88e7099d) (w 0x5c056808b06f2 0x2c0c44f401b8036 0x12c403c85f303be 0x32457e80030966)) (q (w 0x6c04480c10f4a 0x2241bc839b122a 0x5c00d80c10192 0xcb425a40178d82) (w 0x22619684b28037 0x118a056c3531195 0x39e16583f7030e 0x18aa0b0c30f0c61)))) (q (q (q (w 0x18ba0b3c7eb110e 0x13f20c3c7eb101e 0x3bc0a441a1808a 0x1cb2267c17306f3) (w 0x199c37b84fd82ae 0x176453586228adb 0x163e031867c8b13 0x19742f9c86108dd)) (q (w 0x23c04c80290bb2 0x6b2317c8c510f2 0xfe23f0c4f11376 0x12c4412811b0842) (w 0x36c06e88e50926 0x18023f0c4f30fc2 0x39c2b647eb86ee 0x55c38e456d81be))) (q (q (w 0x13cc3f08016901f 0x214e00f86108fc3 0xd5441c4883817e 0x220c32588879086) (w 0xa92441c67b0d5e 0x4c408d8421059e 0x8fc05f808b09d2 0x2404048cb89e2)) (q (w 0x166c17783388103 0x239e27885ec91cb 0x208c08d490d8736 0x243411e84b309be) (w 0x15b2487c30709e6 0x9722b6c39b09e6 0x1e342b58951101e 0x18c2b485230a3e))))) (q (q (q (q (w 0x245627e865a901f 0x1da440781570d15 0x1d8448a8355011e 0x13cc2b680df01ce) (w 0x8e411e82150cce 0x1b04333839b1106 0x232c069890f121a 0x15b627980170fc2)) (q (w 0x8b23b0c5d70ccd 0x1d440a081b901fe 0x14bc39685710a7e 0x48405384cd03fa) (w 0x1f8600f86208ed3 0x199c30587698ed2 0xd3450882a4901f 0x8fc278842709d2))) (q (q (w 0xb143a784549107 0x182c40786110d66 0x12d41ef86671106 0x1d440dc88bc901f) (w 0x144439685710b96 0x7c31086110a5e 0x293407e83f70c16 0xf7c05f8667101e)) (q (w 0x176443c48bd896a 0x22f2237c2d508de 0x1ff4183830b0612 0x2fc27980170cce) (w 0x9cc45e48cb8ada 0x14c3a4834f05ee 0x77c3a288490b22 0x225c1fb81090eaa)))) (q (q (q (w 0x12d43b0880f149a 0xb142c44273817e 0x214a2c4c74510f2 0x220c333860b0ed2) (w 0x199c2c487e08ed3 0x118c15787448b13 0x414258847f0b12 0x175c3b48a4d0212)) (q (w 0x13cc139807903be 0x6a40c780bf0cce 0x232c05f86670ffa 0x9ce2b684f3002e) (w 0x13a425a81310f35 0x76c0458079123e 0x13c411f827303ba 0x9ce2b684f3002e))) (q (q (w 0xb2c0c0842708c1 0x16261cd86be88c7 0xe8c31782ef1269 0x55c22884550526) (w 0x166c18581a9031e 0xbbe28885cb0eaa 0x192c35a83550b31 0x196c1aa894a8b33)) (q (w 0x11fc0c7866705de 0xc1c25a83df0966 0x13cc2cc84630352 0x276a231c1a9031e) (w 0x63c2cc88c505de 0xf7c259847f0352 0x2040298307096a 0x16242318a4d01ce)))))) (q (q (q (q (q (w 0xc1c0e1866709e6 0x1bc423787048103 0xc1c259847f0102 0xbbe0d4818f0736) (w 0xe6c231cb331091 0x5c17786c108df 0x15b413980d309e6 0x23fc08980de81a7)) (q (w 0x255c25a81090146 0x34c0ee81db00f2 0xe6c278856d04e6 0x1e82069c4f3002e) (w 0xb84146802500b6 0x1ebc13f83390676 0x231443c850d1092 0x1af2139c08f06aa))) (q (q (w 0x8f406f42ef873a 0xa3401485188adb 0xce419d82db05c2 0x143442487af04fe) (w 0xb6e047835510f2 0x194a069c0d305dd 0x7442eb8b87017e 0x1abc18681e900c6)) (q (w 0x18920e8c6fb0d06 0x22240f48519803e 0x63c333867d00c6 0x34c05f866710a6) (w 0x23c0f4865e8b33 0x18be03188c51112 0x1ce432346b5831e 0xe7435a87950ed3)))) (q (q (q (w 0x19ec18688868d6b 0x1ad4325c6b70c96 0x199c1cd81d10b32 0x1c620e8c18f01a6) (w 0x188a2ccc71f0842 0x7c01480250be6 0x1ad64be897e8be7 0x11fc25282810be5)) (q (w 0x176c1a6835109ce 0x17fc42487450e62 0x1d8428c830d09e2 0x17ce05f823f0cce) (w 0x1d8632f82db0e45 0x203e38b82db0cb1 0x6a43b0830d08dd 0x6a42f986670b12))) (q (q (w 0x13cc00b818f03a2 0xc3449e41d181a6 0x189403e859888df 0xb14345407d881e) (w 0xc3408587450c1a 0x11bc359407d80fa 0x182c03e86b70c22 0x4c408d83ff0842)) (q (w 0x22c11f84e9081e 0x1f633384f1017e 0x22e27985150215 0x13cc2b8851504bd) (w 0x17a41ed84aa87ff 0x38407486f307fe 0xc340f48b871686 0x1bec34186af0ca6))))) (q (q (q (q (w 0x6dc11643db89e6 0x2d3c3178151029a 0x7a4266810b0e7e 0xc343b4830d110e) (w 0x199c0fe86cb036f 0x1f41ed864b045b 0x5c06986670736 0x231203ec1d109e6)) (q (w 0x11be424875511ca 0xbd22ccc3551075 0x21244628591066a 0x1d6418683358eaa) (w 0x74403e85890d96 0x1f617786c101a6 0x1b0c0748275079d 0x1b1441286c90cfa))) (q (q (w 0x7460ad866681a7 0x742177c4f11375 0xb436c407d80fa 0x13a419f82128bd3) (w 0x8f4563433f89e2 0xb9c32f45f389e2 0x1ffc42442e78d1e 0x11d2305c4f10e7e)) (q (w 0xb4369461189e2 0x192e01686ce8c5f 0x1ace39083530ded 0x1ade31383530c31) (w 0x1c823b0c9cf0ccd 0x1bda3b4c65b044e 0x1d023ffc65b011e 0xac42ba42b7856e)))) (q (q (q (w 0x214e139865e9077 0x196c34582730ded 0xd941b0857c9107 0x14c183830086c3) (w 0x221e016866686cb 0x11ba45ec1a903b9 0x26c46248cb8136 0x7c031860f11cb)) (q (w 0x192247fc6670cc6 0x19e434d890d84e6 0x193c1b38516921f 0x1a5a48ac7c30dbe) (w 0x23c2374935805a 0x232a4b5c6491297 0x7c2eb898b8d6e 0x262e4c5861893b7))) (q (q (w 0x259c4f0c0e10a75 0x13c459049e78926 0x219203ec07d09e6 0x233c0c789eb8eb2) (w 0x194c37e800f148b 0x1f0e2e887c31196 0x14c4e1c9c303bd 0x15ac28f853710ca)) (q (w 0x22a229bc21b04ba 0x39c4168a6b831e 0x55c4ce86f710b2 0xe6c33384f30296) (w 0x194c10d808d0a6e 0x139a29bc39b0cce 0x2d7410a860113ce 0x63c442460189e2)))))))) (q (q (q (q (q (q (q (w 0xb2c0738859105a 0x18040a581570cb6 0x26c465834d06aa 0xb448a45378a6e) (w 0x245619180de8c03 0x1cd24cec0f312cd 0x14fc4e149e7855e 0x26c462852f00a6)) (q (w 0x85c4bf49c38bae 0x231402e805f12b2 0x270c0aa86190136 0x23de13d88f682ab) (w 0x86412f805f11e9 0x1cb402e8571042e 0x256247ac8c50a5e 0x194c10d89c3811a))) (q (q (w 0x9644ac4a718736 0x14441ef85e10956 0x8744ac4a73967e 0x240c36f4a798136) (w 0x2c861f884b4958f 0x20fa5a9c0630d79 0x18c3414b5d89e2 0x2542ba4b798dc2)) (q (w 0x9fc14683090aeb 0x25325bdc84d08de 0xd340ee84e7031e 0x13c405e846f00a6) (w 0x149c2ff85db05aa 0x7c309494d8a5e 0x18225c1c66716ff 0x2e1630c860d04e6)))) (q (q (q (w 0x9525c3c13101bd 0x9645a1425589e6 0x14bc28b853b0aa2 0x6860d089d29713) (w 0x205a4e9c4f31209 0x13a21d1c3070746 0x1e340d04817970e 0xf720d0c5ff118a)) (q (w 0xafc3a24b8b820a 0xd441a7857d0616 0x9405d850508de 0x37a5c6c06100ba) (w 0xe25c7c213046e 0x108441140398302 0x2d0c0d986b48303 0x231429d855103aa))) (q (q (w 0x123c06f46b58a5e 0xa407486b49047 0x23b22c7c58f0cfa 0x13dc0f085b707de) (w 0x142c04a83ff01c6 0x231429d872d0a4e 0x94014852f09da 0x199c2c7849d02ae)) (q (w 0x6e407f81f881c7 0x15c44be87510ab2 0x14bc462853b0e5a 0x1bc07181e182ae) (w 0x38e3338029093a 0x8945c488ed07fd 0x149c1a985170446 0x255c0d643ef8a5e))))) (q (q (q (q (w 0x6b21ffc849060e 0xbbc1ff834d123e 0x1cb410a821304aa 0x21c1f786b50a2a) (w 0x163c27984f1118a 0x1a1a12ac6670052 0x38c12a868b128e 0x199c2c4858f09e6)) (q (w 0x2e344a3868a81c7 0x163c031868709e6 0x1af42c480e30cce 0x1bec18681a081c7) (w 0x18c053839b03fa 0x21243c68b748343 0x78c03185ff118a 0x199c01480250342))) (q (q (w 0x141402e82f48343 0x1294140857d10c2 0xd441a784e708fe 0x1d14398878d069a) (w 0x78e27885ff1092 0x68607181a10cf9 0x22e297808b12b5 0xf6a0d0c1a10d79)) (q (w 0x8b6333839b045a 0x13cc116844d10a5 0x8b6333839b07b6 0x8b434781b70899) (w 0x7f433384f307b6 0x9cc32841b78736 0x6dc116c6e10d02 0x199c1cd80e30342)))) (q (q (q (w 0x1b32071c6bb1706 0xc1c424877906a6 0x231402981dd0f22 0x11ba0d0c08703fa) (w 0x89429641b786a6 0x156405e897d0dfa 0x77c0fc80530aae 0x6e429d80e101fe)) (q (w 0x1cb42b885270ea2 0x3fe0ab81cd0a5e 0x1d0443e82d516f5 0x1bdc390871d06a6) (w 0x29345c741f981fe 0x7e416580e70072 0x1bc27984f10342 0x2d740128029093a))) (q (q (w 0x68633386bd0736 0x7f43bc894d0d91 0x7e635e8087047e 0x1b1c0f080bb1299) (w 0xa40e686c90d7e 0x78611f839b0cce 0xb2c073803901bd 0x68c24e81e109e6)) (q (w 0x1bc11f84f10426 0x68417781f90d7a 0x6861cd80a28073 0x197207fc02901fd) (w 0x1c820f0c6f91296 0x21e43cc87690b26 0x20b403d812e84ab 0x12d412a83f107ee)))))) (q (q (q (q (q (w 0x78442480ff060e 0x1274333806f16ba 0x2e0c071803913ea 0x145a03dc39b00fa) (w 0x1ec32886ef044e 0x38c01c839b13ea 0x1d6203dc07d1706 0x3fe42488c50102)) (q (w 0x1cd4157880b0069 0x168c10a83a309d2 0x13b4288872d0a16 0x199c0ab844509e2) (w 0x2041094035869a 0x13c43968849042a 0xd40988018825f 0x13c4396821509d2))) (q (q (w 0x4bc1a6866702ae 0x20b200cc66702ae 0xb2c07388590102 0x4bc3ff814b1092) (w 0x2ccc1cd84f301fe 0x6841cd807d0032 0x1f401c807b0d7a 0x20b200cc0e31706)) (q (w 0x13c44904035949a 0x1de40db86cc8073 0x7e40fe86bd010e 0x6a423c407b96ba) (w 0x21f201cc03909e2 0x1b3435f8081861a 0x2d7a07fc39b0d96 0xc54149857712fe)))) (q (q (q (w 0x15c411182250636 0x2b4424850d0bfa 0x1bbc55883530a5e 0xe407f86e10dda) (w 0x254201cc07b0736 0x1b24186894d0176 0x17fc3c686cb0d7e 0x8fc10981a90d7a)) (q (w 0x199c278807b0072 0xb6c37540398736 0x1b2203dc6e10ca2 0x2d7432686bf05b6) (w 0xe6c01c866701ff 0x221c35d80e30032 0xe6036807e8033 0x37a071c2390ad9))) (q (q (w 0x36408d412f838a 0x6de1be83488343 0x1afc34a8a790d99 0x1afc465869483c3) (w 0x89621484e883f3 0x13c40fc8565069a 0x18c47241f989e6 0x19f435f869504ab)) (q (w 0x6435d86bd0736 0x15944cb80d28503 0x34e33384f309e2 0xa0600c86bd0502) (w 0x1aec00c839b03c1 0xc56084896683c3 0x253218dc4b50a66 0x1b2434a86bf0136))))) (q (q (q (q (w 0xbbe1cd824d05de 0x7e4363821509f9 0x199c279839b01ce 0x12c12580b681cf) (w 0xd3407380df03f3 0x29434a86bf1196 0x199c1cd8b7f05de 0x1af403e81e10d76)) (q (w 0x199c01682810032 0x27d44b5869a81cf 0x180434b41e18f86 0x199c0f0839b110e) (w 0x92e00f860e83c3 0x1824177c3551195 0x199c125801f0c32 0x27c44a5437d8736))) (q (q (w 0xdf429b869b0c92 0x56c33384f30736 0x199c073828103c2 0x154a073c0190d7a) (w 0x1aa434d86a706a6 0x1a4453c868283c3 0x240c08587268503 0x4fc0c88b5a86fb)) (q (w 0x23142a88029004a 0x5440a680630a5e 0x784140837d027f 0x78635e86670736) (w 0x2772140c02d158d 0xb401286df0322 0xa040a8814d0052 0x1a443ee867e8323)))) (q (q (q (w 0xa040a881910d1e 0x64633381e1126a 0x18c045c1e90115 0x1bea0f0c6790d4e) (w 0x4fc462810b0136 0x8544ac410b80c6 0x2314030802503c6 0x1e5434786830136)) (q (w 0x199c1cd81e10216 0x1b72030c1910d7a 0x22e031802d0116 0x42e10a82590c15) (w 0x18404580d30cfd 0x1a9a030c6bd0cce 0x206354869b0102 0x1bec39383531195))) (q (q (w 0x1bf404d88f48117 0x23dc45a40d39206 0x13fc06b84810b0e 0x7b42c885e1094a) (w 0x14443a283df06be 0x2cfc2508b4f14c6 0xc3437e86f7043a 0x26c5398720827f)) (q (w 0x5340a8813f10fa 0xc34069814b02ae 0xe6c04089db0116 0x34e0e680ec8117) (w 0x942c1828b0809 0x7c4210852b0dea 0x85c12f8b6709d2 0x16fc14882150432))))))) (q (q (q (q (q (q (w 0x1d14396834d0ae2 0x13c4424852f09da 0xa5c06986f7099a 0x34e1cd830d0cce) (w 0xba44bf857306d5 0xa4425284ab037a 0x212428887450bc2 0x1bdc0538b3f07be)) (q (w 0x34c0a5815714e2 0x199c1cd8155099a 0x41401d40a7861a 0x202c0e280df0012) (w 0x139c27481dd03be 0x34e278872d042a 0xabc069810b12b1 0xcd43a2834d00a6))) (q (q (w 0xc34053809b1196 0x22c34a81550d96 0x1af4333807d0736 0x56c00c80e700c2) (w 0xe7435d40198cce 0x66443801900c3 0x18203ec88700c1 0xca41804061805a)) (q (w 0x29e0cc88a88117 0xf7200cc0190d81 0x71440940d389e6 0x104436c40e795e2) (w 0xdc427440ed8dae 0xc2c15987448217 0x1c6c1a986f4827f 0x54624784b0829b)))) (q (q (q (w 0x218a00cc0190d55 0x4e422f415586aa 0x78627983d28323 0x26604c82890679) (w 0x37a0f1c1311159 0x8d457b8217830a 0x283c0bf811a8433 0x97e123892e84b3)) (q (w 0x37a140c3c31565 0x2d4437742898462 0x36c1fc428b8c2e 0xdae0bf80de8653) (w 0x1b421bec4f1132d 0x8d413343a3805a 0xfbe278896e87b7 0x1c9c32f81370df5))) (q (q (w 0x2343e943ff8d4e 0x1a9c393865f089b 0xa2e14586ce8943 0x13f606d80dd0319) (w 0x37a28ac0c91215 0x4cc438851794ae 0x14b6064826b04ce 0x1a8a29bc02d13a9)) (q (w 0xa2413345539356 0x155e438828993fa 0x6322acc0670c95 0x2c2c382456d8f4a) (w 0x37a053c4f1014e 0x9ac099857390e2 0x25622c1c2670486 0x243433c45878136))))) (q (q (q (q (w 0x143c2ee45898b0e 0x163e278852f10f2 0x37a2c9c4f11371 0x235c06f45b782fa) (w 0x32443885dd93fa 0x182e39489d08c03 0x1a0609981c101bd 0x1ad601689d51189)) (q (w 0x564307808d0c11 0x4bc272475193ae 0x1a623b4c4f10842 0x8430d47c394d2) (w 0x41457047dd8da6 0x270c32647ff83be 0x202e10a82490d2a 0x94a409c0c904d5))) (q (q (w 0x94c0e083ad0452 0x17441ce86bd0453 0x7441cd80190182 0x4e45088460875b) (w 0x9ac06085d1075a 0x7441cd801909e6 0x1ff400c880b1026 0xeb600c86671026)) (q (w 0x1af428b85d10451 0x7441ce839b1016 0x641d681890266 0x199c1d681890ffa) (w 0x23446242298032 0x1a543268063075b 0x2a42405c2490cfa 0x262c307481394ae)))) (q (q (q (w 0x214e064850d058a 0x204c2e8888304d6 0x203242cc6bd1016 0x144437a86fd0bde) (w 0x1744441890f1196 0x85442c81330a2e 0xe6c1ce86bd1016 0x1a742c386f090b3)) (q (w 0x199c10a822910b2 0x8a60e8839b0032 0x1494173830d08c5 0xe7435e86670eaa) (w 0x6401188810736 0x9a22c3c6c103a2 0xdae52b80c106d6 0x21661cd89db121d))) (q (q (w 0x1af41b582650312 0x199c2c386c1073a 0xdae11481d10032 0xd3428682c51709) (w 0x3240c6813509d2 0xe6c44184f104ce 0x640e8866704ca 0xdac11480191102)) (q (w 0x214c13345878d82 0x217c2e888539106 0x22b61cd839d0d7a 0x1a1434e82550de1) (w 0x8a41b58587115a 0x1af400c86670736 0x29a114c1d1073a 0x164c11440a794d6)))))) (q (q (q (q (q (w 0x1af440580188453 0x9a212ac1d1073a 0x3244af436b93f6 0x9542c3c26704ca) (w 0xdaa12ac2290032 0x295c1b5c0c11522 0x2192405c0190b27 0x22b634d865316f2)) (q (w 0x199c3aa85250b12 0x7441cd880b073a 0x1f1c0534589842a 0x1624342869d0e12) (w 0xe6c12a880b0ba2 0x1af22c4c21503a2 0xe6c2e8839d10a6 0x195411080a690a7))) (q (q (w 0x1a1434e87090f8e 0x16241cd85d110a6 0x74411482551016 0x11ba053c0190cce) (w 0xd3410985d7010e 0x180456081130ed2 0x8d433384f104b2 0x1b82114c019014e)) (q (w 0x8a4116425584e6 0x7441ce86670736 0x1b0400c80a710fe 0x29c11a85868453) (w 0x185a114c2290032 0x32400b8259803e 0x11be144827389e6 0x6405386670452)))) (q (q (q (w 0x22b2053c1d1073a 0xe743aa852511fe 0x29c52c88810736 0x7441ce86bd0032) (w 0x183416886188453 0x1d143aa82c50a4a 0xe6c44182d18736 0x1fac25a830700f6)) (q (w 0x8d4440839b073a 0x149418682e68b0f 0xe6c441875505a2 0x161c12c866705a3) (w 0x8a45078185021a 0x29644408667073a 0x8a60e88019014e 0x1ff2173c185141d))) (q (q (w 0x29c52c86670452 0x5c11642298032 0x9ac13280c104a6 0x36406d84f3030a) (w 0x1c8405686f6845b 0x162605686268b0f 0x1862300c2c50e89 0xc1c2c386010b12)) (q (w 0x43425884b508fe 0x30442f826b042a 0x8aa2c3ca590736 0x216400b826b021a) (w 0x8b42c385d109e6 0x8ae52c839d0736 0x1ba43b4cb570c2d 0x8ac3f5c6510dde))))) (q (q (q (q (w 0xe6c1168a590b0e 0x251437b422b873a 0x163c4fc45878d16 0x7c31386250b12) (w 0x186418686008b13 0x2042c385890df6 0x1af410a87550a4a 0x1942040c87f10be)) (q (w 0x20433182d104aa 0xe6c1ce822d0456 0x29c52c866703a2 0x94a040c2290032) (w 0x9ac13280c1002e 0x2043fe422989e6 0x6433380a714b2 0x1824177860e8103))) (q (q (w 0x8ae2eb80a7803e 0x6444085150cce 0xe6c440866701fe 0x8b600c808103a2) (w 0x1ea12ac4f111e5 0x37c12a8667045a 0x2204593826502fe 0xe7404080190736)) (q (w 0x232c4b5422d83a2 0x8b44af826484ab 0x6459382670192 0xb4612c8668845b) (w 0x29641cd80ff0455 0x64040822d1102 0x2964168866703a2 0x640e8839d045a)))) (q (q (q (w 0x5c2ee40ff8d82 0x95412c401789e6 0x8b60c7809c8457 0x1ea115c22b0bad) (w 0x8ac00b82d196ba 0x2042c985d10a2a 0xe6c07f8019073a 0x884522401783a2)) (q (w 0x194c37e8587801e 0x161c34c45898d36 0x162412a86510dde 0xe7404085930ba2) (w 0x7441cd80ff0032 0x7441ce80ff08de 0x164c12a446f8032 0x8b403d45878efa))) (q (q (w 0x19443778699001e 0xe742c985d10b0e 0x7441cd80ff0032 0x16dc24f422d88de) (w 0x8b4139826b13fa 0x3fc00c839d002e 0x163c307401783a2 0x259c2eb801f0c4e)) (q (w 0x217c1358215020a 0x296406d80c110fe 0x1e44838604845b 0x12d425881df0932) (w 0x36406d810d020a 0x9ac139825288df 0x36406d846f04ca 0x76c001822a84e7)))))))))) (q (w 0x36c2798229020a 0x9cc52c85d101b2 0x8aa001c39d0736 0x8b42e8800305a2) (w 0xe6c1ce801714b2 0x74407f80190102 0x7 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(1,67708073929986562555887663),(5,6973684499365963677840),(6,11208425609),(7,563003283695091741),(13,1121523865598214296),(17,139104932995265),(25,6494028621053070286984),(26,8486344547653704319144),(28,7969957310229080383636),(33,34456525915544701768908806),(36,1032498818955813392054854328346),(44,4464580488031405129753),(45,213858702778378),(47,27179474962),(48,14967037999),(61,599228873367202128763378384943),(62,14967038126),(68,1121530462667980952),(69,136903627317398),(73,213858971246598),(75,13577366650333239771184),(76,12765628835850292445195),(78,16309280946),(83,460560848034225626875647680559),(86,4612208489316785807420),(90,8117288054694580748432),(105,15503974566),(107,222104838832168),(113,139100906021032),(115,76473708765686720051503283),(118,8855491110951476633678),(120,130857387286697),(133,9335178530960946200733),(146,47189460052425859839010432891090083866),(151,134702188298408),(155,1414199008578461725),(159,436900846740561993),(166,9298212975316300472413),(168,136905507012789),(169,13577348635934796931113),(170,12765628837499559862301),(173,1687599),(176,83569393999959),(179,1116992773347090489),(183,9150670557827942441133),(192,1139543212849717435),(195,1116998270905163831),(197,4612208486017445404701),(200,8892402627795351896237),(203,136355885326525),(208,15704899753),(216,1080977169931051089),(219,9298285036216457068698),(221,871585050889885856991388876892),(225,12013764757),(232,1687726),(240,15571149023),(241,133606435250349),(242,133605629583541),(252,76472675473257231524511897),(253,9187564047073396924585),(267,1085473625149415596),(268,5132063721132004198084110181605548),(271,14020088512500382261301),(274,76473782543654718270832812),(285,85771571027996),(293,102264245534767),(295,864795044787683484),(298,56220806433132101080146007),(300,117657408553007),(303,626473226892803397596241887405),(310,36271058496239748084465688),(320,13355960682153648021583),(321,27506272503543844001349638),(323,869298644482097320),(324,106115422814368),(325,623986464931942240291557982294),(330,4612122917624391098390),(336,100949253964441708053258310),(338,1704143),(339,1085495067505451184),(347,563003285842812945),(348,37783101309054662545375249),(350,8781519474431224045740),(352,508960090515800081),(358,8892402629996791070865),(365,4243188037800205606941),(366,34457559077345613054541842),(371,1139543209829425321),(373,1085473625216540847),(375,3579091738698243858461),(377,4243215057748501389391),(394,8929273572655464087721),(397,76473745542053789032677545),(401,8966153548354599370920),(404,131957033582773),(410,3579091738698311196694),(411,481935743771099215),(415,76473265958251212253388978),(418,1126021967399051291),(419,999920078253678749),(432,1837521980522823709),(434,14429134871),(437,869293695404581017),(444,1071957328440713385),(446,133605629575350),(450,508960090381549647),(451,1139533316036722861),(452,309521584070549423607305682969),(465,119860592590895),(470,51681006166038),(482,37783138180027561815023688),(484,13208413754460270772294),(487,4243233078744483151910),(493,139101174456480),(499,7261402250730260869058943500255270),(501,37783396483989687744757812),(502,33853797224871843798024232),(503,133605629599925),(511,94909975115774106667286648),(512,309521584070648513799190675530),(525,37783101318056363772248104),(526,1020120928945452853645913292880),(549,871584749912597876765476184081),(550,172631714652189),(551,63145794036037720617211347521329856569),(553,8302034753246746648721),(561,8265123215509063188568),(563,7708172398800109287982643586490397),(565,522480785271013458),(572,9298285049412207411378),(580,15772114990),(581,7626493056676983223126425174900808),(591,8855306445777454497936),(592,11585690321747621150840),(593,517972787932676170),(596,138552290541615),(599,1139547611231748312),(615,1071957328373555345),(621,1139548710609158337),(625,9335178537559559864540),(630,3473502),(635,213856219643910),(636,128655813992622),(637,216055242899462),(638,1080963428250927248),(639,213308745809960),(640,34456525915544702910005266),(641,139103120883931),(642,224851335921670),(643,224853617901608),(644,3449143),(645,3481969),(646,53332622934096),(647,3547451),(648,3383390),(650,132504104411281),(651,869289297358069913),(652,136349106503727),(653,3514653),(654,3547421),(655,3383583),(658,3514655),(659,3547423),(660,216057524879400),(661,218256548134952),(662,106113409425553),(663,3539038),(664,157240296980506),(665,139104933011672),(666,218258695880776),(667,927843788289073179),(669,51680268116006),(671,3547439),(673,34456378341592113233592347),(676,5030636810576841590911935726673936),(678,138552290705532),(680,3547447),(681,8855274904080005603375),(683,106115422748817),(684,7600882801222917734447),(685,3383611),(686,166580038623282),(687,3039547),(690,1126030764498436270),(691,9298239945236414078993),(692,157236001693722),(694,72542670462360651144954000),(695,138555110088927),(696,3547457),(697,869293695673041041),(698,27506161791550352840015878),(699,222656742391880),(700,414381198463688726),(701,15101255830),(702,224306009833544),(703,25995004526041467670028294),(705,139101174235281),(706,3514703),(708,41875732727014238193654311229231693914),(709,3383639),(710,16712081639),(712,3514711),(713,106114147655833),(714,3383643),(715,2842911),(716,3579091738698310721558),(717,3514715),(719,1004416526021509136),(720,3357699279667998572614),(723,436897547735482390),(724,13023964328121953026096),(725,100949254004974105169363023),(727,842273747176325286),(728,36574286196931022469922886),(729,3449191),(730,3481959),(731,869293696008650897),(732,15772401871),(733,3383659),(734,3416427),(735,3481963),(739,37480832969660159670714408),(740,74962293218733705947119784),(742,37783212016548400826384464),(743,3088753),(744,1135030266030686301),(745,1139548160517701813),(746,1126034063570198711),(747,122605210910767),(748,3416435),(749,3449203),(750,1085473625619103904),(751,11585118278274758623261),(753,1697925786780926012),(754,36574286124868480227016760),(755,15503966415),(756,131955220676655),(757,2535600816102142060207824680845337),(758,9224353924940186402972),(760,3121246),(761,9335137991417541386413),(764,16108069098),(765,5111781311226268831380319266767016),(766,563013732344250460),(767,3440734),(768,508960090515767313),(769,136905506881717),(773,7464540821924799542774677616590865),(776,16376553695),(791,123159127523375),(805,117661569302575),(817,100067236249654),(818,2629919),(821,8264925050529462878257),(832,103915862761640),(857,9298239996914467348573),(858,7600896313667241762838),(859,9298140877039728304144),(916,9150621011627119288416),(917,9150621011629736509529),(918,51681409073200),(919,9150666047626010296409),(920,3449209),(921,16778674290),(922,193520556769360),(923,13872496542763753201752),(924,436900847009071133),(925,137454457462991),(926,12765709912188457246749),(927,544999332895195192),(928,68725987041360),(929,2891870),(930,53332622901328),(931,194067829317658),(932,8855473062466563088465),(933,544999333566332984),(934,136355549921511),(935,3022942),(936,72542412068313880431288347),(937,8855419025868775497821),(938,3506270),(939,2351198),(940,12282380311),(941,12987016787982040104977),(942,1425425),(943,136904768675993),(944,13825851536),(945,1139548160853393643),(946,37782916796577930048897084),(947,3514721),(948,67707741753469854873731101),(949,132504104542368),(950,1139516821281800360),(951,3579082731499056414746),(952,1135029709966098510),(953,28413151371721600211050522),(954,3416379),(955,2580767),(956,86322065391674),(957,869298093786661009),(959,9335178522163108225184),(960,3481903),(961,7140032177226189398194071995662423),(962,36574286156372784414244886),(963,4612203994514123972702),(964,10588949044705714552854),(965,1292563883072208918),(966,3449175),(967,3468384250458057949206),(968,9298280528216635924659),(969,869298093920985248),(970,9150593984536427307062),(971,2892119),(972,3416445),(973,128105185640615),(974,106114953126063),(975,9298028306845622304814),(976,213310893555784),(977,12953551021),(978,12953542829),(979,1121529912374952103),(980,132504104698031),(981,139104194642139),(982,138005421367527),(983,3416411),(984,9298028305192797995054),(985,128105185681580),(986,136904298733721),(987,1085473625686253728),(988,103916131229862),(989,8818412965877379375279),(990,8523265060698026549423),(991,1753183),(992,8929260079443331440723),(993,963872585308356635),(994,136353267253343),(995,1008926173768187931),(996,74962293218737005958398120),(997,138005152481459),(998,1071962826468614313),(999,1035930179346415643),(1000,309520072913288418322635251741),(1001,1414199006430732314),(1002,76171219038350535755694252),(1003,106115489964192),(1004,1835103),(1005,1855549573910167608),(1006,123159127916640),(1007,995415377369866427),(1008,131951059927087),(1009,138555110080629),(1010,233649442512934),(1011,15704998065),(1012,1071985366658310310),(1013,76171182081800993336590422),(1014,76169447916702588443394204),(1015,9298244486775166017692),(1016,37783101309053561691414554),(1017,1589837195895308344),(1018,1666466560019808306),(1019,1139548159443116093),(1020,1139543212648267957),(1021,136352327213111),(1022,123154966773807),(1023,7121285486199533019286),(1024,11585073225236054728730),(1025,51681073520690),(1026,56826809247259901320677718976149127238),(1027,9298248997517256466510),(1028,9335178535359059861691),(1030,14020088508102268911676),(1031,599233706930433094748400738351),(1032,133605361377434),(1033,869298643206906009),(1034,127008023118031),(1035,9335178522162772738216),(1036,136903694622889),(1037,233653469536330),(1038,1135039063265075407),(1039,1085498367181308111),(1040,16175079631),(1041,1121531013698519208),(1042,130857387344046),(1043,8855306449626147848336),(1044,1121520017173307542),(1045,136904298971351),(1046,1035928531555958952),(1047,12953428128),(1048,1139548159779496031),(1049,137453719216223),(1050,129207516135631),(1051,12986944728738600509465),(1052,1292586425678266456),(1053,240185758052304044438235201542),(1054,157236001456153),(1055,137455262458039),(1056,16308986039),(1057,1288079527045947421),(1058,130857387352239),(1059,4612231017210527285304),(1060,53332622934104),(1061,423388948615282714),(1062,563003285842837578),(1063,27506161805062804009533446),(1064,391846156889727001),(1066,1693488158186733656),(1067,8892402629997260972201),(1069,1121530458439622807),(1070,157236270161942),(1071,106115489833113),(1072,27506272503542194532073478),(1073,12765628834750780792861),(1074,1288081174434127894),(1075,436896997308579865),(1076,133606636503227),(1077,3468384250458058186778),(1078,136905574195431),(1079,12987052816779059101721),(1080,106114214789265),(1081,73148498426729119549366446),(1082,139101174235293),(1083,2580574),(1084,3407966),(1085,563003286044213277),(1086,68725987041368),(1087,106115422724249),(1090,51681006338074),(1091,1425487),(1092,423369154989801494),(1093,4464535452035131523097),(1094,137455128600798),(1095,123708011675801),(1096,14899929177),(1097,623997346814237134598085951662),(1098,563012083009732702),(1099,136904701575337),(1100,1126036812349235381),(1101,1855611147165466704),(1102,172629432950834),(1103,131957033582759),(1104,76171514204273412018692263),(1105,1117015867790123191),(1106,7121285486199264608423),(1107,138555244347635),(1108,423371354281492506),(1109,14497275927),(1111,1612380482799722594),(1112,130856984903887),(1113,1842040971433844776),(1115,186368428949510),(1116,1288079527045734425),(1117,76473413581743947922235564),(1118,133603213631638),(1119,999917878961954969),(1120,100617260769449),(1121,16779206773),(1122,6308446230),(1123,238048629981240),(1124,12953321533),(1125,3579091739248268337211),(1126,1085498366040080493),(1127,86749614598901636686118972),(1128,51682885189657),(1129,137454927306861),(1130,12281339927),(1131,1085473625619144864),(1132,4612194984016132948048),(1133,111225787599529900205940815),(1134,139103993340111),(1135,113261911916591),(1136,16711876725),(1137,1558314196654506013),(1138,51683153895446),(1139,8228229744959870615708),(1140,1855602349998587996),(1141,3039579),(1143,14020088509751939129436),(1144,15772483815),(1148,37783211944483109401722940),(1149,114852565094406983399596124),(1150,114857177329899200748290108),(1152,226503757856816),(1154,1135039063466533051),(1155,133603213631654),(1156,7969804175746853445768),(1157,132504104468625),(1160,137454725947614),(1161,1540294300318351379),(1162,8966153548354129592488),(1163,137455128633566),(1164,1139548160517701805),(1165,139103993299117),(1166,139104932921525),(1167,1139547609687875765),(1169,134706416558269),(1170,9335178530961013186717),(1171,136905372663977),(1172,9298280542513844240600),(1173,130857656107195),(1174,1288081174165667865),(1175,626473226892803397595906343085),(1176,106115422879917),(1177,8966153550553756844200),(1178,113262180384815),(1179,9335174031211019157681),(1180,15571149007),(1181,1121528814004191399),(1182,34156139337734042256015377),(1183,14020088512500852293692),(1184,1842034374364004401),(1185,106115489833105),(1186,1288079527045980215),(1188,4169450606599229603919),(1191,34155991763781452579602449),(1192,12618090910408166268950),(1193,869297544702091432),(1194,15975704559553589149743),(1195,139104932790453),(1196,51681073520666),(1198,12953550897),(1199,1080961229026295952),(1200,1135044011537268916),(1201,133606636609758),(1202,133606435176655),(1203,1089973376687440038),(1204,7121285486199465959596),(1206,128105386942614),(1208,133606435250398),(1209,14497276111),(1210,1914157942321053744),(1211,224854087524358),(1212,136905574064281),(1213,14020966716625669070901),(1216,106390084321065885277839377),(1217,9335178535359059763379),(1218,130857790431454),(1219,106115020095645),(1220,128108541165735),(1222,15973802023),(1223,134706416238771),(1224,15704998057),(1225,8781704147854872199343),(1226,130857656107227),(1227,137455262449846),(1228,137455397134517),(1229,16309248181),(1230,8929264565456209346729),(1231,137451437211762),(1232,1121530463741853864),(1233,8929260061856581927062),(1234,139104530317534),(1235,139104194748638),(1236,37783101309056310470483994),(1238,111829918476942290041921591),(1239,129207516127419),(1240,15772377295),(1241,1878064824006098994),(1242,139103993315535),(1243,132504104689837),(1244,1126032413765877934),(1245,139105000169715),(1246,76473782561672416254722225),(1247,137455128527055),(1248,8486511180284925698087),(1249,51681073520669),(1250,1630366294275350631),(1251,14020088509751939129404),(1252,13651113095330943262770),(1253,1080994768090366118),(1254,113259361976367),(1255,13825605679),(1256,13577312602188029493265),(1257,1135039063265108155),(1258,927843788289327131),(1259,1080966175620202523),(1260,12987070831177568550941),(1262,563001634830377010),(1263,15705022650),(1264,91815529545775),(1265,309521584070562936609103634461),(1266,9335169526511208620205),(1267,193528073035864),(1268,1134992874514653275),(1269,10552361866756515913757),(1270,9150287705671201398812),(1271,9150566928848098377817),(1273,119857236893723),(1274,1135026963334570077),(1275,8929278042715825545322),(1276,9298248963432396005392),(1277,12081045672),(1279,76473782561672416254722220),(1280,306291019551222706700885046178518775087164),(1281,1139516821147615392),(1282,1121530463741853863),(1283,76171514204273412018700455),(1284,1585329197751697487),(1285,13577348635934797389872),(1286,111225640025577860217970735),(1287,139101174456496),(1289,1004422028345139366),(1290,229255423025250),(1291,104576031423286146071388186),(1292,137454457438415),(1293,131407277580456),(1294,9150422813659485626426),(1295,9150404799260976144438),(1296,103915929870504),(1297,1008923974476701785),(1298,1117015863091470423),(1299,16309248178),(1300,106114617516192),(1301,1117015867252736089),(1302,7896134288640320413774),(1303,134702456807590),(1304,14899396694),(1305,117660026454168),(1306,12953452717),(1307,12685050024),(1308,139101174358189),(1309,1013431976714764369),(1310,139103993315503),(1311,7969750132551123632272),(1312,132506252353583),(1313,9261355500028149792934),(1315,76171514199768713148104873),(1316,106115489980583),(1317,1044958273214808153),(1318,842273747646120104),(1319,4464634545523806421080),(1320,8486321995566612815926),(1321,14698610903),(1322,15503909071),(1323,106115020071065),(1324,106114214731921),(1325,139104194642107),(1326,139104396075230),(1327,16980582643),(1328,15503843494),(1330,129207314809039),(1331,1117027410715844795),(1334,13208386729564038815782),(1335,139101174407344),(1338,15906717882),(1339,824257699600760999),(1340,563001636575256635),(1341,133053592060083),(1342,9298194954321929101383),(1343,614091106047884545612613812392),(1344,13023964328121953124412),(1345,9187577558970112794791),(1346,1139516821281865896),(1347,9298285036216658911388),(1348,128655813984432),(1349,9150666055327893749926),(1350,15503581350),(1351,9298276032309361516649),(1353,106115557032093),(1354,74961702850856957110386840),(1355,309521584070576449057320304669),(1356,133606636503259),(1357,134156727541941),(1358,136904768463029),(1359,8265069165717538734161),(1360,1121523862846480534),(1361,15503646895),(1362,114852565094406981989916701),(1363,1121528264047394984),(1364,100617260769455),(1365,9150675058121249792105),(1366,309519165923789314619617968145),(1367,1062225701984066208323351543830),(1368,9298249001915302977622),(1370,139104529866933),(1371,132504104591533),(1372,8892272009660383592600),(1373,106115557187752),(1374,1008928926641356951),(1375,15704957102),(1377,132504104698025),(1378,118209782366361),(1380,137454054768859),(1381,1071985918629044411),(1382,76171551124784806737887406),(1383,9298280512273448837289),(1384,123708011675793),(1385,309519165997517736970058792977),(1386,8966153550553756868782),(1387,133049296560245),(1388,74962256325246106606100648),(1389,106115422871725),(1390,9298249016208954138736),(1391,869297544567840935),(1393,122060556427451),(1394,106115489980585),(1395,137454054662319),(1396,137453652009114),(1397,224852074258438),(1398,1914091971019407408),(1399,7121285486199533084817),(1400,76473708765686720051503284),(1401,103367622207080622914215958),(1402,76473561182700542774075564),(1404,1121520016837755031),(1405,136904298930327),(1406,1135041808822624435),(1407,1878064824006230066),(1408,5132063721132225743661129644015793),(1409,1040434330542112918),(1410,130857387352233),(1411,4612231017210527318076),(1412,11585379470010715684887),(1414,9298280542513910939817),(1415,137454927175895),(1416,137454927143119),(1417,9298280542513239851177),(1418,123708011577497),(1419,11437499272096421175318),(1420,1139513522210095258),(1421,100617059377302),(1422,122609975640142),(1423,8486430115490425069607),(1424,136905372786904),(1425,3948017612972643278870),(1426,1139547611365474472),(1427,139101174472872),(1428,16175136999),(1429,139104933011688),(1430,8265123242997524987979),(1431,1139544861982597307),(1432,117659959230487),(1433,123159933321309),(1434,837755298705260571),(1435,963872585039691799),(1436,139101174407328),(1437,1071978771064684591),(1438,8892402623949275529263),(1440,119856431841327),(1441,1396163716999208998),(1442,133050571571247),(1443,14899929111),(1444,129204697292968),(1445,837770148085809267),(1446,7895909093815544946774),(1447,53330676514872),(1449,14361747479),(1450,9298262498974652268700),(1452,1085495067438227601),(1456,13651108587333000773682),(1457,100611622592538),(1458,9335174029561080225960),(1460,4612194976866689835055),(1461,1630362445917413455),(1462,8929061901823508865193),(1463,12282282007),(1464,194072191393821),(1465,616566985941803192001534238888),(1467,9298248970029465772060),(1470,119855156830301),(1472,6899906539617705623720),(1473,1425552),(1475,15906275496),(1477,130857387303081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1950159,get4 s1950159 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1950159 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b0200bc17f04c9 0x222001c6670006 0x239431640198926 0x15c19a40818c6e) (w 0x9642eb80ff861e 0x7c3034229873a 0x99c06282290457 0x9241d0813d0006)) (q (w 0x8b607f86be8453 0x60c0be801901bd 0x661328267019e 0x9ce37d85990cbd) (w 0x3fc32983ad0d35 0xd5412a40818102 0x20402b86290c6e 0x194439c86e085a3))) (q (q (w 0xe8451582d1066b 0x33c57785ec85a3 0x11be278826504ce 0xb461d082d1046a) (w 0xe8409e80030101 0xbbc31b40818736 0x20459b80570c52 0xe6c1d0813d0006)) (q (w 0xc6c1838335073a 0xb4411a8243164e 0xc1cd839d0452 0xb4400c83a1027a) (w 0x8a41ce813d0006 0x33a00cc3a10736 0x20613382650312 0x1b7200cc0190d55)))) (q (q (q (w 0xb4114c633063e 0xbbe0d281dc85a3 0x1a9a19ac0c50ef5 0x640ad4587863e) (w 0x27341ce82588033 0x1a641ce86968b1f 0x191418f87268bdb 0x19a618f86308c0b)) (q (w 0x1bbc39ccb710ca1 0x1dee14b839d0bda 0x56a3becb710dbd 0xe842e883a70ef6) (w 0x161c316477b8666 0x28ac1ce82d08b0f 0x202e1d0813d0006 0x27ba429cb1d0d9d))) (q (q (w 0x21661d08a2b0732 0x1bba440c02d10a5 0xe842e88399169a 0xe6c1ce86e09107) (w 0x275441e48819102 0xd9c32f48ad8c66 0x193c1b386de916b 0x163a479c02d11db)) (q (w 0x20f4303458f805a 0x92c04d88f5803e 0x4f4001858f0eae 0x4bc5b9458f8742) (w 0x4be25984b502fe 0x175a47bc89901bd 0x99c062858f8b1e 0x1c841b3865a8baf))))) (q (q (q (q (w 0x240e47983a691ff 0xe8409e800302c2 0x214c50486c682c3 0x1b820b0c1611106) (w 0xe7431b85d1106e 0x4f400181610736 0x17442c441618742 0x5863a181608b13)) (q (w 0x1b7c11088cf10b9 0x27a401689350c9e 0x7140ee8053054a 0xc1c40584b301be) (w 0x193a41bc9e9074e 0x1df649a802d0efa 0x19443e1804901bd 0x27a412a85ed0dde))) (q (q (w 0x16943be8297073a 0x5f40188161106e 0x9942eb8081019e 0xe8409e800304ce) (w 0x1adc3ad86b282c3 0xeac1d381b10736 0x273c1ce806a8baf 0x9940c1810503be)) (q (w 0xe8409e800302c2 0x11be062846e82c3 0xe9c183812f1455 0x9941d086cd06a6) (w 0x191418786ee825f 0x994097856c8bdb 0x56c1cd839d0d7e 0xe8409e800302c2)))) (q (q (q (w 0x99c0ad839b08de 0x5841d0813d0006 0x11be0c486c6825f 0x772359c8b50e4d) (w 0x1d0c097483780d6 0x18cc02b8852825f 0x175a429c0bd005a 0x273c1ce8a2b0e86)) (q (w 0x414086890712c2 0x36c1328183030a 0xe8409e8003025e 0x2af4259412f82c2) (w 0x5860e081c903ba 0x175e51688ed074d 0x4ba2c4c3a10b11 0xc0b080df025a))) (q (q (w 0x58609783a1027a 0xc44082ed00d5 0xe9a440c3a1027a 0x1d0c44089e91016) (w 0x4bc12081c103ba 0x1d0c42c89029103 0xe8409e8003116b 0xe7c176877a9207)) (q (w 0x91448183331016 0xe840b0888101be 0xe6c2c44161825e 0xc0e088368b13) (w 0xe7409783a1027a 0x1c4055480b82c2 0x1a6432887c310ba 0x4f400182550c6a)))))) (q (q (q (q (q (w 0x13542fb851d0742 0x17b425988cf08fe 0x4f400183a7060e 0x1c609782150742) (w 0x1a6228ecab908c1 0x1c412a86ef0e72 0x37c12285d10b12 0xe6c1ce812f0742)) (q (w 0x1dea038c80b02c2 0x1afc54985d104aa 0xe6c1ce80711456 0xe8409e800302c2) (w 0x1c60978abb025e 0x9aa0b0c4f303f5 0x16260c181fb818a 0x12cc25882fb12d9))) (q (q (w 0x1ce62c489ce8bef 0x4bc11985890b1d 0x58447f458980e2 0xe9c1d582b5055e) (w 0x22840ef41618bae 0x214c04381b68b1f 0xc0b085ad0a4e 0x13c40388589027a)) (q (w 0x28b20b0c3990742 0xe640b081b7805a 0x1afc1d0813d0006 0x175e10481da82c3) (w 0xe9c18384b50212 0x4bc06c80db04a6 0x1c40b0858913d2 0x1e6426a84a88ef7)))) (q (q (q (w 0x17dc23f877b0b4a 0x58419989e9073e 0xe840388589042a 0xc3c4244161825e) (w 0x4f400186370dc2 0x2b22fbc3a10ba2 0xc1c2f684b308fe 0x1bbc45c86608bdb)) (q (w 0x17b4424477b8c8a 0xe6c1ce85d10bee 0x85409e800302c2 0x58609783a10b12) (w 0x22d22f6c8f31091 0x162409e80030666 0x2dda2fbc1610742 0x241c02982730b32))) (q (q (w 0x103c42b810903be 0x16943cc84d509ae 0x12a41d085d1074e 0x36c12984f30746) (w 0x16242fb807101b2 0xb44097821502c2 0xe840b0813d0006 0x8a415a872e80e3)) (q (w 0x4be1d083a70752 0x17dc2e880710e86 0xe842c4813d0006 0x424519407182c2) (w 0x202e0d488368bef 0xe742e88a2b1091 0x16240b080710736 0x1c61d0813d0006))))) (q (q (q (q (w 0x37a0b0c5d11091 0x1ee44b34589834a 0x1b7c07684d690a7 0x1bb455884d49103) (w 0x4142eb48b58dde 0x774290853091e7 0x1aaa024c08d0092 0x6a00cc01900e2)) (q (w 0x20e442e407187e2 0x314134453186a6 0x240e21e8a989073 0x15c1a2c3451189) (w 0x243e062890a921b 0x248615584ef1219 0x251e0ad834d055e 0x1d124a5c4c30681))) (q (q (w 0x12924a3c849128e 0x17fc39885fd088e 0x1a5c29886d0888f 0x25364a38b7c8a63) (w 0x53437b81591559 0x256e26683530d6e 0x1bf24a1c2491285 0x251c07f8849129a)) (q (w 0x251e18782570032 0x2436424834d1219 0x24324a6c30f097a 0x42c067490d861e) (w 0x99c132817d026a 0x122e174848a8217 0x293c15f82910e62 0x1d1442485ff07c2)))) (q (q (q (w 0x97e06e825e92d7 0x25324b6c42f0ec5 0x251e4a382570032 0x229a4a6c4bb12d9) (w 0x10dc495496d898a 0x25f6577882c92df 0x1fe413380af0101 0x293410980df157e)) (q (w 0x8d425f802304be 0x8b64a3822c84bf 0x60c06783710449 0x89606c826704ca) (w 0x19421b8c371068d 0x5fc0078265048a 0x1fe606f86ef0d32 0x229a29bc5370179))) (q (q (w 0xad43a249478986 0x262e11686bc92ff 0x2f428f88e914a5 0x20441a08087069a) (w 0x64261830500a6 0x33a474c98b04ae 0x94c13382650306 0x245a4c5c0d901b6)) (q (w 0x21741d149ab8982 0xe9c2d68527126a 0xc1c4e780c50ba2 0xc141fc8053096a) (w 0x20b40d280df105e 0x25c421783a1027a 0x192c45382570032 0x6427a822d11d2))))))) (q (q (q (q (q (q (w 0x2dc432643a384ae 0xc1c1d386950d9a 0x99412282fd0ba2 0x23de1d088f702fe) (w 0x11d417e84ad07b1 0x110c182847d03ae 0xffa47bc4f511ee 0x147c3ba85a310de)) (q (w 0xffe1d085d10a42 0x4f41d188f7114d 0x6411688e90c96 0x8a429843a384ae) (w 0x90406f42298dbe 0x14c01682288a63 0xcd612283348453 0x11ec17e84ad07a5))) (q (q (w 0x75c1ee486f89de 0x21be277886f060a 0x992114c06f0451 0x646277817f0322) (w 0x21bc114c2290609 0x6411688e90c96 0xe9a47bc3a304ae 0x99412285d10efa)) (q (w 0x12cc4d0817f060e 0x20b40d2847301be 0xe8c47483a1027a 0x8a432543a391ee) (w 0x95c00c822d11d2 0x1ce44c542298746 0x60c0fd898a8747 0xe841d1822883f7)))) (q (q (q (w 0xc7416e422980de 0xce41d38047062e 0x1dd43d785a3113a 0xa54290851f051a) (w 0x26c1a9885d0af2 0x1d9c4c08616808f 0x19442b186e9066a 0x37c007889d0ff2)) (q (w 0x14c0ee818f034a 0x1b843778699008e 0x256c2b3404788ca 0xa361d583a70d6e) (w 0x7c30c889d0c1d 0xa3614685ad0a1e 0xe8e354809b0df9 0x149c3cc80bd09aa))) (q (q (w 0x8541d385ad0b4a 0x5f419a82650ba2 0x286c25a8307051a 0x63c0d280df08fe) (w 0x286427a882d1342 0x14c1d0813d137e 0x135612b801912ca 0x9ac12281390a39)) (q (w 0x11cc4d0817f04ca 0x21bc41681a501be 0x6409e84d509de 0xc7c28c447384ae) (w 0x21944f644d5851a 0x17441ff88490b0e 0x69426a80df066a 0x26fc50c882d031e))))) (q (q (q (q (w 0x23a403783a1027a 0x8a412b801912ca 0x95c00c82ac87ff 0x11cc1ff84ef0452) (w 0x23a4114822d008e 0x20521ffc05300de 0x14c413342cb8596 0x135619a80c508e7)) (q (w 0x6402383ff0609 0x11e474822d04ae 0x7c30c809b0c1d 0x259408c43ff817a) (w 0x8a412b8019027a 0x11e2023c04701b2 0x2104023422981b6 0xad415186ce808f))) (q (q (w 0xa5415780710dd2 0xe8437786990dc2 0x14c6120826480e3 0x37424f818d019e) (w 0xa5415788148acf 0x56c34a86cd0d7e 0x244421b84c700e2 0x8b403782570032)) (q (w 0x193a038c13d105a 0x1a5c36f88ed0092 0x159c0e484d5005a 0x22341e889610962) (w 0x641d084f51432 0x76c09e882d04ae 0x15e616782a2852b 0x1b3e1b3808d0fe1)))) (q (q (q (w 0x1b3436386c50c9a 0x15e426a87398d2a 0xa54277815b0f5a 0xe8409e882d00e2) (w 0x11c03782570032 0x245c4d0407180a6 0x13bc1ee42959222 0x62422e8b3a8af3)) (q (w 0xa5427785791342 0xa5625882570032 0x21b42b380c50e71 0x15e613383a1027a) (w 0x62422e84571675 0x12c414a85791342 0x6bc0e081c504ca 0x95c00c807103ae))) (q (q (w 0xb42038c04700de 0x1d5c1ff429580de 0x9ac549851c88af 0xa8c22e845904ca) (w 0x1bc12b80191272 0x14760ad845d8862 0x14c4e784d50d69 0x1d5e21e874c8af3)) (q (w 0x4f4416851d0af2 0x131c22b451d80e2 0x15e602989170312 0x23b41d582b511fd) (w 0x147c2d1812f052a 0x31441a806f0a6e 0x4f42bc85670062 0x1bc12b80190742)))))) (q (q (q (q (q (w 0x99c132807100a6 0x11c0d781d70f72 0x6bc06e81190a3a 0xc6023813d0a3a) (w 0x24ea038caa112c1 0x645184119827a 0xc6018822d04ae 0x1a9c393800f0cbd)) (q (w 0x1b945588a4e825f 0x14763768a2b0dd2 0xe9c1d582b511d9 0x2ddc39b86568acf) (w 0x1c643c3871e8af3 0xc0a388c7230e22 0x36c4ce477d860e 0x1fe602989a28f0f))) (q (q (w 0xc440ac0d9022d 0x243c0b04031827a 0x22344e784cb0742 0x117412b80190062) (w 0x21be4db8034906b 0x20d609e8031106a 0x23a65268aef1261 0x13d455f83d112c1)) (q (w 0x1e9406f48ed92de 0x25bc09e8abf11ef 0x244612b80190062 0x20b249cc8e903b5) (w 0x163c41648e991d2 0x256e1fc89608b1f 0x1cda4c5c82d0346 0x18943a4862113f2)))) (q (q (q (w 0x26743ad86c6933b 0x14443b385e111d2 0x4f44c587450eaa 0xc402388351222) (w 0x3cc521888c906b 0x23a60c2826501b6 0x17424e6c0db1619 0x21241a689db95c6)) (q (w 0x8cc12b80190742 0x290a4f4c18504ca 0x8cc2f649f18212 0x17b64e7818304ca) (w 0xe9a4fec0f314c2 0x1c5c32e83671502 0x175c1324a118e4a 0x27f406d8acf140e))) (q (q (w 0x8cc4ed4a1b93d2 0x7c4ce818304ca 0x21241a687450742 0x95c00c85110bc2) (w 0x27a44fe8a1b13b7 0x20d60238031106a 0xa5241cc2331071 0x20d444687ad08ba)) (q (w 0x4f443782570032 0x262c36542958062 0x11c09e82951222 0xc641a831f0062) (w 0x36c18384990965 0x20d418f80310d96 0x91c00b4031808e 0x11e55a80df002f))))) (q (q (q (q (w 0x1a6214ac0530d69 0x64182845d9006 0xa540ee818f04ae 0x61413282150492) (w 0x644d28433008e 0x13aa023c84104ae 0x168c1d3834d10aa 0xffc291851f0e62)) (q (w 0x204132894308b6 0x136c1ef84bd0742 0x8c00b86cb0eda 0x95c00c888d11d2) (w 0x20628887da802f 0x28c40238053002d 0xffa00bc2570032 0x7140c484e7097a))) (q (q (w 0x14c0d7824304ca 0xa9c12486b4852b 0x76c0c2810904ca 0x14c14a813d105a) (w 0xabc3aa8525069a 0x13ac22d84da852b 0x90c13281c509ce 0xd3414a81dd035e)) (q (w 0x11c00b88490e8a 0x5e037822d0062 0x11c00b82e704bd 0x8b403783a1027a) (w 0x224451540178062 0x8c12b80190742 0x5e018806f002e 0xad436885990c9d)))) (q (q (q (w 0xd341a080478ea6 0x147c2d183a70756 0x14c4e789430a6e 0x95c00c84b91432) (w 0x2c9c08580de84bf 0xb9e182864a852b 0x6425c8a1904be 0xc400b822d04ae)) (q (w 0x11c25c834084bf 0x168c1d383ab069a 0x273c4a185370a3e 0x116e02982570032) (w 0x63c112821508b9 0x2ad425c829508fa 0x42e123810a852b 0x37c11281970681))) (q (q (w 0x12e423a848d0216 0x1664379410b92ca 0xf8424542258cae 0x178415d82bf149e) (w 0x212428887450ea6 0x115c4a18273044a 0x116c55a810b14be 0x6423284cd0742)) (q (w 0x5c037805304ae 0xb9a12fc25f0062 0x97c12b8019045a 0xa56182829485cf) (w 0x1a64370809b1109 0x11762468a0488b7 0x259414a830508b5 0xe840ee818f05ce)))))))) (q (q (q (q (q (q (q (w 0x6400b822d00de 0x97e12f803104ae 0xb4214ac3e10101 0x12e450c82e794be) (w 0x116e03782570032 0x76c416810504c9 0x8140c782150917 0x21742908775113a)) (q (w 0x161c08589ef0136 0xc1c1d0813d0a66 0x641738ab500a6 0xc14515410b84ae) (w 0x42c18383a10a66 0x95c00c825f08b6 0x42e00b803100de 0xeac1a68503008d))) (q (q (w 0x14dc28f85a3074e 0x273c12b80191286 0x11e00b803100a6 0x194400f89430c2d) (w 0x14c52a86e10b32 0x95c00c843d0f56 0x11e018822d008e 0x95c00c864b060a)) (q (w 0x52c3f2425f845a 0x1b8444e82650ac2 0x1eac1828699164e 0x3840ee818f0f0e) (w 0x11c12f843d03be 0x64018810b045a 0xbf40db404784ae 0x9620dbc06f060e)))) (q (q (q (w 0x136406f826502fa 0x2864259849312e6 0x10f4183874d0f0e 0x95c00c8047036e) (w 0x42c00b8031045a 0x1aec4bf86c6808f 0x259c08480f8836f 0x97e25a84b30926)) (q (w 0x4f40db830705a2 0x42c00b803100de 0x124c0d741b7808e 0x118a168c82d1342) (w 0x92426c89230682 0x259c502810504ca 0x641d082d101b6 0x1922168c13d04ae))) (q (q (w 0xba42be897715d6 0x1d4c11282bf149e 0x23144a1802904e6 0x1d14424829108ae) (w 0xd342818b47044b 0x95c00c86bd1092 0xa44bb427385a2 0x15f417f8053118a)) (q (w 0x16f42018407051e 0x1c8c38c88790786 0x26d451585870e56 0xc5c18e831f04be) (w 0x641d08273060e 0x6dc09e806f04ae 0xc4116810b008e 0x60c47b4017802e))))) (q (q (q (q (w 0x644b78abf139e 0x8d4132813d04ae 0x1be0958a4c808f 0x273c085c18312f9) (w 0x11c11a813d04ca 0x77c0828a4c808f 0x5a095ca0f03ba 0x20b2023c031008e)) (q (w 0x68411a826500de 0x6425f89af1432 0x11c00b813d04ae 0xfa41e240178062) (w 0xad446c8385112a 0x6141f987d48063 0x111c1d2404781b2 0x21ba037c7550ece))) (q (q (w 0x64441141a1939a 0x10c41f8886d008e 0x18c20dbc971111a 0x7c30f422d802e) (w 0x183c367860884bf 0x189a139c411127a 0x97c13982d1803e 0x99c0a580c90fc2)) (q (w 0x11ea173c85f04ca 0x182217fc1a5091e 0x5643a8860f1352 0x324139c2d104e6) (w 0xbfc129813304d6 0xb9c36386c51026 0x640db8971045a 0xfd41ec41b784ae)))) (q (q (q (w 0x6de0db82e781e6 0x18a217fc1890455 0x7c3678607018a 0x99c13282ff0c7e) (w 0xe9a17fc9710c7a 0xe161a9809b0e8e 0x286431f80310c65 0xe1431b84c3111a)) (q (w 0x18f432182ff042a 0xf1c00b862d0c8a 0x644b881b708ca 0x130c0b0403184ae) (w 0x273a0dbc85f0742 0x99c06481b71432 0x5820dbc2570032 0xc40db83a11026))) (q (q (w 0x204c3a1856682c3 0x130c4468a190d8e 0x6401881b702c2 0x7ec115403184ae) (w 0x240c4e741618742 0x9ac0c28183051a 0x5840db82530182 0x36407981db031e)) (q (w 0x25c400b803101b6 0x632018c2570032 0x3c32d4135826a 0x197a0b0c7210d46) (w 0x6de38f87190d9e 0x200c2f7818f11f9 0x94c13141fb8a22 0x62403c822a851b)))))) (q (q (q (q (q (w 0x1c40e4826504ce 0xfc443684b512c2 0x183c007860885ff 0x63c00f83858c4e) (w 0x149c1ff805303ba 0x3042e883a70b5a 0xe961d0813d093e 0x149c02982ad0a6d)) (q (w 0xe9c0e085ad03ba 0x204c09985d104a6 0xe94064826704d6 0xbfc11683a58742) (w 0x10dc27a84c7002e 0xc43c382570032 0x1924047869a85ff 0x96400f8548878b))) (q (q (w 0x149c1ff8053060a 0x164c2e883a70b5a 0x18c417f87870742 0x6421b84f5098e) (w 0x145400b803104ae 0x1ba1f4c0170c62 0x190431b848106a6 0xfce32286430c7e)) (q (w 0xfcc12b80190749 0x131c17f83e9002e 0x95c00c843709ea 0x99a17fc0310f0e) (w 0x258403881c900f2 0xe961f8886d096a 0x259c1f4c14b13c1 0xfce0608a5704d6)))) (q (q (q (w 0xb4442483670475 0x115e3598848888f 0x18c41f98515088d 0x1ce222dc031002e) (w 0xbfc22d86310b26 0xc60188787002e 0x103217fc0670609 0xd9c037445b885a)) (q (w 0x1824310862713f2 0x1bea037c457003e 0x22fc12c830d014e 0x11c31885150b26) (w 0x10c400b89ab0986 0x2c8412b8019111a 0x962053c031060e 0x27b222bc30d05fe))) (q (q (w 0x7c303890f089a 0x18b4322852f0a1e 0xc41838b21002e 0x128643b84a088c7) (w 0x136e29087750fa5 0x1284275c30d04b1 0x118c28a83f3117e 0x95c00c8b21014e)) (q (w 0x98a053c031060e 0x164a131ca9312be 0x95c00c89710f0e 0x95c00c897088c7) (w 0x13f40e482648943 0x126609e84990a93 0x29c18384b30942 0x4cc5aa44a18062))))) (q (q (q (q (w 0x192e064826b04ce 0x118c18384b30942 0x1892250c031045a 0xb0638f86b30582) (w 0x197c097808d16c5 0x22fc35e830d0d4e 0x6411684630942 0x118e018830704ae)) (q (w 0x95c00c8a190d69 0x174412a8b408943 0xf445b742558742 0x9542618a990942) (w 0x225c3188593096a 0x6400b8031060e 0x18c445f825904ae 0x640188307002e))) (q (q (w 0x5f4129425584ae 0x954064826b04ce 0x225c31885930c06 0x95600b8031060e) (w 0xc418384990965 0x164c3258255014e 0x5c44b84b30c62 0x96212ac031060e)) (q (w 0x1464186822b117e 0x6dc3534499860e 0x1b3c34c41b78e4e 0x1b9c37486510dde) (w 0x14b445f81b7061a 0x95c00c8499045a 0x29c0188307002e 0x8aa018c25508c6)))) (q (q (q (w 0x1e44d140a7802e 0x5fc06f81c50966 0x20b453d826504ce 0x273a0dbc9ab139a) (w 0x95612b801912ca 0x118e06c810d0fd9 0x127a24cca0712cd 0x36c2a4858f10b6)) (q (w 0x29c0db82550932 0xc412b8019027a 0x9560e0882c836f 0x60c0be881304a6) (w 0x18c4064826b04ce 0xc400b813d036e 0xb140ac8454836f 0x6142c944a187c2))) (q (q (w 0x21222c7c0c104d6 0x163c2e8851908ae 0x641d08917098e 0x115e0db80a704ae) (w 0x6dc2c7c4c1114d 0x30440a82628b27 0x6dc2c980a700de 0x1462037c13d08ae)) (q (w 0xc1c45f86bd061a 0x95c00c806f04c7 0x45a037c1b7014e 0x6de09e885f048a) (w 0x20bc0c1832304a5 0xa32191c26704d6 0xa3606d80d90306 0x45a22bc1af1059))))))) (q (q (q (q (q (q (w 0x164e146845701ba 0x324135817d022d 0x5c09e806f0c62 0x180e00f861c80df) (w 0x1884325c4111415 0xdaa367c6270c3e 0xdae09e882d034a 0x1ce600f88030c1d)) (q (w 0x85408281db031e 0xdac060885f04d6 0x1d0e09e891486d7 0x8b4018852d06d5) (w 0x1c4c007865686d7 0x85439c400f8d3e 0x97a296c17f04ca 0x584553830704e6))) (q (q (w 0x69403780df0a5a 0xdac09e882d031e 0x14b406f42738062 0x4f4416818f034a) (w 0x12841c2452d8062 0x14442e5852d02c2 0x63c0078273025e 0xc41b5813d105a)) (q (w 0x58600f86ce801f 0x12d409785110b96 0x77c0ed8079031e 0x61408681050c06) (w 0x94c13382650296 0x3c097c0db01b2 0xdac116803100de 0x9ac0998742801f)))) (q (q (q (w 0x32414680c904ce 0x8b4018836b001e 0x1c5456e89c8801f 0x10444fb42738e3a) (w 0xdae24089c6851b 0x1c34389870f0e16 0x3c1f9822c870b 0x63408c81de87e7)) (q (w 0x12c4132826700f2 0x71406e81c10966 0x4f4097882d08ae 0x3c116806f0062) (w 0x98c223406f87e6 0x8b412b801900de 0x3242c9406f87e6 0x8b400783f300de))) (q (q (w 0x18c2007c031027a 0x5c007824910be 0x231446a88848063 0x7740c7820680df) (w 0x197c046806e8233 0x3c0188a5f0d4e 0x145421989ce825f 0x8b412b8019134a)) (q (w 0x2ec4424263801e 0x1ad402981dd031e 0x12e40188a19126a 0xfce00782570032) (w 0x894424834d0689 0x275a112c30d093a 0x63c44287cf12d6 0xc34112805303ba))))) (q (q (q (q (w 0x12e42328031099a 0x4bc00782570032 0x1ba112c3f304c6 0x1be01882250f86) (w 0x1a7c34c830d12d5 0x1194266806f0d46 0xfcc131812f001e 0x95c00c822d05fe)) (q (w 0x219442e865280df 0x89640786f4825f 0x2ec08cc0530231 0x1a6a17fc12f04c7) (w 0xbfc32486a505b6 0x14bc28787550a4a 0x2314043834a87e7 0x14bc2878263097a))) (q (q (w 0x1a5412b801907e6 0x3e007806f0062 0x21041d285150a31 0x1be47f88488063) (w 0x98e28885a30ace 0x22021d2c939139d 0x3241338215005a 0x23b426585d10376)) (q (w 0x21fc1e383a1074a 0x4f428885ef0b46 0x95c00c800f12de 0x21fc1318307112e) (w 0xb6c37b41bb801e 0x17f21d2c71d0cb6 0xb6c37e43f38822 0xe941f987250cc2)))) (q (q (q (w 0x212418384b308fe 0x286426585d1044a 0x25bc1d0887f0376 0x6ee12b8019001e) (w 0xb0440680c91191 0x14442f7887f0d66 0x6ec393871f0e32 0x8b4420896f0062)) (q (w 0xc612b8019001e 0x9ac03c84b50451 0x24cc56a81dd0212 0x4f426281a9120e) (w 0x6ee007822d0062 0x76c0ef80790f21 0x36c5678a0704d6 0x3c09e81a11316))) (q (q (w 0xc411681bb0d96 0x6a411489328063 0x13140d48acc8377 0x324417422592de) (w 0x3cc18180df0516 0xc1c186855903be 0x223450c8abf04c6 0x4f4018822d10fe)) (q (w 0x95c00c800f12de 0xc3445f807a8453 0x89403dc849060e 0x6409e8031093a) (w 0xe8426585d104ae 0x8a4007822d10fe 0x3cc08683d48453 0x1b141b388fa8583)))))) (q (q (q (q (q (w 0x1b3436386c90c9a 0x4f426281ba85b7 0x3c1148031093a 0x4f44a9882c8377) (w 0x273a181c229001e 0x95c00c8515137e 0x1ffc0ee43a5845a 0x156418685ec87ab)) (q (w 0x95c00c89af07aa 0x8b4181800f0062 0x19c27589da87ab 0x8b4018849d001e) (w 0xe9411481bb0606 0x187c5368622888f 0xe1413984a107c2 0x3840828265042a))) (q (q (w 0x111c0ee81df031e 0x17bc2e583a50606 0x16cc43c85d90a22 0x8a40dd83d50bfe) (w 0x8b41818a590062 0x132c2e8807a8453 0x95c00c83a10452 0x6ec007822d10fe)) (q (w 0x1e0c14540318062 0x23fa03dc5110b46 0x21243a2899d058a 0x1faa0ddc5110bc2) (w 0x12741d081bb061a 0x4f4446895e8377 0x283c25f82570032 0x15b2114c00f0062)))) (q (q (q (w 0x283c09e822910de 0x2c02114c00f0062 0x1e425a8af10812 0x8d41338a5b0256) (w 0x241c08680d901b6 0x95c00c80a7020a 0x3c5078229030a 0x32431840a78062)) (q (w 0x8d400b8267014e 0x21ba007c031001e 0x283c25f888d030a 0xc64aa852e802f) (w 0x29e45384ef0581 0x4ae31f830f0dd1 0x8a630482c50cb5 0x1c82116c74510f6))) (q (q (w 0x8b4145c6270c02 0x25842a484b0845b 0xc0e26184768583 0x193a1d2c481149d) (w 0xf56329865916d6 0x2232223c2450f6d 0x10bc49544778f5a 0x12861cb86ba893b)) (q (w 0xa09dc13b0859 0x130c23a400386fe 0x14b626285d489d7 0xa822a4c4c3161d) (w 0xe5c22942a18716 0x2661c6809888a7 0x2dca2acc0db1625 0xe044c0456787ee))))) (q (q (q (q (w 0x164e01189cc8adb 0x21aa2eac0dd125d 0xe042cc438f871e 0xe0e1c1844a8b33) (w 0xc6a1c5c38b142d 0xe04056431b81b6 0xe061bf88ce815b 0x19343658a970d99)) (q (w 0x8bc10b444b8d92 0x85e46b826704d6 0x15662ac88ed0b5d 0x1b6436a88070e6d) (w 0x1c7c139870c8b5f 0x17b6162899c84e7 0x114416284110c3d 0x2b3c06f45fd88aa))) (q (q (w 0xc341164601845e 0x1ce61e186c28d6b 0x1d0e12184fd04c9 0x20121ecc10d07b1) (w 0x187430a813f04ea 0x21243a282910c2e 0xc5209fc7550b22 0x1c0218ac3fb01b6)) (q (w 0xfac26943fb8822 0x1cc43cc8369094a 0x17fc43c8b0703de 0xfae2408221108e) (w 0x2b4a3a3c00f0d81 0x1154243848503ea 0x114625284ab08a2 0x4dc0fd84c30de1)))) (q (q (q (w 0x14bc28782210822 0x67402f8546826f 0x11ac23682d90366 0x17e2ff85db039a) (w 0x7c3698b590c35 0x7c4fc419d805a 0x23d405488fa83f7 0x2a3c2bc870b070a)) (q (w 0x2a426942d98fc2 0x1cea054c41111f6 0x12a435486fd0996 0x234047825f0152) (w 0x293c16c88f50476 0x149c0fd84a50fc2 0x144429785e10bde 0x10dc4ca869a8153))) (q (q (w 0x23c046860312de 0x1f8452788f50476 0x2a429781fb0a4e 0x2a628c8259168a) (w 0x964115c3130455 0x180a054c5190152 0xb6612f83c31652 0x127448b84c70d35)) (q (w 0x23c046805f05b2 0x12941ef823b11ea 0x7ec2f085270e7e 0x18ea02fc5110a5e) (w 0x1bcc38986570712 0x17c05441fb8f9e 0xb441086da80bf 0x18da02fc0a900be))))))))) (q (q (q (q (q (q (q (q (w 0x8ac02f42d98fa2 0x32c28c805f84b2 0x8ae3a380c7019a 0x14b40cbc1970425) (w 0x130c1a2869d0352 0x231404387c7011a 0x31430d43898caa 0x15c1c484ab803e)) (q (w 0x3c11586e30c72 0x151c06487fc8a8f 0x6a40cb4547801e 0x183c29684c3068a) (w 0x2cda0cbc01f0c32 0x2340cb8053117a 0x149447a8087011e 0x33406587550476))) (q (q (w 0x65e1158547018e 0x962115c3130c89 0x65e2a380cd032e 0x2bc40988219141d) (w 0x4f410ccabf046a 0x2341254345832e 0x96447a823b0a5b 0xd142a3c7550a4a)) (q (w 0x1d1c06380cd0196 0x52c5058518868b 0x180c2e587e1141e 0x1d0c578840f0a22) (w 0x25bc00b8235027a 0x3340cb8345027a 0x14b447a40178e8e 0x65e3aa823b0a4a)))) (q (q (q (w 0x33406580170a8d 0xe2200bc747018e 0x324062863900ae 0x1b8c00b801f0c36) (w 0x21042a34345801e 0xd1406380cd0196 0x15c4324017802e 0xe261a68a3a868b)) (q (w 0x68416085f71315 0x5c3da80cd027a 0x33406381970e8e 0x6863a380170f6a) (w 0x24c430c84cb0ab1 0x14b609e814b02b2 0x12a437e84cb1431 0xf7c29680968ab3))) (q (q (w 0x11dc09e82c10fc2 0x97c47a808f0ab2 0x1d5428585250476 0x334063896f09da) (w 0x6843a380170f6a 0x1ed406680c7032e 0x33412c8747002e 0x4f427c40978e8e)) (q (w 0x65c46e89ce832f 0x151c3a38097019a 0x33400b87b5018e 0x31c2a340978e8e) (w 0x1ed404b880b019a 0x271200bc0170e8e 0x104450585cb0b76 0x65e23386f0812f))))) (q (q (q (q (w 0x99c13588f3093d 0xf620d0c017027a 0x966135849f01e6 0x259a160c32f0775) (w 0xb64314432f820a 0xb662408313143a 0x2c1a1ecc4670ded 0x1b84549865106ba)) (q (w 0x11de10a86ef0dda 0x13e634d835d0c91 0xb02296c35d0c99 0x2abc3aa42c1869a) (w 0x1b8c515863900ae 0x2044238a8e8a8f 0x16ee3bd86fc8ab3 0x99a2fbc05715e5))) (q (q (w 0x22e432e46e1802e 0x2c1a375c6410dd6 0x1c1c38287090ba2 0x1d4e49f82d08e77) (w 0x17bc3a9852d0d7d 0x1bea3a9c2d10a22 0x1d4c376865f0e7a 0x21e43d782d1168a)) (q (w 0x5c13382150466 0x99c11782310ae6 0xcbc24f4573802e 0x2a4120813d04d6) (w 0x5c00785470ae6 0x17dc31840a98dc2 0x1b2c2ff878d0d7e 0x2a443886c908ee)))) (q (q (q (w 0x94a054c0170dc2 0x4cc09e84fd036e 0x2a400b826704d6 0x14b458341b78ae6) (w 0x145c10a86bf0d9a 0x4cc0db88710d96 0x2a400b826704d6 0x155c0d040a98d92)) (q (w 0xdbc1a341a1802e 0x1b3458386ca836f 0x19821a3c341069a 0xd14330447790ca) (w 0x145e37786450d52 0x13f40828a43068d 0x9ac0998215031a 0x2841a1434784ce))) (q (q (w 0x24fc1a68a210482 0x21c436682150bde 0x1444054813d068e 0x5c13582670342) (w 0x17a054c6c90d96 0x62400b876b1526 0x1b040c485190152 0x5c0548267001e)) (q (w 0xef202fc01704d6 0x686583834d1482 0x68435288650cb9 0x94c00580530d9a) (w 0xa1c3aa85250a2a 0x1b043b5826b0266 0x17c1338215001e 0x99c54980170152)))))) (q (q (q (q (q (w 0x1b2c00b80a90ed6 0x17e09986008017 0x2a606d810d12c1 0x1ee20d0c4d504a5) (w 0x17c24f81a107d2 0x9ac05482670266 0x686005813d002e 0x7040e485670961)) (q (w 0x25841f88456850f 0x17c05481a1050e 0x4f4005826704d6 0xcbc135400b802e) (w 0x2c59c8267046a 0xdb427141a1802e 0x684593432f897a 0x2e00b800b04ce))) (q (q (w 0x2b520d0c3730c99 0xabc54a4343844a 0x2c1a18694868f 0x52c10a8031027a) (w 0x2e00b826b0dc2 0x200c102821f0a85 0xc4c31e40318822 0x200c34a421f8dce)) (q (w 0x63c11a82150687 0x99c135810503b6 0x1b821dec00b002e 0x5c59c83bd150a) (w 0x5c4333400b8016 0x3bc2eb8966802f 0x5c13280db0cce 0x173c39b40178016)))) (q (q (q (w 0xc3422543bd9416 0xfc636086bd0d96 0x762225c5e30e6d 0xb142d441d980d6) (w 0x1c7c38c86250706 0xe0e38386ed0e4e 0x1c0c38085ef11f5 0x6ec28887090e0a)) (q (w 0x5dc0a585d10706 0x29340a181d889ab 0x104424083bc83b3 0x1c0c38086ff077b) (w 0x1bda28ac7090e0a 0x21f42d186b70eb6 0x145428888490516 0x1892296ca2b0296))) (q (q (w 0x1c9c38f8719155a 0x304515852d0e0e 0x9940a5817709aa 0x18fa26ac00b0cce) (w 0x6c42f686e91242 0x1d142f0834d055e 0x28ac28a85111092 0xb6a28ac1770296)) (q (w 0xb6e42f85a50f32 0xd9c390875b0c4d 0xb6c1d383ab0452 0xb6e42f826502ee) (w 0xf841b382c50b99 0x1b9432886170822 0x2ac437786e90dce 0x9940bb82db061a))))) (q (q (q (q (w 0x145433386c110be 0x2c333826509aa 0x24f40608a2485b7 0x18941c184110d66) (w 0x1bb4393871f0e32 0x52c0bb82db0e0e 0xb6e005866704ca 0xe0e07a843f1515)) (q (w 0x2c333801705b6 0xd4c2f686f685b7 0x212414587450bc2 0x1bfa145ca2b0a22) (w 0x1c243828703074a 0xeae515828b074b 0x135634c830d0d39 0x1bc434e89e30ca9))) (q (q (w 0x6ec38486e30e0a 0xeae1d5885f0a2b 0x1ec3a280c11445 0x182c369407b8362) (w 0x172c03d87030c36 0x52c1d5881d0a22 0x217c35943ab84ca 0xb143a2850d144a)) (q (w 0x1c1c376871f0c4a 0x9940bb81150756 0xa2c40e807a8757 0x199c1d582da8517) (w 0xb6c21d8ad90016 0xb6e00b800b0cce 0xeae37483130c7d 0x762296c64b0d85)))) (q (q (q (w 0x156455541d982d6 0xc4c31d45438102 0x1bac37c45478dca 0x9922abc5bb0902) (w 0x32c333801703b2 0xef20ecc00b05b6 0x1a94351869f0626 0x1a8431686990d52)) (q (w 0x1566046883c877b 0x293c2088ab10c8a 0x8841c245679416 0xa3438d45738e26) (w 0x15cc5058a4f0ace 0x8ac377428d8af2 0x87c2a38a0b0822 0x275c41e422b851a))) (q (q (w 0x8ac146c6e90c7e 0x172c2f085ef0a4a 0x8ae1de85110eaa 0x15c1d643bd92ba) (w 0x190c35383ad8cbe 0x31c0ec83bd0dda 0x1a5a0ecc2db0196 0xbdc34d8275103a)) (q (w 0x1cdc2f0858b12a2 0x1a7c59b83130902 0x1a6435486a50d46 0x16ba1dec6a70c5a) (w 0x14944e88557103a 0x1d544fc85cb0bc2 0x155e1f08a4f0a22 0x1b54372881d03f5))))))) (q (q (q (q (q (q (w 0x155c387861d0042 0x1e6440e83d883f7 0x148436c87750f5e 0x275c32d883d0042) (w 0x1c8437486210c7e 0x19120fdc1fb0e3a 0xf663148641154a 0x1bbc32882211169)) (q (w 0xee41a683d90626 0x172c2f78455055e 0xee618383e10a22 0xef40fd85470756) (w 0x190a1d5c95d03f7 0xeac1d6c6ed075a 0x2c0ec8489077a 0xb6c06680cb018e))) (q (q (w 0x7641c1866683b3 0x1c120ecc0170016 0x156435442db9422 0x293c16d84810c8a) (w 0x1bc38142db8af2 0x1784515851d05b6 0x17bc1c287550a4a 0x113c253406f8a22)) (q (w 0x12042088369149e 0x19543808729160e 0x6ec38487050e06 0x17bc1c2806f0192) (w 0x2a4c28885cb0bc2 0x1be36582151576 0x21ec38283eb0c71 0x6ec1a286448377)))) (q (q (q (w 0x1d542f085250af2 0x2dc41d341bb8a22 0x1c0c390865b06ce 0x28ac28e83bd0376) (w 0x207403d87dc8377 0x1ee0dd80c90a2a 0x304062828b0d81 0x1bc08a86cb00f6)) (q (w 0x1ee3dc8a4280df 0x1bc07a843f09ea 0x76400b800b0cce 0x2874240844a80df) (w 0x1a94351869f0822 0x6ee35086990d52 0x14a42aa834503ed 0x2ac44fc81bd02be))) (q (q (w 0x150c52785790202 0x1d5429285110bc2 0xf0c17883c882bf 0xc4c314864110ca) (w 0x2ac44e386ee837b 0x17bc0af821f037a 0x14942ff85b30a22 0xd1432d41bd8eaa)) (q (w 0x6f437481f78c7e 0x1d542f78525070a 0x2aec11581bb0a22 0x6ee365821504ae) (w 0x1c4c38783eb0c75 0x14442f0857902be 0x8440e88ac82bf 0x181c320864505b2))))) (q (q (q (q (w 0xc642f541bd8626 0x134c253816503de 0x2ac437786170c6a 0x57c2a383e1037a) (w 0x1d542f085ef0a4a 0x23420afc3bd0a22 0x57c374863f13ae 0x12241de83ad03f6)) (q (w 0x57e10a82570376 0x3340af8aa30ccd 0x76403780c70196 0x5e00581cd002e) (w 0x2c00b87a90ccd 0x10c4422866680df 0x8cc10a83f082bf 0x1acc3b2416580de))) (q (q (w 0x134a0ddc7070e4e 0x144443d85ef16ee 0x1954428869c837b 0x103c0de86e30c72) (w 0xabc5328a7c837b 0x16642d388670dfa 0x19143548057011a 0x6f438486ef0cc2)) (q (w 0x103c09c85fb0376 0x10d413082150f92 0x1fbc515800b0cce 0x6ee00b806f02ca) (w 0x1ee44680f500f5 0x6ec12082450579 0x2c333807b086a 0x17ea0ddc01700de)))) (q (q (q (w 0x1fbc3e48139130a 0x10d403d81bb0182 0x1bc13081650cce 0x2aea0b2c0170016) (w 0x6ee21a87a90f9a 0x287418982210c51 0x19441108698837b 0x2ae42e441bd837a)) (q (w 0x17c456b84d283b3 0x190c42886a683f7 0x1532115c6ed0cbe 0x764207822b03f6) (w 0x85403d87ef0f92 0x5e421a81bb00de 0x31c06580cd0cce 0x5e005801702ca))) (q (q (w 0x199c13581710511 0xe0a037c00b002e 0xc34527407b82e2 0x1b0436587e30d86) (w 0x9ac03d86bd0d8e 0x59600b800b0cce 0x6ee1f083470839 0x1c74390834d127d)) (q (w 0x76618383b90776 0x24fa0ddc5110375 0x6ec38e87210582 0x99c10a85110bde) (w 0x1a7a0ddc165002e 0x1c3431d865707d6 0x1ec0dd87130e1e 0x6ee037800b0cce)))))) (q (q (q (q (q (w 0xd340ec8a1d1169 0x151c2f883070776 0x8540a581650376 0x1bc333807b04ce) (w 0x2a4c36580170016 0x2c333817104ce 0xa8c2d741bb802e 0x178420e89d1055e)) (q (w 0x293c28889f90b96 0xc1c36186c707c2 0x94c0e387bb147e 0x5ac0bb81710296) (w 0x280436441d984ce 0x1b1c3cf86c30fc6 0x1ec0b281d90482 0x854005806f0cce))) (q (q (w 0x1b2c00b81bb04ce 0x9aa037c01704d6 0x1bc0b2c66702f2 0x241a00bc00b002e) (w 0x1314333847915be 0x69441b406f8352 0x2c00b86670f3a 0x7663ce86668377)) (q (w 0x115416282ad153d 0x12432d41fb87c2 0x1b3a024c7210d46 0xfcc38541fb83f6) (w 0x172c02481fb0e26 0x72c2e8847f0a22 0x51c03a8a9912c6 0x7640d281db03ba)))) (q (q (q (w 0x1bc33381770296 0x32c060800b002e 0x5c41c186cb0376 0x13d2024c00b0cce) (w 0x98402440758876 0x1d2406286568093 0x18920a3c74510f6 0x21243ad86b3018a)) (q (w 0x23641c4880c8377 0x7ee21d896283b3 0x6f618381bd03b1 0x1a7c31d83450cad) (w 0x7dc351422b8dca 0xd1432f41f78dd2 0xa2637686430d4e 0x2a6a024c04904c9))) (q (q (w 0x21ec324428b8392 0x18e2160c6a90d3a 0x1d54292887b068a 0xabc22082aa85b3) (w 0xb6432a874504c6 0x1b8c43d865084c7 0x25ac384426384c6 0x98e13182c085b3)) (q (w 0xabc30b89210c0d 0x21f43ad813f0d6e 0x14442d188490e8a 0x114401788d8827f) (w 0x186c31c87010583 0x98c06280b3027e 0xf8452782d9090a 0x28ac28885e10b96))))) (q (q (q (q (w 0x1bdc261890c8167 0x1ba431f870310fa 0x51c37f413f8e42 0x6ec38341478e26) (w 0x28ac09f81470166 0x2ce28885a308ca 0x18b435082c10c1d 0x18241608658827f)) (q (w 0x14442f085cb068a 0x185a0ddc7550a4a 0x172c0dd86e70582 0x282a0ddc5110bc2) (w 0xbe20888d9005e 0x4fc0dd86070c7a 0xf8428885e10b96 0x4fc0de821e827f))) (q (q (w 0x7dc28b828907c2 0x2cc06380cd0456 0x14443aa85ef0a4a 0x2c037866703f6) (w 0x1c02059c049002e 0x1c24017c61b005e 0x172c0a3822d07c2 0x1da4328413f8a22)) (q (w 0x6ec186802e8377 0x172c06580c10192 0x1bba017c3e10a22 0x1bfa0dec709061a) (w 0x6f40dd802f061a 0x32c06080c9027e 0x1ba435a8702805f 0x32c06080c9005e)))) (q (q (q (w 0x1c64359880c805f 0xbc38387270e3e 0x30406585110bde 0x7ec02482150166) (w 0x2a8c00b800b0cce 0x1b12017c00b0cce 0x126135814b0a5a 0x2ce06f82450f25)) (q (w 0x4fe03d89df04d1 0x1220ddc28b04cd 0x1b1c36584ed0a16 0x4fc13581bb0f3e) (w 0x1bc33381fb005e 0x224a017c0170016 0x21a40d484c5086a 0x474098816e8093))) (q (q (w 0x2c024866700df 0x57c00b802f1356 0x1c0200bc02f0016 0x1bfc3838709012e) (w 0x180a017c7050e06 0x14442e5851902c2 0xbe007802f019a 0x199a09fc8af03b5)) (q (w 0x1b120afc14b005e 0x1f820b7ca0b0822 0x21c40b041bb88de 0x14442e5814b01be) (w 0x8c41178215070a 0x1b2c28885ef04ce 0x25c337416182be 0x19d433b866d0ce6)))))))) (q (q (q (q (q (q (w 0x25e0a581610ce2 0x1c0c384836b0e01 0x271c30f41618e0a 0x1f840ac862713f2) (w 0xbc0078161019a 0x18920fbc5110bde 0x1c1c38f80cd02b2 0xbc132821503ee)) (q (w 0x1ca43a5402f801e 0xba0fbc7090902 0x199c04b826b012e 0x87e06689ce812f) (w 0x25c4d7822b8c5e 0x3c317422d801e 0x8bc47980de848b 0x8b61168267105e))) (q (q (w 0x9aa122c21f0489 0x25c4d7822d0456 0x7dc3834097801e 0x199a0fbc7050e06) (w 0x29da04bc96d012e 0x5c45c0422b8346 0x29dc0ed422d95b6 0x8b4132822f0412)) (q (w 0x1b1a04bc09715b6 0x52c36186c50c96 0x98e21d892a845b 0xbe135802f0ccd) (w 0x952115cadb0455 0x57c133887301b6 0x1d3c116402f805e 0x51a0afc13d0f3e)))) (q (q (q (w 0x17f41fd41478e56 0x172c0a383e11416 0x15cc32b422d8a22 0x219432c42558d3e) (w 0x95450584110d42 0x14bc293822d018e 0x8b628885ef0b96 0xb0c00284830afd)) (q (w 0x11b41e483cb0826 0xf0c50589d108aa 0x1c6c3898a8f0c4e 0xbb4029822d0e4a) (w 0x17fc2d985110b96 0x1643c85d904e6 0x1c6c3898a8f14d9 0x1418242698e4a))) (q (q (w 0x5dc0a58017031e 0x160413c4005812e 0x744bb83cb04fa 0x1a8c1e183cf0042) (w 0x1c7438a870d0c42 0x7646285ff0b66 0x38400e822d04d1 0x140ee81db00a6)) (q (w 0x16cc017817705da 0x25c00b814b0bfe 0x1c941e1871a800b 0x5be1f0816f0796) (w 0x7740708053003a 0x8540e087b9070a 0x17bc2d9800504ce 0x57c28885ff0b96))))) (q (q (q (q (w 0xbc0bb814b05da 0x163658017012e 0xa6c13d84850afd 0x203446c84d30522) (w 0xf3436280070822 0xf8453d81db01c2 0x16cc28885ef05da 0xf9a00ec2150bfe)) (q (w 0x11ac0ed82e301c2 0x10641e1818f0326 0x1a8c58384d3082e 0x1c7456e871504e6) (w 0x17642d98385003a 0x144443c85ff0bde 0x29ec09f401d842a 0x2a3c1e185ff0b66))) (q (q (w 0x1c94390871b0e26 0x4fc00e8710827f 0x7600b809704ca 0x16cc12a816f04e5) (w 0x17fc2e585ef0bb2 0x57c52b851110f2 0x384562818f0296 0xbc002806703be)) (q (w 0x1b2c04b8017003a 0x11fc27584f8800b 0x154a00ec4d309ae 0x854018801d018a) (w 0x52c0a7826b04ca 0x11942088a0b02a6 0x31c0298476803b 0x854070826703be)))) (q (q (q (w 0x149c29f89550282 0x9ac0668626805f 0xbc018c14b02b2 0x1b12017c6a90e12) (w 0x734007802f003a 0x17bc2e5852f0a1e 0xb0c0b4401d8a22 0x14ac06b85410aee)) (q (w 0x76418382950202 0xa4412985d10242 0x203417483e111b2 0x104410a84d3090e) (w 0x35e16286b6805f 0xbc06280c70d82 0x20341f088d904ae 0x11fc2758a9b042a))) (q (q (w 0x9ac132821509a6 0xbe2088a0b0296 0x1bf4090c05310b9 0x57c0d2899b03ba) (w 0x181416c413f8d52 0x234584414f8e12 0x14bc287852710ca 0x304063814e82a7)) (q (w 0x99410a81530cc2 0x1194354813f04d6 0x1bd209fc52f0a4e 0x6944cd81dd0242) (w 0x1d6a090c6a102be 0x18f430f8701063e 0x196406080c5018e 0x9ac132821502a6)))))) (q (q (q (q (w 0x4fc01786a10242 0x172c2f7801d0cce 0x14bc28885270b46 0x163618005012e) (w 0x219200ec47f09d5 0x195c34f87cf1612 0x1600286c6805f 0x51a090c0970d29)) (q (w 0x14365413f818e 0x51e3ae860e800b 0x88439d89b10c5d 0x14333800f0caa) (w 0x2b430c414f8242 0x8a4162822113f2 0x1c140cb8654815b 0xc7c06483d882a7))) (q (q (w 0x54c1d483a7015a 0x10ec27a84c70ba2 0x14bc2878005029e 0x1ebc28885ef0b46) (w 0x21ca056c12110f2 0x364129414f89fa 0x99453d882d01b6 0x119c30c4153829e)) (q (w 0x119c364415f8c46 0x1cc25341698f5e 0x18dc240886508a2 0x142c0af81690df2) (w 0x21720afc7af09da 0x18a432984a700e6 0x57a039c57916ee 0x14c097415f8296)))) (q (w 0x57c1328a7b03ba 0x10ec27a84c700e6 0x143c29383e102a6 0x14442f785e10a5e) (w 0x7390f2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(1,123160269013145),(2,5111781310923889784505276881625182),(5,74961592134352171283759151),(6,11208425609),(7,869295339906777135),(11,76171477220698975918022750),(12,8228072068938891526191),(13,1121523865598214296),(14,16309248117),(17,139104932995265),(23,6369384786769193391517777263312956),(24,76170628539817712691847215),(25,6494028621053070286984),(26,8486344547653704319144),(28,7969957310229080383636),(33,34456525915544701768908806),(35,76171219038350535688724649),(36,623996742166850879349765660855),(44,4464580488031405129753),(45,213858702778378),(47,76171513983568989845381297),(48,14967037999),(55,9150670556728430903471),(56,9298280542513306984598),(57,849337885094439136375115652548441698794511572534151526427364722196539),(58,137454725873839),(61,74962256293700018493595823),(62,14967038126),(64,544992735825428536),(68,1121530462667980952),(69,136903627317398),(73,213858971246598),(75,5111781310923742174507946864992350),(76,1558304301049856011),(78,16309280946),(83,76171477315283913270501545),(84,1135044011536818345),(86,1544941102932606365104886401378744231744629271132482969694),(89,7121253956603356643485),(90,8117288054694580748432),(105,15503974566),(107,76170370064718250629636177),(113,139100906021032),(115,76473708765686720051503283),(118,8855491110951476633678),(120,130857387286697),(127,436900847009062937),(133,69520355913327376944447633),(140,1414230892267913239),(144,5111781310923742174507946595827770),(146,47189460052425859839010432891090083866),(149,8855401009271242760281),(151,10552519480648845975574),(154,8855504605810728960144),(155,4929180168608057072438099933880349),(157,138554573168781),(159,41875712499087294823513812760032755806),(163,102266259505210),(166,9298212975316300472413),(167,599235523049640974855936786576),(168,136905507012789),(169,41875590804629672913603873362337300624),(170,12765628837499559862301),(173,1687599),(176,7707939644316302170564416529760316),(178,132504104468526),(179,1116992773347090489),(192,1139543212849717435),(195,1116998270905163831),(197,4612208486017445404701),(200,1130536013191979181),(206,8892375601799808942127),(208,139103322218524),(216,1080977169931051089),(219,1013431976647418013),(221,1080970025320185903),(222,9298167937122211668057),(225,12013764757),(232,1687726),(240,15571149023),(241,133606435250349),(242,133605629583541),(251,5111781311528574055242568984936504),(252,76472675473257231524511897),(253,133606435176623),(267,132504104689824),(268,76473708765685620875419822),(271,1013423178809352239),(274,623996742166805838953096601774),(277,7121285486199533068455),(285,85771571027996),(290,7600927853712537010223),(293,102264245534767),(295,864795044787683484),(300,72544072441935149369917584),(303,128652524994607),(305,129207515963567),(310,36271058496239748084465688),(320,13355960682153648021583),(321,27506272503543844001349638),(323,75264524470952838343073969),(326,86447051503473951885164656),(330,4464621029226762141752),(336,12322906976431257542726),(338,1704143),(339,1085495067505451184),(347,563003285842812945),(348,37783101309054662545375249),(350,8781519474431224045740),(357,1085494518219399313),(358,8892402629996791070865),(360,138548129792047),(366,34457559077345613054541842),(371,136904701305001),(373,1085473625216540847),(375,133602945179798),(377,4243215057748501389391),(383,94911229359243886628421691),(385,134156727836850),(394,9150675059778302460087),(397,9335174016363987919017),(401,41875611062269292957467323712182386833),(404,131957033582773),(407,9335169527061367496923),(410,106114483200145),(411,481935743771099215),(415,76473265958251212253388978),(417,102260890107954),(432,1837521980522823709),(434,14429134871),(440,1139532766213791901),(444,1071957328440713385),(446,133605629575350),(448,86749615040269793532543036),(449,9150666051476381884584),(451,1139533316036722861),(453,12765628834750780792858),(455,396364600662482970),(465,1135026965348057115),(466,5111766455643270758912258804007000),(482,981886983817609243),(487,4243233078744483151910),(490,109416420733248415315361820),(493,139101174456480),(500,97317987008559),(502,33853797224871843798024232),(503,133605629599925),(505,4612208498113751269468),(511,86446239720610825192726550),(512,309521584070648513799190675530),(525,37783101318056363772248104),(547,1085473624679514269),(550,172631714652189),(551,63145794036037720617211347521329856569),(553,1013430876330533009),(555,73148498426729119549341864),(557,9298285045013825806508),(558,9335174031211019157671),(561,76170923687756981402411164),(565,522480785271013458),(569,869289297358094493),(581,8486371572000851640494),(588,623997044361407791257596911796),(590,132506923548859),(591,8855306445777454497936),(592,15101321294),(593,517972787932676170),(596,138552290541615),(597,8265010628271184543791),(599,1139547611231748312),(615,1071957328373555345),(618,8265105217604838694970),(621,1292601816491728922),(625,9335178537559559864540),(630,3473502),(635,213856219643910),(637,216055242899462),(638,1080963428250927248),(639,213308745809960),(640,34456525915544702910005266),(641,139103120883931),(642,224851335921670),(643,224853617901608),(644,3449143),(645,3481969),(646,53332622934096),(647,3547451),(648,3383390),(652,136349106503727),(653,3514653),(655,3383583),(658,3514655),(659,3547423),(663,3539038),(664,106115020226717),(665,139104933011672),(666,218258695880776),(667,86445796998759653233254422),(669,51680268116006),(676,133606636478679),(680,3547447),(681,8855274904080005603375),(684,1288077326143430681),(685,3383611),(686,166580038623282),(687,3039547),(690,1126030764498436270),(692,157236001693722),(694,12987070839973862924305),(695,138555110088927),(696,3547457),(698,27506161791550352840015878),(701,15101255830),(702,224306009833544),(705,139101174235281),(706,3514703),(707,9150422813660022513722),(708,1094475326778867880),(710,16712081639),(711,138555110088939),(712,3514711),(713,1121529364297031849),(714,3383643),(715,2842911),(716,436899197539819542),(717,3514715),(719,1004416526021509136),(720,3357699279667998572614),(723,436897547735482390),(725,100949254004974105169363023),(728,36574286196931022469922886),(729,3449191),(730,3481959),(731,869293696008650897),(732,15772401871),(734,3416427),(735,3481963),(739,37480832969660159670714408),(742,37783212016548400826384464),(744,1135030266030686301),(745,1139548160517701813),(746,76473782579687914745594029),(748,3416435),(749,3449203),(750,1085473625619103904),(751,11585118278274758623261),(754,36574286124868480227016760),(755,15503966415),(756,131955220676655),(760,3121246),(761,9335137991417541386413),(764,16108069098),(767,3440734),(769,126453501706287),(770,9298275989428407902297),(776,16376553695),(791,123159127523375),(817,100067236249654),(818,2629919),(820,83571004678233),(821,8264925050529462878257),(832,103915862761640),(859,9298140877039728304144),(916,9150621011627119288416),(917,9150621011629736509529),(918,51681409073200),(919,9150666047626010296409),(920,3449209),(921,16778674290),(922,193520556769360),(924,126451555590243),(925,5111781311527983705351631355494460),(927,544999332895195192),(928,68725987041360),(929,9335133471322622247056),(930,53332622901328),(931,1008912431684763695),(934,136355549921511),(936,72542412068313880431288347),(938,3506270),(939,136355549864143),(940,12282380311),(943,136904768675993),(944,13825851536),(945,1139548160853393643),(947,3514721),(949,132504104542368),(951,3579082731499056414746),(952,1135029709966098510),(953,28413151371721600211050522),(954,3416379),(955,2580767),(956,86322065391674),(958,122060220317785),(959,9335178522163108225184),(960,3481903),(962,36574286156372784414244886),(963,1089998115900416169),(964,10588949044705714552854),(965,1292563883072208918),(966,3449175),(967,3468384250458057949206),(970,9150593984536427307062),(971,2892119),(972,3416445),(973,128105185640615),(974,106114953126063),(976,213310893555784),(977,12953551021),(978,12953542829),(979,1121529912374952103),(980,132504104698031),(981,139104194642139),(983,3416411),(984,9298028305192797995054),(985,128105185681580),(986,136904298733721),(988,103916131229862),(990,8523265060698026549423),(991,1753183),(992,8929260079443331440723),(993,963872585308356635),(994,136353267253343),(995,1008926173768187931),(996,74962293218737005958398120),(997,138005152481459),(998,1071962826468614313),(1001,1414199006430732314),(1002,76171219038350535755694252),(1003,106115489964192),(1004,1835103),(1007,995415377369866427),(1008,131951059927087),(1009,138555110080629),(1011,15704998065),(1012,1071985366658310310),(1015,9298244486775166017692),(1016,37783101309053561691414554),(1017,1589837195895308344),(1018,1666466560019808306),(1019,1139548159443116093),(1020,8929260061856581926935),(1021,136352327213111),(1022,123154966773807),(1024,11585073225236054728730),(1025,51681073520690),(1028,9335178535359059861691),(1030,14020088508102268911676),(1032,133605361377434),(1035,9335178522162772738216),(1036,136903694622889),(1037,233653469536330),(1039,1085498367181308111),(1040,16175079631),(1042,130857387344046),(1043,8855306449626147848336),(1044,1121520017173307542),(1045,136904298971351),(1046,1035928531555958952),(1047,12953428128),(1048,1139548159779496031),(1049,137453719216223),(1052,869297544232149137),(1053,240185758052304044438235201542),(1054,157236001456153),(1055,137455262458039),(1056,16308986039),(1057,1288079527045947421),(1058,130857387352239),(1060,53332622934104),(1061,423388948615282714),(1062,563003285842837578),(1063,27506161805062804009533446),(1065,1089975026156232870),(1067,8892402629997260972201),(1068,9150589446846235230297),(1070,157236270161942),(1072,27506272503542194532073478),(1073,12765628834750780792861),(1074,1288081174434127894),(1076,133606636503227),(1078,136905574195431),(1079,72846267003352858871840936),(1080,106114214789265),(1081,73148498426729119549366446),(1082,139101174235293),(1084,3407966),(1085,563003286044213277),(1087,106115422724249),(1088,940910601039015841510602686524),(1089,9298163401634934923350),(1090,51681006338074),(1091,1425487),(1092,423369154989801494),(1093,4464535452035131523097),(1094,137455128600798),(1095,123708011675801),(1096,14899929177),(1099,136904701575337),(1100,1126036812349235381),(1101,1855611147165466704),(1103,131957033582759),(1104,76171514204273412018692263),(1105,1117015867790123191),(1106,7121285486199264608423),(1107,138555244347635),(1108,423371354281492506),(1109,14497275927),(1112,130856984903887),(1113,1842040971433844776),(1115,186368428949510),(1116,1288079527045734425),(1117,76473413581743947922235564),(1120,100617260769449),(1121,16779206773),(1122,6308446230),(1123,238048629981240),(1125,3579091739248268337211),(1126,1085498366040080493),(1129,137454927306861),(1130,12281339927),(1132,4612194984016132948048),(1133,111225787599529900205940815),(1134,139103993340111),(1135,113261911916591),(1136,16711876725),(1137,1558314196654506013),(1138,51683153895446),(1139,8228229744959870615708),(1140,73148904457782165740380329),(1141,3039579),(1143,14020088509751939129436),(1144,15772483815),(1146,10552222236475899895834),(1148,37783211944483109401722940),(1152,226503757856816),(1154,1135039063466533051),(1155,133603213631654),(1156,7969804175746853445768),(1157,132504104468625),(1161,1540294300318351379),(1163,137455128633566),(1164,1139548160517701805),(1165,139103993299117),(1166,139104932921525),(1167,1139547609687875765),(1170,9335178530961013186717),(1171,136905372663977),(1172,9298280542513844240600),(1174,1288081174165667865),(1178,113262180384815),(1179,9335174031211019157681),(1181,1121528814004191399),(1182,34156139337734042256015377),(1184,1842034374364004401),(1185,139101174210705),(1186,1288079527045980215),(1187,138555110088923),(1188,4169450606599229603919),(1189,133605562745051),(1190,16980517099),(1191,34155991763781452579602449),(1192,12618090910408166268950),(1194,15975704559553589149743),(1195,139104932790453),(1196,51681073520666),(1197,76171514204273412018700456),(1201,133606636609758),(1202,133606435176655),(1203,1089973376687440038),(1204,7121285486199465959596),(1207,129208120230075),(1208,133606435250398),(1209,14497276111),(1210,1914157942321053744),(1212,136905574064281),(1213,14020966716625669070901),(1215,508960090515767375),(1217,9335178535359059763379),(1219,106115020095645),(1220,128108541165735),(1222,15973802023),(1223,134706416238771),(1224,15704998057),(1225,8781704147854872199343),(1227,137455262449846),(1228,137455397134517),(1231,137451437211762),(1232,1121530463741853864),(1233,8929260061856581927062),(1234,139104530317534),(1235,139104194748638),(1237,133606837936350),(1238,111829918476942290041921591),(1239,129207516127419),(1240,15772377295),(1241,1878064824006098994),(1242,139103993315535),(1243,132504104689837),(1244,1126032413765877934),(1245,139105000169715),(1246,76473782561672416254722225),(1247,137455128527055),(1248,8486511180284925698087),(1249,51681073520669),(1253,1080994768090366118),(1255,13825605679),(1257,1135039063265108155),(1258,927843788289327131),(1260,12987070831177568550941),(1262,563001634830377010),(1263,15705022650),(1266,9335169526511208620205),(1267,193528073035864),(1269,10552361866756515913757),(1272,75869024454392285444341929),(1273,119857236893723),(1274,1135026963334570077),(1277,12081045672),(1279,76473782561672416254722220),(1281,1139516821147615392),(1282,1121530463741853863),(1283,76171514204273412018700455),(1284,1585329197751697487),(1285,13577348635934797389872),(1286,111225640025577860217970735),(1287,139101174456496),(1289,1004422028345139366),(1290,229255423025250),(1292,137454457438415),(1295,9150404799260976144438),(1296,103915929870504),(1299,16309248178),(1300,106114617516192),(1301,1117015867252736089),(1302,7896134288640320413774),(1303,134702456807590),(1306,12953452717),(1307,12685050024),(1308,139101174358189),(1310,139103993315503),(1312,132506252353583),(1313,9261355500028149792934),(1315,76171514199768713148104873),(1316,106115489980583),(1317,1044958273214808153),(1318,842273747646120104),(1319,4464634545523806421080),(1320,8486321995566612815926),(1321,14698610903),(1322,15503909071),(1323,106115020071065),(1324,106114214731921),(1325,139104194642107),(1326,139104396075230),(1327,16980582643),(1331,1117027410715844795),(1334,13208386729564038815782),(1335,139101174407344),(1338,15906717882),(1340,563001636575256635),(1341,133053592060083),(1343,614091106047884545612613812392),(1345,9187577558970112794791),(1347,9298285036216658911388),(1348,128655813984432),(1349,9150666055327893749926),(1350,15503581350),(1356,133606636503259),(1358,136904768463029),(1361,15503646895),(1364,100617260769455),(1371,132504104591533),(1372,8892272009660383592600),(1373,106115557187752),(1375,15704957102),(1377,132504104698025),(1378,118209782366361),(1380,137454054768859),(1381,1071985918629044411),(1384,123708011675793),(1386,8966153550553756868782),(1389,106115422871725),(1394,106115489980585),(1395,137454054662319),(1396,137453652009114),(1397,224852074258438),(1398,1914091971019407408),(1400,76473708765686720051503284),(1402,76473561182700542774075564),(1404,1121520016837755031),(1405,136904298930327),(1406,1135041808822624435),(1407,1878064824006230066),(1409,1040434330542112918),(1410,130857387352233),(1411,4612231017210527318076),(1414,9298280542513910939817),(1416,137454927143119),(1418,123708011577497),(1419,11437499272096421175318),(1420,1139513522210095258),(1421,100617059377302),(1423,8486430115490425069607),(1425,3948017612972643278870),(1426,1139547611365474472),(1429,139104933011688),(1430,8265123242997524987979),(1431,1139544861982597307),(1432,117659959230487),(1433,123159933321309),(1434,837755298705260571),(1436,139101174407328),(1438,8892402623949275529263),(1440,119856431841327),(1441,1396163716999208998),(1443,14899929111),(1444,129204697292968),(1445,837770148085809267),(1447,53330676514872),(1449,14361747479),(1452,1085495067438227601),(1456,13651108587333000773682),(1458,9335174029561080225960),(1460,4612194976866689835055),(1462,8929061901823508865193),(1472,6899906539617705623720),(1473,1425552),(1475,15906275496),(1477,130857387303081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1950159 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc32b8221005d 0x143c05680cb019a 0x25c002852f0a4e 0x50c416402f8242) (w 0x4cc08282530382 0x25c133826b10a6 0x1b64010862080e7 0x1bdc38189b1019a)) (q (w 0x196c583835d06ce 0xbc38e865b0442 0xbe002812100e6 0xc8c417882704a5) (w 0x199c12281fb04ce 0x25c01781fb12ca 0x334384402f800a 0x1ce3338153001e))) (q (q (w 0x143c293811910c9 0x198437e80910a5e 0x10ec27a84c70d52 0x29ec4f5407380e6) (w 0x14bc293807304ce 0x199a039c6a90cc2 0x7ec4b280ad8952 0x1404b802f00e6)) (q (w 0x1ce06d8b6c805f 0x1f8c318831f149d 0xc6420d844e8233 0x12040fa81ef0642) (w 0x7dc3828639074a 0x142c1f085ef0232 0x304276813f0a22 0x1e744394121818e)))) (q (q (q (w 0x4fe133826b0482 0x1b1c04b802f0242 0x30408c87088243 0x4fc3898721018e) (w 0x163c01780970242 0x18ba002c6cb000a 0xfcc2e884cb1432 0x25bc38087050902)) (q (w 0x143ab821f001e 0x143ab80ad0cce 0xbc2f48670805f 0x1455180050eae) (w 0x8842f88160805f 0x87c38486550d3a 0x1cea04bc00f0eae 0x1c2432a869d0442))) (q (q (w 0x3343ab8760815b 0x10dc27a84c7015a 0x199c0078005012e 0xbe0028aa3005e) (w 0x25e434843f0449 0x195434e81370e01 0x10f454c82fe8183 0x30406681470ec2)) (q (w 0x25c429785270a1e 0x1742060c667001e 0x2343f8834d1296 0x46632a869d0e02) (w 0x486110808d0405 0x1401780970181 0x1c0c06687e0805f 0xbe333800f005e))))) (q (q (q (q (w 0xbc38480cd05a1 0x145518667001e 0x37c0c18258805f 0x9ac0998005045e) (w 0x199a060c02f04ce 0x30442980e10a76 0xbc133826b0296 0x4de1bd84528183)) (q (w 0x46638481190e05 0x24d404684db0a6d 0xf54208865a827f 0x192432c89550b82) (w 0x46409b84a9027e 0x13f40ee830300a6 0x4cc12981a50392 0x99c13582150296))) (q (q (w 0x25c333800f12e2 0x30601780050182 0xbc060807b04d5 0x19ac15c402f800a) (w 0x1c0436987030c36 0x314333800f0e12 0x8cc3ab8267018e 0x1ee017800512de)) (q (w 0xbc060c0c70955 0x214a08cc667001e 0x464133826b07d2 0x127a03dc07b0cce) (w 0x29e002826b014e 0x29c438833508e5 0x2a8c017811900f6 0x1c22002c6cb000a)))) (q (q (q (w 0x2bfa017c677001e 0x21e40c784810786 0x2b1437f87050e02 0xbc33380cf001e) (w 0x1ee0028017093a 0x61456189f1054d 0x2ae44df803501b6 0x32c4e78005136e)) (q (w 0x21ba01ac07b0cce 0x1401a82331586 0x76c084819c806b 0x1764236818f105a) (w 0x1c0443c84810786 0x199c00786ff0e0a 0xd4066807b805e 0x1410b8005093a))) (q (q (w 0x11b41e1825e806b 0x29e43c85d90902 0x29c32e81210d49 0x1fbc416818f0c06) (w 0x31c333852f0a1e 0x334168807b019a 0x2b203dc66700f6 0x1fe41ff40a78956)) (q (w 0x131c33387550a4a 0x29c066807b122e 0x1403d8917098e 0x1ee01a8667001e) (w 0x143c34a844d0c99 0x1b7a053c0350a5e 0xb418a862716b2 0x199c00280a7003e)))))) (q (q (q (q (q (w 0x90422b40a7806a 0x1dac053803504ce 0xd6365800500f6 0x1ee3e38b471189) (w 0x334053c4311679 0x2234265807b015b 0x5c0028035001e 0x1ee333800f0182)) (q (w 0x88404689590d39 0x3c34e802f0caa 0xd405681198cce 0x1ee03d8667000a) (w 0x3c03d80c70d81 0x23a42ee407b8cce 0x29e48580a6826f 0xd403d81370232))) (q (q (w 0x111c2394119800a 0x1ec4748119026f 0xd63338005006a 0x63c0488a270de1) (w 0x1954110880312b2 0x199c007869d005e 0x143c17f824a80f7 0x3343aa852f0a4a)) (q (w 0x124333807b128e 0x3c0608035000a 0x1f4c304407b8cce 0xffc125801f0176) (w 0x14bc292850f05a2 0x251c333890b0eaa 0xd4002804900f6 0x1403d876b026e)))) (q (q (q (w 0x2cb416587fc8093 0x17443e382210ee6 0xbc32a87010de2 0xbe333800f0d3a) (w 0x3044d58667015a 0xba03dc667001e 0x1ec33389ab014e 0x1ec09b84311532)) (q (w 0x10c404b80471532 0x5c01a89ab0092 0x3bc0ed4017800a 0x5e41328abb0416) (w 0x1400b843509ea 0xd62058a74805f 0x5e421a87ef14fd 0x1fbc3e484f50816))) (q (q (w 0x5c0178179086a 0x14c406f4047800a 0x1f24023806f0846 0x5e421a802f00e6) (w 0x1ba017c005002e 0x10d401781fb10d2 0x10d44228005002e 0x2bc2002c005002e)) (q (w 0x8d408587430812 0x283c0028a5b0432 0x60200bc841000a 0x175406f8abf085e) (w 0x20fc11a8ac3097e 0x5e00284bf002e 0x992017c3e11291 0x5c11a8a5b028a))))) (q (q (q (q (w 0x2344424017800a 0x20b432a869d031e 0x53c06d8943019a 0x11e333800f10e6) (w 0x140238b3910e5 0x1261328047802e 0x1bfc380872914d9 0x2562037c7030e0a)) (q (w 0x51c03dc9550ea2 0x3842d9806f019a 0x924429852f0bfe 0x3c0028049042a) (w 0x11c13580170cce 0x11c4da815a808f 0x2212023c667000a 0x10540c784ff0126))) (q (q (w 0x129c50581db0372 0x142c07080e501d6 0x13b44aa853b0e62 0x1c04394852f0bfe) (w 0x1a7438186ff0e0e 0x180c4488a4e8093 0x26f423f81bb0a32 0x2c13280470972)) (q (w 0x20b2037c667000a 0x334037408d9182 0x52c4de847f0092 0x5c333800f04ca) (w 0x12600280470972 0x199c02489650489 0x270c32a4047808e 0x1ec29740498d3a)))) (q (q (q (w 0x1240668667028e 0x8541248667001e 0x11e0028017008e 0xd0a024c4e108e9) (w 0x9ac10a808d031e 0x11e023801704ce 0x11c0028a390239 0x140238a3d002e)) (q (w 0x1be26a86a6808f 0x1eaa03dca3901bd 0x217436986f10866 0x199a049c053005a) (w 0x219432b40978e8e 0x2b641086ba814f 0x103c19786bf050a 0x1b241e18403080e))) (q (q (w 0x30652e86c50d86 0x2694072c43302b5 0x25c43c85bd0182 0x25e02380050cce) (w 0x3bc08e8a430ec5 0x29bc4d280df0f52 0x25c0bc843513ca 0x5e0028017008e)) (q (w 0x5c333875702b5 0x296c0398382808f 0x5c023843f134a 0x24c1824047800a) (w 0x3c34e852f0a4e 0x10c452d86670016 0x160028017008e 0x140ad8431103d))))))) (q (q (q (q (q (q (w 0x211400b80470cce 0x1600b80470862 0x2e35581f30c61 0x1af200bc8b30af9) (w 0x2394368404780ce 0x228c35e40938d2e 0x4a45054097861a 0x15f44a085070e5a)) (q (w 0x293c0f881ed05d2 0xafc28885cb052a 0x3063a288490576 0x302075c4410559) (w 0xe8400286ab012e 0x25e36586c70d86 0x1aea060c2d516c1 0x12ec3b1410b8546))) (q (q (w 0x4a624088f88233 0x1b5209bc1c51305 0xe4436c413f8722 0x1b3447786c4828f) (w 0xdbc050414f8d8e 0x1f641bf88110682 0x1aea0a9c8410986 0xe4436f415f8722)) (q (w 0x54e0a987be82c3 0x54c0b4c38d0d7d 0x5a441887d882a7 0x1cc444884a482df) (w 0x6061f0837f0bea 0x6040a7834d1065 0x53e36386cd0902 0x53c36583251251)))) (q (q (q (w 0x54c3ec86c90d86 0x53e0b4816f0f7e 0x4c41a0836d0859 0xdfc0af8439081a) (w 0x53e0b4814f0fb2 0x1b5a0b7c3910db5 0xdfc15141818722 0x13bc1bf82ac8327)) (q (w 0xa7435d4197829e 0xf0c18385b10802 0x5843e282fd0902 0x4fc0a3818102de) (w 0x54c1bf87bf032e 0x4fe0a784bd098e 0x1f641bf882b0f7d 0x1f6209fc169027e))) (q (q (w 0x4fe0af813f1042 0x57c09f843d0325 0x193c0908696828f 0x1f64163815e829f) (w 0xc944b94147828e 0x4fc0a387d90eae 0x200209fc7bf02be 0x1a42bd41478abe)) (q (w 0x1f6419387d9027e 0x1efc1bf82fd0f7e 0x54e113880c827f 0x1bf20afc1870cf5) (w 0x58638d86df0716 0x1b1435d8b230d7d 0x8430c416980a6 0x4fc049813f11ca))))) (q (q (q (q (w 0x4fc04d83388127 0x1dca0b7c85d0b2e 0xa1409f80910442 0x104440d84ec8303) (w 0x5a434a4187827e 0x13c426084c5060a 0x10d427a4169869a 0x61e14281868327)) (q (w 0x2f20cbc81904d5 0x80a0cec13f0f16 0x148435587750436 0xed4029886504ce) (w 0x13841ca82fd060a 0x63c1bd83770c9a 0x6e609f86bf0136 0x229c1ba83951055))) (q (q (w 0x167428782068377 0x13cc20686c50716 0x137424683731146 0x63c04d81b90376) (w 0x1aec4cb847d08ea 0x5a41a681fd0d7e 0x3b607684d08373 0x76630e80e90c19)) (q (w 0xc020f6c13f1095 0xd9439f41ef8662 0x1fec0f8c13f1112 0x11f40c788410cfa) (w 0x7d6365847508fe 0xcc20fbc3b504cd 0xbf40fb837710fe 0x844a1861283ef)))) (q (q (q (w 0x7d40fb839506ee 0x6ec23a84e1091a 0x5a40dc86bb0d2a 0x6e609f85e482d3) (w 0xe9a05ec13f0179 0x4fc19d41bb827e 0x7de09f833883eb 0xbda101c13f0751)) (q (w 0x4fc17c420b827e 0x86609f82f4842f 0x2122112c13f0679 0x4fc4324229827e) (w 0x8be09f8888845b 0x1442122c13f1115 0x4fc39f4249827e 0x95e09f852e84ab))) (q (q (w 0x21e212cc13f0bfd 0x4fc3aa425f827e 0x9ce09f84ec84d3 0x231213cc13f1109) (w 0x4fc49e427b827e 0xa2e09f87448513 0x2362148c13f13b9 0x4fc1e7429d827e)) (q (w 0xae609f846a854f 0x24b2160c13f0a19 0x4fc4a742c3827e 0xb4609f88a88597) (w 0x2da216cc13f1005 0x4fc39642db827e 0xba609f84a285c7 0x232a178c13f0a75)))))) (q (q (q (q (q (w 0x4fc4ac42f5827e 0xbe609f8a7885ef 0x6207fc13f01fd 0x4fc0074019827e) (w 0xa5609f8294801f 0x2762097c13f025d 0x4fc04042ff827e 0xc0e09f887a8103)) (q (w 0x4a2002c13f0009 0x4fc04b4129827e 0xc5609f897e812f 0x239218cc13f0f1d) (w 0x4fc0534321827e 0x4fe2c8820a814f 0x9941db813908c1 0x4e6277817f04d6))) (q (q (w 0xfdc09c858908f5 0x9d410b41398962 0xdbc050834a8647 0x1ea2050c3930682) (w 0x217459a432f9576 0xc742be4335817a 0x28bc2594317862e 0xdc00a80d0863b)) (q (w 0xac41a88202806f 0xce626584f481a3 0x223201bc0370075 0x149c12b403b897e) (w 0x6600c86b08677 0x7520f6c2d503d9 0xcf62798509131a 0x117c0ba80030035)))) (q (q (q (w 0x26b200dc4f307ee 0xe4c35f4147828e 0xd162cb82248687 0x1af21a3c95701bd) (w 0xd144214365872a 0x59c0af4345811e 0x12f41b68ac882bf 0xda6010861282cf)) (q (w 0x24021b5c4271249 0x238415c436f8492 0xb5436186c50786 0x26ec35f86c90ec6) (w 0x13c41ce839b0d7a 0xae6219858d0546 0xb041a6836b1665 0xe6c4ab801b01be))) (q (q (w 0x1b0415784f1073a 0x6e21982ad058e 0xb1e1e18a1504bd 0x116436284af0d92) (w 0x1b0c00d840f0842 0x4bc19a869a8037 0xae42c6801a86d7 0x142c139401b8d76)) (q (w 0xdd60668a028573 0x5221bbc1c51341 0x85a1bdc4f30f3a 0x8f41c3437f8b22) (w 0xe164d9825e8707 0xd5c11280990ae9 0x9dc13787af06b2 0xa142d0825f066e))))) (q (q (q (q (w 0x2b945c082648133 0xb5404c435795b6 0x89414f82168133 0xe1e463825686b3) (w 0x6ea1c4c81b04e5 0x12fc274438b86a6 0xe46001832c871b 0x14021d2c5bf04e5)) (q (w 0x74c11183a7807e 0x15c42a8825b039e 0xdbc12b816302ba 0x74c0da83a68447) (w 0x15c42a8825b039e 0xdbc12b816302ba 0x58e1f0829c82bb 0x27fa0e7cae501bd))) (q (q (w 0xfb21d3c0dd0926 0x161413443a98206 0xe2614283888757 0x8921d6c4c508f9) (w 0x1a2416a83b7850a 0xee634686830cfe 0xeee184830b0af9 0xea21d5c3ab0b55)) (q (w 0x1e5c4a841238246 0xb021d4c30f0e6a 0x4fc13443bd86ce 0x25a1e4c275027f) (w 0x101a1e5c4f3087e 0x66413c43a5874a 0x99c02f826a879b 0x4863bb812080bf)))) (q (q (q (w 0xca624c83290961 0x1aa1e7c3970005 0x256a1eac32512f2 0xe421ecc1a30352) (w 0xe121c8c2fb15f2 0xe5435f86bd05aa 0x1aa1f3c6c90726 0x11fc1f3800300c2)) (q (w 0x63c33383910966 0x1fd425840618352 0xf0c12c810d0bb6 0x4540a486c513f6) (w 0x13cc1ee86c300c2 0x1b240eb81a3031e 0x1ce436240618352 0xf9e131843f0723))) (q (q (w 0x1aec21e84390721 0x13d41f38667005a 0x11fc57e846d097e 0x1840d486c9031e) (w 0xa944f386c08723 0x12cc35d830707aa 0x9a43b38391005a 0x20ac03543918cce)) (q (w 0x3c360406b8f6a 0xe42035c06b07d3 0x13d21c8c25f0bb2 0xa141d242118422) (w 0x13bc107834b0d7e 0x1b1435d821107ce 0x1b241c8811501d6 0x862030c0610352)))))))) (q (q (q (q (q (q (q (w 0x1c0a108c3c90f82 0xd54160412b8256 0xe461ea84b286ab 0x2c340ef8b031141) (w 0x1840d181a901be 0xf561f486668347 0x8241f483570ccd 0x1e9445283d486af)) (q (w 0x2aa21abc35703b6 0x13c42728a6f038a 0x1524588816887cf 0x1ea1f5c4f309e2) (w 0x47203dcae507ce 0x91c27984f1081a 0x1ca03dc35700f6 0x137c12180df08ea))) (q (q (w 0x282a1f3c4f1048e 0xf7436186c70572 0xf9c3d4840f09e6 0x29bc0a5835700f6) (w 0x2b9406f8a6f0286 0x4c41ab807b07ce 0x2ca03dc6cb00f6 0x2ce3338a29130e)) (q (w 0x37c27888a700e5 0x5dc0d882c08573 0xe7417581c104ca 0x177c32e43e7958a) (w 0x2f21f6c18f034a 0x143c1f681dd00a6 0x1dbc2d682d50a4e 0x26c35e830d0376)))) (q (q (q (w 0x14c177872487db 0x1bbc3b7859905aa 0x26c1f681bd0cc2 0x1ec3658a5707ce) (w 0x1b2c3348228837b 0x199c03d82b9037a 0x15c37741bd86ae 0x35c36f85a7073a)) (q (w 0x189c3d8809b0042 0x31413286450c0a 0x1744059824114ae 0xae419981bd06a6) (w 0x1a541ab866700f6 0x5ac51a407b86ae 0x1ee333807b0167 0x80c36f82b50e41))) (q (q (w 0x4ac15a8a2c837b 0xbbe1ce86e28573 0x77c0ee81c11491 0x6c4162859e87cf) (w 0x1b621f6c3e108aa 0x1bdc310839b0042 0xfb6139850b07da 0x18741cd80210da9)) (q (w 0x1b2c03d83ed0de6 0x5e40a586c1027a 0x25d413943ed82ee 0xc72095c12b1496) (w 0xa2c183831d8286 0x5dc360839b0362 0x19221f8c3ed02f2 0x18b42ca8a5711c6))))) (q (q (q (q (w 0xb142b683a90b46 0x1a6c307869905aa 0xea635186a50d52 0xa2c4fa8a570255) (w 0xbd430b412b8582 0x4ac16280d70c32 0xb541a9816e81af 0x1ec437b871d0dd2)) (q (w 0x22640a583a901ae 0x1b0409e835709e2 0xf9c0bb817900a6 0x35c17d831c81af) (w 0x35e1f383ed07e2 0x124c17d80790111 0xf9c1f680d712ae 0x1b2c18682fe81af))) (q (q (w 0xd9c28f83810b46 0x1c4c32b80a70dca 0x29e36083570d3e 0x2f4097839b13a9) (w 0x193c1cd86528257 0x4ac28f85a305fe 0x9ea095c30d0792 0xf243b8412f8f86)) (q (w 0x4ae097830d0256 0x1aa403783030c91 0xd5c365807b0256 0x90405386c1027a) (w 0x35c5378265042a 0xcb2037c3e700a6 0xf9c03784b300f2 0x1be06b82650392)))) (q (q (q (w 0x1bf437c88590251 0xfbc25986cb00f6 0xe6417d80671106 0x9040e4806f05da) (w 0x35c5378265042a 0x21141f386c1027a 0x28141f6406f89e6 0x99c3dc81c90f7a)) (q (w 0x4f4037816504d6 0x1ee05980de80df 0x1bc05984f30579 0x1bc1ab811680df) (w 0x41449b8966814f 0x1b4c02b82ee8167 0x28d206bc02d10ba 0x1bc33387fd02fa))) (q (q (w 0x1bc333800f014e 0x3c16c869c814f 0x35e19d80d68253 0x9aa095c18904c9) (w 0x4f6066812f82ee 0x9920b2c58d0d8d 0x8d402f417d9576 0x1bc27a405f84ce)) (q (w 0x294416542bd95ce 0x183434787951516 0x52c0bb8171074e 0xb16342814906f6) (w 0x77215ec4410579 0x277a115c1df0456 0x1262165c26503f6 0x214c54184d90392)))))) (q (q (q (q (q (w 0x1455182650596 0xf7419442bd857a 0x50c0ed8967038a 0x2472165c441000a) (w 0x110400289671396 0x2a0c249879c85b3 0x5c400282cb05b2 0x2a0c247879c8597)) (q (w 0x5ac165858903b6 0x1435d82bd02e2 0x149422a828c82d7 0xa3612482690b96) (w 0x8b2035c06b0009 0x1f2c1c841218242 0x1ae0358666857b 0x50215ec2bd0009))) (q (q (w 0x8042b087810062 0x1862018c6a90e42 0x10441ae84d3003a 0x188430f86090fe2) (w 0x8042ad85ef003e 0x50200ec5530ea2 0x7412582cb8aba 0x288200ec0cd018e)) (q (w 0xc400e826b020a 0x760c780e1042a 0x1bba018c8290009 0xb2c11086450ab2) (w 0x50429e85250476 0x52c06680c70496 0x8ee3da826504ce 0x8ec0e0801d035d)))) (q (q (q (w 0x63c0ef80e10cce 0x1ac018800503ba 0x185c0ac82ca803b 0x149447a41598dd2) (w 0xb2c3a881ff0ac6 0x31c43a415982b2 0x9940a582f083ff 0x3843338159042a)) (q (w 0xc43da81dd031e 0x740ff806b03be 0x3342c14159800a 0x9ac082849e83ff) (w 0x7fc0ac824a8477 0xa3200ec667003a 0x5661ef82a3055e 0x1d44132821505a1))) (q (q (w 0x31c12581590296 0x1ed40c786670476 0x259403884390062 0x77c00e88dd03ba) (w 0x22c2018c00500d6 0x7421c80310592 0x1bc43d58708803b 0x80410382210122)) (q (w 0x10f40a085390eea 0x1a02018c00f0caa 0x1c6133826b10e2 0x4a20a0c1050b6d) (w 0x5041328129842a 0x1ac0ee818f03be 0xc20a0c667003a 0x7141328a050296))))) (q (q (q (q (w 0x1c406281410382 0x7740c781df01c2 0x7434e800500d6 0x743fe8667001e) (w 0x5ac35d8667001e 0xc652f8966803b 0x77c0c780530241 0x227c0ed406b83b6)) (q (w 0x4a2038c1a502a2 0x6bc0bf82650272 0x1f2c259818f01be 0x1ff2094c005137e) (w 0x1ee41328189057a 0x3c0ed81df0252 0x268a007c01d137e 0x75c0d281c510da))) (q (q (w 0x4a40b2808c8253 0x21b4416408d888a 0x23413281c10392 0x37c49d8190811b) (w 0x3c002808d137e 0x291a007c01d0cce 0x614002859312ca 0x3e00e8433001e)) (q (w 0x7400780230009 0x2354168400f8d76 0x2ae4154408d84f6 0x9040ee84b300f2) (w 0x1ea421a82eb0392 0x28dc002817904d6 0x164c00240798f52 0x1e406c811d03f6)))) (q (q (q (w 0x3e00e800f0d76 0x3e00784a1014d 0x2a41ec401d86ae 0x1e6132848b15aa) (w 0x2b6c115806112d1 0x128400780050153 0x12840024129803a 0x1840ef4139803a)) (q (w 0x26bc08d406183b6 0x199c25087a5139e 0x7402f80cd0252 0x1aea007c00f0272) (w 0x12fc404401d8866 0x4e61ae81808253 0x1a2a0a0c4350795 0xf8402c4151858a))) (q (q (w 0x5ae18681b882b3 0x120bfc0630645 0x13cc2064005814e 0x6161b4800e8303) (w 0x612002c005019a 0x3c4438005025e 0x2ce06d80b3000b 0x141fa8b2b0f0d)) (q (w 0xc2059c0b3025f 0x2d92018c00514de 0x61600280db151a 0x4fc139829b15d9) (w 0x3c1ef814b0d7a 0xc1c0e081dd00a6 0x7242598a9d064a 0x99c135813301be))))))) (q (q (q (q (q (q (w 0x1b0a09fc6c7000a 0x1af400783070792 0x4140ef805305ce 0x4fc0cb832504d6) (w 0x484389413f800a 0x48437741898cae 0x4860c483c90ca2 0x63c0c4cafb03b9)) (q (w 0xc1c00780c70242 0x48609f8005064a 0x181a0c8c0210c2d 0x4840c880570042) (w 0x33400287b5064a 0x118a090c00f027e 0x12d449483f900e2 0x4fc0638121000a))) (q (q (w 0x8400741218d2a 0x69607a87608323 0x1824307862700d6 0x3c14b81210322) (w 0x1ae09f80c7019a 0x1403581a500c1 0x3c14b813f019a 0x1405480788243)) (q (w 0x12d203cc12100d6 0x5f40d181090312 0x18403c82610462 0x1ae002813f00d6) (w 0x42403ccafb0969 0x29bc132824701be 0x140358a0f0062 0x37c22e80ef1346)))) (q (q (q (w 0x29bc50782470062 0xc6002806b04ca 0x2d9406f8a3908ad 0x2a600289370166) (w 0x2814082849313f5 0x1ac01880a900c2 0xf4425a4031800a 0x13a41d983b514b6)) (q (w 0x41407a80cd026a 0x18402f8235097e 0x17e018806b000a 0x3c3338297043d) (w 0x4842c1849e8243 0x486035805f0166 0x28e407a818501bd 0x17c059812101eb))) (q (q (w 0x37a02fc03100d6 0x29bc5078247025e 0x1ac018805f04ca 0x17e443800e8063) (w 0x37c02f8a5f00e5 0x9945378a0f048e 0x2cc07a405f800a 0xc41ea805f0152)) (q (w 0xf5202fc03106ae 0x1cc1bb406b8062 0x1ac551805f0932 0x1ce002806103b6) (w 0x1e7400280611511 0x14039807103f6 0x1ac018806f1546 0x14038807a80e7))))) (q (q (q (q (w 0x1ac551807301de 0xa24183892880e3 0x1b1c36286130822 0x52c0bb86c10d9a) (w 0x1c450381c904ca 0xc45518a0500be 0x1c60358073000a 0x3c14b80930d29)) (q (w 0x7740298075098e 0x72413281771142 0x258c02f82630932 0x1cc50280710876) (w 0x14018806f1546 0x131c03a403180d6 0xfa455b866680bf 0x1744114406b8062))) (q (q (w 0x12cc183811d00be 0x1f3406f82410392 0x10d4053802300d6 0xd5c1f486670f52) (w 0x17e36080050062 0x37a035c0cd1215 0x1dac1358133050e 0x1be018800504ce)) (q (w 0x3c14b81790ec1 0x3e018805f00d6 0x8c129806b946a 0xc402f806f018e) (w 0x1400782650382 0x8c4db81a280df 0x1be03780050062 0x1bc0ee807900bd)))) (q (q (q (w 0x7241c84071800a 0xc403883f701be 0x774007826500be 0x16035800500de) (w 0xe2a007c0f900c1 0x15411740318fe6 0x17e31c870703d6 0x582035c1e9045d)) (q (w 0x7cc353406f8746 0xe540f740718c5a 0xc02039c1a900d2 0x1d61e98475095a) (w 0x1a403984f309e2 0xd4c2e640738352 0x1b343638411056a 0xf7c36286bf0d76))) (q (q (w 0x11d452f847f03c2 0x163408a8399073a 0x13c41ca80730006 0x229c2f9874c80f3) (w 0xfac27984f101be 0x1cc00180f100f2 0xe54360839509e6 0xeda039c4f108fa)) (q (w 0x109c3a640798136 0x13c4246891909e6 0x75c03a407b87d6 0x1d627884f301a6) (w 0x126c03d8b0501bd 0x11d404e84f300ea 0x17c342407589e2 0x1cc03a899680bf)))))) (q (q (q (q (q (w 0x4ec206407389e2 0x1ee08a899680eb 0x13cc27880d908b5 0x13c408989968127) (w 0x1592049c09301be 0x27627889d309e6 0x168c26881bd0e11 0x234c290851f0f32)) (q (w 0xe741ca84f309e2 0x2a658d8b48814f 0x24c053836b00a6 0x17441cc809d022a) (w 0x942053c3950732 0x1d405c40b38222 0x2941f5804f014e 0x45405984f109e6))) (q (q (w 0x24c002809d0732 0x1d403380a880eb 0x13c44618093013a 0x13c403d807c80eb) (w 0x37c03e817506f2 0x13c403a840d0846 0x414509407589e6 0x229c2798a47124e)) (q (w 0x241c08e407b89e2 0x1b6203ec07501b2 0xb449a86df05b6 0xe543338019073a) (w 0x1ec0778841000a 0x2e203dc07d00ea 0x29405a407d814a 0x1f200ac01501aa)))) (q (q (q (w 0xe5400ac015025a 0x2104002839907d6 0x19c03d80df009e 0x1fa4443407d83be) (w 0x1dd43d7806f029e 0x1f42e8836b0a42 0x77c029847d031e 0xe7427984f11082)) (q (w 0x1be1cc8075072a 0x1f627881d708f9 0x1aec36281390d29 0xe7432686cd0d7e) (w 0x126a049c39900ea 0x58c37b408b8116 0x184204ec3530de6 0x1be037807d0116))) (q (q (w 0xe6406f80050029 0x24c03d839507d6 0x56420806f009e 0x43c0e8404f86fa) (w 0x1d7a027c04f073a 0x1be027856f0f66 0x52203dc7410da1 0xe5400184f300de)) (q (w 0x37c0ba814880df 0x5cc0a4407d89e6 0x74c0d980428117 0x18cc02a827b03aa) (w 0x154401680250052 0x3a41ce846504ae 0x9401686d4804b 0xe7446f8025873a))))) (q (q (q (q (w 0x37c0fe808b0cce 0x1cc00a804f00de 0xadc306404389e6 0x15633f86830d22) (w 0x1adc010807b0dbd 0x199c03e81b10582 0xe740218055004a 0x13c00a839900e6)) (q (w 0xe54360806f03fa 0x10e1ca86c0804b 0x282452c87a70e5d 0x1d9c0d883071102) (w 0x9a416082290f32 0x13cc08487d504be 0x17440828265042a 0x15608282650466))) (q (q (w 0x274037c1e704d9 0xad446d83e30446 0x1bcc34186af062a 0xd4c1af83630da2) (w 0x1ba03dc2490b96 0xd3c0ae827103d2 0xc5415a80d10542 0x1c4c37e86910d72)) (q (w 0x16140a6807b0dbe 0x5a037c2690ece 0x1ab415d82bf05ca 0x8a436f80ed1102) (w 0x1e640378a090406 0x5e134876704be 0x9fc02282e105b9 0xe2c3a0884d03ea)))) (q (q (q (w 0x1bdc14280d106a6 0x5c36c87150e42 0x97c13487af0ece 0x42408287d500aa) (w 0x7f4279846501fa 0x9402180df01c2 0xe541cc839d05da 0x13c00a807500e6)) (q (w 0x562788015132e 0x2c6a00bc00b0d95 0x961ca800300ce 0x37c278812d102d) (w 0x10e00a899107d6 0xc8433380531635 0x1bc434e863901ae 0xb450686d8809f))) (q (q (w 0x172c58d86670032 0x14190824900a6 0x1bdc42c802e8033 0x161c14a402f8da2) (w 0x64351869300e2 0xc5200cc005005e 0x6436a870d0e56 0x37c01286cb009e)) (q (w 0x2534206840f084a 0x13c4279839d0732 0x10c039837d072a 0x6600a8a5f002a) (w 0x99200aca5f0029 0x7c43fd879d14ce 0x210400a86cb0cfa 0x11fc23e818f0032))))))))) (q (q (q (q (q (q (q (q (w 0xc012c4f108ea 0x644208069072a 0xc19840198602 0x541ca8019004a) (w 0x13c44cc8610802b 0x6041df4015802a 0x25ec09384fe8033 0x97412d810109ae)) (q (w 0xbe13f8124804b 0x223a021c5971171 0x32c3bf404f8486 0x70c473405589e2) (w 0x86c1024067810a 0x24240e3806680df 0xcec19a4067810a 0xebc1d9808300a6))) (q (q (w 0xe4c03383730686 0x19e1b983af0766 0x1c6047809b0c91 0x265a039c1ed0d91) (w 0x13c40f686c9011a 0x26c1ca86bd069a 0x1a541a181a10436 0x210401c40758d56)) (q (w 0x38c10981c300e6 0x13c400486bd0146 0xdcc1a68393072a 0x19c03a83af0766) (w 0x261a181a1011e 0x241cb83690d75 0xe64f983c48013 0xdcc036805100fd)))) (q (q (q (w 0x1402783af0766 0x1f5a004c3950012 0x149c05e4051848e 0xd34033c1f70b3a) (w 0xe5400480051662 0x7d4137828280db 0x14841c787af04ee 0x1a3432085690626)) (q (w 0xd3403682d50db6 0xe5400480050d7a 0x5bc353406d872e 0x1d61d98b3880e7) (w 0x13c41d9804904cd 0x1c8c16a80728093 0x99c3ef807100da 0x2cc435e834d032e))) (q (q (w 0xebc00486bf000a 0xe541c983730766 0x14403a80df0092 0x23c32640498766) (w 0x1b2416a806700a3 0xdcc1a683950d7a 0xd9402b863080cf 0xe4c35f800900ce)) (q (w 0x57c0c7822e80cf 0xeb452f867d00ae 0x18f2036c6311082 0x166c31b862910c6) (w 0x128413d826900ae 0xe4c01c83950d7a 0x1c61b98009069a 0x1af2039c61100cd))))) (q (q (q (q (w 0x241ca807100da 0x62004c0670092 0xecc278807309ba 0x261d88009075e) (w 0x63c13d87590cf1 0x192416a83851086 0x149401c869b0d4a 0x143c037401984d2)) (q (w 0x1934355804984ae 0x139c23f80190072 0x13c400483950d7a 0xbdc34a40198726) (w 0x6410a83930072 0x641f7824e8033 0x18c58d860c80cf 0x1b635e827b00a6))) (q (q (w 0x13cc03684cf132d 0x841c98039072a 0x13c4250802d0cce 0x139c2488b870032) (w 0x13c4004806709d2 0x8430640198032 0x19e13d80630cfe 0x13c400c8005132d)) (q (w 0x2c54598827a80db 0xe400c8395000a 0x5c4443406f8726 0x1be00c806f0942) (w 0xb5406088eb00f1 0x13c02a80de80e3 0x13e03780190012 0x1af41c980710d7d)))) (q (q (q (w 0x1560cc84a1072a 0x1bcc161859700f1 0x2182038c63b0f82 0xd6c18880270056) (w 0xa145918319068a 0x15432086f90cba 0x1b41c9803904ea 0x640028b310d7a)) (q (w 0x15602784a1072a 0x13cc02a83dd00e1 0xe541c980390d7a 0x156036804f0942) (w 0xcf410b82750e15 0x66416a85230f1a 0x18f438b86f50586 0x1af41c9803900aa))) (q (q (w 0xe5400c80051662 0x156036804f0942 0x1a0c32380430771 0x1af41cb80550c56) (w 0xe400c8005072a 0x10e027806d0726 0xc1c50f891b068d 0xb54291878d0432)) (q (w 0x1a3434186471172 0x1fdc4d640558c56 0x1c62ec87751002 0x1ce27885210d92) (w 0x139c37d84251649 0x2c5c10a81eb09d2 0x1cc31b86f91002 0x24278804300aa)))))) (q (q (q (q (q (w 0x1bc03680390d7a 0x148c28485210eea 0xe540028b3106d6 0x1a541c98019009e) (w 0x1c42a581d48087 0x1cc11640718332 0x13c400480710cba 0x1af403683930072)) (q (w 0xe5400c80051662 0x1a5402180e1009e 0x1be43c4822c80e3 0x1b41c980710ca6) (w 0x64002804f1662 0x1a5402180e1072a 0x8b42cb83b88087 0x1a54021864700aa))) (q (q (w 0x1b4037804f1662 0xe5c00c80050072 0xe5435e80090726 0xe604d86be8033) (w 0x1af419d883d0726 0x10e34a8631072a 0x11f404d818f04f1 0x13c41c986bf0d2a)) (q (w 0x13c400484e7092e 0x1a5404d82f6809f 0xe4c02782150d7e 0x15621484e2809f) (w 0x14c03181dd0771 0xe4c05281f880db 0x6402180c30012 0x12d444d86c680df)))) (q (q (q (w 0xabc06f89270492 0xcac1e084e9081e 0x2400c80430186 0x4c4037804f09e2) (w 0x1c600484f109d2 0x26c23f81470cf9 0x1b2434a84b30636 0x854126853301be)) (q (w 0x13c19586bf00e2 0x1af400c804300de 0x5fa00cc393072a 0x1b24361867d05aa) (w 0x9a403085910d7a 0x225c25a84a10212 0xe4c35f8019072a 0x6448f853301be))) (q (q (w 0x164410840438012 0x18413486bd1662 0x1af2027c3f50212 0xbcc31d40618422) (w 0x1af402b86370c82 0x297c134859100c2 0xe541c983070656 0x297c02784f307a6)) (q (w 0xe4c00c83070656 0x37c02184a1072a 0x10e00c8009123e 0x642508115110d) (w 0x15e036827a809f 0x24021804f00a9 0xe24362404f89e2 0x103c1cb86bf0d76))))) (q (q (q (q (w 0xe4c278800909d2 0x824028805680ab 0xe5c1c9825f0f5e 0x8fc35f83950d7a) (w 0x25341c9801900aa 0x18c035404f809e 0x210423e867d031e 0x14635e86ab0d96)) (q (w 0x13c02184f1072a 0x73a02ac019046a 0x13c402a84e70922 0xdd202bc009009e) (w 0x46a030c0190306 0x4543b0405780ae 0x37c1cb806100ae 0x13c402a84e70922))) (q (q (w 0x1440048019009e 0x13c41ca8043009e 0x2400c83830032 0x6606c800e8013) (w 0x3740988af115ce 0x2425f8a19047a 0x13d408784428087 0x10c08984bf0012)) (q (w 0x14621f81d0809f 0x24021804f09ea 0x64c00c4043897e 0x2402185d50076) (w 0x66420823d097e 0xa2a01dc0910091 0x143554043861a 0x181c07f861a8093)))) (q (q (q (w 0xc2027c6170c32 0x1643834031863e 0xa02ac6850c72 0xacc2be40038726) (w 0xc5c114828b069e 0x15e134876701a2 0x25413d80410449 0xba020c2690b36)) (q (w 0xc0c1de83870a36 0xd62017c36704d2 0x64a030c2d700ba 0xb4c238406b897e) (w 0x171427b8535032a 0x112420f85c70b86 0x4c00381270206 0x16d453682f104fa))) (q (q (w 0xa3c12f85d904e6 0x1e82003c3c3074a 0x2bd2009c34f06a2 0x19a036c179046a) (w 0x5dc04386bd000a 0x12fc11a81c50426 0x19e0b880df00da 0x9a40a885250ad1)) (q (w 0x21c03382ad0012 0x45410981450286 0x5c406f806d038a 0x1af411a84bf02f2) (w 0x43c11a8265000a 0x1b611a87a280cf 0x8a434282450c71 0x1bc114870680df))))))) (q (q (q (q (q (q (w 0x12d41da832c80df 0x1b406f8a0f021a 0x1c6249823504ce 0x1ce0028a5f0359) (w 0x99c09a80cd0111 0x19c03980db141e 0x8c11a8071165e 0x12dc1da80ce8047)) (q (w 0x37c507810d0306 0x99c057804d0396 0x12fc03880230426 0x181a011c06d046a) (w 0x1365a0801f01fe 0x1343fe80c70145 0x136333823504ce 0x140c04f8009019d))) (q (q (w 0x19c35e8213009a 0x60c11a84bf04ce 0x8c48f80df141e 0x8c094898f00da) (w 0x1872011c00514be 0x181c31281d902b2 0x13600287e1003e 0x19c35e86670cc6)) (q (w 0xaaa038c0050046 0x2452089cf0866 0x2b44033866700e2 0x21c13d4071846a) (w 0x2c7c0ac40738426 0x19fc36a86dd0c66 0x8a402f40758db2 0x1cc0c78137069a)))) (q (q (q (w 0x2cc40028235097e 0x1c40118a2b000a 0x1c0c1f0805480bf 0x15638389c10dfe) (w 0x199c01685b900e9 0x1435e802300ce 0x1be002806e80f3 0x1e4037834d1175)) (q (w 0x8c038806d1456 0x992037c18f0d7a 0x13602680798306 0x3fc03a839b0d05) (w 0x1bc026862b005a 0x1b402f80df046a 0x19c333807100aa 0x1cc00286bd0046))) (q (q (w 0x1411a84bf1662 0x1560028b30809b 0x1b403381190235 0x82c13a86d30866) (w 0x7ac0e9854f0b22 0x270437f86850c72 0x28ac02686670e0e 0x1435e80710046)) (q (w 0x1eaa02fc05500ce 0xf7c5ac804f0736 0x199c074843300b2 0x19c35e8071009a) (w 0x1be11a812a809f 0x1bc312804f0c39 0x6ea027c04d0046 0x153c575876706c2))))) (q (q (q (q (w 0x193c1f281d3033a 0x31402c81eb0052 0x2c7c30a86d50dba 0x28ac1ed8667009e) (w 0x1435e80710046 0x7c02f805500ce 0x19c44380670cce 0x7c03786068053)) (q (w 0x19c02686670052 0xe6c1b880ce803f 0x18ac07f868300de 0x1af403883db009a) (w 0xa600f800500be 0x28ac01483c90cfd 0x8c03880550d7a 0x7e002801f0d0e))) (q (q (w 0x8c1fe823500f1 0x1b4478811a8047 0x4ac011801f00ce 0x10c43b14023846a) (w 0x1b408d801f097e 0x19c08d402980ce 0x2e2c0c6404d80da 0x13411a8265086e)) (q (w 0xa4011801f00da 0x3dc1eb401f80ce 0x3245c1402387fa 0x7c033823504ce) (w 0xa626286c8803f 0x37a026ca5f0d91 0x182027c17302da 0x130c3644055812a)))) (q (q (q (w 0x17e0d386c880b3 0x1b22030c4750d91 0x1304364406788f6 0x1be232849480db) (w 0x1b22038c4b90d91 0x119457840739082 0x1e623280e680eb 0x1b2203dc1e30d91)) (q (w 0x794364407d82d2 0x5600a86c880ff 0x10aa041c071133d 0x4c42058035097e) (w 0xdb410186c0806b 0x2b43634085869a 0x22e20882c68113 0x9a2046c393036d))) (q (q (w 0x3a4153409186fe 0x24e33e86c30d8a 0xb8402288b705bd 0xac13a83c90122) (w 0x2092008c27b0022 0x541cf4045886e 0x2f4332825a812b 0x27e1878734813b)) (q (w 0xacc013805b0025 0x48a009c28b0452 0x2d3c1b782b3037e 0x16e02182550102) (w 0x592040c1150089 0x1aec033849b030e 0x1afc06e82ad0356 0x164366811d0d8a)))))) (q (q (q (q (q (w 0x20c27884ef00da 0xe6401c4067933e 0x14c03186bd060a 0xf3412c850903aa) (w 0xf7407086950332 0x11408f4039887e 0x1b3201cc1cd0072 0x131c25d86bf05f2)) (q (w 0x1aac08f84370aca 0xe433e80051546 0x1ec08b40398d2a 0xe40338aa3023e) (w 0x1aec21e810a8073 0x2ccc1aa8337055e 0x11632686bf0d82 0xd740a983370111))) (q (q (w 0x193402280190d9a 0x6635f80050d56 0xe5c31880ff0d81 0xb435d85e7079e) (w 0x56a022caa30cce 0x114033c6bd14aa 0x8a2022caa30cce 0xd3435e8631061e)) (q (w 0xd241cc80030d82 0x1de4265834b0726 0x2a8c0fe80450d7e 0x1aec0438ae8808b) (w 0x56a036c02d107a 0x1b431880030bce 0x149455186670996 0xf3c318400384d2)))) (q (q (q (w 0xb5445c815b0032 0x17bc29280030d7e 0x2a8c333824904d2 0x1b1402280670c9a) (w 0x199c01c80730226 0x10dc56540199546 0x163400b809c808b 0x2b1410a890500a6)) (q (w 0x23c1098b1903ba 0x1af402286bf0146 0x293426480050d56 0xf7407980df0072) (w 0x64551811b086e 0x12040c540178c9a 0x163408c86cb0d9a 0x55c1784045886e))) (q (q (w 0x11616a80450d8e 0x5c02280030d7d 0x1435580730c9a 0xf7401c80e10cce) (w 0x64551811b086e 0x5e02581ca8007 0xb401880ad0d81 0x1b3400b86310016)) (q (w 0x163408c86cb00de 0xf7c5518667000a 0x72a005c43707a6 0x1d3448f84930162) (w 0x84c3bc800b120a 0x293406f8003046e 0x10dc26483dd01e6 0x1cc55180190236))))) (q (q (q (q (w 0xe9a001c03903fa 0x8e425f858d0102 0x10dc08c80228017 0xa9435d4017822a) (w 0x103c22c83890033 0xd3415782c08047 0x1b0401185d308c2 0xf4c1ee80090286)) (q (w 0x1b1425f874d0326 0x2c00b811b087e 0xe406e800301b6 0xe458c81fd0ef2) (w 0x1aac3fd805a805b 0x1af400f86bb061a 0x1ac22283990736 0x1b2c21f83c70e9a))) (q (q (w 0x28c018c1670d82 0x46c33e8b19005a 0x36c005801701ba 0x1e2016c0390006) (w 0x10fc1e9874d0046 0xb402f80310d7e 0x2c00b86c50236 0x19f406d80dd0472)) (q (w 0x1e6a005c0390006 0x20941e983dd021e 0x8e21e8050802f 0xc01c800b002e) (w 0xb619c80388017 0x1b1c0b2832f0ff5 0x172c28488db1686 0xf7c070824904b2)))) (q (q (q (w 0x1b0435d86c501b6 0x20941e983dd0d7a 0xe4c1cd8081002e 0x19f401c802d0732) (w 0xb600586cd0006 0x1e1418388ab0d79 0x1fec24081b902d6 0xabc00c40318d96)) (q (w 0x594208829d0712 0xd4c03f817d0062 0x6606d86c50d82 0xc6014805f0e65) (w 0x11a4182805303a9 0x9641d286bd0a12 0xa140188099066e 0x50c00c82ad0d76))) (q (q (w 0xf7436283df01c2 0x20400b882507a6 0xd4c001867d0072 0x1b3401686bf0d82) (w 0xe5c07540198016 0x5e0188016808b 0xc1417e832700d1 0x26435e83950063)) (q (w 0x209436280450d76 0x1afc00586cd0102 0xe40018017005a 0x2d4a001c0230032) (w 0x3a40ea8053060a 0x2e12c850909e6 0x1b1435d81870d8d 0x199c08a8441086a)))))))) (q (q (q (q (q (q (w 0x13cc1a586bf0016 0x7c3fd401789de 0xe342f0807d094e 0x1b1c2fc824907c2) (w 0x82408a806b0882 0x13cc1a5806108fe 0x5c366804d0d96 0x13bc399818f041e)) (q (w 0xc36180730cfa 0x5c0058666802f 0x1cc399867d031e 0x5e27780030d86) (w 0x13cc00cc9af02b5 0x24c00382c6803f 0x734266801f0d8a 0x1e361866701d2))) (q (q (w 0x101c363829f0039 0x1b1404983c30116 0x6436182730b7e 0x13cc0e680070d9a) (w 0x1e00b86670006 0x1b1404580e50d8d 0x7636186cd003e 0x4c4096800f00e9)) (q (w 0x19f400e80dd01b2 0xc00b8667000e 0x1c00c811a800f 0x1b02003c4f30cce) (w 0x3e0b3834d1412 0x1b3414286bf0682 0x9a404583a50ece 0x1b1435d86c70786)))) (q (q (q (w 0x1c08a8441086a 0x13cc00186c3002e 0x3c35f400789de 0xe94366828509d2) (w 0x9241e1808b0b46 0x1aec27780030d86 0x17e436386c50882 0x10ec08e812d086a)) (q (w 0x684360400f800e 0x134274821b0282 0xa4428786cd0402 0x13bc399818f04ae) (w 0x4b4007899f0092 0x10ec21a811d0bf2 0x3e003869509de 0x59c0d0803b0d7d))) (q (q (w 0x13427480970d82 0x63c35582910d9a 0x1a544cf8733000a 0x19f40cc800a802f) (w 0x4b407c80171696 0x26e420480dd01b2 0x3c333811f022e 0x13cc27780070d2a)) (q (w 0x1af2003c0030d86 0xabc31886c1013e 0xa941e78397073a 0x56c1348767055a) (w 0xc2005c667000e 0x227c25a400f802a 0x6c167804f0292 0x1b3418386cb12ae))))) (q (q (q (q (w 0x1af43a0828b0086 0xe7415786c10d7e 0x3ac15283970736 0x2c00380030d76) (w 0xc2c184884e802b 0xbcc16a80550b42 0x9a42cd859104ea 0x5c02b8064802f)) (q (w 0x1b3400489a6802f 0x1aac00b821d0d82 0x13ec28280050a26 0x9e417b819b0cfa) (w 0x1a5404d8321079a 0x16fc14086c5022a 0x54005800704e6 0x2635f80030d86))) (q (q (w 0x734031800f0d79 0x9fc4308090802f 0xeac13a83c90526 0x3c36286bd0712) (w 0x26c34a8073022a 0xc361800b0176 0x3e00a80270056 0x87439980710d99)) (q (w 0x1a5413c82f7031e 0x19f400280730d56 0x1afc007827b002e 0x5401580270012) (w 0x82403b80b6801f 0x1ccc17e8305041e 0xf2200bc02900fa 0x5c35e80630776)))) (q (q (q (w 0x141402b8631017e 0xa140aa80410c9a 0x1cc08a867d0d8a 0x1d9c068859b052e) (w 0xc361800b04d2 0x1af200bc6bf002a 0x67c4a280130efa 0xfc0da80010a8a)) (q (w 0xc8413c82f700a6 0x149400b86950136 0x25435f801504d2 0x184c004800f0d82) (w 0xa5c010802b004e 0xf427b4001802a 0xd34055802504f6 0x146c2b585ef010e))) (q (q (w 0x9241a58341044e 0xe4c366864d04d2 0x262658167011a 0x3e113802f05c5) (w 0xcfc399840f058d 0xd24106820f0996 0x2332009c4cb0682 0xa64363840502f6)) (q (w 0xd340428a09055e 0x16fc00786cd0026 0x193413482730ece 0x45400486c10d8a) (w 0x1c00580210c26 0x1b0c000802b004e 0x20ea007c003002a 0xb0402e83090616)))))) (q (q (q (w 0xe641a686bd0376 0x3c3bc834b0692 0xccc134827b0ece 0x2436084cb03fa) (w 0x401580270d56 0xa64174400f802a 0xd3435e82c10022 0x2ec1a583490732)) (q (w 0x24360800f010e 0x9c01583330d56 0x132c08a86c5002a 0xc361800b0002) (w 0xe6442b82b88013 0x193406483bd0606 0xcc3668a870856 0x3ec0838a0f1072))) (q (w 0x4f40a486c11312 0x132c004800502ee 0x843098115021e 0x2c00a82970002) (w 0x4c003000e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,218),(1,231),(2,1581239),(3,239),(4,187),(5,174),(6,11208425609),(8,4206321569051259297814),(10,78),(26,2056429),(27,554660008826812776828734939272),(35,100615582834774),(44,16846119026),(69,563013182924087399),(80,137454054760634),(179,16980386011),(276,6510313560),(308,428),(316,3959832602),(317,213014),(325,6510280784),(339,517972787932479526),(352,6510313552),(358,8892402629996791070865),(477,1837521980254511180),(484,463919145969901590),(642,224851335921670),(658,3514655),(692,157236001693722),(712,3514711),(921,16778674290),(958,122060220317785),(1011,15704998065),(1012,1071985366658310310),(1130,12281339927),(1161,1540294300318351379),(1225,8781704147854872199343),(1321,14698610903)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1950159 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x440c780bb04f1 0x235433e400f8e66 0x1a542b4827b04f2 0xb02008c2690a4a) (w 0xf241a683bb0562 0x4404380bb0692 0xccc00789130a0a 0x1a5400080270056)) (q (w 0x9d413485910012 0x3e00186c3002a 0x1b143f480e1054d 0x9d40078059098e) (w 0x2c00380030d86 0x3e0048001002a 0xa2c00682af006d 0x264c1838047000a))) (q (q (w 0xc1408e87e70fd2 0xe641d084c714a6 0x8a4029877c800b 0xd04043834d04f6) (w 0x1af41cc80050696 0x40108613001e 0xc003800b002a 0xb3436340058012)) (q (w 0x131c36287e70116 0x1b340508059006a 0x1b0c00286c102ce 0x2400a80210c26) (w 0x180070002 0x0 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  intro h7 h15 h16 h31 h55 h59 h61 h64 h67 h69 h73 h85 h92 h95 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u21 := (R u85 Z1023 85)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u33 := (R u97 Z1659 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u17 := (R u97 Z3990 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have good : Claims4 f s1950159 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R Z1469 u21 21) u31 31) u61 61),(R (R Z2721 u55 55) u61 61),Z3884⟩,⟨(R Z615 u92 92),(R u34 Z1811 34),Z2966,Z4039⟩,⟨(R u18 Z981 18),(R (R (R Z2220 u99 99) u105 105) u123 123),Z3324,Z4136⟩,⟨Z1224,(R u63 Z2385 63),Z3651,Z1224⟩⟩,⟨⟨(R u15 (R u7 Z309 7) 15),Z1510,Z2781,Z3914⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),(R Z1979 u55 55),Z3087,Z4060⟩,⟨Z1076,Z2243,Z3462,Z4164⟩,⟨(R Z1260 u17 17),Z2435,Z3756,(R Z1260 u17 17)⟩⟩,⟨⟨(R u1 Z421 1),Z1538,(R u127 Z2852 127),Z3937⟩,⟨Z815,Z2029,(R u127 Z3161 127),(R u97 Z4086 97)⟩,⟨(R (R (R Z1151 u21 21) u31 31) u55 55),(R (R Z2323 u101 101) u105 105),Z3547,(R (R (R Z1151 u21 21) u31 31) u55 55)⟩,⟨(R u82 Z1319 82),(R Z2487 u128 128),Z3809,(R u82 Z1319 82)⟩⟩,⟨⟨(R u15 Z530 15),Z1646,(R Z2909 u128 128),Z3960⟩,⟨Z917,(R u34 Z2119 34),Z3222,Z4114⟩,⟨Z1199,Z2342,Z3594,Z1199⟩,⟨Z1395,Z2652,Z3858,Z1395⟩⟩⟩,⟨⟨⟨Z184,(R u85 Z1478 85),(R u85 Z2730 85),Z3896⟩,⟨(R u15 Z619 15),Z1872,(R Z2989 u50 50),Z4045⟩,⟨(R u82 Z1000 82),Z2224,Z3333,Z4140⟩,⟨Z1228,(R u63 Z2394 63),Z3706,Z1228⟩⟩,⟨⟨(R u15 (R u7 Z317 7) 15),Z1519,(R (R Z2802 u102 102) u114 114),Z3918⟩,⟨Z681,(R (R Z2008 u71 71) u101 101),(R (R Z3094 u59 59) u64 64),Z4064⟩,⟨(R u18 Z1094 18),Z2259,Z3488,(R u18 Z1094 18)⟩,⟨Z1274,(R (R Z2459 u16 16) u64 64),Z3762,Z1274⟩⟩,⟨⟨Z459,Z1542,Z2872,Z3945⟩,⟨Z820,Z2046,(R u127 Z3165 127),(R u97 Z4098 97)⟩,⟨(R (R Z1180 u71 71) u95 95),(R (R Z2327 u101 101) u105 105),Z3572,(R (R Z1180 u71 71) u95 95)⟩,⟨(R u82 Z1332 82),(R (R Z2615 u55 55) u59 59),Z3823,(R u82 Z1332 82)⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u79 79),(R (R Z1656 u95 95) u128 128),Z2932,Z4023⟩,⟨Z935,(R u34 Z2134 34),(R Z3227 u128 128),Z4120⟩,⟨Z1203,Z2348,Z3613,Z1203⟩,⟨Z1401,Z2664,Z3864,Z1401⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R u85 Z1491 85),Z2755,Z3903⟩,⟨Z628,(R u34 Z1916 34),Z2998,Z4049⟩,⟨(R u85 Z1053 85),Z2232,Z3341,Z4156⟩,⟨Z1236,(R u63 (R u15 Z2402 15) 63),Z3722,Z1236⟩⟩,⟨⟨Z399,Z1528,(R u127 Z2837 127),(R u97 Z3927 97)⟩,⟨Z704,Z2013,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4070⟩,⟨(R u85 (R u82 Z1109 82) 85),(R (R Z2275 u100 100) u106 106),Z3495,(R u85 (R u82 Z1109 82) 85)⟩,⟨Z1288,Z2463,Z3784,Z1288⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),Z1548,(R (R Z2881 u55 55) u64 64),Z3950⟩,⟨(R Z826 u79 79),Z2065,(R (R Z3198 u61 61) u64 64),Z4104⟩,⟨Z1187,Z2331,Z3579,Z1187⟩,⟨(R (R Z1364 u31 31) u59 59),Z2627,Z3829,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z569,Z1752,(R (R Z2938 u59 59) u61 61),Z4030⟩,⟨Z950,Z2179,(R u127 Z3255 127),Z4124⟩,⟨Z1213,Z2365,Z3619,Z1213⟩,⟨Z1412,Z2678,Z3874,Z1412⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),Z1502,Z2762,Z3908⟩,⟨(R u15 Z633 15),(R u7 Z1962 7),(R (R Z3016 u106 106) u114 114),Z4054⟩,⟨(R u85 (R Z1071 u81 81) 85),Z2239,Z3452,Z4160⟩,⟨Z1248,(R u127 Z2420 127),Z3737,Z1248⟩⟩,⟨⟨(R Z403 u71 71),Z1533,(R u127 Z2846 127),Z3931⟩,⟨Z722,Z2021,(R u127 Z3151 127),Z4078⟩,⟨(R u82 Z1120 82),(R Z2299 u61 61),Z3538,(R u82 Z1120 82)⟩,⟨(R u18 Z1299 18),(R Z2482 u128 128),Z3794,(R u18 Z1299 18)⟩⟩,⟨⟨Z522,Z1617,Z2897,Z3956⟩,⟨(R u82 Z906 82),Z2080,Z3210,Z4110⟩,⟨Z1192,Z2337,Z3586,Z1192⟩,⟨(R (R Z1388 u92 92) u95 95),(R (R (R Z2644 u99 99) u113 113) u123 123),Z3835,(R (R Z1388 u92 92) u95 95)⟩⟩,⟨⟨Z598,(R Z1768 u33 33),(R (R Z2961 u105 105) u123 123),Z4034⟩,⟨(R (R Z966 u67 67) u81 81),(R Z2196 u59 59),Z3318,Z4130⟩,⟨Z1217,(R Z2378 u106 106),Z3635,Z1217⟩,⟨Z1418,(R (R Z2696 u100 100) u114 114),Z3880,Z1418⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1470 u31 31) u61 61),(R (R (R Z2722 u21 21) u55 55) u61 61),Z3885⟩,⟨(R Z616 u92 92),Z1854,Z2968,Z4040⟩,⟨(R u18 Z983 18),(R (R Z2221 u99 99) u123 123),Z3325,Z4137⟩,⟨Z1225,(R u63 Z2388 63),Z3665,Z1225⟩⟩,⟨⟨(R u7 Z310 7),Z1513,Z2783,Z3915⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),(R (R Z2005 u99 99) u101 101),Z3091,Z4061⟩,⟨(R u18 Z1087 18),Z2247,Z3463,Z4165⟩,⟨Z1262,Z2446,Z3758,Z1262⟩⟩,⟨⟨(R u1 Z423 1),Z1539,Z2855,Z3938⟩,⟨Z816,Z2030,(R u127 Z3162 127),(R u97 Z4092 97)⟩,⟨(R u85 Z1156 85),(R (R Z2324 u101 101) u105 105),Z3553,(R u85 Z1156 85)⟩,⟨(R u82 Z1322 82),Z2499,Z3810,(R u82 Z1322 82)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z1653 u92 92) u95 95),(R Z2910 u128 128),Z4017⟩,⟨Z922,(R u34 Z2122 34),(R Z3224 u128 128),Z4115⟩,⟨Z1200,Z2343,Z3595,Z1200⟩,⟨Z1398,Z2653,Z3859,Z1398⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z1480,(R u85 Z2735 85),Z3900⟩,⟨(R u15 Z620 15),(R Z1874 u33 33),(R Z2990 u50 50),Z4046⟩,⟨(R u82 Z1008 82),Z2228,Z3335,Z4153⟩,⟨Z1230,(R u63 Z2396 63),Z3716,Z1230⟩⟩,⟨⟨(R u15 (R u7 Z318 7) 15),Z1520,(R (R Z2804 u102 102) u114 114),Z3923⟩,⟨(R Z694 u16 16),(R (R Z2009 u71 71) u99 99),(R (R Z3096 u59 59) u64 64),(R u97 Z4066 97)⟩,⟨(R u85 (R u82 Z1103 82) 85),Z2268,Z3489,(R u85 (R u82 Z1103 82) 85)⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z2460 u16 16) u64 64),Z3763,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨Z497,Z1545,Z2875,Z3946⟩,⟨Z822,Z2047,(R u127 Z3166 127),(R u97 Z4100 97)⟩,⟨Z1182,(R (R Z2328 u101 101) u105 105),Z3574,Z1182⟩,⟨(R Z1337 u92 92),(R (R Z2616 u55 55) u59 59),Z3826,(R Z1337 u92 92)⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R Z2933 u59 59) u61 61),Z4025⟩,⟨Z936,(R u34 Z2137 34),(R Z3229 u128 128),Z4121⟩,⟨Z1210,Z2354,Z3614,Z1210⟩,⟨Z1404,Z2665,Z3866,Z1404⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z1496 u95 95),Z2756,(R u97 Z3905 97)⟩,⟨(R u15 Z630 15),(R u34 Z1917 34),Z3004,Z4050⟩,⟨(R u85 Z1058 85),Z2233,Z3424,Z4157⟩,⟨Z1242,(R u127 Z2411 127),Z3726,Z1242⟩⟩,⟨⟨(R Z400 u71 71),Z1529,(R u127 Z2840 127),Z3928⟩,⟨Z713,Z2016,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4075⟩,⟨(R u82 Z1113 82),Z2276,Z3496,(R u82 Z1113 82)⟩,⟨(R u18 Z1290 18),Z2465,Z3787,(R u18 Z1290 18)⟩⟩,⟨⟨Z512,Z1551,(R (R Z2883 u55 55) u64 64),Z3951⟩,⟨(R Z827 u79 79),Z2074,(R (R Z3199 u61 61) u64 64),Z4105⟩,⟨Z1189,Z2332,Z3581,Z1189⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R (R Z2641 u99 99) u113 113) u123 123),Z3830,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z575,Z1754,Z2945,Z4031⟩,⟨Z952,(R Z2191 u59 59),(R u127 Z3260 127),Z4127⟩,⟨Z1214,Z2371,Z3620,Z1214⟩,⟨Z1413,Z2680,Z3875,Z1413⟩⟩⟩,⟨⟨⟨(R u15 (R u7 Z302 7) 15),Z1503,Z2767,Z3909⟩,⟨(R u15 Z634 15),(R u7 Z1965 7),(R (R Z3017 u106 106) u114 114),Z4055⟩,⟨(R u85 (R (R Z1072 u69 69) u81 81) 85),Z2240,Z3456,Z4161⟩,⟨Z1254,(R u127 Z2422 127),Z3739,Z1254⟩⟩,⟨⟨(R Z404 u71 71),Z1534,(R u127 Z2847 127),Z3934⟩,⟨(R u15 (R u7 Z735 7) 15),Z2025,(R u127 Z3152 127),(R u97 Z4080 97)⟩,⟨(R u82 Z1121 82),(R Z2300 u61 61),Z3540,(R u82 Z1121 82)⟩,⟨(R u18 Z1302 18),(R Z2484 u128 128),Z3801,(R u18 Z1302 18)⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2898,Z3957⟩,⟨(R u82 Z907 82),Z2083,Z3212,Z4111⟩,⟨Z1196,Z2338,Z3589,Z1196⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R Z2645 u99 99) u123 123),Z3837,(R (R (R Z1389 u92 92) u95 95) u123 123)⟩⟩,⟨⟨Z604,(R u34 Z1800 34),(R (R (R Z2962 u105 105) u113 113) u123 123),Z4035⟩,⟨(R (R Z967 u67 67) u81 81),Z2203,Z3319,Z4131⟩,⟨Z1218,(R (R Z2380 u102 102) u106 106),Z3639,Z1218⟩,⟨Z1420,(R (R Z2697 u100 100) u114 114),Z3881,Z1420⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z1471 u21 21) u31 31) u61 61),(R (R (R Z2724 u21 21) u55 55) u61 61),Z3886⟩,⟨(R Z617 u92 92),Z1866,Z2977,Z4041⟩,⟨(R u82 Z997 82),(R (R (R Z2222 u99 99) u105 105) u123 123),Z3327,Z4138⟩,⟨Z1226,(R u63 Z2390 63),Z3686,Z1226⟩⟩,⟨⟨(R u15 (R u7 Z314 7) 15),Z1515,Z2788,Z3916⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),(R (R (R Z2006 u71 71) u99 99) u101 101),(R (R Z3092 u59 59) u64 64),Z4062⟩,⟨(R u18 Z1088 18),Z2255,Z3465,Z4166⟩,⟨Z1265,(R Z2456 u64 64),Z3759,Z1265⟩⟩,⟨⟨(R u1 Z424 1),Z1540,Z2859,Z3939⟩,⟨Z817,Z2031,(R u127 Z3163 127),(R u97 Z4094 97)⟩,⟨(R u85 Z1159 85),(R Z2325 u105 105),Z3559,(R u85 Z1159 85)⟩,⟨(R u82 Z1323 82),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3813,(R u82 Z1323 82)⟩⟩,⟨⟨Z536,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2912,Z4019⟩,⟨Z924,(R u34 Z2131 34),(R Z3225 u128 128),Z4118⟩,⟨Z1201,Z2344,Z3596,Z1201⟩,⟨Z1399,Z2655,Z3860,Z1399⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R u85 Z1481 85),(R (R Z2747 u101 101) u113 113),Z3901⟩,⟨(R u15 Z621 15),(R u34 Z1906 34),Z2992,Z4047⟩,⟨(R u82 Z1009 82),Z2229,Z3337,Z4154⟩,⟨Z1231,(R u63 (R u15 Z2398 15) 63),Z3718,Z1231⟩⟩,⟨⟨(R u15 (R u7 Z320 7) 15),Z1525,(R (R Z2805 u102 102) u114 114),Z3924⟩,⟨(R Z695 u16 16),(R (R (R Z2010 u71 71) u99 99) u101 101),Z3111,Z4067⟩,⟨(R u85 (R u82 Z1107 82) 85),(R (R Z2271 u100 100) u106 106),Z3491,(R u85 (R u82 Z1107 82) 85)⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R Z2461 u16 16) u64 64),Z3764,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u106 106),Z1546,Z2878,(R u97 Z3948 97)⟩,⟨Z823,Z2057,Z3177,(R u97 Z4102 97)⟩,⟨Z1184,Z2329,Z3575,Z1184⟩,⟨Z1341,(R (R Z2619 u55 55) u59 59),Z3827,Z1341⟩⟩,⟨⟨(R (R (R Z564 u67 67) u73 73) u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2934 u59 59) u61 61),Z4028⟩,⟨(R Z941 u17 17),Z2170,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4122⟩,⟨Z1211,Z2358,Z3616,Z1211⟩,⟨Z1407,(R Z2670 u50 50),Z3868,Z1407⟩⟩⟩,⟨⟨⟨Z287,Z1500,Z2757,Z3906⟩,⟨(R u15 Z631 15),(R u34 Z1918 34),(R (R Z3012 u106 106) u114 114),(R u97 Z4052 97)⟩,⟨(R u85 Z1064 85),Z2235,Z3445,Z4158⟩,⟨Z1245,(R u127 Z2414 127),Z3733,Z1245⟩⟩,⟨⟨(R Z401 u71 71),Z1530,(R u127 Z2841 127),Z3929⟩,⟨Z719,Z2019,(R (R (R Z3122 u92 92) u123 123) u128 128),Z4076⟩,⟨(R u82 Z1115 82),Z2283,Z3498,(R u82 Z1115 82)⟩,⟨(R u18 Z1293 18),Z2474,Z3789,(R u18 Z1293 18)⟩⟩,⟨⟨(R u15 Z518 15),Z1552,(R (R Z2884 u55 55) u64 64),Z3952⟩,⟨(R Z828 u79 79),Z2076,(R (R Z3200 u61 61) u64 64),Z4108⟩,⟨Z1190,Z2333,Z3582,Z1190⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2642 u113 113) u123 123),Z3831,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z592,Z1763,(R (R (R Z2959 u105 105) u113 113) u123 123),Z4032⟩,⟨Z961,(R Z2193 u59 59),(R (R u127 (R (R Z3263 u95 95) u123 123) 127) u128 128),Z4128⟩,⟨Z1215,(R (R Z2376 u102 102) u106 106),Z3632,Z1215⟩,⟨Z1414,Z2682,Z3876,Z1414⟩⟩⟩,⟨⟨⟨(R u15 (R u7 Z305 7) 15),Z1504,Z2768,Z3912⟩,⟨Z643,Z1969,Z3071,Z4056⟩,⟨(R u85 (R (R Z1074 u69 69) u81 81) 85),Z2241,Z3458,Z4162⟩,⟨(R Z1256 u17 17),(R u127 Z2425 127),Z3741,(R Z1256 u17 17)⟩⟩,⟨⟨(R u1 Z408 1),Z1535,(R u127 Z2849 127),Z3935⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),Z2026,(R u127 Z3153 127),(R u97 Z4082 97)⟩,⟨Z1129,(R Z2302 u61 61),Z3542,Z1129⟩,⟨(R u18 Z1303 18),(R Z2485 u128 128),Z3803,(R u18 Z1303 18)⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2904,Z3958⟩,⟨(R u82 Z910 82),(R Z2088 u33 33),Z3220,Z4112⟩,⟨Z1197,Z2339,Z3591,Z1197⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z2646 u99 99) u113 113) u123 123),Z3848,(R (R (R Z1390 u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R Z612 u92 92),(R u34 Z1802 34),(R (R (R Z2964 u105 105) u113 113) u123 123),(R u97 Z4037 97)⟩,⟨Z970,(R (R (R Z2217 u99 99) u105 105) u123 123),Z3321,Z4132⟩,⟨Z1222,(R (R Z2381 u102 102) u106 106),Z3641,Z1222⟩,⟨Z1447,(R (R Z2699 u100 100) u114 114),Z3882,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z1473 u21 21) u31 31) u61 61),(R (R (R Z2726 u21 21) u55 55) u61 61),Z3895⟩,⟨Z618,Z1867,Z2978,Z4044⟩,⟨(R u82 Z999 82),Z2223,Z3328,Z4139⟩,⟨Z1227,(R u63 (R u15 Z2392 15) 63),Z3697,Z1227⟩⟩,⟨⟨(R u15 (R u7 Z315 7) 15),Z1516,Z2794,Z3917⟩,⟨Z671,(R (R (R Z2007 u71 71) u99 99) u101 101),(R (R Z3093 u59 59) u64 64),Z4063⟩,⟨(R u18 Z1089 18),Z2256,Z3467,Z4167⟩,⟨Z1268,(R (R Z2458 u16 16) u64 64),Z3760,Z1268⟩⟩,⟨⟨(R u1 Z426 1),Z1541,Z2871,Z3944⟩,⟨Z819,Z2045,(R u127 Z3164 127),(R u97 Z4096 97)⟩,⟨Z1162,(R Z2326 u101 101),Z3560,Z1162⟩,⟨(R u82 Z1331 82),Z2594,Z3817,(R u82 Z1331 82)⟩⟩,⟨⟨Z548,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2922,(R u97 Z4021 97)⟩,⟨Z934,(R u34 Z2132 34),(R Z3226 u128 128),Z4119⟩,⟨Z1202,Z2345,Z3602,Z1202⟩,⟨Z1400,Z2656,Z3861,Z1400⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R u85 Z1490 85),Z2753,Z3902⟩,⟨(R u15 Z622 15),(R u34 Z1911 34),Z2995,Z4048⟩,⟨(R u85 Z1051 85),Z2230,Z3339,Z4155⟩,⟨Z1235,(R u63 (R u15 Z2401 15) 63),Z3719,Z1235⟩⟩,⟨⟨(R u7 Z363 7),Z1527,(R u127 Z2834 127),Z3925⟩,⟨Z701,Z2011,(R (R Z3118 u123 123) u128 128),Z4069⟩,⟨(R u85 (R u82 Z1108 82) 85),(R (R Z2273 u100 100) u106 106),Z3493,(R u85 (R u82 Z1108 82) 85)⟩,⟨(R (R Z1286 u73 73) u81 81),Z2462,Z3773,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),Z1547,(R (R Z2880 u55 55) u64 64),Z3949⟩,⟨(R Z825 u79 79),(R (R Z2063 u100 100) u102 102),Z3196,Z4103⟩,⟨Z1186,Z2330,Z3578,Z1186⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2620 u55 55) u59 59),Z3828,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z565,Z1751,(R (R Z2935 u59 59) u61 61),Z4029⟩,⟨Z948,Z2174,(R u127 Z3254 127),Z4123⟩,⟨Z1212,Z2359,Z3618,Z1212⟩,⟨Z1410,(R Z2671 u50 50),Z3873,Z1410⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),Z1501,Z2761,Z3907⟩,⟨(R u15 Z632 15),Z1958,(R (R Z3015 u106 106) u114 114),Z4053⟩,⟨(R u85 (R (R Z1070 u69 69) u81 81) 85),Z2236,Z3449,Z4159⟩,⟨Z1247,(R u127 Z2416 127),Z3735,Z1247⟩⟩,⟨⟨(R Z402 u71 71),Z1532,(R u127 Z2843 127),Z3930⟩,⟨Z720,Z2020,(R (R Z3123 u92 92) u128 128),Z4077⟩,⟨(R u82 Z1119 82),(R Z2297 u61 61),Z3536,(R u82 Z1119 82)⟩,⟨(R u18 Z1297 18),Z2479,Z3793,(R u18 Z1297 18)⟩⟩,⟨⟨(R u15 Z519 15),Z1606,Z2892,Z3955⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2077,(R (R Z3201 u61 61) u64 64),Z4109⟩,⟨Z1191,Z2335,Z3585,Z1191⟩,⟨Z1381,(R (R Z2643 u99 99) u113 113),Z3833,Z1381⟩⟩,⟨⟨Z595,Z1764,(R (R Z2960 u113 113) u123 123),Z4033⟩,⟨(R (R Z964 u67 67) u81 81),(R Z2195 u59 59),Z3317,Z4129⟩,⟨Z1216,(R (R Z2377 u102 102) u106 106),Z3633,Z1216⟩,⟨Z1415,Z2691,Z3879,Z1415⟩⟩⟩,⟨⟨⟨(R u15 (R u7 Z308 7) 15),Z1507,(R Z2779 u50 50),Z3913⟩,⟨Z654,(R u7 Z1971 7),Z3086,Z4059⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2242,Z3460,Z4163⟩,⟨(R Z1259 u17 17),(R Z2430 u79 79),Z3747,(R Z1259 u17 17)⟩⟩,⟨⟨(R u1 Z420 1),Z1536,(R u127 Z2850 127),Z3936⟩,⟨Z814,Z2028,(R u127 Z3154 127),(R u97 Z4084 97)⟩,⟨(R u7 Z1135 7),Z2306,Z3543,(R u7 Z1135 7)⟩,⟨(R u18 Z1306 18),(R Z2486 u128 128),Z3806,(R u18 Z1306 18)⟩⟩,⟨⟨(R u15 Z529 15),(R (R (R Z1631 u16 16) u31 31) u64 64),(R Z2907 u128 128),Z3959⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2089 u33 33),Z3221,Z4113⟩,⟨Z1198,Z2341,Z3593,Z1198⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z2647,Z3854,(R (R (R Z1392 u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R Z614 u92 92),(R u34 Z1810 34),Z2965,Z4038⟩,⟨(R u18 Z972 18),(R (R Z2219 u105 105) u123 123),Z3323,Z4135⟩,⟨Z1223,Z2382,Z3644,Z1223⟩,⟨(R (R Z1468 u21 21) u31 31),Z2700,Z3883,(R (R Z1468 u21 21) u31 31)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
