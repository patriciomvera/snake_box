import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2577741 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136354072559706) (lf 90119) (lf 90119)) (lf 31339772796967) (lf 136903762043033) (lf 3227973)) (node (lf 720655664502898824) (lf 139100906021021) (lf 8929260084949279064226) (lf 3457393)) (node (lf 120409073868939) (lf 14564270279) (lf 1695919) (lf 133051108442136)) (node (lf 8486285992611741450374) (lf 63228026200147) (lf 1711436585126035516) (lf 13087719478))) (node (node (node (lf 13355786375) (lf 133056611369066) (lf 13355786375) (lf 13355786375)) (lf 8120639543) (lf 120410684874907) (lf 3490127)) (node (lf 1237015) (lf 1597507) (lf 1612345848116068390) (lf 3187075)) (node (lf 10403111055) (lf 99740291233316286277107722) (lf 134706483585203) (lf 128653330300956)) (node (lf 129205167055019) (lf 5973385299) (lf 3326211) (lf 12483076154))) (node (node (lf 2885804043) (lf 1531963) (lf 105181121517887267174711324) (lf 3539291)) (node (lf 963870386017198214) (lf 1745097) (lf 1049465172316979368) (lf 1179683)) (node (lf 88521156264080) (lf 7315529805) (lf 112434676557187076642734132) (lf 14362632278)) (node (lf 63225878454323) (lf 1761367) (lf 3260709) (lf 15435874371))) (node (node (lf 1171471) (lf 1548349) (lf 6376087631) (lf 3424615)) (node (lf 32437539397651) (lf 98531217821732469624815622) (lf 1941613) (lf 16912613500)) (node (lf 1876137) (lf 13893198023) (lf 1693419988130267192) (lf 12215238710)) (node (lf 4094074931) (lf 1777753) (lf 3359035) (lf 133054732320846)))) (node (node (node (node (lf 1597575) (lf 15704342629) (lf 1597575) (lf 1597575)) (lf 11437260579116744491030) (lf 1117012018962530456) (lf 3162439)) (node (lf 936836693155217544) (lf 1135011022027194524) (lf 860261) (lf 3391859)) (node (lf 88521223397517) (lf 15638077641) (lf 893009) (lf 10940022812)) (node (lf 15637749927) (lf 63227757748243) (lf 139104597409980) (lf 12214640694))) (node (node (node (lf 11208417415) (lf 138554706460786) (lf 11208417415) (lf 11208417415)) (lf 8120639513) (lf 120410617757850) (lf 3359063)) (node (lf 47832446984211) (lf 811075) (lf 15504007335) (lf 3416479)) (node (lf 10738679950) (lf 129207314800843) (lf 134156727763122) (lf 1425443)) (node (lf 8633913990596238000266) (lf 7852466261) (lf 3547567) (lf 133053390143546))) (node (node (lf 5033517067) (lf 11584834534455804051498) (lf 121510733389981) (lf 3375457)) (node (lf 84628054252200188107210772) (lf 1876181) (lf 1630362445917470794) (lf 12483428410)) (node (lf 417827) (lf 14832771277) (lf 139104664576213) (lf 1335397)) (node (lf 63225878437907) (lf 12617996333166656897094) (lf 3211559) (lf 16241279043))) (node (node (lf 113809185431691) (lf 33539064504349) (lf 5973352481) (lf 3342697)) (node (lf 50031738707979) (lf 127008023109831) (lf 13429788191944845590604) (lf 11678187544)) (node (lf 1026919682631073954) (lf 5436465229) (lf 136905641238713) (lf 13825851470)) (node (lf 7852236853) (lf 5973401625) (lf 3522875) (lf 14362124374)))) (node (node (node (node (lf 1105927) (lf 16643981413) (lf 1105927) (lf 1105927)) (lf 100617327796375) (lf 51133398278219) (lf 3162443)) (node (lf 3422773267) (lf 4228358201) (lf 1908965) (lf 3309941)) (node (lf 121508719730843) (lf 1663051) (lf 64329148555347) (lf 10469531676)) (node (lf 1400875) (lf 120410953392339) (lf 25636356158) (lf 133053121708086))) (node (node (lf 84122371432583) (lf 136901614297257) (lf 8389369947) (lf 3490135)) (node (lf 14429659287) (lf 1859779) (lf 7047274569) (lf 3383707)) (node (lf 2214830105) (lf 8634058124478226456770) (lf 66528306159701) (lf 12482723875)) (node (lf 15906349229) (lf 16443416787) (lf 3522835) (lf 13826023502))) (node (node (lf 11476787339) (lf 103916399648939) (lf 1135028616763703500) (lf 3490145)) (node (lf 119309428072601) (lf 56630151028807) (lf 15906726115) (lf 14362476630)) (node (lf 1466531) (lf 15906480269) (lf 9150688575524852891828) (lf 15704342563)) (node (lf 102816619602099) (lf 119311441748119) (lf 3244331) (lf 16912449603))) (node (node (lf 11745239183) (lf 8389107765) (lf 1585318751787155488) (lf 3506539)) (node (lf 12550643867) (lf 8486430125394151096454) (lf 1135037413930598572) (lf 13087473688)) (node (lf 1324114368157466630) (lf 663629) (lf 136905573990584) (lf 1876142)) (node (lf 16443154611) (lf 8120901705) (lf 3408193) (lf 133055269191766)))) (node (node (node (node (lf 2617434119) (lf 128658296356966) (lf 2617434119) (lf 2617434119)) (lf 100617260679318) (lf 12765570287955624935450) (lf 3359055)) (node (lf 15944596496403) (lf 4094107681) (lf 57731273482311) (lf 3408249)) (node (lf 6936696433977169445004) (lf 50033081278475) (lf 1666395641519816754) (lf 119857237147676)) (node (lf 102816082665643) (lf 981902380739748034) (lf 3227907) (lf 13087752250))) (node (node (lf 900812294652502150) (lf 833265998702641304) (lf 6241820701) (lf 3391835)) (node (lf 12282159239) (lf 1646787) (lf 136904835915977) (lf 3506559)) (node (lf 10805813401) (lf 1679437) (lf 68727597867093) (lf 1597603)) (node (lf 96218677297294) (lf 14564368533) (lf 3522845) (lf 14631329882))) (node (node (lf 13624500363) (lf 103366643826858) (lf 778331) (lf 3309923)) (node (lf 7969822190145161576596) (lf 47834057990151) (lf 15772442827) (lf 15436218470)) (node (lf 1417379) (lf 12322848423588720623686) (lf 66528306077785) (lf 16643981347)) (node (lf 837769598330101922) (lf 118761685926038) (lf 3359031) (lf 13825253454))) (node (node (lf 11745222791) (lf 103916399665309) (lf 106994141352965631956762658) (lf 3285391)) (node (lf 120409073885339) (lf 5973352521) (lf 1925327) (lf 10201374744)) (node (lf 127005875314855) (lf 114912791167120) (lf 68727329366109) (lf 16644423800)) (node (lf 16443220149) (lf 136903762043093) (lf 3522881) (lf 15369715802))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138553095848026) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11437260579666835947558) (lf 136903762026649) (lf 3260741)) (node (lf 7674566190327676371080) (lf 139100905971869) (lf 8929278099347788546210) (lf 3482023)) (node (lf 981886983818403978) (lf 15638012103) (lf 128658297176238) (lf 136349643374616)) (node (lf 8486322021408760414342) (lf 63227623530515) (lf 139104664395965) (lf 113261912113206))) (node (node (node (lf 10134610055) (lf 136355146301546) (lf 10134610055) (lf 10134610055)) (lf 66524279136281) (lf 120960977617098) (lf 3162451)) (node (lf 47830433718291) (lf 581699) (lf 1612345298024710182) (lf 3219847)) (node (lf 87971266216078) (lf 120410416455883) (lf 133605898215603) (lf 133051376877596)) (node (lf 129205167022219) (lf 6241820755) (lf 3350935) (lf 15369453626))) (node (node (lf 5033287691) (lf 33539064487979) (lf 139103053766869) (lf 3244381)) (node (lf 1253401) (lf 1876169) (lf 1925227) (lf 1335440)) (node (lf 1335331) (lf 7315628109) (lf 139104933028083) (lf 14630469667)) (node (lf 32439284424723) (lf 48934106587207) (lf 3309861) (lf 15436636262))) (node (node (lf 148435076464646) (lf 4094124085) (lf 6376054863) (lf 3457383)) (node (lf 50029725442067) (lf 118211393167559) (lf 8389501035) (lf 85772107743256)) (node (lf 1482925) (lf 936862535504150670) (lf 1693419988130136120) (lf 12483674170)) (node (lf 7852171315) (lf 5973401685) (lf 3391803) (lf 136353267253326)))) (node (node (node (node (lf 1335435) (lf 15705350250) (lf 1335435) (lf 1335435)) (lf 101717107957927) (lf 1117012018962432152) (lf 3211591)) (node (lf 1812127763) (lf 516155) (lf 893029) (lf 3424627)) (node (lf 121506840682651) (lf 15638143177) (lf 860241) (lf 11678220316)) (node (lf 12416524425) (lf 63228026183699) (lf 139104597278908) (lf 15369420854))) (node (node (node (lf 13355901063) (lf 138555109113976) (lf 13355901063) (lf 13355901063)) (lf 101717107974297) (lf 1810525) (lf 3408215)) (node (lf 47832446984199) (lf 1630403) (lf 1044962122311188646) (lf 3441021)) (node (lf 10738647182) (lf 120410416439435) (lf 133605831098546) (lf 1425571)) (node (lf 12684992683) (lf 7852499029) (lf 3383707) (lf 136351925076026))) (node (node (lf 9597722763) (lf 11584834534455804051482) (lf 139103053766813) (lf 3408225)) (node (lf 101715094462613) (lf 1026937276964864194) (lf 1630362445917470762) (lf 1179715)) (node (lf 811043) (lf 15906513101) (lf 139104664576181) (lf 1876131)) (node (lf 92484965266054652776169490) (lf 12617996333166656897046) (lf 3309863) (lf 16241942642))) (node (node (lf 9731956871) (lf 68723570860085) (lf 1585318752055656528) (lf 3359083)) (node (lf 10404224881745549475850) (lf 118211393151111) (lf 139104127639757) (lf 100065759117336)) (node (lf 1368103) (lf 5436465225) (lf 136905641107641) (lf 14362722390)) (node (lf 12416622771) (lf 66526426882073) (lf 3277117) (lf 15369683030)))) (node (node (node (node (lf 1543626759) (lf 16644874360) (lf 1543626759) (lf 1543626759)) (lf 101167352135846) (lf 51133398212635) (lf 3244363)) (node (lf 5570256915) (lf 516157) (lf 1941733) (lf 3342709)) (node (lf 121508719763613) (lf 50033081294923) (lf 64329148555315) (lf 13087506460)) (node (lf 58827831861259) (lf 133605092925651) (lf 3162371) (lf 136351656640566))) (node (node (lf 92918464454791) (lf 136901614297241) (lf 6241869853) (lf 3539287)) (node (lf 100615582834823) (lf 630857) (lf 66527500755017) (lf 3408255)) (node (lf 2214830105) (lf 8043708269824413548682) (lf 66528306159669) (lf 12483584058)) (node (lf 15906218125) (lf 14295916693) (lf 3522841) (lf 14362001475))) (node (node (lf 13624270987) (lf 103916399648923) (lf 995415378645057692) (lf 3514795)) (node (lf 119309428007049) (lf 56630687899719) (lf 15906726091) (lf 14630912090)) (node (lf 1859747) (lf 8707854109071898132620) (lf 9298262528114529304756) (lf 15704809578)) (node (lf 133602945179827) (lf 119311441649815) (lf 3309867) (lf 16913031292))) (node (node (lf 13892722831) (lf 8389107741) (lf 1859683) (lf 3178861)) (node (lf 14698127515) (lf 1646665) (lf 1067481769849749676) (lf 113259898847256)) (node (lf 100617059377319) (lf 663625) (lf 1121530463204868280) (lf 15436464230)) (node (lf 12685090997) (lf 5973286937) (lf 3440961) (lf 136353804124246)))) (node (node (node (node (lf 4765048839) (lf 133056342933606) (lf 4765048839) (lf 4765048839)) (lf 1515577) (lf 12765570287405265141786) (lf 3408207)) (node (lf 29139004497941) (lf 499745) (lf 57731273482279) (lf 3424633)) (node (lf 8117414155484147122316) (lf 58829174300683) (lf 1666395641519685682) (lf 10469810204)) (node (lf 102815948431499) (lf 1089988771796639938) (lf 3260675) (lf 113262180548666))) (node (node (lf 900812294652559497) (lf 1116994424628740248) (lf 8389369933) (lf 3440987)) (node (lf 14429642887) (lf 1679555) (lf 136904835915945) (lf 3539327)) (node (lf 10805813393) (lf 5436448843) (lf 68727597867061) (lf 13825064995)) (node (lf 1466419) (lf 16443482325) (lf 3178789) (lf 1876035))) (node (node (lf 7453250302387237781643) (lf 103366643826842) (lf 778327) (lf 3342691)) (node (lf 7969822186296669536392) (lf 56630151012359) (lf 15772442795) (lf 15704653930)) (node (lf 1482915) (lf 12322848423588720623630) (lf 66528305946681) (lf 16644333688)) (node (lf 1089971177462849698) (lf 972895731106496662) (lf 3408183) (lf 15369617486))) (node (node (lf 13892706439) (lf 139100906021045) (lf 106994141370980030466244642) (lf 3375473)) (node (lf 12550627467) (lf 7047094345) (lf 1925295) (lf 15369175064)) (node (lf 100617059360903) (lf 1728595) (lf 1711436585663037532) (lf 16912859260)) (node (lf 16443154581) (lf 119311441764505) (lf 3547567) (lf 126458467762266))))) (node (node (node (node (node (lf 1138823) (lf 15435874405) (lf 1138823) (lf 1138823)) (lf 11437260579666835947542) (lf 136903761928345) (lf 3293509)) (node (lf 936828446616682632) (lf 139100905906333) (lf 1876069) (lf 3506545)) (node (lf 1286173) (lf 13490512009) (lf 7315726417) (lf 138548666662936)) (node (lf 12416524455) (lf 63228026216531) (lf 139104127525053) (lf 117659958689846))) (node (node (node (lf 11208351879) (lf 138554169589866) (lf 11208351879) (lf 11208351879)) (lf 3825639449) (lf 120960977617050) (lf 3277139)) (node (lf 47830433718279) (lf 614467) (lf 128108608643271) (lf 3375485)) (node (lf 87971266216078) (lf 129207314784459) (lf 134156727894226) (lf 136349911810076)) (node (lf 8633913991695816810658) (lf 7852433491) (lf 3449251) (lf 126456320278586))) (node (node (lf 2885902347) (lf 33539064422427) (lf 121510733455517) (lf 3342685)) (node (lf 48929945346069) (lf 1745101) (lf 59930565173323) (lf 1425552)) (node (lf 319523) (lf 14832738507) (lf 136905641320661) (lf 14631067738)) (node (lf 63225878470707) (lf 48934106587159) (lf 3326245) (lf 15704342595))) (node (node (lf 9731956875) (lf 4094124061) (lf 6241853521) (lf 3506535)) (node (lf 50031738724379) (lf 127008023060679) (lf 7315742797) (lf 10200834072)) (node (lf 1876141) (lf 1712209) (lf 1693419987324829752) (lf 1425475)) (node (lf 4094107701) (lf 5973401673) (lf 3440955) (lf 138552290541646)))) (node (node (node (node (lf 1597579) (lf 16241279077) (lf 1597579) (lf 1597579)) (lf 101717107957911) (lf 1117012018828214424) (lf 3293511)) (node (lf 3422740499) (lf 516151) (lf 958565) (lf 3506547)) (node (lf 86322065875085) (lf 15638012041) (lf 202317388120144) (lf 100066027552796)) (node (lf 15637881001) (lf 102157552558725185994768402) (lf 139104060407996) (lf 126456051843126))) (node (node (lf 13356032135) (lf 136901614297269) (lf 6241869909) (lf 3424599)) (node (lf 10268893319) (lf 1663171) (lf 1908841) (lf 3506557)) (node (lf 10335993998) (lf 129206509461643) (lf 2007157) (lf 12214255651)) (node (lf 11611234445) (lf 14564368595) (lf 3211535) (lf 138550948364346))) (node (node (lf 10403029131) (lf 11584834534455803985946) (lf 139103053717661) (lf 3440993)) (node (lf 101715631349911) (lf 1630279) (lf 1630362445917274154) (lf 1597584)) (node (lf 1368227) (lf 15906611405) (lf 139104933028053) (lf 15435874339)) (node (lf 92487031301390908245950482) (lf 12617996333166656798742) (lf 3162411) (lf 16643981379))) (node (node (lf 96216999387271) (lf 68723570860061) (lf 1585318752055656480) (lf 3391851)) (node (lf 10404368996933625331722) (lf 127008023044231) (lf 139104127639725) (lf 102264782405656)) (node (lf 56628540137479) (lf 5436465225) (lf 136905574121688) (lf 14631157850)) (node (lf 12685058227) (lf 8120901717) (lf 3350935) (lf 126458199326806)))) (node (node (node (node (lf 2617368583) (lf 16912449637) (lf 2617368583) (lf 2617368583)) (lf 101167352135830) (lf 12765570287955625001034) (lf 3293515)) (node (lf 5570453523) (lf 4228325409) (lf 2007269) (lf 3252619)) (node (lf 121506572181645) (lf 58829979623499) (lf 63228563054643) (lf 113260167282716)) (node (lf 1342104577679573002) (lf 133605361361107) (lf 3187075) (lf 138550679928886))) (node (node (lf 92919001391241) (lf 136901614280857) (lf 68725718605853) (lf 3211609)) (node (lf 118207768879239) (lf 696397) (lf 8121032777) (lf 3441023)) (node (lf 270365) (lf 8634004080183119200394) (lf 68727329415253) (lf 1597475)) (node (lf 96218744414351) (lf 14832836821) (lf 3244315) (lf 14362894422))) (node (node (lf 11476885643) (lf 103916399583387) (lf 1135028616763703452) (lf 3539297)) (node (lf 6789122479188201341064) (lf 56629748359175) (lf 15906726059) (lf 1179749)) (node (lf 160535408967714) (lf 1695823) (lf 9298276040562678857908) (lf 16241279011)) (node (lf 133603213615283) (lf 118211661586583) (lf 3162419) (lf 117661569302606))) (node (node (lf 11745222795) (lf 68723570810909) (lf 63229100089443) (lf 3244397)) (node (lf 102814874558603) (lf 5973286983) (lf 1135037413527748780) (lf 117657945423896)) (node (lf 96218610196615) (lf 114912858316945) (lf 136904768684216) (lf 15704899690)) (node (lf 16443187381) (lf 8120901657) (lf 3473729) (lf 138552827412566)))) (node (node (node (node (lf 10134560903) (lf 136354877866086) (lf 10134560903) (lf 10134560903)) (lf 3825655861) (lf 121510733439179) (lf 3440975)) (node (lf 116560313385109) (lf 466977) (lf 1612345848116297798) (lf 3449251)) (node (lf 10805797015) (lf 99739700883462732043010058) (lf 1666395090623021106) (lf 15369207836)) (node (lf 129205167038635) (lf 1089990970819895490) (lf 3285391) (lf 117660227125306))) (node (node (lf 1138699) (lf 1116994424628641944) (lf 6241755165) (lf 3473755)) (node (lf 14429905047) (lf 1745091) (lf 136904835670185) (lf 10201727000)) (node (lf 10805780625) (lf 6241755211) (lf 112434528969722038816768052) (lf 13825761358)) (node (lf 32439284441139) (lf 14832803989) (lf 3195173) (lf 1597541))) (node (node (lf 86321394720907) (lf 103366643761306) (lf 778319) (lf 3359079)) (node (lf 7969822190145161576584) (lf 56630687883271) (lf 129207851638955) (lf 16241524850)) (node (lf 1417385) (lf 12322848423588720590862) (lf 66527500640313) (lf 16912449571)) (node (lf 1089973376486105250) (lf 118761685827734) (lf 3424567) (lf 126457662455886))) (node (node (lf 13892968591) (lf 103916399599773) (lf 133606435250403) (lf 3408241)) (node (lf 14698111115) (lf 7047159881) (lf 1892559) (lf 126454038577176)) (node (lf 127005875364007) (lf 50033618231379) (lf 1711436585663037500) (lf 102266795671606)) (node (lf 1499191) (lf 136903762043081) (lf 3178821) (lf 128657491050586))))) (node (node (node (node (node (lf 1335431) (lf 15436914790) (lf 1335431) (lf 1335431)) (lf 11437260579666835849238) (lf 977398781112287384) (lf 3342661)) (node (lf 936836693155233932) (lf 851282596235411612) (lf 827491) (lf 3359091)) (node (lf 85837127663781805736280084) (lf 14564335817) (lf 893033) (lf 10469269532)) (node (lf 11342766217) (lf 50033618214931) (lf 139104597410012) (lf 119858981978166))) (node (node (node (lf 13355835527) (lf 136355683172466) (lf 13355835527) (lf 13355835527)) (lf 8120639541) (lf 120960977551514) (lf 3342675)) (node (lf 47832447000599) (lf 680003) (lf 15638257863) (lf 3391869)) (node (lf 10738679958) (lf 120410282221707) (lf 134156727894194) (lf 138548935098396)) (node (lf 8633859947400709554314) (lf 6241853525) (lf 3482023) (lf 128655343566906))) (node (node (lf 5033385995) (lf 32439015923739) (lf 139103053766861) (lf 3318163)) (node (lf 31338296188951) (lf 1876173) (lf 58830516477995) (lf 12214992950)) (node (lf 352291) (lf 15906480331) (lf 136905641320629) (lf 1876003)) (node (lf 63225610002451) (lf 48934106488855) (lf 3162407) (lf 15705071722))) (node (node (lf 96216999387275) (lf 8389107771) (lf 6241853473) (lf 3309929)) (node (lf 50031738707987) (lf 118210990497927) (lf 8389501005) (lf 10939990040)) (node (lf 1876149) (lf 5436465229) (lf 136905641238745) (lf 1597614)) (node (lf 7852204085) (lf 8120901719) (lf 3473723) (lf 119861129461846)))) (node (node (node (node (lf 106663500660870) (lf 16242221170) (lf 106663500660870) (lf 106663500660870)) (lf 101717107859607) (lf 1794139) (lf 3342663)) (node (lf 5570224147) (lf 4228341815) (lf 1876195) (lf 3277173)) (node (lf 121506572230805) (lf 8560262142083443769480) (lf 1990771) (lf 102265050841116)) (node (lf 1044936279962468488) (lf 102158438020455122562727954) (lf 778303) (lf 128655075131446))) (node (node (lf 7305658333200028598407) (lf 101717107875993) (lf 6241869901) (lf 3473751)) (node (lf 12282175639) (lf 1728707) (lf 8121032807) (lf 3359103)) (node (lf 1318945) (lf 129207314768011) (lf 68727597867123) (lf 12215148598)) (node (lf 15906218155) (lf 14832804051) (lf 3244303) (lf 13825065027))) (node (node (lf 10403045515) (lf 11584834533905444192282) (lf 139103053652125) (lf 3473761)) (node (lf 119309428007063) (lf 47834058006599) (lf 1630361895557480490) (lf 13825605710)) (node (lf 1400995) (lf 14832738445) (lf 139104933028021) (lf 15436374118)) (node (lf 92487031319405306755432466) (lf 12617996332616565440534) (lf 3195179) (lf 16644595832))) (node (node (lf 113809185431687) (lf 4094074909) (lf 1585318752055590944) (lf 3457387)) (node (lf 10537361547) (lf 7896134315035445444742) (lf 130307900154029) (lf 10201096216)) (node (lf 1324087979878400006) (lf 663631) (lf 136905574121656) (lf 1425509)) (node (lf 12148170901) (lf 5973385241) (lf 3375425) (lf 128657222615126)))) (node (node (node (node (lf 4764852231) (lf 16913309820) (lf 4764852231) (lf 4764852231)) (lf 101167352037526) (lf 12765570287955625000986) (lf 3342667)) (node (lf 82814444134824463330082835) (lf 499769) (lf 1892455) (lf 3375481)) (node (lf 121508719730837) (lf 58829979639883) (lf 1666395641519816786) (lf 117658213859356)) (node (lf 1342130965958639626) (lf 133605361377491) (lf 3195139) (lf 12482797626))) (node (node (lf 110511187435657) (lf 136901614182553) (lf 8389369941) (lf 3359067)) (node (lf 118209782161559) (lf 11953940565911115726914) (lf 13282196222757368004680) (lf 3473791)) (node (lf 270361) (lf 8634058124478159274122) (lf 68727329415221) (lf 1335363)) (node (lf 11745452199) (lf 16443449557) (lf 3277083) (lf 14630469699))) (node (node (lf 13624369291) (lf 102816351084699) (lf 1135028616763637916) (lf 3162467)) (node (lf 7969714099905612644488) (lf 56630687948871) (lf 130307900334283) (lf 1876112)) (node (lf 1384611) (lf 44535523139655) (lf 2039929) (lf 16241680498)) (node (lf 133603213631667) (lf 118761685926086) (lf 3277107) (lf 119860592590926))) (node (node (lf 13892706443) (lf 11658900734477227950108) (lf 106993846205060452603936802) (lf 3342701)) (node (lf 120407060603019) (lf 7047028807) (lf 1925351) (lf 119856968712216)) (node (lf 100616656707719) (lf 114912858284177) (lf 2072701) (lf 16241770610)) (node (lf 12685058197) (lf 103972048106303450790821912) (lf 3506497) (lf 14630559834)))) (node (node (node (node (lf 11208302727) (lf 138553901154406) (lf 11208302727) (lf 11208302727)) (lf 3825655833) (lf 121510733439131) (lf 3457359)) (node (lf 116560313417877) (lf 1441185969646010400) (lf 1612345848116297766) (lf 3506553)) (node (lf 10805797007) (lf 99740291179273090748661770) (lf 134706483716307) (lf 126454307012636)) (node (lf 102816082649227) (lf 1089990970954113218) (lf 3293443) (lf 119859250413626))) (node (node (lf 1812062219) (lf 1116994424494424216) (lf 8389369885) (lf 3490139)) (node (lf 118209782145159) (lf 1679561) (lf 1117020816129425608) (lf 10470162460)) (node (lf 88521223381137) (lf 6241787981) (lf 112434676543674628493180980) (lf 14362001443)) (node (lf 63225610018867) (lf 16443416725) (lf 3227941) (lf 1876163))) (node (node (lf 918828891648401546) (lf 102816283967642) (lf 6376087639) (lf 3408231)) (node (lf 1269787) (lf 98530627489893313900199942) (lf 1062978719843958954) (lf 16644178040)) (node (lf 1482921) (lf 12322848423038629232654) (lf 1693419988130267224) (lf 16912769148)) (node (lf 3825639475) (lf 118211594469526) (lf 3522871) (lf 128656685744206))) (node (node (lf 7600842263877932630150) (lf 139100906021037) (lf 8634112179769926238370) (lf 3441009)) (node (lf 14698373275) (lf 14027399367) (lf 1892527) (lf 128653061865496)) (node (lf 127005875298439) (lf 63227757764691) (lf 1711436585662906428) (lf 12214362166)) (node (lf 34638441930803) (lf 119311441666201) (lf 3195205) (lf 133055537627226))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13a2416c39707ad 0x11741ac482f8916 0x1272419c36f1063 0x127a41ac2a30552) (w 0x197241bc1450296 0xdd436248398d62 0x20ee1fa86fc86eb 0x16a42fc483d895e)) (q (w 0x20ee41d881c8bf3 0x19fa41fc69d0d35 0xb2a33fc69b0d3a 0xa343b0484187fe) (w 0x211634e864c9087 0x211e238869b8d36 0xf72424c4af0abd 0x1abc2c8484b8176))) (q (q (w 0x213e34b884d8b56 0x1922428c6b10d2d 0x1ac435748538d62 0x215e2c8864910ab) (w 0x20e434b485988e2 0x178635885e090b7 0x128c331c5a70cc5 0x215642a869690bb)) (q (w 0x85242fc84f1091 0xca42114861815e 0x2196358867a90c7 0xd4c16548678d5e) (w 0x180434a867486a7 0x962434c2b709d2 0x1ae42c8486b83ae 0x16442d486ba90db)))) (q (q (q (w 0x2d605a83dc90df 0x21c6145828d0ef9 0x3a439c28b0ec5 0x1a842ea487582a2) (w 0x5540e685bb0bab 0x21de05e812c839b 0x15f243cc1f50aa9 0xf7243dc53b04d6)) (q (w 0x1972183c2ff060e 0x1284432c50d10ca 0x76243ec4e3095e 0x6bc2c4487f83d6) (w 0x17842f748818356 0x1a9c354864a9107 0x1dac0588126910b 0x2bc0588784910f))) (q (q (w 0x1f43ea4889824e 0x222e09381290162 0x22363da8741001d 0x1d4007488f80ea) (w 0x22463b087810e5e 0x35a449c5ab0d49 0x194244ac0b107fe 0x1a0c30f48978ca6)) (q (w 0x188632986209133 0x18da44dc5a50bb9 0x227e324889d8d62 0x3a450c6a90bc5) (w 0x3a3a2c7b90e8a 0x3a451c75f0fa6 0x3bc399c7990e66 0xadc2d18606914b))))) (q (q (q (q (w 0x1ad42c848a78b8a 0x21be43785de9153 0x22ae2238323084d 0x1f9a420c3fb1081) (w 0x3a456c46108c6 0x3a3a5c2cb0e96 0x1d043f388af81fa 0x22c623084630f6a)) (q (w 0x22ce15682af0845 0x17bc2ecc6b10bb1 0x161a45bc207116b 0x18b245cc493092a) (w 0x1ac431448bb8d3a 0x1e04397800e917b 0x22fe45d861c8e5f 0x23063c282210fe5))) (q (q (w 0xb2a461c17d0431 0xf9c3c948c5888e 0x22f432448c78f0a 0x232e35486a69193) (w 0x175a466c18902d1 0x73e2e081cf0b3a 0x16763f5874102d1 0x16223a0c5fd056d)) (q (w 0x5a2467c493092a 0x17123afc8170ebe 0x4a22d1c1550b46 0x150c2b845c580ea) (w 0x12542a388cc902f 0x23360a685710aea 0x97a468c4950a4d 0x3fc09648d380a2)))) (q (q (q (w 0x1dc03a876891ab 0x5340a8821891af 0x3fc07d874491b3 0x237603a812c91b7) (w 0xabc1ef48df81f6 0xa3439748e18556 0x4b2472c0fb11c7 0x150c29348e780fa)) (q (w 0x23ae22d846e91d3 0x1924476c6b10c31 0x18e6354863891df 0x23ce20b88f18c56) (w 0x27a47ac6630c5d 0x45e0fb83bd022e 0x108a0fbc69d0c39 0x99439343bd8656))) (q (q (w 0x9943d448f784ce 0x9cc3bd48f98e46 0x9cc41248fb8e16 0x12bc25048fd8e42) (w 0x1cac3b3800e91ff 0x238446c800e9203 0x1ec439e800e91b3 0x7be0f7809e8e7b)) (q (w 0x240e24784950a49 0x1ae20c0c14d0301 0x12542b749058ca6 0x169c34049078922) (w 0x1dac1f387788b4f 0x19ae358866a9213 0x242e286867f0ac9 0x8ee11e815f0475)))))) (q (q (q (q (q (w 0x1a1a11ec69d0d15 0x4e4093490d8d62 0x1602488c0b1121f 0x224c343491389c6) (w 0x224e05d800e8d0f 0x24560f581f304b5 0x220e14f88830495 0x16ec48bc6a10b25)) (q (w 0x158a48cc1550006 0x1aa4344491b8a62 0x1a24354865e923b 0xa344c51d0946) (w 0x19f22c9c5950b26 0x4f436845959196 0x247e35289128cfb 0x1c0a490c261053d))) (q (q (w 0x1d82491c21f0442 0x11743f049258442 0x24a622e8782924f 0x1092495c45d0fc9) (w 0x11743eb492d81fe 0x138c2bd492f88b2 0x24ce27184c89263 0x24d62c781c5049d)) (q (w 0x15fa2d4c5a90bd1 0x8843f145e98a5e 0x24e6050812c926f 0x12060a9848f0901) (w 0x80a49dc07b0255 0x116c3ea493d8936 0x25062578564927f 0x220a4a1c52d0b0d)))) (q (q (q (w 0x162a441c58f04ca 0x220a4a2c52d04c2 0x8843e74883838a 0x231622188c4928f) (w 0x11743d849498846 0x24fe22e893e9297 0x22d614f88b50409 0x250e28b84e11285)) (q (w 0x23124a6c41f04b9 0x1a0c337494f85c6 0x161c0fc855092a3 0x71412545518b1a) (w 0x255622c876c92a7 0x1cf2336c6a90cd9 0x994125495788ba 0x147434585a50bca))) (q (q (w 0xec41cd468b86f6 0x216042814092b3 0x80a4adc5a90491 0x5022d2c5a50bba) (w 0xabc21445dd80e6 0x11743ee495d855a 0x188e350862292bf 0x1f44b0c0730d89)) (q (w 0x258e296856280fb 0x17f4308c6a10c21 0x1f924b2c2b7063a 0x12b42b249678a5e) (w 0x25ae45e867a92d3 0x10a24b6c0290259 0x1a74330496f872e 0xa401683de92e3))))) (q (q (q (q (w 0x25d61da82ca92e7 0xf7a428c8510c31 0x6ec10c497785d6 0x25ee0ae823e92f3) (w 0x18aa4bec1ed050d 0xfac2b1497f8d52 0x250e4a184c89303 0x13024c1c1eb0471)) (q (w 0x26162b68571031a 0x6024c3c9510999 0x8644c4c215030a 0x1bc4373800e9317) (w 0x16ac35285808dcf 0xc48b85fc8b57 0x13ec23f45fd856e 0x70c48c491789fe))) (q (q (w 0x7e42aa4919837a 0x55c007498d8b06 0x263e032812882af 0x1f524c8c1d70431) (w 0x22b645687d708be 0x5524c9c1d704bd 0x118c3b548a7914e 0x39438b49958ed2)) (q (w 0x117c3b649978fce 0x7e414449998ed6 0x123c23f499b8b06 0x267622e87de88ff) (w 0xbba4cfc45d0ed1 0xb1422b42ef8602 0x194c342445588aa 0x26861cb83d888af)))) (q (q (q (w 0x268e2238325084d 0x14924d2c8410169 0xe5421289a78776 0x12f41fe856c9353) (w 0x15b40c685709357 0x26be2c5877a935b 0x10920e7c1cf02a9 0x14aa4d8c429068a)) (q (w 0x21542b149b383ae 0x26de29789b58b22 0x1aca4dcc85708d9 0x164420a89bb8c72) (w 0xc4c18c85fc937b 0x108c02b8334937f 0x9cc14f49c1884a 0x271607f825a9387))) (q (q (w 0x14724e3c8430b21 0x18da123c4cf048e 0x97a2d5c4150b56 0x137607f842909ba) (w 0x62c01083050071 0xf3446484708073 0xe1c1be85fc8c6f 0x272e0b784a29393)) (q (w 0x105433786830c79 0x7e412c466f899e 0x211c2b249cd83e2 0xcca423c4af07ea) (w 0x273e15682cb0722 0x6fe1bf81bf114d 0x10624e8c2e907bd 0x227c23649d38862))))))) (q (q (q (q (q (q (w 0x4f409549d5882e 0x19424ecc07313af 0x170c0aa445788ae 0xea40f488a693b7) (w 0x2776352857b0b02 0x21cc4efc1d70a4d 0x14dc14f87771086 0x2786138852d03ce)) (q (w 0x278e237829b0b01 0x278613889e10af9 0x279625883730a19 0x4ec4f3c0f30251) (w 0x21be437820493d3 0x27ae032813d0245 0x27b623888ef06b1 0x25024f7c9eb0d89))) (q (q (w 0x18a435889f18d2e 0x12724fac3cd13e7 0xa3410249f7895e 0x18b4422846c93f3) (w 0x27ee1b7850c908b 0x264a4fec1350e15 0xdac23849ff8346 0x280e1fa846c9403)) (q (w 0x1ac4324836f08e1 0x1b12502c5910d5e 0x21cc2c84a0780ca 0x196423d849c9413) (w 0x167c32385ca9417 0x2836251800302de 0x1ad434e866113ed 0x24143184a0f8b22)))) (q (q (q (w 0x1acc2c849058b22 0x284e21f89b89423 0x10cc3bd82810e15 0x10c44d78a158862) (w 0x285e21889b8935f 0x1aca4d7c42b135d 0x164450cc6a70d52 0x11ba50ec57b1437)) (q (w 0x181c15b4a1f86de 0x4bc06c86e88c0f 0x11b41e6821b018e 0x1a64325862b0ac6) (w 0x10c42bd86a70d52 0xedc2a483bf0ef6 0x25fc1e640c78a5a 0x31c2bd80a10d4e))) (q (q (w 0x14b42a4877b0862 0x3661b7846a818f 0x1a6635886a50af9 0x21fc0af84c10ae5) (w 0x216c2b2497f83b2 0x28863b984af093a 0x1272511c3df059a 0xdbc485486590ca)) (q (w 0x13843b08223095e 0xfe43bc80bd0dd2 0xf7c1eb83e107f6 0x4dc31b490b8ee6) (w 0x4bc0934a25814e 0x1abc429846a944f 0x28a6268852490a7 0xdbc4324a2b8a8a))))) (q (q (q (q (w 0x194c3184a2d895e 0x164450c85808c63 0x28b62398a2c9433 0x118416b80c70a4a) (w 0x1dac4848a2f89c2 0x99c34c4a318ef2 0x28c234cc5910d5e 0x1d9c178890b1456)) (q (w 0x1dcc3b684f90ed2 0x93c2d486ba9217 0x1d9c457424f8b22 0x242c2148a2b8e56) (w 0xcb6196800e9217 0x1da2518c3d705e2 0x1d9c3958a2f065a 0x135c29285450ef2))) (q (q (w 0x1514484876d0ee6 0xcb63b584d70a4a 0x28c4196832f001d 0x1d9c3958525076e) (w 0x1432196c90b09ae 0x1dcc25788490cfe 0x177e2fd85de8cff 0x1da42928a2d0ef1)) (q (w 0x25dc16683b707f2 0x138405f83df07b2 0xf5c01583d89217 0x88c05d8a22945b) (w 0x1ba43b9890b0ec2 0x11cc1fc877907f6 0xf8451683b70a4a 0x13e43b44223945a)))) (q (q (q (w 0x15143bc8a2f07f7 0x4dc4dc490b8ee6 0x28a2517c8731447 0xcb4111876b1216) (w 0x1ac362490b8eda 0x15143b889849453 0xf8419682231212 0x21542b042239216)) (q (w 0x1a6242ac925138e 0x21540eb876310e6 0x1ab42c04699895e 0x11b442ac6510ca6) (w 0x138447d81351217 0x28c622d877b0e16 0x15cc11980ff12fd 0x1cac27a815d0982))) (q (q (w 0x24241f486e90ee2 0x28b4294876b1462 0x111422183b50776 0xb1421484230856) (w 0x19fa4bfc223065a 0x265434c467f86de 0x152451687790ef6 0x14ac29683b70a8a)) (q (w 0x25fc26b83290a4a 0xcb43b984e10446 0x143422b846a8447 0x135e35b8590865b) (w 0x88a34cc2590ec5 0xbc41eb422389ee 0x28c61f0897f945a 0x18409780870d89)))))) (q (q (q (q (q (w 0x271c0eb8a089467 0x15ec35386a90d66 0x1dec292852b0a5a 0x11ac4f289dc8d67) (w 0x1abc35886490cf6 0x1ca43b288430b22 0x1da41b787730ede 0x28d605e83de9413)) (q (w 0x116427084d10d65 0xb2c275877b0862 0x1ace3b887670446 0x15bc1f084ad0659) (w 0x60251bc9850462 0x84c10a8a398052 0x8540af8a389477 0x12b44324a398426))) (q (q (w 0x1acc211876c90cb 0x88c165834d068e 0xcb2111c7710ece 0x1ace218890906de) (w 0x282627084f91411 0x14840e98a3702d1 0x192c1f0846a946f 0x8c43548213119a)) (q (w 0x151c2bd81690d4e 0xdbc51b85270a5a 0x1cac26884f90ed2 0x134611184e10ee2) (w 0x2822353c89f08dd 0x13bc3bd843109a2 0x134622c833909d6 0xb2c1d683b11309)))) (q (q (q (w 0x88c3b3877109a2 0x37c097888689a3 0x18f4327841708de 0x1a041fa86830dd2) (w 0x1acc286832d0782 0x116427c876906de 0x13ac3bd84310ef2 0x12bc111837b09c2)) (q (w 0x1a063b984d10ef2 0xb5c286896b0791 0x2424359c3fb06de 0x1a0416583930ed6) (w 0x1dc42688779095e 0x88c1bd84e10ece 0x21ca268c4590ee6 0x28cc1ae468183ae))) (q (q (w 0x1a74324861d08e2 0xf24314862d0d62 0x2192466c36f08b6 0x8dc32c857508f6) (w 0x151c30281690c8e 0xf8c4c286e9056e 0x23341f083e507d2 0x13e43b4836f05ae)) (q (w 0x1dbc39587290eca 0x1384261850f0ee2 0x21963b9822306f6 0x2192466c0f30e15) (w 0xd2c19c84ef06a2 0x1dc43b383950596 0x13443b683970ed6 0x12bc35943958446))))) (q (q (q (q (w 0x116c1ca87791212 0x13443b683970ed6 0x1dcc111837b09c2 0xe5607f87628447) (w 0x852268c8670b21 0x22ec1e544ef8d02 0x180415b46b38c9a 0x14342ca857a8c03)) (q (w 0x2196256850c8b2b 0x2842111c4f70445 0x9342f1c5e30d52 0x219e0fc825a8d53) (w 0x194c35c8a35138d 0x10c44b5c46b0ca2 0x10ac4b54a0988b2 0x28243bd85430b0e))) (q (q (w 0xf8422c822305e2 0x1da41b7876712fe 0x11644e3496b89f2 0x2fc4c88a2e9413) (w 0x194432986b91412 0xdbc22c843108d6 0x75c5174a0992e6 0x194432986b9138e)) (q (w 0x161c294842b08d6 0x25ac504877b0a86 0x1da41b784590446 0x25fc20086e907c2) (w 0x161a4b5c76709f2 0x1cac4494a098a86 0x267c2c84a2f8ece 0xe5614783949467)))) (q (q (q (w 0x25cc05f899110e5 0x28cc1ca8761115e 0x194c35c87670e56 0xdbc1f0846b0ca2) (w 0x13e43b4899f12fe 0x26c419284230856 0x1d9c165896b0eda 0x13e44bf46b98ee2)) (q (w 0x28ce2b5821492d7 0xf3a51ac233042d 0x5b44e489bf0152 0x191c32c847b0946) (w 0xf8c18c82b70c0a 0x187c235883307ca 0x1a0c324862d0cc2 0x1ad435b86b10d3a))) (q (q (w 0xdbc16b845b0d5e 0x13e4316c769138e 0x130c3b787290eca 0x1dc43b382cb0672) (w 0x1dac22d87610ee6 0xc404149c78862 0x1ba436288af146f 0xd741f4812f00c2)) (q (w 0x192430f846b11d6 0x1abc35b86b10d06 0x164422d87670e56 0x13e43b482d706de) (w 0x108c215834f0692 0x1db44d88325072a 0x1d9c165845b138e 0x1d843b9876b0ee2)))))))) (q (q (q (q (q (q (q (w 0x18b21cac6b90a1e 0x231427c876d1332 0xe543bd8a090856 0x1dbc39487650ec2) (w 0xb2c19c84c30a1e 0x1ae43b587710ece 0x128a1cac7730446 0x172c23d89cb002a)) (q (w 0xadc30286470cb2 0x11ac1ae83e507c6 0x1a0c32486610c3e 0x1ad435b86b10d3a) (w 0x1dbc39487650d5e 0x172e1b782d708b6 0x167c25886471415 0xe1c00980031392))) (q (q (w 0xd741e483cd0632 0x199430c86291066 0x194432486530d62 0xdbc16b845b08d6) (w 0x18a60c484c08c3f 0x1ba411980af09dd 0x172c2c8861f07d2 0x1ca43b284f90ed2)) (q (w 0xce4261850f0ede 0x1dac22d81fd0ee6 0x3fc43944ef8862 0x1d9c16589b10c5b) (w 0x1dac22d85910ee2 0x10ac27c87690b96 0x13bc3b683250846 0xb2c19c84c30a1e)))) (q (q (q (w 0x1ae43b587710ece 0xe561ca81fd0ee6 0x13e43b6861f0ed1 0x261421588c507c2) (w 0xe543bd85431412 0x143c3b787290eca 0xb2c19c87730986 0x1ae43b587710ece)) (q (w 0x232423543958446 0x2dc20644ef879a 0xada2e5c3d707be 0x191c16886058c0a) (w 0x55423985c3093a 0x14b429c853b0a4a 0x194c34f86651092 0xdbc257846b0ca2))) (q (q (w 0x1db419284228b87 0xf842e1842b0862 0x13e43b4899f12fe 0x1dcc3b787290eca) (w 0x1dc43b382cb0672 0x1492328c3950ef2 0x1274296868388e6 0x1a7434b86611092)) (q (w 0x12bc35786b50d62 0x14ac0f885548d3b 0x170c1fd46af8a4a 0x1ca43b289090862) (w 0x1dcc3bc83390ede 0x1d9c165876b08be 0x1ad63288771072a 0x1da44ca89090b85))))) (q (q (q (q (w 0xc94211842b09f2 0x1d9432886b50eda 0xce43b9876f0e52 0x1de43b887670596) (w 0x19cc2744651872a 0x195c29686a10cfe 0x1d94239847b0a4a 0x130c287876f0e52)) (q (w 0x192414a847089d3 0x288432e86b10b22 0x1dcc257869d093a 0xf7a14ac36f08b2) (w 0x13a414a82cd0162 0x1da44bf83e1081a 0x1d9c165833909f2 0x19441ca87790ee2))) (q (q (w 0x1a7619289488cff 0x1da416b84e90529 0xce43b9890909f2 0x1a743b5876d0ef2) (w 0x19fc3b887670ef6 0x19443bd869d0eda 0xe543b887670596 0x13a64298590872b)) (q (w 0x224c095806b001d 0x221c38586c501de 0x1d9c395812f026a 0xfe44b546518782) (w 0x1864419467f8ece 0x187c32483130d62 0x28243bd843108d6 0xb5c1b783e1076a)))) (q (q (q (w 0x1d9427c8769130a 0x143c3b8876f0e52 0x15143b982230986 0x18fe329863e8c33) (w 0x1862329c6811085 0x19fc3b5840f1332 0xed42114619872a 0x10a233fc4d9130a)) (q (w 0x19fc3b646818202 0x151429287710c32 0x139c30f4619872a 0x1da416b80c70862) (w 0x25ac3b5890909f2 0x1d9c3b787290eca 0x18643bc84c30a1e 0x15243bd83b70ee6))) (q (q (w 0x283c3b940c7872a 0x19fe42f87728c3f 0xb5c41988511091 0x1da44bf876b1212) (w 0x1db421183110652 0x18643bc8767018e 0xeec1db852d0ee6 0x1d9c4b540c7872a)) (q (w 0x266443189948653 0xedc1dd80c70652 0x139c19640c7872a 0x12bc3b684310b86) (w 0x1d9426c842306de 0x13e43b4876f0e52 0x14943b986190ef2 0xed42c3877b07c2)))))) (q (q (q (q (q (w 0xca611180c7072a 0x11cc3bc89090529 0x1da43b582d70a4a 0x36214ac77309f2) (w 0x1db4211842b1212 0x19743588649052a 0x1dac25782d7093a 0x13e426c876912fe)) (q (w 0x18643bc87730ece 0xca4063852508e6 0x31c27c899e818f 0x3662f1824a818f) (w 0x198214ac0bd1085 0xf7a0fbc83303ee 0x161c3bd43298176 0x105a1cac42b0862))) (q (q (w 0xd6226cc5911376 0xb5c41945c385ae 0x31e27b80c68bc7 0x4aa30cc0df024d) (w 0x84a32ec127009e 0xf22330c2150052 0xac4240469d920a 0x11fe0a9847e8903)) (q (w 0xe620eec15103b9 0x12542a94399855e 0x120e0a984828aa7 0xe720edc15103b5) (w 0x53c0d2439d855e 0x6a60a781a8834b 0xcca0d3c14f034d 0xabc1cd4333855a)))) (q (q (q (w 0xe7e157839e8737 0xbc20c1c14d0305 0x5440ec42f18556 0x1ac624a887883b3) (w 0x13ca2aac4950aa9 0xab419a44f38926 0xcc61568330866b 0x12fa19bc2ad066d)) (q (w 0x124426044bf8922 0x13d624984f48983 0x21fa278c49309e1 0xabc4ac415182a2) (w 0x1ade0a989168d6b 0x2632177c2ab05dd 0x51c0cb46b98776 0x14fe246853e832f))) (q (q (w 0xc82170c2a305c1 0xa9418f4321854a 0xc76152831c863f 0x150225bc489096d) (w 0x123429e4541891a 0x72e0a481ca8a7b 0xe3a0b7c14502dd 0xa9c1c6438f854e)) (q (w 0x6560a38194871b 0xb7a0b8c14502e1 0x52c23c42df8546 0x11de0a5847688f3) (w 0x274a23dc14b08f5 0x5240e6472b88b2 0x18de22d8636839b 0x27b2428c2a5137d))))) (q (q (q (q (w 0x116450b485388ba 0x21fe15389c890f3 0x2752277c45b09dd 0xfa4512488788b2) (w 0x6fe15381be9127 0xa2cfc59f0005 0x165c00145a18b42 0x16662cc80028b2f)) (q (w 0x25a001c59b0005 0x16ec0aa40978b62 0x16c62de81548b37 0x5522ddc5bf02a9) (w 0x17fc15b41558b82 0xade30182b68b7b 0x16ca2c8c6bb0b21 0x17ec2dc45b38bf6))) (q (q (w 0x25e2fd80968b73 0x18222dfc6a10cad 0x1a842e345c18d42 0x173635085cc8b8f) (w 0x165a2e7c6a30b9d 0x1a8c2d845978d46 0x16f635185bc8b63 0x16ea2ccc6950b31)) (q (w 0x1a5430045bb8d2a 0xe33c80028bf7 0xada0aac67902a9 0x191c30642b78cf2) (w 0x180632386148bff 0x18122cfc6470b3d 0x17b42d046038c8e 0x5360a6800e8b43)))) (q (q (q (w 0x3a0adc15b001d 0x50c007415382a6 0x53e0a7800e8287 0x3a0acc159001d) (w 0x1d2400745ed8e6e 0x18263a7800e8c0b 0x3a306c757001d 0x1d6c00746158e12)) (q (w 0x195e3a9800e8c8f 0x5a2007c6c3001d 0x2c0b44007800e 0x5a639c81688017) (w 0x11da23cc2a908f1 0xaa423d44778552 0x11e6243847888f7 0x11ea23bc48708ed))) (q (q (w 0xac423f447b890e 0x120e24784828cf3 0x1ae234ac48f0d6d 0xac40a946a1892a) (w 0x50e39a814282a7 0x18122f6c2a10bd9 0x1efc0b446058f7a 0x18263e1860882d3)) (q (w 0x1852306c7cb0c19 0x1f3c32346158e26 0x195e3e386568c8f 0x6fa007c6cd001d) (w 0xbb41cc41bf8292 0xc5c2e146a390ea 0x1ade31c861a8b87 0x54235cc0ef1201))))))) (q (q (q (q (q (q (w 0xa5c2b046bb841a 0x213446586970afa 0x7c0c046c39422 0x1c2601282188d9b) (w 0x1c4e005800710e9 0xa7a39ac84d13e1 0xbe4453473784ca 0x12ce25988a68e73)) (q (w 0x69a3a4c1ab0511 0x1d3e12f825b0356 0x8123a9c84d0bdd 0x22fc1af4757843e) (w 0x1ef61d789a68eb7 0x22be29383b10a55 0x24ca48bc8f10835 0x1da24a4c4d712a2))) (q (q (w 0x39c0ca495989fa 0x26360d884f292d7 0x25243ba49958b16 0x174c4b585929293) (w 0xb3c1a186030e82 0x105420d804105b2 0xd6c1ac84c9099e 0x21b444c89510c7e)) (q (w 0x1ca43b2876f09ae 0x3c412d45d3862e 0x106444e891e92d7 0x266605c8152923f) (w 0x1a0a268c4d10a19 0x1c480468386f6 0xdec29449a78016 0x28624dfc1bb1377)))) (q (q (q (w 0xc724e3c77509c6 0xdec21249c98092 0x274e1d588a69397 0x18724eac2ed07bd) (w 0x21424f6c517047a 0x1adc20a49f18716 0x282e16683588d6f 0x16ae27183170b55)) (q (w 0x2402507c753053d 0x282c1eb4a178172 0x1432505c37b0822 0x145a50cc58709c2) (w 0x180c3334a218a5a 0x13244a8862e944b 0xc5c16b84750792 0x1ac0954a3d870a))) (q (q (w 0x290607f8426947f 0x15c521ca2d1201 0xe44522c423084a 0x283e1328a0e948f) (w 0x229a524c0b90255 0x138c2864a4b89ce 0x293e4ca8586949b 0xc442114a518a9a)) (q (w 0x18841e7835906f6 0x294e454886d1176 0x21fa52ac02707bd 0x20cc1ad82d90082) (w 0x1dbc18b85d3099e 0x2844336836f0e52 0xd6a16cc86d0c42 0x1b1418b808700c2))))) (q (q (q (q (w 0xd44275834b0eea 0x188444b846b072a 0x269a043c36f10da 0x28542c643518ee2) (w 0xc5c4de45d38856 0x10541ab846a934f 0x22ec31c88970792 0xd5e4548a1110da)) (q (w 0x20cc4dec01705c1 0x29661b78a5786b6 0x13a252dc53313b5 0xe141ab4a5d86de) (w 0x5c2d0860e94bf 0xd6c52c838b007e 0xdbc20a84191066 0x298e05883d894c3))) (q (q (w 0x299e28b8a6586f6 0x29a6226844f0595 0x29ae1b7865108dd 0x106a536c3e114b9) (w 0x182c4de4247848e 0x11942de835b06b2 0x4dc37449bd87e2 0x29c609b829e94df)) (q (w 0xfd4539c6510dd1 0x1de452e846f1212 0x1ac4804a7586de 0x4ac093804f14ef) (w 0x1dac1c283cb0142 0x4dc37486c50ca2 0x78414f465188e2 0x276c29982270a36)))) (q (q (q (w 0xfc42338a0b0c06 0x10b432883e11212 0x18841b78a75085e 0x17e443688970c62) (w 0x1de4454823d0b22 0x14ce3b787650e52 0x1c2c374813f0d89 0x11bc238843307ea)) (q (w 0xdec1eb413f825e 0x1054505c2cd0ca3 0x4fc2994a759066 0x1de41b7886d112e) (w 0x29e61ce83d68a67 0x29ca53dc13d0d89 0x2c41ee4a73826e 0x29aa53fc2cd14fb))) (q (q (w 0xfd4374886d112e 0x2d2535c7791212 0x29ac52e40b585da 0x106401f835e94d7) (w 0x128c00c88510b26 0x1d0432c847b079a 0x225c23583670c06 0x22ec4b886390c42)) (q (w 0xe1c4548a1110da 0x1dcc16b835706fa 0x2a0627b877490a3 0x1dcc4de8a83862e) (w 0x2a1e0588124950b 0x10bc3b2876f1509 0x2a1a542c3e7085a 0x184532841b01be)))))) (q (q (q (q (q (w 0x1434417831706b6 0x169c09f8a85095e 0x135c31c8621112e 0xf842188a1110da) (w 0x19d41fa86e908ca 0x1d943b783f10bf6 0x1de4484842d085e 0x79c29f413f94d6)) (q (w 0x29cc23846758aca 0xdbc4368897150b 0xe4c2924a87827e 0x19d42af4a898a92) (w 0xf2420888328ceb 0x11e416c8a809517 0x1dbc30186590ee6 0x2a2c16782d70eca))) (q (q (w 0x22a443688bb0c42 0x2a1c3b5842d085e 0x4fe09f853314d6 0x149a16cc0b707b9) (w 0xd62299c1d30a96 0x1682543c33f067a 0xd741ac80430026 0xf34047838e951b)) (q (w 0xe245464a8f8792 0x17ec16783c9079a 0x191622086430c8a 0x189a548c0f30249) (w 0xf34047838f151a 0xdac167838f8792 0x4bc0308a90859f 0xbcc15b4a918142)))) (q (q (q (w 0x2a3c1bd8625018e 0x1ddc3b2876f0792 0x109c0298a768c4b 0x15e42af4a8f8252) (w 0x13dc3b94a938a1a 0x2a5e14e89b6952b 0xc6c4ed887b0329 0x2a5c23c89490996)) (q (w 0x1dbc54a877509c6 0x2844465866d0e52 0x180c2e884af0cb2 0x10dc54984b50bf6) (w 0x20fc3b2876f0876 0x11c426b85a71152 0x21ee1b7886d112e 0x1d943b781350c89))) (q (q (w 0xa0c1a846458e52 0x2a4428883ca9527 0xcf4385835b0992 0x26d4322843d0686) (w 0x22a445d876d053a 0x11c43108a110cda 0x19161b7886d112e 0x11062fd86430881)) (q (w 0x190e3b2876f026a 0x2a5e1e5837b0a49 0xd6c2648a9108e6 0x10f41a1833d0e16) (w 0xa744da852d0c86 0x1dd43228777059e 0x1ca43b2877309ee 0x284433688a91176))))) (q (q (q (q (w 0x21b444b84710c42 0x1dac484887b06de 0x190e09f876d0ef2 0x187c1e48511071d) (w 0x190c24b82d71092 0x4fc3bc87290eca 0x22ec1b789090ed6 0x21b431088a9107e)) (q (w 0x5fc51584268c87 0x86c4928217124a 0x284548835b0622 0x1c2c1e5867f136a) (w 0x190c21c83a30756 0x22ec310889708e2 0x24241b788a910da 0x4fc3b687790ed6))) (q (q (w 0x2541c646438856 0x290a322c5190a2e 0x108c19783251082 0x240243dc7710ece) (w 0xc8207bc42701ee 0x24961ae83590086 0x10ac1cb80f30849 0x2a12548c43f0e16)) (q (w 0x21b444b864306de 0x275605f89d4950b 0xb2c48082e51349 0x1dc43b38325065e) (w 0xc4405a80f69533 0x1d943b78773137a 0xfd437483ed0782 0x1c2c21d842b07c2)))) (q (q (q (w 0xdec43d40b5887e 0x1dd44ed81df0a36 0x2d425784750ac2 0x8f441f86210c8a) (w 0x1d0431188a910da 0x1dbc21d852f0c06 0x10ac3b687290eca 0x1ba41f683f10782)) (q (w 0x417040b587ea 0x182c3098321124a 0xfc42de85fb137a 0x3da000c46507da) (w 0x2a1c38582cd134a 0x2a640008339087a 0x1dbc3b887670986 0xfd437483c10eca))) (q (q (w 0x1db41f08773148e 0xbb451540018856 0xc4421380b107ba 0x10ac3b2876f137a) (w 0x1ba41f683e10782 0x1dcc436862107ea 0x276c0e0819481ef 0x17fc020851b0b9e)) (q (w 0x13341bd85590c16 0x2704286835b14ae 0x3dc19c8343067a 0x1dbc3b380010eea) (w 0xfc41e083550e52 0x19b4454823d08ca 0x169c43686211422 0x190c3bc8a8509ae))))))))) (q (q (q (q (q (q (q (q (w 0x609f876d0856 0x3de286834310d1 0x1dbc2618195895e 0x1322170c7790eca) (w 0x19121a1c343067a 0x180c3a0862314b6 0xb843ba84750686 0x8f433685a70002)) (q (w 0x2d44548a1109ae 0xf0439487650ede 0xfb41f8813f0c86 0x63bc8a8508ca) (w 0x1dda05ac3971489 0x2a141f080b50002 0x4fc3b6842b0c86 0x4fe2d186688003))) (q (q (w 0x11b2170c2e507ad 0x17fe2bf85cf910a 0x24c2000c00114d5 0x5fc10c46438a5e) (w 0x240243dc9010cd3 0xc441ad48858046 0x160c12d49bd80c2 0x1acc2364a458a52)) (q (w 0x291e1b788528d67 0x28e62aa86b11471 0x76a52bc2ed07b9 0x97c12e8a6b83da) (w 0x2a660dd8204950b 0x152e2a581d50a4d 0x68c54dc0f504b9 0x14ec29c8a4a953b)))) (q (q (q (w 0x2a7e2c0857f0a73 0xf22550c2d70791 0x138c3ba4aa386f6 0x2a9e273850c954b) (w 0x296a554c37b0a35 0xcd42134a5b8c06 0x2ab60eb82129557 0xa7a557c27f06a1)) (q (w 0x1a4a558c9b5128a 0x2ad629f8ab38b46 0x492475c89711d5 0x11bc030843f119a) (w 0x226444b80a106ba 0xb5c26b886d14a6 0x15e425b850c919b 0x109423b837b0a2e))) (q (q (w 0x3cc2df8667119a 0x1c2c3a086030272 0xf9421f843b0dd2 0x11c423783e907c6) (w 0x21b411e85a7112e 0x1dbc1b788a909ae 0x130c00085570eca 0x24022dfc7770ef6)) (q (w 0xd6c0308125015a 0x3cc2138311065e 0x4d409b870b0dd2 0xdbc26b8899025e) (w 0x21b22dfc5bf0ccf 0xb2a466c36f11d6 0x2402222c449088a 0x4a4093802300ca))))) (q (q (q (q (w 0x1c2c36280f30893 0x2334475c12f026a 0x65a2dfc5bf0856 0x295a2e8c5bb0ba2) (w 0xb9c42548cd8176 0x212e19789cf1202 0x3cc2128427064a 0x11c421f83e10e16)) (q (w 0xdbc436889708de 0x199c3bd83550ee2 0x294e42b846e939f 0x273c2158ab786de) (w 0x28ba55cc5bf0ed6 0x1dac0938129140e 0x28b45154abb825e 0x29741f08abb083e))) (q (q (w 0x1dac4e7842b1572 0x18443a045bf8b7e 0xb5c19e89cf924a 0xe9c1b785e307ca) (w 0x2aee17383dc9573 0x109421389a31095 0x72428d484b8ee2 0x10c309852d0b32)) (q (w 0x20cc1ae8925130a 0xf741bd82cd05ce 0x2ec516843d0ec6 0x3cc008870b01fe) (w 0x2ae43b5884b1456 0xdbc237847107c2 0x21b411e8899112e 0x13dc3b988a909ae)))) (q (q (q (w 0x1ca43b2876f0ee2 0x130c3b6877706aa 0x7263b686670002 0x1c2c333c135156d) (w 0x724425c42b0896 0x12da0e4c76d0b7e 0x10dc21d85bf944a 0x1434237847105fa)) (q (w 0x135c43685a7112e 0x49c09d86c49347 0x138c4d14a2581e6 0x1d943b7849706de) (w 0x1dec3ba80010aae 0x2ae62bc84c89347 0x2a3e079813b151d 0xdec1888ab90a2d))) (q (q (w 0x1c2c0798425084e 0x19b444b8a1f087e 0x22a4508886d047a 0x1db44d1877308ea) (w 0x11ba4d1c77b0eea 0x215621f826d10aa 0x268e0e489a30eed 0x109c09480531109)) (q (w 0x4bc4fe80f3144a 0x250a442c76d1346 0x1094213837b0622 0x268e54786c49287) (w 0x3342b84a258eda 0xf041f486b50dd2 0x10f43a085c114b2 0x4a40968a250e16)))))) (q (q (q (q (q (w 0x20cc1ad82f500c2 0x1dbc21284270622 0xe9c1f084970eca 0x7ac0ee46b58eda) (w 0x5fc512c219042e 0xbf44534a598172 0x9a42c684e10a1a 0x1d840e2824b04c2)) (q (w 0x1d8c385843d14b2 0x37c07f8a2b01e6 0x11bc23883a70d6a 0x228444c85a7112e) (w 0x1dbc50884d710da 0x1db43bb87290eca 0xb5c3b542698002 0x5ac01684a307ba))) (q (q (w 0x7143b080b90432 0x251428c46b58376 0xf843b186b50496 0x11c406f80ff1456) (w 0x228433688971286 0x28444368971047a 0x9a43b984751152 0x1db43ba877706de)) (q (w 0x109c4de812884d3 0x1ad407989fc8d6b 0x4bc26b889906de 0x7243b6888504d2) (w 0x225c27189e284d3 0x1dd4508886d1196 0x212c3bd842b06de 0x7263b681c904d2)))) (q (q (q (w 0xb2a134c4490d89 0x11aa35ac3fd07f2 0x1d8a425c43707c6 0x100c1654885838a) (w 0x27844534945880a 0x1ca43b2876f13ca 0x27861cd8422937b 0xd424f1c1f306a1)) (q (w 0x15b42ba854f046e 0xf9437480f7095a 0x11bc23883a707d2 0x29662bb87650ede) (w 0x16fa55cc267053d 0x286255ec50d05fa 0x15ba50cc4ad0ace 0x181a55fc54f045a))) (q (q (w 0x9ec2c543a38746 0x224c3b04ac18a9e 0x224e11b82310dd2 0xd420edc1db04b1) (w 0x13dc24048939126 0x2b1618889e09587 0x145a563c5090b01 0x9a2564c8a9047a)) (q (w 0x18fc53d841701be 0x297c1f486e910da 0x1dec2188777070a 0x29cc52942698392) (w 0x9a43b58acb86de 0x9a60e4877b0862 0x2b3627682850b19 0x2a4e2c589ad1525))))) (q (q (q (q (w 0x15d455f823106a1 0x1384276850d095a 0x2b461188574959f 0x14b45494ad38976) (w 0x181c546808d0a36 0xf241e7846507ca 0x1d943b7838505ae 0x10b4217842b0e52)) (q (w 0x146256ac4330e16 0xa7c4ed81e1127a 0x86c11b86e9026e 0x1d8430184ad0aea) (w 0x138456789e50a1a 0x24f639487650ede 0x104c2e681970499 0x20bc41986730632))) (q (q (w 0x12b407b850d05a2 0x1dbc14f821b0aea 0xdbc216842f0eca 0x8dc01a80dc81ef) (w 0x4dc37486c50162 0x1d8c13080f7025e 0xdbc49e85d30b1a 0x2a4c296854f06a2)) (q (w 0x1c2c5668ad50ed6 0x10ac217842d0866 0x9a400085770986 0x1884426867b0bde) (w 0x8f444d886d0c62 0x72450888a11152 0xd627b87730eee 0xc4c303836f1519)))) (q (q (q (w 0xf3c1f283e30116 0xb5c52f8417082a 0x1ca43b2876f070a 0x21b431f86310c42) (w 0x11ba045c7770392 0x1dac1b7864914e6 0x1dcc42680350116 0x29c3b0403589ee)) (q (w 0x22e11882370dd2 0x165207bc12f1241 0x25241b784e30a22 0x72421889a7062e) (w 0x65e25687750eee 0x1a942b6852d1261 0x10c43ba8001109a 0xd43bd81970392))) (q (q (w 0xa0c1428350832f 0x10cc385858d04d3 0xbd453045118856 0x14444d38a5d070a) (w 0xdbc419850d09c2 0x1ca43b284970976 0x12b40cb83170002 0x18fc310884d0cf6)) (q (w 0x72401a877510da 0xe2c2d045958eee 0x181c3b182470326 0x1dbc217842d0ba6) (w 0x138426787290eca 0x19444d342478992 0xb6c168876b048e 0x11d424e82cd05ae))))))) (q (q (q (q (q (q (w 0x8f433685950ee6 0x22a4508863f12e2 0x1dd418b877710da 0x12b40cb81c9006a) (w 0x143417b85be8b2b 0x1dbc270836f1066 0x173624b85570eca 0xb3428881850955)) (q (w 0x10bc2ba85cd1066 0x29c43744511885a 0x90c0e287610466 0x15d4296821b0a32) (w 0x13842e987630ada 0x1dcc23a84c9099e 0x188411e866d0a22 0x22a450885ef0cf6))) (q (q (w 0x120c3bb884d10da 0xd43ba83170ece 0x165400081970392 0xe1453a876a832f) (w 0x21b44d386210c7e 0xd43ba83170eee 0x27c201ac1970392 0x9a42c541978702)) (q (w 0x90e21584330e16 0x10ac2198acd0e15 0x11b444f84188a23 0xdbc51384708b2b) (w 0xf2c20d80a101be 0xd41f0876b070a 0x18fc318884d0c92 0x17363bb81c910da)))) (q (q (q (w 0xdbc2e9c13708e1 0x173420086e90ce7 0xd41f0884d0c92 0x17360e48a830002) (w 0x2a82490c43114b9 0x1924339493d870a 0x1dac20086e9109a 0x1dcc4368631127a)) (q (w 0x1ddc0e483e10b9a 0x24f201ac0350002 0x28cc29341c9920a 0x75c0ce82588b9b) (w 0x24164628a088ce7 0x88e3b887670446 0xcb61b784e30659 0x27c6476889d14e9))) (q (q (w 0x27f2513c4e10b11 0xd1c21149fd84d2 0x111c5044347869a 0x297e44b86709467) (w 0x29861cb83470d69 0x1a1409a889708e1 0x9a41b78a190e16 0x174a342c3e10976)) (q (w 0x174e11986e907d2 0x248250cc1d704b5 0xbcc428492187c2 0x1dbc26180c709ee) (w 0xd428787290eca 0x31e1f0835706f6 0x1db41f08a9114b9 0x29321abc0351242))))) (q (q (q (q (w 0x2a8c292485186de 0x29363b9847f05ae 0xe3a53ac67b10a1 0x29743108631086e) (w 0x2a0e1b782d710da 0xf8428787290eca 0xd427b87731242 0x16fa548c3570ed6)) (q (w 0x2974425843b059e 0x19241b788511506 0x18c4310884d0cf6 0x2a443ba82cf90da) (w 0x1dec49083570ed6 0x155c39487650ede 0xf8400080350a1e 0x1c2c09989b886af))) (q (q (w 0x1ba4504842b089e 0x1d9c35a840109d6 0xd5c00083e10ee2 0x198c24e45bf806a) (w 0x2a0e1d683989243 0x31c31086311515 0x1dcc16b83e110da 0x31e2df876b09ee)) (q (w 0xe3c30b82b51249 0x28c47688bd151a 0x13be23584ef0c92 0x162c27681f31125) (w 0xb5c277842b1412 0x1ba42b784f70ee6 0x88c202830b06de 0x16fc3b580c70eda)))) (q (q (q (w 0x143c39487650986 0xd5c000854307c2 0x90c52e40c7806a 0x42a183e10976) (w 0x21a111c03506ae 0x29b4215858b01ee 0xf84111856f0436 0xd41ab80010a86)) (q (w 0x140c043c84d0bde 0xd543b887670d6a 0x13ca07bc0c70002 0x29b41ca824302ba) (w 0xd5c0008543010e 0x1dac52680c7006a 0x1d9c436863101ee 0xd5c000854307c2))) (q (q (w 0x28ca043c0c7006a 0x97207bc6b514c2 0x26fc1e5422381fe 0x17bc2ec88bd040a) (w 0x1ba43b08137053e 0xd4411b808b0462 0x1a142b7821b03e6 0x28242c582610362)) (q (w 0x150c1f08a6d0856 0x21c3b680f70ed6 0x1dc4000803506ae 0xdec34e408b8ece) (w 0x1dcc23f82d70a4a 0x1db407b876b0116 0xd5c2a180c7010e 0xd43b8876707c2)))))) (q (q (q (q (q (w 0x214454040878002 0x22e256884d0cf6 0x31e3b584311595 0x90e1a8823514dd) (w 0x11ba063c0c70ef5 0x14b42bf836f0536 0xf8c189860286af 0xdec1e4841507ca)) (q (w 0x130c23d85250cb2 0x17f21cac4730a1e 0xdac1b3803f002a 0x1cac1af837d070e) (w 0x10c418b89a70b86 0xb5c436863f0c42 0x1dd41ab8394807f 0xb5c24e84a1007e))) (q (q (w 0x1a94318863f12e2 0x21b445487730c92 0x1dbc256808b109a 0x10c401a87290eca) (w 0x105c0ec89ba807f 0x8d422480df01e2 0x4d437486c50e16 0x11bc2e983e9025e)) (q (w 0xd42b9836f14ba 0x213432480870002 0x292a045c86d0c7e 0x297442583e504e2) (w 0x1ca43b2876f06de 0x14b42bd857f0c92 0x2134352803f0116 0xfe3bd80c70862)))) (q (q (q (w 0x11ba045c2d71529 0xfc3b6836f11d6 0x17ea063c84d0c92 0x2494312861307ca) (w 0x1d943b784c30116 0x9c42d1408b8a1e 0x125c23f89bc86af 0x138c1678abd08ce)) (q (w 0x1d9c1b7808b0eea 0x155c39487650ede 0x1a9433d85ef0a1e 0x21b43188621109a) (w 0x1dac3bd843b086e 0x4063842b016a 0x21c01a803f0eda 0x1c2c07c8128807f))) (q (q (w 0x289a045c12f026a 0x19ec237850d13fa 0xa0422940c78c92 0xb3e2a18a090b12) (w 0x26b41b7884d018d 0x21c2a1856d095a 0xdf6000803f006a 0x278a1c3c1f3155d)) (q (w 0x10ac504858b0362 0x150c4d6857106fa 0x401a8087007e 0xd61cc85248003) (w 0x4a201fc1d71475 0x1c2c043c0730276 0x1c2a1bec0df01ca 0x4dc43c439581e2))))) (q (q (q (q (w 0x105c05086188893 0x4bc318863f0796 0xe1443c886d09df 0xa6c4e345bf8ed6) (w 0xfee00083fa8537 0xf8420084490dd1 0x2592224c3e10b7e 0x15ec26585350092)) (q (w 0xdcc1b889490093 0x13f43b9847509c6 0x1924352866d08d6 0x1dbc224884d1422) (w 0xf8400087690eca 0x1dec1fd87750eee 0x100451186e88893 0x13bc4dc45bf87c2))) (q (q (w 0x17ee1c284ef90da 0xf843bb85bf0ed6 0x196619189e08c4b 0x101420188c50596) (w 0x1ba41f08a228807 0x18943b685bf0806 0x43b487710ece 0x29cc4dc44038892)) (q (w 0x14d429b88a6880b 0x15ec4f2850d0676 0x1dcc23a84e31292 0x1a9427c84fd0eea) (w 0x1d943b7884d0cf6 0x1ddc00087690e52 0x2a92224c77b095a 0x2134352857b09f2)))) (q (q (q (w 0x14b43bd80010ed2 0x2612224c4490ada 0x1d8229ac2c10a9a 0x142c23745bf82da) (w 0x10141fb81370c4b 0x145c1c085bd0c6a 0x261425883390a5a 0xb34171849d0596)) (q (w 0x1dcc23a853514f2 0x8f427c84fd0eea 0x2134454864912e2 0x1d943b787710ece) (w 0x103c2ab80010ed2 0x100c22483c10eee 0x1bc03489008893 0x12b416e849c80d3))) (q (q (w 0x14b4048856d0b26 0x1a1623a85170a3a 0x145c28e81e30a81 0xc5434287408e57) (w 0x13e427e87750ee6 0x8f420a8417008e 0xf941f1863f12e2 0x1dbc2fd886d1152)) (q (w 0x43b487290eca 0x4a2023c777070a 0x1d8a18ac12f12c2 0x1d840e28135072a) (w 0xc5429685710ba6 0x1daa18ac5170a3a 0x11e2018449008e 0xb2a1cac00112b1)))))))) (q (q (q (q (q (q (q (w 0xb1432c444994a2 0xf40e385a08bf7 0x28bc307851d0ec2 0xf7416f837b016e) (w 0xb3417a801b07ae 0x1ca43b2849d093e 0x14b453341c78ed6 0x1ba40e384ad0ada)) (q (w 0x1dac237846b026e 0x252427180488c1f 0x1a9400087650ede 0x1dd4508866d109a) (w 0xd8c1958a2e8093 0x127416683dd00d2 0x25c43b580010ed2 0x253c21146599152))) (q (q (w 0xc4428b837b07ae 0x14142b684c90a5a 0x1243bd8659095a 0xd941b883730d8a) (w 0x25c411e866d0c1e 0x21344548a110c92 0x1dac27c877508ea 0x43b487710ece)) (q (w 0x31a307c7770eda 0xcec43240c78a12 0x279429680490ada 0x11d44a484e30af6) (w 0x1dcc42686a50cf6 0x25841b140498eea 0x196616680010ed2 0x1d82063c84d018d)))) (q (q (q (w 0x14640dd8213037e 0x31c29685690a2e 0x132416584e5097a 0x5ac32c83110646) (w 0x12b424e849f05a6 0x1da43b787710ece 0x8f44b884750002 0x1ddc508866d1152)) (q (w 0x21343248624818f 0x112c24e870b026a 0x25c41e089e10cb2 0x27f434c46259152) (w 0xf0c2c989b90326 0x644394876505ba 0x6fc2e9876085bb 0x1d0416e849d0a0a))) (q (q (w 0xc3c27282f30316 0xd8426484cf0596 0x6ec31283110646 0x145c28c837f0712) (w 0x31c2b685750a5a 0x1d9c024877b0a6a 0x11d43b2876f0ee2 0x8f44b8884d0c92)) (q (w 0x1dd4508866d1152 0x1db43b9860f09f2 0x1263bb80010ed2 0x1d844b0808b1109) (w 0x15d429685d30a32 0xf0c24e84ad0ada 0xd94237846b062a 0x19244b8823d0092))))) (q (q (q (q (w 0x1dd423a884d1152 0xe543b9860f09f2 0x43b480470eda 0x15ca023c4030eee) (w 0x1b12024c52d0436 0x11b2045c8c506ee 0x182c16f40c78d36 0x14c424f85bd0036)) (q (w 0x19fc257837306e2 0x43b2876f0c3e 0x6fe45489710ee6 0x11aa16ec37b07bd) (w 0x14c452d41bf837e 0x19fc1b98371062b 0xd8639487650ede 0x6fa1bbc90908d6))) (q (q (w 0x182a0dfc84d0c92 0x12bc0e344038b7a 0x8f44b887730002 0xfd437483e11152) (w 0x19241bb83c1037e 0xe543b98475109a 0x11c3bc83fb0eea 0xb0422940478eee)) (q (w 0x71e2858564837f 0x4b20e6c1df0399 0x1a4429e437780fa 0xa6c23645318c06) (w 0xa6e3bd83fb10ae 0x162403481b30105 0x261412189fd061a 0x10042b8856d135a)))) (q (q (q (w 0xd9437484fd0d8a 0x11b4235812f026e 0x43b4877110ae 0x11c3bc829b0a86) (w 0xc361a289748487 0xc8c20e89951411 0xb3434e45738a86 0x13bc3b6857306c6)) (q (w 0x11fc292837b00d2 0x11ac1b286c5072a 0xfec121876b10ae 0x1d9c3bc829b0a86) (w 0x90e02380010ed2 0xa6e1b88373114d 0x4aa277c32b1201 0x2a5a2e9c12f0142))) (q (q (w 0x19fc436852d0c62 0x11b436280730ba6 0x1dac27c847f10ae 0x1d9c1218395080a) (w 0x90e02380010ed2 0xea4202cab30a79 0x14c22e9c57b03d2 0x1492298c1e90752)) (q (w 0x15ea2a2c3930a8a 0x174a298c5810a62 0x138c42689c70d4a 0x1dbc3bd83fb0eea) (w 0x90c023850f0e52 0x15cc20a876c8ba7 0x1b1403483630622 0x43b4886d0c7e)))))) (q (q (q (q (q (w 0xc0c184852506f6 0xfec1ca898508fe 0x1de42e985430ada 0xf8402387710ece) (w 0xba453e43098486 0x155c48483f50dd2 0xba6000876907c2 0x19ec286837113b9)) (q (w 0xfec3ba84e3109a 0x1ca43b2876f0ef6 0xba43b984af07e2 0xb7a2b9c3090486) (w 0x131430f849f0036 0x182c531837b082a 0x1dbc28684e50b7a 0x19ec3b984af0eca))) (q (q (w 0x25c4436863f109a 0x4b2262c0011152 0x37c188836307aa 0xdec20b841500d2) (w 0x13141b286c514c6 0xfb41fd877507ce 0x1ba4436863f07e2 0xf842ab890907ea)) (q (w 0x1a617480010ed2 0x1d9c416894f0169 0x1a43b642e98ee2 0x155c484857305d2) (w 0x1da412183e10612 0x1592023c0470002 0x175c0e54069909e 0xba630186908487)))) (q (q (q (w 0x11c2184c1bb0a4d 0x133a262c50d08ae 0x268c38545738326 0x10c43b6842b087e) (w 0xe722e9c77b008e 0x6c24e45d7875a 0x13241238505093e 0x11d41b0872b0822)) (q (w 0x21b431f87730aee 0x25c4508891d0cda 0xdcc30186911152 0x10bc21687650ede) (w 0xfec3ba460b808e 0x213432484710c16 0x1db43bb83950ba6 0x91c05e85be8c17))) (q (q (w 0x145c1bd841107b2 0x12b417e856d0a5a 0x187c24e84a30ef2 0x11d41f085d3008e) (w 0x2474336886d0c7e 0x1dcc45489711422 0x12bc328872a848f 0x1a4416f801b093e)) (q (w 0xbd43a086030b82 0x1d943b78247059a 0x10b421785d30aee 0xf84000876b008e) (w 0x25c4508891d08ea 0x1dd427e87731152 0x43b4860b07f6 0x1b12123c76d0eee))))) (q (q (q (q (w 0x21b431f841b06fa 0x1a321bec0010ed2 0x8dc2ba45bf8c62 0x19ec52c45c18976) (w 0x130c288884d0c92 0x1caa288c0470ba6 0x1dd423a8a11123a 0x1a441ca87730a22)) (q (w 0xf9c48483e50c06 0xe1430583e108ca 0x10bc21682470782 0x11c3b2876f0eda) (w 0x91e3bb85d30aee 0x144618885090991 0x11d4215837b0846 0xeac174872a8c17))) (q (q (w 0xd841b9860b0a2e 0x19b448e84710686 0x11d44268a110c92 0x1d943b784f90eea) (w 0x91c2e98577008e 0xe543b980010ed2 0xef452143618eee 0x187c4c287788c17)) (q (w 0xd8c29682cd05c6 0x182c1bd84210a2e 0x183e00087690ee2 0x13241e185070939) (w 0x278434883110e56 0xf9c1f285350c06 0x1dbc3b8876b1212 0x11d41f085770eca)))) (q (q (q (w 0x26321e1c7730eee 0x14b42c585870696 0x182c307837b0a2e 0xd0c4a1807d0786) (w 0x22a4336891d12e2 0x13e43ba84751422 0x1dcc1b083e1074e 0x1da43bb8247072a)) (q (w 0x174c023842b0002 0x150c33f8778848f 0x89c2d1434b8a5a 0x13842c3852d0ac2) (w 0x213441f867b0a1a 0x10ac39484af1152 0x1dcc30384650ba6 0x10b43b7876507e2))) (q (q (w 0x92a1b0c047085e 0x28441be88a10826 0x9843b1837b0376 0x162c4d785250a4e) (w 0x11c2e982470856 0x1de21bec76708fe 0x174c2a1834b06c2 0x13e427e837d048e)) (q (w 0xd863b680010ed2 0x225c41f81c708e1 0x27420e3c86d1152 0xca4480437d945e) (w 0x11fc544840d05c6 0x218c191884106fa 0xe5c07b8423077a 0x10ac3b88767016a))))))) (q (q (q (q (w 0xd842e98247008e 0xa1a05ac0010ed2 0x9a411a83870362 0x26b42b886e90b16) (w 0x24241f485431412 0x1d8a134c76b07c2 0x22ac06f825301b2 0x9840d881bb09e6)) (q (w 0x1da42c3858b0a4e 0xfec23f834b0002 0xd8405a839504d2 0x10ac3b385d3048e) (w 0xe141e540b5808e 0x9a64208a7c848f 0x1ae2194c3850791 0x1ba44ec8087015a))) (q (q (w 0x11c219870b026e 0x1b140008769016a 0x11c2158a8f0eda 0x1b1405a81350e16) (w 0x11e43a825a8003 0x2d620a88f1079d 0x15c2171c2e31059 0x1884338434b8a9e)) (q (w 0xdf621f890a86c3 0x4aa1cac43f0bfd 0x7fc0e543c3815e 0x11dc28b85190706) (w 0x168c2cd865b0baa 0x9d413684b51496 0x15ec2b1855f1092 0x2434297857f0c86)))) (w 0x20fc32588cb0c92 0x1ff8c9a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712446),(1,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(7,9664807046),(26,9003105606939157643476),(28,109413823348873),(31,73450729886136926427529384),(35,7158183480143924772998),(36,1121523865060548665),(52,4464580491881910616120),(62,1695887),(66,62870083174197565844455560),(67,113809990828177),(69,626466576804567736772789289134),(75,130869245464505973024653331),(90,232760536037201907819716591638),(99,1697908742739918880),(108,3468267142023601340442),(123,626472924476817990714052501698),(139,14832607381),(159,198468560125986),(161,9262120995),(166,106663836205190),(167,106664104640646),(168,102266998014131),(169,15234842758),(170,220458792681506),(171,106663970422918),(172,106664238858374),(173,106664775729286),(180,107214464712872),(183,161631833481222),(184,161635054706694),(192,1035923583082487942),(193,1035927981128999046),(202,500916249595990120877827675837286534676546),(203,2332724719933924086383570313297926),(210,1053944579064430763),(211,1053937981860438154),(212,1053944578930204810),(223,995415378108162204),(227,4464535452585357148192),(228,284757342343890301735884415038),(229,11289668611578937106450),(230,4206308040108220506130),(231,34458075469069042502090770),(236,102266796671155),(237,8929070911221921120426),(238,133053390684339),(247,116560246309013),(251,197367639392326),(255,480499473734255568198226914068165044748317),(273,120409141239978),(285,136351858475160),(286,3449203),(289,14757656497436332810258),(291,103367400751576146292432918),(295,3468267141473241481242),(308,8412683683694915371161),(330,118209178165311),(333,3689727161645259980834),(347,14794739153262386675778),(359,626472924476854018960980017339),(364,972895730301067417),(366,118210788769875),(367,12027664488512367419398),(368,1040450275608510665),(369,8966104026902922125513),(372,13761721485134651785282),(375,977398780709625990),(376,1035941177416278150),(387,118211527385238),(388,134156727894067),(390,8412710712439840768194),(394,299616854830487293131156373538),(398,12175256455500821782538),(399,12175328513094859710474),(400,12175328519691929477130),(404,103367400751576146292432966),(406,37782879934614980021387343),(408,1053962173398221003),(409,981897982156300426),(410,1053955576194228362),(411,1053962173398212746),(417,1630361895557636173),(419,130306826453197),(421,1139547609419415733),(424,98967724851368),(425,4787213233618450788608549353701516),(427,1842040973782655010),(432,2974031),(442,114912858316974),(443,13892796566),(446,37782916783063830483959837),(451,9334903784443359903912),(454,12470404365078758055954),(455,31243321877580584061201579937868077580969868541986),(458,37783211930969009836785693),(460,119861130461395),(461,133055269994707),(462,133055538430163),(463,133055538446547),(465,123314123368387317909225538),(478,990912328639307915),(481,100616052613262),(513,12064621030353373036610),(514,36272091640017462015459362),(544,2515266406971510306941989988876316),(546,8412710713539151020189),(548,626472924144776597936163848386),(554,138553297944732),(555,3023201),(572,194621209362531),(573,194621209395299),(576,16242229475),(577,133056612294850),(601,2454431560583631633390943951290402),(603,1621361843598311496),(607,136355080093896),(608,128108541313192),(610,3984965145965462421536),(616,486445940669546558),(619,28454928446),(620,3468402267056396288026),(622,8670992152169519997106),(628,423388948413939774),(631,986402131472138374),(632,138554371817644),(633,130307833036972),(634,138554371571884),(648,1630414672719790161),(664,517249969341432039186687935647780430217282),(665,1139544311555612853),(666,9335174024063388156117),(668,309521584144417471845148147746),(670,13724918087124272185396),(671,13724936101522781667380),(672,13724936103172250435636),(674,1121529913046393045),(677,1139544311555645621),(680,76473708765686722736128212),(681,1135041812513849524),(682,1135043461982617780),(697,13355924648406880313355),(712,28991799358),(713,14351864145614343323654),(714,28413151371729297731747866),(715,14499438098204019736582),(716,14647012050793696149510),(717,213311967100962),(718,963869287847886934),(719,14942159955973048975366),(720,15089733908562725388294),(721,224856839192610),(722,15532437764030356406310),(723,3481969),(724,3547451),(725,309517352055422027111600873532),(728,216060746170402),(729,3547417),(732,3547421),(733,218259769425954),(734,14499591248083033849922),(735,3039575),(736,1121523315305160857),(737,826976288808761382545797021775),(738,96218006110347),(739,3186983),(741,74961333870937287085834423),(742,75264598406563314047271062),(743,1715923141249400864),(744,3911160132179350274058),(746,3186995),(747,133055538471123),(748,3383607),(750,932333644021956751),(751,3547447),(752,3383611),(753,1504258906229694538),(756,14020088512500852293692),(758,9262121027),(764,3547457),(765,8929215044004330725581),(766,2028448957264014187361744988487686),(768,3318091),(769,14942313105852063088706),(770,9262121061),(771,15052993570294320398402),(772,126453099315302),(774,133050169081970),(776,3187019),(778,85771169087516),(780,10738647067),(784,3514703),(785,3187027),(788,1049465172316979367),(790,120408201453631),(792,3514711),(795,3247018814125625311254),(796,3416411),(799,3514715),(801,14020088512500852416604),(802,916177787583101432530488442964),(803,136348703965304),(809,133602676686911),(811,128652122570858),(814,10738647179),(816,101167352135815),(817,3481959),(819,423388947809812509),(820,1040432131183132807),(821,3383659),(822,3416427),(823,264948790558054204299589271594),(825,8966176069101918019757),(826,931043344219167655751412547668),(828,15705358563),(830,117658549952598),(832,986403780672577675),(833,134156726853715),(835,3121523),(836,34760417784597621097512998),(837,522445456811585490659121012762),(842,15235301551),(848,136355885326525),(849,571994192429384540482069487754),(851,1562800753918738464),(852,3468267142023601274906),(855,76171477315282266889027794),(856,1135043461982617785),(857,28413151358217949630693398),(858,9187505488733838868674),(859,12359741918334014865482),(861,102266997989527),(865,37783396497499936804028478),(870,1035923583082487945),(883,83572145831960),(900,824256598411174023),(905,8412589094907325808808),(917,921139219441970303187357958226),(919,100064820248630),(921,102263843504186),(922,4464575988282283245624),(923,11806195462790361382941),(924,247614909555980318217855205410),(926,113258959781966),(928,14315123807345938333762),(930,119856029548634),(932,1135011022027186332),(933,7822338331541016494214),(935,8633918497494601515146),(937,21542715454),(939,11437260579116744384534),(941,12654889816365401161742),(943,1135006073687965820),(990,133605831188693),(1035,1139547611231617208),(1046,1094495120471548102),(1047,1639378441399517260),(1048,1504246261309063238),(1049,183623744045126),(1050,196819561537603),(1051,196819561537571),(1052,3383655),(1053,1117019161626460249),(1054,1035911485299957849),(1055,3449209),(1056,8412692696941886718105),(1057,12215238719),(1058,1544786355409322016),(1059,36573806496004065898790937),(1060,1693419988130259032),(1062,27716730942),(1064,1657393389530579023),(1065,3246987288378746650656),(1066,37782916783059432370339869),(1068,423386748853665824),(1069,3088743),(1070,1914086473058533414),(1071,4464634540025644253246),(1072,101167352135833),(1075,1103484725191131290),(1076,307042076882518956593744773186),(1077,1094478076094898346),(1078,28723363902),(1079,3468267139824309649430),(1080,12483739711),(1081,12483674175),(1082,106664641511558),(1083,118209782169742),(1084,562999987106463776),(1085,8523220018653834690698),(1086,37783396456964789767815206),(1087,2028466291749516060052333485178886),(1088,139104596893867),(1089,284754923200821343185275166746),(1091,3394610785512663023642),(1092,720660613042978870),(1093,6457081086411386044494),(1094,117657006293078),(1095,963866537122381910),(1096,100065155792950),(1098,7933005263191407755400),(1099,3514721),(1100,3481935),(1101,3449143),(1102,3383643),(1103,2892123),(1104,3416379),(1105,138547727220860),(1106,837755852756664378),(1107,30226244885683271100694562),(1108,28186492990),(1110,119861130412127),(1111,133605831123122),(1112,963855541401804879),(1113,14765744323),(1114,18740564065547416412356630),(1115,11843088949288445984790),(1116,16980418780),(1117,3449175),(1118,3383639),(1119,2810191),(1120,1117010367546572857),(1121,1040432131183337622),(1122,9335079443522806939842),(1123,1117010367546597430),(1124,2892119),(1125,3416445),(1126,127008090284167),(1127,16980418748),(1128,133606032556210),(1129,842270997189091467),(1130,120409073827982),(1131,9597706318),(1132,968374535266058374),(1133,102814740168794),(1134,96217603424395),(1135,102816082477195),(1136,14430003350),(1137,100064820248639),(1138,842273196279382079),(1139,113811198787734),(1140,1139547611231699122),(1142,3383631),(1143,2892111),(1144,2842967),(1145,12654889823513367691290),(1146,2941271),(1147,138548934582331),(1148,1089973374874959933),(1149,138550143320125),(1150,1135035759427665981),(1151,1612355193964904486),(1152,11678072966),(1153,16309330130),(1154,626472924476854024459007885506),(1155,16711983288),(1156,136353804566617),(1158,3383667),(1159,86321998798998),(1160,118208037339289),(1161,1711436585058926652),(1162,102816753819802),(1163,12654889822963007832090),(1164,247607957310063223078268256262),(1165,13872496542212319518776),(1166,3416435),(1167,309517352055422027111063846938),(1168,1914087023150121030),(1169,136349642858551),(1170,6775141880085588885621298107613254),(1171,133054732320863),(1172,113261912252470),(1173,138552290541663),(1174,120960977617083),(1175,14631419999),(1176,1711436585663029340),(1177,1630371791766306890),(1178,94904920018759747295854618),(1179,1117005962520502327),(1180,10335928343),(1181,113810192121991),(1182,846785747288966696202599587919),(1183,14362984543),(1184,1693419987257720888),(1186,9187505488733100589209),(1187,136352528539703),(1189,13826023519),(1190,8154447284909110681770),(1192,3481963),(1193,94904919870141509616984090),(1194,14631157855),(1195,113258959781983),(1197,15975159623998677336106),(1198,14698438810),(1199,126457662455903),(1201,1693488158186602552),(1203,9298086821201158496334),(1204,1693481561116835896),(1205,103366643826845),(1206,91819556847751),(1207,1094495120404332698),(1208,3449191),(1209,118211594215559),(1210,8412710712439907877058),(1211,968389382498336903),(1212,100616455241779),(1213,1116994424494465176),(1214,851282596168302748),(1215,69521204589670402503540930),(1216,13872496542762007986201),(1217,833265998635532440),(1218,9187577553475574890696),(1219,1914089222441615402),(1220,69519986937908557633470598),(1221,8486326530506415587462),(1223,87971266175115),(1224,1094477526070509718),(1225,1094477526070542490),(1227,8043744272225300602907),(1228,124806851911818),(1229,1103503417425625244),(1230,128656685744223),(1231,13825851487),(1232,1094495120471548054),(1234,68916704736828746720551047),(1235,32342234076958386819817534),(1236,1094498968963555482),(1237,1121530462063894697),(1238,136905573990569),(1240,120410617782426),(1241,1094498968359362743),(1242,4464634535077439062072),(1243,37783396492988639521259576),(1244,423388948413792288),(1245,134156727500883),(1248,70730278001252019864174786),(1249,11806479191216153165853),(1250,120409141239986),(1252,12175256455500821782571),(1253,120960977158227),(1254,134702725243050),(1255,3724368744495445259213762556098501381221564482),(1257,289708195769706060924267692066),(1258,1040449725516931207),(1259,84122707042446),(1261,222108060123170),(1263,1099011914909311159),(1264,8929215044004330766538),(1266,202317388111945),(1267,120407261945998),(1268,120407060521102),(1269,693638465322098827),(1270,1508769654561849426),(1271,783711007826690187),(1272,1022603762376506637685833195594),(1273,1544801199554494520),(1274,299612622815301353684894941206),(1275,1612355193965133894),(1276,1396146674501828630),(1277,202317388120143),(1279,8966176068551893532811),(1280,12986931214640310984736),(1281,12987052815129656950809),(1282,423386748786556960),(1283,11678113931),(1284,1139547611231781084),(1285,118761684885575),(1286,59485042142221567771490253207658119174),(1287,3468267141473644052509),(1288,27918057534),(1289,4612109405175033364509),(1290,851283145587925083),(1291,100616992120970),(1292,1094478076094898330),(1293,25569247294),(1294,4612208495364099768382),(1295,1585318752055582752),(1296,1666466560019808338),(1297,423388948413792281),(1298,1089973376687325334),(1300,11678113927),(1301,120408201453702),(1302,118761685926023),(1304,69521167673662057521627225),(1306,1121496923670519958),(1307,62870046267194771252543623),(1308,623996742240588306150480822446),(1310,2332744531810993868252225357930575),(1311,87970997739655),(1312,120960977551547),(1314,76473524203656097062863002),(1315,396360202884530208),(1316,100616052523143),(1317,309517956739656724067249455138),(1319,1139544861848600780),(1321,423388947876921376),(1322,968389378673074311),(1323,1040450275608019079),(1326,423388948413931582),(1327,2974049),(1329,118761685926041),(1330,118761685459027),(1332,9335079443521531822237),(1333,133053592027315),(1336,1441185969646010393),(1338,1855551773134880847),(1339,95667243573386),(1341,11678261401),(1343,118761685459015),(1345,119861331804371),(1346,1089973926376063130),(1347,12322848430735546228806),(1348,1139544311555875029),(1350,67963555842068352477073370509482319890),(1356,11437787504121840328726),(1357,846779545692643467),(1358,1058449279075721355),(1359,7707625170971151912696707281289250),(1363,1657393389329055821),(1364,1666447868389384242),(1365,70730278001249820706291850),(1366,1094477526137757862),(1368,6490997537323797552339409334370336),(1369,205065629892642),(1370,37481017459632091190165538),(1371,423388947809812512),(1372,11806479191216354689056),(1373,972895730502123655),(1375,1139547610493149365),(1376,1139547609687875765),(1377,16242270435),(1378,8929215044004330766411),(1379,1711436584052203580),(1380,4280162592940142247998),(1384,1121523865061089449),(1385,1121523315305275561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577741,get4 s2577741 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577741 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1daa13ac0e5082d 0xa40a6438387d2 0x104e26e852a87f7 0x1b1a232c0710ec1) (w 0x299420b44778276 0x12d61b7878288ff 0x13763b080710d8d 0x1baa2e9c2290f25)) (q (w 0x68412f45ff8162 0x231c1fa85fe8c17 0x3bc39745ff8f26 0x187e0d1825e8c1f) (w 0x18961138271053d 0x19461318225053d 0x97a32cc0ff0851 0x1cba33fc25d03da))) (q (q (w 0x221a342c78b0016 0x1c34246998866 0xedc1d685248d0b 0x1a76140825c8d37) (w 0x23ca35cc1a104b9 0x1052425c329070a 0x24f2427c46d113e 0x24f23adc2d70eb6)) (q (w 0xf2242bc385122e 0x1cba431c41b11e2 0xb04205486581f6 0xba433a44098812) (w 0x102e3c5868485d3 0x12bc2b2885b0941 0x151c29346758452 0x15642bd454783aa)))) (q (q (q (w 0x4ac01383dc8d0b 0x1a0e341893290b7 0xee069818b0075 0xf72069c5bb0c25) (w 0x8c43a418b87f6 0x163c10f88b48b77 0x22160f682888c27 0xf72449c21104bd)) (q (w 0x7c40ec48ab8bae 0xa7a45ac52b0a4a 0x163c132821f116e 0x23ae07e8956916f) (w 0x24bc09581290176 0x1e44ab48f3927e 0x23ce479890b80ea 0xf6448bc30105e1))) (q (q (w 0x1404485493f87be 0x250e41f85609217 0x147448e85db0ead 0x14940f8852a8bb7) (w 0xb9c46241f1872e 0xdec29683df0b16 0x1d5e23a851d0a32 0xe5c0f881d90a55)) (q (w 0x25260bd81b883e3 0x15ac17380d10819 0x14941ef83d9076e 0x86410b81dd072e) (w 0x138c49543b78176 0x254411e84cb0eae 0x71449a85e70bca 0x6a449381ab08ea))))) (q (q (q (q (w 0x13ec0f8895f133a 0x252c3ed869509fe 0x1e6c06f800503fa 0x1f5405d812d01fe) (w 0x1174497807908b6 0x1a2c4b945e78322 0x11d40dc81c50b1e 0x7c44af899d124e)) (q (w 0x1a5427f84fb0bce 0x3fc079879b0e2a 0x1e405d812d01be 0x24bc22d845d0faa) (w 0x6e22f3c1fd1296 0xdec2ed468b8322 0x2c437980a10b1e 0x176e22e845b0faa))) (q (q (w 0x176c21480590371 0x242c39e80fd025a 0x267423a892f0bce 0x117427f895f09f6) (w 0x1d5e0cf8a848bb7 0x1d5c3cd81c50bb5 0x24bc22e873d01fa 0x176e49385e703fa)) (q (w 0x26c443a84130669 0x67c0dc441381fe 0x25bc2098053124f 0x7c2209c39701fe) (w 0x176c20981fd0d2a 0x1f54497894b0bce 0x24ba209c45b08ba 0x252c0a645db91d6)))) (q (q (q (w 0x1c52475c5e70826 0x1b3c097813b116e 0x1f5405886f30f36 0x1d409680a108b6) (w 0x176c209816b11d6 0x104e22e88f30bce 0x9740dd82610c25 0x1bcc209819f04be)) (q (w 0x1d409680a10162 0x1f542f385db11d6 0x23cc097845b08ba 0x85c0f583b68827) (w 0x3fc2ed817b0432 0x24bc34a890b025a 0x24a405e88f31296 0x116c22e87d50826))) (q (q (w 0x1d403c88d8876f 0x14041db441390ee 0x176e09b86f6876f 0xf722f3c3b70ed9) (w 0x22de1758977075a 0x1da22f3c4590bcd 0x23ae03e845d076e 0xedc3b548f38256)) (q (w 0x3f4094445b88b6 0x24a605d89011217 0x116a495c2e50595 0x179c1db88f31252) (w 0xdec28e48f391d6 0xedc51589549253 0x16241a68452925f 0x149c12989358b16)))))) (q (q (q (q (q (w 0x1dc41ba82ca9297 0xc1c45b88e1076e 0x25dc2f3842106c6 0x23cc08e892f05d6) (w 0xa8c20182de823b 0xbae1f0856c85bf 0x244c12f81a30ee9 0x7142f887631196)) (q (w 0x184c3bb89c30376 0x1c2c47d896f043e 0x1b14480813b0656 0x23cc09783b70b1e) (w 0xedc37480bb0142 0x13bc21343758162 0x2ec1db83750856 0xdd62f3811d025a))) (q (q (w 0xdd61ba83b70ef5 0x21dc1ba83b70ec1 0x1dc40454375823a 0x10a41ea8363076e) (w 0xdd408e832b084e 0x2ec48085e7001a 0x714101408b876e 0x474045812c86eb)) (q (w 0xc2c18183dc8117 0xedc045899e823b 0xf6401389168117 0xd3426f43b787be) (w 0x13d2192c325084e 0x14bc2b043d58362 0x22e475808a8807 0x116a210c11d097d)))) (q (q (q (w 0x112c213408b8116 0x2e4446445b81e6 0xe6c1d78426897f 0x1406044ef8d02) (w 0x84c05c887489eb 0x9ac12445e7842e 0x25e2135c28f037a 0x264083428f82d6)) (q (w 0x150c4ef40e381c6 0x137c12881d88c27 0x161c2c4834503da 0x94426f44eb89d6) (w 0x10762c38589083a 0x109a2c2c5851299 0x13542c2858b04a6 0x15bc0a8841d09a6))) (q (q (w 0xb2c35a830b006a 0x149c29284eb055e 0xb3a269c69b0a86 0x59c24981d9083a) (w 0x1494275869b09a6 0x162220ec5430a4e 0x124438984ed04fe 0x26b42b6815103d6)) (q (w 0x1494157841d0ae2 0x1b3a20ec5430a4e 0x22c00044d386de 0x1312275c84309ab) (w 0x210c00044c586de 0x11b2475c4fb0b0b 0x2c411c48f3887e 0x24be1b7835a922f))))) (q (q (q (q (w 0x2536133895b0b21 0x163c21986a70831 0x2c003860c8d4f 0x1c399494f901e) (w 0x97a4aac7a30016 0x1e4095495781fe 0x13fc0c14959815a 0x225c34641838372)) (q (w 0x257e1f3888692b7 0x1e524b0c385110d 0x259621584350b1a 0xe724bcc0fb04b9) (w 0x247a4c6c41f075e 0x86248fc58f062e 0x250a4cac17b0166 0x22bc3584943895e))) (q (q (w 0x1e40ad46b18a4e 0x344095499d80ea 0x158a4d1ca63133f 0x7cc12c49af818e) (w 0x26fe09e8a3e937b 0x257a4b1c83f12c5 0x217431e495f870a 0x27461d78398938f)) (q (w 0x162c2c4834d09e5 0x13ca4eec88113b3 0xeec2c684f3835e 0x1b224f1c9dd058a) (w 0x1e409649fd80e2 0x1d4038800e944f 0x28be0968a2b80f2 0x28bc36289eb14ed)))) (q (q (q (w 0x28cc53d81229467 0x22440944a2f945e 0x28bc05780ad019a 0x7ac4de4a2f851a) (w 0x28ce0c281b8937b 0x219405689bf0d8d 0x28bc146828b0efa 0x10c421987269477)) (q (w 0x29364a48a3a9487 0x4f400780fb0d91 0xa2c5268a518256 0x28ac51d80af145e) (w 0x29665148900949b 0x268a52dc9bf0d89 0x258c29449a3815e 0x11b43bb864d03ae))) (q (q (w 0x268c3b58909070a 0x1de410d858f06f6 0x18b43b684330466 0x3c43858a3b026a) (w 0x24024b1ca2f10e6 0x293443980fb14b6 0x293651d80af145e 0x203c219813512bd)) (q (w 0x2644409871d0ff2 0xd44057817b000e 0x53c4aa80ff01e2 0x37c14581690b3a) (w 0x2424443495f80aa 0x37c4b18433026a 0x3c438580ff0eda 0x8bc526895f0332))))))) (q (q (q (q (q (q (w 0x28bc51d822b0466 0x29344af81991452 0x28ec1158233045e 0x26fc3644963945e) (w 0x28ec057828b12c6 0x28ec0578a5092c7 0x27f41458a2f12c6 0x2402514c28b10e6)) (q (w 0x257c4b18a290332 0x28ec11782330456 0x257e5178a4d00aa 0xb4012899f0315) (w 0x15412b814f0432 0x40a4b1c0af11c2 0x77409c89a3072e 0x8ac4ca895900f2))) (q (q (w 0x258c43988d90457 0x2bc526805512be 0x23624afca2f1476 0x1a542934963817a) (w 0xbfc4af8084932b 0x257c1ee803905e2 0x13c095804d01de 0x258c05e887302fa)) (q (w 0xe41f086988073 0xdec145870f0f3e 0x3f407780df127e 0x258c027812b025e) (w 0x1404439817d017a 0xfd434c403990e6 0x1c941fa86e2809b 0x20041fa86f6810b)))) (q (q (q (w 0x1c2c02686e885ff 0x21ca026c7790eda 0x13c02a80390372 0x27f443b403992c6) (w 0xe6439828b0072 0x8fc0bd81eb0431 0x6a2514c95f10e6 0x21cc03c81b909f6)) (q (w 0x28be002815d030a 0xe451780bd1451 0xbc1fe803a9453 0xde41a9403b87ba) (w 0x6a419b8165035e 0x13ec34a85010a8a 0x3cc08482e70372 0x23840a0803b0216))) (q (q (w 0x1e4095812d000a 0xf642b585248077 0x40c09d803a8213 0x4ac34a8109072e) (w 0x5ec03c8a25025a 0xe40028a2910e6 0xe64af80bd11c2 0x11e201dc4ff127d)) (q (w 0xd62084c5a30cb6 0x28cc0c141af862e 0xe601c8870866f 0x4ac09480bb11c9) (w 0x4ac05e803906a7 0x67c19b43799456 0xe405d80bd11c6 0xb445543379456))))) (q (q (q (q (w 0xdbc353447992e6 0x1e3c139891e8a8b 0x1c343c389650f2a 0x2774278828d0f06) (w 0x7cc28089bd0342 0x3fc06f816303ea 0x28ac19b812d01e2 0xc5c2a244f18072)) (q (w 0x1e0c38687870f1e 0x28cc28081a1051a 0x4bc4af84f10472 0x4b407880ff01be) (w 0xde401c8a2b066e 0xde612b81b88343 0x68446c817b0432 0x28ac19b812d01f6))) (q (q (w 0x297c26741a18072 0x163c219831708da 0x10a44d88334866f 0x13c614686c6866b) (w 0x53c2a2c0bb144d 0x1a9e0cf80ff12ba 0x2392471c28d0f1d 0x5ec10c48e591b2)) (q (w 0x1e41468890923f 0x221a1a9c3531123 0x4bc1f0876d142a 0xb4095837b07ba) (w 0x3fc46c802512e6 0x97c12c80df01f6 0x210c05e80390416 0x1ac46c49658342)))) (q (q (q (w 0x146a4dec0bd00ca 0x26f4362495b92b6 0x864129812d13bb 0x6844218039017a) (w 0x16bc031835c9453 0xc640cb859906d6 0x1924476889d0832 0x1a64219838b08da)) (q (w 0x1db43bb87690e16 0x163c3b787650e52 0xf7c4bb83e1059a 0x287a0cbc01107b2) (w 0x10cc20b889d0c92 0x22dc3b687690e16 0x23640cb837b073a 0x37c07d80ff01e2))) (q (q (w 0x163c0958877025e 0x2f44b280391322 0x5020cbc1a11086 0x3ec02581270236) (w 0xebc1ee802711b2 0x26f405e83ad0766 0x25e446c404b873a 0x88c02583df004e)) (q (w 0x25944c88a29032e 0x210c05e895f0072 0x9c46c404b8342 0x25cc10c419780a2) (w 0x21dc07d825711b2 0xe2e05e83df032e 0x5940d684450235 0x8fc1a8814107fa)))))) (q (q (q (q (q (w 0x14bc4ad41ad92be 0x1ddc3bd877908da 0x17c08d842b0896 0x4bc2c7840d057e) (w 0x574118814107c2 0x6ec0f5809d035a 0x264410c8a29073a 0x23641ee8025075a)) (q (w 0x4b402889bd032e 0xdec05e88e1024e 0x684421804b0716 0x1320cbc95f0072) (w 0x19e2026c12f12be 0x8b42e68351033a 0x4ac1d6839d009a 0x614016802507ba))) (q (q (w 0x95c46c821902fe 0x37c07d80ff01e2 0x12c1c5837b032e 0x68401c8843017a) (w 0x163c35b835e8073 0x1c6421f88028097 0x259c3f0404d9486 0x1b8429786dc832f)) (q (w 0x6b62c789ae8343 0x3ec094805104b9 0x4a42dd825a8717 0xff62a185888767) (w 0x1e32222c845048d 0xe2c1d945af88ea 0xc64189887e8717 0x210c44881288627)))) (q (q (q (w 0x1e322ddc0f10767 0xa3420546b7851a 0x2116146870c8817 0x106431e88991065) (w 0x1adc3c182d7062e 0x238c2c784ff0a02 0x1e1407f878709f6 0x10cc42180df06a6)) (q (w 0x211414680ff0f0e 0x26ea1a9c3b30b76 0xa343c343b38a5a 0x21fe14687948b77) (w 0x18a2448c06d0371 0x18a62b785710616 0x14340f2833f0e71 0xe720f2c57d0af6))) (q (q (w 0x22fc1ac47398a86 0xa3451143598792 0xc5c20c48bf8116 0x259607c842492b7) (w 0x166a268c4e309a1 0x10ac2c645d58baa 0x11d442e84d692cf 0x26ee1c280b490bb)) (q (w 0x28a63d583eb0dd9 0x28be37383eb0c8d 0x1e405c817b005d 0xf9c1f487029477) (w 0x29461fa86f4949b 0x163c1c289ed0b85 0x29443f949ed88ea 0xc5c4124a4d949a))))) (q (q (q (q (w 0x1bcc1f487d494a3 0x297e46c888c94b7 0x15f2530c67b0a19 0xc0c4bf46878d0e) (w 0xfa437f4a6787ae 0x29be1f4870094db 0xc7a209c0bd0825 0x77410940d381a6)) (q (w 0x29ce03081b8863f 0xe1412385bf0a39 0x21dc07d8a5e94ef 0xb5c31b4a79817a) (w 0x2a06146878294fb 0xc5c23a89c70835 0x13ec3e349c78b1e 0x18241c282d7138e))) (q (q (w 0x21944d9817d0f96 0xa3415785010f62 0x23940a68153111a 0x5ac06f80fb11b6) (w 0x1244203856c91cb 0x2a2e16184950592 0x2a02547c8e50259 0x67c43a4a818a02)) (q (w 0x1e12548c25b04ba 0x2b43974a93851a 0x120e1588482952b 0xfea34ac2b10d29) (w 0xf4454143fb855e 0x12fe05e84be952f 0x2a52186c2ad0619 0x117c1234a95815e)))) (q (q (q (w 0x26fe05689be848f 0x1a8a48fc0bf123d 0x11842e146a3855e 0x24f6230893c8b87) (w 0x1312328c28b0ca1 0x244d244c588ba 0x22ce45989c0934b 0x14d2357c9030d5d)) (q (w 0x11840e445358592 0x18a648386288393 0x292a196c45d0659 0x118442b49c18916) (w 0x218e22f886290af 0x14e205ac45f0169 0xa2c4a645398916 0x12ce24484b2929b))) (q (q (w 0x1c4a1acc46306b1 0x117c194471382d2 0x24be22e892e8653 0x287a01dc5010075) (w 0x117452e4a1f88ba 0x269e23089a69497 0x1d6a425c45f1095 0x117c4dd475b88c6)) (q (w 0x28f62318a3c9377 0x149a115c0050455 0x29522aac8af0aaa 0x5ec5124a558046) (w 0x1a661c2869894bb 0x109249cc0611271 0x11d424f4aa18856 0xdf62c7837c9547)))))))) (q (q (q (q (q (q (q (w 0x1fd2552c01b02dd 0x25a242ac71710aa 0xb5c40f4969907e 0xbc41ee4aaf8fca) (w 0xe562c78394957b 0x2b2e10b817d0c51 0x27d2566c0550371 0x29f24fac58f05ae)) (q (w 0x12bc4154acf86de 0x3bc0944ad5903e 0x2b66057812695af 0x12da0b7c5c902dd) (w 0x12a4293413f827e 0x12de0bd814c8953 0x10cc2ca45c98bce 0x218e1c288628b2b))) (q (q (w 0x2b6e40d84af104d 0x204c003800b0c8d 0x223425f88e095bb 0x14bc3fa4adf8012) (w 0xc5c2674ae18fe2 0x16562c7859495c7 0x1592572c0390429 0x2dc10a40c7818e)) (q (w 0x2ba60eb86b095cf 0x2bae0dc820b04b1 0x123c003800b02a5 0x2bbe0e8871295db) (w 0x17aa578c3b10aa5 0x14bc3c9415582aa 0x2bce25785608bd7 0x28b257ac3970a49)))) (q (q (q (w 0x3e42134af7872e 0x2bee139891295f3 0x2bba340c32f0d01 0x2bf612f825d04fa) (w 0x11b2561cac309bd 0xa410a4aff83fe 0x852580c1d7155a 0x2c0e014817715de)) (q (w 0x280a061c0c3047d 0xc044ba458f8b1e 0x25d61ec83df11c2 0x15c2582c3eb048d) (w 0x85a583c54d076a 0x154a584c0250046 0x5ba2a9c1d703a2 0x5f4109416f8b62))) (q (q (w 0x2c2e1bd8aa08b63 0x85410b817915dd 0x105c1d9857e961b 0x213431f86a50767) (w 0xb5c1c74b0f90da 0x2c460e28204871f 0x2bb2343c6870a31 0x1a1a589c22d0462)) (q (w 0x96a343c267038a 0x219c4ef4b1584f6 0x15402c896e90cf 0x2c6628086e8962f) (w 0x1b9a58dc0bb0dcd 0x1c0a74b1d8172 0x7cc0c28169163f 0x2590c219042a))))) (q (q (q (q (w 0x150c2b74b2390e6 0x1bb41fa89b8964b 0x10cc3a24b278116 0x1c0074b298c2a) (w 0x4cc35e4b2b8016 0xdd61458374965b 0x201c00580070c11 0x26c44ba8424900f)) (q (w 0xc2c4164b2f872e 0xcac53343038606 0x20b429484a510ea 0xc341dd87bd15ee) (w 0x25744b783030596 0xc361cb84251362 0x362598c28b09ad 0x8c09340d98516))) (q (q (w 0x1254248856c9667 0xb5c18b8818966b 0x1aba59bc35d06b6 0x2ce615882af057a) (w 0xd7259dc1d70a51 0x58c4bd4b3d85ae 0x2cfe21b860292f7 0x15fa5a0c22914e1)) (q (w 0x3bc4464b4388ce 0x2d164ac80710252 0x2a9a1c5c38b024d 0xfc43014aa786e2) (w 0x7a455a4b4787da 0xa7c2b2856107da 0x21642728b46956b 0x2d1e26b85a70a1a)))) (q (q (q (w 0x294a5a4c08b0ea5 0x10dc3034ac7958e 0x79c2024b4b8876 0xc262968308880b) (w 0x2cfa500c3f11401 0x143c18f4b3f8876 0x2d3e045884c969b 0x426297853b0211)) (q (w 0x11aa00cc01902e1 0x3c404341718d0a 0x72e2ea81ca810f 0x127a2eac0710251) (w 0x1a1625789f7154a 0x2ad2552c43314a5 0x25442654b518d2e 0x263e077898e96a7))) (q (q (w 0xe52430c95f10c1 0x6d454743958266 0x2d564af897a951f 0x13062b8830b0981) (w 0x2d5e2718b531661 0x92c05080df11cd 0xa2c2ec85e11622 0x4e444548e7838a)) (q (w 0x2d6606f812c9117 0x1a925adc0710da1 0x138c2be8b5d969e 0x26543f7852d16bf) (w 0x99c14587b509f6 0x225c50f4b618f3a 0x2d9614f85f716c7 0x22be29588af0731)))))) (q (q (q (q (q (w 0x1fbc19a84751251 0x37c096807509f6 0x2c4412588ad0142 0x1784486884d11ce) (w 0xa2c14f85ef0bb2 0x1e143f881c504ce 0x12b426245d98fda 0x14b42b8856f07c2)) (q (w 0x1fbc27184750d0e 0x230428084fb0faa 0x1e143f885d90436 0x2c422ecc7ed0f3a) (w 0x256444d86f5043e 0x36412588b10bca 0x4ac09480a101be 0x4bc2808b5b0faa))) (q (q (w 0x714133828b0bb2 0x13fc3ce87850fe2 0x10c448945d996c2 0x232c31c83b28bc3) (w 0x17960b581b88767 0x21d2343c4ff0fd9 0x37c4ac812900ea 0x99c0dd87b501b2)) (q (w 0x29c2458c67d0116 0x22c437a821f0ea6 0x99c3c2828b0116 0x16722ecc79d0bb2) (w 0x2d423a9c283050a 0x2adc3ea48b18bde 0x29344da48e78a02 0x24a62198274921b)))) (q (q (q (w 0x166a2a0c3a50a81 0x11d434345c78b8e 0x25f60d8897c8d0f 0x1094554c52d1551) (w 0x2d862a1899496a3 0x14c4464b678f6a 0x4e422d89e712b2 0x1e74145859088b7)) (q (w 0x2d9c4604b698116 0xa2c5b485f9053e 0x1fc40dd85d90fea 0x2d9e3ce8785038a) (w 0x17bc5b5c28b169d 0x1bd410f8b6d853e 0x223e447812896df 0x8742cd85930022))) (q (q (w 0x37c07480e7053e 0x22c2c880d90bf2 0x1ecc09c845b0fce 0x1e74145873f0fd2) (w 0x2d9c2ec87f50f0a 0x116e045859081cf 0x87c14f85f916d1 0x1e7414580e70dea)) (q (w 0x2d1436840e78f0a 0x2d9e073812f168b 0x39c5b381370de9 0x2d1609c8b4481cf) (w 0x150c3f9808b1219 0x1e74145858b0a5a 0x1b42486c5d90fea 0x22b44374b678276))))) (q (q (q (q (w 0x279c09580a10a02 0x1fc40e28b6716b6 0x2d1437a821f121a 0x39c13087850516) (w 0xa2c4a940e78f3a 0x4a401180c0915b 0x2822486c0df024e 0x2dba4a9cb6112fa)) (q (w 0x99414587850cfa 0x19f63ce80e70e2e 0x1ed44a988c116d9 0x9942ec87f50516) (w 0x25f63ce80e70e2e 0x37c5adc08b01b1 0x362447c959111e 0x1bd4486821f1106))) (q (q (w 0x25f43f881c5111e 0x1c5c13287850cfa 0x17ca33ec79d01ce 0x1fcc460829f1286) (w 0x162c3f6852d0a86 0x17643fa828b09fe 0x1e74073871704ca 0x2d2414f45f38cfa)) (q (w 0x8f45a8858a9107 0x36445480df132e 0x1fc40e2808b0516 0x1fd43c2867d0be6) (w 0x39c38b82650bb2 0x150c2c545d98f3a 0x1c5c09a85d88be7 0x4d447340e781ce)))) (q (q (q (w 0x239a2ecc28b0116 0x2d1404586f5026e 0x39c215879d0516 0x39c21585d88cfb) (w 0x39e3ce867d0e2e 0x127a2ecc28b1549 0xfc4235447b88f6 0x39e073876a8cfb)) (q (w 0x223e256821b1649 0x150628c85410a39 0x1122473c47d0839 0x243616082c50f7a) (w 0x250e27b84830955 0x1f543f784af14e9 0x140427d87ed109a 0x1e74045828b09fe))) (q (q (w 0x1ac410a497d8fe6 0x1fd44be876a8d63 0x14b425682ea92fb 0x225c2be89fb08e2) (w 0x17d42fb88cb0b4e 0xfda175c36f0be2 0x7321fbc5bd0c6a 0xa2c12682490122)) (q (w 0x73607785c88123 0xa7c09d821b0252 0x138c03882eb10aa 0x1f543f786d106de) (w 0xa2c3da850109f6 0x1e743fa82670116 0x9363b580e712fa 0x2bc03881cd0245))))))) (q (q (q (q (q (q (w 0x1bd436882330ed6 0x4bc09a81370e2e 0x39c3da897d049a 0x7d40f98588839b) (w 0x93623a851c83eb 0x11d413185c70d09 0x17bc4588971053e 0x1fb4257884d1152)) (q (w 0x7f4145873f0fd2 0xbae3ce87f301ce 0x2c942f9830b14d1 0x153c2604589902e) (w 0xdc41d144c1957e 0xf842d188591372 0x146456485750382 0x127c29684ad0962))) (q (q (w 0x1ecc18f816b0c52 0x1fc4073873f0fd2 0x22a44b88a11123a 0x7063ce828b0fda) (w 0x14fa1d1c1390255 0x14fe2b085650752 0x24342f9844b0069 0x13c44645bd8a86)) (q (w 0x7f4444812b137e 0x13ec3b545f1815e 0x89c5a389da8beb 0x1f54175836f095e) (w 0x1dac27f85010fda 0xa2c39f87e90f66 0x1fbc2bb87f30f3a 0x2412175c08b0bea)))) (q (q (q (w 0x12b418584c509c2 0x205c592803507c2 0x5cc18f8543121a 0x1fac3a982830462) (w 0x702141c0e70f6a 0x15c40e0c6870a9e 0xa7c4a9821b0fe2 0x21642f7842b07c2)) (q (w 0xa2c3da884d14a6 0xdbc27f879d0fde 0x14043ea828304c2 0x22c2fa82eb0d2a) (w 0x7043f84283839a 0xa7c2f9858b0436 0x213452985ef0856 0x16f20e0c79d0516))) (q (q (w 0x181a262c7b50fd6 0x16342d184e113ca 0x10ac1d382630686 0x21640e0867b0cda) (w 0x21343438a1114a6 0x1cfc3f487b30fe2 0x7063f6879d0516 0x169c14f888f13f5)) (q (w 0x99432a864f0bf2 0x13842158717143e 0x7041fe85f3098a 0x14043ea836f0506) (w 0x1e74145869509fe 0xbac04585f50fde 0x1b420e0c76b039a 0x4bc09b86f50be2))))) (q (q (q (q (w 0x84a0e0c0e70382 0xc7a0e6c1ed03e6 0x88414f428382e6 0x20ac218880085d7) (w 0x13160cf8a9a863f 0x16f612d874904bd 0x17c615182a7079d 0x1b4a1b1c2cd06c5)) (q (w 0x55413b45f78862 0x9de139871482ab 0x101a2a9c3bb0aa5 0x15c42b783b50616) (w 0x248c2e986ea8617 0x5a40058b1e8adf 0xd62a180348ba7 0x1dca31ac14d0425))) (q (q (w 0x1db43b48777127a 0x287c22b89fa8c9f 0x27e1df809e88af 0x181a1dfc5f70dc1) (w 0xa7a2fbc43d0872 0x269c3e2468584de 0x168a3a4c2a70f6e 0x1d4e14f860704de)) (q (w 0x1c5242ac1bb01b1 0x157a444c7d701ca 0x1062447c48d0912 0x284452986390676) (w 0x54c45748b1885e 0x3541dc81ee920b 0x2bbc58a40dd81ba 0xd5c5a541ef8016)))) (q (q (q (w 0x85c00f80dc8773 0x18d200fc0b30cc2 0x1417840dd90ea 0x13b414283fc8c6b) (w 0xff60f3857c850b 0x2402330c1c501b1 0x7e07880fb003e 0x48c5848a071201)) (q (w 0x257c42180af003e 0x165e2cb85ac803f 0x3ae2cc85b501d5 0x16660dd80a110dd) (w 0x54a2d6c1350d7d 0x19f22dac67902fe 0x22f41c7467d86d6 0xb5c251438f91da))) (q (q (w 0x2b40358122921b 0x254e27187de927b 0x27aa49bc9370f05 0x4d438a497d81de) (w 0x1d0c3db88a6932f 0x61c36649eb8fee 0x209421887fc830f 0x29d61a2858c8d9b)) (q (w 0x1a2616b84750d11 0x208a2fec37f0bf9 0x1eaa54dc81915e6 0xf6a552c7a515e6) (w 0x2bc10b43db87c2 0x1bcc1fa87e2957f 0x2d161fa87aa963f 0x2caa1a5c22d0695)))))) (q (q (q (q (q (w 0x2cb435f4b2b8dae 0x1c141fa882a965b 0x2d165a286ec968f 0x2d2638a843f0fc9) (w 0x2d4638283e90fe9 0x11b4237836f163d 0x2d9e1f486fc96c3 0x4ce37981330e29)) (q (w 0x293426983bf09d1 0x1d0c0ff87fe89d3 0x1edc40087191006 0x1f944a9858083ff) (w 0x2da638988e892a7 0x205c34d84bd080d 0xeac17444bd964a 0xf7c016893e85d3))) (q (q (w 0xfbc303469b842e 0xb725b6c37106e6 0x68442442dd859a 0x5325b7c6df0db2) (w 0x5a60058169000e 0x2dc63eb84330e29 0x150c40b8a970a49 0xf7c180840c96e7)) (q (w 0x150c31443df87b2 0x21342bc8a608c53 0xdbc257885f1496 0xdc41b982e88af3) (w 0x21644dc885f0d2e 0xbba174c4af109a 0x28721e9c02b07a6 0x29b43f74a1d89c6)))) (q (q (q (w 0x1bb41f4879c94c3 0x2dd6032890a94db 0x179e06e817f0bcd 0x217a5bbc0b9147d) (w 0x2f40954b798a5e 0x292c0994b7b937a 0x2c9c3d541339372 0x3f44818b2e96fb)) (q (w 0x13c46c4b7f872e 0x12bc14580689703 0x2e0e30486470e66 0x1ccc451828b136d) (w 0x4aa5c2c60d0c8e 0x2e0605e81271702 0x2b9204fc1fb013d 0x2a0442141fb817a))) (q (q (w 0x2b960588b1a9503 0xc3258dc0af1639 0xa2c125430d8922 0x92614582488497) (w 0x29e2248c00d15bd 0x118c59e4a798782 0x6be23081ae95bf 0x263a494c4591251)) (q (w 0x744433498f8276 0x280622e8a0090cf 0x42209fc489027d 0x6ac59041098296) (w 0x93e145824e963b 0x2462590c45f166d 0xa2c35441498292 0x111622c84448d53))))) (q (q (q (q (w 0xe3a0ffc7f703fd 0xa2c588438f88c6 0x117622e867c88b3 0x422230c46112b5) (w 0x117c53b4109891a 0x118e02984ee88bf 0x212233ec0b9029d 0x2aaa0cbc7dd032e)) (q (w 0xcd41cd83af058a 0x3fc23c8a789233 0x22aa08fc0bd023e 0x1afa23cca55004e) (w 0x183235fc6d30866 0x236c594888d12c2 0x1822455c0fb01be 0x2c2446c495b88ea))) (q (q (w 0x2f4093812b009e 0x2956157852492c3 0xcca53bc47508bd 0x1e72199cac309f2) (w 0x10d43874a299452 0x28bc5c14aab8f3e 0x1a44db8ad49623 0x2cf616b87fa966f)) (q (w 0x1eca5c1c3cd048e 0x10c422245f18be2 0xefc0d081ac970f 0x213434b8b6e8343) (w 0x1e761f3879c835b 0x2b6a121c0030485 0xe5259bc069166e 0x1dec374870b0a5e)))) (q (q (q (w 0x1fd21cac7770002 0xba440f4b6f87ce 0x31e06387aa9713 0x6e24f801b05bd) (w 0x17240bd807514f1 0x124405e8039042e 0xaf42e542df8782 0x19c0dc449f8556)) (q (w 0xa0e0af828280cf 0x1976093865d0205 0x1aba170c2e10595 0xf9c56e4b8b8f7a) (w 0x1e743d54add8b3a 0x2e3621988008f3b 0xb3428e828f0945 0xa3e1ec83dd06f6))) (q (q (w 0x258257fc43f15fd 0xabc24f4b8f8072 0x11d414742b98572 0x1e945bc87a8851f) (w 0x12bc201449f8f5a 0x20ec5a386970e02 0x100e59b884d07ea 0x1b9a56fc36f15bd)) (q (w 0x23ec1ca4b798452 0xe5648086c5131e 0x8440dc4b91949a 0x4b45cac25f1727) (w 0x67c03a80fb172f 0x29340d08b791733 0x1d45cb41a19722 0x2e4400780ff033e))))))))) (q (q (q (q (q (q (q (q (w 0x17a438041a18342 0xa4611482910e0a 0x1594570824715b5 0x232c41f82910ac6) (w 0x192c32681ff117a 0x4ec026846d0c92 0x293409681290142 0xa4607888aa83ff)) (q (w 0x2e520ffca4d03fe 0x1c40968563833e 0x3fc4ae85c91157 0x2e440d0807103fe) (w 0x25740ab823e95c3 0x7fc07f89151156 0x2e4457081a100e2 0x3ec09b86e68343))) (q (q (w 0x7fe0978a2b0252 0x7fc0d08a4d0359 0x1344dc41ad9722 0x5640ad828895c3) (w 0x2b844ae88ab1522 0x293409481ad0276 0x2e440ff8a2b0342 0x68407f82908343)) (q (w 0x6865c881ff149a 0x1bf4380852f1091 0x2e120d6c6970e0a 0x2bfc114870f131e) (w 0x1cc43d486ed0d92 0xa2c3d687a10f2e 0x6b2455c1a1149a 0x6b6201884d0452)))) (q (q (q (w 0x22ae4558ae1949a 0x2b825c2c1370dd9 0x6844558b850516 0x19e443382888343) (w 0x264c4ff825b0336 0x24040eb80fb131e 0x2732455c1a10d8a 0x2ba42aa8aad036e)) (q (w 0x2ce40eb8695132a 0x19e44338554939b 0x2642570c1d713fe 0x2b824c4c1d71312) (w 0x27344554b9181f6 0x14043cd48ab8342 0x8a4423836f172f 0x21cc5cdc7a50dda))) (q (q (w 0xcac2814b9d8516 0x22ac5914b9f865e 0x1bcc1338b409743 0x2d06280879b0fca) (w 0x2d02588cb791621 0x2d0642685ef140a 0x29345d088ab173a 0x2e4409b8b1a9157)) (q (w 0x13a25c8c1ff1312 0xd8a03bc06500ee 0x4cc23583cd06ca 0x4ac02680570142) (w 0x18c403b8ad70252 0x2934426886d0c92 0x2e8458880751216 0x2e440e08b850516))))) (q (q (q (q (w 0x15e0d088ab025e 0xb7c37483f50729 0x686000807780ae 0x1be437f84e303c9) (w 0x20ec5a38835106e 0x15742ad83f507da 0x6b433d86a512e2 0x6b642688a90806)) (q (w 0x1dc0d684fb0341 0x273405e898a80ef 0x1de02b807703ae 0x2e720d0c4fb1645) (w 0x2c8a0d6c28b170a 0x8a439a41e580ee 0x4aa1b1c7fb0dee 0x4bc05e83959456))) (q (q (w 0x15c0d681e51682 0x18942d1405780ee 0x2a9c54f860708ce 0x21342d385ef0d4a) (w 0x1b943778b3104ce 0x2d145a3883d0df2 0x15c1fa83ed07e2 0x27ba02bc077035a)) (q (w 0x1de057890101f6 0x2bfc30a8a2b0745 0x18140a185ed1146 0x1dc05788df0c1a) (w 0x2bc1ca41ad80ae 0x1dc0d681e5825e 0x237c52f41ad80ae 0x6b41f38077015e)))) (q (q (q (w 0xe5600081ad80ae 0x281434b8501032d 0x7941ca81ad109a 0x27020cbc39500ae) (w 0x297a1d1c7510f8a 0x1f244534403816e 0x15642978aa70eaa 0x119e1f883ed091a)) (q (w 0x12bc235c4e30d85 0x2082274c7ed0fde 0x190a235cadb08d6 0x86c54d85a31696) (w 0xaa424381bb15ce 0x11ac28b851b0296 0x13a405b83d906f6 0xf9c1f0862508ce))) (q (q (w 0x1a5c33d85ef07e2 0x284448e884d0d4a 0x209405b828e88cf 0x119c40f882916de) (w 0x284448e83e109f6 0xe540f288a912e2 0x65e02b81ad032e 0x2ce40a98ae901b9)) (q (w 0x27340578988835b 0x2c8c0cbc057032e 0xe5603889d6851f 0xa2c235c0af0d92) (w 0x14bc284857c89d3 0x146e40f881b04ce 0x20d441b89d310bd 0xdcc447851b095e)))))) (q (q (q (q (q (w 0x1a944b8822706e2 0x2cdc42c89b90d2e 0x127c0f2884d1152 0x15c0cb828f09d2) (w 0x119e27d8466893f 0x119c133852f1685 0x23fc40f87a51036 0x213445486a512e2)) (q (w 0x28940b583dd059a 0xf9c0e080b707c2 0x65c24f805709d2 0x11ac4394467851e) (w 0x15e45cb449f8516 0x1ebc5a544e98f4a 0x2440a385010b46 0xdcc312829f111e))) (q (q (w 0x21642f786970b52 0x21342c88a051372 0x13a4133850f03fa 0x13a614e87348123) (w 0x13a436c80af0729 0x1f4440a8b8889d3 0x143c14784e90122 0x15c0cb8467093e)) (q (w 0x127e1ca84d28123 0x1e9c0b5850110fa 0x1eb43d284fb042e 0xb34145887312be) (w 0x229a274c0b707ba 0x20dc24e8aa7090e 0x146e31284af106a 0x1fec40c82670bc1)))) (q (q (q (w 0x79428d45598f4a 0x19ec35289710ab2 0xfb442688a90bde 0xf841ee82cd07e2) (w 0x146e1f381c1016e 0x14043f2836f035d 0x2094401886d0c42 0xb3414784fb0a36)) (q (w 0x2dc1ec839707ba 0xf841f381c109d2 0x15c0cb84670122 0x3ec4e5876c80af) (w 0x28450b8b050796 0x4b431682908123 0x10ac53c876b0122 0x225c3b4858f00e6))) (q (q (w 0x1a5c34f836f117a 0x8a43628565108e 0x12bc3bb86e9026e 0x1ba2039c0770ee6) (w 0x1ce03983f500ee 0x277c4578583084d 0x96c12f867900b2 0x240407d807793fe)) (q (w 0x15c03981d703f6 0x97413f81ee80e7 0xdbc280873c8123 0x1b9c5bc8609108e) (w 0xa3e0388140832f 0x3a0cbcb99032d 0x65c05788df072a 0x7fe0f281fe832f))))) (q (q (q (q (w 0x2e6a039c073032e 0x1cc439846b0516 0x7945c241978516 0xa2c0398873032e) (w 0x1de0eb807680e7 0x246048819b03dd 0x194028869d0281 0x20cbc12d024e)) (q (w 0x3c41c541ef80e6 0x2232233c2810523 0x3c430a40b7816e 0xdec21586b288d7) (w 0x1b9a214c429084e 0x12fc46c44e995b2 0x2de05b86e68a37 0x91c17485010fb9))) (q (q (w 0x1a5c318888f0be2 0x1566426886d140a 0x10ac1b189cb0795 0x21b44dc85590c62) (w 0x29342b181c10aee 0x4b443b80a1015e 0x7bc039805700ea 0x28145b889b886c7)) (q (w 0x15762198a1e8ab3 0x158e1b985a30bed 0x274a2acc5010ab1 0x20dc39a885f044e) (w 0x22a44b884af106a 0x163e4268697111e 0x2ad229fcab30a7d 0x289410b850f0436)))) (q (q (q (w 0x23fc4fb816b090e 0x168a2d3c4af106e 0x25c42d345e18ca2 0x213445485ef0d2e) (w 0x20ec09e86d88b4f 0x4ac1ee82cd0b4e 0xf841f381c1017a 0x3ec07780fd0ab2)) (q (w 0xdcc2c74559809e 0x163e42c89b906e2 0x1cc02b85770ab1 0x14a202bc36303de) (w 0x100c37343638726 0x14a60a7825e8807 0x3740ab815b0185 0x30e1e082b90806))) (q (q (w 0xf9c1fa80b714bd 0x15c03986090b1e 0x1ce09785c480af 0x4bc039813709d1) (w 0x1b8a039c05703de 0x3bc05bc135026e 0x79458842b983ca 0x1cc15c81ef03fe)) (q (w 0x7020f2c1ef00ae 0xae40ff81e50186 0x15e0f7805700e6 0x7965cc80738ef2) (w 0x191a0f7c0710dbd 0x229a0f2c05703ca 0x3641b983a103be 0x24a414f89b91162))))))) (q (q (q (q (q (q (w 0x99421980e50bb2 0x21b431f884d0bde 0x10c456340d98516 0xa2c42686a504ce) (w 0x1c944c786de83ff 0x1f343ac880101b2 0x15c0f287ab1022 0x1ce28080728573)) (q (w 0x14c2f188770381 0xe8621584270622 0x287a1fec3fd053d 0xae403987e30742) (w 0x213443686490c42 0x7943d5828b103a 0x1d443b407380ae 0x15c039864683cb))) (q (q (w 0x1c9215cc0fb00e7 0x1d6440080d901de 0x3f43d588110f9a 0x191c02b80730572) (w 0x3ec323407380ae 0x1b7c4c786468573 0x15c03981350e4a 0x1ce09c8ad880af)) (q (w 0xe7416083ad1579 0x9361c2824c8743 0x2ac21d0c3a1127d 0x13ba201c84d0bde) (w 0x2574111804700b2 0x13a619784ee808f 0xc06180830501b5 0x22320d6cae10359)))) (q (q (q (w 0x3f428d40c38186 0x4dc35e451b8782 0x3ec09a846a8ab3 0x169e09a86148b1f) (w 0x11c111805110ed 0x17661c485fc808f 0x25da2fec02d07b9 0x97a302c8b7073a)) (q (w 0x2f449f4625833e 0xd8e2a483628c5b 0x15f22a4ca33047d 0x4042774643852e) (w 0xc9e193842289df 0xf5a34ec00d001d 0x236234fc2af0556 0x146c096842700a6))) (q (q (w 0xc9c45946b3817a 0x75c07d88d2864f 0xcac27746bd94f2 0xe8e27183a28d87) (w 0x28fa41ac0ff0715 0x2c41ca483b8176 0x2dd42e286c4907b 0x1a7c495485f81fa)) (q (w 0x260c293487d905a 0x241a447c571135a 0x8e60b381610472 0x1c5c3f78afb0fe9) (w 0x129e25383dc9157 0x22d234ec0090d39 0x53a459c2b1055e 0x256436248b78346))))) (q (q (q (q (w 0x4c438748d3937e 0x118440148d98dda 0xcc247fc8250fca 0x244c3fe4331868a) (w 0x9c01183dc9217 0x1b6c13389129257 0x270649582f09307 0x272e05e887707ba)) (q (w 0x1c624e6c28b1571 0x244a4e9c6f70262 0x1a942668461048a 0x21b442689510c7e) (w 0x22c271828b1662 0x133609b86fe848b 0x1b82485c2671215 0x26fc39949d78276))) (q (q (w 0x2e1405886c912fa 0x28fe09d86c893df 0x22c1458855161d 0xafc160845090ab) (w 0x1fe495807e954f 0x1552558c37b134d 0x3bc4ce86a302a6 0x49c09583af05e2)) (q (w 0x2c4531895907ba 0x115409c8aa708aa 0x4ac077807e8d47 0x4bc2ac80b1024e) (w 0x2ace2398b8a80ff 0x21524a9c26712a5 0xc5c1224ab584ce 0x240c17042458e42)))) (q (q (q (w 0x16ae04585aa85c3 0xc2612583090afd 0xa2c50888cb1305 0x117454f49038116) (w 0x160424587511046 0x1d24133858109c6 0x21b4465889712a6 0x1d26045828b1422)) (q (w 0x216e178810b10b5 0x21523a4c42b0e91 0x492072c26d01ca 0x34a136c3dd1382) (w 0x117429c40d38e76 0x14e24c1c74d0a73 0x34c4c184af106e 0x25fc1bd8415054a))) (q (q (w 0x139c29d848b01d2 0x21542c0857f0116 0x225c50888cb0c72 0xa2c454897110da) (w 0x9b2069c2670116 0x37c38180e98162 0x7fc42a812f026e 0x13dc069808b04ce)) (q (w 0x1d24261842b154e 0x1804168892481a7 0x14ec27b89db0ff6 0x2a7c2bf82b306da) (w 0x284443688cb0c42 0x1edc261828b0856 0x99c3eb87430fee 0x34c136c8010116)))))) (q (q (q (q (q (w 0x19432b40d38e92 0x2c452b812509cf 0x138c0ff81370dfe 0x232c13385810276) (w 0x240c045828b1422 0x37c4658953048a 0x10ac55a8a1101ca 0x39627b808b0516)) (q (w 0x232c2bf852d1309 0x99c045828b1422 0x25fc1d78451058e 0x34c0728aa70856) (w 0x39627f8b2281a7 0x216c1ee41ff8482 0x2b9a122c0bd1396 0x2cd44c245398466))) (q (q (w 0x7fe04581fe8a77 0x2334058897d0e89 0x225c3698a1f0bb6 0x115427b890b0d5a) (w 0x180606987d70856 0x1c0e045828b14a5 0xf74178892b146d 0x4bc36985db0162)) (q (w 0x11441a4834f0e06 0x1804215897f075e 0x34c3eb836f154e 0xbc604589f081a7) (w 0x4dc09280b10e09 0x19243708a1f00ca 0x228c07789d705e2 0x13dc4128317119a)))) (q (q (q (w 0x200c3f2842b08aa 0x37c074434981a6 0x4bc09b84170e0a 0x10ac5088a530c72) (w 0x25fc1b7837b0116 0x1f94401828b154e 0x682069c34901a6 0x254a074c08b0482)) (q (w 0x4dc2e743499436 0x173e04586f312a6 0x176e2fc821f14e1 0xd26045828b0691) (w 0x15e604585791031 0x15e4300c2670b55 0x180441145798516 0x1ac43a45798af2))) (q (q (w 0x14b4092852700ca 0x1b4c184857f01be 0x26e445088cb025e 0xd242bc82671422) (w 0x19e4357837b152e 0xc2604583e10516 0x99c215861910a9 0x292a1a4c1390162)) (q (w 0xd2420645798516 0x10ac184826d076a 0x34c1da8aa708aa 0x10ac52541ff83fe) (w 0x10042e783e10516 0x10ac06983e103fe 0x21dc085812a83ff 0x3a40ff410b817a))))) (q (q (q (q (w 0x9b61b787d683ff 0x1f92184c3171265 0x34c1f0842b0af2 0x9d439040d383fe) (w 0x7fe045828b134e 0xd261ec80bd1169 0xa2c508863903fd 0x8a450741ff8116)) (q (w 0xa2c3f187150de6 0xb9c4d245798116 0x40c31a83dc8aff 0x1bfa081c9cb017a) (w 0x269c44b88231406 0x1bca2e7c08b10da 0x10ac2e746019446 0x1bdc17f8a228b9f))) (q (q (w 0x269c26646198116 0x173e21586190b9e 0xb9c09284e70db5 0x202c20b8a6901be) (w 0x10ac50889a70c72 0x4d406c44e78116 0x1ebc39d87d70e2a 0x2ada31ac08b0fb2)) (q (w 0x1c0e04586350516 0xdec1eb82cd1065 0xa2c43681ff0c42 0x13323a4c08b062e) (w 0x7fc3a4837b14c6 0x1d2609a871883ff 0x7fe31a870303fe 0x18d63eb89290e29)))) (q (q (q (w 0x18020ffc42b03fd 0x29a41728269163e 0x22c227842b0fb6 0xb9413484cc8e07) (w 0x225c4058a69143e 0x113c215886d134e 0x1134170837b0116 0xb861458703089e)) (q (w 0x29a417282690c31 0xa2c21582e10ff2 0xb8606981ff089e 0x9045b0888b1645) (w 0x19439e47038116 0x2c4134812505ce 0x4bc36781370de6 0x225c20b80df0e06))) (q (q (w 0x29a4508886d0c72 0xa2c21583c10fb6 0xf72092c08b089e 0x173c09c80b109ce) (w 0x7fc069828b024a 0xb8433c834906f6 0x19404141258482 0x22543a286d3022a)) (q (w 0x2c4183830505ce 0x186453482690272 0x7fc22781250ff2 0x196069828b0856) (w 0x22c444847f0af1 0x21b431c8897143e 0x22c145842b1422 0x49615f81be8107)))))))) (q (q (q (q (q (q (q (w 0x1e1c132822116c9 0x20c3eb88010e32 0x904145842b0206 0x20e03284f7024a) (w 0x123c24a81d90a4d 0x6fe1228a6902ce 0xdc44a81150111 0x225c5b084d30272)) (q (w 0x10ac529886d06ca 0xa2c27b81bf0116 0x34c04180650482 0x20e05f8aba806f) (w 0x12bc1f6886913f5 0x1c4438f845d1496 0x9d431a87250e36 0x21b4324867b0c7e))) (q (q (w 0x1d24045828b109a 0xdec1d784530672 0x10ac27b812512fe 0x19401b84c30aee) (w 0x13dc0df408981a6 0x43c06b86e6822b 0xf74093830505ce 0x4bc03f898f15ca)) (q (w 0x90408a813709f6 0x34c03280370112 0x19605e84a6806f 0x24d41ee81f3122d) (w 0x5444748363094a 0x26b42b6881700ca 0x54429340658a86 0x150c03286790206)))) (q (q (q (w 0x9040928065902e 0x149a03fc0d3006e 0x12e408e86790d76 0x205c120807f14d2) (w 0xdc2a1856d166a 0x1bca01bc0e901a6 0x265a03fc783117e 0xa2c04589b91496)) (q (w 0x22601b842b07c2 0x22c1f08a4b0c01 0x210452587da81d3 0xa2c21583e101d2) (w 0x34c044844f006e 0x2261e08490806f 0x34e15d82bd08a1 0x90401b80891165))) (q (q (w 0x277c0eb8a38806f 0x2e0405e86688113 0x40e13b87e481d3 0x269c336852d0d05) (w 0x43e18b8a11143a 0x262208ac08b0341 0x43a0a8c9910bfa 0x1af452f410f8116)) (q (w 0x28420dfc3c1017a 0x1d402d41ff8116 0x7540cc871280b7 0x1fe58f807e83ab) (w 0x75612e81d504b5 0x26e44d383e114c9 0x22c3cd87a716fa 0x9d643a874e84d3))))) (q (q (q (q (w 0x9de0bf80bf1321 0x21ac50c8055029d 0x24442e7807e857b 0x1732170c37b0856) (w 0x91612281d7017a 0x2442182ca970b99 0x4242bd434981e2 0x22744a886a50612)) (q (w 0x138c18b84150c7a 0x5c442841098116 0x19ac44b867b0d4a 0x22c1b784e30ce2) (w 0x5c4559830882e3 0x1eb43d5810906f6 0x125c215879b0f4e 0x22c27f85848213))) (q (q (w 0xaf408980e882e3 0x4240b881d704ee 0x16a074c03708aa 0x53c12c405b81e2) (w 0x2c8a084c4c510ea 0xaf427541718116 0xd8c13b858486c7 0xd8e04584ff02e2)) (q (w 0x75c58981790425 0x9f4576858506cb 0x3a40b8836304f2 0xd8e04584ff08aa) (w 0x5c427582770579 0x9d4569800a88bb 0x9d613e854709d6 0x1c0c584bb0955)))) (q (q (q (w 0x9f413a800505da 0x151c163845d0222 0xc144d9427582e2 0x9d427582ed83ae) (w 0xd8c3de845102e2 0x3a622a80e909fe 0x3a607484ff0ed9 0x1eb42d58293134d)) (q (w 0x9d6215879b0f4e 0xb82149c0f10a89 0x44408981ad06a6 0xdec13a82930212) (w 0x1ef401b84550d5e 0x16120d6c0e90cf2 0xdec13a81ad0112 0x3a433c87bd0d5e))) (q (q (w 0xbfa0d6c08b006e 0x1fec257832d0692 0x200c3cf87fd1002 0xdc21581ad0fae) (w 0x43a0d6c0e908aa 0x28ac085410f90e2 0x1e9c2158171021e 0x7fa087c7ad0f36)) (q (w 0x67c0a742758c72 0x16e0cf805a85c3 0xa4c02d88750a51 0x11441a7833101e2) (w 0xdc08786790f7a 0x22c2c2845501d2 0xbfe170825e80b7 0x75c48f82bd0222)))))) (q (q (q (q (q (w 0x43c122805a857b 0x2a9c01b8455035a 0x14c202dc0e90cf2 0x292c26888cb0962) (w 0x1fdc3db85bb1422 0xaf4045836f09c6 0x143c21584510672 0x1f5c2ab87bd08aa)) (q (w 0x1e7c3fd87fd1006 0x19e40d6803700b6 0x16e02d876d01d2 0x2c9c4dc83e10d45) (w 0x1eac22a842b13de 0x3a6438808b006e 0x22c085807900ad 0x16c22a84f701d2))) (q (q (w 0x42e5c28b2681d3 0x3a604580e91645 0x43e1d783b512fd 0x16140d6c4fb00b5) (w 0x136c2aa42458116 0x9e612d825f04f2 0x9e426d811110d5 0x2a9c22a810f0112)) (q (w 0x2260eb805b09ee 0x9e61d783bb1675 0x3a40d680890489 0x25fc28f853a8113) (w 0x6b627d800081d3 0x137a08ac11500b5 0x54407480bf116e 0x21ac088899281d3)))) (q (q (q (w 0x115407482ed09b6 0x13ec1a2834d154e 0x13dc122827908a2 0x16e08a805b0112) (w 0x226438813504d1 0x1c3c227884114c5 0x269c085837b0112 0x1e9c3d1842b0f56)) (q (w 0x1492044c8710f36 0x3a63d386791562 0x1bb432a82610bb5 0xed4200846d126a) (w 0x1c3c09a842b07c2 0x22c072410b8116 0x2242a180e90223 0x1e7c02d842b10e2))) (q (q (w 0x1d4a044c0370f36 0x19541f683f10bf2 0xce42578a1f018e 0x1e843cd87310856) (w 0x1c3c09a87ab0f2e 0x22c01b84f70f4a 0x31c0878452818f 0x21c4044812509ee)) (q (w 0xdc3d5877d0442 0x2a940f48154818f 0x19342fc883f053e 0x13dc4f78a1f0caa) (w 0x1cc402d85770856 0x21c404487a10f36 0xdc3d5877d0442 0x14ea063c0c7020a))))) (q (q (q (q (w 0x3a62a181250216 0x12b42708b8508ad 0x205c2b681f5046a 0xa1435a89ab15da) (w 0x21c4074844f14d2 0x150c3be87a30856 0x22406388e7083a 0x22602d80370f36)) (q (w 0x2a62063c4ff0001 0x25d429585df0142 0x10ac4d3837b0b22 0x200441180e98116) (w 0x2c424f87688217 0x22c03f899714a6 0x31e04580c6822b 0x37c5228599024d))) (q (q (w 0xdec508863908c2 0x7a6045842b134e 0xb720fac1350e41 0xdec51842358162) (w 0x91604589a71372 0x248c05883b70255 0x10ac4d381e906f6 0x1bfc41e86da83d3)) (q (w 0x8841b78001108e 0x22c12288231032 0xfc41f689ea848b 0x20fc14f856504de) (w 0x287c32a864d0bf2 0x20043fd84af0442 0x7d2122c2450e32 0x9143a4812f03d2)))) (q (q (q (w 0x2a242298339024a 0x31c08a805b0cf2 0x1c320f4c42b0112 0x10ac08a81e90cce) (w 0x8d420641158116 0x227417881af082a 0xdbc50f864911da 0x43c540808b062e)) (q (w 0x210c1a9812f09fe 0x49408a88e30b76 0x6b4087c0890856 0x13ec42141158116) (w 0x422087c10f022a 0x1fe03f87690afe 0x22c40c88470dfd 0x1fec42386f6822b))) (q (q (w 0x42c1b7811501d2 0x3a604586791246 0x3a42bf81090001 0x29a4227842b00fe) (w 0x43c0448281119e 0x1fe04580c700b6 0xdec4dc85ff12e9 0x1e1c3c1878f134e)) (q (w 0x233c227842b00fe 0x16c08780890502 0x1fe04581ad0116 0x224140812f0521) (w 0x1fe02d810f00fe 0x1fc42182930211 0x22402d810f0502 0x3a604584d880ff))))))) (q (q (q (q (q (w 0x426093828f0259 0x252c29d8401152e 0x13fc33c8a890a4a 0x1fc09285430112) (w 0x6045800100b6 0x422085caed16d1 0x19e4200894b16e6 0xe427f8817160e)) (q (w 0x150c04480011086 0x22c475805b00fe 0x21d407a81188003 0x4742bf80cb019a) (w 0x19e40d988e9111e 0x15b425c858913b2 0x150c14088cf0d6a 0x107434a85848197))) (q (q (w 0x233c534844f0196 0x1134167808b0502 0x22403f8001089e 0xdec2e5400180b6) (w 0x20cc20a83b5059a 0x1924476889d05e2 0x1e6c18b842b143e 0x1c3c092808b026a)) (q (w 0xdc3d3879f0002 0xb9416c8b8480ff 0x20c324805708de 0x20e045836f05e2) (w 0x8a442380e50f49 0xdbc04183ff0dda 0xc5c03f8a6913de 0x1e7c3cd87ab0f4e)))) (q (q (q (w 0x16c01b842b0f46 0x21aa03fc08b0002 0x6fa02aca1900aa 0x20e000807f04ee) (w 0x247c35080550185 0x20c33c850313be 0x403f81d70782 0x20e04581a100ff)) (q (w 0x854012899f0819 0x2f44c8898902a2 0x9fc339408983ae 0x13dc27d80888187) (w 0x20c03f8279024a 0x3c450c407f8002 0x4041807f0502 0xf84032407f80b6))) (q (q (w 0x19e4292837b109e 0x1c3c09281350222 0x1e9c18b85430856 0x16c03f879b0f3e) (w 0x23a2032c08b006e 0x12e408e8679041a 0x29a435a88170ada 0x150c0008065089e)) (q (w 0xdc3d1805b00fe 0x2bb2032c08b0342 0x15413d827f06ca 0x20e309827702a6) (w 0x2c4c40b8a970429 0x2cec04186790186 0x1942a1861303ae 0x602d800100fe))))) (q (q (q (q (w 0x21bc4da80a107b5 0xaac4a3828d0116 0x2400689b30e5e 0x1494296852b0376) (w 0x150c3e782b1055e 0xabc3cc80d30a4a 0x601b80010562 0xf2201bc08b135d)) (q (w 0x22c238405b8116 0x1fe045846c80cb 0x105a041c08b0831 0x22c20a40898116) (w 0x34e045846e8197 0xf3a072c08b0799 0x22c1e5410f8116 0x456045841a8223))) (q (q (w 0xd7208cc08b06b5 0x22c1af411d8116 0x54604589b8824b 0x211a0d0c08b136d) (w 0x22c43741ad8116 0x7a604589b48367 0x21b20fac08b1151 0x22c26b42358116)) (q (w 0x9a60458a8c848b 0x2a1a127c08b049d 0x22c4e742778116 0xa16045866e84f3) (w 0x2532147c08b10b1 0x22c26842918116 0xaf6045885c8557 0x288a167c08b1591)))) (q (q (q (w 0x22c52942dd8116 0xbb60458b3085cb 0xeca178c08b16ad 0x22c45843058116) (w 0xcc604586a8865b 0x198219cc08b16c1 0x22c17443458116 0xd26045873485d3)) (q (w 0x2e0a1a6c08b1439 0x22c479434f8116 0x1a6045806886b7 0x4ca1aec08b1425) (w 0x22c2f841338116 0x15e045805686bf 0x71a1b1c08b1409 0x22c21441c78116))) (q (w 0x36604580d886cb 0x213a1d9c08b0805 0x37c08a408b8116 0xac61588a54876b) (w 0x43a1dbc63101c9 0x2c843f743bb85ae 0x3c9862e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1094496220117393614),(1,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(7,9664807046),(12,161635054706711),(13,487301631484064890391735115939970007236679),(15,842268798568570943),(26,76473745663672971553325268),(27,4464634533977927385120),(28,14429921343),(29,968389380350853254),(31,73450729886136926427529384),(35,599229174639565999459250823302),(36,1121523865060548665),(37,227808473316528056540720521230),(38,138553096110173),(42,1094478076094898315),(43,136354878382214),(45,1540279456911474758),(50,193519952724000),(51,788223404419457163),(52,544992735422562360),(57,100615851294873),(59,626471110608410154864590667915),(62,1695887),(63,193520221224992),(65,1558296054712582170),(66,1116978479696125980),(67,113812004118673),(68,1558296054712647706),(69,3394610785512663367712),(72,76472970648196653763477643),(75,130869245464505973024653331),(79,16442949781),(90,27808651550416138681237526),(91,10470228001),(97,9335147005211651268781),(99,1892414),(101,1558296054712647754),(105,193520221159456),(108,30226503095057157787484189),(110,873799495061684358),(113,703177750965524787600633831443),(114,1540279456911376406),(115,117660227911766),(116,414381199000584218),(117,163425615864559321056148537350),(123,626472924476817990714052501698),(129,1135020366264647741),(132,788215707032813718),(133,76473745663674068514472104),(135,1540278906820018198),(136,1540279456911474710),(138,1558295504352788506),(139,14832607381),(140,1504246261309063182),(142,1504246261309030414),(143,73147945028910507017642139),(146,1504245711217672206),(153,7600761203479263510590),(159,4427691511731091570722),(161,9262120995),(164,30225580726326077035724806),(166,106663836205190),(167,106664104640646),(168,50583440965664),(169,15234842758),(170,37480390031619712922959900),(171,106663970422918),(172,106664238858374),(173,106664775729286),(180,1026919682631073959),(183,3689592037711708176390),(184,1523886),(192,1035923583082487942),(193,6715403066234830438534),(195,126455515504777),(197,7969961822627082592394),(202,500916249595990120877827675837286534676546),(203,9334894759099948515467),(208,4612231017210124419128),(210,1053944579064430763),(211,1053937981860438154),(212,1053944578930204810),(214,4464575980583554121753),(215,12322906976431257542726),(217,279253966913945622),(223,1094492919501873286),(224,14362820694),(227,544983937584660512),(228,34760417753075723381891134),(229,30225285555901250278801426),(230,103916131229862),(231,34458075469069042502090770),(234,73450656103665879947215002),(236,102266796671155),(237,8929070911221921120426),(238,133053390684339),(242,968374536943911051),(244,544999332492329016),(247,136351187067000),(248,8966135553749580988598),(250,3440702),(251,197367639392326),(253,118209782366271),(255,3407934),(273,120409141239978),(277,532370438769445160685260710023),(282,3506238),(284,136904567079064),(285,136351858475160),(286,3449203),(289,1338782651207984607975840436797446),(290,3473470),(291,12618090910408166268950),(292,1414163272303001642),(293,1414163272303001626),(294,111829881547431942942285874),(295,32438948806682),(308,8296332496021207130562548075782162),(309,11585118260682304167978),(310,119860592590929),(314,2842686),(315,1504253408134668358),(316,454634856505781752285016908601761049657410),(321,8929061902373466005673),(322,32342381650910976496189482),(327,48383880839200),(328,68723436568618),(329,968376735967191175),(330,118209178165311),(333,3689727161645259980834),(341,563008784273375294),(344,16376553667),(347,14794739153262386675778),(348,1116995522328051832),(350,4243233078742872473638),(359,522480785270915134),(364,972895730301067417),(366,50583440965657),(367,968376736504209471),(368,873801143792525446),(369,8966104026902922125513),(370,50582904094752),(372,2515318406800500533300446072651808),(373,11806461176817912307744),(374,3473467),(375,977398780709625990),(376,563008783870550058),(383,7158178971597904494726),(384,7416487435122425118868),(385,1094502817254269129),(386,1032515441575152628765896966170),(387,118211527385238),(388,13356005718149586182223),(389,9187577548526832779416),(390,1094502817254269082),(393,2028466291749516073564784185065478),(394,299616854830487293131156373538),(398,12175256455500821782538),(399,1135043460169924701),(400,12175328519691929477130),(402,8670987648569556943002),(403,8634067138824709456011),(404,12618090910408166268998),(406,409869901449396250),(408,32989308600346),(409,73148720008353628869181578),(410,8634062630277010899082),(411,2170460491344738048905030718980125),(412,12987624833859011182624),(417,1630361895557636173),(418,517946946456313882),(419,130306826453197),(420,544992185666748472),(421,1139547609419407541),(422,563013732277125182),(423,846820508149126327687409426454),(424,98967724851368),(425,102816552321087),(427,1842040973782655010),(428,26599578134329822517215302),(429,1585335794216992797),(430,562998336093945885),(431,188030850195478),(432,2974031),(433,48383813730336),(434,66196141802109452939427862),(442,11437499272096421175334),(443,13892796566),(444,6899888524119080394894),(446,37782916756028488824389661),(449,117659421843481),(451,9334903784443359903912),(453,873801694353555610),(454,12470404365078758055954),(455,562165413741641321675455296180960576946210),(458,96217536315537),(460,119861130461395),(461,133055269994707),(462,133055538430163),(463,133055538446547),(464,73148498570861901555875974),(465,8633639236378512916532),(473,76472675203001665087537184),(474,1558330689328922698),(475,1932092624492609558),(476,37782621630646255813632034),(477,12618036865013211848726),(478,990912328639307915),(479,138553096011869),(481,100616052613262),(484,6774904233079173723743311811403790),(489,119310837670039),(490,138554371571901),(493,968389381894357081),(495,9150553451042148909206),(507,2434136767347830231678982132613144),(509,116009685147786),(510,940931148534630620533342248992),(514,36272091640017462015500322),(516,136354006220952),(517,819754099772031039),(521,118209782341786),(528,1117020816129319062),(544,2515266406971510306941989988876316),(546,34760011924706101771370518),(548,626472924144776597936163848386),(556,11437499272096421175318),(557,3539006),(559,34760233285634986286137366),(560,12765628834750780792858),(561,73148092724462484783751307),(562,100065290084406),(563,1139517370903298205),(565,842258351731556380),(571,100066363940918),(572,8929206034601757237383),(573,108211921663782136115421222),(576,16242229475),(577,16242262243),(584,13087727702),(596,1099011915244781735),(601,299613227610234533880162320418),(602,113261912137782),(603,873798944769237130),(606,626472924476808980763803721880),(607,100615448510550),(608,76473745605103084304244904),(614,128653061865505),(617,13825605713),(618,1425470),(622,12214984758),(628,73148683042805687247913099),(629,1491118),(631,8929210537655118815371),(632,12214992959),(633,130307833036971),(634,963870386017198219),(648,1630414672719790161),(653,986406528176316550),(665,1139544311555612853),(666,1139547610359202005),(668,1121514516997619865),(669,1121530463070650568),(670,13724918087124272185396),(671,7626493056676983223133020365422626),(672,921139219441970303187357696050),(674,118209245298823),(676,74960226922158432969752718),(677,1139544311555645621),(680,76473708765686722736128212),(681,9298262516566905512115),(682,9298276039463032750258),(684,10201727009),(686,1585317101915340829),(689,30226576949591296534921245),(695,136351656902713),(697,13355924648406880313355),(703,8412683683695116361863),(711,102814740168737),(713,14351864145614343323654),(714,27506309356490795795062810),(715,9998432544218889142278),(717,213311967100962),(718,963869287847886934),(719,14942159955973048975366),(720,15089733908562725388294),(721,224856839192610),(722,15532437764030356406310),(723,85771169087521),(724,3547451),(725,37782879880570134554337340),(726,10470162465),(727,8486321992267675230262),(728,1040432681274720431),(729,3547417),(730,1053967119656738954),(732,3547421),(733,119858981978175),(734,9298001285247925452954),(735,3039575),(736,1121523315305160857),(737,100949254004974105169363023),(738,96218006110347),(739,162184676409378),(740,873799495061987466),(744,3911160132179350274058),(745,1026919682631098536),(746,96218006110353),(747,133055538471123),(748,19109680895795185690677187267669344262),(750,932333644021956751),(751,3547447),(752,123624471422195407838773273),(753,1504258906229694538),(754,96218677100583),(755,1040438178900009098),(756,14020088512500852293692),(757,9150404784419448447030),(758,9262121027),(761,1139547611231649980),(762,15772336214),(763,15052993575241854238749),(764,3547457),(765,8929215044004330725581),(769,14942313105852063088706),(770,8929206034605582499975),(771,15052993570294320398402),(772,126453099315302),(773,1058448728716075162),(774,133050169081970),(775,819741454247182390),(776,3187019),(778,85771169087516),(783,1058448728715903115),(784,3514703),(785,3187027),(786,842270998598467723),(788,9335174031210347692199),(790,8486470663288825241734),(792,3514711),(795,3247018814125625311254),(796,3416411),(799,3514715),(801,1711436585663037497),(802,916177787583101432530488442964),(803,136348703965304),(807,846824135369770964982606528599),(808,1441184319908610073),(809,133602676686911),(811,128652122570858),(812,120410617757883),(814,981886984086847638),(817,3481959),(822,3416427),(826,4464575984982540206105),(828,15705358563),(830,873798944500670602),(831,102816485294234),(832,1058466323049701515),(834,11806195461140892614685),(835,7895994656711577985110),(836,284758551601733291994249576486),(837,96218408665131),(842,1859759),(844,34759975017706602023329818),(845,69521167673662056447795350),(846,1597584),(847,14497276099),(848,136355885326525),(851,986406528444915883),(855,9298276039463033012434),(856,76171477315281164491440278),(857,990912328974655622),(858,9187505488733838868674),(859,126456051843135),(860,1058449279075868826),(863,119857237590109),(865,8929210537655454359691),(870,1135035763588415581),(883,83572145831960),(900,824256598411174023),(905,1026919683100868776),(917,921139219441970303187357958226),(919,100064820248630),(921,102263843504186),(923,11806195462790361382941),(924,9335174032309054243027),(926,113258959781966),(928,14315123807345938333762),(930,119856029548634),(933,7822338331541016494214),(939,8929066404873044705419),(941,284757342233196325944452268046),(943,1135006073687965820),(974,1117010367815032890),(990,133605831188693),(1027,1035926881885814886),(1035,1139547611231617208),(1046,1094495120471548102),(1047,1639378441399517260),(1048,1504246261309063238),(1049,183623744045126),(1050,986394983640031392),(1052,3383655),(1053,118208238592135),(1054,118209245290641),(1055,3449209),(1056,8412692696941886718105),(1057,12215238719),(1058,100066027626524),(1060,1693419988130259032),(1061,34760011924706101771681818),(1064,1657393389530579023),(1065,3246987288378746650656),(1067,284757342233196325944452268058),(1071,14698152075),(1072,100617260572735),(1073,34759975017706604842237978),(1074,842273196279382070),(1075,8966135536155247419546),(1077,1094478076094898346),(1080,12483739711),(1081,12483674175),(1082,106664641511558),(1083,118209782169742),(1084,562999987106463776),(1085,8523220018653834690698),(1086,601708682971479263127449272524),(1087,138550679928895),(1088,139104596893867),(1089,34088887451680),(1090,1135011021960085660),(1091,3394610785512663023642),(1094,117657006293078),(1096,788223404419457159),(1097,6899906535768877908119),(1099,3514721),(1100,3481935),(1101,3449143),(1103,2892123),(1104,3416379),(1105,138547727220860),(1106,837755852756664378),(1107,30226244885683271100694562),(1109,114857251076362892229705814),(1110,11585073225236054728730),(1111,1094498968896454834),(1113,133603750527158),(1114,1094498968359354550),(1116,16980418780),(1117,3449175),(1118,3383639),(1120,1117010367546572857),(1121,1040432131183337622),(1122,9335079443522806939842),(1123,1117010367546597430),(1124,2892119),(1125,3416445),(1127,16980418748),(1128,133606032556210),(1129,10738671751),(1130,120409073827982),(1131,9597706318),(1132,837755302798901281),(1133,102814740168794),(1134,96217603424395),(1135,102816082477195),(1136,14430003350),(1137,128655075131455),(1138,56523739179596072250032191),(1140,1139547611231699122),(1142,3383631),(1143,2892111),(1144,2842967),(1146,2941271),(1147,138548934582331),(1148,1089973374874959933),(1149,138550143320125),(1150,1135035759427665981),(1151,856730678146176996341057290266),(1152,11678072966),(1154,8966099522201299533958),(1155,16711983288),(1156,136353804566617),(1158,13208332681419566997542),(1159,86321998798998),(1161,1711436585058926652),(1162,102816753819802),(1164,73148646149317541103878282),(1165,13872496542212319518776),(1166,3416435),(1167,968374537145409671),(1168,1914087023150121030),(1171,842269348726947979),(1174,120960977617083),(1175,183623744045070),(1176,1711436585663029340),(1177,1630371791766306890),(1179,1117005969499996217),(1180,10334953487),(1181,113810192121991),(1182,720660613043462279),(1183,8486470663288824971398),(1184,1693419987257720888),(1185,1089998668676251814),(1186,9187505488733100589209),(1187,136352528539703),(1188,824254950485901447),(1189,5132053817913626334644123978662043),(1191,1089970077414260850),(1192,3481963),(1194,837768498281513018),(1195,120409074057386),(1196,96218006102151),(1197,8486123844329968328803),(1198,14698438810),(1199,12416393279),(1200,118209849516192),(1201,118209782038662),(1202,990912328639144093),(1203,139104060145757),(1204,1896143544348508216),(1205,103366643826845),(1206,91819556847751),(1207,1094495120404332698),(1208,3449191),(1209,118211594215559),(1211,968389382498336903),(1212,103366643761291),(1213,136351858401432),(1214,707149264204210315),(1215,69521204589670402503540930),(1216,13872496542762007986201),(1219,1914089222441615402),(1220,73450729886136376067539078),(1221,8486326530506415587462),(1222,133055739748507),(1223,10537279627),(1224,1094477526070509718),(1225,1094477526070542490),(1226,1099011912761753775),(1228,124806851911818),(1229,1103503417425625244),(1230,106664776032399),(1232,1094495120471548054),(1233,7933045809333962743950),(1236,1094498968963555482),(1238,136905573990569),(1240,120410617782426),(1241,1094498968359362743),(1245,34760011924705551143452694),(1246,118209782096015),(1247,10268844167),(1249,11806479191216153165853),(1250,120409141239986),(1251,19109822912278910582534009236425588762),(1252,12175256455500821782571),(1254,1441220604195176480),(1256,121510666354899),(1257,981870490875019297),(1258,1040449725516931207),(1260,1139544861848338604),(1261,222108060123170),(1262,118209782333583),(1263,1099011914909311159),(1264,8929215044004330766538),(1265,1139539362880913579),(1266,202317388111945),(1267,120407261945998),(1268,120407060521102),(1270,2353044272575195520487022754652223),(1273,1544801199554494520),(1274,299612622593935916802236678166),(1275,1612355193965133894),(1276,1396146674501828630),(1277,202317388120143),(1278,102266326605882),(1279,8966176068551893532811),(1280,1585333594590093344),(1283,11678113931),(1284,1139547611231781084),(1285,118761684885575),(1286,59485042142221567771490253207658119174),(1290,851283145587925083),(1291,100616992120970),(1292,1094478076094898330),(1295,193520221151264),(1296,1666466560019808338),(1298,1089973376687325334),(1299,96217603424391),(1300,9150548933144977547322),(1301,1433743),(1302,118761685926023),(1303,9150269683578593550423),(1305,833262149740863630),(1306,1121496923670519958),(1309,891813343278465159),(1310,284758853980834210783664201807),(1311,102265387196474),(1312,120960977551547),(1313,138548934844507),(1315,396360202884530208),(1316,100616052523143),(1317,50583441104958),(1318,136353804386393),(1319,1139544861848600780),(1320,9298212923638247186507),(1324,11678113930),(1325,963883580156223566),(1326,8929061901823173116039),(1328,1053959970750283865),(1331,70428415467721786926940354),(1333,133053592027315),(1334,963872585039945786),(1335,1089954680358510679),(1337,96218677297167),(1338,1139540461855793340),(1339,284758551601751309691830812694),(1340,968376736503939206),(1341,11678261401),(1342,31133086873890827477975062),(1343,118761685459015),(1344,12214452287),(1345,119861331804371),(1346,1089973926376063130),(1349,136904567341208),(1351,56523739197617067829280831),(1352,7158183480145334190214),(1353,117659958689855),(1354,84122774093878),(1355,119861331779735),(1357,113648177682804466787369016),(1358,1058449279075721355),(1360,120410617364573),(1361,13208386729564038815782),(1364,1666466566462398514),(1365,8043618171438351753274),(1366,1094477526137757862),(1367,9298194954321929101383),(1375,101167352037529),(1376,1139547609687875765),(1377,1090000867967975594),(1378,8929215044004330766411),(1381,9187577528183787217046),(1382,788221204657979531),(1383,3800425643785433907222),(1384,1121523865061089449),(1385,1121523315305275561),(1386,1135043460975263849),(1388,100616052621465),(1389,1117025763930816617),(1390,9150548929847785488473),(1391,1504258906229694478),(1393,13355924648408021327914),(1394,118207634554904),(1397,56826413437437686706421902),(1398,124806650757288),(1399,8412557571359201657000),(1400,1135041812513841332),(1401,1693419988130259000),(1402,1099011914909573335),(1403,1094495120471548039),(1404,990912328102273181),(1405,1711436585058926621),(1406,68915671624569631903293594),(1408,1094477526137757831),(1409,68915671629080378624761991),(1412,101167351849095),(1413,120406858768467),(1414,69823878640316744065187990),(1417,1121521114201645228),(1418,1139513522210095258),(1419,1094495120404078731),(1420,13892780056),(1421,100615448510488),(1422,68915745411550324989280394),(1426,1139547611231748280),(1428,981870489935855709),(1429,98967590600848),(1430,85772108693537),(1431,8966144560948835467414),(1433,87971266158727),(1434,16711983320),(1437,1099011913835569335),(1438,8486484108109022879815),(1439,14942425704639981224002),(1442,1116994972370542650),(1443,1135043455740772441),(1444,1135020366264770638),(1445,15053106169082238533698),(1446,6863017558368784269427),(1447,3383358),(1448,1135024764043100249),(1449,1914089222441812010),(1450,136351858401343),(1452,10067492891),(1453,32989308665882),(1454,3121214),(1455,563013732276879420),(1457,235851418820640),(1459,1035911484024758359),(1461,3383355),(1462,15052993573043434962969),(1463,1135024762164027481),(1465,76473745663672971553079447),(1466,120407261847691),(1467,100616052547719),(1469,118209782218897),(1471,1094495120403906699),(1474,102264782405665),(1475,37783175023970065347510294),(1478,1117012562409136157),(1479,118209782218815),(1481,6752314571529672384654),(1482,56524034363538295227605134),(1487,1035948324442980491)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577741 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x181a011c02308f1 0x12aa1e5c3ef07e6 0xbbe25d8ad305de 0xd9e1b3842f01a5) (w 0x2e521e6c54f13b1 0x2bf21e7c19f0202 0x1c436e43ef81f2 0x168c1ab83fc8807)) (q (w 0x23bc06943fd9696 0x65e07d8196881b 0x1056078813b024d 0x1b744be89bf0c19) (w 0x4dc38081350e46 0x10664c7860c882f 0x1c8c36e8417015a 0x105e09b81350e02))) (q (q (w 0x187a20dc0ad0c19 0x23bc08e441d81f6 0xa7a214c36f00ca 0xdbc032444d86ae) (w 0x4b42ee8126889f 0x2bc46f85c888a3 0x1c244c5445592be 0x1176580811e88af)) (q (w 0x85a236c37b1675 0x44c213446f896e 0x19e403b88af0512 0x39203bca1903ae) (w 0x219c03b44719192 0x78c0e5447f8cf2 0x72e145851d0a2e 0x85a24fc52f1301)))) (q (q (q (w 0x60a22ec0bb08ba 0x205a0c1c88502ba 0x3a2252cb7301ee 0xe1408a44a7870a) (w 0x12e62df810e896f 0x13160e08ac10b39 0x69e0d3805909dd 0x1d6c42b806116b1)) (q (w 0x135e2a6839c89a3 0x2420d2c1a70349 0xe14044409181f6 0x13661c2810e834f) (w 0x7d226dc0b91449 0xb4c24e44e7847a 0x139e273851c85a7 0xc1228fc1c50365))) (q (q (w 0x18c411a4305886a 0x14c610f81b28a53 0x223208cc3c90231 0x9121e4c9bf131e) (w 0xf2437a4547930e 0x1b4409a8717026e 0x153e218807e8a9b 0x1daa2bcc9510489)) (q (w 0x198c122457b89fe 0x16265b680d28b0b 0x73a2c8c431143d 0x80c10381e1011a) (w 0x116c2fc85df053e 0x1cfc3f4821b0b33 0x2a4c12087850a9a 0x1fa42cc45bf81ce))))) (q (q (q (q (w 0x1666120854d0e7e 0x172e2a683e1089d 0x15d43fa84ad10a1 0x192433d85cb102e) (w 0x13ec3ea87ef169e 0x16fc2cc88c10a02 0x39c3b587850fe2 0x2a4c5a745999526)) (q (w 0x15c429686428b7f 0x86c2fa87ef09c6 0x1fd42df86a51182 0x10ac1918af88b9b) (w 0xd6c03f87e70e2e 0x25142e587d50a9e 0x39c3fa85cd07c2 0x23043f5854d0f6a))) (q (q (w 0x19243c2821f0dea 0x14043ea43238b7e 0x153e3b585cb06b7 0x1fb22e5c5010ed5) (w 0x20bc26282bd0b82 0x168c2c6867704fe 0xbf417a89fb09c2 0x1f541b7806507ee)) (q (w 0x10ac21c843d0b96 0x1ecc39f87e901ce 0x8741108a930a9a 0xc8c2a785770cf6) (w 0x1bd42cc85bf0c92 0xc8e4608785043e 0x15341918a1f06b5 0x1c5c2df86490ed6)))) (q (q (q (w 0xc8c1e486d08647 0xc8e3c2821f0dea 0x5540fa81e10b49 0x4145a785ef053e) (w 0x9042a6873f0fd2 0xe04301435b8aee 0xcb4069808906e6 0x1f9c0ff86390866)) (q (w 0x6ec12d80df01fe 0x276c0fa889b0406 0x192414f826104de 0x1ecc39f87e90bde) (w 0xc8c1ad87170a9a 0x39c3c28a930b32 0x1052196ca93169e 0x1c5c36882070142))) (q (q (w 0x17bc22d89c30bbe 0xc8c19687f5169e 0x39c3c2854d1526 0x1fd421f88aa8647) (w 0x11d42a0432d8e2e 0x205c2e087f10fda 0x9fc13d854f0b3a 0x1a4c1e4832d0aee)) (q (w 0x8042d186f50da2 0x230410f8221043a 0x39c130829f0436 0x1e142a6873f0fd2) (w 0x19242f784c30646 0x2a4c0fa823d0d4a 0xd6e34387f08647 0x1634215850901a5)))))) (q (q (q (q (q (w 0x76c0c884cb09c2 0x2a4c12289510a9a 0x58c1e641db81ce 0x1dac1ad81da8703) (w 0x7520edc4c30702 0x14d411b8399083e 0x17cc2a186790a4a 0x153c0ed857b102e)) (q (w 0x39c261876b0fd6 0x17dc1b882e483ab 0x9bc4ed85a30c06 0x71c14f83ed07e2) (w 0x1cfc3f487f31182 0x76e549854d0f66 0x19211bc58905b9 0x17dc16ec37307e6))) (q (q (w 0xa7c13785a3046e 0x76c0ea86f5043e 0x15343d9873f0fd2 0x19242f78a930f0a) (w 0x1c409141d58646 0x6cc05080f10276 0x87c14f815503c2 0x75438b83c90dea)) (q (w 0x1e142a6873f0fd2 0x2a4c073876b0482 0x39e36885770bde 0x113411b82dd07f9) (w 0x1b441e486f5043e 0x39c3fa832d09c6 0x15343d9873f0fd2 0x17bc2618a930f0a)))) (q (q (q (w 0x2a4c5a786a50c92 0x39c27d87ee81cf 0x188411a40e78ed6 0x75618b854682ab) (w 0x76e1d7841f0731 0x1df211bcb5d0b01 0x181a137c28b06a6 0x1e3214fc3e307ca)) (q (w 0x170a16ec7931282 0xda4303432382aa 0x2324123432d86da 0xb921adc3e900ca) (w 0xedc11a4369887e 0x99c11b436d85ae 0xdc627f8056846f 0x133a1d7c31709a1))) (q (q (w 0x8843d543b78af2 0x15f41d5853c8793 0x2d3c3528267046e 0xfce1b7879a879b) (w 0xff614080f104b9 0x25e220ac28112d5 0xdbc0d6443d8346 0x13fc4ad8656835b)) (q (w 0x12e428e444d89f6 0xb5c32c8745070a 0x6ec27f844d0c12 0x21d415682af0142) (w 0x1834280873d097e 0x1f52226c90103ae 0x1f843ef87dd049a 0x154c18544b98fae))))) (q (q (q (q (w 0xe6c1d685708987 0x2c2c088439b95e2 0x4460fa88bb02a2 0x1132262c2d709b1) (w 0x3d457e444d8172 0x1dcc53b876c81eb 0x133e3bb876b0eea 0x133a1c1c3830dd1)) (q (w 0x2f428080a10376 0x2bc05e838303ae 0xd6a267c4fd0a02 0x1dac3b6836f026e) (w 0x2843b486e90eee 0x75c26780af017a 0x67c03a81b886b7 0x1134108835b099f))) (q (q (w 0x4dc50a844486b7 0x1346374876b0706 0x13ec21e87770eda 0x2f405081d706b6) (w 0x24b21adc44d015e 0xbbc048839b0986 0x8340e88907173e 0x120c05780050422)) (q (w 0x1b0c27780fb09d2 0x11341ad81d7017a 0x3ec1ad8463079e 0xbbe22681d7017a) (w 0xe721adc43305c9 0x8cc545439b8762 0x11c403f43cf920e 0x11c61b78a5a889b)))) (q (q (q (w 0x130e0c289150ba5 0x37c07886990e15 0xdda26cc28b0ec6 0x1db22a3c25b041a) (w 0x4dc2a380ff09b2 0xe437483830ed6 0x151e145876312be 0x1dac26c8a7b0705)) (q (w 0x1c2c49d813508ba 0x3c43b68a171202 0xa2c3b180ff01f6 0x13f402b454f8ed2) (w 0x1f409680b905de 0x1d8c2a3854f04b6 0x151e3b487770516 0x134626880a108a1))) (q (q (w 0x21d22a9c0af06ed 0x7ec43b8479032e 0x103c2a984d1052a 0x1d8c14087770ece) (w 0x1ec43a44798516 0xa540fd8877032e 0x1b0c50b845080f7 0xa2c3b1876700f6)) (q (w 0xa0423c876d0aa6 0x136203dc28b0ec6 0x7ec4af876b0706 0x3fc129854f0eda) (w 0xa04385813500f6 0x1da414587630a8e 0x1dc094407b8eee 0x13f403b419780b2))))))) (q (q (q (q (q (q (w 0x4a450b89ff00b2 0x2c544c981ab025a 0x1d8c50c81d703f6 0x1ec3b4807d0516) (w 0x5fc27c867880ef 0x285c480899108a3 0x1dc07f80fb115e 0x1d8c03d81d703f6)) (q (w 0x22ba03bc7690516 0x75c4c881fb08a2 0x1dd423a81ca80f7 0x1ba447d80e309f2) (w 0x1d84394821512be 0x1c2c3bd84350ede 0x13e43ba40e3870a 0x38c0dd851d08ea))) (q (q (w 0x190431d85b9047a 0x18143b583850112 0x4ac097877b086a 0x1c2c03d87730eee) (w 0x285c480807d01e2 0x37c07f876d01f6 0x13f414587630ec2 0x1db41c18b8680f7)) (q (w 0xa2c3b1850f0d86 0x2f43b580a10ef6 0x1f4094812f142e 0x13f423f40e38ec2) (w 0x28644ff81ab00b2 0x4a407187771326 0x1d8c05e8a1700fa 0x154c1bb87610516)))) (q (q (q (w 0x1d843b4807700f6 0x1ee2808077851a 0x2baa03ec0790e79 0x5ec10c825704a6) (w 0x11bc03e812d0e7a 0x1dc145879b0f62 0x1dc46f807b1502 0x1f6145807b0f36)) (q (w 0x235c14589270f35 0x2a0403e80b90e7a 0x67c449807b00ee 0x1f405c873d01f6) (w 0x1dc540807b0f36 0xbbc10b40778516 0x1f657688d080f7 0x75c4c981ab0986))) (q (q (w 0x26ca071c1f3030a 0x72e0a78153055e 0x38c50c437790d6 0x38e0eb82150432) (w 0x114603b869509a9 0x53223cc07709a9 0xabc23c817b01f6 0x86407184511366)) (q (w 0x2f4482445183ae 0x16f407d80ff0172 0x75c0b1827f04fa 0x2654254818088ff) (w 0x57c0fc81cd0562 0x107402881968563 0x31a0cbc99303ae 0x65c0e540c780ee))))) (q (q (q (q (w 0x3fc48241979326 0xac4063819701f6 0x11fc0eb80b9017a 0x2e41bb40c788a2) (w 0x31e22880c700aa 0x1fa0cbc3e71091 0x1ec10942b187ce 0x114605c812c80f7)) (q (w 0x134607f847f80f2 0x5de0bb823100f5 0x174a1bbc05506ed 0x2dd432b407d80fa) (w 0x11ae07d846a89b3 0x5c22a3c5430a49 0x1a7c0c54387870e 0x12e02580768317))) (q (q (w 0x15fa193c3bd064d 0x3fc27443bd857e 0x153e145873689d3 0x299a2a9c69f12fd) (w 0x27b403b45798d3e 0x15fe53e80768af7 0x1da2c4c9f500ed 0x51c2e84599959e)) (q (w 0x8de14582368b4b 0x1da19bc33700ed 0x3ec02345bf938e 0x170615385d8808f) (w 0x2b4206cc13501b1 0x8c410b84ab07a6 0xf4e25d817909fa 0xef22e1c55700ad)))) (q (q (q (w 0x11744b043bd8586 0x130611684c088bb 0x135a231c10108c5 0x100457b44d78a86) (w 0x17360568a268b97 0x243a25dc4bb0cf1 0x9ec57645cf81e6 0x404312427b84fe)) (q (w 0x45428a8ae28ba3 0x203c00085868a2b 0x1f9a249c4950926 0x46608c811d167a) (w 0x287c1b7864911da 0x2d4421886f68bb3 0xf0403280d307d2 0x17765a786488bb7))) (q (q (w 0x8a43d543398672 0x55441945f18dda 0x17de13a81148beb 0x1c4a2feca511005) (w 0x23a42f98a090362 0xf261e4877c8bff 0x24dc3ee8af30fc5 0x18161b187e28c03)) (q (w 0x184e2f981b11411 0xd8657183610249 0x1eb230cc4310fc9 0x187e47b870f04e6) (w 0x1f5a074c37b01d1 0xb5c02d46198c32 0x190e09d8b768c6b 0x178a32ac4fb09a9)))))) (q (q (q (q (q (w 0xa9413c46618c42 0x18d213cc831067a 0x56a19ec44f1192 0x4ac09480ad01fa) (w 0x92402285a48ccf 0x2c044c446698496 0x19be5ae89128cd7 0x27da13ac27508c1)) (q (w 0x26b2338c2d708ea 0x19de08586738a86 0x1a0e280835508f1 0x48a00dc01b0939) (w 0x5420f7c12f03de 0x165c031449d8d7e 0xcec1a084c880c7 0x2cd40f9810a8677))) (q (q (w 0x42e2f988170ce6 0x1e920f9c1350dc5 0x1e3a1a0c7a708ea 0xf9c14745978b5e) (w 0x22140d884de8b5f 0x42e309810a8363 0x17ce0798b3313cd 0x90a339c0b31469)) (q (w 0x1a1e0f1808d811a 0x22ba34fc0bf12ed 0x142411b46a383ae 0xbf409f450985ca) (w 0x1aee294810e8d53 0xd22184c66d0611 0x2e430a46bd87ce 0x2bd4350825c8c2b)))) (q (q (q (w 0x1a861cb8425116a 0xb041fc83930aa5 0x1924476883087f3 0x1b3e44f80ca8d87) (w 0x16aa2f4c5e90ef1 0x13fc42146d1886a 0x3ec0e685bc8e07 0x264405c8a1706ee)) (q (w 0xa120e6c87303ae 0x16f40c881f908da 0x75c02a80fb1326 0x5fc4808077062e) (w 0x10d423e8775039a 0x13fc38588730eee 0x736381857708e6 0x1ddc0eb81fb0d45))) (q (q (w 0x73427f828590e6 0x1dd20e6c40f0e06 0x1dac1c284f70b56 0x1c2c21a88fb00ee) (w 0x7362bb81cd09fe 0x85c0bf89dd14f1 0x21cc0e68039017a 0x13c20e6c70309fe)) (q (w 0x21c4236c3530276 0xc6407545ab839a 0x22c44380a3014a 0x3d2045c385088a) (w 0x2c342f3815d0336 0x22a052c039017a 0x49c3bb812f0706 0x41403b828b01c6))))) (q (q (q (q (w 0x1cc37487290eca 0x3ae3b5887301e2 0x3ac50b898f0d89 0x1d9c3b88873014a) (w 0x2962d581cd09fe 0x4a42e280790e65 0x73603c8a4881eb 0x1b22052c4310149)) (q (w 0xa2c07787330c86 0xa2c22887328633 0x21c414589fd0632 0x2e14536844c888b) (w 0x28fc09180a1015e 0x1d40e082d70862 0x21c418c844503ca 0x29403b828b0f4a))) (q (q (w 0x97c17780568247 0x3c4002819f11ba 0x22e1f4808a8633 0x18416f84310bb1) (w 0x13ec093812f025a 0x103c052812301e2 0x10c44dd444580ee 0xb5c32b860d062e)) (q (w 0x266425f84fb0d46 0x1dc22280a10172 0x294091831905be 0x22c3064445881e) (w 0x17b43518431026e 0x266458d84bf0286 0x1dc145840f0172 0x16ae547825e889b)))) (q (q (q (w 0x206a236c46d0245 0x10c409b808b01c6 0x1fb403b828b089a 0x1bf4052874d0f82) (w 0xb7c18c844500e6 0x41409180f108da 0x24e405a4123814a 0x9cc368404b8096)) (q (w 0xc2430d40b580ee 0x11d40968061024a 0xc2603b831705ae 0xc6610c817b11c9) (w 0x2d2222c2d71375 0x1a8c32b860d070a 0x103c4cc84bf09f6 0x2e5205ac0b905be))) (q (q (w 0x113603a819f01f6 0x48c22680b50c29 0x1a3431f80ca816b 0x195c1268385062e) (w 0x6ec304888d0c1a 0x96c0b38b1c8197 0x13ec065825f0b7a 0x113616f807701c6)) (q (w 0x264427d80cb0631 0x29403b844d11ca 0x2d42bb82df0246 0xde418c40cb886a) (w 0x32c226c07902f6 0x32c03c812d016a 0xc2439040cb816a 0x1c5c071872309f6)))))))) (q (q (q (q (q (q (q (w 0x232236c71f05be 0x145c28e80410a6e 0x8f40928ae3021e 0x18ec44c89511176) (w 0xc5c23a81150c7a 0x13ec3918721070a 0x11ac008817b1322 0x1c5c16b846d01be)) (q (w 0x32c38f87070e22 0xa2c16f80b511be 0x48c052828d00ee 0x244c5b186ac811b) (w 0x9cc09780b580ee 0x211421a84fb0f1e 0x48c146808d06a6 0xa2c55580b4811b))) (q (q (w 0x15dc046861f081e 0x1e9a05ac12f0246 0xa2c04680b509f6 0x10a4030812a816b) (w 0x192445e80e50142 0x48c55588d900fe 0x1e940e082d7081e 0xa2c5368077014a)) (q (w 0x23443880b5171e 0x41c062810e8197 0x190431d85b91176 0x3161c2884b0112) (w 0x32c43880af0cb9 0x103c091808d016a 0x23400f8872811b 0xe1434d876a803f)))) (q (q (q (w 0x2d603b835506f6 0x7e0468a7b003d 0xa24344843d0ee9 0x24041d0815d0ed6) (w 0x6ec0e8816b0302 0x2d410a82171612 0x1dc1aa840f025a 0x143c439877309d6)) (q (w 0x160427084de816b 0x18ac3ba88cb0346 0x12c0878311062e 0x285c3b582d7070a) (w 0x13ac03b80a1052a 0x15dc47d88730ee6 0x1204046870b086a 0x10f2065c0a50a1e))) (q (q (w 0x1dd452c80510362 0xe1402583090622 0x115c01c876b05ae 0x1204065812d016a) (w 0x1dcc27580770a1e 0x10d42bb8873014a 0x19f2025c08d0e16 0x264c07186790346)) (q (w 0x1d9c2758777050a 0x103c02580b590e6 0x2432025c08d014a 0xc140b5876b0cbe) (w 0x194c4c8847303f6 0x1dc2078777050a 0x23ec38580a50ee6 0x12c07d8a1701be))))) (q (q (q (q (w 0x234275857710e6 0x1dc16b80c48197 0x1dac01c845c818b 0x3ec48080cb018a) (w 0x1ba4098804b01be 0x1c2c47d8435003e 0x2943b984eb0aee 0x21da00fc08d10e6)) (q (w 0x1dac05e83a10046 0x143c275807706aa 0xbbc2f44023816a 0x1dd454e841d04c2) (w 0x111431583171196 0x13ac0508a17021e 0xe1403b877305ae 0x7c07880b50046))) (q (q (w 0x103c052808d10e6 0xf0421880eb0862 0x21cc00f80f10046 0x103c052808d09d6) (w 0x12e34983cc803f 0x132c14885a30a26 0xbb44a884e304d6 0x99c5af845b0b52)) (q (w 0x168c025408d8516 0x13f43f1404b8516 0x29631084c71062 0x167c08e801301c9) (w 0x1044049831d071a 0x2074052851d1266 0x181c17b82fd0962 0x188440887cd0eb2)))) (q (q (q (w 0xbb44a882350c62 0x2d7c1d581ff123a 0x138c11b828b04ce 0x189c30b87ab0326) (w 0xd0c23a813e8127 0x254428580930566 0x12c2d1823705da 0x1d644ed87ab09c6)) (q (w 0x14043f140939022 0x22b404982ab065a 0x168c02584d5038a 0x20443e68759011a) (w 0x2d7c1d5845b0b52 0x138c11b828b04ce 0x7ba046c7ab1046 0x8145ad80a101be))) (q (q (w 0x8740de8779139a 0x116c2ef85f9011a 0x2363d582670516 0x1062036c06d0dbd) (w 0x1f2c54840939076 0x296146879108a2 0x1622062c8df0c19 0x4b2065c22907d6)) (q (w 0x17443c8867d0806 0x97c3e58777051a 0x7c3ff828b0f52 0x19f410c40eb9052) (w 0x1ddc3c8819f02e6 0x3ac58a85d3051a 0x203c12d825f0356 0x3ae14587a90f96)))))) (q (q (q (q (q (w 0x1ddc54880790149 0x94414587a90f96 0x296075828b0f52 0x41e41380cb0e01) (w 0x31403d80a1015e 0x206c20184511466 0xb7c0b987f109fe 0x253c14687770f22)) (q (w 0x29412e81ed04fe 0x296075828b0f52 0x2bc17781071035 0x1fc406284ff0142) (w 0x1ddc3c882df09a2 0x3ac14587a9051a 0x294414801f0ffe 0x18342018948814b))) (q (q (w 0xa3407d87770f22 0x29414587a904ae 0x183405c8318818b 0xa3407d87770f22) (w 0x314052828b0f52 0x3e409d838a814b 0x10b41b58606818b 0xd9c1e58151051e)) (q (w 0x1dda075c235112e 0x3bc2e2410789f6 0x4e44ac860d0247 0x19c36e413f8eee) (w 0x67c3ab825f0422 0x19e30680fb0eee 0x25440d83bb0fc1 0x7840e784ff0a02)))) (q (q (q (w 0x1d5410f82051106 0x18c40508777101a 0x29422d85df046a 0x2ec38087910fe2) (w 0x9043bb841b1476 0x19c00e802b000a 0x14043bb401d882e 0x256119821480cf)) (q (w 0x1ffa0d8c13f0e01 0x4ec03889e701d6 0x1f243aa85a30dba 0x23e43bb80a5101a) (w 0x1f8447c81b10482 0xcc40f0824100ce 0x4d41ad4067849e 0x29bc04987f08363))) (q (q (w 0x1c8c147813f0276 0x105c05282e50866 0xb434540938dba 0x3f43d4860d00ce) (w 0x37c20b87771482 0x4741888061084e 0x91444c82cd1066 0x105c05282e50856)) (q (w 0x27ea033c0930ffe 0x139413b83430932 0x2640e18096823b 0x183401e859301c2) (w 0x110405e80bb0f22 0xbd416d83f70e82 0xe9c40687c90eaa 0x2843f887e10aee))))) (q (q (q (q (w 0x183200ec01d0f52 0xc4421380bb01fa 0xf5c1bd801d1066 0x116c3f8806707ba) (w 0x155c215828f07c2 0x206c28087e1023a 0x1ddc04987ff09fe 0x254420b82e51042)) (q (w 0x2d3c33d82451132 0x2b142f1401d814a 0x14d43f0801d0782 0x1ddc27f85011036) (w 0xa3c1f082451132 0x105c05282e50856 0x154200ec0930ffe 0x203c18884230722))) (q (q (w 0x29fc419403d89c2 0x19ec56d89fb007a 0xf841228899169e 0x24c3ff82e50856) (w 0xfd438083e70fe2 0x105c052828f104e 0xf600e877709fe 0x11044ed82270d09)) (q (w 0x2b6c28684e50c06 0xfc401e87e109fa 0x1f243aa801d104e 0x2d3c33d85ef101a) (w 0x29414782e5074e 0x15dc4108093082e 0x2d7c0f38882803b 0x2d2c01ec5a306ae)))) (q (q (q (w 0x7441482ab05fa 0x20343e487551042 0x105c05282e5051e 0xf9c0e3401d820e) (w 0xdbc28087e080cf 0x170a00ec01d0eee 0x6ba049c17b02fa 0x1a44395409782aa)) (q (w 0x1a5457a80008133 0xc4c41840a58a02 0xdb408783e508d2 0x8d4318862105ae) (w 0x1b9c050828b0022 0x1c4078812b170a 0x1be437281230baa 0x1ba4097855903e6))) (q (q (w 0x1c4572812a81c3 0x1bd4083c6e90246 0x7cc2ac812f01c2 0x1bf427f86e881c3) (w 0x175437440e181c2 0x38458c86f2823b 0x1bdc079811c81c3 0x4bc2ac81f301c2)) (q (w 0x4fe295801c823b 0x1b7a0a4c1490491 0x6ca0aac4f5027a 0x1e4c0aa80b10ade) (w 0x171412f81bb1326 0x1e4c14688df0142 0x1b40dc41559326 0x1e44b681b880db))))))) (q (q (q (q (q (q (w 0x1f3c12f815510ea 0x29ac0bd806c82ab 0x1b6323825d02aa 0x1d5c03a8b9311bd) (w 0x1b612f815500da 0x24620bec0710259 0x14a402d41c388c6 0x73e00f87ac80b7)) (q (w 0x7460e2821d0cd1 0x720f0c0a10365 0x143c0ee41ef872e 0x74e0e9801c83bb) (w 0x720f9c5270039 0x11f400e42378a4a 0x93e28784828483 0xe72128c5230039))) (q (q (w 0x150c00e426b8a1e 0xa261c9801c850b 0x7214ac50f073d 0x75c00e42b38a42) (w 0xb6e4b7801c83af 0x72176c50f0901 0x26a400e42f79366 0xc26357801c860b)) (q (w 0x72189c6530039 0x264400e432d93fe 0xd4e3de801c8663 0x721adc82d0039) (w 0x143c4f040f781ee 0xfe01f801c86d7 0x72171c2e30039 0x143c51241f183e2)))) (q (q (q (w 0xe2e287875686db 0x26321c6c94b0039 0x23a400e43918a1e 0xe5e4ca801c8727) (w 0x721cec5550039 0x2bd400e439f95ee 0xf2e580801c8777 0x721e6c9df0039)) (q (w 0x2cec00e43d7955a 0x1046592801c8807 0x7220bcb170039 0xc3400e44199342) (w 0x106e597801c861b 0x2b0a21ec54b0039 0xc0c00e44458a1e 0x114640b801c8607))) (q (q (w 0x7222bc5330039 0x1ac400e445d915e 0x11b6287864e88d3 0xcca23ec4a90039) (w 0x2dcc00e43338a1e 0x120e25e801c8903 0x7224cc6290039 0x143c14144a996fe)) (q (w 0x118e28784628507 0xe8208fc50f023d 0x143c02343a18a1e 0x12c628784ee808f) (w 0x72000c0010039 0x30c00e405580aa 0x6fe0df801c8187 0x7225ec87d0039))))) (q (q (q (q (w 0x143c27444c79166 0x136e28784da8997 0x72270c50f1285 0x143c0d244e59326) (w 0x13a62878918834b 0x7201ac0350039 0x129400e44ef8a8e 0x13d650c801c894b)) (q (w 0x72285c50f0bf5 0x143c25c40c7818e 0x1f603e801c8973 0x720e5c1cb0039) (w 0xddc00e40e381c6 0x14362878a8486ef 0x72289c50f0bad 0x143c1cd45218b96))) (q (q (w 0x148e309801c8737 0x72292c6770039 0x19ac00e45278bfe 0x14ce2878a5c8a57) (w 0x72085c10b0039 0x1a8c00e43f987f2 0x151e350801c8a87 0x72052c0a50039)) (q (w 0x143c0e1401d82aa 0x70e1a581dc82ab 0xacc0b4827f04b1 0x1a5421e838d0926) (w 0x6de14481b70a02 0x13444385bb02a1 0x4bc06f8293036e 0x5ec03c80bb0256)))) (q (q (q (w 0x144c1bd83e102ea 0x62c2a280ff12e6 0x21fa0bac005005a 0x1b4a0c5c5bb003e) (w 0x23f408181b7835e 0x40e11a86211106 0x8404f80db0436 0xef41ee853b059a)) (q (w 0x4bc0a0818b0802 0x2ec095829309a6 0x3fc27d84ff00f2 0x14ea0eec5010a8a) (w 0x10041de85350e72 0x151407f82930282 0x13fc03c80bb0256 0xace33981408513))) (q (q (w 0x5d4159828903b9 0xa4c03c80bb0256 0x28b4200814083bb 0x2ec095829303ba) (w 0x6dc54d41dd80f2 0xf7401080db0436 0x14b404f849d07c2 0x18845a7869709a6)) (q (w 0x9ac1cb4021846a 0x162c5278253058a 0x84300409f89f6 0x12741f083dd059a) (w 0x1404004809f0a5a 0x13ec27f8b4f0d2e 0xa3a010c04d0856 0x134c0108a2d07c2)))))) (q (q (q (q (q (w 0x140426982e50a02 0xb34081402189e2 0xe441cd83dd013e 0xcc44d1821b01a2) (w 0x504010821705be 0xa4c00484d303ba 0x1e405d812b025e 0x151407f84fb0a02)) (q (w 0x95c2a4402182ea 0x27e10b891f03d6 0x278c21e839b07bd 0x3460c5840b13b2) (w 0x1c1ef826b0879 0xce206dc8cf13c6 0x34606880db009a 0x9540688033031d))) (q (q (w 0x27c11d81b90332 0x1a5409782930842 0x3fc27d850109fe 0x841ca81750a8a) (w 0x27e03c80bb0256 0x3462b384d707b1 0xe6c0c7856b1459 0x3464ec839301a2)) (q (w 0xf8413680e907b1 0x1340c5815105ca 0xcc06840db8a02 0x95406d8381000e) (w 0x13ec34a80df0332 0x151407f82930372 0x4ac11c8175025e 0x841ca809f00f2)))) (q (q (q (w 0x5d42a283790176 0xde448f400780f2 0x1e42a28175000e 0x8618b8514800f) (w 0xce3c3801f0f29 0x27e00f843504e9 0x4fc205837b0bed 0x1cf418b80df037e)) (q (w 0x140427d865711b6 0x55c0ad887502a6 0x34607d800702b2 0x36e10f81311105) (w 0x2f457288650816 0x3fc280846b0742 0x56413080d102ae 0x13fc00380fb02b6))) (q (q (w 0x1c170887504b2 0x36c57240d181f6 0x11ac12c82610076 0x219414680d1055e) (w 0x36e00380fb12c6 0x3a6050853115c9 0xa3406d81bb0076 0x258c06882af10ca)) (q (w 0x8201dc0fb000e 0x9140d9863f12a2 0x284572821f046a 0x64412b88e1027e) (w 0x236c39e80df0076 0x54c28084fb0cae 0x219414680d1055e 0x8600380fb12c6))))) (q (q (q (q (w 0xedc23a84ff0c11 0x8418b850d0322 0x1c280873d03fa 0x1a9c286403b851a) (w 0x84003803b0e8a 0x3a4470403b83fa 0x53a068c1bb10ea 0x34412f813f055e)) (q (w 0x54c14680210076 0x13ec32b403b800e 0x1cba01dc0070076 0x1c01d80d192c6) (w 0x60c2c180a48077 0x1c0f7892d0226 0x7941c585c500ea 0xec0cf825d04be))) (q (q (w 0x82436340a58042 0x6e40b581f51136 0x1d40c58183131e 0x6ec05288df0142) (w 0x7940cf825d04be 0x1e00380210076 0xa3435b81ad0dd5 0x742b7888300ee)) (q (w 0x1a540058a33094a 0x3428084ff0926 0xe2c2e2812f0162 0x1d413080a50cfe) (w 0x1c13f81e511be 0x8401d819f04ba 0x238446e814c800f 0x11d45a9401d8a8a)))) (q (q (q (w 0xf9c4004021848a 0x135400f876c8077 0x73c3cf40a58ef6 0x12bc55140db8516) (w 0x40e0af84c081d3 0xd6431785051241 0x28f418b863505ae 0x38609b80e0829b)) (q (w 0x6820abc3630f35 0x4d40a841598ade 0x57e003884282b7 0x1df40bac0070ec1) (w 0x165c0a6418b8516 0x13ec27f878f0f1a 0x1e1c1c2807707c2 0x13ec1c584e8829b))) (q (q (w 0x1df40a6818f81fe 0x39c03b83550516 0xa2c3be81751086 0x53400384d4829b) (w 0xa3c113856282eb 0x1e243c9888302a2 0x5341f0877f0e5a 0x1c3409a877d04ca)) (q (w 0xa3c112829a836f 0x1dfc39687891106 0x10e409a826507c2 0x1bac386877d029a) (w 0x5440ba81b70802 0x1c340a683e1026a 0x6de09a835c82eb 0x14420dcc3630f05))))))))) (q (q (q (q (q (q (q (q (w 0xb0427e836b0b2e 0x142c3c0878b0892 0x6fe12289510f1e 0x71c0e7c2270535) (w 0x1e0c27c81bf0f26 0x1cb43c48065089e 0x5d40a683e10efe 0x10cc3c384390856)) (q (w 0x4d40a685dd0e1a 0xf840ad41758e1a 0x56e386814d02ea 0x1e5438683e1036d) (w 0x1e4a0a6c14d02b6 0x14a4123415982b2 0x5661f0815882b7 0x1c320bac3950ec1))) (q (q (w 0x24f439741b7826a 0x174097810d821a 0x2a5406a41bf836e 0x6dc02e812f037e) (w 0x356232812f0102 0x33e06a80cf02e9 0x4bc54a810d01ad 0x2040db805d019e)) (q (w 0x4a202ec465025e 0xc40db812f0c1e 0x176363846500ba 0x17602e81370dd5) (w 0x90a040c56f05b9 0x10c417240cf83c6 0x35e09a872481ab 0x1c92086c1350e1d)))) (q (q (q (w 0x5d617285af171a 0x6610280190405 0xeea0dbc1350e3d 0x27dc42484730a5a) (w 0xd6c25e82cd0f1a 0x210404041bf8f16 0x110c22381bf09ee 0x192441c87810f16)) (q (w 0x10ac03f864d107e 0x18d2040c79300ba 0x22f41b7838f074a 0x1e4c2b78036837f) (w 0x1741f088410d6a 0x1e2c1dd852d0f02 0x109421589b10cf2 0x1b0c069403783de))) (q (q (w 0xb343c1805d06de 0xc4401b835b05c6 0xb6c4d882cb0856 0x7bc3c08305084a) (w 0x24b201bc78b0cf2 0xda0eec1f103de 0xe7c25e872f0d02 0x7bc3c089b10d6a)) (q (w 0x3fc0f1c78b03e2 0xd4c0f881ef0612 0x12ac424878c83cb 0xc0c1738793107e) (w 0x1fc46284ef0c9a 0xe7c4b983e103ca 0x1e0402e81010e5e 0x14b43c581f103de))))) (q (q (q (q (w 0xda03fc42b0776 0xac1f084ab0102 0x106c186839f12e6 0xd4c0f183090f16) (w 0x105c2a3402b83de 0xd4c0f1802b0e5e 0x1d82015c1dd00fe 0xc72015c02b0d2a)) (q (w 0x165c01084c90326 0x25943be84fd0f1a 0x103c0a682cb075a 0x1e0427c878f09c6) (w 0x7fc336842b0f16 0x10dc1b987410c22 0x1741478151067e 0x1e241aa807707c2))) (q (q (w 0x272426440378efe 0x1dc3c685970042 0x1d0430884e30f1e 0x1dfc3c482f309fa) (w 0x13e401b878f0f06 0x19b4147833f0f06 0x1e1c0a8843703fe 0xdbc02e83e110f2)) (q (w 0xde1f0805d051e 0xdbc03fc4fd0f05 0x20602e83e1051e 0xa3c1b784f90f05) (w 0xb3a0c9c05d07c2 0x2620eec37f0756 0x7742208603070a 0x1e241b981930b2e)))) (q (q (q (w 0xcfc0a681050efe 0xf8402e828f02a2 0x39c2ab81f5047a 0xdc3c587810d6a) (w 0xbec16940378102 0x157c0ef84b28103 0x11042f581a10a32 0x1e342cb81dd0102)) (q (w 0x4143bf872d0f12 0xa3c0a8833f029a 0x25c441f83e100ba 0x2063c981f5047a) (w 0x9bc09c815f0811 0x2660a6828b0efa 0x22c35c84f312cd 0x1bac42180f107fa))) (q (q (w 0x26435a894501ce 0x1dc019877d0502 0x1743bf872d0516 0x534082878b0f02) (w 0x1e240e7408b8f0e 0x10b4147877f0e5a 0x22c0a880370f26 0x2663c3805d07c2)) (q (w 0x1a40f482fb0629 0x1dfc39687890132 0xdc3c9842f051e 0x1741f0808b02a2) (w 0xbec220408b8f0e 0x5642b7891b00d2 0x534082877f0f12 0xa3c19f81f5107e)))))) (q (q (q (q (q (w 0x1e4c02e83e102a2 0x1fc27c808080d3 0xdc045840f06aa 0x1e0442080e70372) (w 0x1a402e83e10f16 0xde045840f006e 0x63c42140698316 0x1dc3be835500d2)) (q (w 0xde04580370516 0x1e405d84770255 0x532034c14d0ec2 0x48c068407f88ee) (w 0x1d840a6806900fe 0x2a54307812c80d3 0x4e4091895909ba 0xafc0a68069080e))) (q (q (w 0xde3b08037058a 0x1db2034c05d0371 0x22f4096832901fe 0x18dc32480610142) (w 0x4dc1b7844f0852 0xfac166807f88f2 0x5e40c6877909c2 0x1ba4275876b0462)) (q (w 0x21ea040c4d512be 0x2045778091142e 0x1382040c4eb0ee2 0x113c166864d12d2) (w 0xfac23c813700fe 0x1ec3bc807f8452 0x285c374809102f2 0x1dac0408b0d015e)))) (q (q (q (w 0x20627f84eb0ee2 0x12dc32b83170e79 0x1ba2045c0df11b6 0xf4c057877900fe) (w 0x1434577812d02f2 0x93c0d2895702aa 0x11e41aa876b0ee2 0x20427f80a501fe)) (q (w 0x3f4399407f89ee 0x8627180208103 0x1bec07083e90679 0x201c03b87bf08aa) (w 0x12541e6838509fe 0x1e8c16f859d091e 0x5840b381650516 0xf3c40940998ff2))) (q (q (w 0xb7c04c84d10b86 0xd4427f828b0f46 0x5940b381610816 0x13ec337880a8133) (w 0x26426a410589aa 0x5662258286829b 0x22e2033c22100cd 0x5940b388cf02b2)) (q (w 0x2cac07985d482b3 0x58409781350e3a 0x14ca0afc16502ce 0x20f459540bf817e) (w 0x5940b3816101c2 0xdbc17283230fd6 0x13fc40587db100e 0x1fe40a684fb0a02))))) (q (q (q (q (w 0x59c45c81590856 0x53604c816502c2 0x138c01e89e51695 0x2643dd8747090a) (w 0x56427d880a82b3 0x1d7c3d1850909aa 0x59c0b28161029a 0x28ac4f341598132)) (q (w 0x13fc4038159025e 0x19ec3fc871d09aa 0x19bc5a78431087e 0x5343af82670132) (w 0x1e8c0b2816702c2 0x53432a880a829b 0x1354003814d8132 0xa7c14741598132))) (q (q (w 0x220c0f3829b0b46 0x2643dd8747090a 0x10ec21b81590b3a 0x59c0b281610ebe) (w 0x2d7c0af842b1172 0x1fe404c84fb1016 0x10ac45c875f0862 0x13540b3816502c2)) (q (w 0x27408d415f8132 0x290409c805900be 0x59c41a8223018a 0x1efc16482c702ca) (w 0x1c740af826101f2 0x1d7c218843f0ff2 0x5940a6842b1172 0x2b7202fc16102ce)))) (q (q (q (w 0x59c04ec3e1166a 0x5440ac816502c2 0x1d2a062c05f0132 0x1c7459585f3131e) (w 0xb0c062812f026a 0x5843df82c9058e 0x292a062c16502ce 0x56404c87db013a)) (q (w 0x17c0b0816702ca 0x1d7c1398104813b 0xb1c38e84531172 0x5940b381610592) (w 0x17e062805f0132 0x27402f80870dad 0x1b3c069405f829a 0x2665b7882a810f))) (q (q (w 0xe6416083b10a75 0x4e4091409d952e 0x34e1358000818b 0x15842b2852f0131) (w 0x41602f88c481f3 0x3da005c05f0015 0x17c57740f780be 0x53602f8b028237)) (q (w 0xfba0acc05f0ba5 0x17c048415f80be 0x58602f81688123 0x14920b2c05f0985) (w 0x17c293416780be 0x220c1d5840480bf 0x42a0b4cb5f0cde 0x1ea0c5c3e10856))))))) (q (q (q (q (q (q (w 0x6360b1822d029a 0x17d20c7c5010ec9 0x1ebc0c9c2a50546 0x4d4206418f831e) (w 0x112c388883306de 0x68615282a30856 0x139a0c7c28d031d 0x28404a41b98376)) (q (w 0xf9c1af86ef0f9a 0x18741ac88bb07d2 0xa94151883306de 0x1ecc0c7877f054e) (w 0x1dfc0eb80c7039f 0xa2c0c941df831e 0x14040b841938f2e 0x5c60ef81930f5e))) (q (q (w 0x63c3bf81ef0c59 0x1bbc09b8a4683bf 0xa8c1cf852107c2 0x5c20f1c171054a) (w 0x77e0f1835503be 0x1f4407b81a10215 0x77c27b87c51266 0x19b40b882a90542)) (q (w 0xa8c15288330c36 0x68428d842483bf 0x19b43e289330fa2 0x27dc3e089d50c36) (w 0x18744b881df0f9a 0xaa415182a51066 0x5c40f7818f0efe 0x1f344fb87c109ee)))) (q (q (q (w 0x20cc30e897103be 0x68615482a50546 0x17b4195851b05b5 0x7bc0d087af0d3e) (w 0x5c60c7877f02e2 0x173a0d0c0bd0951 0xa9404341df815e 0x42c3e84087854e)) (q (w 0x214c04383e10862 0x14e4000836f01c2 0x75c3db82a50546 0x63c3bf80c706aa) (w 0x1a543b2408782e2 0x1dfc0b880870a86 0xed40714087831e 0x1aec0ff80a10c72))) (q (q (w 0x1dfc15382a50546 0x5c43db801f031e 0x1f0412087c481c3 0x198c4a889f71266) (w 0x11a406f81150c7a 0xaa415282a301c6 0x63c3bf81d7054e 0x1edc3e880870f9a)) (q (w 0x3843d980bd02e2 0x3860c7877f0fa2 0x73c0c780bd0efd 0x5c60c7877f03ae) (w 0x5c40c780c70efd 0x9ec02a85b482e3 0x75c10a81850482 0x9fc02a41cf8662))))) (q (q (q (q (w 0x73c22b85ed02c2 0x8540c280e102fe 0x1dfc0b8833103ae 0x7dc4fb4055831e) (w 0xa9415180550f82 0x31c04387cd0552 0x1eba02ac18f0efe 0x1540c940878d06)) (q (w 0x144c1ee4055810e 0xdb42f68973005a 0x15407980f101de 0xb60c7877f017a) (w 0xb4093813b0d95 0xb60c7877f017a 0x16e15382a300b5 0x252043c02d0f66))) (q (q (w 0x1f3437780af0372 0xaa404383e707d2 0x1ecc0c7877f054e 0x1bba043c055005a) (w 0x1e5c15083e908aa 0x63c3bf87650516 0x31c1b78358818f 0x1ecc34187af010e)) (q (w 0xa9c15282a3005a 0x1ecc0638a46805b 0x1dc3cb876505be 0x1dfc15282a30516) (w 0x4d402d8087831e 0xa9c15484e680b7 0x25402ac1bb00aa 0xfa43e686ef015e)))) (q (q (q (w 0x4d4043805b07ce 0x15202dc18f0efe 0xb43888135010e 0x31e461876480ab) (w 0xaa415185850945 0x38406387c081c3 0x2f402a821902d6 0x4d4043805b0f66)) (q (w 0x63c3bf802d0e22 0x6340bb8158805b 0x9741ea84de80ab 0x16e0d1832f064a) (w 0x1d9a035c06b0259 0x4ec5bd408789f6 0x120c25d8410818f 0x148c0ed84ee81c3))) (q (q (w 0x1ccc0908acc82e3 0x128c0b584db06da 0x1e9c33c817108ea 0x125c43980f509f6) (w 0x1df45c781c105ae 0x198c03b828d0516 0x70416b80e50c5e 0xa34145877d171e)) (q (w 0x1df45c78a6d00ee 0x3964af828d0516 0xa2c43989fd0255 0x21ca072c0e50142) (w 0xe142df412189fe 0x3f45a6879f02d6 0x1e9c33c85c902e2 0x39407a84fb01be)))))) (q (q (q (q (q (w 0x255409087a505ae 0x7043cc887300ee 0xa34145877d171e 0xb5c18b886281cb) (w 0x19e43d2879f0902 0x4ac06f80fd0f4e 0x1dc07a84fb0242 0x1df45c781c110e6)) (q (w 0x17244ce828d0516 0x3941a5822d07c2 0xa2c3be879910e6 0x73404040e5851a) (w 0xa34145877d01ea 0x16243d240f590e6 0x17c451480a109fe 0x2e3c0e083c30256))) (q (q (w 0x21cc146877d0f56 0xa2c43989fd0516 0x257c0f5823e8243 0x39409041718432) (w 0x18a072c0f501b6 0x291c1c480130086 0xb5c19e84290b32 0x394097873100ee)) (q (w 0x18e016828b0f4a 0x3441d080fd0039 0x2f401c8533042e 0xa2c3be807706aa) (w 0x1e7207ac873051a 0x5f436440fd8516 0x1df443985330102 0x29b20bbc28d0516)))) (q (q (q (w 0x7040318177015e 0xa34145877d01ea 0x29b40e1886082ef 0xf8407e817701b6) (w 0x1df407a81c100c6 0x10a2031c28b051a 0x70453682d714e6 0xa1401c895f1102)) (q (w 0x1dc228834b02ce 0xa34145877d10e6 0x185c498832081eb 0x232c2d082b5086e) (w 0x23c00981bf071e 0x15fc324864b0086 0x10a419e844f148e 0xb403b82d706de))) (q (q (w 0x3f61198abe8087 0x1cc40e08a6d0085 0x36c207828b0f5a 0xe7c28d84128087) (w 0x21cc146828b0efa 0x3f407a80db0086 0x3d6146828b0efa 0xcf41bd869509dd)) (q (w 0x21cc03b81c10086 0xf84146877d01fa 0xa2c3d2806301ea 0x85a07ac0e5025e) (w 0x1df407a80bd0072 0x36a07ac28d0516 0x68412880d300be 0xfe4068893f03a6))))) (q (q (q (q (w 0x1dc1aa80bd03f6 0xa34145877d00c6 0x36c040812c81a3 0x172403a817b0932) (w 0xa2c3be80630f32 0x10a040c873051a 0x4bc04080af0932 0x34403187a501ca)) (q (w 0xa2c3be887302f6 0x13ec33c4081851a 0x82c021839301a7 0x5ec068808112be) (w 0x394097887301ea 0xa343be80630f4a 0x24c43940638516 0x18c3d5828d0efa))) (q (q (w 0x2e42e140818516 0x24c0b882168127 0x1df403187ab0102 0x21cc27f828d0516) (w 0x704514858880c7 0x28405780bd0be2 0x1df40318173042e 0xa2c3d58873051a)) (q (w 0x1eac0d680768103 0x1e94097828b0dda 0x86c43984ff0242 0xa343be8231045e) (w 0x204049c28b00c6 0x2e1407080428103 0xa0c10b80bd09f6 0x5cc3d2808101fa)))) (q (q (q (w 0xa2c3be887300c6 0x21cc27f8093051a 0x1f40fc847c8087 0xf5c27281790336) (w 0x179c07d84f503ae 0xdf2031c043055e 0xbbc09784e31212 0x2354094877b0e16)) (q (w 0x9842de84ff0eea 0x9fc13e84cb00a6 0xa54258804702c6 0x1407d806300fe) (w 0x14e02182af0bce 0x1de441f8229093d 0x2bc17786ab0dd2 0x10ac38588d515f6))) (q (q (w 0xc9c0af84630eea 0x244052877b0996 0x57402985e70336 0x1dac3b3804300fe) (w 0x2444ab80a480c7 0x18c10a8a170336 0x13fc021807f02ba 0x224c0cd816080c7)) (q (w 0x24041bb80fb03f2 0xf2c10a85b102f2 0x18c20181d707ae 0x21da029c04300a6) (w 0x85c189811f13ba 0x2f45c781fb000e 0xc3a029c04300a6 0x5041ff83070602)))))))) (q (q (q (q (q (q (w 0x45c0898885020a 0x1acc023815d0312 0x944de89010302 0x47c0c388770046) (w 0x1c24882170a56 0xf0405e8b8f03f6 0x4b2011c0530086 0x9602180fb140e)) (q (w 0x13143b681a512ad 0x11d425186650c62 0x284108841d0eea 0x140c0815d004a) (w 0x8c3b582d70086 0x5ac03b80530ee6 0x11e46a8042804b 0x13b41998a750889))) (q (q (w 0xe143448775033a 0x11c052876d04fe 0x854584814d0376 0x5ac0128a171202) (w 0x8c3b5804300ee 0x1ba2012c0530ee6 0x1de405080af0196 0x10c012807b042e)) (q (w 0x14c3b980230ed6 0x109c089899a804b 0x14402c83cd0252 0xcb405a84e50cf2) (w 0x24041bb815d01f6 0x14c02183cb007e 0x11e03586c4807f 0xd5407f815511a9)))) (q (q (q (w 0xfa031c04300ee 0xe143dc4025804a 0x195c47283350d12 0x13ec0b581bb03ae) (w 0x2415787b50f86 0x237c2378217042a 0x8c029807706aa 0x1312011c043004a)) (q (w 0x11d43dc84a311ea 0x195c17b833505ae 0xfec25f86090b92 0x2e4050807706aa) (w 0x94305867902d6 0x14c01182110086 0x84401280430c4a 0x16fc3e3403f8046))) (q (q (w 0x13ec17b82d7070a 0xfec25f86090b92 0x37c07d88db1332 0x14c03b816b007e) (w 0x8c05c8043004a 0x2c6c0658608807f 0x14c07d82b9097e 0x1ec01180b90142)) (q (w 0x1ee2035c03f0086 0x1f1c19a847508be 0x182427d8a2f055e 0x1dc1aa8875097e) (w 0x2bc05c80a1004a 0x10c1eb807b0046 0xfc10981bb00a6 0x10c01f84cf00d6))))) (q (q (q (q (w 0x23c40454023804a 0x236c27d8543098a 0xd5405080b91332 0x3ec011803900ee) (w 0x33a012c04301fe 0x145c00980410146 0x494571810f049a 0x22644a888bb047a)) (q (w 0xc5c23a863d0c76 0x1b9c32b808b070a 0xd5414588db0286 0xb5c02180fb051a) (w 0x1a1a009c02d00ee 0x93409285170082 0xa2c18b847515c6 0xe1403b82d7051a))) (q (q (w 0xe4530403f805a 0xfa020c02312be 0x18ec44c8951047a 0x16fc25b81450c7a) (w 0xe1403b82d7062e 0x14e0988698807f 0xfc37f87210082 0x4c00880f101be)) (q (w 0x8c4af804309f6 0xc5c2198720807f 0x18ac31c81150112 0x37c1c2803f098a) (w 0x1dc02184fb01e2 0x128c04d816e807f 0x18bc2d986630192 0x125c146834f0c66)))) (q (q (q (w 0x10623a807705ae 0x8c4af83e90ded 0x2832035c04301fe 0x214c324831b1072) (w 0x44146807700ca 0xb43fe84750e86 0x1dc1aa826c80fb 0x1ac02080a300fa)) (q (w 0x1c6437b89d30ffa 0x4401f87430fee 0x257c10d84fb0026 0x10c07880ff0046) (w 0xc62008c07705ae 0x10c012801103ae 0x1de41f586748023 0x5ac33c80c31626))) (q (q (w 0x125c01c83310a86 0x257c374807705ae 0x4e02180a50046 0x8c4af80530dd1) (w 0x257c01c8382804b 0x4c012803f8046 0x4450b876d0e16 0x3c407f80fb01be)) (q (w 0xfc02940118086 0x257c374876d0e16 0x3c407f80df0046 0x4c42ca40138086) (w 0x1bf43fd871f062e 0x1dc27d84ff1032 0x3fc06f802312be 0x2d9a012c04301e2)))))) (q (q (q (w 0x257c009802509fe 0x1dca009c0110046 0x2664198831902fe 0x4c0eb854302a6) (w 0x3ec01180390022 0x1132008c04301fe 0x443b5888d097e 0x8c01c804301f6)) (q (w 0x2232009c47f0023 0x1dac009804311be 0xbfa012c0230072 0x440218025041a) (w 0xe43b580130f6a 0x4c0e540258046 0xd82020c043033e 0x10a029c077062e))) (q (w 0x1ae0088023122a 0x182411880cb0c8d 0x56409680a11636 0x104515807f00d6) (w 0x10c0098199033e 0x9400880230072 0x83 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,995415378846400626),(1,14794586003383372562438),(3,14429937839),(5,98967590600843),(7,9664807046),(8,12282191935),(9,100617059098687),(12,93702598165050352866877490),(13,59485062437019639940397353020015870024),(14,968370138360529046),(15,8389353535),(16,4612203991215320317994),(17,12349530175),(18,12281626687),(21,986406528108871734),(22,67),(25,1135026965079121974),(26,76473745587107379573063794),(27,119309226369078),(28,14429921343),(29,1117012560395837527),(30,123617277223554400372670496),(31,100616991612991),(32,100617059393599),(33,1523775),(35,95667847610503),(36,1121523865060548665),(37,309521281802277600145097261090),(38,138553096110173),(41,32342381646395830721396750),(42,9187320822454533054599),(43,136354878382214),(45,76170997623370206355341451),(46,12214255649),(47,76473745587108476802629746),(49,8634062632472275738687),(50,193519952724000),(51,544983387828838432),(52,927841584702537782),(54,9150427329908933083256),(57,100615851294873),(59,639039),(61,1121499123901980838),(63,1040449174217523315),(65,1558296054712582170),(66,1116978479696125980),(67,1925315),(70,9150639005135713271863),(74,1121496924475826326),(75,3948013103325702045758),(76,1135043459901522009),(78,9187514496482782371991),(79,4612167953620597448730),(82,16913219758),(91,10470228001),(95,7932937721842857205875),(98,96217804775563),(99,118209782194321),(101,4464575984432314523670),(105,15436898479),(106,562999986569592864),(107,136349911810081),(108,3689758678595844456477),(110,873799495061684358),(112,626472924144713527747822157938),(113,842273745968218226),(115,14362787926),(116,13208413755560050876454),(117,1010189298560023912120798412825),(123,76473745555581632492617842),(124,931007081019790585770514645048),(129,1139547610358931637),(131,7932820613957350989848),(132,788215707032813718),(133,1139547609688113266),(134,102265050841121),(136,66194370617440249982484502),(140,827014676889565655717609332750),(141,842273747646120104),(142,10200817688),(145,96218006134923),(153,7600761203479263510590),(159,124258908258418),(164,6368924223503971487847260660776966),(167,106664104640646),(168,50583440965664),(169,15234842758),(170,579422134970316177485704847475),(171,7600896276281699024928),(172,98967590625448),(173,4243161012903638188054),(178,6899915544067912818842),(180,2535598340524221206902139148058656),(186,74961444299132522191110176),(190,96217603424401),(193,5111635216467800335646038409986182),(197,1139547602573566041),(202,500916249595990120877827675837286534676546),(203,1693419988130259031),(211,12765664863547799822362),(212,1053944578930204810),(215,12322906976431257542726),(216,50033148280861),(217,279253966913945622),(219,126454307012641),(224,14362820694),(225,76473745542053789032669299),(227,544983937584660512),(228,34760417753075723381891134),(229,6899906536316687401074),(232,777461105199692869803893530679),(233,100617462112370),(234,3984978655114472964138),(236,102266796671155),(238,4243192540849809039422),(239,120408805449881),(240,680077632351952946),(247,120410953375858),(248,8338914727845095194738),(249,134155586650226),(250,3440702),(255,3407934),(277,532370438769445160685260710023),(282,3506238),(283,134155586912370),(286,3449203),(292,1414163272303001642),(293,1414163272303001626),(308,8296332496021207130562548075782162),(310,119860592590929),(311,100066296062006),(315,1504253408134668358),(316,55497419007054343473973257905663180870),(322,139104933027954),(327,48383880839200),(328,68723436568618),(333,3689727161645259980834),(335,15052993573043837698114),(341,563008784273375294),(344,1585333595462623264),(347,14794739153262386675778),(350,4243233078742872473638),(359,522480785270915134),(364,972895730301067417),(368,873801143792525446),(370,50582904094752),(372,2515318406800500533300446072651808),(373,11806461176817912307744),(374,15436898419),(375,1121499123834839191),(376,563008783870550058),(389,9187577548526832779416),(399,1135043460169924701),(401,32342566113845914806902846),(403,1053963273782313099),(408,842273746773524594),(410,8634062630277010899082),(411,264948790447355710062974992413),(412,9150512885652234158112),(413,1630361895557537869),(416,8634112156672665083962),(417,1630361895557636173),(418,517946946456313882),(419,130306826453197),(420,544992185666748472),(422,563013732277125182),(423,846820508149126327687409426454),(424,98967724851368),(427,1842040973782655010),(433,48383813730336),(434,66196141802109452939427862),(435,1585317101915709472),(436,562993938047434781),(437,8117553798412569755763),(438,837770147146154099),(440,136351724200070),(442,11437499272096421175334),(448,1139547610627408053),(451,1139514621990125736),(457,1139547610090455154),(458,96217536315537),(462,9298276030114096889970),(464,69521278376644494559854707),(465,8633639236378512916532),(471,371416772350995155627658633295),(473,76472675203001665087537184),(475,481939041164967978),(476,37782621630646255813632034),(479,138553096011869),(481,100616052613262),(484,1116994974383554617),(493,968389381894357081),(505,113262180573242),(507,2434136767347830231678982132613144),(510,139100771664029),(522,139100771729565),(524,986407080079573106),(526,129205167079563),(532,396360202615783438),(551,193519952715808),(552,1139547609419415666),(556,11437499272096421175318),(557,3539006),(558,1017933376915914866),(560,12765628834750780792858),(563,1139517370903298205),(565,102814740168732),(566,846820508149536202534379257943),(568,963883580156223569),(573,108211921663782136115421222),(584,13087727702),(595,4243165518152533000218),(602,113261912137782),(604,7505070978810781986970028349177906),(610,103367400792108542871592982),(611,107214867447922),(614,128653061865505),(616,986391135013691527),(617,13825605713),(618,1425470),(620,8634062602785126400106),(621,837770147146031219),(624,1044962120431878259),(626,842273747041992818),(628,70730241085243671794761843),(631,1139547610090717298),(632,12214992959),(633,130307833036971),(644,563000535117422624),(646,842273197286178931),(653,986406528176316550),(655,4243030392569445408790),(666,1139547610359202005),(669,1121530463070650568),(670,13724918087124272185396),(671,7626493056676983223133020365422626),(672,921139219441970303187357696050),(673,8338910223695779127410),(674,118209245298823),(678,14362001441),(679,1441184320109936669),(681,8486475169637500305608),(684,10201727009),(686,1585317101915340829),(695,136351656902713),(697,13355924648406880313355),(700,8597218685024632193230),(701,287236849679589296934451019839),(711,102814740168737),(712,1585335794418704416),(713,14351864145614343323654),(715,8634112154473641828406),(716,3800425643784360165398),(717,213311967100962),(721,224856839192610),(722,477436539572674570),(723,85771169087521),(724,3547451),(725,463043378348817685419123589183),(726,10470162465),(727,544983389036855328),(736,2332724718724998253256490438705158),(737,126456119214201),(739,162184676409378),(740,873799495061987466),(742,96217603448967),(746,96218006110353),(749,106394770266968804477763616),(751,3547447),(752,123624471422195407838773273),(753,1504258906229694538),(754,96218677100583),(761,120407261945991),(766,9298212975317508284491),(769,14942313105852063088706),(770,9150512868059779678240),(771,15052993570294320398402),(772,126453099315302),(780,1135026966689980494),(783,138550948626493),(784,3514703),(785,3187027),(792,3514711),(799,3514715),(802,916177787583101432530488442964),(803,136348703965304),(808,1441184319908610073),(811,128652122570858),(812,120410617757883),(816,1932100870829891658),(819,8080547702129034469518),(822,3416427),(823,563008783467921468),(824,108203325485547936780312655),(828,15705358563),(830,873798944500670602),(833,207),(842,1859759),(846,1597584),(852,4427691511732232421410),(859,126456051843135),(861,391858252256100374),(862,544992185599639608),(863,119857237590109),(870,1135035763588415581),(883,83572145831960),(917,921139219441970303187357958226),(919,100064820248630),(921,102263843504186),(926,113258959781966),(928,14315123807345938333762),(930,119856029548634),(974,1117010367815032890),(1052,3383655),(1053,118208238592135),(1054,118209245290641),(1057,12215238719),(1064,1657393389530579023),(1071,14698152075),(1082,106664641511558),(1088,139104596893867),(1089,34088887451680),(1094,117657006293078),(1096,788223404419457159),(1097,6899906535768877908119),(1099,3514721),(1101,3449143),(1104,3416379),(1105,138547727220860),(1106,837755852756664378),(1107,30226244885683271100694562),(1117,3449175),(1123,1117010367546597430),(1129,10738671751),(1130,120409073827982),(1133,102814740168794),(1135,102816082477195),(1137,128655075131455),(1151,856730678146176996341057290266),(1158,13208332681419566997542),(1162,102816753819802),(1167,968374537145409671),(1175,183623744045070),(1187,136352528539703),(1195,120409074057386),(1198,14698438810),(1199,12416393279),(1208,3449191),(1213,136351858401432),(1223,10537279627),(1247,10268844167),(1250,120409141239986),(1254,1441220604195176480),(1256,121510666354899),(1261,222108060123170),(1266,202317388111945),(1267,120407261945998),(1268,120407060521102),(1273,1544801199554494520),(1275,1612355193965133894),(1276,1396146674501828630),(1277,202317388120143),(1280,1585333594590093344),(1285,118761684885575),(1291,100616992120970),(1295,193520221151264),(1296,1666466560019808338),(1301,1433743),(1305,833262149740863630),(1313,138548934844507),(1315,396360202884530208),(1318,136353804386393),(1319,1139544861848600780),(1325,963883580156223566),(1328,1053959970750283865),(1334,963872585039945786),(1345,119861331804371),(1352,7158183480145334190214),(1360,120410617364573),(1364,1666466566462398514),(1367,9298194954321929101383),(1381,9187577528183787217046),(1386,1135043460975263849),(1388,100616052621465),(1391,1504258906229694478),(1394,118207634554904),(1397,56826413437437686706421902),(1428,981870489935855709),(1430,85772108693537),(1439,14942425704639981224002),(1442,1116994972370542650),(1443,1135043455740772441),(1444,1135020366264770638),(1445,15053106169082238533698),(1447,3383358),(1448,1135024764043100249),(1450,136351858401343),(1453,32989308665882),(1455,563013732276879420),(1459,1035911484024758359),(1461,3383355),(1466,120407261847691),(1467,100616052547719),(1474,102264782405665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577741 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x107403b83550a05 0x44096820d142e 0x1c2a035c0230086 0x1db42398415066e) (w 0x8c01c8543014a 0xd94021841d0eea 0x1de41f5806b00fe 0x66c02c800b0462)) (q (w 0x28450b820d025e 0x10c0968129122a 0x64401280110072 0x104011895f0dd2) (w 0x1a5c41c86708017 0x12bc050856501c6 0x86c02180770196 0x941f580110046))) (q (q (w 0xd544f9846c80b3 0x94011821b00ee 0x10a403b406b8ee6 0x44093807d825e) (w 0x1dc012877305ae 0x14c0aa876c8103 0xe41aa877508ea 0x38c03081910046)) (q (w 0x1040058051142e 0x9416b80110086 0x8c43bc405380ee 0x674040835107d6) (w 0x94021877300a6 0x184011895f0dd2 0x1040058051142e 0x22042b484e080a7)))) (q (q (q (w 0x5540a780a5004e 0xd5403f8b55033a 0x1d9c011803900ee 0x2c0288a1701c6) (w 0x2e00880430082 0x10c005891500a5 0x1f2005c0110046 0x1ac46a812700c2)) (q (w 0xd44118877907d6 0xb5c4af86e909ca 0x245403b80250ee6 0x44005825f041a) (w 0x21d2013c0230086 0x9fc052805b008e 0x97c12e820d004e 0x139417687670046))) (q (q (w 0x9e00880430016 0x5543b6803f075d 0xe4021807706aa 0x1dd401280110046) (w 0x4402184e5025a 0x9601387730016 0x972013c25f0085 0x13dc0aa403f84fe)) (q (w 0x1fc096803f014a 0xd54013820d004a 0x2c272803900ee 0x9602180230022) (w 0x255c10684fb00c5 0x2c27280230072 0xe601280110086 0x9fc3e782310235))))) (q (q (q (q (w 0x7c30488a300b2 0x1d1427d87c709fe 0x83446f88750dce 0x8c4af825f04ba) (w 0x4c00880430016 0x16aa005c039004a 0x2c107820b0026 0x4e00880430046)) (q (w 0x44021838704b5 0x8c005820b030a 0x6ac0b2401f8026 0x9c00f80a5138a) (w 0x44005820b0026 0x1662005c0430046 0x1740be80a107d2 0x1adc07f800701ce))) (q (q (w 0x210c146804309fe 0x9bc09e86eb0016 0x2c278828d0016 0x4e04e84ee8023) (w 0x210c003828d118d 0x291a00fc0430016 0x13fc18b86b705ae 0x17403b84fb11c6)) (q (w 0x1e1c421800701ce 0xa3400580430022 0x15c200fc01f0047 0x15ec375852d12be) (w 0x14d401a836f07d2 0x238c34a84ff0d6e 0x1c073807709f6 0x4401987871086)))) (q (q (q (w 0x7c021828d0016 0x1d32005c02307c2 0x460a2814b121a 0xd8a00fcb670fd9) (w 0x2c22d40238016 0x9e1f48064804b 0x81a019c13b0ba9 0x2c0a840358016)) (q (w 0xfe00581b28073 0x7d2020c00b169d 0x2c0ff40438016 0x1460058234808f) (w 0x652001c02d0005 0xb415b4053805a 0x16e016860280b3 0x181a031c02d0e81))) (q (q (w 0xb42c94065805a 0x1de016826880d7 0x135203ec00b0391 0x2c147407f8016) (w 0x22600582aa8103 0xb3a045c00b0579 0x2c17240918016 0x26e0168b3e8127)) (q (w 0xba204ec02d1695 0xd22051c02d0016 0x2c1a640a58016 0x30e0058132816b) (w 0x362064c00b038d 0x2c1d940cb805a 0x34600584a6819f 0x2d7a06cc02d07ed)))))) (q (q (q (q (q (w 0xb414f40db8016 0x39600583b681c7 0xda207ac00b03a9 0x2c19140fd8016) (w 0x43e0058110820b 0xce2088c00b0c09 0x2c44141138016 0x45e016829a822b)) (q (w 0x3aa08dc00b0a11 0x6c2075c02d0016 0x2c01e411f8016 0x48601683b8807b) (w 0x229a092c02d0291 0x2c0f0402d805a 0x25e0058096824f 0x5d2098c00b0b5d))) (q (q (w 0x2c03341338016 0x50600582ea80cf 0x820a1c00b0d79 0x2c35d40218016) (w 0x536005851e8293 0x55a0a8c00b02b5 0x2c06a41558016 0x55e005866e81ab)) (q (w 0x1a200cc00b0031 0x2c0ee40698016 0x2e005816882b7 0x1fa0aec0070455) (w 0x5ec03f415f89f6 0x58e130811482c3 0x38a0b2c19f00fd 0x2a41e3807704ee)))) (q (q (q (w 0x38e18d857280ef 0x11612480450495 0x1fa035c06b0b35 0x138c07a416789fe) (w 0x13ec28086570e7a 0x3d64ae874500fe 0x12bc34b89470ac1 0x1f3c11b852d0082)) (q (w 0x95c07a87d309de 0x18240e5872f027e 0x54c157819102ce 0x19643dc40f5829e) (w 0x1cf423a80e5062e 0x1fc27d85010cae 0xab4157819101ea 0x3d60b38609029e))) (q (q (w 0x10ac22585a7143d 0x1f4c18b858d0f72 0x11d4010864901ca 0x59c304819116d6) (w 0x195c280873d0e66 0x6ac0a782bb09e6 0x8607a84fb0352 0xa443e984ef06e1)) (q (w 0x131c157813f0376 0x53c0a981910042 0x8603f80f50e66 0x39602883170cc1) (w 0x146207ac3e10101 0x9840a0414f8936 0x33e21580ce82a7 0x5a6244848b13f5))))) (q (q (q (q (w 0x4aa04dc09b13b5 0x1e403f416f825e 0x2ee05d816f00f3 0x1fa0b7c0790255) (w 0x4745728171872a 0x2ee05d8137001e 0x2ec097812300fd 0x48e30f83448177)) (q (w 0x16b4058c0b102e1 0x28ac03f4175816e 0x2ee05d817482ef 0x20aa0bac07100fd) (w 0xa640a6408d811a 0x1c03f414d868a 0x177c2f28034800f 0x4ac012821f0142))) (q (q (w 0x1fc41e8071020e 0x20ec4c7872f0042 0x136201ac0c70276 0x263c32b40718be6) (w 0x1b6c09a8721137e 0x5c0454107899a 0x66403f4015802a 0x22e16b801e802f)) (q (w 0x1e32016c6510059 0x1f63c1878700fa 0x1fa067c0cf0071 0xd3c3eb417982e6) (w 0x10c05388bb02a2 0xa5c0e8407d80fa 0x5464638068814f 0x191c0cf810100d9)))) (q (q (q (w 0x5ee01187dc8203 0x1f8c41183170bc5 0x20201dc3e70076 0x29c4e6417d86e6) (w 0x11c45080410bde 0x5fe2e08148814f 0x4420c0c2670015 0x394411418580ce)) (q (w 0x61e3f18801103a 0x62650f82b10fc5 0x32200cc5c70031 0x6ba0c6c7ab0792) (w 0x98c00c418f9416 0x88404641418282 0x28041f680528323 0x5a41b78023143e))) (q (q (w 0x714110814080a7 0x17bc402874d0f1a 0x506021889b0082 0xf8404c82d9168d) (w 0xc4059802e8133 0x8a43f2870500de 0x170c04c85650046 0xf6a017cad51056)) (q (w 0x32407c80a106f6 0x714110803f0a3a 0x5ac166802f0f2a 0x2b5407489f70dc2) (w 0x207c415882508ea 0x8f44b880410d2e 0xbd4032402f8086 0x4fc19388748063))))))) (q (q (q (q (q (q (w 0x1234245857c80cb 0x2734256804880df 0x126133808901b6 0x8c40b983d1042d) (w 0x1fc085805f09de 0x2ce06984ee8133 0x3dc064c5790ad9 0x2092069c1ef050a)) (q (w 0x2882053c809014e 0x3a62a9853b06f6 0xdec52783470b0d 0x3de28c851d0a5a) (w 0x52c3a882f10eb9 0xfc40be40f9828e 0x24c41e84d2827f 0x5a413c41138226))) (q (q (w 0xf8c1b78a1f05ae 0xf9c011414787ca 0x52e0c48619063e 0x10bc216813f0035) (w 0x1f5c3f18475095e 0x10c4b887dd0fb2 0x12b4044872a8037 0x155c064856d06f6)) (q (w 0x2440c78644827f 0x188c347813f0a5a 0x3a4179806300b2 0x287c1f083a70686) (w 0x1e841a0815507e6 0x8f402888970c42 0xf04023866d0086 0xc6c00a817e80b3)))) (q (q (q (w 0x287c1f2807704ee 0xfcc16b85e315be 0x18843d087a502aa 0x25c40088051112e) (w 0x13450f40158086 0x24a031c051112e 0xe4a048c0230316 0x53c2b0413f83b2)) (q (w 0x53e0e2852f06ea 0x1fa03ac07500fd 0x1a5403f4155836a 0x5760ae807e82d7) (w 0x1fa0b9ca3300fd 0x172403f417d923e 0x62e565807e82ff 0x1fa0c7caeb00fd))) (q (q (w 0x237c03f41939522 0x426084807e832b 0x1fa0c1c18300fd 0x173403f419989a2) (w 0x6762a2807e8337 0x1fa036c06d00fd 0x31403f419f85c2 0x7600e807e818b)) (q (w 0x1fa0d0c89100fd 0x40403f40338066 0x44e089807e8203 0x1fa059c0b300fd) (w 0x2ec2a6407f817e 0x20e5948082817f 0x68e5ba89bf0c11 0x4bc59688d3001d))))) (q (q (q (q (w 0x30e52680c2801f 0x1b220a1c1430f49 0x39c0d2cb450162 0x1eac3d28143014a) (w 0x14fa052c1fd0792 0x10408a869704c6 0x4dc08e41438442 0x15c455485788357)) (q (w 0x121c28c41ad8aea 0xdec21141af891a 0x1b2445280328363 0x4bc5c2810d11a6) (w 0x6ce46988a2821b 0x1b220dac1770251 0x178407541b982e2 0x8f40d780410bde))) (q (q (w 0x1822075c1c50086 0x16da0dfc13911a6 0x2a405580ed0006 0x16a401f8b5b008a) (w 0x1afc0494003804a 0x51400c40a989a6 0x177c08a837504c6 0x10c11e81af004a)) (q (w 0x3140d94019838a 0x279404d40ab8272 0x39a04dc11b0a6e 0x7f43cd801500b2) (w 0x294341815f0f4e 0x1f7c0298818802b 0x10433d86491046 0x1660e280f680a7)))) (q (q (q (w 0x296089818901cd 0x166021823d00b1 0x292076c1411039 0x3b423a80590856) (w 0x10432481fd00a6 0x57c00a86830aee 0x1c8409d807081ef 0x6b410d854f0db6)) (q (w 0x113c1f0814701ce 0x19242f787df1032 0x14431080410cf6 0x1c62078043047a) (w 0x15041e281e708b1 0x16c064869101ce 0xe419d82f907c2 0xe94296842b0126))) (q (q (w 0x147428c805906f6 0x19b401285df03fa 0x8f40e281af008e 0x1662ab85770086) (w 0x1bf436c813d0345 0x16423a8019043e 0x7140fe80f700e2 0x16600a868302be)) (q (w 0x5b4047826300d5 0xdd422c8115028a 0x7140d780250bbe 0x25a035c043047a) (w 0x87c40080d905a2 0xdbc071806b0ab6 0x104324801b089e 0x146428e83a5035e)))))) (q (q (q (q (q (w 0xd0c0e28043047a 0x3b423a80470cda 0x19c0c3401b83fa 0x10432480a50036) (w 0x195a00dc05303fa 0x1c84062813911a6 0x1ff407580cb0dfe 0x7140d787510fbe)) (q (w 0x134a029c043047a 0xf8438a8081006a 0x1cec3eb80c90196 0x10c11e81af0972) (w 0xf9402d869080e3 0x32410e80e70a82 0x38c1f0834300d6 0x14b4038844f143e))) (q (q (w 0x147428c837b074a 0x10432481fd08ea 0x7140d780470cda 0x16e2ab8043047a) (w 0xd9c04b842d0061 0x8741b78a1f0b46 0x640bd87dd0ff6 0x104324805b0e9a)) (q (w 0x10c11e81c5035e 0x1a0c02c801b00a6 0x6e00a815f0aee 0xc606f80f30245) (w 0xbc076814f0119 0x10434b81fd0322 0x10c11e80250bbe 0x2a8450f402f82be)))) (q (q (q (w 0x14741bd80410c92 0x714021823d08ea 0x1f94271809a80a7 0x19ec23a851900a6) (w 0x10c11e81c5035e 0x1aa442840538082 0x5ec3ee881f043a 0x19ec07c80530032)) (q (w 0xbc2ab80a70082 0x57c00d80310d06 0x2ac3824019802a 0x1f94401806301d6) (w 0x13406f8032805f 0x99c08d83bf068a 0x6434180f9005e 0x5600a815f0036))) (q (q (w 0x6606f80a10299 0x217c0bb84e90256 0x4a200dc0bb025e 0x66097812b0032) (w 0x1840ba84d30231 0x14431084b90032 0x71405d8043047a 0x5408686830036)) (q (w 0x1e7200ac16702be 0xe0200cc18d034a 0x7f41c9813f03da 0x6e0b5801502be) (w 0x14f2017c1fd0032 0xc605a80390752 0xdcc04082fd0111 0xd5c34980310242))))) (q (q (q (q (w 0x642ab800b04e2 0x540fe87a10e62 0x57c3d3802f0f5a 0x12bc0a1400b821a) (w 0x6636c86d50d82 0x1c7c042871b0145 0x153c00c80b1006a 0x6602085ef0442)) (q (w 0x32c39280350dbd 0x6440887591002 0x7f433c80e703e2 0x57c00a800b0aee) (w 0xc440d881488033 0xb5c2f1842b00ee 0x1f8c01d80a506de 0x204440e87590222))) (q (q (w 0x7f400c868300ce 0x14431080410c92 0x65c0db401982be 0x11740f989e70a5a) (w 0x54110803f0376 0x2ec02086970cf2 0x4ac050815f017e 0x61a017c12f02ee)) (q (w 0x1a0c01780d713ce 0x2fc097815f02ee 0x6600d81670032 0x273440a8ad50285) (w 0x3e400a8191011a 0x2c0af80410bde 0x2da00dc1670032 0x131c22e866701e6)))) (q (q (q (w 0x2844fc81bb073a 0x6440bb812b0252 0x4bc00a81fd0cf2 0x6c01285df0176) (w 0x6e0b3815f0032 0x20640b682d50941 0x169409283a30a0e 0x46c0258181086e)) (q (w 0x25c401285a901f2 0x1a94133806f0086 0x1042f789cd043a 0x18c01a86e0805f) (w 0x19e400a81fd03e2 0x6434187e502be 0x26fc1bd80648063 0x1dc37081490bfa))) (q (q (w 0x39c5a88aaf0bc6 0xdbc50f842b0062 0x205434187e50046 0x7f43e9881f0eba) (w 0x1043248679002a 0x57c00c80510c42 0x2064100847a8063 0x60402285070cb6)) (q (w 0x3e4017804b0b46 0x10c4b880250b52 0x874352826700de 0xc402085ef139a) (w 0x57c00c800b002a 0x960b3801b0aae 0xa017c0ab0e4d 0x10c414e804b037a)))))))) (q (q (q (q (q (q (q (w 0x4d407c84e302ae 0x104352826700de 0x4d408e802f017e 0x155c0128107026e) (w 0x540af80190036 0xf9c06740038016 0x5606281be8017 0x6654189d10215)) (q (w 0x3a4179802d01b1 0x2c4375401b8686 0x54403483f50d8e 0x1a0c00180258f26) (w 0x15c0b084da805b 0x6a016c02d02ce 0x1e2439685570b2e 0xe9c1e0878f006e))) (q (q (w 0x8f43be8b6b0bde 0xc023866d0086 0x1a404981670d06 0x1a0c25a815f005a) (w 0xd4363401b8006 0xc441b5402f8e1a 0x4142f187870063 0x59c01b878d0a6a)) (q (w 0x188421580490f2a 0x10402880930bde 0x57c3c7801b0382 0x1df401b8783096a) (w 0x6e01686830006 0x296c30c81df1691 0x2bc0b886e0806b 0x545b340378e0a)))) (q (q (q (w 0x35407e81470e3e 0x24c0138035006e 0x10433d86490102 0x2d2200ac0510c42) (w 0x46c0ba861913d2 0xdbc1f984d30fca 0x146c00e403b8d06 0x1a0c1b683a1017a)) (q (w 0x59c00d80bd00fe 0x2bc0e18094803b 0xf8452d8035007f 0xd634180810126) (w 0x45a022c0af02e1 0x1bcc01c865102b6 0xd4269804514b6 0x1cec3ec87dd08ea))) (q (q (w 0x6c0b3879b0fbe 0x740e080410bde 0xd6016868302be 0x4142f180310ded) (w 0x14d401f8a61003e 0x704028862102ce 0x27200fc3e106de 0x7c00a8037007a)) (q (w 0x5a401383e50856 0xdbc0088023143e 0x192433d8971006a 0x7040b380410086) (w 0xb4341815f003a 0x47c01740118036 0xac3c38683096a 0x5ca00dc0030022))))) (q (q (q (q (w 0x5744bd823f0352 0x57c0be817f03a6 0x15c0028079033a 0x760b383c10922) (w 0x34c20c803b01e9 0x741e08491017a 0x7e34180110036 0x57c08186790131)) (q (w 0x13406383be8047 0x4011803b0126 0x6c341801d003e 0x1e52000c1670022) (w 0x1e2439681810122 0x57c3c781310f26 0xc3be8783096a 0x40e080110d06))) (q (q (w 0x99407987248037 0x2c08a87ab030e 0x3cc0a5400b8d06 0x45400586490c3e) (w 0x4b410d815f0082 0x2405c807902fe 0x7043418057000a 0x2e0b3801b0002)) (q (w 0x17c225841f0211 0xa140c582330462 0x384185805e803b 0x6400e80af041a) (w 0x40c059867903e6 0x1bb200ec15f050a 0xf8401b80490372 0x19240408015004e)))) (q (q (q (w 0x704020803b0bde 0x6c005801d0d06 0x2d4200fc0110002 0x541f08a6d0092) (w 0x10401d85ef0102 0x2c00e86830382 0x7c05780110002 0x15a000c1670036)) (q (w 0x5dc1e1400b96ee 0x402e812f0ab2 0x174097800b0006 0x2e0b380010006) (w 0x2b641e1804f01b9 0x4bc5bb81ab0466 0x3bc119817e8023 0x442d6855900e6))) (q (q (w 0x2c001805d0023 0x4dc378400b8002 0xc02e869d008a 0x1bf2000c00b0002) (w 0xe37986f7098a 0x2005c01909dd 0x3fc00040158a1a 0x6e07d80008033)) (q (w 0x200ec2570001 0x974000401f81e2 0x9e12d80008047 0x200bc0170001) (w 0x236c000402b82ca 0xbe1988000805b 0x2018c18f0001 0x65400040358326)))))) (q (q (q (q (q (w 0xee2358000806f 0x201ec3fd0001 0x664000403f8cb2 0x11603d80008087) (w 0x2023c2ef0001 0x1b400040498a86 0x13e23380008097 0x2029c9570001)) (q (w 0x67c00040598b1e 0x1e003800080b7 0x202ac0550001 0x2354000405d9126) (w 0x6080800080bf 0x18e11881790089 0x1963ef86cd143d 0x5540ac822d0089))) (q (q (w 0x16a031c063002e 0x342034c01700aa 0x66c000406b8866 0x6400383e7149a) (w 0x1c0738151030a 0x4bc0da40018d06 0x600c800100db 0x49c0dd8163004d)) (q (w 0x1e40cd812d0ade 0x12a037c05b004f 0x9c037803502a6 0x1a0c01280410bde) (w 0x12e2198460804f 0x200441187e30e4a 0x9c06f801f00ce 0x39c028863f004a)))) (q (q (q (w 0x57c3418001000e 0x4a44698058804b 0x4bc0278177016e 0x13e0368024804f) (w 0xec016809f0e79 0x30a01dc01b01be 0x18fc47f803b11a6 0x13406f800700a2)) (q (w 0x1a0c0af8107003e 0x9c0978001009e 0x10c02b4001804a 0x1e409640258002) (w 0x1c5a013c0570172 0x1fbc3f387d50096 0x1f5c03587148077 0xec099836f0097))) (q (q (w 0xbc0af80510c7e 0x7c02b80b902c2 0x1a0c003802701be 0x6aa012c001004a) (w 0x9409781770786 0x16c00a40018002 0x60a012c019002b 0x14c09c80cd08a2)) (q (w 0x43c02d80c107c2 0x39c02f81290142 0x9e00c8035000e 0x1d443a805b00a5) (w 0x960008025004e 0x524087808b14b5 0x17c1bd80a101ce 0x1403c819b066a))))) (q (q (q (q (w 0x1c341815f004a 0xfa403e40058032 0x14b406d8064804b 0x5d41c981f30dc2) (w 0x98401b812d10ea 0x3140c14027806a 0x16c22e887500ea 0x9c00980c1000e)) (q (w 0x1043248015006a 0x57c33c80070002 0xa009c0050d06 0xcc5214003804a) (w 0x11c4269826d0072 0x284001800b0bb6 0x18c403c819b025a 0x10402880130c92))) (q (q (w 0x4341815f0cf2 0x4e002800701ce 0x37c0168b29034d 0x1bda00ac01b003e) (w 0xa013c6e30aba 0x9a001c0a1015a 0x10432480a9027a 0x9400f80df0096)) (q (w 0x54318800302de 0x4c34180510c7e 0x9600380e7000a 0xe426989bf08e1) (w 0x117402688750126 0x57c33c80250016 0x7c00280070002 0x1634180130036)))) (q (q (q (w 0x1409780190369 0x54001816e8017 0x144318863f00da 0x4bc341800701ce) (w 0x4e03680048007 0x7443a80290341 0x4ac0af867908ba 0x4bc003800f02ea)) (q (w 0x7c002800b0006 0x17a001c0130036 0x1601580630cfa 0x14c023803710e9) (w 0x4b2002c043000a 0x1140bb806900ba 0x152005c1150436 0x9840118035002e))) (q (q (w 0x2e00180010016 0xc403c80151119 0x14408a863f04c2 0x3e10d801b000e) (w 0x1a4007816b0091 0x1c005801b02fe 0x440008003000a 0x60b380010006)) (q (w 0x1d1445185910e79 0x1600480008007 0x2004c2af0001 0xab4000400b801a) (w 0x2c0028020801b 0xc01e8b28801f 0x225c3d8836f0126 0x2c007803f00a2))))))) (q (q (w 0x40068009000a 0x37c00f80828007 0x24bc09780610252 0x13dc3e383170006) (w 0x18fc31087b90f62 0x14005803f00a2 0xe00680090002 0x1c3e380e50f69)) (q (w 0x1f0c01f87b9010e 0x3400087b10006 0x6830012 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h48 h55 h56 h59 h61 h73 h79 h95 h111 h112 h119 h123 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u119 Z3250 119) 127)
  have u64 := (R u63 (R u56 (R u48 Z3272 48) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577741 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4131,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1343,Z2259,Z3635⟩,⟨(R Z400 u88 88),Z1536,Z2538,Z3829⟩,⟨Z664,(R u98 Z1827 98),(R u127 (R u119 Z2852 119) 127),Z3937⟩,⟨Z966,Z2070,(R (R Z3201 u61 61) u64 64),Z4037⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4159,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1401 32),Z2320,Z3686⟩,⟨Z512,Z1659,(R (R Z2619 u55 55) u59 59),Z3866⟩,⟨(R u79 Z761 79),Z1877,Z2948,Z3956⟩,⟨Z1064,(R u34 Z2119 34),Z3327,Z4057⟩⟩,⟨⟨(R u1 Z206 1),Z1447,Z2354,Z3741⟩,⟨(R Z562 u73 73),(R u98 Z1736 98),(R Z2696 u120 120),(R Z3898 u8 8)⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 Z1917 34),Z2991,Z3996⟩,⟨Z1242,Z2170,Z3493,Z4091⟩⟩,⟨⟨Z300,Z1500,(R u63 Z2396 63),Z3787⟩,⟨Z624,Z1770,Z2753,(R Z3917 u8 8)⟩,⟨(R u82 Z909 82),(R u119 Z1996 119),(R (R Z3093 u59 59) u64 64),(R Z4017 u23 23)⟩,⟨(R u18 Z1293 18),Z2223,Z3589,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4143,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1367 u59 59),(R Z2272 u112 112),Z3642⟩,⟨(R Z405 u88 88),(R Z1552 u96 96),(R u34 (R u18 Z2557 18) 34),Z3835⟩,⟨Z699,(R u98 Z1837 98),(R u56 (R u24 Z2875 24) 56),Z3942⟩,⟨(R u82 Z1000 82),Z2080,(R (R Z3225 u125 125) u128 128),Z4042⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4166,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1413 32),(R (R Z2328 u111 111) u125 125),Z3716⟩,⟨Z528,(R u34 (R u1 Z1669 1) 34),(R u119 Z2633 119),Z3875⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1892,(R (R Z2961 u123 123) u125 125),(R Z3981 u23 23)⟩,⟨Z1074,(R u34 Z2131 34),Z3339,Z4062⟩⟩,⟨⟨(R u1 Z213 1),(R Z1469 u61 61),Z2364,Z3758⟩,⟨Z588,(R u98 Z1742 98),(R (R Z2721 u55 55) u61 61),(R Z3902 u8 8)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1942 98),Z2997,Z4003⟩,⟨Z1254,(R Z2191 u59 59),Z3500,Z4097⟩⟩,⟨⟨Z330,Z1506,(R u48 Z2453 48),Z3800⟩,⟨Z638,Z1789,(R Z2778 u22 22),(R Z3922 u23 23)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u56 Z2014 56),Z3112,(R Z4022 u23 23)⟩,⟨(R u18 Z1306 18),(R u48 Z2230 48),Z3596,Z4116⟩⟩⟩,⟨⟨⟨⟨Z88,Z4149,Z88,Z88⟩,Z1381,Z2281,Z3661⟩,⟨(R u1 Z423 1),(R u32 Z1607 32),(R u98 (R u82 Z2583 82) 98),Z3848⟩,⟨Z707,Z1852,Z2920,Z3947⟩,⟨Z1023,Z2091,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4047⟩⟩,⟨⟨Z172,Z1429,(R u48 Z2332 48),Z3722⟩,⟨(R u79 Z545 79),(R u98 (R u65 Z1695 65) 98),(R u56 Z2653 56),Z3881⟩,⟨(R u32 Z789 32),Z1899,Z2968,Z3985⟩,⟨(R u82 Z1120 82),(R u98 Z2151 98),Z3410,Z4080⟩⟩,⟨⟨(R u65 Z232 65),Z1478,(R Z2376 u112 112),Z3762⟩,⟨Z610,Z1752,(R u119 Z2727 119),(R Z3907 u8 8)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1950 98),Z3015,Z4007⟩,⟨Z1262,Z2200,Z3521,Z4101⟩⟩,⟨⟨(R u79 Z334 79),(R u32 Z1513 32),(R (R u48 Z2460 48) u64 64),Z3808⟩,⟨(R u79 Z647 79),Z1795,(R Z2801 u120 120),Z3927⟩,⟨(R (R Z940 u20 20) u23 23),(R u56 (R u48 Z2025 48) 56),(R (R Z3120 u123 123) u128 128),(R Z4027 u23 23)⟩,⟨(R u82 Z1323 82),(R u48 Z2240 48),Z3615,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4153,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1393 u95 95) u123 123),(R Z2300 u61 61),Z3680⟩,⟨Z460,(R u32 Z1618 32),Z2597,Z3859⟩,⟨Z718,Z1867,(R (R Z2934 u59 59) u61 61),Z3951⟩,⟨Z1051,(R Z2112 u73 73),Z3321,Z4052⟩⟩,⟨⟨(R Z191 u66 66),(R Z1441 u96 96),(R u48 Z2342 48),Z3735⟩,⟨(R u79 Z555 79),(R u98 Z1730 98),Z2681,Z3885⟩,⟨(R u79 Z804 79),Z1905,Z2977,Z3992⟩,⟨(R (R Z1176 u88 88) u95 95),(R u98 Z2158 98),Z3458,Z4084⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1495 u95 95) u125 125),(R u63 (R u48 Z2385 48) 63),Z3773⟩,⟨Z614,Z1764,(R u119 Z2738 119),(R Z3912 u8 8)⟩,⟨(R u82 Z902 82),(R Z1979 u55 55),Z3085,Z4013⟩,⟨(R Z1282 u73 73),(R (R Z2219 u111 111) u123 123),Z3572,Z4106⟩⟩,⟨⟨(R u79 Z343 79),Z1532,Z2512,Z3823⟩,⟨Z654,(R u34 Z1810 34),(R u127 (R u119 Z2846 119) 127),Z3932⟩,⟨Z952,(R (R Z2062 u112 112) u120 120),Z3194,(R Z4032 u23 23)⟩,⟨(R u82 Z1332 82),Z2252,Z3619,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4132,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1363 u59 59),Z2265,Z3637⟩,⟨Z401,Z1545,Z2539,Z3830⟩,⟨(R Z669 u73 73),(R u98 Z1828 98),(R (R u119 Z2855 119) u120 120),Z3938⟩,⟨Z967,Z2074,Z3222,Z4038⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4160,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1404,(R (R Z2323 u111 111) u125 125),Z3697⟩,⟨Z516,(R u34 (R u1 Z1663 1) 34),(R (R Z2620 u55 55) u59 59),Z3868⟩,⟨(R (R u79 Z771 79) u95 95),Z1880,Z2958,Z3958⟩,⟨Z1069,(R u34 Z2122 34),Z3328,Z4058⟩⟩,⟨⟨(R u1 Z207 1),Z1452,Z2361,Z3745⟩,⟨Z565,(R u98 Z1737 98),Z2700,(R Z3899 u8 8)⟩,⟨Z830,(R u34 Z1922 34),Z2992,Z3997⟩,⟨Z1247,Z2172,Z3495,Z4092⟩⟩,⟨⟨(R (R (R Z321 u8 8) u15 15) u23 23),(R u32 Z1501 32),(R u63 Z2399 63),Z3789⟩,⟨Z625,Z1777,(R u56 Z2755 56),Z3918⟩,⟨(R u82 Z910 82),(R Z2006 u111 111),(R (R Z3094 u59 59) u64 64),(R Z4018 u23 23)⟩,⟨(R u18 Z1297 18),(R u48 Z2224 48),Z3591,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4144,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1369,(R Z2274 u112 112),Z3644⟩,⟨(R u1 Z417 1),(R u63 (R u32 Z1557 32) 63),(R u34 (R u18 Z2560 18) 34),Z3837⟩,⟨Z701,(R u98 Z1839 98),(R u56 (R u24 Z2878 24) 56),(R Z3943 u23 23)⟩,⟨(R u82 Z1010 82),Z2083,(R (R Z3226 u125 125) u128 128),Z4043⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4167,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1423,Z2329,Z3718⟩,⟨Z532,(R u98 (R u65 Z1689 65) 98),(R Z2644 u123 123),Z3876⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z1893,(R (R Z2964 u123 123) u125 125),(R Z3982 u23 23)⟩,⟨(R u82 Z1107 82),(R u34 Z2134 34),Z3341,Z4063⟩⟩,⟨⟨(R u65 Z221 65),(R Z1470 u61 61),Z2365,Z3759⟩,⟨Z594,(R u98 (R Z1745 u66 66) 98),(R (R Z2722 u55 55) u61 61),(R Z3904 u8 8)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1943 98),Z2998,Z4004⟩,⟨Z1256,(R Z2193 u59 59),Z3505,Z4098⟩⟩,⟨⟨(R u79 Z331 79),Z1507,(R (R u48 Z2456 48) u64 64),Z3801⟩,⟨(R Z639 u15 15),Z1790,Z2787,Z3923⟩,⟨Z917,(R u48 Z2016 48),Z3113,(R Z4023 u23 23)⟩,⟨(R u82 Z1316 82),Z2233,Z3602,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4150,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1389 u95 95) u123 123),Z2285,Z3665⟩,⟨(R u1 Z424 1),(R u32 (R u24 Z1608 24) 32),(R u98 (R u82 Z2586 82) 98),Z3849⟩,⟨Z713,Z1854,Z2921,Z3948⟩,⟨Z1043,Z2093,Z3317,Z4048⟩⟩,⟨⟨Z173,Z1430,(R u48 Z2333 48),Z3724⟩,⟨Z546,(R u34 Z1719 34),Z2655,Z3882⟩,⟨(R u48 Z790 48),Z1900,Z2969,Z3986⟩,⟨(R u82 Z1121 82),(R u98 Z2152 98),Z3439,Z4081⟩⟩,⟨⟨(R u65 Z233 65),Z1479,(R Z2377 u112 112),Z3763⟩,⟨Z611,Z1754,(R u119 Z2729 119),(R Z3908 u8 8)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1955,Z3016,Z4008⟩,⟨Z1265,Z2205,Z3524,Z4102⟩⟩,⟨⟨(R u79 Z335 79),(R u32 Z1516 32),Z2488,Z3810⟩,⟨(R u79 Z648 79),Z1799,(R Z2802 u120 120),Z3928⟩,⟨Z948,(R u56 (R u48 Z2028 48) 56),(R Z3121 u123 123),(R Z4028 u23 23)⟩,⟨(R u82 Z1325 82),(R u48 Z2241 48),Z3616,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4155,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1394,(R Z2302 u61 61),Z3682⟩,⟨Z471,(R u32 (R u24 Z1620 24) 32),Z2598,Z3860⟩,⟨Z722,Z1868,(R (R Z2935 u59 59) u61 61),Z3953⟩,⟨Z1057,(R Z2114 u73 73),Z3323,Z4053⟩⟩,⟨⟨(R Z193 u66 66),(R Z1443 u96 96),(R u48 Z2343 48),Z3737⟩,⟨(R u79 Z556 79),(R u98 Z1731 98),Z2682,Z3886⟩,⟨(R u79 Z805 79),(R u34 Z1906 34),Z2978,Z3993⟩,⟨Z1235,(R u98 Z2160 98),Z3488,Z4088⟩⟩,⟨⟨Z244,(R (R Z1496 u95 95) u125 125),(R u63 (R u48 Z2388 48) 63),Z3774⟩,⟨Z615,Z1765,(R u119 Z2739 119),(R Z3913 u8 8)⟩,⟨(R u82 Z903 82),(R Z1982 u55 55),Z3087,Z4014⟩,⟨(R Z1285 u73 73),(R Z2220 u123 123),Z3574,Z4107⟩⟩,⟨⟨(R u79 Z344 79),Z1533,Z2513,Z3826⟩,⟨(R u79 Z658 79),(R u34 Z1811 34),(R u127 (R u119 Z2847 119) 127),Z3933⟩,⟨Z960,Z2064,(R (R Z3198 u61 61) u64 64),(R Z4033 u23 23)⟩,⟨(R u82 Z1334 82),Z2253,Z3620,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4141,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1364 u59 59),Z2269,Z3639⟩,⟨(R Z402 u88 88),Z1546,Z2541,Z3831⟩,⟨Z671,(R u98 Z1829 98),(R u56 Z2871 56),Z3939⟩,⟨(R u82 Z998 82),Z2076,Z3223,Z4039⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4161,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1406 32),(R (R Z2325 u111 111) u125 125),Z3703⟩,⟨Z521,(R u34 (R u1 Z1666 1) 34),Z2623,Z3873⟩,⟨(R (R u79 Z772 79) u111 111),Z1886,(R (R Z2959 u123 123) u125 125),Z3959⟩,⟨Z1071,(R u34 Z2125 34),Z3333,Z4059⟩⟩,⟨⟨(R u1 Z211 1),Z1455,Z2362,Z3749⟩,⟨Z569,(R u98 Z1739 98),Z2706,(R (R Z3900 u8 8) u23 23)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1936 98),Z2994,Z3998⟩,⟨Z1248,Z2174,Z3496,Z4093⟩⟩,⟨⟨(R u79 Z328 79),(R u32 Z1503 32),(R u48 Z2446 48),Z3791⟩,⟨Z628,Z1780,(R u56 Z2756 56),Z3920⟩,⟨(R u82 Z912 82),Z2011,(R (R Z3096 u59 59) u64 64),(R Z4020 u23 23)⟩,⟨(R u18 Z1299 18),(R u48 Z2228 48),Z3593,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4147,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1370,(R Z2275 u112 112),Z3649⟩,⟨(R u1 Z420 1),(R u63 (R u32 Z1560 32) 63),(R u34 (R u18 Z2561 18) 34),Z3840⟩,⟨Z702,(R u98 Z1841 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3944⟩,⟨(R u82 Z1011 82),Z2086,(R (R Z3227 u125 125) u128 128),Z4044⟩⟩,⟨⟨(R u65 Z130 65),Z1424,(R u48 Z2330 48),Z3719⟩,⟨(R u79 Z543 79),(R u98 (R u65 Z1692 65) 98),Z2647,Z3878⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1894,Z2965,Z3983⟩,⟨(R u82 Z1108 82),(R u98 Z2145 98),Z3384,Z4064⟩⟩,⟨⟨(R u65 Z225 65),(R Z1471 u61 61),Z2374,Z3760⟩,⟨Z597,Z1746,(R (R Z2724 u55 55) u61 61),(R Z3905 u8 8)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1948 98),Z3003,Z4005⟩,⟨Z1259,(R Z2195 u59 59),Z3517,Z4099⟩⟩,⟨⟨Z332,Z1510,(R (R u48 Z2458 48) u64 64),Z3803⟩,⟨(R Z640 u15 15),Z1792,Z2788,Z3924⟩,⟨Z937,(R u56 Z2017 56),(R (R Z3118 u123 123) u128 128),(R Z4024 u23 23)⟩,⟨(R u82 Z1319 82),(R u48 Z2235 48),Z3613,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4151,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1390 u95 95) u123 123),(R Z2297 u61 61),Z3668⟩,⟨(R u1 Z426 1),(R u32 Z1612 32),(R u98 (R u82 Z2587 82) 98),Z3854⟩,⟨Z715,Z1860,Z2932,Z3949⟩,⟨(R (R Z1044 u22 22) u23 23),Z2096,Z3318,Z4049⟩⟩,⟨⟨Z184,Z1436,Z2339,Z3726⟩,⟨Z547,(R u34 Z1723 34),(R u56 Z2664 56),Z3883⟩,⟨(R u48 (R u32 Z793 32) 48),Z1901,Z2971,Z3990⟩,⟨Z1167,(R u98 Z2154 98),Z3445,Z4082⟩⟩,⟨⟨(R u65 Z237 65),Z1481,(R Z2378 u112 112),Z3764⟩,⟨Z612,Z1756,(R u119 Z2730 119),(R Z3910 u8 8)⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),Z1958,Z3017,Z4011⟩,⟨Z1268,Z2211,Z3553,Z4103⟩⟩,⟨⟨(R u79 Z340 79),Z1519,Z2499,Z3813⟩,⟨Z652,(R u34 Z1801 34),(R Z2805 u120 120),Z3929⟩,⟨Z949,Z2041,(R (R Z3122 u123 123) u128 128),(R Z4029 u23 23)⟩,⟨(R u82 Z1329 82),(R u48 Z2242 48),Z3617,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4156,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u32 Z1395 32),Z2307,Z3683⟩,⟨(R (R Z509 u66 66) u73 73),(R u32 (R u24 Z1623 24) 32),(R (R Z2615 u55 55) u59 59),Z3861⟩,⟨(R u79 Z751 79),Z1874,(R (R Z2938 u59 59) u61 61),Z3954⟩,⟨Z1058,(R Z2115 u73 73),Z3324,Z4054⟩⟩,⟨⟨Z194,(R Z1445 u96 96),(R u48 Z2344 48),Z3738⟩,⟨(R u79 Z557 79),(R u98 Z1732 98),Z2693,(R Z3895 u8 8)⟩,⟨(R u79 Z808 79),(R u34 Z1910 34),Z2989,Z3994⟩,⟨Z1236,(R u98 Z2161 98),Z3489,Z4089⟩⟩,⟨⟨Z275,(R (R Z1497 u95 95) u125 125),(R u63 (R u48 Z2390 48) 63),Z3784⟩,⟨Z616,Z1766,Z2745,(R Z3915 u8 8)⟩,⟨(R u82 Z906 82),(R Z1983 u55 55),Z3091,Z4015⟩,⟨(R Z1286 u73 73),(R (R Z2221 u111 111) u123 123),Z3575,Z4108⟩⟩,⟨⟨(R u79 Z346 79),Z1534,Z2525,Z3827⟩,⟨(R u79 Z659 79),(R u34 Z1813 34),(R u127 (R u119 Z2849 119) 127),Z3934⟩,⟨Z961,Z2065,(R (R Z3199 u61 61) u64 64),Z4034⟩,⟨Z1341,Z2257,Z3632,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4142,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1366 u59 59),(R Z2271 u112 112),Z3641⟩,⟨(R Z403 u88 88),(R Z1547 u96 96),(R u34 (R u18 Z2551 18) 34),Z3833⟩,⟨Z694,(R u98 Z1836 98),(R u56 (R u24 Z2872 24) 56),Z3941⟩,⟨(R u82 Z999 82),Z2077,(R (R Z3224 u125 125) u128 128),Z4040⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4165,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1407 32),(R (R Z2326 u111 111) u125 125),Z3706⟩,⟨Z522,(R u34 (R u1 Z1668 1) 34),(R u119 Z2626 119),Z3874⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1887,(R (R Z2960 u123 123) u125 125),Z3960⟩,⟨Z1072,(R u34 Z2128 34),Z3335,Z4060⟩⟩,⟨⟨(R u1 Z212 1),Z1464,Z2363,Z3756⟩,⟨Z571,(R u98 Z1740 98),Z2719,(R Z3901 u8 8)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1937 98),Z2995,Z4002⟩,⟨Z1251,Z2179,Z3498,Z4094⟩⟩,⟨⟨Z329,(R u32 Z1504 32),(R u48 Z2448 48),Z3799⟩,⟨Z637,Z1781,(R u56 Z2767 56),Z3921⟩,⟨(R u82 Z914 82),(R u48 Z2013 48),Z3111,(R Z4021 u23 23)⟩,⟨(R u18 Z1303 18),(R u48 Z2229 48),Z3594,Z4114⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4148,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,Z1375,Z2276,Z3651⟩,⟨(R u1 Z421 1),(R u63 Z1566 63),(R u98 (R u82 Z2577 82) 98),Z3847⟩,⟨Z704,Z1850,Z2912,Z3945⟩,⟨(R Z1021 u88 88),Z2089,(R u63 Z3246 63),Z4045⟩⟩,⟨⟨Z139,Z1428,(R u48 Z2331 48),Z3721⟩,⟨(R u79 Z544 79),(R u98 (R u65 Z1694 65) 98),(R u56 Z2652 56),Z3880⟩,⟨Z777,Z1898,Z2966,Z3984⟩,⟨(R u82 Z1109 82),(R u98 Z2148 98),Z3385,Z4079⟩⟩,⟨⟨(R u65 Z231 65),(R Z1473 u61 61),Z2375,Z3761⟩,⟨Z601,Z1751,(R (R Z2726 u55 55) u61 61),(R Z3906 u8 8)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1949 98),Z3004,Z4006⟩,⟨Z1260,(R Z2196 u59 59),Z3519,Z4100⟩⟩,⟨⟨Z333,(R u32 Z1512 32),(R (R u48 Z2459 48) u64 64),Z3806⟩,⟨(R u79 Z646 79),Z1794,Z2789,Z3926⟩,⟨(R (R Z938 u20 20) u23 23),(R u56 (R u48 Z2019 48) 56),(R (R Z3119 u123 123) u128 128),(R Z4026 u23 23)⟩,⟨(R u82 Z1322 82),(R u48 Z2236 48),Z3614,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4152,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1392 u95 95) u123 123),(R Z2299 u61 61),Z3670⟩,⟨Z429,(R u32 (R u24 Z1617 24) 32),Z2594,Z3858⟩,⟨Z716,Z1866,(R (R Z2933 u59 59) u61 61),Z3950⟩,⟨(R (R Z1046 u22 22) u23 23),Z2102,Z3319,Z4051⟩⟩,⟨⟨Z185,Z1440,(R u48 Z2341 48),Z3733⟩,⟨Z548,(R u34 (R Z1729 u2 2) 34),(R Z2671 u20 20),Z3884⟩,⟨(R u48 (R u32 Z796 32) 48),Z1904,Z2972,Z3991⟩,⟨(R u119 Z1168 119),(R u98 Z2157 98),Z3446,Z4083⟩⟩,⟨⟨(R u65 Z238 65),Z1490,(R Z2379 u112 112),Z3765⟩,⟨Z613,Z1763,Z2732,(R Z3911 u8 8)⟩,⟨(R u82 Z901 82),Z1959,Z3071,Z4012⟩,⟨Z1274,(R (R Z2217 u111 111) u123 123),Z3559,Z4104⟩⟩,⟨⟨(R u79 Z341 79),(R Z1525 u22 22),Z2511,Z3817⟩,⟨Z653,(R u34 Z1802 34),(R u127 (R u119 Z2843 119) 127),Z3930⟩,⟨Z951,Z2044,Z3177,(R Z4031 u23 23)⟩,⟨(R u82 Z1331 82),Z2247,Z3618,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4157,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1400 32),Z2309,Z3684⟩,⟨(R (R Z510 u66 66) u73 73),(R (R u32 Z1629 32) u64 64),(R (R Z2616 u55 55) u59 59),Z3863⟩,⟨(R u79 Z752 79),Z1875,Z2946,Z3955⟩,⟨Z1063,(R Z2116 u73 73),Z3325,Z4055⟩⟩,⟨⟨(R u1 Z205 1),(R Z1446 u96 96),(R u48 Z2345 48),Z3739⟩,⟨Z558,(R u98 Z1735 98),(R Z2694 u120 120),(R Z3896 u8 8)⟩,⟨Z814,(R u34 Z1916 34),Z2990,Z3995⟩,⟨Z1239,(R u98 Z2163 98),Z3491,Z4090⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1499 u95 95) u125 125),(R u63 Z2394 63),Z3786⟩,⟨Z618,Z1768,(R Z2751 u125 125),(R Z3916 u8 8)⟩,⟨(R u82 Z907 82),(R Z1984 u55 55),(R (R Z3092 u59 59) u64 64),Z4016⟩,⟨(R u18 Z1290 18),(R (R Z2222 u111 111) u123 123),Z3579,Z4109⟩⟩,⟨⟨Z349,Z1535,Z2537,Z3828⟩,⟨(R u79 Z660 79),(R u98 Z1826 98),(R u127 (R u119 Z2850 119) 127),Z3935⟩,⟨Z963,Z2067,(R (R Z3200 u61 61) u64 64),Z4036⟩,⟨Z1342,Z2258,Z3633,Z4130⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
