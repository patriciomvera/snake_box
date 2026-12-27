import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s1091955 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 15906513101) (lf 3449251) (lf 9518817198302440800262)) (node (lf 118209782145159) (lf 9150593986187843240136) (lf 16241279040) (lf 118209782145159)) (node (lf 12416524455) (lf 1067481769849749676) (lf 12416524455) (lf 12416524455)) (node (lf 1515577) (lf 3309861) (lf 1515577) (lf 1515577))) (node (node (lf 110511187435657) (lf 53331750412305) (lf 10939990040) (lf 110511187435657)) (node (lf 85837127663781805736280076) (lf 1008927827197264028) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7315234859) (lf 1666395641519816754) (lf 7315234859) (lf 7315234859)) (node (lf 4094009373) (lf 3440975) (lf 4094009373) (lf 4094009373))) (node (node (lf 1171471) (lf 120410953375891) (lf 827422) (lf 1171471)) (node (lf 35736342732825) (lf 1941733) (lf 35736342732825) (lf 35736342732825)) (node (lf 62126769446929) (lf 136905641238713) (lf 62126769446929) (lf 62126769446929)) (node (lf 1679561) (lf 3318163) (lf 1679561) (lf 1679561))) (node (node (lf 10403111059) (lf 118761685827734) (lf 12214337590) (lf 10403111059)) (node (lf 10773348927599370633250) (lf 136905372803273) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 16443154611) (lf 3162371) (lf 16443154611) (lf 16443154611)) (node (lf 15638012103) (lf 3285391) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 1204363) (lf 1695823) (lf 3391869) (lf 1204363)) (node (lf 84628054252200188107210760) (lf 1558296054712647706) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 15637881001) (lf 1657386792527724592) (lf 15637881001) (lf 15637881001)) (node (lf 101717107875993) (lf 3326251) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 9597722763) (lf 132505178595533) (lf 10469507100) (lf 9597722763)) (node (lf 10551681742394114621454) (lf 1585320401323032608) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 15906250925) (lf 8121131123) (lf 15906250925) (lf 15906250925)) (node (lf 532535) (lf 3359063) (lf 532535) (lf 532535))) (node (node (lf 113811198713999) (lf 7852433491) (lf 16107044894) (lf 113811198713999)) (node (lf 53330676293661) (lf 1612345848116068390) (lf 53330676293661) (lf 53330676293661)) (node (lf 132503030849705) (lf 136905573990584) (lf 132503030849705) (lf 132503030849705)) (node (lf 125358554317000) (lf 3490145) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 14161240211) (lf 66526426882073) (lf 133053390143546) (lf 14161240211)) (node (lf 1482921) (lf 9150666052578913616040) (lf 1482921) (lf 1482921)) (node (lf 16443220149) (lf 3449251) (lf 16443220149) (lf 16443220149)) (node (lf 1663051) (lf 3457393) (lf 1663051) (lf 1663051)))) (node (node (node (lf 10134610055) (lf 1504245711217672206) (lf 3506557) (lf 10134610055)) (node (lf 50029859676187) (lf 53332555817045) (lf 50029859676187) (lf 50029859676187)) (node (lf 96218878664843) (lf 132507057660081) (lf 96218878664843) (lf 96218878664843)) (node (lf 12685107379) (lf 3522881) (lf 12685107379) (lf 12685107379))) (node (node (lf 11476787339) (lf 132506252353741) (lf 12214255646) (lf 11476787339)) (node (lf 35736342749213) (lf 123709823844512) (lf 35736342749213) (lf 35736342749213)) (node (lf 97318524477583) (lf 136905641074869) (lf 97318524477583) (lf 97318524477583)) (node (lf 4362575929) (lf 3490135) (lf 4362575929) (lf 4362575929))) (node (node (lf 82209907429036952849072140) (lf 16443449557) (lf 524323) (lf 82209907429036952849072140)) (node (lf 88521156264080) (lf 127008761233574) (lf 88521156264080) (lf 88521156264080)) (node (lf 102816619602099) (lf 1925339) (lf 102816619602099) (lf 102816619602099)) (node (lf 56630151012359) (lf 3424615) (lf 56630151012359) (lf 56630151012359))) (node (node (lf 1237015) (lf 136903762043093) (lf 14362001472) (lf 1237015)) (node (lf 1368103) (lf 1630362445917470762) (lf 1368103) (lf 1368103)) (node (lf 101717107859607) (lf 3375377) (lf 101717107859607) (lf 101717107859607)) (node (lf 129206509461643) (lf 3391859) (lf 129206509461643) (lf 129206509461643)))) (node (node (node (lf 13355901063) (lf 114363102445710) (lf 9664200720) (lf 13355901063)) (node (lf 120409073868947) (lf 6241869853) (lf 120409073868947) (lf 120409073868947)) (node (lf 129204361715851) (lf 132506990543024) (lf 129204361715851) (lf 129204361715851)) (node (lf 846779546229620890) (lf 3293509) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 7453250302387237781643) (lf 63228026200147) (lf 13825064990) (lf 7453250302387237781643)) (node (lf 53328528793625) (lf 1089999767986790562) (lf 53328528793625) (lf 53328528793625)) (node (lf 96768768688270) (lf 1693419988130267192) (lf 96768768688270) (lf 96768768688270)) (node (lf 4362477601) (lf 3440987) (lf 4362477601) (lf 4362477601))) (node (node (lf 1204243) (lf 1540278906820018198) (lf 16241680498) (lf 1204243)) (node (lf 1368227) (lf 66527500754985) (lf 1368227) (lf 1368227)) (node (lf 8929061900174174208146) (lf 208914994790492) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1035945575462789254) (lf 3391851) (lf 1035945575462789254) (lf 1035945575462789254))) (node (node (lf 100615582834835) (lf 136903762043033) (lf 1876032) (lf 100615582834835)) (node (lf 127005875314855) (lf 7584194667) (lf 127005875314855) (lf 127005875314855)) (node (lf 101167352135830) (lf 3522845) (lf 101167352135830) (lf 101167352135830)) (node (lf 7315628109) (lf 3252619) (lf 7315628109) (lf 7315628109))))) (node (node (node (node (lf 1138823) (lf 14027432077) (lf 3473785) (lf 1138823)) (node (lf 963853893275631750) (lf 1794139) (lf 16643981376) (lf 963853893275631750)) (node (lf 15637749927) (lf 1974385) (lf 15637749927) (lf 15637749927)) (node (lf 66524816023577) (lf 3162411) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 900812294115631238) (lf 62127843434513) (lf 102264782405656) (lf 900812294115631238)) (node (lf 2080595991) (lf 1843297) (lf 2080595991) (lf 2080595991)) (node (lf 11879686315) (lf 1666395641519685682) (lf 11879686315) (lf 11879686315)) (node (lf 103916399665309) (lf 3457359) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 43432789811215) (lf 133605092909203) (lf 1875998) (lf 43432789811215)) (node (lf 53328528777241) (lf 2007269) (lf 53328528777241) (lf 53328528777241)) (node (lf 97318524526737) (lf 136904835801273) (lf 97318524526737) (lf 97318524526737)) (node (lf 1745097) (lf 3375457) (lf 1745097) (lf 1745097))) (node (node (lf 12013723795) (lf 118211594469526) (lf 12482773050) (lf 12013723795)) (node (lf 1384611) (lf 136905372803241) (lf 1384611) (lf 1384611)) (node (lf 12685090997) (lf 3260675) (lf 12685090997) (lf 12685090997)) (node (lf 14564335817) (lf 3375473) (lf 14564335817) (lf 14564335817)))) (node (node (node (lf 1335435) (lf 1504246261309063238) (lf 3416479) (lf 1335435)) (node (lf 7969822190145161576596) (lf 1558296054712582170) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1400875) (lf 1657386792259289136) (lf 1400875) (lf 1400875)) (node (lf 136901614297257) (lf 3277107) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 10403029131) (lf 123709085573321) (lf 119857237147676) (lf 10403029131)) (node (lf 1318945) (lf 1585320401054597152) (lf 1318945) (lf 1318945)) (node (lf 15906349229) (lf 66528306159701) (lf 15906349229) (lf 15906349229)) (node (lf 532511) (lf 3408215) (lf 532511) (lf 532511))) (node (node (lf 113811198697611) (lf 5704933397) (lf 16241279006) (lf 113811198697611)) (node (lf 53330676293657) (lf 1612345298024710182) (lf 53330676293657) (lf 53330676293657)) (node (lf 132503030849681) (lf 136904768684216) (lf 132503030849681) (lf 132503030849681)) (node (lf 1630279) (lf 3514795) (lf 1630279) (lf 1630279))) (node (node (lf 7748434236364146507923) (lf 66526963769369) (lf 136351925076026) (lf 7748434236364146507923)) (node (lf 1482925) (lf 1925227) (lf 1482925) (lf 1482925)) (node (lf 30239992635415) (lf 3482023) (lf 30239992635415) (lf 30239992635415)) (node (lf 58829979623499) (lf 3482023) (lf 58829979623499) (lf 58829979623499)))) (node (node (node (lf 11208351879) (lf 114912858267791) (lf 3539325) (lf 11208351879)) (node (lf 50029859659787) (lf 53332555817037) (lf 50029859659787) (lf 50029859659787)) (node (lf 129204361732267) (lf 132506789224625) (lf 129204361732267) (lf 129204361732267)) (node (lf 12550824107) (lf 3547567) (lf 12550824107) (lf 12550824107))) (node (node (lf 11476885643) (lf 132506252353737) (lf 12482723870) (lf 11476885643)) (node (lf 53328528793629) (lf 123709823778976) (lf 53328528793629) (lf 53328528793629)) (node (lf 96218744414351) (lf 1103514964915290292) (lf 96218744414351) (lf 96218744414351)) (node (lf 4362575921) (lf 3539287) (lf 4362575921) (lf 4362575921))) (node (node (lf 82209907429036952849072136) (lf 1540279456911474758) (lf 1335360) (lf 82209907429036952849072136)) (node (lf 123156108116112) (lf 1908841) (lf 123156108116112) (lf 123156108116112)) (node (lf 100617462112403) (lf 1925307) (lf 100617462112403) (lf 100617462112403)) (node (lf 56630687883271) (lf 3457383) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 47830836387863) (lf 123709622509769) (lf 14630469696) (lf 47830836387863)) (node (lf 100617059377319) (lf 1630361895557480490) (lf 100617059377319) (lf 100617059377319)) (node (lf 100617327796375) (lf 3490065) (lf 100617327796375) (lf 100617327796375)) (node (lf 1053962173263995018) (lf 3424627) (lf 1053962173263995018) (lf 1053962173263995018)))) (node (node (node (lf 13356032135) (lf 113813011087502) (lf 123154966773776) (lf 13356032135)) (node (lf 120409073868939) (lf 6510321693) (lf 120409073868939) (lf 120409073868939)) (node (lf 8633913990596238000266) (lf 132506722107568) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1548349) (lf 3342661) (lf 1548349) (lf 1548349))) (node (node (lf 86321394720907) (lf 63228026216531) (lf 14362001438) (lf 86321394720907)) (node (lf 35736342749201) (lf 860261) (lf 35736342749201) (lf 35736342749201)) (node (lf 96768768655502) (lf 1693419988130136120) (lf 96768768655502) (lf 96768768655502)) (node (lf 11806208974138999439392) (lf 3473755) (lf 11806208974138999439392) (lf 11806208974138999439392))) (node (node (lf 3422724115) (lf 119311441649815) (lf 12483674170) (lf 3422724115)) (node (lf 1400995) (lf 66528037642281) (lf 1400995) (lf 1400995)) (node (lf 1482805) (lf 208914994790460) (lf 1482805) (lf 1482805)) (node (lf 7047028807) (lf 3441003) (lf 7047028807) (lf 7047028807))) (node (node (lf 100615582834823) (lf 136904298930389) (lf 15435874368) (lf 100615582834823)) (node (lf 100617059360903) (lf 7315742765) (lf 100617059360903) (lf 100617059360903)) (node (lf 828762948696850582) (lf 3359007) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 7315496973) (lf 3375481) (lf 7315496973) (lf 7315496973))))) (node (node (node (node (lf 1204359) (lf 15906611405) (lf 3187075) (lf 1204359)) (node (lf 1253401) (lf 51133398278219) (lf 1253401) (lf 1253401)) (node (lf 12416589993) (lf 1657386792527921232) (lf 12416589993) (lf 12416589993)) (node (lf 101717107974297) (lf 3244331) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 1138699) (lf 62128917192721) (lf 10201071640) (lf 1138699)) (node (lf 2080595983) (lf 53332287299617) (lf 2080595983) (lf 2080595983)) (node (lf 12684992683) (lf 1666395090623021106) (lf 12684992683) (lf 12684992683)) (node (lf 103916399599773) (lf 3490127) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 96216999387275) (lf 1089990970819895442) (lf 15435874334) (lf 96216999387275)) (node (lf 35736342732817) (lf 1612345848116297798) (lf 35736342732817) (lf 35736342732817)) (node (lf 132503030849709) (lf 136905574121688) (lf 132503030849709) (lf 132503030849709)) (node (lf 1745101) (lf 3408225) (lf 1745101) (lf 1745101))) (node (node (lf 14161207443) (lf 1777753) (lf 117660227125306) (lf 14161207443)) (node (lf 1482915) (lf 8855486620552901755048) (lf 1482915) (lf 1482915)) (node (lf 12416622741) (lf 3293443) (lf 12416622741) (lf 12416622741)) (node (lf 15638077641) (lf 3408241) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 1335443) (lf 1504246261309063182) (lf 3441021) (lf 1335443)) (node (lf 7969822190145161576584) (lf 1558295504352788506) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 10994520700901422022666) (lf 132507057856721) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 136901614297241) (lf 3326259) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 11476770955) (lf 132506252353743) (lf 1335326) (lf 11476770955)) (node (lf 18144022470681) (lf 12986944727638820388896) (lf 18144022470681) (lf 18144022470681)) (node (lf 8707709976289488486540) (lf 136905641320661) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 483359) (lf 3424599) (lf 483359) (lf 483359))) (node (node (lf 113811198697607) (lf 14564368595) (lf 16643981342) (lf 113811198697607)) (node (lf 53330676293649) (lf 127558852821158) (lf 53330676293649) (lf 53330676293649)) (node (lf 1466419) (lf 1990875) (lf 1466419) (lf 1466419)) (node (lf 56630687899719) (lf 3359079) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 86321931657363) (lf 66526426767385) (lf 548928) (lf 86321931657363)) (node (lf 1876141) (lf 59930565173323) (lf 1876141) (lf 1876141)) (node (lf 101717107957927) (lf 3547567) (lf 101717107957927) (lf 101717107957927)) (node (lf 58829979639883) (lf 3506545) (lf 58829979639883) (lf 58829979639883)))) (node (node (node (lf 13355835527) (lf 114363102478534) (lf 3383707) (lf 13355835527)) (node (lf 102814874558611) (lf 6510321755) (lf 102814874558611) (lf 102814874558611)) (node (lf 102816082649227) (lf 132506990739664) (lf 102816082649227) (lf 102816082649227)) (node (lf 12550824091) (lf 3178821) (lf 12550824091) (lf 12550824091))) (node (node (lf 13624369291) (lf 8855378520966094717072) (lf 524318) (lf 13624369291)) (node (lf 18144022437905) (lf 63229100089443) (lf 18144022437905) (lf 18144022437905)) (node (lf 792729753094504590) (lf 2039929) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 4362575905) (lf 3359067) (lf 4362575905) (lf 4362575905))) (node (node (lf 114908697059469) (lf 1540279456911474710) (lf 14362632278) (lf 114908697059469)) (node (lf 352291) (lf 66528037642343) (lf 352291) (lf 352291)) (node (lf 102816619585683) (lf 1794235) (lf 102816619585683) (lf 102816619585683)) (node (lf 127008023109831) (lf 3506535) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 47830836371475) (lf 136904298930391) (lf 15033172032) (lf 47830836371475)) (node (lf 96218610196615) (lf 1062978719843958954) (lf 96218610196615) (lf 96218610196615)) (node (lf 828762948696850582) (lf 3522833) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6241755211) (lf 3473779) (lf 6241755211) (lf 6241755211)))) (node (node (node (lf 13745036271623) (lf 1712209) (lf 85772107743256) (lf 13745036271623)) (node (lf 1286173) (lf 123709890928797) (lf 1286173) (lf 1286173)) (node (lf 4094009387) (lf 1990771) (lf 4094009387) (lf 4094009387)) (node (lf 4362575925) (lf 3359055) (lf 4362575925) (lf 4362575925))) (node (node (lf 918820095555379338) (lf 63228026183699) (lf 14630469662) (lf 918820095555379338)) (node (lf 53328528793617) (lf 1876195) (lf 53328528793617) (lf 53328528793617)) (node (lf 96218677297294) (lf 1693419987324829752) (lf 96218677297294) (lf 96218677297294)) (node (lf 614467) (lf 3490139) (lf 614467) (lf 614467))) (node (node (lf 5570256915) (lf 118761685926086) (lf 1425472) (lf 5570256915)) (node (lf 1466531) (lf 136905372803303) (lf 1466531) (lf 1466531)) (node (lf 12416622771) (lf 208914994659388) (lf 12416622771) (lf 12416622771)) (node (lf 14027399367) (lf 3457387) (lf 14027399367) (lf 14027399367))) (node (node (lf 118209782161559) (lf 136904298930377) (lf 15704342592) (lf 118209782161559)) (node (lf 127005875364007) (lf 132507057873101) (lf 127005875364007) (lf 127005875364007)) (node (lf 101167352037526) (lf 3522847) (lf 101167352037526) (lf 101167352037526)) (node (lf 14027432139) (lf 3408249) (lf 14027432139) (lf 14027432139))))) (node (node (node (node (lf 1335431) (lf 8707854109071898132620) (lf 3375485) (lf 1335431)) (node (lf 84628054252200188107210772) (lf 1558296054712647754) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 15637815465) (lf 1657386792527921200) (lf 15637815465) (lf 15637815465)) (node (lf 136901614297269) (lf 3309867) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 5033517067) (lf 123709085573325) (lf 10469228572) (lf 5033517067)) (node (lf 2080563215) (lf 1585320401323098144) (lf 2080563215) (lf 2080563215)) (node (lf 12685025453) (lf 2007157) (lf 12685025453) (lf 12685025453)) (node (lf 532539) (lf 3539279) (lf 532539) (lf 532539))) (node (node (lf 96216999387271) (lf 1089990970954113170) (lf 15704342558) (lf 96216999387271)) (node (lf 53328528777233) (lf 1612345848116297766) (lf 53328528777233) (lf 53328528777233)) (node (lf 97318524493969) (lf 136905574121656) (lf 97318524493969) (lf 97318524493969)) (node (lf 1876181) (lf 3440993) (lf 1876181) (lf 1876181))) (node (node (lf 12013756563) (lf 66526963769431) (lf 119859250413626) (lf 12013756563)) (node (lf 1417385) (lf 9150634525732254580904) (lf 1417385) (lf 1417385)) (node (lf 16443187381) (lf 3326211) (lf 16443187381) (lf 16443187381)) (node (lf 15638143177) (lf 3441009) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 89070240874630) (lf 1504246261309030414) (lf 3473789) (lf 89070240874630)) (node (lf 1269787) (lf 1810525) (lf 1269787) (lf 1269787)) (node (lf 102816082665643) (lf 132507057856689) (lf 102816082665643) (lf 102816082665643)) (node (lf 1116994424494424216) (lf 3350935) (lf 1116994424494424216) (lf 1116994424494424216))) (node (node (lf 10403045515) (lf 123709085573265) (lf 1425438) (lf 10403045515)) (node (lf 18144022470673) (lf 123709823844560) (lf 18144022470673) (lf 18144022470673)) (node (lf 97318524510375) (lf 136905641320629) (lf 97318524510375) (lf 97318524510375)) (node (lf 450591) (lf 3473751) (lf 450591) (lf 450591))) (node (node (lf 927820697673220230) (lf 16443416787) (lf 1425571) (lf 927820697673220230)) (node (lf 123705863938193) (lf 127558852591782) (lf 123705863938193) (lf 123705863938193)) (node (lf 92484965266054652776169490) (lf 1990843) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 56630687948871) (lf 3408231) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 954862087519248530) (lf 123709622509781) (lf 13825065024) (lf 954862087519248530)) (node (lf 1026919682631073954) (lf 1630362445917470794) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 101717107957911) (lf 3383707) (lf 101717107957911) (lf 101717107957911)) (node (lf 58829979607051) (lf 3359091) (lf 58829979607051) (lf 58829979607051)))) (node (node (node (lf 11208417415) (lf 114363102478478) (lf 9663922192) (lf 11208417415)) (node (lf 102814874558603) (lf 53332555816989) (lf 102814874558603) (lf 102814874558603)) (node (lf 129205167055019) (lf 132506990739632) (lf 129205167055019) (lf 129205167055019)) (node (lf 12550758555) (lf 3227973) (lf 12550758555) (lf 12550758555))) (node (node (lf 13624500363) (lf 1728595) (lf 548894) (lf 13624500363)) (node (lf 35736342749209) (lf 1089997568963535010) (lf 35736342749209) (lf 35736342749209)) (node (lf 96768768688294) (lf 1693419988130267224) (lf 96768768688294) (lf 96768768688294)) (node (lf 4362543153) (lf 3391835) (lf 4362543153) (lf 4362543153))) (node (node (lf 6493974569610265067656) (lf 1540279456911376406) (lf 14631067738) (lf 6493974569610265067656)) (node (lf 417827) (lf 66527500755017) (lf 417827) (lf 417827)) (node (lf 133603213631667) (lf 133056612221114) (lf 133603213631667) (lf 133603213631667)) (node (lf 1035941177416278150) (lf 3359083) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 47830836371463) (lf 136903762043081) (lf 827456) (lf 47830836371463)) (node (lf 100616656707719) (lf 1941613) (lf 100616656707719) (lf 100616656707719)) (node (lf 101167352135846) (lf 3522841) (lf 101167352135846) (lf 101167352135846)) (node (lf 5167996941) (lf 3506547) (lf 5167996941) (lf 5167996941)))) (node (node (node (lf 40133852274697) (lf 62128917192783) (lf 10200793112) (lf 40133852274697)) (node (lf 85837127663781805736280084) (lf 1008927827197329564) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 3020251149) (lf 1666395641519816786) (lf 3020251149) (lf 3020251149)) (node (lf 4362575901) (lf 3408207) (lf 4362575901) (lf 4362575901))) (node (node (lf 918828892453732493) (lf 118211795902611) (lf 15033171998) (lf 918828892453732493)) (node (lf 53330676293663) (lf 1908965) (lf 53330676293663) (lf 53330676293663)) (node (lf 1450033) (lf 136905641238745) (lf 1450033) (lf 1450033)) (node (lf 11953940565911115726914) (lf 3539291) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 12013707411) (lf 118761685926038) (lf 1876142) (lf 12013707411)) (node (lf 1859747) (lf 136904835915945) (lf 1859747) (lf 1859747)) (node (lf 12148170901) (lf 208914457788476) (lf 12148170901) (lf 12148170901)) (node (lf 14564270279) (lf 3506539) (lf 14564270279) (lf 14564270279))) (node (node (lf 118209782145171) (lf 136904298930329) (lf 16107044928) (lf 118209782145171)) (node (lf 11879653543) (lf 132507057627309) (lf 11879653543) (lf 11879653543)) (node (lf 100617260679318) (lf 3178789) (lf 100617260679318) (lf 100617260679318)) (node (lf 14832738507) (lf 3424633) (lf 14832738507) (lf 14832738507))))))
set_option maxRecDepth 65536 in
private def p1091955 : Prog := (q (q (q (q (q (q (q (q (q (w 0x85a242c1e30391 0xf32243c21b03ba 0x10541bd4489882a 0xce41b5840286f7) (w 0xdb41c8440387a6 0x122e20083fe8723 0xc2c1ff840107cd 0x10041e343e78672)) (q (w 0xb5419b448d87fe 0xdee1bd83c2891f 0xb14248c48907f5 0xe02249c2d5091e) (w 0x6fc07083990782 0xe661b583d28703 0x100c16343d38596 0x8640fe84848807))) (q (q (w 0x125620a83e2890b 0xdca1b6c36d06f9 0x45c09e43738796 0x1ec07d817c86fb) (w 0x11840d78434892f 0x1216242821a88c3 0x2ee05f80bb0835 0x106e18d8201062d)) (q (w 0xb321e6c4950799 0x102c1e2449981fa 0x1154007449b8812 0x12761e583c888ab) (w 0xe921d1c3eb0745 0xdec15443a58796 0x10541da437b8152 0x3a250c3c3093f)))) (q (q (q (w 0x127c203445788ae 0x114e229800e8947 0x11d20eac1d50429 0x89c0e4437b86f6) (w 0xeb620083ac844f 0xfec1d4c4150751 0x69c0d68434894b 0x10262058408894f)) (q (w 0x12a608a804b0279 0x10c2255c02f0279 0x3740bf44ad8352 0x45c09b44af81b2) (w 0x12ce20a839c8963 0x102c1db44b58786 0x10f225bc3ab076f 0xeba25cc44b0476))) (q (q (w 0x6b422d44bb8732 0x10041d0445b885e 0xb3e07e82ce897b 0xdc25fc0fd0279) (w 0x12c10c821703b2 0x10cc254800e806f 0xd541a784b88953 0x11cc11d84808973)) (q (w 0x1172260c355069e 0x3a22ec42f0356 0x12bc007444f889e 0x112c15a8446895f) (w 0x1be0af806e8987 0x57e02581150271 0xb9a20dc1450835 0x131618c831703ca))))) (q (q (q (q (w 0x131e15f82c3068d 0x132603c815502f1 0x132e0f181e70635 0xf5a1b5c36b07d1) (w 0xfa61fd83d7882a 0x7ca1f9c40107e5 0x7f610c821b03fa 0xb6016803100ad)) (q (w 0x101a02bc41507dd 0x15c1f1421987ae 0x10561fd833c87df 0xffc1ae83690819) (w 0xc06160830086d3 0xd821ffc40907f9 0xcac19d4361880a 0x133e194844c899b))) (q (q (w 0xfea268c40b07e1 0x135619084d380ae 0xfc61f8840b079d 0x76226bc3250596) (w 0x10241f241dd83ba 0x86c0ee821687cb 0x4ec091811a83bb 0x36c09e411b827a)) (q (w 0xd7208dc11b01b2 0xaf415b44d98652 0x12541ce42b781be 0xf761f583dc873b) (w 0x49609281270271 0xf6207fc0ff0271 0xbe41af43d98816 0x77e0ef81d687d7)))) (q (q (q (w 0xc22205c26304be 0x10041e8449585f2 0xca41a284828803 0x41c17344db864e) (w 0x11c218ac3150632 0x9cc0e444dd84c6 0x9f40e444df84de 0xc7c269833a84fb)) (q (w 0x39e073818e89a7 0xd141a581670665 0x1386134833a82cf 0x136e18f82d309b5) (w 0xd141a4810905c9 0x89e1158226868b 0xd7a115c421001d 0xe521b7c36f080e))) (q (q (w 0xd860df800106c2 0x722071c0e3001d 0x71415042338466 0xf2c1f6429f853e) (w 0xac406782348543 0x33e0e281c3055e 0x8d6143836f0769 0x9f2158c2f905dd)) (q (w 0x8c4119427d84f6 0x7b4048828a8463 0x3fe07f813c8467 0xdbe01a802f042d) (w 0xe5614484a1054d 0x6fa150c2a10791 0xf2c1d8439b8736 0x97400c825e8763)))))) (q (q (q (q (q (w 0x108610e8214876b 0xf241e5841106bd 0xed40eb825c8793 0x72c132825c876b) (w 0x139600c817c89c7 0x139e1e383ad04a9 0x6fa274c0f90599 0xf941ac41bf872e)) (q (w 0x40c1724397860a 0xcda276c34b09d7 0x9d41da44ef891a 0x83425a82a8876b) (w 0xef61e583bc896b 0x82a1e5c4bd07a1 0x17c03743d1839e 0x1be06e815880bf))) (q (q (w 0xae20acc2c30665 0xafc17240df81be 0xb0e15f82e88573 0x53a172c2bf05cd) (w 0x35408640d781ae 0x33e14e80ce821b 0x20a7c42d0951 0xd9c000429d86ca)) (q (w 0x61b1800085cf 0xdd2070c37f01c1 0xe4c1bb42e98726 0xd8e1c983788667) (w 0x6fa1b2c4050705 0xf8400041bf87f2 0xa761e0829c8003 0xe321b3c38f0711)))) (q (q (q (w 0xe3c1734375871e 0x36606c800e85cf 0x3a072c0e5001d 0x37400740db81b6) (w 0xdde216800e81bb 0x3ba007c459001d 0x2c0774007800e 0x3600680ee8017)) (q (w 0xda06fc2bd01bd 0x7b41e840378006 0x2c00380dc81df 0xb5c16c8380857b) (w 0x86610c82b085b3 0x8ca1bcc4a30515 0x1c22742338532 0xf3a1bfc00b001a))) (q (q (w 0x128c14443818812 0xa2425b82548707 0x8ec13480730713 0xa1c1de83d4871b) (w 0xe3e0f681cf058a 0xa1c18f82ed06b1 0xe8c10842878812 0x104c1c881ba85db)) (q (w 0xe4600980d88377 0xa640cf83690675 0x134418f43698652 0x123c1f482b08727) (w 0xc821e0c329056a 0xc9c1a443d1829a 0xfa60e782c487c3 0xfe604882990511))))) (q (q (q (q (w 0x98a202c1cb04c5 0x117c1bf442d802a 0x113e17c835886ff 0x98412e80650489) (w 0x7e40fa82ee88b3 0x7e624d82a683eb 0xca4227445f86ba 0xb440f082cc889f)) (q (w 0x126e27382a6891f 0x5da159c2310565 0x57403744a382ae 0xd220aec17f02fa) (w 0xb840e444a984ca 0x9dc13881c8896f 0x3841b2810c84e3 0xd960aa817e81c3))) (q (q (w 0x12f615c80e902b1 0x128615384a10515 0x722273c1070571 0x31c15442fd85fa) (w 0x123415344f1844a 0x7040e28280891b 0xa061c580d6838b 0xc1618282a10555)) (q (w 0xaaa1c5c24d0489 0xec41fb44ef89de 0x13d611d825489e7 0xe6a129c23b04a5) (w 0xe4c1d5437586ea 0xa6c1e482a68727 0x13de12881588793 0xd7222fc29b08bd)))) (q (q (q (w 0x6440bb43e187c2 0x5c03280d889f3 0x13ee194831e80cb 0x4ea27ec2970729) (w 0x52c09c44ff808e 0xc4618881388a03 0x1052281c1450271 0x52c26544158752)) (q (w 0xcf424882c88a0b 0x59c25e83448923 0x12f61f8831e868b 0x19413045078596) (w 0x514262406584ba 0xfc61f883208a13 0x982285c3130271 0x18c06e438b8716))) (q (q (w 0x143e24583388a1b 0xb2a288c0fd02f9 0xe2c13145138396 0x125415082ac8a2b) (w 0x79c0f082608543 0xbcc1ec83ce855b 0x540ef45178596 0xb420efc26304be)) (q (w 0xd6a28cc013002a 0x132c17e43ff87fe 0x132e0f081d885fb 0xc1228dc2230615) (w 0x2f420c4305843e 0xe1a05ec475086a 0x3214ec10d053a 0x36c09b43878886))))))) (q (q (q (q (q (q (w 0x1c06c800b000e 0x1c1bb451d8016 0xe1c28fc4430016 0x14861338394870f) (w 0x4e409b802f0721 0x1476006851c8723 0x118623081ab0959 0x10e416a822307cd)) (q (w 0xf9e28c804d088a 0x7b424a839d0419 0x53c21c84ad8446 0x5b409e804107ce) (w 0x5140cc84170892 0x60428f81230286 0xd4c06f8447027e 0x112c1948355087a))) (q (q (w 0x66228fc433069e 0x147c00681550246 0xfaa28fc4430866 0x67c06282990376) (w 0x3ec1f3813c818b 0x314213809706ee 0x37c225843d0652 0xd4c1a78355088e)) (q (w 0x25406284268377 0xd540dd8447087a 0x147c20b844906a6 0x48c0938143028a) (w 0x11342198181027e 0x12e411a4123870e 0xa640f6819f0876 0x10f421381df05f2)))) (q (q (q (w 0xd5404a8069088e 0x43c09c819906a6 0x100a0ddc439070e 0xd3c22584c3099e) (w 0xfaa0efc44d06a6 0x77a11ac1ed06f2 0x1114078844d05aa 0xe1c087813701fa)) (q (w 0x10ec25c828886f3 0x994203825f093e 0xda414c819f06b6 0x112c21e8427099e) (w 0x23c1c8809500d2 0x4ac0cc834f06aa 0xde422484c505ee 0x4dc07e817102da))) (q (q (w 0x110c22681810246 0x48e2198387021e 0x130c26784d50671 0x11340a681570896) (w 0xde61ff833886d3 0x117425381230869 0x11840c4818d030a 0xf9e00684528247)) (q (w 0x11e40878115000e 0x1c00583e687ff 0x5141c843e788f2 0x3ec03d817e8807) (w 0x103416a850e89ab 0xa6407e835908f6 0x25c0178429027a 0x11cc0ca84d508a6))))) (q (q (q (q (w 0xd3c240832906aa 0x6561a9847d05f2 0x11bc026804b08a5 0x50c0208419095a) (w 0x5b409b813d027e 0x120c0c081950332 0xf9c22e83ff031a 0x11f423081850312)) (q (w 0x118c1aa847306a6 0x65609181ab094e 0x100c09b816d0331 0xffc0ca847f028a) (w 0xf9c22e84a708c6 0x6140c481230356 0x72c26e419588c2 0x12241fc82cb0476))) (q (q (w 0x1422206c1ab093e 0x113c1ac847f05ee 0x11ec15a840d080e 0x3c407e83290532) (w 0x11f424084730852 0xd54034809502fe 0x5540cc8353069e 0x120c23c819500f2)) (q (w 0x129c23183ff031a 0x6140c483e708ba 0x65609181ab08c2 0x11fc17c82d506f1) (w 0x3f4194847b098a 0xd3c09b847d0902 0x4ac241847906a6 0xf9c0ca819b024e)))) (q (q (q (w 0x48c0d5846307fe 0x11840c2818d0312 0x48e0c084a708ba 0xc5c18d82010601) (w 0x73c11d8506830b 0x636246833a8313 0x65611081ed0969 0x80623d81cf08e1)) (q (w 0xd660828101026d 0xeea1bcc23b0a41 0xa5c0ca440d87a6 0x4140808134889f) (w 0x12d607d813c891b 0xc6a26ac2ad05c9 0x7b410644dd8462 0xbb617683ba8a13))) (q (q (w 0xaaa287c0fb02fd 0xa6c21542218442 0xd3c28a42ab852a 0x83c0ed830a8857) (w 0xdc41b984b307da 0xdc6111801f00a6 0x111a063c0c7089d 0x3d427f437386a6)) (q (w 0x43c08a80db070e 0x11c02280d881eb 0x11e07a8139026e 0xb3207ac14701d2) (w 0xfb61a9834f01be 0x113e00880170275 0x5141c344ff8a1a 0x79c27545158292)))))) (q (q (q (q (q (w 0x13b2275c3470692 0x13ac0ac82510386 0x147e163844489db 0xaa2290c19b07d5) (w 0x14542174523843e 0xabe11882ae8a4b 0x10ca293c2310689 0x111c294c353094e)) (q (w 0x87414c839705f2 0x14ae22482d3064e 0xbbc18f8285072d 0x112c22384c305f2) (w 0x15c1aa843d06a6 0xc2c21983e307ae 0xcb421a8141034e 0x8bc1138449082e))) (q (q (w 0xc9c10e8443045a 0x109a117c44505a6 0x8bc13d852b019e 0x3bc1e582c4819f) (w 0x3be0e784470986 0x10ba162c4bd0589 0xc341c382f50226 0x149c19880cf05c6)) (q (w 0x874221820b03d2 0x8bc21c833f03ca 0x5ec21840cf856e 0x9640a6807102d6) (w 0x44e078823b0646 0x91422c800503ad 0xb220b5c3b5049e 0x13441d684010226)))) (q (q (q (w 0x3ba089c39f0742 0x10ec0e78113019e 0xc9c10e844b02d6 0x7941a082d30506) (w 0x8bc21c8445067e 0x99c1a5844c819f 0x48c04540ef84ca 0x79428582b88227)) (q (w 0x5ee034825e82d7 0xb1a105c07f06ed 0x93e1fa822f8732 0x4da171c381058d) (w 0x18c03740318062 0x4ea031c17d02ee 0x94417e40318062 0x1be1a58185068e))) (q (q (w 0x3c427a84bb058d 0xd0c0bc817700e2 0x130a17ec26505a6 0x118421982fd06a6) (w 0x69e18e8435034e 0xc92031c4f900c5 0xbf611d84f509e6 0xc2e08381030275)) (q (w 0x7ce0e081f3090d 0x97612e81e10695 0x7b415a840d0519 0xb2c25d8258861b) (w 0x10fa191c2b50476 0x2ee05d8417019a 0x3415e40bd817a 0xaf6040850e819b))))) (q (q (q (q (w 0xa7212ec27704b9 0x131c275427781aa 0xb6615d82d8853b 0x312196c3550855) (w 0x4421640c58282 0xe5e0a584dc8703 0xdfa1dac23b09f9 0xc6415f812b0a3a)) (q (w 0x704180437f8636 0xc0614a83788383 0xafe15f82c1062d 0x1312160c1d704c1) (w 0x5f21bcc0fd01e6 0x70417243cb8022 0x100607e829c8383 0xb0e166848f0585))) (q (q (w 0x128212bc41504ad 0x12c1bb440d852e 0x14340bb4415809a 0x54e0a981768857) (w 0x10b61a3816102f1 0xbca218c1ed0519 0x65420b448783da 0x57c0cac0450872)) (q (w 0x123e02084a70866 0x562007c301001d 0x37a180c251069e 0x1f40bc44a186a6) (w 0x12f628484388977 0xbe415a82e306b5 0x24414c838c85c7 0x3360a880cc871b)))) (q (q (q (w 0xb5419083ef060d 0x47407043ef856a 0xaec16d80d5004e 0xc1c15882f106b6) (w 0x15c1b583dd080e 0xca4253832107ea 0xd5421e40d585f2 0x47625c843a81c3)) (q (w 0x10ec22284c307d1 0x4341b3839a8577 0x27c144811f0496 0x9c0de84a70142) (w 0x27e1a784c2804f 0x10241f5819f0869 0x32421a411f878a 0xe1a125c2a9037b))) (q (q (w 0x3cc144c0470286 0xb6e0bc817d02a2 0x1f416980ef0875 0xddc0af813f060e) (w 0x103c1b582db00f6 0x10d422e819f07d6 0x10e40de82a70992 0x13c420b824b043e)) (q (w 0x10cc23082f9023e 0x10cc1b98123094e 0x1ee20f843f094e 0xb4c13c83530575) (w 0xc5c1a480fd0872 0x1454267813702be 0x48c0ab81510896 0x129c219845d022a)))))))) (q (q (q (q (q (q (q (w 0x126a08fc461064e 0x5e421d80710972 0xbdc244811f0976 0xa9c1e4845f0786) (w 0x67c064812308c2 0x47e2538433086a 0x73c10e80370871 0x122424e82c90552)) (q (w 0xc9c1ae84070822 0x113416982e10692 0x3f413380ef088a 0x12ec0bb843b01e2) (w 0x1184132845d0246 0x8c0e1805e81df 0x3cc069808d0116 0x145409b804702e6))) (q (q (w 0x47c13280ef02a2 0x11840018009022a 0x27409184a70866 0x10d40cf843f0192) (w 0x125c1bb402388ba 0x1174011805f8992 0x10cc230807b0892 0x8e20f8123094e)) (q (w 0xf14226840907c1 0x10e421d852304ce 0x129c0be814f00fa 0x99400480030246) (w 0x13b4226407b88c2 0x664133834f0346 0x110c03e81730876 0xb5417184468117)))) (q (q (q (w 0x13b422684cf06a6 0x5e40ab81510896 0x3c407e84450116 0x48c221844900f6) (w 0x129c2198115012e 0x123c21e407b88c2 0x4e41a98355088e 0x1ec07781510a2a)) (q (w 0x11842538433022a 0x454247813880f7 0x652045c4a70866 0x1132046c0410096) (w 0x111427684c301aa 0x1124046813d097e 0x112c21e808b0a2a 0x544223819d0366))) (q (q (w 0x10d41a78355029a 0x1ec0cd819906a6 0x118404b81230886 0x1ee2538433022a) (w 0xdcc1f583e50929 0x6d402285010892 0xa9421a80bd0372 0x107c21f811500f6)) (q (w 0x8c21384a70866 0xa841b9407b88ba 0x105c05e82250282 0x129c2198435087e) (w 0x68c0cc408d8892 0x4f40a18173070e 0x11407a82db0272 0x27608a80970012))))) (q (q (q (q (w 0x34e0d181510331 0x22e223808b0879 0x23428a835306aa 0x454069843f017a) (w 0x129c219809708ba 0x1ec22e809d08c2 0x48c253843308c2 0x8e0118427083e)) (q (w 0x129c219805f08c1 0x1174011841f0246 0x17e04a81988047 0x55c251801702f1) (w 0x3dc066817880f7 0xe14086408d802e 0x3340c38176813b 0xb4206ac443070e))) (q (q (w 0x10410781cb0942 0xa22077c10f027a 0xd1c0a8815505be 0x4da07ac0fd02ee) (w 0x62c06a8143021e 0x3f4111841701ea 0xd1c0c3851481eb 0x3d422482dd0636)) (q (w 0x129c219821d08ba 0x3de07e83ec81eb 0x3d428d839d01dd 0xd3c0a18417027e) (w 0x10cc08780fd026e 0x1840cc40ef894e 0x3d620a815506ca 0x3dc16980ef0872)))) (q (q (q (w 0x4dc28a81270892 0xe1c08780fd097e 0x129c219818b030e 0x4f409380f481df) (w 0x10f207ac10f026e 0xd4c1aa8447095a 0x10e420b813d0082 0x4fc0a1810f01ea)) (q (w 0x4dc253843301eb 0x129c219842f021e 0x5540bb410d8892 0x146408480e3023f) (w 0xd3c2194141859a 0x9a412b414f894e 0x1fc22680710876 0xddc0e580d506ca))) (q (q (w 0x1464168814105a6 0x6042538433059a 0xe4a0a0c123083e 0x12e41348255099e) (w 0x113c1bb807f0876 0x110c066817f00e2 0x130c2258123083e 0x4ec06f8141088a)) (q (w 0x45c230810f022a 0x53c22e84a70866 0xc5c2244195889a 0xbc419e82f705aa) (w 0xebc1d483dd07f6 0x12e412a419d889a 0x1c421d8269033a 0x111c085836500fe)))))) (q (q (q (q (q (w 0x130c091841f0302 0x4ec06f8141088a 0x45c230810f022a 0x53c22e84a70866) (w 0x5060ca8109089a 0x4541bb81930579 0x118422e84a70866 0x10cc0f680e0833b)) (q (w 0x133c19d41b3894e 0xdd20dac44d0302 0xc9418f80d70656 0x86c21c40d7894e) (w 0xbcc0e581e90366 0xfec24483d70596 0x5040788133036a 0x45c223810b033a))) (q (q (w 0x6ce22e84a70866 0x11840d984990889 0x10cc08b831d01be 0x147a0d9c45d094e) (w 0xfec07880fd0912 0xb4c084833d032a 0x11340c0845d08c2 0x3cc1c381870366)) (q (w 0x3f422284c3021e 0x129c219811708c2 0x35a0cac31d08ba 0x10f41e781eb09a2) (w 0x8dc12082cb0a2e 0x9b4130825f0396 0x130c226819504ca 0x111402c815b030e)))) (q (q (q (w 0x3f40b88377070e 0x10dc07880fb01e6 0x42c21a81a90882 0x45c2238115021e) (w 0x107c22e84a70866 0x35e230831d0246 0x65606b81410339 0x6540cec18b01a9)) (q (w 0x1174087846101ae 0x10ca06bc4a70866 0x5fa0cac4a7033a 0x5041bb844f0326) (w 0x4540878461032a 0x50622e84a70866 0xb5417b83790891 0x12241eb82c705e2))) (q (q (w 0x113413481b507f6 0xe1c22281870986 0x50407880f301fa 0x43c08584610886) (w 0x129c2198117088e 0xc74091841f08ba 0x117206bc0d70876 0xa6411a414186b2)) (q (w 0x7b410c8520832b 0xd54261843d0532 0x10cc0d28427069e 0x3820cec2eb094e) (w 0x10e40248417018a 0x109c22e8435033a 0x3862538433034a 0xaa421f822d0979))))) (q (q (q (q (w 0xa641ea83a5093a 0xd54261843d058e 0xdfc169821d069e 0x111c0708449062e) (w 0x3c407e84450a52 0x109c09b80410182 0x694093812b024a 0x10cc0b18387021e)) (q (w 0x48c20f8181094e 0xf2070c43508ba 0x80c0cc8377012a 0x3ec0b6802900aa) (w 0x4dc18c8139025a 0x10cc08780eb0a2a 0x31420b4029894e 0x2540dd84270092))) (q (q (w 0x604098802f06ee 0xd5421e8353088e 0xdda01ec4a70866 0x3142138095012e) (w 0xf409c8143082e 0x3ec0b681710332 0x3ac07084350302 0xd4c223845d021e)) (q (w 0x129c2198355087a 0xf407a8136807b 0x117408780290892 0xa6253843301c2) (w 0xbc40fb81db004d 0x28414582c70596 0xd8c24f848907ae 0xa641af8413080e)))) (q (q (q (w 0x25421380c1033e 0x664047802f06ee 0x4e407880fb02da 0xa417b8129026e) (w 0x107c22084450986 0x43c1a784350246 0xd4c22380e108ba 0x129c2198355087a)) (q (w 0x3dc1a080ee804f 0x63c01384a70866 0x9e22e812301d6 0x12fa014c26909e9) (w 0xddc08a8199005e 0xea4014843b00fe 0xb4c00c833907f6 0x5fc16682d100e2))) (q (q (w 0x604253843301fa 0x66201ec123083e 0x1fc1bb81150956 0xaf4253843302e2) (w 0x98c078851280ab 0x12e421d805502fe 0x122402b831f046e 0xd3c1a984c30896)) (q (w 0x141a050c4a70866 0x97c0e580f1046e 0x10ec02a826102fe 0xfec19d826504d2) (w 0xf422284c30142 0x112c06f843d099e 0x11341a9834f06aa 0x9c0668387030e))))))) (q (q (q (q (q (q (w 0x129c219844301c2 0x1174091841f0302 0x53c06b844a804f 0x11740828101026e) (w 0xaf41054027804e 0x9e0138460807b 0xd2a009c0130795 0x4da02ac1e503c6)) (q (w 0x3161a580a1820e 0x35e13a827f0105 0x5e4216815709ed 0x9d413f83470106) (w 0x55c0a8815881c3 0x129c180843281df 0x3de242843881eb 0x103404181ed04b6))) (q (q (w 0x109c01181bd010a 0x23c04b802f052a 0xd540cc8447087a 0x5e407a816906a6) (w 0x110c1a3825101de 0x38421f837704ca 0x129c219802708c2 0x3ac04681768047)) (q (w 0xd1c12884f701de 0x10cc221802300f6 0x8e2308027094e 0x139a03dc0fb08b9) (w 0x10bc25f81350a4a 0x4c03d817702a2 0x118401384a70866 0x4da03dc02303ce)))) (q (q (q (w 0x28415c40838a2a 0xb7c1c3408d83ce 0x8c041810d011a 0x1184013817702a2) (w 0x23621784a70866 0x9ec11882ff0631 0x2ec11040a184fa 0xf5424e80a1087e)) (q (w 0x57c2618439058e 0x33420b85150a52 0x5e416d815702a2 0x9c25384330886) (w 0x28621a826508c2 0xd5421380c70879 0x10421c8417034a 0x57c02384470332))) (q (q (w 0x145429484030272 0x11e2538433070e 0xd4c1aa829b0115 0x11406980bb084e) (w 0x129c21981390722 0x34a045c43f08c2 0xd4c04f40c7812e 0xa9c1e18489058e)) (q (w 0x2ec06384270536 0x10fc023808b0296 0x10d413284a70866 0x3f422280a102e6) (w 0x10bc19f80270802 0x1ec1bb80f10206 0x234230802305a6 0x3f422280a101ae))))) (q (q (q (q (w 0x3c4081842f0802 0xcfc03d8377011a 0x1184013802305a6 0xa3c1c784388047) (w 0xabc01b8447087a 0xd5425c82310986 0x110c198832f06a6 0xb4c1a484a70866)) (q (w 0xd2c16e844505c2 0x10ec23080270046 0xd54067843c806f 0x10cc0cc837f069e) (w 0x20a03dc2dd094e 0x1454201807b02e6 0x11841a4834b070e 0x75a03dc0270046))) (q (q (w 0x664118845906de 0xcc4197803706aa 0x10cc221815102d2 0xb741708349094e) (w 0x118401380230696 0xfc4163403786ee 0x5340ab844b0986 0x14a40788179011b)) (q (w 0x10cc01b808300f6 0xd2419382d3094e 0x8c1a582dd088a 0x23201bc461004e) (w 0x20c023852901e2 0x11e23084a70866 0xa7c01a802b040d 0x6640e48313061e)))) (q (q (q (w 0xcc404580c706aa 0x10fc023815102d2 0x10cc2218377006e 0xb841698435094e) (w 0xb742228349064e 0x118401380230696 0xde00984b48057 0xae23080270056)) (q (w 0xde2308027006d 0x10e420b813f0959 0x10420a80450062 0x70c15c84bf01fa) (w 0xd3c1aa8159087a 0xddc22484a70866 0x111c075802b006e 0x8c1a584610a52))) (q (q (w 0x9c0118349004e 0x1ee0138348808f 0x85421d81890871 0xd402a81e104ba) (w 0x130c122834b087a 0xd540cc844b068a 0x5a4198832f06a6 0x3f4222807b064e)) (q (w 0xe1c06a80cd01e2 0xac01b8377008e 0x9c25384330886 0x312015c02308c2) (w 0x118407980270046 0xd1a011c42f0056 0xd5421e8349034e 0x3f422284a70866)))))) (q (q (q (q (q (w 0x9c230817708ba 0xfd4169822e8057 0x5a427b831f0696 0x1114261802b064e) (w 0xd4c225845d01fa 0x10ec1a781990972 0x5e4078807f00c2 0x10cc011815502ee)) (q (w 0x8e2308027094e 0x130c25c83930051 0x1fc26784450876 0x10f420f80fd00e2) (w 0x13240bb81790896 0x9c1a9834f06aa 0x10cc2308155089a 0xe0c26c4029894e))) (q (q (w 0x8c01440378532 0x6640308178808f 0x11c22e405582aa 0xca416a82e2808f) (w 0x12ec08e831e80f7 0x60c1e7841f09a2 0x5dc07881df058e 0x112c194802708c2)) (q (w 0xd4c1a784c3089a 0xbca045c4a70866 0xa1417d81bf013a 0x102426c835b03ea) (w 0x8e419484a707b2 0xcec27182ca811b 0x60c04683fd079e 0x12e421d84bb083e)))) (q (q (q (w 0x111c2208437046e 0x5dc0788355087a 0x112c194802708c2 0x10cc1a9834f0986) (w 0x68c292408d894e 0xa6417b842706f2 0x15c20384d906b6 0x22c16b808d063e)) (q (w 0x1114261807b0892 0x9421a845d01fa 0x3c400b832906ee 0x5e4223844b087a) (w 0xd3c1aa819102ee 0x10cc221819b06a6 0x11342308027094e 0x5d200bc0470046))) (q (q (w 0x20c09e81510022 0x9c253843301f6 0x10f204ec45d08c2 0xd54047819f006e) (w 0x5440638199084e 0xd3c2258023089a 0x129c2198461002e 0x11c04e8377086a)) (q (w 0x72c196843a806f 0x66416581cf02e6 0x57c1c880f10872 0x129c21985150106) (w 0xddc22e801708c2 0x23204fc047013a 0x31c2138037033e 0x1184253843302a2))))) (q (q (q (q (w 0xddc012843505ae 0x113416a8449013a 0xfc201bc0470046 0x130c0cc809f029a) (w 0x23628a839106a6 0xb54224845d006e 0x112c0238023089a 0x129c2198017069e)) (q (w 0x112c023808c806f 0x129c2198017069e 0x544045401788ba 0x129c2198435002e) (w 0x5e01b802308c2 0x11e011808b0869 0xbe41f781b70869 0x11341a9844706d2))) (q (q (w 0x11841a7844b0046 0x11c0a684a70866 0x5e01b80170892 0x126409b81070585) (w 0x8c181842f01fa 0xd3c06f8017088a 0xde253843308c2 0x3f4041815102ed)) (q (w 0x9c253843308ba 0xd4c01b404788c2 0x5c22280470892 0x112c26784a70866) (w 0x129c2198023069e 0x5dc18580cc802f 0xc7a009c0fb0026 0x12e42618327049e)))) (q (q (q (w 0xa421d84450056 0x5e401e80f101fa 0x4c1bb815502ee 0x1184013844305a6) (w 0x117408b8115021e 0x112c00b84a70866 0x72c0e780f68027 0xd2c1a3832304a2)) (q (w 0xd54014843b087a 0xf4078813300e2 0x110c0aa817702f2 0x111c08a8461004e) (w 0x5c2538433022e 0x3ec0c981768047 0x1264222802306ee 0x45423080270026))) (q (q (w 0x117408b80df0896 0x4e00b84a70866 0x5e200bc1c10309 0xd3c009402380fe) (w 0x36a009c4a70866 0x4a003c00d000e 0x3ac073400d8356 0xa608c8138804f)) (q (w 0x1192015c0c30791 0xbfc25b4037894e 0x13fa01ec3190636 0x3f428881770062) (w 0xa740b084ec808f 0x22e03c84548107 0x5f2046c10909d1 0x1bc18b409d80e2))))))))) (q (q (q (q (q (q (q (q (w 0x27e02580fe80df 0x4f2050c29506b9 0x2c00340bb809a 0x37406c8176800f) (w 0xa4c148839a8187 0x73c15a84d6818b 0x3560598428819f 0x24e04981ef0519)) (q (w 0x109206bc09708a5 0x107a05cc0bf0172 0x11aa065c0bf0196 0x102a070c42304d6) (w 0x6e0be82630036 0x39e07c81070599 0x1312015c2f90055 0x3b401e40eb857e))) (q (q (w 0x3b626384ec807b 0x1ba041c4c70105 0x541c5406f857e 0x134414340158702) (w 0x3cc25840ef876e 0x6000828081eb 0x146200bc01701d5 0xf3416540eb81be)) (q (w 0x86c10e81cb092a 0x7a401c40f7842e 0x8e0aa802281f3 0xc2003c10f000d) (w 0x11401440ff81e6 0x2e406584348053 0x32e0d281988173 0xc14277842108dd)))) (q (q (q (w 0x7a40e580b90203 0xca41e082b50926 0x11f413582d505f2 0x109423d847f0902) (w 0xd3c1a980130356 0x129c00684628207 0x402081c1030213 0xbe424981e90396)) (q (w 0xb5419483c1056a 0x3423d848108fa 0x3423f410186a6 0x3e2080c101021b) (w 0x25c02283c10076 0x114c23e8429022a 0x6ac059847b0902 0x13241a98013017a))) (q (q (w 0x43408081230546 0xb1201dc10308ba 0xca415a81cb046e 0x1f4130825f05aa) (w 0x11c423d848108fa 0x4341a980130356 0x40c01d826504ce 0x3e603e84ae8077)) (q (w 0x28201dc34f0075 0x422050c29503f2 0x48c25d403b8076 0x99c1358471084a) (w 0x10a404a80d68203 0x22a059c4350166 0x97c01b408b80fa 0x10d206bc26504ce))))) (q (q (q (q (w 0x22c11540d581aa 0x6b4070408b80c2 0x8aa070c07d083e 0x2140c740f981f2) (w 0x3e406180e301ca 0x32405f8426810b 0x2fc1bb40c381aa 0x11ba064c453017f)) (q (w 0x35623e84730862 0x30c0598095017d 0x120c0d5844c8167 0x934160403b8076) (w 0xed205fc2450386 0x11c421482670122 0x312071c1ab0902 0x94c15382e7039a))) (q (q (w 0x99c27a807700ea 0x114423d848108e2 0x12741d8846d08ee 0xad41fb84fa80eb) (w 0x11c423e80750476 0x940d5847b0902 0x1d60098353069e 0x4c03a81ab08e5)) (q (w 0xfe114803e80eb 0x66c02b83d10331 0xa5415380a10786 0x72c07883d280af) (w 0xc84130817d07ea 0x10940a6812300fa 0x15c132826b0202 0x120423e82b50652)))) (q (q (q (w 0x140202bc1ab08f6 0x15c0094077808a 0xd4c22e811500ea 0x342394057869e) (w 0xf1202bc05700eb 0x8ec19482a701de 0x1204238847d0202 0x342298155052a)) (q (w 0x4bc00b40c580ae 0x6ac1f381630332 0x4c0798123004e 0x1fc1b281550046) (w 0x117402b80c5010a 0x1d41a783530076 0x1d605f840a80af 0x12c10b831105e9))) (q (q (w 0x42205fc11903e2 0x52407f405780ae 0x2840d8818c818b 0x118c2348329052a) (w 0x3cc09b40a1894e 0xd5402b40e58292 0x38c23940578212 0xb62071c00d0026)) (q (w 0xcdc0d0823903d6 0x13641ca828b02b6 0x11f41f384290652 0x114423d848108e6) (w 0x10241e1849f08da 0xa9c1e3848b078a 0x4c0d580ef8556 0xcc04b80c50806)))))) (q (q (q (q (q (w 0x117402b808f0012 0x3c22a40ff8076 0x254071400f88ae 0x3ba007c08f001e) (w 0x3cc0068123004e 0x18404a802302fe 0x3fc007808500ce 0x19e22e8057011e)) (q (w 0x4c03e81ab0849 0x15c04b80e304be 0x4e033826b04ca 0x4c007808b04bd) (w 0x9ac133826500ae 0x34080400f80ce 0xcc0628403019a 0x91c12280f9038e))) (q (q (w 0x19c135800f00d2 0x3e01d845d00ae 0x4e25380a108cd 0xd5a019c0e100e9) (w 0x6ac229400f801e 0x42404c809b06ee 0xd4c007c057001e 0x4a047c45b00cf)) (q (w 0x2fc019401380ce 0x99c1358037011e 0x3c15b80090026 0x212019c0670076) (w 0xdc04580d700d2 0xcc009826704d6 0x3c1a8806700ae 0xd401781dc801f)))) (q (q (q (w 0x4241a7800e8027 0x30c04b80b2801f 0x8417281848067 0x1dc014802d0222) (w 0x52c05c80ab018a 0x722010c2a3017a 0x8c28281c5049a 0x34091811308f2)) (q (w 0x2ac0aa806b00f2 0x1b403c82a3017a 0x42406180b90192 0xec007845d0042) (w 0x8401981088043 0x4408d400f801e 0xd341aa835102ba 0x1a010c0050006))) (q (q (w 0x1e09d813d020a 0xc52002c0050029 0x560ff820503aa 0x10a421280ad0869) (w 0x2c405b841c8053 0xce0f682b0805b 0xb420f80c1084d 0xf7401940298052)) (q (w 0x7ac1b0402d8776 0xaf403f80da806f 0x4425a403b82fe 0x23407a80de80af) (w 0x5fc01380cd020a 0xf2033c0fd0a22 0xab415c403d8426 0x17e0aa805e80db))))) (q (q (q (q (w 0x28c05382ed01a9 0x29406a407f8412 0xeac1d183b70422 0x82403f8259075e) (w 0xbac0f6843500ff 0x118a042c283039e 0x11ca045c4a706aa 0xfec1d4808b09ea)) (q (w 0x60423f82d5067a 0x10d4091842500e6 0x7402d80368117 0xbcc04984cd003e) (w 0xedc1fd8089010e 0xeac1d4833307ba 0x13d417e83b3075e 0x7e05a80730476))) (q (q (w 0x7c01bc35508e5 0x4ec085814b0832 0x120415a808b027a 0x11dc0c38483069e) (w 0x11f4230846d08a2 0x11741be847b0302 0x48c21284a708c6 0x118c23c8007086a)) (q (w 0x1a00fc45d094e 0x7c1348483030e 0x1174253846308f2 0x7e091842508c2) (w 0x194027803d00d9 0x664092812702ce 0x97c1218069047e 0xf9c0aa80fd08f2)))) (q (q (q (w 0x364011818707fe 0x3cc253846301f6 0x11ba01ec46108ba 0x72c11b8091061a) (w 0x11cc23e84290092 0x494240806504be 0xd3c1aa8353034a 0x11ec07884350332)) (q (w 0xffc1f3815501fa 0x3ec06c8023030e 0x117407984a708c6 0x3640bd803d08c2) (w 0xf6230845d01f6 0xad423f82d50589 0x4bc23e81850652 0x8dc0348199022e))) (q (q (w 0x19412f84d50396 0x63c0b1834f0902 0x99401e8483004e 0x55407e847b01e6) (w 0x3ec06c80230246 0x129c231846108ba 0x11fc15a84928093 0x61423e83290396)) (q (w 0x1204097806509aa 0x58c1a7819906a6 0xf42418027031e 0x8c09180fd08f6) (w 0x3ec06c81550092 0x118407984a708c6 0xad4269404f88ba 0x120411b847d0652))))))) (q (q (q (q (q (q (w 0x120c1a7806b06a6 0x11840aa818702ca 0x16e0c084a708c6 0x11fc214802b08f9) (w 0x11d40cd81a506a6 0x9d41a181990836 0xf9c0c783ff04e2 0x3cc23c804f00b6)) (q (w 0x10940aa80fd08f6 0x3ec06c80230246 0x129c231846108ba 0x1014165402b8092) (w 0xd4c244847d056a 0x120414b82a70786 0xf413a834f08ea 0x3f423d80f1004e))) (q (q (w 0x10a404c84730092 0x8c09180950052 0xac03484a708c6 0x117423080fb01b2) (w 0xe5c06882b2804f 0x137c1378227002a 0x11fc12f847904e6 0x98c0e5849105aa)) (q (w 0x11ec07884d50816 0x60404a804901fa 0x120c01580690246 0x3cc01383e7030e) (w 0x117407d80d90046 0x56253846308c2 0x120c00a800f08e9 0x8c01383e7030e)))) (q (q (q (w 0x3ec253846301b2 0x118422e80f301fa 0x9e1b680a8802b 0xae0e582cf0401) (w 0x51c23f82230831 0x11f408b80f501ca 0x118c108820f03da 0xf6230845d094e)) (q (w 0xe841d6809d04b1 0x128c240823b007a 0x118c230845d01e6 0x41c023403d894e) (w 0x1fa015c2010056 0x1041be847d03da 0xa0c21a802b007a 0x128c24084710476))) (q (q (w 0x118c230845d01e6 0x18c02a402b894e 0x3a405d809f08a6 0x118422e80f30946) (w 0x114a01ec4a708c6 0x454230804d023e 0x126253846308ba 0x7f424c84e503b1)) (q (w 0x37c024830b03e6 0x11bc01e8115022e 0x3cc25182830056 0x129c231846108ba) (w 0xae2538463006e 0xf6253835308c5 0x7402e824906c1 0xc94190830903f6))))) (q (q (q (q (w 0xf8c054805100a6 0x12cc1b682e909a2 0x7605a83a7073e 0x7410681ed006d) (w 0x88c05a82b506e2 0x39c020841908f6 0x4dc09e813f028e 0x10d4236845108ee)) (q (w 0x27c237802501e6 0x118c08a80e508fe 0x37c230845d094e 0x114c212803d08fa) (w 0x534038808100fa 0xac011817702fa 0x118c07984a30902 0x76230845d094e))) (q (q (w 0x1dc05480430831 0x6541df847f06da 0x118c08a84350466 0xae0cd845d094e) (w 0x744090823d04ed 0xb2c24382ef064a 0xee41cc83dd07e6 0x11ec07882330776)) (q (w 0x25c25f813d0852 0x118421a846d005e 0x129c2318115004a 0x1062012c1ed08ba) (w 0x654057847f00ee 0x31c21480910056 0x6640cd812507ce 0x118421a813d02e6)))) (q (q (q (w 0x11742538463022a 0x9c1df402b80e2 0x9e0488233015e 0x514017c4ad08fd) (w 0x5cc09b8049827e 0x31c1f381a50332 0x11420c80270852 0x11cc012802b0082)) (q (w 0x74230843506aa 0x11742538463022a 0xf9a012c0710902 0x118c06380970196) (w 0x10c013402b894e 0xcc23f80770832 0xdc11983bb07ba 0x940a6802b0852))) (q (q (w 0x45400e8461086a 0x1c422e84a708c6 0x5140178472804b 0x11406683550832) (w 0x12fc0bb813f0082 0xad423d80fd008e 0x742308479004a 0x11742538463022a)) (q (w 0xd4c23e40258902 0x129c2318025005f 0xb60168232804b 0x8dc11d801b08e1) (w 0x11f40788471019e 0xd4c0be807508e6 0x11ec0bc814d06aa 0x118424080250a22)))))) (q (q (q (q (q (w 0x118c00480030412 0x118a00dc45d094e 0x6e00d84a7069e 0x11f4012c23b0109) (w 0x11ec011835308e2 0x118c07d80fd08a6 0x6c230845d094e 0x20422940338902)) (q (w 0x8e25384630046 0x37c01282d108f5 0x4400c837d08fa 0x120422e84a708c6) (w 0xcc01184710856 0x11842538463069e 0x5e423040118036 0x9423840198022))) (q (q (w 0x55c019817c8037 0x129c23180110032 0x129c231803708c2 0x43c06681768023) (w 0x7423c80fb0176 0x1174230801108de 0x54a00cc4a708c6 0x11741ff8461025e)) (q (w 0x9600e84a708c6 0x7f200bc335002d 0x5dc26583550266 0x7400b848300de) (w 0x118c087801108de 0x118422e8047094e 0xc940e98000802f 0x11cc11d809304b2)))) (q (q (q (w 0xeb41f983bd06aa 0xbe417883db07be 0x11ec15a801708fe 0xffc0ad8025008e) (w 0x118423684510216 0x11c42408435035e 0x118c229805908fa 0x622e801d094e)) (q (w 0x120c14e816901d9 0x66c240847f00f6 0xe2200bc47b01e2 0x24414c84830952) (w 0x34c0b48429071a 0x118421a84a708c6 0x874116837a804b 0xa418c80910532))) (q (q (w 0x49c09580410852 0x941f38503034a 0x5dc23980fd002e 0x402a83550982) (w 0x14340308079084a 0x10d423e801908a6 0x1c4008846f003a 0x118c22e834f0902)) (q (w 0x11840118471094e 0x6253846306a6 0x5c07b80350331 0x3c4253846308fe) (w 0x5e23d8481056a 0x11d41a5800f0905 0x86c0b5822d04b6 0xc01a801306de))))) (q (q (q (q (w 0xd4c23e834f002e 0x118425f8173003a 0x12c0af813f027a 0x11742538463022a) (w 0x4e008846f0002 0x6610b803f0071 0x136416983470905 0x127c1cc8407058e)) (q (w 0x640f4828b0776 0x4c0cc819b02d2 0x5c03b814507ce 0x11cc15a80910532) (w 0x11f41a783550902 0x11ec015842906a6 0x4f425f80f102e6 0x4540af804b027e))) (q (q (w 0x10d425384630002 0x11bc00e846108ba 0xca41f740018022 0x11f404182f90906) (w 0x334281835308fe 0xd3c2408179029a 0x144423d801d08f2 0x57c09f84610002)) (q (w 0x454237804b027a 0x4422e84a708c6 0x3ec0aa80d88023 0x4008817d02f2) (w 0x118422e84a708c6 0x9a40cb805a8003 0x118c1ff81870906 0x40918425094e)))) (q (q (q (w 0x117407e847b01e6 0xe34214401188c2 0xd5402f848108e6 0xcd40c78163069e) (w 0x118421a84a708c6 0x4e0008123084a 0xe641f984db058d 0xe241dd83b904ca)) (q (w 0x1304048829907f2 0x120415a835508e6 0x118c1a9847d069e 0x69402f4017894e) (w 0x6400b84288033 0x4c241818707ce 0x11ec23880730022 0x3f4079801501b2))) (q (q (w 0x118c0bf80f101f6 0x118422e8435094e 0x460008123084a 0x4e230802108b9) (w 0x11ca00ac4a509c1 0x21423e40138026 0xd541a984c108e6 0xba00bc4a708c6)) (q (w 0x129c231823b010a 0x7c026801308de 0x40b6845d08f6 0x55c240815501ba) (w 0x4e253846308c2 0x4c003835301d5 0x5440b6815501ba 0x1184000801102ae)))))))) (q (q (q (q (q (w 0x11e4253846308ba 0x5440b680068027 0x117423080010022 0x1e23c84a708c6) (w 0x11c400383550009 0x55c0aa80dd0026 0x118425384630022 0x11cc03a801a800b)) (q (w 0x11e4033847b06aa 0xc23084a708c6 0x1174025846f0012 0x12040008123000a) (w 0x1e2538463005e 0x11ec03a801708e1 0x11f4024803101fa 0xf9c1aa835308e6))) (q (q (w 0xd3c00381870316 0x12c022846f0832 0xc00084610082 0x129c23180050012) (w 0x3dc237400788ba 0x120401a82b5005a 0x49423f834f0332 0x12fc23d84350a06)) (q (w 0x10a409c813f01e2 0x118409e816d0056 0x4540008007091a 0x11742538463000a) (w 0xdbc116847e8023 0x11d4238807501ee 0xd4007838d056a 0xd3c0cc84830902)))) (q (q (q (w 0x440058163030e 0x109421a847908e6 0x11ec00480030246 0x4e409f80f1097e) (w 0x4f40b6802b0852 0x4003848d08c2 0x129c2318005022a 0x129c231835508ba)) (q (w 0xe2538463005e 0x1062002c12707cd 0x114214846f004e 0x117421a802b0096) (w 0xc0b7804100e2 0x12003c00108c2 0x114c030819902c6 0x4dc1aa8473000e))) (q (q (w 0x118c02b8141027a 0x5bc0b8845d094e 0x11f400084610006 0x129427a4005807a) (w 0xca4134847309c2 0xd3c24183550902 0x10940c083ff030e 0xec23880710246)) (q (w 0x1184000816f02e2 0x11742538463022a 0xca400a40078006 0xd3c260848104aa) (w 0x1c40c084a708c6 0x48c21282690006 0x1c0c584830002 0x5bc0b8803b08e2))))) (w 0x45423080010006 0x11742538463000a 0x1a 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1091955 : (runProg 5 (evenMask 217) (s1091955,get4 s1091955 0) p1091955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  intro h23 h31 h55 h59 h61 h62 h79 h95 h96 h97 h119 h125 h126 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1091955 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1943 98),Z3861,(R (R u1 Z18 1) u2 2)⟩,⟨Z558,Z2270,(R Z4076 u96 96),Z558⟩,⟨(R u82 Z998 82),(R Z2804 u126 126),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1394,Z3495,Z1394,Z1394⟩⟩,⟨⟨Z185,Z2020,Z3921,Z185⟩,⟨Z695,(R Z2379 u126 126),Z695,Z695⟩,⟨(R u18 Z1083 18),(R (R Z2934 u59 59) u61 61),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u62 Z1520 62),Z3683,(R u62 Z1520 62),(R u62 Z1520 62)⟩⟩,⟨⟨Z300,Z2103,(R Z3973 u79 79),Z300⟩,⟨Z789,(R u98 (R u82 Z2586 82) 98),Z789,Z789⟩,⟨Z1202,Z3112,Z1202,Z1202⟩,⟨(R u98 Z1735 98),Z3756,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z2221 u111 111) u123 123),(R Z4035 u96 96),(R u65 Z443 65)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2690,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1323 82),Z3317,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1828 98),Z3823,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1958,Z3874,(R u65 Z28 65)⟩,⟨Z590,(R (R Z2299 u47 47) u61 61),Z590,Z590⟩,⟨(R u82 Z1011 82),(R (R Z2883 u55 55) u64 64),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1428,Z3525,Z1428,Z1428⟩⟩,⟨⟨(R u65 Z221 65),Z2040,(R Z3946 u96 96),(R u65 Z221 65)⟩,⟨(R Z746 u47 47),(R (R Z2459 u47 47) u64 64),(R Z746 u47 47),(R Z746 u47 47)⟩,⟨(R u82 Z1115 82),(R u62 Z2966 62),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z3716,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩⟩,⟨⟨Z336,(R u34 Z2125 34),(R Z3977 u79 79),Z336⟩,⟨Z793,(R (R Z2619 u55 55) u59 59),Z793,Z793⟩,⟨Z1215,(R (R Z3120 u123 123) u128 128),Z1215,Z1215⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3762,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨(R u65 Z450 65),Z2233,Z4062,(R u65 Z450 65)⟩,⟨(R u82 Z907 82),Z2699,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u82 Z1332 82),Z3333,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z1852,Z3829,Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1984 u47 47) u55 55),Z3878,(R u65 Z125 65)⟩,⟨Z622,Z2330,Z622,Z622⟩,⟨Z1052,Z2901,Z1052,Z1052⟩,⟨(R u125 Z1480 125),Z3619,(R u125 Z1480 125),(R u125 Z1480 125)⟩⟩,⟨⟨(R u65 Z232 65),Z2051,(R Z3964 u79 79),(R u65 Z232 65)⟩,⟨Z780,(R (R Z2484 u111 111) u128 128),Z780,Z780⟩,⟨Z1161,Z3007,Z1161,Z1161⟩,⟨(R u31 Z1607 31),Z3722,(R u31 Z1607 31),(R u31 Z1607 31)⟩⟩,⟨⟨Z377,(R u98 Z2157 98),(R Z3987 u96 96),Z377⟩,⟨(R (R Z824 u79 79) u96 96),(R (R Z2646 u119 119) u123 123),(R (R Z824 u79 79) u96 96),(R (R Z824 u79 79) u96 96)⟩,⟨Z1262,(R u127 (R u125 Z3164 125) 127),Z1262,Z1262⟩,⟨Z1765,Z3787,Z1765,Z1765⟩⟩,⟨⟨Z512,Z2252,(R Z4068 u96 96),Z512⟩,⟨Z917,(R (R Z2722 u55 55) u61 61),Z917,Z917⟩,⟨Z1375,Z3392,Z1375,Z1375⟩,⟨Z1894,Z3835,Z1894,Z1894⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z2009 u111 111) u119 119),(R Z3903 u96 96),(R u65 Z129 65)⟩,⟨Z663,(R u62 Z2339 62),Z663,Z663⟩,⟨Z1065,(R (R Z2909 u119 119) u128 128),Z1065,Z1065⟩,⟨(R Z1494 u95 95),Z3639,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨Z244,Z2070,(R Z3969 u79 79),Z244⟩,⟨Z784,(R Z2539 u97 97),Z784,Z784⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z3093 u59 59) u64 64),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u31 Z1614 31),Z3737,(R u31 Z1614 31),(R u31 Z1614 31)⟩⟩,⟨⟨Z406,(R (R Z2196 u47 47) u59 59),Z4012,Z406⟩,⟨(R u82 (R u65 Z859 65) 82),Z2656,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1286,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z1286,Z1286⟩,⟨(R Z1796 u97 97),Z3803,(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩,⟨⟨Z541,Z2259,(R Z4072 u96 96),Z541⟩,⟨Z952,(R u62 Z2755 62),Z952,Z952⟩,⟨(R (R Z1390 u95 95) u123 123),Z3458,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u34 Z1922 34),Z3854,(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1944 98),Z3862,(R u65 Z24 65)⟩,⟨(R Z560 u79 79),Z2276,(R Z4077 u96 96),(R Z560 u79 79)⟩,⟨(R u82 Z1000 82),Z2859,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1413,Z3517,Z1413,Z1413⟩⟩,⟨⟨(R Z190 u66 66),Z2021,Z3924,(R Z190 u66 66)⟩,⟨(R u31 Z736 31),Z2435,(R u31 Z736 31),(R u31 Z736 31)⟩,⟨(R u82 Z1103 82),(R (R Z2935 u59 59) u61 61),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1532,Z3684,Z1532,Z1532⟩⟩,⟨⟨Z309,Z2106,(R Z3974 u79 79),Z309⟩,⟨Z790,(R u98 (R u82 Z2587 82) 98),Z790,Z790⟩,⟨Z1211,Z3117,Z1211,Z1211⟩,⟨(R u98 Z1736 98),Z3758,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z2222 u111 111) u123 123),(R Z4050 u96 96),(R u65 Z446 65)⟩,⟨(R u82 Z901 82),Z2691,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R u82 Z1325 82),Z3323,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1836 98),Z3826,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1979 u47 47) u55 55),Z3875,(R u65 Z29 65)⟩,⟨Z614,(R (R Z2300 u47 47) u61 61),Z614,Z614⟩,⟨Z1023,(R (R Z2884 u55 55) u64 64),Z1023,Z1023⟩,⟨Z1429,Z3559,Z1429,Z1429⟩⟩,⟨⟨(R u65 Z225 65),Z2042,Z3951,(R u65 Z225 65)⟩,⟨Z777,(R (R Z2460 u47 47) u64 64),Z777,Z777⟩,⟨(R u82 Z1120 82),Z2968,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u63 (R u31 Z1563 31) 63),Z3718,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩⟩,⟨⟨Z342,(R u34 Z2126 34),(R Z3978 u79 79),Z342⟩,⟨Z796,(R (R Z2620 u55 55) u59 59),Z796,Z796⟩,⟨Z1218,(R (R Z3122 u123 123) u128 128),Z1218,Z1218⟩,⟨Z1746,Z3763,Z1746,Z1746⟩⟩,⟨⟨Z455,Z2242,Z4063,Z455⟩,⟨(R u82 Z910 82),Z2700,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1355,Z3335,Z1355,Z1355⟩,⟨Z1860,Z3830,Z1860,Z1860⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1991,Z3879,(R u65 Z126 65)⟩,⟨Z633,Z2331,Z633,Z633⟩,⟨Z1053,Z2904,Z1053,Z1053⟩,⟨(R u125 Z1491 125),Z3620,(R u125 Z1491 125),(R u125 Z1491 125)⟩⟩,⟨⟨(R u65 Z237 65),Z2054,(R Z3965 u79 79),(R u65 Z237 65)⟩,⟨Z781,(R (R Z2485 u111 111) u128 128),Z781,Z781⟩,⟨Z1167,(R Z3016 u126 126),Z1167,Z1167⟩,⟨(R u31 Z1608 31),Z3724,(R u31 Z1608 31),(R u31 Z1608 31)⟩⟩,⟨⟨Z378,(R (R Z2191 u47 47) u59 59),(R Z3988 u96 96),Z378⟩,⟨(R (R Z827 u79 79) u96 96),Z2647,(R (R Z827 u79 79) u96 96),(R (R Z827 u79 79) u96 96)⟩,⟨Z1264,(R u127 (R u125 Z3165 125) 127),Z1264,Z1264⟩,⟨Z1766,Z3789,Z1766,Z1766⟩⟩,⟨⟨Z519,Z2254,(R Z4069 u96 96),Z519⟩,⟨Z948,(R (R Z2726 u55 55) u61 61),Z948,Z948⟩,⟨Z1381,Z3397,Z1381,Z1381⟩,⟨(R Z1903 u97 97),Z3837,(R Z1903 u97 97),(R Z1903 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z2010 u111 111) u119 119),Z3909,(R u65 Z130 65)⟩,⟨Z664,(R u62 Z2345 62),Z664,Z664⟩,⟨Z1074,(R (R Z2910 u119 119) u128 128),Z1074,Z1074⟩,⟨Z1500,Z3641,Z1500,Z1500⟩⟩,⟨⟨Z275,Z2076,(R Z3970 u79 79),Z275⟩,⟨Z785,(R u34 (R u18 Z2557 18) 34),Z785,Z785⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z3094 u59 59) u64 64),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R Z1632 u64 64),Z3738,(R Z1632 u64 64),(R Z1632 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z2205,(R Z4018 u23 23),(R u1 Z414 1)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2665,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1288,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z1288,Z1288⟩,⟨(R u34 Z1802 34),Z3805,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩,⟨⟨Z546,Z2261,(R Z4073 u96 96),Z546⟩,⟨Z960,(R u62 Z2762 62),Z960,Z960⟩,⟨(R Z1391 u123 123),Z3460,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u34 Z1924 34),Z3858,(R u34 Z1924 34),(R u34 Z1924 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1948 98),Z3866,(R u65 Z25 65)⟩,⟨Z565,Z2281,Z565,Z565⟩,⟨(R u82 Z1007 82),(R (R Z2880 u55 55) u64 64),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1423,Z3521,Z1423,Z1423⟩⟩,⟨⟨Z194,Z2031,(R Z3925 u96 96),Z194⟩,⟨(R u31 Z738 31),Z2453,(R u31 Z738 31),(R u31 Z738 31)⟩,⟨(R u82 Z1107 82),(R (R Z2938 u59 59) u61 61),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1534,Z3686,Z1534,Z1534⟩⟩,⟨⟨Z329,(R Z2115 u97 97),(R Z3975 u79 79),Z329⟩,⟨Z791,(R (R Z2615 u55 55) u59 59),Z791,Z791⟩,⟨Z1212,(R (R Z3118 u123 123) u128 128),Z1212,Z1212⟩,⟨(R u98 Z1739 98),Z3759,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u65 Z447 65),Z2223,Z4054,(R u65 Z447 65)⟩,⟨(R u82 Z903 82),Z2696,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u82 Z1328 82),Z3325,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u98 Z1837 98),Z3827,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1982 u47 47) u55 55),Z3876,(R u65 Z31 65)⟩,⟨Z616,(R (R Z2302 u47 47) u61 61),Z616,Z616⟩,⟨(R Z1044 u23 23),Z2897,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1430,Z3561,Z1430,Z1430⟩⟩,⟨⟨(R u65 Z226 65),Z2045,(R Z3962 u79 79),(R u65 Z226 65)⟩,⟨Z778,(R Z2461 u64 64),Z778,Z778⟩,⟨Z1126,Z2994,Z1126,Z1126⟩,⟨(R u63 (R u31 Z1569 31) 63),Z3719,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩⟩,⟨⟨Z345,(R u98 Z2145 98),(R Z3979 u79 79),Z345⟩,⟨Z797,(R (R Z2642 u119 119) u123 123),Z797,Z797⟩,⟨Z1235,(R u127 (R u125 Z3162 125) 127),Z1235,Z1235⟩,⟨Z1754,Z3784,Z1754,Z1754⟩⟩,⟨⟨Z486,Z2243,(R Z4065 u96 96),Z486⟩,⟨(R u82 Z912 82),Z2706,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1369,Z3339,Z1369,Z1369⟩,⟨Z1866,Z3831,Z1866,Z1866⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z2005 u111 111) u119 119),Z3881,(R u65 Z127 65)⟩,⟨Z650,(R u62 Z2332 62),Z650,Z650⟩,⟨Z1063,(R (R Z2906 u119 119) u128 128),Z1063,Z1063⟩,⟨(R u125 Z1492 125),Z3632,(R u125 Z1492 125),(R u125 Z1492 125)⟩⟩,⟨⟨(R u65 Z238 65),Z2060,(R (R Z3966 u79 79) u96 96),(R u65 Z238 65)⟩,⟨Z782,Z2499,Z782,Z782⟩,⟨(R Z1176 u95 95),Z3071,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u31 Z1609 31),Z3733,(R u31 Z1609 31),(R u31 Z1609 31)⟩⟩,⟨⟨Z383,(R (R Z2193 u47 47) u59 59),Z3996,Z383⟩,⟨(R u18 (R u1 Z836 1) 18),Z2652,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1273,(R u127 (R u125 Z3166 125) 127),Z1273,Z1273⟩,⟨Z1789,Z3791,Z1789,Z1789⟩⟩,⟨⟨Z525,Z2255,(R Z4070 u96 96),Z525⟩,⟨Z949,(R Z2749 u119 119),Z949,Z949⟩,⟨(R Z1388 u95 95),Z3399,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u34 Z1910 34),Z3839,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩⟩,⟨⟨⟨Z146,Z2011,Z3918,Z146⟩,⟨Z671,Z2368,Z671,Z671⟩,⟨(R u18 Z1081 18),Z2912,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u62 Z1513 62),Z3680,(R u62 Z1513 62),(R u62 Z1513 62)⟩⟩,⟨⟨(R Z295 u66 66),Z2083,(R Z3971 u79 79),(R Z295 u66 66)⟩,⟨Z786,(R u98 (R u82 Z2577 82) 98),Z786,Z786⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z3096 u59 59) u64 64),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3739,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z2217 u111 111) u123 123),(R (R Z4019 u23 23) u96 96),(R u1 Z424 1)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2678,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1316 82),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u98 Z1826 98),Z3806,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z548,Z2266,(R Z4074 u96 96),Z548⟩,⟨Z961,Z2782,Z961,Z961⟩,⟨(R (R Z1392 u95 95) u123 123),Z3467,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 Z1932 98),Z3859,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1955,Z3873,(R u65 Z26 65)⟩,⟨Z588,(R (R Z2297 u47 47) u61 61),Z588,Z588⟩,⟨(R u82 Z1009 82),(R (R Z2881 u55 55) u64 64),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1424,Z3524,Z1424,Z1424⟩⟩,⟨⟨(R u1 Z213 1),Z2039,(R Z3940 u79 79),(R u1 Z213 1)⟩,⟨(R u31 Z741 31),(R (R Z2458 u47 47) u64 64),(R u31 Z741 31),(R u31 Z741 31)⟩,⟨(R u82 Z1113 82),Z2965,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z3688,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩⟩,⟨⟨Z332,(R Z2116 u97 97),(R Z3976 u79 79),Z332⟩,⟨Z792,(R (R Z2616 u55 55) u59 59),Z792,Z792⟩,⟨Z1214,(R (R Z3119 u123 123) u128 128),Z1214,Z1214⟩,⟨(R u98 Z1742 98),Z3760,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨(R u65 Z449 65),Z2229,Z4055,(R u65 Z449 65)⟩,⟨(R u82 Z906 82),Z2697,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u82 Z1329 82),Z3327,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 Z1839 98),Z3828,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1983 u47 47) u55 55),Z3877,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z618,Z2329,Z618,Z618⟩,⟨Z1051,Z2898,Z1051,Z1051⟩,⟨(R Z1446 u96 96),Z3613,(R Z1446 u96 96),(R Z1446 u96 96)⟩⟩,⟨⟨(R u65 Z231 65),Z2046,(R (R Z3963 u23 23) u79 79),(R u65 Z231 65)⟩,⟨Z779,(R (R Z2482 u111 111) u128 128),Z779,Z779⟩,⟨Z1156,Z2995,Z1156,Z1156⟩,⟨(R u63 (R u31 Z1572 31) 63),Z3721,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩⟩,⟨⟨(R Z348 u79 79),(R u98 Z2151 98),(R Z3982 u23 23),(R Z348 u79 79)⟩,⟨Z818,(R (R Z2645 u119 119) u123 123),Z818,Z818⟩,⟨Z1256,(R u127 (R u125 Z3163 125) 127),Z1256,Z1256⟩,⟨Z1763,Z3786,Z1763,Z1763⟩⟩,⟨⟨(R Z510 u66 66),Z2250,(R Z4067 u96 96),(R Z510 u66 66)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2721 u55 55) u61 61),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1370,Z3341,Z1370,Z1370⟩,⟨Z1872,Z3833,Z1872,Z1872⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z2008 u111 111) u119 119),(R Z3897 u79 79),(R u65 Z128 65)⟩,⟨Z652,Z2333,Z652,Z652⟩,⟨Z1064,(R (R Z2907 u119 119) u128 128),Z1064,Z1064⟩,⟨(R u125 Z1493 125),Z3635,(R u125 Z1493 125),(R u125 Z1493 125)⟩⟩,⟨⟨(R u65 Z239 65),Z2064,(R Z3967 u79 79),(R u65 Z239 65)⟩,⟨Z783,(R Z2538 u97 97),Z783,Z783⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z3092 u59 59) u64 64),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u31 Z1611 31),Z3735,(R u31 Z1611 31),(R u31 Z1611 31)⟩⟩,⟨⟨Z400,(R (R Z2195 u47 47) u59 59),Z3998,Z400⟩,⟨(R u18 (R u1 Z838 1) 18),Z2655,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1274,(R (R u125 Z3175 125) u126 126),Z1274,Z1274⟩,⟨(R Z1795 u97 97),Z3801,(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩,⟨⟨Z530,Z2257,(R Z4071 u96 96),Z530⟩,⟨Z951,Z2753,Z951,Z951⟩,⟨(R (R Z1389 u95 95) u123 123),Z3439,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u34 Z1912 34),Z3840,(R u34 Z1912 34),(R u34 Z1912 34)⟩⟩⟩,⟨⟨⟨Z159,Z2019,(R Z3919 u79 79),Z159⟩,⟨Z694,(R Z2378 u126 126),Z694,Z694⟩,⟨(R u18 Z1082 18),(R (R Z2933 u59 59) u61 61),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u62 Z1516 62),Z3682,(R u62 Z1516 62),(R u62 Z1516 62)⟩⟩,⟨⟨(R Z299 u66 66),Z2094,(R Z3972 u79 79),(R Z299 u66 66)⟩,⟨Z787,(R u98 (R u82 Z2583 82) 98),Z787,Z787⟩,⟨Z1182,Z3111,Z1182,Z1182⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3741,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z2219 u111 111) u123 123),(R Z4027 u23 23),(R u65 Z440 65)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2682,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1322 82),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u98 Z1827 98),Z3808,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z554,Z2268,(R Z4075 u96 96),Z554⟩,⟨(R u82 Z997 82),Z2795,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3488,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1936 98),Z3860,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1091955 ok1091955)
