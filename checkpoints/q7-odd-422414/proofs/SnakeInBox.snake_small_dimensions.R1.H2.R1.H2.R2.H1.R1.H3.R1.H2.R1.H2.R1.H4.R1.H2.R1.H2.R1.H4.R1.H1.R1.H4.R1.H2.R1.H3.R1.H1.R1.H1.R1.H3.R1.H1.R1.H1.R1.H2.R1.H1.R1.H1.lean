import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2456401 : Store4 := (node (node (node (node (node (lf 17314234374) (lf 3825655833) (lf 123709890978005) (lf 85771570872336)) (node (lf 3691175943) (lf 12027736546106405347334) (lf 1117024664621220008) (lf 131955757547606)) (node (lf 123705863905425) (lf 53331750412365) (lf 3129438) (lf 123705863905425)) (node (lf 11409866894) (lf 48934106488855) (lf 3342663) (lf 11409866894))) (node (node (lf 1269903) (lf 1531963) (lf 778331) (lf 128653061865496)) (node (lf 7969822190145161576584) (lf 14564335817) (lf 132507057873101) (lf 131956831289446)) (node (lf 127005875314855) (lf 114912858284177) (lf 3547567) (lf 127005875314855)) (node (lf 63225878454323) (lf 53332287348821) (lf 3539291) (lf 63225878454323))) (node (node (lf 13892722831) (lf 102816283967642) (lf 63229100089443) (lf 102266795671606)) (node (lf 121508719730843) (lf 15772278987) (lf 64329148555347) (lf 121508719730843)) (node (lf 15637881001) (lf 63228026216531) (lf 3260709) (lf 15637881001)) (node (lf 4094107701) (lf 123709622509769) (lf 3342697) (lf 4094107701))) (node (node (lf 5570224147) (lf 3825606689) (lf 127558852821158) (lf 131953878499386)) (node (lf 1288081172622131214) (lf 8707854109071898132620) (lf 136905641320661) (lf 1288081172622131214)) (node (lf 7315267629) (lf 7852433491) (lf 3359035) (lf 7315267629)) (node (lf 31339772698647) (lf 12765570287955624935450) (lf 3375481) (lf 31339772698647)))) (node (node (node (lf 4764852231) (lf 8120639541) (lf 121510733389981) (lf 119856431841296)) (node (lf 118209782161559) (lf 127008023109831) (lf 1630361895557480490) (lf 126458467762266)) (node (lf 160532187676712) (lf 62128917192783) (lf 16644964576) (lf 160532187676712)) (node (lf 3288670225) (lf 12617996333166656798742) (lf 3490127) (lf 3288670225))) (node (node (lf 1663131) (lf 32439015923739) (lf 1843297) (lf 1245208)) (node (lf 6107144219) (lf 1663051) (lf 131957301805228) (lf 136355146301546)) (node (lf 3825541159) (lf 132506252353741) (lf 3211543) (lf 3825541159)) (node (lf 63225878437907) (lf 53332287348761) (lf 3318163) (lf 63225878437907))) (node (node (lf 44533509398543) (lf 4094124061) (lf 15705358563) (lf 123157516910646)) (node (lf 6936696433977169445004) (lf 6241755211) (lf 1666395090623021106) (lf 6936696433977169445004)) (node (lf 163834346438699) (lf 12470512451469814947858) (lf 3211559) (lf 163834346438699)) (node (lf 12416622771) (lf 119311441666201) (lf 3342701) (lf 12416622771))) (node (node (lf 99516339658901) (lf 178126521466952) (lf 66528037642343) (lf 117661569302606)) (node (lf 270365) (lf 43435743043599) (lf 2039929) (lf 270365)) (node (lf 15906218155) (lf 14564368595) (lf 3350935) (lf 15906218155)) (node (lf 1396146124410372118) (lf 990912328639266970) (lf 3539321) (lf 1396146124410372118)))) (node (node (node (lf 110511187435657) (lf 101717107974297) (lf 1008927827197329564) (lf 85772107743256)) (node (lf 84628054252200188107210772) (lf 5436416071) (lf 1062978719843958954) (lf 1785946)) (node (lf 12081004712) (lf 62128917192777) (lf 3227907) (lf 12081004712)) (node (lf 11879686289) (lf 119311441649815) (lf 3359063) (lf 11879686289))) (node (node (lf 13758505101) (lf 1414163272302936090) (lf 12986944728738600517664) (lf 119857237147676)) (node (lf 10404369013426366930962) (lf 1486246157188956235) (lf 1657386792527724592) (lf 1982578)) (node (lf 7046897705) (lf 123709085524113) (lf 3408159) (lf 7046897705)) (node (lf 133603213615283) (lf 53332287332377) (lf 3539297) (lf 133603213615283))) (node (node (lf 6493974569610265067656) (lf 103916399665309) (lf 1612345848116297798) (lf 136351656640566)) (node (lf 8117414155484147122316) (lf 14027432139) (lf 134156727894226) (lf 8117414155484147122316)) (node (lf 1532075) (lf 133605361361107) (lf 3211569) (lf 1532075)) (node (lf 12685090997) (lf 123709622395033) (lf 3482023) (lf 12685090997))) (node (node (lf 116560313417877) (lf 14228750536) (lf 66528037642313) (lf 128656685744206)) (node (lf 270353) (lf 12322848423038629232654) (lf 1693419988130267192) (lf 270353)) (node (lf 15906349229) (lf 14832836821) (lf 3547567) (lf 15906349229)) (node (lf 828762948696850582) (lf 1810525) (lf 3359103) (lf 828762948696850582)))) (node (node (node (lf 1171597) (lf 136901614297241) (lf 6510338127) (lf 117657945423896)) (node (lf 6789122479188201341064) (lf 14027399367) (lf 62129722712109) (lf 133055940280416)) (node (lf 1324087979945549830) (lf 132505178595533) (lf 3350935) (lf 1324087979945549830)) (node (lf 16174686353) (lf 972895731106496662) (lf 3211609) (lf 16174686353))) (node (node (lf 5301739535) (lf 846779546229620890) (lf 15101305041) (lf 131951865233436)) (node (lf 14698373275) (lf 129207314784459) (lf 132506789224625) (lf 14698373275)) (node (lf 15637749927) (lf 8855446076609772716176) (lf 3522847) (lf 15637749927)) (node (lf 133053390684339) (lf 103972048106303450790821912) (lf 3342691) (lf 133053390684339))) (node (node (lf 7674638256168252833928) (lf 103916332482716) (lf 128108608643271) (lf 119859250413626)) (node (lf 2214780943) (lf 15906513101) (lf 2007157) (lf 2214780943)) (node (lf 3288703019) (lf 133055538430163) (lf 3408183) (lf 3288703019)) (node (lf 16443220149) (lf 51133398212635) (lf 3277173) (lf 16443220149))) (node (node (lf 3691192343) (lf 56630687948871) (lf 132506789404873) (lf 1687630)) (node (lf 6509830169) (lf 114363102478478) (lf 16712114361) (lf 6509830169)) (node (lf 11812552870) (lf 9003002018649834406036) (lf 3260741) (lf 11812552870)) (node (lf 100617260679318) (lf 53332555767837) (lf 3473791) (lf 100617260679318))))) (node (node (node (node (lf 1006706695) (lf 8120639543) (lf 123709890977997) (lf 100065222246416)) (node (lf 5838659591) (lf 118211393167559) (lf 1925227) (lf 136353804124246)) (node (lf 123156108116112) (lf 62127843434573) (lf 2040049) (lf 123156108116112)) (node (lf 1450033) (lf 47834326425623) (lf 3162443) (lf 1450033))) (node (node (lf 1400975) (lf 33539064487979) (lf 6376054863) (lf 131951596797976)) (node (lf 7969822190145161560200) (lf 15638077641) (lf 132507057873069) (lf 133056342933606)) (node (lf 15503646887) (lf 132506252353743) (lf 3383707) (lf 15503646887)) (node (lf 32439284424723) (lf 66526426882133) (lf 3178845) (lf 32439284424723))) (node (node (lf 13892722831) (lf 1548349) (lf 194620672491619) (lf 113261912113206)) (node (lf 121508719763613) (lf 15772377291) (lf 1666395641519816786) (lf 121508719763613)) (node (lf 1400875) (lf 50033618214931) (lf 3309861) (lf 1400875)) (node (lf 7852204085) (lf 136904298930391) (lf 3391851) (lf 7852204085))) (node (node (lf 3422773267) (lf 175925887434784) (lf 127558852591782) (lf 133053390143546)) (node (lf 1288081172219478030) (lf 1695823) (lf 136905641320629) (lf 1288081172219478030)) (node (lf 7315365933) (lf 6241853525) (lf 3391803) (lf 7315365933)) (node (lf 1396146674501828646) (lf 12765570287405265141786) (lf 3424633) (lf 1396146674501828646)))) (node (node (node (lf 2617434119) (lf 3825541145) (lf 123709890928797) (lf 123154966773776)) (node (lf 12215058583) (lf 117661570236615) (lf 129207851638955) (lf 128657491050586)) (node (lf 1417385) (lf 53331750412305) (lf 3162371) (lf 1417385)) (node (lf 7583703081) (lf 12617996332616565440534) (lf 3539279) (lf 7583703081))) (node (node (lf 1663147) (lf 11584825526706189451290) (lf 53332555800657) (lf 100066027552796)) (node (lf 3959644179) (lf 50033081294923) (lf 1974385) (lf 1917034)) (node (lf 3825606697) (lf 123709085556881) (lf 3490073) (lf 3825606697)) (node (lf 11289920815357093109778) (lf 66526426882121) (lf 3375457) (lf 11289920815357093109778))) (node (node (lf 114908697043081) (lf 4094074909) (lf 16242229475) (lf 126456051843126)) (node (lf 8117288054694580748428) (lf 6241787981) (lf 134706483716275) (lf 8117288054694580748428)) (node (lf 12550774955) (lf 12470512453668838203410) (lf 3309863) (lf 12550774955)) (node (lf 12685058227) (lf 136903762043033) (lf 3285391) (lf 12685058227))) (node (node (lf 117108525703317) (lf 1679561) (lf 62129454243881) (lf 119860592590926)) (node (lf 6509830173) (lf 12322848423588720623686) (lf 66528306077785) (lf 6509830173)) (node (lf 12685025453) (lf 14832804051) (lf 3375425) (lf 12685025453)) (node (lf 101717107957911) (lf 120960977617050) (lf 3187075) (lf 101717107957911)))) (node (node (node (lf 110512261243017) (lf 136901614297269) (lf 1008927827197264028) (lf 100065759117336)) (node (lf 84628054252200188107210760) (lf 5973286983) (lf 129758144315562) (lf 126458870415456)) (node (lf 1368103) (lf 53331750363153) (lf 3285391) (lf 1368103)) (node (lf 16174686381) (lf 118211661586583) (lf 3424599) (lf 16174686381))) (node (node (lf 112710479126669) (lf 1414162721943142426) (lf 12986944728738600452128) (lf 123155772080156)) (node (lf 12550643867) (lf 120410416455883) (lf 1657386792259289136) (lf 2031736)) (node (lf 11879653543) (lf 8855378520966094717072) (lf 3440927) (lf 11879653543)) (node (lf 133603213631667) (lf 66526963769417) (lf 3162467) (lf 133603213631667))) (node (node (lf 7674566190327676371080) (lf 103916399599773) (lf 1612345848116297766) (lf 1490998)) (node (lf 8117414157133615890572) (lf 14832738507) (lf 134156727894194) (lf 8117414157133615890572)) (node (lf 15772115115) (lf 133605361377491) (lf 3277107) (lf 15772115115)) (node (lf 12416622741) (lf 136903761928345) (lf 3391859) (lf 12416622741))) (node (node (lf 1237015) (lf 1630279) (lf 13282160193960348811304) (lf 131955220676686)) (node (lf 6509830161) (lf 114912858300615) (lf 1693419988130136120) (lf 6509830161)) (node (lf 11879637135) (lf 16443449557) (lf 3178821) (lf 11879637135)) (node (lf 101167352135846) (lf 53332555817045) (lf 3383707) (lf 101167352135846)))) (node (node (node (lf 1269901) (lf 136901614280857) (lf 794719) (lf 119856968712216)) (node (lf 7969714099905612644488) (lf 14564270279) (lf 62129722466349) (lf 136354475212896)) (node (lf 1324114368224616454) (lf 114912858316945) (lf 3449251) (lf 1324114368224616454)) (node (lf 1080961228892078224) (lf 118761685827734) (lf 3359067) (lf 1080961228892078224))) (node (node (lf 5301723143) (lf 103366643826858) (lf 15101304993) (lf 133051376877596)) (node (lf 119859250954395) (lf 14698520779) (lf 16174948529) (lf 119859250954395)) (node (lf 12416589993) (lf 1728595) (lf 3178789) (lf 12416589993)) (node (lf 1482805) (lf 123709622509781) (lf 3424615) (lf 1482805))) (node (node (lf 1812111379) (lf 103915929829532) (lf 128108608413863) (lf 123157785346106)) (node (lf 1812127759) (lf 14027432077) (lf 66528306159669) (lf 1812127759)) (node (lf 4094009387) (lf 133055538446547) (lf 3424567) (lf 4094009387)) (node (lf 9002857885867424759956) (lf 50033349713947) (lf 3309941) (lf 9002857885867424759956))) (node (node (lf 5838675991) (lf 47834057990151) (lf 136904835915977) (lf 119861129461846)) (node (lf 88521223381137) (lf 114363102445710) (lf 16712016089) (lf 88521223381137)) (node (lf 96768433111182) (lf 1761367) (lf 3293509) (lf 96768433111182)) (node (lf 1515577) (lf 53332555702301) (lf 3506559) (lf 1515577))))) (node (node (node (node (lf 1543626759) (lf 66524279136297) (lf 123709890977949) (lf 102264245534736)) (node (lf 5838921751) (lf 127007486189767) (lf 1630362445917470794) (lf 1753174)) (node (lf 123156108083344) (lf 53331750412361) (lf 2040033) (lf 123156108083344)) (node (lf 3288702993) (lf 12617996333166656897094) (lf 3359055) (lf 3288702993))) (node (node (lf 1663119) (lf 33539064487963) (lf 778327) (lf 133051108442136)) (node (lf 1269787) (lf 15638143177) (lf 131957302050988) (lf 136354877866086)) (node (lf 126456052383911) (lf 123709085573265) (lf 3162383) (lf 126456052383911)) (node (lf 63225878470707) (lf 53332287348809) (lf 3244381) (lf 63225878470707))) (node (node (lf 1695887) (lf 4094124085) (lf 194621209395299) (lf 117659958689846)) (node (lf 121506572181645) (lf 1053962173398221003) (lf 1666395641519816754) (lf 121506572181645)) (node (lf 58827831877675) (lf 63227757748243) (lf 3326245) (lf 58827831877675)) (node (lf 4094074901) (lf 123709622509721) (lf 3457387) (lf 4094074901))) (node (node (lf 5570256915) (lf 175925887369248) (lf 127008761233574) (lf 136351925076026)) (node (lf 1318945) (lf 44535523139599) (lf 134706416484532) (lf 1318945)) (node (lf 11879686315) (lf 7852466261) (lf 3522875) (lf 11879686315)) (node (lf 1396146674501828630) (lf 121510733439179) (lf 3449251) (lf 1396146674501828630)))) (node (node (node (lf 4764917767) (lf 8120639529) (lf 123709890863261) (lf 131951059927056)) (node (lf 14362542231) (lf 126457663258823) (lf 129758144512202) (lf 131956025983066)) (node (lf 1482921) (lf 62127843434513) (lf 3187075) (lf 1482921)) (node (lf 7583703057) (lf 119311441748167) (lf 3162451) (lf 7583703057))) (node (node (lf 909820593553129612) (lf 1414163272303001642) (lf 53332287299617) (lf 102265050841116)) (node (lf 6107127827) (lf 58829174317131) (lf 62129454063665) (lf 136355548954736)) (node (lf 3288670217) (lf 132505178579089) (lf 3244315) (lf 3288670217)) (node (lf 102816619602099) (lf 66526426882073) (lf 3490145) (lf 102816619602099))) (node (node (lf 114910844559497) (lf 4094009373) (lf 16242262243) (lf 128655075131446)) (node (lf 8117414157133615939732) (lf 7315529805) (lf 134706483585203) (lf 8117414157133615939732)) (node (lf 1417387) (lf 120410953392339) (lf 3244331) (lf 1417387)) (node (lf 12148170901) (lf 123709622493337) (lf 3375473) (lf 12148170901))) (node (node (lf 117110136316053) (lf 1745097) (lf 66527500755017) (lf 123159127523406)) (node (lf 270361) (lf 12322848423588720623630) (lf 66527500640313) (lf 270361)) (node (lf 15906250925) (lf 16443416787) (lf 3506497) (lf 15906250925)) (node (lf 101717107859607) (lf 120960977551514) (lf 3219847) (lf 101717107859607)))) (node (node (node (lf 109962438246537) (lf 101717107875993) (lf 995415378645057692) (lf 102264782405656)) (node (lf 119307280507029) (lf 7047094345) (lf 129207784521898) (lf 128657893703776)) (node (lf 56628540153895) (lf 62128917192721) (lf 3293443) (lf 56628540153895)) (node (lf 11879653521) (lf 118761685926086) (lf 3490135) (lf 11879653521))) (node (node (lf 1171471) (lf 103916399648939) (lf 12986944728738332016672) (lf 126454307012636)) (node (lf 14698127515) (lf 129206509478091) (lf 16175177905) (lf 14698127515)) (node (lf 12416524455) (lf 8855446076609906966672) (lf 3473695) (lf 12416524455)) (node (lf 102266796671155) (lf 53332287234073) (lf 3260771) (lf 102266796671155))) (node (node (lf 7674638256168252850316) (lf 103916332548268) (lf 1612345848116068390) (lf 113262180548666)) (node (lf 2214813719) (lf 15906480331) (lf 134156727763122) (lf 2214813719)) (node (lf 1925291) (lf 119861130461395) (lf 3309875) (lf 1925291)) (node (lf 16443187381) (lf 1794139) (lf 3424627) (lf 16443187381))) (node (node (lf 1677910035) (lf 47834058006599) (lf 13282196222757367775272) (lf 133054732320846)) (node (lf 794657) (lf 114363102478534) (lf 1693419987324829752) (lf 794657)) (node (lf 11476983951) (lf 16443482325) (lf 3195205) (lf 11476983951)) (node (lf 101167352135830) (lf 53332555817037) (lf 3408255) (lf 101167352135830)))) (node (node (node (lf 1400973) (lf 136901614182553) (lf 6376087639) (lf 123155503644696)) (node (lf 7969822190145161576596) (lf 15638012103) (lf 1639370194860736556) (lf 1835104)) (node (lf 12282306727) (lf 123709085573321) (lf 3482023) (lf 12282306727)) (node (lf 1466419) (lf 118211594469526) (lf 3391835) (lf 1466419))) (node (node (lf 1216014781417381894) (lf 103366643826842) (lf 1013430876934635680) (lf 136349911810076)) (node (lf 1286173) (lf 129207314800843) (lf 1085497268139327664) (lf 1286173)) (node (lf 11879653513) (lf 50033618231379) (lf 3195173) (lf 11879653513)) (node (lf 4094074931) (lf 136903762043093) (lf 3457383) (lf 4094074931))) (node (node (lf 1812127763) (lf 4094107697) (lf 127008828350631) (lf 126456320278586)) (node (lf 1288081172622163990) (lf 15906611405) (lf 1675403390463148084) (lf 1288081172622163990)) (node (lf 7315234859) (lf 5973385299) (lf 3506487) (lf 7315234859)) (node (lf 1499191) (lf 12765570287955625001034) (lf 3342709) (lf 1499191))) (node (node (lf 3691175955) (lf 56630151012359) (lf 136904835915945) (lf 123159664394326)) (node (lf 123705863938201) (lf 113813011087502) (lf 16712016057) (lf 123705863938201)) (node (lf 11812552846) (lf 48934106587207) (lf 3342661) (lf 11812552846)) (node (lf 3825655861) (lf 12839352759550854397980) (lf 3539327) (lf 3825655861))))) (node (node (node (node (lf 2617368583) (lf 3825639449) (lf 121510733455517) (lf 113259361976336)) (node (lf 84023517546404981246148614) (lf 127008023060679) (lf 1630362445917274154) (lf 123159932829786)) (node (lf 434217) (lf 62127843434569) (lf 1974497) (lf 434217)) (node (lf 7583703085) (lf 12617996333166656897046) (lf 3457359) (lf 7583703085))) (node (node (lf 1400987) (lf 33539064422427) (lf 778319) (lf 136349643374616)) (node (lf 3959660571) (lf 14564270217) (lf 130307833036972) (lf 1884262)) (node (lf 3288670247) (lf 132505178595473) (lf 3244303) (lf 3288670247)) (node (lf 63225610002451) (lf 66526963769431) (lf 3342685) (lf 63225610002451))) (node (node (lf 1187857) (lf 4094124077) (lf 133606435250403) (lf 119858981978166)) (node (lf 121508719730837) (lf 5436448843) (lf 1666395641519685682) (lf 121508719730837)) (node (lf 163831125213227) (lf 12470404365078758055954) (lf 3162407) (lf 163831125213227)) (node (lf 7852236853) (lf 136903762043081) (lf 3244397) (lf 7852236853))) (node (node (lf 5570453523) (lf 175925618933792) (lf 1908841) (lf 1523770)) (node (lf 2214830097) (lf 44535523106831) (lf 136355885252788) (lf 2214830097)) (node (lf 12684992683) (lf 7852499029) (lf 3277117) (lf 12684992683)) (node (lf 1396146674501730326) (lf 120960977617098) (lf 3473785) (lf 1396146674501730326)))) (node (node (node (lf 4765048839) (lf 8120639513) (lf 1008927827197329612) (lf 1179664)) (node (lf 14362787991) (lf 126458200129735) (lf 129758144512170) (lf 136354072559706)) (node (lf 1482925) (lf 62128917192781) (lf 3195139) (lf 1482925)) (node (lf 11216124826914660876304) (lf 119311441748119) (lf 3342675) (lf 11216124826914660876304))) (node (node (lf 10537279629) (lf 1414163272303001626) (lf 12986944728738600517712) (lf 113260167282716)) (node (lf 6107389979) (lf 58829979639883) (lf 1657386792527921232) (lf 1966192)) (node (lf 7046832169) (lf 132506252353737) (lf 3359007) (lf 7046832169)) (node (lf 133602945179827) (lf 66526963769429) (lf 3514795) (lf 133602945179827))) (node (node (lf 114910844690577) (lf 11658617006051033448476) (lf 1892455) (lf 131953610063926)) (node (lf 8117414157133615939724) (lf 7315628109) (lf 133605898215603) (lf 8117414157133615939724)) (node (lf 129205167038635) (lf 133605092925651) (lf 3309867) (lf 129205167038635)) (node (lf 16443154611) (lf 136903762026649) (lf 3457393) (lf 16443154611))) (node (node (lf 116560313385109) (lf 1745101) (lf 66527500754985) (lf 126457662455886)) (node (lf 6509830169) (lf 12322848423588720590862) (lf 1693419988130267224) (lf 6509830169)) (node (lf 12684992653) (lf 14295916693) (lf 3522881) (lf 12684992653)) (node (lf 100617327796375) (lf 120410617757850) (lf 3416479) (lf 100617327796375)))) (node (node (node (lf 109962438312073) (lf 136901614297257) (lf 1008927826794610844) (lf 113259898847256)) (node (lf 119307817394327) (lf 7047159881) (lf 62129722712141) (lf 131956428636256)) (node (lf 56628540137479) (lf 123709085573325) (lf 3326211) (lf 56628540137479)) (node (lf 16174686377) (lf 118761685926038) (lf 3539287) (lf 16174686377))) (node (node (lf 1140973575) (lf 103916399583387) (lf 15101305049) (lf 128653330300956)) (node (lf 120409073885339) (lf 13893214411) (lf 132507057660081) (lf 120409073885339)) (node (lf 11342766217) (lf 8855446076609906933904) (lf 3490079) (lf 11342766217)) (node (lf 133053122248883) (lf 66526963769369) (lf 3309923) (lf 133053122248883))) (node (node (lf 7674638256168252850312) (lf 103916332548252) (lf 1612345298024710182) (lf 117660227125306)) (node (lf 2214813711) (lf 14832771277) (lf 133605831098546) (lf 2214813711)) (node (lf 15772115115) (lf 133055269994707) (lf 3359031) (lf 15772115115)) (node (lf 12685058197) (lf 51133398278219) (lf 3178869) (lf 12685058197))) (node (node (lf 1677910023) (lf 56630687899719) (lf 136905372803303) (lf 136353267253326)) (node (lf 6509830173) (lf 936862535504150670) (lf 16712114393) (lf 6509830173)) (node (lf 96768433111182) (lf 14832803989) (lf 3227973) (lf 96768433111182)) (node (lf 101167352037526) (lf 53332555816989) (lf 3441023) (lf 101167352037526)))) (node (node (node (lf 1663117) (lf 1116994424628740264) (lf 6376087631) (lf 126454038577176)) (node (lf 7969822186296669536392) (lf 13490512009) (lf 1639371844329504812) (lf 128658296356966)) (node (lf 15503532199) (lf 132505178595529) (lf 3514795) (lf 15503532199)) (node (lf 32439284441139) (lf 1777753) (lf 3490139) (lf 32439284441139))) (node (node (lf 1187983) (lf 103366643761306) (lf 1859683) (lf 1277980)) (node (lf 121506572230805) (lf 14698537163) (lf 1990771) (lf 121506572230805)) (node (lf 15637815465) (lf 63227757764691) (lf 3227941) (lf 15637815465)) (node (lf 7852171315) (lf 119311441764505) (lf 3211625) (lf 7852171315))) (node (node (lf 3422740499) (lf 4094107681) (lf 127558852821190) (lf 128655343566906)) (node (lf 1288081172622163982) (lf 14832738445) (lf 1675405039931916340) (lf 1288081172622163982)) (node (lf 4094042157) (lf 6241820755) (lf 3522871) (lf 4094042157)) (node (lf 31339772796951) (lf 12765570287955625000986) (lf 3252619) (lf 31339772796951))) (node (node (lf 5838659603) (lf 56630687883271) (lf 1080992019110232232) (lf 128657222615126)) (node (lf 123705863938193) (lf 1712209) (lf 1121530463204868280) (lf 123705863938193)) (node (lf 11812520078) (lf 48934106587159) (lf 3162439) (lf 11812520078)) (node (lf 3825655849) (lf 12839366271999003951132) (lf 83572547584016) (lf 3825655849))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbaa35ac3530729 0x9c235bc3090832 0xa6417c46b98542 0x17cc29746bb85fa) (w 0x1a6a35ec56b0a5f 0x187a35fc69308d2 0x17cc2b546c1876e 0x1b1605780dc8d87)) (q (w 0x15ba363c31b05f1 0x1b04349456f8a42 0x147c2b646c18d4a 0x178a364c53704ce) (w 0x2bc32d45e38bca 0x1b36223845e8d97 0x10d2367c3c904e1 0x1b4e07a86d18836))) (q (q (w 0x16aa36ac46909dd 0x17ec28046d78a5e 0x14dc36dc51f0db3 0x140236fc0e10dbb) (w 0x1784291c5230be2 0x1b8e2f985aa8dc3 0x14042d585f30be1 0x1582373c4350dcb)) (q (w 0x16a42a145618be6 0x1ba613481090af6 0x16f2375c6e109e5 0x1bb622b85bd8a3a) (w 0x7d2370c6e10da9 0x4e424046ef83f6 0x1bce1a983e68de3 0xbec35cc2d10d71)))) (q (q (q (w 0xc6c19082708deb 0xbf435d828e8637 0x14e629085388def 0x12742bb85df0b8d) (w 0x54c0c0449d84d2 0x1be60d9823a8b8f 0x7d237dc2490c71 0x2bc06f46fd80e6)) (q (w 0x1bd637a82fc8dff 0x1c0607a80f10c15 0x99c21a84ed0965 0x1c0e2b585ab0b9a) (w 0x139a382c20303c5 0xa841cd470783aa 0x1e407047098532 0x7240da40ef81de))) (q (q (w 0x1c362b0856a8e17 0x118235cc3690d71 0x16bc2d6470f8246 0x10cc2b6c56d0b5b) (w 0x161e2e885868e23 0x156a2c4c5af0b11 0x1b5c219451b8a36 0x166e2f9859a8ab7)) (q (w 0x17bc2b147138b56 0x196238bc5310e2b 0x99238cc0b3016a 0xc7413847118e22) (w 0x1c7614482f48e37 0x140238dc4030e35 0xefc36745f78bee 0x1c7e18b82708d9f))))) (q (q (q (q (w 0x19a2390c4250d09 0x155a391c427084a 0x1c962b585578be6 0x79c2aec51f0ab9) (w 0x17942c947278a6e 0x1ca61c485330b27 0x14ca2c8c5f30b21 0x15740f4472b8a36)) (q (w 0x5340be455d8a6e 0x1cbe09181f88e5b 0x192432283a70ca1 0x147e28f85368e63) (w 0x14de32482030d35 0x15040d585130aa5 0x154e2b982688a27 0x146608485190a89))) (q (q (w 0x6022a2c0450301 0x9c11d47338042 0x54c2494735847a 0x1ce6223848e8e6f) (w 0x16ac2c2c5f30b09 0x167239dc2ef0be7 0x11dc357473d8bde 0x14d62c3853488ef)) (q (w 0x75c1bb80c700e1 0x1094210867a8e7f 0x1d0e15f83e68e83 0x6023a2c12308c5) (w 0x92431f47478246 0x99436185f08e93 0x108434746c38a02 0x1d3623484548e97)))) (q (q (q (w 0x1a52364c6c901c1 0x734038474f8882 0x1d4e0a8817c8ea3 0x16bc2fd4755808a) (w 0x147628e85ce8bf7 0xce216cc2d90951 0x17522e7c26d04de 0x8c02845d58bca)) (q (w 0x43c10f4051803a 0x17bc2ac47578216 0x178427a47598ba6 0x1d7617f82fa8eb7) (w 0x14ec3afc5eb0a15 0x174a3b0c1090002 0x44c22b45d38bde 0xa9e15380148ec7))) (q (q (w 0x20f8c19d03e1 0x105a285c50d0a16 0x80c313450d86d6 0xc7c13847658402) (w 0x14862908564863f 0x159601380290929 0x1d9e01180250929 0x17123b4c15302f9)) (q (w 0x5ac0be45c58ba2 0x4cc0be45d182ce 0x1db60d2822e8ed7 0x12222e1c5ef0b85) (w 0x17ac2c6476f8882 0x17ac2c1458d8ae6 0x1c6e200871a8b07 0xe5c14183bb04e1)))))) (q (q (q (q (q (w 0xa6c1464771873a 0xe6a3b9c39d072e 0x1dde1e087758506 0x16ea3bcc35307dd) (w 0xa2417e45bb8bca 0x1dee01082f88bcb 0xf9a3bec40304e1 0xdc4138477f8806)) (q (w 0x1e0e14d83968f03 0x66a3c2c2d307d5 0x1ae41cd4787821e 0xeec1e082708d73) (w 0x1e2e0ce81f88f13 0x1df23c6c36b04e1 0xbcc1ca478f8802 0x1c7e18e871e85e7))) (q (q (w 0x9a4000875f0ae5 0x67c0d187608ae7 0x1d7e0ec84e6833f 0x9023c8c1b303f1) (w 0xa6c14547938366 0x104413784128f2b 0x104e18a84348823 0x13423cbc353072d)) (q (w 0x1e0c1ce479986ea 0x144e28981088f07 0x3723c2c78507dd 0x135a3cdc42500f6) (w 0x1174225479d8366 0x1e862f785308f3f 0x17d23d1c6e50861 0x14041ee87a58e7a)))) (q (q (q (w 0x1ea615585728f4f 0x1eae1f5802907cd 0x1eb60f2872b01c1 0x1322253c2dd094d) (w 0x1672114c4890452 0xcf42b9459d8f42 0xf3413847a18686 0x2a41f043cd87a2)) (q (w 0x76411d47af855e 0x1b5c21a47b1839e 0x1ece05380dc8daf 0x6023dac2890739) (w 0xa43bd476b8ed6 0x1b6e36d859e8ef7 0x7923dbc1b309a5 0x1b5c06e47b98e56))) (q (q (w 0x1eee18484ae8daf 0x1ca6042872901b9 0x10d23dec1570f25 0x17ec2ca47bf860a) (w 0x1f061c485fb8a02 0x14023e1c6dd0d89 0x15f413445f58bea 0x17e62fc85008afb)) (q (w 0x10be2f886e3085d 0x1f022cac5af0b29 0x14842fe45f1810a 0x157a371c5010466) (w 0x7942fe855f8ae2 0xa341ca45718a02 0xa3e14782f48f83 0xf7c389c7130865))))) (q (q (q (q (w 0x3723e2c0af01ea 0xa341cd47c7810a 0x15ec2d485da8f93 0x11423e5c26909ba) (w 0x4ec0fb47cd88d2 0x1f4609084608f9f 0x6bc26947d388fa 0x15dc13447d589c6)) (q (w 0x1f5e145845e8aef 0x1bc622f86f108c9 0x158e2b185ef0be9 0x76411e45ef8462) (w 0x1dfe15c877e83b3 0xf8223fc13908fd 0x15ec13447d9815e 0x135c0e784e68af7))) (q (q (w 0x58424e47db89a2 0x10be217850082c3 0xe417685f30865 0x16362c68268893b) (w 0x167a39dc73b0869 0x2e41f7459f8b5e 0x1f7e04281e48fbb 0x1f021bcc06b06f1)) (q (w 0xac24647e18776 0x158c11747e3891e 0x14043d283de8ac7 0x1f9613c82ea8f4b) (w 0x37a3f3c2890729 0x106c07747e98072 0x1b1621086c481df 0x236bc41b0dad)))) (q (q (q (w 0x145c00045158a2a 0x143e28780008a2f 0x422000c5110001 0x14f408445118a76) (w 0x14f629f81088a77 0x42229fc5410211 0x15d413441098a86 0x9a62bc82688a83)) (q (w 0x14aa280c5fd0a01 0x17ac2d9452b8b5e 0x15d62f5857e8a87 0x151a292c5eb0a49) (w 0x17b428745478bd6 0x14ee2f6853a8a1f 0x22a0c5ed0a81 0x177c29e40018bbe))) (q (q (w 0x15de2ef85768a7b 0x14fa2bcc5cb0b69 0x172c134453f8b96 0x14562d4851484d3) (w 0x145a2bdc5a90af5 0x10943e345178ad2 0x15fe21285f08ad3 0x16a61d583a30af5)) (q (w 0xf8c1c580db05e1 0x17e439e85930b0e 0x1f922d7c5f50bee 0x7ac38545b3855e) (w 0x16d6124826283d7 0x11b6236846f0dd1 0x15522e5c5230ad5 0xacc14745558a2a))))))) (q (q (q (q (q (q (w 0x17ae1b587988bbf 0x17b6269836d09ad 0xbd22f8c53501bd 0x99a2fec2fb004a) (w 0x75c03746e98b96 0x145c2c741d7819e 0xc342f882ec8e17 0x67437745f18072)) (q (w 0x1b6428f80dc8ddf 0x1f1e2b782628f33 0x12a22e5c5cb04c5 0x1fae24a87e582d2) (w 0x1bf23f6c0730735 0x9d43d446fd833a 0x16fc239427584f6 0x7ca239c53b04f7))) (q (q (w 0x160414045bf8372 0xcec1cb45818a2e 0x1be03780d28fdf 0x1e9a2c6c58d0691) (w 0xc2421747a7855e 0x1fc619d83dc885f 0x98a2e4c5190b91 0xcec1ca40f981f2)) (q (w 0x1fce35b83dd04e6 0x117a3fac3590729 0x117a23cc28708f2 0x111c23c47f7850e) (w 0x1fee10881f48ff3 0x12323fec4470fb5 0xa1c1cd47ff888e 0x13d40e184dc9003)))) (q (q (q (w 0x2241cd41c389de 0x200e143846289df 0x201616582c905d5 0x201e17780050a2d) (w 0x2d4404c2c307d9 0x15dc2d283fc9017 0x128415c848c8aef 0xac615882ea8943)) (q (w 0x12bc25982cf02c1 0x9cc1cd416188d2 0xb3c16484848b4b 0x170628c85c0901b) (w 0x1de2407c2870729 0x1d4404f4811816a 0x119414e8460813f 0x1f8e22387e29027))) (q (q (w 0x90411f81cb036d 0x156e2ad80dc836f 0x99a40ac0b3047d 0xaa43f848178ad6) (w 0x206613c83848fe3 0x206e13682870fe9 0xfb240ec1b30e69 0xd5c3d5481f8552)) (q (w 0x208e0d981f29043 0x9c2038c0710145 0x1f92204c409080e 0x1f96246849505ba) (w 0x14f629e854d0291 0x154a2a6c6e50865 0x6e2158c2b10b06 0x160e0fc81f70392))))) (q (q (q (q (w 0xe2a372c1fb04cd 0x9c2412c34500fe 0x117a413c3c7077a 0x11ec3fb482988f6) (w 0xf4c1e782708fef 0x20ae1ab83e687a7 0x20b62fb85d50985 0x117a417c0390d91)) (q (w 0xd0440c483188ce 0x53c11d45fb8bf6 0x166c3f948198366 0xb5c13845858b0a) (w 0x138c0d884d48fe7 0x20d61aa84d09067 0xa3a41bc28908bd 0x154241cc2f50536))) (q (q (w 0x137a0c7c18f0a76 0x130e26184c9037e 0xa022a8c40907d9 0x361c38385001a) (w 0x1462140c02305f1 0x114a41dc1870316 0x38208ac46f022a 0xb4c3c0446f810a)) (q (w 0x20f616082f88f03 0xd3c41fc4e109a1 0xad615a86c69083 0xbea18cc319063d) (w 0xa2418fc71d004a 0x210e04286c48d8f 0x176a3c6c2d30f19 0xda41ac45db8af6)))) (q (q (q (w 0x117c15286f0908b 0x20a61428828908f 0x10d427a84ad04cd 0x148c2d685e30ad6) (w 0xe1a256c6d90bee 0xd041c248498682 0x124c25a817c9097 0x213e1e2839a909b)) (q (w 0x1cea428c20f0ca1 0xe5c1ce839f04e6 0x54c120473b8832 0x215602282f890a7) (w 0x9c242bc0ab0a2d 0x98a42cc40d0816 0x902103c245040e 0x134242dc23f0396))) (q (q (w 0x5f21b9c37306d2 0x54c11f485d8332 0x12de25b817c90bf 0xbf21b9c44706e5) (w 0x12ec0be4861808a 0x1dac092818090c7 0x1e7e25f879e90cb 0x5fa3bec3710ef9)) (q (w 0x16443ad48678332 0x176e2ed81c28b23 0x1faa434c1390249 0x134a3f5c7ff088e) (w 0x5e23ffc1b109c6 0x108406f486b823e 0xa14138486d8152 0x14dc1e5861c90df)))))) (q (q (q (q (q (w 0x16ec22948718402 0x21d626c84fe90e7 0x1a7243bc37107d5 0x21dc13848798836) (w 0xe741cb829b0f0a 0x5ac0e5825a90ef 0x21f60a8823e90f7 0xfbc1f6836b0fe5)) (q (w 0x73c0da47f38532 0xbea43fc4d709a2 0xd4c26b46b98d72 0x13440e784d69103) (w 0x6d426b488386a6 0x6da0dac3531106 0x48c0fb488582a2 0x22261c983ee910f))) (q (q (w 0xbe4144802b10c9 0x21c4324488b85f6 0x223616e84a890e3 0x1192447c2a508c5) (w 0x1fcc17c48918512 0xa1c13847f385fa 0x225616b83389127 0x78a263c5d3098d)) (q (w 0x1ae43da4897834a 0x1bd235cc2890bca 0xe6a1c6c369071a 0x12a244cc2a5053a) (w 0xe7c2d2489b82e2 0x227e1b58356913b 0x12523c5c1130f15 0xbba16ac48f05aa)))) (q (q (q (w 0x2141c348a184f2 0x198405386389147 0x128e251848e914b 0xb54247889b047d) (w 0x51c28a854e9137 0x229e010817c828f 0x64c45348a9847e 0x134c2f687069157)) (q (w 0x22b609281788e0f 0x1182457c8130515 0x74411d48b1888e 0x4ec09a81789167) (w 0x22de1b58354916b 0x22e60a585d1047d 0x19ca459c1c91165 0x18fa45dc30b062a))) (q (q (w 0xedc30848bd87ee 0xedc30d48bf8c7a 0xabc17548c18d1e 0x22f645e86909187) (w 0x192a462c2790c85 0x943bc48c78882 0x232e0a984949193 0x2336135826d0829)) (q (w 0xe5a467c8bd0d39 0xcc413848d18116 0x9ac19b48d38656 0xc242194335866a) (w 0x22d4011817e866f 0xf8246ac13b026a 0x2dc1f548d7855e 0xa9414d86cc91b3))))) (q (q (q (q (w 0x236e23e84608d9b 0x2376192804305f1 0x95e12b810f04b1 0x96622086ed0bf1) (w 0x1872376c2a30901 0x1a6a46fc3a7075a 0x189e46f86270752 0x237e33e83b70c31)) (q (w 0x13360e784cd0371 0x189e31388df0d05 0x19a246fc2af0d55 0x1f0230bc6170752) (w 0x5e2470c395053a 0xd40bb48e38046 0x11444548e58286 0x238e471817e9117))) (q (q (w 0x239e09f813902fd 0x218e3bd802710c5 0x28a474c29f0029 0x3dc38848eb80d2) (w 0xf043be47118492 0x1df621087d88783 0x21223ecc4251145 0x107c3d74849883a)) (q (w 0x16ce20f85b28f5f 0x1bfa3f4c4270fd1 0x109441246ff8842 0x11be212846e904b) (w 0x17ea451c41b0db1 0x9ac2ef45fb883e 0x17c621385f08bbf 0x212a2d7c4270b5d)))) (q (q (q (w 0x106419b484b883a 0x10be20c842e866f 0xf23d3c41f0f4d 0x134a476c0010a4e) (w 0xfaa477c5ed09ce 0x110422948f187e2 0x23d615e87f291e7 0x23de33c830b0c1d)) (q (w 0x1a9a12bc25703b5 0x229a47cc67904f2 0x204c24048fb804e 0x11a4359446188c2) (w 0x133c22548fd8d4e 0x24062a4811891ff 0x19b223ac5c108e9 0x11322e0c60b061a))) (q (q (w 0xb542544903835e 0x22bc2324905891e 0x241e16086f6915f 0xfba484c2bf0fe5) (w 0x19f2485c44d099e 0x243634c86871092 0x7d2487c2af0911 0x6cc38349118112)) (q (w 0x23bc09084489227 0x1e2248ac1b31046 0x6b40884917881a 0x13961b684e49233) (w 0x8fa29fc53f0acd 0x11a427845678052 0x24761a984d09237 0x90203bc0770a2d)))))))) (q (q (q (q (q (q (q (w 0x94c48c491f8ef6 0x8e2490c241047e 0x1742491c251035a 0x248a492c2410042) (w 0x249411d49238166 0x249e0d6825a924b 0x24a6482816d091d 0x118229dc53b1201)) (q (w 0x48c0f94901827e 0x23c619d88f09257 0x442496c1a503c9 0x442459c8b3116a) (w 0x1eda497c213042e 0x162417841d983b2 0xac3bc49318db2 0xf9417a4933804e))) (q (q (w 0x141443c4935872a 0x24e60538630926f 0x24ee33682af0d0d 0x24e2196c32d04e1) (w 0x4944714939815e 0x21403c8618824b 0x184c03d86448c33 0x1cf43d746198c32)) (q (w 0x21de1a988768c8b 0xa9614e82a50d69 0x1ad422c82bf11c1 0xa9413887810bd6) (w 0xd4c1f587850ef2 0x116604281e6854b 0x55c24a88ff0481 0x1eda470c7dd0172)))) (q (q (q (w 0x98a47fc91309f2 0x24a249ec20101da 0x243225ac48f096a 0xabc34f490d8b2a) (w 0x24a617782ed04f2 0x1352374c2030dd1 0xfc4067493f8366 0x250e2af87049283)) (q (w 0x22a207cc20f01f1 0x123c48284b502e2 0xb0c24a448f82a6 0x1efe1d987be920b) (w 0x16fa4a2c12311c5 0x48c4804947897e 0x46a480c9450e1e 0x54449249498016))) (q (q (w 0x252e16584ae924b 0x1cb23a9c03f0ea5 0x1140be472d807e 0x238616188e0929b) (w 0x172a46dc11f11b5 0xd522e5c41b01ea 0x5fa1aac4d70bda 0xc5c2ef494f806a)) (q (w 0x5de08981768bbf 0x5ea4a8c0810a15 0xd8426f417b8286 0x151e2a3851089bf) (w 0x225635d889505f1 0x142a36ec6dd0fd1 0x255628889538156 0x13224a8c07d12a1))))) (q (q (q (q (w 0x110c26fc4c509be 0x144428c85430bba 0x255e1b384dc8a87 0x42422184db0989) (w 0x16641dc44438b6e 0x5b424943b98a82 0x1104264459982ca 0x5060a087d092b3)) (q (w 0x13c427a836509b9 0x127e2e4849e89bb 0x72e0e581d103e5 0x18aa2e4c11d0b7d) (w 0x15540d547d18406 0x15560a888148357 0x2c6000852d0161 0x60c01a811302fd))) (q (q (w 0x6ae03181aa8a5b 0x15a240ac18904cd 0x93a3dcc0850f72 0x1143b5424f8a7e) (w 0x256e0fe85108a7f 0x1832058c03b0161 0x181e45d86070612 0x1b0a45dc47d08c5)) (q (w 0x6440be495d8306 0x2144309495f8296 0x4740bf46138eca 0xdfc1ef4765832a) (w 0x1e8c36c87990b3e 0xfec1fc857c90a3 0xfee29c886c87f3 0x1532428c0af10a1)))) (q (q (q (w 0x4842df486d91ee 0x83412381088b7f 0x191a2bdc57b0412 0xf824b0c67b010a) (w 0x17d42a6873d058e 0x2bc320496387ea 0x259e01980ca92cb 0x25a6203806b0195)) (q (w 0x2442043c529010d 0x14a294c211035e 0x12a4249496b805e 0x25b60d285628953) (w 0x19da3e8c7d10c79 0x1b9a4b7c6430406 0x32a4b8c3a5060a 0x1eea0b7c25502de))) (q (q (w 0x15ca3ddc2731062 0xfdc3d74831867e 0x25ce0b281108f5f 0x1ebc07583fb0b41) (w 0xabc05485f087f7 0x17c637f86668b43 0x27e044809f1221 0x1992075c0eb0f65)) (q (w 0xedc35947af876e 0x1ebc30a49758c52 0x25d447b84348f5f 0x176e1b385da886b) (w 0x1a424bbc3090dcd 0x11741ce45f18be2 0x199c057869092f3 0x1ebc07588be92f7)))))) (q (q (q (q (q (w 0x206c15f871c92fb 0x20dc42386f10dda 0x4342df46ed8512 0x1bc616c84928b7f) (w 0x1d6a38ec2890735 0x25fe234875b8a46 0x176a4c0c1cf0371 0x1b842f0830f0622)) (q (w 0x11a429186e70f46 0x176e1c88794861f 0xe5c04e836f0ea1 0x1b9a370c0891222) (w 0x644396475191ee 0x108e21188a08e5b 0x3aa450c41f1185 0x6b40ec40eb8836))) (q (q (w 0x106620c87be83b3 0x1682212c4250e51 0x106c2ad40e781ce 0x107620e89288837) (w 0x4922adc10d1229 0x107c49841258216 0x1b7621386dc8b43 0x235a394c04510c5)) (q (w 0x5a4088441f883e 0x1efe47e875a82d3 0x1182431c2790d11 0xe9c32d44618246) (w 0x23e412c46578cae 0x1ac434286ab0d4e 0x235e02289069187 0x1a123dfc7bf0d5d)))) (q (q (q (w 0x24a634e8915874e 0x18ca3f6c2730fd9 0x4342e448bf917e 0x224409c86ec8b93) (w 0x29c1174139906e 0x203e40782708ddb 0x1f6a3f7c39f0fdd 0x24c61a987ab0bd6)) (q (w 0x1ab434083a70d2d 0x195e32b86648d03 0x110403985a508a1 0x22fc31286210f66) (w 0x1e2c22b45a5873e 0xe6c19d82730992 0x3cc209478b872e 0xb04378883c81e7))) (q (q (w 0x1ece220878a8de3 0x232241ec11d11c5 0x22fe499817d114e 0x1ef422481d911dd) (w 0x5b416c48c98366 0x1140be849305f2 0x1eca0b6c1550582 0x10448344938112)) (q (w 0x241e21485088f67 0x260e32e87c30d11 0xe7c1d383970d09 0x261e0c188e2930b) (w 0x25f6039808912f9 0x2243d786c51181 0x55448248c180e6 0x262e03987989313))))) (q (q (q (q (w 0xa9e04e82a70131 0x149c4b883130079 0x1fc28b80010afa 0x91c2364001800a) (w 0x83c07c82070eb6 0x99a07cc5230ad6 0x12418986c30af6 0x14a024c5230ad6)) (q (w 0x1428a45278022 0x24224b8c1090af7 0x91c28c4909808a 0x1e8c3f783de931b) (w 0x1e6403986d90b3e 0x158c03986ee8fdf 0x1f22377c7990b96 0x1dcc1ac826d06d2))) (q (q (w 0x8fc251892686d3 0x15ca251c1570482 0x212c041807f04ee 0x1a9c34282779092) (w 0x1e8c1f983f50d62 0x232448a86d90b2a 0x124c31b47c98d22 0x2a430886350c76)) (q (w 0x1e8c3f7839f076e 0x17dc2dd85d5117a 0x1f24483844b0946 0xa0601582808947) (w 0x4423f7c03f10b9 0x1d5429f885d8326 0x1fbc4918751117b 0x47442e491582a2)))) (q (q (q (w 0x1b7c01a818102fa 0x22f4146492780e6 0xe5c1cd835904da 0x241c48a839f124e) (w 0x128c0a889230f92 0x1d9c25a817c8947 0x1f260a88240896b 0x128e34884a30366)) (q (w 0x1e8245ec34112b1 0xe241c3827f0522 0x1bfa13fc8490d46 0x9dc33180018002) (w 0xfcc36c85950a3e 0x197213bc7a307ea 0xfd413f82770002 0x1b9c28f859507e6))) (q (q (w 0x1a141d386d90f46 0x1cc3e186668003 0x18ec12c863484ef 0x6e40e680d10c6e) (w 0x99c12181fb03ea 0x7c13981830d86 0x44c17c82fb02fa 0xda42c180450502)) (q (w 0xfc41fb82ff04ee 0x15ac00087a30dce 0xfd423641b98a46 0x44417f81bb0a9a) (w 0x57c0be814d0502 0x13b42e582670306 0x15ac2fb85bb08aa 0x6ee02283af0a46))))))) (q (q (q (q (q (q (w 0xf40e6c20d1029 0x91c12285250a32 0x1bbc00285530afa 0x260c05786ff12c6) (w 0x44c08e81bb0cba 0xda42c1827305c6 0xebc1d988c10736 0x147c2b581b9073e)) (q (w 0x128c00086d90a46 0xe9c46b87508003 0xfd4024403d8d0a 0x199c30785f107e6) (w 0x1b643d186e70a3e 0xbe425b84908093 0x6e60aa82c1008a 0xda404489750091))) (q (q (w 0x5543f7803d0372 0x128c483844b0002 0x15407d86288003 0xfc0cc802f01f2) (w 0xfcc1fa88cf05fe 0x1a9c3d186e70092 0x83426e403d8852 0x9142ec846d0a32)) (q (w 0x1bbc134857d048e 0x17dc05785e312c6 0xf41d783b30d4e 0x128c48384bf0cce) (w 0x65c41e40018002 0x3e60aa84b4807b 0x5e20dcc52912e9 0x1a420ddc197023a)))) (q (q (q (w 0x25740be40018002 0xfc41f68151004a 0x443e82430f46 0x1aac249897484d3) (w 0x1e2a13bc6a70d62 0x249c22085bb0baa 0x1ac435581ad0bee 0x24a40a882410d4e)) (q (w 0x9a41cf89070852 0x9a40a9890484d3 0xfba134c0010896 0x83424f427f8586) (w 0x136c111814504c6 0x20b42648489090a 0xfac1f6833b0552 0x17542e183f10596))) (q (q (w 0x1e8c37384410ad6 0x1aac29185f70bea 0x12ac35386b10cce 0x1e8c1f8880888db) (w 0x241c000826908da 0x16ec2ea827684d3 0xe9c34289890bee 0x42258269073e)) (q (w 0x1104275882c84d3 0x1b0431286210b4a 0x1b6428f84290f5e 0x9de1db85f70b76) (w 0xe1434282bf11f1 0xe9c34286d90b2a 0xfb419d83530d0a 0xede000826907d6))))) (q (q (q (q (w 0x25f422484070fb5 0x1a141a9839704fe 0x1b641cf83a70a3e 0x413488c90f46) (w 0x230a000c3b707e2 0x60408980290dee 0x9a600080270042 0x10d42d8853901b9)) (q (w 0x1ca41b480730112 0x9c3f780a504d2 0x1dea134c9070002 0x1fbc373875105fe) (w 0x1b94370427f804e 0x1fbc45381030306 0x15ac4c2833b04ee 0xe7c05285231316))) (q (q (w 0x9c21483a70d0a 0x9a405c827f016a 0x1592134c001120e 0x9a600082690896) (w 0x9de01480210ded 0x1edc01387b111dd 0x112413480010366 0x1fbc13b875084ff)) (q (w 0x241c34283a7004e 0x12434843b78002 0x1240dc81108093 0x9c01e87ef1156) (w 0x241c13483b70002 0x24c41db403d84fe 0xf61348449007a 0xa401080271099)))) (q (q (q (w 0x241c000803d0093 0xf62f5840e8003 0xcb2000c0f50001 0x1444b480550022) (w 0x6643f7802f007e 0x6e61a2883080a3 0x19aa134c0010d65 0x1a2213fc421084e)) (q (w 0x1084348432d8842 0xede28287da868b 0x10d643c85051261 0x12a2213c4270cf1) (w 0x135449b84e7021e 0xb0c1f384011266 0x21e421a84490efe 0x602236c72106a6))) (q (q (w 0x84499846d03de 0x1e241cb82c30ef2 0x21e421a84490efe 0x1a3221ac72106a6) (w 0x1c7c2fe446d8842 0x124643c834f0726 0x124e13f82810a89 0x12ca210c4210c35)) (q (w 0x13c42f3851d130e 0x124c234820f05fe 0x7bc26c88410e96 0x124426b84d1076e) (w 0x11b413f832d10f2 0x10d43a080890842 0x11240b6827e865b 0x2152196c435065a)))))) (q (q (q (q (q (w 0x1ddc1a78271056e 0x10d43a0832d10f2 0xf0c1dd84e6876f 0x135c2688397035e) (w 0x1d041968879076e 0xd3c3b843b7886a 0x21521e1c3170e3e 0xf0c1db84490582)) (q (w 0x21e421a8741065a 0xd5a196c43504fe 0x21e41f783ed0802 0xcb43a082bf04ee) (w 0xbcc1f3432d8e46 0xd3438f885485e7 0xafc19688790e86 0x1dec44482f486af))) (q (q (w 0xafc19688790872 0x1ddc13842f586ae 0xd5c201840105ea 0xbd6213832d10f2) (w 0xcb61f680270929 0x21e428382f50689 0xafc3bd83ec85eb 0x1c8436382f486af)) (q (w 0x840138746876f 0xedc21343c387da 0x10041a687aa876f 0xca4391827f04e2) (w 0xedc43c8323065e 0xcbe01383e88653 0x1134210c2c110c1 0xca414485050272)))) (q (q (q (w 0x1c8417a842710f2 0x1e241a787e68653 0x109c18b82f50e3e 0xbd61948879076e) (w 0x1c7c38d83510e85 0x109c19482f50e82 0x16fa17ac3b710f2 0xacc3c441418282)) (q (w 0xd5e1ab84268653 0x1c7a1dbc78910f1 0xc5c1db82f3069a 0x1c8443c842706ae) (w 0xbd444542f3868a 0x9c213fc74104fe 0x10dc49a82f58506 0x109c43c84010806))) (q (q (w 0x10e4179431785e6 0x9fc390831710f2 0x9fe17988790872 0x1ad2179c3510f55) (w 0x54443243179126 0xd5e0c1817c868b 0x1aac33c841f0d21 0xb1616982c4876f)) (q (w 0x109e07880e90c01 0x10d613f80af07bd 0x20ba236c0390c1d 0x18140c680790402) (w 0x39407e80ff0c2a 0x3d433640ff84fe 0x124e07a86948923 0x18c224fc0ad0b19))))) (q (q (q (q (w 0x3b430844a381d2 0xb742f584148953 0x103a25ac7e3088e 0x1e9a25bc26b04da) (w 0x19e43e084db8676 0x13ae07a868689bb 0x1f8c22382dd0079 0x13b6172877c807b)) (q (w 0x17c2292c6db076d 0x153429c873d09da 0x1a4411085010bea 0x1a741f880f504fe) (w 0x1faa276c6790a0e 0x14a613f87fd0fe2 0x1636139843f0f99 0x14922d2c2191221))) (q (q (w 0x9fc1f884b51272 0x1cf429486aa8a4b 0x14a613f85f50f4e 0x1034407833b0a0a) (w 0x19e41f885250816 0x1df2292c4ed0d22 0x16fe13f80f50e26 0x16fa2c2c27f0b09)) (q (w 0xf418486ab055e 0x19e41f885250d3a 0x149627686af0d22 0xaa43f2858d0729) (w 0x10d43be83b70676 0x17dc39e85bb015e 0x1a441f886b30bea 0x141413f86a70d5e)))) (q (q (q (w 0x1f1221ac52509da 0x1a743e083090676 0x1a441f88435096e 0x149427686af0cf2) (w 0x3a4254443584fe 0x13b621b84348953 0x149633583090d19 0x1aac22484db0fb5)) (q (w 0xfc407a87a289b7 0x13b421a869d073e 0x16142d5443584fe 0x3a431944ed866e) (w 0x1c9c06e458581ea 0x824288458d84fe 0x1aac32285f48bcf 0xfc433c863f04fe))) (q (q (w 0x1846074863e8c03 0x1f82310c4350ccd 0x1cdc310462586d6 0x189420a82dd05a6) (w 0x23342088601096a 0x137435544118d22 0x9fc185849c882b 0xfc4436869c893b)) (q (w 0x155225ac27f0a0e 0x148c2b582630486 0x127a26ec27f0a6e 0x1acc1db87a7075e) (w 0xc04182873d0d56 0x12fc3d1854d0bea 0x127e13f83f109ba 0x944088811f11c5))))))))) (q (q (q (q (q (q (q (q (w 0x13760cc855504a6 0x12d62088621096a 0x188425a84dd0e01 0x197a25ac4110a0e) (w 0x13761f886550f4e 0x137433c837b093d 0xcec21a85070822 0x12d422485eb0fb6)) (q (w 0x127c05988c8893f 0x1f6c19d841109ba 0x12d422485eb086a 0x137607a865a893f) (w 0x127c24887a70925 0x1f6c19d83f10a0e 0x140c25a84490bd6 0x14a433c449f8d22))) (q (q (w 0xfc421b880f0676 0x127c284840d0816 0x6543a944378822 0x237c276849d0c1a) (w 0x94c088869d01ea 0x14141f888330aaa 0x12d606087c8893b 0x19e2276c4cf0aaa)) (q (w 0x127633384ed093a 0x65401a86070e75 0x21ac04580f5005a 0x8d406081110d3a) (w 0x135433c855504a6 0xf2c41384f705be 0x199c2768833093a 0x13e441142358a0a)))) (q (q (q (w 0x13b411a893f0246 0x47c45d42358cce 0x94c46d811085bf 0x199c11a87ff0aaa) (w 0x10dc24f82c5086a 0x19e211ac6910822 0x11242f583f109b6 0xb162828691046a)) (q (w 0xe7c357842f0d39 0xb1433c84b7082a 0x8d61f8849f046a 0xb160d984b51039) (w 0x211ac2350d21 0x90c454400184fe 0x28a20ac2630306 0xb1426788d10026))) (q (q (w 0x226c12081111166 0x30412880c704a6 0x1e24138843b0aaa 0x1044205840d0a0e) (w 0x1cda009c23502a6 0x1f02060c2dd05a6 0x103c063c36b06e2 0x4c25b803d0182)) (q (w 0x1b22009c621046a 0xf613f8039031a 0x1a6a060c41504cd 0x9fc3d2423581ea) (w 0x1a5c073860a858b 0x39e34386330d2a 0xdc642c89171035 0x38206ec27f01b9))))) (q (q (q (q (w 0x9fc1c240e184fe 0x103e13f8430870b 0x38a06fc27f01bd 0x9fc1f040e384fe) (w 0xf7e13f83de87c3 0x10ca1eec27f07b9 0x9fc1c4441184fe 0xe2e13f838a8713)) (q (w 0xf8a1c3c27f070d 0x9fc38143e384fe 0xbb613f82ec882b 0xbaa177c27f05dd) (w 0x9fc17842eb84fe 0x10be13f86de85e3 0x1e8a218c27f0f59 0x9fc209443384fe))) (q (q (w 0x10d613f85708827 0x1baa21bc27f0a45 0x9fc280443b84fe 0x127e13f85f6893b) (w 0x1b6225ac27f0be9 0x9fc2fc44b784fe 0x13b613f880689b7 0x1e62280c27f0dc5)) (q (w 0x9fc402452384fe 0xac613f82b08a53 0x1b9a006c27f0019 0x9fc12c457184fe) (w 0x17d613f882c84b3 0x15322fbc27f0e21 0x9fc2b1454d84fe 0x17e613f86e88ac7)))) (q (q (q (w 0x2142300c27f0d85 0x9fc4b1460d84fe 0x17be13f85ee8c43 0xc3a312c27f12d9) (w 0x9fc3df430f84fe 0x18ce13f897e8c63 0x25da31ac27f0eb5 0x9fc256463784fe)) (q (w 0x18ee13f87c2895b 0x9a2079c27f01e5 0x167c25b426984fe 0x19162ca838884ff) (w 0x5e2331c2790715 0x107433f46a390d2 0xe4070441d855e 0x54c2b384948cff))) (q (q (w 0x12c40b184748d83 0x1fb417741638966 0x1b2601780ca8d87 0x15f21b8c40506e1) (w 0xbba1d8c3b1076a 0x60c4a246d984e6 0x104236fc2650db7 0x1392370c30107ea)) (q (w 0x13fc0fa8397039e 0x139605380de839f 0x2482371c0750a2d 0x4ec2e446e5816e) (w 0xd7c03285728dcf 0x1bae2f984108dd3 0x372377c13108e9 0x16e03a809100b6)))))) (q (q (q (q (q (w 0x38c381c51f096d 0x1c4e020896a8e23 0xbba38dc1530ed5 0xc2436885f38be6) (w 0x119609184648e43 0xf8a391c3410589 0x16741f147278682 0x162c29c80de8b3b)) (q (w 0x1cee0d286608e53 0x14d617685350fd1 0x205a394c72905d9 0xd041ef4741886e) (w 0x1c5e38b823087bf 0x10423a1c3410715 0x54c060474b87e2 0x147628e84da8ea3))) (q (q (w 0xeb61d6807b070d 0xbc2258c18d0961 0xe0e2c480e30706 0x12d220ec41d05d9) (w 0xba41c544c7898e 0x12723adc3e301c6 0x10344b347718f8e 0x1af635e80dc881b)) (q (w 0x21ba3bec5c509b5 0xc6c17c82fb0566 0x6f402f85128eff 0x157c13181e303ce) (w 0x12740c581870ade 0x6f428941e78e82 0x1e6618486d08f17 0x12da097c12f08e5)))) (q (q (q (w 0x5cc17d44738b12 0x94c128811082e7 0x1e9615783e28f47 0x8c400281450ec1) (w 0x12dc28f852301be 0x15f2118c4b50e2a 0x14d23d3c3a1074a 0x11cc2d945358072)) (q (w 0xc1c181857c8b67 0x191632284b68f5b 0x7143b047b184f2 0x244096800302be) (w 0x384049826700b6 0x6140c485e68007 0x1e0202dc26504c6 0x24617c82fb0536))) (q (q (w 0x18e2049c0e90b69 0xc131412d81d2 0x71609d88e28007 0x238c0c0803f0335) (w 0x179e35e82628b6b 0x60c07486bd04c9 0x4438946bd914e 0x10341e6843d10b2)) (q (w 0x1036192811100d2 0x95a389c2bf1199 0x222c04742578482 0x95e04e825703de) (w 0x128c1a0827f07b9 0x222c26a86850d62 0x60412b82110392 0xdd41bb81110056))))) (q (q (q (q (w 0x1c4c3c7878d04e2 0xaa41f882d30122 0x1034192804311ba 0x10362ca84b68123) (w 0x10f4251c2b70799 0x24619288dd0122 0x10f2389c77d0911 0x80c332477d879a)) (q (w 0x1e36192877a8f03 0x128c46e40918122 0x1efe0fd87408947 0x9c41ba837704ae) (w 0x604029801110b2 0x1e340488281003e 0x2374192843d05a6 0x6440c184a30222))) (q (q (w 0x18f2048c1950086 0x2bc330425781d2 0x5c425342d38d1a 0x128e0d2850086ef) (w 0xf8a253c19710d5 0x91408445018676 0x91c4aa80de8f1b 0x14e404081fd03fe)) (q (w 0x127421787410c02 0x8bc12285108f83 0x256a3e1c0db12a2 0x1f0c291843512a6) (w 0x67e24e8521033e 0x91c0ff87c38076 0x15ac13282670f82 0x88c13147c1886e)))) (q (q (q (w 0x88e093812b03c6 0xe6a0a4c54f0291 0x1e431d454f8db2 0x1f163d787988db3) (w 0x14361f6850d07dd 0x18023e3c873093d 0x60c43e87e18486 0x1c0401081ef11c6)) (q (w 0x21740bc47e3807e 0x1f8a0d6c1ad0376 0x22f433441bb8a0a 0x19ac33a86710cde) (w 0x3d4076861c8cd3 0x19d63a786928ce3 0xe1a1d4c3a90bfd 0x127c2c9843311e2))) (q (q (w 0x1d0e13c87428e9f 0x6021fbc3f70a99 0x6ee0f781510376 0x170630385c10d2d) (w 0x181e05c80b3119d 0x22ba3f1c7030dfd 0x1d1c13b47e98246 0x20f40884277804e)) (q (w 0xbf416882fa8fd7 0x148c37e85628fdb 0x116e22d847e8dfb 0x247a0ddc1bb03ed) (w 0x12ec3aa47f18502 0x12ee33c81b30fe2 0x11a447f843f0f8d 0x19bc25d86730cee))))))) (q (q (q (q (q (q (w 0x19ce49281108977 0x44c0d984bb0426 0x6cc0f6872f026a 0x2cc35e862e8977) (w 0x1cc0d98241014a 0x7d412181510d7b 0x6cc39a81b30976 0x59c0e281108977)) (q (w 0x1cd412181d10d7a 0x6cc25d87911046 0x11242f2808c838b 0x44225dc82311fe) (w 0x8c01584bb042a 0x72c411816702ae 0x1ccc12044bb903a 0x23ea25dc1b30976))) (q (q (w 0x17962b582650306 0x1af62c28325084d 0x1af42f2852f01b9 0x2cc052881d0486) (w 0x179603981b30fe2 0x1bdc22483930f39 0x76408846bd85fa 0xbf435e812108ba)) (q (w 0x1ef40b380230056 0x207425d85e50f26 0x4d40e886728243 0x207409081f903ea) (w 0x229a090c1c50366 0xe9c20741c5846e 0x8de1d386d083b3 0x11220ddc1bb03e5)))) (q (q (q (w 0x12ee440835312f2 0x31a048c1010121 0x8413b40c784da 0x14607d805084ef) (w 0xf2000c4e90001 0x2d4028403d81e2 0x1796274863080a3 0x198a318c0b90f91)) (q (w 0x1c943824663810a 0x1af629684588ce7 0x10ea368c183129d 0x218c33d472589b2) (w 0x250220ec41d05de 0x1cce1f183dd014a 0x1f1a14ec29d08b5 0x116e34986990cea))) (q (q (w 0xeda34cc1eb09a9 0x6c069479d92f6 0x5bc06640bb8176 0x1854107866482df) (w 0x19ac05786548f7b 0x1e9605787a48f8f 0x1a423e4c1330f9d 0x1e0432047cf91be)) (q (w 0x193c10186ac8f03 0x201631b86ac8fe3 0x3ba403c18d0c01 0x1d2433340ef806a) (w 0x2ee05d80cc8e93 0xe12066c19710b9 0x227c1f7480984f2 0x5542a2480f87da))))) (q (q (q (q (w 0x5a424a48158246 0x6743974169891a 0x12fc21f844b0992 0x8cc0d286b0891b) (w 0x192e042864a8467 0x204240bc1130301 0xd417848118586 0x208e18486609037)) (q (w 0xac2416c2c30de5 0x192a158c2eb0592 0xe1c1c287d9118a 0x16d60aa85b4870b) (w 0x14f611681590a79 0x1f32325c55f0939 0x26a417c2790882 0x8fa0e9c0a103a6))) (q (q (w 0x2bc31648318042 0x2a649c86590152 0x10721c1c51f0705 0x2594323441d88e6) (w 0x19ec41786889067 0x1a6a33dc68f0d16 0xfe2344c677100a 0x104620886d3074a)) (q (w 0x1212345c7790025 0x114a163c2c7059a 0xe5a098c1310252 0x1972166c34f077e) (w 0x1932229c65f0882 0xe9c2b84779918e 0x20f62c482f0900b 0x37a426c40d0715)))) (q (q (q (w 0xc7421e48518e06 0x13ec423431d87a2 0x1b3413843d188be 0xbc0eb437386e6) (w 0x13ee27e81ba83af 0x1b3625b85711219 0x1e6e314897b0f35 0x12f21a2c0450689)) (q (w 0xb216bc2d705ba 0x1dec15b80310502 0x14142c2402d8082 0xb76184854c8063) (w 0x11ba3c3c10d0f0d 0x14e42af82670d7a 0x165c3ec46bd8ade 0x224425c8172908f))) (q (q (w 0x9c20b9c289106e 0xd3c25cc2890fda 0x1a6427f48558fce 0x217610389548d33) (w 0xf8a36ec0f10db9 0x167c056852300c2 0x1bac1764863896e 0xfbc1f582a907e2)) (q (w 0x16ac3a583e68dd7 0x37c394852f0552 0x792375c6eb014a 0x157c03c8523044a) (w 0x86c0ed474b893a 0x1fc3ad41db80d2 0x724397421b8686 0x3de07b83f68687)))))) (q (q (q (q (q (w 0xec21fbc02b05f9 0x221c00046e38dc6 0x21a609180008eb7 0x4ce09f813308c5) (w 0x10d209fc16b1165 0x21b62918771044a 0x5e4495813f0475 0x6bc066413f8246)) (q (w 0x2282437c92b128a 0x984259447388e6 0x1b0c33f44f189e2 0x18c26446c38072) (w 0xfcc1fa855290e7 0x21f644086b090f3 0x1ac2440c0790c51 0xa443044d789ae))) (q (q (w 0x144a445c2891113 0x7f41a08067049a 0x7a41c5826503fe 0x14bc28d85930ad6) (w 0x2142b4858d0a66 0xbf4328811304e6 0x95c347863d0302 0x11401482770d06)) (q (w 0x29444580b90166 0x19e45381830442 0x112c12c88cb0d51 0x48408982730d62) (w 0xa41a2818110c2 0x19c35282e3008a 0x4440b5894c80cf 0x19c29f885b047e)))) (q (q (q (w 0x9362ae867e80cf 0x216c38d88b90221 0x4b4300425782a6 0x18d2289c6610df6) (w 0x11c418384b304c2 0x12ca130c4370b9a 0x3b42ff43078a3a 0x25ec36e447181e2)) (q (w 0x86a28ec6790c1e 0x9d4176421b815a 0x6940fe853c84eb 0x1ce4358453d8256) (w 0xd4e1a986b08a7f 0x1ac20d7c1af0d61 0x138c35841b18362 0x134e26986b089c7))) (q (q (w 0x1ac2268c4d10d61 0x111c35844d589aa 0x113625f844c888f 0x1ac2265c4cb0d61) (w 0x12fc1ac44cf899e 0xd3e1a786b086b3 0xd6a1a8c3510d61 0x6cc358435b897e)) (q (w 0x138627086b08367 0x1ac2225c4bf0895 0x1e44358455d8fb6 0x19fe3fe86b08b1b) (w 0x1ac2341c4bf0fe9 0x17ac35846a98ff2 0x17b62f686b08bd7 0x1ac236ec8410d61))))) (q (q (q (q (w 0x12fc41046b58d6a 0x1ce625f882a8e37 0x1ac23c8c8350d61 0x220c35841b5836a) (w 0x160e25f85828fb7 0x22123fac7ff0d61 0x1c1c35847f9897e 0x1ff648986b08e0f)) (q (w 0x1ac23ffc91d0d61 0x1be435847b78f6e 0x156e2ad86b08df3 0x1ac2410c87f0d61) (w 0x1e5c35848199032 0xa9615286b08f2f 0x1ac2415c8770d61 0xd5435847d58faa))) (q (q (w 0x4e625f813886ab 0xda22e4c4bf0b91 0x22fc3584369897e 0x50625f8140906b) (w 0x1ac2009c0130d61 0x1bcc35842f385e6 0x207640e86b08de7 0x1ac218bc3170d61)) (q (w 0x12fc37347938f26 0x73e25f81ce8dcf 0x1ac2420c8b10d61 0x12fc33441218242) (w 0x6de25f81b68cd3 0x116a422c4bf1089 0x12ec358445b897e 0x20fe41f86b08977)))) (q (q (q (w 0x1ac2407c4bf101d 0x1a2c358482d905a 0x8ce25f82328d17 0x1ac2408c8110d61) (w 0x1a64358437386e6 0x215642a86b08d33 0x2602166c2cd0d61 0x12fc3664877897e)) (q (w 0xdc625f83708d9b 0x99225fc86f0d61 0x1444123822b02b2 0x15bc0ff81fd03be) (w 0x1bec330422b8a42 0x1bee1cf84fe8d63 0x21be0ca81910221 0x23ca43fc1a50869))) (q (q (w 0xd43ae488388d2 0x1c9639284d48ebb 0x2122442c03b01c5 0x142c43c4849881a) (w 0x314469843c9117 0x5ac12a40c580d6 0x226e0e8821e9127 0x2164019804b0ef9)) (q (w 0x31404d404b8022 0x1342062c033079a 0xae437944d18676 0x207e202881e8efb) (w 0x2532247c447091d 0x52c456489f829a 0x25240f148a18216 0xa6c44741e383ca)))))))) (q (q (q (q (q (q (q (w 0xcfc1b385f48537 0x15d41a0800c867f 0x239c088400d90f2 0x15d630b866c86cf) (w 0x17021d4c3a90c15 0x80c13145f58a06 0x223e20288d88c2f 0x22ae10183a70959)) (q (w 0xe1a258c3150961 0xc6c17b45918b22 0x2bc2ce42f78082 0x90c11c86050d8a) (w 0x1c7a2cec6090c02 0x1ccc068810506de 0xf8c1ee80a907e2 0x217213fc27f0676))) (q (q (w 0x38406e820b006e 0x12742b7853904ce 0x9fc30d8659048e 0x82e23882430472) (w 0x7c10584710c01 0x6040f7859d05f6 0xac014817d0306 0xaa40448471057e)) (q (w 0x94039833b10c2 0x7b40c0420b90c2 0x2184015820b0082 0x1a4c234845a83db) (w 0x13fc134869b0d2e 0x6043a3811308fe 0xc841a7836d071e 0xbec192831b064e)))) (q (q (q (w 0xb04105804103da 0x32a0f6c8610056 0xd52105c01f0052 0x1d1c0c0844903de) (w 0xac16081ed06b6 0x3f410541ed804a 0x7b60f688608417 0x7b60f682bf10c1)) (q (w 0x213211cc0fb0d91 0x9cc03986850676 0x1aca0f6c1ed0726 0x7b4047427f9252) (w 0xb041c984208583 0xc9e4bd85228643 0xafc160839310c1 0x1141fb894c86b7))) (q (q (w 0x21920b9c44d02e6 0x5ce0b9804507ee 0x1fe42c280a90a45 0x10417e80290472) (w 0x22c2fe81730b9e 0xdbc19081ed00e6 0xe3c1c9868306d6 0x9020b9c35b0582)) (q (w 0xac1518837099e 0x11418f82fd10aa 0x5cc1c783451112 0xc9c0f682c10726) (w 0x1c0218fc35b00e6 0xb040b9834f0636 0x149c1384321863e 0x10417b82b7003e))))) (q (q (q (q (w 0x5cc1a783210e02 0x39404582c10726 0x2192020c1ed063e 0xd3c22685050272) (w 0xbec015871f0646 0x104210804510c2 0x1060f682c10726 0x1bd20b9c3e5116d)) (q (w 0x4a0f6c391077e 0xae439c42c186b2 0x1a406442b984de 0x194385834a8193) (w 0x9e43d8884d06ba 0x19621785230076 0x1c7213ac27505dd 0x209c17bc7e70082))) (q (q (w 0x9c41ba882c863f 0x111c35484a10ffe 0x111c24781b48643 0xc9e161832c8647) (w 0x2402196c351107d 0x924376434b888e 0x99c36880e086b3 0x1bd21adc56f0a72)) (q (w 0xd7614482f70776 0x139a1b5c44701f1 0x1eaa086c10d08fa 0x1d403b436d882e) (w 0x634078874080eb 0x9cc19d839880ef 0x10f21bac4510992 0x31c1f5438f880a)))) (q (q (q (w 0xd3413840c7869a 0xe6638b80dc8723 0x1f2a1c3c6e9070d 0x1a121ddc3f507e6) (w 0xf9613982890afe 0x108613883731001 0xdcc210834f072d 0xdcc0aa82d486e7)) (q (w 0x1cc35c42d5888e 0x2b4004858086e7 0x10bc291884d074a 0x15ca210c3411092) (w 0xe8c3d483dd0a52 0x21e21d1c3410756 0x10cc18283dd92a2 0xa4c239445b8ae2))) (q (q (w 0x95a215c42b10f2 0x11bc2b48035014a 0x79439580dc8943 0x149e44c880283cb) (w 0x160617b83cb0271 0x13922cec6b10ee1 0x6840ac812b12e2 0x17bc2ce85130a3e)) (q (w 0x198425b85230ac6 0x229409686b10c72 0x31602580c48257 0xbfc25b858904e9) (w 0x15c0258054825b 0x792025c3250122 0x68633082d3034a 0x13cc20781bf0775)))))) (q (q (q (q (q (w 0x14bc14885e30b56 0x109436b87b90a66 0x3d413ac0850ad2 0x1a04356864f0fe2) (w 0x6fc14a83ba884b 0x16ac27984f5081e 0x794299852f0bc6 0x1e4a0dfc0dd0dae)) (q (w 0x216430842958166 0x144e02286b889cb 0x1ed2160c2c1116d 0x1802299c2f7108a) (w 0x1d2447d859d8306 0xc9404880548bc7 0x3942c284270952 0x6e010801b0bc6))) (q (q (w 0x24220cdc6e70335 0x1143f9401b8036 0x6c05a89088bc7 0x6c05c85e28037) (w 0xe842bb401b857e 0x15343698529074a 0x10dc2d584db0b0e 0xe2617383888bc7)) (q (w 0x4ba2fec07301c1 0x1d0418281c702be 0x201421d86350b96 0x80c342843b81ea) (w 0xd4c1f5461b8ca6 0x1a0644e82ee8c73 0xb12341c0f10c1d 0x25ec3e784b70706)))) (q (q (q (w 0x24841cb85990d0a 0xb04012821f0222 0x24409d89730cf2 0x2fc0298059006a) (w 0x284062869107e2 0x141421e809b03a6 0x234c0088611071e 0xf3407282710d06)) (q (w 0x7442e8825480b3 0x27406980210166 0x1ac20580c50472 0x1641e680e50c22) (w 0x3b431440598d06 0x51a02cc0590123 0xabc487848502ba 0x444282855a8137))) (q (q (w 0x20740ab825304a2 0x59c40e409d852a 0x27410882150222 0x1844314869d052a) (w 0x1da204ec0ed01ea 0x127205fc0df006a 0x48c397807306b6 0x1ff40fd84490366)) (q (w 0x5ac0e240c58cce 0x54c11d88531166 0x31606286670366 0x98c2b5852f017d) (w 0x1e4c121816b014a 0x135a05fc14f1032 0x1da422487cf0a02 0x1cf42b582650306))))) (q (q (q (q (w 0x84298852f0d22 0x1e4c05280dd0c62 0x24ac03981510486 0x34e0d981f5103a) (w 0x1dcc34887cf0a01 0x163439786850976 0x15ac039807b0b36 0x90c05282630bce)) (q (w 0x52c05f823b0f26 0x86410b81110c52 0x34c0fd80c50426 0x4840d9822105c6) (w 0x141c357409d813a 0x3160728600817f 0x34e091804310cd 0x98c11781fb03e1))) (q (q (w 0x10fc3b181808243 0x13420a7c15501f2 0x54e36a880909b2 0x55e2b181df0a45) (w 0x1cc0aec6b90d09 0x19840d281a10f72 0x111c410416785a6 0x8741e980a28343)) (q (w 0x7c61f8872283bf 0x23a108c08f0141 0x1a44758099078a 0x9e441e84b68133) (w 0x87639d864e842b 0x1e640e082970ddd 0x15ac2d5826504ce 0x98e1a18886843f)))) (q (q (q (w 0xa563b6870d0c2d 0xa5e2d6841907b9 0xc0417682c90a99 0xbc21a1c4b70b12) (w 0x222a178c03b04fa 0xbac17680090526 0x21a056c0ad07b2 0x1b1401d80878a1e)) (q (w 0xebc2a942eb8dfe 0x63a176c95108b6 0x1c141228247024e 0x1c021adc6170bf2) (w 0x72426a43838322 0x7b417b41c983aa 0xaec2a841d58d72 0xaee204877c83db))) (q (q (w 0x1a4a1e9c2e907c5 0x4ec4b943d981ea 0x1a7209dc17f0302 0x22409243dd81ea) (w 0x1c24449825508be 0xccc06782a30532 0xb4400f88d300d2 0x1eac1f6834d0416)) (q (w 0x18e422683c5087a 0x202c0728507016a 0x1a61ee801b080a 0x32c0eb836f0f55) (w 0x2d40348471005e 0x18441ee80e5080a 0x4961cf82f680d3 0x14c02a813d002d))))))) (q (q (q (q (q (q (w 0xe6c3a3828c802f 0x74404c41d78112 0x1cb447d8255009a 0x234c205806b0472) (w 0x8e4010802703ae 0x394205806b0176 0x1e24469833100d2 0x26630880910656)) (q (w 0x2ee312825f10fd 0x2661ee80990d05 0x1a0a0e8c34f0729 0x2661ee8099064a) (w 0xa0c0ebc0410729 0x10f442c820b8eee 0x1c0421383c504ab 0x139212fc0e508e2))) (q (q (w 0x264072843d0416 0xb4138429987ba 0x26412f83c9077e 0x1e2412a42998532) (w 0xa6433884a9005a 0x95604c80e504be 0x12dc2cf80f90f39 0x3941e2843d07e2)) (q (w 0x24412a809900d2 0x10f212fc3dd0896 0x97c00983dd078a 0x1a407282550122) (w 0xdc430842558132 0x1a4072843d0026 0x1a612a82f70132 0x8640e7829d0b05)))) (q (q (q (w 0xf7204cc08909de 0xf141ee406980d2 0x234a034c09100d2 0x24621e80cb06de) (w 0x1014205820b0581 0x234a048c09110b2 0x32e11c843d00d6 0x14c0098023036d)) (q (w 0x10e442c80110416 0x223c1cb80890196 0x394059802f0122 0x183c1ee83c500d2) (w 0x184407680f10c52 0xe6c1c6839c8027 0x14e28a81488047 0x16ac31d86e105d9))) (q (q (w 0xec42b4069886e 0x32e03987968123 0x526003800904b1 0x13b20e7c1a503d1) (w 0x992105c07f0702 0x15b436f4239848e 0x6fe05781be84ab 0x12dc21785950711)) (q (w 0xb2c1c3425f8ae2 0x10cc2ca82910012 0x12dc3228523085e 0xa6642486cd0d0e) (w 0x165442582910019 0x3625b84330ae2 0x14a418281b91011 0x15c404185930b0e))))) (q (q (q (q (w 0x1ec424f84db0866 0x14542a5429184f2 0x1a1a08dc11b053b 0x97429e42a38d96) (w 0x46a160c92d04bb 0x69449681e9040a 0x1182102c49d0abe 0x2140e741418282)) (q (w 0x1fc0418516839f 0x3421086210f4e 0xb2e0c988a0801b 0xb4633786370d41) (w 0x2094211803b0ae5 0xcdc13c83090a52 0x194c421866685db 0x7c421e43058d22))) (q (q (w 0x212c426839f01aa 0xd0425b859501ca 0x1924419800c83e3 0x15a421082a2801b) (w 0x12dc28f800d010a 0x4ec443400d8d0a 0xc3e1d3830e8657 0xa9a13ac20304e9)) (q (w 0x21432942a78206 0xcce2a381e28663 0x82e2c4820b0f4d 0x98e09182630655) (w 0xb962a682e507c1 0x98a195c7490ee1 0x148c06f8073006a 0x199a1a6c4b70a3e)))) (q (q (q (w 0x1a441b7c34d015e 0xd6e0d2835a86e3 0xb9435982970ca5 0x12dc28f80df0a46) (w 0x1cf44bd869d052f 0x1b0a172c371096a 0x7ac3834381873e 0x204c145844705aa)) (q (w 0x111c09184bf08ca 0x1a441ee82e483d7 0x49c19942e58a0e 0x6660cc8944870f) (w 0x1a121b9c03506e5 0xdcc3f14125824a 0xe2633383738c76 0x19e41c485070019))) (q (q (w 0xe26172844f06e2 0x16c0e682470f19 0x1a7202dc50b0a2a 0x6f40d5438d8a0e) (w 0x10bc2918435006e 0xb9433c40378ee2 0x1141fb87468357 0x15bc4c38266837b)) (q (w 0xa240de42e58246 0x9ea1dfc1ab037b 0xc4c1dd8541020e 0x103c11b83f307ea) (w 0x9fc34e84f309ea 0x16c42f485070d66 0x12fc0fd82e50c1e 0x1a14255844f01a6)))))) (q (q (q (q (q (w 0x34e1c481ab077e 0x1ed403986d70d39 0x1b1c17f8319069e 0x141c05782f7073e) (w 0x41e0d583890cce 0x9fc34e82750ca5 0x1a1428380af0d66 0xe24083866701a6)) (q (w 0x141c1ee40d38d22 0x2bc1a640d381a6 0x6ae0aa8746820f 0x48c2c14237807e) (w 0x9ee4a8851084eb 0xb9612382450316 0x6942b187c10c76 0xc4e05786510d5a))) (q (q (w 0x1a603483b308b5 0xc662fc818b033d 0x194a1a7c0d30d5d 0x194a18cc2470632) (w 0x1f8c01d83190c4a 0x199c0578313069e 0x1a4433c80d306de 0x63418a84148627)) (q (w 0x1ef43d780028633 0xd434281d50c2a 0xb8c227842f0842 0x15bc25b851f0a56) (w 0x10c1314003893a 0xc64302800300e6 0x195a001c665086e 0x196a1b7c39f05ee)))) (q (q (q (w 0x251a001c6610006 0x7ec09189450f0e 0xe26330860500ee 0x10c226848b0e8d) (w 0xc1c488dd0282 0x41c18980d30cb2 0xd43f140038d22 0x193c33087f102ce)) (q (w 0x41e001831301a6 0x19943c084ad0cb5 0xbdc1cf837302cf 0xc4c171844f001a) (w 0x59a006c1070006 0x494256416786de 0x1a1c32388ab0406 0x34c006868f0d1a))) (q (q (w 0x165a006c0030626 0xd04042838b0d7a 0xbec1ae82730d0a 0x1dc30283250086) (w 0x3408386410f02 0x194a083c3130006 0xd41ae86851086 0x49624e87e30a72)) (q (w 0x340018313020e 0x2428540038d22 0x6a442680e30b46 0xcfc264807307fe) (w 0x14e40a0843f091a 0x167c1f182c9093a 0x2bc3918341096e 0x3d406984b50ba6))))) (q (q (q (q (w 0x4c342866701d2 0x2ea004c6910006 0x1a140428667015e 0x80c43f400d8026) (w 0x3432c868f0177 0x1a140048653010a 0x12a001c0030026 0x181430a80098086)) (q (w 0x1f8c01a81d4801b 0x1a6034863a820f 0x87e184821f0965 0x10d40f180810539) (w 0x61c0c588630f16 0x197c2fc8617055e 0x15bc33286410f02 0xd2214ec49d0abe))) (q (q (w 0xd7c28b858f0662 0xabc3d2841f10c6 0x1f8c31d803b0d56 0x12dc2cf829d015e) (w 0xdac1b886910cf2 0xa76001844f069e 0x10c35c81d50115 0xc4e001836a83ab)) (q (w 0xd3e32487310959 0x218c342878b0fbd 0x237402182a906ba 0x157c0c3818b0c0a) (w 0x12742fc877100ee 0x19043c0866102ce 0xa7400180d30cca 0x1cc289416786e2)))) (q (q (q (w 0x1ab417b839f037e 0x1a120dfc64f0d2e 0x1a5c3f881bf084a 0xdc414e800301a6) (w 0x5720dfc167015e 0x18ec01a8073010a 0x184a0aec6510fc6 0x1dc3054107820e)) (q (w 0xe7c08384ad03aa 0x2634118410785ee 0xfcc188807f0afa 0x1834402863b0c42) (w 0x14dc104820d0c9a 0x18ea0eac0af0406 0x1a140ea834f010a 0xa740df815d020e))) (q (q (w 0x4940b3831306e2 0x41e1b8829d02ce 0x258430480430d71 0x80c436807700e6) (w 0x1964347868d0c8e 0x34c14e8371020e 0x2340e580c8820f 0x98c4378027005e)) (q (w 0x326091817f0e8e 0x39428e8125807e 0x57608386110026 0x1eb4392837d08e5) (w 0x1e9428b833b06be 0x12dc2cf86790f3a 0x5ee0c1817a82cf 0x6740d1800702cd)))))))))) (q (q (q (q (q (q (w 0x1acc101843508b2 0x2bc38886af0d56 0x194c04280030cce 0x4c24e855f0d0a) (w 0x34c083815d0626 0x10c06440038d22 0x4c07287010193 0x32434140d38c22)) (q (w 0x41c308801301ca 0x1c47640c98006 0x10d42af81a308b2 0xa8c29b8711093a) (w 0x21407880f509ba 0x57600986850ca6 0x12c142802f002d 0x1a0c192804305f6))) (q (q (w 0x3240ae861101ca 0xe083800305c6 0x1cc21780350355 0x17e4329401784ea) (w 0xe02083c6b30193 0x12dc2b885390b12 0x1d640f1415d893a 0x59e28a854b0886)) (q (w 0x624218807d0102 0x183c0d28203030a 0x41c359844f0ca6 0x11b424180170cce) (w 0x102440541078cf2 0x1cc342863f0a4e 0x24b43ef83590226 0x15ac2ab85610e0a)))) (q (q (q (w 0x62610181a504ce 0x63c093864b112d 0x11c2558247048a 0x5640b341a38406) (w 0x24b4116800b024e 0x15ac2ab85610e0a 0x113c05581a30c2e 0x2e10181a50906)) (q (w 0x156438a80530465 0x2040c78127112e 0x794123824500fa 0x120c0c4800b052a) (w 0x80c0d280470956 0x41c33386b30ca6 0x87a005c003002e 0x9143b840178b9a))) (q (q (w 0x14842e9825d0a86 0x127425a81870316 0x194435681a50f82 0x43e08785b4820f) (w 0xcca005c00b0a11 0x49e12382450316 0x195c0f587810875 0x113c25583210d0a)) (q (w 0x196c332800b0006 0xc8c32b857082cf 0x59c33083090696 0x59e00580030cb6) (w 0x97a0c4c00b03d5 0xcc4359818f874e 0xc19086850312 0x2c1a541898016))))) (q (q (q (q (w 0x62c3e141a38312 0x6fe3e0842f030e 0x72e2b58239002d 0x75632881bf0d59) (w 0x6d43428331031e 0x111c00181890346 0x2e34e81670016 0x7bc42085650549)) (q (w 0x59e22382d510fa 0xa005c00b0cf1 0x2e00581898036 0x29c1a6418f8a0e) (w 0xf0c00184050c7e 0xb0c001800b0cce 0x41c33241a38006 0x1cc29141078cee))) (q (q (w 0xa1c31f839b014e 0xc3c784050782 0x29c14a865283c7 0xc405863f0e92) (w 0x41c005866703c6 0x113c24181a3031e 0x2c60d380b083c7 0x148c2178435017a)) (q (w 0x19043c080850656 0x2ea0d3c3d50caa 0x1a140d38653010a 0x68c0c7810703c6) (w 0x2ee0018483089e 0x10043f281730cfd 0x63c1938107888e 0x111c001800b02ce)))) (q (q (q (w 0xd440d041678176 0x1af41cf884682e7 0x1dc43a480ff087a 0x1e0401e860511a6) (w 0xf632a86610c82 0x194c07fc20310d9 0xcec083803d03aa 0xcc40b985070cfe)) (q (w 0x59c22381b50d0a 0x19e400580030176 0x812005c0030036 0x2a01ec0ab0076) (w 0x21443f40bb87ba 0x202a083c6530a6e 0x2c074863f080a 0x1802005c0bb0006))) (q (q (w 0x198205dc7490db6 0x59e32a865b05ba 0x1f44053876d0ca5 0x1d2424e87710a42) (w 0x18aa05dc0bb0cce 0x10bc31e862f007a 0xe6c03980eb0a46 0x1a7201ec4b70a3e)) (q (w 0x10dc2d586b303b2 0x2c22684790d0a 0x1abc19b869c81d7 0x3ac21b85ab0cf2) (w 0xfc400180bb0812 0x11e438d40bb87ba 0x7b41c840eb84da 0x160a0b9c0b507d6)))))) (w 0xac3a3418f8726 0x2940c783ea8057 0x11341a6846510d2 0x343)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,126456119107681),(1,136354945777850),(4,8301967166263631487121),(5,136355214319802),(6,557135586452495638440284717072),(9,1761313),(11,8356649896469834682729152039452704),(13,1794255),(17,968387732626915470),(21,127007217606798),(22,114363102503057),(24,16711385121),(27,34456525933561299637288977),(30,2765586444309998013760095187571541276908544032),(32,14161666199),(36,16175161499),(37,68009715026031669142495374),(40,1085487917256876177),(41,477405752642912262),(44,123708749561889),(45,96718529946966143096987654),(50,34458186293667916167774230),(51,1117006519592108152),(52,36573585121563832947761184),(55,544757697290793403921059741836),(56,534854176828936409132123234440),(58,27447730199),(59,7583760401),(67,3173083188253604069382),(72,1842015682263474191),(73,175925820325917),(76,616566683083258070679520747635),(77,896300930824261719805153918982),(78,12550856818),(79,534855084556336815274632355976),(84,119859250954267),(86,826973266125263952599805714459),(88,2332699957505438474630911179841551),(93,74961924220796889036439667),(95,1843312),(96,1441254696504721440),(98,10805018672),(99,8486488680436583743642),(100,100063678693408),(101,986407080079278103),(102,16174710961),(105,1040454673117929505),(110,157232310468630),(111,157232310468622),(112,157232310435854),(113,157231907782670),(115,594281949282553203270517260367),(117,72846304045477938352169075),(119,1288108115019358233),(121,1585329197751664657),(123,53332421509149),(124,1925346),(127,544967994196099094),(131,74961665777170391254097979),(132,222104838832168),(134,1103510017314291881),(135,1080993115333263526),(138,13208413748962376736809),(141,459389154841739270),(144,6491148554827686996450446789574682),(146,8523359632990122778769),(147,6287826782410755496058979652878385),(149,8855274910680901091346),(150,63169731774145141888139278),(151,33853797224871843798065196),(152,1612345298024603689),(153,127006882013353),(156,74962256293718162583183475),(157,101716906524814),(159,1040434330542162090),(160,74962256293718160636829811),(163,261232970529128454),(164,517972787932028935),(167,1612417868745203782),(169,62480652945560966867165760774480781391),(171,2213875032562933694490),(174,7932536844844729106449),(176,7464226349789387355817909219360840),(177,61146921975063847792725458119500890152),(179,72543814246066556355690528),(180,1058470170803470504),(182,16108052687),(183,66497783078335928956305556),(185,990912328974794909),(187,96768432914471),(189,91268994965547),(196,136354945687738),(199,64987548226604016281632883),(204,132506654793873),(205,72542412189929220567335027),(207,17833685179344264362057734),(208,318542681359049086774749037120799814459424),(213,129208119910542),(214,8892172917275649982630),(215,100617462112370),(216,102816485367922),(217,102816619585650),(218,8338914727845095194738),(219,842273197286178931),(220,4243142995755611521030),(221,1121499123901980838),(222,127008023109815),(223,4169319977468205203478),(225,113652751966364216383438932),(226,103916399624347),(228,115461137539186),(229,8356649896469834682729152777682976),(230,1441218403963764753),(231,11437499287489785290790),(232,972895731307823218),(233,7969808679346279465096),(235,972895730905170071),(237,75264635128894884081279129),(239,75263159303789047847223432),(243,34458555084417158242156576),(248,68009751716821545016410145),(259,1441184319908610073),(261,1062181873441894232894583963671),(264,65289890294415920855195784),(266,463918595677175822),(269,104584702257691367991533587),(270,8855274924974552252467),(273,792375319070627035314632597536),(276,7505387856700126030729720984199195),(277,1072173342002614473207792746519),(281,11585073224686030372890),(282,136354475212833),(283,129208119910545),(294,23878314304437908488241169),(295,2250764014361208225820),(298,1589897674336206880),(299,129205166882958),(300,517972787932479526),(302,94904920068299343331254321),(304,4464621020979418177569),(305,127005875159182),(308,136354878382177),(315,117661637206171),(317,247726569760817175),(319,136354475982937),(320,13960339627),(327,8486466158589753508040),(328,34760417780097321146114080),(331,856729467301350999266238398490),(332,554663031952743786334015193110),(333,127008157278374),(337,1008926175781453851),(339,554652754386361290527830343824),(344,6774587279018832520536411041497158),(346,1058459725644046478),(348,8670960626972396986483),(349,71032472544650382047158386),(352,777520040665467497350672293910),(354,50583642456090),(355,1630361895557537869),(357,1085493966584332461),(358,968391028141899890),(360,72544035606949261717733408),(361,1080983769819512859),(363,1085495068377850032),(364,131957301846188),(367,136904701427881),(370,4169238912674912673815),(373,5800994477726347653479185850236946),(374,3925396716716939097658544245693005465043664928),(375,1504246261309030414),(376,1504258905692782599),(377,120960977641586),(378,968390482010407111),(379,127008090284239),(386,10552519497147426201632),(387,62129386946608),(391,36574212409954727564599328),(395,69823546729544850863652978),(396,15200662114420499152913),(397,116562259992721),(398,8302025738900263403673),(399,1121523315238363340),(404,8302021240799134081227),(406,1121520566727778418),(407,990912328639266987),(408,12214525975),(410,1080987069898670224),(411,12987016787981905813536),(415,517967839459205205),(417,436892599731879950),(418,126457730261174),(422,127005874192410),(424,120410819158130),(425,120410953375858),(426,1017933376915914866),(427,11409670193),(428,172627285393437),(429,6491138632567140770348641150042128),(435,128105185640590),(436,8486484176836486152307),(437,15772475506),(438,8265127749902600339612),(440,1040451373173760032),(442,61484056442545548688442607980019204146),(443,130307833176253),(444,73752592536779443454320793),(449,123157181997089),(450,103371644007166285533864018),(451,6287799533827022899667315519225895),(453,1540278906820018198),(454,1974368),(455,8302021240248908120221),(460,2213875024315052933142),(465,471006293541859169428238257925715126272006),(468,8264825971336050040848),(470,1540297598853333017),(472,1837521980254421017),(475,12766200861180407021594),(476,36271058496239748084465688),(480,1013431426891849943),(486,123709622419609),(488,1080990919330308294),(489,104575441073425443669098511),(492,126458870415393),(494,1835041),(495,12765664863547799822362),(496,1558296054712582170),(497,1558295504352788506),(498,1040445326731444279),(508,1837521980522823709),(509,3948040130970779885582),(516,121510733349021),(518,343),(520,123323420545417065324085277),(521,12987016787981636993041),(522,124523824041332732282142752),(524,12987052816778052313120),(525,3579082725447983906838),(526,70730646931632084994351118),(527,12765628834750780792858),(528,284757040223115861970487869462),(529,12322888959833724805134),(533,117269752542751101043810383),(535,2147663886),(538,30790016974870),(539,413),(547,129208120270962),(549,15436898419),(550,15705333875),(553,8634112156672665083962),(556,1396163716999208998),(562,127008761233591),(567,1288077325875019790),(568,10201727009),(569,481935193277063238),(570,36271648864101102147436584),(571,136904835915888),(575,1080992019110232231),(583,1080993118688862322),(584,123159127375905),(585,128657893703713),(590,432),(591,420),(592,10552596058884471709728),(593,517946396431958042),(595,132506654687401),(598,4464621025927824343072),(600,1657386792527863825),(602,416),(603,428),(604,8523364152535823220878),(607,1085494516138827890),(609,112443752355270242096283730),(611,63779392602162),(613,134705409581170),(614,134704335896755),(615,124808731189362),(617,134155586650226),(618,134154512908402),(621,424),(622,123157785034785),(623,112443752355270242096021554),(624,136905641074802),(625,136905640812658),(629,123159932780577),(630,123624987840968476690931730),(632,931042135182645058132087799841),(637,1121524412870746278),(645,26105495558),(646,8265127745504016564378),(647,26373931014),(648,213308745809960),(651,27447672838),(652,224853617901608),(653,3449143),(655,3514655),(656,3547451),(657,2147696662),(658,8855419053355559501905),(660,1504253408134668358),(662,3288653839),(665,8523377664983972364403),(666,2951834876848168452113),(667,1117015865104793657),(668,3547423),(669,1992482571333195325446),(671,1062978720179241074),(673,7504788693721075031186426613301288),(674,13892927654),(678,53332488618016),(679,100953275899617767240359950),(682,12617998493),(686,1117016966630621298),(687,3547447),(690,15772434587),(691,111613048217770),(692,1288077325875019802),(695,3547457),(696,53332220182560),(698,8265105228602035347534),(699,3431499767861029175324),(700,3285347),(701,222652648275983),(702,224306009833544),(703,48384350666807),(704,72544072590571531473723507),(706,15033663521),(708,3514703),(712,36573843362474465589395478),(714,3514711),(717,3383643),(718,11878760480),(719,3514715),(720,409871001766641678),(722,1121514516997619865),(724,1824024375511933004),(726,3514721),(727,3357699279667998572614),(729,3948067152569081397327),(730,1080993114729283750),(733,3449191),(734,3481959),(735,3579082731498519478331),(736,1080987069696835665),(737,3416427),(738,3481963),(739,129205166981262),(740,837770698042974323),(741,6510051384),(743,1080987070167130256),(744,12684992654),(746,3449203),(749,119310837670039),(751,8486515704233438339277),(753,240187571662398902717919789084),(754,1080990362527006776),(757,124259646742642),(758,124259109585010),(759,32989308600346),(760,1288149352677900302),(761,1589814654229069838),(762,1121519466343170129),(763,3579082725449796026397),(764,66524144861216),(765,4243215057748501389391),(766,157240296472590),(768,4026925088),(771,123157852938333),(774,3579082731498989117472),(776,1277985),(777,136351656902713),(779,1441218405239021600),(780,117659959230487),(781,529893347403551748361854582863),(786,517946946456313882),(787,1117015867252736089),(792,14698373298),(793,544997684231733304),(794,66527433523256),(795,508960090113040416),(796,990912328974418034),(797,50031738748950),(817,12618036865013211848759),(820,7505070978810781986970028349177906),(824,15033630753),(825,1445722004530806822),(826,8634112177563386011744),(829,59487983428382150590640564383324520527),(832,100953238713362108937527310),(836,74962256262181963698995232),(837,8154429267762761384050),(844,616567892599378012461369319538),(849,1049465169229775018),(858,986407080079966322),(859,12322934001327489499206),(861,113813011112078),(862,1950106471165780000),(863,9150621011627119288416),(864,129207784407227),(871,119311441690777),(876,409860005374984217),(878,1121520566459342962),(879,1441278886632980512),(880,12986944727088460570656),(881,3579069212449608753158),(882,8080516178031825715357),(884,3431468238265322266630),(885,66196436693305054948753422),(888,8855495615104014434446),(889,990912328974811250),(891,1035945575932575886),(892,846779546565165170),(893,1121530463204606041),(894,6789226010846232313882),(896,15033565217),(897,287),(901,22750052358),(903,127558852821175),(904,1745010702),(905,58830449360938),(908,86322065391674),(912,34155733468823776454246414),(913,517964540790104090),(915,12765664862997775466522),(916,2951834876848168452110),(918,1417361),(919,127005875388566),(920,9150593984536427307062),(922,12617998514),(923,129758144315579),(926,3416411),(927,14832607381),(928,3758489632),(929,103367400792108542871592982),(930,127558852591799),(931,127005875323022),(932,12483526717),(933,2250768520160596983833),(934,13208413754460270542886),(935,66194370657973198062354454),(936,1441281085924638752),(937,12550799505),(938,13893066928),(939,136351858475181),(941,828762946817433697),(942,113812741693455),(943,136355885252797),(944,234211372563578886),(946,100616656527502),(947,15772434575),(949,11409891470),(951,13355960682153647882282),(952,4026990624),(953,1035946125889749142),(954,972895730905194646),(956,8634112154473641828406),(957,13960339611),(959,8523382166934332252302),(960,1116994974383554617),(961,118211594494102),(962,120410617782426),(963,131953543487632),(968,9003029041347177382002),(969,842273747041992818),(970,119311374598343),(971,986407080079573106),(973,10552519497145412935712),(974,12766200861180407791708),(975,124807925784691),(976,3357699280217553043462),(977,103916399558813),(978,12765628834200420999227),(979,1837521980254511180),(981,14765744338),(984,463919145969901590),(985,1058472370632253585),(987,1099002566443196530),(989,911193692718559914615343013959),(991,12415533088),(992,355816809846669344),(994,7140022254965532469084536254709792),(995,981897980947316763),(996,100617193595030),(998,13208413754460270772294),(999,128657490829387),(1001,1121523315976364201),(1002,1121520564311597170),(1003,8560329705974331457736),(1004,1540279456911474743),(1005,1017933926738862194),(1006,120410617757883),(1007,1396163716999209010),(1008,12683968544),(1009,50031738748942),(1012,1040455773099507895),(1013,100617394978988),(1014,113813212414094),(1015,16174629009),(1016,1117024661197946937),(1018,1121520564580032626),(1019,1121523315976626377),(1020,102816552271987),(1021,824258249557745814),(1023,1099002568590942322),(1026,544988887064903712),(1027,62126433763345),(1028,12618036865563303231567),(1030,1630361895557636173),(1031,986405979695562867),(1032,1058466323385000050),(1034,129208120107191),(1035,11409670183),(1037,1504280895925338182),(1038,103366643867762),(1039,1013430323218956363),(1041,8855274878243026100282),(1042,1540294300318351379),(1043,136903762043084),(1044,1121523315976560841),(1045,986406526230118514),(1046,1058466873409724530),(1047,886401642377635721902182555727),(1048,103366643761295),(1050,120410953089138),(1052,8486479672687237652682),(1053,224857711607857),(1058,119861331779699),(1062,47834259308566),(1063,1013428126947156118),(1064,2147696654),(1065,129205167079578),(1067,224854087524358),(1069,102816485294234),(1071,129205234262170),(1072,13893189830),(1073,50032745381907),(1074,126456052400270),(1076,100616522113121),(1077,127005405561001),(1078,265743168031686678),(1079,12081045649),(1080,8265118744350733107257),(1081,13651108582383788711955),(1082,1121523865061097589),(1083,134702658117747),(1085,103915862761628),(1087,517946396499173398),(1088,10200997911),(1089,108203325485551235583762470),(1090,1288072925882269703),(1094,131957301944492),(1096,1040455773166624934),(1097,103916332548273),(1098,72543814313632103021019278),(1099,11437499272096421175334),(1101,1116996623853338792),(1103,13892976813),(1105,3506273),(1107,11812552859),(1108,103366643810474),(1109,4464621025927757226016),(1110,1035927981665894568),(1111,1040455773099507878),(1113,102816753746090),(1114,12416532649),(1116,102815948292238),(1118,111829881547431942942285874),(1127,123159933321309),(1129,123709286916241),(1130,1515689),(1131,129208053055695),(1133,136904701657257),(1136,129208053096635),(1137,1441958),(1138,96768163667983),(1140,109412682432649),(1142,351290667613413382),(1146,1058466322848104590),(1147,113259362132049),(1148,126457662332999),(1149,1441947),(1150,136354877808745),(1152,1117024664487215287),(1153,1053967119656853683),(1155,16644964449),(1157,8634098664021563957402),(1164,842273747646120104),(1165,13872496542763753201720),(1168,6899906535768945041562),(1173,127005942538418),(1174,11437499272096421175318),(1175,136901614297260),(1181,8265123242997524987979),(1182,175925887426585),(1185,1950125162796302374),(1186,15503646896),(1187,6863017558368784269427),(1189,13577312604388730839117),(1192,26105798679),(1193,213858971246598),(1194,2176950012070290743302),(1195,1675403390463221812),(1199,102815948218510),(1200,981902378725490711),(1207,1117005969499996217),(1209,98967926169768),(1213,14631256091),(1220,15772434651)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456401,get4 s2456401 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456401 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfa4154881b0055 0x294139818f0cda 0xd3423281230342 0xc05d844d0d66) (w 0x68600584b70b12 0x11340d0828b08c9 0x113400180eb0016 0xd62075c0bb0016)) (q (w 0x1994328863d034a 0x68e30b86528343 0x194a0aec30b02b9 0x15ac0ae81a786b6) (w 0x1a7424f851b086e 0x12ac33c86b30cce 0xc2c0d3415d81d6 0x146c21b856b100a))) (q (q (w 0x1acc333869d093e 0x3ac0ae86850cf2 0x11340a040eb8956 0x5ca0aec0eb0016) (w 0x1a140b9c39b050e 0x6fc1cf8073010a 0x194435686890342 0x127429086770cca)) (q (w 0xfe4125883a83ab 0x1c6401780ce83b3 0x90c0ec862d01f6 0xc642fc86170c0a) (w 0x19040b384190f8a 0xf5432a865b0cc2 0xbe21b85ab0ad6 0x225c1238245070d)))) (q (q (q (w 0x8742fc861702cf 0x10dc2b5864f0fe2 0xd5a0ecc49f0a36 0xaa401a83ed004e) (w 0xf413986b705de 0xc2425b8589089e 0x14a201ec637073e 0x15da0f1c2cf0f76)) (q (w 0xd8c1ea803d017a 0x10dc31b85ab066e 0xe9c20a868503c6 0x106419b86370612) (w 0x17342d5844d0006 0x76425b8589086e 0x49a01ec44f0016 0x190c2e58267034a))) (q (q (w 0x10dc2b5803d12de 0x113c0ec849f0a36 0x6940938616807b 0xf432485370bf2) (w 0x146c0ea802f03b2 0x57421b849f0ad6 0x2ec001844f01d6 0x13740838684805f)) (q (w 0x6640a0403d8026 0xbc38080f5007a 0xbe0c4800b089a 0x29c12481570125) (w 0x238a01ec4370ad6 0x23540e481110326 0xc1a984bf0246 0x23dc4024093805e))))) (q (q (q (q (w 0x1acc04986850332 0x1c02049c5090d3a 0x3940098585024a 0x4bc31a40938126) (w 0x1e5c33c8419073e 0x57c03982450b5a 0x32443685cb1146 0x38205dc6530406)) (q (w 0x113c05d40eb8102 0x21407f41078956 0x113c30d867881ff 0x1acc34283a70126) (w 0xc3338107024f 0x12ac04986b3005e 0xe7c06541078d3a 0x2ec10184ad10da))) (q (q (w 0x22ac32940bb8ca6 0x199c05d8685024e 0x1acc0178003089e 0xb943b8402f8126) (w 0x14dc34b87c1037e 0xbc32d866d0c92 0x6c1ee8093020e 0x244291402f8006)) (q (w 0x141c0174091885e 0x2c22681410127 0x100c1e083168177 0x1d2436f40cb8802) (w 0x41e21b856b080a 0xd43978073085d 0xfb41f5802b099e 0x41c1a68901014a)))) (q (q (q (w 0xc05d802f0a0e 0x394092860e8177 0x2ec07886110026 0x148c05886548177) (w 0x2f443f8435085e 0x1d240d181a08163 0x1a141e28172820f 0x2c403980851102)) (q (w 0x101432986b30406 0x12742b58521020e 0xbc00183d5086e 0xf143cb40b18176) (w 0x21b434280731102 0x194c359820301fe 0xbc00180b10cce 0x10c3bf40b18176))) (q (q (w 0x41e19486f281ff 0x1272092c0bb0ca5 0x4e434287810d7a 0x24c092844d0162) (w 0x1aca093c00b0176 0x49c436812f8406 0x4e43428125010a 0x2c058844d0126)) (q (w 0xbdc06581068127 0x1c03188ec8197 0x10bc2918037086a 0x214171866103ce) (w 0x1a14042812f10da 0x24c28381250196 0xde058802f0006 0x214097887f0ccd)))))) (q (q (q (q (q (w 0x2ec32980130d0a 0x4342404063806e 0x9cc19d846309aa 0xe7c14d857f0fb2) (w 0x44c30788d3071e 0x165428d819d08b2 0xbcc25b849f086a 0x141c09780f1010a)) (q (w 0x194c0318611080a 0xdc07280130d0a 0xe05d8003005e 0x2bc3f188e50945) (w 0x14b43df81f6805f 0x8c139874d0226 0xde01a849f0b76 0xcdc20c83af02c1))) (q (q (w 0x23b2031c3090c6e 0xb8c17e82a910c6 0x5ec2444093806a 0x19b417382e90966) (w 0x2c601a84370b9a 0x12dc2cf80af052d 0x199c13486790d22 0x262205dc0030d3a)) (q (w 0x2ee00180bb0896 0x914123822304f5 0x32432986170466 0x1a444bd863b0002) (w 0x127c28d84370ad6 0x2552065c49d0a42 0x7340c282450102 0x69c30b82c10466)))) (q (q (q (w 0x125406481430ca6 0x199c06582bd0002 0x15ac241844b0d66 0x148424f851b086e) (w 0x12ac34e8003093a 0x6c06540bb8176 0x16ac2e680630cf2 0x1a9c35986af086e)) (q (w 0x2ec00186670906 0x163c1a340638d3a 0x1f41b08519005e 0x131412282470226) (w 0x60c21a87df0992 0x80c30b8897022a 0x432980c9034a 0x15bc2af85bb0baa))) (q (q (w 0x1aac24e8441093e 0x18c33386a70d66 0x37a017c69d0006 0x6a411285230af6) (w 0x146408485dd09be 0x12dc28f8245048e 0xba031c49f0baa 0x112c07c402f8a0e)) (q (w 0x14ea065c0030177 0x9140078203041a 0x12ba083c667048e 0x15f2084c2c7092e) (w 0x246c41d83650526 0x91408387410bca 0x220c33384370bc2 0x1a9c35584410f9a))))) (q (q (q (q (w 0x41e357849f0b76 0x82410681870a75 0x41c3b886010c2e 0x220c3e6800f0212) (w 0x23f406586ab0882 0x16ec2e186a70d5e 0x127c25a856b0b9a 0xbc3598003086e)) (q (w 0xc240568336805f 0x32e042886c815b 0x101c2ae88110891 0x194a083c3530c72) (w 0x9fc3a780850002 0x29421481070d0a 0x1acc053863f071a 0xc017897b0cce))) (q (q (w 0x85406d8064820f 0xacc18e827081b7 0x18a407e80db0cf2 0xd441548685075a) (w 0xfac1f686390676 0x18fc483869d080a 0x12dc2ca81070d4e 0xf5433380a70d66)) (q (w 0x294017800312f6 0x62c0c3819e81b7 0x254411540fd8f82 0x41e291849d00ee) (w 0x4263ad88690275 0x7e2086c1fb0df9 0x4264348109035e 0x9e410681190e99)))) (q (q (q (w 0x6bc3fd41199236 0x49e17188ec824b 0x4e628380010d39 0x1dcc0a7833b07a5) (w 0x16ec25b859f006a 0x1c2c1a44141893e 0x1f3c3d2886306be 0x19e40a086ab0f3a)) (q (w 0x167c34887e3000a 0x1a9c2918073096e 0x1a443f1803706f6 0x1abc353852300e6) (w 0x36c33386b30272 0x107a01bc003005e 0x111408c824512ae 0x16e42ee85490242))) (q (q (w 0x1f3428b850f0226 0x1a4433c88f90e9a 0xd5a08cc1dd0d4e 0x1d2430085ef0286) (w 0x183c08081190096 0x1fc187805b0d3a 0x1abc01b86850f36 0x1401a802f0272)) (q (w 0x15ac33386910fc6 0x167c28f84370bc2 0x148424f85bb096e 0x1a9c2918073093a) (w 0xde06d86b30006 0x1a407e80bf0d39 0x12e34887e30cf2 0x15c019801104e1))))))) (q (q (q (q (q (q (w 0x3ec025831b00aa 0x16c314860f059a 0x1e40c186850c7e 0x324182803d00fa) (w 0x147c03980370ca6 0x148c01a80050ad6 0x1a443f18437096e 0x199c06d802f0d66)) (q (w 0xce1a987728023 0xd435981090719 0x4ec0fb403781be 0x1d343148113024a) (w 0xcc34288f900f6 0x1cc353849f0b76 0xdc00d86af006a 0x148c28f807301be))) (q (q (w 0xbc00186b3096e 0x18ca019c01101b6 0xaec3674037873e 0x6d43cb87830892) (w 0x18fc342862906a6 0x194c01e808500f2 0xcc29180730cce 0x4406d802f0006)) (q (w 0xcdc1f8882c8023 0xce0868770805f 0x1cc01182cd05e9 0x25ec2f880dd006a) (w 0x1b3c3ba82708047 0x1d0c04183a28097 0x147c2fd82790436 0x12dc2cf85950b12)))) (q (q (q (w 0x1c0400987b280ab 0x52404180e280af 0x6a41ff85a30a16 0x1a5433a88bd067e) (w 0xb2402a849100ae 0x147c2cf85d50e4e 0x3a425b849f0e46 0x8d432d800307b2)) (q (w 0x44009868501ea 0x4407a84eb0546 0xd8c06c812c80af 0x1d0c10d85fb03e2) (w 0x1a3c33b82790e46 0x165428f86850d4a 0x16e00984b70b3e 0x1a42034c0030d4d))) (q (q (w 0x4c342806900aa 0x4402b897b00b6 0x10f202dc6790006 0x39423883251072) (w 0xc94307407b8026 0x39403d831d051e 0xfc415480f10026 0x4c34287230e4e)) (q (w 0x25ec34884b70b3e 0x15c008800300b6 0x1ec41d587a080af 0xf8c10a80d90076) (w 0x70a02dc0130d0a 0xf8419e82ab0b52 0x167c21b85e1058a 0x15e42ec85b7096e))))) (q (q (q (q (w 0x16a41eb880880f7 0x16dc03d852900b6 0x12dc2cf85950b12 0x1ee009868504f2) (w 0x107c157852900b5 0x16e009868504f2 0x1ee02d807b0889 0x4205fc4971295)) (q (w 0xeac13040d987ba 0xe2a06dc0130d0a 0x37613c821507b6 0x2bc06e800d0f8d) (w 0x1a1407280d501ae 0x36430880ed01e2 0x4c25b859500d2 0x162403d400d8022))) (q (q (w 0x23e43e684b70b3e 0x1a1435784690cf2 0x141c24f85bb0026 0x36403486b3001a) (w 0x36001801100ae 0x39430780090c51 0x36430880ed01e2 0x26348800d0022)) (q (w 0x13c2006c0bf0af9 0xe2c0dc84c10606 0x17340098685110a 0x165428f84370bc2) (w 0x85202bc0db096e 0x1a9c33c8611103e 0x1a1400180a501ae 0x1a600480110026)))) (q (q (q (w 0x15c15c807300b1 0x11a441787cd0d56 0x23e428384050d5e 0x1acc35386790c22) (w 0x127c2dd80090d0a 0x1a400180110026 0x14b4183405781b2 0xe7c1c782ff0846)) (q (w 0x1f343a6843f02a6 0x1a9c33c88f911fa 0x184428386af0d66 0x2434280e500ae) (w 0x16542c484370bc2 0x4c24f85bb096e 0x15e06c80030022 0xc941c783cd0c51))) (q (q (w 0x18fc02b85df0c1e 0xc00980e501b2 0x4407680e901e2 0x4628180098012) (w 0x3f202bc44d0e1d 0xff202cc7e3000a 0x99a034c5a70686 0x164291407b8316)) (q (w 0x199c348865312f6 0x441b886af0cf2 0x2fe411865480b3 0x3aa03dc1ff00f5) (w 0x5bc05440d58076 0xe9417640a9814a 0x9cc0a740d98d0a 0x1cc01a839f0736)))))) (q (q (q (q (q (w 0x18ec3f186370b76 0x19e435786a7093e 0x18ec105863681b7 0xfd43578309096e) (w 0x37634286790c1a 0x4402c866701b6 0x21bc39687ea80b3 0x147c37182ea81b7)) (q (w 0x12dc31d863710c6 0x16fc39483f50076 0x2bc3e786af0612 0x19e433381dd06f6) (w 0x4402c866701ba 0x1aba02cc69d0d22 0x1f8c002865301fa 0x2be33386790c76))) (q (q (w 0x1cc4b080fd0a9d 0x6fc040839f0b12 0x191c3468571096e 0x199c05785250cd6) (w 0x16634e80590022 0x102419b874904a9 0x43c4a340af87e2 0x24091847d09fa)) (q (w 0x38e11b85c081bb 0x63c075c0350dd5 0x38c09187450356 0x37602c801101ba) (w 0x162c1cb85390bf9 0xc2439082ef073e 0x1d1c015832e81c7 0x11dc05780e3006a)))) (q (q (q (w 0x48c2328273031e 0x164004847b089a 0x15e06e805701ba 0x89400b818b0a85) (w 0x1abc36f8245048e 0x199c22784e90906 0x175421b856b0022 0x5e004834d093e)) (q (w 0x1aac15682cf090d 0xe841d282270aee 0x1abc31b86df066e 0x10dc2d5856b07aa) (w 0x5c342834d014e 0x16402b84b50b86 0x5e33c80110cce 0xc5a02bc0af0d5d))) (q (q (w 0x29e135826d078e 0xd4c28180570f55 0x5a202bc009014e 0x111c3e987d50586) (w 0x133c2e080ea814f 0x25cc3f481910e8e 0x251449581af0222 0x1d12057c47d09fa)) (q (w 0x2428180af0516 0x2be02c801700ae 0x1abc18485f3066d 0x24bc485892a81bb) (w 0x1d1c0bf8165016a 0x105c06e80350056 0x23205ac12307e2 0x133c495872f0432))))) (q (q (q (q (w 0x1d1413980b50f56 0x11ec136826b0e1e 0x240538503015e 0x19e402c801700ae) (w 0x15e3d38290802f 0xec37488730a2d 0xec403a80e10a46 0xed432f8453101a)) (q (w 0x112c04c86151312 0x2fc2b8839f0a9a 0x127c2ea84b70a3e 0x16242ca85c301b2) (w 0x12dc25a83630b56 0x2fc2a68571086e 0x1d6004865d0cc2 0x32053c2170b91))) (q (q (w 0xed434f883b08ea 0x26430f8989040e 0xe7c1b1818b030e 0x1a8416881cb066e) (w 0x16ac2b5844b09d2 0x18da006c4370b9a 0x1cc35783090d02 0x2be25b8589085e)) (q (w 0x10dc2d583370d5d 0x1b8c04883b0816b 0x1aac220880d0c52 0x1abc31b839f0132) (w 0x2bc01d8989016a 0x3425a85c30896 0x16400b801100ea 0x215c02b400d8012)))) (q (q (q (w 0xd0c21780df0106 0x178a041c4b70a3e 0x4ac02b80bd0602 0x12dc2ca8279104a) (w 0xc2420885e280af 0x9e421b85ab00ae 0x2094041803b0a2e 0x1a9c25b859504f2)) (q (w 0x4403a800d0d0a 0x19e400b805907aa 0xcdc1f887aa801b 0x3428186af06a6) (w 0x2421b85ab00b2 0x1fc27687a680af 0x1a9c13c80650a52 0x1abc1848637066e))) (q (q (w 0x16ac2c480570d0a 0x5c1ea8437096e 0x2402c800d0a06 0x18a006c69d0cf2) (w 0x37a00bc45108d6 0x147c06a80fd10ae 0xd8c0344057896e 0x18dc19b80fd00ae)) (q (w 0x35401e84370b56 0x194a02bc4b70a3e 0x15c3574069801a 0x1a402bc3d50cce) (w 0x1a633c80590022 0x15e33c80570ca5 0x18a203ac1290235 0x1d40f4407f8796)))))))) (q (q (q (q (q (q (q (w 0x1d60d2892d0156 0x1d742b84083800e 0x12e2048c3e5085e 0x1d8204cc2f7077a) (w 0xdd403081c708d6 0x16ec11784c9098a 0x1274290849f0baa 0x45435940af80e6)) (q (w 0x71c057851100fe 0x11040ad84c512a2 0x16ec31281a50946 0x1e4040849f0baa) (w 0x56c02940798a46 0x1431284a300fa 0x1b3c0eb804a80a7 0xac2025c2710506))) (q (q (w 0xe84184833704f2 0xbe0178685074a 0x1a1203fc0130d09 0xb3402540af87be) (w 0x2f602980de816b 0xb4c3d3849b0961 0x23b4151829912aa 0xd400388f510ae)) (q (w 0x2140e780a50156 0x1a14171856908de 0x131c23388748157 0xe5c139833b08aa) (w 0x157c0f480730736 0x2fe24f85bb093a 0x20428889530179 0x1d04436815f048a)))) (q (q (q (w 0x20624e85390b96 0x78408b89530a45 0xf2c12380bf0a22 0x97431480ab0c02) (w 0x2040fd820103fa 0x1a9c357806900f6 0x14e42af85210d3a 0x10dc24e856b0b9a)) (q (w 0x199c0d280090906 0x206004850507ba 0x17c44bd80530a45 0x22029c49d0a72) (w 0xad405a40ab8a0a 0x1a14039860f0c52 0xd429181070db2 0x17c44bd8691060a))) (q (q (w 0x14e404081dd0d5e 0x2d6333801b093a 0x1abc33c802f0c6d 0x16ac241869d0d4e) (w 0xf5425b8589086e 0x2ac04080b500b2 0x140c004850507ba 0x214032402f8012)) (q (w 0x1d2c49e40658d4e 0x10dc2b586290402 0x1dc40b387408103 0x2d60d2849d0abe) (w 0x442005c00b005d 0x2840e98757026a 0x2fe034865a817b 0x2fa06cc81703d1))))) (q (q (q (q (w 0x120c02940dd89ba 0x1a740e586ae80a7 0x19e405a852104ba 0x120c3338437093a) (w 0x199c00d805281c3 0x113c27480e080a7 0x140c017800b00a6 0x2c28283dd0016)) (q (w 0x2c1b5802e8017 0xaa40a2876e8017 0x1c37b819f00ea 0x11bc2b481cf006a) (w 0x12742af8539010a 0x1e34284b50b86 0x6c0ee80570d39 0x1a9c4bd8078805f))) (q (q (w 0x1aac357807b000e 0xbc00584370ad6 0xf7401780590cce 0x20c2b440078156) (w 0xbe0e7808508de 0x160404c80ef0c29 0x14e4003844d017e 0x14e32d800b093a)) (q (w 0x188c02184130bfd 0x160404c839f10e2 0x196202bc7f705ee 0x1a1404284210036) (w 0x374171882900a6 0x2c227844d0cb6 0x2428280070012 0x1d6034869c80a7)))) (q (q (q (w 0x1d402b802f0d09 0x10dc2d5844d03ba 0x2c24e855f0a72 0xc22780b50402) (w 0xc282800700a6 0x1a017c3dd000e 0xe01785050006 0x1e14487ed063d)) (q (w 0xde2017c3cb05ed 0x138420383cf06a2 0xc6c016405381fe 0x8c083826f0c1e) (w 0xc0ee81b512f6 0x1abc24e85390892 0x8e00586670102 0x8c342801b0609))) (q (q (w 0x8e24e853903ba 0xf540da80650d09 0x77401180590cf2 0x2e00584490006) (w 0x63418a81630c01 0x7f402983a50c1e 0x21406583050122 0x204017863f0d0a)) (q (w 0xc0ee8069007a 0x113c28484e90cce 0x127429c85cd0016 0x1abc21b856b00f6) (w 0x14d2001c3dd0d3a 0x2e33c860f0f9e 0xe00880ab0005 0x8a439340238ca6)))))) (q (q (q (q (q (w 0x127c2ea84b70b3e 0xb61a084b50b86 0x5a017c4410d55 0x524049803304e6) (w 0x14e42f8869112f6 0x5e24f85bb093a 0xcc03b813100c5 0x127c2dd897b002e)) (q (w 0x1abc35386ab005e 0x8c33384e90036 0x1faa00bc00902da 0x17dc31f402f913e) (w 0x1ac0254033919e 0xfc406780d1020a 0xa400f82b70b7e 0x133427f401f8552))) (q (q (w 0xf2c0fb839708fe 0xf62d282190112 0xb6c01e810500dd 0xbe444a85cf0672) (w 0xc54019801f0d76 0x1a7435786910c1e 0x60c449886f0cce 0x112400d87d5005e)) (q (w 0x8c004801702da 0xdfc0798126802f 0x148c1f18863000a 0x1a144bd86910be2) (w 0x127429c84370b56 0x1a7435784b70b3e 0x6c00b86f70552 0x20540114017808a)))) (q (q (q (w 0xf3c051401f802e 0x864036804d009e 0x2344b9819b0636 0x1d1c0bf814d0502) (w 0x113444880a704c6 0x8c00f80450246 0xe6200fc009002e 0x25c05480d10e92)) (q (w 0x22542658699012a 0x21bc449836711b6 0x86449581af0222 0x53413b801d011a) (w 0xac03980410286 0x199c131874702fe 0x8c091801b037a 0x114004801f002e))) (q (q (w 0x5c00988d6802f 0xb415f84ea803b 0x10c22086f70552 0x1fc009870107b2) (w 0x4441c1889e803f 0x10c3b2801f0faa 0x124c00484490e02 0x5c32984dd003a)) (q (w 0x34c329401d8006 0x141400b801d0006 0x3400bc0110012 0x53a006c0ab0046) (w 0xf6413c801d807e 0x136c2de849100fe 0x1ec200fc00d002e 0x119c03988770df6))))) (q (q (q (q (w 0x44c22881f703e6 0x7c24982590882 0x124413c86710432 0x1fc1ec84db0b7a) (w 0x343298009002e 0x1f5406d401f8006 0x136c2de801d0892 0xf6403f849104f2)) (q (w 0x340018653002e 0x242828009003e 0x242828700803b 0x16d4481401f801a) (w 0x22bc1c181950222 0x5c09189451256 0x86400f801d0026 0xc00686530ce2))) (q (q (w 0x4400485050012 0xa004c2210007 0x2384001400d868a 0x5e0a880028023) (w 0x148c26189510bad 0xfb41f380a50676 0xfc41b187130552 0x1a9c31b83370882)) (q (w 0x10dc2d586530cf2 0xa00ec49f0baa 0x6c4001401f836e 0xae12880028047) (w 0xa016c0b90005 0x2cc001402f816e 0xf611d80028067 0xa020c23f0005)))) (q (q (q (w 0x904001404b847a 0x13e0d98002809b 0xa029c14b0005 0x1d54001405784a6) (w 0x18e39a800280b3 0xa032c7370005 0x1fd400140698fba 0x1b63fc800280d7)) (q (w 0xa037c009028d 0x171c00140759152 0x1ee45c800280f3 0xa040c9190005) (w 0x1edc00140839242 0x2462b38002811b 0xa04ac6f90005 0x1d4c00140979166))) (q (q (w 0x28e004824e8133 0xa053c95f0005 0x207400140a98aaa 0x2ce06080028157) (w 0xa05ac7930005 0x217c00140b78d82 0x2fe42980028173 0xa060c6e50005)) (q (w 0x1d4400140cb8f46 0x3463188002819f 0xa069c1c50005 0x6b400140db8376) (w 0x386303800281bb 0xa071c8310005 0x4fc00140eb89f6 0x3be42d800281db))))))) (q (q (q (q (q (q (w 0xa033c0670005 0x123c00140f18596 0x3ee12b800281e7 0xa07ec4a10005) (w 0x2404d4003813a 0x26e3b581108013 0x27632788070c05 0x3fe0ac815b0c01)) (q (w 0x17c03087790991 0x3fc037405f80fa 0x3bc03d809a80c3 0x1aac030801c80df) (w 0x37c00284e90d3a 0x148c02f849d0a72 0x127c2ea801f014a 0x142400b801b0d5e))) (q (q (w 0x5da00ec3dd0022 0x17ac3d5405f806a 0x1f6c3ff835309ce 0x44414f81de80c3) (w 0x9c402b80c30d6a 0x22c39f836d104e 0x10441586390f0a 0x184196802d06a6)) (q (w 0x7400884490fb6 0x17c0f4401d802e 0x157c29c808508de 0x90c0c1826480bf) (w 0x18402f865280c3 0x17e020804d033a 0x17c05285690ca5 0x14e421b856b0d0a)))) (q (q (q (w 0x7600b801d093a 0x7202fc2030869 0x83c01b401d87ba 0x17403980870736) (w 0x9cc05880df085e 0x1f34089800f0cfa 0x1afc33a8883105e 0x1a6c349866d0d2a)) (q (w 0x14e42de85c5120e 0x1abc0ee849d09b6 0x3c02780d0801f 0x3e008801d0036) (w 0x6e10b811d01b5 0x9940c680990c1d 0x1abc020824302d6 0x10dc2b5801b0102))) (q (q (w 0x3c0688017005a 0x5c060400f803a 0x3c2c285090036 0x198c33b400f803a) (w 0xe1439883a70d4a 0x90c2ce401d8d0a 0xb400f4037914e 0x1674069401f802e)) (q (w 0x17601e804d0486 0x7415080bd0c39 0x103425e80c3075a 0xb5c1bb8271082e) (w 0x1a41f6833b06a2 0x20d40128685011e 0x1a8c09b86b3001a 0x5e4453807502fa))))) (q (q (q (q (w 0x17401180cd0222 0x3c400b8011003e 0x1443804011801e 0x3c00886710b0a) (w 0x44281800e8023 0x5e4434869c8023 0x7628180170d66 0x65c04087e10095)) (q (w 0xf7400e81830326 0x3e0168011001e 0x1a32008c2430081 0x159400ec66b0cf6) (w 0x2200fc44b0682 0xa4c22b404b90c6 0xfcc29183b903c2 0x18dc19b86e1015a))) (q (q (w 0x16ac34886a70cf2 0x136c2de84b70b12 0x15bc0678201086e 0xdec07c843f093a) (w 0x3432984e90d5e 0x3f2028c509001e 0x194c02886850e06 0x218c285842a80a3)) (q (w 0x1f3c31b80d5066e 0x127429c86ab0cf2 0x1abc34884370b56 0x3c00680510ca6) (w 0x33a028c69d01ea 0x1acc24e82030ade 0x17602885030ca6 0x55402e87ef0e01)))) (q (q (q (w 0x80c059405d80a2 0x1acc24e856f002e 0x14428180618ca6 0x1f3c220804a80eb) (w 0x136c2e286a70d56 0x140c02d869a8097 0x16242cf842d01ae 0xabc25b857f042a)) (q (w 0x13ac24885b304f2 0x1fc329849307b2 0x14402e800d00ea 0x40334051801e) (w 0x2d402485088003 0x12602881550176 0x14434e80170001 0xe6c422839c8003))) (q (q (w 0x176134805080b7 0x2401d827d0b41 0x19b402a807f10c6 0x1a5434d86751276) (w 0x171402e86930d0e 0x3c024800109b6 0x17b43af80aa8003 0x1124000804f011a)) (q (w 0x1aaa000c0510092 0x24a01dc44b01f2 0x96421782730292 0x36c0fa811300e6) (w 0x29c08880810426 0x11e00d80470086 0x126409881c10145 0x12c403b860101ee)))))) (q (q (q (q (q (w 0x1734307818d062a 0x110426d85bd086e 0x9dc0264047808e 0x10c0538081002e) (w 0x11c34840498036 0xee353803b0d5e 0x1c02023c043014d 0xea024c0130092)) (q (w 0x14400080490a06 0x84c06d403b801e 0x6c02981750222 0xee01d869c8093) (w 0xc24239827d0095 0x1a9c35586910cf2 0x3e401d800f0d5e 0xbc400440538896))) (q (q (w 0x14a004c2af0882 0x16ba000c0010a06 0x124413c8341055e 0x1fc24983d909d6) (w 0x16242e2800880a7 0x19b425b886309b6 0x1a4c34386951276 0x3e401d80530002)) (q (w 0x144001800f0896 0x21ec08588ac8003 0x941f6840504b6 0xe02680ef00de) (w 0x68a004c75f09a5 0x10dc2b586b30022 0xd4428400f802e 0x5c00780a510ca)))) (q (q (q (w 0x4f409b8178801f 0x1460aa88a68077 0xf2029c3310a45 0x17c32940098012) (w 0x1acc05f8085033a 0x156007865300fe 0x3c02ec0330c21 0xbc308405580aa)) (q (w 0x21447c884c80bf 0x1b4283805f003e 0x4c00084db0b7a 0x34007865300fe) (w 0x5c0018040801b 0x4bc3ef40038002 0x12742af8355033a 0x194c03f80130006))) (q (q (w 0x3402a8449001e 0x67401380d88007 0x214388803506aa 0x1844017849d0abe) (w 0x11240068003014a 0x4c03f865300aa 0xe0008505001e 0x3ec05a844b0ecd)) (q (w 0x142006c1550006 0x25430882430b3a 0xc2b2844b0066 0x132006c00d02aa) (w 0x114037400f802e 0x32c04f401f802e 0x7dc146811d053e 0x18a404483c5109e))))) (q (q (q (q (w 0x90c3b881fb041e 0x31c00b86b30082 0x9e00180010026 0x2d4407802500dd) (w 0xc00f8027002e 0xe4186841c804f 0x18a40448368805f 0x443b84039841e)) (q (w 0x2d435980130072 0x6540c880808023 0xbc30780990073 0x44026819d0cd2) (w 0x5c05a849f0baa 0x1abc006801f004e 0x141c00085050006 0x1429140118002))) (q (q (w 0x1625b851f01be 0x4400b80370079 0x9cc3a686a6803f 0x19c357802910c2) (w 0xcc00840278226 0x7e00f80e90c7e 0x5c00880270a89 0x19e2013c4db0b7a)) (q (w 0xb41b4801d0096 0x294291800500e6 0x9c00884db0b7a 0x1f3c3934005801a) (w 0x1fc02f801d0cd2 0x67401380050026 0x167c2de85d5003e 0x29425b84db093e)))) (q (q (q (w 0x22002c00d0022 0xc002804f0bda 0x141c00b800d0892 0x600085050002) (w 0x67424e89430139 0x44c3598243001e 0x1040b581790132 0x60c0644003802e)) (q (w 0x8c001811110d6 0x5c03686b3001e 0x1e5410840038002 0x15140ca813308e2) (w 0x47c43588b50076 0x4c30880570222 0x8c020800301ca 0x4007801700da))) (q (q (w 0x186431385908007 0xb5c15384670c26 0x1a14047833b0e7e 0x20d41f783ed0a1a) (w 0x19cc30b40059136 0x191c1fd86488013 0x14004864d0c86 0x44c3f78059004a)) (q (w 0x5e429f86110c7e 0xd4359817100ae 0x90c08880cd033a 0x104077804d00de) (w 0x1b42838017094e 0xbf2001c0010006 0x38c04885450f3e 0x843784005816e))))))))) (q (q (q (q (q (w 0xa004c8a702d6 0xeda001c06100ba 0x36132856b0b36 0xb6444680c50879) (w 0x176c01280650a12 0x5ac08887c90266 0x1e1c0c180410486 0x3b42a281790072)) (q (w 0x2404226807902aa 0x8400080030246 0x2404091844d00f2 0x3b2007c0010006) (w 0xc007804f002e 0x25c495400f8002 0x5c0bc80dd0326 0x4001800f0246))) (q (q (w 0x14cc2c0808a8007 0x17d42a680e6801f 0x19e412d85d1007e 0x12008c003119e) (w 0x1603680170012 0x113400780530d09 0x294000802d000a 0x1e7c02d400580da)) (q (w 0x1cc06f803500f2 0x29425b85230a3e 0x1cf405789608013 0x29425a85230012) (w 0x2628288cf01f2 0x12dc2cf88cf076d 0xcc00480a50a0a 0xc0368005005a)))) (q (q (q (w 0x11c021809a800b 0x1b401980308013 0xb82002c003000a 0x13fc3ca88270d16) (w 0xb7c23e88b50996 0x15c06584a511b6 0xcd400c80250082 0x1340228505007e)) (q (w 0x1fda007c00100de 0x7441ca8271099e 0x9c2009c8270002 0x4c22e82870dba) (w 0x4e000868b05c2 0x18642ba824d0751 0x13f420680a10fb2 0xa2c3eb801507a2))) (q (q (w 0x143419d826b0ca6 0x1a140ce890b00d2 0x44c009808f0022 0x21ec085817102f2) (w 0xcd4007810304b6 0x11401f80250032 0x13407980030a0a 0x400b806f0082)) (q (w 0x8404d400f800a 0x4e02b80a88023 0x1a72003c021000d 0x13e403886190836) (w 0x1174474879109ee 0x38443082ff0b9e 0x151401680290ef6 0x42c0098103000e))))) (q (q (q (w 0xc28280090022 0x3c0528001000a 0xb40054007802e 0x229c05281910b82) (w 0x3cc00185050022 0x1c00b800f0002 0xc28283dd000a 0x1c00b80ee800f)) (q (w 0x117417e800c8013 0x3840c081830486 0xa401088fb00c6 0x42828017005a) (w 0x24052802300d6 0x140798003000e 0xac0ed40098002 0x138c00486110ce2))) (q (q (w 0x1428280070046 0x1600185030006 0x2fc05c808310f5 0x1134075870e800f) (w 0x2d400d8179000e 0x36c109813b0092 0x1400080030246 0x36c109813b0042)) (q (w 0x400281230006 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h32 h55 h59 h61 h62 h67 h73 h79 h95 h96 h97 h126 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3980 u62 62) u79 79) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u87 := (R (R (R Z4033 u23 23) u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u5 := (R u69 Z194 69)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s2456401 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R u32 Z1400 32),Z2356,Z3896⟩,⟨(R u15 Z529 15),(R Z1769 u33 33),(R Z2699 u114 114),Z4120⟩,⟨Z821,Z2013,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z821⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z2179,Z3651,(R (R (R u87 Z1181 87) u95 95) u119 119)⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),Z1447,(R u63 (R u15 Z2398 15) 63),Z3935⟩,⟨Z616,(R u98 Z1836 98),Z2782,Z4154⟩,⟨Z952,Z2044,Z3339,Z952⟩,⟨Z1242,Z2224,Z3741,Z1242⟩⟩,⟨⟨(R u69 Z330 69),(R (R Z1499 u95 95) u125 125),Z2499,Z4034⟩,⟨Z707,(R u69 Z1894 69),Z2920,Z707⟩,⟨(R u82 Z1011 82),Z2076,Z3493,(R u82 Z1011 82)⟩,⟨(R u18 Z1299 18),Z2254,Z3800,(R u18 Z1299 18)⟩⟩,⟨⟨(R u1 Z421 1),(R u32 Z1623 32),(R (R Z2642 u119 119) u123 123),Z4061⟩,⟨(R (R u15 Z749 15) u31 31),Z1955,Z2994,(R (R u15 Z749 15) u31 31)⟩,⟨(R u18 Z1089 18),(R u34 Z2125 34),Z3589,(R u18 Z1089 18)⟩,⟨Z1349,(R Z2300 u61 61),Z3858,Z1349⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u32 Z1407 32),Z2364,Z3908⟩,⟨Z548,Z1789,(R (R Z2726 u55 55) u61 61),Z4127⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2019,(R u128 (R (R Z3316 u96 96) u126 126) 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u32 Z1199 32),(R Z2195 u59 59),Z3686,(R u32 Z1199 32)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z1464,Z2435,(R (R Z3939 u62 62) u126 126)⟩,⟨(R u15 Z622 15),Z1852,(R (R Z2805 u114 114) u126 126),Z4160⟩,⟨(R u18 Z972 18),Z2051,Z3424,(R u18 Z972 18)⟩,⟨Z1254,Z2230,Z3756,Z1254⟩⟩,⟨⟨Z363,(R u32 Z1503 32),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4041⟩,⟨Z718,(R u34 Z1910 34),(R (R Z2938 u59 59) u61 61),Z718⟩,⟨(R (R (R Z1046 u5 5) u17 17) u23 23),(R Z2088 u33 33),Z3500,(R (R (R Z1046 u5 5) u17 17) u23 23)⟩,⟨(R u82 Z1316 82),Z2258,Z3817,(R u82 Z1316 82)⟩⟩,⟨⟨Z497,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2652,Z4103⟩,⟨(R u32 (R u15 Z780 15) 32),Z1971,Z3071,(R u32 (R u15 Z780 15) 32)⟩,⟨(R u82 Z1109 82),(R u98 Z2145 98),Z3613,(R u82 Z1109 82)⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z2324 u111 111),Z3864,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z185,Z1423,(R Z2378 u126 126),Z3918⟩,⟨Z588,(R u34 Z1800 34),(R Z2749 u119 119),(R (R Z4132 u62 62) u126 126)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2028,Z3321,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u87 Z1211 87),Z2205,Z3716,(R u87 Z1211 87)⟩⟩,⟨⟨(R u69 Z277 69),(R (R Z1471 u31 31) u61 61),(R Z2458 u64 64),Z3951⟩,⟨(R Z643 u5 5),(R (R Z1877 u5 5) u33 33),(R (R Z2883 u55 55) u64 64),(R (R Z4166 u62 62) u126 126)⟩,⟨(R u18 Z985 18),Z2055,Z3462,(R u18 Z985 18)⟩,⟨Z1268,Z2236,Z3764,Z1268⟩⟩,⟨⟨Z400,Z1532,(R (R Z2615 u55 55) u59 59),Z4048⟩,⟨Z722,(R u98 Z1932 98),(R (R Z2959 u123 123) u125 125),Z722⟩,⟨(R u87 (R u69 Z1063 69) 87),Z2096,Z3546,(R u87 (R u69 Z1063 69) 87)⟩,⟨(R u82 Z1325 82),Z2267,Z3830,(R u82 Z1325 82)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2664,Z4109⟩,⟨(R u32 (R u15 Z785 15) 32),(R Z1984 u55 55),(R (R Z3093 u59 59) u64 64),(R u32 (R u15 Z785 15) 32)⟩,⟨(R u82 Z1120 82),(R u98 Z2154 98),Z3620,(R u82 Z1120 82)⟩,⟨(R Z1388 u95 95),Z2329,Z3880,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1430,(R u63 Z2390 63),Z3929⟩,⟨Z612,(R u98 Z1826 98),Z2757,Z4138⟩,⟨(R (R Z938 u17 17) u23 23),Z2040,Z3328,(R (R Z938 u17 17) u23 23)⟩,⟨(R u87 Z1218 87),(R Z2220 u123 123),Z3726,(R u87 Z1218 87)⟩⟩,⟨⟨(R u15 Z309 15),(R Z1494 u95 95),(R u128 Z2475 128),Z3957⟩,⟨(R u69 Z664 69),Z1886,Z2904,(R u69 Z664 69)⟩,⟨(R u82 Z1000 82),Z2063,Z3467,(R u82 Z1000 82)⟩,⟨(R (R Z1286 u73 73) u81 81),Z2247,Z3774,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨Z405,(R (R Z1550 u96 96) u126 126),Z2623,Z4055⟩,⟨(R u15 Z729 15),(R u98 Z1943 98),Z2965,(R u15 Z729 15)⟩,⟨(R u18 Z1077 18),(R (R Z2115 u73 73) u97 97),Z3574,(R u18 Z1077 18)⟩,⟨(R u82 Z1332 82),Z2285,Z3847,(R u82 Z1332 82)⟩⟩,⟨⟨(R u15 Z518 15),Z1763,Z2679,(R (R Z4113 u62 62) u126 126)⟩,⟨(R u32 Z796 32),(R (R Z2008 u111 111) u119 119),(R u128 Z3110 128),(R u32 Z796 32)⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),Z2166,Z3637,(R (R (R u87 Z1177 87) u95 95) u119 119)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2342,Z3884,(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u32 Z1401 32),Z2357,Z3901⟩,⟨(R u15 Z530 15),Z1777,Z2700,Z4122⟩,⟨(R (R Z827 u79 79) u96 96),Z2014,(R u128 (R u127 Z3295 127) 128),(R (R Z827 u79 79) u96 96)⟩,⟨Z1182,Z2185,Z3661,Z1182⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),Z1452,(R u63 Z2399 63),Z3936⟩,⟨Z617,(R u98 Z1837 98),Z2783,Z4155⟩,⟨(R u87 Z961 87),Z2045,Z3341,(R u87 Z961 87)⟩,⟨Z1247,Z2226,Z3742,Z1247⟩⟩,⟨⟨(R u87 Z336 87),Z1500,(R (R (R Z2511 u17 17) u33 33) u50 50),Z4038⟩,⟨Z713,(R u69 Z1898 69),(R (R Z2933 u59 59) u61 61),Z713⟩,⟨Z1023,Z2077,Z3495,Z1023⟩,⟨(R u18 Z1303 18),Z2255,Z3803,(R u18 Z1303 18)⟩⟩,⟨⟨(R u1 Z423 1),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2645 u119 119) u123 123),Z4062⟩,⟨(R (R u15 Z750 15) u31 31),Z1958,Z2995,(R (R u15 Z750 15) u31 31)⟩,⟨(R u18 Z1094 18),(R u34 Z2128 34),Z3591,(R u18 Z1094 18)⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2302 u61 61),Z3860,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1411 32),Z2368,Z3909⟩,⟨(R (R (R Z559 u67 67) u73 73) u79 79),(R (R Z1794 u67 67) u97 97),Z2745,Z4128⟩,⟨(R u82 Z906 82),Z2020,Z3317,(R u82 Z906 82)⟩,⟨(R u32 Z1200 32),(R Z2196 u59 59),Z3688,(R u32 Z1200 32)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R Z1468 u31 31),Z2446,Z3944⟩,⟨(R u15 Z630 15),Z1854,Z2859,(R (R Z4161 u62 62) u126 126)⟩,⟨(R u18 Z981 18),Z2052,Z3437,(R u18 Z981 18)⟩,⟨(R Z1260 u17 17),Z2231,Z3758,(R Z1260 u17 17)⟩⟩,⟨⟨Z392,(R u32 Z1512 32),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4044⟩,⟨Z719,(R u34 Z1916 34),Z2947,Z719⟩,⟨(R u87 Z1051 87),(R Z2089 u33 33),Z3505,(R u87 Z1051 87)⟩,⟨(R u82 Z1319 82),Z2259,Z3823,(R u82 Z1319 82)⟩⟩,⟨⟨Z498,(R u98 Z1735 98),Z2654,Z4104⟩,⟨(R u15 Z781 15),(R Z1979 u55 55),Z3085,(R u15 Z781 15)⟩,⟨(R u82 Z1113 82),(R u98 Z2148 98),Z3614,(R u82 Z1113 82)⟩,⟨Z1370,(R (R Z2325 u111 111) u125 125),Z3866,Z1370⟩⟩⟩,⟨⟨⟨Z187,Z1424,(R Z2379 u126 126),Z3923⟩,⟨Z590,(R u34 Z1801 34),(R (R Z2750 u119 119) u125 125),Z4135⟩,⟨Z917,Z2029,Z3324,Z917⟩,⟨(R u87 Z1212 87),Z2211,Z3719,(R u87 Z1212 87)⟩⟩,⟨⟨Z288,(R (R Z1473 u31 31) u61 61),(R Z2459 u64 64),Z3952⟩,⟨(R u69 Z652 69),Z1880,(R (R Z2884 u55 55) u64 64),(R (R Z4167 u62 62) u126 126)⟩,⟨(R u82 Z997 82),Z2060,Z3463,(R u82 Z997 82)⟩,⟨Z1274,Z2240,Z3765,Z1274⟩⟩,⟨⟨Z401,Z1534,(R (R Z2616 u55 55) u59 59),(R (R Z4049 u62 62) u126 126)⟩,⟨Z723,(R u98 Z1936 98),(R (R Z2960 u123 123) u125 125),Z723⟩,⟨(R u87 Z1064 87),Z2102,Z3559,(R u87 Z1064 87)⟩,⟨(R u82 Z1328 82),Z2269,Z3835,(R u82 Z1328 82)⟩⟩,⟨⟨Z512,Z1746,(R Z2670 u50 50),Z4110⟩,⟨(R u15 Z786 15),Z1985,(R (R Z3094 u59 59) u64 64),(R u15 Z786 15)⟩,⟨(R u87 Z1161 87),(R u98 Z2157 98),Z3632,(R u87 Z1161 87)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2330,Z3881,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1436,(R u63 (R u15 Z2392 15) 63),Z3930⟩,⟨Z613,(R u98 Z1827 98),Z2769,Z4139⟩,⟨(R (R Z940 u17 17) u23 23),Z2041,Z3333,(R (R Z940 u17 17) u23 23)⟩,⟨(R Z1234 u96 96),(R (R Z2221 u111 111) u123 123),Z3733,(R Z1234 u96 96)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z1495 u95 95) u125 125),(R u128 Z2477 128),Z3958⟩,⟨(R (R Z667 u73 73) u79 79),(R u69 Z1887 69),(R u128 Z2905 128),(R (R Z667 u73 73) u79 79)⟩,⟨(R u82 Z1007 82),Z2064,Z3488,(R u82 Z1007 82)⟩,⟨Z1288,Z2250,Z3787,Z1288⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1552 u96 96) u126 126),Z2630,Z4056⟩,⟨(R u15 Z735 15),(R u98 Z1944 98),Z2969,(R u15 Z735 15)⟩,⟨(R u18 Z1081 18),(R (R Z2116 u73 73) u97 97),Z3575,(R u18 Z1081 18)⟩,⟨Z1337,Z2294,Z3848,Z1337⟩⟩,⟨⟨(R u15 Z519 15),Z1764,Z2681,Z4114⟩,⟨Z814,(R (R Z2009 u111 111) u119 119),(R u128 Z3114 128),Z814⟩,⟨(R (R u87 Z1178 87) u119 119),Z2170,Z3639,(R (R u87 Z1178 87) u119 119)⟩,⟨Z1394,Z2344,Z3885,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1403,Z2359,Z3902⟩,⟨(R u15 Z531 15),Z1778,(R (R Z2721 u55 55) u61 61),(R (R Z4123 u62 62) u126 126)⟩,⟨(R (R Z828 u79 79) u96 96),Z2016,(R u128 (R u127 Z3296 127) 128),(R (R Z828 u79 79) u96 96)⟩,⟨(R u32 Z1196 32),(R Z2191 u59 59),Z3680,(R u32 Z1196 32)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),Z1453,(R u63 (R u15 Z2401 15) 63),Z3937⟩,⟨Z618,(R u98 Z1839 98),(R (R Z2801 u114 114) u126 126),Z4156⟩,⟨(R (R Z967 u67 67) u81 81),Z2046,Z3382,(R (R Z967 u67 67) u81 81)⟩,⟨Z1248,Z2228,Z3745,Z1248⟩⟩,⟨⟨(R u87 (R u69 Z342 69) 87),(R u32 Z1501 32),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4039⟩,⟨Z715,(R Z1899 u97 97),(R (R Z2934 u59 59) u61 61),Z715⟩,⟨Z1032,Z2080,Z3496,Z1032⟩,⟨(R u18 Z1305 18),Z2256,Z3806,(R u18 Z1305 18)⟩⟩,⟨⟨(R u1 Z424 1),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2646 u119 119) u123 123),Z4063⟩,⟨Z777,Z1962,(R (R Z3016 u114 114) u126 126),Z777⟩,⟨(R u82 Z1103 82),(R u34 Z2131 34),Z3596,(R u82 Z1103 82)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2307,Z3861,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u32 Z1412 32),Z2370,Z3914⟩,⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R (R Z1795 u67 67) u97 97),(R (R Z2747 u119 119) u125 125),Z4129⟩,⟨(R u82 Z907 82),Z2021,Z3318,(R u82 Z907 82)⟩,⟨(R u32 Z1202 32),Z2198,Z3697,(R u32 Z1202 32)⟩⟩,⟨⟨(R u69 Z244 69),(R (R Z1469 u31 31) u61 61),Z2453,Z3945⟩,⟨(R u15 Z631 15),Z1855,Z2878,Z4163⟩,⟨(R u18 Z982 18),Z2053,Z3445,(R u18 Z982 18)⟩,⟨Z1262,Z2233,Z3762,Z1262⟩⟩,⟨⟨Z398,(R u32 Z1514 32),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4045⟩,⟨Z720,(R u34 Z1917 34),Z2948,Z720⟩,⟨(R u87 (R u69 Z1052 69) 87),Z2091,Z3521,(R u87 (R u69 Z1052 69) 87)⟩,⟨(R u82 Z1322 82),Z2262,Z3826,(R u82 Z1322 82)⟩⟩,⟨⟨Z501,(R u98 Z1736 98),Z2655,Z4105⟩,⟨(R u32 (R u15 Z783 15) 32),(R Z1982 u55 55),Z3091,(R u32 (R u15 Z783 15) 32)⟩,⟨(R u82 Z1115 82),(R u98 Z2151 98),Z3618,(R u82 Z1115 82)⟩,⟨Z1375,(R (R Z2326 u111 111) u125 125),Z3868,Z1375⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1428,(R Z2380 u126 126),Z3924⟩,⟨Z595,(R u34 Z1811 34),(R (R Z2752 u119 119) u125 125),Z4136⟩,⟨Z926,Z2031,Z3325,Z926⟩,⟨(R u87 Z1214 87),(R (R Z2217 u111 111) u123 123),Z3722,(R u87 Z1214 87)⟩⟩,⟨⟨Z300,Z1478,(R Z2460 u64 64),Z3955⟩,⟨(R u69 Z653 69),Z1881,(R u128 Z2900 128),(R u69 Z653 69)⟩,⟨(R u82 Z998 82),Z2061,Z3464,(R u82 Z998 82)⟩,⟨(R (R Z1282 u73 73) u81 81),Z2241,Z3771,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨Z403,(R (R Z1548 u96 96) u126 126),(R (R Z2619 u55 55) u59 59),Z4053⟩,⟨(R u15 Z725 15),(R u98 Z1937 98),(R (R Z2961 u123 123) u125 125),(R u15 Z725 15)⟩,⟨(R u87 (R u69 Z1065 69) 87),(R (R Z2112 u73 73) u97 97),Z3560,(R u87 (R u69 Z1065 69) 87)⟩,⟨(R u82 Z1329 82),Z2276,Z3837,(R u82 Z1329 82)⟩⟩,⟨⟨(R u15 Z513 15),Z1751,(R Z2671 u50 50),Z4111⟩,⟨(R u32 (R u15 Z787 15) 32),(R (R Z2005 u111 111) u119 119),(R (R Z3096 u59 59) u64 64),(R u32 (R u15 Z787 15) 32)⟩,⟨(R u87 Z1167 87),(R u98 Z2160 98),Z3633,(R u87 Z1167 87)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2331,Z3882,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1440,(R u63 Z2394 63),Z3931⟩,⟨Z614,(R u98 Z1828 98),(R (R Z2778 u50 50) u62 62),(R (R Z4140 u62 62) u126 126)⟩,⟨(R u87 Z948 87),Z2042,Z3335,(R u87 Z948 87)⟩,⟨Z1235,(R (R Z2222 u111 111) u123 123),Z3735,Z1235⟩⟩,⟨⟨(R (R Z323 u5 5) u23 23),(R (R Z1496 u95 95) u125 125),(R Z2483 u111 111),Z3959⟩,⟨Z671,Z1892,(R Z2908 u119 119),Z671⟩,⟨(R u82 Z1008 82),Z2065,Z3489,(R u82 Z1008 82)⟩,⟨(R u18 Z1293 18),Z2252,Z3789,(R u18 Z1293 18)⟩⟩,⟨⟨(R u1 Z417 1),(R u32 Z1617 32),Z2636,Z4059⟩,⟨(R (R u15 Z747 15) u31 31),(R u98 Z1948 98),(R (R Z2990 u50 50) u62 62),(R (R u15 Z747 15) u31 31)⟩,⟨(R u18 Z1083 18),(R u34 Z2119 34),Z3578,(R u18 Z1083 18)⟩,⟨Z1341,(R Z2297 u61 61),Z3849,Z1341⟩⟩,⟨⟨(R u15 Z524 15),Z1765,Z2682,Z4115⟩,⟨Z816,(R (R Z2010 u111 111) u119 119),(R u128 Z3115 128),Z816⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),Z2172,Z3641,(R (R (R u87 Z1179 87) u95 95) u119 119)⟩,⟨(R u32 Z1395 32),(R Z2354 u62 62),Z3886,(R u32 Z1395 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u32 Z1406 32),Z2362,Z3906⟩,⟨Z536,Z1780,(R (R Z2724 u55 55) u61 61),Z4124⟩,⟨(R u18 Z891 18),Z2017,(R u128 (R u127 Z3298 127) 128),(R u18 Z891 18)⟩,⟨(R u32 Z1197 32),(R Z2193 u59 59),Z3684,(R u32 Z1197 32)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),Z1455,(R u63 (R u15 Z2402 15) 63),Z3938⟩,⟨(R u15 Z621 15),(R u98 Z1840 98),(R (R Z2804 u114 114) u126 126),(R (R Z4157 u62 62) u126 126)⟩,⟨(R u18 Z971 18),Z2047,Z3385,(R u18 Z971 18)⟩,⟨Z1251,Z2229,Z3749,Z1251⟩⟩,⟨⟨Z353,(R u32 Z1502 32),Z2525,Z4040⟩,⟨Z716,(R u34 Z1906 34),(R (R Z2935 u59 59) u61 61),Z716⟩,⟨(R (R (R Z1044 u5 5) u17 17) u23 23),(R Z2086 u33 33),Z3498,(R (R (R Z1044 u5 5) u17 17) u23 23)⟩,⟨(R u18 Z1306 18),Z2257,Z3813,(R u18 Z1306 18)⟩⟩,⟨⟨(R u1 Z426 1),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2647,(R (R Z4064 u62 62) u126 126)⟩,⟨(R u15 Z779 15),Z1965,(R (R Z3017 u114 114) u126 126),(R u15 Z779 15)⟩,⟨(R u82 Z1107 82),(R u34 Z2134 34),Z3602,(R u82 Z1107 82)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3862,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u32 Z1413 32),(R Z2376 u126 126),(R (R Z3917 u62 62) u126 126)⟩,⟨(R (R (R Z564 u67 67) u73 73) u79 79),(R (R Z1796 u67 67) u97 97),(R (R Z2748 u119 119) u125 125),Z4131⟩,⟨(R u82 Z910 82),Z2025,Z3319,(R u82 Z910 82)⟩,⟨(R Z1205 u23 23),Z2200,Z3706,(R Z1205 u23 23)⟩⟩,⟨⟨(R u69 Z275 69),(R (R Z1470 u31 31) u61 61),(R Z2456 u64 64),Z3949⟩,⟨(R u15 Z634 15),Z1866,(R (R Z2880 u55 55) u64 64),(R (R Z4164 u62 62) u126 126)⟩,⟨(R u18 Z983 18),Z2054,Z3460,(R u18 Z983 18)⟩,⟨Z1265,Z2235,Z3763,Z1265⟩⟩,⟨⟨Z399,(R Z1525 u62 62),Z2594,Z4046⟩,⟨Z721,(R u34 Z1922 34),Z2958,Z721⟩,⟨Z1058,Z2093,Z3524,Z1058⟩,⟨(R u82 Z1323 82),Z2265,Z3829,(R u82 Z1323 82)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u98 Z1739 98),Z2656,Z4108⟩,⟨(R u15 Z784 15),(R Z1983 u55 55),(R (R Z3092 u59 59) u64 64),(R u15 Z784 15)⟩,⟨(R u82 Z1119 82),(R u98 Z2152 98),Z3619,(R u82 Z1119 82)⟩,⟨Z1381,(R (R Z2328 u111 111) u125 125),Z3875,Z1381⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1429,(R Z2381 u126 126),Z3928⟩,⟨Z598,(R u34 Z1813 34),Z2756,Z4137⟩,⟨Z937,Z2039,Z3327,Z937⟩,⟨(R u87 Z1215 87),(R (R Z2219 u111 111) u123 123),Z3724,(R u87 Z1215 87)⟩⟩,⟨⟨(R u15 Z305 15),Z1481,(R u128 Z2473 128),Z3956⟩,⟨Z654,(R u69 Z1882 69),Z2901,Z654⟩,⟨(R u82 Z999 82),Z2062,Z3465,(R u82 Z999 82)⟩,⟨(R (R Z1285 u73 73) u81 81),Z2242,Z3773,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨Z404,(R (R Z1549 u96 96) u126 126),(R (R Z2620 u55 55) u59 59),Z4054⟩,⟨(R u15 Z726 15),(R u98 Z1942 98),(R (R Z2964 u123 123) u125 125),(R u15 Z726 15)⟩,⟨(R u69 Z1069 69),(R (R Z2114 u73 73) u97 97),Z3572,(R u69 Z1069 69)⟩,⟨(R u82 Z1331 82),Z2281,Z3842,(R u82 Z1331 82)⟩⟩,⟨⟨(R u15 Z517 15),Z1754,Z2678,Z4112⟩,⟨(R u32 Z793 32),(R Z2006 u111 111),(R u128 Z3109 128),(R u32 Z793 32)⟩,⟨(R (R u87 Z1176 87) u95 95),(R u98 Z2161 98),Z3635,(R (R u87 Z1176 87) u95 95)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2333,Z3883,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R Z1442 u96 96),(R u63 Z2396 63),Z3934⟩,⟨Z615,(R u98 Z1829 98),(R (R Z2779 u50 50) u62 62),Z4153⟩,⟨(R u87 Z950 87),Z2043,Z3337,(R u87 Z950 87)⟩,⟨Z1236,Z2223,Z3739,Z1236⟩⟩,⟨⟨(R u87 (R u69 Z329 69) 87),(R (R Z1497 u95 95) u125 125),Z2488,(R (R Z3960 u62 62) u126 126)⟩,⟨Z704,(R u69 Z1893 69),Z2912,Z704⟩,⟨(R u82 Z1009 82),Z2067,Z3491,(R u82 Z1009 82)⟩,⟨(R u18 Z1297 18),Z2253,Z3794,(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z420 1),(R u32 Z1618 32),(R (R Z2641 u119 119) u123 123),Z4060⟩,⟨(R (R u15 Z748 15) u31 31),(R u98 Z1949 98),(R (R Z2991 u50 50) u62 62),(R (R u15 Z748 15) u31 31)⟩,⟨(R u18 Z1087 18),(R u34 Z2122 34),Z3579,(R u18 Z1087 18)⟩,⟨Z1344,(R Z2299 u61 61),Z3854,Z1344⟩⟩,⟨⟨(R u15 Z525 15),Z1766,(R Z2696 u114 114),Z4119⟩,⟨Z818,Z2011,(R Z3121 u123 123),Z818⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),Z2174,Z3642,(R (R (R u87 Z1180 87) u95 95) u119 119)⟩,⟨(R u32 Z1399 32),(R Z2355 u62 62),Z3895,(R u32 Z1399 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
