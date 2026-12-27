import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1089973376486105234) (lf 9150593986187843240136) (lf 3178789)) (node (lf 954862087250813074) (lf 102816283967642) (lf 12986944728738600452128) (lf 3506535)) (node (lf 8117414157133615890572) (lf 120410416455883) (lf 129207851638955) (lf 123155503644696)) (node (lf 129204361732267) (lf 12470512453668838203410) (lf 1117027414004367540) (lf 131956025983066))) (node (node (lf 1269899) (lf 31339772796967) (lf 120960977551514) (lf 3211577)) (node (lf 119309428072601) (lf 4228341807) (lf 15705358563) (lf 3506545)) (node (lf 1008894837687255184) (lf 7315529805) (lf 132507057873101) (lf 138548935098396)) (node (lf 11611234445) (lf 6241853525) (lf 2072701) (lf 138554572243056))) (node (node (lf 11745239175) (lf 31339772715033) (lf 123709890978005) (lf 3408207)) (node (lf 10537361555) (lf 127008023060679) (lf 1044962122311188646) (lf 3187075)) (node (lf 100616656707719) (lf 1504253957890457670) (lf 1085497268139327664) (lf 128655343566906)) (node (lf 26941189365777) (lf 47834326425623) (lf 139104127525053) (lf 26941189365777))) (node (node (lf 7674638256168252833928) (lf 1531963) (lf 9298167940976811344076) (lf 3244381)) (node (lf 1286173) (lf 15638012103) (lf 136904835915945) (lf 102264245534736)) (node (lf 12416524455) (lf 62128917192777) (lf 2007157) (lf 119860592590926)) (node (lf 63225878454323) (lf 53332287348761) (lf 3326211) (lf 63225878454323)))) (node (node (node (lf 9799024774) (lf 7852236853) (lf 51133398212635) (lf 3309861)) (node (lf 47830433718279) (lf 33539064438813) (lf 123709890961569) (lf 3359083)) (node (lf 18143888220177) (lf 129207314800843) (lf 1062978719843958954) (lf 136349643374616)) (node (lf 129205167055019) (lf 133605361361107) (lf 66528306077785) (lf 128657893703776))) (node (node (lf 13624369291) (lf 11437260579666835947542) (lf 53332555817045) (lf 3506491)) (node (lf 972878684850651272) (lf 1679561) (lf 57731273482311) (lf 3424627)) (node (lf 1482925) (lf 13758980237) (lf 130307900154029) (lf 117659958689846)) (node (lf 12684992653) (lf 14832804051) (lf 68726792364093) (lf 12684992653))) (node (node (lf 1433739) (lf 11511308765289616048152) (lf 139103053766869) (lf 3539279)) (node (lf 102814874558611) (lf 127007486173319) (lf 66528037642343) (lf 3416479)) (node (lf 127005875364007) (lf 1712209) (lf 1666395641519816786) (lf 138550948364346)) (node (lf 62125695639569) (lf 12617996332616565440534) (lf 2072825) (lf 62125695639569))) (node (node (lf 5570224147) (lf 11584834534455804051498) (lf 9298154428528259072156) (lf 3440993)) (node (lf 51129237069837) (lf 15638143177) (lf 1080992019110232232) (lf 123154966773776)) (node (lf 15637815465) (lf 123709085573325) (lf 68727329415253) (lf 131955220676686)) (node (lf 11289920815357093109778) (lf 66526963769417) (lf 3482023) (lf 11289920815357093109778)))) (node (node (node (lf 1368199) (lf 16443154611) (lf 12765570287955624935450) (lf 3457327)) (node (lf 1253401) (lf 139100906021045) (lf 15101272225) (lf 3244397)) (node (lf 1297054836503805968) (lf 981897982156300426) (lf 62129722712109) (lf 113260167282716)) (node (lf 1053937981860438154) (lf 120410953375891) (lf 1693419987324829752) (lf 138553498501216))) (node (node (lf 112711552835723) (lf 101167352135846) (lf 51133398294557) (lf 3178821)) (node (lf 32437539397651) (lf 1630279) (lf 1612345848116297766) (lf 3309941)) (node (lf 56628003282983) (lf 15906611405) (lf 1135039063399170220) (lf 131953610063926)) (node (lf 11142112670088899674150) (lf 16443449557) (lf 1711436585126035516) (lf 11142112670088899674150))) (node (node (lf 1695879) (lf 136901614297257) (lf 139103053766813) (lf 3424599)) (node (lf 12550627475) (lf 1646665) (lf 66528037642313) (lf 3383707)) (node (lf 1035923583082487942) (lf 53331750412361) (lf 134706483716307) (lf 1835104)) (node (lf 132503030849681) (lf 118761685926086) (lf 2040033) (lf 132503030849681))) (node (node (lf 12013707411) (lf 103916399648939) (lf 6510338127) (lf 3162467)) (node (lf 121508719730843) (lf 1663051) (lf 59930565173323) (lf 138548129792016)) (node (lf 32438747504683) (lf 123709085556881) (lf 13724918087124272185396) (lf 119861129461846)) (node (lf 133603213615283) (lf 136903762043093) (lf 3408145) (lf 133603213615283)))) (node (node (node (lf 900812294652502150) (lf 12685058197) (lf 120410684874907) (lf 3309875)) (node (lf 84628054252200188107210772) (lf 1135011022429913260) (lf 194620672491619) (lf 3408241)) (node (lf 10805780625) (lf 5436448843) (lf 68727060930605) (lf 126454307012636)) (node (lf 7315267629) (lf 1089988771796639890) (lf 16712016057) (lf 131957099724906))) (node (node (lf 918828891648401546) (lf 12349530278) (lf 68725987057741) (lf 3342661)) (node (lf 50031738724379) (lf 56630151012359) (lf 127008828350631) (lf 3424633)) (node (lf 56628003266567) (lf 44535523139655) (lf 1657386792527921232) (lf 113262180548666)) (node (lf 11879702695) (lf 1761367) (lf 16980484317) (lf 11879702695))) (node (node (lf 1187857) (lf 1116994424628740264) (lf 123709890863261) (lf 3391835)) (node (lf 14698373275) (lf 7047094345) (lf 13282196226605859799080) (lf 3506559)) (node (lf 3825606697) (lf 62127843434513) (lf 134156727894194) (lf 1982578)) (node (lf 1080961228892078224) (lf 53332287348821) (lf 3187075) (lf 1080961228892078224))) (node (node (lf 14161436819) (lf 103366643826858) (lf 1843297) (lf 3359079)) (node (lf 8117288054694580748428) (lf 50033081278475) (lf 1630362445917274154) (lf 1245208)) (node (lf 58827831894059) (lf 63228026216531) (lf 136905641320629) (lf 136353804124246)) (node (lf 133602945163411) (lf 123709622509721) (lf 3178785) (lf 133602945163411))))) (node (node (node (node (lf 1138823) (lf 3825639475) (lf 9150593986187708924056) (lf 3195173)) (node (lf 954862087519248530) (lf 1548349) (lf 12986944728738332016672) (lf 3211625)) (node (lf 1319067) (lf 129206509478091) (lf 129758144512202) (lf 126454038577176)) (node (lf 102815948431499) (lf 120410953392339) (lf 1135041812513849524) (lf 136354072559706))) (node (node (lf 1400971) (lf 31339772796951) (lf 990912328639266970) (lf 3277113)) (node (lf 119309428007049) (lf 4228309039) (lf 16242229475) (lf 3539313)) (node (lf 160532187676712) (lf 7315628109) (lf 132507057873069) (lf 1425454)) (node (lf 15906218155) (lf 7852466261) (lf 68727329366109) (lf 138554706460786))) (node (node (lf 1433745) (lf 66524279136297) (lf 123709890977997) (lf 3440975)) (node (lf 10537361547) (lf 118210990497927) (lf 127558852591782) (lf 3219847)) (node (lf 127005875314855) (lf 14027448519) (lf 1990771) (lf 131953878499386)) (node (lf 62125695688749) (lf 12617996333166656897094) (lf 1139544861982818492) (lf 62125695688749))) (node (node (lf 1204243) (lf 33539064422427) (lf 8265136760400524181660) (lf 3318163)) (node (lf 33537319477275) (lf 13490512009) (lf 128108608430249) (lf 1179664)) (node (lf 11342766217) (lf 53331750363153) (lf 68727597867123) (lf 123159127523406)) (node (lf 32439284424723) (lf 66526426882073) (lf 3350935) (lf 32439284424723)))) (node (node (node (lf 1105927) (lf 12416622771) (lf 50033349713947) (lf 3326245)) (node (lf 47832447000599) (lf 68723570860077) (lf 123709890896033) (lf 3391851)) (node (lf 53328528777241) (lf 120410416439435) (lf 129207784521898) (lf 138548666662936)) (node (lf 129204361715851) (lf 120410819158163) (lf 1693419988130267224) (lf 131956428636256))) (node (node (lf 13624500363) (lf 11437260579666835849238) (lf 53332555817037) (lf 3522875)) (node (lf 972878685320454280) (lf 1745097) (lf 57731273482279) (lf 3473779)) (node (lf 12081004712) (lf 14832771277) (lf 139104396091565) (lf 123157516910646)) (node (lf 15906349229) (lf 16443416787) (lf 1711436585663037532) (lf 15906349229))) (node (node (lf 1695883) (lf 101717107974297) (lf 121510733455517) (lf 3162451)) (node (lf 102814874558603) (lf 127008023044231) (lf 62129454243913) (lf 3441021)) (node (lf 127005338427527) (lf 53331750412365) (lf 1666395641519816754) (lf 1687630)) (node (lf 97318524526737) (lf 118761685926086) (lf 2072817) (lf 97318524526737))) (node (node (lf 5570256915) (lf 11584834534455804051482) (lf 9298167940976408625308) (lf 3490145)) (node (lf 51131384602653) (lf 14564270217) (lf 1117020816129196200) (lf 128652524994576)) (node (lf 15637881001) (lf 132505178595533) (lf 68727329415221) (lf 133054732320846)) (node (lf 102816619602099) (lf 53332287234073) (lf 3514795) (lf 102816619602099)))) (node (node (node (lf 1630343) (lf 12685090997) (lf 12765570287405265141786) (lf 3506479)) (node (lf 31337759301641) (lf 103916399599773) (lf 1013430876934635680) (lf 3309933)) (node (lf 10805813401) (lf 1053955576194228362) (lf 68726792478797) (lf 117658213859356)) (node (lf 1053944578930204810) (lf 133605092909203) (lf 16712114393) (lf 128658296356966))) (node (node (lf 112710479126669) (lf 101167352135846) (lf 51133398229021) (lf 3227973)) (node (lf 50029725442067) (lf 47834058006599) (lf 1612345848116068390) (lf 3252619)) (node (lf 56628540153895) (lf 14832738445) (lf 1974385) (lf 136351656640566)) (node (lf 1360121175547961386) (lf 14564368533) (lf 16980549869) (lf 1360121175547961386))) (node (node (lf 13892968583) (lf 136901614297241) (lf 139103322218709) (lf 3490135)) (node (lf 14698111123) (lf 5436416071) (lf 66528037642281) (lf 3408255)) (node (lf 1035927981128999046) (lf 44535523123217) (lf 134706483585203) (lf 1884262)) (node (lf 1080961229026328744) (lf 14497276102) (lf 1974497) (lf 1080961229026328744))) (node (node (lf 14161191059) (lf 103916399648923) (lf 6376087639) (lf 3260771)) (node (lf 103914654638229) (lf 50033081294923) (lf 59930564976683) (lf 85772107743256)) (node (lf 58827026571307) (lf 123709085524113) (lf 13724936101522781667380) (lf 123159664394326)) (node (lf 133602810945683) (lf 119311441764505) (lf 3522833) (lf 133602810945683)))) (node (node (node (lf 1138699) (lf 16443220149) (lf 120960977617098) (lf 3326259)) (node (lf 101715631349909) (lf 1135011022429913244) (lf 194621209362531) (lf 3441009)) (node (lf 15100813465) (lf 6241755211) (lf 68726792233005) (lf 128653330300956)) (node (lf 7315365933) (lf 1089990970819895442) (lf 16711884985) (lf 136355146301546))) (node (node (lf 1187979) (lf 12282380454) (lf 68725987057693) (lf 3162439)) (node (lf 50031738707987) (lf 12027736546106405347334) (lf 127558852821190) (lf 3449251)) (node (lf 56628540137479) (lf 12322848423588720623686) (lf 1657386792527921200) (lf 119859250413626)) (node (lf 11745452199) (lf 48934106587207) (lf 16980484285) (lf 11745452199))) (node (node (lf 44533509529617) (lf 1116994424628740248) (lf 139103322218653) (lf 3440987)) (node (lf 120409073868947) (lf 7047159881) (lf 132506789404873) (lf 3539327)) (node (lf 7046832169) (lf 62128917192781) (lf 134156727763122) (lf 2031736)) (node (lf 1466419) (lf 66526426882133) (lf 3227907) (lf 1466419))) (node (node (lf 945853788618653843) (lf 103366643826842) (lf 53332555735073) (lf 3408231)) (node (lf 8117414157133615939732) (lf 58829174300683) (lf 1630361895557480490) (lf 113259898847256)) (node (lf 58827831861259) (lf 63227757748243) (lf 139104664576213) (lf 138552827412566)) (node (lf 133603213598867) (lf 136903762043081) (lf 3211553) (lf 133603213598867))))) (node (node (node (node (lf 1204359) (lf 4094107701) (lf 1794139) (lf 3227941)) (node (lf 954862087519273109) (lf 33539064504349) (lf 12986944727638820388896) (lf 3309929)) (node (lf 1310874) (lf 129207314784459) (lf 129758144512170) (lf 128653061865496)) (node (lf 129205167038635) (lf 133605092925651) (lf 1135043461982617780) (lf 138553095848026))) (node (node (lf 1663115) (lf 30239992635415) (lf 120410617757850) (lf 3359035)) (node (lf 828750302635262088) (lf 630857) (lf 16242262243) (lf 3359091)) (node (lf 1417385) (lf 14832738507) (lf 139104127639757) (lf 102266795671606)) (node (lf 12685025453) (lf 7852499029) (lf 68727329366077) (lf 138555109113976))) (node (node (lf 1695889) (lf 66524279136281) (lf 139103322218715) (lf 3457359)) (node (lf 12550643867) (lf 127008023109831) (lf 127008761233574) (lf 3375485)) (node (lf 127004935774343) (lf 13893198023) (lf 64329148424243) (lf 133053390143546)) (node (lf 62125695688745) (lf 12617996333166656897046) (lf 778303) (lf 62125695688745))) (node (node (lf 1812127763) (lf 34638576115755) (lf 9298167940976811344028) (lf 3375457)) (node (lf 51129505521691) (lf 14564335817) (lf 132506789159081) (lf 113259361976336)) (node (lf 15637749927) (lf 62127843385361) (lf 66528306159701) (lf 126457662455886)) (node (lf 63225878470707) (lf 66526963769429) (lf 3416479) (lf 63225878470707)))) (node (node (node (lf 4764917767) (lf 12685058227) (lf 12765570287955625001034) (lf 3359023)) (node (lf 47832446984211) (lf 68723570860061) (lf 15101304993) (lf 3457387)) (node (lf 53328528777233) (lf 129206509461643) (lf 1941613) (lf 102265050841116)) (node (lf 129205167022219) (lf 133604958691475) (lf 1693419988130267192) (lf 133055940280416))) (node (node (lf 15944059559947) (lf 11437260579116744491030) (lf 68725987057755) (lf 3350935)) (node (lf 7969822190145161560200) (lf 1745101) (lf 57731273252903) (lf 3506547)) (node (lf 1368103) (lf 15906513101) (lf 132507057627309) (lf 126456051843126)) (node (lf 8707709976289488486540) (lf 14295916693) (lf 1711436585663037500) (lf 8707709976289488486540))) (node (node (lf 13892968587) (lf 136901614297269) (lf 139103053766861) (lf 3359063)) (node (lf 120407060603019) (lf 963883583378350214) (lf 66527500755017) (lf 3473789)) (node (lf 127005875298439) (lf 62127843434573) (lf 1666395641519685682) (lf 1753174)) (node (lf 132503030849709) (lf 118761685926086) (lf 2072801) (lf 132503030849709))) (node (node (lf 5570453523) (lf 11584834534455803985946) (lf 6510338139) (lf 3514795)) (node (lf 121506840682651) (lf 15638012041) (lf 1117024664621220008) (lf 131951059927056)) (node (lf 15637749897) (lf 123709085573321) (lf 68727597867093) (lf 136353267253326)) (node (lf 100617462112403) (lf 66526963769369) (lf 3547567) (lf 100617462112403)))) (node (node (node (lf 13356032135) (lf 12416622741) (lf 121510733439179) (lf 3522863)) (node (lf 48932092911641) (lf 139100906021037) (lf 1859683) (lf 3285391)) (node (lf 10805813393) (lf 1053962173263995018) (lf 68726792478765) (lf 119857237147676)) (node (lf 1417261) (lf 133605361344659) (lf 136905641107641) (lf 131956831289446))) (node (node (lf 112711552868493) (lf 12349530290) (lf 68725718605853) (lf 3260741)) (node (lf 32437539397643) (lf 56630687948871) (lf 1612345298024710182) (lf 3375481)) (node (lf 30239724199943) (lf 8707854109071898132620) (lf 62129722695729) (lf 138550679928886)) (node (lf 1360121175547961382) (lf 16443482325) (lf 16980549853) (lf 1360121175547961382))) (node (node (lf 1695919) (lf 136901614280857) (lf 123709890928797) (lf 3539287)) (node (lf 12550627467) (lf 7047028807) (lf 13282160193960348811304) (lf 3441023)) (node (lf 1035927981531652230) (lf 62128917192783) (lf 133605898215603) (lf 1917034)) (node (lf 1080961229026328720) (lf 14430126278) (lf 138555110064352) (lf 1080961229026328720))) (node (node (lf 12013756563) (lf 102816351084699) (lf 6376087631) (lf 3309923)) (node (lf 121508719763613) (lf 58829174317131) (lf 1630362445917470794) (lf 100065759117336)) (node (lf 58827831877675) (lf 1728595) (lf 139104933028083) (lf 126458199326806)) (node (lf 102816619585683) (lf 123709622509769) (lf 3522841) (lf 102816619585683)))) (node (node (node (lf 2885902347) (lf 9002857885867424759956) (lf 990912328639266970) (lf 3359031)) (node (lf 119307817394325) (lf 1135011022027194524) (lf 194621209395299) (lf 3457393)) (node (lf 15100813457) (lf 7315497035) (lf 13429734148749316948012) (lf 131951865233436)) (node (lf 11879686315) (lf 6241820755) (lf 136904835801273) (lf 138554169589866))) (node (node (lf 11745239179) (lf 1515577) (lf 68725718556701) (lf 3244363)) (node (lf 50031738707979) (lf 118211393167559) (lf 127558852821158) (lf 3506553)) (node (lf 100617059377319) (lf 1504253957957607498) (lf 1657386792527724592) (lf 123157785346106)) (node (lf 96768768688294) (lf 48934106587159) (lf 16980353213) (lf 96768768688294))) (node (node (lf 10035389081661512712200) (lf 1116994424628641944) (lf 139103053717661) (lf 3473755)) (node (lf 120409073868939) (lf 14027399367) (lf 132506789404841) (lf 83572547584016)) (node (lf 7046897705) (lf 53331750395921) (lf 1099011914909499570) (lf 2064508)) (node (lf 32439284441139) (lf 53332287348809) (lf 3285391) (lf 32439284441139))) (node (node (lf 86321931657363) (lf 103366643761306) (lf 12986944728738600517712) (lf 3424615)) (node (lf 8117414157133615939724) (lf 58829979607051) (lf 130307900334251) (lf 117657945423896)) (node (lf 102816082665643) (lf 63228026183699) (lf 139104664576181) (lf 123159932829786)) (node (lf 837769598330101906) (lf 119311441666201) (lf 3244321) (lf 837769598330101906))))) (node (node (node (node (lf 1204363) (lf 7852204085) (lf 51133398278171) (lf 3260709)) (node (lf 47830433718291) (lf 68723570860085) (lf 15101305049) (lf 3342697)) (node (lf 1318945) (lf 129206375243915) (lf 129758144315562) (lf 131951596797976)) (node (lf 102816082649227) (lf 118211795902611) (lf 2039929) (lf 126458870415456))) (node (node (lf 11476885643) (lf 11437260579666835947558) (lf 1810525) (lf 3391803)) (node (lf 972878685320454292) (lf 178126521466952) (lf 1892455) (lf 3391859)) (node (lf 1482921) (lf 15906480331) (lf 139104127639725) (lf 1490998)) (node (lf 15906250925) (lf 14564368595) (lf 68727329235005) (lf 15906250925))) (node (node (lf 13892968593) (lf 66524279021593) (lf 123709890977949) (lf 3490127)) (node (lf 14698127515) (lf 118211393151111) (lf 1908841) (lf 3391869)) (node (lf 100617059360903) (lf 114363102478534) (lf 63228563054643) (lf 136351925076026)) (node (lf 62125695688721) (lf 12617996333166656798742) (lf 25636356158) (lf 62125695688721))) (node (node (lf 3422740499) (lf 32439015923739) (lf 9298167940976811278492) (lf 3408225)) (node (lf 33537051025429) (lf 15638077641) (lf 136904835670185) (lf 119856431841296)) (node (lf 12416589993) (lf 62128917192721) (lf 66528306159669) (lf 128656685744206)) (node (lf 11289668611578937106450) (lf 53332287332377) (lf 3449251) (lf 11289668611578937106450)))) (node (node (node (lf 1122439) (lf 12148170901) (lf 12765570287955625000986) (lf 3408175)) (node (lf 47832446984199) (lf 103916399665309) (lf 123709622460577) (lf 3506539)) (node (lf 53328528744465) (lf 129207314768011) (lf 68727060930667) (lf 1277980)) (node (lf 837765199746654346) (lf 133605361377491) (lf 1693419988130136120) (lf 136354475212896))) (node (node (lf 24740957921293) (lf 101717107957927) (lf 53332555816989) (lf 3547567)) (node (lf 1269787) (lf 14228750536) (lf 1612345848116297798) (lf 3277173)) (node (lf 30239724216359) (lf 14027432077) (lf 1135037413930401964) (lf 128655075131446)) (node (lf 1433647) (lf 14832836821) (lf 1711436585662906428) (lf 1433647))) (node (node (lf 1433735) (lf 101717107875993) (lf 121510733389981) (lf 3408215)) (node (lf 120409073885339) (lf 1035941177416278150) (lf 66527500754985) (lf 3359103)) (node (lf 819750800968704134) (lf 44535523155985) (lf 1666395090623021106) (lf 1785946)) (node (lf 132503030849705) (lf 14497276114) (lf 2040049) (lf 132503030849705))) (node (node (lf 10403094675) (lf 11584834533905444192282) (lf 6510338135) (lf 3539297)) (node (lf 121506572230805) (lf 8560262142083443769480) (lf 1925227) (lf 136349106503696)) (node (lf 1400875) (lf 132505178595529) (lf 68727597867061) (lf 138552290541646)) (node (lf 133602945179827) (lf 123709622509781) (lf 3383707) (lf 133602945179827)))) (node (node (node (lf 900812294115631238) (lf 16443187381) (lf 121510733439131) (lf 3277107)) (node (lf 48932092846089) (lf 139100906021021) (lf 63229100089443) (lf 3375473)) (node (lf 15100813469) (lf 1679437) (lf 68727060930637) (lf 123155772080156)) (node (lf 4094042157) (lf 981902380739747986) (lf 16712016089) (lf 138553901154406))) (node (node (lf 918820095555379338) (lf 101167352135846) (lf 68725987057749) (lf 3293509)) (node (lf 50029725442059) (lf 47834057990151) (lf 128108608413863) (lf 3408249)) (node (lf 56628540203047) (lf 1695823) (lf 62129454063665) (lf 1523770)) (node (lf 1360121175480811558) (lf 14832803989) (lf 16980549821) (lf 1360121175480811558))) (node (node (lf 927837190414745734) (lf 136901614182553) (lf 139103322218701) (lf 3359067)) (node (lf 14698111115) (lf 4899528713) (lf 13282196222757367775272) (lf 3473791)) (node (lf 3825541159) (lf 53331750412305) (lf 134156727894226) (lf 1966192)) (node (lf 1080961229026295952) (lf 1777753) (lf 3162371) (lf 1080961229026295952))) (node (node (lf 14161240211) (lf 846779546229620890) (lf 6376054863) (lf 3342691)) (node (lf 6936696433977169445004) (lf 58829979639883) (lf 1630362445917470762) (lf 102264782405656)) (node (lf 32438747488267) (lf 63228026200147) (lf 136905641320661) (lf 128657222615126)) (node (lf 133603213631667) (lf 136904298930391) (lf 3244315) (lf 133603213631667)))) (node (node (node (lf 5033385995) (lf 1499191) (lf 120960977617050) (lf 3522871)) (node (lf 119309428007061) (lf 4228341815) (lf 133606435250403) (lf 3482023)) (node (lf 123705863938193) (lf 6241787981) (lf 13429788191944845393964) (lf 136349911810076)) (node (lf 12684992683) (lf 7852433491) (lf 1121530463204868280) (lf 136355548954736))) (node (node (lf 1187975) (lf 66524279136309) (lf 105181121517887267174711324) (lf 3359055)) (node (lf 10404224881745549475850) (lf 127007486189767) (lf 1044962122311188646) (lf 3539321)) (node (lf 127005338443943) (lf 1504253957957607494) (lf 1657386792259289136) (lf 126456320278586)) (node (lf 1450033) (lf 48934106488855) (lf 139104664395965) (lf 1450033))) (node (node (lf 10035389090458612408328) (lf 1116994424494424216) (lf 139103053652125) (lf 3490139)) (node (lf 8043618171440365453450) (lf 14564270279) (lf 136904835915977) (lf 85771570872336)) (node (lf 11879653543) (lf 62127843418129) (lf 133605831098546) (lf 117661569302606)) (node (lf 63225610018867) (lf 66526963769431) (lf 3293443) (lf 63225610018867))) (node (node (lf 117108525703317) (lf 846779546229620890) (lf 12986944728738600517664) (lf 3457383)) (node (lf 8117414155484147122316) (lf 12175328519691929477130) (lf 130307900137643) (lf 119856968712216)) (node (lf 96218878664843) (lf 12470512451469814947858) (lf 134706483601589) (lf 128657491050586)) (node (lf 1089971177462849682) (lf 136903762043033) (lf 3293473) (lf 1089971177462849682))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e9e37181c70e45 0x1ea61aa84710675 0xf4a3d5c2b1095d 0x1eb615782bd857a) (w 0x19e23d7c7a70a7d 0xfb438346798da2 0x9ea383c79f0f16 0x1aec35c47b1815e)) (q (w 0x1ae435d869a8f67 0x1ede17284028f6b 0xaba3dcc49f0975 0x1aec33443fd87fa) (w 0x120c3dec6b90f77 0x1f06264858a8f7f 0x17ac3e1c6d90b8d 0x17bc36785c68f8b))) (q (q (w 0x1ad23e4c6b50f8f 0x1b4433247cb8da2 0x199436886ce8f9b 0x1f4624187cf8b8e) (w 0x1822312c6d10c49 0xa9c09186370cc6 0x1f563e4858e8fa7 0x12d433fc5e90cfd)) (q (w 0x1f6606880088faf 0x1f023edc1610469 0x1f2c30e47c18f92 0x1f7608987128f97) (w 0x13b23efc3090835 0x9400447e182ca 0x1f9636886968fc7 0x171c29f87e78d9e)))) (q (q (q (w 0x7e411a47e98992 0x1fb6069841e8fd7 0x1a423f7c5eb0d79 0xa9c28f86330d66) (w 0x1a4609b81b08a3f 0x9e23f8c1f70469 0x17b436d47f383ee 0x34413d47f58b8e)) (q (w 0x120a3fcc1fb0fef 0x1c8a3fdc367021e 0xf3c3a647fd8542 0xc523ffc3d707be) (w 0x1d32400c009072a 0xf5c401c3df07a6 0x11b42378770900b 0x1ebe26487ae900f))) (q (q (w 0x1f72404c1790365 0xfb43b886fd085e 0x41c241848107be 0x202e0a584c28fbb) (w 0x13aa406c1fb0011 0x161225bc2e1096e 0xa1c2d6480f842e 0x134c29d48118ade)) (q (w 0xb941e94813838a 0x1ed429d42e585ba 0x205628784c90b22 0xb74167836b055d) (w 0x1ec614187b0902f 0x1d3c3a884450eb9 0x206e0a484bc9033 0x20763ae82970e6d))))) (q (q (q (q (w 0x207e36386c90ccd 0x19aa410c0490011 0x1a7c32248238cda 0x191e3368646904b) (w 0x1b4432b48278c26 0x18a2415c6651053 0x1b24313482d8bd6 0x20b6416865e905f)) (q (w 0x20c606480cb0011 0x22419c8290d89 0xdb415748358186 0x20e61628346906f) (w 0x171a41bc443106d 0x1fd430f46d58daa 0x115c22982ae8feb 0x20ee185874a88a7))) (q (q (w 0x18421fec3f307f9 0x12c004483d8bd2 0x1d44237874c907f 0x1d2c1b482ae9083) (w 0x211606b80089087 0x11dc3b8884781a6 0x1fbc2c7484988ea 0x212e35d86508fdf)) (q (w 0x1a8a326c6d10c99 0x1b5a426c53f0bda 0x18462e386110d3e 0x17b430a484f836a) (w 0x194a429c1b510a3 0x212c32147ef8fde 0x215e19f83c710ab 0xaba42cc1490475)))) (q (q (q (w 0xf7c399485b889a 0x1b1a42ec72b0e52 0x1b0c301485f8d92 0x1202310c1230c42) (w 0xaba2f5c5eb0cd6 0x177430b48618882 0xa9a0f4c60703d2 0x178c30545dd8c62)) (q (w 0x12439145e38246 0x1c9c00482a30c17 0x218e06881048c2f 0x2230bc7370c2e) (w 0x219e39b886590c6 0x21a613d802704f1 0x22435c0230501 0xe441e7486d830e))) (q (q (w 0x1d2c1c8883e90df 0x3543ec48718e9e 0x21d60c481bc90e7 0x1c8a43bc83f0e95) (w 0x1c9c02a88798546 0x624283487b8e96 0x15d62ba855890fb 0x141243fc0270011)) (q (w 0x34c0824881893e 0x221623784809107 0x1994443c6d10c7d 0x1962445c33f1113) (w 0x127c2af488d8d92 0x179c33e84b2911f 0x4fc26e84c29123 0x22560a484c29127)))))) (q (q (q (q (q (w 0x174c3ad84c90ead 0xde43ac48978ba2 0x132425948998e9e 0x34c239874e9137) (w 0x212642488770e9a 0x215e3a688570e95 0x20a44ec4970f11 0x14b42a04083841e)) (q (w 0xe1c1e7420f86d6 0x1b62450c3f3113f 0x7d411a46d98cda 0x17a62f4869c9147) (w 0x1c5c3c884350ef9 0x22960d585068d3b 0x1b4434448a7833e 0x1ed63da85908d13))) (q (q (w 0x22a6146817904d9 0x96e12e812704b5 0x1a9212ec6bb0d51 0x44c08246a58da2) (w 0x22ae109829c8d53 0x22b6092812904b1 0x107c21283250625 0x22458c055115f)) (q (w 0x3d414e48b380a2 0x22de34486c4916b 0x1642242c7bd0909 0x179c36548b98d6a) (w 0x9ea2f3c6b90b5e 0x1ada35cc20b0426 0x67c0c846cb90be 0x175a45dc27b0502)))) (q (q (q (w 0x430088bd8d82 0x15942c748bf8246 0x230e1f6858e9183 0x6da462c6c90d4d) (w 0x4b425a48c782f2 0x1a9c364867a9193 0xbae17580168d4f 0x175e2ec85d70001)) (q (w 0x15322ecc85f0d31 0x1f2c2c846998ac6 0xea423547cb8456 0x233606c841e9197) (w 0x18aa467c36f055d 0x158c2d745ed8bda 0x121412288c28c57 0x4dc25a448587da))) (q (q (w 0x189631286c49187 0x234601380290a15 0x234e01180250a15 0x14fa46ac4c91171) (w 0x164246bc367038e 0x1f9431f48d98992 0x14fa46dc53f0fcb 0x9ec0c747b58f6a)) (q (w 0x1126224885a91bb 0x107a42dc8470849 0x1a7c34648df81b6 0x23860bc84f88d1b) (w 0x13ea471c6c90d15 0x17b413448e5892e 0x18c4360864a91cf 0x23a62b1876e8c97))))) (q (q (q (q (w 0x1c8a41bc441106d 0x143c2d848eb80aa 0x108403b884491db 0x237428548458836) (w 0x49c03c84a3053a 0x5442128395024a 0x154025884910ee 0x110c22282af057e)) (q (w 0x5442284470882 0x11dc3a583091082 0x21263a684730e9e 0xdb41b488611089) (w 0xc24424834700a2 0x1d3c23b874b1082 0xd1a424c74d08e6 0x110422182af06da))) (q (q (w 0x11dc3a58841108a 0x1443a684730e9e 0x21863a684770e96 0x41246ec5850ab1) (w 0x23c621088ef891a 0x218400a88f3908e 0x1d34239874f1082 0x125425d875290c3)) (q (w 0x14ec27a84c7112e 0x17bc2f286970d16 0x1e9c0da860d0c1e 0x15402288eb068a) (w 0x1d3423b874b0b8a 0x174c3ab850f05e2 0x4b442085cd0eba 0x183e43088490eaa)))) (q (q (q (w 0x212345c2450eb5 0x212603d82150766 0xf3c430c2df059d 0x52447bc3d511eb) (w 0x47400480570722 0x1d3c4238105004a 0x23e6307874b08ea 0x241c8834507a9)) (q (w 0x11c43a7874b0616 0x1dc00448fb88da 0xfd415e48fd8052 0xd1447e83d4857b) (w 0xd141e948fd820a 0x1d4447c88fd0922 0x23e6008860f11f6 0x14f247dc38f0849))) (q (q (w 0x23cc3a848ff8a1e 0x11d43a7801108e2 0x12241e7490191f2 0x23ce479874e9207) (w 0x109233ec6bb0cf9 0x23e4202884710e2 0x1aee30789010022 0xf3c438c4910209)) (q (w 0x11b43a8860f120b 0x542483c6bb0e9e 0x15403a87db8fb6 0xb14483874b10ee) (w 0x24043a5801107aa 0x80411a49078c1e 0x58441c81509213 0xe1c03c8843046a))))))) (q (q (q (q (q (q (w 0xaf4483887700aa 0x1aec3a7846d0ea2 0x1d2c00888f90c1e 0xdb442146bb9202) (w 0x110c210436d8e96 0x23e622182ae9087 0x1c3a480c4430835 0xf3c3074907851a)) (q (w 0xcdc1b6860f07de 0x243600a83d49217 0x216a487c3af055d 0x11b442dc74f121a) (w 0x242e307890b0ea2 0x1aec488c05502a9 0x44307890b1072 0x1d2c23a885a9217))) (q (q (w 0x21da42dc60f1216 0xf4a43bc74b00a2 0x11d443b490b802a 0x183c1c183870e9e) (w 0x44488491390b6 0x183c3a5836d1072 0xf4a488c9130d76 0x11d447949158582)) (q (w 0x17343ae48f39222 0x1ad42c78563122f 0x794113861d0bde 0x110c21080d90e6e) (w 0x1be43ad82af048a 0xf5c1fc83f707ea 0x1aec393812d0b8a 0x1d3c1c787591226)))) (q (q (q (w 0x183c42d891108ea 0x183c479801507a6 0x23ce1c888768c3b 0x11b423889118e9e) (w 0x183c42d861d0ea2 0x216e481841e8c3b 0x241c8834511e9 0x107a481c015004a)) (q (w 0xfbc1578913864a 0xe4448182c1079e 0x11d43a8874f01a6 0x943a5800908e2) (w 0x18743078015068a 0x24661c883d49207 0x12ea48dc9030c1e 0xe1c1578303094a))) (q (q (w 0x53c1ea81650726 0x1d3c23a874b00aa 0x2448186bb1236 0x2476307861d004a) (w 0x11b418882bd0ea1 0xaa430e860f080a 0xaf448c874e857b 0x24481860f123a)) (q (w 0x1d3a15ec61d004a 0x1543a584751236 0x9400482bd02aa 0x556008861d0d76) (w 0xaba15ec3d50e99 0xf3c307c3ef07ea 0x91411c87268c3b 0xb1c1ea46bb847a))))) (q (q (q (q (w 0x246603b80de9207 0x129440a84c50ea5 0x1be440083e30d76 0x1d54246811b0fda) (w 0x211c1848301020a 0x14443b874f0f4e 0x1d342398055008a 0xd1419b802502aa)) (q (w 0x174c3ab85d10eb6 0x23f2180c5cd0eba 0xc041e9849100a2 0x11b44884301868a) (w 0x21043a883d51003 0xc0619b83450602 0x21c240ac12504bd 0x1d441ea83d30832))) (q (q (w 0x1d3423a874f08e2 0x23f6180874b08ee 0xe441e789130c1d 0x23f400988470012) (w 0x1d3c2388751004a 0x1d2c23b874d08ea 0x183c1e943018602 0x24460bc873691fb)) (q (w 0x143448dc5070ea9 0x6cc2d6816f02f2 0x1b1c39187a7051a 0x13c39b870f0c1a) (w 0x31c2f785e5007e 0x1ad435b884501b2 0x1d5c3ae85630b1e 0x174c2e684210d76)))) (q (q (q (w 0xfe41fb86f90eb6 0xe3c3ac83d307ae 0xf5418081550b8a 0xdb41c588768bcb) (w 0x11dc20d874b068e 0x179618085e50e9a 0x1d441ea847111e5 0xd1a2f2c5e51082)) (q (w 0x21dc1c3836d86da 0x11cc3a6846d0ea2 0x1d3c23a874b0602 0x11cc3a683d50bca) (w 0xaba2f2c5e50e9e 0xf54172860d8752 0x1d2c1a385e50656 0x110c47e42e58602))) (q (q (w 0x11c423a87510e9e 0xdb2172c5e505ca 0x11cc3a5874f0882 0xb943a6884108ee) (w 0x211a172c3010bca 0xdb63a782e50026 0x23ba221c44111f1 0x1d3c1b6842106da)) (q (w 0x214c35f45e58602 0x1c9c2c68845826e 0x1aec3ac823b0ac6 0xf3c37c839300f2) (w 0x5542e284910236 0x1d742e8875b112e 0x21142c848538b9a 0x1be411d86bb0e4e)))))) (q (q (q (q (q (w 0x4141eb83f900ea 0x21dc3d388530926 0x225c3ad8757008a 0x5542e285d10ba6) (w 0x20e43a980550e46 0x11cc3a684750e96 0x4120aac3010bca 0x121c24683cf00ee)) (q (w 0x11cc3a6815510ee 0x1cda0aac5e508ea 0xf8c2c745e584f6 0x75c09281d4908b) (w 0x5541a182e483ab 0x11d41b641d78e96 0x11d43a7842103ae 0x1d2a0ebc30103ae))) (q (q (w 0x11043a784750686 0xb740eb832b055e 0x10920aac2e502aa 0xc0416388471002) (w 0x11c43a5846d0e9e 0x55442082e50ea2 0x1d4c24b875482ab 0xb9634684f883af)) (q (w 0x542180c84d0c29 0x1f6c11d432b82c2 0xdb608280750687 0x17be2f786c50b61) (w 0xa9c00088bd0c61 0x7740f188be8c2b 0x210610d85849003 0x7dc11d484d8b7e)))) (q (q (q (w 0x22f60fb828090a7 0x119a477c2df0599 0x120a232c465055a 0x19b4350446786ce) (w 0x23ce0b0812a8d43 0x108247cc38f079d 0xf4a226c44d060a 0xed42ab48fd87fa)) (q (w 0x247e1c4841f123b 0x48a490c11b10c5 0x244c21241e983d2 0x248e0fb855e9227) (w 0x1f52492c1ed0469 0x1f3c23f49278ac6 0x24ae44686d29253 0x10b4496c5c7081a))) (q (q (w 0xbe430a492f88da 0xb7426142f385e6 0x127c2ab493185ce 0x24d61fb83ce9267) (w 0x17be20685ef0cad 0x4aa32bc50f09e9 0x4fc0bfc00902fe 0x1efc2c849378296)) (q (w 0x623dfc4c907da 0xf5200cc061001e 0x173414e4939858a 0x24f636985c69277) (w 0x24fe207882b08fd 0x197c2a4866d0d59 0x1f163e2865e9283 0xc0c4a1c5250a05))))) (q (q (q (q (w 0x19ae350866a928b 0x14e2350c1f70ab1 0x8a24a3c4cb06c2 0x1b5c2e347f58fea) (w 0x1916322869f0daf 0x1eec23f469f8682 0xd5429c46518ca2 0x252621789288f77)) (q (w 0x12f24a5c18d1179 0x120a4a6c14309ba 0xfb423f494f86a2 0x171c36c865292a3) (w 0x254e21d89288db3 0x24f24aac1a3031d 0x1b1e36389578d92 0x10b449449598b56))) (q (q (w 0x18e631c82a692b7 0x11f24aec1070209 0x194a367c6cf0f9a 0x17b436d46538cda) (w 0x22137c5c704de 0x18bc30f47cd861a 0x22c12287f48c3f 0x2586009834692bf)) (q (w 0xf3a4b1c28d04d5 0x20ac240496587ae 0x15ce103857292cf 0x18c23f3c7e70b8d) (w 0x18c615386710d82 0x8e24b4c4c9095d 0x50c25e496b82ce 0x15e40f7855892db)))) (q (q (q (w 0x18ce31982a692df 0x25c625e80150599 0x13124b9c2c90989 0x189a3f0c4bb0fc2) (w 0x255e136862792ae 0x8d24bac21b04f5 0x94c11c45958b2a 0x25e6057841092ef)) (q (w 0xcfa480c3051201 0x13a231fc6d10c7e 0x18dc15344e982ca 0x157c10885848c6f) (w 0x66428f46d18aae 0x147e3de858a8333 0x1202367c6cf0b8d 0xa9a4bdc33d1112))) (q (q (w 0x222c241464b8c96 0x197e336865e9117 0x9aa336c0dd0849 0xfbc1e746278c4e) (w 0x140c015831092fb 0x1f3c240497f8a0a 0x171c495840e8f9f 0x260605781049257)) (q (w 0x1b4c3648659081e 0x8408246598b8e 0x1b4e158833e8d93 0x2132041c0710105) (w 0x201c3ee484d876a 0x201e236895a8fbb 0x215a49fc46d127d 0x177c000485782aa)))))))) (q (q (q (q (q (q (q (w 0x17862f080008bbf 0x48a000c5db0001 0x180c09145db8c02 0x180e30281228c03) (w 0x48a302c6070245 0x18d415341238c12 0x171e36d85c6854f 0x17d22f9c62f0be5)) (q (w 0x1b0433845f58c5e 0x1826360863a8c0f 0x2300c6c30c01 0x1acc30140018d66) (w 0x18be35986328c07 0x1812319c6950ce5 0x1a5415346058d2a 0x17fe33185fe854f))) (q (q (w 0x18da2efc6630bbd 0x18b430d46358cc6 0x178631685e08c37 0x22a225bc165096d) (w 0x67c095462d8542 0x18ee44686408c6f 0x8ea331c0b912c5 0x1e42ac46718022)) (q (w 0x133c3e94673872e 0x141a144cd899a 0x1ace0cf829c8d2b 0x22ea360c16104bd) (w 0x103a361c00700ee 0x14f236dc5af0f62 0x98c27c47b18fce 0x256e42a83409153)))) (q (q (q (w 0x157a48ec3a91239 0x9ea4b1c5590756 0x20cc2084983818a 0xa3421a80b90b62) (w 0x261e3f38538930b 0xcf24c4c5e10ced 0x8c0c846458c8a 0x26361ba855a9317)) (q (w 0x1ec24c7c7c50821 0xb2c00447b18a1e 0x2bc1ba841e9323 0x26561c983d49327) (w 0x10324cbc2cb07a9 0x217c33d49998c76 0x20ce419840e9337 0x2676356865f081d))) (q (q (w 0x17ba4cfc6c70b5d 0x16ba4d0c50f05ee 0x20ce14680b91066 0x10342a484f10b55) (w 0x20941a044f190be 0x198c2a2840e9347 0x68c29849a58b5e 0x140c4d4c50b134f)) (q (w 0x26b604583c49357 0x163a4d7c0110011 0xacc17945e78bce 0x18d434249b1856e) (w 0x26d646285489367 0x66c28e86350d25 0x180434184d48337 0x1a4e4c484988a3b))))) (q (q (q (q (w 0x224dbc0d90841 0x26e620c802112c2 0x20ca4ddc0170151 0x145c3e94833886a) (w 0x143c29c49bd8a32 0x26ae18489aa937f 0x26924e0c375079d 0x1a524d2c4350172)) (q (w 0x97432d469580f2 0x25064a0840c9387 0x40407e806f0101 0x271600983d48203) (w 0xdfa496c2f71259 0xd54367437f8c96 0x13560ae84d4938f 0x272622e845f055d))) (q (q (w 0x10324e5c4950a9d 0x143c2d549cd86ea 0x274615883d2939f 0x140a4e9c49f0da1) (w 0x15cc2c849d5893e 0x15ec1c285568ae7 0x15ce2b9858a8af7 0x15624ebc2c10985)) (q (w 0xc6c19d49d98afa 0x1a41c0431b863e 0x163a1c0c3c3078e 0x79a26ac58b09aa) (w 0x198421f49db8446 0x19d424c443f8c5e 0x148418285028cc3 0x277e1c8800893bb)))) (q (q (q (w 0x14e429f83230331 0x178c34343238992 0x278e16083ca93c3 0x27962d7881f08fd) (w 0x4124e7c563139d 0xc3c21049e781b2 0x27ae108858093d3 0x12f2041c0830151)) (q (w 0x8d24f6c4c505c2 0xc944bf49ef901e 0xf4a4f8c49f13aa 0x8340ff49f38596) (w 0x27de14089f584fa 0x6344fcc0cb04f9 0x108403b839893f7 0x27fe03a823493fb))) (q (q (w 0xf0a4e6c2f11399 0x1e43614a01856a 0x280e28b85388d87 0xc4c210434d869a) (w 0x281e14a812a940b 0x112e227844b055d 0x140c2858331134d 0xb0e16183d2934f)) (q (w 0x53a4d9c9b309ad 0x282625e84bb002a 0x8ec11c820b0401 0xf4a506c14d1417) (w 0x148428146d38da6 0xfec1f882ae941f 0x14a4013818e87e3 0x12ea508c5030a16)))))) (q (q (q (q (q (w 0xf6423e44df89be 0x27f420d4a13886e 0x285612b812a93fb 0x7fa4a1c3051285) (w 0x285e13c827d00ea 0x286636a825d0a91 0x8ea50dc4c70975 0x9440954a1d83ea)) (q (w 0x11fc4158410943f 0x288e1bc8a009443 0x16542ac46d98db2 0x28961ca855e8b2b) (w 0x106a513c66b0901 0x9ea514c331064e 0xd544df4a2b83ee 0x15e40f8855a937f))) (q (q (w 0x28be453827c945b 0x2692339c6730aad 0xb1425d49a5851a 0x28ce1d387de9463) (w 0x26b251ac303055d 0x19ac29e49ad87c2 0x28e62258420946f 0x77e2b581df0a95)) (q (w 0xf141e1800d0575 0xaee16283d2801b 0xc3451dc0230a15 0x28ce1d78a32947b) (w 0x283a51fc2bf068d 0x1dc4dc4a0f8606 0x26e618487df0842 0x118a3dec7bd08fd)))) (q (q (q (w 0x4cc2584a418556 0x440a74a43899e 0x18d43588570948b 0x292626384c2948f) (w 0x82610483a3148d 0x155a525c393079d 0x8242d545778aee 0xc0c1a342098b62)) (q (w 0x233e1b588ce949b 0x100615482ad0801 0x1832527c1fb0501 0x1f242c8460d864a) (w 0x1ac631a86b08f93 0x13ea528c3df0905 0xb24261417b82f6 0xe9c1cd4a53829a))) (q (q (w 0x295e03b893894ab 0x296625d82e90fc1 0x137a28fc51f0905 0x19ac29f4a5b857e) (w 0xf1252ec36708ce 0xde41e14a5f86f2 0x298e406827a94c3 0x9b246ac7c711a9)) (q (w 0x186c31c4a65905a 0x191c34741e783ce 0x1a3e4da864e8c37 0x26d61b38a3708cd) (w 0x279251bc43b13c9 0x179a533c43b021a 0x5a42764a698ac6 0x15b44de4a6b85d2))))) (q (q (q (q (w 0x91c2c849bd8ade 0x2e4207424789a6 0x1f8624f87e089a7 0x16cc2c281290a61) (w 0x29b621d862a8b67 0x22537c18704f9 0xfe41e94a718182 0xf541a2842494e7)) (q (w 0xac44454a758722 0x11c41e783d507ae 0x29e60c4828094ef 0x16c253dc49f0a15) (w 0x6341404a7d851a 0xa4c147812a94ff 0x116422a82ae9503 0x2a1606c84249507))) (q (q (w 0x2a1e13e820d0501 0x286a544c42f127d 0xe9c2ab4a1b892a 0xa5c13e4a8b8762) (w 0x2a3e0c4827c951b 0x106a548c49f1515 0x12f220dc42100ee 0x193445c4a93827e)) (q (w 0x11fc415840c9173 0xad44ad8a229057 0x1414193831092b7 0xcf254ac50b1447) (w 0x1ac42b94a979112 0x1ac60fd827a8ae7 0x26a64ea849f1351 0x2a660f885790ab1)))) (q (q (q (w 0xf4a54dc5890b55 0x4fc0de4a9d8026 0x9f403a8278953f 0xabc1d7841e9543) (w 0xdbe1b783469547 0x12d4353c6a70a91 0x2a9e2b0859e954b 0xa72180c3010369)) (q (w 0x29541e94aa9841a 0x155c10881fc9557 0x94c0904aad8abe 0x2ac628a85ac955f) (w 0x157a559c39111ed 0x2ad61c785570422 0xe3c55a81fd0abd 0x2ade0c389f6956b))) (q (q (w 0xf3c48982df1545 0x244c5514ab987aa 0x2aee0a482389547 0x12ec2628165029d) (w 0x240c1d383d2957b 0x255428142c7858e 0xb1426249558a16 0x2b0634684fa957f)) (q (w 0x2af2561c2c1055d 0x5844844ac5858a 0x24265058151024e 0x4c609c8131117d) (w 0x158425a899b0b5d 0x266e2af855b092a 0x1532563c1c70dc1 0x14342834ac983ca))))))) (q (q (q (q (q (q (w 0xc2c0044acb85e2 0x2b36462854c8617 0x89a567c8510361 0xb841e94ad183ca) (w 0x4c4304ad385d2 0x14c2430c3d5079e 0x445054ad58356 0xf5c4e84ad79212)) (q (w 0x4400984c495b3 0xf3c1608aa295b7 0x11442104aa387aa 0xea42104add818e) (w 0x16b256fc66d0732 0xea41cc46cb8d96 0x2b8e25284c495c3 0x179e2b183ed0bcd))) (q (q (w 0xa7c0ee828704d1 0xb401788be95cb 0x1414193850a805b 0xc9e15a833e805f) (w 0x6da573c3590a7d 0x21e439346118c22 0x2ba6403874e90f3 0xd5454bca970905)) (q (w 0x210e182884295d7 0x11fa576c0c50209 0x148c2824aef8876 0x2bce1aa833c95e3) (w 0x2bd629c83550e95 0x9f257bc0d904f9 0x2b56017850515aa 0x18fa473c8e70b8d)))) (q (q (q (w 0x259c208463f856a 0xa024b3c5c5085e 0x18ec19e4af981b2 0x2bee2e284110c77) (w 0x24fa57ec8230d59 0x844d74aff87be 0x35413e49af837a 0x2c0e55089ae9603)) (q (w 0xea41cd4b0584fa 0x181c24e4417882e 0x1b2e365858c960f 0x8ea584c17d0255) (w 0x13243654b0b828e 0x258c40746cb8a1e 0x2c3e3ac8b0d8ab2 0x1b24588c04f0011))) (q (q (w 0x7e415081130e46 0x214c11d87370536 0x1b1453687508d93 0x152c08286a50236) (w 0xa0c11d81db04e6 0xa4c3878a6d8ac6 0x6f439182a10e6e 0x16843648759092e)) (q (w 0x6940cf875b0ea6 0x5440246c98256 0x35421d800914d2 0xa4c140870f01a2) (w 0x26ba534c19f0506 0x44c39181050182 0x29a439b829b0542 0x1b2c3ab85d30ea2))))) (q (q (q (q (w 0xa0c3a985a10ac6 0x4ac0d2819f0eb6 0x1b241178b0d0eb2 0x12842d0823d049e) (w 0x219a14dc21309de 0x1b260de8187009e 0x44c365c04f0c2d 0x1c9c456829f053a)) (q (w 0x84c2d0829b10f2 0x13c0a981bc8537 0x21e4095819f034a 0x84c14d825304ae) (w 0x13c55080088537 0x1cdc43c8b090092 0xf32534c727053e 0xbdc3a6874f0722))) (q (q (w 0xcfc19e82b1056a 0x10ec2408665110e 0x41c08980a10e1e 0x24843a883570d92) (w 0x10c43d80090dc6 0x17140de8187009e 0x1c9c14f873710f2 0xbdc3a743cd82ce)) (q (w 0xf361e687528d93 0x259e17b835712cd 0x21e4589c0491621 0x29a410587f7162b) (w 0x1c9c14f8737079a 0x174c3a843cd8536 0xf3c3a683df0fef 0x163c26483d70eae)))) (q (q (q (w 0x152c35286b50b1a 0x1e43ac8563092e 0x1d4c11e81db03f2 0x8ec1e682530eb6) (w 0x158c4194a69879a 0x2c663ac8379162f 0x1d4421d83570901 0x46408d870f0dc6)) (q (w 0x21dc08281070226 0x125c2a586ad1046 0x1cdc42987590ac6 0x171458987230542) (w 0x153421a899c9637 0x3143ac874f0e1e 0x2bc2e2885301b2 0x152c4e18410933b))) (q (q (w 0x158c24b82f7086a 0x3143ac874f0e1e 0xa8439b885301b2 0x171443b8b130e46) (w 0x8ec0ed8b1b015e 0xf34129875b14d2 0x1dc58943cd8ea6 0x8bc58649c3820a)) (q (w 0x158c3ac85870b42 0x9641058b0c94d3 0x16842b1875914d2 0xf340b084ef0942) (w 0x13c0a94a698b0e 0xf340b08b1b90f2 0xad41bc8aa4963b 0x174c32b8756954b)))))) (q (q (q (q (q (w 0x10b435587510d1a 0x25062e289410a92 0xdd41ea890d11e9 0x125c552874d1282) (w 0xbdc19b812d0ea6 0x1d4405c896691eb 0x46408d870f0dc6 0x2c3a486c1070226)) (q (w 0x2c74117858711ea 0x13bc2508a69079a 0x1ef42c748f58b42 0x14402a81508f7b) (w 0x58447a874b1283 0x51c39148f5879a 0x2c7e1ef874c954b 0xa341c88a6794ce))) (q (q (w 0x1cdc387875100f6 0x9dc089811b0136 0x10c06988830dc6 0x440a881bb1626) (w 0x2c7411788f50e9e 0x58414d85c514d2 0x94c58d429b879a 0xf340b0829b0eb6)) (q (w 0xf361ab897a8537 0x10c38786e3021a 0x2c24439827d0526 0x4ac0a5829f0e6e) (w 0x94c12a88790e4e 0x179247ac1610b8a 0x96414f820b0426 0x67c13d42598e4e)))) (q (q (q (w 0x1c8c15087370502 0x92c11781490256 0x185a12cc16104b2 0x21e4393814b053e) (w 0x21cc15087368bcb 0x29a60a4814d0e46 0x52c14f88730e6d 0x29a653488790e4e)) (q (w 0xa0458dc0790849 0xcf417882f70e9e 0xd5c2408665110e 0x10ec43d81bb1626) (w 0x1cdc38786e30ea2 0x41c08981190236 0x21e439385e5053e 0x179614d8a690b8a))) (q (q (w 0x17141ab82f712f5 0x1794129825892f7 0x1cda2f2c29b14d2 0x1c8c11d82a103ea) (w 0x1d2c43d805510ee 0x2c863fe8736963b 0xa0413d817d1155 0xe62455cb1300f2)) (q (w 0x15c36189f310a6 0x10841d488ab10f2 0x7e425248ab884a 0x1c8c58984c50476) (w 0x2c8e14f82a10e4e 0x21e40fb86d30731 0x8c02483a90502 0x22ac2128421000e))))) (q (q (q (q (w 0xac41788b230e6e 0x25ec19f833d0e9e 0x120433288870206 0x10ec58e833706ae) (w 0x28438786e30ea2 0x41c08981190236 0xa6c27785a10b8a 0x27b416648ab8bca)) (q (w 0x2c964398104963b 0x214c25284c50026 0xa6c2f288ab09de 0x1b2e36588788537) (w 0xa6e45587370536 0x2c9e11d80750209 0xa8439387231626 0x1794455829b053e))) (q (q (w 0x17962b187588537 0x8bc00888730501 0xdd41bc82bc9157 0x21cc4ce874f0026) (w 0x76c429875901b2 0xf4c53342bd8476 0x41408d80a10ea2 0x1714009803f0dc6)) (q (w 0x9f4149870f0506 0x214c3ac8563057a 0x61445582530eb6 0x92c095829b0eaa) (w 0xa8439b8879049e 0x1254536499d8e46 0x267400480250a12 0x9f414981ab0e1e)))) (q (q (q (w 0x1d640fa8563057a 0x61445588530476 0x93c39b812b0eb6 0x21e4150824b04a6) (w 0xaf614d87550e46 0x1d443a7811b1105 0x163a284c43b086a 0x221c3d986d3163e)) (q (w 0xd5c24086650cd2 0x41c08d80a10ea2 0x142411e85c5020a 0x1b8c02a874b1626) (w 0x1c3a4cec2bd0086 0x13124cec99d0d52 0x1d4c12c8a67893e 0xcfc3a682b1056a))) (q (q (w 0x120433288870da6 0x1c3c3a8850906ae 0x41c089811b0142 0x26742b18759020a) (w 0x1d2c14d87550b8a 0x10c3718b1300aa 0x1d3212cc587057a 0x54a4cec753056a)) (q (w 0x6f4178850911ea 0xa4c0d288a70e1e 0x1cdc4908aa10ea2 0x1c9c095829f0302) (w 0x1d6c129825504ae 0x13c589874b04b2 0xa6c3aa82bd00aa 0x96624f84bc82a7))))))))) (q (q (q (q (q (q (q (q (w 0x4ac14f824b0e4d 0xa6e0c481810e6e 0x1d3415a899b1631 0x1d2c2e284a710c2) (w 0x8ec096828d086a 0x1d4a284c29f0e4e 0x1d6c11d850914d2 0x1d3c14f872704a6)) (q (w 0x1dc06988670e1e 0x2c4c08180750182 0x54c02a804f0092 0x84c13c4153857a) (w 0x1d442178afa857b 0x1d3c3ab85cd06b2 0x30406985cb0e1e 0xe443a74509815e))) (q (q (w 0x1ffc1ef842f0e9a 0x44c57584810e1e 0x17340828751020e 0x171419e88870cca) (w 0x219e178874b06b2 0x142443385cb0ead 0xa6c293850705e2 0x94c127812b0eb6)) (q (w 0x2c4c0a9875d0496 0x10c37180550e96 0x59c0b081bc8537 0xa5447ac12b0a13) (w 0x1cdc0c48aa10426 0x2c4c14d8727053e 0x1d3214dc1530eba 0x153c1ba8379132e)))) (q (q (q (w 0x10bc208865b04ba 0x1d4424a84a305e2 0x1d642e685050a0e 0x76c0fb874f0e1e) (w 0x2bc43980d9018a 0x149c14a827d04f2 0x93c39b812b030a 0x1c8c43c82a10496)) (q (w 0x54c3ae85c50536 0xc942c085c28537 0x258218ac315055a 0x259c01b874b065e) (w 0x1b8c0ea810d035a 0x1d3c3878315007e 0x21cc06a80d9018a 0xa543aa827d015e))) (q (q (w 0xde2e687510b96 0xf4c332863f0e99 0xd5440287530906 0x4c56d81070142) (w 0x60c082800910ee 0x1d6c2e2803704ea 0x92c127812b04a6 0x172c3ab85cd0ea2)) (q (w 0x12940fa81530eba 0x7d4589829b03ee 0x6b60088872806f 0xa5401b823b04f6) (w 0x93c09581530eba 0x10bc51340378496 0x1d441b3810d0a7a 0xfc2e686e30f4e))))) (q (q (q (q (w 0x314581874f0e1e 0x1d5c13e887301b2 0x143429581a3034e 0x1d742e28295006e) (w 0x92c127812b02a6 0x75633c84b0806f 0x14fc31a81c90245 0x13dc27d8367063a)) (q (w 0x153c08c82650dc6 0xf942b383751386 0x16442c687ff07d2 0x238c46286970d6a) (w 0x125c258867b0cf2 0x99626482a10e46 0x12cc24182b11005 0x1b8c33c882306ce))) (q (q (w 0x46405086b50d7a 0x15844e1858d020e 0x9943ac85590abe 0x5243a984a10992) (w 0x8f42e2823b025a 0x94c3ad829b0eaa 0x92c127812b032a 0x17343a882a10e46)) (q (w 0x54c3ae85cb0eae 0x219c212874e832b 0x10c3a586e3121a 0x1d403c810500aa) (w 0x172c3ab81951626 0xa6c3aa81530eba 0xa8439182530eb6 0x2c8a01bc0370e6e)))) (q (q (q (w 0x1d620cac753163a 0xde457f42658abe 0xc764bd887a862b 0xc72197c295142d) (w 0x1c3c3718751085e 0x41c08981190236 0xc7601b829b0eaa 0x14ae393829f0d95)) (q (w 0x14aa2c0c04f10e5 0xe5a18ec037063a 0xc743a7452b8752 0x18fe0fd8b12863b) (w 0x185c1ca809b00f5 0x21e431f804f1626 0xa7c39b831d01b2 0x1d4a31fc0370e4e))) (q (q (w 0xcfc15882b5097e 0xf7c2418665110e 0x1ec1ab83910e9a 0x41c04d875104e2) (w 0x248437181bd0eb6 0x95c0b581610c2e 0x2c4c021887b02ce 0x84c14a812b009e)) (q (w 0x21e40a9875d0b8a 0xa7c39b831d01b2 0x18fc25280370e4e 0x1e4458409b8536) (w 0x9ec0c3820b03fe 0x36431f809b04fa 0x1c9c14f8737063a 0xde14d803710f2)))))) (q (q (q (q (q (w 0x1b0a04dc3d3072d 0x25ea0a9c281030a 0x149c2824257885e 0xaf218ec1810537) (w 0xd9c3b442bd8416 0x10bc39044bf86ae 0x21cc39e4617885a 0x196e4cb88608c7f)) (q (w 0x97a33dc38f01bd 0x15a365c12107ee 0x2502390c8610292 0x29a443047699272) (w 0x1dc11d81610ed2 0x2612401c00900ea 0x10d448b480585ee 0x1c7c1f686f290cf))) (q (q (w 0x1e0c1f686fe921b 0x200e01088029283 0x222a4b3c3590f7d 0x1d72445c5c506ae) (w 0xfb4216875b0b92 0x120401b86f90e9e 0x222c36988870cca 0x41408385c506ae)) (q (w 0xf3c1e982b10722 0x10c371874b0ea2 0x2616024800900aa 0x1d2a4cdc0430dc5) (w 0x1e41ea82b11116 0xf5c08381490476 0x3fc2e58460944f 0x84c4b380390eae)))) (q (q (q (w 0x1d4c12f875b0252 0xaa409086f90e96 0xdc11e85c50806 0xe1c1c88105020e) (w 0x1e411d816100e6 0x414513859b10c2 0x1d4402480550086 0x12400489851336)) (q (w 0x2c5c3ae49679006 0x1d6a4c2c5c50b9a 0x1d3c4c28a278ba2 0x292c1ba83910eb2) (w 0x45c3878871079e 0x124004873712ce 0x200e5908803020a 0x200e401804f1641))) (q (q (w 0x1cdc4b3c29f0e4d 0xf5c158888a930b 0x126a536c3cf07aa 0x2bee2f18aeb8cee) (w 0x41257fc2f70675 0xe4c47b4b038182 0x2c664018984962f 0x2c64594c8631625)) (q (w 0x212642483ce9657 0x13c00483911161 0x22c60c4818701b2 0x7d41e7859b04b5) (w 0x13c00480371092 0x19722cdcb19030e 0x268e20682b11346 0x1ae413d893b0241))))) (q (q (q (q (w 0x5f44cd8059006e 0x13c004859b00f2 0x96a2cdcb19030e 0x4843ec8b0b0ba2) (w 0x61c4cd8059006e 0x166e58c859b04ea 0x1d3c3ae842d12f5 0x96c3a8887b0b92)) (q (w 0x2450e8755006e 0x166c08b804f0376 0x6240c3899b020e 0x2c645948b191162) (w 0x21ec53687508b37 0x143908a1c92f7 0x96c1fb897a94db 0x266c02c83cf14da))) (q (q (w 0x1545958049020e 0x96e01b8b131632 0x96c4bdc0790501 0x2c642cd8b1301a2) (w 0xaec2ce8a3084b7 0x21e44558b188b37 0x174409048ab84b6 0xdc128812b0526)) (q (w 0x10b42f34a3190f2 0x1d4440e87590eb6 0x8f409086f90e9e 0x179e1418261006e) (w 0x179c536c1171275 0xec518825f024a 0xe9c1e980130012 0x82c50e88530736)))) (q (q (q (w 0x8ec58c8273020a 0x28c612d8879006e 0x174412f81251275 0xdc11d820b022e) (w 0xfc0044b2b90f2 0x2a5a597c03b165b 0x1b8c3a8887706ae 0x2bf42a64a978b8a)) (q (w 0xf4c1eb8a9695fb 0xbc401280090026 0x2cac09080f50842 0x2cbc08281071462) (w 0xdc50e823b04e6 0x28c612d88791632 0x4842f38293143d 0x19b42488879006e))) (q (q (w 0xf540098009004a 0x4145978a31079e 0x2c6450e885304e6 0x96c43c823b0416) (w 0x28c60b5825e8bcf 0x1440098aab0cb5 0x9f254bc0090cb7 0x2c6445585e70206)) (q (w 0x35406c8a969557 0x28744298aab020a 0x2c6412d88791156 0x8c00980089157) (w 0x1c82555c3d5152f 0x21240b08769022a 0x34443181f5143a 0x1c865558005000e))))))) (q (q (q (q (q (q (w 0x54c3b4c6b90255 0x28740b0887903ea 0x21e4455872101a2 0x54e01b8b1904b6) (w 0xfec0d0844b01fd 0xdc12f812b0d96 0x11fc2b18afc87f7 0x1d443ac875d0eb6)) (q (w 0x3fc21384510b8a 0x45c20182a90072 0x183a01cc3d7020e 0x64401c81211086) (w 0x2041fd812504a2 0x179c1cd81db0416 0x441d388530476 0x2cbc54b800907a6))) (q (q (w 0x1c841ba81050046 0x2c6412d88791156 0x2201cc153006e 0xe406a82750ce2) (w 0x2c6443c88ab02a6 0x26641a0403984b6 0x10ec3c241538b8a 0x1daa12dc6170e2a)) (q (w 0x194452f43fb91d2 0x185e24b872c8bcf 0x95a328c8631629 0x62454a4257821a) (w 0x1c862b0898c8e2b 0x11a23b5c55b0eb1 0x1a72421c2a90556 0x43c4da425b84b6)))) (q (q (q (w 0xdcc157469d87da 0x604578437386e2 0x7e40f6812b0946 0xc3c06684209093) (w 0x14140158502819b 0x23a61aa84809157 0x49428480230325 0xf0c42a833a8327)) (q (w 0x80c03389da931b 0x11d417b86449333 0x26d617b84108c8b 0x12ba4edc0cf083d) (w 0x143c4c346a78d4e 0x5ac17484ec930f 0x5e427b4a958b3a 0xba416f87b8952f))) (q (q (w 0x2aae27084bc85d3 0x4940c084ed1411 0xb34002839695fb 0x2cae41381b49633) (w 0xaba598c5990471 0x1b5a599c52109b6 0x263a3ebc4970fae 0x29a150c2a10172)) (q (w 0xf8c37a498f806e 0xb9c2764b358e66 0xf7c1f1870085cf 0x1c241f0878e966f) (w 0xfb437e4b39966e 0x1e410046fd8ee6 0x8e22a9c2110aa6 0x15d43ac4b3b827a))))) (q (q (q (q (w 0x2ce437e87788aeb 0x1bec1f0875e8dfb 0xf3c2a982349673 0x12403c80088aa7) (w 0x2cf602783cf046a 0x13a259fc0230379 0x154c0a4859f05c2 0xe42e783d30472)) (q (w 0xfb41f0875b0e9a 0xb861eb86f90ea2 0xf8c3a688031679 0xb842e886f90eb6) (w 0x2c844b3826107ae 0x1c441042e184c2 0x1c458944e9931e 0x16bc40f88848aa7))) (q (q (w 0x158421d828d06ce 0x173c2cf875d0eae 0x1d341ef875b0b92 0xaa417682e311fa) (w 0x1c3c2a980a9002e 0x46408987510dc6 0x4f40a384e9020e 0xf5c3938239046a)) (q (w 0xa7c1708b21006e 0x1bc589429f84c2 0x2c8408d898f020a 0xb8413083d7053e) (w 0xb8609f812a853f 0x96a274c1610ed1 0x26ca2a9c427083e 0x1dc20b47698566)))) (q (q (q (w 0x200e06988f0882f 0x284a442c47314bd 0x1450648f188de 0x1b6623a86d8931f) (w 0x26323b4c2b50ed1 0x284365498d88ee 0x26b623789ac8d97 0x2bca239c47314c1)) (q (w 0x11c447449b388e2 0x28360038ab691d3 0x24b24e3c471138d 0x11dc4ad492d88ea) (w 0xad41ab833e92b7 0x258c46e4a1388de 0x297e0a38a0a91bb 0x1fbe23985630fdd))) (q (q (w 0x107a530c3791511 0x127c4b84ab7884e 0x125c25849718f72 0x2cf6411847e95e7) (w 0x2d063b783570de1 0x2d0e36f83570e21 0x1543a583571335 0x266e1308b210fee)) (q (w 0x10b44e187ed0e9d 0x120c23e8107084e 0x984590829f0b8a 0x1d4c500874a9387) (w 0xe40a480550e9a 0xdd403c82350476 0x984590829f0b8a 0x158c3b54a0192ce)))))) (q (q (q (q (q (w 0xdc12f858f042e 0x4f44248235047a 0x984590829f0292 0x163a424c75b12ce) (w 0x8ec11e81f90bca 0x1ecc50088490472 0x270c33286690c9a 0x172c3a8875b0eba)) (q (w 0x259c14f85d30b9e 0xbdc4ad45e59336 0x1d2c457874f1093 0x1d2a4adc75500aa) (w 0x22ba424c0551092 0x1c424874f01a6 0xf0c1ba85e50eaa 0x266c19f86431096))) (q (q (w 0x2c8402a874b056a 0x21262e2829f04c2 0x21243ac81f90abd 0x190c42583c306ea) (w 0x1d4c25082b5067e 0x266c4b3829f0b8a 0x2c8402a874b0bca 0x12944f6484984c2)) (q (w 0x2c8c11d82cd03f2 0xee402a88490292 0x259c00282611642 0x15447b45e58bca) (w 0x8d411c80790292 0x142f2874d0072 0x2c4c1308b2112ce 0x8d22f2c2611642)))) (q (q (q (w 0x1e447b420d841a 0x212601c82350012 0x266e3b782b50f2d 0x28da4e1c2cf07a5) (w 0x1dc2af4a018b8a 0x2c4c0fc823a946f 0x7bc0fc817e9647 0x2d162e8875082ff)) (q (w 0xcfc44386650ff6 0x1d4c37c874d056a 0x8d40a480370072 0x259c14f85c50476) (w 0x1d2c02186e306b2 0x1fee1308b2100aa 0x2d1e3ae850f09ed 0x1d4c0a48b311129))) (q (q (w 0x29dc158874d056a 0x41c2e887511116 0xd644b3829f020a 0x1543a580430dc6) (w 0x1d5c3fd807900ea 0x9845908b130bca 0xcfc42a84728ff7 0x60409548558e9e)) (q (w 0x1d44ad87589663 0x2c4c02481f900f2 0x51c43f89ae92b7 0xe411a823900ea) (w 0x2d2603a8b1290ff 0xad45a5c0550e95 0x164435a86790966 0x29a411e87530992))))) (q (q (q (q (w 0xa7c11d8235025a 0x21fc3a68b490eb6 0x2c843fd85e50eae 0x1c3a43fc96704c2) (w 0x109442a4b498216 0x12f444a85010562 0x1d3412f816b0326 0xdc01c820b00f2)) (q (w 0x2c8c11c823b0eb2 0x2c4c4b3829f0b8a 0x1d2c02186e306b2 0x1d5c0de887f00aa) (w 0x98459087fb0bca 0x24c016805c8327 0x16441238089040e 0x1ecc38786f90b16))) (q (q (w 0x190c08b811b0be6 0xcfc42b87510c92 0x13243a682b51116 0xa7c2e287531092) (w 0x1543a5835912ce 0x41408382611642 0xb40a48192805b 0x13c02480630dc6)) (q (w 0x1d6c43f8b130086 0x259c13087571642 0x13b2016c7fb0bca 0xf1a0c9c4bd13da) (w 0x171415a84c91172 0x16464ff8104848f 0x63a2f2c5550945 0x1fee28285030056)))) (q (q (q (w 0x2226bc9e109ad 0x288242ac239028e 0xd645a54857885e 0x1ff402187fd0dc6) (w 0x1ba41ac876290ff 0x27fe146862a9173 0x2886282802f0a61 0xb40df829f0f69)) (q (w 0x2c4c3fe47b590fe 0x259c14f895a90ff 0x1d3425281950ffa 0x1ff402a89670476) (w 0x256e58e84c4832b 0x259c3fe85991129 0xac44458b44963b 0x72c371829f163a))) (q (q (w 0x93409580550e96 0x41c3fe802d02ce 0xa7e4b3887f164e 0x65414f84a30a09) (w 0x140d3819d0072 0x934095823b03f2 0x259c016887f02ce 0xa7e2e88aae832b)) (q (w 0xb43ad81b90329 0x6e411c41958ffa 0x21fe3fe802d12ce 0xbdc2094195832a) (w 0x8ec0a48752955f 0x97c3da820b0992 0x21fc11e803702ce 0x161c3fe802d12ce)))))))) (q (q (q (q (q (q (q (w 0xbdc27d4195832a 0x215e2e288568f6b 0x1d7243fc0390469 0x7b411d4b1d8b96) (w 0x4ac4b38b130372 0x6543ab81cf039a 0x2c32016c02d0ffa 0x1164307419583ee)) (q (w 0x259e2648ae68ffb 0x160a586c1eb0255 0x10d43c14b4d8756 0x158c3994b4f8e3e) (w 0x1ca659a872896a3 0x9ea59ac4c90b19 0x2c1258dc0db1636 0xa4c13e4b058312))) (q (q (w 0x176447f4b53961a 0x2d4c14045d991da 0x9de064827696a7 0x2d560a08b0d0469) (w 0x243a2e2c5c512a1 0x243e1e783d505be 0x22124a8c35911fd 0xb2c2614b5787c6)) (q (w 0x4411c4b598942 0x17661ac85d896b7 0x2ada5aec2f10849 0x50c5864ab786ea) (w 0x18aa5afc2350472 0x1c842d746c78d8e 0x197c3628721881e 0x18aa5b0c7c30f8e)))) (q (q (q (w 0x26ba40fc47f103e 0x22c3e54b6381b6 0x8a23e5c24507c6 0xaf447a422983ca) (w 0x287e1268a1e91eb 0x1a825b2c29104f5 0x42c36e497592ea 0xb45684b67821a)) (q (w 0x6cc413833c95a3 0x2b3e56785c6904f 0x1b5a55cc38f1571 0xb43134b69805a) (w 0x142c2f282808c4f 0x179633680dd031a 0xa6a336c1f113b1 0xec4407429b830a))) (q (q (w 0x78e0f1822c8763 0x1d5a564c3791591 0x4dc3c94b6b8f4e 0x1e4e0da88090e5e) (w 0x28525b6c50f152d 0x7dc2ad425584aa 0x2dbe03c83ce942b 0x1ec240ac1291029)) (q (w 0x29942084b7186b2 0x2dce21b863494cb 0x280a5bac10715d9 0x10dc31c4a0386b6) (w 0xc3c2854b778872 0x2dee0ca87f096f3 0x2dca4a7c3e9129d 0x53411c4b738872))))) (q (q (q (q (w 0x2dfe0b885e296fb 0x178a54dca9b08f9 0x14645c0c243047e 0x64c0b58aba8a33) (w 0x9f25c1c81b0292 0x3240044b85818a 0x31408b8104970f 0x2e2e064827a9713)) (q (w 0x12025c6c68d09ed 0xc2420d4b8f885a 0x179618785e49723 0x214a4b0c30912c1) (w 0xb43e34b938022 0x2aae09f8aaa972b 0x2e362878b8d16d1 0x73c5cbc1cd0255))) (q (q (w 0x148418185069733 0x157c4b183969737 0x16c42798410973b 0x217c4468720973f) (w 0x2e3e1b38b8e8e43 0x189a5d0c42f09a5 0xa242ed4ba383ca 0x2e961aa87be8513)) (q (w 0x2e9e016842f0f9d 0x12c425a82d509b1 0x90c0978226896b 0x2eae24e84b09753) (w 0x239a5d6c3e908f9 0x1262473c02d02f2 0x2a5a2edc5db0c0e 0x69c28345118a22)))) (q (q (q (w 0x5e41344baf833a 0x2ece24b854e9763 0x27624b6c16b12d9 0x238c27d4bb583de) (w 0x23825dbc497127a 0x2ba43ae48e185ee 0x1e94216878295d3 0x27e60c389f89773)) (q (w 0x12041ef83570ed9 0x1acc1404bbb88fe 0x14a428346b384f6 0x230e15a88c28a53) (w 0x62413e8aa90501 0x14a60c28528977b 0x1bba5dfc2f70ea9 0x2eee5dd847f07be))) (q (q (w 0x2f0638f8b4314a1 0x10ec3d28b4114a1 0x1bb2528cbbb1782 0x12fe25f86e506aa) (w 0x1b9613e81ab1551 0x1d825ddc3e10df1 0x11fc241842d06ae 0x267e216899e9783)) (q (w 0x2bc2345c68b0df1 0x1ee43ac4bc3830a 0xa54148812a978b 0x213e09b884e8523) (w 0x25220eac1d50cc9 0xd543e8494987be 0x2f261878506978f 0x1b9e378842d0dcd)))))) (q (q (q (q (q (w 0xc9a378c8e90ead 0x189a595c1371656 0x50c11c4bcb83b6 0x16bc190819a979b) (w 0x2c345b2419b8b56 0x2cf43094bcf8256 0x2cf6108812a8c27 0x2e2a5d5c6071755)) (q (w 0x17dc05f4b8b83ea 0x53400440018002 0xd445d640bf8942 0x2eb603f80a68bef) (w 0x2f460f283790a9d 0x1dfe3ce842d0efd 0x3e614c81a901f1 0x6a605d80bd0bbd))) (q (q (w 0x9225e9c81d0e1d 0xdd421146218c42 0x2f56217870e8847 0x4aa5ebc2e30155) (w 0x4dc579419d833a 0x102e205854e95e7 0x1e663a181790f31 0x1d0a041c0830469)) (q (w 0xc3c0044ac7958e 0x2f6e155808297b3 0x2f7637d83ed0ed9 0x1b725efc3ed0e8d) (w 0x2f741ab86ef07da 0x1b7a5f0c47f0902 0x2d9e5b386f3021e 0x27525f1c49f0eb1)))) (q (q (q (w 0x1e925f2ca7b0346 0x1bda5f3c70b07da 0x10b45a046f797be 0x2f9a5efc48308fe) (w 0x1dea5f4cbe1085a 0x2f7a5f5c70b07c2 0xd543834bdf97d2 0x11e423f848117ba)) (q (w 0x3f41db80808e0f 0xe942b940f781ee 0xede24f8b7a81fb 0x1b9c3c289411781) (w 0x100a373cbe117be 0x544844941855a 0x100a5bdc6951416 0x2f061e783d505be))) (q (q (w 0x1ad41ad836101f9 0x1f1c3e889290f82 0x1f9c57340fd8992 0x132446b47e7838e) (w 0x29760e38a5c91af 0x2396178817911c9 0xb3a4acc50f12b1 0x269c4fe4bdb97b6)) (q (w 0x2d0a5eec2ad060a 0x1c4a5a1cb410876 0x63a389c6f307c2 0x2d6c0044bdf8046) (w 0x1fac08280c317d3 0x2df65be800897db 0x13025f7c0d71571 0x295c00444c18aaa))))) (q (q (q (q (w 0x295e082802100ae 0x2c0a5b5c1af16d5 0xb41354bf18226 0x9b6016826c84d7) (w 0x198a134c02d04d1 0xb44044663805a 0xc9e23b83269013 0x2e8223bc47515fd)) (q (w 0x7ac4ba4aff88da 0x253e238894e92eb 0x8325c7c46d171d 0xb4532420d8426) (w 0x213e151884e94cb 0x1e4a137c02d04dd 0xb44ab4793805a 0x179e23685e692af))) (q (q (w 0x1a7a4d2c02d1349 0x11bc528469f88ea 0x8a6016822888df 0x17da528c2a31751) (w 0x11d44da447188e2 0x17de0168bb088eb 0x2caa236c46d133d 0x27745ee499f8546)) (q (w 0x2cae1ab833c936b 0x28125d0c02515bd 0x22bc1cc83a9055a 0x2ea65d08008940b) (w 0x29725d8c1a30255 0x16445f44bdd8992 0xf0a5f4c1050042 0x1c5d0468f8d1e)))) (q (q (q (w 0x223446284f097e7 0x1e640e386ea89e3 0x16445be479982f2 0x2fde01d800897eb) (w 0x1c3639d84350e19 0x1e343c8825b0d8d 0xdd44ed473b8f1e 0x204c4088afa8f1b)) (q (w 0xc9a408c50f16da 0x6ac510481386b2 0x21d609e887495f7 0x1dea5fcc1f50011) (w 0x162a5fdc79107be 0x1ecc02f858d012e 0x2b9c351869b0be6 0x12442a409786b2))) (q (q (w 0x1a6e43f803903ea 0x10f62b6843d0b55 0x18722d5c90d0e2d 0x271230ec38f1202) (w 0x19ee01080050cf6 0xf5425c83b10ab9 0xe4c5938a4b03f2 0x414010867b0012)) (q (w 0x2a54260823a8763 0x27144f9814d0596 0x2c0c08280c30012 0x278c15744b997d2) (w 0x2fa425c83b08983 0x12e61eb89c08763 0xcd22aec43513fd 0x4b444d40318062))))))) (q (q (q (q (q (q (w 0xe45f443358562 0x1a8e09e8b3e8cf7 0x24a238bc355064d 0x2f74371490184b6) (w 0x1c8c486c7530eae 0x5460b181509383 0x2ca24f1c10f0dc5 0x11e448049ff820e)) (q (w 0x2a5601687369203 0x243f5832b10a5 0x2ff64ba88dc97bb 0x2ffe0fb894b0942) (w 0x1f6e0fb87db10a5 0x412600c0d517fd 0xdb40044c03822a 0x301e0fa8342980b))) (q (q (w 0x22604c3ed0df1 0x840044c0b9146 0x303e0838b24981b 0x304601b88a31041) (w 0xf3a609c11910c5 0xf7c3a683d316f6 0x1e45054c1587ae 0x11e42ea4c178476)) (q (w 0x306e60380089833 0x1b8a4e0c9c10076 0x43c1b68c1d97ee 0x270637c89c1020e) (w 0x41408381191219 0x243643987231382 0x44c025815117b5 0xe433d80090472)))) (q (q (q (w 0x1d3437c8c0707a6 0x24341eb83df07da 0x2e742df842082a3 0xa04250802b0d42) (w 0x1d2a2dfc94b04f6 0x4f402686bb174a 0x9f414a8bce809b 0xf5433c87aa8d77)) (q (w 0x1d341ba84970cca 0x298454487550b8a 0x1c3c3a7850b085e 0x2bc06580dd0052) (w 0x13240c3804d0d76 0x97c0dd82bc809b 0x7d450e8235027a 0x27fc37c804d0012))) (q (q (w 0x171621785e6809b 0x19e61408b651611 0x752026c04d0ea5 0x10bc3aa847f092e) (w 0xa4387874f0a16 0x4f435d80cb01ba 0x302c11c8187025a 0x223d5c0370ea6)) (q (w 0x243614b89f91716 0x1d4c26487ab0099 0xfb460886f8809b 0x1eac4ff804c8f57) (w 0x482026c4a30eb2 0x41414b87ab8086 0x240fa80d104f6 0x8d24a5c4790092))))) (q (q (q (q (w 0x7dc4a589c1806e 0xfb44e086f89297 0x5444a5804c9383 0x1d5c01687371832) (w 0x5460fb85be809b 0x1d4c2648a5d1839 0x301c39186f907da 0x1b4c43b45bf981e)) (q (w 0xf7c443874d180e 0x235c52e869707ae 0x41408c86e306ce 0x252e3a984c910e6) (w 0x60e35d8183179d 0x16fc607894b0e45 0x54600381508b7f 0x48235dc50d0b85))) (q (q (w 0x41401d8023151a 0x27fe5fc827a9297 0x1f9a2dfc5bf0ead 0x1d4c43b86e30992) (w 0x134003803b0e46 0x278e4f186f89513 0x300c0228bd50e0d 0x1a5c46b86e30232)) (q (w 0x1c1e08287c70cca 0x29741ef8a750e99 0x2f1a52ec0450dc6 0x1d2c08c86f907da) (w 0x1c1c3a78a5d00ae 0x13240048723020a 0xf7c437874c8e0f 0x25743834a5d87ae)))) (q (q (q (w 0x1c1e544804d0ea6 0x1c3a544c30912a9 0x1d52546c42f0182 0x1d3c3ef841b11ca) (w 0x2f1c213874b151a 0x1dc2d0892901fa 0x1dc3ff893d11c6 0x1cdc39180210012)) (q (w 0x41c5f448e58ea6 0x1dc3ff87c9047a 0x132447280210012 0x1342df87070ea6) (w 0x1242dfc7571832 0x23960c58b788e0f 0x7d433c813d1439 0x11c37146798012))) (q (q (w 0x19945e384670e96 0xcd460b40478f8e 0x1d3452587ff07a6 0x2402383d707be) (w 0x11e3a986d50cfa 0x16fc0268c190cf2 0x7d414043358e0e 0x1d3a546c1890cf3)) (q (w 0x1c1c3ec4b7997aa 0x16fc0268047066a 0x114420f40478e0e 0x1c1e14b89fe866b) (w 0x1d2a5c5c95d008d 0x2abe3aa874f155e 0x2d9c05382eb0149 0x2c0c118813d0086)))))) (q (q (q (q (q (w 0x8f4004807500de 0x8408383df11aa 0x1342df80471716 0x1dc02a8860808f) (w 0x1d4a026c74d0012 0x2e2c010804d008e 0x2892023c7570b7e 0x27c12f404d83f2)) (q (w 0x8ec03d813d042a 0x7e41c987eb1496 0x27e0a88bfe80df 0x21da023c0470eb5) (w 0xec44386e31426 0x1c217847f0cca 0x26320a8c74f0ea6 0x1d2c4ce835705ee))) (q (q (w 0x1b8c3a683790096 0x10b42f742158076 0x1434141881d05e2 0x63428289fb0a16) (w 0x8543aa42eb84c2 0xf7c0a8870f05d6 0x1d643a7874d06f2 0x270a04fc09f0946)) (q (w 0x21841cd82ab074e 0x12402587db02a3 0x1c3a04fc09f000e 0x199a10ac74d1292) (w 0xde42b1847f09e2 0x1d343aa875d1382 0x159c0f342eb8eb2 0x18c50c854f05a6)))) (q (q (q (w 0x2424b83790786 0x1dfc3bd87a30f2e 0x1f4440384290856 0x9743e186531252) (w 0xde45d941e78daa 0x16fe04f8c1a89e3 0x17be216819b0f9d 0x1d740fa842d05d5)) (q (w 0xdc60542eb8012 0x11e408280430242 0x16fc04f82eb0e0e 0x22175c5bf0d36) (w 0x2c7c0f3477f951a 0x79c486821483cf 0x1dfc1758261043e 0x1d720f3c09f0b7e))) (q (q (w 0x1d5210ac759124e 0x1e5e3a987590fae 0x8541eb83d30562 0x228c11e8a1d025a) (w 0xbac0f380090b96 0x27c02385bf0efe 0x12842e58bfc83cf 0x2f740fb82810312)) (q (w 0x1d3c04f804703ce 0x79e403875c813f 0x85604f80071211 0x852175c6a90e09) (w 0x201c58e42158092 0x16fe04f8b21008e 0x21da382c6a917cd 0xbac38d4909925a))))) (q (q (q (q (w 0x1f0c32f8aff1212 0x10b4382825a85d7 0x1cdc2e5847905d6 0x1c1f687ff06ea) (w 0x16fc04f8b21008e 0x155446942eb8092 0xbac40387ff0686 0x1d7404f82151642)) (q (w 0x1a8a10ac0470b96 0x12410a42eb839e 0x27c60a85be842b 0x240fc83428b7f) (w 0x266a2dfc2150b7e 0x194c3d1847300aa 0x2a541ef87c3100e 0x172c04f85bf0e9a))) (q (q (w 0x2a540f346a3808e 0x1c1602a884883cf 0x27c02385cb03cd 0x734291854083cf) (w 0x1f5c12587410256 0x1d1437b8705102e 0x1e5a37bc2b10e7e 0x1b142f74705805a)) (q (w 0x12cc2c4875d0f8e 0x1b5433e83e907ca 0x1c142778753005a 0xf5c1e982b10a66) (w 0x12dc37b85cb008e 0x305c11a812d027a 0x1ffc1e9838700f2 0x1a8c00481e707ae)))) (q (q (q (w 0x11c2df8215013e 0x1be0378008813f 0x1bc3a683df03cd 0x1be10a85bf013e) (w 0x27e0e7813d0379 0x2b7a037c06f0e9d 0x2bdc4ff802b000e 0x2415a883a83cf)) (q (w 0x10841ba86c30d1e 0x2794387842713b6 0x125c0f382831402 0x8563a687590eaa) (w 0x2b0225bca6f13fd 0x152404f86ab02de 0x10841ba812b05e2 0x109c4ed8293051e))) (q (q (w 0xa0c50089e50e1e 0x1d5424b8215096e 0x109c3c642158eb2 0x254c4948a190e1e) (w 0x1ab421385ea8b7f 0x1b8c2a5842106ae 0x21dc01d81db004a 0x17ae6038c1b10fe)) (q (w 0xe4409582eb0011 0x109c4ed8293051e 0xa0c50089e50e1e 0x16fc10a85eb096e) (w 0x1d4c0238755092e 0x2158eb2 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2139948428184489377798),(6,6937391252185562137352696987500616),(12,515043509127709532471063355532),(22,516155),(23,129207784546474),(24,71334740861516989502693515),(27,12416393279),(28,14429921343),(35,74962256289190918019096670),(38,1094498968963309715),(55,41210733363338403111089419456820789280),(65,65289816507440175504367752),(75,2454458798286958012212760763637777),(77,8043753310219270668434),(79,1085468127255675049),(95,8634098644228005576842),(102,1058466873409249419),(123,465519862336850895076083253388),(124,5111711970866114490478215791067284),(126,20605488388512722794067303033911885856),(128,544757697290793403921059741836),(145,222104838832168),(152,31131758528153741401669642),(168,73148498570861901555843206),(169,27808651527896491276943423),(170,95),(189,13355924648406880313355),(191,73448995856160252103032966),(193,9334894775043940892811),(201,9150666051479267508390),(202,76171477315281164759933111),(204,37480722275689318188646449),(205,7707625169460437423097580949741640),(206,98967926169768),(212,1824007880823758854),(214,12550725787),(234,1589827849979445286),(235,128658296430691),(239,13651153627726985224245),(241,93694038682141518159069203),(243,599229175598801197092744413318),(244,34456525915544702910005266),(260,7707625170669437038695704552898632),(262,12685074613),(263,8892375592454766067885),(266,1520416683814859925467371399894636780986083268586199777312),(276,11437499272096421175318),(291,2454451367623817491130021256298518),(298,136901614207129),(299,32342344752912631104512017),(300,1094503917638443174),(301,1135030266030686301),(302,3449203),(306,124258908258418),(308,1414163272303001642),(309,1414163272303001626),(310,1414163272302936090),(311,423370803921633306),(315,6936818042713054355603),(324,14314948153214964662301),(328,139100906021032),(333,1139539913509134509),(335,9187311815254539993232),(336,28413151371721600143843357),(339,220457719136328),(349,127008090284239),(350,102816753819818),(353,118761685852295),(355,118211795869831),(368,1040430481714544807),(370,1914089222441615402),(371,1117024664621293736),(372,1094503917571219657),(377,27506161805062804009533446),(384,34155991687202664043896870),(389,986402131471908998),(394,299616249703458678613349761050),(397,12322848430735546228806),(398,1139539913509036205),(401,61147003124512628533347499552801423432),(403,1504258906229702735),(405,1035929630799093894),(407,76473487157030168680571050),(410,1139531116342124698),(417,1035928531555958918),(422,13577366650333038239821),(438,8486326528306452783238),(439,1085481323207401670),(441,123709286916241),(447,34457559077345613054541842),(448,6937420966373282454330931436748870),(472,5111781311830805514644884144185504),(475,76171477315286115515064503),(486,29319919527915216276029457),(504,136903762043084),(509,9298248997517256466510),(510,119311441690777),(512,1117015867454570701),(517,111829881506892948152139803),(523,133055739748507),(525,120960977551507),(529,990912328102002771),(542,14020088512500382474269),(543,37480131907821365445066780),(545,123709890977992),(548,139103053766856),(549,121510733349021),(550,1139539913039519898),(553,139103322218696),(562,1135030266232520860),(563,106389641527148872540094481),(566,4612208489316584243260),(567,7140032177226189398194071995605024),(568,12987052816778924777545),(569,12618090910408166268998),(570,12765628834750780792858),(571,12322906976431257542726),(578,299616551934913576221182001177),(602,891425031574052344718489354278),(604,14429134931),(607,1080977169931051089),(608,8523368657785053659340),(614,36573880323514957748928556),(617,104575551798932480008347677),(618,931039717331005828323848421448),(619,36271648864101102147436584),(623,1121523315976511686),(628,842274846687944858),(632,111829881547431942942285874),(644,101716571013289),(648,109411956121223638827786285),(652,123617277286611945135743031),(654,33853797224871843798024232),(655,299616552193190518950048956448),(660,1058458625931436205),(661,995415378779332754),(681,9298167934925336166493),(686,114852565094406981922807837),(697,7626493056676983223126425174900808),(698,1139547610090455154),(699,1121529913046376658),(701,1139544311555875029),(704,12550791323),(712,101167351988371),(714,9187573047676185796786),(717,9187519004480523329721),(725,9150593952648576835612),(729,9150688574425945243852),(738,284755528844466903997535723542),(739,28991799358),(747,213856219643910),(748,309519165923766788373264859153),(749,3911169165217732329512),(750,213310893555784),(751,222652312666118),(752,224851335921670),(753,224853617901608),(754,1058472370967634059),(755,284755528881373903497283764246),(756,3481969),(758,3547451),(761,3547409),(762,3547417),(763,11585037196439035723823),(767,3318049),(768,216057524879400),(769,218256548134952),(770,220455571390504),(771,3187043),(772,3187015),(773,1138734),(774,121510196502728),(775,123709622509772),(776,423372452987748390),(777,11179163809515064459296),(778,3099395317538511470598),(779,8486321992267675230262),(781,2974031),(782,1094503917168582871),(783,3547447),(784,4427475311459307946008),(786,3121467),(787,423371354281492506),(789,14020088512500852293692),(790,94905289007684416478355482),(791,218258695880776),(792,195168951697480),(793,3285347),(794,222656742391880),(795,103915929821352),(796,224306009833544),(797,1562800753113423946),(799,1008891537675518010),(802,481935193277063230),(803,3514703),(805,186372858675272),(806,3383639),(808,102816552321087),(809,3514711),(811,13356005721448725102666),(812,5903381492535671799870),(813,1089990971020689543),(815,3514715),(816,222108463186019),(817,11585118278274758623261),(821,3023201),(822,1139544311555645621),(824,12282380423),(825,9003105606939157643476),(828,842273747041992851),(829,118209782218815),(830,3449191),(831,3481959),(836,3383659),(837,136349642858551),(838,3481963),(840,91277699689437103546294314),(841,3911169165215450349574),(842,1035943925054292115),(844,13651153631026661179442),(845,968376736504209471),(846,299615645646399760565159534609),(847,409871001766641726),(848,1099011914909311159),(850,3383667),(851,35063091988392191936053318),(852,10537353369),(856,1094478076094660755),(857,9298001285247925452954),(860,102816753819802),(861,1139544860908814445),(864,1116994424494416024),(865,1053958323832209555),(867,37783396492988639789695036),(868,119853948723275),(869,537330963638765373199603695760),(871,3579091739248066953278),(872,9298276039463033012434),(873,12323397936961301381199),(874,28186492990),(875,28454928446),(876,34760417753075723381891134),(877,63145347976549743944811082590192361554),(882,76171071234684124352708762),(883,58491143595840572172175143682689450016),(888,12987588745134581866528),(894,1117015867252736089),(899,76471457997153916479946886),(902,8043618171438351753274),(905,7895909108658951888924),(906,71032730812578761746538634),(907,12322934004627232448591),(912,8458366497383650343857979038072858),(916,9150548930945954291766),(925,41875712504037242514240564064210632764),(948,297137346941367964621597106216),(949,134154512908402),(959,71031291808897980798419078),(969,91282533493058972573630511),(972,594281947880267333963476230187),(979,95667176218673),(980,12322934001327489499206),(981,1008902534604226712),(982,972895731240788172),(983,111227595520068409375907920),(984,37783101309054662612598832),(985,3449209),(986,13355924648408021327914),(987,9150593986187708997784),(988,1094503917638443206),(989,13577312604388730871887),(990,299616551934922590019721297952),(991,2454451367624149564049094705676313),(992,36574286196931022201487422),(993,28723363902),(994,23287545918),(995,27716730942),(996,4464580491881910616120),(997,36573843357957120254591001),(998,1058459725509836934),(999,3579091739247529934880),(1000,3579091737048506679328),(1001,3099395317540793450536),(1002,4464634535077439062072),(1003,34760565381074805980643366),(1004,102814740201606),(1005,8966153550553756844166),(1006,106393515870362343802937424),(1007,1058466873409683663),(1008,74962367014719950362837190),(1009,13624295558),(1010,3023183),(1011,34155991750262405615443985),(1012,36574175471425634928410672),(1013,133603012305043),(1014,120960977617043),(1015,309521584070549424160954171448),(1016,133603213639863),(1017,1094478076094898346),(1018,3468267139824309649430),(1019,1974368),(1020,133603280773267),(1021,8707921672960638042284),(1022,1013431426757615773),(1023,115456841883737),(1024,17833685210871661313736710),(1025,123709756620947),(1026,309517654766501283884396142621),(1027,4612122917624927993888),(1028,1360145915297792047),(1029,1044962120431952007),(1030,1094477525801844870),(1031,1135043461982617785),(1032,4237642543515028428393852329292736487647207468),(1033,12322934004626561294353),(1034,136351858401432),(1036,121504357154906),(1037,1044962122311065775),(1038,103914385932346),(1039,2535600816706162270679768838406176),(1040,11745247366),(1041,3514721),(1042,3481935),(1043,232756908816962648371146121258),(1044,3383643),(1045,240188780772735502628699062304),(1046,2842939),(1047,3416379),(1048,102814874558598),(1049,37783211930970660580843549),(1050,86322065850502),(1051,1013431426891784399),(1052,1040449725382910154),(1054,3481903),(1055,13892731014),(1056,1135043461982617789),(1057,1135028616763613340),(1058,13872496542762007986201),(1059,14698111110),(1061,3449175),(1062,136355885326525),(1063,463922442357047343),(1064,3547439),(1065,133603213631654),(1066,828762948495360138),(1067,240187873930720264126225162266),(1068,127005875388591),(1069,8302021239699286532250),(1070,9150593984536427307062),(1071,3416445),(1072,126458267320526),(1073,12550668435),(1074,102815075745926),(1075,123701299994653),(1076,103366643826827),(1077,102816283836555),(1078,842269349062525062),(1079,120411020517523),(1080,15101272218),(1081,12550627462),(1082,8670811988390934077609),(1083,1196110),(1084,12215238719),(1085,12214452287),(1086,1062978718233223343),(1087,118209782366271),(1088,1094504467595583658),(1089,14698152083),(1090,12618090910408166268950),(1091,3383631),(1092,2892111),(1093,29319698108434588065071121),(1094,3416411),(1095,1094503917571162290),(1096,1896072624640409638),(1097,1085494517078286505),(1098,1044962120432017583),(1099,15100354663),(1100,133055537406035),(1101,13208413754460270542886),(1102,8634085096041432768608),(1103,118761685950611),(1104,118211795427475),(1105,102816686727315),(1106,1058456975791464618),(1107,129206173802669),(1108,109411771653769707727052827),(1109,129758144512139),(1110,136351858475181),(1111,8634062630277010899082),(1112,986406528444915883),(1113,13892731018),(1114,9298154412583192723617),(1115,3121515),(1116,8265069165717538734161),(1117,8633918497494601515146),(1118,1094477526070542490),(1119,1918659564040838266886),(1120,13872496542212319518776),(1121,108202661326189092844003375),(1122,3416435),(1123,11142315339769518088230),(1124,1612380482732572742),(1125,9298167940976341516444),(1126,120960977617083),(1127,132505379938511),(1128,129207784136843),(1129,15772434571),(1130,36574175471425635465281592),(1131,111225640025575111036100625),(1132,13872496541113814548536),(1133,1508768004556062768),(1134,9298276039463032750258),(1135,990912328639144083),(1136,109411771653779054783848495),(1137,3416427),(1138,1058470171944280203),(1139,3948026603128125538351),(1140,12987016787981905813536),(1141,1695790),(1142,14020088508102268911676),(1143,977398780709625990),(1144,12987070831177098764368),(1145,101716906573991),(1146,842274846889312426),(1147,1035946125889749126),(1148,133605361385687),(1149,1094495120404332698),(1150,118211191816345),(1151,13577366650333239574576),(1152,623987672012821707683367731232),(1153,118211594543239),(1154,123709488251034),(1155,85770296074299),(1157,118761685573767),(1159,121510464995532),(1160,102261762416683),(1161,120410617782426),(1162,127008090284233),(1163,1843324),(1164,8043730777923791315082),(1165,129755929460842),(1166,133605831188693),(1167,1094498968963555482),(1168,123707608735891),(1169,1094498968359362743),(1170,101167352160403),(1171,37783396492988639521259576),(1172,3579091739248066805792),(1173,3468402267056396288026),(1174,3948017612972844769342),(1175,4612122917624525439038),(1176,127007620407462),(1177,1099011915513651410),(1178,136904298914002),(1179,8523206506205483950226),(1180,127008023134415),(1181,1013413832088191132),(1182,27918057534),(1183,29319845736440270149648410),(1184,9150593986187239162008),(1185,1139539913509396685),(1186,1139539913509298381),(1187,13577312604388663763017),(1189,9335061410428237316235),(1190,1085494518957400233),(1191,12987052816778052313120),(1192,111225787599529898527817745),(1194,8670987639222433071242),(1195,423371354281426970),(1196,37783212016547850399481918),(1197,8523413693231168536710),(1198,1261601),(1199,36573474423075646063656985),(1200,1058466322915647623),(1201,133605831123122),(1202,14430126169),(1203,111225640025575109828149265),(1204,13208413754460270772294),(1205,100617193595046),(1206,1040455771153162409),(1207,1121529913046130869),(1208,73450914556265487358607560),(1209,1040455772629418119),(1210,8966135536155247419546),(1211,136901479940249),(1212,12765845008632473411658),(1213,950362337122140307),(1214,123709488275666),(1215,8707921672962785788108),(1216,1310747),(1217,103366643826845),(1218,12483739711),(1219,37783101309060161110409278),(1220,195164521971718),(1221,128654538801323),(1222,26599578134329822517215302),(1223,1089998115900416135),(1224,1040449724778430602),(1225,120960976576539),(1226,133605092802707),(1227,127008023134343),(1228,1378133375638200343),(1230,126458199138375),(1231,255044061059643080644877484079),(1232,2535581007247571375893920432644156),(1233,60147527928094857838059594),(1234,7708172398800109287982643586490397),(1235,9298240006267967611082),(1236,76171292834334579537576138),(1237,76171182131347190535807180),(1238,12618009843415447429145),(1239,792729753094414482),(1240,27506272508047443628711954),(1241,1504264404458922058),(1242,76171255918323485374070989),(1243,120960977551547),(1244,1058466873409667279),(1245,534850550051423518200243028102),(1246,37783396502006285545832488),(1247,111225787599529900205940815),(1250,14430126215),(1251,4169401060405654708286),(1252,139103053611165),(1253,1666456664415027250),(1254,12766097270135124099163),(1255,114852565094406983399596124),(1256,14497275975),(1257,76171477315286115515269330),(1258,1094504467595583690),(1259,1044962121573015718),(1260,1139544311555596466),(1261,990912328639144093),(1262,1085496717980950733),(1263,986406530055225478),(1264,198465338834984),(1265,83572548182049),(1267,14698373280),(1268,1058466873409224843),(1269,1117027414004367539),(1270,127008761258150),(1271,9298276040561604878514),(1272,73450951463264434129682638),(1273,127008090284167),(1274,73146911988722182323912850),(1275,8929066404872709161106),(1276,846779546028187787),(1278,8929215044004330766538),(1279,6936818045460759527558),(1281,13577366650333038387277),(1282,599233709255209296722970951818),(1283,1139514622124392616),(1284,8560329705972183711912),(1285,1089973376687325330),(1286,8929066404873044705419),(1287,1085496717980852429),(1288,71032730754029767500349595),(1289,12322888965331752706065),(1290,1099011913835569335),(1291,8929070911221921120426),(1292,4280162592940142247998),(1293,127006881423459),(1294,102816619479187),(1295,136901614297260),(1296,9298240006267967209642),(1297,71032730812578762820239498),(1299,1843320),(1300,130306826453197),(1301,1094478076094898330),(1302,1121529911972421813),(1303,8670879544584166523034),(1304,1117020813109133464),(1305,1058466323519676623),(1306,1058462474557808840),(1307,1094498966211616915),(1308,986399382491603098),(1309,129207784521867),(1310,129207784562827),(1311,1040445877025063113),(1312,8265136760399987286172),(1313,13208413748962376736809),(1314,100067236446375),(1315,36272091640008665385730100),(1316,127006881923177),(1317,133605160050835),(1318,1058460275534569670),(1319,1094477525197996179),(1320,11437526291494759424041),(1321,1044962121035997319),(1322,1089990971155439762),(1323,8523364131641947717766),(1324,9150666051479267909830),(1325,1121523315976560841),(1326,986369140619747417),(1327,8929061901823173083271),(1328,284755528844466903997535723546),(1329,8965964399367460831366),(1330,232760536037143348928926007322),(1331,1094503917571063974),(1332,127004801458239),(1333,1117024664621359281),(1334,1013413832088191137),(1336,86322065784966),(1337,123709488152729),(1338,986406529786921107),(1339,7933045760948538302496),(1340,1058448728716075162),(1341,1094503917571096746),(1342,14020088505352482938909),(1343,1058448728715903115),(1344,103916399558813),(1345,123709890822301),(1346,120410617757883),(1347,102816485294234),(1348,71032730817082911062605962),(1349,133605831155925),(1350,8670811988390866796691),(1351,1058449279075868826),(1352,1094503917571219669),(1353,1044962122311000233),(1354,1523775),(1355,13355929156955920621615),(1356,1121529913046163637),(1357,63145469517485573163278127267844948048),(1358,14497276039),(1359,1040428282691272873),(1360,103366643761299),(1361,1040451924875952282),(1362,100616522227758),(1363,1121523865061097589),(1364,1135011021960085660),(1365,1121523315976298665),(1366,8966135548799832473746),(1367,104580717454789894455574554),(1368,14020088509751536091181),(1369,8486488680436113498246),(1370,73450582456316567458594962),(1371,120406858768467),(1372,133605361377434),(1373,127005942538415),(1374,8523413684433464967302),(1375,1040455773166624934),(1377,1040449725651321031),(1378,69823804979453883109982342),(1379,8855274904080005603375),(1380,111829918476942290041921591),(1381,129204025663563),(1382,1878064824006098994),(1383,3468267135425726201894),(1384,11437499272096421175334),(1385,15638126793),(1386,76171182131347188388020378),(1387,8929260061856581927058),(1388,14429134919),(1389,15503999111),(1390,139102919409821),(1392,1089992620221554834),(1393,1089999768187879590),(1394,11585118260682304167978),(1395,13577312602188029493265),(1396,9298140851200600817696),(1397,224308023312483),(1398,12550668445),(1399,106390084249006641569333277),(1400,1085496717980573866),(1401,108203104088588605979025455),(1402,13577731441903123890273),(1403,120409141239978),(1404,120409074057386),(1405,76171182140359338062487722),(1406,5030631863957386563715866889134251),(1407,12765583798204147130397),(1408,103366643761291),(1409,10738704531),(1410,1058449279075877039),(1411,213862662881379),(1412,842272098110234792),(1413,100617260753031),(1414,842273747646120104),(1415,9298276030114432434290),(1416,11745247370),(1417,1433746),(1418,12215009343),(1419,8966153565948462915718),(1420,65894353330339971014918343),(1421,986399381686542483),(1422,1974396),(1424,12483674175),(1425,133602945130662),(1426,12550668422),(1427,100616455323795),(1428,12550791328),(1429,12322861942084184129553),(1430,9799082122),(1431,1196177),(1432,1058444880224018600),(1433,8892398125847945208020),(1434,13872496542763753201720),(1435,1008889887535603799),(1436,7896134288640320413774),(1437,101167352111273),(1438,134702188298408),(1439,96768768655499),(1440,9298086833846011830353),(1441,76169927396920719559073873),(1442,2039904),(1443,13356577678601401155626),(1444,85768416796697),(1445,1433678),(1446,1135041812513841332),(1447,9150566931049000927325),(1448,9150404784419448447030),(1449,6899906535768945041562),(1450,6899911046515666509959),(1451,103367622207080622914215958),(1452,8634121186418619629703),(1453,12349530247),(1454,120410617364555),(1455,1040434330609311916),(1456,4929066278123741773621262914387994),(1457,8080516174183870578843),(1458,1139513522210095258),(1460,28454928443),(1461,131951059410991),(1462,109412398870107956040917039),(1463,118761685672083),(1464,309519165923775795572653817873),(1465,1824026575072108616),(1466,12550643745),(1467,1837537373954220104),(1468,119857237205085),(1469,73148498539327906729353390),(1470,1040432681274458250),(1471,15089702393262884872232),(1472,1842038771873669164),(1473,9150666051479267631279),(1474,103366643761309),(1475,842259452384067718),(1476,15101026461),(1478,37783101309056862575353898),(1479,106390084321065885076029457),(1480,1058466873409659027),(1481,133603213631623),(1482,27716730939),(1483,1085466478122492072),(1484,132503232192687),(1485,1085496716705767594),(1486,8966135553199758000274),(1487,63145347823023719496319548222385512474),(1488,73148092724462484783775883),(1489,4243174508307478405146),(1491,29319919523412165397839901),(1492,73148092724462484783775878),(1493,117581244339748101895807014),(1494,7969952807728964673689),(1495,129206173704365),(1496,130304208887976),(1498,1139544311555612853),(1499,34760565381074806249078826),(1500,9298276025712023183453),(1501,83569393999959),(1502,76170997447705630625464474),(1503,128648968003659),(1504,9150593985088197378200),(1505,1085496717980688557),(1506,1058473471284658290),(1507,34155733495850322625019936),(1508,1062978719373934731),(1509,806196014372839450),(1510,127005942538409),(1512,111829881506892948957519927),(1513,103912170799132),(1515,7969898772781384073369),(1516,1058466322579603590),(1519,102266259734699),(1520,7140022261010161706769271583637536),(1521,129208120270962),(1522,1094503917571096749),(1523,9298275989428407902297),(1524,12349530272),(1525,9298122867041077305433),(1526,1094475876803018909),(1527,133605361377419),(1528,10537345171),(1529,8929210537654111912075),(1530,1040432681274572938),(1531,9799082118),(1532,842273747645841542),(1533,9298167937122211668057),(1535,623996742166801316111747072139),(1536,76171477315283363783172235),(1537,10537353361),(1538,8486326528306452709510),(1539,8486344547653704114310),(1540,83571004678233),(1542,10403070086),(1545,102814606057617),(1547,1089987120784138406),(1549,8486344547653704040582)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8542f2877f1835 0x8563ac856300de 0xdc33f88c90471 0x125c2a48a190d56) (w 0x1794175c7530eaa 0xac41ba83910012 0x1d3437c83d3079e 0x8541eb83df07da)) (q (w 0x1bc3ac875d0ac6 0x1ae401b86c0842b 0x16fe15888fc896f 0x85602385cb0429) (w 0xf0c18789df0e99 0x286424b84a90eaa 0x109c20f842106ea 0x1ad42b189290b16))) (q (q (w 0x1f0c3298737172a 0x1d7439b802d0ea6 0xac446982ea8953 0x243ff83d306ea) (w 0xfb452e874d0df2 0x158c25483d707be 0xbae25187590eba 0xbaa254c0790469)) (q (w 0x11c2e5806f042a 0xb7c17180a8842b 0xb8e5ff800885bf 0xf0c4ce830b0e95) (w 0x1d341ef87c30ca6 0x26743a542eb9642 0xb8c41082ea8617 0x10841ba8395071e)))) (q (q (q (w 0xbae0378215083e 0x9ec1ca884d1429 0x1d322f5c1f705c6 0x24a41eb83df11f2) (w 0xbac213806f042a 0x156c1da880e8bdf 0x2a52347c1f90fd6 0xbac2f7806f0bd6)) (q (w 0x172c023406f842a 0x233c1a3406f80de 0x3543ec806e842b 0x8403742eb80de) (w 0x2a540608900868f 0x1bc17583470012 0x2403b87fe85d7 0xbae037834705d6))) (q (q (w 0xd1e3ae843b0e1d 0x1be037884705d5 0x1ba175c0db0011 0x28da037c0470b96) (w 0xebc1e745eb80ea 0x1a8e4ae806e8bdf 0x1a8c08380211809 0x247423046ab80de)) (q (w 0x1c3c08686e28d83 0x2406080430def 0x1aac03786a30042 0x2bda351c75b00df) (w 0x1450546ab8046 0x1c6e0a689728e0b 0x14163839b1205 0xe6e002865a858f))))) (q (q (q (q (w 0x196e0fc83930abd 0x24ea3a2c39111bd 0x354435478d8356 0x25b45e6479783ee) (w 0x1f665978a568f47 0x2474368860d134d 0x1fae45882808c1b 0x27a2407c3950fd9)) (q (w 0x2a74004481781ae 0xcb619685029077 0x1c9a424c1550f8d 0x143c402468b8d16) (w 0x1d3c3aa874b0eba 0x20160aa87570e1e 0xb3e1e98a9d059d 0x1be43a883ed0f91))) (q (q (w 0x21ae0aa868b0eb6 0x11d43e2c1550f89 0x2e41468a649193 0x23b2467c2f702aa) (w 0x1b1427c847504c6 0x1f0c3e3868d0cbe 0x554287802d16d2 0xbdc454847484c7)) (q (w 0x2d82454c6891052 0x24060aa802d1796 0x127c198891d08d1 0x2e4480490393e2) (w 0xaa415584609203 0xf360aa83cc9213 0x1b8a369c1550da5 0x2bc36983571806)))) (q (q (q (w 0x1f0c4468647081e 0x1d441e78375127a 0xb4213874f0e96 0x24360aa85d308ca) (w 0x18460aa81370c21 0x27c424f83310d81 0x223423a87548d83 0x25260aa802d127a)) (q (w 0x1d5c3aa82f704c5 0x98e213890d0e96 0x1d2a4a9c1551341 0x210c16749499292) (w 0x41454e88349087 0x1d3a41ac843022e 0xac423b426384c6 0xdd436283cb110e))) (q (q (w 0xf2e1aa895311da 0x1d5a421c28d1201 0x210c3874901921a 0x290a4b9c42712a7) (w 0x26f42ee899b960e 0x1c9c3a98a8305a2 0x143428b856d13e2 0x150c21385b10b5e)) (q (w 0x19f449e885f09de 0x26860aa802d0daa 0x5544e989cd1351 0x1a2c5eb88fc9383) (w 0x266c2f149c3847a 0x16341d186390bba 0x13241a689c311aa 0x2a0c16889c10ea6)))))) (q (q (q (q (q (w 0x2684143828b0e4e 0x1d2c2778543084e 0x1a5c49e888d04c6 0x1b5433e87c70d6a) (w 0x1154480802d121a 0x5544b9811708b2 0x98c1d8883484c7 0x24341308a4b022e)) (q (w 0x1b4a131c75b12e6 0x1d5c3a5875106aa 0x55401687c30c8e 0x98e3a7890d04c6) (w 0x1d5c3a88b8f0dc5 0x208c0828107022a 0xdd420780af0f86 0xb449e888d079e))) (q (q (w 0x1744232842702aa 0x135a131c90d04c6 0x11f44df815b05b6 0xd54332869711fe) (w 0x1d543a8850f1152 0xa1c145874b0eae 0xac450d434d82aa 0x17a423b84f5137e)) (q (w 0x1b1436688870d12 0xbdc476850f06aa 0x1d74131874e8763 0x109c4a9874e84c7) (w 0x252222ac2630ffa 0x109c22cc1131302 0xebc20186c108ca 0x1d3c13184551212)))) (q (q (q (w 0x1d541d8875688ef 0x1d2c3a7834d0ea2 0x1b0423b85870b9e 0xd3622a8427094e) (w 0xec620184590e9d 0x2f7c052823b1159 0x1554027800f0022 0x8c07788610012)) (q (w 0x2fc42818507020a 0xebc20182610226 0x109c1d883250662 0xebc230890908ca) (w 0xd361a6845504c6 0x173c1d8c9c70ead 0x1d441eb802d084e 0x98c22a834d0e96))) (q (q (w 0xd3628788e084c7 0x11563b083550f01 0x1d7222cc2f70cad 0x5545ca426384c6) (w 0x1a2c3fa872688ef 0x24b43aa44d782aa 0x1d2c213874f0d83 0xb41e786cd86ea)) (q (w 0x1d8457f87108da7 0x16e44f847818ec6 0xdd4269870e906b 0x109c49e888d079e) (w 0x1d42454c155005a 0x22a6454826308b6 0x127c198857b08c5 0x22a43a748ad93e2))))) (q (q (q (q (w 0x24061548a409153 0x5542e58a9d008d 0x1eec0cc853e921b 0xd544e384c907ca) (w 0x1c7c38e871908e2 0x1a5c32f84d30f02 0xb43e387c30cca 0xc5c3a7815508f2)) (q (w 0xf3c1ba83a908c6 0x168421385cb106a 0x11e413186d309de 0x16fc43541999152) (w 0x1d6c3ab84c912d2 0x16e44bf84950ea6 0xb448686d50cfa 0x172c41a845f08f2))) (q (q (w 0x98c36988a90332 0x66613185c902aa 0x114a18bc9e30ea1 0x172c13143f587ea) (w 0x24b41ba890e88a7 0x109c3aa874b08e3 0xec61d8874a8b7f 0xf5c01684270ea2)) (q (w 0x66413183f508a6 0x1d2c1aa87568333 0xfd6590892c84c7 0x114e35081f713dd) (w 0xbdc082888d12f1 0x27cc59246d3927a 0x121c24681990e6e 0x194432c471988ca)))) (q (q (q (w 0x6545f4465982aa 0xf3c1ba84a10cb2 0x109c0cc87370e32 0x6562328487091a) (w 0x1cda243c3a912f9 0x259c3a946598332 0x1d2c3ad87570dc6 0x55443c87c70d2e)) (q (w 0x214c48587da8e33 0x1c8c08e8b6b0e32 0x11a4198832510fa 0x19642e984650912) (w 0x11940ca8903090e 0x141c0c6883a8e33 0x1a2c46a478190c6 0x19443ad87570ea6))) (q (q (w 0x2e4c00447bb82aa 0xf5c1fc87bb1802 0xcc419288630f02 0x19642e9846508d2) (w 0x11940ca8903090e 0x209a0cac74f0e32 0x1d5c37182f706b2 0x11a60aa8b6b0eaa)) (q (w 0x65623285d10329 0x1cf4232c2f70799 0x121e39c87410dc2 0x121c13e80230011) (w 0x100a243ca4b13e6 0x1b8648483af0b9e 0x45437084870e9d 0x41c0cc84270226))))))) (q (q (q (q (q (q (w 0x6542e980ed01ea 0x121e0f88b0881db 0x9ea370c9f914c5 0x1b8a243c27d090e) (w 0x1c663a5875508ca 0x6540cc8aed0e6d 0x203445d40ed81da 0xf4c1ba89a28e7b)) (q (w 0x214a3c0c155079e 0x9c5c347bb829a 0x1b82013c7f31456 0x31459480f5009e) (w 0x1f1e0cc81950e6e 0xfd639c83f50e81 0xfd422988790d99 0x109c36883750f8e))) (q (q (w 0x3b4250891d0332 0x7dc2ca40ed8b9e 0x31435443f5859e 0x3b6076874e88a7) (w 0x2a0a2cac9f31041 0x1d063fe86cd922a 0x1b864fc8b870dc1 0x65407687410ba9)) (q (w 0x20d622984028e83 0x1652366c3f70d99 0x22dc47645959496 0x1e443c4878b08b2) (w 0x138410e812a90d7 0x202c077817d0b32 0x1b8413d82790596 0x22077c5510aaa)))) (q (q (q (w 0x61c49b84e116b2 0xa3c14982810256 0xe4c2aa80ef01e2 0x2084165880a81df) (w 0x164c2cb855b03f6 0x3be39b80ef0b2a 0x876165814b0989 0x1b841498aab0255)) (q (w 0x1cdc0778a99043a 0x3be0ca87410332 0x199434487b50ea9 0x5bc083875108fe) (w 0x24065827d01ee 0x15460aa83d7092a 0x1d2c2a880c90d61 0xffc51686cd084e))) (q (q (w 0xf3c4cb83f10666 0x6640ca87410e6e 0x15442aa89828aa3 0x15460cc81950e6e) (w 0x1d743aa83cb0ead 0x1d2c24a886b0797 0x50c119455b884e 0x1b3a119c1f7143e)) (q (w 0x218c004803b097e 0xf5c3a5886b02aa 0x21e407a82830ab6 0xa4c147812b0466) (w 0x1b3424a87370aa2 0x109c0cc80ed032a 0x2712119c0ef0e82 0x8cc00188bb0aaa))))) (q (q (q (q (w 0x66439b855101e2 0x9a119c0ef032a 0x22e441345518f76 0x5543c4878b05ee) (w 0x9f40b784688ab7 0x1c8c0628105022a 0x21e439b84698e96 0x1d422a8c7370aa2)) (q (w 0x1d2c2a882830796 0x11a21e5c4270d9a 0x6ca013c02710f2 0x2dac0b7855b0c26) (w 0x554083811504fa 0x1c8c3a580c501ee 0x9c00287bb10f2 0x2a6419986cd084e))) (q (q (w 0x412013c3ff07ae 0xf2c01380f101ea 0x8cc48e84610e6e 0x6643a086cd01de) (w 0x9e3a780ed032a 0x6540cc8b890e6d 0x3bc07685d481df 0x1b02078c5d101db)) (q (w 0x8ce1e780f786ea 0x8cc2c980f70aad 0x1d2c3e388790942 0xfd401380ed084e) (w 0x24240cc80ed0e6e 0x1d3c01384a101e2 0xcc4192887c804f 0x3c61d485ee81db)))) (q (q (q (w 0x127c30687fd1229 0x4dc4e8889a81ef 0x1d5c3a9875b0e4e 0x5543fe86d50cfa) (w 0x174c07b88790e46 0x3de0ca80270f8e 0x292c161883105c5 0x3dc1db87fd1506)) (q (w 0x3de32c8027032a 0x6661e783931075 0x141c0c680f1106a 0x3c42308331064a) (w 0x3dc4848659032a 0xed450a40f7804e 0x217c36d41958752 0x1d42119c155111a))) (q (q (w 0x21e42138757138e 0x662171c74b07ae 0x173c28382e3031a 0xcc407b865901da) (w 0x9c0788461064a 0x287c3f8419981de 0x118419286590a52 0x9c07780f701e2)) (q (w 0xba448a40278332 0x3de0aa86d481df 0x1d3c3aa842708e1 0x6663a5802708ae) (w 0x197441289d10675 0x243c1ac8375081a 0xbdc22b84270eae 0x122408e86e302aa)))))) (q (q (q (q (q (w 0x6643aa874f0ca2 0x1964013874b0ba6 0x55421386d28333 0x24b425c892885c7) (w 0x1d52198c75502aa 0xcc43a842e385c6 0x41c17143318e9e 0x6643a583310e9e)) (q (w 0x1fe458a4199884e 0x196401381990b7a 0x115c07782ae8333 0x9c24f88ad0af6) (w 0x2dac1ac830085c7 0x9a180c7570dc6 0xf5c16743318b9a 0x12c4340882308fa))) (q (q (w 0x1d5c09b84c906aa 0x1d4c3ad87270ea2 0x140c39184950e96 0x3c4231832501da) (w 0x9c21385cb0b72 0x24040cc82e30cb2 0x1302078c1550662 0x24b41ba892907ae)) (q (w 0x3bc0aa874b0eaa 0xc4443e40ef8e9e 0xa5c22f89f90b72 0x132424a81d48333) (w 0x16e43ab897f11d2 0x66439181370b96 0x109c07787530b7e 0x1d3c32c845d08be)))) (q (q (q (w 0x1d44393875b0e96 0x9c07889c908b6 0x3be078865916ea 0x3bc43c804f0dc1) (w 0x196401380f1052e 0x3c60aa892a81df 0x9a0ccc7ab0209 0x1032077c0ef0b92)) (q (w 0x7560aa82f70c76 0x12841c987bb0011 0x16d443486a1142a 0x9c32c81f70b7a) (w 0x443ed42cf81de 0x22b423180ed10a6 0xb3c01381950662 0x28aa076c0ef0cb2))) (q (q (w 0x19640768297018a 0x1db2013c02701de 0x189433140ed87f6 0x5543de40ef8aba) (w 0xb3e0aa83c2832b 0x11fa171c1550905 0x554208433182aa 0xea60aa840e8667)) (q (w 0x12021dac1550819 0x55423e43b782aa 0xf1e0aa83c68787 0xf121e4c1550791) (w 0x55420943c582aa 0xcf60aa833c8797 0xcea19fc155067d 0x5541a0433b82aa))))) (q (q (q (q (w 0xfd60aa89288683 0x249a1fdc15508cd 0x5543df440d82aa 0x10460aa87f4881f) (w 0x20ca209c15512bd 0x5543ea445782aa 0x11760aa85c688b7 0x1f0a22fc1551279)) (q (w 0x55436b446182aa 0x9be0aa826e88c7 0x26921c0c1550701 0x55418d446782aa) (w 0x360aa800c8637 0xa82234c1550fa1 0x55426942a182aa 0x11f60aa898688e3))) (q (q (w 0x286223fc1550fad 0x55428f448182aa 0x13060aa869c8907 0x1f02269c1550f9d) (w 0x554413451f82aa 0x15460aa86c68a53 0x2dc22adc1550c4d 0x5545b4459582aa)) (q (w 0x16fe0aa8b8c8b73 0x239a2e3c155173d 0x5543d845ef82aa 0x184e0aa87208c1b) (w 0x2e9a312c1551535 0x5545db462782aa 0x19660aa8ace8c77 0x267a32ec155109d)))) (q (q (q (w 0x5544ab468182aa 0x1a760aa8be08d13 0x3f2350c1551745 0x55446a40fd82aa) (w 0x1b1e0aa89588d83 0x1cea366c1550fcd 0x55459546cf82aa 0x1b560aa8aee8da7)) (q (w 0x1f2236bc1550dcd 0x55440f46db82aa 0x1be0aa806e8dcf 0x11a390c155155d) (w 0x5545e3404782aa 0x1d060aa87e88e77 0x1a8a3d5c1551055 0x194c1e3415582aa))) (q (q (w 0x1ec608b870e8d47 0x15e633985790255 0x1c3c39b828d0bed 0x11c22fbc75d0eaa) (w 0xfac31c4471905a 0x5e429443e787ce 0x21d425243eb85ee 0x2054586816712da)) (q (w 0x14a60a48abb0476 0x2d32018c52d0061 0x172411a83cf0422 0x9de0fa82768423) (w 0x2cea296c0cf16a5 0x1a5447b416782ce 0x3544a54695800a 0x1ef60628c028f77)))))))) (q (q (q (q (q (q (q (w 0x1992108c2110b3d 0x1efe1ef83c31092 0x117a3e0c0d514fd 0x17244f547c390be) (w 0x5e413747c78b86 0x1cdc45188768f93 0x1d423e7c037005a 0x1ef408e870f085e)) (q (w 0x20941a047d1820a 0x219c5c4870e8fab 0x1d6a3ebc02d0e6e 0x26341ef87db8b92) (w 0x1d4421683570eba 0x1f5e15a82f70fae 0x1f443f3c03f10e5 0xb439b87d70dc6))) (q (q (w 0x54e15a82f702a6 0xf8c1f08b450eb5 0x1be401b8b5a8fa3 0x2674371888b07c2) (w 0x7d40048877007e 0x19c41a147d78772 0xdd450a87588ce3 0x42c10b893f14c2)) (q (w 0x58437c812b07c2 0x1d3411a823b006e 0x2bc0c2827510fe 0x1d3c062870f085e) (w 0x184c333410b81b2 0x2984198875d0eb2 0x1be409583e1052a 0xa0c01b82bd02c2)))) (q (q (q (w 0x10bc13c82350476 0x1f3c33286f0842f 0x1d6c37c88290b9e 0xde418a83e10752) (w 0x85c0fb875914c2 0x314387842f015e 0x42e08580d90e9e 0x85e086803f0dc5)) (q (w 0x42c3a681030cf5 0x21cc062870f042e 0x1be41f08a608217 0xc56442874e84eb) (w 0x54a309c6b904bd 0xa4c13b46f186f2 0x54c38a875484ef 0xb439b840506f2))) (q (q (w 0x158c3ae47e98e96 0x1d4421a87b08fe3 0x1f9419e47b1885a 0x1b8c5b5835911fe) (w 0x18da3fac7570e96 0x22f45158143041a 0x4c261463790a6 0x5ac50e8ba10012)) (q (w 0x2d7c35c812b0286 0x1cdc06c86370772 0x166426147fd805a 0x2d6c0098037102a) (w 0x7d45d445998022 0x202e0f3819f0502 0xee431b87fd0b32 0x1666016873701b2))))) (q (q (q (q (w 0x20523fec0d91015 0x1d4408d82390ba2 0x28140c282810fae 0xc00280510022) (w 0x41408383b90ffa 0x1664016873701b2 0x202e53687508ffb 0x41c14081eb0fae)) (q (w 0xc3fe8599020a 0x207e016873701b2 0x4440f82710475 0xb3a40fc02d0e6e) (w 0xd04321884b0fa2 0x26dc46682f106ea 0x25a410c02d0e6e 0x1d5c5b5875b0ac6))) (q (q (w 0xbbc26384e509ce 0x2084244848b0886 0x46c37c85cd0eba 0x9ec58687d70ea2) (w 0xc2c3718723103e 0x13c009800f10ee 0xc0028051007e 0x36408281070772)) (q (w 0x1d642cc802d0e6e 0x94411a40978ffa 0xbbc0aa880a85df 0x2ea40fa820d0256) (w 0xee43fe809703ce 0xb439b80d9020a 0x6ec33840978b32 0x25c0fb8853117a)))) (q (q (q (w 0xb439b80d90b32 0x17343f886a6812f 0xf7c44541e7912e 0x41408381e70ea2) (w 0xee44ce80430dc6 0x1d6424b837510f6 0x15402488af072a 0x36404b8b1510f2)) (q (w 0x1d543a9802d0e6e 0x204c30d84f683cf 0x173c3ae87570a1e 0x21ec0f3875b0b92) (w 0xa040b780430dc6 0x22bc1ca8759092e 0x1d4c58a80550092 0x25c43c8a790eaa))) (q (q (w 0x79e016873701b2 0x3d40d585c11551 0x22bc0c48a8f0a0a 0x7ec03c84a311be) (w 0x12458a810503ce 0x36404b887900aa 0x1d420f3c02d0e6e 0x109c17883cd091a)) (q (w 0x29e403c88df084a 0x21ec58a8105020e 0x25c43c80430dc6 0x1d3c016873701b2) (w 0x12940dd895a8917 0x22bc03c83950502 0x12402a81e70916 0x25c43c8b15009e)))))) (q (q (q (q (q (w 0xb439b874f01b2 0x245c3a840978772 0xd5c3fb875683cf 0x174c3ab448b86b2) (w 0x22416b861489cb 0xf8c5ab805d131a 0x3a405984330862 0x46c38786f9016e)) (q (w 0x41c3ee8751022e 0xed41e580af020a 0x17cc446884b0cca 0x19243208643110e) (w 0xde420283b9067a 0x8ca02ec48b012e 0x1ec42b1869903b6 0x25c1bc85cd0eba))) (q (q (w 0x2de462802d0e6e 0x3141d488670e1d 0x1cdc05b8105015e 0x223404b8379005a) (w 0x19440858104816f 0x1be2074c02d0e6e 0x1c3c17986a9010e 0x1d54085842f0852)) (q (w 0xb439b809705ee 0x18644cc854c8467 0xbcc2ef88c10aca 0xea216bc2f9005a) (w 0x23403287270466 0x19343d9888505ae 0x199433482b3056e 0x3a408387dd1116)))) (q (q (q (w 0xee405b875107be 0xbdc3aa8379080a 0x223402e848b012e 0x22c5ab405d918a) (w 0x1f743a8811b0df2 0xb439b87270ca2 0x19604b84050772 0x158c02f80931089)) (q (w 0x1d743ab8b570f4e 0x17342e986f90a52 0x41c3ee87510236 0x10141dc802d0e6e) (w 0x1642c38543012e 0x82c518405f80ca 0x2df411d84c3006e 0x41406880d514d2))) (q (q (w 0xac4185806500be 0x17c4320864f067e 0x122c02e86b70cce 0x161c1dc802d0e6e) (w 0x1f9c082405d866e 0x131202fc02d0e6e 0xacc16b40658292 0x193435287b308e6)) (q (w 0x1eac19886650cd2 0x298421780b30112 0x1be459b870f0b8a 0x47408c81150ea2) (w 0x17c04b8379020e 0x17c02e86e280bf 0x1cdc068887680bb 0x834359405f805a))))) (q (q (q (q (w 0x14402581f513fe 0x17c082811710ee 0x21e401687370b9a 0x17e02e874b00aa) (w 0x8d40a180370c25 0x55443b81f5143a 0x17c3a8805110e6 0x1743a5805510f2)) (q (w 0x17601687370b0e 0x24fc04482fd0001 0x10b43aa85e70f56 0x1c1c13b875d030a) (w 0x48409583e101c2 0xbbc01b824d0df2 0x11403181f5046a 0x41c43b80510096))) (q (q (w 0xde40168737020a 0xcdc43c8751012e 0x29a41648ae280bf 0x1cdc02f88730216) (w 0x21e43a88543005a 0xdc10b82748113 0x21cc0628b7d0e1e 0x1cdc05780d101aa)) (q (w 0x24fa049c097005a 0x8cc000c0870002 0x193419e888505f2 0x222c33282b3110e) (w 0xd5c1f080e105c6 0xdc37186f90242 0xb40058b5b007e 0x41c3a8809706f2)))) (q (q (q (w 0xadc00085e68017 0xf843ae888b085a 0x15c37c801b0f76 0x3843de86a90dc6) (w 0x25c1bc802d0e6e 0x1d4408281070e96 0x172412686b28003 0xec00481f5046a)) (q (w 0x41401687370242 0x94517408790f2 0x2d7c02b8719030a 0x10bc04380370232) (w 0x41c00580010e1e 0x2243a58093020a 0x1d4404b802d0e6e 0x234c3aa400190f2))) (q (q (w 0x19c43a587d70de2 0x1cdc082805f020e 0x21e43a88097005a 0x150c00084a30ea6) (w 0x54c3e78bba8017 0x1c3c3aa821714c2 0x2bc43980c50216 0x21e400087530016)) (q (w 0x25c1bc802d0e6e 0x160439b40018ea2 0x1fa2005c001005a 0x25c3a984a30092) (w 0x2074550405f8a86 0x95c0ea870f0f62 0x5240dd87550ca2 0xb439b895b0e2a))))))) (q (q (q (q (q (q (w 0x2c4c04b84050772 0x1b8c1ab8049009e 0x1d72043c74b0086 0x17244118757171e) (w 0x153c08386ad0b9e 0x29e454681db0ca2 0x1b8c0438495094a 0xb439b80431626)) (q (w 0x1d4404b83790a86 0x4005805500be 0x141a000c05d0eb6 0x9401181170dca) (w 0x1cdc4398009020a 0x1744000400b805a 0x18da000c05d0eb6 0x214c0fb867114d2))) (q (q (w 0x176016873710f2 0xb43d8842f17a5 0x41c043c46500bf 0x6ec3aa88530ca2) (w 0x7ec52786b114f2 0x10c58986e301a2 0x25c01687370ea2 0x1744000875900ba)) (q (w 0x24e17b833c8113 0x23b43ae40b3812e 0x26419980e70b9a 0x19042fa888d10be) (w 0x1d5c1ac80b30c92 0x1c9c345808b0ba6 0x1b8c083809705ee 0xf8c08b870f023a)))) (q (q (q (w 0x2663ad811b0df2 0x35443981470321 0x58412f86b9057a 0x7dc4298235102a) (w 0x245a059c02d0e6e 0x2cc04c80b78f62 0x26627780970236 0x194408281ad10a5)) (q (w 0x1ae2073c02d0e6e 0x8d40b0825f035a 0xb439b81f710a6 0x1392074c0e70236) (w 0x1c5424f8753048e 0x21e4345808b0092 0x1d541f180e90e4e 0x39c08d80990df2))) (q (q (w 0xb439b8097080a 0x293a04cc75b066e 0x21e40c48b150206 0x12da073c02d0e6e) (w 0x7dc42982350216 0x1942074c02d0e6e 0xb439b80e901ce 0x1ac2073c0990ea2)) (q (w 0x10c58a86e3010e 0x21e4083802d0e6e 0x1d5404c8751012e 0x43ac808901ce) (w 0x31442b870e810f 0x3a60168737015e 0x7dc11a80370165 0x3a201bc02d0e6e))))) (q (q (q (q (w 0xdc3288087020e 0xf7c073875505ee 0x2243ad80990ea2 0x1d6404b802d0e6e) (w 0x15402e40378002 0x43ac80370e96 0x67c10988f28003 0x214c45e8a2b046a)) (q (w 0xb439b803783ee 0x21e33d865080bb 0x1224307848f0061 0x1c8c17b87f50f02) (w 0x1d743d88b5f004a 0x1740a881430306 0x1a6c5ad80570472 0xe44518877066e))) (q (q (w 0x21c3a78103023a 0xb439b80010e9a 0xc400587548063 0x21fc0a881430306) (w 0x2d6c02b805d0472 0x228c43b83370d36 0x21c081811d0072 0xb439b80010e9a)) (q (w 0x2c24684208017 0xcdc5ad8057004a 0xe434d88a310ee 0x1d340438103023a) (w 0x2e01687370002 0x216c018c0791629 0x2c43c88b10502 0x43a680870206)))) (q (q (q (w 0x2b5202ec02d0e6e 0x752044c5050a46 0x174c3ab8359016e 0x1743a7811d0dc6) (w 0x21c0818a790eaa 0x1cdc43c80010e9a 0xdd4005887b005a 0x1d340438103120a)) (q (w 0x17601687370002 0x1d3404381031209 0xc401687370002 0x29da005c00b00ba) (w 0x1e4371803186ae 0x41c58a887b0086 0x43a6805d810e 0x2c3a8802d0e6e))) (q (q (w 0x229c5af409790f2 0x1d3c0a8842d0e32 0x2d6c0058751020e 0x21c43b8337165e) (w 0xb439b80391146 0x1d6a04cc0010e9a 0x1a94041869907fe 0xaa43328125002e)) (q (w 0x11ac1db81211552 0x10841c1842701ea 0x29dc13e83750132 0x1d643ae81db020e) (w 0x2d6c02b80250046 0x1b8c1ab869b066e 0x21c0818877165e 0x1cdc01c88a303ee)))))) (q (q (q (q (q (w 0x25c000874d005a 0x842041c00b0ea2 0x50c0b2815507fe 0xcdc02b87bb0306) (w 0x40c43b8b5b165e 0x1a6c45181f70472 0x43a680870072 0x2c3a8802d0e6e)) (q (w 0x1743a840398106 0x1d3401c88790016 0xe601687370002 0x1d3401c887f10f5) (w 0x17c13d405d8002 0x2c3a8810708ca 0x21e453c875500ba 0x454371803910fe))) (q (q (w 0x1cdc000874d010e 0x95c371405f805a 0x17400587510086 0x17c3878a790eaa) (w 0x21fc43c87eb0e9e 0x1cdc000874d0072 0x173c3ad400b805a 0x21c081800a8073)) (q (w 0xb439b80010e9a 0x2e1bc80f08003 0x1d6202ec3d10e99 0x6d4391405f93b2) (w 0x21e33987588107 0x25e37c808b0e4d 0x1c9204cc1e50e6d 0x2ce3c9873f0cba)))) (q (q (q (w 0x2de2a5825d01ed 0x39e29f88490d2d 0xf22074c4351085 0x1f0c2d640f18ca6) (w 0x42e32984608207 0x130a0a9cacd08bd 0x209423141618562 0x7561848424835b)) (q (w 0xcc2108c2e508c5 0xbdc3694213885a 0x49c09481d2842f 0x91e34684628467) (w 0x2c12081c50f0205 0x7fa12bc1ab034e 0xd9c1db427580f2 0xace1aa82e284ef))) (q (q (w 0x84215bc15b0a39 0x10b4269421185ee 0xb9644c872085af 0x6d40db8799158d) (w 0xf641ee8638836f 0x1ccc46c872c85df 0xbf61f082e285e7 0x115a1d4c43b09a5)) (q (w 0xbdc31d43b58ac6 0xd741b185dc8773 0x2cfc01e81d886c7 0x76612384fa807b) (w 0x91e3e0818d13e9 0x9ba1e5c5630a95 0x1b0c45743d183ca 0x170a1ecc00701b6))))) (q (q (q (q (w 0x11444ed87c70756 0xa5c5c243ab852e 0x10c60c68b0087ff 0x277a207c355081d) (w 0x1092219c3cf153a 0x6f222bc4211196 0x11960f5809f172e 0x183205bc497016d)) (q (w 0x22743c3448b86aa 0x12de1f086dc891f 0x212c1fa8ab70789 0xc543a644e781ee) (w 0x13ee0008460862b 0x1a8c27d451d8ca6 0x12fc45c878a8a53 0x16660c48504897f))) (q (q (w 0xcfa2d6c8891425 0xb5429c45c386b2 0x22c1e342d585a6 0x28722f3c3e10b8b) (w 0xb144ca45f18286 0x22f40cf84e88be7 0x8d43cb800901a2 0x243fc81f70476)) (q (w 0x1d3a0cfcb930f2e 0x1d4c3a6875909e2 0x2dc3ac45f58eaa 0xcba05bc7550ea6) (w 0xf7c198432f8252 0xabc1f882c28c1b 0x184e12882388587 0x92c49246198282)))) (q (q (q (w 0x186e0028c068497 0x2aca31bc0c11805 0xa8c348463b800a 0x190e21a88ce8c83) (w 0x26d212bc2570b31 0x141b646499286 0xb601683ea86db 0x91a1f5c00108b9)) (q (w 0x405b4247800e 0xc060008300816f 0x1ba326c1430c25 0xa8c308406f8b0e) (w 0x184606e8bf28547 0x22226bc00109ad 0x6ac29740898312 0x194606386a88c9f))) (q (q (w 0x26420cac3df0329 0x2fbc55c83d501a6 0xb2c52c4669871e 0x8c41d467393e6) (w 0x1a461458ab08cf7 0x11a45f583a90e25 0x1a8e0d688128d37 0x1a962348b4307e9)) (q (w 0x1be2353c4690ea1 0x3e407d46ad85fa 0x1ade122845a81f3 0x2a7a369c2970dc1) (w 0x157a370ca9302d2 0x25aa2afc39303f6 0x103c3ab46e582be 0x1d2c3a9875b0df2))))))))) (q (q (q (q (q (q (q (q (w 0x1cec3cf440f8ea2 0x1dba378c76d0f1e 0xb3a383c761085a 0x2b8421242cf856a) (w 0x2ec428547138842 0x2c0c43b47198a06 0x5543a84725866e 0x1d862e785d30e7f)) (q (w 0x1c923c5c10f08d1 0x1b8c086870f020e 0x22c381410d8ea2 0x1cb616783c50e5a) (w 0x1d0a37bc6f70ea1 0xd445bb474386aa 0x22123c9c33105c6 0x794077410b8216))) (q (q (w 0x132446d832681df 0xbce39482f28f33 0x118a394c1c70d01 0x1f1417247ab8faa) (w 0x1ece0bc868885cb 0x1eee3ab86c10ea5 0xac418584e30f71 0x1b8c5b5895089c7)) (q (w 0x1458b47b98eae 0x1c7c08a86ee8f87 0x1f160bb82a2822b 0x13d20f1c08d03c5) (w 0x12c218cc3190642 0x17aa190c15d02ae 0xfcc1e744f5893e 0x2a2c1e743f3870a)))) (q (q (q (w 0x2d243a847c7870a 0x185c39747cf8df2 0x1cbe1ef84688c2f 0x1d52320c1790c81) (w 0x15438a874b0772 0x1d4c00082a30e46 0x1b0c1ea43b9880a 0x4dc277847f0562)) (q (w 0x1f5639380010e46 0xf5447b83450a15 0x1f543aa828100f2 0x128c3a984050736) (w 0x12c0a847d58a86 0x150c1cd87d50012 0x191c1a047d5880a 0x27da3ebc4610562))) (q (q (w 0xfb401c47dd800e 0x199447483f50eae 0x21243a886f916f2 0x15c08e81190f7a) (w 0x41408380010e96 0x1ef44bd89388f7b 0xe6c3ea87dd0012 0x1d423eac4050a86)) (q (w 0x1e45b784910062 0x1b8c3a581070502 0x1f5402a8b130086 0x1f5c2624031820a) (w 0x1d5425282f70772 0x1540dd81890e96 0x8c0b785430002 0x12441a486a68773))))) (q (q (q (q (w 0xf5c25285011072 0x1d4c3de82bb158a 0x8c1dc87230546 0x1c9c1cd803102de) (w 0x41c20285430002 0x6142744031820a 0x2842cd88148773 0x12940c887bd0576)) (q (w 0x28740dd832b0772 0x41401180091146 0x10142a180310736 0xf54158869e8657) (w 0xbdc3d8878114aa 0x12463aa80010e9e 0x173c3ab8b6b0bb1 0x109c14185510eb6))) (q (q (w 0x1d7424889b70d56 0x1d6408281250306 0x240128755006e 0x2c4c39188770022) (w 0x19e459786e30002 0x3d42de8aa889d3 0x4144db86ab0502 0x60c3ae459b804a)) (q (w 0x166c0a884910286 0x2443b804b09d2 0x41401b80110cf2 0x1d5c1ac86448307) (w 0x1d3c248875d0b96 0x1b8c43b80010eaa 0x17340904491965e 0x207414a8b0d049e)))) (q (q (q (w 0x1d4214ac2610eba 0x1be408b840d07da 0x9441278aa90eb6 0x168411e8001024a) (w 0x154414f875a89d3 0x2401289b7084e 0x13a429686cb153a 0x124457b8283052a)) (q (w 0x8ec11c8b2f03d6 0x4140008183143a 0x1f8a0c1c0370eb2 0x6ac3658507153a) (w 0x2c340c2827d0a5a 0xf5c219429583d6 0x8ec2748431081a 0x9443ad8001047a))) (q (q (w 0x14341d5429f8472 0x79c23c84c10242 0x1d7458e875716d6 0x93c3ad86f9053e) (w 0x1d64082829504a2 0x1c8c11c823b006e 0x287459786e31626 0x2c34274875c83cf)) (q (w 0x9428388a70b76 0xe6c195800904fa 0x8ec11c81e70e9e 0xdc3ac8105143a) (w 0x141c0d58b5e83cf 0x2419b802502a2 0x9f40fa822f10ee 0x1d643a7832b0502)))))) (q (q (q (q (q (w 0x6ae0f38011006e 0x942cd88a50861 0xa020d5c1ab0046 0x2445181f50772) (w 0x6ae0f380110356 0x204161844f01fd 0x28436583a7102a 0x2433d89c516b6)) (q (w 0x9c409281a1165e 0x22ec4c581f503d6 0x8c195874f1162 0x4143ac81ab0306) (w 0x34c0ea4081806e 0x60e3a58877072a 0x686000899d0f55 0x291415784e30f55))) (q (q (w 0x127c4ad891f009a 0x10941788ab90342 0x2442383951226 0x401f803b0086) (w 0x25741e6404d866e 0x60c3a8804d0dc6 0x274a0d5c2f1084e 0x11040c181a10ba2)) (q (w 0x105417881ab088a 0x2e4c15187268357 0x1c8c285895502de 0x4c26287531626) (w 0x10941ca80090022 0x13140d041ab8356 0xe5400480110026 0x6ac210841f05e2)))) (q (q (q (w 0x225c3a841ab8306 0x191c33e8a13095e 0x1d4c4ce846101ee 0xc0d58495093e) (w 0x1b8c000800510ee 0x1fda0f3c74d007e 0x11843ab86471426 0x8be000874d0d46)) (q (w 0x4c1178a670ea5 0x13437188470022 0x234c0d542718306 0x10f410441ab893e) (w 0x18f4286870f0c5e 0x206417f8507088e 0xd4c00d80230ea2 0xb3c0048357069e))) (q (q (w 0xdd41ca8427067e 0x108436286470ca6 0xbc44248461084a 0x6ac3a9899d0342) (w 0x150c3a6827103ce 0x1b8c202800109de 0x2ae200dc183009a 0x6c1c789c5108e)) (q (w 0xbc449787f68037 0x2ba2026c74f0002 0x183c37c8751021e 0x134283852111fa) (w 0x5bc5b585cb0eba 0x299c3a982a30cba 0x13c00087230022 0xf5c00d803f0dc6))))) (q (q (q (q (w 0x27141ba801307a6 0x1360268954821f 0xfdc3a8842d138d 0x1343ab87bb0eb6) (w 0x1361eb80010e9e 0x1d7458e87bb0fb5 0x8e42aa823d009a 0x43c39388530ce2)) (q (w 0xf4c4e283d706ea 0x4c53380030002 0x21dc027801b0022 0x21dc371822f000a) (w 0x299c3a98005007e 0x29e2026c0110026 0xbdc0d0410f901a 0x18520c1c74f0eaa))) (q (q (w 0xddc3da801d0572 0xd0418c82d306fa 0x24c496849708ea 0x118c346882505ee) (w 0x8aa049c4610cbe 0x19dc5c086db077e 0x118c33f84b1093a 0x4120d5c45d0c3e)) (q (w 0x132457941e794e2 0x12ec2cb8a588413 0x2a4417482ae845f 0xa5621687be84e3) (w 0xf7c14fc00108d1 0xba61f987588587 0x1e2a17fc0010751 0x31c082432b86ae)))) (q (q (q (w 0xf7c4bb875a869f 0x1d5c5b588fe86a7 0x14e029872286fb 0xe9e00180051165) (w 0xf121d5c30312a9 0x1452f43b98ca6 0x1b8c1fd875687e7 0x1dc01b43fb8ea2)) (q (w 0x10ce0fb8923173a 0x141a21ec5f10945 0x9f2227c30d0046 0x220453d85bb0052) (w 0x107c2da86d088d3 0x17ac1ca891f0aae 0x12f40b581928923 0xbb40b684ec8977))) (q (q (w 0x130657d850485db 0x24ca12bc2571441 0x17cc00444c58b26 0x2c4a271c0510096) (w 0x45c58144e9951a 0x164e08d81048aab 0x37a2cbc1ef1739 0x166e24f84f511a2)) (q (w 0x6e60dc8161067d 0x1d8a2dac7e515cd 0x95a2dec7891192 0xf7c36a42578312) (w 0x17c64698a888bb3 0x17ce15a83df078d 0xea2317c2450455 0xf8c2e2435586aa))))))) (q (q (q (q (q (q (w 0x4f609e86128753 0x17160a3814900dd 0x130a1b7c2bf06dd 0x29320afc16902be) (w 0x1544ad436986d2 0x20643980808c27 0x18f642c81f51625 0x170a0dcc4c70371)) (q (w 0xb742a08757035a 0x10c15882cd0dc6 0x14243a584fd112a 0x1544b686e502d6) (w 0x263c11c820b04be 0x21640a480010b0e 0x14fa048c0910c7a 0x118c34b88250372))) (q (q (w 0x6b60df835908ee 0x72c3ab86e31696 0x6040de8b990373 0x7b411c82510256) (w 0x216439b81490002 0x946048875b0c7a 0x9342e7803d10a9 0x94410081270252)) (q (w 0x21640a480910eb6 0x6e4095403d8c7a 0x1cdc00081ed1732 0x1c8c31e816710b2) (w 0x1c8c31e81491416 0x82c1278b308123 0x1be40488abb037a 0x1c8c42c8149007a)))) (q (q (q (w 0x2b6c0b5817e807b 0x2460a48abb037a 0x67409581a71101 0x127c0f7809102d2) (w 0x24642c814904b2 0x216409581ed1625 0x24e40d6874a82ff 0x8043ab86e300f2)) (q (w 0x5fc09481cd0396 0x59c42c87370002 0x102a0b3c63d0122 0x117c137869f118a) (w 0x225455182b10e9e 0x25b40b5874b092a 0x282c095893900ea 0x82c0b78181182e))) (q (q (w 0xf40b38abb037a 0x21640ed80910eb2 0x524000863d0e6e 0x1fbc3a7403d8e46) (w 0x172c1a9875d084a 0x174c1a2874d0ea2 0x8f403282b1157e 0x2aec0a484bb0eb6)) (q (w 0x1b6c1eb8b6e8123 0x1d6c12f809112b6 0x131c3ac81490002 0xf42528adb1036) (w 0x1c8c55d820b047a 0x1b22048c07900ea 0x1d2c4ad834110de 0xac401e87550292))))) (q (q (q (q (w 0x209402a872300ca 0x4048859d08c6 0xf42528adb1036 0x2b6c00487231576) (w 0xf425287a30046 0x170a048c72310b2 0x1d5c3718b4b0b6a 0x82c0958b990396)) (q (w 0x1b840df8abb10b2 0x131c1588091037a 0x524252881b00ca 0x2c8a01ec03d0e46) (w 0xf601e87230292 0x2022032c0b90e1d 0x6f4391409196d6 0x5fe000851e82cf))) (q (q (w 0x40a0c0c28d0aa1 0xaec30d41038ac6 0x69e54e800900ae 0x156a0d6c49708b1) (w 0x101c0a941b9851a 0x158c0f285510d42 0x7b653387588397 0x82e214842b0bb9)) (q (w 0x7941e8899302a5 0x9462978540849f 0x992137c80104d1 0xb761ba84950a8e) (w 0x11721a9c3590e51 0x281c13e440b8c3e 0x293c3ac449f950e 0x13f63e187588977)))) (q (q (q (w 0x258c35885b71081 0x14260fd85eb0ab2 0x1d5a28fc7ff0661 0x40e3ae87550206) (w 0xbb4276816b0159 0x14be4028736815b 0x24ca29fc9b10679 0x1d622a3c9d30afe)) (q (w 0xe3c3ac457f9102 0x8062a18200871f 0x1d620f7c1ef0eb1 0x7cc3ac41f183e2) (w 0x15f62be875883e7 0x1d622acc5590eb1 0x150c2c145578aae 0x167640687588b07))) (q (q (w 0x7fa252c5430949 0xe143ac41ff8a86 0xe261c48758870b 0xe621c6c38d0eb1) (w 0xe543ac43998a86 0xe4e1c98758872b 0x1d620fbc1f70eb1 0x7e43ac41fb83f6)) (q (w 0x16d647d875883f3 0x1d62251c5430945 0x1b443ac463d923e 0x19e642987588c8b) (w 0x1d6233dc9d30eb1 0x258c3ac457b8af6 0x1a9e4ea87588d3f 0x27f2364c543131d)))))) (q (q (q (q (q (w 0x292c3ac46cb8a86 0x1b563f087588da3 0x1d62394ca910eb1 0x150c5054781956a) (w 0x1eae4d487588f17 0x28323daca990eb1 0x150c56b47bb8a86 0x105e2a184168f7b)) (q (w 0x1d62358c6b10eb1 0x25c43ac47c391ba 0x1f5e3f987588fab 0x1d623eecaad0eb1) (w 0x2ae43ac47e192ea 0x19b633687588fc7 0x1d623f2c96f0eb1 0x2e743ac47e7976a))) (q (q (w 0x1fae53d87588fd3 0x1d623f7c543142d 0x150c36747f397ca 0x1fd649987588d9f) (w 0x1d623fcc54316f5 0x18743ac47fd97da 0x19262a186488c3b 0x1d62308c5430c21)) (q (w 0x196c3ac468f8d1e 0xe6e2a1839a8cb7 0xb1a405c543182d 0x150c0a842c78a86) (w 0x1e5e3cb875882a3 0x1d622f5c5eb0eb1 0x121c3ac4027804e 0x3a60748758890f)))) (q (q (q (w 0x3b239ec73d0eb1 0x203c3ac40ed8a86 0x1c162a18704901b 0x2812407c8bd0eb1) (w 0x15e43ac48138a86 0x206e44787588af3 0x91a12cc2590eb1 0x67c3ac42478a86)) (q (w 0x17d62a185f4833f 0x1d6205bc543016d 0x150c4fb4037806e 0x207e2a18a54903b) (w 0xcba334c6690eb1 0x15dc3ac432f8a86 0x1c4e2a187128aef 0x1d62172c54305c9))) (q (q (w 0x23e43ac46d38da6 0x157e2af87589043 0x1d62234c4690eb1 0x13d43ac45978b2e) (w 0x9c6138875889eb 0x1d622cdc59b0eb1 0x6c3ac44e389c6 0x13602687588037)) (q (w 0x10f21f9c54307e5 0x43c3ac443d8a86 0x1f1e3e38758821f 0x1d6213ac54304e9) (w 0x12443ac44338866 0x131626287588923 0x1d62284c5090eb1 0x1e9c04145438a8e))))) (q (q (q (q (w 0x151e5bc84748107 0x9f2367c0010d9d 0x16c23acc6b110da 0xf342cc88190a1a) (w 0x2a1421384a305e2 0x1b8c3a787451546 0x442486c50062 0xa0c0218863020e)) (q (w 0xa0413a8b111542 0x1d2c2c08a87043e 0x4821e6c75500aa 0x3cc49d83cf013a) (w 0x6243aa48278432 0x209c03d43cd879a 0x7ec358839302fa 0x10c43183cd0976))) (q (q (w 0x2121e6c5811622 0x2741d980f30432 0x1d3a03dc3cf00f6 0x1ec13d40318062) (w 0xe440188392810b 0xc204ec581043e 0x212018c581043e 0x274457803103f6)) (q (w 0x218c02a83cd09de 0x1ea018c5811622 0x218c0fd86b10726 0xc4040872680f7) (w 0x9b2018c049009e 0x2e421a828d0b8e 0x2761ab84d2810b 0x45c37180f38ea2)))) (q (q (q (w 0x1c3c58180430f62 0x197c42486c5010a 0x1cdc22f882f08c2 0x12243a841fb8062) (w 0xcfc1788357083a 0xf3c37182b10682 0x220c1c8804307aa 0x2c4c0fd874f01a6)) (q (w 0x1543a584610c8e 0xc43ae89850eaa 0x34c1c88aa283f7 0x12142b187288433) (w 0x1d441e786f91782 0x119c33d426d8eb6 0x9b408988a10e1e 0x17b4414885f0b9e))) (q (q (w 0x19bc33286670eae 0x1d4419883570e76 0x1d2c018873710e2 0x1d7408287b100aa) (w 0xf3c1eb80430dc6 0xece238866284db 0xecc387811701e5 0x9b41ba839303ca)) (q (w 0x41402187b10dc6 0x1d2c01887370eba 0x84c3a840f380aa 0x18a43ad8823126a) (w 0xf3c33180ef07ae 0x13d403b870f03ca 0x8643a780f30182 0x2c4c01887370eba)))))))) (q (q (q (q (q (q (q (w 0x3ce5f188d28183 0xc44c280c103f5 0x27604e874a8183 0x1d543a586430e1d) (w 0x1c9c0f280b683f7 0x1d54579872684db 0x7943e443b38ea6 0x1dac2b0845a879b)) (q (w 0x11c605c800a88cf 0x602242c2a91281 0x46c34544898876 0x1606039839889a7) (w 0x95a2e3c66505c5 0x30c082462997c6 0x199e02787228c87 0xde40a9466f8012))) (q (q (w 0x1d4404e86e28e53 0x420848278002 0x196032874e8823 0x2e638f80b90f05) (w 0xf0a28dc51b0b61 0x35408243c386b6 0x6bc59687a68e3f 0x12b426187528f4f)) (q (w 0x191c26380830b86 0x117423080e710a2 0x1c8c2998b6b0002 0x4400986e306b2) (w 0x20a643b803f1626 0xcf428684f31235 0x1a5c32381b30a7a 0x1174424846110a2)))) (q (q (q (w 0x1c8c2998b6b0002 0x8c01d86e306b2 0x2c4c4148009004a 0x17ac3f1445d90ee) (w 0x1a1426a44f38f02 0x1e061bc800c8d0b 0x1ccc5b98b510d09 0x82c30487808d0b)) (q (w 0x20a605e83d08f03 0x1e143c182450819 0x54a415c08b0216 0x42c2b1840d0446) (w 0x1bfc385870906f2 0x20ac393410b8dea 0x4424410b8216 0xcc437fc6650deb))) (q (q (w 0x20b606a87ba9057 0x1ba2417cb390ec5 0x12944ad44b7896e 0x20c656d80088dd3) (w 0x1e3a419c3791359 0x34442a48359772 0x624274804911ea 0x172c2e48b83094a)) (q (w 0xb3447a82de89d3 0x1c4148815f0332 0x2a3c0de83ff00aa 0x184c252818914f2) (w 0x20b4588800501a2 0x66639185cd09d2 0x240dd80d1093d 0x20b40cc813f0296))))) (q (q (q (q (w 0x1d8a0a5c72309d2 0x3c42304199867a 0xb7e0c486e881e3 0x175415585830b3d) (w 0x57c08b88ef059a 0x4ac5cc810502d2 0x34447a8a87177a 0x1544ad84a50012)) (q (w 0x52c0de8049009e 0x156027805505be 0x15420a5c873150d 0x1d743a7870f086a) (w 0x6ec0a5812a82bf 0x1560278055027e 0x1c8a081c1030eb5 0x241c3ae414b80aa))) (q (q (w 0x2c2d3815282d3 0x6f60f283790d42 0x3c216fc3f9079d 0x2fec3d240f18002) (w 0x1d44397875a87ff 0x5a60b4873688c3 0x14aa023c0470ea1 0x19ac5c74415882a)) (q (w 0x42a24fc36711fe 0xc14365410b8002 0xa1414444e9855a 0x2d405885ef0bae) (w 0x4bc09a83cd03ca 0xa26045862e850b 0x8e2295c53f067d 0x14fe094824d16aa)))) (q (q (q (w 0x8522c1c84d0ed5 0xc2415d82c51466 0x167e5f185f0842b 0x19b414d86e10255) (w 0xa6e5f186290312 0x1dfa1b4c3690c1d 0x51e0a388e505d6 0xbae29f86190255)) (q (w 0x14fe15583970cf5 0x174411786d507a6 0x17340028be30ba6 0x174c11783d28c33) (w 0x6ec282422f97c6 0xaa415580870b66 0x5942e985d109da 0x2f8c55e81ed178a))) (q (q (w 0x19ea117c22f0c32 0x149c2e886d50556 0x155c1328b3d15e2 0x7b45e2816517c6) (w 0x2bc436a45278afe 0xe142cb812b0ba2 0x2f140b28be30556 0x26c117852703da)) (q (w 0x2f8c01782710a4e 0xaa43d5409b800e 0x1f9c34f8b3309da 0x1a9c38c81ef0fca) (w 0x5945f1809b0056 0x26e11781ed178a 0x7e409485cd0f85 0xf4c2198009031e)))))) (q (q (q (q (q (w 0x52430c8be314b2 0x174c04d81ed045e 0x7e400441658ba2 0x16cc04341ed8d3e) (w 0xc441388b330576 0x5942bf87eb005e 0x8bc04d81ed0ba2 0x26e5f18bc50c32)) (q (w 0xe5c2e685d10cf5 0xafc1608311000e 0x2f8c01787eb055e 0xc343ea41658136) (w 0x64c27680150012 0x7b65f18531024a 0x15fc1c683850ba6 0xaac04d802f0fd6))) (q (q (w 0x7be2e88be302ca 0x15fc2e983cf03d9 0x26c01782710fd6 0x17445f181650556) (w 0xd14188416583de 0xbc3f58165000e 0x5962e68be30136 0x220f6c2bf1469)) (q (w 0x2c6416581ef8726 0x25fc15485d10cf6 0x173404d8be303da 0xae0b286a70056) (w 0xac156834512fd 0xae04d8be30d4e 0xab40f6c5d30f55 0x59401584ff0b9a)))) (q (q (q (w 0xaae4698008845f 0x19ec58c82cb0726 0x173404d8be30ba2 0xaa40f642c1845e) (w 0x59401584ff0b9a 0x49c2e8858483db 0x6ec1d58433029e 0xabc51e82c90b9a)) (q (w 0xb045f182c5010e 0x8bc0b2809b03da 0x49c2708584829f 0xb242bc81928593) (w 0xb140a78087097a 0x7b415782c1141e 0x173401581a3045e 0xae5f1809b02ca))) (q (q (w 0x1d42043c637165d 0xa845bc809b8b9a 0x1d7417b84050e1e 0xcdc277817903f6) (w 0x640d281d2829f 0x130c02684a082cb 0x4c3e1806114d6 0x241cd8011001e)) (q (w 0x32406780cb04e6 0x59409381250532 0xfdc01982a9035e 0x3e2e985cd023e) (w 0x40409382330031 0x6bc08f85d3001e 0x3e01982ad0552 0x258200cc2e50e99))))) (q (q (q (q (w 0xce4d58309065a 0x32619e88870b8d 0xfd2065c3090b69 0x14741e240cf87da) (w 0x1431b80568203 0x2f8c3e1411f800e 0x20844a1827082cb 0x9c448a41a397c6)) (q (w 0x27cc0f741d3855e 0x2f8c56d41ed879e 0x2bf417087fa83df 0x172c57e41fb8b96) (w 0x10bc28f422f8552 0x120c35e84551046 0x1c3c3a886f10b16 0x29408385b701fe))) (q (q (w 0x13740b6816b130a 0x964263822f0256 0x7cc038856103f6 0x157c32d82650fea) (w 0x12141eb85eb0726 0xc942e481ed0012 0x1a9c1818329060e 0xac154802f0a4a)) (q (w 0x2f8c2bd81a303a6 0x1f1c33d402f83de 0x7bc1558be30726 0xe4c262407197c6) (w 0x1c4079800903da 0x14a2017c02f03de 0x15f43fa4071856a 0x44c23740a58a86)))) (q (q (q (w 0x76c2b0855881e7 0x5b6000840a81ff 0x1a6c3528357096d 0xf7c17141a38002) (w 0x7b61ab82fc83a7 0x7be21d828d0dcd 0x24ba0f9cad313ad 0x6143f741fb8002)) (q (w 0xa456a422f8526 0xa60c687eb17c6 0x423f82250791 0x9ce000845e8467) (w 0x1861a481bf00c1 0x107c274838b055d 0x1bfc1db41bf8896 0x2e000800a8533))) (q (q (w 0x2c0a150c3751395 0x17c12f42ab820e 0x4dc14442ad8aea 0x422d42c18002) (w 0x6d600081b48593 0x6c20d9c0010365 0x411541b18002 0x89e00082268457)) (q (w 0x1032116c0010459 0x440342e18002 0xc1e000841285cb 0x3da188c001138d) (w 0x423140f78002 0xca6000892c864b 0x11f2196c0010db1 0x424043858002))))))) (q (q (q (q (w 0xf2600087ca8727 0x16521fac0010aa1 0x432c440b8002 0x104e000846c881b) (w 0x1b0207ec00101f9 0x4363442f8002 0x117e00086cc88b7 0x1cea231c0010db5)) (q (w 0x43a0446d8002 0x11fe0008ae888fb 0x1efa1d8c0010761 0x40db44818002) (w 0x76600081d8836f 0x139a108c0010421 0x435244b78002 0x54e0008152897b))) (q (q (w 0x1ada262c0010d45 0x40f144e18002 0x139e00085bc83c7 0xa52049c0010125) (w 0x407342958002 0xcae000832a81cf 0xd520d5c0010355 0x424543558002)) (q (w 0x72e00081ca8917 0x20a127c001049d 0x40af40838002 0x1186000846082bf) (w 0x272244c0010911 0x40c0409d8002 0xb5e00082d68303 0x119a238c00108e1)))) (q (q (w 0x446344678002 0x40e000810289d3 0xa220dec0010379 0x400c42898002) (w 0x33e00080ce8033 0x1c8a000c0010e51 0x34435844ed8062 0x11a60c6846889ff)) (q (w 0x222117c129045d 0x87c0604089863a 0xc601880548183 0x8da02ac14d0f15) (w 0xb9c093816b0402 0x806275820e82d7 0x83e39b86a10e4d 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,522480784801194034),(5,517964540790104090),(6,846849518089030855946956030024),(7,306290688400543963384553689078811103207471),(12,8634058128876406464538),(13,15772377202),(19,995415378846400626),(20,76171182131349937166835826),(21,1058472921126355058),(22,32342123342444150420537391),(23,129208120172658),(24,8523238031402942226478),(25,76171182131347190535807111),(27,102816619380850),(28,1974392),(30,15503646766),(35,9150666050929377599622),(38,15771689074),(41,13892640814),(42,8523233532199616700531),(46,118761350283350),(47,1139534962686836850),(48,5903611202507966652465),(50,119857236893723),(55,1035928528602734689),(56,463919145969901590),(61,968376734557823090),(64,118210050842758),(65,1360182754642108454),(66,940939013525403961419945697309),(67,1286289),(68,8670987630975357657242),(72,11142914363603156426799),(73,4243233078744349106255),(75,100065759387671),(76,102262299353139),(77,2072672),(78,927794855726546961),(79,1085468127255675049),(82,9150643533480057020530),(86,614090803631881119930512515220),(89,91282533493061179851276335),(91,1053968764427460658),(92,9150566931048664883227),(95,8634098644228005576842),(96,9298199462872781086752),(100,3579064711052628934688),(101,8670956121173276180594),(102,1058466873409249419),(103,544988887400054809),(115,62129386946608),(116,563012631691485213),(118,9298276019114752237646),(119,37783396492986988307603485),(120,47834259308566),(121,58491143595836943734513836760932999200),(123,420),(124,623988277582909994478114914452),(126,307045703955184262902547415072),(127,124252666609715),(128,48384350765078),(129,9298276037814301646908),(133,623996741244247920398138277975),(134,123159195025441),(135,71031291772857637833588850),(138,1116981226327212048),(143,113261375889555),(145,222104838832168),(152,31131758528153741401669642),(158,136901480013993),(163,71032730817071915745009831),(165,8523359635189950996526),(167,5755866086190589894703),(168,69521278376644494291419251),(169,63779392602162),(170,1117019163707097185),(175,9298140883638408863804),(176,127558852329543),(178,76171477279255116050219122),(179,96768433111086),(180,138550948626493),(181,5030631863352111817015977063891059),(182,311),(189,13355924648406880313355),(191,544999334170386520),(192,4612231017210392829981),(193,1053968771273375823),(201,9150666051479267508390),(202,36574286124867380379582496),(204,12323433960810652237898),(205,7707625169460437423097580949741640),(206,98967926169768),(207,12550856818),(208,126458199138378),(209,343041848581133682446881382027504432832544),(211,65289927201415417851674762),(212,1824007880823758854),(213,20106885893416393068330141798646513702),(214,896306371617738378730550288463),(216,1360113478899417126),(217,166029477404714),(218,166029477404710),(219,91282754872004460325232678),(220,562982392370012186),(222,37783175023969513712836634),(223,581898015048859899945064489075),(229,37783396492986988374745143),(233,12987052816778589241376),(234,1058466323049865370),(235,128658296430691),(236,58830449360938),(239,13651153627726985224245),(241,11437373171306787553299),(243,87971467444358),(244,34456525915544702910005266),(246,106389051186294267465375761),(247,309521584070576445756839034909),(248,102816485367922),(249,127008023060646),(251,102816619585650),(252,100617327632498),(253,563003285842837578),(255,819754100241612915),(256,5030634338325422321666999583088808),(260,886401642377635721902182293551),(261,1747449987975569480),(262,12685074613),(263,837769593967050778),(264,486447589735653418),(265,12987070831177367224352),(266,8892389116448727556303),(267,12322906979730530623505),(268,127008291610771),(270,1040455773166362759),(275,1396146674501828646),(276,11437499272096421175318),(277,1396146674501730326),(278,1396146124410372118),(279,8670811987840976789619),(281,6936868843000473018281953585455155),(291,8670811987839701573747),(293,100617461899411),(295,66499000275189672045895722),(296,623994626214584615929455706284),(298,136901614207129),(299,9298240006267967332527),(300,1058473471284396146),(301,1135030266030686301),(302,3449203),(305,131955220553809),(306,124258908258418),(308,1414163272303001642),(309,1414163272303001626),(310,8634112154473709068347),(311,6368825186185023938097789209231366),(312,1058472920589369458),(313,416),(314,950359589014364275),(315,12987016787981905428497),(322,34760565182894980355907613),(324,11437526309087280939033),(328,139100906021032),(330,4612231007314721300560),(332,53332488618016),(333,8855495628299160641650),(335,53332220182560),(336,1666456670857748530),(337,56628540203050),(339,220457719136328),(341,10537295905),(342,76472896852210410891444338),(345,12987016787981637378080),(347,33853797224871843798065196),(349,127008090284239),(350,102816753819818),(352,93696215596118192817561625),(353,544988887064903712),(355,981902930159394931),(356,66528238829624),(359,12618036865563303231567),(362,1657386792527667271),(363,563003285842821152),(366,97863179329587),(367,123709488251033),(368,563016481593032760),(369,1585320401054597152),(370,563003285842886688),(372,118211795427442),(373,1121499123834781831),(374,136355549880457),(375,1837521980254511180),(377,7626800098753644282063944331755574),(382,12986944724889504055321),(383,563003285104230429),(384,8855085730906832756774),(387,544983387359035417),(389,126458200178759),(392,508960090381549647),(394,12618554848791562485782),(395,123155504037921),(396,1630361895557537869),(397,1504253408134668358),(398,1139539913509036205),(400,1612345298024603689),(401,61147003124512628533347499552801423432),(402,424),(403,1504258906229702735),(404,481935743771099215),(405,436897547668365329),(406,4243215057748501389391),(407,9334894774494520754291),(408,1585320401323098144),(409,1558296054712582170),(410,1139531116342124698),(413,1504246261309063238),(414,183623811194954),(415,183623811194950),(416,183623744045126),(417,1035928531555958918),(419,138548934877277),(422,896306371543924372040243961903),(423,14698152093),(425,34155954825249060334985233),(426,4612194978516896579613),(433,1747449987371507729),(436,8670983143871089336518),(438,1035928531287408787),(439,1085494517682487497),(441,123709286916241),(446,111230030490288337657135151),(447,34457559077345613054541842),(448,846853145309220565352855535686),(450,563012083009781840),(452,120410819158130),(454,117112149532786),(455,120410953375858),(457,63779392733266),(458,120410684416114),(460,963886882650996851),(461,119861196939379),(467,1695879),(468,12618117929805699014681),(469,71032730763038616022532234),(472,1080977166776893528),(473,108207494967663784778072111),(474,37783396492986989851140125),(475,1585320401323032608),(476,1932092624492707862),(481,12987016787981905887309),(482,1540279456911474710),(483,1540279456911376406),(484,4464580488031405129753),(485,13651153631026661310514),(486,4243233054552609906714),(488,517946396431958042),(492,8634062628076712738963),(499,1837521980254421017),(501,432),(504,136903762043084),(505,837770147750010995),(506,563016481593065532),(509,12987588814957059964960),(510,119311441690777),(511,9298276029016866521177),(512,1117015867454570701),(517,4612194984014454849553),(518,26391433527334),(519,614090803521236687583271387168),(520,30790016974870),(521,563013731606028348),(522,995413179554685074),(523,121510196109427),(525,120960977551507),(529,990912328102002771),(535,544997684231733304),(536,129205234262155),(537,8338910223695779127410),(542,8375664083211111260275),(543,37480131907821365445066780),(545,123709890977992),(548,139103053766856),(549,121510733349021),(550,1139539913039519898),(551,129758144356491),(553,12550643865),(554,8855419053355559501905),(555,76170591763467142023053466),(556,109412398870107956041179215),(557,563013732679901276),(558,1196145),(559,508963937799495697),(560,1117015858729320480),(561,66527433523256),(562,72844680538322124993282214),(563,7748434218219788238904),(564,9335110974215608688754),(566,508960090113040416),(567,7140032177226189398194071995605024),(568,4243165518152532975645),(569,12618090910408166268998),(570,12765628834750780792858),(571,3383355),(574,544997684231667760),(575,1135026959375073312),(576,544988887400505424),(577,36574286156395326617550880),(578,1117015867454496920),(579,6936818041063652671602),(580,4612231017210728374301),(581,4612194984015663063088),(583,8634112177563386011744),(584,1117016967099867250),(591,309519165923789312967666040849),(593,15436898419),(594,15705333875),(596,116010826260627),(602,891425031574052344718489354278),(603,66194370657973198062354454),(604,14429134931),(605,842266599142613106),(606,76169927396920719559032864),(607,1080987069696835665),(608,9298240006267967348906),(610,508963388580814865),(614,36573880323514957748928556),(617,1117016414861140025),(618,931039717331005828323848421448),(619,1116992773346967574),(623,1121523315976511686),(624,544999332492271641),(625,127008023109746),(626,1843312),(627,70730425516595134570651674),(628,1360145915297783846),(630,14429937710),(632,111829881547431942942285874),(633,8338914727845095194738),(634,1058472916428152946),(637,428),(638,1035946125620830322),(639,103366643572850),(644,1117016964952383602),(648,109411956121223638827786285),(652,123617277286611945135743031),(653,14020088496555383291949),(661,100948663637102303665315858),(662,8080516178031825715357),(663,76171182126839191989338268),(671,5111781309412621775474955117543538),(675,856720399398518237010145697818),(681,9298167934925336166493),(682,15100780691),(684,134155586650226),(685,32989308665882),(686,114852565094406981922807837),(697,7626493056676983223126425174900808),(699,1121520566325100658),(703,1062978720179241074),(704,963886882651021427),(705,9150580471538992431218),(712,101167351988371),(713,15100756121),(715,68312352552513623454531698),(716,1062978719843836079),(717,71032915280008501645238386),(718,842271545871089778),(719,71032915284523648158122098),(725,9150593952648576835612),(726,13023865240132715667473),(732,3473467),(735,4612194984015730008106),(737,1504264403250888721),(738,824254950284402785),(747,213856219643910),(748,106390084357094681826557981),(749,3911169165217732329512),(750,213310893555784),(751,222652312666118),(752,224851335921670),(753,224853617901608),(754,1058472370967634059),(755,12618009843414642122777),(756,3481969),(758,3547451),(759,481918149437308975),(760,8670987648569691291822),(761,103367622153040725921095702),(762,111834272426527470155358258),(763,94909975052706117683920943),(767,3318049),(768,216057524879400),(769,218256548134952),(770,220455571390504),(771,3187043),(772,3187015),(773,1138734),(774,12987052816778924843040),(775,123709622509772),(776,986405978688807027),(777,8523413693229088161926),(778,3099395317538511470598),(779,8634112154473641828406),(781,1035930730914758803),(782,1058469622188793970),(783,3547447),(784,4427475311459307946008),(786,7708187196958688130282974519984208),(787,3579078221850168524829),(789,14020088512500852293692),(790,94905289007684416478355482),(792,195168951697480),(793,3285347),(794,222656742391880),(795,10537296017),(796,224306009833544),(797,1035948325248549011),(798,1017933926604423282),(799,1008891537675518010),(800,91277847448039477437923375),(801,10738704523),(802,9298276030116244635762),(803,3514703),(804,8670987648570161209459),(805,186372858675272),(806,136904701305001),(807,1135037413930401981),(808,14698127513),(809,3514711),(811,13356005721448725102666),(814,56628540211247),(815,3514715),(816,222108463186019),(817,11585118278274758623261),(819,1105966),(820,127008291610738),(823,9799024686),(824,126456119574702),(825,9150666051479267893383),(828,102816619479154),(829,76171477279255118197964914),(830,3449191),(831,3481959),(832,31133049948876931300982831),(834,4192877687674215211631825992392432482469347382),(836,32989308600346),(837,136351656902713),(838,3481963),(839,76171477216193176596013170),(840,14020088509751536082989),(841,3911169165215450349574),(842,8486470661088258408595),(844,13651153631026661179442),(846,871584748658467005220858331168),(847,124259109585010),(848,517946946456313882),(852,10537353369),(853,120409141239947),(854,12987192428367037726752),(857,9298001285247925452954),(860,102816753819802),(861,1139544860908814445),(865,1053958323832209555),(868,1040433780785995891),(871,623996741465770981068261556284),(872,118761685409906),(873,9334894770645156020338),(875,7140032177226632345236223594078240),(882,12282372265),(883,309521584070576447957808676896),(890,413),(891,123155772473377),(894,1117015867252736089),(895,353),(898,837770147146031219),(899,9298140911124588765262),(902,8043618171438351753274),(905,8080637785666051260531),(906,71032730812578761746538634),(907,12322934004627232448591),(908,1058470170803470504),(909,1040455772629557383),(911,12550668427),(912,12766200861180406939674),(914,13892845725),(918,846820506821127387566534443087),(926,70729060313450380912541810),(927,1117019166458962054),(929,8855274878243026100282),(930,990912328974688403),(940,6936818041062712983666),(944,132506587684998),(948,297137346941367964621597106216),(949,134154512908402),(960,56826829549478661405584010258208637000),(965,837770147146121331),(966,1067476819429982364),(969,123323420671523352985853984),(971,102816619257970),(972,36574175471421786637852720),(977,127008761110697),(979,657601419482112047),(980,12322934001327489499206),(982,972895731240788172),(983,111227595520068409375907920),(984,88519075405915),(985,481918149437284378),(986,1121520564580032626),(987,9150593986187708997784),(988,111230030490288337657126959),(989,6899902034917157068915),(990,8486340044054076735603),(992,129205167079563),(993,9298276030114096889970),(994,463903200903553035),(996,481917599077490714),(998,1058459725509836934),(999,123155772538913),(1000,5973401625),(1001,3099395317540793450536),(1002,71032952232058840738758770),(1003,846779546565165170),(1004,8523364131641947734150),(1005,2072696),(1006,8338874179505261527154),(1007,1058466873409683663),(1008,8338770595064497520754),(1009,120410952908914),(1010,1121520564311597170),(1012,8338910223695174844530),(1013,1058472919582457970),(1014,120960977617043),(1015,6936818044912748806259),(1016,138546586230899),(1017,1058472919582482546),(1018,1099007517198532722),(1019,1974368),(1020,69521020050158875686846579),(1021,8707921672960638042284),(1022,828762947488817266),(1023,115456841883737),(1024,17833685210871661313736710),(1025,123709756620947),(1026,76171182126839191989092411),(1028,1360145915297792047),(1029,950361788238839923),(1030,120960977100914),(1031,842273747041992818),(1032,4237642543515028428393852329292736487647207468),(1033,579422134970316159343226077299),(1034,136351858401432),(1035,129207382007947),(1036,121504357154906),(1037,1058472920119394418),(1038,6899902032168378056819),(1039,981904029939548275),(1040,120411020517490),(1041,3514721),(1042,3481935),(1043,1008919575893082144),(1044,4243160996958571937803),(1045,53332488683552),(1046,842273197621600371),(1047,8265105228602035347534),(1048,127008760807562),(1049,103367400765086945107173401),(1050,9298276029017134923869),(1051,1013431426891784399),(1052,1040449725382910154),(1054,3481903),(1055,13892731014),(1056,1135043461982617789),(1059,14698111110),(1061,3449175),(1064,3547439),(1066,828762948495360138),(1070,9150593984536427307062),(1071,3416445),(1072,126458267320526),(1073,12550668435),(1074,102815075745926),(1078,842269349062525062),(1079,120411020517523),(1080,15101272218),(1081,12550627462),(1083,1196110),(1089,14698152083),(1096,1896072624640409638),(1097,1085494517078286505),(1101,13208413754460270542886),(1103,118761685950611),(1105,102816686727315),(1107,129206173802669),(1109,129758144512139),(1111,8634062630277010899082),(1113,13892731018),(1114,9298154412583192723617),(1117,8633918497494601515146),(1119,1918659564040838266886),(1121,108202661326189092844003375),(1126,120960977617083),(1128,129207784136843),(1129,15772434571),(1131,111225640025575111036100625),(1136,109411771653779054783848495),(1137,3416427),(1140,12987016787981905813536),(1141,1695790),(1144,12987070831177098764368),(1147,1035946125889749126),(1150,118211191816345),(1159,121510464995532),(1160,102261762416683),(1161,120410617782426),(1163,1843324),(1164,8043730777923791315082),(1168,123707608735891),(1176,127007620407462),(1178,136904298914002),(1181,1013413832088191132),(1186,1139539913509298381),(1187,13577312604388663763017),(1190,1085494518957400233),(1191,12987052816778052313120),(1194,8670987639222433071242),(1197,8523413693231168536710),(1198,1261601),(1202,14430126169),(1216,1310747),(1220,195164521971718),(1225,120960976576539),(1235,9298240006267967611082),(1238,12618009843415447429145),(1239,792729753094414482),(1241,1504264404458922058),(1244,1058466873409667279),(1245,534850550051423518200243028102),(1246,37783396502006285545832488),(1250,14430126215),(1255,114852565094406983399596124),(1256,14497275975),(1262,1085496717980950733),(1264,198465338834984),(1267,14698373280),(1270,127008761258150),(1273,127008090284167),(1279,6936818045460759527558),(1281,13577366650333038387277),(1284,8560329705972183711912),(1287,1085496717980852429),(1288,71032730754029767500349595),(1289,12322888965331752706065),(1294,102816619479187),(1296,9298240006267967209642),(1297,71032730812578762820239498),(1299,1843320),(1300,130306826453197),(1308,986399382491603098),(1309,129207784521867),(1310,129207784562827),(1311,1040445877025063113),(1315,36272091640008665385730100),(1316,127006881923177),(1320,11437526291494759424041),(1321,1044962121035997319),(1325,1121523315976560841),(1337,123709488152729),(1338,986406529786921107),(1340,1058448728716075162),(1342,14020088505352482938909),(1344,103916399558813),(1346,120410617757883),(1347,102816485294234),(1351,1058449279075868826),(1355,13355929156955920621615),(1358,14497276039),(1362,100616522227758),(1363,1121523865061097589),(1364,1135011021960085660),(1365,1121523315976298665),(1374,8523413684433464967302),(1377,1040449725651321031),(1378,69823804979453883109982342),(1380,111829918476942290041921591),(1381,129204025663563),(1384,11437499272096421175334),(1385,15638126793),(1388,14429134919),(1389,15503999111),(1390,139102919409821),(1394,11585118260682304167978),(1395,13577312602188029493265),(1397,224308023312483),(1398,12550668445),(1402,13577731441903123890273),(1404,120409074057386),(1407,12765583798204147130397),(1409,10738704531),(1413,100617260753031),(1414,842273747646120104),(1415,9298276030114432434290),(1416,11745247370),(1417,1433746),(1421,986399381686542483),(1422,1974396),(1427,100616455323795),(1431,1196177),(1434,13872496542763753201720),(1440,9298086833846011830353),(1442,2039904),(1443,13356577678601401155626),(1447,9150566931049000927325),(1448,9150404784419448447030),(1451,103367622207080622914215958),(1453,12349530247),(1454,120410617364555),(1457,8080516174183870578843),(1458,1139513522210095258),(1461,131951059410991),(1462,109412398870107956040917039),(1465,1824026575072108616),(1467,1837537373954220104),(1468,119857237205085),(1471,15089702393262884872232),(1472,1842038771873669164),(1476,15101026461),(1479,106390084321065885076029457),(1480,1058466873409659027),(1485,1085496716705767594),(1493,117581244339748101895807014),(1494,7969952807728964673689),(1495,129206173704365),(1502,76170997447705630625464474),(1503,128648968003659),(1505,1085496717980688557),(1506,1058473471284658290),(1508,1062978719373934731),(1512,111829881506892948957519927),(1516,1058466322579603590),(1521,129208120270962),(1523,9298275989428407902297),(1528,10537345171),(1530,1040432681274572938),(1531,9799082118),(1532,842273747645841542),(1540,83571004678233),(1542,10403070086),(1545,102814606057617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2211bc85107d5 0xb8a173c04b1722 0x11b43d044eb9682 0x147e1c7841e8a3b) (w 0x149e2178ad91135 0x173c0928baf0401 0x2e6c41c844f031e 0xc0c154836b0a42)) (q (w 0xc0e0b786888403 0x104427d85450771 0xdae122808b09c2 0x103434b84ab0a75) (w 0xbec0bd43b98dea 0x9a400e826a82f7 0xbee4888754803b 0x1f720f3c04f03cd))) (q (q (w 0x158c209444f97c6 0x84628782108827 0x152a0c5c18b1791 0x57c3ad44ab8956) (w 0x1fe03f82ae89c3 0x148637681090e39 0x1a240b881771001 0x9ae1f585ed04d6)) (q (w 0x2822077c0ef0e1d 0x2594170452997c6 0x151609b85268a87 0x154652885db0a95) (w 0x27141ba804d0e41 0x194427d865f0736 0x4140578a730dee 0x144009803f020e)))) (q (q (q (w 0x13410b87548aaf 0x85e3a787510dc6 0x157e1e9881f07a9 0x131c34584630eb5) (w 0x4418b84c307ee 0x27cc1eb8557007e 0x279c36445758596 0x14083855f0aea)) (q (w 0x117429045758596 0xc5c06286f90ba6 0x14083803f020a 0xd6401645218aae) (w 0x1b8c3ab874f0eaa 0x1c8c5b588770e6e 0xfc18b804f0ba6 0xb62908557000a))) (q (q (w 0xb2c1ea838f005e 0x105c08242cb8aea 0xe6c182850a882f 0x174c5b581b302de) (w 0xc5c30783eb10a2 0x2cc40589c48a17 0x279c02787230022 0xfac42885d316d6)) (q (w 0x13c39184a30a16 0xc5c083801307a6 0xe6c1658557007e 0x1b8c084870e809f) (w 0x13c026802c8167 0xfbc2508644805b 0x20841c7861d07ee 0xfc18b85cd005a))))) (q (q (q (q (w 0xb62ab82cb009e 0x98a026c95d108e 0xf54158833f163a 0x5a42d084fb0c8e) (w 0x37c03b80af0d42 0x1840da404f809a 0xfac3238851067e 0xac4095803509f6)) (q (w 0xf5409681430146 0x92c593859106da 0x1cdc083804f0e4e 0xff43a580430e46) (w 0x37c03b8045079e 0xd63e786f7009a 0x13ec3238bbf0681 0x13f427a83d50562))) (q (q (w 0x1bdc022874b006a 0x1343a780df00ee 0x13e0a78754806b 0x1d42030c1690d41) (w 0xec0838105006a 0xf5c15d40358dee 0x4260ed85ee8147 0x92e1e783870011)) (q (w 0x190c01682ab0011 0xd601a82ab820e 0x2462059c0b30df1 0x2cc16f81050042) (w 0xd402682ab020e 0xb412583728557 0xb7a165c3f90497 0x124c0228027082e)))) (q (q (q (w 0xb2e08383f90596 0x124c0138417079d 0x206c40242df820e 0x1dc03a84fd0e6e) (w 0x183c438800f01be 0x1c8c01385d30b9a 0x3e16582df0086 0x1734581816909c1)) (q (w 0x6043ae4027820e 0x1d639b870f0eb6 0x3c00483f7004d 0x3e022802d05be) (w 0x3c1b8860f0495 0xec1558035009a 0x2bc1e8400f8556 0xd60e88722804f))) (q (q (w 0xb40838865001d 0x3e083800f0e3e 0x11b4016cad9067d 0x3c3a8874b04c6) (w 0x3da026c4fb0c8e 0x16c203bc1ab1122 0x14ec091847b032e 0x280c4de86350a72)) (q (w 0x168c29c40df8ada 0x162c06f83610902 0x1a5c35a8243047e 0x9cc37a846310be) (w 0x146c15340df87be 0x92431086230516 0x81410385ae8303 0x55c0d841818302)))))) (q (q (q (q (q (w 0x734391415782b2 0x5f60be8722832f 0x230c11681db05b9 0x168423f41ab826e) (w 0x74614d8722839b 0x194c23982d30f01 0x81627d882b053e 0x10dc1a8864b0701)) (q (w 0xa7c42588250636 0x81e07b83251056 0x11ba124c84b0629 0xa6e089824b8dfe) (w 0x108a153c3df05c9 0x11b43ca42ab884e 0xd8414f42cb8eca 0xb7e1ef80fc85bb))) (q (q (w 0xa7a06fc4c901bd 0x18343b6431b84c6 0x262424e434191d2 0x28e051874c86a3) (w 0xc342cb87f30255 0x2f12186cbe3000e 0x1a7c15782bf09b6 0xaec186800903f2)) (q (w 0x253438d8a0f04e2 0xaec3a642bf97c6 0xda2186c3d707be 0x15fa162c2bb058a) (w 0x2b21b0c16f0a1a 0x2f8c12c89ed00fe 0x10e41db407f84e2 0x131c24140ad8696)))) (q (q (q (w 0x26e4173834914a6 0x112c0b486e686d3 0xf7c2b18369084e 0xdbc2e5874d0eba) (w 0x19ea10ac309042a 0x2f8c22089a7082a 0xe2427a844e86d3 0x28fa1b7cbe30c7a)) (q (w 0x5aa1b8c443106e 0x294c4dc8b910ba6 0xc241b882e7029a 0x20640b4862a829b) (w 0x10142138447088a 0xd043cf416b88f2 0xf943c943418c1a 0xdc6056894f0c72))) (q (q (w 0xdce34282d90b15 0x158427b84950ab1 0xe060ba86910a2a 0x149a1c3c4e70ef9) (w 0x202c254812d047a 0xe261f988f702a2 0x1a5c1f283e90645 0xf941f4819a87ab)) (q (w 0x1b1421682d705ca 0x145427b419b8dea 0xf5c410417582ea 0xacc3ca43ef8566) (w 0x26e21fbc3df0be6 0x74c21383498692 0xff43d641d38c1a 0x11b41ea829887f3))))) (q (q (q (q (w 0x2b2c2d843d58dea 0xc7c19143338666 0x1d0c39c42a5854a 0xc8e4d38420863f) (w 0x84e171821308a9 0xf3c1e983831585 0x4b45248462882b 0x361ba800c882f)) (q (w 0x1052211c37503a9 0x100413843fd87fa 0x10de318849884e3 0x582220c8090ea9) (w 0x2b9c2e1812d098e 0x27741574161836a 0xa62221cbe306de 0xb72152c35b054a))) (q (q (w 0x37c3a642dd87d2 0xa1c2f740df801e 0x126c0ba428783c2 0x1bd434b82a486b7) (w 0x23c3498bd0854b 0x89611284e887d3 0x208c415860d0145 0x2eac1b140a389f6)) (q (w 0x13e42b086ba86c7 0x109c203840902a6 0xa8a203c27311c6 0x158c0cd444582f2) (w 0x2f440d486608897 0x203445941a9837a 0x71c24f444f884e 0x11e61ef846c88ab)))) (q (q (q (w 0xb5a013c16f004d 0xc3c389447b86ae 0x7ba06bc00701ae 0x84c28e41ef87be) (w 0xd04383883507be 0x19dc5c085428427 0xa2c1ba874d0932 0x72c34c80010a96)) (q (w 0x9740f284a70ac6 0xa14274400181ee 0x1772142c3eb10a2 0xb7407e83e5054a) (w 0xb0c02184be854b 0xe743e286148907 0xc7c1a5808d011e 0xd041fb82cb059e))) (q (q (w 0x253c32983df0586 0xb02165c4fb1046 0x3c2167c6550c3e 0x78c1a8808f0356) (w 0x4dc15a88c30f8a 0x19f41f5861f09de 0x1c1c30640f181ee 0x19a425041ab8eda)) (q (w 0xb2c391431f89e6 0x126c0ec42cb8906 0x2dcc19c82b50cea 0xb0c1ef860d040e) (w 0xce627d8823129e 0x29f2103c2e5040d 0xd2e28783418876 0x1d3217fc36705fd))))))) (q (q (q (q (q (q (w 0x96a1a8c2fd09e6 0xcc414f84270692 0x1e12198c4fb1046 0x20ba1a4c70b1066) (w 0x7620d1c4bd0346 0x9742a7837516ba 0xcac388439d81ee 0xfde37986df0b56)) (q (w 0x120e4d6872d0df5 0xfdc5f3843b0d39 0x12ac2c643f7897a 0x124e0f2856315a2) (w 0x127607b867d0a89 0xf2224fc3e306d5 0x220c58843c98992 0x62439140498092))) (q (q (w 0x15e0d780568313 0x63a0e7c1cf0e45 0x6bc0c8418f835e 0x61e0c387228323) (w 0x1c8a0a4c1490e45 0x6ec39140438086 0x4fe09f87228377 0x1b0a254c1af0f5d)) (q (w 0x6bc50444ab835e 0x139e0d78a1089c3 0x255227bc8930e45 0x6bc1a1450b835e) (w 0x146e3dd87228687 0x1ef228ec1af1579 0x6bc5624521835e 0x14ee4d787228a4f)))) (q (q (q (w 0x1c8a2a1cb130e45 0x2c2c39145458e2a 0x15d642a87228aaf 0x1fea2bccb630e45) (w 0x6bc3fc457b835e 0x15fe0d7861a8afb 0x17c21b6c1af06d9 0x27c3914585835e)) (q (w 0x16360d787d8813f 0x1c8a243c4870e45 0x6bc45d45959556 0x168e0d7873c8b2f) (w 0x19c210ec21d0e45 0x6bc34a45ab835e 0x16d654787228b67 0x1c8a2dbca790e45))) (q (q (w 0x166439140898112 0xc7618e87228b33 0x1c8a1ecc1af07b1 0x43c391446588ca) (w 0x95e12b8722821f 0x1c8a1d5c1af0755 0x1b4c39145bd977a 0x69e0d781a68b8f)) (q (w 0x1c8a041c1af0105 0x184c39145c58b8a 0x17ae43687228bb7 0x1c8a2f8c7590e45) (w 0xc439140c18182 0x17ce41687228063 0x47a0a3c1470e45 0x6bc100411f835e))))) (q (q (q (q (w 0x79e0f387228403 0x1c8a0c5c18b0e45 0x6bc29440418082 0x6be0d7859e8a53) (w 0x1c8a09ec13d0e45 0xfcc39143898712 0x126024872287e7 0x6d22cfc00f0e99)) (q (w 0xc9c2cf460f80b6 0x161415087de864f 0x3ac072855a8543 0x5c4145826881cb) (w 0x17b412e823f0aa2 0xfac07b82e10c3e 0x38c2f740eb83ca 0x4241c040e38f92))) (q (q (w 0x16c40441098516 0x154608488108703 0x156e21d834f0e1d 0x1b8a20bc2b1082d) (w 0x14e41b38613808a 0x143626485050a1a 0x14340b782a311d5 0x1d443ab84770d2e)) (q (w 0x1d6c25187370ea6 0x191c38b859e8a1b 0x98c3a584fb07aa 0x13bc3a987510eae) (w 0x172c3ad850d0b42 0xa9433e8baa8a1b 0x168427784c901ee 0x5c40e181b0854b)))) (q (q (q (w 0x13241f5807710a2 0xa942cf8077826e 0x1d443ab88eb026e 0x143427787530eb6) (w 0xf543a542a58e6e 0x1d4c3a8875704c6 0xf5615285a109de 0xc9e27d8647064d)) (q (w 0x1d4c3a882630e96 0x172c3ad82a507aa 0xf5602186e2854b 0x17a447588d70c25) (w 0x1d4c3a887570b72 0x1464249450d8e6e 0x9745bb853907de 0x1d3433286b50c3e))) (q (q (w 0x3dc16e82990bd2 0x1d3c16586f507d6 0x1d2c26482d70b72 0x1d443ab82630eba) (w 0x143415287370ea6 0x1d5c06f875c8597 0xa9406fc7530ea2 0xfe2165c75b0596)) (q (w 0x31c06542e985d2 0x1be41f6847f0662 0x1d44249820105d2 0xfac30f86f50d6a) (w 0x1cdc3ae80f704ba 0xcc62c2874e8197 0xfbe27784a30896 0x32c345820105d1)))))) (q (q (q (q (q (w 0x74c23f40cb843e 0xfbc065874d07be 0x14cc37a866511d6 0x1d743a887530596) (w 0x194434540cb854a 0x112c249870f0e9e 0xb2c29984ef0912 0x1bd435a87510ea6)) (q (w 0x3dc12e83eb0c3e 0x87c39b82a50eba 0xb2e27e85428403 0x1d3418583df040d) (w 0x1d4410082cb040f 0x32c3a582a50eba 0xa8c2678b7e8403 0x7742f082b90966))) (q (q (w 0x187c113822b00ce 0x4dc07b867d07d6 0x5c415140678f8a 0xdc410080671702) (w 0x32c3a586f50cca 0x1cdc3a987510eba 0xd5c1ea4067854a 0x23ac3a583270197)) (q (w 0x99c15141dd8ea6 0x17ec1ae81108403 0x169c26686010c4a 0x9ac145828d0b4a) (w 0x15b42b7808f0402 0xb241158227099e 0x199409b83df08c6 0x187c16086f50d8a)))) (q (q (q (w 0xcc2100c59f07d6 0x72e39b84a30396 0x1d3c14a860f0c25 0x4dc2cf81cb0036) (w 0x72e3a983eb10a2 0x10e42d384cd0b15 0x444307848111e2 0xa2c14686010bf6)) (q (w 0x1ad4332859f07be 0x99e1f588510dea 0x88c45f817104d1 0x1d2c03887c5011e) (w 0x90c11f82670396 0x17b416081e30402 0x77409b83eb0c3e 0xa9439b87530eba))) (q (q (w 0x19e033859f07be 0x1d42038cb030ded 0x1734033c75b00ce 0x3fe07f82268397) (w 0x1bd435a8b3515a2 0x12c424a83eb0c3e 0x3dc33e84c9026e 0x78e08b81e683bb)) (q (w 0x19421a83030665 0x197c37a86c50e9e 0x122100c70f09f6 0x20843a642238236) (w 0x80411186f907c6 0x124c1eb81e302d2 0x187c37a86b5085e 0x1cdc07b825d07d6))))) (q (q (q (q (w 0x5a410042678eba 0x1a2c269822303ce 0x1cdc3a9875d04ce 0x1d5c10f860b00ce) (w 0x88e03385d30396 0xdd41e083d700b9 0x158c34c822d02fe 0x9741f5861f03ca)) (q (w 0x3dc33e889b0562 0x1dc539874c80bb 0xac40ee868b00ba 0x1d4c3ae81371136) (w 0x19c277821f0e6e 0x88c07b867d0396 0x1d5c2e9806680bb 0x172402ec75b00ba))) (q (q (w 0x1d4c078874a80cf 0x1c5c3a540778e6e 0x191c3a987510eae 0x131c55340f189f6) (w 0xac41ba84b302a6 0x3dc33e83d3079e 0xcc4d382e682ff 0x21bc00440338612)) (q (w 0x1d3c38b874d0cce 0x98c23682d707ae 0x1d443ab875d0e96 0x72e27d86470ea6) (w 0x776305806711d6 0x88e3a78b8f0c25 0x1614133c7570eba 0x1994251806704d7)))) (q (q (q (w 0x5fc3a642a58dea 0x2b441eb8717047a 0x1d5c3a5813708da 0xfac30f81e50ea6) (w 0x1cdc15284fb0c8e 0x5fe02e81dd0ea2 0x1d2c27d86470e2d 0x1d4c3a8875711d6)) (q (w 0xa960bf81dd8b3e 0x16143a789810379 0x1d7407887370946 0x5fc2cf810700ce) (w 0x3c602e85d1054a 0x6a0bfc4cb0fa5 0x199413342a581e2 0xb5c3a742678dea))) (q (q (w 0x99c15cc75d04c6 0x19e0338751054a 0x19a100c2010eb9 0x122033c05d0ba2) (w 0x7740334049820e 0x1145b581b483bb 0xfac4288753026e 0x3c40ee807703ba)) (q (w 0x1742e880670b3e 0x1de0bb882880cf 0x2761a3809d0dc5 0x17603385cf00b9) (w 0x812033c0870dc5 0x1d6c3a8874f07be 0x150a0eec4a701e3 0x44c0f342058432)))))))) (q (q (q (q (q (q (q (w 0x1be4152c60b03cf 0xfb4173c70f0597 0x1d2c3a7846d0c4e 0x1d6c3a8875704c6) (w 0x23ac39b820505d3 0x11e43a5420580ba 0xc0e3ad87510eae 0x814193c8eb0e9a)) (q (w 0x1742e680c0840b 0xbe41f44331840a 0x211c1ac833d0e9e 0x23402181050dc6) (w 0x14aa17cc11b0cce 0x1d3c124835907b6 0x18c02188830dc6 0x1d2c17c860b0012))) (q (q (w 0x1be408d866711d6 0x3dc183864704ba 0x1d3425384ef09f6 0x9263ab875b03ca) (w 0x1cda17cc08b0e11 0xcc4102805d0492 0x394152870e840b 0x98c18384810df2)) (q (w 0x167c3ad875111d6 0xcc6102873703ca 0x814007824900b9 0x25a102c7370662) (w 0x187c06b822903ce 0x163c21686bf0e9e 0x1d342b183df032a 0x87c2e580c10eba)))) (q (q (q (w 0x654152868a832b 0x1d320cac75b043e 0x172c060875d03de 0x1d6c3a881950e1e) (w 0x65639b820500ba 0x87c152809709ad 0x10c37b41e78b3e 0x1cdc0f281e703df)) (q (w 0x65610285d3032a 0x21c1fd830d0099 0x3c20f3c7570ea2 0xf7c181846d03a6) (w 0x3c63ab87510eb6 0x97422482a10099 0x74e0f9875701ee 0x2de431380a304c5))) (q (q (w 0x74a102c70f0e9e 0x187c0f28ad1025a 0x1c3c244875d07d6 0x11dc33281e7040a) (w 0x141a0e9c05d0ea2 0x14942268305004e 0x8140e9868b07fa 0x79c38784890eba)) (q (w 0x11dc33280f10e9a 0x129c10f875b0ea2 0x9e39b805d032a 0xdd422380c7083d) (w 0x1d7400086990e9e 0x9c0f284ef0b9a 0x1cdc07b825d0eb6 0x264c3a740f180ba))))) (q (q (q (q (w 0x3bc34c81b9084e 0x7942e6875d00ea 0x3dc12e875b004e 0x9e078870f0e6e) (w 0xbc418489b30e95 0x1dc1f440ef95ba 0x3c3a78315011a 0x1141d840778b3e)) (q (w 0xf7c38786f701ca 0x3aa046c59f0ea2 0x3bc078c75d0ac6 0x1d441ef8077011a) (w 0x7943ab859f09de 0x97427d86530c8e 0x4d42ef407781ee 0x93c116867502ee))) (q (q (w 0xdec1de849902d6 0x1a64075854b0e9e 0x17343ae85630002 0x1b1430f825d00ee) (w 0x79423b83eb01ee 0x129c27787370eb6 0x9c2cf805d032a 0x1a6425c80ea8003)) (q (w 0x13bc2e5875d0ac6 0x1cdc0f2805d094e 0x3c2013c0f704ba 0x9c3a683df0b96) (w 0x40ca84a709de 0x1d4402e875b0e6e 0x1de4f98008804f 0x601385d30001)))) (q (q (q (w 0x8b2013c0c71471 0xba046c08f026a 0x22075c05d0002 0x17c03c80ef8c16) (w 0x176c09f812b014a 0x3ac5f18adb063a 0x1fd202fc00100ba 0x194c2b08609001a)) (q (w 0xb7441582c90416 0xcdc2c2874f09f6 0xc0c1ef8be3094e 0x1d343a885cb0eae) (w 0x174000805f005e 0x2e040b881b0801b 0x15cc31c812d0a6e 0x1ad4428811300fe))) (q (q (w 0x81441584290856 0xb0c37a83eb05ba 0x16842c289450e9e 0xf7c5f185cb0eae) (w 0x402f802f0e9a 0xc0c10f868b00ba 0x1d342e58751001a 0x1cdc000805d005e)) (q (w 0x1faa006c5cd0eb6 0x23ac4ad81bb1446 0x2b6c004802f0922 0x1fe5f188d317c6) (w 0x1d441ef801b08fd 0x592052c02f0e9a 0xe54270812703fa 0xdbc221867b09b6)))))) (q (q (q (q (q (w 0x292075c07f17c6 0x296006805d0002 0x198c38781131759 0x1d6a078c69f03b6) (w 0x205c41840a5814a 0x3ac33d839506d2 0xbc052802b06de 0x87c02e8be3001a)) (q (w 0x187c07f400d8002 0x962052c3eb0592 0x294231812d098e 0x58c27040ff97c6) (w 0x4d65f182ed04b2 0x3fc11e80ab0d15 0x41c3ad875107be 0x17c2e581350b3e))) (q (q (w 0x174006800f04e2 0x17e2e68001043e 0x1c3c33d807d072d 0x3ac3a780e901e2) (w 0x1a2c05580a7026a 0xf7c2f680ff047a 0x1d6c3a8875d07d6 0x167c0838be30e6e)) (q (w 0x3c138805f00fe 0x410f805d001a 0x142c20c8104814f 0x19ec1ca8369102e) (w 0x29c015836f01d6 0x41c007805f00fe 0x87c0008be3001a 0x362e4800180ba)))) (q (q (q (w 0x6fa02fc3f10829 0xcec00482b109be 0x5a402184bf15b6 0xf443a58269015e) (w 0x5bc019873703ca 0x3402e85cf1442 0x13ec32383eb0bda 0x17c28182f10002)) (q (w 0x173c298857b1156 0x29e02e8001001a 0x2344273821d0011 0x192419189a70836) (w 0x17405389dd060a 0xdd421240a7801a 0x7941e8854f015e 0x2ae39b80f704ba))) (q (q (w 0x17e02e805f0001 0x1d5c21388e90ea1 0x199c1ba80090fda 0x1cdc0f2874b0a9e) (w 0x12540c588eb0092 0x3dc12e86f50cca 0xc240c7850681d7 0xeec15940f18096)) (q (w 0x1d443ab874b0f52 0x13ec32386f50cca 0x3dc12e81e50a9e 0x1ea41dd831081ff) (w 0x1d743ab874b0ab6 0x153c07f81070ea2 0x141c178873703ca 0x3ac07880d7031e))))) (q (q (q (q (w 0x13ec07b864704ba 0x1d340538495001a 0x173c006853100be 0x5bc055405f8002) (w 0xc1405384950a0e 0x2642a740ab80be 0x28a41ba80f704ba 0x17c05384950156)) (q (w 0x26615c875080bf 0x26b416540a7801a 0x1d3c0de837900ca 0x13ec32987510eba) (w 0x29c39b859f00cb 0x2ae02f800d11d6 0x34075c2670ea1 0x1d740d4874e81e3))) (q (q (w 0x3dc30f825d011a 0x1cdc0f2859f07d6 0x129c27780f101ff 0x29c078c00d00ba) (w 0x129c27780ab01fe 0x173c02f800d00ba 0x211c211405f8002 0x3dc12e854f00a2)) (q (w 0x1cdc0f28585092a 0x42e788eb01e2 0x1de43780768157 0x1d342a783dd086d) (w 0x31c20f807706ea 0x9742138439019a 0xa6438783d70742 0x98c1aa846d01ee)))) (q (q (q (w 0x1d443ae87570e96 0x1cdc0f284a709de 0x29c055800d00ba 0x1de00085cf0156) (w 0x14400480d312b9 0x2ae03b80a78096 0x6040ac815d01cd 0x10441df833e819b)) (q (w 0xc441ee83e1019a 0x23c427d86470d8a 0x1602066c6f50cca 0x109c20f80f9075a) (w 0x4a42c380c7019a 0x1d44007810700be 0x343ae81e50e96 0x1dc2cf80ab0e6e))) (q (q (w 0x145c177405f8002 0x16c41d880b10bc2 0xd1c387820f003a 0x124046805f02d2) (w 0xfac362861f0bda 0x1d5c13181e50dea 0x87c39b87510eba 0x2ac03b859f001a)) (q (w 0x1cda02fc0010b9e 0x1dc2cf800d00ca 0x129c27780ff00be 0x17c03b800d00ba) (w 0x15da006c0010ba2 0xcc133405f871a 0x42e4875117c6 0x262019c00d00ba))))))) (q (q (q (q (q (q (w 0x342e480330036 0xce00085d10002 0x1c02f83ab055d 0x2427a810480bf) (w 0x1745f188d315b6 0x173c0198107001a 0x1ffc3ad40018002 0xa7c2a783750b92)) (q (w 0x9743a8826303ae 0x23ac00081e501ee 0x31c030400d8e6e 0xbc41554033815e) (w 0x75c32b88e90a9e 0x1d743ab874b0eaa 0x97437a86650ea2 0x23ac13988e301ee))) (q (q (w 0x1cdc0f280010066 0x23ac04c4033801a 0x17d2006c00d0066 0x79400780f704ba) (w 0x400687370092 0x7240bf400d8b9a 0xd6420582f5070a 0x5d432b856b0ad2)) (q (w 0x1d540eb826d0dc6 0x1d4c3ae87570e96 0x23ac021827311c6 0x410f8737001a) (w 0x1d3c0d68754801b 0x1d4c3ae87570e96 0x190429a8a968067 0x1d5c3aa81d70766)))) (q (q (q (w 0x214439b821f0ea6 0x238c07b867d07d6 0x36006800104e6 0xf5c339886f01dd) (w 0xc0c17482b30e9a 0x1d5c3a888eb0e96 0x12942e686f50cca 0x17240008737001a)) (q (w 0x11c4024874e80bb 0x1be4152870f01ca 0x1cdc0f2875b060e 0x17602e85c90b3e) (w 0x10c08380710a85 0x98c15286ac80c3 0x1d341a588eb0e1e 0x1d5c06087550ea2))) (q (q (w 0x199402e800d0eba 0x1cdc00086f50d8a 0xc1c165816880cb 0x174000875b0206) (w 0x3043a680718ba2 0x1cdc0f2805d001a 0x794038405d80ca 0x174030859f0e6e)) (q (w 0x19602283fa80bb 0x1c637a8665061a 0x1c3a03bc7510eb6 0xc0c142874d03ce) (w 0x1994006875b00ee 0x1cdc00087550dea 0x362e685c900ba 0x1d5c371836706f9))))) (q (q (q (q (w 0x1a5c3a8808700ef 0xfac2f685f70dea 0x1d54006875d03ca 0x2ae02e80010e6e) (w 0x10241ba841d0e9d 0x2bc4e78699084e 0x2ac51380b185e2 0x5e41e6850f09f2)) (q (w 0x1b143ab87550eba 0x238c07b825d0dea 0x794000805d04e6 0xe62006c00d0e6e) (w 0xcd407d83ad00fa 0xb4c2ee407d88a2 0x12041e185d70aca 0x101c05d8ac908e6))) (q (q (w 0x1be403e874f017a 0x1bd433283df060e 0x3dc12e84fb0ca6 0x1f6c04d80af03ca) (w 0x38c04682830e1e 0x7940bc83cd0bde 0x187c39b87570eaa 0x41c000805d07d6)) (q (w 0x1f6006859f001e 0x48c2f385ff0221 0xbd4478815b0ed2 0x1d2c1318af50916) (w 0x1643ab850f0b3e 0x199403b804500ee 0x13ec32986f50d2e 0x13e4058875b168a)))) (q (q (q (w 0x38c143850f0516 0x7940bc83cd0bde 0x1cdc3ab87550eba 0x3dc12e86f50d8a) (w 0x402e827311c6 0x15c2006c07d001a 0x17622d882b0746 0xdd41528aff0e1d)) (q (w 0x13cc1e786f90e9e 0x3f43a683d707da 0x1d4c3a8875b05be 0x3439b821f0b42) (w 0x427d865f0942 0x27443a6407d8eae 0x3f416f889b07ae 0x1d4c3a8875b026e))) (q (q (w 0x3407b867d0b42 0x1f6030875700fa 0x5e404dc2a30ea5 0x1d5439b807d0157) (w 0xc7c174407d8002 0x3439b821f11d6 0x23ac18140b18002 0x2c605883268177)) (q (w 0x87c0f3831f0409 0x208c03e8737001a 0x1d6c3a8800109f6 0xf7c0328302817b) (w 0x1d443ad80bd0e9a 0x18405ec4fb1046 0xc5c5f888b2819b 0x1442069c04b008a)))))) (q (q (q (q (q (w 0x17f430386030936 0x71c40440e58bf2 0x13e417a843e81cf 0x2022078c17911c2) (w 0x13441d280f10a6a 0xfac42884630592 0x442078c27311c6 0x55c122823f01ca)) (q (w 0x1d2c18880e701e2 0xfac42880e101a6 0x1d540bc827311c6 0x1d441ef85a1094e) (w 0x14d42c540d38b3e 0x12542b0840d152e 0x119c132876b0442 0x9cc47186f50d6a))) (q (q (w 0xf12072c1db02f2 0x38c0728375044a 0x1d441ef80d30e1e 0x194c1f588510b3e) (w 0x3343ad875509f6 0x2f4006807d0e6e 0x1f62e487570002 0x4055c0ab0ea9)) (q (w 0x33605880bd8e6e 0x34e3ae85510eb5 0x1d5c3aa80cd094e 0x9cc34b86c511c6) (w 0x1cdc00680b10dea 0x184058c00100fa 0x1f406f875a819b 0x34c3ab40b18162)))) (q (q (q (w 0x1b1447180b1094e 0x33437a82730d2e 0x1f439b800d0eaa 0x98c1a840b18002) (w 0xa9437c88eb0132 0x1994362834b0e1e 0x3410f84a10dea 0x43aa87570e6e)) (q (w 0x3363a8807d0eba 0x1d3417e88eb04c5 0x1c3c15280c10df2 0x1bd433286c50696) (w 0x43aa87570e6e 0x3343a8807d0eba 0x1abc02e40cd80c2 0x70c091860516e6))) (q (q (w 0xee44a38ae5038a 0xfac2df86970bda 0x161c00687530dea 0x1d7428787510162) (w 0x3340bc875700fa 0x34e00087550e6e 0x2dcc3a782d1004d 0xbc4357805d085a)) (q (w 0x13e433a86330e1e 0x238c24d834b15ca 0x9cc2df86c50bda 0x5e428786f507d6) (w 0x1cdc00680d3094e 0x1d543ab80b10b0e 0x1d4403e875d0002 0xe7c523405d819a))))) (q (q (q (q (w 0xb545b9845b0786 0x4441f089ad0bce 0xa8c24d86750bfe 0x1dc1a58ae500b2) (w 0x1a5c36285ed0ca6 0xfac27d85bf0cca 0x5e402e859f0dea 0x1d743a8850f019a)) (q (w 0x1cdc00687570eaa 0x2c42c3800100fa 0x2202ec5cd00b3 0x201403ec60b1106) (w 0x46c152866711d6 0x2c602c87370002 0x1c3c066c60b03c5 0x1d34279874f010a))) (q (q (w 0x1be4345842f07c6 0x3425087530162 0x1d543ab80590e6e 0x1bd4362875b0eba) (w 0x13ec32f83eb0bda 0x1d3a058c001043e 0x199c387808500fa 0x1f63aa811b054a)) (q (w 0xf8c069c4170751 0x1f437c868b0512 0x2c4060874d00fb 0x187c2f686530cbe) (w 0x1bd41f584fb0d8a 0x16439b821f0eb6 0x174402e875d0002 0x124459740df80b2)))) (q (q (q (w 0x1143a5834d0e9e 0x2db424a80e38122 0xfac428800d0eba 0x1d543ab827311c6) (w 0x37c39b800100ba 0x37c2e8805881bf 0x187c2f6807c81bf 0xfac329865f0d8a)) (q (w 0x2c43ad84fb0dea 0x16439b821f0eba 0x402e80df0b3e 0x38a058c0590ba2) (w 0x2db424a83eb10a2 0x174413988e30eae 0x343aa805d0eba 0x405880590e6e))) (q (q (w 0x107a02cc5cb001b 0x12c4238009072a 0x4dc052405d80a2 0x32052c4a10ea6) (w 0x278426c40b18ba6 0x1d6c3f880b681bf 0x16439b81e501c7 0x5ec45f40e58002)) (q (w 0x1d2c09d813300d2 0x5d44758ad10452 0x402c87550eba 0x7403585de80d3) (w 0x760f2821f041e 0x20ac1db831907cd 0x12d409d801d0b4e 0x48c30085e30d06))))))))) (q (q (q (q (q (q (q (q (w 0x153c03483210c42 0x75c3ae856b02ea 0x1d543a880b70ea6 0x187c37a86650a66) (w 0x238c33e83eb0bda 0x9740f2858704e6 0x164072873701ee 0x1cda00ec001001a)) (q (w 0x184000801d0156 0x174c00087370156 0x214173401d801a 0x1d7423f874f07da) (w 0x13cc103874a80d3 0x128410f806911d6 0x17b437a86c5003a 0x1cdc27d865f07d6))) (q (q (w 0x1643ae80010eaa 0x2c400687510072 0x19c387401d817a 0x1d5422280608073) (w 0x1d4c39b801d0002 0x32c3a5401d8162 0x1f43a8846111d6 0x1d743ad80c10e9a)) (q (w 0x187c362801d0e6e 0x197c32983eb0bda 0x402c86f509f6 0xb6426a4067843e) (w 0x1d2c186829f0b16 0x1a442f1868706e2 0x14cc0f2856314a2 0x199400e84a7001a)))) (q (q (q (w 0x187c37a86c50d6a 0xfac2f6817915ca 0x1a602c875d0e6e 0x11fc02ec42700b9) (w 0x7402c830d0146 0xce4334874c810b 0x11d2055c179080a 0xf7c194837f00d6)) (q (w 0x1d3c23f842d07ca 0x1d2c056894f0156 0x199400e8069010a 0x1cdc27d865f0dea) (w 0x1d6c3fb80590eba 0x19c000800d0eaa 0x1d6c03e806080cf 0x7410f87370eba))) (q (q (w 0x17b430f86f50d8a 0x13ec32f865307d6 0x19c2cf800100b2 0x16a402d848080d3) (w 0x17fc27c84410222 0x1a4445f8123003e 0x1ac2f78a51011a 0x158c34c848906d6)) (q (w 0x1bd436283cd03ca 0x3dc12e861f10a2 0x5e4572827311c6 0xfac2f680690eaa) (w 0x1643ae87370002 0x167c3ad875107be 0x56c206401f80ce 0x16e121812f08c6))))) (q (q (q (q (w 0x17f4303835b0c05 0xb4c1e3406b8bf2 0x15b40918635011e 0x16bc28a851304de) (w 0x18b41a080b50902 0x1bd4362828d0876 0x17b457284fb0ca6 0x5e41ef805b07d6)) (q (w 0x914069828880fb 0x13ec32983eb0c3e 0x178c57581d8810b 0x31c210810905e2) (w 0xa54240874f084e 0x1c3c04281110702 0x7c02d806b00fa 0x74253875107be))) (q (q (w 0x238c42886f50d8a 0x1d6c033859f04e6 0x1a43aa817915ca 0x1cdc00083eb0bda) (w 0x342e980590eba 0x7638683f48003 0x600685cf0001 0x7e01e800d8e4e)) (q (w 0x78431c83770a99 0x5c409885e10ace 0x6cc1af836502ee 0x1b8c25480630272) (w 0x11443b808316d6 0x1d5c3a9875b0e9e 0x128c2c283370e6e 0xfac42886f50d2e)))) (q (q (q (w 0x16647580f704ba 0x12c00481f90685 0x34475805900a2 0x2dac17d81b280b3) (w 0xfac4288059008a 0x4b4382405991d6 0x2144022809080b7 0x1cdc031c75507d6)) (q (w 0x1d8402c406791d6 0x19202cc051001a 0x1c43a840659046 0x732034c75b00b2) (w 0xc342e5875d042a 0x1d44034800d00b2 0x6bc15f406b8eb6 0x34035805911d6))) (q (q (w 0x1140db406980d2 0x64c1f5812d10a2 0x16425287a311d6 0xb6415b880880d7) (w 0x1b14348858b10a2 0xa1c1f5829f0d6a 0x1d543ae86f50ac6 0xc3425388eb0e6e)) (q (w 0x1a403585cb0a66 0x1d443ad8059001a 0x12c22780a280d3 0x2032034c05900d2) (w 0x1d6a035c3950d1e 0x812034c75100d2 0x13ec41183fb010e 0x16418680690e6e)))))) (q (q (q (q (q (w 0x1f62e5847e80e3 0x1a402c830d00e2 0x22ca034c7510eb6 0x45c39240718096) (w 0x1d741bc83b50e1e 0x1d3439b808d8e9e 0x1a42e682c5029a 0xaa047c00d00b2)) (q (w 0x164475808f035e 0x1a42e9806700d2 0x11408640698eb6 0x2460538068811f) (w 0x2340b4801d0e91 0x1c94048802b0b3e 0x1a404785cd020e 0x2d3c005401d80b2))) (q (q (w 0x1d1c3c187a50172 0x167c0838725003a 0x23c048802b0b9a 0x174c033805900d2) (w 0x173c00ec069011e 0x128c13588ea80b3 0x1d44411801d0b92 0x18c475406789f6)) (q (w 0x1c3a031c73700ce 0x3a401c4067810e 0x6c3ae874f171e 0x1cdc3ab87510b92) (w 0x7427d882300c6 0x18e2e4801c8073 0x1d741a5806700ed 0x23ac39b87570eaa)))) (q (q (q (w 0x1bd43a886970d8a 0xe601c806380c6 0x114405812d0105 0xe9c1848847084a) (w 0x17243ae822311d6 0xfac42884fb1046 0x343a88757003a 0x1c6402f87cc80cf)) (q (w 0x2f8c3f2864d14b6 0x23ac00683a700ce 0xe60318039003a 0xe2005cb790015) (w 0x174400e403980b2 0x174404740398072 0x3ba00ec01d0072 0x1e2c0a481510c76))) (q (q (w 0x13201cc01d07e6 0x19441a34059803a 0xf8437c85c90132 0x98c23683030532) (w 0x1643a6801d0e96 0x53a02cc7510eae 0x1be43a7858d0226 0xfb4368882113e6)) (q (w 0x17e017875507ae 0xe600e863b0071 0x1d2c3a984c50dc5 0xe4031c74d003a) (w 0x1d6a033c043001a 0x3400e87530712 0x19e03383250cfe 0x1d5c033804300c5))))) (q (q (q (q (w 0x1a62e8805880cf 0xe3c430406780ce 0x1ac004408d803a 0x34333860b0b9a) (w 0x1642e8806700b2 0x5a4100873680cf 0x1ae02c85cd019a 0x7406685cd0a5d)) (q (w 0x19e02c806700d6 0x1ae04184ad0b85 0x474047c883165d 0x1b8c035845e8123) (w 0xfc1b68bf680d7 0x117c37180a3823a 0x1d2c3a9875b0992 0x1e2a053c01d0eae))) (q (q (w 0x16cc2af8151002a 0x28c02c4015803a 0x1d4a051c00d00ce 0x743ab874b00d6) (w 0xc9441e88250146 0x3401e806780ce 0x1d3c2ae891680d7 0x1cdc04380910e1e)) (q (w 0x58437140a38eb6 0x1640518b6b0157 0x13ec323874b00ce 0x217c192883d0bd2) (w 0x2b600e806b04e6 0x2443a7802b009d 0xd843aa404f810e 0xd6407381b30a7a)))) (q (q (q (w 0x2b40278b6b0dc6 0x16419285e9107a 0x1d2c39b806700d6 0x1660348757003a) (w 0x4393803f008d 0x1843d3879880cf 0x12fc58186a90186 0x1bdc18b875b0ea6)) (q (w 0x167c083801d0e96 0x1c9a033c06700b2 0x19c0218001014e 0x164007806280cf) (w 0x2c3a7406380ce 0x47c441800b8ea2 0x41405780210012 0x1642cf801d020e))) (q (q (w 0x1a631b8bf680cf 0x166c3aa823709d1 0x2c9c441812d00ce 0x10c08280210012) (w 0x41c01f80690e6e 0x402c872700c6 0x9cc42f80a280cf 0x13c3a5406b80ce)) (q (w 0x1ac021801d0e6e 0x1d2a027c06300ce 0x20f4412801d0156 0xf45b583250bd2) (w 0x13c000872700c6 0x1644606404f8eae 0x1f3a031c253020a 0x41c01f8063010e))))))) (q (q (q (q (q (q (w 0x1ff45fa852080c7 0x1aa406182530aea 0x18c37b83171606 0x17440008727020e) (w 0x173c027c059009e 0x18e2e5804e80b3 0x1bd4332846f0ea1 0x19443a68067803a)) (q (w 0x552035c00d0072 0xa940b486cf07e6 0x1ae006806b0147 0x1bc3b683570229) (w 0x38417181050cce 0x68c37a8665018e 0xe43a686fd0ea2 0xe6035800d003a))) (q (q (w 0x7433286d70ea1 0x1bac1ab82c280d7 0x1aa053c79b0ece 0x1bd403180390146) (w 0x23a01cc043001a 0xfc037406b8232 0x15f41e7408f8eb6 0x12f43a683d711fa)) (q (w 0x23c4ee865100ce 0x128c02785cb0ea2 0x19e01c800d003a 0xfdc051c11f0a41) (w 0x208c3a8808f00ce 0x7402785cb09f6 0x13a2033c039001a 0x1bc39b875500b6)))) (q (q (q (w 0x343a883eb10a2 0x16e01c80670eb6 0x11ba033c08f0019 0x1d3402785cb0146) (w 0x13ec411800d002a 0x16c3a88067003a 0xd1c03a40158072 0x1b2403480398ea2)) (q (w 0x13c00a800d0b96 0x13c2e58038802b 0x2094016874c8073 0xd5c1928461053e) (w 0x5400e874b0dc6 0x174c02740158ea2 0x1be200ac015005b 0x1d8202dc74f16ae))) (q (q (w 0x1c9c333804f003e 0x41c1a740678002 0x154061805680d3 0xc5c50986a90ea6) (w 0x1d2c08f859f0ea2 0x1c9c04386e3003a 0x13ec32385d30002 0xe400a8067009e)) (q (w 0x1b8a00ac059005a 0x1d2c3a886f903da 0x284c3814039803a 0xe202ac6fb0dba) (w 0xe637a8665010e 0x1aa400a87e30e9a 0x540464067818e 0x1d442ec875c80eb))))) (q (q (q (q (w 0x23e387808d8eb6 0x1bd433280750e9a 0x85a031c06700c6 0x1d6c3a8806f007e) (w 0xc9441280630e96 0xb400e8015001a 0xe200fc01f001b 0x19a43a680c70d52)) (q (w 0x20aa016c00d002a 0x1d6c3a8834707be 0x19a43a6802d0073 0x13c00680150b96) (w 0x1d7423d86e2805b 0x743a587510e9e 0xb402785cb010e 0xe402f874c80c7))) (q (q (w 0x1d2c3ad875108fe 0x542e5801d0e6e 0x18c016804f001a 0x3602785d3003e) (w 0x1ac3e7401f80d2 0x174c006801f0dee 0x85c004401f809e 0x1aa427d80c30c8e)) (q (w 0x21c08f83170e96 0x18400a801f003a 0x1ecc3aa401d801a 0xdb42e5859b02d2) (w 0x41405780210012 0x7437b8737007e 0x7c083804f00c2 0x40068727002a)))) (q (q (q (w 0x602c804f0ba6 0x9d4457400d84c2 0x454382810a36 0x760f58000802b) (w 0x200fc1f10001 0x6140004021851e 0xe60c68000805b 0x2027c1890001)) (q (w 0x37400040598b3a 0x18e06d800080bf 0x2033c0d90001 0x314000406981aa) (w 0x1d6068800080df 0x2051c2790001 0x9fc00040ab84fa 0x2c613d8000815b))) (q (q (w 0x205ac2970001 0x7dc00040b78502 0x2f60be80008173 0x2060c1870001) (w 0xa4c00040c383ea 0x31e4318000818b 0x2065c8730001 0x19e400040cd9242)) (q (w 0x34e255800081a3 0x206ac4bb0001 0x146c00040d98f6a 0x37650e800081b7) (w 0x2070c00d0c7d 0x1ae400040e58a8a 0x3a615e800081cf 0x2078cb0d0001)))))) (q (q (q (q (q (w 0x2c6c00040f98fae 0x3f62f2800081f7 0x207fcb650001 0x15e400041098fc2) (w 0x4461488000821b 0x208ac6110001 0x228c00041178afe 0x48e60980008237)) (q (w 0x2097c9ff0001 0x1acc0004131890e 0x4d657680008267 0x209cc4530001) (w 0x168c000413b8b2e 0x53640780008293 0x20a7c7ef0001 0x1f0400041518b6a))) (q (q (w 0x5662db800082af 0x20aec8cd0001 0x14b400040898112 0x58e540800082c3) (w 0x20b2c5990001 0x91c000416987b2 0x5c6218800082d7 0x20bac7450001)) (q (w 0x67c0004177950a 0x5ee232800082f3 0x201bc0370001 0x340f4417d903a) (w 0x5fe5e18000801b 0x20c0c32f0001 0x10f4000418588d2 0x43e0878000830f)))) (q (q (q (w 0x20c4c2570001 0x10cc000418b8b7a 0x63e3cb8000831b 0x2040c0810001) (w 0x2a1c00041938a12 0x67e57c8000832b 0x20d1c6ab0001 0x69c00041a98b8e)) (q (w 0x6b62f58000834f 0x20d7c5f10001 0x13b4000407b80f6 0xc601880008363) (w 0x20dbc5f30001 0x2e24000414b8296 0x6f60e880008373 0x20a3c1470001))) (q (q (w 0xbac00041bf97f2 0x71e1178000838b 0x2014c0290001 0xd404e400189fe) (w 0x1cd45a88548806b 0x123c1ce409d8c2e 0xd43a841c98f12 0x5ec2518146806b)) (q (w 0x51e0278159029a 0x3a40048aa50461 0x3c40518111053a 0x17c031810d032e) (w 0x13c04f8161028e 0x1a641eb84ea80bf 0x76c3ad8a9d0392 0x18ec0d685570082))))) (q (q (q (q (w 0x3dc12e86f50cca 0xdd40b785cb0b9e 0x18e02f80c1115e 0x18c40980050ec1) (w 0x1e42031c05f0182 0x17140ed848f0796 0x18c3ad80b702ce 0x173c07b825d0b96)) (q (w 0x4243e1406380be 0x27e2e785cb0172 0x6742e580210069 0x73c07880b70162) (w 0x128404f8063032e 0xa0c055403580be 0x18e46880e480bf 0x128c03180db01c9))) (q (q (w 0x27e05a8b7880c7 0x622053c0a70eed 0x8e2058c5c90b9e 0x2f40dd812b049a) (w 0x7140d640b5827a 0x3d40c540db817a 0x9d42dd87ed020a 0x5940a8817d032a)) (q (w 0x19c027808902b2 0x1d342e580ba81cb 0x2fc424140e98362 0x1d6c04e846f07be) (w 0x212c12e86650086 0x204c07b86f506ea 0x1d3407488eb115e 0x6c407281b700ce)))) (q (q (q (w 0x204a074c7510946 0x3a408388eb1106 0x128c03381b701ca 0x23ac03140e58362) (w 0x3c62e5830281d3 0x1e72084c1b10e9a 0xd22086c79b0896 0xca40fd825b054a)) (q (w 0xde404e810d05ee 0x6ac10985330e9e 0x1994425874d0212 0x3a407b825d0dea) (w 0xde4119409d8362 0x1e243b182b509e2 0x27439587870efa 0x23ac07b884b04ba))) (q (q (w 0x6c407280e90e9a 0x199c06380ee813b 0x43a04ec09d020e 0x150a072c60b0cce) (w 0x18f40848645072a 0x19c07284a111d6 0x19ba024c049013a 0x2de430640e980ea)) (q (w 0x1d3433381a90eb6 0x1bd43328049013a 0x11fa04ec7510362 0x2743a6875b07be) (w 0x20aa024c0490362 0x1243a8409d8dfa 0x1a4074404992ba 0x11a024c04901d3)))))))) (q (q (q (q (q (q (w 0x199c03388eb006a 0x199c0aa40358092 0x42630581be808f 0xe4a086c1590cce) (w 0xde419684af0b12 0xc940c684970cfe 0xad43be84a10f12 0x382087c7730f0e)) (q (w 0x1d8c087810d0cce 0xd447580470f1e 0xd603080490362 0x107c2e085cf1441) (w 0x128c13a808902ca 0x3940ac8151032a 0x11e0338035009e 0x115a024c5c90069))) (q (q (w 0x2a400b82a90626 0x4cc25e812707ae 0x15432882550092 0x1cc0218727135a) (w 0x6b4457837500f2 0xd400a81b7017a 0x194c32380670e9a 0x23ac02381b109f6)) (q (w 0xe540d6819e802f 0x5c30588af00b2 0x199c475804700ce 0x18c07240178ea2) (w 0x60c3a5404791d6 0x6c400b88eb008e 0x17242e781ca802f 0x23ac00b8069006a)))) (q (q (q (w 0x67a00bc0e912ba 0x11e33380b50212 0xc9434685cf0065 0x6c4250818d11d6) (w 0x5c01a8047021a 0x46c2ba40338092 0x2c447580188093 0x6605781b10946)) (q (w 0x3e409581a50a75 0x12406d824d0032 0x4f4019806900ea 0x5e01a8017008e) (w 0x3fa00cc8410ab1 0x640514033803e 0x22c02d875a8033 0x150a01ac6f90e4e))) (q (q (w 0xbcc3984047819a 0x1d6c18583a88093 0x1a2c02480558df2 0x1bd432986b5008e) (w 0x5c0d8874d09f6 0x174c00b404791d6 0x5e00b85d1008e 0x1b8a00cc69f0031)) (q (w 0x6ec06e40478816 0x2dc00b8667035a 0x3a400b86670212 0x1265a38754802f) (w 0x1d2c3ae82110e9d 0x11c3ae405b8eaa 0x11e3aa87570e96 0x1d441a383df0dcd))))) (q (q (q (q (w 0x104c3a740638eba 0x203203cc75d0ea2 0x13da044c3950b06 0x193c2a0408b8026) (w 0x1a3402487568147 0x23ac02d4049864a 0x6bc0d487570112 0x13c0b781ad00b2)) (q (w 0x5c05e80310182 0x24ec37b80ba809f 0x10c33381af009e 0x1d3400b80bd0062) (w 0x58c055404f8362 0x6042ea4059824a 0x57a02dc1b10296 0x9d4082848d02ba))) (q (q (w 0x1d6c0a781590506 0x6c40a580590302 0x16600b804f00b6 0x60402c805f0205) (w 0x5c02781b10296 0x16e06a80ee80b3 0x13e027866700b2 0x156402cc4950091)) (q (w 0x4c40ca821b02de 0xc40de8033003e 0x5c02781270252 0x191c0cc403181d2) (w 0x12fc2a984fb0532 0x174413a82f10086 0x53c0ac81c7114e 0x4a405e88eb0b92)))) (q (q (q (w 0x262019c1b10296 0x25c116404f802a 0x1744027405f8e4e 0x23ac01885c90066) (w 0x6c40a580bd01d2 0x3340594033802e 0x2ac0048061018a 0x199c02180330c16)) (q (w 0x5c0a580bd01d2 0x5bc02440338362 0x17240958595092a 0x5c01981bd0062) (w 0x16406c4043817a 0xc42e4816f0086 0xc600b8033037a 0xcc018866700b5))) (q (q (w 0xa0c031403181d2 0x1d340a781c70ba6 0x52c05e81810252 0xa0c03c40338362) (w 0x542e981810156 0x2f43ad88eb0066 0x173c4ae81b10296 0x56018801701d2)) (q (w 0xaa449880a30001 0x22c47582cd035a 0x4fc26e81cf09ee 0x1fc0d880bd0256) (w 0x5c00a85cb0b9e 0x1d406a40018062 0x182c00086670012 0x208c0464001802a)))))) (q (q (q (q (w 0x8438785d309f6 0x6c43a681270262 0x542e585cf0002 0x4c401081ef0062) (w 0x49c01880150ba6 0x1bdc12540018002 0x96c0298041070e 0x1bc03a8c0d0ba6)) (q (w 0x1fc00080af00ce 0xc400a85cb0b9e 0xf40d880170e9a 0x8243aa4001802e) (w 0x563a9875b0e4e 0xa8c0ad817301bd 0x20f40d940178cba 0x13040a74021864a))) (q (q (w 0x1d44153875a8063 0xdcc30640338e9e 0x1d34395885d0586 0x4aa01ecb510e66) (w 0x2dc0738143005a 0x4ea020c2350476 0x10e000804b037e 0x4ca019c0330eb9)) (q (w 0x31c5974049841a 0x1d445bc88e8809f 0x13ec41180538e96 0x46402740598eae) (w 0x2ac0b78020809f 0x14e029875680b7 0x1d2c3ae83550ea1 0x7fc094819080c3)))) (q (q (q (w 0x14031c13b02fa 0x47c030870e80f3 0x11743ab40618eae 0x1724000806100ff) (w 0x1d3a044c83f00c3 0x2e3c3aa84271722 0x208c371807704ee 0x11437a869709f6)) (q (w 0x2243ab875d0ea2 0x14403085c90002 0x2c3a6406180c2 0x6843a5400b858e) (w 0x22e4ae80608113 0x1bc37b803f0195 0x186030808b011b 0x8e004802302f9))) (q (w 0x1d6c23681391811 0x1d2c3ab875100a6 0x22e030830280a7 0x266003812300ad) (w 0x1d5c045804d0e99 0x9b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46),(5,67707889611166264981348378),(6,4206091864026900660242),(7,1761313),(10,886440030163260538310246670383),(11,2434166483349640330912404716552239),(12,9298276030113962606706),(13,15772377202),(14,12282405043),(15,12148170866),(16,3221610538),(17,819739804375761011),(19,120410080870557),(20,9298240006268302483570),(21,1058472921126355058),(22,15772000427),(23,129208120172658),(24,623994324019996164526555086963),(25,9298276029017134653472),(26,103372308143996138901364823),(27,12282183794),(28,15771984011),(30,4193019256106993490942229052037356194051309600),(32,1058472918307455130),(33,1053956124540354694),(35,9298240005716868988976),(36,9298010294096447635610),(38,131956429406240),(39,1253521),(41,106394622792134997814394912),(42,846825948758482372526382702647),(43,927820697337643055),(44,8855446081557708898336),(45,103364428169263),(46,120410415710301),(47,11437801064400826023974),(48,16712073440),(49,70728875755933253222948911),(50,15828387402312558772256),(51,1794203),(52,1269899),(53,14698094737),(55,1286299),(56,1695890),(58,1269907),(59,111230030490288337657274415),(60,70728875755928854975111215),(61,118207835955314),(62,1085487363473997856),(63,1966226),(64,14429905030),(65,1360166259886776358),(66,8522940745993075220505),(67,1286289),(68,126458200178762),(70,15033655329),(71,106394770402116380348047392),(72,15101288593),(73,4243233078744349106255),(75,100065759387671),(76,927825645743947823),(77,126447528566826),(78,74961665921305920362217504),(79,1139530565176533085),(82,579425456084811334407837638703),(83,614088989542130356399563874336),(86,103366039781530),(91,11946770586),(92,12282388594),(95,8634098644228005576842),(97,12282388627),(99,1310867),(100,3579064711052628934688),(101,1269894),(102,15100747923),(103,544988887400054809),(104,12282282098),(105,128657021624367),(107,1058466323317743731),(110,12282282131),(113,9298276034515498328114),(115,12416622746),(117,9298240000220116672544),(118,9298276019114752237646),(120,9335169517163748450336),(121,58491143595836943734513836760932999200),(123,420),(125,120410080772243),(126,129208053096587),(128,48384350765078),(133,623996741244247920398138277975),(135,4746653367380451796836415238307919),(138,120410885677171),(139,126456119320623),(143,113260234956847),(145,10268860561),(151,846777345595490438),(153,1135006074090520730),(154,1310877),(156,1286297),(157,1053940179675463727),(164,8633769856713981050927),(167,846776797584769139),(169,63779392602162),(171,15772041355),(174,14765744338),(176,986388935117963421),(180,1053962723153567791),(181,1058445978326098035),(182,311),(184,15772123275),(186,120960977658003),(187,14698561738),(188,1499250),(190,819748601005752435),(191,132506923581613),(194,1139539913844285554),(195,1022417732069646451),(198,1017933376915955826),(199,12282060914),(200,1053936882281431087),(201,136354609651826),(202,12148097178),(205,309521584107537497796823965728),(209,14698381451),(211,7969961814377389703215),(218,166029477404710),(220,1843357),(223,100617327558790),(234,1058466323049865370),(235,128658296430691),(238,614088083216754554153208496160),(239,13651153627726985224245),(249,127008023060646),(262,12685074613),(268,127008291610771),(275,1396146674501828646),(277,1396146674501730326),(283,303),(296,623994626214584615929455706284),(301,1135030266030686301),(302,3449203),(305,131955220553809),(307,9298239996920842690592),(313,416),(315,12987016787981905428497),(332,53332488618016),(333,5111781300645326746326108597837856),(335,53332220182560),(342,76472896852210410891444338),(348,9298239996920775581728),(349,127008090284239),(352,93696215596118192817561625),(354,1058472921126330575),(359,103669853607938883508887577),(363,563003285842821152),(368,563016481593032760),(370,563003285842886688),(380,9150269673679834505239),(383,4612194978513742438417),(384,8855085730906832756774),(385,9150666047629633970208),(396,1630361895557537869),(397,1080977166776860704),(404,481935743771099215),(405,436897547668365329),(425,34155954825249060334985233),(433,59485265268544525803150469104295788561),(461,119861196939379),(473,108207494967663784778072111),(484,36574175471421784959795225),(501,432),(509,12987588814957059964960),(511,9298276029016866521177),(512,1117015867454570701),(519,614090803521236687583271387168),(549,309521584070644009649404862496),(554,309519165923789312967598931985),(556,109412398870107956041179215),(567,7140032177226189398194071995605024),(574,544997684231667760),(575,1135026959375073312),(577,56829162284100301369451494536578220087),(578,1117015867454496920),(590,64984227425315542352191535),(591,544998782669348889),(593,15436898419),(594,15705333875),(603,66194370657973198062354454),(606,76169927396920719559032864),(607,1080987069696835665),(614,36573880323514957748928556),(625,127008023109746),(626,1843312),(637,428),(654,8523413684433464639535),(655,990912328974418034),(659,69823804979453883109654575),(660,71032952232041246001872943),(671,5111781309412621775474955117543538),(675,856720399398518237010145697818),(682,15100780691),(687,981902929555505267),(713,15100756121),(719,704545),(725,126456119574575),(726,13023865240132715667473),(774,12987052816778924843040),(783,3547447),(798,1017933926604423282),(808,14698127513),(809,3514711),(814,56628540211247),(815,3514715),(820,127008291610738),(830,3449191),(832,31133049948876931300982831),(837,136351656902713),(844,13651153631026661179442),(852,10537353369),(872,118761685409906),(875,7140032177226632345236223594078240),(882,12282372265),(890,413),(891,123155772473377),(894,1117015867252736089),(905,8080637785666051260531),(927,1117019166458962054),(966,1067476819429982364),(984,88519075405915),(987,9150593986187708997784),(988,111230030490288337657126959),(999,123155772538913),(1000,5973401625),(1002,71032952232058840738758770),(1009,120410952908914),(1012,8338910223695174844530),(1019,1974368),(1023,115456841883737),(1025,123709756620947),(1033,579422134970316159343226077299),(1034,136351858401432),(1035,129207382007947),(1041,3514721),(1043,1008919575893082144),(1045,53332488683552),(1048,127008760807562),(1055,13892731014),(1064,3547439),(1072,126458267320526),(1103,118761685950611),(1107,129206173802669),(1111,8634062630277010899082),(1113,13892731018),(1114,9298154412583192723617),(1137,3416427),(1159,121510464995532),(1161,120410617782426),(1178,136904298914002),(1190,1085494518957400233),(1198,1261601),(1245,534850550051423518200243028102),(1250,14430126215),(1262,1085496717980950733),(1270,127008761258150),(1273,127008090284167),(1309,129207784521867),(1310,129207784562827),(1338,986406529786921107),(1358,14497276039),(1364,1135011021960085660),(1385,15638126793),(1389,15503999111),(1415,9298276030114432434290),(1440,9298086833846011830353),(1453,12349530247),(1461,131951059410991),(1468,119857237205085),(1480,1058466873409659027),(1516,1058466322579603590),(1521,129208120270962)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x22e0258a750011 0x5625285270029 0x1b8c02d809f04ed 0x208c2ea804516d6) (w 0x184000808b09f6 0x16e3a88757009a 0x1d341ef806509f5 0x1843a8875b00b6)) (q (w 0x1360268051009a 0x1bc02c800b0195 0x2e02680af00ce 0x136083808d0209) (w 0x1662e7800b8016 0x1be202dc16b0011 0x21c12d875b019e 0x18627d88230dae))) (q (q (w 0x1963a882190b96 0x277423583af113d 0x1862e5806102ea 0x128c03080d310c1) (w 0x1c02b808700ca 0x12da030c7510132 0x18437e874d012e 0x8c04c80590016)) (q (w 0x172c08540658002 0x18437e874d00ca 0x8c04c80590016 0xdd40ae40658002) (w 0x20ac32984270906 0x172c085872709f6 0x1cac24f87008117 0x1843a680650f1e)))) (q (q (q (w 0x402c80230132 0x9c25e40238016 0x7cc56d83d70a02 0x1c9a013c01113e6) (w 0xfc2e580270136 0x140be816f0002 0x1862e5800a804f 0xffc3b78b410191)) (q (w 0x12dc17082f880cb 0xf4089868b0dfa 0x1bd441186b508de 0xfc082806509f6) (w 0x1438982f10e9a 0x1d3437e808a807b 0x19401f829a80cb 0x18401e84a7020a))) (q (q (w 0x8c29980270e9a 0x42a013c0590016 0x41201ec74d0dfa 0xf401f806581e6) (w 0x208c1cd80610e9a 0x8c02c802709f6 0x14001800100c6 0x22d2011c7510046)) (q (w 0x68c1878817114e 0x8640208009003a 0x3f40044027820a 0x9e0008027022e) (w 0x2d041ab86990ddd 0x54c14f825d01da 0xdd41eb81db01ee 0x444e28a9d0476))))) (q (q (q (q (w 0x173c2e58027007e 0x4ca013c0230016 0x4bc08f820d0b96 0xf60008009037e) (w 0x140426e816108dd 0x4c56d84c30e9a 0x13ec41180890022 0xfc38982f100c2)) (q (w 0x9c06b803d000a 0x46011800b0b9e 0x4ba013c0650dad 0x21c01d81bf0092) (w 0x1d3427d8823004e 0x2c2e785cb0102 0x1dea01ec0110046 0x9c3b887790896))) (q (q (w 0x157c27d88230b96 0xf4002803f0026 0x173c27785330022 0x204a008c7510016) (w 0xf60b48081022a 0x205456986e504a1 0x12143db840304be 0x745ad80a10b9e)) (q (w 0x4ec08281a70706 0xc01f88af1026 0x40b48061007a 0x7600880230016) (w 0xf63b1810f0f1d 0x8a020c20d0159 0x9c3a640498102 0x19627d88230ea2)))) (q (q (q (w 0x46412d809d0ea1 0x1640828065010e 0x2c00e85cb0092 0x1dd412d80928093) (w 0x29c354875f0ee2 0x13ec41186d7004e 0x157c2e78adb007a 0x124002803f0026)) (q (w 0x44252801d0b96 0x26ea008c00b0046 0x173c200812701ce 0x172c235829d0552) (w 0x41445380f50242 0x1141c8838b00e6 0x7541848b9101f6 0x1d3c225875c8027))) (q (q (w 0x173c00ec7510eb6 0x16c00984ef0a66 0x144030800b0022 0x244c48740138022) (w 0x12c03180d302ea 0xb6c00b40238002 0xecc3ae847f03be 0x1c9c3a9875503ae)) (q (w 0x3dc12e867d0ea2 0x5e25285270b0e 0xc641f281c10999 0x1ec414c865d03be) (w 0xecc3ae847f0dc6 0x1d3c3a9875503ae 0x19f43a887270eb6 0x9cc47180f704ba)))))) (q (q (q (q (q (w 0x8c0828017004f 0x429385cb008a 0x129400580110a66 0x147400040178026) (w 0x5dc1a285cf01c6 0x18c09d80d303b6 0x4c252800b0002 0x8e008804b00c2)) (q (w 0x164013833703b9 0x18408280450046 0x4400080170e9a 0xc03c40178026) (w 0xe0008013002e 0x4ac0c3894d0e7d 0x6fc10680b7005a 0x173c0258009025e))) (q (q (w 0x4400180430016 0x72001c01100a2 0x19c29985cf0b96 0x2e277800b0006) (w 0x1d2c3a785470ea9 0x2c27d865f0ea2 0xc033806f015e 0x14406580028017)) (q (w 0x2344ae80038016 0x47408240038006 0x1e34283400b80ae 0xe40b88025032a) (w 0x4082811d00ae 0x173400140118006 0x1be424f875a8027 0x762e9807e802f)))) (q (q (q (w 0x4600181b90021 0x141401885231551 0x8e0ca80b7029e 0x5bc01085d316d5) (w 0x11400080130046 0x8e00182c50946 0x16c00183091005 0x194c2e88034804b)) (q (w 0x1d34001802509f6 0x16c2aa80110046 0x2dac01040238006 0x5bc10681330b96) (w 0x4bc00480b70aaa 0x114011804b037e 0x4600180010022 0x174c01d8b6b008d))) (q (q (w 0xc00880090026 0x1c00540138002 0x2e00180010026 0x34c49a4013907e) (w 0x8400a84e48043 0x4400080f70cfa 0x5600980030016 0x1c9a010c5d10005)) (q (w 0x543a68021002e 0x1d5c11b8082802b 0x1c406e812d0b9e 0x10200bc0450002) (w 0x50c40a825f0322 0x30c06e82350b56 0x5400b8013000e 0x1e00080110016))))) (q (q (q (q (w 0xc00380050039 0x1c2c98002800f 0x1b8c1a98756800f 0x1d34393874b0ea6) (w 0x174c03a807e8017 0x22ca001c0070006 0x152003c07500d2 0x4637c8753059e)) (q (w 0x13e424a816f0031 0x4e17b850f08b2 0xae400ac0670fc5 0x3c00185cf0b92) (w 0x66213851e802f 0x3c15c80670532 0x7600185c904c6 0x11fc2e5802f081d))) (q (q (w 0xfb4001800f002a 0x8637c87510eb6 0x1d6c1f6800f0635 0x62011c6f90ea2) (w 0xc23f882b00ce 0x8c2e5800f801e 0x1be400b875b07da 0x4d43e740178ea2)) (q (w 0xf8414f4019820e 0x2572011c6f90ea2 0x173c131402580de 0x5c3a680190046) (w 0x21400840238ea2 0x1d341f080230eb6 0x1be40008751002e 0x9e2e880178e4e)))) (q (q (q (w 0xb608e80c700fd 0x1d4c09b84c90602 0xc00080150056 0x6c01540318eae) (w 0x4018874d0022 0x5c393874b0006 0x5c2e980270eb6 0x1a5c01687b88023)) (q (w 0x42e6875d0dea 0x4400b874b0eaa 0xda008c0170ba6 0x8200bc00300ce) (w 0x4405c8235047a 0x103a010c0230006 0x1bc11e87cf00fa 0x6345f18037046a))) (q (q (w 0x4405c80170042 0x8c3ad83ed0006 0x2c3a010c6f90ea2 0x140a080bf055a) (w 0x63c04080d1046a 0x3c404740058172 0x208c37180870f9e 0x143a684fb0656)) (q (w 0x8c3ad83ed0042 0x4437c874b0ea2 0xac2d540058006 0xc05c8001002e) (w 0x862e68004802f 0x1ee400980910e9d 0x1d2c3ab80210eba 0x1bd434b87550172))))))) (q (q (q (q (q (q (w 0x1744001827311c6 0x40088005002e 0x20c2002c0050ba6 0xc5f181850326) (w 0x4e03384b68023 0x5140048bd91475 0xabc26d89ed0a52 0x4033863d13ba)) (q (w 0x5e0018be30326 0x4ac26e853f0fa9 0x64c00b87e9003e 0xc2e58be302fe) (w 0x1d6c09b83c8802f 0x1be439387570ea6 0x860b682c0803f 0x1d4404b801308fd))) (q (q (w 0x17240bc86f90fa2 0x14271874d0ba2 0xc27140138006 0x1d343e880848047) (w 0x4c37c875b0046 0xc00281790e4e 0x28f40c988b28027 0x6a011c00317c6)) (q (w 0x1d44133801b8006 0x17242e785d1004f 0x76c02f402b800a 0x12c00a813b0e9a) (w 0x140bc800100ce 0x1744075402d8006 0x5b401640318b92 0x1c9c3a98031026e)))) (q (q (q (w 0x4c015800102f2 0xae00180050b9e 0x7c3ab849d0e99 0xc0bc87270d16) (w 0x4c3a9802b0eb6 0x1ec004401f8002 0x76c02881570196 0x187c16082270e9a)) (q (w 0x1c9c09b875b07d6 0x26000800302f2 0x7c05283ed0fed 0x1c9c3ad87530012) (w 0xac34580010df2 0xc00281790026 0x1744042875a800b 0x1c9c2cf87d10032))) (q (q (w 0x1be40018179000a 0x340e181b48013 0x254120810100da 0x17c11587570406) (w 0x1d6c428861f0b9e 0x1d4c09b802107d6 0x437c80970012 0x5e400287270b3e)) (q (w 0x11fc3a840058006 0x2f8c06388308013 0x1752006c0030052 0xbc00b40118022) (w 0x4600180230022 0x1b8a009c0030cd1 0x1d443ab875d05fe 0x3408c81130e1e))))) (q (q (q (q (w 0x1da006c0050b92 0x1d7437a869700d6 0x400287510eaa 0x12c0288148802f) (w 0x342e480168033 0x7e091807e802f 0x1d743a784550dc6 0x43a887550eae)) (q (w 0x172400b8021800a 0x174306400d801a 0x19943a8875b0606 0xc009874d0dea) (w 0x138c0294017801a 0x3437a86650006 0xfec0438b788047 0x8c3a683df0c1a))) (q (q (w 0x1d443ad86f50cca 0x1d2a006c017001a 0x1ffc15d83750652 0x3c12d874f07ae) (w 0x172c00281390026 0x443aa875b0ea2 0x1944047400f8b9e 0x1994007874d0066)) (q (w 0x173c2e580050dea 0x19c00c400d801a 0x2572007c0030002 0x1340064007800e) (w 0x4600f8004801b 0x11f2009c04f0009 0x1d6c3ab86e306ce 0x4c5b587510ea6)))) (q (q (q (w 0x5e00680010b92 0x1d44013801d0015 0x3400b80110002 0x82005c0170baa) (w 0x11a00cc00b002e 0x445b58019001e 0x2e00080170016 0x2dac3a584bf0d01)) (q (w 0x1c9c00380110ea6 0x34000800b0b3e 0x5412d8826800f 0x172c00180050272) (w 0x23a005c0070026 0x1d4c371874b0b5a 0x2c3a681390ea2 0x1c00285cf0b96))) (q (q (w 0x1a005c00d0026 0x19f41b140118b96 0xb9416b85890746 0x1d3c09b819b01ee) (w 0x1b8c00d875b0eba 0x439387510ea6 0x13bc00880130a66 0x3400380030b9e)) (q (w 0x1d3436880708003 0x44004803307ae 0x2c2e78001001e 0x1bda000c003000e) (w 0x60098001004a 0x400280cd00fd 0xc0bc80010ba6 0x0)))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h71 h75 h79 h95 h96 h97 h111 h119 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) u125 125) 127)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1286 u81 81),Z2270,Z3488⟩,⟨(R Z509 u66 66),(R (R Z1499 u95 95) u125 125),(R Z2459 u64 64),Z3791⟩,⟨Z723,Z1880,Z2745,Z3931⟩,⟨Z1053,(R Z2089 u33 33),(R Z3015 u114 114),Z4129⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1343,(R (R Z2326 u111 111) u125 125),Z3582⟩,⟨Z610,(R u63 Z1568 63),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3831⟩,⟨(R Z829 u96 96),(R u34 Z1917 34),Z2782,Z3960⟩,⟨(R u82 Z1108 82),(R u34 Z2128 34),Z3177,Z4164⟩⟩,⟨⟨(R u71 Z332 71),Z1402,Z2356,Z3682⟩,⟨(R u79 Z645 79),Z1780,(R Z2644 u123 123),Z3866⟩,⟨Z951,(R (R Z1984 u7 7) u55 55),(R Z2908 u119 119),Z4060⟩,⟨Z1185,Z2185,Z3223,Z1185⟩⟩,⟨⟨Z405,Z1447,Z2376,Z3745⟩,⟨Z671,(R u98 Z1828 98),Z2682,Z3902⟩,⟨(R u82 Z998 82),Z2028,Z2965,Z4104⟩,⟨Z1242,Z2230,Z3327,Z1242⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1306 18),Z2285,Z3495⟩,⟨Z521,Z1508,Z2474,Z3801⟩,⟨Z788,Z1892,(R Z2751 u125 125),Z3938⟩,⟨Z1064,Z2096,Z3085,Z4136⟩⟩,⟨⟨(R u65 Z238 65),(R Z1364 u59 59),Z2330,Z3595⟩,⟨(R Z615 u75 75),(R u98 Z1735 98),Z2597,Z3837⟩,⟨(R u82 Z910 82),(R u98 Z1938 98),Z2789,Z4039⟩,⟨(R u82 Z1119 82),(R u98 Z2148 98),Z3197,(R u82 Z1119 82)⟩⟩,⟨⟨(R u79 (R u71 Z340 71) 79),(R Z1420 u32 32),Z2361,Z3688⟩,⟨Z650,Z1791,Z2652,Z3875⟩,⟨Z961,Z2011,(R (R Z2933 u59 59) u61 61),Z4064⟩,⟨Z1201,(R Z2196 u59 59),(R u128 (R u127 Z3291 127) 128),Z1201⟩⟩,⟨⟨(R u1 Z421 1),(R Z1469 u61 61),Z2380,Z3760⟩,⟨Z680,(R u98 Z1839 98),(R Z2696 u114 114),Z3909⟩,⟨(R u82 Z1009 82),Z2039,Z2971,Z4110⟩,⟨(R Z1260 u17 17),Z2240,Z3335,(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u82 Z1323 82),(R Z2300 u61 61),Z3540⟩,⟨Z565,Z1533,(R u128 Z2480 128),Z3813⟩,⟨(R (R Z798 u15 15) u32 32),(R Z1900 u97 97),Z2757,Z3949⟩,⟨(R Z1072 u81 81),Z2103,(R (R Z3096 u59 59) u64 64),Z4140⟩⟩,⟨⟨Z283,(R (R Z1388 u75 75) u95 95),Z2336,Z3632⟩,⟨Z624,Z1746,(R (R Z2616 u55 55) u59 59),Z3848⟩,⟨Z924,(R u98 Z1948 98),(R Z2805 u114 114),Z4046⟩,⟨(R Z1151 u55 55),(R u98 Z2157 98),(R (R Z3201 u61 61) u64 64),(R Z1151 u55 55)⟩⟩,⟨⟨(R u79 (R u71 Z344 71) 79),Z1429,Z2365,Z3719⟩,⟨(R u79 Z656 79),Z1799,Z2664,Z3881⟩,⟨(R Z966 u81 81),Z2016,Z2946,(R (R Z4070 u32 32) u96 96)⟩,⟨Z1218,(R (R Z2220 u75 75) u123 123),(R u128 (R u127 Z3296 127) 128),Z1218⟩⟩,⟨⟨(R u65 Z440 65),Z1478,(R u63 Z2390 63),Z3765⟩,⟨Z707,Z1852,Z2706,Z3917⟩,⟨Z1025,Z2052,(R Z2989 u50 50),Z4114⟩,⟨Z1268,Z2252,Z3393,Z1268⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),(R u82 Z1331 82),Z2320,Z3560⟩,⟨Z588,(R Z1548 u96 96),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3827⟩,⟨(R u79 Z808 79),(R u34 Z1906 34),Z2768,Z3955⟩,⟨(R u18 Z1089 18),(R Z2114 u97 97),(R u128 Z3115 128),Z4158⟩⟩,⟨⟨(R Z296 u66 66),(R (R (R Z1392 u75 75) u95 95) u123 123),Z2343,Z3641⟩,⟨Z628,Z1765,Z2636,Z3860⟩,⟨Z936,Z1959,(R (R Z2880 u55 55) u64 64),Z4053⟩,⟨(R u71 Z1161 71),Z2170,(R u128 Z3217 128),(R u71 Z1161 71)⟩⟩,⟨⟨Z353,(R Z1442 u96 96),Z2370,Z3735⟩,⟨(R u79 Z660 79),(R u34 Z1811 34),(R Z2673 u50 50),Z3885⟩,⟨(R u18 Z981 18),Z2021,(R (R Z2960 u123 123) u125 125),(R (R Z4076 u32 32) u96 96)⟩,⟨(R Z1234 u96 96),Z2224,Z3318,(R Z1234 u96 96)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z1495 u95 95) u125 125),Z2435,Z3784⟩,⟨Z719,Z1867,(R (R Z2724 u55 55) u61 61),(R (R Z3925 u32 32) u96 96)⟩,⟨Z1038,Z2076,Z2995,Z4122⟩,⟨Z1277,Z2256,Z3469,Z1277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1290 18),Z2275,Z3489⟩,⟨(R Z510 u66 66),Z1500,(R Z2460 u64 64),Z3794⟩,⟨(R u79 (R u71 Z752 71) 79),Z1881,(R (R Z2747 u119 119) u125 125),Z3934⟩,⟨Z1057,Z2091,(R Z3016 u114 114),Z4131⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1344,(R Z2327 u125 125),Z3585⟩,⟨Z611,(R u63 Z1571 63),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3832⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1922 34),Z2783,(R (R Z4019 u32 32) u96 96)⟩,⟨(R u82 Z1109 82),(R u34 Z2131 34),Z3194,Z4166⟩⟩,⟨⟨(R u79 (R u71 Z334 71) 79),Z1403,Z2357,Z3683⟩,⟨(R u79 Z646 79),Z1781,(R (R Z2645 u119 119) u123 123),Z3868⟩,⟨Z952,(R u71 Z1991 71),Z2912,Z4061⟩,⟨Z1186,(R Z2191 u59 59),(R Z3228 u125 125),Z1186⟩⟩,⟨⟨Z406,Z1455,Z2377,Z3756⟩,⟨Z674,(R u98 Z1829 98),Z2683,(R (R Z3903 u32 32) u96 96)⟩,⟨(R u82 Z999 82),Z2029,Z2966,Z4105⟩,⟨Z1247,Z2233,Z3328,Z1247⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1316 82),Z2294,Z3496⟩,⟨Z522,Z1509,Z2476,Z3803⟩,⟨Z790,Z1893,(R (R Z2752 u119 119) u125 125),Z3939⟩,⟨Z1065,Z2097,(R (R Z3092 u59 59) u64 64),Z4137⟩⟩,⟨⟨(R u65 Z239 65),(R Z1366 u59 59),Z2331,Z3596⟩,⟨(R Z616 u75 75),(R u98 Z1736 98),Z2598,Z3839⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1942 98),Z2794,Z4041⟩,⟨(R u82 Z1120 82),(R u98 Z2151 98),(R (R Z3198 u61 61) u64 64),(R u82 Z1120 82)⟩⟩,⟨⟨(R u79 (R u71 Z341 71) 79),Z1423,Z2362,Z3697⟩,⟨Z652,Z1792,Z2653,Z3876⟩,⟨Z962,Z2013,(R (R Z2934 u59 59) u61 61),(R (R Z4067 u32 32) u96 96)⟩,⟨Z1211,(R (R Z2217 u111 111) u123 123),(R u128 (R u127 Z3292 127) 128),Z1211⟩⟩,⟨⟨(R u1 Z424 1),(R Z1470 u61 61),Z2381,Z3762⟩,⟨Z687,(R u98 Z1840 98),(R Z2697 u114 114),Z3913⟩,⟨(R u82 Z1011 82),Z2040,Z2972,Z4111⟩,⟨Z1262,Z2241,Z3337,Z1262⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u82 Z1325 82),(R Z2302 u61 61),Z3542⟩,⟨Z573,Z1534,(R Z2483 u111 111),Z3816⟩,⟨(R u79 Z804 79),(R Z1901 u97 97),Z2761,Z3950⟩,⟨(R Z1074 u81 81),Z2106,(R u128 Z3109 128),Z4153⟩⟩,⟨⟨Z288,(R (R Z1389 u95 95) u123 123),Z2338,Z3635⟩,⟨Z625,Z1751,(R (R Z2619 u55 55) u59 59),Z3854⟩,⟨Z926,(R u98 Z1949 98),Z2859,Z4048⟩,⟨(R (R Z1153 u7 7) u55 55),(R u98 Z2158 98),(R u128 Z3214 128),(R (R Z1153 u7 7) u55 55)⟩⟩,⟨⟨(R u71 Z345 71),Z1430,Z2367,Z3722⟩,⟨(R u79 Z657 79),(R u34 Z1800 34),Z2665,Z3882⟩,⟨(R Z967 u81 81),Z2018,Z2948,(R (R Z4073 u32 32) u96 96)⟩,⟨(R Z1230 u96 96),(R (R (R Z2221 u75 75) u111 111) u123 123),(R u128 (R u127 Z3298 127) 128),(R Z1230 u96 96)⟩⟩,⟨⟨(R u65 Z441 65),Z1479,(R u63 Z2394 63),Z3771⟩,⟨Z709,Z1854,Z2710,Z3918⟩,⟨Z1027,Z2055,(R Z2990 u50 50),Z4115⟩,⟨Z1271,Z2253,Z3399,Z1271⟩⟩⟩,⟨⟨⟨Z194,(R u82 Z1332 82),(R (R Z2323 u111 111) u125 125),Z3561⟩,⟨Z603,(R Z1549 u96 96),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3828⟩,⟨(R u79 Z810 79),(R u34 Z1910 34),Z2773,Z3956⟩,⟨(R u18 Z1094 18),(R Z2115 u97 97),(R u128 Z3116 128),Z4160⟩⟩,⟨⟨(R u79 (R u71 Z328 71) 79),(R (R (R Z1393 u75 75) u95 95) u123 123),Z2345,Z3642⟩,⟨Z637,(R Z1769 u33 33),(R (R Z2641 u119 119) u123 123),Z3861⟩,⟨Z937,(R Z1979 u55 55),(R (R Z2881 u55 55) u64 64),Z4055⟩,⟨(R u71 Z1167 71),Z2172,(R u128 Z3218 128),(R u71 Z1167 71)⟩⟩,⟨⟨Z373,(R Z1443 u96 96),Z2371,Z3737⟩,⟨Z663,(R u34 Z1813 34),Z2679,Z3886⟩,⟨(R u18 Z983 18),Z2025,(R (R Z2961 u123 123) u125 125),(R (R Z4077 u32 32) u96 96)⟩,⟨Z1235,Z2226,Z3321,Z1235⟩⟩,⟨⟨(R Z455 u75 75),(R (R Z1496 u95 95) u125 125),Z2450,Z3786⟩,⟨Z720,Z1868,(R (R Z2726 u55 55) u61 61),Z3928⟩,⟨Z1043,Z2080,Z2997,Z4123⟩,⟨Z1280,Z2257,Z3470,Z1280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1299 18),Z2276,Z3491⟩,⟨(R Z511 u66 66),Z1506,(R Z2461 u64 64),Z3799⟩,⟨(R (R (R u79 (R Z773 u75 75) 79) u95 95) u111 111),Z1886,(R (R Z2748 u119 119) u125 125),Z3935⟩,⟨Z1058,Z2093,(R Z3017 u114 114),Z4132⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1355,(R (R Z2328 u111 111) u125 125),Z3589⟩,⟨(R Z612 u75 75),(R u34 Z1719 34),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3833⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),Z2787,Z4034⟩,⟨(R u82 Z1113 82),(R u34 Z2134 34),Z3195,Z4167⟩⟩,⟨⟨(R u79 (R u71 Z335 71) 79),Z1404,Z2358,Z3684⟩,⟨(R u79 Z647 79),Z1789,(R (R Z2646 u119 119) u123 123),Z3873⟩,⟨Z953,(R u71 Z1997 71),Z2922,Z4062⟩,⟨Z1189,(R Z2193 u59 59),(R u63 Z3246 63),Z1189⟩⟩,⟨⟨(R u1 Z417 1),Z1458,Z2378,Z3758⟩,⟨Z675,(R u98 Z1836 98),Z2692,Z3906⟩,⟨(R u82 Z1000 82),Z2030,Z2968,Z4108⟩,⟨Z1248,Z2235,Z3331,Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1319 82),(R Z2297 u61 61),Z3536⟩,⟨Z528,Z1510,(R u128 Z2477 128),Z3806⟩,⟨Z792,Z1894,Z2753,Z3945⟩,⟨Z1069,Z2100,(R (R Z3093 u59 59) u64 64),Z4138⟩⟩,⟨⟨Z249,(R Z1367 u59 59),Z2332,Z3613⟩,⟨Z617,(R u98 Z1739 98),Z2604,Z3840⟩,⟨Z917,(R u98 Z1943 98),Z2795,Z4044⟩,⟨Z1126,(R u98 Z2152 98),(R (R Z3199 u61 61) u64 64),Z1126⟩⟩,⟨⟨(R u71 Z342 71),Z1424,Z2363,Z3716⟩,⟨Z653,(R Z1794 u97 97),Z2655,Z3877⟩,⟨Z963,Z2014,(R (R Z2935 u59 59) u61 61),(R (R Z4068 u32 32) u96 96)⟩,⟨Z1212,(R (R Z2218 u75 75) u111 111),(R u128 (R u127 Z3293 127) 128),Z1212⟩⟩,⟨⟨(R u1 Z426 1),(R Z1471 u61 61),(R u63 Z2385 63),Z3763⟩,⟨Z701,(R u98 Z1841 98),(R Z2699 u114 114),Z3914⟩,⟨(R u82 Z1012 82),Z2042,Z2977,Z4112⟩,⟨Z1264,Z2242,Z3339,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u82 Z1328 82),Z2307,Z3543⟩,⟨Z584,Z1535,Z2488,Z3823⟩,⟨(R u79 Z805 79),(R Z1903 u97 97),Z2762,Z3951⟩,⟨Z1076,Z2109,Z3113,Z4154⟩⟩,⟨⟨Z289,(R (R (R Z1390 u75 75) u95 95) u123 123),Z2339,Z3637⟩,⟨Z626,Z1763,(R (R Z2620 u55 55) u59 59),Z3858⟩,⟨Z934,Z1955,Z2872,Z4049⟩,⟨(R (R Z1154 u7 7) u55 55),(R u98 Z2160 98),(R u128 Z3215 128),(R (R Z1154 u7 7) u55 55)⟩⟩,⟨⟨(R u79 (R u71 Z346 71) 79),Z1436,Z2368,Z3724⟩,⟨(R u79 Z658 79),(R u34 Z1802 34),(R Z2670 u50 50),Z3883⟩,⟨(R Z969 u81 81),Z2019,Z2958,(R (R Z4074 u32 32) u96 96)⟩,⟨(R Z1232 u96 96),(R (R (R Z2222 u75 75) u111 111) u123 123),(R u128 (R Z3316 u96 96) 128),(R Z1232 u96 96)⟩⟩,⟨⟨(R u65 Z449 65),Z1490,(R u63 Z2396 63),Z3773⟩,⟨Z713,Z1855,(R (R Z2721 u55 55) u61 61),Z3923⟩,⟨Z1032,Z2064,Z2992,Z4118⟩,⟨Z1273,Z2254,Z3439,Z1273⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1337,(R Z2324 u111 111),Z3572⟩,⟨Z604,(R Z1552 u96 96),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3829⟩,⟨(R u79 Z812 79),(R u34 Z1911 34),(R Z2776 u50 50),Z3957⟩,⟨(R u82 Z1103 82),(R u34 Z2122 34),Z3117,Z4161⟩⟩,⟨⟨(R u71 Z329 71),Z1394,Z2348,Z3665⟩,⟨Z638,Z1777,(R (R Z2642 u119 119) u123 123),Z3863⟩,⟨Z948,(R (R Z1982 u7 7) u55 55),(R (R Z2883 u55 55) u64 64),Z4056⟩,⟨(R (R Z1177 u95 95) u119 119),Z2174,(R u128 Z3219 128),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R Z375 u7 7),(R Z1445 u96 96),Z2374,Z3738⟩,⟨Z664,(R u98 Z1826 98),Z2680,Z3895⟩,⟨(R u18 Z985 18),Z2026,(R Z2962 u123 123),(R (R Z4078 u32 32) u96 96)⟩,⟨Z1236,Z2228,Z3324,Z1236⟩⟩,⟨⟨Z486,(R (R Z1497 u95 95) u125 125),(R Z2456 u64 64),Z3787⟩,⟨Z721,Z1872,Z2733,Z3929⟩,⟨Z1051,Z2083,Z2998,Z4124⟩,⟨(R Z1282 u81 81),Z2258,Z3471,(R Z1282 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1303 18),Z2283,Z3493⟩,⟨Z516,Z1507,(R u128 Z2473 128),Z3800⟩,⟨Z777,Z1888,(R (R Z2750 u119 119) u125 125),Z3936⟩,⟨Z1063,Z2094,Z3071,Z4135⟩⟩,⟨⟨(R u65 Z237 65),(R Z1363 u59 59),Z2329,Z3591⟩,⟨(R Z614 u75 75),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2594,Z3835⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),Z2788,(R (R Z4035 u32 32) u96 96)⟩,⟨(R u82 Z1115 82),(R u98 Z2145 98),Z3196,(R u82 Z1115 82)⟩⟩,⟨⟨(R u71 Z336 71),Z1414,Z2359,Z3686⟩,⟨(R u79 Z648 79),Z1790,Z2647,Z3874⟩,⟨Z960,(R (R Z2005 u111 111) u119 119),Z2932,Z4063⟩,⟨Z1192,(R Z2195 u59 59),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z1192⟩⟩,⟨⟨(R u1 Z420 1),Z1464,Z2379,Z3759⟩,⟨Z677,(R u98 Z1837 98),Z2693,Z3908⟩,⟨(R u82 Z1007 82),Z2031,Z2969,Z4109⟩,⟨(R Z1256 u17 17),Z2236,Z3333,(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u82 Z1322 82),(R Z2299 u61 61),Z3538⟩,⟨Z532,Z1532,Z2479,Z3808⟩,⟨Z795,Z1898,Z2755,(R (R Z3946 u32 32) u96 96)⟩,⟨(R Z1070 u81 81),Z2102,(R (R Z3094 u59 59) u64 64),Z4139⟩⟩,⟨⟨Z261,Z1369,Z2333,Z3620⟩,⟨Z618,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2615 u55 55) u59 59),Z3847⟩,⟨Z922,(R u98 Z1944 98),(R Z2804 u114 114),Z4045⟩,⟨Z1129,(R u98 Z2154 98),(R (R Z3200 u61 61) u64 64),Z1129⟩⟩,⟨⟨(R u79 (R u71 Z343 71) 79),Z1428,Z2364,Z3718⟩,⟨Z654,(R Z1795 u97 97),Z2656,Z3880⟩,⟨(R Z964 u81 81),Z2015,(R (R Z2938 u59 59) u61 61),(R (R Z4069 u32 32) u96 96)⟩,⟨Z1215,(R (R (R Z2219 u75 75) u111 111) u123 123),(R u128 (R u127 Z3295 127) 128),Z1215⟩⟩,⟨⟨(R u65 Z437 65),(R Z1473 u61 61),(R u63 Z2388 63),Z3764⟩,⟨Z704,Z1850,Z2700,Z3916⟩,⟨Z1023,Z2043,Z2978,Z4113⟩,⟨Z1265,Z2250,Z3341,Z1265⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),(R u82 Z1329 82),Z2309,Z3559⟩,⟨Z585,Z1536,Z2499,Z3826⟩,⟨(R u79 Z807 79),Z1905,Z2767,Z3952⟩,⟨(R u18 Z1087 18),(R Z2112 u97 97),(R u128 Z3114 128),Z4157⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z1391 u75 75) u123 123),Z2341,Z3639⟩,⟨Z627,Z1764,Z2630,Z3859⟩,⟨Z935,Z1958,Z2878,(R (R Z4050 u32 32) u96 96)⟩,⟨(R (R Z1155 u7 7) u55 55),(R u98 Z2161 98),(R u128 Z3216 128),(R (R Z1155 u7 7) u55 55)⟩⟩,⟨⟨(R u71 Z349 71),Z1440,Z2369,Z3733⟩,⟨(R u79 Z659 79),(R u34 Z1803 34),(R Z2671 u50 50),Z3884⟩,⟨(R u18 Z972 18),Z2020,(R (R Z2959 u123 123) u125 125),(R (R Z4075 u32 32) u96 96)⟩,⟨(R Z1233 u96 96),Z2223,Z3317,(R Z1233 u96 96)⟩⟩,⟨⟨(R u65 Z450 65),(R Z1494 u95 95),(R u63 Z2399 63),Z3774⟩,⟨Z718,Z1866,(R (R Z2722 u55 55) u61 61),Z3924⟩,⟨Z1037,Z2070,Z2994,Z4119⟩,⟨Z1274,Z2255,Z3445,Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1341,(R (R Z2325 u111 111) u125 125),Z3579⟩,⟨Z607,(R u63 Z1566 63),Z2525,Z3830⟩,⟨Z818,(R u34 Z1916 34),(R Z2778 u50 50),Z3959⟩,⟨(R u82 Z1107 82),(R u34 Z2125 34),(R Z3121 u123 123),Z4163⟩⟩,⟨⟨(R u79 (R u71 Z331 71) 79),Z1398,Z2354,Z3680⟩,⟨(R Z639 u15 15),Z1778,(R Z2643 u119 119),Z3864⟩,⟨Z950,(R (R Z1983 u7 7) u55 55),(R (R Z2884 u55 55) u64 64),Z4059⟩,⟨Z1182,Z2179,Z3222,Z1182⟩⟩,⟨⟨(R Z378 u7 7),(R Z1446 u96 96),Z2375,Z3739⟩,⟨Z669,(R u98 Z1827 98),Z2681,Z3896⟩,⟨(R u82 Z997 82),Z2027,(R (R Z2964 u123 123) u125 125),Z4103⟩,⟨Z1239,Z2229,Z3325,Z1239⟩⟩,⟨⟨Z498,(R Z1498 u125 125),(R Z2458 u64 64),Z3789⟩,⟨Z722,(R Z1877 u33 33),Z2736,Z3930⟩,⟨Z1052,(R Z2088 u33 33),Z3001,Z4128⟩,⟨(R Z1285 u81 81),Z2259,Z3473,(R Z1285 u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
