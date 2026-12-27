import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2570227 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12482723870) (lf 90119) (lf 90119)) (lf 6715398561535624495238) (lf 14027399367) (lf 134156727894226)) (node (node (lf 9887797121270329483274) (lf 12482797626) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1071953480082866342) (lf 133605092909203) (lf 3350935)) (node (node (lf 99516339658901) (lf 133056342933606) (lf 99516339658901) (lf 99516339658901)) (lf 12416622771) (lf 6107586635) (lf 3195205)) (node (lf 10478164998020038606868) (lf 3959840811) (lf 136904835915977) (lf 3539321))) (node (node (node (lf 2617368583) (lf 12215148598) (lf 2617368583) (lf 2617368583)) (lf 15637749927) (lf 13691871370) (lf 139104933028021)) (node (node (lf 25840603750407) (lf 15369502784) (lf 25840603750407) (lf 25840603750407)) (lf 106114751783085) (lf 16443482325) (lf 3375385)) (node (lf 118207768879251) (lf 101167352135830) (lf 139103053717661) (lf 3342675)) (node (lf 157232243359766) (lf 68723839311917) (lf 15906463915) (lf 9664413712))) (node (node (node (lf 9740205152083657170950) (lf 16643981347) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 11611234443) (lf 15906611405) (lf 136905574121688)) (node (node (lf 114909770817679) (lf 14362124374) (lf 114909770817679) (lf 114909770817679)) (lf 7084346957107568115856) (lf 118211661586583) (lf 3260709)) (node (lf 119307280507029) (lf 35737953443865) (lf 1089997568963535010) (lf 3539297)) (node (lf 1368227) (lf 680003) (lf 15906480301) (lf 105563317338136))) (node (node (node (lf 2885804043) (lf 136351119769646) (lf 2885804043) (lf 2885804043)) (lf 11611234445) (lf 62128917192781) (lf 8389369917)) (node (node (lf 3422740499) (lf 15435874400) (lf 3422740499) (lf 3422740499)) (lf 133602810945683) (lf 66526963769369) (lf 3359031)) (node (lf 17044376608787) (lf 136901614280857) (lf 131407143526567) (lf 3285391)) (node (lf 1368103) (lf 98531217821732469624815622) (lf 1657386792259289136) (lf 102265050841116)))) (node (node (node (node (lf 1204359) (lf 737310) (lf 1204359) (lf 1204359)) (lf 8486322024707295297670) (lf 14564335817) (lf 2007157)) (node (node (lf 95118293082253) (lf 12483076154) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 6241820755) (lf 3547567)) (node (node (lf 954862087519248530) (lf 136355548954736) (lf 954862087519248530) (lf 954862087519248530)) (lf 16443154581) (lf 1810525) (lf 3342661)) (node (lf 86322065875085) (lf 102816351084699) (lf 136905372803241) (lf 3383707))) (node (node (node (lf 9597689991) (lf 12886237248) (lf 9597689991) (lf 9597689991)) (lf 12416524425) (lf 5167996941) (lf 9298262528114529304756)) (node (node (lf 96216999387275) (lf 136352327729216) (lf 96216999387275) (lf 96216999387275)) (lf 97318524493969) (lf 1761367) (lf 3244315)) (node (lf 118209782145171) (lf 35737953558581) (lf 138553297895580) (lf 3490135)) (node (lf 88521223381137) (lf 35738222010417) (lf 130857723248810) (lf 126453501706256))) (node (node (node (lf 110511187370119) (lf 100067235512366) (lf 110511187370119) (lf 110511187370119)) (lf 12550758539) (lf 183623811153990) (lf 1121530463204868280)) (node (node (lf 114910844690577) (lf 133055269191766) (lf 114910844690577) (lf 114910844690577)) (lf 8855301943827497287824) (lf 972895731106496662) (lf 3309863)) (node (lf 101715094446217) (lf 94300641405253634983526424) (lf 958565) (lf 3342691)) (node (lf 434221) (lf 1679561) (lf 139104127393965) (lf 10201333784))) (node (node (node (lf 5033517067) (lf 12214362166) (lf 5033517067) (lf 5033517067)) (lf 15906218125) (lf 132505178546321) (lf 16980541660)) (node (node (lf 10403094675) (lf 16912449632) (lf 10403094675) (lf 10403094675)) (lf 133603213598867) (lf 136903762043081) (lf 3522871)) (node (lf 32437673615379) (lf 136901614182553) (lf 1071983720075411622) (lf 3482023)) (node (lf 56628003266567) (lf 127008023044231) (lf 1085498367919587536) (lf 10469720092)))) (node (node (node (node (lf 1335443) (lf 15435874334) (lf 1335443) (lf 1335443)) (lf 3825606697) (lf 14564270217) (lf 112434676543674628493180980)) (node (node (lf 1171471) (lf 133053390143546) (lf 1171471) (lf 1171471)) (lf 35737416622097) (lf 6241820693) (lf 3260681)) (node (node (lf 30238650343447) (lf 138555109113976) (lf 30238650343447) (lf 30238650343447)) (lf 1396146674501828646) (lf 53332555816989) (lf 3162443)) (node (lf 720662262378037388) (lf 102816283967642) (lf 9150666052579048063144) (lf 9663963152))) (node (node (node (lf 10134610055) (lf 737315) (lf 10134610055) (lf 10134610055)) (lf 1400875) (lf 6241755149) (lf 1693419988130267224)) (node (node (lf 95667176464518) (lf 786499) (lf 95667176464518) (lf 95667176464518)) (lf 132503030849681) (lf 1540278906820018198) (lf 3408159)) (node (lf 963870385950048390) (lf 35737953558553) (lf 1585320401323098192) (lf 3359067)) (node (lf 88521156264080) (lf 106115288670369) (lf 1941613) (lf 138548129792016))) (node (node (node (lf 110512261177481) (lf 117659421818926) (lf 110512261177481) (lf 110512261177481)) (lf 4094009387) (lf 1712209) (lf 942171)) (node (node (lf 7674638256168252850316) (lf 827482) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 32439284424723) (lf 53332287348809) (lf 3359023)) (node (lf 119309428072601) (lf 106115288719529) (lf 2007269) (lf 3506535)) (node (lf 1482915) (lf 1876173) (lf 16175194287) (lf 133051108442136))) (node (node (node (lf 13624254603) (lf 12214640694) (lf 13624254603) (lf 13624254603)) (lf 11142049619144025096206) (lf 131955422724240) (lf 1949918)) (node (node (lf 12013723795) (lf 16108003440) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 136903761928345) (lf 3350935)) (node (lf 50031738740763) (lf 9150418326558640242840) (lf 66527500755017) (lf 3309941)) (node (lf 127005338443943) (lf 5436416071) (lf 1990771) (lf 131951865233436)))) (node (node (node (node (lf 1543577607) (lf 16912449566) (lf 1543577607) (lf 1543577607)) (lf 7046766601) (lf 6107537483) (lf 139104664576213)) (node (node (lf 3154255887) (lf 117660629778496) (lf 3154255887) (lf 3154255887)) (lf 62125695672337) (lf 16443416787) (lf 3490065)) (node (lf 30238650327047) (lf 101717107957927) (lf 68725987057741) (lf 3440975)) (node (lf 990878240020267148) (lf 35738222026781) (lf 16040960227) (lf 102264245534736))) (node (node (node (lf 13355901063) (lf 16107044899) (lf 13355901063) (lf 13355901063)) (lf 102816082665643) (lf 13758980237) (lf 136905641238745)) (node (node (lf 10035389090457605750792) (lf 16643981379) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 106114751733905) (lf 122610110881991) (lf 3522847)) (node (lf 10330573028832560988168) (lf 66524279136281) (lf 193520556769360) (lf 3440993)) (node (lf 319523) (lf 12953452704) (lf 16175177933) (lf 10939990040))) (node (node (node (lf 900812294652559497) (lf 15369355310) (lf 900812294652559497) (lf 900812294652559497)) (lf 7315267629) (lf 7583965257) (lf 8389566557)) (node (node (lf 1543675923) (lf 16241279066) (lf 1543675923) (lf 1543675923)) (lf 100617462112403) (lf 66526963769429) (lf 3522863)) (node (lf 7969822186296669536392) (lf 136901614297257) (lf 1612345848116068390) (lf 3178861)) (node (lf 1482925) (lf 5839069255) (lf 1974385) (lf 10469269532))) (node (node (node (lf 11476885643) (lf 133053121708086) (lf 11476885643) (lf 11476885643)) (lf 1360112928808026126) (lf 63228026216531) (lf 3227907)) (node (node (lf 14161436819) (lf 16644874360) (lf 14161436819) (lf 14161436819)) (lf 4094107701) (lf 6241869907) (lf 3506497)) (node (lf 85772310036618) (lf 4094124083) (lf 108807751488355205353373736) (lf 3424633)) (node (lf 100617059360903) (lf 5436416009) (lf 134706483716307) (lf 286750))))) (node (node (node (node (node (lf 155659) (lf 12885426206) (lf 155659) (lf 155659)) (lf 8486322024707362447522) (lf 14564270279) (lf 134156727894194)) (node (node (lf 9887797121271134789642) (lf 117660227125306) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1071953480082866318) (lf 117661972979858) (lf 3449251)) (node (node (lf 117108525703317) (lf 136354877866086) (lf 117108525703317) (lf 117108525703317)) (lf 12148170901) (lf 6107586587) (lf 3227973)) (node (lf 10478164998020038606860) (lf 3959840795) (lf 136904835915945) (lf 3187075))) (node (node (node (lf 4764852231) (lf 12482723875) (lf 4764852231) (lf 4764852231)) (lf 12416589993) (lf 1679437) (lf 139104664330421)) (node (node (lf 2080497671) (lf 126456722931776) (lf 2080497671) (lf 2080497671)) (lf 97318524526737) (lf 14832803989) (lf 3424537)) (node (lf 100615582834823) (lf 101167352037526) (lf 139103053652125) (lf 3359063)) (node (lf 157232243359758) (lf 68723839311901) (lf 16040878251) (lf 9664462864))) (node (node (node (lf 84122371432583) (lf 16644333688) (lf 84122371432583) (lf 84122371432583)) (lf 102816082649227) (lf 14832738445) (lf 136905574121656)) (node (node (lf 114909770817677) (lf 15369683030) (lf 114909770817677) (lf 114909770817677)) (lf 8855301943827497320616) (lf 122609976533143) (lf 3309861)) (node (lf 101715631349911) (lf 66524816023593) (lf 827491) (lf 3162467)) (node (lf 1400995) (lf 811075) (lf 139104396091597) (lf 10201096216))) (node (node (node (lf 5033287691) (lf 138550143057966) (lf 5033287691) (lf 5033287691)) (lf 15906218155) (lf 53331750395921) (lf 139104664527069)) (node (node (lf 5570224147) (lf 16107044960) (lf 5570224147) (lf 5570224147)) (lf 102816619585683) (lf 103972048106303450790821912) (lf 3424567)) (node (lf 17044376608779) (lf 106115288604825) (lf 1071984270166999238) (lf 3375473)) (node (lf 30239724216359) (lf 127008023060679) (lf 132507191877809) (lf 105563585773596)))) (node (node (node (node (lf 1335431) (lf 786462) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 15638077641) (lf 66528306159701)) (node (node (lf 112710479126669) (lf 15369453626) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622125) (lf 6241853525) (lf 3383707)) (node (node (lf 1237015) (lf 138554572243056) (lf 1237015) (lf 1237015)) (lf 1098979476296319124) (lf 53332555817045) (lf 3162439)) (node (lf 121506572230805) (lf 12550815914) (lf 132506789159081) (lf 83572547584016))) (node (node (node (lf 10134560903) (lf 1335363) (lf 10134560903) (lf 10134560903)) (lf 15637881001) (lf 6241787981) (lf 9298276040562678857908)) (node (node (lf 96216999387271) (lf 138551351017536) (lf 96216999387271) (lf 96216999387271)) (lf 132503030849705) (lf 1540279456911474758) (lf 3391773)) (node (lf 118209782145159) (lf 31339772813337) (lf 138553297830044) (lf 3539287)) (node (lf 106113677893785) (lf 175926223011896) (lf 130857723052202) (lf 131951059927056))) (node (node (node (lf 110512261111943) (lf 102266258800686) (lf 110512261111943) (lf 110512261111943)) (lf 6862972516324592599178) (lf 183623811153934) (lf 1024115)) (node (node (lf 6493974569610265067656) (lf 136353804124246) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8855301943827363070096) (lf 999917878962077846) (lf 3162411)) (node (lf 119307280490633) (lf 106115288719541) (lf 1876195) (lf 3359079)) (node (lf 10773348927599370633250) (lf 1745097) (lf 9298240007367613317292) (lf 15369175064))) (node (node (node (lf 9597722763) (lf 117659958689846) (lf 9597722763) (lf 9597722763)) (lf 1062946280693907596) (lf 131955422757064) (lf 16980476124)) (node (node (lf 12013707411) (lf 15435874405) (lf 12013707411) (lf 12013707411)) (lf 6863008549520194945170) (lf 119311441666201) (lf 3211577)) (node (lf 50029859659795) (lf 7084382990303170461848) (lf 1908841) (lf 3506545)) (node (lf 88859811120682653817520134) (lf 117661167575174) (lf 1085498367919587504) (lf 10469769244)))) (node (node (node (node (lf 89070240874630) (lf 16107044894) (lf 89070240874630) (lf 89070240874630)) (lf 7046832169) (lf 15638012041) (lf 139104933028083)) (node (node (lf 17043571204107) (lf 136351925076026) (lf 17043571204107) (lf 17043571204107)) (lf 62126769446959) (lf 7852433429) (lf 3244301)) (node (lf 47830836387863) (lf 1396146674501828630) (lf 68725718605853) (lf 3244363)) (node (lf 8117288054694580748428) (lf 102816283967642) (lf 8855486620552901755048) (lf 10939924496))) (node (node (node (lf 11208351879) (lf 1335386) (lf 11208351879) (lf 11208351879)) (lf 32438747504683) (lf 14027432139) (lf 1693419988130267192)) (node (node (lf 95667109314694) (lf 15435874371) (lf 95667109314694) (lf 95667109314694)) (lf 106114751766673) (lf 122610110882003) (lf 3440927)) (node (lf 1253401) (lf 66524816023607) (lf 1585320401323098192) (lf 3244381)) (node (lf 105563922071704) (lf 106115221553312) (lf 68727060930605) (lf 85772107743256))) (node (node (node (lf 756688309946753158) (lf 11677679662) (lf 756688309946753158) (lf 756688309946753158)) (lf 3020251149) (lf 6510223437) (lf 942139)) (node (node (lf 7674638256168252850312) (lf 1876058) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 63225610002451) (lf 66526963769431) (lf 3440943)) (node (lf 6789122479188201341064) (lf 106115288719513) (lf 1892455) (lf 3539303)) (node (lf 1417385) (lf 1876181) (lf 1958119) (lf 136349643374616))) (node (node (node (lf 10403045515) (lf 15369420854) (lf 10403045515) (lf 10403045515)) (lf 1360113478899417126) (lf 1728595) (lf 3162371)) (node (node (lf 14161207443) (lf 16241279077) (lf 14161207443) (lf 14161207443)) (lf 3825639475) (lf 1117012018962530504) (lf 3375425)) (node (lf 85232590957988797898440714) (lf 9150449853405433495704) (lf 66528037642313) (lf 3342709)) (node (lf 100616656707719) (lf 5973286983) (lf 7852679219) (lf 133051376877596)))) (node (node (node (node (lf 2617319431) (lf 11677319203) (lf 2617319431) (lf 2617319431)) (lf 11879653543) (lf 6107521035) (lf 139104664576181)) (node (node (lf 25840603750411) (lf 12885639232) (lf 25840603750411) (lf 25840603750411)) (lf 35737416572945) (lf 14295916693) (lf 3522833)) (node (lf 47832447049751) (lf 101717107957911) (lf 53332555702301) (lf 3457359)) (node (lf 990879889489035404) (lf 35738221977629) (lf 16040960171) (lf 105562780467216))) (node (node (node (lf 13356032135) (lf 16107462768) (lf 13356032135) (lf 13356032135)) (lf 11745468587) (lf 14832771277) (lf 136905641238713)) (node (node (lf 79724190736521) (lf 16912449603) (lf 79724190736521) (lf 79724190736521)) (lf 132504104607913) (lf 122610110881943) (lf 3178789)) (node (lf 88520954929301) (lf 35737953542169) (lf 1859683) (lf 3473761)) (node (lf 352291) (lf 106115221553312) (lf 16175177901) (lf 95667712540696))) (node (node (node (lf 1138699) (lf 126455514972206) (lf 1138699) (lf 1138699)) (lf 4094009357) (lf 7584096337) (lf 8389566525)) (node (node (lf 1812111379) (lf 16643981402) (lf 1812111379) (lf 1812111379)) (lf 133602945179827) (lf 53332287332377) (lf 3162419)) (node (lf 7969822190145161576584) (lf 136901614297241) (lf 1612345298024710182) (lf 3244397)) (node (lf 1876141) (lf 6912811079) (lf 1657386792527921232) (lf 10940022812))) (node (node (node (lf 13624369291) (lf 136351656640566) (lf 13624369291) (lf 13624369291)) (lf 97318524510375) (lf 50033618214931) (lf 3285391)) (node (node (lf 7748434236364146507923) (lf 16912449637) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7852204085) (lf 6241869899) (lf 3522881)) (node (lf 1286173) (lf 33539064422427) (lf 136905372803303) (lf 3449251)) (node (lf 127005875364007) (lf 7047159881) (lf 134706483716275) (lf 1335326))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 548894) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8486285992611741450374) (lf 15638012103) (lf 134156727763122)) (node (node (lf 86321394720907) (lf 12482986042) (lf 86321394720907) (lf 86321394720907)) (lf 1071953480082833550) (lf 133055135768722) (lf 3482023)) (node (node (lf 117110136316053) (lf 138553901154406) (lf 117110136316053) (lf 117110136316053)) (lf 16443154611) (lf 6107521051) (lf 3260741)) (node (lf 88521223397525) (lf 3959775259) (lf 128108608430249) (lf 3219847))) (node (node (node (lf 2617434119) (lf 12483584058) (lf 2617434119) (lf 2617434119)) (lf 11879653513) (lf 6241755211) (lf 9298276040563618513076)) (node (node (lf 3154239495) (lf 131954281152576) (lf 3154239495) (lf 3154239495)) (lf 132503030849709) (lf 16443416725) (lf 3490073)) (node (lf 118207768879239) (lf 100617260679318) (lf 138553297895628) (lf 3424599)) (node (lf 157232243326990) (lf 95509714816837451367415836) (lf 15235375275) (lf 9664503824))) (node (node (node (lf 92918464454791) (lf 16912449571) (lf 92918464454791) (lf 92918464454791)) (lf 12550791339) (lf 15906480269) (lf 136905573990584)) (node (node (lf 114910844559501) (lf 126458199326806) (lf 114910844559501) (lf 114910844559501)) (lf 8855234388183685070992) (lf 999917878962176198) (lf 3326245)) (node (lf 119307817394327) (lf 66524816023577) (lf 860261) (lf 3228003)) (node (lf 1466531) (lf 696397) (lf 139104396091565) (lf 117657945423896))) (node (node (node (lf 2885902347) (lf 102266795671606) (lf 2885902347) (lf 2885902347)) (lf 11879686285) (lf 62128917192721) (lf 139104597410012)) (node (node (lf 3422773267) (lf 16241279072) (lf 3422773267) (lf 3422773267)) (lf 133603213631667) (lf 136903762043093) (lf 3473719)) (node (lf 32437673631771) (lf 136902151184553) (lf 1071984270166999206) (lf 3441009)) (node (lf 30239724199943) (lf 118210990497927) (lf 132507057856689) (lf 10469531676)))) (node (node (node (node (lf 1204363) (lf 827422) (lf 1204363) (lf 1204363)) (lf 3825541159) (lf 14027399305) (lf 68727597867093)) (node (node (lf 918828891648401546) (lf 126456320278586) (lf 918828891648401546) (lf 918828891648401546)) (lf 62125695688749) (lf 7852466261) (lf 3178761)) (node (node (lf 17044108140563) (lf 136355683172466) (lf 17044108140563) (lf 17044108140563)) (lf 1499191) (lf 53332555817037) (lf 3211591)) (node (lf 121506572230797) (lf 12550815898) (lf 136904835670185) (lf 85771570872336))) (node (node (node (lf 11208302727) (lf 14362001443) (lf 11208302727) (lf 11208302727)) (lf 15637749897) (lf 7315529805) (lf 2039929)) (node (node (lf 79174434898054) (lf 14362001475) (lf 79174434898054) (lf 79174434898054)) (lf 106114751783057) (lf 1540279456911474710) (lf 3522845)) (node (lf 819738705199775878) (lf 66524279136309) (lf 1827030) (lf 3211609)) (node (lf 106113677893777) (lf 175926223011888) (lf 129757540335786) (lf 133050571571216))) (node (node (node (lf 92919001391241) (lf 105564793733166) (lf 92919001391241) (lf 92919001391241)) (lf 1417261) (lf 183623811121166) (lf 1024091)) (node (node (lf 7674566190327676371080) (lf 138552827412566) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1466419) (lf 999917328870719638) (lf 3244331)) (node (lf 119309428007061) (lf 101717107974297) (lf 1908965) (lf 3424615)) (node (lf 1384611) (lf 1876169) (lf 1974511) (lf 126454038577176))) (node (node (node (lf 10403029131) (lf 12214550582) (lf 10403029131) (lf 10403029131)) (lf 1433647) (lf 114912656949392) (lf 139104597410012)) (node (node (lf 14161191059) (lf 15436914790) (lf 14161191059) (lf 14161191059)) (lf 8929043885775664726162) (lf 136903762043033) (lf 3391803)) (node (lf 32437673615371) (lf 9150449853405433594024) (lf 66528037642343) (lf 3539313)) (node (lf 100617059377319) (lf 126457260597382) (lf 1085498367919390896) (lf 10469810204)))) (node (node (node (node (lf 1105927) (lf 16241279006) (lf 1105927) (lf 1105927)) (lf 3825541129) (lf 8560262142083443769480) (lf 136905641320661)) (node (node (lf 25840603766799) (lf 138550948364346) (lf 25840603766799) (lf 25840603766799)) (lf 62125695688721) (lf 14564368595) (lf 3293453)) (node (lf 47832447000599) (lf 1396146674501730326) (lf 68725987057749) (lf 3342667)) (node (lf 990879889489084564) (lf 35738222026805) (lf 9150634525732254580904) (lf 95667175669776))) (node (node (node (lf 13355835527) (lf 1335392) (lf 13355835527) (lf 13355835527)) (lf 32438747488267) (lf 14832738507) (lf 1693419988130136120)) (node (node (lf 1187857) (lf 16107044931) (lf 1187857) (lf 1187857)) (lf 132504104607917) (lf 119311441748167) (lf 3473695)) (node (lf 48932092846089) (lf 31339772715033) (lf 193520556802136) (lf 3318163)) (node (lf 105563922071696) (lf 12953518256) (lf 13429788191944442740780) (lf 10200793112))) (node (node (node (lf 900812294115631238) (lf 11677728814) (lf 900812294115631238) (lf 900812294115631238)) (lf 7315234859) (lf 7583965261) (lf 745531)) (node (node (lf 7674638256168252833928) (lf 15435874394) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 92487031319405306755432466) (lf 53332287348761) (lf 3457327)) (node (lf 7969714099905612644488) (lf 136902151184567) (lf 1612345848116297798) (lf 3309929)) (node (lf 1482921) (lf 125358554317000) (lf 1958063) (lf 138548666662936))) (node (node (node (lf 11476787339) (lf 126456051843126) (lf 11476787339) (lf 11476787339)) (lf 1360113478899417102) (lf 50033618231379) (lf 3187075)) (node (node (lf 12013756563) (lf 16242221170) (lf 12013756563) (lf 12013756563)) (lf 4094074931) (lf 977398781112287384) (lf 3440961)) (node (lf 102814874558611) (lf 9150449853405299277976) (lf 66528037642281) (lf 3252619)) (node (lf 127005875314855) (lf 7047028807) (lf 7718330451) (lf 136349911810076)))) (node (node (node (node (lf 4764803079) (lf 11678277678) (lf 4764803079) (lf 4764803079)) (lf 12416524455) (lf 12175256454401242972170) (lf 134706483601589)) (node (node (lf 2080497675) (lf 12885688384) (lf 2080497675) (lf 2080497675)) (lf 62126769446953) (lf 14832836821) (lf 3293461)) (node (lf 84023517546404981246148614) (lf 100617327796375) (lf 68725987057693) (lf 3490127)) (node (lf 17044242358287) (lf 68723839311925) (lf 15906660555) (lf 9664225296))) (node (node (node (lf 7305658333200028598407) (lf 16241279011) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 102815948431499) (lf 15906513101) (lf 136905641107641)) (node (node (lf 114908697059469) (lf 14362034262) (lf 114908697059469) (lf 114908697059469)) (lf 132503030800529) (lf 122609976631495) (lf 3195173)) (node (lf 84122774184073) (lf 66524816023605) (lf 13060808269526108487714) (lf 3490145)) (node (lf 417827) (lf 581699) (lf 16980484301) (lf 100065759117336))) (node (node (node (lf 1812045835) (lf 131953073193006) (lf 1812045835) (lf 1812045835)) (lf 7315365933) (lf 6510223377) (lf 8389501021)) (node (node (lf 3422724115) (lf 16912449626) (lf 3422724115) (lf 3422724115)) (lf 102816485367955) (lf 66526963769417) (lf 3277107)) (node (lf 7969822190145161560200) (lf 106115288703129) (lf 131407277777123) (lf 3309933)) (node (lf 1876149) (lf 6912925767) (lf 1657386792527921200) (lf 95667980976156))) (node (node (node (lf 13624500363) (lf 138550679928886) (lf 13624500363) (lf 13624500363)) (lf 131403519221927) (lf 102158438020455122562727954) (lf 3293443)) (node (node (lf 10182981059645553156114) (lf 16913309820) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 7852236853) (lf 51133398212635) (lf 3547567)) (node (lf 51131384569883) (lf 4094124075) (lf 132506789404873) (lf 3473785)) (node (lf 127005338427527) (lf 5973286921) (lf 134706483585203) (lf 11677319198))))) (node (node (node (node (node (lf 1138823) (lf 14362001438) (lf 1138823) (lf 1138823)) (lf 8486322021408760414342) (lf 13490512009) (lf 133605831098546)) (node (node (lf 95117487743115) (lf 12483035194) (lf 95117487743115) (lf 95117487743115)) (lf 1071952929991475342) (lf 1744981) (lf 3514795)) (node (node (lf 954862087250813074) (lf 133057014022256) (lf 954862087250813074) (lf 954862087250813074)) (lf 16443187381) (lf 12765561280206010400794) (lf 3293509)) (node (lf 121506840682651) (lf 11584825526706189451290) (lf 136905372803273) (lf 3416479))) (node (node (node (lf 4764917767) (lf 12885426211) (lf 4764917767) (lf 4764917767)) (lf 15637815465) (lf 7315497035) (lf 9150688575524852891828)) (node (node (lf 3154370575) (lf 133053792796736) (lf 3154370575) (lf 3154370575)) (lf 106114751783081) (lf 9003002018649834406036) (lf 3522841)) (node (lf 118209782161559) (lf 1515577) (lf 121510263619740) (lf 3473751)) (node (lf 1288046537603203086) (lf 1581121) (lf 130857723248842) (lf 15369109520))) (node (node (node (lf 92919001325703) (lf 16912769148) (lf 92919001325703) (lf 92919001325703)) (lf 11745452171) (lf 5033746447) (lf 136904768684216)) (node (node (lf 97317584773257) (lf 131955757547606) (lf 97317584773257) (lf 97317584773257)) (lf 8855301943827497320592) (lf 999917878962176150) (lf 3211559)) (node (lf 101715631349909) (lf 66524279021593) (lf 893029) (lf 3309923)) (node (lf 1859747) (lf 11953940565911115726914) (lf 132507057627309) (lf 10201284632))) (node (node (node (lf 5033385995) (lf 105565330604086) (lf 5033385995) (lf 5033385995)) (lf 15906250925) (lf 132505178579089) (lf 16980541676)) (node (node (lf 10134659219) (lf 16643981408) (lf 10134659219) (lf 10134659219)) (lf 133602945163411) (lf 119311441764505) (lf 3506487)) (node (lf 50029859676187) (lf 136902151184537) (lf 1071984270166769830) (lf 3457393)) (node (lf 56628540203047) (lf 127007083520135) (lf 132507057660081) (lf 117658213859356)))) (node (node (node (node (lf 1335435) (lf 1875998) (lf 1335435) (lf 1335435)) (lf 2751782921) (lf 15638143177) (lf 68727597867061)) (node (node (lf 918828892453707914) (lf 131953878499386) (lf 918828892453707914) (lf 918828892453707914)) (lf 35737416622121) (lf 7852499029) (lf 3227913)) (node (node (lf 17044108140551) (lf 138554706460786) (lf 17044108140551) (lf 17044108140551)) (lf 31339772698647) (lf 68725987057755) (lf 3342663)) (node (lf 121506840682645) (lf 12550750362) (lf 9150666052579048063176) (lf 9663922192))) (node (node (node (lf 13355786375) (lf 14362632278) (lf 13355786375) (lf 13355786375)) (lf 8560118009301034123400) (lf 7315628109) (lf 66527500640313)) (node (node (lf 95667176464522) (lf 737347) (lf 95667176464522) (lf 95667176464522)) (lf 132504104607919) (lf 1540279456911376406) (lf 3359007)) (node (lf 963853893275631750) (lf 35737953558569) (lf 53332555800657) (lf 3277145)) (node (lf 106113677861009) (lf 175926222979120) (lf 130857051963562) (lf 136349106503696))) (node (node (node (lf 110511187435657) (lf 11677491246) (lf 110511187435657) (lf 110511187435657)) (lf 3288703019) (lf 183623408467982) (lf 1024059)) (node (node (lf 7674638247921714299016) (lf 786522) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 32439284441139) (lf 1777753) (lf 3309867)) (node (lf 101715631349897) (lf 136901614297269) (lf 1941733) (lf 3457383)) (node (lf 1417379) (lf 1745101) (lf 16175194343) (lf 131951596797976))) (node (node (node (lf 11476770955) (lf 12214599734) (lf 11476770955) (lf 11476770955)) (lf 26941189316623) (lf 131955422757008) (lf 1958111)) (node (node (lf 10403111059) (lf 16107044965) (lf 10403111059) (lf 10403111059)) (lf 8929061900174174208146) (lf 136903762026649) (lf 3277117)) (node (lf 50029859659787) (lf 9150449853405433594008) (lf 62129454243913) (lf 3178869)) (node (lf 96218610196615) (lf 1646665) (lf 1085498367650955440) (lf 126454307012636)))) (node (node (node (node (lf 1006706695) (lf 16643981342) (lf 1006706695) (lf 1006706695)) (lf 7046897705) (lf 1663051) (lf 136905641320629)) (node (node (lf 2080514063) (lf 12885450816) (lf 2080514063) (lf 2080514063)) (lf 62126769446957) (lf 14832804051) (lf 3457297)) (node (lf 30238650327059) (lf 1396146124410372118) (lf 53332555767837) (lf 3359055)) (node (lf 990879889489084556) (lf 35738222026797) (lf 9150666052578913616040) (lf 100065222246416))) (node (node (node (lf 11208417415) (lf 15436374118) (lf 11208417415) (lf 11208417415)) (lf 10994520700901422022666) (lf 15906480331) (lf 1693419987324829752)) (node (node (lf 10035389090457605750796) (lf 16241279043) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 132503030833297) (lf 119311441748119) (lf 3490079)) (node (lf 10330573028832560988180) (lf 66524279136297) (lf 193520556802128) (lf 3375457)) (node (lf 105563922038928) (lf 12953518240) (lf 16980517101) (lf 10200834072))) (node (node (node (lf 900812294652502150) (lf 11677769774) (lf 900812294652502150) (lf 900812294652502150)) (lf 4094042157) (lf 6510223433) (lf 2072701)) (node (node (lf 1204243) (lf 16107044954) (lf 1204243) (lf 1204243)) (lf 102816619602099) (lf 66526426882073) (lf 3506479)) (node (lf 7969822190145161576596) (lf 101717107875993) (lf 1612345848116297766) (lf 3342697)) (node (lf 1876137) (lf 1630279) (lf 16040911023) (lf 10469228572))) (node (node (node (lf 13624270987) (lf 131953610063926) (lf 13624270987) (lf 13624270987)) (lf 1360113478899384334) (lf 47834460741651) (lf 3195139)) (node (node (lf 14161240211) (lf 16643981413) (lf 14161240211) (lf 14161240211)) (lf 7852171315) (lf 1117012018828214424) (lf 3473729)) (node (lf 102814874558603) (lf 1531963) (lf 108807751456828358694338600) (lf 3375481)) (node (lf 127004935774343) (lf 7047094345) (lf 7718330419) (lf 138548935098396)))) (node (node (node (node (lf 1543626759) (lf 12214255651) (lf 1543626759) (lf 1543626759)) (lf 11342766217) (lf 13758980235) (lf 139104933028053)) (node (node (lf 3154239499) (lf 12885729344) (lf 3154239499) (lf 3154239499)) (lf 62126769446929) (lf 16443449557) (lf 3211543)) (node (lf 100615582834835) (lf 101167352135846) (lf 105181121517887267174711324) (lf 3539279)) (node (lf 1288046537603203086) (lf 35738221912093) (lf 15906660523) (lf 117657408552976))) (node (node (node (lf 1122313) (lf 16241680498) (lf 1122313) (lf 1122313)) (lf 12550774955) (lf 14027432077) (lf 136904835801273)) (node (node (lf 97316511015049) (lf 14362083414) (lf 97316511015049) (lf 97316511015049)) (lf 132504104607889) (lf 122609976631447) (lf 3227941)) (node (lf 101715094462613) (lf 66524279119897) (lf 16309346531) (lf 3514795)) (node (lf 811043) (lf 614467) (lf 16980484269) (lf 102264782405656))) (node (node (node (lf 1812062219) (lf 133052584837166) (lf 1812062219) (lf 1812062219)) (lf 11879686315) (lf 7583965201) (lf 8389500989)) (node (node (lf 1812127763) (lf 1876064) (lf 1812127763) (lf 1812127763)) (lf 133603213615283) (lf 53332287234073) (lf 3309875)) (node (lf 1269787) (lf 136902151184565) (lf 128108608413863) (lf 3342701)) (node (lf 1026919682631073954) (lf 6912794631) (lf 1657386792527724592) (lf 100066027552796))) (node (node (node (lf 7453250302387237781643) (lf 105565599039546) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 792729753094504590) (lf 133605092925651) (lf 3326211)) (node (node (lf 86321931657363) (lf 131956831289446) (lf 86321931657363) (lf 86321931657363)) (lf 7852171285) (lf 6241869851) (lf 3178821)) (node (lf 51131384569877) (lf 4094124059) (lf 132506789404841) (lf 3506553)) (node (lf 127005875298439) (lf 7047028745) (lf 133605898215603) (lf 12214255646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x244e3d1829510a9 0x213248ac5470b69 0x1e6a48bc295053e 0x245e48b87950526) (w 0xf5248cc45b0891 0x25413a491b8812 0x247e3c4874a923b 0x1bcc490c7890d5d)) (q (w 0x1b4a492c1a11247 0x24a63a689278ef6 0x24ae470856d11cd 0x15b4496c4e10f99) (w 0x24c63c486f2925f 0x242447184e10f9d 0x24d60b881a09267 0xebc37dc6890df5))) (q (q (w 0x1d343bd86b2926f 0x240c49688e09273 0xebc34386f8925b 0x57c1c6493b8d6e) (w 0x24fe3bd8778927b 0xebc31989418dea 0x1de43bd87649287 0x251e29f8562928b)) (q (w 0x1b424a4c4eb07a9 0x24843bb494b8f12 0x253e3bd8738929b 0x254e29c89518ef2) (w 0x15b431849558c6a 0x2566490873692af 0x1e243bb495b834a 0x1a0c3bc863492bb)))) (q (q (q (w 0x204c232878e92bf 0x258e342874e92c3 0xc944b2c21d0641 0x24c649886d092cf) (w 0x165a4b4c95d0dc1 0x10cc48d496b8442 0x25be3c4876292db 0x68c4b8c6890d71)) (q (w 0x25d63ba875a92e7 0x1c0a4bbc5b50d7e 0x25d61e385b512ea 0xa1a34cc73f0d31) (w 0x79c1394979848a 0x25f6118838e92f7 0x25fe0d1827502be 0x1a2e34586af0da2))) (q (q (w 0x169a368c2e50641 0x252c3b149818bf2 0x26160af838e9307 0x1fc24c3c293075d) (w 0x1ad24c4c8d70a22 0x132a4c5c6d50ed2 0x5c40d1498d824a 0x14e431785e0931f)) (q (w 0x1bcc39b8763075e 0x71417480128c5f 0x1b6e3c186da9323 0x18aa4c9c3330621) (w 0xf8c1024995860e 0x25bc3a549978076 0x266e20083ec9333 0x267614180770b55))))) (q (q (q (q (w 0x267e11d82a50b76 0x9e44d0c98b0345 0x68a4d1c37d06fe 0x1b5434286b5127a) (w 0x269e08881a4934b 0x199a4d4c30105d5 0x6ac44e49ab84c6 0x26be2db85e8935b)) (q (w 0x18124d8c4ed0c8d 0x248c0d249b38c26 0xd740ef49b5875a 0x26e64178012936f) (w 0x1be44ddc73f0e79 0x1c6a4dfc537137b 0xaec1dd49c18ed2 0x1c7639f871c9387))) (q (q (w 0x1a0c37149c58dae 0x27264ac8536938f 0x1e24398419f833e 0x272e32688948e63) (w 0x1e1c37649cd910a 0x20ce41980128ddb 0x273e442817502ee 0x4a4e8c9bf0759)) (q (w 0x20a400949d3908e 0x20d641a80129053 0x1c22412c8250025 0x275636283c70d02) (w 0x275e33582670771 0x25224dbc363136d 0x26f41d6494989ce 0x1b5634286d493b3)))) (q (q (q (w 0x199a4edc6f704ee 0x277e2a789dd8aa2 0x1bcc370c7890dc1 0x1b9a4f1c31513c3) (w 0x1adc18a89e58d0e 0x153c2a8866493cf 0x27ae3bd872493d3 0x27be25789ed8d66)) (q (w 0x1ddc4f8c7890e45 0x27d64b786ae93e7 0x1db24fbc9c70d65 0xc5a4fcc5e10d12) (w 0x9da4f2c6b713ca 0x208400949fb8da6 0x1a2634486d89043 0xee24fec9eb0e31))) (q (q (w 0xccc46549ff8542 0x21ea500c89910d6 0x280e437886b09a6 0x1ada502c9f10e6d) (w 0x13b432246878d0e 0x281e11081de8d6f 0x21bc44e833311cd 0x1bac3c286bc9413)) (q (w 0x19ec36e46bd8396 0x77a33dc6c105aa 0xf1a36ec8c3105e 0x7141c546eb8dfe) (w 0x277c4db482f8386 0x211c0ef482f905e 0xd8c417884791fa 0x1a0436249b786ba)))))) (q (q (q (q (q (w 0x1cc14346818396 0x282e30986448d8b 0x28361da825f0715 0x191c2a88617140d) (w 0xe2a503c1c10c8a 0x28461c68a0f80f2 0x9dc509c94b0e6d 0x7040e28324942b)) (q (w 0x28661228280942f 0xed250dc2450b55 0x25dc0e54a1d855e 0x287e309860292ef) (w 0xeb2510c53f0b51 0x1e2438b4a2393b6 0x1134513c737144b 0x242a515c5371453))) (q (q (w 0x1902516c9050af6 0x270435a4a2f8c26 0x1c9a519c44d1463 0x249c3714a3592c6) (w 0x28de15a83b8924f 0x1c6251cc9ef0349 0x7ec1434a3b8ef6 0x28fe2b68558947b)) (q (w 0xd22520c93b0349 0x1b141c743498d7a 0x4a35ec66f0486 0x285c00946c5903a) (w 0x290e1818108942f 0x29163f58167119d 0x291e2a585510c01 0x292613b898b0349)))) (q (q (q (w 0x8124cdc99b0bdd 0x102c2ca4a4b8382 0xe2a526c5ed0bd6 0x15443214a4f85ae) (w 0xb8c1904a518a9a 0x103c2f74a53823e 0x1a143b34a558812 0x296603d85aa94af)) (q (w 0x296e42884d310c1 0x1fac4748513119d 0x153c21e85ca8a27 0x176c4a2863694bb) (w 0xdcc0ea836e94bf 0x74c0ec837086df 0x298614883ae86e7 0x298e03780750195))) (q (q (w 0x80a532c2230581 0x79c46a4a67843a 0xb341c54a6990da 0xe32536c23114d7) (w 0x249c1884a6f8602 0x249c13c4a7184f2 0x29d63c1867294e7 0x29de0e580050d76)) (q (w 0x18d253cc56b0c65 0x138431a460b8c16 0x9d449883ac94f7 0x19d4339800494fb) (w 0xc544b486368ce7 0xcc419987d28ceb 0x80e0e0820292d3 0x213253fc2bb0769))))) (q (q (q (q (w 0x9e2540c8490666 0xce453d4a8383ce 0x2a160f3855a94f7 0x15060e3854b0a81) (w 0x16ba543c6850dc9 0x16a2544c07900f6 0x11b2545c2310b62 0x2a362f585ed0816)) (q (w 0x1de03a80770b5d 0x16a2547c333075d 0x25bc38b4a918b6e 0x1a1634286f692df) (w 0xa12549c6090cc9 0x12842934a958076 0x2a661228282952f 0xebc342c6850ecd))) (q (q (w 0x2a6e30486688ecf 0x200a54ec5b70cc9 0x24413a4a9f8666 0x2a8e24f86269543) (w 0xeac552c9e10625 0x2aa61828668954f 0x199a3a7ca870e9d 0x19aa543c5b10c12)) (q (w 0x15f42f44aab8b62 0x2abe4c18274955b 0xb3434186e30621 0x1b8e0f383108d07) (w 0x1552558c4a10cd5 0x1e0c3884ab38ad6 0x2ad614485de8e23 0x1eaa55bc5ef1149)))) (q (q (q (w 0xa4c55cc85d0522 0x245c55c4abb84da 0x2af64f887629573 0x1d3255fc3391151) (w 0xec2664ac18ef6 0x12741ea4ac3806e 0x25764ae8716958b 0x17a42f682270b29)) (q (w 0x2b1e2d885aa8b2b 0xb1a564c49707a9 0x164a163c2c903a6 0xb2632086450456) (w 0x1b62557caaf0bbd 0x87452546d993f2 0xc94565c32113f3 0x1ee63dc8012959b))) (q (q (w 0x1bfa567c7650bc1 0x29d61e3800514ea 0xdc20e6c1cd0025 0x2b461dc83b70446) (w 0x180a569c40b07a9 0xb941924ad58a76 0x2b66172839295af 0x7541a58205063d)) (q (w 0x27564ea81ca840b 0xf5256dc49f0cc9 0xfaa028c1d700a2 0x276429a4add8806) (w 0x14a41e7852a93b3 0x14ae23285388a53 0xe3256fc73f0ed5 0x25244c64ae185ca))))))) (q (q (q (q (q (q (w 0x2b8e2508600931b 0x1902572c4d50a69 0x1912573c58d09d2 0x131a574c6410456) (w 0xeba575c4cd0806 0x2543cb49e193c2 0x19a44314aed9092 0x17cc33d81ca95df)) (q (w 0x195446b467b85ee 0x10ec22180ce95e3 0x28862e98a2095e7 0x2bd60d089ed0959) (w 0x68457bc9590a69 0x2bee172860695f3 0x29d257ec2d90641 0x180257fc4190836))) (q (q (w 0x27dc0d24b018a7e 0xeaa582c3131607 0x17f43134b078746 0xaec2f54b09860a) (w 0x12bc50285389617 0x2c3e0d583b6961b 0x2c4623d847514e9 0xe2a589c56b0bdd)) (q (w 0x256429c4b15860a 0x117458cc1a3162f 0x254c31b4b1b812e 0x15a4a9c56d09c2) (w 0xa606a80d10052 0x180a56fcadf0e79 0xe3c1754b1d85ca 0x16fc3154b1f860a)))) (q (q (q (w 0x7d418c81df0c8e 0x18043038305163e 0xf2c20284830aca 0x19bc2d483eb15ba) (w 0x16ec2cb4add8a7e 0x2c7e30e861503be 0x2b84590c6551095 0x8841008b2390a6)) (q (w 0x19bc40e85630ad2 0x19344314b258a7e 0xf54594c619164f 0x2b7425e83e30c02) (w 0x107c03d8853164a 0x19bc42c881d0b5e 0xbaa56ec00d0a7e 0x180430382490c3a))) (q (q (w 0x3440e853f15ba 0x132427387ba964b 0xe3a595c10b0222 0x19544258b2d8492) (w 0x289c2244b2f90a6 0x27dc1894b318a72 0x218a599c1a113ef 0x16ec0ef4b358b6e)) (q (w 0x191457482c90602 0x190c1938312966f 0x1b9c3a885550ad6 0x2ce625787290e7e) (w 0x14d259acb3510b9 0x12b2392c725129e 0x1ae439181a10a06 0x1d0439b86fd0f12))))) (q (q (q (q (w 0x6924a7c11b0d73 0x68259dc4ad13da 0x2cdc3024b3d962e 0x176a59fc61509ca) (w 0x21742b68b4188b6 0x1d8c32688630b6e 0x1abe2d886af0f12 0x2cfc4308b438342)) (q (w 0x1ff442988551656 0x2d1642d8859103a 0x13bc3dd81151671 0x18141668b37099e) (w 0x216c42c881d0c2a 0x27bc0d04b379092 0x1ff459cc11b13df 0x2d1e4288a5b02be))) (q (q (w 0x1554326856d1669 0x2d1c42a4b358ea2 0x2d1442883dd166e 0x16bc29d815f1092) (w 0xfb43378b2f00f2 0x2cfa592cb2510b6 0x2b62597c6151602 0x2c8c5924b378492)) (q (w 0x2cfe2bf85649647 0x77c2e58b4583ea 0x1804120861d0c32 0x216440e853f15ba) (w 0x14e25a3c66f079e 0xb945904b4988ae 0x127c5a6c6051697 0x2d0c429810b0992)))) (q (q (q (w 0x57c42a88530ffa 0x2cbc43083ed1646 0x2d1c42d8859103a 0x14f42aa4b23964a) (w 0x2c8c2964b258e8e 0x2d0e59486009647 0x2c8e591859d10a6 0x2644425865510a5)) (q (w 0x2d1e59186150c0a 0x2644303859f0725 0x24d40d0884b02be 0x214c42a8b2b0d5e) (w 0x216c59187fd07da 0x24d6327884a8d5f 0x2d1c43086af0a59 0x2644131824a8d5f))) (q (q (w 0x2cae33786070b5e 0x214a5a3c3ed0991 0x2d464318b4f8c9a 0x212417386050c32) (w 0x4c595853f0d5e 0x24d2357c81d1646 0x186443186071322 0x2c8c357859d0c02)) (q (w 0x24d62878aee8d5f 0x216440e8b2f0a59 0x2c8e2cf838a95df 0xc8a595cafb05ca) (w 0x24d2597c1f306ae 0x253c29a49358a12 0x214c5958b20929f 0x14d456f85da9643)))))) (q (q (q (q (q (w 0x24d42b6845b1657 0x218c2db861910ba 0x23a5a9c5b10c9a 0xaf406780d30352) (w 0x21743ca85bb03be 0x14dc228845b08ba 0x216440e893505be 0x26a408281588f2b)) (q (w 0x1cfc39e879505d6 0x1804302853b166a 0xf5c01780351652 0x13843dd81250992) (w 0x21545908b53099e 0x1c1e7881d10a6 0xf1a082c6af0012 0x41429647098e12))) (q (q (w 0x41642d8aef10c2 0x77c2e581f7167d 0x158c01d85648f2b 0x18643ca81d3163e) (w 0xf3c29f86010c3a 0x207433786af020a 0x49c3dd410590b2 0x2bbe22885368d5f)) (q (w 0x253e3fe8935129d 0x297e2b6845b14bd 0x18140788b4b0259 0x1334262849f09ce) (w 0x253c26782c8963f 0x1664338494f90b2 0x2c8608286150c02 0x26662ed89990aa9)))) (q (q (q (w 0x1ca259fc56d08b6 0x12bc59a87298e7e 0xf7442487fd0236 0x2d4e2db8b26966b) (w 0x180429d8b3f10ba 0x2d562d883dd1652 0x21425abc2491321 0x2c8442a886116aa)) (q (w 0x41442983ed163e 0xfb42624b1f90b6 0x25164a285da9643 0x216c42e856d12ae) (w 0x1d0437d8b0696ab 0x1ba637e86e896b3 0x2d6e2628039098d 0xf5c424812b0999))) (q (q (w 0x218452f8b3f0672 0x139c27288550f76 0x253a52fcb5b099e 0x212459a88610b6e) (w 0x18145a5885510b6 0x180429d8a5f10a2 0x2c7c2db885d0c32 0x253e2d8810510b6)) (q (w 0x253c26782c914b5 0x14ec52f885910aa 0x16dc42e86190c02 0x216c2d88105163e) (w 0x4164298b4f10c6 0x2d524a7cb590a69 0x2d0a52fc85d08b6 0x41642981050a7e))))) (q (q (q (q (w 0x68a58fcb5b1641 0x116c2ef495992b2 0x2cd626785349643 0x2c9a5a1c45b0a6d) (w 0x4141ea8b4b8b7a 0xdc525410590b2 0x2d6618f832116ab 0xc7c19081d516a9)) (q (w 0x416082885296ab 0xf5424a84990591 0x2d7608288591696 0xf742ed8abd0955) (w 0x214452d8abd88b6 0x15b45a583d508fe 0x216442e8b5d10c2 0x216c08284730b62))) (q (q (w 0x6825a5cb5310aa 0x2d2c4294b538236 0x1d0c3c186fe9697 0x1cd43b846ff878e) (w 0x2d761e386110e0e 0x191a5afc56d0aa9 0x2d862c18565043a 0x180a5b1c24b0b5d)) (q (w 0x19a25b2c61705b6 0x16f430983d5092e 0x1c0e38183c696cf 0x2d2c5b4c5d30ce1) (w 0x4145b38b2696d7 0xfaa5b3c85310b2 0x158c5b6c5650076 0x158c4b5856896df)))) (q (q (q (w 0x116c2b585da92d7 0x1c8c3c4876316de 0x12f44288a5b0956 0x41423985b116d6) (w 0x2d9c4b583d710ba 0x21645a5853f0ba6 0x10845b14b6790aa 0xfac100856896c7)) (q (w 0xb6c16f8b63000e 0x14fc5b7857f03be 0x11fc24c86030ba6 0x2d9c2dd85b907aa) (w 0x14fc0828859103a 0xd5419141059696 0x2d8e30986649697 0x8c45b3c4170b55))) (q (q (w 0x2dc631e832096d7 0x59c3dd81111679 0xb243ee84cf09da 0x218c3098b630a46) (w 0x281a5b9c8590c9a 0x184c5a64b758976 0x2dcc424864d10c6 0x21543fe885308b6)) (q (w 0x217442c83d5020a 0x246428084aa969b 0x1cdc3c487170e46 0x21541ee845b0a62) (w 0xb2428484cf10a6 0x2d3c431861316c6 0x21745a6885110b2 0x2c92280c85b020a)))))))) (q (q (q (q (q (q (q (w 0x2c4433e856f0e6a 0x106c23d801f000a 0x246422684ab095e 0x1e243a887170e46) (w 0x14c439e87370e7e 0x164a2b7c45b07ba 0x28142984b118442 0x1c1c1e34a05895e)) (q (w 0x155439a83db164b 0x18040e5853b0d86 0x1824306860f0422 0x1dac4ab86370bc2) (w 0x1cf439f877f0ea2 0x15b459585310b66 0x143c429460d88b6 0x215458f84cf0c1a))) (q (q (w 0x216c42b881b109e 0x217442c83d50846 0x1802307c50110c2 0x18aa5a6c6090a76) (w 0x2d3e3008607060a 0x296c306c50f0c19 0x108c42b881b109e 0xf5442a885b10c2)) (q (w 0x183c42c850110ba 0x13ec48c460f90a6 0x1dec39b87190a62 0x116c3a5874d0f12) (w 0x2b3e12c8ace96e7 0x1d643bc85b50ef6 0x18243c1863114be 0x14ec29e86010e86)))) (q (q (q (w 0x17c442b881b109e 0x217422d885b0ada 0x15b45b985548b6b 0x2a4a3acc85d10b6) (w 0x1ddc29889570a12 0x17ec1c547798e6e 0x16b45bbc6671527 0x107c32a884b0492)) (q (w 0x133409281210026 0x13dc2da875907ae 0x207442a8b1f099e 0x21641ea8423020a) (w 0x183c431850110c2 0xf742da875896f3 0x108c42d8a5b0b6b 0x2154428885310c2))) (q (q (w 0xf54307885316f2 0x25d2307c50110b2 0x137426c875984b2 0x1d8c3bc85db0bc2) (w 0x218c2b68857109e 0x25d64a886308ef3 0x199c28486090a62 0x218c5bcc56d0cd6)) (q (w 0x2dee42e885b08b6 0x4c20f82490b55 0xf5c26481250242 0x1cd43a3853d0aaa) (w 0x13643dd83c70e0e 0x2dec26784e109ba 0x206c42786551096 0x15b42f88857103a))))) (q (q (q (q (w 0x116c3bc87890e96 0x193442d842310ba 0x19bc430885510a6 0x206c427860c8e0f) (w 0x2184211885b10ae 0x108c42d8a5b0b6a 0x1c1c428886110ba 0xf54280860f10aa)) (q (w 0x1406429810510b2 0x1eea2dac5cd0ce1 0x133c27084c70242 0x183e30986668c1b) (w 0x14da383c105164e 0x117404b844b144e 0x207627d844a8e97 0x19ac4314b278a6e))) (q (q (w 0x11d457f4b7b8c9a 0x12ac2b8802508f6 0x1c8c2aa855b0892 0x1cfc3c487510e2e) (w 0x14c4502873d0e6e 0x10ec5bd447b87ba 0xf5408287070b2a 0x140628085cd10b2)) (q (w 0x1c6c3b486b50345 0x1c5e04b844d0e0f 0x214a38dca290a71 0x13bc32245018a02) (w 0x1cf62e685948e47 0x1082253c103094d 0x16a42d3878980fa 0x216c5af885c9453)))) (q (q (q (w 0x2a041a286ae96fb 0x28ec3a646af909a 0x143c33288628e9b 0x206c427847b0a12) (w 0x199c4314a3b90ae 0x14044298b290c9a 0x1c742264501820a 0x2ca61ee89189503)) (q (w 0x169c51083cf0f11 0x14042e981050a7e 0x214c21a8b7a8f13 0x169c42c878907aa) (w 0x14042e981050a7e 0x1e260f085568a03 0x68a5bdc9f30955 0xf5c2264b7f812e))) (q (q (w 0x2e0e19883ae9703 0x2e161908037063d 0x19125c3c07b0841 0x3ac5214b8986aa) (w 0xbbe0e282ee9487 0x822100c1c10401 0x154431342098382 0x18a62a886288c4f)) (q (w 0x92a176c1c505d9 0x704103424b8386 0x18962a88624840f 0x2652175c1c505d5) (w 0x154431549958aa2 0x16462a685908c57 0x164a2c7c54d0b1d 0x15342cb45938a9a)))))) (q (q (q (q (q (w 0x172e2a785ca8b2f 0x2ae24d4c1c51351 0x7045334ab9874e 0x2a8e2a88aa294cf) (w 0x265a584c5511611 0x152430849978382 0xf861de83e08c23 0x8da20ec3bf0839)) (q (w 0x15142bb42378376 0x15e62a285788aef 0x11f216ac1bd05a9 0x6e40f5447d8782) (w 0x14f60df853c83d7 0x267a597c123165d 0x744102499f8ba2 0x19ee2a4867a840b))) (q (q (w 0x1e5257fc3bf15fd 0x134c23d47958016 0x19f633e800488f7 0x1233fc67f0009) (w 0x19e400246778cee 0x19e635d81ca800b 0x72a35dc6bf0395 0x1b0c0e546bf8d82)) (q (w 0x1b0638083c68397 0x1aaa1e3c705078d 0x1dec35146ab8f0e 0x1a5e3b486968d47) (w 0x1a6a352c73f0d49 0x1bf4353469b8dfa 0x1ab637e86ac8d4f 0x1c2a361c7830e85)))) (q (q (q (w 0x1e0c36546fd8f06 0x19de3c286768d97 0x1d12360c7850d81 0x1dd434747018eea) (w 0x163ba80048d1f 0x1c0a35dc7750d75 0x1d8434847038eea 0x1afe3b086be8d23)) (q (w 0x1a521e3c761078d 0x1cd434e46958e6a 0x19f639a867c8d3b 0x19fa382c7351649) (w 0x704009467f8de2 0x7460e880128383 0x4a0e3c1c70025 0x71400941c38386))) (q (q (w 0x73e0e78012838b 0x4a378c82b0025 0x20dc009470b8ff6 0x1cfe41f80128e6b) (w 0x4a3a1c83b0025 0x210c00947458fb6 0x4e3c980128ec3 0x77a005c00b03bd)) (q (w 0x440ef400f801e 0x150c1e1853c8023 0x14f624c8b0883bf 0x29622a1c1bd0cf5) (w 0x153c3ca467b80f2 0x1dd65bd89568ed3 0x26a23bdc1ff05d5 0xd41f647838636))))) (q (q (q (q (w 0x3c00581c48f0b 0x1e4e22085ec8f0f 0x1e5600480f31599 0x1f6e1d686850bbd) (w 0x12b23fdc67d0dbd 0xc4a415c63513e6 0x59c5a948378dd2 0x20fe2e185949077)) (q (w 0x181a421c49715c5 0x19c24f9c6030932 0xe843404ae38b9e 0x2c261eb896a8743) (w 0x120a592ca570bbd 0x3e42414b7b81e6 0x25064a086369717 0x2c3624b8d875e))) (q (q (w 0x6925c7c00f0022 0x8c458a4b9192e2 0x1c1e383844a9727 0x2b525cac09708be) (w 0xfa43624ad5859a 0x20ae08a882a972f 0x2e662ed896f0891 0xee25cdc5bb0bd9)) (q (w 0x2ad25cec197018a 0x16c42d34ab58b62 0x2e860d087fc973f 0x2e8e2d782630b95) (w 0xed25d2c96b10b5 0x132a5d3c289064e 0x4542564ba98216 0x2eb601981c09757)))) (q (q (q (w 0x28a2415c3391055 0x2a6c31a4baf8b6e 0xf5c1ee8ba49763 0x7d402a4ba590b2) (w 0x1a142f04bb382b2 0x3e43ca4bb5875e 0x2ede1a98b0e8f2b 0x169a5dcc0350999)) (q (w 0x114451d4bbb886a 0x14fc2fc885b0b2a 0x41443088590a76 0x14e251dc5cd0a02) (w 0x21645c74bbd9376 0x165421d8a9c971f 0x2efe2e6853f0bf2 0x2e925e0c5090cd5))) (q (q (w 0xf7442d853f0ba6 0x2f0e28084730956 0x174c1248b9712d5 0x41442c8a210a7e) (w 0x216a5cbc5010902 0x2f0c4288b9716f2 0x116c298873713e2 0x2de6082886110ba)) (q (w 0x2a742bf861b171d 0x10d411f85950bd2 0x28a42d385a90866 0x2f0e2e6810510b2) (w 0x17e45df8ac91539 0x14045e08b791786 0x216432a884b020a 0x2b2642f886310a6))))))) (q (q (q (q (q (q (w 0x2b22011c02307c1 0x2b2642988550ca2 0x2de6290852307a9 0x26ec5a14bc58cd6) (w 0x59c5e287dc978f 0x19444294bc990b2 0x111c39885069797 0x248448f81a316fa)) (q (w 0x216c3fe87791792 0x218442e8b9708b6 0x108c239810510c6 0x2164280847f07aa) (w 0x2f345df8bc2979b 0x108c382874703be 0x414280847f07aa 0x215c42c86551096))) (q (q (w 0x137452d8853109e 0x2f2c42f886109b2 0x4145e04bcd90c6 0x11fc2534bcf90be) (w 0x2f3c5e644a78c32 0x218c42a8ac91796 0xbec10889769593 0x2cac31b85e104b2)) (q (w 0x2b6a5e6c9570ada 0x15f42b14adb893a 0xe325e7c3e30b9e 0xafc1dc4bd1860a) (w 0x2f561f1856297a7 0x2f3a5ebc3c91451 0x10042f44bcf8a7e 0x102c2f54bd9880a)))) (q (q (q (w 0x8c2244bdb8bda 0x174c4a340238896 0x17ba5eec56b128f 0x14fc5a74bdf857e) (w 0x2f8e29f85a697c3 0x2c2448c4be58ba6 0x169c51484170792 0x1842584c5d30a7e)) (q (w 0x18025f3c63705f6 0x18c25f4c61908fe 0x13c0ad4be797ce 0x2fb61f1856697d7) (w 0xb6c5f7c61b0c05 0x18c00f867e97e3 0x11f4390844d0892 0x38e25584af01c6))) (q (q (w 0x11f638187330a3d 0x113422480630839 0x1c8622d85388a3f 0x2e82399c5cd135d) (w 0x10bc3ac49af8216 0x1d662b685db0bc2 0x1d5a5d0c3d70995 0x26f429a4bf38d02)) (q (w 0x103c2624bf58756 0x2fde28083e3128e 0x2f725fcc4170895 0x295c25585db07ae) (w 0x2f7639b873b13e2 0x2fee2b484050ac9 0x21745fec5b70cd5 0x26545aa4bff88b6))))) (q (q (q (q (w 0x260454e4b558c56 0x216a4c0c5cd0b6e 0x2da429d847b88f6 0x16dc5e08bff1452) (w 0x206c42788570b9a 0x2f9a600c3c910a6 0x13e423a853112a2 0x19b223ac64d0ca2)) (q (w 0x1dd455e86090b62 0x77c361876f08ea 0xf742b68b730aaa 0x217422d8b6910b6) (w 0x194442f85011802 0x11d6429864d10c6 0x21846008a3b1785 0x19544258a5b10a2))) (q (q (w 0x1934431865110be 0x13ec298476f90a6 0x270439c84490eeb 0x28ee255872713d6) (w 0x28ec5b483dd10b5 0x11cc3b7885d08b6 0x296c428886108ea 0x14fc23d447590a6)) (q (w 0x215c5148bc10a76 0x19bc429881b109e 0x1b145ab8adc88f7 0xb7c1748b8f03ee) (w 0x19bc29f860717f6 0x2d344cc476f8a02 0x216c52f83dd0ada 0x16dc2df885d0ede)))) (q (q (q (w 0xf245ff847b0b62 0x2f5c5e1447b8a02 0x1dbe2db8a9d0bf2 0x16fc07c8bef0021) (w 0xf241e58a290906 0x14fc4a38ba50b0a 0x28ec1eb83dd10b6 0x11cc3b7885d08b6)) (q (w 0x216423a866f08f6 0x212c52d885110c2 0x218c328885f0caa 0x180223ac8530c9a) (w 0x11ee29f8b090cc6 0x216c2b784191651 0x14c439b8a2508f6 0x21642da885d08b6))) (q (q (w 0x214440d884f10ae 0x218c328885f14b6 0x11d428488530c9a 0x2f8c21a8a2888f7) (w 0x16c45ee456f8a7e 0xf7442d85d30ade 0x217422d85311476 0x214423d84730b6a)) (q (w 0x214c328885f14b6 0x11d629684750a12 0x11ee2ed8bbd0ed5 0x132a4ccc3e90995) (w 0x2f642624a5b87ca 0x24541e28be694bf 0xbec340875f0ee6 0x255c31b82590422)))))) (q (q (q (q (q (w 0x1ce452b893f0bc2 0x15b42988b2b0e76 0xbee4e481a08423 0x2af6204840f0e65) (w 0x297e2e685b714be 0x116c40d88570421 0x2f9a56ec85d10b6 0x1c143b28771127e)) (q (w 0x844286850b0eb2 0x106437f4b098ada 0x15b459f8b9903be 0xf5c55586ff88b6) (w 0x133c26c84c51653 0x216c42e845b1612 0x14045fb83ef14be 0x214c40d884f10ae))) (q (q (w 0x1dba59fc85f10c6 0x2b04567476f8b9a 0x19aa567cb7d122a 0x217c3268863020a) (w 0x180a5a6c8530ca2 0x2e3c5b9c61b05be 0x251c51485850b7e 0xf2429f85d307c6)) (q (w 0x14dc27f89ae96fb 0x1db43b589711376 0x2e6633585b10bb6 0x214c32688630996) (w 0x1ec1c94ba5899e 0x9242fc85fd0b5a 0x1bfc36285b10cca 0x13645d283d707ca)))) (q (q (q (w 0x2df442d856d1612 0x217422d8b4d07de 0x215c59f84810ede 0x11d4430881b109e) (w 0x194442f86551096 0x1dbe429864d10c6 0x2cfe3268b9910c5 0x2440ef87890079)) (q (w 0x13ec382844b0e8e 0x247c51286510a1a 0x213c42b80490a6e 0x17f41c5404987de) (w 0x1b141248537126a 0x1d8c3b589bb0092 0x195442585b10bb6 0x1e2622d865110be))) (q (q (w 0x1e2433285f91451 0xf2433784c90902 0x19344318b7d10b6 0x1954425865110be) (w 0x1eec59f8b2910a6 0x2c2426784d909c2 0xfbc5be885b0ada 0x2ff442e845b1592)) (q (w 0x206c42788570ede 0x218c32a884b10c2 0x214c328885f0c9a 0x2efc1ea476f88ea) (w 0x21642808bc308fe 0x17e433347898b6e 0x2b2652f89359452 0x17342db87890792))))) (q (q (q (q (w 0x59c49089ae9613 0x1f7426587fd0ef2 0x8442118523099e 0x41423f885b07aa) (w 0x215c42c8501172e 0x217c43188611036 0xe3a3eec85d0a12 0x2ca612489af82ee)) (q (w 0x1eec240898d0d8a 0x84426784e1098a 0xf2c5be852710b6 0x215c42c87dd0792) (w 0x142442988611036 0x217c4318b0910ba 0x1d740ef8ace8fbb 0x108c37f87050e8e))) (q (q (w 0xf542b684dd09b2 0x2e5c23f885b15ba 0x213c42b88590a02 0x1954425864d10c2) (w 0x217422d865110be 0x1b14240860c8dff 0xf942938add1652 0x1bfc1e483cb16fa)) (q (w 0x217422d87dd07ae 0x195442588611612 0x194442f864d10c6 0x1dbc284847510a6) (w 0x68c22385068c1b 0x108c3bc89210e62 0x21741ea885b08b6 0x2f24239847f0ade)))) (q (q (q (w 0x140408287890dfe 0x1954425886110b2 0x1934431865110be 0x19bc3b7850910a6) (w 0x111e23a860d0ffa 0x1abc283c6f3075d 0x162c5858921109a 0x8fc0af8b8f0342)) (q (w 0x17ec08585ab071a 0x132414484210c36 0x2f6c5148b290cce 0x21842db8bd9157a) (w 0x48436246af8792 0x3fc07d46ff824a 0xf94362899102ea 0x13843dd86ff0992))) (q (q (w 0x217422d8211099e 0x218440d88570d5e 0x216c3fe866f0a12 0x11d4328885f16fa) (w 0x149c32688631652 0x1dbc22383cb0792 0x214c32a884b0c1a 0x1eec4dd804881f7)) (q (w 0x136427087630ed6 0x116c2b682110bb6 0x24d42d885b710ba 0x120425e84bf0d8a) (w 0x149c42d8b2901f6 0x111c1e483cb16fa 0x1dbc284860d0cde 0x1934425885f10c6))))))))) (q (q (q (q (q (q (q (q (w 0x11d442986550ca2 0x126430881b10ae 0x3ee210800d0905 0xe3a108c3dd0955) (w 0x15f42a04447847e 0x16dc2e687331452 0x1836172831e88eb 0x14da024c04910a9)) (q (w 0x1c4437546af8a3a 0x25bc2ef451f8a3e 0x1cc61aa83b48dff 0x8023aec2bf0bd9) (w 0x1dbe2b285630076 0xc94191830105dd 0x1e262c383d48ef3 0x1f7627484e507a9))) (q (q (w 0x2dba40dc58117a9 0xf5242bc5630806 0xeea431c4f109de 0x10ec48d4acf86ce) (w 0x16fc3354add893a 0x2cfe2de83d49613 0x2d36310834f0c85 0xbb25bec6210cd1)) (q (w 0xe2c5cbc38f01ea 0x2e962e985409733 0x2e7a5dec67f0e29 0xb8c1924b9f882e) (w 0x12642af84c8977f 0x49c32386450646 0xd3c3224bc386b6 0x2f5616b838c9793)))) (q (q (q (w 0x2f762c183590c8d 0x16242f582230c8d 0x217a5fbc5b70b9a 0x454424485f9796) (w 0x116c399885c9797 0x12d42804bff88a2 0x14fc2e9840310ae 0x2dc43014c01928e)) (q (w 0x300e22885ec96e3 0xe2a5e4c6171791 0x301e1728c05847e 0x2d8a604cb610edd) (w 0x174c2c081050ade 0x302e56f8536820b 0x1812606c1110341 0x199a607c61705be))) (q (q (w 0x21643ee8c118b7a 0x217c5a880490c26 0x14ec4b1855490b3 0x3e425586030e4e) (w 0x11cc24a848307ba 0x103c082850110b6 0x214430984cf0ad6 0x1eec1728bca820b)) (q (w 0x11cc280860509e2 0x28ec42584f9140a 0x216c1ee84cf0caa 0x21540828c0117fe) (w 0x217c5a880490c26 0x416429885910a2 0xf1423b8bbd0839 0x38c2558063003e))))) (q (q (q (q (w 0x28944f88919089a 0x116c2988a050e6e 0x16c460585da80c7 0x19042b588550c1e) (w 0x41442a845b0c26 0x4160248b5110be 0x199a1e2c5c50ccd 0x140630984778b6e)) (q (w 0x21740248b5110be 0x14243344105820a 0x217c5a88613020a 0x2e2c30140498092) (w 0xb945ac41058c02 0x14fc2e9881a8f77 0x216611385929097 0x92a42dc5b907a9))) (q (q (w 0x187c164485f84c6 0x16fc3334a3b8796 0x16ec15b85ec9717 0x2eae26a8baa977b) (w 0x2f2e323835b1811 0x14d25ffcadf0bbd 0xf2c293495192a2 0xa5c14e86809803)) (q (w 0x302e0af81a29813 0xeda609c11b0349 0xd541db4c15835a 0x306621a8ac4982f) (w 0xedc1dc82b3136d 0x120409484c69837 0x11fc30a8600983b 0x19e40728672983f)))) (q (q (q (w 0x2af456d83d49843 0x24dc3a04abd8b6e 0x309615a85ec9847 0x1812613c2e90725) (w 0x15ec5e542e185c2 0x1dc25e5c66f0a7e 0x134c29c4c298e0a 0x25d64ba85389857)) (q (w 0x191a616c5c30cd5 0xf52617c58306d2 0x2b7c2f04c31887a 0x30d6232852b1867) (w 0xe3261bc4790959 0x11e459d4c399322 0x188432244798226 0x30f60888b049877))) (q (q (w 0x18a261fc61b0cd1 0x14aa620c643093e 0x14e2621c46517fe 0x15ac2f04c459866) (w 0x25ae29f896a988f 0x702624ca090c65 0x8da625c03701e6 0xe3a626c6790d96)) (q (w 0x14744a74c4f8486 0x31461a2887a929f 0xe4a629c7410a6d 0x2e042654c55848a) (w 0x1e40e14b81944a 0x316629f85ae98af 0xa0a424ca991091 0x2fd262dc0a9048e)))))) (q (q (q (q (q (w 0x9d25fac4e1068a 0x13644ea49319262 0x5a40b6867e98bb 0xa2c147867898bf) (w 0x5ac0b7867c98c3 0xa2c14781ca98c7 0x44007882098cb 0xd0c3404c6790e6)) (q (w 0x319e0058c6698d3 0x31ae24f84950c01 0xe3a636c0ab0509 0x14fc6354c6f848a) (w 0x28e60898a3898e3 0x2dea639c1f10ac9 0xb7c1c54495892a 0x16a421b842096f7))) (q (q (w 0x289c2254c758b5e 0x2f9e6148be698ef 0xeea614c87318cd 0xeda633c2b906c6) (w 0xacc1dc4c7986ba 0x31f6174838c98f7 0x2e3263fc1750329 0x66a5c6c2930ada)) (q (w 0xa2640c19701d2 0xa606a822d0826 0x2e8a641c221040d 0x180a5d1cbe30a7e) (w 0xa025f1c2df0c2e 0x3d41c54c8583e2 0x59c0d14c87871e 0xb5432786109913)))) (q (q (q (w 0x1dc617b86df0ee2 0x192c44382e511c9 0x2b042ab4c8b8c9e 0x323e18282ec991b) (w 0x132a648c5b10bbd 0x156a649c4c51896 0xa94526474f8e9e 0x1a2413a4c9583a6)) (q (w 0x9da64cc231192f 0x10cc23646d98db2 0x278e4f183ae9937 0xbaa64ec0f10389) (w 0x327e3038601060a 0x1334263840307d9 0x328e49f86329943 0x72a652c25114ed))) (q (q (w 0x7ec19142998532 0x70c0e08286994f 0x278e19889e29953 0x158c2b482210401) (w 0x32b649588e29957 0x15a2657c3e31955 0x79c13b4cb187d2 0x16bc42f85a69967)) (q (w 0x32d6017815a90bf 0x156a65bc5930c85 0xf8c1ea4cb987ae 0x87417783209977) (w 0x1de63bc8a4b03aa 0x199c65ec4410a4d 0x105c5634cbf8cd2 0x330652888f8958f))))) (q (q (q (q (w 0xed25c1c2931705 0x10142654cc3856a 0x173442f4cc5881e 0x2e862678ba0998f) (w 0xe342cd853d0ccd 0xd42b44cc9871e 0x79c4704ccb8066 0x2c4e2288b12999b)) (q (w 0x292a42dca5510b5 0x1b1c0f54ccf8abe 0x184c58e46c78cee 0x30443ee810499a3) (w 0x183a608cc6b0c26 0x1e1a608cc110a9e 0x1904180854d1716 0x3e4608864515d2))) (q (q (w 0x304630986030c02 0x10de2d484370b5d 0x1e3a669c4b30209 0x6ca66ac099014e) (w 0x34c045810509da 0x24466a8c6b019e 0x226c32688aa99af 0x23a432688ce99b3)) (q (w 0x1d8c2f0845b19b7 0x336414982751296 0x337e1ee844c99bb 0x89c66b856b19b9) (w 0x103c1ea8593045a 0x178266bc54d18d6 0x117c2f04ce188b6 0x335e66b804899c7)))) (q (q (q (w 0x242c672c64d11ad 0x9141da8cd719cf 0x89c31f8c110462 0x103c2c981d505d6) (w 0x18fe301860101f2 0x336c23dc45b08f5 0x226a66bc5b119ce 0x33344374ce98c9a)) (q (w 0x116c63b8538999b 0x2446738cdb18ef 0x105c20f81c5007a 0x12dc25a8cd70b5a) (w 0x15ac2678c11020a 0x3e42c9822d1622 0x31ac20783d50c06 0x290266bc54d0c02))) (q (q (w 0x12b2675c1110526 0x18fc66b44ad8236 0x335e05388068c7f 0x339a371c6e30091) (w 0x1b9c4dd8cdb0e42 0x1e1a371c4cf0dc6 0x33b6180844706ca 0x21b4677c64d10f9)) (q (w 0x2354326890499e3 0x175467886e319e7 0xc9c08284b30ce2 0xb34608863f0c86) (w 0x18fe63586030c02 0x223c40981650fe1 0x18046698b6899eb 0x334c3004cf798d6))))))) (q (q (q (q (q (q (w 0x33ac3e64cf998d6 0x228c04888ff1022 0x33c4676803d0dc6 0x13b4166832714ce) (w 0x229419886e299d7 0x337443b88ff0f9e 0x89c01e83b50122 0x33ac321856b1622)) (q (w 0xe2411f8787008a 0xb346088be316ae 0x19c42ea860301f2 0x180425a84b709da) (w 0x16b411883d108e2 0x414235843d0866 0x18fc2048cf918d6 0x75465b44b599ee))) (q (q (w 0x122371c2eb1352 0x19c42ea86e3096a 0x33dc31f840919f2 0x12d6301860101f2) (w 0x31ac25a8cd30b69 0x16ec2d444b58c02 0x2e1c1c7463f8b9a 0x8fc21b85af0dc7)) (q (w 0x26a457483010f0e 0x153430180f90c8a 0x2e1e30084b50c82 0x338265bc11b1609) (w 0x334e452889d122e 0x295c6698ab91481 0x2022669c1a50d6a 0x334a66ec8190c9a)))) (q (q (q (w 0x1cc1b380cf19aa 0x42c19381cf025a 0x2d044374cd38092 0x1ad452b8b0510ee) (w 0xc40678cd50346 0x42c193804919a6 0xe3c1668cdd02be 0x304413589a90b62)) (q (w 0x102c20985d50ad6 0x18fc2e982c9198a 0xc043c389a9047e 0x180407c8ae90c8a) (w 0x12d4320854d0c06 0x16b2662cb870cde 0x1b8e11f82670dc6 0x9a42d680710841))) (q (q (w 0xb241e486e3198a 0x8fc31f8b870ba6 0x191418087871352 0x180c30080f915d2) (w 0x1b8e25a86410a9a 0x3352662c45b0895 0x412669c091019e 0x174c16483cb0dc6)) (q (w 0x1e1c11f863f170e 0x19044d483010a9a 0x3e425a864515d2 0x200a25ac6030c02) (w 0x1bfc48c46e3814e 0x16bc2d484170b62 0x17d42aa46ff88b6 0xf744f8891f0956))))) (q (q (q (q (w 0x175412382868beb 0x3c005873e970f 0x16c45e04ce191ea 0xa9c15087869783) (w 0x3c005882499d7 0x175c1034ced9116 0xa0213fc28304fe 0x3c00581c30382)) (q (w 0x33e6407800e99ef 0x1c2a67dc80f0015 0x2eb267cccfb19f2 0x2eb6141828100e6) (w 0x33b25c0cb810e6d 0x321c5d64ced8022 0x33de0088cf699f7 0x8e467dccfb071d))) (q (q (w 0x33fe24b848499fb 0x33e6407801119f1 0x340633384a10c4d 0x444144d038cd6) (w 0x341e13385a89a0b 0x2284005800f1a09 0x17441528bac9a0b 0x180c4f989949a13)) (q (w 0x34362e882809a17 0x18d2687c45d0a6d 0xc641b64d1192a2 0xfaa689c21d0602) (w 0x14fc2b44d1597f6 0x228c1ee88989a2f 0x346e29f85649a33 0xa0268ec61305d9)))) (q (q (q (w 0x2c2268fc223043a 0x155a680c5bf1a02 0x289c29c4d21923e 0x349624b84829a47) (w 0x3252558cab10c4d 0x349e2e28c958ba2 0x8ec694c5bf0b51 0xe2a696c5d51a57)) (q (w 0x2ac43124d2f8602 0x143c28887f68c4b 0x1fd427087b29563 0x236c27087c69a63) (w 0x34d623289529a67 0x34de44385110fc1 0x328269cc5b70bd5 0x2bfc2254d3b8902))) (q (q (w 0x34f622e853895ff 0x159a69fc5d518e9 0x147446e4d418ba6 0x30da6a1cab10fd2) (w 0x10fc0474c378e4a 0x34ba21fc0cb01a6 0x91469f4d45848a 0x25e62ea89789a7f)) (q (w 0x144a502c4d51409 0xd941dd45139a86 0x35166a283b69a8f 0x4b26a4c4e11885) (w 0x31b25adc4c716b6 0x8c42d54c6d83de 0x352e3fe809904ea 0x353601880370509)))))) (q (q (q (q (q (w 0xc7c64e8d4f8cde 0x10ec2934d518646 0x26ac6a9c4a116f2 0x20026aac2630cd6) (w 0x18fa6abc64f047e 0x103c5884d598476 0x102588c6430c8a 0x11c200dc3fd0036)) (q (w 0x11b2237c46f0792 0x1e41c64471879e 0x35761828b151ab7 0x19bc13182670501) (w 0x35862b685dc9abf 0xaf467c4d638526 0x17ec2a04d65856e 0x35a602781549acf))) (q (q (w 0x27f625589fd0891 0x35ae40a86511011 0x11341fe801d0081 0x7622e80b90a72) (w 0x19aa1fec5cf1559 0x17aa556c6671aa6 0x17b26a9c57b0b9e 0x2fe46a54d6d8b9a)) (q (w 0x1d0439b8689144a 0x178c3fe8cd50a6e 0x202c2288289054a 0x2f6a2f1c4690f1e) (w 0x14242f18bf98b9a 0x112a2f1c5c50cd6 0x19544044b6796ce 0x2ab26b7c8011a97)))) (q (q (q (w 0x178e2e2880f0bc6 0x16dc6b8c6210ccd 0x2fdc56e87329ae7 0xed26bac589101e) (w 0x35d45fe4d7786ca 0x35e625d83229aeb 0x35ce6b98d7519f1 0x24da6bac46907a9)) (q (w 0x143c4044d7b8512 0x103c20189469afb 0xbac0068cc69aff 0x15fc2b281f503e2) (w 0x2e8c1318b5719f2 0x14fc2e98be50b5e 0x36061158322998f 0x202c23284d31661))) (q (q (w 0x10cc21c80cf0f1e 0x15fc11388130842 0xbc67c880716de 0x8fc1f483e71996) (w 0x174c6b782df1322 0x105c40b83d70a7e 0x242414b3180fa 0x12043854d8387d6)) (q (w 0x2f5c6c14d8587d2 0x2cc430389f31b0a 0x14fc2e985a100fa 0x361e4e282769663) (w 0x202c40182930dfd 0x86c0f887fd076a 0x16fc4098cf9043a 0x181c5a783050b6e))))) (q (q (q (q (w 0xf8c5fd80fb0c02 0x16a41eb880f0796 0x14fc2e98b31086e 0x1bfe326881881f7) (w 0x108400383eb17d2 0x10dc07d83d51012 0x14fc2e9880f1662 0x180430e8cc681f7)) (q (w 0xf3c4f9847f17d2 0x342c1904b318a7e 0x7542cb876f05b6 0x7d46c08564998f) (w 0x18ac67c860305d6 0x16f45a784c1198e 0xfac59883d50b72 0x1c00682470492))) (q (q (w 0x16bc5f28263101e 0x331e29f85d301f6 0x36145988b3f169d 0x2f9429f880f07d2) (w 0x16f45a74b3181f6 0x360629f83d51b06 0x179416f82850495 0x2f941318ba30ed2)) (q (w 0xf3c2e98ccb0b5e 0x2f9a2f2c53f13e6 0x1ddc2ed845908aa 0x12ac39389f114ae) (w 0x126c0ac87b509ae 0x165c300822b08e6 0x195c2db86191026 0x36042438c710bca)))) (q (q (q (w 0x15ac2af802f0072 0x2cc44038b6f07d6 0x2034402880f198e 0xf5c29f85d30be2) (w 0x3ec5f285b1102e 0x335414480ce87d7 0x202a22ac27904e6 0x1e3c66a844d08ba)) (q (w 0x193c40c4459819e 0xb6c301861b0bcb 0x116410d8cf90ede 0x200422a86d70e3a) (w 0x91c124806f0ffa 0x2f9413183d700ee 0x100407d85af0462 0x2fec0f08407080a))) (q (q (w 0x1be29f85d307d6 0x5643da84d71055 0x181c2398c4b01da 0x7c43ff885f05d2) (w 0x186c67c821d03ea 0x174c2d78be504c6 0x1ffa22ac6090a7e 0x1ed426b882b0642)) (q (w 0x3e462580ed02b2 0x11545a7899508e6 0x1bc38581050c12 0xf9c2038bfb100e) (w 0xfac1e5840307c6 0x174c407881701f6 0x14fc608406f8a7e 0x1be0378cdd01db)))))))) (q (q (q (q (q (q (q (w 0x3ee2dc857d07a9 0x3ec2cb83c91745 0x27cc30b83e78c36 0x32ac67c82db0c06) (w 0x1f4123824117ca 0x15a4110880f000e 0x1bc4a3853f0ba6 0x3e40fe870a87d7)) (q (w 0x2f8c30086030496 0x7f412544078c2e 0x180c07c82df0e16 0x18741f344558c02) (w 0x168467c840708aa 0x15a4110880f04c6 0x1bc4a3853f0ba6 0x186c66e43e787d6))) (q (q (w 0x15a41f581d908aa 0x101e29f85d300de 0x33e222ac77b0e15 0x15a411084071aae) (w 0x1bc4a3853f0ba6 0x241738caa88b3 0x165a22ac56908aa 0x206430983e717ae)) (q (w 0x8ec22a860308b2 0x101c67c823f07d6 0x14fc2e985690442 0x17b21f5c06f128e) (w 0x116440c83eb0bc6 0xf9c2038cf904be 0x14fc2e985690442 0x35ba1f3c06f128e)))) (q (q (q (w 0x33e430d860305be 0x251c2b482210b7e 0x14fc1f385a900de 0xf52037ccdd0ba6) (w 0x179440043e78b02 0x134c323881687d7 0xd543234407899e 0x134c26b87c888ab)) (q (w 0x1f4c26a88e688b3 0x13843e245a188b2 0x13843da45e3917e 0x1da61a883ba8bcb) (w 0xc142fe80f905dd 0x16842f188ca8ef7 0x13142028b1e8b43 0x217e4b185569057))) (q (q (w 0xed24cac5d50ce1 0x1d41404b318542 0xc7c07882ee96df 0x4940ad4bd78646) (w 0x91c4ce4be7808e 0x2dbe5b78284933b 0x1b4638c4450119 0x331e0ca819b0cd6)) (q (w 0x117413a8b6b0895 0x2dae3fe878f19aa 0x360615d82b519f1 0x20446c1c06f1029) (w 0x190c24f885a9b0b 0x884142485b8c8e 0x175c3384d89844e 0x36361b383b69b17))))) (q (q (q (q (w 0x177a6c7c2451629 0x116c43b4aab9556 0x364e038808e9b23 0x27426cac10102b9) (w 0xd846ca49d18732 0xf3c27a4d9790c6 0x12dc24a4d998792 0x33fe07b8cfe892b)) (q (w 0x178a50dc5d51435 0x83c00d445988b2 0x178e0d58d8c8037 0x1dc23c3c0110f0d) (w 0x175c64247718be6 0x349e0ed8d26990b 0x129a69cc5cd1a71 0x76468044a789ce))) (q (q (w 0x3ee2a780fa9b1b 0x2d3a4cec5d51339 0xf4c51d4b4f948e 0x2f2e5e58ae29477) (w 0x365a588ca511621 0x13945e14d9783ba 0x2bc00380b09787 0x2c629084a6815f)) (q (w 0x3252253c5d31745 0x6b45ce4ba383b6 0x15be2e9856e973b 0x25aa23ac3c908e9) (w 0x222c676496b8ba6 0x27cc3158602992b 0x2ee60188bb899db 0x21da51ec5d71479)))) (q (q (q (w 0x14fc5b64d9b8b6e 0x11743d84b6d928e 0x367e22e878c9b3b 0x1e3a6d0c34b0769) (w 0xd2c67b4da388ba 0x1d240ef4da586a2 0x36a621984209b4f 0xf446d5c54f1451)) (q (w 0x2e3a6d7c54b1b5b 0x292a5c7c3510696 0x17aa6d8c2ef0012 0x29326d9c54d0a9e) (w 0x36d62e881fb03da 0x7026dbc1fb1621 0x36dc1914db9801e 0x36ee3a6844c9b6f))) (q (q (w 0x165e2b28bfb0b2d 0x24426dec45b1015 0x92a6dfc9050ada 0x1f62d485a700fa) (w 0x1e8a2bbcbf30aed 0x10dc2e54bf388be 0x15b44864dc18b52 0x446544dc39202)) (q (w 0x371619f8d349953 0x2c00780110ec1 0x34542b44dc791f2 0x37261228cfa9a2b) (w 0x5e24a8c9510c6d 0x3bc0964dcb81de 0x373e20980569b9b 0xe325d1c5bb1745)))))) (q (q (q (q (q (w 0x16dc6814dd181de 0x375609383209ba7 0x19aa685c2e51a15 0x18941e24dd78b8a) (w 0x98c1c54dd98b8a 0x1eec10d860c9bb7 0x152c2ea8da49bbb 0x3c00881c69b4b)) (q (w 0x1e1a6efc54b0016 0x440e04de185ae 0x1afe35f86ee9bc7 0xd94377c2a70769) (w 0xe3c03d81789bcb 0x15b43194de7990e 0x9142ea8cfa9bd3 0x37b62328bfe9bd7))) (q (q (w 0x37be0b181610cfd 0x5e26f8c5410b51 0x28f42a04df39422 0x16ac5d285ac947b) (w 0xacc15c8de0974b 0x37de172838a9beb 0xc826fcc0ef0725 0x37ee172860d006e)) (q (w 0xdc0f98de10641 0x37fe18386029bfb 0x2b12700c5351015 0x2b1626384cd0806) (w 0x380e11f8df71b19 0x2e92702c40309ed 0x10243234e079bce 0xb5c3144e098816)))) (q (q (q (w 0xb8c1c54e0b85ca 0x383e2ea85ae9c1b 0x3702708c5b11749 0xa543c74e139a0e) (w 0x385e09483209c2b 0x378270cc1fb063d 0x386e190832303ea 0x115270ec64b1029)) (q (w 0x4ac1914c419882 0x38e1ee80e29c3f 0x19d259acb350c8d 0x135e19c84d7022a) (w 0x19d61a783591bbd 0x1ee2710c36b0c89 0x2c3e5800f0022 0x7b419147cb8f96))) (q (q (w 0x8e46434e2386ae 0x4400581c29c4b 0xd446ef8cec9c4f 0x170c2364e2986aa) (w 0x34e2715c5eb0bde 0x17b2716c2bb0b12 0x24a413b4e2f955a 0x38ce0b287e89c63)) (q (w 0x1dba71ac1a3131e 0x70c5484e378af6 0x377c008800f0016 0x38b423b85510c42) (w 0x38b62e683b5056a 0x70c71cc5cd1521 0x184c3214e3b9bbe 0x38fe23383d49c7b))))) (q (q (q (q (w 0x38ea719c1711c65 0x38ee716835f06ca 0xd7c71d89dd0015 0x38ee2db8e2d06ca) (w 0x16dc71d89dd001d 0x38ee716835f06ca 0x16dc71d89dd0021 0x2776716836506be)) (q (w 0x1f1271dc63b1a71 0x199a720c11b0222 0x277415a8e2d1c76 0x144441949dd8b6e) (w 0x440058745106a 0x2c41a4e3b801e 0x232721c00f0022 0x39160cd819500da))) (q (q (w 0x39043de811310d5 0x9d44c5898e9c83 0x392600780129c8f 0x9d2721c8df1c85) (w 0x446704a139426 0x392e0f38a4899c3 0x22344008111012a 0x112a726c7bf0f32)) (q (w 0x240a4e2c275138a 0x256a727c87b03ce 0x394e5a18e51814e 0xc5272ac0a7089d) (w 0x1846524e578236 0x358a72cc27704e6 0x2b523b3c2930ece 0x18cc4c985570c12)))) (q (q (q (w 0x2b5649f89c71582 0x202a694c23f1a51 0x8c41394e5b814e 0x397e05381a29cbb) (w 0x9da730c2930759 0x37f41914e63814e 0x399e22285ca9ccb 0x70a734c355063d)) (q (w 0x2392735c121024a 0x702736c8e90c36 0xc8401b8d5d1ba2 0x39be1828307063e) (w 0x692738c0a71491 0x19347364e73814e 0x2392736c8cf0ca2 0x290273ac8e90c96))) (q (q (w 0x190273bc291012a 0x229273cc5510a9a 0xb0a48bcabb122e 0x341754abb8446) (w 0x33411282c29cf7 0xab41dc4e7d81a2 0xe2c18c82809cff 0x3a0e17286049d03)) (q (w 0x2a961988aa51705 0x224a5c1c0f1098d 0x1d72742c655048a 0x357a3aec5cd0b6e) (w 0xd141d54d5f83f6 0xe861ce83a09d0f 0x18463088c090ee5 0x1b723b9c061046d))))))) (q (q (q (q (q (q (w 0x1c22604c2a30552 0x9da28ac5190a2a 0x312a3b9c2730ee6 0x1b443068ced1aba) (w 0x342c58e82e515f6 0x2d2626e8b488da3 0x312e0ff81230645 0xe32744c29310a1)) (q (w 0xcb43404e8b85ba 0x26e2746c28d066e 0x2fec1ea4e8f82ea 0x3a4e50083ae9d23) (w 0x256629b815f12b1 0x2e7e5a08b9f1989 0x1f9a74ac16d0ce5 0xa9436e4e9782ca))) (q (q (w 0x22436e4e998556 0x3a7614f8ce29d37 0x3a7e30389f30905 0x1b72750c21b040d) (w 0x17443384ea386c6 0x3a9e1ae8b0e9d4b 0x3aa649087371685 0x1912755c1e10501)) (q (w 0x19ca756c61706be 0xc0450e4eaf8232 0x3ace2bf8d389d63 0x17143358bdb16f1) (w 0x177c5e085369d6b 0x1bdc37c8a571376 0x29e63048a789d6f 0x22f275cc465117d)))) (q (q (q (w 0x2fea75dc8830caa 0x13643844ebd8a7e 0x3b065bf879e9d7f 0x149a761c50917f9) (w 0xcc6414ec5892e 0x3b2649081a29d8f 0x3b2e49083830341 0x231a766c6531191)) (q (w 0x3b344414ecf8b6e 0x3b4624f86689d9b 0x1902769c6130cd1 0x161c52a8bdb0cc6) (w 0x3b5e0b28b7e9dab 0x254a76cc22b1a71 0x2f6c7174edb88b6 0x1d044b88b7e9c5f))) (q (q (w 0x14b44ca4edd8a6e 0x3b8622d82fa9dbf 0x15e2771c4671451 0xfd62ab855b07ea) (w 0x17b452a844107a9 0x3b9618781a48af3 0x19e40ef82130aad 0x28433f86730e92)) (q (w 0x79c13982790136 0x3a560b48e949dcf 0x155a757c1171d5d 0x3bae3a38ee983be) (w 0x14c2776ceaf034d 0xd7c1db4eef89ba 0x3b9c14582729de3 0x264c16782d10702))))) (q (q (q (q (w 0x1bcc4a586e1123e 0xb3e0f383ab0ca6 0x9da773c5c307a9 0x29c4284ef38512) (w 0x28404d867c9deb 0x16c43b18b409def 0x3e41754ef9923e 0x3bf62db8d6c9df7)) (q (w 0x174c29f86191d21 0x3bfe72088069d23 0x9d22bcc49d0af1 0x14fc68a4f019316) (w 0x1b0439684e29a2b 0x97c13385aa8e5b 0x17bc2e387889e07 0x119c6ba45c78bda))) (q (q (w 0xaf415b86dc8f13 0x2dbc6a68c9c9aeb 0x32760fd8ca7063e 0x343e37c89bb1a1d) (w 0x3542782c3070ccd 0x2f6c5564d5196de 0x3c2608f89b89e0f 0x282c71e840f10b1)) (q (w 0x3b4c2078b7890b3 0x1912785ca0b1c7a 0x2d343108593081e 0xff623483fc969b) (w 0x17ba748c5bd1d21 0x2f122bec57d08d2 0x8ac2f543fd87fa 0x3c36053898e978b)))) (q (q (q (w 0x6940f0810b0645 0x216e42d85ea9e1f 0xd542bd82af16b1 0x3c4e19983aa9e23) (w 0x236278ac8ab10fa 0x1fec16a4f178c96 0x3c6601681588ff7 0x66278dc4a90a59)) (q (w 0xa445474c7198e2 0x3c76326886c951f 0x9c24adc95b0a71 0xe3c191823103c2) (w 0x68c0d2815f0216 0x26ba138c68912e2 0x193446d49af8486 0xc92790c9111e3f))) (q (q (w 0x44005800f0382 0x9840cc4f239bc2 0x1435481729e4b 0x5ce0538a40800b) (w 0x9e2354c2490385 0x3c9e0d2898b9316 0x68a794c263071d 0x192c16a49239246)) (q (w 0xef41e084b09e57 0x9bc14280489e5b 0x3cbe144809103c2 0x1fee0de80e50ff5) (w 0xa6e197829b075d 0x27de08d89f716a5 0xe92792cf25071d 0x13e457a43a58d7e)))))) (q (q (q (q (q (w 0x2bd629f84368d7f 0x16ba798c5c10b55 0x193478b4f338bf6 0x3cd626781589e2f) (w 0x216a79bc3dd1509 0x1340ac4f398b12 0x17f42ff84b49e77 0x134422b8b0c9e7b)) (q (w 0x19413c43d987b2 0x243c32888dc89a3 0x3d0611f8f309e7f 0xc840bb81231069) (w 0x14d27a1ca53071a 0xaec79c4f4589a6 0x117422d87aa9e73 0xed412f838e9e8f))) (q (q (w 0x3d2e6ae800e9e93 0xb9479fcf171e7d 0x3d3e0b38af89e9b 0x29d27a8cc8b11d1) (w 0x61c1c6446388c6 0x3d567808c129ea7 0x190c24e840f09e9 0x16341ea4f578c8a)) (q (w 0x8e415182829eb3 0x3d7604583d49eb7 0x7127afc0a70ffd 0x39047394f618156) (w 0x25a462887bc9ec7 0x25a455f87c098a3 0x2afe418800492d3 0x12a472081150f69)))) (q (q (q (w 0x18fe11f863e9ecb 0x39ca7b3c64b0fa1 0x7b41424f698226 0x3c7134f6b8552) (w 0x2df476982ec9c4f 0x19127b6c175030e 0x2327b7c62106c2 0x3407f81990b7a)) (q (w 0x3b4c33582ed04c6 0x290c0788158811b 0x2ba4505861f05da 0x1e1c7b7804d06d2) (w 0x2bda7b8ce791ede 0x56241dc83b0a22 0x377a57bc04d06d2 0x3c0bc4f7395d2))) (q (q (w 0x2ca439f4f758022 0x30b41ea473f8ca2 0x191c30f858716f2 0x3abc3754f778c8a) (w 0x19dc34f4f798136 0xc9c5304f7b823a 0x3df614886fb04e2 0x1eaa7bfc5b71211)) (q (w 0xd347914f818b6e 0x39bc3334f8386ae 0x3e0e7c183209cdf 0x34427a7c5111e9d) (w 0x23927c2c6090a12 0x390a7c3c2e50ca2 0x19ac1318357069a 0x3e1c7a9838b1e86))))) (q (q (q (q (w 0x3e1e15e8efc9e87 0x5bc26c84dd08c5 0x26ec0d185350a6e 0x1be408c81171242) (w 0x2545478e770de6 0x236046838c88c7 0x2e5e0ec8263172d 0x19bc2c482bd0bd5)) (q (w 0x338647a8ce09f13 0x19bc6ef8e270b51 0x284e50985369f17 0x19ac1c785090462) (w 0xa4404c8a7c9f1b 0x187c78385c69f1f 0x3ca41c783c504be 0x2c9435a4f078cde))) (q (q (w 0xa4c7c9c45b1f23 0x116c75b89869f2b 0xa4c5904f978526 0x3e64138876c9f33) (w 0xc7a7cdc0a70526 0x2c0078f9d8382 0xb947948d029f3f 0x3e864ef838d0f0e)) (q (w 0xf441e9852713d1 0x18a42fe8c049f47 0x15401784c90932 0x74c0ec81590826) (w 0x14b427686451362 0x143c22e819e8c53 0x273c41a870b0026 0x18a4085812513a6)))) (q (q (q (w 0x5dc0ba81850a5a 0x57c1bb81b519aa 0x3e6456f8b42833f 0x2d0c56f8b408c53) (w 0x116c6198b4293a7 0x379c79982ec95bf 0x30ce337838b190e 0x19140ec81a9047e)) (q (w 0x1240cf852d09da 0x242c28788d6833f 0x26ec3b185370bc2 0x245c13a86d71296) (w 0x1e82799c0491e8e 0x111a7d2c7b10a1e 0xa4c56f419f833e 0x290a7d4cce71f4f))) (q (q (w 0x3aa46444fab894a 0x226c37187e3114a 0x17b2754cfa91006 0x68c4014fa99aea) (w 0x1d0437d8971075e 0x33547a389170a6e 0x121c2e34fad8092 0x115c22983a10e12)) (q (w 0x1e443d287b108a2 0x14dc144828f0f3a 0x1cdc1d78a610756 0x121e0ed866f0de6) (w 0x1e3c22e89bf14c1 0x121e24389210346 0x1e6c0d1845d1391 0x57c7d684871006)))))))))) (q (q (q (q (q (w 0x284a243c04919aa 0x171e0248f47122e 0x2f6c2f6843b08d9 0x97c13081990b8e) (w 0x121c794838f0462 0x121e0248cd50cde 0xf1a3cecd7d1031 0x29843978425113e)) (q (w 0x270437984e30896 0x24841de83f30916 0x68c38b8b1b0d6a 0x57c7924a1388ba) (w 0x3e943ce8a131afb 0x335431684870a12 0x3c6c0998cdb0092 0x6d40cf8147064e))) (q (q (w 0x231c7948fa8828f 0x14dc5a1815f08a2 0x1be449089bb0346 0x14740538b070de6) (w 0x226446688070fce 0x3372243c1d90cde 0xe8c4854a13814e 0x1cc0bc4f258fe2)) (q (w 0x9a46438fa9819e 0x114479285ed04c6 0x261c1d785370512 0x19bc37987370756) (w 0x24840d18cdc9f5b 0x284c66c815f1f5a 0x3c941448c029f5b 0xeac4c383af0a6e)))) (q (q (q (w 0x300e33786f30e6e 0x3ebe3f8816711ad 0x26f65a189bd130d 0x3e40e2823d00fd) (w 0x105c1eb84c9007a 0x30c060844b089a 0x354c2f6820308a2 0x3ca40e9866f056e)) (q (w 0x204c7d781a280ff 0x248451289bd00fe 0xe347948a131806 0x30602484871f5a) (w 0x1cdc03f8b431149 0x322435a89211382 0x200c44d86e30fc6 0x144c7d6838d0182))) (q (q (w 0x2c1a03fc049090e 0x1fac52280a71246 0x1fc474880b113a 0x50c0a781470352) (w 0x3c6c0cf832702a2 0x19343d0407f8092 0x3674061c45d0183 0x51e49087370a6e)) (q (w 0x53e39b80c30a6d 0x19c013864d157d 0x30c225844d077e 0x211c06f814f144a) (w 0x15ac7d38ce70b12 0x1240a381a50346 0x51c0d1815f17a2 0x335466e817b06ee))))) (q (w 0x1a4439740278092 0x1cdc271820b003a 0xfcc3c386971382 0xe2c35a89210916) (w 0x57c0d18b1b0e2e 0x4cc58a838f08ba 0x1d8522 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1825580289944514897476308764278790),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(13,1188999232510689289),(14,1502016256986925023283674427842556109788224237253060337678),(17,100957333674372041076719688),(19,2810232856964645405935978782623131371829952577),(20,70427603630808318149271692),(36,1425454),(40,954875282531164297),(49,18943791092408440063662364318220435490),(55,16309346334),(59,130857051480203),(62,8781713152855103619244),(63,41875732739395452122928624438472876185),(70,344407132007951687922305849740929377968272),(87,11678122127),(88,9335146994218279608473),(96,9664700432),(97,79173226602577),(113,465561775529117575924051373723523234676770),(118,139104933011687),(125,1085497817962438868),(130,1099011914909532372),(185,2398328957552807895062),(224,91819019944070),(225,94018043199622),(226,98416089710726),(227,124804368777350),(229,14905419600110310195234),(230,92918531571846),(231,95117554827398),(232,99515601338502),(239,23757471843),(245,10847144912192706764806),(256,819750800968704134),(257,1035927981531660455),(258,69520355895311878990446726),(259,1035927981128999046),(260,1035927981531652230),(264,1540287703315832914),(283,1342104577746755594),(293,837765199746654346),(312,1072112598092432306224916324366),(319,55012618834602977764950150),(332,1000289707586574404255930925073),(333,1441187618577784849),(355,1080969475564880016),(356,75264635363109006095352008),(359,1349335297462962874005488458740744222794858527),(362,11289920815357093109778),(368,1099011913835520147),(373,837769598330101906),(374,1089971177462849682),(375,1089973376486105234),(381,3579082725447916797974),(420,2434136757675242939008448914014232),(439,1116998273120780440),(441,1116994424628682904),(464,123617277192009961460531234),(466,2515266397298923014271456770277404),(482,139104597450925),(483,14794739153262386675778),(492,53332153016342),(496,12027736550504451858438),(499,9187528014429429596364),(501,16912957470),(506,891425031574052344718489354278),(510,76473450484245344258597009),(515,8560117965864955469854),(526,1486237360156401674),(539,130857051988138),(543,435806883542358030672054009992),(547,12550774938),(554,1121523865061171383),(556,117657945710681),(561,11053721301619726183210795354256794792228999651345),(567,16107839632),(568,117112015749264),(570,1139543762806636745),(571,16980541681),(572,34759975017706601956188174),(573,508966138500882520),(574,2515266406971510306941989988876316),(586,14564352151),(595,9298253519815964197066),(598,12617969311018801094687),(602,1121530463943147702),(616,11142045110595588571147),(619,4464580488031405129753),(640,139104933011697),(643,226503757856816),(649,16912711773),(650,123315045737123898500644930),(655,6774572422831445352316657853841474),(660,16913244316),(661,1585329197751664657),(670,136355885244595),(672,16242229475),(673,4316799350066922192914),(695,133606502359261),(699,2434149150677748454006948261855266),(700,72846562308902719162286256),(702,8892402627246401388689),(711,1117024664621465800),(712,1117024664621465768),(713,1080992019110232232),(714,614091106047893552814687387848),(715,74962256325246109491724454),(720,136353804386393),(730,1974494),(739,594269253716439543481719144462),(741,1135039063399170220),(753,136902150955161),(754,684613670324084766),(762,15237528576022754820183),(773,13872496542212319518776),(774,1094477526137757862),(775,139104933011692),(776,20605407258874308076646580062158987298),(786,1117027414004564148),(787,1117027414004367540),(788,4169450602750603173935),(789,1135043461982617780),(791,124523824041332732282282032),(799,132506319282349),(825,14351864145614343323654),(826,1121521114201645228),(827,14499438098204019736582),(828,14315123789751604543522),(829,130857722667147),(830,14942159955973048975366),(831,15089733908562725388294),(832,15089887040847405711394),(833,1896113853172211750),(834,3023169),(835,3514655),(836,3547439),(837,15237852804405841354766),(839,3252489),(842,3318029),(843,3481873),(844,3514641),(845,3547409),(846,3318037),(849,3449113),(850,3514649),(851,3547417),(852,102815814008966),(853,3416349),(854,3547421),(855,1585335794821365789),(859,1121530462063755417),(860,13023811191989384503318),(861,14647165183078376472610),(862,1004405532986228875),(863,28110883009826141495312406),(864,14499591248083033849922),(865,3187043),(866,783706608773414958),(867,2068969203979630533421375311396870),(869,3186987),(872,9298276039463032807607),(874,3481903),(876,34155991687194967395319822),(877,3186995),(878,963869287847886934),(880,3383607),(881,105557411618831),(884,3547447),(885,14315123807345938333762),(886,3416379),(887,106115221545129),(888,80273610948675),(893,3547457),(894,3187015),(895,16912179230),(896,3252579),(897,14647165200672710262850),(898,14942313105852063088706),(899,360328654200455182),(900,15052993570294320398402),(901,80273610948638),(904,3187019),(907,360326455177199633),(909,436897547735842830),(910,3514703),(912,193521630584920),(913,1121530461929537689),(914,188572754477144),(916,3514711),(918,2434136767347830231678982132613144),(920,136902151168176),(921,139104396050640),(922,1035908187906162790),(926,74962293209726508034818248),(927,8929066391127203037275),(929,1080944184179867760),(930,702641815480746012),(933,436899746356125713),(934,2941263),(935,1400676115538296870),(940,500916249596007452038377671161135122415682),(942,1139543210836107409),(944,1116972981198831736),(947,36574175493948579860906031),(948,869295345208991904),(951,71939646596776408078729384),(952,1819518576525467666),(953,91284893901607603404111910),(954,12986944727089064575051),(956,599232499111764944048062873734),(957,134704335896755),(961,837771247530205330),(962,126457260597391),(963,1026919683100868776),(964,1085492868750647441),(969,8892402621749313249456),(970,1035943925054292115),(974,138544975421470),(988,684627416971264024),(989,73450729886136926427529384),(997,810742502202212376),(1005,4169450593402942357552),(1006,1121521666105204940),(1021,282270278373146871828672757766),(1037,9187550532427432255689),(1038,1504253408939999246),(1040,819735405792378934),(1042,837749804301860922),(1044,864771402066083904),(1045,8597218688323234226386),(1047,9334921798841869369497),(1049,80273610948698),(1050,80273610948704),(1051,1950089428668399638),(1053,29319808829440772280672285),(1055,5132063720829920483788770644697288),(1057,133605831188693),(1059,1135006073687965820),(1060,71937986169105902001897518),(1061,1121529913381937353),(1067,8781695141208057913558),(1068,76473745663680668939780273),(1069,75264524673638464094666928),(1071,1914087023150120998),(1073,1121521666105114777),(1161,783705507583754289),(1162,1639378441399271468),(1163,8855301942176215605295),(1164,1504264404458881094),(1165,1026940026280878284),(1166,11142049619144025038865),(1167,3383655),(1168,3383583),(1170,176473696845846),(1171,2548015),(1172,2941231),(1173,1117019159009239136),(1174,1117019161626460249),(1175,69518842983037269615321177),(1176,1445681871819456526),(1177,1117024659184681049),(1178,9335147006864207274188),(1179,238048629948464),(1180,2941215),(1181,157784281120816),(1182,12550815771),(1183,3449209),(1184,1445722007819452472),(1185,4464634540573453647920),(1186,1697919189174255696),(1187,133606233923782),(1188,1026940026482163865),(1189,3383599),(1190,3088671),(1191,4612122915974116999197),(1192,4464580493531446706232),(1193,36574175471427284195803161),(1194,4464634536726706651192),(1195,13872496542763753201752),(1196,5718927562596719779854),(1197,3579064711049407283214),(1198,3088719),(1199,1896081971361808440),(1200,1080943081916342302),(1201,3481959),(1202,824256599686439062),(1203,100617260703894),(1204,1116998270905163831),(1205,74962367014717751138255046),(1206,1026940026280878283),(1207,3023183),(1208,3547423),(1209,238046348001294),(1210,4464634540575601393744),(1211,307042076661049923723839471650),(1212,102816082608270),(1213,11142297321521979711530),(1214,12550619179),(1215,91284451760714186305560590),(1216,9335147008512400974026),(1217,3023151),(1218,12550750235),(1219,1441214007528063023),(1220,1080949679992873053),(1221,1292558934397468686),(1222,68916963040788673358667911),(1223,1288079525166702606),(1224,1094477525801844870),(1225,11437526296992653131814),(1226,1818799),(1227,7933005284633293947047),(1228,8523395679932774531207),(1229,72846562326922064265871494),(1230,129754184671371),(1231,132502896615563),(1232,166578092195854),(1233,2250768515211653799950),(1234,1364693503376089102),(1235,1288059732078305294),(1236,837771247731761298),(1237,139104596893867),(1238,725165861937872960),(1239,102816082534539),(1240,1121523864993988761),(1241,1139547611231568050),(1242,2398346971950243561486),(1243,7121285487298574753916),(1244,963850593868234838),(1245,3514721),(1246,4169401060404111015983),(1247,176478126571600),(1248,3481935),(1249,1085473625417785504),(1250,2951812344557387202574),(1251,3449143),(1252,157786428899408),(1253,138550948094010),(1254,16912957498),(1255,707150362641645626),(1256,29319845686888028321480733),(1257,508966138500882524),(1258,2028448957264014187371642338213922),(1259,1139531664957218976),(1260,3579082729848245289008),(1261,1445681871819423758),(1262,139104932995265),(1263,2072805),(1264,170978420654128),(1265,2398324453952576495638),(1266,1292563332980850710),(1267,1292563883072208918),(1268,16980418780),(1269,3449175),(1270,2810143),(1271,3247018808625449877526),(1272,3383639),(1273,133605831123122),(1274,3023135),(1275,3209985700644520189978),(1276,1035929630799093894),(1277,1891538234929102862),(1278,3247018815225808371782),(1279,106114617548960),(1280,9150548936445525671993),(1281,1117010367546597430),(1282,29319845718421472788291606),(1283,9187573042176412975271),(1284,1116998272918749241),(1285,1139547611231617208),(1286,869297544769192109),(1287,102816283844747),(1288,12550815883),(1289,16911818767),(1290,1589797059895279630),(1291,824241204979908742),(1292,1071959527463968934),(1293,129755929600175),(1294,132504104665263),(1295,1139547611231699122),(1296,133606502359210),(1297,2398346971951317434382),(1298,3383631),(1299,2892111),(1300,130857723248844),(1301,436899746759098382),(1302,9298280537558256320614),(1303,1139547611231748312),(1304,2744607),(1305,157785287868430),(1306,2941271),(1307,132504104575136),(1308,3247018808625449869326),(1309,9335174029561080512725),(1310,8929246549407895470222),(1311,13208413754460270542886),(1312,2398328957551734079502),(1313,116560246309013),(1314,85768349671451),(1315,16309330130),(1316,1771099121151404851214),(1317,1035923583082487942),(1318,614091106047893552814687125672),(1319,102816619602090),(1320,16711983288),(1321,842274297670213779),(1322,1085498366644265136),(1323,3481969),(1324,1071986465096032395),(1325,8191327264457543041159),(1326,1135039063399211180),(1327,9335137990867450216649),(1328,1441187618644942865),(1329,6494024117452704669832),(1330,7084382987553988771984),(1331,1035929631336022183),(1332,1035927975893524519),(1333,12550750259),(1334,12549775403),(1335,102816753819802),(1336,16926990841658739207225358),(1337,1400645325454360590),(1338,2028448957264014187361744988487686),(1339,2028404384168011861222355525255174),(1340,1693488165703065656),(1341,13872496542762679066649),(1342,2398346971951317467150),(1343,132504104665257),(1344,235850613440526),(1345,11142297321521912561678),(1346,13208332681418425950255),(1347,16979501165),(1348,130857051578507),(1349,130857051201579),(1350,8892402629995381784720),(1351,11806461178466844139537),(1352,1139543212849643690),(1353,1103515514603790506),(1354,8781546492180361756807),(1355,134705007132828),(1356,1071959527463968910),(1357,16980344949),(1358,139104597450972),(1359,864757652734271518),(1360,1360165705768886314),(1361,1117027414004408500),(1362,34154552728568326877552662),(1363,2398346976349900914710),(1364,139102986346675),(1365,13577943169909817737264),(1366,1139540463399346376),(1367,34156139261147557071765518),(1368,1134992874514653275),(1369,1612416766616289350),(1370,1657454966879428688),(1371,71939646493174924548374592),(1372,1080959577744744497),(1373,8855301948225745174700),(1374,1139543212178481356),(1375,222849156487340519047714390022),(1376,3449191),(1377,999917328870465671),(1378,68916963067816319242567830),(1379,130853293105227),(1380,5132051341429527657004321352548553),(1381,69519986937908557633470598),(1382,8486326530506415587462),(1383,1121502421899804825),(1384,9150454355355659141272),(1385,1049464071731683532),(1386,8539496118570289373311757392994342),(1387,1094477526070509718),(1388,1094477526070542490),(1389,139104060383445),(1390,125359158403281),(1391,508963939007823920),(1392,133603213631642),(1393,16175128798),(1394,1585320401323089945),(1395,1121530462063894697),(1396,136905573990569),(1397,999917328870744214),(1398,6715398548333900587023),(1399,193528073035868),(1400,16107044923),(1401,8154384215269987958920),(1402,1094505566838562986),(1403,75263602025642968384438417),(1404,3579082729845963309078),(1405,1094498968359362743),(1406,828762948898046099),(1407,55497297290311080404730786395747106822),(1408,134156727935186),(1409,170976138674190),(1410,2066283061724846407694),(1411,1441220604597829661),(1412,16980345005),(1413,8892402629997260972201),(1414,3579064714900986707990),(1415,106115221397657),(1416,9187577558973266985127),(1417,1085498363892015185),(1418,134702725243050),(1419,157786428866640),(1420,3579064711049407315982),(1421,436897544447148049),(1422,1099011914909311159),(1423,8486502191785355919560),(1424,1657386792527863856),(1425,130307363135666),(1426,1914091971287842864),(1427,12988012083499487592462),(1428,12550643851),(1429,34156139369260889183813712),(1430,12550619275),(1431,100616656593031),(1432,106115221545133),(1433,2066283061724846440470),(1434,12987629351754437238876),(1435,1094477526070411403),(1436,3247018808627060531226),(1437,3247018815222519611406),(1438,3579064711049407315990),(1439,1139541013155184840),(1440,1657386792527921249),(1441,193521630584924),(1442,8892402627248079167657),(1443,69521204589670402100478086),(1444,193522167455817),(1445,1121502422369616022),(1446,626472924366146514227314466984),(1447,9298276039463033012434),(1448,16912859182),(1449,1288077325875011610),(1450,623996742240588306150480822446),(1451,1094477525802115206),(1452,8486331036855090659496),(1453,67103352950441142543122578),(1454,2515308503280075497729613917339700),(1455,13208413754460270772294),(1456,9187550532427432263849),(1457,1139547611231781084),(1458,1121529913046130869),(1459,12323497027703075897358),(1460,1892574),(1461,6775072595343180205263154313560094),(1462,8966189604093008986312),(1463,1071953480082833547),(1464,75264598406563314047271062),(1465,1139544311555645621),(1466,616567590035877197583085789335),(1467,9335147005764091469994),(1468,1139536064882999453),(1469,133603213615274),(1470,139104932823221),(1471,157232243359761),(1472,106695894908255478787735566),(1473,8191327264458147258515),(1474,101167352135815),(1475,96218408665227),(1476,1121530462130938039),(1477,16980541613),(1478,36574175471422335386845231),(1479,7121276478999942758446),(1480,238046347968526),(1481,134702725242923),(1482,508947441903681553),(1483,8929291587603662266541),(1484,1089973926376145066),(1485,1085498366040080557),(1486,8117508750867732578449),(1487,911224823001645758592762781710),(1488,999917324843294791),(1489,1117025214175502509),(1490,133056746307754),(1491,12952477745),(1492,999917878962077719),(1493,12618009843415447429145),(1494,8781442908838840983698),(1495,1139543212849643724),(1496,13873091075089707499576),(1497,314456800247770870948035793811314557714566),(1498,4169432579004432842800),(1499,106115154288793),(1500,999917328870269063),(1501,1071986468854669517),(1502,1085498366040055953),(1503,842273746773524627),(1504,16979435613),(1505,9187518998433074962585),(1506,8892402629994106716329),(1507,235852828254300),(1508,1121529912375042229),(1509,75264598474125007253782681),(1510,34349391983192909070833691958862412966622522867746),(1511,1094507216106086601),(1512,134702725243034),(1513,132504104468625),(1514,102816619602074),(1515,8929061902373466046630),(1516,1085498367919333575),(1517,1085498367919333552),(1518,1121523315305275561),(1519,8892402627796627103889),(1520,76171477315283916290687186),(1521,1121529913046163637),(1522,133606502359242),(1523,65289927187896921448718471),(1524,1139544311555875029),(1525,65289410679057909309161617),(1526,8781695141207319584934),(1527,1139544311555596466),(1528,1139544311555612853),(1529,79172421288017),(1530,4464548965583463874585),(1531,1139547611097399465),(1532,132506990485680),(1533,1071983720075436198),(1534,16980517084),(1535,1589832798117167152),(1536,121509726724252),(1538,12550815917),(1539,133603213631661),(1540,7896017208799139078230),(1541,157240564899854),(1542,1288059732078313497),(1543,1121529911972421813),(1544,139104933011682),(1545,1288077325875011598),(1546,106115221397649),(1547,136902151168160),(1548,1026942225639629000),(1549,7121285473553404272764),(1550,8966117537701804040339),(1551,1121529913046393045),(1552,16616688715106468934918845048620662790),(1553,194068164837424),(1554,8892402629995650359469),(1555,1094477525197996179),(1556,819754099772031030),(1557,1585333595798167632),(1558,139104395952333),(1559,1121523315305160857),(1560,1067478470241165512),(1561,74054934541526109368172700),(1562,4169432588351825117201),(1563,34760196396652087829258262),(1564,1094477524124123270),(1565,1139547609419415733),(1566,2066283061724846432270),(1567,139104530170037),(1568,623997044361371742119478616244),(1569,4169450602750334599185),(1570,4169432588351825379376),(1571,1657452763560935472),(1572,931005870027791519697861410912),(1573,1040432681274515591),(1574,247605539200120032794440384522),(1575,102816082509963),(1576,1116992773347090489),(1577,237501021913168),(1578,102816284008602),(1579,94018647244934),(1580,1094505566838538410),(1581,1071953480082661515),(1582,164713282907295635618136637487778894250018),(1583,123615100291544634567647238),(1584,117269494144196338226946082),(1585,122407096840658888262115334),(1586,122105197422654854925770786),(1587,869287647553724561),(1588,1012671525831125987457279295522),(1589,133605831155925),(1590,8781442908838773792903),(1591,12550791322),(1592,586850075887736166076705276042),(1593,8781695141208057569449),(1594,130857051701386),(1595,508960090112999438),(1596,106115020095641),(1597,106114483224721),(1598,133603213394067),(1599,8117409653533988520083),(1600,990879889489027212),(1601,1049465169229701254),(1602,1040428282691272873),(1603,12550750355),(1604,1288079523287638030),(1605,100617327452256),(1606,1896072624640639014),(1607,1103514961828012178),(1608,1657454962584191024),(1609,8191327264457341853834),(1610,837768498281513018),(1611,1950085030084952078),(1612,1950152650117210126),(1613,114912589840528),(1614,8781690611767021273263),(1615,8966135548799832473746),(1616,8486502191235264069766),(1617,1896081971361939512),(1618,16616688737389691836617105506075492358),(1619,1040432681274695830),(1620,4827778040735130712100415426609286),(1621,71939609680754869359984774),(1622,1117024664419115104),(1623,589329282504820461436558229638),(1624,8781690634858912858247),(1625,11142297321521979711502),(1626,65289336892081614470955143),(1627,3209985700644520189966),(1628,1612398074918617126),(1629,8523422700980582056135),(1630,130306960687260),(1631,139104597213340),(1632,15369437304),(1633,132504104665261),(1634,1504264404458881038),(1635,76472675432724834878128272),(1636,9335169525410422022298),(1637,1071983720074961031),(1638,1035927976296177703),(1639,8597079050343285055622),(1640,9335174031210079281335),(1641,7674638245172531814415),(1642,9664061455),(1643,117653515919375),(1644,16913006656),(1645,2064480),(1646,2064414),(1647,1504258906229702670),(1648,1089970077414260850),(1649,1657386792259026961),(1650,16107151472),(1651,16913399920),(1652,12885925952),(1653,68915892971992665942253714),(1654,9298276039463032750258),(1655,138550679658550),(1656,16912924726),(1657,16913317990),(1658,1080966175620202523),(1659,71939498793112749145948328),(1660,98967590600734),(1661,1071959527463968938),(1662,1071959527463968941),(1663,133055739748507),(1664,1139547061408399533),(1665,1139547061408858292),(1666,864790096045736000),(1667,1071980968007803050),(1668,8892118868581959295122),(1669,76171477315281164759933111),(1670,1085464278964977830),(1671,176478126571537),(1672,4464634536726975152184),(1673,1116998273120755879),(1674,8966189603542111928454),(1675,1094505566838505638),(1676,1035945574924869696),(1677,1094505566905884838),(1678,76473745672655979001831570),(1679,1071958427885191337),(1680,1860043827621675046),(1681,184174707933264),(1682,121510397894802),(1683,9335169526511208620205),(1684,1139541562776576173),(1685,1139541562776477869),(1686,139103388950701),(1687,102816753819818),(1688,9150287705671201398812),(1689,1116976276981891161),(1690,36574175471427282584936465),(1691,837755298839748666),(1692,139104396050608),(1693,73450730043779953600913542),(1694,193520556769297),(1695,124257364729994),(1696,127558852591782),(1697,138548934877277),(1698,869297544567840928),(1699,1121502421899878560),(1700,36574175493945280184918033),(1701,483358),(1702,1071953480082710663),(1703,1004399485672153223),(1704,71939314343690258917744806),(1705,1121528814205984944),(1706,9335079436924461883563),(1707,95119232442398),(1708,132506319184045),(1709,102816283975819),(1710,134702725243019),(1711,8744797145060078903469),(1712,13577348635934797389872),(1713,111225640025577860217970735),(1714,1085466478122246174),(1715,134705611301043),(1716,65289410570967669760229521),(1717,1982494),(1718,132506990543024),(1719,1523742),(1720,139104932954293),(1721,1139547611097038878),(1722,8892294512816187121750),(1723,136902151110825),(1724,8228225256203448934566),(1725,238056146214968),(1726,8117409660680814100507),(1727,133606166700233),(1728,1085473625149415454),(1729,15503081502),(1730,7651246110),(1731,1508732266602610702),(1732,1071984816164249742),(1733,15503966383),(1734,139104865894573),(1735,134702725243055),(1736,1080963972637270070),(1737,918845935957803149),(1738,65288783476248604570755208),(1739,75263159357832243644145800),(1740,119311374590104),(1741,1139541010067357750),(1742,1134986279256858705),(1743,702640713217220636),(1744,106115154485424),(1745,79171347423262),(1746,68613661539609205741576364),(1747,27381350499),(1748,14027415690),(1749,130857253486796),(1750,15973785826),(1751,1949925),(1752,599232499111751435999570624679),(1753,132507124932784),(1754,614091105974070521880817033383),(1755,75264635363083714307678358),(1756,68915413320611904489668742),(1757,197367706468366),(1758,7583965214),(1759,9298276032309361516649),(1760,9298240007917234651306),(1761,9150675058121249792105),(1762,36574175471427282383609873),(1763,1116991675178483832),(1764,130854434504879),(1765,85772310077578),(1766,819740354534367366),(1767,1049431082355728518),(1768,102816283811987),(1769,1139547061408899252),(1770,968375087236792473),(1771,139104395952301),(1772,9335169527061702672557),(1773,130304678707373),(1774,73450729886136926427553966),(1775,124806650757288),(1776,8412557571359201657000),(1777,68915413320611904489603206),(1778,136902151102633),(1779,111612980969628),(1780,13872496542763753201720),(1781,12550799535),(1782,13023910282176974159889),(1783,123615100178952994481725446),(1784,1090001967546941610),(1785,842270997323407506),(1786,68915893003520062491336849),(1787,133603213631658),(1788,842270998262898835),(1789,1094477526137757831),(1790,68915671629080378624761991),(1791,1094498966681591986),(1792,193520221224990),(1793,1139547057717436589),(1794,1117012018828206232),(1795,1090000864746487964),(1796,136903225057464),(1797,9298262511619103187123),(1798,102816619511955),(1799,124258371362986),(1800,133054464344173),(1801,9298240007917234692266),(1802,648580472037040158),(1803,968375087236792467),(1804,1040432681274720431),(1805,69823878640316744065187990),(1806,16241369118),(1807,968375087236694151),(1808,616567892008974100318041473176),(1809,824254950418882710),(1810,102816082665619),(1811,1026919682631098536),(1812,623995229164649726271867469996),(1813,76473450493253091390259344),(1814,1139547611097211064),(1815,9335137999664952672432),(1816,1616818657659502606),(1817,85765866643483),(1818,1288115259294605326),(1819,616566986126441793164238241960),(1820,139104396001450),(1821,8412526040113757782109),(1822,1139547611231748280),(1823,8892357580805304287377),(1824,963870386016215063),(1825,98967590600800),(1826,66498447125093785481150608),(1827,27505239328232134907518990),(1828,564555065922452710034360025104),(1829,31131869213123432016953358),(1830,569508638730345755353794609199),(1831,9150620988537844391975),(1832,194066956673046),(1833,4169401060402902851606),(1834,1504242962169978911),(1835,11437373169657520111647),(1836,3367548648892260790728930442054176270729756678),(1837,6442835983),(1838,1360181098931675174),(1839,157233317142554),(1840,1441214007528095791),(1841,1360113478899384351),(1842,68915671629080378624622727),(1843,1135039063398908045),(1844,1121502422369714342),(1845,968367938397724810),(1846,16443154528),(1847,1139540460647669941),(1848,216198623187427350),(1849,157233317142550),(1850,16913416288),(1851,2398328957001978265617),(1852,16711983320),(1853,837769598330101899),(1854,4868293345967603203088656224075916),(1855,106114617442449),(1856,71937986182620551457398954),(1857,1099011913835569335),(1858,1116988926331912283),(1859,1441218405574606873),(1860,7895990152011029422129),(1861,102816485163155),(1862,8295805143538884275084386078416930),(1863,64684431138816591129526358),(1864,76473598089726430063394982),(1865,792356586439530737681744535600),(1866,117570471193471488694116358),(1867,7895909072372517560347),(1868,8892294512816187367510),(1869,64684172933940255078326358),(1870,1657386792259166225),(1871,1094498968627724434),(1872,1035927981732978822),(1873,64684652625860011387723862),(1874,16175055023),(1875,106115020071065),(1876,623994322433260879327093555247),(1877,1071953480082866215),(1878,1121529912375124149),(1879,117570471175457090184601610),(1880,1085473625216540847),(1881,1139543212379472041),(1882,76473450493250890756366493),(1883,11843949168156174057520),(1884,963832448436281361),(1885,14362820694),(1886,1094505566838530214),(1887,1010195645752699359689353789506),(1888,10552501459652729626650),(1889,16980516957),(1890,121510196510876),(1891,1049465169229701263),(1892,227051231723534),(1893,1860019085119840278),(1894,133055269781590),(1895,1139541012214841430),(1896,139102986641621),(1897,139104933011676),(1898,76473745654672369569570992),(1899,1288061931101593617),(1900,1139543209292464297),(1901,4464621029226963206169),(1902,3579082725447916797969),(1903,1753263),(1904,4169401060401829068822),(1905,8892402629996858450065),(1906,10551794345579810906126),(1907,9335137999114659856584),(1908,13209463093723271061542),(1909,14906581562903059292198),(1910,7890565457472276351061643988418570),(1911,12987052816778924785737),(1912,136902151151776),(1913,1360184397399375886),(1914,963865983540518927),(1915,122406174417886809864421391),(1916,1616922565938053217),(1917,950361788171845811),(1918,139104395854000),(1919,963870386016665623),(1920,1292559484488859662),(1921,130855441146029),(1922,139104060121269),(1923,626472924403031016616223940762),(1924,64684283546847403920375894),(1925,9335174031210213474461),(1926,1288079525166833695),(1927,10552366373101231136782),(1928,616566985941803192001534238888),(1929,1441218405574606903),(1930,96723363592974675926261820),(1931,1982589),(1932,65288783413194361027068039),(1933,1826903),(1934,12214837302),(1935,16644022392),(1936,16913465464),(1937,68915671624575129729958038),(1938,9298239962829606625341),(1939,1734183115005848895502),(1940,130304678666394),(1941,11289970354952994185234),(1942,188022327369750),(1943,130845172359183),(1944,1071969424813433002),(1945,5111761489373937386382037669462030),(1946,6789090952341407989849),(1947,13208332681419566800943),(1948,75264524673636262722601129),(1949,65288783422201560281809041),(1950,1121529912039489715),(1951,2064626),(1952,1071969424813547693),(1953,626454183912702899852508135515),(1954,1585333595798208599),(1955,131951059804241),(1956,869297544769151130),(1957,9039931519648602062987),(1958,138551015956659),(1959,3579078226246335963158),(1960,138550747488352),(1961,995398333932773533),(1962,26296165934664916056399886),(1963,9187577548526832779416),(1964,9187528012779088347305),(1965,8781492448434943303822),(1966,8412670170694258139277),(1967,100059182391311),(1968,6604722588596890099850),(1969,10552501480547879870495),(1970,819738700904062999),(1971,133051108532248),(1972,1288077325338140697),(1973,8781474434036165386382),(1974,626472922410575466881732550811),(1975,1139547609419391129),(1976,5132066189152146416907261819691153),(1977,9187577551825501847724),(1978,8412526040113757782171),(1979,76473745654666871675748509),(1980,136126905203972540194504757103782497804303),(1981,1744450650320982378149293051691014),(1982,1072112598055007392770637832206),(1983,1139547061072363632),(1984,1139541007517220880),(1985,68915671624574030218207382),(1986,9039899958162292932664),(1987,1139543210835910801),(1988,9187564045974891733137),(1989,8707890146113576337576),(1990,5132033993945379417800170963066894),(1991,292766964282376209),(1992,1292595222710714416),(1993,1292595222710853680),(1994,10588940064447313485871),(1995,9334561461385602465839),(1996,13577312604388260847663),(1997,3793266213129845087191332402094111),(1998,6789226075723257692294),(1999,564556275254154755074738684050),(2000,76473708517959602950963354),(2001,16980418716),(2002,1134986277444886544),(2003,4169432588352093691951),(2004,515036254834863527255426039944),(2005,134702188167317),(2007,1080949679992332315)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570227,get4 s2570227 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570227 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x389c0d1815f17a1 0x3ccc36b85890d0e 0xa4400e823104ea 0x18b40138fa50f3a) (w 0x13b43228e7919aa 0x336402489b10ad6 0x9e713838a803b 0xd841b481478f0e)) (q (w 0x14b42768e79003a 0x9da00ec07f1e36 0x1a244b88a611dca 0x336a0a7c2910df6) (w 0x2d1a00ec1b5003a 0x5e4004812101ee 0x67e3c3838c82a3 0x15ec7a5815117a2))) (q (q (w 0x15ac75485890b0e 0x13b473c89b10c8a 0x67e7ba819e82a3 0x39e40a8836106d2) (w 0x546296851309da 0x336a243c64b1191 0x1fc00e81a902a2 0xccc231401d8092)) (q (w 0xe3c4b88c0a80ff 0x171c29b82310e82 0x53c06041519e8e 0x3c7406185370e82) (w 0x21f403f87b08183 0x23ec422891111ba 0x335466e80c11176 0x68c0348abe80ff)))) (q (q (q (w 0x464490844b1f1e 0x1bcc38f8661022e 0xccc547814f1cee 0x143c46d886d115e) (w 0x1c7c40e40c188ba 0x21f4231c14f0187 0x1e7422e80c111ba 0x335466c807f1f4a)) (q (w 0x1fe0da817b19b6 0x58c08c845314e9 0x68c0d2853702c2 0x136426e89211376) (w 0x253c58386f30df2 0x20c445787e90666 0x29c32688db11a2 0x114c62e40c19e3a))) (q (q (w 0xa2c14781618736 0x3c545a485370a6a 0x24843798737075e 0x21f43fb83331912) (w 0x23ec422891111ba 0x337405380c11176 0x336c060c51319b2 0xddc00e807f0352)) (q (w 0x53c629401d8092 0x3e04307407f88ba 0x1fc3d086510f5a 0x8341d245c78bb2) (w 0x9dc348c2f904a2 0x1a2453083ad04ea 0xa4429b87410df6 0x21c440f879708ba))))) (q (q (q (q (w 0x1242e38150903b 0x248e12883a48b8f 0xa6c1d682750652 0x1d0437d868914c2) (w 0x1e3c22e82910a6e 0x20742e387f9101a 0x12466a865706ee 0x3c1c5fb8d048537)) (q (w 0x1d044b881a302be 0x1e6c0a8845d0a6e 0x335473c829b1006 0x194446845c78092) (w 0x138c39783c711e6 0xefc212848b07e6 0x1d04225844d0a72 0xf1e22e814f0e3e))) (q (q (w 0x26c2046c08d071d 0x389c2de83691eb2 0x2347b68ddb0716 0x1424334866b0c3e) (w 0x39e40da817b0b8e 0x7429684ed1ede 0x1ccc53c8666811b 0x1e0429b84511f02)) (q (w 0x38aa271c5d90e82 0x3ad43c3857f17da 0x264c0f081e70f52 0xe941c682f105ea) (w 0xa24145828f02be 0x1ba41d783ab0346 0xccc27186fb12e2 0x1fc3c887a50f5e)))) (q (q (q (w 0x195c1bb866f103a 0x112a271c9df02f6 0x25c451281a30a0a 0x117429b87410e6e) (w 0x544271889b0f36 0x343c54744e38092 0x200c3ff88170f1e 0x1242968cd509c6)) (q (w 0x11f6468847c89c7 0x109424583f309f6 0x112c2268539077e 0x11740a7871f0e82) (w 0x3e5c7c045c78cae 0x19ac2e387af0666 0x3e646cd45c78a12 0x248a30fc5b10eda))) (q (q (w 0xeb413a8343067a 0x1cbe37d868914c2 0x1e5c43d82910c3e 0x195c2e38871103e) (w 0x68a2e3c5090cd6 0x1e46061897109fe 0x171c44d879b08ba 0x117437d80c28b8f)) (q (w 0x205c404878f151e 0x138c2e388030ffe 0xddc0da8cd502f6 0x23600e808d0092) (w 0x138e328850111c9 0xda42e3c23f1c4d 0x191c3078ba50f4b 0x177c2b584170b62)))))) (q (q (q (q (q (w 0x238c5f98e9d0896 0x53c38f876d09c6 0x1e8c148809911be 0x1242768f6f119e) (w 0x22fc405886f113a 0x138e00e8f1b011a 0x2a3c345c68b0de5 0xa4440584e311ce)) (q (w 0x227443787a30132 0x3962046c049011a 0x45c08c830f0d12 0x116c29b8e530e82) (w 0x68c2d88f9089c7 0x138c284817d0cd6 0x3adc194832f075a 0xa4c22d80a71f2e))) (q (q (w 0x8fc6198666903b 0x3a457b49238b7e 0xe340bc8e270242 0x3dbc7b88a110716) (w 0x119c29340e989da 0x248c074494f8bda 0x3a62768f6f1f46 0x2bde46b8651120d)) (q (w 0x226c5e8c651114d 0x6a4074852c97db 0x1a2e34583ae9807 0x37bc619c4531d7d) (w 0x68c5a485370a6a 0x1bcc37c89211376 0x2d0c217841c98a7 0x1c22217cf99198a)))) (q (q (q (w 0x14d228bc51b0a2e 0x1fd2619c5371866 0x22e447b8841103a 0x18ba40ecf970666) (w 0x1f7c43d8c891242 0x116c149881d10da 0x58429a481d814e 0xa3c1d58b490a6e)) (q (w 0x1a2c37987370516 0x68c28883331242 0x235c41c88ef1212 0x1fc443b88b51f5e) (w 0x12844a74161814e 0x19bc1e285c51bae 0x199c2338a96929f 0x31762db8efd0cd6))) (q (q (w 0xccc3458d0f8512 0x12405387f51b37 0x253e15b894e9c57 0xaf413a8b931b8d) (w 0x3dfc62e86670512 0x236c64486b50daa 0x322272cc94f014e 0x15144688633129a)) (q (w 0x249c4c945498a92 0x6ec0dc892784f2 0x38ac6cd8e58929b 0x30a26cdc049014e) (w 0x199c15e8e2b8c36 0x194443c85b718ba 0x5844a78d9b10da 0x359240ec049103a))))) (q (q (q (q (w 0x16dc62e86670c36 0x35964048651102a 0xeac384839b0d01 0x3e5c6b288129b37) (w 0x20743ff88170666 0x186c682481d8092 0x16dc62e8667057a 0x1cdc5a188a5129e)) (q (w 0x32243288921114e 0x200c371889b0a22 0x2076024881d0fc6 0x295c6628ac71f31) (w 0x1bcc37b8231144a 0x19bc14983ad14fa 0x1364375494f814e 0x3abc29b853508a6))) (q (q (w 0x1f643f4816f09fe 0x1f665a487e50fda 0x22bc33f851718a5 0x152464481631062) (w 0x2d2406f81190fb2 0x24844dd81a3034a 0xccc1d586f30df2 0xebc68788e28a93)) (q (w 0x68c49086f3130e 0x28244678167014e 0x207444e87eb1016 0x7404681a91806) (w 0x3c64525401d8092 0x8842768bc30206 0xd6c4d881270646 0x1f662848536811b)))) (q (q (q (w 0x6d4322808d1c15 0xd6c2968dd509da 0x3ddc2c947e5803a 0x121426489970abe) (w 0xb941918221011a 0x13b409389b1036a 0x294c3f2852d1baa 0x1f9600e835b14a2)) (q (w 0x265e2af84850991 0x5640218a4b1786 0x191419182211f56 0x13b409389b105ca) (w 0x1f940d4852d1baa 0x1f9600e835b14a6 0x1a043a08b491865 0x1a2c193834304e2))) (q (q (w 0x2b1e053839b073e 0x314c4a5802504ed 0x2b1c1d689b50de6 0x2d2428b4ac7814e) (w 0xd0c49086810e6e 0xe7c0be868b0346 0x145a0bec0a70736 0x37c0b180250cfe)) (q (w 0x26ec0d182771692 0x1bcc37c89211296 0x29c0be83ad136a 0xc9c7a68dd482fb) (w 0x9e25e1ccd50d16 0x26941188c0383c2 0x30ce1728df715ae 0x314e3d0864d0f61))))))) (q (q (q (q (q (q (w 0x33740248bc30522 0x1094285872c9787 0x112c29b853907e6 0x3df438f8741089a) (w 0x1ebc40b88db08ba 0x1cb645c88f711ce 0x14dc681845d1f01 0x37543a082e505ae)) (q (w 0x9c6345832704e2 0x1eb2619c1271865 0x9c414887a10ca2 0x335461981510bb2) (w 0x2ecc1f641518092 0x13241e581030076 0xb5c29e8aa30c4e 0x9c60938dd50646))) (q (q (w 0x1a2c79185c51571 0x9c41938357069a 0x544284866b0cd2 0x277c66a81271866) (w 0xa4439741518092 0x189e061853684e3 0x9c6138872f8e82 0x2034404878f08ba)) (q (w 0x33541bb81510ff2 0x546024865702f6 0x1cb40a88f43119d 0x1f9400e81331786) (w 0x1242968cd5036a 0x57c57041519e36 0x19440d188a70e5b 0x3e0a5d9c74112e2)))) (q (q (q (w 0xf5c5404bc39bb6 0x2f0c1728bd09503 0x2ecc29b85090cd6 0x226c22e8ce91156) (w 0x228444e879b1006 0x49c0248cd502a2 0x3cfa0a8c01d0a5a 0x2f0e66e80a71866)) (q (w 0x39bc15b82bd1b8d 0x11444848f7f0bda 0x248439b85371686 0x236c3fa85111912) (w 0x124053866f11ce 0xa4c62e88d697a3 0x22bc3f48ac70512 0x1fca62ec8d11062))) (q (q (w 0x343c5634d658ca2 0x20f445b88f3120e 0x248439b86511686 0x31740538d651912) (w 0xfb424d84c8958f 0x2524234815907aa 0xc8c70d82210bde 0x37840268357165e)) (q (w 0x235c6eb8c2d1f06 0x1fa40be82890526 0x19bc4688831115e 0x29c6198ac70a12) (w 0x35920bec1271f46 0x30cc563817d0a22 0x1944467417d814e 0x30cc0be8ac791ca))))) (q (q (q (q (w 0x5f602480a717a2 0x2f461728c071f05 0x31767d18c2d824e 0x2052687cde11f05) (w 0x202462e8e598ca2 0x1f940248bc302fa 0x5440d4801d0a5a 0x22941448b9a82fb)) (q (w 0x14dc5a1827708a2 0x1b5439b8f8303c2 0x1ad449082e515ae 0x19446448511114e) (w 0x1f8c40186e31136 0x6a40be88a1113a 0x124296812702a2 0x9d200ec66f003a))) (q (q (w 0x361c66f415186fa 0x15ec59a417d83ce 0xc9c340888d0a2e 0x292452081e303ce) (w 0xdf644488811046 0xe6c1cf820d0691 0x1be41d683af04ee 0x89c16043498dae)) (q (w 0x1f9632788dc8583 0x3b2259ac1f517ad 0xeb453e86f3070a 0x1ad436a81509737) (w 0x5441bf81a282a3 0x2e6a5e1c0a702a3 0x326a5cdcbc3014e 0x16dc2d58efd17b6)))) (q (q (q (w 0x3b4c44a4bc38cde 0x1fc284850f078e 0x317631688850266 0x9dc2648a810dad) (w 0xc8432281e10ef6 0x2194093835b0646 0xa4425484ed18ba 0x118c03f4a8188ba)) (q (w 0x1934138446388ba 0x1e6422e8a811126 0x33544118889110a 0x1f92138c1b502f6) (w 0x3b4c1e34a818caa 0xf1e316807f0a12 0x8c44e0861f16cd 0x3c3472386b512e2))) (q (q (w 0x117454083c710da 0xf1e099866f0522 0xf1c30fc6550f41 0x333a1e3ccd50952) (w 0x1dec11084c90076 0x37544d886450646 0x13b41e3812706b6 0x136423e43c78092)) (q (w 0x2d2429c842508fb 0x53c38f87410896 0x236c43688af00fe 0x1a3c349414f88ba) (w 0x14dc21880830036 0x1cdc05c80b704ee 0x8d411986970daa 0x391c58d86b51242)))))) (q (q (q (q (q (w 0x195c0a781711e1a 0x187c148845d1502 0xc9c191414f99aa 0x2984347c1e10467) (w 0x248436a86f304ee 0x10c423e46938d6a 0x2dc5a485370a72 0x248434b87370863)) (q (w 0x11f6457845d0d6a 0x117434c89bb0861 0xdec13a4431915e 0x10c437c86d7075a) (w 0x1f9432b847d0346 0x3c321bdc29111b6 0xdee148837b0d26 0x10c613b868f075d))) (q (q (w 0x53c093837b0c3d 0x33540998271078e 0x6d40bd801d0092 0x195446742718a5a) (w 0x9c41e3c88706f7 0xc3c1be4271803a 0xebc1d6825105f2 0x272a187c27504ee)) (q (w 0xc3c1bec2891dfa 0x114437986b50daa 0x322449087370a6e 0xc3c1be8348861f) (w 0x222441181330c5a 0x1cdc29b84510d0e 0x31a2187cc891242 0xebc1d6825105f2)))) (q (q (q (w 0x225477e828904ea 0x224c26c864d0e12 0x114c22b888f061e 0x14dc29a8b4308a2) (w 0x248436a86f30e6e 0x29c69b8c890d6a 0x220444488850fc2 0x282c46e430f9046)) (q (w 0xc9c329864f11b2 0x1bcc3f483990756 0x29c71a892109da 0x2021a4c0490caa) (w 0x14dc0c1823508a6 0xb3434a8517070e 0xcf46ea8c650d02 0x21b4145828f064e))) (q (q (w 0x5942a483ad0756 0x22bc3f48b490732 0x1aac46d88d11062 0x1cdc37986b10dda) (w 0x2060538e351242 0x12418783490caa 0x6a405a852d003a 0x60e00e83c704e2)) (q (w 0x248436a86f30861 0x60c6b742358d6a 0x195444d4183803a 0x740c1827190fe) (w 0x22f408d886c803b 0xd2676185348307 0x85633982150cf1 0xdf61c58ddb1c4d))))) (q (q (q (q (w 0x277c1be8b970f0d 0x3bf415b8f8a870f 0x8fc5cc447d8b6e 0x145e07683871f16) (w 0x133c2978c470c8d 0x3b4c1c3866a8a5f 0x1a4e3b6852e8d1f 0x277c6178f6f0a2d)) (q (w 0x1afa355c9010a2f 0x16dc1fe46b189fe 0x1ae435885348d7f 0x1ae611e838e8d63) (w 0x3a3a376cde116b1 0x114406647e582ee 0x2d9e04481969397 0x2e5e003800902f1))) (q (q (w 0x311e45e86511191 0x31761d589871e49 0x642634cde10719 0x23fa64dc38f04c2) (w 0x79c11785830b12 0x1940024d8783c2 0x198432d8d109d1f 0x2ca44c84e9d8752)) (q (w 0x2df43474ea9871a 0x2c0088e488d1f 0x3afe18287869c93 0x223a243c4871199) (w 0x1cd2764c90b0c9e 0x446ef800f1c6e 0x35a271bc66f0016 0x32042918b7910c6)))) (q (q (q (w 0x320604481db01fe 0x19bc2f682c10bd1 0x35a62e4866a8583 0x1e1c7cf4ee58a46) (w 0x3c5608081949e0f 0xc8a78cc1c51f39 0x192c4484f33843e 0x3d2e75f86689e87)) (q (w 0x77c0f38e3107e9 0x2f2c3a4875711aa 0x18a419788d70742 0x29c32f86610d16) (w 0x234478b864b0092 0x23527a6c64d1062 0x1bcc5e5894b1966 0x3d344a783ad11ae))) (q (q (w 0x29c3268f1710da 0x111c7c54f4d8092 0x8b40d1838702be 0x42c36b815b0d0e) (w 0x23540f38e7104ee 0xc9c4d88a0b0a2e 0x21b40538e790d16 0xe1e46e84ed1ede)) (q (w 0x3e9a28bc9730185 0x25ce053845b0f22 0x9343438c890749 0x185c13b88470dae) (w 0x242c79f81e70b12 0x3d66516884511f6 0x15047c5823f1521 0x241c2c4857b0b6e)))))))) (q (q (q (q (q (q (q (w 0x39e43378f6f1416 0xcbc7ac4a918ca2 0x15ac4b98a9110fa 0xc9c17c89b10c8a) (w 0x29c27683770d16 0xf840f3811c9eb3 0x19fc33b870f0d3e 0x276422783f3077a)) (q (w 0x5ac27f8505004a 0x28940d1827702de 0x1bcc0dd89211296 0x3d641d68a7d136a) (w 0x12a40998f4d070e 0x47602480a709da 0x112c0f383f107c1 0x8c40338279089e))) (q (q (w 0xe841c78abf0e1e 0x23441bb84a90746 0xe1e0af88af1062 0x389c4d58c811a39) (w 0x23fc7d78f6f185e 0xfce73c89171216 0x16245168f6f1c6d 0x19bc2f685ef1e52)) (q (w 0x57c14483f31cf2 0x79c4348f7a87e7 0x9e40dc802507e6 0x4cc1c7838d0462) (w 0x57c08584ed0952 0x2ba41e28c2887e7 0x45c08c83868d3f 0x1c741c3c1a50346)))) (q (q (q (w 0x1d4c3a8868912e2 0x1d243ab81df07ea 0x20c446880a70742 0x1b0c774475783ce) (w 0xca44d88c610ad6 0x2b0437983ab064e 0x28b60f386b31242 0x20cc713836917cd)) (q (w 0x31f411f824905be 0x13b473c838f071a 0x1d5c51681a302be 0x192c78b8bcb11aa) (w 0x234414780a709da 0xa4c46b886d1062 0x12400e852d023a 0x3bf42db8ee28eaf))) (q (q (w 0x282c2bd8541157f 0x2f9e276866f1362 0x3a43478ed516f1 0xda42768e790cde) (w 0x1e843ab88dd17ce 0xa44149828911ae 0x12400e852d023a 0x1a3e2df860e81d3)) (q (w 0x184c6088ae91bbe 0x242c48387579ede 0xc4453682789853 0x1acc35a89c70daa) (w 0xbd41188a709903 0x32240af83a5071e 0x24140f38c810346 0x211447d8f3f1796))))) (q (q (q (q (w 0x19341bb804910fa 0x79c28086aa94e3 0x12405384ed1902 0x21e4309869e8d57) (w 0xe3c3d28be68d3f 0x32240af84ff0536 0x3dbc34f86ab0346 0x13b473c83a914e2)) (q (w 0xa3c1458289014e 0x9e214dc6510092 0x8dc1fa869f9252 0x1d1c367875503be) (w 0x68c08c816f18c6 0x24140f38a2d034a 0x23ec45d8f3f1796 0xa4c276887d108a))) (q (q (w 0x1934024828f0516 0x2a444d843f58ca2 0x2bbc1f946ab89da 0x68c0b7816b09fe) (w 0x24844a589bb034a 0xc9c1d586f30df2 0x30a414d83f50d56 0xa4c074864d0ca2)) (q (w 0x13b41bb801d023a 0x3a602480a70a5a 0xb9425289971495 0x56c0ab8221005a) (w 0xc8452989b10c8a 0x3a4093835b0646 0x3a6296801d09da 0x138a08ec0b107a9)))) (q (q (q (w 0xbe4053845b0f22 0x2de44a48bea8537 0x39c440e810b0a46 0x15bc03f8e4f0f5e) (w 0xa6c7bf866b0a12 0x743458327065e 0x210447b88f91172 0x244443d8049014e)) (q (w 0x236c328890d0c9a 0x9da03fc0e90a5a 0x8c44a58a211c9e 0xeb453e8f7f0de6) (w 0x124053807f129e 0x1944486864d1222 0x38ba03fc0e911b6 0xa2414989091efe))) (q (q (w 0x19bc326891100fe 0x3a446d88f90092 0xa6e0128f7a80ff 0x1fc3288c331219) (w 0x12407488db014e 0x29c345407f8a5a 0x1afc46a40e98666 0x28941c343f383ce)) (q (w 0x1d0439b868912e2 0x136438284530a6e 0x198474e8c6509ba 0x20c446880a7073a) (w 0xe1e074828f115e 0x19bc2be8ee707f9 0x1b542688004873b 0x264c64086e50346)))))) (q (q (q (q (q (w 0x2c1408c811706ee 0xe9417a83f30666 0xe1c46e881d02f6 0x234446980a706ee) (w 0x1e8414588af1062 0xa3c14988d70522 0x18b4024886d01d2 0x18da074c52d00fe)) (q (w 0x1c342b586c109b2 0xf8422988d50ace 0x112c0f081e707ae 0x1940338279089e) (w 0x2d2406f8119000a 0x24fc4dd81a3034a 0x1be4490894b144a 0xeac0bd86f30dea))) (q (q (w 0x21b419980e90a92 0x19bc4688831115e 0x1fc05383770952 0x25fa074c0490a5a) (w 0x38aa1c3c68912e2 0x3bf433382bd056e 0x116c3cb88770b6e 0x21f4397845108ba)) (q (w 0xe1c328864d10f2 0x124053868b0666 0x23fc2b58d1a87e7 0x24fc0f081e70c66) (w 0xfd633786b31902 0x23fc268c53f1961 0x1d0c49381e103ce 0x57c1c78c7d0462)))) (q (q (q (w 0xbf417a83f50346 0x241c0bd83a51652 0x19bc0b088ef1072 0x586053862d06ee) (w 0x24fc3978b130c65 0xfd633786b312e2 0x24142bf83e91a81 0x389c49381e103ce)) (q (w 0xe3c7548231047e 0xbd41fa81a302be 0x5ec1d282f105fa 0xddc0608f3f11f6) (w 0x36cc32680a70c5a 0x16dc71740c18cde 0x3043378db307eb 0xea4326865102c2))) (q (q (w 0xa24149828b051e 0x12429680e907e6 0x6f44a640c180fe 0x1fc05380c102c3) (w 0x2c41ce40c18092 0x19341fa887c873b 0x304439887709c7 0x19bc1f982890526)) (q (w 0x306074804900fe 0x1c3c11b8a8307c1 0x5bc631867f0d9e 0xa2c0b083bd02d6) (w 0x141408c844f0d16 0x26ec0d181a51692 0x1be4490894b144a 0xddc19983ab0de6))))) (q (q (q (q (w 0x5ac14d4161814e 0x252c0d1827702de 0xeb44da86f31242 0x5ac14484e282d7) (w 0x21cc40f886910ee 0x3a4060894f02c2 0x29c25481330cde 0x306024852d00fe)) (q (w 0x340c46b85b11f35 0x343c16b83571ba6 0x234c79f8d8d1f06 0x370c4b940e98c5a) (w 0xd5c6e98e1b120e 0x36347c18d0f05ae 0x3a43288f3f11ea 0x124053862d1866))) (q (q (w 0x14b403f80c1024e 0x6ec0dc827880ff 0x23643ab88dc8183 0x13b444286530c9e) (w 0xb466784c881d3 0xc8c0ad877b0442 0xd6c4d88dd50c8a 0x3a607488da82c3)) (q (w 0x3dbc574868f1929 0x224444a84ed0c26 0x195432686511126 0x49c27681608537) (w 0xd3416d8dd482c3 0x14b414d80e887e7 0xe7446a40e980fe 0x53c3f4828911ae)))) (q (q (q (w 0xe640a88f9703ce 0x21b446981331346 0x237432988d9014e 0xff40a7429b8c9e) (w 0x235c46a817b0b6e 0xa6c4a782cf0a92 0x193c053833311ba 0x234441888af10da)) (q (w 0x124316888511a6 0xaf423e414f8266 0x186c5bc846917b6 0x223c2db86670cd6) (w 0xa6e445866f1f2e 0x118c19982cf8f32 0x219444a8891014e 0x19543268651061e))) (q (q (w 0x223a0a7c049029e 0x18a4110821b1a72 0xe94126825d192a 0xc9c19e83430646) (w 0x93644a88891046 0x1bec3cc845d0e5d 0x13fc12683af0536 0x5ec05382350346)) (q (w 0x1944448864d112a 0xea4167424d910a 0x193444a824d0522 0x93644286511122) (w 0x3bf43cc8bdb1c7d 0x223c14482910b6e 0x2c4126894f02d6 0x194444a889107e6))))))) (q (q (q (q (q (q (w 0x221418780a70c9a 0x19bc44588231102 0x49c18684a90266 0xd5c75a87868163) (w 0xa4c191832511ae 0x5440f087e90512 0x234c33789a30732 0x54632a864f11ba)) (q (w 0x29f40b5c3850345 0x119c08e4235846a 0x3bf45ed87a10102 0x16dc11a82890522) (w 0xfcc0a8894f11ae 0x234c46c88dd014e 0x2c432a86530c9e 0x3a4316814f024e))) (q (q (w 0x124337852d00fe 0x28445c281c280ff 0x19bc5de40818716 0x3a653983168163) (w 0x2343228e0b1ba9 0x1a2a046c4ed06b6 0x29c2768a0b064e 0x474504868a823b)) (q (w 0x10842d5411d814e 0x19bc772823f0b7e 0x8ac10e8564829f 0x7dc65841518cde) (w 0x12211ac66f0a7e 0x19344748887023a 0x14b4467865111ca 0xfd4471411d80fe)))) (q (q (q (w 0x237c33782890526 0x934616811c849b 0x193432888e911ca 0x233c46f8049110e) (w 0x1fc1bd807f0a5a 0x4763378c7480ff 0x16f44318f6f1ee5 0x184c3078c110b7e)) (q (w 0x48c08f870a849b 0x301c17282491f06 0x93472c429b9bee 0x3bba167c809101e) (w 0x29b44c9430f88ae 0x141c4a586e104e6 0x2054037881103ce 0xb3c40b83330ca2))) (q (q (w 0x202440087ff19ba 0x55c7d58dd4859f 0x13b41ad808d0c8a 0xa6c72c408d824e) (w 0x20044078809059e 0x191214dc07f0ffa 0xe761b082cf8c2e 0x38e51289f101c5)) (q (w 0x2ab21fac6c318c1 0x34e477e85b70816 0x203c1448cdd07fb 0x1ff414d82931026) (w 0x15b46c2429b80fe 0x11f656e819288c7 0x1d12271c33311b5 0x141e007800b0022))))) (q (q (q (q (w 0x352a2a4c6531029 0x1d0a03fc29b00fe 0xa6e007800b0022 0x20e447788b513a9) (w 0x38c24484aa8afb 0x18c2f0876313e2 0xf74269845b0ada 0x180477d860280c7)) (q (w 0x122613380ca81c7 0x19aa255c56b1a71 0x1a2e33785a7086a 0x169c1e484330b29) (w 0x1aae2db866f1452 0x363235fcf3302b5 0x1a2c51446c197a2 0x3a342f0468b8cde))) (q (q (w 0x19bc69446c38c6e 0x16942ce8b768e0b 0x26ec3ba8cc48b3b 0x369a387c45b0e3a) (w 0x1d443b585570d86 0x19440f3870f0efe 0x1baa361c56d08b6 0x106420d85051dda)) (q (w 0x1066343871d198a 0x1dac13c8a8b0bb5 0x136426e84190dae 0x229422d856d0d86) (w 0x19bc60888a90d56 0x225c413889f1142 0x229c43388a303ce 0x93220dc89b0ca2)))) (q (q (q (w 0x1dd4225424d9142 0x155a355c9bb0e3a 0x3bf42b582891c62 0xa24255470f8e66) (w 0x1b5c3a882770aae 0x229438784510d56 0x79c413889f0d86 0x45c08c8afe8957)) (q (w 0x229438781a508a2 0x227c343871d0832 0x14ec0f38897104e 0x15b469c88a48833) (w 0x9dc2ab82890ad6 0x137420c86d70ea2 0x93445484ab09b2 0x1944453841b0a76))) (q (q (w 0x200c44e86e31136 0x336443388a303ce 0x1e6a126c07f109a 0x114422e85ed056e) (w 0xb3418b44198cde 0x194444d441b8716 0x1aae5ab84368957 0xf8c25e83d50c0e)) (q (w 0x2dcc68282351956 0x14b443f8be90e0a 0x14fc450866f0caa 0x336425588a71136) (w 0x2fb211ac24d00fe 0x17ec321424d80fe 0x584505808c8d87 0xd6c78d889909da)))))) (q (q (q (q (q (w 0x7611a807f003a 0x21fc17286c11f05 0x226c32686551156 0x7478d8899024e) (w 0x1fc11a88a1049a 0x22942e28418803b 0x263c43f407f88b6 0x586293866a811b)) (q (w 0x89c11ac25f1c4d 0x106666f8810849b 0x221440480a71c69 0x223c6f488928d83) (w 0x28dc6ef470f911a 0x1d161db836306ba 0x1d5628889c91911 0x1d5e113821b0ac9))) (q (q (w 0x28940d18419100d 0x1dd63a0873712e2 0x68c3c8ce151025 0x1e96344897104ee) (w 0x13223fecc890d81 0x44783481d899e 0x7540ec82c490e7 0x1f663ec866a9177)) (q (w 0x394a46fc0a71001 0x231c46687e70a3a 0x49c403810b024e 0x1fac76b880a8a3b) (w 0x1d1434548f98356 0xedc00e47458b6e 0x253654089cc9253 0x1e3a4a7c45b0ea9)))) (q (q (q (w 0x14dc6cf845d1912 0x1a1c4dd86c119aa 0x16ac11882750dae 0x14243118527086a) (w 0xad433586671bbe 0x1a2c1da82890576 0x12466a866f0b6e 0x24a40d581af129a)) (q (w 0x1ff43f04973803a 0xed400e47fd9c6a 0x1424555898892ff 0x248452b87370a6e) (w 0x1ff46b749978d6a 0x12466a81ab132e 0x7414481af1e8e 0x24a6494897312fe))) (q (q (w 0x25ce0b284171729 0x24a61e389291299 0x2f0c77e8bdb1aa9 0x6bc1d8854b1bbe) (w 0x19bc2db87450d16 0x1f23a2c35d06c6 0x193c487497f8a9e 0x3d0c44a490f8ca6)) (q (w 0x1d144a6490f921e 0x221a3a2c01d1252 0x194c64a49a38c9e 0x740d783b893ab) (w 0x1d0c4b980129413 0x4400785070b5e 0x1f42a78e270016 0x19bc64a8cf91bbe))))) (q (q (q (q (w 0x1c3c32a86c08a0f 0x1d0439c8971127e 0x17824b9cf470a6e 0x24ac47c89f593ea) (w 0x238c3d1891317e6 0x189429f8973110e 0x19ac33385090c12 0x6ac28385bf0d16)) (q (w 0xd741b183270772 0x24a41b387450092 0x141e4a68a09003a 0x1a2e3338435152d) (w 0x3c08e48f993ae 0x377c03e854f1c4e 0x1c5a4b9c66f0566 0x19543d089c5070a))) (q (q (w 0x1c3c4ae844a9413 0x13241eb8d6f1412 0x1ec4a48191027e 0x108449a852d0a7e) (w 0x199c77286090c4a 0x33541d88289064e 0x97c2d4826503b6 0xb14781841704ce)) (q (w 0x141c4b98f470cde 0x24a41b3836306ba 0xf1c3a2801d0092 0x23e44a6495d929a) (w 0xb141338f0312ba 0x1d1428383b112e6 0x19bc494836306ba 0x6bc5e94507803a)))) (q (q (q (w 0x23e60d583b88e8b 0x2e646f38c591499 0x36cc0cf823f0b76 0xd9c1b1835d0cde) (w 0x14d2494c8f9076a 0x5642678c970e82 0x5e41e48dd100aa 0x8c41c68b970a4e)) (q (w 0x35743118309060a 0x3e2c2848e6d162a 0x16dc335866713be 0xaec15a8cd50512) (w 0x141c58787451252 0x67a02ac01d0092 0x188e6ef866f1b5a 0x1a1c29b81a31b45))) (q (q (w 0x9d464b86d70e82 0xe2c1c6823102be 0x336c66a8f3f05be 0x2c3c02a86230a26) (w 0x24a415d82b50512 0x7402485070e8a 0x4746d68e2680ab 0x2ca43a2cddf0cde)) (q (w 0xad402a835d0c46 0x141c00e89290576 0x8fc6f38f0280ab 0xed40d782c51253) (w 0x743378b0f076e 0x1d124aec0550a0e 0x193446a497386ba 0x17847278dbf0ada))))))))) (q (q (q (q (q (q (q (q (w 0x339c344876304ee 0x1126224871f144a 0x1122504ccd51e8e 0xf5c50488e317e6) (w 0x4940cd8149007a 0x14b42ce8a67086a 0x335420b8421038a 0xe2c08e8a21015e)) (q (w 0xacc78181751732 0x111c11f826504ce 0x2ca447c828912e6 0xd9c1ae866f0356) (w 0x124283805512ba 0xd743114149803a 0x336c7a38a2a8893 0x50c66a84c907ae))) (q (q (w 0x25241dc85ff035e 0x144c7a08f030b5e 0x19bc29689231bce 0xe2c1ae8b9903b6) (w 0x25740a48449047e 0x154283801d0092 0x52604c879e8287 0x2b7a224c1af18cd)) (q (w 0x2024288865108c6 0x118e40987d7102e 0x3e3411885b1155d 0x68c0af8faf071e) (w 0xe1c3a0459d932e 0x118c2ce85130a6e 0x338a231ccd51e8e 0xf5c52b85671256)))) (q (q (q (w 0x2fcc64487170d6a 0x1fac3d188cf148a 0x26c4231880b11c6 0x3354587866f0a5a) (w 0x89c10d83b50512 0x50c1b18449076a 0x74024850700aa 0x1e640b2878c80ab)) (q (w 0x199a0a1ccf5052a 0xad42db8fa31d7e 0x3c0c345866a88c7 0x253423182c504ce) (w 0x2c3c337852d1baa 0xd4c1da83b7035e 0x220a231c01d00aa 0x24a431145079d2e))) (q (q (w 0x19bc2968dd505ae 0x1b14738870a8b3b 0x2e14508810b03c2 0xed2345c321063e) (w 0xd4c2318b0f0b3a 0x1e82231c01d00aa 0x235a2cec78d0eaa 0x14da3ebc7f10eaa)) (q (w 0x26ec3608e351a6e 0xa5413b86d70d0e 0x3d1c6b7859d0fae 0x134c61a459d99aa) (w 0x204c3c78807102e 0x18c40b47d78f22 0x201440988071022 0x49c29640638ff2))))) (q (q (q (q (w 0xd4c1da821b0646 0x7600e805508c6 0xe3202ac21b0769 0x51419144639be6) (w 0x248e7ab866891f3 0x195444849298c42 0x194c46c48918ca2 0x3d2a4aec891110a)) (q (w 0x1ed24b9c9df1bae 0x28263e387bf1e1a 0x28ae3e386550f7d 0x28b646386b111ad) (w 0x29c63e386510fa1 0x29ce436865510c9 0x44e08984d50d61 0xacc15c834b1b8d))) (q (q (w 0x1ac60d683b9076e 0x44007800b1065 0x28446e583208023 0xedc0d88df5071a) (w 0xafc0d84a7d876a 0xa6a541c3b7076a 0x116c58b429b91e2 0x194c4834a8b9ed2)) (q (w 0xc846e8868a9523 0x1a2e1da82891bea 0x28e454bc3dd11fd 0x14e2545c0a71516) (w 0x2aae053845b0eea 0x29c22d87551a65 0x67a557cd311266 0xd441a58fa31c06)))) (q (q (q (w 0x2bfe22d898895df 0x248439b85350a72 0x2ef605387fd1627 0x14d42848dd71c75) (w 0x29c3fe89210e6e 0x30925decfa3177a 0x2f0e3378dc71efe 0x2f0c270875d0f15)) (q (w 0x2d0c228845d1266 0x1cdc69985110eaa 0x34c405387fd1242 0x9b400e8aef177a) (w 0x14d23aec3510696 0x1cdc22d8aef9312 0x29c3fe8921132e 0x253e053894e8ffb))) (q (q (w 0x29f41448aaf0ff9 0x9b400e8a83076a 0x32f23aec75d1f46 0x2e24334866709ca) (w 0xacc15c88730c42 0x3e8c1db83b50362 0x14b43ae87fd86aa 0x33e23aec26d003a)) (q (w 0xd446b789979c06 0x2002557c34b06aa 0x39bc30d85498a92 0x295c2ef85b10cce) (w 0x1ed427085390e76 0x1ff44944bbd803a 0xae467c8bbd102e 0x6c41448dbd0566)))))) (q (q (q (q (q (w 0x2a0c1db83b51026 0x9bc2ac47fd803a 0x106403183dd0ada 0x247c40a806f1022) (w 0x14e439b8653144a 0x205c400881308b6 0x2abc3fe4063900e 0x3d1a137c26d0eba)) (q (w 0x25cc20cc9d7035a 0x1424335837d1bc2 0x248439b85350a72 0x57c4ef80a70346) (w 0x14f426445599f42 0x19ac334837d0636 0x2d0c226850907ae 0x28da1bec9df08b6))) (q (q (w 0x51c6eb875d830e 0x270439b837d1266 0x29c0d186b51242 0x3e840af8559099e) (w 0xd2c136801d13be 0x10621bec35106aa 0x106629a85390a12 0x1e822acc1ad18f5)) (q (w 0x1b1a3fec7991e1a 0x178413b85750372 0x3c3446b4575852a 0x254c2ba46c7911e) (w 0x24a60b888928aeb 0x1ff4363857511b6 0x4340878067077e 0x28240d281a30896)))) (q (q (q (w 0x1a244b88a2514ae 0x3d1c3a087370e76 0x9b400e85590832 0x234c0084067814e) (w 0x1d044b88f0d0023 0x325414d845b0a72 0xad4546406780ce 0x19bc77285590b8a)) (q (w 0x248439b83488833 0x106464a8011131e 0x224a033c0a700ce 0x2824786834989c2) (w 0x142458445759a66 0x10644998b4312e7 0x1f2c2708dc69413 0x15d449087371412))) (q (q (w 0xd44296837d00ce 0xc34193834b06aa 0x19e137826d003a 0x1a244b88f0f04ed) (w 0x99c7a387d886fb 0x13843c547d98832 0x14d429b845d0f5e 0xb144ee8ec31413)) (q (w 0x1d043ec826d003a 0x2a361da83b7035a 0x191c3358c911265 0x14e429b84cf0a12) (w 0x2a3415d82271e8e 0x33541be87410eda 0xedc1da81ad0512 0x9bc136801d00ce))))) (q (q (q (q (w 0x199c037862480cf 0x310c4a985b11022 0x1e3c3c888131e8e 0x205c2ac841909c2) (w 0xd2c1aa835119f2 0x743da826f064e 0x2daa20cc06704da 0x1d0439b8689144a)) (q (w 0x19bc43982670fb2 0xa241db81ad101e 0x15b461a47d9876a 0x205c40884e1151b) (w 0x12ec26186470ace 0x14b42b3c3230cde 0x204c3ec821b044e 0xa2400e87b51b02))) (q (q (w 0xedc0d6878f076a 0x20c34a81ca8fb3 0x1a4129820f0852 0x9d405c80b70896) (w 0x1a2434d8a2504ee 0x138429c87410e6e 0xbc445d89dd102e 0x33543c7845d0fb2)) (q (w 0xedc1da81ad0512 0x1ed4137817b0832 0x20343fc826d003a 0x111c43f406780ce) (w 0x68c0af889b131e 0x14da041c74112e2 0x1fe03f808312e6 0x2b5c43f40839a0a)))) (q (q (q (w 0x6944c788a70216 0x72e3a089710ca2 0x19bc228845b156d 0x14e40e5889a841f) (w 0x8ac45484e1041e 0x1f041ac8223043a 0x2320e5c26d003a 0x226c3a08bb312e2)) (q (w 0x22a428484e10a6a 0x20c183834f0cd2 0x200c37187c10396 0x20e136801d00ce) (w 0x19c40186e300fd 0x2f54046889a80ff 0x2292046c1a302be 0x14d422d850917fa))) (q (q (w 0x30ec45441cb8a72 0x1cdc0e584cf09c2 0x1b8c3e0808d1242 0x9b400e80671006) (w 0x25f443f408d8106 0x226c0f0898f04f2 0x68c085815f0646 0x72e3448971034a)) (q (w 0x11744528f870f35 0x83e29c845108b6 0x13844548a0b17d9 0x72c3a0820f099e) (w 0x20c03f808d1a0a 0x19c40186e30f82 0x30ea033c26d003a 0x3784013407f869e))))))) (q (q (q (q (q (q (w 0x3922046c9df0107 0x15b445141cb8f4e 0x31641318be4841f 0x33e42ac878e84a7) (w 0x143c2ac884684df 0x14e429a845d1f4a 0x1f5427089108833 0x1ac427087ca8853)) (q (w 0x1a561aa834b0ab2 0x1e821a4c3490f7d 0x2062358c0110ab2 0x1efa3d3c7d51ed2) (w 0x1e9c32788011ed2 0x36723d3c74112e2 0x1f6629c85350a1e 0xad4788830510e5))) (q (q (w 0x263e5c4845514a2 0x1e74485837d0d25 0x263c7a385370a1e 0xa2466a87d9099e) (w 0x29461be88088d27 0x235a557c45d0f41 0x14dc29784cf131e 0x2944557876d0a72)) (q (w 0xdf2297ccd50512 0x3d1c29c4a51814e 0x133c4c78d32956f 0x34ca4c7caaf0a72) (w 0x744c78ab70a5e 0x116c478452f84da 0xed415f85390d16 0x34cc73c868a931f)))) (q (q (q (w 0x74297898f099e 0x14be1da894d04da 0x263e504850f0851 0x9b400e87d90d26) (w 0x29f45a188f08d27 0x1a4c0d682bf1562 0x2534136801d0a5e 0x14e2297c3b5076e)) (q (w 0xafc14d4693955e 0x1ac605a86b094fb 0x144a53ec2b314f9 0x34cc29a86930d62) (w 0xd541a5826d003a 0x263c3ec46938a5e 0x14d420c8ab08fb3 0x321c6e78fa88833))) (q (q (w 0x3ca41318269172e 0x2f7c6d985ed033e 0x14dc4998a7d08a2 0x106434a8ab11686) (w 0x7433786930fb2 0xd541a5894d04da 0x294440744198a5e 0xed4144826d0d16)) (q (w 0x1a2e64c8a4e8a5f 0x1a4e144837d1b01 0x5dc0f08e1f0389 0x28347a4827705c6) (w 0x14b43458693058a 0x742978cd50362 0xa241db868904da 0x68c404452f876a))))) (q (q (q (q (w 0x44223868b82be 0x1d04297834b12e2 0x3c8a349c94d0832 0x342c085865111ea) (w 0x1a5667c8ddf034a 0x111c0af81a30dfd 0xd2c4b886930d2a 0x10643a0852f06aa)) (q (w 0x1a52349ccd5129a 0x156413786b1014e 0x14bc1aa834b12e2 0x2d44a684190e82) (w 0x355c6fb426f8d26 0x2064349c64b102a 0x44223815f1cbe 0x1d04297834b12e2))) (q (q (w 0x3592297c94d0832 0x32240af838d05ca 0x14bc37f80a70346 0x10643a0897104de) (w 0x1a2c4be426f929a 0x1d04344897104ea 0x9b400e8d330a72 0x1e3c2b388128833)) (q (w 0x14b43a0837d0f6a 0x33547a384190fb2 0x1834620826d003a 0xae415d821b044e) (w 0x7541a883b50512 0x3382137c94d04de 0x6b46a3437d8c96 0x6b41dd44198572)))) (q (q (q (w 0x159e1c282788a5f 0x34cc345c64d0851 0x14dc22d89328d2b 0xd444e146b18a6a) (w 0x270e04c87a0931f 0x1e844e1829504ed 0x9bc66c49c391ae 0xad47a3406780ce)) (q (w 0xacc1d9426f8566 0x29f6037881094a3 0x256a557c1ad17a5 0x287a558ccd51e8e) (w 0x168c57d4ab78f0e 0x1e540778c2716d7 0xc840fa8bb3825e 0xb943068dfb0ce2))) (q (q (w 0x184c7ab8ed2977b 0xe9c0338b689787 0x2f561ee8a389797 0x13545e585b51515) (w 0x2a2a5efc3a700ce 0x7646ec4a8b89aa 0x17342db807c97cf 0x2b8c5f3854117d7)) (q (w 0x1b4629f86d0984b 0x2d62613c0a717a9 0x61c5414c299bea 0x389c1a58bfd076e) (w 0x2f9c6f0838b071a 0x16d2541c9df13ba 0x3092616c3a700ce 0xec6504c2593ba)))))) (q (q (q (q (q (w 0x164a619c323099a 0xd545c4864309d2 0x4432a8c94986b 0x1ff414a86c69883) (w 0x1d04344897104ee 0x1b1e66a8f470a72 0xa6c6e38edb11d9 0x34cc69e47fd8f0e)) (q (w 0x1f6650487d91f4a 0x190a476c589045d 0xc8c61982210ef6 0x5c446e4c598642) (w 0x10ec2924c61912a 0x31961a58e2898c7 0x31945b48ddd0769 0x71a633c2e5180e))) (q (q (w 0x253263ac1290256 0xe9c033826d18ce 0x2da42da8c3498fb 0x32061be8846986b) (w 0x2442648c45d0f59 0x31da64cc8930c9e 0x75459a4cb1814e 0x32f62e685ee966b)) (q (w 0x256e053845b12b5 0x37d41da4ccf918e 0xc7c5068db899eb 0x3bcc1da4cf599ea) (w 0x3d1c29c87410d12 0x356c0e84d0599aa 0x3cfa527c2d7149e 0x2c5664c7d98fa)))) (q (q (q (w 0x2c6f14d0f8f0e 0xd4453f4d1d801e 0x2c4c7394a839506 0x2c4e0858ab1182a) (w 0x19aa698c5990cd5 0x10541ea8d3d8b7a 0x181c4f984b70982 0x142422889e91a62)) (q (w 0x4e429a8539007e 0x1acc49086a30e6e 0x16440858ccf1ce6 0xc9c1aa83510636) (w 0x19c46168bdf1626 0x2f2c63e83a700ce 0x22f40b88aaa807f 0x1fd225bc8c71106))) (q (q (w 0x130648488db129e 0x31022c8caf1111d 0x30cc3bd8b8b00aa 0x19c6168bdf096e) (w 0xc8c5e58c7d074e 0x15601f832105b6 0x12de2638e050999 0x232a4a7c6131621)) (q (w 0x27a646288c71db6 0x343c2df855902c1 0x324c27b83c9079a 0x784003803b0d8e) (w 0xe9c0338325159a 0x1dec5c5416184da 0x4cc23f81610ffa 0x31f41a8834b007e))))) (q (q (q (q (w 0x154193835513d2 0x5865ef8c2d1796 0x100c2df8adb09ed 0x291c26384cd1a1e) (w 0x4cc13689e902c2 0xe9c0338c2d17be 0xc9c01f8bcb18fa 0x1541a883550696)) (q (w 0x223c69a8798807f 0x34ca02ac893111a 0x116c0d289710e5e 0x133c5058933014e) (w 0x25cc72941618216 0xd541a889331b8e 0x58608581610696 0x116c1eb8a330ae9))) (q (q (w 0x24cc2d084cb014e 0x15d62678a0b099b 0x133c2ba83550999 0x19c01f84e102c2) (w 0x30b463e8133074e 0x30d418282ee807f 0x3164619879516b2 0xe9c033826d1626)) (q (w 0x133655482ee82c3 0x177446f86531b85 0x16443448a5704ee 0x14d42d887410e76) (w 0x368428486670512 0x1e543bd82ef099a 0xc841918c3303c2 0x9b41d380671626)))) (q (q (q (w 0x2754670416182c2 0xd2c1aa83511a02 0xbba266cecd02c2 0x8845258b590012) (w 0x1154322862117ae 0xd24329890c85df 0x15d41aa82ee8aeb 0x9b426684cf09c2)) (q (w 0x30b463e8bdf0266 0x65201fcbcb007e 0x37ec0e142ef835a 0x2bec713879506a2) (w 0x277c60385a317e2 0x37dc172838d00f2 0x19c41368bcb099b 0x31f401f83a700ce))) (q (q (w 0x37d40f08d048aeb 0x33d2363c3210646 0x4a415c8df5040a 0x42c6678ab10256) (w 0x9b41aa87310d8e 0xae4614420593be 0x1b1c0858ab10e5f 0x1b1e4ef826d076a)) (q (w 0x1b1c1a583510105 0x2f2c10289df1b1a 0x2c240c384468107 0x2d646fa8de10362) (w 0x1cc460b8455044e 0x34ca102c9df06aa 0x86c6f0477b8ca2 0x277c1da83210646)))))))) (q (q (q (q (q (w 0x1ff61a88d0e8f2b 0x1384102877b1219 0x9b45e58083099e 0xfc6168bdf0266) (w 0x35bc01fc57518fa 0xc840778c568107 0x37ec102c38d0716 0x20c70e857585ca)) (q (w 0x33e23bdc03f1032 0x1dec1a583510d26 0x1a4e041803f1032 0x1cda3bdc5751ad5) (w 0x17d622d85390bea 0x1dee01f877b0105 0xd2c1aa8351132d 0xfc04186930ef6))) (q (q (w 0x20e13382c4807f 0x1f84349c1671109 0x25ce08f8afc8ef7 0x265e3df864f0fa9) (w 0x50c73149d5807e 0x25c419181a303c2 0x2ac43a0810b0d12 0x335458789e98a72)) (q (w 0x144c29b4a339e8e 0x42c73989210e6e 0x164c7d5841302b2 0x2c3c3228f4716b2) (w 0x16d451984cf08aa 0x275413683a700ce 0x89c3984aab9796 0x28cc26784551556)))) (q (q (q (w 0xe9c03389d50b6a 0x265c0d78c169467 0x1782519c03f1466 0x2aae2b68465052a) (w 0xc8c01d80f90ef1 0x49c6ea84cb098e 0x2b6e58789d48ef3 0x30b466a8f4713d1)) (q (w 0x7842ce49e995b6 0x3264269851d0646 0x2b6c6168a3313aa 0x335413a49e993d2) (w 0x377c4bf87869467 0x17824bfcb5905b6 0x6bc1db4adb8ec6 0x27564f489d515fb))) (q (q (w 0x27a65ac8db117ad 0x265a1f5c9d507d5 0xfae01f83eb06a6 0x3054144891d0f15) (w 0x2edc5154997876a 0xfc51549d5807e 0x253c47c8ace9627 0x23e61a98a0b10b2)) (q (w 0x157427784ed0209 0x38f4505861311f2 0x16d4260855d86a6 0x19c3388b1313aa) (w 0x348a47cc3eb074e 0x2bf45584acf89a6 0x1dd4344856697bf 0x3d1a2b3c5390e82))))) (q (q (q (q (w 0xc8c0f0856715fa 0xd4c0538bdf0216 0x159e5e58c2d1626 0x2d0c35a8a570eb1) (w 0x116c05387750346 0x231c45688c1118a 0x136426e84d30a0e 0x23e44ea86570ace)) (q (w 0x141e1f58bcb185a 0x54c15c80431495 0x290c2ce81af0776 0xc8c61981e108fe) (w 0xd4c13681271baa 0x116c5678cde8acf 0x223c46f888d1106 0xe9c03385670a0e))) (q (q (w 0x30b447c8b1313aa 0x9b461245079796 0x337a2cec3a700ce 0x2404053877588b6) (w 0x237c3ba48f9920e 0x23e4329888f111a 0x68c0a182768eeb 0x7841db81af19aa)) (q (w 0x25c4739810b0646 0x3b320a1c3530d12 0x2f2c0a1871f0eea 0x275458985070b3a) (w 0x133c0b0414387d6 0x19c13681430ef2 0x141c2ce8353074e 0x50e1f58bcb1626)))) (q (w 0xd4c716855d0ce1 0x134c2b3880682c3 0x159c0314507902e 0x5842da85070caa) (w 0x27541f583a700ce 0x50c5e588011626 0x31c1430a92 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1825580289944514897476308764278790),(5,1026919682631073927),(7,1026919682631073931),(8,98967590600794),(9,657604719695413264),(13,1188999232510689289),(14,14966702233),(17,100957333674372041076719688),(19,8412557569709867106472),(20,70427603630808318149271692),(31,869295339906392089),(36,1425454),(40,954875282531164297),(42,5030631862444568712879143945437209),(49,869296994945605679),(51,1004403328727646255),(55,16309346334),(59,130857051480203),(62,8781713152855103619244),(63,1139547609419407541),(64,842274297670418578),(65,8855504605810728960144),(70,9334894775044746346664),(87,11678122127),(88,1085490119702847633),(96,166029410197518),(97,1945606172422307854),(113,9003105606937009897652),(116,16624574905800796888285198),(118,139104933011687),(125,1085497817962438868),(130,1099011914909532372),(137,436899197472727065),(142,124259780608138),(163,1026923531458674856),(164,963849490866233359),(167,9335056906829885055114),(168,1040455773703315625),(176,76473745663670770852094105),(181,1288061931906916366),(185,2398328957552807895062),(190,31133049948863736691679246),(193,963870381855465495),(207,8412557569709464420508),(224,91819019944070),(225,94018043199622),(226,98416089710726),(227,124804368777350),(229,810742502202146832),(230,92918531571846),(231,95117554827398),(232,99515601338502),(239,23757471843),(245,10847144912192706764806),(256,819750800968704134),(257,1035927981531660455),(258,842274297670418566),(259,1035927981128999046),(260,1035927981531652230),(263,8486367031562886520896),(264,1540287703315832914),(266,16616688727486171559200521059907477510),(281,100616455241785),(282,1026919682966642856),(283,1342104577746755594),(293,837765199746654346),(294,1049464069583937707),(297,1094505566838538413),(311,869292046472192081),(312,12886425664),(319,55012618834602977764950150),(332,1000289707586574404255930925073),(333,1080962878159519856),(352,596758433787095266784433242256),(355,1080969475564880016),(356,75264635363109006095352008),(359,1121529912375050421),(362,11289920815357093109778),(368,1099011913835520147),(373,837769598330101906),(374,1089971177462849682),(375,8117436673482283974801),(381,3579082725447916797974),(391,1585333595798208585),(420,9150422813660022513722),(439,1116998273120780440),(441,1116994424628682904),(445,786491),(446,1089970077414260861),(451,15975722567354223419406),(462,1121529912375025817),(464,123617277192009961460531234),(466,2515266397298923014271456770277404),(482,139104597450925),(483,1523808),(492,53332153016342),(496,12027736550504451858438),(499,9187528014429429596364),(505,1094492919233421465),(506,107295856132375647535620130),(510,139104396017840),(515,8560117965864955469854),(524,1121502421430018193),(525,11437823592292419944470),(526,1486237360156401674),(532,9298275989428407902297),(535,500954136914577836717814940053308077883402),(536,792372905794208187097280798734),(539,130857051988138),(543,435806883542358030672054009992),(547,12550774938),(548,106114214731921),(554,1121523865061171383),(556,117657945710681),(561,102816283852946),(567,16107839632),(568,117112015749264),(570,1139543762806636745),(571,16980541681),(572,34759975017706601956188174),(573,508966138500882520),(574,564566249851307184059699069068),(579,138554707198038),(580,71635238106271946609098888),(586,14564352151),(595,9298253519815964197066),(597,12885844032),(598,12617969311018801094687),(602,1121530463943147702),(603,74961592138866218084008086),(608,74962255955889908493967391),(614,626471110940523609084204081326),(616,8966189603542179037319),(619,4464580488031405129753),(625,1116942189973676087),(640,139104933011697),(649,16912711773),(650,123315045737123898500644930),(651,3431504269258613014542),(654,5111761486653190250020703652462639),(655,6774572422831445352316657853841474),(660,16913244316),(661,1585329197751664657),(663,869295894964707473),(670,136355885244595),(672,16242229475),(673,4316799350066922192914),(684,106114483200145),(695,133606502359261),(698,133603213639863),(699,2434149150677748454006948261855266),(700,72846562308902719162286256),(702,594245071879327059109264850984),(711,1117024664621465800),(712,16107651184),(713,1080992019110232232),(714,614091106047893552814687387848),(715,74962256325246109491724454),(720,136353804386393),(730,1974494),(739,1026923531458666664),(741,1135039063399170220),(753,136902150955161),(754,684613670324084766),(762,34760786746512239737110615),(773,13872496542212319518776),(774,1094477526137757862),(775,139104933011692),(776,20605407258874308076646580062158987298),(783,9664159760),(785,8228090128972368904348),(786,1117027414004564148),(787,15939572200086308519950),(788,4169450602750603173935),(789,1135043461982617780),(791,124523824041332732282282032),(799,132506319282349),(825,14351864145614343323654),(826,1121521114201645228),(827,14499438098204019736582),(828,14315123789751604543522),(829,130857722667147),(830,14942159955973048975366),(831,15089733908562725388294),(832,15089887040847405711394),(833,1896113853172211750),(834,3023169),(835,3514655),(836,3547439),(837,9298275989426595913817),(839,139104933011629),(840,2515266397298923036788905084207132),(841,837701418608730139),(842,1135043455740551257),(843,3481873),(844,3514641),(845,3547409),(846,3318037),(847,1616818107568144398),(849,3449113),(850,3514649),(851,3547417),(852,102815814008966),(853,73451025209694036388372614),(854,3547421),(855,1585335794821365789),(856,12987624852550708895836),(859,1121530462063755417),(860,102815948292235),(861,14647165183078376472610),(862,1004405532986228875),(863,65288783485260751829147798),(864,1288131758479065135),(865,9187573050975391776947),(866,783706608773414958),(867,344405636829295382720241864241839759286303),(869,3186987),(872,9298276039463368351927),(874,3481903),(876,34155991687194967395319822),(877,3186995),(878,963869287847886934),(880,3383607),(881,105557411618831),(884,3547447),(885,14315123807345938333762),(886,569521333742904006832356163752),(887,106115221545129),(888,80273610948675),(893,3547457),(894,3187015),(895,16912179230),(896,3252579),(897,14647165200672710262850),(898,1139534965505482925),(899,360328654200455182),(900,15052993570294320398402),(901,80273610948638),(903,931005871798895159290219675704),(904,3187019),(907,360326455177199633),(909,436897547735842830),(910,3514703),(912,193521630584920),(913,1121530461929537689),(914,188572754477144),(916,3514711),(918,133603213631515),(919,4665518767835369038365595478114449),(920,136902151168176),(921,139104396050640),(922,1035908187906162790),(926,74962293209726508034818248),(927,8929066391127203037275),(929,1080944184179867760),(930,1004401684494221450),(933,436899746356125713),(934,2941263),(935,1400676115538296870),(938,3579078221848289452046),(939,1071983720075239593),(940,500916249596007452038377671161135122415682),(942,8892326045160135958683),(944,1116972981198831736),(947,36574175493948579860906031),(948,869295345208991904),(951,71939646596776408078729384),(952,1819518576525467666),(953,91284893901607603404111910),(957,837755296490446875),(961,837771247530205330),(962,126457260597391),(963,1026919683100868776),(964,1085492868750647441),(968,1080943078694838302),(969,8892402621749313249456),(970,76471679376112044857458838),(974,138544975421470),(978,130875075058983176161673230),(979,13024536325409823449135),(988,684627416971264024),(989,73450729886136926427529384),(997,810742502202212376),(1003,614090802930580533175592017950),(1004,12987642871347265273953),(1005,4169450593402942357552),(1006,1121521666105204940),(1010,7896048723000072126550),(1021,282270278373146871828672757766),(1022,4665518767835295246884051543752854),(1037,9187550532427432255689),(1038,968389381894357081),(1040,819735405792378934),(1042,837749804301860922),(1044,864771402066083904),(1045,8597218688323234226386),(1047,9334921798841869369497),(1049,80273610948698),(1050,80273610948704),(1051,1950089428668399638),(1053,29319808829440772280672285),(1055,5132063720829920483788770644697288),(1057,133605831188693),(1059,1135006073687965820),(1060,71937986169105902001897518),(1061,1121529913381937353),(1067,8781695141208057913558),(1068,76473745663680668939780273),(1069,75264524673638464094666928),(1071,1914087023150120998),(1073,1121521666105114777),(1081,8412544060560386654376),(1096,16241868891),(1117,1080963428250927248),(1135,102258474082319),(1142,75264524430413293931511944),(1159,16913416378),(1161,783705507583754289),(1162,1639378441399271468),(1163,8855301942176215605295),(1164,1504264404458881094),(1165,1026940026280878284),(1166,11142049619144025038865),(1167,3383655),(1168,3383583),(1169,9335174031759029764248),(1170,176473696845846),(1171,299601136580997818180438376462),(1172,9150422796067433340955),(1173,1117019159009239136),(1174,1117019161626460249),(1175,69518842983037269615321177),(1176,1445681871819456526),(1177,1117024659184681049),(1178,9335147006864207274188),(1179,238048629948464),(1180,2941215),(1181,157784281120816),(1182,12550815771),(1183,3449209),(1184,1445722007819452472),(1185,4464634540573453647920),(1186,1697919189174255696),(1187,133606233923782),(1188,1026940026482163865),(1189,3383599),(1190,2064570),(1191,76473745663680668939780263),(1192,4464580493531446706232),(1193,36574175471427284195803161),(1194,4464634536726706651192),(1195,13872496542763753201752),(1196,5718927562596719779854),(1197,4169401058203879596054),(1198,1982650),(1199,1896081971361808440),(1200,1080943081916342302),(1201,3481959),(1202,824256599686439062),(1203,100617260703894),(1204,1116998270905163831),(1205,74962367014717751138255046),(1206,1026940026280878283),(1207,3023183),(1208,3547423),(1209,828762948898070675),(1210,4464634540575601393744),(1211,307042076661049923723839471650),(1212,102816082608270),(1213,11142297321521979711530),(1214,12550619179),(1215,4929214862666153399429579972903080),(1216,9335147008512400974026),(1217,3023151),(1218,12550750235),(1219,1441214007528063023),(1220,1080949679992873053),(1221,1292558934397468686),(1222,68916963040788673358667911),(1223,1085473625350676640),(1224,1094477525801844870),(1225,11437526296992653131814),(1226,1818799),(1227,6125765600774349289303252488413208),(1228,8523395679932774531207),(1229,72846562326922064265871494),(1230,129754184671371),(1231,132502896615563),(1232,166578092195854),(1233,12483272800),(1234,1364693503376089102),(1235,1288059732078305294),(1236,837771247731761298),(1237,139104596893867),(1238,725165861937872960),(1239,102816082534539),(1240,1121523864993988761),(1241,1139547611231568050),(1242,2398346971950243561486),(1243,7121285487298574753916),(1244,963850593868234838),(1245,3514721),(1246,4169401060404111015983),(1247,176478126571600),(1248,3481935),(1249,11142914363602015477798),(1250,2951812344557387202574),(1251,3449143),(1252,157786428899408),(1253,5903611203607747166289),(1254,16912957498),(1255,707150362641645626),(1256,29319845686888028321480733),(1257,508966138500882524),(1259,1139531664957218976),(1260,3579082729848245289008),(1261,1445681871819423758),(1262,139104932995265),(1263,2072805),(1264,170978420654128),(1265,2398324453952576495638),(1266,1292563332980850710),(1267,1292563883072208918),(1268,599232499111769452597506064552),(1269,3449175),(1270,2810143),(1271,3247018808625449877526),(1272,3383639),(1273,133605831123122),(1274,1292595222442278960),(1275,3209985700644520189978),(1276,1035929630799093894),(1277,1891538234929102862),(1278,3247018815225808371782),(1279,106114617548960),(1280,9150548936445525671993),(1281,1117010367546597430),(1282,29319845718421472788291606),(1283,9187573042176412975271),(1284,12987624804171660402780),(1285,1139547611231617208),(1286,869297544769192109),(1287,102816283844747),(1288,12550815883),(1289,16911818767),(1290,1589797059895279630),(1291,824241204979908742),(1292,1071959527463968934),(1293,129755929600175),(1294,132504104665263),(1295,1139547611231699122),(1296,133606502359210),(1297,2398346971951317434382),(1298,3383631),(1299,2892111),(1300,130857723248844),(1301,12483493912),(1302,72543444887797788655738902),(1303,1139547611231748312),(1304,2744607),(1305,1360166255524700202),(1306,2941271),(1307,132504104575136),(1308,3247018808625449869326),(1309,9335174029561080512725),(1310,8929246549407895470222),(1311,13208413754460270542886),(1312,2398328957551734079502),(1314,85768349671451),(1315,16309330130),(1316,1771099121151404851214),(1317,1035923583082487942),(1318,614091106047893552814687125672),(1319,842273747780124806),(1320,869295894763405457),(1321,842274297670213779),(1322,1085498366644265136),(1323,3481969),(1324,1071986465096032395),(1325,8191327264457543041159),(1326,1135039063399211180),(1327,9335137990867450216649),(1328,1441187618644942865),(1329,6494024117452704669832),(1330,7084382987553988771984),(1331,1035929631336022183),(1332,1035927975893524519),(1333,12550750259),(1334,12549775403),(1335,102816753819802),(1336,16241590296),(1337,12483739702),(1338,2028448957264014187361744988487686),(1339,2028404384168011861222355525255174),(1340,1693488165703065656),(1341,13872496542762679066649),(1342,16308289566),(1343,132504104665257),(1344,2064443),(1345,76473487400230596342374552),(1346,13208332681418425950255),(1347,16979501165),(1348,130857051578507),(1349,72544035116048652641230873),(1350,36574175471427284732608529),(1351,11806461178466844139537),(1352,133057014005819),(1353,1103515514603790506),(1354,8781546492180361756807),(1355,1080990361923018823),(1356,1071959527463968910),(1357,16980344949),(1358,139104597450972),(1359,864757652734271518),(1360,1360165705768886314),(1361,1117027414004408500),(1362,34154552728568326877552662),(1363,2398346976349900914710),(1364,139102986346675),(1365,111225640025575111036100625),(1366,1139540463399346376),(1367,132504104444049),(1368,72540862276068524354166806),(1369,1612416766616289350),(1370,1657454966879428688),(1371,626472924476817994559859818664),(1372,1080959577744744497),(1373,8855301948225745174700),(1374,1139543212178481356),(1375,9335137999664281157777),(1376,3449191),(1377,999917328870465671),(1378,68916963067816319242567830),(1379,1982560),(1380,5132051341429527657004321352548553),(1381,69519986937908557633470598),(1382,8486326530506415587462),(1384,9150454355355659141272),(1385,1049464071731683532),(1386,8539496118570289373311757392994342),(1387,1094477526070509718),(1388,1094477526070542490),(1389,1855545175863590960),(1390,125359158403281),(1391,508963939007823920),(1392,133603213631642),(1393,16175128798),(1394,1585320401323089945),(1395,1121530462063894697),(1396,136905573990569),(1397,999917328870744214),(1398,6715398548333900587023),(1399,12987588777571517210712),(1400,16107044923),(1401,8154384215269987958920),(1402,1094505566838562986),(1403,16242311280),(1404,3579082729845963309078),(1405,1094498968359362743),(1406,106115221364881),(1407,1080949678986207313),(1408,134156727935186),(1409,170976138674190),(1410,2066283061724846407694),(1411,1441220604597829661),(1412,16980345005),(1413,8892402629997260972201),(1414,3579064714900986707990),(1415,106115221397657),(1416,9187577558973266985127),(1418,134702725243050),(1419,157786428866640),(1420,3579064711049407315982),(1421,436897544447148049),(1422,1099011914909311159),(1423,8486502191785355919560),(1424,1657386792527863856),(1425,130307363135666),(1426,1914091971287842864),(1427,12988012083499487592462),(1428,12550643851),(1429,34156139369260889183813712),(1430,12550619275),(1431,100616656593031),(1432,106115221545133),(1433,2066283061724846440470),(1434,8929264565456276480169),(1435,1094477526070411403),(1436,3247018808627060531226),(1437,3247018815222519611406),(1438,3579064711049407315990),(1439,1139541013155184840),(1440,1657386792527921249),(1441,193521630584924),(1442,8892402627248079167657),(1443,69521204589670402100478086),(1444,193522167455817),(1445,1121502422369616022),(1446,626472924366146514227314466984),(1447,9298276039463033012434),(1448,16912859182),(1449,1288077325875011610),(1450,623996742240588306150480822446),(1451,1094477525802115206),(1452,8486331036855090659496),(1453,67103352950441142543122578),(1454,2515308503280075497729613917339700),(1455,13208413754460270772294),(1456,9187550532427432263849),(1457,1139547611231781084),(1458,1121529913046130869),(1459,8117346603139205382289),(1460,1892574),(1461,8966194095595055407275),(1462,8966189604093008986312),(1463,1071953480082833547),(1464,75264598406563314047271062),(1465,1139544311555645621),(1466,616567590035877197583085789335),(1467,9335147005764091469994),(1468,1139536064882999453),(1469,133603213615274),(1470,139104932823221),(1471,157232243359761),(1472,106695894908255478787735566),(1473,8191327264458147258515),(1474,101167352135815),(1475,96218408665227),(1476,1121530462130938039),(1477,16980541613),(1478,36574175471422335386845231),(1479,7121276478999942758446),(1480,238046347968526),(1481,134702725242923),(1482,508947441903681553),(1483,10470252679),(1484,1089973926376145066),(1485,292766414593712159),(1486,8117508750867732578449),(1487,911224823001645758592762781710),(1488,999917324843294791),(1489,1117025214175502509),(1490,133056746307754),(1491,12952477745),(1492,999917878962077719),(1493,12618009843415447429145),(1494,8781442908838840983698),(1495,1139543212849643724),(1496,13873091075089707499576),(1497,40380148437379194891215309930411253894),(1498,4169432579004432842800),(1499,106115154288793),(1500,999917328870269063),(1501,1071986468854669517),(1502,4929175243749229882290413921181848),(1503,842273746773524627),(1504,16979435613),(1505,9335174031209273950360),(1506,8892402629994106716329),(1507,235852828254300),(1508,1121529912375042229),(1509,1040437629076381743),(1510,34349391983192909070833691958862412966622522867746),(1511,1094507216106086601),(1512,8966144543354501931158),(1513,132504104468625),(1514,3800425643782212624398),(1515,8929061902373466046630),(1516,1085498367919333575),(1517,1085498367919333552),(1518,1121523315305275561),(1520,76171477315283916290687186),(1521,1121529913046163637),(1522,133606502359242),(1523,1139547061408899245),(1524,1139544311555875029),(1525,9335137993064527020204),(1526,16241918016),(1527,1139544311555596466),(1529,79172421288017),(1530,4464548965583463874585),(1531,1139547611097399465),(1532,132506990485680),(1533,1071983720075436198),(1534,16980517084),(1535,1589832798117167152),(1536,121509726724252),(1537,1360178899841269774),(1538,12550815917),(1539,133603213631661),(1540,7896017208799139078230),(1541,157240564899854),(1542,1288059732078313497),(1543,1121529911972421813),(1544,139104933011682),(1545,1288077325875011598),(1546,106115221397649),(1548,1026942225639629000),(1549,7121285473553404272764),(1550,8966117537701804040339),(1551,1121529913046393045),(1552,16616688715106468934918845048620662790),(1553,194068164837424),(1555,3800425643783286415385),(1557,1585333595798167632),(1559,1121523315305160857),(1560,1067478470241165512),(1563,34760196396652087829258262),(1564,1094477524124123270),(1565,1139547609419415733),(1566,2066283061724846432270),(1567,139104530170037),(1568,102266662387880),(1569,4169450602750334599185),(1570,4169432588351825379376),(1571,16242098262),(1572,931005870027791519697861410912),(1573,1040432681274515591),(1574,247605539200120032794440384522),(1575,102816082509963),(1576,1116992773347090489),(1577,16912613392),(1578,102816284008602),(1581,1071953480082661515),(1582,96723363809133160428929071),(1583,123615100291544634567647238),(1584,1135009369000501275),(1585,138553297895633),(1586,76171292622637906039029932),(1587,76171292753246693547761838),(1588,8412557571358731862170),(1589,133605831155925),(1590,8781442908838773792903),(1591,12550791322),(1592,586850075887736166076705276042),(1593,8781695141208057569449),(1594,1022435325195247754),(1595,508960090112999438),(1596,106115020095641),(1597,106114483224721),(1598,1135013221251162159),(1599,8117409653533988520083),(1600,1135040159085330600),(1601,1049465169229701254),(1602,1040428282691272873),(1603,12550750355),(1604,1288079523287638030),(1605,100617327452256),(1606,1896072624640639014),(1607,1103514961828012178),(1608,1089950282312065105),(1609,8191327264457341853834),(1610,837768498281513018),(1611,1950085030084952078),(1613,6899861494274374975636),(1614,8781690611767021273263),(1615,8966135548799832473746),(1616,8486502191235264069766),(1617,1896081971361939512),(1618,16616688737389691836617105506075492358),(1619,1040432681274695830),(1620,4827778040735130712100415426609286),(1621,71939609680754869359984774),(1622,1117024664419115104),(1623,589329282504820461436558229638),(1624,4169401058205691666463),(1625,11142297321521979711502),(1626,65289336892081614470955143),(1627,3209985700644520189966),(1628,1612398074918617126),(1629,8523422700980582056135),(1630,132506722107568),(1631,139104597213340),(1632,15369437304),(1633,132504104665261),(1634,1504264404458881038),(1635,76472675432724834878128272),(1636,9335169525410422022298),(1637,1071983720074961031),(1638,1035927976296177703),(1640,9335174031210079281335),(1641,7674638245172531814415),(1642,9664061455),(1643,117653515919375),(1644,16913006656),(1645,2064480),(1646,2064414),(1647,1504258906229702670),(1648,1089970077414260850),(1649,1657386792259026961),(1650,16107151472),(1651,16913399920),(1652,12885925952),(1653,68915892971992665942253714),(1654,9298276039463032750258),(1655,138550679658550),(1656,16912924726),(1657,16913317990),(1659,71939498793112749145948328),(1660,98967590600734),(1661,1071959527463968938),(1662,1071959527463968941),(1663,133055739748507),(1665,1139547061408858292),(1667,1071980968007803050),(1668,8892118868581959295122),(1669,76171477315281164759933111),(1670,1085464278964977830),(1672,4464634536726975152184),(1673,1116998273120755879),(1674,8966189603542111928454),(1675,1094505566838505638),(1676,1035945574924869696),(1677,1094505566905884838),(1678,1026919682631073959),(1679,1071958427885191337),(1680,1860043827621675046),(1682,121510397894802),(1683,9335169526511208620205),(1684,1139541562776576173),(1685,1139541562776477869),(1686,139103388950701),(1687,102816753819818),(1689,1116976276981891161),(1690,36574175471427282584936465),(1691,837755298839748666),(1692,139104396050608),(1693,73450730043779953600913542),(1694,16980345037),(1695,124257364729994),(1697,138548934877277),(1698,869297544567840928),(1699,1121502421899878560),(1700,36574175493945280184918033),(1702,1071953480082710663),(1703,1004399485672153223),(1704,71939314343690258917744806),(1705,1121528814205984944),(1708,132506319184045),(1711,8744797145060078903469),(1712,13577348635934797389872),(1713,111225640025577860217970735),(1715,134705611301043),(1716,139102986543277),(1717,1982494),(1718,132506990543024),(1719,1523742),(1720,139104932954293),(1721,1139547611097038878),(1722,8892294512816187121750),(1723,136902151110825),(1724,8228225256203448934566),(1725,238056146214968),(1726,8117409660680814100507),(1727,133606166700233),(1729,15503081502),(1731,5050775606442694630595751628365863),(1732,1071984816164249742),(1733,15503966383),(1734,139104865894573),(1735,134702725243055),(1736,1080963972637270070),(1737,918845935957803149),(1738,65288783476248604570755208),(1739,75263159357832243644145800),(1740,119311374590104),(1741,3568255358670103675185909797356260992454246429),(1742,1134986279256858705),(1744,106115154485424),(1746,68613661539609205741576364),(1748,14027415690),(1749,130857253486796),(1751,1949925),(1753,132507124932784),(1754,614091105974070521880817033383),(1755,75264635363083714307678358),(1757,197367706468366),(1759,9298276032309361516649),(1760,9298240007917234651306),(1761,9150675058121249792105),(1762,36574175471427282383609873),(1764,130854434504879),(1765,85772310077578),(1766,819740354534367366),(1768,102816283811987),(1770,968375087236792473),(1771,139104395952301),(1773,130304678707373),(1774,73450729886136926427553966),(1775,124806650757288),(1776,8412557571359201657000),(1778,136902151102633),(1779,111612980969628),(1780,13872496542763753201720),(1781,12550799535),(1782,13023910282176974159889),(1783,123615100178952994481725446),(1784,1090001967546941610),(1786,68915893003520062491336849),(1787,133603213631658),(1788,842270998262898835),(1789,1094477526137757831),(1790,68915671629080378624761991),(1791,1094498966681591986),(1792,193520221224990),(1793,1139547057717436589),(1795,1090000864746487964),(1796,136903225057464),(1798,102816619511955),(1799,124258371362986),(1800,133054464344173),(1801,9298240007917234692266),(1803,968375087236792467),(1804,1040432681274720431),(1805,69823878640316744065187990),(1808,616567892008974100318041473176),(1809,824254950418882710),(1810,102816082665619),(1811,1026919682631098536),(1816,1616818657659502606),(1817,85765866643483),(1818,1288115259294605326),(1820,139104396001450),(1822,1139547611231748280),(1824,963870386016215063),(1825,98967590600800),(1826,66498447125093785481150608),(1827,27505239328232134907518990),(1829,31131869213123432016953358),(1830,569508638730345755353794609199),(1831,9150620988537844391975),(1832,194066956673046),(1833,4169401060402902851606),(1834,1504242962169978911),(1835,11437373169657520111647),(1837,6442835983),(1838,1360181098931675174),(1839,157233317142554),(1840,1441214007528095791),(1842,68915671629080378624622727),(1843,1135039063398908045),(1844,1121502422369714342),(1845,968367938397724810),(1847,1139540460647669941),(1848,216198623187427350),(1849,157233317142550),(1850,16913416288),(1851,2398328957001978265617),(1852,16711983320),(1853,837769598330101899),(1854,4868293345967603203088656224075916),(1855,106114617442449),(1856,71937986182620551457398954),(1857,1099011913835569335),(1858,1116988926331912283),(1859,1441218405574606873),(1860,7895990152011029422129),(1861,102816485163155),(1863,1825580289944846965891783660290054),(1864,76473598089726430063394982),(1865,792356586439530737681744535600),(1866,117570471193471488694116358),(1868,8892294512816187367510),(1869,64684172933940255078326358),(1871,1094498968627724434),(1872,1035927981732978822),(1873,64684652625860011387723862),(1874,16175055023),(1875,106115020071065),(1876,1094477524325580934),(1877,1071953480082866215),(1878,1121529912375124149),(1879,117570471175457090184601610),(1880,1085473625216540847),(1881,1139543212379472041),(1883,11843949168156174057520),(1884,963832448436281361),(1885,14362820694),(1886,1094505566838530214),(1888,10552501459652729626650),(1890,121510196510876),(1891,1049465169229701263),(1892,138554572750960),(1893,1860019085119840278),(1895,1139541012214841430),(1896,139102986641621),(1897,139104933011676),(1900,1139543209292464297),(1901,4464621029226963206169),(1902,3579082725447916797969),(1903,1753263),(1904,4169401060401829068822),(1909,14906581562903059292198),(1912,136902151151776),(1914,963865983540518927),(1915,122406174417886809864421391),(1916,1616922565938053217),(1918,139104395854000),(1919,963870386016665623),(1920,1292559484488859662),(1921,130855441146029),(1922,139104060121269),(1924,64684283546847403920375894),(1925,9335174031210213474461),(1926,1288079525166833695),(1929,1441218405574606903),(1930,8117382631936224346265),(1931,1982589),(1932,828762946549137542),(1934,12214837302),(1935,16644022392),(1936,16913465464),(1937,68915671624575129729958038),(1938,9298239962829606625341),(1939,1734183115005848895502),(1941,11289970354952994185234),(1942,188022327369750),(1943,130845172359183),(1944,1071969424813433002),(1946,6789090952341407989849),(1947,13208332681419566800943),(1948,75264524673636262722601129),(1949,65288783422201560281809041),(1950,1121529912039489715),(1951,2064626),(1952,1071969424813547693),(1954,1585333595798208599),(1955,131951059804241),(1957,9335079442970366541992),(1959,3579078226246335963158),(1960,138550747488352),(1961,995398333932773533),(1962,26296165934664916056399886),(1963,9187577548526832779416),(1965,8781492448434943303822),(1966,8412670170694258139277),(1967,100059182391311),(1968,6604722588596890099850),(1969,10552501480547879870495),(1970,819738700904062999),(1971,133051108532248),(1972,1288077325338140697),(1973,8781474434036165386382),(1975,1139547609419391129),(1977,9187577551825501847724),(1980,136126905203972540194504757103782497804303),(1986,9039899958162292932664),(1988,9187564045974891733137),(1989,8707890146113576337576),(1993,1292595222710853680),(1994,10588940064447313485871),(1995,9334561461385602465839),(1996,13577312604388260847663),(2001,16980418716),(2002,1134986277444886544),(2003,4169432588352093691951),(2005,134702188167317)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570227 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9b43ea8c671ecd 0x18c01f83a700ce 0x11542e684c08287 0xc8411083bb028a) (w 0x18343dd8ddd0ce2 0xe9c033826d05ca 0x50c1a98b0f1796 0x15921f5cf3f00c6)) (q (w 0x134c5584507844e 0x42c2e681af0a3a 0x377433883210776 0xe9c033826d05ca) (w 0xd4c5878bcb07d6 0x50e79f80630286 0xeca1f5c9a104e9 0x92478c451d8356))) (q (q (w 0x2fbc5068e268a93 0x18346fb8ddd0ac2 0xed44ef867105ca 0x19ac0c3838e8abb) (w 0x2a0c162808304be 0xedc0d883b50aba 0x115426786c68acf 0x122cec0630286)) (q (w 0x19440f4806501be 0x9dc4cb81a3034a 0x2aac3b6868912e2 0x2f2c3e6859d0fa6) (w 0xaec30687cf0fa2 0x2542b3821b044e 0x1f0c0d8878b02f6 0xe9c033826d0f6e)))) (q (q (q (w 0xed41448377007e 0x7a60318143076e 0x19ac1c7850912b1 0x20c7a38cd504be) (w 0x19c1368ae3058a 0x18c0a183b5074e 0x277c66186ec8acf 0x20c12f8e068b3b)) (q (w 0x159c2ce82c50d8f 0xe9c033826d0aba 0x50c0f48b0f076a 0x2c944c4455d80c6) (w 0x57c17d81a30d6a 0x166c1c78f4719aa 0x51422a8d030b62 0xa2433887950216))) (q (q (w 0x74c0ea8b0f076e 0x7a410d860d044e 0x157415d83a700ce 0x7a60a18063076a) (w 0x8c40af80a707d5 0x37d42aec38b071a 0x277c1da828903d2 0x1f2a0f4c14300c6)) (q (w 0xd4c1aa83511c06 0xfc0a181e90696 0x312c527414380c6 0xae46fa8cf916b2) (w 0x6bc5288a530766 0x16720f4c353101e 0xece1da8ae30576 0x159e45d86c719f1))))) (q (q (q (q (w 0xedc22a81450f29 0x49c3ca445586a6 0x115440b856d0fae 0x20442b381d3044e) (w 0x2c3c1d988131796 0x15d40f48c7d076a 0x18c0a187b506a6 0xe9c033826d007e)) (q (w 0x1f3c26a88c6807f 0x15602a87be80c7 0x32c068840d00ad 0x3461348e6680af) (w 0x2d120a1c26d122d 0xc347b241e98b9e 0x94e2e98252881b 0x374222ac5d316d9))) (q (q (w 0x175c64e456781e2 0x16763378d508aeb 0x29320a7cb29029d 0x15142bb46c79b66) (w 0x1bb62a88e908aef 0x216a39fc73f1121 0x36cc2bc47759b66 0x1de60eb8f388af3)) (q (w 0x11c23dbc45d19bd 0x35243a144718796 0x4e3dc80130ec2 0x36823ddc2631c4d) (w 0xae43b447d79176 0x203e1a583b68ed3 0x235a3fec7fd0f29 0x23543d088db1556)))) (q (q (q (w 0x1ff64ef87fc90b7 0x2642f0896f19bd 0x2fcc470892b1123 0x1e8c136891316d2) (w 0x245e01f8e7491f3 0x1b446328bbd16b1 0x193c6458887180e 0xfc48b826d11d2)) (q (w 0x238c4898a488da3 0xc7c2da810b03c2 0x1e8c04a8c8b0642 0x23a43688353035e) (w 0x1b4601f826d1016 0x202a48bc3dd1119 0x11e44674959807e 0x239445f85a10f92))) (q (q (w 0x17741c3876c88f3 0x238c681892b0b62 0xed41d982891176 0x1e8c04a847906a6) (w 0xe1e368803f04da 0x6bc2d08c270f91 0x25645b488e1070e 0x221a1c3c03f117e)) (q (w 0xfc47283870ca6 0xece5b488e0870f 0x22fc2d08a390f91 0x1fac0b2871688f3) (w 0x6bc4d687a317e6 0x29c1ee888708f2 0x2da41d988e3099a 0xe9c13688bf0b6a)))))) (q (q (q (q (q (w 0xe1c3388959007e 0x187c3cc41658da2 0x11e601f8ac6870f 0x283450381451779) (w 0x18345b48b590642 0x23a44d1835505ca 0xfc0b2847904da 0x187c0b08bc28c3f)) (q (w 0x5860b2835508f2 0x7120b2c9c119bd 0xe3c1c58c8702ee 0xc7c10d8b5888f3) (w 0x1b466f0838a8c3f 0x277c68185bf0f76 0x28dc4c78e4292b3 0x262679688ac92df))) (q (q (w 0x238c72182b311f1 0x22443d148f9917e 0x238c1d9892b17e6 0x1da41dd8289117e) (w 0x2da40b0803f06a2 0xfc47c83b88767 0x25bc1d98161101e 0x5860b0803f101e)) (q (w 0xece0f685d51431 0xeee0fd85d70b2d 0x1da644184d3110d 0x2332441c9950091) (w 0x221a448c8e909a6 0x18c247cc89312a2 0x24fc05c8633026a 0x338c3b687650d36)))) (q (q (q (w 0xa543d4413588be 0xfc66d469b91fe 0x15b409a476596a2 0x25461eb8ba8826b) (w 0x2cd23b2c9950ec9 0xa9c2ba496f86a2 0x584024457586a2 0x2ca4009883482c3)) (q (w 0x1f5c68185b10362 0x49c09581290e5e 0x277c14483b10f2a 0x4e3b281611b1a) (w 0xed46d083510119 0x4e3b28d8d0026 0x203c1db835112b1 0x19c2009c7650026))) (q (q (w 0x16d43b28013099a 0x2362b6847a8027 0xf1a009c9950025 0x4d43c74161807e) (w 0x204c40b88110f6a 0x223432a88d4826b 0x5860b080488e5f 0x1e1c30140138026)) (q (w 0x2e2c3338ddf0a9e 0x33543c881348ecb 0x223c546888c826b 0x24c33f47919126) (w 0x202c546878e8127 0x134c4714795902e 0x33da3ebc909118e 0x1da4449495986a2))))) (q (q (q (q (w 0x4e4ca80128ed3 0x24e087810d0125 0x4a4c7cb310f0d 0xb8c70b401396d2) (w 0xc7c13d838a932f 0x268e11c8e269343 0x37024d0cde11341 0xd243c849ad84f6)) (q (w 0xb9c70b47918f32 0x281e0e18dc093ab 0x4a4302849f096d 0x12de2408c1d05ce) (w 0x1ee450cc3451719 0x28de39a88290e86 0x34c06780850365 0x29364dd87209487))) (q (q (w 0x24fc4c3820f0c6d 0x14e43a087390df6 0xb945658ad6841f 0x19c42ea8bb3149f) (w 0x1e9c3904a519e7e 0x294475d80491d92 0x2b323d3c9950b42 0x3372528c2e30252)) (q (w 0x14d43a089710342 0x2cdc0af81771a86 0x42c0248695146e 0xb942ea84b7159a) (w 0x1e9c0098f3f0ce2 0x27e45df47a7929a 0x285a4fcc11f14a6 0x19644ec4a37824e)))) (q (q (q (w 0x342c78c46598cb6 0x1e46fb4a53838e 0x27e45298a83966e 0x1e9c79f86710baa) (w 0x144461b47a7929a 0x2a361218df694a7 0x22644538a531135 0x12ac59b88a694a7)) (q (w 0x1f8c7a7889a8957 0x20a42558ab182ee 0x200c08587c109c2 0x4a454588988957) (w 0x1243e088030956 0x2a2e5278bec8957 0x17d444c44ab8956 0x2ca43f145f594a2))) (q (q (w 0x20a45588b3714a6 0x294e0858127023e 0x32c423d84171c21 0x228c2b688290492) (w 0x294c52788a70bea 0x228c02488030ada 0x20a61ab8f3a8beb 0x8f61c7823d18d1)) (q (w 0x134c44c81271515 0x12ae00984ab0bea 0x29c31789210349 0x1ed42fac29308b6) (w 0x42c5c68345114f 0x294c2fa881094a7 0xd145384a538216 0x116c1074a8b971a))))))) (q (q (q (q (q (q (w 0x293c54587cd068a 0x12ac024801314a6 0x293652686f8841f 0x240646a86511201) (w 0x229e08584e1114d 0x29c2268a250c5d 0xa4c3da8a5388b6 0x168426583d709c2)) (q (w 0x12410788a7099e 0x17d46b5420f8956 0xe3417181c2914f 0x27e478c4a8b871e) (w 0x2a2a558cb8d064e 0x37dc4534ac7965a 0x16c423d48a78216 0x1e403d856d174a))) (q (q (w 0x1e44538a4f1202 0x229e56384ab0092 0x20cc39f82e51d3d 0x49c08f81c702f2) (w 0x293c5588900823f 0x2b1c4538049023e 0x201a08fc20f0956 0x1cfe08581270bea)) (q (w 0xd5c35f88290369 0x1afe0938f08836b 0x16c452582330ecd 0x14f424d866d036a) (w 0x2b34263848519fe 0x1cfc5278901188e 0x124009800d02ee 0x285c5288c46836b)))) (q (q (q (w 0x2b1c0da86bf149e 0x1e9c08f84cf09a6 0xe9208fc20f0956 0x3a1c29a82ff02fe) (w 0x1bcc39b8635026e 0x2484145893f0d46 0x29c0d28a410d66 0x12432b810b1026)) (q (w 0x82c477883906ee 0x5fe1a288f1047a 0x5fc0daca4f15ed 0x22943d389330f9e) (w 0x204a0bfc11f0026 0x42c09387d7145a 0x2a2c08f817f036a 0x24cc09387d682ff))) (q (q (w 0x2bdc527810b1e9e 0x5dc40987f111ae 0x1d0c07781b4841f 0x47e08f817f041e) (w 0x42c13885f51add 0x5fe08f80490026 0x15b4149845b1889 0xf5c5298d6e836b)) (q (w 0x133c2698ebb0996 0x9c43978293036a 0x47c0bf80490026 0x3fc0d4815282ff) (w 0x1bcc4908e5e836b 0x1cdc4f88210841f 0x5fc08f85908423 0x11fc302411f932a))))) (q (q (q (q (w 0x2a342a08e0e82ff 0x1ee2119c07900f6 0x4cc1ba4485946e 0x121478c81cd03a2) (w 0x224c59b890c890b 0x316a24dc6550ca2 0x126c46d44ab8baa 0x195454588928937)) (q (w 0x126e08f849b11b6 0x224c29ec65511b5 0x5dc26088608beb 0x26544fc42338466) (w 0x44c3e982330ec2 0x236c24d88171196 0x265452846bf823e 0x205c35f82330ec2))) (q (q (w 0x47c2fa811f0936 0x1c22119c5b5023f 0x2944242449b8a1a 0x1cfe41f83d48d7f) (w 0x10823b0cbe717d5 0x7b414047a7886a 0x2a2a414c5d10556 0x14420a483f989e)) (q (w 0x6dc72240518b16 0x229e6bd874090c3 0x240607a80f70c0d 0x14924f8c49d163d) (w 0x28643da49f99086 0x88c4d14a179026 0x132a4d1c285050e 0x18640bf4a198076)))) (q (q (q (w 0x28b6240860682ff 0x153c2f44a3785ce 0xa4c4ed4a538a9a 0xa241404a8b930e) (w 0x10362068efe951b 0x264a558c2b51c4d 0x2b1e43b88ff03ce 0x165a0e7c1cf140d)) (q (w 0x73a503c1c1039a 0x89402941cf838e 0x3af2029c5ef082a 0x2b1c42e4acb83c2) (w 0x2b3e4b4886690bb 0x1b8c4518e4b10cd 0xc42654af79006 0x25c3d84b13806a))) (q (q (w 0x2cb62388c62964b 0x36aa59ac097134d 0xf2c2924b458a96 0xb9c0e14b518792) (w 0x11044fc4b598156 0x19c24fcc56f0a7e 0x117476e4b6d803a 0xaf415b80109753)) (q (w 0x1e4e21d87929767 0x2ef621d84410e79 0x2efe21a8f030f25 0xad41d882cf1bbd) (w 0x11043c985a70576 0x3c45a342cf8b9a 0x12041754bc38012 0x1e0e07887829797)))))) (q (q (q (q (q (w 0xb225efc35b1ba9 0x44472942c99cf2 0x180c1af8bca97cf 0x2e265c486450c02) (w 0x235a5e5c24b0b55 0xf944c64beb88b6 0x327c078860697e3 0x199a612c4c7182f)) (q (w 0x377c19285fb1abe 0x49c71181fb0776 0x682614c01d07e6 0x12f42b14c2d93ce) (w 0x19bc2a5854d148e 0x19bc1588bda8a9b 0x2f6e2db8bf8948f 0x14fc2208be90a4d))) (q (q (w 0x173439f4bf98ade 0x30061e48c008e7f 0xfb4048804315e5 0x42c4b884cb1c6a) (w 0x2b7c17d87410512 0x235c22d8b430ada 0x2fd41c387c70e7e 0x20241cc8e331752)) (q (w 0x236c44d87e911aa 0x149c1e8843b0caa 0x2fe46008b1f092e 0xdec54083770a12) (w 0x2fd632a88d28e7f 0x2b22619c45b1025 0x19e2564c5b70b9a 0xdfc74a83ab067a)))) (q (q (q (w 0xf7c265810b05f6 0x28a429d8b5f07ae 0x176c02485b10baa 0x295c149829d052e) (w 0x1cec56f86fb123e 0x2d0c2b687410e6e 0x202456488d708b6 0x20c446d889b11aa)) (q (w 0x2de432a88af11a2 0x2a04291850917ea 0x1cfe1bd873f16d2 0x1cf252dc12b14b5) (w 0x29da564c5b7155a 0xcf4051809d01b2 0x1ab41d58e350302 0xa7414b86fb12e2))) (q (q (w 0x2d0c4e882fb0e82 0x38cc56488d708b6 0x226c3f488090732 0x22bc468883111b6) (w 0x2fe47d185090caa 0x235a06ccc011502 0x1cec52b86551682 0x1e1c18181590d62)) (q (w 0x344c2b58413097e 0x251c58086030442 0x16c42df866317f6 0x15bc29f8bcf07c6) (w 0x2d1429083d50a12 0x1cfc06c85230cde 0x377a0c0ca8106f6 0x34cc29a43998c36))))) (q (q (q (q (w 0x24841588737003a 0xddc5d481a1070e 0x7452383868d5b 0x27644da8d33012e) (w 0xa241bb86ad06fe 0x42c49a84c88d5b 0x16dc5ed8bd90d5a 0x2452356c8090cde)) (q (w 0x68c2138c5f0ebe 0x155c1ef8f2f198a 0x16c4514853b0aaa 0x247c52b82971682) (w 0x1cec56f8971144a 0x2d0c2b687410e6e 0x235440486ad11ae 0x22bc41888db1136))) (q (q (w 0x2d141ea81810caa 0x19bc06c85230a42 0x195c284837b0e7e 0x2ef476240d99502) (w 0x16dc5234181963e 0x109e3098cbe87bf 0x26f444146ad892e 0xdec32a889b11ae)) (q (w 0x1ab45bc8587064e 0x282c2848b691056 0x36430986411cf2 0x1e0c4d946ad9502) (w 0x1a145a0473f897e 0x14041644685930e 0x184c6008bf90a03 0x2d042d889348ebf)))) (q (q (q (w 0x235c5a1873b14ae 0x19042b5837b0caa 0x161c20284c90c26 0x1cfc3af852316f2) (w 0x39e432086ad0cde 0x142406c86131416 0x3c9a06cca8106ee 0x36bc0c0437b8222)) (q (w 0x16dc2e6856f1802 0x132c01b8caa8303 0x174c29f83e317f6 0x216c4c189c28d5b) (w 0x116c4e486c08e7f 0x60432a88cf11ae 0x2a044ca80490a12 0x297c1ea418186ee))) (q (q (w 0x16dc2e68b45126a 0x75c2a887648d83 0x36ec5af478383ba 0x202446a80a708b6) (w 0x195446d88cf11ae 0x131461283d70a76 0x1ab436083770092 0x148c290878307aa)) (q (w 0x131654089950302 0x17e42ab8ef90ccd 0x26a46ca482b8a76 0x88c008485b85d6) (w 0x2fbc1dc83b70ab2 0x6ac027882b10b6 0x79c2b687c70e7e 0x202443688d517ce)))))))) (q (q (q (q (q (q (q (w 0x195446d88cf11ae 0xf5435684c50902 0x148c29086c10f06 0x265402485090302) (w 0x4c1bb8a8101b2 0x2fe4564418181b2 0x13166008a811f46 0x16c463c89ff1f15)) (q (w 0x1f1c5a081af0892 0x1e8439d811114ae 0x38cc5d48b4305f6 0x21b446a856d08b6) (w 0x236c46788d71012 0x14245fc8fa30caa 0x2f9c3e347839502 0x235c404886d1057))) (q (q (w 0x12400e8655119e 0x36428484c50f06 0xad41cc47838302 0x2f6c51486670576) (w 0x3b2c41b43998b6e 0x44419c87410e6e 0x233c46d87c70d62 0xd8c00848379012)) (q (w 0x6ac5878ea713fe 0x744154837906e 0x21b441b882b8092 0x195446788d71012) (w 0x148c5a28b790732 0x36454085090f06 0x233a3c1c1810cde 0x263c1904837807e)))) (q (q (q (w 0x49c1a983f31c46 0xcfc1a38a7690b7 0x43c4a9809d04b2 0x28ac71a85db021a) (w 0x2b7c42d897114ae 0x12417d87410e76 0x116c5a18e330ada 0x235c40488d5007e)) (q (w 0x234441888db119e 0x13145fc8655115e 0x2a041bb85091f46 0x2de212cc78301b2) (w 0xcfe2918b450732 0x60433780d91502 0x6b473f418184b2 0x14fc2ba83ba8733))) (q (q (w 0x2b7c1a382988777 0xf842b689531b8a 0x43c33b867d0e1a 0x694226816d02d2) (w 0x28943d0809716fe 0x1d0439b839912e2 0x116c29883ef0092 0x34cc3e38b79007e)) (q (w 0x236c46788d71012 0x22bc468883111a6 0x9645db81810caa 0x36428484a90f06) (w 0x2e2c6ef41819502 0x282c5748b8906be 0xddc06c81810c26 0x2fe45de40d99502))))) (q (q (q (q (w 0x2d1455e41819802 0x31441d742598b9a 0x2af429181808533 0x23542118bcc868f) (w 0x234432b8bf90a4e 0x24fc39d8a571062 0x142422d85310e72 0x2a1c59543ef919e)) (q (w 0x35fc46a856d12ae 0x1ce449f83ef16f2 0xd1c46b845b0a62 0x195446988db119e) (w 0x12742678a810a12 0xae46a343ef81b2 0x14c624e8cbe898b 0x3641f78a810c26))) (q (q (w 0x15d44ef8b788aeb 0x2a0406c83ef09d2 0x2c741728b5481b3 0x2b5c50c8a4e87df) (w 0x176e0b38c0c8aeb 0x252c22f829515b5 0x19de46b89c30f42 0x1c363e7833110ed)) (q (w 0x1e0e3d481e70f2d 0x204c43b8d8706f5 0x8e43c349358f9e 0x3d4c1c7895785be) (w 0x2e0c5ad4983830e 0x26a64d78c38931f 0x255e1c789570719 0x270e0ff812b15ad)))) (q (q (q (w 0x2b8403c81750385 0x12545b840799bee 0x27660ba81c693a3 0x175c1f481fd0ad1) (w 0x5d40e1838a83fb 0x26bc4d489ff9322 0x26be0bb89d89353 0x27fa4e1c9c300f1)) (q (w 0x44473949d982ee 0x21dc40987cf13ff 0xb944e88afa9433 0x14761b1851c93a3) (w 0x286a523c28919f5 0x17ba52fc441086a 0x70464180a9165a 0xaac686828303de))) (q (q (w 0x29de2ea8ba30f0e 0x23a46df8a4715bd 0xba453b864d19ce 0x1284741860505be) (w 0x297c2928b45092e 0x142412285d513f2 0xccc56a4a81929a 0x27c624b89f0950f)) (q (w 0x9e449382cd1349 0x24440f38819014e 0x1934455890510fa 0x110421a85ab0462) (w 0x2d444a689f10a4a 0x27e454080490b9a 0x2b560538c3c924f 0x21f440c87d518a2)))))) (q (q (q (q (q (w 0x1814166864d1156 0x2ef429284970942 0x2a040248927003a 0x1cf2493c9f916a2) (w 0x6b41c78b2d0b3e 0x181416f8ad1030e 0x149424b84a11086 0x249c2da8bbd003a)) (q (w 0x2d44540894d0a52 0x2d0c437492793f2 0x36fc56f4adb90ee 0x339c45588e90526) (w 0x249c4fc85090c9a 0x1f52596ca810092 0x23a443e881917ce 0x2b7a5b8c64d19ce))) (q (q (w 0x6ac1dc8b838512 0x20646df8be70faa 0x193467388e910fa 0x1244fc89270a12) (w 0x249e5408529165a 0xf4e1e883d30a49 0x13dc0f983f31bbd 0x1afc63a857515ae)) (q (w 0x1afe7a085ab0492 0x1afc596c5a31bed 0x14941f78441086a 0xfbe4fc8b5113e2) (w 0x1afe24b84a11d05 0xfac3a086b11015 0x57c0a18cd50f4a 0x7840198ae11cfa)))) (q (q (q (w 0x12fc1188a4f15ae 0x1245de8f410b56 0xfbc337801d1ea6 0xf4c5a885290a12) (w 0x10d422184410876 0x1afc5aa8e830a4a 0x2021f7c2e513f2 0x12041f78c0718ca)) (q (w 0xb9435f8b551d06 0x2a044fc83d3124e 0xa2472e4927929a 0x11042e687930b56) (w 0x79c43b4a81886a 0x17e41644b8991fe 0x2f1c36b4ba3963e 0x2e8c2d6823104e6))) (q (q (w 0xcc44de4bb78526 0x1f542768bb6978f 0x23a443e81e7178e 0x193467388ab120a) (w 0x110449385090b6a 0x253452f8049086a 0x2d444fc89f10a4a 0x2dc65b88048976f)) (q (w 0x2edc4ca85e30b6a 0x2ede49385290a12 0x260c6ef8d091935 0x303c3028ae905d2) (w 0x125c25184a11086 0x91452f85250fba 0x2ba471044a387a6 0x260e24b84a1181e))))) (q (q (q (q (w 0x389a49ec2df1279 0x303c16085ab1f12 0x2b742598f410882 0xb063378c190fba) (w 0x79c5e3c11113c5 0x21f440c87d50512 0x19343c988ab120a 0x12416089830a4a)) (q (w 0x2d4429484a3003a 0x2edc337894d07a6 0xb22160c92713f2 0x2d4429287dd0942) (w 0x745b84bcd87a6 0x25341608bcd14be 0x2edc4fc89270a12 0xaec7788dde8583))) (q (q (w 0x1e4c2d38f41059e 0x111a167c441086a 0x303c7b9475d8eba 0x149424b84a11086) (w 0xaec7c542cf859e 0x12cc2bc8441181e 0x1d7416787dd15ba 0x2dc2167c66f07a6)) (q (w 0x178c1678bcd14be 0x14245db82c1129a 0xb064fc89270a52 0x37721e9c5cd177d) (w 0x1e4c1e985a70cea 0x297c21a84410b9a 0x4ac35485ac87a7 0x15e62ba8ba3183a)))) (q (q (q (w 0x19c42bc8b2d13a1 0x297c21a844116a2 0xb0435f852507a6 0x15222bcc92713f2) (w 0x3d0433a8dfb132e 0x15e433785a70b56 0x1afc2928441086a 0xb061608927129a)) (q (w 0x2ef442989bd11ad 0x14244f8852514be 0x226c06c888511a6 0xb0446789f916a2) (w 0x15e61228a768a93 0x740538c3d0f8d 0xb7c174857910a6 0x125c2508605059a))) (q (q (w 0x21b44698bbd0a4a 0x3aaa354c9f916a2 0x214c1448a87048a 0x2d0c4de8bb50e72) (w 0x1aa446b845b0ada 0x23542a4866f1012 0x226c19989f9119e 0x21b406c88850a12)) (q (w 0x422a4c2c111b6 0x156457e83631d4e 0x79c5f3873f0f8e 0x26542da885311ae) (w 0xc9c61e46a991aa 0x214c1da87c7014e 0x1e1c2bc82bb0a3a 0x181416682df05d2))))))) (q (q (q (q (q (q (w 0x1d7429284970942 0x2d4443688d3177a 0x2e0c6f5451d93f2 0x147446b856d1056) (w 0x27e446788d50d52 0x14a428485491012 0x236c43680d9110a 0x1a7c2ab451d8582)) (q (w 0x14ec2b58c8c8a93 0x2a042d385e90da6 0x10d4220843b0b9a 0x18a432f8a228877) (w 0x226c1498809014e 0x15e421d88d68af3 0x142452f885303ce 0x128c00e443b910a))) (q (q (w 0x1f744f88bcd1306 0x233c46a843b0a4a 0x234c2948b5113f2 0x21b406c888511ba) (w 0x2f3221dc51d0582 0x16d2251ca5f0946 0x214c5f388d7059e 0x1f1c4fc88cf0946)) (q (w 0x147421d85e31012 0x2214294850910da 0x1dca167c0d90582 0x1aec34481e10d9a) (w 0xcec3a085b30c1a 0x2d0c31483270682 0x235a1a0c293137a 0x2f7c3e3834107a6)))) (q (q (q (w 0x2344284889b07de 0x233c17288dd1062 0x149452f885313f2 0x36444282cf0d7e) (w 0x297c429803f0582 0xb3c35f88cf0a4a 0xb0606c82c1110a 0x366a167cbe70f7d)) (q (w 0xa7426c84dd0df6 0x2b7c47c8741052e 0x604447856d1686 0x208c44585090846) (w 0x1f8444988811112 0xb045fc888d110e 0x15b44e9434181b2 0x199c2d885b7111e))) (q (q (w 0x22341a085270942 0x221c160850917f2 0x224c432887f0666 0x15ac4e9434181b2) (w 0x2f3c2d88947111e 0x2de4284856f07c6 0xf4e16080d91116 0xfbe38782fd0749)) (q (w 0xa7437d893f0756 0x2b7c3a08739052e 0x16d4447856d1686 0xccc44488230cae) (w 0x5ec449886510fe 0xf4c1608509111a 0x10ee06c88870682 0xd243cc83df0039))))) (q (q (q (q (w 0x26ec29b853508ba 0x2f6c14483af0df2 0x2b2c38743df910e 0xe9417a82fd0622) (w 0xebc1d58297053a 0x1ce437d86e9127e 0xf7c4478b430e82 0x5ec5bc843b0cde)) (q (w 0x142443f83330682 0x208c44582c10cae 0x221c44988651112 0x237c3aa434181b2) (w 0x604447845b1002 0x27c44ca85270092 0x300444388851116 0x3641608bf90fc2))) (q (q (w 0x16dc55685948877 0xb045fc8c011116 0x128e06c843b0cde 0x45c48f867d1dd5) (w 0x1cdc04e80a31e5e 0x2d0c3aa82fb15be 0x128c447845b0ada 0x10ec337880102ce)) (q (w 0x14243f08bf9111a 0x221441182c10be2 0x221c44988651102 0x35fc356443b81b2) (w 0x2d0c0858b808947 0x13ac28ec45b1ca6 0x200446f8be70f7e 0x26543608049111e)))) (q (q (q (w 0x148c44388650a12 0x3644458b790a42 0x2ea2292c2c10876 0xb3a294c74b0a0a) (w 0x1e641cc8049003a 0xcfc400888f0a52 0xd0421d85250cde 0x219444282c10a12)) (q (w 0x1402167c0d9110e 0xd063098c010a62 0x161c2d889d3111d 0x282c3208f050ad6) (w 0x1a3c3ee8ae71bbe 0x14241a0852316f2 0x304430988871116 0x14c4164434181da))) (q (q (w 0x3641a082ce8877 0x279c73942cf8582 0x140635186f48683 0x29d2292c1111e9d) (w 0x29404f80e109b2 0x264c18a85710a6a 0x1b8454389bb04ee 0x1bcc37a86f91296)) (q (w 0x27e19981e7075e 0x2a1a052cbf90581 0x15e637a85718ada 0x15f22d9c1110681) (w 0x14d4187839b09b2 0xc3e37a87390756 0xfb40178b1315e5 0x150c31a439b8996)))))) (q (q (q (q (q (w 0x42c070839b099e 0x24fc4e38ac7062a 0x50c147828b061e 0xccc0f3809f0512) (w 0x22d43f888ff11c6 0x142448488ef1072 0x79c543409f8846 0x261c470892b0dea)) (q (w 0x205a187c333137a 0x27c18788e70982 0x27e60080d90a12 0x21dc1cdc56d1f4d) (w 0x21ec1f6c86f10ea 0x1241e88181013e 0x14244f889950a4e 0x27e60080a50582))) (q (q (w 0xb047d18c011591 0x15f652383ae8983 0x42c4bc87850991 0x1b844c9831303c2) (w 0x914199857d0de6 0xa0c15486228cbf 0x2ea404887af1eb6 0x239c22d81670eaa)) (q (w 0x236c3fa8909102e 0x127416682df0cbe 0x297c293849702fe 0x30041608509048a) (w 0x14943e746238cde 0x1fc447188131266 0x26f4473452591ae 0x744b48525061e)))) (q (q (q (w 0x149628486230092 0x24405382891091 0x116c2b6875515be 0x21bc43a88770ffe) (w 0x1494436887b0fbe 0x142404f866f0982 0x1d6a04fc0a5059e 0x2d040ef89150e02)) (q (w 0xa3448f8a570aae 0x2d0c56f87370e76 0x6040f388a50ada 0x265429380490846) (w 0x195c2f8850913e2 0x228c4508c010582 0x2132146c89d1152 0xa2404880a71532))) (q (q (w 0x15b422d8adf0eaa 0x19bc2608803114a 0x1f8c44d8509051a 0x219c44e88a91146) (w 0x27e05282cf013e 0xb340ef874f158d 0x5dc33e83910e8e 0x1d0c1eb805b0492)) (q (w 0x12042758bf10996 0x46408b8ac50f9e 0x79c1a0810b0222 0x20e445a88ff1026) (w 0x17c42848333061e 0x2d0c0538a14851b 0x239c72788170526 0xa341f644239212))))) (q (q (q (q (w 0x265402484a30846 0x148429185090d82 0x27c16789df16f2 0x15c44fd428d8582) (w 0x202c0f38293014e 0x1f021f6c8e111c6 0x1b8c5f3851d09d6 0x142436088a51006)) (q (w 0x2de444e85210a46 0x265402482c11142 0xa3604f828d10ce 0x128e3a089711431) (w 0x3802260c1e70b65 0x1be449089bb0346 0x133c27582990de6 0x11bc14384150122))) (q (q (w 0xaa410d8227044a 0xa240af82df0f0e 0xe3c1c583e50b6e 0x9144d48a1b19f6) (w 0x2dcc2c2874489d7 0x14761f1853f128e 0xaf4290c94b1465 0x8c414c87450de6)) (q (w 0x199c2d582890c36 0x149633785b717b6 0xfb418784a30d61 0x26f443b430f8846) (w 0x3144292830f10de 0x13ac024801d0a3a 0x1424594814f0842 0x277c5bc866f0a46)))) (q (q (q (w 0xb0404f82cf051a 0xaa4294879a861f 0x33ec1c582df0f0e 0x16cc3e043ed848a) (w 0x12400e81e7159e 0x53c28e88a307da 0x219c44e88031652 0x277c5bc830f1136)) (q (w 0x27c284828d0cde 0x2dda04fc2c1059e 0x118a146c5a30b32 0x202a187c4810bfa) (w 0x14d446787eb1912 0x9d436b86871376 0xed414482b919aa 0x2c7c26784f7136e))) (q (q (w 0x8c411f8e27061e 0x32fc22084350b5a 0x2dcc5f48c010a4e 0x2944ca8049051a) (w 0x19c44ef86570a12 0xc3e160809f059e 0xee4417825f08f1 0xfb60d58b0f17e2)) (q (w 0x1cdc3188a091959 0x393c3598921127e 0x42c09a8f271ce6 0x180456284cf0c12) (w 0x332466a8231131e 0x61c0d6838f071a 0xa340248b7315a2 0xfb42e989950b6a))))))))) (q (q (q (q (q (q (q (q (w 0x19c4187852316f2 0xb3c04f89df0a12 0x33f4417428d8582 0x67a187ca1d055e) (w 0x2ac21f6c2a1054e 0x277c56444238576 0x33ec16f83ec88f3 0x19bc4ef82450716)) (q (w 0x12042b38b4687db 0xe3423184f7172e 0xacc0cf417f82fe 0x11ac06744a38572) (w 0x1b42d580730882 0x30041c78de702f2 0x17ec2cf866688d7 0x10d422085a689d7))) (q (q (w 0x11aa28ecbe90a4e 0x1d9425183b50452 0x2b442fd84eb0362 0x277c0bf82df05d2) (w 0x74337851d1802 0x3004052847907da 0xa3416082cf013e 0xb7c153878682ff)) (q (w 0x277c122838b19f6 0x2dcc2cf8f0487db 0x3d4c1db8ad108d7 0x88401e44a38716) (w 0x180425984bf082a 0x2bc2758a290cc6 0x61c0d6838f08de 0x1e1c56883e50096)))) (q (q (q (w 0x148c25182df1322 0x2ca419f89df16f2 0x19bc0bf814f07da 0xb04167809f051a) (w 0x5fc0a783ed003a 0xb3c160828d0cde 0x88c42c409f813e 0x5fe6ef8ab6829f)) (q (w 0x184c60089f1197d 0xf140cf428d814a 0x12746078ae90592 0x152c6008427092e) (w 0x184c16780a51822 0x377a052c2c1013e 0x30442df859f1a5e 0x2de43098f0b15ce))) (q (q (w 0x27c052860f13be 0x223a04fc2c1059e 0x27c429381810736 0x221c6008bf9111a) (w 0xb0428489950092 0x36443f88931116 0xd142b688f8814b 0x133c1a387bf111e)) (q (w 0x8cc4468a5b17e2 0x148c5bc888707a6 0x27c1608509014a 0x364449887f1116) (w 0x6064458ac8814b 0x1cdc56f8f2f1a41 0x116c5a1856d0eaa 0x14ec4468181111e))))) (q (q (q (q (w 0x1f8428e8c0117f2 0x224c44282c10a12 0x29444388010cde 0x15ac23d418181b2) (w 0x251c2d8888f0692 0xf8c2b78bcf1852 0x364443809f0582 0x37542ff84c8859f)) (q (w 0xc9c1a287bf024e 0xf7c1a38bd91452 0x27c16085090b6e 0x36433788931116) (w 0xa141738f60868f 0x14ec2ab81e1064a 0x16c44ce8a2918ea 0xa241498b410092))) (q (q (w 0x2b7c3cc891f14ae 0x15b429487370e76 0x22341a3888f1686 0x6042918b79059e) (w 0x29433788871002 0x222c442889310fe 0x27c16080d90a12 0x4ac5418484814b)) (q (w 0x60625b84f70aea 0x37541ab800b149d 0x297c0c0812707e6 0x30045fc852707a2) (w 0xb0460386bf05ca 0x204a0c0c09f014a 0x50c1f588110f2a 0xcc26780cb19aa)))) (q (q (q (w 0x2b5c2ba8abb005a 0x4ac6fd82310092 0x37dc0af8187031a 0x26544e18ae100f2) (w 0x29460385b50302 0x7cc5274181813e 0x9240cf8c7515ae 0x10d452f85ab1cde)) (q (w 0x14745fc85270882 0x27c60386bf1f46 0xdd2167c66f0582 0x2b5c5e881f308d6) (w 0x1e46fb812b1bf6 0x19bc1678523168a 0x27c16080a50302 0x36d46d2859c814b))) (q (q (w 0x6062db82af1a4e 0xc9c14481e10b39 0x15b44a985e10aae 0x22340c0888f08b6) (w 0x19bc28e8bf90a76 0x1cec52b8737123e 0x216c3df83490a6a 0xe9c44980670092)) (q (w 0xb0400988871116 0x142406c809f014a 0x1e445d380548303 0x60419f83bb0732) (w 0x221c033804910b6 0x36444580130cde 0x27c05282c1074e 0x19c45b484cc80ab)))))) (q (q (q (q (q (w 0x606172838b048a 0x1e4407812b0ff9 0x6041678f531386 0xb941c58c07048a) (w 0x27c16080a500aa 0x296160828d00ab 0x1f745738bc91929 0x184c291868f16f2)) (q (w 0x2b743af41819116 0xb0402a82b11dfa 0x2c433a897e851b 0x12446f875508a2) (w 0x222c2db8f89051a 0x19bc28e87e1110a 0x1540c08bf9110e 0x36440082c1013e))) (q (q (w 0x59c5d487990876 0x221c6008bf91002 0x22140c087e1014a 0x184c04f80d90a12) (w 0xc82052c2c100aa 0x301c33a8a0b092a 0x184c66882e51d06 0xb0404f8055014a)) (q (w 0x3784697832080ab 0xc4143409f9e46 0x296171831d038a 0x1ffa06cc9a30091) (w 0x21920b3ce41081a 0x79c07441819c9a 0xb0630a8ae8851b 0x23144088cb710e9)))) (q (q (q (w 0x81e0198206859f 0xb9e6868ec70505 0x231219fcc3d10d9 0xd1e403886b1c96) (w 0x383a1cdc0970349 0x15da1d3c2451bce 0xeee2f085df04ba 0x23921e2c1e11491)) (q (w 0x8e413543d188b6 0xf7e4a8844c87a7 0xfce26d84df0e11 0x103606780890365) (w 0x6c2213c0a70899 0x119405c44359baa 0x11ae22d89068877 0xeba242ca311989))) (q (q (w 0x3c040d244a39d6e 0x66a266c095096f 0xf540a284450882 0x36c53a444189ea) (w 0x140409b40db8922 0x6410a4491930e 0x68c06f805d04b6 0x2540d280b70172)) (q (w 0x834652401985f2 0x9d406f8065004a 0x1a240d281a304ee 0x19fa02ec2f912e2) (w 0x9d406f802500ca 0x252c73981a304ee 0x34a012c0a71242 0x85c2bb40b7881a))))) (q (q (q (q (w 0xebc02e83ac8173 0x1a24218405d8df6 0x1e2406640df8df6 0x96e0818189042b) (w 0x4f609e81030429 0x8561b1835d19c1 0x352062c0c50335 0x52e04581930296)) (q (w 0x64e359893f1761 0xeb2206ca4d130d 0x1bcc13b83af0d22 0xfac35a89210daa) (w 0x10c614980a70346 0x123c17f846116b9 0x14e429a85730cb2 0x24fc4dd86370c6a))) (q (q (w 0x261c24886f50df2 0x1c6a17fc293068a 0x3acc2a0446188b6 0xa4c1fe89068923) (w 0x136e79f88f50512 0x13ae47a84691559 0x142448684e10a69 0xadc6708bfd1ae2)) (q (w 0x16dc2758efd057a 0x1acc4e38e568a03 0x149614a891c8a3b 0x7b418f80a50645) (w 0x1b422b7c5d5048a 0x19ec210457191ea 0x37e22b9ca1b14be 0xb8c0e0457585c6)))) (q (q (q (w 0x706191832103f2 0x15a2311c96316bd 0xd6419046318bae 0x19e033889c8cb3) (w 0x36232fc9d91d51 0x3663378091014e 0x32a2348cd73102d 0x2e6234fc00f0016)) (q (w 0x45443346a39a5e 0x314456746a98f82 0x1aee4bc80488d5b 0x1afe2258a3116fd) (w 0x28a2360c5b71559 0x33f2366c5a70866 0x1672368c5d1054a 0x15f2380c35903da))) (q (q (w 0x1ec3d3471b848a 0x19bc7818b09088e 0x1d1e3378af48e7f 0xed23a7c3510ddd) (w 0x774598874f1342 0x298438d80488eb7 0x201c0a481a28e37 0x26e43f28e8a8ebb)) (q (w 0x1d9632688cc8ebf 0x143c29a4785917a 0xa244318e928f23 0x66c66380d30116) (w 0x1e442288509119a 0x133c45f8b3d0a6a 0x74c45e88c302ba 0x1bcc3f28031008e))))))) (q (q (q (q (q (q (w 0x42c0d089210e6e 0x2c3c44c815f100e 0xa7c6b047939d76 0x161446388cb118a) (w 0xb1a2c2c58b0b1a 0x8bc20a85e712f2 0x16c444c879f0b0a 0x11442ef88c68b0b)) (q (w 0x32c066825b0512 0x11c46185b10b0a 0x96e0c48b0f0fca 0x28040538c2f068d) (w 0xa2415483af10a2 0x68449086f30196 0x62444c815f100e 0x23342878ba88b0b))) (q (q (w 0x96c2c2879f0cd6 0xc401b8047117a 0x1ad452b87e50072 0x57c403810b0342) (w 0x5060a0818b161e 0x233212dc66b0ec9 0x1e7c5d4850f0b7a 0xf5412d843d019a)) (q (w 0x6240c588bf0282 0x22f446187930206 0x3aec3f28031008e 0xe920a0c15f100e) (w 0xc4c12b82f50c9a 0xd8c44c83ab075e 0x271c3798141064e 0x42c0d086b31242)))) (q (q (q (w 0x201c0bd882d1182 0x21ac45e815f06ee 0x22fa0a0c20b1d76 0x10f639b84cf0f22) (w 0x2c3a2c2c64d1179 0x3b44279458d86c6 0x201a201c40316f2 0x6240aa45e79d82)) (q (w 0xf42f380cb0806 0x201c46181a30122 0x3aec3f2804702be 0x100e1b4821d0446) (w 0x32c3cf8a610d75 0x88c1938899008e 0x1aee49086f3043a 0x22641d7829f1d9d))) (q (q (w 0x21444c388c68f27 0x1e7c06a80ab0f12 0x62c33586bb0f26 0x133c0aa81030312) (w 0x95c1d282fd0c6a 0x24fc37983ab075e 0x232c20186b31242 0x2304193822306d2)) (q (w 0xddc0bd88c3105a 0x5043f280470416 0x16342c288cd1132 0x35d406a44039d76) (w 0x3e6422886bb918e 0x2ac45f88510a72 0x170c29588c68f27 0x133c4618863117e))))) (q (q (q (q (w 0x232c50086348fc7 0x1e4c3cf87e38fc6 0x248449f8a570e6e 0x2440d186b30d6a) (w 0x22640ea815f100e 0x18240ad84cf0312 0x62c33585b10cd2 0x11c0a0840302a6)) (q (w 0x16342c288cd0fca 0x1ddc3f147939d76 0x179a3bbc4cf0e6e 0x57c3cf87771242) (w 0x19a4304866b02b6 0x50420181530316 0x161446687e5008e 0x30c22f3cebb0b1a))) (q (q (w 0x1e4c2f380cd0812 0x40c0c4818b0cd6 0x2334201815302b6 0x230c02381410b0a) (w 0x1b72023cebb0fca 0x50608081890912 0x100e31e830706d9 0x99c2e4891b01a9)) (q (w 0x230c08081890dba 0x232c500895e8913 0x11040d084f10d66 0x100c24481530216) (w 0x57c4618609093e 0x280449b4441899e 0x35443187410512 0x2b740c685230a6a)))) (q (q (q (w 0x230c22086690a12 0x226445f87e50086 0x22f44038765099e 0x552220cebb008e) (w 0x684048810b0282 0x552244c15f0346 0x35406981890062 0x3a24463449f8086)) (q (w 0x5043c480ab0a47 0x172602188c30206 0x5740cd83071d35 0x14dc28486690b92) (w 0x10c144849f08a2 0xc40a045c99132 0xebc193815b02ba 0x1cdc32688cd0b92))) (q (q (w 0x110424489210de6 0x10c02388bd100e 0x226445f8ebb0fca 0xc44e582fa8283) (w 0x2444e544418216 0x24844dd81a30a6e 0xc9c1d786f30df2 0x2334287844102b6)) (q (w 0x57c0c4818b0cd6 0x12263f28043117a 0xc9c0858925075d 0x57c244815d02aa) (w 0x1e42244c7e50086 0x199c37c88cd1376 0x22641938403075e 0x63433545c9899e)))))) (q (q (q (q (q (w 0x114421e80cd119a 0xc40d08b3d1242 0x22f40af88070216 0x22fc75d87e50086) (w 0x96a21ec4cf0282 0x172421e81530316 0x11c45e88070912 0x22fc75d87e50086)) (q (w 0x148a0c5c1411132 0x1b7406a83d30f12 0x230c08181010312 0x62614487e50086) (w 0x54c20186670ec9 0x1f9402188bd087a 0x22640a0818b0312 0x233212dcebb008e))) (q (q (w 0xbec0c6850f0cd6 0x42c01884510196 0x62412d8155093e 0x22640a0818b0512) (w 0x11c45e815f100e 0x22fc75d87e50086 0x156475386dc8283 0x68a023c0470282)) (q (w 0x6a402341419276 0x2f605e847c8313 0xe9433c86db1e55 0x1bcc1d582f504ae) (w 0x2904098892101ae 0x42c01881a5160a 0x23040ae8155064e 0x5ec1bb886b105a)))) (q (q (q (w 0x3aec2c688990416 0x22f206bc091100e 0x18bc49081a309fe 0x1e244638293137a) (w 0x35442888cb08a2 0x2a419383690446 0x4c40e6815b010a 0x201c2c688991186)) (q (w 0x35c07f81030122 0x2a60d488bf009a 0x62e06a84151eb9 0x68c08b84ff1d1d) (w 0x26f413a89211ce6 0x231c149862f1296 0x232c0c584510f12 0xc9c1b482230456))) (q (q (w 0xc401a885102b6 0x40c05480150156 0x230c456882d01ae 0x6a40bd837710d6) (w 0x163444c804d117e 0x5604888071d76 0x1bcc24780250e11 0x232c50083af0c6a)) (q (w 0x231c6ba814b10c6 0x115c22d84530a12 0x1e0429c853508a2 0x20b4460805d0e82) (w 0x22fc0d488c3115a 0x6242c6889903aa 0x173c2f74025899e 0x40c27940a98afe))))) (q (q (q (q (w 0x35e115840f02a6 0x8bc0a680bd1979 0x52e02681a901ae 0x231c0a5836911d9) (w 0x214401282890526 0x230c05580310066 0x6242c68899009a 0x119c06a414b8122)) (q (w 0x1744059414d8116 0x2ce06a85ef00d6 0x6a405e81030f11 0x42c5c88780817b) (w 0x2cc2b580d70c6e 0x218c4658a01017a 0x1340d488c3029a 0x133c04881890b1a))) (q (q (w 0x2ce40380150296 0x31fa05ec2451909 0x1743a085350a12 0x231405e88510526) (w 0x20b446086370ada 0x14240ca40bd915a 0x2f43bf89bb0a6a 0x218c07f88cb1402)) (q (w 0x230c035808b039a 0x163444c88bf0352 0x133c04881891d76 0x231c40380150296) (w 0x2b740cb406b8166 0x6a4461806b01aa 0x1ae00a8189009a 0xa24154802510a1)))) (q (q (q (w 0x201c048801500d6 0x9639088be802b 0x1d04035c0a700b9 0x20b446080250167) (w 0x201c2c68899115a 0x9615488510512 0x22644c386471401 0x1784193856b017b)) (q (w 0x35e44c8293130e 0x7bc01e813f045d 0xf540e6840b0802 0x1fea0a5c10301fe) (w 0x17c01082fd0be6 0x6944aa8313062a 0x42c1d588cb167a 0x5740aa832706d2))) (q (q (w 0x22b406b80490296 0x1bec1bb886b1186 0x295c3a086e912e2 0x226422885390e76) (w 0x65206bcebb0b1a 0x2b7420483d50206 0x32c042808b01ae 0x6a4461802501a6)) (q (w 0x201c0c4804d117e 0x2b740ca4025802a 0x17444d140d79186 0x8740858e730092) (w 0x25c406b815d02aa 0x1e2429c81030e82 0x231c6ba80d308a2 0x22fc0d488c3004a)))))))) (q (q (q (q (q (w 0x62475d804d03aa 0x3082012c015100e 0xc54010805f05ea 0x25c437481a50626) (w 0x142429b82fb0e82 0xebc1d58257032a 0x1433f849a81af 0x14dc010805f01ca)) (q (w 0x6940d08313062a 0x1be449086e11376 0x136422880d70de6 0x42c46580d309ba) (w 0x55419383690446 0x22b441688c102ba 0x6a40bd837710d6 0x2264026820b117e))) (q (q (w 0x201c0c48ebb0b1a 0x52e01284cf002a 0x7341ea84010079 0x87406580850116) (w 0x1340d4813f0446 0x2b4a09fc0ff0206 0x536065822f0116 0x2f437989211ce5)) (q (w 0x534154822710a2 0x56c0858131006e 0x230c3c488c7027e 0x201c026858d0352) (w 0x40c01284cf002a 0x105205ec14b01fe 0x56c0e683d50072 0x88c11380850116)))) (q (q (q (w 0x3fc05e80d3019a 0x94267814b0206 0x1340d488c3002a 0x11c6378eba802b) (w 0xc9c4de40258352 0x3fc35c89b88073 0x11c75d80890322 0x229c069404d8352)) (q (w 0x14242678add0a6a 0x644042875e817b 0x6a402386dd0202 0x1360268ebb002a) (w 0x1bec1d7828f01ad 0x5ca042c5370e82 0x21422880d30512 0x2304193835d1132))) (q (q (w 0x201c43588ad105a 0x1b74284810b10a2 0x65402680430112 0x6a401280470322) (w 0x2f2042c8bf002a 0x365458788991402 0x22436e8d97010a 0x230c0ca81910886)) (q (w 0x6a40238015117e 0x231a042c04d0086 0x65c09e85091ca6 0x21408086dd0112) (w 0x201c45f88c30216 0x940238851002a 0xe444c40858352 0x1e24159815b118e))))) (q (q (q (w 0x334065850915ba 0x40436e8089032e 0xe60d488c30206 0x1b741ae80bd1131) (w 0x54c0aa8089064e 0x21401c81950322 0x22fc461804d0086 0x940238851002a)) (q (w 0x3c41c640258352 0x3aec01887e50262 0x196c1d24039804a 0xeac31b82570426) (w 0x1ce437d893f075e 0x226429a8d110e82 0xd7426783271196 0x5540a982f11b2e))) (q (q (w 0x110c04480bb0dba 0x23040ca81910a12 0x6a40bd8377105a 0x9475d8015117e) (w 0x116c35d40398072 0x1e24463404788a2 0x174144829301aa 0x214402385370e82)) (q (w 0x20b446080430156 0x11e04888c3115a 0x11c4dc8075071d 0x65c28485591132) (w 0x3fc08086dd0112 0x940c480390206 0x6a445f8015100e 0x159d76)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1825580289944514897476308764278790),(5,1026919682631073927),(7,1026919682631073931),(8,98967590600794),(9,136354341593271),(10,7896026205001801146454),(12,3189376807222061793794119817057447900182994961),(13,1188999232510689289),(14,14966702233),(17,100957333674372041076719688),(19,8412557569709867106472),(20,70427603630808318149271692),(31,106115153797167),(36,1425454),(40,4888595568657767060404891605606545),(41,40047821160975727666214591715507044486),(42,16309264599),(43,435805674616520401644369838214),(46,8782530966338704686193726175043598),(49,8855401009271242760281),(51,1004408282301333551),(53,1072086299601892661888882589727),(55,16309346334),(59,130857051480203),(60,1094477526070435974),(62,8781713152855103619244),(63,1139547609419407541),(64,842274297670418578),(65,8855504605810728960144),(70,4464621031976145264728),(73,1012654900665982928595003252751),(79,68915671624570731549229206),(82,589315982734222566295573029002),(84,1085494517749383337),(87,11678122127),(88,1085490119702847633),(89,874015893316231817905022713887),(91,515041091276092816812334497928),(92,297137347494716231541116469282),(96,166029410197518),(97,1945606172422307854),(98,66498631615052520713519249),(104,138554573168781),(108,564568062428492469396113186831),(109,16617236399593237087901235419493253126),(111,130872972157190267312922638),(113,9003105606937009897652),(116,16624574905800796888285198),(118,139104933011687),(125,1085497817962438868),(130,1099011914909532372),(137,436899197472727065),(142,124259780608138),(143,74962256289212361784475745),(154,614090803520912394322824257566),(160,2398328957551734112270),(161,1080969473349263407),(163,1026923531458674856),(164,963849490866233359),(167,76473745663680668939722921),(168,1040455773703315625),(176,106115355828398),(178,1914086472320417806),(179,117659959230487),(181,1288061931906916366),(185,2398328957552807895062),(190,31133049948863736691679246),(191,76473745663674068514472104),(192,569508639837186475852587991087),(193,963870381855465495),(201,10589570629969407311928),(207,8412557569709464420508),(218,55616380669045303061651592),(224,6899911046515867697290),(225,94018043199622),(226,98416089710726),(227,124804368777350),(229,810742502202146832),(230,92918531571846),(231,9298240007911865663622),(232,99515601338502),(239,23757471843),(244,1085494518957400233),(245,10847144912192706764806),(254,1040455773166362759),(256,819750800968704134),(257,1035927981531660455),(258,842274297670418566),(259,1035927981128999055),(260,1035927981531652230),(263,176474770628634),(264,1589827299216908370),(266,8929093428119875035250),(281,9150621010532305518689),(282,1026919682966642856),(283,1342104577746755594),(286,8412557571358463312011),(293,837765199746654346),(294,1049464069583937707),(297,133606166577325),(300,139104395927756),(311,869292046472192081),(312,12886425664),(319,55012618834602977764950150),(326,31131869222130632009891854),(332,11807033199947460124720),(333,1080962878159519856),(352,1121529912375287977),(355,1080969475564880016),(356,9187577558973267247304),(359,69521130654015936266649614),(362,11289920815357093109778),(368,1099011913835520147),(371,596759038619039029267589882026),(373,837769598330101906),(374,1089971177462849682),(375,8117436673482283974801),(383,164715609380834053907656073093647085805590),(391,76473450493231650041094297),(415,55009445458627964172443662),(416,2066283060076048801814),(419,569517102317626487904107937806),(420,9150422813660022513722),(439,1116998273120780440),(441,1116994424628682904),(445,16624464202816157001129998),(446,1089970077414260861),(451,12483428368),(460,106114617417873),(461,157232243326993),(462,1121529912375025817),(464,123617277192009961460531234),(466,2515266397298923014271456770277404),(467,124257364730012),(473,842273747444818089),(477,500915584819723041118006952914951292125218),(482,6161428719241707831310),(483,1523808),(488,133048558297169),(492,53332153016342),(495,100953497265085985509793806),(496,12027736550504451858438),(499,9187528014429429596364),(501,1771099123350428139534),(502,76473524280207944879300780),(503,281379259157627926092768140398049644469248166937772060),(505,123314123386405014953541657),(506,107295856132375647535620130),(510,139104396017840),(515,8560117965864955469854),(518,4169401058205087760431),(524,1121502421430018193),(525,11437823592292419944470),(526,1486237360156401674),(529,8892357570357997478059),(531,1504246260704862239),(532,9298275989428407902297),(535,500954136914577836717814940053308077883402),(536,20605326094559063710445708604227158042),(538,64986552030362042404929680),(539,130857051988138),(541,82211125134830995513655304),(543,435806883542358030672054009992),(544,26587622918593397674879376313593094170),(547,12550774938),(548,106114214731921),(554,1094502268303753416),(556,117657945710681),(560,508960090112966670),(561,102816283852946),(565,1090003058870198353),(567,16107839632),(568,14295900304),(570,1139543762806636745),(571,16980541681),(572,1139547061341700296),(573,508966138500882520),(578,1292595221972467726),(579,138554707198038),(584,9335142504913243078825),(586,14564352151),(593,76468727491679102341414960),(595,9298253519815964197066),(597,96768768483467),(598,12617969311018801094687),(602,1121530463943147702),(603,1771099123350428106766),(608,3800281511003024515097),(610,1121502421430042769),(614,1771099123350428106769),(616,8966189603542179037319),(619,4464580488031405129753),(621,1089933786348920879),(625,1116942189973676087),(629,76473487400254237318455410),(640,871586261144307917732147109913),(643,8781690634856362746022),(649,16912711773),(650,123315045737123898500644930),(651,3431504269258613014542),(654,10588822942266880737311),(655,6774572422831445352316657853841474),(656,1860065814162825258),(658,11142342353119804121105),(660,436899747496976401),(661,1585329197751664657),(663,869295894964707473),(664,1139544860976160924),(670,16643981371),(672,16242229475),(673,4316799350066922192914),(676,31435871780638147534438414),(678,1094501718413795543),(684,106114483200145),(686,842270990074765343),(691,12550594707),(695,6899911046515867852938),(696,73146911993221933660700786),(697,8781713150106391666843),(698,842273747041968275),(699,297137347494716228791800496162),(700,794830951929376754432416866342),(702,96722847061618768717815864),(706,14362320982),(711,1117024664621465800),(712,16107651184),(713,1080992019110232232),(714,614091106047893552814687387848),(715,74962256325246109491724454),(718,8228076619823022727334),(720,136353804386393),(729,2066283060076048801817),(730,1974494),(739,1026923531458666664),(741,1135039063399170220),(749,10551947467966604615705),(753,136902150955161),(754,684613670324084766),(762,16644522104),(773,13872496542212319518776),(774,1094477526137757862),(775,139104933011692),(776,20605407258874308076646580062158987298),(783,8486331036855090684078),(785,15680277460337350688838),(786,1117027414004564148),(787,15939572200086308519950),(788,4169450602750603173935),(789,1135043461982617780),(792,1040455772025512102),(799,132506319282349),(812,1121496924475957398),(815,133603213418630),(825,14351864145614343323654),(826,1121521114201645228),(827,8855085730907570954278),(828,14315123789751604543522),(829,130857722667147),(830,14942159955973048975366),(831,15089733908562725388294),(832,15089887040847405711394),(833,1896113853172211750),(834,34156139369260887371612207),(835,3514655),(836,3547439),(837,9298275989426595913817),(839,139104933011629),(840,1139543208419590174),(841,837701418608730139),(842,1135043455740551257),(843,3481873),(844,3514641),(845,8855473062466562695215),(846,3318037),(847,71939498793112199188775054),(849,1089973926577488042),(850,3514649),(851,3547417),(852,7084369463005371957271),(853,73451025209694036388372614),(854,1116998272919207993),(855,1585335794821365789),(856,12987624852550708895836),(859,1121530462063755417),(862,1004405532986228875),(863,2951812335210128875534),(864,1139543212178415816),(865,9187573050975391776947),(866,783706608773414958),(867,74962293218737005958398120),(869,3186987),(870,130857723248849),(872,132503701938349),(874,3481903),(876,34155991687194967395319822),(877,3186995),(878,963869287847886934),(880,3383607),(881,105557411618831),(884,3547447),(885,14315123807345938333762),(886,9335156016812308357286),(887,106115221545129),(888,80273610948675),(893,3547457),(894,3187015),(895,16912179230),(896,9187482952041386860713),(897,14647165200672710262850),(898,1139534965505482925),(899,360328654200455182),(901,80273610948638),(902,8855256894083166642233),(903,931005871798895159290219675704),(904,3187019),(907,360326455177199633),(909,11806988166694126944273),(910,3514703),(912,193521630584920),(913,1121530461929537689),(914,188572754477144),(916,3514711),(918,133603213631515),(919,15436562534),(920,136902151168176),(921,139104396050640),(922,1035908187906162790),(926,74962293209726508034818248),(927,1139533313822040237),(929,1080944184179867760),(930,1004401684494221450),(931,1094501718010994858),(933,436899746356125713),(934,2941263),(935,106115154436265),(938,3579078221848289452046),(939,1071983720075239593),(940,500916249596007452038377671161135122415682),(941,7121285486749557366959),(942,10552501459652729757722),(944,76473708765689471380701358),(946,138552827142230),(947,36574175493948579860906031),(948,1117010367815032890),(951,71939646596776408078729384),(952,1819518576525467666),(953,91284893901607603404111910),(954,9187564047075007463600),(956,9187564047072390217897),(957,837755296490446875),(961,8486322008206566809616),(962,16913186902),(963,1026919683100868776),(964,1085492868750647441),(968,1585335794821455960),(970,74958713987363625830318110),(974,138544975421470),(978,130875075058983176161673230),(979,14832722058),(987,12322888965331752198158),(988,684627416971264024),(989,1067478468093370536),(997,810742502202212376),(1003,1117024663345430617),(1004,12987642871347265273953),(1005,4169450593402942357552),(1006,1121521666105204940),(1021,282270278373146871828672757766),(1031,106115154485408),(1037,9187550532427432255689),(1038,968389381894357081),(1040,819735405792378934),(1042,837749804301860922),(1044,1085468127255675049),(1047,9334921798841869369497),(1049,80273610948698),(1050,80273610948704),(1051,106115153739823),(1053,29319808829440772280672285),(1055,842273747377537158),(1057,133605831188693),(1059,1135006073687965820),(1061,1121529913381937353),(1067,8781695141208057913558),(1068,76473745663680668939780273),(1070,6288141257870824840332470433357874),(1071,1914087023150120998),(1072,544755279586692096805764759696),(1073,1121521666105114777),(1081,8412544060560386654376),(1089,1818670),(1096,1135024762164027481),(1117,1080963428250927248),(1135,102258474082319),(1152,133605830647955),(1159,16913416378),(1161,783705507583754289),(1163,1035930174715650106),(1164,1504264404458881094),(1168,3383583),(1169,9335174031759029764248),(1172,9150422796067433340955),(1173,1117019159009239136),(1174,1117019161626460249),(1175,69518842983037269615321177),(1176,1445681871819456526),(1177,1117024659184681049),(1178,2776769478865242419453027998127900671114297358),(1180,2941215),(1182,133603213615131),(1183,3449209),(1184,1445722007819452472),(1185,4464634540573453647920),(1186,1697919189174255696),(1187,133606233923782),(1188,1026940026482163865),(1189,3383599),(1190,2064570),(1191,76473745663680668939780263),(1193,36574175471427284195803161),(1194,4464634536726706651192),(1195,8966144543353965183130),(1196,4827778044664508610275629688283308),(1197,4169401058203879596054),(1198,1982650),(1200,1080943081916342302),(1201,3481959),(1202,824256599686439062),(1203,100617260703894),(1205,74962367014717751138255046),(1206,1026940026280878283),(1207,8929264569304701395113),(1208,3547423),(1209,828762948898070675),(1210,4464634540575601393744),(1211,307042076661049923723839471650),(1212,102816082608270),(1213,11142297321521979711530),(1214,12550619179),(1216,9335147008512400974026),(1218,12550750235),(1219,1441214007528063023),(1220,188030850195478),(1221,1292558934397468686),(1222,68916963040788673358667911),(1224,1094477525801844870),(1225,11437526296992653131814),(1226,1818799),(1228,8523395679932774531207),(1229,72846562326922064265871494),(1231,132502896615563),(1233,589328374371474593181169139854),(1234,1364693503376089102),(1235,1288059732078305294),(1237,139104596893867),(1238,623994324130676626219697799335),(1239,1022419930287661190),(1240,1121523864993988761),(1241,1139547611231568050),(1242,2398346971950243561486),(1243,7121285487298574753916),(1245,3514721),(1246,4169401060404111015983),(1247,176478126571600),(1248,3481935),(1250,2951812344557387202574),(1251,3449143),(1252,157786428899408),(1254,16912957498),(1255,707150362641645626),(1257,508966138500882524),(1258,1094492919300546707),(1259,1139531664957218976),(1261,1445681871819423758),(1262,139104932995265),(1263,2072805),(1264,170978420654128),(1265,2398324453952576495638),(1266,1292563332980850710),(1268,599232499111769452597506064552),(1269,3449175),(1270,2810143),(1271,3247018808625449877526),(1273,133605831123122),(1274,1292595222442278960),(1275,3209985700644520189978),(1278,3247018815225808371782),(1279,1288059733152096281),(1280,9150548936445525671993),(1281,1117010367546597430),(1282,29319845718421472788291606),(1283,614090803816416128954730102918),(1285,1139547611231617208),(1286,869297544769192109),(1287,102816283844747),(1288,12550815883),(1289,16911818767),(1291,594257162502703872842423197726),(1292,10552618574138192035887),(1294,132504104665263),(1295,1139547611231699122),(1296,133606502359210),(1297,2398346971951317434382),(1298,3383631),(1299,2892111),(1300,130857723248844),(1301,12483493912),(1302,1094498968694833299),(1303,1139547611231748312),(1304,2744607),(1305,1360166255524700202),(1306,2941271),(1307,1094498968694874259),(1308,3247018808625449869326),(1309,9335174029561080512725),(1310,8929246549407895470222),(1311,13208413754460270542886),(1312,2398328957551734079502),(1313,515041091275998237371667669128),(1314,85768349671451),(1316,1771099121151404851214),(1317,1035923583082487942),(1319,73450729886136376067539078),(1320,69521167570066619963170950),(1321,132507124932816),(1322,1085498366644265136),(1323,3481969),(1324,1071986465096032395),(1326,1135039063399211180),(1327,121509793718447),(1328,1441187618644942865),(1329,6494024117452704669832),(1330,7084382987553988771984),(1331,1035929631336022183),(1332,1035927975893524519),(1333,12550750259),(1334,12549775403),(1335,102816753819802),(1336,16241590296),(1337,12483739702),(1340,1693488165703065656),(1341,13872496542762679066649),(1342,16308289566),(1343,132504104665257),(1345,133603213631627),(1346,13208332681418425950255),(1347,1042418959786412277015595376678),(1348,130857051578507),(1349,4169256925423617753102),(1350,1071952929991475249),(1351,11806461178466844139537),(1352,133057014005819),(1353,1103515514603790506),(1354,8781546492180361756807),(1355,1080990361923018823),(1357,16980344949),(1358,139104597450972),(1359,864757652734271518),(1360,1360165705768886314),(1361,1117027414004408500),(1362,34154552728568326877552662),(1363,2398346976349900914710),(1364,139102986346675),(1365,111225640025575111036100625),(1367,132504104444049),(1369,1612416766616289350),(1370,1657454966879428688),(1372,1080959577744744497),(1373,8855301948225745174700),(1374,1139543212178481356),(1375,9335137999664281157777),(1376,3449191),(1377,999917328870465671),(1382,8486326530506415587462),(1384,9150454355355659141272),(1386,2066283061725920223257),(1387,1094477526070509718),(1388,1094477526070542490),(1389,1585399022444314678),(1390,125359158403281),(1391,508963939007823920),(1392,133603213631642),(1393,16175128798),(1394,1585320401323089945),(1395,1121530462063894697),(1396,136905573990569),(1397,999917328870744214),(1398,6715398548333900587023),(1399,12987588777571517210712),(1400,16107044923),(1403,69520318997255801788555286),(1404,3579082729845963309078),(1405,1094498968359362743),(1407,1080949678986207313),(1408,134156727935186),(1409,170976138674190),(1410,2066283061724846407694),(1411,1441220604597829661),(1412,16980345005),(1413,8892402629997260972201),(1414,3579064714900986707990),(1415,106115221397657),(1416,9187577558973266985127),(1418,134702725243050),(1419,157786428866640),(1420,3579064711049407315982),(1421,436897544447148049),(1422,1099011914909311159),(1424,1657386792527863856),(1425,130307363135666),(1426,1134986279256317967),(1427,12988012083499487592462),(1428,12550643851),(1429,34156139369260889183813712),(1431,100616656593031),(1432,106115221545133),(1433,2066283061724846440470),(1434,1288059732078305297),(1435,1094477526070411403),(1436,3247018808627060531226),(1437,3247018815222519611406),(1438,3579064711049407315990),(1439,1139541013155184840),(1440,1657386792527921249),(1441,193521630584924),(1444,193522167455817),(1445,1121502422369616022),(1446,626472924366146514227314466984),(1447,9298276039463033012434),(1449,1288077325875011610),(1450,623996742240588306150480822446),(1451,1094477525802115206),(1452,601694174053664785226502627466),(1453,67103352950441142543122578),(1454,2515308503280075497729613917339700),(1455,13208413754460270772294),(1456,9187550532427432263849),(1457,1139547611231781084),(1458,1121529913046130869),(1459,8117346603139205382289),(1460,1892574),(1461,8966194095595055407275),(1462,15973335193),(1463,1071953480082833547),(1465,1139544311555645621),(1466,616567590035877197583085789335),(1468,1139536064882999453),(1469,133603213615274),(1470,139104932823221),(1471,157232243359761),(1474,101167352135815),(1475,96218408665227),(1476,8855473083357954695207),(1477,16980541613),(1478,36574175471422335386845231),(1479,7121276478999942758446),(1480,238046347968526),(1481,134702725242923),(1482,508947441903681553),(1483,10470252679),(1484,1089973926376145066),(1485,292766414593712159),(1486,8117508750867732578449),(1487,911224823001645758592762781710),(1488,999917324843294791),(1490,133056746307754),(1492,436899743470403601),(1493,12618009843415447429145),(1494,8781442908838840983698),(1495,1139543212849643724),(1497,1085466478122246234),(1498,4169432579004432842800),(1500,999917328870269063),(1501,1071986468854669517),(1504,16979435613),(1505,69521204589670402100715667),(1506,8892402629994106716329),(1507,2398324453952576544793),(1509,71939794040102617791955082),(1513,132504104468625),(1514,3800425643782212624398),(1515,8929061902373466046630),(1517,139104395796656),(1518,1121523315305275561),(1519,1121514516997619865),(1520,76171477315283916290687186),(1521,1121529913046163637),(1522,133606502359242),(1523,34155733486824979280683033),(1524,1139544311555875029),(1525,131947905630289),(1526,16241918016),(1528,68916963040788673559994503),(1529,79172421288017),(1531,1139547611097399465),(1533,1071983720075436198),(1534,16980517084),(1535,1589832798117167152),(1536,14832705692),(1537,1360178899841269774),(1538,12550815917),(1539,133603213631661),(1540,7896017208799139078230),(1541,157240564899854),(1543,1121529911972421813),(1544,139104933011682),(1545,1288077325875011598),(1546,106115221397649),(1547,8966135548799832473751),(1549,7121285473553404272764),(1551,1121529913046393045),(1553,194068164837424),(1555,3800425643783286415385),(1557,1585333595798167632),(1558,2066283055127776673814),(1559,1121523315305160857),(1561,131947905556510),(1563,34760196396652087829258262),(1565,1139547609419415733),(1566,2066283061724846432270),(1567,139104530170037),(1568,102266662387880),(1569,4169450602750334599185),(1570,4169432588351825379376),(1571,16242098262),(1572,931005870027791519697861410912),(1574,247605539200120032794440384522),(1577,16912613392),(1578,102816284008602),(1582,96723363809133160428929071),(1584,1135009369000501275),(1589,133605831155925),(1590,8781442908838773792903),(1591,12550791322),(1592,586850075887736166076705276042),(1593,8781695141208057569449),(1594,1022435325195247754),(1595,508960090112999438),(1596,106115020095641),(1597,106114483224721),(1600,1135040159085330600),(1602,1040428282691272873),(1603,12550750355),(1604,1288079523287638030),(1605,100617327452256),(1607,1103514961828012178),(1608,1089950282312065105),(1609,8191327264457341853834),(1610,837768498281513018),(1611,1950085030084952078),(1615,8966135548799832473746),(1616,8486502191235264069766),(1617,1896081971361939512),(1619,1040432681274695830),(1621,71939609680754869359984774),(1623,589329282504820461436558229638),(1624,4169401058205691666463),(1625,11142297321521979711502),(1626,65289336892081614470955143),(1627,3209985700644520189966),(1628,1612398074918617126),(1629,8523422700980582056135),(1631,139104597213340),(1632,15369437304),(1633,132504104665261),(1634,1504264404458881038),(1637,1071983720074961031),(1638,1035927976296177703),(1641,7674638245172531814415),(1642,9664061455),(1643,117653515919375),(1644,16913006656),(1645,2064480),(1646,2064414),(1647,1504258906229702670),(1648,1089970077414260850),(1650,16107151472),(1651,16913399920),(1652,12885925952),(1653,68915892971992665942253714),(1654,9298276039463032750258),(1655,138550679658550),(1656,16912924726),(1657,16913317990),(1659,71939498793112749145948328),(1661,1071959527463968938),(1662,1071959527463968941),(1665,1139547061408858292),(1667,1071980968007803050),(1669,76171477315281164759933111),(1670,1085464278964977830),(1672,4464634536726975152184),(1674,8966189603542111928454),(1675,1094505566838505638),(1676,1035945574924869696),(1677,1094505566905884838),(1678,1026919682631073959),(1679,1071958427885191337),(1682,121510397894802),(1684,1139541562776576173),(1685,1139541562776477869),(1686,139103388950701),(1687,102816753819818),(1689,1116976276981891161),(1690,36574175471427282584936465),(1691,837755298839748666),(1692,139104396050608),(1693,73450730043779953600913542),(1694,16980345037),(1695,124257364729994),(1698,869297544567840928),(1700,36574175493945280184918033),(1702,1071953480082710663),(1703,1004399485672153223),(1705,1121528814205984944),(1708,132506319184045),(1712,13577348635934797389872),(1713,111225640025577860217970735),(1715,134705611301043),(1716,139102986543277),(1717,1982494),(1718,132506990543024),(1719,1523742),(1720,139104932954293),(1723,136902151110825),(1724,8228225256203448934566),(1726,8117409660680814100507),(1727,133606166700233),(1729,15503081502),(1732,1071984816164249742),(1733,15503966383),(1734,139104865894573),(1735,134702725243055),(1736,1080963972637270070),(1737,918845935957803149),(1740,119311374590104),(1742,1134986279256858705),(1744,106115154485424),(1748,14027415690),(1751,1949925),(1755,75264635363083714307678358),(1760,9298240007917234651306),(1761,9150675058121249792105),(1764,130854434504879),(1765,85772310077578),(1766,819740354534367366),(1771,139104395952301),(1773,130304678707373),(1774,73450729886136926427553966),(1775,124806650757288),(1776,8412557571359201657000),(1778,136902151102633),(1779,111612980969628),(1780,13872496542763753201720),(1781,12550799535),(1782,13023910282176974159889),(1783,123615100178952994481725446),(1784,1090001967546941610),(1786,68915893003520062491336849),(1787,133603213631658),(1789,1094477526137757831),(1790,68915671629080378624761991),(1791,1094498966681591986),(1795,1090000864746487964),(1796,136903225057464),(1798,102816619511955),(1799,124258371362986),(1801,9298240007917234692266),(1804,1040432681274720431),(1805,69823878640316744065187990),(1809,824254950418882710),(1810,102816082665619),(1811,1026919682631098536),(1816,1616818657659502606),(1817,85765866643483),(1818,1288115259294605326),(1820,139104396001450),(1822,1139547611231748280),(1825,98967590600800),(1826,66498447125093785481150608),(1827,27505239328232134907518990),(1831,9150620988537844391975),(1832,194066956673046),(1833,4169401060402902851606),(1834,1504242962169978911),(1835,11437373169657520111647),(1837,6442835983),(1840,1441214007528095791),(1842,68915671629080378624622727),(1844,1121502422369714342),(1845,968367938397724810),(1847,1139540460647669941),(1848,216198623187427350),(1849,157233317142550),(1851,2398328957001978265617),(1853,837769598330101899),(1855,106114617442449),(1856,71937986182620551457398954),(1858,1116988926331912283),(1868,8892294512816187367510),(1871,1094498968627724434),(1872,1035927981732978822),(1873,64684652625860011387723862),(1874,16175055023),(1875,106115020071065),(1878,1121529912375124149),(1879,117570471175457090184601610),(1880,1085473625216540847),(1883,11843949168156174057520),(1884,963832448436281361),(1885,14362820694),(1897,139104933011676),(1900,1139543209292464297),(1901,4464621029226963206169),(1903,1753263),(1904,4169401060401829068822),(1912,136902151151776),(1914,963865983540518927),(1915,122406174417886809864421391),(1918,139104395854000),(1921,130855441146029),(1922,139104060121269),(1925,9335174031210213474461),(1926,1288079525166833695),(1929,1441218405574606903),(1930,8117382631936224346265),(1931,1982589),(1932,828762946549137542),(1934,12214837302),(1935,16644022392),(1936,16913465464),(1937,68915671624575129729958038),(1938,9298239962829606625341),(1939,1734183115005848895502),(1942,188022327369750),(1944,1071969424813433002),(1946,6789090952341407989849),(1947,13208332681419566800943),(1950,1121529912039489715),(1951,2064626),(1952,1071969424813547693),(1954,1585333595798208599),(1955,131951059804241),(1957,9335079442970366541992),(1959,3579078226246335963158),(1960,138550747488352),(1962,26296165934664916056399886),(1963,9187577548526832779416),(1965,8781492448434943303822),(1967,100059182391311),(1969,10552501480547879870495),(1972,1288077325338140697),(1973,8781474434036165386382),(1975,1139547609419391129),(1980,136126905203972540194504757103782497804303),(1986,9039899958162292932664),(1993,1292595222710853680),(1994,10588940064447313485871),(1995,9334561461385602465839),(1996,13577312604388260847663),(2002,1134986277444886544),(2005,134702188167317)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570227 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x960ea81d90585 0xe611c82a119f5 0x2d82023c01d09e9 0x19bc026c58310ae) (w 0x3aec29f8be280eb 0x14fc03a8b68810b 0x1d1c30a83e680eb 0x174c11f84b50ede)) (q (w 0x230c75d853f16d2 0x22604280750dba 0x8e45d682671441 0x2242eb89571c4a) (w 0x230c04280750dba 0x29c49840759d76 0xed2042c293130e 0x2dcc36e81510eae))) (q (q (w 0x2262e9853f0e0a 0x30f405dc01d0f89 0x22429f8ced059a 0x120a044c851014e) (w 0x181c4f980bd81ee 0x224065c2df071a 0xbfa044c53f16d2 0x742d087c502ce)) (q (w 0x232c45688c1117e 0x201c044889910a2 0x2da403a85f110d6 0xce405d40899d76) (w 0x1d4465886b0112 0x99c6f5407596d2 0x7c42838c848113 0x91451080890dba)))) (q (q (q (w 0x14fc2e980cb00ea 0x2a346b040759d76 0x1bdc5438a5703c2 0x28042b6857d0dea) (w 0x30441f688cb1132 0x9142d48dc10b62 0x23142ec8ebb10d6 0x2ed2044c66f00ea)) (q (w 0x232c500856d1d72 0x2ee44c829f1132 0xa02044c1d30111 0x341c066c283040e) (w 0x32c04486dd0472 0x22633780751d76 0x359c45e8b8b0ec9 0x32e75d82450716))) (q (q (w 0x34e75d824516f5 0x190a065c0cb0db9 0xa9c11380bb1526 0x30243cf80cb1a3e) (w 0x91433788c501a6 0x22675d80750112 0x280446585790af9 0x23341f6894f1132)) (q (w 0x23142ec886b0b0a 0x74c140821d03c2 0x3aec1228089019a 0x822044c0750cde) (w 0xa4c5e340338066 0x32e66b88508177 0x1dcc18881c905a9 0x261c379894b0dc2))))) (q (q (q (q (w 0x218c50540d38526 0x1b3c36f80d281af 0x58c75740d38cfa 0x20b440383470346) (w 0x19e407fc86b115a 0x1a1c00a87e7073e 0xcbc19486d70f8a 0x2a2c13b8a230662)) (q (w 0x20b446088990526 0x214443581e70aa6 0xd1c14483b48207 0x40c1db81af02ce) (w 0x40e06588510aa6 0x1b6410c83ff0081 0x1b5c34c84650876 0x1a3445f829504ee))) (q (q (w 0x9dc36b868701fe 0xd1c088811903ce 0x40c3cf82950196 0x201c435855310a2) (w 0x288c75c80188083 0x1f9c58788991516 0x201c1a381670082 0x154c456882d1182)) (q (w 0x9dc36b86870d32 0x79c081879f052a 0x66065885110d6 0x22fc0758f350a55) (w 0x1b5c1c689bb05da 0x8940af810b02ce 0x8d41f584b70a4a 0xed445d8b990462)))) (q (q (q (w 0x230c3cf8149052a 0x1d440388510bb2 0x10600c88c51d76 0x8c4065c0a7096d) (w 0x9542bb40ff871e 0x17840f1845909be 0x39c44ad84b70bbe 0x1ad452b80a708b6)) (q (w 0xbc407f815f0342 0xa2415c82b30dba 0x6bc3e2882d076a 0x6bc0b388bf076e) (w 0x21ac75d8041076e 0x106403801910a2 0x1f140b3833102e5 0x2da446240ff90d6))) (q (q (w 0x7407f40198032 0xa4c00c880710a2 0x6642880411132 0x10ea020c4650a6d) (w 0x1a3445f852b0036 0x2a2c03281111d5e 0x5243ae8e770a4a 0x21ac456882d100e)) (q (w 0x1bcc4a589210526 0x1be44dd86f70d2e 0x214400c8327130e 0x1c54217401b8f3e) (w 0x322408c80651bde 0x20b452081a304ea 0x252c4908293115a 0x1bdc52b86f3144a)))))) (q (q (q (q (q (w 0x29c4c386f91376 0xc9c43587e7117e 0x5440388510032 0x24844038f630036) (w 0xc9c42889870de6 0x6bc63d40158032 0x98c681401b936e 0x3ae436c40ff8d46)) (q (w 0x1e7c0a4856d052a 0x195c1b3801b1196 0x40e0b383408037 0x1d446281e70036) (w 0x64193885110d6 0x6e75d80151132 0x1acc49f8a7b117d 0x3bd461e81a50be6))) (q (q (w 0x2324193886b1196 0x59c3e280190036 0xd941af85c6827b 0x6c35188c3027a) (w 0x3aec00a88990032 0xd7407f89b6827b 0x6400d813d06ce 0x3aec00a88990cae)) (q (w 0x99c30786a2802b 0x54403401b84be 0x3fe1ae8ea2802b 0x40e4358103100d) (w 0x52414a84650db1 0x4f60d788bf0f3e 0x9dc36986830715 0xee463d82890292)))) (q (q (q (w 0x4f6428856d027a 0x4f446280750d45 0x3fc75d832710d6 0x8fc00c83671196) (w 0x3fe00c80ff1d76 0x1d64628075090d 0x214443580ff03ce 0x5403a40ff802a)) (q (w 0x1d6428886b03ce 0xc9c42880ff0206 0x7c06940ff8032 0xc4418a806101c2) (w 0x1b8403a8a8b04e6 0x261c379864b1296 0x233407f88990526 0x214400c8327002a))) (q (q (w 0xddc43588ad105a 0x17542be40159d76 0x2244ca4019848a 0x22f200ac0151192) (w 0x177a00ac0150ca2 0x7e23280411782 0x340a030cb150ccd 0x218c32440759e0a)) (q (w 0xa242b589428113 0x2fda069c5ed0bd2 0x16dc3358d0315ba 0x15042bf873303aa) (w 0x3fe1d083aa81c3 0xed2081c5b71e09 0x231c36e82bb1db2 0x1734363413d802a))))) (q (q (q (q (w 0x330c1b9801d15c6 0x74c2e286d1056a 0x5446389dd1d76 0x4f430d8476827f) (w 0x311c00a88c7027e 0x186c74c8dc8827b 0x3aec62384770ba2 0x2a3a09fc015118e)) (q (w 0x1e243cf88bf137e 0x19ac069850908a2 0x1e242f740d39186 0x28042db80d28293) (w 0x182430986191196 0x311c00a88c710d6 0x4fc428813d1132 0x5423b88c681a7))) (q (q (w 0x5446385cd01a6 0x2f624b80bc802b 0x1afa00ac0150f09 0x88c11a40d3812e) (w 0x4fe1dc83b7027b 0x20fa0a5c53f0239 0x5dc1d3414d83f2 0x7e40a680f50e86)) (q (w 0x8e46fb81fb0a82 0x383207ac2390716 0x37845078743048a 0x5340f688f101ea) (w 0x1cc41f40f583f2 0x90c00385d5050e 0xe44ac414d81ea 0x33ac009866f0b3a)))) (q (q (q (w 0x23c407a82d705c6 0x7020aac0f51696 0x26145bf415d829a 0xa241d786f31242) (w 0x1eac40983270502 0xb5c07a89a30156 0xb8c3a188f102ba 0x9140aa88a5029a)) (q (w 0x3d607a83250baa 0x5361a683570535 0xc7414380730149 0xe2c1c785d5014b) (w 0x1d0a07ac24501ea 0xa0a0aac1290256 0xccc43f415d8baa 0x5c444741899126))) (q (q (w 0xa4c139417191ae 0x6461a5875a8317 0x2cc415082391d01 0xdfc55341978cde) (w 0x4441988c2d0706 0x7261498b9a8383 0xedc111830719c1 0x2ca44ae41e38772)) (q (w 0x3bf41138732840f 0x84e05388828413 0x2fc2022c04501a9 0xd2439040d58792) (w 0x338432880108433 0x20240c184cc8473 0xfc64742578f42 0x3244593425b8cce))))))) (q (q (q (q (q (q (w 0x1743a042738ca2 0xa8605382931686 0x33846b88b6908f1 0x3bf43e882b7003a) (w 0x13ac280820908ea 0x17438f874104e6 0x22dc41e826d09b6 0x16dc053865111e6)) (q (w 0x57c1f542739e7e 0xc141448231071a 0x1d468183b500c2 0x9cc5f6866713ba) (w 0x29c79f895d0b6e 0x68c2828cc480eb 0x1d0439b8971144a 0x194403a89071686))) (q (q (w 0x4445204075814e 0x86c4bc42738662 0xb0e12285d50506 0x2e62178cdeb12b9) (w 0x1d543f982070ade 0xaa448387ad08ca 0x23646708d1f0556 0x257412285d511ca)) (q (w 0x81c133866a840f 0x502103cf3f05e2 0x21e40af82890666 0x15c41c78dc9121a) (w 0x81c0ea81d916fa 0x257412285d51e7e 0xccc4f08992840f 0xe2c4868879059a)))) (q (q (q (w 0x3cfc0ec8b7d0ae2 0x91414182890586 0x2444bc81e10baa 0x2e62178c95d040e) (w 0xbc434f8d2b147a 0x3cfc10380910586 0x257412285d511ea 0x2ff479f4207902a)) (q (w 0x16dc2ef890685e3 0x241a17acf3f0b62 0x19aa178c2f107a2 0x136c79f876d05ea) (w 0x1ac17882070092 0x81c02484db102a 0x81e47988b7107a 0x68c0d0809307e5))) (q (q (w 0x6b46b58a710f5a 0x143428887f30356 0x26ec29b853909fe 0x22dc41e82f50ed6) (w 0x19ac47288d911e6 0x2fb4584866903c6 0x239422d8f3f040e 0x3e4c79f8bfd120e)) (q (w 0x241c33585b111ca 0x1eb2049cf3f17fa 0x144423287f3035a 0x24342708d1112aa) (w 0xc1c5388ce11aee 0xa241da8327042a 0x241c30481e30126 0x2fb45fe86691612))))) (q (q (q (q (w 0x239446c8f3f040e 0x114477e846a8127 0x78e14488e51e7e 0x241c59585651b85) (w 0x34e427085b10b3e 0x8ac10e890d1a06 0x78c28481d51aee 0x1a8c11f821514e2)) (q (w 0x2fb41da88e5007e 0x24c6f5804909b6 0x81e4ae82891e7e 0x61c3f985db1029) (w 0xa241dc83b514de 0x81c2cd8d0285e3 0x29c41788ce11aee 0x21e4351823f042a))) (q (q (w 0x136c5f683b5007e 0x1d044b88deb0092 0x257414481e30a6e 0x142447288d91e7e) (w 0x295c17a41e38126 0x142447285370e76 0x23620f1c1e30126 0x12428488e500ea)) (q (w 0x37ac03ac8150126 0x116c0f1420792ba 0xa94030823883c7 0x91479f85b70556) (w 0x17542b9421592ba 0x31bc10a890703c6 0x24c472895d00ea 0x37b40204075840e)))) (q (q (q (w 0x18428485b1119e 0xab467587a11552 0x372464388d70512 0x1754469838b061e) (w 0x5ec2934061848a 0x85c33383a50942 0x177c2f085b104ba 0x297c020873b14ae)) (q (w 0xbe423283770a12 0x86c05283228127 0x2c2433482cb191e 0x128c1d683270126) (w 0x234478b84651d6e 0x3cfc0308bed1062 0x914643838b18de 0x372410a88d70512))) (q (q (w 0x1d4328895d0baa 0x1d432888cf016a 0x54c2208d6a8127 0x13c0d489cf031a) (w 0x57c4ae83771802 0x1d432888cf0a12 0x42c7708d6a809f 0x85446b815f02b2)) (q (w 0xf5424e88cf0a12 0x31bc6978303009e 0x8e45548a5f11a6 0x24c3d082a90546) (w 0x1d432885d51b92 0x2574122838b1e7e 0x1adc2718c2c814b 0x4c40f0810b1ad6)))))) (q (q (q (q (q (w 0x31c021897902ae 0xf5424e80a5017e 0xc0c4368a5f009e 0x37845548d2f162a) (w 0x1e8415482a30472 0xe2c643815f0126 0x17544698dc918de 0x19440308bed048a)) (q (w 0x13e4ae8f3f00ea 0x25742ea82891b91 0x21b45e3880880c3 0x91468f856e8127) (w 0x31bc0398b990baa 0x257412281d50586 0x378439f8d8a814b 0x34fc139854110da))) (q (q (w 0x3cfc04880731ad6 0x1840278a7111a6 0x1d432885d51b92 0x914052838b18de) (w 0x1504695407392ba 0x24c2ea8de103f6 0xe2c039897903c2 0x19444698f3f014a)) (q (w 0x29c44ae824500ea 0x6c2030c061009e 0xe3c5548187055a 0x234c6438ceb1a8a) (w 0x9142ea8dc90716 0x2574027806117da 0x13e03a86511e7e 0xfc2db88bb05d9)))) (q (q (q (w 0x1ce467806184b6 0x27a049c9b7161d 0x1a8c1aa83511b1a 0x257403a865111a6) (w 0xd4419f40a59e7e 0x2574417823914e2 0xc9c03a86511e7e 0x23540a88b68817f)) (q (w 0x21b468181e70b3e 0x234c713835106ca 0x13c02480750ca2 0x31e4ae823f1e7e) (w 0x30f42f98a7b119d 0x36841af886d11b6 0x24fc36a8279018e 0xec40d186b30d6a))) (q (q (w 0x13c02480750ca2 0xc9c1c6815f0462 0xe2c11f882f14e2 0x235a063c95d1e7e) (w 0x9546b141319a72 0x1b2436781eb046e 0x68c13a80650cfa 0x43c08689211296)) (q (w 0x37c52086f30eda 0x235c14989871516 0x88c11588db1a72 0x20c4457820b06b2) (w 0xfaa06fc30d064e 0xe2c0af81538462 0x235a0c6c293071a 0x2e942d885b70bbe))))) (q (q (q (q (w 0x194479f844b082e 0x124471c41e380ea 0x7ae144829311ae 0x3442103cbff0a6d) (w 0x3e1423b42158c12 0xc6c052425b97fa 0x2be2052c38b0d46 0x142446782cb9a66)) (q (w 0x29bc1af866902be 0xd2c00842f1860e 0xb3405f42f586a2 0x234c09f80a7018e) (w 0x8fc6b5804f0092 0xbc403a865112ba 0x29c417a886d0222 0x1d43288f17136e))) (q (q (w 0x257411f8f3f1ad6 0x12408880ca817f 0xa241188d6b009e 0x108a063c0bf076a) (w 0x2aac03088d705ba 0x252c0af8763071a 0x2da413a83eb11aa 0x743d088cf012a)) (q (w 0x234c0638a71035e 0x8c46b5804f0092 0x2fc1db83b50512 0x19444368f3f12ba) (w 0x444538406180ea 0x1e8412b84cd1362 0x13c02482270572 0xed414482311ad6)))) (q (q (q (w 0x18446d886d017e 0x29c2063c0750ca2 0x6bc28488cf17ce 0x31c00882c516fa) (w 0x18446d89dd11ae 0x12403a865110da 0xed411f8d6b009e 0x3cfc4ae80bf076e)) (q (w 0x12403a8651106e 0x1cc0244061809e 0x184643838b009e 0x1d4328895d1e7e) (w 0x257403080a480e7 0x127461d82ca814b 0x4445548cbf0a12 0x29c44368b99191e))) (q (q (w 0x30540d78df5119e 0x2941da83b700e6 0xe2c1c78c8702be 0x234c79f895d00c2) (w 0x1866b580750ca2 0x323c012c4770049 0x1ce1c58c871732 0x96647802505d9)) (q (w 0x14c2052c1111549 0x2945388159036a 0x11dc33488d7058e 0x12403a86511e7e) (w 0x1845f68d6b009e 0x233c0c1895a817f 0x5642678aa31362 0x12446b80a514e2)))))))) (q (q (q (q (q (q (q (w 0x1d4328886d009e 0x31e0308bed1ad6 0x16dc10480e10d99 0x89405f80c70b9a) (w 0xb740758235044e 0x234c16680250ace 0x1cc03a865110da 0x257479f804f00c2)) (q (w 0x2fe2ae8048804b 0x13c01282891ad6 0x324062402592ba 0x29940818bb2818b) (w 0x1d432880251576 0x13c0308073047e 0x78a012c95d1e7e 0x116c02e871f0eda))) (q (q (w 0x20c445788d1014e 0x13c02480750ca2 0x1ce0308bed1ad6 0x9ac5d280710f4d) (w 0x31e11f85bf1612 0x35c431085bd0111 0x31c11c408986c2 0x235c05d8a710112)) (q (w 0x79c6b580251a72 0x1845f6804f0092 0x1d432888d310da 0x3cda044c95d1e7e) (w 0x17dc0f380a71c62 0x26c445e8183062e 0x2ec538808906d2 0x35ac69c88d70526)))) (q (q (q (w 0x79c012806117da 0x1944436804f0092 0xc52044cf3f00ea 0x1d4a05dc1110662) (w 0xc5c2fb85571722 0x7426540c783ce 0x42c0c180c989da 0x2ec53880a7018e)) (q (w 0x2fb46b580890ad6 0x13c02481e700c2 0x22603a865110da 0x60c08880c914e1) (w 0x21b46b5804f0216 0x12205dc0750ca2 0x35ac02780c79ce6 0x224064c6e70d0e))) (q (q (w 0x32418a40898176 0xccc027804903ce 0x1944436806117da 0x276c53040bb80ea) (w 0x4c2064c291012a 0x2afa065c56b0ada 0x10b47bc40e18b9a 0x2a2c5da84dd09b2)) (q (w 0x235c1498b8d0ece 0x22bc46888cf01c2 0xccc06487a11062 0x236c05d80cb03ce) (w 0x3cfc2a985410112 0x2fb46b5804f0092 0x1d4328886d00c2 0xa4c2514089804a))))) (q (q (q (q (w 0x30bc5be82388177 0xcc41998a7111b6 0x3cfc2848b090176 0x1845f6804f0092) (w 0x2ee26780750ca2 0xccc19783fb0775 0xebc73085e10652 0x1d0439d86fb14ae)) (q (w 0x235441880bb0a6e 0x13c0248bed0526 0x2ee03a865100c2 0x116c05d80b30a71) (w 0x35ac41888af11a2 0x1240308bed0526 0x19444368089009e 0x1d432888cf00ea))) (q (q (w 0x2241fe88d68113 0x1d432888d31e7e 0xff479f4089804a 0x9403a865111a6) (w 0x109c22d88ce804b 0x2344053805d0e3e 0xf5c6b58831115e 0x9446b82930112)) (q (w 0x1845f6804f0092 0x1182012c0750ca2 0x235446b83dd014e 0x233c45e8b690b6a) (w 0x13bc27684f1008e 0x12403a8651099e 0x1782023cd6b009e 0x116c02e80898eda)))) (q (q (q (w 0x235c059c293014e 0x2344467801d0b6a 0x1d43288831115e 0x2fb46b5804f0092) (w 0x11c323856b00c2 0x2b8a023c02506b6 0x2ee0278541003a 0x17342d387a70cd5)) (q (w 0x2ec71c82490b6e 0x2ca05dc95d1e7e 0x745b488d50ada 0x20c445788d1119e) (w 0x235c02388db1ad6 0x2fb403a86510176 0x11e027804900c2 0x83412882f91899))) (q (q (w 0x12dc52489b51482 0xe940bd81788167 0x94417c805b071e 0x29040598231041a) (w 0xddc25b8a49136a 0x8fc1938e6480b7 0x57c032838f010a 0x2ce1bb817b0862)) (q (w 0x2e5c0b1897d07d5 0x42c46980b30fd2 0x29c0c682e300b6 0x2ce46888310526) (w 0x19fc38a842f119d 0x1d0438f88330166 0x43c457805d0eda 0x634171805b021a)))))) (q (q (q (q (q (w 0x1845f68293014e 0x2344418804f0092 0x29c46b5895d1e2e 0x9403a8651008e) (w 0x92403988ce8167 0x257403a86510166 0x1240308bed0526 0x82411c4073809e)) (q (w 0x14e428484511612 0x29c479f84d515ca 0x194403988d7008e 0x1cfc00840b380ea) (w 0x233a008c2091dfa 0x25740128e6f0166 0x194403988d70b6e 0x248439b8f3f00ea))) (q (q (w 0x122059cd6b034a 0x2ee6b5804f014e 0x9240f5867b0479 0x4ac094883300b6) (w 0x3c5c08580b3117a 0x12441888d111a6 0x35ac4ae8025009e 0x16dc2e6806117da)) (q (w 0x1d4328807311ae 0x354a02dc0bb1e7e 0x34cc5d28bdd046a 0x112c29c8417099e) (w 0x1ad449089c10e6e 0x233c05d804711a6 0x44366854108a2 0x257401285b51cde)))) (q (q (q (w 0x1cc46b85b70b9a 0x2ce79f80750ca2 0x111c79180df1c35 0x150405981a302be) (w 0x16d473780110d9a 0x13c02488d306ee 0x11c538895d004a 0x17340308bed1ad6)) (q (w 0x194403988d70b6e 0x16c05d8f3f00ea 0x9623d880a8023 0x11e024803f1ea1) (w 0x202c45f8bd50f91 0x50c519404f91c2 0x19bc52e86cc80b7 0x1ce172801080c3))) (q (q (w 0x238a03ac4391b25 0x924703406380c6 0x2ee26185688167 0xeb2012c0251025) (w 0x1bcc2ee88a51e4a 0x32635a892114ae 0x37e48582931155 0x238c3f88f4f11ad)) (q (w 0x40e3ce880a81c3 0x4367398a311ca9 0x238a087c0a71021 0x4c67a3812997e6) (w 0x9240b1ca89071d 0x21c02b41838cde 0x7b44394057800e 0xfc36240878322))))) (q (q (q (q (w 0xc845088567106a 0x28340438073170a 0xdf2043c073063e 0x28340ee854b163a) (w 0x153c33388fd03ae 0x21e03980870aa2 0x153c58e86671901 0xd2c2a5855103b6)) (q (w 0x9a0c8c08706a2 0x9e1a8834b032e 0xd2c721803f171d 0x6440138c0506a2) (w 0x37c2013c08700e6 0xc1418f8e1904f6 0x19bc30d8f051b42 0x2cc443940878cce))) (q (q (w 0x64419382148323 0x6441a980550b42 0x19ac28480870c4a 0x21e4ef874f0cce) (w 0x16720c8c8430209 0x65e15381ed06a2 0xa6c0e58d490f95 0xa2415782ad06a6)) (q (w 0x72e3378cf710e6 0x16c40f1cf47040d 0x28746d082ad0512 0xc7c5548509010e) (w 0x27240d241eb8696 0x81e5c380911e8e 0x1f5c4638c3711ad 0x241c409820702aa)))) (q (q (q (w 0x42c6d082ad03d6 0x142450e82db0646 0x7ae1a5831f1552 0x39c185866318e1) (w 0x25cc19081b101de 0x10d2073cf1905b2 0x2a2429680710332 0x186c18485411c1e)) (q (w 0x6c2077c66f0cd2 0x198c185818f0276 0x78a077c32101de 0xa240778aa90a12) (w 0x287413d80e703f6 0x368415681eb03f2 0x1d3c0e5880f0696 0x4ee043854f0b62))) (q (q (w 0x223c07782db1521 0x7ec13d80e70276 0x287415681eb03f2 0x72c407834b1b42) (w 0x21c3a785b10a9e 0x21e04385bf004e 0x21c01386551125 0x2534043c08711b6)) (q (w 0x3be013804901cf 0x2cc2073c02701cd 0x1efa09dc0e706aa 0x4ec1e3418f92a6) (w 0x9c1e3413b804e 0x150404389ac8397 0xc1416d8db71b42 0xc8c1908ca71d62))))))) (q (q (q (q (q (q (w 0xd2c0e5813b0cde 0x39e07381ca810f 0x248a0f1c0271299 0x1fc31084bb028a) (w 0x21c1a580e703c6 0x21ca03fc34b076e 0x21e31683551982 0xd54660819710e5)) (q (w 0x4ec13680ef0c5a 0x2f5a03fc07f0396 0x582073c21b029e 0x1132077c02700fe) (w 0x175c7ad413b88be 0x29c04b80490f2e 0xfdc05c41458122 0x9c5b4861e82c3))) (q (q (w 0x65e6d082d70696 0x72e6fb85670385 0x78e2ba80f316d5 0x24042ea8561149d) (w 0x240f1832515c2 0x168c6ff41e385ca 0x7645cc41eb86ea 0x836053818c840f)) (q (w 0xd6410ac073063d 0x153c3dd423983e6 0x95e4d28278847b 0x346a13dc6130c01) (w 0x1540c842918ba6 0xa6e0048a508323 0x31ca0e5ca830395 0x74c02b42af8bae)))) (q (q (q (w 0xb5e529859480af 0xb9a16cc3650ef1 0x3e45e142dd8ba2 0x1461e5805081f3) (w 0x2ca099c1330595 0x72421840b39652 0x576122815c8597 0x352171c62d0465)) (q (w 0x17345d740d5879a 0xbb61a78b4c85cf 0x2a028c46900a1 0x135a178c36306ba) (w 0xbee0f382f58ada 0xe3433480bd0c09 0xbfe2698d1085fb 0xf2181c4850349))) (q (q (w 0x2a7c3ff4309815e 0x116c54d89548617 0xc4627d8ba8861f 0x4a18dc0ef0b69) (w 0x154332401381de 0xcbe2a8854f11ea 0xc8418f810b0789 0x51e4ef8146867f)) (q (w 0x19bc3a28daf001d 0xd1e7198692801f 0x754009835501cd 0x160c71e896e81cf) (w 0x4a1a5c01306aa 0xd2c0734087810e 0xd2e592881881cf 0x27a21a8c7310025))))) (q (q (q (q (w 0x39c17680871662 0x39e009835510b2 0x2da203fc07f1329 0x39e1a880e701de) (w 0x19ac5d280b30f4d 0x8d40438df704ce 0x86c338827d032e 0xd440738215004e)) (q (w 0x4c1aa862d1982 0x4c6458e68804f 0x9c024803f11d2 0x9e0138046810f) (w 0x202c738828906a1 0x78401383210216 0xd54024803f010e 0x4e18d807f0026))) (q (q (w 0x205c012856d14f9 0x19ac2d885b71026 0x202c769881709c2 0x1ed440480550dfe) (w 0x9e03b82c2804b 0x3ec1338f4b1c25 0x91c03b8a2104fe 0x18c40e281fb03e2)) (q (w 0x11fc30181fd128e 0x2c0429f8481097a 0xfe3378daf00aa 0xaba013c0271a7d) (w 0x11e6ac800f0afe 0x1fe2f5859f1a3d 0xa942f68da90b55 0x21e2dd823b133e)))) (q (q (q (w 0x28a2059c1831a7d 0x384c14140e78b96 0x9342f440ef80ee 0x10dc2dc86cd0bda) (w 0x2a241c78c9e81f7 0x9e4118814b001a 0x29c226871f0d12 0x86c1eb80a908a2)) (q (w 0x7a4148894703c2 0x16ec024800f0afe 0xf3c514847f008e 0x2532023c06f0cde) (w 0x129c21080a98306 0x11e1e78be9008e 0x172c13180a90239 0x19bc1e78a2917d2))) (q (q (w 0x7a6172894c832f 0x33c2123c9f317d2 0x21b2126c0a7160a 0x21f213ec7c70222) (w 0x9f432687d50222 0xb3466e824d04ff 0x58c08e42a58d5a 0x10a468841638cde)) (q (w 0x193428988e91222 0x934236827d05de 0xc9c1158cdd0bde 0xe2415282bb076a) (w 0x12400e82cd02c6 0x28a42dd800f004e 0x65c1238c9f0cde 0xf2c02a804701f2)))))) (q (q (q (q (q (w 0x27cc5f48c6b079e 0x18042528609183e 0x29ec43e404788fe 0x3e647489110faa) (w 0xd401d89a302b1 0xbe09284c9005e 0x19bc35e8ea119f5 0xd14449403b8486)) (q (w 0xfc65541978f7e 0x19bc5a7862b097a 0x1aaa01fc2e5008e 0x91e1ea82438cde) (w 0x3c1ea8027195d 0x11c3378d290486 0xfe01f82e50a9a 0x90e30086390991))) (q (q (w 0x19bc01f881b048d 0x321201fc54d008e 0x39ca123c2af044e 0x78408882cd13ca) (w 0x52a152c66f0ad2 0x1ad436a82790462 0x68c6be87de855f 0x21b40a282af1912)) (q (w 0x7841728055054a 0xe3a0a2c66f0ad2 0x98613082a59816 0x9861308c0b0331) (w 0xabc1308c890f65 0x1540a287c7014e 0xba40238107000e 0x7842a681f70f0e)))) (q (q (q (w 0x12433783e90ad2 0x1bc01f81fd003a 0x5166ed866a807f 0x19bc544823f0295) (w 0x15a41108d1d071a 0xfc30384bd0ac6 0x273201fc54d0cde 0x2ae466a86771c8e)) (q (w 0x332c0168271016e 0x70c00e8049076a 0x107c118823b04be 0x1bc12987470866) (w 0x18ec50f81e10ad6 0x11c40d83d50c06 0x158c1108d1d0af6 0x120425e85690a9a))) (q (q (w 0xb6337803f0c0e 0x34740168b0919d9 0x12f42b185690442 0x153402a866f0c0e) (w 0x28842df894c805b 0x7fc18c8f190482 0x15a42a681f50f0e 0xb425e848105d6)) (q (w 0x2c2205bc66f007e 0x130c19141fd80aa 0x19bc2b285690c76 0x12e42af864684a7) (w 0x984121856284c3 0x19bc129831d0632 0x2ec19142438c02 0x7f43c3815103ea))))) (q (q (q (q (w 0x11c33782430c56 0x2dc300802d0a9a 0x223c1a48c768177 0x30f419c88da83eb) (w 0x7f6515865514e6 0x2440fe81f5110d 0x1f45f28d89082e 0x564376806f0afe)) (q (w 0x184c1668787045a 0x3ec2cb406f8aca 0xf54309806f03a6 0x35a43c3406f97f6) (w 0xf5425c806f0456 0x19bc5fd85650ad2 0x3ac2a6804700aa 0xfc05d8c9f01e2))) (q (q (w 0x1be05b8601005a 0x74c0f8824b0295 0x1e1c696820080fb 0x242a6806f00fa) (w 0x2dc05d8c9f001a 0xfc4a6802d007e 0x6040648e34805b 0x6640a18cd519ba)) (q (w 0x2a2403b8a43020e 0xed408e800d0306 0x16c4133823d04d2 0xf2470484131452) (w 0x15ac33781d30b26 0x291201fc049003a 0x33541f5893515be 0x11142d3406f8286)))) (q (q (q (w 0xa45318075011e 0x8c42b581b300de 0x941da8227045a 0x184024801d0a26) (w 0x3c113866f1b82 0xb425a863b007e 0x2e7a014c055008e 0x1cdc39d8a2514ae)) (q (w 0x336c49a866f1686 0x22c0688a2880df 0x24466a80cf00eb 0x3e9414a89c480fb) (w 0x143c06f408f9e8e 0x106418189c504fa 0x29a2047c45b011e 0x25c413c81a309fa))) (q (q (w 0x16c45a0876d0d12 0x40c04784170b4e 0x336c03e893500de 0x8c411682270052) (w 0xfc6e08061001e 0x154337801d0092 0x18ec2b5802d008e 0x8ec0664029896a)) (q (w 0x3eac5168108807f 0x1f6059894c80df 0x10e42d340298052 0x384a05bc66f088a) (w 0x164205dc66f027a 0x13ec44d40c988b6 0x40c2898085011e 0x3362047cce719b6))))))))) (q (q (q (q (q (q (q (q (w 0x336c673808f137a 0x8a405d836519a6 0x8c40308daf064e 0x74c07380b71b82) (w 0x39ec125408f8cde 0x1a24022805a8177 0xed40d985350e82 0xf43448aa0808b)) (q (w 0xa2410d82250e82 0x66428980450a6a 0xba45ab8389020e 0x12ec25c86070176) (w 0x23c32384cf0966 0x39c11880b719b6 0x19bc0e98dc100c2 0x12400e804700aa))) (q (q (w 0x289c5a1404580fa 0x186053805b998a 0x23e007823f1299 0x942c88061078d) (w 0x1c408381990a26 0x340c18a89082e 0x114047811d0b5e 0xa403e801d0092)) (q (w 0xa6337804700aa 0x3e4729864d04f9 0x1ac439c893f19ce 0x2dc66e81990a26) (w 0xe240838cdb01ce 0x47400e8049047e 0x38c24081830166 0xa4676862b169e)))) (q (q (q (w 0xa602380550cde 0x2d5411f82391c4d 0xb9458e811d0386 0x25343378daf0306) (w 0x11651b802d008e 0x1dec0d140298052 0x1f401440619c6a 0x6dc03a81988053)) (q (w 0x3bc08e4071832a 0x38c711800f0476 0x1d6337801d0166 0x68c02d850504f9) (w 0x25c467380a71ca6 0x144c01286b10e82 0xb941c4819919b6 0x2a402480550496))) (q (q (w 0x3c0738ae9016e 0x12cc301866f1b82 0x11c25f8075020e 0x182403e86010902) (w 0x3354030405b8052 0x6cc37980571242 0xc9c0388c5d004a 0x384c191801300ce)) (q (w 0x1dc1208a4b01c6 0x19bc00381831512 0x12fc03a8107005a 0x1243008481008e) (w 0x154014860900fa 0x472014c05b03a6 0x16c0e98029011e 0x70c11c862a8053))))) (q (q (q (q (w 0x14da02bca37163a 0x391428980251ca2 0x6dc228803d0216 0x14420a8a67015e) (w 0x12c1f2864719b6 0x41c16c83d50fba 0x7401680550012 0x47412580570092)) (q (w 0x16ec0078589008e 0x19bc6d780fb1452 0x29c1bd405b8052 0x1cd438587b903ce) (w 0xba430340719042 0x1a2460140758902 0x2bc66a8741007a 0x12fc66d80510fb2))) (q (q (w 0x2d3c02583e50966 0x1d4038805b07aa 0x474125823100ae 0x16ec007802d008e) (w 0x19bc6d780fb1452 0x12e0148049003a 0x15e02582491299 0x16e676838f05d5)) (q (w 0x27340128e330e0d 0x3cf40db8393032a 0x14c228805b05b2 0x12cc25e805119aa) (w 0x41c544804900aa 0xf542c5801d001a 0x28a42dd800f008e 0x105c0148daf01f6)))) (q (q (q (w 0x11433780570b5e 0x266a029c04b000e 0x1f7432384c90446 0x1140968053169e) (w 0x1c00683d50b16 0xb4023801d0096 0x3ec51485bb001e 0x116014866f1b5e)) (q (w 0x3c02280271299 0x36bc07d8a290b76 0x2b2014c66f0052 0x28b2006c009001a) (w 0x4a2022c10701d6 0x12e1da82b304de 0x32029c2f30ff5 0xaac14182dd0292))) (q (q (w 0x740938e22801b 0x16e25f8c1680af 0x238c473892b1891 0x1de185881680e3) (w 0x242203ec18910c9 0x23e43b88a50666 0x2a63358ab50769 0x7469686ef001d)) (q (w 0x9f46998b3c8167 0x3247198655016f 0x2ce01480b3004a 0x133c1a481af02ad) (w 0x116c29489750f32 0x22344478d370ada 0x1bc0598801110a 0x38c304805b008e)))))) (q (q (q (q (q (w 0x5ac13a405b805a 0x4d40c0868912e2 0x2a4024876d19aa 0x3d1c14482a70b22) (w 0x2c3c60a800f076a 0x16c449406f9612 0xb402a806f0166 0x16e07186090052)) (q (w 0x741b18d2d001d 0x1cbc4a985f48153 0x2a42c880c91456 0xb4014805b064e) (w 0x2a674288da80b7 0x12ac5a0811d0ada 0x12433583870b62 0xebc4c38289053e))) (q (q (w 0x1bec52b872f04e2 0x236a059c7810efa 0x1c3c39786551bd2 0x29ca05dc5910166) (w 0x1f429e82710666 0x16c07186090176 0xf1c016802900aa 0x2ee07d82e680b7)) (q (w 0x23646b8d330119 0xd242b680b30c6d 0x1954447887f032e 0x254a059c013011a) (w 0x2cc39740c9868a 0x3e5478640b3878e 0x15c05985f4819b 0x28a42d885bf001e)))) (q (q (q (w 0x16c69e866f0176 0xcbc05d802d00aa 0x304433780290be2 0x154769405b8052) (w 0x2943e940b38052 0x29643d89091152 0x219c3e086e31879 0xa402a8668819f)) (q (w 0x16c013801c81a3 0x1d423140e38cde 0x3b6c45240eb80b6 0x227445188a90f82) (w 0x2424499819281df 0x29c04281a301e3 0x12207cc6ad01de 0x218207dc0f9004e))) (q (q (w 0x74c2e183d500a2 0x204c270830e80a3 0x3ec40588170f6a 0x57c33580510d5a) (w 0x1461c58231071a 0x204c3c783391a69 0x20443ff88170f6a 0x25146f440fb9016)) (q (w 0x40e4aa892d125e 0x236c3d783111729 0x255208ec0fb0206 0x3d1c08e89091266) (w 0x86c1128308823b 0x105459f4127854e 0x8a469c812988de 0x6b409383b50456))))) (q (q (q (q (w 0x28440e6805115a2 0x38c02280eb0cd6 0xb402380550cde 0x1d42f88029065e) (w 0x12f425f80b300b6 0x2b5a028c0d10bfa 0x3442fe805112ca 0x2cfa028c05b097e)) (q (w 0x11c0c1899107ca 0x181c068c5f1065e 0x21ba075c02900b6 0x3ec66a811d160a) (w 0x42c0af8dcb035a 0x1f2406c8c3c823b 0x1f7a093c32710de 0x364582886d0eaa))) (q (q (w 0x11bc5ce8025024e 0x16f41ea841508a2 0xcbc0238055023a 0xb402d85f10052) (w 0x12408585b1064e 0x2ec059836f15a2 0xcbc33781251a9a 0x182430382cd0be2)) (q (w 0x1804014805b15f6 0x2c1208ec0eb0992 0x474385882101b2 0x1d42f88029065e) (w 0x16c57d8607059a 0x3ac264810b064e 0x1af400e812c81b3 0x3ac26480d9000e)))) (q (q (q (w 0x87411582290cd6 0x1d401480550446 0x36602d805115f6 0x3ae405808511c5) (w 0x204c43b8ad50f9d 0x8c407780eb0d0a 0x19ac2d880bb02c6 0x8bc35680490ad6)) (q (w 0x15433783b5050a 0xb342f88029065e 0x36401680b30c0e 0x4b40158031006e) (w 0x1d40288afb01c6 0x24cc07040d980b6 0x31407584a3004a 0xf5420a80ef08a2))) (q (q (w 0x58c2de82c70462 0xcbc016866f0176 0x11c022805b0be2 0xa433580490512) (w 0x11605986ad00aa 0x11415d82b90251 0xcbc02380550cd6 0x130c08585f10052)) (q (w 0x2bec071812d0056 0x364113805b00ea 0x16c337802700a2 0x16c33780268057) (w 0x19ac068805a804f 0x132430380550052 0xea015c0510056 0x235201dc179172e))))))) (q (q (q (q (q (q (w 0x3e468884ff011a 0x205a022c6ad014a 0x3ac0228811142e 0x19ac2d886ad01de) (w 0x3442022c049003a 0xa32028c95515fe 0x21ec48187d30222 0x6b4012812700a2)) (q (w 0x87401e8091015e 0x11456883b5064e 0x29540b1823116ae 0x133c2f8832f0cde) (w 0x182416684b90976 0xb402d8afb0c02 0x181c02480550052 0x7427b84110966))) (q (q (w 0xac0598047004e 0x1bcc14c80ee808b 0x9d415c894b0d5a 0x2d5c01e8091015e) (w 0x12400e81630462 0x11455e821b0512 0x7427b83c90822 0x12e43038afb004e)) (q (w 0x11c01584b30976 0x17c4014832f005a 0x1e1a013c0b300b6 0x514007402b9612) (w 0xcbc02d80270056 0x3e02a85f10052 0x9e08381b70335 0x33cc6298b1b0f29)))) (q (q (q (w 0x2fcc069402999ce 0xae40588e30f46 0xbc26481851969 0x4940158029099e) (w 0x105c21083cf004e 0x3c0c1b68b290cbe 0xec14482a304ca 0x19bc0438cfd0072)) (q (w 0xba42ff8ddf0a96 0x57c02a85fb0cd2 0xeba014c2e5001e 0x337435680ef041e) (w 0x156466a87068057 0x1cf466e802b0096 0x36a42108de70792 0x99c781841700f6))) (q (q (w 0xe3c0af866f0512 0x33c1498ce6805b 0xae3568cdd0056 0xed401585bb0d8d) (w 0x740248371005a 0x377c2a5866f0052 0x17ec33482e5059a 0xe3c0af8055001e)) (q (w 0x9a014c00f0a7e 0xf241e782c909da 0x3c0c01d807b0842 0x1b4415182650a7e) (w 0x377c3378cfd0072 0x3c2fd82e505d2 0xae014838f00aa 0x10e46f380b1004d))))) (q (q (q (q (w 0x13a479884330b26 0x191432187dd09ca 0x36a2013c66f06d6 0x9ac2f685ab00da) (w 0xf2016c2b50b76 0x2bc02c84bb0972 0x71c1e485590592 0xe3c03d84211bce)) (q (w 0x93466e402f803a 0xc9c20284c90216 0x1f741da86410592 0xb40178f411e06) (w 0x19bc29f8203004e 0x17fc1668ddf0a96 0xe3c33482e505d2 0xac024801d0052))) (q (q (w 0x8fc02a800f0bf6 0x377c602800f1bbe 0x154584894d001e 0x1f22013c00f1bbe) (w 0x2d64140402984e6 0x7b47b58c75064a 0x9c154800f0cde 0xaa43378c6c8057)) (q (w 0xbe2cf866a805b 0x3c02a866f0502 0x224a01cc0270552 0x164451581c112a6) (w 0x9c453983c70d5a 0x4840da403b8e5e 0x164422d803a807b 0x32e4264403b878e)))) (q (q (q (w 0x16f456089490e5e 0xf4030866b0d66 0x167c141403d8242 0xec01e80910cd6) (w 0x19bc6b7854b0a76 0xb40e6848100aa 0x38f469c821f03c2 0x14fc01c8221043a)) (q (w 0xaa4255802b001e 0x9c1548deb004e 0xaa46f5894c8057 0xb72015c02b004e) (w 0x19bc6b685ef0b3e 0xe627282c0805b 0x2ed201dcc551299 0x1dc40b803d8ada))) (q (q (w 0x2b9c59f40459006 0x11e3098b630072 0x204c14f8cdd008a 0x200c408878f1866) (w 0x9c2a580551016 0x11a025c00f0a7e 0x9c007854b00aa 0x1f414f84a2808f)) (q (w 0xf2028c887111e 0x235c46d829f0666 0x14432a886d11aa 0x167c1c5838704e2) (w 0x19a433585fb0a7e 0xac0078055008e 0xd440e8b18807b 0x197c2ff815f024a)))))) (q (q (q (q (q (w 0x146122838b18de 0x22543fb87d50586 0xa7c32a875504e6 0x193448587b1012e) (w 0xac66d8027001e 0x19744dd804080b3 0xa7c1d687db0df2 0xe8c02887e880b7)) (q (w 0x22143e382c300b6 0x25c14f864f04e6 0x16446e88d70f42 0xf466c8cdb19e2) (w 0xac025800f004e 0xecc111860c807b 0x89c361404b83da 0x74c33a8701063e))) (q (q (w 0x32446d405183da 0x195402cc8d50f8e 0x4c4578800f0a7e 0x22340c7888e80b7) (w 0x9c402d8893032e 0x15c02583c700a2 0x14fc0138131007a 0x2f1201ec02b001e)) (q (w 0x7b4414859d0b3e 0x2a2025c2ab0cde 0x182426484cf12ea 0x1544a68a9d1302) (w 0xd42b583c7048a 0x169405685eb1a9e 0x2dbc14282450b3e 0xc5a01ac66f1a1a)))) (q (q (q (w 0x17fc264810b1606 0x1024678803b059a 0xa0c2368bad0122 0x33742cf85b9001a) (w 0x7bc69c85eb1336 0x19bc01a81e10442 0x12c01684710a96 0x14fc013803d0556)) (q (w 0x1dd2006c02b001e 0x3c337858900fe 0x32015c0270556 0x12c016802b08a2) (w 0x14fc013803d0556 0x1c6c629400d801e 0xae3ec87410df6 0xb605b868b1631))) (q (q (w 0x7402480a7130a 0x16ca01accdd129a 0xee43787c9199a 0x17ac66e859f006a) (w 0x14fc024866f1a72 0x393a01ec01d0d5a 0x1acc07285431946 0x39cc1268f270516)) (q (w 0x29c01680a7096e 0xd41bb823104fe 0x337466c803b129a 0x11e400e86ad0092) (w 0x82c01e856b0b16 0x34007853f004e 0x167c6fb894c805b 0x19bc69c85eb006b))))) (q (q (q (q (w 0x183423c894c807b 0xf4110822b0b16 0x3c29f8027005a 0x17ec54e894c805b) (w 0x88c29f8ddd0c3e 0x336413f8a40807b 0xf43568bfd19ba 0xb414482bd19aa)) (q (w 0x74007802700aa 0x16aa016c00d0092 0xe344b6815f02a6 0x1f742dc894d0bd2) (w 0x190c3238cd50bf6 0x19bc1448223057a 0xe42c4800f0a96 0x314a01ec047004e))) (q (q (w 0x17e4264810b1cee 0x1f741ea8ae90802 0x17ac19387890b72 0x336401e87750bde) (w 0x3c2a5866f19ba 0xe42c4800d0092 0xb60168047004e 0xb422882090069)) (q (w 0x17a201ac00f004e 0xe633785ed044e 0x33743568a6b0499 0x162466e894d04fe) (w 0x824006801d0092 0xe401a800f0b3e 0xf6013802d08a2 0xec22e802b0f35)))) (q (q (q (w 0x191a015c6ad19ba 0xaf44a6802b0fba 0xd401e85ef0446 0x114410480390b72) (w 0x9c2a5866f005a 0x74024800f0a7e 0xa4c672402b801a 0x18a2016ccd901be)) (q (w 0xd667287db0cc2 0xe643e82730fa9 0x1f1a014c02910dd 0x12e139803d8c9a) (w 0x143c02e874115b5 0x12c4368869103e 0xe401480350a8e 0xb666e8cd9005a))) (q (q (w 0xa201ac45b19cd 0x202c44e88e30526 0xa6509802d006a 0x30cc40982930089) (w 0x396c053802d9022 0x202a01ac6ad01de 0x1514165402d805a 0x2ed43aa81bb09fe)) (q (w 0x116c02c8085137a 0x3c450c40398526 0xd4016803b0072 0x195c02386ad01de) (w 0x3c29f80550052 0xac006801d0092 0x64c39681a28053 0x24cc32a8345111e)))))))) (q (q (q (q (w 0x29c46b87cf1212 0xd60538038805b 0x19940cb85b10199 0xc9c19f85fb05ca) (w 0xa4c22d8059006a 0x19c02a80a7005a 0xb940c6402d8cae 0xb447183c71cb6)) (q (w 0xac00e800f0a7e 0x34024802900ce 0x32440b402d808e 0x204461988130f6a) (w 0x14fc023802d1016 0x19c015801d001e 0x3600680490052 0xb65748b111af1))) (q (q (w 0x17ec32c8b75063d 0x74c0078675005a 0x92452c402d804e 0xf3c2e5894d166e) (w 0x12fc63a86050c56 0x9c00681d30cde 0x14fc0158029005a 0xa40138967001e)) (q (w 0x36014800d03d2 0x1b02014c0a71025 0xae15d820917b6 0x1a5413f8e510a71) (w 0x114468680490076 0x8ac58585ef0b3e 0xaec1da8327043a 0x3c01382d90a7e)))) (q (q (q (w 0x9400680130cde 0x9c007854b0056 0xd8c53f402b801a 0xae00680270056) (w 0x9c00e83630ddd 0x2c9c699402d801a 0x24844e087370e42 0xd622d80610d6a)) (q (w 0x1c8410c86551a65 0x3201cc9210e6e 0x347a01dc0270dde 0x154337803b005e) (w 0xd2017c00f004e 0x942c883c7014e 0x9f201ac02b005a 0x39cc0d181031252))) (q (w 0x33540378039064e 0x16441e3813101f6 0x19ac0d686090b62 0x15401a8ad10cd2) (w 0x14fc023802b005a 0x340098049001e 0x2f805e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,1825580289944514897476308764278790),(5,1026919682631073927),(6,1094497319427506356),(7,1094498969232007348),(8,242),(9,1581239),(10,14362787926),(12,1441254696840339512),(13,76473745411448850015985837),(14,14966702233),(15,111234163051846610238963729),(17,100957333674372041076719688),(18,133605092425758),(19,1094497319427408040),(20,131948911910927),(21,1094507215569215668),(22,1094497319427408025),(23,9335146998616460574900),(25,1035927981531652239),(30,10201571352),(31,71939572589096243238903976),(32,1585329197751697425),(36,1425454),(38,9187550532427432247465),(39,8486466127795977912334),(40,75264598411070212209500329),(41,282270278373169389826809610246),(42,16309264599),(46,8782530966338704686193726175043598),(48,1288131758478581774),(49,1080981568514555993),(53,1072086299601892661888882589727),(56,931005871798895162593184219232),(57,12550856883),(58,1094498968694907027),(59,1116998272918429726),(60,1094477526070435974),(62,9150449853955188408377),(64,842274297670418578),(65,8855504605810728960144),(66,4169256925423617785887),(68,1945617168411000880),(71,9150666030035837517881),(73,7121285480150742540412),(79,68915671624570731549229206),(92,297137347494716231541116469282),(94,121510397894811),(95,842270998530490399),(96,166029410197518),(97,1945606172422307854),(99,157241839968278),(100,36574175471427284195876889),(101,9334845201358951080026),(106,999917328266371207),(107,76473745663674070125183129),(109,16617236399593237087901235419493253126),(115,9298240007917234913452),(116,16624574905800796888285198),(118,139104933011687),(119,74962256289195867029110840),(122,1080966727188471920),(125,74962256289190369471627294),(127,1012731670813146649329471389730),(130,1099011914909532372),(134,333304858486759446),(135,126450682683407),(137,436899197472727065),(143,74962256289212361784475745),(152,16107307089),(153,614047579331280521680648347670),(157,1504264402646474766),(159,1026926829993549984),(160,2398328957551734112270),(163,1139513522142937256),(166,8855270421928506237040),(167,76473745663680668939722921),(168,1040455773703315625),(170,8855405529915917942896),(174,102816149790862),(176,297137347494756763937762803746),(178,1914086472320417806),(179,117659959230487),(184,1080966172666748955),(185,2398328957552807895062),(190,31133049948863736691679246),(191,76473745663674068514472104),(197,11142342363015744405542),(200,134156727894237),(207,8412557569709464420508),(225,94018043199622),(226,98416089710726),(227,124804368777350),(228,508942495980576799),(229,1094477526070386822),(231,9298240007911865663622),(232,99515601338502),(239,23757471843),(241,1094506113641406611),(245,5030639292805109064914716025225368),(258,842274297670418566),(259,1089973926376087722),(260,139104395853993),(262,6899883986427813683231),(264,1589827299216908370),(265,14898421775),(266,102816686727334),(281,9150621010532305518689),(282,1026919682966642856),(283,1342104577746755594),(284,1121499123834757255),(286,130304208887976),(291,1040455770481967273),(299,56523849319566429298876430),(300,139104395927756),(301,9335137935334193168440),(312,12886425664),(317,1139547611231699154),(318,819738701105192983),(326,31131869222130632009891854),(328,133606233923750),(333,8486470650642897944723),(336,2292159902540341457798651953037343),(338,1288132309173919758),(356,9187577558973267247304),(359,69521130654015936266649614),(362,11289920815357093109778),(363,74962293218737005958660296),(368,1099011913835520147),(369,8486502173637977514081),(371,139104396001484),(376,8412584594056007590023),(378,36574175471421784959795225),(381,36574175471421784959868953),(382,9335151513211137122482),(383,4464634536726975143992),(385,4169401050506224386062),(416,2066283060076048801814),(419,837755294678491163),(421,138548129792015),(441,1116994424628682904),(451,12483428368),(460,106114617417873),(461,157232243326993),(462,1121529912375025817),(466,2515266397298923014271456770277404),(483,1523808),(492,53332153016342),(495,100953497265085985509793806),(496,12027736550504451858438),(501,1771099123350428139534),(503,281379259157627926092768140398049644469248166937772060),(505,123314123386405014953541657),(506,107295856132375647535620130),(510,139104396017840),(515,8560117965864955469854),(518,4169401058205087760431),(525,11437823592292419944470),(526,1486237360156401674),(529,8892357570357997478059),(531,1504246260704862239),(532,9298275989428407902297),(539,130857051988138),(543,435806883542358030672054009992),(548,106114214731921),(554,1094502268303753416),(560,508960090112966670),(561,102816283852946),(567,16107839632),(571,16980541681),(586,14564352151),(597,96768768483467),(598,12617969311018801094687),(602,1121530463943147702),(603,1771099123350428106766),(608,3800281511003024515097),(610,1121502421430042769),(614,1771099123350428106769),(616,8966189603542179037319),(619,4464580488031405129753),(649,16912711773),(650,123315045737123898500644930),(651,3431504269258613014542),(654,10588822942266880737311),(655,6774572422831445352316657853841474),(656,1860065814162825258),(658,11142342353119804121105),(660,436899747496976401),(663,869295894964707473),(672,16242229475),(676,31435871780638147534438414),(711,1117024664621465800),(712,16107651184),(713,1080992019110232232),(715,74962256325246109491724454),(720,136353804386393),(729,2066283060076048801817),(730,1974494),(753,136902150955161),(754,684613670324084766),(762,16644522104),(773,13872496542212319518776),(775,139104933011692),(776,20605407258874308076646580062158987298),(785,15680277460337350688838),(787,15939572200086308519950),(788,4169450602750603173935),(799,132506319282349),(825,14351864145614343323654),(826,1121521114201645228),(828,14315123789751604543522),(831,15089733908562725388294),(832,15089887040847405711394),(835,3514655),(836,3547439),(839,139104933011629),(840,1139543208419590174),(842,1135043455740551257),(845,8855473062466562695215),(846,3318037),(850,3514649),(851,3547417),(852,7084369463005371957271),(854,1116998272919207993),(855,1585335794821365789),(856,12987624852550708895836),(869,3186987),(874,3481903),(876,34155991687194967395319822),(877,3186995),(880,3383607),(881,105557411618831),(884,3547447),(885,14315123807345938333762),(888,80273610948675),(893,3547457),(894,3187015),(897,14647165200672710262850),(902,8855256894083166642233),(904,3187019),(907,360326455177199633),(910,3514703),(912,193521630584920),(913,1121530461929537689),(914,188572754477144),(916,3514711),(919,15436562534),(921,139104396050640),(933,436899746356125713),(934,2941263),(938,3579078221848289452046),(940,500916249596007452038377671161135122415682),(944,76473708765689471380701358),(948,1117010367815032890),(951,71939646596776408078729384),(952,1819518576525467666),(957,837755296490446875),(961,8486322008206566809616),(963,1026919683100868776),(964,1085492868750647441),(968,1585335794821455960),(978,130875075058983176161673230),(987,12322888965331752198158),(1003,1117024663345430617),(1004,12987642871347265273953),(1021,282270278373146871828672757766),(1042,837749804301860922),(1047,9334921798841869369497),(1053,29319808829440772280672285),(1059,1135006073687965820),(1061,1121529913381937353),(1070,6288141257870824840332470433357874),(1071,1914087023150120998),(1073,1121521666105114777),(1089,1818670),(1096,1135024762164027481),(1117,1080963428250927248),(1135,102258474082319),(1159,16913416378),(1161,783705507583754289),(1163,1035930174715650106),(1164,1504264404458881094),(1168,3383583),(1169,9335174031759029764248),(1173,1117019159009239136),(1180,2941215),(1182,133603213615131),(1183,3449209),(1184,1445722007819452472),(1187,133606233923782),(1188,1026940026482163865),(1189,3383599),(1190,2064570),(1194,4464634536726706651192),(1197,4169401058203879596054),(1200,1080943081916342302),(1201,3481959),(1205,74962367014717751138255046),(1208,3547423),(1211,307042076661049923723839471650),(1212,102816082608270),(1213,11142297321521979711530),(1219,1441214007528063023),(1220,188030850195478),(1221,1292558934397468686),(1222,68916963040788673358667911),(1224,1094477525801844870),(1226,1818799),(1228,8523395679932774531207),(1235,1288059732078305294),(1237,139104596893867),(1239,1022419930287661190),(1240,1121523864993988761),(1241,1139547611231568050),(1242,2398346971950243561486),(1245,3514721),(1248,3481935),(1251,3449143),(1257,508966138500882524),(1258,1094492919300546707),(1259,1139531664957218976),(1262,139104932995265),(1263,2072805),(1265,2398324453952576495638),(1266,1292563332980850710),(1269,3449175),(1270,2810143),(1271,3247018808625449877526),(1274,1292595222442278960),(1275,3209985700644520189978),(1278,3247018815225808371782),(1279,1288059733152096281),(1281,1117010367546597430),(1282,29319845718421472788291606),(1283,614090803816416128954730102918),(1285,1139547611231617208),(1286,869297544769192109),(1288,12550815883),(1294,132504104665263),(1296,133606502359210),(1297,2398346971951317434382),(1298,3383631),(1301,12483493912),(1303,1139547611231748312),(1306,2941271),(1308,3247018808625449869326),(1309,9335174029561080512725),(1311,13208413754460270542886),(1312,2398328957551734079502),(1316,1771099121151404851214),(1319,73450729886136376067539078),(1323,3481969),(1332,1035927975893524519),(1334,12549775403),(1337,12483739702),(1340,1693488165703065656),(1341,13872496542762679066649),(1345,133603213631627),(1346,13208332681418425950255),(1347,1042418959786412277015595376678),(1349,4169256925423617753102),(1354,8781546492180361756807),(1355,1080990361923018823),(1358,139104597450972),(1364,139102986346675),(1367,132504104444049),(1369,1612416766616289350),(1374,1139543212178481356),(1376,3449191),(1377,999917328870465671),(1382,8486326530506415587462),(1384,9150454355355659141272),(1387,1094477526070509718),(1388,1094477526070542490),(1391,508963939007823920),(1392,133603213631642),(1393,16175128798),(1396,136905573990569),(1397,999917328870744214),(1398,6715398548333900587023),(1399,12987588777571517210712),(1403,69520318997255801788555286),(1405,1094498968359362743),(1408,134156727935186),(1410,2066283061724846407694),(1411,1441220604597829661),(1412,16980345005),(1414,3579064714900986707990),(1419,157786428866640),(1420,3579064711049407315982),(1421,436897544447148049),(1424,1657386792527863856),(1425,130307363135666),(1427,12988012083499487592462),(1428,12550643851),(1431,100616656593031),(1433,2066283061724846440470),(1434,1288059732078305297),(1436,3247018808627060531226),(1437,3247018815222519611406),(1438,3579064711049407315990),(1440,1657386792527921249),(1441,193521630584924),(1444,193522167455817),(1447,9298276039463033012434),(1449,1288077325875011610),(1453,67103352950441142543122578),(1454,2515308503280075497729613917339700),(1455,13208413754460270772294),(1458,1121529913046130869),(1459,8117346603139205382289),(1460,1892574),(1462,15973335193),(1465,1139544311555645621),(1468,1139536064882999453),(1469,133603213615274),(1470,139104932823221),(1476,8855473083357954695207),(1477,16980541613),(1481,134702725242923),(1483,10470252679),(1484,1089973926376145066),(1488,999917324843294791),(1493,12618009843415447429145),(1498,4169432579004432842800),(1500,999917328870269063),(1501,1071986468854669517),(1509,71939794040102617791955082),(1513,132504104468625),(1519,1121514516997619865),(1520,76171477315283916290687186),(1521,1121529913046163637),(1524,1139544311555875029),(1525,131947905630289),(1533,1071983720075436198),(1534,16980517084),(1536,14832705692),(1538,12550815917),(1539,133603213631661),(1541,157240564899854),(1543,1121529911972421813),(1544,139104933011682),(1545,1288077325875011598),(1549,7121285473553404272764),(1553,194068164837424),(1555,3800425643783286415385),(1557,1585333595798167632),(1558,2066283055127776673814),(1559,1121523315305160857),(1561,131947905556510),(1566,2066283061724846432270),(1567,139104530170037),(1568,102266662387880),(1569,4169450602750334599185),(1570,4169432588351825379376),(1577,16912613392),(1584,1135009369000501275),(1590,8781442908838773792903),(1591,12550791322),(1596,106115020095641),(1597,106114483224721),(1603,12550750355),(1609,8191327264457341853834),(1610,837768498281513018),(1611,1950085030084952078),(1616,8486502191235264069766),(1621,71939609680754869359984774),(1624,4169401058205691666463),(1625,11142297321521979711502),(1627,3209985700644520189966),(1629,8523422700980582056135),(1631,139104597213340),(1633,132504104665261),(1638,1035927976296177703),(1642,9664061455),(1644,16913006656),(1645,2064480),(1646,2064414),(1647,1504258906229702670),(1651,16913399920),(1652,12885925952),(1654,9298276039463032750258),(1655,138550679658550),(1656,16912924726),(1657,16913317990),(1669,76171477315281164759933111),(1672,4464634536726975152184),(1674,8966189603542111928454),(1675,1094505566838505638),(1676,1035945574924869696),(1678,1026919682631073959),(1679,1071958427885191337),(1682,121510397894802),(1684,1139541562776576173),(1693,73450730043779953600913542),(1695,124257364729994),(1712,13577348635934797389872),(1719,1523742),(1723,136902151110825),(1727,133606166700233),(1729,15503081502),(1735,134702725243055),(1736,1080963972637270070),(1740,119311374590104),(1742,1134986279256858705),(1766,819740354534367366),(1771,139104395952301),(1775,124806650757288),(1776,8412557571359201657000),(1778,136902151102633),(1779,111612980969628),(1781,12550799535),(1787,133603213631658),(1789,1094477526137757831),(1790,68915671629080378624761991),(1801,9298240007917234692266),(1811,1026919682631098536),(1817,85765866643483),(1831,9150620988537844391975),(1833,4169401060402902851606),(1834,1504242962169978911),(1835,11437373169657520111647),(1837,6442835983),(1840,1441214007528095791),(1845,968367938397724810),(1848,216198623187427350),(1849,157233317142550),(1855,106114617442449),(1871,1094498968627724434),(1874,16175055023),(1875,106115020071065),(1878,1121529912375124149),(1879,117570471175457090184601610),(1885,14362820694),(1897,139104933011676),(1901,4464621029226963206169),(1903,1753263),(1912,136902151151776),(1915,122406174417886809864421391),(1925,9335174031210213474461),(1929,1441218405574606903),(1930,8117382631936224346265),(1934,12214837302),(1935,16644022392),(1936,16913465464),(1939,1734183115005848895502),(1942,188022327369750),(1947,13208332681419566800943),(1954,1585333595798208599),(1959,3579078226246335963158),(1962,26296165934664916056399886),(1963,9187577548526832779416),(1967,100059182391311),(1972,1288077325338140697),(1975,1139547609419391129),(1995,9334561461385602465839),(1996,13577312604388260847663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570227 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19a433585fb1645 0xbe0078055005e 0x89c1da403599ba 0x269a01cc3650c8e) (w 0x25c4153815d0122 0x14e44ad87410092 0x21b44a68039099e 0xee3e3801304fa)) (q (w 0x236c022c3391db5 0x235c5f587c70076 0xee009886d11aa 0x133c4ad8de50091) (w 0x44402289110072 0x21f448587d5120a 0xb4015803b0c9a 0x9c017800d0026))) (q (q (w 0x336c01a800f0a7e 0x30fc66d400d805e 0x2df2007c00d00aa 0x2442013c00d00aa) (w 0x186c488402b8cd2 0x6b43fb402d8c2e 0x44458d8f4f0f62 0x303c3ea83b718c2)) (q (w 0x21f426784b309da 0x3ab41af881911ba 0xbe007800d004e 0x30b448281e70091) (w 0xe2c0af853f048a 0x225416f838d0c06 0x206419c81110caa 0x6bc73f403591ba)))) (q (q (q (w 0x3a9c28985290f62 0x21f401a87d5003a 0xac334881911ba 0x3c0068055005e) (w 0x144c29487b08057 0xbe46e8ea7035e 0x34446ce81ad0a25 0x1f54214833912aa)) (q (w 0x206443e83b7005e 0x185c183861b005a 0x3c006802b0c12 0x193453d87c68057) (w 0x1f646788739127e 0x2e4c030402d8cae 0x1d04344897104ea 0x12428980a70d62))) (q (q (w 0xedc15681ad057e 0xbe18383b50512 0x185c3048657005a 0xd66c7894c805b) (w 0x195c007802d003a 0x195c66e800d0056 0x25c3aa402d8056 0x28743fa87af0262)) (q (w 0xedc00e8ea7035e 0x1d044b88b348073 0x1f4c01787d90f5e 0x205c46d887b0072) (w 0x3430b8307005a 0xb60158657001e 0xbe099893d1299 0x2f4c024895b11ad))))) (q (q (q (q (w 0xbc28981ad0732 0x195c08884e10c9a 0xbe78e8f1f007a 0x21b43e38b350f41) (w 0x1f643a089710c9a 0x195c66e8657005e 0x12cc607894c805f 0x3c006802f1d5a)) (q (w 0x2212017c02b0cae 0x253201cc2df0c9e 0x1814240803b88c6 0x195c0068ea70072) (w 0xb4017802b0c9a 0xb630d80348057 0xb7c302848108c5 0x19a44a6402f801a))) (q (q (w 0xb40178055006b 0xb82016c01d001a 0x302a017c00d0902 0x64024838d014e) (w 0x33643a086fb12e2 0x253434a82df0a6a 0x1ab4012800f001a 0x30fc289802d0056)) (q (w 0x118a007c00d00aa 0x9c017894d05be 0x3e006800f0c2e 0x33cc0f38cef14d1) (w 0x9e40f084d10033 0x29c0d186b50daa 0x9140e8804919ba 0xe2c0af81750462)))) (q (q (q (w 0x19bc4a68a11071a 0x253416f800f001a 0x3e02a800d187e 0x12466e80a704ad) (w 0x27c03c823103f2 0x7840ee81d903aa 0xc841838669064a 0x3400782db097e)) (q (w 0xc1c01a402580aa 0x15416d84bf0642 0xec012800f001a 0x120419083070cd2) (w 0x3416d8055097e 0x2044a64025801e 0x1814183861b13aa 0x3400782db004a))) (q (q (w 0xee41118786801b 0x16ba007c9d7076e 0x28fa012c5a7047a 0x2812013c44d0e9a) (w 0x2af4517402b822a 0x161c1e683c90022 0x234c32a888a805b 0x125c5808a3a805f)) (q (w 0xbc5bc8cbf093a 0xbe00886130b6a 0x9ec4d983011bbd 0x155451a84b0806b) (w 0x15475d83dd022a 0x30445398a2b0a76 0x1cbc2b5834f06c2 0xd4239802f0b02)))))) (q (q (q (q (q (w 0x2ba40bf80110b7e 0xee600802e8073 0x13c47b7836902fd 0xe4517403d879a) (w 0x184c01783cd1e16 0x44307803b0b7e 0x258c79b88828073 0x4541ee84af0e4e)) (q (w 0x41429d867514e6 0xe426784e91d76 0x16fc397803d1456 0x183c01d8f0b16d2) (w 0xf341e580110c26 0x2292017c94d005e 0x14fc0c8403988b6 0xee008894d0c26))) (q (q (w 0xf2406b868f0079 0x133c41d8a72807b 0x3475d8ae900a2 0xec48b40478022) (w 0x44017800d1d76 0x13c45bc8cbe8077 0x184c4458f6f093a 0x223a025c011129a)) (q (w 0x11dc015805188b6 0x221c7ab867514e6 0x6440068ebb0a12 0x44017894d0c26) (w 0x35ba015c04b1456 0x3475d8a2b0226 0x35ba025c011005e 0x745bc87e1008e)))) (q (q (q (w 0x2ba4443804b09e2 0x2214347802b02fe 0x253430981911116 0xae01d8011005e) (w 0xd940248f9704e1 0x167c193866f1a3e 0xbc30981910c1e 0x1c945d5403b8022)) (q (w 0x29cc01d803508e6 0x235c5158f570cea 0x2de4347802d007a 0x233c0068ebb0a12) (w 0x152c267802b0caa 0x44309802f0322 0x44309849d197e 0x16c44e988d6805b))) (q (q (w 0x28bc2b5860f08ee 0x195428488cf005a 0x253400886130056 0x185c5b284b48057) (w 0xf742574025804a 0x3b4c4a6402d8e52 0x1c9a015c0110056 0x844390402f8c46)) (q (w 0xee01585f4806b 0x14d429c84570a29 0x1e5c0be87a8807b 0x26414a817c808f) (w 0x15e719877a8097 0x5fc02cc61315d1 0x240068d3a80b7 0xe3c16f813e80c3))))) (q (q (q (q (w 0x139c2634067871a 0x2fea036c00d08fe 0x341f18d7f1926 0x202a037c5d30a7e) (w 0x1ad203cc86f13ee 0xe6c22e809702ca 0x1fe1fc80da80f7 0xb9a040c5d31a2d)) (q (w 0x21e2e685b71776 0x35da006c00d0021 0xbf45bd8787029e 0x2a544c6408d8c26) (w 0x254409409f8156 0x30ac47040a58f56 0x3112054c8c51206 0x3dc57040ad8526))) (q (q (w 0x2be1728afb1d3e 0x2c63e3864d0fa9 0x21bc3e484d711cd 0x2de19c85b28167) (w 0x9142ea8e131bd5 0xf7426984ae8177 0x3362168976818b 0x19c2067c35b0641)) (q (w 0x7ec17140d1801a 0x420e40d383f2 0x1bf438883e10046 0x146c3ac86eb0a3e) (w 0x14e429b8b4909b2 0x1be45128a571376 0x622d86f30dee 0x8e1e485c305ad)))) (q (q (q (w 0x4206bc5d31a29 0x304400840818102 0x1d8c39b801e81b3 0x2f42fe8668803f) (w 0x4c11f820681bf 0x38e1b983b481c3 0x4c4d5825f0c26 0xee400d8ad081cb)) (q (w 0x6e0ec8013076e 0x19ac769808301c5 0x205a041c1d30026 0x1e417f887b13ee) (w 0x199c166860901c7 0x99c0af85090716 0x275c09f832706ce 0x541db83b900ce))) (q (q (w 0x4c07081d913be 0x25c457681a280cf 0x375c4b0878113ee 0x134c28489550c6a) (w 0x301203cc07901c6 0x3b7c00a8079059a 0xd9c1938067035e 0x25465b40798026)) (q (w 0xbfc43787a31016 0x98c166866b0a12 0x1e40af838f071a 0x6bc76f8049002a) (w 0x1e6009832700ce 0x2e2a071cc431025 0x242203cc0790c12 0x8c4727852515c6))))))) (q (q (q (q (q (q (w 0x271c36a838b1cae 0x2c1435986b5059a 0x1ebc08d8095034a 0xd9c03c887b102e) (w 0x12400e8015064e 0x19c0d78edf0026 0x379c2fd85ac80f3 0x97c13380eb8cce)) (q (w 0x6ac03c8a0d076a 0x6c2033c0e100ce 0x330c1598083030e 0xe3c00d8edf076a) (w 0x6e070806701ca 0x19c00d868f06e1 0x4c0ec81d301c2 0x30442cf808c8037))) (q (q (w 0x6c4ef860f01da 0x238a033c01113ba 0x238443787a30096 0x2c1203cc13110aa) (w 0x1ea2041c4b714da 0x1e2c3d7878305ea 0x1f32046c0a5012a 0x20c72781e70672)) (q (w 0x2042041c08d1492 0x1ffc409881705f6 0xc9c72b40958f6a 0x1acc1da81e7138e) (w 0x20c0d282890d36 0x20e0098095011a 0x1acc11889c70835 0x2360f381a51e4e)))) (q (q (q (w 0xc1c18082fd0021 0x186c16f82fc81c3 0x13c7298b8881cb 0x2aa428480a71ce2) (w 0x59c0248095017e 0x5407083b50512 0x3b7c03385a10026 0x238c2b680b2809f)) (q (w 0x2ce4738ccd11c2 0xed419380a71609 0x4c04a80830572 0x20c4ad88768107) (w 0x13c0a385a1059a 0x2540b380b30036 0x540338edf0092 0x256c54b404f8026))) (q (q (w 0x13c1c6815f13de 0x2cc2d08167012a 0x540338edf0092 0x4c0b3404f8026) (w 0xc5401686e68107 0x238443787c90672 0x168402488e7199a 0x3b7c009801500ce)) (q (w 0xce412d402d8106 0xce434840959206 0x25c437489ff062a 0x79c1ee84af0e56) (w 0x13c024801b012a 0x4c00a80670b42 0xb601680831dbe 0x1f343da80a70119))))) (q (q (q (q (w 0x20c76f8049005a 0x12461387fe805b 0x19c76f80150b42 0x4c01688750f7a) (w 0x13e1488010805b 0xed410d82270521 0x51c5b4853f02a2 0xb4008801b01ca)) (q (w 0xb476f8b6c805b 0x133c58c80e280cf 0x11c30c83d5082a 0x11bc66a80790c02) (w 0x174c2cc85bd0262 0x277c00a85b10092 0x195c04980eb02be 0x89411380670512))) (q (q (w 0x2e641c580df058a 0xed476f88bb0026 0x6c41783b7035e 0x27042134047805a) (w 0x20e09881a30d6a 0x204c405840708c1 0x11c1eb8cd50106 0x57c0098049002a)) (q (w 0xedc0d782c5044e 0xb441783b51dbe 0x101c29940478036 0x325c28483eb0e82) (w 0x19ac0988cd500f2 0x11c11885d30b36 0x12400a82c5044e 0xed41448edf0026)))) (q (q (q (w 0x6c41783b7035e 0x1734033815f005a 0x252c00f404780ce 0x335425b40678a4a) (w 0x7a041c7970236 0x1e3c409880b0a42 0x20a00fc38f0462 0x8c4024801300ce)) (q (w 0x2947aa4067871e 0x124009806710ee 0x1332033c38f0462 0x19c43787a30236) (w 0xa240248013003e 0x11da00fc38f0462 0xe3400f8423060a 0xedc0d78047071e))) (q (q (w 0x6c016882f076a 0x4c00a89df1dbe 0x14ec30380108037 0x26cc008401f88e6) (w 0x11e22f804a805b 0x42025cac3050d 0x6e4074406180c2 0x2c02033c1bb037a)) (q (w 0x42041cbe10c3a 0x179440b40939442 0x29616f8010812b 0x4205fc61b0021) (w 0x14fc00840df8c06 0x38e4c8801081c3 0x42072c5ff0021 0x186400840e98c26)))))) (q (q (q (q (q (w 0x3c6240801081d7 0x4207bc5fd0021 0xba400840f98c2a 0x4162f885408207) (w 0x42083cb4f0021 0x2fa4008411395ae 0x4764a38010822b 0x42093c84b0021)) (q (w 0x12d4008412992d6 0x4ce5f18010825b 0x4209acd0b0021 0x1154008413d99da) (w 0x50e6fd8010827f 0x420a2cdf70021 0x301c00841498c1e 0x53e60780108297))) (q (q (w 0x420a8cb730021 0x282c00841539da6 0x3b6076801082af 0x243a0aecb010021) (w 0x293c00841638be2 0x5ae2f8876082cb 0x4202ac0550021 0x2a1c008417f9506)) (q (w 0x60e56c80108303 0x420c2cead0021 0x7ac008418795c2 0x6360e580108313) (w 0x420c7c5f10021 0x1a3c008419183c6 0x16e02d80108327 0x420cacc3f0021)))) (q (q (q (w 0x1d4008405980b2 0x96012801080eb 0x42037c06f0021 0x2bc008406d80da) (w 0x35e06b8010815f 0x420cbc39d0021 0xccc01d40118106 0x27940d3408394e6)) (q (w 0x177c0b085dc8333 0x6c60068b6882c3 0x6ce7b484d5162d 0x32aa05dc0e10175) (w 0x306a0dac0071976 0xbe41d241b78cae 0x3984056825d042e 0x1bec22d8f99130e))) (q (q (w 0x1c8439d8a570e82 0x211c32688d2815b 0x76c0eb81dd13be 0x7064488910837b) (w 0xb220e5c56d0db1 0x125424183cb0932 0x6f41ea40f381e6 0x7560de8948839b)) (q (w 0x218a005c1bd0015 0x6f409441d7837a 0x76e0de8de08253 0x389a0eec1bd1bf9) (w 0x6f43c441e3837a 0x67e0de819e83d3 0x34720f5c1bd0469 0x6f417841ed837a))))) (q (q (q (q (w 0x16e0de805a83df 0x27a007c1bd001d 0x6f4008409f837a 0x7c60de83fc8023) (w 0x4e20dac1bd0369 0x1fe215813700fe 0x8520dec00d1329 0x7660ec834f03ba)) (q (w 0x776456811b1311 0x14b20fac655115d 0xa240f841f9801a 0x16d20fdc333075e) (w 0x395440241fd83f2 0x2a12100c7510e3a 0x22cc10083c3077a 0x8061df83bd0ba6))) (q (q (w 0x7440281670219 0x7642783bf077a 0x213c00e82010ce1 0x804068401d861a) (w 0x201200ec84f003a 0x2464458420183ba 0x80a103c9c10407 0x2d7c3a882038e3a)) (q (w 0xef401588b9041f 0x22d445983c3077e 0x265400e421783fa 0xef41014219801a) (w 0x80e0fe88b5077e 0x113c38c89eb0401 0x741df89790122 0x156c0f08219042e)))) (q (q (q (w 0xef41e182030ea2 0x81c393401d9166 0xefc1de880503ba 0x740d881fd116a) (w 0x91c0f68596803b 0x91407681511a52 0x24607085d70176 0x1f0c45c810b019d)) (q (w 0x27ac26a84d31312 0x246422d871913fa 0x21a41e083bf077a 0x201205dc8ad003a) (w 0xc7c08581e11ce2 0x213c14980730642 0x21a400988970baa 0x7760fe88b5003a))) (q (q (w 0xd3c1ac814b03d9 0x77600e886903ba 0xc94085810d1009 0xef42ea884f03ba) (w 0x744348073077e 0x19c20eec0d1021b 0x774296410d821a 0x4ac0c6410d821a)) (q (w 0x3cb20eec01d10d2 0xf0c1de88b3005e 0x2bc07088ad1172 0x74434810b03ba) (w 0xbe08681fd116a 0x38403a817f0de1 0x21a4017811303fe 0x83c459402f803a)))))))) (q (q (q (q (q (q (q (w 0xf0c1df83bd005e 0x7f445a810d1172 0xbc05d88b0805f 0x21a403981fd116a) (w 0x7d4440401d803a 0x8e40f1401d803a 0x8e4005402f83b2 0x2bc2d186708177)) (q (w 0x62433840af83f2 0x2bc095832503e6 0xbc0a1807303f2 0xbe009823f0386) (w 0xbc597834d03c5 0xbe0e1823f0286 0x2be0bb8175028a 0x16f42cf81150399))) (q (q (w 0xbe14d802e821b 0x35426380f10385 0x3c61e481d51cd6 0x204c11880291e4d) (w 0x3c43e788130222 0x1245c48877001a 0xbc124806f048a 0xbe122824900de)) (q (w 0x339c08680550cd5 0x74c01f402f805e 0x395c02f8052807f 0x1ba45a98c13062e) (w 0x102029c01d12e2 0x142c5ae40419846 0x37a078c01d0a1a 0x784070804f14f2)))) (q (q (q (w 0x24fc1898315059a 0x2b8c094404f938e 0x37c31c812c81bf 0x1bc08e808103fe) (w 0x34003899907d2 0x21c5fe406f81c2 0x2ee0ec80ba810f 0x4600880bf02b9)) (q (w 0x37e5a9815f18dd 0x1642086c1db0715 0x43208ec15502fe 0x2b340f9802f0296) (w 0x6c403980f50226 0xe2a07ac591023a 0xfa4040410d805e 0x16f408a81b48227))) (q (q (w 0x174c048809301c2 0x42c07b8ca08123 0xe3c0af81990cd2 0x21dc00688130052) (w 0x12407a8b89059a 0x71404880d10baa 0x15401780f519ce 0x1f3a048c10d0206)) (q (w 0x5e45c481ab016e 0x26541c7800f0092 0xa92007c81310ee 0x217401486e70d0e) (w 0x43416680f50092 0x2de0a989091026 0x34fc0728bb90095 0x2292025c0070baa))))) (q (q (q (q (w 0x54c484800f016e 0x29402a8ce701ea 0x24402580070206 0x3e006802f021a) (w 0xbe03780370225 0x2bba007c091001e 0x19c201bc8e300c6 0xbdc078404b8322)) (q (w 0x1cdc31a85350f22 0x1acc49083f1127e 0x2d4c59c8b3d13ee 0x23bc04780638236) (w 0x1642037c90910ee 0x7433f400f801e 0x2de00e87588123 0x1baa068c01d0e05))) (q (q (w 0x7433940e5803a 0x40e00e8ef681e3 0x12086c01d1d5d 0x743fd4005803a) (w 0x17600e805c8227 0x36a08ec01d07e5 0x7415040db803a 0x1ae00e806a8253)) (q (w 0x201ec01d0079 0x7403f4001803a 0x1fe0bd8346803b 0xfa0a2c01315a1) (w 0x1354613403f8baa 0xb4c07880e482ab 0x242a072c3130c16 0x22ac039820d03fa)))) (q (q (q (w 0xe2a078c8950026 0x1cc0788049048a 0x19c2078c819112a 0x50c102415d83f2) (w 0xddc078417580e6 0x14e401581c081e3 0x1ea0bbca250e6e 0x1ee46688190236)) (q (w 0x337c0af818702ed 0x2d440c834b0e2e 0x21f446683dd08ba 0x143406d407b80f6) (w 0x14d429c83f9002e 0x1a944dd8139026e 0xc4c599805f0dce 0x7205ac111187a))) (q (q (w 0x14d429c801702de 0x26ec09c81a1134e 0x5e08886a50d0e 0x124c07e869d0ee1) (w 0x7617b813701ba 0x14341fb80e50225 0x14d429c816f0042 0x24843a081a1134e)) (q (w 0xbdc00e86a10d4e 0x1b9c53d8637062a 0x44405a80170efe 0x135451c401789c2) (w 0x3843b7401d87ba 0x71409e40218ba6 0x88c0f540b5838e 0x73206dc285050e)))))) (q (q (q (q (q (w 0x182006c00d15d6 0x74405a40618242 0x2de05b8b42816b 0x7a06ec53b1565) (w 0x79c79b8317059a 0x31e06f80c6803f 0x304a01fc2a3007d 0x2443a440df8a3a)) (q (w 0x7e4571409183be 0x3f60fc899481cb 0x4866eb81951bbd 0x2da2086c10d0cf1) (w 0x7e4752413783f2 0x114c28c85368273 0xf608e803c827b 0x47609e833b0d02))) (q (q (w 0x30aa0b7c0fd0091 0x116c37c80011376 0x15142a38b408003 0x5e608c81a482ef) (w 0x5ee0dc818b1071 0x1020b5c99502d5 0x1ec3d84041853e 0x178412e80cc80f7)) (q (w 0xcf41a183a91ac2 0x34c19140cd8ada 0x3ac0f4417f83f2 0x48454e83870412) (w 0x253404380550e96 0x1da41088f448243 0x1cbc01d81211d76 0x36a090c887026e)))) (q (q (q (w 0x34c2ea817f1e2a 0x1243df81a90156 0x1d2c09480c9070e 0x8cc02a812b08b6) (w 0x208c444872f0076 0xfbc78940ab83f2 0x1ce414b86fb127e 0x22245a18adf0e82)) (q (w 0x2d9c620820b1046 0xe1c0d480551e2a 0x1f400b80410f7e 0x1fc0af80ab10ca) (w 0x5c42b688231112 0x13fc28185050242 0x1cbc01d8057110a 0x1da401a4017826e))) (q (q (w 0x4dc39780171d76 0x140c282812102e2 0x5e443888509fe 0x235c01ac1c91105) (w 0x5c0fc865503fa 0x10639b8f44802f 0x2f2a02bc9410755 0x17b41c38421056e)) (q (w 0x1c228845d0046 0x16dc2e682e3164e 0x270439b888703f2 0x237c0d186b51242) (w 0x22144498ea50092 0x145c094402383f2 0x116c411888911be 0x1bcc06683ac80ff))))) (q (q (q (q (w 0x1740a089210eda 0x12446f82930346 0x2224011888f132a 0x223444a88931046) (w 0x2fc336402383f2 0x27c63685bd192a 0x175401f84ab104a 0x26ec05b403f83f2)) (q (w 0x1be426c84dd14ae 0x15b478980570dee 0x18401f405788b6 0x1da4031403f80aa) (w 0xa7c1c3803f1d76 0x1efc5da80490512 0x2224022845b00fe 0x8c4328885112a))) (q (q (w 0x2234449888f0ada 0x8c03e81fd110e 0x8e09b818f002e 0x12201fc05517f9) (w 0xfc07a81c9037a 0x3743994045929a 0xd42c8405d810e 0x270466f845100ba)) (q (w 0x68c35986b51582 0x7e439783dd129a 0x7e40228ebb0426 0xe543088590806b) (w 0x3c4c0fd8633091a 0x24fc37980cb0c6e 0x50435989210512 0x20c401d894d0346)))) (q (q (q (w 0x7c2022c65511a2 0x434599405d8562 0xde41ca8397053a 0x20c45f58057176a) (w 0xf1c2b6865511a2 0x1241c3805d0b22 0x25340538097013a 0x29cc04180450076)) (q (w 0x8c09b872f006a 0x253200bc18f002e 0x5e13880170cae 0x692011c0a302f1) (w 0x28943a0897107be 0x34201ac1f90e6e 0x2704389844d07b6 0x69418186b5083a))) (q (q (w 0x15e2c081cc808b 0x262a02ec0f90e45 0x18e0cc81a70702 0x152203ec1bf0121) (w 0x164401d8a690ada 0x4640ce807d0e5e 0x1b9403e885e80ff 0xa342b683170142)) (q (w 0x1cbc2c8803b14d2 0x5a41c1838500fe 0x1fe32a865302da 0x29c0138ba11631) (w 0xec53481f917d6 0x3aec3978591078e 0x1fc32a810b0236 0x4c09b80fd0092))))))) (q (q (q (q (q (q (w 0x26c168807c8107 0x18c18b85570142 0x164401d8a690ada 0x1acc4e38ac10e5e) (w 0x4c03f80830342 0x194c09b80fd0092 0x16d40098a730caa 0xfc4a6403b83f2)) (q (w 0xc541798112807f 0x17c0f380a1062e 0x2c64282888480bf 0xf5c26584cf1962) (w 0x3aec02888df004e 0x224c443810b0236 0x1240f3888f0056 0x2234009886501fa))) (q (q (w 0x18e0fc81370076 0x1ba40d0805f0349 0x13ec022407d92e2 0xc0c245842500d2) (w 0x237c729895b1e4e 0x221c444806300a2 0x3f402481e7111e 0xec446801310ca)) (q (w 0x5ac0b14045826e 0x1460fc802b020a 0x219408d803f1d75 0xfe01d80450026) (w 0xb52031c1390089 0x1b6c18b82370006 0x1acc33c89c70d96 0x3c9c127832d066e)))) (q (q (q (w 0x237c73883411ce6 0x144031804903ce 0x22344118889007e 0x224c0098865026e) (w 0x35bc022803b0056 0x26414a8cb28007 0xee3f8878d0fde 0x2d6a01fc1f90995)) (q (w 0x7e4171404583f2 0x1460fc811e8093 0x8ca031c1f901a9 0x7e4025406983f2) (w 0x1fe0e38a068097 0x32aa041c26d1225 0x9b40b2408784da 0xce13680328123))) (q (q (w 0x8203cc26d00f1 0x5c6b7402184da 0x1540a940038006 0xe0158002802f) (w 0x18a2015c5b102c1 0x54c0a485090b62 0x25e401880b1026 0xf204ccd2502a5)) (q (w 0x1ec482403d827a 0x2761bb800280f7 0xa04fc0a50005 0x92400140a1847e) (w 0x29607180028147 0xa055c38f0005 0x27411b40b78722 0x1ce0398002817f))))) (q (q (q (q (w 0xa064c82f0005 0x321c00140cb9652 0x3460998002819b 0xa069c1350005) (w 0x53c00140d5842a 0x3760a5800281b7 0xa071c1510005 0x27400240f58716)) (q (w 0x2460488002800b 0xa07ec9af0005 0x67c00141058306 0x44e0c38002821b) (w 0xa08ccd290005 0x18fc001411f831a 0x4ae0a380028243 0xa03ac0750005))) (q (q (w 0x50c001401b8036 0x23604680028267 0xa056c09d0159 0x2ec0014135836e) (w 0x2be05780028177 0xa029c09d00a5 0x3c4001404b8096 0x4e60ba800281e3)) (q (w 0x17a001c0c70005 0x27403e405f813a 0x1ee03d88e880fb 0x8e08d802300a5) (w 0x43a029c22d0b25 0x276149827512f6 0x14475800111c1 0x79c0f2811700ca)))) (q (q (q (w 0x261c5458a410282 0xa4c0dd86570666 0x7c258400182de 0x7e0d78134800b) (w 0x1960dd817b104d 0x2da05fc6cf017d 0x47407f40c78b3e 0x3fe01e828b051e)) (q (w 0x312087c6f30e6e 0x2272062ce7313da 0x2c32034c01300d2 0x1f04354803909aa) (w 0x476254889d1a32 0x199a09ac3dd0009 0x3a406c80a5018e 0x29405180aa814b))) (q (q (w 0x261c1938922814b 0x24843798737006e 0x2940af80fd0342 0x3640b7809701d2) (w 0x5c0b38015023a 0x5543de403781da 0x29c58282cf10de 0x25c0748923064e)) (q (w 0xb3400a816702de 0x2640768017005a 0x2600b80370012 0x5c05d812f0121) (w 0x5bc09b80dd0096 0x167c05e80b6806f 0xdac333809f01b6 0x3a40ab805902a6)))))) (q (q (q (q (q (w 0x366412c404b81b2 0xdc00b804b0012 0x3841f180868013 0x1c201bc16f0ba6) (w 0x24fc52b804b9642 0xa4c4c386f50dee 0x16f40e6803701de 0x19ac30480eb0b62)) (q (w 0x3c356816f0cd2 0x12a02cc00900aa 0x19a433586090b62 0x295c37a893f0526) (w 0x1ab407789870dee 0x164017805502de 0x692025c00f0012 0x1cac4b880231ebe))) (q (q (w 0x21c0f083d7095e 0x174c0708d8301ae 0x8e00a818f02de 0xa443b8b8901bd) (w 0x3bc059840d1026 0x25c473940598d5a 0x2041eb84af0e56 0x38c08c800b03ee)) (q (w 0x174c0708d830046 0x540b385a100b2 0x240c7816f0096 0x1304451404b83fa) (w 0x1663e0880310ce 0x4ca038c29302e5 0x1a603480ef064e 0x20640580950819)))) (q (q (q (w 0x504118815f0209 0xa4c04080a7010a 0xc9c09c408182de 0x7447f40818102) (w 0xa447187cf118e 0x1a4040800f1026 0x57c089401d82de 0x1a60b780a70346)) (q (w 0x12c0fe81370039 0xe40d940098012 0x1c200ec89d0f82 0x2484087404b82ce) (w 0x242c43b8c131482 0x238c3e788ef1072 0x59c00a804b0052 0x295c01580928097))) (q (q (w 0x6e4118825105f2 0x39c425b89b50d6a 0xa4c2a980a71ce6 0x12c386802b82de) (w 0x360c004816f003a 0x63c0d88167002a 0x72038c62d01ca 0x1aca00ec0150096)) (q (w 0x219c4548003009e 0x4fa025c18f1b06 0x441e5800b0afe 0x460708121020e) (w 0x4423980a71675 0x1ab42d08023003a 0x360c004816f00e2 0x63c0d88167002a))))) (q (q (q (q (w 0x242402788768023 0x39cc52086b30526 0x360c025816f014e 0x64545401d831e) (w 0x2402c8cdd014e 0x8e007816f0022 0x12e0b780191ce1 0x2c413e833119dd)) (q (w 0x3c0b782930096 0x1ed419887fe8097 0x8c66c804b009f 0xf2011c0110012) (w 0x3c9c39b824f0d02 0x4440f3892115ee 0x1644d383350656 0x1f0445586e31146))) (q (q (w 0x209c44f889d10ce 0x3fc482403d9006 0x33340f387cd11d6 0x1bcc0538a410682) (w 0x12e73989210e6e 0x21bc3de80ff10f9 0x1cdc060804b10e2 0x1ad449086d50de6)) (q (w 0x12e0538a411ce6 0x278c18a86e1021d 0x8e0fe802280b3 0x162025c04b02dd) (w 0x1ffc408881903ce 0x1fe440687b51016 0x1f32025c16f0096 0x271c0b78331026a)))) (q (q (q (w 0x21d202ccac113d6 0x16443787bd02aa 0x13c0b78e730d66 0x8c00a81670096) (w 0x44004816f007a 0x4467480f08023 0x1fb408740238012 0x44c05787eb0f66)) (q (w 0x24843798b07075e 0x1a435a86d50182 0x4e4193816f014e 0x440118cdd01e2) (w 0x78406a40098012 0xa4c4c38277064e 0x248436a86f302de 0x5bc03480a70d6a))) (q (q (w 0xf242c1813e8023 0x174c05080e703c6 0x602011c0e101a2 0x333447088e71256) (w 0x238201ec16f10de 0x33540988b19011a 0x37345cb81ad01f6 0x11400684cf0216)) (q (w 0x3d4066815f01ee 0x166c07581450156 0x19ac33481950b7a 0x5c0fe816f00aa) (w 0x4c0ae85d30036 0x141458c400d8012 0x364427080459962 0x1ef443d886f10da))))))))) (q (q (q (q (q (q (w 0x5bc00687ff1ebe 0x5c0fe800f0026 0x232006c0090036 0x4dc0068cf3014e) (w 0x3466e811102de 0x4c678800d0162 0x16a004c009001a 0x3600481970326)) (q (w 0x396c47182931491 0x5e405889d199a 0x23fc60989391509 0x12e4098029152e) (w 0xfd2027c41300a5 0x37c52481df0652 0xc22d89f480a7 0x12c08d80528007))) (q (q (w 0xa441c8b8911de 0x5bc0c78813114a 0x1d4c4e380048053 0x304c03e86b30e56) (w 0x5bc37188a31a32 0x39c2002c11b031e 0xa4c0b983331c9e 0x5f412880b88097)) (q (w 0xc03389b5096e 0x46c053845b07b2 0x2d4a001c3290526 0x5bc49086e100be) (w 0x5ca029c11b031e 0x1400b82930006 0x18b40b7811b0052 0x107c0124003802a)))) (q (q (q (w 0x1d461781cd039e 0x242768127005e 0x82002c5d301c2 0x8c026843700ae) (w 0x3e400285d302de 0x1607680e1025a 0x340eb85bd0291 0xd4313400d8012)) (q (w 0x2374053845b00d6 0x5e14988fb108a 0x645a186611445 0xa4c053845b006a) (w 0x24276816f002e 0x337466d800f19b2 0x5c0018cf0802f 0xe006800519ba))) (q (q (w 0x1672984fb0605 0x5408d84d312b5 0x63c6c1816f0362 0x227445288a910ce) (w 0x28c21b400d8006 0x45401b807f039a 0x174c070802f00ea 0x74199802a802f)) (q (w 0x540c78d830236 0x1d540564021802e 0x21b47af8a031b22 0x8440f887110de) (w 0x340c78d8302de 0x8600180170cae 0x21dc047811b0039 0xc00b80150042))))) (q (q (q (q (w 0x3c8200bc18f1b06 0x5408d801d0666 0x360c00680170362 0x5c6788003031e) (w 0xfc2678044801b 0x9c1eb80050216 0x228c0f386e30072 0x13e47a2400582de)) (q (w 0x1f43958741095a 0x1400a811b09a6 0x227445488a31136 0x340b7818f10ce) (w 0x12c0b740058006 0x1ac0618128802f 0x239c46d80a708b6 0x7614988f71082))) (q (q (w 0x60b780a70001 0xa4c0a084ff0251 0x261c37b8a5702ee 0x26c08180be8043) (w 0x2c8412a80010042 0xf452b8065013a 0x1bcc37a86f71296 0xa4c00e8333130e)) (q (w 0xc00b811702de 0x222000c005001a 0x207c1498d9100d6 0x21d443d856d10e2) (w 0x5bc002800110de 0x1bd2000c003001a 0x79c002c56d0302 0x1dc4088817130e)))) (q (q (q (w 0xc00088030ffe 0x102000c16f001a 0x1bc06f84ff00a6 0x23c47f8b89002a) (w 0x24243eb88d711c6 0x63c409800f10ee 0x14679401782de 0x3c8419989870032)) (q (w 0x46788cd902de 0x6001800d002e 0x2f7c09b80f30059 0xe0398009019e) (w 0x227444d8039164d 0x27040b780a70022 0x1a449087370d6a 0x5340998048800b))) (q (q (w 0x36004890911c6 0x15b409983271769 0x205c619829300a2 0x14401880b1022) (w 0x3740018137001a 0x47a001c16f0002 0x1cc00480cf0246 0x34c06e8dde800b)) (q (w 0x2409c8357069a 0x7f40008003000a 0x3c840628cf28003 0xe00a811b19b6) (w 0x1e94512813b0f05 0x177c1eb876d0ec6 0x8940af8289082a 0x73405583b5044e)))))) (q (q (q (q (w 0x166c064812b03aa 0x65407585b10b7a 0x154334866b1612 0x7f4098846f001e) (w 0x335400d815d0026 0x24000801f02de 0x103c2c74005826e 0xcc018822f02b6)) (q (w 0x4009800902de 0x34297843e801b 0x10c0f7800b0572 0x2400081af000e) (w 0x1cdc357803a800f 0x2e35a89210daa 0x1e3c40880471025 0x2e66a800b1826))) (q (q (w 0x304c3c787b71021 0x1d0439b8971144a 0x3bc463d810c801b 0x40d785e3098a) (w 0x31e408640118012 0x40d7844918f6 0x170413540178012 0x40400382b30142)) (q (w 0x1b40e6808b0336 0x32c05a812500c6 0x6bc0308055002e 0x1409b80110012) (w 0x337467880030002 0x4dc008816f000a 0x5a001c0010026 0xe0008003155e)))) (q (q (q (w 0x1cdc2f085370105 0x69435a892114ae 0x15ac02781590216 0x3c4d881850212) (w 0x4c40b784ed00c2 0x241b3805d0bc6 0x2c67840078002 0x1c00a807b00f2)) (q (w 0x242f1851319ba 0x335400280010026 0x72a003c13102de 0x314c6798019052a) (w 0x3c84000801302de 0x1c0988cd5001e 0x140b781370006 0x3404680a88013))) (q (w 0x2400a80790236 0x33540028cdd19e2 0xc003813102de 0x7f40008013026e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h39 h55 h59 h61 h64 h79 h94 h95 h97 h103 h109 h112 h117 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2570227 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3965 u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,Z964,(R u98 Z1826 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z270 u2 2),Z4051,(R Z270 u2 2),(R Z270 u2 2)⟩,(R Z1177 u95 95),Z2106,Z3328⟩,⟨⟨Z497,Z4155,Z497,Z497⟩,(R u82 Z1316 82),(R u61 Z2293 61),Z3633⟩,⟨(R Z694 u16 16),(R u61 Z1465 61),Z2681,Z3864⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3984,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1000 82),(R (R (R Z1900 u97 97) u103 103) u109 109),Z3004⟩,⟨⟨Z317,Z4072,Z317,Z317⟩,Z1210,(R u98 Z2160 98),Z3432⟩,⟨Z542,(R (R Z1390 u95 95) u123 123),Z2374,Z3706⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1515,(R u117 Z2736 117),(R Z3908 u109 109)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4013,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u117 Z1059 117),(R u98 Z1948 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z388,Z4116,Z388,Z388⟩,Z1229,Z2211,Z3493⟩,⟨Z595,Z1411,(R Z2538 u97 97),Z3764⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1668 1) 34),(R u117 Z2789 117),Z3925⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4032,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1108 82),Z2025,(R u61 Z3187 61)⟩,⟨⟨(R u1 Z420 1),(R Z4135 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1271,Z2242,Z3572⟩,⟨Z619,Z1436,Z2633,Z3823⟩,⟨Z917,Z1770,(R (R Z2884 u55 55) u64 64),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3971 u79 79) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,(R u98 Z1836 98),Z2965⟩,⟨⟨Z287,Z4057,Z287,Z287⟩,Z1182,(R u34 Z2122 34),Z3339⟩,⟨⟨(R Z510 u66 66),Z4163,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1334 82),Z2329,Z3641⟩,⟨Z702,Z1490,Z2691,Z3881⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3988,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1010 82),(R u34 Z1912 34),Z3016⟩,⟨⟨Z329,Z4077,Z329,Z329⟩,Z1214,Z2170,Z3445⟩,⟨Z554,Z1395,(R (R Z2378 u109 109) u112 112),Z3722⟩,⟨Z814,Z1617,(R (R u117 Z2748 117) u125 125),Z3912⟩⟩,⟨⟨⟨Z176,Z4017,Z176,Z176⟩,(R u117 Z1069 117),(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z3123 u128 128)⟩,⟨⟨Z399,Z4121,Z399,Z399⟩,Z1233,(R Z2220 u123 123),Z3505⟩,⟨Z605,Z1418,(R u34 (R u18 Z2561 18) 34),Z3774⟩,⟨(R u18 Z894 18),(R u98 Z1735 98),Z2799,(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4036,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1121 82),Z2056,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨(R u65 Z437 65),(R Z4140 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1280,Z2257,Z3579⟩,⟨Z630,Z1440,(R Z2646 u123 123),Z3830⟩,⟨Z936,Z1792,(R Z2906 u128 128),(R Z3951 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3975 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z981 18),(R u98 Z1840 98),Z2990⟩,⟨⟨Z300,Z4062,Z300,Z300⟩,Z1190,(R u34 Z2135 34),Z3355⟩,⟨⟨Z518,Z4167,Z518,Z518⟩,(R (R Z1363 u31 31) u59 59),Z2333,Z3661⟩,⟨(R Z718 u94 94),(R (R Z1498 u94 94) u125 125),Z2695,Z3898⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3997 u109 109),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1023,(R u34 Z1923 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4085 u112 112),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1218,(R (R Z2196 u47 47) u59 59),Z3462⟩,⟨(R Z564 u79 79),Z1400,(R (R Z2456 u47 47) u64 64),Z3733⟩,⟨(R (R Z825 u79 79) u112 112),Z1649,Z2753,Z3917⟩⟩,⟨⟨⟨Z186,Z4023,Z186,Z186⟩,(R u18 Z1081 18),Z2011,(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z403,(R Z4125 u109 109),Z403,Z403⟩,Z1247,Z2228,Z3536⟩,⟨Z610,Z1425,(R u98 (R u82 Z2587 82) 98),Z3791⟩,⟨(R u82 Z903 82),(R u98 Z1740 98),(R u127 Z2841 127),Z3937⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4042,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1150 u31 31),(R (R Z2062 u103 103) u112 112),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4146,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1288,Z2269,Z3613⟩,⟨Z634,Z1444,Z2655,Z3848⟩,⟨Z950,(R u34 Z1800 34),Z2912,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z3980 u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 Z986 18),(R u39 Z1854 39),Z2997⟩,⟨⟨(R u39 Z310 39),Z4068,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1198,(R u98 Z2151 98),Z3397⟩,⟨Z529,Z1369,Z2343,Z3683⟩,⟨(R Z722 u94 94),Z1503,(R u117 Z2727 117),Z3902⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4009,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1051,(R u98 Z1938 98),Z3111⟩,⟨⟨(R Z378 u16 16),Z4099,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1225,Z2201,Z3467⟩,⟨(R Z590 u16 16),Z1404,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3760⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z1656 u94 94) u95 95) u128 128),(R u117 Z2782 117),Z3921⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4027,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u18 Z1089 18),(R u39 Z2017 39),(R u61 Z3183 61)⟩,⟨⟨(R u1 Z408 1),(R Z4130 u109 109),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1264,Z2235,Z3543⟩,⟨Z615,Z1429,(R (R Z2619 u55 55) u59 59),Z3810⟩,⟨(R u82 Z910 82),(R u39 Z1751 39),Z2859,Z3941⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4047,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1155 u31 31) u55 55),Z2076,Z3321⟩,⟨⟨(R u65 Z452 65),Z4150,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1299 18),(R u61 Z2282 61),Z3618⟩,⟨(R (R Z666 u79 79) u109 109),(R u61 Z1454 61),Z2673,Z3860⟩,⟨Z960,(R u34 Z1812 34),Z2946,(R Z3961 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3966 u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,Z965,(R u98 Z1827 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R Z272 u2 2),Z4054,(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z1179 u95 95),(R (R Z2112 u97 97) u109 109),Z3333⟩,⟨⟨Z498,Z4156,Z498,Z498⟩,(R u82 Z1322 82),(R u61 Z2295 61),Z3635⟩,⟨(R Z695 u16 16),(R u61 Z1466 61),Z2682,Z3866⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3985,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1007 82),Z1905,Z3010⟩,⟨⟨(R u39 Z318 39),Z4073,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1211,(R u98 Z2161 98),Z3434⟩,⟨Z546,(R (R Z1392 u95 95) u123 123),Z2375,Z3716⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1516,(R u117 Z2739 117),(R Z3909 u112 112)⟩⟩,⟨⟨⟨Z172,Z4014,Z172,Z172⟩,Z1063,(R u98 Z1949 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z394,Z4117,Z394,Z394⟩,Z1230,Z2214,Z3495⟩,⟨Z597,Z1412,(R u34 (R u18 Z2551 18) 34),Z3765⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1669 1) 34),Z2793,Z3926⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4033,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1109 82),Z2026,Z3220⟩,⟨⟨(R u1 Z421 1),(R Z4137 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1273,Z2247,Z3575⟩,⟨Z620,Z1437,(R Z2641 u123 123),Z3826⟩,⟨Z922,Z1780,Z2895,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3972 u79 79) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,Z970,(R u98 Z1837 98),Z2968⟩,⟨⟨Z288,Z4058,Z288,Z288⟩,Z1184,(R u34 Z2128 34),Z3341⟩,⟨⟨Z512,Z4164,Z512,Z512⟩,(R Z1337 u94 94),Z2330,Z3642⟩,⟨Z704,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2692,Z3895⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3991,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1011 82),(R u34 Z1916 34),Z3017⟩,⟨⟨Z332,Z4078,Z332,Z332⟩,Z1215,(R (R Z2191 u47 47) u59 59),Z3452⟩,⟨Z558,Z1397,(R (R Z2379 u109 109) u112 112),Z3724⟩,⟨Z815,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R u117 Z2750 117) u125 125),Z3914⟩⟩,⟨⟨⟨Z177,Z4018,Z177,Z177⟩,Z1070,(R (R (R u39 Z1982 39) u47 47) u55 55),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z400,Z4122,Z400,Z400⟩,Z1234,(R Z2221 u123 123),Z3517⟩,⟨Z606,Z1421,(R u98 (R u82 Z2577 82) 98),Z3784⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1736 98),Z2805,Z3933⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4039,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1126 u94 94),(R (R Z2058 u103 103) u112 112),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4141,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1282,Z2258,Z3582⟩,⟨Z631,Z1441,Z2647,Z3831⟩,⟨Z941,(R (R Z1794 u97 97) u103 103),(R Z2907 u128 128),(R Z3952 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3977 u79 79),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z983 18),(R u98 Z1841 98),Z2992⟩,⟨⟨Z302,Z4063,Z302,Z302⟩,Z1191,(R u34 Z2137 34),Z3375⟩,⟨Z519,(R (R Z1364 u31 31) u59 59),Z2339,Z3665⟩,⟨Z719,(R (R Z1499 u95 95) u125 125),Z2696,Z3899⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3998 u109 109),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1025,(R u98 Z1932 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4091,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1222,Z2197,Z3463⟩,⟨Z565,Z1401,(R (R Z2457 u16 16) u47 47),Z3745⟩,⟨(R (R Z826 u79 79) u112 112),(R (R Z1653 u94 94) u95 95),Z2768,Z3918⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4024 u109 109),(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z1082 18),(R u39 Z2013 39),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z404,(R Z4126 u109 109),Z404,Z404⟩,Z1251,Z2229,Z3539⟩,⟨Z612,Z1426,Z2594,Z3792⟩,⟨(R u82 Z906 82),(R u98 Z1742 98),(R u127 (R u117 Z2843 117) 127),Z3938⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4043,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1151 u31 31) u55 55),Z2064,Z3317⟩,⟨⟨(R u65 Z447 65),Z4147,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1290 18),(R Z2270 u112 112),Z3614⟩,⟨Z643,Z1445,Z2664,Z3849⟩,⟨Z951,(R u34 Z1801 34),(R u61 Z2919 61),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3981,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z997 82),(R u39 Z1867 39),Z2998⟩,⟨⟨Z314,(R Z4069 u109 109),Z314,Z314⟩,Z1199,(R u98 Z2152 98),Z3399⟩,⟨Z531,Z1370,Z2344,Z3684⟩,⟨(R Z723 u94 94),Z1512,(R u117 Z2730 117),Z3903⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4010,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u117 Z1053 117),(R u98 Z1942 98),Z3112⟩,⟨⟨Z380,Z4101,Z380,Z380⟩,Z1226,Z2203,Z3488⟩,⟨Z592,Z1406,Z2488,Z3761⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1657 u95 95) u128 128),(R u117 Z2783 117),Z3922⟩⟩,⟨⟨⟨Z194,Z4028,Z194,Z194⟩,(R u18 Z1093 18),(R u39 Z2019 39),(R u61 Z3184 61)⟩,⟨⟨(R u1 Z411 1),(R Z4131 u109 109),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1265,Z2236,Z3553⟩,⟨Z616,Z1430,(R (R Z2620 u55 55) u59 59),Z3813⟩,⟨(R u82 Z912 82),(R u39 Z1752 39),(R (R Z2880 u55 55) u64 64),Z3942⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4048,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1156,Z2077,Z3324⟩,⟨⟨Z455,Z4151,Z455,Z455⟩,(R u18 Z1303 18),(R u61 Z2284 61),Z3619⟩,⟨Z671,Z1455,Z2678,Z3861⟩,⟨Z961,(R u34 Z1813 34),Z2947,(R Z3962 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3967 u79 79),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z966,(R u98 Z1828 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z275,(R Z4055 u109 109),Z275,Z275⟩,(R Z1180 u95 95),(R (R Z2115 u97 97) u109 109),Z3335⟩,⟨⟨Z501,Z4157,Z501,Z501⟩,(R u82 Z1323 82),(R u61 Z2296 61),Z3637⟩,⟨Z698,(R u61 Z1467 61),Z2683,Z3868⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3986,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1008 82),(R u34 Z1910 34),Z3013⟩,⟨⟨(R u39 Z319 39),Z4075,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1212,(R u98 Z2163 98),Z3437⟩,⟨Z547,(R (R Z1393 u95 95) u123 123),(R (R Z2376 u109 109) u112 112),Z3719⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1525,(R u117 Z2745 117),Z3910⟩⟩,⟨⟨⟨Z173,Z4015,Z173,Z173⟩,(R u117 Z1064 117),(R u98 Z1950 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z395,Z4118,Z395,Z395⟩,Z1231,(R Z2217 u123 123),Z3496⟩,⟨Z598,Z1413,(R u34 (R u18 Z2557 18) 34),Z3769⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1723 34),Z2794,Z3929⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4034,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1114 82),Z2031,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u1 Z423 1),(R Z4138 u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1274,Z2252,Z3577⟩,⟨Z621,Z1438,(R Z2642 u123 123),Z3828⟩,⟨Z934,Z1781,Z2898,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3973 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z972 18),(R u98 Z1838 98),Z2977⟩,⟨⟨(R Z296 u66 66),Z4059,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1186,(R u34 Z2131 34),Z3351⟩,⟨⟨Z513,Z4165,Z513,Z513⟩,Z1341,Z2331,Z3644⟩,⟨Z706,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2693,Z3896⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3995,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1012 82),(R u34 Z1917 34),Z3071⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4081,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1216,(R (R Z2193 u47 47) u59 59),Z3458⟩,⟨(R Z559 u79 79),Z1398,(R (R (R (R Z2430 u79 79) u103 103) u109 109) u112 112),Z3726⟩,⟨Z817,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R u117 Z2751 117) u125 125),Z3915⟩⟩,⟨⟨⟨Z184,Z4019,Z184,Z184⟩,Z1076,(R (R (R u39 Z1983 39) u47 47) u55 55),(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨Z401,Z4123,Z401,Z401⟩,Z1235,(R Z2222 u123 123),Z3521⟩,⟨Z607,Z1423,(R u98 (R u82 Z2583 82) 98),Z3787⟩,⟨(R u82 Z901 82),(R u98 Z1737 98),(R u127 (R u117 Z2834 117) 127),Z3934⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4040 u109 109),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1129,(R (R Z2059 u103 103) u112 112),(R (R Z3228 u94 94) u125 125)⟩,⟨⟨(R u65 Z441 65),Z4142,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1285,Z2259,Z3591⟩,⟨Z632,Z1442,Z2652,Z3832⟩,⟨Z948,(R (R Z1795 u97 97) u103 103),(R Z2909 u128 128),Z3953⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3978 u79 79),Z88,Z88⟩,(R u18 Z984 18),Z1850,Z2994⟩,⟨⟨Z308,Z4064,Z308,Z308⟩,Z1192,(R u98 Z2145 98),Z3378⟩,⟨Z522,(R (R Z1366 u31 31) u59 59),Z2341,Z3670⟩,⟨(R Z720 u94 94),Z1501,Z2697,Z3900⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4000 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1037,(R u98 Z1936 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z353,Z4095,Z353,Z353⟩,Z1223,Z2198,Z3464⟩,⟨Z585,Z1402,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3756⟩,⟨(R (R Z827 u79 79) u112 112),(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z2778 u53 53),(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4025 u112 112),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1083 18),(R u39 Z2014 39),(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z405,(R Z4127 u109 109),Z405,Z405⟩,Z1260,Z2230,Z3540⟩,⟨Z613,Z1427,(R (R Z2615 u55 55) u59 59),Z3799⟩,⟨(R u82 Z907 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u127 (R u117 Z2847 117) 127),Z3939⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4044,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1153 u31 31) u55 55),Z2065,Z3318⟩,⟨⟨(R u65 Z449 65),Z4148,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1293 18),(R Z2271 u112 112),Z3616⟩,⟨Z650,Z1446,Z2665,Z3854⟩,⟨Z952,(R u34 Z1802 34),(R u61 Z2929 61),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3982,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z998 82),(R Z1877 u53 53),Z3001⟩,⟨⟨(R u39 Z315 39),(R Z4070 u112 112),(R u39 Z315 39),(R u39 Z315 39)⟩,Z1200,(R u98 Z2154 98),Z3418⟩,⟨Z536,Z1381,Z2345,Z3686⟩,⟨Z735,Z1513,(R u117 Z2732 117),Z3904⟩⟩,⟨⟨⟨Z139,Z4011,Z139,Z139⟩,Z1057,(R u98 Z1943 98),Z3113⟩,⟨⟨Z383,(R Z4114 u109 109),Z383,Z383⟩,Z1227,Z2207,Z3489⟩,⟨Z593,Z1407,(R Z2513 u53 53),Z3762⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1663 1) 34),(R u117 Z2787 117),Z3923⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4030,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z1094 18),(R u39 Z2020 39),(R u61 Z3185 61)⟩,⟨⟨(R u1 Z414 1),(R Z4132 u109 109),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1267,Z2240,Z3559⟩,⟨Z617,Z1432,Z2621,Z3816⟩,⟨(R u82 Z914 82),(R u39 Z1763 39),(R (R Z2881 u55 55) u64 64),Z3943⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4049,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1162,Z2089,Z3325⟩,⟨⟨(R Z484 u2 2),Z4152,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u18 Z1306 18),Z2285,Z3620⟩,⟨Z681,(R u61 Z1456 61),Z2679,Z3862⟩,⟨Z962,(R u34 Z1814 34),Z2948,(R Z3963 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3970 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,Z967,(R u98 Z1829 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z276,(R Z4056 u112 112),Z276,Z276⟩,(R Z1181 u95 95),Z2117,Z3337⟩,⟨⟨(R Z509 u66 66),Z4162,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1329 82),(R Z2298 u47 47),Z3639⟩,⟨Z701,(R Z1468 u31 31),Z2690,Z3875⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3987,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1009 82),(R u34 Z1911 34),Z3015⟩,⟨⟨(R u39 Z320 39),Z4076,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1213,Z2166,Z3439⟩,⟨Z548,Z1394,(R (R Z2377 u109 109) u112 112),Z3721⟩,⟨(R (R Z750 u31 31) u47 47),Z1606,(R (R u117 Z2747 117) u125 125),Z3911⟩⟩,⟨⟨⟨Z175,Z4016,Z175,Z175⟩,(R u117 Z1065 117),(R u39 Z1971 39),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z396,Z4120,Z396,Z396⟩,Z1232,(R Z2219 u123 123),Z3500⟩,⟨Z603,Z1414,(R u34 (R u18 Z2560 18) 34),Z3773⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R Z1729 u2 2) 34),Z2795,(R Z3930 u109 109)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4035,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1115 82),Z2053,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨(R u65 Z434 65),(R Z4139 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1277,Z2253,Z3578⟩,⟨Z622,Z1439,(R Z2645 u123 123),Z3829⟩,⟨Z935,Z1782,Z2901,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3974 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z973 18),(R u98 Z1839 98),Z2978⟩,⟨⟨(R Z298 u66 66),Z4061,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1187,(R u34 Z2134 34),Z3353⟩,⟨⟨Z517,Z4166,Z517,Z517⟩,Z1349,Z2332,Z3651⟩,⟨Z710,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2694,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3996,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1021,(R u34 Z1922 34),Z3091⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4083 u109 109),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1217,(R (R Z2195 u47 47) u59 59),Z3460⟩,⟨(R Z560 u79 79),Z1399,Z2446,Z3729⟩,⟨Z820,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R u117 Z2752 117) u125 125),Z3916⟩⟩,⟨⟨⟨Z185,Z4020,Z185,Z185⟩,(R u18 Z1077 18),(R (R (R u39 Z1984 39) u47 47) u55 55),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z402,(R (R Z4124 u109 109) u112 112),Z402,Z402⟩,Z1236,Z2223,Z3524⟩,⟨Z608,Z1424,(R u98 (R u82 Z2586 82) 98),Z3789⟩,⟨(R u82 Z902 82),(R u98 Z1739 98),(R u127 Z2837 127),Z3936⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4041 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1135,(R (R Z2061 u103 103) u112 112),(R u127 Z3260 127)⟩,⟨⟨(R u65 Z443 65),Z4145,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1286,Z2265,Z3602⟩,⟨Z633,Z1443,Z2653,Z3842⟩,⟨Z949,Z1799,(R Z2910 u128 128),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3979 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z985 18),Z1852,Z2995⟩,⟨⟨(R u39 Z309 39),Z4065,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1197,(R u98 Z2148 98),Z3395⟩,⟨Z524,(R (R Z1367 u31 31) u59 59),Z2342,Z3680⟩,⟨(R Z721 u94 94),Z1502,Z2699,Z3901⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4006,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1048 u53 53),(R u98 Z1937 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R Z377 u16 16),Z4097,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1224,Z2200,Z3465⟩,⟨(R Z588 u16 16),Z1403,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3758⟩,⟨(R (R Z828 u79 79) u112 112),(R (R (R Z1655 u94 94) u95 95) u128 128),(R u117 Z2781 117),Z3920⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4026,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1087 18),(R u39 Z2016 39),Z3177⟩,⟨⟨Z406,(R Z4129 u109 109),Z406,Z406⟩,Z1262,Z2233,Z3542⟩,⟨Z614,Z1428,(R (R Z2616 u55 55) u59 59),Z3800⟩,⟨(R u82 Z909 82),Z1746,(R u127 Z2850 127),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4046,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1154 u31 31) u55 55),Z2068,Z3319⟩,⟨⟨(R u65 Z450 65),Z4149,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1297 18),(R Z2275 u112 112),Z3617⟩,⟨Z652,Z1447,Z2671,Z3858⟩,⟨Z953,(R u34 Z1811 34),(R u61 Z2930 61),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3983,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z999 82),(R u117 Z1888 117),Z3003⟩,⟨⟨(R u39 Z316 39),Z4071,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1202,(R u98 Z2157 98),Z3424⟩,⟨Z541,(R (R Z1389 u95 95) u123 123),Z2354,Z3688⟩,⟨(R (R Z746 u16 16) u47 47),Z1514,(R u117 Z2733 117),Z3907⟩⟩,⟨⟨⟨Z141,Z4012,Z141,Z141⟩,(R u117 Z1058 117),(R u98 Z1944 98),Z3117⟩,⟨⟨Z385,(R Z4115 u112 112),Z385,Z385⟩,Z1228,Z2209,Z3491⟩,⟨Z594,Z1410,(R u117 Z2525 117),Z3763⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1666 1) 34),(R u117 Z2788 117),Z3924⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4031,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1103 82),(R u39 Z2021 39),(R u61 Z3186 61)⟩,⟨⟨(R u1 Z417 1),(R Z4134 u112 112),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1268,Z2241,Z3560⟩,⟨Z618,Z1433,Z2630,Z3817⟩,⟨(R u82 (R Z916 u66 66) 82),(R u39 Z1765 39),(R (R Z2883 u55 55) u64 64),Z3944⟩⟩,⟨⟨⟨Z244,Z4050,Z244,Z244⟩,(R Z1176 u95 95),Z2093,Z3327⟩,⟨⟨Z486,Z4154,Z486,Z486⟩,(R u18 Z1308 18),(R u61 Z2286 61),Z3632⟩,⟨Z690,(R u61 Z1457 61),Z2680,Z3863⟩,⟨Z963,(R u34 Z1815 34),Z2958,(R Z3964 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
