import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s1872345 : Store4 := (node (node (node (node (node (lf 548871) (lf 1035941177416278150) (lf 1711436585126035516) (lf 138554572243056)) (node (lf 15944596496403) (lf 133605361361107) (lf 3359079) (lf 15944596496403)) (node (lf 127005875298439) (lf 16980353237) (lf 15704342552) (lf 127005875298439)) (node (lf 12416622771) (lf 1974503) (lf 14631256154) (lf 12416622771))) (node (node (lf 10134610055) (lf 58829979639883) (lf 3547567) (lf 10134610055)) (node (lf 48929945346057) (lf 16443482325) (lf 3441009) (lf 48929945346057)) (node (lf 1342096881098178570) (lf 1876195) (lf 16107044892) (lf 1342096881098178570)) (node (lf 3825639449) (lf 16175177937) (lf 16643981379) (lf 3825639449))) (node (node (lf 10403029131) (lf 7315529805) (lf 3350935) (lf 10403029131)) (node (lf 1269911) (lf 66526426882073) (lf 3187075) (lf 1269911)) (node (lf 12685025453) (lf 62129454243881) (lf 16241680498) (lf 12685025453)) (node (lf 102816283967642) (lf 133605831098546) (lf 131955757547606) (lf 102816283967642))) (node (node (lf 11745222795) (lf 13893165199) (lf 3490127) (lf 11745222795)) (node (lf 1482915) (lf 121510733373595) (lf 14630469648) (lf 1482915)) (node (lf 131953275027628) (lf 15772442827) (lf 1523894) (lf 131953275027628)) (node (lf 1745097) (lf 9298276040562678857908) (lf 16108003440) (lf 1745097)))) (node (node (node (lf 1138823) (lf 7047028745) (lf 139104127525053) (lf 1138823)) (node (lf 1237015) (lf 133605361344659) (lf 3506535) (lf 1237015)) (node (lf 7046766631) (lf 1810641) (lf 1335324) (lf 7046766631)) (node (lf 12416622741) (lf 1925327) (lf 15704997994) (lf 12416622741))) (node (node (lf 13355901063) (lf 120410282221707) (lf 3522841) (lf 13355901063)) (node (lf 50029725442067) (lf 1540279456911474710) (lf 3539313) (lf 50029725442067)) (node (lf 129205167038635) (lf 1892455) (lf 1491107) (lf 129205167038635)) (node (lf 136901614297257) (lf 1085497268139327664) (lf 15369617486) (lf 136901614297257))) (node (node (lf 11476885643) (lf 15906480331) (lf 3506497) (lf 11476885643)) (node (lf 1335331) (lf 16711885015) (lf 3416479) (lf 1335331)) (node (lf 8707709976289488486540) (lf 136904835915945) (lf 1425475) (lf 8707709976289488486540)) (node (lf 139100906021045) (lf 68727329415221) (lf 14630559834) (lf 139100906021045))) (node (node (lf 13892968591) (lf 62127843434513) (lf 3424599) (lf 13892968591)) (node (lf 1482925) (lf 120960977551514) (lf 16241278992) (lf 1482925)) (node (lf 102816619602099) (lf 1941613) (lf 14631223386) (lf 102816619602099)) (node (lf 125358554317000) (lf 1693419988130136120) (lf 16913309820) (lf 125358554317000)))) (node (node (node (lf 1335435) (lf 14564335817) (lf 139104060407996) (lf 1335435)) (node (lf 14429642899) (lf 1089990970819895442) (lf 3391851) (lf 14429642899)) (node (lf 15637749927) (lf 63229100089443) (lf 548892) (lf 15637749927)) (node (lf 101717107957911) (lf 1695919) (lf 16912957564) (lf 101717107957911))) (node (node (lf 40133852274697) (lf 981897982156300426) (lf 3211559) (lf 40133852274697)) (node (lf 14698111115) (lf 119311441748119) (lf 3473779) (lf 14698111115)) (node (lf 8633913991695816810658) (lf 1612345298024710182) (lf 14362632278) (lf 8633913991695816810658)) (node (lf 136351858458792) (lf 1666395641519685682) (lf 133054732320846) (lf 136351858458792))) (node (node (lf 24740957888523) (lf 1695823) (lf 3195205) (lf 24740957888523)) (node (lf 811043) (lf 1117012018962530504) (lf 3383707) (lf 811043)) (node (lf 11745452199) (lf 9150666052579048063176) (lf 1425509) (lf 11745452199)) (node (lf 175925887434800) (lf 136905641320629) (lf 131956025983066) (lf 175925887434800))) (node (node (lf 3422773267) (lf 16174948557) (lf 3359067) (lf 3422773267)) (node (lf 1368103) (lf 51133398294557) (lf 1490968) (lf 1368103)) (node (lf 102816619585683) (lf 139104396091627) (lf 15704965226) (lf 102816619585683)) (node (lf 113812943986823) (lf 136905574121688) (lf 136354877866086) (lf 113812943986823)))) (node (node (node (lf 1543626759) (lf 14564270217) (lf 3293443) (lf 1543626759)) (node (lf 14429905047) (lf 16443416787) (lf 3539307) (lf 14429905047)) (node (lf 12416524425) (lf 1089999767986790562) (lf 827420) (lf 12416524425)) (node (lf 101167352135830) (lf 1657386792527921232) (lf 827459) (lf 101167352135830))) (node (node (lf 1138699) (lf 5436448843) (lf 3309867) (lf 1138699)) (node (lf 981886983751221386) (lf 118761685827734) (lf 3375481) (lf 981886983751221386)) (node (lf 7315234859) (lf 127008828350631) (lf 15436374118) (lf 7315234859)) (node (lf 846779546229620890) (lf 133605898215603) (lf 14362124374) (lf 846779546229620890))) (node (node (lf 1171471) (lf 1504245711217672206) (lf 3359055) (lf 1171471)) (node (lf 1859747) (lf 1558296054712582170) (lf 1490960) (lf 1859747)) (node (lf 1450033) (lf 1630361895557480490) (lf 16107552880) (lf 1450033)) (node (lf 811075) (lf 139104933028021) (lf 15435874405) (lf 811075))) (node (node (lf 12013756563) (lf 63228026216531) (lf 3490139) (lf 12013756563)) (node (lf 100616656707719) (lf 14832853205) (lf 14362001432) (lf 100616656707719)) (node (lf 6863008549520194945170) (lf 139104396091565) (lf 16912924796) (lf 6863008549520194945170)) (node (lf 118211393151111) (lf 2072701) (lf 136355146301546) (lf 118211393151111))))) (node (node (node (node (lf 548875) (lf 1035945575462789254) (lf 139104664527069) (lf 136355683172466)) (node (lf 29139004497941) (lf 133605361377491) (lf 3408231) (lf 29139004497941)) (node (lf 8486285992611741450374) (lf 16980353229) (lf 16107044888) (lf 8486285992611741450374)) (node (lf 12685058227) (lf 1974479) (lf 1523813) (lf 12685058227))) (node (node (lf 11208351879) (lf 50033081278475) (lf 3383707) (lf 11208351879)) (node (lf 10330573028832560988180) (lf 1761367) (lf 3457393) (lf 10330573028832560988180)) (node (lf 102816082665643) (lf 1908965) (lf 16241279004) (lf 102816082665643)) (node (lf 3825541145) (lf 16175145169) (lf 16912449603) (lf 3825541145))) (node (node (lf 10403045515) (lf 100344827939109294114947084) (lf 3375425) (lf 10403045515)) (node (lf 1269903) (lf 14564384981) (lf 3219847) (lf 1269903)) (node (lf 15906250925) (lf 108807751488355205353373736) (lf 16644333688) (lf 15906250925)) (node (lf 1548349) (lf 2007157) (lf 133055269191766) (lf 1548349))) (node (node (lf 13892706443) (lf 936862535504150670) (lf 3539279) (lf 13892706443)) (node (lf 1417385) (lf 120960977617098) (lf 1875984) (lf 1417385)) (node (lf 131953275027624) (lf 15772442795) (lf 1491011) (lf 131953275027624)) (node (lf 1876169) (lf 2039929) (lf 16241279077) (lf 1876169)))) (node (node (node (lf 1204359) (lf 14027399367) (lf 139104597410012) (lf 1204359)) (node (lf 47830433718291) (lf 1089990970954121427) (lf 3309929) (lf 47830433718291)) (node (lf 7046832169) (lf 1777873) (lf 1425436) (lf 7046832169)) (node (lf 16443187381) (lf 1925295) (lf 16107651184) (lf 16443187381))) (node (node (lf 13356032135) (lf 129207314800843) (lf 3522845) (lf 13356032135)) (node (lf 12550627475) (lf 1540279456911376406) (lf 3359091) (lf 12550627475)) (node (lf 102816082649227) (lf 1612345848116297798) (lf 1523875) (lf 102816082649227)) (node (lf 101717040857256) (lf 1990771) (lf 126457662455886) (lf 101717040857256))) (node (node (lf 13624369291) (lf 15906513101) (lf 3522881) (lf 13624369291)) (node (lf 319523) (lf 136903762043081) (lf 3441021) (lf 319523)) (node (lf 11879702695) (lf 136905372803273) (lf 13825851470) (lf 11879702695)) (node (lf 139100906021037) (lf 112434676557187076642734132) (lf 15369715802) (lf 139100906021037))) (node (node (lf 927837190347636870) (lf 14027448525) (lf 3473751) (lf 927837190347636870)) (node (lf 1876141) (lf 120410617757850) (lf 229400) (lf 1876141)) (node (lf 100617462112403) (lf 68727060930667) (lf 1491045) (lf 100617462112403)) (node (lf 1630279) (lf 1693419987324829752) (lf 128658296356966) (lf 1630279)))) (node (node (node (lf 1335443) (lf 15638077641) (lf 3162371) (lf 1335443)) (node (lf 118209782145171) (lf 6241853525) (lf 3441003) (lf 118209782145171)) (node (lf 12416589993) (lf 133606435250403) (lf 13825064988) (lf 12416589993)) (node (lf 101717107859607) (lf 1080992568866095278) (lf 13825065027) (lf 101717107859607))) (node (node (lf 11275411590) (lf 1053955576194228362) (lf 3309863) (lf 11275411590)) (node (lf 14698373275) (lf 119311441649815) (lf 3506547) (lf 14698373275)) (node (lf 8633859947400709554314) (lf 15638257863) (lf 14630469667) (lf 8633859947400709554314)) (node (lf 103916399648939) (lf 1666395090623021106) (lf 136353267253326) (lf 103916399648939))) (node (node (lf 24740957921293) (lf 1504246261309063238) (lf 3260741) (lf 24740957921293)) (node (lf 1368227) (lf 1794139) (lf 196624) (lf 1368227)) (node (lf 11745452175) (lf 8855486620552901755048) (lf 1876142) (lf 11745452175)) (node (lf 581699) (lf 139104664576213) (lf 133055537627226) (lf 581699))) (node (node (lf 10403111059) (lf 16174948553) (lf 3391835) (lf 10403111059)) (node (lf 1324080283297005574) (lf 68725718605901) (lf 1523736) (lf 1324080283297005574)) (node (lf 133603213631667) (lf 132507057873101) (lf 16107618416) (lf 133603213631667)) (node (lf 127008023060679) (lf 136905574121656) (lf 138553901154406) (lf 127008023060679)))) (node (node (node (lf 2617368583) (lf 8560262142083443769480) (lf 3416479) (lf 2617368583)) (node (lf 118209782145159) (lf 14832836821) (lf 3285391) (lf 118209782145159)) (node (lf 15637881001) (lf 827491) (lf 1875996) (lf 15637881001)) (node (lf 101167352037526) (lf 1657386792527921200) (lf 15435874371) (lf 101167352037526))) (node (node (lf 1812062219) (lf 6241755211) (lf 3162419) (lf 1812062219)) (node (lf 51129237069837) (lf 118211594469526) (lf 3424633) (lf 51129237069837)) (node (lf 11879686315) (lf 1044962122311188646) (lf 15704342563) (lf 11879686315)) (node (lf 103366643826858) (lf 134156727894226) (lf 15369683030) (lf 103366643826858))) (node (node (lf 43431850270731) (lf 14027448523) (lf 3408207) (lf 43431850270731)) (node (lf 10773348927599370633250) (lf 1558295504352788506) (lf 1523728) (lf 10773348927599370633250)) (node (lf 3288670225) (lf 15906726115) (lf 16241770610) (lf 3288670225)) (node (lf 598083) (lf 9298276040563618513076) (lf 15436914790) (lf 598083))) (node (node (lf 14161240211) (lf 63228026183699) (lf 3539291) (lf 14161240211)) (node (lf 127005875314855) (lf 14832853197) (lf 14630469656) (lf 127005875314855)) (node (lf 8929043885775664726162) (lf 139104127393965) (lf 1523779) (lf 8929043885775664726162)) (node (lf 127008023044231) (lf 1711436585663037532) (lf 138554169589866) (lf 127008023044231))))) (node (node (node (node (lf 548883) (lf 1035945575865442438) (lf 139104664527037) (lf 138554706460786)) (node (lf 46731190542357) (lf 120410953375891) (lf 3424615) (lf 46731190542357)) (node (lf 8486322021408760414342) (lf 1135028616763703500) (lf 16241279000) (lf 8486322021408760414342)) (node (lf 16443154611) (lf 1974447) (lf 1876154) (lf 16443154611))) (node (node (lf 13355835527) (lf 58829174300683) (lf 3293455) (lf 13355835527)) (node (lf 10330573028832560988168) (lf 48934106587159) (lf 3482023) (lf 10330573028832560988168)) (node (lf 96218878664843) (lf 1941733) (lf 1425443) (lf 96218878664843)) (node (lf 8120639513) (lf 132507057856721) (lf 117661569302606) (lf 8120639513))) (node (node (lf 11476787339) (lf 14027432139) (lf 3408193) (lf 11476787339)) (node (lf 1237135) (lf 136903762043093) (lf 3375485) (lf 1237135)) (node (lf 12684992653) (lf 136905372803303) (lf 1491118) (lf 12684992653)) (node (lf 4094074909) (lf 68727597867123) (lf 136353804124246) (lf 4094074909))) (node (node (lf 11745222791) (lf 1712209) (lf 3359063) (lf 11745222791)) (node (lf 1482921) (lf 990912328639266970) (lf 15435874320) (lf 1482921)) (node (lf 1466419) (lf 15772246187) (lf 13825917006) (lf 1466419)) (node (lf 1745101) (lf 1693419988130267224) (lf 16242221170) (lf 1745101)))) (node (node (node (lf 1335431) (lf 14564270279) (lf 139104597409980) (lf 1335431)) (node (lf 47830433718279) (lf 981902380739747986) (lf 3342697) (lf 47830433718279)) (node (lf 7046766601) (lf 14765719760) (lf 1490972) (lf 7046766601)) (node (lf 16443220149) (lf 1892559) (lf 16241868914) (lf 16443220149))) (node (node (lf 7305658333200028598407) (lf 120410416439435) (lf 3178789) (lf 7305658333200028598407)) (node (lf 14698111123) (lf 1540278906820018198) (lf 3391859) (lf 14698111123)) (node (lf 129205167055019) (lf 1612345848116297766) (lf 1335363) (lf 129205167055019)) (node (lf 136351858475188) (lf 1666395641519816786) (lf 128656685744206) (lf 136351858475188))) (node (node (lf 13624500363) (lf 15906611405) (lf 3547567) (lf 13624500363)) (node (lf 352291) (lf 16711885013) (lf 3473789) (lf 352291)) (node (lf 11879702671) (lf 136905372803241) (lf 14362722390) (lf 11879702671)) (node (lf 103916332548268) (lf 139104933028083) (lf 126458467762266) (lf 103916332548268))) (node (node (lf 10035389090457605734408) (lf 14027448521) (lf 3490135) (lf 10035389090457605734408)) (node (lf 1876149) (lf 1810525) (lf 1335320) (lf 1876149)) (node (lf 133602945179827) (lf 62129722712109) (lf 1876150) (lf 133602945179827)) (node (lf 56630687948871) (lf 136905641238713) (lf 131956831289446) (lf 56630687948871)))) (node (node (node (lf 89070240874630) (lf 14027399305) (lf 3195139) (lf 89070240874630)) (node (lf 12282159239) (lf 14564368595) (lf 3457387) (lf 12282159239)) (node (lf 11879653513) (lf 1053968771944571042) (lf 14362001436) (lf 11879653513)) (node (lf 100617327796375) (lf 1974385) (lf 14362001475) (lf 100617327796375))) (node (node (lf 13422895238) (lf 1053962173263995018) (lf 3326247) (lf 13422895238)) (node (lf 120409073868947) (lf 118761685926086) (lf 3539315) (lf 120409073868947)) (node (lf 8633913990596238000266) (lf 15504007367) (lf 14631067738) (lf 8633913990596238000266)) (node (lf 103916399648923) (lf 134706483716307) (lf 138552290541646) (lf 103916399648923))) (node (node (lf 11543879818) (lf 1504246261309063182) (lf 3293509) (lf 11543879818)) (node (lf 1400995) (lf 1558296054712647754) (lf 1335312) (lf 1400995)) (node (lf 11745419407) (lf 1630362445917470794) (lf 15436464230) (lf 11745419407)) (node (lf 614467) (lf 139104664576181) (lf 136354072559706) (lf 614467))) (node (node (lf 12013723795) (lf 1080978823360118984) (lf 3440987) (lf 12013723795)) (node (lf 100617059377319) (lf 51133398229021) (lf 548888) (lf 100617059377319)) (node (lf 133602945163411) (lf 139104127639757) (lf 16241836146) (lf 133602945163411)) (node (lf 118210990497927) (lf 136905573990584) (lf 131957099724906) (lf 118210990497927)))) (node (node (node (lf 11208302727) (lf 1663051) (lf 3449251) (lf 11208302727)) (node (lf 963870385950048390) (lf 16443449557) (lf 3375473) (lf 963870385950048390)) (node (lf 8560118009301034123400) (lf 860261) (lf 15435874332) (lf 8560118009301034123400)) (node (lf 100617260679318) (lf 1657386792527724592) (lf 15704342595) (lf 100617260679318))) (node (node (lf 2885804043) (lf 7315497035) (lf 3195187) (lf 2885804043)) (node (lf 10478164998020038606868) (lf 1777753) (lf 3449251) (lf 10478164998020038606868)) (node (lf 12684992683) (lf 1908841) (lf 15704809578) (lf 12684992683)) (node (lf 103366643826842) (lf 134156727894194) (lf 126458199326806) (lf 103366643826842))) (node (node (lf 43431850270727) (lf 14027448519) (lf 3440975) (lf 43431850270727)) (node (lf 1384611) (lf 121510733439179) (lf 548880) (lf 1384611)) (node (lf 7583703057) (lf 15906726091) (lf 16644423800) (lf 7583703057)) (node (lf 11953940565911115726914) (lf 9150688575524852891828) (lf 15704342629) (lf 11953940565911115726914))) (node (node (lf 14161436819) (lf 120410953392339) (lf 3318163) (lf 14161436819)) (node (lf 100617059360903) (lf 16980353243) (lf 1875992) (lf 100617059360903)) (node (lf 8929061900174174208146) (lf 8855504637150434525356) (lf 13825949774) (lf 8929061900174174208146)) (node (lf 1035945575865450695) (lf 1711436585663037500) (lf 133057014022256) (lf 1035945575865450695))))) (node (node (node (node (lf 9518817198302440800262) (lf 1646665) (lf 139104664395965) (lf 9518817198302440800262)) (node (lf 14228553877) (lf 133605092909203) (lf 3457383) (lf 14228553877)) (node (lf 1384489) (lf 1810649) (lf 286748) (lf 1384489)) (node (lf 12685090997) (lf 1925351) (lf 15436562534) (lf 12685090997))) (node (node (lf 11208417415) (lf 129207314784459) (lf 3522833) (lf 11208417415)) (node (lf 1269787) (lf 1540279456911474758) (lf 3506545) (lf 1269787)) (node (lf 102815948431499) (lf 2007269) (lf 1425571) (lf 102815948431499)) (node (lf 136901614297269) (lf 132506789224625) (lf 119860592590926) (lf 136901614297269))) (node (node (lf 13624270987) (lf 14832738507) (lf 3440961) (lf 13624270987)) (node (lf 10335993998) (lf 14564384969) (lf 3391869) (lf 10335993998)) (node (lf 15906349229) (lf 136904835915977) (lf 1523886) (lf 15906349229)) (node (lf 8389107741) (lf 66528306159669) (lf 138552827412566) (lf 8389107741))) (node (node (lf 13892706439) (lf 62127843434569) (lf 3408215) (lf 13892706439)) (node (lf 1876137) (lf 120960977617050) (lf 15704342544) (lf 1876137)) (node (lf 1378130076700524562) (lf 1062978719843958954) (lf 14362787926) (lf 1378130076700524562)) (node (lf 1876181) (lf 1693419988130267192) (lf 16644874360) (lf 1876181)))) (node (node (node (lf 1204363) (lf 15638012103) (lf 139104597278908) (lf 1204363)) (node (lf 12282159251) (lf 1089988771796639890) (lf 3359083) (lf 12282159251)) (node (lf 12416524455) (lf 1859683) (lf 1523740) (lf 12416524455)) (node (lf 101717107957927) (lf 1892527) (lf 16644522104) (lf 101717107957927))) (node (node (lf 13745036271623) (lf 129207314768011) (lf 3195173) (lf 13745036271623)) (node (lf 12550627467) (lf 119311441748167) (lf 3424627) (lf 12550627467)) (node (lf 129205167022219) (lf 1612345848116068390) (lf 13825761358) (lf 129205167022219)) (node (lf 136351858475176) (lf 1666395641519816754) (lf 131955220676686) (lf 136351858475176))) (node (node (lf 15944059559947) (lf 8707854109071898132620) (lf 3178821) (lf 15944059559947)) (node (lf 417827) (lf 16711885001) (lf 3539325) (lf 417827)) (node (lf 96218744414351) (lf 136904835670185) (lf 14631157850) (lf 96218744414351)) (node (lf 138551150149804) (lf 136905641320661) (lf 128657491050586) (lf 138551150149804))) (node (node (lf 3422740499) (lf 16174948559) (lf 3539287) (lf 3422740499)) (node (lf 1026919682631073954) (lf 68725718605909) (lf 1425432) (lf 1026919682631073954)) (node (lf 133603213615283) (lf 59930564993069) (lf 15436529766) (lf 133603213615283)) (node (lf 118211393167559) (lf 136905641107641) (lf 133056342933606) (lf 118211393167559)))) (node (node (node (lf 1105927) (lf 15638143177) (lf 3260675) (lf 1105927)) (node (lf 14429642887) (lf 14832804051) (lf 3506539) (lf 14429642887)) (node (lf 15637815465) (lf 1089997568963535010) (lf 14630469660) (lf 15637815465)) (node (lf 101167352135846) (lf 62129722695761) (lf 14630469699) (lf 101167352135846))) (node (node (lf 13423149193) (lf 1053962173398212746) (lf 3162411) (lf 13423149193)) (node (lf 120409073868939) (lf 118761685926038) (lf 3277173) (lf 120409073868939)) (node (lf 1417261) (lf 15504007335) (lf 15435874339) (lf 1417261)) (node (lf 102816351084699) (lf 134706483585203) (lf 119861129461846) (lf 102816351084699))) (node (node (lf 13691363466) (lf 1504246261309030414) (lf 3440973) (lf 13691363466)) (node (lf 1466531) (lf 1558296054712647706) (lf 1425424) (lf 1466531)) (node (lf 792729753094504590) (lf 1630362445917274154) (lf 15704899690) (lf 792729753094504590)) (node (lf 680003) (lf 139104933028053) (lf 138553095848026) (lf 680003))) (node (node (lf 14161207443) (lf 1728595) (lf 3473755) (lf 14161207443)) (node (lf 96218610196615) (lf 68725718605853) (lf 13825064984) (lf 96218610196615)) (node (lf 133603213598867) (lf 139104127639725) (lf 16644489336) (lf 133603213598867)) (node (lf 127007083520135) (lf 136904768684216) (lf 133056611369066) (lf 127007083520135)))) (node (node (node (lf 13355786375) (lf 50033081294923) (lf 3482023) (lf 13355786375)) (node (lf 48929945346069) (lf 14564368533) (lf 3408241) (lf 48929945346069)) (node (lf 1400875) (lf 958565) (lf 15704342556) (lf 1400875)) (node (lf 1515577) (lf 1657386792259289136) (lf 16107044931) (lf 1515577))) (node (node (lf 2885902347) (lf 6241787981) (lf 3277107) (lf 2885902347)) (node (lf 10478164998020038606860) (lf 48934106505241) (lf 3506553) (lf 10478164998020038606860)) (node (lf 15906218155) (lf 66528037642343) (lf 16107462768) (lf 15906218155)) (node (lf 103366643761306) (lf 134156727763122) (lf 128657222615126) (lf 103366643761306))) (node (node (lf 1215980696489771014) (lf 13893198023) (lf 3457359) (lf 1215980696489771014)) (node (lf 1417379) (lf 121510733439131) (lf 14362001424) (lf 1417379)) (node (lf 132503030849709) (lf 15906726059) (lf 16912859260) (lf 132503030849709)) (node (lf 1679561) (lf 9298262528114529304756) (lf 15705350250) (lf 1679561))) (node (node (lf 7748434236364146507923) (lf 133605092925651) (lf 3514795) (lf 7748434236364146507923)) (node (lf 127005875364007) (lf 139103053766861) (lf 15435874328) (lf 127005875364007)) (node (lf 7852171315) (lf 1974507) (lf 14362820694) (lf 7852171315)) (node (lf 963883583378350214) (lf 1711436585662906428) (lf 136355548954736) (lf 963883583378350214))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcaa303c15d09ad 0xe7a304c1d303b2 0x1344240460b8c0e 0x183e03981bc8c1b) (w 0x12ea210c4210895 0x1846223844b897a 0x128625d84bd0941 0x184e04b80910029)) (q (w 0x12e21f2c33f07c9 0xf9419586158c1a 0x107c2434617867e 0x66230dc3310c33) (w 0x134424e461d821e 0xf0419c819c8c3f 0x5cc0dd433982ea 0x182e19f860a8c43))) (q (q (w 0x188e06b81770029 0x31a21dc4c10875 0x62c1f046258132 0x18a630f84808c4f) (w 0x6040bc462b8732 0x4f409f840c8c5b 0x18c629880148c5f 0x151429480610029)) (q (w 0x117e252845e8c67 0x11c2230c47f08c1 0x14d400a463589a2 0x18de31a84c48a6b) (w 0x7a2295c52b0029 0x103231cc3030602 0x3b41928327039a 0x9ac0f4463b81d6)))) (q (q (q (w 0xc94193840a8c7b 0x11a625e84688c7f 0x52320c4d108c9 0x11a422e45298a52) (w 0x191626484c68c87 0x14c62dd853101dd 0x16ee19283270819 0xef2323c3cd07e9)) (q (w 0x1240dd4649864e 0x1140e0464b837a 0x193e05980c68c9b 0x194603180610a95) (w 0x194e06980d70339 0x2cc05780ab0a69 0x195e03080c68cab 0x2ac2944659815e))) (q (q (w 0x1a4063465b815e 0x197e1e683bc8cbb 0x11ca330c4d108b1 0x198e23384738992) (w 0xf341f8466585ae 0x19a625e845c8ccf 0x1732335c22d05c5 0x157a336c5ef04f2)) (q (w 0xcba337c50b038e 0x149c00a4671867e 0x194e32980148ce7 0xeea297c52f0029) (w 0x40a33ac321064e 0xc9c1f9467781a6 0x5c40cc46798646 0x107e20f84a28cf7))))) (q (q (q (q (w 0xfaa247c4d1091d 0x3940d644a38942 0x12f425741ad835e 0x12be26884aa835f) (w 0xb9c17582470465 0x131233fc0690cfb 0x12bc24e4681891e 0x1a1625c83ea8d07)) (q (w 0x12ec1ff841d0995 0x6040c381bc883b 0x104e26084128d0f 0x1a2606d8007085a) (w 0xcc2345c4c90959 0x120a20dc41b0906 0xcc4256c4ad0992 0x191424f468d8766))) (q (q (w 0x1a3e1e183fc893f 0xffa348c0b305cd 0x2240634693878a 0x36419083168d2b) (w 0x1a5e19f83ea862f 0xf7222cc61f08b1 0xb7c0df461f853a 0x1a66252849485bf)) (q (w 0x1044205818d07b9 0x124626484908d37 0x1042264c299051d 0x9bc186469d8542) (w 0x19c03486728d3f 0x1a8e30385588d43 0x1272352c36b0801 0xa7c04346a78c82)))) (q (q (q (w 0x7a203fc07f0312 0xaec15b81ef0586 0x6261068200810f 0xe7214fc2bb056e) (w 0x12f424246a986d6 0x187630e86768d57 0x7a2356c2fb05d1 0xbec17146af85f6)) (q (w 0x9c01582ba8d63 0x1ad614d81e88d67 0x1ade011802b04c5 0x31a35cc24705cd) (w 0xb1c0f446bb815a 0x7e415d46bd8586 0x91410581e88d7f 0x7a2360c30d0572))) (q (q (w 0x38c0d846c3859e 0x108c25583ac8d8b 0xd9c1c383168957 0xfdc0c583de8d8f) (w 0xbe435746c987e2 0x1b2e16083e88d5f 0x38c0b046cd878a 0x6040d5416182c6)) (q (w 0xfd408d835282c7 0x9b431e46cf87e2 0x18f630e819c84db 0x1002276c4ed0029) (w 0x113a211c423098a 0x104e0ee80070826 0x2140408031005e 0xc52017c0a3014a)))))) (q (q (q (q (q (w 0xf82018c38f0716 0x52227c407031a 0x9cc0f440dd81ba 0xfc419386c884e7) (w 0x1b4e0b9819c8da3 0x73a36ac1730381 0xc5236bc407031a 0x8340ff43158642)) (q (w 0x1b6615083ba83ff 0xfc236dc2fd081d 0xfd236ec34f0596 0xbaa36fc3f10236) (w 0x5cc1e046b98d72 0x1b8e0b581988dc3 0x104e10f82230825 0x8ca372c2c9056d))) (q (q (w 0x1b9e17382e30096 0x1ba60c283b707b9 0x11c2375c0b30379 0xd52211c2d50846) (w 0xb34361447186d6 0x9ce13882728d87 0x125624a84a508ed 0x6ea376c35905aa)) (q (w 0xef2377c185031a 0x15142a386f182e6 0x1bd609786d48de7 0xcaa37bc063018d) (w 0xe941f8462b8c56 0x11b623f846c874b 0xdfc37cc2750619 0x1bf617b850a8df7)))) (q (q (q (w 0x79414e82a10df5 0xf9425083988dff 0xe662aa8559067e 0x1c0615a8029056d) (w 0x152a381c35b0781 0xe2437f470583da 0x70c0dd85468dff 0x1c2616084ee8e0f)) (q (w 0x1c2e38082010569 0xc32386c2c90d9d 0x5cc2a3470f8592 0x9c33b47118a8a) (w 0x1c560cb81990e27 0x1c4a381c7110e05 0x1c4e0cb819901ca 0xc3238bc02b0401))) (q (q (w 0x7a438cc24d0496 0x151a38dc27f0592 0xa342a2807b0daa 0xef4383868e8e3b) (w 0x13142a2854702e6 0xaf4153846509a2 0x934125855f061a 0x153413b836906ea)) (q (w 0x1b3a232c35f06b6 0x7a4361868f8532 0xe2438284648e0f 0x1c0c38d87070a9a) (w 0xc32232c5550aa6 0x1b0c14c8297074a 0x154c232837303d2 0x1bbc2a343738e06))))) (q (q (q (q (w 0x794379855307c2 0xdd41ad835f074b 0x67438b82b888cb 0x15142a381730132) (w 0xdce1b984648e0b 0xa5c232c3890df5 0x154c1b981e9052a 0xcfc19543738e06)) (q (w 0x1c5e03b81988e07 0x1c6e1e8816d0779 0xdca38fc18d0379 0xd141f84373870e) (w 0x1c8e14c83f08e43 0x151a392c3cd0815 0xe2438547278da6 0xfbc0cc47298592))) (q (q (w 0x1cb633783fe8e57 0x1ac62a782270d61 0x1cbe2af83030e49 0x151a398c11106a5) (w 0x3c420d47338166 0x3041ff86d3098e 0xefc33781c10786 0x1b840b9830f06c6)) (q (w 0x1bf42aa83f90a8e 0xe242a581ed0a8a 0x1ac42aa87290a9a 0x7a4397855303d2) (w 0x77220dc3730aa6 0x694277445588aa 0xf040c283e0898f 0x2642a246b18776)))) (q (q (q (w 0x39404a81028e53 0x189c1f08199032e 0x15142a38173077e 0x154c20d83f90a4e) (w 0x80401587268207 0xe242a280990576 0xc3c37085468e4f 0x1c242ae86170a8a)) (q (w 0x7b41e1854d0aba 0xe2431c854b0816 0x40c2af87270a9a 0x106c2a9855506e6) (w 0x4241a141038ab2 0x1c2a20dc32b0662 0xdfc08146178592 0x11e623f84788207))) (q (q (w 0x9d223fc0b705d5 0x1bfc081472783ca 0x1bfe38883be8207 0xc0420541038206) (w 0x155438185588e5f 0x121633484848e6b 0x94a334c6390815 0xe1c081473783da)) (q (w 0xa5414b86fa8207 0x1ce6081838903ca 0xa3403d81c10a8d 0xe2418387048e77) (w 0x1ce40f482fb0e76 0x40c1dc83630aa6 0x151c05781c08e7b 0x6ec0a280548e7f))))))) (q (q (q (q (q (q (w 0xee41858547049e 0x40c1b9836306c2 0xe2439e81e90e0a 0xd8c2a987390e76) (w 0xee439f81030772 0x182a0a2c10306c6 0xa9c15e830d04ca 0x1344252849d08d6)) (q (w 0x7b439a8481090e 0x1cf40a282830a9a 0xe242a5855504ee 0xdfc2ac8103061e) (w 0xbec39982e8828b 0x1c1c14a871d0773 0x5142ae86cf0e1a 0x154c1da836106c6))) (q (q (w 0x31a0a2c37f0206 0x3c03b807b00d6 0x40c39c828d0016 0xfe41d243618712) (w 0xb6c05381c0874b 0x12ec25e84750a8e 0x19a41e183b707ca 0x157415e83a50abe)) (q (w 0x91c122870f061a 0x9dc1b98367043a 0x5141bf85590aaa 0xd8413f81e90a9e) (w 0x1c12122c5530206 0x1cb21d2c3610712 0x6642a243b5898a 0xe9415882c90c4e)))) (q (q (q (w 0x5141818711077a 0x40c1b0827f03d2 0xac0ce41458aa6 0x5430982b90a8a) (w 0xe962938547025e 0x152240c0f90339 0x151c1278129025e 0x1c441d283650616)) (q (w 0xa1c0f48245028a 0xdcc2a9836104fe 0x89c1dc41458206 0x154c0a2828103d2) (w 0x36418a41038206 0x5f606b817c828b 0xf7a122c32707b9 0x36418c427f864e))) (q (q (w 0x5ee06b817a8503 0x4d2098c0d50261 0x354099413581aa 0x41606981048267) (w 0x5e218ac32707b5 0xc9c313417981ae 0xd8619383e08633 0xd421b2c32506f9)) (q (w 0xc8c1a943518646 0xdce06b862c86a7 0x187a1bec0630d41 0x36401843a5864e) (w 0xee619386e88063 0xd0a1edc2a1089d 0xc7c1e54343863a 0x33e06781668797))))) (q (q (q (q (w 0x482079c0cb01e5 0x7542094121819a 0xf7620c800682cf 0x1a1efc415000d) (w 0x10b406d4007882e 0x36e21780da87c3 0x772209c45103b9 0x115c12141dd88a6)) (q (w 0x105622684268487 0x10aa20bc44d0851 0x130421b4419889a 0x10a6261843c884f) (w 0x36a1efc4c307bd 0x130c20940db8986 0x1e24d80068827 0x10920eec49b03b9))) (q (q (w 0x11f41ee442588fa 0x10ae23e845487bb 0x52216c4410869 0x38400a40d381a6) (w 0x36606c801481c3 0x52064c0c90029 0x35c00a40d581aa 0x37e06f801481af)) (q (w 0x52217c52d0029 0x150400a44358a72 0x10f629f8014886f 0x52220c5090029) (w 0x14f400a444d8a86 0x5626a8014889f 0x3ba006c00d01dd 0x4c07740118022)))) (q (q (q (w 0x3be19082808027 0xee2018c3210061 0xc9c1ed42818532 0x40e1c381028773) (w 0x15641b587090731 0x1cda1ccc2650aae 0x11462a583db8442 0x114e0a287110781)) (q (w 0xa6437944558206 0x7a4081814508aa 0x11cc22d44578aa6 0x994137845088fb) (w 0x121e012820088a3 0x126e08181450de5 0x1296008800d01ad 0xef225dc3830a95))) (q (q (w 0xe4a25ec28d00fa 0x4ca135c27104d6 0x6ec07482718092 0x18e41dc8361037a) (w 0x2c03b863c8983 0x134609e81ce8987 0x135605386d5037a 0x135416b86350769)) (q (w 0x18e4260855f07a2 0x151c2a2830d05da 0x9dc1e1854f0aa6 0x11540f2826b076e) (w 0xed608184570936 0x6740c5810f0361 0x151416882b10332 0x135609e81328983)))))) (q (q (q (q (q (w 0x1ec284c1c1037a 0xa342a38527801e 0x40c1da84c10592 0x11541db845703ca) (w 0x8a417443b58936 0x19cc24dc0b308ab 0xfbc0cb8199004e 0xc342a3854505a2)) (q (w 0x51438883bd04d6 0x115c17d81e50206 0x114c1da82890506 0x8a426a426b8206) (w 0x151c17481c1037a 0x9621dac7330e22 0xa5c36c44538c86 0xef414c83c088af))) (q (q (w 0x1356293828c8983 0xe72296c66305b5 0x14f624e853982ba 0x1bfa29fc38d0a95) (w 0x1be22a0c2970542 0xe0438883bf053a 0x154c0f4854104a2 0x150e135853f04d6)) (q (w 0x9ac309c38104e9 0x15042a18295061a 0xd922a0c55303d2 0x1cbc2a1c40f028e) (w 0x9ac1c685408c3f 0x25404780d88a83 0x9a420f839c8c4f 0x100426b8607099a)))) (q (q (q (w 0xdac37e83f90cde 0xe341c0854b0ab2 0x133613581030aae 0x4ca316c0770519) (w 0x114099464b8c96 0xe7424f83fc8d43 0x14fe110853e87fb 0x44009800d0ce5)) (q (w 0x1ba613b83be8db3 0x6941f4861103a1 0xb041e181c30c0e 0x92c27786690822) (w 0x15041818553061a 0xb4413583810ab2 0x15042a681e50aba 0x1c4426a83be8c23))) (q (q (w 0x40c30883cd0a8e 0x157c169854103ca 0xdec13844d5899a 0xc0c20881bd0376) (w 0x66407d81b08c23 0x18440e480990da6 0x40c2a285470e22 0x26415c426b84d6)) (q (w 0x157c13585408c23 0x1c3a135c4d5099a 0x135413587250496 0x1504266855f0606) (w 0x5d404781988497 0xbec08183b484d7 0x40e2a0824b0a9e 0xb52125c1af08b9))))) (q (q (q (q (w 0x11442ab43b588fa 0x1554385854d06fe 0x131c1f3426f84de 0x19bc1ff84cb0896) (w 0x40c2ad83c505da 0x154c0f483010abe 0x131e2aa8559067e 0xeb4188837f0aad)) (q (w 0x1c2c3948086899b 0x12bc26682790a9a 0xa5c33783ff098a 0x1554081855b078a) (w 0xbe42a783010abe 0xa6c2ae84c705da 0xb52043c55303d2 0xdac11083fb0c6e))) (q (q (w 0xe1c1c685570a96 0x153439482b6898f 0x157c1e284c704f2 0x40c2ad855d05da) (w 0x153c14b829b0ab2 0x154c0f4830105f2 0x21e0438381010e 0x7a4150829b0d9d)) (q (w 0x129a263c0870aa6 0x108a253c2d508f2 0x152c211c36b0442 0x19bc1c3838d0aae) (w 0xccc15a44cd84f2 0x13342af44d58a9a 0xbb426383f109aa 0xa8414b83010536)))) (q (q (q (w 0x154c0f482f90a9e 0x156404381030ab6 0xb5423c8488898f 0x133611081ed0656) (w 0xe0c2ab854b0622 0x185a26ac27906fe 0xcf426a854d0706 0xbb4081855b07e2)) (q (w 0x155417c854f052e 0xa8414d84c70e42 0x21e043855303d2 0x74214dc45f04b1) (w 0x131e26782f98842 0x133e04a808f0ce5 0x128a26ac0870df1 0x155419f860b034a))) (q (q (w 0x15641608275071a 0xae2251c26509de 0x153426a825d0e52 0x1574043830d0946) (w 0x71c20e83e88947 0x15521f4c3c505ee 0x111c1c3844b0d2e 0x70c0a381d106ca)) (q (w 0xfa42af840f0816 0x156428581a50c0e 0x128c15e829d09de 0x1574043855303d2) (w 0xeb220ec1030ab6 0xfa428544478d16 0x13bc16081a50947 0x114432182a689ab)))))))) (q (q (q (q (q (q (q (w 0xe042ab855503da 0x13bc160830d06fe 0x114613c869f0a96 0x117c12981eb0c21) (w 0x157c1e283ad0962 0xc4413b82990816 0x155c2aa870b0442 0x15141bf83810742)) (q (w 0x1a7c2a581030ab6 0x1c2a1d0c30d04ca 0xe842a645418702 0x21c2a981e908a2) (w 0x11aa1d0c1030ab6 0xc4415383550d32 0x114613c822103da 0x155c1c085550976))) (q (q (w 0x157c205836906e2 0x40c2ad808709aa 0xb0c2a6829d057a 0x10742a981e90742) (w 0x97c15a43a18aba 0xe6212fc27d05c6 0xe661e28389071a 0x2cc1b2822b05d1)) (q (w 0x157c36d840b028e 0x153434882990732 0x151c186827504be 0x154c0f481030ab6) (w 0x1ccc173422b810e 0x7a4115825f852a 0x153c2ae80870aa6 0x9f4385422b8742)))) (q (q (q (w 0xf1605982e88733 0x11ac22f8253043a 0x7b43488277054e 0x13bc1cc854d0582) (w 0xc342a5854704ca 0x97c1c085550d3e 0x21c2a981e90456 0x8ae1d0854f0aba)) (q (w 0x7a4166808708c9 0x111a12fc22b0aa6 0x9bc2a6845b04f2 0xc441e182990c2e) (w 0xe041d1855507e2 0x40c2ad830d04ea 0x9be2a981e9059a 0x153429e82790955))) (q (q (w 0x1b3c15a83110786 0x9741b585550e0e 0xc342ac8265071a 0x40c2ad826f0d3e) (w 0x154c0f482cd010e 0x155c2a784d70456 0x1a7c137425d84be 0x102c207814706ca)) (q (w 0x155c12e855f07ae 0xb34043854f04be 0x976115855303d2 0x9d437383a30e45) (w 0x97e166830d0df6 0xe3412d870705c5 0x974186825f0d3e 0x7a411582cd010e))))) (q (q (q (q (w 0x150c20540878aa6 0x130a12dc3d70457 0x634122425d80fa 0x9be0d7847484bf) (w 0x10421ccc0250575 0x1b6212fc40b04be 0x108423143a18aa6 0xad403b8290883b)) (q (w 0x8842ab44478572 0xf561ea83bc88cb 0x8ee11f823b04a5 0x8fe02382490465) (w 0x4ca255c1f30569 0x1c4a25dc1c10396 0x5ea261c3610632 0x7040df84d58306))) (q (q (w 0xba403d828e8a7b 0x182e0f682a68a87 0x111a293c07d0a4d 0xc12334c1e103e6) (w 0xba234fc1df03c2 0x3c03d82338466 0x65a36cc6e7051e 0x72c1d046f382e6)) (q (w 0x1bf61e183f28df7 0x5f237fc1f50571 0x1c160ce819b0302 0xb1616582c503d1) (w 0xb8a383c2a10d91 0x69c1f945438a86 0x72c208470987b2 0x1e40bd470d86ee)))) (q (q (q (w 0x1b220bdc1bb037e 0x482364c1e10426 0x672213c3e1084e 0x63413f471382e2) (w 0x1c860d483f68e3b 0x794043472d8692 0x994186472f83c2 0x1cd601481fe8e67)) (q (w 0xef2305c2790c15 0x4a40dd472b8e56 0xa241e0473782e6 0x1ce60a3840e8513) (w 0x1cee126824905c5 0xb1217fc2ff0e49 0x6f239dc2830e76 0x1cec17f473d82e6))) (q (q (w 0xde420642ff858a 0x1bee0c386fa8e77 0x1c5225ec4bd0775 0x83c308471582e6) (w 0xf5c367461187e2 0x5fc1e5473f83c2 0x7a21e5c3ad0766 0xdd412f425b84b6)) (q (w 0x24c15b425f83d2 0xf3c1dd4741850e 0x10fe21f80ce879f 0x12ca3a1c2950521) (w 0xf0c1d8474588da 0x1d260f283648e8f 0xa9a3a5c2790551 0x198c156474d84f2)))))) (q (q (q (q (q (w 0x18e412f474f85aa 0x1d461ec83f484bf 0x1d4e11083b507b5 0x9fa3aac461092d) (w 0x1d661f98757853a 0x1d6e013807701a5 0x15da3aec12b037d 0xbe4231475f834a)) (q (w 0x1d8e02480d48ec3 0x7023b2c1c70af1 0x2cc1754767825e 0x6fc0c181c085d7) (w 0x4c00885288ed3 0x1d94286476b8ada 0x343b547658606 0xa7414a83ba8ed7))) (q (q (w 0x1dbe14a828c8edb 0x19923b8c183081d 0x18b2332c74d04f2 0x1904342462d852a) (w 0x7b4229860a8d0b 0x9e4296860a88a7 0x1dae2b6876a8a5b 0x18561f58615065d)) (q (w 0x10423b9c1a5067e 0x6ea3bac1410286 0xda3bbc1bf00f2 0x1c1c1f847798232) (w 0x1dee25683ac8e0f 0x1d6e15a875b0571 0x1aea256c4ad075d 0x60c0e746bb8122)))) (q (q (q (w 0x7023bfc1410efb 0x1d0c15c4781832a 0x1e1603a80d68f07 0xae229ec12b0a79) (w 0x1e1e0fc86bf052a 0xd9a2f3c6790bcd 0x83c15c478986d2 0x1244241478b842e)) (q (w 0x6aa3c6c33106b2 0x1e3e1fa86df030e 0x62238ec4070e39 0x62615d82b7004a) (w 0x18c21a8c78b06a1 0x6f23c8c095011e 0xa5c17444bb8976 0x2723c9c47f051e))) (q (q (w 0x1e1204ec009001e 0x1e560cd8197012a 0x80a1bdc37b0821 0x8341014797841e) (w 0x13c02986888407 0x2a404080bc809f 0x1a2618883ae80a7 0x5e23ccc3cd0de1)) (q (w 0x91c0c183670366 0x5e61ba840b081a 0x103416e81b306cd 0x102416f42dd8816) (w 0x103c0da82e885bf 0xb741ae835f05be 0x85c25e83f306e6 0x1f40bc81e9058a))))) (q (q (q (q (w 0x1db41e683bd0776 0x39c0d585e682f3 0x5e61f1817901da 0x12941bb81cb0819) (w 0xfc41b981810646 0x1f40bc83f50dbe 0x5e61e683bd0776 0xe7a162c1ed04ad)) (q (w 0x89c35642dd84d2 0x1b7c0b183f4844f 0x7b412c4163877a 0x6fa16fc5af0bda) (w 0x1b842ad435d8166 0xf7421c435f8a8a 0x3421b43678242 0x14aa1b9c5e50022))) (q (q (w 0xdd62c28011001a 0x4121eec0b30381 0x952082c157071e 0x4c1ba440988fa) (w 0x179e05781be88fb 0x71c17b84c70d49 0x10341508244898f 0x130418c46ad8822)) (q (w 0x1e40ce4319877a 0x1e6e0c381ba8edb 0x5ea30dc61b08ed 0x1a74122479d8396) (w 0x1ce639c840a8d3b 0x149e0e081290a4d 0x3ba3cfc065018d 0x1e6a3d0c33b070e)))) (q (q (q (w 0x43c0ab479b8302 0x1a7418a47a38226 0x1a761c2858a862b 0x8023d2c2c90361) (w 0x1e40ce80ff0722 0x1ec15d82b7041a 0x151c04c86530132 0x62407f806a8f4f)) (q (w 0x1ea601883bc80d7 0x1eb63d287ab8316 0x199e38786670609 0xa4433387ab0361) (w 0x77c0f0820b0f16 0x43c00782b90402 0x63c2a380ff053e 0x199e3d380b10132))) (q (q (w 0x199c14a87ad0521 0x1e9c058800f053e 0x151c07f810f0132 0x199e2a38391031e) (w 0x50c20684c70b21 0xdd42c4858b0282 0xa7c1db850f0b02 0xe3c1c2839102b2)) (q (w 0x151c3d1838b02ae 0x199c0ce87050302 0x3c02180490162 0x10e04c819f0f4e) (w 0x62403e81550339 0x264030865300d2 0x10e1c780430c4a 0x62623b8619065d))))))) (q (q (q (q (q (q (w 0x672021c0430a8d 0x151c0d880fd0302 0x55c1c58134865f 0x44c087854700ca) (w 0xcba09ac00901c6 0x4d602181350132 0xae401682cb0ef1 0xadc1f783ba8597)) (q (w 0xcbc14180b8865f 0x19438280c70062 0x2c09a854701fa 0x10e04c80430012) (w 0x94a05cc38f053d 0x10c2b041358442 0x19403080148087 0x6040c381b8802b))) (q (q (w 0x4ac0dcc7a30356 0x25c04c80c10a52 0x1e0a197c0150086 0xa421bac6b30056) (w 0xb2c15b81f50d1e 0xe140d884e30f4a 0x6040db87a3071e 0x194c07e86d3033a)) (q (w 0x31c05780b309b2 0xb2e0218015065e 0x5c40ce814f0381 0x1fe03f82b6865f) (w 0x244063832f09b1 0xb2e02182cb0156 0x1aea197c0970f3d 0xcbc06a82850cfe)))) (q (q (q (w 0x131e096812b0166 0x3540488153018d 0x138e021812b065e 0xb540f5829b08ed) (w 0x199e04c86528537 0x19fe05586530cb5 0x9a423b845f04a5 0x7ac110857305b6)) (q (w 0xae42b2838504ee 0x15a41648391056e 0x4b416581ad0ae2 0x672096c043098e) (w 0x19fc09682cb81fa 0x6dc06080a70256 0x1de2096c04309c6 0x86615c802d0432))) (q (q (w 0x6e2263c0650c65 0x6e605780610c4a 0x131c3d1879b0355 0xa42271c043025a) (w 0x7d415b83530e46 0x1e940d8838f070a 0x1e8c05981730432 0xcbc16580fd0f36)) (q (w 0x138c04c865300ca 0x138e021812d0372 0x1ae005806b0e25 0xadc03582c90359) (w 0x31c034812d0372 0x138c04880430156 0x6e603e81c080d7 0x4b427180ab00d6))))) (q (q (q (q (w 0xb2415c406b8086 0x2bc05586530056 0x63c3cd81c10362 0x151404c8043021e) (w 0x184c186412d80d6 0x9432980630402 0x79414a82970572 0x1c4c369829103c2)) (q (w 0x67402181b5018e 0x138e03585450132 0xe1c174823f0d35 0x39c0e782fd071a) (w 0x1b4211fc1b101c6 0xe8415c81cb0666 0x1b4c11f81a90592 0x15140ce81b50302))) (q (q (w 0x9841078486847f 0xe8415c81cb0da2 0x60436981a90592 0x1af2130c545033a) (w 0xba434d86c10492 0x38c07381cf05fa 0x1b4c11f82610362 0x15140ce81b50302)) (q (w 0x6d406384e304fa 0x15140218099033a 0x198412c423f80d6 0x152c0e8853f0886) (w 0xe1c35185570a9e 0x18c23f82010702 0x8340128653008e 0x8fc15b82bb03d6)))) (q (q (q (w 0x70c0da80c700b2 0x6740218713033e 0x8fe03585450132 0x4b411f80c3037d) (w 0x1cbc14842498086 0x26436987130166 0x128c2ad42618a8a 0x103c2ae855f0a9e)) (q (w 0x185c15e8307074a 0x7d40fd8261056e 0x2cc329821903f2 0x67c1248625015e) (w 0x60402187130da6 0x1ac2a28099033a 0x194a096c12d047e 0x6720fcc045004a))) (q (q (w 0x2bc0db86530d66 0x26415d81f90c4a 0x2ac0b8807e83f7 0xe8203fc09903f6) (w 0x15140b885270d0e 0x2640558713021e 0x1ac2a2812d00fe 0x89c35e41fb8086)) (q (w 0x1e9407180e70266 0x1b4c0ce82910302 0x194c15c8023052a 0x264063804503f2) (w 0x1ac2a2812d00fe 0xef20fcc1fb0086 0x3a40c5813306c6 0x4a40a242198362)))))) (q (q (q (q (q (w 0x8640d3872b0742 0xac15c82950522 0x194c0ce8101021e 0x7e405780b3036e) (w 0x264096807f03f6 0x10e03580430a8a 0x1032035c3b504b1 0xc442b7407f879a)) (q (w 0x7e61268364825b 0x1ba20fdc4c70a89 0x54c0e042198786 0x10340fc840e844f) (w 0xfd410b873083f3 0x1cc41fb423f87e6 0x8fc13f829d03c2 0x93619f839a8493))) (q (q (w 0xb62130c34b0751 0x1dec195427d8442 0xcce21d83e0853b 0x7a21cdc2ed0821) (w 0x9e43a743b5868e 0x163c16084f287c3 0x15dc16084f08877 0x25407e802c88ff)) (q (w 0x1f40be448780ca 0x131e0c283b70947 0x1c9a271c36b07f9 0x6140cb452783c2) (w 0xbec11482e48a7f 0x65c03a817c85cb 0x1d141d946138336 0x194a319c2790e96)))) (q (q (q (w 0x26431280af0156 0x19ee047867a8cff 0x1a3e05780ab01a5 0x884188861b05b5) (w 0x1aee34780c68c37 0x1e12360c3910ac9 0x1b460de81bf0256 0x1c72158c2b10c59)) (q (w 0x2643c8462d8542 0x129600984a48dd3 0x1ac2165c09b0595 0x79c39f46b18cea) (w 0xd9e066836683cf 0x2e211fc679047d 0x3c29e40b98722 0x12c17082348a7b))) (q (q (w 0xb862c2847c846b 0xd8626083610779 0x1c121ccc0210731 0x16434a447d81fa) (w 0x1b8e04786e28d2b 0x66238ec22108a5 0x1e40be47238306 0x1c9e10082b882fb)) (q (w 0xf02395c0ff047d 0x5d40ce473180f6 0x6140be473f811e 0x66a0bec0c70332) (w 0x19421e472b8e56 0xcfc34282aa8ef7 0xa5c37c468583da 0x3ca37cc1e103ca))))) (q (q (q (q (w 0xcdc1de47858862 0x1e9e06987948f23 0x1eae3ca80fd01a5 0x52c3b6c76d018d) (w 0xd620a6c08f029a 0x10c0cc47ad8442 0xc660b983188f5f 0x1cea3d8c2790759)) (q (w 0x6ea18ac379062a 0x36239dc157031e 0xc8400680110026 0x1ed60b484a48f67) (w 0x9fa3dbc01301a5 0x9a42d847b98532 0x11fc2b347bb89d2 0xf9e19f83e688ff))) (q (q (w 0x2f40408083009d 0xa0c1dd404f817e 0x1a9424f86a8817f 0x1bcc0138198893f) (w 0x1ed40cc47bd82e6 0x1ad2013c02701f2 0x83615b82bb041a 0x7e435687490489)) (q (w 0xeba3a4c18b0d6b 0x840cd46838d06 0x8441fb47bf8046 0x1d141d847c18426) (w 0x5cc0b4827e8f87 0x12b6256832c8f8b 0x1ab2039c0730381 0x1e123e3c6b50286)))) (q (q (q (w 0x9e4266478581b6 0x1f260498198899b 0x1d2a3e5c0ff032d 0x3ec3da47cd8c82) (w 0xffa3e7c1990336 0x1eca10cc2d70432 0x1c023e8c1a70352 0x9fe3ab827f0532)) (q (w 0x1bc23e9c1c90379 0x254276471f8e3e 0x3406a47d5811e 0x61c08787d78026) (w 0x14ba3ecc19d0332 0x16a40098011001a 0x133618884cc8b53 0xfca37ec33d0df9))) (q (q (w 0x1c742bf47db879a 0x16242c685870b02 0x4c00684348e3b 0xdca3eec5db0022) (w 0x5bc1ea43738026 0x1f7e04787aa82df 0xc8e193832307e1 0x1eaa1dfc173077d)) (q (w 0xd8c09947e18cf6 0x3a436243638062 0x1f8e02386528d8b 0x7723f2c3ab0c25) (w 0xccc06741dd84ce 0xcce389863084cf 0x53c35d47e78dd2 0x1fae1a283f28fd3))))))))) (q (q (q (q (q (q (q (q (w 0xb723f6c0a7018d 0x130414647ef82ba 0x11cc10c44c18782 0xf3420742198c8a) (w 0x62c0c3840c8fe3 0x1fd618883b28fe7 0xf641a9821707e9 0x5b41ea43d98e12)) (q (w 0x60c0c3819682db 0x1c2607a861287ab 0x13460de84d10381 0xab23fbc277077d) (w 0x144a3fcc1d303ae 0x1d641fb4513838e 0xa8615087c48eb3 0x13c23fdc62d07e9))) (q (q (w 0x443eb475f8ebe 0x12f61e684bc8faf 0xdca325c64b0375 0x182c2aa43738bca) (w 0x1ff62a7854b0ab6 0x1ffe29081c70c01 0x1f4a1a2c34507ed 0xfd2400c0110f6a)) (q (w 0x1f141fa480387ae 0x51408080d88f8b 0x201e0f68330900b 0x4400680130879) (w 0x202612384108027 0x1a360f683110d19 0xfea405c75508e1 0xf9c2c743fb8c6e)))) (q (q (q (w 0x4a1f3c5870b16 0x69c3a840138bc2 0x2036252865e8ea3 0x66c15d802b053d) (w 0x4400687b6901f 0x191c15883ba8f6f 0xf3411f4811879a 0xa415981fe9027)) (q (w 0x19e412486128053 0xace35285d08493 0x184e3d381010f29 0x1eba11ac2470469) (w 0x1b042a247a78132 0x1d603a860e8d83 0x187a307c1690e3d 0x78c364461f8602))) (q (q (w 0x1c7e0c387228d93 0x1be218ac0e90629 0x33421346f9852a 0x1c8e09e87d8884f) (w 0x1b221e9c3d30c3d 0x11c3c942118422 0x25404780d48c3f 0xa5c0f282328d93)) (q (w 0x19fa119c67d051e 0x26406180b306ea 0xe64012878286eb 0x664251880e8733) (w 0x1e0e007861e8947 0x8c23d7c3110c65 0x15fa3ecc6c70712 0xbdc287443b8876))))) (q (q (q (q (w 0x7b42e648158b02 0x165240bc2ab0e96 0xb0428048198ff2 0x12841f2481b8b7e) (w 0x5c406b424d849a 0x1e003843e87cb 0x10fe2de82c109fd 0x1eac07e80610cfd)) (q (w 0x1e9c02181710336 0x394384481d8132 0x12ae25581e881cb 0x1f22384c2fd05c5) (w 0x23c38947c982e2 0x1bcc0a886ee903f 0xc43d4831906c2 0x1874369415182e6))) (q (q (w 0x8b41c9431982e6 0x24c31e4361845e 0x1f4382409382e2 0x18743894821833a) (w 0x101c174461d82e2 0x51402686f10982 0x208e37a81bd0382 0x20960df81cb1001)) (q (w 0x2002411c1731045 0x208a400c825024e 0x5c406a4823801e 0x1102412c1bf037a) (w 0x10f2413c0af0156 0x194a414c0af0156 0x702415c0ad0dd2 0x1892416c0d701aa)))) (q (q (q (w 0x5d4144482f80c2 0x2ac057844c8513 0x20ce0f685b09063 0xa440f082950e4d) (w 0x1fd613c87f48e4f 0x1d2c15588330bdd 0x1c9e393829e9067 0x2094026800f0f25)) (q (w 0x1d74412483586ba 0x3c11787928ebb 0x20de0228624845f 0x1c5a25dc0d70975) (w 0x6143b8471780fa 0xa8c058882a8ee3 0x1cc603c87309057 0x20de41a883706b9))) (q (q (w 0x73639c81cd081d 0x2c3c382910d7d 0xe6600583988d7f 0xf023c3c12b0381) (w 0x5120bac175050e 0x132411548398712 0x3c05b87929077 0xce019821a8f27)) (q (w 0x1f8a171c22905c5 0xa7c06382e9050a 0x9d2142c0991056 0x6941f442118422) (w 0xfa60588454853f 0x1932171c2e30dcd 0x115633f8173015e 0x1a92116c22d0f25)))))) (q (q (q (q (q (w 0x57424f464d838e 0x15f43f7858a8dcf 0x1fbc2b947e389b6 0x1642415c56509b2) (w 0x143c2c4858b0c9a 0xf343c787f0907b 0x1b9e0e386e68f1f 0x17ec2da827d0bad)) (q (w 0xb5c15985ce907f 0xace3228473107e 0x12aa41fc34d0e41 0xfec13e44ab8cea) (w 0xc8c36743fb86d6 0x1a9431b827c8ceb 0x1b3e11084708c6f 0x58a37fc09b0dfd))) (q (q (w 0x1e2c0a283bd0322 0xc8c3238639068e 0x1fca0b1c3cd07e2 0x2640bc81ab06b6) (w 0x12ac0a2435b8f16 0xef60f081df0776 0x18ec255c2c70c71 0x21061c285468c77)) (q (w 0x151437881730985 0x21041c08145070a 0x210e1c281028987 0x1a7c26182970a81) (w 0xc3c36744c3860e 0x131413b848f0d62 0x162c0e3883d0846 0x15f42c485910a1e)))) (q (q (q (w 0x1a7c1c781028a83 0x15e42118572907b 0xbb43b286c10ae2 0x1ac413b839302a2) (w 0x1504182883d028a 0x16d2182c2ed0986 0xcd438544c38a26 0xa5c22b82c3056a)) (q (w 0x151a14bc69f060a 0xe2c08142b58716 0xa5e14b82c38d3e 0x1a7c08181510ad1) (w 0x210a081c2970b02 0x9a437341518d3e 0xc162c584db052f 0x15f42c485910a1e))) (q (q (w 0x26422a8652866b 0xfec3ff83fe88ab 0xb2c36085710af2 0xae431a8201098a) (w 0x134405380c105ae 0xb2433a83c3066a 0xf441c9861704ee 0x185c1648675076e)) (q (w 0x174414b84e08183 0x169c2eb85170b9e 0x1a7c176883d0182 0x30616181510206) (w 0xa6a081c6230a11 0x54615b82b904ee 0x26e080809b0da5 0x188a100c6810d49))))) (q (q (q (q (w 0x65a14dc3c10e02 0xade0b987d101f6 0xb0e0e0812b01a9 0x191c36e835b07e1) (w 0xd6e1c28544866b 0x1b421dbc38f0a89 0x1c0414d83b9015e 0x129a14dc20d0776)) (q (w 0xcfc14d882b04ee 0xc1c2bb856d0ae6 0x15a42a2856f0442 0xd6c1db81450ae2) (w 0x30417683030aca 0xe2c2a2429b8ac2 0xb240b1429b8536 0xd6e3d9880c82c7))) (q (q (w 0x58e06081630535 0xf3416483350c71 0xa6c0b181790642 0xcfc3f141638182) (w 0x162c2a3838f0b0e 0xb5423b841f1082 0x163c11083bd04ee 0x151a0bcc57d0b12)) (q (w 0x29c417429b871e 0x12e431a827d0a8e 0x5e41e1829b07ce 0x16242c784f3034a) (w 0x1bfc3a0852b0afa 0xbb431d86391082 0x16040b180c10b0a 0x188437f876282f3)))) (q (q (q (w 0xee431c84ab0e7a 0x5d60ba86f1064e 0xcd6110840905a9 0x12ac04d874108a9) (w 0x3040ba8321028a 0x18820bcc17902c6 0x5e2024c73d0092 0x1bfc22a4179856a)) (q (w 0xc8431c84ab0e82 0x58c0bc80c102ea 0x5e60e5873682eb 0xf3431d86110c71) (w 0x3040ba81630b0a 0x72c15b87b2856b 0x26c06c80490392 0xf341df82870f32))) (q (q (w 0x191c15881988137 0x26c0a281790fa2 0xf343cc8173077e 0x3040b18175056a) (w 0x30613b82ac8137 0x26404a82050065 0x58e3fd830c8067 0x6aa010c0210731)) (q (w 0x14fc1fa41758316 0x7fc19d41ab834e 0x55a0ffc3490e5a 0xad609580b70f02) (w 0x13a215bc78b06a5 0x2bc3b3433b82ba 0xee63de83748733 0x1342039c17100e5))))))) (q (q (q (q (q (q (w 0x1dc33e43bd85fa 0x9bc16d40b5816a 0xbdc24f43d18766 0x3f40b880d287cf) (w 0x1c0a1fdc19b0332 0x1dfc0ab44098c32 0xb46168871888af 0x127e39e8823039d)) (q (w 0x129e233847305a9 0x73c17e883b05c5 0x131622c82548957 0x144e0a2860f093d) (w 0xecc1d6817f04cd 0x5c430f80d684cf 0x2cc41a813d0382 0x15060d9819c8a7f))) (q (q (w 0xbf436d84c90d21 0x15b6110806a8acb 0x8d613183890469 0x15141dcc3b90335) (w 0x25c05580430722 0x4e40bf84268b6b 0x25c05583b88c1f 0x1c0c24281348773)) (q (w 0x38c082461184d2 0x191a082c77d0efe 0xb6a17fc81105fe 0x91c118461784f2) (w 0xe441c181608463 0x91e1eb83f082c3 0x61c36f813d0fad 0x72c0df43d787ea)))) (q (q (q (w 0x9ee13d82da8c47 0x4ce099804d0f25 0xd9a31ac0b30a11 0xd6409c801b00e2) (w 0x1144198803b0c66 0x17b416f831103da 0x1a6430c845f0b3e 0x119c23982db08d6)) (q (w 0x6e11082790552 0x114c29680590fd9 0xec413782d68077 0x4c2038c165014e) (w 0x2bc40041318266 0xaa613c82ac8267 0xb7e00580950e09 0xfda10cc2f70431))) (q (q (w 0xfda229c19b0e6a 0xd120bac3f102ea 0x9c21a2c7eb0eae 0x1fcc3cd868706e2) (w 0x15dc34b856e84e3 0x18e4183821a86e3 0x68c027463b8612 0x68e17b81c703a2)) (q (w 0x194e07e88290eb9 0x194c0e481cb0025 0x61c0cc465381ea 0x3d42f087b50026) (w 0x1a0607e88288bc3 0x7b417b82790ad9 0x16429f85af0ba2 0x2074063865d0b82))))) (q (q (q (q (w 0x1b542fe838b0bea 0x178409e85210d02 0x180407f85ed01fa 0x3f43ae40ff8ca6) (w 0x3fe07e882901fe 0x55c290c7130ef5 0x3fc0098141027a 0x1e8a29fc1870cb2)) (q (w 0x148632c80ff0a42 0x148201dc2210075 0x66c07f853f0a82 0xc441e8452181fe) (w 0x17b405385f50442 0xe3c063838b0b5e 0x5c421e80650722 0x174413c865902ca))) (q (q (w 0x20742e0852106ba 0x67407f86d30bfa 0x1e7c21e43d181fe 0x67432c8171036e) (w 0x1e1a07fc0ff07a2 0x23c04a843d1052 0x3fc0c883d181fe 0x1e4c11484aa887b)) (q (w 0x6c0a085d10a43 0x170403082c102ae 0x17d404c87950a06 0xe441c7838b0b5e) (w 0x1cc2ff843d0112 0x17f407f819502d2 0x1eaa00dc3d102e6 0x3fc039801b0bce)))) (q (q (q (w 0x4ac364401b887a 0x3fa00dc01b01fe 0xf42281c43d0fbe 0x17421e8c0ff032a) (w 0x1324316863305c6 0x45c1fb83f3057a 0xc440df81410026 0x5940b485f50722)) (q (w 0xf440cb838b02ae 0x1b541c785fd0bda 0x26441480610b82 0x6c21e80ff0112) (w 0x140c095800f0012 0x1d3413c84a68027 0x7641aa859c8037 0x13141ce43d183aa))) (q (q (w 0x5ec0258794887b 0x4bc2f3404b837e 0x78410b87c4894f 0x5a40b9875906a6) (w 0x85e0c88385071e 0x16b42d587f50b49 0xfd2262c5a70b62 0xa563dc828f052a)) (q (w 0xdea154c1ed0551 0x18e412d837b8396 0x1e841a48347001a 0xdee181837a84b7) (w 0x173a281c09507c9 0x153a29fc5d30d12 0x15342ab85550f5e 0x7a417285418ab6)))))) (q (q (q (q (q (w 0x2240b282cd057a 0xd2c0b88295015e 0x140c1bf8099070a 0x5a41a286790eb2) (w 0xc32172c1730322 0xb941fa82a10746 0x6440b481730eb2 0xdfc34885408543)) (q (w 0x1b5c1c180290f42 0xaf404c8089037e 0xe0441a85408053 0x132401481b3025e) (w 0xd3441f83f3057a 0x2bc150813301c6 0x59433c83850132 0x644044817102e6))) (q (q (w 0xa62818009032a 0x1502025c04d0095 0x5940b980890722 0x58c02542a18132) (w 0x9b43cb806304c6 0xaf42a9872f07ee 0x6440b481730542 0x140c1c880990012)) (q (w 0x1fba025c38d032a 0x13943a580638d4e 0x58e2f785cd0b56 0x1fbc195831109cd) (w 0x7b4235841f0c32 0x1ebc2d642a1902e 0x20ca150c2a10b4e 0x16c42e984e900c6)))) (q (q (q (w 0x1fba031c1630542 0x169426f83110d06 0x18c2e185bf0b7a 0x6841b6842685cb) (w 0x1a640e8839d0f5a 0x12d42588421083e 0x137c1888269075e 0x16fc2de85a50b6e)) (q (w 0x14fa0d0c4f90b86 0x169a1a2c3b104f2 0x12cc2368833102e 0x190c1ed434d868a) (w 0x16c42e987bb1066 0x1d2a1a6c34d0bee 0x17bc2e6866d0f86 0xb9418e81a1069a))) (q (q (w 0x564009875d0386 0xd4083811d0726 0xb3c1e181330f42 0xfcc3ac8453057a) (w 0x2bc01c800907ee 0x12bc3a340358cf2 0x1fbc15e849d07ea 0x16ac272866d02c6)) (q (w 0x85a083c5ed0bde 0x4ac0ab81170266 0x64433c8503032a 0x135c3f7854a822f) (w 0x314258841f022e 0xd419e83c3068a 0x140c01480990096 0x5a40448191032a))))) (q (q (q (q (w 0x18a0b1c17302ca 0x41c0b183f5057a 0x65404c8035067a 0xa4025850302d2) (w 0x5940b980890322 0x18c009855880c7 0x11641ed40638052 0x17f427487bb0fde)) (q (w 0x18c2fb85b10ba6 0x12c01a833d020e 0x65428180290132 0x5cc0b480890322) (w 0x9a41f3406382ca 0x155c2a7855f0a16 0x15642a5860709ae 0x129409381bf0386))) (q (q (w 0x18c0ff838f0266 0x19e405780ef0012 0x140c01480990096 0x5cc0b48191032a) (w 0x16408b854c80c7 0x9a424e866104aa 0x16dc26f82210fde 0x18c2df85c10b4a)) (q (w 0x5940258035067a 0x644044816902e6 0x140c04c8029032a 0xe7c37e83b0806b) (w 0x11ac233841f0d16 0xe1c2aa81ed055a 0x9e430384d704d2 0x15342a783890a96)))) (q (q (q (w 0xd41c585590ab6 0x644044817302ca 0x1a4201ac0990052 0x1d6414a83470d5e) (w 0x19e41b081ff0266 0x6540c8816902e2 0x8bc07780290012 0x2641168793015e)) (q (w 0x12e281803502e6 0x12c15a81410955 0x187c3c9822d0452 0x2bc01a822f106a) (w 0x5a40b881730132 0xa601485030012 0x200a01ac1270291 0x9a412b404b859a))) (q (q (w 0x43c34387d680c7 0x6d424083a081df 0x41e2a381c90396 0x104404381f10469) (w 0x6ec325813f06f6 0x154c397826d0a8e 0xfbc35b819a822f 0x874207830d048a)) (q (w 0x11e416b82db05da 0x5940b483b30966 0xe242ab8311022e 0x16d42a68279020e) (w 0x153c267837d0ce6 0x29c05980af0156 0x154c397826d0ab6 0x41e2a3838d0aaa)))))))) (q (q (q (q (q (q (q (w 0xe2408bc2c10a81 0xa42a685650aba 0xdf406386250112 0x13bc0de816502e2) (w 0x58e0838547071a 0xe242ae822d022d 0x22401484cf0a9a 0x5c41be80c70c4a)) (q (w 0x45e1c6854702ca 0x1c8423584090ab9 0xc4413c8559055a 0xe0c0f587970406) (w 0x8b413185570a9e 0x254267804d0712 0x156c2a380c70112 0x6862a6838d0aaa))) (q (q (w 0x7040d083890d41 0x72c1d081170f4e 0x9b408381630392 0x154c2a5872f09de) (w 0x127c28441078a8e 0x5cc3e98389071a 0x1e9c39e86d5027a 0x41c2a5854702e6)) (q (w 0x58e0808838822f 0x130426786730da6 0x45c05980af0156 0x151c08381730f4e) (w 0x58c26041078a96 0x45e0b986d30f4e 0xc44196810b04cd 0x14c0e883890aae)))) (q (q (q (w 0x69c1d0866f026e 0x3c427786cd0aba 0x6640ce819f021e 0xbdc2a885450a4a) (w 0x14e13c850b0abe 0xecc18883890aad 0x112c0d7805302ca 0x11d421084190c32)) (q (w 0x9e416b847b08ee 0x157c17b86bf0a9a 0x142c08b85550ab6 0x153c05784cf0ce6) (w 0x151405380b30156 0x65a029c38d0a8e 0xe0c1c6819f047e 0xf0c2ae802f0052))) (q (q (w 0xffc3498401047a 0x105c239864505aa 0x14943a5846f08ce 0x2242a885490a8e) (w 0xf5a085c2f704f2 0x6f40e084d1031a 0xaf4160855d0052 0x135c285866f0216)) (q (w 0x151c1d5822d0a9e 0x1534277855f0aa6 0x151426780390132 0x4f41c685128073) (w 0x156c36a873d0dea 0x151c04c84cf0072 0x1c7c26840398a8a 0x19c1be882502e2))))) (q (q (q (q (w 0x151c01c86f7018e 0x152c08380530a8a 0x14e1c880398a8a 0x1940aa87130a5d) (w 0xb5c1cd84c280cf 0x108423c814303a2 0x12d425981590b52 0x9e4262873b0f46)) (q (w 0x5940db8169036a 0x3f4369819d0b62 0x2cc05585a70a5e 0x67c03380c7014e) (w 0x16941c5838f07f6 0x1b0401c857d103a 0x15f401c865900a6 0x1484150410780a6))) (q (q (w 0xa42d982c1067e 0x16bc1ea814102ca 0x55c1c2875d0382 0x22440e85a50716) (w 0x2bc36a85b109ee 0x15f4095838f0b56 0x254047852f0ca2 0x14c01c86c1020e)) (q (w 0x14bc057812b0f02 0x15f40838095011e 0x14e01c86c100a6 0x40a083c0290335) (w 0x4f403a41038156 0x1ecc324410b80e6 0x1b5409e80ef022f 0x58e0c3810f02e6)))) (q (q (q (w 0x1d6310807501a9 0x1dc08583630dc1 0x1cf2039c00f00e6 0x5cc0cc819d02c6) (w 0xc419b83188217 0x1cc0ce810b0e62 0x1e72039c1730016 0xa040e0416381d2)) (q (w 0xba424d804d0456 0x68605b82fd05ce 0x31a083c107032d 0x7fe03281f1812a) (w 0x6a408342038166 0x1f5a07cc0f9042f 0xf341dd4117822e 0x8b60f283d28453))) (q (q (w 0x151a11ac6fb0a8d 0x2c049423d86be 0x95617d83e88127 0x14a03ac04900e9) (w 0x2c30e406b80d6 0x99e33582e284c7 0x91a117c0b3045d 0x3c05a4247859a)) (q (w 0x2d61918706801f 0x9c2136c68500a5 0x186c029427181d2 0xa5605788368503) (w 0xf62033c39100cd 0x2dc3c142a1834e 0xb360558374856b 0x512033c06100cd)))))) (q (q (q (q (q (w 0x3dc0ab42cf8692 0x7243d942e380ca 0x2dc3c341c98396 0xbd4178842a816f) (w 0x179404d840a85cb 0x1b0a17dc327064a 0x1dc4252431d81d6 0x13cc0d2858e865b)) (q (w 0xa1c0bb83c0866f 0x1c940a384a48693 0x1c921a6c65f0fe2 0x9621afc7f1028e) (w 0x16421b0c7ad0eaa 0x19c21b6c50f038e 0xfda12bc257090a 0x102423543758d86))) (q (q (w 0xc663de831886fb 0x84e10983a706a5 0xc0c18080eb0769 0xb7427243538eea) (w 0x11dc20f85ed02b2 0x14c11084cd05aa 0xd4c31c834b067a 0x9e4075877505da)) (q (w 0x2bc3d585568697 0x10343bb81bf07da 0x16221c1c5710b12 0xe0a1c4c0a7037e) (w 0x5040a1813b0696 0x120c345853e8697 0x6ec19583c302ca 0x14c2c081ed081a)))) (q (q (q (w 0xd2c2e785cd0622 0xd4c19e82fd0276 0x5040a1807f0eea 0x9f407881888697) (w 0x5ec1f680a7020e 0x16340f6840d037e 0x17bc03f833d00a6 0x3a41a585d30bee)) (q (w 0x50c03f83530276 0x1dd417682fd0282 0x62622385c282f7 0x41c0b280f10959) (w 0xc441e183ed0376 0x16f42df8567081a 0x624223833d0afe 0xd4c31c820f02f6))) (q (q (w 0x1fc180813b01d6 0x1dd417e81410286 0x1f64253854682f7 0xc0c09d817b0716) (w 0xbf40a0814300fe 0x1b1c2fb417b8eea 0x3fa0c4c21d0442 0x8f412983850f76)) (q (w 0x64416c847708be 0x15d40df81bb014e 0x7b40c4825107ee 0xc5c2f7858d00a6) (w 0xbf42e982ed0276 0x5ec0a0814300fe 0x4cc06f41898eea 0x6ec0c787a103ee))))) (q (q (q (q (w 0x3ac07185750eee 0x5040a1807f0276 0x18e40c483f70b1a 0x1fc0bd877501d6) (w 0x1e120c4c1410286 0x1fbc19881c50212 0x108420f861903a2 0x7b418884b50962)) (q (w 0x57c07f85cd068a 0x1b1c2a785cf071e 0x58427085a70462 0x6440998655002e) (w 0x16040df81bb02ca 0x38c0ac85330b92 0xbf409d813701d6 0x1fc3ba83f10786))) (q (q (w 0xfdc0cf81410286 0xc442c440ff82f6 0x5861c5815f8b0e 0x5940dd8547071e) (w 0xe220e2c3b1075a 0xb5410e82210d8e 0x6bc0e2420f85ae 0x1fc029820f08ea)) (q (w 0x4ec07f8279038b 0x1dd41f883c305da 0x3fe0bd81410286 0x6fc0dd827900e1) (w 0x4ec07f850f0a2e 0xfc41e182fd05da 0x1c60a0877502f6 0x50c03f813b02c5)))) (q (q (q (w 0x62403885610282 0x50c03f83010516 0x1c63ba82fd0282 0xc4413e826f075d) (w 0xe3c1c585bd0b7e 0x29c0b280530a9a 0x16dc2e181bf0376 0xbb409d80710afe)) (q (w 0xfc41e182fd00fe 0x1dd40a1814102f6 0x1c9c0a6825c80e3 0x7d40ba8033041a) (w 0x18e410581f303de 0x1fc0bd8071088e 0x5040a180eb01c6 0x1dd417e83030602))) (q (q (w 0x7b418887028067 0x3fe28d863880e3 0x8aa09dc3cd0dbd 0x5360ef81e1048a) (w 0xb20bac2690a71 0x82c10a80df031e 0xc3406182750f82 0x4cc02982510d86)) (q (w 0xde41bd80eb01c6 0x6ec01481bf0eee 0x30e0e58411027e 0xdec04383910a4d) (w 0x10441bc870d029a 0xe9418682450396 0x30e07487390186 0x1f620a6c25100a5))))))) (q (q (q (q (q (q (w 0xdec1bb8129094e 0x5ee06182fd0396 0x10436180330069 0xd60e5837b01d6) (w 0xcc0a583ef020d 0x6fc01a80570292 0x1ab420683930246 0x5ec0e5837b01d2)) (q (w 0x88421e4035829a 0x574134844f0a6a 0x164033801500ca 0xe4c009872b0e76) (w 0x563bb81bb0052 0x541c986c50f55 0x50c09f81330eee 0x38c01a83690806))) (q (q (w 0x30c17e81cb01d6 0x19a200ac14d02f6 0x7410d40358d7a 0x6dc0f58673033a) (w 0x31c12983090156 0xcd423b805908be 0x714110826905aa 0x133c2ac855709ae)) (q (w 0x72c07182790266 0x5ec029838f05da 0xdec36184030786 0x3ac31c8015068e) (w 0x30c18080e9048a 0x7600a838f0a9a 0x63c0fb825b0d89 0x1ddc099861301ae)))) (q (q (q (w 0x3a400e862f0376 0x5ec00a81cb01c6 0x156c06180eb0c72 0xbf42a78015071e) (w 0x760618015071e 0x5400e80350c71 0x30c17e837b01d6 0x18e41398260802b)) (q (w 0xde418e80330602 0x3ac0618015062a 0x1ef200ac1cb06f6 0x4fc06a807f0d8a) (w 0x54310804900e6 0x9041aa40158396 0x61c1ad401d8472 0x1fc4323813b0646))) (q (q (w 0x1060968570806b 0xd202bc48d0685 0x5740e8403586be 0xf0c0fc84e50386) (w 0x12fc22481a50d96 0x5c41134067872a 0x15bc2aa80ab018e 0x155432c84350b0e)) (q (w 0xe142f640738b0e 0xb6c23c84ff00ce 0x1b4c33680c7014e 0x88440e85bd01fa) (w 0x17ac02982030b9a 0x155403980650716 0x19e2b78587002a 0x41c0d487b50339))))) (q (q (q (q (w 0x176c00a80670be2 0x155403980fd0b0e 0x56c02740678ade 0x13e17b81c70346) (w 0x106402780670be5 0x88416d847b0842 0x173433685eb014e 0x80c369838b018e)) (q (w 0x1cc00b80fd00ca 0x166c2ec84e50a3a 0x20742de80530a6e 0x15bc2c3855509fe) (w 0xd541cb832a809f 0x178c3d885b880cf 0x1ce18f831b0b92 0x5fc037c06f000d))) (q (q (w 0x30e3e6844280ff 0x42a06bc00b08f9 0x1b84260807b00ee 0x1241b6407b82e6) (w 0xce415d412d8386 0x254220413b850e 0xa7c2ae413f811e 0x13420a1c50b09de)) (q (w 0x133c03a80af07aa 0x151c0b986d3012a 0x6343fb86ec8293 0x2bc36a84d1023e) (w 0x14c11081730092 0x52c08186728297 0xc4c2ab81490202 0x142c2a3855b05ee)))) (q (q (q (w 0xedc1fc830f071e 0x5cc3d3807a8207 0xe3c0a4c5470ab6 0x40e16983b70206) (w 0xe042ab84230ab1 0x14c2a68279070e 0xe3c28582f70cde 0x50a0a5c3f90206)) (q (w 0x8840a882bd0592 0x50e28582f700a6 0x1640a183870aad 0x2640cd81010cfe) (w 0xe3c2a3814b0086 0x702081c3b70206 0x1a543a741438fd2 0xe14009406b80d6))) (q (q (w 0x14c0e382f70846 0x1aac367841a8297 0x116c22e848b0922 0xafc16082590856) (w 0xc44063803b00b2 0x9e403582ef05e6 0x536029822103da 0x5460ce80fd0d1d)) (q (w 0x52a0adc1ed07c1 0x1ec227843704f2 0xb4c31386e90716 0x52e04a808f103a) (w 0x1d740e0819508ad 0x254030812b015e 0x5ec0a5813e82f7 0x11e416a413f87f2)))))) (q (q (q (w 0x1fd413c82210966 0x10d43188437089e 0x1c8a0a5c16502e2 0x70426881bd01da) (w 0x14c085838b0296 0x52c0a8417b903a 0x5ec34786d30716 0xfe440e810300a6)) (q (w 0xaca0a5c2f7027e 0x16fc2fb844504f2 0x4c0cf863703a2 0x55c0ac83850336) (w 0xb4c0538151036e 0xbdc40e805304a2 0xe2c07e86d3038e 0xfe409f814b00ca))) (w 0x4fc0a58065018e 0x297 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,19949194714727321077628934),(6,1026919682631073927),(7,8634062628076712550547),(8,1026919682631073931),(9,1080966727188471920),(10,139100771770541),(13,34760011924706101771714630),(14,1630361895557537869),(16,1089990971020664967),(19,68915671629080378624761991),(20,1121499123834839191),(23,3122240455364105195389349438561857214248787978),(24,1859759),(25,1139547609419358381),(26,1139547611231650008),(28,1425486),(29,371416772350995155627658633295),(32,1053968768856645731),(33,1761465),(36,1094478076094898315),(37,139104932765880),(39,15436267622),(41,78),(43,15053083657681976754216),(49,12322933991431280402446),(51,7343118675746135497015423893323846),(53,46547038665948186133741638),(55,19949194714727321413173254),(56,886401642377635721902182555727),(57,1666464917665529957),(58,8965964399369407094918),(61,8966135553199758074039),(63,35363515423647907258122246),(67,13691846830),(73,8486470650642897944723),(77,1094496220117393614),(78,117659959222411),(90,9298280542513307295960),(91,986391134678147211),(92,968389380350853254),(95,1099011914909573335),(96,1540347076876484630),(97,11843327659312365101078),(100,80273610948643),(103,168228769128466),(105,91819019944070),(106,94018043199622),(107,8929061901823173116039),(108,124804368777350),(109,14499591230488700059682),(110,92918531571846),(111,95117554827398),(112,99515601338502),(114,8929061902373466005673),(119,68915671633577930871070874),(121,161630893957126),(124,1121499123834757255),(127,139103053611036),(129,15503171675),(130,623978908260229533159916683398),(131,1121499123901980838),(133,1094477526070411414),(139,8965928365623847772328),(144,163830185680906),(150,1135040709042200637),(152,73148646149317538956542123),(153,9335079424828693086347),(154,12322906976431257542726),(157,8966158069546546806931),(159,6899906538516582998107),(161,56523849896095908864639110),(162,15705358563),(164,1017933374835507314),(165,56524034363520701094912029),(166,209638863583805019674116299397493630189593),(168,6899906540167461298326),(173,284757342270103324890753482774),(175,1053968769125081187),(176,1035930180621590627),(177,9335142475223409205418),(179,2028466290842674116885172300431366),(182,1139544311555612853),(183,1139544311555645621),(186,1657386792527716369),(188,9335147005211651268781),(190,74055635513298410416554126),(208,76473708756678423365509259),(213,1121515066753458342),(214,16644513974),(215,3449203),(220,950362337122140307),(228,1139535512979595432),(230,1139544860908798132),(238,992862067351006255389415669826),(243,9335174029561080512725),(248,100615649869959),(252,9335151511563211866284),(253,12215009423),(255,100617059254407),(256,13392899209596144156732),(257,986391135013691527),(264,76171514204273410609627340),(265,1049465171041722536),(267,1121499123834757286),(268,1032515441575152628214060523546),(276,1139547611231699154),(278,1139544312495554773),(279,8929282597998741119115),(281,599233709255209296722970951818),(282,1139514621990125736),(285,1504253408134668358),(287,9187577558973266985127),(289,126941195970631135958482956),(291,139104932921557),(292,5111783787408652625982233968566452),(293,3039567),(294,36574286196933771584536624),(298,14698520715),(299,299615645461855750389538013198),(303,76473708765686172980248776),(305,8486344547653704138899),(307,1053963273782313099),(309,133603012305043),(310,36574175471422336863240214),(312,9335137971623983227054),(313,132506453704913),(317,12765664862996902658067),(319,9298262528113656627335),(320,284758551601751306392154980378),(322,69521352181640139468365958),(324,1094498968963309715),(330,73148092607368896418242694),(331,37783101309053563033591825),(333,1892538),(334,35063091988392191936053318),(336,76473745650164369345388712),(340,103367400792108542871592982),(344,119861331779735),(346,8929210537654111821963),(347,8855486620552029077654),(353,6899884020518647644294),(354,12322888959833724805134),(357,968374537145409671),(358,8929192508411927126171),(359,1121524965713928361),(360,9150652531333597339848),(366,13577312602188029493265),(367,1089973376687325319),(368,102266662387880),(369,792729753094529159),(370,122407429003680743806222365),(373,120410617757883),(380,238048294404144),(381,9335083945472898482290),(383,626472924476817994562208727191),(386,72542411928681953903632413),(395,16242229475),(396,73450729886136926427529366),(406,9335079442970366541992),(407,118209245298823),(409,529894860848465752559216279638),(411,16644522041),(413,133048558297137),(420,1094498968694907027),(422,626472924476817994562544238760),(424,9150666052579047956630),(430,120409141239978),(432,264948790447315183715521740814),(433,124806113878154),(434,1080994218401956012),(435,2435168399753973153798),(438,16912957501),(440,113648177664763679797346360),(441,1089970077414260850),(442,1121523865866567864),(445,139101979762861),(446,12655011432248984223814),(460,129205167079563),(464,98967724851368),(475,1892534),(476,7932942225992777425031),(478,8154447271714434203802),(479,1099011913835569335),(482,120960977551547),(485,921139219441970303187357958226),(487,1121529913046376658),(488,199027308986435),(493,100949254004974105169363023),(494,120409074057386),(495,14499438098204019736582),(498,842273747645841542),(509,6899911046515867697290),(510,37783212016548399215509552),(521,14499591248083033849922),(522,3547409),(523,3547417),(524,3547421),(526,2744641),(528,3547457),(530,3318031),(532,3219763),(534,3350823),(535,80273610948675),(538,1035908187906162790),(539,1089951383434608754),(541,136353804664921),(543,1035945570160394329),(549,3449209),(550,1116972981198831736),(551,1053922586415644778),(552,284758853980834210783664201807),(554,8966085996559346057350),(556,3023183),(559,3481935),(560,3514703),(562,1053937976423866443),(564,3449175),(566,3514711),(568,13356005721448725102666),(569,3416411),(575,136353804632153),(579,891813343278465159),(583,3383659),(586,2974043),(592,3088753),(593,4908912641489139218137072927146134),(595,129205234262155),(605,626468388938715869480406302854),(606,76473745663672971553325268),(611,134704335896755),(615,100616992120970),(616,1135009922515615898),(618,1089975025887764626),(625,37783212016547849459695664),(630,80273610948632),(660,100065357152390),(661,102264380407942),(662,284757342233196325944452268058),(663,927821796849270862),(664,963869287847886934),(670,8929066404873044705419),(673,8929215044004330766538),(733,16980418748),(772,196819561537603),(773,103367400792108542938767439),(774,3383655),(775,35365102064323975211974666),(776,2454451368833296762613055762251793),(777,1040432681274458250),(778,36573843430029008950460454),(779,12765664862997775466522),(780,3481959),(784,1094478076094898346),(785,1139513521673158810),(786,118209782169742),(787,124806851911818),(788,3023207),(789,34156139369264188121284678),(791,139104596893867),(792,963850593868234838),(794,8634062617630748295306),(797,9335097461769741320328),(798,8486326530506415587462),(799,16980418780),(800,3383639),(802,3416445),(805,8633923006042299809964),(806,14020088508102268911645),(807,120409073827982),(810,102814740168794),(811,96217603424395),(812,102816082477195),(813,102816552280198),(815,1139547611231699122),(816,3383631),(817,2842967),(818,34760011924706101771681818),(819,968374534997622918),(823,16912859197),(824,13208413754460270542886),(825,95667310641286),(826,9187577558973267247304),(827,1035923583082487942),(829,102816686727315),(830,8634062630277010899082),(835,102816753819802),(837,3416435),(838,284758551601733291994249576486),(840,120960977617083),(843,13872496541113814548536),(844,3481963),(845,76473708765686722736128212),(846,12483682416),(849,16107552817),(852,13577366650333239574576),(853,3449191),(857,118211594215559),(858,626472622208523650349258932396),(860,120410617782426),(861,842264949606695046),(862,125358889951436),(865,136904500256972),(866,16644513965),(867,1090000867967975594),(868,100616790794378),(870,113643639274792352479641625),(872,6936818041062713122950),(873,1094477526070509718),(874,1094477526070542490),(875,134705007009964),(876,599233709292125307270466224332),(879,136905573990569),(881,101167352160403),(882,136903627784342),(883,37783101309053563100700689),(884,100615448510550),(885,120409141239986),(887,134702725243050),(888,1099011914909311159),(889,1094477526137757862),(890,8966176068551893532811),(892,131955691249870),(896,118761685926023),(897,13208413754460270772294),(898,8929061901822569136274),(900,139102919475402),(903,136903963369680),(904,16308920494),(905,842273746773524627),(906,73450729886136926427529384),(907,116010826260627),(908,15906570445),(909,1121529913046130869),(910,4908922549543368172693783256358926),(914,1139547611231781084),(915,599232500292500697545736077446),(916,14429831319),(919,1745070),(921,14765719633),(926,1094478076094898330),(927,133602945056915),(929,1089990971155439762),(930,3039575),(932,5132063722038993922395282962063532),(936,1139547609419407541),(937,264950301641537240492568870991),(941,972895730300936330),(942,6936818045462168944774),(943,16644489273),(944,184172224643120),(948,102816485294234),(949,100067639132328),(950,824250001341440142),(951,981904030141407378),(953,36574175471422335722242073),(956,13423288457),(958,138551150141612),(959,138551150141617),(960,6899906535768877908119),(963,842270998598467723),(964,1058470170803388525),(966,32342566145363964701524006),(967,9335174031209676865718),(968,1099011915244781735),(970,101167352037514),(976,1089998668676251814),(977,833262149740863630),(978,977399329055998120),(979,14429905074),(980,134156727500975),(981,828762948495360138),(982,13355924648408021327914),(985,124806650757288),(986,8412557571359201657000),(987,1026919682631073959),(989,1089984367172657233),(990,1094477526137757831),(991,101167351849095),(995,626472622208523650349258932401),(996,968376736571383955),(997,1040432681274720431),(999,69823878640316744065187990),(1000,1121521114201645228),(1001,1139513522210095258),(1002,100615448510488),(1003,1026919682631098536),(1004,73148720008353628869181578),(1005,1139547611231748280),(1006,1035926881885814886),(1008,842274297670393994),(1010,6863017558368784269427),(1011,64684431255916228755112022),(1015,1657386792259280913),(1018,111829881547431942942285874),(1020,188022327369750),(1022,846824135369770964982606528599),(1024,76472970648196653763477643),(1026,8634098644228005576842),(1027,13208332681419566997542),(1028,1139540461855793340),(1029,12359881541468409315402),(1031,69521167673662056447795350),(1033,76473745663680668939780263),(1034,119859250700381),(1035,846820508149126327687409426454),(1036,188030850195478),(1037,1053959968669909081),(1038,118210050842799),(1039,102816619479187),(1040,8929174493463661822102),(1043,102814740168732),(1045,1657456618093592680),(1046,842257802512646278),(1047,968374536943911051),(1048,1116995522328051832),(1056,1974458)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872345,get4 s1872345 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872345 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x144428c814d09d5 0x42c291838b0a3e 0x5ee28e881d0a2a 0xecc01e83c900dd) (w 0x9643d682ad075a 0x117c34c8469035e 0xc4416d847708ea 0x148c28f82790442)) (q (w 0x5c07e86d30716 0x7b40bd80a7104e 0x147428385110a2a 0x207409f86590296) (w 0x15ca037c10300a6 0xa5c26c413f870a 0xe2c2b8813f00a6 0x1be037850d05ee))) (q (q (w 0x143c02983850609 0x4fe03782d3102a 0x1bc09f838b0b11 0x2f404f82ac80df) (w 0x11ec23a841908d2 0x27e13c866505ae 0x9dc13c880f0a99 0x155a05ec05304a2)) (q (w 0x15340e7868d094e 0x19dc339872701c6 0x1efc0b2816901e2 0x2f40cc819b04c6) (w 0x14c12882d3018e 0xeac2a385550a8a 0x4bc3c48400817b 0x88423385570c8a)))) (q (q (q (w 0x9e403582ad043a 0x1ca4267854d03da 0x15542a280530112 0xbdc1fc866f0a8e) (w 0xeac18b806f0a16 0x1d84031413f8206 0x135c1bf85590d46 0x15340f6814d0aae)) (q (w 0x2f402c819f0086 0x1554029813f018e 0x19bc2a485510206 0x2f603784ef07f2) (w 0x42c0a2812f0d91 0x15142ad81490daa 0xb4c05e813f8a8e 0x201a05ec06f0206))) (q (q (w 0x864078854d0906 0x1c44369830f0f4e 0x14c169855b0292 0x19bc28581030aaa) (w 0x2f405784cf014e 0x1bc2a283f90a8e 0x14c0f6809e8293 0x153402183b88297)) (q (w 0x2bc33981490296 0x13bc05e80a70156 0xfe4285866f05ee 0x151c08185550a8a) (w 0x84312406f80de 0x153404c80930e4e 0x151c2a2805304a2 0xb72010c13f0756))))) (q (q (q (q (w 0x1eb429d409388b2 0x1d7205ec0cd01a2 0x118c21081d10386 0x17bc2e1819f058a) (w 0x15d41c7881d0cf6 0x16c421b87bb0156 0x164034806500c2 0x15d40f8875c80d3)) (q (w 0x1aec3898436819b 0xb0413640d18cb2 0xcec0344103834a 0x2dc2ba86c9018e) (w 0x174c2c681c10ab6 0x672034c60500de 0x15d409580f50d92 0x1a43e987d70ab6))) (q (q (w 0x17940de81c1027a 0x19406640698b1a 0x16342ad85750eba 0x2de034858d0366) (w 0x3360328061086d 0x52630181030a09 0x1e8c06881070112 0xe3c2f780cd03e2)) (q (w 0x20740b880f50b86 0x72c1b9855b0aea 0x163405b81bf0306 0x5242f740b780d2) (w 0x3441c780890052 0x5c410185c3019a 0x16342ad8575103a 0x181403785d300d2)))) (q (q (q (w 0x540064069816e 0xe2c0ab87c701f2 0x5a403780fd0c0a 0x15d42e98437019a) (w 0x6d405980af0ab6 0x16342f28079036e 0x54203cc069072a 0x156c2ba8437012a)) (q (w 0x1a42c680af0156 0xe142fe406980f2 0x58a034c55b00d2 0x85a03cc123002a) (w 0x1bbc3da86b501ea 0x1eaa05bc1f90376 0x24c03140cd84aa 0xc405f809a80c7))) (q (q (w 0x1d240fc40938722 0xd940ef82d0817f 0x1ad40c281f881a3 0xb042ea41238c96) (w 0xaac156827909f6 0x1f6c16782288293 0x53617e82e68297 0x15da0b1c3c100d1)) (q (w 0x7fc26a417b8daa 0x60e0df800b02f6 0x60c22681710aed 0x5243a287f48307) (w 0x5040e781a10baa 0x2240ca81ed02ae 0x18432c83850b8a 0x1da40df853d105e)))))) (q (q (q (q (q (w 0x1a42f883910b66 0x60c1c585f902ca 0xf720a0c1c102f6 0x8ca03ec67d00fa) (w 0x1bc2c84149856a 0x61614180688307 0x1a20c3c3bb00d1 0xeac14841898626)) (q (w 0x6ce1e680688347 0x1a20ddc3ab051d 0x5dc034417382e6 0x716388806882ef) (w 0x1a20efc6f500d1 0x1b4c03441ef8e4a 0x7ce1d5869a83e3 0x1a20fbc22d00d1))) (q (q (w 0xeac36c41f984d6 0x8361d585428417 0x97a107c71500d1 0xeac38242158756) (w 0x8661d5853c842f 0x1a205ac3ab0169 0x1ea4034421b8cbe 0x8ae3de8068844f)) (q (w 0x1a2116c6f100d1 0x1bcc03442318c42 0x5f61d5817c8473 0x1a211ec3ab04fd) (w 0xeac38e4241877e 0x5be0b78068848b 0x1a212dc3ab0d8d 0x5b4034425d8e36)))) (q (q (q (w 0x97e1d587fc82db 0x128a124c3ab0491 0x1e4403442618756 0x9be1d587d884d7) (w 0x39213ec81300d1 0xeac15a40e58756 0xa0e1d582cc84ff 0x842143c28900d1)) (q (w 0xeac41042118756 0xa2e1d587268513 0x1a2147c3ab0529 0x124034409b8136) (w 0x5e60bc80688093 0x1a2148c45500d1 0xeac11742958f1e 0xa7e1d582de845f))) (q (q (w 0x1a2159c3ab0f41 0xeac09842b58daa 0x8ce1d582328263 0x1a2166c4bd00d1) (w 0xbfc03442298452 0xb4639e8068859f 0x1a208bc11700d1 0x1d4034410b8216)) (q (w 0xb561d5874280eb 0x1a216bc3cf00d1 0xd2403442d9869a 0xb7e18c806885bb) (w 0x1a2096c12d00d1 0xeac039413b8276 0x35e1d580d680e7 0x1a201ac03500d1))))) (q (q (q (q (w 0x1cfc034407b80f6 0x1e61d5807885cf 0x1a205bc3ab016d 0xeac05f40938126) (w 0x48e1d58122817f 0x1a20a5c14b00d1 0xeac0a4406982f6 0x5ee047876c8293)) (q (w 0xbbe2b4806f0af1 0xbec3db837b0d79 0x1acc16a82ef02de 0x3f401580f70eb6) (w 0xe44018800b0012 0xd5a015c32f0166 0x15a411082db092a 0xda408f80530ae2))) (q (q (w 0x15408a824f02ae 0x1af4016837b006e 0x29c18582c7055e 0x9dc1c58009046e) (w 0xb61c882fb0136 0x15c42b487610269 0x4740e1815900a6 0xdec38c800d0822)) (q (w 0xd443af826504ea 0x7ac0fa801f035a 0xb415c8295061a 0x68c04d816f05f6) (w 0xe14018800b0df2 0x2cc1c58391071e 0x19404b802b065e 0x15dc12685728017)))) (q (q (q (w 0xf0c17181590ade 0x58c0c381b7065a 0x18442b9401f8c7e 0x13642b483110aee) (w 0x7c02985710ade 0xdec02a824f06d2 0xc1c185863f0d7a 0x1c0437281eb057a)) (q (w 0xe14018800b0576 0x241c88237071e 0x25c1c5832f0166 0x6dc2dd80b68017) (w 0xb2c00fc015036a 0x25c197800b03e2 0x2e015838b070a 0xadc3d283f10361))) (q (q (w 0x6040db823d0f46 0xcbc0cd81f10596 0x25c015838f070a 0x2c177800b00ca) (w 0x17ea005c32f0166 0x1daa015c5cf00de 0x37c06e80e10522 0xb605580af0016)) (q (w 0xe4414580990cb5 0x2c055802d0166 0x2c416802d871e 0x54c0dc80b8806f) (w 0xb401b8091018e 0x199c29440378016 0x414203809280ab 0x18400581850d22))))))) (q (q (q (q (q (q (w 0x6fc0e0882f0432 0x24601680370256 0x6fc0e080610209 0xb401b882f0256) (w 0xbe4254400b8016 0x1364415815d0127 0x1d7c2b78573067e 0x443d182cf00d2)) (q (w 0xe441c782fb0062 0x70c04887690432 0x20bc32c8061070a 0x4ac0df800b0396) (w 0x34a005c02d006e 0x153a016c32f0cae 0x125c1ab80530442 0x157c037854e806f))) (q (q (w 0x2460c1858080d3 0x1a03ec15300f9 0x2a413d400782fe 0x153c110801a812f) (w 0x3440f982ed05fa 0x7ac39783870aae 0x46c2ae82b30582 0xe42a981a901f6)) (q (w 0x13bc2a283810a9a 0x67408086728037 0x4cc34384cf0156 0x154c00d83a10f6a) (w 0x30c0e8401b8a8a 0x48c0d081c30a9e 0xb040d283870d46 0x4cc07d81070aba)))) (q (q (q (w 0x1f3c04484cf09de 0x154c2a683810036 0x14ba00dc38f0a8a 0x195430b844f0442) (w 0xf7201cc0a70156 0x1a4098835d0efa 0x6e1c3801b071e 0x2a605680b10a55)) (q (w 0x1d72056c2fd0c7d 0x2b40598203039e 0x39c3b583a10b0a 0x27a056c0eb01da) (w 0xbb40e1806b014e 0x17a431f80ff081a 0x172c03782790442 0x177c0f684fd015a))) (q (q (w 0x20741c587dd0a62 0xe842c2822d071e 0x78c19080530ed6 0x3b40738325064e) (w 0xa6433a409f81d6 0x1dc158828d03c2 0x2b604f81e880ef 0x1b0a05bc09f04e5)) (q (w 0x27c00840b9813e 0x3604f800c8023 0x1ed2061c09f0429 0x27c01340d1813e) (w 0x34e04f87ce804f 0x4ca06ec09f1001 0x27c31d40df813e 0x39e04f87b681c3))))) (q (q (q (q (w 0xb62075c09f01dd 0x27c1ba40ed813e 0x69c0138106813f 0x80423840e981d2) (w 0xe042d1812d0b3e 0x7640ea82ed05fa 0x15ea077c59d0ac6 0x2c4174804d056a)) (q (w 0x3be1c3856301de 0x158c2bd81730c69 0x3be1c780ef070e 0x164c129826909b9) (w 0x1c0c24484610722 0x167c0ec81d503a6 0xda41e840f7870a 0x11c42d182fd03de))) (q (q (w 0x3fe2ce81d903aa 0x3cc219842500bd 0x74c19583310682 0x9a4001800103b2) (w 0x1aac230825304b2 0x164c07f8493092e 0x74c07b85a10722 0x166c1c2859f03aa)) (q (w 0x17e2a4838b01de 0x1522077c73304a5 0x202c12940f7870a 0x1c3c01a82650b46) (w 0x7640ea81d30592 0x94404d80f70b3e 0xd62ce805300be 0xd403d80310a91)))) (q (q (q (w 0x152201ac56300be 0x165a01ac0350716 0x3fe2d1805f00de 0x1522082c0990ac5) (w 0xdf43fc4115871e 0x16840ec81d30b36 0x22408281150b2a 0x41601a80f70b3e)) (q (w 0x724024813b1009 0x5cc0cc810f0312 0x72c024411d83e2 0xb740b6842f01ce) (w 0x43c07f8101023a 0x4140f881730332 0xaf4077411d8ac6 0xcfc244861508c2))) (q (q (w 0x26c08e859b0e06 0x17c0ec81d503a6 0x7c407880350b42 0x5cc0828199033e) (w 0x3dc2cf82510ac6 0x12400a8362806b 0xd403d81c90462 0x66408780ff00be)) (q (w 0x158c08281f102e6 0xfea01ac57b00a6 0x10a406740498cb2 0x42407983c70862) (w 0xcc430483ad0766 0x11ac23386190d16 0x165427a82c1054e 0x74c2cd857b103a)))))) (q (q (q (q (q (w 0x75c002800103b2 0xd42d085490ac6 0x3ca002c549071e 0x74c19886090212) (w 0x15a000c00103b2 0xf44084842d072e 0x1a6412983310002 0xeb4258845f0c32)) (q (w 0x7640ea81d3053a 0x601a81db03ae 0xd641d981090c1d 0x1a2c198860907a2) (w 0x11ac23386190d32 0x16640ec81d503a6 0x167401a81d70006 0x1640a880c68007))) (q (q (w 0x11841d9825902ca 0xcac30c84890962 0x22415e83f1067a 0xf0c0018819054e) (w 0x166c2ca838b0002 0x7540e98115103a 0x152401a81d703b2 0x142bd856307c6)) (q (w 0xe442a440018b26 0x3e400640018002 0x1564009858a8007 0x136c1348134800b) (w 0x1584002838b0b12 0x14c2c381ed0a8e 0x25c09c83668027 0x16c11084510f5a)))) (q (q (q (w 0x16240af824500ba 0xa8c1bf850f09b6 0x11cc235869905a6 0x161c029860b08ce) (w 0x11ac22f80130002 0x4e2c380530c16 0xcfc1f584a10fdd 0xd6029858f066e)) (q (w 0x127430681610655 0x161c2a380530fde 0x87413b870880af 0x74412982a706da) (w 0x127421086610c82 0x16e2c080530952 0x8740e8841d04a5 0x91c208820d0386))) (q (q (w 0xda42c8805305fa 0x16c19e839d0d52 0x161c0f682a300ae 0x14029826902ba) (w 0x16042b0838b0b12 0x23c0be405b8a8e 0x1f941058155019a 0xbf4150804b039a)) (q (w 0x151c1c5805304a2 0xcf404f404b8ac2 0xdac371862b019a 0x161c02585910492) (w 0x1402984db04d2 0x15841c5815f0b12 0xd402d819f0a8e 0x161c0f682a309b6))))) (q (q (q (q (w 0x2104002858100a6 0xb2009c5610026 0x66c02a828b0162 0x10c06b826102d6) (w 0x14c12880990f4e 0x151a016c5470ac2 0xa2433e404b82aa 0x14c128838b0096)) (q (w 0x35c05480c70cae 0x1a72025c5610a8e 0x183419e849d0fde 0x3c40c9833107ee) (w 0x14c2bf81ed0a8e 0xc3202ac4db0ac2 0xcf412a80b50422 0x140ab80570066))) (q (q (w 0x6ac1708385024a 0xe2c0af84db00aa 0x23c04a80c50a56 0x7b42a382510096) (w 0x10ec15e80530b0e 0x1584016857f0026 0x14ac09281568097 0x151c2b0808f018a)) (q (w 0x1fd4125825880ab 0x6740bd816500b2 0x7b414f8055042e 0x15e02982210ac2) (w 0x48403582e50871 0xa043c680a7007e 0x13cc15f805701e2 0x7b42c180330a1e)))) (q (q (q (w 0x88409b8279057a 0x16240af800100a6 0x2443a882e10716 0xaf421d804b0b02) (w 0x1584016857f0026 0x31a009c5870a8e 0xe1413e80910152 0x7e43d5806101fa)) (q (w 0xb62a385610026 0x6c40c0818b044d 0x1a72019c0130a8e 0x22404c857f0206) (w 0x161c2a380330336 0xce2c784f30ac2 0x183415c81eb0ce1 0xaf421d849d0132))) (q (q (w 0x3c419f80350fde 0x161c029858f0066 0x1584420800509b6 0x2a432b852a8067) (w 0x63c10d8091050e 0xcc1c58145005a 0x15842a380fd0026 0xdb41e184e2805b)) (q (w 0x64c13e823f0b22 0x14134815d005a 0x162426d80531082 0x158400980330716) (w 0x84c1f8402d8a8e 0xb8418683c300aa 0x97405c82ed07fa 0xdb412a86e706d6)))))))) (q (q (q (q (q (q (q (w 0x57428780910b22 0x14c420800504d2 0xe2c0a2858909b6 0x25429585470066) (w 0x1584009802d05ce 0x3b417e82cc807f 0xfc0fb816d0097 0xe2c0a288410132)) (q (w 0x151c2b080130066 0x12e0fb804a807f 0xdb402ac0930d51 0x10c0d3804b0b22) (w 0xb401f819b033e 0xcc1c58589028a 0x2104002815d04d2 0x1584029801309b6))) (q (q (w 0x4e2a3838f0a8e 0xb5c056834f013d 0x52c04880a90d72 0x66c04a838b028a) (w 0x4c07a81a901ca 0x12016c5470ac2 0xcdc2bf843b04da 0x66c0448099070a)) (q (w 0x151c2b0801301ea 0xfe2c380338b1e 0x1401ac03509b5 0xfc021843b1082) (w 0x158414d8587005a 0xe3c01a8586805b 0x15840d4843b0a8e 0x158400280430026)))) (q (q (q (w 0xce4208033006b 0x1b7c03b80cd0171 0x65c38b84c70132 0x3d42c380330336) (w 0xd42b085470026 0x151c1c7802d1082 0x45c0c6826a8027 0x8e415a80fb024e)) (q (w 0x184c05782d102e6 0x21a016c0130e2e 0x6ec0f081e5071e 0x1b32016c717005a) (w 0x13bc2ae844b034a 0x193c32680290996 0x9fc2ab82ed0a16 0x1a42af822f04ce))) (q (q (w 0xb40b8861301be 0x1534009801b01c6 0x37c1ee80688053 0xa40cc84cf024e) (w 0xe3c009801b01c6 0x1e0409380e68053 0x19cc03a80af031a 0x8ac0cc87cb01f6)) (q (w 0x9040b9823903f2 0xa6009802d0052 0xa4016c3810009 0x155c14b802c8053) (w 0x51c28582ed04b6 0x11c14783c509ae 0x37c31280690abe 0x38c09382830202))))) (q (q (q (q (w 0x34c0cd81c50c26 0x2643d3800b0f92 0xa600980530052 0xa3c07182fd0ef9) (w 0x8c3398677050a 0xb7c14186250042 0x1e9c00587c90336 0x14c12882a30132)) (q (w 0x193a010c0290026 0x1572011c01304fe 0x9a420283f304ae 0x16402384d704b6) (w 0x4c253812f00a6 0x155c1bf8005018e 0x8c2a782790d1a 0x1554010854d03da))) (q (q (w 0x59400980af00a6 0xb600480290c7a 0x84016802300d1 0x153c09883dc8047) (w 0xcc4244846d0552 0x6541cc85570622 0x38c08880230112 0x7b400980090cee)) (q (w 0xa42aa80210a9a 0x4a004c0f100a6 0x202412d40238c9e 0x155c094837704de) (w 0x153c0e582790d1a 0x9c0b2802300d2 0x133c33981990f7e 0x4c02980f10012)))) (q (q (q (w 0xa42aa80210a9a 0x153c13b814c8013 0x155c18887f50766 0x12e4366855f06fe) (w 0xaac23386410d16 0x40c0d282c1000a 0x224057816509de 0x66c3ca81970aba)) (q (w 0x7b40098009020e 0xa42aa80210a9a 0x1b5c174400980a6 0xad40a2804d045a) (w 0x38c05781df027e 0xb7c107867300ea 0x9e01480130456 0x9a016c03b0a9d))) (q (q (w 0x23c13140098012 0x2601480130012 0x22013c0130092 0x1e1c019c0130fc2) (w 0x9c0ca80090026 0xd405787aa806b 0xd600980090cf6 0x10d41c281030009)) (q (w 0x2bc41886e90faa 0x224004867b0052 0x4c0838027012a 0x18a4038403f806a) (w 0x40c26985010fde 0x205a023c053067e 0x1dfc22181a10c82 0x13fc21f81a503a2)))))) (q (q (q (q (q (w 0x5640098053008e 0x24c3f740478386 0x13e426f833f034a 0x1b440e180470b7a) (w 0xe140a08159000a 0x4ac030838b02ae 0x8e40cb803f0066 0x4c0298035020e)) (q (w 0x22400480210052 0xe2004c027012a 0xe2c03d82a90cc6 0x22404a86270caa) (w 0x24021805304a2 0x8600980b3015e 0x6401e808b000d 0x1eb415687f5075a))) (q (q (w 0x1a6423481af04b2 0xc4423b847508be 0x113c01c82790442 0x94432a80c909da) (w 0x7b400980ab015e 0x1fa003c00100a6 0x1fd412c83ad007a 0x7b411083110f5a)) (q (w 0x66000827900a6 0x542fc87510005 0x10c009802b1036 0x62013c2bd0012) (w 0x11d422f8699035e 0xa0430b80cb08ee 0x9e402981ed0442 0x7f43bc84868033)))) (q (q (q (w 0x14b41788167040e 0x147c013808b0cca 0x642ee853b0a02 0x5c0f680a70086) (w 0x2cc194838b000e 0x2402982510026 0x9c01784e68053 0x88411185010a3e)) (q (w 0x2f416d8073043e 0x105c34c84730d16 0xaa4237846b08ce 0x10c0cf82790052) (w 0x2cc1c58007014e 0x400480530026 0x741b78242804f 0x36c02882250476))) (q (q (w 0x3cc21883df0826 0x20c04280810412 0x28c198832b021a 0x117c30c8699014a) (w 0x11bc2358469082e 0x14c0f68329102e 0x15200ec0010622 0x175c0ac8269038e)) (q (w 0xe1403c8157000a 0x54400684e1036e 0xb042ea80f901d2 0x3f4032819f00a6) (w 0x2cc00484fb0a2e 0xe14002400d8026 0x3440ce402982ba 0xe1405f402b8026))))) (q (q (q (q (w 0x175c00a802b01f2 0xa40e881c3038e 0x3f4004819f09c2 0xf41ac40298026) (w 0x10c41ef822504b2 0xcc4195810901e6 0x110c330860d091e 0x3400e808b0052)) (q (w 0x145c27d85cf0622 0x5c01385330b92 0x240cf838b000e 0x14c0f680130166) (w 0x542003c0010042 0x4c010800702e6 0x141608772800f 0x1ecc3e882710aba))) (q (q (w 0x3c4087814502f2 0xca402181f100f6 0x24277805303da 0xa006c01300d2) (w 0x81c061800381d2 0x135c017808b02ce 0x11bc3978015082e 0x182c17a82f10446)) (q (w 0x67c00986650a5a 0x14942a8805303da 0x400484ef002e 0x54001855c802f) (w 0xe27780130582 0xc296801708c9 0x1a42a7850b001a 0x14c00384cf0ce6)))) (q (q (q (w 0x2ac05980af014e 0x5400d40078026 0x24021855500d2 0x3600380130166) (w 0x5604a838f009d 0x2ac057838f0869 0x1c00680150026 0x5440808554801b)) (q (w 0x1ec06c862703e2 0x10c003800d02e6 0x2ac05980af0012 0x7c0a840078026) (w 0xe2c0f885c7070a 0x1ba42db80fd00de 0x2ac003854d0c62 0x10c00980af0166))) (q (q (w 0x360ff80078012 0x4c32c86bb0665 0x24021854d001a 0x23c0c882c2802b) (w 0x340038013002a 0x5600480430a9a 0x3400a80610fcd 0x2402180130a9a)) (q (w 0xf9400381c0802f 0x34009801500c2 0x7600480430a9a 0x5400e814f002d) (w 0x5600480430a9a 0x5e029822106c1 0x14c0ae833f00c5 0x3440f80d4803b))))))) (q (q (q (q (q (q (w 0xda00fc0130256 0xea40708369078a 0x1cbc05b846d09a2 0x8141c981ed0556) (w 0x10c02982510aaa 0x155c04a80890d0e 0x31c0c884cf0732 0x13bc1608013000e)) (q (w 0x742010c0150012 0x1264013c4210d46 0x1ec2a7830f0f5a 0x24021819f00a6) (w 0x6f40e183990aae 0xba2014c0070026 0x6c1c08029077a 0x46c08c855d0042))) (q (q (w 0x13400881a90226 0x1a1c2678191024e 0x1c0218013018e 0x4600f8009023e) (w 0x190400284b90d2d 0x14c128825f06fe 0x155400a8009033e 0x7600e84d68043)) (q (w 0x1600e837f0009 0x4a41d081a90aba 0x15540f680130012 0x153a00ec053002a) (w 0xc4400b87130292 0x2402182510aae 0x133c0858059023e 0x4c00f8011008a)))) (q (q (q (w 0x14c00a81ed000e 0x4402c8555003a 0xfb41594017803e 0x35403480250c5e) (w 0x1c4c36281290292 0x10c02982510036 0x114267810b0012 0x1c009801f0022)) (q (w 0x4434380168023 0x4600380090026 0x8432780590009 0xe840d4855d0582) (w 0x15540f684ef056a 0x6443438053002a 0x4c00380110382 0x9c23140058012))) (q (q (w 0x31c10e805904b2 0x140a3837f04b6 0x7040df81910386 0x4415a8009033e) (w 0x15540f680070026 0xea002c053002a 0x153c06e84bb0006 0x14c128814900d2)) (q (w 0x1c00480430026 0x38c0638557002a 0xe0038013056a 0x14c12881490059) (w 0x1c00480430026 0xb040638557002a 0xc1d081a90aba 0x54389819d02d2))))) (q (q (q (q (w 0x4c0038011056a 0x142aa800909de 0x160e080128007 0x188c03483870291) (w 0x644001801b018e 0x14c128800502e2 0x1c00882b50086 0xf92001c0130012)) (q (w 0x240e081910cb2 0x3400380130022 0x340a140038006 0x240018193031e) (w 0x6f2006c0070026 0x43c0038013046a 0x340048003031e 0x1bac09e80ea8023))) (q (q (w 0x34002801100d2 0x240038003031e 0x22406040038026 0x16410e802305d6) (w 0x198432082c504a6 0x15cc1348175093a 0xe3c2b781ed070a 0x4c2a2800b0ace)) (q (w 0x7ea002c0530006 0x94432c864f00fa 0x4c1c580b300a6 0x7ba003c0030a8a) (w 0x40c119857705fa 0x1c044800f013a 0xda41b5857909e2 0xe3c2b784d9000a)))) (q (q (q (w 0xe2c1c285710ae6 0x159c02982510166 0xc00985450016 0x1a640338252800b) (w 0xaa4235845f0c32 0x8841c285730082 0x7b42b4838b0ae2 0x159c002838f0ade)) (q (w 0xc00985450016 0x1dc114400780a6 0xe3c01883850016 0x1514009800505de) (w 0x40c27840098006 0x1c0048577001b 0xe142b9838f0ade 0xc2a2800b0ace))) (q (q (w 0x342b940078026 0x151400585670aee 0xe14004c0030026 0xe3c00185450ade) (w 0xeda006c0030a8a 0x1dbc0f3400f8006 0x89c11482cd02ee 0x3c1c58385028a)) (q (w 0x1514005800d0366 0x4c001800505de 0x8ec0ee84b6801b 0x117c34583cb04a6) (w 0xec23584670526 0x1040ad81ed0552 0x15cc1c782210ade 0x14c1c583850ae2)))))) (q (q (q (w 0x1c17783f90ad6 0x2c2b3800d04f2 0x142b480130a8a 0x61f180010006) (w 0xe14004838f0add 0x600185450002 0xc2a2800b08fd 0x128441540078026)) (q (w 0x15bc19f875f06e2 0x9441c28573071e 0xc2bb854500a6 0x7dc1664007800e) (w 0xc41c7856f0076 0x14c1c583850ae2 0x15a42a2800b0ace 0x4c001800505de))) (q (q (w 0x2600380010112 0x2ec231841500d9 0x57400c83db0ea6 0x136404680a104d2) (w 0x15a402984f10a1a 0x15c40008567054a 0xb342b785730716 0xaf41c2838f03ce)) (w 0x1417780310012 0xc2a2800b000e 0x26 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h31 h32 h55 h59 h61 h79 h80 h95 h96 h97 h111 h112 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have good : Claims4 f s1872345 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z1795 u97 97),(R (R Z3201 u61 61) u64 64),Z4164⟩,⟨Z460,Z2096,Z3784,Z460⟩,⟨Z963,(R u112 Z2367 112),(R Z3935 u76 76),Z963⟩,⟨(R u82 Z1316 82),(R u127 (R u119 Z2837 119) 127),(R Z4055 u29 29),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1866,Z3339,(R u65 Z125 65)⟩,⟨Z574,(R u98 Z2160 98),Z3828,Z574⟩,⟨(R (R Z1044 u23 23) u29 29),(R u98 (R u82 Z2577 82) 98),(R Z3957 u78 78),(R (R Z1044 u23 23) u29 29)⟩,⟨(R u32 Z1406 32),(R u119 Z2888 119),Z4099,(R u32 Z1406 32)⟩⟩,⟨⟨(R u65 Z225 65),(R u34 Z1917 34),Z3613,(R u65 Z225 65)⟩,⟨(R u80 (R u79 Z751 79) 80),Z2233,Z3866,(R u80 (R u79 Z751 79) 80)⟩,⟨(R u82 Z1113 82),Z2654,Z4012,(R u82 Z1113 82)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z2964 u123 123) u125 125),Z4120,(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z340 79),(R u119 Z2003 119),Z3686,(R u79 Z340 79)⟩,⟨(R u82 Z903 82),Z2311,(R Z3908 u72 72),(R u82 Z903 82)⟩,⟨(R (R Z1232 u72 72) u96 96),(R u119 Z2738 119),(R (R Z4034 u27 27) u29 29),(R (R Z1232 u72 72) u96 96)⟩,⟨(R u98 Z1736 98),Z3017,Z4146,(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u34 Z1815 34),Z3223,(R u65 Z24 65)⟩,⟨Z512,Z2109,Z3791,Z512⟩,⟨(R u18 Z974 18),(R u112 (R u80 Z2476 80) 112),(R Z3942 u78 78),(R u18 Z974 18)⟩,⟨(R u82 Z1328 82),(R u127 (R u119 Z2846 119) 127),(R Z4060 u29 29),(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1887,Z3439,(R u65 Z129 65)⟩,⟨Z625,(R (R Z2193 u47 47) u59 59),Z3832,Z625⟩,⟨Z1058,Z2594,(R Z3984 u27 27),Z1058⟩,⟨Z1429,(R Z2911 u128 128),Z4107,Z1429⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1937 98),Z3618,(R u65 Z237 65)⟩,⟨Z830,(R u112 Z2255 112),Z3875,Z830⟩,⟨Z1126,Z2682,(R Z4020 u23 23),Z1126⟩,⟨Z1533,Z2972,Z4125,Z1533⟩⟩,⟨⟨(R u79 Z346 79),Z2021,Z3719,(R u79 Z346 79)⟩,⟨(R u82 Z910 82),(R (R Z2326 u111 111) u125 125),(R Z3915 u72 72),(R u82 Z910 82)⟩,⟨Z1262,Z2753,(R Z4040 u27 27),Z1262⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3094 u59 59) u64 64),Z4152,(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1836 98),(R (R Z3227 u125 125) u128 128),(R u65 Z29 65)⟩,⟨(R u79 Z551 79),(R Z2115 u97 97),Z3803,(R u79 Z551 79)⟩,⟨(R u82 Z1000 82),Z2499,(R Z3947 u78 78),(R u82 Z1000 82)⟩,⟨Z1370,(R u127 (R u119 Z2852 119) 127),(R Z4064 u29 29),Z1370⟩⟩,⟨⟨Z159,(R Z1900 u97 97),Z3500,Z159⟩,⟨(R u79 Z659 79),Z2200,Z3839,(R u79 Z659 79)⟩,⟨Z1071,(R (R Z2620 u55 55) u59 59),Z3996,Z1071⟩,⟨(R (R Z1446 u76 76) u96 96),(R (R Z2935 u59 59) u61 61),Z4111,(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨Z255,Z1958,Z3633,Z255⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2273 u76 76),Z3881,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u119 Z1168 119),Z2694,(R Z4026 u23 23),(R u119 Z1168 119)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z2995,Z4129,(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩⟩,⟨⟨(R u1 Z423 1),(R u112 Z2051 112),Z3733,(R u1 Z423 1)⟩,⟨Z917,Z2336,(R (R Z3923 u27 27) u76 76),Z917⟩,⟨Z1273,Z2781,(R Z4045 u27 27),Z1273⟩,⟨Z1779,(R (R Z3118 u123 123) u128 128),Z4156,Z1779⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1840 98),Z3325,(R u1 Z99 1)⟩,⟨(R u79 Z557 79),(R u98 Z2151 98),Z3809,(R u79 Z557 79)⟩,⟨(R u82 Z1010 82),(R Z2539 u97 97),(R Z3953 u78 78),(R u82 Z1010 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2880 u55 55) u64 64),Z4087,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z194,(R u34 Z1906 34),Z3524,Z194⟩,⟨(R Z669 u78 78),(R (R Z2221 u111 111) u123 123),Z3858,(R Z669 u78 78)⟩,⟨(R u18 Z1083 18),Z2636,Z4006,(R u18 Z1083 18)⟩,⟨(R Z1494 u95 95),Z2958,Z4116,(R Z1494 u95 95)⟩⟩,⟨⟨Z300,(R (R Z1984 u47 47) u55 55),Z3680,Z300⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2300 u47 47) u61 61),(R (R Z3901 u27 27) u72 72),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1182,(R (R Z2726 u55 55) u61 61),(R Z4030 u23 23),Z1182⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3004,Z4141,(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u65 Z449 65),Z2076,Z3739,(R u65 Z449 65)⟩,⟨Z951,(R u112 Z2356 112),(R Z3929 u76 76),Z951⟩,⟨Z1282,Z2794,(R Z4049 u27 27),Z1282⟩,⟨Z1790,Z3177,Z4160,Z1790⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z1796 u97 97),Z3220,Z4165⟩,⟨Z471,Z2102,Z3786,Z471⟩,⟨Z966,(R u112 Z2369 112),(R Z3936 u76 76),Z966⟩,⟨(R u82 Z1319 82),(R u127 (R u119 Z2840 119) 127),(R Z4057 u29 29),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1867,Z3341,(R u65 Z126 65)⟩,⟨(R Z588 u16 16),Z2170,Z3829,(R Z588 u16 16)⟩,⟨Z1051,(R u98 (R u82 Z2583 82) 98),(R Z3958 u78 78),Z1051⟩,⟨(R u32 Z1411 32),(R u119 Z2891 119),Z4101,(R u32 Z1411 32)⟩⟩,⟨⟨(R u65 Z231 65),Z1929,Z3614,(R u65 Z231 65)⟩,⟨(R u80 (R u79 Z752 79) 80),(R u112 Z2250 112),Z3868,(R u80 (R u79 Z752 79) 80)⟩,⟨(R u82 Z1115 82),Z2673,Z4014,(R u82 Z1115 82)⟩,⟨Z1500,Z2965,Z4121,Z1500⟩⟩,⟨⟨(R u79 Z341 79),(R Z2006 u111 111),Z3688,(R u79 Z341 79)⟩,⟨(R u82 Z906 82),(R (R Z2323 u111 111) u125 125),(R Z3911 u72 72),(R u82 Z906 82)⟩,⟨(R (R Z1233 u72 72) u96 96),(R u119 Z2739 119),(R Z4036 u27 27),(R (R Z1233 u72 72) u96 96)⟩,⟨(R u98 Z1737 98),Z3071,Z4147,(R u98 Z1737 98)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u98 Z1826 98),(R (R Z3224 u125 125) u128 128),(R u65 Z25 65)⟩,⟨Z516,(R Z2111 u97 97),Z3799,Z516⟩,⟨(R u18 Z983 18),(R u112 (R u80 Z2479 80) 112),(R (R Z3943 u23 23) u78 78),(R u18 Z983 18)⟩,⟨(R u82 Z1329 82),(R u127 (R u119 Z2847 119) 127),(R Z4061 u29 29),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1892,Z3458,(R u65 Z130 65)⟩,⟨(R u79 Z656 79),(R (R Z2195 u47 47) u59 59),Z3833,(R u79 Z656 79)⟩,⟨Z1063,(R (R Z2615 u55 55) u59 59),(R Z3986 u29 29),Z1063⟩,⟨(R (R Z1441 u76 76) u96 96),Z2912,Z4108,(R (R Z1441 u76 76) u96 96)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1943 98),Z3619,(R u65 Z238 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2257,Z3876,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u119 Z1162 119),Z2690,(R Z4022 u23 23),(R u119 Z1162 119)⟩,⟨Z1535,Z2991,Z4126,Z1535⟩⟩,⟨⟨(R Z349 u72 72),(R u112 Z2039 112),Z3721,(R Z349 u72 72)⟩,⟨(R u82 Z912 82),(R (R Z2328 u111 111) u125 125),(R (R Z3918 u76 76) u78 78),(R u82 Z912 82)⟩,⟨Z1264,Z2755,(R Z4042 u27 27),Z1264⟩,⟨Z1746,(R (R Z3096 u59 59) u64 64),Z4153,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1837 98),Z3317,(R u65 Z31 65)⟩,⟨Z554,(R u34 Z2128 34),Z3805,Z554⟩,⟨(R u82 Z1007 82),Z2525,(R Z3949 u78 78),(R u82 Z1007 82)⟩,⟨Z1375,(R u119 Z2855 119),Z4079,Z1375⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R Z1901 u97 97),Z3505,(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨(R u79 Z660 79),Z2205,Z3840,(R u79 Z660 79)⟩,⟨Z1072,(R u119 Z2626 119),Z3997,Z1072⟩,⟨Z1478,(R (R Z2938 u59 59) u61 61),Z4112,Z1478⟩⟩,⟨⟨Z261,(R (R Z1979 u47 47) u55 55),Z3637,Z261⟩,⟨(R u82 (R u65 Z859 65) 82),Z2276,(R (R Z3895 u72 72) u76 76),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u119 Z1171 119),Z2696,(R Z4027 u23 23),(R u119 Z1171 119)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z2997,Z4130,(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R u65 Z443 65),(R u112 Z2054 112),Z3735,(R u65 Z443 65)⟩,⟨(R (R Z938 u23 23) u27 27),Z2337,(R (R Z3924 u29 29) u76 76),(R (R Z938 u23 23) u27 27)⟩,⟨Z1274,Z2782,(R Z4046 u27 27),Z1274⟩,⟨Z1780,(R (R Z3119 u123 123) u128 128),Z4157,Z1780⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1850,Z3331,(R u1 Z100 1)⟩,⟨Z558,(R u98 Z2154 98),Z3823,Z558⟩,⟨(R u82 Z1011 82),(R u34 (R u18 Z2551 18) 34),(R Z3954 u78 78),(R u82 Z1011 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2881 u55 55) u64 64),Z4091,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z205 1),(R u34 Z1910 34),Z3553,(R u1 Z205 1)⟩,⟨Z680,(R (R Z2222 u111 111) u123 123),Z3860,Z680⟩,⟨(R u82 Z1103 82),(R Z2644 u123 123),Z4007,(R u82 Z1103 82)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z2959 u123 123) u125 125),Z4117,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z304,(R u119 Z1987 119),Z3682,Z304⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2302 u47 47) u61 61),(R (R Z3902 u29 29) u72 72),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u32 Z1199 32),(R u119 Z2727 119),(R Z4031 u23 23),(R u32 Z1199 32)⟩,⟨(R u34 Z1714 34),Z3013,Z4142,(R u34 Z1714 34)⟩⟩,⟨⟨(R u65 Z450 65),Z2083,Z3741,(R u65 Z450 65)⟩,⟨Z952,(R u112 Z2357 112),(R Z3930 u76 76),Z952⟩,⟨Z1285,Z2799,(R Z4051 u29 29),Z1285⟩,⟨Z1792,(R (R Z3198 u61 61) u64 64),Z4161,Z1792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z1798 u97 97),Z3221,Z4166⟩,⟨Z472,Z2103,Z3787,Z472⟩,⟨Z967,(R Z2380 u78 78),(R Z3937 u76 76),Z967⟩,⟨(R u82 Z1323 82),(R u127 (R u119 Z2841 119) 127),(R Z4058 u29 29),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1868,Z3388,(R u65 Z127 65)⟩,⟨(R Z590 u16 16),Z2174,Z3830,(R Z590 u16 16)⟩,⟨Z1052,(R u98 (R u82 Z2586 82) 98),(R Z3981 u23 23),Z1052⟩,⟨(R u32 Z1413 32),Z2897,Z4103,(R u32 Z1413 32)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1932 98),Z3615,(R u65 Z232 65)⟩,⟨(R u80 (R u79 Z755 79) 80),Z2252,Z3873,(R u80 (R u79 Z755 79) 80)⟩,⟨(R u82 Z1119 82),Z2678,(R (R Z4017 u23 23) u27 27),(R u82 Z1119 82)⟩,⟨(R u32 Z1512 32),Z2966,Z4122,(R u32 Z1512 32)⟩⟩,⟨⟨(R u79 Z343 79),Z2011,Z3716,(R u79 Z343 79)⟩,⟨(R u82 Z907 82),(R Z2324 u111 111),(R Z3912 u72 72),(R u82 Z907 82)⟩,⟨Z1235,(R u119 Z2742 119),(R Z4038 u27 27),Z1235⟩,⟨(R u98 Z1739 98),(R (R Z3092 u59 59) u64 64),Z4148,(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u98 Z1827 98),(R (R Z3225 u125 125) u128 128),(R u65 Z26 65)⟩,⟨Z521,(R Z2112 u97 97),Z3800,Z521⟩,⟨(R u18 Z986 18),(R (R u112 (R Z2482 u111 111) 112) u128 128),(R (R Z3944 u27 27) u78 78),(R u18 Z986 18)⟩,⟨(R u82 Z1332 82),(R u127 (R u119 Z2849 119) 127),(R Z4062 u29 29),(R u82 Z1332 82)⟩⟩,⟨⟨Z139,Z1893,Z3488,Z139⟩,⟨(R u79 Z657 79),(R (R Z2196 u47 47) u59 59),Z3835,(R u79 Z657 79)⟩,⟨Z1064,(R (R Z2616 u55 55) u59 59),Z3991,Z1064⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z2933 u59 59) u61 61),Z4109,(R (R Z1443 u76 76) u96 96)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1948 98),Z3620,(R u65 Z239 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u112 Z2261 112),Z3877,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u119 Z1165 119),Z2691,(R Z4023 u23 23),(R u119 Z1165 119)⟩,⟨(R (R Z1547 u78 78) u96 96),Z2992,Z4127,(R (R Z1547 u78 78) u96 96)⟩⟩,⟨⟨(R Z379 u16 16),(R u112 Z2042 112),Z3722,(R Z379 u16 16)⟩,⟨(R u82 Z914 82),Z2329,(R Z3921 u76 76),(R u82 Z914 82)⟩,⟨Z1265,Z2757,(R Z4043 u27 27),Z1265⟩,⟨Z1763,Z3112,Z4154,Z1763⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u98 Z1838 98),Z3319,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u79 Z555 79),(R u98 Z2145 98),Z3806,(R u79 Z555 79)⟩,⟨(R u82 Z1008 82),(R Z2537 u97 97),(R Z3950 u78 78),(R u82 Z1008 82)⟩,⟨Z1381,Z2859,Z4081,Z1381⟩⟩,⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),(R Z1903 u97 97),Z3506,(R (R (R Z189 u66 66) u72 72) u76 76)⟩,⟨Z663,(R (R Z2217 u111 111) u123 123),Z3841,Z663⟩,⟨Z1074,(R u119 Z2632 119),Z3998,Z1074⟩,⟨Z1479,Z2946,Z4113,Z1479⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),(R (R Z1982 u47 47) u55 55),Z3639,(R (R (R Z294 u66 66) u72 72) u78 78)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2297 u47 47) u61 61),(R Z3899 u72 72),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u119 Z1174 119),(R (R Z2721 u55 55) u61 61),(R Z4028 u23 23),(R u119 Z1174 119)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z2998,Z4131,(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u65 Z446 65),(R Z2060 u72 72),Z3737,(R u65 Z446 65)⟩,⟨Z948,Z2338,(R Z3926 u76 76),Z948⟩,⟨Z1277,Z2787,(R Z4047 u27 27),Z1277⟩,⟨Z1781,(R (R Z3120 u123 123) u128 128),Z4158,Z1781⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1852,Z3333,(R u65 Z117 65)⟩,⟨(R Z562 u76 76),(R u98 Z2157 98),Z3826,(R Z562 u76 76)⟩,⟨Z1021,(R u34 (R u18 Z2557 18) 34),(R Z3955 u78 78),Z1021⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2883 u55 55) u64 64),Z4093,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z206 1),(R u34 Z1911 34),Z3555,(R u1 Z206 1)⟩,⟨(R Z694 u16 16),Z2223,Z3861,(R Z694 u16 16)⟩,⟨(R u82 Z1107 82),Z2647,Z4008,(R u82 Z1107 82)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z2960 u123 123) u125 125),Z4118,(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z307,(R u119 Z1990 119),Z3683,Z307⟩,⟨(R u82 Z901 82),Z2307,(R Z3904 u72 72),(R u82 Z901 82)⟩,⟨(R u32 Z1202 32),(R u119 Z2729 119),(R Z4032 u23 23),(R u32 Z1202 32)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3015,Z4143,(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u65 Z452 65),Z2091,Z3756,(R u65 Z452 65)⟩,⟨Z960,(R u112 Z2358 112),(R Z3933 u76 76),Z960⟩,⟨Z1286,Z2802,(R Z4053 u29 29),Z1286⟩,⟨(R Z1793 u97 97),(R (R Z3199 u61 61) u64 64),Z4162,(R Z1793 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1799,Z3222,(R (R u1 Z18 1) u2 2)⟩,⟨(R (R (R Z511 u66 66) u76 76) u78 78),Z2106,Z3789,(R (R (R Z511 u66 66) u76 76) u78 78)⟩,⟨Z970,(R u112 (R u80 Z2474 80) 112),(R Z3941 u78 78),Z970⟩,⟨(R u82 Z1325 82),(R u127 (R u119 Z2843 119) 127),(R Z4059 u29 29),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1886,Z3399,(R u65 Z128 65)⟩,⟨Z618,(R (R Z2191 u47 47) u59 59),Z3831,Z618⟩,⟨Z1057,(R u98 (R u82 Z2587 82) 98),(R Z3982 u23 23),Z1057⟩,⟨Z1424,Z2904,Z4104,Z1424⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1936 98),Z3616,(R u65 Z233 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u112 Z2254 112),Z3874,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1120 82),Z2681,(R (R Z4018 u23 23) u29 29),(R u82 Z1120 82)⟩,⟨(R u32 Z1516 32),Z2969,Z4123,(R u32 Z1516 32)⟩⟩,⟨⟨(R u79 Z344 79),Z2017,Z3718,(R u79 Z344 79)⟩,⟨(R u82 Z909 82),(R (R Z2325 u111 111) u125 125),(R Z3913 u72 72),(R u82 Z909 82)⟩,⟨(R (R Z1256 u27 27) u29 29),(R Z2751 u125 125),(R Z4039 u27 27),(R (R Z1256 u27 27) u29 29)⟩,⟨(R u98 Z1742 98),(R (R Z3093 u59 59) u64 64),Z4150,(R u98 Z1742 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1828 98),(R (R Z3226 u125 125) u128 128),(R u65 Z28 65)⟩,⟨(R u79 Z550 79),(R Z2114 u97 97),Z3801,(R u79 Z550 79)⟩,⟨(R u82 Z998 82),Z2488,(R (R Z3945 u29 29) u78 78),(R u82 Z998 82)⟩,⟨Z1369,(R u127 (R u119 Z2850 119) 127),(R Z4063 u29 29),Z1369⟩⟩,⟨⟨Z146,Z1898,Z3489,Z146⟩,⟨(R u79 Z658 79),Z2198,Z3837,(R u79 Z658 79)⟩,⟨Z1069,(R (R Z2619 u55 55) u59 59),Z3994,Z1069⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z2934 u59 59) u61 61),Z4110,(R (R Z1445 u76 76) u96 96)⟩⟩,⟨⟨Z249,Z1955,Z3632,Z249⟩,⟨(R u18 (R u1 Z838 1) 18),(R u112 Z2266 112),Z3879,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1167,Z2693,(R Z4024 u23 23),Z1167⟩,⟨(R (R Z1552 u78 78) u96 96),Z2994,Z4128,(R (R Z1552 u78 78) u96 96)⟩⟩,⟨⟨(R u1 Z420 1),(R u112 Z2045 112),Z3724,(R u1 Z420 1)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2335,(R (R Z3922 u23 23) u76 76),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1268,Z2763,(R Z4044 u27 27),Z1268⟩,⟨Z1777,Z3113,Z4155,Z1777⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z1839 98),Z3323,Z88⟩,⟨(R u79 Z556 79),(R u98 Z2148 98),Z3808,(R u79 Z556 79)⟩,⟨(R u82 Z1009 82),(R Z2538 u97 97),(R Z3951 u78 78),(R u82 Z1009 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2871,Z4083,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),(R Z1904 u97 97),Z3517,(R (R (R Z193 u66 66) u72 72) u76 76)⟩,⟨Z664,(R (R Z2219 u111 111) u123 123),Z3847,Z664⟩,⟨Z1076,(R u119 Z2633 119),Z4005,Z1076⟩,⟨Z1490,Z2948,Z4114,Z1490⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),(R (R Z1983 u47 47) u55 55),Z3674,(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2299 u47 47) u61 61),(R (R Z3900 u23 23) u72 72),(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1176 u95 95),(R (R Z2724 u55 55) u61 61),(R Z4029 u23 23),(R Z1176 u95 95)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3003,Z4132,(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u65 Z447 65),Z2064,Z3738,(R u65 Z447 65)⟩,⟨Z949,Z2339,(R Z3928 u76 76),Z949⟩,⟨Z1280,Z2788,(R Z4048 u27 27),Z1280⟩,⟨Z1782,(R (R Z3122 u123 123) u128 128),Z4159,Z1782⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1854,Z3335,(R u65 Z118 65)⟩,⟨Z569,(R u98 Z2158 98),Z3827,Z569⟩,⟨Z1023,(R u34 (R u18 Z2561 18) 34),(R Z3956 u78 78),Z1023⟩,⟨Z1394,(R (R Z2884 u55 55) u64 64),Z4095,Z1394⟩⟩,⟨⟨(R u1 Z211 1),(R u34 Z1916 34),Z3559,(R u1 Z211 1)⟩,⟨(R Z695 u16 16),Z2232,Z3863,(R Z695 u16 16)⟩,⟨(R u82 Z1109 82),Z2652,Z4010,(R u82 Z1109 82)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z2961 u123 123) u125 125),Z4119,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z321 u15 15) u23 23),(R u119 Z1996 119),Z3684,(R (R Z321 u15 15) u23 23)⟩,⟨(R u82 Z902 82),Z2309,(R Z3907 u72 72),(R u82 Z902 82)⟩,⟨Z1212,(R u119 Z2730 119),(R Z4033 u23 23),Z1212⟩,⟨(R u98 Z1735 98),Z3016,Z4144,(R u98 Z1735 98)⟩⟩,⟨⟨Z455,Z2093,Z3763,Z455⟩,⟨Z961,Z2363,(R Z3934 u76 76),Z961⟩,⟨(R u18 Z1297 18),(R u127 (R u119 Z2834 119) 127),(R Z4054 u29 29),(R u18 Z1297 18)⟩,⟨(R Z1794 u97 97),(R (R Z3200 u61 61) u64 64),Z4163,(R Z1794 u97 97)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
