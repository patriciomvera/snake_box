import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2514685 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 101717107859607) (lf 1126029114627145898) (lf 136353267253326)) (node (lf 12013723795) (lf 1745097) (lf 13872528070710125199416) (lf 12013723795)) (node (lf 56628003266567) (lf 999912930287337614) (lf 3490077) (lf 56628003266567)) (node (lf 11142112670088899641358) (lf 16913244372) (lf 3359083) (lf 11142112670088899641358))) (node (node (lf 73735) (lf 12416639145) (lf 132507057627309) (lf 136355146301546)) (node (lf 5838921751) (lf 963883583378350214) (lf 2072701) (lf 5838921751)) (node (lf 7046766631) (lf 5839151123) (lf 3473719) (lf 7046766631)) (node (lf 7583703081) (lf 1612345848116297766) (lf 3359091) (lf 7583703081))) (node (node (lf 13624500363) (lf 102816351084699) (lf 132507057856721) (lf 13624500363)) (node (lf 221203) (lf 5302214667) (lf 1139548161054703804) (lf 221203)) (node (lf 10994520702001000833034) (lf 1761367) (lf 3162439) (lf 10994520702001000833034)) (node (lf 3959840787) (lf 66527500754985) (lf 3391869) (lf 3959840787))) (node (node (lf 11745222791) (lf 12685107373) (lf 8389599349) (lf 11745222791)) (node (lf 1237135) (lf 14832738445) (lf 3293443) (lf 1237135)) (node (lf 4094009387) (lf 8120901717) (lf 3359067) (lf 4094009387)) (node (lf 16443154611) (lf 59930565173291) (lf 1490998) (lf 16443154611)))) (node (node (node (lf 9799024774) (lf 101167352135830) (lf 62129722712109) (lf 128657222615126)) (node (lf 14161436819) (lf 56630151028807) (lf 136905641238713) (lf 14161436819)) (node (lf 100616656707719) (lf 7583965261) (lf 3326245) (lf 100616656707719)) (node (lf 97318524477583) (lf 778319) (lf 3506539) (lf 97318524477583))) (node (node (lf 1138699) (lf 16711622825) (lf 1135039063399170220) (lf 1138699)) (node (lf 118209782145171) (lf 5973352521) (lf 14020102025498824900668) (lf 118209782145171)) (node (lf 15637749927) (lf 14363025554) (lf 3391803) (lf 15637749927)) (node (lf 132503030849705) (lf 128108608413863) (lf 3506547) (lf 132503030849705))) (node (node (lf 11543879818) (lf 846779546229620890) (lf 132506990739664) (lf 11543879818)) (node (lf 3959644179) (lf 129206509461643) (lf 1056863) (lf 3959644179)) (node (lf 102815948431499) (lf 12617996333166656798742) (lf 3359055) (lf 102815948431499)) (node (lf 102816619585683) (lf 136905372803303) (lf 3383707) (lf 102816619585683))) (node (node (lf 927837190347636870) (lf 16980091061) (lf 13724936103172250435636) (lf 927837190347636870)) (node (lf 122056126677134) (lf 12322848423588720623686) (lf 3449251) (lf 122056126677134)) (node (lf 12684992683) (lf 119311374647496) (lf 3490139) (lf 12684992683)) (node (lf 16443220149) (lf 1630362445917470762) (lf 138550679928886) (lf 16443220149)))) (node (node (node (lf 4764917767) (lf 3825655861) (lf 13429788193594314162220) (lf 1917034)) (node (lf 696341) (lf 12027664488512367419398) (lf 136905574121656) (lf 696341)) (node (lf 127005338427527) (lf 114912791199944) (lf 3408175) (lf 127005338427527)) (node (lf 96768768688270) (lf 1827023) (lf 3342701) (lf 96768768688270))) (node (node (lf 9597722763) (lf 11584834534455804051482) (lf 62129722695729) (lf 9597722763)) (node (lf 963870385950048390) (lf 15638012103) (lf 139105067180253) (lf 963870385950048390)) (node (lf 1400875) (lf 14832804051) (lf 3522875) (lf 1400875)) (node (lf 1080961229026328744) (lf 1044962122311188646) (lf 3375481) (lf 1080961229026328744))) (node (node (lf 3154239499) (lf 1126002723126591642) (lf 1085497268139327664) (lf 3154239499)) (node (lf 102264984453258) (lf 7315497035) (lf 2056415) (lf 102264984453258)) (node (lf 129204361715851) (lf 119311441649815) (lf 3490127) (lf 129204361715851)) (node (lf 102266662445202) (lf 136904835915945) (lf 3506559) (lf 102266662445202))) (node (node (lf 5570224147) (lf 4228341807) (lf 138555110105268) (lf 5570224147)) (node (lf 1482925) (lf 114912858300615) (lf 3383707) (lf 1482925)) (node (lf 15906250925) (lf 1558297154291384346) (lf 3408231) (lf 15906250925)) (node (lf 34638441930791) (lf 138004616011947) (lf 126456320278586) (lf 34638441930791)))) (node (node (node (lf 11208417415) (lf 8120639541) (lf 139104127639757) (lf 128658296356966)) (node (lf 3691175955) (lf 127008023109831) (lf 16980599019) (lf 3691175955)) (node (lf 1035923583082487942) (lf 5839167571) (lf 3522863) (lf 1035923583082487942)) (node (lf 3288719405) (lf 1917155) (lf 3441009) (lf 3288719405))) (node (node (lf 11476787339) (lf 103916399648923) (lf 13577380161132188991536) (lf 11476787339)) (node (lf 1261056277933637652) (lf 1663051) (lf 139104664527037) (lf 1261056277933637652)) (node (lf 32438747488267) (lf 14564368533) (lf 3195205) (lf 32438747488267)) (node (lf 3557187603) (lf 66528037642343) (lf 3473785) (lf 3557187603))) (node (node (lf 5301985295) (lf 8389107771) (lf 203417436569650) (lf 5301985295)) (node (lf 1279072875734843404) (lf 14832771277) (lf 8658034801) (lf 1279072875734843404)) (node (lf 1053937981860438154) (lf 999917878962077846) (lf 3424599) (lf 1053937981860438154)) (node (lf 7852236853) (lf 1080992019110232232) (lf 113261375242286) (lf 7852236853))) (node (node (lf 10403094675) (lf 1515697) (lf 70926621122617) (lf 10403094675)) (node (lf 56628003282983) (lf 999913480378728646) (lf 3490067) (lf 56628003282983)) (node (lf 1433647) (lf 1024093) (lf 3539303) (lf 1433647)) (node (lf 11437260579666835849238) (lf 1126029664987136202) (lf 117661569302606) (lf 11437260579666835849238))))) (node (node (node (node (lf 1138823) (lf 100617327796375) (lf 1941613) (lf 138552290541646)) (node (lf 14161207443) (lf 1745101) (lf 13872528070710125068344) (lf 14161207443)) (node (lf 56628540137479) (lf 1712209) (lf 3178789) (lf 56628540137479)) (node (lf 11142112669538808283150) (lf 16913244364) (lf 3391851) (lf 11142112669538808283150))) (node (node (lf 335881) (lf 16711622839) (lf 139104127393965) (lf 136355548954736)) (node (lf 47832446984211) (lf 1035941177416278150) (lf 70926889492541) (lf 47832446984211)) (node (lf 7046832169) (lf 679955) (lf 3506487) (lf 7046832169)) (node (lf 11879702701) (lf 1612345848116068390) (lf 3391859) (lf 11879702701))) (node (node (lf 7453250302387237781643) (lf 138001260109995) (lf 132507057856689) (lf 7453250302387237781643)) (node (lf 3959644171) (lf 7181262859) (lf 1139548161054572732) (lf 3959644171)) (node (lf 102816082665643) (lf 48934106587207) (lf 3211591) (lf 102816082665643)) (node (lf 102816619602099) (lf 66528037642313) (lf 3416479) (lf 102816619602099))) (node (node (lf 13892706439) (lf 16980091067) (lf 8121131093) (lf 13892706439)) (node (lf 1826967) (lf 8707854109071898132620) (lf 3326211) (lf 1826967)) (node (lf 7315234859) (lf 8120901705) (lf 3391835) (lf 7315234859)) (node (lf 12685090997) (lf 59930564976683) (lf 126456051843126) (lf 12685090997)))) (node (node (node (lf 1105927) (lf 101167352037526) (lf 68726792478797) (lf 131955757547606)) (node (lf 7748434236364146507923) (lf 56630687948871) (lf 136905641107641) (lf 7748434236364146507923)) (node (lf 127005875314855) (lf 7583965257) (lf 3162411) (lf 127005875314855)) (node (lf 96218744414351) (lf 6376054863) (lf 3539307) (lf 96218744414351))) (node (node (lf 5033287691) (lf 1116994424628740264) (lf 1974385) (lf 5033287691)) (node (lf 12282159239) (lf 99135754527527676485877768) (lf 14020102025498824769596) (lf 12282159239)) (node (lf 12416589993) (lf 7852433491) (lf 3440955) (lf 12416589993)) (node (lf 16174686383) (lf 127008828350631) (lf 3539315) (lf 16174686383))) (node (node (lf 13691363466) (lf 1126003273486450858) (lf 132506990739632) (lf 13691363466)) (node (lf 3959644171) (lf 113263389532298) (lf 1056831) (lf 3959644171)) (node (lf 129205167038635) (lf 12617996332616565440534) (lf 3408207) (lf 129205167038635)) (node (lf 837769598330101906) (lf 132506789404873) (lf 3408255) (lf 837769598330101906))) (node (node (lf 1225023082331226124) (lf 16980091053) (lf 139104933028053) (lf 1225023082331226124)) (node (lf 160532187676712) (lf 12322848423588720623630) (lf 3482023) (lf 160532187676712)) (node (lf 15906218155) (lf 136354006204616) (lf 3318163) (lf 15906218155)) (node (lf 16443154581) (lf 1630362445917274154) (lf 113262180548666) (lf 16443154581)))) (node (node (node (lf 10134610055) (lf 66524279136309) (lf 139104396091627) (lf 1966192)) (node (lf 14228299922) (lf 118211393167559) (lf 136905573990584) (lf 14228299922)) (node (lf 127005875298439) (lf 131955422773448) (lf 3440943) (lf 127005875298439)) (node (lf 96768768655502) (lf 1859683) (lf 3285391) (lf 96768768655502))) (node (node (lf 10403029131) (lf 11584834534455803985946) (lf 70926084186161) (lf 10403029131)) (node (lf 3825393685) (lf 14564335817) (lf 139105067180221) (lf 3825393685)) (node (lf 32438747504683) (lf 16443416787) (lf 3350935) (lf 32438747504683)) (node (lf 1466419) (lf 127558852591782) (lf 3408249) (lf 1466419))) (node (node (lf 5301723147) (lf 1548349) (lf 7852548179) (lf 5301723147)) (node (lf 4093861909) (lf 14027432139) (lf 2048222) (lf 4093861909)) (node (lf 129205167022219) (lf 118211661586583) (lf 3539279) (lf 129205167022219)) (node (lf 102266796662930) (lf 136905372803273) (lf 3539327) (lf 102266796662930))) (node (node (lf 5570256915) (lf 4228309039) (lf 136355885252788) (lf 5570256915)) (node (lf 12081004712) (lf 114912858300559) (lf 3490065) (lf 12081004712)) (node (lf 15906349229) (lf 1558297154291318810) (lf 3424615) (lf 15906349229)) (node (lf 30239992635415) (lf 130307900137643) (lf 128655343566906) (lf 30239992635415)))) (node (node (node (lf 13355901063) (lf 8120639529) (lf 139104127639725) (lf 131956831289446)) (node (lf 5838659603) (lf 118211393151111) (lf 16980598971) (lf 5838659603)) (node (lf 1035927981128999046) (lf 696403) (lf 3359031) (lf 1035927981128999046)) (node (lf 3288719401) (lf 1892455) (lf 3457393) (lf 3288719401))) (node (node (lf 13624270987) (lf 138001394393267) (lf 13577312604388730732592) (lf 13624270987)) (node (lf 1261056277933637640) (lf 5302231115) (lf 139104664395965) (lf 1261056277933637640)) (node (lf 58827831894059) (lf 16443482325) (lf 3227973) (lf 58827831894059)) (node (lf 32439284424723) (lf 62129454243913) (lf 3187075) (lf 32439284424723))) (node (node (lf 11745222795) (lf 8389107765) (lf 203417436438578) (lf 11745222795)) (node (lf 1269911) (lf 15906513101) (lf 1729453183732744304) (lf 1269911)) (node (lf 1053944578930204810) (lf 999917328870719638) (lf 3473751) (lf 1053944578930204810)) (node (lf 7852171285) (lf 1117020816129196200) (lf 1425454) (lf 7852171285))) (node (node (lf 12013707411) (lf 12617973936) (lf 70926621024313) (lf 12013707411)) (node (lf 56628540153895) (lf 8191291231262545068174) (lf 3473689) (lf 56628540153895)) (node (lf 34637770743847) (lf 8389369941) (lf 3178857) (lf 34637770743847)) (node (lf 11437260579116744491030) (lf 1126029664987136170) (lf 1687630) (lf 11437260579116744491030))))) (node (node (node (node (lf 1204359) (lf 828762948696850582) (lf 68727060930667) (lf 1753174)) (node (lf 12013756563) (lf 14228750536) (lf 13872528070709319761976) (lf 12013756563)) (node (lf 100617059377319) (lf 62127843434573) (lf 3260709) (lf 100617059377319)) (node (lf 97318524510375) (lf 1826911) (lf 3441003) (lf 97318524510375))) (node (node (lf 598025) (lf 136901614297257) (lf 1080994218401956012) (lf 138554572243056)) (node (lf 12282159251) (lf 1035945575462789254) (lf 68727329366109) (lf 12282159251)) (node (lf 11879653543) (lf 118211795902611) (lf 3522871) (lf 11879653543)) (node (lf 132503030849709) (lf 1612345298024710182) (lf 3424627) (lf 132503030849709))) (node (node (lf 106507) (lf 138001260109979) (lf 132507057660081) (lf 106507)) (node (lf 221195) (lf 129206509478091) (lf 1139548160517701820) (lf 221195)) (node (lf 96218878664843) (lf 12617996333166656897094) (lf 3490121) (lf 96218878664843)) (node (lf 100617462112403) (lf 66528037642281) (lf 3473789) (lf 100617462112403))) (node (node (lf 113811198697607) (lf 139100906021045) (lf 8389566549) (lf 113811198697607)) (node (lf 1826959) (lf 1695823) (lf 3350935) (lf 1826959)) (node (lf 7315267629) (lf 136903762043093) (lf 3440987) (lf 7315267629)) (node (lf 12416622741) (lf 58830516477995) (lf 128655075131446) (lf 12416622741)))) (node (node (node (lf 1543626759) (lf 100617260679318) (lf 68727060930637) (lf 136353804124246)) (node (lf 172051) (lf 56630151012359) (lf 136904835801273) (lf 172051)) (node (lf 100617059360903) (lf 132505178595533) (lf 3309867) (lf 100617059360903)) (node (lf 792729753094504590) (lf 14967038159) (lf 3178861) (lf 792729753094504590))) (node (node (lf 2885902347) (lf 1531963) (lf 70926084186217) (lf 2885902347)) (node (lf 14429642887) (lf 14027399367) (lf 14020102025498287898684) (lf 14429642887)) (node (lf 15637815465) (lf 5704933397) (lf 3473723) (lf 15637815465)) (node (lf 16174686381) (lf 127558852821190) (lf 3342709) (lf 16174686381))) (node (node (lf 13691617421) (lf 1126003273486450842) (lf 132506990543024) (lf 13691617421)) (node (lf 12550627475) (lf 128656552321162) (lf 778303) (lf 12550627475)) (node (lf 102816082649227) (lf 119311441748167) (lf 3440975) (lf 102816082649227)) (node (lf 102266796671155) (lf 132506789404841) (lf 3441023) (lf 102266796671155))) (node (node (lf 1225023082331226120) (lf 1135011022429913260) (lf 139104933028021) (lf 1225023082331226120)) (node (lf 1417385) (lf 12322848423588720590862) (lf 3514795) (lf 1417385)) (node (lf 12685025453) (lf 5570650139) (lf 3514795) (lf 12685025453)) (node (lf 9002857885867424759956) (lf 1630361895557480490) (lf 117660227125306) (lf 9002857885867424759956)))) (node (node (node (lf 11208351879) (lf 3825655849) (lf 132507057873101) (lf 2031736)) (node (lf 14228553877) (lf 127007486189767) (lf 136904768684216) (lf 14228553877)) (node (lf 819750800968704134) (lf 131955422757064) (lf 3457327) (lf 819750800968704134)) (node (lf 96218677297294) (lf 7181492323) (lf 3375473) (lf 96218677297294))) (node (node (lf 13624254603) (lf 11584834533905444192282) (lf 70926084153425) (lf 13624254603)) (node (lf 3825393673) (lf 15638077641) (lf 139105067049149) (lf 3825393673)) (node (lf 58827026571307) (lf 14832836821) (lf 3547567) (lf 58827026571307)) (node (lf 3691421747) (lf 127008761233574) (lf 3424633) (lf 3691421747))) (node (node (lf 3154239495) (lf 4094124085) (lf 7852417075) (lf 3154239495)) (node (lf 6241624077) (lf 14832738507) (lf 8658067577) (lf 6241624077)) (node (lf 837765199746654346) (lf 999917878962176198) (lf 3359063) (lf 837765199746654346)) (node (lf 1482805) (lf 136905372803241) (lf 3277185) (lf 1482805))) (node (node (lf 82814444134824463330082835) (lf 1548473) (lf 138554908508340) (lf 82814444134824463330082835)) (node (lf 1368103) (lf 114912858267791) (lf 3522833) (lf 1368103)) (node (lf 15906218125) (lf 1558297153620230170) (lf 3457383) (lf 15906218125)) (node (lf 11437260579666835947558) (lf 138004481728683) (lf 131953878499386) (lf 11437260579666835947558)))) (node (node (node (lf 13356032135) (lf 12416639157) (lf 139104396091597) (lf 136354877866086)) (node (lf 3691175943) (lf 127007486173319) (lf 16846250171) (lf 3691175943)) (node (lf 1035927981531652230) (lf 5704933395) (lf 3408183) (lf 1035927981531652230)) (node (lf 62125695688745) (lf 57731273252903) (lf 3482023) (lf 62125695688745))) (node (node (lf 11476885643) (lf 103916399583387) (lf 13577380161132188794928) (lf 11476885643)) (node (lf 1269787) (lf 7181279307) (lf 139104127525053) (lf 1269787)) (node (lf 58827026554891) (lf 14832803989) (lf 3293509) (lf 58827026554891)) (node (lf 3959873587) (lf 62129454243881) (lf 3219847) (lf 3959873587))) (node (node (lf 13892706443) (lf 8389107757) (lf 203416228479026) (lf 13892706443)) (node (lf 1269903) (lf 14027432077) (lf 3162371) (lf 1269903)) (node (lf 1053944579064422538) (lf 1777753) (lf 3490135) (lf 1053944579064422538)) (node (lf 12416622771) (lf 1117024664621220008) (lf 102266795671606) (lf 12416622771))) (node (node (lf 14161191059) (lf 178126521466952) (lf 70926620893241) (lf 14161191059)) (node (lf 30239724199943) (lf 999913480378728590) (lf 3490073) (lf 30239724199943)) (node (lf 11142112670088899674150) (lf 8389369933) (lf 3309929) (lf 11142112670088899674150)) (node (lf 101717107957927) (lf 1062978719843958954) (lf 126457662455886) (lf 101717107957927))))) (node (node (node (node (lf 1204363) (lf 101167352135846) (lf 62129722712141) (lf 126458199326806)) (node (lf 14161240211) (lf 1630279) (lf 136905641238745) (lf 14161240211)) (node (lf 127005338443943) (lf 7583965263) (lf 3309861) (lf 127005338443943)) (node (lf 97318524510351) (lf 778327) (lf 3457387) (lf 97318524510351))) (node (node (lf 13423149193) (lf 16711622837) (lf 1135037413930401964) (lf 138555109113976)) (node (lf 14429642899) (lf 7047028807) (lf 14020102025498824900700) (lf 14429642899)) (node (lf 12416524455) (lf 14228807826) (lf 3359035) (lf 12416524455)) (node (lf 11879702697) (lf 128108608643239) (lf 3473779) (lf 11879702697))) (node (node (lf 368653) (lf 138001260044443) (lf 132506789224625) (lf 368653)) (node (lf 483355) (lf 113813212455051) (lf 1139544861982818492) (lf 483355)) (node (lf 129204361732267) (lf 12617996333166656897046) (lf 3539273) (lf 129204361732267)) (node (lf 102816485367955) (lf 13282196226605859799080) (lf 3359103) (lf 102816485367955))) (node (node (lf 13892968591) (lf 139100906021037) (lf 8389566517) (lf 13892968591)) (node (lf 10403111055) (lf 44535523139655) (lf 3416479) (lf 10403111055)) (node (lf 11879686315) (lf 136903762043081) (lf 3473755) (lf 11879686315)) (node (lf 16443187381) (lf 1630362445917470794) (lf 131953610063926) (lf 16443187381)))) (node (node (node (lf 4764852231) (lf 1515577) (lf 68727060930605) (lf 1884262)) (node (lf 434197) (lf 56630687883271) (lf 136905574121688) (lf 434197)) (node (lf 127005875364007) (lf 132505178595529) (lf 3359023) (lf 127005875364007)) (node (lf 96768768688294) (lf 1827031) (lf 3244397) (lf 96768768688294))) (node (node (lf 5033517067) (lf 11584834534455804051498) (lf 62129722695761) (lf 5033517067)) (node (lf 14429905047) (lf 14564270279) (lf 139105067245757) (lf 14429905047)) (node (lf 15637881001) (lf 14564368595) (lf 3506491) (lf 15637881001)) (node (lf 16174686377) (lf 127558852821158) (lf 3252619) (lf 16174686377))) (node (node (lf 1171471) (lf 1126003273486385306) (lf 132506722107568) (lf 1171471)) (node (lf 12550627467) (lf 1679437) (lf 210015311609918) (lf 12550627467)) (node (lf 129205167055019) (lf 119311441748119) (lf 3457359) (lf 129205167055019)) (node (lf 100067639189650) (lf 136904835915977) (lf 3473791) (lf 100067639189650))) (node (node (lf 1204243) (lf 4228341815) (lf 136905641074869) (lf 1204243)) (node (lf 1482921) (lf 12322848423038629232654) (lf 3547567) (lf 1482921)) (node (lf 11879686285) (lf 1558297154291384394) (lf 3359079) (lf 11879686285)) (node (lf 1499191) (lf 130307900334251) (lf 1523770) (lf 1499191)))) (node (node (node (lf 13355835527) (lf 8120639543) (lf 132507057873069) (lf 2064508)) (node (lf 1237015) (lf 127008023060679) (lf 1121530463204868280) (lf 1237015)) (node (lf 1035927981531660455) (lf 1728595) (lf 3506479) (lf 1035927981531660455)) (node (lf 1450033) (lf 1884387) (lf 3408241) (lf 1450033))) (node (node (lf 10403045515) (lf 103916399648939) (lf 13577380161132188991568) (lf 10403045515)) (node (lf 1261038683465875464) (lf 15638143177) (lf 139104664527069) (lf 1261038683465875464)) (node (lf 58827831877675) (lf 16443449557) (lf 3178821) (lf 58827831877675)) (node (lf 3959857203) (lf 1908841) (lf 3449251) (lf 3959857203))) (node (node (lf 5301723143) (lf 4094124077) (lf 203417436569682) (lf 5301723143)) (node (lf 1279072875734843412) (lf 15906480331) (lf 8658067569) (lf 1279072875734843412)) (node (lf 1053944579064430763) (lf 999917878962176150) (lf 3408215) (lf 1053944579064430763)) (node (lf 7852204085) (lf 136904835670185) (lf 100067235512366) (lf 7852204085))) (node (node (lf 10134659219) (lf 1548465) (lf 2039929) (lf 10134659219)) (node (lf 30239724216359) (lf 113813078204559) (lf 3391763) (lf 30239724216359)) (node (lf 8707709976289488486540) (lf 1810525) (lf 3506535) (lf 8707709976289488486540)) (node (lf 11437260579666835947542) (lf 138004481532075) (lf 136351925076026) (lf 11437260579666835947542)))) (node (node (node (lf 7305658333200028598407) (lf 136901614297269) (lf 139104396091565) (lf 131957099724906)) (node (lf 5838659591) (lf 127008023044231) (lf 138555311341754) (lf 5838659591)) (node (lf 1384489) (lf 712787) (lf 3424567) (lf 1384489)) (node (lf 7583703087) (lf 1612345848116297798) (lf 3539313) (lf 7583703087))) (node (node (lf 13624369291) (lf 138001394393259) (lf 13577380161131920359472) (lf 13624369291)) (node (lf 3959644179) (lf 7181295691) (lf 1139548161054703836) (lf 3959644179)) (node (lf 58827831861259) (lf 9003002018649834406036) (lf 3342661) (lf 58827831861259)) (node (lf 3691405331) (lf 66527500755017) (lf 3375485) (lf 3691405331))) (node (node (lf 113811198697611) (lf 12685107381) (lf 2007157) (lf 113811198697611)) (node (lf 1826971) (lf 15906611405) (lf 3187075) (lf 1826971)) (node (lf 1417261) (lf 8120901719) (lf 3539287) (lf 1417261)) (node (lf 12685058227) (lf 59930565173323) (lf 113261912113206) (lf 12685058227))) (node (node (lf 10403111059) (lf 1679561) (lf 13872528070710125199448) (lf 10403111059)) (node (lf 56628540203047) (lf 999913480378695822) (lf 3522841) (lf 56628540203047)) (node (lf 11142112670088899674126) (lf 14832795852) (lf 3342697) (lf 11142112670088899674126)) (node (lf 101717107957911) (lf 1126029664986939562) (lf 128656685744206) (lf 101717107957911))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa12314c19f0bb5 0xc0c17e462b8566 0xc0415682fc8c5b 0x18c62e4856e8c5f) (w 0x15cc319c5b70a25 0x183c1dc86148c6b 0x18e62db85b48c6f 0x16d62da85b70b31)) (q (w 0x143a31dc2b306d5 0xee423f450f8b92 0x13c42e384ce8c7b 0x19062e485b08c7f) (w 0x16c2321c5c90b8d 0x172429346458c62 0x191e27585748a4f 0x49c1044649874a))) (q (q (w 0x190e32185b08c97 0x16c4240464d899e 0x1946320851a8c9f 0xf72329c20f0411) (w 0xb4c31546558252 0x165232cc2ff0caf 0x171e2e3865b8b92 0x652279c56d09e5)) (q (w 0x3fc0be465d829e 0x19862e884ce8cbf 0x64a331c2870601 0xe1c302466580ce) (w 0x196632c83008ccf 0x3a2334c13b02fd 0xea41ed466b815e 0xb1c17c466d8562)))) (q (q (q (w 0x112a337c4d1061a 0x10e2338c44f05b6 0xd620cec19d078a 0x15ba339c2ad0566) (w 0xc34142456f8cb6 0xffa33ac2ad0546 0x130233bc1910076 0x112a33cc16902d6)) (q (w 0xcbc32b467b8792 0x19fe20983f88cfb 0x175e2eb80670bbd 0x15422a7c59d0a9d) (w 0x1a0628b85518ada 0x1582341c4e90a3d 0x13b429745618b92 0x1a1e2e185288d0b))) (q (q (w 0x16fa342c6850ad1 0x139429f46898ac2 0x133a345c50904fa 0x13ac28a45cd8b9a) (w 0x2402e85fa8d1b 0x1a4603385da8d1f 0x172428d46938bf6 0x194632881f88d2b)) (q (w 0x1562276c4ed0a45 0x17242aa45598b6e 0x173a34bc5b10aab 0x145626785150b3a) (w 0x13bc28c46998302 0x1a6e2ac854c8a33 0x7ea34ec1450321 0x170c2e0469f837a))))) (q (q (q (q (w 0x1a8e0d180f28d43 0x9f2352c0670321 0x139428446a78a6e 0x168c22d44e581d6) (w 0xdc0ca44e789ce 0x1aa624d84d28a13 0x98413d81670495 0x1ab6131824c8d57)) (q (w 0x1abe126803d0495 0x1ac6131849b049d 0x1ace2ed814d0011 0x176602e805b0bb1) (w 0x33c35ac05b01d1 0x1ae606680088d6f 0xe4407446bb819e 0x6ac13d46bd80ce))) (q (q (w 0x1b06343851c8d7f 0x8c2361c1fb0462 0x17242a446c5837a 0x1b262e185628d8f) (w 0x1b361b886cb8aae 0x1852367c4d50c29 0x191c2ad46d189b2 0xd2436ac3a30da7)) (q (w 0x18ce319851e8daf 0x16dc2a646d98302 0x1b7608781948db7 0xbfc17e82a50082) (w 0x5340ca46df80be 0x1b8e1dc83a28dc3 0x13440a68509049d 0x1b961ca86108a13)))) (q (q (q (w 0x17c373c14d0321 0x112c15a83da8dd3 0x7840e846eb889a 0x4140d381928ddb) (w 0x17462b685d08ddf 0x92a378c6d10c25 0x822379c25f0386 0xadc22746f58392)) (q (w 0xb4c18a46f78566 0x1be617f83010566 0x185a2cdc4eb0b35 0x5cc1ff46fb86f2) (w 0xa0c18a46fd82d2 0x17242c046ff8502 0x1212381c5b10e03 0x16d631b84370b6a))) (q (q (w 0x1c1607680f10455 0x14ac383c5b70b49 0x1c2e16982cc8e13 0x16822c0c65b0b01) (w 0x100c22545a18b92 0x112c16d84268b93 0x1184255470d889e 0x1c4600280d08e1f)) (q (w 0x165200fc29b003d 0x170c28e47138b42 0x121238bc5a30e2b 0x16041f547198b62) (w 0xc0c17f4581887a 0x7740f1824c8e37 0x129c35085b28e3b 0x198e15c86628e3f)))))) (q (q (q (q (q (w 0x17ea390c6330305 0x16ec26e47238712 0x3ac00085030e4b 0x1ca609a813d0e4f) (w 0x16c2395c5c30b45 0x1c5c0fd472d8b42 0x15c2397c4cd08b2 0x1852398c5a30b86)) (q (w 0x118430b4733842e 0x137c26e80008e6b 0x137e15682a489bb 0x165a39bc6870ae1) (w 0x6c17f47398d42 0x1cf6230845a8e77 0x7ea39fc1bd045d 0x1d060de822f0d82))) (q (q (w 0x137e18084df05f9 0x13ac2c3839507d9 0x59c0ad47438a5a 0x1d1e2e185108e8b) (w 0x1d140c945298a52 0x6f40fb4745832a 0x1d2e136827a8e93 0x3b4077874d835e)) (q (w 0x1d4618782848e9f 0x13343a9c1bd0469 0x1d5e07f81828eab 0x16fa277c4ef0a61) (w 0x1d6611885318a4e 0x10023adc4eb0a41 0x12aa3aec03d007e 0x6f437d82590eb2)))) (q (q (q (w 0x133426486bb0bde 0xc423acc0bd0c2e 0x1d7e225844d056a 0xfea3b0c3b90909) (w 0x196c2a447638826 0x1d960a781908cb7 0x1d9e22f82530985 0x11723b4c6c103e9)) (q (w 0x13343ab47138e26 0x1dae19b84728eaf 0x161a2d1c7470b45 0x5b40c8476d8b3a) (w 0x4940c8476f82d2 0x1d1401e81948ee3 0x1d6e3ad85748ee7 0x1dd626683a503ea))) (q (q (w 0x4ec1d287370ea9 0x160a3bbc39501fe 0x1dee28e87798b86 0x10923bec22104f5) (w 0x16dc2c2477f888a 0x13bc11745a58b4a 0x160e3a385828f03 0x1c8c17280630d1d)) (q (w 0x1e0e07f81f48e8f 0x13123c2c0cd0bdd 0x118430147878676 0x1e2e13184c28f13) (w 0x7e23b0c4c90ec1 0x1014256478d81ea 0x1e4600c80e88f1f 0x22c0f283390129))))) (q (q (q (q (w 0x1e561c280e88f27 0xd5c3cbc2af0545 0x14193479986b6 0x1e76202843c8f37) (w 0xe922dbc5b70ae5 0x192c08c479f8c6a 0x1e8614c83008c97 0xd6a328c6510901)) (q (w 0xa123d1c019003a 0x19cc1ab87a5866a 0x19c17e47a785b2 0x1eae2d1845c8f53) (w 0xd622a4c6410a91 0xf8421c46418cfa 0xf6a1f0c17d0742 0x19f6224844d025a))) (q (q (w 0xd6a3d6c03f0599 0x18cc0be47af8536 0x1ece15782848f63 0x120a3dac38509a5) (w 0x158a3dbc4570e5a 0x79c23a45638e2a 0x120a38ac48f092a 0x7da3dcc46106be)) (q (w 0xbc41aa47bb8d82 0xe8c3ad81f88f7b 0xedc22f848e8eb7 0x16542df8439094e) (w 0x15d41f047bf8992 0x13a427585950a26 0x146c28f852109e2 0x132410b83b903f2)))) (q (q (q (w 0xf621f0c0ff099a 0x13a62478493025e 0x132421f856f0745 0x13c60a8819489d7) (w 0x83228dc0670601 0x6f43dd451f8c96 0x14da2bac4cd0eaa 0x14de13e80010e4a)) (q (w 0x24404680250042 0xc9a325c0b90176 0x1eee1ac8725865e 0xedc24847c186b6) (w 0x1f16130824e8f87 0x7ea345c68b01d5 0xabc15047b18f62 0xe0414183828f8f))) (q (q (w 0xe0e01f83008703 0x8221d5c3ab072d 0x190c24147c9838a 0x1f2e2308643899e) (w 0xdbc3e6c6c90b95 0x158c0fb47cf899e 0x9bc18f81bd06e2 0xaec16085368fa3)) (q (w 0xb060d7844a8577 0x113a3e9c40507cd 0x16742b347d58792 0xafc1f6836f0b0e) (w 0x112c21082848b0f 0xb6c1fe44218dee 0x16761598657050a 0x1f5e0f081e90495))))))) (q (q (q (q (q (q (w 0x1f661c6829906b5 0xbf23b8c7710329 0x15723edc03f006e 0x462276c1f709da) (w 0x17442ae47dd824a 0x172c26745d1899e 0x17042e185ca8fbf 0x172e25385c1899e)) (q (w 0x12a229fc53f04f9 0x15b42ae47e18b7e 0x1f8e27785d28abb 0x12b23f2c4cf046a) (w 0x14d429245318a62 0x133c0fb85d30a4b 0x1fa605082170fcf 0x1fae1aa801b06ad))) (q (q (w 0x1fb617e801705f1 0x9ea3f7c2590461 0xa8c1aa47f1835e 0x1fb415247f38fd6) (w 0x193431e47ed85f2 0x82400c81188c7b 0x171c26747f5840e 0x1fde1dc839e8b8f)) (q (w 0xeba3fcc12b0415 0x9f23fdc3d10216 0x1ce4253453b8a76 0xebc00e82a08ffb) (w 0xa741da47ff875a 0xeb432a83b49003 0x1fb616287ec8cab 0x22a401c12907b1)))) (q (q (q (w 0x14f413e41eb83d6 0x15a62b685688a7b 0x1f8e11887e3099d 0x9ea2b9c6db0ae5) (w 0x1f341b846db84a6 0x4bc13d47cd899e 0x201e14c8354900b 0xbb2404c3c90891)) (q (w 0x88c249480b850e 0x1ea61c887a8901b 0x1eba28dc3910a35 0x16c27847af871a) (w 0x67626c819c89e3 0x1b0a407c38f01d1 0x138400046c384de 0x6271800089c3))) (q (q (w 0x1d2271c4f900e9 0x140c075407589ee 0x13e628280ea89ef 0x9f2075c50701d5) (w 0x1514155427d8a72 0xaae2a382aa8a07 0x133a282c5d3099d 0x175426d44cf8b9e)) (q (w 0x1d62e1807489b7 0x140227ec56d09f9 0x15b427145018ada 0x140e2b6850289c7) (w 0x13fa27ac53509e9 0x16ec2a044ff8a6a 0x142e2dd850a8a0f 0x14ea13ec5bd04f9))))) (q (q (q (q (w 0x164c27c45358b5e 0x13862b584e089f3 0x229cc56b0a79 0x4a433640018a66) (w 0x14ee16d877e8a67 0x1f4229ec0030dbd 0x7b40794541870e 0x151e14382f88a8b)) (q (w 0x152a2b5c01d0011 0x31c3f7456d8d92 0x16be16f844c8b27 0xefe1df83c10d15) (w 0x5622ddc03d02b1 0x16f6128824d02d2 0xd1a2e1c5c70879 0xdd22e7c4830d2e))) (q (q (w 0xec16645d38d96 0x109a01dc2ff05f2 0x1756224844f02e2 0x31c256868906e5) (w 0x12a2336c25906f2 0x1b7e21e86978e72 0x194a3bfc0af06b1 0x98c26246538366)) (q (w 0x1fbe10786da8fa3 0x81a2e1c4050b85 0x29c0044811824a 0x15c14682ec9027) (w 0x205e19182ba902b 0xdc240cc56d06dd 0x1b2c1a3481b8d12 0x2842e7481d86e2)))) (q (q (q (w 0x92c06681ce8b9f 0x15a42bb481f849e 0xafc145839f06de 0x208e11480f29043) (w 0x206c2554825844e 0x129a40dc259018e 0x1a841b7845707be 0x209e2a782ee87bf)) (q (w 0xdc2414c0c70f99 0x20ae255859308aa 0x22416c4550955 0x20c6055882f814a) (w 0x173a419c0150011 0x14e42be45cf842e 0x20d639584568afb 0x1dfa41bc69b0689))) (q (q (w 0x1db42ad477f850e 0xe541a283e71073 0x20ee18f82bf0516 0x1a2a40dc3791035) (w 0x10da206c40f081a 0xf243ff440f8b8e 0x20f618b83568b8f 0x20aa41fc4170895)) (q (w 0x11ca415c379018e 0x13fc325484183d2 0x192e15f87ce89ff 0x1f3e25f88410989) (w 0x134a420c2d507f1 0x13942c84843871e 0x211620284a68b23 0x211e143831706a9)))))) (q (q (q (q (q (w 0xd641aa8083064d 0x212e24e84d29093 0x112a426c2970759 0x2427c44d056a) (w 0xbb4174802b001a 0x15fe272857e8003 0xeba422c4611089 0x73a428c3b50562)) (q (w 0x944127885383be 0x215e042820890ab 0x16ea42cc28b0689 0x93a42dc24d02ce) (w 0x212242ec2610296 0x2122156c281055a 0x175214bc281052e 0x172242fc27f0796))) (q (q (w 0x117c2484861832e 0x2196111827a90c7 0xebc1d6801d0229 0x82c0ee81d090cf) (w 0x2ac0898869841a 0x21b61ae849290d7 0x3a41ac804f1015 0xd9c1b282849017)) (q (w 0x21c61e783ac90df 0x1ffa426c3cf1099 0x18aa439c3ad055e 0x1c52315c33505b2) (w 0x124a43ac28107a6 0x87c248487788ea 0x994261487988da 0xad438a487b88da)))) (q (q (q (w 0x142c0a0487d8502 0x1c1c22b450b89ee 0x724106487f8b9a 0x220e1db83a29103) (w 0x134a442c1e908e9 0x89424a48878932 0x222e23680f29113 0x205a446c453094d)) (q (w 0xc7c42c48178636 0x217a2e8c5d110b3 0x5cc261485f8566 0x2246323839e911f) (w 0x9ea449c41f0981 0xae42a3489584c2 0x20ae12c882a8a8f 0x15841a2854706dd))) (q (q (w 0x105414245478aaa 0x226614c83ac912f 0x124a44dc16b02a9 0x11ac274489d88de) (w 0xf2408c489f8502 0x106c26048a187aa 0x2296040824c9147 0x119e23381b508b1)) (q (w 0x2122453c6ff1091 0xbf2454c2810526 0x9f42a148ab8072 0x9ac13480f284fb) (w 0x22b6140837e8a87 0x3ee1e080fb0741 0x4521e0c31f0a8d 0xb543d24547802a))))) (q (q (q (q (w 0x22be16482fc8f4b 0xbe2458c2d70891 0xc343a848b3858a 0x1fb613f87ec916b) (w 0x72a45bc2930075 0x22c42ea41cb83be 0x22e61e682c09163 0xe341ac8083100d)) (q (w 0x4941d948bb8532 0x21c03f87d8917b 0xeb415b8654917f 0x230e2ae85a89183) (w 0x2316141841d0f9d 0x452438c29510e1 0xb5c17c48c7824a 0x232e14184249193))) (q (q (w 0xd12466c31f068d 0xc7c2e748cf863e 0x1b2c1a545cf88c2 0x172a468c31f06de) (w 0x1a1411948d38806 0x23560d982068d0b 0x9ea46bc46d0925 0x11b424848d9904a)) (q (w 0x23762a8858891b7 0x150241ac8350aad 0xf241d648df8142 0x238e114849491c3) (w 0x9ea472c1710981 0xcdc23a48e7832e 0x1242475c49111d3 0x2940e848ed83d2)))) (q (q (q (w 0x1b7a477c2070416 0x3c40d846df8996 0x31c1b848f181de 0x64041800891e7) (w 0x23de0a6824e91eb 0x196247cc14f04a1 0x1ebc14d8359065e 0xf0c1e2840c91f7)) (q (w 0x93c0ef82508787 0x540c488c6878b 0x12740a7824e918f 0x23fe223819291fb) (w 0x6940c843a7874e 0x1dc408d81949203 0x24160ef84c29207 0x1b36467831f0d99))) (q (q (w 0x134a483c15b031d 0x242e226890987e2 0xbfa486c63908fd 0x174c42c490f80ce) (w 0x1b2c1a245d3863e 0xb5c165491186ea 0xe8a489c40107f6 0x46a322c4850c8a)) (q (w 0x41c0c749158252 0x93c042824a922f 0xba416884369233 0x16542bb8551060a) (w 0x3d40ca43058c62 0x246e1cc83b4886f 0x116248ec5b70741 0x100c1f4491f837a)))))))) (q (q (q (q (q (q (q (w 0x248e0f081ce9243 0x83c22b871703f1 0x1c5e247849508be 0x23d61aa88f506b1) (w 0x249607681a50dd5 0x185a493c51902fd 0x19c418849298fa6 0xc42496c44f1257)) (q (w 0x19c391492f85a6 0xa6c3dd87ae9263 0x3a43c280cf0012 0xa5c16383149267) (w 0xa6437c851b05fe 0x1acc37489030356 0x2bc05680a70012 0x17bc3918179070a))) (q (q (w 0x199c49986671262 0x17bc3918931070a 0x1ba604080088d67 0x56a499c0ad0ccd) (w 0x1d14481811b01da 0x24de481803d126b 0x1c2e28d870b05fd 0x24e6141822306d5)) (q (w 0x112c49dc16b01e5 0x184c0d5821d0322 0xe9431885b10ec2 0x21bc30a8533072a) (w 0xa1c07a89311272 0x1c8c14c860f0526 0xd7410781050cce 0x214043820906ae)))) (q (q (q (w 0xa6c14c8009126e 0x1acc11687230e16 0xe1449880e90cce 0x1bb424849378c22) (w 0x13ac31b82790412 0x24f60cb861307b2 0xa6408d860f0356 0x146c0c88771050e)) (q (w 0xfc01e83030ce6 0x24dc00180070fb6 0x1acc116872301ea 0xe1449880e90cce) (w 0x3a4359822d0ee6 0xff249bc931070a 0xc0c49e83ab088a 0x46c307828701ea))) (q (q (w 0x146c0c887710532 0xfc01e84f10ce6 0x1c8c00180070fb6 0x3a433386b3045a) (w 0xeae49b83851262 0x21448182790411 0x199c3918009117e 0x6441d5838501d2)) (q (w 0x190417f44459262 0xa6c3d7851b127b 0x1bfc48482c0927f 0x24243754941870a) (w 0xd9429986ff1282 0x2442064909870a 0x12b41de83bb03b6 0x16fc1d180d70956))))) (q (q (q (q (w 0x14bc29386470a02 0x1bec12c82330a5a 0xe1426984990c2e 0x19d430984cd0992) (w 0x24dc05e86b31212 0x11140c2813101ea 0xa1c1ab88bf0c1e 0x24fc004808706b6)) (q (w 0xe1449880e90756 0x134a048c6670e46 0x111404882fd07ee 0x1c8c333893f126e) (w 0x1512048c3851262 0x117c0d3827704f2 0x178426984990eb2 0x21403c8167041a))) (q (q (w 0x2440048193032a 0x3a449b83ab127e 0x199c3918931070a 0x125439985748123) (w 0x69c0d5827907b2 0x2bc2f08097018e 0xd4414982990262 0x6540c980410a36)) (q (w 0x24cc33380a70012 0x24c439186b30122 0xbfc37c88a683b7 0x64448181ab0532) (w 0x147434387550262 0x13341c281bd03f6 0x24c43918933012e 0x199c04880af0bc2)))) (q (q (q (w 0x1acc06381db01ea 0x76e087820a8123 0x24d416689390411 0x240a1d5c29307ee) (w 0xbfc17e82990082 0xed409481148777 0x6f40fa4115875a 0x111609d8610881b)) (q (w 0x184a255c4cd0d89 0xcbc1ac45278c6e 0x17ba2a2c29b0f5e 0x1da41184575888a) (w 0x1d56294822e8d67 0x1d66200889b07f1 0xed236cc6d903f5 0xf6424847698532))) (q (q (w 0x229e14c81149137 0x49c484c1d10411 0x24c6434811901de 0x12aa499c0910c51) (w 0xff42f084030a62 0x1bec12c83971262 0x24426488870c2e 0xfc01e80db017a)) (q (w 0x241c280cf0bde 0x24c43bb85e08957 0x2442ed80db017a 0x3e439345318bde) (w 0x14c430849358202 0x183c18082870956 0x2401f80cf0f42 0x1ddc30744ab870a)))))) (q (q (q (q (q (w 0x7d2298c0910bb6 0x140434180d70166 0x164c361852f0a56 0x13341bc8259037a) (w 0x2442ed80ff017a 0x2cc44386168167 0x2f42f085310c22 0xa1c048851f0c1e)) (q (w 0x21c06d838506b6 0x12ac45f8785010a 0x130416f837e8167 0x15143cd44ab8986) (w 0xe1406d80b30f5e 0x14c60de845a8167 0x1ccc31b84610ca1 0xe6c26684c90c2a))) (q (q (w 0x194604885db01fe 0xc0c1a882b905f5 0xe543ce87bf0fa6 0xbee2648385080a) (w 0xff416e81750099 0x184416482fd0086 0x5f4098839705f6 0x1a542cd868d0eda)) (q (w 0xe6c26683850a42 0x2442ed80ff1266 0x25c05785e10ca2 0x15439441758166) (w 0xb76266817d0302 0x143c3bc859505f5 0x212c30882dd0a22 0xe140de81bf0bde)))) (q (q (q (w 0x2442ed80ff1266 0x25c05785e10ca2 0x7e40fd82150422 0x242f080ff02ea) (w 0x25c05380af015a 0x3a404885db099a 0x185c05983850df6 0xbee059879482eb)) (q (w 0xedc22f86970871 0x1962287c4950926 0xff2328c35106ca 0x9f41484697872e) (w 0xb6418a427d80aa 0x2cc33585e08eef 0xf8430a4785870a 0x227c19343e19266))) (q (q (w 0x146416e4795869e 0xef42bc81b5037e 0x117c27583a50e5e 0x22a41aa84e9050e) (w 0x3fc1cd842b070a 0x29c3ca8097072a 0x5f216ec39b0856 0x18b416e44e98a32)) (q (w 0xb1c1c281750f0a 0x194444f88a9050a 0xe6c215838507c2 0x1e1404b819f02ea) (w 0xf86443861085bb 0x176c0ba838505ba 0x29c05680090122 0x5d6059838501d2))))) (q (q (q (q (w 0x2416ec2c90731 0x19ac0568115014e 0x1e8404882990166 0x13ae1c281750c1e) (w 0x1f62316c0910bb5 0x1e8417f84eb0c82 0xe140ba860f0532 0x1e8449e87d882eb)) (q (w 0x19bc3a844eb8532 0xb1c17e464185fe 0xa641498675050a 0x149434f46418c82) (w 0x3fc328c3a30af2 0x133414382990c1e 0xe14059866b0bc2 0xedc17d80970c5a))) (q (q (w 0x94c3a1822e8cdf 0x45426381bd0c1e 0x18441cc849f0276 0xb2422083330662) (w 0xc0417f83550572 0x244266822d0cde 0x18b4059866b0bc2 0x29c00484d30c82)) (q (w 0x5d430982fb015a 0x6b444a466f870a 0x124c23780f30ceb 0x7e4107873307aa) (w 0xe541d086470a42 0xe64453860f01fe 0x19bc2f7849d0c22 0x178404884cd076e)))) (q (q (q (w 0x25c31680b30cd6 0x29c00484d30c82 0x5d430982fb015a 0x1254399466f870a) (w 0x6f42c9469f841e 0x212c24c85ef0c2e 0xe1426984cd0dca 0x191c34383a50e87)) (q (w 0x3fc0fc85210a3a 0x201c1aa860f050e 0x25c31684cd0666 0x29c00484d30c82) (w 0x19bc34f81750c26 0x19ac2f082fb015a 0x1cd23a8c0b3070a 0xae41f647358932))) (q (q (w 0x17bc143813b0602 0x185c1ca849b074a 0xe6444c84610c1e 0x1e16308862d070a) (w 0x3fc30782990765 0x229a3cac62d01ea 0x115a16ec7a105ba 0xa1c1aa83170f0a)) (q (w 0x123c30a86e5074a 0x14843b686470ea2 0x1e540fc851d0e56 0x19bc34f84cd012e) (w 0x134c16e860f0bc2 0xbec05680a70012 0xe1404880b30cd6 0x6f43a1872e8f37))))))) (q (q (q (q (q (q (w 0x1e6c42587350bde 0x147434382dd0c1e 0x123c30a879503f2 0x1334337869f0ea2) (w 0x2cc33585e10122 0x29c00484d3012e 0xb761c282fb015a 0x120c24283b70f09)) (q (w 0x1a54323876d0b62 0x132407f81f90a42 0xd7404b862d099a 0x19041b28615042e) (w 0x2cc33585e109a6 0x29c00483010592 0xbec16e8351015a 0x5d60ba8613070a))) (q (q (w 0x5d43078399114d 0xb741a883010592 0xe14059866b0122 0xbec05680a70012) (w 0xadc15883588167 0xb7602c818082eb 0x1c8a17dc4bb1109 0x5c3cb40b38166)) (q (w 0x21a2320c35b06ae 0x60a337c931002a 0x5c1da46958eaa 0x1d1c059469f802a) (w 0x1d0e1b583568e5f 0x147c10580890446 0x18c0708091070a 0x1d1e39780b30e46)))) (q (q (q (w 0x1d4607f879f0ead 0xa1c3a887470bc1 0xa1416a82d905f2 0x2cc3918385009e) (w 0xd5a3aac60f0c5a 0x1cbc3aa8325066a 0x1d561c280b301c2 0x1e1613f8673116d)) (q (w 0x2cc07087230eaa 0x1844316813b070a 0xfa438187608eab 0x131c22784030c26) (w 0x9e4110827507b6 0x18541ae820f0c1e 0x1e14308886f0ed6 0x2241ab81c505ea))) (q (q (w 0x24439180630a3e 0x178410583850e5e 0x18b430782870ea2 0x1c0e05980e1009e) (w 0x178438182830e8d 0x18b402782870ea2 0x38439187850c1e 0x1eaa381c3850166)) (q (w 0x147c2f08757037a 0x1c0c1ad83170112 0x2441c28755093e 0x1c8c03180e1009e) (w 0x183c3da872f0166 0x1844316813b045a 0x1c0e308860f072a 0x83c28c88e70301))))) (q (q (q (q (w 0xa1c1d287750af2 0x2242f0835b01fe 0xe140d9823b0392 0x18b4070804f099a) (w 0x118430a47558166 0x100c07984a907aa 0x113c226825f04c2 0x6040cb819f0c26)) (q (w 0x92428c86a104a6 0xe9409885790ae2 0x132414382f50ea2 0x1c8c06e804f099a) (w 0x1d5424d86170166 0x11323a8c62d01fe 0x67c309830d1192 0x1d863168385032e))) (q (q (w 0x83c148809d03f1 0x185435384910a0e 0x118423283b7054e 0x115c1d283a108be) (w 0x144c39586830b6e 0xb3c3b081810a22 0xd6418b832f050a 0x178407f875106b6)) (q (w 0x185c1ca87550a3e 0x1e1438185ef0936 0x1334316860f0c22 0x38402783410122) (w 0x1c8c03182e5070a 0xa463da872f0166 0x1d8430986f70509 0x1c8c3168197033e)))) (q (q (q (w 0x3841ac835b065e 0x1b2167c3850166 0x21bc45980b50606 0x7d40fd87350c2a) (w 0x1cac34184f308b6 0x60428885130a2e 0x178407f81bd059e 0xd6418b80890a3e)) (q (w 0x13c04884cd06b6 0x1cbc031838501c2 0x183c05987230c5a 0x7aa232c49d0bde) (w 0x83c248847503c2 0xdac2f081bd03ea 0x38406e84cd0e8e 0x17bc24c872f0166))) (q (q (w 0xd343918293093a 0x7ae3da829108ca 0x83c10b820b0bc1 0xd9430a87350906) (w 0x384264835d03d6 0xedc34186390166 0x119414385b70746 0x7ae3da82910c1e)) (q (w 0x18540de821703e9 0xc943a387150bc2 0x13341c281eb06ae 0x126439780b301c2) (w 0x1c8c149849d0bde 0x16dc1d183b70d06 0xa443078465050e 0xee430941eb8f6a)))))) (q (q (q (q (q (w 0xf6c227835d090a 0x9e4238833f0c2a 0x22410782230442 0x82c0e2874700f6) (w 0x3fc2f0807b8a3e 0x144c31c81eb0702 0x18c07080910992 0x1264307862d0e5e)) (q (w 0xa4423282f50526 0x7ae39180b30f6a 0x38404884c900f5 0xa4c307872f00c6) (w 0x1c8c059846505ea 0x1ed414884990702 0xcfe39981f480f7 0x15e41ab852510de))) (q (q (w 0xedc14283a3064a 0xff4309844f082a 0x6040988197033e 0x133407f81bd0eae) (w 0x18b41c280e1009e 0x4c41fe45078166 0xee421c817f0806 0x166c2278613033e)) (q (w 0x9e42dc861507b6 0x82c03d82230442 0x133426485070bc2 0x18b439780e1009e) (w 0x12742f783970c1e 0xbdc17a8293050e 0x1c8c3da829108ca 0x10fa03dc1eb0166)))) (q (q (q (w 0x178430981bd0e26 0xb3c181830d0bde 0x224459849d041a 0xedc0ba82850732) (w 0xc5c19783930012 0x1f641da83b306b2 0x13243da807b0532 0x18c02e838501c2)) (q (w 0xb3a03dc0b30e46 0x17ba0f5c7230532 0x11740de82919096 0x7bc08a83930732) (w 0x1f6418b82990122 0xe14070872300c6 0x7ac0c085110e56 0x1334316807b01ea))) (q (q (w 0x1e12167c0b3009e 0x18541b584830e6a 0x824107822309a6 0x144c31c82cf0bc2) (w 0x2241ae81eb0302 0x13243ec88bb065e 0x2407a804f099a 0x384031805d00f6)) (q (w 0x2cc391862d070a 0x185423a849083d7 0x184c21483b90506 0x1d641fe8499089e) (w 0xe941d183950c22 0x49c0e2860f01ea 0x7240aa81250252 0xa1c1cb811901da))))) (q (q (q (q (w 0x2241ad82f705ea 0x2440f5811d0a3e 0x18c02e807b0012 0x2cc39180e1070a) (w 0x67c2278612859f 0xb3c2bc85190302 0x494044835b05ea 0x47408c851f0252)) (q (w 0x244266862d03d6 0x1ec00480f5009e 0x384391806300ba 0x2c203dc3850166) (w 0x3a2048c003000e 0x3d446a40b39062 0x1464277817d045e 0x81c05586e8823b))) (q (q (w 0x3fc30741eb8416 0x175415882fe859f 0x4943a542f7861e 0x2ac08c80ef01da) (w 0xa921c2c209040e 0x1ec3334465861e 0x132637b889680f7 0x3ca283c2b10549)) (q (w 0x77c0e845b982ee 0x18b615782a48bab 0x199e0ca82410419 0x11602280470e4d) (w 0x11e060808d01ad 0x1002381c3d30891 0xf62389c3fb05ae 0xa2c1764723876a)))) (q (q (q (w 0x1cd6183843e8e5f 0x176a167c2cf0bc1 0x105c1fd47478f06 0x1d463c085048e97) (w 0x5060a084e10a19 0x1a8a286c49b0fa1 0xdc4194755834e 0x9223abc191031e)) (q (w 0x33c1274759839e 0x93c48c87568ec3 0x1e7432d82ea8eeb 0x11ca3c0c307057e) (w 0x1e0e26284c10676 0x1e023cac1a50ead 0x63a3c0c4cd0996 0x1344126423f847e))) (q (q (w 0x184004479781d2 0x1e6a3cfc05b0f37 0x6940c78193028a 0x5403381188f37) (w 0x1ed642882a08f57 0x92a3dfc31f1035 0x49c0c747d183c6 0x99c40f48078256)) (q (w 0x1e1e3c384729037 0x20ce0ca81470e89 0x249241bc83705d9 0x1dbc1274885883e) (w 0xa0419348978286 0x22ce1ac889f8546 0x11c23e8c1dd0fa1 0x4340ca44718f0e))))))))) (q (q (q (q (q (q (q (q (w 0x22de35d85ee8f0f 0x1ea245fc5db04e2 0x1bac1b583ab0dfe 0xa8c0c281270446) (w 0xabc057820d021e 0xeae1c784d302d6 0xeac464c21d01e5 0x21c1ad8357117e)) (q (w 0x214106812701ba 0xeae1c780af0012 0xeac46ac2790321 0x22ca1d5c0dd117e) (w 0xa6428f48b38e4a 0x1bfc07983110f2a 0x1e5601e80070506 0xc4e3d0892b0625))) (q (q (w 0x14cc18981910231 0xdaa189c67306b2 0x19cc18988e7865e 0x1c9600387248627) (w 0x22fc08787a9113d 0x1c189872506b2 0x88c093803f007a 0x2bc1d5803704f2)) (q (w 0x1ea43cc4037871e 0x2bc1c7810f0627 0xabc1b58795117e 0x87401b835706b6) (w 0xfc09381fd0446 0x21a41c780af0756 0xde05783ab000e 0x202a1d5c17507b5)))) (q (q (q (w 0xee418383a30ae6 0x88c22786150c26 0xd6414384cd0c1e 0xd5c044820d01ea) (w 0x19ac34980af071e 0xa8c1568175071e 0x224106810f0312 0x19c0bc835706b2)) (q (w 0x2bc335805b0012 0xc1c2da4175871e 0x113c0bb86130806 0x83413f818b0096) (w 0xc94044836b0c76 0x83c26586410756 0x88c30a85fb06ba 0x15ce110821d01e6))) (q (q (w 0x16d614183110899 0xabc1d7836b07ba 0x5ac0a3835b0732 0x43c106818f0112) (w 0x9e413a80f30ae6 0x5d4111821d0442 0x19ac02d800900ce 0xde1c780af006e)) (q (w 0x7420bac2710bb5 0x5d42f745738112 0x21aa01bc0370c77 0x144344725800a) (w 0x18ea3cac0af006e 0xde01b8795021a 0xeba31dc03d01a1 0x9bc2f747958732))))) (q (q (q (q (w 0x9bc2f0486b8bc2 0xde01b886a84df 0x46a435c4130895 0x6440c78061024e) (w 0x24ae15f82e8917f 0x199a499c2471085 0xd5a333c009021a 0x18407447938f26)) (q (w 0xfa249bc38f015a 0x90c3c949398b92 0x24053838f1086 0x90e01b814d126e) (w 0x183c37d83950b0d 0x159a2c3c4cd0bf6 0xed41b78287104e 0x17ec37d8587057e))) (q (q (w 0x126c308804f099a 0x19c01b814f0262 0x29c07484d30316 0x90c1cc8317071e) (w 0x53c0a689370012 0x90e01b8933006e 0x23522c3c49d1225 0x4340c6482780b6)) (q (w 0x1d6246ac00900c2 0x64406e824903ba 0x209c13c827511aa 0x1a4a413c0370486) (w 0xe3c05380e902f2 0x23564138037019a 0x1a841b7888d0fa5 0x152c20286c90ef2)))) (q (q (q (w 0xafc21082ef0c26 0x235430888230df6 0x126c30b84cd0996 0xa1c24e80e9009e) (w 0xd940c7835b0752 0x9e445f89170456 0x2241ab81c903ba 0xe3c05380cd0492)) (q (w 0xdc12182751232 0x8ec2694243904e 0xe400b80089047 0x243d1820c904f) (w 0x209c33580cf0482 0x1e8e1c780af06b6 0x1e8c06681c90f25 0x116a3d1c0af071e))) (q (q (w 0x89c07945a18b42 0x176c13985e0904f 0x23561218223111b 0x3a2489c01701d1) (w 0x24f6374893380d2 0x1e4a489c0ad1225 0x244a3c9c38f014e 0xc9c3a14913871e)) (q (w 0xbba3a1c27f0506 0x185415f84850a92 0xebc1db86110bf6 0xd6c320835d050e) (w 0x83c26684cb06ae 0xbba2a4c399009e 0x17ec37d82bf1032 0xd6414384cd0c22)))))) (q (q (q (q (q (w 0x152418b8327065e 0x1740fe849b093a 0x19ac124824f009e 0x2bc00480cf0292) (w 0x235401b838f0e0a 0x884464454984ea 0x90c2a4888d1033 0xc943c2836a8a93)) (q (w 0x212c28f87931176 0x29c066838f0392 0x29c0748069111a 0xe3c2a48007019a) (w 0x152646a8243006e 0x6cc2b2870708b5 0x7405e820d06e2 0xc9c19783591226))) (q (q (w 0x141c784cd062e 0x100c38f432f815a 0x1e8c1ae81770906 0x1bec025832f0fd6) (w 0x87407984610e86 0x185430b888d0442 0xdc1c7820f0996 0x9d413c88d50486)) (q (w 0x152405680050006 0x152619a837e865f 0xcbc2b2c49b1085 0x12740ac4037806e) (w 0x133426585ce865f 0x133440e45cf86be 0x92404087588e3f 0x1e4e1ca85e28f0b)))) (q (q (q (w 0x1e8e26982470329 0x92216fc2df0849 0x3cc12f8425838e 0x20760c381a3034e) (w 0x1ff63ce845f0ff9 0x10022c3c14f0b0d 0xc1c2c04401829e 0xec22c0c4cb057e)) (q (w 0xb7c26143b18732 0x64a46ac4c105bf 0x1e5249fc69f0222 0x640c94795893a) (w 0x250e37489418026 0xcec4a2c2d906fd 0x124c15b8802928f 0x200c24a49498922))) (q (q (w 0x252423a83370502 0x252e14183109007 0x25360c9803902b5 0x4ac09380ed100e) (w 0x25461dc8438929f 0x1a6e1a2869b05d1 0x13124a9c26304f5 0x254a4a3c4c1128e)) (q (w 0x6bc4a949558452 0x256620984c092af 0x155a4adc2bf06e5 0x1014207495d8d42) (w 0xadc1ee440f89ae 0xfa24afc48d025e 0xf441d749618276 0x2596340818092c7))))) (q (q (q (q (w 0x9601280230d15 0x185a345c2231129 0x88c10346cf8d9e 0xe5432484ce92cf) (w 0x25a625784d28c93 0x23d6001801d11e9 0x12524b5c2b507b9 0xd7c30a496d8446)) (q (w 0xf64223819092df 0x4144774971856a 0x18ec3ab497381de 0x25bc302463b810e) (w 0x8244bbc22312eb 0xd5c01e80d1010a 0x37406d80df0322 0xa8a31dc63b06ba))) (q (q (w 0xc9c14086ff0f52 0x25bc302835706b2 0x344376803f101a 0x824087810d010a) (w 0xd7406d80df0416 0x9bc31d82790356 0x784103403f845a 0x11d41e985b48c77)) (q (w 0x16d6406896d1006 0x22121c24312ed 0xd5c104805b0112 0x2bc1c7866b126e) (w 0x12bc0b985b4926f 0x78413d84d301e6 0x19c0c48105021e 0x2034074820b0412)))) (q (q (q (w 0x1afc3b780f28b6b 0x1efc30b49779006 0x117c30284cd0996 0xfc49b8975101a) (w 0x25e61ae826f0486 0x134c25786a304f5 0x81c082897908da 0x8b42da80a50dda)) (q (w 0x90c49b8975101a 0x1a8e1ae826f007e 0x25e60d1826b04f5 0x7844bb81e101e6) (w 0x1bbc1058209021e 0x203435180e501c6 0xd74121893712ea 0x63a01fc03f04de))) (q (q (w 0x2040e842438072 0xa8e17a82a28d47 0xfe138803f0bb5 0x19da1ddc05f0775) (w 0x90c0c9467782a2 0x124419b84c88487 0x81a264c4950e1a 0x117249bc8ef0476)) (q (w 0x230e18f88cd1186 0x25de09681290325 0xbfa4bdc6bb0cd5 0xbda4bec50712e2) (w 0xb3431742f784fe 0xf54386497f84fe 0x1b660de86d89303 0x1b9a37ac0a50de9))))))) (q (q (q (q (q (q (w 0x134438e46e780b6 0x71c3cb498381d2 0x134412741c7819a 0x1e5e067814d01d2) (w 0x134413d8185049d 0x1e5c004498581d2 0x25d24c3c25f038e 0x3ca4c4c35d092a)) (q (w 0x25743c7498b820e 0x28414586130692 0x17ec30b870d1312 0x18442f0860f0c0a) (w 0x1bec0a7898b122a 0x9dc13082630322 0x26141c7839104a6 0x132c06686f501d2))) (q (q (w 0x25760048987099a 0x26163cb82770dcd 0x260c0fe898b0235 0x134406f8897049a) (w 0x1ae40744987824e 0x257413a89870d73 0x534374495d930a 0x3ca4c2c24d049e)) (q (w 0xa0c1b44987835a 0x14ee0b8853a9317 0x217217dc33b05f5 0x126c43d485d893a) (w 0x19ae1c7866a90f7 0x18123d0c38d0f41 0x135c3ce498d86be 0x263e18787028f3b)))) (q (q (q (w 0x1c3a2a2c38d0a89 0x135c3c7470f89aa 0x23361c388cc8f1f 0x2162156c2b30559) (w 0xe3445448598712 0x1f0626887c09153 0xeea2e8c3890ba1 0xe3427543bb8006)) (q (w 0x2606076898089d7 0x1f2a31ec4d90c79 0xe242e947cb89aa 0x24461c389108ba7) (w 0x1a6a4c8c3910e15 0xe2c410469b8716 0x202e1c7880a9043 0x472287c4d70a1d))) (q (q (w 0xe1c467411d84e2 0x22a61b388a8919f 0xeea422c4d91089 0xe3c4bd43bb871a) (w 0x192e1c4864a92f7 0x2642366c3870d99 0xe3447d499380ce 0x23461c388d091f7)) (q (w 0x25f241dc38b1075 0xe1c1e0497d8ee2 0x26560f3827a8783 0x240a4cbc48d0895) (w 0xb6c18849998532 0x24b60d5892c9337 0x3ca4cec1e901e5 0x12cc134844b12ee))))) (q (q (q (q (w 0xe541d0499f8ede 0x3a400187109343 0x741d489148e23 0x11340b980f29347) (w 0x41402d8906934b 0x9a413d49078dde 0x26a607989a7843a 0x26ae20f8413120e)) (q (w 0x1044d6c16b02b5 0x19c3d4819107e6 0x19ac1b4880c935f 0x9fc141803d07b6) (w 0x26c60b5842702b6 0x244d9c0a50411 0x7a40ef89b102a2 0x5ac079821d04f6))) (q (q (w 0x6444bb810f021a 0x26d6137822d0326 0xb9c2df86310745 0x43c33684ad0c1e) (w 0x242c0c786fb01ea 0x96413784cd0996 0xedc22684030c2e 0x12b2173c303089e)) (q (w 0x26842b886a10df6 0x132c07a810f0c1e 0x15c630b825904de 0x18442b889ad031d) (w 0x26d4072805b05ce 0x5d44d589af0bf6 0x113c22683b70806 0xb9e181826f045a)))) (q (q (q (w 0x15c60c782431359 0x3cc336c21d04f5 0x26d614583a29357 0x20da3e4c0a50f91) (w 0x119428d48378516 0xa2c30244658f52 0x124c4c58310936f 0x26c4375844d109e)) (q (w 0x3cc4cf81e90e1a 0x80413d80e309a6 0x64c08786ef045a 0x6440a2815104de) (w 0x267e0ef820882a3 0x26c640c80f304f6 0x644335814502a2 0x1baa0a2c26f0dde))) (q (q (w 0x6440b5876f10ca 0x5460c9810f0dde 0x54405980e31361 0x5d413786ef028a) (w 0x9bc06d89b08167 0x240448798828b 0x5124dcc0370412 0x2cc13786ef02a2)) (q (w 0x4a447740b382ea 0x7440028118828b 0x2402084649377 0x6444d887c9015e) (w 0x43408781510dde 0x9d40a8826d0326 0x2064079827b04d2 0x2cc0ba86ef02a2)))))) (q (q (q (q (q (w 0x267a059c26f045a 0x9bc10e827b01c2 0x262c2da41518166 0x37407083111372) (w 0x43c1ed822301ca 0x5cc0c7844b109e 0x19c13789a502d2 0x3cc059805b00c2)) (q (w 0x51c1cc446582a2 0x43c0c783b5133f 0x249642789250542 0x183a496c3db1259) (w 0x22c18b8693106e 0x24b41408009012a 0x18142b8810f03fa 0xdc1118925082e))) (q (q (w 0x119413d80dd01c2 0x8b4266815101e6 0xb9c137803f04e2 0x16c0308067009e) (w 0x38410541518166 0x544110810505cf 0x9c42ed80b304de 0x43c08286ea8167)) (q (w 0x1196087894882a3 0x119441bc2e70325 0x264c4bf82a4924b 0x269602084de925b) (w 0x1bbc3b7899d1249 0x9c42ed822310ca 0x23a24d8c26f0166 0x134c2da81e9095e)))) (q (q (q (w 0x39406e80e1124a 0x26c40ba822310ca 0x17522dac26f0166 0x175610582070102) (w 0x82a492c22311dd 0xf400449b188ca 0x82c042810d0eae 0x21624dec0370412)) (q (w 0x1d5a36ac28b0daa 0x133436b4757807a 0x26fe1fa83988daf 0xf761d7885107b9) (w 0x8841ee899f1031 0x9bc2da80b30416 0x4c4174851831e 0x9bc0c9824310a2))) (q (q (w 0xc1c4db82ec905f 0x13c13884cd0d26 0x12142d886c7006e 0x83c01f84cb0772) (w 0x184c2da86150c1e 0xb9c0c9882f0166 0x3ca173c19304de 0x132c32244858f92)) (q (w 0x20be46786048c8b 0x2942ae86bd137a 0x1041d180090aee 0x243c3d48191050e) (w 0xc1c2fd86930722 0xfc13886370c1e 0x43c08680f50b6a 0x184c181826f05ce))))) (q (q (q (q (w 0x2cc30942718166 0x18bc33582a490a3 0xe44020803d0602 0x1bec3668604933f) (w 0x25fc1bf83f70f9e 0xa944d7827f0502 0xfc116828705e2 0x26f426f80bd0b6a)) (q (w 0x267c00480a501d2 0x43c1c880670322 0x1b3613782e7021a 0x185c1b986890e1d) (w 0x9ec37d82530c2a 0xfdc1bf88190f9e 0xb4c37f814707e6 0xae4366890f1326))) (q (q (w 0x3a405e89bd09be 0x6444cf8009014a 0x2cc266839100ce 0xb9c087810d0b6a) (w 0xe3c4dc40b384de 0x14fa1f9c0a5000e 0x140c00083450632 0xc1405a85510aba)) (q (w 0x19141d186d70aee 0x183c2fd86050516 0x133426586150c6e 0x16d41f9806f007e) (w 0xb9c087810d01ea 0x2cc428827104de 0x2bc3dd87988003 0x227c087810d071e)))) (q (q (q (w 0x18141c780af0f32 0x9bc173810f021a 0x17ea000c0010166 0x431b860f0daa) (w 0x16d408780f5007e 0x2cc428826f05ce 0x11fc19586a68003 0x16c426e8503068a)) (q (w 0x26c04f80b50aba 0x19142bb8631060a 0xa2c01486e30dae 0x18dc30785fb0012) (w 0x5d204dc4cd0996 0x42c47740018002 0xfe40208154813f 0x15c03640b387f6))) (q (q (w 0x2d609288ee80db 0x1242138c49f09a5 0x71410242e78792 0x7ac0868008860b) (w 0x69c13c84850633 0x5d4000826f0346 0x1b5c4b6863687e7 0x25f430780f5055e)) (q (w 0x65404b86050a7a 0x10435e866b0dba 0x243c3d487db050e 0x16c18385fb0722) (w 0x9bc01f83f30006 0x17ea1f9c30302ea 0x19439d4503860e 0x12440f082088a7b)))))))) (q (q (q (q (q (q (q (w 0x166648685988aef 0x10a61fd87130851 0x10fa2dac1a701e5 0x65c01f84cb0b32) (w 0x1d522ccc3f30002 0x2ac4344645843a 0x1a9e3da83b48d13 0x5d4000864504dd)) (q (w 0x1b3605288568c8b 0xb2600182c909bd 0xc6441886cd0d79 0x1b56466860489bf) (w 0x10fc37d83b710f1 0x31c18f859b0e3e 0x132c36a86050ab6 0x25c1f98197007e))) (q (q (w 0x68c079826f015e 0x18540008175034e 0x1b8e0f080f28daf 0x82c104861508ca) (w 0x19140d181a70dae 0x10ac0ba800104de 0xe4404d86048c8b 0x11dc1f9803f071e)) (q (w 0x1264372409b8c8a 0x118431886170742 0x183c21f85990b2a 0x40cb84cb0c6e) (w 0x134c322847707e6 0x76c10580f50136 0x1c001826f043a 0x8b4484409b82ea)))) (q (q (q (w 0x9e404d800704de 0x1d540ba409b8002 0x1f2418c46d78002 0x9bc04d86d7043a) (w 0x114c1d0409b82ea 0x15541a3863101ea 0x133404d80970b2a 0x183c3228599007e)) (q (w 0x18dc1378175021e 0x5d4087864508ee 0x18dc21f44cd84de 0xfcc0cb84cb099a) (w 0x4087864508ee 0x2bc302826f02ea 0x1b52266c26f0136 0x26c0578097007e))) (q (q (w 0x65c21f85950aaa 0x9bc26583f30002 0xfce2788398807f 0x191401f83b90c1d) (w 0xf741f98008807f 0x2ac0d384cd007e 0x191423b809b014a 0x5d4000826f0856)) (q (w 0x26e37f8368807f 0x822137c2bf07d9 0xfc30944cd806e 0x600081750356) (w 0xd5a01fc14f0ee9 0x14cc17f41758666 0x97c07944f18326 0xfe22ccc2610aab))))) (q (q (q (q (w 0x1a2a322c44d05e6 0x23ac4b646d7835a 0x924197824c8e27 0x932197c00700fe) (w 0x97c07886f30b76 0x1cee209850c8e3f 0x1e0a3bec1af0ef9 0x107c26247838936)) (q (w 0x107c23888928f6b 0x1f3e181879c8f77 0x3ca428c04b02ed 0x68c44a48578386) (w 0x16862d085be913f 0x1f4a484c1050b31 0x69c13d445388a6 0xfa4cfc229121b))) (q (q (w 0x245c1cb403f893a 0x26de00e82fe935f 0x35c046808f0089 0x1ce43ce40d781b2) (w 0x215c10440d98f1e 0x130239cc0190212 0x26f623889b98936 0x26e24e0c35f1199)) (q (w 0x1f4440f42df85be 0xb7e24d82de9387 0x126c4de88cb08e5 0xcd424942df85be) (w 0x4c10548cb88d6 0xacc24a49c5802a 0x5b412142b5856a 0x92403f8208938f)))) (q (q (q (w 0x5c41fd49c98392 0xc7c41049cb8852 0x273608782069043 0x824105810b10ad) (w 0x13542e0870e939f 0x245e0d389168b83 0x274624888e90929 0x245a4e9c22907a2)) (q (w 0x8a42484917829e 0x932413c491104e 0x13c2132c49b04ca 0x3fc2ef44f180ce) (w 0x1642f549d58bfa 0x60409d804f05fa 0x31c11a49d782fa 0x26842f8813b037a))) (q (q (w 0x144428986870b6e 0xe824ecc27313ae 0x41ca89d70c6a 0x275e4ec85dd0bc6) (w 0x13c02c82fd0bf9 0x8d4296868d0cd2 0x17c439481bd018e 0x9cc07f80fd01ee)) (q (w 0x81a4ebc9d70bc2 0x275c30849d9838a 0x276e04981ec93af 0x275a4eec1d301e6) (w 0x277403780f303aa 0x22844ec49d78bb6 0x20824eec00501e6 0x1e440f54821872a)))))) (q (q (q (q (q (w 0x27740688009138a 0x1264268819713ae 0x1e941e48447076e 0x6b4465849107a6) (w 0x131c26084930fe2 0x34635f89b904f6 0x24c43c8c0af06d1 0x275c0e989da93af)) (q (w 0x344001800701e6 0x124424983d30792 0x6b44dc84c71196 0x34635f87f104f6) (w 0x9ec06884430921 0x25842d2845881a3 0x12643b145a5872a 0x275e24d824a8ec7))) (q (q (w 0x5f24edc3c910cd 0x3422d1c4590b46 0x9ec0d687f11116 0x1fc61db886281a3) (w 0x342431c26b01e5 0x12e4160488b8a86 0x222c06883d50922 0x222e05086c281a3)) (q (w 0x17724eec2bf0bf5 0x112a4efc00104e6 0x1dec0fa49e184f2 0x3ca3bdc0ff12c2) (w 0x3441148227083e 0x9cc1ca877a93c7 0x98c4eb477b837a 0xb44195857c93af)))) (q (q (q (w 0x11641538123078e 0xe841d283ed08ba 0xe5409d877b02fa 0x14843b686470d1a) (w 0x6f40fa851d0e56 0x3422bec27301fe 0x98c4dc49e5904a 0x64c033831093cf)) (q (w 0x90a4f4c0050236 0x181a4f5c0090236 0xcc44f587eb11be 0x178c1bb837f018e) (w 0x284063854091bf 0x3d4098818e8a83 0x1a1c1d0823513db 0x4290851d0c8e))) (q (q (w 0x7d407a879a93df 0x1824063839513de 0x17842a081bd0002 0x27ac14283310fd6) (w 0x112c1db884f11be 0x17bc22682d906ee 0x12642ed82d913d2 0x224c4f384c709a2)) (q (w 0x113424483c9091a 0x88c107844b109e 0x9ac0d680d10452 0xdfa3cdc9e313ca) (w 0x114416c87eb88d6 0x34413589b90912 0x224e4f189e5035a 0x11420aec15d10a1))))) (q (q (q (q (w 0x122423581ad128a 0x279413580d10982 0x15042f7485193c6 0x17b42be86068a83) (w 0x1d6a2a0c5410c12 0x277c2f085ed81fe 0x7dc36082348c0f 0x17c42f181bd018e)) (q (w 0xa1c303c9df0c0e 0x4ec1ab8355012e 0x17c42f186190a82 0x177409d85e48a83) (w 0x277c30385ed0c13 0x1eb405880e88bdb 0xd5a303c30106aa 0xa1c15285ed012e))) (q (q (w 0xc003805d0c0e 0xcc40bc831102ba 0xcc42a082d906fe 0xf2424682d906fe) (w 0x112c427844d076e 0x224c42884d10932 0x83c23b842b06ee 0x9ac0d680d10446)) (q (w 0x15063cd89e313ca 0x150426384890895 0x278c4f281ad04d6 0x1dec2f040d181a2) (w 0x15062f7860f0c22 0x176c107839910ce 0xebc2a045ed9192 0x176c2f68221024e)))) (q (q (q (w 0x10322f6c20f0732 0x134447a440d8002 0x17ec4ee82e88c0f 0xba61d68899050e) (w 0xd744ba86070236 0x1ec174460780f6 0x540ad819085d3 0xa1c417475b8006)) (q (w 0x1d6c08d83ad05d2 0x148c2a7855d0c0e 0x18442f0840d0a42 0x253c2b880f50bde) (w 0x83c1cc85ed1032 0x1d6c08d42e98806 0x113c18182e88bdb 0x3444f0841f04f2))) (q (q (w 0x112a174c49b0932 0x18cc20644b38966 0x183c09d80ff02fa 0x277c2f085ef0c22) (w 0x15062a088610c0f 0x12ce17484b304f5 0x16dc267847b0741 0x15040be85130d1a)) (q (w 0x1ec307839501fe 0x4ec00086150bc2 0x5e443385ef0c22 0xbaa2a0c5db0732) (w 0x1502319c17f0d02 0x65c24c849b01a2 0x150625981ab035e 0x25c05789c10c09))))))) (q (q (q (q (q (q (w 0x156411a81b30412 0x428885130d0e 0x262446186048d03 0x183c04b80af072a) (w 0x81c1d7820b0366 0x31c340817d01ea 0x18542ed80010276 0x150403d85ef0c22)) (q (w 0x12641cc849b01a2 0x12cc0d5819705d2 0x12ce274850485d3 0x13a600084d7099d) (w 0x238a2a0c0010fc5 0x11b430b475b87a2 0x1e6e30986f109ae 0x7843d6c0e30411))) (q (q (w 0x17ea417c1e70fc7 0x23403a48518722 0x3ac27081bb0642 0x4e409980f701fa) (w 0x1f7c28c817f0302 0x16405080c70a0a 0x18142fd824d0bde 0x1ec1c7839101be)) (q (w 0x176c0f081d509a2 0x65c41785e1111a 0x224e0f481e704f6 0xd1c2c9847d09b5) (w 0x14742ab852f03ee 0xc84046807509c6 0x3ac27c84e10376 0x31c05080f701fa)))) (q (q (q (w 0x1d4a03ac1330272 0x1d40bf85110d0e 0x17bc05080c70db2 0x18142fd824d00b2) (w 0x10ac1c7839101be 0x9ec0cb88930f36 0x7840ea84d100f6 0x22342ed81e703d2)) (q (w 0x14c203ac82f0bc2 0xc42dc408d863e 0x3fc30c40318072 0x4e60c086690bca) (w 0x1b9c0ddc6f50631 0x135c18385c28643 0x136e342837288fb 0x12a2271c64d0901))) (q (q (w 0x118431e44f988c2 0x16e620284f88a63 0x103230cc1111001 0x25dc1ee463d81ea) (w 0x1db41f4464d875e 0x1b6634f86a68d0b 0x1c323a9c10712c5 0x3ca3cdc67b02d6)) (q (w 0xedc2e441a5834a 0xae418187a88b93 0x12b41f183729003 0x20be07a818e87c7) (w 0x224e0ef81dd0d7d 0x18fa464c0151229 0x20bc20648df8002 0x1b1600086c4905f))))) (q (q (q (q (w 0x13da47ac1bd0a81 0x1ddc17e425784ae 0x21ac4a747778c5e 0x14bc3624945825e) (w 0xe9415383c6929f 0x439f49638742 0x409d87508e7f 0x1ace00086b28ea3)) (q (w 0xffa4e0c4130899 0x8ba4f0c16702e2 0x90c4a149e38276 0x250e08781db040e) (w 0x27964a481e11005 0x11724a2c1a91289 0xadc24949e9872a 0x27ae43c846d07b2))) (q (q (w 0x134a2c8c5910821 0x1de41f649ef8722 0x81a4f8c3950fbe 0x112a4f9c1df03c6) (w 0xc7c22d44c98992 0x27de14383b293eb 0x18824fcc16b049d 0x1c3a310c28b0c92)) (q (w 0x1686230831f0b42 0x1322387c14f1301 0x5b433d49fb87aa 0x1940ca49fd82e6) (w 0x27ee0d789fa93ff 0x134444a81670f89 0x1abe26886ae912b 0xda2500c4d70c25)))) (q (q (q (w 0x124c2488335056e 0x27de07a89f69407 0x1fe608287f90325 0xa124fac72b13e9) (w 0x3fc34c43d787ae 0x281609288668d33 0x281e00381591231 0x282607f828b0c91)) (q (w 0x134412586af02b1 0x134413389f88d5f 0x1ed613387b493f3 0x3c413389f91379) (w 0x188430e49bd89a2 0x3fc4b2872e8c3b 0x1b14384808c8c43 0x60429482308e13))) (q (q (w 0x27e61e4849492cb 0x992505c8570fe9 0x60a506c0f310ae 0x1c840fd45158a2a) (w 0x283e4ee86108e43 0x205e1b9881706e1 0x11724dac0ff1369 0x1c32508c1bd063e)) (q (w 0x2ca509c44b02e6 0x285626883fb02d2 0x32606480cb09c1 0x3ca065c5290305) (w 0x1874300452982ce 0x285e07f89a08c3b 0x9ac3dd4a19876e 0x93413080f29437)))))) (q (q (q (q (w 0x4ec30f4a1d89a2 0x4941054a1f8bea 0x1a5609d86949443 0x1c4a511c12d12a5) (w 0x6b413d4a25825a 0x28a650184c2944f 0x2882515c4131171 0x2886110827b01c6)) (q (w 0x289611080ef1449 0x27ea516c9cf13c9 0x273a4fdc22101da 0x28be07180df112a) (w 0x38c51788030415 0x28be11080ef13f6 0x18e42e5842f08fd 0x3c450d4a318b9a))) (q (q (w 0x28ce20980b29437 0x28d6077809f072d 0x82c1ad801d0f31 0x88c2bb8712946f) (w 0x28ee09d84b29473 0x195251ec7cb0c49 0xa5e14c88c1052e 0x195643481130011)) (q (w 0x21a433789b71261 0x21a6077809e8cdf 0x230611186d71415 0x21da38fc1c30e3d) (w 0x1c4c1ec8281056e 0x24dc26948778386 0x6bc13d80ef0216 0x4a449b49b78442)))) (q (q (q (w 0x289e1358a269417 0xba238cc63f0e31 0x78426184c70886 0x255a51fc2690cda) (w 0x239446a49578442 0x228e13588a291cb 0xd5c1ad82af06d5 0xee61dc871886d7)) (q (w 0x81c3fa812504f5 0x290e14c86589483 0x9ac20d84711145 0x5d423944718932) (w 0xf3438641758ed6 0x291607681af0ed7 0x1f1a523c9fb1181 0x6c23e3c01b06a2))) (q (w 0x3d451d4a4982e2 0x292e1e4896c9477 0x293647881e910c9 0x23ba527c80311dd) (w 0x172a4ddc7f51376 0x5cb880a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,516155),(15,64987400504012844940984455),(18,378344153630998537),(24,71333560143779537324466315),(27,14429921343),(29,8634076139976448901318),(31,1058449279075877039),(34,234209172063887366),(35,156136825651219),(54,10035389107502116306951),(58,134705141162158),(61,95),(70,1666395639640449079),(72,117659959222411),(77,1080983221943541960),(79,8523233532751855911081),(89,75566571647587284057178284),(90,6863017558368784359593),(100,222655064268806),(101,11621728015455256625166),(104,16980582641),(107,10478164998020776804358),(108,37783101309053563100954672),(117,222104838832168),(125,13208413748962376736809),(138,8523413684433464967302),(142,1072111691360620170398830813226),(156,6125867125761139547940346212507662),(160,17531121683048928624328710),(162,8597020509046694117545),(168,74962293209700666021634215),(174,4787228084062333391904306187575434),(186,9150688564528863936662),(206,13577348635934796931113),(210,1085466478122492072),(221,842274297670393994),(227,6936818044360979538062),(229,851282596369686674),(237,1040432681274695830),(245,101167352037514),(287,9261116808147917725862),(289,96768768655499),(299,1747430194484248616),(306,1139513522210095258),(311,1630361895557521450),(312,138554170392762),(318,212951077077331703152872120335),(328,15772401722),(331,74962256293718163053011151),(337,8486443636193032790150),(341,130567825837508035028238344),(342,122060220801225),(346,136903225057464),(349,3099408829990284967942),(352,132506990739625),(356,71032878404550149320851595),(359,126456051392551),(366,11142189238979213516838),(367,626472622134709627167821955244),(371,1121530463808970936),(372,139105067213032),(379,76171219020329538498928782),(381,16443482301),(386,6789226077373867409555),(393,4665503919204838280006984071823494),(396,828762948495360138),(400,842274297670402223),(407,56826413405907541311021203),(415,11438098252496061743142),(437,9150584977888942637206),(448,2064605),(449,8191286722711960797323),(450,76170812975766242443280558),(467,72846377854976078946623630),(469,74961998034795331998515350),(472,1053969871657287846),(476,316949224232528776009641082936),(477,7933036814229268979851),(479,36573880323514957748928556),(480,124829782166441717450604631),(481,37783396483989687744757812),(482,1126002723327918234),(491,1121524414548639913),(494,9150666051479267508390),(495,69293514628535288417087116678217302098),(496,16980361322),(497,63145347830456800377844449368525332506),(505,124806315163787),(512,9224430507025579335855),(518,1396148323836420134),(519,37783101309060161110409278),(528,8892375597952793968813),(530,6936818044362321772691),(532,76171551088751611135492266),(539,96218677100583),(546,128646820257835),(553,109412398888125653689458762),(562,75264635363083714307678375),(563,1666400588180938805),(568,1139547060938637485),(574,37783101309054662545489968),(578,828762948294213779),(597,1139548161054507196),(601,38689094494803559316799526),(612,76171514199765411257778348),(614,968374537145204799),(615,233105055793214),(621,232760535409900007227272806426),(622,213856219643910),(623,932346290217803914),(624,222652312666118),(625,38690090862208708990451768),(626,224853617901608),(627,229255959691314),(628,1909594969065898043),(629,1040449725315334286),(630,12654745688531666354198),(631,3547451),(632,74961997998758837861351599),(633,3514641),(634,3547409),(635,213308745809960),(636,14020102025499160444988),(638,3514649),(639,15975276726384880435210),(640,3514653),(641,13825351761),(642,237503102304318),(643,1049465171377447046),(644,8228094636420488282251),(645,17531343052985563827470346),(646,139104060407995),(647,616559428347343398083389521968),(650,38689094494803009225408526),(652,3547439),(653,113813011087535),(655,8486326530506415587462),(658,3547447),(659,136355549855849),(660,98967926169768),(664,37783396483986388471709758),(665,136355079839911),(666,218258695880776),(667,3099395317538511470598),(668,222656742391880),(669,130307833077937),(670,8191291231260732743815),(671,224306009833544),(672,4722789854223926706202),(673,16980091048),(674,968391031765778567),(675,819750800968704143),(676,14832836812),(679,3481935),(680,3514703),(682,103916399591592),(684,3449175),(686,3514711),(688,3383643),(689,2842935),(690,16980304059),(692,3514715),(693,109412615340170),(694,2842959),(695,3023207),(696,8744810635517526139046),(697,116010960453811),(698,128655343083563),(699,9187523484988258820246),(702,297139463299507610567496359983),(703,198465338834984),(704,34156139382761790514790442),(705,2973999),(707,8670987641421523443850),(712,37480832969660159670714408),(713,1414199006632304690),(716,12685107368),(717,3481969),(718,8670987647470515396778),(720,4612231004565673574450),(721,287231710084410253704163573798),(722,35062833747485956266934319),(727,1085489020191482032),(730,98967926202540),(731,3449191),(732,114852675792889122701271100),(733,1053937981860438171),(734,75566497644411818020651146),(736,4612231005665520762940),(737,316950433158366405036788400176),(739,75264524642109967228846280),(740,132502963200105),(741,316950433269073898224575283262),(742,230906032537662),(743,563016479713779767),(744,4722830402015615115326),(745,3800425643785434251290),(746,851282596503937190),(747,819733752497750062),(748,78624410157102),(758,4746653355894328173782950527434919),(771,70730646787499303121584175),(772,8633913996085943459883),(780,1040455772629491847),(782,41210814522694329024789268889401278502),(784,17115717207659283387569644421469560846),(788,11677868081),(789,14832836817),(790,1035947225669755014),(791,999912930287362190),(792,3383655),(793,1906744597028558015456429025345550),(794,2941231),(795,136354877808745),(796,3449209),(797,1103483076057931942),(798,1396207697665654839),(799,227057741840446),(800,69521425950599287017750671),(801,38690090862203211029659704),(802,619042866131243591819385503887),(803,3481959),(804,38689574294822350798438438),(805,4722848418612812308542),(806,74962256293718159898493070),(807,15200693644017212915768),(808,257522660594037599815785037846),(809,100615380738099),(810,8523233532199885226122),(811,119311240405195),(812,8191331766408306016398),(813,3023183),(814,1058448728514674830),(815,91277699689437103546294314),(816,235304079048766),(817,999912926259798087),(818,113811266068646),(819,463044889506038158310771900554),(820,91277847263391892245962766),(821,118209782169742),(822,103366375415984),(823,4665503917089107316127303529054354),(824,132506722082992),(825,999917328803635350),(826,132503702012077),(827,9224435015571264102539),(828,1139548161054187691),(829,1121528814205984944),(830,9150670557827942711496),(831,9335178533710799323338),(832,91582920061852541321035802),(833,3449143),(834,1914089222441812010),(835,3416379),(836,837770147146121351),(837,1121499123834814637),(838,3481903),(839,80273946493006),(840,13892706350),(841,9597206574),(842,264937908971150434294726705166),(843,1062978720112394410),(844,316943783365179566349508534286),(845,26599578134329822517215302),(846,792729753295634571),(847,127008760782983),(848,3416445),(849,102266662445207),(850,113811266068650),(851,8523413693231168536710),(852,16980361403),(853,1126002723529310381),(854,1139548157229023386),(855,70730388542092227409985708),(856,139100771664026),(857,18136064262251954405949466),(858,999895334879674507),(859,999901933358727307),(860,8191196624330261872774),(861,12550627462),(862,113811198787734),(863,132503769120943),(864,2580791),(865,18136064257745605194104854),(866,1414163272303042586),(867,3383631),(868,3416411),(869,2842967),(870,101167351947411),(871,16913465473),(872,16644055153),(873,2941271),(874,188030850367510),(875,1121528810917257389),(876,8523413693231168536719),(877,12349472829),(878,1040432130981970062),(879,309520072839564486373655674928),(880,842269348726947979),(881,134702188298408),(882,15704318051),(883,102816149790859),(884,98416425255046),(885,9150670557827942449320),(886,134702658117778),(887,100617059377294),(888,16644964481),(889,1126002723462226090),(890,102816686727315),(891,132505715417264),(892,8855437073808765796494),(893,2064477),(894,1126029113016426669),(895,16107872465),(896,3383659),(897,1121528814205796553),(898,136351858475181),(899,3449203),(900,4280036471257505914906),(901,70730351734178520023285898),(902,9298244509318241452204),(903,623997044324275582642374926505),(904,999901381925126279),(905,9298280537012527620276),(906,1135044010866049236),(907,5050894460773104542368099266248726),(908,38690090808160015501213752),(909,999912930018443345),(910,1126002723596443802),(911,9224425981984200106158),(912,153521189446292954884379688974),(913,72544146377539579370864806),(914,127006076756103),(915,1918659564040838266886),(916,32340684347767820887670790),(917,3416435),(918,3088755),(919,100949106390486919353589774),(920,3039591),(921,16643465271),(922,13577380161131920351280),(923,2941243),(924,6899911046515666509959),(925,1139543212648267963),(926,1666400589724663858),(927,1414163272303042602),(928,18740564079058214757646358),(929,9150584977888472383634),(930,8633913992245169733770),(931,93698170950976262201860146),(932,11437260581316170539030),(933,9224457533572756381866),(934,76171218804135863852040361),(935,1135039609732268201),(936,38689574254271261716135983),(937,1121523315976298665),(938,12081045679),(939,792729752087707787),(940,56826413423925238221193362),(941,136904701575337),(942,1126029114626760843),(943,1085497266394464432),(944,1126003273486385291),(945,1139543212648317098),(946,1058448728581857422),(947,1139548159443116093),(948,1040455773166624934),(949,76171219020334484220641449),(950,3481963),(951,103915594293390),(952,96218677321870),(953,8633913992245169840270),(954,9224218816400871252138),(955,8855437076007789084814),(956,3416427),(957,32644945196729962531840047),(958,132503769112745),(959,999917878961954887),(960,37783101309046415134425102),(961,9335169523759611076788),(962,56826413423925238221193367),(963,824254950485901447),(964,1135020363916157006),(965,1139548161054572731),(966,11437733460926311882774),(967,14020088508102268911676),(968,977397680795213975),(969,1035927977034801206),(970,1130531065322496166),(971,6936818041062444613771),(972,69521425950599287017750662),(973,623997044324487282614945054891),(974,13577366650333239574576),(975,11745247375),(976,1040449725315760270),(977,8191196638075767971982),(978,121510599155912),(979,8191349782456284356758),(980,114363102478511),(981,1035941725024346255),(982,122607896027314),(983,968389382498336903),(984,153521189446297461233054695446),(985,119311240364231),(986,9335178533709792370861),(987,38690090862205410053079096),(988,13872528072909483860024),(989,76473782579687361432944813),(990,67103352950441144355512523),(991,4722929496601049882683),(992,1130521717258764434),(993,136905573728361),(994,1126002722791047322),(995,119310837670039),(996,101167352160403),(997,4612231005665252327480),(998,4722789871817656352794),(999,13577744959299411337264),(1000,1126002723596443818),(1001,13356005721448725102666),(1002,1121528813870252208),(1003,1126034609567867050),(1004,1040449725517127830),(1005,999913480378343563),(1006,1035925232752582790),(1007,228707009282110),(1008,15200693646216236204092),(1009,1103504516601798837),(1010,38689094494809606832078874),(1011,38689094494807957900247062),(1012,38690090763120169191923762),(1013,1139547611365875916),(1014,71032878404550149388493005),(1015,11811659833),(1016,136901546647657),(1017,69521425955105635693084872),(1018,8486331036855090659496),(1019,13208413754460270772294),(1020,824254950418858126),(1021,1121523315976364201),(1022,4969507303327817624782860611878960),(1023,8560329705974331457736),(1024,113811198189643),(1025,76171514195260712118812839),(1026,128105722544297),(1027,101716571013289),(1028,1121528814205984976),(1029,827009236169686802115452338255),(1030,136905573990583),(1031,118207835979918),(1032,828762948696940713),(1033,118207634555014),(1034,12322888963682015502343),(1035,104575551798925882267222022),(1036,12416639148),(1037,76473782304935348033396906),(1038,6899879516919020281999),(1039,9224218816401273946282),(1040,3948071662766114136143),(1041,122058475790515),(1042,16711622828),(1043,136905574121644),(1044,4722789871817656352827),(1045,940939013525417482114633809979),(1046,114852675792873177769017395),(1047,93698245062271104039977015),(1048,12282159242),(1049,6862977020473640075402),(1050,188574029594706),(1051,828762948562706598),(1052,2974039),(1053,3984978661712146915407),(1054,999917878961684563),(1055,1085496718383251629),(1056,9224435015574619922637),(1057,2048215),(1058,14020088512500718198876),(1059,999917878961135687),(1060,999917878962192582),(1061,15772401851),(1062,1121523315976626377),(1063,132506990485680),(1064,1826894),(1065,103916064104594),(1066,9224214310052061986962),(1067,842273747646120104),(1068,1540287703315832911),(1069,619040748739955635969806680235),(1070,129205167038618),(1071,9298244509318174679241),(1072,132506721296433),(1073,139100905963688),(1074,136901815623856),(1075,8560329705972183711912),(1076,1040433780853498025),(1077,1139543212648366256),(1078,136905573728345),(1079,136903762043084),(1080,1121523315976560841),(1081,8560329705974532849870),(1082,1135044011470029001),(1083,5111783786803820587637561634480296),(1084,1139547610493149365),(1085,1139547609687875765),(1086,1135044009792250057),(1087,4722888954308798857278),(1088,842273746773524627),(1089,1612416766616059942),(1090,9335169526511208620205),(1091,16980467934),(1092,1121523865061089449),(1093,26296350451649647636430874),(1094,12215238719),(1095,9335178535360200933549),(1096,1914087023150121030),(1097,132503299317935),(1098,1004405533590266010),(1099,9224214306203972616334),(1100,1044962122311327951),(1101,75264635363109004216041640),(1102,1121515068766748853),(1103,102816686661805),(1104,9187564044322335940742),(1105,1139548161054695597),(1106,9224218816399394660499),(1107,69823804979453883109982342),(1108,136903627759817),(1109,8191291231262544846987),(1110,14832730313),(1111,8670969628123867496587),(1112,9298244509318241714379),(1113,569519521387313862849040892038),(1114,132505379938511),(1115,10402971706),(1116,132506990731433),(1117,1040450275608486035),(1118,1044962120431968425),(1119,8486335539904828006570),(1120,75264524637584925044097192),(1121,3615985225196395446294),(1122,9335178537559492624589),(1123,100067437764751),(1124,1049465169229701263),(1125,1139547609755197624),(1126,188022394642454),(1127,188022394642502),(1128,414378999440523286),(1129,71633577741663379651264574),(1130,76473782561672416254722220),(1131,1139547609419415733),(1132,136901815566508),(1133,1139547610493157557),(1134,2974031),(1135,227057741840443),(1136,1121528813870399686),(1137,136904768684201),(1138,76473782561672416254722225),(1139,136354006196424),(1140,138554908549300),(1141,9298280537014742220980),(1142,1121523863249158325),(1143,837770698043064486),(1144,131953543487662),(1145,1558297154291384379),(1146,4722789854223926747162),(1147,9224218816400803971211),(1148,9224430485583491883162),(1149,968387729405624455),(1150,1058449279075868826),(1151,8892380097151891718286),(1152,1085463729074946190),(1153,8486322025257252274310),(1154,9335178535359059763379),(1155,70729023460506727251017897),(1156,851283146192576679),(1157,8892389111500186714283),(1158,103366442475689),(1159,999913480378695855),(1160,3247018815225405685786),(1161,118210855911559),(1162,1049465169229701254),(1163,1058472918575866025),(1164,1126003273486385299),(1165,128658364219558),(1166,1896072624640639014),(1167,1666395640378646583),(1168,1630433364417462314),(1169,134702389682322),(1170,1121498574079033510),(1171,15975159617400802197518),(1172,13356577678601401155658),(1173,12322906978080524984390),(1174,4746653366775841281546916946067590),(1175,114912791191752),(1176,69520097640890996886749318),(1177,67102983830881295156723846),(1178,31131758528153741401669642),(1179,9261116806499120087206),(1180,109416679050699346069438506),(1181,130304208887976),(1182,67102983853410288678289542),(1183,1040455770549117063),(1184,96768768532615),(1185,1040432681274704047),(1186,9335137971074227364009),(1187,1139548160517611708),(1188,9187577558973266985127),(1189,117112015798472),(1190,70729023428980979902275750),(1191,1927573629823279130),(1192,111225898316026438285582384),(1193,139100771778736),(1194,1139547607473193129),(1195,1139543209426739369),(1196,9335178535360469491900),(1197,12765628835850359529498),(1198,56523739179593322934091839),(1199,131957033476281),(1200,13355929156955920621615),(1201,891425031574052344718489354278),(1202,1257657966064618541839491944103950),(1203,136901480038566),(1204,139104664404157),(1205,1117024664621293736),(1206,136904768684215),(1207,16643727447),(1208,70428415436174596618125454),(1209,837770698043023529),(1210,16644751449),(1211,128104850071694),(1212,139100570378413),(1213,968376736503939206),(1214,4726370957172189611122971573862534),(1215,8634076139426289926282),(1216,9298280541963685331113),(1217,6899915549014574153870),(1218,75564800543955386132258950),(1219,132503232192680),(1220,127557711626329),(1221,119311374590152),(1222,14362288217),(1223,1121528814205788361),(1224,8634008580482332213386),(1225,1053956125547159690),(1226,134702792351920),(1227,9187564045974489211056),(1228,532376786146502467953674535046),(1229,130306155331784),(1230,134702859387048),(1231,136901815558313),(1232,1612347497450889254),(1233,128106460790951),(1234,569519521350402341061121892486),(1235,139100503318704),(1236,1139511322851246248),(1237,846777347072164008),(1238,1067481767030907018),(1239,1022413884181790889),(1240,75264635363083714307678358),(1241,101167352135827),(1242,108202698242195238399959087),(1243,1085494518688964777),(1244,1139544861982556347),(1245,69520097645399546329940136),(1246,9335169516612718272666),(1247,16846184619),(1248,1139543212648169648),(1249,9224218816401475289258),(1250,101167351849095),(1251,851276548451647627),(1252,6936818046012461760659),(1253,76171551088751611135533226),(1254,1040432681274720431),(1255,8523238036351483216022),(1256,1135044010865787060),(1257,1135044010798645417),(1258,8486430115490425069607),(1259,139100771729578),(1260,828762948898177171),(1261,75264524642109965081100456),(1262,13825302603),(1263,102266795712559),(1264,1126029113016328365),(1265,94904624722236330264117295),(1266,76171514195260712118804647),(1267,139104597409979),(1268,1666390692912054322),(1269,626472924366146514227314466984),(1270,96768767647783),(1271,2048207),(1272,38689574294822351066873898),(1273,103916131229862),(1274,229255959732274),(1275,127558851551271),(1276,1121528813870317752),(1277,1135044011469758633),(1278,1121528813870096557),(1279,932341341542989959),(1280,16107184253),(1281,1121530462466654392),(1282,70126220951324129169359015),(1283,75566497648920365450494099),(1284,2596413379569129120463237673312303),(1285,75868692214837826289041577),(1286,9334894775044209442970),(1287,15705161803),(1288,1666385744035799095),(1289,9298244509318241558704),(1290,71335294344913888814252206),(1291,13208350699117684908079),(1292,13208918154320001032239),(1293,1139548161323180205),(1294,8228090128972771557530),(1295,8855491099955487432747),(1296,122608164462761),(1297,1139538811380236457),(1298,1135044007577395369),(1299,139104395657389),(1300,76473782584192612072652984),(1301,1139543212648358057),(1302,41875732781483902190681077404656787606),(1303,9298280532064926621865),(1304,21270183533375662950482306749323419710),(1305,626473226634517447120109551788),(1306,1022419382344016041),(1307,569519521387309359251695526038),(1308,1135044010865778838),(1309,413510662695571284177535238191),(1310,623994319813625056978570559544),(1311,9335137989765790867635),(1312,8486349051803691532462),(1313,69823657414512892748357774),(1314,1135039612953878697),(1315,76171514199764311947534510),(1316,1080994214576505000),(1317,1121528813870317751),(1318,9187582062569740214446),(1319,623997044287575754777094971572)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2514685,get4 s2514685 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2514685 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2946085812d075d 0x24f23a6c0ed0e99 0x7460e880070d9a 0x1b3619b835106d1) (w 0xb9c470885f1472 0x294e1cc8a4b0792 0x29563898a4d0921 0x295e004811303d5)) (q (w 0x189a52cc05d09d5 0x24ca52dc5f71056 0x1c9432a88bb010e 0x294a043c0af06ae) (w 0x19561118a471096 0x273a45dc05d01d1 0x2bc26649338cea 0x228e24c88a2899b))) (q (q (w 0x8ca118c0010461 0x411a42338002 0x8be000822e846b 0x19a22c9c0010b25) (w 0xe4448746698002 0x1cbe1c5872e921f 0x286a495c3891255 0x3c423849cf81a2)) (q (w 0x15de10f857688e3 0x1e5a197c081065d 0x3bc4e9479780b6 0x254626c895093a7) (w 0x27ea50dc4991465 0xe3452149fb81a2 0x1eee07887ba9467 0x136a278c39109e1)))) (q (q (q (w 0x9cc34c44db8002 0x27e112809e8d33 0x4e23f2c0010fc9 0xe2c50441398002) (w 0x1c8613987208717 0x20aa389c2230e25 0xe44496482b8002 0xa5e1c68296925b)) (q (w 0x256a3a4c0010e91 0x44f1495b8712 0x21f6159887c93c7 0x230a04fc0ef013d) (w 0x135c2e14387870e 0xe2e139838a8b87 0x205a310c2730c41 0x1bcc07943898712))) (q (q (w 0xa06140894a902f 0x9ec4e281af0231 0x824122823b01d2 0x107c22648c38416) (w 0x9a4478866c9297 0x290e0b381589413 0xeac07782210289 0x8242b98a36828b)) (q (w 0x15ce17484d28757 0x21a51bc6a9028a 0x2bc52c87d911ce 0x1d0c2a48358810f) (w 0x12140798a3f0a66 0x2bc1048a270416 0x121626982e9136e 0x12a22a4c4050c21))))) (q (q (q (q (w 0x1a841bd847f0786 0x1f7c2e082190c72 0x412c87cb0b9a 0x35442243c388c2) (w 0x165c27a86a100d6 0x16421e86df0b3e 0x18a42fd850308fa 0x356202846102f2)) (q (w 0x17141e0859b0f9d 0x35437d88450b7e 0x5e4314884b0c22 0xf0c2f786150c2e) (w 0x1854302896f0c2e 0xc7c41a44f58c26 0xe5430280970daa 0x1eda2cfc84b0c22))) (q (q (w 0x134c461820f063e 0x212c30883950b3e 0x167e307860502f2 0xefc0d98163045d) (w 0x11fc254874f0fea 0x864277837d06f6 0x17042d885bf041e 0x96446f87cb0a0a)) (q (w 0x183c2cf85ef0002 0x58e30b846102f2 0xdee364872b07bd 0x1b5410780971265) (w 0xdec2d985570906 0x212c30886fb063e 0xefe30b84610c0a 0x58c1df87bf0bdd)))) (q (q (q (w 0x185430b84610c0a 0x58e27a860512de 0x14e4308840901d5 0x86410d8463110e) (w 0x1c6423f83090616 0x173431c8439087e 0xeba10cc4cf0b36 0xe6409d84b301ea)) (q (w 0xedc31b88870c22 0x1aa42f780010432 0x18540bc86130c52 0x255c079421b92de) (w 0x98c24d87bb0e3e 0x1c6432982348613 0x1b541db80c7012e 0x13bc2ac84d305d2))) (q (q (w 0x409d85050b9a 0x221c30883090bde 0x25bc30a81790436 0xe820b1c1630c0a) (w 0x5ee1ca83e902f6 0xd741b486ff0781 0xdbc22f89dd0926 0xf3c37d831f094e)) (q (w 0x18fc350817b0c1e 0x165c2b086310e02 0x18a41db84390b2a 0x19543098a55080a) (w 0x5e430b86050446 0x294c309421b8c22 0x4740d98629070a 0x96409d85050ea2)))))) (q (q (q (q (q (w 0x88c10d85ef0002 0x18440bc861702c6 0x1bec18f88288437 0x86c42585ef0002) (w 0x451d421b8c0a 0x184435485ef11de 0x184c3148a090446 0x5e40b1821b01a2)) (q (w 0x18fa0b1c21b110e 0x1654318870102f6 0x17020bdc40512a2 0x86e30a86170df6) (w 0x1c62184c3070e5d 0x10a2185c98d0c6e 0x69c2ed438582e6 0x8dc070818c877f))) (q (q (w 0x41447782070416 0xefc13d80ef0bb6 0x8121dfc22102c6 0x92211bc23701c2) (w 0x90407443c18406 0x5340c38831040a 0x36c1e04187830a 0x1e7c0ca810d12ba)) (q (w 0x17bc13c81871392 0x118451841878002 0x185c30986110b86 0x25d437d8197030e) (w 0x8160e48008830f 0x16c06e80610492 0x17ba1e0c1430322 0xc2c51e43df8002)))) (q (q (q (w 0x3cc1e083df08c7 0x61c336827b041e 0x25d40b185db077e 0x43c1ee41878c2a) (w 0xefc1cc81870783 0x205a0c3c1630bb6 0x183a23fc49d029e 0xf7c30b86130a62)) (q (w 0x68c23f861512ea 0x4148447f84f6 0x120e3e586168523 0x25d4107829108c5) (w 0x176c0c383bf08fe 0x76a148c61502c6 0x1b740c7827901c2 0x43c26983dd07ea))) (q (q (w 0x58c2ed81870522 0xf0c2f74187877e 0x25d42cc86170c26 0x27cc49b42918c2a) (w 0xa421e1c10f09a6 0x9220c3c187077e 0x63c0c881fd01ba 0x87437580f302d6)) (q (w 0xa463be86bf0356 0xefe0b181870bb6 0xf7c241861d0c19 0x64407a89750f56) (w 0x3cc0b58417031e 0x6ac107821d0dd6 0x1df41df85db0d7e 0x3ca1dfc163030e))))) (q (q (q (q (w 0xbd435344638286 0x26fc34f844d076a 0x63c0c980f302d6 0x1afc08781ab043a) (w 0x1df41df84d30bb6 0x63a1dfc18702c6 0x166408286ef046e 0x58c2ed827704ea)) (q (w 0x13e430b4237877e 0x1854201863f0b7e 0x9dc12986eb07be 0xefc13a82370e9e) (w 0x58c2ed83c3030e 0xb220c3c3bf04ea 0x18dc0bd423780be 0x183c30a86170c22))) (q (q (w 0x18a4309417b8c26 0x185c2dc86108593 0xb240bd43bf8c26 0x138a0bdc84b0bb6) (w 0x185430b84610c6e 0x16c4bd43c38c26 0x7241058319021a 0xc6605784cd006e)) (q (w 0x70c23fc10501e5 0x120e44f82090416 0x2bc241820f0785 0x5ee0bd81870632) (w 0x26ea1e1c56f0749 0x142a253c8ef024a 0x5ec2f7402f805e 0x138e12c821a8953)))) (q (q (q (w 0x1702253c8f1094d 0x12a4000825906f2 0x13bc52d44a98c2e 0x1b2431f85bf0a0a) (w 0x5ec2fb80010fbe 0x296406a417b8952 0x13340e4861114ae 0x1bec2e540d5815e)) (q (w 0x354425861108c2 0x176c0c3817b1096 0x96c27240d58c2e 0x16fc29f819d077e) (w 0xd8c1b0837d0b2a 0x1f2c0af85cb0c7e 0x1844079840508c2 0x88410e820f006e))) (q (q (w 0x212c06a85db0c2e 0x250a06ac613030e 0x3541e0822114a2 0x3560bd884b0732) (w 0xf7c30b84e30bdd 0x21a206ac0d502f7 0x69c4a1419d8442 0x35430a43638442)) (q (w 0x1bec46986ea81ab 0x230c1108279006e 0x3540c380af09a6 0x18540bd861708c2) (w 0xdc057893286fb 0xd7441e837a877f 0x83c23086430fbe 0x24cc30b86110df6))))))) (q (q (q (q (q (q (w 0xdf442583bf015e 0x18540bd818701aa 0x3bc110874c82f7 0x8842cc829086fb) (w 0x3540bd81ab0642 0xf41f889ac8523 0xc4435e80670322 0x51422786710ce6)) (q (w 0x1bac26981ab015e 0x3540bd81ab06fa 0x25ca0a2c291030e 0x51c13841878442) (w 0x250c10e80f30286 0x514087818f06c6 0x35606a817b0356 0x22144d541458d52))) (q (q (w 0x129a0bdc77d0356 0x1fda138c14504f2 0x101c154836104fa 0xe54334843f0e6a) (w 0x184431b89510772 0x17bc309860f0c2a 0x16dc2cd85db0592 0x14142e684cf0a32)) (q (w 0xd0413d820f006e 0x9c40a285db02c6 0x184431b89a084e3 0x16dc13ec6130c1e) (w 0xf7c2ea85cd01ea 0x221c0a2827104ea 0x20443fa427181aa 0x18dc0cb82188523)))) (q (q (q (w 0x184c30a82690cda 0x25e44ba83df01e6 0x9c40a2818701aa 0x94c098822e8433) (w 0x184c18586148553 0x51410c83df041e 0xc2e4a6818e8433 0xf7a190c1a7120d)) (q (w 0x83c4bc4361828a 0xd8e30780f30772 0x2bc10580f504f9 0x8742e685b70432) (w 0x61c1b0861506c6 0x184c06a8271028a 0xe7a138c0d5110e 0xe542e685b70efe))) (q (q (w 0x183c30886370002 0x221c138835d0bde 0x184c0a280d50432 0x58c0578a368433) (w 0x9c62ed821901aa 0x19141fc884f125d 0xc8449b84131382 0xe5c11081050dde)) (q (w 0x22144d380f302f6 0x51410c82710356 0x164334417b81aa 0x17ec28285190592) (w 0x17bc0008399052e 0x176c0b183e10bb6 0x3540bd8887028a 0xe640c383c0828b))))) (q (q (q (q (w 0x5ec44381450d52 0x11543f2414581aa 0x2774063848106ea 0xedc2428087041e) (w 0x4ec0b182e90796 0x18e4330856907c2 0x426986150b9a 0x51435485db0bde)) (q (w 0xdaa043c0d502f6 0x2a410680890502 0x5c00482f50542 0xed412181931296) (w 0x6ac08789a701e6 0x26dc1cc83cb010e 0x221c0a284d305d2 0x92a043c0d502f6))) (q (q (w 0x215c054c207030a 0x1bd435b8008828b 0x93c1338a0c82c7 0x524506417b8936) (w 0x814126417b82f6 0x93e06780088433 0x22aa026c30d0099 0xc7c4f442718082)) (q (w 0xa86459879884fb 0xbe413f82d70cf9 0x4140c742d78076 0x5a450d41a98352) (w 0x23dc10c43618ec6 0xd8e0f089048433 0x9ba1b5c8b505f1 0x4ac231426f872a)))) (q (q (q (w 0x1eba1dfc193032a 0xc9e2a28005064e 0x3ca128c14d04a1 0x127a1e0c7550d3a) (w 0x17445743e18d2e 0x2ec047802487e3 0xf2443940258172 0xebc0928980811f)) (q (w 0x1c9a05dc9db0792 0x53448143f9836a 0x2b4031880e880f 0x118e03d863e88ab) (w 0x120626c84d50c49 0x121626a84d70c45 0x1ec063825909b5 0x1452253c13b057e))) (q (q (w 0x16ba254c07b01fe 0xf5444442d985b2 0x12062408626899b 0x213a26ac5490c25) (w 0x9fc45644d98826 0x111622285da89c7 0x2302240c4850901 0x1daa242c96d07aa)) (q (w 0x135430b44f581da 0x142e500861689f3 0x180228ac07b0f99 0x1ec1a245318f12) (w 0xdce03d8372868b 0xdba1b8c07b06e1 0x1ec1a4436f80f6 0xd2e03d834a8693)))))) (q (q (q (q (q (w 0xdd21a3c07b068d 0x1ec175437580f6 0xbb603d82ec85d7 0x1f9a177c07b05dd) (w 0x1ec3f4453980f6 0x141603d85048a7f 0x1f7a2a2c07b0b99 0x1ec330454980f6)) (q (w 0x133e03d84ce8adf 0x20aa2cbc07b0fc9 0x1ec40a459f80f6 0x16c603d880a8b5f) (w 0x23ca2d9c07b11bd 0x1ec20745b980f6 0x170603d8648881f 0x18ca2e6c07b10fd))) (q (q (w 0x1ec2a0460d80f6 0x136e03d84da8a83 0x13a223ec07b08f9 0x1ec1f144e980f6) (w 0x187603d875087c7 0x27c22e1c07b0b85 0x1ec259462380f6 0x189603d86988967)) (q (w 0x23d2310c07b0c41 0x1ec1dc462780f6 0x172e03d85ca8773 0xdea10dc07b0435) (w 0x1ec043437b80f6 0x1ee03d80d4810f 0x3cc42b87d10411 0x201c10540d589a2)))) (q (q (q (w 0x65206ac0d5020a 0x72410180090026 0x18ce00987868c63 0x15ba284c9c70a11) (w 0xf5447146378ad2 0x18fe113889c8c73 0xf5411488eb0c71 0xd1a321c0d101de)) (q (w 0x1c82276c4cb09da 0x31c26d464981fe 0x1fd40ef89ba89b7 0x5408d46539182) (w 0x128c4b040158322 0x14443438779045e 0x128e1ca813b0cd2 0x20343fa81e11375))) (q (q (w 0x64232ac2231496 0x207a330c18f1192 0x254c24d8263044e 0x19ce24d881a8ce3) (w 0x19f615f813b0c19 0x1a660c089f705d9 0x133626684850ca9 0x195610f863b0925)) (q (w 0x44c14e884b1235 0x18ec173429d8e4a 0x5c43ea463b843e 0x25b4043469d9012) (w 0x1bd600387568dbf 0x222cbc13b0b2d 0x15b4175470180be 0xbf402680428adb))))) (q (q (q (q (w 0x8240868204809b 0x127447c47198416 0x225c3b880f28e43 0x196c1754743829a) (w 0x1d3611282088cb7 0x25723a8c0dd0cb9 0x1e8c07447578222 0x1e8c00e870a8ed7)) (q (w 0x254045477f9096 0x1e263e088428f0f 0x24823ccc31f0a29 0x183a3d5c44b072a) (w 0x1ebe143828b0766 0xdd23dbc83b0c1d 0x78c26147bb863e 0xb2e16a82ca8f7f))) (q (q (w 0x56c001805f1349 0x2841a547cb82ae 0xa1440487ec8f9b 0x63a3e7c98f116a) (w 0x6cc11a4015802a 0xc7c06389108fa3 0x3fc0de85a28fb3 0xa1c17745a38996)) (q (w 0x21449e47df876a 0x1b4c46647e5800e 0x82407a80970742 0x13b21d0c1df13e6) (w 0x31c38444ed837a 0x183602c860c8da7 0x1a428f808501d1 0x147e0528007000a)))) (q (q (q (w 0x1772384c0cf02f5 0x4e609c85f10c4a 0x251a3f3c7db1175 0x1434447e98826) (w 0x1fb623185948d13 0x25dc1d747f7887e 0x64a1eec3dd0db2 0x15741a546d98eaa)) (q (w 0x202e1bb83709013 0x2432273c4e70a91 0x51413d480f8442 0x97c44f84d1101e) (w 0x203e2a784ce828b 0x113a032c0650efd 0x78c476477f879a 0x9840d187749023))) (q (q (w 0x89c13d47758286 0x205e3b684ce902b 0x101426b84630fc1 0xabe15783688fc3) (w 0x1e0a044c089039d 0x206e24d89c302d6 0xe5a414c11113fd 0x37c269482b922e)) (q (w 0x20f606f884a906b 0xb7c422c99f01e5 0xb7e0a188d503c2 0x21a6078846d11a9) (w 0x133c3b682bf07d5 0x264c299819290ff 0x118c327453380ce 0xb9c47489f88c9f)))))))) (q (q (q (q (q (q (q (w 0x22ae1f789c2913b 0x16ee12685bb0495 0x197439080190dd1 0x13da457c70b115b) (w 0x82212dc25b04ba 0x41442b80f303c6 0x7f40b144f784c2 0x86426881430492)) (q (w 0x3a20b1c4f7021a 0x58c42b82490316 0x43410c84d1020a 0x58e08686bb09ee) (w 0x63c403816d01e5 0x5340b1816d83c6 0xefa0f1c7970906 0x83400481c300c2))) (q (q (w 0x78c0b1820b1102 0x78e168859082c7 0x2ac00486bb04a1 0x220fec163014a) (w 0x58c05280ab0dce 0x86610e80f30256 0xefc0b680e70491 0x3c40b181ff0402)) (q (w 0x18c2073c2190286 0x7f4101819500b6 0x120403d416d82c6 0x1ee0b684d10936) (w 0x58c03d814d1061 0x5b607381ba80f7 0x5ec40181e908c9 0x58c10181050492)))) (q (q (q (w 0xc35d807b01ce 0x5b40a6805b0dba 0x5b40a6805b032a 0x39e40b83ec80f7) (w 0x6420b1c5190a09 0x22643d084470082 0x5b602d80af0776 0x1baa0ddc4d512a1)) (q (w 0x5120fec0ed083e 0xf44b84145843a 0x86603383910fb6 0x8dc4be814d0f95) (w 0x137c00182190cd6 0x3bc0338391043e 0x245447f421981e2 0x19c1c8800304e2))) (q (q (w 0x56c053876a846f 0xbf448783f70a0e 0x24540048193088e 0x8dc1c884d300ce) (w 0x268c3b5815a84a3 0xbf4487853d07ee 0xefe1c884d300ce 0x268c18083f70599)) (q (w 0xefc18684470326 0x134c033823704a2 0x268c48742378722 0x86411b819512e2) (w 0x3c407780670792 0xf404886bc846f 0xefe15b83d884a3 0xfde527849101de))))) (q (q (q (q (w 0x2292240c65b0879 0x54c3b0407f80fe 0x141e48e854489ef 0x70c0d481a5031d) (w 0x6a64fd88c0834b 0x17fc2fe827d0bf1 0x18c6372860e8a7b 0x8121c3c3870c09)) (q (w 0x5340d242058156 0x196e24e874a834b 0x6940e1889d0351 0x344102820303fe) (w 0x1b963188386834b 0x1b92375c05d0dc1 0x1b9604b80af0366 0x143a3a5ca230e11))) (q (q (w 0x185c27c82530c52 0x21dc512827b0c26 0x1bac0ff896d0e96 0xd740d28203040a) (w 0x2344302450f8dca 0x1bae15c86fb0dcb 0x10a0b7c16f0d15 0x3cc0a4816f0dd6)) (q (w 0xed43fd82870e12 0x25c0e1805d0a1e 0x81406780af0406 0x1a9c43b40438732) (w 0xc10181ff0e12 0x17610280af034a 0x7fc512882304f5 0x5be354839900ba)))) (q (q (q (w 0x69651782631441 0x10c1cc805d02de 0x3cc0d2884a8087 0x33c0e1804310ba) (w 0x140c3094043840a 0x5be1a882a480bb 0x69611283d513a1 0x8940d28a2d0415)) (q (w 0x69602181c301e6 0x22520ffc7990c09 0x896111820581be 0xc7c3dc872d0e79) (w 0x1b3c30a86170c0a 0x8141078223071e 0x37c4de42058366 0x3ca102c205044a))) (q (q (w 0x70c13182259442 0x70c1124351840a 0x1bec2d041c3840a 0x185430b838f0c0a) (w 0xd440d981c304a6 0x70e1028351034a 0x220a2c14508fd 0x97c38f8153065e)) (q (w 0x51426880f30de6 0x54e09489d0828b 0x193a102c1c30f59 0x37c50e435188c2) (w 0x70c102821d0442 0x41411088368387 0x3943b74205834e 0x88c23fc1a304f6)))))) (q (q (q (q (q (w 0x6440b581508a1f 0x26341dc41518db2 0x17bc3078001071e 0x39436c43b98c2a) (w 0x11fc10783b9021e 0x70c07886f10c26 0x3c40a843b98a1e 0x143c1dc80e50346)) (q (w 0x86e000821a82a3 0x3cc10e81df0f59 0x13021dcc151040a 0x185223fc4d10fc6) (w 0x6144f284290376 0x166c071820b0412 0xe5c23f861709d2 0x65c30984d10c1e))) (q (q (w 0x6ec07181da8377 0x8741dc86bf0cda 0x17bc0a8820501e6 0x16544a841bb8386) (w 0x185436881970b66 0x183c30989b10cda 0x76c44981e103be 0x3cc10e80e30412)) (q (w 0x17bc0dd8403040a 0x1c4a0a8c1510386 0x70c13641bb8252 0x3cc512822304f6) (w 0xee630e8610840b 0x10a611181c311dd 0x1874219811d0b55 0x169431884590276)))) (q (q (q (w 0x17bc309860f0c22 0x6cc0e181510bb6 0x27c06880e30e9a 0x70c111827b04a6) (w 0x117c25c8a35142a 0x2d413d84291292 0x3cc10280d1013e 0x27e11181c302a2)) (q (w 0x82c06380f512c9 0x17ec31480e300b2 0x17bc00082230722 0x70c0a885db0c26) (w 0x131416a87ea840b 0x184430b89e11146 0x140c02c867d04b2 0x426883910bf6))) (q (q (w 0x184c0b8819704a6 0x70c0a885db0bde 0x10a604f825310ca 0x10a410281b30f59) (w 0x1a5430842058446 0x82c02c86fd01ea 0xe4407185fb125e 0x40a885db09a2)) (q (w 0x6cc12981c30bde 0x27f4427844d0fea 0x8140d6827b02e6 0x27c076822302a2) (w 0x406381fe813f 0x70c36786fb0bde 0x131416c831083ff 0x7fc20f884f089a))))) (q (q (q (q (w 0x6b4268838f0722 0x81413581fe840b 0xee42f74205871e 0x184402c86948773) (w 0xee426585fb0bde 0x3d409481b310d6 0x6bc071820b0412 0x176c129826d01e6)) (q (w 0x81440c83910386 0x814112809f02a2 0x3d43d74205813e 0x1cd41768181076e) (w 0x17ec314850300b2 0x133c28c85510b36 0x184c00085050ade 0x81437885ef0c0a))) (q (q (w 0x5442ed838f0722 0x17ea102c09f0386 0x17bc3088617094e 0x5442ed83910df6) (w 0x1edc2fd42258386 0x110c3ff86110c0a 0x13041cc84e30806 0x8244ba81e106c6)) (q (w 0x269c06880e3071e 0x13441c8822504d2 0x2562112c205043a 0x81410e82690fc6) (w 0x110c336436389a2 0x12441cb86530166 0x3c407784d105ce 0xe3c0ff87e3043a)))) (q (q (q (w 0x5440e1822506c6 0x17ba0ffc205043a 0x28242854225888a 0xd8e0ff820502a2) (w 0x20ca176c30705d9 0x43c35380030d3e 0xcdc37b83688773 0x242214c2e713f2)) (q (w 0x10ce00d814d1332 0x185c27c87fd03d9 0x184c26280930df6 0x14a430887770dfe) (w 0x6ac0d382790a76 0x8f41238241032e 0x740ca81930cba 0x132c00080cd116e))) (q (q (w 0xc0c28d80670722 0x50c46c423d8f52 0x184a123c1910b32 0x91c0cb81ab0f3a) (w 0x18542ad89d30b36 0x185c18f85cf0696 0x184430284d30936 0x2445680a7125a)) (q (w 0x1af404b801b0866 0xa1c18183df047a 0xe440f7851b0f52 0xa1c468423d80ce) (w 0x1d5413286fb1326 0x1c4568081012e 0xd2a132c06701b6 0x16142ac8433863e))))))) (q (q (q (q (q (q (w 0x268c22784f907d6 0x184415c828705e2 0x644098819303de 0x22b44c842f180ce) (w 0x99404b82f100ce 0x1c45682b90c0a 0x99606d80a700ce 0x99424d82631309)) (q (w 0xc52132c0db000a 0xb1c1dd81ab055a 0xe4400480b10dce 0xc00d88ae855b) (w 0x36c0338391055a 0x22132c1ef04ca 0x3a435b80cd00ca 0xf7c033839104ca))) (q (q (w 0x1d5c32e4065847a 0x19603285fa847b 0x19603282730bb5 0x16a41bb856906e1) (w 0xc7c0b8845d098a 0x6a44f286310c0a 0xa74193873904f6 0x22dc4258239048a)) (q (w 0x82c0d985fb0bde 0x21c11180010412 0x5c606d80bd0996 0x98412f815301e5) (w 0x132c043822304c6 0x22d419b82e682a7 0x42c13881b11496 0x924520827b0292)))) (q (q (q (w 0x81c2fd800902a6 0x2ac05285ef0086 0x132c04382230002 0x724347415382e2) (w 0x3a410489c50bde 0x21c111817102a6 0x54e42884cb0002 0x54c032c0650bc1)) (q (w 0x18b419b865882a7 0x76c10c41718922 0x5c436f41a98aee 0x137c00180670432) (w 0x5c61c880870446 0x195431d862f0135 0x1b74087804104e2 0xf040d480af02e2))) (q (q (w 0x1bbc043822309be 0x19c1c880650996 0x33433341a982a6 0x54c03280010bd6) (w 0x260c07942658352 0x13443fc88970e32 0x1940a9826501d2 0x99600081a90bd6)) (q (w 0x4140c585990491 0x42f5815300ca 0x3340e4820d0352 0x19400081a90bd6) (w 0x54c13280610012 0x257428480d4841b 0xc2ec86b7029a 0x1940a98179041a))))) (q (q (q (q (w 0x35600081a90bd6 0x176400086e10bd5 0x35405580a50012 0x6a40a9817900ca) (w 0xd7c2498600841b 0x2044298426586ba 0xe842ab83b706f6 0x7a41bc8265119a)) (q (w 0x1dbc1ca80f3063e 0x1c8412486030bfe 0x414101820102f6 0x53436e85fd041a) (w 0x29400485d9019e 0x17e406a80970156 0x1940d485eb0632 0x132c000815302f2))) (q (q (w 0x3560a884d280cb 0x784079897913c9 0x8244d881db020a 0x54e04382230416) (w 0x293a0bdc90701e5 0x175423284af03d2 0x21c111894304f6 0x2bc0b840d581aa)) (q (w 0x21c111810f149e 0x2404d827082e3 0x65437c801b0532 0x26c00987008137) (w 0x12441fb82b70027 0x23bc040865503c2 0x21c111817112ce 0x4e00983d88137)))) (q (q (q (w 0x20432a8879056e 0x21c111896711de 0x1194236875482e3 0x21c111809b02e2) (w 0x54c2fd80d5034e 0xc0416982fe8137 0x12441d486f881ab 0x54e0438223101a)) (q (w 0x1be4519829506d1 0x35418a4171866e 0x1b7c1e783a905fe 0x88c148815302e2) (w 0x10fa0d4c203010e 0x118c2ca86130c52 0xedc1d482ff0606 0x5c40a942018dbe))) (q (q (w 0x12bc4e841718402 0x5c43fa89490252 0x21c11181a904f6 0x54a0b8c4d30406) (w 0x3bc08c8087149a 0x12ca08cc01902e2 0x38408c41538276 0x5c647888ee8233)) (q (w 0x464043822310ca 0x46404382230baa 0x96406385408233 0x8d20d4c8870c2e) (w 0x8363438201818e 0x184409d817d0a22 0x3d40a941a98352 0x3d431481a882a7)))))) (q (q (q (q (q (w 0x46410481b30416 0x184c2f780870446 0x19404d85fb0bb6 0xce403b80928137) (w 0x11b413488d703da 0x9ec4b4894880ef 0x88410581250216 0x4742af86d48233)) (q (w 0x17bc30880af0276 0x94c1ae88870c52 0x4a42ed827b1112 0x25c1108105024a) (w 0x88407788ef0232 0x142c04d41198c26 0x46604d86f10232 0x4a08ec6f10135))) (q (q (w 0x26c423282b713b2 0x2824236887911ae 0x18ac17c40138446 0x6a624384c70f4a) (w 0x31c10486870fa1 0x3540be80e10a22 0x17bc30882850276 0x11ac07a85db0446)) (q (w 0x23bc1d481a9101a 0xe6443882231412 0x6a64328197110e 0x25b444c846b06d1) (w 0x219452481a90922 0xe6443880f304d6 0x88c50488871376 0x47408c80650bf6)))) (q (q (q (w 0x1f1c1cc87228353 0x235c4d88465056e 0x25e4079846d10f2 0x4c47742658446) (w 0x3ca009c223021e 0x25e4132801313d6 0x88c08c81a9110e 0x4e04d850b023a)) (q (w 0x1a24070816f05fd 0x26e4f98865088e 0x12441e9880d05ce 0x259c10580810dda) (w 0x88c47780130446 0x2bc30241198d9e 0xf4c04d86a2823b 0x1bb4173880d0922))) (q (q (w 0x88c4b3820b0102 0x26e0098119010e 0x15dc17384470cdd 0x88c10181c503c2) (w 0xfc417b83688233 0x22d400480e1015e 0x292c173846f014a 0x46410482910032)) (q (w 0xb9c3fa40a58446 0x29443281df03d2 0x27f407940a58446 0x3cc4fe86528233) (w 0x2944c3822310ca 0x5be3678086814b 0xdf4009809b014a 0x282c174409b8026))))) (q (q (q (q (w 0x134c052c77d01de 0xc1434741a98026 0x20e436a41c581c2 0x1344ba82b907da) (w 0x82c04b80db015e 0x1f740e289d90012 0x18c0558710809b 0x1844318804c838b)) (q (w 0x18144ba87d8809b 0xbf414382990572 0xba4347844705fe 0x71402684d30f92) (w 0x17bc0d480f3134e 0x221c112881902ae 0x136009809b01a2 0x1f642af82bd09fd))) (q (q (w 0x25d404b8287119e 0x55e07483010c0a 0xa401980350cd6 0xf43d081568067) (w 0x184401981770082 0x3c401880290bde 0x83c186815d01da 0x107c0fe826b1296)) (q (w 0x3440268a27035a 0x17ec009809b110e 0x64c17a83b48053 0x11c44a5810f0732) (w 0x21c07986cf03fa 0x6ac10e82230442 0xce4bc89a88063 0x250c35f82191021)))) (q (q (q (w 0xd60b781ab0062 0x5cc22682f307c1 0xd407981690ede 0x250c35f803309a6) (w 0x191201ac1ab0062 0x24dc04386cf0826 0x1bbc0bd89fb072e 0xd407780ed020a)) (q (w 0x6ac01889430d7e 0x214400980290bf6 0x70c425871e8027 0x70c35440298936) (w 0x21da01ac0130063 0x88c4328a41144a 0x1360e184d2807b 0x97c07981bb040d))) (q (q (w 0x5bc11182610476 0xe0c004409b8386 0x3844e482490752 0x6c407881670e26) (w 0x88c10382090226 0xf64328a25007a 0x28e41db87ed0871 0x21940cb803d0086)) (q (w 0x212c26a804d0136 0x19430985fb0c2e 0x70c01a816f0a16 0x36c124403d8026) (w 0x3cc12f866d030a 0x120c0d28207020a 0x5bc111803d113e 0xd600981c3006a))))))))) (q (q (q (q (q (q (q (q (w 0xf64b380430415 0x217c36640438446 0xe6452582e711c2 0x19b442586bf0522) (w 0x27ec079814504be 0x1b5c0d287390412 0x4c11180d10086 0x1aa40b74035806a)) (q (w 0x4c0e180350026 0x187c13e861a8027 0x1360788672806b 0x3a204dc06301d1) (w 0x126c3c5414580fe 0x57624c895882af 0x10020b9c49d09ed 0x52c32d41a9893a))) (q (q (w 0x7161c888ba8377 0x26a0fec2730cbd 0x434a409b8722 0x81e07683208407) (w 0x19210cc58100c9 0x292c24242218f02 0x9c652584cc84cb 0x1d0a14ac4d70b95)) (q (w 0x99c40d429d819e 0x1de113807684cf 0xb7a156c9fb0ca5 0x9cc25442bd829e) (w 0x87e10f89ea858f 0xa7216fc4990fd1 0x3c4133429d80b6 0xab611182ac84cf)))) (q (q (q (w 0x132215ec49b0579 0x22d422742f18792 0xbde38286aa85e7 0xbe61f585830305) (w 0x130a182c1ff09a5 0x96410d431580ea 0x5bc0e186170bde 0x54413483148437)) (q (w 0x1bc218ac087040a 0x86e10d8315060a 0x164063868102fd 0x4c10e89a7032e) (w 0x3ca10ec5db0bde 0x252a052ca27014a 0x131c23982790502 0x29440c8275083e))) (q (q (w 0x1aa42658225043a 0x5bc04384990de2 0x4c172821b09a2 0x90c4188174860b) (w 0x107c08783b9098e 0xcc0bd8275110a 0xc1410381ab134e 0x1aa437884990732)) (q (w 0x86c268808702de 0x1d7a019c01305ca 0x4c17281ab05b2 0x5bc25880870de2) (w 0x213c188417589a2 0x3cc13c894b05b2 0x5d4112821d014a 0xcc25884b50efa))))) (q (q (q (q (w 0x1aa400982e50c2a 0x21c37884990996 0x7fc26984d102de 0x5445048204814b) (w 0xcc1c086f1010e 0x10ea019c0a50c2a 0x15b41b940878806 0x26ec07a803c814b)) (q (w 0x9ec2ed81970302 0xcc111826b12f2 0x185c07680f10996 0x23ba0b7c4d70a32) (w 0x10d41d180f50086 0x5bc2a985790e5e 0x3c4009828b0736 0x185a0b7c0330446))) (q (q (w 0x88c05a417589ae 0xca05ac0ef0066 0x87c079417b924a 0x176c3148180840f) (w 0x1aa40bd80f5020a 0x140c39785530a32 0xd8c00984cb05ca 0xcc1cd820701de)) (q (w 0x140a0b7c16f02ea 0x1aa40ce417b85ca 0x81610280f30c1e 0x6cc1da8393070d) (w 0x11944e680970f8e 0x87c1ae8a091362 0x814077846d11ae 0xcc111801305ca)))) (q (q (q (w 0x5d60b781750682 0xf43588113116d 0x8160198223045a 0x140c4438a0f05d5) (w 0x154400982e506c6 0x23bc07a81810a2e 0x65c0b3860f040a 0x9ac4bc827b0bb6)) (q (w 0x5d4078816f0996 0x135c30b80330446 0xd8c354850a82df 0xeac39281d082eb) (w 0x4c17280f112f2 0xcc11180af0412 0x6c4087820683a3 0x2bc105812503a2))) (q (q (w 0x24c20e8c0330446 0x67408481050a3e 0x21944d3826b01e6 0xb94057820b03a2) (w 0x181401982230026 0x5d4082c3630a16 0x1642ed410982de 0xcc111801312f2)) (q (w 0x26fc05586a682df 0x21a408781db0dba 0x61c079820704d2 0xd8c02c85db110e) (w 0x4c172861702de 0xd0402780330446 0xa2055c4d7020a 0x49442b80f30152)))))) (q (q (q (q (q (w 0x254c131849b02de 0x424055803d0c2e 0x184c019822309ae 0xcc02189248053) (w 0x87c3e3891a8153 0x4c17280ef11ae 0x2ae01982230416 0x18cc1da83f50e89)) (q (w 0x1a2c2aa8864820b 0x25e44dd41098066 0x88c05a821f01e6 0x18a416e416f8066) (w 0x133c0cec68d02eb 0x3d430985ef0002 0x269c01485db0152 0x4c019822312a6))) (q (q (w 0x254c13580f312e6 0xcc1118865134e 0x221c05580f283a3 0x88c4bc810f02a2) (w 0x7440b780b50066 0x184205aca090157 0x27c44380a902a6 0x176c2f78001016a)) (q (w 0x65c01480330156 0x1fd2018c03103a2 0xc4019822313ca 0x27c0778802813f) (w 0x7ac01880330446 0x7aa04fc0330446 0x13a2054c0330446 0x7242f78001033a)))) (q (q (q (w 0x176c30b86130026 0x244d980f50062 0x88c04f80a90226 0x6c082409f8066) (w 0x10c26986e9138a 0x88c08789cd03b6 0xefc24840a98066 0x293c0c381e10caa)) (q (w 0x54405480310446 0xcc0218967013e 0x200c3e480088157 0x54405482230062) (w 0x27c055810d0066 0x1a1c364859e813f 0x42d985490b7e 0xc401486170bde))) (q (q (w 0x2ae40783088153 0x252403d8a4d1005 0xcc11180a9007a 0x88c0b8407b8062) (w 0x219205ac0330086 0x10c11180b50baa 0xfcc1da40438066 0x250c3aa86550f8e)) (q (w 0x4c172820b0086 0x1ec04f80330446 0x277402c84808087 0x184c00982e50a06) (w 0x212c308861709aa 0xc408785db0386 0x42c08481970052 0xa6054807b0086))))) (q (q (q (q (w 0x217c213829108a1 0x344111827f056a 0x1afa018c0330052 0x88c01e80291212) (w 0xcdc3c840438066 0x99445084910062 0x212c0d282090086 0x88c01e86d70e72)) (q (w 0xa40ff803301a2 0x1fd405784288063 0xcc11180290412 0x9b44fe82ac807b) (w 0x5e43a7803d03be 0x344111803110ca 0xbc201ec0330052 0x88c156804393fa))) (q (q (w 0xcc432802901a2 0xc7c08e820880f7 0x1bec2c985b90366 0xa406886170446) (w 0x27e01885ef0066 0x60428886870d92 0xc42f7800100b2 0xf40cb80f50026)) (q (w 0x19a42518162807b 0x9ec31d81970c1e 0x6cc11185d511de 0xc42f7800112ce) (w 0xa4068861700b2 0x2a6009803d0066 0x27e2968567013d 0x32415c85d30239)))) (q (q (q (w 0x4c409980eb07fa 0x6040bf810101f2 0xe5c221809f0d1a 0x12441ae81d50c1e) (w 0x9c4477819705ce 0x2a4308807b0dda 0x2042f7800100b2 0x5e401e89670416)) (q (w 0xa401982230026 0x24bc1fe403d8062 0xf4c20b8147089a 0x4c17289d101e6) (w 0x250c1cb864301a2 0xf42ed80290356 0x113203dc0330446 0xa0c140890b084e))) (q (q (w 0xf4c40680af06d2 0x224c40881e90412 0xb940c8876f01e6 0x1d3c35f81ff0026) (w 0xc401e85db0356 0xa4019822301a2 0x224c03d849e8027 0x134c00980e10412)) (q (w 0x7fc018803d0bb6 0xcc01480d10446 0x183c31885068027 0xc618f84e68053) (w 0x12fa019c9cb0321 0x13e443f403d911e 0x1ee28585fb0c22 0x27e28586430d9d))))))) (q (q (q (q (q (q (w 0xbaa054c50305d5 0xa2c1a240af91ba 0x1974066856a816b 0xd1c05085e28193) (w 0x2040e940f9816a 0x1640cf86208103 0x416001870a8203 0xbaa084c63712b5)) (q (w 0x1d9c046410b857e 0x43639586870d8a 0x182a041c0830651 0xf945084035806a) (w 0x13440f387be821f 0xa3c08183a48227 0x233436585b88207 0xb6c3ea411d863e))) (q (q (w 0xe542f841338cf6 0x1e4c2f241518be6 0x240c00e810482a7 0x4161c88067032a) (w 0xaea0b1c2c506d5 0xa3429b416f8512 0x61e2d6846882e3 0x184c30886311251)) (q (w 0xc02f8406833b 0xc48a824280bf 0x540b4815b0992 0x69635f81ab1302) (w 0x13b20e1c38507f5 0x5b44b541c9863e 0x226445383bb12ee 0x6447d416d815a)))) (q (q (q (w 0x663b488a70a8e 0x220e8c0d50509 0x37434f85470d6a 0x7ae0338a3283b7) (w 0x1a9a0e8c29903a1 0x65400d814d1026 0xa2c468414d876a 0x8164ef85da83ff)) (q (w 0x1c42103c0131119 0xca104c38f015a 0x12743b281ab072e 0x26bc2cc4033829e) (w 0x161c00488fd103a 0x53c02d806101ba 0x5cc48c80088417 0x197401982770222))) (q (q (w 0x12740a7820b0eca 0x42f7806505ca 0xdca019c2070942 0x15840a0836f00e6) (w 0x5842ca805700a6 0x3643ce82210432 0x430884d5057e 0x1bec019820702f2)) (q (w 0x194172842b00ba 0x3660cb80578942 0xfac02781310321 0x81c2a7876d0216) (w 0x364172842b00ba 0x5060328405057e 0x137404e8021016d 0x1cc06280d304b6))))) (q (q (q (q (w 0x17144ad836f095a 0x6840a084fb0ace 0xafc20285e100ae 0xcc03284cb0c22) (w 0x15e25080130df6 0x5042e286db0959 0x15c308820f080a 0x128437d80330996)) (q (w 0x84036405781b2 0x3a41c786048043 0x2382036c0970142 0x23443078615050e) (w 0x2841cc88210b9e 0x184415f85e10df6 0x4c30980650066 0x134a039c0570942))) (q (q (w 0x1c342cc8129047e 0xdc1c786750d7e 0x184c0d580730c0a 0x12841ef8033040e) (w 0x1c54115407380ae 0x3c4076889f0842 0x6ac227870d0502 0x15c03983b70c26)) (q (w 0x4c103803307be 0xce250806505ca 0x21f447082f50621 0x50c00a89010732) (w 0xb6c44f870501da 0x4c225844f0e1a 0x1854399835080af 0x4c01986cf0bc2)))) (q (q (q (w 0x1ce2508057076e 0x5435f81431049 0x1cc4c083c90b32 0x15e25080570026) (w 0x1bd4128816d0389 0x19c3528533074e 0x184408485fa80e7 0x1ce03984f0816f)) (q (w 0x2e2062c0c70bed 0xfa012c025065a 0x12740a781c31396 0x36624d86ac807f) (w 0x64a084c0630411 0x6ac02b41418356 0x3b4094830a80af 0xc04020870a8253))) (q (q (w 0x5861e4879a8083 0x22f20b6c2df1381 0xc7422e4173825a 0x163c26e85350372) (w 0x10c420885910b1a 0xac00781650246 0x26840c184b3054e 0x133c32385050a32)) (q (w 0x39c16885490e56 0x203c495400f872a 0x135c12c85408057 0x10344f6822e81cf) (w 0x5960de852509de 0x12ac37f80c905fd 0x6a416580dd01be 0x98c47e849b0eba)))))) (q (q (q (q (q (w 0x33c47e40c982ae 0x4443a841a184c6 0x3241cb81a10012 0x235447e814f1232) (w 0x3260d582630936 0x686126849b1069 0x32424d826303c2 0x1c72064c1a701e6)) (q (w 0x64a0d4c49b01be 0x6a4079812701ca 0x126c064827b09a6 0x50c02640c984c6) (w 0x1162064c0130192 0x7dc28e872b0c62 0x178405080130bc2 0xc2093c0130996))) (q (q (w 0x6cc4338127111a 0xe6430280ed01b2 0x3c43c1848908be 0x98c0b3827b041e) (w 0x1340a5867902d6 0x13624d80c90026 0x17ec31489dd0c19 0x176c02e86110c26)) (q (w 0x126c41a804c824f 0x279c4558a02809b 0x126c1cc82630026 0x5cc157875a8297) (w 0x11b419d80f312aa 0x52e02683970296 0x59e19e80790125 0x125a0b9c22703d9)))) (q (q (q (w 0x2554095812d066a 0x5cc095c0f30956 0x98c24d824d02ce 0x126c131812a82cf) (w 0x77452489528257 0x279c0b3812b01de 0x21041bf412b81a2 0xcec491800702b2)) (q (w 0x93441e85ba82cf 0x11b425b881f02ce 0x126c009814b0256 0x4ae02680c904c6) (w 0x52e131849b0341 0x178430981010bf5 0xe4402e85db0c1e 0x27d428841018c0a))) (q (q (w 0xb9403285db02fe 0x6cc074893d009e 0xfbc1d786050202 0x14003832f02b2) (w 0x65c0a589230482 0x255409681250262 0x21ec22f80f3103e 0x34409581570a1a)) (q (w 0x324131849b0026 0x2842f04101809a 0x1782092c0130c0a 0x202c39d412b8026) (w 0x6cc12685bb017a 0xc7c29286c903ee 0x1ccc36a855f0aae 0x98c24d8605111a))))) (q (q (q (q (w 0x4ac009804d0192 0x1814050810112ea 0x28436a404d8256 0x15ba0b3c55d0297) (w 0x14fa0d0c5db04e6 0x6820d4c615111a 0x4ac064860502ce 0x13408086f112ea)) (q (w 0x4060508604809b 0x126c1318869103d 0x686009850b0de2 0x3ca0dcc5750262) (w 0x291417387950fae 0x3d407f860f0792 0x6e433a86cf0262 0x7b61cc80ba8387))) (q (q (w 0x82e36782078026 0x1b3c10cc5650099 0x1904074421b8aea 0x270c13d421d871e) (w 0x8860098239048a 0x88e1e287c501e5 0x8741b2848d05e5 0x89c044878506ae)) (q (w 0x884111823b04f6 0xe3c1cc86430176 0x15d409881790026 0x8760dc821b01a2) (w 0x66c26e857b12c5 0x191c02781810206 0x148403780e90d1a 0x89c0fa81cf0f0a)))) (q (q (q (w 0x134411d827b041e 0x6cc23b80130996 0x88a037c0ff0442 0x183c1ca806f013e) (w 0x4f41cc82210176 0x4c4308812b0856 0x86c068857502f2 0x4c10e86050372)) (q (w 0xf9c2e48a1680df 0x152c2a687790b6e 0x36c3e0409f872a 0x16641258249019a) (w 0xa1c14586050c86 0x40c04f82ee8207 0x4ac2fd8a0f00b2 0xe6405d860f0c22))) (q (q (w 0x34403781790026 0x4c42ba81b90436 0x7e42b18370813f 0x924167820f017a) (w 0x1bec18f80bb04f6 0x1bc4c083990b32 0x2842ba80130996 0x6e4095821b01a2)) (q (w 0x198a081c1790262 0x6041d2836f009e 0x148c34686470ad2 0x22da10ec4cb0a42) (w 0x6fc12487290016 0x7e40fd82150366 0x75418f8631043a 0x82c079860f0df6)))))))) (q (q (q (q (q (q (w 0x9dc0d781ad0386 0xe44081819704f2 0x34405085750996 0x4ec0dc812b0436) (w 0x2e0bc81310c22 0x183c37d8a0f03fd 0x28400585fb0416 0x86c06881790256)) (q (w 0xa9c0b8400b8372 0xe94060831b0816 0x256c1b783e7142e 0x1b243bc85b70c62) (w 0x1bec50785110a26 0x70c10581810c1e 0x27c02c819704f2 0x4ac09e84cb0bf6))) (q (q (w 0x185c2ba81790c22 0x27e0dc821b01a2 0x37406d801f116d 0x7ec027806c803f) (w 0x146429281810183 0x12441db8a170af2 0x9e40d680f303c2 0x1bc0d984cb032e)) (q (w 0x45c167801f0492 0x9c05d85990c1e 0x27c45483990c86 0x4c4308813b0256) (w 0x6e4068857502f2 0x86c009800b0c0a 0x7f431a8a168017 0x4aa013c7c3003f)))) (q (q (q (w 0x9c095406f8142 0x89c0f082e70c1e 0x6bc0cb86cf01e6 0x1a0c19f409f835a) (w 0x65c265817d0a26 0x40e00980d10bc2 0x13040e984d10fc9 0xed4221829f1372)) (q (w 0x45e1cc876910ce 0x40c07a80ff0c1e 0x17840d781b302f2 0x4c0058611013e) (w 0x6b4079812503c2 0x132c3d84125835e 0x278c0698234827b 0x147427e86870172))) (q (q (w 0x1ccc4ba81f70a46 0x6cc265804d0bde 0x27c06880130bc2 0x2e6092800b0c22) (w 0x3cc0f08013022d 0x183c05c81af035a 0x49409e80f501fe 0x4c308809f0bc2)) (q (w 0x65c0d9800b02f2 0x290a05cc50b013f 0x21a440f8923000e 0x34e009849b11ca) (w 0x1bc406988f10399 0x2e404f81790026 0x73c24d8a06813f 0x77400981cd04ce))))) (q (q (q (q (w 0x27c13d817901a2 0x122c1c783568173 0x19c4079807f0cf2 0x73c044849b009a) (w 0x2e43788229039a 0x27c13d81dd0026 0x14843238a1880ff 0x6cc26580ff03ea)) (q (w 0x14843b687ab041e 0x132c30780ff03ea 0x83c308850b0256 0x2c0d9809f04f6) (w 0x5e400981ed00fe 0x1fe03f86cf0a16 0x4c044c2630399 0x224285409f83be))) (q (q (w 0x80a044c1df0026 0x46205cc4cb0182 0x2e2060c6cf148a 0x17bc042822f0d82) (w 0x94c0d980130396 0x6bc4c040b98256 0x3fc05c859901a7 0x1b3c09580c10c1e)) (q (w 0x77c3088089013e 0x1b3a03fc00b00fe 0xedc509408981a6 0x8bc2968647142e) (w 0x18440058277037a 0x16642f7812b04a6 0x204406040898112 0x1b3c044860f0792)))) (q (q (q (w 0x1abc1b58a0e8113 0x117c23785a30bde 0xa1c078807f0922 0x3fc28985b7074a) (w 0x18441ca83ed0572 0x183c0fe85110ef2 0x9ec0cb8179040e 0x4ac04486cf044e)) (q (w 0xedc00f409f8016 0x65c103860f013e 0x2c0bc822704f6 0x22409586cf0c22) (w 0x14404c83f8813f 0x7e40fa805580aa 0x15e428c85250306 0x83c00f8a170336))) (q (q (w 0x3fc0af81ad04f6 0xf241ea860f01e6 0x184400584cb076e 0x27c044812b0d9e) (w 0x30649c86108173 0x7e40fa819b00a9 0x146429281fd0306 0x9ec10780c10b16)) (q (w 0x57c0d680ff072a 0x190c05d80f30c1e 0x5e400984cb0732 0x1b3c09586110016) (w 0x15605c809f0112 0x8ba044c6870e7d 0x94c0de89a10e6e 0x183c167809f8bde)))))) (q (q (q (q (w 0x4bc1e6895304f6 0x6bc00985e1076e 0xe44308800b0ae6 0x16ea05cc5fb00aa) (w 0xb5a05dc49b0f6a 0x3061ed82b1061e 0x34e02a80d10c29 0x72208bc9ef0bf5)) (q (w 0x17844ba80a1042e 0x6408cc0130c0a 0x45c17483990182 0x34c2a180bb0bde) (w 0x5e400983910172 0x15406885fb00fe 0x1dec06088608173 0x178430882170c0e))) (q (q (w 0x8b42fd83910026 0x2ee02a80d10c1e 0x15f4107810304f5 0x229c30780ff0176) (w 0x10ac00581790212 0x8b42a185fb0c22 0x4c02a85e1037a 0x25d408e40bb8732)) (q (w 0x4c2f086050142 0x2e41bb80bb0183 0x16ea05dc05501a2 0x2ec2f7849b05ee) (w 0x150c03f81790026 0x16ea05dc05501a2 0x27a069c49b139e 0x183c4a3895301fe)))) (q (q (q (w 0x22e422683b7025e 0x6bc00985e10582 0x2e425889ee813f 0x9ea081c0550bf6) (w 0xb0404f812f096a 0x2e405d81af0206 0x27e02a800b0c22 0x6bc13d812f0581)) (q (w 0x2ee4a3844c8173 0x3fc0de80590405 0x22e430780130bc2 0x2e413185ef04a6) (w 0x2e602a809f0c22 0xfa2057c0af07d5 0x3fc1ca81830b06 0xafc05741038996))) (q (q (w 0x40c307877f0606 0x6bc05c840300b2 0x1784308809f0016 0x40c30740af8026) (w 0x4c2f086110016 0x3d42a887de8173 0xafc1f582f90b12 0x27c00583990996)) (w 0x5cc0b90c22 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,516155),(5,128651517878315),(7,21270163221252777903830142527803310118),(9,183),(10,8486322025807343861928),(12,69823804979453883109982376),(15,32342603061359663420661802),(16,1225023084411879431),(18,84628054373821569382580246),(19,5050924161662972970542733633904682),(20,8634112124786089377830),(21,4722848412015541141566),(23,22669499174299319677575208),(24,576524529816813618),(25,1024063),(26,111834493805477350249201714),(27,14429921343),(29,8634076139976448901318),(30,1139548161054572717),(31,9298240006267967332527),(32,70730351734178520023523470),(33,76171514199764861837574320),(34,234209172063887366),(35,156136825651219),(38,16980295867),(42,1135039612953042991),(43,1085496165607530621),(46,16107814993),(47,8486434621845811880075),(50,639039),(54,84671925248023),(55,712727),(57,5030634339535307489070900659486895),(58,134705141162158),(59,1139547607070556311),(61,9298240005716868317226),(63,128654873993263),(64,102266796662935),(65,14363025559),(67,13577871053491303743536),(68,1878034033922203690),(70,1666395639640449079),(71,75264524642109967430238414),(72,117659959222411),(77,113809789468807),(79,1085496161714421807),(82,3394561240968422703118),(84,12323352844888927977486),(85,38689795655747387626340366),(87,1085496164399194159),(89,75566571647587284057178284),(90,12618036865563303231567),(91,8634004038394227179546),(92,8892384556766556708878),(93,9335178533710866120880),(96,136353803894843),(98,136351925075995),(100,16980074671),(101,11621728015455256625166),(104,16980582641),(105,76473450475214502752567470),(106,999912930488664206),(107,10478164998020776804358),(108,139100771729562),(115,563012079788113946),(117,222104838832168),(124,103371643899028217363316815),(125,13208413748962376736809),(128,14361747479),(130,8634112168222034092202),(133,1504261104783187982),(134,1032518466546460651166682767386),(135,111829586309439375731515435),(137,1139533316036698293),(138,8523413684433464967302),(140,1117010363990089787),(142,414379550068662294),(147,8855491110954764582954),(148,8634125667475641458857),(149,54),(153,1121528813870227632),(156,6125867125761287662362824324538382),(160,132502896558222),(162,75566054927062595078873230),(165,1540348726211174455),(166,571996610059554741268828577934),(168,1053968769124950074),(169,1053968768856514614),(171,139104597278907),(174,1139544862318485692),(176,76171514199766513923522731),(177,72846451601411730667315398),(178,130872714015360478022664247),(179,1932161893792407607),(182,1139543212648005808),(183,31132939263906691466543110),(185,9187577530382676279444),(186,91280319356792346377576486),(189,7583965263),(195,15053101676479338151988),(206,13356577748428913426506),(208,1080992565980119169),(210,5111783787106199810149692160262319),(212,74960116214646548854136882),(221,1085496717980688557),(226,113809789468811),(227,6936818044360979538062),(228,38991104701374370698158102),(232,69823657405504043890573454),(237,4685796234443391219967375610888335),(241,37480832969659609914900520),(245,8523373161384681005231),(254,11142297321521979711530),(256,172627285393450),(258,102266796621887),(260,118209983398023),(262,229252134223914),(268,2072763),(271,76473745650164369345388712),(279,1414163272303001642),(280,1414163272303001626),(281,1414163272302936090),(282,1414162721943142426),(283,9187564044324550647983),(286,71032915140390865480040511),(289,96768768655499),(291,9187320818606443659406),(295,102814740267142),(299,1747430194484248616),(311,1630361895893065770),(318,1666390692912095282),(320,14295900366),(330,4612208498113751253054),(331,9150666051479267893455),(334,1126002723260850315),(336,69521425950597084236365958),(337,8486443636193032790150),(340,1414234198319259698),(341,130567825837508035028238344),(346,136903225057464),(349,3099408829990284967942),(350,76473413374560222181712043),(352,132506990739625),(355,4722830383870988599310),(356,16107552817),(359,126456051392551),(364,132505983885488),(371,1121530463808970936),(372,139105067213032),(374,1504264403250888718),(375,1504245711217672206),(381,16443482301),(393,4665503919204838280006984071823494),(419,1540279456911474710),(420,1540279456911376406),(421,1540278906820018198),(432,76473450479738993235148974),(439,190221686292554),(441,190221686226970),(442,190221015138330),(448,2064605),(452,12765561273608269152262),(453,38689574294818503111663663),(472,1053969871657287846),(480,810744151469572235),(481,1661884893925785638),(482,1126002723327918234),(491,1121524414548639913),(494,614090803558139187331616596134),(495,1523775),(497,7708172342585058639872488351555610),(518,1396148323836420134),(519,4612194984016132833342),(530,6936818044362321772691),(532,9187564043225508806832),(537,188022327394326),(539,96218677100583),(553,109412398888125653689458762),(554,118211392782471),(561,27717009470),(563,1666400588180938805),(574,4612194984014454964272),(601,4722645732437975711782),(612,76171514199765411257778348),(615,28455206974),(620,1139543212648112304),(621,414371851675328554),(622,213856219643910),(624,222652312666118),(625,1810633),(626,224853617901608),(627,576524529481269298),(629,1040449725315334286),(631,3547451),(633,3514641),(634,9298244509318174343337),(636,138554573144173),(638,3514649),(640,3514653),(641,13825351761),(642,28992077886),(645,16913399937),(650,576511335341735962),(652,3547439),(658,3547447),(659,136355549855849),(660,98967926169768),(668,4722645736836559159318),(670,111834272426525270594928690),(671,4722911466257474052146),(672,576493741612089370),(673,16980091048),(674,28186771518),(676,27918336062),(679,3481935),(680,3514703),(684,3449175),(686,3514711),(692,3514715),(695,28723642430),(696,8744810635517526139046),(702,297139463299507610567496359983),(703,198465338834984),(707,8670987641421523443850),(713,172631714652210),(715,4722848400468722704410),(716,12685107368),(718,8670987647470515396778),(719,14021083914122245939259),(721,2616718072093635375570738139750442),(727,1504258905759932423),(728,100953275899619970961244239),(730,98967926202540),(731,3449191),(732,190221686292539),(733,75566497648920365718945964),(734,75566497644411818020651146),(736,4722848424659320815654),(737,4612194984014522073136),(739,75264524642109967228846280),(742,576524530555174974),(744,4722830402015615115326),(747,819733752497750062),(758,4746653355894328173782950527434919),(772,8633913996085943459883),(780,1040455772629491847),(782,4722848401019082522671),(785,4722848424659589251114),(786,4722830383871055749134),(787,576493741612130330),(788,11677868081),(789,14832836817),(792,15705358435),(796,136905372663977),(798,1396207697665654839),(799,136903694917813),(801,16712081577),(802,619042866131243591819385503887),(803,3481959),(804,31131869222130632009891854),(805,4722848418612812308542),(806,74962256293718159898493070),(808,257522660594037599815785037846),(811,119311240405195),(814,1058448728514674830),(816,8597218666330316988586),(818,113811266068646),(826,132503702012077),(827,9224435015571264102539),(829,1121528814205984944),(831,9335178533710799323338),(833,3449143),(834,1914089222441812010),(835,3416379),(838,3481903),(839,80273946493006),(840,13892706350),(841,9597206574),(843,1062978720112394410),(844,55501394686194537144536039476798283790),(845,26599578134329822517215302),(846,1121528813870252205),(848,3416445),(850,113811266068650),(851,8523413693231168536710),(852,16980361403),(856,139100771664026),(857,18136064262251954405949466),(859,999901933358727307),(860,8191196624330261872774),(861,12550627462),(862,113811198787734),(863,132503769120943),(865,18136064257745605194104854),(866,1414163272303042586),(867,3383631),(868,3416411),(871,16913465473),(873,522465389557801015),(881,134702188298408),(882,963820902758793238),(888,16644964481),(890,96768768565387),(891,132505715417264),(892,8855437073808765796494),(893,2064477),(897,1121528814205796553),(899,3449203),(902,9298244509318241452204),(903,623997044324275582642374926505),(907,5050894460773104542368099266248726),(909,999912930018443345),(915,1918659564040838266886),(916,32340684347767820887670790),(917,3416435),(920,3039591),(921,16643465271),(928,18740564079058214757646358),(931,93698170950976262201860146),(932,1396148323836420118),(937,1121523315976298665),(938,12081045679),(939,69822365953250156289835071),(940,56826413423925238221193362),(941,136904701575337),(943,1085497266394464432),(945,1139543212648317098),(946,1058448728581857422),(948,1040455773166624934),(949,8191196638075767931022),(950,3481963),(952,96218677321870),(953,8633913992245169840270),(954,137451504263341),(956,3416427),(963,64080816882832104068661395),(964,118210788769938),(966,11437733460926311882774),(967,14020088508102268911676),(972,576511335677280282),(974,13577366650333239574576),(975,11745247375),(977,8191196638075767971982),(978,121510599155912),(979,8191349782456284356758),(980,114363102478511),(985,119311240364231),(989,190221350682650),(990,67103352950441144355512523),(992,1130521717258764434),(998,1540278906820018231),(999,616566986052672829071034056911),(1001,13356005721448725102666),(1002,1121528813870252208),(1008,4612208498113751007292),(1011,999913480378302603),(1015,11811659833),(1016,136901546647657),(1017,69521425955105635693084872),(1019,4722875446807511941168),(1023,8560329705974331457736),(1024,113811198189643),(1026,128105722544297),(1028,1932092074401251350),(1033,118207634555014),(1034,136901815607472),(1042,16711622828),(1043,136905574121644),(1044,1040445325121503367),(1045,1058470719552610473),(1046,114852675792873177769017395),(1047,93698245062271104039977015),(1050,2048155),(1053,3984978661712146915407),(1055,1085496718383251629),(1057,2048215),(1058,1121499673389293740),(1059,999917878961135687),(1060,999917878962192582),(1061,15772401851),(1062,1121523315976626377),(1063,132506990485680),(1065,103916064104594),(1066,9224214310052061986962),(1068,1540287703315832911),(1069,619040748739955635969806680235),(1070,129205167038618),(1073,139100905963688),(1075,8560329705972183711912),(1076,76473782584190414391574709),(1077,1139543212648366256),(1078,136905573728345),(1079,136903762043084),(1081,8560329705974532849870),(1082,1135044011470029001),(1086,138555176919241),(1089,1612416766616059942),(1091,16980467934),(1093,26296350451649647636430874),(1096,1914087023150121030),(1097,132503299317935),(1101,75264635363109004216041640),(1103,102816686661805),(1105,139104597401773),(1107,69823804979453883109982342),(1110,71031291772857638706069642),(1112,9298244509318241714379),(1114,132505379938511),(1115,10402971706),(1119,8486335539904828006570),(1122,9335178537559492624589),(1123,100067437764751),(1125,1139547609755197624),(1126,188022394642454),(1127,188022394642502),(1131,1139547609419415733),(1133,1139547610493157557),(1143,837770698043064486),(1144,131953543487662),(1149,968387729405624455),(1150,1058449279075868826),(1161,118210855911559),(1163,1058472918575866025),(1164,1126003273486385299),(1167,1666395640378646583),(1169,134702389682322),(1171,15975159617400802197518),(1173,1504261104783188038),(1178,31131758528153741401669642),(1181,130304208887976),(1183,1040455770549117063),(1184,96768768532615),(1186,9335137971074227364009),(1191,1927573629823279130),(1197,1558304301116940314),(1199,131957033476281),(1200,13355929156955920621615),(1210,16644751449),(1211,128104850071694),(1212,139100570378413),(1215,8634076139426289926282),(1216,9298280541963685331113),(1220,127557711626329),(1221,119311374590152),(1224,8634008580482332213386),(1225,1053956125547159690),(1226,134702792351920),(1227,9187564045974489211056),(1229,130306155331784),(1230,134702859387048),(1231,136901815558313),(1232,1612347497450889254),(1233,128106460790951),(1242,108202698242195238399959087),(1247,16846184619),(1248,1139543212648169648),(1255,139105000104109),(1257,138555177099433),(1258,8486430115490425069607),(1259,139100771729578),(1261,75264524642109965081100456),(1262,13825302603),(1265,11585037196439035723823),(1276,1121528813870317752),(1281,1121530462466654392),(1282,70126220951324129169359015),(1288,1666385744035799095),(1290,71335294344913888814252206),(1291,13208350699117684908079),(1295,8855491099955487432747),(1299,139104395657389),(1300,76473782584192612072652984),(1301,1139543212648358057),(1314,1135039612953878697),(1316,1080994214576505000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2514685 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x256c06386a90bdd 0x1314260837700ea 0x231c104811880eb 0x126c1da81150bde) (w 0xbbc143861500ea 0xe643088013057e 0x3442a181ad01e6 0x16ec2d185ee80eb)) (q (w 0xedc17484c108be 0x1d4307801f072a 0x1784308807f02f2 0x154428886c90026) (w 0x132c0cb817f0a2e 0x2e420181ad0016 0x2bc2a1809f00b2 0x2654079407580aa))) (q (q (w 0x40e2a189cf0982 0x42c2a984ef0401 0x11342f78303037a 0x4c2f081030936) (w 0x2e4201807500b2 0x2c30880af00b2 0xba202ac09f00aa 0x275a03ac1af100a)) (q (w 0x9a4434409f90b6 0x27e24d809e815f 0x168c107845f004d 0x1de41f4842d0afa) (w 0x7f41ca801f0a22 0x28141d7401f88ee 0x27c06385ee804f 0x49a05cc17900fe)))) (q (q (q (w 0x40e30280198032 0x9e4249835d119e 0x9c1e8800b0996 0x15400981790732) (w 0x132c04681028213 0x42422f80130732 0x5f407a83b5050e 0x14ac346855d0e0e)) (q (w 0x2e411a852d0a5e 0x7c307802707a2 0x4c26585ef037a 0x1541cc81970016) (w 0x9e0bc807f013e 0x103407f80190c1d 0x31c11a852b0d06 0x4c2658399037a))) (q (q (w 0x8a4107800b02f2 0x83428e401980aa 0x1fe05081bd0e92 0x8642f780190c0a) (w 0x2c013827b041e 0x6600985e10c22 0x1c9a013c4af0921 0x844006809900a2)) (q (w 0x10340fd81830332 0xf441d780f502fa 0x47c0de800b0996 0x66410881e2801b) (w 0x7c2be83ed07d2 0x2c006860f072a 0x14608f861108ee 0x18a400f800d0c1d))))) (q (q (q (q (w 0x1844005817900a2 0x14ac346876d0d06 0x3cc0de822f0a5a 0x128400583990bde) (w 0x98c134826b04a6 0x154378812b0032 0x11d2005c0550a16 0x21d4142400d81e2)) (q (w 0xeca00cc0d10c7e 0x3fc30789f90f66 0x93200fc12b01ea 0x17bc028c49d106a) (w 0x132c34181fb037a 0x1560f4812b0016 0xae414382930dc9 0xbf417f82850df6))) (q (q (w 0x13c02c85fb0722 0x132c02a85130302 0x11bc005841501a2 0x1a5c3de87f280ab) (w 0x19d41cb8169142a 0xa14244833304f6 0x213c33d844d0896 0x6407981ad082e)) (q (w 0x2c0bc886f0c72 0x17bc12986d2813f 0x3cc0d6867504f6 0x4ac24483d50032) (w 0x6604f860508be 0x125205cc1ad107d 0x2c00c80b9104a 0x1b8c00f80548033)))) (q (q (q (w 0x6bc050870301e6 0x2e426482b5032e 0x122c19b848706d2 0x2c04f86050032) (w 0xda200cc0d10256 0x7e00c828304fe 0x14842fd86471369 0x6f426881fb0f9e)) (q (w 0x5e426585ef0166 0x2c00c84150506 0x14409580ff0c0a 0x183c0058495076e) (w 0x2094302806f13f2 0x7a400f89f9072e 0x153c34c401f904a 0x11642d585a70a32))) (q (q (w 0x132c2ce86970726 0x14632b83030016 0x26fc32489db0c1d 0x17bc0de80510262) (w 0x17ec02c8843093a 0x4c2248495061a 0xa0c22f812b02f2 0x65c0058019082a)) (q (w 0x7c41281e904f6 0x194202ac0f30dc6 0x212c42485ef050e 0xf2430780ff071e) (w 0x132c02a83b7090e 0x64141812b0016 0x15607986e3003e 0xc5c1d1873108b5)))))) (q (q (q (q (q (w 0x1be4248357050e 0x212c03781bd0bdd 0xf2430780ff071e 0x4ac00583b7090e) (w 0x1be00c828308be 0x276c00180070541 0x6f402889bf02aa 0x164268849d0bde)) (q (w 0x125418685fb1086 0x15404b806f0892 0x7a413d8197003e 0x4c41280f30dc6) (w 0xa0c22f812b02f2 0x7e0058019082a 0x3614180d10019 0x3400f83d50581))) (q (q (w 0x360058019082a 0xce41b44019904e 0x6f42f7859902e6 0x157c29281fb0366) (w 0x183c07f84cb119a 0x4ac006882505ce 0xd741ea80f307a6 0xe2200fc3410032)) (q (w 0xa3414486fb018e 0x6f40fd85230ad2 0x14609580ff0996 0xa1c02881630bf5) (w 0x7ec29086470746 0xe3c42585ef037a 0xb9c30780ff0996 0x209400c83b70256)))) (q (q (q (w 0xd94005800d01a2 0x7e00f860510de 0x14600c83d31315 0x94c09880cb0461) (w 0x132c226827b0b3a 0xc6c0b740558016 0x16dc2dc83730746 0x60428885130d92)) (q (w 0x132c02c8055032e 0x31c09581bd01fe 0x1f9c02482e280ab 0x1542fd82c5061a) (w 0xe0437d884b0bde 0x14404e8099071e 0x2c1418415072e 0x2094173860f0256))) (q (q (w 0x6406883b7001a 0x40200cc01f012e 0x4ac00f801910de 0x6600688250926) (w 0x21bc063888b0c09 0x3fc00681bd0926 0x19d42f7812b0c1e 0x5a434b82d304a6)) (q (w 0x105c226867b04f6 0x3600c81ad0016 0x1a1c0de85930c2d 0x6ec2f7840d0a3a) (w 0x19ec30780ff072e 0x2c0958417035a 0x3410780d10032 0x2c443850a801b))))) (q (q (q (q (w 0x16e200cc38f001a 0xc7c04685a90ad2 0x106c22f84c506ee 0x12642f0826b1146) (w 0x17bc00986050016 0x342858019009a 0xddc4c4811c803f 0x1464c488cc8093)) (q (w 0x284024810d0aae 0x5e40d880c7025a 0x181400584990bc2 0x6402685ef0026) (w 0x3400f88250a16 0x1b0c3ad82ce8093 0x15740a580a106ba 0x17840de86c50a5e))) (q (q (w 0x3cc12980130c0a 0x12413d80c704d2 0x1342f7801f104a 0x36006850b0032) (w 0xe3c02680c10bdd 0x12642628377110e 0x1bc451585430826 0x6600686cf0016)) (q (w 0xdca00fc38f110d 0x144406c86c9017a 0x6bc0fe86e30166 0x5741bb8197035a) (w 0x17840bc84c502da 0x6430784130026 0x19fc15c87630262 0x3436784990de2)))) (q (q (q (w 0x98c1b040498016 0x1bc400581790092 0x641cb800d0d9e 0xa1403982808017) (w 0x4c0f384c705b2 0xf6c226816d0d7e 0x2ec03a844b109e 0x2c2ed86f10356)) (q (w 0x4c05d80750456 0x176c37881ab0d7e 0x7242f7400d8016 0x181402689750142) (w 0x83c42180130bc2 0x1bc400585db0d7e 0x46200cc00d0962 0x1e7c0458615064a))) (q (q (w 0x4c40c880e101ba 0x17ec3b682bf07d6 0xa14206803b0a42 0xf2c22080f51346) (w 0x55c17485ef0ae2 0x178400c84c30226 0x5b4308820f0026 0x224c20e84030356)) (q (w 0x3cc35f81e503ce 0x2c2ed800d083e 0x17b42b840198de2 0x32400585db0026) (w 0x176c0d5816d0032 0x1bc4006841f0016 0x3410c8944801b 0x2c2ed86f10d7e))))))) (q (q (q (q (q (q (w 0x6611388d6801b 0x2c2ed81430341 0x3742d886928077 0x28407a8605031a) (w 0x153c3a4840d012e 0x17842d585a70a4a 0x12600585db0026 0x374070808b0011)) (q (w 0x183c49f819100b6 0x116422d8395062e 0x11ac24580950092 0x25e410780f108be) (w 0x176c0d186a500ba 0x3442f081bd0016 0x149441740498026 0x25e410785e10b56))) (q (q (w 0x2c2ed81a30026 0xd941a6878680ab 0x37407080e503b6 0x540c88873075a) (w 0x25e4078848d031e 0x34009899f0d4a 0x16e00585db0346 0x15a403f810f0f75)) (q (w 0x10341ac85230c0a 0x3d44d180e101ca 0x1784063818f0322 0x1544bc820f0c22) (w 0x176c0d18013091e 0x12402d800d0016 0x17bc3088399039a 0x126006801301e2)))) (q (q (q (w 0x1ea42b489dd06e5 0x138c11a87a50a5e 0x131c06383770c56 0x4c44bc86110916) (w 0x176c4cf893b037a 0x342f080f10016 0x27741ba40558026 0xd5c0c9831700ce)) (q (w 0x1d24206809701ea 0x14bc29585690d06 0x18141c780c7046a 0x83c0d1861100fe) (w 0x6f400585db12f2 0x4c402a80130bc2 0x184a024c5ef0092 0xddc2ca84c7010e))) (q (q (w 0x24ac02ac0a50d8e 0x13c14385fb057e 0x1f402e80e906b6 0xda404981eb00f2) (w 0x3440b980770672 0x34236800b0bb6 0xafc02a810a80b7 0x1af4027805d0bf6)) (q (w 0x2040e9808501d2 0xedc15b83d900b6 0x65c26880c70922 0x9ec434846d0032) (w 0x17bc024882501e6 0x2c2ed899f0026 0x12600680d10c22 0x126c057803b01e5))))) (q (q (q (q (w 0x2c2ed899f0092 0x3201dc00d01a2 0x21142ed4049904a 0x28a202ac00d0016) (w 0x16e006803b0932 0x106402d886f11ad 0x3402a846d0982 0x36024803b0932)) (q (w 0xffc26282d50095 0x51c20d81770cee 0xec24c800d0346 0x25da006c00b0bb6) (w 0x1bc4269849101ca 0x9a413582d901e6 0x12ec24c800b0bb6 0xf5a01dc00d04ea))) (q (q (w 0x1d7a024c4911196 0x2c2ed86f100ce 0x9a413580f30092 0x12ec25e82750076) (w 0x124079404b801a 0x9d425d826904d6 0x21aa01dc03b001a 0x9ac07986f112ee)) (q (w 0x2c2ed800d04d2 0xee025803b0093 0x23141cb86450621 0x136420989c10932) (w 0x3cc02486f11456 0x34134826b0076 0x12626587408077 0x18144bb806d00a1)))) (q (q (q (w 0x15741c780e501be 0x2c2ed80130bc2 0x17842f780c7129e 0x3cc01d882509a6) (w 0x9a413582530026 0x16d424c800d04c6 0x9a4135800b0bb6 0x9dc006403b801a)) (q (w 0x1c40eb87268097 0x1164008813f026e 0x1c1c1d283e908ba 0x14b429586470eda) (w 0x94c36286b30d86 0x6f407a8403023e 0x41c3078611072a 0x1bc4094844b0ae2))) (q (q (w 0x176c025803b04c6 0x14600685430016 0x191c4d0847b0189 0x61a02ac00d04c6) (w 0xcac23c81d709ca 0x8bc22e8459026e 0x128402a852d0b4e 0x1561ca800d04a6)) (q (w 0x16ac1f3836d08b9 0x14402a81650b16 0x184412981bd072a 0x183c07a8403023e) (w 0x4a42258571020e 0x12c01d82630de2 0x342a1800b0bb6 0x98c094849080a3)))))) (q (q (q (q (q (w 0x14ac383845908be 0x1d4c3078395037a 0xec36286110732 0x209400585db04a6) (w 0x9a4135805101e6 0x4ac063804b001a 0x3600682630bde 0x6ac285403b8d9e)) (q (w 0x3400585db0097 0x156006850a80a3 0x4cc3ea887d0621 0x125a02dc03b001a) (w 0xb6c23a83110dee 0x113c22580ef0502 0x16c3308015117e 0x4c02880550d4a))) (q (q (w 0xec006800b0bb6 0x124c31c899c80a3 0x6ac01d882504f6 0x16e00585db00aa) (w 0x144006870f0b31 0xec00585db0356 0x1440b4805a80df 0xd0c168802480b7)) (q (w 0xe7c1f683e908ba 0x191c3b684fd0e56 0x7dc29085230a3a 0x57c10781310142) (w 0x17bc0de844b076e 0x183c1ca812b0286 0x267c113893b0cf6 0x20940a386110356)))) (q (q (q (w 0x2c2ed805b0d7e 0xec02a80510996 0xe7c423845c804b 0x148428e86470e56) (w 0x17bc0de844b076e 0x183c1ca812b0286 0x267c113893b0cf6 0x20940a386110356)) (q (w 0x2c2ed805b0d7e 0x94302838f00a2 0xa8a038c03b00aa 0x3d41ac8193002e) (w 0x1c43a481f5012e 0x6f40128605071e 0x213c226820f0256 0x20940a185ef0cf6))) (q (q (w 0x1444cf82271276 0x15402d86bf0356 0xec265800b0bb6 0x5ac4cb86be802f) (w 0xec00585db02d2 0xaaa012c01700a2 0x35c15d80230512 0x31c18d85fb0b5e)) (q (w 0x136c2dc82370606 0x105437d844d008e 0x3cc1db860f034a 0x21bc32184c90086) (w 0x13bc00b835d0026 0x15a4280852d0a9e 0x4ac0de822f0a5e 0x17bc12980510262))))) (q (q (q (q (w 0x94412827b00de 0xec006800b0bb6 0x3d433285fa8047 0x183c1a480490516) (w 0x8c30284290142 0x6f4117852f0aba 0x9ec129806f0bde 0x176c01288250256)) (q (w 0x144098803b0016 0x12c02a801706ba 0x2e006800b0bb6 0xf9c32584a50b99) (w 0xafc01984cf0eda 0x16fc416400d8016 0x2c23185410a2a 0x19ec20b8398802f))) (q (q (w 0x2c2b740238b8e 0xee00587f6804b 0x1252023c05913a9 0x2c21e40499106) (w 0x14600585388097 0x118a02ac00b0a7d 0x2c282405b8016 0x1c6005854480df)) (q (w 0x133a039c00b0a91 0x2c32540758016 0x1e6005859e80ef 0x170203ec00b0ba1) (w 0x2c2e6407f8016 0x21600583e28103 0x188a043c00b0c39 0x2c259408b8016)))) (q (q (q (w 0x24e0058624811b 0x189a04ac00b0715 0x2c163409d8016 0x2960058798813f) (w 0xa2059c00b0271 0x2c27340298016 0x2ae00580aa8173 0x2da05dc00b0b2d)) (q (w 0x2c01840b78016 0x3e005800e8063 0x6a2015c00b0055 0x19c275400b8016) (w 0x6ac02186be8183 0x1aa430b404381a2 0x1d400080330bde 0x17ec4ee80a90a9e))) (q (q (w 0x1d43b684528153 0x18444ee829500ee 0x185c01986130bf6 0x1a1c03c85ee818b) (w 0xcc03986a10d92 0x18410440798c2e 0x35e34180708197 0x134c3b5801d0f81)) (q (w 0x40e0568005071e 0x40a084c0330c2d 0x20ac079410380c2 0x127435d83c50eea) (w 0x1a942c3410b829e 0x42c01f81ab053a 0x53c35d86b1078a 0x185a01fc103093a)))))))) (q (q (q (q (q (q (q (w 0xe3c354803f00ae 0x98c15e80d8821b 0x17a206cc10d0d62 0x27740ce40338066) (w 0x43e03a876d0c22 0x40c35e805f1025 0x44c084810e8227 0x364086803f0026)) (q (w 0x45e37d80c4821f 0xfc1cc810f052e 0x45a087c0d9021a 0x45e08680d9007e) (w 0x74437c863f0781 0x21344e982990012 0x1af408980a70732 0x364087811700ce))) (q (q (w 0x4c081838f021a 0x40c127403f807e 0x7ea01fc03f019a 0x21411940d781ae) (w 0x216063837904b2 0x1a1206cc1bd00a1 0x1a9a081c075072a 0x76405c410d8316)) (q (w 0x1bc27781b713c6 0x43e09681288173 0x1a6a089c0ef043d 0x17cc2fa82bf060e) (w 0x1574012800100ca 0xe641da8287119e 0x181418f835d0932 0x43c1ec41178936)))) (q (q (q (w 0x43e24c849b056e 0x1942d4855d10b1 0x17c40a8808108ae 0x6f40a94119863e) (w 0x23bc00080810062 0x126c22f846d0232 0x3e2018c31f0932 0xd74012855d063e)) (q (w 0xec027871a8103 0x126424d84d10166 0xd4040853d033e 0x1c43838153037a) (w 0x233c143806f0a32 0xd7424c80250aba 0xb0c49a40358c0a 0x258404584090103))) (q (q (w 0x18240e081b71342 0x11742f285e70bc6 0x16dc18f80351422 0x1c438380750eda) (w 0xd624d86050932 0x17cc2f88a170bb9 0x1c42db80350167 0x176c07788ef040a)) (q (w 0xedc15b810f07b2 0x126408b80310922 0xc624d860506ba 0x942ae80a1068d) (w 0x20207cc35d006b 0x9f404584090382 0x182405c89a112c2 0x17942f385e302a6))))) (q (q (q (q (w 0x16dc18f80b301f2 0x1c438380750eda 0x126c2ed86050932 0x25841ce800e8103) (w 0x17942f181530c12 0x1db424c84a101f2 0x22e24d85db00ea 0x6d4394800f0205)) (q (w 0x9f407f83bd0146 0x17cc2fa85f10bba 0x12842ed80810116 0x233c00880710e0e) (w 0x1264012855d068e 0x126c302835d063e 0xd618f8034801f 0x412040c60506ba))) (q (q (w 0x126426885d70082 0x178c03e85df02f2 0x942ae88cf050e 0x18141ae800f0102) (w 0xc44af83af0026 0x2242007c4990732 0xa2c34d855b085e 0x54441d82bf016a)) (q (w 0x1942f985f50be2 0x257c1d7800f0002 0x126c302831f0062 0x3e1ae84990732) (w 0x32c3d387a50625 0x1d1c04b84c7062e 0x1d24135842308ba 0x89c2f080f3037a)))) (q (q (q (w 0x18c414280130452 0xd941b384d10bde 0x1c1c341848b041e 0x3c01b849900e2) (w 0x23ba018c60f0936 0x226a01bc49b0226 0x176a020c0ef08da 0x1244063810f0176)) (q (w 0x1844318845908be 0x1c438385e1037a 0x1f624d85ef0932 0x43c4bc80271089) (w 0xdc020807d040a 0x3c1b3849b0062 0x17ec281802a804f 0x12641ef86130c22))) (q (q (w 0xed43b482870936 0x12641cc800f004e 0x9e0de80ba801f 0x1c2015c0c70149) (w 0xde46680318ab2 0x7bc068822b144d 0xec2020c0ed01e2 0x42403d407d81ea)) (q (w 0x248c436803680f7 0x97c12681c70142 0x181426885e100f2 0x37c072838f0026) (w 0xde084822701c6 0xdc23682691451 0xde1c784d1044e 0x124401e83d101e5)))))) (q (q (q (q (q (w 0xac2f7403d9406 0x24ec0c8802b840a 0x8a426184c106ee 0x181401e827904ea) (w 0xaa01ec04d0026 0x3cc1cc8177028e 0x12dc1bf87ff05c2 0xae302837709c6)) (q (w 0x219c079841b0731 0xac262893b0322 0x9e413a84890452 0xf4235804d0026) (w 0x9ec3aa8a488057 0x218c26240818972 0x247a045c4d10102 0x59c2f783930b52))) (q (q (w 0xf441ae85e110e6 0x28e00986050eb6 0xffc01d8a1f024d 0x14a41db82050bb6) (w 0xb5424a81970eaa 0xbec1bf836904f6 0x28c040808b09c6 0xf422f846b0056)) (q (w 0x134401b80d100ba 0x13407280130722 0x52c2f0402b871e 0xf630280710ab2) (w 0xf7c1c789750026 0xae1c7804d0056 0x4c040c3df0079 0x5041ee408b871e)))) (q (q (q (w 0xe3c11e87570732 0xf407180e50722 0x22e1c780130116 0x274c3aa82470101) (w 0x4c1c7808b006e 0x1ea040c02b01ca 0x4c449d81470cf6 0xdc07987550322)) (q (w 0x2041ae89750eb6 0xac072838f0722 0x21d40d680228103 0x312011c9d301e6) (w 0x1bec03c80f310ba 0x9cc01940798722 0x112c159899a8067 0xf2434e8023035a))) (q (q (w 0xdc4e9807901e6 0xac06f8391071e 0x8c4ba803c8047 0xac04085db0066) (w 0x1782011c38f0026 0x53c1cc402b806a 0x1840888194806b 0x1e601186a8806f)) (q (w 0x20632680670d4d 0x33448c818b0289 0xc601884328117 0x92051c993050e) (w 0x19405140b39012 0xd430c40a385ca 0x24435b40359052 0x2d40518604816b))))) (q (q (q (q (w 0x33407488ad012e 0x4c05a80350012 0x2201ac0670046 0x53c32e808b006e) (w 0x5343b5408b893a 0x2d404583990222 0x1ae2051c0230026 0x109405840b98046)) (q (w 0x3cc0c280b901b6 0x4c01180b50d4e 0x22c0518399034e 0x8c05a803504ee) (w 0x4c403d408b8026 0xd43b2807b8322 0x25d4084803c8147 0x1d940c880a302c2))) (q (q (w 0xf600980790116 0x3cc449810d0491 0x37447e839909ea 0x22e0d58061006a) (w 0x22c2cc89171489 0x41c1cc80808117 0x3cc03089d3122e 0x1e401e825f0116)) (q (w 0x206085839880f3 0x924045c1dd04f5 0x62c0c480f301ba 0x18404086a7020e) (w 0xd601a803d00f2 0xf62e3808f10e9 0x1ca030c0350bb5 0x40a03cc78f0d42)))) (q (q (q (w 0x10143e9825d005e 0xe54039877900f2 0xd4c1c68848805f 0x20a03cc083069e) (w 0x31c1ba408186a6 0xdbc37d81570bde 0xb9403280250ad2 0xc5c03c83330662)) (q (w 0x38418040798572 0x1e61c880790102 0x2340378047124d 0xae019802a808f) (w 0x178412c81bd010d 0x2c30240818026 0x3441cc81bd0ed2 0x1642fd80810c2e))) (q (q (w 0x146407a82cf02fe 0x176c09d806f011a 0x430881970356 0x2e2f780130bc2) (w 0x21c26e825504ad 0x9c0de80c3017e 0x1784013c0f701fa 0x21a040c5db0026)) (q (w 0x2040de840d0fde 0x1c434185db0c22 0x20600985e10002 0x1784000816500dd) (w 0x185c041c2590026 0x20400985e10082 0x1b43c64041841e 0x56c37a82430072))))))) (q (q (q (q (q (q (w 0x1c43418087905e 0x1784000820f0082 0x2c2f780810026 0x23e12981648083) (w 0x260438683c90029 0x1bc047873301a2 0x9ec00985e10002 0x17bc00580810082)) (q (w 0x26040b0811a811f 0x1472051c01301a2 0x28c39981f90112 0x90c01c806d01ea) (w 0x4c40ad80030dea 0x4c2f08001011e 0x9ec12985ef0102 0x20a001c00b0082))) (q (q (w 0x5430b80430e66 0xc076826b02d2 0x2c040804104f6 0xe00985e10bde) (w 0x4c2f0863d0bdd 0x13c07280a88017 0x1a0c00580158326 0x17bc000861300e2)) (q (w 0x28406086048017 0x64c07a81f9012e 0x1c4341800b00ce 0x17bc00080130bc2) (w 0x250447d81008017 0x64c07a811b03f2 0x18f400a403980ce 0x1c4341800b0072)))) (q (q (q (w 0xc30980130bc2 0x3b42f780010c22 0x40388683010e 0x2e00985e10bde) (w 0x17ba00ac63d0ee5 0xfaa01cc03f010a 0x65c09885c31002 0x7e407a8193032a)) (q (w 0x1de401c86050142 0x15a434184ef0b7e 0x1c4037805b00e6 0x178430b84f9004a) (w 0xb9403280670026 0x17ba01cc6110c26 0x181402680a101b2 0xb9403280130bc2))) (q (q (w 0x1b434180148083 0x17bc0de805100e2 0x4c2f08041007e 0x56172806500ce) (w 0xe4020c0570005 0x170a00ac0150c2e 0x1ec30b81970212 0x10402e86130c22)) (q (w 0x11f201cc0150c2e 0x17bc0058001032e 0x10e00a85fb0c22 0xbb40fc828700f9) (w 0x154434183b70c1e 0x94038840f0156 0x28408485fb0c22 0x174021803f0c0a))))) (q (q (q (q (w 0x5400985e10c26 0x10401c804f0c2e 0x14c03540398c2e 0x484075804509c2) (w 0x12c20680990812 0x16540ea80210e92 0xec07984f30d06 0x68c012807100b6)) (q (w 0x184c02e8197034e 0x17bc001800b0002 0x542fd80390192 0x2e00985e10c22) (w 0xec07983b711b5 0x83c4bc8197034e 0x178439985ef0002 0x184c0bd800b0026))) (q (q (w 0x138200ac0c90006 0x1d4c075860f0b5e 0x3cc01680bf026e 0x94c134809d045e) (w 0x854108801504f6 0x83c4bc873302f6 0x13bc01285510016 0x1844001861300de)) (q (w 0x17840de83990002 0x5606485ef0026 0x864cf82a90ee1 0x3c37c89a30921) (w 0x3cc057801908da 0x17ec34983910042 0x13bc39981bd002a 0x17bc001800100de)))) (q (q (q (w 0x17840bc80c912f2 0x3e005820f0026 0x1b4098843703f5 0x1a0c27780bd045e) (w 0x6f4038806f013a 0x4c2f085ef04b2 0x1a4c032800f0c2e 0x1bec017401582f2)) (q (w 0xd40d5860f0c26 0x8b401f889f048e 0x185c1078611002a 0x84410a8733001e) (w 0x19400580130bc2 0x103a00ac1790d26 0x184c02e87e10fe2 0x17bc001800104b2))) (q (q (w 0x7c41e140198c22 0x1740cb85c30096 0x1afc13d861309f2 0x183c318825f0516) (w 0x227c01a860501e6 0x3c30b820f007e 0xb9400580130bc2 0xb9400c8611002a)) (q (w 0x3c30b820f002a 0x2c00985e10e66 0xa2c0848030802b 0x13e408140198bf6) (w 0x1a9403289810262 0x274c307801905ca 0x181405081a70c22 0x1ccc4cf826d007e)))))) (q (q (q (q (q (w 0x3bc00780ed0016 0x2e00985e1002a 0x176a007c04d0c2d 0x1aa41ef40158066) (w 0x5601f80148033 0xf7c00a838f0031 0x1342f740158026 0x608480150002)) (q (w 0x40374015804a 0x86000805a8033 0x403f81f30695 0xb60008072804b) (w 0x602017c0010149 0x40fc40318002 0xd600081f48067 0x1c201cc00100a9))) (q (q (w 0x403a403b8002 0x10e00080768083 0x1fa022c0010e2d 0x4046404b8002) (w 0x14e000817480a3 0x2da014c0010051 0x400b40558002 0x11e0008046802f)) (q (w 0x40a02bc0010165 0x406b405b8002 0x19613180d28003 0x2033c14b0c09) (w 0xa1c0244001859e 0x1e40198355041e 0x176a024c38f012e 0x8c307406b8286)))) (q (q (q (w 0xe3c30285fb0516 0x28418f80570722 0xe3c30280130bc2 0xbfa02bc8870047) (w 0x176a037c023116a 0x85c01940718016 0x1d60cb804680e7 0x185a01cc0390c09)) (q (w 0x6f4063805701ce 0x14202bc5ef0c26 0x176c164813b004e 0x15c30885ef0016) (w 0x9e01183008017 0x3a2028c02305f9 0x8c42540578046 0x1e601187a280ef))) (q (q (w 0xa8203dc02312fd 0x8c06a407d8046 0x7c01c86148047 0x17bc00181bd01a2) (w 0x31c37d80168007 0x17bc001861704b2 0x5e403440038016 0x5e0bc81588017)) (q (w 0x45200fc9930bb5 0x5e4453403982f2 0x1e603c85da80d3 0x23c203fc6bd0bb5) (w 0x5e42de408182f2 0x2164c885da8107 0x176a029c17900a5 0x5e4032405f80be))))) (q (q (q (q (w 0xde01b85da80cb 0xb2201fc03f0bb5 0xc2f0408782f2 0x15fc1e340038026) (w 0xa1c44188b08113 0x14645a806f00a2 0x1be042807b0549 0x16a03dc22d0005)) (q (w 0x16e308860f09f2 0xa042c25f0005 0x33c001408d893a 0x2660668002811f) (w 0xa04ec49b0005 0x1ac00140a38492 0x296130800280d7 0xa054c1490005))) (q (q (w 0x217400140ab8432 0x1de03b8002815f 0x22da058c6b10005 0x1e4001407b80f6) (w 0x2ce3ac800280f3 0xa05ac6750005 0x215400140838106 0x17e02f8002816f)) (q (w 0xa026c04d0005 0xfc001406580ca 0x1860308002807f 0x1fa001c00f0005) (w 0x1bc00e801b00f2 0x1dc348805f003e 0xc7c012400f807e 0x18442fd828b04fa)))) (q (q (q (w 0x156438385e10c1e 0x1dc302800f0076 0x73a007c013007e 0x2ca00ec8530116) (w 0xdc004401f814a 0x264047800f00d6 0x940578070804b 0x3e007803f00c2)) (q (w 0x960da82130069 0x27c09181350111 0x20440a40358126 0x21440a4037810a) (w 0x17e0468842807f 0x3ec22c81bf0e51 0x119c04f803508c2 0x12c153803b0e0e))) (q (q (w 0x1043238a1701fe 0xcc10780b4806b 0xd40cb80110e1a 0x12c01d86830126) (w 0x191c50b83b701fe 0x5a008c42b0082 0x20c05b81cf01e2 0xce04a8610802f)) (q (w 0x8e01380230599 0xcc3074027811a 0x1e22019c5fb0bc2 0xd600280ad1226) (w 0xae30289750055 0x26c00b801b004d 0x1e72002c00500c6 0x3c400f4017810e))))))))) (q (q (q (q (q (w 0x164177401b8026 0x542a885fb13ba 0xe640098039050e 0x7e03b8611001e) (w 0xb3c30980530bf5 0x7c00780190a32 0x4c403a40278026 0x3c03280b1003a)) (q (w 0x65c01f401d8026 0x4c405480f3008e 0x42f0403f8026 0x3cc04280a30366) (w 0x25c004803f0036 0x4c013864300fa 0x1ca2000c00f003e 0x3ec006828d0646))) (q (q (w 0x185c025802504de 0xb3c30786310c2a 0x7400085fb0bc2 0x14942db8779004e) (w 0x7c00c803b005a 0x1dc308800f0026 0x29c00580568003 0x60078001000e)) (q (w 0x17430980170005 0xe30880210b2a 0x4c007803d0055 0xc019804d0732) (w 0x3c00980010c0a 0x1bec021400180ee 0x2001c5fb063e 0xc3084001806a)))) (q (q (q (w 0x4026860500ee 0xe04e88428003 0x1dc00186fb00a9 0x152001c001017a) (w 0xc02686fb00ee 0x2ca000c001017a 0x1e3c098803704a6 0x16fc30b805b0c26)) (q (w 0x4c30886fb0042 0xc29380288007 0x1a40558013059e 0x1dc009800f0732) (w 0x122001c00108aa 0x183c02b805106ca 0xb942f0868f059e 0xec2db80190a4a))) (q (q (w 0x3c1cc80690156 0x422a80770026 0x1b403940038006 0x178434782cf0c2a) (w 0x6429282e50006 0x4c007839900d2 0xe000807708aa 0x146416780870061)) (q (w 0x18c400840078032 0x1c2f086170c1e 0xc0538057009e 0xe6430880690156) (w 0x4c007845500ee 0xa6c01140038002 0x23c02f807b00c6 0x712001c0010006))))) (q (q (w 0x1f32003c0130122 0xe414385e1063e 0x3c00a855d0732 0x4c001860500ee) (w 0x25d405080448013 0x19c1db831f06ba 0x178416786310052 0x2430280150aba)) (q (w 0xc00780770026 0x3c03b8007000a 0x600180010026 0x405e86fb005d) (w 0x1804d0c0a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h48 h55 h57 h59 h61 h79 h80 h95 h96 h97 h109 h119 h123 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u96 (R u80 (R u79 Z806 79) 80) 96)
  have u76 := (R u96 (R u80 (R u79 Z809 79) 80) 96)
  have u72 := (R u96 (R u80 (R u79 Z811 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z813 79) 80) 96)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u8 := (R (R (R Z3909 u48 48) u72 72) u112 112)
  have u12 := (R (R (R Z3931 u48 48) u76 76) u112 112)
  have u14 := (R (R (R Z3952 u48 48) u78 78) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u45 := (R (R (R Z4124 u48 48) u109 109) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2514685 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1375,(R Z2752 u119 119),Z4112⟩,⟨(R u65 Z446 65),(R u98 Z1736 98),(R Z3093 u59 59),(R u65 Z446 65)⟩,⟨Z936,(R Z2010 u119 119),Z3456,Z936⟩,⟨(R Z1154 u55 55),(R (R (R Z2378 u78 78) u109 109) u112 112),Z3801,(R Z1154 u55 55)⟩⟩,⟨⟨(R u12 (R u8 Z146 8) 12),(R u96 Z1425 96),Z2795,Z4160⟩,⟨(R u12 Z522 12),(R Z1794 u97 97),Z3177,(R u12 Z522 12)⟩,⟨(R u18 Z974 18),(R u45 Z2077 45),Z3577,(R u18 Z974 18)⟩,⟨(R u8 Z1201 8),(R (R Z2616 u55 55) u59 59),Z3833,(R u8 Z1201 8)⟩⟩,⟨⟨(R u65 Z239 65),Z1490,Z2897,(R u65 Z239 65)⟩,⟨(R u45 (R u14 Z625 14) 45),(R u45 Z1867 45),(R Z3225 u128 128),(R u45 (R u14 Z625 14) 45)⟩,⟨(R Z1044 u17 17),Z2170,Z3642,(R Z1044 u17 17)⟩,⟨(R u57 Z1254 57),Z2656,Z3874,(R u57 Z1254 57)⟩⟩,⟨⟨(R u79 Z343 79),(R u96 Z1528 96),(R u57 Z2966 57),(R u79 Z343 79)⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1949 98),Z3325,(R u80 (R u79 Z755 79) 80)⟩,⟨(R u18 Z1081 18),(R u12 Z2239 12),Z3733,(R u18 Z1081 18)⟩,⟨(R u82 Z1323 82),Z2707,(R (R Z4041 u48 48) u112 112),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1390 u95 95) u123 123),Z2757,Z4119⟩,⟨(R u65 Z452 65),Z1752,Z3112,(R u65 Z452 65)⟩,⟨Z951,(R u8 Z2027 8),Z3496,Z951⟩,⟨Z1161,(R u63 (R u45 Z2396 45) 63),Z3808,Z1161⟩⟩,⟨⟨Z194,(R u96 Z1438 96),(R Z2805 u114 114),Z194⟩,⟨Z554,(R u34 Z1810 34),(R Z3199 u61 61),Z554⟩,⟨(R u82 Z1000 82),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3591,(R u82 Z1000 82)⟩,⟨Z1215,Z2630,Z3840,Z1215⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),(R Z1494 u95 95),(R (R Z2906 u119 119) u128 128),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,⟨(R u45 Z637 45),Z1894,(R u63 Z3235 63),(R u45 Z637 45)⟩,⟨Z1057,(R Z2195 u59 59),Z3680,Z1057⟩,⟨Z1273,Z2678,Z3881,Z1273⟩⟩,⟨⟨(R Z349 u72 72),(R u96 Z1539 96),(R Z2991 u50 50),(R Z349 u72 72)⟩,⟨(R (R u79 Z776 79) u95 95),(R Z1979 u55 55),Z3333,(R (R u79 Z776 79) u95 95)⟩,⟨(R u82 Z1107 82),(R (R Z2271 u76 76) u112 112),Z3739,(R u82 Z1107 82)⟩,⟨(R u82 Z1332 82),(R (R Z2722 u55 55) u61 61),Z4049,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u12 Z1397 12),(R Z2779 u50 50),(R (R Z4136 u48 48) u112 112)⟩,⟨(R u14 (R u12 Z472 12) 14),(R Z1768 u33 33),(R (R Z3119 u123 123) u128 128),(R u14 (R u12 Z472 12) 14)⟩,⟨Z962,(R (R Z2059 u72 72) u112 112),Z3538,Z962⟩,⟨(R (R Z1179 u95 95) u119 119),(R u127 (R u79 Z2428 79) 127),Z3817,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1470 u61 61),Z2872,(R u65 Z221 65)⟩,⟨(R Z562 u76 76),(R u98 Z1828 98),Z3211,(R Z562 u76 76)⟩,⟨Z1023,(R u98 Z2148 98),Z3596,Z1023⟩,⟨(R Z1231 u72 72),(R Z2643 u119 119),Z3858,(R Z1231 u72 72)⟩⟩,⟨⟨(R u8 Z303 8),(R Z1499 u95 95),(R Z2911 u128 128),(R u8 Z303 8)⟩,⟨(R (R Z669 u78 78) u109 109),(R u34 Z1911 34),(R u127 Z3255 127),(R (R Z669 u78 78) u109 109)⟩,⟨Z1065,Z2205,Z3686,Z1065⟩,⟨(R (R Z1286 u81 81) u121 121),Z2682,Z3885,(R (R Z1286 u81 81) u121 121)⟩⟩,⟨⟨(R u1 Z421 1),(R u63 Z1568 63),(R (R Z3013 u114 114) u121 121),(R u1 Z421 1)⟩,⟨(R u82 Z910 82),Z1985,Z3341,(R u82 Z910 82)⟩,⟨(R u82 Z1115 82),(R (R u45 Z2299 45) u61 61),Z3786,(R u82 Z1115 82)⟩,⟨Z1346,Z2735,Z4059,Z1346⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u12 Z1410 12),Z2787,Z4153⟩,⟨(R u12 Z515 12),Z1789,(R u127 Z3152 127),(R u12 Z515 12)⟩,⟨(R Z966 u81 81),(R u57 Z2067 57),Z3543,(R Z966 u81 81)⟩,⟨(R u8 Z1185 8),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3828,(R u8 Z1185 8)⟩⟩,⟨⟨(R u65 Z232 65),Z1479,(R Z2881 u55 55),(R u65 Z232 65)⟩,⟨(R (R u12 Z588 12) u16 16),Z1852,Z3221,(R (R u12 Z588 12) u16 16)⟩,⟨Z1037,(R u98 Z2158 98),Z3633,Z1037⟩,⟨(R u57 Z1245 57),Z2652,Z3862,(R u57 Z1245 57)⟩⟩,⟨⟨(R u8 Z310 8),(R u14 Z1510 14),(R (R (R u57 Z2934 57) u59 59) u61 61),(R u8 Z310 8)⟩,⟨(R (R u14 Z695 14) u16 16),(R u98 Z1942 98),(R u63 Z3269 63),(R (R u14 Z695 14) u16 16)⟩,⟨(R Z1072 u81 81),(R Z2221 u123 123),Z3719,(R Z1072 u81 81)⟩,⟨(R u18 Z1306 18),(R Z2696 u114 114),Z4022,(R u18 Z1306 18)⟩⟩,⟨⟨(R u65 Z437 65),(R u96 (R u80 Z1649 80) 96),Z3084,(R u65 Z437 65)⟩,⟨Z924,(R Z2005 u119 119),Z3408,Z924⟩,⟨Z1129,(R u45 (R u14 Z2339 14) 45),Z3792,Z1129⟩,⟨(R Z1366 u59 59),(R Z2747 u119 119),Z4103,(R Z1366 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1381,Z2753,Z4113⟩,⟨(R u65 Z447 65),(R u98 Z1739 98),(R Z3094 u59 59),(R u65 Z447 65)⟩,⟨Z937,Z2011,Z3488,Z937⟩,⟨(R Z1155 u55 55),(R (R (R Z2379 u78 78) u109 109) u112 112),Z3803,(R Z1155 u55 55)⟩⟩,⟨⟨(R u12 (R u8 Z158 8) 12),(R u96 Z1427 96),Z2799,Z4163⟩,⟨Z528,(R Z1795 u97 97),Z3192,Z528⟩,⟨(R u18 Z983 18),(R u57 (R u45 Z2083 45) 57),Z3578,(R u18 Z983 18)⟩,⟨(R u96 Z1210 96),(R (R Z2619 u55 55) u59 59),Z3835,(R u96 Z1210 96)⟩⟩,⟨⟨Z244,Z1491,Z2898,Z244⟩,⟨(R u14 Z626 14),(R u45 Z1872 45),(R Z3226 u128 128),(R u14 Z626 14)⟩,⟨Z1051,Z2172,Z3644,Z1051⟩,⟨Z1262,Z2664,Z3875,Z1262⟩⟩,⟨⟨(R u79 Z344 79),(R u96 Z1530 96),(R u57 Z2968 57),(R u79 Z344 79)⟩,⟨(R u80 (R u79 Z757 79) 80),Z1955,Z3327,(R u80 (R u79 Z757 79) 80)⟩,⟨(R u18 Z1083 18),(R u12 Z2243 12),Z3735,(R u18 Z1083 18)⟩,⟨(R u82 Z1325 82),Z2710,Z4044,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1392 u95 95) u123 123),Z2761,Z4120⟩,⟨Z455,Z1763,Z3113,Z455⟩,⟨Z952,(R u8 Z2030 8),Z3517,Z952⟩,⟨Z1167,(R u63 Z2399 63),Z3809,Z1167⟩⟩,⟨⟨(R u1 Z207 1),(R Z1444 u76 76),Z2859,(R u1 Z207 1)⟩,⟨(R u79 Z555 79),Z1824,(R Z3200 u61 61),(R u79 Z555 79)⟩,⟨(R u82 Z1007 82),(R u34 Z2125 34),Z3593,(R u82 Z1007 82)⟩,⟨(R u96 Z1217 96),Z2636,Z3841,(R u96 Z1217 96)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),(R Z1495 u95 95),(R (R Z2907 u119 119) u128 128),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨(R u45 Z638 45),(R (R Z1900 u97 97) u109 109),(R u63 Z3236 63),(R u45 Z638 45)⟩,⟨Z1058,(R Z2196 u59 59),Z3682,Z1058⟩,⟨(R Z1282 u81 81),Z2679,Z3882,(R Z1282 u81 81)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R u96 Z1541 96),Z3003,(R (R u8 Z377 8) u16 16)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1982 u55 55),Z3335,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1109 82),(R (R Z2275 u76 76) u112 112),Z3756,(R u82 Z1109 82)⟩,⟨(R u82 Z1334 82),(R (R Z2724 u55 55) u61 61),Z4053,(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1398,Z2781,(R (R Z4137 u48 48) u112 112)⟩,⟨(R (R (R Z507 u66 66) u76 76) u78 78),Z1777,(R (R Z3120 u123 123) u128 128),(R (R (R Z507 u66 66) u76 76) u78 78)⟩,⟨Z963,(R (R Z2062 u72 72) u112 112),Z3539,Z963⟩,⟨(R (R Z1180 u95 95) u119 119),Z2488,Z3823,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1471 u61 61),Z2874,(R u65 Z225 65)⟩,⟨(R u12 Z568 12),(R u98 Z1836 98),Z3212,(R u12 Z568 12)⟩,⟨Z1025,(R u98 Z2151 98),Z3613,Z1025⟩,⟨Z1235,(R (R Z2645 u119 119) u123 123),Z3859,Z1235⟩⟩,⟨⟨(R u8 Z304 8),Z1500,(R u57 Z2920 57),(R u8 Z304 8)⟩,⟨(R u14 Z677 14),(R u98 Z1932 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R u14 Z677 14)⟩,⟨Z1069,Z2211,Z3688,Z1069⟩,⟨(R (R Z1287 u81 81) u121 121),Z2690,Z3886,(R (R Z1287 u81 81) u121 121)⟩⟩,⟨⟨(R u1 Z424 1),(R u63 Z1571 63),(R (R Z3015 u114 114) u121 121),(R u1 Z424 1)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1988,Z3397,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1120 82),(R (R u45 Z2300 45) u61 61),Z3787,(R u82 Z1120 82)⟩,⟨Z1355,Z2736,Z4060,Z1355⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u12 Z1414 12),Z2788,Z4154⟩,⟨(R u12 Z516 12),Z1790,(R u127 Z3154 127),(R u12 Z516 12)⟩,⟨(R Z967 u81 81),(R u57 (R u45 Z2070 45) 57),Z3572,(R Z967 u81 81)⟩,⟨(R u8 Z1188 8),Z2594,Z3829,(R u8 Z1188 8)⟩⟩,⟨⟨(R u65 Z233 65),Z1480,(R Z2882 u55 55),(R u65 Z233 65)⟩,⟨(R (R u12 Z590 12) u16 16),(R u45 Z1854 45),Z3222,(R (R u12 Z590 12) u16 16)⟩,⟨Z1038,(R u98 Z2160 98),Z3635,Z1038⟩,⟨Z1247,Z2653,Z3866,Z1247⟩⟩,⟨⟨(R u79 Z340 79),(R u14 Z1519 14),(R (R (R u57 Z2935 57) u59 59) u61 61),(R u79 Z340 79)⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1943 98),(R (R Z3290 u32 32) u48 48),(R u80 (R u79 Z751 79) 80)⟩,⟨(R Z1074 u81 81),(R Z2222 u123 123),Z3721,(R Z1074 u81 81)⟩,⟨(R u18 Z1308 18),(R Z2697 u114 114),(R (R Z4025 u48 48) u112 112),(R u18 Z1308 18)⟩⟩,⟨⟨(R u65 Z440 65),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z3089,(R u65 Z440 65)⟩,⟨Z926,Z2006,Z3436,Z926⟩,⟨Z1140,(R u14 Z2348 14),Z3793,Z1140⟩,⟨(R Z1367 u59 59),(R Z2748 u119 119),(R (R Z4105 u48 48) u112 112),(R Z1367 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1388 u95 95),Z2755,(R (R Z4115 u48 48) u112 112)⟩,⟨(R u65 Z449 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3096 u59 59),(R u65 Z449 65)⟩,⟨Z948,Z2014,Z3493,Z948⟩,⟨Z1156,Z2382,Z3805,Z1156⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),Z1429,(R Z2802 u114 114),Z4164⟩,⟨(R u79 Z550 79),(R Z1796 u97 97),Z3194,(R u79 Z550 79)⟩,⟨(R u82 Z997 82),Z2094,Z3579,(R u82 Z997 82)⟩,⟨Z1212,(R (R Z2620 u55 55) u59 59),Z3837,Z1212⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z1492,Z2901,(R u14 (R u8 Z249 8) 14)⟩,⟨(R u45 (R u14 Z627 14) 45),Z1881,(R Z3227 u128 128),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1052,(R Z2191 u59 59),Z3658,Z1052⟩,⟨Z1264,Z2665,Z3877,Z1264⟩⟩,⟨⟨Z345,Z1533,(R u57 Z2971 57),Z345⟩,⟨(R u80 (R u79 Z759 79) 80),Z1958,Z3328,(R u80 (R u79 Z759 79) 80)⟩,⟨(R u18 Z1089 18),Z2252,Z3737,(R u18 Z1089 18)⟩,⟨(R u82 Z1328 82),Z2719,Z4045,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1393 u95 95) u123 123),Z2767,Z4122⟩,⟨(R u14 (R u12 Z460 12) 14),Z1765,Z3117,(R u14 (R u12 Z460 12) 14)⟩,⟨Z960,Z2040,Z3524,Z960⟩,⟨(R Z1176 u95 95),(R u127 Z2425 127),Z3810,(R Z1176 u95 95)⟩⟩,⟨⟨(R u1 Z211 1),Z1447,Z2870,(R u1 Z211 1)⟩,⟨(R u79 Z556 79),(R u98 Z1826 98),(R Z3201 u61 61),(R u79 Z556 79)⟩,⟨(R u82 Z1009 82),(R u34 Z2126 34),Z3594,(R u82 Z1009 82)⟩,⟨(R u96 Z1223 96),(R (R Z2641 u119 119) u123 123),Z3849,(R u96 Z1223 96)⟩⟩,⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),(R Z1496 u95 95),(R (R Z2909 u119 119) u128 128),(R (R (R Z299 u66 66) u72 72) u78 78)⟩,⟨(R u79 Z656 79),(R (R Z1903 u97 97) u109 109),(R u63 Z3246 63),(R u79 Z656 79)⟩,⟨Z1063,Z2198,Z3683,Z1063⟩,⟨(R (R Z1283 u81 81) u121 121),Z2680,Z3883,(R (R Z1283 u81 81) u121 121)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z1551 u78 78),Z3004,(R (R u8 Z378 8) u16 16)⟩,⟨(R u82 Z906 82),(R Z1983 u55 55),Z3337,(R u82 Z906 82)⟩,⟨(R u82 Z1113 82),(R u45 Z2294 45),Z3763,(R u82 Z1113 82)⟩,⟨Z1337,(R (R Z2726 u55 55) u61 61),Z4054,Z1337⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u12 Z1402 12),Z2782,(R (R Z4139 u48 48) u112 112)⟩,⟨(R (R (R Z511 u66 66) u76 76) u78 78),Z1778,(R (R Z3122 u123 123) u128 128),(R (R (R Z511 u66 66) u76 76) u78 78)⟩,⟨(R Z964 u81 81),(R (R Z2063 u72 72) u112 112),Z3540,(R Z964 u81 81)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u57 Z2499 57),Z3826,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1473 u61 61),Z2876,(R u65 Z227 65)⟩,⟨(R u12 Z573 12),(R u98 Z1837 98),Z3213,(R u12 Z573 12)⟩,⟨Z1027,(R u98 Z2154 98),Z3620,Z1027⟩,⟨(R u57 Z1239 57),(R (R Z2646 u119 119) u123 123),Z3860,(R u57 Z1239 57)⟩⟩,⟨⟨(R u8 Z306 8),(R u14 Z1506 14),(R u57 Z2922 57),(R u8 Z306 8)⟩,⟨(R u14 Z691 14),(R u98 Z1936 98),(R u63 Z3265 63),(R u14 Z691 14)⟩,⟨(R Z1070 u81 81),(R Z2217 u123 123),Z3716,(R Z1070 u81 81)⟩,⟨Z1288,Z2691,Z3890,Z1288⟩⟩,⟨⟨Z429,(R u96 (R u80 Z1644 80) 96),(R (R Z3016 u114 114) u121 121),Z429⟩,⟨Z917,Z1991,Z3399,Z917⟩,⟨(R u82 Z1121 82),(R (R u45 Z2302 45) u61 61),Z3789,(R u82 Z1121 82)⟩,⟨(R Z1363 u59 59),Z2744,Z4061,(R Z1363 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u96 Z1421 96),Z2793,Z4156⟩,⟨(R u12 Z520 12),Z1791,(R u127 Z3165 127),(R u12 Z520 12)⟩,⟨(R Z969 u81 81),(R u57 Z2074 57),Z3574,(R Z969 u81 81)⟩,⟨Z1189,Z2604,Z3830,Z1189⟩⟩,⟨⟨(R u65 Z237 65),Z1481,(R Z2883 u55 55),(R u65 Z237 65)⟩,⟨Z618,(R u45 Z1860 45),Z3223,Z618⟩,⟨Z1039,(R u98 Z2161 98),Z3639,Z1039⟩,⟨(R u57 Z1248 57),Z2654,Z3868,(R u57 Z1248 57)⟩⟩,⟨⟨(R u79 Z341 79),(R u14 Z1520 14),(R (R (R u57 Z2938 57) u59 59) u61 61),(R u79 Z341 79)⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1944 98),Z3317,(R u80 (R u79 Z752 79) 80)⟩,⟨(R Z1075 u81 81),Z2223,Z3722,(R Z1075 u81 81)⟩,⟨(R u82 Z1316 82),(R Z2699 u114 114),Z4034,(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z441 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3090,(R u65 Z441 65)⟩,⟨Z934,(R Z2008 u119 119),Z3437,Z934⟩,⟨(R Z1151 u55 55),(R u14 Z2349 14),Z3799,(R Z1151 u55 55)⟩,⟨Z1369,(R Z2749 u119 119),Z4108,Z1369⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1389 u95 95) u123 123),Z2756,Z4118⟩,⟨(R u65 Z450 65),Z1746,Z3111,(R u65 Z450 65)⟩,⟨Z950,(R u8 Z2021 8),Z3495,Z950⟩,⟨Z1158,(R u63 (R u45 Z2394 45) 63),Z3806,Z1158⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),(R u96 Z1433 96),(R Z2804 u114 114),Z4167⟩,⟨(R u79 Z551 79),(R u34 Z1802 34),(R Z3198 u61 61),(R u79 Z551 79)⟩,⟨(R u82 Z998 82),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3589,(R u82 Z998 82)⟩,⟨(R u96 Z1213 96),Z2624,Z3839,(R u96 Z1213 96)⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z1493,Z2904,(R u14 (R u8 Z261 8) 14)⟩,⟨(R u45 (R u14 Z628 14) 45),Z1882,(R Z3229 u128 128),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1053,(R Z2193 u59 59),Z3660,Z1053⟩,⟨Z1267,(R Z2673 u50 50),Z3880,Z1267⟩⟩,⟨⟨(R u79 Z346 79),Z1535,(R u57 Z2972 57),(R u79 Z346 79)⟩,⟨(R u79 Z761 79),Z1959,Z3331,(R u79 Z761 79)⟩,⟨(R u82 Z1103 82),Z2257,Z3738,(R u82 Z1103 82)⟩,⟨(R u82 Z1329 82),(R (R Z2721 u55 55) u61 61),Z4046,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1394,Z2768,(R (R Z4135 u48 48) u112 112)⟩,⟨(R u14 (R u12 Z471 12) 14),Z1766,(R (R Z3118 u123 123) u128 128),(R u14 (R u12 Z471 12) 14)⟩,⟨Z961,Z2043,Z3536,Z961⟩,⟨(R (R Z1177 u95 95) u119 119),(R u127 (R u79 Z2427 79) 127),Z3813,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z213 1),(R Z1469 u61 61),Z2871,(R u1 Z213 1)⟩,⟨(R u79 Z557 79),(R u98 Z1827 98),Z3210,(R u79 Z557 79)⟩,⟨(R u82 Z1011 82),(R u98 Z2145 98),Z3595,(R u82 Z1011 82)⟩,⟨(R u96 Z1226 96),(R (R Z2642 u119 119) u123 123),Z3854,(R u96 Z1226 96)⟩⟩,⟨⟨Z300,(R Z1497 u95 95),(R (R Z2910 u119 119) u128 128),Z300⟩,⟨(R u79 Z658 79),Z1905,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u79 Z658 79)⟩,⟨Z1064,Z2200,Z3684,Z1064⟩,⟨(R (R Z1285 u81 81) u121 121),Z2681,Z3884,(R (R Z1285 u81 81) u121 121)⟩⟩,⟨⟨Z406,(R u63 Z1566 63),Z3007,Z406⟩,⟨(R u82 Z907 82),(R Z1984 u55 55),Z3339,(R u82 Z907 82)⟩,⟨(R u82 Z1114 82),(R (R u45 Z2297 45) u61 61),Z3784,(R u82 Z1114 82)⟩,⟨Z1341,Z2733,(R (R Z4056 u48 48) u112 112),Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u12 Z1404 12),Z2783,(R (R Z4140 u48 48) u112 112)⟩,⟨Z512,Z1780,(R Z3123 u128 128),Z512⟩,⟨(R Z965 u81 81),Z2064,Z3542,(R Z965 u81 81)⟩,⟨Z1182,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3827,Z1182⟩⟩,⟨⟨(R u65 Z231 65),Z1478,(R Z2880 u55 55),(R u65 Z231 65)⟩,⟨(R (R u12 Z586 12) u16 16),(R u98 Z1839 98),Z3220,(R (R u12 Z586 12) u16 16)⟩,⟨Z1032,(R u98 Z2157 98),Z3632,Z1032⟩,⟨(R u57 Z1242 57),Z2647,Z3861,(R u57 Z1242 57)⟩⟩,⟨⟨(R u8 Z307 8),(R u14 Z1508 14),(R (R (R u57 Z2933 57) u59 59) u61 61),(R u8 Z307 8)⟩,⟨(R (R u14 Z694 14) u16 16),(R u98 Z1937 98),(R u63 Z3266 63),(R (R u14 Z694 14) u16 16)⟩,⟨(R Z1071 u81 81),(R Z2219 u123 123),Z3718,(R Z1071 u81 81)⟩,⟨(R u18 Z1303 18),Z2693,Z4017,(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z434 65),(R u96 (R u80 Z1646 80) 96),Z3071,(R u65 Z434 65)⟩,⟨Z922,Z1997,Z3403,Z922⟩,⟨Z1126,Z2329,Z3791,Z1126⟩,⟨(R Z1364 u59 59),Z2746,Z4063,(R Z1364 u59 59)⟩⟩⟩,⟨⟨⟨Z139,Z1424,Z2794,Z4158⟩,⟨(R u12 Z521 12),Z1792,(R (R Z3175 u109 109) u121 121),(R u12 Z521 12)⟩,⟨Z970,(R u57 (R u45 Z2076 45) 57),Z3575,Z970⟩,⟨(R u8 Z1192 8),(R (R Z2615 u55 55) u59 59),Z3832,(R u8 Z1192 8)⟩⟩,⟨⟨(R u65 Z238 65),Z1482,(R Z2884 u55 55),(R u65 Z238 65)⟩,⟨(R u14 Z624 14),(R u45 Z1866 45),(R Z3224 u128 128),(R u14 Z624 14)⟩,⟨Z1043,Z2166,Z3641,Z1043⟩,⟨(R u57 Z1251 57),Z2655,Z3873,(R u57 Z1251 57)⟩⟩,⟨⟨Z342,(R u96 Z1527 96),Z2965,Z342⟩,⟨(R u80 (R u79 Z754 79) 80),(R u98 Z1948 98),Z3318,(R u80 (R u79 Z754 79) 80)⟩,⟨Z1076,(R u12 Z2233 12),Z3724,Z1076⟩,⟨(R u82 Z1319 82),Z2706,Z4038,(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1735 98),(R Z3092 u59 59),(R u65 Z443 65)⟩,⟨Z935,(R Z2009 u119 119),Z3439,Z935⟩,⟨(R Z1153 u55 55),(R (R (R Z2377 u78 78) u109 109) u112 112),Z3800,(R Z1153 u55 55)⟩,⟨Z1370,(R Z2750 u119 119),Z4109,Z1370⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
