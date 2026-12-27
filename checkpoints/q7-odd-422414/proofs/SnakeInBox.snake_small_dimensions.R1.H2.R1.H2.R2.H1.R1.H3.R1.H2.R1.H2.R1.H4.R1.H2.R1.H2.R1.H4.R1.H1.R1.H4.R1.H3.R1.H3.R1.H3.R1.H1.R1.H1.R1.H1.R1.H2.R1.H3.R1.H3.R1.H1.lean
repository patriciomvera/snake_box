import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2521674 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131957099724906) (lf 90119) (lf 90119)) (lf 96768768655502) (lf 14564368533) (lf 1056831)) (node (lf 113811198697611) (lf 12282290327) (lf 6241820701) (lf 3211583)) (node (lf 32437539397651) (lf 56630151028807) (lf 136905372803241) (lf 3342701)) (node (lf 7046832169) (lf 12322848423588720623630) (lf 7852548147) (lf 102265050841116))) (node (node (lf 11208351879) (lf 1466419) (lf 1777753) (lf 3350935)) (node (lf 3422740499) (lf 136901614280857) (lf 778319) (lf 3408207)) (node (lf 1286173) (lf 1035945575462789254) (lf 129207851638955) (lf 3277173)) (node (lf 58827831894059) (lf 53331750412361) (lf 136905641074869) (lf 1490998))) (node (node (lf 9597722763) (lf 4094074931) (lf 66526426767385) (lf 3227941)) (node (lf 810733705035423890) (lf 103366643826842) (lf 7181492323) (lf 3440987)) (node (lf 1253521) (lf 8560262142083443769480) (lf 13429788193594314162220) (lf 3383707)) (node (lf 1053937981860438154) (lf 123709085573265) (lf 70926621024345) (lf 136351925076026))) (node (node (lf 43431850270727) (lf 31339772796951) (lf 136903761928345) (lf 3309875)) (node (lf 118209782161559) (lf 139100905971869) (lf 15504007335) (lf 3424615)) (node (lf 56628003266567) (lf 6241755211) (lf 70926084186193) (lf 128652524994576)) (node (lf 8707709976289488486540) (lf 5839151123) (lf 68727329235005) (lf 138552290541646)))) (node (node (node (node (lf 1204359) (lf 138554572243056) (lf 1204359) (lf 1204359)) (lf 62125695688721) (lf 48934106587159) (lf 8658067569)) (node (lf 13892968591) (lf 66524279136309) (lf 68725987057693) (lf 3195205)) (node (lf 3959660571) (lf 12027664488512367419398) (lf 1117020816129196200) (lf 3457393)) (node (lf 15637749927) (lf 114912858300559) (lf 203417436438578) (lf 123155772080156))) (node (node (lf 13356032135) (lf 3959873587) (lf 53332287348809) (lf 3514795)) (node (lf 10134659219) (lf 1531963) (lf 70925010313297) (lf 3539279)) (node (lf 10478164998020038606860) (lf 4899528713) (lf 129758144315562) (lf 3375481)) (node (lf 10994736881380184383498) (lf 53331750412305) (lf 138554908508340) (lf 126456051843126))) (node (node (lf 11476787339) (lf 7852204085) (lf 119311441764505) (lf 3162411)) (node (lf 47830433718291) (lf 33539064504349) (lf 1917155) (lf 3318163)) (node (lf 123155772539024) (lf 7181295691) (lf 139104127639757) (lf 3506559)) (node (lf 7315234859) (lf 132506252353737) (lf 13872528070710125068344) (lf 1835104))) (node (node (lf 9961593089371192508422) (lf 34638307581975) (lf 5570650139) (lf 3424567)) (node (lf 12282159239) (lf 4228341815) (lf 1908841) (lf 3260777)) (node (lf 127005338443943) (lf 7315628109) (lf 13577380161132188794928) (lf 100065759117336)) (node (lf 34637770711055) (lf 14228807826) (lf 14020102025498287898684) (lf 131955757547606)))) (node (node (node (lf 1543626759) (lf 132503030849705) (lf 12617996332616565440534) (lf 8657969249)) (node (lf 10035244958226898321416) (lf 66524279119897) (lf 139103053717661) (lf 3342661)) (node (lf 10537361555) (lf 113812943986823) (lf 59930565173291) (lf 3359091)) (node (lf 12416524425) (lf 936862535504150670) (lf 8121131093) (lf 138548935098396))) (node (node (lf 40133852274697) (lf 102816619602099) (lf 48934106505241) (lf 3375377)) (node (lf 14161207443) (lf 11584834534455804051482) (lf 12987084341976450695256) (lf 3408215)) (node (lf 8117414155484147122316) (lf 99135754527527676485877768) (lf 62129722712141) (lf 3506553)) (node (lf 102815948431499) (lf 62127843385361) (lf 1892567) (lf 138550679928886))) (node (node (lf 13624500363) (lf 16443154611) (lf 119311441666201) (lf 3359023)) (node (lf 47832446984211) (lf 68723570810909) (lf 57731273252903) (lf 3490145)) (node (lf 1482925) (lf 12175328513094859710474) (lf 139104127393965) (lf 95667175669776)) (node (lf 90673421238059478307651596) (lf 8855378520966094717072) (lf 16712114361) (lf 2031736))) (node (node (lf 9731956871) (lf 11437260579116744491030) (lf 1558296054108602394) (lf 3211577)) (node (lf 48929945346069) (lf 696397) (lf 66528037642313) (lf 3391851)) (node (lf 127005875298439) (lf 15906480331) (lf 132507057660081) (lf 117657945423896)) (node (lf 11142112670088899641358) (lf 7852433491) (lf 139104127525053) (lf 128657893703776)))) (node (node (node (lf 4764917767) (lf 797232803100295312) (lf 14430134471) (lf 3219847)) (node (lf 11879456909) (lf 136901614297269) (lf 794719) (lf 3162443)) (node (lf 102814874558603) (lf 127008023044231) (lf 1630362445917274154) (lf 3506547)) (node (lf 32438747504683) (lf 113813011087502) (lf 68727597867093) (lf 126455514972206))) (node (node (lf 2885804043) (lf 100067639189650) (lf 66526426865689) (lf 3244315)) (node (lf 7748434236364146507923) (lf 103916399583387) (lf 15101305041) (lf 3539287)) (node (lf 10335993998) (lf 14564335817) (lf 68727060930605) (lf 3391869)) (node (lf 129204361715851) (lf 132505178595533) (lf 2039929) (lf 123157785346106))) (node (node (lf 774704907479523466) (lf 12685058197) (lf 136903762026649) (lf 3506479)) (node (lf 100615582834835) (lf 139100906021045) (lf 1612345298024710182) (lf 3309923)) (node (lf 56628003282983) (lf 128656552321162) (lf 1974385) (lf 113259361976336)) (node (lf 12685025453) (lf 696403) (lf 136905641238713) (lf 126457662455886))) (node (node (lf 13892722831) (lf 12416639143) (lf 6510321741) (lf 3506491)) (node (lf 10330573028832560988168) (lf 1745101) (lf 136905372803303) (lf 3539307)) (node (lf 1384489) (lf 8707854109071898132620) (lf 132506990543024) (lf 131951596797976)) (node (lf 97318524477583) (lf 14832804051) (lf 139104060407996) (lf 128658296356966))))) (node (node (node (node (node (lf 155659) (lf 136355146301546) (lf 155659) (lf 155659)) (lf 96218677297294) (lf 16443482325) (lf 778303)) (node (lf 11745222791) (lf 828762948696850582) (lf 8389369933) (lf 3350935)) (node (lf 1946378259) (lf 56630687948871) (lf 132506789159081) (lf 3285391)) (node (lf 7046897705) (lf 12322848423588720590862) (lf 7852417075) (lf 1277980))) (node (node (lf 13355835527) (lf 3691421747) (lf 53332287348821) (lf 3416479)) (node (lf 5570224147) (lf 136901614182553) (lf 6376054863) (lf 3440975)) (node (lf 51129237069837) (lf 1646665) (lf 129758144512202) (lf 3309941)) (node (lf 58827026554891) (lf 62127843434569) (lf 139104664330421) (lf 113261912113206))) (node (node (lf 11476770955) (lf 7852171315) (lf 103972048137830297449857048) (lf 3260709)) (node (lf 954862087519273109) (lf 103366643761306) (lf 194620672491619) (lf 3473755)) (node (lf 1843353) (lf 1663051) (lf 139104396091627) (lf 3408255)) (node (lf 1053944578930204810) (lf 132505178595473) (lf 66527500640313) (lf 138550948364346))) (node (node (lf 43433863553039) (lf 34638441930791) (lf 9150562459341049888920) (lf 3326259)) (node (lf 12282159251) (lf 139100905906333) (lf 127008828350631) (lf 3457383)) (node (lf 56628540137479) (lf 7315497035) (lf 13577380161132188991568) (lf 131951059927056)) (node (lf 1433647) (lf 679955) (lf 14020102025498824900700) (lf 123159664394326)))) (node (node (node (node (lf 1204363) (lf 138555109113976) (lf 1204363) (lf 1204363)) (lf 11216124826914795126824) (lf 12617996333166656897094) (lf 8658067553)) (node (lf 7600842263877932630150) (lf 31339772715033) (lf 139103322218709) (lf 3227973)) (node (lf 3959644179) (lf 12027736546106405347334) (lf 1117024664621220008) (lf 3482023)) (node (lf 12416589993) (lf 114912858267791) (lf 203416228479026) (lf 128653330300956))) (node (node (lf 7305658333200028598407) (lf 3691405331) (lf 66526963769431) (lf 3547567)) (node (lf 10403094675) (lf 33539064487963) (lf 70925010280529) (lf 3211601)) (node (lf 12684861595) (lf 5973352521) (lf 129207784521898) (lf 3408249)) (node (lf 102816082665643) (lf 62127843434513) (lf 2040039) (lf 128655075131446))) (node (node (lf 13624270987) (lf 7852236853) (lf 123709622509769) (lf 3195179)) (node (lf 30238247673863) (lf 33539064438813) (lf 1892455) (lf 3375457)) (node (lf 160532187676712) (lf 5302214667) (lf 139104127639725) (lf 3539327)) (node (lf 4094042157) (lf 132505178546321) (lf 13872528070709319761976) (lf 1884262))) (node (node (lf 9731956875) (lf 11437260579666835947558) (lf 1558297154291384394) (lf 3473719)) (node (lf 14429642887) (lf 4228341807) (lf 66528037642343) (lf 3309929)) (node (lf 100617059360903) (lf 100344827939109294114947084) (lf 13577380161131920359472) (lf 102264782405656)) (node (lf 11142112670088899674150) (lf 14363025554) (lf 139104664527069) (lf 136353804124246)))) (node (node (node (lf 2617368583) (lf 132503030849681) (lf 14564384979) (lf 3162371)) (node (lf 10035389073414974177288) (lf 66524279021593) (lf 139103053652125) (lf 3162439)) (node (lf 10537361547) (lf 127008023109831) (lf 59930564976683) (lf 3391859)) (node (lf 15637881001) (lf 936862535504150670) (lf 8121131061) (lf 1425454))) (node (node (lf 900812294652559497) (lf 100617462112403) (lf 66526426882073) (lf 3522833)) (node (lf 12013756563) (lf 11584834534455803985946) (lf 12987084341976450695248) (lf 3424599)) (node (lf 1269911) (lf 14027399367) (lf 62129722712109) (lf 3187075)) (node (lf 129205167038635) (lf 62128917192721) (lf 1892535) (lf 1523770))) (node (node (lf 15944059559947) (lf 12685090997) (lf 136903762043033) (lf 3408175)) (node (lf 47832446984199) (lf 68723570745373) (lf 1612345848116297798) (lf 3514795)) (node (lf 12081004712) (lf 129206509478091) (lf 1080994218401956012) (lf 100065222246416)) (node (lf 11879686315) (lf 1728595) (lf 16712016089) (lf 2064508))) (node (node (lf 96216999387271) (lf 101717107957927) (lf 1558297153620230170) (lf 3359035)) (node (lf 31337759301641) (lf 178126521466952) (lf 66528037642281) (lf 3441003)) (node (lf 1035923583082487942) (lf 14832771277) (lf 132506789224625) (lf 123155503644696)) (node (lf 11142112669538808283150) (lf 7852499029) (lf 139104597410012) (lf 131956428636256)))) (node (node (node (lf 4765048839) (lf 1080961229026328720) (lf 118211661586583) (lf 3227907)) (node (lf 14027202705) (lf 101717107875993) (lf 6510338135) (lf 3342667)) (node (lf 12550627475) (lf 1035945575865450695) (lf 1630361895557480490) (lf 3539315)) (node (lf 58827026571307) (lf 1712209) (lf 13724936103172250435636) (lf 131953073193006))) (node (node (lf 5033287691) (lf 102266662445202) (lf 66526963769417) (lf 3522845)) (node (lf 15944596496403) (lf 102816351084699) (lf 15101272273) (lf 3178841)) (node (lf 1286297) (lf 15638077641) (lf 13429788193594314408012) (lf 3416479)) (node (lf 129205167022219) (lf 123709085573321) (lf 66528306077785) (lf 126456320278586))) (node (node (lf 918820095555379338) (lf 16443220149) (lf 136904298930377) (lf 3522863)) (node (lf 10268893319) (lf 103916399599773) (lf 15638257891) (lf 3342691)) (node (lf 56628540153895) (lf 128656686538890) (lf 70926084186217) (lf 117657408552976)) (node (lf 11879686285) (lf 5704933395) (lf 1121530463204868280) (lf 128656685744206))) (node (node (lf 113811198713999) (lf 100617327796375) (lf 8389402717) (lf 3522875)) (node (lf 12416393367) (lf 14228750536) (lf 132506789404873) (lf 3178861)) (node (lf 3825541159) (lf 1695823) (lf 132506722107568) (lf 136349643374616)) (node (lf 96218744414351) (lf 16443416787) (lf 1139544861982818492) (lf 131956831289446))))) (node (node (node (node (node (lf 141838208024582) (lf 138554169589866) (lf 141838208024582) (lf 141838208024582)) (lf 1450033) (lf 9003002018649834406036) (lf 210015311609918)) (node (lf 13892706439) (lf 1515577) (lf 6241755165) (lf 3547567)) (node (lf 32437539397643) (lf 47834057990151) (lf 136904835670185) (lf 3375473)) (node (lf 11879653543) (lf 12322848423038629232654) (lf 203417436569682) (lf 113260167282716))) (node (node (lf 11208417415) (lf 3959857203) (lf 66526426882133) (lf 3449251)) (node (lf 3422773267) (lf 833265998702641304) (lf 1843297) (lf 3457359)) (node (lf 51131384569869) (lf 5436416071) (lf 129758144512170) (lf 3342709)) (node (lf 58827831861259) (lf 44535523123217) (lf 138555110105268) (lf 117659958689846))) (node (node (lf 13624254603) (lf 4094107701) (lf 123709622509781) (lf 3309861)) (node (lf 1237015) (lf 102816283967642) (lf 15705358563) (lf 3490139)) (node (lf 1843345) (lf 5302231115) (lf 132507057873101) (lf 3441023)) (node (lf 1053944579064422538) (lf 132506252353741) (lf 13872528070710125199448) (lf 1687630))) (node (node (lf 43433863536651) (lf 34638307680295) (lf 6241804315) (lf 3359031)) (node (lf 14429642899) (lf 851282596235411612) (lf 15503777959) (lf 3506535)) (node (lf 100617059377319) (lf 6241787981) (lf 13577380161132188991536) (lf 136349106503696)) (node (lf 26941189316623) (lf 118211795902611) (lf 14020102025498824900668) (lf 126458199326806)))) (node (node (node (lf 9799024774) (lf 97318524526737) (lf 12617996333166656897046) (lf 8658034801)) (node (lf 1187857) (lf 66524279136297) (lf 139103322218701) (lf 3260741)) (node (lf 3959644171) (lf 118211393167559) (lf 1925227) (lf 3506545)) (node (lf 11879653513) (lf 113813078204559) (lf 2007157) (lf 131951865233436))) (node (node (lf 13745036271623) (lf 3959840787) (lf 53332287348761) (lf 3383707)) (node (lf 10403111059) (lf 32439015923739) (lf 106390194929471084095537232) (lf 3375445)) (node (lf 14832345243) (lf 7047094345) (lf 1941613) (lf 3424633)) (node (lf 96218878664843) (lf 53331750395921) (lf 2040023) (lf 131953610063926))) (node (node (lf 11476885643) (lf 12416622771) (lf 136904298930391) (lf 3309867)) (node (lf 47830433718279) (lf 68723570860077) (lf 57731273482311) (lf 3408225)) (node (lf 1417385) (lf 58829174300683) (lf 139104396091597) (lf 83572547584016)) (node (lf 7315267629) (lf 132506252353681) (lf 16712114409) (lf 1917034))) (node (node (lf 96216999387275) (lf 11437260579666835947542) (lf 1558297154291384346) (lf 3506487)) (node (lf 14429905047) (lf 4228309039) (lf 66527500755017) (lf 3342697)) (node (lf 127005875364007) (lf 14027432139) (lf 132507057856721) (lf 1245208)) (node (lf 11142049619144025096206) (lf 1744981) (lf 139104664527037) (lf 138552827412566)))) (node (node (node (lf 4764852231) (lf 132503030833297) (lf 14564384967) (lf 3187075)) (node (lf 10035389090457605750796) (lf 11511308765289616048152) (lf 1008927826794610844) (lf 3211591)) (node (lf 12550643867) (lf 118211393151111) (lf 1630362445917470794) (lf 3424627)) (node (lf 8560118009301034123400) (lf 114363102478478) (lf 8389566549) (lf 113261375242286))) (node (node (lf 1138699) (lf 102816485367955) (lf 66526963769429) (lf 3293463)) (node (lf 14161240211) (lf 11584834533905444192282) (lf 12987084341976450662480) (lf 3473751)) (node (lf 1269903) (lf 14564270279) (lf 68726792478765) (lf 3219847)) (node (lf 102816082649227) (lf 101553901350691461298487368) (lf 1761463) (lf 113262180548666))) (node (node (lf 24740957921293) (lf 12416622741) (lf 136904298930389) (lf 3440943)) (node (lf 10256777027746147745798) (lf 11658900734477227950124) (lf 1612345848116297766) (lf 3539297)) (node (lf 1368103) (lf 129206509461643) (lf 1135037413930401964) (lf 102264245534736)) (node (lf 12684992683) (lf 5839167571) (lf 16711884985) (lf 117661569302606))) (node (node (lf 113809185431687) (lf 12416639155) (lf 1810525) (lf 3391803)) (node (lf 48929945346057) (lf 1679561) (lf 13282160193960348811304) (lf 3457387)) (node (lf 1035927981128999046) (lf 15906513101) (lf 132506990739664) (lf 126454038577176)) (node (lf 97318524510375) (lf 102762974726248130400632852) (lf 139104597409980) (lf 136354475212896)))) (node (node (node (lf 13355786375) (lf 1080961229026295952) (lf 14430036119) (lf 3293443)) (node (lf 1204243) (lf 136901614297257) (lf 6510338127) (lf 3457357)) (node (lf 12550627467) (lf 963883583378350214) (lf 130307900334283) (lf 3178869)) (node (lf 58827831877675) (lf 62127843434573) (lf 139104933028053) (lf 138550143057966))) (node (node (lf 2885902347) (lf 1482805) (lf 53332287234073) (lf 3178789)) (node (lf 46731190542357) (lf 846779546229620890) (lf 123709823844560) (lf 3359067)) (node (lf 1286289) (lf 15638143177) (lf 13429734148749316948012) (lf 3441021)) (node (lf 837765199746654346) (lf 132505178595529) (lf 66528306077753) (lf 128655343566906))) (node (node (lf 1171471) (lf 1499191) (lf 123709622395033) (lf 3211569)) (node (lf 12282175639) (lf 139100906021037) (lf 15638257831) (lf 3359079)) (node (lf 30239724199943) (lf 1679437) (lf 62129722695761) (lf 123154966773776)) (node (lf 15906250925) (lf 712787) (lf 2072701) (lf 131955220676686))) (node (node (lf 11745222795) (lf 12282388647) (lf 6510321693) (lf 3178813)) (node (lf 12416393353) (lf 1630279) (lf 132506789404841) (lf 3244397)) (node (lf 7046766631) (lf 44535523139655) (lf 1085497268139327664) (lf 138548666662936)) (node (lf 96768768688294) (lf 14832836821) (lf 1139544861982818492) (lf 136354877866086))))) (node (node (node (node (node (lf 1138823) (lf 136355548954736) (lf 1138823) (lf 1138823)) (lf 26941189365777) (lf 1761367) (lf 8658067577)) (node (lf 113811198697607) (lf 31339772813337) (lf 8389369885) (lf 3178821)) (node (lf 1946378251) (lf 56630151012359) (lf 1080992019110232232) (lf 3441009)) (node (lf 12416524455) (lf 114912858300615) (lf 203417436569650) (lf 117658213859356))) (node (node (lf 13355901063) (lf 3557187603) (lf 48934106603545) (lf 3482023)) (node (lf 5570256915) (lf 1116994424628740264) (lf 53332555800657) (lf 3490127)) (node (lf 10478164980977407000588) (lf 7047028807) (lf 1062978719843958954) (lf 3252619)) (node (lf 10994520702001000833034) (lf 62128917192783) (lf 136355885252788) (lf 123157516910646))) (node (node (lf 10403045515) (lf 3825639445) (lf 136903762043093) (lf 3326245)) (node (lf 30238247673875) (lf 1548349) (lf 1884387) (lf 3539291)) (node (lf 15100780697) (lf 58829174317131) (lf 132507057873069) (lf 3473791)) (node (lf 3288703019) (lf 132505178579089) (lf 13872528070710125199416) (lf 1753174))) (node (node (lf 43433863536647) (lf 30239992635415) (lf 6241738779) (lf 3408183)) (node (lf 118209782145171) (lf 1135011022027194524) (lf 1044962122311188646) (lf 3211625)) (node (lf 96218610196615) (lf 7315529805) (lf 13577312604388730732592) (lf 138548129792016)) (node (lf 25841409253391) (lf 14363033811) (lf 14020102025498824769596) (lf 128657222615126)))) (node (node (node (lf 1105927) (lf 132503030849709) (lf 12617996333166656798742) (lf 8658034785)) (node (lf 44531361898509) (lf 66524279136281) (lf 139103322218653) (lf 3293509)) (node (lf 10404224881745549475850) (lf 127007486189767) (lf 59930565173323) (lf 3539313)) (node (lf 15637815465) (lf 114363102478534) (lf 8389599349) (lf 136349911810076))) (node (node (lf 22541666230281) (lf 11289668611578937106450) (lf 66526426882121) (lf 3211535)) (node (lf 12013723795) (lf 11584834534455804051498) (lf 12986944728738600517712) (lf 3359063)) (node (lf 14832607389) (lf 7047159881) (lf 68727060930667) (lf 3449251)) (node (lf 129204361732267) (lf 62127843418129) (lf 2039991) (lf 136351656640566))) (node (node (lf 13624369291) (lf 12685058227) (lf 136903762043081) (lf 3375405)) (node (lf 47832447000599) (lf 68723570860061) (lf 57731273482279) (lf 3440993)) (node (lf 1482921) (lf 7181262859) (lf 139104396091565) (lf 85771570872336)) (node (lf 7315365933) (lf 8265082710607389065360) (lf 16712114393) (lf 1966192))) (node (node (lf 113809185431691) (lf 11437260579666835849238) (lf 1558297154291318810) (lf 3522871)) (node (lf 7896026202252887867526) (lf 1432179320012849198) (lf 66527500754985) (lf 3359083)) (node (lf 127005338427527) (lf 14832738507) (lf 132507057856689) (lf 113259898847256)) (node (lf 11142112670088899674126) (lf 6241820755) (lf 139104664395965) (lf 126458870415456)))) (node (node (node (lf 2617434119) (lf 132503030800529) (lf 14564384919) (lf 3195139)) (node (lf 11879456911) (lf 101717107974297) (lf 1135028616360984732) (lf 3375433)) (node (lf 102814874558611) (lf 127007486173319) (lf 1630362445917470762) (lf 3473779)) (node (lf 1400875) (lf 114363102445710) (lf 8389566517) (lf 123156980039726))) (node (node (lf 1812062219) (lf 102816619585683) (lf 53332287332377) (lf 3522841)) (node (lf 14161436819) (lf 103916399648923) (lf 15101305049) (lf 3490135)) (node (lf 1237135) (lf 15638012103) (lf 68727060930637) (lf 3375485)) (node (lf 129205167055019) (lf 123709085573325) (lf 136354878636214) (lf 117660227125306))) (node (node (lf 42333143965709) (lf 16443187381) (lf 123709622493337) (lf 3457327)) (node (lf 10268893331) (lf 103916399665309) (lf 1612345848116068390) (lf 3162467)) (node (lf 30239724216359) (lf 113263389532298) (lf 1135039063399170220) (lf 1179664)) (node (lf 15906218155) (lf 5839167571) (lf 136905641238745) (lf 123159127523406))) (node (node (lf 11745239183) (lf 101717107859607) (lf 6510321749) (lf 3440955)) (node (lf 10330573028832560988180) (lf 1745097) (lf 13282196226605859799080) (lf 3506539)) (node (lf 1035927981531652230) (lf 15906611405) (lf 132506990739632) (lf 128653061865496)) (node (lf 97318524510351) (lf 14564368595) (lf 139104597278908) (lf 138553498501216)))) (node (node (node (lf 10134610055) (lf 1080961228892078224) (lf 972895731106496662) (lf 3326211)) (node (lf 1812127763) (lf 136901614297241) (lf 778327) (lf 3359055)) (node (lf 837755303000948874) (lf 1035941177416278150) (lf 130307900137643) (lf 3228021)) (node (lf 32438747488267) (lf 44535523155985) (lf 139104933028021) (lf 102266795671606))) (node (node (lf 5033385995) (lf 3825639475) (lf 66526963769369) (lf 3195173)) (node (lf 99516339626131) (lf 103366643826858) (lf 1859683) (lf 3391835)) (node (lf 1843357) (lf 14564270217) (lf 13429788191944845393964) (lf 3359103)) (node (lf 1053944579064430763) (lf 132506252353743) (lf 66528305946681) (lf 131953878499386))) (node (node (lf 43431850270731) (lf 34638441930803) (lf 136904298930329) (lf 3162419)) (node (lf 14429659287) (lf 139100906021021) (lf 15504007367) (lf 3408231)) (node (lf 56628540203047) (lf 5436448843) (lf 62129722695729) (lf 126453501706256)) (node (lf 15906349229) (lf 5839151123) (lf 68727329366077) (lf 136353267253326))) (node (node (lf 13892706443) (lf 12282388631) (lf 8389369941) (lf 3162431)) (node (lf 1269787) (lf 47834058006599) (lf 136905372803273) (lf 3309933)) (node (lf 3825606697) (lf 12322848423588720623686) (lf 7852548179) (lf 95667980976156)) (node (lf 96768768688270) (lf 16443449557) (lf 1056863) (lf 138553901154406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20363ab82090f25 0xe52407c33905f5 0x15aa408c3990666 0x1d0436e4813901a) (w 0x205e3978654902b 0x20663f784eb0fe9 0x201c3f9843f0ef1 0x2076397872c9037)) (q (w 0x207e396872f0e0d 0x114417d48218ad6 0x208e3a0865088a3 0x1cb4412c72f0d9d) (w 0x1724414c4b5104f 0x20b627585c49057 0x20be316873f0c09 0x1b2c418c7410e7d))) (q (q (w 0x20d625a88338c0a 0x1d7a41bc7410ce5 0x1b8a41cc7fb0766 0x20f626c883b8c4e) (w 0x1814418c8310e51 0x21063a08704907f 0x1c9c37e473f8e7e 0x14fe179853f0d16)) (q (w 0x7aa421c1b70405 0x2084416484582be 0x211e3a486049043 0x1e4a424c3b30969) (w 0x224100484b85d6 0x204e2758812909b 0x1e1a427c1a103dd 0x10fc3b8847d0276)))) (q (q (q (w 0x214625a84b30856 0x4e232fc7330cbd 0xdd42bb485381da 0x207c2b248558af6) (w 0x75c2fa48578b96 0x51c3e4485983aa 0x21762a1857490b7 0x148a42fc4f90aed)) (q (w 0xb7c3d948618a86 0x1f400648638fa6 0x1b4c36848658f3a 0x1a9638586a490cf) (w 0x1964353c6d30d4d 0x21a631286688cb3 0x1b2c435c7410d79 0x21be314867890db))) (q (q (w 0x1b1233ac73b0ce9 0x21ac39b486f90de 0xbcc310869090e3 0xc4c1c748738c8e) (w 0x1d163a2860490eb 0x21de246848b05f5 0x195a224c44908a1 0x10741cc44518c4e)) (q (w 0x21ee1db82fa90f3 0x18a4336487d8f8a 0x21fe39786b28c53 0x1ca4357c7410d5d) (w 0x195c38587469103 0x220e0f886578c0a 0x1a8a32dc62b0cb5 0xe0c207888590fe))))) (q (q (q (q (w 0x222635786ca910f 0x18fa445c73b0e71 0x19c60a586710e6a 0xbca446c08903fd) (w 0x1884323488f8d0e 0x1c4c2c446218296 0x1fc00646478c46 0x224e0db81fc9123)) (q (w 0x47444ac07d0271 0x224644887c4912f 0x22444cc2ed0f25 0x3244dc7c50f42) (w 0x227e08e889d8236 0x4e2450c1b70a51 0x8a415848a38112 0x229e24d84b2914b))) (q (q (w 0x1b2c454c7410d3d 0x1afa456c3831157 0x22c635888af8e76 0x181c3e848b388da) (w 0x21dc1868396916b 0x22e630687d0916f 0x22ee3e4860f0fa1 0x135c45ec83b0d69)) (q (w 0x19a2460c40f117f 0x1cbc3514817902e 0x23160b682029187 0x1f1a463c4eb09ad) (w 0x221c3e248c9893e 0x13043f848878f8e 0x23360da81fe9197 0xcec28448cf8102)))) (q (q (q (w 0x8ea468c5790aee 0x1b4c3a448d384a2 0xce419e857a8e93 0x1c26313870891ab) (w 0x235e3c484870fed 0x23660ea81df0a51 0x172246dc3750aad 0xc5c1cb48dd8b1e)) (q (w 0x18b439488dc91bf 0x2386397871491bb 0xdb41ac48e38cee 0x210437748e58732) (w 0x1c463a087108ddf 0xa9a3a0c52d0aed 0x179a473c14d02a2 0x188c39c88e98b1e))) (q (q (w 0x23b6004811e91d7 0xaa477c18b0431 0x1cec33348f1862a 0x23d639485ca91e7) (w 0x1cb42f386250e79 0x3ac072800c91ef 0x93412982c091f3 0x23f6445872a91f7)) (q (w 0x6840f9881704d5 0x70240bc6030452 0x23fe16082c503aa 0x240603f8085113e) (w 0x18f4481c7330c25 0x1722482c14b000a 0x1cec38949078b22 0x240611b89009213)))))) (q (q (q (q (q (w 0x1c4e389873b0dbd 0x242e3fe85b10fd5 0x242c2d585ad0fc9 0x243624c87c89217) (w 0x243e30a86130009 0x1b7a488c3330641 0x9c1cb49138cea 0x245e2c78588922b)) (q (w 0x24461cc89110729 0x80c10081d30385 0x246e114826c9233 0x9ba48ec24f0471) (w 0xef417d491f82be 0x180c11482b49243 0x24960af81f29247 0x4e2315c62b0cf5))) (q (q (w 0x57c26c467b818a 0x20de41b8736924f 0x13c29549298562 0x24a42f3492b809a) (w 0x12c2954929859e 0x8242b5492d8092 0x150c292492f8766 0x1a7e420869e9263)) (q (w 0x80a420c58d0be5 0x9ac15a8155032e 0x24ce30186650ce6 0x7fa49ac0290401) (w 0x6344784937836e 0xb640a94939830a 0x163416385f69277 0xcfc0c68032927b)))) (q (q (q (w 0x17ca0c6c4150056 0x16bc3fa493f8a86 0x16ac26349418f4e 0x25162d984c69287) (w 0x169a492c6031249 0x1c2c37a494787fe 0x17e412d85f29293 0x75c0ee81fe9297)) (q (w 0x7540ec81fe929b 0x25460c281fe929f 0x940ba495382ea 0x25560ff8203030a) (w 0x255e48c804d0405 0x17e42f9825b0b4d 0x244e489892292b3 0x199c378c73b0de1))) (q (q (w 0x257626084d892b7 0x154a4afc3bd072d 0x1cbc37949618ae2 0x1c562c285150e2a) (w 0x15d24b1c62b055d 0x554273496589f6 0x25a620185f892cf 0x12f234cc7330d31)) (q (w 0x214006496b877e 0x25be102820092db 0x13a44b8c57b0f9d 0x20342b249738412) (w 0x18b431289330e0e 0x14b42e387290e5a 0x17fc2fb85f90b1a 0x24cc25c88b69267))))) (q (q (q (q (w 0x1f443e587d309d6 0x16b42d882c7059e 0x4243e287c70562 0x243430184a1093e) (w 0x24ce2d687c6916f 0x9c414780cf0fa2 0x1f3a4bac60304d6 0xa3c3e849778aea)) (q (w 0x14b42fc87d292f3 0x25f625087c492f7 0x25fe02780b50019 0x15a24c0c5b51191) (w 0x1cbc37049838a5e 0x1f141dd887c8e5f 0x2616167878290fb 0xdec072889110f1))) (q (q (w 0x1ecc0cb891290f3 0x3fc44f81ff09ae 0x1f4409c818509d6 0xe2c3e5817702ea) (w 0x107c27285ad05fa 0x26043d088c902aa 0x261e02689509227 0xefc3e788791225)) (q (w 0xdec43e88c9088a 0x94014841e90f3 0x232443e844510f2 0xff417d487986f6) (w 0x21e643c890c9227 0x5dc4c4c0890729 0x232443c88751302 0x8401483909317)))) (q (q (q (w 0xe464be88791316 0x21d44c4808502ed 0x12843e2887d072a 0x224243cc9811192) (w 0x4e2448c7c5010a 0x340bb8175130e 0xe6401483130836 0xf9425087c51122)) (q (w 0xe444c088c910f2 0x21a44ba4391921a 0x1db449182290cee 0x1ecc24c87c90286) (w 0x23e409c80ff113e 0x5540ff819700a2 0xe444c087a11192 0xc4c0bb8175030a))) (q (q (w 0x106e01489811192 0x25f233bc95302ed 0xe344be441b8836 0x232220dc3910836) (w 0x2244be48798b62 0x5de4c0887902ee 0x21f41f28445083d 0x12643e287c9072e)) (q (w 0x106c46488f90942 0x19da43cc00d02ee 0x54410f46778b62 0x260433b88c89247) (w 0xe4443c805102ee 0x13542c085c682ef 0x199436e872d12ea 0x1c14383862d0c4a))))))) (q (q (q (q (q (q (w 0x1f2c0aa85ff0b03 0x16b43e8828f0b62 0x19de4c087a11192 0x204c2b58205126d) (w 0x4fc3b6811f0cee 0xd6427581390286 0x16b42d887d10f96 0x17fc1df83c10f9e)) (q (w 0x8400480071192 0xdb41cd8177004a 0x15921c8c90d0722 0x14460f584d50a22) (w 0x8420d8391072d 0xe5a0bbc97d02ee 0x24a21c8c41f0976 0x21dc11487d30b1e))) (q (q (w 0x227c25e87b308ea 0xc5420a8387061a 0x3fc09f87830722 0x17fc25087c50272) (w 0x16d43d0890d0c06 0x16021c8c5ad0fa2 0x8043c9881302be 0x23c414780331272)) (q (w 0x4e40a1897f0eda 0xefc1e087cf09d6 0x1f141cb839b0776 0x1e8448681770bfe) (w 0x1f2c2d687d10b6a 0x12841c884190b62 0x15e40c785088723 0xe4446444198aea)))) (q (q (q (w 0x106e02783588723 0x1606222844b05f5 0x1f4a33bc45b05f5 0x25d42f9866511ba) (w 0x23fc11a8221128e 0xa3c0af88170f66 0x16d42d887a10f96 0x10843e687930bfe)) (q (w 0x50c226876d0fa2 0xdc41a984bd026a 0xe24025805d06de 0xdec448849f0f8e) (w 0x14ea396c3910112 0x74404a84eb06ce 0xc2402a820709ae 0x18f437d86950296))) (q (q (w 0x184c30b86150c32 0x41c11180cb000a 0x1b84238897504de 0x18c432786bf0cd2) (w 0x195431686230c4a 0x24940bc86510ca6 0xb1c16c819702a6 0x180c16082c505ba)) (q (w 0x17742d887cb02be 0x1f442da87a1051e 0x32e24f87c70b5a 0x11c44ba88f30d7d) (w 0x32c3d981090452 0x1e0c24b876d0646 0x2dc09f814305f6 0x11d41fc83d312fe))))) (q (q (q (q (w 0x57c2c084bd083e 0x16d42d887a10f96 0x27439683590a1a 0x21444887930eae) (w 0x127c3e3808900f2 0xdec025805d0686 0x32e1c88389071a 0x1f420bcc581083d)) (q (w 0x32c48641d18b56 0xc2629689768197 0x88411482c50f65 0x32e065897c871b) (w 0x1f321c8c1a10f65 0x21f41c744718a52 0x1f241cc889107ca 0x32c24f87c70932))) (q (q (w 0xe3a1f2c4a10f8a 0x1f241f28179076e 0x127c24c87c50f8e 0xc220bcc0cb0942) (w 0x171c2f184e909d6 0xc262ff87290e6e 0x7c426b820512e5 0xf9630186510dba)) (q (w 0x1db4316828f0611 0x57c2c7814307ca 0x1f2c3d087d10fa6 0xc4c2da85ad10ee) (w 0xc2623a82fd061a 0x17221f2c2c10f65 0xc24464453b8866 0x262403c87930eae)))) (q (q (q (w 0x12843e2839500ba 0x2322065c1790196 0x5e406584bd082a 0x204c4b7856a8197) (w 0x22dc339862d0e0a 0x1e0c3b68229051e 0x4fc0a184eb0f66 0x1f2c3d087d1113e)) (q (w 0x16d42d681390f9e 0xf041df8313062a 0x127c3e287c70716 0x5e40bb85ff0942) (w 0x86a065c0cb0736 0x24320bbc21d029a 0x13043e640cb8196 0x1b8c28841798f96))) (q (q (w 0x189431387050caa 0x1994334866b0c5a 0x17fc14784eb04de 0xfa210dc15f0c06) (w 0x82410d421d87f2 0xc260dc82028437 0x65c295835511f1 0x1c14316865103d6)) (q (w 0x1d5c3e782091026 0x180c2ff83c1077e 0x1f44263890d0196 0x1f2c0af81e30b5a) (w 0xe6c2da87a10b62 0xe2c09b83968717 0x32c20e84a10f8a 0x1d5c10d87ce8717)))))) (q (q (q (q (q (w 0x1db41cb83c1077e 0x31447c80df00fe 0x1e84065841d121a 0x1f2c2d687d10b6a) (w 0x25f41c587cd0b62 0x1441cc897c8437 0x107447c807d12aa 0x1e4c2d885b50196)) (q (w 0x252428c40cb8436 0x32e06588c88437 0xe621c5c3bb10f5 0xefc1c743e98112) (w 0x18b439b85e887f3 0x144818686882b 0xc4016851185e6 0x3dc07c80bd0176))) (q (q (w 0x2ee1e482fa805b 0x17ca05ec8730295 0x182c3e940f787fe 0x17fe369870c81f3) (w 0x1722271c4e3098d 0x163c309c6051062 0x186641984b08c2b 0x11ac311c8af0e85)) (q (w 0x182c23d86258c0a 0x16c426346278932 0xd141a585108c5b 0x19461bb85548c9f) (w 0x199628d82ad0b15 0x105623584150d79 0x12d2334c4f90af5 0x1442339c40f1112)))) (q (q (q (w 0xbea1eac3df07aa 0x15ea1efc45d08ae 0x115433b445d89d2 0x2ee1e280ba8cef) (w 0x15ec2ba81dd0ca1 0x1bd438586c28ca3 0xd24343c51b08d6 0x10fc41485ca8d2b)) (q (w 0x254410146bd89d6 0x13c02383948d7f 0x11b443684b08dbb 0x161436987188dc7) (w 0x1a0c34d46f58d8a 0x1a6e00283510c3e 0x1cb61a985490a45 0x1ada2ffc5ff0da1))) (q (q (w 0x1b4613686298c52 0x1ace35988250961 0x186240bc3a70ac5 0xe8425a482588fa) (w 0x18143a486b69053 0x20c63a186048e93 0x1d0a439c47b0c31 0x1ce630287390e76)) (q (w 0x1a44179473b8bc6 0x1d0e39b85e48d23 0x1d2a35bc6d30d6d 0x181415a88798c56) (w 0x19be342866e90f7 0x2226302826d0e96 0xe3a45bc0cf051e 0xac2464c3950046))))) (q (q (q (q (w 0x9c1cc48dd859e 0xefc46448f38272 0xe3c46483209207 0x24a622684bc924b) (w 0x12ca41fc83f1059 0xdd425e493990da 0x1cfc302495186ee 0x254e27584d28e7f)) (q (w 0xbca4aac3430a55 0xd4c492468b8d16 0x25ce17d838b12df 0x14fa347c68f05e5) (w 0x209c2e2453f839a 0x13640be84f692eb 0x22ac259417d89a6 0x22b425a49778702))) (q (q (w 0x1b1636986c4915b 0xd5a369c8790c09 0x21e6292852300a2 0x1b82369c6d30561) (w 0x188c23646e19186 0x98c26a46238c0a 0x98e37287310b96 0x12d2398c30306fd)) (q (w 0x13e42ba48c38736 0x25fe0aa84d492fb 0x20b24b6c07f12d9 0x1f4184482d8c1a) (w 0x212630888488613 0x632428c49910a1 0x126c339418d882e 0x19ce24c8872882f)))) (q (q (q (w 0x1af2371c4990dc5 0x32c44346bd8c1e 0x187630e800490e7 0x1230fc61f0009) (w 0x186c00246178c2e 0x186e31e814a800b 0x52a31ec63f0295 0x190c0a5463f8c82)) (q (w 0x52e322814a8c83 0xbba321c68105dd 0x1a2417942ef8cfe 0xbce34682f28c8b) (w 0xdaa198c6970661 0x1ab41fa436b8d3a 0x19fe3a5860487eb 0xdaa302c7470c09))) (q (q (w 0x1a14319436b8e16 0x18de34286368c67 0x1b5a31dc6850c75 0x1ccc34946818e66) (w 0x192639986488d0b 0x192a177c73305dd 0x1cd430b464b8e6a 0x18f639a863c8c2f)) (q (w 0x1c7a322c7350c89 0x1c9c00246898e4e 0x18fe393863e800b 0x1ba2345c7270d15) (w 0x1c0c320468d8e06 0xbce38182f28c83 0x187231ac6c90c69 0x1b24347461d8d92)))))))) (q (q (q (q (q (q (q (w 0x198e34186628d1f 0x258230fc6830c3d 0x183c428468386ea 0x1a5e30688128d27) (w 0x2402339c60b0ce5 0x22f4269469d8112 0x10bc212868e8d5b 0x1b5e081864e8d93)) (q (w 0x1cc2374c0290019 0x22bc35047038692 0x534284857a8e17 0x237238fc55503ba) (w 0xddc2bc47278212 0x1cce19580bc8e63 0x1cd627684ef0179 0x10323a3c73f0ad1))) (q (q (w 0x118a3a5c5c91102 0x20742e548138286 0x221e442838490a3 0x11ca46ec54d0831) (w 0x12c1ac49019162 0x15524b0c397071e 0x26062ba857b03ba 0x261e2fb81df0aa5)) (q (w 0x7024c5c1150581 0x1bc428a498d8092 0x1d1e2978746931f 0x26462c288e10d45) (w 0x264e03083070705 0x11aa4cac3e30c9d 0x21c423649978e16 0x11b4458840c9333)))) (q (q (q (w 0x1c64362846c9337 0x1d2e067874a933b 0x8e24c7c98f0d41 0x267e16182bf0236) (w 0x134c23586c50dc9 0x179a4d0c3490606 0x266616781091332 0x11ac2c2850f0bc5)) (q (w 0xc841cb450f9116 0xd644d1c04b000e 0x11b24d3c925134b 0x26a62f387270b06) (w 0x26ae07480e30019 0x148a4d6c7090d2d 0xb7c2fb49af8a5a 0x26ce067840c9363))) (q (q (w 0x1d2a4dac0210019 0x23dc2e4474b851e 0x26de34786ea91ef 0x16124dcc61f0dd9) (w 0x221420549bb9212 0x26fe2a18878937b 0x73c29e868f0dfd 0x14544a486b48dff)) (q (w 0xd2418184c10816 0x121c4cc49c187ba 0x14e429b80bc9333 0x261e4c385f29387) (w 0x4244d449c58b3a 0x96c2fc49a9890e 0x272647086c0938f 0x15d237ac6f508d5))))) (q (q (q (q (w 0xd2431249cb89d2 0x27361b785228c4b 0x13d24e7c3050a21 0x124c17d44f58306) (w 0x27462fc84918922 0x3da380c6210e01 0x274e4ac80f787fa 0x14f24eac52f0bc5)) (q (w 0x130c2c3453d8dfa 0xcdc199857493af 0x15e419d857693b3 0x103c008838493b7) (w 0xd841bf49dd860a 0x4430f49df86ca 0x27861c1837f0076 0x13d62e284f50b91))) (q (q (w 0x14fa4f1c261045d 0x13ac2b1856b06d2 0xda41b085148a7f 0xda631086ec86c3) (w 0x1712376c58f13a9 0xb740e049d59102 0x272c26949e5858a 0x279e1cd85749397)) (q (w 0xb144f4c91d0585 0xce419e885c93d7 0x27be08c82c293db 0xc0c20549f18376) (w 0x21e427d84c693e7 0x54a4fac54310ba 0x20cc25949f785ba 0x27ee2a685f293f3)))) (q (q (q (w 0xbea4fec5450a45 0xbea227c44f088e 0x203a22cc46108b2 0x15d2230c3fd06e6) (w 0xb742fc480f8a8a 0xb642fb49ff8a96 0x19240d34a018b3e 0x23842c24a038c36)) (q (w 0xe9c2594a058e8a 0x96e12d85a8940f 0x2172504c1d30431 0xe6c25e4a0b8176) (w 0x26561ec8994941b 0x283e258886d08dd 0x27ca508c39b0af5 0x2ec40749f387ba))) (q (q (w 0x1d263a489f2901f 0x17d2509c4810a21 0xb3c4d44a158a9e 0xe3c19a89249353) (w 0x286626084d2942f 0x1a641a84a1b85fa 0x131c2914351911e 0x162c121859a8d33)) (q (w 0x10b44d94a1d8b0a 0x27164e282fa9367 0x161a50fc3b30965 0xc2a510c5970446) (w 0xc2e206840b0032 0x288e17d854912b1 0x27f2512c0490729 0x209c25849fd86a6)))))) (q (q (q (q (q (w 0x13bc0ad84d4904f 0x244e1b7891289df 0xe52513c337071d 0xdc42ba4a2986aa) (w 0x24861dc89209457 0xbea4b7c2f512dd 0x28b62a189ed01ee 0x1c7a517c18b0af5)) (q (w 0x28ac4c0471f86e2 0x1c7e38f84189463 0x146a519c42b0969 0x44405c4a35834a) (w 0x25d64ba84b4946f 0xe5a51cc6b70e31 0x15344ac4a3b80f2 0xdd417d4a3d85f2))) (q (q (w 0x290617c8552947f 0xecc42485ff0ad5 0x290e18883968bff 0x102a522c3dd0819) (w 0x13ac2b54a4787ba 0x163c1ee874a9493 0x11ac45884109497 0xaca527c3dd149b)) (q (w 0x21dc511486f90de 0xcd44f689609447 0x198c34849ed85ea 0x29461218663845e) (w 0x1c0a529c5cf0be5 0x17ca52ac349132e 0x1a9c37b4a578ada 0x296e31582b294b3)))) (q (q (q (w 0x297617d83770ae9 0x19da52fc1450431 0x18743914a61876e 0x298e2eb85748e47) (w 0x1b32532c54d0be6 0x2082475c4b111d6 0x97c117482189d6 0x130c2c2858707b6)) (q (w 0x188430d86db0cbe 0x163c47b425f9386 0x13c412f465f8c02 0xb4c16882cf09e6) (w 0x178c2e485c5105a 0x18042c785e70dda 0x1b3444586cb0e22 0x172a12fc6cf103a))) (q (q (w 0xb4630084f30526 0x14a2169c10908d9 0x5540f644f18372 0x1b6e0db82c483db) (w 0x1862376c1bb0589 0x93c16248f7887e 0x11f437149c38586 0x29a610981fe94cf)) (q (w 0x7fa535c1b70585 0x29b60db88a10ae2 0x7fa537c5730401 0x13745374a71841e) (w 0x29be040839889bb 0x29ce35f81750405 0x22ca53ac24f0bed 0x19da459ca4707ba))))) (q (q (q (q (w 0x802407c455101e 0x2241cb4a778426 0x11aa472c8e514f3 0x11f4436c4b110da) (w 0xc0c44389f294f7 0xf7448089f2910f 0x11cc458840a9203 0x14941b883569163)) (q (w 0x13ac4284a7d8a56 0x1adc52248518de6 0x13940ba4a7f908e 0x7640ee85f89503) (w 0x2a160c481749507 0x2a1e16180b3057d 0x2912544c1d90af1 0x12be25786cb0d5e))) (q (q (w 0xe5a4e5c83b1395 0x1352545c31500ea 0x162546c6f30e5e 0x1c4c2c24a8f83b6) (w 0x2a4612882388e27 0x2a4e0a6820f11a1 0x2a3254ac65b03dd 0x93c1734a8d82aa)) (q (w 0x2a66057800c952f 0x27aa54dc5350bc9 0x1445394a9d836a 0xc4e1cb83950626) (w 0x7c254fc22904d5 0xbf426c4aa182be 0x5840ac89049547 0x2a96114858882b3)))) (q (q (q (w 0x7aa293c4c70a4d 0x17bc12d4aa78cb6 0x2aa60ef855684b7 0xb02555c58f0bc5) (w 0x2c07749e593ca 0x23f42f24aad800e 0x2abe057891c91fb 0x257a558c15f0fdd)) (q (w 0xcdc1cb495f8622 0xc824c0c3bd1302 0xe6c22e4ab3877a 0x237e04288de88bb) (w 0xed255ac197150d 0x17e21dac6450d56 0x130428b45518aa2 0x8e415f46458342))) (q (q (w 0x2ade19b83208d57 0x241255cc3350641 0x15d2029c05300aa 0xdc4295405589fe) (w 0xc0c1c14abb8a4a 0xc6e18d802a957b 0x1e8255fc3ab0ad5 0x2ac43d348999132)) (q (w 0x2b062a385249563 0x2b0e25e812d092d 0xe12562c3a70701 0x2b1e3ee87fb0606) (w 0xb0a40bc611102d 0x2aa655d85251552 0x20ba4b1c9630cfd 0x20541c184d703d2))))))) (q (q (q (q (q (q (w 0x11ba0f4c3031152 0x180c300847d1272 0x69c30e864c9273 0x1b8e21586e28c9b) (w 0x7fc0fe80471369 0x2b26215865e936b 0x32565c2390579 0x4741614acd836a)) (q (w 0xb0c54389b4959f 0xe02569c1ab15a3 0xeac1a489830d3e 0x17d420185a68d3f) (w 0x149256ac5f91307 0x23f42e34ad7898e 0x6ac0a948fd8c02 0x180c300869e95b3))) (q (q (w 0x14bc27588fc8d3f 0x2b6e46887cf11fb 0x23f63e7858f11f9 0x2b6a56ec0830019) (w 0x1f4416387cb0b1e 0xa6c0a981df03b2 0x155256dc253050a 0x15562bb857b06ea)) (q (w 0x239c0c5819311fa 0x17741428adb054e 0x94c163850d0f96 0x20c4a748e78fa2) (w 0x23f40ba81fc91fb 0x22640a981d503b2 0x94c473829f0546 0x1d5c34f87ce91cf)))) (q (q (q (w 0x834107805d1136 0x2b640fe8203040a 0xba43d9889902a6 0x1664288420d8f42) (w 0x171c1a3834d0602 0x207456283831326 0x205c38287071152 0x180c300852f09d6)) (q (w 0x15543e743478752 0x2740a187c9068e 0x1dc44d800d0eae 0x8040da805d0106) (w 0x14342ee828503fa 0x1e8417487b31132 0x1f440c9818b029a 0x46c09c43478546))) (q (q (w 0x1f2a34fc0d70b33 0x50410f4347868e 0xd241d48938902f 0x1f1c21588b291fb) (w 0xbf447e87c511e2 0x50c07e87c90056 0x3fc08a8783090e 0x84c3ab80db0c06)) (q (w 0x8040a887d1102e 0x1ecc1a3820d0542 0x4e444c87a105d2 0x80c0da800d01b6) (w 0x22643d082e90f66 0x205e03e8adc81fb 0xb0207ec89901fa 0x83412680fd0236))))) (q (q (q (q (w 0x1e8417487b3068e 0x8dc16040fd91ce 0xd1e0eb88d0841b 0x1f2416784891591) (w 0x4ec0a188f18f06 0x8343d985b50f8e 0xa7c3e888e7050a 0x163c4cc420d81fa)) (q (w 0x1e0c2da87c707ba 0x83408d81110f66 0xa7c3e886030c02 0x205c4ab420d81fa) (w 0x2b263d982eb0f26 0xf74243899d0b09 0x3fc56481150f06 0x23c43d9499d8c06))) (q (q (w 0x2674160813b0286 0x16d43e3858f0982 0x74c10048f18a1a 0x23c24cec8170406) (w 0xa7c3e8820d04ea 0x239c3e5828501fa 0x239447e87c481fb 0x3fc3c187570f92)) (q (w 0x4e409d81410286 0x36c04180070a1a 0x22640ba8029041b 0x1f22473c0fd030e) (w 0x42447e48f18286 0x50c3c187570f92 0x1722564c13b0282 0x1f1c2158827904e)))) (q (q (q (w 0x3f413c88e695b7 0x239e21587c681fb 0x1dc3ab83a912ed 0x227c161894f00ba) (w 0x5bc17487b315b2 0xa8444c87a102a6 0x61c3018601053e 0x93412983e492ef)) (q (w 0xf963d082a705d2 0x61c1268273054d 0x227c17587b284e7 0x5c60b681710f26) (w 0x5bc174889f0f65 0x5c60b888990f42 0x1b2c45483490701 0x226c56fc3a90966))) (q (q (w 0x1f2409c848900ba 0x50c07d87830eae 0x180c300813b0282 0x2b7a570c0fd02e2) (w 0x2b6a56fc6030c02 0x1f24244858f0b62 0x1f4409d81430f06 0x180c3008ae1053e)) (q (w 0x226a56dc0fd050a 0xf743e34ae18b66 0x21ac23685b115c7 0x3fc24486030d96) (w 0x1eca572cae10272 0x227c48c8ae79096 0x12ca574c8df0dba 0x4e4574839b15ca)))))) (q (q (q (q (q (w 0x180c30087c515c2 0x23f2570c4890a1a 0x1d5c570813901fe 0x1f2409d87830282) (w 0x17456f4ae58286 0x1f242448ae115ca 0x50c07d87830eae 0x2b6c07e813b0282)) (q (w 0x14940ef82be81fb 0x54c0d9894504ea 0xbac14b829b0f66 0x3f43e687931132) (w 0x1f2c18187c68367 0x14b445087b295b7 0x163c47485e3059e 0x22a444583810686))) (q (q (w 0xea425986cb0d9a 0x50c3c187c9090e 0x1f3430186010276 0x2243e2805d01fa) (w 0x2b860d980770eae 0xd0c243897702e9 0x76446c878303fa 0x50c54387c905b6)) (q (w 0x54c17481af0f66 0xa7c15082a30f42 0x205c3e28ae10fa2 0x1f340d980890106) (w 0x2a1c565497781fa 0xba40d7894f0f66 0xa8415187a102a6 0x25dc09c4acb853e)))) (q (q (q (w 0xba414b87a092ef 0x62c570c7b302a6 0x80c10081b7035e 0x1e0c243846e95cb) (w 0x3437281110d8a 0x12fc1a1804f09aa 0x1f3c292852909d6 0x5ac0a9820f03ba)) (q (w 0x3f43e68603052e 0x1f2c0c3815501fe 0x6cc0fa897702e2 0x2bae15f87b295d3) (w 0x1e8415382e904a6 0x61c0d981f515d2 0x2b82574c2730fa2 0x2b5a570c1b7035e))) (q (q (w 0xa8456bc15303ba 0x7fc4bb817115d2 0x1f34572818715c2 0x26620d9c1b301fa) (w 0x4d40d94ae987ba 0x2b2c1f241b392ee 0x1ecc0c3889f07cb 0x1e8440b82e915ca)) (q (w 0x37406d80d71132 0x3f607e87cd0366 0x6ce572818707c9 0xa840a982dd0d55) (w 0x1aae12982be87cb 0x46c1f28273054e 0x1e8417487b30366 0x61c57080fd0fa6))))) (q (q (q (q (w 0x5b456b41b395ca 0x2b840ff81b3052e 0x14920d9cae5030e 0x54c570854b128a) (w 0x3f43e982970536 0x62c0c381fc84e7 0x94c16e8153054f 0xba43d981b7150e)) (q (w 0x6cc40b82730f42 0x27fa0d9c0fd0fa6 0x9ce16e854b1306 0xa7c14d87b302a6) (w 0x1e4c44c82eb052e 0x6ce07e87d30366 0x1f4c16e829f15a9 0xa5c14d815301fa))) (q (q (w 0x75c13a82be853f 0x3f43e982dd053e 0x9d614b829b02a6 0x1f1214fc81509a9) (w 0x2c48c80891592 0x54c0d987cd133a 0xbac3c982970536 0x9d613c82750f66)) (q (w 0x9e630083dd0dc5 0xa6e02e8adf1135 0x8343e283150f8d 0x3fc44f88fd04f2) (w 0xa8412982c10fa2 0x22640d987cd049a 0x9d43d082e90f66 0x1f2423e81410eae)))) (q (q (q (w 0x83609d87830286 0x80c100818b15b1 0xf9616e899e85d7 0xbac0c3815315b2) (w 0x1f2423e829b041a 0x5040a187830eae 0x22640d987cd0276 0x9d43d082e90f66)) (q (w 0x169a07ec0fd0fa6 0x6bc48c41b392d2 0x26f41c1420d8406 0xa6e23e8ade84eb) (w 0x1492175c54f1525 0x22b2371c1af0a96 0x253c16148ad8752 0x93435549698356))) (q (q (w 0x6ce0d985a48d57 0x16961d483b30fb9 0x25de23d847d0f21 0x1ed43aa88fd0f01) (w 0x3fc08e89838f7a 0x3fc08d8982933b 0x1ee24c1c99d001a 0x1804533499d913e)) (q (w 0x299e05d857a937b 0x22b630186011159 0x1e82564c3b30d79 0x2b5e3d98acb85d2) (w 0x2b863dc847d0f01 0x5d2572c5430aed 0x7fc0fe8083030e 0x2bb61a4837e82eb))))))))) (q (q (q (q (q (q (q (q (w 0x4e2577c1870401 0x2bce0758af18106 0x2bd607580230271 0x265e30189970709) (w 0x292a57bc58f0ecd 0x292e21986030c02 0x29124cdc6031335 0x22a419846b38d66)) (q (w 0xe9401884ed0706 0xf744de40318c06 0xd2c1a283d48663 0x154e1bb855295f3) (w 0x14aa57dc1b714f9 0x13242734afd836e 0xbd417b849695ff 0x2c061d587ce892f))) (q (q (w 0x17da46bc97711ad 0x15522a9c5f50aa6 0x802581c1fd036e 0x21dc24a4b0582de) (w 0x1256201849106e6 0x1cca583c1af1581 0x72c0bf824506ca 0x15942f285e30ac6)) (q (w 0x62c2bb417f8c12 0x80402481c28397 0x1cce27585648bcb 0x2216205888506fd) (w 0x8fe11f80a113c5 0x271e2a189c7127d 0x12562fa84950bf1 0xd2442386a70701)))) (q (q (q (w 0xb642fa49e38942 0x2ec25e4b098b3e 0x2c362a185f49617 0x11ba587c59f0be5) (w 0xf2c17d4b118692 0x2c5637084d29627 0x145a389c71309a5 0x19640f84b178342)) (q (w 0x1d2e219874a8cb3 0x181207cc0f90f91 0x1f1a41ec4c1107a 0x2c6e3d08b198b6a) (w 0x2c763d784330ed1 0x2c6c58fc4330fa1 0xb4a58dc76d05d2 0x16bc3d04b2187ba))) (q (q (w 0xba61748b1b1647 0xf46044807707a1 0x1dca285c33b0a15 0x1fd258dc42b0866) (w 0x2c9658d877b085a 0x1dc63f1843f0ee1 0x1f12593c3dd0b11 0x15e45804b2987d2)) (q (w 0x2c943b887ea9603 0x2c961a488048ee3 0x1f42595c04903f9 0x2cb62d785b511ce) (w 0x50c1548ad70f92 0x20418942e985d2 0x2cae59582008627 0xf745228a390b15))))) (q (q (q (q (w 0x63c0c482009473 0x260617a89808313 0x2cbe17a83591021 0x8dc09c81fb0589) (w 0x1f44664b3181c6 0x2cce08e8138919b 0x105a2ccc599001a 0x22f42084b358606)) (q (w 0x180c26083dd09b2 0xb0c0da8a98917b 0x36c0064b378582 0x1a0e0ee86829673) (w 0x87212dc40304b5 0xa4540421d816a 0x2cee1de80549503 0x2912474c60711d1))) (q (q (w 0x205c44c4a45893e 0x1c0e2508702967b 0x27b24f9c4a113e5 0x184450349ed8672) (w 0x9ce0a88272940f 0xc4a3a4c4a10e91 0x183441f4313800e 0x18563038614907f)) (q (w 0x1a52131c60104c5 0x128c4ee46958942 0x2406250890093bb 0x2932458c49f1161) (w 0x128c4424a4d893e 0x25d63078974910b 0x2682018c3010061 0x126c4d949a18946)))) (q (q (q (w 0x291e24f8a469367 0x281a562c49d1589 0x2c54e4a07893a 0x18962508624953b) (w 0x22ca4fac2f513e9 0x128c44348b3893e 0x29562518a54910f 0x293a59fc08911c9)) (q (w 0x11040184a4f893e 0x270625189c08063 0x14fa0f4c4a303d1 0x18c1c1453f8c1a) (w 0x2d0624d83030752 0x19ea5a1c4e1098d 0x1804456841700ba 0x2d1e26084d4968b))) (q (q (w 0x1d9a476c00711d9 0x1e125a4c7e10752 0x70a5a5c74f0752 0x147c0288b4d83ae) (w 0x2244c481ff169f 0x7f45958b4c96a3 0x16d44e087c6969b 0x1f143e68acb05d2)) (q (w 0x2d56140813896a7 0x1f2c5a8852d16a5 0xe6c2bc8b4d02da 0x2d361548ae71596) (w 0x1ca45a9c6af13e5 0x1f1c2c785c516af 0x18042d985b50f96 0x2d443e28acb05d2)))))) (q (q (q (q (q (w 0xe6c2bc85430fa6 0x13a45a682a915ce 0x6e40064b4d8fa2 0x205c10081ff02d6) (w 0x28442d78b4c96a3 0x2fc51b4a119596 0x2fc5748782817f 0x54c2a187d30b1e)) (q (w 0x18040b2827d11a2 0x2c1c2d980e30c06 0x1f441548ae7128a 0x2b2c2da87c70b5e) (w 0x1a8c43f89f2817f 0x1f14181838304fb 0x2fc100805d0112 0x2b9c50882e90c06))) (q (q (w 0x1f1c2d987cb0552 0x9d205fcacb0b6a 0x17404487c50606 0x2fc1e980b50272) (w 0x16cc2da87cb0f8e 0x2b9c50882e90c06 0x2fe56580e30552 0x1f1413ac349110d)) (q (w 0x70a468c05d0112 0x8040ff8165068e 0x16d43e587c711a2 0x2b9c17485b30b5e) (w 0x1f34565800b0552 0x1a9438140bf817e 0x4e4062840f0d6a 0x284417486030606)))) (q (q (q (w 0x5b43e58b510f9a 0x3402688530f8e 0x2b2c0ff820102d6 0xaa457380bf102e) (w 0x262455983e8868f 0x23441a387c491a3 0x34026805110a6 0x8040ff816d02d6)) (q (w 0xaa457380bf102e 0x2cc11d40bf9596 0x1f8418187fe868f 0x53c2d981729423) (w 0x28de456875682e7 0xc82559c5af1595 0x2c1e59f8ae9965e 0x24425a6c153035e))) (q (q (w 0x5143ab4b5180a2 0x2d6e3e483ab16b3 0x7fc0b5804d0019 0x2ce05988170402) (w 0x16342d189990fa5 0x21f425d84b9080a 0x22c24ccc6030c02 0x29e41ca82fd0686)) (q (w 0xaa457387c51332 0xba41ee89bd0f92 0xc0c45f89f29333 0x7ec4cc8b4c96bb) (w 0x5ac0b285b30f8e 0x1f141548ae71596 0x2ac08880b50f06 0x2240ff804d001a))))) (q (q (q (q (w 0x5540b58b5d0f8a 0x16d43e380ff05d2 0x1f2c27582a915ce 0x2fc3e78acb0b66) (w 0x172a055cab30fa2 0x22414287c516ae 0x13ac05582010506 0xba430085b30f96)) (q (w 0x16d43e380b30fa2 0x2b9c55980bf0f9e 0x26d2055cacb0552 0x38c00680b3809a) (w 0x2b9c56580ab01d2 0x180c46040ab8552 0xbf41818b28816b 0x1443e584eb016a))) (q (q (w 0x8040ff815502da 0x38c3e38817001a 0xba406280e901da 0x1f441548ae71596) (w 0x5b655980bf0f9e 0x2b2a460c0ab0272 0x14c04949998b66 0xb44066824901e6)) (q (w 0x1e0c3b685c50b96 0x4fc0a18633103a 0x21cc3e486a90d46 0x1f1c1818b450706) (w 0x18043e585b509d6 0xeac56582e90c06 0xaa457388a30f8a 0x1dc04e87571332)))) (q (q (q (w 0x5b4460805d102e 0x1f3c57387d10156 0x14e55980bf0552 0x2ae1d386011669) (w 0x2fe3ff84eb1015 0x149429180510379 0x186c34089d681e7 0xb46042895e82db)) (q (w 0x283a340c2330505 0x4f43c1810908fa 0xd0c17486030c02 0x212c3ab87c51312) (w 0x21ce1cd83b3074e 0x1f42460c1450f91 0x2d427589b58b5e 0x3143e387cb02aa))) (q (q (w 0x228c42988c50406 0x262436e82fd00a2 0x1d5c1d587c514f2 0x2b2c17487c9028a) (w 0x212c03e88730736 0x1d741d587d6816b 0x2ace1ee88b093af 0x62c11dc23b0505)) (q (w 0x8340a2821f029e 0x205c006816b01d2 0xd0c07f8ab29653 0x29e44c488a305fa) (w 0x5143ab83ab0f8a 0x1f243e38b2901c6 0xba415485b5016a 0x156442580531596))))))) (q (q (q (q (q (q (w 0x291205ac8730736 0x23a2439c6cb0d5e 0x2aec2ab4b29859e 0x12d43e445578a4a) (w 0x15ac3868867028a 0x1f2c3e8821f09d6 0x180c300814f02a2 0x1564029820505d2)) (q (w 0x2b2c2d785b3016a 0x2c8623a8b20966b 0x2c8454182e50bed 0x163c09f87d30f06) (w 0x207425a882d0f92 0x1c34383886b10ce 0x1f1c275856b0e0a 0x180c30087cb0fa2))) (q (q (w 0x14c10282e90552 0x16d42d785b3016a 0x1f42383cb351596 0xba430087cb1042) (w 0x16cc05a8053040a 0xa0a05acacb0b5e 0x2d2386c16b01d2 0x244205ac7070b1a)) (q (w 0x4e2383c00706aa 0x29143f1482181c6 0x2cd61a484729507 0x1a025a2c3490a35) (w 0x7d40dc800d1356 0x84410781530a56 0x1f3c4258acb00a6 0x1a064cc84c7016a)))) (q (q (q (w 0x55410181971689 0x1ad441d894909b2 0x212c1748603081e 0x2b2c42987c70606) (w 0x2d364cc87cb0982 0x1a0433dc7cd0cf6 0x1f3c42588d10f8a 0x2b2c4298999016a)) (q (w 0x2d360628b4c8d03 0x2664468867b0f89 0x2d43e78acb10a6 0x9dc184467b9096) (w 0x1a0433d81391356 0xc2213bcacb1096 0x4e4565884b0502 0x19ec5a687cc8cf7))) (q (q (w 0x1a0656581391356 0x12d245ec8bd0f8d 0xe6c1df87c910e6 0x1f1445e82fd14f2) (w 0x1f3410181550d02 0x3144d5867b00a2 0x214c3e382770272 0x2b2c17486030c02)) (q (w 0x2d43e789990f96 0x24e43c142779096 0xefc00687c90222 0x29e41a1804f0736) (w 0x2d43e7884b07d2 0x234233dc27701fe 0x266456583870b6a 0x19ec42580b50f9e))))) (q (q (q (q (w 0x16d455987c6870f 0xbf41c389890686 0x2b2c17487c50cf6 0xe1e13b80ff1096) (w 0x1f3433dc9c70fa5 0x22cc1a48475090e 0x83c0a982e91566 0x212c05a87cf0422)) (q (w 0x1e0c340c30300a6 0x16d408887c710e7 0x26643e58acb001a 0x22f61c3827701fe) (w 0x44c3c186811631 0x26643e58acb117a 0x9de1c3827701fe 0xe1e07f811110e5))) (q (q (w 0x163c3e98b210bed 0x22bc39487830b92 0x1f2435886af027e 0x2e41e988ad0816) (w 0xa6418187d1070e 0xa14129825704aa 0x16d43e282830f8e 0x2240fc80e30466)) (q (w 0x180413b805d102e 0x1f2c56582e90c06 0x54c10987571332 0x2d43e78211041e) (w 0x1f220fcc0531096 0x11ec3e94233897a 0x4fc4e387c904f2 0x1f1c08f80ff025a)))) (q (q (q (w 0x16bc2da81390fa2 0x20c0b580e91232 0x54c0fc80070012 0xaa43e7820f0422) (w 0x2d442580531596 0x2d60db8ad080a7 0x7e62bc83890a45 0x2f2056c0ad0581)) (q (w 0x7b414142558526 0x9de2a785f883db 0xa4e2a781b31429 0x54a02dc05b03c1) (w 0x163c40442e98462 0x1a0627485da870f 0x212e04389350731 0x289a3d2cb1d0f49))) (q (q (w 0x285a19dc5070676 0x13ac2e348738976 0x180c3008a1e917b 0x24d612f84b08c07) (w 0x267a4ccc4331489 0x29042d346ab8d56 0x95c2d3c55315aa 0x77456a4a1f8aa6)) (q (w 0x77429245a78b4e 0x1ce44744a278aae 0x12dc2ed47398c0e 0xb64160425b84b6) (w 0x1f640af87a291d3 0x1eec13a87b69483 0x256c13542758f7a 0xbb4260815f162e)))))) (q (q (q (q (q (w 0xfc44db495b8452 0xc9c0c084f706c6 0x136428d858b0b0e 0x6844ad81eb09aa) (w 0x252441d84510982 0x9ac33389090cd6 0x199e176815f0452 0x12be067842d095d)) (q (w 0x27e202dc1c500b5 0x183c47b41c58c1e 0x23de48687b90ed6 0x2a7a486c60f1069) (w 0x2a9c33f495b80a6 0x1b4e02986d2936f 0x2a7e07c859f1175 0x1fe2552c3dd1549))) (q (q (w 0xe0c1c083030692 0x2ace40687ce954f 0x213c3d5815f0ff1 0x1dc53447ab83e2) (w 0x21be437846e9597 0x20a2568c58f107d 0x5544ad48298876 0xa341448620963b)) (q (w 0x2d5e2ae85e2969b 0x7fa5aec1170581 0x252428b4b5f8372 0x2d8e23d84b296c3) (w 0x2d96043816b0401 0x19fa29ec63f0a79 0x83c0a9463f94b6 0x13a43a04a5b8422)))) (q (q (q (w 0x2d9e07f88a28e83 0x12f25b4c0ff0271 0x144c2374b6b88ea 0xecc5b14b6d8bd2) (w 0x13f45724b638c12 0x2a160108a8495cb 0x12f25b7c053105d 0x11f41694b718716)) (q (w 0x2dd61f8859a96e7 0x2292533c4ff14cd 0x8a436948a580a6 0x2de6165861a96ef) (w 0x27e25bdc60d1179 0x13da5bec05308fa 0x2dfe26a84d9064e 0x15e446a837705f5))) (q (q (w 0xa340ab826a91ab 0x2e0e23d85e69703 0x258e02981a112c5 0x162a5c2c59d1241) (w 0x15e25bac58716ea 0xff446a4b878a86 0x2e261df857a91ab 0x2e2e0e981dd0a51)) (q (w 0x17d2589c3c71625 0x162a5c6c25704a6 0x131c4984b8f8982 0x11d416385fc9723) (w 0xf2e1e589649727 0xe4a380c7010a81 0xf2c4e84b958686 0x20c4378851a8797))))) (q (q (q (q (w 0x140c17d49d18982 0x2e664f689a4972f 0x7ba5cdc3890979 0x19cc3e94b9d80c6) (w 0x27be0da89ee973f 0x1f7a5d0c03f06a1 0x12c4259842b0752 0xb140ea82e69747)) (q (w 0x235c2584ba58582 0x21c10048339066 0x2ea61008792974f 0x81402e815503ca) (w 0x2c160438b0483cb 0x105a5d5c0810d7d 0x105e17f84290742 0x80a5d6ca690f9d))) (q (q (w 0x10ac3b24baf810e 0x2e8e5d184b11763 0x2ece3c78b4b1465 0x12244058b491465) (w 0x1d8a519cba31766 0x16962d28759074e 0x97e244825f0c05 0x15ea301c6090fe5)) (q (w 0x1d661e18501042e 0x220a4bcc9790ed9 0xa7c365488382be 0x20962158824853f) (w 0x2e8e0af83031079 0x9da5d9c3a71069 0x18c3ab4bb585ba 0x27cc3cc4bb78f8a)))) (q (q (q (w 0x243c37d47958f2a 0x57c32c8abc8f33 0x22944718aa48cb3 0x9de17182769773) (w 0x178c2f383670dfd 0x54c17488e88dff 0x2ef61af8ba09777 0x2d7232bc65703e5)) (q (w 0x18e40874b5d846e 0x43e0538005800a 0x18e6237899508d9 0x20124cac2d702a5) (w 0x218c3c14bbf88f6 0xa5633882949783 0x18042c588e30569 0x238e23e87828ce3))) (q (q (w 0x178a5e1c54d12f9 0x74c0a9487190e2 0x2d1a5e3c18f178b 0x182c4044bc982be) (w 0xecc41a4bcb8c22 0x1dbc21f87de979b 0x1d9421f874c979f 0x12c42598bcf0752)) (q (w 0x2f4619887828e9b 0x202a5e9c0ff022a 0x20ca5eac77d087e 0x11ec5a44833894a) (w 0x2f525a4c4b50962 0x1fb23a6c74d08f6 0x2d225eac77d085a 0xe9c40d474d8e9a)))))))) (q (q (q (q (q (q (q (w 0x129425884b3179e 0x2d2608a82c29037 0x16a2079c54301e5 0x2bdc41645a98806) (w 0x1d8e3b288390ec6 0x23d25e7c1bb0a55 0x13f42aa48f5905e 0x2f5e23d88ea8aab)) (q (w 0x1cfe104873f157d 0x17fa497c4eb125d 0x14bc39d4abf8412 0x1d3c1d9878c97b3) (w 0x1d9c5e688088e9f 0x23de47b87c08f1b 0x106a5e6c07f0271 0x78c559441b86de))) (q (q (w 0xac602982b09567 0xad2159c0530565 0x14c15742b580a6 0x190e0298642855f) (w 0x1c9a177c05305dd 0x14c427472780a6 0x2af62518abc909f 0x2dca576c4a115d9)) (q (w 0x2bc0564b738932 0x127624e8828815b 0x2d8a399c60d0e65 0x183449748298932) (w 0xa4e0a882928c1b 0x21ba497c11b1661 0xbdc533486f80a6 0x220e176888294cf)))) (q (q (q (w 0x20aa43dc05310f5 0x14c3d5482b8c1e 0x17fe30885fe8f57 0x12ba553c49f154d) (w 0x14c31f44af8936 0x126624c86b28c7f 0x26a2251c4a31745 0x14c4c146b380a6)) (q (w 0x26a60658b209307 0x246a24dc49b1465 0x183c24e491b80a6 0x28ce1768b80893b) (w 0x2c42590c60b1705 0x127c51c4b118942 0x1d1e3048746893f 0x1962251c2ed0945))) (q (q (w 0x128431c465985da 0x18e61d483808943 0x1d3a3b1c3b30ec5 0x1d3e30c883508fa) (w 0x2afa51cc3310f01 0x1b2c40d4abf89d6 0x2d8e29787f09663 0x143e45789090a1d)) (q (w 0x2e062e284cd0b09 0x22cc360881d11c2 0x291a5c1c3dd08da 0x1abc388881d1702) (w 0x1cf61ee87370e7a 0x1e422bec4e90af9 0x5cc14147918212 0x235c39c4173849e))))) (q (q (q (q (w 0x2af2127c7f50fee 0x77c2ab4b818756 0x1ccc40f882c8aaf 0x2e8e11b800c903f) (w 0x20742e5858f017d 0x21241d986cf1056 0x186423d878c817f 0x10ac3dc45cb8ee2)) (q (w 0x284441e478d8f6e 0x1ede3f688050ffe 0x1fb25edc0810e0d 0xe525eec7f70856) (w 0xecc4ba4bdf83ee 0x1d542c784eb087e 0x1d563dd876b0f72 0x7f23b5c4871651))) (q (q (w 0x14b440f45e58bca 0x1f024bac58d0bf2 0x164c39a478d8f1a 0x24d624489349653) (w 0x1d1440e87631069 0x1f0c3aa87be8ec7 0x59459547558f82 0x2d7e0368b5e97c3)) (q (w 0x1f2c3e78abf0ead 0x1e0a5f1c793157f 0x4f43e787d3126a 0x172a5f3cbe317cb) (w 0x4f441945cb894a 0x2b4656887d297d3 0x1dc45f38be90b95 0x2b443e745cb894a)))) (q (q (q (w 0xb6c15e4ad18f96 0x1afc101821f04f6 0x47403e81b5119a 0x1f408e81390292) (w 0x23362e584a5001a 0x2334252877117c9 0x38c4978282919b 0x2fc1c3492f846e)) (q (w 0x1dc2d2882b15ee 0x46c14281391146 0x1dc4466892f01c6 0x2b4205fc5cb094a) (w 0x2fe05f84a50ee2 0x1d5449a813d0f01 0x1dc402987c30f7e 0x1dc456880bf094a))) (q (q (w 0x236a05fc5b5094a 0x7fc293839503ba 0xe1e0dc83550102 0x1dfc3ce825f0f35) (w 0x50409d8abf0ea2 0x24bc44b800c84bf 0x2fc12f80fd01ba 0x172e52287c684bf)) (q (w 0x1d8a12fcb2d04bd 0x2fe12f80bf0282 0x97c05f86731011 0x10ac58c40bf965a) (w 0x1d4602987b284bf 0x2fe12f80bf15a2 0x1f1c24c813d11c5 0x2cc23aac0c501da)))))) (q (q (q (q (q (w 0x1f1423e83a703d2 0x4e409e80790f06 0x2f8c3e584eb0eaa 0x227c2da87c70f26) (w 0x7a40a08abe83d3 0x54a0f4cb2d0f26 0xb740da87c51756 0x2cdc00680ab05b2)) (q (w 0x16d444f80e30f8e 0xb745dd4755818a 0x11f424c47638586 0x244402787628eff) (w 0x1e063e280811756 0x1d5c1d3807b0f89 0x62c56486bd0402 0x1e6e0b28283050a))) (q (q (w 0x1e7616288e915b1 0x1e7407f811717a1 0x3411b879b022f 0x16d43e38755112e) (w 0x1e023aac7cb0eda 0x1f1c00680ab036a 0x1f2c06280e101b2 0x12c4260829e8157)) (q (w 0x1e0c295847d0f9a 0x5943b18119009e 0x1d5a06cc1b502aa 0x80c102806d0bfe) (w 0x3660da80d91656 0xa0c3e38165022d 0x36400682370b6a 0x2ae07e87cb0156)))) (q (q (q (w 0xb7c4f78b5d0019 0x13ac055875481b3 0x7a42638b2d0f96 0x2ae02987b3017e) (w 0x1f3a05fc5b50f19 0x1ac09c40ab8156 0x14b42fd40e1913e 0x4665d182c0822f)) (q (w 0x3b43e3877114fd 0x37406280ab094a 0x1d5c275873e83d3 0x1ac3c987cb1122) (w 0x28a214fc00b0272 0x2ac14f406f80de 0x238c40d41e983d2 0x1d5c0a0813d00f2))) (q (q (w 0x20bc36587050c1a 0x343c980e30272 0x7a60f480ab0f96 0x1bc1c98a1b0f99) (w 0x24345d9839b0f8a 0x1be3a2872f09d6 0x1c143068757165a 0x11c3e58793105e)) (q (w 0x4443c1429f809e 0x34596861908fa 0x1f3c05581e9053e 0x214c53f87c683d3) (w 0x1dc403e8139018a 0x1f409c885301ba 0xa7e0f480ab094a 0x97c3e5806f0e9d))))) (q (q (q (q (w 0x2ac023804f0226 0x102c58c406f853e 0xe5c17e89530afe 0xe6c3e2875700f6) (w 0x20fc4868bb31092 0x211c35b882f0d96 0xa7e59687450e5e 0xbf420780c51145)) (q (w 0x20e43ec807b072e 0x24345d986b70736 0x1f62207c7c7108e 0x103c0738bb31146) (w 0x2ac14f800d04be 0xb12037c06f03d2 0x230a073c1b7046e 0xbf443583970d96))) (q (q (w 0x24441a188b108e6 0x15fe4718618881f 0x1f6403d83dd081d 0x3fc4868bb31072) (w 0xa7c3f2806f04be 0x1be2da80ab03d2 0x1f1203dc2df0231 0x1f3a055c7cd166a)) (q (w 0x214a037c7d100de 0xccc18f41e980fa 0x103e07188a2853f 0x1fc4488b410f29) (w 0x225c45486af0eae 0x31436580e10272 0x2c23e877f0962 0x218c15e40e18f96)))) (q (q (q (w 0x127c24c822108f6 0x244409c8051018a 0x221224cc2a900fe 0x1f1456d83a90692) (w 0xf743e584c10932 0x126609e87570f8e 0x218c1a1847b0829 0x27c4295852d058e)) (q (w 0x105615481bb0a4a 0x1e0c20a84990f99 0x1f1c1ee842b01c2 0x1e0a070c5b5098e) (w 0x289220ac7c7104a 0x1b4534449980a2 0x12c428786cc80db 0x1f4c12f83dd0b1e))) (q (q (w 0x5ca2fdc7c70f9a 0xf7453d417391f6 0x21b22ffc7c70f06 0xd0c2ff473f87ba) (w 0x17fe17385430a46 0x17fc1638bd710c5 0xb140ea81c102e6 0x38c2da8b2d0232)) (q (w 0xaa4037800d046e 0x164c33145ff898e 0x274502858b064a 0x3426083dd0816) (w 0x11e45df87ed0ffe 0x1864486867308ee 0x1d1447088470d6e 0x1d3e1ee8b8e8cc7))))))) (q (q (q (q (q (q (w 0x17ea2ffc0e10bfd 0x322fdc7d308f6 0x1dc0a480fd125e 0x1ec25289ab0272) (w 0x16d42ff80e10bf6 0x39e073800c80f7 0x105207ec8e70cc5 0xaa412e80fd01b2)) (q (w 0x3842ff80e700f6 0x1f2c41e87cc80f7 0x1ee2da807a81b3 0xbf41a188910731) (w 0x291c0d089d10f8a 0x1f2c3d987cd13e6 0x1f1c21586b70016 0x1ec3a88793108e))) (q (q (w 0x24b409c40e18b6a 0x1adc52280c5098e 0x16d43e3842b108e 0x38603d875101c2) (w 0x1adc52280c51129 0x7a43e3842b108e 0x386070807b0ea2 0x2f82073c8dd05f5)) (q (w 0xc9452840fd8422 0xf74523858b140a 0x1d1447088470d6e 0x12d423b84791632) (w 0x20bc365825d0962 0x1ef4260809d15ce 0x3425280bf0f76 0x6841a789d0817f)))) (q (q (q (w 0xc9444787cd121e 0x10565228a470032 0x2fc20a809d0019 0x12c423c847701c2) (w 0x1f1c41786cb096a 0x2b9c3c988470d6e 0xd34239441580f6 0x1a14487830b021a)) (q (w 0x291c00c8325111e 0xf743fc809d148a 0x1adc3e38415001a 0x38405f88470d8a) (w 0x12c423c8477096a 0x1ec573882f0d96 0x2e7a05fc25f0b6a 0x75414944158856))) (q (q (w 0x2c622fdc0f31262 0x131c2fd8415882a 0x1bc05f807b15ce 0x1ed402e8274817f) (w 0x3420780e30272 0x103c3e2427580a6 0xbd41b884188bff 0x17fa331c961071e)) (q (w 0x9d400687cb0e92 0x38405f87c70856 0x103c508427580f6 0x19cc35b800d148e) (w 0x2fc3a8842b108e 0x1ee03d87c701c2 0x8440b281f90401 0x271c51e815306ae))))) (q (q (q (q (w 0x1cfa0fcc5430a46 0x148c1a181f908ea 0x9d403d82eb0a86 0x2fc07087c70856) (w 0x39a03dc4c700de 0x1ea05fc2f90772 0x5940fe407b8b6a 0x75407940e18422)) (q (w 0x94453a41659262 0x103e56d87c484eb 0x1ea2ffc921071d 0x1cfe03d811d113a) (w 0x105639f8ae70829 0x24443a886730f6d 0x80c0aa804f0e7e 0x1ec0268415008e))) (q (q (w 0x20ca20ac25f0b6a 0x1d4600687510222 0x97c03d873f082a 0x1054495889c882b) (w 0x1ea3aac07b098e 0x1d4420a84c71256 0x105612f807b0eaa 0x1b2c53788151545)) (q (w 0x1304258898302aa 0x1ef4570806d0406 0x12940298ae70f76 0x15fc0268047009e) (w 0x1cfc037807b023e 0x134089800c809b 0x28e2026c25f00f6 0x16d43e3857f00a6)))) (q (q (q (w 0x13412f80ff0222 0x283a026c73f00f6 0x1f1c0fc842b08ea 0x148c54983430b6a) (w 0x1342a185fb1256 0x1054263807b01fe 0x2442026c73f00de 0x1eca023c04f008e)) (q (w 0x1b63e687cb0c8a 0x1ee3e284c11689 0x1343e841138f9a 0x97e05f835883f3) (w 0x246220ac9750bed 0xb12252c16b010e 0x8dc4f2457f836a 0x1bbe37785628c8b))) (q (q (w 0x1134222844b01cd 0x6dc10c473f877e 0x1d5613f82c48ea3 0x1602340c2850d01) (w 0x15142c0476386a6 0x112c3b188750832 0x2ab409c476392d6 0x63c0e987508f03)) (q (w 0x1d462bc85250aea 0x29ca3c6c5ab12e5 0x24741624795836a 0x1ede04281388f37) (w 0x289c49b47bd81d6 0x32c41747bf836e 0x20264bc87a08fcb 0x195a40dc0eb1531)))))) (q (q (q (q (q (w 0x1cc232bc0cb02be 0xdce1b78b8b06e6 0x1fca398c6090f9d 0x22e43e7482596c6) (w 0x202444487a09057 0x150c4ed482f8196 0x20e630887ce9067 0x1f4a30cc0cb0c31)) (q (w 0x18c1c24875916a 0x1f143e687570692 0x57c3a948958196 0x5342aa47538ebe) (w 0xdc030810e8aab 0x21ac1c0846b1622 0xea425986cb1152 0x1fda087c0cb0692))) (q (q (w 0x4545794825904a 0x1cc639887d2916b 0x22e61bb836f1141 0x1eb63fd815f0f59) (w 0x180e5e586030fed 0x15d2311c0cb0c45 0x20dc39348c38a02 0x32c41347278ed6)) (q (w 0x102e065840a904f 0x12c225ac0cb0969 0x32c42444b18196 0x11be065846e906f) (w 0x11aa236c0cb08d9 0x32c259446b8196 0x12b606584ac8967 0x1032208c0cb0821)))) (q (q (q (w 0x32c239440d8196 0xe06065838088e7 0xdfa1c1c0cb0705 0x32c1c2437f8196) (w 0x18560658614870b 0x222235ec0cb0d79 0x32c45b48498196 0x184e06586129113)) (q (w 0x1d1233fc0cb0cfd 0x32c41847458196 0x211e06588469063 0x1bd2302c0cb0c09) (w 0x32c3a546f58196 0x22de06589e08e97 0x1aca43dc0cb10f5 0x32c4c946b38196))) (q (q (w 0x236e06589de919b 0x1a1a473c0cb16dd 0x32c18546878196 0x23a60658ac68617) (w 0xb4a41ac0cb1069 0x32c41e42d38196 0x23ee0658a04907b 0x20fa486c0cb13f1)) (q (w 0x32c39d483f8196 0x1ce606587388e77 0x21ba369c0cb0da5 0x32c0e2486f8196) (w 0x24660658b6c838b 0x1d1a497c0cb12c5 0x32c5be47478196 0x258e06589d0926b))))) (q (q (q (q (w 0x220a4bac0cb136d 0x32c32c48838196 0x18fe065863e8cb3 0x2e0a4c1c0cb16ed) (w 0x32c5ec49938196 0x93e065824e936f 0x1d3231cc0cb0c71 0x32c47a474d8196)) (q (w 0x143e065850e91eb 0x132475c0cb11d5 0x32c06c404d8196 0x2ae06580aa81b3) (w 0x2eca037c0cb00dd 0x32c43649d18196 0x32e06581f890db 0x211a0fcc0ff08e5))) (q (q (w 0x1841ea49df8d8a 0x1c0c1c2839f00be 0x28aa1eac3030692 0x27861df86770ba6) (w 0x1e4a4f7c97d1249 0x17403189f183fe 0x1ffc356840a93f3 0x1b4420646ad9422)) (q (w 0x22fc20546d18c02 0x281609f8782917f 0x283e1818b150709 0x1b42437c10910dd) (w 0x15b443c46d1819e 0x203c2ed4a1b878a 0x7f454281fe944b 0xd2455387e69453)))) (q (q (q (w 0x10dc21e86909457 0x10f61e28bc2886f 0x12b251cc54f1511 0x183c215884710ce) (w 0x294603e8a70895b 0x2ca376c11d0dd9 0x2a442fb40b38016 0x29be0d0887a94d3)) (q (w 0x1340748bd31145 0x16d43e38601165a 0x1f442d980530f66 0x240c10f4a718b5e) (w 0x1c34458818b0686 0x2cfc0d582bb05fa 0x5ac4218baf0402 0x225c45180ff113e))) (q (q (w 0x1ecc2da87c7028a 0x80a53ac08900a6 0xa0407489ab16a2 0x1db253dc0890b66) (w 0x50c53a8a7f8866 0xf7453887c914f6 0x16bc3e885b50f8e 0xf40e481a694e3)) (q (w 0x1f3405581131382 0x1ad44a483dd00a6 0x1f144f986b1115e 0x9fe13f86ec834f) (w 0x29d64a28afb112e 0x1f2453dc1430ed9 0x29d40d3842b0866 0x16cc3e887cb14e2)))))))))) (q (q (q (q (w 0x1e4c2da87c70b5e 0x190c32580530f66 0xe7c5ac41a784ba 0x1e0c23e87c88c87) (w 0x1db2325c13d028a 0x1f242168a858282 0xd243258a4c9513 0x40c5094a918606)) (q (w 0x1843e4813f0f06 0x2a443ab83a9074a 0xe1446d80ab006e 0x1ac435288af15da) (w 0xdec2088a4d0d6a 0x186181850d0692 0x223c352889505dd 0x22c406784310d86))) (q (q (w 0x50c07f876d0156 0x24a177c0c50272 0x50c1cd876d01ea 0x102c0918421097a) (w 0x18cc457887f0156 0xe1435486a10d46 0x121424082ef00ba 0x2814046847506f6)) (q (w 0x22560cb811281eb 0x45435082c30de2 0x1f4c3c1870305be 0x1f2423d847d0752) (w 0xdec02987b301ea 0x184181850d0692 0x3d4325875681eb 0x102c0a28a8881eb)))) (q (w 0x3d423586c110fe 0x1db2325c3030692 0x1f240a182ef084e 0x192c3ab839f0752) (w 0x1b0402e887f0816 0x3d4235899714aa 0xdec286834900c2 0x618606))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2139948428184489377798),(22,5679292589441038684265956960772106),(24,299612622261831464282038083598),(35,8486466158036507517062),(38,74961887142613322904313953),(41,516155),(42,1121528814205796553),(45,321265438430319699119964784956359499186314),(48,3948067150369722589247),(54,13356496678134840393775),(55,74962256289190918019350625),(61,1630416321987272746),(85,1558374127755739162),(86,103366643605651),(89,96768768565387),(90,1058449279075877039),(93,132506252378321),(94,3099395317540793450536),(95,76473708761179823164465352),(101,9150620989088540393569),(108,8634112124783807676454),(112,1085468127255675049),(115,76473708761179823500034248),(121,76473450479738993033724076),(123,139104060383445),(124,16913268865),(126,1085468127255666827),(135,316944992401814766604572131345),(137,1630431721793839146),(139,1139544860908814445),(140,6936818045460759527558),(165,222104838832168),(172,31131758528153741401669642),(178,76473450479738993235148974),(182,916110691831119367050493263912),(184,127004801458239),(185,467997858884264306003884032134),(186,8486335539904828006570),(187,131953275027600),(188,15705358435),(190,891425031574052344718489616454),(191,63145794036037720617211347521329856569),(196,128104850071694),(198,537330963343554408828233695367),(211,12281438254),(217,1117027413601517748),(226,544988887400448062),(229,1085497268139139241),(232,1892472),(242,3288653839),(244,968374536943911051),(246,6125743317552185451799093648375822),(252,190225914150986),(262,6862977020473640075402),(269,1914089222441615402),(270,14832787611),(281,120960776274016),(285,56221839838157080735432850),(287,1378133375638200343),(295,76171477229674282825007164),(298,299606879753503323454850826265),(301,9187523507530797392056),(303,5132063720829772909824635760607370),(305,1059713247471715549821366951991),(313,1139547060938694829),(314,139102986346675),(315,1139543211641249949),(316,4464548965584940294170),(318,1508762505924239439),(319,1058448729051422859),(329,1139547061341356205),(330,4427475311459307946008),(333,32342344698860637201244174),(335,1035942827086372998),(339,101716571013289),(343,1414163272303001642),(344,1414163272303001626),(345,1414163272302936090),(346,1414162721943142426),(360,132505044328583),(361,1558296054108479517),(372,842273747646120104),(373,9335169526511208620205),(377,220457719136328),(388,129204361674891),(389,846849518089030855946956030024),(393,7933036814229268979851),(397,4665484109443757495728421985124487),(408,3579064714899845521434),(413,8855486620551492485288),(419,102266662445211),(424,32039633624114613744893962),(432,1630361895557636173),(436,198465338834984),(437,128452353245149422426865676),(441,1085496717645291693),(447,1504246261309063238),(448,1504246261309063182),(449,1504246261309030414),(450,1504245711217672206),(451,76171182131349388753494155),(453,123709286916303),(454,93468823576627),(456,102261762416683),(474,33853465102418673280843848),(485,76473450484245341574242449),(488,8855378519866314449039),(490,826976288808729852949821980689),(495,123709622419609),(498,9334894774494990540970),(500,113813011087535),(506,124523639479311455545344020),(508,1085491219147604166),(517,1540279456911474758),(518,1540279456911474710),(519,126458200178759),(520,1540278906820018198),(522,626464157735001993102588837936),(523,4722803379867558158358),(524,9150670557827942711496),(525,128657693171867),(539,1837521980254421017),(542,9335174030110903509197),(548,119311441690777),(551,136903762043084),(552,3481903),(556,136903761952921),(558,132502963167313),(560,14832836817),(565,190221686292554),(566,190221686292506),(567,190221686226970),(568,129755929460842),(569,190221015138330),(584,139103053611165),(586,1139540462124204220),(587,138553297805468),(588,114363102224523),(589,7140032177226189398194074076061783),(590,1585333595798102089),(591,441401147832811542),(592,12765561273608269152262),(593,38689574294818503111663663),(594,70729798237272470224715911),(598,4464548965584940433470),(599,3579082729299496067097),(600,1585337444088905816),(601,1585337444088905808),(602,1585337444088873040),(622,8892380109248801398926),(625,15235342503),(631,13208413748962376736809),(632,1062978718233125003),(634,7627077366491404415415201427030088),(645,1117024664621293736),(647,126035239624321693385457746),(648,3099395317538511470598),(659,1062978720112394410),(669,113643749955257344492765209),(670,33853944816841031007174696),(671,61147003124512628533347499552801423432),(680,1139531665762648237),(681,9335151511563211866284),(682,9298244509318174343337),(683,76171182140359338062487722),(702,1085497266528452713),(703,842270998598467723),(704,123709622509772),(716,102814404690054),(722,1080977169931051089),(723,76473708756678421285077169),(724,138554908582068),(741,188030850367510),(754,8633913992795529773222),(765,76473708761182573218447534),(767,1085484072322023622),(769,138554573062273),(770,28455206974),(774,111225640025575111036100625),(777,4722911482202137542712),(778,563016479780880440),(779,216055242899462),(780,576514084792107070),(781,213308745809960),(782,222652312666118),(783,224851335921670),(784,224853617901608),(785,576511335341735962),(786,4722848418612812308542),(787,563003285238792254),(788,2810167),(789,3547451),(790,1859799),(793,3547409),(794,3318039),(795,3547417),(796,12322861933837510909966),(797,3547421),(798,216057524879400),(799,576493741612023834),(800,220455571390504),(801,123700494590029),(802,626468388938756412872705859722),(803,229255959691314),(804,3186987),(806,17531121683048928624328710),(807,3099408829990284967942),(808,9298244509318241820880),(811,38689426536200734379425806),(812,255041945181199821217651351566),(813,3547439),(815,37783396389402547879116856),(817,74962293200719307437891782),(818,916185040805901156987932467227),(819,297139463299507610567496359983),(820,1121528813870252208),(823,3547447),(824,38991473613737846349578266),(825,68725987016766),(826,3416379),(827,136904298930380),(829,1085496717577986172),(831,28992077886),(832,1121530462130217017),(833,130307833077937),(834,3187015),(835,3948044635120364765226),(836,3252597),(837,218258695880776),(838,3285353),(839,222656742391880),(840,224306009833544),(841,1585384724699553872),(842,3948044635120364806186),(843,111227595520068409375907920),(844,129758144544970),(845,32039412254177976394006534),(846,8634008574435555172495),(847,102814606057614),(850,3481935),(851,3514703),(853,846779546699481258),(854,5111736734802547192873086609973330),(855,3383639),(857,114860719424489438734409757),(859,3514711),(862,36574175471427284195803161),(863,96218677321870),(866,3514715),(868,1824024375511933004),(872,319415129713762427550740922393),(873,576493741612089370),(875,25390357135280415195750406),(877,1058448728716075162),(878,114363102093451),(880,2941263),(881,1139539913509036205),(884,109412615340170),(886,129205167079563),(887,13392912720395093475408),(888,3416427),(890,522471439019425866),(895,63140926257732844179407098236942032968),(896,37480832969660159670714408),(897,12322906983028797079631),(899,8671005660219421343883),(900,3481969),(901,2842959),(902,828762948696924295),(904,3383667),(905,4280113056093288677446),(906,4280131072690821414986),(911,623996742093032377856596467912),(913,205060126621702),(915,563016477834625053),(918,1139539913509298381),(919,3449191),(920,16913399937),(921,13577348635934797389872),(922,36573880323514957748928556),(924,563016480049315900),(925,4722929496601989447742),(926,115154907229775632035151959),(927,76473450457220447221768399),(928,132502963200105),(929,15200693646216236204092),(930,28186771518),(931,4612194984014522073136),(932,4722830402015615115326),(933,38690090862199362336251929),(934,871585959134056320822714302561),(935,1666390692912095282),(936,72846488553454369890590864),(937,8486322008206566809616),(938,842273747041992855),(940,1121528812259319953),(945,614091105937163543278098448591),(949,1711436585998180381),(952,1117015867252736089),(959,4722803380417850482710),(960,7896026203352466571403),(966,75264303254152887746027720),(968,1134992876326314011),(970,69520134529876093897367686),(972,200662080110598),(973,6973711533059496689810),(974,9334894772295631700122),(978,9150548930945954291766),(981,747786514375139103323181146126),(982,8855473083357954695207),(987,113809789468807),(990,118211392782471),(991,76171182131347188388061326),(1010,27717009470),(1028,136351656902713),(1030,95667176218673),(1031,9187564045425740357849),(1032,113813011112078),(1033,9150598489787470610632),(1034,3383655),(1035,11745247375),(1036,9150621011627119288416),(1037,118209513709706),(1038,3449209),(1039,36574286196933771584536624),(1040,100615649910926),(1041,3383599),(1042,9298240005718076661856),(1043,38690090862204860565749816),(1044,1585335795895246865),(1045,16644964481),(1046,13872496542763753201752),(1047,74960116115567355374223382),(1048,27918336062),(1049,1139543212648112304),(1050,576514084523606078),(1051,1585329197751664657),(1052,16107184225),(1053,3481959),(1054,4722848424659320815654),(1055,4464634545523806371902),(1056,139104060407925),(1057,1058448728514674830),(1058,91277699689437103546294314),(1059,28723642430),(1060,4722645736836559159318),(1061,932356185352691847),(1062,113811266068646),(1063,11142315338119512449038),(1064,109714741041508151481532472),(1065,118209782169742),(1066,132506722082992),(1067,316949224232551299505336025136),(1068,139104596893867),(1069,10537345120),(1070,1139543212648366288),(1071,1121528814205984944),(1072,1139543212648317130),(1073,103914385932346),(1074,9297816617319285096494),(1075,3514721),(1076,3449143),(1077,3383643),(1078,4722803382616941281354),(1079,3394534208924291514397),(1080,12802616916633994494044),(1081,8486515703133926711498),(1082,16913465473),(1083,139103322218696),(1084,1062978719843991756),(1085,576493191252230170),(1086,123709286916174),(1087,3449175),(1088,3088727),(1089,4722830383871055749134),(1090,26599578134329822517215302),(1091,3800425643785434251278),(1092,38690090731581227435180057),(1093,3416445),(1094,113811266068650),(1095,213310893555784),(1096,9799065678),(1097,1058448728581857446),(1098,1630431721794396263),(1099,102816082477195),(1100,12215238719),(1101,100065155334207),(1102,102814740201606),(1103,12550627462),(1104,1062978718233223343),(1105,113811198787734),(1106,1414163272303042586),(1107,12987084341976316436560),(1108,3383631),(1109,2892111),(1110,29319698108434588064948238),(1111,3416411),(1112,3247018815225405685786),(1113,414379550068752410),(1114,968376735967191175),(1115,123624987840968476690931730),(1116,1058467422225785007),(1117,16644833409),(1118,113643749955257346237980728),(1119,31435871735624144177905702),(1120,1187936),(1121,1121528814205796521),(1122,1040432130981970062),(1123,13208413754460270542886),(1124,114363102478471),(1125,1053965465020031072),(1126,12322888955985366491143),(1127,932347939015483531),(1128,72846267097939447437975686),(1129,134702658117778),(1130,1085489020795486384),(1131,138553498763357),(1132,129206173802669),(1134,76473708761179823231574216),(1135,127007553347719),(1136,3449203),(1137,10469777501),(1138,8634008580482332213386),(1139,27717009467),(1140,827016490278240978391219650574),(1141,38690238458675448379015228),(1142,102265051635847),(1143,833263249520951440),(1144,1253472),(1145,932356183876026503),(1146,4722911475605067776056),(1147,74961665795205130460053562),(1148,14429642890),(1149,576524530555174974),(1150,32342344698860637201317905),(1151,8633918497494601515146),(1152,3800425643785434251290),(1153,1085491219147604103),(1154,1918659564040838266886),(1155,13872528070708245995576),(1156,3416435),(1157,8053899350),(1158,576514084792041534),(1159,213856219643910),(1160,8486466158039661658246),(1161,121510599155912),(1162,936862532081139847),(1163,1666400589724663858),(1164,7708172342585058639872488351555610),(1165,1396148323836420118),(1166,103916064104594),(1167,93695551328666912121282582),(1168,132505379938511),(1169,1080963428250878096),(1170,8486466158589753508040),(1171,13208332681418425950255),(1172,1121520017039089872),(1173,129207784136843),(1174,129207784038539),(1175,4722848401019082522671),(1176,1139543212648317098),(1177,2039894),(1178,576514083986563101),(1179,1058448728581857422),(1180,3579028678956000976922),(1181,1139514622124327080),(1182,139102985822269),(1183,1139544862318485724),(1184,123153356161078),(1185,2040035),(1186,1859767),(1187,136355885293748),(1188,3481963),(1189,139104060407989),(1190,130303873360014),(1191,103915594293390),(1192,130307229155533),(1193,13208413754460270772294),(1194,129207784259659),(1195,8633913992245169840270),(1196,1139547061006074068),(1197,1396148323836420134),(1198,1612347497383510054),(1199,1085481323139809415),(1200,1053956675907190982),(1201,4722848424659589251114),(1202,1085497268072218825),(1203,1044962122311188519),(1204,842269349196808334),(1205,1085491220020134095),(1206,13892731023),(1207,8671005660219488985293),(1208,127557308907632),(1209,71032878418060948539039944),(1210,4722645732437975711782),(1211,138548934877277),(1212,136349642858551),(1213,120958896537709),(1214,1121528814205984976),(1215,1612380482799722594),(1216,9298244509316563935374),(1217,576493741612130330),(1218,85770296074299),(1219,9335151511563212128460),(1220,114363102478511),(1221,103366643826845),(1222,1053937981860438159),(1223,1508765255978467402),(1224,184175983083602),(1225,316949224343209239352386969626),(1226,851283145454321821),(1227,27808319472989616575340558),(1228,1540297598852866070),(1229,27808540869951695685369878),(1230,1008891537675518010),(1231,846779546498138282),(1232,264950604278852041717978906703),(1233,69521130771167260804972683),(1234,579425459516329135913662243016),(1235,70730646913614396473835720),(1236,1558366972944015389),(1237,12282159242),(1238,128454788449576875115470928),(1239,129207784521837),(1240,1139544860908806301),(1241,12618009843415447429145),(1242,1499256),(1243,38690238436166247341850686),(1244,198463056855046),(1245,229255959822418),(1246,3579064712151066451994),(1247,9335137998015013961932),(1248,3984978661712146915407),(1249,102816485294234),(1250,76473745650166570851860680),(1251,1139543212648267957),(1252,3039579),(1253,128457260727661745998151750),(1254,1062978719844114637),(1255,215426957192795951850089234442),(1256,4722875442959758254142),(1257,1139547061006074073),(1258,12655042961845294792792),(1259,8265069165717538734161),(1260,132506990485703),(1261,132506990485680),(1262,103375480398456633684475911),(1263,23287824446),(1264,9187564039927175438539),(1265,4722848412015541075982),(1266,76473192009122789901680778),(1267,132506990739537),(1268,6899902037117254189202),(1269,842273197286178962),(1270,1139543211440201929),(1271,616566986052578245781808038088),(1272,96768432914478),(1273,1540287703315832911),(1274,9335137998013806002377),(1275,1139514622124392616),(1276,792726998207307791),(1277,1139544862318362829),(1278,1085496717980852429),(1279,1139539913106481325),(1280,1139547609687875765),(1281,17531343052985563827470346),(1282,1843228),(1283,1585329197751697487),(1284,797232803033186448),(1285,9335137998015416770772),(1286,123709823844433),(1287,31435871780660140250316814),(1288,9298194954321929101383),(1290,1139544862318100653),(1291,8486479672687237652682),(1292,1612347497450889286),(1293,72846451650959024357777614),(1294,112443752373287389384835154),(1295,76473708756678421285118124),(1296,1666400588180938805),(1297,9335169523212338495688),(1298,75264635367615354770301112),(1299,9298240006267967250602),(1300,8597218666330316988586),(1301,827014676889547567651753648142),(1302,1139543212648243404),(1303,1085495067505270953),(1304,9298244509318241714379),(1305,11437526291494759424041),(1306,13355924648406880313355),(1307,43524908570837152558473230),(1308,1139543210836074669),(1309,114363102445713),(1310,1139547061341618381),(1311,130306356682952),(1312,8486430115490425069607),(1313,936862535436583047),(1314,188022394642454),(1315,188022394642502),(1316,111225898316026437949849648),(1317,4612231001815283851289),(1318,3394592767815082098710),(1319,414378999440523286),(1320,1085463729074946187),(1321,1139547610761887961),(1322,32342566118349514568499279),(1323,9335151512112900833489),(1324,2974031),(1325,132503232192687),(1326,8892375600151817486536),(1327,1013407234615771304),(1328,1121520016837714127),(1329,9187582063123053093072),(1330,76473745654662473696542925),(1331,1121528813467541680),(1332,9335043396581362917522),(1333,1058449279075868826),(1334,72846451542859436610936974),(1335,4722848400468722704410),(1336,113811735830591),(1337,8486322025257252274310),(1338,1058459174680584367),(1339,1085463728604979342),(1340,114363102445743),(1341,1843224),(1342,1058470171071824010),(1343,83571004612695),(1344,109413622153383),(1345,12618581870388051640342),(1346,1187864),(1347,103366643761299),(1349,968388282986668167),(1350,1634898480936575074),(1351,797222905616375946),(1354,15975159617400802197518),(1355,1135011021960085660),(1356,98416425255046),(1357,114852675792886373519163437),(1358,842273197621723275),(1359,134705208270977),(1360,91277699689437103546294286),(1362,1666395639640449079),(1364,76171182131347188388020378),(1365,14020102025499160445020),(1366,963870386017198219),(1367,103916064104599),(1368,8486511180284925698087),(1369,131951059410991),(1370,103366643572779),(1371,1049465171377447046),(1372,1035947225669755014),(1373,129207784546474),(1374,12322888959833724805134),(1376,1085496717980573866),(1377,76170628643448889009602715),(1378,12322934001327489499150),(1381,132502896590993),(1382,842269349062525062),(1383,103366643761291),(1385,846779546095444141),(1386,1139547061005811892),(1387,12483739711),(1389,126458199138375),(1390,96217066496138),(1391,32342344757416230731784206),(1393,1753171),(1394,9335137998015349260457),(1396,579425459516324627911827079302),(1397,103366039781434),(1398,1504261104783188038),(1399,833262699832221838),(1400,96217603424391),(1401,118209245298823),(1402,118210855911559),(1404,3210107311030276784134),(1405,8670987641421523443850),(1406,1058470170803527855),(1407,1053969871657287846),(1408,8707800048275861135377),(1409,623994626140594960057253593254),(1410,1040445325188653191),(1411,579425459516324614717687545990),(1412,1139547610761617589),(1413,1085491220020134100),(1414,1139544862318485692),(1415,1139547610761887925),(1416,1558304301116940314),(1417,132505379938449),(1419,13355929156955920621615),(1420,1499222),(1421,1008889887535603799),(1422,1396207697665654839),(1423,136345415245849),(1424,1711436585662947388),(1425,2039862),(1426,1135035757279961163),(1427,203417436479538),(1428,36574323054390371930439724),(1429,96768768655499),(1430,12281716825),(1431,1053956125748215946),(1433,102814404690059),(1436,84122774159498),(1437,1121528814205788361),(1438,100065357193279),(1439,1053956125547159690),(1440,100949106403997718168330257),(1441,1859751),(1442,1630361895557521450),(1443,1612347497450889254),(1444,103366643761309),(1445,7600761199081552486428),(1446,1842038771873669164),(1447,130305752514731),(1448,69521130766643865874161798),(1449,1860043276859138127),(1450,100616522383502),(1451,940873120095325175170542043217),(1453,62128850083919),(1455,1058442681200550027),(1456,1914089222441812010),(1458,932345739992227975),(1459,113811198754843),(1460,10067492891),(1461,123709555343453),(1464,1013430876934668495),(1465,1558298802887548957),(1466,112443752373287389384572978),(1468,14314948153214964662301),(1469,13872496542763753201720),(1471,891425031574052344718489354278),(1472,100949475365900790123339790),(1474,9335174032310597722319),(1475,1139543212648169648),(1476,1085495068646301872),(1478,139104060121269),(1480,1139543212648349866),(1481,1139544861981777981),(1482,936862535235256395),(1483,1085495617529675945),(1484,42041724006837904160191692072566751435),(1485,8302025743848468734095),(1486,91276814245717717129969681),(1487,138544975380542),(1488,32039633624114613744893979),(1489,842273747645841542),(1490,9298001285247925452954),(1491,932341891634348167),(1492,96768164479022),(1493,932341341543014539),(1494,788223403010146416),(1495,932341341542989959),(1496,9150233632238566301712),(1498,1139543211641364653),(1499,113259361722383),(1500,4280036471257505914906),(1502,32039633637626512138633243),(1504,103912170799132),(1506,98967926169768),(1507,128105185681579),(1508,13208350699117684908079),(1510,113809789468811),(1511,1058470170803527819),(1514,9298122867041077305433),(1517,8671005660219421614219),(1518,9298167937122211668057),(1519,7674777890848593273003)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521674,get4 s2521674 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521674 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x49c4cb808f06fd 0x104406480f10c9e 0x1b0431d86a510fe 0x109c23686c70d86) (w 0x28341bf408f8862 0x87c53684bc81e3 0x228435f81ff03ba 0xd0c1a487cd036e)) (q (w 0x1f1c0a18a7e81eb 0x14ac4a1862d0fa2 0x10cc4da4127836e 0x49c44c81430eda) (w 0x49c44c85b50f8e 0x49e1a487cd0686 0x38c074827f0019 0x22442078a3684ff))) (q (q (w 0x134004808500e2 0x17459685af0fa2 0x9fc30085b30272 0x9e43e8404d880e) (w 0x1db4216833084f3 0x109e0b5884285df 0x1b0443f808f13e5 0x1f2c20783dd08da)) (q (w 0x742047c7c70f8a 0x16cc3d044318866 0x23c218899b019e 0x1f1c1ee80ff001e) (w 0x1f241d484b2811f 0x1f14047876d0286 0x11b443586cb0c02 0x23e07f87c707ba)))) (q (q (q (w 0x5140a082ef0f91 0x1f1c07f808f0eae 0x1f2c5c087ce811f 0x10c61a487c485df) (w 0x1f2a325c3dd00c1 0x272423948db8982 0x220429d499b8b16 0xf7403087cc9103)) (q (w 0x18457d87cc936b 0x1f1402987b307ba 0x28362c787d280c3 0x22064cc858f1101) (w 0x18458381b714e5 0x101c02987b30f96 0x121c5024a139132 0x284a536c7c9146f))) (q (q (w 0x2cbc2184a7f8b56 0x1f24457887708d6 0xf743bf86b10fa6 0x11d430089991102) (w 0x1f4440484330f9a 0x10c609787830eda 0x10c453fc4c914fd 0x2c0048a7e8863)) (q (w 0x1ecc44c811b0db6 0x118c4a84a7f80a6 0x261c2f982f505f2 0x1dfc10087c90422) (w 0x1e743c1858d02d2 0x284c3e988630e96 0x10cc264888107ba 0x180453f87d11012))))) (q (q (q (q (w 0x1e840058009080e 0x46c44c86db0eda 0x2421880530f66 0x46c44c86db0016) (w 0x29b2218c0530f66 0x10c4160486388f6 0x38c05780d7026e 0x31402987b30236)) (q (w 0x292c0e887ca8863 0x1db43d087cd0c96 0x9c59f87c501b6 0x254644c8431001a) (w 0x1b0443f899903a1 0xf74325846b0f96 0xd2406d876d018a 0x340138b3f0f8a))) (q (q (w 0x284e3e688990862 0x54c3ce82d914d1 0x1f2c4b484e70312 0x2cf444c84c90c96) (w 0x11d402987b30f9a 0x1f144a887d31426 0x340128027167e 0x2a7409984311132)) (q (w 0x14c3d981331132 0x29ac48e86da804b 0x1ecc44c8133004a 0x26d2012c43100a6) (w 0x14c3d9802504fe 0x1e762d987ca84ff 0x9fe01287c504fe 0x101c13f85b31221)))) (q (q (q (w 0x9fe09b802501d2 0x14c3d9889f0ea9 0x3a4006827f00a2 0x1362012c431004a) (w 0x18e2132c58b04ca 0x18041d484b31156 0x1f2451187d284ff 0x1b2c235869310c6)) (q (w 0xe0435088a9115e 0x10c62dc83dd080e 0x1f3c3e488131615 0xbe421883ab0752) (w 0x12c1ab835b05ea 0x16e401284070272 0x23a218c34306f6 0x1f2451187d310c6))) (q (q (w 0xbd417c86a50c72 0xd5c1ad87830d86 0x47444f811508e6 0x14c3d9843101fe) (w 0xdec2dc83dd080e 0xca4288435b8686 0x26640498885019a 0x40c24284810866)) (q (w 0x1e0c3b681070246 0x1a4c3e4813f0286 0x21fc365846b08e6 0x1a8c4548633115e) (w 0x101c1c086a90d42 0x41c239409387ba 0x1ac431b88af005a 0x202406789990d72)))))) (q (q (q (q (q (w 0x1db42dc83dd0f42 0x1e0c44387cb0b66 0x12f409f81430842 0xe6c1cf83a90f92) (w 0x218c555402d8126 0x180429685430fa6 0x148c4a288988127 0x222c194c0931142)) (q (w 0x12f42108a470d62 0xeac1d487cf0f92 0xd243e6839b06fa 0x1eca1cfc0530f66) (w 0x210a194c0530652 0x226427086db026a 0x131c2c585b30442 0x2d4c3824431897e))) (q (q (w 0x20342d985690f96 0x148c0db852d1132 0x14c3d986010a56 0x9f613e8abc8c6f) (w 0x14c3d984310c6d 0x10cc19487cf07ba 0x222c48481430eda 0xe7c1a487cd011a)) (q (w 0x1db2046c35b005a 0x1e0c327813b0192 0x1622194c47d08ee 0x241c2c88661047e) (w 0x1804029864f0c3a 0xca4236434b8696 0x2074522834b013e 0x1b3c17f83050d5e)))) (q (q (q (w 0x10ac34988ad0d96 0xf74203808d0f92 0x22bc1ad802d073e 0x33c4cc408d9212) (w 0x1f240a1809f8eda 0x16cc20387a10d26 0x1a843588383081e 0xb41cf808d0d9a)) (q (w 0xb61bd840706b6 0x207452382ff0695 0x1b2c36786af0e22 0x40c066886d0962) (w 0x1e0c3bf833108fa 0x4f43e4876d1636 0xf7430081450282 0x131c5998060811b))) (q (q (w 0x9402987b30f96 0x5bc2cc40cd86f6 0x14c2cc87b285ff 0x25ec28c4305804a) (w 0x1b0c047894910c6 0x45415c80ab0f06 0x14c3d9813901fe 0x1f341ee8025080e)) (q (w 0x1f341a48305032e 0x33417f88430406 0xb402e8bb70f26 0x1ecc1bd808d0eae) (w 0x2cfa016c02500a6 0x22417f83171086 0x10ac4de42ff912e 0x101c53885b68653))))) (q (q (q (q (w 0x94451889f05fe 0xcc62dc80530f66 0xd2e29189d31735 0x24c3e78ab3103d) (w 0x24e29686010e7a 0x215c32d828503d9 0x2acc34b84eb0e1e 0x12f42a1839b0f9e)) (q (w 0xd2c296851f10e6 0xb140b98197174a 0x8dc34e81190866 0x2244042807f0eda) (w 0x50c0a2813f00ba 0x14c3d986010272 0x1f142dc8025080e 0x16cc3e589450f26))) (q (q (w 0xd0c23941ed9132 0x1c1415c886b0a56 0x2acc2758565082a 0x180429685430f9e) (w 0xd2e07f80530f66 0x14944a582b915a9 0x16e402987b30696 0xe6c4d687168697)) (q (w 0x25ac25e85850f9e 0x16e42f989d30b1a 0x20544bf828286b7 0x10543828285056e) (w 0x13ac406856510ae 0x1f3c12f8902856f 0x13041ad852d056e 0x18041a587cd165e)))) (q (q (q (w 0x25143c985b907ba 0x47444c85b30f96 0x940a2811b1122 0x227c0a1876d0866) (w 0x14c3d9833103da 0x264a12fc02d0f8a 0x97c3e9858f10c6 0x3fc0a1876d0866)) (q (w 0x18042d987cb03da 0xb43e283311132 0x454194878283db 0x1ecc042813901fe) (w 0x32a12fc02500a6 0x7b43e4825f0b66 0xb43e283311132 0xb61ee86010b72))) (q (q (w 0x23a0f6c5af1131 0x227c047c40706f6 0x14c3d981150f06 0x9a44ae87cc84bf) (w 0xd0c3d08a4f1086 0x26242d782fd0052 0x1f2c453839b14f2 0x1b2c12f87c505fe)) (q (w 0x11b4361886b1076 0x45440b878308fa 0x180407f811b113e 0xf7401280530f66) (w 0x18212fc1ed0f92 0x1f2c26380cd00fa 0x228c2d580618f8a 0x1f4401281ed04be))))))) (q (q (q (q (q (q (w 0x242413240cd805a 0x104435a86b11076 0x1f3447284c105fa 0x1ecc012889707ba) (w 0x87a132c08900a6 0x1afc4a6867712d6 0x6dc2928abb126e 0x16bc3d080cf04ca)) (q (w 0x18404481430eda 0x5142d587cb098e 0x1f4406680530f66 0x30c05c40cd805a) (w 0x3340f6426587ce 0x2f02016c02d0fa2 0x336029886308fa 0x2e940a1848b04c9))) (q (q (w 0x8dc09781730f92 0x21444881190196 0x1ecc300837b00fe 0x16bc016840700a6) (w 0x78c01281390b66 0x164436b41ed834e 0x1db404988b30062 0x50c093800f0f06)) (q (w 0x148c3e4808b027e 0x1d5c1a1804d125a 0x192c04689970f9a 0x1740f687c5081e) (w 0x4e43e887cb03c6 0x16bc4a285b3034e 0x101c02987b307ba 0xc60168475004a)))) (q (q (q (w 0x940188af11131 0x50c43f809e809b 0x2b7c23587c90d82 0x1e8401684750692) (w 0x1f14046875707ba 0x9401888991146 0x23642f882e6811b 0x8d409783571142)) (q (w 0x22e454e800d14d6 0x17404687cd0db6 0x1ecc016804d060a 0x226401288a300a6) (w 0x228c03081d10062 0x9601280311132 0x227c0168475011d 0x1ecc01281150f06))) (q (q (w 0x97c13c403180a6 0x3fc01684750f92 0x2c8c3e8404d804a 0x291c2088433019e) (w 0x50c3b6839705fa 0x1f14448804d0972 0x11b4360887f0062 0x9407f811b07ba)) (q (w 0x14c3d9802d08ea 0xb625c8396804b 0xc618a8135072d 0x1efc35f89ff043d) (w 0x22641ac81b7126e 0xefc2da862d0732 0xc540168031076e 0x1ecc44f811d0f8a))))) (q (q (q (q (w 0x4d401287c700a6 0x90c501404d828a 0x162c2c2805f0392 0xe0427781130a2a) (w 0x1a9441d894911c2 0x2ac26086c30d82 0xbb457d80f50f9a 0xf4c3d088990fa2)) (q (w 0x1f2c2da862d0b5a 0x12e425d85b1083e 0x3ac08e80ff0736 0x1f1c02987b3113e) (w 0x5143ab8135004a 0x2ca202fc04d06f6 0x14542e489070392 0x252440e82630226))) (q (q (w 0x180436186c10d8a 0x1bba030c7cd0982 0x1f3c28a83ab09d6 0x1f4c4ac854d0a5a) (w 0x13040308b1110c6 0x16043e6835d0692 0x2bec3e58421088a 0x180431685b1097a)) (q (w 0x5143ab811d01fe 0x14c3d9804d06f6 0x20243e888990f42 0x943e3805f1252) (w 0x87420f405f8286 0x16d4075805f096e 0x1ecc01287c7113e 0x1b84576405f80a6)))) (q (q (q (w 0x44a030c3ab12a6 0x6340cb80f114b2 0x5140a182010406 0xc643e582fd06f6) (w 0xa442187cd0692 0x16d444c813500be 0x1ecc01287c7113e 0x80a046c04d00a6)) (q (w 0x2c443618949112a 0x210c3e6808d08ea 0x17c18c80290f96 0x1341bd85b51132) (w 0x3fc01287c7026a 0x13602987b3113e 0x276202fc0251631 0x18424b87cf0be2))) (q (q (w 0x12dc20f82fd063e 0x1f440a28757027e 0x2dc041889b0b5a 0x1f342608139167a) (w 0x2a7440d88a315f6 0x18b402f8899009a 0x16c43e580530f66 0x12f2030c0250f8e)) (q (w 0x2362d8841f053e 0x14b43e788510a29 0x1f4430089d301ce 0x23e21087cb0982) (w 0x23c3e988630cbd 0x108422584450976 0x16c41638061011a 0x50c2d688090fa2)))))) (q (q (q (q (q (w 0xd2459e80b70106 0x18b44518afb0f9a 0x2a7440d81391136 0x943e3804d1132) (w 0x18602f80530f66 0x1f3c20f88d50bed 0xe6c1d582fd0fa6 0xe041c2858d0b1e)) (q (w 0x1bdc47086a70b0e 0x65c0fb81130de6 0xd242608061150e 0x226c57d80b70f9a) (w 0x4e4451805d167a 0x5143ab82211036 0x1ecc0268a9d0c5a 0x1f2c02f889900a6))) (q (q (w 0x1f1c2d687d10b62 0x2e459e4061804a 0x23e43e3408f8272 0x11140464093804a) (w 0x9645d280c30916 0xb040a1813f011e 0x226409c80831146 0x104c5b5846a811b)) (q (w 0xe04046839b07a6 0xd2437b86a70d8a 0x228c02e889b0226 0x65c3e680930272) (w 0x1f2c03082c50db6 0x1f1c02685b1153a 0x226402987b3004a 0x4cc54e404d80be)))) (q (q (q (w 0x226402987b31036 0x18601287c701da 0x2363e6862d15f5 0x2bec047c3490f99) (w 0x16c426388a3112e 0x1f1c09c88991136 0x1ecc02f8061004a 0x2ad4089409f80a6)) (q (w 0x1a843788afb019a 0x131c04f827f0702 0x1d5c1d485b10f96 0x17459e889b00ee) (w 0x1343e481391146 0x18402f8899112e 0x14c3d980250f8e 0x1d5c1d38bac813f))) (q (q (w 0x1f241a488fd1272 0x3fc02f8899009a 0x4543c182bb026a 0x2de02987b3013e) (w 0x2bec4218171098d 0x225c1bd80b70f9a 0x4d4030805f1132 0x18602987b3013e)) (q (w 0xfa41cd83431271 0x1f1418a8031016f 0x227c08a878300c2 0x17c44c809f01fe) (w 0x14c3d980250f8e 0x1e0a02fc04d0f92 0x45418a8031016e 0x14c3d980ff113e))))) (q (q (q (q (w 0x16d444c804d0f92 0x522018c0250f8e 0x76404d815305ae 0x2eac4678313057a) (w 0x4e406f8093036a 0x1ecc3e2889b0062 0x16d444c804d00a6 0xc601287c700be)) (q (w 0x180408780cd0581 0x1f34018804d0f92 0x17c2da88990db6 0x1f1c09e87570242) (w 0x18602987b3004a 0x17403b829b0ead 0x1f34018804d0f92 0x226403087830db6))) (q (q (w 0x943e3805f0b6a 0x24a030c0530f66 0x1ecc03081390afe 0x17c2da889900a6) (w 0x2b2a02fc0250f8e 0x16c43e787cb112a 0x24e436183a71292 0x23f41a48b110eae)) (q (w 0xdec2da88990a1a 0x943e380ff0062 0x17c08a878308fa 0x1343e480530f66) (w 0xdec02f811d011a 0x1f1c2da88990062 0x9602987b3004a 0x1f2a018c3dd0c45)))) (q (q (q (w 0x2e5c505404d8226 0x17e1ee847280a7 0x2682030c2530bed 0x4fc07c408d8982) (w 0x21d44f087308127 0x16ac492409f81f2 0x116c226809f016f 0x3e443a8677078a)) (q (w 0x148c402409f8e62 0x131c27486ad0982 0x25f42ba83dd0ffe 0x11343e3842106ee) (w 0x1cc443a8677078a 0x22fa061c09f01f2 0x10c101815507ba 0x26402c821900fa))) (q (q (w 0xde4274850103b6 0x1f1c21085750af2 0x21d433b83c5089a 0x2012021c0f90e62) (w 0x10c29685451382 0x1f1c21087ff1422 0x27c3e28093089a 0x1cc443a86770186)) (q (w 0x10e43a85ab01f2 0xe402cc7990a81 0x277428a851b0392 0x1b7c35386b70de2) (w 0x134c50783e10dca 0x13042ba84e90d5a 0xd742108559100a 0x28443ff83430f8a)))))))) (q (q (q (q (q (q (q (w 0xf14021837112fa 0x11343e387310cee 0xe604f80f910ea 0x1e443e181450ea1) (w 0x1ffc26380391202 0x10c1a1837112fa 0x1084049809f0f8a 0x19dc1e2844d0f8e)) (q (w 0xe607c873110ea 0x22bc1ee8a3708d5 0x25cc3e289f30d62 0x1f2c210845b08aa) (w 0x1cc401c880f09f2 0x3e443a844d0f8e 0x10c1a185228087 0x203c2a284f9098e))) (q (q (w 0x3e439888750cee 0x1f142d588728087 0x24e22683430692 0x291404cc0cf1645) (w 0x1f1c22f876d0842 0x27e07c8875089a 0x1ac4457809308d5 0xe43e68a37013e)) (q (w 0x11343e383dd0086 0x289201cc0f910ea 0x10e0a7818b0b52 0x25c049c1f71411) (w 0x86204fc3950a56 0x77404bc0970112 0x2e2432880430aea 0xe41df887512d6)))) (q (q (q (w 0x297a061c0f90e62 0x30c1cb8a810406 0x16bc021809f0a3e 0x2e242ba865103ba) (w 0x25ac2d584c7077e 0x3e443a87310072 0x27e0a280f88087 0x293c0a180990ed9)) (q (w 0x24941a1847505fa 0xefc01c896b0b56 0x1f1c02184ff01f2 0x2b0204cc73110ea) (w 0x131c04482191412 0xe5c43a87310b56 0xd64280809f0132 0xefc492836f1346))) (q (q (w 0x21d402184ff0b56 0xe439880f912d6 0x33c1c68270813f 0x1db43c987a102be) (w 0x50c04481350b5e 0x21d42d587cb0c02 0x2641cb40c381f2 0x27c2bc851f0186)) (q (w 0x11ac1ac86c70cde 0xd0c4d1836f07ba 0x16ac02184ff124a 0x1cc41df896b08ea) (w 0x1f1c01c80f910ea 0x2661b783568087 0x27e07c80cf14f5 0x1b1c31588a51645))))) (q (q (q (q (w 0x1e0c08482d3059e 0x30e43a83dd0fa6 0x51432d8bb703e5 0x57c04f84110d72) (w 0x16ac3e583030c02 0x1f1c1ee80430f8a 0x16bc3d080f910ea 0x2bec2958793032e)) (q (w 0x11d404c80c30f66 0x12f402185ab098e 0x3e443a87c70072 0x2f3c06187b2819b) (w 0x2c8c04f8a4f0686 0xc0c2638475019a 0x3e425e85ab0f96 0x10c3e288750072))) (q (q (w 0x30e07c813f0f8e 0x13a41ee808d0f99 0x10c3e287c70ca2 0x12f42d587cb08ea) (w 0x21d4398803901f2 0x27c59140398186 0x30e351887f0822 0x21d43e58303157a)) (q (w 0xe6c02187c50f8e 0x7c43c940cd80ba 0x21d42d580cc81cf 0x3363e383dd0072) (w 0x2a94142858d1449 0x1ac433789091236 0x286c1ee84110d72 0x16ac26380390086)))) (q (q (q (w 0x16bc3d0809f0e62 0x43e3e380f910ea 0x1e4c3528bb71579 0x15c420889370d6a) (w 0x10c3e2887907ba 0xe41e283cd0736 0x16ac26387cb019a 0x16bc3d0809f0e62)) (q (w 0x1ecc3e380f910ea 0x16ac43a409f821e 0x1f1c04f83030f96 0x2bb204fc0430f8a) (w 0x1f1c43a83dd0186 0xe41cd80430f8a 0x1f2a01cc09f0f9a 0xe4181809f8b56))) (q (q (w 0x10c3e287c710ea 0x10e0a182a48073 0xe643a85ad0071 0x1f22061c1d902a5) (w 0x199c3d040cd9072 0x86207cc7cb0f9a 0x27dc2fa410f9472 0x17f2090c0391612)) (q (w 0x8640a88a39128e 0x20cc0498524824f 0xe5c331854300a6 0x122c2468877061a) (w 0x20ac1df873f12d6 0x18b42d885ad1176 0x28245c840538072 0x7dc5c840938072)))))) (q (q (q (q (q (w 0x15d428189db0126 0x25944ec8663072e 0x22ec1df896b10ee 0x2862049c0391056) (w 0x20ec43f840b0b82 0x1e0c16986c30d82 0x11d43e687d10f96 0x258418782fd091e)) (q (w 0xe44b58877091a 0x1f1c41588bb077e 0xb0a097c7c707ba 0x4bc3d98171913e) (w 0x258418885f100a6 0x21dc24680930a86 0x22ec1df803912d6 0x7dc597412f9056))) (q (q (w 0x2e2409784990382 0x153c2a18961066e 0x25ac24688770126 0xe445d882b077e) (w 0xd645ef81c08127 0x21f4097c1d30932 0xdec01c848b091a 0x62c5c68152831b)) (q (w 0x15c4490859d0bb6 0x27ba0d3c1d30ae6 0x4bc17a854d06de 0xe40c680cd034e) (w 0x15d42e689fa831b 0x12f409780cd0a9a 0x69c01c41db8072 0x176c2ce887c83db)))) (q (q (q (w 0x87c0fb81890316 0x76c0f680cd02ee 0xdec01c81d3031a 0x3320edc09300a6) (w 0x122c4e241ed90fa 0x3341dd83b703da 0x21620f8c37b0072 0x2d4210ec0390b3a)) (q (w 0x6fc0e180070102 0x8de2808120837f 0x1c5a842438aee 0x213212cc1c1131a) (w 0xd64425891103f6 0x8740df8259119e 0x24842d580530772 0x6fe04981f103b6))) (q (q (w 0x7c62a781d50bf9 0x249210ec84b11a1 0x12642a684ff06b2 0x97e33485790af6) (w 0xe442c898904b1 0x5c4dc426380a6 0x1adc26c817d0822 0x1c5c38c834f1076)) (q (w 0x1fec26085850d0e 0x2d82132c7e91002 0x161438987170ab6 0x9943e687cb0982) (w 0x274131858d15c6 0x2324492800d0646 0x12644b0835905fa 0x123423a81970b72))))) (q (q (q (q (w 0x6fc12f80cd097a 0xe4029809303b6 0x54a0dfc0930b56 0x29320edc2a30542) (w 0x11d43b687a1019e 0x29e44c482fd0686 0x97e3e380cd0286 0xbf43b680cf0821)) (q (w 0x11ac1a1838f0286 0x194c32a88af10fe 0x1f2c3d0815f03d6 0x33423a86010f8e) (w 0x2b8c12f87931566 0x14c25e85ab0b5e 0x97e06681970126 0x159a131c1430ef1))) (q (q (w 0x1c14132c26f0d02 0x7ac32a882310d2 0x18043c9880d02be 0x53c10f884a84d3) (w 0x6dc1e882e51222 0x50c3b680cf04d2 0x1f3c3e587a1027e 0x147c2d785ab0f8e)) (q (w 0x21642fb85f30a5a 0xedc0f6859d0916 0x33412f839b0776 0x65c049805306f6) (w 0x1eca12fc039037e 0x176c280812110de 0x21fc4d9876d03b6 0xd0c1ee846b0d82)))) (q (q (q (w 0x16bc4a187a10a46 0x21dc16387830f92 0x24fc2fa84750922 0xe42a1819710b2) (w 0xbec4be896e83b7 0x76c2ce82799242 0xe42a18b3b0f8e 0x9e659d827883b7)) (q (w 0x97c02981db0125 0x30c24a41bf837e 0x15cc2ed818b171a 0x19c2061c0390d06) (w 0x1e843c182290212 0x130451487930342 0x1f343e585af07ba 0x1f1c2f980390922))) (q (q (w 0x90c3d9857700a6 0x16ac0df80390b3a 0xee417d859d0186 0x76e04983bd0072) (w 0x1e843b6847d095d 0x97e16f87c90f06 0xa8c3c980f90f66 0xa141298153054e)) (q (w 0x153c2b685db0b5e 0x15640df85b903b6 0x167402987c70736 0xef41dc82fb0b56) (w 0x76e1df80390126 0x16bc07c86ab0f65 0x125207cc2850b72 0x1e4a13fc5db0ada))))))) (q (q (q (q (q (q (w 0x15642d780f902ea 0x6fc06181db04fe 0xee417d85ab0b3a 0x2e4401c8093077a) (w 0x6fc04980390b56 0x76e2808a2e8187 0x15ec2a684ff134d 0xa6e5c385790cd2)) (q (w 0xe451c825302a5 0x15bc2ec85f4853f 0x22410142a58536 0x8644b085af1502) (w 0x21742ba854f0a9a 0xa6c0df829f054a 0x30c0ed803900a6 0x22453942a58126))) (q (q (w 0xa9e2d583110b5e 0x196c0f5815f0f41 0x1e4c0d0806d0df2 0x54c3e687cb0422) (w 0x167c2f6899f0f66 0x15bc2ed85af0b56 0x1804296854f0a86 0x54a0f5c039040a)) (q (w 0xe42fc894b1472 0x24c41ac836f056f 0x249426385011346 0x7ac59d897d0aea) (w 0xe4061829b054a 0x30e0df809300a6 0x16c02080450729 0x176c12d85eb03c2)))) (q (q (q (w 0x12344b08877066e 0xf92020c4bd091e 0x6fc0bb80410b5e 0xe404980c3019a) (w 0x258415388768083 0x12f424681bf0082 0xe404980c3019a 0x152c4a185248083)) (q (w 0xe404981bf0082 0x2a944e482d28083 0x16344cf87a10f66 0x14142ed85af04b6) (w 0x54c3e3878310ee 0x123c23a81bf0082 0x12f401c809315c6 0x10602980c3019a))) (q (q (w 0x22343c9880d1541 0x1f2c23586c70cb6 0x17430087cf0f42 0x141c1a18337072e) (w 0x176c2d785ab0676 0x53c0a8859f043e 0x24c0298ae30082 0xe425e8475037e)) (q (w 0x247a020c0c3019a 0x262435c87930cde 0x1f2c57183430822 0x33c17e830f149e) (w 0x6440c9876d0682 0x11d404986010546 0x14c3e38041050a 0x33425e803910ee))))) (q (q (q (q (w 0x26a4575405b8186 0xe4066848f0f06 0x57c137866d0d8a 0x18043e581750f26) (w 0x1f1c0208285037e 0x30c06684bd00a6 0x1db406785ab0f42 0x87c12682530542)) (q (w 0x24c3d0805b02a6 0x30c02987c70082 0xa6414e815280b7 0x16e020809300b6) (w 0x33402185af0125 0x5340a880410186 0xd0c02f404180b6 0x30c09f80cc8087))) (q (q (w 0x1ecc55782c480b7 0x53607f81090272 0x1e4c406815f04c9 0x1ecc50081530d7e) (w 0x19bc3158709114a 0x53423986c70d86 0xf740a1876d019e 0x152c16383430712)) (q (w 0x1e843e5852b0a5a 0x250c4c385f30bee 0x6fc30085af0b56 0x122c049859d0736) (w 0x1041db81ed0072 0x14c3e380cd06f6 0x16c3c180c30f9e 0x16e06084048083)))) (q (q (q (w 0x24e415845b0199 0x30645d81db053d 0x10401c89ed0125 0x53610187928187) (w 0x15e20bac3dd0da1 0x15341bc8147151e 0x64643b82fb08c6 0x8843d0880902e9)) (q (w 0x4d409b80b90b66 0x100422b87c70eda 0x1fc006819107ee 0x249448180410842) (w 0x30c01c839500a6 0xbea05cc8bb077e 0xefc22a8925087a 0x30c05b80b882eb))) (q (q (w 0x6439140b780a6 0x291c50e810b021a 0x21fc47082b3148a 0x68437c86f30c56) (w 0xe42ee87b300da 0x1f3426087c707ba 0xe412f81918f96 0x1f1c1cd80410842)) (q (w 0x1e4a0c9c2c700a6 0x14b42b88193043a 0x16e42d785f701ee 0xee422c8a2d08c2) (w 0x16ac49083ff07da 0x30c05c8175016e 0x2de01c80530082 0x115450b837b03d9)))))) (q (q (q (q (q (w 0x20ac02080cd00a6 0x2dc41585ab016e 0x13540f38094816f 0x32400c80050246) (w 0x15842ad81a10346 0x2914523847308d6 0x1adc36285150a36 0x1c64319883b1292)) (q (w 0x13041ee871b0e2e 0x2544208584812b 0x1db41b883dd0982 0x1f3c559845f0cee) (w 0xd0c2108039019a 0x244c3ab80530f8e 0x2560618041016e 0x175c280810f0bf9))) (q (q (w 0xee42a6829b0aea 0x2e602080530072 0x268c01c85710be5 0xbec1ff805306b2) (w 0x2dc06189130172 0x14b40c840c98082 0x54c28080c90aee 0xb1c16f82e105c6)) (q (w 0x16e421080390262 0x1c0298047008a 0xbec20083ed06b2 0x30c48981e30172) (w 0x19dc0a48041016e 0x1f2c04a80b908b2 0x30c02080b71226 0x2692022c50d03c6)))) (q (q (q (w 0x22ec41580bf077e 0xe42868045012b 0x11605b80c300a6 0xbec41584550199) (w 0x10401c8353145a 0x2d9a05cc0b70186 0xbf455c88b1004e 0x2fe1ee842114f2)) (q (w 0x1f1c1a180cd14c2 0x1e4c02080b700a6 0x32605c87cd008a 0x14c3e38343017d) (w 0x1143c98041016e 0x29ca05fc0b90f9a 0xd6400380510b5e 0x32405f83b90712))) (q (q (w 0x1f340228793016e 0xe405c80950172 0x11605b80c300a6 0x11404ac5ab1175) (w 0x3260848a04817f 0xe42fb85b30f35 0xf7406488b0821f 0xbf408787c70f66)) (q (w 0x12c02783bf072e 0xd64415800b00a2 0xffc1fe84550172 0x104210805305f2) (w 0x2fc02280b70686 0xe409385788173 0x48e415857509fa 0x48c107894b02a5))))) (q (q (q (q (w 0xdc42bc857509fa 0x118c1df83df1226 0x10402980391056 0x2fc02280b70186) (w 0x10602285ab0172 0x2e6450b4045828a 0x16ac2a1854d089e 0x3343ac8039056e)) (q (w 0x14e02288bb0082 0x176c2b785ad0535 0x2a7c2fb80c100a6 0x1d6415b854f02a6) (w 0x10402288bb019a 0xf0406640538072 0x176a05bc0410786 0x17c42b7818d01f2))) (q (q (w 0x84c3c985590a86 0x8540a98a9f0b56 0x1d6401c80b70536 0x2e645d80cd0082) (w 0x131c1ac81bd1261 0x2c2449289a306de 0x54c2d580b91676 0xe414d82150426)) (q (w 0x3343ac80b700a6 0x22ec2d688bb0082 0x15344f682fa8083 0x14c02083fd0072) (w 0x15d2029c0cd016e 0x33402080530ba6 0x10602280b71176 0x1f12022c6c51621)))) (q (q (q (w 0x272c35a40538082 0xc0c4e089f30a5a 0xe943ae40b78982 0x11cc1f784a90d16) (w 0x8f45ba82ad1622 0x84c107868902a6 0x6842a087930dfa 0x24245768b45033a)) (q (w 0x1b7c35386c50de2 0xe42ee84d30dca 0x3342ac88bb0b72 0x2e626080530692) (w 0x2fe1f1822d1335 0x1660d2819d00b1 0x3061598b931621 0x1be437b862b0d8a))) (q (q (w 0x177405f8059168a 0xfcc2c240c38692 0xf64379869511c2 0x243c02c888f168a) (w 0xc1c061810d0216 0xe42ee80b90602 0x130402980cd0ab2 0x28741f9871480b3)) (q (w 0x145437988e108ca 0x4340d280c08173 0x2fe08580be8183 0xf6423980b908d5) (w 0x2fc30f87250d22 0x134c00d83010182 0x18ac39786c509aa 0x145437c86f30dee))))))))) (q (q (q (q (q (q (q (q (w 0x13a42eb850100b2 0xd742a685790aea 0x130405b87c7089e 0x33421080390bba) (w 0x14c1a488bb0b72 0x1a6200dc7cb0f9a 0x28b42a18a6506de 0x33445d80390036)) (q (w 0x230c2eb81208037 0x22ec01c854310ba 0x175c11b4059819a 0x2de06688bb0aea) (w 0x1f1c02984211381 0x14b42a6844f017f 0x1ecc02c87cd016e 0x22ec01c87cb0036))) (q (q (w 0x6e45d85ab019a 0x294a02cc041176d 0x33401c84610ae2 0x1f2a05bc01b1176) (w 0x33445d885f04fa 0x27a060c39b00a6 0xf1c51687cd017e 0x1f1c060852d0072)) (q (w 0x2dc45d8b13088e 0x2fe00d80cd0842 0x3062fe85d710a9 0x6841c08a590a35) (w 0x5943e684c10692 0x14c06680390f66 0xb7c0a440c383c6 0x1f1c22980c10186)))) (q (q (q (w 0x217c3e584c704fa 0x2dc05f83cf06ea 0x22ec21080410072 0x11841cd8053019a) (w 0x27a05bc01b0672 0x14c210852d1382 0x28b43e684470f8e 0x33400d8b13078e)) (q (w 0x2c4c07b80391176 0x2fe06680390036 0x54a02cc0b700b2 0xe41078211161e) (w 0x135205bc0cd1176 0x1740aa83810dc2 0x7c44a780c383fa 0x30e06181fe81f3))) (q (q (w 0x70c5a28a8d1655 0xd2407c80c3032e 0x24fc12187cd0982 0x3042bb84e90bae) (w 0xdd404a87cb016e 0x1643c980bf079e 0x6c1cd84610672 0xe445d80cd00a6)) (q (w 0x16625d801b8082 0x2de3b680cf0f41 0x43c27380090639 0x65c27e857b030a) (w 0x270428c81530f96 0x17dc296854f05b2 0x3fc06487b313a6 0x1ac44a488af08e6))))) (q (q (q (q (w 0xffc17b84210d6a 0x1f34029834900b2 0x11143e383dd0992 0x1041fe82f9145a) (w 0x2fe00d84550072 0x115c52285b3016d 0x14c05f89f30f96 0x6c21084450f8e)) (q (w 0x274c23a846a817f 0xf74358852d115e 0x1f1c1a489f31382 0x108401c85810f96) (w 0x1f3402087c50036 0x30e2468a3c8183 0x1ae4337826f0f41 0x55440480b7148a))) (q (q (w 0xcd43e384e70b66 0x16041ef84c9067a 0x30c51680c105f6 0x2fc21080390c02) (w 0x6c33b80bf8036 0x3e60e487008183 0xe4060848d14c9 0x16600d80bf00b2)) (q (w 0x2fe02c85ab1055 0x1084020840f1109 0x6c415844d0f8e 0x1932060c34900b2) (w 0x19940e48013014a 0x136401b849f0a36 0x23a426083031382 0x252441d86a50ff6)))) (q (q (q (w 0x22bc23989090d6a 0xd241ee840d0d62 0x15844e087ca8027 0x10405f80c10026) (w 0x1f1c1ee81e30842 0x16400d882b089a 0x240402e8b688027 0x4c062809f110e)) (q (w 0x20ac22687c70842 0x4e1a480590036 0x10840208bb7110d 0x6c415844d0f8e) (w 0x1f2c00987930692 0x6c0a28059017e 0x12342a48a528027 0x20ac22a82fb0072))) (q (q (w 0x14c00987cd0126 0x26a2009c01b00b2 0x104200dc7b3115e 0x16b4415405987ba) (w 0x1c0c26089908127 0x8a415a40bf87ba 0x3d40cb87b30212 0x2edc3e687930a56)) (q (w 0x2af41bf8aed00ba 0x1ae435a862b0d4a 0x50c3c180b70822 0x1f3c3ab83ab027e) (w 0x1f2c2d787a11286 0xf7402085ab081e 0x20ac00980cd028a 0x6a060c0930f8e)))))) (q (q (q (q (q (w 0x104413486b1036e 0x1e0c3e7882b0026 0x65c01c80cd091e 0x6c0a180b68037) (w 0x148c295852d0bd6 0x30423a8a550f9a 0x1e843e5840f07ba 0x1f1c2d785ab1286)) (q (w 0xeac41580410126 0xe406681450eae 0x1c2c235401b8f9e 0x24cc18183dd06fe) (w 0x5143ab83ab1056 0x33423a83430f9e 0x24e415809f0036 0x13c2d785ad0f01))) (q (q (w 0xdb40a183570096 0x10400d8093097a 0x6e066882b0026 0x2c42049c4850a21) (w 0x88c380409f88ea 0x14542c384ef0392 0x1cbc588811306c2 0x1a8c45786f11212)) (q (w 0x17cc078858d0d42 0x4c02080390bba 0x13041a4801b0ab2 0x272c36140c18f9a) (w 0x11d443b8b110792 0x130400d80390182 0x90416a40c18f9a 0x9b448d81130392)))) (q (q (q (w 0x19bc4a4836b0252 0x2c4436386c30c76 0x19f43218057090a 0xd430f890f0d22) (w 0x3ac06f800d1012 0xc0420f80c501ca 0x177430082fd060e 0xf8c1ec83d30082)) (q (w 0x1d5c09f87830f42 0xe400988bb028a 0x3c201ac7cd0692 0x1bdc35386c5013e) (w 0xd4060852d0a2a 0x1f443e683490982 0x16c43e585b50f42 0x22ec06189bf0026))) (q (q (w 0x10400d862d0b5a 0xdb43a840358072 0xe42a18523137e 0xd43e340578082) (w 0x65c4f5403587ba 0x9bc33589490a36 0x3454e879302be 0x180406280e501d6)) (q (w 0x14b44c7409f8f42 0xc7c02e89d9070a 0x107c09c82fd15ea 0x15c3e684c1013e) (w 0x16c431688090f96 0x3243d981430b6a 0x10445d87c7028a 0x15e07f801b0026))))) (q (q (q (q (w 0xf7401a84691266 0x8440a9403587a6 0x1a34195817c813f 0x1c844e083030e06) (w 0x11ac2d680b90f8e 0x1cbc35386c508e6 0x130428a86f30dee 0x16e400d85590bba)) (q (w 0x30601c88bb0692 0xdb41b788c3056d 0x10401c8523137e 0x15f438940cd9176) (w 0x16340a9830303b2 0x17e42f9894b0f8e 0x130401a80390b5a 0x1f2c26380cd0f9a))) (q (q (w 0x3ae00d88bb012a 0x17cc3e3858d017d 0x3ac1cd80bf8b5a 0x3343e687cb0072) (w 0x6c45d8095098e 0x1f2c05f803881d7 0x25426380cd0f9a 0x14044f3801b1176)) (q (w 0x2fe00d88bb01d6 0x162c25582671281 0x21fc4708a4709b2 0xc0c52a8a4d1076) (w 0x11ac3e386c30d82 0x130405f84750b5a 0xd406687cd0692 0x25426387cb0b72)))) (q (q (q (w 0x1f3205fc01b1176 0x2fc29685430182 0x6c01c80950f96 0xdc4874095806a) (w 0x2bb41c08307017f 0x11d438e84bd0736 0x11cc23580a50172 0x238435386c50b16)) (q (w 0x130428a86f30dee 0x17743e583490b72 0xd404a85ab0a5a 0x150c3e680390026) (w 0x17ca05cc0390036 0x15d2060c59d0916 0xd2437a40cd8176 0x2e406080cc81d7))) (q (q (w 0x30601c801b012a 0x17ca066c18b02a5 0x3042e684ff10ee 0xe400d80950172) (w 0x1ecc11487a08173 0x54c3e382d90b6a 0x28e42748503011a 0x162c29685f50aea)) (q (w 0xe400d84c10a2a 0x1b0447086c31292 0x23601a834908d6 0x104413782fd12cd) (w 0x18043d08809016e 0x16c43e385b30183 0x21fc04687cb09f6 0x11ac36386c10cde))))))) (q (q (q (q (q (q (w 0x27d43e684c90692 0x10423a88770972 0xe400d8143006a 0x302046c0b9012a) (w 0x1d5a060c86910fe 0x14641c0819713f2 0x16cc06086f30d46 0x2e40a18145006a)) (q (w 0x16c43e340f1812a 0x43e1a480f101eb 0x12089c485111d 0xc0401b80c90126) (w 0x11cc23580a5060e 0x1b142c5837f0702 0x1bcc37b88e10d4e 0x43c3e584c10a2a))) (q (q (w 0x1f34264852d0692 0xe6c2b6857107da 0x12f4585893f0be6 0x6c04a8035011a) (w 0x11ca002c0390026 0xfec1cd870300ae 0x256425e86a50d8a 0x14b423a87170e32)) (q (w 0x130438a80eb0b0a 0x131c4df87cd0692 0xd400980410996 0xe400d80950186) (w 0xde002858d0172 0x1d5c3c980630701 0x15dc06082110d46 0x16cc16e815309fa)))) (q (q (q (w 0xd402b80c90f66 0xe400d8143028a 0x1f341a484c9012a 0x3043e340578172) (w 0xb740a985b109fa 0x1b043d980390b66 0xb1c02b84731772 0x16340a18035092a)) (q (w 0xdc3e585b30f42 0xe6c3e683490992 0x2ec2d183fb0792 0x1404a80b90036) (w 0x15c407840578072 0x1f2c02b852d0ada 0x1f341a484c9006e 0x1f2c07a801b0736))) (q (q (w 0x259443b4057806e 0x1d5a046c4bd0bd6 0x8140cb8793173a 0xd5c57285291142) (w 0x8844ff86ed02a6 0x2dc48d826d0f66 0x196c33785b10f8e 0x26fc25f85850e36)) (q (w 0x2ec02b85a30a86 0x1e84404808d0972 0x180401b87cb0b66 0x50c0a280350082) (w 0x25405c80c30026 0x142c680390036 0x21dc25c89f4800b 0x6e09585f88027))))) (q (q (q (q (w 0x176a01acaef02a5 0x14029403794ae 0x1eec441879e800b 0xf7423640398f56) (w 0x14e36e8bcc8083 0x2adc01388ed1145 0x2c240b281f7072e 0x28e41ac893102a6)) (q (w 0x17d44d1836f0922 0x17342b789250be6 0xa6c4a184ff0a02 0x1e041ac40578b5a) (w 0x17dc04b83950836 0x167c2ed82530542 0x16b414d85af029e 0x15d42a6854f10ba))) (q (q (w 0x114401c408d80ae 0x3430285ed150e 0x1e43c988ef0bb6 0x226c044807f010a) (w 0xe6102800500ba 0x1e4c41886f100d9 0x29cc11c82c51132 0xd64003800b0dba)) (q (w 0x4bc0468039072a 0x15d4296854f0a9a 0x1414d805710ba 0xe62d585ad0b5e) (w 0x15e002890d0f91 0x23628081cb0bb5 0xe6c049c0051219 0x54c16c87c915ae)))) (q (q (q (w 0x17bc04683bf0b5e 0x4244c1408d8be2 0x143d387890f72 0xb8c16e8ad7121a) (w 0x16bc00282c7011a 0x1b2046c39b077e 0x1fc042800d150e 0x25600288310de2)) (q (w 0xd64006811f11e5 0x2f3407d8aac812f 0x244205cc007008e 0x2e41ac80970012) (w 0x14b42d680950d56 0x2e14248849504fe 0xee41de88990f26 0x23426389310b5e))) (q (q (w 0x22342b88494812b 0x2560468095077a 0x239204bc5430929 0x80405c81871502) (w 0x16b45c281a704fe 0xef404b85af0112 0x28542d682588173 0x25404b80b9170a)) (q (w 0x17da046c3bd011a 0x226402b4095970a 0x16bc1cd83bf03c6 0x153c2b8803480af) (w 0xdc12985d10be6 0x1e4a01ac089170a 0x23404a803500ae 0x238c16f806c806f)))))) (q (q (q (q (q (w 0x14b441886f10f92 0x1e4c5c2893f0be6 0x11d404a80351132 0xefc00285af006e) (w 0x21e201ac5ab0072 0x2b4a01bc52306da 0x7542fc4039841e 0x15e2a7893106e6)) (q (w 0x1b62c388e10e89 0x1c1201ac0350f89 0xc2a046c56b0fca 0x121c39c409587ba) (w 0x30635b88468173 0x1542064c6b70821 0x28ac1c040eb85ba 0x3ee323883081e3))) (q (q (w 0x1812087c6a50c09 0x11ec25841218436 0x49e16d89948247 0xc72094c4fd0af5) (w 0x2524302412f8046 0x18243f287428263 0x1f9436541758a5e 0xc00080d482fb)) (q (w 0xe00288828003 0x11ba0c3c0050fc9 0x167c2a9418d88fa 0xccc097419182a2) (w 0x5a4094820109ce 0xa3c309412f89fa 0x68e1cd88348327 0x2aa090c3490241)))) (q (q (q (w 0xdbc4d241a787ba 0x254c3e541bd924a 0x106428e8924837f 0x72e3168943098a) (w 0x75621184290d21 0x139c2b981890a15 0x139410141d98b56 0x6320edc08914e6)) (q (w 0xd244b1418d8212 0x79e2c7873a83c3 0x27a2098c1310a35 0x4c20f5c6ed0376) (w 0x1441841ed800a 0x856002892e83e3 0x211a10dc22910f5 0x18a448d421d8c12))) (q (q (w 0x9065168034846f 0x14aa121c54504f1 0x2172126c3550372 0x210a129cb87031e) (w 0x7fe0db81ff030a 0x262a12dc2df1691 0x6ec567425f85be 0x1b6260806c84cb)) (q (w 0x1f6c3ec874f0fa9 0x9a646587ee84cf 0x3aa136c30300b1 0x9442340eb891a) (w 0x275c3f9426f800a 0x6dc29242798b4a 0x9fe1d5838284fb 0x82a0d1c1a3072d))))) (q (q (q (q (w 0x72a105c63d0cba 0xd4c1dc85ff09be 0x72e17a82f913fa 0xa161c58a4312e5) (w 0x2ae419082f71585 0x2f6c0dc88c48533 0x3b604480ed1356 0x87a023c007008d)) (q (w 0xdb41cb429b8ae2 0x1d3c3e3429d8732 0x238414fc7cd0f96 0x1b43e542a18e8a) (w 0xf92036c0050f9a 0x10ac25842a382a2 0xa9e34f8b38854b 0x2b409c42ad8272))) (q (q (w 0x6b60d68a50815b 0x48a15bc2ed1089 0x2c32241238c16 0x36601280d885a7) (w 0x209a16ac3bf0ec5 0x1406542e58c1e 0xbfe30388808197 0x26da182c089160d)) (q (w 0x181c47543078c12 0x4be108812e8617 0x1b20f5c00b03d5 0x14417406d804a) (w 0x36600280d8861f 0x79a176c2ed0cad 0x18444e841e78c0e 0xc3e012830e8623)))) (q (q (q (w 0xb92189c0db15e1 0xb7449d42e58856 0x204451f83948633 0xc7e1668a9a863b) (w 0x3ea194c10f1701 0x11ec5ea433187ba 0xcce20384b50966 0x15d213ac27502a5)) (q (w 0x151401b8579178e 0x209409043399576 0xcee30187d70fe2 0x5f219cc339137d) (w 0x10fc3b6417d800a 0xd0619b8418867b 0x7dc4fe83970482 0x2e1c2a182531412))) (q (q (w 0xd2e1bd893110ba 0xd3e1ee89df08d5 0x10bc19689d50815 0x121c42d8782865b) (w 0x130c00b88c70dfe 0x2843b686d90c9e 0x104421284330d92 0x1adc39b872f148e)) (q (w 0x1f943a280fb11f6 0x941af8349108e 0x141ee858f065a 0x10cc0a3876c86b7) (w 0x51e24387830f92 0x1d2435884c31375 0x1a3c36c81470816 0x941a7836508fe)))))))) (q (q (w 0x141ee858f065a 0x1adc205435b86b6 0xd6c3128847028e 0xd6e1ee8025000a) (w 0xd7c1b3887108d5 0x10940a38307076a 0xcb401280c1148e 0xd6c00283dd0b1e)) (w 0xd4401f862286d7 0x10940a3834f06be 0xf742c7832d004a 0xcb61b5835b000a))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1252047977019793419),(1,463901001410535438),(2,129),(9,9335137998014946975950),(13,1139540462862049435),(18,63),(22,1013431426086387854),(24,576511335677280282),(26,1139547611097399374),(27,1062978719844016334),(28,1085470876840091821),(32,190221686333466),(33,190229135417370),(34,1932103070188691482),(35,1035945575932190859),(38,1630431723405295658),(41,114363102052491),(42,1121528814205796553),(43,9335137998015013953709),(44,188022327394326),(45,4949452702198146668784348896100498),(47,190221350682650),(48,1139544860908789941),(54,128658296438834),(55,74962256289190918019350625),(61,1630416321987272746),(70,4722875446807511941168),(71,15704121419),(73,53332488618046),(74,103375185313602399407554632),(75,9335137998013873062076),(76,121509860958346),(79,1085466478122492076),(85,1558374127755739162),(86,846779544618819726),(89,96768768565387),(90,1058449279075877039),(91,100065759387671),(92,563016478036033565),(93,132506252378321),(94,3099395317540793450536),(95,1751915099662180358),(96,23019388990),(97,1139547061341659341),(100,1932092074401251350),(101,1117019163707097185),(102,101716906614956),(108,128658296061990),(112,1085468127255675049),(115,11142617080943813640206),(117,1139534414541709485),(118,1058459724167897239),(120,100953940049993599566864398),(121,76473450479738993033724076),(122,1892438),(123,139104060383445),(124,37480832969660159670706216),(125,576524529481269298),(126,1085468127255666827),(135,22482518078),(137,1747447788348178461),(139,1139544860908814445),(140,6936818045460759527558),(144,4722852930458575421482),(145,193522435891288),(147,103916399558813),(148,1085494517749383337),(151,72846304045474638944657577),(152,4722848421910810181674),(163,4612231006765099720791),(165,222104838832168),(166,93469629595694),(172,31131758528153741401669642),(178,76473450479738993235148974),(182,916110691831119367050493263912),(184,103366643761286),(185,467997858884264306003884032134),(186,4612208498113751007292),(187,131953275027600),(188,15705358435),(190,2891838),(191,63145794036037720617211347521329856569),(195,3383358),(196,128104850071694),(198,1558298802350678045),(200,9335174029561348718773),(201,38690090862199910749888537),(209,62569216715291771114553406),(211,1558374127755780122),(214,132502896615563),(217,1117027413601517748),(222,70730646945142892467445960),(223,13208904651218371756102),(226,544988887400448062),(229,132506923425997),(232,1892472),(234,1837521980254511180),(236,571996610170284746407102693518),(237,7637848362908904669318),(240,4722848424659924795434),(242,3288653839),(243,563016481123303486),(244,968374536943911051),(245,1058448728984338571),(246,481939041164967978),(248,3407934),(252,190225914150986),(255,1058448728514699406),(261,4132304886632685076520),(262,6862977020473640075402),(266,481918149437308975),(269,576493191587774490),(270,235303877877822),(281,120960776274016),(283,1544767111539646486),(285,56221839838157080735432850),(287,1378133375638200343),(288,9335174030111171772494),(289,75264524660117768534352077),(294,1058470171138973835),(295,76171477229674282825007164),(297,1139543212648169641),(298,299606879753503323454850826265),(300,70730646913613844503167147),(301,139100771664029),(303,139100771729565),(305,131956495745048),(306,129205234262155),(307,111834272426525270594928690),(308,1053968771675086944),(310,1540287703248658454),(311,428),(313,1139547060938694829),(314,1139531664017686696),(315,1139543211641249949),(316,1080987069696835665),(318,1062978719843836079),(319,12322933991431280402446),(322,581901340000755290431814746247),(329,1139547061341356205),(330,4427475311459307946008),(332,5111736740548265718408485721563270),(333,8744698040578771058832),(334,113813212414094),(335,1666460520424325170),(336,8634112172066699984946),(337,1139513522277163178),(338,12987084355170791555159),(339,842257253092409482),(342,842257802982441098),(343,1414163272303001642),(344,1414163272303001626),(345,1414163272302936090),(346,1414162721943142426),(347,11142297321521979711530),(360,132505044328583),(361,76473192009125538680750227),(362,74962293205220159091564751),(370,4464634536726975143992),(372,842273747646120104),(373,9335169526511208620205),(374,4722830383870988599310),(375,100954161410852665025503246),(377,220457719136328),(383,4612231001814813843478),(386,70730646913613844569997446),(387,4612208498113751253054),(388,129204361674891),(389,4612231007314788417596),(391,1116992773346967574),(392,508960090113040446),(393,96217603448967),(396,139100906021032),(397,4665484109443757495728421985124487),(398,1067469673812541582),(399,114852675792886373519155245),(404,316946806011882599434980302862),(406,37783396407417497755197510),(408,576524529816813618),(409,106394769969718035602923600),(412,9335137998015013961908),(413,623994323983093682368382746666),(414,83571004678233),(416,74962293209728157436477639),(419,102266662445211),(421,626470506330039867323291656336),(432,1630361895557636173),(436,198465338834984),(447,1504246261309063238),(448,1504246261309063182),(450,1504245711217672206),(451,76171182131349388753494155),(456,102261762416683),(474,33853465102418673280843848),(485,76473450484245341574242449),(490,826976288808729852949821980689),(500,113813011087535),(506,124523639479311455545344020),(508,1085491219147604166),(517,1540279456911474758),(518,1540279456911474710),(519,126458200178759),(520,1540278906820018198),(523,4722803379867558158358),(524,9150670557827942711496),(531,8670811988390866698375),(539,1837521980254421017),(548,119311441690777),(551,136903762043084),(552,3481903),(556,136903761952921),(558,132502963167313),(560,14832836817),(565,190221686292554),(566,190221686292506),(567,190221686226970),(568,129755929460842),(569,190221015138330),(584,139103053611165),(586,1139540462124204220),(588,114363102224523),(589,7140032177226189398194074076061783),(590,1585333595798102089),(592,12765561273608269152262),(593,38689574294818503111663663),(594,70729798237272470224715911),(598,4464548965584940433470),(600,1585337444088905816),(601,1585337444088905808),(602,1585337444088873040),(622,8892380109248801398926),(625,15235342503),(631,13208413748962376736809),(632,1062978718233125003),(634,7627077366491404415415201427030088),(645,1117024664621293736),(647,126035239624321693385457746),(659,1062978720112394410),(669,113643749955257344492765209),(670,33853944816841031007174696),(671,61147003124512628533347499552801423432),(681,9335151511563211866284),(682,9298244509318174343337),(683,76171182140359338062487722),(723,76473708756678421285077169),(741,188030850367510),(754,8633913992795529773222),(765,76473708761182573218447534),(770,28455206974),(774,111225640025575111036100625),(777,4722911482202137542712),(778,563016479780880440),(779,216055242899462),(780,576514084792107070),(781,213308745809960),(782,222652312666118),(783,224851335921670),(784,224853617901608),(786,4722848418612812308542),(787,563003285238792254),(789,3547451),(790,1859799),(794,3318039),(798,216057524879400),(799,576493741612023834),(800,220455571390504),(804,3186987),(807,3099408829990284967942),(812,255041945181199821217651351566),(813,3547439),(817,74962293200719307437891782),(818,916185040805901156987932467227),(823,3547447),(825,68725987016766),(826,3416379),(827,136904298930380),(829,1085496717577986172),(831,28992077886),(833,130307833077937),(834,3187015),(837,218258695880776),(839,222656742391880),(840,224306009833544),(843,111227595520068409375907920),(845,32039412254177976394006534),(846,8634008574435555172495),(847,102814606057614),(850,3481935),(851,3514703),(855,3383639),(857,114860719424489438734409757),(859,3514711),(862,36574175471427284195803161),(863,96218677321870),(866,3514715),(868,1824024375511933004),(873,576493741612089370),(877,1058448728716075162),(881,1139539913509036205),(884,109412615340170),(886,129205167079563),(888,3416427),(895,63140926257732844179407098236942032968),(896,37480832969660159670714408),(897,12322906983028797079631),(899,8671005660219421343883),(900,3481969),(902,828762948696924295),(904,3383667),(911,623996742093032377856596467912),(915,563016477834625053),(918,1139539913509298381),(919,3449191),(921,13577348635934797389872),(922,36573880323514957748928556),(924,563016480049315900),(928,132502963200105),(930,28186771518),(931,4612194984014522073136),(932,4722830402015615115326),(933,38690090862199362336251929),(934,871585959134056320822714302561),(935,1666390692912095282),(937,8486322008206566809616),(938,842273747041992855),(949,1711436585998180381),(952,1117015867252736089),(960,7896026203352466571403),(966,75264303254152887746027720),(970,69520134529876093897367686),(974,1499238),(978,9150548930945954291766),(982,8855473083357954695207),(987,113809789468807),(990,118211392782471),(1010,27717009470),(1028,136351656902713),(1030,95667176218673),(1035,11745247375),(1036,9150621011627119288416),(1038,3449209),(1040,100615649910926),(1044,1585335795895246865),(1046,13872496542763753201752),(1048,27918336062),(1049,1139543212648112304),(1050,576514084523606078),(1051,1585329197751664657),(1053,3481959),(1054,4722848424659320815654),(1055,4464634545523806371902),(1057,1058448728514674830),(1059,28723642430),(1060,4722645736836559159318),(1063,11142315338119512449038),(1065,118209782169742),(1070,1139543212648366288),(1072,1139543212648317130),(1073,1024093),(1074,9297816617319285096494),(1075,3514721),(1076,3449143),(1077,3383643),(1083,139103322218696),(1087,3449175),(1089,4722830383871055749134),(1092,38690090731581227435180057),(1094,113811266068650),(1095,213310893555784),(1096,9799065678),(1097,1058448728581857446),(1099,102816082477195),(1102,102814740201606),(1103,12550627462),(1105,113811198787734),(1106,1414163272303042586),(1111,3416411),(1113,414379550068752410),(1114,968376735967191175),(1115,123624987840968476690931730),(1118,113643749955257346237980728),(1120,1187936),(1123,13208413754460270542886),(1124,114363102478471),(1126,12322888955985366491143),(1129,134702658117778),(1131,138553498763357),(1133,15435915363),(1134,76473708761179823231574216),(1135,127007553347719),(1136,3449203),(1137,10469777501),(1138,8634008580482332213386),(1139,27717009467),(1142,102265051635847),(1144,1253472),(1146,4722911475605067776056),(1147,74961665795205130460053562),(1148,14429642890),(1149,576524530555174974),(1151,8633918497494601515146),(1153,1085491219147604103),(1154,1918659564040838266886),(1156,3416435),(1157,8053899350),(1159,213856219643910),(1160,8486466158039661658246),(1162,936862532081139847),(1163,1666400589724663858),(1164,7708172342585058639872488351555610),(1165,1396148323836420118),(1167,93695551328666912121282582),(1168,132505379938511),(1169,1080963428250878096),(1170,8486466158589753508040),(1171,13208332681418425950255),(1173,129207784136843),(1176,1139543212648317098),(1177,2039894),(1178,576514083986563101),(1179,1058448728581857422),(1181,1139514622124327080),(1182,139102985822269),(1183,1139544862318485724),(1185,2040035),(1186,1859767),(1188,3481963),(1189,139104060407989),(1190,130303873360014),(1193,13208413754460270772294),(1194,129207784259659),(1195,8633913992245169840270),(1197,1396148323836420134),(1199,1085481323139809415),(1200,1053956675907190982),(1201,4722848424659589251114),(1204,842269349196808334),(1206,13892731023),(1208,127557308907632),(1210,4722645732437975711782),(1211,138548934877277),(1212,136349642858551),(1216,9298244509316563935374),(1217,576493741612130330),(1218,85770296074299),(1219,9335151511563212128460),(1220,114363102478511),(1228,1540297598852866070),(1230,1008891537675518010),(1231,846779546498138282),(1237,12282159242),(1239,129207784521837),(1240,1139544860908806301),(1241,12618009843415447429145),(1247,9335137998015013961932),(1249,102816485294234),(1250,76473745650166570851860680),(1251,1139543212648267957),(1254,1062978719844114637),(1255,215426957192795951850089234442),(1260,132506990485703),(1263,23287824446),(1265,4722848412015541075982),(1266,76473192009122789901680778),(1267,132506990739537),(1269,842273197286178962),(1270,1139543211440201929),(1272,96768432914478),(1277,1139544862318362829),(1278,1085496717980852429),(1279,1139539913106481325),(1280,1139547609687875765),(1283,1585329197751697487),(1286,16912425077),(1295,76473708756678421285118124),(1296,1666400588180938805),(1299,9298240006267967250602),(1304,9298244509318241714379),(1305,11437526291494759424041),(1306,13355924648406880313355),(1308,1139543210836074669),(1309,114363102445713),(1312,8486430115490425069607),(1314,188022394642454),(1315,188022394642502),(1316,111225898316026437949849648),(1325,132503232192687),(1326,8892375600151817486536),(1329,9187582063123053093072),(1331,1121528813467541680),(1335,4722848400468722704410),(1337,8486322025257252274310),(1338,1058459174680584367),(1339,1085463728604979342),(1340,114363102445743),(1341,1843224),(1342,1058470171071824010),(1345,12618581870388051640342),(1346,1187864),(1347,103366643761299),(1349,968388282986668167),(1354,15975159617400802197518),(1355,1135011021960085660),(1356,98416425255046),(1358,842273197621723275),(1362,1666395639640449079),(1364,76171182131347188388020378),(1366,963870386017198219),(1368,8486511180284925698087),(1369,131951059410991),(1371,1049465171377447046),(1377,76170628643448889009602715),(1378,12322934001327489499150),(1381,132502896590993),(1382,842269349062525062),(1386,1139547061005811892),(1389,126458199138375),(1390,96217066496138),(1394,9335137998015349260457),(1396,579425459516324627911827079302),(1398,1504261104783188038),(1401,118209245298823),(1404,3210107311030276784134),(1405,8670987641421523443850),(1406,1058470170803527855),(1407,1053969871657287846),(1408,8707800048275861135377),(1409,623994626140594960057253593254),(1410,1040445325188653191),(1413,1085491220020134100),(1414,1139544862318485692),(1416,1558304301116940314),(1419,13355929156955920621615),(1420,1499222),(1422,1396207697665654839),(1423,136345415245849),(1424,1711436585662947388),(1426,1135035757279961163),(1427,203417436479538),(1430,12281716825),(1431,1053956125748215946),(1437,1121528814205788361),(1439,1053956125547159690),(1440,100949106403997718168330257),(1441,1859751),(1442,1630361895557521450),(1443,1612347497450889254),(1445,7600761199081552486428),(1446,1842038771873669164),(1447,130305752514731),(1450,100616522383502),(1451,940873120095325175170542043217),(1453,62128850083919),(1455,1058442681200550027),(1456,1914089222441812010),(1458,932345739992227975),(1464,1013430876934668495),(1465,1558298802887548957),(1466,112443752373287389384572978),(1468,14314948153214964662301),(1469,13872496542763753201720),(1471,891425031574052344718489354278),(1475,1139543212648169648),(1482,936862535235256395),(1487,138544975380542),(1488,32039633624114613744893979),(1489,842273747645841542),(1490,9298001285247925452954),(1491,932341891634348167),(1492,96768164479022),(1495,932341341542989959),(1496,9150233632238566301712),(1498,1139543211641364653),(1499,113259361722383),(1502,32039633637626512138633243),(1506,98967926169768),(1508,13208350699117684908079),(1510,113809789468811),(1511,1058470170803527819),(1518,9298167937122211668057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521674 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcb4060c0c10815 0xcb600283dd004a 0x14196842b0181 0x14f2060c3dd004a) (w 0x60c0e7824506ce 0x17142e48b210bc6 0x11ec2c787290e6e 0xfc1be869a865b)) (q (w 0x245c050801906be 0x1c44206846b08da 0x11ec1ee86af10d6 0x2d5c2e2403f8856) (w 0xfc3948737065a 0xfe215847b0b1e 0x11ec01f850f1061 0x28c201fc3dd0b1e))) (q (q (w 0x1cac1fc85c509d2 0x14312850f0f8a 0x14342c785dd004a 0x1f9439484f48143) (w 0xed434783030dd6 0x1f3c050836508fe 0xbf41ee858f0736 0x30401f87c9064a)) (q (w 0x52a050c005004a 0x198411f84f3063e 0x1cdc347840d0b8a 0x11fc12286b70e52) (w 0x1f9407d861506ca 0x2841838175108e 0xf742c78025000a 0x2582050c0c1064a)))) (q (q (q (w 0xc1c3e283b506ba 0x28421281470c4a 0xf742c7839b0a1a 0x30401f832505fa) (w 0x8ba050c005004a 0x198412282ab014a 0x171c5a680fb0062 0x157429c86c90d22)) (q (w 0x178c2f386ff0a6e 0x51c3f287290e6e 0xc941ee858f084a 0x1401280c1007e) (w 0x157437f403f8142 0x1ca439b85c50bc6 0x296192858f0fca 0x60c2ae81cf0a79))) (q (q (w 0x17242f185e7048e 0x1ca439b83f50b8a 0x2943f282f10b1e 0x133426140a587ba) (w 0x1f9439485c511f6 0xd9423f868f0db2 0xc94050803f014a 0x9400283dd0182)) (q (w 0xa4412a403f8b1e 0x14e453d84390882 0x11fc0bf40a18a6e 0x20fc45e80a103ce) (w 0x1cdc39487050b1e 0x13ac01280050fca 0x4dc20f40a18fa2 0xe3c1a1846b07a6))))) (q (q (q (q (w 0x1cca052c30d072e 0x203434b869106ce 0x16440a28a790c3e 0x40c083801905fa) (w 0xc44cc8a47105a 0x1db405287c70866 0x123c19187830286 0x1f4c25e847510ee)) (q (w 0x1ca438287d10142 0x22bc3a2887f0fca 0x28601280051062 0x247a052c3bf0931) (w 0x4e43d08809018a 0x1ba2060c02510a6 0x87a081c8430236 0x22435f852703ba))) (q (q (w 0x62c1a3828282ff 0x6bc0fa821f029e 0x5fe451809b02fe 0x24dc4468b4f0aed) (w 0x7d40ec418b8112 0x138429241af8a42 0x62c2b881af0406 0x22453c84dd07d2)) (q (w 0x5540af814c8317 0xff42308a5c835f 0x1f3c1d387c4839f 0x77617e840a83b3) (w 0x1c9a0bac58f02e9 0x82432c41f58452 0x1c472420980c6 0x1db44cc87d0845f)))) (q (q (q (w 0x1f2c52487d0847f 0x23ea122c0050f9e 0xeac1224247800a 0x9563e787570f8a) (w 0xa4630286a50709 0x69a155c3490701 0x2a920d3c00513be 0x242433a88a5127a)) (q (w 0xc1e1088ae485e3 0xd2430289490a29 0xa82186c0050f9a 0x88401280050b6a) (w 0x16cc0eb82dd057e 0x75c2d78ad483af 0x9ca0ebc2dd02a2 0x1820ebc1d70b5e))) (q (q (w 0x11f45a5406184ae 0x1e3212bc619106a 0x1452139c45508b6 0x1352150c35f06ce) (w 0x90a0bdc18302f6 0x10ac41a418385f2 0x29cc014822e8487 0xada15fc0890406)) (q (w 0xafc3e242b78342 0xc8e002867e863f 0x65c176432d804a 0x1440b89eb0f26) (w 0x1f321a3c05d0f42 0x228c57d87c503c2 0x9400282ed0f26 0xeac07c41e18f96)))))) (q (q (q (q (q (w 0x1cbc28a84ef06ce 0x278c2c9858f0de2 0x20c43a283490982 0xc7c3ab87cd00da) (w 0x14451807715f6 0x7840cb87cb004a 0x20f207cc7a100ba 0x35400081a90032)) (q (w 0x52c30d86350c92 0x9c41358289051e 0x19fc0e3866f1466 0x3e43c9815f1106) (w 0x7840cb82c50442 0x1f2c1a3800b013a 0x16b42d8862d0fa2 0xaa42038025000a))) (q (q (w 0x63d0813900ba 0x665c382530431 0x940028adb0521 0x3e63e6834901ab) (w 0x6a62a189cd137d 0xc0c06a895501b1 0x35626584c7080e 0x131c1a1852b011d)) (q (w 0x1417681970996 0x13ac4b8408f8f8a 0x230455940d989d2 0x129c11941c783b2) (w 0x163c23a85c50842 0x71c49887d303ce 0x2f243e685250a5a 0x23c1c0839b01b2)))) (q (q (q (w 0x3543e385ad0fa2 0x220c0cb8205098e 0x20ec35287c505da 0x943f287290c0a) (w 0x23e0af84cb000a 0x2aca06ac2d50f91 0x202206cc3c1077e 0x44a0e3c95b0282)) (q (w 0x12843c1890f0902 0x9ac07f81150456 0x1ecc0a089790182 0x1945db8067038e) (w 0x16b43e2808f00ba 0x1b142da87a102be 0x1f2c33f866f108e 0x19601280050b62))) (q (q (w 0xf043e786bd0f91 0x227c545839b0786 0x16c43e587d10182 0x16b40a089790eda) (w 0x302033c5b50f42 0x1f2c2d6813901be 0x3543e7408f8b62 0x11bc34b847511c6)) (q (w 0x1c241ac83430736 0xa741cc83970d8a 0x45418a88470c0a 0x23c07f811d113e) (w 0x14196866f00ce 0x78c2d687d1004a 0x2033c5b10f96 0x1fc04288f9113e))))) (q (q (q (q (w 0x135a033c5b500ce 0x19441d830109da 0x1f4401280050c0a 0x16c43e5815f0b5a) (w 0x1963e285b50f42 0x1f3403685bd1791 0x170c5cf408f8f96 0x1f2420f82fd09ae)) (q (w 0x112448b814307a6 0x18b42fd89fd0fa6 0x2024418890903c6 0x256c0478271018a) (w 0x20ec0af867f0cde 0x1f2c01280050c0a 0x19403387b30452 0x16b43e885b50f42))) (q (q (w 0x1834478408f8b62 0x71c3ab808f0f9e 0x1c14337895b1012 0x19c3d988e70cfe) (w 0x94002815f00ca 0x16c43e585ad0fa2 0x20d2032c5b50f42 0x238c45940678752)) (q (w 0x1db421680ff05fa 0x10b40d187c70282 0x1edc0a2876d0f92 0x94074813d0282) (w 0x1f1c0068075000a 0x1f24596883480eb 0xe6c0028025077e 0x3062d78244811f)))) (q (q (q (w 0x23241cd808f1566 0x1401287e50e0a 0x37e252879281ab 0x236a06ac5b301aa) (w 0x1ecc0d081310b66 0x1f340128343000a 0x35600680d501be 0x3fc06fc0e90f6d)) (q (w 0xe6c2d9834a8227 0x20dc25a87d30f9e 0x17c43586cb0246 0x4fc3b687c9085a) (w 0x3a4451811f0276 0x14841a18757000a 0x34089816b175e 0x11ec33d41a381aa))) (q (q (w 0x2f1421688b308ea 0x4fc108876d0f92 0xc5c08f817f0276 0xfa44c488a305fa) (w 0x5ac1008baf01d2 0x68c06a800d010e 0x30206ac00d0226 0x23241cc839b062e)) (q (w 0x1b141ee84730686 0x2acc3f288470e0a 0x3060898005004a 0x11cc1a1808f1191) (w 0x9400288470d8a 0x1e4c06083dd0226 0x341bd80d51122 0xa1407b80a0811f))))))) (q (q (q (q (q (q (w 0xe6c3e4852d0fa6 0x9143068733007e 0x1f3c55985af0fa2 0x1f9438287570f8e) (w 0xfe01280050f96 0x189c241832b0769 0xbf43e9846b148e 0x23241cb834b0686)) (q (w 0x1b1435b83dd0736 0xdec0128005108e 0x51c52340a18ab2 0x11ac17e87d30fa2) (w 0xd0c1cb834b0b5e 0xf743e48903077e 0x2cb425a40c1898e 0xbec1f680a10182))) (q (q (w 0x1b1401f895f13fa 0x1f9442386cb0d6e 0x1e4c4b685b3098e 0x1d40068005004a) (w 0x21c213403f8f8e 0x1d4047800d007e 0xbe418e403f8f8e 0x1f4c48189870be6)) (q (w 0x238c24383430f92 0xc4239878308ea 0x224406f80ff022a 0xdec1ee8005004a) (w 0x13041ee88fb0b1a 0x9bc36285b30f96 0x23c0068005004a 0xfc3e687c700ea)))) (q (q (q (w 0xa0a03ac009007f 0x23e5e282e9052e 0x2452050c6b70819 0x20dc3e7401f803e) (w 0x1292060c7c90eae 0xd5427840d5800e 0x1c040879481ef 0x6ac10781fc8103)) (q (w 0x53c491411382d6 0x51e2ab8524823f 0x6dc0a38a270169 0x6451c8292816b) (w 0x5fe41980968033 0x23920d1c5a10809 0x2cba0e3c39900a2 0x786190891100a2))) (q (q (w 0x14aa0bfc17f170d 0x139a0f3c3e909c6 0xbd446e422b8ade 0x91608487828467) (w 0x1a2c11383db0b15 0x1c0437d86fd121e 0x7340c0855f0a82 0x25d4193803b002a)) (q (w 0x19fc32d8b4703e6 0x20c448486051076 0x56260813106c6 0x189201dc10f15d9) (w 0x11e4447410f800a 0x8243eb413188ee 0x1fbc3d3875d0fe6 0x267a0e6c2790f2e))))) (q (q (q (q (w 0x33c5414209832e 0xbf45ca42278ee6 0xa5e1df83948523 0x142419b83bd0cc5) (w 0xbc623a82f085ab 0x8be0438315045d 0x1f3a18ec3dd1215 0x5d63e987cd02ea)) (q (w 0x23218fc005108d 0x6fc3e7408d800a 0x1d4c0318a40837f 0xc9e00284b080c7) (w 0x15a219bc0050b8d 0x142b14347800a 0xd3e00285e88697 0x12ca1a8c0050ac9))) (q (q (w 0x142b5435b800a 0xd7e002861886bb 0x22221b1c0051091 0x143094365800a) (w 0xdae002874486cf 0x1d2a1b6c0050c09 0x143594373800a 0xdde002874886eb)) (q (w 0x20d21bcc00511cd 0x144f1437d800a 0xe2e002853a8707 0x24621c6c0050da5) (w 0x1449a438f800a 0xe7e0028962872b 0x1bfa1d2c00512e9 0x1431f43b5800a)))) (q (q (q (w 0xee60028416876f 0x128a1ddc0050935 0x144c143bd800a 0xf16002874c8783) (w 0x1ba1e3c00511e9 0x14176406f800a 0xc6002803085db 0x48210dc0050435)) (q (w 0x141524121800a 0xcce0028332854b 0xca207dc00501f5 0x1412b4329800a) (w 0xf260028a6e84af 0xcc20c9c0050325 0x140334331800a 0x90e002824280cf))) (q (q (w 0xea00ac0050029 0x20340734005800a 0x39e434836a8077 0x1f2a1e6c47d0fe9) (w 0x2524026407b80f6 0x210c0cb822f06da 0x942d880830406 0xc340e48734879f)) (q (w 0x1ec1ec8b1106c2 0x2ac3e284c1168e 0x88c3e587cd0fa2 0x3fc0a1880904d6) (w 0xf3c0aa85b10b5a 0x252441d831f0d8a 0x941b5886906da 0x2bcc11785b50f42)))))) (q (q (q (q (q (w 0x2ae4718b1080f7 0x1b1407f87c90f8a 0x22d4117807b063e 0x12820e4c02515e6) (w 0x1e2c3ed847d093a 0x1ec0e488030fe2 0x3fc45a800f045e 0x1b140c386cb0b5a)) (q (w 0x3e5798025063e 0x29e44a6809b0535 0x3c49b8afb04fa 0x18b41e7802902ce) (w 0x93a007c083000e 0x11ec049407b804a 0x121c022831e82cf 0x3c44f4045804a))) (q (q (w 0x3e007800c8393 0x97400780e50001 0x16d43d0400f8392 0x1b2c060400f801e) (w 0x7a454e4223830e 0x9c2007c00f0392 0xe3c15940e781ce 0x7260848487059e)) (q (w 0x1e0a0f4c3a90125 0x6e4539422f86ea 0x1f12127c00700fa 0x7243c141e983d2) (w 0xdb42608b6084d7 0x1fd45b9878e84fb 0xd862758b468567 0xe3e3d0822900d9)))) (q (q (q (w 0x1f2c3e68bc90f41 0xf2611483c8879f 0xdaa1e8c1431011 0xf6e52283d390fe) (w 0x1521efca630bf9 0xb7456a40558a9e 0xf7c58543e182a2 0x123c2fe859d0176)) (q (w 0x124205dc2e30a9e 0x24ca02ac27700aa 0x1a943f887ef0e06 0x131c0d4836d0126) (w 0x16ac01a837b08ea 0x2ec01280550736 0x21fc113405584ee 0x11643e3836b06be))) (q (q (w 0x124c02a8421089e 0x9405d827708ea 0x154171829280ab 0x2ee1e6878e80ab) (w 0x902113c0930486 0x15e02b89bf06f6 0x9de2eb8b3b039d 0x8263e682091689)) (q (w 0x82401a84610ae9 0xe43c983cf09d2 0x1f3416e85f90982 0x54412e80570f66) (w 0xdac39784c70a9e 0xe6012836d1292 0x8262a783e10f65 0xb8e2dc831d021d))))) (q (q (q (q (w 0xb8c01a82770fb1 0xb742fc85f508ea 0x15c01c87bb0ff2 0x131c012854f0412) (w 0x17d42c6838e8073 0xf040cb82c71262 0x153c12e81090436 0x1543c18039098e)) (q (w 0x15e2d582928073 0x15c16382451149 0xc8c315803900aa 0x16ac1f087b3004a) (w 0x3e201cc54f0072 0x1e7202ac7c5176e 0x1a9c01d827f09a2 0xc8c18f808d0cb6))) (q (q (w 0x1e4c2ac8ab3004a 0x205c02e87570756 0x2bfa02bc89100e2 0x65c29683430a52) (w 0x13a40f783470702 0x23432d87050d4e 0x1f2c1918187063e 0x17401287a10006)) (q (w 0x156455980210046 0x1d5c1d588170f26 0x8602b889100e2 0xe04296851308e1) (w 0x1c1435381ef068e 0xc8c0c3831f0cb6 0x1e4c2ac8ab3004a 0x12403587570756)))) (q (q (q (w 0x205c010800d0096 0x273a010c05d1122 0xe141d1839d07e6 0xd24155810f020e) (w 0x12fc53e87cd034e 0x1f1c1ee80fb0b16 0x1e0c1108a990002 0x2402e825b058a)) (q (w 0x8408d809d0016 0x238418f86a706f6 0x2d6a011c02506d6 0x1741a482ab158a) (w 0x15e012831f0d4e 0xf742c584bf1551 0x88454c80010f8e 0x238402b87cd058a))) (q (q (w 0x942ac802306d6 0x8408d800b0012 0xf5c1f982468003 0xe34125859a8047) (w 0x15e116810b0b12 0x2363d886730f4d 0xcea083c18902a5 0x235c13c80250126)) (q (w 0x8262c783728313 0x3ea116c0cf07b5 0xf6c2c7861504c2 0x1da43be877b07ba) (w 0x92c116808c8497 0x92e08e8a9c811b 0x96e041816f0405 0x1dcc3e3822d0f4d)))))))) (q (q (q (q (q (q (q (w 0xf744d987c8845b 0x2a1c0fd80ac84c3 0x3449d82778236 0x16cc0b4816f0496) (w 0x1f1400087ce84ff 0x2a1c18c82110003 0x96c0068089036e 0x92c44981b71086)) (q (w 0x2155c27f0b66 0x2b7408d89c314b6 0x6044824b03ee 0xe0c296839b1601) (w 0x1f143ab87cd0242 0xb0411a800c8243 0x65c09042dd85b2 0x1dc02e800103fa))) (q (q (w 0x62d980250112 0x10cc1c5858303b9 0x20243b6830f15fe 0x207443f82ad020e) (w 0xae409c836b018a 0x942d5824b05b2 0x9fc10182ab0b66 0x27e04f85a6820f)) (q (w 0xb742fa80270455 0x132409c82c104a2 0x77607f81a68243 0xb02090c0250242) (w 0x4842a9825103ba 0x941258107013e 0x16ac15580010402 0x1f442d987c704fe)))) (q (q (q (w 0x63c285409f8b56 0x237c18b84e70ae6 0xbf41e98058820f 0x46c09c80c5167e) (w 0x80404f8107159a 0xaac26480010406 0x92c2d5802504fe 0x63c985b30f8e)) (q (w 0x1db43e983dd0411 0x27e3d080890d3e 0x34582816f020d 0x92c2d584c9013e) (w 0x62c05a409f8b66 0x210c12d81db09c2 0x41e2d98089036e 0x1f1c083809f03a1))) (q (q (w 0x326064831e813f 0x1db40a1813b0311 0x1f4403b812f06ca 0x88426487c7004a) (w 0x21942c78330820f 0x8d408381528243 0x227416082210242 0x16ac3d087d1004a)) (q (w 0x65c0db85b30f8e 0x20c000809f03fa 0x20c0b8410780fa 0xf12083c10703ee) (w 0x4ec3b8822d02fa 0x227c4e182e7027e 0x27c2d985ab004a 0x41c03b80830002))))) (q (q (q (q (w 0x25dc47888088243 0x20742748127066e 0x1ce42c78b030aaa 0xb1c3e9817506d6) (w 0x16cc2d587d1004a 0x41c09081b703ee 0x270c0a941078002 0x1f4041889d0243)) (q (w 0x1e0a093c1fb02d2 0x41a05cc7d30172 0xb1c05c4107824e 0x49e16b87d1004a) (w 0x7fc264812f0445 0x4f409d81530ee2 0x27c09382e7027e 0x96c0064127804a))) (q (q (w 0x6dc421826504ee 0x5bc13b800c825f 0x9c41dd87a682d3 0xdac0c388690d96) (w 0x4ec0a181410442 0x47455682bd018a 0x5540b481b5112e 0xf6a0b4c0250f8e)) (q (w 0x943e382a70ee2 0xb020b7c203036a 0x1e941b182210266 0x50c3e3880907b6) (w 0x4e2099c02502de 0x314099416f83ba 0x4bc01287c702de 0x41c04f812702d2)))) (q (q (q (w 0x1e4c2d985ab0002 0x27e4c287d28003 0x3ea020c4870081 0xf741e080310bc2) (w 0x32c3e441078452 0x4be5ee880a824f 0x4ce3e482430fa1 0x80a04fc09f0f65)) (q (w 0xacc3e04169838e 0xc8c0318a9482df 0x940464063874a 0x243c1648b78811b) (w 0x8a40828101042a 0x4060ab815d0792 0x1062082c197076d 0x5e40f6415793b2))) (q (q (w 0x1f1a0aec50d004a 0x1c409c4171834e 0x7fc4b4812080e3 0x6a44e34121836e) (w 0x5f60dd893082eb 0x1aea0c4c13b0775 0x110c1c28473017e 0x940c340bf8c9e)) (q (w 0x1224167830a830f 0x63e012837c8317 0xd8a0d4c1750671 0x940f841d1804a) (w 0x776012835e83b7 0x7ba018c0250061 0x940f941ed804a 0x7c6012827083df)))))) (q (q (q (q (q (w 0x18520f9c0250c4d 0x9433941fb804a 0x826012836483fb 0xdaa111c02506cd) (w 0x941b6422b804a 0x43e012810e845b 0x91a11ac02506ed 0x940494247804a)) (q (w 0x71601281c48127 0xe7a125c0250e8d 0x941d24251804a 0x9de01283c684e3) (w 0x2e7a13fc0250621 0x9425642a7804a 0x876012821c8557 0xca207dc02501f5))) (q (q (w 0x9412b42ad804a 0x69e01281a684af 0x64a159c0250619 0x9447b4193804a) (w 0x19e01280668583 0x1200ac0250029 0x9401d4005804a 0x90e01282428077)) (q (w 0x89a05cc0250171 0x940994227804a 0x18e01280628267 0x3220f4c02503d1) (w 0x941ed40c9804a 0x59e01281668593 0x39a13ec02504f9 0x9408340e7804a)))) (q (q (q (w 0x8e0128022820f 0x9ca012c02502e1 0x40c09041718b5a 0x1ecc1e087a08207) (w 0xb3e353826e84e7 0x1e4c1a18afd1649 0x131c1678b4106fe 0x1fb418184cb0752)) (q (w 0xbcc390805685af 0x10a42118409116e 0x90c0c781d511c2 0xb3c1bf83450456) (w 0xc0c1d482d70f86 0x2be41bf40578fda 0xee416780c9119a 0xea43f6830300ae))) (q (q (w 0x9bc2c180a080af 0xa3c067819303a2 0x1ce0398a768143 0x33610080cd0475) (w 0x3341008145023d 0x20c4218007041a 0xda0c9c00902d6 0xaa01bc3bf0ae2)) (q (w 0x4e2015c33f066a 0xbd417b802b1586 0x8042d984c7006e 0xae0b580830326) (w 0x53c01580330635 0x1cc003820d019a 0x240c985b50b66 0xae0b580831086))))) (q (q (q (q (w 0xa5c4af851f0831 0xcc0a1802a8067 0x16bc10084c7006e 0x5ac10181930b66) (w 0xdc01981750106 0x83406682010406 0x16bc2d984c7000e 0x20c42180090326)) (q (w 0x28d2015c0e902d6 0xf41584033869a 0xe443e64037855e 0x5d6211864e807b) (w 0xcb20c9c52d04f9 0x133c2c341d18cde 0x4a610b812883ab 0x256a100c0b90fa1))) (q (q (w 0x2ac407341d183a2 0x7460af81d081cf 0x2aca0b6ca3302d9 0x1e4a101c2050af2) (w 0x22bc0ed42179596 0x84e10987928477 0xa3e0c7845d04ed 0x1e4a107c20f0f25)) (q (w 0x44c3c941ab8356 0xb3e4b487928227 0x1ea20ffc1ff0f25 0x291216bc7a3046a) (w 0x4843c94237846e 0x25434281308243 0x63c35b8a47064a 0x291204ac26f03ba)))) (q (q (q (w 0xb5c11580cf10fe 0x6cc0a782188263 0xa4c0bf8b0d0796 0x131c0d4414f8a86) (w 0x10d421d853e8367 0x5a43c942198e0a 0x15e02b876682d3 0x7f421a843b0769)) (q (w 0x61c39b847b02ce 0x67429a85168527 0x1f1c2da838e85af 0x1ecc0ee82a50b7e) (w 0x217216ec1870d96 0x1e4a171c5430682 0x2d943c940d581aa 0x260438f829685cf))) (q (q (w 0x8640e242f3877e 0x6fa10cc18704fe 0x59c3e142f782f2 0x3cc0e9817e8617) (w 0x1ed2079c1651262 0x18ba0b2c7bb04da 0x4600880690c2e 0x9bc43382a501e9)) (q (w 0x5600a892680d3 0x3ec28c858d022d 0x1bc423a846508ce 0x163c14940f583b6) (w 0x45e215827e81f7 0x7cc06980d102e9 0x1f0c0b283a103fa 0x9bc35b87b50616))))))) (q (q (q (q (q (q (w 0xea40b3416587ba 0x62e215818a83a7 0x1e4a00ac015162d 0x8143a041fd9312) (w 0x68415b8bc904fa 0x256c0ea833684fb 0x2820eac2290b1e 0xf543b240a18866)) (q (w 0xbc617880308527 0x1e4a0dcc1b90f25 0x5ac3c941b7836e 0x21e043879282d7) (w 0x22a041c0830f25 0x8443c9408b83c6 0x7060f181c08423 0x1e4a0dac1b50f25))) (q (q (w 0x1dc3c9407d80fa 0x226044879280ef 0x5da0fbc1f70f25 0x78c34b417783c6) (w 0xc364a687928617 0x1e4a184c3090f25 0x2cfc3c9431194e6 0xc6654e8792862f)) (q (w 0x1e4a18dc1e313c9 0x8343c942eb85d6 0xc7657d8792841b 0x1e4a18fc8430f25) (w 0x1c343c943239146 0xca653c8792864b 0x17ea182c3050f25 0x3843c9433183c6)))) (q (q (q (w 0xcd61c3879281c3 0x5ca079c1e301e5 0x3f43c9417383c6 0xcde5af879281fb) (w 0x23fa19cc8970f25 0x29d43c9433b83c6 0x9660f18258867f 0x1e4a059c0b30f25)) (q (w 0x23943c943418db6 0x6b60d68792868b 0xb4a1a3c88d0f25 0x1b8c3c942d383c6) (w 0x93612687928693 0x1e4a1a6c9370f25 0x3b43c943138626 0x40e081879281db))) (q (q (w 0x6207bc0f70f25 0xafc3c9401983c6 0x2060408792857f 0x1e4a05ac0b50f25) (w 0x78c0e6435f974e 0x71e0e38792839b 0xea0f3c1e70f25 0x2b343c9403b83c6)) (q (w 0x93e127879286c7 0x1e4a12dc25b0f25 0x255c3c9400f801e 0xd9e2f2879286cb) (w 0x1e4a066c0cd0f25 0xac3c9407380e6 0xc1e18387928057 0x1c1a0a7c1e3029d))))) (q (q (q (q (w 0xb3415741e380fe 0x2384144816d0332 0x8ac0fd866f0c56 0x231a0b6c229065a) (w 0xd1c51d815f05fa 0xe6c1d982050eae 0x1494296834b06a2 0x31418742cd89d6)) (q (w 0x7c21a3c3230276 0x57c30682ed0022 0x4340858245068e 0xb340cb821b01fe) (w 0x8ac382866f0e5e 0x1f3c1148379065a 0x9743d987cb0f92 0x463e8837b098e))) (q (q (w 0x1f3c0ec82190f89 0x177428687cb0f92 0x6a008c7d10022 0x634237878308ea) (w 0x3fc15a86790d8a 0x1f2447c82290646 0xd0c12785430f66 0x16dc498819710c2)) (q (w 0x97400884c70662 0x4626380110352 0xaaa00dc2e30651 0x24fc42e84750736) (w 0x88c13b858d09d2 0xb8c1cb410b8856 0x1d5a086c3c300f2 0xa9c414843f150a)))) (q (q (q (w 0x1f3c0c386cb0fa6 0x6363e880110f92 0x15643e9850d01f5 0x1f4400887c9031a) (w 0x6e1df801a8023 0x256c10d8197035d 0x63609f8089048a 0xb1c08481050a51)) (q (w 0x14b42f985f50132 0x6343e283ab0696 0x4fc0a287830eae 0x1ca43828b7b0b1a) (w 0x13ac196866f030e 0x93c3e587cf07a2 0x4163d9801104ba 0x44082801b0365))) (q (q (w 0x1f2c1e881d0820b 0x41400887b304ba 0x61c39481d4820b 0x8ac470832d0cde) (w 0x1f2c1e887d30f66 0x1f44082825d0022 0x41609d876c8023 0xbc41ee82451366)) (q (w 0x1adc0ed87b30f92 0x442d687c704de 0x4fc12282f08213 0x16b43e381db0f66) (w 0x1d5a084c1090022 0x20a40c6c783027a 0x1f243e787d306ea 0x61c39b86cb0212)))))) (q (q (q (q (q (w 0x9bc362832d0c56 0x7640b341af8f66 0x8ba0d9c7c90fa6 0x1ecc0d781d1827e) (w 0x1f4c3e7821d0d8a 0x18ac0c387370212 0x10a45de4109865a 0x7cc2ca8167020e)) (q (w 0xf7455287d3054e 0x16b40e587c70482 0x1e0a083c37b0a1a 0x41c3e44105820a) (w 0x8ac47081090f66 0x1cb412041078022 0x9141e041af86f6 0x6bc09f809f0f66))) (q (q (w 0x440848107098e 0x1ee40b28932820f 0x42426381a90022 0x7a40c64011820e) (w 0x1f243e9847b06ea 0xcb431581870e6e 0x6a4008826f0d8a 0x4608484c7020e)) (q (w 0x6a40b2c1d10fa5 0x9bc39b862b0d8a 0x4243d98187065a 0x462638011020e) (w 0x1f443e4842b0129 0x44083c4cb012b 0x442d887c706f6 0xe5421f81048213)))) (q (q (q (w 0x1f3c0ec87c504fe 0x420c6c7d10f92 0x45c3e241af8b62 0x4243e887c90f9e) (w 0x29ea084c1af0f8e 0x8a408bc7c70412 0x6bc08487b30fa2 0x6e40f383088213)) (q (w 0x1634172404f809e 0x271c1708475161a 0xc1c2d881530f8e 0x11ec17241b98072) (w 0x16c43e987c70b1e 0x4ec40441b98372 0x6e63e8825d0372 0x74616382450561))) (q (q (w 0x744586858d164d 0x1b54365862b0e22 0x271c2158475064e 0xc1c2d881530f8e) (w 0x74611480110072 0x16c43e9818b0f8d 0x1f240dc878303a2 0x1ecc08480110fa2)) (q (w 0x2dc21982368317 0x50c1e8825d0eda 0x6e612e85b10f8e 0x7463c181f50fa5) (w 0x62c3d981b90021 0x9fc04a418b8fa2 0x6bc08b41b98856 0x45e3d982290fa2))))) (q (q (q (q (w 0x5b63e9858f02d9 0xe412989c702a5 0xa941cd847502da 0x6bc3e381330856) (w 0x132c28683790d96 0x1f443d981090316 0x42608b87c90022 0x6208bc3c31475)) (q (w 0x42099c3bf028a 0x782008c1090b56 0x3fc1918027083a 0xafc0cb81c70436) (w 0x1ecc008825d0112 0x164c18080bc8213 0x16b43e8895309de 0x162c299853107e2))) (q (q (w 0x5e41c782b3053e 0x1f2c3e787c50f9a 0x2384114872f04ba 0x4243d980110456) (w 0xadc2af8b16817b 0x1f3c3e68179079e 0x196c3d9825d0f96 0x1bc4115872f065a)) (q (w 0x2f605e801103b6 0xdec2d880950f8d 0xc3a084c18d0996 0x16c40a187c7016e) (w 0x8a405e825d0212 0x2f605e85ab0f66 0x2c72084c13f04d5 0x84c0a083671012)))) (q (q (q (w 0x2f43d9801104ba 0x67416582ae82db 0x4ec10587830317 0x256c404828d0512) (w 0x974102836702aa 0x1f4400887cd0ab2 0x19bc3d98229017a 0xd94191418d8c56)) (q (w 0x238c04941af8112 0x6bc3e283a90127 0x256c48d8155018a 0x44196866f0f66) (w 0x238c03482dc838f 0x5b43ab87d1038e 0xe4008832d0cde 0x6bc3e241c7817a))) (q (q (w 0x10fc062815500ce 0x20243b6830f12b6 0x5b43ab81c70276 0xe412e832d0cde) (w 0x8a405e87d10022 0x242033c7c90f66 0x243c02e861b005e 0x4940cb81a5029a)) (q (w 0xf0410d8b110596 0x1f140a9823d048a 0x1e0c1b381af0422 0x4fc00b80c702aa) (w 0x1d5c187895b018a 0x19bc0c686c502da 0xde4196826f0c62 0x202411487cd0072))))))))) (q (q (q (q (q (q (q (q (w 0x19c0a1876d04ba 0x5e00880bd0f66 0x9f43e580f500d1 0xcb432d81a10fa2) (w 0xb1c1e4822b0e5e 0x1ecc05e8229042a 0xbe00887cd002e 0x1f22033c0650f8d)) (q (w 0x4043c1402f805e 0xcb4337895b027e 0x5c01781431012 0x4412e87b30f9a) (w 0xbe1b484f6802f 0x97448d80b71265 0x11a410d40698276 0x1c84320819d02ba))) (q (q (w 0x1a4143828b16ea 0x16e42ee813b0eda 0x162c3e6832d0cde 0x2384114801102f2) (w 0x2dd2034c0170456 0xcc11e890f0e3a 0x6bc10887c502a6 0x58c06280a306ce)) (q (w 0x17744ad891b02aa 0xcb433785b90072 0x443e681db0de2 0x8ac47082290b16) (w 0x190201cc017017a 0x5ec5ba87210316 0x1a43c180390492 0x1f3403687cb02f2)))) (q (q (q (w 0x18ac2dc85dd0022 0x2384114872f065a 0x16ac3d980170456 0x57c00a4039802e) (w 0x1f343e581790342 0x8ac0ed86f10e5e 0x1ecc2ee8011002b 0x5e00b85ab0072)) (q (w 0x246c0aa80c5035d 0x27ea01cc01112b6 0x1b2034c2f5039e 0x1ecc11487d1141a) (w 0x2412048c011002e 0x58c0ad80a30066 0xe44ad891b0f8a 0x5c3e687d305ae))) (q (q (w 0x29c30e40338022 0x8a412e8273006e 0xd6c1508436806f 0x58c01b85e103ba) (w 0x18f431086e716fe 0xcc0bd82950296 0x1f4c2cb82d70b16 0x1f2403687cb02f2)) (q (w 0x61c36585590f9a 0x1cbc196862b0cde 0x8a42dc81db0de2 0x2443d9822b11c2) (w 0xce00880bd002e 0x5410a85df162d 0x1bc43e6806d02f2 0xcc3d9822903b6))))) (q (q (q (q (w 0x4243e940158022 0x1cdc00a87b30f9a 0x1b14196862b030e 0x56008801704de) (w 0xa9c21f81c90209 0x61c39b87c90fa6 0x9bc362832d0c56 0x4fc0e840338fa2)) (q (w 0x1f343d980330fa2 0x52008c011002e 0x332008c0110b56 0x234c0b5832500c2) (w 0x4b408885f7001a 0x5619180890256 0x5e3e488ed0195 0x24441a1823b00bd))) (q (q (w 0x16d43e3801511da 0x224263824d0692 0x1e84076832301fe 0x443d040338022) (w 0x83408f80cc806f 0x444006816b05ce 0xe61918089027a 0x27c476806f00f5)) (q (w 0xdc07683230072 0x5a2019c033066a 0xd84269815505fa 0x1fd413487f11032) (w 0x35403787f30fde 0x8ac3978089006e 0x16cc01b40338066 0xda019c0330073)))) (q (q (q (w 0xce01980618b5e 0x9bc362866500bd 0x76c378822b11c2 0x10c488405f87ba) (w 0xac04485b50f8e 0x3b419180ff0066 0xce13786c5006e 0x532021c5b5006d)) (q (w 0x144191806d8502 0x10c4888305008e 0xcc01b808901aa 0x11e57483448067) (w 0x55a019c0390065 0xe5c1a185150a5a 0x5a048c3bf052e 0x6c19180f7002a))) (q (q (w 0xbac01b80ed0a86 0x17c3f840158066 0xd0c06587b904d2 0x16d406a87c71222) (w 0x14a02fc0890037 0x8cc1ac80a500da 0x5402f83bf052e 0x5604480370066)) (q (w 0x13c0068111002d 0x1d401b80ed0646 0xdc0768323009e 0xa6200bc0370b6a) (w 0xa5c19483530b6a 0xc8c00b83bf0056 0x22401b803301da 0xbcc00d4017802a)))))) (q (q (q (q (q (w 0xdc0198015002e 0x16cc01b85af0112 0x4f44764015806e 0x208200bc0e900e2) (w 0xf74006834303f2 0x16d43e381e31222 0x242da803e8037 0xf642c44033800e)) (q (w 0x187c2c982250d22 0xec40cf819902b2 0x2740b081ed075e 0xec55987570616) (w 0x6c02e80791122 0x1f3c3e587d10066 0x9bc362837b0f66 0xcb432d81870e0a))) (q (q (w 0x5401b822b11c2 0x13e1cd82908037 0x5141c9839b0615 0x9440df834305fa) (w 0x1f2c3e881790342 0x6c3d987cf0f9a 0x8ac39781870e0a 0xdc03787c9002a)) (q (w 0x2acc01e81ec80a7 0x6c029805d00f2 0x6e00a832d0cb6 0x6c029c033006d) (w 0x1ecc09981648037 0x1b1406587c90036 0x18ac0c3873704de 0x17e01b8015065a)))) (q (q (q (w 0x76c37881790121 0x64c101406d8f9a 0x1b402e8079109e 0x196c02f87cd007a) (w 0x32c3e4832d077e 0x6c00a87b30f96 0x5601c8053006e 0x6e1bd81830481)) (q (w 0xc200ac0610029 0x2cb413f403d91c6 0x443e787c50f42 0x135a029c7c9002a) (w 0x1c1441d835d03ca 0x8b427583ab055a 0x1f443ab840f06f2 0x543d987c50f96))) (q (q (w 0x14c02181450f8e 0x8d421982628087 0x1fec40385b50f8e 0x14c01b80430fba) (w 0xdc2d98061002a 0xf601e87c88087 0x20243b4843f051d 0x10c00887a70f5e)) (q (w 0x27c1db82c08023 0x4e407f81a911ae 0x5419b89ab027a 0x4410b8197098e) (w 0x10c10980770282 0x70c0598b5480a7 0x17e0218ba905d6 0x4f404f80cb00f5))))) (q (q (q (q (w 0x440b5805300be 0x1dc0a082131752 0x6a2008c043042e 0x1f22029c043002a) (w 0x540c386cb0776 0x17e01b813b1632 0x5436583c50f91 0x14c02f818700db)) (q (w 0x90a029c011098e 0x200c3ed87610752 0x1ff4149816e80bf 0x17c21584290fbe) (w 0x1a9412b85b50f8e 0x5413786c5045a 0x20c0e1814c80df 0xbac093800702d6))) (q (q (w 0x1d602980370086 0x4ec04f806f00f5 0x14c0c3807500da 0x32a008c011006e) (w 0x1b200bc037002e 0x131c02180f30312 0x61c01b85b50f8e 0x5c00a826f10ce)) (q (w 0x5402a40538f92 0x16d43e4801700a6 0x4fc01c8011006e 0x6a42da80248023) (w 0x1e0c122876b0fa6 0x131c02180150f66 0x61c39b80370022 0x1843e880370b66)))) (q (q (q (w 0x1dbc13687748023 0x5e02b87fe802b 0xde0d680fd02a5 0x4201cc2a90021) (w 0xb6400840438462 0x15e0dd801080a7 0x42030c1b70021 0xaec008406d823a)) (q (w 0x1d608a801080df 0x4203bc11b0021 0xb7c008407b8586 0x27e16280108123) (w 0x42051c2bd0021 0x6d400840a58356 0x2ce0d88010814f 0x4205ec2db0021))) (q (q (w 0x1a7400840c78572 0x3564ff8010819b 0x42076ca010021 0xc6400840f3913e) (w 0x3de18d801081eb 0x4201cc0391339 0xc7400840fd8d3e 0x41618f80108203)) (q (w 0x42084c2cf0021 0x5cc008411185d2 0x46e19c8010822b 0x4208cc1190021) (w 0xcec008411d974a 0x49619f8010823f 0x42095cbcf0021 0x1bb4008412d933e))))))) (q (q (q (q (q (q (w 0x5561a080108297 0x420abc7550021 0x7fc008415985a6 0x5760f5801082b7) (w 0x42075c0eb0021 0xd34008416184ca 0x2b6056801082c7 0x420b2c9eb0021)) (q (w 0xa8c008416984be 0x5be0eb801082db 0x42081c1030021 0x20400841739362) (w 0x2d605a80108103 0x42047c08f0021 0x44c008417b976a 0x60e4e180108227))) (q (q (w 0x420c5c3630021 0x4008400f801e 0x6365d180108003 0x42090c1210021) (w 0x287c141401182fa 0x1fdc00b87e082fb 0xd7c0148344802f 0x24ac0804087810e)) (q (w 0x64c07a81008327 0xcc06540f5898e 0x17e02f87e68203 0x16da0ccc47d0061) (w 0xdc42fc419d801e 0x3c0fe81bd06b2 0x12520cfc089165e 0x21c597819f0d06)))) (q (q (q (w 0x21e0078089008e 0xb220cfc47d1621 0xc8c06280dd0ee2 0xcc08087e30072) (w 0x20c09c4039801e 0x40606580dd81d2 0x1f9c3ea819f0f0d 0x6660cc8784833f)) (q (w 0x2ea40a48211011d 0x1f3c0898073029a 0x67c1138199074e 0x5ac082826f0d8a) (w 0x1dc00680e90106 0x40407f807500da 0x632039c039001e 0x4840aa808300fa))) (q (q (w 0x134c2dd8246811f 0x130441d83dd046a 0x1fbc18187f1045a 0x1f5c09281018fc6) (w 0x3c01c80730fea 0x9c0234039833a 0x2041918121062e 0x3d4039c00f0112)) (q (w 0x44e21681308103 0x3e602e80f90f89 0x3c03980810272 0xc4403e800c8243) (w 0x31400a80d70316 0x1adc3e381130242 0x486039800f04de 0x31400ac1130029))))) (q (q (q (q (w 0x1adc04183130272 0x1f1c039826f0242 0xc3414d4121801e 0x56c03084c70a4a) (w 0x58c194809b02c6 0x21a04dc0890206 0xc43e3408780da 0x31c04388d7001e)) (q (w 0x1d407f809b057e 0x26e090808780da 0x36c00a412581ea 0x3fc0d34131818a) (w 0x1f1c090809b024a 0x21c039409b801e 0xcac01180be810f 0x1b1406980cf01a2))) (q (q (w 0x324002810f0d4e 0x8d43f8826f04d2 0xc0c3d380f507ba 0x26c04387ef0fae) (w 0x3c3e380390b72 0x54a002c0390b5e 0x4244f8814d030a 0x103c17b40238306)) (q (w 0x174c2e780688073 0x2d0c05a40878cee 0xb41df821f01aa 0x4140ad81630652) (w 0x64c0a280890206 0x67412789430102 0x65c026402d800a 0x8a044c1650103)))) (q (q (q (w 0x3e411689490102 0x8e0168073001e 0xbf41ee80b70191 0x3c3e383170286) (w 0x8c016806d000a 0x26e07f802480e7 0x3c016802300e6 0x1e0c02287d28047)) (q (w 0x8a016c7cd0f8a 0x7dc2bd40458b6a 0x29c0228047156e 0xefc33180230066) (w 0x44404f4045800a 0xb542bd820f008f 0xefc011804501c2 0x5ac0064045800a))) (q (q (w 0x11e0b7804680e7 0x26ac19180390fa1 0x23c116883b014e 0x27c01cc00f0046) (w 0x1f413d814c814f 0xe4053818d0236 0xb201cc02301ba 0x26ac0c5803302fa)) (q (w 0x184052806f018e 0x1dc039807501fe 0xb6011803900da 0x1dc036802b0019) (w 0x3c01983048057 0x20c0a6406180da 0x1dc039802d01e6 0xb6011803900da)))))) (q (q (q (q (q (w 0x11411689490101 0xe6011808f005a 0x28c163813f0171 0x38400280470fa2) (w 0xe6011802d0072 0xe402180370319 0xb6016802301ba 0x3c01580610135)) (q (w 0x16bc0118005005a 0x1043e940058046 0xae2d580048047 0x14052825b0019) (w 0x7c2016c07700da 0x2e201bc7a1016e 0x5b403d82c7017a 0x3c00080a50fa2))) (q (q (w 0x14000802d0056 0x600285b3001e 0x161108197013d 0xbb40c0819b005d) (w 0x57c138400f8006 0x8b422881ec8057 0xbe0a3812c805b 0x27641cb805d0059)) (q (w 0x100c10282fb1242 0x17d40bf836f0132 0x21840cb80c70bf2 0x449885430022) (w 0x4bc5224011898e 0x10602981908073 0x202a021c3550255 0x53a022c7f50246)))) (q (q (q (w 0x238c50340478122 0x1e02029c7c50f92 0x1f3a030c14100d6 0x9bc433805380a6) (w 0x2edc016406b827a 0x1be5598165032e 0x40458a990271 0x2c07b800900e7)) (q (w 0x522037c00100de 0x22c006816901fa 0x18a03dc00100e6 0x1ec0048165032e) (w 0x16ac037800102ba 0x1be000806b1566 0x73403780750125 0x24cc000806b04f2))) (q (q (w 0x702035c5af0b56 0x47c0b2823902a2 0x34072813880df 0x1ee0ae80010116) (w 0x1f60008073023d 0x6ca040c3bd0fe1 0x843e7406b80d6 0x57405982588043)) (q (w 0x42d6800d02ca 0x1db2041c5ab00d6 0x1e8413786b704c2 0x3f402e803a811f) (w 0x1e840af808f0282 0x1f1c196865b0f96 0x404187cf0b5a 0x23c3e3403b8b56))))) (q (q (q (q (w 0xec3db87bd01b6 0xf43e3403b80d6 0x3fc03a85ad007b 0xcf201dc5af0076) (w 0x14c3e8827f0276 0x219c3e287cf0f92 0x3f2029c03b04de 0x1ae00581410116)) (q (w 0x302041c0650001 0x284433876d0282 0x20c3e3842b04de 0xec3e487a10fa2) (w 0x1f1c26581b88127 0x1f3c09387c90fa2 0xee049803b0b6a 0x2407480210271))) (q (q (w 0x14a01dc0930076 0x1b403b800d0066 0x15201dc0930076 0x340ae80610b56) (w 0x11aa029c0010b5a 0x8d41ee847b02ea 0x1dd43be80d30742 0x5419987690ede)) (q (w 0x219c36286b70226 0x33c136401584de 0x1f5c3d387730fde 0x16ac4a181a9002a) (w 0x1dda049c26f0d6e 0x26e3b48775077a 0x44c3d380cf01cd 0x8ac47082670136)))) (q (q (q (w 0x2043f7409b8f8e 0x3dc00a87d70f4e 0x24c2d5809b0442 0x27403585ad0f8e) (w 0xec00080530016 0x14e0ae800c802b 0x16c40ed86f10112 0x1f141d48bb08103)) (q (w 0x3bc09d822704ae 0x3402480610272 0x2043e3801502ca 0x11c05d40818f92) (w 0x202404681dd0216 0xec03287710f8e 0x4040806b002a 0x5ec09482748113))) (q (q (w 0x47c03e839b08ea 0x2240c781dd011a 0x1943b887c70016 0x20403580150076) (w 0x5403285b70002 0x2843b940898002 0x1f1c04487f50f4e 0x54040806b00ca)) (q (w 0x74c3a940158002 0x17400b81ef1482 0x196c098813900e2 0x6a4137832d0d6e) (w 0x16ac2d689430f8e 0x5940cb803b0002 0x1f2a00bc0150012 0x279c113406b85da)))))))) (q (q (q (q (q (q (w 0x6a42a1804709b6 0x232023c03b0002 0x622040c7c70ee2 0x2063e380810282) (w 0x2040d48047098d 0x9bc43380650f8e 0x1bc01d8001002e 0x5400480070002)) (q (w 0x6241e240158f92 0x16bc2d980ca802f 0x25140d44047802a 0x1fac07d87ec8103) (w 0x9bc4338081002e 0x11c07480710b6a 0xec2d7850d0ab2 0x1fd200bc7c9002a))) (q (q (w 0x32c3eb80478202 0x2262d985b50b5e 0xea43af874f0eb5 0x8ac470826700be) (w 0x99c07885af008e 0x9bc11586a711c2 0x4e4110805d0b6a 0x1c0748071023e)) (q (w 0x5c00085b30112 0xe2400c4015802a 0x18b4086813910c2 0x16da00bc5b101ca) (w 0x5c3e38019820e 0xdec00081cb0482 0x5e01d801500a6 0x1f243e880fb0fa5)))) (q (q (q (w 0x14342ac85ad008f 0x23a02fc0170076 0x2e82038c7c701ae 0x7cc2148423075a) (w 0x218c0b383dd0062 0x1f243e982a70eae 0x1c409c80790063 0x1f1c00b850d06f6)) (q (w 0x5e02f801500a6 0x5240188091012d 0x9c00f87c7022e 0xb443db87bd01b6) (w 0x541bd850d002e 0xcbc00740178076 0xf3c3e982a71442 0x1e843e587cd02f2))) (q (q (w 0x8ac470872f0f92 0x10d41038734801f 0x7140018a210542 0x1f4c153875710c6) (w 0x1f2c3e68179079e 0x1cbc3e487a10fa2 0x76c378822b11c2 0x4e454c80f6804f)) (q (w 0xc6000807900c2 0x1a40b984590291 0x174c2e789ed039e 0xc400c837b006a) (w 0x1f1c01d801506f6 0x1f2200cc0170106 0xe5c1cd803186b6 0x260409d832111ae))))) (q (q (q (q (w 0x3bc09b826f10ce 0x2c057811e80bf 0x6400085ab00be 0x5400b803b0106) (w 0x1841bd809480c3 0x1a604187c7002a 0x6403484cb00bd 0x5400b803b0106)) (q (w 0x20240fd804480bf 0xe402f80d70ee2 0x219c35b80c500c2 0x6404187c704de) (w 0x16e42d5800e8073 0x6401d85590002 0x5c01c813900ba 0x9c1bd8106801f))) (q (q (w 0x4e402e8079001e 0x20c3e380190072 0x3e00b80150002 0x3c003800900dd) (w 0x49a007c001002e 0x55a00bc5af0b66 0x1fc2d9891100a2 0x37c00b800e8033)) (q (w 0x11a007c015001e 0x15642d685b10022 0xf4286803b001e 0x56007807501fe) (w 0x1f243e280ab0f99 0x3fc00a826f0d8a 0x3a00ac00f00ea 0x235c018401781e6)))) (q (q (q (w 0xd641cd88670022 0xa741cc839704de 0x5c04285b1062a 0x54007807500da) (w 0x3fc01e40118076 0x3e008800f00ea 0x46037804902c9 0x16d4007814500f5)) (q (w 0x5e0a2800e802b 0x3143b68b1f0b95 0x9e3e3826f0d6e 0x131c03181a91565) (w 0xc42d580268063 0x68c58540278002 0x2644d7834e8063 0x1084559803108ea))) (q (q (w 0x16ac26382c900c6 0x3c0c382010e6e 0x1f4c05480b1018a 0x65c013811d0002) (w 0x4e4056809f058e 0x1f1c00b808b00e6 0x54000805302ba 0x1d5c5db82ee804f)) (q (w 0x9bc35387c50f8e 0xc600080810b66 0x14a402581570271 0x52c0b08a9703be) (w 0x54018800d00ae 0x22c09c4015802e 0x5c00a800b01c6 0x1f4200ac001004e)))))) (q (q (q (q (q (w 0x4fc00a40278142 0x151c54b4015801e 0x27c0968525005e 0x2dc11f402f8306) (w 0xac00280368063 0x2acc3d087cb02be 0x19bc01885ab0036 0x4137832d0d6e)) (q (w 0x163e3800f028a 0x9bc35b85ab0061 0x1e8401587ca8037 0x299c28f89248057) (w 0x36455982050406 0xac2db80318002 0x6c263802f032e 0x3c0a28001000a))) (q (q (w 0x1600a80830f8e 0x1f4c05b82ff0fa1 0x1200dc8090eda 0x10a002c00f027e) (w 0x2acc016402b928a 0x17408a811d0266 0x208409f80e3032e 0x63408c800d013e)) (q (w 0x51400285af0056 0x160078001002a 0x76c37885b10099 0x560028165032e) (w 0x5407780110271 0x1f2008c001000a 0x14008800b002e 0x42d980548023)))) (q (q (q (w 0x442da800f028a 0x2f340064011800a 0x56008808301de 0x8ac47085ab053d) (w 0xac110811e8057 0x1400a800b0002 0x9c3b6400b8106 0x1f1c00580158f42)) (q (w 0x13c235400b8106 0x92c06286c50192 0x2f3413783dd090e 0x843e687830f9e) (w 0x8601f87d30f8e 0x56400680191799 0x4400585b50002 0x2acc0104019800a))) (q (q (w 0xbf41df83968043 0x31409f80590042 0x1adc0068bcd00fe 0x16d43e3801904de) (w 0x3c00881450016 0x2082006c001000a 0x44005800d019a 0x2edc0354005800a)) (q (w 0x514000800b8f42 0x5940cb800f0b56 0x1f2a006c0050012 0xd741ee841109a2) (w 0x9c435b87050f5a 0xe6c1df826f030e 0x1edc01880c5003e 0x16ac0b28197001a))))) (q (q (q (w 0x140a280090002 0x1bc00780830f8e 0x1400480070002 0x2600a87c6800f) (w 0x1e003800d8106 0x10cc35b8adb148d 0x1f1c3e8826f0b66 0x1edc2da876d0f8a)) (q (w 0x1400385af01d2 0x3cc002c00f0286 0x29f40cb800a800f 0x42d785ab098e) (w 0x2e00b800500da 0xc3e385b10f95 0x2acc3d08015176e 0x2b5406385288007))) (q (q (w 0x150c00983571296 0x1b400080030186 0x3c0058017000a 0x61c38282548007) (w 0xc2d980811566 0xe00580170002 0x1e0a008c01b00cd 0x1f1c13786c50046)) (w 0xc00885b50027 0x1d407f80010016 0x3800a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46),(1,15772270744),(2,154),(3,134),(4,136353804632216),(6,16644489368),(7,224),(9,138552827674650),(18,128657223434266),(25,13893034119),(26,1139547611097399374),(32,1139547611030438069),(45,4949452702198146668784348896100498),(50,1761327),(54,1269899),(58,1286299),(59,1269907),(67,1139547611097473241),(117,139103322087597),(118,139104932823221),(121,1269894),(184,1121525514932789455),(187,131953274781743),(322,581901340000755290431814746247),(334,113813212414094),(1083,139103322218696),(1250,76473745650166570851860680),(1431,1053956125748215946),(1464,1013430876934668495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521674 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (w 0xc07f80650049 0x3c0a180050002 0x1674076805a8007 0xfac07982850916) (w 0x16ac2d68171026a 0x3c002807700ea 0x194004400b8006 0x2c07980330013)) (q (w 0x2e00180050002 0xa42ea85d30329 0xa745b88153003a 0x21dc4e282f901d6) (w 0x1b40208177165e 0xc0a280f3026a 0x4002800b001e 0x3c04380348017))) (q (q (w 0x34005800306f6 0x1e01980068017 0x4a005c0030016 0x1403a80ff0b5a) (w 0x1c00440058016 0x50c00280030002 0x1e 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h57 h59 h61 h79 h80 h95 h96 h97 h109 h119 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u45 := (R (R (R Z4069 u32 32) u96 96) u109 109)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2521674 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4158,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2158 98),(R u63 Z3236 63)⟩,⟨Z342,(R u123 Z1387 123),(R u45 Z2336 45),Z3608⟩,⟨Z624,Z1752,Z2691,Z3817⟩,⟨(R u18 Z983 18),(R Z1982 u55 55),(R u57 Z2921 57),Z3945⟩⟩,⟨⟨(R u65 Z126 65),Z1235,Z2223,Z3328⟩,⟨(R u1 Z420 1),Z1436,(R u63 (R u45 Z2396 45) 63),Z3682⟩,⟨Z671,(R Z1796 u97 97),Z2745,Z3847⟩,⟨Z1038,Z2016,Z3007,(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1293 18),Z2243,Z3491⟩,⟨(R Z506 u66 66),(R (R Z1496 u95 95) u125 125),(R u57 Z2499 57),Z3737⟩,⟨(R u80 (R u79 Z808 79) 80),Z1850,(R Z2779 u50 50),Z3881⟩,⟨(R Z1072 u81 81),Z2046,Z3088,Z4063⟩⟩,⟨⟨Z307,Z1344,Z2269,Z3560⟩,⟨Z548,Z1545,(R u123 Z2635 123),Z3787⟩,⟨Z936,(R u34 Z1910 34),Z2873,Z3913⟩,⟨Z1126,(R u57 Z2080 57),Z3196,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4164,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1192,Z2174,(R u63 Z3266 63)⟩,⟨(R u79 Z346 79),Z1398,Z2345,Z3633⟩,⟨(R u45 Z628 45),(R Z1768 u33 33),(R Z2697 u114 114),Z3829⟩,⟨(R u82 Z1000 82),Z1988,(R (R (R u57 Z2935 57) u59 59) u61 61),Z3952⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1248 57),Z2228,Z3337⟩,⟨(R u65 Z434 65),Z1447,Z2449,Z3688⟩,⟨(R Z695 u16 16),(R u34 Z1803 34),(R (R Z2750 u119 119) u125 125),Z3858⟩,⟨(R Z1048 u17 17),Z2020,(R (R Z3016 u114 114) u121 121),Z4044⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1303 18),Z2253,Z3517⟩,⟨Z516,Z1506,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3756⟩,⟨(R (R u80 Z829 80) u96 96),(R u45 Z1866 45),Z2787,Z3885⟩,⟨(R u18 Z1083 18),Z2054,(R Z3094 u59 59),(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨(R Z322 u15 15),Z1358,(R u45 Z2294 45),Z3575⟩,⟨(R u79 Z555 79),(R u63 Z1566 63),Z2647,Z3797⟩,⟨Z950,(R u34 Z1922 34),(R Z2883 u55 55),Z3923⟩,⟨Z1146,(R (R (R Z2115 u97 97) u109 109) u121 121),(R Z3201 u61 61),Z4120⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1215,(R Z2196 u59 59),(R u63 Z3272 63)⟩,⟨(R Z374 u16 16),Z1410,Z2374,Z3641⟩,⟨(R u79 Z645 79),Z1779,Z2707,Z3833⟩,⟨(R u82 Z1010 82),(R Z2006 u111 111),(R u57 Z2968 57),Z3960⟩⟩,⟨⟨Z159,Z1262,Z2232,Z3392⟩,⟨(R u65 Z447 65),(R Z1470 u61 61),(R Z2458 u16 16),Z3718⟩,⟨Z722,Z1824,Z2756,Z3863⟩,⟨Z1057,Z2030,(R u127 (R u123 Z3061 123) 127),Z4049⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1323 82),Z2258,Z3536⟩,⟨Z528,Z1519,Z2604,Z3762⟩,⟨(R u82 Z910 82),(R Z1875 u33 33),Z2799,Z3900⟩,⟨Z1100,Z2060,(R u123 Z3101 123),(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨(R u79 Z331 79),(R Z1367 u59 59),(R (R u45 Z2301 45) u61 61),Z3582⟩,⟨Z569,(R u34 Z1723 34),Z2664,Z3803⟩,⟨Z963,(R u98 Z1937 98),Z2901,Z3929⟩,⟨(R Z1154 u55 55),(R u34 Z2125 34),Z3223,Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1229 u96 96),(R u123 Z2210 123),Z3320⟩,⟨(R u80 Z393 80),Z1424,(R u63 (R u45 Z2385 45) 63),Z3661⟩,⟨Z652,Z1792,(R (R Z2724 u55 55) u61 61),Z3840⟩,⟨Z1025,(R (R Z2010 u111 111) u119 119),Z2977,Z4028⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1285 u81 81) u121 121),Z2239,Z3445⟩,⟨Z455,Z1481,(R u80 Z2476 80),Z3724⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1836 98),Z2768,Z3874⟩,⟨Z1065,Z2040,Z3071,Z4056⟩⟩,⟨⟨(R Z294 u66 66),(R u82 Z1331 82),Z2265,Z3542⟩,⟨Z541,Z1533,(R (R Z2620 u55 55) u59 59),Z3773⟩,⟨Z924,(R (R Z1903 u97 97) u109 109),Z2859,Z3906⟩,⟨(R u82 Z1113 82),(R u57 (R u45 Z2070 45) 57),Z3112,Z4108⟩⟩,⟨⟨(R u79 Z335 79),(R u123 Z1376 123),(R u45 Z2331 45),Z3595⟩,⟨(R Z590 u16 16),(R u98 Z1739 98),Z2678,Z3809⟩,⟨Z970,Z1955,(R (R Z2909 u119 119) u128 128),Z3936⟩,⟨Z1161,(R u98 Z2148 98),(R (R Z3227 u125 125) u128 128),Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4160,(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2160 98),(R u63 Z3246 63)⟩,⟨(R u79 Z343 79),(R Z1388 u95 95),(R u45 Z2337 45),Z3613⟩,⟨(R u45 Z625 45),Z1763,Z2692,Z3823⟩,⟨(R u18 Z985 18),(R Z1983 u55 55),(R u57 Z2922 57),(R (R Z3946 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1239 57),Z2224,Z3331⟩,⟨(R u1 Z421 1),Z1440,(R u63 Z2399 63),Z3683⟩,⟨Z680,Z1799,(R (R Z2747 u119 119) u125 125),Z3848⟩,⟨Z1039,Z2017,Z3010,Z4038⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1297 18),Z2249,Z3493⟩,⟨(R Z511 u66 66),(R (R Z1497 u95 95) u125 125),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3738⟩,⟨(R u80 (R u79 Z810 79) 80),Z1852,Z2781,Z3882⟩,⟨(R Z1074 u81 81),Z2047,Z3091,Z4064⟩⟩,⟨⟨Z310,Z1346,Z2273,Z3561⟩,⟨(R u79 Z550 79),Z1546,Z2636,Z3789⟩,⟨Z937,(R u34 Z1911 34),(R Z2880 u55 55),Z3914⟩,⟨Z1129,(R u57 (R u45 Z2083 45) 57),(R Z3198 u61 61),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4167,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1204 u32 32),(R Z2191 u59 59),(R u63 Z3267 63)⟩,⟨Z349,Z1402,Z2367,Z3635⟩,⟨(R u45 Z637 45),(R Z1769 u33 33),(R Z2699 u114 114),Z3830⟩,⟨(R u82 Z1007 82),Z1991,(R (R (R u57 Z2938 57) u59 59) u61 61),Z3956⟩⟩,⟨⟨Z139,(R u57 Z1251 57),Z2229,Z3339⟩,⟨(R u65 Z437 65),Z1453,Z2452,Z3690⟩,⟨(R u80 Z700 80),(R u34 Z1810 34),(R (R Z2752 u119 119) u125 125),Z3859⟩,⟨Z1051,Z2021,(R u127 (R u123 Z3049 123) 127),Z4045⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1306 18),Z2254,Z3519⟩,⟨Z520,Z1508,Z2594,Z3758⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u45 Z1867 45),Z2788,Z3886⟩,⟨(R u18 Z1087 18),Z2056,(R Z3096 u59 59),(R (R Z4073 u32 32) u96 96)⟩⟩,⟨⟨(R u79 Z328 79),(R Z1363 u59 59),(R (R u45 Z2297 45) u61 61),Z3577⟩,⟨(R u79 Z556 79),(R u63 Z1568 63),Z2652,Z3799⟩,⟨Z960,Z1929,(R Z2884 u55 55),Z3924⟩,⟨(R Z1151 u55 55),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3220,Z4122⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1218,(R u123 Z2199 123),Z3317⟩,⟨(R Z375 u16 16),Z1414,Z2375,Z3642⟩,⟨(R u79 Z646 79),Z1789,Z2710,Z3835⟩,⟨(R u82 Z1011 82),(R Z2007 u119 119),(R u57 Z2969 57),(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨(R Z193 u66 66),Z1264,Z2233,Z3399⟩,⟨(R u65 Z449 65),(R Z1471 u61 61),(R Z2459 u16 16),Z3719⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1826 98),Z2757,Z3866⟩,⟨Z1058,Z2031,(R u127 (R u123 Z3062 123) 127),(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨Z249,(R u82 Z1325 82),Z2259,Z3538⟩,⟨Z532,Z1520,(R (R Z2615 u55 55) u59 59),Z3763⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1881,(R Z2802 u114 114),Z3901⟩,⟨(R u82 Z1103 82),Z2064,(R u123 Z3105 123),(R (R Z4078 u32 32) u96 96)⟩⟩,⟨⟨Z332,Z1369,(R (R u45 Z2302 45) u61 61),Z3589⟩,⟨Z573,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2665,Z3805⟩,⟨(R Z966 u81 81),(R u98 Z1942 98),Z2904,Z3931⟩,⟨(R Z1155 u55 55),(R u34 Z2134 34),(R (R Z3224 u125 125) u128 128),Z4137⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1232 u96 96),Z2211,Z3321⟩,⟨(R u80 Z399 80),Z1428,(R u63 Z2388 63),Z3670⟩,⟨(R u79 Z656 79),(R Z1793 u97 97),(R (R Z2726 u55 55) u61 61),Z3841⟩,⟨Z1027,Z2011,(R Z2991 u50 50),Z4030⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1286 u81 81) u121 121),Z2240,Z3458⟩,⟨Z460,Z1490,(R u80 Z2479 80),Z3725⟩,⟨(R u80 (R u79 Z804 79) 80),(R u98 Z1837 98),(R Z2774 u50 50),Z3875⟩,⟨Z1069,Z2042,Z3085,Z4059⟩⟩,⟨⟨(R Z295 u66 66),(R u82 Z1332 82),Z2266,Z3543⟩,⟨(R u79 Z543 79),Z1534,(R u123 Z2622 123),Z3774⟩,⟨Z926,(R (R Z1904 u97 97) u109 109),Z2870,Z3907⟩,⟨(R u82 Z1114 82),(R u57 Z2074 57),(R Z3123 u128 128),Z4109⟩⟩,⟨⟨Z336,Z1381,(R u45 Z2332 45),Z3596⟩,⟨(R u80 Z597 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2679,Z3810⟩,⟨(R u18 Z972 18),Z1958,(R (R Z2910 u119 119) u128 128),Z3938⟩,⟨Z1167,(R u98 Z2151 98),(R Z3228 u125 125),Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4161,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1182,Z2166,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R u79 Z344 79),Z1394,(R u45 Z2338 45),Z3620⟩,⟨Z626,Z1764,Z2693,Z3826⟩,⟨(R u82 Z997 82),(R Z1984 u55 55),(R (R (R u57 Z2933 57) u59 59) u61 61),Z3949⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1242 57),Z2226,Z3333⟩,⟨(R u1 Z423 1),(R Z1441 u96 96),Z2435,Z3684⟩,⟨Z691,(R u34 Z1800 34),(R (R Z2748 u119 119) u125 125),Z3849⟩,⟨Z1043,Z2018,(R (R Z3013 u114 114) u121 121),Z4039⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1299 18),Z2250,Z3495⟩,⟨Z512,(R (R Z1499 u95 95) u125 125),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3739⟩,⟨(R u80 (R u79 Z812 79) 80),(R u45 Z1854 45),Z2782,Z3883⟩,⟨(R Z1075 u81 81),Z2051,(R Z3092 u59 59),(R (R Z4067 u32 32) u96 96)⟩⟩,⟨⟨Z316,Z1352,(R u45 Z2283 45),Z3572⟩,⟨(R u79 Z551 79),(R Z1547 u96 96),(R u123 Z2640 123),Z3791⟩,⟨Z948,(R u34 Z1916 34),(R Z2881 u55 55),Z3916⟩,⟨Z1135,Z2094,(R Z3199 u61 61),Z4118⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1211,(R Z2193 u59 59),(R u63 Z3269 63)⟩,⟨Z353,Z1403,Z2369,Z3637⟩,⟨(R u45 Z638 45),Z1777,Z2700,Z3831⟩,⟨(R u82 Z1008 82),Z1997,Z2965,Z3957⟩⟩,⟨⟨Z146,(R u57 Z1254 57),Z2230,Z3341⟩,⟨(R u65 Z443 65),Z1464,Z2456,Z3707⟩,⟨(R u80 Z701 80),(R u34 Z1811 34),Z2753,Z3860⟩,⟨Z1052,Z2026,(R u127 (R u123 Z3050 123) 127),Z4046⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1316 82),Z2255,Z3524⟩,⟨Z521,Z1509,Z2597,Z3759⟩,⟨(R u82 Z906 82),Z1868,Z2793,Z3895⟩,⟨(R u18 Z1089 18),Z2057,(R u123 Z3099 123),(R (R Z4074 u32 32) u96 96)⟩⟩,⟨⟨Z329,(R Z1364 u59 59),(R (R u45 Z2299 45) u61 61),Z3578⟩,⟨(R u79 Z557 79),(R u63 Z1571 63),Z2655,Z3800⟩,⟨Z961,(R u98 Z1932 98),Z2897,(R (R Z3925 u32 32) u96 96)⟩,⟨(R Z1152 u55 55),Z2117,Z3221,Z4123⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1224,(R u123 Z2204 123),Z3318⟩,⟨(R Z377 u16 16),(R Z1420 u32 32),(R Z2377 u109 109),Z3644⟩,⟨(R u79 Z647 79),Z1790,(R (R Z2721 u55 55) u61 61),Z3837⟩,⟨Z1021,(R (R Z2008 u111 111) u119 119),(R u57 Z2971 57),Z4022⟩⟩,⟨⟨Z194,Z1267,Z2235,Z3428⟩,⟨(R u65 Z450 65),(R Z1473 u61 61),(R Z2460 u16 16),Z3721⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1827 98),Z2762,Z3868⟩,⟨Z1063,Z2032,(R u127 (R u123 Z3063 123) 127),Z4053⟩⟩,⟨⟨Z261,(R u82 Z1328 82),Z2261,Z3539⟩,⟨(R Z534 u15 15),(R Z1522 u32 32),(R (R Z2616 u55 55) u59 59),Z3764⟩,⟨Z917,Z1894,(R Z2804 u114 114),Z3902⟩,⟨(R u82 Z1107 82),(R u45 Z2065 45),(R u123 Z3107 123),Z4103⟩⟩,⟨⟨Z333,(R u123 Z1371 123),Z2329,Z3591⟩,⟨Z574,(R u98 Z1735 98),(R Z2670 u50 50),Z3806⟩,⟨(R Z967 u81 81),(R u98 Z1943 98),(R (R Z2906 u119 119) u128 128),Z3934⟩,⟨Z1156,Z2140,(R (R Z3225 u125 125) u128 128),Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1233 u96 96),(R u123 Z2216 123),Z3325⟩,⟨Z406,Z1429,(R u63 Z2390 63),Z3675⟩,⟨(R u79 Z658 79),(R Z1794 u97 97),Z2732,Z3842⟩,⟨Z1032,Z2014,Z3003,Z4033⟩⟩,⟨⟨(R u1 Z211 1),Z1288,Z2241,Z3488⟩,⟨Z472,(R Z1494 u95 95),(R (R Z2482 u111 111) u128 128),Z3733⟩,⟨(R u80 (R u79 Z805 79) 80),(R u98 Z1839 98),(R Z2776 u50 50),Z3876⟩,⟨(R Z1070 u81 81),Z2043,Z3086,Z4060⟩⟩,⟨⟨Z300,Z1341,Z2267,Z3546⟩,⟨(R u79 Z544 79),Z1535,(R u123 Z2629 123),Z3784⟩,⟨Z934,Z1905,Z2871,Z3909⟩,⟨(R u82 Z1115 82),(R u57 (R u45 Z2076 45) 57),Z3177,Z4110⟩⟩,⟨⟨(R u79 Z340 79),(R u123 Z1382 123),(R u45 Z2333 45),Z3598⟩,⟨(R u80 Z608 80),Z1746,Z2680,Z3813⟩,⟨(R u18 Z974 18),Z1959,(R Z2911 u128 128),Z3939⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2154 98),(R Z3229 u128 128),Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4163,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1185,Z2170,(R u63 Z3265 63)⟩,⟨Z345,Z1397,(R u45 Z2339 45),Z3632⟩,⟨(R u45 Z627 45),Z1765,(R Z2696 u114 114),Z3828⟩,⟨(R u82 Z998 82),Z1985,(R (R (R u57 Z2934 57) u59 59) u61 61),Z3950⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1245 57),Z2227,Z3335⟩,⟨(R u1 Z424 1),(R Z1442 u96 96),Z2446,Z3686⟩,⟨(R Z693 u16 16),(R u34 Z1802 34),(R Z2749 u119 119),Z3854⟩,⟨(R Z1044 u17 17),Z2019,(R (R Z3015 u114 114) u121 121),Z4041⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1302 18),Z2252,Z3496⟩,⟨Z515,Z1500,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3741⟩,⟨(R u80 Z816 80),Z1855,Z2783,Z3884⟩,⟨(R u18 Z1077 18),Z2053,(R Z3093 u59 59),(R (R Z4068 u32 32) u96 96)⟩⟩,⟨⟨Z319,Z1355,(R u45 Z2285 45),Z3574⟩,⟨Z554,(R Z1552 u96 96),(R Z2643 u119 119),Z3794⟩,⟨Z949,(R u34 Z1917 34),(R Z2882 u55 55),Z3917⟩,⟨Z1141,(R (R (R Z2111 u97 97) u109 109) u121 121),(R Z3200 u61 61),Z4119⟩⟩⟩,⟨⟨⟨Z88,Z1212,(R Z2195 u59 59),(R u63 Z3270 63)⟩,⟨Z357,Z1404,Z2371,Z3639⟩,⟨(R Z639 u15 15),Z1778,Z2706,Z3832⟩,⟨(R u82 Z1009 82),(R (R Z2005 u111 111) u119 119),(R u57 Z2966 57),Z3959⟩⟩,⟨⟨Z158,(R Z1256 u17 17),Z2231,Z3384⟩,⟨(R u65 Z446 65),(R Z1469 u61 61),(R Z2457 u16 16),Z3716⟩,⟨(R u80 Z713 80),(R u34 Z1813 34),Z2755,Z3861⟩,⟨Z1053,Z2027,(R u127 (R u123 Z3051 123) 127),Z4048⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1319 82),Z2257,Z3527⟩,⟨Z522,Z1510,Z2598,Z3760⟩,⟨(R u82 Z907 82),(R u45 Z1872 45),Z2794,Z3896⟩,⟨(R u18 Z1094 18),Z2059,(R u123 Z3100 123),(R (R Z4075 u32 32) u96 96)⟩⟩,⟨⟨Z330,(R Z1366 u59 59),(R (R u45 Z2300 45) u61 61),Z3579⟩,⟨Z562,(R (R Z1574 u15 15) u32 32),Z2656,Z3801⟩,⟨Z962,(R u98 Z1936 98),Z2898,Z3928⟩,⟨(R Z1153 u55 55),(R u34 Z2122 34),Z3222,Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1227,(R u123 Z2206 123),Z3319⟩,⟨(R u80 Z387 80),Z1423,(R Z2380 u109 109),Z3652⟩,⟨Z650,Z1791,(R (R Z2722 u55 55) u61 61),Z3839⟩,⟨Z1023,(R (R Z2009 u111 111) u119 119),(R u57 Z2972 57),Z4025⟩⟩,⟨⟨(R u1 Z205 1),Z1273,Z2236,Z3439⟩,⟨(R u65 Z452 65),Z1479,(R u80 Z2474 80),Z3722⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1828 98),Z2767,Z3873⟩,⟨Z1064,Z2039,(R u123 (R Z3068 u121 121) 123),Z4054⟩⟩,⟨⟨Z262,(R u82 Z1329 82),Z2262,Z3540⟩,⟨(R u79 Z539 79),Z1532,(R (R Z2619 u55 55) u59 59),Z3765⟩,⟨Z922,(R (R Z1900 u97 97) u109 109),(R Z2805 u114 114),(R (R Z3903 u32 32) u96 96)⟩,⟨(R u82 Z1109 82),(R u57 Z2067 57),Z3111,Z4105⟩⟩,⟨⟨(R u79 Z334 79),Z1375,(R u45 Z2330 45),Z3593⟩,⟨(R Z588 u16 16),(R u98 Z1736 98),(R Z2673 u50 50),Z3808⟩,⟨(R Z969 u81 81),(R u98 Z1948 98),(R (R Z2907 u119 119) u128 128),Z3935⟩,⟨Z1158,(R u98 Z2145 98),(R (R Z3226 u125 125) u128 128),Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1234 u96 96),(R Z2218 u111 111),Z3327⟩,⟨(R u1 Z417 1),Z1430,(R u63 (R u45 Z2394 45) 63),Z3680⟩,⟨(R Z669 u109 109),(R Z1795 u97 97),Z2736,Z3845⟩,⟨Z1037,Z2015,Z3004,Z4034⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1290 18),Z2242,Z3489⟩,⟨Z491,(R (R Z1495 u95 95) u125 125),Z2488,Z3735⟩,⟨(R u80 (R u79 Z807 79) 80),(R u98 Z1840 98),(R Z2778 u50 50),Z3880⟩,⟨(R Z1071 u81 81),Z2045,Z3087,Z4061⟩⟩,⟨⟨Z304,Z1342,Z2268,Z3553⟩,⟨(R u79 Z545 79),Z1536,(R u123 Z2634 123),Z3786⟩,⟨Z935,(R u34 Z1906 34),Z2872,Z3912⟩,⟨(R u82 Z1120 82),(R u45 Z2077 45),Z3195,Z4112⟩⟩,⟨⟨(R u79 Z341 79),(R u123 Z1383 123),(R u45 Z2335 45),Z3606⟩,⟨Z618,Z1751,Z2690,Z3816⟩,⟨(R u18 Z981 18),(R Z1979 u55 55),(R u57 Z2920 57),Z3943⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2157 98),(R u63 Z3235 63),Z4157⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
